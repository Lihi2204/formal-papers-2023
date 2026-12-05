module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Generalizing the SVD of a matrix
   under non-standard inner product and its applications to linear ill-posed problems",
   arXiv:2312.10403, https://arxiv.org/abs/2312.10403. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Weighted Singular Value Decomposition under Non-Standard Inner Products

This module formalizes Section 3 of Haibo Li, *Generalizing the SVD of a matrix
under non-standard inner product and its applications to linear ill-posed problems*
(`arXiv:2312.10403v1`), under standard Lean axioms.

## Main declarations

* `weightedInner`, `weightedNorm`, `euclidNorm`, `weightedLinOp`: the $M$-inner product
  $\langle x, x' \rangle_M = x^\top M x'$, induced $M$-norm $\|x\|_M$, Euclidean norm $\|x\|_2$,
  and matrix operator $\mathcal{A}(x) = A x$ (Definition 3.1).
* `weightedOpNorm`: the $M$-weighted operator norm $\|A\|_{M,2}$ (Definition 3.2), its Cholesky
  reduction $\|A\|_{M,2} = \|A L^{-1}\|_2$ for $M = L^\top L$, and norm attainment.
* `IsMOrthogonal`, `opNorm_transpose_mul_eq_weightedOpNorm`: $M$-orthogonality
  $V^\top M V = I_n$ and orthogonal invariance $\|\tilde{U}^\top A \tilde{V}\|_2 = \|A\|_{M,2}$
  (Proposition 3.1).
* `WeightedSVD`, `WeightedSVD.IsWeightedSVD`, `exists_weightedSVD`, `canonicalWeightedSVD`:
  existence and structure of the weighted singular value decomposition $U^\top A V = \Sigma$
  (Theorem 3.1), together with $A = U \Sigma V^\top M$,
  singular vector equations $A v_i = \sigma_i u_i$ and $A^\top u_i = \sigma_i M v_i$, rank-one
  expansion, and explicit range and null space characterizations.
* `weightedRankKApprox`, `WeightedSVD.rank_weightedRankKApprox_le`,
  `WeightedSVD.IsWeightedSVD.weightedOpNorm_sub_weightedRankKApprox`,
  `WeightedSVD.IsWeightedSVD.le_weightedOpNorm_sub_of_rank_le`: the weighted Eckart–Young–Mirsky
  best rank-$k$ approximation theorem under $\|\cdot\|_{M,2}$ (Theorem 3.2).
* `weightedMinNormLS`, `WeightedSVD.IsWeightedSVD.weighted_ls_solution_set_iff`,
  `WeightedSVD.IsWeightedSVD.existsUnique_min_weightedNorm_ls`, `WeightedSVD.weightedPinv`:
  characterization of the least-squares solution set, uniqueness of the
  minimum-$\|\cdot\|_M$-norm least-squares solution (`\label{weightnorm_ls}`, Theorem 3.3), and
  properties of $A^{\dag_M} = V \Sigma^\dag U^\top$.
-/

namespace Papers.arxiv_2312_10403

open Matrix

public section

/-! ### 1. M-Inner Product, M-Norm, and Linear Operator (Definition 3.1) -/

/-- The `M`-inner product `⟨x, y⟩_M = xᵀ M y` on `Fin n → ℝ`. -/
def weightedInner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  dotProduct x (M *ᵥ y)
/-- Definitional expansion of `weightedInner`. -/
theorem weightedInner_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    weightedInner M x y = dotProduct x (M *ᵥ y) := by rfl
@[simp] theorem weightedInner_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    weightedInner M x y = dotProduct x (M *ᵥ y) := by rfl
/-- Left zero vanishing of `weightedInner`. -/
theorem weightedInner_zero_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    weightedInner M 0 y = 0 := by simp [weightedInner]
/-- Right zero vanishing of `weightedInner`. -/
theorem weightedInner_zero_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedInner M x 0 = 0 := by simp [weightedInner]

/-- Left additivity of `weightedInner`. -/
theorem weightedInner_add_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ y : Fin n → ℝ) :
    weightedInner M (x₁ + x₂) y = weightedInner M x₁ y + weightedInner M x₂ y := by
  simp [weightedInner, add_dotProduct]
/-- Right additivity of `weightedInner`. -/
theorem weightedInner_add_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y₁ y₂ : Fin n → ℝ) :
    weightedInner M x (y₁ + y₂) = weightedInner M x y₁ + weightedInner M x y₂ := by
  simp [weightedInner, Matrix.mulVec_add, dotProduct_add]
/-- Left scalar homogeneity of `weightedInner`. -/
theorem weightedInner_smul_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    weightedInner M (c • x) y = c * weightedInner M x y := by simp [weightedInner, smul_dotProduct]
/-- Right scalar homogeneity of `weightedInner`. -/
theorem weightedInner_smul_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x y : Fin n → ℝ) : weightedInner M x (c • y) = c * weightedInner M x y := by
  simp [weightedInner, Matrix.mulVec_smul, dotProduct_smul]

private lemma dotProduct_mulVec_comm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : dotProduct x (A *ᵥ y) = dotProduct y (Aᵀ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Symmetry of `weightedInner` when `M` is symmetric. -/
theorem weightedInner_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : Fin n → ℝ) : weightedInner M x y = weightedInner M y x := by
  rw [weightedInner_apply, weightedInner_apply, dotProduct_mulVec_comm, hM.eq]

/-- The `M`-norm `‖x‖_M = √(xᵀ M x)` on `Fin n → ℝ`. -/
noncomputable def weightedNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (weightedInner M x x)
/-- Definitional expansion of `weightedNorm`. -/
theorem weightedNorm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedNorm M x = Real.sqrt (weightedInner M x x) := by rfl
@[simp] theorem weightedNorm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedNorm M x = Real.sqrt (weightedInner M x x) := by rfl
/-- Nonnegativity of `weightedNorm`. -/
theorem weightedNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ weightedNorm M x := Real.sqrt_nonneg _
/-- Zero-vector vanishing of `weightedNorm`. -/
theorem weightedNorm_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    weightedNorm M 0 = 0 := by simp [weightedNorm]

/-- The standard Euclidean `2`-norm `‖x‖₂ = √(xᵀ x)` on `Fin m → ℝ`. -/
noncomputable def euclidNorm {m : ℕ} (x : Fin m → ℝ) : ℝ := Real.sqrt (dotProduct x x)
/-- Definitional expansion of `euclidNorm`. -/
theorem euclidNorm_def {m : ℕ} (x : Fin m → ℝ) : euclidNorm x = Real.sqrt (dotProduct x x) := by rfl
@[simp] theorem euclidNorm_apply {m : ℕ} (x : Fin m → ℝ) :
    euclidNorm x = Real.sqrt (dotProduct x x) := by rfl
/-- Bridge between `euclidNorm x` and the norm on `EuclideanSpace ℝ (Fin m)`. -/
theorem euclidNorm_eq_norm_toLp {m : ℕ} (x : Fin m → ℝ) : euclidNorm x = ‖WithLp.toLp 2 x‖ := by
  rw [euclidNorm_apply, EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, Real.norm_eq_abs, sq]
/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ euclidNorm x := Real.sqrt_nonneg _
/-- Zero-vector vanishing of `euclidNorm`. -/
theorem euclidNorm_zero {m : ℕ} : euclidNorm (0 : Fin m → ℝ) = 0 := by simp [euclidNorm]
/-- Definiteness of `euclidNorm`. -/
theorem euclidNorm_eq_zero_iff {m : ℕ} (x : Fin m → ℝ) : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm_eq_norm_toLp, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩
/-- Squared Euclidean norm equals `dotProduct x x`. -/
theorem euclidNorm_sq {m : ℕ} (x : Fin m → ℝ) : euclidNorm x ^ 2 = dotProduct x x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
/-- Absolute homogeneity of `euclidNorm`. -/
theorem euclidNorm_smul {m : ℕ} (c : ℝ) (x : Fin m → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm_eq_norm_toLp, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    euclidNorm_eq_norm_toLp]

/-- Cholesky isometric inner-product identity: if `M = Lᵀ * L`, then `⟨x, y⟩_M = ⟨L x, L y⟩₂`. -/
theorem weightedInner_eq_dotProduct_mulVec {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hML : M = Lᵀ * L) (x y : Fin n → ℝ) :
    weightedInner M x y = dotProduct (L *ᵥ x) (L *ᵥ y) := by
  rw [weightedInner_apply, hML, ← Matrix.mulVec_mulVec, dotProduct_mulVec_comm,
    Matrix.transpose_transpose, dotProduct_comm]
/-- Cholesky isometric norm identity: if `M = Lᵀ * L`, then `‖x‖_M = ‖L x‖₂`. -/
theorem weightedNorm_eq_euclidNorm_mulVec {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hML : M = Lᵀ * L) (x : Fin n → ℝ) : weightedNorm M x = euclidNorm (L *ᵥ x) := by
  rw [weightedNorm_apply, weightedInner_eq_dotProduct_mulVec hML, euclidNorm_apply]
/-- Nonnegativity of `weightedInner M x x` for positive semidefinite `M`. -/
theorem weightedInner_self_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x : Fin n → ℝ) : 0 ≤ weightedInner M x x := by
  obtain ⟨L, _, _, hML⟩ := hM.exists_isUpperTriangular_transpose_mul_self
  rw [weightedInner_eq_dotProduct_mulVec hML]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
/-- Squared `M`-norm equals `weightedInner M x x` for positive semidefinite `M`. -/
theorem weightedNorm_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x : Fin n → ℝ) : weightedNorm M x ^ 2 = weightedInner M x x :=
  Real.sq_sqrt (weightedInner_self_nonneg hM x)
/-- Absolute homogeneity of `weightedNorm` for positive semidefinite `M`. -/
theorem weightedNorm_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (c : ℝ) (x : Fin n → ℝ) : weightedNorm M (c • x) = |c| * weightedNorm M x := by
  obtain ⟨L, _, _, hML⟩ := hM.exists_isUpperTriangular_transpose_mul_self
  rw [weightedNorm_eq_euclidNorm_mulVec hML, weightedNorm_eq_euclidNorm_mulVec hML,
    Matrix.mulVec_smul, euclidNorm_smul]
/-- Cauchy–Schwarz inequality for `weightedInner` when `M` is positive semidefinite. -/
theorem abs_weightedInner_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x y : Fin n → ℝ) : |weightedInner M x y| ≤ weightedNorm M x * weightedNorm M y := by
  obtain ⟨L, _, _, hML⟩ := hM.exists_isUpperTriangular_transpose_mul_self
  rw [weightedInner_eq_dotProduct_mulVec hML, weightedNorm_eq_euclidNorm_mulVec hML,
    weightedNorm_eq_euclidNorm_mulVec hML, euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp]
  have hinner : dotProduct (L *ᵥ x) (L *ᵥ y) =
      inner ℝ (WithLp.toLp 2 (L *ᵥ x)) (WithLp.toLp 2 (L *ᵥ y)) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]; exact abs_real_inner_le_norm _ _
/-- Triangle inequality for `weightedNorm` when `M` is positive semidefinite. -/
theorem weightedNorm_add_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x y : Fin n → ℝ) : weightedNorm M (x + y) ≤ weightedNorm M x + weightedNorm M y := by
  obtain ⟨L, _, _, hML⟩ := hM.exists_isUpperTriangular_transpose_mul_self
  rw [weightedNorm_eq_euclidNorm_mulVec hML, weightedNorm_eq_euclidNorm_mulVec hML,
    weightedNorm_eq_euclidNorm_mulVec hML, Matrix.mulVec_add, euclidNorm_eq_norm_toLp,
    euclidNorm_eq_norm_toLp, euclidNorm_eq_norm_toLp, WithLp.toLp_add]
  exact norm_add_le _ _

/-- The linear operator `𝒜 : (ℝⁿ, ⟨·,·⟩_M) → (ℝᵐ, ⟨·,·⟩₂)` induced by `A` (Definition 3.1). -/
def weightedLinOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  Matrix.mulVecLin A
/-- Definitional expansion of `weightedLinOp`. -/
theorem weightedLinOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedLinOp A = Matrix.mulVecLin A := by rfl
@[simp] theorem weightedLinOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    weightedLinOp A x = A *ᵥ x := by rfl

/-! ### 2. M-Weighted Operator Norm (Definition 3.2) -/

private lemma one_posDef (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
  simp only [Matrix.one_mulVec, star_trivial]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

private lemma isUnit_det_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma mul_inv_mulVec_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L) (x : Fin n → ℝ) :
    (A * L⁻¹) *ᵥ (L *ᵥ x) = A *ᵥ x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul L (isUnit_det_of_isUnit hL), Matrix.mul_one]

private lemma exists_cholesky_upper_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      L.IsUpperTriangular ∧ (∀ i, 0 < L i i) ∧ M = Lᵀ * L ∧ IsUnit L := by
  obtain ⟨L, hL, hdiag, hML⟩ := hM.posSemidef.exists_isUpperTriangular_transpose_mul_self
  have hdet_ne : L.det ≠ 0 := fun h0 ↦
    (ne_of_gt hM.det_pos) (by rw [hML, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hprod : ∏ i : Fin n, L i i ≠ 0 := by rwa [← Matrix.det_of_isUpperTriangular hL]
  exact ⟨L, hL, fun i ↦ lt_of_le_of_ne (hdiag i) fun hi ↦
    hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi.symm), hML,
    (Matrix.isUnit_iff_isUnit_det L).mpr (Ne.isUnit hdet_ne)⟩

/-- Definiteness of `weightedInner M x x` for positive definite `M`. -/
theorem weightedInner_self_eq_zero_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (x : Fin n → ℝ) : weightedInner M x x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by simp [hx]⟩
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  rw [weightedInner_eq_dotProduct_mulVec hML] at h0
  have hLx : L *ᵥ x = 0 := dotProduct_self_eq_zero.mp h0
  calc x = (L⁻¹ * L) *ᵥ x := by
        rw [Matrix.nonsing_inv_mul L (isUnit_det_of_isUnit hL), Matrix.one_mulVec]
    _ = L⁻¹ *ᵥ (L *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hLx, Matrix.mulVec_zero]
/-- Definiteness of `weightedNorm` for positive definite `M`. -/
theorem weightedNorm_eq_zero_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (x : Fin n → ℝ) : weightedNorm M x = 0 ↔ x = 0 := by
  rw [weightedNorm_apply, Real.sqrt_eq_zero (weightedInner_self_nonneg hM.posSemidef x),
    weightedInner_self_eq_zero_iff hM]

/-- The `M`-weighted operator norm `‖A‖_{M,2} = sup_{x ≠ 0} ‖Ax‖₂ / ‖x‖_M` (Definition 3.2). -/
noncomputable def weightedOpNorm {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = euclidNorm (A *ᵥ x) / weightedNorm M x}
/-- Definitional expansion of `weightedOpNorm`. -/
theorem weightedOpNorm_def {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedOpNorm M A =
      sSup {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = euclidNorm (A *ᵥ x) / weightedNorm M x} := by
  rfl
/-- Nonnegativity of `weightedOpNorm`. -/
theorem weightedOpNorm_nonneg {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ weightedOpNorm M A := by
  rw [weightedOpNorm_def]; refine Real.sSup_nonneg ?_
  rintro r ⟨x, _, hr⟩; rw [hr]; exact div_nonneg (euclidNorm_nonneg _) (weightedNorm_nonneg _ _)

/-- Cholesky characterization of `weightedOpNorm`: if `M` is positive definite and `M = Lᵀ * L`
with `IsUnit L`, then `‖A‖_{M,2} = ‖A L⁻¹‖₂`. -/
theorem weightedOpNorm_eq_opNorm_mul_inv {m n : ℕ} {M L : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hML : M = Lᵀ * L) (hL : IsUnit L) (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedOpNorm M A = ‖(A * L⁻¹).toEuclideanLin.toContinuousLinearMap‖ := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (A * L⁻¹).toEuclideanLin.toContinuousLinearMap
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (isUnit_det_of_isUnit hL)
  have hle : weightedOpNorm M A ≤ ‖T‖ := by
    rw [weightedOpNorm_def]; refine Real.sSup_le ?_ (norm_nonneg T)
    rintro r ⟨x, _, rfl⟩; let y : Fin n → ℝ := L *ᵥ x
    have hnum : euclidNorm (A *ᵥ x) = ‖T (WithLp.toLp 2 y)‖ := by
      rw [← mul_inv_mulVec_mulVec A hL x, euclidNorm_eq_norm_toLp]; rfl
    rw [hnum, weightedNorm_eq_euclidNorm_mulVec hML, euclidNorm_eq_norm_toLp]
    exact T.ratio_le_opNorm (WithLp.toLp 2 y)
  have hge : ‖T‖ ≤ weightedOpNorm M A := by
    refine ContinuousLinearMap.opNorm_le_bound T (weightedOpNorm_nonneg M A) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · let x : Fin n → ℝ := L⁻¹ *ᵥ v.ofLp
      have hLx : L *ᵥ x = v.ofLp := by rw [Matrix.mulVec_mulVec, hL_mul_inv, Matrix.one_mulVec]
      have hx : x ≠ 0 := fun hx0 ↦ hv <| WithLp.ofLp_injective 2 <| by
        rw [← hLx, hx0, Matrix.mulVec_zero]; rfl
      have hnum : ‖T v‖ = euclidNorm (A *ᵥ x) := by
        rw [euclidNorm_eq_norm_toLp]; congr 1; ext i
        simp [T, Matrix.toLpLin_apply, x, Matrix.mulVec_mulVec]
      have hden : ‖v‖ = weightedNorm M x := by
        rw [weightedNorm_eq_euclidNorm_mulVec hML, hLx, euclidNorm_eq_norm_toLp]
      have hbnd : BddAbove
          {r : ℝ | ∃ z : Fin n → ℝ, z ≠ 0 ∧ r = euclidNorm (A *ᵥ z) / weightedNorm M z} := by
        refine ⟨‖T‖, ?_⟩; rintro s ⟨w, _, rfl⟩
        rw [← mul_inv_mulVec_mulVec A hL w, euclidNorm_eq_norm_toLp,
          weightedNorm_eq_euclidNorm_mulVec hML, euclidNorm_eq_norm_toLp]
        exact T.ratio_le_opNorm (WithLp.toLp 2 (L *ᵥ w))
      have hratio : euclidNorm (A *ᵥ x) / weightedNorm M x ≤ weightedOpNorm M A := by
        rw [weightedOpNorm_def]; exact le_csSup hbnd ⟨x, hx, rfl⟩
      rw [hnum, hden]; exact (div_le_iff₀ (lt_of_le_of_ne (weightedNorm_nonneg M x)
        (Ne.symm (mt (weightedNorm_eq_zero_iff hM x).mp hx)))).mp hratio
  exact le_antisymm hle hge

/-- Operator-norm bound `‖A x‖₂ ≤ ‖A‖_{M,2} ‖x‖_M` for positive definite `M`. -/
theorem euclidNorm_mulVec_le_weightedOpNorm {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    euclidNorm (A *ᵥ x) ≤ weightedOpNorm M A * weightedNorm M x := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  rw [weightedOpNorm_eq_opNorm_mul_inv hM hML hL, weightedNorm_eq_euclidNorm_mulVec hML,
    euclidNorm_eq_norm_toLp, ← mul_inv_mulVec_mulVec A hL x, euclidNorm_eq_norm_toLp]
  exact ((A * L⁻¹).toEuclideanLin.toContinuousLinearMap).le_opNorm (WithLp.toLp 2 (L *ᵥ x))

/-- Upper bound characterization of `weightedOpNorm`. -/
theorem weightedOpNorm_le_of_forall {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Fin n → ℝ, euclidNorm (A *ᵥ x) ≤ C * weightedNorm M x) :
    weightedOpNorm M A ≤ C := by
  rw [weightedOpNorm_def]; refine Real.sSup_le ?_ hC
  rintro r ⟨x, hx, rfl⟩
  exact (div_le_iff₀ (lt_of_le_of_ne (weightedNorm_nonneg M x)
    (Ne.symm (mt (weightedNorm_eq_zero_iff hM x).mp hx)))).mpr (h x)

/-- Attainment of `weightedOpNorm` on the unit `M`-sphere when `0 < n`. -/
theorem exists_weightedNorm_eq_one_euclidNorm_mulVec_eq {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x : Fin n → ℝ, weightedNorm M x = 1 ∧ euclidNorm (A *ᵥ x) = weightedOpNorm M A := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (isUnit_det_of_isUnit hL)
  by_cases hm : 0 < m
  · have hmn : 0 < min m n := Nat.lt_min.2 ⟨hm, hn⟩
    let D₀ : Matrix.FullSVD m n := Matrix.canonicalFullSVD (A * L⁻¹)
    have hD₀ : D₀.IsFullSVD (A * L⁻¹) := Matrix.isFullSVD_canonicalFullSVD (A * L⁻¹)
    let i₀ : Fin (min m n) := ⟨0, hmn⟩
    let v₀ : Fin n → ℝ := fun j ↦ D₀.V j ⟨0, hn⟩
    let u₀ : Fin m → ℝ := fun i ↦ D₀.U i ⟨0, hm⟩
    let x : Fin n → ℝ := L⁻¹ *ᵥ v₀
    have hLx : L *ᵥ x = v₀ := by rw [Matrix.mulVec_mulVec, hL_mul_inv, Matrix.one_mulVec]
    have hv₀_dot : dotProduct v₀ v₀ = 1 := by
      simpa [v₀, Matrix.FullSVD.toThin_V, Fin.castLE] using
        hD₀.toOrderedThinSVD.1.dotProduct_col_V i₀ i₀
    have hu₀_dot : dotProduct u₀ u₀ = 1 := by
      simpa [u₀, Matrix.FullSVD.toThin_U, Fin.castLE] using
        hD₀.toOrderedThinSVD.1.dotProduct_col_U i₀ i₀
    have hAx : A *ᵥ x = D₀.s i₀ • u₀ := by
      simpa [x, v₀, u₀, i₀, Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_U, Fin.castLE,
        Matrix.mulVec_mulVec] using hD₀.toOrderedThinSVD.1.mulVec_col_V i₀
    refine ⟨x, ?_, ?_⟩
    · rw [weightedNorm_eq_euclidNorm_mulVec hML, hLx, euclidNorm_apply, hv₀_dot, Real.sqrt_one]
    · rw [hAx, euclidNorm_smul, abs_of_nonneg (hD₀.2.2.1 i₀), euclidNorm_apply, hu₀_dot,
        Real.sqrt_one, mul_one, weightedOpNorm_eq_opNorm_mul_inv hM hML hL]
      exact hD₀.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm hmn
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0
    let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    let x : Fin n → ℝ := L⁻¹ *ᵥ e₀
    have hLx : L *ᵥ x = e₀ := by rw [Matrix.mulVec_mulVec, hL_mul_inv, Matrix.one_mulVec]
    have he₀_dot : dotProduct e₀ e₀ = 1 := by
      rw [dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
      · simp [e₀]
      · intro b _ hb; simp [e₀, Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA0 : A = 0 := Subsingleton.elim _ _
    refine ⟨x, ?_, ?_⟩
    · rw [weightedNorm_eq_euclidNorm_mulVec hML, hLx, euclidNorm_apply, he₀_dot, Real.sqrt_one]
    · rw [hA0, weightedOpNorm_eq_opNorm_mul_inv hM hML hL]; simp

/-! ### 3. M-Orthogonality and Invariance of `‖A‖_{M,2}` (Proposition 3.1) -/

/-- A square matrix `V` is `M`-orthogonal if `Vᵀ * M * V = 1` (Proposition 3.1). -/
def IsMOrthogonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Vᵀ * M * V = 1
/-- Definitional expansion of `IsMOrthogonal`. -/
theorem isMOrthogonal_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    IsMOrthogonal M V ↔ Vᵀ * M * V = 1 := by rfl
@[simp] theorem isMOrthogonal_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : IsMOrthogonal M V ↔ Vᵀ * M * V = 1 := by rfl

/-- Every `M`-orthogonal matrix is invertible (`IsUnit V`). -/
theorem IsMOrthogonal.isUnit {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ} (hV : IsMOrthogonal M V) :
    IsUnit V := by
  have hdet : (Vᵀ * M * V).det = 1 := by rw [(isMOrthogonal_iff M V).mp hV, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  exact (Matrix.isUnit_iff_isUnit_det V).mpr (Ne.isUnit fun h0 ↦ by simp [h0] at hdet)
/-- If `V` is `M`-orthogonal, then `M` is invertible (`IsUnit M`). -/
theorem IsMOrthogonal.isUnit_weight {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsMOrthogonal M V) : IsUnit M := by
  have hdet : (Vᵀ * M * V).det = 1 := by rw [(isMOrthogonal_iff M V).mp hV, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit fun h0 ↦ by simp [h0] at hdet)

/-- If `Vᵀ * M * V = 1`, then `V * Vᵀ = M⁻¹` (line 312). -/
theorem IsMOrthogonal.mul_transpose_eq_inv {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsMOrthogonal M V) : V * Vᵀ = M⁻¹ := by
  have hV_mul_inv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_det_of_isUnit hV.isUnit)
  have h1 : V * Vᵀ * M = 1 := by
    calc V * Vᵀ * M = V * Vᵀ * M * (V * V⁻¹) := by rw [hV_mul_inv, Matrix.mul_one]
      _ = V * (Vᵀ * M * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(isMOrthogonal_iff M V).mp hV, Matrix.mul_one, hV_mul_inv]
  calc V * Vᵀ = (V * Vᵀ * M) * M⁻¹ := by
        conv_lhs =>
          rw [← Matrix.mul_one (V * Vᵀ),
            ← Matrix.mul_nonsing_inv M (isUnit_det_of_isUnit hV.isUnit_weight), ← Matrix.mul_assoc]
    _ = M⁻¹ := by rw [h1, Matrix.one_mul]

/-- `M`-orthogonal matrices preserve inner products: `⟨V x, V y⟩_M = ⟨x, y⟩₂`. -/
theorem IsMOrthogonal.weightedInner_mulVec {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsMOrthogonal M V) (x y : Fin n → ℝ) :
    weightedInner M (V *ᵥ x) (V *ᵥ y) = dotProduct x y := by
  have hVtMtV : Vᵀ * Mᵀ * V = 1 := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using
      congrArg Matrix.transpose ((isMOrthogonal_iff M V).mp hV)
  rw [weightedInner_apply, Matrix.mulVec_mulVec, dotProduct_mulVec_comm, Matrix.mulVec_mulVec,
    Matrix.transpose_mul, hVtMtV, Matrix.one_mulVec, dotProduct_comm]
/-- `M`-orthogonal matrices are isometries from `(ℝⁿ, ‖·‖₂)` to `(ℝⁿ, ‖·‖_M)`. -/
theorem IsMOrthogonal.weightedNorm_mulVec {n : ℕ} {M V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsMOrthogonal M V) (x : Fin n → ℝ) : weightedNorm M (V *ᵥ x) = euclidNorm x := by
  rw [weightedNorm_apply, hV.weightedInner_mulVec, euclidNorm_apply]

/-- **Proposition 3.1**: if `Uᵀ * U = 1` and `Vᵀ * M * V = 1`,
then `‖Uᵀ A V‖₂ = ‖A‖_{M,2}`. -/
theorem opNorm_transpose_mul_eq_weightedOpNorm {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsMOrthogonal M V) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(Uᵀ * A * V).toEuclideanLin.toContinuousLinearMap‖ = weightedOpNorm M A := by
  have hU_iso : ∀ z : Fin m → ℝ, euclidNorm (Uᵀ *ᵥ z) = euclidNorm z := fun z ↦ by
    rw [euclidNorm_apply, dotProduct_mulVec_comm, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, mul_eq_one_comm.mp hU, Matrix.one_mulVec, euclidNorm_apply]
  have h1_op : weightedOpNorm (1 : Matrix (Fin n) (Fin n) ℝ) (Uᵀ * A * V) =
      ‖(Uᵀ * A * V).toEuclideanLin.toContinuousLinearMap‖ := by
    simpa using weightedOpNorm_eq_opNorm_mul_inv (one_posDef n) (by simp) isUnit_one (Uᵀ * A * V)
  have hw1 : ∀ x : Fin n → ℝ, weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) x = euclidNorm x :=
    fun x ↦ by simp [weightedNorm, weightedInner, euclidNorm]
  rw [← h1_op, weightedOpNorm_def, weightedOpNorm_def]
  have hV_mul_inv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_det_of_isUnit hV.isUnit)
  have hV_inv_mul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_det_of_isUnit hV.isUnit)
  congr 1; ext r; simp only [Set.mem_ofPred_eq, hw1]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : x = V⁻¹ *ᵥ (V *ᵥ x) := by rw [Matrix.mulVec_mulVec, hV_inv_mul, Matrix.one_mulVec]
    refine ⟨V *ᵥ x, fun hy0 ↦ hx (by rw [hx', hy0, Matrix.mulVec_zero]), ?_⟩
    rw [Matrix.mul_assoc Uᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hU_iso, ← hV.weightedNorm_mulVec x]
  · rintro ⟨y, hy, rfl⟩; let x : Fin n → ℝ := V⁻¹ *ᵥ y
    have hVx : V *ᵥ x = y := by rw [Matrix.mulVec_mulVec, hV_mul_inv, Matrix.one_mulVec]
    refine ⟨x, fun hx0 ↦ hy (by rw [← hVx, hx0, Matrix.mulVec_zero]), ?_⟩
    rw [Matrix.mul_assoc Uᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hVx, hU_iso, ← hV.weightedNorm_mulVec x, hVx]

/-! ### 4. Weighted Singular Value Decomposition (Theorem 3.1) -/

/-- A weighted singular value decomposition candidate of an `m × n` matrix, storing a square
left orthogonal matrix `U`, ordered singular values `s`, and square right `M`-orthogonal matrix
`V`. -/
@[ext] structure WeightedSVD (m n : ℕ) where
  /-- Left 2-orthogonal matrix `U ∈ ℝ^{m × m}`. -/
  U : Matrix (Fin m) (Fin m) ℝ
  /-- Ordered weighted singular values `σ₁ ≥ ⋯ ≥ σ_q ≥ 0`, `q = min m n`. -/
  s : Fin (min m n) → ℝ
  /-- Right `M`-orthogonal matrix `V ∈ ℝ^{n × n}`. -/
  V : Matrix (Fin n) (Fin n) ℝ

/-- The `m × n` rectangular diagonal matrix carrying `D.s` on the main diagonal. -/
def WeightedSVD.sigmaMatrix {m n : ℕ} (D : WeightedSVD m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0
/-- Definitional expansion of `WeightedSVD.sigmaMatrix`. -/
theorem WeightedSVD.sigmaMatrix_def {m n : ℕ} (D : WeightedSVD m n) : D.sigmaMatrix =
    Matrix.of fun i j ↦ if h : i.1 = j.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 := by
  rfl
@[simp] theorem WeightedSVD.sigmaMatrix_apply {m n : ℕ} (D : WeightedSVD m n) (i : Fin m)
    (j : Fin n) : D.sigmaMatrix i j =
      if h : i.1 = j.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 := by rfl

/-- Reconstructed matrix `U * Σ * Vᵀ * M` of a weighted SVD (Eq. 3.3). -/
def WeightedSVD.eval {m n : ℕ} (D : WeightedSVD m n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := D.U * D.sigmaMatrix * D.Vᵀ * M
/-- Definitional expansion of `WeightedSVD.eval`. -/
theorem WeightedSVD.eval_def {m n : ℕ} (D : WeightedSVD m n) (M : Matrix (Fin n) (Fin n) ℝ) :
    D.eval M = D.U * D.sigmaMatrix * D.Vᵀ * M := by rfl
@[simp]
theorem WeightedSVD.eval_apply {m n : ℕ} (D : WeightedSVD m n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : D.eval M i j = (D.U * D.sigmaMatrix * D.Vᵀ * M) i j := by rfl

/-- Predicate asserting that `D : WeightedSVD m n` is a weighted SVD of `A` with respect to `M`
(Theorem 3.1, Eq. `\eqref{wsvd}`). -/
def WeightedSVD.IsWeightedSVD {m n : ℕ} (D : WeightedSVD m n) (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  D.Uᵀ * D.U = 1 ∧ IsMOrthogonal M D.V ∧ (∀ i, 0 ≤ D.s i) ∧ Antitone D.s ∧
    D.Uᵀ * A * D.V = D.sigmaMatrix
/-- Definitional expansion of `WeightedSVD.IsWeightedSVD`. -/
theorem WeightedSVD.isWeightedSVD_def {m n : ℕ} (D : WeightedSVD m n)
    (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    D.IsWeightedSVD M A ↔ D.Uᵀ * D.U = 1 ∧ IsMOrthogonal M D.V ∧
      (∀ i, 0 ≤ D.s i) ∧ Antitone D.s ∧ D.Uᵀ * A * D.V = D.sigmaMatrix := by rfl
@[simp] theorem WeightedSVD.isWeightedSVD_iff {m n : ℕ} (D : WeightedSVD m n)
    (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    D.IsWeightedSVD M A ↔ D.Uᵀ * D.U = 1 ∧ IsMOrthogonal M D.V ∧
      (∀ i, 0 ≤ D.s i) ∧ Antitone D.s ∧ D.Uᵀ * A * D.V = D.sigmaMatrix := by rfl

private def WeightedSVD.toFullSVDOfCholesky {m n : ℕ} (D : WeightedSVD m n)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix.FullSVD m n := ⟨D.U, D.s, L * D.V⟩

private lemma WeightedSVD.IsWeightedSVD.toFullSVDOfCholesky_isFullSVD {m n : ℕ}
    {D : WeightedSVD m n} {M L : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (hML : M = Lᵀ * L) (hL : IsUnit L) :
    (D.toFullSVDOfCholesky L).IsFullSVD (A * L⁻¹) := by
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨hU, hV, hs, hanti, hdiag⟩
  have hUorth : D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr hU
  have hLV_gram : (L * D.V)ᵀ * (L * D.V) = 1 := by
    calc (L * D.V)ᵀ * (L * D.V) = D.Vᵀ * M * D.V := by
          rw [hML]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := (isMOrthogonal_iff M D.V).mp hV
  have hVorth : (L * D.V) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hLV_gram
  have hUU : D.U * D.Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hLt_det : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_det_of_isUnit hL
  have hV_inv : D.V * D.Vᵀ * Lᵀ = L⁻¹ := by
    rw [hV.mul_transpose_eq_inv, hML, Matrix.mul_inv_rev, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Lᵀ hLt_det, Matrix.mul_one]
  have heval : A * L⁻¹ = (D.toFullSVDOfCholesky L).eval := by
    rw [Matrix.FullSVD.eval_def]; dsimp [WeightedSVD.toFullSVDOfCholesky]
    have hsig : D.sigmaMatrix = (⟨D.U, D.s, L * D.V⟩ : Matrix.FullSVD m n).sigmaMatrix := by
      ext i j; simp [WeightedSVD.sigmaMatrix_apply, Matrix.FullSVD.sigmaMatrix_apply]
    rw [← hsig, ← hdiag, Matrix.transpose_mul]
    calc A * L⁻¹ = (D.U * D.Uᵀ) * A * (D.V * D.Vᵀ * Lᵀ) := by rw [hUU, hV_inv, Matrix.one_mul]
      _ = D.U * (D.Uᵀ * A * D.V) * (D.Vᵀ * Lᵀ) := by simp only [Matrix.mul_assoc]
  exact ⟨hUorth, hVorth, hs, hanti, heval⟩

/-- **Theorem 3.1**: every `A ∈ ℝ^{m × n}` admits a weighted SVD with respect
to any symmetric positive definite `M ∈ ℝ^{n × n}`. -/
theorem exists_weightedSVD {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) : ∃ D : WeightedSVD m n, D.IsWeightedSVD M A := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  let D₀ : Matrix.FullSVD m n := Matrix.canonicalFullSVD (A * L⁻¹)
  rcases Matrix.isFullSVD_canonicalFullSVD (A * L⁻¹) with ⟨hUorth, hVorth, hs, hanti, heval⟩
  have hU : D₀.Uᵀ * D₀.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hUorth
  have hV₀ : D₀.Vᵀ * D₀.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVorth
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (isUnit_det_of_isUnit hL)
  let D : WeightedSVD m n := ⟨D₀.U, D₀.s, L⁻¹ * D₀.V⟩
  have hVMV : IsMOrthogonal M D.V := by
    rw [isMOrthogonal_iff]; dsimp [D]
    calc (L⁻¹ * D₀.V)ᵀ * M * (L⁻¹ * D₀.V)
        = D₀.Vᵀ * (L * L⁻¹)ᵀ * (L * L⁻¹) * D₀.V := by
            rw [hML, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = D₀.Vᵀ * D₀.V := by rw [hL_mul_inv, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hV₀
  have hdiag : D.Uᵀ * A * D.V = D.sigmaMatrix := by
    have hsig : D.sigmaMatrix = D₀.sigmaMatrix := by
      ext i j; dsimp [D]; simp [WeightedSVD.sigmaMatrix_apply]
    dsimp [D]
    rw [hsig, ← Matrix.mul_assoc (D₀.Uᵀ * A), Matrix.mul_assoc D₀.Uᵀ A L⁻¹, heval,
      Matrix.FullSVD.eval_def]
    calc D₀.Uᵀ * (D₀.U * D₀.sigmaMatrix * D₀.Vᵀ) * D₀.V
        = (D₀.Uᵀ * D₀.U) * D₀.sigmaMatrix * (D₀.Vᵀ * D₀.V) := by simp only [Matrix.mul_assoc]
      _ = D₀.sigmaMatrix := by rw [hU, hV₀, Matrix.one_mul, Matrix.mul_one]
  exact ⟨D, (WeightedSVD.isWeightedSVD_iff D M A).mpr ⟨hU, hVMV, hs, hanti, hdiag⟩⟩

/-- Canonical choice of weighted SVD of `A` with respect to `hM : M.PosDef`. -/
noncomputable def canonicalWeightedSVD {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) : WeightedSVD m n := (exists_weightedSVD hM A).choose
/-- Definitional expansion of `canonicalWeightedSVD`. -/
theorem canonicalWeightedSVD_def {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    canonicalWeightedSVD hM A = (exists_weightedSVD hM A).choose := by rfl
/-- `canonicalWeightedSVD hM A` is a valid weighted SVD of `A` with respect to `M`. -/
theorem isWeightedSVD_canonicalWeightedSVD {m n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) :
    (canonicalWeightedSVD hM A).IsWeightedSVD M A := (exists_weightedSVD hM A).choose_spec

/-- **Equation 3.3**: `A = U * Σ * Vᵀ * M`. -/
theorem WeightedSVD.IsWeightedSVD.eq_eval {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) : A = D.eval M := by
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨hU, hV, _, _, hdiag⟩
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_det_of_isUnit hV.isUnit_weight)
  rw [WeightedSVD.eval_def, ← hdiag]
  calc A = (D.U * D.Uᵀ) * A * (M⁻¹ * M) := by
        rw [mul_eq_one_comm.mp hU, hM_inv_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (D.U * D.Uᵀ) * A * (D.V * D.Vᵀ * M) := by rw [hV.mul_transpose_eq_inv]
    _ = D.U * (D.Uᵀ * A * D.V) * D.Vᵀ * M := by simp only [Matrix.mul_assoc]

/-- Positivity of the `i`-th weighted singular value characterizes `(i : ℕ) < A.rank`. -/
theorem WeightedSVD.IsWeightedSVD.pos_singularValue_iff_lt_rank {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (i : Fin (min m n)) : 0 < D.s i ↔ (i : ℕ) < A.rank := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  have hFull := hD.toFullSVDOfCholesky_isFullSVD hML hL
  have hrank : (A * L⁻¹).rank = A.rank := by
    refine le_antisymm (Matrix.rank_mul_le_left A L⁻¹) ?_
    have hA_eq : A = (A * L⁻¹) * L := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul L (isUnit_det_of_isUnit hL), Matrix.mul_one]
    conv_lhs => rw [hA_eq]
    exact Matrix.rank_mul_le_left (A * L⁻¹) L
  simpa [WeightedSVD.toFullSVDOfCholesky, hrank] using
    hFull.toOrderedThinSVD.singularValues_pos_iff_lt_rank i

/-- Non-positivity of `D.s i` when `A.rank ≤ (i : ℕ)`. -/
theorem WeightedSVD.IsWeightedSVD.singularValue_eq_zero_of_rank_le {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) {i : Fin (min m n)} (hi : A.rank ≤ (i : ℕ)) : D.s i = 0 := by
  have hnot : ¬ 0 < D.s i := by rw [hD.pos_singularValue_iff_lt_rank hM i]; exact not_lt.mpr hi
  exact le_antisymm (not_lt.mp hnot) (((WeightedSVD.isWeightedSVD_iff D M A).mp hD).2.2.1 i)

/-- The leading weighted singular value `σ₁` equals `‖A‖_{M,2}` whenever `0 < min m n`. -/
theorem WeightedSVD.IsWeightedSVD.singularValue_zero_eq_weightedOpNorm {m n : ℕ}
    {D : WeightedSVD m n} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsWeightedSVD M A) (h0 : 0 < min m n) :
    D.s ⟨0, h0⟩ = weightedOpNorm M A := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  rw [weightedOpNorm_eq_opNorm_mul_inv hM hML hL]
  simpa [WeightedSVD.toFullSVDOfCholesky] using
    (hD.toFullSVDOfCholesky_isFullSVD hML hL).toOrderedThinSVD.singularValues_zero_eq_l2_opNorm h0

/-- **Equation 3.4** for all `i : Fin (min m n)`: `A *ᵥ vᵢ = σᵢ • uᵢ`. -/
theorem WeightedSVD.IsWeightedSVD.mulVec_col_V_of_lt_min {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (i : Fin (min m n)) :
    A *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) =
      D.s i • (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  have hcol : (fun j ↦ (L * D.V) j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) =
      L *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) := by
    ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hstep := (hD.toFullSVDOfCholesky_isFullSVD hML hL).toOrderedThinSVD.1.mulVec_col_V i
  dsimp [WeightedSVD.toFullSVDOfCholesky, Matrix.FullSVD.toThin_U,
    Matrix.FullSVD.toThin_V, Fin.castLE] at hstep
  rwa [hcol, mul_inv_mulVec_mulVec A hL] at hstep

/-- **Equation 3.4**: `A vᵢ = σᵢ uᵢ`. -/
theorem WeightedSVD.IsWeightedSVD.mulVec_col_V_eq {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (i : Fin (min m n)) :
    A *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) =
      D.s i • (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) :=
  hD.mulVec_col_V_of_lt_min hM i

/-- Null action `A vⱼ = 0` for every right singular vector index `j : Fin n` with `A.rank ≤ j`. -/
theorem WeightedSVD.IsWeightedSVD.mulVec_col_V_eq_zero {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) {j : Fin n} (hj : A.rank ≤ (j : ℕ)) :
    A *ᵥ (fun r ↦ D.V r j) = 0 := by
  by_cases hjm : j.1 < m
  · let i : Fin (min m n) := ⟨j.1, Nat.lt_min.2 ⟨hjm, j.2⟩⟩
    have hs0 : D.s i = 0 := hD.singularValue_eq_zero_of_rank_le hM (i := i) hj
    simpa [i, hs0] using hD.mulVec_col_V_of_lt_min hM i
  · have hV_col : (D.Vᵀ * M) *ᵥ (fun r ↦ D.V r j) = Pi.single j 1 := by
      ext k
      have hentry := congrFun (congrFun
        ((isMOrthogonal_iff M D.V).mp ((WeightedSVD.isWeightedSVD_iff D M A).mp hD).2.1) k) j
      simpa [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Pi.single_apply, eq_comm] using hentry
    have hsig_col : D.sigmaMatrix *ᵥ (Pi.single j (1 : ℝ)) = 0 := by
      ext r; simp only [Matrix.mulVec, dotProduct, WeightedSVD.sigmaMatrix_apply, Pi.zero_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      split_ifs with hr
      · exact absurd (hr ▸ r.2) hjm
      · rfl
    rw [hD.eq_eval, WeightedSVD.eval_def, ← Matrix.mulVec_mulVec _ (D.U * D.sigmaMatrix * D.Vᵀ) M,
      ← Matrix.mulVec_mulVec _ (D.U * D.sigmaMatrix) D.Vᵀ, Matrix.mulVec_mulVec _ D.Vᵀ M, hV_col,
      ← Matrix.mulVec_mulVec _ D.U D.sigmaMatrix, hsig_col, Matrix.mulVec_zero]

/-- **Equation 3.5** for all `i : Fin (min m n)`: `Aᵀ *ᵥ uᵢ = σᵢ • (M *ᵥ vᵢ)`. -/
theorem WeightedSVD.IsWeightedSVD.transpose_mulVec_col_U_of_lt_min {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (i : Fin (min m n)) :
    Aᵀ *ᵥ (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) =
      D.s i • (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)) := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  have hcol : (fun j ↦ (L * D.V) j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) =
      L *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) := by
    ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hLt_mul_inv : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L (isUnit_det_of_isUnit hL),
      Matrix.transpose_one]
  have hstep := congrArg (fun z ↦ Lᵀ *ᵥ z)
    ((hD.toFullSVDOfCholesky_isFullSVD hML hL).toOrderedThinSVD.1.transpose_mulVec_col_U i)
  dsimp [WeightedSVD.toFullSVDOfCholesky, Matrix.FullSVD.toThin_U,
    Matrix.FullSVD.toThin_V, Fin.castLE] at hstep
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hLt_mul_inv, Matrix.one_mul,
    hcol, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hML] at hstep
  exact hstep

/-- **Equation 3.5**: `Aᵀ uᵢ = σᵢ M vᵢ`. -/
theorem WeightedSVD.IsWeightedSVD.transpose_mulVec_col_U_eq {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (i : Fin (min m n)) :
    Aᵀ *ᵥ (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) =
      D.s i • (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)) :=
  hD.transpose_mulVec_col_U_of_lt_min hM i

/-- Left null action `Aᵀ uᵢ = 0` for `A.rank ≤ i`. -/
theorem WeightedSVD.IsWeightedSVD.transpose_mulVec_col_U_eq_zero {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) {i : Fin (min m n)} (hi : A.rank ≤ (i : ℕ)) :
    Aᵀ *ᵥ (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) = 0 := by
  rw [hD.transpose_mulVec_col_U_of_lt_min hM i, hD.singularValue_eq_zero_of_rank_le hM hi,
    zero_smul]

/-- Rank-one WSVD expansion `A = ∑_{i < r} σᵢ uᵢ vᵢᵀ M` (line 324). -/
theorem WeightedSVD.IsWeightedSVD.eq_sum_rankOne_wsvd {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) :
    A = ∑ i : Fin (min m n),
      if (i : ℕ) < A.rank then
        D.s i • Matrix.vecMulVec
          (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)
          (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩))
      else 0 := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  have hFull := hD.toFullSVDOfCholesky_isFullSVD hML hL
  have hA : A = (A * L⁻¹) * L := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul L (isUnit_det_of_isUnit hL), Matrix.mul_one]
  conv_lhs => rw [hA, hFull.toOrderedThinSVD.1.eq_sum_smul_vecMulVec, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < A.rank
  · simp only [hi, ↓reduceIte, Matrix.smul_mul]; congr 1; ext r c
    simp only [WeightedSVD.toFullSVDOfCholesky, Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V,
      Fin.castLE, Matrix.vecMulVec, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      id_eq, Matrix.mulVec, dotProduct, hML, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hs0 : D.s i = 0 := hD.singularValue_eq_zero_of_rank_le hM (not_lt.mp hi)
    simp [hi, WeightedSVD.toFullSVDOfCholesky, hs0]

/-- Range space characterization `ℛ(A) = span {u₁, ..., u_r}` (line 326). -/
theorem WeightedSVD.IsWeightedSVD.range_mulVecLin_eq_span_U {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) :
    LinearMap.range (Matrix.mulVecLin A) =
      Submodule.span ℝ (Set.range fun i : {i : Fin (min m n) // (i : ℕ) < A.rank} ↦
        fun r ↦ D.U r ⟨i.1.1, lt_of_lt_of_le i.1.2 (min_le_left m n)⟩) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hAx : A *ᵥ x = ∑ i : Fin (min m n),
        (if (i : ℕ) < A.rank then
          D.s i • Matrix.vecMulVec
            (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)
            (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩))
        else 0) *ᵥ x := by rw [← Matrix.sum_mulVec, ← hD.eq_sum_rankOne_wsvd hM]
    rw [Matrix.mulVecLin_apply, hAx]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < A.rank
    · simp only [hi, ↓reduceIte, Matrix.smul_mulVec]
      have hvec : Matrix.vecMulVec
          (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)
          (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)) *ᵥ x =
          dotProduct (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)) x •
            (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) := by
        ext r; simp only [Matrix.vecMulVec, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring
      rw [hvec, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · simp [hi]
  · rw [Submodule.span_le]; rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hpos : 0 < D.s i := (hD.pos_singularValue_iff_lt_rank hM i).mpr hi
    refine ⟨(D.s i)⁻¹ • (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hD.mulVec_col_V_eq hM i, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hpos), one_smul]

/-- Null space characterization `𝒩(A) = span {v_{r+1}, ..., v_n}` (line 327). -/
theorem WeightedSVD.IsWeightedSVD.ker_mulVecLin_eq_span_V {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) :
    LinearMap.ker (Matrix.mulVecLin A) =
      Submodule.span ℝ (Set.range fun j : {j : Fin n // A.rank ≤ (j : ℕ)} ↦
        fun r ↦ D.V r j.1) := by
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨_, hV, _, _, hdiag⟩
  refine le_antisymm ?_ ?_
  · intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    let c : Fin n → ℝ := (D.Vᵀ * M) *ᵥ x
    have hV_mul : D.V * (D.Vᵀ * M) = 1 := by
      rw [← Matrix.mul_assoc, hV.mul_transpose_eq_inv,
        Matrix.nonsing_inv_mul M (isUnit_det_of_isUnit hV.isUnit_weight)]
    have hx_expand : x = ∑ j : Fin n, c j • (fun r ↦ D.V r j) := by
      have hxV : x = D.V *ᵥ c := by dsimp [c]; rw [Matrix.mulVec_mulVec, hV_mul, Matrix.one_mulVec]
      ext r; rw [hxV]; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hc_zero : ∀ j : Fin n, (j : ℕ) < A.rank → c j = 0 := by
      intro j hj
      have hr_le : A.rank ≤ min m n :=
        le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
      have hj_min : (j : ℕ) < min m n := lt_of_lt_of_le hj hr_le
      have hpos : 0 < D.s ⟨j.1, hj_min⟩ :=
        (hD.pos_singularValue_iff_lt_rank hM ⟨j.1, hj_min⟩).mpr hj
      have hsig_c : D.sigmaMatrix *ᵥ c = 0 := by
        calc D.sigmaMatrix *ᵥ c = (D.Uᵀ * A * D.V) *ᵥ ((D.Vᵀ * M) *ᵥ x) := by rw [hdiag]
          _ = ((D.Uᵀ * A) * (D.V * (D.Vᵀ * M))) *ᵥ x := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (D.Uᵀ * A)]
          _ = (D.Uᵀ * A) *ᵥ x := by rw [hV_mul, Matrix.mul_one]
          _ = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      have hentry := congrFun hsig_c ⟨j.1, lt_of_lt_of_le hj_min (min_le_left m n)⟩
      simp only [Matrix.mulVec, dotProduct, WeightedSVD.sigmaMatrix_apply, Pi.zero_apply] at hentry
      rw [Finset.sum_eq_single j] at hentry
      · simp only [↓reduceDIte] at hentry
        exact (mul_eq_zero.mp hentry).resolve_left (ne_of_gt hpos)
      · intro k _ hk; simp [show j.1 ≠ k.1 from fun h ↦ hk (Fin.ext h).symm]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    rw [hx_expand]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : A.rank ≤ (j : ℕ)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rw [hc_zero j (not_le.mp hj), zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨⟨j, hj⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hD.mulVec_col_V_eq_zero hM hj

/-! ### 5. Weighted Eckart–Young–Mirsky Low-Rank Approximation (Theorem 3.2) -/

/-- Rank-`k` WSVD approximation `A_k = ∑_{i=1}^k σᵢ uᵢ vᵢᵀ M` (Theorem 3.2, line 338). -/
def weightedRankKApprox {m n : ℕ} (D : WeightedSVD m n) (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  ∑ i : Fin (min m n),
    if (i : ℕ) < k then
      D.s i • Matrix.vecMulVec
        (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)
        (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩))
    else 0
/-- Definitional expansion of `weightedRankKApprox`. -/
theorem weightedRankKApprox_def {m n : ℕ} (D : WeightedSVD m n) (M : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) :
    weightedRankKApprox D M k =
      ∑ i : Fin (min m n),
        if (i : ℕ) < k then
          D.s i • Matrix.vecMulVec
            (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)
            (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩))
        else 0 := by rfl
@[simp]
theorem weightedRankKApprox_apply {m n : ℕ} (D : WeightedSVD m n) (M : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (r : Fin m) (c : Fin n) :
    weightedRankKApprox D M k r c =
      (∑ i : Fin (min m n),
        if (i : ℕ) < k then
          D.s i • Matrix.vecMulVec
            (fun row ↦ D.U row ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)
            (M *ᵥ (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩))
        else 0) r c := by rfl

private def rectDiag {p q : ℕ} (d : Fin (min p q) → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then d ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0

private lemma rectDiag_mulVec_apply {p q : ℕ} (d : Fin (min p q) → ℝ) (x : Fin q → ℝ) (r : Fin p) :
    (rectDiag d *ᵥ x) r =
      if hr : r.1 < q then d ⟨r.1, Nat.lt_min.2 ⟨r.2, hr⟩⟩ * x ⟨r.1, hr⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, rectDiag, Matrix.of_apply]
  by_cases hr : r.1 < q
  · simp only [hr, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨r.1, hr⟩]
    · simp
    · intro c _ hc; simp [show r.1 ≠ c.1 from fun h ↦ hc (Fin.ext h).symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hr, ↓reduceDIte]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with h
    · exact absurd (h ▸ c.2) hr
    · simp

private lemma rectDiag_mul_rectDiag {p q r : ℕ} (d₁ : Fin (min p q) → ℝ)
    (d₂ : Fin (min q r) → ℝ) :
    rectDiag d₁ * rectDiag d₂ =
      rectDiag fun idx : Fin (min p r) ↦
        if h : idx.1 < q then
          d₁ ⟨idx.1, Nat.lt_min.2 ⟨lt_of_lt_of_le idx.2 (min_le_left p r), h⟩⟩ *
            d₂ ⟨idx.1, Nat.lt_min.2 ⟨h, lt_of_lt_of_le idx.2 (min_le_right p r)⟩⟩
        else 0 := by
  ext i k; simp only [Matrix.mul_apply, rectDiag, Matrix.of_apply]
  by_cases hik : i.1 = k.1
  · by_cases hiq : i.1 < q
    · have hkq : k.1 < q := hik ▸ hiq
      simp only [hik, hkq, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i.1, hiq⟩]
      · simp [hik]
      · intro j _ hj; split_ifs with h1 h2
        · exact absurd (Fin.ext (hik.trans h1).symm) hj
        all_goals ring
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · have hkq : ¬ k.1 < q := hik ▸ hiq
      simp only [hik, hkq, ↓reduceDIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd ((hik.trans h1) ▸ j.2) hiq
      all_goals ring
  · simp only [hik, ↓reduceDIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2) hik
    all_goals ring

private lemma mul_rectDiag_mul_transpose_mul {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (d : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    U * rectDiag d * Vᵀ * M =
      ∑ i : Fin (min m n),
        d i • Matrix.vecMulVec
          (fun r ↦ U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)
          (Mᵀ *ᵥ (fun j ↦ V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)) := by
  ext r c; rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectDiag, Matrix.of_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hcol : ∀ j : Fin n,
      (∑ i_1 : Fin m, U r i_1 *
        if h : i_1.1 = j.1 then d ⟨i_1.1, Nat.lt_min.2 ⟨i_1.2, h ▸ j.2⟩⟩ else 0) =
      if hj : j.1 < min m n then
        U r ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩ * d ⟨j.1, hj⟩ else 0 := by
    intro j; by_cases hj : j.1 < min m n
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩]
      · simp
      · intro x _ hx; split_ifs with h
        · exact absurd (Fin.ext h) hx
        · ring
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h
      · exact absurd (h ▸ Nat.lt_min.2 ⟨x.2, h ▸ j.2⟩) hj
      · ring
  simp_rw [hcol, Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [mul_assoc, ← Finset.mul_sum]
  let f : ℕ → ℝ := fun idx ↦
    if h : idx < min m n then
      d ⟨idx, h⟩ * (U r ⟨idx, lt_of_lt_of_le h (min_le_left m n)⟩ *
        ∑ x : Fin n, M x c * V x ⟨idx, lt_of_lt_of_le h (min_le_right m n)⟩) else 0
  have hL : (∑ j : Fin n,
      (if hj : j.1 < min m n then
        U r ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩ * d ⟨j.1, hj⟩ else 0) *
      ∑ x : Fin n, V x j * M x c) = ∑ idx ∈ Finset.range n, f idx := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]; split_ifs with hj
    · rw [mul_comm (U r _), mul_assoc]; congr 2; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    · simp
  have hR : (∑ i : Fin (min m n),
      d i * (U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩ *
        ∑ x : Fin n, M x c * V x ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)) =
      ∑ idx ∈ Finset.range (min m n), f idx := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ by dsimp [f]; simp only [i.2, ↓reduceDIte]
  rw [hL, hR]
  refine (Finset.sum_subset (Finset.range_mono (min_le_right m n)) fun idx _ hnot ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hnot; dsimp [f]; simp [not_lt.mpr hnot]

private def WeightedSVD.sigmaTrunc {m n : ℕ} (D : WeightedSVD m n) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  rectDiag fun i : Fin (min m n) ↦ if (i : ℕ) < k then D.s i else 0

private lemma WeightedSVD.weightedRankKApprox_eq_mul_sigmaTrunc {m n : ℕ}
    (D : WeightedSVD m n) (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    weightedRankKApprox D M k = D.U * D.sigmaTrunc k * D.Vᵀ * Mᵀ := by
  rw [WeightedSVD.sigmaTrunc, mul_rectDiag_mul_transpose_mul, weightedRankKApprox_def]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- The rank-`k` WSVD approximation `weightedRankKApprox D M k` has rank at most `k`. -/
theorem WeightedSVD.rank_weightedRankKApprox_le {m n : ℕ} (D : WeightedSVD m n)
    (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : (weightedRankKApprox D M k).rank ≤ k := by
  rw [D.weightedRankKApprox_eq_mul_sigmaTrunc M k,
    Matrix.mul_assoc (D.U * D.sigmaTrunc k) D.Vᵀ Mᵀ,
    Matrix.mul_assoc D.U (D.sigmaTrunc k) (D.Vᵀ * Mᵀ)]
  refine le_trans (Matrix.rank_mul_le_right D.U _)
    (le_trans (Matrix.rank_mul_le_left (D.sigmaTrunc k) _) ?_)
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun r : Fin m ↦ if r.1 < k then 1 else 0
  have hP : P * D.sigmaTrunc k = D.sigmaTrunc k := by
    ext r c; rw [Matrix.diagonal_mul]; simp only [WeightedSVD.sigmaTrunc, rectDiag, Matrix.of_apply]
    by_cases hrk : r.1 < k <;> by_cases hrc : r.1 = c.1 <;> simp [hrk, hrc] <;> omega
  rw [← hP]; refine le_trans (Matrix.rank_mul_le_left P _) ?_
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun r : Fin m ↦ (if r.1 < k then (1 : ℝ) else 0) ≠ 0).card ≤
      (Finset.univ.filter fun r : Fin m ↦ r.1 < k).card := by
    refine Finset.card_le_card fun r hr ↦ ?_
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] using hr
  exact le_trans hcard (by rw [Fin.card_filter_val_lt]; exact Nat.min_le_right m k)

private lemma WeightedSVD.weightedOpNorm_one_rectDiag {m n : ℕ} (d : Fin (min m n) → ℝ)
    (hd0 : ∀ i, 0 ≤ d i) {k : ℕ} (hk : k < min m n)
    (hanti : ∀ ⦃i j : Fin (min m n)⦄, k ≤ (i : ℕ) → i ≤ j → d j ≤ d i)
    (hzero : ∀ i : Fin (min m n), (i : ℕ) < k → d i = 0) :
    weightedOpNorm (1 : Matrix (Fin n) (Fin n) ℝ) (rectDiag d) = d ⟨k, hk⟩ := by
  have hw1 : ∀ z : Fin n → ℝ, weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) z = euclidNorm z :=
    fun z ↦ by simp [weightedNorm, weightedInner, euclidNorm]
  have hle : weightedOpNorm (1 : Matrix (Fin n) (Fin n) ℝ) (rectDiag d) ≤ d ⟨k, hk⟩ := by
    refine weightedOpNorm_le_of_forall (one_posDef n) (hd0 ⟨k, hk⟩) fun x ↦ ?_; rw [hw1]
    refine (sq_le_sq₀ (euclidNorm_nonneg _)
      (mul_nonneg (hd0 ⟨k, hk⟩) (euclidNorm_nonneg _))).mp ?_
    rw [euclidNorm_sq, mul_pow, euclidNorm_sq, dotProduct, dotProduct, Finset.mul_sum]
    have hrow : ∀ r : Fin m,
        (rectDiag d *ᵥ x) r * (rectDiag d *ᵥ x) r ≤
          if hr : r.1 < n then d ⟨k, hk⟩ ^ 2 * (x ⟨r.1, hr⟩ * x ⟨r.1, hr⟩) else 0 := by
      intro r; rw [rectDiag_mulVec_apply]; by_cases hr : r.1 < n
      · simp only [hr, ↓reduceDIte]; by_cases hk_r : k ≤ r.1
        · have hsq : d ⟨r.1, Nat.lt_min.2 ⟨r.2, hr⟩⟩ ^ 2 ≤ d ⟨k, hk⟩ ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (hd0 _), abs_of_nonneg (hd0 _)]; exact hanti (le_refl k) hk_r)
          calc (d ⟨r.1, Nat.lt_min.2 ⟨r.2, hr⟩⟩ * x ⟨r.1, hr⟩) *
                (d ⟨r.1, Nat.lt_min.2 ⟨r.2, hr⟩⟩ * x ⟨r.1, hr⟩)
              = d ⟨r.1, Nat.lt_min.2 ⟨r.2, hr⟩⟩ ^ 2 * (x ⟨r.1, hr⟩ * x ⟨r.1, hr⟩) := by ring
            _ ≤ d ⟨k, hk⟩ ^ 2 * (x ⟨r.1, hr⟩ * x ⟨r.1, hr⟩) :=
                mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _)
        · rw [hzero _ (not_le.mp hk_r), zero_mul, mul_zero]
          exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
      · simp [hr]
    refine le_trans (Finset.sum_le_sum fun r _ ↦ hrow r) ?_
    let g : ℕ → ℝ := fun idx ↦
      if h : idx < n then d ⟨k, hk⟩ ^ 2 * (x ⟨idx, h⟩ * x ⟨idx, h⟩) else 0
    have hsum_m : (∑ r : Fin m, if hr : r.1 < n then d ⟨k, hk⟩ ^ 2 * (x ⟨r.1, hr⟩ * x ⟨r.1, hr⟩)
        else 0) = ∑ idx ∈ Finset.range m, g idx := by rw [← Fin.sum_univ_eq_sum_range]
    have hsum_n : (∑ c : Fin n, d ⟨k, hk⟩ ^ 2 * (x c * x c)) = ∑ idx ∈ Finset.range n, g idx := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun c _ ↦ by simp [g]
    rw [hsum_m, hsum_n]; by_cases hmn : m ≤ n
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun idx _ _ ↦ ?_
      dsimp [g]; split_ifs <;> [exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _); exact le_rfl]
    · rw [Finset.sum_subset (Finset.range_mono (le_of_not_ge hmn))]
      intro idx _ hnot; rw [Finset.mem_range, not_lt] at hnot; simp [g, not_lt.mpr hnot]
  have hge : d ⟨k, hk⟩ ≤ weightedOpNorm (1 : Matrix (Fin n) (Fin n) ℝ) (rectDiag d) := by
    let ck : Fin n := ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩
    let rk : Fin m := ⟨k, lt_of_lt_of_le hk (min_le_left m n)⟩
    let ek : Fin n → ℝ := Pi.single ck 1
    have hw_ek : weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) ek = 1 := by
      rw [hw1, euclidNorm_apply]; simp [ek, dotProduct, Pi.single_apply]
    have hSek : rectDiag d *ᵥ ek = d ⟨k, hk⟩ • Pi.single rk 1 := by
      ext r; rw [rectDiag_mulVec_apply]; by_cases hr : r.1 < n
      · simp only [hr, ↓reduceDIte]; by_cases hrk : r.1 = k
        · have hck : (⟨r.1, hr⟩ : Fin n) = ck := Fin.ext hrk
          have hfin : (⟨r.1, Nat.lt_min.2 ⟨r.2, hr⟩⟩ : Fin (min m n)) = ⟨k, hk⟩ := Fin.ext hrk
          have hrk_eq : r = rk := Fin.ext hrk; dsimp [ek, rk]
          rw [hck, hfin, Pi.single_eq_same, mul_one, hrk_eq, Pi.single_eq_same, mul_one]
        · have hck : (⟨r.1, hr⟩ : Fin n) ≠ ck := fun h ↦ hrk (congrArg Fin.val h)
          have hrk_ne : r ≠ rk := fun h ↦ hrk (congrArg Fin.val h); dsimp [ek, rk]
          rw [Pi.single_eq_of_ne hck, mul_zero, Pi.single_eq_of_ne hrk_ne, mul_zero]
      · simp only [hr, ↓reduceDIte]
        have hrk_ne : r ≠ rk := fun h ↦ hr (h ▸ lt_of_lt_of_le hk (min_le_right m n))
        dsimp [rk]; rw [Pi.single_eq_of_ne hrk_ne, mul_zero]
    have h_op := euclidNorm_mulVec_le_weightedOpNorm (one_posDef n) (rectDiag d) ek
    rw [hw_ek, mul_one, hSek, euclidNorm_smul, abs_of_nonneg (hd0 ⟨k, hk⟩)] at h_op
    have h_rk : euclidNorm (Pi.single rk (1 : ℝ)) = 1 := by
      simp [euclidNorm, dotProduct, Pi.single_apply]
    rwa [h_rk, mul_one] at h_op
  exact le_antisymm hle hge

/-- **Theorem 3.2 (Upper bound / attainment)**: for `hk : k < min m n`, the approximation error
`‖A - weightedRankKApprox D M k‖_{M,2}` equals `D.s ⟨k, hk⟩`. -/
theorem WeightedSVD.IsWeightedSVD.weightedOpNorm_sub_weightedRankKApprox {m n : ℕ}
    {D : WeightedSVD m n} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsWeightedSVD M A) {k : ℕ} (hk : k < min m n) :
    weightedOpNorm M (A - weightedRankKApprox D M k) = D.s ⟨k, hk⟩ := by
  obtain ⟨L, _, _, hML, hL⟩ := exists_cholesky_upper_isUnit hM
  have hFull := hD.toFullSVDOfCholesky_isFullSVD hML hL
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨hU, _, hs, hanti, _⟩
  have hL_mul_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (isUnit_det_of_isUnit hL)
  let dTail : Fin (min m n) → ℝ := fun i ↦ if k ≤ (i : ℕ) then D.s i else 0
  have hS_eq : D.sigmaMatrix - D.sigmaTrunc k = rectDiag dTail := by
    ext r c; simp only [Matrix.sub_apply, WeightedSVD.sigmaMatrix_apply, WeightedSVD.sigmaTrunc,
      rectDiag, Matrix.of_apply, dTail]
    by_cases hrc : r.1 = c.1
    · simp only [hrc, ↓reduceDIte]; split_ifs with h1 h2 <;> simp_all; omega
    · simp [hrc]
  have hMt : Mᵀ = M := by simpa using hM.1.eq
  have htrunc_mul : weightedRankKApprox D M k * L⁻¹ = D.U * D.sigmaTrunc k * (L * D.V)ᵀ := by
    rw [D.weightedRankKApprox_eq_mul_sigmaTrunc M k, hMt, Matrix.transpose_mul]
    calc D.U * D.sigmaTrunc k * D.Vᵀ * M * L⁻¹
        = D.U * D.sigmaTrunc k * (D.Vᵀ * Lᵀ) * (L * L⁻¹) := by
            rw [hML]; simp only [Matrix.mul_assoc]
      _ = D.U * D.sigmaTrunc k * (D.Vᵀ * Lᵀ) := by rw [hL_mul_inv, Matrix.mul_one]
  have hdiff : (A - weightedRankKApprox D M k) * L⁻¹ =
      (D.Uᵀ)ᵀ * rectDiag dTail * (L * D.V)ᵀ := by
    rw [Matrix.sub_mul, hFull.2.2.2.2, Matrix.FullSVD.eval_def, htrunc_mul,
      Matrix.transpose_transpose]; dsimp [WeightedSVD.toFullSVDOfCholesky]
    have hsig : D.sigmaMatrix = (⟨D.U, D.s, L * D.V⟩ : Matrix.FullSVD m n).sigmaMatrix := by
      ext i j; simp [WeightedSVD.sigmaMatrix_apply, Matrix.FullSVD.sigmaMatrix_apply]
    rw [← hsig, ← Matrix.sub_mul, ← Matrix.mul_sub, hS_eq]
  have hUt_gram : (D.Uᵀ)ᵀ * D.Uᵀ = 1 := by
    rw [Matrix.transpose_transpose, mul_eq_one_comm.mp hU]
  have hLV_orth : IsMOrthogonal (1 : Matrix (Fin n) (Fin n) ℝ) (L * D.V)ᵀ := by
    rw [isMOrthogonal_iff, Matrix.transpose_transpose, Matrix.mul_one]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hFull.2.1
  rw [weightedOpNorm_eq_opNorm_mul_inv hM hML hL, hdiff,
    opNorm_transpose_mul_eq_weightedOpNorm hUt_gram hLV_orth]
  have hdTail_eq : dTail ⟨k, hk⟩ = D.s ⟨k, hk⟩ := by simp [dTail]
  rw [← hdTail_eq]; refine WeightedSVD.weightedOpNorm_one_rectDiag dTail ?_ hk ?_ ?_
  · intro i; dsimp [dTail]; split_ifs <;> [exact hs i; exact le_rfl]
  · intro i j hik hij; have hjk : k ≤ (j : ℕ) := le_trans hik hij
    dsimp [dTail]; simp only [hik, hjk, ↓reduceIte]; exact hanti hij
  · intro i hi; simp [dTail, not_le.mpr hi]

/-- **Theorem 3.2 (Lower bound / optimality)**: for any `hk : k < A.rank` (hence
`hk_min : k < min m n`) and every matrix `X` with `X.rank ≤ k`,
`σ_{k+1} ≤ ‖A - X‖_{M,2}`. -/
theorem WeightedSVD.IsWeightedSVD.le_weightedOpNorm_sub_of_rank_le {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) {k : ℕ} (hk : k < A.rank) (X : Matrix (Fin m) (Fin n) ℝ)
    (hX : X.rank ≤ k) :
    D.s ⟨k, lt_of_lt_of_le hk
      (le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width))⟩ ≤
      weightedOpNorm M (A - X) := by
  have hr_le : A.rank ≤ min m n :=
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  have hk_min : k < min m n := lt_of_lt_of_le hk hr_le
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨hU, hV, hs, hanti, _⟩
  let W₀ : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (Matrix.mulVecLin X)
  have hW₀_dim : n ≤ k + Module.finrank ℝ W₀ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin X)
    rw [Module.finrank_pi, Fintype.card_fin] at hrk; change X.rank + Module.finrank ℝ W₀ = n at hrk
    omega
  let idxM : Fin (k + 1) → Fin (min m n) := fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_min⟩
  let idxR : Fin (k + 1) → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le (idxM i).2 (min_le_right m n)⟩
  let idxL : Fin (k + 1) → Fin m := fun i ↦ ⟨i.1, lt_of_lt_of_le (idxM i).2 (min_le_left m n)⟩
  let vCol : Fin (k + 1) → (Fin n → ℝ) := fun i j ↦ D.V j (idxR i)
  let uCol : Fin (k + 1) → (Fin m → ℝ) := fun i r ↦ D.U r (idxL i)
  have hVMV_assoc : D.Vᵀ * (M * D.V) = 1 := by
    rw [← Matrix.mul_assoc]; exact (isMOrthogonal_iff M D.V).mp hV
  have hv_ortho : ∀ i₁ i₂ : Fin (k + 1),
      weightedInner M (vCol i₁) (vCol i₂) = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    have hentry := congrFun (congrFun hVMV_assoc (idxR i₁)) (idxR i₂)
    have hval : idxR i₁ = idxR i₂ ↔ i₁ = i₂ := by simp [idxR, Fin.ext_iff]
    simpa [weightedInner_apply, vCol, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Matrix.one_apply, hval] using hentry
  have hu_ortho : ∀ i₁ i₂ : Fin (k + 1),
      dotProduct (uCol i₁) (uCol i₂) = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    have hentry := congrFun (congrFun hU (idxL i₁)) (idxL i₂)
    have hval : idxL i₁ = idxL i₂ ↔ i₁ = i₂ := by simp [idxL, Fin.ext_iff]
    simpa [uCol, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply,
      hval] using hentry
  have hv_linInd : LinearIndependent ℝ vCol := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hinner : weightedInner M (vCol i) (∑ j : Fin (k + 1), c j • vCol j) = 0 := by
      rw [hc, weightedInner_zero_right]
    have hsum : weightedInner M (vCol i) (∑ j : Fin (k + 1), c j • vCol j) = c i := by
      simp only [weightedInner_apply, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
        dotProduct_smul, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · have h1 := hv_ortho i i; simp only [↓reduceIte, weightedInner_apply] at h1; rw [h1, mul_one]
      · intro j _ hj; have h0 := hv_ortho i j
        simp only [hj.symm, ↓reduceIte, weightedInner_apply] at h0; rw [h0, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    linarith
  let V₀ : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range vCol)
  have hV₀_dim : Module.finrank ℝ V₀ = k + 1 := by
    rw [finrank_span_eq_card hv_linInd, Fintype.card_fin]
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq W₀ V₀
  have hsup_le : Module.finrank ℝ (W₀ ⊔ V₀ : Submodule ℝ (Fin n → ℝ)) ≤ n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (W₀ ⊔ V₀ : Submodule ℝ (Fin n → ℝ))
  have hinf_pos : 0 < Module.finrank ℝ (W₀ ⊓ V₀ : Submodule ℝ (Fin n → ℝ)) := by omega
  have hne_bot : (W₀ ⊓ V₀ : Submodule ℝ (Fin n → ℝ)) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hinf_pos; exact Nat.not_lt_zero 0 hinf_pos
  obtain ⟨z, hz_mem, hz_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨hzW, hzV⟩ := Submodule.mem_inf.mp hz_mem
  have hXz : X *ᵥ z = 0 := hzW
  rw [Submodule.mem_span_range_iff_exists_fun] at hzV; obtain ⟨c, rfl⟩ := hzV
  have hM_symm : M.IsSymm := by simpa [Matrix.IsSymm] using hM.1.eq
  have hnorm_z_sq : weightedNorm M (∑ i : Fin (k + 1), c i • vCol i) ^ 2 =
      ∑ i : Fin (k + 1), c i ^ 2 := by
    rw [weightedNorm_sq hM.posSemidef, weightedInner_apply, Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, ← weightedInner_apply, weightedInner_symm hM_symm]
    simp only [weightedInner_apply, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have h1 := hv_ortho i i; simp only [↓reduceIte, weightedInner_apply] at h1
      rw [h1, mul_one, sq]
    · intro j _ hj; have h0 := hv_ortho i j
      simp only [hj.symm, ↓reduceIte, weightedInner_apply] at h0; rw [h0, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hAz : (A - X) *ᵥ (∑ i : Fin (k + 1), c i • vCol i) =
      ∑ i : Fin (k + 1), (c i * D.s (idxM i)) • uCol i := by
    rw [Matrix.sub_mulVec, hXz, sub_zero, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hD.mulVec_col_V_of_lt_min hM (idxM i), smul_smul]
  have hnorm_Az_sq : euclidNorm ((A - X) *ᵥ (∑ i : Fin (k + 1), c i • vCol i)) ^ 2 =
      ∑ i : Fin (k + 1), (c i * D.s (idxM i)) ^ 2 := by
    rw [hAz, euclidNorm_sq, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, dotProduct_comm, dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have h1 := hu_ortho i i; simp only [↓reduceIte] at h1; rw [h1, mul_one, sq]
    · intro j _ hj; have h0 := hu_ortho i j
      simp only [hj.symm, ↓reduceIte] at h0; rw [h0, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hsum_le : D.s ⟨k, hk_min⟩ ^ 2 *
      weightedNorm M (∑ i : Fin (k + 1), c i • vCol i) ^ 2 ≤
      euclidNorm ((A - X) *ᵥ (∑ i : Fin (k + 1), c i • vCol i)) ^ 2 := by
    rw [hnorm_z_sq, hnorm_Az_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq_s : D.s ⟨k, hk_min⟩ ^ 2 ≤ D.s (idxM i) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (hs _), abs_of_nonneg (hs _)]
      exact hanti (Nat.lt_succ_iff.mp i.2)
    calc D.s ⟨k, hk_min⟩ ^ 2 * c i ^ 2
        ≤ D.s (idxM i) ^ 2 * c i ^ 2 := mul_le_mul_of_nonneg_right hsq_s (sq_nonneg _)
      _ = (c i * D.s (idxM i)) ^ 2 := by ring
  have hlin_le : D.s ⟨k, hk_min⟩ * weightedNorm M (∑ i : Fin (k + 1), c i • vCol i) ≤
      euclidNorm ((A - X) *ᵥ (∑ i : Fin (k + 1), c i • vCol i)) := by
    refine (sq_le_sq₀ (mul_nonneg (hs ⟨k, hk_min⟩) (weightedNorm_nonneg _ _))
      (euclidNorm_nonneg _)).mp ?_
    rw [mul_pow]; exact hsum_le
  have hop := euclidNorm_mulVec_le_weightedOpNorm hM (A - X) (∑ i : Fin (k + 1), c i • vCol i)
  have hpos_z : 0 < weightedNorm M (∑ i : Fin (k + 1), c i • vCol i) :=
    lt_of_le_of_ne (weightedNorm_nonneg _ _)
      (Ne.symm (mt (weightedNorm_eq_zero_iff hM _).mp hz_ne0))
  exact le_of_mul_le_mul_right (le_trans hlin_le hop) hpos_z

/-! ### 6. Minimum-M-Norm Least Squares and `A^{\dag_M}` (Theorem 3.3) -/

/-- The minimum-`M`-norm least-squares candidate `x_* = ∑_{i=1}^r ((uᵢᵀ b) / σᵢ) vᵢ`
(Theorem 3.3, line 383). -/
noncomputable def weightedMinNormLS {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) :
    Fin n → ℝ :=
  ∑ i : Fin (min m n),
    if 0 < D.s i then
      (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i) •
        (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
    else 0
/-- Definitional expansion of `weightedMinNormLS`. -/
theorem weightedMinNormLS_def {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) :
    weightedMinNormLS D b = ∑ i : Fin (min m n), if 0 < D.s i then
      (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i) •
        (fun j ↦ D.V j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) else 0 := by rfl
@[simp]
theorem weightedMinNormLS_apply {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) (j : Fin n) :
    weightedMinNormLS D b j = (∑ i : Fin (min m n), if 0 < D.s i then
      (dotProduct (fun r ↦ D.U r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩) b / D.s i) •
        (fun col ↦ D.V col ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) else 0) j := by rfl
/-- The `n × m` pseudoinverse singular value matrix `Σ^†` (line 418). -/
noncomputable def WeightedSVD.sigmaPinv {m n : ℕ} (D : WeightedSVD m n) :
    Matrix (Fin n) (Fin m) ℝ :=
  rectDiag fun i : Fin (min n m) ↦
    if 0 < D.s ⟨i.1, Nat.lt_min.2 ⟨lt_of_lt_of_le i.2 (min_le_right n m),
      lt_of_lt_of_le i.2 (min_le_left n m)⟩⟩ then
      (D.s ⟨i.1, Nat.lt_min.2 ⟨lt_of_lt_of_le i.2 (min_le_right n m),
        lt_of_lt_of_le i.2 (min_le_left n m)⟩⟩)⁻¹ else 0
/-- Definitional expansion of `WeightedSVD.sigmaPinv`. -/
theorem WeightedSVD.sigmaPinv_def {m n : ℕ} (D : WeightedSVD m n) :
    D.sigmaPinv = Matrix.of fun j i ↦ if h : j.1 = i.1 then
      if 0 < D.s ⟨j.1, Nat.lt_min.2 ⟨h ▸ i.2, j.2⟩⟩ then
        (D.s ⟨j.1, Nat.lt_min.2 ⟨h ▸ i.2, j.2⟩⟩)⁻¹ else 0 else 0 := by
  ext j i; simp only [WeightedSVD.sigmaPinv, rectDiag, Matrix.of_apply]
@[simp]
theorem WeightedSVD.sigmaPinv_apply {m n : ℕ} (D : WeightedSVD m n) (j : Fin n) (i : Fin m) :
    D.sigmaPinv j i = if h : j.1 = i.1 then
      if 0 < D.s ⟨j.1, Nat.lt_min.2 ⟨h ▸ i.2, j.2⟩⟩ then
        (D.s ⟨j.1, Nat.lt_min.2 ⟨h ▸ i.2, j.2⟩⟩)⁻¹ else 0 else 0 := by
  rw [WeightedSVD.sigmaPinv_def, Matrix.of_apply]
/-- The `M`-weighted generalized inverse `A^{\dag_M} = V * Σ^† * Uᵀ` (line 417). -/
noncomputable def WeightedSVD.weightedPinv {m n : ℕ} (D : WeightedSVD m n) :
    Matrix (Fin n) (Fin m) ℝ := D.V * D.sigmaPinv * D.Uᵀ
/-- Definitional expansion of `WeightedSVD.weightedPinv`. -/
theorem WeightedSVD.weightedPinv_def {m n : ℕ} (D : WeightedSVD m n) :
    D.weightedPinv = D.V * D.sigmaPinv * D.Uᵀ := by rfl
@[simp]
theorem WeightedSVD.weightedPinv_apply {m n : ℕ} (D : WeightedSVD m n) (j : Fin n) (i : Fin m) :
    D.weightedPinv j i = (D.V * D.sigmaPinv * D.Uᵀ) j i := by rfl
/-- Action of `A^{\dag_M}` on a vector `b` reproduces `weightedMinNormLS D b` (line 418). -/
theorem WeightedSVD.weightedPinv_mulVec {m n : ℕ} (D : WeightedSVD m n) (b : Fin m → ℝ) :
    D.weightedPinv *ᵥ b = weightedMinNormLS D b := by
  have hrew : D.weightedPinv = D.V * D.sigmaPinv * D.Uᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [WeightedSVD.weightedPinv_def, Matrix.mul_one]
  rw [hrew, WeightedSVD.sigmaPinv, mul_rectDiag_mul_transpose_mul, Matrix.transpose_one,
    Matrix.sum_mulVec, weightedMinNormLS_def]
  have hsum_cast : (∑ i : Fin (min n m),
      ((if 0 < D.s ⟨i.1, Nat.lt_min.2 ⟨lt_of_lt_of_le i.2 (min_le_right n m),
        lt_of_lt_of_le i.2 (min_le_left n m)⟩⟩ then
        (D.s ⟨i.1, Nat.lt_min.2 ⟨lt_of_lt_of_le i.2 (min_le_right n m),
          lt_of_lt_of_le i.2 (min_le_left n m)⟩⟩)⁻¹ else 0) • Matrix.vecMulVec
        (fun r ↦ D.V r ⟨i.1, lt_of_lt_of_le i.2 (min_le_left n m)⟩)
        ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ
          fun j ↦ D.U j ⟨i.1, lt_of_lt_of_le i.2 (min_le_right n m)⟩)) *ᵥ b) =
      ∑ i : Fin (min m n), ((if 0 < D.s i then (D.s i)⁻¹ else 0) • Matrix.vecMulVec
        (fun r ↦ D.V r ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
        (fun j ↦ D.U j ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩)) *ᵥ b := by
    refine Finset.sum_bij (fun i _ ↦ Fin.cast (min_comm n m) i)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
      (fun i _ ↦ ⟨Fin.cast (min_comm m n) i, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
    have hidx : (⟨i.1, Nat.lt_min.2 ⟨lt_of_lt_of_le i.2 (min_le_right n m),
        lt_of_lt_of_le i.2 (min_le_left n m)⟩⟩ : Fin (min m n)) = Fin.cast (min_comm n m) i :=
      Fin.ext rfl
    simp only [Matrix.one_mulVec, hidx, Fin.val_cast]
  rw [hsum_cast]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < D.s i
  · simp only [hi, ↓reduceIte, Matrix.smul_mulVec]; ext r
    simp only [Pi.smul_apply, Matrix.vecMulVec, Matrix.of_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp [hi]
/-- First generalized-inverse identity `A * A^{\dag_M} * A = A`. -/
theorem WeightedSVD.IsWeightedSVD.mul_weightedPinv_mul_self {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) : A * D.weightedPinv * A = A := by
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨hU, hV, hs, _, _⟩
  have hsig : D.sigmaMatrix * D.sigmaPinv * D.sigmaMatrix = D.sigmaMatrix := by
    change rectDiag D.s * D.sigmaPinv * rectDiag D.s = rectDiag D.s
    rw [WeightedSVD.sigmaPinv, rectDiag_mul_rectDiag, rectDiag_mul_rectDiag]; congr 1; ext i
    simp only [lt_of_lt_of_le i.2 (min_le_left m n), lt_of_lt_of_le i.2 (min_le_right m n),
      ↓reduceDIte]
    split_ifs with hpos
    · rw [mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
    · simp [le_antisymm (not_lt.mp hpos) (hs i)]
  have hVMV : D.Vᵀ * M * D.V = 1 := (isMOrthogonal_iff M D.V).mp hV
  calc A * D.weightedPinv * A = D.U * D.sigmaMatrix * (D.Vᵀ * M * D.V) * D.sigmaPinv *
        (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ * M := by
          rw [hD.eq_eval, WeightedSVD.eval_def, WeightedSVD.weightedPinv_def]
          simp only [Matrix.mul_assoc]
    _ = D.U * (D.sigmaMatrix * D.sigmaPinv * D.sigmaMatrix) * D.Vᵀ * M := by
          rw [hVMV, hU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = A := by rw [hsig, ← WeightedSVD.eval_def, ← hD.eq_eval]
/-- Symmetry of `A * A^{\dag_M}` (third Moore–Penrose condition holds for `A^{\dag_M}`). -/
theorem WeightedSVD.IsWeightedSVD.isSymm_mul_weightedPinv {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) : (A * D.weightedPinv).IsSymm := by
  have hVMV : D.Vᵀ * M * D.V = 1 :=
    (isMOrthogonal_iff M D.V).mp ((WeightedSVD.isWeightedSVD_iff D M A).mp hD).2.1
  have hprod : A * D.weightedPinv = D.U * (D.sigmaMatrix * D.sigmaPinv) * D.Uᵀ := by
    calc A * D.weightedPinv = D.U * D.sigmaMatrix * (D.Vᵀ * M * D.V) * D.sigmaPinv * D.Uᵀ := by
          rw [hD.eq_eval, WeightedSVD.eval_def, WeightedSVD.weightedPinv_def]
          simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * D.sigmaPinv) * D.Uᵀ := by
          rw [hVMV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hdiag_symm : (D.sigmaMatrix * D.sigmaPinv)ᵀ = D.sigmaMatrix * D.sigmaPinv := by
    change (rectDiag D.s * D.sigmaPinv)ᵀ = rectDiag D.s * D.sigmaPinv
    rw [WeightedSVD.sigmaPinv, rectDiag_mul_rectDiag]; ext r₁ r₂
    simp only [Matrix.transpose_apply, rectDiag, Matrix.of_apply]
    by_cases hr : r₁.1 = r₂.1
    · have hfin : r₁ = r₂ := Fin.ext hr; subst hfin; rfl
    · simp [hr, Ne.symm hr]
  rw [Matrix.IsSymm, hprod, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hdiag_symm]; simp only [Matrix.mul_assoc]
private lemma WeightedSVD.IsWeightedSVD.isLeastSquaresSol_weightedMinNormLS {m n : ℕ}
    {D : WeightedSVD m n} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) :
    Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b) (WithLp.toLp 2 (weightedMinNormLS D b)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]; rw [← D.weightedPinv_mulVec b]
  rcases (WeightedSVD.isWeightedSVD_iff D M A).mp hD with ⟨hU, hV, hs, _, _⟩
  have hVMV : D.Vᵀ * M * D.V = 1 := (isMOrthogonal_iff M D.V).mp hV
  have hMt : Mᵀ = M := by simpa using hM.1.eq
  have hAt : Aᵀ = M * D.V * D.sigmaMatrixᵀ * D.Uᵀ := by
    rw [hD.eq_eval, WeightedSVD.eval_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMt, Matrix.mul_assoc]
  have hsig : D.sigmaMatrixᵀ * D.sigmaMatrix * D.sigmaPinv = D.sigmaMatrixᵀ := by
    ext j i; simp only [Matrix.mul_apply, Matrix.transpose_apply, WeightedSVD.sigmaMatrix_apply,
      WeightedSVD.sigmaPinv_apply]
    by_cases hji : j.1 = i.1
    · have hmin : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hji ▸ j.2⟩
      rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le hmin (min_le_right m n)⟩]
      · rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le hmin (min_le_left m n)⟩]
        · simp only [↓reduceDIte, hji]; split_ifs with hpos
          · exact mul_inv_cancel_right₀ (ne_of_gt hpos) _
          · simp [le_antisymm (not_lt.mp hpos) (hs _)]
        · intro x _ hx; simp [show x.1 ≠ i.1 from fun h ↦ hx (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro c _ hc; simp [show c.1 ≠ i.1 from fun h ↦ hc (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [Ne.symm hji, ↓reduceDIte]; refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hci : c.1 = i.1
      · have hinner : ∑ x : Fin m,
            (if h : x.1 = j.1 then D.s ⟨x.1, Nat.lt_min.2 ⟨x.2, h ▸ j.2⟩⟩ else 0) *
              (if h : x.1 = c.1 then D.s ⟨x.1, Nat.lt_min.2 ⟨x.2, h ▸ c.2⟩⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans (h2.trans hci)) hji
          all_goals simp
        rw [hinner, zero_mul]
      · simp [hci]
  have hmat : Aᵀ * A * D.weightedPinv = Aᵀ := by
    calc Aᵀ * A * D.weightedPinv = M * D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix *
          (D.Vᵀ * M * D.V) * D.sigmaPinv * D.Uᵀ := by
            rw [hAt, hD.eq_eval, WeightedSVD.eval_def, WeightedSVD.weightedPinv_def]
            simp only [Matrix.mul_assoc]
      _ = M * D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix * D.sigmaPinv) * D.Uᵀ := by
            rw [hU, hVMV, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Aᵀ := by rw [hsig, ← hAt]
  rw [Matrix.mulVec_mulVec b (Aᵀ * A) D.weightedPinv, hmat]
/-- **Equation 3.6**: the set of all least-squares minimizers of
`min_{x ∈ ℝⁿ} ‖Ax - b‖₂` is `x_* + span {v_{r+1}, ..., v_n}`. -/
theorem WeightedSVD.IsWeightedSVD.weighted_ls_solution_set_iff {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b) (WithLp.toLp 2 x) ↔
      ∃ z ∈ Submodule.span ℝ (Set.range fun j : {j : Fin n // A.rank ≤ (j : ℕ)} ↦
        fun r ↦ D.V r j.1), x = weightedMinNormLS D b + z := by
  have hx0 := hD.isLeastSquaresSol_weightedMinNormLS hM b
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at hx0 ⊢
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hx0 ⊢
  rw [← hD.ker_mulVecLin_eq_span_V hM]; refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨x - weightedMinNormLS D b, ?_, (add_sub_cancel (weightedMinNormLS D b) x).symm⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hnorm_eq : (Aᵀ * A) *ᵥ (x - weightedMinNormLS D b) = 0 := by
      rw [Matrix.mulVec_sub, hx, hx0, sub_self]
    have hdot0 : dotProduct (A *ᵥ (x - weightedMinNormLS D b))
        (A *ᵥ (x - weightedMinNormLS D b)) = 0 := by
      rw [dotProduct_mulVec_comm, Matrix.mulVec_mulVec, hnorm_eq, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot0
  · rintro ⟨z, hz, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
    have hAAz : (Aᵀ * A) *ᵥ z = 0 := by rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, hAAz, add_zero, hx0]
/-- Pythagorean `M`-norm decomposition for any least-squares solution `x` (Eq. after
`\label{weightnorm_ls}`, line 412). -/
theorem WeightedSVD.IsWeightedSVD.weightedNorm_sq_eq_weightedMinNormLS_sq_add {m n : ℕ}
    {D : WeightedSVD m n} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsWeightedSVD M A) {b : Fin m → ℝ} {x : Fin n → ℝ}
    (hx : Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b) (WithLp.toLp 2 x)) :
    weightedNorm M x ^ 2 = weightedNorm M (weightedMinNormLS D b) ^ 2 +
      weightedNorm M (x - weightedMinNormLS D b) ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := (hD.weighted_ls_solution_set_iff hM b x).mp hx; rw [add_sub_cancel_left]
  have hVMV_assoc : D.Vᵀ * (M * D.V) = 1 := by
    rw [← Matrix.mul_assoc]
    exact (isMOrthogonal_iff M D.V).mp ((WeightedSVD.isWeightedSVD_iff D M A).mp hD).2.1
  have horth_col : ∀ (i : Fin (min m n)) (j : {j : Fin n // A.rank ≤ (j : ℕ)}), 0 < D.s i →
      weightedInner M (fun r ↦ D.V r ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩)
        (fun r ↦ D.V r j.1) = 0 := by
    intro i j hi
    have hi_lt : (i : ℕ) < A.rank := (hD.pos_singularValue_iff_lt_rank hM i).mp hi
    have hne : (⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩ : Fin n) ≠ j.1 := by
      intro heq; have hval : (i : ℕ) = j.1 := congrArg Fin.val heq; omega
    have hentry := congrFun (congrFun hVMV_assoc ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) j.1
    simpa [weightedInner_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Matrix.one_apply, hne] using hentry
  have horth : weightedInner M (weightedMinNormLS D b) z = 0 := by
    rw [weightedMinNormLS_def, weightedInner_apply, dotProduct_comm, dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs with hi
    · rw [dotProduct_smul, dotProduct_comm (M *ᵥ z), ← weightedInner_apply]
      have hspan : weightedInner M
          (fun r ↦ D.V r ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m n)⟩) z = 0 := by
        clear hx; induction hz using Submodule.span_induction with
        | mem y hy => rcases hy with ⟨j, rfl⟩; exact horth_col i j hi
        | zero => exact weightedInner_zero_right M _
        | add u v _ _ hu hv => rw [weightedInner_add_right, hu, hv, add_zero]
        | smul a u _ hu => rw [weightedInner_smul_right, hu, mul_zero]
      rw [hspan, smul_eq_mul, mul_zero]
    · exact dotProduct_zero _
  have hM_symm : M.IsSymm := by simpa [Matrix.IsSymm] using hM.1.eq
  have horth' : weightedInner M z (weightedMinNormLS D b) = 0 := by
    rw [weightedInner_symm hM_symm, horth]
  rw [weightedNorm_sq hM.posSemidef, weightedNorm_sq hM.posSemidef, weightedNorm_sq hM.posSemidef,
    weightedInner_add_left, weightedInner_add_right, weightedInner_add_right, horth, horth']
  ring
/-- **Theorem 3.3 (`\label{thm6}`, Eq. `\label{weightnorm_ls}`)**: `weightedMinNormLS D b` is
the unique least-squares solution to `min_{x ∈ ℝⁿ} ‖Ax - b‖₂` of minimum `‖·‖_M`-norm. -/
theorem WeightedSVD.IsWeightedSVD.existsUnique_min_weightedNorm_ls {m n : ℕ} {D : WeightedSVD m n}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsWeightedSVD M A) (b : Fin m → ℝ) :
    ∃! x : Fin n → ℝ, Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b) (WithLp.toLp 2 x) ∧
      ∀ y : Fin n → ℝ, Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b) (WithLp.toLp 2 y) →
        weightedNorm M x ≤ weightedNorm M y := by
  let x₀ := weightedMinNormLS D b
  have hx₀_ls : Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) :=
    hD.isLeastSquaresSol_weightedMinNormLS hM b
  have hx₀_min : ∀ y : Fin n → ℝ, Matrix.IsLeastSquaresSol A (WithLp.toLp 2 b) (WithLp.toLp 2 y) →
      weightedNorm M x₀ ≤ weightedNorm M y := by
    intro y hy; refine (sq_le_sq₀ (weightedNorm_nonneg _ _) (weightedNorm_nonneg _ _)).mp ?_
    rw [hD.weightedNorm_sq_eq_weightedMinNormLS_sq_add hM hy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨x₀, ⟨hx₀_ls, hx₀_min⟩, ?_⟩; rintro x ⟨hx_ls, hx_min⟩
  have hnorm_eq : weightedNorm M x = weightedNorm M x₀ :=
    le_antisymm (hx_min x₀ hx₀_ls) (hx₀_min x hx_ls)
  have hsq := hD.weightedNorm_sq_eq_weightedMinNormLS_sq_add hM hx_ls; rw [hnorm_eq] at hsq
  have hdiff_zero : weightedNorm M (x - x₀) = 0 := sq_eq_zero_iff.mp (by linarith)
  exact sub_eq_zero.mp ((weightedNorm_eq_zero_iff hM (x - x₀)).mp hdiff_zero)
/-- Concrete witness (line 420) showing `A^{\dag_M}` fails the fourth Moore–Penrose symmetry
condition `(A^{\dag_M} * A)ᵀ = A^{\dag_M} * A` in general (even when `M` is diagonal SPD). -/
theorem exists_weightedPinv_mul_not_symm :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (D : WeightedSVD 2 2),
      M.PosDef ∧ D.IsWeightedSVD M A ∧ (D.weightedPinv * A)ᵀ ≠ D.weightedPinv * A := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 4]]
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -4 / 5], ![2 / 5, 3 / 10]]
  let s : Fin (min 2 2) → ℝ := ![1, 0]
  let D : WeightedSVD 2 2 := ⟨U, s, V⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := D.eval M
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM_pos : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM_symm, fun x hx ↦ ?_⟩
    simp only [M, dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      have : 0 ≤ x 1 ^ 2 := sq_nonneg (x 1); linarith
    · have : 0 ≤ x 0 ^ 2 := sq_nonneg (x 0)
      have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; linarith
  have hV_orth : IsMOrthogonal M V := by
    rw [isMOrthogonal_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hD : D.IsWeightedSVD M A := by
    rw [WeightedSVD.isWeightedSVD_iff]; refine ⟨by simp [D, U], hV_orth, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [D, s]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [D, s]
    · dsimp [A, D, WeightedSVD.eval]
      have hM_mul_V : M * V = Matrix.of ![![(3 : ℝ) / 5, -4 / 5], ![8 / 5, 6 / 5]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hV_MV : Vᵀ * (M * V) = 1 := by
        rw [hM_mul_V]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      calc Uᵀ * (U * D.sigmaMatrix * Vᵀ * M) * V
          = D.sigmaMatrix * (Vᵀ * (M * V)) := by
              simp only [U, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = D.sigmaMatrix := by rw [hV_MV, Matrix.mul_one]
  refine ⟨M, A, D, hM_pos, hD, fun hsymm ↦ ?_⟩
  have h01 := congrFun (congrFun hsymm 0) 1; simp only [Matrix.transpose_apply] at h01
  have hval : (D.weightedPinv * A) 1 0 ≠ (D.weightedPinv * A) 0 1 := by
    dsimp [WeightedSVD.weightedPinv, A, WeightedSVD.eval, D, U, V, s]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply,
      WeightedSVD.sigmaMatrix_apply, WeightedSVD.sigmaPinv_apply,
      Fin.sum_univ_two, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact hval h01

end

end Papers.arxiv_2312_10403
