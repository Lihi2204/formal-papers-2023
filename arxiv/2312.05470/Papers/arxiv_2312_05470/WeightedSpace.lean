/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeightedProjection
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Diagonal Weighted Inner-Product Spaces, Adjoints, and Whitening

For finite-dimensional spaces `ι → ℝ` with strictly positive diagonal weight `π : ι → ℝ`, this
module develops the `π`-weighted inner product `⟨a, b⟩_π = aᵀ Π⁻¹ b`, weighted norm `‖a‖_π`,
whitening congruence `Π⁻¹/²` to `EuclideanSpace ℝ ι`, rectangular adjoint `A^* = Π_J Aᵀ Π_I⁻¹`,
whitening matrix conjugation `Π_I⁻¹/² A Π_J¹/²`, and `π`-self-adjoint matrices.

## Main declarations

* **Inner product, norm, whitening**: `Papers.arxiv_2312_05470.piInner`,
  `Papers.arxiv_2312_05470.piNorm`, `Papers.arxiv_2312_05470.piWhiten`,
  `Papers.arxiv_2312_05470.piUnwhiten`, `Papers.arxiv_2312_05470.piWhitenCLE`,
  `Papers.arxiv_2312_05470.inner_piWhiten`, `Papers.arxiv_2312_05470.norm_piWhiten`,
  `Papers.arxiv_2312_05470.piNorm_eq_weightedNorm`,
  `Papers.arxiv_2312_05470.piNorm_eq_clm_weightedNorm`,
  `Papers.arxiv_2312_05470.abs_piInner_le_piNorm_mul_piNorm`,
  `Papers.arxiv_2312_05470.piNorm_add_le`, `Papers.arxiv_2312_05470.piNorm_submatrix_le`.
* **Adjoint and self-adjointness**: `Papers.arxiv_2312_05470.piAdjoint`,
  `Papers.arxiv_2312_05470.piWhitenMat`, `Papers.arxiv_2312_05470.IsPiSelfAdjoint`,
  `Papers.arxiv_2312_05470.piInner_mulVec_right`,
  `Papers.arxiv_2312_05470.isPiSelfAdjoint_iff_piAdjoint`,
  `Papers.arxiv_2312_05470.isPiSelfAdjoint_iff_isHermitian_piWhitenMat`,
  `Papers.arxiv_2312_05470.IsPiSelfAdjoint.submatrix`.

## Source correspondence

Formalizes `main.tex` (§2 ) and `supplement.tex`
(§1 , §1.1 ,
§1.3 ).
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix RealInnerProductSpace
namespace Papers.arxiv_2312_05470

private lemma diag_mul_diag_eq_one {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    {u v : ι → K} (h : ∀ i, u i * v i = 1) : Matrix.diagonal u * Matrix.diagonal v = 1 := by
  rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ u i * v i) = fun _ ↦ 1 from funext h,
    Matrix.diagonal_one]
private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) : (Matrix.diagonal u)⁻¹ = Matrix.diagonal (fun i ↦ (u i)⁻¹) :=
  Matrix.inv_eq_right_inv (diag_mul_diag_eq_one fun i ↦ mul_inv_cancel₀ (hu i))
private lemma isUnit_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) : IsUnit (Matrix.diagonal u) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal]; exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i).isUnit

/-! ### 1. Weighted Inner Product, Weighted Norm, and Whitening Bridge -/
section WeightedInnerAndNorm
section InnerAndNorm
variable {ι : Type*} [Fintype ι]

/-- The `π`-weighted inner product `⟨a, b⟩_π = ∑ i, a i * b i / π i = aᵀ Π⁻¹ b`. -/
def piInner (π a b : ι → ℝ) : ℝ := ∑ i : ι, a i * b i / π i
theorem piInner_def (π a b : ι → ℝ) : piInner π a b = ∑ i : ι, a i * b i / π i := by rfl
theorem piInner_comm (π a b : ι → ℝ) : piInner π a b = piInner π b a :=
  Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem piInner_zero_left (π a : ι → ℝ) :
    piInner π 0 a = 0 := by simp [piInner_def]
@[simp, grind =] theorem piInner_zero_right (π a : ι → ℝ) :
    piInner π a 0 = 0 := by simp [piInner_def]
@[simp, grind =] theorem piInner_neg_right (π a b : ι → ℝ) :
    piInner π a (-b) = -piInner π a b := by simp [piInner_def, neg_div, Finset.sum_neg_distrib]
theorem piInner_add_left (π a₁ a₂ b : ι → ℝ) :
    piInner π (a₁ + a₂) b = piInner π a₁ b + piInner π a₂ b := by
  simp only [piInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem piInner_add_right (π a b₁ b₂ : ι → ℝ) :
    piInner π a (b₁ + b₂) = piInner π a b₁ + piInner π a b₂ := by
  rw [piInner_comm, piInner_add_left, piInner_comm π a b₁, piInner_comm π a b₂]
@[simp, grind =] theorem piInner_smul_left (π : ι → ℝ) (c : ℝ) (a b : ι → ℝ) :
    piInner π (c • a) b = c * piInner π a b := by
  simp only [piInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem piInner_smul_right (π : ι → ℝ) (c : ℝ) (a b : ι → ℝ) :
    piInner π a (c • b) = c * piInner π a b := by rw [piInner_comm, piInner_smul_left, piInner_comm]
theorem piInner_sum_left {κ : Type*} (π : ι → ℝ) (s : Finset κ) (a : κ → ι → ℝ) (b : ι → ℝ) :
    piInner π (∑ k ∈ s, a k) b = ∑ k ∈ s, piInner π (a k) b := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, piInner_add_left, ih, Finset.sum_insert hk]
theorem piInner_sum_right {κ : Type*} (π : ι → ℝ) (a : ι → ℝ) (s : Finset κ) (b : κ → ι → ℝ) :
    piInner π a (∑ k ∈ s, b k) = ∑ k ∈ s, piInner π a (b k) := by
  rw [piInner_comm, piInner_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ piInner_comm _ _ _
theorem piInner_single_left [DecidableEq ι] (π : ι → ℝ) (i : ι) (c : ℝ) (b : ι → ℝ) :
    piInner π (Pi.single i c) b = c * b i / π i := by simp [piInner_def, Pi.single_apply, ite_div]
theorem piInner_single_right [DecidableEq ι] (π a : ι → ℝ) (i : ι) (c : ℝ) :
    piInner π a (Pi.single i c) = a i * c / π i := by
  rw [piInner_comm, piInner_single_left, mul_comm]
theorem piInner_weight_left {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0) (b : ι → ℝ) :
    piInner π π b = ∑ i : ι, b i := Finset.sum_congr rfl fun i _ ↦ mul_div_cancel_left₀ _ (hπ i)
theorem piInner_weight_right {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0) (a : ι → ℝ) :
    piInner π a π = ∑ i : ι, a i := by rw [piInner_comm, piInner_weight_left hπ]
theorem piInner_eq_dotProduct_diagonal_inv [DecidableEq ι] (π a b : ι → ℝ) :
    piInner π a b = a ⬝ᵥ Matrix.diagonal (fun i ↦ (π i)⁻¹) *ᵥ b := by
  simp only [piInner_def, dotProduct, Matrix.mulVec_diagonal, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem piInner_self_nonneg {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (a : ι → ℝ) : 0 ≤ piInner π a a :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_self_nonneg _) (hπ i)
theorem piInner_self_pos {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {a : ι → ℝ} (ha : a ≠ 0) :
    0 < piInner π a a := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  exact Finset.sum_pos' (fun i _ ↦ div_nonneg (mul_self_nonneg _) (hπ i).le)
    ⟨i₀, Finset.mem_univ i₀, div_pos (mul_self_pos.mpr hi₀) (hπ i₀)⟩
@[simp, grind =] theorem piInner_self_eq_zero_iff {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {a : ι → ℝ} :
    piInner π a a = 0 ↔ a = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (piInner_self_pos hπ hne).ne' h0,
    fun ha ↦ ha ▸ piInner_zero_left π 0⟩
/-- Orthogonal block decomposition of `piInner` across `S : Finset ι` and its complement `Sᶜ`. -/
theorem piInner_submatrix_add_compl [DecidableEq ι] (π : ι → ℝ) (S : Finset ι) (a b : ι → ℝ) :
    piInner π a b = piInner (π ∘ Subtype.val) (fun i : S ↦ a i.1) (fun i : S ↦ b i.1) +
      piInner (π ∘ Subtype.val) (fun j : (Sᶜ : Finset ι) ↦ a j.1)
        (fun j : (Sᶜ : Finset ι) ↦ b j.1) := by
  simp only [piInner_def, Function.comp_apply]
  rw [Finset.sum_coe_sort S (fun i ↦ a i * b i / π i),
    Finset.sum_coe_sort Sᶜ (fun i ↦ a i * b i / π i), Finset.sum_add_sum_compl]
/-- The `π`-weighted norm `‖a‖_π = √⟨a, a⟩_π`. -/
def piNorm (π a : ι → ℝ) : ℝ := Real.sqrt (piInner π a a)
theorem piNorm_def (π a : ι → ℝ) : piNorm π a = Real.sqrt (piInner π a a) := by rfl
theorem piNorm_nonneg (π a : ι → ℝ) : 0 ≤ piNorm π a := Real.sqrt_nonneg _
theorem piNorm_sq {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (a : ι → ℝ) :
    piNorm π a ^ 2 = piInner π a a := Real.sq_sqrt (piInner_self_nonneg hπ a)
@[simp, grind =] theorem piNorm_zero (π : ι → ℝ) : piNorm π 0 = 0 := by simp [piNorm_def]
@[simp, grind =] theorem piNorm_neg (π a : ι → ℝ) : piNorm π (-a) = piNorm π a := by
  simp [piNorm_def, piInner_def]
@[simp, grind =] theorem piNorm_smul (π : ι → ℝ) (c : ℝ) (a : ι → ℝ) :
    piNorm π (c • a) = |c| * piNorm π a := by
  rw [piNorm_def, piInner_smul_left, piInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, piNorm_def]
theorem piNorm_weight {π : ι → ℝ} (hπ : ∀ i, 0 < π i) : piNorm π π = Real.sqrt (∑ i : ι, π i) := by
  rw [piNorm_def, piInner_weight_left (fun i ↦ (hπ i).ne')]
/-- If `π > 0` and `∑ i, π i = 1`, then `‖π‖_π = 1`. -/
theorem piNorm_weight_of_sum_eq_one {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (hsum : ∑ i : ι, π i = 1) :
    piNorm π π = 1 := by rw [piNorm_weight hπ, hsum, Real.sqrt_one]
end InnerAndNorm

section WhitenMaps
variable {ι : Type*}

/-- The `Π⁻¹/²` whitening linear map `(ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι`. -/
def piWhiten (π : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun a := WithLp.toLp 2 (fun i ↦ a i / Real.sqrt (π i))
  map_add' _ _ := WithLp.ofLp_injective 2 (funext fun _ ↦ by simp [add_div])
  map_smul' _ _ := WithLp.ofLp_injective 2 (funext fun _ ↦ by simp [mul_div_assoc])
theorem piWhiten_def (π : ι → ℝ) : (piWhiten π : (ι → ℝ) → EuclideanSpace ℝ ι) =
    fun a ↦ WithLp.toLp 2 (fun i ↦ a i / Real.sqrt (π i)) := by rfl
@[simp, grind =] theorem piWhiten_apply (π a : ι → ℝ) (i : ι) :
    piWhiten π a i = a i / Real.sqrt (π i) := by rfl
/-- The `Π¹/²` unwhitening linear map `EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℝ)`. -/
def piUnwhiten (π : ι → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℝ) where
  toFun y i := Real.sqrt (π i) * y i
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]
theorem piUnwhiten_def (π : ι → ℝ) :
    (piUnwhiten π : EuclideanSpace ℝ ι → (ι → ℝ)) = fun y i ↦ Real.sqrt (π i) * y i := by rfl
@[simp, grind =] theorem piUnwhiten_apply (π : ι → ℝ) (y : EuclideanSpace ℝ ι) (i : ι) :
    piUnwhiten π y i = Real.sqrt (π i) * y i := by rfl
@[simp, grind =] theorem piWhiten_piUnwhiten {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (y : EuclideanSpace ℝ ι) : piWhiten π (piUnwhiten π y) = y := by
  ext i
  rw [piWhiten_apply, piUnwhiten_apply, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hπ i)).ne']
@[simp, grind =] theorem piUnwhiten_piWhiten {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (a : ι → ℝ) :
    piUnwhiten π (piWhiten π a) = a := by
  ext i; rw [piUnwhiten_apply, piWhiten_apply, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ i)).ne']
theorem piWhiten_bijective {π : ι → ℝ} (hπ : ∀ i, 0 < π i) : Function.Bijective (piWhiten π) :=
  ⟨fun _ _ h ↦ by simpa [piUnwhiten_piWhiten hπ] using congrArg (piUnwhiten π) h,
    fun y ↦ ⟨piUnwhiten π y, piWhiten_piUnwhiten hπ y⟩⟩
end WhitenMaps

section WhitenBridges
variable {ι : Type*} [Fintype ι]

/-- Continuous linear equivalence `(ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι` induced by `Π⁻¹/²`. -/
def piWhitenCLE (π : ι → ℝ) (hπ : ∀ i, 0 < π i) : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι where
  toFun := piWhiten π; invFun := piUnwhiten π
  map_add' := (piWhiten π).map_add; map_smul' := (piWhiten π).map_smul
  left_inv := piUnwhiten_piWhiten hπ; right_inv := piWhiten_piUnwhiten hπ
  continuous_toFun := (piWhiten π).continuous_of_finiteDimensional
  continuous_invFun := (piUnwhiten π).continuous_of_finiteDimensional
@[simp, grind =] theorem piWhitenCLE_apply (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (a : ι → ℝ) :
    piWhitenCLE π hπ a = piWhiten π a := by rfl
@[simp, grind =] theorem piWhitenCLE_symm_apply (π : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (y : EuclideanSpace ℝ ι) : (piWhitenCLE π hπ).symm y = piUnwhiten π y := by rfl
/-- Whitening congruence bridge: `⟪Π⁻¹/² a, Π⁻¹/² b⟫₂ = ⟨a, b⟩_π`. -/
theorem inner_piWhiten {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (a b : ι → ℝ) :
    ⟪piWhiten π a, piWhiten π b⟫_ℝ = piInner π a b := by
  simp only [PiLp.inner_apply, piWhiten_apply, RCLike.inner_apply, conj_trivial, piInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [div_mul_div_comm, mul_comm (b i), Real.mul_self_sqrt (hπ i)]
/-- Whitening norm bridge: `‖Π⁻¹/² a‖₂ = ‖a‖_π`. -/
theorem norm_piWhiten {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (a : ι → ℝ) :
    ‖piWhiten π a‖ = piNorm π a := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_piWhiten hπ, piNorm_def]
/-- Bridge to `PaperLib.Analysis.Matrix.WeightedNorm`. -/
theorem piNorm_eq_weightedNorm [DecidableEq ι] (π a : ι → ℝ) :
    piNorm π a = Matrix.weightedNorm (Matrix.diagonal (fun i ↦ (π i)⁻¹)) (WithLp.toLp 2 a) := by
  rw [piNorm_def, Matrix.weightedNorm_def]; congr 1
  rw [← Matrix.toEuclideanCLM_apply (A := Matrix.diagonal fun i ↦ (π i)⁻¹),
    Matrix.inner_toEuclideanCLM]
  exact piInner_eq_dotProduct_diagonal_inv π a a
/-- Bridge to `PaperLib.Analysis.InnerProductSpace.WeightedProjection`. -/
theorem piNorm_eq_clm_weightedNorm [DecidableEq ι] (π a : ι → ℝ) :
    piNorm π a = ContinuousLinearMap.weightedNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (fun i ↦ (π i)⁻¹))) (WithLp.toLp 2 a) := by
  rw [ContinuousLinearMap.weightedNorm_def, ContinuousLinearMap.weightedNormSq_def,
    Matrix.toEuclideanCLM_apply, ← Matrix.weightedNorm_def, piNorm_eq_weightedNorm]
/-- **Cauchy–Schwarz inequality** in the `π`-weighted inner product. -/
theorem abs_piInner_le_piNorm_mul_piNorm {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (a b : ι → ℝ) :
    |piInner π a b| ≤ piNorm π a * piNorm π b := by
  rw [← inner_piWhiten hπ, ← norm_piWhiten hπ a, ← norm_piWhiten hπ b]
  exact abs_real_inner_le_norm _ _
theorem piNorm_add_le {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (a b : ι → ℝ) :
    piNorm π (a + b) ≤ piNorm π a + piNorm π b := by
  simp only [← norm_piWhiten hπ, map_add]; exact norm_add_le _ _
theorem piNorm_sub_le {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (a b : ι → ℝ) :
    piNorm π (a - b) ≤ piNorm π a + piNorm π b := by
  simpa only [sub_eq_add_neg, piNorm_neg] using piNorm_add_le hπ a (-b)
@[simp, grind =] theorem piNorm_eq_zero_iff {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {a : ι → ℝ} :
    piNorm π a = 0 ↔ a = 0 := by
  rw [← norm_piWhiten (fun i ↦ (hπ i).le), norm_eq_zero]
  exact ⟨fun h ↦ by simpa [piUnwhiten_piWhiten hπ] using congrArg (piUnwhiten π) h,
    fun h ↦ by simp [h]⟩
/-- Coordinate-subspace restriction does not increase the `π`-weighted norm. -/
theorem piNorm_submatrix_le {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i) (S : Finset ι) (a : ι → ℝ) :
    piNorm (π ∘ Subtype.val) (fun i : S ↦ a i.1) ≤ piNorm π a := by classical
  rw [piNorm_def, piNorm_def]; apply Real.sqrt_le_sqrt; rw [piInner_submatrix_add_compl π S a a]
  exact le_add_of_nonneg_right (piInner_self_nonneg (fun j : (Sᶜ : Finset ι) ↦ hπ j.1) _)
end WhitenBridges

end WeightedInnerAndNorm

/-! ### 2. `π`-Adjoint, Whitening Matrix Conjugation, and Self-Adjoint Matrices -/

section AdjointAndWhitening

section AdjointCore
variable {ι κ τ : Type*}

/-- The `π`/`σ`-weighted adjoint `A^* = Π_κ Aᵀ Π_ι⁻¹` of `A : Matrix ι κ ℝ`. -/
def piAdjoint (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun j i ↦ σ j * A i j * (π i)⁻¹
theorem piAdjoint_def (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ) :
    piAdjoint π σ A = Matrix.of fun j i ↦ σ j * A i j * (π i)⁻¹ := by rfl
@[simp, grind =] theorem piAdjoint_apply (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ)
    (j : κ) (i : ι) : piAdjoint π σ A j i = σ j * A i j * (π i)⁻¹ := by rfl
theorem piAdjoint_eq_diagonal_mul_inv [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0) (σ : κ → ℝ) (A : Matrix ι κ ℝ) :
    piAdjoint π σ A = Matrix.diagonal σ * Aᵀ * (Matrix.diagonal π)⁻¹ := by
  rw [inv_diagonal_eq hπ]; ext j i; simp
@[simp, grind =] theorem piAdjoint_zero (π : ι → ℝ) (σ : κ → ℝ) :
    piAdjoint π σ (0 : Matrix ι κ ℝ) = 0 := by ext j i; simp
@[simp, grind =] theorem piAdjoint_one [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0) :
    piAdjoint π π (1 : Matrix ι ι ℝ) = 1 := by
  ext j i; by_cases h : j = i <;> [subst h; skip] <;> simp [*, Ne.symm]
@[simp, grind =] theorem piAdjoint_piAdjoint {π : ι → ℝ} {σ : κ → ℝ} (hπ : ∀ i, π i ≠ 0)
    (hσ : ∀ j, σ j ≠ 0) (A : Matrix ι κ ℝ) : piAdjoint σ π (piAdjoint π σ A) = A := by
  ext i j; simp only [piAdjoint_apply]; field_simp [hπ i, hσ j]
theorem piAdjoint_mul [Fintype κ] (π : ι → ℝ) {σ : κ → ℝ} (hσ : ∀ j, σ j ≠ 0) (μ : τ → ℝ)
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) :
    piAdjoint π μ (A * B) = piAdjoint σ μ B * piAdjoint π σ A := by
  ext t i; simp only [piAdjoint_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by have hk := hσ k; field_simp [hk]
theorem piAdjoint_pow [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (A : Matrix ι ι ℝ) (k : ℕ) : piAdjoint π π (A ^ k) = (piAdjoint π π A) ^ k := by
  induction k with | zero => simp [piAdjoint_one hπ] | succ k ih =>
    rw [pow_succ, pow_succ', piAdjoint_mul π hπ π (A ^ k) A, ih]
theorem piAdjoint_inv [Fintype ι] [DecidableEq ι] {π σ : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (hσ : ∀ i, σ i ≠ 0) (A : Matrix ι ι ℝ) : piAdjoint σ π A⁻¹ = (piAdjoint π σ A)⁻¹ := by
  by_cases hA : IsUnit A
  · refine (Matrix.inv_eq_right_inv ?_).symm; rw [← piAdjoint_mul σ hπ σ A⁻¹ A,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), piAdjoint_one hσ]
  · have hdetA : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
    have hdetT : ¬ IsUnit (piAdjoint π σ A).det := fun hp ↦ hdetA <| by
      rw [piAdjoint_eq_diagonal_mul_inv hπ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        at hp; exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hp).1).2
    rw [Matrix.nonsing_inv_apply_not_isUnit A hdetA, piAdjoint_zero,
      Matrix.nonsing_inv_apply_not_isUnit _ hdetT]
theorem piAdjoint_exp [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (A : Matrix ι ι ℝ) : piAdjoint π π (NormedSpace.exp A) = NormedSpace.exp (piAdjoint π π A) := by
  rw [piAdjoint_eq_diagonal_mul_inv hπ, piAdjoint_eq_diagonal_mul_inv hπ,
    ← Matrix.exp_transpose, ← Matrix.exp_conj _ _ (isUnit_diagonal_of_ne_zero hπ)]
/-- Fundamental adjoint identity: `⟨a, A b⟩_π = ⟨A^* a, b⟩_σ`. -/
theorem piInner_mulVec_right [Fintype ι] [Fintype κ] (π : ι → ℝ) {σ : κ → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (A : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    piInner π a (A *ᵥ b) = piInner σ (piAdjoint π σ A *ᵥ a) b := by
  simp only [piInner_def, Matrix.mulVec, dotProduct, piAdjoint_apply, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_div]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    have hj := hσ j; field_simp [hj]
theorem piInner_mulVec_left [Fintype ι] [Fintype κ] (π : ι → ℝ) {σ : κ → ℝ} (hσ : ∀ j, σ j ≠ 0)
    (A : Matrix ι κ ℝ) (b : κ → ℝ) (a : ι → ℝ) :
    piInner π (A *ᵥ b) a = piInner σ b (piAdjoint π σ A *ᵥ a) := by
  rw [piInner_comm, piInner_mulVec_right π hσ, piInner_comm]
theorem piAdjoint_eq_of_forall_piInner_eq [Fintype ι] [Fintype κ] {π : ι → ℝ} {σ : κ → ℝ}
    (hπ : ∀ i, π i ≠ 0) (hσ : ∀ j, σ j ≠ 0) {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ}
    (h : ∀ a b, piInner π a (A *ᵥ b) = piInner σ (B *ᵥ a) b) : B = piAdjoint π σ A := by classical
  ext j i; have hu := h (Pi.single i (π i)) (Pi.single j (σ j))
  rw [piInner_mulVec_right π hσ] at hu
  simp only [piInner_single_right, Matrix.mulVec_single, mul_div_cancel_right₀ _ (hσ j)] at hu
  exact (mul_right_cancel₀ (hπ i) hu).symm
/-- Adjoint commutes with arbitrary submatrix restriction (`(A^*)_{JI} = (A_{IJ})^*`). -/
theorem piAdjoint_submatrix {ι' κ' : Type*} (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ)
    (f : ι' → ι) (g : κ' → κ) :
    (piAdjoint π σ A).submatrix g f = piAdjoint (π ∘ f) (σ ∘ g) (A.submatrix f g) := by rfl
end AdjointCore

section WhitenMatrix
variable {ι κ τ : Type*}

/-- Whitening matrix conjugation `Π_ι⁻¹/² A Π_κ¹/²` of `A : Matrix ι κ ℝ`. -/
def piWhitenMat (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ (Real.sqrt (π i))⁻¹ * A i j * Real.sqrt (σ j)
theorem piWhitenMat_def (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ) :
    piWhitenMat π σ A = Matrix.of fun i j ↦ (Real.sqrt (π i))⁻¹ * A i j * Real.sqrt (σ j) := by
  rfl
@[simp, grind =] theorem piWhitenMat_apply (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ)
    (i : ι) (j : κ) : piWhitenMat π σ A i j = (Real.sqrt (π i))⁻¹ * A i j * Real.sqrt (σ j) := by
  rfl
theorem piWhitenMat_eq_diagonal [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (π : ι → ℝ) (σ : κ → ℝ) (A : Matrix ι κ ℝ) :
    piWhitenMat π σ A = Matrix.diagonal (fun i ↦ (Real.sqrt (π i))⁻¹) * A *
      Matrix.diagonal (fun j ↦ Real.sqrt (σ j)) := by ext i j; simp
@[simp, grind =] theorem piWhitenMat_diagonal [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (d : ι → ℝ) : piWhitenMat π π (Matrix.diagonal d) = Matrix.diagonal d := by
  ext i j; by_cases h : i = j
  · subst h; simp only [piWhitenMat_apply, Matrix.diagonal_apply_eq]
    rw [mul_right_comm, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ _)).ne', one_mul]
  · simp [h]
@[simp, grind =] theorem piWhitenMat_zero (π : ι → ℝ) (σ : κ → ℝ) :
    piWhitenMat π σ (0 : Matrix ι κ ℝ) = 0 := by ext i j; simp
@[simp, grind =] theorem piWhitenMat_one [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) :
    piWhitenMat π π (1 : Matrix ι ι ℝ) = 1 := by
  rw [← Matrix.diagonal_one]; exact piWhitenMat_diagonal hπ 1
theorem piWhitenMat_sub (π : ι → ℝ) (σ : κ → ℝ) (A B : Matrix ι κ ℝ) :
    piWhitenMat π σ (A - B) = piWhitenMat π σ A - piWhitenMat π σ B := by ext i j; simp; ring
theorem piWhitenMat_smul (π : ι → ℝ) (σ : κ → ℝ) (c : ℝ) (A : Matrix ι κ ℝ) :
    piWhitenMat π σ (c • A) = c • piWhitenMat π σ A := by ext i j; simp; ring
theorem piWhitenMat_mul [Fintype κ] (π : ι → ℝ) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j) (μ : τ → ℝ)
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) :
    piWhitenMat π μ (A * B) = piWhitenMat π σ A * piWhitenMat σ μ B := by
  ext i t; simp only [piWhitenMat_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    have hk := (Real.sqrt_pos.mpr (hσ k)).ne'; field_simp [hk]
theorem piWhitenMat_pow [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) (k : ℕ) : piWhitenMat π π (A ^ k) = (piWhitenMat π π A) ^ k := by
  induction k with | zero => simp [piWhitenMat_one hπ] | succ k ih =>
    rw [pow_succ, pow_succ, piWhitenMat_mul π hπ π (A ^ k) A, ih]
theorem piWhitenMat_inv [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : piWhitenMat π π A⁻¹ = (piWhitenMat π π A)⁻¹ := by
  by_cases hA : IsUnit A
  · refine (Matrix.inv_eq_right_inv ?_).symm; rw [← piWhitenMat_mul π hπ π,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), piWhitenMat_one hπ]
  · have hdetA : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
    have hdetW : ¬ IsUnit (piWhitenMat π π A).det := fun hp ↦ hdetA <| by
      rw [piWhitenMat_eq_diagonal, Matrix.det_mul, Matrix.det_mul] at hp
      exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hp).1).2
    rw [Matrix.nonsing_inv_apply_not_isUnit A hdetA, piWhitenMat_zero,
      Matrix.nonsing_inv_apply_not_isUnit _ hdetW]
theorem piWhitenMat_eq_zero_iff {π : ι → ℝ} {σ : κ → ℝ} (hπ : ∀ i, 0 < π i)
    (hσ : ∀ j, 0 < σ j) {A : Matrix ι κ ℝ} : piWhitenMat π σ A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have hij := congrFun (congrFun h i) j
  simp only [piWhitenMat_apply, Matrix.zero_apply, mul_eq_zero, inv_eq_zero] at hij
  exact hij.elim (fun h' ↦ h'.elim (fun hp ↦ absurd hp (Real.sqrt_pos.mpr (hπ i)).ne') id)
    fun hs ↦ absurd hs (Real.sqrt_pos.mpr (hσ j)).ne'
theorem piWhitenMat_injective {π : ι → ℝ} {σ : κ → ℝ} (hπ : ∀ i, 0 < π i)
    (hσ : ∀ j, 0 < σ j) : Function.Injective (piWhitenMat π σ) := fun A B h ↦ by
  rw [← sub_eq_zero, ← piWhitenMat_eq_zero_iff hπ hσ, piWhitenMat_sub, h, sub_self]
/-- `(Π_ι⁻¹/² A Π_κ¹/²)ᵀ = Π_κ⁻¹/² A^* Π_ι¹/²`. -/
theorem piWhitenMat_transpose {π : ι → ℝ} {σ : κ → ℝ} (hπ : ∀ i, 0 < π i)
    (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) :
    (piWhitenMat π σ A)ᵀ = piWhitenMat σ π (piAdjoint π σ A) := by
  ext j i; simp only [Matrix.transpose_apply, piWhitenMat_apply, piAdjoint_apply]
  have hpi := (Real.sqrt_pos.mpr (hπ i)).ne'; have hsj := (Real.sqrt_pos.mpr (hσ j)).ne'
  calc (Real.sqrt (π i))⁻¹ * A i j * Real.sqrt (σ j)
      = (Real.sqrt (σ j))⁻¹ * (Real.sqrt (σ j) ^ 2 * A i j * (Real.sqrt (π i) ^ 2)⁻¹) *
          Real.sqrt (π i) := by field_simp [hpi, hsj]
    _ = _ := by rw [Real.sq_sqrt (hπ i).le, Real.sq_sqrt (hσ j).le]
theorem piWhiten_mulVec [Fintype κ] (π : ι → ℝ) {σ : κ → ℝ} (hσ : ∀ j, 0 < σ j)
    (A : Matrix ι κ ℝ) (b : κ → ℝ) :
    piWhiten π (A *ᵥ b) = WithLp.toLp 2 (piWhitenMat π σ A *ᵥ (piWhiten σ b).ofLp) := by
  refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  simp only [piWhiten_apply, Matrix.mulVec, dotProduct, piWhitenMat_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by
    have hsj := (Real.sqrt_pos.mpr (hσ j)).ne'; field_simp [hsj]
theorem toEuclideanLin_piWhitenMat [Fintype κ] [DecidableEq κ] (π : ι → ℝ) {σ : κ → ℝ}
    (hσ : ∀ j, 0 < σ j) (A : Matrix ι κ ℝ) (b : κ → ℝ) :
    (piWhitenMat π σ A).toEuclideanLin (piWhiten σ b) = piWhiten π (A *ᵥ b) := by
  rw [piWhiten_mulVec π hσ A b]; rfl
private lemma spectrum_eq_of_conj_pair {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    {D Dinv A B : Matrix ι ι K} (h1 : D * Dinv = 1) (h2 : Dinv * D = 1)
    (hB : B = D * A * Dinv) : spectrum K B = spectrum K A := by
  have hD : IsUnit D := ⟨⟨D, Dinv, h1, h2⟩, rfl⟩
  have hDi : IsUnit Dinv := ⟨⟨Dinv, D, h2, h1⟩, rfl⟩
  ext r; simp only [spectrum.mem_iff, not_iff_not]
  have hconj :
      algebraMap K (Matrix ι ι K) r - B = D * (algebraMap K (Matrix ι ι K) r - A) * Dinv := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Algebra.commutes r D, hB,
      Matrix.mul_assoc (algebraMap K (Matrix ι ι K) r) D Dinv, h1, Matrix.mul_one]
  rw [hconj]; refine ⟨fun h ↦ ?_, fun h ↦ (hD.mul h).mul hDi⟩
  have hinv : Dinv * (D * (algebraMap K (Matrix ι ι K) r - A) * Dinv) * D =
      algebraMap K (Matrix ι ι K) r - A := by
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  exact hinv ▸ (hDi.mul h).mul hD
theorem piWhitenMat_spectrum_real [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : spectrum ℝ (piWhitenMat π π A) = spectrum ℝ A :=
  spectrum_eq_of_conj_pair
    (diag_mul_diag_eq_one fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne')
    (diag_mul_diag_eq_one fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne')
    (piWhitenMat_eq_diagonal π π A)
theorem piWhitenMat_spectrum_complex [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) :
    spectrum ℂ ((piWhitenMat π π A).map Complex.ofReal) = spectrum ℂ (A.map Complex.ofReal) :=
  spectrum_eq_of_conj_pair
    (D := (Matrix.diagonal fun i ↦ (Real.sqrt (π i))⁻¹).map Complex.ofReal)
    (Dinv := (Matrix.diagonal fun i ↦ Real.sqrt (π i)).map Complex.ofReal)
    (by change Complex.ofRealHom.mapMatrix _ * Complex.ofRealHom.mapMatrix _ = 1
        rw [← map_mul, diag_mul_diag_eq_one fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne',
          map_one])
    (by change Complex.ofRealHom.mapMatrix _ * Complex.ofRealHom.mapMatrix _ = 1
        rw [← map_mul, diag_mul_diag_eq_one fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne',
          map_one])
    (by change Complex.ofRealHom.mapMatrix (piWhitenMat π π A) = Complex.ofRealHom.mapMatrix _ *
          Complex.ofRealHom.mapMatrix A * Complex.ofRealHom.mapMatrix _
        rw [← map_mul, ← map_mul, ← piWhitenMat_eq_diagonal])
theorem piWhitenMat_trace [Fintype ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (A : Matrix ι ι ℝ) :
    (piWhitenMat π π A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, piWhitenMat_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_right_comm, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne', one_mul]
theorem piWhitenMat_det [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : (piWhitenMat π π A).det = A.det := by
  rw [piWhitenMat_eq_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ i)).ne', one_mul]
theorem piWhitenMat_perronRoot [Fintype ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : (piWhitenMat π π A).perronRoot = A.perronRoot := by classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, piWhitenMat_spectrum_complex hπ]
end WhitenMatrix

section SelfAdjoint
variable {ι κ : Type*}

/-- A square matrix `A` is `π`-self-adjoint if `∀ i j, A i j * π j = π i * A j i`. -/
def IsPiSelfAdjoint (π : ι → ℝ) (A : Matrix ι ι ℝ) : Prop := ∀ i j : ι, A i j * π j = π i * A j i
theorem isPiSelfAdjoint_def (π : ι → ℝ) (A : Matrix ι ι ℝ) :
    IsPiSelfAdjoint π A ↔ ∀ i j : ι, A i j * π j = π i * A j i := by rfl
theorem IsPiSelfAdjoint.apply {π : ι → ℝ} {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A)
    (i j : ι) : A i j * π j = π i * A j i := by exact hA i j
theorem isPiSelfAdjoint_iff_mul_diagonal [Fintype ι] [DecidableEq ι] (π : ι → ℝ)
    (A : Matrix ι ι ℝ) : IsPiSelfAdjoint π A ↔ A * Matrix.diagonal π = Matrix.diagonal π * Aᵀ := by
  rw [isPiSelfAdjoint_def]; refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h i j ↦ ?_⟩
  · simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using h i j
  · simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using congrFun (congrFun h i) j
theorem isPiSelfAdjoint_iff_isSymm_mul_diagonal [Fintype ι] [DecidableEq ι] (π : ι → ℝ)
    (A : Matrix ι ι ℝ) : IsPiSelfAdjoint π A ↔ (A * Matrix.diagonal π).IsSymm := by
  rw [isPiSelfAdjoint_iff_mul_diagonal, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.diagonal_transpose, eq_comm]
theorem isPiSelfAdjoint_iff_piAdjoint {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0) (A : Matrix ι ι ℝ) :
    IsPiSelfAdjoint π A ↔ piAdjoint π π A = A := by
  rw [isPiSelfAdjoint_def]; constructor
  · intro h; ext i j; simp only [piAdjoint_apply]
    rw [mul_inv_eq_iff_eq_mul₀ (hπ j)]; linarith [h j i]
  · intro h i j; have hji := congrFun (congrFun h j) i
    simp only [piAdjoint_apply, mul_inv_eq_iff_eq_mul₀ (hπ i)] at hji; linarith
theorem isPiSelfAdjoint_iff_forall_piInner [Fintype ι] {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    (A : Matrix ι ι ℝ) :
    IsPiSelfAdjoint π A ↔ ∀ a b : ι → ℝ, piInner π a (A *ᵥ b) = piInner π (A *ᵥ a) b := by
  rw [isPiSelfAdjoint_iff_piAdjoint hπ]
  exact ⟨fun hA a b ↦ by rw [piInner_mulVec_right π hπ, hA],
    fun h ↦ (piAdjoint_eq_of_forall_piInner_eq hπ hπ fun a b ↦ by rw [h a b, piInner_comm]).symm⟩
/-- Self-adjointness of `A` in `⟨·, ·⟩_π` is equivalent to Hermiticity of `Π⁻¹/² A Π¹/²`. -/
theorem isPiSelfAdjoint_iff_isHermitian_piWhitenMat {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix ι ι ℝ) : IsPiSelfAdjoint π A ↔ (piWhitenMat π π A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, piWhitenMat_transpose hπ hπ,
    (piWhitenMat_injective hπ hπ).eq_iff, isPiSelfAdjoint_iff_piAdjoint fun i ↦ (hπ i).ne']
theorem IsPiSelfAdjoint.zero (π : ι → ℝ) : IsPiSelfAdjoint π (0 : Matrix ι ι ℝ) := fun _ _ ↦ by simp
theorem IsPiSelfAdjoint.one [DecidableEq ι] (π : ι → ℝ) : IsPiSelfAdjoint π (1 : Matrix ι ι ℝ) :=
  fun i j ↦ by by_cases h : i = j <;> [subst h; skip] <;> simp_all [Ne.symm]
theorem IsPiSelfAdjoint.diagonal [DecidableEq ι] (π d : ι → ℝ) :
    IsPiSelfAdjoint π (Matrix.diagonal d) := fun i j ↦ by
  by_cases h : i = j <;> simp [h, Ne.symm, mul_comm]
theorem IsPiSelfAdjoint.add {π : ι → ℝ} {A B : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A)
    (hB : IsPiSelfAdjoint π B) : IsPiSelfAdjoint π (A + B) := fun i j ↦ by
  simp only [Matrix.add_apply]; linarith [hA i j, hB i j]
theorem IsPiSelfAdjoint.sub {π : ι → ℝ} {A B : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A)
    (hB : IsPiSelfAdjoint π B) : IsPiSelfAdjoint π (A - B) := fun i j ↦ by
  simp only [Matrix.sub_apply]; linarith [hA i j, hB i j]
theorem IsPiSelfAdjoint.neg {π : ι → ℝ} {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A) :
    IsPiSelfAdjoint π (-A) := fun i j ↦ by simp only [Matrix.neg_apply]; linarith [hA i j]
theorem IsPiSelfAdjoint.smul {π : ι → ℝ} {A : Matrix ι ι ℝ} (c : ℝ) (hA : IsPiSelfAdjoint π A) :
    IsPiSelfAdjoint π (c • A) := fun i j ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul]; linarith [congrArg (c * ·) (hA i j)]
theorem IsPiSelfAdjoint.pow [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A) (k : ℕ) : IsPiSelfAdjoint π (A ^ k) := by
  rw [isPiSelfAdjoint_iff_piAdjoint hπ, piAdjoint_pow hπ,
    (isPiSelfAdjoint_iff_piAdjoint hπ A).mp hA]
theorem IsPiSelfAdjoint.inv [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A) : IsPiSelfAdjoint π A⁻¹ := by
  rw [isPiSelfAdjoint_iff_piAdjoint hπ, piAdjoint_inv hπ hπ,
    (isPiSelfAdjoint_iff_piAdjoint hπ A).mp hA]
theorem IsPiSelfAdjoint.exp [Fintype ι] [DecidableEq ι] {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A) : IsPiSelfAdjoint π (NormedSpace.exp A) := by
  rw [isPiSelfAdjoint_iff_piAdjoint hπ, piAdjoint_exp hπ,
    (isPiSelfAdjoint_iff_piAdjoint hπ A).mp hA]
theorem isPiSelfAdjoint_piAdjoint_mul_self [Fintype ι] (π : ι → ℝ) {σ : κ → ℝ}
    (hσ : ∀ j, σ j ≠ 0) (hπ : ∀ i, π i ≠ 0) (A : Matrix ι κ ℝ) :
    IsPiSelfAdjoint σ (piAdjoint π σ A * A) := by
  rw [isPiSelfAdjoint_iff_piAdjoint hσ, piAdjoint_mul σ hπ σ, piAdjoint_piAdjoint hπ hσ]
theorem isPiSelfAdjoint_mul_piAdjoint_self [Fintype κ] {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    {σ : κ → ℝ} (hσ : ∀ j, σ j ≠ 0) (A : Matrix ι κ ℝ) :
    IsPiSelfAdjoint π (A * piAdjoint π σ A) := by
  rw [isPiSelfAdjoint_iff_piAdjoint hπ, piAdjoint_mul π hσ π, piAdjoint_piAdjoint hπ hσ]
theorem IsPiSelfAdjoint.piAdjoint_mul_mul [Fintype ι] {π : ι → ℝ} {σ : κ → ℝ}
    (hπ : ∀ i, π i ≠ 0) (hσ : ∀ j, σ j ≠ 0) {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A)
    (P : Matrix ι κ ℝ) : IsPiSelfAdjoint σ (piAdjoint π σ P * A * P) := by
  rw [isPiSelfAdjoint_iff_piAdjoint hσ, piAdjoint_mul σ hπ σ, piAdjoint_mul σ hπ π,
    piAdjoint_piAdjoint hπ hσ, (isPiSelfAdjoint_iff_piAdjoint hπ A).mp hA, Matrix.mul_assoc]
/-- Principal submatrix inheritance for `π`-self-adjointness (`A_{II}` is self-adjoint). -/
theorem IsPiSelfAdjoint.submatrix {π : ι → ℝ} {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A)
    (f : κ → ι) : IsPiSelfAdjoint (π ∘ f) (A.submatrix f f) := by
  exact fun i j ↦ hA (f i) (f j)
/-- For a `π`-self-adjoint matrix `A`, `(A_{IJ})^* = A_{JI}`. -/
theorem piAdjoint_submatrix_eq_of_isPiSelfAdjoint {ι' κ' : Type*} {π : ι → ℝ} (hπ : ∀ i, π i ≠ 0)
    {A : Matrix ι ι ℝ} (hA : IsPiSelfAdjoint π A) (f : ι' → ι) (g : κ' → ι) :
    piAdjoint (π ∘ f) (π ∘ g) (A.submatrix f g) = A.submatrix g f := by
  rw [← piAdjoint_submatrix, (isPiSelfAdjoint_iff_piAdjoint hπ A).mp hA]
end SelfAdjoint
end AdjointAndWhitening

end Papers.arxiv_2312_05470
