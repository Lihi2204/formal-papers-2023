module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raziel Gartsman, Nati Linial, "On the
   Löwner-John Ellipsoids of the Metric Polytope", arXiv:2305.02113,
   https://arxiv.org/abs/2305.02113, DOI: https://doi.org/10.1007/s00454-024-00703-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LoewnerEllipsoidExt
public import Papers.arxiv_2305_02113.MetricPolytope

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Symmetric-Group-Invariant Pair Matrices and Symmetry Form of the Inner John Ellipsoid

This module defines the `S_n`-invariant `(α, β, γ)` pair matrix `pairMatrix`, its symmetric linear
operator `pairOp`, and the associated affine ellipsoid `pairEllipsoid`, and proves that the inner
Löwner–John ellipsoid of `metricPolytope n` (`3 ≤ n`) is `S_n`-invariant and has the `(α, β, γ, δ)`
representation from Raziel Gartsman and Nati Linial, *On the Löwner-John Ellipsoids of the Metric
Polytope* (`arXiv:2305.02113`), under standard Lean axioms.

## Main declarations

- **Pair matrices, operators & ellipsoids**: `pairMatrix`, `pairMatrix_def`, `pairMatrix_apply`,
  `pairMatrix_diag`, `pairMatrix_adj`, `pairMatrix_disj`, `pairMatrix_symm`,
  `pairMatrix_transpose`, `pairMatrix_isHermitian`, `pairMatrix_permPair`, `pairMatrix_id`,
  `pairMatrix_three_eq`, `pairOp`, `pairOp_def`, `pairOp_apply`, `pairOp_isSymmetric`,
  `toMatrix_pairOp`, `pairOp_permAction`, `pairOp_three_eq`, `pairEllipsoid`, `pairEllipsoid_def`,
  `mem_pairEllipsoid_iff`, `permAction_image_pairEllipsoid`, `pairEllipsoid_three_eq`.
- **Symmetry form of the inner John ellipsoid**: `permAction_image_eq_of_isJohnEllipsoid`,
  `johnEllipsoid_metricPolytope_form`.

## Source correspondence

Source paper: `arXiv:2305.02113` (`templateArxiv.tex`).
- Lemma 3.1 (`\label{th:alpha_beta_form}`, lines 252–299): `pairMatrix`, `pairOp`,
  `pairEllipsoid`, `permAction_image_eq_of_isJohnEllipsoid`, `johnEllipsoid_metricPolytope_form`.

## Formalization Notes

None.
-/

public section

open Convex InnerProductSpace Matrix Metric Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_02113

/-! ### Pair Matrices, Operators, and Ellipsoids -/

section PairOperators

/-- The `S_n`-invariant symmetric matrix on `UnorderedPair n` with entries `α, β, γ`. -/
def pairMatrix (n : ℕ) (α β γ : ℝ) : Matrix (UnorderedPair n) (UnorderedPair n) ℝ :=
  Matrix.of fun e f ↦ if e = f then α else if (e.1 ∩ f.1).card = 1 then β else γ
theorem pairMatrix_def (n : ℕ) (α β γ : ℝ) : pairMatrix n α β γ =
    Matrix.of fun e f ↦ if e = f then α else if (e.1 ∩ f.1).card = 1 then β else γ := by rfl
@[simp, grind =]
theorem pairMatrix_apply (n : ℕ) (α β γ : ℝ) (e f : UnorderedPair n) :
    pairMatrix n α β γ e f =
      if e = f then α else if (e.1 ∩ f.1).card = 1 then β else γ := by rfl
theorem pairMatrix_diag (n : ℕ) (α β γ : ℝ) (e : UnorderedPair n) :
    pairMatrix n α β γ e e = α := by simp
theorem pairMatrix_adj {n : ℕ} (α β γ : ℝ) {e f : UnorderedPair n}
    (h : (e.1 ∩ f.1).card = 1) : pairMatrix n α β γ e f = β := by
  have hne : e ≠ f := by rintro rfl; simp [e.2] at h
  simp [hne, h]
theorem pairMatrix_disj {n : ℕ} (α β γ : ℝ) {e f : UnorderedPair n}
    (h : Disjoint e.1 f.1) : pairMatrix n α β γ e f = γ := by
  have h0 : (e.1 ∩ f.1).card = 0 := (card_inter_eq_zero_iff e f).2 h
  have hne : e ≠ f := by rintro rfl; simp [e.2] at h0
  simp [hne, h0]
theorem pairMatrix_symm (n : ℕ) (α β γ : ℝ) (e f : UnorderedPair n) :
    pairMatrix n α β γ e f = pairMatrix n α β γ f e := by
  simp only [pairMatrix_apply, eq_comm (a := e) (b := f), Finset.inter_comm]
@[simp]
theorem pairMatrix_transpose (n : ℕ) (α β γ : ℝ) : (pairMatrix n α β γ)ᵀ = pairMatrix n α β γ := by
  ext e f; exact pairMatrix_symm n α β γ f e
theorem pairMatrix_isHermitian (n : ℕ) (α β γ : ℝ) : (pairMatrix n α β γ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; exact pairMatrix_transpose n α β γ
theorem pairMatrix_permPair (n : ℕ) (α β γ : ℝ) (σ : Equiv.Perm (Fin n)) (e f : UnorderedPair n) :
    pairMatrix n α β γ (permPair σ e) (permPair σ f) = pairMatrix n α β γ e f := by
  simp only [pairMatrix_apply, card_inter_permPair, (permPair σ).injective.eq_iff]
@[simp]
theorem pairMatrix_id (n : ℕ) : pairMatrix n 1 0 0 = 1 := by
  ext e f; by_cases h : e = f <;> simp [h, Matrix.one_apply]
private theorem not_disjoint_three (e f : UnorderedPair 3) : ¬ Disjoint e.1 f.1 := fun hd ↦ by
  have hcard := Finset.card_union_of_disjoint hd
  have hle : (e.1 ∪ f.1).card ≤ (Finset.univ : Finset (Fin 3)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [e.2, f.2] at hcard; simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
theorem pairMatrix_three_eq (α β γ₁ γ₂ : ℝ) : pairMatrix 3 α β γ₁ = pairMatrix 3 α β γ₂ := by
  ext e f
  rcases unorderedPair_inter_card_trichotomy e f with rfl | h1 | hd
  · simp
  · rw [pairMatrix_adj _ _ _ h1, pairMatrix_adj _ _ _ h1]
  · exact absurd hd (not_disjoint_three e f)

/-- The `S_n`-invariant symmetric linear operator on `PairSpace n` induced by `pairMatrix`. -/
noncomputable def pairOp (n : ℕ) (α β γ : ℝ) : PairSpace n →ₗ[ℝ] PairSpace n where
  toFun x := WithLp.toLp 2 (fun e ↦ ∑ f, pairMatrix n α β γ e f * x.ofLp f)
  map_add' x y := by ext e; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext e; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by ring
theorem pairOp_def (n : ℕ) (α β γ : ℝ) (x : PairSpace n) :
    pairOp n α β γ x = WithLp.toLp 2 (fun e ↦ ∑ f, pairMatrix n α β γ e f * x.ofLp f) := by rfl
@[simp, grind =]
theorem pairOp_apply (n : ℕ) (α β γ : ℝ) (x : PairSpace n) (e : UnorderedPair n) :
    (pairOp n α β γ x).ofLp e = ∑ f, pairMatrix n α β γ e f * x.ofLp f := by rfl
theorem pairOp_isSymmetric (n : ℕ) (α β γ : ℝ) : (pairOp n α β γ).IsSymmetric := fun x y ↦ by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pairOp_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun e _ ↦ by
    rw [pairMatrix_symm n α β γ e f]; ring
theorem pairOp_comm_permAction (n : ℕ) (α β γ : ℝ) (σ : Equiv.Perm (Fin n)) :
    pairOp n α β γ ∘ₗ (permAction n σ).toLinearMap =
      (permAction n σ).toLinearMap ∘ₗ pairOp n α β γ := by
  ext x e
  change (pairOp n α β γ (permAction n σ x)).ofLp e = (permAction n σ (pairOp n α β γ x)).ofLp e
  rw [pairOp_apply, permAction_apply, pairOp_apply]
  exact Fintype.sum_equiv (permPair σ) _ _ fun f ↦ by rw [permAction_apply, pairMatrix_permPair]
@[simp]
theorem pairOp_permAction (n : ℕ) (α β γ : ℝ) (σ : Equiv.Perm (Fin n)) (x : PairSpace n) :
    pairOp n α β γ (permAction n σ x) = permAction n σ (pairOp n α β γ x) :=
  LinearMap.congr_fun (pairOp_comm_permAction n α β γ σ) x
theorem pairOp_single_apply (n : ℕ) (α β γ : ℝ) (f e : UnorderedPair n) (r : ℝ) :
    (pairOp n α β γ (EuclideanSpace.single f r)).ofLp e = pairMatrix n α β γ e f * r := by
  rw [pairOp_apply, Finset.sum_eq_single f]
  · simp
  · intro g _ hgf; simp [hgf]
  · intro hf; exact False.elim (hf (Finset.mem_univ f))
theorem pairOp_single (n : ℕ) (α β γ : ℝ) (f : UnorderedPair n) (r : ℝ) :
    pairOp n α β γ (EuclideanSpace.single f r) =
      WithLp.toLp 2 (fun e ↦ pairMatrix n α β γ e f * r) := by
  ext e; exact pairOp_single_apply n α β γ f e r
@[simp]
theorem pairOp_id (n : ℕ) : pairOp n 1 0 0 = LinearMap.id := by ext x e; simp
theorem pairOp_three_eq (α β γ₁ γ₂ : ℝ) : pairOp 3 α β γ₁ = pairOp 3 α β γ₂ := by
  ext x e; simp only [pairOp_apply]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [pairMatrix_three_eq α β γ₁ γ₂]
theorem toMatrix_pairOp (n : ℕ) (α β γ : ℝ) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (UnorderedPair n) ℝ).toBasis
      (EuclideanSpace.basisFun (UnorderedPair n) ℝ).toBasis (pairOp n α β γ) =
      pairMatrix n α β γ := by
  ext e f; simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

/-- The `(α, β, γ, δ)`-parameterized `S_n`-invariant ellipsoid. -/
noncomputable def pairEllipsoid (n : ℕ) (α β γ δ : ℝ) : Set (PairSpace n) :=
  (fun x ↦ pairOp n α β γ x + constVec n δ) '' Metric.closedBall 0 1
theorem pairEllipsoid_def (n : ℕ) (α β γ δ : ℝ) : pairEllipsoid n α β γ δ =
    (fun x ↦ pairOp n α β γ x + constVec n δ) '' Metric.closedBall 0 1 := by rfl
@[simp, grind =]
theorem mem_pairEllipsoid_iff {n : ℕ} {α β γ δ : ℝ} {y : PairSpace n} :
    y ∈ pairEllipsoid n α β γ δ ↔
      ∃ x : PairSpace n, ‖x‖ ≤ 1 ∧ pairOp n α β γ x + constVec n δ = y := by
  simp [pairEllipsoid_def]
theorem permAction_image_pairEllipsoid (n : ℕ) (α β γ δ : ℝ) (σ : Equiv.Perm (Fin n)) :
    permAction n σ '' pairEllipsoid n α β γ δ = pairEllipsoid n α β γ δ := by
  have himg (τ : Equiv.Perm (Fin n)) :
      permAction n τ '' pairEllipsoid n α β γ δ ⊆ pairEllipsoid n α β γ δ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨permAction n τ x, ?_, by dsimp; rw [map_add, pairOp_permAction, permAction_constVec]⟩
    rw [mem_closedBall_zero_iff, (permAction n τ).norm_map]; exact mem_closedBall_zero_iff.1 hx
  refine Subset.antisymm (himg σ) fun y hy ↦ ⟨permAction n σ.symm y, himg σ.symm ⟨y, hy, rfl⟩, ?_⟩
  rw [← permAction_symm]; exact (permAction n σ).apply_symm_apply y
theorem pairEllipsoid_three_eq (α β γ₁ γ₂ δ : ℝ) :
    pairEllipsoid 3 α β γ₁ δ = pairEllipsoid 3 α β γ₂ δ := by
  simp [pairEllipsoid_def, pairOp_three_eq α β γ₁ γ₂]

end PairOperators

/-! ### Symmetry Form of the Inner John Ellipsoid -/

section AlphaBetaForm

/-- Any John ellipsoid `E` of `metricPolytope n` is `S_n`-invariant. -/
theorem permAction_image_eq_of_isJohnEllipsoid {n : ℕ} {E : Set (PairSpace n)}
    (hE : IsJohnEllipsoid (metricPolytope n) E) (σ : Equiv.Perm (Fin n)) :
    permAction n σ '' E = E := by
  have h1 : IsJohnEllipsoid (metricPolytope n) (permAction n σ '' E) := by
    simpa only [permAction_image_metricPolytope n σ] using
      hE.image_linearIsometryEquiv (permAction n σ)
  exact h1.eq_of_isJohnEllipsoid (convex_metricPolytope n) hE

private lemma diagRankOne_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (j : ι) :
    (∑ i, w i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)) (b j) = w j • b j := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply]
  rw [Finset.sum_eq_single j]
  · simp [b.orthonormal.1 j]
  · intro i _ hij; simp [b.orthonormal.2 hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma diagRankOne_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ) :
    (∑ i, w i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)).IsSymmetric := by
  refine LinearMap.isSymmetric_sum _ fun i _ x y ↦ ?_
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (b i) x]; ring

private theorem exists_symm_posDef_sqrt_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : E →ₗ[ℝ] E} (hP_symm : P.IsSymmetric) (hP_pos : ∀ x ≠ 0, 0 < ⟪x, P x⟫_ℝ)
    {S : Set E} (hS : S = {x : E | ⟪x, P x⟫_ℝ ≤ 1}) (Q : (E ≃ₗᵢ[ℝ] E) → Prop)
    (hP_comm : ∀ g : E ≃ₗᵢ[ℝ] E, Q g → P ∘ₗ g.toLinearMap = g.toLinearMap ∘ₗ P) :
    ∃ A : E →ₗ[ℝ] E, A.IsSymmetric ∧ (∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ) ∧
      (∀ g : E ≃ₗᵢ[ℝ] E, Q g → A ∘ₗ g.toLinearMap = g.toLinearMap ∘ₗ A) ∧
      S = A '' closedBall (0 : E) 1 := by
  classical
  let b := hP_symm.eigenvectorBasis rfl; let lam := hP_symm.eigenvalues rfl
  have hlam_pos (i) : 0 < lam i :=
    eigenvalue_pos_of_pos (hP_symm.hasEigenvalue_eigenvalues rfl i) hP_pos
  have hPb (j) : P (b j) = lam j • b j := by simp [b, lam]
  let μ := fun i ↦ (√(lam i))⁻¹; let μinv := fun i ↦ √(lam i)
  let A : E →ₗ[ℝ] E := ∑ i, μ i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  let Ainv : E →ₗ[ℝ] E := ∑ i, μinv i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hA_b := diagRankOne_apply b μ; have hAinv_b := diagRankOne_apply b μinv
  have hA_symm := diagRankOne_isSymmetric b μ; have hAinv_symm := diagRankOne_isSymmetric b μinv
  have hAAinv : A ∘ₗ Ainv = LinearMap.id := b.toBasis.ext fun j ↦ by
    change A (Ainv (b j)) = b j
    rw [hAinv_b j, map_smul, hA_b j, smul_smul]; simp [μ, μinv, (Real.sqrt_pos.2 (hlam_pos j)).ne']
  have hAinvA : Ainv ∘ₗ A = LinearMap.id := b.toBasis.ext fun j ↦ by
    change Ainv (A (b j)) = b j
    rw [hA_b j, map_smul, hAinv_b j, smul_smul]; simp [μ, μinv, (Real.sqrt_pos.2 (hlam_pos j)).ne']
  have hAinv_sq : Ainv ∘ₗ Ainv = P := b.toBasis.ext fun j ↦ by
    change Ainv (Ainv (b j)) = P (b j)
    rw [hAinv_b j, map_smul, hAinv_b j, smul_smul, hPb j]
    simp [μinv, Real.mul_self_sqrt (hlam_pos j).le]
  have hA_pos : ∀ x ≠ 0, 0 < ⟪x, A x⟫_ℝ := fun x hx ↦ by
    have hAx : A x = ∑ i, (μ i * ⟪b i, x⟫_ℝ) • b i := by
      conv_lhs => rw [← b.sum_repr' x, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hA_b i, smul_smul]; ring_nf
    have hsum : ⟪x, A x⟫_ℝ = ∑ i, μ i * ⟪b i, x⟫_ℝ ^ 2 := by
      rw [hAx, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_right, real_inner_comm x (b i)]; ring
    have hnorm : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    obtain ⟨i₀, hi₀⟩ : ∃ i, ⟪b i, x⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (norm_eq_zero.1 (sq_eq_zero_iff.1 (by simp [hnorm, hall])))
    have hterm := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (hlam_pos i₀))) (sq_pos_of_ne_zero hi₀)
    have hle := Finset.single_le_sum (f := fun i ↦ μ i * ⟪b i, x⟫_ℝ ^ 2)
      (fun i _ ↦ mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sq_nonneg _)) (Finset.mem_univ i₀)
    rw [hsum]; exact lt_of_lt_of_le hterm hle
  have hA_comm : ∀ g : E ≃ₗᵢ[ℝ] E, Q g → A ∘ₗ g.toLinearMap = g.toLinearMap ∘ₗ A := fun g hg ↦ by
    refine b.toBasis.ext fun j ↦ ?_
    have hPg : P (g (b j)) = lam j • g (b j) := by
      have hc := LinearMap.congr_fun (hP_comm g hg) (b j)
      change P (g (b j)) = g (P (b j)) at hc; rw [hc, hPb j, map_smul]
    have hrep : g (b j) = ∑ i, ⟪b i, g (b j)⟫_ℝ • b i := (b.sum_repr' (g (b j))).symm
    have hcoeff (i) : ⟪b i, g (b j)⟫_ℝ * lam i = ⟪b i, g (b j)⟫_ℝ * lam j := by
      have h3 : ⟪b i, P (g (b j))⟫_ℝ = ⟪b i, lam j • g (b j)⟫_ℝ := congrArg _ hPg
      conv_lhs at h3 => rw [hrep, map_sum, inner_sum]
      conv_rhs at h3 => rw [hrep, Finset.smul_sum, inner_sum]
      simpa [hPb, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, mul_comm] using h3
    have hAg : A (g (b j)) = μ j • g (b j) := by
      calc A (g (b j)) = ∑ i, (⟪b i, g (b j)⟫_ℝ * μ i) • b i := by
            conv_lhs => rw [hrep, map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hA_b i, smul_smul]
        _ = ∑ i, (⟪b i, g (b j)⟫_ℝ * μ j) • b i := Finset.sum_congr rfl fun i _ ↦ by
            by_cases heq : lam i = lam j
            · simp [μ, heq]
            · have hc0 : ⟪b i, g (b j)⟫_ℝ = 0 :=
                by_contra fun hne ↦ heq (mul_left_cancel₀ hne (hcoeff i))
              simp [hc0]
        _ = μ j • g (b j) := by
            conv_rhs => rw [hrep, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
    change A (g (b j)) = g (A (b j)); rw [hAg, hA_b j, map_smul]
  refine ⟨A, hA_symm, hA_pos, hA_comm, ?_⟩
  rw [hS]; ext y; simp only [Set.mem_ofPred_eq, mem_image, mem_closedBall_zero_iff]
  have hAAinv' (z : E) : A (Ainv z) = z := by
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hAAinv z
  have hAinvA' (z : E) : Ainv (A z) = z := by
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hAinvA z
  have hAinv_sq' (z : E) : Ainv (Ainv z) = P z := by
    simpa only [LinearMap.coe_comp, Function.comp_apply] using LinearMap.congr_fun hAinv_sq z
  refine ⟨fun hy ↦ ⟨Ainv y, ?_, hAAinv' y⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · have hsq : ‖Ainv y‖ ^ 2 = ⟪y, P y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, hAinv_symm y (Ainv y), hAinv_sq']
    nlinarith [norm_nonneg (Ainv y)]
  · subst hxy
    have hsq : ⟪A x, P (A x)⟫_ℝ = ‖x‖ ^ 2 := by
      rw [← hAinv_sq' (A x), hAinvA' x, hA_symm x (Ainv x), hAAinv' x, real_inner_self_eq_norm_sq]
    rw [hsq]; nlinarith [norm_nonneg x]

private theorem pairMatrix_entry_eq_of_comm {n : ℕ} (hn : 3 ≤ n) (A : PairSpace n →ₗ[ℝ] PairSpace n)
    (hcomm : ∀ σ : Equiv.Perm (Fin n),
      A ∘ₗ (permAction n σ).toLinearMap = (permAction n σ).toLinearMap ∘ₗ A) :
    ∃ α β γ : ℝ, (n = 3 → γ = 2 * β) ∧ A = pairOp n α β γ := by
  let M (e f : UnorderedPair n) : ℝ := (A (EuclideanSpace.single f 1)).ofLp e
  have hM_perm (σ : Equiv.Perm (Fin n)) (e f : UnorderedPair n) :
      M (permPair σ e) (permPair σ f) = M e f := by
    have h1 := LinearMap.congr_fun (hcomm σ.symm) (EuclideanSpace.single f 1)
    change A (permAction n σ.symm (EuclideanSpace.single f 1)) =
      permAction n σ.symm (A (EuclideanSpace.single f 1)) at h1
    rw [permAction_single, Equiv.symm_symm] at h1
    simpa [M, permAction_apply, ← permPair_symm] using
      congrArg (fun z : PairSpace n ↦ z.ofLp (permPair σ e)) h1
  let p₀ : Fin n := ⟨0, by omega⟩; let p₁ : Fin n := ⟨1, by omega⟩; let p₂ : Fin n := ⟨2, by omega⟩
  have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have h12 : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
  let e₀ := mkPair h01; let f₀ := mkPair h12
  let α := M e₀ e₀; let β := M e₀ f₀
  have hM_diag (e : UnorderedPair n) : M e e = α := by
    obtain ⟨σ, hσ⟩ := exists_permPair_eq e₀ e; rw [← hσ, hM_perm]
  have hM_adj {e f : UnorderedPair n} (h : (e.1 ∩ f.1).card = 1) : M e f = β := by
    have h0_adj : (e₀.1 ∩ f₀.1).card = 1 := by
      have hinter : e₀.1 ∩ f₀.1 = {p₁} := by
        ext x; simp only [e₀, f₀, mkPair_val, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨?_, fun h ↦ ⟨Or.inr h, Or.inl h⟩⟩
        rintro ⟨h1 | h1, h2 | h2⟩ <;> simp_all [p₀, p₁, p₂, Fin.ext_iff]
      rw [hinter, Finset.card_singleton]
    obtain ⟨σ, hσ1, hσ2⟩ := exists_permPair_eq_adj h0_adj h; rw [← hσ1, ← hσ2, hM_perm]
  have hγ : ∃ γ : ℝ, (n = 3 → γ = 2 * β) ∧
      ∀ e f : UnorderedPair n, M e f = pairMatrix n α β γ e f := by
    obtain rfl | hn4 := eq_or_lt_of_le hn
    · refine ⟨2 * β, fun _ ↦ rfl, fun e f ↦ ?_⟩
      rcases unorderedPair_inter_card_trichotomy e f with rfl | h1 | hd
      · simp [hM_diag]
      · rw [hM_adj h1, pairMatrix_adj _ _ _ h1]
      · exact absurd hd (not_disjoint_three e f)
    · let p₃ : Fin n := ⟨3, by omega⟩; have h23 : p₂ ≠ p₃ := by simp [p₂, p₃, Fin.ext_iff]
      let g₀ := mkPair h23
      have hdisj₀ : Disjoint e₀.1 g₀.1 := Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
        simp only [e₀, g₀, mkPair_val, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
          simp [p₀, p₁, p₂, p₃, Fin.ext_iff] at h
      refine ⟨M e₀ g₀, fun hn3 ↦ by omega, fun e f ↦ ?_⟩
      rcases unorderedPair_inter_card_trichotomy e f with rfl | h1 | hd
      · simp [hM_diag]
      · rw [hM_adj h1, pairMatrix_adj _ _ _ h1]
      · obtain ⟨σ, hσ1, hσ2⟩ := exists_permPair_eq_disj hdisj₀ hd
        rw [← hσ1, ← hσ2, hM_perm, hσ1, hσ2, pairMatrix_disj _ _ _ hd]
  obtain ⟨γ, hγ3, hM_eq⟩ := hγ
  refine ⟨α, β, γ, hγ3, LinearMap.ext fun x ↦ PiLp.ext fun e ↦ ?_⟩
  have hx : x = ∑ f, x.ofLp f • EuclideanSpace.single f 1 := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
      ((EuclideanSpace.basisFun (UnorderedPair n) ℝ).sum_repr' x).symm
  conv_lhs => rw [hx, map_sum]
  rw [WithLp.ofLp_sum]; simp only [Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
    pairOp_apply]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [← hM_eq e f, mul_comm]

/-- **Symmetry form of the inner John ellipsoid.** -/
theorem johnEllipsoid_metricPolytope_form {n : ℕ} (hn : 3 ≤ n) {E : Set (PairSpace n)}
    (hE : IsJohnEllipsoid (metricPolytope n) E) :
    ∃ α β γ δ : ℝ, (pairOp n α β γ).IsSymmetric ∧ (∀ x ≠ 0, 0 < ⟪x, pairOp n α β γ x⟫_ℝ) ∧
      (n = 3 → γ = 2 * β) ∧ E = pairEllipsoid n α β γ δ := by
  have hinv := permAction_image_eq_of_isJohnEllipsoid hE
  obtain ⟨T, c, hE_eq⟩ := isEllipsoid_iff_exists_linearEquiv_add.1 hE.isEllipsoid
  have hc_fix (σ : Equiv.Perm (Fin n)) : permAction n σ c = c := by
    have h1 :
        (fun x ↦ ((T.trans (permAction n σ).toLinearEquiv) : PairSpace n ≃ₗ[ℝ] PairSpace n) x +
          permAction n σ c) '' closedBall (0 : PairSpace n) 1 =
        (fun x ↦ T x + c) '' closedBall (0 : PairSpace n) 1 := by
      calc _ = permAction n σ '' ((fun x ↦ T x + c) '' closedBall (0 : PairSpace n) 1) := by
            ext y
            simp only [mem_image, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv]
            exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨T x + c, ⟨x, hx, rfl⟩, by simp [map_add, hxy]⟩,
              fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, ← map_add]⟩⟩
        _ = permAction n σ '' E := by rw [← hE_eq]
        _ = E := hinv σ
        _ = _ := hE_eq
    exact IsEllipsoid.center_unique h1
  obtain ⟨δ, rfl⟩ : ∃ δ : ℝ, c = constVec n δ := by
    obtain ⟨e₀⟩ := nonempty_unorderedPair (by omega : 2 ≤ n)
    refine ⟨c.ofLp e₀, PiLp.ext fun e ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := exists_permPair_eq e₀ e
    rw [constVec_apply, ← hσ, ← permAction_apply, hc_fix σ]
  let E₀ : Set (PairSpace n) := T '' closedBall (0 : PairSpace n) 1
  have hE₀_eq : E = constVec n δ +ᵥ E₀ := by
    rw [hE_eq]; ext y; simp only [E₀, mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨T x, ⟨x, hx, rfl⟩, by rw [← hxy, add_comm]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_comm]⟩⟩
  have hE₀_inv (σ : Equiv.Perm (Fin n)) : permAction n σ '' E₀ = E₀ := by
    have hadd (z : PairSpace n) : z ∈ E₀ ↔ z + constVec n δ ∈ E := by
      rw [hE₀_eq, mem_vadd_set]; exact ⟨fun hz ↦ ⟨z, hz, add_comm _ _⟩,
        fun ⟨w, hw, h⟩ ↦ by rw [vadd_eq_add, add_comm] at h; exact (add_right_cancel h) ▸ hw⟩
    ext y; refine ⟨fun ⟨z, hz, hzy⟩ ↦ (hadd y).2 ?_, fun hy ↦ ⟨permAction n σ.symm y, (hadd _).2 ?_,
        by rw [← permAction_symm, (permAction n σ).apply_symm_apply]⟩⟩
    · rw [← hzy, ← permAction_constVec n σ δ, ← map_add, ← hinv σ]
      exact ⟨z + constVec n δ, (hadd z).1 hz, rfl⟩
    · have heq : permAction n σ (permAction n σ.symm y + constVec n δ) = y + constVec n δ := by
        rw [map_add, ← permAction_symm, (permAction n σ).apply_symm_apply, permAction_constVec]
      obtain ⟨w, hw, hweq⟩ := (hinv σ).symm ▸ (hadd y).1 hy
      rwa [(permAction n σ).injective (heq.trans hweq.symm)]
  obtain ⟨P, ⟨hP_symm, hP_pos, hP_eq⟩, -⟩ := IsEllipsoid.eq_setOf_inner_le_one T (rfl : E₀ = _)
  obtain ⟨A, hA_symm, hA_pos, hA_comm, hE₀_A⟩ := exists_symm_posDef_sqrt_inv hP_symm hP_pos hP_eq
    (fun g ↦ ∃ σ : Equiv.Perm (Fin n), g = permAction n σ) (by
      rintro g ⟨σ, rfl⟩
      exact IsEllipsoid.commute_of_image_linearIsometryEquiv_eq hP_symm hP_pos hP_eq (hE₀_inv σ))
  obtain ⟨α, β, γ, hγ3, hA_eq⟩ :=
    pairMatrix_entry_eq_of_comm hn A fun σ ↦ hA_comm (permAction n σ) ⟨σ, rfl⟩
  refine ⟨α, β, γ, δ, hA_eq ▸ hA_symm, hA_eq ▸ hA_pos, hγ3, ?_⟩
  rw [hE₀_eq, hE₀_A, hA_eq, pairEllipsoid_def]
  ext y; simp only [mem_vadd_set, mem_image, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, add_comm]⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨pairOp n α β γ x, ⟨x, hx, rfl⟩, by rw [← hxy, add_comm]⟩⟩
end AlphaBetaForm

end Papers.arxiv_2305_02113
