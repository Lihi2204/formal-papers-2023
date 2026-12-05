module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoko Chisaki, Ryoh Fuji-Hara, Nobuko
   Miyamoto, "Optimality and Constructions of Spanning Bipartite Block Designs",
   arXiv:2308.16401 (v1), https://arxiv.org/abs/2308.16401v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2308_16401.Optimality

/-!
# Semi-Regularity and A-Optimality of Spanning Bipartite Block Designs

This module formalizes under standard Lean axioms the semi-regularity, spectral, and A-optimality
theory for spanning bipartite block designs from Section 3.2 (plus the A-optimality criterion and
spectral multiplicity Corollary from Section 3.1) of `arXiv:2308.16401v1` (`SBBD.tex`).

## Main declarations

- **Semi-regular bipartite subgraphs and class $\Omega$**:
  `Papers.arxiv_2308_16401.IsSemiRegularBipartite`,
  `Papers.arxiv_2308_16401.IsRegularBipartite`,
  `Papers.arxiv_2308_16401.IsInClassOmega`,
  `Papers.arxiv_2308_16401.IsSemiRegularSBBD`,
  `Papers.arxiv_2308_16401.IsRegularSBBD`,
  `Papers.arxiv_2308_16401.IsMatrixSemiRegularSBBD`.
- **Spectral invariants and zero-eigenvalue subspace**:
  `Papers.arxiv_2308_16401.interactionEigenvalues`,
  `Papers.arxiv_2308_16401.aOptCriterion`,
  `Papers.arxiv_2308_16401.IsAOptimumIn`,
  `Papers.arxiv_2308_16401.IsMatrixSBBDStar.interactionEigenvalues_eq`,
  `Papers.arxiv_2308_16401.IsInClassOmega.gram_mulVec_allOnesVec`,
  `Papers.arxiv_2308_16401.IsInClassOmega.gram_mulVec_kronecker_allOnes_right`,
  `Papers.arxiv_2308_16401.IsInClassOmega.gram_mulVec_kronecker_allOnes_left`,
  `Papers.arxiv_2308_16401.IsInClassOmega.interactionEigenvalues_pos_and_sum_eq`,
  `Papers.arxiv_2308_16401.IsInClassOmega.gram_and_infoPseudoinverse_eigenbasis_expansion`.
- **A-optimality main results**:
  `Papers.arxiv_2308_16401.IsInClassOmega.isAOptimum_of_equal_eigenvalues`,
  `Papers.arxiv_2308_16401.IsMatrixSBBDStar.isInClassOmega`,
  `Papers.arxiv_2308_16401.IsMatrixSemiRegularSBBD.isInClassOmega`,
  `Papers.arxiv_2308_16401.IsMatrixSemiRegularSBBD.isAOptimumIn_classOmega`,
  `Papers.arxiv_2308_16401.IsSemiRegularSBBD.isAOptimumIn_classOmega`.

## Source correspondence

Corresponds to `arXiv:2308.16401v1` (`SBBD.tex`), Section 3:
- Definition 3.1 (A-optimality, equation `(6)`, line 316) and Corollary 3.5 (,
  line 465).
- Subsection 3.2: semi-regular and regular bipartite graphs, class $\Omega$ (conditions
  (C1)--(C3)), Lemma 3.6 (, , line 501), Lemma 3.7 (,
  , , line 529), and Theorem 3.8 (A-optimality of semi-regular
  SBBD, line 576).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2308_16401

/-! ### 1. Eigenvalue Spectrum on the Interaction Subspace and A-Optimality Criterion -/

section AOptimalityCriterion

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff' {n : Type*} [Fintype n] {v : n → ℝ} :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)]
  exact ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

private lemma dotProduct_transpose_mulVec' {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (a : m → ℝ) (v : n → ℝ) : (Xᵀ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ (X *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_symm_mulVec' {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : Pᵀ = P) (u v : n → ℝ) : u ⬝ᵥ (P *ᵥ v) = (P *ᵥ u) ⬝ᵥ v := by
  rw [← dotProduct_transpose_mulVec', hP]

private lemma mulVec_eq_zero_of_gram_mulVec_eq_zero' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) {v : κ → ℝ} (hv : (Xᵀ * X) *ᵥ v = 0) : X *ᵥ v = 0 := by
  apply dotProduct_self_eq_zero_iff'.mp
  rw [← dotProduct_transpose_mulVec', Matrix.mulVec_mulVec, hv, zero_dotProduct]

private lemma innerProduct_euclidean_eq_dotProduct {κ : Type*} [Fintype κ]
    (u v : EuclideanSpace ℝ κ) :
    @inner ℝ (EuclideanSpace ℝ κ) _ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma toEuclideanLin_apply' {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := rfl

/-- The interaction subspace embedded inside `EuclideanSpace ℝ (V₁ × V₂)`. -/
def interactionEuclidSub {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] :
    Submodule ℝ (EuclideanSpace ℝ (V₁ × V₂)) :=
  (interactionSubspace V₁ V₂).comap
    (WithLp.linearEquiv 2 ℝ (V₁ × V₂ → ℝ) : EuclideanSpace ℝ (V₁ × V₂) →ₗ[ℝ] _)

theorem finrank_interactionEuclidSub (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    Module.finrank ℝ (interactionEuclidSub (V₁ := V₁) (V₂ := V₂)) =
      (Fintype.card V₁ - 1) * (Fintype.card V₂ - 1) := by
  let e := WithLp.linearEquiv 2 ℝ (V₁ × V₂ → ℝ)
  have hmap : interactionEuclidSub (V₁ := V₁) (V₂ := V₂) =
      (interactionSubspace V₁ V₂).map (e.symm : (V₁ × V₂ → ℝ) →ₗ[ℝ] _) := by
    ext v; simp [interactionEuclidSub, e]
  rw [hmap, LinearEquiv.finrank_map_eq, finrank_interactionSubspace]

/-- Restriction of `Matrix.toEuclideanLin (Xᵀ * X)` to `interactionEuclidSub`. -/
noncomputable def gramRestrictedOp {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) :
    interactionEuclidSub (V₁ := V₁) (V₂ := V₂) →ₗ[ℝ]
      interactionEuclidSub (V₁ := V₁) (V₂ := V₂) := by
  classical
  exact (Matrix.toEuclideanLin (Xᵀ * X)).restrict fun x hx ↦ by
    change ((Matrix.toEuclideanLin (Xᵀ * X)) x).ofLp ∈ interactionSubspace V₁ V₂
    rw [toEuclideanLin_apply']; exact hinv x.ofLp hx

theorem gramRestrictedOp_apply {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂)
    (x : interactionEuclidSub (V₁ := V₁) (V₂ := V₂)) :
    ((gramRestrictedOp X hinv x : EuclideanSpace ℝ (V₁ × V₂))).ofLp =
      (Xᵀ * X) *ᵥ (x : EuclideanSpace ℝ (V₁ × V₂)).ofLp := by
  classical rfl

theorem isSymmetric_gramRestrictedOp {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) :
    (gramRestrictedOp X hinv).IsSymmetric := by
  classical
  intro x y
  change @inner ℝ (EuclideanSpace ℝ (V₁ × V₂)) _
      ((Matrix.toEuclideanLin (Xᵀ * X)) (x : EuclideanSpace ℝ (V₁ × V₂)))
      (y : EuclideanSpace ℝ (V₁ × V₂)) =
    @inner ℝ (EuclideanSpace ℝ (V₁ × V₂)) _ (x : EuclideanSpace ℝ (V₁ × V₂))
      ((Matrix.toEuclideanLin (Xᵀ * X)) (y : EuclideanSpace ℝ (V₁ × V₂)))
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (show (Xᵀ * X).IsHermitian by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose])
  exact hsym (x : EuclideanSpace ℝ (V₁ × V₂)) (y : EuclideanSpace ℝ (V₁ × V₂))

/-- The $(|V_1| - 1)(|V_2| - 1)$ eigenvalues of $X^T X$ restricted to the interaction subspace,
ordered decreasingly, when $X^T X$ leaves `interactionSubspace V₁ V₂` invariant. -/
noncomputable def interactionEigenvalues {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) :
    Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1)) → ℝ :=
  (isSymmetric_gramRestrictedOp X hinv).eigenvalues (finrank_interactionEuclidSub V₁ V₂)

theorem interactionEigenvalues_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) :
    interactionEigenvalues X hinv =
      (isSymmetric_gramRestrictedOp X hinv).eigenvalues (finrank_interactionEuclidSub V₁ V₂) :=
  rfl

/-- All `interactionEigenvalues` are nonnegative because $X^T X$ is positive semidefinite. -/
theorem interactionEigenvalues_nonneg {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂)
    (m : Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1))) :
    0 ≤ interactionEigenvalues X hinv m := by
  have heig : Module.End.HasEigenvalue (gramRestrictedOp X hinv)
      (interactionEigenvalues X hinv m) := by
    rw [interactionEigenvalues_def]
    exact (isSymmetric_gramRestrictedOp X hinv).hasEigenvalue_eigenvalues
      (finrank_interactionEuclidSub V₁ V₂) m
  refine eigenvalue_nonneg_of_nonneg heig fun x ↦ ?_
  have hinner : @inner ℝ (interactionEuclidSub (V₁ := V₁) (V₂ := V₂)) _ x
      (gramRestrictedOp X hinv x) =
      (X *ᵥ (x : EuclideanSpace ℝ (V₁ × V₂)).ofLp) ⬝ᵥ
        (X *ᵥ (x : EuclideanSpace ℝ (V₁ × V₂)).ofLp) := by
    change @inner ℝ (EuclideanSpace ℝ (V₁ × V₂)) _ (x : EuclideanSpace ℝ (V₁ × V₂))
        (gramRestrictedOp X hinv x : EuclideanSpace ℝ (V₁ × V₂)) = _
    rw [innerProduct_euclidean_eq_dotProduct, gramRestrictedOp_apply,
      ← Matrix.mulVec_mulVec, dotProduct_comm (x : EuclideanSpace ℝ (V₁ × V₂)).ofLp,
      dotProduct_transpose_mulVec', dotProduct_comm]
  have hpos := dotProduct_self_nonneg' (X *ᵥ (x : EuclideanSpace ℝ (V₁ × V₂)).ofLp)
  simpa [RCLike.re_to_real, hinner] using hpos

/-- For any $\mathrm{SBBD}^*$ design matrix $X$ with parameter quadruple `Λ`, $X^T X$ leaves
`interactionSubspace V₁ V₂` invariant and every interaction eigenvalue equals `sbbdAlpha Λ` (with
multiplicity $(|V_1| - 1)(|V_2| - 1)$). -/
theorem IsMatrixSBBDStar.interactionEigenvalues_eq {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} (hX : IsMatrixSBBDStar X Λ) :
    (∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) ∧
      ∀ (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂)
        (m : Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1))),
        interactionEigenvalues X hinv m = sbbdAlpha Λ := by
  have hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂ := by
    intro τ hτ
    rw [hX.gram_mulVec_of_mem_interactionSubspace hτ]
    exact Submodule.smul_mem _ _ hτ
  refine ⟨hinv, fun hinv' m ↦ ?_⟩
  have hT_smul : gramRestrictedOp X hinv' = sbbdAlpha Λ • LinearMap.id := by
    ext x p
    have hxmem : (x : EuclideanSpace ℝ (V₁ × V₂)).ofLp ∈ interactionSubspace V₁ V₂ := x.2
    have hmul := congr_fun (hX.gram_mulVec_of_mem_interactionSubspace hxmem) p
    change ((gramRestrictedOp X hinv' x : EuclideanSpace ℝ (V₁ × V₂)).ofLp) p =
      (sbbdAlpha Λ • (x : EuclideanSpace ℝ (V₁ × V₂)).ofLp) p
    rw [gramRestrictedOp_apply, hmul]
  have hsym := isSymmetric_gramRestrictedOp X hinv'
  let v := hsym.eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂) m
  have hev := hsym.apply_eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂) m
  have hne : v ≠ 0 := (hsym.eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂)).toBasis.ne_zero m
  have hev' : gramRestrictedOp X hinv' v = sbbdAlpha Λ • v := by
    rw [hT_smul, LinearMap.smul_apply, LinearMap.id_apply]
  have hsub : (interactionEigenvalues X hinv' m - sbbdAlpha Λ) • v = 0 := by
    rw [sub_smul, sub_eq_zero, interactionEigenvalues_def]
    exact congrArg (· ) (hev.symm.trans hev')
  rcases smul_eq_zero.mp hsub with h0 | hv0
  · exact sub_eq_zero.mp h0
  · exact False.elim (hne hv0)

/-- For any $\mathrm{SBBD}^*$ where all basic contrasts are estimable, all
$(|V_1| - 1)(|V_2| - 1)$ interaction eigenvalues of $X^T X$ are identical (equal to
`sbbdAlpha Λ`), and strictly positive whenever $|V_1|, |V_2| \ge 2$. -/
theorem IsMatrixSBBDStar.interactionEigenvalues_pos_and_const {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (hX : IsMatrixSBBDStar X Λ)
    (hest : ∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) :
    ∃ hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂,
      (∀ m, interactionEigenvalues X hinv m = sbbdAlpha Λ) ∧
        ((2 ≤ Fintype.card V₁ ∧ 2 ≤ Fintype.card V₂) → 0 < sbbdAlpha Λ) := by
  obtain ⟨hinv, heq⟩ := hX.interactionEigenvalues_eq
  refine ⟨hinv, heq hinv, fun hcard ↦ ?_⟩
  classical
  exact ((hX.sbbdAlpha_nonneg_and_estimable_iff hcard.1 hcard.2).2.1).mp hest

/-- A-optimality objective $\Phi_A(X) = \sum_{m=1}^{(v_1-1)(v_2-1)} \frac{1}{\alpha_m}$
given the positive interaction eigenvalues of $X^T X$. -/
noncomputable def aOptCriterion {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) : ℝ :=
  ∑ m : Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1)),
    (interactionEigenvalues X hinv m)⁻¹

theorem aOptCriterion_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) :
    aOptCriterion X hinv =
      ∑ m : Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1)),
        (interactionEigenvalues X hinv m)⁻¹ := rfl

/-- When all $(|V_1|-1)(|V_2|-1)$ interaction eigenvalues equal $\alpha$, `aOptCriterion X hinv`
equals $\frac{(|V_1|-1)(|V_2|-1)}{\alpha}$. -/
theorem aOptCriterion_eq_of_const {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂)
    {α : ℝ} (hconst : ∀ m, interactionEigenvalues X hinv m = α) :
    aOptCriterion X hinv =
      (((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1) : ℕ) : ℝ) * α⁻¹ := by
  rw [aOptCriterion_def]; simp [hconst]

/-- A design matrix $X$ in a class $\Xi$ (whose Gram matrix preserves `interactionSubspace` with
strictly positive interaction eigenvalues) is *A-optimum relative to $\Xi$* if $X \in \Xi$, all
interaction eigenvalues of $X$ are strictly positive, and `aOptCriterion X hX ≤ aOptCriterion Y hY`
for every $Y \in \Xi$ with strictly positive interaction eigenvalues. -/
def IsAOptimumIn {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (Ξ : Set (Matrix ι (V₁ × V₂) ℝ)) (X : Matrix ι (V₁ × V₂) ℝ)
    (hX : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) : Prop :=
  X ∈ Ξ ∧ (∀ m, 0 < interactionEigenvalues X hX m) ∧
    ∀ Y ∈ Ξ,
      ∀ hY : ∀ τ ∈ interactionSubspace V₁ V₂, (Yᵀ * Y) *ᵥ τ ∈ interactionSubspace V₁ V₂,
        (∀ m, 0 < interactionEigenvalues Y hY m) →
          aOptCriterion X hX ≤ aOptCriterion Y hY

theorem isAOptimumIn_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (Ξ : Set (Matrix ι (V₁ × V₂) ℝ)) (X : Matrix ι (V₁ × V₂) ℝ)
    (hX : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) :
    IsAOptimumIn Ξ X hX =
      (X ∈ Ξ ∧ (∀ m, 0 < interactionEigenvalues X hX m) ∧
        ∀ Y ∈ Ξ,
          ∀ hY : ∀ τ ∈ interactionSubspace V₁ V₂, (Yᵀ * Y) *ᵥ τ ∈ interactionSubspace V₁ V₂,
            (∀ m, 0 < interactionEigenvalues Y hY m) →
              aOptCriterion X hX ≤ aOptCriterion Y hY) := rfl

@[simp, grind =] theorem isAOptimumIn_iff {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    {Ξ : Set (Matrix ι (V₁ × V₂) ℝ)} {X : Matrix ι (V₁ × V₂) ℝ}
    {hX : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂} :
    IsAOptimumIn Ξ X hX ↔
      X ∈ Ξ ∧ (∀ m, 0 < interactionEigenvalues X hX m) ∧
        ∀ Y ∈ Ξ,
          ∀ hY : ∀ τ ∈ interactionSubspace V₁ V₂, (Yᵀ * Y) *ᵥ τ ∈ interactionSubspace V₁ V₂,
            (∀ m, 0 < interactionEigenvalues Y hY m) →
              aOptCriterion X hX ≤ aOptCriterion Y hY := Iff.rfl

end AOptimalityCriterion

/-! ### 2. Semi-Regular Bipartite Graphs, Class $\Omega$, and Kernel Eigenvectors -/

section SemiRegularAndClassOmega

/-- A bipartite subgraph `G` on `V₁ ⊕ V₂` is *semi-regular* with left degree `k₁` and right
degree `k₂` if `G ≤ completeBipartiteGraph V₁ V₂`, every `i : V₁` has `k₁` neighbors in `V₂`, and
every `j : V₂` has `k₂` neighbors in `V₁`. -/
def IsSemiRegularBipartite {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (k₁ k₂ : ℕ) : Prop :=
  IsBipartiteBlock V₁ V₂ G ∧
    (∀ i : V₁, (by classical exact ((Finset.univ : Finset V₂).filter
      (fun j ↦ G.Adj (Sum.inl i) (Sum.inr j))).card) = k₁) ∧
    ∀ j : V₂, (by classical exact ((Finset.univ : Finset V₁).filter
      (fun i ↦ G.Adj (Sum.inl i) (Sum.inr j))).card) = k₂

theorem isSemiRegularBipartite_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (k₁ k₂ : ℕ) :
    IsSemiRegularBipartite G k₁ k₂ =
      (IsBipartiteBlock V₁ V₂ G ∧
        (∀ i : V₁, (by classical exact ((Finset.univ : Finset V₂).filter
          (fun j ↦ G.Adj (Sum.inl i) (Sum.inr j))).card) = k₁) ∧
        ∀ j : V₂, (by classical exact ((Finset.univ : Finset V₁).filter
          (fun i ↦ G.Adj (Sum.inl i) (Sum.inr j))).card) = k₂) := rfl

@[simp, grind =] theorem isSemiRegularBipartite_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj] {k₁ k₂ : ℕ} :
    IsSemiRegularBipartite G k₁ k₂ ↔
      IsBipartiteBlock V₁ V₂ G ∧
        (∀ i : V₁, ((Finset.univ : Finset V₂).filter (fun j ↦ G.Adj (Sum.inl i) (Sum.inr j))).card
          = k₁) ∧
        ∀ j : V₂, ((Finset.univ : Finset V₁).filter (fun i ↦ G.Adj (Sum.inl i) (Sum.inr j))).card
          = k₂ := by
  rw [isSemiRegularBipartite_def]
  refine and_congr_right' (and_congr
    (forall_congr' fun _ ↦ by rw [Finset.filter_congr_decidable])
    (forall_congr' fun _ ↦ by rw [Finset.filter_congr_decidable]))

/-- A bipartite subgraph `G` is *regular* of degree `k` if it is semi-regular with `k₁ = k` and
`k₂ = k`. -/
def IsRegularBipartite {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (k : ℕ) : Prop :=
  IsSemiRegularBipartite G k k

theorem isRegularBipartite_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (k : ℕ) :
    IsRegularBipartite G k = IsSemiRegularBipartite G k k := rfl

@[simp, grind =] theorem isRegularBipartite_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {k : ℕ} :
    IsRegularBipartite G k ↔ IsSemiRegularBipartite G k k := Iff.rfl

/-- Double counting for any semi-regular bipartite graph: $|V_1| k_1 = |V_2| k_2$. -/
theorem IsSemiRegularBipartite.card_mul_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {k₁ k₂ : ℕ} (h : IsSemiRegularBipartite G k₁ k₂) :
    Fintype.card V₁ * k₁ = Fintype.card V₂ * k₂ := by
  classical
  have h1 : ∑ i : V₁, ((Finset.univ : Finset V₂).filter
      (fun j ↦ G.Adj (Sum.inl i) (Sum.inr j))).card = Fintype.card V₁ * k₁ := by
    simp_rw [h.2.1]; simp
  have h2 : ∑ j : V₂, ((Finset.univ : Finset V₁).filter
      (fun i ↦ G.Adj (Sum.inl i) (Sum.inr j))).card = Fintype.card V₂ * k₂ := by
    simp_rw [h.2.2]; simp
  rw [← h1, ← h2]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Every regular bipartite graph on nonempty vertex parts satisfies `|V₁| = |V₂|` when `0 < k`. -/
theorem IsRegularBipartite.card_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {k : ℕ} (h : IsRegularBipartite G k) (hk : 0 < k) :
    Fintype.card V₁ = Fintype.card V₂ :=
  Nat.eq_of_mul_eq_mul_right hk h.card_mul_eq

/-- Class $\Omega(V_1, V_2, \iota, \mu, k_1, k_2)$ of design matrices `X` whose columns each have
`μ` ones, whose rows correspond to `(k₁, k₂)`-semi-regular bipartite blocks, and for which all
elementary contrasts are estimable. -/
def IsInClassOmega {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype ι] (X : Matrix ι (V₁ × V₂) ℝ) (mu k₁ k₂ : ℕ) : Prop :=
  IsZeroOneMatrix X ∧
    (∀ p : V₁ × V₂,
      (by classical exact ((Finset.univ : Finset ι).filter (fun r ↦ X r p = 1)).card) = mu) ∧
    (∃ blocks : ι → SimpleGraph (V₁ ⊕ V₂),
      (∀ r : ι, IsSemiRegularBipartite (blocks r) k₁ k₂) ∧ X = designMatrix ℝ blocks) ∧
    (∀ i j : V₁, i ≠ j → ∀ i' j' : V₂, i' ≠ j' →
      IsEstimable X (elemContrastVec i j i' j'))

theorem isInClassOmega_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) (mu k₁ k₂ : ℕ) :
    IsInClassOmega X mu k₁ k₂ =
      (IsZeroOneMatrix X ∧
        (∀ p : V₁ × V₂,
          (by classical exact ((Finset.univ : Finset ι).filter (fun r ↦ X r p = 1)).card) = mu) ∧
        (∃ blocks : ι → SimpleGraph (V₁ ⊕ V₂),
          (∀ r : ι, IsSemiRegularBipartite (blocks r) k₁ k₂) ∧ X = designMatrix ℝ blocks) ∧
        (∀ i j : V₁, i ≠ j → ∀ i' j' : V₂, i' ≠ j' →
          IsEstimable X (elemContrastVec i j i' j'))) := rfl

@[simp, grind =] theorem isInClassOmega_iff {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} :
    IsInClassOmega X mu k₁ k₂ ↔
      IsZeroOneMatrix X ∧
        (∀ p : V₁ × V₂,
          (by classical exact ((Finset.univ : Finset ι).filter (fun r ↦ X r p = 1)).card) = mu) ∧
        (∃ blocks : ι → SimpleGraph (V₁ ⊕ V₂),
          (∀ r : ι, IsSemiRegularBipartite (blocks r) k₁ k₂) ∧ X = designMatrix ℝ blocks) ∧
        (∀ i j : V₁, i ≠ j → ∀ i' j' : V₂, i' ≠ j' →
          IsEstimable X (elemContrastVec i j i' j')) := Iff.rfl

/-- For any design matrix `X` in class $\Omega$, estimability of all elementary contrasts forces
$(|V_1| - 1)(|V_2| - 1) \le |\iota|$. -/
theorem IsInClassOmega.card_interaction_le_rows {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂) :
    (Fintype.card V₁ - 1) * (Fintype.card V₂ - 1) ≤ Fintype.card ι := by
  have hest : ∀ c ∈ interactionSubspace V₁ V₂, IsEstimable X c :=
    ((forall_interactionSubspace_isEstimable_iff X).1.mpr
      ((forall_interactionSubspace_isEstimable_iff X).2.mpr h.2.2.2))
  have hle : interactionSubspace V₁ V₂ ≤ LinearMap.range (Matrix.mulVecLin Xᵀ) := fun c hc ↦
    hest c hc
  have hfin : Module.finrank ℝ (interactionSubspace V₁ V₂) ≤
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Xᵀ)) :=
    Submodule.finrank_mono hle
  have hr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Xᵀ)) ≤
      Module.finrank ℝ (ι → ℝ) :=
    (Matrix.mulVecLin Xᵀ).finrank_range_le
  rw [finrank_interactionSubspace] at hfin
  rw [Module.finrank_fintype_fun_eq_card] at hr
  exact hfin.trans hr

/-- A matrix `X` in `IsInClassOmega X mu k₁ k₂` satisfies `blocksOfMatrix X` semi-regular of
degrees `(k₁, k₂)` and recovers `X = designMatrix ℝ (blocksOfMatrix X)`. -/
theorem IsInClassOmega.isSemiRegular_blocksOfMatrix {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂) :
    (∀ r : ι, IsSemiRegularBipartite (blocksOfMatrix X r) k₁ k₂) ∧
      X = designMatrix ℝ (blocksOfMatrix X) := by
  classical
  obtain ⟨h01, _, ⟨blocks, hsr, rfl⟩, _⟩ := h
  refine ⟨fun r ↦ ?_, (designMatrix_blocksOfMatrix h01).symm⟩
  have hblk : ∀ i j, (blocksOfMatrix (designMatrix ℝ blocks) r).Adj (Sum.inl i) (Sum.inr j) ↔
      (blocks r).Adj (Sum.inl i) (Sum.inr j) := fun i j ↦ by
    rw [blocksOfMatrix_adj_inl_inr, designMatrix_apply]; simp
  refine ⟨blocksOfMatrix_le_completeBipartiteGraph _ r, fun i ↦ ?_, fun j ↦ ?_⟩
  · have := (hsr r).2.1 i
    simpa only [Finset.filter_congr (fun j _ ↦ hblk i j)] using this
  · have := (hsr r).2.2 j
    simpa only [Finset.filter_congr (fun i _ ↦ hblk i j)] using this

/-- Every row of each submatrix $X_i$ of a matrix in `IsInClassOmega X mu k₁ k₂` has sum `k₁`, and
every row of $\sum_{i \in V_1} X_i$ is constantly `k₂`. -/
theorem IsInClassOmega.submatrix_row_and_sum_eq {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂) :
    (∀ (i : V₁) (r : ι), ∑ j : V₂, designSubmatrix X i r j = (k₁ : ℝ)) ∧
      (∀ (r : ι) (j : V₂), ∑ i : V₁, designSubmatrix X i r j = (k₂ : ℝ)) := by
  classical
  obtain ⟨_, _, ⟨blocks, hsr, rfl⟩, _⟩ := h
  refine ⟨fun i r ↦ ?_, fun r j ↦ ?_⟩
  · have hk := (hsr r).2.1 i
    simp only [designSubmatrix_apply, designMatrix_apply, Finset.sum_boole]
    exact congrArg (Nat.cast (R := ℝ)) hk
  · have hk := (hsr r).2.2 j
    simp only [designSubmatrix_apply, designMatrix_apply, Finset.sum_boole]
    exact congrArg (Nat.cast (R := ℝ)) hk

/-- Column sum of every column `p` of `X ∈ IsInClassOmega X mu k₁ k₂` equals `mu`, and the
diagonal of $X^T X$ is identically `mu`. -/
theorem IsInClassOmega.col_sum_and_gram_diag {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂) :
    (∀ p : V₁ × V₂, ∑ r : ι, X r p = (mu : ℝ)) ∧
      (∀ p : V₁ × V₂, (Xᵀ * X) p p = (mu : ℝ)) := by
  classical
  obtain ⟨h01, hcol, _, _⟩ := h
  have hsum : ∀ p : V₁ × V₂, ∑ r : ι, X r p = (mu : ℝ) := fun p ↦ by
    have hcard := hcol p
    have heq : ∑ r : ι, X r p =
        (((Finset.univ : Finset ι).filter fun r ↦ X r p = 1).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rcases h01 r p with hr | hr <;> simp [hr]
    rw [heq, hcard]
  refine ⟨hsum, fun p ↦ ?_⟩
  rw [Matrix.mul_apply]
  calc ∑ r : ι, Xᵀ p r * X r p = ∑ r : ι, X r p :=
        Finset.sum_congr rfl fun r _ ↦ by rcases h01 r p with hr | hr <;> simp [hr]
    _ = (mu : ℝ) := hsum p

/-- Under `IsInClassOmega X mu k₁ k₂`, the trace of $X^T X$ equals $\mu |V_1| |V_2|$. -/
theorem IsInClassOmega.trace_gram {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂) :
    Matrix.trace (Xᵀ * X) = (mu : ℝ) * Fintype.card V₁ * Fintype.card V₂ := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, h.col_sum_and_gram_diag.2]
  simp [Fintype.card_prod]
  ring

/-- Action of `X` and $X^T X$ on `allOnesVec (V₁ × V₂)` for any matrix in
`IsInClassOmega X mu k₁ k₂`. Let $k = |V_1| k_1 = |V_2| k_2$: then
$X \mathbf{1}_{V_1 \times V_2} = k \mathbf{1}_\iota$ and
$(X^T X) \mathbf{1}_{V_1 \times V_2} = (\mu k) \mathbf{1}_{V_1 \times V_2}$. -/
theorem IsInClassOmega.gram_mulVec_allOnesVec {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂) :
    X *ᵥ allOnesVec (V₁ × V₂) = ((Fintype.card V₁ * k₁ : ℕ) : ℝ) • allOnesVec ι ∧
      (Xᵀ * X) *ᵥ allOnesVec (V₁ × V₂) =
        ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) • allOnesVec (V₁ × V₂) := by
  have hsub := h.submatrix_row_and_sum_eq
  have hX1 : X *ᵥ allOnesVec (V₁ × V₂) = ((Fintype.card V₁ * k₁ : ℕ) : ℝ) • allOnesVec ι := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, allOnesVec_apply, mul_one,
      Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    have hrow : ∀ i : V₁, ∑ j : V₂, X r (i, j) = (k₁ : ℝ) := fun i ↦ hsub.1 i r
    simp_rw [hrow]; simp
  have hcol := h.col_sum_and_gram_diag.1
  have hXtX1 : (Xᵀ * X) *ᵥ allOnesVec (V₁ × V₂) =
      ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) • allOnesVec (V₁ × V₂) := by
    rw [← Matrix.mulVec_mulVec, hX1, Matrix.mulVec_smul]
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, allOnesVec_apply, mul_one, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Nat.cast_mul, hcol p]
    ring
  exact ⟨hX1, hXtX1⟩

/-- For any `X ∈ IsInClassOmega X mu k₁ k₂` and any zero-sum vector `z : V₁ → ℝ`,
$X (\boldsymbol{z} \otimes \mathbf{1}_{V_2}) = 0$ and
$(X^T X)(\boldsymbol{z} \otimes \mathbf{1}_{V_2}) = 0$. -/
theorem IsInClassOmega.gram_mulVec_kronecker_allOnes_right {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂)
    {z : V₁ → ℝ} (hz : IsZeroSumVec z) :
    X *ᵥ vecKronecker z (allOnesVec V₂) = 0 ∧
      (Xᵀ * X) *ᵥ vecKronecker z (allOnesVec V₂) = 0 := by
  have hsub := h.submatrix_row_and_sum_eq.1
  have hX : X *ᵥ vecKronecker z (allOnesVec V₂) = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecKronecker_apply,
      allOnesVec_apply, mul_one, Pi.zero_apply]
    have hinner : ∀ i : V₁, ∑ j : V₂, X r (i, j) * z i = (k₁ : ℝ) * z i := fun i ↦ by
      rw [← Finset.sum_mul]
      have hi : ∑ j : V₂, X r (i, j) = (k₁ : ℝ) := hsub i r
      rw [hi]
    simp_rw [hinner, ← Finset.mul_sum, isZeroSumVec_iff.mp hz, mul_zero]
  exact ⟨hX, by rw [← Matrix.mulVec_mulVec, hX, Matrix.mulVec_zero]⟩

/-- For any `X ∈ IsInClassOmega X mu k₁ k₂` and any zero-sum vector `w : V₂ → ℝ`,
$X (\mathbf{1}_{V_1} \otimes \boldsymbol{w}) = 0$ and
$(X^T X)(\mathbf{1}_{V_1} \otimes \boldsymbol{w}) = 0$. -/
theorem IsInClassOmega.gram_mulVec_kronecker_allOnes_left {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂)
    {w : V₂ → ℝ} (hw : IsZeroSumVec w) :
    X *ᵥ vecKronecker (allOnesVec V₁) w = 0 ∧
      (Xᵀ * X) *ᵥ vecKronecker (allOnesVec V₁) w = 0 := by
  have hsub := h.submatrix_row_and_sum_eq.2
  have hX : X *ᵥ vecKronecker (allOnesVec V₁) w = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecKronecker_apply,
      allOnesVec_apply, one_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ j : V₂, ∑ i : V₁, X r (i, j) * w j = (k₂ : ℝ) * w j := fun j ↦ by
      rw [← Finset.sum_mul]
      have hj : ∑ i : V₁, X r (i, j) = (k₂ : ℝ) := hsub r j
      rw [hj]
    simp_rw [hinner, ← Finset.mul_sum, isZeroSumVec_iff.mp hw, mul_zero]
  exact ⟨hX, by rw [← Matrix.mulVec_mulVec, hX, Matrix.mulVec_zero]⟩

/-- Projection action on class $\Omega$: for any `X ∈ IsInClassOmega X mu k₁ k₂`,
`(Xᵀ * X) * proj12 V₁ V₂ = 0`, `(Xᵀ * X) * proj21 V₁ V₂ = 0`, and
`(Xᵀ * X) * proj22 V₁ V₂ = (mu * k) • proj22 V₁ V₂` where `k = |V₁| * k₁`. -/
theorem IsInClassOmega.gram_mul_proj_identities {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂) :
    (Xᵀ * X) * proj12 V₁ V₂ = 0 ∧
      (Xᵀ * X) * proj21 V₁ V₂ = 0 ∧
      (Xᵀ * X) * proj22 V₁ V₂ = ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) • proj22 V₁ V₂ := by
  have h12 : (Xᵀ * X) * proj12 V₁ V₂ = 0 := by
    ext p q
    have hcol : (proj12 V₁ V₂ *ᵥ (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ)) =
        vecKronecker (centeringProj V₁ *ᵥ (Pi.single q.1 (1 : ℝ) : V₁ → ℝ))
          ((Fintype.card V₂ : ℝ)⁻¹ • allOnesVec V₂) := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, proj12_apply,
        averagingProj_apply, vecKronecker_apply, Pi.smul_apply, smul_eq_mul, allOnesVec_apply,
        mul_one]
      have hinner : ∀ x : V₁, ∑ y : V₂, centeringProj V₁ i x * (Fintype.card V₂ : ℝ)⁻¹ *
            (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ) (x, y) =
          if x = q.1 then centeringProj V₁ i q.1 * (Fintype.card V₂ : ℝ)⁻¹ else 0 := fun x ↦ by
        split_ifs with hx
        · subst hx
          rw [Finset.sum_eq_single q.2 (fun y _ hy ↦ by simp [Prod.ext_iff, hy])
            (fun hq ↦ False.elim (hq (Finset.mem_univ q.2)))]
          simp
        · exact Finset.sum_eq_zero fun y _ ↦ by simp [Prod.ext_iff, hx]
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_eq_single q.1 (fun x _ hx ↦ by simp [hx])
        (fun hq ↦ False.elim (hq (Finset.mem_univ q.1)))]
      simp
    have hm : (Xᵀ * X) *ᵥ (proj12 V₁ V₂ *ᵥ (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ)) = 0 := by
      rw [hcol, vecKronecker_smul_right, Matrix.mulVec_smul,
        (h.gram_mulVec_kronecker_allOnes_right (isZeroSumVec_centeringProj_mulVec _)).2,
        smul_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hm
    exact (congr_fun hm p).trans rfl
  have h21 : (Xᵀ * X) * proj21 V₁ V₂ = 0 := by
    ext p q
    have hcol : (proj21 V₁ V₂ *ᵥ (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ)) =
        vecKronecker ((Fintype.card V₁ : ℝ)⁻¹ • allOnesVec V₁)
          (centeringProj V₂ *ᵥ (Pi.single q.2 (1 : ℝ) : V₂ → ℝ)) := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, proj21_apply,
        averagingProj_apply, vecKronecker_apply, Pi.smul_apply, smul_eq_mul, allOnesVec_apply,
        mul_one]
      have hinner : ∀ x : V₁, ∑ y : V₂, (Fintype.card V₁ : ℝ)⁻¹ * centeringProj V₂ j y *
            (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ) (x, y) =
          if x = q.1 then (Fintype.card V₁ : ℝ)⁻¹ * centeringProj V₂ j q.2 else 0 := fun x ↦ by
        split_ifs with hx
        · subst hx
          rw [Finset.sum_eq_single q.2 (fun y _ hy ↦ by simp [Prod.ext_iff, hy])
            (fun hq ↦ False.elim (hq (Finset.mem_univ q.2)))]
          simp
        · exact Finset.sum_eq_zero fun y _ ↦ by simp [Prod.ext_iff, hx]
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_eq_single q.2 (fun y _ hy ↦ by simp [hy])
        (fun hq ↦ False.elim (hq (Finset.mem_univ q.2)))]
      simp
    have hm : (Xᵀ * X) *ᵥ (proj21 V₁ V₂ *ᵥ (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ)) = 0 := by
      rw [hcol, vecKronecker_smul_left, Matrix.mulVec_smul,
        (h.gram_mulVec_kronecker_allOnes_left (isZeroSumVec_centeringProj_mulVec _)).2,
        smul_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hm
    exact (congr_fun hm p).trans rfl
  have h22 : (Xᵀ * X) * proj22 V₁ V₂ =
      ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) • proj22 V₁ V₂ := by
    ext p q
    have hcol : (proj22 V₁ V₂ *ᵥ (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ)) =
        ((Fintype.card V₁ : ℝ)⁻¹ * (Fintype.card V₂ : ℝ)⁻¹) • allOnesVec (V₁ × V₂) := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, proj22_apply, averagingProj_apply,
        Pi.smul_apply, smul_eq_mul, allOnesVec_apply, mul_one]
      rw [Finset.sum_eq_single q (fun r _ hr ↦ by simp [hr])
        (fun hq ↦ False.elim (hq (Finset.mem_univ q)))]
      simp
    have hm := congr_fun (by
      rw [hcol, Matrix.mulVec_smul, h.gram_mulVec_allOnesVec.2, smul_comm] :
      (Xᵀ * X) *ᵥ (proj22 V₁ V₂ *ᵥ (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ)) =
        ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) •
          (proj22 V₁ V₂ *ᵥ (Pi.single q (1 : ℝ) : V₁ × V₂ → ℝ))) p
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hm
  exact ⟨h12, h21, h22⟩

/-- Every matrix in `IsInClassOmega X mu k₁ k₂` leaves `interactionSubspace V₁ V₂` invariant, and
decomposes cleanly as $X^T X = (X^T X) (A_1 \otimes B_1) + \mu k (A_2 \otimes B_2)$. -/
theorem IsInClassOmega.gram_invariant_and_eq_add_proj22 {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ} (h : IsInClassOmega X mu k₁ k₂) :
    (∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) ∧
      Xᵀ * X = (Xᵀ * X) * proj11 V₁ V₂ +
        ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) • proj22 V₁ V₂ := by
  obtain ⟨h12, h21, h22⟩ := h.gram_mul_proj_identities
  have hdecomp : Xᵀ * X = (Xᵀ * X) * proj11 V₁ V₂ +
      ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) • proj22 V₁ V₂ := by
    calc Xᵀ * X = (Xᵀ * X) * 1 := (mul_one _).symm
      _ = (Xᵀ * X) * (proj11 V₁ V₂ + proj12 V₁ V₂ + proj21 V₁ V₂ + proj22 V₁ V₂) := by
          rw [sum_kronecker_projs_eq_one]
      _ = (Xᵀ * X) * proj11 V₁ V₂ + (Xᵀ * X) * proj12 V₁ V₂ + (Xᵀ * X) * proj21 V₁ V₂ +
            (Xᵀ * X) * proj22 V₁ V₂ := by simp only [mul_add]
      _ = (Xᵀ * X) * proj11 V₁ V₂ +
            ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) • proj22 V₁ V₂ := by
          rw [h12, h21, h22, add_zero, add_zero]
  have hcomm : proj11 V₁ V₂ * (Xᵀ * X) = (Xᵀ * X) * proj11 V₁ V₂ := by
    have htr12 : proj12 V₁ V₂ * (Xᵀ * X) = 0 := by
      have ht := congrArg Matrix.transpose h12
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        transpose_proj12, Matrix.transpose_zero] at ht
      exact ht
    have htr21 : proj21 V₁ V₂ * (Xᵀ * X) = 0 := by
      have ht := congrArg Matrix.transpose h21
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        transpose_proj21, Matrix.transpose_zero] at ht
      exact ht
    have hcomm22 : proj22 V₁ V₂ * (Xᵀ * X) = (Xᵀ * X) * proj22 V₁ V₂ := by
      have ht := congrArg Matrix.transpose h22
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        transpose_proj22, Matrix.transpose_smul, transpose_proj22, ← h22] at ht
      exact ht
    have hprod22 : (Xᵀ * X) * proj22 V₁ V₂ =
        ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) • proj22 V₁ V₂ := h22
    calc proj11 V₁ V₂ * (Xᵀ * X)
        = (proj11 V₁ V₂ + proj12 V₁ V₂ + proj21 V₁ V₂ + proj22 V₁ V₂) * (Xᵀ * X) -
            proj22 V₁ V₂ * (Xᵀ * X) := by
          simp only [add_mul, htr12, htr21, add_zero, add_sub_cancel_right]
      _ = (Xᵀ * X) - (Xᵀ * X) * proj22 V₁ V₂ := by
          rw [sum_kronecker_projs_eq_one, one_mul, hcomm22]
      _ = (Xᵀ * X) * proj11 V₁ V₂ := by
          rw [hprod22]
          nth_rw 1 [hdecomp]
          exact add_sub_cancel_right _ _
  refine ⟨fun τ hτ ↦ ?_, hdecomp⟩
  have hτ_eq : proj11 V₁ V₂ *ᵥ τ = τ := proj11_mulVec_eq_self_iff.mpr hτ
  have hmul_eq : proj11 V₁ V₂ *ᵥ ((Xᵀ * X) *ᵥ τ) = (Xᵀ * X) *ᵥ τ := by
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hτ_eq]
  rw [← hmul_eq]
  exact isInteractionEffectVec_proj11_mulVec ((Xᵀ * X) *ᵥ τ)

end SemiRegularAndClassOmega

/-! ### 3. Trace Identity, Cauchy--Schwarz / Harmonic-Mean Bound, Lemma 3.7, and Theorem 3.8 -/

section Lemma37AndTheorem38

private lemma sq_card_le_sum_mul_sum_inv {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 < f i) :
    (m : ℝ) ^ 2 ≤ (∑ i : Fin m, f i) * (∑ i : Fin m, (f i)⁻¹) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i ↦ Real.sqrt (f i)) (fun i ↦ (Real.sqrt (f i))⁻¹)
  have h1 : ∀ i : Fin m, Real.sqrt (f i) * (Real.sqrt (f i))⁻¹ = 1 := fun i ↦
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hf i))
  have h2 : ∀ i : Fin m, Real.sqrt (f i) ^ 2 = f i := fun i ↦
    Real.sq_sqrt (le_of_lt (hf i))
  have h3 : ∀ i : Fin m, ((Real.sqrt (f i))⁻¹) ^ 2 = (f i)⁻¹ := fun i ↦ by
    rw [inv_pow, Real.sq_sqrt (le_of_lt (hf i))]
  simpa [h1, h2, h3] using hcs

private lemma sum_inv_eq_of_const {m : ℕ} {f : Fin m → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hconst : ∀ i, f i = c) :
    ∑ i : Fin m, (f i)⁻¹ = (m : ℝ) ^ 2 / (∑ i : Fin m, f i) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp [hconst]
    field_simp [hm', hc]

private lemma sum_interactionEigenvalues_eq_trace {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) :
    ∑ m : Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1)),
        interactionEigenvalues X hinv m =
      Matrix.trace ((Xᵀ * X) * proj11 V₁ V₂) := by
  let E := EuclideanSpace ℝ (V₁ × V₂)
  let U := interactionEuclidSub (V₁ := V₁) (V₂ := V₂)
  have hsym := isSymmetric_gramRestrictedOp X hinv
  let b := hsym.eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂)
  have hinner_m : ∀ m,
      @inner ℝ E _ ((b m : E)) (Matrix.toEuclideanLin ((Xᵀ * X) * proj11 V₁ V₂) (b m : E)) =
        interactionEigenvalues X hinv m := fun m ↦ by
    have hP : proj11 V₁ V₂ *ᵥ (b m : E).ofLp = (b m : E).ofLp :=
      proj11_mulVec_eq_self_iff.mpr (b m).2
    have hev : (Xᵀ * X) *ᵥ (b m : E).ofLp =
        interactionEigenvalues X hinv m • (b m : E).ofLp := by
      have h0 := hsym.apply_eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂) m
      ext p
      have hp := congr_arg (fun z : U ↦ (z : E).ofLp p) h0
      have hL : ((gramRestrictedOp X hinv (b m) : E).ofLp) p =
          ((Xᵀ * X) *ᵥ (b m : E).ofLp) p :=
        congr_fun (gramRestrictedOp_apply X hinv (b m)) p
      rw [← hL]
      exact hp
    have hnorm1 : (b m : E).ofLp ⬝ᵥ (b m : E).ofLp = 1 := by
      rw [← innerProduct_euclidean_eq_dotProduct]
      change @inner ℝ U _ (b m) (b m) = 1
      have h1 : ‖b m‖ = 1 := b.orthonormal.1 m
      have hsq : @inner ℝ U _ (b m) (b m) = ‖b m‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      rw [hsq, h1, one_pow]
    rw [innerProduct_euclidean_eq_dotProduct, toEuclideanLin_apply', ← Matrix.mulVec_mulVec, hP,
      hev, dotProduct_smul, hnorm1, smul_eq_mul, mul_one]
  let f : E →ₗ[ℝ] E := Matrix.toEuclideanLin ((Xᵀ * X) * proj11 V₁ V₂)
  let bOrth := stdOrthonormalBasis ℝ Uᗮ
  have hb_orth : ∀ i, @inner ℝ E _ (bOrth i : E) (f (bOrth i : E)) = 0 := fun i ↦ by
    have hP : proj11 V₁ V₂ *ᵥ (bOrth i : E).ofLp = 0 := by
      ext q
      have hq : WithLp.toLp 2 (proj11 V₁ V₂ *ᵥ Pi.single q 1) ∈ U :=
        isInteractionEffectVec_proj11_mulVec _
      have horth := (Submodule.mem_orthogonal U (bOrth i : E)).mp (bOrth i).2 _ hq
      rw [innerProduct_euclidean_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_comm,
        dotProduct_symm_mulVec' (transpose_proj11 V₁ V₂), dotProduct_single, mul_one] at horth
      exact horth
    rw [innerProduct_euclidean_eq_dotProduct, toEuclideanLin_apply', ← Matrix.mulVec_mulVec, hP,
      Matrix.mulVec_zero, dotProduct_zero]
  have hsum_onb : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (B : OrthonormalBasis κ ℝ E),
      ∑ k : κ, @inner ℝ E _ (B k) (f (B k)) = Matrix.trace ((Xᵀ * X) * proj11 V₁ V₂) := by
    intro κ _ _ B
    have hmat : ∀ k, @inner ℝ E _ (B k) (f (B k)) =
        (f.toMatrix B.toBasis B.toBasis) k k := fun k ↦ by
      rw [LinearMap.toMatrix_apply, B.coe_toBasis, B.coe_toBasis_repr_apply, B.repr_apply_apply]
    simp_rw [hmat]
    have htr : Matrix.trace (f.toMatrix B.toBasis B.toBasis) = LinearMap.trace ℝ E f :=
      (LinearMap.trace_eq_matrix_trace ℝ B.toBasis f).symm
    have htrE : LinearMap.trace ℝ E f = Matrix.trace ((Xᵀ * X) * proj11 V₁ V₂) := by
      let B0 := (EuclideanSpace.basisFun (V₁ × V₂) ℝ).toBasis
      rw [LinearMap.trace_eq_matrix_trace ℝ B0]
      congr 1; ext p q
      rw [LinearMap.toMatrix_apply]
      change ((EuclideanSpace.basisFun (V₁ × V₂) ℝ).repr
        (Matrix.toEuclideanLin (Xᵀ * X * proj11 V₁ V₂)
          (EuclideanSpace.basisFun (V₁ × V₂) ℝ q))) p = (Xᵀ * X * proj11 V₁ V₂) p q
      rw [EuclideanSpace.basisFun_repr, toEuclideanLin_apply', EuclideanSpace.basisFun_apply]
      simp [Matrix.mulVec, dotProduct]
    exact htr.trans htrE
  let bSum : OrthonormalBasis
      (Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1)) ⊕ Fin (Module.finrank ℝ Uᗮ)) ℝ E := by
    have horth_fam : Orthonormal ℝ (Sum.elim (fun m ↦ (b m : E)) (fun i ↦ (bOrth i : E))) := by
      rw [orthonormal_iff_ite]
      rintro (m₁ | i₁) (m₂ | i₂)
      · change @inner ℝ U _ (b m₁) (b m₂) = _
        split_ifs with h12
        · cases h12
          have h1 : ‖b m₁‖ = 1 := b.orthonormal.1 m₁
          have hsq : @inner ℝ U _ (b m₁) (b m₁) = ‖b m₁‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
          rw [hsq, h1, one_pow]
        · exact b.orthonormal.2 fun hc ↦ h12 (congrArg Sum.inl hc)
      · have h0 := (Submodule.mem_orthogonal U (bOrth i₂ : E)).mp (bOrth i₂).2 (b m₁ : E) (b m₁).2
        change @inner ℝ E _ (b m₁ : E) (bOrth i₂ : E) = if Sum.inl m₁ = Sum.inr i₂ then 1 else 0
        simp only [reduceCtorEq, ite_false]
        exact h0
      · have h0 := (Submodule.mem_orthogonal U (bOrth i₁ : E)).mp (bOrth i₁).2 (b m₂ : E) (b m₂).2
        change @inner ℝ E _ (bOrth i₁ : E) (b m₂ : E) = if Sum.inr i₁ = Sum.inl m₂ then 1 else 0
        simp only [reduceCtorEq, ite_false]
        exact inner_eq_zero_symm.mp h0
      · change @inner ℝ (↥Uᗮ) _ (bOrth i₁) (bOrth i₂) = _
        split_ifs with h12
        · cases h12
          have h1 : ‖bOrth i₁‖ = 1 := bOrth.orthonormal.1 i₁
          have hsq : @inner ℝ (↥Uᗮ) _ (bOrth i₁) (bOrth i₁) = ‖bOrth i₁‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq]
          rw [hsq, h1, one_pow]
        · exact bOrth.orthonormal.2 fun hc ↦ h12 (congrArg Sum.inr hc)
    refine OrthonormalBasis.mk horth_fam ?_
    rw [top_le_iff, eq_top_iff]
    intro x _
    have hxU : (U.orthogonalProjectionOnto x : E) ∈ Submodule.span ℝ (Set.range (Sum.elim
        (fun m ↦ (b m : E)) (fun i ↦ (bOrth i : E)))) := by
      have hr : (U.orthogonalProjectionOnto x) =
          ∑ m, (b.repr (U.orthogonalProjectionOnto x)).ofLp m • b m := by
        simpa [OrthonormalBasis.repr_apply_apply] using
          (b.sum_repr' (U.orthogonalProjectionOnto x)).symm
      rw [hr, Submodule.coe_sum]
      exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (Sum.inl m)))
    have hxO : (Uᗮ.orthogonalProjectionOnto x : E) ∈ Submodule.span ℝ (Set.range (Sum.elim
        (fun m ↦ (b m : E)) (fun i ↦ (bOrth i : E)))) := by
      have hr : (Uᗮ.orthogonalProjectionOnto x) =
          ∑ i, (bOrth.repr (Uᗮ.orthogonalProjectionOnto x)).ofLp i • bOrth i := by
        simpa [OrthonormalBasis.repr_apply_apply] using
          (bOrth.sum_repr' (Uᗮ.orthogonalProjectionOnto x)).symm
      rw [hr, Submodule.coe_sum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (Sum.inr i)))
    have hsplit : x = (U.orthogonalProjectionOnto x : E) + (Uᗮ.orthogonalProjectionOnto x : E) :=
      (U.starProjection_add_starProjection_orthogonal x).symm
    rw [hsplit]
    exact Submodule.add_mem _ hxU hxO
  have htr_bSum := hsum_onb bSum
  rw [Fintype.sum_sum_type] at htr_bSum
  have hzero_right : ∑ i : Fin (Module.finrank ℝ Uᗮ),
      @inner ℝ E _ (bSum (Sum.inr i)) (f (bSum (Sum.inr i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : bSum (Sum.inr i) = (bOrth i : E) := by simp [bSum]
    rw [h1]
    exact hb_orth i
  have hleft : ∑ m : Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1)),
      @inner ℝ E _ (bSum (Sum.inl m)) (f (bSum (Sum.inl m))) =
      ∑ m, interactionEigenvalues X hinv m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : bSum (Sum.inl m) = (b m : E) := by simp [bSum]
    rw [h1]
    exact hinner_m m
  rw [hleft, hzero_right, add_zero] at htr_bSum
  exact htr_bSum

/-- Positivity and trace identity for the interaction eigenvalues of any matrix in class
$\Omega$: all $(|V_1| - 1)(|V_2| - 1)$ eigenvalues $\alpha_m$ on the interaction subspace are
strictly positive and satisfy $\sum_m \alpha_m = \mu (|V_1||V_2| - |V_1| k_1)$. -/
theorem IsInClassOmega.interactionEigenvalues_pos_and_sum_eq {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    [Nonempty V₁] [Nonempty V₂] {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ}
    (h : IsInClassOmega X mu k₁ k₂) :
    ∃ hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂,
      (∀ m, 0 < interactionEigenvalues X hinv m) ∧
        ∑ m : Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1)),
          interactionEigenvalues X hinv m =
            (mu : ℝ) * ((Fintype.card V₁ : ℝ) * Fintype.card V₂ - Fintype.card V₁ * k₁) := by
  obtain ⟨hinv, hdecomp⟩ := h.gram_invariant_and_eq_add_proj22
  refine ⟨hinv, ?_, ?_⟩
  · intro m
    have hnn := interactionEigenvalues_nonneg X hinv m
    have hsym := isSymmetric_gramRestrictedOp X hinv
    let u := hsym.eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂) m
    have hu_mem : (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp ∈ interactionSubspace V₁ V₂ := u.2
    have hu_ne : (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp ≠ 0 := by
      have hne0 : (u : EuclideanSpace ℝ (V₁ × V₂)) ≠ 0 := by
        simpa using
          (hsym.eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂)).toBasis.ne_zero m
      exact fun h0 ↦ hne0 (PiLp.ext fun p ↦ congr_fun h0 p)
    have hTu : (Xᵀ * X) *ᵥ (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp =
        interactionEigenvalues X hinv m • (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp := by
      have hev := hsym.apply_eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂) m
      ext p
      have hp := congr_arg
        (fun z : interactionEuclidSub (V₁ := V₁) (V₂ := V₂) ↦
          (z : EuclideanSpace ℝ (V₁ × V₂)).ofLp p) hev
      have hL : ((gramRestrictedOp X hinv u : EuclideanSpace ℝ (V₁ × V₂)).ofLp) p =
          ((Xᵀ * X) *ᵥ (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp) p :=
        congr_fun (gramRestrictedOp_apply X hinv u) p
      rw [← hL]
      exact hp
    have hne : interactionEigenvalues X hinv m ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hTu
      have hXu : X *ᵥ (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp = 0 :=
        mulVec_eq_zero_of_gram_mulVec_eq_zero' X hTu
      have hest : ∀ c ∈ interactionSubspace V₁ V₂, IsEstimable X c :=
        ((forall_interactionSubspace_isEstimable_iff X).1.mpr
          ((forall_interactionSubspace_isEstimable_iff X).2.mpr h.2.2.2))
      obtain ⟨a, ha⟩ := hest (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp hu_mem
      have hdot : (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp ⬝ᵥ
          (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp = 0 := by
        calc (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp ⬝ᵥ (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp
            = (Xᵀ *ᵥ a) ⬝ᵥ (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp := by rw [ha]
          _ = a ⬝ᵥ (X *ᵥ (u : EuclideanSpace ℝ (V₁ × V₂)).ofLp) :=
              dotProduct_transpose_mulVec' X a _
          _ = 0 := by rw [hXu, dotProduct_zero]
      exact hu_ne (dotProduct_self_eq_zero_iff'.mp hdot)
    exact lt_of_le_of_ne hnn hne.symm
  · have htr_sum := sum_interactionEigenvalues_eq_trace X hinv
    have htr_total : Matrix.trace (Xᵀ * X) =
        Matrix.trace ((Xᵀ * X) * proj11 V₁ V₂) +
          ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) := by
      conv_lhs => rw [hdecomp]
      rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_proj22, mul_one]
    have htr_X := h.trace_gram
    rw [htr_sum]
    linarith [show ((mu * (Fintype.card V₁ * k₁) : ℕ) : ℝ) =
      (mu : ℝ) * (Fintype.card V₁ * k₁) by push_cast; ring,
      show (mu : ℝ) * ((Fintype.card V₁ : ℝ) * Fintype.card V₂ - Fintype.card V₁ * k₁) =
        (mu : ℝ) * Fintype.card V₁ * Fintype.card V₂ - (mu : ℝ) * (Fintype.card V₁ * k₁) by ring]

/-- Explicit rank-one spectral expansion of $X^T X$ and its Moore--Penrose inverse
$(X^T X)^-$ over an orthonormal eigenbasis of `interactionSubspace` for any matrix `X` in class
$\Omega$. -/
theorem IsInClassOmega.gram_and_infoPseudoinverse_eigenbasis_expansion {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    [Nonempty V₁] [Nonempty V₂] {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ}
    (h : IsInClassOmega X mu k₁ k₂)
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂) :
    let E := EuclideanSpace ℝ (V₁ × V₂)
    let b := (isSymmetric_gramRestrictedOp X hinv).eigenvectorBasis
      (finrank_interactionEuclidSub V₁ V₂)
    let k : ℕ := Fintype.card V₁ * k₁
    (Xᵀ * X = (∑ m, interactionEigenvalues X hinv m •
        Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp) +
      ((mu * k : ℕ) : ℝ) • proj22 V₁ V₂) ∧
    (0 < (mu * k : ℕ) →
      infoPseudoinverse X = (∑ m, (interactionEigenvalues X hinv m)⁻¹ •
          Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp) +
        (((mu * k : ℕ) : ℝ))⁻¹ • proj22 V₁ V₂) := by
  intro E b k
  have hsym := isSymmetric_gramRestrictedOp X hinv
  have hpos_all := h.interactionEigenvalues_pos_and_sum_eq
  have hpos_eig : ∀ m, 0 < interactionEigenvalues X hinv m := fun m ↦ by
    convert hpos_all.2.1 m
  have hb_orth : ∀ m n, (b m : E).ofLp ⬝ᵥ (b n : E).ofLp = if m = n then 1 else 0 := fun m n ↦ by
    rw [← innerProduct_euclidean_eq_dotProduct]
    change @inner ℝ (interactionEuclidSub (V₁ := V₁) (V₂ := V₂)) _ (b m) (b n) =
      if m = n then 1 else 0
    split_ifs with hmn
    · subst hmn
      have h1 : ‖b m‖ = 1 := b.orthonormal.1 m
      have hsq : @inner ℝ (interactionEuclidSub (V₁ := V₁) (V₂ := V₂)) _ (b m) (b m) =
          ‖b m‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      rw [hsq, h1, one_pow]
    · exact b.orthonormal.2 hmn
  have hvec_mul : ∀ u v w z : V₁ × V₂ → ℝ,
      Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
    intro u v w z; ext p q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hvec_proj22 : ∀ m, Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp * proj22 V₁ V₂ = 0 := by
    intro m; ext p q
    have hp : (proj22 V₁ V₂ *ᵥ (b m : E).ofLp) = 0 := by
      have hP11 : proj11 V₁ V₂ *ᵥ (b m : E).ofLp = (b m : E).ofLp :=
        proj11_mulVec_eq_self_iff.mpr (b m).2
      rw [← hP11, Matrix.mulVec_mulVec, proj22_mul_proj11, Matrix.zero_mulVec]
    have hpt : (b m : E).ofLp ⬝ᵥ (fun r ↦ proj22 V₁ V₂ r q) = 0 := by
      have hq := congr_fun hp q
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hq
      have hsym22 : ∀ r : V₁ × V₂, proj22 V₁ V₂ r q = proj22 V₁ V₂ q r := fun r ↦ by
        have ht : (proj22 V₁ V₂)ᵀ r q = proj22 V₁ V₂ r q := by rw [transpose_proj22]
        rw [← ht]; rfl
      have hdot : ∑ r : V₁ × V₂, (b m : E).ofLp r * proj22 V₁ V₂ r q =
          ∑ r : V₁ × V₂, proj22 V₁ V₂ q r * (b m : E).ofLp r :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hsym22 r, mul_comm]
      rw [dotProduct, hdot]
      exact hq
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hpt' : ∑ r : V₁ × V₂, (b m : E).ofLp p * (b m : E).ofLp r * proj22 V₁ V₂ r q =
        (b m : E).ofLp p * ((b m : E).ofLp ⬝ᵥ fun r ↦ proj22 V₁ V₂ r q) := by
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    rw [hpt', hpt, mul_zero]
  have hproj22_vec : ∀ m, proj22 V₁ V₂ * Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp = 0 := by
    intro m
    have ht := congrArg Matrix.transpose (hvec_proj22 m)
    rw [Matrix.transpose_mul, transpose_proj22, Matrix.transpose_vecMulVec,
      Matrix.transpose_zero] at ht
    exact ht
  have hG_b : ∀ m, (Xᵀ * X) *ᵥ (b m : E).ofLp =
      interactionEigenvalues X hinv m • (b m : E).ofLp := fun m ↦ by
    have hev := hsym.apply_eigenvectorBasis (finrank_interactionEuclidSub V₁ V₂) m
    ext p
    have hp := congr_arg
      (fun z : interactionEuclidSub (V₁ := V₁) (V₂ := V₂) ↦ (z : E).ofLp p) hev
    have hL : ((gramRestrictedOp X hinv (b m) : E).ofLp) p =
        ((Xᵀ * X) *ᵥ (b m : E).ofLp) p :=
      congr_fun (gramRestrictedOp_apply X hinv (b m)) p
    rw [← hL]
    exact hp
  have hsum_proj11 : ∑ m, Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp = proj11 V₁ V₂ := by
    let Psum : Matrix (V₁ × V₂) (V₁ × V₂) ℝ :=
      ∑ m, Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp
    have hmul_b : ∀ m, Psum *ᵥ (b m : E).ofLp = (b m : E).ofLp := fun m ↦ by
      simp only [Psum, Matrix.sum_mulVec]
      have hterm : ∀ n, Matrix.vecMulVec (b n : E).ofLp (b n : E).ofLp *ᵥ (b m : E).ofLp =
          if n = m then (b n : E).ofLp else 0 := fun n ↦ by
        ext p
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        have hdot : (b n : E).ofLp ⬝ᵥ (b m : E).ofLp = if n = m then 1 else 0 := hb_orth n m
        have hfact : ∑ x : V₁ × V₂, (b n : E).ofLp p * (b n : E).ofLp x * (b m : E).ofLp x =
            (b n : E).ofLp p * ((b n : E).ofLp ⬝ᵥ (b m : E).ofLp) := by
          simp only [dotProduct, Finset.mul_sum, mul_assoc]
        rw [hfact, hdot]
        split_ifs <;> simp
      simp_rw [hterm]; simp
    have hmul_U : ∀ x : interactionEuclidSub (V₁ := V₁) (V₂ := V₂),
        Psum *ᵥ (x : E).ofLp = (x : E).ofLp := fun x ↦ by
      have hx : x = ∑ m, (b.repr x).ofLp m • b m := by
        simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr' x).symm
      conv_lhs => rw [hx]
      rw [Submodule.coe_sum, WithLp.ofLp_sum, Matrix.mulVec_sum]
      have hterm : ∀ m, Psum *ᵥ
          (((b.repr x).ofLp m • b m : interactionEuclidSub (V₁ := V₁) (V₂ := V₂)) : E).ofLp =
          ((b.repr x).ofLp m • (b m : E)).ofLp := fun m ↦ by
        change Psum *ᵥ ((b.repr x).ofLp m • (b m : E)).ofLp = _
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hmul_b m]
      simp_rw [hterm, ← WithLp.ofLp_sum]
      congr 1
      have hval := congrArg Subtype.val hx
      rw [Submodule.coe_sum] at hval
      exact hval.symm
    have hmul_orth : ∀ v : E, v ∈ (interactionEuclidSub (V₁ := V₁) (V₂ := V₂))ᗮ →
        Psum *ᵥ v.ofLp = 0 := fun v hv ↦ by
      simp only [Psum, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      ext p
      have horth := (Submodule.mem_orthogonal _ v).mp hv (b m) (b m).2
      rw [innerProduct_euclidean_eq_dotProduct] at horth
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
      have hfact : ∑ x : V₁ × V₂, (b m : E).ofLp p * (b m : E).ofLp x * v.ofLp x =
          (b m : E).ofLp p * ((b m : E).ofLp ⬝ᵥ v.ofLp) := by
        simp only [dotProduct, Finset.mul_sum, mul_assoc]
      rw [hfact, horth, mul_zero]
    ext p q
    have hcol_q : proj11 V₁ V₂ *ᵥ Pi.single q 1 = Psum *ᵥ Pi.single q 1 := by
      have hdecomp_q : (WithLp.toLp 2 (Pi.single q 1) : E) =
          (WithLp.toLp 2 (proj11 V₁ V₂ *ᵥ Pi.single q 1) : E) +
            (WithLp.toLp 2 (Pi.single q 1 - proj11 V₁ V₂ *ᵥ Pi.single q 1) : E) := by
        apply PiLp.ext; intro r; rw [WithLp.ofLp_add]; simp [Pi.single_apply]
      let uq : interactionEuclidSub (V₁ := V₁) (V₂ := V₂) :=
        ⟨WithLp.toLp 2 (proj11 V₁ V₂ *ᵥ Pi.single q 1), isInteractionEffectVec_proj11_mulVec _⟩
      have hvq : (WithLp.toLp 2 (Pi.single q 1 - proj11 V₁ V₂ *ᵥ Pi.single q 1) : E) ∈
          (interactionEuclidSub (V₁ := V₁) (V₂ := V₂))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [innerProduct_euclidean_eq_dotProduct]
        have hPw : proj11 V₁ V₂ *ᵥ w.ofLp = w.ofLp := proj11_mulVec_eq_self_iff.mpr hw
        have hd : (w : E).ofLp ⬝ᵥ (proj11 V₁ V₂ *ᵥ Pi.single q 1) =
            (w : E).ofLp ⬝ᵥ Pi.single q 1 := by
          rw [dotProduct_symm_mulVec' (transpose_proj11 V₁ V₂), hPw]
        rw [WithLp.ofLp_toLp, dotProduct_sub, hd, sub_self]
      have hact := congr_arg (fun v : E ↦ Psum *ᵥ v.ofLp) hdecomp_q
      rw [WithLp.ofLp_toLp, WithLp.ofLp_add, Matrix.mulVec_add, hmul_U uq, hmul_orth _ hvq,
        add_zero] at hact
      exact hact.symm
    have hres := (congr_fun hcol_q p).symm
    change (Psum *ᵥ Pi.single q 1) p = (proj11 V₁ V₂ *ᵥ Pi.single q 1) p at hres
    rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hres
  have hG_exp : Xᵀ * X = (∑ m, interactionEigenvalues X hinv m •
      Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp) +
        ((mu * k : ℕ) : ℝ) • proj22 V₁ V₂ := by
    have hdecomp := (h.gram_invariant_and_eq_add_proj22).2
    have hGP11 : (Xᵀ * X) * proj11 V₁ V₂ = ∑ m, interactionEigenvalues X hinv m •
        Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp := by
      rw [← hsum_proj11, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ext p q
      have hrow := hG_b m
      have hleft : ((Xᵀ * X) * Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp) p q =
          ((Xᵀ * X) *ᵥ (b m : E).ofLp) p * (b m : E).ofLp q := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
          Finset.sum_mul, mul_assoc]
      rw [hleft, hrow]
      simp [Matrix.vecMulVec_apply, mul_assoc]
    rw [hdecomp, hGP11]
  refine ⟨hG_exp, fun hmk ↦ ?_⟩
  set N := (∑ m, (interactionEigenvalues X hinv m)⁻¹ •
      Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp) +
    (((mu * k : ℕ) : ℝ))⁻¹ • proj22 V₁ V₂
  have hmk_ne : ((mu * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmk.ne'
  have hGN : (Xᵀ * X) * N = proj11 V₁ V₂ + proj22 V₁ V₂ := by
    rw [hG_exp]
    simp only [N, add_mul, mul_add, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hvec_proj22, hproj22_vec, smul_zero, Finset.sum_const_zero,
      add_zero, zero_add, proj22_mul_self]
    rw [mul_comm (((mu * k : ℕ) : ℝ))⁻¹, mul_inv_cancel₀ hmk_ne, one_smul]
    congr 1
    rw [← hsum_proj11]
    have hdiag : ∀ m n, (interactionEigenvalues X hinv n)⁻¹ •
        (interactionEigenvalues X hinv m •
          (Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp *
            Matrix.vecMulVec (b n : E).ofLp (b n : E).ofLp)) =
        if m = n then Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp else 0 := fun m n ↦ by
      rw [smul_smul, hvec_mul, hb_orth m n, smul_smul]
      split_ifs with hmn
      · subst hmn
        rw [mul_one, inv_mul_cancel₀ (hpos_eig m).ne', one_smul]
      · simp
    have hsum_inner : ∀ n, ∑ m, (interactionEigenvalues X hinv n)⁻¹ •
        (interactionEigenvalues X hinv m •
          (Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp *
            Matrix.vecMulVec (b n : E).ofLp (b n : E).ofLp)) =
        Matrix.vecMulVec (b n : E).ofLp (b n : E).ofLp := fun n ↦ by
      rw [Finset.sum_congr rfl fun m _ ↦ hdiag m n]
      simp
    have hpull : ∀ n, (interactionEigenvalues X hinv n)⁻¹ •
        ∑ m, interactionEigenvalues X hinv m •
          (Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp *
            Matrix.vecMulVec (b n : E).ofLp (b n : E).ofLp) =
        ∑ m, (interactionEigenvalues X hinv n)⁻¹ •
          (interactionEigenvalues X hinv m •
            (Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp *
              Matrix.vecMulVec (b n : E).ofLp (b n : E).ofLp)) := fun n ↦
      Finset.smul_sum
    simp_rw [hpull, hsum_inner]
  have hNG : N * (Xᵀ * X) = proj11 V₁ V₂ + proj22 V₁ V₂ := by
    have ht := congrArg Matrix.transpose hGN
    have hsymG : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hsymN : Nᵀ = N := by
      simp [N, Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_smul,
        Matrix.transpose_vecMulVec, transpose_proj22]
    rw [Matrix.transpose_mul, hsymN, hsymG, Matrix.transpose_add, transpose_proj11,
      transpose_proj22] at ht
    exact ht
  have hmp : StarRing.IsMoorePenroseInverse (Xᵀ * X) N := by
    rw [StarRing.isMoorePenroseInverse_iff]
    have hP12_mul : (proj11 V₁ V₂ + proj22 V₁ V₂) * (Xᵀ * X) = Xᵀ * X := by
      rw [hG_exp, add_mul, mul_add, mul_add, Matrix.mul_sum, Matrix.mul_sum,
        Matrix.mul_smul, Matrix.mul_smul, proj22_mul_self]
      have h1 : (∑ x, proj11 V₁ V₂ * (interactionEigenvalues X hinv x •
          Matrix.vecMulVec (b x : E).ofLp (b x : E).ofLp)) =
          ∑ x, interactionEigenvalues X hinv x • Matrix.vecMulVec (b x : E).ofLp (b x : E).ofLp :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [Matrix.mul_smul, ← hsum_proj11, Finset.sum_mul]
          have ht : ∀ n, Matrix.vecMulVec (b n : E).ofLp (b n : E).ofLp *
              Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp =
              if n = m then Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp else 0 := fun n ↦ by
            rw [hvec_mul, hb_orth n m]
            split_ifs with hnm
            · subst hnm; simp
            · simp
          simp_rw [ht]; simp
      have h2 : proj11 V₁ V₂ * proj22 V₁ V₂ = 0 := proj11_mul_proj22 V₁ V₂
      have h3 : (∑ x, proj22 V₁ V₂ * (interactionEigenvalues X hinv x •
          Matrix.vecMulVec (b x : E).ofLp (b x : E).ofLp)) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [Matrix.mul_smul, hproj22_vec m, smul_zero]
      rw [h1, h2, h3, smul_zero, add_zero, zero_add]
    have hP12_mulN : (proj11 V₁ V₂ + proj22 V₁ V₂) * N = N := by
      rw [add_mul]
      simp only [N, mul_add, Matrix.mul_sum, Matrix.mul_smul, proj22_mul_self, proj11_mul_proj22,
        smul_zero, add_zero]
      have h1 : (∑ x, (interactionEigenvalues X hinv x)⁻¹ •
          (proj11 V₁ V₂ * Matrix.vecMulVec (b x : E).ofLp (b x : E).ofLp)) =
          ∑ x, (interactionEigenvalues X hinv x)⁻¹ •
            Matrix.vecMulVec (b x : E).ofLp (b x : E).ofLp :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [← hsum_proj11, Finset.sum_mul]
          have ht : ∀ n, Matrix.vecMulVec (b n : E).ofLp (b n : E).ofLp *
              Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp =
              if n = m then Matrix.vecMulVec (b m : E).ofLp (b m : E).ofLp else 0 := fun n ↦ by
            rw [hvec_mul, hb_orth n m]
            split_ifs with hnm
            · subst hnm; simp
            · simp
          simp_rw [ht]; simp
      have h2 : (∑ x, (interactionEigenvalues X hinv x)⁻¹ •
          (proj22 V₁ V₂ * Matrix.vecMulVec (b x : E).ofLp (b x : E).ofLp)) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [hproj22_vec m, smul_zero]
      rw [h1, h2, zero_add]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hGN, hP12_mul]
    · rw [hNG, hP12_mulN]
    · rw [hGN]
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    · rw [hNG]
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hmp.eq_moorePenroseInverse.symm

/-- Every `X ∈ IsInClassOmega X mu k₁ k₂` with equal interaction eigenvalues is A-optimum
relative to `IsInClassOmega · mu k₁ k₂`. -/
theorem IsInClassOmega.isAOptimum_of_equal_eigenvalues {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {mu k₁ k₂ : ℕ}
    (hX : IsInClassOmega X mu k₁ k₂)
    (hinvX : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂)
    (heq : ∀ m₁ m₂, interactionEigenvalues X hinvX m₁ = interactionEigenvalues X hinvX m₂) :
    IsAOptimumIn {Y | IsInClassOmega Y mu k₁ k₂} X hinvX := by
  by_cases hV₁ : Nonempty V₁
  · by_cases hV₂ : Nonempty V₂
    · obtain ⟨hinvX', hposX', hsumX'⟩ := hX.interactionEigenvalues_pos_and_sum_eq
      have hposX : ∀ m, 0 < interactionEigenvalues X hinvX m := fun m ↦ by convert hposX' m
      refine ⟨hX, hposX, fun Y hY hinvY _ ↦ ?_⟩
      obtain ⟨hinvY', hposY', hsumY'⟩ := hY.interactionEigenvalues_pos_and_sum_eq
      have hsumX : ∑ m, interactionEigenvalues X hinvX m =
          (mu : ℝ) * ((Fintype.card V₁ : ℝ) * Fintype.card V₂ - Fintype.card V₁ * k₁) := by
        convert hsumX'
      have hsumY : ∑ m, interactionEigenvalues Y hinvY m =
          (mu : ℝ) * ((Fintype.card V₁ : ℝ) * Fintype.card V₂ - Fintype.card V₁ * k₁) := by
        convert hsumY'
      have hposY : ∀ m, 0 < interactionEigenvalues Y hinvY m := fun m ↦ by convert hposY' m
      set M := (Fintype.card V₁ - 1) * (Fintype.card V₂ - 1)
      by_cases hM : M = 0
      · have : IsEmpty (Fin M) := Fin.isEmpty_iff.mpr hM
        simp [aOptCriterion_def]
      · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
        let m₀ : Fin M := ⟨0, hM_pos⟩
        have hconst : ∀ m, interactionEigenvalues X hinvX m = interactionEigenvalues X hinvX m₀ :=
          fun m ↦ heq m m₀
        have hsum_pos : 0 < ∑ m, interactionEigenvalues Y hinvY m :=
          Finset.sum_pos (fun m _ ↦ hposY m) ⟨m₀, Finset.mem_univ m₀⟩
        have hlhs : aOptCriterion X hinvX =
            (M : ℝ) ^ 2 / (∑ m, interactionEigenvalues Y hinvY m) := by
          rw [aOptCriterion_def, sum_inv_eq_of_const (hposX m₀).ne' hconst, hsumX, hsumY]
        have hcs := sq_card_le_sum_mul_sum_inv hposY
        rw [hlhs, aOptCriterion_def]
        exact (div_le_iff₀' hsum_pos).mpr hcs
    · have h0 : Fintype.card V₂ = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV₂)
      have hM : (Fintype.card V₁ - 1) * (Fintype.card V₂ - 1) = 0 := by simp [h0]
      have : IsEmpty (Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1))) :=
        Fin.isEmpty_iff.mpr hM
      exact ⟨hX, fun m ↦ isEmptyElim m, fun _ _ _ _ ↦ by simp [aOptCriterion_def]⟩
  · have h0 : Fintype.card V₁ = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV₁)
    have hM : (Fintype.card V₁ - 1) * (Fintype.card V₂ - 1) = 0 := by simp [h0]
    have : IsEmpty (Fin ((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1))) :=
      Fin.isEmpty_iff.mpr hM
    exact ⟨hX, fun m ↦ isEmptyElim m, fun _ _ _ _ ↦ by simp [aOptCriterion_def]⟩

/-- Every `IsMatrixSBBDStar X Λ` whose rows correspond to `(k₁, k₂)`-semi-regular bipartite blocks
and whose basic contrasts are estimable belongs to `IsInClassOmega X Λ.mu k₁ k₂`. -/
theorem IsMatrixSBBDStar.isInClassOmega {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} {k₁ k₂ : ℕ}
    (hX : IsMatrixSBBDStar X Λ)
    (hsr : ∃ blocks : ι → SimpleGraph (V₁ ⊕ V₂),
      (∀ r : ι, IsSemiRegularBipartite (blocks r) k₁ k₂) ∧ X = designMatrix ℝ blocks)
    (hest : ∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) :
    IsInClassOmega X Λ.mu k₁ k₂ := by
  classical
  have h01 := hX.1
  have hgram := (isMatrixSBBDStar_iff_matrixConditions.mp hX).2
  have hcol : ∀ p : V₁ × V₂, (Finset.univ.filter fun r : ι ↦ X r p = 1).card = Λ.mu := by
    intro ⟨i, j⟩
    have hmu := hgram.1 i j
    rw [Matrix.mul_apply] at hmu
    have hsum : ∑ r : ι, X r (i, j) = (Λ.mu : ℝ) := by
      have hsq : ∀ r : ι, (designSubmatrix X i)ᵀ j r * designSubmatrix X i r j = X r (i, j) :=
        fun r ↦ by rcases h01 r (i, j) with hr | hr <;> simp [hr]
      simp_rw [hsq] at hmu; exact hmu
    have hcard : ((Finset.univ.filter fun r : ι ↦ X r (i, j) = 1).card : ℝ) =
        ∑ r : ι, X r (i, j) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rcases h01 r (i, j) with hr | hr <;> simp [hr]
    exact Nat.cast_inj.mp (hcard.trans hsum)
  have helem := (forall_interactionSubspace_isEstimable_iff X).2.mp hest
  exact ⟨h01, hcol, hsr, helem⟩

/-- A matrix `X` is a *semi-regular SBBD* (`IsMatrixSemiRegularSBBD`) with parameters `(Λ, k₁, k₂)`
if `IsMatrixSBBD X Λ`, every block of `blocksOfMatrix X` is `(k₁, k₂)`-semi-regular, and all
basic contrasts are estimable. -/
def IsMatrixSemiRegularSBBD {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (X : Matrix ι (V₁ × V₂) ℝ) (Λ : SBBDParams) (k₁ k₂ : ℕ) : Prop :=
  IsMatrixSBBD X Λ ∧
    (∀ r : ι, IsSemiRegularBipartite (blocksOfMatrix X r) k₁ k₂) ∧
    (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c)

theorem isMatrixSemiRegularSBBD_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (X : Matrix ι (V₁ × V₂) ℝ) (Λ : SBBDParams) (k₁ k₂ : ℕ) :
    IsMatrixSemiRegularSBBD X Λ k₁ k₂ =
      (IsMatrixSBBD X Λ ∧
        (∀ r : ι, IsSemiRegularBipartite (blocksOfMatrix X r) k₁ k₂) ∧
        (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c)) := rfl

@[simp, grind =] theorem isMatrixSemiRegularSBBD_iff {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} {k₁ k₂ : ℕ} :
    IsMatrixSemiRegularSBBD X Λ k₁ k₂ ↔
      IsMatrixSBBD X Λ ∧
        (∀ r : ι, IsSemiRegularBipartite (blocksOfMatrix X r) k₁ k₂) ∧
        (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) := Iff.rfl

/-- Block-level *semi-regular SBBD* predicate `IsSemiRegularSBBD`. -/
def IsSemiRegularSBBD {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (Λ : SBBDParams) (k₁ k₂ : ℕ) : Prop :=
  IsSBBD blocks Λ ∧
    (∀ r : ι, IsSemiRegularBipartite (blocks r) k₁ k₂) ∧
    (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable (designMatrix ℝ blocks) c)

theorem isSemiRegularSBBD_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (Λ : SBBDParams) (k₁ k₂ : ℕ) :
    IsSemiRegularSBBD blocks Λ k₁ k₂ =
      (IsSBBD blocks Λ ∧
        (∀ r : ι, IsSemiRegularBipartite (blocks r) k₁ k₂) ∧
        (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable (designMatrix ℝ blocks) c)) := rfl

@[simp, grind =] theorem isSemiRegularSBBD_iff {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} {k₁ k₂ : ℕ} :
    IsSemiRegularSBBD blocks Λ k₁ k₂ ↔
      IsSBBD blocks Λ ∧
        (∀ r : ι, IsSemiRegularBipartite (blocks r) k₁ k₂) ∧
        (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable (designMatrix ℝ blocks) c) :=
  Iff.rfl

/-- Block-level *regular SBBD* predicate `IsRegularSBBD`. -/
def IsRegularSBBD {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (Λ : SBBDParams) (k : ℕ) : Prop :=
  IsSemiRegularSBBD blocks Λ k k

theorem isRegularSBBD_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] (blocks : ι → SimpleGraph (V₁ ⊕ V₂)) (Λ : SBBDParams) (k : ℕ) :
    IsRegularSBBD blocks Λ k = IsSemiRegularSBBD blocks Λ k k := rfl

@[simp, grind =] theorem isRegularSBBD_iff {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} {k : ℕ} :
    IsRegularSBBD blocks Λ k ↔ IsSemiRegularSBBD blocks Λ k k := Iff.rfl

/-- Every `IsMatrixSemiRegularSBBD` belongs to class $\Omega$. -/
theorem IsMatrixSemiRegularSBBD.isInClassOmega {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} {k₁ k₂ : ℕ}
    (h : IsMatrixSemiRegularSBBD X Λ k₁ k₂) :
    IsInClassOmega X Λ.mu k₁ k₂ :=
  h.1.isMatrixSBBDStar.isInClassOmega
    ⟨blocksOfMatrix X, h.2.1, (designMatrix_blocksOfMatrix h.1.1).symm⟩ h.2.2

/-- Every semi-regular SBBD design matrix `X` is A-optimum relative to class
$\Omega(\mu, k_1, k_2)$. -/
theorem IsMatrixSemiRegularSBBD.isAOptimumIn_classOmega {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} {k₁ k₂ : ℕ}
    (h : IsMatrixSemiRegularSBBD X Λ k₁ k₂) :
    ∃ hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂,
      IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k₁ k₂} X hinv := by
  obtain ⟨hinv, heq⟩ := h.1.isMatrixSBBDStar.interactionEigenvalues_eq
  refine ⟨hinv, h.isInClassOmega.isAOptimum_of_equal_eigenvalues hinv fun m₁ m₂ ↦ ?_⟩
  rw [heq hinv m₁, heq hinv m₂]

/-- For any semi-regular SBBD `blocks`, its design matrix `designMatrix ℝ blocks` is A-optimum
relative to class $\Omega(\mu, k_1, k_2)$. -/
theorem IsSemiRegularSBBD.isAOptimumIn_classOmega {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)}
    {Λ : SBBDParams} {k₁ k₂ : ℕ} (h : IsSemiRegularSBBD blocks Λ k₁ k₂) :
    ∃ hinv : ∀ τ ∈ interactionSubspace V₁ V₂,
        ((designMatrix ℝ blocks)ᵀ * designMatrix ℝ blocks) *ᵥ τ ∈ interactionSubspace V₁ V₂,
      IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k₁ k₂} (designMatrix ℝ blocks) hinv := by
  have hm : IsMatrixSemiRegularSBBD (designMatrix ℝ blocks) Λ k₁ k₂ := by
    have h01 := isZeroOneMatrix_designMatrix ℝ blocks
    have hm_sbbd : IsMatrixSBBD (designMatrix ℝ blocks) Λ := by
      refine isMatrixSBBD_iff_spanning_and_star.mpr ⟨?_, ?_⟩
      · exact (hasMatrixSpanningCondition_designMatrix_iff h.1.2.le_completeBipartiteGraph).mpr
          h.1.1
      · exact isMatrixSBBDStar_iff_matrixConditions.mpr
          ⟨h01, (hasMatrixGramConditions_designMatrix_iff h.1.2.le_completeBipartiteGraph).mpr
            h.1.2⟩
    refine ⟨hm_sbbd, ?_, h.2.2⟩
    · classical
      intro r
      have hblk : ∀ i j,
          (blocksOfMatrix (designMatrix ℝ blocks) r).Adj (Sum.inl i) (Sum.inr j) ↔
            (blocks r).Adj (Sum.inl i) (Sum.inr j) := fun i j ↦ by
        rw [blocksOfMatrix_adj_inl_inr, designMatrix_apply]; simp
      refine ⟨blocksOfMatrix_le_completeBipartiteGraph _ r, fun i ↦ ?_, fun j ↦ ?_⟩
      · simpa only [Finset.filter_congr (fun j _ ↦ hblk i j)] using (h.2.1 r).2.1 i
      · simpa only [Finset.filter_congr (fun i _ ↦ hblk i j)] using (h.2.1 r).2.2 j
  exact hm.isAOptimumIn_classOmega

/-- Entry predicate for the $6 \times 9$ regular $\mathrm{SBBD}(3, 3, 6; (4, 2, 2, 3))$ on
$K_{3, 3}$ whose blocks are the complements of the 6 permutations of `Fin 3`. -/
def regular33Entry (r : Fin 6) (p : Fin 3 × Fin 3) : ℕ :=
  let perm : Fin 3 → Fin 3 := match r with
    | 0 => ![0, 1, 2]
    | 1 => ![1, 2, 0]
    | 2 => ![2, 0, 1]
    | 3 => ![0, 2, 1]
    | 4 => ![2, 1, 0]
    | 5 => ![1, 0, 2]
  if p.2 = perm p.1 then 0 else 1

/-- Explicit $6 \times 9$ regular SBBD design matrix on $K_{3, 3}$ of degree $k_1 = k_2 = 2$ and
$\Lambda = (4, 2, 2, 3)$. -/
def regular33Matrix : Matrix (Fin 6) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun r p ↦ (regular33Entry r p : ℝ)

/-- Non-degenerate witness: `regular33Matrix` is a regular SBBD of degree $k_1 = k_2 = 2$ with
$\Lambda = (4, 2, 2, 3)$, belongs to $\Omega(4, 2, 2)$, has all interaction eigenvalues equal to
$3$, and is A-optimum relative to $\Omega(4, 2, 2)$. -/
theorem regular33Matrix_isSemiRegularSBBD_and_isAOptimum :
    IsMatrixSemiRegularSBBD regular33Matrix ⟨4, 2, 2, 3⟩ 2 2 ∧
      IsInClassOmega regular33Matrix 4 2 2 ∧
      ∃ hinv : ∀ τ ∈ interactionSubspace (Fin 3) (Fin 3),
          (regular33Matrixᵀ * regular33Matrix) *ᵥ τ ∈ interactionSubspace (Fin 3) (Fin 3),
        (∀ m, interactionEigenvalues regular33Matrix hinv m = 3) ∧
          aOptCriterion regular33Matrix hinv = 4 / 3 ∧
          IsAOptimumIn {Y | IsInClassOmega Y 4 2 2} regular33Matrix hinv := by
  have h01_nat : ∀ (r : Fin 6) (p : Fin 3 × Fin 3),
      regular33Entry r p = 0 ∨ regular33Entry r p = 1 := by decide
  have h01 : IsZeroOneMatrix regular33Matrix := fun r p ↦ by
    rcases h01_nat r p with h | h <;> simp [regular33Matrix, h]
  have hspan : HasMatrixSpanningCondition regular33Matrix := by
    rw [hasMatrixSpanningCondition_def]
    have hrow : ∀ (i : Fin 3) (r : Fin 6), ∃ j : Fin 3, regular33Entry r (i, j) = 1 := by decide
    have hcol : ∀ (r : Fin 6) (j : Fin 3), ∑ i : Fin 3, regular33Entry r (i, j) ≠ 0 := by decide
    refine ⟨fun i r hzero ↦ ?_, fun r j ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hrow i r; have hj0 : regular33Matrix r (i, j) = 0 := congr_fun hzero j
      simp [regular33Matrix, hj] at hj0
    · rw [Matrix.sum_apply]
      simp only [designSubmatrix_apply, regular33Matrix, Matrix.of_apply, ← Nat.cast_sum,
        Nat.cast_ne_zero]
      exact hcol r j
  have hgram_nat : ∀ p q : Fin 3 × Fin 3,
      (∑ r : Fin 6, regular33Entry r p * regular33Entry r q) =
        if p.1 = q.1 then (if p.2 = q.2 then 4 else 2) else (if p.2 = q.2 then 2 else 3) := by
    decide
  have hgram : regular33Matrixᵀ * regular33Matrix =
      doubleCompletelySymmetricMatrix (Fin 3) (Fin 3) 4 2 2 3 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hcast : (regular33Matrixᵀ * regular33Matrix) (i₁, j₁) (i₂, j₂) =
        ((∑ r : Fin 6, regular33Entry r (i₁, j₁) * regular33Entry r (i₂, j₂) : ℕ) : ℝ) := by
      simp [regular33Matrix, Matrix.mul_apply]
    rw [hcast, hgram_nat (i₁, j₁) (i₂, j₂)]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hsbbd : IsMatrixSBBD regular33Matrix ⟨4, 2, 2, 3⟩ :=
    isMatrixSBBD_iff_spanning_and_star.mpr
      ⟨hspan, isMatrixSBBDStar_iff_gram_eq.mpr ⟨h01, hgram⟩⟩
  have hrow : ∀ (i : Fin 3) (r : Fin 6),
      (Finset.univ.filter fun j : Fin 3 ↦ regular33Entry r (i, j) = 1).card = 2 := by decide
  have hcol : ∀ (j : Fin 3) (r : Fin 6),
      (Finset.univ.filter fun i : Fin 3 ↦ regular33Entry r (i, j) = 1).card = 2 := by decide
  have hsr : ∀ r : Fin 6, IsSemiRegularBipartite (blocksOfMatrix regular33Matrix r) 2 2 := by
    intro r
    refine ⟨blocksOfMatrix_le_completeBipartiteGraph _ r, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [blocksOfMatrix_adj_inl_inr, regular33Matrix] using hrow i r
    · simpa [blocksOfMatrix_adj_inl_inr, regular33Matrix] using hcol j r
  have hest : ∀ c : Fin 3 × Fin 3 → ℝ, IsBasicContrastVec c → IsEstimable regular33Matrix c := by
    have hest_iff := hsbbd.isMatrixSBBDStar.sbbdAlpha_nonneg_and_estimable_iff
      (by decide) (by decide)
    exact hest_iff.2.1.mpr (by rw [sbbdAlpha_mk]; norm_num)
  have hsemi : IsMatrixSemiRegularSBBD regular33Matrix ⟨4, 2, 2, 3⟩ 2 2 :=
    ⟨hsbbd, hsr, hest⟩
  obtain ⟨hinv, hopt⟩ := hsemi.isAOptimumIn_classOmega
  have heig : ∀ m, interactionEigenvalues regular33Matrix hinv m = 3 := fun m ↦ by
    have h0 := (hsbbd.isMatrixSBBDStar.interactionEigenvalues_eq).2 hinv m
    rw [sbbdAlpha_mk] at h0; norm_num at h0; exact h0
  have hcrit : aOptCriterion regular33Matrix hinv = 4 / 3 := by
    rw [aOptCriterion_eq_of_const _ hinv heig]; norm_num
  exact ⟨hsemi, hsemi.isInClassOmega, hinv, heig, hcrit, hopt⟩

end Lemma37AndTheorem38

end Papers.arxiv_2308_16401
