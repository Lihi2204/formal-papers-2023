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

public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2308_16401.Basic

/-!
# Optimality and Variance Balance of Spanning Bipartite Block Designs

This module formalizes under standard Lean axioms the contrast subspace, Moore--Penrose
generalized inverse, Gauss--Markov contrast variance, and variance-balance theory for spanning
bipartite block designs (`SBBD` and `SBBD*`) from Section 3.1 of `arXiv:2308.16401v1`
(`SBBD.tex`, lines 277--462).

## Main declarations

- **Contrasts, interaction subspace, and Kronecker projections**:
  `Papers.arxiv_2308_16401.allOnesVec`, `Papers.arxiv_2308_16401.IsZeroSumVec`,
  `Papers.arxiv_2308_16401.elemDiffVec`, `Papers.arxiv_2308_16401.vecKronecker`,
  `Papers.arxiv_2308_16401.elemContrastVec`, `Papers.arxiv_2308_16401.interactionSubspace`,
  `Papers.arxiv_2308_16401.IsBasicContrastVec`, `Papers.arxiv_2308_16401.averagingProj`,
  `Papers.arxiv_2308_16401.centeringProj`, `Papers.arxiv_2308_16401.proj11`,
  `Papers.arxiv_2308_16401.proj12`, `Papers.arxiv_2308_16401.proj21`,
  `Papers.arxiv_2308_16401.proj22`.
- **Moore--Penrose pseudoinverse, estimability, Gauss--Markov variance, and variance balance**:
  `Papers.arxiv_2308_16401.isMoorePenroseInvertible_of_isSymm`,
  `Papers.arxiv_2308_16401.isMoorePenroseInvertible_gram`,
  `Papers.arxiv_2308_16401.infoPseudoinverse`, `Papers.arxiv_2308_16401.IsEstimable`,
  `Papers.arxiv_2308_16401.contrastVarianceFactor`,
  `Papers.arxiv_2308_16401.contrastEstimatorVariance`,
  `Papers.arxiv_2308_16401.IsVarianceBalanced`,
  `Papers.arxiv_2308_16401.not_isVarianceBalanced_of_not_estimable`,
  `Papers.arxiv_2308_16401.sbbdAlpha`, `Papers.arxiv_2308_16401.sbbdBeta`,
  `Papers.arxiv_2308_16401.sbbdGamma`, `Papers.arxiv_2308_16401.sbbdDelta`,
  `Papers.arxiv_2308_16401.IsMatrixSBBDStar.gram_eq_spectral_proj`,
  `Papers.arxiv_2308_16401.IsMatrixSBBDStar.infoPseudoinverse_eq_spectral_proj`,
  `Papers.arxiv_2308_16401.IsMatrixSBBDStar.isVarianceBalanced`.

## Source correspondence

Corresponds to `arXiv:2308.16401v1` (`SBBD.tex`), Section 3.1 (lines 277--462): elementary and
basic contrasts, Gauss--Markov contrast estimator variance,
Definition 3.2 (variance balance), Theorem 3.3, and Example 3.4.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2308_16401

/-! ### 1. Contrasts, Centering/Averaging Idempotents, and the Interaction Subspace -/

section ContrastsAndProjections

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] {v : n → ℝ} :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)]
  exact ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (a : m → ℝ) (v : n → ℝ) : (Xᵀ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ (X *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_symm_mulVec {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : Pᵀ = P) (u v : n → ℝ) : u ⬝ᵥ (P *ᵥ v) = (P *ᵥ u) ⬝ᵥ v := by
  rw [← dotProduct_transpose_mulVec, hP]

/-- The all-ones vector $\boldsymbol{1}_V : V \to \mathbb{R}$ with constant entry `1`. -/
def allOnesVec (V : Type*) : V → ℝ := fun _ ↦ 1

theorem allOnesVec_def (V : Type*) : allOnesVec V = fun _ ↦ 1 := rfl
@[simp, grind =] theorem allOnesVec_apply (V : Type*) (i : V) : allOnesVec V i = 1 := rfl

theorem dotProduct_allOnesVec {V : Type*} [Fintype V] (v : V → ℝ) :
    v ⬝ᵥ allOnesVec V = ∑ i : V, v i := by simp [dotProduct]

theorem allOnesVec_dotProduct {V : Type*} [Fintype V] (v : V → ℝ) :
    allOnesVec V ⬝ᵥ v = ∑ i : V, v i := by simp [dotProduct]

@[simp, grind =] theorem allOnesVec_dotProduct_self (V : Type*) [Fintype V] :
    allOnesVec V ⬝ᵥ allOnesVec V = (Fintype.card V : ℝ) := by simp [dotProduct]

/-- A vector $v : V \to \mathbb{R}$ is a *zero-sum vector* if $\sum_{i \in V} v_i = 0$. -/
def IsZeroSumVec {V : Type*} [Fintype V] (v : V → ℝ) : Prop := ∑ i : V, v i = 0

theorem isZeroSumVec_def {V : Type*} [Fintype V] (v : V → ℝ) :
    IsZeroSumVec v = (∑ i : V, v i = 0) := rfl

@[simp, grind =] theorem isZeroSumVec_iff {V : Type*} [Fintype V] {v : V → ℝ} :
    IsZeroSumVec v ↔ ∑ i : V, v i = 0 := Iff.rfl

theorem isZeroSumVec_iff_dotProduct_allOnesVec {V : Type*} [Fintype V] {v : V → ℝ} :
    IsZeroSumVec v ↔ v ⬝ᵥ allOnesVec V = 0 := by rw [isZeroSumVec_iff, dotProduct_allOnesVec]

theorem IsZeroSumVec.smul {V : Type*} [Fintype V] {v : V → ℝ} (hv : IsZeroSumVec v) (c : ℝ) :
    IsZeroSumVec (c • v) := by rw [isZeroSumVec_iff] at hv ⊢; simp [← Finset.mul_sum, hv]

theorem allOnesMatrix_mulVec {V : Type*} [Fintype V] (v : V → ℝ) :
    allOnesMatrix V ℝ *ᵥ v = (∑ j : V, v j) • allOnesVec V := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Every zero-sum vector $v : V \to \mathbb{R}$ is an eigenvector of every completely symmetric
matrix $a I_V + b (J_V - I_V)$ with eigenvalue $a - b$. -/
theorem IsZeroSumVec.completelySymmetricMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {v : V → ℝ} (hv : IsZeroSumVec v) (a b : ℝ) :
    completelySymmetricMatrix V a b *ᵥ v = (a - b) • v := by
  rw [completelySymmetricMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, allOnesMatrix_mulVec, isZeroSumVec_iff.mp hv, zero_smul,
    zero_sub, smul_neg, sub_smul]
  abel

/-- Elementary difference vector $e_{ij}^{(V)} : V \to \mathbb{R}$ with entry `1` at `i`, `-1` at
`j` (when `i ≠ j`), and `0` elsewhere. -/
def elemDiffVec {V : Type*} [DecidableEq V] (i j : V) : V → ℝ := Pi.single i 1 - Pi.single j 1

theorem elemDiffVec_def {V : Type*} [DecidableEq V] (i j : V) :
    elemDiffVec i j = Pi.single i 1 - Pi.single j 1 := rfl

@[simp, grind =] theorem elemDiffVec_apply {V : Type*} [DecidableEq V] (i j k : V) :
    elemDiffVec i j k = (if k = i then 1 else 0) - if k = j then 1 else 0 := by
  simp [elemDiffVec_def, Pi.single_apply]

@[simp, grind =] theorem elemDiffVec_self {V : Type*} [DecidableEq V] (i : V) :
    elemDiffVec i i = 0 := sub_self _

theorem elemDiffVec_swap {V : Type*} [DecidableEq V] (i j : V) :
    elemDiffVec j i = -elemDiffVec i j := by rw [elemDiffVec_def, elemDiffVec_def, neg_sub]

theorem elemDiffVec_dotProduct {V : Type*} [Fintype V] [DecidableEq V] (i j : V) (f : V → ℝ) :
    elemDiffVec i j ⬝ᵥ f = f i - f j := by simp [elemDiffVec_def, sub_dotProduct]

theorem isZeroSumVec_elemDiffVec {V : Type*} [Fintype V] [DecidableEq V] (i j : V) :
    IsZeroSumVec (elemDiffVec i j) := by simp [isZeroSumVec_iff]

theorem elemDiffVec_dotProduct_self_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) : elemDiffVec i j ⬝ᵥ elemDiffVec i j = 2 := by
  rw [elemDiffVec_dotProduct]; simp [hij, hij.symm]; norm_num

/-- Kronecker product $\boldsymbol{p} \otimes \boldsymbol{q} : V_1 \times V_2 \to \mathbb{R}$ of two
vectors `p : V₁ → ℝ` and `q : V₂ → ℝ`. -/
def vecKronecker {V₁ V₂ : Type*} (p : V₁ → ℝ) (q : V₂ → ℝ) : V₁ × V₂ → ℝ :=
  fun x ↦ p x.1 * q x.2

theorem vecKronecker_def {V₁ V₂ : Type*} (p : V₁ → ℝ) (q : V₂ → ℝ) :
    vecKronecker p q = fun x ↦ p x.1 * q x.2 := rfl

@[simp, grind =] theorem vecKronecker_apply {V₁ V₂ : Type*} (p : V₁ → ℝ) (q : V₂ → ℝ)
    (x : V₁ × V₂) : vecKronecker p q x = p x.1 * q x.2 := rfl

@[simp, grind =] theorem vecKronecker_allOnesVec (V₁ V₂ : Type*) :
    vecKronecker (allOnesVec V₁) (allOnesVec V₂) = allOnesVec (V₁ × V₂) := by ext; simp

@[simp, grind =] theorem vecKronecker_zero_left {V₁ V₂ : Type*} (q : V₂ → ℝ) :
    vecKronecker (0 : V₁ → ℝ) q = 0 := by ext; simp

@[simp, grind =] theorem vecKronecker_zero_right {V₁ V₂ : Type*} (p : V₁ → ℝ) :
    vecKronecker p (0 : V₂ → ℝ) = 0 := by ext; simp

theorem vecKronecker_smul_left {V₁ V₂ : Type*} (c : ℝ) (p : V₁ → ℝ) (q : V₂ → ℝ) :
    vecKronecker (c • p) q = c • vecKronecker p q := by ext; simp [mul_assoc]

theorem vecKronecker_smul_right {V₁ V₂ : Type*} (p : V₁ → ℝ) (c : ℝ) (q : V₂ → ℝ) :
    vecKronecker p (c • q) = c • vecKronecker p q := by ext; simp [mul_left_comm]

theorem vecKronecker_neg_left {V₁ V₂ : Type*} (p : V₁ → ℝ) (q : V₂ → ℝ) :
    vecKronecker (-p) q = -vecKronecker p q := by ext; simp

theorem vecKronecker_neg_right {V₁ V₂ : Type*} (p : V₁ → ℝ) (q : V₂ → ℝ) :
    vecKronecker p (-q) = -vecKronecker p q := by ext; simp

/-- Dot-product factorization
$(\boldsymbol{p}_1 \otimes \boldsymbol{q}_1)^T (\boldsymbol{p}_2 \otimes \boldsymbol{q}_2) =
(\boldsymbol{p}_1^T \boldsymbol{p}_2)(\boldsymbol{q}_1^T \boldsymbol{q}_2)$. -/
theorem vecKronecker_dotProduct_vecKronecker {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (p₁ p₂ : V₁ → ℝ) (q₁ q₂ : V₂ → ℝ) :
    vecKronecker p₁ q₁ ⬝ᵥ vecKronecker p₂ q₂ = (p₁ ⬝ᵥ p₂) * (q₁ ⬝ᵥ q₂) := by
  rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [vecKronecker_apply]; ring

/-- Mixed-product identity $(A \otimes B)(\boldsymbol{p} \otimes \boldsymbol{q}) =
(A\boldsymbol{p}) \otimes (B\boldsymbol{q})$. -/
theorem kroneckerMap_mulVec_vecKronecker {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A : Matrix V₁ V₁ ℝ) (B : Matrix V₂ V₂ ℝ) (p : V₁ → ℝ) (q : V₂ → ℝ) :
    (A ⊗ₖ B) *ᵥ vecKronecker p q = vecKronecker (A *ᵥ p) (B *ᵥ q) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    vecKronecker_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem isInteractionEffectVec_vecKronecker {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {p : V₁ → ℝ} {q : V₂ → ℝ} (hp : IsZeroSumVec p) (hq : IsZeroSumVec q) :
    IsInteractionEffectVec (vecKronecker p q) := by
  rw [isInteractionEffectVec_iff]; rw [isZeroSumVec_iff] at hp hq
  exact ⟨fun _ ↦ by simp [← Finset.mul_sum, hq], fun _ ↦ by simp [← Finset.sum_mul, hp]⟩

/-- Elementary interaction contrast vector $e_{ij}^{(V_1)} \otimes e_{i'j'}^{(V_2)}$. -/
def elemContrastVec {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (i j : V₁) (i' j' : V₂) : V₁ × V₂ → ℝ :=
  vecKronecker (elemDiffVec i j) (elemDiffVec i' j')

theorem elemContrastVec_def {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (i j : V₁) (i' j' : V₂) :
    elemContrastVec i j i' j' = vecKronecker (elemDiffVec i j) (elemDiffVec i' j') := rfl

@[simp, grind =] theorem elemContrastVec_apply {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (i j : V₁) (i' j' : V₂) (x : V₁ × V₂) :
    elemContrastVec i j i' j' x =
      ((if x.1 = i then 1 else 0) - if x.1 = j then 1 else 0) *
        ((if x.2 = i' then 1 else 0) - if x.2 = j' then 1 else 0) := by
  simp [elemContrastVec_def]

/-- Four-cell interaction difference $\tau_{ii'} - \tau_{ij'} - \tau_{ji'} + \tau_{jj'}$. -/
theorem elemContrastVec_dotProduct {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (i j : V₁) (i' j' : V₂) (τ : V₁ × V₂ → ℝ) :
    elemContrastVec i j i' j' ⬝ᵥ τ = τ (i, i') - τ (i, j') - τ (j, i') + τ (j, j') := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ x : V₁, ∑ y : V₂, elemContrastVec i j i' j' (x, y) * τ (x, y) =
      elemDiffVec i j x * (τ (x, i') - τ (x, j')) := fun x ↦ by
    calc ∑ y : V₂, elemContrastVec i j i' j' (x, y) * τ (x, y)
        = elemDiffVec i j x * (elemDiffVec i' j' ⬝ᵥ fun y ↦ τ (x, y)) := by
          simp only [elemContrastVec_def, vecKronecker_apply, dotProduct, Finset.mul_sum, mul_assoc]
      _ = elemDiffVec i j x * (τ (x, i') - τ (x, j')) := by rw [elemDiffVec_dotProduct]
  simp_rw [hrow]
  have hcol := elemDiffVec_dotProduct i j (fun x ↦ τ (x, i') - τ (x, j'))
  simp only [dotProduct] at hcol; linarith

theorem isInteractionEffectVec_elemContrastVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (i j : V₁) (i' j' : V₂) :
    IsInteractionEffectVec (elemContrastVec i j i' j') :=
  isInteractionEffectVec_vecKronecker (isZeroSumVec_elemDiffVec i j)
    (isZeroSumVec_elemDiffVec i' j')

/-- Subspace of edge-interaction effect vectors $\tau : V_1 \times V_2 \to \mathbb{R}$ satisfying
zero row sums and zero column sums. -/
def interactionSubspace (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    Submodule ℝ (V₁ × V₂ → ℝ) where
  carrier := {τ | IsInteractionEffectVec τ}
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, isInteractionEffectVec_iff] at ha hb ⊢
    exact ⟨fun i ↦ by simp [Finset.sum_add_distrib, ha.1 i, hb.1 i],
      fun j ↦ by simp [Finset.sum_add_distrib, ha.2 j, hb.2 j]⟩
  zero_mem' := by simp [isInteractionEffectVec_iff]
  smul_mem' c {a} ha := by
    rw [Set.mem_ofPred_eq, isInteractionEffectVec_iff] at ha ⊢
    exact ⟨fun i ↦ by simp [← Finset.mul_sum, ha.1 i],
      fun j ↦ by simp [← Finset.mul_sum, ha.2 j]⟩

theorem interactionSubspace_def (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    (interactionSubspace V₁ V₂ : Set (V₁ × V₂ → ℝ)) = {τ | IsInteractionEffectVec τ} := rfl

@[simp, grind =] theorem mem_interactionSubspace_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {τ : V₁ × V₂ → ℝ} : τ ∈ interactionSubspace V₁ V₂ ↔ IsInteractionEffectVec τ := Iff.rfl

/-- `interactionSubspace V₁ V₂` equals the real linear span of all elementary contrast vectors
`elemContrastVec i j i' j'`. -/
theorem interactionSubspace_eq_span_elemContrastVec (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    interactionSubspace V₁ V₂ =
      Submodule.span ℝ {c | ∃ (i j : V₁) (i' j' : V₂), c = elemContrastVec i j i' j'} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨i, j, i', j', h⟩ ↦
    h ▸ isInteractionEffectVec_elemContrastVec i j i' j')
  intro τ hτ
  rw [mem_interactionSubspace_iff, isInteractionEffectVec_iff] at hτ
  by_cases hV₁ : Nonempty V₁
  · by_cases hV₂ : Nonempty V₂
    · obtain ⟨i₀⟩ := hV₁; obtain ⟨j₀⟩ := hV₂
      have hdecomp : τ = ∑ i : V₁, ∑ j : V₂, τ (i, j) • elemContrastVec i i₀ j j₀ := by
        ext ⟨a, b⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, elemContrastVec_apply]
        have hinner : ∀ i : V₁,
            ∑ j : V₂, τ (i, j) * (((if a = i then 1 else 0) - if a = i₀ then 1 else 0) *
              ((if b = j then 1 else 0) - if b = j₀ then 1 else 0)) =
            ((if a = i then 1 else 0) - if a = i₀ then 1 else 0) * τ (i, b) := fun i ↦ by
          have hsum_j : ∑ j : V₂, τ (i, j) * ((if b = j then 1 else 0) - if b = j₀ then 1 else 0) =
              τ (i, b) := by
            by_cases hb : b = j₀ <;> simp [hb, mul_sub, Finset.sum_sub_distrib, hτ.1 i]
          calc ∑ j : V₂, τ (i, j) * (((if a = i then 1 else 0) - if a = i₀ then 1 else 0) *
                ((if b = j then 1 else 0) - if b = j₀ then 1 else 0))
              = ((if a = i then 1 else 0) - if a = i₀ then 1 else 0) *
                ∑ j : V₂, τ (i, j) * ((if b = j then 1 else 0) - if b = j₀ then 1 else 0) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = ((if a = i then 1 else 0) - if a = i₀ then 1 else 0) * τ (i, b) := by rw [hsum_j]
        simp_rw [hinner]
        by_cases ha : a = i₀ <;> simp [ha, sub_mul, Finset.sum_sub_distrib, hτ.2 b]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i₀, j, j₀, rfl⟩)
    · have := not_nonempty_iff.mp hV₂
      have h0 : τ = 0 := by ext ⟨_, j⟩; exact isEmptyElim j
      rw [h0]; exact Submodule.zero_mem _
  · have := not_nonempty_iff.mp hV₁
    have h0 : τ = 0 := by ext ⟨i, _⟩; exact isEmptyElim i
    rw [h0]; exact Submodule.zero_mem _

/-- On `Fin v₁ × Fin v₂`, `interactionSubspace (Fin v₁) (Fin v₂)` equals the span of strictly
ordered elementary contrasts `elemContrastVec i j i' j'` with `i < j` and `i' < j'`. -/
theorem interactionSubspace_fin_eq_span_lt (v₁ v₂ : ℕ) :
    interactionSubspace (Fin v₁) (Fin v₂) =
      Submodule.span ℝ {c | ∃ (i j : Fin v₁) (i' j' : Fin v₂),
        i < j ∧ i' < j' ∧ c = elemContrastVec i j i' j'} := by
  rw [interactionSubspace_eq_span_elemContrastVec]
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono fun _ ⟨i, j, i', j', _, _, h⟩ ↦ ⟨i, j, i', j', h⟩)
  rintro _ ⟨i, j, i', j', rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy i' j' with hi'j' | rfl | hj'i'
    · exact Submodule.subset_span ⟨i, j, i', j', hij, hi'j', rfl⟩
    · simp [elemContrastVec_def]
    · have hneg : elemContrastVec i j i' j' = -elemContrastVec i j j' i' := by
        rw [elemContrastVec_def, elemDiffVec_swap j' i', vecKronecker_neg_right,
          ← elemContrastVec_def]
      rw [hneg]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, j, j', i', hij, hj'i', rfl⟩)
  · simp [elemContrastVec_def]
  · rcases lt_trichotomy i' j' with hi'j' | rfl | hj'i'
    · have hneg : elemContrastVec i j i' j' = -elemContrastVec j i i' j' := by
        rw [elemContrastVec_def, elemDiffVec_swap j i, vecKronecker_neg_left, ← elemContrastVec_def]
      rw [hneg]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨j, i, i', j', hji, hi'j', rfl⟩)
    · simp [elemContrastVec_def]
    · have hpos : elemContrastVec i j i' j' = elemContrastVec j i j' i' := by
        rw [elemContrastVec_def, elemDiffVec_swap j i, elemDiffVec_swap j' i',
          vecKronecker_neg_left, vecKronecker_neg_right, neg_neg, ← elemContrastVec_def]
      rw [hpos]; exact Submodule.subset_span ⟨j, i, j', i', hji, hj'i', rfl⟩

/-- A vector $c : V_1 \times V_2 \to \mathbb{R}$ is a *basic contrast vector* if
$c = \boldsymbol{p} \otimes \boldsymbol{q}$ for unit-norm zero-sum vectors `p` and `q`. -/
def IsBasicContrastVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (c : V₁ × V₂ → ℝ) : Prop :=
  ∃ (p : V₁ → ℝ) (q : V₂ → ℝ),
    IsZeroSumVec p ∧ p ⬝ᵥ p = 1 ∧ IsZeroSumVec q ∧ q ⬝ᵥ q = 1 ∧ c = vecKronecker p q

theorem isBasicContrastVec_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (c : V₁ × V₂ → ℝ) :
    IsBasicContrastVec c = ∃ (p : V₁ → ℝ) (q : V₂ → ℝ),
      IsZeroSumVec p ∧ p ⬝ᵥ p = 1 ∧ IsZeroSumVec q ∧ q ⬝ᵥ q = 1 ∧ c = vecKronecker p q := rfl

@[simp, grind =] theorem isBasicContrastVec_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {c : V₁ × V₂ → ℝ} :
    IsBasicContrastVec c ↔ ∃ (p : V₁ → ℝ) (q : V₂ → ℝ),
      IsZeroSumVec p ∧ p ⬝ᵥ p = 1 ∧ IsZeroSumVec q ∧ q ⬝ᵥ q = 1 ∧ c = vecKronecker p q := Iff.rfl

theorem IsBasicContrastVec.mem_interactionSubspace_and_norm {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {c : V₁ × V₂ → ℝ} (hc : IsBasicContrastVec c) :
    c ∈ interactionSubspace V₁ V₂ ∧ c ⬝ᵥ c = 1 := by
  obtain ⟨p, q, hp0, hp1, hq0, hq1, rfl⟩ := hc
  refine ⟨isInteractionEffectVec_vecKronecker hp0 hq0, ?_⟩
  rw [vecKronecker_dotProduct_vecKronecker, hp1, hq1, mul_one]

/-- Every basic contrast vector is an eigenvector of $A \otimes B$ for any two completely symmetric
matrices with eigenvalue $(a_1 - b_1)(a_2 - b_2)$. -/
theorem IsBasicContrastVec.kronecker_completelySymmetricMatrix_mulVec {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] {c : V₁ × V₂ → ℝ}
    (hc : IsBasicContrastVec c) (a₁ b₁ a₂ b₂ : ℝ) :
    (completelySymmetricMatrix V₁ a₁ b₁ ⊗ₖ completelySymmetricMatrix V₂ a₂ b₂) *ᵥ c =
      ((a₁ - b₁) * (a₂ - b₂)) • c := by
  obtain ⟨p, q, hp0, _, hq0, _, rfl⟩ := hc
  rw [kroneckerMap_mulVec_vecKronecker, hp0.completelySymmetricMatrix_mulVec,
    hq0.completelySymmetricMatrix_mulVec, vecKronecker_smul_left, vecKronecker_smul_right,
    smul_smul]

/-- Averaging projection matrix $A_2 = \frac{1}{|V|} J_V \in \mathbb{R}^{V \times V}$. -/
noncomputable def averagingProj (V : Type*) [Fintype V] : Matrix V V ℝ :=
  (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ

theorem averagingProj_def (V : Type*) [Fintype V] :
    averagingProj V = (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ := rfl

@[simp, grind =] theorem averagingProj_apply (V : Type*) [Fintype V] (i j : V) :
    averagingProj V i j = (Fintype.card V : ℝ)⁻¹ := by simp [averagingProj_def]

/-- Centering projection matrix $A_1 = I_V - \frac{1}{|V|} J_V \in \mathbb{R}^{V \times V}$. -/
noncomputable def centeringProj (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  1 - averagingProj V

theorem centeringProj_def (V : Type*) [Fintype V] [DecidableEq V] :
    centeringProj V = 1 - averagingProj V := rfl

@[simp, grind =] theorem centeringProj_apply (V : Type*) [Fintype V] [DecidableEq V] (i j : V) :
    centeringProj V i j = (if i = j then 1 else 0) - (Fintype.card V : ℝ)⁻¹ := by
  simp [centeringProj_def, Matrix.one_apply]

@[simp, grind =] theorem centeringProj_add_averagingProj (V : Type*) [Fintype V] [DecidableEq V] :
    centeringProj V + averagingProj V = 1 := sub_add_cancel 1 _

@[simp, grind =] theorem transpose_averagingProj (V : Type*) [Fintype V] :
    (averagingProj V)ᵀ = averagingProj V := by ext; simp

@[simp, grind =] theorem transpose_centeringProj (V : Type*) [Fintype V] [DecidableEq V] :
    (centeringProj V)ᵀ = centeringProj V := by ext; simp [eq_comm]

theorem isSymm_averagingProj (V : Type*) [Fintype V] : (averagingProj V).IsSymm :=
  transpose_averagingProj V

theorem isSymm_centeringProj (V : Type*) [Fintype V] [DecidableEq V] :
    (centeringProj V).IsSymm := transpose_centeringProj V

@[simp, grind =] theorem averagingProj_mul_self (V : Type*) [Fintype V] :
    averagingProj V * averagingProj V = averagingProj V := by
  ext i j
  simp only [Matrix.mul_apply, averagingProj_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  by_cases hV : (Fintype.card V : ℝ) = 0
  · simp [hV]
  · field_simp [hV]

@[simp, grind =] theorem centeringProj_mul_averagingProj (V : Type*) [Fintype V] [DecidableEq V] :
    centeringProj V * averagingProj V = 0 := by
  rw [centeringProj_def, sub_mul, one_mul, averagingProj_mul_self, sub_self]

@[simp, grind =] theorem averagingProj_mul_centeringProj (V : Type*) [Fintype V] [DecidableEq V] :
    averagingProj V * centeringProj V = 0 := by
  rw [centeringProj_def, mul_sub, mul_one, averagingProj_mul_self, sub_self]

@[simp, grind =] theorem centeringProj_mul_self (V : Type*) [Fintype V] [DecidableEq V] :
    centeringProj V * centeringProj V = centeringProj V := by
  rw [centeringProj_def, sub_mul, one_mul, mul_sub, mul_one, averagingProj_mul_self, sub_self,
    sub_zero]

/-- Trace of `averagingProj V` on a nonempty finite set `V` equals `1`. -/
theorem trace_averagingProj (V : Type*) [Fintype V] [Nonempty V] :
    Matrix.trace (averagingProj V) = 1 := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Matrix.trace, hne]

theorem trace_centeringProj_natSub (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix.trace (centeringProj V) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  by_cases hV : Nonempty V
  · have hpos : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hV
    rw [centeringProj_def, Matrix.trace_sub, Matrix.trace_one, @trace_averagingProj V _ hV,
      Nat.cast_sub hpos, Nat.cast_one]
  · have := not_nonempty_iff.mp hV; simp [Matrix.trace]

/-- Trace of `centeringProj V` on a nonempty finite set `V` equals $|V| - 1$. -/
theorem trace_centeringProj (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    Matrix.trace (centeringProj V) = (Fintype.card V : ℝ) - 1 := by
  rw [centeringProj_def, Matrix.trace_sub, Matrix.trace_one, trace_averagingProj]

/-- `averagingProj V *ᵥ p = 0` holds iff `p` is a zero-sum vector. -/
theorem averagingProj_mulVec_eq_zero_iff {V : Type*} [Fintype V] {p : V → ℝ} :
    averagingProj V *ᵥ p = 0 ↔ IsZeroSumVec p := by
  rw [averagingProj_def, Matrix.smul_mulVec, allOnesMatrix_mulVec, smul_smul, isZeroSumVec_iff]
  by_cases hV : Nonempty V
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero V _ hV)
    obtain ⟨i₀⟩ := hV
    exact ⟨fun h ↦ by simpa [hcard] using congr_fun h i₀, fun h ↦ by simp [h]⟩
  · have := not_nonempty_iff.mp hV
    exact ⟨fun _ ↦ by simp, fun _ ↦ Subsingleton.elim _ _⟩

/-- `centeringProj V *ᵥ p = p` holds iff `p` is a zero-sum vector. -/
theorem centeringProj_mulVec_eq_self_iff {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℝ} :
    centeringProj V *ᵥ p = p ↔ IsZeroSumVec p := by
  rw [centeringProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self,
    averagingProj_mulVec_eq_zero_iff]

theorem isZeroSumVec_centeringProj_mulVec {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    IsZeroSumVec (centeringProj V *ᵥ p) := by
  rw [← centeringProj_mulVec_eq_self_iff, Matrix.mulVec_mulVec, centeringProj_mul_self]

private lemma sum_centeringProj_col {V : Type*} [Fintype V] [DecidableEq V] (y : V) :
    ∑ x : V, centeringProj V x y = 0 := by
  by_cases hV : Nonempty V
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero V _ hV)
    simp [centeringProj_apply, Finset.sum_sub_distrib, hcard]
  · have := not_nonempty_iff.mp hV; simp

/-- Interaction contrast orthogonal projection $A_1 \otimes B_1$. -/
noncomputable def proj11 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : Matrix (V₁ × V₂) (V₁ × V₂) ℝ :=
  centeringProj V₁ ⊗ₖ centeringProj V₂

theorem proj11_def (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] :
    proj11 V₁ V₂ = centeringProj V₁ ⊗ₖ centeringProj V₂ := rfl

@[simp, grind =] theorem proj11_apply (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (x y : V₁ × V₂) :
    proj11 V₁ V₂ x y = centeringProj V₁ x.1 y.1 * centeringProj V₂ x.2 y.2 := rfl

/-- Left-contrast / right-average orthogonal projection $A_1 \otimes B_2$. -/
noncomputable def proj12 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] :
    Matrix (V₁ × V₂) (V₁ × V₂) ℝ :=
  centeringProj V₁ ⊗ₖ averagingProj V₂

theorem proj12_def (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] :
    proj12 V₁ V₂ = centeringProj V₁ ⊗ₖ averagingProj V₂ := rfl

@[simp, grind =] theorem proj12_apply (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (x y : V₁ × V₂) :
    proj12 V₁ V₂ x y = centeringProj V₁ x.1 y.1 * averagingProj V₂ x.2 y.2 := rfl

/-- Left-average / right-contrast orthogonal projection $A_2 \otimes B_1$. -/
noncomputable def proj21 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] [DecidableEq V₂] :
    Matrix (V₁ × V₂) (V₁ × V₂) ℝ :=
  averagingProj V₁ ⊗ₖ centeringProj V₂

theorem proj21_def (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] [DecidableEq V₂] :
    proj21 V₁ V₂ = averagingProj V₁ ⊗ₖ centeringProj V₂ := rfl

@[simp, grind =] theorem proj21_apply (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (x y : V₁ × V₂) :
    proj21 V₁ V₂ x y = averagingProj V₁ x.1 y.1 * centeringProj V₂ x.2 y.2 := rfl

/-- Grand-average orthogonal projection $A_2 \otimes B_2$. -/
noncomputable def proj22 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    Matrix (V₁ × V₂) (V₁ × V₂) ℝ :=
  averagingProj V₁ ⊗ₖ averagingProj V₂

theorem proj22_def (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    proj22 V₁ V₂ = averagingProj V₁ ⊗ₖ averagingProj V₂ := rfl

@[simp, grind =] theorem proj22_apply (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    (x y : V₁ × V₂) :
    proj22 V₁ V₂ x y = averagingProj V₁ x.1 y.1 * averagingProj V₂ x.2 y.2 := rfl

@[simp, grind =] theorem transpose_proj11 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : (proj11 V₁ V₂)ᵀ = proj11 V₁ V₂ := by
  rw [proj11_def, ← Matrix.kroneckerMap_transpose, transpose_centeringProj, transpose_centeringProj]

@[simp, grind =] theorem transpose_proj12 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] : (proj12 V₁ V₂)ᵀ = proj12 V₁ V₂ := by
  rw [proj12_def, ← Matrix.kroneckerMap_transpose, transpose_centeringProj, transpose_averagingProj]

@[simp, grind =] theorem transpose_proj21 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] : (proj21 V₁ V₂)ᵀ = proj21 V₁ V₂ := by
  rw [proj21_def, ← Matrix.kroneckerMap_transpose, transpose_averagingProj, transpose_centeringProj]

@[simp, grind =] theorem transpose_proj22 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    (proj22 V₁ V₂)ᵀ = proj22 V₁ V₂ := by
  rw [proj22_def, ← Matrix.kroneckerMap_transpose, transpose_averagingProj, transpose_averagingProj]

@[simp, grind =] theorem proj11_mul_self (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj11 V₁ V₂ * proj11 V₁ V₂ = proj11 V₁ V₂ := by
  rw [proj11_def, ← Matrix.mul_kronecker_mul, centeringProj_mul_self, centeringProj_mul_self]

@[simp, grind =] theorem proj12_mul_self (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] : proj12 V₁ V₂ * proj12 V₁ V₂ = proj12 V₁ V₂ := by
  rw [proj12_def, ← Matrix.mul_kronecker_mul, centeringProj_mul_self, averagingProj_mul_self]

@[simp, grind =] theorem proj21_mul_self (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] : proj21 V₁ V₂ * proj21 V₁ V₂ = proj21 V₁ V₂ := by
  rw [proj21_def, ← Matrix.mul_kronecker_mul, averagingProj_mul_self, centeringProj_mul_self]

@[simp, grind =] theorem proj22_mul_self (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    proj22 V₁ V₂ * proj22 V₁ V₂ = proj22 V₁ V₂ := by
  rw [proj22_def, ← Matrix.mul_kronecker_mul, averagingProj_mul_self, averagingProj_mul_self]

@[simp, grind =] theorem proj11_mul_proj12 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj11 V₁ V₂ * proj12 V₁ V₂ = 0 := by
  rw [proj11_def, proj12_def, ← Matrix.mul_kronecker_mul, centeringProj_mul_averagingProj,
    Matrix.kronecker_zero]

@[simp, grind =] theorem proj12_mul_proj11 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj12 V₁ V₂ * proj11 V₁ V₂ = 0 := by
  rw [proj12_def, proj11_def, ← Matrix.mul_kronecker_mul, averagingProj_mul_centeringProj,
    Matrix.kronecker_zero]

@[simp, grind =] theorem proj11_mul_proj21 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj11 V₁ V₂ * proj21 V₁ V₂ = 0 := by
  rw [proj11_def, proj21_def, ← Matrix.mul_kronecker_mul, centeringProj_mul_averagingProj,
    Matrix.zero_kronecker]

@[simp, grind =] theorem proj21_mul_proj11 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj21 V₁ V₂ * proj11 V₁ V₂ = 0 := by
  rw [proj21_def, proj11_def, ← Matrix.mul_kronecker_mul, averagingProj_mul_centeringProj,
    Matrix.zero_kronecker]

@[simp, grind =] theorem proj11_mul_proj22 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj11 V₁ V₂ * proj22 V₁ V₂ = 0 := by
  rw [proj11_def, proj22_def, ← Matrix.mul_kronecker_mul, centeringProj_mul_averagingProj,
    Matrix.zero_kronecker]

@[simp, grind =] theorem proj22_mul_proj11 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj22 V₁ V₂ * proj11 V₁ V₂ = 0 := by
  rw [proj22_def, proj11_def, ← Matrix.mul_kronecker_mul, averagingProj_mul_centeringProj,
    Matrix.zero_kronecker]

@[simp, grind =] theorem proj12_mul_proj21 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj12 V₁ V₂ * proj21 V₁ V₂ = 0 := by
  rw [proj12_def, proj21_def, ← Matrix.mul_kronecker_mul, centeringProj_mul_averagingProj,
    Matrix.zero_kronecker]

@[simp, grind =] theorem proj21_mul_proj12 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] : proj21 V₁ V₂ * proj12 V₁ V₂ = 0 := by
  rw [proj21_def, proj12_def, ← Matrix.mul_kronecker_mul, averagingProj_mul_centeringProj,
    Matrix.zero_kronecker]

@[simp, grind =] theorem proj12_mul_proj22 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] : proj12 V₁ V₂ * proj22 V₁ V₂ = 0 := by
  rw [proj12_def, proj22_def, ← Matrix.mul_kronecker_mul, centeringProj_mul_averagingProj,
    Matrix.zero_kronecker]

@[simp, grind =] theorem proj22_mul_proj12 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] : proj22 V₁ V₂ * proj12 V₁ V₂ = 0 := by
  rw [proj22_def, proj12_def, ← Matrix.mul_kronecker_mul, averagingProj_mul_centeringProj,
    Matrix.zero_kronecker]

@[simp, grind =] theorem proj21_mul_proj22 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] : proj21 V₁ V₂ * proj22 V₁ V₂ = 0 := by
  rw [proj21_def, proj22_def, ← Matrix.mul_kronecker_mul, centeringProj_mul_averagingProj,
    Matrix.kronecker_zero]

@[simp, grind =] theorem proj22_mul_proj21 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] : proj22 V₁ V₂ * proj21 V₁ V₂ = 0 := by
  rw [proj22_def, proj21_def, ← Matrix.mul_kronecker_mul, averagingProj_mul_centeringProj,
    Matrix.kronecker_zero]

/-- Resolution of the identity
$A_1 \otimes B_1 + A_1 \otimes B_2 + A_2 \otimes B_1 + A_2 \otimes B_2 = I_{V_1 \times V_2}$. -/
theorem sum_kronecker_projs_eq_one (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    proj11 V₁ V₂ + proj12 V₁ V₂ + proj21 V₁ V₂ + proj22 V₁ V₂ = 1 := by
  calc proj11 V₁ V₂ + proj12 V₁ V₂ + proj21 V₁ V₂ + proj22 V₁ V₂
      = (centeringProj V₁ + averagingProj V₁) ⊗ₖ (centeringProj V₂ + averagingProj V₂) := by
        rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add,
          proj11_def, proj12_def, proj21_def, proj22_def, add_assoc, add_assoc]
    _ = 1 := by simp

theorem trace_proj11_natSub (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    Matrix.trace (proj11 V₁ V₂) =
      (((Fintype.card V₁ - 1) * (Fintype.card V₂ - 1) : ℕ) : ℝ) := by
  rw [proj11_def, Matrix.trace_kronecker, trace_centeringProj_natSub, trace_centeringProj_natSub,
    Nat.cast_mul]

theorem trace_proj22 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂] :
    Matrix.trace (proj22 V₁ V₂) = 1 := by
  rw [proj22_def, Matrix.trace_kronecker, trace_averagingProj, trace_averagingProj, mul_one]

/-- Every output of `proj11 V₁ V₂` satisfies `IsInteractionEffectVec`. -/
theorem isInteractionEffectVec_proj11_mulVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (τ : V₁ × V₂ → ℝ) :
    IsInteractionEffectVec (proj11 V₁ V₂ *ᵥ τ) := by
  rw [isInteractionEffectVec_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, proj11_apply]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have : ∑ x : V₂, centeringProj V₁ i i' * centeringProj V₂ x j' * τ (i', j') =
        centeringProj V₁ i i' * τ (i', j') * ∑ x : V₂, centeringProj V₂ x j' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, sum_centeringProj_col j', mul_zero]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, proj11_apply]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have : ∑ x : V₁, centeringProj V₁ x i' * centeringProj V₂ j j' * τ (i', j') =
        centeringProj V₂ j j' * τ (i', j') * ∑ x : V₁, centeringProj V₁ x i' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, sum_centeringProj_col i', mul_zero]

/-- `proj11 V₁ V₂ *ᵥ τ = τ` holds iff `τ` satisfies `IsInteractionEffectVec τ`. -/
theorem proj11_mulVec_eq_self_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {τ : V₁ × V₂ → ℝ} :
    proj11 V₁ V₂ *ᵥ τ = τ ↔ IsInteractionEffectVec τ := by
  refine ⟨fun h ↦ h ▸ isInteractionEffectVec_proj11_mulVec τ, fun hτ ↦ ?_⟩
  rw [isInteractionEffectVec_iff] at hτ
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, proj11_apply]
  have hinner : ∀ i' : V₁,
      ∑ j' : V₂, centeringProj V₁ i i' * centeringProj V₂ j j' * τ (i', j') =
        centeringProj V₁ i i' * τ (i', j) := fun i' ↦ by
    have hj : ∑ j' : V₂, centeringProj V₂ j j' * τ (i', j') = τ (i', j) := by
      simp [centeringProj_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hτ.1 i']
    calc ∑ j' : V₂, centeringProj V₁ i i' * centeringProj V₂ j j' * τ (i', j')
        = centeringProj V₁ i i' * ∑ j' : V₂, centeringProj V₂ j j' * τ (i', j') := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = centeringProj V₁ i i' * τ (i', j) := by rw [hj]
  simp_rw [hinner]
  simp [centeringProj_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hτ.2 j]

theorem range_mulVecLin_proj11 (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] :
    LinearMap.range (Matrix.mulVecLin (proj11 V₁ V₂)) = interactionSubspace V₁ V₂ := by
  ext τ; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, mem_interactionSubspace_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ isInteractionEffectVec_proj11_mulVec v,
    fun hτ ↦ ⟨τ, proj11_mulVec_eq_self_iff.mpr hτ⟩⟩

/-- Dimension of `interactionSubspace V₁ V₂` equals $(|V_1| - 1)(|V_2| - 1)$. -/
theorem finrank_interactionSubspace (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    Module.finrank ℝ (interactionSubspace V₁ V₂) =
      (Fintype.card V₁ - 1) * (Fintype.card V₂ - 1) := by
  classical
  have hH : (proj11 V₁ V₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_proj11]
  have heig : ∀ p : V₁ × V₂, hH.eigenvalues p = 0 ∨ hH.eigenvalues p = 1 := fun p ↦ by
    have hv := hH.mulVec_eigenvectorBasis p
    have hv_ne : (⇑(hH.eigenvectorBasis p) : V₁ × V₂ → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero p)
    have h2 : (proj11 V₁ V₂ * proj11 V₁ V₂) *ᵥ ⇑(hH.eigenvectorBasis p) =
        (hH.eigenvalues p * hH.eigenvalues p) • ⇑(hH.eigenvectorBasis p) := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [proj11_mul_self, hv] at h2
    have hsub : (hH.eigenvalues p * (hH.eigenvalues p - 1)) •
        (⇑(hH.eigenvectorBasis p) : V₁ × V₂ → ℝ) = 0 := by
      have : hH.eigenvalues p * (hH.eigenvalues p - 1) =
          hH.eigenvalues p * hH.eigenvalues p - hH.eigenvalues p := by ring
      rw [this, sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp hsub with hsq | h0
    · exact (mul_eq_zero.mp hsq).imp id sub_eq_zero.mp
    · exact False.elim (hv_ne h0)
  have htr : Matrix.trace (proj11 V₁ V₂) = ((proj11 V₁ V₂).rank : ℝ) := by
    rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases heig p with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [trace_proj11_natSub, Matrix.rank, range_mulVecLin_proj11] at htr
  exact Nat.cast_inj.mp htr.symm

end ContrastsAndProjections

/-! ### 2. Moore--Penrose Pseudoinverse, Estimability, Gauss--Markov Variance, and Theorem 3.3 -/

section PseudoinverseAndVarianceBalance

/-- Every real symmetric matrix on a finite index type is Moore--Penrose invertible. -/
theorem isMoorePenroseInvertible_of_isSymm {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℝ} (hM : M.IsSymm) : StarRing.IsMoorePenroseInvertible M := by
  classical
  have hH : M.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let d := hH.eigenvalues
  let D : Matrix κ κ ℝ := Matrix.diagonal d
  let Dinv : Matrix κ κ ℝ := Matrix.diagonal fun i ↦ (d i)⁻¹
  have hD_mp : StarRing.IsMoorePenroseInverse D Dinv := by
    have h1 : ∀ x : ℝ, x * x⁻¹ * x = x := fun x ↦ by by_cases hx : x = 0 <;> simp [hx]
    have h2 : ∀ x : ℝ, x⁻¹ * x * x⁻¹ = x⁻¹ := fun x ↦ by by_cases hx : x = 0 <;> simp [hx]
    rw [StarRing.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [D, Dinv, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [h1]
      · simp [Matrix.diagonal_apply_ne _ hij]
    · simp only [D, Dinv, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [h2]
      · simp [Matrix.diagonal_apply_ne _ hij]
    · simp [D, Dinv, Matrix.star_eq_conjTranspose, Matrix.diagonal_mul_diagonal]
    · simp [D, Dinv, Matrix.star_eq_conjTranspose, Matrix.diagonal_mul_diagonal]
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix κ κ ℝ) hH.eigenvectorUnitary
  have hM_eq : M = Φ D := by simpa [Φ, D] using hH.spectral_theorem
  rw [hM_eq]; rw [StarRing.isMoorePenroseInverse_iff] at hD_mp
  refine ⟨Φ Dinv, StarRing.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← map_mul, ← map_mul, hD_mp.1]
  · rw [← map_mul, ← map_mul, hD_mp.2.1]
  · rw [← map_mul, ← map_star, hD_mp.2.2.1]
  · rw [← map_mul, ← map_star, hD_mp.2.2.2]

/-- Every Gram information matrix $X^T X$ is Moore--Penrose invertible. -/
theorem isMoorePenroseInvertible_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : StarRing.IsMoorePenroseInvertible (Xᵀ * X) :=
  isMoorePenroseInvertible_of_isSymm
    (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])

/-- Moore--Penrose generalized inverse $(X^T X)^-$ of the information matrix $X^T X$. -/
noncomputable def infoPseudoinverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  StarRing.moorePenroseInverse (Xᵀ * X)

theorem infoPseudoinverse_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : infoPseudoinverse X = StarRing.moorePenroseInverse (Xᵀ * X) := rfl

theorem isMoorePenroseInverse_infoPseudoinverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) :
    StarRing.IsMoorePenroseInverse (Xᵀ * X) (infoPseudoinverse X) :=
  (isMoorePenroseInvertible_gram X).isMoorePenroseInverse_moorePenroseInverse

@[simp, grind =] theorem infoPseudoinverse_zero (ι κ : Type*) [Fintype ι] [Fintype κ] :
    infoPseudoinverse (0 : Matrix ι κ ℝ) = 0 := by
  have h0 : StarRing.IsMoorePenroseInverse
      ((0 : Matrix ι κ ℝ)ᵀ * (0 : Matrix ι κ ℝ)) (0 : Matrix κ κ ℝ) := by
    simp [StarRing.isMoorePenroseInverse_iff]
  exact h0.eq_moorePenroseInverse.symm

@[simp, grind =] theorem transpose_infoPseudoinverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) :
    (infoPseudoinverse X)ᵀ = infoPseudoinverse X := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp (isMoorePenroseInverse_infoPseudoinverse X)
  have hG : star (Xᵀ * X) = Xᵀ * X := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hstar : StarRing.IsMoorePenroseInverse (Xᵀ * X) (star (infoPseudoinverse X)) := by
    rw [StarRing.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [star_mul, hG, mul_assoc] using congrArg star hmp.1
    · simpa only [star_mul, hG, mul_assoc] using congrArg star hmp.2.1
    · rw [star_mul, star_star, hG, ← hmp.2.2.2, star_mul, hG]
    · rw [star_mul, star_star, hG, ← hmp.2.2.1, star_mul, hG]
  have heq := hstar.unique (isMoorePenroseInverse_infoPseudoinverse X)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using heq

theorem gram_mul_infoPseudoinverse_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) :
    (Xᵀ * X) * infoPseudoinverse X = infoPseudoinverse X * (Xᵀ * X) := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp (isMoorePenroseInverse_infoPseudoinverse X)
  have h4 : (infoPseudoinverse X * (Xᵀ * X))ᵀ = infoPseudoinverse X * (Xᵀ * X) := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hmp.2.2.2
  calc (Xᵀ * X) * infoPseudoinverse X
      = (Xᵀ * X)ᵀ * (infoPseudoinverse X)ᵀ := by simp
    _ = (infoPseudoinverse X * (Xᵀ * X))ᵀ := (Matrix.transpose_mul _ _).symm
    _ = infoPseudoinverse X * (Xᵀ * X) := h4

/-- Any symmetric matrix commuting with $X^T X$ also commutes with `infoPseudoinverse X`. -/
theorem commute_infoPseudoinverse_of_commute {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) {P : Matrix κ κ ℝ} (hPsym : Pᵀ = P)
    (hcomm : P * (Xᵀ * X) = (Xᵀ * X) * P) :
    P * infoPseudoinverse X = infoPseudoinverse X * P := by
  classical
  have hmp := StarRing.isMoorePenroseInverse_iff.mp (isMoorePenroseInverse_infoPseudoinverse X)
  set G := Xᵀ * X
  set Gp := infoPseudoinverse X
  set E := G * Gp
  have hEG : E * G = G := hmp.1
  have hGpGGp : Gp * G * Gp = Gp := hmp.2.1
  have hcommG : E = Gp * G := gram_mul_infoPseudoinverse_comm X
  have hEGp : E * Gp = Gp := by rw [hcommG, hGpGGp]
  have hEsym : Eᵀ = E := by
    have h3 : star (G * Gp) = G * Gp := hmp.2.2.1
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h3
  have h1 : (1 - E) * P * E = 0 := by
    calc (1 - E) * P * E = (1 - E) * (P * G) * Gp := by simp only [E, mul_assoc]
      _ = ((1 - E) * G) * P * Gp := by rw [hcomm]; simp only [mul_assoc]
      _ = 0 := by rw [sub_mul, one_mul, hEG, sub_self, zero_mul, zero_mul]
  have hPE : P * E = E * P * E := by
    have := sub_eq_zero.mp (by simpa [sub_mul, one_mul, mul_assoc] using h1)
    simpa [mul_assoc] using this
  have hEP : E * P = P * E := by
    calc E * P = Eᵀ * Pᵀ := by rw [hEsym, hPsym]
      _ = (P * E)ᵀ := (Matrix.transpose_mul P E).symm
      _ = (E * P * E)ᵀ := by rw [← hPE]
      _ = Eᵀ * (Pᵀ * Eᵀ) := by rw [Matrix.transpose_mul (E * P) E, Matrix.transpose_mul E P]
      _ = P * E := by rw [hEsym, hPsym, ← mul_assoc, hPE]
  have hGZ : G * (P * Gp - Gp * P) = 0 := by
    calc G * (P * Gp - Gp * P) = (G * P) * Gp - (G * Gp) * P := by
          rw [mul_sub, mul_assoc, mul_assoc]
      _ = P * E - E * P := by rw [← hcomm, mul_assoc]
      _ = 0 := sub_eq_zero.mpr hEP.symm
  have hEZ : Gp * (G * (P * Gp - Gp * P)) = 0 := by rw [hGZ, mul_zero]
  have hlhs : Gp * (G * (P * Gp - Gp * P)) = P * Gp - Gp * P := by
    calc Gp * (G * (P * Gp - Gp * P))
        = ((Gp * G) * P) * Gp - (Gp * G * Gp) * P := by
          rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      _ = P * (E * Gp) - Gp * P := by rw [hGpGGp, ← hcommG, hEP, mul_assoc]
      _ = P * Gp - Gp * P := by rw [hEGp]
  exact sub_eq_zero.mp (hlhs ▸ hEZ)

private lemma mulVec_eq_zero_of_gram_mulVec_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) {v : κ → ℝ} (hv : (Xᵀ * X) *ᵥ v = 0) : X *ᵥ v = 0 := by
  apply dotProduct_self_eq_zero_iff.mp
  rw [← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hv, zero_dotProduct]

/-- Fundamental cancellation identity $(X^T X)(X^T X)^- X^T = X^T$. -/
theorem gram_mul_infoPseudoinverse_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) :
    (Xᵀ * X) * infoPseudoinverse X * Xᵀ = Xᵀ := by
  classical
  have hmp := StarRing.isMoorePenroseInverse_iff.mp (isMoorePenroseInverse_infoPseudoinverse X)
  let M : Matrix κ κ ℝ := infoPseudoinverse X * (Xᵀ * X) - 1
  have hker : X * M = 0 := by
    ext r c
    have hg : (Xᵀ * X) *ᵥ (M *ᵥ Pi.single c 1) = 0 := by
      rw [Matrix.mulVec_mulVec]
      have hZM : (Xᵀ * X) * M = 0 := by
        dsimp [M]; rw [mul_sub, mul_one, ← Matrix.mul_assoc, hmp.1, sub_self]
      rw [hZM, Matrix.zero_mulVec]
    have hx := congr_fun (mulVec_eq_zero_of_gram_mulVec_eq_zero X hg) r
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hx
  have hX : X * (infoPseudoinverse X * (Xᵀ * X)) = X := by
    apply sub_eq_zero.mp
    rwa [Matrix.mul_sub, Matrix.mul_one] at hker
  have htr := congrArg Matrix.transpose hX
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, transpose_infoPseudoinverse] at htr
  exact htr

/-- A linear parametric function $c^T \boldsymbol{\tau}$ is *estimable* under `X` if `c` lies in
the row space of `X` ($c = X^T a$ for some linear estimator weight vector $a : \iota \to
\mathbb{R}$). -/
def IsEstimable {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) (c : κ → ℝ) : Prop :=
  ∃ a : ι → ℝ, Xᵀ *ᵥ a = c

theorem isEstimable_def {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) (c : κ → ℝ) :
    IsEstimable X c = ∃ a : ι → ℝ, Xᵀ *ᵥ a = c := rfl

@[simp, grind =] theorem isEstimable_iff {ι κ : Type*} [Fintype ι]
    {X : Matrix ι κ ℝ} {c : κ → ℝ} : IsEstimable X c ↔ ∃ a : ι → ℝ, Xᵀ *ᵥ a = c := Iff.rfl

/-- The zero contrast is always estimable. -/
theorem isEstimable_zero {ι κ : Type*} [Fintype ι]
    (X : Matrix ι κ ℝ) : IsEstimable X 0 := ⟨0, Matrix.mulVec_zero _⟩

theorem IsEstimable.smul {ι κ : Type*} [Fintype ι] {X : Matrix ι κ ℝ} {c : κ → ℝ}
    (h : IsEstimable X c) (r : ℝ) : IsEstimable X (r • c) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨r • a, Matrix.mulVec_smul _ _ _⟩

/-- `IsEstimable X c` holds iff `c` lies in the column/row space of $X^T X$. -/
theorem isEstimable_iff_exists_gram_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {c : κ → ℝ} :
    IsEstimable X c ↔ ∃ v : κ → ℝ, (Xᵀ * X) *ᵥ v = c := by
  classical
  refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨X *ᵥ v, by rwa [Matrix.mulVec_mulVec]⟩⟩
  rintro ⟨a, rfl⟩
  refine ⟨infoPseudoinverse X *ᵥ (Xᵀ *ᵥ a), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, gram_mul_infoPseudoinverse_mul_transpose]

/-- When $X^T X$ leaves `interactionSubspace V₁ V₂` invariant, unconstrained estimability
`IsEstimable X c` for `c ∈ interactionSubspace V₁ V₂` is equivalent to constrained unbiasedness
over all $\tau \in \mathrm{interactionSubspace}\ V_1\ V_2$. -/
theorem isEstimable_iff_constrained_unbiased {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] {X : Matrix ι (V₁ × V₂) ℝ}
    (hinv : ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ * X) *ᵥ τ ∈ interactionSubspace V₁ V₂)
    {c : V₁ × V₂ → ℝ} (hc : c ∈ interactionSubspace V₁ V₂) :
    IsEstimable X c ↔ ∃ a : ι → ℝ, ∀ τ ∈ interactionSubspace V₁ V₂, (Xᵀ *ᵥ a) ⬝ᵥ τ = c ⬝ᵥ τ := by
  classical
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun τ _ ↦ by rw [ha]⟩, ?_⟩
  rintro ⟨a, ha⟩
  have hPc : proj11 V₁ V₂ *ᵥ c = c := proj11_mulVec_eq_self_iff.mpr hc
  have hPGP : proj11 V₁ V₂ * (Xᵀ * X) * proj11 V₁ V₂ = (Xᵀ * X) * proj11 V₁ V₂ := by
    ext p q
    have hcol := congr_fun (proj11_mulVec_eq_self_iff.mpr
      (hinv (proj11 V₁ V₂ *ᵥ Pi.single q 1) (isInteractionEffectVec_proj11_mulVec _))) p
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hcol
  have hcomm : proj11 V₁ V₂ * (Xᵀ * X) = (Xᵀ * X) * proj11 V₁ V₂ := by
    have hsymG : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc proj11 V₁ V₂ * (Xᵀ * X)
        = (proj11 V₁ V₂)ᵀ * (Xᵀ * X)ᵀ := by rw [transpose_proj11, hsymG]
      _ = ((Xᵀ * X) * proj11 V₁ V₂)ᵀ := (Matrix.transpose_mul (Xᵀ * X) (proj11 V₁ V₂)).symm
      _ = (proj11 V₁ V₂ * (Xᵀ * X) * proj11 V₁ V₂)ᵀ := by rw [hPGP]
      _ = (proj11 V₁ V₂)ᵀ * ((Xᵀ * X)ᵀ * (proj11 V₁ V₂)ᵀ) := by
          rw [Matrix.transpose_mul (proj11 V₁ V₂ * (Xᵀ * X)) (proj11 V₁ V₂),
            Matrix.transpose_mul (proj11 V₁ V₂) (Xᵀ * X)]
      _ = (Xᵀ * X) * proj11 V₁ V₂ := by rw [transpose_proj11, hsymG, ← mul_assoc, hPGP]
  have hPa : proj11 V₁ V₂ *ᵥ (Xᵀ *ᵥ a) = c := by
    ext p
    have hw := ha (proj11 V₁ V₂ *ᵥ Pi.single p 1) (isInteractionEffectVec_proj11_mulVec _)
    have hlhs : (Xᵀ *ᵥ a) ⬝ᵥ (proj11 V₁ V₂ *ᵥ Pi.single p 1) =
        (proj11 V₁ V₂ *ᵥ (Xᵀ *ᵥ a)) p := by
      rw [dotProduct_symm_mulVec (transpose_proj11 V₁ V₂), dotProduct_single, mul_one]
    have hrhs : c ⬝ᵥ (proj11 V₁ V₂ *ᵥ Pi.single p 1) = c p := by
      rw [dotProduct_symm_mulVec (transpose_proj11 V₁ V₂), hPc, dotProduct_single, mul_one]
    exact hlhs.symm.trans (hw.trans hrhs)
  obtain ⟨v, hv⟩ := (isEstimable_iff_exists_gram_mulVec (X := X)).mp ⟨a, rfl⟩
  rw [← hv, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec] at hPa
  exact isEstimable_iff_exists_gram_mulVec.mpr ⟨proj11 V₁ V₂ *ᵥ v, hPa⟩

private lemma isEstimable_elemContrastVec_of_basic {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ}
    (hbasic : ∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c)
    {i j : V₁} (hij : i ≠ j) {i' j' : V₂} (hi'j' : i' ≠ j') :
    IsEstimable X (elemContrastVec i j i' j') := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  let p : V₁ → ℝ := s • elemDiffVec i j
  let q : V₂ → ℝ := s • elemDiffVec i' j'
  have hs2 : s * s = 2⁻¹ := by dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hp1 : p ⬝ᵥ p = 1 := by
    dsimp [p]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      elemDiffVec_dotProduct_self_of_ne hij, ← mul_assoc, hs2]; norm_num
  have hq1 : q ⬝ᵥ q = 1 := by
    dsimp [q]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      elemDiffVec_dotProduct_self_of_ne hi'j', ← mul_assoc, hs2]; norm_num
  have hbc : IsBasicContrastVec (vecKronecker p q) :=
    ⟨p, q, (isZeroSumVec_elemDiffVec i j).smul s, hp1,
      (isZeroSumVec_elemDiffVec i' j').smul s, hq1, rfl⟩
  have heq : elemContrastVec i j i' j' = (2 : ℝ) • vecKronecker p q := by
    dsimp [p, q]
    rw [vecKronecker_smul_left, vecKronecker_smul_right, smul_smul, smul_smul, mul_assoc, hs2,
      ← elemContrastVec_def]
    norm_num
  rw [heq]; exact (hbasic _ hbc).smul 2

/-- Equivalence across all contrast estimability formulations (full interaction subspace, basic
contrasts, and elementary contrasts) for any real matrix $X$. -/
theorem forall_interactionSubspace_isEstimable_iff {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) :
    ((∀ c ∈ interactionSubspace V₁ V₂, IsEstimable X c) ↔
        (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c)) ∧
      ((∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) ↔
        ∀ i j : V₁, i ≠ j → ∀ i' j' : V₂, i' ≠ j' → IsEstimable X (elemContrastVec i j i' j')) := by
  have hspan : (∀ i j : V₁, i ≠ j → ∀ i' j' : V₂, i' ≠ j' →
        IsEstimable X (elemContrastVec i j i' j')) →
      ∀ c ∈ interactionSubspace V₁ V₂, IsEstimable X c := fun helem ↦ by
    let S : Submodule ℝ (V₁ × V₂ → ℝ) := LinearMap.range (Matrix.mulVecLin Xᵀ)
    have hle : interactionSubspace V₁ V₂ ≤ S := by
      rw [interactionSubspace_eq_span_elemContrastVec, Submodule.span_le]
      rintro _ ⟨i, j, i', j', rfl⟩
      by_cases hij : i = j
      · subst hij; simp [elemContrastVec_def, S]
      · by_cases hi'j' : i' = j'
        · subst hi'j'; simp [elemContrastVec_def, S]
        · exact helem i j hij i' j' hi'j'
    exact fun c hc ↦ hle hc
  exact ⟨⟨fun hall c hc ↦ hall c hc.mem_interactionSubspace_and_norm.1,
      fun hb ↦ hspan (fun _ _ hij _ _ hi'j' ↦ isEstimable_elemContrastVec_of_basic hb hij hi'j')⟩,
    ⟨fun hb _ _ hij _ _ hi'j' ↦ isEstimable_elemContrastVec_of_basic hb hij hi'j',
      fun helem c hc ↦ hspan helem c hc.mem_interactionSubspace_and_norm.1⟩⟩

/-- Dimensionless Gauss--Markov variance factor $c^T (X^T X)^- c$ of a contrast `c`. -/
noncomputable def contrastVarianceFactor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (c : κ → ℝ) : ℝ :=
  c ⬝ᵥ (infoPseudoinverse X *ᵥ c)

theorem contrastVarianceFactor_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (c : κ → ℝ) :
    contrastVarianceFactor X c = c ⬝ᵥ (infoPseudoinverse X *ᵥ c) := rfl

@[simp, grind =] theorem contrastVarianceFactor_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : contrastVarianceFactor X 0 = 0 := by
  simp [contrastVarianceFactor_def]

/-- Variance $\mathrm{Var}(c^T \hat{\boldsymbol{\tau}}) = c^T (X^T X)^- c \, \sigma^2$ of the
least-squares estimator of $c^T \boldsymbol{\tau}$ under homoscedastic error variance $\sigma^2$. -/
noncomputable def contrastEstimatorVariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (σ : ℝ) (c : κ → ℝ) : ℝ :=
  contrastVarianceFactor X c * σ ^ 2

theorem contrastEstimatorVariance_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (σ : ℝ) (c : κ → ℝ) :
    contrastEstimatorVariance X σ c = contrastVarianceFactor X c * σ ^ 2 := rfl

@[simp, grind =] theorem contrastEstimatorVariance_zero_sigma {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (c : κ → ℝ) :
    contrastEstimatorVariance X 0 c = 0 := by simp [contrastEstimatorVariance_def]

@[simp, grind =] theorem contrastEstimatorVariance_zero_contrast {ι κ : Type*} [Fintype ι]
    [Fintype κ] (X : Matrix ι κ ℝ) (σ : ℝ) :
    contrastEstimatorVariance X σ 0 = 0 := by simp [contrastEstimatorVariance_def]

/-- Gauss--Markov theorem (BLUE optimality): for every estimable contrast `c`, the least-squares
weight vector $\hat{a} = X (X^T X)^- c$ satisfies $X^T \hat{a} = c$, achieves variance
$\sigma^2 (\hat{a}^T \hat{a}) = \mathrm{contrastEstimatorVariance}\ X\ \sigma\ c$, and minimizes
$\sigma^2 (a^T a)$ among all unbiased linear estimators $X^T a = c$. -/
theorem gauss_markov_contrastEstimatorVariance {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Matrix ι κ ℝ} {c : κ → ℝ} (hc : IsEstimable X c) (σ : ℝ) :
    let aHat : ι → ℝ := X *ᵥ (infoPseudoinverse X *ᵥ c)
    Xᵀ *ᵥ aHat = c ∧
      σ ^ 2 * (aHat ⬝ᵥ aHat) = contrastEstimatorVariance X σ c ∧
      ∀ a : ι → ℝ, Xᵀ *ᵥ a = c → contrastEstimatorVariance X σ c ≤ σ ^ 2 * (a ⬝ᵥ a) := by
  intro aHat
  obtain ⟨a₀, ha₀⟩ := hc
  have hmp := StarRing.isMoorePenroseInverse_iff.mp (isMoorePenroseInverse_infoPseudoinverse X)
  have hunb : Xᵀ *ᵥ aHat = c := by
    dsimp [aHat]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← ha₀, Matrix.mulVec_mulVec,
      gram_mul_infoPseudoinverse_mul_transpose]
  have hnorm : aHat ⬝ᵥ aHat = contrastVarianceFactor X c := by
    dsimp [aHat]
    rw [← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      dotProduct_symm_mulVec (transpose_infoPseudoinverse X), Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hmp.2.1, dotProduct_comm, contrastVarianceFactor_def]
  refine ⟨hunb, by rw [hnorm, contrastEstimatorVariance_def, mul_comm], fun a ha ↦ ?_⟩
  have horth : aHat ⬝ᵥ (a - aHat) = 0 := by
    dsimp [aHat]
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, Matrix.mulVec_sub, ha, hunb, sub_self,
      zero_dotProduct]
  have hle : aHat ⬝ᵥ aHat ≤ a ⬝ᵥ a := by
    have hsplit : a = aHat + (a - aHat) := (add_sub_cancel aHat a).symm
    have hexpand : a ⬝ᵥ a = aHat ⬝ᵥ aHat + (a - aHat) ⬝ᵥ (a - aHat) := by
      conv_lhs => rw [hsplit]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (a - aHat) aHat, horth]
      ring
    linarith [dotProduct_self_nonneg (a - aHat)]
  rw [contrastEstimatorVariance_def, ← hnorm, mul_comm]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg σ)

/-- Eigenvector variance formula: if `u` is a unit-norm eigenvector of $X^T X$ with nonzero
eigenvalue $\theta$, then $(X^T X)^- u = \theta^{-1} u$, `contrastVarianceFactor X u = 1 / θ`, and
`contrastEstimatorVariance X σ u = (1 / θ) * σ ^ 2`. -/
theorem contrastEstimatorVariance_of_eigenvector {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) {u : κ → ℝ} {θ : ℝ}
    (heig : (Xᵀ * X) *ᵥ u = θ • u) (hu : u ⬝ᵥ u = 1) (hθ : θ ≠ 0) (σ : ℝ) :
    infoPseudoinverse X *ᵥ u = θ⁻¹ • u ∧
      contrastVarianceFactor X u = 1 / θ ∧
      contrastEstimatorVariance X σ u = (1 / θ) * σ ^ 2 := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp (isMoorePenroseInverse_infoPseudoinverse X)
  have hu_eq : u = θ⁻¹ • ((Xᵀ * X) *ᵥ u) := by
    rw [heig, smul_smul, inv_mul_cancel₀ hθ, one_smul]
  have hE : ((Xᵀ * X) * infoPseudoinverse X) *ᵥ u = u := by
    conv_lhs => rw [hu_eq]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmp.1, ← hu_eq]
  have hinv_u : infoPseudoinverse X *ᵥ u = θ⁻¹ • u := by
    have h1 : θ • (infoPseudoinverse X *ᵥ u) = u := by
      rw [← Matrix.mulVec_smul, ← heig, Matrix.mulVec_mulVec, ← gram_mul_infoPseudoinverse_comm, hE]
    calc infoPseudoinverse X *ᵥ u = (θ⁻¹ * θ) • (infoPseudoinverse X *ᵥ u) := by
          rw [inv_mul_cancel₀ hθ, one_smul]
      _ = θ⁻¹ • u := by rw [mul_smul, h1]
  have hvf : contrastVarianceFactor X u = 1 / θ := by
    rw [contrastVarianceFactor_def, hinv_u, dotProduct_smul, hu, smul_eq_mul, mul_one, one_div]
  exact ⟨hinv_u, hvf, by rw [contrastEstimatorVariance_def, hvf]⟩

/-- A design matrix $X \in \mathbb{R}^{\iota \times (V_1 \times V_2)}$ is *variance balanced* if
every basic contrast is estimable under $X$ and there exists a positive constant $0 < \alpha$ such
that every basic contrast $\boldsymbol{p} \otimes \boldsymbol{q}$ has estimator variance
$\frac{1}{\alpha}\sigma^2$. -/
def IsVarianceBalanced {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) : Prop :=
  (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) ∧
    ∃ α : ℝ, 0 < α ∧ ∀ (p : V₁ → ℝ) (q : V₂ → ℝ),
      IsZeroSumVec p → p ⬝ᵥ p = 1 → IsZeroSumVec q → q ⬝ᵥ q = 1 →
        ∀ σ : ℝ, contrastEstimatorVariance X σ (vecKronecker p q) = (1 / α) * σ ^ 2

theorem isVarianceBalanced_def {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂] [Fintype ι]
    (X : Matrix ι (V₁ × V₂) ℝ) :
    IsVarianceBalanced X =
      ((∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) ∧
        ∃ α : ℝ, 0 < α ∧ ∀ (p : V₁ → ℝ) (q : V₂ → ℝ),
          IsZeroSumVec p → p ⬝ᵥ p = 1 → IsZeroSumVec q → q ⬝ᵥ q = 1 →
            ∀ σ : ℝ, contrastEstimatorVariance X σ (vecKronecker p q) = (1 / α) * σ ^ 2) := rfl

@[simp, grind =] theorem isVarianceBalanced_iff {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] {X : Matrix ι (V₁ × V₂) ℝ} :
    IsVarianceBalanced X ↔
      (∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) ∧
        ∃ α : ℝ, 0 < α ∧ ∀ (p : V₁ → ℝ) (q : V₂ → ℝ),
          IsZeroSumVec p → p ⬝ᵥ p = 1 → IsZeroSumVec q → q ⬝ᵥ q = 1 →
            ∀ σ : ℝ, contrastEstimatorVariance X σ (vecKronecker p q) = (1 / α) * σ ^ 2 :=
  Iff.rfl

/-- A design matrix under which some basic contrast fails to be estimable cannot be variance
balanced. -/
theorem not_isVarianceBalanced_of_not_estimable {V₁ V₂ ι : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype ι] {X : Matrix ι (V₁ × V₂) ℝ}
    (h : ∃ c : V₁ × V₂ → ℝ, IsBasicContrastVec c ∧ ¬ IsEstimable X c) :
    ¬ IsVarianceBalanced X := by
  rintro ⟨hest, _⟩
  obtain ⟨c, hc, hne⟩ := h
  exact hne (hest c hc)

/-- Interaction contrast eigenvalue $\alpha = \mu - \lambda_{12} - \lambda_{21} + \lambda_{22}$. -/
def sbbdAlpha (Λ : SBBDParams) : ℝ := (Λ.mu : ℝ) - Λ.lam12 - Λ.lam21 + Λ.lam22

theorem sbbdAlpha_def (Λ : SBBDParams) :
    sbbdAlpha Λ = (Λ.mu : ℝ) - Λ.lam12 - Λ.lam21 + Λ.lam22 := rfl

@[simp, grind =] theorem sbbdAlpha_mk (mu lam12 lam21 lam22 : ℕ) :
    sbbdAlpha ⟨mu, lam12, lam21, lam22⟩ = (mu : ℝ) - lam12 - lam21 + lam22 := rfl

/-- Left-contrast / right-average eigenvalue
$\beta = \alpha + (\lambda_{12} - \lambda_{22}) v_2$. -/
def sbbdBeta (v₂ : ℕ) (Λ : SBBDParams) : ℝ := sbbdAlpha Λ + ((Λ.lam12 : ℝ) - Λ.lam22) * v₂

theorem sbbdBeta_def (v₂ : ℕ) (Λ : SBBDParams) :
    sbbdBeta v₂ Λ = sbbdAlpha Λ + ((Λ.lam12 : ℝ) - Λ.lam22) * v₂ := rfl

@[simp, grind =] theorem sbbdBeta_mk (v₂ mu lam12 lam21 lam22 : ℕ) :
    sbbdBeta v₂ ⟨mu, lam12, lam21, lam22⟩ =
      ((mu : ℝ) - lam12 - lam21 + lam22) + ((lam12 : ℝ) - lam22) * v₂ := rfl

/-- Left-average / right-contrast eigenvalue
$\gamma = \mu - \lambda_{12} + (\lambda_{21} - \lambda_{22})(v_1 - 1)$. -/
def sbbdGamma (v₁ : ℕ) (Λ : SBBDParams) : ℝ :=
  (Λ.mu : ℝ) - Λ.lam12 + ((Λ.lam21 : ℝ) - Λ.lam22) * ((v₁ : ℝ) - 1)

theorem sbbdGamma_def (v₁ : ℕ) (Λ : SBBDParams) :
    sbbdGamma v₁ Λ = (Λ.mu : ℝ) - Λ.lam12 + ((Λ.lam21 : ℝ) - Λ.lam22) * ((v₁ : ℝ) - 1) := rfl

@[simp, grind =] theorem sbbdGamma_mk (v₁ mu lam12 lam21 lam22 : ℕ) :
    sbbdGamma v₁ ⟨mu, lam12, lam21, lam22⟩ =
      (mu : ℝ) - lam12 + ((lam21 : ℝ) - lam22) * ((v₁ : ℝ) - 1) := rfl

/-- Grand-average eigenvalue
$\delta = \mu + \lambda_{12} v_2 - \lambda_{12} + (v_1 - 1)(\lambda_{21} - \lambda_{22} +
\lambda_{22} v_2)$. -/
def sbbdDelta (v₁ v₂ : ℕ) (Λ : SBBDParams) : ℝ :=
  (Λ.mu : ℝ) + (Λ.lam12 : ℝ) * v₂ - Λ.lam12 +
    ((v₁ : ℝ) - 1) * ((Λ.lam21 : ℝ) - Λ.lam22 + (Λ.lam22 : ℝ) * v₂)

theorem sbbdDelta_def (v₁ v₂ : ℕ) (Λ : SBBDParams) :
    sbbdDelta v₁ v₂ Λ = (Λ.mu : ℝ) + (Λ.lam12 : ℝ) * v₂ - Λ.lam12 +
      ((v₁ : ℝ) - 1) * ((Λ.lam21 : ℝ) - Λ.lam22 + (Λ.lam22 : ℝ) * v₂) := rfl

@[simp, grind =] theorem sbbdDelta_mk (v₁ v₂ mu lam12 lam21 lam22 : ℕ) :
    sbbdDelta v₁ v₂ ⟨mu, lam12, lam21, lam22⟩ = (mu : ℝ) + (lam12 : ℝ) * v₂ - lam12 +
      ((v₁ : ℝ) - 1) * ((lam21 : ℝ) - lam22 + (lam22 : ℝ) * v₂) := rfl

/-- Spectral decomposition of `doubleCompletelySymmetricMatrix` on nonempty vertex parts into
`proj11`, `proj12`, `proj21`, `proj22`. -/
theorem doubleCompletelySymmetricMatrix_eq_spectral_proj (V₁ V₂ : Type*)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    (Λ : SBBDParams) :
    doubleCompletelySymmetricMatrix V₁ V₂ (Λ.mu : ℝ) (Λ.lam12 : ℝ) (Λ.lam21 : ℝ) (Λ.lam22 : ℝ) =
      sbbdAlpha Λ • proj11 V₁ V₂ + sbbdBeta (Fintype.card V₂) Λ • proj12 V₁ V₂ +
        sbbdGamma (Fintype.card V₁) Λ • proj21 V₁ V₂ +
        sbbdDelta (Fintype.card V₁) (Fintype.card V₂) Λ • proj22 V₁ V₂ := by
  have hv₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hv₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, proj11_apply, proj12_apply,
    proj21_apply, proj22_apply, centeringProj_apply, averagingProj_apply, sbbdAlpha_def,
    sbbdBeta_def, sbbdGamma_def, sbbdDelta_def]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi hj
    rw [doubleCompletelySymmetricMatrix_apply_same_same]; simp; field_simp [hv₁, hv₂]; ring
  · subst hi
    rw [doubleCompletelySymmetricMatrix_apply_same_ne _ _ _ _ _ _ _ hj]
    simp [hj]; field_simp [hv₁, hv₂]; ring
  · subst hj
    rw [doubleCompletelySymmetricMatrix_apply_ne_same _ _ _ _ _ _ hi]
    simp [hi]; field_simp [hv₁, hv₂]; ring
  · rw [doubleCompletelySymmetricMatrix_apply_ne_ne _ _ _ _ _ _ hi hj]
    simp [hi, hj]; field_simp [hv₁, hv₂]; ring

/-- Spectral decomposition of the information matrix $X^T X$ of any $\mathrm{SBBD}^*$ on nonempty
vertex parts. -/
theorem IsMatrixSBBDStar.gram_eq_spectral_proj {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    [Nonempty V₁] [Nonempty V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (hX : IsMatrixSBBDStar X Λ) :
    Xᵀ * X =
      sbbdAlpha Λ • proj11 V₁ V₂ + sbbdBeta (Fintype.card V₂) Λ • proj12 V₁ V₂ +
        sbbdGamma (Fintype.card V₁) Λ • proj21 V₁ V₂ +
        sbbdDelta (Fintype.card V₁) (Fintype.card V₂) Λ • proj22 V₁ V₂ := by
  rw [(isMatrixSBBDStar_iff_gram_eq.mp hX).2, doubleCompletelySymmetricMatrix_eq_spectral_proj]

private lemma mul_kronecker_proj_linComb (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    (a₁ • proj11 V₁ V₂ + a₂ • proj12 V₁ V₂ + a₃ • proj21 V₁ V₂ + a₄ • proj22 V₁ V₂) *
      (b₁ • proj11 V₁ V₂ + b₂ • proj12 V₁ V₂ + b₃ • proj21 V₁ V₂ + b₄ • proj22 V₁ V₂) =
      (a₁ * b₁) • proj11 V₁ V₂ + (a₂ * b₂) • proj12 V₁ V₂ +
        (a₃ * b₃) • proj21 V₁ V₂ + (a₄ * b₄) • proj22 V₁ V₂ := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    proj11_mul_self, proj12_mul_self, proj21_mul_self, proj22_mul_self,
    proj11_mul_proj12, proj11_mul_proj21, proj11_mul_proj22,
    proj12_mul_proj11, proj12_mul_proj21, proj12_mul_proj22,
    proj21_mul_proj11, proj21_mul_proj12, proj21_mul_proj22,
    proj22_mul_proj11, proj22_mul_proj12, proj22_mul_proj21, smul_zero, add_zero, zero_add,
    mul_comm b₁ a₁, mul_comm b₂ a₂, mul_comm b₃ a₃, mul_comm b₄ a₄]

/-- Explicit Moore--Penrose generalized inverse formula for any $\mathrm{SBBD}^*$ information matrix
on nonempty vertex parts. -/
theorem IsMatrixSBBDStar.infoPseudoinverse_eq_spectral_proj {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    [Nonempty V₁] [Nonempty V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (hX : IsMatrixSBBDStar X Λ) :
    infoPseudoinverse X =
      (sbbdAlpha Λ)⁻¹ • proj11 V₁ V₂ +
        (sbbdBeta (Fintype.card V₂) Λ)⁻¹ • proj12 V₁ V₂ +
        (sbbdGamma (Fintype.card V₁) Λ)⁻¹ • proj21 V₁ V₂ +
        (sbbdDelta (Fintype.card V₁) (Fintype.card V₂) Λ)⁻¹ • proj22 V₁ V₂ := by
  have hM := hX.gram_eq_spectral_proj
  set α := sbbdAlpha Λ
  set β := sbbdBeta (Fintype.card V₂) Λ
  set γ := sbbdGamma (Fintype.card V₁) Λ
  set δ := sbbdDelta (Fintype.card V₁) (Fintype.card V₂) Λ
  have h1 : ∀ x : ℝ, (x * x⁻¹) * x = x := fun x ↦ by by_cases hx : x = 0 <;> simp [hx]
  have h2 : ∀ x : ℝ, (x⁻¹ * x) * x⁻¹ = x⁻¹ := fun x ↦ by by_cases hx : x = 0 <;> simp [hx]
  suffices hmp : StarRing.IsMoorePenroseInverse (Xᵀ * X)
      (α⁻¹ • proj11 V₁ V₂ + β⁻¹ • proj12 V₁ V₂ + γ⁻¹ • proj21 V₁ V₂ + δ⁻¹ • proj22 V₁ V₂) from
    hmp.eq_moorePenroseInverse.symm
  rw [StarRing.isMoorePenroseInverse_iff, hM]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_kronecker_proj_linComb, mul_kronecker_proj_linComb, h1, h1, h1, h1]
  · rw [mul_kronecker_proj_linComb, mul_kronecker_proj_linComb, h2, h2, h2, h2]
  · rw [mul_kronecker_proj_linComb]
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  · rw [mul_kronecker_proj_linComb]
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Explicit zero-guarded spectral form of `infoPseudoinverse X` removing terms whose eigenvalue
vanishes. -/
theorem IsMatrixSBBDStar.infoPseudoinverse_eq_ite_spectral_proj {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    [Nonempty V₁] [Nonempty V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (hX : IsMatrixSBBDStar X Λ) :
    infoPseudoinverse X =
      (if sbbdAlpha Λ = 0 then 0 else (1 / sbbdAlpha Λ) • proj11 V₁ V₂) +
      (if sbbdBeta (Fintype.card V₂) Λ = 0 then 0
        else (1 / sbbdBeta (Fintype.card V₂) Λ) • proj12 V₁ V₂) +
      (if sbbdGamma (Fintype.card V₁) Λ = 0 then 0
        else (1 / sbbdGamma (Fintype.card V₁) Λ) • proj21 V₁ V₂) +
      (if sbbdDelta (Fintype.card V₁) (Fintype.card V₂) Λ = 0 then 0
        else (1 / sbbdDelta (Fintype.card V₁) (Fintype.card V₂) Λ) • proj22 V₁ V₂) := by
  have hterm : ∀ (x : ℝ) (P : Matrix (V₁ × V₂) (V₁ × V₂) ℝ),
      x⁻¹ • P = if x = 0 then 0 else (1 / x) • P := fun x P ↦ by
    split_ifs with hx <;> simp [hx, one_div]
  rw [hX.infoPseudoinverse_eq_spectral_proj, hterm (sbbdAlpha Λ),
    hterm (sbbdBeta (Fintype.card V₂) Λ), hterm (sbbdGamma (Fintype.card V₁) Λ),
    hterm (sbbdDelta (Fintype.card V₁) (Fintype.card V₂) Λ)]

/-- When all four eigenvalues $\alpha, \beta, \gamma, \delta$ are nonzero on nonempty vertex parts,
$X^T X$ is nonsingular (`IsUnit (Xᵀ * X)`) and `infoPseudoinverse X = (Xᵀ * X)⁻¹`. -/
theorem IsMatrixSBBDStar.isUnit_gram_and_infoPseudoinverse_eq_inv {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    [Nonempty V₁] [Nonempty V₂] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (hX : IsMatrixSBBDStar X Λ) (hα : sbbdAlpha Λ ≠ 0)
    (hβ : sbbdBeta (Fintype.card V₂) Λ ≠ 0) (hγ : sbbdGamma (Fintype.card V₁) Λ ≠ 0)
    (hδ : sbbdDelta (Fintype.card V₁) (Fintype.card V₂) Λ ≠ 0) :
    IsUnit (Xᵀ * X) ∧ infoPseudoinverse X = (Xᵀ * X)⁻¹ := by
  have hmul : (Xᵀ * X) * infoPseudoinverse X = 1 := by
    rw [hX.gram_eq_spectral_proj, hX.infoPseudoinverse_eq_spectral_proj,
      mul_kronecker_proj_linComb, mul_inv_cancel₀ hα, mul_inv_cancel₀ hβ, mul_inv_cancel₀ hγ,
      mul_inv_cancel₀ hδ, one_smul, one_smul, one_smul, one_smul, sum_kronecker_projs_eq_one]
  have hmul' : infoPseudoinverse X * (Xᵀ * X) = 1 := by
    rw [← gram_mul_infoPseudoinverse_comm, hmul]
  exact ⟨⟨⟨Xᵀ * X, infoPseudoinverse X, hmul, hmul'⟩, rfl⟩, (Matrix.inv_eq_right_inv hmul).symm⟩

/-- Action of $X^T X$ on any interaction vector $\tau \in \mathrm{interactionSubspace}\ V_1\ V_2$
under `IsMatrixSBBDStar X Λ` multiplies $\tau$ by `sbbdAlpha Λ`. -/
theorem IsMatrixSBBDStar.gram_mulVec_of_mem_interactionSubspace {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι] {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams}
    (hX : IsMatrixSBBDStar X Λ) {τ : V₁ × V₂ → ℝ} (hτ : τ ∈ interactionSubspace V₁ V₂) :
    (Xᵀ * X) *ᵥ τ = sbbdAlpha Λ • τ := by
  classical
  by_cases hV₁ : Nonempty V₁
  · by_cases hV₂ : Nonempty V₂
    · have hP : proj11 V₁ V₂ *ᵥ τ = τ := proj11_mulVec_eq_self_iff.mpr hτ
      have hP12 : proj12 V₁ V₂ *ᵥ τ = 0 := by
        rw [← hP, Matrix.mulVec_mulVec, proj12_mul_proj11, Matrix.zero_mulVec]
      have hP21 : proj21 V₁ V₂ *ᵥ τ = 0 := by
        rw [← hP, Matrix.mulVec_mulVec, proj21_mul_proj11, Matrix.zero_mulVec]
      have hP22 : proj22 V₁ V₂ *ᵥ τ = 0 := by
        rw [← hP, Matrix.mulVec_mulVec, proj22_mul_proj11, Matrix.zero_mulVec]
      rw [@IsMatrixSBBDStar.gram_eq_spectral_proj V₁ V₂ ι _ _ _ _ _ hV₁ hV₂ X Λ hX]
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, hP, hP12, hP21, hP22]
    · have := not_nonempty_iff.mp hV₂; exact Subsingleton.elim _ _
  · have := not_nonempty_iff.mp hV₁; exact Subsingleton.elim _ _

/-- On vertex parts of size at least `2`, any $\mathrm{SBBD}^*$ satisfies $0 \le \alpha$, and
estimability of basic, elementary, or all interaction contrasts holds iff $0 < \alpha$. -/
theorem IsMatrixSBBDStar.sbbdAlpha_nonneg_and_estimable_iff {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} (hX : IsMatrixSBBDStar X Λ)
    (hv₁ : 2 ≤ Fintype.card V₁) (hv₂ : 2 ≤ Fintype.card V₂) :
    0 ≤ sbbdAlpha Λ ∧
      ((∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) ↔ 0 < sbbdAlpha Λ) ∧
      ((∀ c ∈ interactionSubspace V₁ V₂, IsEstimable X c) ↔ 0 < sbbdAlpha Λ) ∧
      ((∀ i j : V₁, i ≠ j → ∀ i' j' : V₂, i' ≠ j' →
        IsEstimable X (elemContrastVec i j i' j')) ↔ 0 < sbbdAlpha Λ) := by
  have hnt₁ : Nontrivial V₁ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnt₂ : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := @exists_pair_ne V₁ hnt₁
  obtain ⟨i', j', hi'j'⟩ := @exists_pair_ne V₂ hnt₂
  let c₀ := elemContrastVec i j i' j'
  have hc₀_norm : c₀ ⬝ᵥ c₀ = 4 := by
    dsimp [c₀]; rw [elemContrastVec_def, vecKronecker_dotProduct_vecKronecker,
      elemDiffVec_dotProduct_self_of_ne hij, elemDiffVec_dotProduct_self_of_ne hi'j']
    norm_num
  have hc₀_eig : (Xᵀ * X) *ᵥ c₀ = sbbdAlpha Λ • c₀ :=
    hX.gram_mulVec_of_mem_interactionSubspace (isInteractionEffectVec_elemContrastVec i j i' j')
  have hquad : (X *ᵥ c₀) ⬝ᵥ (X *ᵥ c₀) = 4 * sbbdAlpha Λ := by
    rw [← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, dotProduct_comm, hc₀_eig,
      dotProduct_smul, hc₀_norm, smul_eq_mul, mul_comm]
  have hnonneg : 0 ≤ sbbdAlpha Λ := by nlinarith [dotProduct_self_nonneg (X *ᵥ c₀)]
  have hall_iff : (∀ c ∈ interactionSubspace V₁ V₂, IsEstimable X c) ↔ 0 < sbbdAlpha Λ := by
    constructor
    · intro hall
      obtain ⟨a, ha⟩ := hall c₀ (isInteractionEffectVec_elemContrastVec i j i' j')
      have hne : sbbdAlpha Λ ≠ 0 := by
        intro h0
        have hXc₀ : X *ᵥ c₀ = 0 := dotProduct_self_eq_zero_iff.mp (by rw [hquad, h0, mul_zero])
        have h4 : (4 : ℝ) = 0 := by
          calc (4 : ℝ) = c₀ ⬝ᵥ c₀ := hc₀_norm.symm
            _ = (Xᵀ *ᵥ a) ⬝ᵥ c₀ := by rw [ha]
            _ = a ⬝ᵥ (X *ᵥ c₀) := dotProduct_transpose_mulVec X a c₀
            _ = 0 := by rw [hXc₀, dotProduct_zero]
        norm_num at h4
      exact lt_of_le_of_ne hnonneg hne.symm
    · intro hpos c hc
      refine isEstimable_iff_exists_gram_mulVec.mpr ⟨(sbbdAlpha Λ)⁻¹ • c, ?_⟩
      rw [Matrix.mulVec_smul, hX.gram_mulVec_of_mem_interactionSubspace hc, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
  have heq := forall_interactionSubspace_isEstimable_iff X
  exact ⟨hnonneg, heq.1.symm.trans hall_iff, hall_iff, heq.2.symm.trans (heq.1.symm.trans hall_iff)⟩

/-- Variance balance of $\mathrm{SBBD}^*$: every $\mathrm{SBBD}^*$ design matrix whose basic
contrasts are estimable is variance balanced. -/
theorem IsMatrixSBBDStar.isVarianceBalanced {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} (hX : IsMatrixSBBDStar X Λ)
    (hest : ∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) :
    IsVarianceBalanced X := by
  classical
  refine ⟨hest, ?_⟩
  by_cases hcard : 2 ≤ Fintype.card V₁ ∧ 2 ≤ Fintype.card V₂
  · have hpos : 0 < sbbdAlpha Λ :=
      ((hX.sbbdAlpha_nonneg_and_estimable_iff hcard.1 hcard.2).2.1).mp hest
    refine ⟨sbbdAlpha Λ, hpos, fun p q hp0 hp1 hq0 hq1 σ ↦ ?_⟩
    have hc : IsBasicContrastVec (vecKronecker p q) := ⟨p, q, hp0, hp1, hq0, hq1, rfl⟩
    obtain ⟨hmem, hnorm⟩ := hc.mem_interactionSubspace_and_norm
    exact (contrastEstimatorVariance_of_eigenvector X
      (hX.gram_mulVec_of_mem_interactionSubspace hmem) hnorm hpos.ne' σ).2.2
  · refine ⟨1, zero_lt_one, fun p q hp0 hp1 hq0 hq1 _ ↦ ?_⟩
    have hle : Fintype.card V₁ ≤ 1 ∨ Fintype.card V₂ ≤ 1 := by omega
    rcases hle with hv₁ | hv₂
    · have hsub : Subsingleton V₁ := Fintype.card_le_one_iff_subsingleton.mp hv₁
      have hpz : p = 0 := by
        ext i; have hsum := isZeroSumVec_iff.mp hp0
        rw [Finset.sum_eq_single i (fun j _ hj ↦ False.elim (hj (@Subsingleton.elim _ hsub j i)))
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))] at hsum
        exact hsum
      rw [hpz, zero_dotProduct] at hp1; exact False.elim (zero_ne_one hp1)
    · have hsub : Subsingleton V₂ := Fintype.card_le_one_iff_subsingleton.mp hv₂
      have hqz : q = 0 := by
        ext j; have hsum := isZeroSumVec_iff.mp hq0
        rw [Finset.sum_eq_single j
            (fun j' _ hj' ↦ False.elim (hj' (@Subsingleton.elim _ hsub j' j)))
          (fun hj ↦ False.elim (hj (Finset.mem_univ j)))] at hsum
        exact hsum
      rw [hqz, zero_dotProduct] at hq1; exact False.elim (zero_ne_one hq1)

/-- Sharp quantitative variance-balance formula for $\mathrm{SBBD}^*$ on vertex parts of size at
least `2`: `0 < sbbdAlpha Λ` and every basic contrast has estimator variance
$(1 / \mathrm{sbbdAlpha}\ \Lambda) \sigma^2$. -/
theorem IsMatrixSBBDStar.contrastEstimatorVariance_basicContrast_eq {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι]
    {X : Matrix ι (V₁ × V₂) ℝ} {Λ : SBBDParams} (hX : IsMatrixSBBDStar X Λ)
    (hv₁ : 2 ≤ Fintype.card V₁) (hv₂ : 2 ≤ Fintype.card V₂)
    (hest : ∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable X c) :
    0 < sbbdAlpha Λ ∧ ∀ (p : V₁ → ℝ) (q : V₂ → ℝ),
      IsZeroSumVec p → p ⬝ᵥ p = 1 → IsZeroSumVec q → q ⬝ᵥ q = 1 →
        ∀ σ : ℝ, contrastEstimatorVariance X σ (vecKronecker p q) = (1 / sbbdAlpha Λ) * σ ^ 2 := by
  classical
  have hpos : 0 < sbbdAlpha Λ :=
    ((hX.sbbdAlpha_nonneg_and_estimable_iff hv₁ hv₂).2.1).mp hest
  refine ⟨hpos, fun p q hp0 hp1 hq0 hq1 σ ↦ ?_⟩
  have hc : IsBasicContrastVec (vecKronecker p q) := ⟨p, q, hp0, hp1, hq0, hq1, rfl⟩
  obtain ⟨hmem, hnorm⟩ := hc.mem_interactionSubspace_and_norm
  exact (contrastEstimatorVariance_of_eigenvector X
    (hX.gram_mulVec_of_mem_interactionSubspace hmem) hnorm hpos.ne' σ).2.2

/-- Block-level variance-balance theorem for any `IsSBBDStar` family whose basic contrasts are
estimable. -/
theorem IsSBBDStar.isVarianceBalanced_designMatrix {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι]
    {blocks : ι → SimpleGraph (V₁ ⊕ V₂)} {Λ : SBBDParams} (h : IsSBBDStar blocks Λ)
    (hest : ∀ c : V₁ × V₂ → ℝ, IsBasicContrastVec c → IsEstimable (designMatrix ℝ blocks) c) :
    IsVarianceBalanced (designMatrix ℝ blocks) := by
  classical
  exact (isMatrixSBBDStar_iff_gram_eq.mpr
    ⟨isZeroOneMatrix_designMatrix ℝ blocks, h.gram_designMatrix_eq⟩).isVarianceBalanced hest

/-- Eigenvalues $(\alpha, \beta, \gamma, \delta) = (3, 0, 3, 36)$, estimability of all interaction
contrasts, and variance balance for the $9 \times 9$ design `example21Matrix` on $K_{3, 3}$. -/
theorem example21Matrix_eigenvalues_and_isVarianceBalanced :
    sbbdAlpha ⟨6, 3, 4, 4⟩ = 3 ∧
      sbbdBeta 3 ⟨6, 3, 4, 4⟩ = 0 ∧
      sbbdGamma 3 ⟨6, 3, 4, 4⟩ = 3 ∧
      sbbdDelta 3 3 ⟨6, 3, 4, 4⟩ = 36 ∧
      (∀ c ∈ interactionSubspace (Fin 3) (Fin 3), IsEstimable example21Matrix c) ∧
      IsVarianceBalanced example21Matrix := by
  have hstar : IsMatrixSBBDStar example21Matrix ⟨6, 3, 4, 4⟩ :=
    isMatrixSBBD_example21Matrix.isMatrixSBBDStar
  have hest_iff := hstar.sbbdAlpha_nonneg_and_estimable_iff (by decide) (by decide)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    hest_iff.2.2.1.mpr (by norm_num), hstar.isVarianceBalanced (hest_iff.2.1.mpr (by norm_num))⟩

end PseudoinverseAndVarianceBalance

end Papers.arxiv_2308_16401
