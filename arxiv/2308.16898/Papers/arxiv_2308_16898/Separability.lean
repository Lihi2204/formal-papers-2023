module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v1), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NuclearProjection
public import PaperLib.Optimization.Conic.HardMargin
public import Papers.arxiv_2308_16898.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Overparameterized Separability and Low-Rank SVM Structure

Formalization under standard Lean axioms of the overparameterized hard-margin separability
theorems, the block-row subspace projection rank lemma, the low-rank row-space structure of
attention SVM solutions, and the equivalence between rank-constrained and convex nuclear-norm
attention SVMs from Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, and Samet Oymak,
*"Transformers as Support Vector Machines"* (`arXiv:2308.16898v1`).

## Main declarations

- **Block-row full row-rank under subspace projection**:
  `mul_orthProjMatrix_apply`, `mul_orthProjMatrix_eq_of`, `rank_fromRows_eq_add_of_orthProj`,
  `rank_fromRows_eq_add_of_row_proj`.
- **Feature matrix and deterministic full-rank existence**:
  `sepFeatureMatrix`, `sepFeatureMatrix_def`, `sepFeatureMatrix_apply`,
  `card_sepFeatureMatrix_rows`, `separatesTokens_of_sepFeatureMatrix_rank_eq`,
  `exists_sepFeatureMatrix_full_rank_selfAttn`, `exists_sepFeatureMatrix_full_rank_crossAttn`.
- **Almost-sure separability under Gaussian perturbations and Lebesgue measure**:
  `perturbCrossX`, `perturbCrossZ`, `perturbSelfX`,
  `ae_gaussian_forall_exists_separatesTokens_crossAttn`,
  `ae_gaussian_forall_exists_separatesTokens_selfAttn`,
  `ae_volume_forall_exists_separatesTokens_crossAttn`,
  `ae_volume_forall_exists_separatesTokens_selfAttn`,
  `exists_isAttSVM_of_exists_separatesTokens`, `exists_rank_le_separatesTokens_of_le`,
  `exists_isNormRankSVM_of_le`, `exists_isNormRankSVM_of_posHom`,
  `exists_isAttSVMStar_of_dim_le`, `ae_gaussian_isAttSVM_crossAttn`,
  `ae_gaussian_isAttSVM_selfAttn`, `ae_gaussian_isNormRankSVM_crossAttn`,
  `ae_gaussian_isNormRankSVM_selfAttn`, `ae_gaussian_isNormRankSVM_posHom_crossAttn`,
  `ae_gaussian_isNormRankSVM_posHom_selfAttn`, `ae_volume_isAttSVM_crossAttn`,
  `ae_volume_isAttSVM_selfAttn`, `ae_volume_isNormRankSVM_crossAttn`,
  `ae_volume_isNormRankSVM_selfAttn`.
- **Low-rank and row-space structure of attention SVMs**:
  `separatesTokens_mul_orthProjMatrix_span`, `isAttSVM_mul_orthProjMatrix_span_eq_self`,
  `isAttSVMStar_mul_orthProjMatrix_span_eq_self`, `IsAttSVM.rows_mem_span`,
  `IsAttSVM.rowSpace_le_span`, `IsAttSVM.rank_le`, `IsAttSVM.rank_le_min`,
  `IsAttSVMStar.rows_mem_span`, `IsAttSVMStar.rowSpace_le_span`, `IsAttSVMStar.rank_le`,
  `IsAttSVMStar.rank_le_min`, `IsKQSVM.rank_le`.
- **Rank-constrained vs. convex nuclear-norm attention SVMs**:
  `isAttSVMStar_convex_eq_of_nonempty`, `isAttSVMStar_eq_convex_of_forall_rank_le`,
  `isAttSVMStar_eq_convex_of_le`, `exists_isAttSVMStar_of_le`.

## Source correspondence

- `supp/separation.tex`: Lemma 7 (`\label{lem add up}`:
  `rank_fromRows_eq_add_of_orthProj`, `rank_fromRows_eq_add_of_row_proj`), Claim 1 and Claim 2
  (`exists_sepFeatureMatrix_full_rank_selfAttn`, `exists_sepFeatureMatrix_full_rank_crossAttn`).
- `sections/prelim.tex`: Theorem 1 (`\label{thm:separation}`:
  `ae_gaussian_forall_exists_separatesTokens_crossAttn`,
  `ae_gaussian_forall_exists_separatesTokens_selfAttn`,
  `ae_volume_forall_exists_separatesTokens_crossAttn`, `ae_gaussian_isAttSVM_crossAttn`,
  `ae_gaussian_isAttSVM_selfAttn`) and Lemma 1 (`\label{lem:rank}`:
  `IsAttSVM.rows_mem_span`, `IsAttSVM.rank_le`, `IsAttSVMStar.rows_mem_span`,
  `IsAttSVMStar.rank_le`).
- `sections/local-reg-path.tex`: Theorem 6
  (`\label{separation thm}`: `ae_gaussian_isNormRankSVM_crossAttn`,
  `ae_gaussian_isNormRankSVM_selfAttn`).
- `supp/app-sa-basics.tex`: projection proof of Lemma 1
  (`separatesTokens_mul_orthProjMatrix_span`, `isAttSVM_mul_orthProjMatrix_span_eq_self`,
  `isAttSVMStar_mul_orthProjMatrix_span_eq_self`).
- `sections/inductive_bias.tex` (`\label{sec:bias}`, line 39): unlabelled rank-constrained vs.
  convex nuclear-norm SVM equivalence (`isAttSVMStar_convex_eq_of_nonempty`,
  `isAttSVMStar_eq_convex_of_forall_rank_le`, `isAttSVMStar_eq_convex_of_le`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open MeasureTheory ProbabilityTheory

/-! ### 1. Block-Row Full Row-Rank Under Subspace Projection -/

section BlockRowProjection

/-- Entrywise formula identifying right multiplication by `P.orthProjMatrix` with row-wise
orthogonal projection onto `P`. -/
theorem mul_orthProjMatrix_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (P : Submodule ℝ (EuclideanSpace ℝ κ)) (j : ι) (k : κ) :
    (B * P.orthProjMatrix) j k = (P.starProjection (WithLp.toLp 2 (B j))).ofLp k := by
  have hsymm : P.orthProjMatrixᵀ = P.orthProjMatrix := P.isOrthogonalProjMatrix_orthProjMatrix.1
  have hmul :
      (B * P.orthProjMatrix) j k = (P.orthProjMatrix *ᵥ (WithLp.toLp 2 (B j)).ofLp) k := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm, ← Matrix.transpose_apply P.orthProjMatrix k l, hsymm]
  rw [hmul, P.orthProjMatrix_mulVec]

/-- Matrix identity `B * P.orthProjMatrix = Matrix.of fun j k ↦ (P.starProjection (B j)) k`. -/
theorem mul_orthProjMatrix_eq_of {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (P : Submodule ℝ (EuclideanSpace ℝ κ)) :
    B * P.orthProjMatrix =
      Matrix.of fun j k ↦ (P.starProjection (WithLp.toLp 2 (B j))).ofLp k := by
  ext j k
  exact mul_orthProjMatrix_apply B P j k

private lemma mul_orthProjMatrix_eq_zero_of_ker {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (P : Submodule ℝ (EuclideanSpace ℝ κ))
    (hP : ∀ x : EuclideanSpace ℝ κ, x ∈ P → A *ᵥ x.ofLp = 0) :
    A * P.orthProjMatrix = 0 := by
  ext i k
  have hcol : (A * P.orthProjMatrix) *ᵥ Pi.single k (1 : ℝ) = 0 := by
    rw [← Matrix.mulVec_mulVec]
    let y : EuclideanSpace ℝ κ := WithLp.toLp 2 (Pi.single k (1 : ℝ))
    have hy : P.orthProjMatrix *ᵥ Pi.single k (1 : ℝ) = (P.starProjection y).ofLp := by
      simpa [y] using P.orthProjMatrix_mulVec y
    rw [hy]
    exact hP (P.starProjection y) (P.starProjection_apply_mem y)
  have hi := congrFun hcol i
  simpa [Matrix.mulVec] using hi

private lemma fromRows_vecMul {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ κ ℝ) (B : Matrix ι₂ κ ℝ) (v : ι₁ ⊕ ι₂ → ℝ) :
    (Matrix.fromRows A B).vecMul v = A.vecMul (v ∘ Sum.inl) + B.vecMul (v ∘ Sum.inr) := by
  ext k
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

/-- **Block-row full row-rank under subspace projection**: if `A` has full row rank, `P` lies in
the null space of `A`, and the row-wise orthogonal projection `B * P.orthProjMatrix` of `B` onto
`P` has full row rank, then the vertical block concatenation `Matrix.fromRows A B` has full row
rank `Fintype.card ι₁ + Fintype.card ι₂`. -/
theorem rank_fromRows_eq_add_of_orthProj {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι₁ κ ℝ) (B : Matrix ι₂ κ ℝ)
    (P : Submodule ℝ (EuclideanSpace ℝ κ))
    (hA : A.rank = Fintype.card ι₁)
    (hP : ∀ x : EuclideanSpace ℝ κ, x ∈ P → A *ᵥ x.ofLp = 0)
    (hB : (B * P.orthProjMatrix).rank = Fintype.card ι₂) :
    (Matrix.fromRows A B).rank = Fintype.card ι₁ + Fintype.card ι₂ := by
  rw [← Fintype.card_sum, Matrix.rank_eq_card_iff_vecMul_injective]
  have hinjA : Function.Injective A.vecMul := Matrix.rank_eq_card_iff_vecMul_injective A |>.mp hA
  have hinjB : Function.Injective (B * P.orthProjMatrix).vecMul :=
    Matrix.rank_eq_card_iff_vecMul_injective (B * P.orthProjMatrix) |>.mp hB
  have hAP : A * P.orthProjMatrix = 0 := mul_orthProjMatrix_eq_zero_of_ker A P hP
  have hzero (v : ι₁ ⊕ ι₂ → ℝ) (hv : (Matrix.fromRows A B).vecMul v = 0) : v = 0 := by
    rw [fromRows_vecMul] at hv
    have hproj :
        Matrix.vecMul (A.vecMul (v ∘ Sum.inl) + B.vecMul (v ∘ Sum.inr)) P.orthProjMatrix = 0 := by
      rw [hv, Matrix.zero_vecMul]
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hAP,
      Matrix.vecMul_zero, zero_add] at hproj
    have hv2 : v ∘ Sum.inr = 0 := hinjB (hproj.trans (Matrix.zero_vecMul _).symm)
    have hv1_mul : A.vecMul (v ∘ Sum.inl) = 0 := by
      simpa [hv2, Matrix.vecMul_zero] using hv
    have hv1 : v ∘ Sum.inl = 0 := hinjA (hv1_mul.trans (Matrix.zero_vecMul _).symm)
    ext x
    cases x with
    | inl i => exact congrFun hv1 i
    | inr j => exact congrFun hv2 j
  intro v w hvw
  have hvw' : (Matrix.fromRows A B).vecMul v = (Matrix.fromRows A B).vecMul w := hvw
  have hdiff : (Matrix.fromRows A B).vecMul (v - w) = 0 := by
    rw [Matrix.sub_vecMul, hvw', sub_self]
  exact sub_eq_zero.mp (hzero (v - w) hdiff)

/-- **Block-row full row-rank under row-wise subspace projection**: restatement of
`rank_fromRows_eq_add_of_orthProj` where the projected matrix is written directly via
`Submodule.starProjection P` applied to each row of `B`. -/
theorem rank_fromRows_eq_add_of_row_proj {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ] (A : Matrix ι₁ κ ℝ) (B : Matrix ι₂ κ ℝ)
    (P : Submodule ℝ (EuclideanSpace ℝ κ))
    (hA : A.rank = Fintype.card ι₁)
    (hP : ∀ x : EuclideanSpace ℝ κ, x ∈ P → A *ᵥ x.ofLp = 0)
    (hB : (Matrix.of fun j k ↦ (P.starProjection (WithLp.toLp 2 (B j))).ofLp k).rank =
      Fintype.card ι₂) :
    (Matrix.fromRows A B).rank = Fintype.card ι₁ + Fintype.card ι₂ := by
  classical
  refine rank_fromRows_eq_add_of_orthProj A B P hA hP ?_
  rwa [mul_orthProjMatrix_eq_of]

end BlockRowProjection

/-! ### 2. Feature Matrix and Deterministic Full-Rank Existence -/

section DeterministicFullRank

/-- The attention separability feature matrix $M(X, z)$ with rows indexed by pairs `(i, t)`
(`t ≠ α i`) and columns indexed by `Fin d × Fin d`, whose entry at `(⟨i, t, ht⟩, (a, b))` is
`(X i (α i) a - X i t a) * z i b`. -/
def sepFeatureMatrix {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T) :
    Matrix (Σ i : Fin n, {t : Fin T // t ≠ α i}) (Fin d × Fin d) ℝ :=
  Matrix.of fun r p ↦ (X r.1 (α r.1) p.1 - X r.1 r.2.1 p.1) * z r.1 p.2

lemma sepFeatureMatrix_def {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T) :
    sepFeatureMatrix X z α =
      Matrix.of fun r p ↦ (X r.1 (α r.1) p.1 - X r.1 r.2.1 p.1) * z r.1 p.2 := rfl

@[simp, grind =]
lemma sepFeatureMatrix_apply {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T)
    (r : Σ i : Fin n, {t : Fin T // t ≠ α i}) (p : Fin d × Fin d) :
    sepFeatureMatrix X z α r p = (X r.1 (α r.1) p.1 - X r.1 r.2.1 p.1) * z r.1 p.2 := rfl

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  have h1 : Fintype.card {x : α // x = a} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
  exact (Fintype.card_subtype_compl (fun x : α ↦ x = a)).trans (by rw [h1])

/-- The number of rows of `sepFeatureMatrix X z α` is `n * (T - 1)`. -/
theorem card_sepFeatureMatrix_rows {n T : ℕ} (α : Fin n → Fin T) :
    Fintype.card (Σ i : Fin n, {t : Fin T // t ≠ α i}) = n * (T - 1) := by
  rw [Fintype.card_sigma]
  simp only [card_subtype_ne, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- If `sepFeatureMatrix X z α` has full row rank, then there exists a weight matrix `W` that
separates the selected tokens `α`. -/
theorem separatesTokens_of_sepFeatureMatrix_rank_eq {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T}
    (hrank : (sepFeatureMatrix X z α).rank =
      Fintype.card (Σ i : Fin n, {t : Fin T // t ≠ α i})) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, SeparatesTokens X z α W := by
  obtain ⟨w, hw⟩ := Matrix.exists_forall_one_le_of_rank_eq_card (sepFeatureMatrix X z α) hrank
  refine ⟨Matrix.of fun a b ↦ w (a, b), fun i t ht ↦ ?_⟩
  have h1 := hw ⟨i, ⟨t, ht⟩⟩
  simp only [Matrix.mulVec, dotProduct, sepFeatureMatrix_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Pi.sub_apply, Finset.mul_sum] at h1 ⊢
  exact h1.trans_eq (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)

private lemma rank_submatrix_equiv_left {ι₁ ι₂ κ R : Type*} [Fintype κ] [CommRing R]
    [StrongRankCondition R] (A : Matrix ι₂ κ R) (e : ι₁ ≃ ι₂) :
    (A.submatrix e id).rank = A.rank := by
  refine le_antisymm (A.rank_submatrix_le e id) ?_
  have h : (A.submatrix e id).submatrix e.symm id = A := by ext i j; simp
  have hrank := (A.submatrix e id).rank_submatrix_le e.symm id
  rwa [h] at hrank

private lemma rank_outer_block_eq_card {ι : Type*} [Fintype ι] {d : ℕ}
    {v : ι → (Fin d → ℝ)} {u : Fin d → ℝ}
    (hv : LinearIndependent ℝ v) (hu : u ≠ 0) :
    (Matrix.of fun (r : ι) (p : Fin d × Fin d) ↦ v r p.1 * u p.2).rank = Fintype.card ι := by
  classical
  let B : Matrix ι (Fin d × Fin d) ℝ := Matrix.of fun r p ↦ v r p.1 * u p.2
  rw [Matrix.rank_eq_card_iff_vecMul_injective]
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hu
  have hzero (c : ι → ℝ) (hc : B.vecMul c = 0) : c = 0 := by
    have hsum : ∑ r : ι, c r • v r = 0 := by
      ext a
      have ha := congrFun hc (a, b₀)
      simp only [B, Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply,
        ← mul_assoc, ← Finset.sum_mul] at ha
      have ha' : ∑ r : ι, c r * v r a = 0 := (mul_eq_zero.mp ha).resolve_right hb₀
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using ha'
    ext r
    exact Fintype.linearIndependent_iff.mp hv c hsum r
  intro c₁ c₂ h12
  change B.vecMul c₁ = B.vecMul c₂ at h12
  exact sub_eq_zero.mp (hzero (c₁ - c₂) (by rw [Matrix.sub_vecMul, h12, sub_self]))

private noncomputable def embOfCardLe {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) : α ↪ β :=
  ((Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb h)).trans
    (Fintype.equivFin β).symm.toEmbedding

private lemma exists_matrix_rowDiff_linearIndependent_of_ne_zero {T d : ℕ} (hT : 0 < T)
    (hTd : T - 1 ≤ d) (α₀ : Fin T) {u : Fin d → ℝ} (hu : u ≠ 0) :
    ∃ X₀ : Matrix (Fin T) (Fin d) ℝ,
      X₀ ⟨0, hT⟩ = u ∧ LinearIndependent ℝ (fun r : {t : Fin T // t ≠ α₀} ↦ X₀ α₀ - X₀ r.1) := by
  classical
  by_cases hα : α₀ = ⟨0, hT⟩
  · have hcard : Fintype.card {t : Fin T // t ≠ α₀} ≤ Fintype.card (Fin d) := by
      rw [card_subtype_ne, Fintype.card_fin, Fintype.card_fin]
      exact hTd
    let emb : {t : Fin T // t ≠ α₀} ↪ Fin d := embOfCardLe hcard
    let X₀ : Matrix (Fin T) (Fin d) ℝ :=
      Matrix.of fun t a ↦
        if ht : t = α₀ then u a else u a - Pi.single (M := fun _ ↦ ℝ) (emb ⟨t, ht⟩) 1 a
    refine ⟨X₀, ?_, ?_⟩
    · ext a
      simp [X₀, hα.symm]
    · have hdiff (r : {t : Fin T // t ≠ α₀}) :
          X₀ α₀ - X₀ r.1 = Pi.single (M := fun _ ↦ ℝ) (emb r) 1 := by
        ext a
        simp [X₀, r.2]
      simp_rw [hdiff]
      rw [Fintype.linearIndependent_iff]
      intro c hc r₀
      have h0 := congrFun hc (emb r₀)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single r₀] at h0
      · simpa [Pi.single_eq_same] using h0
      · intro r _ hne
        simp [Pi.single_eq_of_ne (emb.injective.ne hne.symm)]
      · intro hnot
        exact absurd (Finset.mem_univ r₀) hnot
  · let t₀ : Fin T := ⟨0, hT⟩
    have ht₀ : t₀ ≠ α₀ := Ne.symm hα
    let r₀ : {t : Fin T // t ≠ α₀} := ⟨t₀, ht₀⟩
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
    have hpos : 0 < Fintype.card {t : Fin T // t ≠ α₀} := Fintype.card_pos_iff.mpr ⟨r₀⟩
    have hcard_sub : Fintype.card {r : {t : Fin T // t ≠ α₀} // r ≠ r₀} ≤
        Fintype.card {j : Fin d // j ≠ j₀} := by
      rw [card_subtype_ne, card_subtype_ne, card_subtype_ne, Fintype.card_fin, Fintype.card_fin]
      rw [card_subtype_ne, Fintype.card_fin] at hpos
      omega
    let emb : {r : {t : Fin T // t ≠ α₀} // r ≠ r₀} ↪ {j : Fin d // j ≠ j₀} :=
      embOfCardLe hcard_sub
    let X₀ : Matrix (Fin T) (Fin d) ℝ :=
      Matrix.of fun t a ↦
        if ht : t = α₀ then 0
        else if htr : (⟨t, ht⟩ : {t : Fin T // t ≠ α₀}) = r₀ then u a
        else -Pi.single (M := fun _ ↦ ℝ) (emb ⟨⟨t, ht⟩, htr⟩).1 1 a
    refine ⟨X₀, ?_, ?_⟩
    · ext a
      change (if ht : t₀ = α₀ then 0 else if htr : (⟨t₀, ht⟩ : {t : Fin T // t ≠ α₀}) = r₀
        then u a else _) = u a
      rw [dite_eq_right (fun h ↦ absurd h ht₀)]
      split_ifs with htr
      · rfl
      · exact absurd rfl htr
    · have hXα : X₀ α₀ = 0 := by ext a; simp [X₀]
      have hXr₀ : X₀ r₀.1 = u := by
        ext a
        change (if ht : t₀ = α₀ then 0 else if htr : (⟨t₀, ht⟩ : {t : Fin T // t ≠ α₀}) = r₀
          then u a else _) = u a
        rw [dite_eq_right (fun h ↦ absurd h ht₀)]
        split_ifs with htr
        · rfl
        · exact absurd rfl htr
      have hXother (r : {t : Fin T // t ≠ α₀}) (hr : r ≠ r₀) :
          X₀ r.1 = -Pi.single (M := fun _ ↦ ℝ) (emb ⟨r, hr⟩).1 1 := by
        ext a
        change (if ht : r.1 = α₀ then 0 else if htr : (⟨r.1, ht⟩ : {t : Fin T // t ≠ α₀}) = r₀
          then u a else -Pi.single (M := fun _ ↦ ℝ) (emb ⟨⟨r.1, ht⟩, htr⟩).1 1 a) = _
        rw [dite_eq_right (fun h ↦ absurd h r.2), dite_eq_right (fun h ↦ absurd h hr)]
        rfl
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc₀ : c r₀ = 0 := by
        have h0 := congrFun hc j₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        rw [Finset.sum_eq_single r₀] at h0
        · rw [hXα, hXr₀, zero_sub, Pi.neg_apply] at h0
          exact (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr hj₀)
        · intro r _ hne
          rw [hXα, hXother r hne, zero_sub, neg_neg,
            Pi.single_eq_of_ne (emb ⟨r, hne⟩).2.symm, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ r₀) hnot
      intro r
      by_cases hr : r = r₀
      · rwa [hr]
      · have h1 := congrFun hc (emb ⟨r, hr⟩).1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
        rw [Finset.sum_eq_single r] at h1
        · rw [hXα, hXother r hr, zero_sub, neg_neg, Pi.single_eq_same, mul_one] at h1
          exact h1
        · intro r' _ hne'
          by_cases hr' : r' = r₀
          · rw [hr', hc₀, zero_mul]
          · have hne_emb : (emb ⟨r', hr'⟩).1 ≠ (emb ⟨r, hr⟩).1 :=
              Subtype.coe_ne_coe.mpr (emb.injective.ne (fun h ↦ hne' (congrArg Subtype.val h)))
            rw [hXα, hXother r' hr', zero_sub, neg_neg,
              Pi.single_eq_of_ne hne_emb.symm, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ r) hnot

private def snocRowEquiv {n T : ℕ} (α : Fin (n + 1) → Fin T) :
    (Σ i : Fin n, {t : Fin T // t ≠ α i.castSucc}) ⊕ {t : Fin T // t ≠ α (Fin.last n)} ≃
      Σ i : Fin (n + 1), {t : Fin T // t ≠ α i} where
  toFun
    | Sum.inl ⟨i, r⟩ => ⟨i.castSucc, r⟩
    | Sum.inr r => ⟨Fin.last n, r⟩
  invFun p :=
    if h : p.1 = Fin.last n then
      Sum.inr ⟨p.2.1, h ▸ p.2.2⟩
    else
      Sum.inl ⟨p.1.castPred h, ⟨p.2.1, by simpa [Fin.castSucc_castPred] using p.2.2⟩⟩
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨i, r⟩
      have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      simp [hne]
    | inr r => simp
  right_inv p := by
    rcases p with ⟨i, r⟩
    by_cases h : i = Fin.last n
    · subst h; simp
    · dsimp only
      rw [dite_eq_right (fun heq ↦ absurd heq h)]
      exact Sigma.ext (Fin.castSucc_castPred i h) (heq_of_eq rfl)

private def orthQuerySubmodule {n d : ℕ} (z : Fin n → (Fin d → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)) where
  carrier := {w | ∀ (i : Fin n) (a : Fin d), ∑ b : Fin d, w.ofLp (a, b) * z i b = 0}
  zero_mem' i a := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ i a := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hw₁ i a, hw₂ i a,
      add_zero]
  smul_mem' c {w} hw i a := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hw i a,
      mul_zero]

/-- **Deterministic full-rank existence for self-attention**: whenever `0 < T` and
`max (T - 1) n ≤ d`, for any token selection `α : Fin n → Fin T` there exists an input sequence
family `X₀` such that the self-attention separability feature matrix
`sepFeatureMatrix X₀ (selfAttnQuery hT X₀) α` has full row rank. -/
theorem exists_sepFeatureMatrix_full_rank_selfAttn {n T d : ℕ} (hT : 0 < T)
    (hd : max (T - 1) n ≤ d) (α : Fin n → Fin T) :
    ∃ X₀ : Fin n → Matrix (Fin T) (Fin d) ℝ,
      (sepFeatureMatrix X₀ (selfAttnQuery hT X₀) α).rank =
        Fintype.card (Σ i : Fin n, {t : Fin T // t ≠ α i}) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have hempty : IsEmpty (Σ i : Fin 0, {t : Fin T // t ≠ α i}) :=
      ⟨fun r ↦ Fin.elim0 r.1⟩
    exact Nat.le_zero.mp ((Matrix.rank_le_card_height _).trans_eq Fintype.card_eq_zero)
  | succ n ih =>
    have hd_prev : max (T - 1) n ≤ d := le_trans (max_le_max_left _ (Nat.le_succ n)) hd
    obtain ⟨X_prev, hrank_prev⟩ := ih hd_prev (Fin.init α)
    let z_prev : Fin n → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ WithLp.toLp 2 (selfAttnQuery hT X_prev i)
    let Z_prev : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range z_prev)
    have hcard_range : (Set.range z_prev).toFinset.card ≤ n := by
      rw [Set.toFinset_card]
      exact (Fintype.card_range_le z_prev).trans_eq (Fintype.card_fin n)
    have hfin_Z : Module.finrank ℝ Z_prev ≤ n :=
      (finrank_span_le_card (Set.range z_prev)).trans hcard_range
    have hfin_orth : 0 < Module.finrank ℝ Z_prevᗮ := by
      have hsum := Z_prev.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace, Fintype.card_fin] at hsum
      have hnd : n + 1 ≤ d := (le_max_right _ _).trans hd
      omega
    obtain ⟨u_sub, hu_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfin_orth
    let u : EuclideanSpace ℝ (Fin d) := u_sub
    have hu_mem : u ∈ Z_prevᗮ := u_sub.2
    have hu_ne : u ≠ 0 := Subtype.coe_ne_coe.mpr hu_sub
    have hu_ofLp_ne : u.ofLp ≠ 0 := fun h ↦ hu_ne (WithLp.ofLp_injective 2 h)
    have hu_orth (i : Fin n) : selfAttnQuery hT X_prev i ⬝ᵥ u.ofLp = 0 := by
      have hz_mem : z_prev i ∈ Z_prev := Submodule.subset_span (Set.mem_range_self i)
      have hinner := Submodule.inner_right_of_mem_orthogonal hz_mem hu_mem
      rw [real_inner_comm] at hinner
      simpa [z_prev, PiLp.inner_apply, dotProduct] using hinner
    have hTd : T - 1 ≤ d := (le_max_left _ _).trans hd
    obtain ⟨X_last, hX_last0, hv_li⟩ :=
      exists_matrix_rowDiff_linearIndependent_of_ne_zero hT hTd (α (Fin.last n)) hu_ofLp_ne
    let X_next : Fin (n + 1) → Matrix (Fin T) (Fin d) ℝ := Fin.snoc X_prev X_last
    have hquery_next : selfAttnQuery hT X_next = Fin.snoc (selfAttnQuery hT X_prev) u.ofLp := by
      ext i a
      refine Fin.lastCases ?_ ?_ i
      · simp [X_next, hX_last0]
      · intro j
        simp [X_next]
    let B : Matrix {t : Fin T // t ≠ α (Fin.last n)} (Fin d × Fin d) ℝ :=
      Matrix.of fun r p ↦ (X_last (α (Fin.last n)) p.1 - X_last r.1 p.1) * u.ofLp p.2
    let Q : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)) :=
      orthQuerySubmodule (selfAttnQuery hT X_prev)
    have hA_ker : ∀ w ∈ Q,
        sepFeatureMatrix X_prev (selfAttnQuery hT X_prev) (Fin.init α) *ᵥ w.ofLp = 0 := by
      intro w hw
      ext r
      simp only [Matrix.mulVec, dotProduct, sepFeatureMatrix_apply, Fintype.sum_prod_type,
        Pi.zero_apply]
      have hrow_sum :
          (∑ a : Fin d, ∑ b : Fin d,
            (X_prev r.1 (Fin.init α r.1) a - X_prev r.1 r.2.1 a) *
              selfAttnQuery hT X_prev r.1 b * w.ofLp (a, b)) =
          ∑ a : Fin d, (X_prev r.1 (Fin.init α r.1) a - X_prev r.1 r.2.1 a) *
            ∑ b : Fin d, w.ofLp (a, b) * selfAttnQuery hT X_prev r.1 b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hrow_sum]
      exact Finset.sum_eq_zero fun a _ ↦ by rw [hw r.1 a, mul_zero]
    have hB_mem : ∀ r : {t : Fin T // t ≠ α (Fin.last n)}, WithLp.toLp 2 (B r) ∈ Q := by
      intro r i a
      change ∑ b : Fin d, B r (a, b) * selfAttnQuery hT X_prev i b = 0
      simp only [B, Matrix.of_apply]
      have hfactor :
          (∑ b : Fin d, (X_last (α (Fin.last n)) a - X_last r.1 a) * u.ofLp b *
            selfAttnQuery hT X_prev i b) =
          (X_last (α (Fin.last n)) a - X_last r.1 a) *
            (selfAttnQuery hT X_prev i ⬝ᵥ u.ofLp) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hfactor, hu_orth i, mul_zero]
    have hB_proj : B * Q.orthProjMatrix = B :=
      (Matrix.mul_orthProjMatrix_eq_self_iff_rows_mem B Q).mpr hB_mem
    have hB_rank :
        (B * Q.orthProjMatrix).rank = Fintype.card {t : Fin T // t ≠ α (Fin.last n)} := by
      rw [hB_proj]
      exact @rank_outer_block_eq_card {t : Fin T // t ≠ α (Fin.last n)} _ d
        (fun r ↦ X_last (α (Fin.last n)) - X_last r.1) u.ofLp hv_li hu_ofLp_ne
    have hfrom_rank :
        (Matrix.fromRows (sepFeatureMatrix X_prev (selfAttnQuery hT X_prev) (Fin.init α)) B).rank =
          Fintype.card (Σ i : Fin n, {t : Fin T // t ≠ Fin.init α i}) +
            Fintype.card {t : Fin T // t ≠ α (Fin.last n)} :=
      rank_fromRows_eq_add_of_orthProj _ B Q hrank_prev hA_ker hB_rank
    have hsub_eq :
        (sepFeatureMatrix X_next (selfAttnQuery hT X_next) α).submatrix (snocRowEquiv α) id =
          Matrix.fromRows (sepFeatureMatrix X_prev (selfAttnQuery hT X_prev) (Fin.init α)) B := by
      ext x p
      cases x with
      | inl r =>
        rcases r with ⟨i, r⟩
        change (X_next i.castSucc (α i.castSucc) p.1 - X_next i.castSucc r.1 p.1) *
            selfAttnQuery hT X_next i.castSucc p.2 =
          (X_prev i (Fin.init α i) p.1 - X_prev i r.1 p.1) * selfAttnQuery hT X_prev i p.2
        have hXi : X_next i.castSucc = X_prev i := by simp [X_next]
        have hqi : selfAttnQuery hT X_next i.castSucc = selfAttnQuery hT X_prev i := by
          rw [hquery_next, Fin.snoc_castSucc]
        rw [hXi, hqi]
        rfl
      | inr r =>
        change (X_next (Fin.last n) (α (Fin.last n)) p.1 - X_next (Fin.last n) r.1 p.1) *
            selfAttnQuery hT X_next (Fin.last n) p.2 =
          (X_last (α (Fin.last n)) p.1 - X_last r.1 p.1) * u.ofLp p.2
        have hXn : X_next (Fin.last n) = X_last := by simp [X_next]
        have hqn : selfAttnQuery hT X_next (Fin.last n) = u.ofLp := by
          rw [hquery_next, Fin.snoc_last]
        rw [hXn, hqn]
    refine ⟨X_next, ?_⟩
    calc
      (sepFeatureMatrix X_next (selfAttnQuery hT X_next) α).rank =
          ((sepFeatureMatrix X_next (selfAttnQuery hT X_next) α).submatrix
            (snocRowEquiv α) id).rank :=
        (rank_submatrix_equiv_left _ (snocRowEquiv α)).symm
      _ = (Matrix.fromRows (sepFeatureMatrix X_prev (selfAttnQuery hT X_prev) (Fin.init α))
            B).rank :=
        congrArg Matrix.rank hsub_eq
      _ = Fintype.card (Σ i : Fin n, {t : Fin T // t ≠ Fin.init α i}) +
            Fintype.card {t : Fin T // t ≠ α (Fin.last n)} :=
        hfrom_rank
      _ = Fintype.card (Σ i : Fin (n + 1), {t : Fin T // t ≠ α i}) := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (snocRowEquiv α)

/-- **Deterministic full-rank existence for cross-attention**: whenever `max (T - 1) n ≤ d`, for
any token selection `α : Fin n → Fin T` there exists `(X₀, z₀)` such that `sepFeatureMatrix X₀ z₀ α`
has full row rank. -/
theorem exists_sepFeatureMatrix_full_rank_crossAttn {n T d : ℕ}
    (hd : max (T - 1) n ≤ d) (α : Fin n → Fin T) :
    ∃ (X₀ : Fin n → Matrix (Fin T) (Fin d) ℝ) (z₀ : Fin n → (Fin d → ℝ)),
      (sepFeatureMatrix X₀ z₀ α).rank =
        Fintype.card (Σ i : Fin n, {t : Fin T // t ≠ α i}) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, ?_⟩
    have hempty : IsEmpty (Σ i : Fin n, {t : Fin 0 // t ≠ α i}) :=
      ⟨fun r ↦ Fin.elim0 r.2.1⟩
    rw [Fintype.card_eq_zero]
    exact Nat.le_zero.mp ((Matrix.rank_le_card_height _).trans_eq Fintype.card_eq_zero)
  · obtain ⟨X₀, hrank⟩ := exists_sepFeatureMatrix_full_rank_selfAttn hT hd α
    exact ⟨X₀, selfAttnQuery hT X₀, hrank⟩

end DeterministicFullRank

/-! ### 3. Almost-Sure Separability Under Gaussian Noise and Lebesgue Measure -/

section AlmostSureSeparability

/-- Additive entrywise perturbation of token matrices `X_init` for cross-attention. -/
def perturbCrossX {n T d : ℕ} (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ) :
    Fin n → Matrix (Fin T) (Fin d) ℝ :=
  fun i ↦ Matrix.of fun t a ↦ X_init i t a + ξ (Sum.inl (i, t, a))

/-- Additive entrywise perturbation of query vectors `z_init` for cross-attention. -/
def perturbCrossZ {n T d : ℕ} (z_init : Fin n → (Fin d → ℝ))
    (ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ) :
    Fin n → (Fin d → ℝ) :=
  fun i b ↦ z_init i b + ξ (Sum.inr (i, b))

/-- Additive entrywise perturbation of token matrices `X_init` for self-attention. -/
def perturbSelfX {n T d : ℕ} (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (g : Fin n × Fin T × Fin d → ℝ) :
    Fin n → Matrix (Fin T) (Fin d) ℝ :=
  fun i ↦ Matrix.of fun t a ↦ X_init i t a + g (i, t, a)

lemma perturbCrossX_def {n T d : ℕ} (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ) :
    perturbCrossX X_init ξ = fun i ↦ Matrix.of fun t a ↦ X_init i t a + ξ (Sum.inl (i, t, a)) :=
  rfl

@[simp, grind =]
lemma perturbCrossX_apply {n T d : ℕ} (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ) (i : Fin n) (t : Fin T) (a : Fin d) :
    perturbCrossX X_init ξ i t a = X_init i t a + ξ (Sum.inl (i, t, a)) := rfl

lemma perturbCrossZ_def {n T d : ℕ} (z_init : Fin n → (Fin d → ℝ))
    (ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ) :
    perturbCrossZ z_init ξ = fun i b ↦ z_init i b + ξ (Sum.inr (i, b)) := rfl

@[simp, grind =]
lemma perturbCrossZ_apply {n T d : ℕ} (z_init : Fin n → (Fin d → ℝ))
    (ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ) (i : Fin n) (b : Fin d) :
    perturbCrossZ z_init ξ i b = z_init i b + ξ (Sum.inr (i, b)) := rfl

lemma perturbSelfX_def {n T d : ℕ} (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (g : Fin n × Fin T × Fin d → ℝ) :
    perturbSelfX X_init g = fun i ↦ Matrix.of fun t a ↦ X_init i t a + g (i, t, a) := rfl

@[simp, grind =]
lemma perturbSelfX_apply {n T d : ℕ} (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (g : Fin n × Fin T × Fin d → ℝ) (i : Fin n) (t : Fin T) (a : Fin d) :
    perturbSelfX X_init g i t a = X_init i t a + g (i, t, a) := rfl

private lemma rank_eq_card_iff_exists_det_submatrix_ne_zero {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    M.rank = Fintype.card ι ↔ ∃ c : ι ↪ κ, (M.submatrix id c).det ≠ 0 := by
  rw [Matrix.rank_eq_card_iff_vecMul_injective, Matrix.vecMul_injective_iff,
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]

private lemma ae_measure_pi_forall_exists_separatesTokens_crossAttn {n T d : ℕ}
    (hd : max (T - 1) n ≤ d)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ) (z_init : Fin n → (Fin d → ℝ))
    (μ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → Measure ℝ)
    [∀ idx, SigmaFinite (μ idx)] [∀ idx, NullSingletonClass (μ idx)] :
    ∀ᵐ ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ ∂Measure.pi μ,
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          SeparatesTokens (perturbCrossX X_init ξ) (perturbCrossZ z_init ξ) α W := by
  classical
  refine MeasureTheory.ae_all_iff.mpr fun α ↦ ?_
  obtain ⟨X₀, z₀, hrank₀⟩ := exists_sepFeatureMatrix_full_rank_crossAttn hd α
  obtain ⟨c, hc⟩ := (rank_eq_card_iff_exists_det_submatrix_ne_zero _).mp hrank₀
  let ι_row := Σ i : Fin n, {t : Fin T // t ≠ α i}
  let ι_var := (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d)
  let M_poly : Matrix ι_row ι_row (MvPolynomial ι_var ℝ) :=
    Matrix.of fun r r' ↦
      (MvPolynomial.C (X_init r.1 (α r.1) (c r').1) +
        MvPolynomial.X (Sum.inl (r.1, α r.1, (c r').1)) -
        (MvPolynomial.C (X_init r.1 r.2.1 (c r').1) +
          MvPolynomial.X (Sum.inl (r.1, r.2.1, (c r').1)))) *
        (MvPolynomial.C (z_init r.1 (c r').2) + MvPolynomial.X (Sum.inr (r.1, (c r').2)))
  let P : MvPolynomial ι_var ℝ := M_poly.det
  have heval (ξ : ι_var → ℝ) :
      MvPolynomial.eval ξ P =
        ((sepFeatureMatrix (perturbCrossX X_init ξ) (perturbCrossZ z_init ξ) α).submatrix
          id c).det := by
    change MvPolynomial.eval ξ M_poly.det = _
    rw [(MvPolynomial.eval ξ).map_det]
    congr 1
    ext r r'
    simp [M_poly, sepFeatureMatrix, perturbCrossX, perturbCrossZ]
  let ξ₀ : ι_var → ℝ
    | Sum.inl (i, t, a) => X₀ i t a - X_init i t a
    | Sum.inr (i, b) => z₀ i b - z_init i b
  have hX₀ : perturbCrossX X_init ξ₀ = X₀ := by
    ext i t a; simp [perturbCrossX, ξ₀]
  have hz₀ : perturbCrossZ z_init ξ₀ = z₀ := by
    ext i b; simp [perturbCrossZ, ξ₀]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have h0 := heval ξ₀
    rw [hP0, map_zero, hX₀, hz₀] at h0
    exact hc h0.symm
  have hnull : Measure.pi μ {ξ : ι_var → ℝ | MvPolynomial.eval ξ P = 0} = 0 :=
    MvPolynomial.measure_pi_setOfPred_eval_eq_zero μ P hP_ne
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ξ hξ
  have hdet_ne :
      ((sepFeatureMatrix (perturbCrossX X_init ξ) (perturbCrossZ z_init ξ) α).submatrix
        id c).det ≠ 0 := by
    rw [← heval ξ]
    exact hξ
  have hrank :
      (sepFeatureMatrix (perturbCrossX X_init ξ) (perturbCrossZ z_init ξ) α).rank =
        Fintype.card ι_row :=
    (rank_eq_card_iff_exists_det_submatrix_ne_zero _).mpr ⟨c, hdet_ne⟩
  exact separatesTokens_of_sepFeatureMatrix_rank_eq hrank

private lemma ae_measure_pi_forall_exists_separatesTokens_selfAttn {n T d : ℕ}
    (hT : 0 < T) (hd : max (T - 1) n ≤ d)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (μ : Fin n × Fin T × Fin d → Measure ℝ)
    [∀ idx, SigmaFinite (μ idx)] [∀ idx, NullSingletonClass (μ idx)] :
    ∀ᵐ g : Fin n × Fin T × Fin d → ℝ ∂Measure.pi μ,
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          SeparatesTokens (perturbSelfX X_init g)
            (selfAttnQuery hT (perturbSelfX X_init g)) α W := by
  classical
  refine MeasureTheory.ae_all_iff.mpr fun α ↦ ?_
  obtain ⟨X₀, hrank₀⟩ := exists_sepFeatureMatrix_full_rank_selfAttn hT hd α
  obtain ⟨c, hc⟩ := (rank_eq_card_iff_exists_det_submatrix_ne_zero _).mp hrank₀
  let ι_row := Σ i : Fin n, {t : Fin T // t ≠ α i}
  let ι_var := Fin n × Fin T × Fin d
  let M_poly : Matrix ι_row ι_row (MvPolynomial ι_var ℝ) :=
    Matrix.of fun r r' ↦
      (MvPolynomial.C (X_init r.1 (α r.1) (c r').1) +
        MvPolynomial.X (r.1, α r.1, (c r').1) -
        (MvPolynomial.C (X_init r.1 r.2.1 (c r').1) +
          MvPolynomial.X (r.1, r.2.1, (c r').1))) *
        (MvPolynomial.C (X_init r.1 ⟨0, hT⟩ (c r').2) +
          MvPolynomial.X (r.1, ⟨0, hT⟩, (c r').2))
  let P : MvPolynomial ι_var ℝ := M_poly.det
  have heval (g : ι_var → ℝ) :
      MvPolynomial.eval g P =
        ((sepFeatureMatrix (perturbSelfX X_init g)
          (selfAttnQuery hT (perturbSelfX X_init g)) α).submatrix id c).det := by
    change MvPolynomial.eval g M_poly.det = _
    rw [(MvPolynomial.eval g).map_det]
    congr 1
    ext r r'
    simp [M_poly, sepFeatureMatrix, perturbSelfX]
  let g₀ : ι_var → ℝ := fun p ↦ X₀ p.1 p.2.1 p.2.2 - X_init p.1 p.2.1 p.2.2
  have hX₀ : perturbSelfX X_init g₀ = X₀ := by
    ext i t a; simp [perturbSelfX, g₀]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have h0 := heval g₀
    rw [hP0, map_zero, hX₀] at h0
    exact hc h0.symm
  have hnull : Measure.pi μ {g : ι_var → ℝ | MvPolynomial.eval g P = 0} = 0 :=
    MvPolynomial.measure_pi_setOfPred_eval_eq_zero μ P hP_ne
  filter_upwards [compl_mem_ae_iff.mpr hnull] with g hg
  have hdet_ne :
      ((sepFeatureMatrix (perturbSelfX X_init g)
        (selfAttnQuery hT (perturbSelfX X_init g)) α).submatrix id c).det ≠ 0 := by
    rw [← heval g]
    exact hg
  have hrank :
      (sepFeatureMatrix (perturbSelfX X_init g)
        (selfAttnQuery hT (perturbSelfX X_init g)) α).rank = Fintype.card ι_row :=
    (rank_eq_card_iff_exists_det_submatrix_ne_zero _).mpr ⟨c, hdet_ne⟩
  exact separatesTokens_of_sepFeatureMatrix_rank_eq hrank

/-- **Gaussian-perturbation separability for cross-attention**: under `max (T - 1) n ≤ d`, adding
i.i.d. centered Gaussian noise of any nonzero variance `v` to `(X_init, z_init)` yields a dataset
for which every token selection `α : Fin n → Fin T` is hard-margin separable almost surely. -/
theorem ae_gaussian_forall_exists_separatesTokens_crossAttn {n T d : ℕ}
    (hd : max (T - 1) n ≤ d)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ) (z_init : Fin n → (Fin d → ℝ))
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ
      ∂Measure.pi (fun _ ↦ gaussianReal 0 v),
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          SeparatesTokens (perturbCrossX X_init ξ) (perturbCrossZ z_init ξ) α W :=
  @ae_measure_pi_forall_exists_separatesTokens_crossAttn n T d hd X_init z_init _ _
    (fun _ ↦ nullSingletonClass_gaussianReal hv)

/-- **Gaussian-perturbation separability for self-attention**: under `0 < T` and
`max (T - 1) n ≤ d`, adding i.i.d. centered Gaussian noise of any nonzero variance `v` to `X_init`
yields a self-attention dataset (`z_i = X_i 0`) for which every token selection `α : Fin n → Fin T`
is hard-margin separable almost surely. -/
theorem ae_gaussian_forall_exists_separatesTokens_selfAttn {n T d : ℕ}
    (hT : 0 < T) (hd : max (T - 1) n ≤ d)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ g : Fin n × Fin T × Fin d → ℝ
      ∂Measure.pi (fun _ ↦ gaussianReal 0 v),
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          SeparatesTokens (perturbSelfX X_init g)
            (selfAttnQuery hT (perturbSelfX X_init g)) α W :=
  @ae_measure_pi_forall_exists_separatesTokens_selfAttn n T d hT hd X_init _ _
    (fun _ ↦ nullSingletonClass_gaussianReal hv)

private lemma volume_preserving_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) volume volume := by
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).measurable, ?_⟩
  let C : ι → Set (Set (κ → ℝ)) :=
    fun _ ↦ Set.univ.pi '' Set.univ.pi fun _ ↦ {s : Set ℝ | MeasurableSet s}
  rw [MeasureTheory.volume_pi]
  refine (Measure.pi_eq_generateFrom (C := C)
    (fun _ ↦ generateFrom_pi (α := fun _ : κ ↦ ℝ))
    (fun _ ↦ IsPiSystem.pi fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
    (fun _ ↦ Measure.FiniteSpanningSetsIn.pi fun _ ↦ volume.toFiniteSpanningSetsIn)
    (fun s hs ↦ ?_)).symm
  choose t ht_meas ht_eq using fun i ↦ hs i
  have hpre :
      (MeasurableEquiv.curry ι κ ℝ) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun p : ι × κ ↦ t p.1 p.2) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall,
      MeasurableEquiv.coe_curry]
    refine ⟨fun h i j ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h i
      rw [← ht_eq i] at hi
      exact hi j (Set.mem_univ j)
    · rw [← ht_eq i]
      exact fun j _ ↦ h i j
  rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← ht_eq i, Measure.pi_pi]

private lemma arrowCongr'_symm_apply {α₁ β₁ α₂ β₂ : Type*} [MeasurableSpace β₁]
    [MeasurableSpace β₂] (eα : α₁ ≃ α₂) (eβ : β₁ ≃ᵐ β₂) (f : α₂ → β₂) (a : α₁) :
    (MeasurableEquiv.arrowCongr' eα eβ).symm f a = eβ.symm (f (eα a)) := rfl

private def uncurry3Equiv (n T d : ℕ) :
    (Fin n × Fin T × Fin d → ℝ) ≃ᵐ (Fin n → Fin T → Fin d → ℝ) :=
  (MeasurableEquiv.curry (Fin n) (Fin T × Fin d) ℝ).trans
    (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin n))
      (MeasurableEquiv.curry (Fin T) (Fin d) ℝ))

private lemma uncurry3Equiv_symm_apply {n T d : ℕ}
    (X_raw : Fin n → Fin T → Fin d → ℝ) (i : Fin n) (t : Fin T) (a : Fin d) :
    (uncurry3Equiv n T d).symm X_raw (i, t, a) = X_raw i t a := by
  simp [uncurry3Equiv, arrowCongr'_symm_apply]

private lemma volume_preserving_uncurry3 (n T d : ℕ) :
    MeasurePreserving (uncurry3Equiv n T d) volume volume :=
  (volume_preserving_curry (Fin n) (Fin T × Fin d)).trans
    (MeasureTheory.volume_preserving_arrowCongr' (Equiv.refl (Fin n))
      (MeasurableEquiv.curry (Fin T) (Fin d) ℝ) (volume_preserving_curry (Fin T) (Fin d)))

private def uncurryCrossEquiv (n T d : ℕ) :
    ((Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ) ≃ᵐ
      (Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) ↦ ℝ)).trans
    ((uncurry3Equiv n T d).prodCongr (MeasurableEquiv.curry (Fin n) (Fin d) ℝ))

private lemma uncurryCrossEquiv_symm_inl {n T d : ℕ}
    (p : (Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ))
    (i : Fin n) (t : Fin T) (a : Fin d) :
    (uncurryCrossEquiv n T d).symm p (Sum.inl (i, t, a)) = p.1 i t a :=
  uncurry3Equiv_symm_apply p.1 i t a

private lemma uncurryCrossEquiv_symm_inr {n T d : ℕ}
    (p : (Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ))
    (i : Fin n) (b : Fin d) :
    (uncurryCrossEquiv n T d).symm p (Sum.inr (i, b)) = p.2 i b :=
  rfl

private lemma volume_preserving_uncurryCross (n T d : ℕ) :
    MeasurePreserving (uncurryCrossEquiv n T d) volume volume :=
  (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _).trans
    ((volume_preserving_uncurry3 n T d).prod (volume_preserving_curry (Fin n) (Fin d)))

/-- **Lebesgue almost-everywhere separability for cross-attention**: under `max (T - 1) n ≤ d`,
for Lebesgue-almost-every dataset `(X, z)` in `(Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ)`,
every token selection `α : Fin n → Fin T` is hard-margin separable. -/
theorem ae_volume_forall_exists_separatesTokens_crossAttn {n T d : ℕ}
    (hd : max (T - 1) n ≤ d) :
    ∀ᵐ p : (Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ) ∂volume,
      let X : Fin n → Matrix (Fin T) (Fin d) ℝ := fun i ↦ Matrix.of (p.1 i)
      let z : Fin n → (Fin d → ℝ) := p.2
      ∀ α : Fin n → Fin T, ∃ W : Matrix (Fin d) (Fin d) ℝ, SeparatesTokens X z α W := by
  have hae :
      ∀ᵐ ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ ∂volume,
        ∀ α : Fin n → Fin T,
          ∃ W : Matrix (Fin d) (Fin d) ℝ,
            SeparatesTokens (perturbCrossX 0 ξ) (perturbCrossZ 0 ξ) α W := by
    rw [MeasureTheory.volume_pi]
    exact ae_measure_pi_forall_exists_separatesTokens_crossAttn hd 0 0 _
  filter_upwards [(volume_preserving_uncurryCross n T d).symm.quasiMeasurePreserving.ae hae] with
    p hp
  dsimp only
  intro α
  have hX : perturbCrossX 0 ((uncurryCrossEquiv n T d).symm p) = fun i ↦ Matrix.of (p.1 i) := by
    ext i t a
    simp [perturbCrossX, uncurryCrossEquiv_symm_inl]
  have hz : perturbCrossZ 0 ((uncurryCrossEquiv n T d).symm p) = p.2 := by
    ext i b
    simp [perturbCrossZ, uncurryCrossEquiv_symm_inr]
  obtain ⟨W, hW⟩ := hp α
  rw [hX, hz] at hW
  exact ⟨W, hW⟩

/-- **Lebesgue almost-everywhere separability for self-attention**: under `0 < T` and
`max (T - 1) n ≤ d`, for Lebesgue-almost-every input sequence family `X`, every token selection
`α : Fin n → Fin T` is hard-margin separable in self-attention (`z_i = X_i 0`). -/
theorem ae_volume_forall_exists_separatesTokens_selfAttn {n T d : ℕ}
    (hT : 0 < T) (hd : max (T - 1) n ≤ d) :
    ∀ᵐ X_raw : Fin n → Fin T → Fin d → ℝ ∂volume,
      let X : Fin n → Matrix (Fin T) (Fin d) ℝ := fun i ↦ Matrix.of (X_raw i)
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ, SeparatesTokens X (selfAttnQuery hT X) α W := by
  have hae :
      ∀ᵐ g : Fin n × Fin T × Fin d → ℝ ∂volume,
        ∀ α : Fin n → Fin T,
          ∃ W : Matrix (Fin d) (Fin d) ℝ,
            SeparatesTokens (perturbSelfX 0 g) (selfAttnQuery hT (perturbSelfX 0 g)) α W := by
    rw [MeasureTheory.volume_pi]
    exact ae_measure_pi_forall_exists_separatesTokens_selfAttn hT hd 0 _
  filter_upwards [(volume_preserving_uncurry3 n T d).symm.quasiMeasurePreserving.ae hae] with
    X_raw hX_raw
  dsimp only
  intro α
  have hX : perturbSelfX 0 ((uncurry3Equiv n T d).symm X_raw) = fun i ↦ Matrix.of (X_raw i) := by
    ext i t a
    simp [perturbSelfX, uncurry3Equiv_symm_apply]
  obtain ⟨W, hW⟩ := hX_raw α
  rw [hX] at hW
  exact ⟨W, hW⟩

private def svmConstraintVec {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (α : Fin n → Fin T)
    (r : Σ i : Fin n, {t : Fin T // t ≠ α i}) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (X r.1 (α r.1) - X r.1 r.2.1) (z r.1)

private lemma separatesTokens_iff_forall_inner {n T d : ℕ}
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (α : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) :
    SeparatesTokens X z α W ↔
      ∀ r : Σ i : Fin n, {t : Fin T // t ≠ α i}, 1 ≤ ⟪svmConstraintVec X z α r, W⟫_ℝ := by
  rw [separatesTokens_iff_frobenius]
  exact ⟨fun h r ↦ h r.1 r.2.1 r.2.2, fun h i t ht ↦ h ⟨i, ⟨t, ht⟩⟩⟩

private lemma isNormRankSVM_iff_isHardMarginOptimal {n T d : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℝ → ℝ) (m : ℕ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (α : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) :
    IsNormRankSVM φ m X z α W ↔
      Optimization.IsHardMarginOptimal φ {W' : Matrix (Fin d) (Fin d) ℝ | W'.rank ≤ m}
        (svmConstraintVec X z α) W := by
  rw [isNormRankSVM_iff, Optimization.isHardMarginOptimal_iff]
  simp only [Optimization.mem_hardMarginSet, Set.mem_ofPred_eq, separatesTokens_iff_forall_inner,
    and_assoc, and_imp]

/-- Feasibility of `SeparatesTokens` implies existence of an `(Att-SVM)` minimizer. -/
theorem exists_isAttSVM_of_exists_separatesTokens {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} (hfeas : ∃ W, SeparatesTokens X z α W) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsAttSVM X z α W := by
  have hfeas' :
      Optimization.HardMarginFeasible {W : Matrix (Fin d) (Fin d) ℝ | W.rank ≤ d}
        (svmConstraintVec X z α) := by
    obtain ⟨W, hW⟩ := hfeas
    exact ⟨W, W.rank_le_width, (separatesTokens_iff_forall_inner X z α W).mp hW⟩
  obtain ⟨W₀, hopt⟩ :=
    Matrix.exists_isHardMarginOptimal_rank_le d continuous_norm
      ⟨1, zero_lt_one, fun W ↦ by simp⟩ hfeas'
  rw [← isNormRankSVM_iff_isHardMarginOptimal,
    isNormRankSVM_frobenius_of_le X z α W₀ le_rfl] at hopt
  exact ⟨W₀, hopt⟩

/-- When `d ≤ m`, feasibility of `SeparatesTokens` implies existence of a rank-`≤ m` separating
matrix (`(◇-SVM)` feasibility). -/
theorem exists_rank_le_separatesTokens_of_le {n T d m : ℕ} (hm : d ≤ m)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} (hfeas : ∃ W, SeparatesTokens X z α W) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, W.rank ≤ m ∧ SeparatesTokens X z α W := by
  obtain ⟨W, hW⟩ := hfeas
  exact ⟨W, W.rank_le_width.trans hm, hW⟩

/-- When `d ≤ m`, feasibility of `SeparatesTokens` implies attainment of `(◇-SVM)` for any
continuous linearly coercive objective `φ`. -/
theorem exists_isNormRankSVM_of_le {n T d m : ℕ} (hm : d ≤ m)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : ∃ c > 0, ∀ W : Matrix (Fin d) (Fin d) ℝ, c * ‖W‖ ≤ φ W)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} (hfeas : ∃ W, SeparatesTokens X z α W) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsNormRankSVM φ m X z α W := by
  have hfeas' :
      Optimization.HardMarginFeasible {W : Matrix (Fin d) (Fin d) ℝ | W.rank ≤ m}
        (svmConstraintVec X z α) := by
    obtain ⟨W, hrank, hW⟩ := exists_rank_le_separatesTokens_of_le hm hfeas
    exact ⟨W, hrank, (separatesTokens_iff_forall_inner X z α W).mp hW⟩
  obtain ⟨W₀, hopt⟩ := Matrix.exists_isHardMarginOptimal_rank_le m hφ_cont hφ_coerc hfeas'
  exact ⟨W₀, (isNormRankSVM_iff_isHardMarginOptimal φ m X z α W₀).mpr hopt⟩

/-- When `d ≤ m`, feasibility of `SeparatesTokens` implies attainment of `(◇-SVM)` for any
continuous positive-definite positively-homogeneous objective `φ` (such as any matrix norm). -/
theorem exists_isNormRankSVM_of_posHom {n T d m : ℕ} (hm : d ≤ m)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_pos : ∀ W : Matrix (Fin d) (Fin d) ℝ, W ≠ 0 → 0 < φ W)
    (hφ_hom : ∀ (c : ℝ) (W : Matrix (Fin d) (Fin d) ℝ), 0 ≤ c → φ (c • W) = c * φ W)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} (hfeas : ∃ W, SeparatesTokens X z α W) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsNormRankSVM φ m X z α W := by
  have hfeas' :
      Optimization.HardMarginFeasible {W : Matrix (Fin d) (Fin d) ℝ | W.rank ≤ m}
        (svmConstraintVec X z α) := by
    obtain ⟨W, hrank, hW⟩ := exists_rank_le_separatesTokens_of_le hm hfeas
    exact ⟨W, hrank, (separatesTokens_iff_forall_inner X z α W).mp hW⟩
  obtain ⟨W₀, hopt⟩ := Matrix.exists_isHardMarginOptimal_rank_le m hφ_cont
    (Optimization.exists_pos_mul_norm_le_of_continuous_posHom hφ_cont hφ_pos hφ_hom) hfeas'
  exact ⟨W₀, (isNormRankSVM_iff_isHardMarginOptimal φ m X z α W₀).mpr hopt⟩

/-- When `d ≤ m`, feasibility of `SeparatesTokens` implies attainment of `(Att-SVM_*)`. -/
theorem exists_isAttSVMStar_of_dim_le {n T d m : ℕ} (hm : d ≤ m)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} (hfeas : ∃ W, SeparatesTokens X z α W) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsAttSVMStar m X z α W := by
  simp_rw [← isNormRankSVM_nuclearNorm X z α]
  exact exists_isNormRankSVM_of_le hm Matrix.continuous_nuclearNorm
    ⟨1, zero_lt_one, fun W ↦ by simpa using Matrix.frobenius_norm_le_nuclearNorm W⟩ hfeas

/-- **Gaussian-perturbation `(Att-SVM)` feasibility for cross-attention**: under
`max (T - 1) n ≤ d`, adding i.i.d. centered Gaussian noise of nonzero variance `v` to
`(X_init, z_init)` yields `(Att-SVM)` attainment for every token choice `α` almost surely. -/
theorem ae_gaussian_isAttSVM_crossAttn {n T d : ℕ} (hd : max (T - 1) n ≤ d)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ) (z_init : Fin n → (Fin d → ℝ))
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ
      ∂Measure.pi (fun _ ↦ gaussianReal 0 v),
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          IsAttSVM (perturbCrossX X_init ξ) (perturbCrossZ z_init ξ) α W := by
  filter_upwards [ae_gaussian_forall_exists_separatesTokens_crossAttn hd X_init z_init hv] with
    ξ hξ α
  exact exists_isAttSVM_of_exists_separatesTokens (hξ α)

/-- **Gaussian-perturbation `(Att-SVM)` feasibility for self-attention**: under `0 < T` and
`max (T - 1) n ≤ d`, adding i.i.d. centered Gaussian noise of nonzero variance `v` to `X_init`
yields `(Att-SVM)` attainment for every token choice `α` almost surely. -/
theorem ae_gaussian_isAttSVM_selfAttn {n T d : ℕ} (hT : 0 < T) (hd : max (T - 1) n ≤ d)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ g : Fin n × Fin T × Fin d → ℝ
      ∂Measure.pi (fun _ ↦ gaussianReal 0 v),
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          IsAttSVM (perturbSelfX X_init g) (selfAttnQuery hT (perturbSelfX X_init g)) α W := by
  filter_upwards [ae_gaussian_forall_exists_separatesTokens_selfAttn hT hd X_init hv] with g hg α
  exact exists_isAttSVM_of_exists_separatesTokens (hg α)

/-- **Gaussian-perturbation `(◇-SVM)` feasibility for cross-attention**: under `max (T - 1) n ≤ d`
and `m = d`, adding i.i.d. centered Gaussian noise of nonzero variance `v` to `(X_init, z_init)`
yields `(◇-SVM)` feasibility (and attainment for any continuous linearly coercive objective `φ`) for
every token choice `α` almost surely. -/
theorem ae_gaussian_isNormRankSVM_crossAttn {n T d m : ℕ} (hm : m = d) (hd : max (T - 1) n ≤ d)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : ∃ c > 0, ∀ W : Matrix (Fin d) (Fin d) ℝ, c * ‖W‖ ≤ φ W)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ) (z_init : Fin n → (Fin d → ℝ))
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ
      ∂Measure.pi (fun _ ↦ gaussianReal 0 v),
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          IsNormRankSVM φ m (perturbCrossX X_init ξ) (perturbCrossZ z_init ξ) α W := by
  subst hm
  filter_upwards [ae_gaussian_forall_exists_separatesTokens_crossAttn hd X_init z_init hv] with
    ξ hξ α
  exact exists_isNormRankSVM_of_le le_rfl hφ_cont hφ_coerc (hξ α)

/-- **Gaussian-perturbation `(◇-SVM)` feasibility for self-attention**: under `0 < T`,
`max (T - 1) n ≤ d`, and `m = d`, adding i.i.d. centered Gaussian noise of nonzero variance `v` to
`X_init` yields `(◇-SVM)` feasibility (and attainment for any continuous linearly coercive objective
`φ`) for every token choice `α` almost surely. -/
theorem ae_gaussian_isNormRankSVM_selfAttn {n T d m : ℕ} (hT : 0 < T) (hm : m = d)
    (hd : max (T - 1) n ≤ d)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : ∃ c > 0, ∀ W : Matrix (Fin d) (Fin d) ℝ, c * ‖W‖ ≤ φ W)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ g : Fin n × Fin T × Fin d → ℝ
      ∂Measure.pi (fun _ ↦ gaussianReal 0 v),
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          IsNormRankSVM φ m (perturbSelfX X_init g)
            (selfAttnQuery hT (perturbSelfX X_init g)) α W := by
  subst hm
  filter_upwards [ae_gaussian_forall_exists_separatesTokens_selfAttn hT hd X_init hv] with g hg α
  exact exists_isNormRankSVM_of_le le_rfl hφ_cont hφ_coerc (hg α)

/-- **Gaussian-perturbation `(◇-SVM)` attainment for positive-definite positively-homogeneous
objectives (cross-attention)**: applies to any norm objective `φ` on `Matrix (Fin d) (Fin d) ℝ`.
-/
theorem ae_gaussian_isNormRankSVM_posHom_crossAttn {n T d m : ℕ} (hm : m = d)
    (hd : max (T - 1) n ≤ d)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_pos : ∀ W : Matrix (Fin d) (Fin d) ℝ, W ≠ 0 → 0 < φ W)
    (hφ_hom : ∀ (c : ℝ) (W : Matrix (Fin d) (Fin d) ℝ), 0 ≤ c → φ (c • W) = c * φ W)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ) (z_init : Fin n → (Fin d → ℝ))
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ ξ : (Fin n × Fin T × Fin d) ⊕ (Fin n × Fin d) → ℝ
      ∂Measure.pi (fun _ ↦ gaussianReal 0 v),
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          IsNormRankSVM φ m (perturbCrossX X_init ξ) (perturbCrossZ z_init ξ) α W :=
  ae_gaussian_isNormRankSVM_crossAttn hm hd hφ_cont
    (Optimization.exists_pos_mul_norm_le_of_continuous_posHom hφ_cont hφ_pos hφ_hom)
    X_init z_init hv

/-- **Gaussian-perturbation `(◇-SVM)` attainment for positive-definite positively-homogeneous
objectives (self-attention)**: applies to any norm objective `φ` on `Matrix (Fin d) (Fin d) ℝ`.
-/
theorem ae_gaussian_isNormRankSVM_posHom_selfAttn {n T d m : ℕ} (hT : 0 < T) (hm : m = d)
    (hd : max (T - 1) n ≤ d)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_pos : ∀ W : Matrix (Fin d) (Fin d) ℝ, W ≠ 0 → 0 < φ W)
    (hφ_hom : ∀ (c : ℝ) (W : Matrix (Fin d) (Fin d) ℝ), 0 ≤ c → φ (c • W) = c * φ W)
    (X_init : Fin n → Matrix (Fin T) (Fin d) ℝ)
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ g : Fin n × Fin T × Fin d → ℝ
      ∂Measure.pi (fun _ ↦ gaussianReal 0 v),
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          IsNormRankSVM φ m (perturbSelfX X_init g)
            (selfAttnQuery hT (perturbSelfX X_init g)) α W :=
  ae_gaussian_isNormRankSVM_selfAttn hT hm hd hφ_cont
    (Optimization.exists_pos_mul_norm_le_of_continuous_posHom hφ_cont hφ_pos hφ_hom)
    X_init hv

/-- **Lebesgue almost-everywhere `(Att-SVM)` feasibility**: under `max (T - 1) n ≤ d`, for
Lebesgue-almost-every dataset `(X, z)`, `(Att-SVM)` attains a minimizer for every `α`. -/
theorem ae_volume_isAttSVM_crossAttn {n T d : ℕ} (hd : max (T - 1) n ≤ d) :
    ∀ᵐ p : (Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ) ∂volume,
      let X : Fin n → Matrix (Fin T) (Fin d) ℝ := fun i ↦ Matrix.of (p.1 i)
      let z : Fin n → (Fin d → ℝ) := p.2
      ∀ α : Fin n → Fin T, ∃ W : Matrix (Fin d) (Fin d) ℝ, IsAttSVM X z α W := by
  filter_upwards [ae_volume_forall_exists_separatesTokens_crossAttn hd] with p hp
  dsimp only
  intro α
  exact exists_isAttSVM_of_exists_separatesTokens (hp α)

/-- **Lebesgue almost-everywhere `(◇-SVM)` feasibility**: under `max (T - 1) n ≤ d` and `m = d`,
for Lebesgue-almost-every dataset `(X, z)`, `(◇-SVM)` attains a minimizer for every `α`. -/
theorem ae_volume_isNormRankSVM_crossAttn {n T d m : ℕ} (hm : m = d) (hd : max (T - 1) n ≤ d)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : ∃ c > 0, ∀ W : Matrix (Fin d) (Fin d) ℝ, c * ‖W‖ ≤ φ W) :
    ∀ᵐ p : (Fin n → Fin T → Fin d → ℝ) × (Fin n → Fin d → ℝ) ∂volume,
      let X : Fin n → Matrix (Fin T) (Fin d) ℝ := fun i ↦ Matrix.of (p.1 i)
      let z : Fin n → (Fin d → ℝ) := p.2
      ∀ α : Fin n → Fin T, ∃ W : Matrix (Fin d) (Fin d) ℝ, IsNormRankSVM φ m X z α W := by
  subst hm
  filter_upwards [ae_volume_forall_exists_separatesTokens_crossAttn hd] with p hp
  dsimp only
  intro α
  exact exists_isNormRankSVM_of_le le_rfl hφ_cont hφ_coerc (hp α)

/-- **Lebesgue almost-everywhere `(Att-SVM)` feasibility (self-attention)**: under `0 < T` and
`max (T - 1) n ≤ d`, for Lebesgue-almost-every input sequence family `X`, `(Att-SVM)` attains a
minimizer for every `α` in self-attention (`z_i = X_i 0`). -/
theorem ae_volume_isAttSVM_selfAttn {n T d : ℕ} (hT : 0 < T) (hd : max (T - 1) n ≤ d) :
    ∀ᵐ X_raw : Fin n → Fin T → Fin d → ℝ ∂volume,
      let X : Fin n → Matrix (Fin T) (Fin d) ℝ := fun i ↦ Matrix.of (X_raw i)
      ∀ α : Fin n → Fin T, ∃ W : Matrix (Fin d) (Fin d) ℝ, IsAttSVM X (selfAttnQuery hT X) α W := by
  filter_upwards [ae_volume_forall_exists_separatesTokens_selfAttn hT hd] with X_raw hX_raw
  dsimp only
  intro α
  exact exists_isAttSVM_of_exists_separatesTokens (hX_raw α)

/-- **Lebesgue almost-everywhere `(◇-SVM)` feasibility (self-attention)**: under `0 < T`,
`max (T - 1) n ≤ d`, and `m = d`, for Lebesgue-almost-every input sequence family `X`, `(◇-SVM)`
attains a minimizer for every `α` in self-attention (`z_i = X_i 0`). -/
theorem ae_volume_isNormRankSVM_selfAttn {n T d m : ℕ} (hT : 0 < T) (hm : m = d)
    (hd : max (T - 1) n ≤ d)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : ∃ c > 0, ∀ W : Matrix (Fin d) (Fin d) ℝ, c * ‖W‖ ≤ φ W) :
    ∀ᵐ X_raw : Fin n → Fin T → Fin d → ℝ ∂volume,
      let X : Fin n → Matrix (Fin T) (Fin d) ℝ := fun i ↦ Matrix.of (X_raw i)
      ∀ α : Fin n → Fin T,
        ∃ W : Matrix (Fin d) (Fin d) ℝ, IsNormRankSVM φ m X (selfAttnQuery hT X) α W := by
  subst hm
  filter_upwards [ae_volume_forall_exists_separatesTokens_selfAttn hT hd] with X_raw hX_raw
  dsimp only
  intro α
  exact exists_isNormRankSVM_of_le le_rfl hφ_cont hφ_coerc (hX_raw α)

end AlmostSureSeparability

/-! ### 4. Low-Rank and Row-Space Structure of Attention SVMs -/

section LowRankStructure

private lemma mem_span_toLp_iff_mem_span {n d : ℕ} (z : Fin n → (Fin d → ℝ)) (w : Fin d → ℝ) :
    WithLp.toLp 2 w ∈ Submodule.span ℝ (Set.range fun i : Fin n ↦ WithLp.toLp 2 (z i)) ↔
      w ∈ Submodule.span ℝ (Set.range z) := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · exact Submodule.span_induction
      (p := fun (y : EuclideanSpace ℝ (Fin d)) _ ↦ y.ofLp ∈ Submodule.span ℝ (Set.range z))
      (fun _ hy ↦ by rcases hy with ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.zero_mem _)
      (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv)
      (fun c _ _ hu ↦ Submodule.smul_mem _ c hu) hw
  · induction hw using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c _ _ hu => exact Submodule.smul_mem _ c hu

/-- Projecting the rows of `W` onto `span({z_i}_{i=1}^n)` preserves `SeparatesTokens`. -/
theorem separatesTokens_mul_orthProjMatrix_span {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : SeparatesTokens X z α W) :
    SeparatesTokens X z α
      (W * (Submodule.span ℝ (Set.range fun i : Fin n ↦ WithLp.toLp 2 (z i))).orthProjMatrix) := by
  intro i t ht
  have hmul :
      (W * (Submodule.span ℝ (Set.range fun j : Fin n ↦ WithLp.toLp 2 (z j))).orthProjMatrix) *ᵥ
        z i = W *ᵥ z i :=
    Matrix.mul_orthProjMatrix_span_mulVec W (fun j : Fin n ↦ WithLp.toLp 2 (z j)) i
  rw [hmul]
  exact hW i t ht

/-- Any optimal solution `W` of `(Att-SVM)` is invariant under right multiplication by the
orthogonal projector onto `span({z_i}_{i=1}^n)`. -/
theorem isAttSVM_mul_orthProjMatrix_span_eq_self {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVM X z α W) :
    W * (Submodule.span ℝ (Set.range fun i : Fin n ↦ WithLp.toLp 2 (z i))).orthProjMatrix = W := by
  let S := Submodule.span ℝ (Set.range fun i : Fin n ↦ WithLp.toLp 2 (z i))
  have hP := S.isOrthogonalProjMatrix_orthProjMatrix
  have hnorm_le : ‖W * S.orthProjMatrix‖ ≤ ‖W‖ := Matrix.frobenius_norm_mul_orthProj_le W hP
  have hnorm_ge : ‖W‖ ≤ ‖W * S.orthProjMatrix‖ :=
    hW.2 (W * S.orthProjMatrix) (separatesTokens_mul_orthProjMatrix_span hW.1)
  exact (Matrix.frobenius_norm_mul_orthProj_eq_iff W hP).mp (le_antisymm hnorm_le hnorm_ge)

/-- Any optimal solution `W` of `(Att-SVM_*)` is invariant under right multiplication by the
orthogonal projector onto `span({z_i}_{i=1}^n)`. -/
theorem isAttSVMStar_mul_orthProjMatrix_span_eq_self {n T d m : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVMStar m X z α W) :
    W * (Submodule.span ℝ (Set.range fun i : Fin n ↦ WithLp.toLp 2 (z i))).orthProjMatrix = W := by
  let S := Submodule.span ℝ (Set.range fun i : Fin n ↦ WithLp.toLp 2 (z i))
  have hP := S.isOrthogonalProjMatrix_orthProjMatrix
  have hrank : (W * S.orthProjMatrix).rank ≤ m :=
    (Matrix.rank_mul_le_left W S.orthProjMatrix).trans hW.1
  have hnorm_le : Matrix.nuclearNorm (W * S.orthProjMatrix) ≤ Matrix.nuclearNorm W :=
    Matrix.nuclearNorm_mul_orthProj_le W hP
  have hnorm_ge : Matrix.nuclearNorm W ≤ Matrix.nuclearNorm (W * S.orthProjMatrix) :=
    hW.2.2 (W * S.orthProjMatrix) hrank (separatesTokens_mul_orthProjMatrix_span hW.2.1)
  exact (Matrix.nuclearNorm_mul_orthProj_eq_iff W hP).mp (le_antisymm hnorm_le hnorm_ge)

/-- Every row of an `(Att-SVM)` solution `W` lies in `span({z_i}_{i=1}^n)`. -/
theorem IsAttSVM.rows_mem_span {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVM X z α W) (j : Fin d) :
    W j ∈ Submodule.span ℝ (Set.range z) := by
  rw [← mem_span_toLp_iff_mem_span]
  exact (Matrix.mul_orthProjMatrix_eq_self_iff_rows_mem W _).mp
    (isAttSVM_mul_orthProjMatrix_span_eq_self hW) j

/-- The row space of an `(Att-SVM)` solution `W` is contained in `span({z_i}_{i=1}^n)`. -/
theorem IsAttSVM.rowSpace_le_span {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVM X z α W) :
    LinearMap.range Wᵀ.mulVecLin ≤ Submodule.span ℝ (Set.range z) := by
  rintro _ ⟨y, rfl⟩
  have heq : Wᵀ *ᵥ y = ∑ j : Fin d, y j • W j := by
    ext k
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.mulVecLin_apply, heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (y j) (hW.rows_mem_span j)

/-- Any optimal solution of `(Att-SVM)` has rank at most `n`. -/
theorem IsAttSVM.rank_le {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVM X z α W) : W.rank ≤ n := by
  rw [← isAttSVM_mul_orthProjMatrix_span_eq_self hW]
  exact (Matrix.rank_mul_orthProjMatrix_span_le_card W
    (fun i : Fin n ↦ WithLp.toLp 2 (z i))).trans_eq (Fintype.card_fin n)

/-- Any optimal solution of `(Att-SVM)` has rank at most `min n d`. -/
theorem IsAttSVM.rank_le_min {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVM X z α W) : W.rank ≤ min n d :=
  le_min hW.rank_le W.rank_le_width

/-- Every row of an `(Att-SVM_*)` solution `W` lies in `span({z_i}_{i=1}^n)`. -/
theorem IsAttSVMStar.rows_mem_span {n T d m : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVMStar m X z α W) (j : Fin d) :
    W j ∈ Submodule.span ℝ (Set.range z) := by
  rw [← mem_span_toLp_iff_mem_span]
  exact (Matrix.mul_orthProjMatrix_eq_self_iff_rows_mem W _).mp
    (isAttSVMStar_mul_orthProjMatrix_span_eq_self hW) j

/-- The row space of an `(Att-SVM_*)` solution `W` is contained in `span({z_i}_{i=1}^n)`. -/
theorem IsAttSVMStar.rowSpace_le_span {n T d m : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVMStar m X z α W) :
    LinearMap.range Wᵀ.mulVecLin ≤ Submodule.span ℝ (Set.range z) := by
  rintro _ ⟨y, rfl⟩
  have heq : Wᵀ *ᵥ y = ∑ j : Fin d, y j • W j := by
    ext k
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.mulVecLin_apply, heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (y j) (hW.rows_mem_span j)

/-- Any optimal solution of `(Att-SVM_*)` has rank at most `n`. -/
theorem IsAttSVMStar.rank_le {n T d m : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVMStar m X z α W) : W.rank ≤ n := by
  rw [← isAttSVMStar_mul_orthProjMatrix_span_eq_self hW]
  exact (Matrix.rank_mul_orthProjMatrix_span_le_card W
    (fun i : Fin n ↦ WithLp.toLp 2 (z i))).trans_eq (Fintype.card_fin n)

/-- Any optimal solution of `(Att-SVM_*)` has rank at most `min n d`. -/
theorem IsAttSVMStar.rank_le_min {n T d m : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : IsAttSVMStar m X z α W) : W.rank ≤ min n d :=
  le_min hW.rank_le W.rank_le_width

/-- Any optimal factorized solution `(K, Q)` of `(KQ-SVM)` has `(K * Qᵀ).rank ≤ n`. -/
theorem IsKQSVM.rank_le {n T d m : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {α : Fin n → Fin T} {K Q : Matrix (Fin d) (Fin m) ℝ}
    (hKQ : IsKQSVM m X z α K Q) : (K * Qᵀ).rank ≤ n :=
  ((isKQSVM_iff_isAttSVMStar X z α K Q).mp hKQ).1.rank_le

end LowRankStructure

/-! ### 5. Rank-Constrained vs. Convex Nuclear-Norm Attention SVMs -/

section RankConstrainedVsConvex

/-- If the rank-`m` nuclear-norm SVM solution set `{W | IsAttSVMStar m X z opt W}` and the
convex (`m = d`) nuclear-norm SVM solution set `{W | IsAttSVMStar d X z opt W}` have nonempty
intersection, then their optimal nuclear norms coincide and every rank-`m` optimal solution is
also optimal for the convex problem. -/
theorem isAttSVMStar_convex_eq_of_nonempty {n T d m : ℕ}
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T)
    (hne : ({W | IsAttSVMStar m X z opt W} ∩ {W | IsAttSVMStar d X z opt W}).Nonempty) :
    (∀ W₁ ∈ {W | IsAttSVMStar m X z opt W}, ∀ W₂ ∈ {W | IsAttSVMStar d X z opt W},
      Matrix.nuclearNorm W₁ = Matrix.nuclearNorm W₂) ∧
      {W | IsAttSVMStar m X z opt W} ⊆ {W | IsAttSVMStar d X z opt W} := by
  obtain ⟨W₀, hW₀_star, hW₀_cvx⟩ := hne
  have hval_star (W₁ : Matrix (Fin d) (Fin d) ℝ) (hW₁ : IsAttSVMStar m X z opt W₁) :
      Matrix.nuclearNorm W₁ = Matrix.nuclearNorm W₀ :=
    le_antisymm (hW₁.2.2 W₀ hW₀_star.1 hW₀_star.2.1) (hW₀_star.2.2 W₁ hW₁.1 hW₁.2.1)
  have hval_cvx (W₂ : Matrix (Fin d) (Fin d) ℝ) (hW₂ : IsAttSVMStar d X z opt W₂) :
      Matrix.nuclearNorm W₂ = Matrix.nuclearNorm W₀ :=
    le_antisymm (hW₂.2.2 W₀ hW₀_cvx.1 hW₀_cvx.2.1) (hW₀_cvx.2.2 W₂ hW₂.1 hW₂.2.1)
  refine ⟨fun W₁ hW₁ W₂ hW₂ ↦ (hval_star W₁ hW₁).trans (hval_cvx W₂ hW₂).symm,
    fun W₁ hW₁ ↦ ⟨W₁.rank_le_width, hW₁.2.1, fun W' hW'_rank hW'_sep ↦ ?_⟩⟩
  rw [hval_star W₁ hW₁]
  exact hW₀_cvx.2.2 W' hW'_rank hW'_sep

private theorem isAttSVMStar_convex_subset_of_forall_rank_le {n T d m : ℕ}
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T)
    (hrank : ∀ W ∈ {W | IsAttSVMStar d X z opt W}, W.rank ≤ m) :
    {W | IsAttSVMStar d X z opt W} ⊆ {W | IsAttSVMStar m X z opt W} := by
  intro W hW
  exact ⟨hrank W hW, hW.2.1, fun W' _ hW'_sep ↦ hW.2.2 W' W'.rank_le_width hW'_sep⟩

/-- If every optimal solution of the convex (`m = d`) nuclear-norm attention SVM has rank at most
`m`, then the rank-constrained (`rank ≤ m`) and convex solution sets coincide. -/
theorem isAttSVMStar_eq_convex_of_forall_rank_le {n T d m : ℕ}
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T)
    (hrank : ∀ W ∈ {W | IsAttSVMStar d X z opt W}, W.rank ≤ m) :
    {W | IsAttSVMStar m X z opt W} = {W | IsAttSVMStar d X z opt W} := by
  have hsub := isAttSVMStar_convex_subset_of_forall_rank_le X z opt hrank
  refine le_antisymm (fun W₁ hW₁ ↦ ?_) hsub
  obtain ⟨W₀, hW₀_cvx⟩ := exists_isAttSVMStar_of_dim_le le_rfl ⟨W₁, hW₁.2.1⟩
  exact (isAttSVMStar_convex_eq_of_nonempty X z opt ⟨W₀, hsub hW₀_cvx, hW₀_cvx⟩).2 hW₁

/-- Whenever `min n d ≤ m` (in particular whenever `n ≤ m`), the rank-constrained (`rank ≤ m`)
and convex (`m = d`) nuclear-norm attention SVM solution sets coincide. -/
theorem isAttSVMStar_eq_convex_of_le {n T d m : ℕ} (hm : min n d ≤ m)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) :
    {W | IsAttSVMStar m X z opt W} = {W | IsAttSVMStar d X z opt W} :=
  isAttSVMStar_eq_convex_of_forall_rank_le X z opt fun _ hW ↦ hW.rank_le_min.trans hm

/-- Whenever `min n d ≤ m` (in particular whenever `n ≤ m`) and `SeparatesTokens X z opt` is
feasible, `(Att-SVM_*)` at rank bound `m` attains an optimal solution. -/
theorem exists_isAttSVMStar_of_le {n T d m : ℕ} (hm : min n d ≤ m)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} (hfeas : ∃ W, SeparatesTokens X z opt W) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, IsAttSVMStar m X z opt W := by
  obtain ⟨W₀, hW₀⟩ := exists_isAttSVMStar_of_dim_le (hm := le_rfl) hfeas
  refine ⟨W₀, ?_⟩
  change W₀ ∈ {W | IsAttSVMStar m X z opt W}
  rw [isAttSVMStar_eq_convex_of_le hm X z opt]
  exact hW₀

end RankConstrainedVsConvex

end Papers.arxiv_2308_16898
