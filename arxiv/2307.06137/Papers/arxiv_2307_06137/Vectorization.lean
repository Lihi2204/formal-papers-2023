module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v1), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06137.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Half-Vectorization, Exact Contraction, and Quadratic Gradient Structure

Formalization of the Appendix C half-vectorization operators (`vechStar`, `vechStarInv`,
`vecStar`, `vecStarInv`) for `arXiv:2307.06137v1`, together with dimension formulas,
discrepancy counterexamples, the exact contraction identity for `mCriterion`, and the Fréchet
derivative and Hessian factorization of `mCriterion`.

## Main declarations

- **Cardinalities & Appendix C discrepancies**: `card_freeAugIdx`, `card_freeAugIdx_prod`,
  `errata_appendix_c_vecStar_dim_counterexample`, `errata_appendix_c_vecStar_dim_one`,
  `errata_appendix_c_index_range_counterexample`.
- **Linear equivalences**: `xiSpaceEquivFreeAugIdx`, `identBasicTensorEquiv`, together with
  left/right inverse and linearity lemmas for `vechStarInv` and `vecStarInv`.
- **Contraction & inner-product matrix**: `vechStar_gammaAugMat_vecStarInv_vechStarInv`,
  `gammaLin_vecStarInv_vechStarInv`, `mCriterion_eq_xiNormSq_vechStarInv`, `refInnerMatrix`,
  `refInnerMatrix_isSymm`, `refInnerMatrix_posDef`, `mCriterion_eq_dotProduct_mulVec`,
  `offDiagWeight`, `refInnerMatrix_zero_one_eq_diagonal`.
- **Gradient & affine Hessian form**: `mCriterionGrad`, `hasFDerivAt_mCriterion`,
  `mCriterionGrad_sub_eq_toEuclideanCLM`.
-/

public section

noncomputable section

open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2307_06137

/-! ### 1. Cardinalities and Appendix C Discrepancies -/

private def freeAugIdxEquivSigma (d : ℕ) : freeAugIdx d ≃ Σ p : Fin d, Fin (p.1 + 2) where
  toFun idx := ⟨idx.1.1, ⟨idx.1.2.1, Nat.lt_succ_of_le idx.2⟩⟩
  invFun pj :=
    ⟨(pj.1, ⟨pj.2.1, by have := pj.1.2; have := pj.2.2; omega⟩), Nat.le_of_lt_succ pj.2.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Fin.ext rfl))
  right_inv _ := Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

private lemma two_mul_card_freeAugIdx (d : ℕ) :
    2 * Fintype.card (freeAugIdx d) = d * (d + 3) := by
  rw [Fintype.card_congr (freeAugIdxEquivSigma d), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      have hsum : (2 * ∑ i : Fin d, ((i.castSucc : Fin (d + 1)).1 + 2)) = d * (d + 3) := by
        simpa [Fin.val_castSucc] using ih
      rw [hsum]
      simp [Fin.val_last]; ring

/-- The half-vectorization index set `freeAugIdx d` has cardinality $d(d+3)/2$. -/
theorem card_freeAugIdx (d : ℕ) : Fintype.card (freeAugIdx d) = d * (d + 3) / 2 := by
  rw [← two_mul_card_freeAugIdx d, Nat.mul_div_right _ (by decide)]

/-- The tensor-vectorization index set `freeAugIdx d₁ × freeAugIdx d₂` has cardinality
$d_1(d_1+3)d_2(d_2+3)/4$. -/
theorem card_freeAugIdx_prod (d₁ d₂ : ℕ) :
    Fintype.card (freeAugIdx d₁ × freeAugIdx d₂) = d₁ * (d₁ + 3) * d₂ * (d₂ + 3) / 4 := by
  rw [Fintype.card_prod]
  have h4 : 4 * (Fintype.card (freeAugIdx d₁) * Fintype.card (freeAugIdx d₂)) =
      d₁ * (d₁ + 3) * d₂ * (d₂ + 3) := by
    calc 4 * (Fintype.card (freeAugIdx d₁) * Fintype.card (freeAugIdx d₂))
        = (2 * Fintype.card (freeAugIdx d₁)) * (2 * Fintype.card (freeAugIdx d₂)) := by ring
      _ = d₁ * (d₁ + 3) * d₂ * (d₂ + 3) := by
          rw [two_mul_card_freeAugIdx d₁, two_mul_card_freeAugIdx d₂]; ring
  rw [← h4, Nat.mul_div_right _ (by decide)]

/-- Appendix C dimension discrepancy: for all $d_1, d_2 \ge 1$, the source formula
$d_1(d_1+1)d_2(d_2+1)/4$ is strictly smaller than the true parameter dimension. -/
theorem errata_appendix_c_vecStar_dim_counterexample {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    d₁ * (d₁ + 1) * d₂ * (d₂ + 1) / 4 < Fintype.card (freeAugIdx d₁ × freeAugIdx d₂) := by
  rw [card_freeAugIdx_prod]
  have h1 : d₁ * (d₁ + 1) * d₂ * (d₂ + 1) + 4 ≤ d₁ * (d₁ + 3) * d₂ * (d₂ + 3) := by
    have hdiff : d₁ * (d₁ + 3) * d₂ * (d₂ + 3) =
        d₁ * (d₁ + 1) * d₂ * (d₂ + 1) + 2 * d₁ * d₂ * (d₁ + d₂ + 4) := by ring
    have hge : 4 ≤ 2 * d₁ * d₂ * (d₁ + d₂ + 4) := by
      have hm : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁ hd₂
      nlinarith
    omega
  have hdiv : (d₁ * (d₁ + 1) * d₂ * (d₂ + 1) + 4) / 4 ≤
      d₁ * (d₁ + 3) * d₂ * (d₂ + 3) / 4 := Nat.div_le_div_right h1
  rw [Nat.add_div_right _ (by decide)] at hdiv
  omega

/-- Concrete $d_1 = d_2 = 1$ dimension mismatch in Appendix C ($1 \ne 4$). -/
theorem errata_appendix_c_vecStar_dim_one :
    1 * (1 + 1) * 1 * (1 + 1) / 4 = 1 ∧ Fintype.card (freeAugIdx 1 × freeAugIdx 1) = 4 := by
  refine ⟨by decide, ?_⟩
  rw [card_freeAugIdx_prod]

/-- Appendix C index-range discrepancy: at $d_2 = 1$, $1 \le r \le d_2,\, r + 2 \le s \le d_2 + 1$
(`rs.1.1 + 1 < rs.2.1`) is empty, whereas `freeAugIdx 1` has cardinality $2$. -/
theorem errata_appendix_c_index_range_counterexample :
    IsEmpty {rs : Fin 1 × Fin 2 // rs.1.1 + 1 < rs.2.1} ∧ Fintype.card (freeAugIdx 1) = 2 := by
  refine ⟨⟨fun ⟨⟨r, s⟩, hrs⟩ ↦ ?_⟩, ?_⟩
  · omega
  · rw [card_freeAugIdx]

/-! ### 2. Half-Vectorization Bijections and Linear Equivalences -/

@[simp]
theorem vechStar_xiToAugMat_vechStarInv {d : ℕ} (z : freeAugIdx d → ℝ) :
    vechStar (xiToAugMat (vechStarInv z)) = z := by
  funext ⟨⟨p, q⟩, hq⟩
  rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
  · simp [vechStar_apply, xiToAugMat_zero_col, vechStarInv_a]
  · simp [vechStar_apply, xiToAugMat_succ_col, vechStarInv_V_of_le z (Nat.le_of_succ_le_succ hq)]

@[simp]
theorem vechStarInv_V_of_lt {d : ℕ} (z : freeAugIdx d → ℝ) {r s : Fin d} (hrs : r.1 < s.1) :
    (vechStarInv z).V r s = z ⟨(s, r.succ), Nat.succ_le_succ hrs.le⟩ := by
  have hsym : (vechStarInv z).V r s = (vechStarInv z).V s r :=
    congrFun (congrFun (vechStarInv z).symm.eq s) r
  rw [hsym, vechStarInv_V_of_le z hrs.le]

@[simp]
theorem vechStarInv_vechStar_xiToAugMat {d : ℕ} (x : XiSpace d) :
    vechStarInv (vechStar (xiToAugMat x)) = x := by
  ext p
  · simp [vechStarInv_a, vechStar_apply, xiToAugMat_zero_col]
  · rename_i q
    by_cases hqp : q.1 ≤ p.1
    · simp [vechStarInv_V_of_le _ hqp, vechStar_apply, xiToAugMat_succ_col]
    · have hlt : p.1 < q.1 := Nat.lt_of_not_ge hqp
      have hsym : x.V q p = x.V p q := congrFun (congrFun x.symm.eq p) q
      simp [vechStarInv_V_of_lt _ hlt, vechStar_apply, xiToAugMat_succ_col, hsym]

/-- Linear equivalence $\mathrm{vech}^* : \Xi_d \xrightarrow{\sim} \mathbb{R}^{d(d+3)/2}$. -/
@[nolint defsWithUnderscore]
def xiSpaceEquivFreeAugIdx (d : ℕ) : XiSpace d ≃ₗ[ℝ] (freeAugIdx d → ℝ) where
  toFun x := vechStar (xiToAugMat x)
  invFun := vechStarInv
  left_inv := vechStarInv_vechStar_xiToAugMat
  right_inv := vechStar_xiToAugMat_vechStarInv
  map_add' x y := by
    ext ⟨⟨p, q⟩, hq⟩
    rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩ <;> simp
  map_smul' c x := by
    ext ⟨⟨p, q⟩, hq⟩
    rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩ <;> simp

@[simp]
theorem xiSpaceEquivFreeAugIdx_apply (d : ℕ) (x : XiSpace d) :
    xiSpaceEquivFreeAugIdx d x = vechStar (xiToAugMat x) := by rfl

@[simp]
theorem xiSpaceEquivFreeAugIdx_symm_apply (d : ℕ) (z : freeAugIdx d → ℝ) :
    (xiSpaceEquivFreeAugIdx d).symm z = vechStarInv z := by
  rfl

@[simp]
theorem vechStarInv_zero (d : ℕ) : vechStarInv (0 : freeAugIdx d → ℝ) = 0 := by
  rw [← xiSpaceEquivFreeAugIdx_symm_apply, map_zero]

theorem vechStarInv_add {d : ℕ} (z₁ z₂ : freeAugIdx d → ℝ) :
    vechStarInv (z₁ + z₂) = vechStarInv z₁ + vechStarInv z₂ := by
  simp only [← xiSpaceEquivFreeAugIdx_symm_apply, map_add]

theorem vechStarInv_smul {d : ℕ} (c : ℝ) (z : freeAugIdx d → ℝ) :
    vechStarInv (c • z) = c • vechStarInv z := by
  simp only [← xiSpaceEquivFreeAugIdx_symm_apply, map_smul]

theorem vechStarInv_sub {d : ℕ} (z₁ z₂ : freeAugIdx d → ℝ) :
    vechStarInv (z₁ - z₂) = vechStarInv z₁ - vechStarInv z₂ := by
  simp only [← xiSpaceEquivFreeAugIdx_symm_apply, map_sub]

private lemma vecStarInv_apply_eq {d₁ d₂ : ℕ} (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ)
    (p : Fin d₁) (q : Fin (d₁ + 1)) (r : Fin d₂) (s : Fin (d₂ + 1)) :
    vecStarInv θ p q r s =
      if hq : q.1 ≤ p.1 + 1 then
        Fin.cases (θ (⟨(p, q), hq⟩, ⟨(r, 0), Nat.zero_le _⟩))
          (fun j ↦ if hj : j.1 ≤ r.1 then
              θ (⟨(p, q), hq⟩, ⟨(r, j.succ), Nat.succ_le_succ hj⟩)
            else θ (⟨(p, q), hq⟩, ⟨(j, r.succ), Nat.succ_le_succ (Nat.le_of_not_ge hj)⟩))
          s
      else 0 := rfl

@[simp]
theorem vecStar_vecStarInv {d₁ d₂ : ℕ} (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) :
    vecStar (vecStarInv θ) = θ := by
  funext ⟨⟨⟨p, q⟩, hqp⟩, ⟨⟨r, s⟩, hrs⟩⟩
  rw [vecStar_apply, vecStarInv_apply_eq]; simp only [hqp, ↓reduceDIte]
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
  · rfl
  · have hjr : j.1 ≤ r.1 := Nat.le_of_succ_le_succ hrs
    have hjr' : j ≤ r := hjr
    simp [hjr']

theorem vecStarInv_vecStar {d₁ d₂ : ℕ} {B : Tensor4 d₁ d₂} (hB : IsIdentBasicTensor B) :
    vecStarInv (vecStar B) = B := by
  funext p q r s; rw [vecStarInv_apply_eq]
  by_cases hqp : q.1 ≤ p.1 + 1
  · simp only [hqp, ↓reduceDIte]
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
    · simp [vecStar_apply]
    · simp only [Fin.cases_succ]
      by_cases hj : j.1 ≤ r.1
      · rw [dite_eq_left_of_eq_true (eq_true hj)]; simp [vecStar_apply]
      · rw [dite_eq_right_of_eq_false (eq_false hj)]; simp [vecStar_apply, (hB.1 p q r j).symm]
  · simp [hqp, (hB.2 p q r s (Nat.lt_of_not_ge hqp)).symm]

/-- Additive commutative group structure on the identifiable basic tensor subspace
$\mathcal{B}^*$. -/
@[nolint defsWithUnderscore]
scoped instance instAddCommGroupIdentBasicTensor {d₁ d₂ : ℕ} :
    AddCommGroup {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
  let _ : Zero {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
    ⟨⟨0, fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩⟩
  let _ : Add {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
    ⟨fun B₁ B₂ ↦ ⟨B₁.1 + B₂.1, fun p q r s ↦ by simp [B₁.2.1 p q r s, B₂.2.1 p q r s],
      fun p q r s hq ↦ by simp [B₁.2.2 p q r s hq, B₂.2.2 p q r s hq]⟩⟩
  let _ : Neg {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
    ⟨fun B ↦ ⟨-B.1, fun p q r s ↦ by simp [B.2.1 p q r s],
      fun p q r s h ↦ by simp [B.2.2 p q r s h]⟩⟩
  let _ : Sub {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
    ⟨fun B₁ B₂ ↦ ⟨B₁.1 - B₂.1, fun p q r s ↦ by simp [B₁.2.1 p q r s, B₂.2.1 p q r s],
      fun p q r s hq ↦ by simp [B₁.2.2 p q r s hq, B₂.2.2 p q r s hq]⟩⟩
  let _ : SMul ℕ {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
    ⟨fun n B ↦ ⟨n • B.1, fun p q r s ↦ by simp [B.2.1 p q r s],
      fun p q r s hq ↦ by simp [B.2.2 p q r s hq]⟩⟩
  let _ : SMul ℤ {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
    ⟨fun n B ↦ ⟨n • B.1, fun p q r s ↦ by simp [B.2.1 p q r s],
      fun p q r s hq ↦ by simp [B.2.2 p q r s hq]⟩⟩
  Subtype.coe_injective.addCommGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on the identifiable basic tensor subspace $\mathcal{B}^*$. -/
@[nolint defsWithUnderscore]
scoped instance instModuleIdentBasicTensor {d₁ d₂ : ℕ} :
    Module ℝ {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
  let _ : SMul ℝ {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} :=
    ⟨fun c B ↦ ⟨c • B.1, fun p q r s ↦ by simp [B.2.1 p q r s],
      fun p q r s hq ↦ by simp [B.2.2 p q r s hq]⟩⟩
  Subtype.coe_injective.module ℝ
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

private lemma coe_zero_identBasicTensor {d₁ d₂ : ℕ} :
    ((0 : {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B}) : Tensor4 d₁ d₂) = 0 := by rfl

private lemma coe_add_identBasicTensor {d₁ d₂ : ℕ}
    (B₁ B₂ : {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B}) :
    ((B₁ + B₂ : {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B}) : Tensor4 d₁ d₂) = B₁.1 + B₂.1 := by
  rfl

private lemma coe_smul_identBasicTensor {d₁ d₂ : ℕ} (c : ℝ)
    (B : {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B}) :
    ((c • B : {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B}) : Tensor4 d₁ d₂) = c • B.1 := by rfl

/-- Linear equivalence $\mathrm{vec}^* : \mathcal{B}^* \xrightarrow{\sim}
\mathbb{R}^{d_1(d_1+3)d_2(d_2+3)/4}$. -/
@[nolint defsWithUnderscore]
def identBasicTensorEquiv (d₁ d₂ : ℕ) :
    {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B} ≃ₗ[ℝ] (freeAugIdx d₁ × freeAugIdx d₂ → ℝ) where
  toFun B := vecStar B.1
  invFun θ := ⟨vecStarInv θ, vecStarInv_isIdentBasicTensor θ⟩
  left_inv B := Subtype.ext (vecStarInv_vecStar B.2)
  right_inv θ := vecStar_vecStarInv θ
  map_add' B₁ B₂ := by ext ⟨i₁, i₂⟩; simp [coe_add_identBasicTensor]
  map_smul' c B := by ext ⟨i₁, i₂⟩; simp [coe_smul_identBasicTensor]

@[simp]
theorem identBasicTensorEquiv_apply (d₁ d₂ : ℕ)
    (B : {B : Tensor4 d₁ d₂ // IsIdentBasicTensor B}) :
    identBasicTensorEquiv d₁ d₂ B = vecStar B.1 := by
  rfl

@[simp]
theorem identBasicTensorEquiv_symm_apply (d₁ d₂ : ℕ) (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) :
    ((identBasicTensorEquiv d₁ d₂).symm θ).1 = vecStarInv θ := by
  rfl

@[simp]
theorem vecStarInv_zero (d₁ d₂ : ℕ) : vecStarInv (0 : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) = 0 := by
  rw [← identBasicTensorEquiv_symm_apply, map_zero, coe_zero_identBasicTensor]

theorem vecStarInv_add {d₁ d₂ : ℕ} (θ₁ θ₂ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) :
    vecStarInv (θ₁ + θ₂) = vecStarInv θ₁ + vecStarInv θ₂ := by
  simp only [← identBasicTensorEquiv_symm_apply, map_add, coe_add_identBasicTensor]

theorem vecStarInv_smul {d₁ d₂ : ℕ} (c : ℝ) (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) :
    vecStarInv (c • θ) = c • vecStarInv θ := by
  simp only [← identBasicTensorEquiv_symm_apply, map_smul, coe_smul_identBasicTensor]

/-! ### 3. Exact Contraction Identity and Reference Inner-Product Matrix -/

private lemma sum_freeAugIdx_eq {d : ℕ} (g : freeAugIdx d → ℝ) :
    (∑ p : Fin d, ∑ q : Fin (d + 1), if h : q.1 ≤ p.1 + 1 then g ⟨(p, q), h⟩ else 0) =
      ∑ idx : freeAugIdx d, g idx := by
  rw [← Fintype.sum_prod_type']
  let s := Finset.univ.filter fun pq : Fin d × Fin (d + 1) ↦ pq.2.1 ≤ pq.1.1 + 1
  rw [(Finset.sum_subset (Finset.filter_subset _ _) fun pq _ hpq ↦ by
    have hpq' : ¬ pq.2.1 ≤ pq.1.1 + 1 := fun h ↦ hpq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hpq']).symm]
  exact (Finset.sum_bij (fun (idx : freeAugIdx d) _ ↦ idx.1)
    (fun idx _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun pq hpq ↦ ⟨⟨pq, (Finset.mem_filter.mp hpq).2⟩, Finset.mem_univ _, rfl⟩)
    (fun idx _ ↦ by rw [dite_eq_left_of_eq_true (eq_true idx.2)])).symm

/-- Exact half-vectorized contraction identity: upper-triangular entries of `xiToAugMat`
multiply against zero entries of `vecStarInv θ`, leaving no factor of $2$. -/
theorem vechStar_gammaAugMat_vecStarInv_vechStarInv {d₁ d₂ : ℕ}
    (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) (zX : freeAugIdx d₁ → ℝ) (idx₂ : freeAugIdx d₂) :
    vechStar (gammaAugMat (vecStarInv θ) (vechStarInv zX)) idx₂ =
      ∑ idx₁ : freeAugIdx d₁, zX idx₁ * θ (idx₁, idx₂) := by
  rcases idx₂ with ⟨⟨r, s⟩, hrs⟩
  simp only [vechStar_apply, gammaAugMat_def, tensorContract₂_apply]
  have hterm (p : Fin d₁) (q : Fin (d₁ + 1)) :
      xiToAugMat (vechStarInv zX) p q * vecStarInv θ p q r s =
        if hq : q.1 ≤ p.1 + 1 then zX ⟨(p, q), hq⟩ * θ (⟨(p, q), hq⟩, ⟨(r, s), hrs⟩) else 0 := by
    rw [vecStarInv_apply_eq]
    by_cases hq : q.1 ≤ p.1 + 1
    · have hz : xiToAugMat (vechStarInv zX) p q = zX ⟨(p, q), hq⟩ := by
        simpa [vechStar_apply] using congrFun (vechStar_xiToAugMat_vechStarInv zX) ⟨(p, q), hq⟩
      simp only [hq, ↓reduceDIte, hz]
      rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
      · rfl
      · have hjr : j.1 ≤ r.1 := Nat.le_of_succ_le_succ hrs
        have hjr' : j ≤ r := hjr
        simp [hjr']
    · simp [hq]
  simp_rw [hterm]
  exact sum_freeAugIdx_eq fun idx₁ ↦ zX idx₁ * θ (idx₁, ⟨(r, s), hrs⟩)

private lemma xiToAugMat_gammaLin {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B)
    (X : XiSpace d₁) : xiToAugMat (gammaLin B hB X) = gammaAugMat B X := by
  ext r s; rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩ <;>
    simp [xiToAugMat_zero_col, xiToAugMat_succ_col, gammaLin_a, gammaLin_V]

theorem gammaLin_vecStarInv_vechStarInv {d₁ d₂ : ℕ}
    (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) (zX : freeAugIdx d₁ → ℝ) :
    gammaLin (vecStarInv θ) (vecStarInv_isBasicTensor θ) (vechStarInv zX) =
      vechStarInv (fun idx₂ ↦ ∑ idx₁ : freeAugIdx d₁, zX idx₁ * θ (idx₁, idx₂)) := by
  rw [← vechStarInv_vechStar_xiToAugMat
    (gammaLin (vecStarInv θ) (vecStarInv_isBasicTensor θ) (vechStarInv zX)), xiToAugMat_gammaLin]
  congr 1; funext idx₂; exact vechStar_gammaAugMat_vecStarInv_vechStarInv θ zX idx₂

theorem mCriterion_eq_xiNormSq_vechStarInv {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ)
    (zX : freeAugIdx d₁ → ℝ) (zY : freeAugIdx d₂ → ℝ) :
    mCriterion m₂Star S₂Star θ zX zY =
      xiNormSq m₂Star S₂Star
        (vechStarInv (fun idx₂ ↦ zY idx₂ - ∑ idx₁ : freeAugIdx d₁, zX idx₁ * θ (idx₁, idx₂))) := by
  rw [mCriterion_def, gammaLin_vecStarInv_vechStarInv, ← vechStarInv_sub]; rfl

/-- Gram matrix of `xiInner m₂Star S₂Star` in the `vechStarInv` coordinate basis of
`freeAugIdx d₂`. -/
@[nolint defsWithUnderscore]
def refInnerMatrix {d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) : Matrix (freeAugIdx d₂) (freeAugIdx d₂) ℝ :=
  Matrix.of fun i j ↦
    xiInner m₂Star S₂Star (vechStarInv (Pi.single i 1)) (vechStarInv (Pi.single j 1))

theorem refInnerMatrix_def {d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) :
    refInnerMatrix m₂Star S₂Star = Matrix.of fun i j ↦
      xiInner m₂Star S₂Star (vechStarInv (Pi.single i 1)) (vechStarInv (Pi.single j 1)) := by
  rfl

@[simp]
theorem refInnerMatrix_apply {d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (i j : freeAugIdx d₂) :
    refInnerMatrix m₂Star S₂Star i j =
      xiInner m₂Star S₂Star (vechStarInv (Pi.single i 1)) (vechStarInv (Pi.single j 1)) := by
  rfl

private def xiInnerBilin {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) : XiSpace d →ₗ[ℝ] XiSpace d →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := xiInner mStar SStar x
      map_add' y z := by
        simp only [xiInner_def, XiSpace.add_a, XiSpace.add_V, map_add, LinearMap.add_apply,
          Matrix.mul_add, Matrix.trace_add]
        have hv : (y.a + z.a) + (y.V.toEuclideanLin mStar + z.V.toEuclideanLin mStar) =
            (y.a + y.V.toEuclideanLin mStar) + (z.a + z.V.toEuclideanLin mStar) := by abel
        rw [hv, inner_add_right]; ring
      map_smul' c y := by
        simp only [xiInner_def, XiSpace.smul_a, XiSpace.smul_V, map_smul, LinearMap.smul_apply,
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← smul_add, inner_smul_right,
          RingHom.id_apply]
        ring }
  map_add' x y := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, xiInner_def, XiSpace.add_a,
      XiSpace.add_V, map_add, LinearMap.add_apply, Matrix.add_mul, Matrix.trace_add]
    have hv : (x.a + y.a) + (x.V.toEuclideanLin mStar + y.V.toEuclideanLin mStar) =
        (x.a + x.V.toEuclideanLin mStar) + (y.a + y.V.toEuclideanLin mStar) := by abel
    rw [hv, inner_add_left]; ring
  map_smul' c x := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, xiInner_def,
      XiSpace.smul_a, XiSpace.smul_V, map_smul, LinearMap.smul_apply, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, ← smul_add, inner_smul_left, RCLike.conj_to_real,
      RingHom.id_apply]
    ring

private lemma fun_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) :
    u = ∑ i : ι, u i • Pi.single i (1 : ℝ) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply]

theorem xiInner_vechStarInv {d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (u v : freeAugIdx d₂ → ℝ) :
    xiInner m₂Star S₂Star (vechStarInv u) (vechStarInv v) =
      u ⬝ᵥ (refInnerMatrix m₂Star S₂Star) *ᵥ v := by
  have hrep (w : freeAugIdx d₂ → ℝ) :
      vechStarInv w = ∑ i : freeAugIdx d₂, w i • vechStarInv (Pi.single i 1) := by
    conv_lhs => rw [fun_eq_sum_single w, ← xiSpaceEquivFreeAugIdx_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ vechStarInv_smul _ _
  change xiInnerBilin m₂Star S₂Star (vechStarInv u) (vechStarInv v) = _
  rw [hrep u, hrep v, map_sum, map_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_smul,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change v j * (u i * refInnerMatrix m₂Star S₂Star i j) =
    u i * (refInnerMatrix m₂Star S₂Star i j * v j)
  ring

theorem refInnerMatrix_isSymm {d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂ : S₂Star.IsSymm) :
    (refInnerMatrix m₂Star S₂Star).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, refInnerMatrix_apply, xiInner_def, real_inner_comm]
  congr 1
  set x := vechStarInv (Pi.single j (1 : ℝ))
  set y := vechStarInv (Pi.single i (1 : ℝ))
  calc (x.V * S₂Star * y.V).trace = ((x.V * S₂Star * y.V)ᵀ).trace :=
        (Matrix.trace_transpose _).symm
    _ = (y.V * S₂Star * x.V).trace := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc, y.symm.eq, x.symm.eq, hS₂.eq]

theorem refInnerMatrix_posDef {d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂ : S₂Star.PosDef) :
    (refInnerMatrix m₂Star S₂Star).PosDef := by
  have hSymm : (refInnerMatrix m₂Star S₂Star).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      (refInnerMatrix_isSymm m₂Star (Matrix.isHermitian_iff_isSymm.mp hS₂.isHermitian))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun u hu ↦ ?_
  set x := vechStarInv u
  have hquad : star u ⬝ᵥ (refInnerMatrix m₂Star S₂Star) *ᵥ u = xiNormSq m₂Star S₂Star x := by
    simp only [star_trivial]; rw [← xiInner_vechStarInv, xiInner_def, xiNormSq_def,
      real_inner_self_eq_norm_sq]
  rw [hquad, xiNormSq_def]
  have htr_eq : (x.V * S₂Star * x.V).trace = ∑ p : Fin d₂, x.V p ⬝ᵥ S₂Star *ᵥ x.V p := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hsym : x.V r p = x.V p r := congrFun (congrFun x.symm.eq p) r
    rw [hsym]; ring
  have htr_nn : ∀ p : Fin d₂, 0 ≤ x.V p ⬝ᵥ S₂Star *ᵥ x.V p := fun p ↦ by
    simpa only [star_trivial] using hS₂.posSemidef.dotProduct_mulVec_nonneg (x.V p)
  rw [htr_eq]
  by_cases hV : x.V = 0
  · have ha : x.a ≠ 0 := fun ha0 ↦ by
      have hx0 : x = 0 := XiSpace.ext ha0 hV
      have hxu : vechStar (xiToAugMat x) = u := vechStar_xiToAugMat_vechStarInv u
      have hxzero : vechStar (xiToAugMat (0 : XiSpace d₂)) = 0 := by
        ext ⟨⟨p, q⟩, hq⟩
        rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩ <;>
          simp [vechStar_apply, xiToAugMat_zero_col, xiToAugMat_succ_col]
      rw [hx0, hxzero] at hxu
      exact hu hxu.symm
    have hnorm : 0 < ‖x.a + x.V.toEuclideanLin m₂Star‖ ^ 2 := by
      rw [hV, map_zero, LinearMap.zero_apply, add_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr ha)
    exact add_pos_of_pos_of_nonneg hnorm (Finset.sum_nonneg fun p _ ↦ htr_nn p)
  · obtain ⟨p, hp⟩ : ∃ p : Fin d₂, x.V p ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hV (funext hnone)
    have hpos : 0 < x.V p ⬝ᵥ S₂Star *ᵥ x.V p := by
      simpa only [star_trivial] using hS₂.dotProduct_mulVec_pos hp
    have htr_pos : 0 < ∑ q : Fin d₂, x.V q ⬝ᵥ S₂Star *ᵥ x.V q :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun q _ ↦ htr_nn q) (Finset.mem_univ p))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) htr_pos

theorem mCriterion_eq_dotProduct_mulVec {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ)
    (zX : freeAugIdx d₁ → ℝ) (zY : freeAugIdx d₂ → ℝ) :
    mCriterion m₂Star S₂Star θ zX zY =
      (fun idx₂ ↦ zY idx₂ - ∑ idx₁ : freeAugIdx d₁, zX idx₁ * θ (idx₁, idx₂)) ⬝ᵥ
        (refInnerMatrix m₂Star S₂Star) *ᵥ
        (fun idx₂ ↦ zY idx₂ - ∑ idx₁ : freeAugIdx d₁, zX idx₁ * θ (idx₁, idx₂)) := by
  rw [mCriterion_eq_xiNormSq_vechStarInv, ← xiInner_vechStarInv, xiInner_def, xiNormSq_def,
    real_inner_self_eq_norm_sq]

/-- Coordinate multiplicity weight in the Frobenius inner product on symmetric augmented
matrices: $1$ on the mean column and covariance diagonal, $2$ on strictly subdiagonal entries. -/
@[nolint defsWithUnderscore]
def offDiagWeight {d₂ : ℕ} (idx : freeAugIdx d₂) : ℝ :=
  if idx.1.2.1 = 0 ∨ idx.1.2.1 = idx.1.1.1 + 1 then 1 else 2

theorem offDiagWeight_def {d₂ : ℕ} (idx : freeAugIdx d₂) :
    offDiagWeight idx = if idx.1.2.1 = 0 ∨ idx.1.2.1 = idx.1.1.1 + 1 then 1 else 2 := by
  rfl

@[simp]
theorem offDiagWeight_zero_col {d₂ : ℕ} (r : Fin d₂) :
    offDiagWeight ⟨(r, 0), Nat.zero_le _⟩ = 1 := by simp [offDiagWeight_def]

@[simp]
theorem offDiagWeight_diag {d₂ : ℕ} (r : Fin d₂) :
    offDiagWeight ⟨(r, r.succ), le_rfl⟩ = 1 := by simp [offDiagWeight_def]

@[simp]
theorem offDiagWeight_subdiag {d₂ : ℕ} {r j : Fin d₂} (hj : j.1 < r.1) :
    offDiagWeight ⟨(r, j.succ), Nat.succ_le_succ hj.le⟩ = 2 := by
  rw [offDiagWeight_def]
  simp [hj.ne]

private lemma xiInner_zero_one_vechStarInv {d₂ : ℕ} (u v : freeAugIdx d₂ → ℝ) :
    xiInner (0 : EuclideanSpace ℝ (Fin d₂)) (1 : Matrix (Fin d₂) (Fin d₂) ℝ)
      (vechStarInv u) (vechStarInv v) =
      ∑ idx : freeAugIdx d₂, offDiagWeight idx * (u idx * v idx) := by
  rw [xiInner_def]
  simp only [map_zero, add_zero, Matrix.mul_one, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, vechStarInv_a, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  let F : Fin d₂ → Fin d₂ → ℝ := fun p q ↦
    if h : q.1 ≤ p.1 then u ⟨(p, q.succ), Nat.succ_le_succ h⟩ * v ⟨(p, q.succ), Nat.succ_le_succ h⟩
    else 0
  have hpt (p q : Fin d₂) :
      (vechStarInv u).V p q * (vechStarInv v).V q p + (if p = q then F p p else 0) =
        F p q + F q p := by
    have hsym : (vechStarInv v).V q p = (vechStarInv v).V p q :=
      congrFun (congrFun (vechStarInv v).symm.eq p) q
    rw [hsym]
    rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
    · have h1 : q ≤ p := hlt.le
      have h2 : ¬ p ≤ q := not_le.mpr hlt
      have hne : p ≠ q := fun h ↦ hlt.ne (congrArg Fin.val h).symm
      simp [F, h1, h2, hne]
    · have hqp : q = p := Fin.ext heq; subst hqp; simp [F]
    · have h1 : ¬ q ≤ p := not_le.mpr hgt
      have h2 : p ≤ q := hgt.le
      have hne : p ≠ q := fun h ↦ hgt.ne (congrArg Fin.val h)
      simp [F, h1, h2, hne, vechStarInv_V_of_lt _ hgt]
  have hV_sum : (∑ p : Fin d₂, ∑ q : Fin d₂, (vechStarInv u).V p q * (vechStarInv v).V q p) +
      ∑ p : Fin d₂, F p p = 2 * ∑ p : Fin d₂, ∑ q : Fin d₂, F p q := by
    calc (∑ p, ∑ q, (vechStarInv u).V p q * (vechStarInv v).V q p) + ∑ p, F p p
        = ∑ p, ∑ q, ((vechStarInv u).V p q * (vechStarInv v).V q p +
            if p = q then F p p else 0) := by simp [Finset.sum_add_distrib]
      _ = ∑ p, ∑ q, (F p q + F q p) :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hpt p q
      _ = 2 * ∑ p, ∑ q, F p q := by
            simp_rw [Finset.sum_add_distrib]
            rw [Finset.sum_comm (f := fun p q ↦ F q p)]; ring
  have hRHS : ∑ idx : freeAugIdx d₂, offDiagWeight idx * (u idx * v idx) =
      (∑ p : Fin d₂, v ⟨(p, 0), Nat.zero_le _⟩ * u ⟨(p, 0), Nat.zero_le _⟩) +
        (2 * (∑ p : Fin d₂, ∑ j : Fin d₂, F p j) - ∑ p : Fin d₂, F p p) := by
    rw [← sum_freeAugIdx_eq fun idx ↦ offDiagWeight idx * (u idx * v idx)]
    simp_rw [Fin.sum_univ_succ]; rw [Finset.sum_add_distrib]; congr 1
    · exact Finset.sum_congr rfl fun p _ ↦ by
        simp [mul_comm]
    · have hsub (p j : Fin d₂) : (if h : (j.succ : ℕ) ≤ p.1 + 1 then
            offDiagWeight ⟨(p, j.succ), h⟩ * (u ⟨(p, j.succ), h⟩ * v ⟨(p, j.succ), h⟩)
          else 0) = 2 * F p j - if j = p then F p j else 0 := by
        by_cases hj : j.1 ≤ p.1
        · rcases eq_or_lt_of_le hj with hjp | hjp
          · have hj' : j = p := Fin.ext hjp; subst hj'; simp [F]; ring
          · have hjne : j ≠ p := Fin.ne_of_val_ne hjp.ne
            simp [F, hjp, hjne, show j ≤ p from hj]
        · have hjne : j ≠ p := fun h ↦ hj (by rw [h])
          have hnot' : ¬ j ≤ p := hj
          simp [F, hnot', hjne]
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  linarith

theorem refInnerMatrix_zero_one_eq_diagonal {d₂ : ℕ} :
    refInnerMatrix (0 : EuclideanSpace ℝ (Fin d₂)) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) =
      Matrix.diagonal offDiagWeight := by
  ext i j
  rw [refInnerMatrix_apply, xiInner_zero_one_vechStarInv, Matrix.diagonal_apply]
  have hterm (idx : freeAugIdx d₂) :
      offDiagWeight idx * ((Pi.single (M := fun _ ↦ ℝ) i 1 idx) *
        (Pi.single (M := fun _ ↦ ℝ) j 1 idx)) =
        if idx = i ∧ i = j then offDiagWeight i else 0 := by
    by_cases hi : idx = i <;> by_cases hij : i = j
    · subst hi hij; simp
    · subst hi; simp [hij]
    · simp [Pi.single_apply, hi]
    · simp [Pi.single_apply, hi]
  simp_rw [hterm]
  by_cases hij : i = j <;> simp [hij]

/-! ### 4. Gradient, Fréchet Derivative, and Affine Hessian Identity -/

/-- Exact gradient $\nabla_\theta m_\theta(x, y)$ of `mCriterion` with respect to
$\theta \in \mathbb{R}^{d_1(d_1+3)d_2(d_2+3)/4}$ (under symmetric `S₂Star`). -/
@[nolint defsWithUnderscore]
def mCriterionGrad {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    (x : EuclideanSpace ℝ (freeAugIdx d₁)) (y : EuclideanSpace ℝ (freeAugIdx d₂)) :
    EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂) :=
  WithLp.toLp 2 fun idx ↦ -2 * x.ofLp idx.1 * ((refInnerMatrix m₂Star S₂Star) *ᵥ
    (fun j ↦ y.ofLp j - ∑ i : freeAugIdx d₁, x.ofLp i * θ.ofLp (i, j))) idx.2

theorem mCriterionGrad_def {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    (x : EuclideanSpace ℝ (freeAugIdx d₁)) (y : EuclideanSpace ℝ (freeAugIdx d₂)) :
    mCriterionGrad m₂Star S₂Star θ x y = WithLp.toLp 2 fun idx ↦ -2 * x.ofLp idx.1 *
      ((refInnerMatrix m₂Star S₂Star) *ᵥ
        (fun j ↦ y.ofLp j - ∑ i : freeAugIdx d₁, x.ofLp i * θ.ofLp (i, j))) idx.2 := by
  rfl

@[simp]
theorem mCriterionGrad_apply {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    (x : EuclideanSpace ℝ (freeAugIdx d₁)) (y : EuclideanSpace ℝ (freeAugIdx d₂))
    (idx : freeAugIdx d₁ × freeAugIdx d₂) :
    (mCriterionGrad m₂Star S₂Star θ x y).ofLp idx = -2 * x.ofLp idx.1 *
      ((refInnerMatrix m₂Star S₂Star) *ᵥ
        (fun j ↦ y.ofLp j - ∑ i : freeAugIdx d₁, x.ofLp i * θ.ofLp (i, j))) idx.2 := by
  rfl

theorem mCriterionGrad_sub_eq_toEuclideanCLM {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (θ θ₀ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    (x : EuclideanSpace ℝ (freeAugIdx d₁)) (y : EuclideanSpace ℝ (freeAugIdx d₂)) :
    mCriterionGrad m₂Star S₂Star θ x y - mCriterionGrad m₂Star S₂Star θ₀ x y =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (2 • (Matrix.vecMulVec x.ofLp x.ofLp ⊗ₖ refInnerMatrix m₂Star S₂Star)) (θ - θ₀) := by
  ext ⟨i, j⟩
  simp only [PiLp.sub_apply, mCriterionGrad_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : (y.ofLp k - ∑ i', x.ofLp i' * θ.ofLp (i', k)) -
      (y.ofLp k - ∑ i', x.ofLp i' * θ₀.ofLp (i', k)) =
      -∑ i', x.ofLp i' * (θ.ofLp (i', k) - θ₀.ofLp (i', k)) := by
    simp only [Finset.sum_sub_distrib, mul_sub]; ring
  rw [← mul_sub, hsub]
  have hl : -2 * x.ofLp i *
      (refInnerMatrix m₂Star S₂Star j k * -∑ i', x.ofLp i' * (θ.ofLp (i', k) - θ₀.ofLp (i', k))) =
      ∑ i' : freeAugIdx d₁,
        -2 * x.ofLp i * (refInnerMatrix m₂Star S₂Star j k * -(x.ofLp i' * (θ.ofLp (i', k) -
          θ₀.ofLp (i', k)))) := by
    simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
  rw [hl]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.kronecker_apply,
    Matrix.vecMulVec_apply]
  ring

theorem hasFDerivAt_mCriterion {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂ : S₂Star.IsSymm)
    (θ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂))
    (x : EuclideanSpace ℝ (freeAugIdx d₁)) (y : EuclideanSpace ℝ (freeAugIdx d₂)) :
    HasFDerivAt (fun θ' : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂) ↦
      mCriterion m₂Star S₂Star θ'.ofLp x.ofLp y.ofLp)
      (innerSL ℝ (mCriterionGrad m₂Star S₂Star θ x y)) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let M := refInnerMatrix m₂Star S₂Star
  have hMsym : M.IsSymm := refInnerMatrix_isSymm m₂Star hS₂
  let r : freeAugIdx d₂ → ℝ := fun j ↦ y.ofLp j - ∑ i : freeAugIdx d₁, x.ofLp i * θ.ofLp (i, j)
  let δ : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂) → freeAugIdx d₂ → ℝ :=
    fun h j ↦ ∑ i : freeAugIdx d₁, x.ofLp i * h.ofLp (i, j)
  have hrem (h : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)) :
      mCriterion m₂Star S₂Star (θ + h).ofLp x.ofLp y.ofLp -
          mCriterion m₂Star S₂Star θ.ofLp x.ofLp y.ofLp -
          innerSL ℝ (mCriterionGrad m₂Star S₂Star θ x y) h = δ h ⬝ᵥ M *ᵥ δ h := by
    rw [mCriterion_eq_dotProduct_mulVec, mCriterion_eq_dotProduct_mulVec, innerSL_apply_apply]
    have hr_add : (fun j ↦ y.ofLp j - ∑ i, x.ofLp i * (θ + h).ofLp (i, j)) = r - δ h := by
      funext j
      simp only [Pi.sub_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib, r, δ]; ring
    have hlin : ⟪mCriterionGrad m₂Star S₂Star θ x y, h⟫ = -2 * (δ h ⬝ᵥ M *ᵥ r) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mCriterionGrad_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp only [dotProduct, δ, M, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hcross : r ⬝ᵥ M *ᵥ δ h = δ h ⬝ᵥ M *ᵥ r := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym.eq, dotProduct_comm]
    rw [hr_add, hlin, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross]
    ring
  simp_rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  let Sx : ℝ := ∑ i : freeAugIdx d₁, |x.ofLp i|
  let C : ℝ := (∑ j : freeAugIdx d₂, ∑ k : freeAugIdx d₂, |M j k|) * Sx ^ 2
  have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg _)
  have hbound (h : EuclideanSpace ℝ (freeAugIdx d₁ × freeAugIdx d₂)) :
      ‖δ h ⬝ᵥ M *ᵥ δ h‖ ≤ C * ‖h‖ ^ 2 := by
    have hδ (j : freeAugIdx d₂) : |δ h j| ≤ Sx * ‖h‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h (i, j)) (abs_nonneg _)).trans <|
        (Finset.sum_mul _ _ _).symm.le
    rw [Real.norm_eq_abs, dotProduct]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc |∑ j, ∑ k, δ h j * (M j k * δ h k)|
        ≤ ∑ j, ∑ k, |M j k| * (|δ h j| * |δ h k|) :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
                simp only [abs_mul]; exact le_of_eq (by ring)
      _ ≤ ∑ j, ∑ k, |M j k| * ((Sx * ‖h‖) * (Sx * ‖h‖)) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (mul_le_mul (hδ j) (hδ k) (abs_nonneg _) (mul_nonneg hSx0 (norm_nonneg _)))
              (abs_nonneg _)
      _ = C * ‖h‖ ^ 2 := by simp only [← Finset.sum_mul, C]; ring
  refine Metric.eventually_nhds_iff.mpr ⟨c / (C + 1), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hC_lt : C * ‖h‖ ≤ c := calc
    C * ‖h‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hh.le hC0
    _ ≤ (C + 1) * (c / (C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by linarith))
    _ = c := mul_div_cancel₀ c (by linarith)
  exact (hbound h).trans <| by
    calc C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hC_lt (norm_nonneg h)

end Papers.arxiv_2307_06137

end
