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

public import Papers.arxiv_2307_06137.PredictionErrorBasic

import Papers.arxiv_2307_06137.Estimation
import Papers.arxiv_2307_06137.PolynomialCovering
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# In-Sample Wasserstein Prediction Error Bounds for the Low-Rank Model

Formalization of Section 5 (`\label{sec:prediction_error}`) and Appendix A.2 Theorem 2
(`\label{thm:conv_rate_low}`, `draft_arXiv.tex:834-855, 1265-1306`) of `arXiv:2307.06137v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a joint
non-degenerate non-vacuity witness for Theorems 1 and 2. See `PredictionErrorBasic` for the
tangent-space embedding `xiEmbed`, Theorem 1 (`\label{thm:conv_rate_basic}`), and the
counterexample refuting the norm-like claim for `‖·‖'''` in the original proof of Theorem 2.

## Main declarations

- **Theorem 2 (`\label{thm:conv_rate_low}`)**: `thm_conv_rate_low_tail_le`,
  `thm_conv_rate_low_uniform`, `thm_conv_rate_low`.
- **Joint non-vacuity witness**: `exists_thm1_thm2_nonvacuity_witness`.

## Source correspondence

- Section 5 & Appendix A.2 (`\label{thm:conv_rate_low}`, `draft_arXiv.tex:834-855, 1265-1306`):
  `thm_conv_rate_low_tail_le`, `thm_conv_rate_low_uniform`, `thm_conv_rate_low`.
- Joint non-vacuity witness for Theorem 1 and Theorem 2: `exists_thm1_thm2_nonvacuity_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace
  Topology

namespace Papers.arxiv_2307_06137

/-! ### 1. Theorem 2: Prediction Error Rate for the Low-Rank Model -/

section LowRankModelRate

private def piLpFinEquivProd (n : ℕ) (J : Type*) [Fintype J] :
    PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ J) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × J) where
  toFun u := WithLp.toLp 2 fun ij ↦ (u.ofLp ij.1).ofLp ij.2
  invFun v := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ v.ofLp (i, j)
  left_inv u := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' u v := by ext ⟨i, j⟩; rfl
  map_smul' c u := by ext ⟨i, j⟩; rfl
  norm_map' u := by
    have hsq : ‖WithLp.toLp 2 (fun ij : Fin n × J ↦ (u.ofLp ij.1).ofLp ij.2)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma piLpFinEquivProd_apply {n : ℕ} {J : Type*} [Fintype J]
    (u : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ J)) (ij : Fin n × J) :
    (piLpFinEquivProd n J u).ofLp ij = (u.ofLp ij.1).ofLp ij.2 := rfl

private def splitTwoK (K : ℕ) : Fin (2 * K) ≃ Fin K ⊕ Fin K :=
  (finCongr (two_mul K)).trans finSumFinEquiv.symm

private lemma symmTensor4_sub {d₁ d₂ : ℕ} (A B : Tensor4 d₁ d₂) :
    symmTensor4 (A - B) = symmTensor4 A - symmTensor4 B := by
  ext p q r s; refine Fin.cases ?_ (fun j ↦ ?_) s <;> simp

private lemma blockTensor4_sub_blockTensor4 {d₁ d₂ K : ℕ}
    (A₁ A₁' : Matrix (Fin d₁) (Fin K) ℝ) (A₂ A₂' : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ A₃' : Matrix (Fin d₂) (Fin K) ℝ) (A₄ A₄' : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    ∃ (C₁ : Matrix (Fin d₁) (Fin (2 * K)) ℝ) (C₂ : Matrix (Fin (d₁ + 1)) (Fin (2 * K)) ℝ)
      (C₃ : Matrix (Fin d₂) (Fin (2 * K)) ℝ) (C₄ : Matrix (Fin (d₂ + 1)) (Fin (2 * K)) ℝ),
      blockTensor4 A₁ A₂ A₃ A₄ - blockTensor4 A₁' A₂' A₃' A₄' = blockTensor4 C₁ C₂ C₃ C₄ := by
  let e := splitTwoK K
  let C₁ : Matrix (Fin d₁) (Fin (2 * K)) ℝ :=
    Matrix.of fun p k ↦ Sum.elim (fun j ↦ A₁ p j) (fun j ↦ -(A₁' p j)) (e k)
  let C₂ : Matrix (Fin (d₁ + 1)) (Fin (2 * K)) ℝ :=
    Matrix.of fun q k ↦ Sum.elim (fun j ↦ A₂ q j) (fun j ↦ A₂' q j) (e k)
  let C₃ : Matrix (Fin d₂) (Fin (2 * K)) ℝ :=
    Matrix.of fun r k ↦ Sum.elim (fun j ↦ A₃ r j) (fun j ↦ A₃' r j) (e k)
  let C₄ : Matrix (Fin (d₂ + 1)) (Fin (2 * K)) ℝ :=
    Matrix.of fun s k ↦ Sum.elim (fun j ↦ A₄ s j) (fun j ↦ A₄' s j) (e k)
  refine ⟨C₁, C₂, C₃, C₄, ?_⟩
  have hcp : cpTensor4 C₁ C₂ C₃ C₄ = cpTensor4 A₁ A₂ A₃ A₄ - cpTensor4 A₁' A₂' A₃' A₄' := by
    ext p q r s
    simp only [cpTensor4_def, Finset.sum_apply, Pi.sub_apply, outerProd4_apply, Matrix.col_apply,
      C₁, C₂, C₃, C₄, Matrix.of_apply]
    rw [Fintype.sum_equiv e _ (fun z ↦
      Sum.elim (fun j ↦ A₁ p j) (fun j ↦ -(A₁' p j)) z *
        Sum.elim (fun j ↦ A₂ q j) (fun j ↦ A₂' q j) z *
        Sum.elim (fun j ↦ A₃ r j) (fun j ↦ A₃' r j) z *
        Sum.elim (fun j ↦ A₄ s j) (fun j ↦ A₄' s j) z) (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [blockTensor4_def, blockTensor4_def, blockTensor4_def, hcp, symmTensor4_sub]; module

private abbrev LowRankParamIdx (d₁ d₂ K : ℕ) : Type :=
  ((Fin d₁ ⊕ Fin (d₁ + 1)) ⊕ (Fin d₂ ⊕ Fin (d₂ + 1))) × Fin (2 * K)

private lemma card_lowRankParamIdx (d₁ d₂ K : ℕ) :
    Fintype.card (LowRankParamIdx d₁ d₂ K) = 4 * K * (d₁ + d₂ + 1) := by
  simp only [LowRankParamIdx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring

private def lowRankParamEquiv (d₁ d₂ K : ℕ) :
    LowRankParamIdx d₁ d₂ K ≃ Fin (Fintype.card (LowRankParamIdx d₁ d₂ K)) :=
  Fintype.equivFin (LowRankParamIdx d₁ d₂ K)

private def lowRankParamVec {d₁ d₂ K : ℕ}
    (C₁ : Matrix (Fin d₁) (Fin (2 * K)) ℝ) (C₂ : Matrix (Fin (d₁ + 1)) (Fin (2 * K)) ℝ)
    (C₃ : Matrix (Fin d₂) (Fin (2 * K)) ℝ) (C₄ : Matrix (Fin (d₂ + 1)) (Fin (2 * K)) ℝ) :
    Fin (Fintype.card (LowRankParamIdx d₁ d₂ K)) → ℝ :=
  fun idx ↦
    let pair := (lowRankParamEquiv d₁ d₂ K).symm idx
    Sum.elim (Sum.elim (fun p ↦ C₁ p pair.2) (fun q ↦ C₂ q pair.2))
      (Sum.elim (fun r ↦ C₃ r pair.2) (fun s ↦ C₄ s pair.2)) pair.1

private lemma totalDegree_sum_fin {ι : Type*} [Fintype ι] {p d : ℕ}
    (f : ι → MvPolynomial (Fin p) ℝ) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (∑ i : ι, f i).totalDegree ≤ d := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf a) ih)

private lemma totalDegree_C_mul_le {p d : ℕ} (c : ℝ) (f : MvPolynomial (Fin p) ℝ)
    (hf : f.totalDegree ≤ d) : (MvPolynomial.C c * f).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simpa [MvPolynomial.totalDegree_C] using hf)

private def polyBlock4 (d₁ d₂ K : ℕ) (p : Fin d₁) (q : Fin (d₁ + 1)) (r : Fin d₂)
    (s : Fin (d₂ + 1)) : MvPolynomial (Fin (Fintype.card (LowRankParamIdx d₁ d₂ K))) ℝ :=
  let e := lowRankParamEquiv d₁ d₂ K
  let x₁ (k : Fin (2 * K)) := MvPolynomial.X (R := ℝ) (e (Sum.inl (Sum.inl p), k))
  let x₂ (k : Fin (2 * K)) := MvPolynomial.X (R := ℝ) (e (Sum.inl (Sum.inr q), k))
  let x₃ (r' : Fin d₂) (k : Fin (2 * K)) := MvPolynomial.X (R := ℝ) (e (Sum.inr (Sum.inl r'), k))
  let x₄ (s' : Fin (d₂ + 1)) (k : Fin (2 * K)) :=
    MvPolynomial.X (R := ℝ) (e (Sum.inr (Sum.inr s'), k))
  MvPolynomial.C (1 / 2 : ℝ) * ∑ k : Fin (2 * K),
    (x₁ k * x₂ k * x₃ r k * x₄ s k +
      Fin.cases (x₁ k * x₂ k * x₃ r k * x₄ 0 k) (fun j ↦ x₁ k * x₂ k * x₃ j k * x₄ r.succ k) s)

private def polyAug4 {d₁ d₂ K : ℕ} (X_i : XiSpace d₁) (r : Fin d₂) (s : Fin (d₂ + 1)) :
    MvPolynomial (Fin (Fintype.card (LowRankParamIdx d₁ d₂ K))) ℝ :=
  ∑ p : Fin d₁, ∑ q : Fin (d₁ + 1),
    MvPolynomial.C (xiToAugMat X_i p q) * polyBlock4 d₁ d₂ K p q r s

private def lowRankPoly {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (X : Fin n → XiSpace d₁) (δ : ℝ) :
    Fin n × (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) →
      MvPolynomial (Fin (Fintype.card (LowRankParamIdx d₁ d₂ K))) ℝ :=
  fun idx ↦
    MvPolynomial.C (δ⁻¹ * (Real.sqrt (n : ℝ))⁻¹) *
      match idx.2 with
      | Sum.inl r =>
          polyAug4 (X idx.1) r 0 +
            ∑ j : Fin d₂, MvPolynomial.C (m₂Star.ofLp j) * polyAug4 (X idx.1) r j.succ
      | Sum.inr jk =>
          ∑ r : Fin d₂, MvPolynomial.C (CFC.sqrt S₂Star r jk.2) * polyAug4 (X idx.1) jk.1 r.succ

private lemma totalDegree_polyBlock4_le_four (d₁ d₂ K : ℕ) (p : Fin d₁) (q : Fin (d₁ + 1))
    (r : Fin d₂) (s : Fin (d₂ + 1)) : (polyBlock4 d₁ d₂ K p q r s).totalDegree ≤ 4 := by
  have hx4 : ∀ (a b c d : MvPolynomial (Fin (Fintype.card (LowRankParamIdx d₁ d₂ K))) ℝ),
      a.totalDegree ≤ 1 → b.totalDegree ≤ 1 → c.totalDegree ≤ 1 → d.totalDegree ≤ 1 →
      (a * b * c * d).totalDegree ≤ 4 := fun a b c d ha hb hc hd ↦
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ha hb)) hc)) hd)
  have hXdeg : ∀ i, (MvPolynomial.X (R := ℝ) i :
      MvPolynomial (Fin (Fintype.card (LowRankParamIdx d₁ d₂ K))) ℝ).totalDegree ≤ 1 :=
    fun i ↦ (MvPolynomial.totalDegree_X i).le
  refine totalDegree_C_mul_le _ _ (totalDegree_sum_fin _ fun k ↦ ?_)
  refine (MvPolynomial.totalDegree_add _ _).trans
    (max_le (hx4 _ _ _ _ (hXdeg _) (hXdeg _) (hXdeg _) (hXdeg _)) ?_)
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩ <;>
    exact hx4 _ _ _ _ (hXdeg _) (hXdeg _) (hXdeg _) (hXdeg _)

private lemma totalDegree_polyAug4_le_four {d₁ d₂ K : ℕ} (X_i : XiSpace d₁) (r : Fin d₂)
    (s : Fin (d₂ + 1)) : (polyAug4 (K := K) X_i r s).totalDegree ≤ 4 :=
  totalDegree_sum_fin _ fun p ↦ totalDegree_sum_fin _ fun q ↦
    totalDegree_C_mul_le _ _ (totalDegree_polyBlock4_le_four d₁ d₂ K p q r s)

private lemma totalDegree_lowRankPoly_le_four {d₁ d₂ n K : ℕ}
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (X : Fin n → XiSpace d₁) (δ : ℝ) (idx : Fin n × (Fin d₂ ⊕ (Fin d₂ × Fin d₂))) :
    (lowRankPoly (K := K) m₂Star S₂Star X δ idx).totalDegree ≤ 4 := by
  refine totalDegree_C_mul_le _ _ ?_
  rcases idx.2 with r | jk
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_polyAug4_le_four _ _ _)
      (totalDegree_sum_fin _ fun j ↦
        totalDegree_C_mul_le _ _ (totalDegree_polyAug4_le_four _ _ _)))
  · exact totalDegree_sum_fin _ fun r ↦
      totalDegree_C_mul_le _ _ (totalDegree_polyAug4_le_four _ _ _)

private lemma eval_lowRankPoly {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (X : Fin n → XiSpace d₁) (δ : ℝ)
    (C₁ : Matrix (Fin d₁) (Fin (2 * K)) ℝ) (C₂ : Matrix (Fin (d₁ + 1)) (Fin (2 * K)) ℝ)
    (C₃ : Matrix (Fin d₂) (Fin (2 * K)) ℝ) (C₄ : Matrix (Fin (d₂ + 1)) (Fin (2 * K)) ℝ)
    (idx : Fin n × (Fin d₂ ⊕ (Fin d₂ × Fin d₂))) :
    MvPolynomial.eval (lowRankParamVec C₁ C₂ C₃ C₄) (lowRankPoly m₂Star S₂Star X δ idx) =
      (δ⁻¹ • piLpFinEquivProd n (Fin d₂ ⊕ (Fin d₂ × Fin d₂))
        (hilbertEvalLinear X fun x ↦ xiEmbed m₂Star S₂Star
          (gammaLin (blockTensor4 C₁ C₂ C₃ C₄)
            (blockTensor4_isBasicTensor C₁ C₂ C₃ C₄) x))).ofLp idx := by
  have hev_block (p : Fin d₁) (q : Fin (d₁ + 1)) (r : Fin d₂) (s : Fin (d₂ + 1)) :
      MvPolynomial.eval (lowRankParamVec C₁ C₂ C₃ C₄) (polyBlock4 d₁ d₂ K p q r s) =
        blockTensor4 C₁ C₂ C₃ C₄ p q r s := by
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩ <;>
      simp only [polyBlock4, map_mul, MvPolynomial.eval_C, map_sum, map_add, MvPolynomial.eval_X,
        Fin.cases_zero, Fin.cases_succ, lowRankParamVec, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr, blockTensor4_def, cpTensor4_def, Pi.smul_apply, Pi.add_apply,
        Finset.sum_apply, outerProd4_apply, Matrix.col_apply, symmTensor4_zero_col,
        symmTensor4_succ_col, smul_eq_mul, Finset.sum_add_distrib]
  have hev_aug (i : Fin n) (r : Fin d₂) (s : Fin (d₂ + 1)) :
      MvPolynomial.eval (lowRankParamVec C₁ C₂ C₃ C₄) (polyAug4 (K := K) (X i) r s) =
        gammaAugMat (blockTensor4 C₁ C₂ C₃ C₄) (X i) r s := by
    simp only [polyAug4, map_sum, map_mul, MvPolynomial.eval_C, hev_block, gammaAugMat_def,
      tensorContract₂_apply]
  simp only [lowRankPoly, PiLp.smul_apply, smul_eq_mul, piLpFinEquivProd_apply,
    hilbertEvalLinear_apply, map_mul, MvPolynomial.eval_C, mul_assoc]
  congr 2
  rcases idx.2 with r | ⟨j, k⟩
  · simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, hev_aug, xiEmbed_apply_inl,
      PiLp.add_apply, gammaLin_a, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gammaLin_V]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · simp only [map_sum, map_mul, MvPolynomial.eval_C, hev_aug, xiEmbed_apply_inr,
      Matrix.mul_apply, gammaLin_V]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma coveringNumber_inv_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (B : Set E)
    (hcov : Metric.coveringNumber (Real.toNNReal (t / δ)) ((δ⁻¹ : ℝ) • B) ≠ ⊤) :
    Metric.coveringNumber (Real.toNNReal t) B ≤
      Metric.coveringNumber (Real.toNNReal (t / δ)) ((δ⁻¹ : ℝ) • B) := by
  obtain ⟨C, hC_sub, _, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcov
  have hC'_sub : (δ : ℝ) • C ⊆ B := fun _ ⟨c, hc, h⟩ ↦ by
    obtain ⟨b, hb, rfl⟩ := hC_sub hc
    simpa [smul_smul, mul_inv_cancel₀ hδ.ne', ← h] using hb
  have hC'_cov : Metric.IsCover (Real.toNNReal t) B ((δ : ℝ) • C) := fun b hb ↦ by
    obtain ⟨c, hc, hdc⟩ := hC_cov ⟨b, hb, rfl⟩
    refine ⟨δ • c, ⟨c, hc, rfl⟩, ?_⟩
    change edist (δ⁻¹ • b) c ≤ (Real.toNNReal (t / δ) : ℝ≥0∞) at hdc
    change edist b (δ • c) ≤ (Real.toNNReal t : ℝ≥0∞)
    rw [edist_dist, ENNReal.ofReal_le_coe] at hdc ⊢
    have hdc' : dist (δ⁻¹ • b) c ≤ t / δ := by
      simpa [Real.coe_toNNReal _ (div_nonneg ht.le hδ.le)] using hdc
    have hdist : dist b (δ • c) ≤ t := calc
      dist b (δ • c) = ‖δ • (δ⁻¹ • b - c)‖ := by
        rw [dist_eq_norm, smul_sub, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      _ = δ * dist (δ⁻¹ • b) c := by rw [norm_smul, Real.norm_of_nonneg hδ.le, dist_eq_norm]
      _ ≤ δ * (t / δ) := mul_le_mul_of_nonneg_left hdc' hδ.le
      _ = t := mul_div_cancel₀ t hδ.ne'
    simpa [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.le] using hdist
  exact (hC'_cov.coveringNumber_le_encard hC'_sub).trans
    ((Set.encard_image_le (fun c ↦ (δ : ℝ) • c) C).trans_eq hC_card)

private lemma antitoneOn_dudley_integrand {E : Type*} [PseudoMetricSpace E] (S : Set E) (D : ℝ)
    (hfin : ∀ t ∈ Set.Ioc 0 D, Metric.coveringNumber (Real.toNNReal t) S ≠ ⊤) :
    AntitoneOn (fun t ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal t) S).toNat : ℝ)))
      (Set.Ioc 0 D) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hcov_le : Metric.coveringNumber (Real.toNNReal t₂) S ≤
      Metric.coveringNumber (Real.toNNReal t₁) S :=
    Metric.coveringNumber_anti (Real.toNNReal_mono hle)
  have hnat_le := ENat.toNat_le_toNat hcov_le (hfin t₁ ht₁)
  refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal t₂) S).toNat with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal t₁) S).toNat with h1 | h1p
    · simp [h1]
    · exact Real.log_nonneg (Nat.one_le_cast.mpr h1p)
  · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hnat_le)

private lemma dudley_polyImage_integrableOn {ι : Type*} [Fintype ι] {p : ℕ} (hp : 1 ≤ p)
    (Q : ι → MvPolynomial (Fin p) ℝ) (hdeg : ∀ idx, (Q idx).totalDegree ≤ 4)
    {F : Set (EuclideanSpace ℝ ι)}
    (hF : F ⊆ Set.range (fun x ↦ WithLp.toLp 2 fun idx ↦ MvPolynomial.eval x (Q idx)) ∩
      Metric.closedBall 0 1) :
    IntegrableOn (fun u ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ)))
      (Set.Ioc (0 : ℝ) 2) := by
  let C_A : ℝ := 1208 * Real.exp 1 * (4 : ℝ) ^ 2
  let h : ℝ → ℝ := fun u ↦ 2 * √(2 * (p : ℝ)) * C_A ^ (1 / 8 : ℝ) * u ^ (-(1 / 8 : ℝ))
  have hCA_pos : 0 < C_A := by positivity
  have hh_int : IntegrableOn h (Set.Ioc (0 : ℝ) 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2) (r := -(1 / 8 : ℝ))
      (by norm_num)).1.const_mul (2 * √(2 * (p : ℝ)) * C_A ^ (1 / 8 : ℝ))
  have hgF_anti := antitoneOn_dudley_integrand F 2 fun u hu ↦
    coveringNumber_subset_polyImage_ne_top hp (by norm_num : 1 ≤ 4) Q hdeg hF hu.1 hu.2
  refine Integrable.mono' hh_int
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hgF_anti).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Filter.Eventually.of_forall fun u ⟨hu0, hu2⟩ ↦ ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcov :=
    log_coveringNumber_subset_polyImage_le hp (by norm_num : 1 ≤ 4) Q hdeg hF hu0 hu2
  have hq_pos : 0 < C_A / u := div_pos hCA_pos hu0
  have hlog_u : Real.log (C_A / u) ≤ 4 * (C_A / u) ^ (1 / 4 : ℝ) := by
    have hrpow := Real.log_rpow hq_pos (1 / 4 : ℝ)
    have hsub1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq_pos (1 / 4 : ℝ))
    linarith
  have hlog_mul : Real.log ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ) ≤
      4 * (2 * (p : ℝ) * (C_A / u) ^ (1 / 4 : ℝ)) := calc
    Real.log ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ)
        ≤ 2 * (p : ℝ) * Real.log (C_A / u) := by simpa [C_A] using hcov
    _ ≤ 2 * (p : ℝ) * (4 * (C_A / u) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_u (by positivity)
    _ = 4 * (2 * (p : ℝ) * (C_A / u) ^ (1 / 4 : ℝ)) := by ring
  have hsqrt : √(Real.log ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ)) ≤
      2 * √(2 * (p : ℝ)) * √((C_A / u) ^ (1 / 4 : ℝ)) := calc
    _ ≤ √(4 * (2 * (p : ℝ) * (C_A / u) ^ (1 / 4 : ℝ))) := Real.sqrt_le_sqrt hlog_mul
    _ = √4 * √(2 * (p : ℝ) * (C_A / u) ^ (1 / 4 : ℝ)) := Real.sqrt_mul (by norm_num) _
    _ = 2 * √(2 * (p : ℝ)) * √((C_A / u) ^ (1 / 4 : ℝ)) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          Real.sqrt_mul (by positivity), mul_assoc]
  have hrpow_eq : √((C_A / u) ^ (1 / 4 : ℝ)) = C_A ^ (1 / 8 : ℝ) * u ^ (-(1 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le,
      show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by norm_num,
      Real.div_rpow hCA_pos.le hu0.le, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
  rw [hrpow_eq] at hsqrt
  exact hsqrt.trans_eq (by simp only [h]; ring)

private lemma lowRank_covering_and_dudley {d₁ d₂ n K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ)
    (X : Fin n → XiSpace d₁) :
    let ℋ : Set (XiSpace d₁ → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂))) :=
      {g | ∃ (C₁ : Matrix (Fin d₁) (Fin (2 * K)) ℝ)
          (C₂ : Matrix (Fin (d₁ + 1)) (Fin (2 * K)) ℝ)
          (C₃ : Matrix (Fin d₂) (Fin (2 * K)) ℝ)
          (C₄ : Matrix (Fin (d₂ + 1)) (Fin (2 * K)) ℝ),
          g = fun x ↦ xiEmbed m₂Star S₂Star (gammaLin (blockTensor4 C₁ C₂ C₃ C₄)
            (blockTensor4_isBasicTensor C₁ C₂ C₃ C₄) x)}
    let p : ℕ := Fintype.card (LowRankParamIdx d₁ d₂ K)
    let δ : ℝ := Real.sqrt (2 * (p : ℝ) / (n : ℝ))
    let A := hilbertEvalLinear X '' hilbertEmpBall X δ ℋ
    TotallyBounded A ∧
      IntegrableOn (fun t ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal t) A).toNat : ℝ)))
        (Set.Ioc 0 δ) ∧
      dudleyEntropyIntegral δ A ≤ 19 * Real.sqrt (n : ℝ) * δ ^ 2 := by
  intro ℋ p δ A
  let J := Fin d₂ ⊕ (Fin d₂ × Fin d₂)
  let eIso := piLpFinEquivProd n J
  let Q := lowRankPoly (K := K) m₂Star S₂Star X δ
  let P : (Fin p → ℝ) → EuclideanSpace ℝ (Fin n × J) :=
    fun x ↦ WithLp.toLp 2 fun idx ↦ MvPolynomial.eval x (Q idx)
  let B : Set (EuclideanSpace ℝ (Fin n × J)) := eIso '' A
  let F : Set (EuclideanSpace ℝ (Fin n × J)) := (δ⁻¹ : ℝ) • B
  have hp_eq : p = 4 * K * (d₁ + d₂ + 1) := card_lowRankParamIdx d₁ d₂ K
  have hp_ge1 : 1 ≤ p := by
    rw [hp_eq]
    have : 1 ≤ d₁ + d₂ + 1 := by omega
    nlinarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hdeg : ∀ idx, (Q idx).totalDegree ≤ 4 :=
    fun idx ↦ totalDegree_lowRankPoly_le_four m₂Star S₂Star X δ idx
  have hF_sub : F ⊆ Set.range P ∩ Metric.closedBall 0 1 := by
    rintro y ⟨b, ⟨u, ⟨g, ⟨⟨C₁, C₂, C₃, C₄, rfl⟩, hg_ball⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨⟨lowRankParamVec C₁ C₂ C₃ C₄, ?_⟩, ?_⟩
    · ext idx; exact eval_lowRankPoly m₂Star S₂Star X δ C₁ C₂ C₃ C₄ idx
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hδ_pos.le), LinearIsometryEquiv.norm_map, norm_hilbertEvalLinear]
      calc δ⁻¹ * hilbertEmpNorm X _ ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left hg_ball (by positivity)
        _ = 1 := inv_mul_cancel₀ hδ_pos.ne'
  have hcov_A_le : ∀ t : ℝ, 0 < t → t ≤ 2 * δ →
      Metric.coveringNumber (Real.toNNReal t) A ≤
        Metric.coveringNumber (Real.toNNReal (t / δ)) F := fun t ht0 ht2 ↦ by
    have hcovF_ne : Metric.coveringNumber (Real.toNNReal (t / δ)) F ≠ ⊤ :=
      coveringNumber_subset_polyImage_ne_top hp_ge1 (by norm_num : 1 ≤ 4) Q hdeg hF_sub
        (div_pos ht0 hδ_pos) ((div_le_iff₀ hδ_pos).mpr (by linarith))
    rw [← (eIso.isometry.coveringNumber_image (A := A) (ε := Real.toNNReal t))]
    exact coveringNumber_inv_smul_le hδ_pos ht0 B hcovF_ne
  have hA_tb : TotallyBounded A := by
    have hB_tb : TotallyBounded B := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      let r : ℝ := min ε (2 * δ) / 2
      have hr0 : 0 < r := by positivity
      have hr_lt_ε : r < ε := by dsimp only [r]; linarith [min_le_left ε (2 * δ)]
      have hr_le_2δ : r ≤ 2 * δ := by dsimp only [r]; linarith [min_le_right ε (2 * δ)]
      have hcovF_ne := coveringNumber_subset_polyImage_ne_top hp_ge1 (by norm_num : 1 ≤ 4) Q hdeg
        hF_sub (div_pos hr0 hδ_pos) ((div_le_iff₀ hδ_pos).mpr (by linarith))
      have hcovB_ne :=
        ne_top_of_le_ne_top hcovF_ne (coveringNumber_inv_smul_le hδ_pos hr0 B hcovF_ne)
      obtain ⟨N, _, hN_fin, hN_cov, _⟩ := Metric.exists_set_encard_eq_coveringNumber hcovB_ne
      refine ⟨N, hN_fin, fun b hb ↦ ?_⟩
      obtain ⟨c, hc, hdc⟩ := hN_cov hb
      change edist b c ≤ (Real.toNNReal r : ℝ≥0∞) at hdc
      rw [edist_dist, ENNReal.ofReal_le_coe, Real.coe_toNNReal r hr0.le] at hdc
      exact Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_ball.mpr (hdc.trans_lt hr_lt_ε)⟩
    have heq : A = eIso.symm '' B := by
      ext u; simp only [B, Set.mem_image]
      exact ⟨fun hu ↦ ⟨eIso u, ⟨u, hu, rfl⟩, eIso.symm_apply_apply u⟩,
        fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ by simpa [← h] using hv⟩
    rw [heq]; exact hB_tb.image eIso.symm.isometry.uniformContinuous
  let gA : ℝ → ℝ := fun t ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal t) A).toNat : ℝ))
  let gF : ℝ → ℝ := fun u ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ))
  have hgA_le_gF : ∀ t ∈ Set.Ioc 0 δ, gA t ≤ gF (t / δ) := fun t ⟨ht0, htδ⟩ ↦ by
    have hcovF_ne := coveringNumber_subset_polyImage_ne_top hp_ge1 (by norm_num : 1 ≤ 4) Q hdeg
      hF_sub (div_pos ht0 hδ_pos) ((div_le_one hδ_pos).mpr htδ |>.trans (by norm_num))
    have hnat_le := ENat.toNat_le_toNat (hcov_A_le t ht0 (htδ.trans (by linarith))) hcovF_ne
    refine Real.sqrt_le_sqrt ?_
    rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal t) A).toNat with h0 | hpos
    · simp only [h0, Nat.cast_zero, Real.log_zero]
      rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal (t / δ)) F).toNat with
        h1 | h1p
      · simp [h1]
      · exact Real.log_nonneg (Nat.one_le_cast.mpr h1p)
    · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hnat_le)
  have hgF_int2 : IntegrableOn gF (Set.Ioc (0 : ℝ) 2) :=
    dudley_polyImage_integrableOn hp_ge1 Q hdeg hF_sub
  have hgF_scaled_ii : IntervalIntegrable (fun t ↦ gF (t / δ)) volume 0 δ := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hgF_int2.mono_set (Set.Ioc_subset_Ioc_right (by norm_num)))
    simpa [div_eq_mul_inv, mul_comm, div_inv_eq_mul] using h1.comp_mul_left (c := δ⁻¹)
  have hgF_scaled_int : IntegrableOn (fun t ↦ gF (t / δ)) (Set.Ioc 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp hgF_scaled_ii
  have hgA_anti := antitoneOn_dudley_integrand A δ fun t ⟨ht0, htδ⟩ ↦
    ne_top_of_le_ne_top (coveringNumber_subset_polyImage_ne_top hp_ge1 (by norm_num : 1 ≤ 4) Q
      hdeg hF_sub (div_pos ht0 hδ_pos) ((div_le_one hδ_pos).mpr htδ |>.trans (by norm_num)))
      (hcov_A_le t ht0 (htδ.trans (by linarith)))
  have hgA_int : IntegrableOn gA (Set.Ioc 0 δ) := by
    refine Integrable.mono' hgF_scaled_int
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hgA_anti).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hgA_le_gF t ht
  have hdud_le : dudleyEntropyIntegral δ A ≤ 19 * Real.sqrt (n : ℝ) * δ ^ 2 := by
    have hdudF := dudleyEntropyIntegral_polyImage_quartic_le hp_ge1 (by norm_num : 4 ≤ 4) Q hdeg
      hF_sub
    have hsub_eq : ∫ t in Set.Ioc 0 δ, gF (t / δ) = δ * ∫ u in Set.Ioc 0 1, gF u := by
      rw [← intervalIntegral.integral_of_le hδ_pos.le,
        intervalIntegral.integral_comp_div gF hδ_pos.ne', smul_eq_mul, zero_div,
        div_self hδ_pos.ne', intervalIntegral.integral_of_le zero_le_one]
    have h1_le_2 : ∫ u in Set.Ioc 0 1, gF u ≤ ∫ u in Set.Ioc 0 2, gF u :=
      setIntegral_mono_set hgF_int2 (ae_of_all _ fun u ↦ Real.sqrt_nonneg _)
        (ae_of_all _ fun _ hx ↦ Set.Ioc_subset_Ioc_right (by norm_num) hx)
    have hprod_eq : δ * (19 * √(2 * (p : ℝ))) = 19 * Real.sqrt (n : ℝ) * δ ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsq : Real.sqrt (2 * (p : ℝ)) = Real.sqrt (n : ℝ) * δ := by
        dsimp only [δ]
        rw [Real.sqrt_div (by positivity), mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne']
      rw [hsq]; ring
    calc dudleyEntropyIntegral δ A = ∫ t in Set.Ioc 0 δ, gA t := dudleyEntropyIntegral_def δ A
      _ ≤ ∫ t in Set.Ioc 0 δ, gF (t / δ) :=
          setIntegral_mono_on hgA_int hgF_scaled_int measurableSet_Ioc hgA_le_gF
      _ ≤ δ * ∫ u in Set.Ioc 0 2, gF u :=
          hsub_eq.le.trans (mul_le_mul_of_nonneg_left h1_le_2 hδ_pos.le)
      _ = δ * dudleyEntropyIntegral 2 F := by rw [← dudleyEntropyIntegral_def 2 F]
      _ ≤ δ * (19 * √(2 * (p : ℝ))) := mul_le_mul_of_nonneg_left hdudF hδ_pos.le
      _ = 19 * Real.sqrt (n : ℝ) * δ ^ 2 := hprod_eq
  exact ⟨hA_tb, hgA_int, hdud_le⟩

/-- **Theorem 2, Non-Asymptotic Tail Bound** (`\label{thm:conv_rate_low}`): for all `n ≥ 1`,
`d₁ ≥ 1`, `d₂ ≥ 1`, `K : ℕ`, and `M ≥ 1`, under independent centered Gaussian error matrices with
trace bound `𝔼[‖E_i‖²] ≤ 1`, any empirical least-squares estimator `Btilde` over
`IsLowRankTensor K` with predictions in `φ_{ν_{2⊕}}𝒢(ℝ^{d₂})` satisfies
`μ.real {ω | M * √((K * (d₁ + d₂) : ℝ) / (n : ℝ)) < R_n ω} ≤ 3200 / M`, without logarithmic
factors. -/
theorem thm_conv_rate_low_tail_le {d₁ d₂ n K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {M : ℝ} (hM : 1 ≤ M) (m₁Star : EuclideanSpace ℝ (Fin d₁))
    (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ) (m₂Star : EuclideanSpace ℝ (Fin d₂))
    {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ} (hS₂ : S₂Star.PosDef)
    (ms : Fin n → EuclideanSpace ℝ (Fin d₁)) (Ss : Fin n → Matrix (Fin d₁) (Fin d₁) ℝ)
    (X : Fin n → XiSpace d₁) (hX : ∀ i, X i = gaussianLogMap m₁Star S₁Star (ms i) (Ss i))
    (B₀ : Tensor4 d₁ d₂) (hB₀ : IsLowRankTensor K B₀)
    (hlog₀ : ∀ i, IsInGaussianLogRange (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀) (X i)))
    (E Y : Fin n → Ω → XiSpace d₂) (Btilde : Ω → Tensor4 d₁ d₂)
    (hBtilde : ∀ ω, IsLowRankTensor K (Btilde ω))
    (hE_meas : ∀ i, Measurable (fun ω ↦ vechStar (xiToAugMat (E i ω))))
    (hE_indep : iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E i ω))) μ)
    (hE_gauss : ∀ i (A : XiSpace d₂), HasGaussianLaw (fun ω ↦ xiInner m₂Star S₂Star (E i ω) A) μ)
    (hE_mean : ∀ i (A : XiSpace d₂), ∫ ω, xiInner m₂Star S₂Star (E i ω) A ∂μ = 0)
    (hE_int : ∀ i, Integrable (fun ω ↦ xiNormSq m₂Star S₂Star (E i ω)) μ)
    (hE_trace : ∀ i, ∫ ω, xiNormSq m₂Star S₂Star (E i ω) ∂μ ≤ 1)
    (hY : ∀ i ω, Y i ω = gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀) (X i) + E i ω)
    (hBtilde_opt : ∀ ω B (hB : IsLowRankTensor K B),
      lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω)
        (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω)) ≤
      lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) B (isLowRankTensor_isBasicTensor hB))
    (hlog_tilde : ∀ ω i, IsInGaussianLogRange
      (gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω)) (X i))) :
    μ.real {ω | M * Real.sqrt ((K * (d₁ + d₂) : ℝ) / (n : ℝ)) <
        inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star
          (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω))
          B₀ (isLowRankTensor_isBasicTensor hB₀) ms Ss} ≤
      3200 / M := by
  by_cases hK : K = 0
  · subst hK
    have hB0_zero : B₀ = 0 := by
      obtain ⟨A₁, A₂, A₃, A₄, rfl⟩ := (isLowRankTensor_iff 0 B₀).mp hB₀
      ext p q r s
      rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩ <;>
        simp [blockTensor4_def, cpTensor4_def]
    have hBtilde_zero : ∀ ω, Btilde ω = 0 := fun ω ↦ by
      obtain ⟨A₁, A₂, A₃, A₄, hEq⟩ := (isLowRankTensor_iff 0 (Btilde ω)).mp (hBtilde ω)
      rw [hEq]; ext p q r s
      rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩ <;>
        simp [blockTensor4_def, cpTensor4_def]
    have hempty : {ω | M * Real.sqrt (((0 : ℕ) * (d₁ + d₂) : ℝ) / (n : ℝ)) <
        inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star
          (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω))
          B₀ (isLowRankTensor_isBasicTensor hB₀) ms Ss} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hrisk_le := inSampleWassersteinRisk_le_hilbertEmpNorm m₁Star S₁Star m₂Star hS₂
        (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω))
        B₀ (isLowRankTensor_isBasicTensor hB₀) ms Ss X hX (hlog_tilde ω) hlog₀
      have hnorm0 : hilbertEmpNorm X
          (fun x ↦ xiEmbed m₂Star S₂Star
              (gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω)) x) -
            xiEmbed m₂Star S₂Star (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀) x)) = 0 := by
        have hsub0 : (fun x ↦ xiEmbed m₂Star S₂Star
              (gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω)) x) -
            xiEmbed m₂Star S₂Star (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀) x)) = 0 := by
          refine funext fun x ↦ ?_
          rw [Pi.zero_apply, gammaLin_congr_tensor (hBtilde_zero ω)
              (isLowRankTensor_isBasicTensor (hBtilde ω)) IsBasicTensor.zero x,
            gammaLin_congr_tensor hB0_zero (isLowRankTensor_isBasicTensor hB₀)
              IsBasicTensor.zero x,
            sub_self]
        rw [hsub0, hilbertEmpNorm_zero]
      rw [show Real.sqrt (((0 : ℕ) * (d₁ + d₂) : ℝ) / (n : ℝ)) = 0 by simp, mul_zero]
      exact hrisk_le.trans_eq hnorm0
    rw [hempty, measureReal_empty]; positivity
  · have hK_ge : 1 ≤ K := Nat.pos_of_ne_zero hK
    have hM_pos : 0 < M := by linarith
    by_cases hM_small : M < Real.sqrt 12
    · have hsqrt12 : Real.sqrt 12 ≤ (7 / 2 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
      have hM_lt : M < 7 / 2 := hM_small.trans_le hsqrt12
      exact measureReal_le_one.trans ((le_div_iff₀ hM_pos).mpr (by linarith))
    · let M₁ : ℝ := M / Real.sqrt 12
      have hsqrt12_pos : 0 < Real.sqrt 12 := by positivity
      have hM₁_ge1 : 1 ≤ M₁ := (one_le_div hsqrt12_pos).mpr (le_of_not_gt hM_small)
      let p : ℕ := Fintype.card (LowRankParamIdx d₁ d₂ K)
      let δ : ℝ := Real.sqrt (2 * (p : ℝ) / (n : ℝ))
      have hp_eq : p = 4 * K * (d₁ + d₂ + 1) := card_lowRankParamIdx d₁ d₂ K
      have hp_ge1 : 1 ≤ p := by
        rw [hp_eq]
        have : 1 ≤ d₁ + d₂ + 1 := by omega
        nlinarith
      have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
      let 𝒢 : Set (XiSpace d₁ → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂))) :=
        {g | ∃ B : Tensor4 d₁ d₂, ∃ hB : IsBasicTensor B, IsLowRankTensor K B ∧
          g = fun x ↦ xiEmbed m₂Star S₂Star (gammaLin B hB x)}
      let ℋ : Set (XiSpace d₁ → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂))) :=
        {g | ∃ (C₁ : Matrix (Fin d₁) (Fin (2 * K)) ℝ)
            (C₂ : Matrix (Fin (d₁ + 1)) (Fin (2 * K)) ℝ)
            (C₃ : Matrix (Fin d₂) (Fin (2 * K)) ℝ)
            (C₄ : Matrix (Fin (d₂ + 1)) (Fin (2 * K)) ℝ),
            g = fun x ↦ xiEmbed m₂Star S₂Star (gammaLin (blockTensor4 C₁ C₂ C₃ C₄)
              (blockTensor4_isBasicTensor C₁ C₂ C₃ C₄) x)}
      let ε : Fin n → Ω → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) :=
        fun i ω ↦ xiEmbed m₂Star S₂Star (E i ω)
      let Y_vec : Fin n → Ω → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) :=
        fun i ω ↦ xiEmbed m₂Star S₂Star (Y i ω)
      let g₀ : XiSpace d₁ → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) :=
        fun x ↦ xiEmbed m₂Star S₂Star (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀) x)
      let gHat : Ω → XiSpace d₁ → EuclideanSpace ℝ (Fin d₂ ⊕ (Fin d₂ × Fin d₂)) :=
        fun ω x ↦ xiEmbed m₂Star S₂Star
          (gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω)) x)
      have hsub_GH : (fun g ↦ g - g₀) '' 𝒢 ⊆ ℋ := by
        rintro _ ⟨_, ⟨B, hB, hBlow, rfl⟩, rfl⟩
        obtain ⟨A₁, A₂, A₃, A₄, rfl⟩ := (isLowRankTensor_iff K B).mp hBlow
        obtain ⟨A₁', A₂', A₃', A₄', hB₀_eq⟩ := (isLowRankTensor_iff K B₀).mp hB₀
        obtain ⟨C₁, C₂, C₃, C₄, hdiff⟩ :=
          blockTensor4_sub_blockTensor4 A₁ A₁' A₂ A₂' A₃ A₃' A₄ A₄'
        refine ⟨C₁, C₂, C₃, C₄, ?_⟩
        ext x z
        have hgam1 := gammaLin_congr_tensor hB₀_eq (isLowRankTensor_isBasicTensor hB₀)
          (blockTensor4_isBasicTensor A₁' A₂' A₃' A₄') x
        have hgam2 := gammaLin_sub_tensor hB (blockTensor4_isBasicTensor A₁' A₂' A₃' A₄')
          (IsBasicTensor.sub hB (blockTensor4_isBasicTensor A₁' A₂' A₃' A₄')) x
        have hgam3 := gammaLin_congr_tensor hdiff
          (IsBasicTensor.sub hB (blockTensor4_isBasicTensor A₁' A₂' A₃' A₄'))
          (blockTensor4_isBasicTensor C₁ C₂ C₃ C₄) x
        dsimp only [g₀]
        rw [Pi.sub_apply, PiLp.sub_apply, hgam1, ← PiLp.sub_apply, ← map_sub, ← hgam2, hgam3]
      have hstar_H : StarConvex ℝ 0 ℋ := by
        rintro g ⟨C₁, C₂, C₃, C₄, rfl⟩ a b _ hb _
        refine ⟨b • C₁, C₂, C₃, C₄, ?_⟩
        ext x z
        have hgam := (gammaLin_congr_tensor (blockTensor4_smul_A₁ b C₁ C₂ C₃ C₄)
          (blockTensor4_isBasicTensor (b • C₁) C₂ C₃ C₄)
          (IsBasicTensor.smul (blockTensor4_isBasicTensor C₁ C₂ C₃ C₄)) x).trans
          (gammaLin_smul_tensor b (blockTensor4_isBasicTensor C₁ C₂ C₃ C₄)
            (IsBasicTensor.smul (blockTensor4_isBasicTensor C₁ C₂ C₃ C₄)) x)
        simp [hgam]
      obtain ⟨hA_tb, hA_int, hdud⟩ := lowRank_covering_and_dudley hK_ge hn m₂Star S₂Star X
      have hchain :=
        pred_error_hilbert_chaining_tail_le (C := 19) hn X hδ_pos hM₁_ge1 g₀ 𝒢 ℋ ε
          Y_vec gHat ⟨B₀, isLowRankTensor_isBasicTensor hB₀, hB₀, rfl⟩ hsub_GH hstar_H hA_tb
          hA_int hdud (fun i ↦ measurable_xiEmbed_comp m₂Star S₂Star (hE_meas i))
          (iIndepFun_xiEmbed_comp m₂Star S₂Star hE_indep)
          (fun i v ↦ hasGaussianLaw_inner_xiEmbed m₂Star hS₂.posSemidef (hE_gauss i) v)
          (fun i v ↦ integral_inner_xiEmbed_eq_zero m₂Star hS₂.posSemidef (hE_mean i) v)
          (fun i ↦ by
            simpa only [ε, norm_sq_xiEmbed_eq_xiNormSq m₂Star hS₂.posSemidef] using hE_int i)
          (fun i ↦ by
            simpa only [ε, norm_sq_xiEmbed_eq_xiNormSq m₂Star hS₂.posSemidef] using hE_trace i)
          (fun i ω ↦ by simp only [Y_vec, g₀, ε, hY i ω, map_add])
          (fun ω ↦ ⟨⟨Btilde ω, isLowRankTensor_isBasicTensor (hBtilde ω), hBtilde ω, rfl⟩,
            fun g ⟨B, _, hBlow, hg_eq⟩ ↦ by
              rw [hg_eq, hilbertLsqRisk_xiEmbed_eq m₂Star hS₂.posSemidef,
                hilbertLsqRisk_xiEmbed_eq m₂Star hS₂.posSemidef]
              exact mul_le_mul_of_nonneg_left (hBtilde_opt ω B hBlow)
                (inv_nonneg.mpr (Nat.cast_nonneg n))⟩)
      have hp_le : 2 * p ≤ 12 * K * (d₁ + d₂) := by
        rw [hp_eq]
        have hd12 : 2 ≤ d₁ + d₂ := by omega
        calc 2 * (4 * K * (d₁ + d₂ + 1)) = 4 * K * (2 * (d₁ + d₂) + 2) := by ring
          _ ≤ 4 * K * (2 * (d₁ + d₂) + (d₁ + d₂)) := Nat.mul_le_mul_left _ (by omega)
          _ = 12 * K * (d₁ + d₂) := by ring
      have hrate_le : M₁ * δ ≤ M * Real.sqrt ((K * (d₁ + d₂) : ℝ) / (n : ℝ)) := by
        have hpR : (2 * (p : ℝ) / (n : ℝ)) ≤ 12 * ((K * (d₁ + d₂) : ℝ) / (n : ℝ)) := by
          have hp_cast : 2 * (p : ℝ) ≤ 12 * (K * (d₁ + d₂) : ℝ) := by
            exact_mod_cast hp_le.trans_eq (mul_assoc 12 K (d₁ + d₂))
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hp_cast (Nat.cast_nonneg n)
        have hsqrt_le : δ ≤ Real.sqrt 12 * Real.sqrt ((K * (d₁ + d₂) : ℝ) / (n : ℝ)) :=
          (Real.sqrt_le_sqrt hpR).trans_eq (Real.sqrt_mul (by norm_num) _)
        calc M₁ * δ ≤ (M / Real.sqrt 12) *
              (Real.sqrt 12 * Real.sqrt ((K * (d₁ + d₂) : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = M * Real.sqrt ((K * (d₁ + d₂) : ℝ) / (n : ℝ)) := by field_simp [hsqrt12_pos.ne']
      have hsub_ev : {ω | M * Real.sqrt ((K * (d₁ + d₂) : ℝ) / (n : ℝ)) <
          inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star
            (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω))
            B₀ (isLowRankTensor_isBasicTensor hB₀) ms Ss} ⊆
          {ω | M₁ * δ < hilbertEmpNorm X (gHat ω - g₀)} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact (hrate_le.trans_lt hω).trans_le
          (inSampleWassersteinRisk_le_hilbertEmpNorm m₁Star S₁Star m₂Star hS₂
            (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde ω))
            B₀ (isLowRankTensor_isBasicTensor hB₀) ms Ss X hX (hlog_tilde ω) hlog₀)
      have hconst_le : 48 * 19 / M₁ ≤ 3200 / M := by
        have hsqrt12 : Real.sqrt 12 ≤ (7 / 2 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
        have hnum : 48 * 19 * Real.sqrt 12 ≤ (3200 : ℝ) := by nlinarith
        calc 48 * 19 / M₁ = 48 * 19 * Real.sqrt 12 / M := by
              dsimp only [M₁]; rw [div_div_eq_mul_div]
          _ ≤ 3200 / M := div_le_div_of_nonneg_right hnum hM_pos.le
      exact (measureReal_mono hsub_ev (measure_ne_top μ _)).trans (hchain.trans hconst_le)

/-- **Theorem 2, Uniform Rate** (`\label{thm:conv_rate_low}`): uniformly over any parameter
family `ι` (without logarithmic factors), `inSampleWassersteinRisk` is
`O_P(√(K * (d₁ + d₂)) / √n)`. -/
theorem thm_conv_rate_low_uniform {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (d₁ d₂ n K : ι → ℕ) (hn : ∀ k, 1 ≤ n k) (hd₁ : ∀ k, 1 ≤ d₁ k) (hd₂ : ∀ k, 1 ≤ d₂ k)
    (m₁Star : ∀ k, EuclideanSpace ℝ (Fin (d₁ k)))
    (S₁Star : ∀ k, Matrix (Fin (d₁ k)) (Fin (d₁ k)) ℝ)
    (m₂Star : ∀ k, EuclideanSpace ℝ (Fin (d₂ k)))
    (S₂Star : ∀ k, Matrix (Fin (d₂ k)) (Fin (d₂ k)) ℝ) (hS₂ : ∀ k, (S₂Star k).PosDef)
    (ms : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin (d₁ k)))
    (Ss : ∀ k, Fin (n k) → Matrix (Fin (d₁ k)) (Fin (d₁ k)) ℝ)
    (X : ∀ k, Fin (n k) → XiSpace (d₁ k))
    (hX : ∀ k i, X k i = gaussianLogMap (m₁Star k) (S₁Star k) (ms k i) (Ss k i))
    (B₀ : ∀ k, Tensor4 (d₁ k) (d₂ k)) (hB₀ : ∀ k, IsLowRankTensor (K k) (B₀ k))
    (hlog₀ : ∀ k i,
      IsInGaussianLogRange (gammaLin (B₀ k) (isLowRankTensor_isBasicTensor (hB₀ k)) (X k i)))
    (E Y : ∀ k, Fin (n k) → Ω k → XiSpace (d₂ k))
    (Btilde : ∀ k, Ω k → Tensor4 (d₁ k) (d₂ k))
    (hBtilde : ∀ k ω, IsLowRankTensor (K k) (Btilde k ω))
    (hE_meas : ∀ k i, Measurable (fun ω ↦ vechStar (xiToAugMat (E k i ω))))
    (hE_indep : ∀ k, iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E k i ω))) (μ k))
    (hE_gauss : ∀ k i (A : XiSpace (d₂ k)),
      HasGaussianLaw (fun ω ↦ xiInner (m₂Star k) (S₂Star k) (E k i ω) A) (μ k))
    (hE_mean : ∀ k i (A : XiSpace (d₂ k)),
      ∫ ω, xiInner (m₂Star k) (S₂Star k) (E k i ω) A ∂(μ k) = 0)
    (hE_int : ∀ k i, Integrable (fun ω ↦ xiNormSq (m₂Star k) (S₂Star k) (E k i ω)) (μ k))
    (hE_trace : ∀ k i, ∫ ω, xiNormSq (m₂Star k) (S₂Star k) (E k i ω) ∂(μ k) ≤ 1)
    (hY : ∀ k i ω,
      Y k i ω = gammaLin (B₀ k) (isLowRankTensor_isBasicTensor (hB₀ k)) (X k i) + E k i ω)
    (hBtilde_opt : ∀ k ω B (hB : IsLowRankTensor (K k) B),
      lsqObjective (m₂Star k) (S₂Star k) (X k) (fun i ↦ Y k i ω)
        (Btilde k ω) (isLowRankTensor_isBasicTensor (hBtilde k ω)) ≤
      lsqObjective (m₂Star k) (S₂Star k) (X k) (fun i ↦ Y k i ω)
        B (isLowRankTensor_isBasicTensor hB))
    (hlog_tilde : ∀ k ω i, IsInGaussianLogRange
      (gammaLin (Btilde k ω) (isLowRankTensor_isBasicTensor (hBtilde k ω)) (X k i))) :
    IsBigOInProbability μ
      (fun k ω ↦ inSampleWassersteinRisk (m₁Star k) (S₁Star k) (m₂Star k) (S₂Star k)
        (Btilde k ω) (isLowRankTensor_isBasicTensor (hBtilde k ω))
        (B₀ k) (isLowRankTensor_isBasicTensor (hB₀ k)) (ms k) (Ss k))
      (fun k ↦ Real.sqrt ((K k * (d₁ k + d₂ k) : ℝ) / (n k : ℝ))) := by
  intro ε_prob hε_prob
  let M : ℝ := max 1 (3200 / ε_prob + 1)
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun k ↦ ?_⟩
  have htail := thm_conv_rate_low_tail_le (hn k) (hd₁ k) (hd₂ k) hM_ge (m₁Star k) (S₁Star k)
    (m₂Star k) (hS₂ k) (ms k) (Ss k) (X k) (hX k) (B₀ k) (hB₀ k) (hlog₀ k) (E k) (Y k)
    (Btilde k) (hBtilde k) (hE_meas k) (hE_indep k) (hE_gauss k) (hE_mean k) (hE_int k)
    (hE_trace k) (hY k) (hBtilde_opt k) (hlog_tilde k)
  have hset : {ω : Ω k | M * |Real.sqrt ((K k * (d₁ k + d₂ k) : ℝ) / (n k : ℝ))| <
      |inSampleWassersteinRisk (m₁Star k) (S₁Star k) (m₂Star k) (S₂Star k)
        (Btilde k ω) (isLowRankTensor_isBasicTensor (hBtilde k ω))
        (B₀ k) (isLowRankTensor_isBasicTensor (hB₀ k)) (ms k) (Ss k)|} =
      {ω : Ω k | M * Real.sqrt ((K k * (d₁ k + d₂ k) : ℝ) / (n k : ℝ)) <
        inSampleWassersteinRisk (m₁Star k) (S₁Star k) (m₂Star k) (S₂Star k)
          (Btilde k ω) (isLowRankTensor_isBasicTensor (hBtilde k ω))
          (B₀ k) (isLowRankTensor_isBasicTensor (hB₀ k)) (ms k) (Ss k)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by
      rw [inSampleWassersteinRisk_def]; exact Real.sqrt_nonneg _)]
  rw [hset]
  refine htail.trans ((div_le_iff₀ hM_pos).mpr ?_)
  have hM2 : 3200 / ε_prob ≤ M := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  exact ((div_le_iff₀ hε_prob).mp hM2).trans_eq (mul_comm _ _)

/-- **Theorem 2, Asymptotic Rate** (`\label{thm:conv_rate_low}`): at fixed dimensions `d₁, d₂ ≥ 1`
and rank `K`, as sample size `n k` grows, `inSampleWassersteinRisk` is
`O_P(√(K * (d₁ + d₂)) / √(n k))`. -/
theorem thm_conv_rate_low {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (K : ℕ) (n : ℕ → ℕ)
    (hn : ∀ k, 1 ≤ n k) {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (m₁Star : EuclideanSpace ℝ (Fin d₁)) (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ)
    (m₂Star : EuclideanSpace ℝ (Fin d₂)) {S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hS₂ : S₂Star.PosDef) (ms : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin d₁))
    (Ss : ∀ k, Fin (n k) → Matrix (Fin d₁) (Fin d₁) ℝ) (X : ∀ k, Fin (n k) → XiSpace d₁)
    (hX : ∀ k i, X k i = gaussianLogMap m₁Star S₁Star (ms k i) (Ss k i))
    (B₀ : Tensor4 d₁ d₂) (hB₀ : IsLowRankTensor K B₀)
    (hlog₀ : ∀ k i,
      IsInGaussianLogRange (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀) (X k i)))
    (E Y : ∀ k, Fin (n k) → Ω k → XiSpace d₂) (Btilde : ∀ k, Ω k → Tensor4 d₁ d₂)
    (hBtilde : ∀ k ω, IsLowRankTensor K (Btilde k ω))
    (hE_meas : ∀ k i, Measurable (fun ω ↦ vechStar (xiToAugMat (E k i ω))))
    (hE_indep : ∀ k, iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E k i ω))) (μ k))
    (hE_gauss : ∀ k i (A : XiSpace d₂),
      HasGaussianLaw (fun ω ↦ xiInner m₂Star S₂Star (E k i ω) A) (μ k))
    (hE_mean : ∀ k i (A : XiSpace d₂), ∫ ω, xiInner m₂Star S₂Star (E k i ω) A ∂(μ k) = 0)
    (hE_int : ∀ k i, Integrable (fun ω ↦ xiNormSq m₂Star S₂Star (E k i ω)) (μ k))
    (hE_trace : ∀ k i, ∫ ω, xiNormSq m₂Star S₂Star (E k i ω) ∂(μ k) ≤ 1)
    (hY : ∀ k i ω,
      Y k i ω = gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀) (X k i) + E k i ω)
    (hBtilde_opt : ∀ k ω B (hB : IsLowRankTensor K B),
      lsqObjective m₂Star S₂Star (X k) (fun i ↦ Y k i ω)
        (Btilde k ω) (isLowRankTensor_isBasicTensor (hBtilde k ω)) ≤
      lsqObjective m₂Star S₂Star (X k) (fun i ↦ Y k i ω) B (isLowRankTensor_isBasicTensor hB))
    (hlog_tilde : ∀ k ω i, IsInGaussianLogRange
      (gammaLin (Btilde k ω) (isLowRankTensor_isBasicTensor (hBtilde k ω)) (X k i))) :
    IsBigOInProbability μ
      (fun k ω ↦ inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star
        (Btilde k ω) (isLowRankTensor_isBasicTensor (hBtilde k ω))
        B₀ (isLowRankTensor_isBasicTensor hB₀) (ms k) (Ss k))
      (fun k ↦ Real.sqrt ((K * (d₁ + d₂) : ℝ) / (n k : ℝ))) :=
  thm_conv_rate_low_uniform μ (fun _ ↦ d₁) (fun _ ↦ d₂) n (fun _ ↦ K) hn (fun _ ↦ hd₁)
    (fun _ ↦ hd₂) (fun _ ↦ m₁Star) (fun _ ↦ S₁Star) (fun _ ↦ m₂Star) (fun _ ↦ S₂Star)
    (fun _ ↦ hS₂) ms Ss X hX (fun _ ↦ B₀) (fun _ ↦ hB₀) hlog₀ E Y Btilde hBtilde hE_meas
    hE_indep hE_gauss hE_mean hE_int hE_trace hY hBtilde_opt hlog_tilde

end LowRankModelRate

/-! ### 2. Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Non-degenerate joint witness satisfying every hypothesis of `thm_conv_rate_basic_tail_le` and
`thm_conv_rate_low_tail_le` at `d₁ = d₂ = n = K = 1`: nonzero covariate `X 0 ≠ 0`, nonzero true
tensor `B₀ ≠ 0`, exact unit trace `∫ xiNormSq (E 0 ·) = 1`, exact global empirical minimizer
`Btilde ω ≠ B₀` (for `ω ≠ 0`) with `lsqObjective = 0` and `inSampleWassersteinRisk = |ω|`. -/
theorem exists_thm1_thm2_nonvacuity_witness :
    ∃ (m₁Star : EuclideanSpace ℝ (Fin 1)) (S₁Star : Matrix (Fin 1) (Fin 1) ℝ)
      (m₂Star : EuclideanSpace ℝ (Fin 1)) (S₂Star : Matrix (Fin 1) (Fin 1) ℝ)
      (ms : Fin 1 → EuclideanSpace ℝ (Fin 1)) (Ss : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (X : Fin 1 → XiSpace 1) (B₀ : Tensor4 1 1) (hB₀_low : IsLowRankTensor 1 B₀)
      (E Y : Fin 1 → ℝ → XiSpace 1) (Btilde : ℝ → Tensor4 1 1)
      (hBtilde_low : ∀ ω, IsLowRankTensor 1 (Btilde ω)),
      S₁Star.PosDef ∧ S₂Star.PosDef ∧ (∀ i, (Ss i).PosSemidef) ∧
      X 0 ≠ 0 ∧ B₀ ≠ 0 ∧ Btilde 1 ≠ B₀ ∧
      (∀ i, X i = gaussianLogMap m₁Star S₁Star (ms i) (Ss i)) ∧
      (∀ i, IsInGaussianLogRange (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀_low) (X i))) ∧
      (∀ i, Measurable (fun ω ↦ vechStar (xiToAugMat (E i ω)))) ∧
      iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E i ω))) (gaussianReal 0 1) ∧
      (∀ i (A : XiSpace 1),
        HasGaussianLaw (fun ω ↦ xiInner m₂Star S₂Star (E i ω) A) (gaussianReal 0 1)) ∧
      (∀ i (A : XiSpace 1),
        ∫ ω, xiInner m₂Star S₂Star (E i ω) A ∂(gaussianReal 0 1) = 0) ∧
      (∀ i, Integrable (fun ω ↦ xiNormSq m₂Star S₂Star (E i ω)) (gaussianReal 0 1)) ∧
      (∀ i, ∫ ω, xiNormSq m₂Star S₂Star (E i ω) ∂(gaussianReal 0 1) = 1) ∧
      (∀ i ω, Y i ω = gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀_low) (X i) + E i ω) ∧
      (∀ ω B (hB : IsBasicTensor B),
        lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) (Btilde ω)
          (isLowRankTensor_isBasicTensor (hBtilde_low ω)) ≤
        lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) B hB) ∧
      (∀ ω i, IsInGaussianLogRange
        (gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde_low ω)) (X i))) ∧
      (∀ ω, inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω)
        (isLowRankTensor_isBasicTensor (hBtilde_low ω)) B₀
        (isLowRankTensor_isBasicTensor hB₀_low) ms Ss = |ω|) ∧
      (∀ M : ℝ, 0 < M →
        (gaussianReal 0 1).real {ω | M * ((1 * 1 : ℝ) / Real.sqrt (1 : ℝ)) <
          inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω)
            (isLowRankTensor_isBasicTensor (hBtilde_low ω)) B₀
            (isLowRankTensor_isBasicTensor hB₀_low) ms Ss} ≤ 16 / M ^ 2) ∧
      (∀ M : ℝ, 1 ≤ M →
        (gaussianReal 0 1).real {ω | M * Real.sqrt ((1 * (1 + 1) : ℝ) / (1 : ℝ)) <
          inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω)
            (isLowRankTensor_isBasicTensor (hBtilde_low ω)) B₀
            (isLowRankTensor_isBasicTensor hB₀_low) ms Ss} ≤ 3200 / M) := by
  let μ : Measure ℝ := gaussianReal 0 1
  let m₁Star : EuclideanSpace ℝ (Fin 1) := 0
  let S₁Star : Matrix (Fin 1) (Fin 1) ℝ := 1
  let m₂Star : EuclideanSpace ℝ (Fin 1) := 0
  let S₂Star : Matrix (Fin 1) (Fin 1) ℝ := 1
  let ms : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let Ss : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let X : Fin 1 → XiSpace 1 := fun i ↦ gaussianLogMap m₁Star S₁Star (ms i) (Ss i)
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A₂ : Matrix (Fin 2) (Fin 1) ℝ := ![![1 / 4], ![0]]
  let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A₄ : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]
  let B₀ : Tensor4 1 1 := blockTensor4 A₁ A₂ A₃ A₄
  have hB₀_low : IsLowRankTensor 1 B₀ := ⟨A₁, A₂, A₃, A₄, rfl⟩
  let E : Fin 1 → ℝ → XiSpace 1 := fun _ ω ↦ ⟨WithLp.toLp 2 (fun _ ↦ ω), 0, Matrix.isSymm_zero⟩
  let Y : Fin 1 → ℝ → XiSpace 1 :=
    fun i ω ↦ gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀_low) (X i) + E i ω
  let A₂tilde : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun ω ↦ ![![1 / 4 + ω], ![0]]
  let Btilde : ℝ → Tensor4 1 1 := fun ω ↦ blockTensor4 A₁ (A₂tilde ω) A₃ A₄
  have hBtilde_low : ∀ ω, IsLowRankTensor 1 (Btilde ω) := fun ω ↦
    ⟨A₁, A₂tilde ω, A₃, A₄, rfl⟩
  have hX0_a : (X 0).a = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    simp [X, m₁Star, ms]
  have hX0_V : (X 0).V = 0 := by
    simp [X, S₁Star, Ss, gaussianTransportMat_self Matrix.PosDef.one]
  have hX0_ne : X 0 ≠ 0 := fun h0 ↦ by
    have ha := congrArg (fun x : XiSpace 1 ↦ x.a.ofLp 0) h0
    rw [hX0_a] at ha; norm_num at ha
  have hB0_ne : B₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun B : Tensor4 1 1 ↦ B 0 0 0 0) h0
    simp only [B₀, blockTensor4_def, cpTensor4_def, symmTensor4_zero_col, Pi.smul_apply,
      Pi.add_apply, Finset.sum_apply, outerProd4_apply, Matrix.col_apply, smul_eq_mul] at hval
    simp [A₁, A₂, A₃, A₄] at hval
  have hBtilde_ne : Btilde 1 ≠ B₀ := fun hEq ↦ by
    have hval := congrArg (fun B : Tensor4 1 1 ↦ B 0 0 0 0) hEq
    simp only [Btilde, B₀, blockTensor4_def, cpTensor4_def, symmTensor4_zero_col, Pi.smul_apply,
      Pi.add_apply, Finset.sum_apply, outerProd4_apply, Matrix.col_apply, smul_eq_mul] at hval
    simp [A₁, A₂, A₂tilde, A₃, A₄] at hval
    norm_num at hval
  have hgam_B₀ : ∀ i, (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀_low) (X i)).a =
      WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ)) ∧
      (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀_low) (X i)).V = 0 := fun i ↦ by
    fin_cases i; refine ⟨?_, ?_⟩
    · ext r; fin_cases r
      rw [gammaLin_a, gammaAugMat_def, tensorContract₂_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, xiToAugMat_zero_col, xiToAugMat_succ_col,
        hX0_a, hX0_V]
      simp only [B₀, blockTensor4_def, cpTensor4_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Fin.sum_univ_one, symmTensor4_zero_col, outerProd4_apply, Matrix.col_apply]
      simp [A₁, A₂, A₃, A₄]; norm_num
    · ext r s; fin_cases r; fin_cases s
      rw [gammaLin_V, gammaAugMat_def, tensorContract₂_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, xiToAugMat_zero_col, xiToAugMat_succ_col,
        hX0_a, hX0_V]
      simp only [B₀, blockTensor4_def, cpTensor4_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Fin.sum_univ_one, symmTensor4_succ_col, outerProd4_apply, Matrix.col_apply]
      simp [A₁, A₂, A₃, A₄]
  have hgam_Btilde : ∀ ω i,
      (gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde_low ω)) (X i)).a =
        WithLp.toLp 2 (fun _ ↦ 1 / 4 + ω) ∧
      (gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde_low ω)) (X i)).V = 0 :=
    fun ω i ↦ by
    fin_cases i; refine ⟨?_, ?_⟩
    · ext r; fin_cases r
      rw [gammaLin_a, gammaAugMat_def, tensorContract₂_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, xiToAugMat_zero_col, xiToAugMat_succ_col,
        hX0_a, hX0_V]
      simp only [Btilde, blockTensor4_def, cpTensor4_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Fin.sum_univ_one, symmTensor4_zero_col, outerProd4_apply, Matrix.col_apply]
      simp [A₁, A₂tilde, A₃, A₄]; ring
    · ext r s; fin_cases r; fin_cases s
      rw [gammaLin_V, gammaAugMat_def, tensorContract₂_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, xiToAugMat_zero_col, xiToAugMat_succ_col,
        hX0_a, hX0_V]
      simp only [Btilde, blockTensor4_def, cpTensor4_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Fin.sum_univ_one, symmTensor4_succ_col, outerProd4_apply, Matrix.col_apply]
      simp [A₁, A₂tilde, A₃, A₄]
  have hlog₀ : ∀ i,
      IsInGaussianLogRange (gammaLin B₀ (isLowRankTensor_isBasicTensor hB₀_low) (X i)) :=
    fun i ↦ by
    rw [isInGaussianLogRange_iff, (hgam_B₀ i).2, zero_add]; exact Matrix.PosDef.one.posSemidef
  have hlog_tilde : ∀ ω i, IsInGaussianLogRange
      (gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde_low ω)) (X i)) :=
    fun ω i ↦ by
    rw [isInGaussianLogRange_iff, (hgam_Btilde ω i).2, zero_add]
    exact Matrix.PosDef.one.posSemidef
  have hE_meas : ∀ i, Measurable (fun ω ↦ vechStar (xiToAugMat (E i ω))) := fun _ ↦
    measurable_pi_iff.mpr fun ⟨⟨_, q⟩, _⟩ ↦ by
      rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨_, rfl⟩
      · simp only [vechStar_apply, E, xiToAugMat_zero_col]
        exact measurable_id
      · simp [vechStar_apply, E]
  have hE_indep : iIndepFun (fun i ω ↦ vechStar (xiToAugMat (E i ω))) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S _ _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by ext i; fin_cases i; simp [h0]
      subst hS; simp
    · have hS : S = ∅ := by ext i; fin_cases i; simp [h0]
      subst hS; simp
  have hinner_eq : ∀ i (A : XiSpace 1) ω,
      xiInner m₂Star S₂Star (E i ω) A = A.a.ofLp 0 * ω := fun _ A ω ↦ by
    simp [xiInner_def, m₂Star, S₂Star, E, PiLp.inner_apply, RCLike.inner_apply]
  have hE_gauss : ∀ i (A : XiSpace 1),
      HasGaussianLaw (fun ω ↦ xiInner m₂Star S₂Star (E i ω) A) μ := fun i A ↦ by
    have heq : (fun ω ↦ xiInner m₂Star S₂Star (E i ω) A) = fun ω ↦ A.a.ofLp 0 • (id ω) :=
      funext (hinner_eq i A)
    rw [heq]; exact IsGaussian.hasGaussianLaw_id.fun_smul (A.a.ofLp 0)
  have hE_mean : ∀ i (A : XiSpace 1), ∫ ω, xiInner m₂Star S₂Star (E i ω) A ∂μ = 0 := fun i A ↦ by
    simp_rw [hinner_eq i A]
    rw [integral_const_mul (A.a.ofLp 0) (fun ω : ℝ ↦ ω)]
    have hmean_id : ∫ ω : ℝ, ω ∂μ = 0 := by simp [μ]
    rw [hmean_id, mul_zero]
  have hnormSq_eq : ∀ i ω, xiNormSq m₂Star S₂Star (E i ω) = ω ^ 2 := fun _ ω ↦ by
    simp [xiNormSq_def, m₂Star, S₂Star, E, EuclideanSpace.norm_sq_eq]
  have hE_int : ∀ i, Integrable (fun ω ↦ xiNormSq m₂Star S₂Star (E i ω)) μ := fun i ↦ by
    simp_rw [hnormSq_eq i]
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp
      IsGaussian.hasGaussianLaw_id.memLp_two
  have hE_trace : ∀ i, ∫ ω, xiNormSq m₂Star S₂Star (E i ω) ∂μ = 1 := fun i ↦ by
    simp_rw [hnormSq_eq i]; simpa [μ] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hBtilde_eq_Y : ∀ ω i,
      gammaLin (Btilde ω) (isLowRankTensor_isBasicTensor (hBtilde_low ω)) (X i) = Y i ω := by
    intro ω i
    refine XiSpace.ext ?_ ?_
    · ext r; rw [(hgam_Btilde ω i).1]; simp [Y, (hgam_B₀ i).1, E]
    · rw [(hgam_Btilde ω i).2]; simp [Y, (hgam_B₀ i).2, E]
  have hBtilde_opt : ∀ ω B (hB : IsBasicTensor B),
      lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) (Btilde ω)
        (isLowRankTensor_isBasicTensor (hBtilde_low ω)) ≤
      lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) B hB := fun ω B hB ↦ by
    have h0 : lsqObjective m₂Star S₂Star X (fun i ↦ Y i ω) (Btilde ω)
        (isLowRankTensor_isBasicTensor (hBtilde_low ω)) = 0 := by
      rw [lsqObjective_def]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hBtilde_eq_Y ω i, sub_self, xiNormSq_zero]
    rw [h0]; exact lsqObjective_nonneg m₂Star Matrix.PosDef.one.posSemidef _ _ B hB
  have hrisk_eq : ∀ ω, inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star (Btilde ω)
      (isLowRankTensor_isBasicTensor (hBtilde_low ω)) B₀
      (isLowRankTensor_isBasicTensor hB₀_low) ms Ss = |ω| := fun ω ↦ by
    rw [inSampleWassersteinRisk_def]
    simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    have hg1 : gammaGaussian m₁Star S₁Star m₂Star S₂Star (Btilde ω)
        (isLowRankTensor_isBasicTensor (hBtilde_low ω)) (ms 0) (Ss 0) =
        (WithLp.toLp 2 (fun _ ↦ 1 / 4 + ω), 1) := by
      rw [gammaGaussian_def, gaussianExpMap_def]
      change ((gammaLin (Btilde ω) _ (X 0)).a + _, _) = _
      rw [(hgam_Btilde ω 0).1, (hgam_Btilde ω 0).2]; simp [m₂Star, S₂Star]
    have hg2 : gammaGaussian m₁Star S₁Star m₂Star S₂Star B₀
        (isLowRankTensor_isBasicTensor hB₀_low) (ms 0) (Ss 0) =
        (WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ)), 1) := by
      rw [gammaGaussian_def, gaussianExpMap_def]
      change ((gammaLin B₀ _ (X 0)).a + _, _) = _
      rw [(hgam_B₀ 0).1, (hgam_B₀ 0).2]; simp [m₂Star, S₂Star]
    rw [hg1, hg2]
    have hw_eq : wassersteinDistGaussian
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / 4 + ω) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) = |ω| := by
      rw [prop_isomet_diag_class (U := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (by simp) (by simp) (by simp) (by simp) Matrix.PosDef.one Matrix.PosDef.one.posSemidef
        Matrix.PosDef.one.posSemidef m₂Star _ _]
      simp only [gaussianLogMap_a, gaussianLogMap_V, gaussianTransportMat_self Matrix.PosDef.one,
        m₂Star, map_zero, sub_zero, sub_self, XiSpace.sub_a, XiSpace.sub_V, xiNorm_def,
        xiNormSq_def, add_zero, Matrix.zero_mul, Matrix.trace_zero]
      rw [Real.sqrt_sq_eq_abs]
      have hnorm : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / 4 + ω) -
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ))‖ = |ω| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
      simpa using hnorm
    change Real.sqrt (wassersteinDistGaussian
      (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 / 4 + ω) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2) = |ω|
    rw [hw_eq, Real.sqrt_sq (abs_nonneg ω)]
  refine ⟨m₁Star, S₁Star, m₂Star, S₂Star, ms, Ss, X, B₀, hB₀_low, E, Y, Btilde, hBtilde_low,
    Matrix.PosDef.one, Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one.posSemidef,
    hX0_ne, hB0_ne, hBtilde_ne, fun _ ↦ rfl, hlog₀, hE_meas, hE_indep, hE_gauss, hE_mean,
    hE_int, hE_trace, fun _ _ ↦ rfl, hBtilde_opt, hlog_tilde, hrisk_eq, ?_, ?_⟩
  · intro M hM
    have h := thm_conv_rate_basic_tail_le (n := 1) (d₁ := 1) (d₂ := 1) le_rfl le_rfl le_rfl hM
      m₁Star S₁Star m₂Star Matrix.PosDef.one ms Ss X (fun _ ↦ rfl) B₀
      (isLowRankTensor_isBasicTensor hB₀_low) hlog₀ E Y Btilde
      (fun ω ↦ isLowRankTensor_isBasicTensor (hBtilde_low ω))
      hE_meas hE_indep hE_mean hE_int (fun i ↦ (hE_trace i).le) (fun _ _ ↦ rfl) hBtilde_opt
      hlog_tilde
    dsimp only [μ, S₂Star] at h
    simpa only [Nat.cast_one] using h
  · intro M hM
    have h := thm_conv_rate_low_tail_le (n := 1) (d₁ := 1) (d₂ := 1) (K := 1) le_rfl le_rfl le_rfl
      hM m₁Star S₁Star m₂Star Matrix.PosDef.one ms Ss X (fun _ ↦ rfl) B₀ hB₀_low hlog₀ E Y Btilde
      hBtilde_low hE_meas hE_indep hE_gauss hE_mean hE_int (fun i ↦ (hE_trace i).le)
      (fun _ _ ↦ rfl) (fun ω B hB ↦ hBtilde_opt ω B (isLowRankTensor_isBasicTensor hB))
      hlog_tilde
    dsimp only [μ, S₂Star] at h
    simpa only [Nat.cast_one] using h

end NonVacuityWitness

end Papers.arxiv_2307_06137

end
