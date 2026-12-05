module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Miura, Toshiki Shibahara, Masanobu
   Kii, Atsunori Ichikawa, Juko Yamamoto, Koji Chida, "On R\'{e}nyi Differential Privacy in
   Statistics-Based Synthetic Data Generation", arXiv:2303.17849 (v1),
   https://arxiv.org/abs/2303.17849v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17849.MatrixLemmas

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Difference Representations, Positive-Definiteness, and $L_1$/$L_2$ Bounds

Record-addition ($s = 1$), record-removal ($s = -1$), and reverse bounded-bridge ($D_3 \to D_2$)
mean/covariance difference identities, positive-definiteness of Rényi covariance combinations,
$L_1$ upper bounds, and $L_2$ lower bounds from `arXiv:2303.17849v1`, under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2303.17849v1`)

- `\label{lem:private-diff}` (`main.tex:426-437`): `unboundedAddAdj_record_isNormalized`,
  `sampleMean_sub_of_unboundedAddAdj`, `sampleMean_sub_eq_of_unboundedAddAdj`,
  `sampleCov_sub_smul_of_unboundedAddAdj`, `sampleMean_sub_of_unboundedRemoveAdj`,
  `sampleMean_sub_eq_of_unboundedRemoveAdj`, `sampleCov_sub_smul_of_unboundedRemoveAdj`.
- `\label{lem:private-pos}` (`main.tex:441-469`): `posDef_sampleCov_of_unboundedAddAdj`,
  `dotProduct_comb_ge_of_unboundedAddAdj`, `posDef_comb_of_unboundedAddAdj`,
  `posDef_invComb_of_unboundedAddAdj`, `posDef_sampleCov_of_unboundedRemoveAdj`,
  `dotProduct_comb_ge_of_unboundedRemoveAdj`, `posDef_comb_of_unboundedRemoveAdj`,
  `posDef_invComb_of_unboundedRemoveAdj`, `dotProduct_revComb_ge_of_unboundedAddAdj`,
  `posDef_revComb_of_unboundedAddAdj`, `posDef_invRevComb_of_unboundedAddAdj`.
- `\label{lem:private-l1-max}` (`main.tex:471-497`): `l1_add_le`, `l1_remove_le`, `l1_rev_le`.
- `\label{lem:private-l2-min}` (`main.tex:500-545`): `l2_add_lower_pos`, `l2_add_ge`,
  `l2_remove_lower_pos`, `l2_remove_ge`, `l2_rev_lower_pos`, `l2_rev_ge`.

## Formalization Notes

None in this difference-bounds module.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2303_17849

/-! ### Mean and Covariance Difference Representations -/

private lemma sum_option_equiv {M M' : Type*} [AddCommMonoid M'] {n : ℕ}
    (e : Fin (n + 1) ≃ Option (Fin n)) {D₁ : Fin n → M} {D₂ : Fin (n + 1) → M} {x : M}
    (he : ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁) (f : M → M') :
    ∑ j : Fin (n + 1), f (D₂ j) = f x + ∑ i : Fin n, f (D₁ i) := by
  rw [Fintype.sum_equiv e (fun j ↦ f (D₂ j)) (fun o ↦ f (Option.elim o x D₁))
    fun j ↦ by rw [he j], Fintype.sum_option]; rfl

/-- An unbounded addition witness `x` between `D₁` and a normalized dataset `D₂` is a normalized
record. -/
theorem unboundedAddAdj_record_isNormalized {d n : ℕ}
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : IsNormalizedDataset D₂)
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁) :
    IsNormalizedRecord x := by
  have hx : x = D₂ (e.symm none) := by
    simpa [Equiv.apply_symm_apply, Option.elim_none] using (he (e.symm none)).symm
  exact hx ▸ hD₂.apply (e.symm none)

/-- Difference of sample means under unbounded record addition:
$\mu_2 - \mu_1 = \frac{1}{n + 1}(x - \mu_1)$. -/
theorem sampleMean_sub_of_unboundedAddAdj {d n : ℕ} (hn : 0 < n)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁) :
    sampleMean D₂ - sampleMean D₁ = ((n + 1 : ℝ))⁻¹ • (x - sampleMean D₁) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; ext k
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sampleMean_apply]
  rw [Nat.cast_add, Nat.cast_one, sum_option_equiv e he (fun v ↦ v k)]; field_simp; ring

/-- Expanded difference of sample means under unbounded record addition:
$\mu_2 - \mu_1 = \frac{1}{n + 1} x - \frac{1}{n(n + 1)} \sum_{i=1}^n x_i$. -/
theorem sampleMean_sub_eq_of_unboundedAddAdj {d n : ℕ} (hn : 0 < n)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁) :
    sampleMean D₂ - sampleMean D₁ =
      ((n + 1 : ℝ))⁻¹ • x - (((n : ℝ) * ((n : ℝ) + 1))⁻¹) • ∑ i : Fin n, D₁ i := by
  rw [sampleMean_sub_of_unboundedAddAdj hn he, smul_sub, sampleMean_def, smul_smul, ← mul_inv_rev]

/-- Difference of sample covariances under unbounded record addition:
$\Sigma_2 - \frac{n}{n + 1}\Sigma_1 = \frac{n}{(n + 1)^2}(x - \mu_1)(x - \mu_1)^\top$. -/
theorem sampleCov_sub_smul_of_unboundedAddAdj {d n : ℕ} (hn : 0 < n)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁) :
    sampleCov D₂ - ((n : ℝ) / ((n : ℝ) + 1)) • sampleCov D₁ =
      ((n : ℝ) / ((n : ℝ) + 1) ^ 2) •
        Matrix.vecMulVec (x - sampleMean D₁).ofLp (x - sampleMean D₁).ofLp := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm : ∀ l : Fin d,
      sampleMean D₂ l = sampleMean D₁ l + ((n : ℝ) + 1)⁻¹ * (x l - sampleMean D₁ l) := fun l ↦ by
    have h := congrArg (fun v ↦ v l) (sampleMean_sub_of_unboundedAddAdj hn he)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h; linarith
  ext j k
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    sampleCov_apply]
  rw [Nat.cast_add, Nat.cast_one, sum_option_equiv e he (fun v ↦ v j * v k), hm j, hm k]
  change _ = _ * ((x j - sampleMean D₁ j) * (x k - sampleMean D₁ k)); field_simp; ring

/-- Difference of sample means under unbounded record removal:
$\mu_2 - \mu_1 = -\frac{1}{n}(x - \mu_1)$ for $\#D_1 = n + 1$, $\#D_2 = n$. -/
theorem sampleMean_sub_of_unboundedRemoveAdj {d n : ℕ} (hn : 0 < n)
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₁ j = Option.elim (e j) x D₂) :
    sampleMean D₂ - sampleMean D₁ = -((n : ℝ)⁻¹ • (x - sampleMean D₁)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; ext k
  have hk := congrArg (fun v ↦ v k) (sampleMean_sub_of_unboundedAddAdj hn he)
  simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
  field_simp at hk ⊢; linarith

/-- Expanded difference of sample means under unbounded record removal:
$\mu_2 - \mu_1 = -\frac{1}{n}x + \frac{1}{(n + 1)n}\sum_{i=1}^{n+1} x_i$. -/
theorem sampleMean_sub_eq_of_unboundedRemoveAdj {d n : ℕ} (hn : 0 < n)
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₁ j = Option.elim (e j) x D₂) :
    sampleMean D₂ - sampleMean D₁ =
      -((n : ℝ)⁻¹ • x) + (((((n : ℝ) + 1) * (n : ℝ))⁻¹)) • ∑ i : Fin (n + 1), D₁ i := by
  rw [sampleMean_sub_of_unboundedRemoveAdj hn he, smul_sub, neg_sub, sub_eq_neg_add,
    sampleMean_def, Nat.cast_add, Nat.cast_one, smul_smul, ← mul_inv_rev,
    mul_comm ((n : ℝ) + 1) (n : ℝ)]

/-- Difference of sample covariances under unbounded record removal:
$\Sigma_2 - \frac{n + 1}{n}\Sigma_1 = -\frac{n + 1}{n^2}(x - \mu_1)(x - \mu_1)^\top$. -/
theorem sampleCov_sub_smul_of_unboundedRemoveAdj {d n : ℕ} (hn : 0 < n)
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₁ j = Option.elim (e j) x D₂) :
    sampleCov D₂ - (((n : ℝ) + 1) / (n : ℝ)) • sampleCov D₁ =
      -((((n : ℝ) + 1) / (n : ℝ) ^ 2)) •
        Matrix.vecMulVec (x - sampleMean D₁).ofLp (x - sampleMean D₁).ofLp := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcov := sampleCov_sub_smul_of_unboundedAddAdj hn he
  have hx2 : ∀ k : Fin d,
      (x - sampleMean D₂).ofLp k = ((n : ℝ) + 1) / (n : ℝ) * (x - sampleMean D₁).ofLp k := by
    intro k
    have hk := congrArg (fun v ↦ v k) (sampleMean_sub_of_unboundedRemoveAdj hn he)
    simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
    field_simp at hk ⊢; linarith
  ext j k
  have hjk := congrFun (congrFun hcov j) k
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at hjk ⊢
  rw [hx2 j, hx2 k] at hjk
  have hmul := congrArg (HMul.hMul (((n : ℝ) + 1) / (n : ℝ))) hjk
  field_simp at hmul ⊢; linarith

/-! ### Positive-Definiteness of Covariance Combinations -/

private lemma sampleCov_comb_add_eq {d n : ℕ} (hn : 0 < n) (α : ℝ)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₂ j = Option.elim (e j) x D₁) :
    (1 - α) • sampleCov D₁ + α • sampleCov D₂ =
      (1 - α / ((n : ℝ) + 1)) • sampleCov D₁ + (α * ((n : ℝ) / ((n : ℝ) + 1) ^ 2)) •
        Matrix.vecMulVec (x - sampleMean D₁).ofLp (x - sampleMean D₁).ofLp := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [eq_add_of_sub_eq' (sampleCov_sub_smul_of_unboundedAddAdj hn he), smul_add, smul_smul,
    smul_smul, ← add_assoc, ← add_smul]
  congr 2; field_simp; ring

private lemma sampleCov_comb_remove_eq {d n : ℕ} (hn : 0 < n) (α : ℝ)
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₁ j = Option.elim (e j) x D₂) :
    (1 - α) • sampleCov D₁ + α • sampleCov D₂ =
      (((n : ℝ) + α) / (n : ℝ)) • sampleCov D₁ + (-(α * (((n : ℝ) + 1) / (n : ℝ) ^ 2))) •
        Matrix.vecMulVec (x - sampleMean D₁).ofLp (x - sampleMean D₁).ofLp := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [eq_add_of_sub_eq' (sampleCov_sub_smul_of_unboundedRemoveAdj hn he), smul_add, smul_smul,
    smul_smul, ← add_assoc, ← add_smul]
  congr 2; exacts [by field_simp; ring, by ring]

private lemma sampleCov_comb_rev_eq {d n : ℕ} (hn : 0 < n) (β : ℝ)
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {e : Fin (n + 1) ≃ Option (Fin n)}
    (he : ∀ j : Fin (n + 1), D₃ j = Option.elim (e j) x D₂) :
    (1 - β) • sampleCov D₃ + β • sampleCov D₂ =
      (((n : ℝ) + β) / ((n : ℝ) + 1)) • sampleCov D₂ +
        (-(((β - 1) * (n : ℝ)) / ((n : ℝ) + 1) ^ 2)) •
          Matrix.vecMulVec (x - sampleMean D₂).ofLp (x - sampleMean D₂).ofLp := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [eq_add_of_sub_eq' (sampleCov_sub_smul_of_unboundedAddAdj hn he), smul_add, smul_smul,
    smul_smul, add_right_comm, ← add_smul]
  congr 2 <;> · field_simp; ring

private lemma dotProduct_vecMulVec_self {d : ℕ} (z v : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ (Matrix.vecMulVec v.ofLp v.ofLp *ᵥ z.ofLp) = (z.ofLp ⬝ᵥ v.ofLp) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
    sq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_vecMulVec_le {d n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsNormalizedRecord x)
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : IsNormalizedDataset D)
    (z : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ (Matrix.vecMulVec (x - sampleMean D).ofLp (x - sampleMean D).ofLp *ᵥ z.ofLp) ≤
      σ * tauParam d σ * ‖z‖ ^ 2 := by
  have hinner : z.ofLp ⬝ᵥ (x - sampleMean D).ofLp = ⟪z, x - sampleMean D⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [dotProduct_vecMulVec_self, hinner]
  have h1 : ⟪z, x - sampleMean D⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖x - sampleMean D‖ ^ 2 := by
    rw [← sq_abs ⟪z, x - sampleMean D⟫_ℝ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z (x - sampleMean D)) 2
  have hτ : 4 * (d : ℝ) = σ * tauParam d σ := by rw [tauParam_def]; field_simp
  have h2 := (norm_sq_sub_sampleMean_le_four_mul_dim hn hx hD).trans_eq hτ
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖z‖)).trans_eq (by ring))

private lemma dotProduct_sub_vecMulVec_ge {d n : ℕ} (hn : 0 < n) {σ c₁ c₂ : ℝ} (hσ : 0 < σ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : InSigmaClass d n σ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsNormalizedRecord x) (z : EuclideanSpace ℝ (Fin d)) :
    (c₁ * σ - c₂ * σ * tauParam d σ) * ‖z‖ ^ 2 ≤
      z.ofLp ⬝ᵥ ((c₁ • sampleCov D + (-c₂) •
        Matrix.vecMulVec (x - sampleMean D).ofLp (x - sampleMean D).ofLp) *ᵥ z.ofLp) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (dotProduct_ge_sigma_of_inSigmaClass hD z) hc₁
  have h2 := mul_le_mul_of_nonneg_left
    (dotProduct_vecMulVec_le hn hσ hx hD.isNormalizedDataset z) hc₂
  linarith

private lemma comb_isHermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℝ) : (a • A + b • B).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, hA.eq, hB.eq]

private lemma posDef_of_dotProduct_ge {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ z : EuclideanSpace ℝ (Fin d), c * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) :
    A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_
  have hy : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    fun h ↦ hx (congrArg WithLp.ofLp h)
  exact (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))).trans_le (hbound _)

private lemma tauParam_lt_n_of_lt_bound {d n : ℕ} (hn : 0 < n) {σ α : ℝ}
    (hτ : (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ) (hα₁ : 1 < α)
    (hα₂ : α < (n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ))) :
    tauParam d σ < (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < tauParam d σ * ((n : ℝ) + 1) - (n : ℝ) := by
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hτ]
  have hlt := (lt_div_iff₀ hden).mp (hα₁.trans hα₂)
  exact lt_of_mul_lt_mul_right (by linarith : tauParam d σ * ((n : ℝ) + 1) < (n : ℝ) * (n + 1))
    (by positivity)

private lemma revComb_num_pos {d n : ℕ} {σ β : ℝ} (hβ : UnboundedCond d σ β n) :
    0 < ((n : ℝ) + β) * ((n : ℝ) + 1) - (β - 1) * (n : ℝ) * tauParam d σ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hβ.pos_n
  have hβ_pos : 0 < β := zero_lt_one.trans hβ.one_lt_alpha
  have hτ_pos := hβ.tau_pos; have hden := hβ.denom2_pos
  rw [show ((n : ℝ) + β) * ((n : ℝ) + 1) - (β - 1) * (n : ℝ) * tauParam d σ =
      ((n : ℝ) * ((n : ℝ) + β) - β * ((n : ℝ) + 1) * tauParam d σ) +
        ((n : ℝ) + β) + (β + (n : ℝ)) * tauParam d σ by ring]; positivity

/-- Under unbounded record addition with $D_1 \in \mathcal{D}_\sigma$, $\Sigma_2$ is positive
definite. -/
theorem posDef_sampleCov_of_unboundedAddAdj {d n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hAdj : UnboundedAddAdj D₁ D₂) :
    (sampleCov D₂).PosDef := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₁ D₂).mp hAdj
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpsd :
      (Matrix.vecMulVec (x - sampleMean D₁).ofLp (x - sampleMean D₁).ofLp).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (x - sampleMean D₁).ofLp
  rw [eq_add_of_sub_eq' (sampleCov_sub_smul_of_unboundedAddAdj hn he)]
  exact ((hD₁.posDef hσ).smul (by positivity)).add_posSemidef (hpsd.smul (by positivity))

/-- Lower quadratic-form bound for $\Sigma_\alpha = (1 - \alpha)\Sigma_1 + \alpha\Sigma_2$
under unbounded record addition. -/
theorem dotProduct_comb_ge_of_unboundedAddAdj {d n : ℕ} (hn : 0 < n) {σ α : ℝ}
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hAdj : UnboundedAddAdj D₁ D₂)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ (n : ℝ) + 1) (z : EuclideanSpace ℝ (Fin d)) :
    σ * (1 - α / ((n : ℝ) + 1)) * ‖z‖ ^ 2 ≤
      z.ofLp ⬝ᵥ (((1 - α) • sampleCov D₁ + α • sampleCov D₂) *ᵥ z.ofLp) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₁ D₂).mp hAdj
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sampleCov_comb_add_eq hn α he, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_vecMulVec_self]
  have hc₁ : 0 ≤ 1 - α / ((n : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hα₁
  have hc₂ : 0 ≤ α * ((n : ℝ) / ((n : ℝ) + 1) ^ 2) *
      (z.ofLp ⬝ᵥ (x - sampleMean D₁).ofLp) ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left (dotProduct_ge_sigma_of_inSigmaClass hD₁ z) hc₁]

/-- Positive-definiteness of $\Sigma_\alpha$ under unbounded record addition. -/
theorem posDef_comb_of_unboundedAddAdj {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hAdj : UnboundedAddAdj D₁ D₂)
    (hα₀ : 0 ≤ α) (hα₁ : α < (n : ℝ) + 1) :
    ((1 - α) • sampleCov D₁ + α • sampleCov D₂).PosDef :=
  posDef_of_dotProduct_ge
    (comb_isHermitian (sampleCov_isHermitian D₁) (sampleCov_isHermitian D₂) (1 - α) α)
    (mul_pos hσ (sub_pos.mpr ((div_lt_one (by positivity)).mpr hα₁)))
    (dotProduct_comb_ge_of_unboundedAddAdj hn hD₁ hAdj hα₀ hα₁.le)

/-- Positive-definiteness of $T_\alpha$ under unbounded record addition. -/
theorem posDef_invComb_of_unboundedAddAdj {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hAdj : UnboundedAddAdj D₁ D₂)
    (hα₀ : 0 ≤ α) (hα₁ : α < (n : ℝ) + 1) :
    (α • (sampleCov D₁)⁻¹ + (1 - α) • (sampleCov D₂)⁻¹).PosDef :=
  (posDef_invAlphaComb_iff (hD₁.posDef hσ)
    (posDef_sampleCov_of_unboundedAddAdj hn hσ hD₁ hAdj) α).mpr
    (posDef_comb_of_unboundedAddAdj hn hσ hD₁ hAdj hα₀ hα₁)

/-- Under unbounded record removal with $\tau < n$, $\Sigma_2$ is positive definite. -/
theorem posDef_sampleCov_of_unboundedRemoveAdj {d n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d (n + 1) σ D₁) (hAdj : UnboundedAddAdj D₂ D₁)
    (htau : tauParam d σ < (n : ℝ)) :
    (sampleCov D₂).PosDef := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₂ D₁).mp hAdj
  have hx := unboundedAddAdj_record_isNormalized hD₁.isNormalizedDataset he
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : 0 < (n : ℝ) - tauParam d σ := sub_pos.mpr htau
  have hc : 0 < (((n : ℝ) + 1) / (n : ℝ) ^ 2) * σ * ((n : ℝ) - tauParam d σ) := by positivity
  refine posDef_of_dotProduct_ge (sampleCov_isHermitian D₂) hc fun z ↦ ?_
  rw [eq_add_of_sub_eq' (sampleCov_sub_smul_of_unboundedRemoveAdj hn he)]
  have hle := dotProduct_sub_vecMulVec_ge (Nat.succ_pos n) hσ (by positivity) (by positivity)
    hD₁ hx z (c₁ := ((n : ℝ) + 1) / (n : ℝ)) (c₂ := ((n : ℝ) + 1) / (n : ℝ) ^ 2)
  rwa [show (((n : ℝ) + 1) / (n : ℝ) ^ 2) * σ * ((n : ℝ) - tauParam d σ) * ‖z‖ ^ 2 =
      (((n : ℝ) + 1) / (n : ℝ) * σ - ((n : ℝ) + 1) / (n : ℝ) ^ 2 * σ * tauParam d σ) *
        ‖z‖ ^ 2 by field_simp]

/-- Lower quadratic-form bound for $\Sigma_\alpha$ under unbounded record removal. -/
theorem dotProduct_comb_ge_of_unboundedRemoveAdj {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d (n + 1) σ D₁) (hAdj : UnboundedAddAdj D₂ D₁)
    (hα₀ : 0 ≤ α) (z : EuclideanSpace ℝ (Fin d)) :
    (σ * (((n : ℝ) * ((n : ℝ) + α) - α * ((n : ℝ) + 1) * tauParam d σ) / (n : ℝ) ^ 2)) *
        ‖z‖ ^ 2 ≤
      z.ofLp ⬝ᵥ (((1 - α) • sampleCov D₁ + α • sampleCov D₂) *ᵥ z.ofLp) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₂ D₁).mp hAdj
  have hx := unboundedAddAdj_record_isNormalized hD₁.isNormalizedDataset he
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sampleCov_comb_remove_eq hn α he]
  have hle := dotProduct_sub_vecMulVec_ge (Nat.succ_pos n) hσ (by positivity) (by positivity)
    hD₁ hx z (c₁ := ((n : ℝ) + α) / (n : ℝ)) (c₂ := α * (((n : ℝ) + 1) / (n : ℝ) ^ 2))
  rwa [show (σ * (((n : ℝ) * ((n : ℝ) + α) -
      α * ((n : ℝ) + 1) * tauParam d σ) / (n : ℝ) ^ 2)) * ‖z‖ ^ 2 =
      (((n : ℝ) + α) / (n : ℝ) * σ -
        α * (((n : ℝ) + 1) / (n : ℝ) ^ 2) * σ * tauParam d σ) * ‖z‖ ^ 2 by field_simp]

/-- Positive-definiteness of $\Sigma_\alpha$ under unbounded record removal. -/
theorem posDef_comb_of_unboundedRemoveAdj {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d (n + 1) σ D₁) (hAdj : UnboundedAddAdj D₂ D₁)
    (hτ : (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ) (hα₀ : 0 ≤ α)
    (hα₂ : α < (n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ))) :
    ((1 - α) • sampleCov D₁ + α • sampleCov D₂).PosDef := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden0 : 0 < tauParam d σ * ((n : ℝ) + 1) - (n : ℝ) := by
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hτ]
  have hden : 0 < (n : ℝ) * ((n : ℝ) + α) - α * ((n : ℝ) + 1) * tauParam d σ := by
    linarith [(lt_div_iff₀ hden0).mp hα₂]
  exact posDef_of_dotProduct_ge
    (comb_isHermitian (sampleCov_isHermitian D₁) (sampleCov_isHermitian D₂) (1 - α) α)
    (by positivity) (dotProduct_comb_ge_of_unboundedRemoveAdj hn hσ hD₁ hAdj hα₀)

/-- Positive-definiteness of $T_\alpha$ under unbounded record removal. -/
theorem posDef_invComb_of_unboundedRemoveAdj {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d (n + 1) σ D₁) (hAdj : UnboundedAddAdj D₂ D₁)
    (hτ : (n : ℝ) / ((n : ℝ) + 1) < tauParam d σ) (hα₁ : 1 < α)
    (hα₂ : α < (n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ))) :
    (α • (sampleCov D₁)⁻¹ + (1 - α) • (sampleCov D₂)⁻¹).PosDef :=
  (posDef_invAlphaComb_iff (hD₁.posDef hσ)
    (posDef_sampleCov_of_unboundedRemoveAdj hn hσ hD₁ hAdj
      (tauParam_lt_n_of_lt_bound hn hτ hα₁ hα₂)) α).mpr
    (posDef_comb_of_unboundedRemoveAdj hn hσ hD₁ hAdj hτ (zero_lt_one.trans hα₁).le hα₂)

/-- Lower quadratic-form bound for the reverse bounded bridge
$(1 - \beta)\Sigma_3 + \beta\Sigma_2$ using only $D_2 \in \mathcal{D}_\sigma$. -/
theorem dotProduct_revComb_ge_of_unboundedAddAdj {d n : ℕ} {σ β : ℝ}
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : InSigmaClass d n σ D₂) (hD₃ : IsNormalizedDataset D₃) (hAdj : UnboundedAddAdj D₂ D₃)
    (hβ : UnboundedCond d σ β n) (z : EuclideanSpace ℝ (Fin d)) :
    σ * ((((n : ℝ) + β) * ((n : ℝ) + 1) - (β - 1) * (n : ℝ) * tauParam d σ) /
        ((n : ℝ) + 1) ^ 2) * ‖z‖ ^ 2 ≤
      z.ofLp ⬝ᵥ (((1 - β) • sampleCov D₃ + β • sampleCov D₂) *ᵥ z.ofLp) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₂ D₃).mp hAdj
  have hx := unboundedAddAdj_record_isNormalized hD₃ he
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hβ.pos_n; have hβ_gt := hβ.one_lt_alpha
  rw [sampleCov_comb_rev_eq hβ.pos_n β he]
  have hle := dotProduct_sub_vecMulVec_ge hβ.pos_n hβ.pos_sigma (by positivity) (by positivity)
    hD₂ hx z (c₁ := ((n : ℝ) + β) / ((n : ℝ) + 1)) (c₂ := ((β - 1) * (n : ℝ)) / ((n : ℝ) + 1) ^ 2)
  rwa [show σ * ((((n : ℝ) + β) * ((n : ℝ) + 1) -
      (β - 1) * (n : ℝ) * tauParam d σ) / ((n : ℝ) + 1) ^ 2) * ‖z‖ ^ 2 =
      (((n : ℝ) + β) / ((n : ℝ) + 1) * σ -
        ((β - 1) * (n : ℝ)) / ((n : ℝ) + 1) ^ 2 * σ * tauParam d σ) * ‖z‖ ^ 2 by field_simp]

/-- Positive-definiteness of $(1 - \beta)\Sigma_3 + \beta\Sigma_2$ for the reverse bounded
bridge $D_3 \to D_2$. -/
theorem posDef_revComb_of_unboundedAddAdj {d n : ℕ} {σ β : ℝ}
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : InSigmaClass d n σ D₂) (hD₃ : IsNormalizedDataset D₃) (hAdj : UnboundedAddAdj D₂ D₃)
    (hβ : UnboundedCond d σ β n) :
    ((1 - β) • sampleCov D₃ + β • sampleCov D₂).PosDef := by
  have hσ := hβ.pos_sigma; have hnum := revComb_num_pos hβ
  exact posDef_of_dotProduct_ge
    (comb_isHermitian (sampleCov_isHermitian D₃) (sampleCov_isHermitian D₂) (1 - β) β)
    (by positivity) (dotProduct_revComb_ge_of_unboundedAddAdj hD₂ hD₃ hAdj hβ)

/-- Positive-definiteness of $\beta \Sigma_3^{-1} + (1 - \beta) \Sigma_2^{-1}$ for the reverse
bounded bridge $D_3 \to D_2$. -/
theorem posDef_invRevComb_of_unboundedAddAdj {d n : ℕ} {σ β : ℝ}
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : InSigmaClass d n σ D₂) (hD₃ : IsNormalizedDataset D₃) (hAdj : UnboundedAddAdj D₂ D₃)
    (hβ : UnboundedCond d σ β n) :
    (β • (sampleCov D₃)⁻¹ + (1 - β) • (sampleCov D₂)⁻¹).PosDef :=
  (posDef_invAlphaComb_iff (posDef_sampleCov_of_unboundedAddAdj hβ.pos_n hβ.pos_sigma hD₂ hAdj)
    (hD₂.posDef hβ.pos_sigma) β).mpr (posDef_revComb_of_unboundedAddAdj hD₂ hD₃ hAdj hβ)

/-! ### Upper Bounds on $L_1$ -/

private lemma l1_le_of_comb_bound {d m : ℕ} (hm : 0 < m) {c s rhs : ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hc : 0 < c)
    (hbound : ∀ z : EuclideanSpace ℝ (Fin d), c * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (A *ᵥ z.ofLp))
    {D : Fin m → EuclideanSpace ℝ (Fin d)} (hD : IsNormalizedDataset D)
    {x diff : EuclideanSpace ℝ (Fin d)} (hx : IsNormalizedRecord x)
    (hdiff : ‖diff‖ = |s| * ‖x - sampleMean D‖) (hdiv : s ^ 2 * (4 * (d : ℝ)) / c = rhs) :
    diff.ofLp ⬝ᵥ (A⁻¹ *ᵥ diff.ofLp) ≤ rhs := by
  have hinv := dotProduct_inv_le_of_posDef_bound hA hc hbound diff
  have hnorm_sq : ‖diff‖ ^ 2 ≤ s ^ 2 * (4 * (d : ℝ)) := by
    rw [hdiff, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_sq_sub_sampleMean_le_four_mul_dim hm hx hD) (sq_nonneg _)
  exact hinv.trans ((div_le_div_of_nonneg_right hnorm_sq hc.le).trans_eq hdiv)

/-- Upper bound on $L_1$ under unbounded record addition. -/
theorem l1_add_le {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hD₂ : IsNormalizedDataset D₂)
    (hAdj : UnboundedAddAdj D₁ D₂) (hα₀ : 0 ≤ α) (hα₁ : α < (n : ℝ) + 1) :
    (sampleMean D₁ - sampleMean D₂).ofLp ⬝ᵥ
        (((1 - α) • sampleCov D₁ + α • sampleCov D₂)⁻¹ *ᵥ (sampleMean D₁ - sampleMean D₂).ofLp) ≤
      tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₁ D₂).mp hAdj
  have hc : 0 < σ * (1 - α / ((n : ℝ) + 1)) :=
    mul_pos hσ (sub_pos.mpr ((div_lt_one (by positivity)).mpr hα₁))
  refine l1_le_of_comb_bound hn (posDef_comb_of_unboundedAddAdj hn hσ hD₁ hAdj hα₀ hα₁) hc
    (dotProduct_comb_ge_of_unboundedAddAdj hn hD₁ hAdj hα₀ hα₁.le) hD₁.isNormalizedDataset
    (unboundedAddAdj_record_isNormalized hD₂ he) (s := ((n : ℝ) + 1)⁻¹) ?_ ?_
  · rw [norm_sub_rev, sampleMean_sub_of_unboundedAddAdj hn he, norm_smul, Real.norm_eq_abs]
  · rw [tauParam_def]; have hsub : (n : ℝ) + 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'; field_simp

/-- Upper bound on $L_1$ under unbounded record removal. -/
theorem l1_remove_le {d n : ℕ} {σ α : ℝ}
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d (n + 1) σ D₁) (hAdj : UnboundedAddAdj D₂ D₁)
    (h : UnboundedCond d σ α n) :
    (sampleMean D₁ - sampleMean D₂).ofLp ⬝ᵥ
        (((1 - α) • sampleCov D₁ + α • sampleCov D₂)⁻¹ *ᵥ (sampleMean D₁ - sampleMean D₂).ofLp) ≤
      tauParam d σ / ((n : ℝ) * ((n : ℝ) + α) - α * ((n : ℝ) + 1) * tauParam d σ) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₂ D₁).mp hAdj
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n
  have hσ := h.pos_sigma; have hα₀ : 0 ≤ α := (zero_lt_one.trans h.one_lt_alpha).le
  have hden := h.denom2_pos
  have hα₂ : α < (n : ℝ) ^ 2 / (tauParam d σ * ((n : ℝ) + 1) - (n : ℝ)) :=
    (cParam_def d σ n ▸ h.lt_cParam).trans_le (min_le_right _ _)
  refine l1_le_of_comb_bound (Nat.succ_pos n)
    (posDef_comb_of_unboundedRemoveAdj h.pos_n hσ hD₁ hAdj h.tau_gt hα₀ hα₂) (by positivity)
    (dotProduct_comb_ge_of_unboundedRemoveAdj h.pos_n hσ hD₁ hAdj hα₀) hD₁.isNormalizedDataset
    (unboundedAddAdj_record_isNormalized hD₁.isNormalizedDataset he) (s := (n : ℝ)⁻¹) ?_ ?_
  · rw [norm_sub_rev, sampleMean_sub_of_unboundedRemoveAdj h.pos_n he, norm_neg, norm_smul,
      Real.norm_eq_abs]
  · rw [tauParam_def]; field_simp

/-- Upper bound on $L_1$ for the reverse bounded bridge $D_3 \to D_2$ using only
$D_2 \in \mathcal{D}_\sigma$. -/
theorem l1_rev_le {d n : ℕ} {σ β : ℝ}
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : InSigmaClass d n σ D₂) (hD₃ : IsNormalizedDataset D₃) (hAdj : UnboundedAddAdj D₂ D₃)
    (hβ : UnboundedCond d σ β n) :
    (sampleMean D₃ - sampleMean D₂).ofLp ⬝ᵥ
        (((1 - β) • sampleCov D₃ + β • sampleCov D₂)⁻¹ *ᵥ (sampleMean D₃ - sampleMean D₂).ofLp) ≤
      tauParam d σ / (((n : ℝ) + β) * ((n : ℝ) + 1) - (β - 1) * (n : ℝ) * tauParam d σ) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₂ D₃).mp hAdj
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hβ.pos_n
  have hσ := hβ.pos_sigma; have hnum := revComb_num_pos hβ
  refine l1_le_of_comb_bound hβ.pos_n (posDef_revComb_of_unboundedAddAdj hD₂ hD₃ hAdj hβ)
    (by positivity) (dotProduct_revComb_ge_of_unboundedAddAdj hD₂ hD₃ hAdj hβ)
    hD₂.isNormalizedDataset (unboundedAddAdj_record_isNormalized hD₃ he)
    (s := ((n : ℝ) + 1)⁻¹) ?_ ?_
  · rw [sampleMean_sub_of_unboundedAddAdj hβ.pos_n he, norm_smul, Real.norm_eq_abs]
  · rw [tauParam_def]; field_simp

/-! ### Lower Bounds on $L_2$ -/

private lemma det_smul_add_smul_vecMulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {c k : ℝ} (hc : c ≠ 0) (v : Fin d → ℝ) :
    (c • A + k • Matrix.vecMulVec v v).det =
      c ^ d * A.det * (1 + (k / c) * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  have hsmul : k • Matrix.vecMulVec v v = Matrix.vecMulVec (k • v) v := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  have hcA : IsUnit (c • A) := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact (pow_ne_zero d hc).isUnit.mul ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hc_det : (c • A).det = c ^ d * A.det := by rw [Matrix.det_smul, Fintype.card_fin]
  have hc_inv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    let _ : Invertible c := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul A c ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  rw [hsmul, Matrix.det_add_vecMulVec hcA (k • v) v, hc_det, hc_inv, Matrix.smul_mulVec,
    Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 1; ring

private lemma dotProduct_inv_mem_Icc_tau {d n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    {D : Fin n → EuclideanSpace ℝ (Fin d)} (hD : InSigmaClass d n σ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsNormalizedRecord x) :
    (x - sampleMean D).ofLp ⬝ᵥ ((sampleCov D)⁻¹ *ᵥ (x - sampleMean D).ofLp) ∈
      Set.Icc 0 (tauParam d σ) := by
  have hpos := hD.posDef hσ
  refine ⟨by simpa only [star_trivial] using hpos.inv.posSemidef.dotProduct_mulVec_nonneg _, ?_⟩
  have h1 := dotProduct_inv_le_of_posDef_bound hpos hσ (dotProduct_ge_sigma_of_inSigmaClass hD)
    (x - sampleMean D)
  have h3 : ‖x - sampleMean D‖ ^ 2 / σ ≤ tauParam d σ := by
    rw [tauParam_def]; exact div_le_div_of_nonneg_right
      (norm_sq_sub_sampleMean_le_four_mul_dim hn hx hD.isNormalizedDataset) hσ.le
  exact h1.trans h3

private lemma pos_one_add_mul {b τ t : ℝ} (hb_pos : 0 < 1 + b * τ) (ht : t ∈ Set.Icc 0 τ) :
    0 < 1 + b * t := by
  by_cases hb : 0 ≤ b
  · linarith [mul_nonneg hb ht.1]
  · linarith [mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge hb)]

private lemma min_one_add_mul_rpow_le {a b p τ r : ℝ} (hτ : 0 ≤ τ) (hb_pos : 0 < 1 + b * τ)
    (hnum : 0 < a + p * b) (hquad : (p + 1) * a * b < 0) (hr : r ∈ Set.Icc 0 τ) :
    min 1 ((1 + a * τ) * (1 + b * τ) ^ p) ≤ (1 + a * r) * (1 + b * r) ^ p := by
  let f : ℝ → ℝ := fun t ↦ (1 + a * t) * (1 + b * t) ^ p
  change min 1 (f τ) ≤ f r
  have hf0 : f 0 = 1 := by simp [f]
  rcases eq_or_lt_of_le hr.1 with rfl | hr0; · rw [hf0]; exact min_le_left _ _
  rcases eq_or_lt_of_le hr.2 with rfl | hrτ; · exact min_le_right _ _
  have hbt : ∀ t ∈ Set.Icc 0 τ, 0 < 1 + b * t := fun _ ht ↦ pos_one_add_mul hb_pos ht
  have hcont : ContinuousOn f (Set.Icc 0 τ) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow_const
        fun t ht ↦ Or.inl (hbt t ht).ne')
  have hderiv : ∀ t ∈ Set.Icc 0 τ, HasDerivAt f
      ((1 + b * t) ^ (p - 1) * ((a + p * b) + (p + 1) * a * b * t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + a * y) a t := by
      simpa using (hasDerivAt_id t |>.const_mul a).const_add 1
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 + b * y) b t := by
      simpa using (hasDerivAt_id t |>.const_mul b).const_add 1
    have hrpow : (1 + b * t) ^ p = (1 + b * t) ^ (p - 1) * (1 + b * t) := by
      have := Real.rpow_sub_one (hbt t ht).ne' p; field_simp [(hbt t ht).ne'] at this ⊢; linarith
    convert h1.mul (h2.rpow_const (Or.inl (hbt t ht).ne')) using 1; rw [hrpow]; ring
  let c : ℝ := (p + 1) * a * b; let r₀ : ℝ := -(a + p * b) / c
  have hr₀_pos : 0 < r₀ := div_pos_of_neg_of_neg (neg_lt_zero.mpr hnum) hquad
  have hlin : ∀ t : ℝ, (a + p * b) + c * t = (-c) * (r₀ - t) := fun t ↦ by
    have hc_ne : c ≠ 0 := hquad.ne; simp only [r₀]; field_simp; ring
  by_cases hr_le : r ≤ min τ r₀
  · have hsub : interior (Set.Icc 0 (min τ r₀)) ⊆ Set.Icc 0 τ :=
      interior_subset.trans (Set.Icc_subset_Icc_right (min_le_left _ _))
    have hmono : MonotoneOn f (Set.Icc 0 (min τ r₀)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
        (fun t ht ↦ (hderiv t (hsub ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hderiv t (hsub ht)).deriv, hlin]
          exact mul_nonneg (Real.rpow_pos_of_pos (hbt t (hsub ht)) _).le
            (mul_nonneg (neg_nonneg.mpr hquad.le)
              (sub_nonneg.mpr ((interior_subset ht).2.trans (min_le_right _ _))))
    have h0r := hmono ⟨le_rfl, le_min hτ hr₀_pos.le⟩ ⟨hr0.le, hr_le⟩ hr0.le
    rw [hf0] at h0r; exact (min_le_left _ _).trans h0r
  · have hr₀_lt : r₀ < r := lt_of_not_ge fun hle ↦ hr_le (le_min hrτ.le hle)
    have hsub : interior (Set.Icc r₀ τ) ⊆ Set.Icc 0 τ :=
      interior_subset.trans (Set.Icc_subset_Icc_left hr₀_pos.le)
    have hanti : AntitoneOn f (Set.Icc r₀ τ) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.mono (Set.Icc_subset_Icc_left hr₀_pos.le))
        (fun t ht ↦ (hderiv t (hsub ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hderiv t (hsub ht)).deriv, hlin]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (hbt t (hsub ht)) _).le
            (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hquad.le)
              (sub_nonpos.mpr (interior_subset ht).1))
    exact (min_le_right _ _).trans
      (hanti ⟨hr₀_lt.le, hrτ.le⟩ ⟨hr₀_lt.le.trans hrτ.le, le_rfl⟩ hrτ.le)

private lemma l2_rankOne_ge {d : ℕ} {S Sother Scomb : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {v : Fin d → ℝ} {c_o k_o c_c k_c e_o a b τ : ℝ}
    (hco : 0 < c_o) (hcc : 0 < c_c)
    (hSo : Sother = c_o • S + k_o • Matrix.vecMulVec v v)
    (hSc : Scomb = c_c • S + k_c • Matrix.vecMulVec v v)
    (ha : k_c / c_c = a) (hb : k_o / c_o = b) (hr : v ⬝ᵥ (S⁻¹ *ᵥ v) ∈ Set.Icc 0 τ)
    (hb_pos : 0 < 1 + b * τ) (hnum : 0 < a + (-e_o) * b) (hquad : (-e_o + 1) * a * b < 0) :
    (c_c ^ d / c_o ^ (e_o * (d : ℝ))) * min 1 ((1 + a * τ) * (1 + b * τ) ^ (-e_o)) ≤
      Scomb.det / (Sother.det ^ e_o * S.det ^ (1 - e_o)) := by
  have hb_r : 0 < 1 + b * (v ⬝ᵥ (S⁻¹ *ᵥ v)) := pos_one_add_mul hb_pos hr
  have hdetS : 0 < S.det := hS.det_pos
  have hdet_o : Sother.det = c_o ^ d * S.det * (1 + b * (v ⬝ᵥ (S⁻¹ *ᵥ v))) := by
    rw [hSo, det_smul_add_smul_vecMulVec hS hco.ne' v, hb]
  have hdet_c : Scomb.det = c_c ^ d * S.det * (1 + a * (v ⬝ᵥ (S⁻¹ *ᵥ v))) := by
    rw [hSc, det_smul_add_smul_vecMulVec hS hcc.ne' v, ha]
  have hden : Sother.det ^ e_o * S.det ^ (1 - e_o) =
      c_o ^ (e_o * (d : ℝ)) * S.det * (1 + b * (v ⬝ᵥ (S⁻¹ *ᵥ v))) ^ e_o := by
    rw [hdet_o, Real.mul_rpow (by positivity) hb_r.le, Real.mul_rpow (by positivity) hdetS.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hco.le, mul_comm (d : ℝ) e_o]
    have hpow : S.det ^ e_o * S.det ^ (1 - e_o) = S.det := by
      rw [← Real.rpow_add hdetS, add_sub_cancel, Real.rpow_one]
    calc _ = c_o ^ (e_o * (d : ℝ)) * (S.det ^ e_o * S.det ^ (1 - e_o)) *
            (1 + b * (v ⬝ᵥ (S⁻¹ *ᵥ v))) ^ e_o := by ring
      _ = _ := by rw [hpow]
  have hratio : Scomb.det / (Sother.det ^ e_o * S.det ^ (1 - e_o)) =
      (c_c ^ d / c_o ^ (e_o * (d : ℝ))) *
        ((1 + a * (v ⬝ᵥ (S⁻¹ *ᵥ v))) * (1 + b * (v ⬝ᵥ (S⁻¹ *ᵥ v))) ^ (-e_o)) := by
    rw [hdet_c, hden, Real.rpow_neg hb_r.le]
    have h1 : c_o ^ (e_o * (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hco _).ne'
    have h2 : (1 + b * (v ⬝ᵥ (S⁻¹ *ᵥ v))) ^ e_o ≠ 0 := (Real.rpow_pos_of_pos hb_r _).ne'
    field_simp
  rw [hratio]
  exact mul_le_mul_of_nonneg_left
    (min_one_add_mul_rpow_le (hr.1.trans hr.2) hb_pos hnum hquad hr)
    (div_nonneg (pow_nonneg hcc.le d) (Real.rpow_nonneg hco.le _))

/-- Positivity of the lower bound on $L_2$ under unbounded record addition. -/
theorem l2_add_lower_pos {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    (hα₀ : 0 ≤ α) (hα₁ : α < (n : ℝ) + 1) :
    0 < (1 - α / ((n : ℝ) + 1)) ^ d / ((n : ℝ) / ((n : ℝ) + 1)) ^ (α * (d : ℝ)) *
      min 1 ((1 + α * ((n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)))) /
        (1 + tauParam d σ / ((n : ℝ) + 1)) ^ α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 0 < 1 - α / ((n : ℝ) + 1) := by rw [sub_pos, div_lt_one (by positivity)]; exact hα₁
  have h2 : 0 < (n : ℝ) + 1 - α := sub_pos.mpr hα₁
  have hτ : 0 ≤ tauParam d σ := by rw [tauParam_def]; positivity
  exact mul_pos (div_pos (pow_pos h1 d) (Real.rpow_pos_of_pos (by positivity) _))
    (lt_min zero_lt_one (div_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) α)))

/-- Lower bound on $L_2$ under unbounded record addition. -/
theorem l2_add_ge {d n : ℕ} (hn : 0 < n) {σ α : ℝ} (hσ : 0 < σ)
    {D₁ : Fin n → EuclideanSpace ℝ (Fin d)} {D₂ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d n σ D₁) (hD₂ : IsNormalizedDataset D₂)
    (hAdj : UnboundedAddAdj D₁ D₂) (hα₁ : 1 < α) (hα₂ : α < (n : ℝ) + 1) :
    (1 - α / ((n : ℝ) + 1)) ^ d / ((n : ℝ) / ((n : ℝ) + 1)) ^ (α * (d : ℝ)) *
      min 1 ((1 + α * ((n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)))) /
        (1 + tauParam d σ / ((n : ℝ) + 1)) ^ α) ≤
      ((1 - α) • sampleCov D₁ + α • sampleCov D₂).det /
        ((sampleCov D₁).det ^ (1 - α) * (sampleCov D₂).det ^ α) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₁ D₂).mp hAdj
  have hx := unboundedAddAdj_record_isNormalized hD₂ he
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hα₀ : 0 < α := zero_lt_one.trans hα₁
  have hsub1 : 0 < 1 - α / ((n : ℝ) + 1) := by rw [sub_pos, div_lt_one (by positivity)]; exact hα₂
  have hsub2 : 0 < (n : ℝ) + 1 - α := sub_pos.mpr hα₂
  have hτ : 0 ≤ tauParam d σ := by rw [tauParam_def]; positivity
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα₁
  let a : ℝ := α * (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)); let b : ℝ := 1 / ((n : ℝ) + 1)
  have hmain := l2_rankOne_ge (hD₁.posDef hσ) (by positivity) hsub1
    (eq_add_of_sub_eq' (sampleCov_sub_smul_of_unboundedAddAdj hn he))
    (sampleCov_comb_add_eq hn α he) (by simp only [a]; field_simp) (by simp only [b]; field_simp)
    (dotProduct_inv_mem_Icc_tau hn hσ hD₁ hx) (by positivity)
    (by rw [show a + (-α) * b = α * (α - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)) by
          simp only [a, b]; field_simp; ring]; positivity)
    (by have hp1 : -α + 1 < 0 := by linarith
        nlinarith [mul_pos (by positivity : 0 < a) (by positivity : 0 < b)])
    (e_o := α) (a := a) (b := b)
  rw [show (1 + a * tauParam d σ) * (1 + b * tauParam d σ) ^ (-α) =
      (1 + α * ((n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + 1 - α)))) /
        (1 + tauParam d σ / ((n : ℝ) + 1)) ^ α by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]; simp only [a, b]
    congr 1
    · ring
    · congr 1; ring]
    at hmain
  rwa [mul_comm ((sampleCov D₁).det ^ (1 - α))]

/-- Positivity of the lower bound on $L_2$ under unbounded record removal. -/
theorem l2_remove_lower_pos {d n : ℕ} {σ α : ℝ} (h : UnboundedCond d σ α n) :
    0 < (1 + α / (n : ℝ)) ^ d / (((n : ℝ) + 1) / (n : ℝ)) ^ (α * (d : ℝ)) *
      min 1 ((1 - α * ((n : ℝ) + 1) * tauParam d σ / (((n : ℝ) + α) * (n : ℝ))) /
        (1 - tauParam d σ / (n : ℝ)) ^ α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n
  have hα_pos : 0 < α := zero_lt_one.trans h.one_lt_alpha
  exact mul_pos (div_pos (pow_pos (by positivity) d) (Real.rpow_pos_of_pos (by positivity) _))
    (lt_min zero_lt_one
      (div_pos h.one_sub_num2_pos (Real.rpow_pos_of_pos h.one_sub_tau_div_pos α)))

/-- Lower bound on $L_2$ under unbounded record removal. -/
theorem l2_remove_ge {d n : ℕ} {σ α : ℝ}
    {D₁ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {D₂ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hD₁ : InSigmaClass d (n + 1) σ D₁) (hAdj : UnboundedAddAdj D₂ D₁)
    (h : UnboundedCond d σ α n) :
    (1 + α / (n : ℝ)) ^ d / (((n : ℝ) + 1) / (n : ℝ)) ^ (α * (d : ℝ)) *
      min 1 ((1 - α * ((n : ℝ) + 1) * tauParam d σ / (((n : ℝ) + α) * (n : ℝ))) /
        (1 - tauParam d σ / (n : ℝ)) ^ α) ≤
      ((1 - α) • sampleCov D₁ + α • sampleCov D₂).det /
        ((sampleCov D₁).det ^ (1 - α) * (sampleCov D₂).det ^ α) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₂ D₁).mp hAdj
  have hx := unboundedAddAdj_record_isNormalized hD₁.isNormalizedDataset he
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos_n; have hσ := h.pos_sigma
  have hα₁ := h.one_lt_alpha; have hα_pos : 0 < α := zero_lt_one.trans hα₁
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα₁
  let a : ℝ := -(α * ((n : ℝ) + 1) / (((n : ℝ) + α) * (n : ℝ))); let b : ℝ := -(1 / (n : ℝ))
  have hb_rew : 1 + b * tauParam d σ = 1 - tauParam d σ / (n : ℝ) := by simp only [b]; ring
  have hmain := l2_rankOne_ge (hD₁.posDef hσ) (by positivity) (by positivity)
    (eq_add_of_sub_eq' (sampleCov_sub_smul_of_unboundedRemoveAdj h.pos_n he))
    (sampleCov_comb_remove_eq h.pos_n α he) (by simp only [a]; field_simp)
    (by simp only [b]; field_simp) (dotProduct_inv_mem_Icc_tau (Nat.succ_pos n) hσ hD₁ hx)
    (by rw [hb_rew]; exact h.one_sub_tau_div_pos)
    (by rw [show a + (-α) * b = α * (α - 1) / (((n : ℝ) + α) * (n : ℝ)) by
          simp only [a, b]; field_simp; ring]; positivity)
    (by have ha_neg : a < 0 := by simp only [a]; rw [neg_lt_zero]; positivity
        have hb_neg : b < 0 := by simp only [b]; rw [neg_lt_zero]; positivity
        have hp1 : -α + 1 < 0 := by linarith
        nlinarith [mul_pos_of_neg_of_neg ha_neg hb_neg]) (e_o := α) (a := a) (b := b)
  rw [show ((n : ℝ) + α) / (n : ℝ) = 1 + α / (n : ℝ) by field_simp,
    show (1 + a * tauParam d σ) * (1 + b * tauParam d σ) ^ (-α) =
      (1 - α * ((n : ℝ) + 1) * tauParam d σ / (((n : ℝ) + α) * (n : ℝ))) /
        (1 - tauParam d σ / (n : ℝ)) ^ α by
      rw [hb_rew, Real.rpow_neg h.one_sub_tau_div_pos.le, ← div_eq_mul_inv]
      simp only [a]; congr 1; ring] at hmain
  rwa [mul_comm ((sampleCov D₁).det ^ (1 - α))]

/-- Positivity of the lower bound on $L_2$ for the reverse bounded bridge $D_3 \to D_2$. -/
theorem l2_rev_lower_pos {d n : ℕ} {σ β : ℝ} (hβ : UnboundedCond d σ β n) :
    0 < (1 + β / (n : ℝ)) ^ d / (((n : ℝ) + 1) / (n : ℝ)) ^ (β * (d : ℝ)) *
      min 1 ((1 - (β - 1) * (n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
        (1 + tauParam d σ / ((n : ℝ) + 1)) ^ (β - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hβ.pos_n
  have hβ_pos : 0 < β := zero_lt_one.trans hβ.one_lt_alpha; have hτ_pos := hβ.tau_pos
  have hnum : 0 < 1 - (β - 1) * (n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + β)) := by
    rw [show 1 - (β - 1) * (n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + β)) =
      (((n : ℝ) + β) * ((n : ℝ) + 1) - (β - 1) * (n : ℝ) * tauParam d σ) /
        (((n : ℝ) + 1) * ((n : ℝ) + β)) by field_simp]
    exact div_pos (revComb_num_pos hβ) (by positivity)
  exact mul_pos (div_pos (pow_pos (by positivity) d) (Real.rpow_pos_of_pos (by positivity) _))
    (lt_min zero_lt_one (mul_pos hnum (Real.rpow_pos_of_pos (by positivity) _)))

/-- Lower bound on $L_2$ for the reverse bounded bridge $D_3 \to D_2$ using only
$D_2 \in \mathcal{D}_\sigma$. -/
theorem l2_rev_ge {d n : ℕ} {σ β : ℝ}
    {D₂ : Fin n → EuclideanSpace ℝ (Fin d)} {D₃ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hD₂ : InSigmaClass d n σ D₂) (hD₃ : IsNormalizedDataset D₃) (hAdj : UnboundedAddAdj D₂ D₃)
    (hβ : UnboundedCond d σ β n) :
    (1 + β / (n : ℝ)) ^ d / (((n : ℝ) + 1) / (n : ℝ)) ^ (β * (d : ℝ)) *
      min 1 ((1 - (β - 1) * (n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
        (1 + tauParam d σ / ((n : ℝ) + 1)) ^ (β - 1)) ≤
      ((1 - β) • sampleCov D₃ + β • sampleCov D₂).det /
        ((sampleCov D₃).det ^ (1 - β) * (sampleCov D₂).det ^ β) := by
  obtain ⟨x, e, he⟩ := (unboundedAddAdj_iff D₂ D₃).mp hAdj
  have hx := unboundedAddAdj_record_isNormalized hD₃ he
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hβ.pos_n; have hσ := hβ.pos_sigma
  have hβ_gt := hβ.one_lt_alpha; have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt
  have hβ_sub : 0 < β - 1 := sub_pos.mpr hβ_gt; have hτ_nn : 0 ≤ tauParam d σ := hβ.tau_pos.le
  let a : ℝ := -((β - 1) * (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + β)))
  let b : ℝ := 1 / ((n : ℝ) + 1)
  have hmain := l2_rankOne_ge (hD₂.posDef hσ) (by positivity) (by positivity)
    (eq_add_of_sub_eq' (sampleCov_sub_smul_of_unboundedAddAdj hβ.pos_n he))
    (sampleCov_comb_rev_eq hβ.pos_n β he)
    (by simp only [a]; field_simp) (by simp only [b]; field_simp)
    (dotProduct_inv_mem_Icc_tau hβ.pos_n hσ hD₂ hx) (by positivity)
    (by rw [show a + (-(1 - β)) * b = (β - 1) * β / (((n : ℝ) + 1) * ((n : ℝ) + β)) by
          simp only [a, b]; field_simp; ring]; positivity)
    (by have ha_neg : a < 0 := by simp only [a]; rw [neg_lt_zero]; positivity
        have hp1 : -(1 - β) + 1 = β := by ring
        rw [hp1]; nlinarith [mul_neg_of_neg_of_pos ha_neg (by positivity : 0 < b)])
    (e_o := 1 - β) (a := a) (b := b)
  have hfront : (((n : ℝ) + β) / ((n : ℝ) + 1)) ^ d /
      ((n : ℝ) / ((n : ℝ) + 1)) ^ ((1 - β) * (d : ℝ)) =
      (1 + β / (n : ℝ)) ^ d / (((n : ℝ) + 1) / (n : ℝ)) ^ (β * (d : ℝ)) := by
    rw [show ((n : ℝ) + β) / ((n : ℝ) + 1) = (1 + β / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) by
        field_simp, mul_pow, mul_div_assoc,
      ← Real.rpow_natCast ((n : ℝ) / ((n : ℝ) + 1)) d,
      ← Real.rpow_sub (by positivity : 0 < (n : ℝ) / ((n : ℝ) + 1)),
      show (d : ℝ) - (1 - β) * (d : ℝ) = β * (d : ℝ) by ring,
      ← inv_div ((n : ℝ) + 1) (n : ℝ), Real.inv_rpow (by positivity), ← div_eq_mul_inv]
  rw [show (1 : ℝ) - (1 - β) = β by ring, show -(1 - β) = β - 1 by ring, hfront,
    show (1 + a * tauParam d σ) * (1 + b * tauParam d σ) ^ (β - 1) =
      (1 - (β - 1) * (n : ℝ) * tauParam d σ / (((n : ℝ) + 1) * ((n : ℝ) + β))) *
        (1 + tauParam d σ / ((n : ℝ) + 1)) ^ (β - 1) by
          simp only [a, b]
          congr 1
          · ring
          · congr 1; ring]
    at hmain
  exact hmain

end Papers.arxiv_2303_17849
