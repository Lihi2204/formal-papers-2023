module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641v4, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03641.KLRates

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order

/-!
# Concrete Full-Block KL Non-Vacuity Witness on $\mathrm{St}(2, 1)$

This module constructs an explicit non-vacuity witness instantiating the repaired full-block
($k = n = 2$) Kurdyka–Łojasiewicz finite-length convergence theorem (Theorem 4.7,
`\label{theorem:conv:KL}`, `L947–960`: `obcd_kl_finite_length_fullBlock_semialgebraic`) and
convergence-rate theorem (Theorem 4.8, `\label{theorem:conv:KL:KL}`, `L964–980`, Remark
`L983–985`: `obcd_fullBlock_semialgebraic_convergence_rates`) of Ganzhao Yuan, *"A Block Coordinate
Descent Method for Nonsmooth Composite Optimization under Orthogonality Constraints"*
(`arXiv:2304.03641v4`, `iclr2026_conference.tex`).

## Main declarations

* `nonvacuity_kl_finite_length_fullBlock`: concrete $\mathrm{St}(2, 1)$ instance with
  $f(Y) = \frac{1}{2}\mathrm{tr}(Y^\top \mathrm{diag}(1, 0) Y)$, $h'(z) = 10|z_0|$,
  $X^0 = [3/5, 4/5]^\top$, $Q^t = \underline{Q}(X^t)$, and $\theta = 1$, verifying nontrivial
  first-step movement $X^1 \neq X^0$, strict descent $F(X^1) < F(X^0)$, finite-length summability
  (Theorem 4.7), and KL convergence rates (Theorem 4.8).
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker NNReal Pointwise

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Concrete Non-Vacuity Witness on `St(2, 1)` -/

section NonVacuity

private lemma orderEmb_self_eq_id_fw {n : ℕ} (B : Fin n ↪o Fin n) (i : Fin n) : B i = i := by
  have him : Finset.univ.image B = (Finset.univ : Finset (Fin n)) :=
    Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injective _ B.injective, Finset.card_univ])
  have hlt : Finset.Iio (B i) = (Finset.Iio i).image B := by
    ext x; simp only [Finset.mem_Iio, Finset.mem_image]
    constructor
    · intro hx
      have hx_im : x ∈ Finset.univ.image B := by rw [him]; exact Finset.mem_univ x
      rcases Finset.mem_image.mp hx_im with ⟨j, _, rfl⟩
      exact ⟨j, B.lt_iff_lt.mp hx, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact B.lt_iff_lt.mpr hj
  have hcard := congrArg Finset.card hlt
  rw [Finset.card_image_of_injective _ B.injective, Fin.card_Iio, Fin.card_Iio] at hcard
  exact Fin.ext hcard

private lemma blockIndMat_orderEmb_self_eq_one_fw {n : ℕ} (B : Fin n ↪o Fin n) :
    blockIndMat B.toEmbedding = 1 := by
  ext i j
  rw [blockIndMat_apply, RelEmbedding.coe_toEmbedding, orderEmb_self_eq_id_fw B j, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

private lemma coe_finset_sum_ereal_fw {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma continuous_obcdExactEReal_toReal_witness
    (gradfX : Matrix (Fin 2) (Fin 1) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ)
    (B : Fin 2 ↪ Fin 2) (Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (θ : ℝ) :
    Continuous (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      (obcdExactERealObj gradfX (fun z : Fin 1 → ℝ ↦ ((10 * |z 0| : ℝ) : EReal))
        X B Q θ V).toReal) := by
  let hRow : (Fin 1 → ℝ) → EReal := fun z ↦ ((10 * |z 0| : ℝ) : EReal)
  have heq : (fun V ↦ (obcdExactERealObj gradfX hRow X B Q θ V).toReal) =
      fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
        (∑ i : Fin 2, 10 * |(V * ((blockIndMat B)ᵀ * X)) i 0|) +
          ((1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) +
            ⟪V - 1, (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ) := by
    ext V
    rw [obcdExactERealObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal_fw, ← EReal.coe_add,
      EReal.toReal_coe]
  rw [heq]
  have hpen : Continuous (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      ∑ i : Fin 2, 10 * |(V * ((blockIndMat B)ᵀ * X)) i 0|) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((Continuous.matrix_elem (continuous_id.matrix_mul continuous_const)
        i 0).abs)
  have hquad : Continuous (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      weightedNormSq (Q + θ • 1) (V - 1)) := by
    have heq_q : (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦ weightedNormSq (Q + θ • 1) (V - 1)) =
        fun V ↦ ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
          (V p.2 p.1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 p.1) *
            ((Q + θ • 1) p q * (V q.2 q.1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) q.2 q.1)) := by
      ext V
      rw [weightedNormSq_def, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ rfl
    rw [heq_q]
    refine continuous_finsetSum Finset.univ fun p _ ↦
      continuous_finsetSum Finset.univ fun q _ ↦ ?_
    exact ((Continuous.matrix_elem continuous_id p.2 p.1).sub continuous_const).mul
      (continuous_const.mul
        ((Continuous.matrix_elem continuous_id q.2 q.1).sub continuous_const))
  have hlin : Continuous (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
      ⟪V - 1, (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ) := by
    have heq_l : (fun V : Matrix (Fin 2) (Fin 2) ℝ ↦
        ⟪V - 1, (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B⟫_ℝ) =
        fun V ↦ Matrix.frobeniusInnerCLM
          ((blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B) (V - 1) := by
      ext V; rw [Matrix.frobeniusInnerCLM_apply, real_inner_comm]
    rw [heq_l]
    exact (Matrix.frobeniusInnerCLM _).continuous.comp (continuous_id.sub continuous_const)
  exact hpen.add ((continuous_const.mul hquad).add hlin)

/-- **Concrete Non-Vacuity Witness on $\mathrm{St}(2, 1)$**: instantiates full-block `OBCD-Exact`
($n = k = 2$, $r = 1$) for $f(Y) = \frac{1}{2}\mathrm{tr}(Y^\top \mathrm{diag}(1, 0) Y)$ and
$h'(z) = 10|z_0|$ from $X^0 = [3/5, 4/5]^\top$ with $Q^t = \underline{Q}(X^t)$ and $\theta = 1$,
verifying nontrivial first-step movement $X^1 \neq X^0$, strict descent $F(X^1) < F(X^0)$,
finite-length convergence, and the KL convergence-rate characterization. -/
theorem nonvacuity_kl_finite_length_fullBlock :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (f : Matrix (Fin 2) (Fin 1) ℝ → ℝ)
      (gradf : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) (Lf : ℝ)
      (hReal : (Fin 1 → ℝ) → ℝ)
      (X : ℕ → Matrix (Fin 2) (Fin 1) ℝ) (B : ℕ → Fin 2 ↪o Fin 2)
      (Q : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (V : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      let hRow : (Fin 1 → ℝ) → EReal := fun z ↦ (hReal z : EReal)
      C = Matrix.diagonal ![1, 0] ∧ D = 1 ∧
      f = quadTraceSmoothObj C D ∧
      gradf = (fun Y ↦ C * Y * D) ∧ H = D ⊗ₖ C ∧
      SmoothBlockMajorization f gradf H Lf ∧
      (∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) ∧
      (∀ t, V t ∈ exactBlockMinSet (gradf (X t)) hRow (X t) (B t).toEmbedding (Q t) 1) ∧
      (∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t)) ∧
      X 1 ≠ X 0 ∧
      (compositeObj f hRow (X 1)).toReal < (compositeObj f hRow (X 0)).toReal ∧
      (∃ (X_bar : Matrix (Fin 2) (Fin 1) ℝ) (t₀ : ℕ) (η : ℝ) (ψ : ℝ → ℝ)
          (U : Set (Matrix (Fin 2) (Fin 1) ℝ)),
        X_bar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
        Tendsto X atTop (𝓝 X_bar) ∧
        IsCriticalPoint (compositeObj f hRow) X_bar ∧
        VariationalAnalysis.SatisfiesSubdiffKLOn (stiefelCompositeObj f hRow) U
          ((compositeObj f hRow X_bar).toReal) η ψ ∧
        (∀ t ≥ t₀ + 1, X t ∈ U ∧
          (compositeObj f hRow (X t)).toReal < (compositeObj f hRow X_bar).toReal + η) ∧
        Summable (fun t ↦ ‖V t - 1‖) ∧
        Summable (fun t ↦ ‖X (t + 1) - X t‖)) ∧
      (∃ (X_bar : Matrix (Fin 2) (Fin 1) ℝ) (σ : ℝ),
        X_bar ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
        Tendsto X atTop (𝓝 X_bar) ∧
        IsCriticalPoint (compositeObj f hRow) X_bar ∧
        σ ∈ Set.Ico (0 : ℝ) 1 ∧
        ((σ = 0 ∧ ∃ T₁ : ℕ, ∀ t ≥ T₁,
            (compositeObj f hRow (X t)).toReal = (compositeObj f hRow X_bar).toReal ∧
              ‖V t - 1‖ = 0 ∧ X t = X_bar) ∨
         (σ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ ∃ ι > 0, ∃ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ,
            ‖X t - X_bar‖ ≤ ι * τ ^ t) ∨
         (σ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ ∃ ι > 0, ∀ t ≥ 1,
            ‖X t - X_bar‖ ≤ ι * (t : ℝ) ^ (-(1 - σ) / (2 * σ - 1))))) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let f : Matrix (Fin 2) (Fin 1) ℝ → ℝ := quadTraceSmoothObj C D
  let gradf : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun Y ↦ C * Y * D
  let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := D ⊗ₖ C
  let Lf : ℝ := Matrix.spectralNorm (D ⊗ₖ C) + 1
  let hReal : (Fin 1 → ℝ) → ℝ := fun z ↦ 10 * |z 0|
  let hRow : (Fin 1 → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  have hRow_eq : hRow = l1RowPenalty 10 := by
    ext z; simp [hRow, hReal, l1RowPenalty_def]
  have hC_psd : C.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.one
  have hf : SmoothBlockMajorization f gradf H Lf :=
    smoothBlockMajorization_quadTraceSmoothObj_of_posSemidef hC_psd hD_psd
  have hLip_h : LocallyLipschitz hReal := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨10, by norm_num⟩) fun z₁ z₂ ↦ ?_).locallyLipschitz
    rw [Real.dist_eq, show hReal z₁ - hReal z₂ = 10 * (|z₁ 0| - |z₂ 0|) by dsimp [hReal]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have h0 : |z₁ 0 - z₂ 0| ≤ dist z₁ z₂ := by
      rw [dist_eq_norm]
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (z₁ - z₂) 0
    exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans h0) (by norm_num)
  have hreg : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1),
      VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) Y ⊆
        VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty hRow) Y := fun Y _ ↦ by
    rw [hRow_eq, innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 10)
      (l1RowPenalty_ne_bot 10)
      (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet (by norm_num)) Y]
  have hsa : IsMatrixSemialgebraicEReal (stiefelCompositeObj f hRow) := by
    have hCsym : C.IsSymm := by
      simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC_psd.isHermitian.eq
    have hDsym : D.IsSymm := Matrix.isSymm_one
    have hf_quad : f = fun Y : Matrix (Fin 2) (Fin 1) ℝ ↦
        (1 / 2 : ℝ) * weightedNormSq (D ⊗ₖ C) Y + ⟪(0 : Matrix (Fin 2) (Fin 1) ℝ), Y⟫_ℝ + 0 := by
      ext Y
      have ht := quadTraceSmoothObj_eq_taylor hCsym hDsym 0 Y
      simp only [f, quadTraceSmoothObj_def, Matrix.transpose_zero, Matrix.zero_mul,
        Matrix.trace_zero, mul_zero, Matrix.mul_zero, inner_zero_left, inner_zero_right, sub_zero,
        zero_add, add_zero] at ht ⊢
      exact ht
    have hcomp : stiefelCompositeObj f hRow = fun Y ↦
        ((f Y : ℝ) : EReal) + rowSepPenalty hRow Y +
          VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin 2) (Fin 1)) Y := by
      ext Y; rw [stiefelCompositeObj_def, compositeObj_def]
    rw [hcomp]
    refine isMatrixSemialgebraicEReal_add (isMatrixSemialgebraicEReal_add ?_ ?_)
      (isMatrixSemialgebraicEReal_charIndicator_stiefelMatrixSet 2 1)
    · rw [hf_quad]; exact isMatrixSemialgebraicEReal_quadratic (D ⊗ₖ C) 0 0
    · rw [hRow_eq]; exact isMatrixSemialgebraicEReal_rowSepPenalty_l1 10
  have hgrad_norm : ∀ Y : Matrix (Fin 2) (Fin 1) ℝ, ‖gradf Y‖ = |Y 0 0| := fun Y ↦ by
    have hgrad_eq : gradf Y = !![Y 0 0; 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gradf, C, D]
    rw [hgrad_eq]
    have hsq : ‖(!![Y 0 0; 0] : Matrix (Fin 2) (Fin 1) ℝ)‖ ^ 2 = (Y 0 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Fin.sum_univ_two, sq]
    rw [← sq_abs (Y 0 0)] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hlf : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1), (gradf Y).spectralNorm ≤ 1 :=
    fun Y hY ↦ by
      have hYtY : Yᵀ * Y = 1 :=
        Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hY)
      have h00 : (Y 0 0) ^ 2 + (Y 1 0) ^ 2 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hYtY 0) 0
      have habs : |Y 0 0| ≤ 1 :=
        (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; linarith [sq_nonneg (Y 1 0)])
      exact (Matrix.spectralNorm_le_frobenius_norm _).trans (by rw [hgrad_norm Y]; exact habs)
  have hlh : ∀ Y ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1),
      ∀ Hmat ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) Y,
        Hmat.spectralNorm ≤ 20 := fun Y _ Hmat hH ↦ by
    rw [hRow_eq, innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 10)
        (l1RowPenalty_ne_bot 10)
        (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet (by norm_num)) Y,
      mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 10)] at hH
    have hentry : ∀ i : Fin 2, (Hmat i 0) ^ 2 ≤ 121 := fun i ↦ by
      obtain ⟨δ, _, hδ⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
        (mem_rowInnerFrechetSubdiff_iff.mp (hH i))).2.2 (1 / 2) (by positivity)
      have hbd : ∀ s : ℝ, |s| = δ / 2 → Hmat i 0 * s ≤ (21 / 2 : ℝ) * (δ / 2) := fun s hs ↦ by
        let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Y i) + PiLp.single 2 0 s
        have hyn : ‖y - WithLp.toLp 2 (Y i)‖ = δ / 2 := by simp [y, PiLp.norm_single, hs]
        have hstep := hδ y (by linarith); rw [hyn] at hstep
        simp only [l1RowPenalty_def, Fin.sum_univ_one, EReal.toReal_coe,
          EReal.coe_le_coe_iff, y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply,
          ↓reduceIte, PiLp.add_apply, RCLike.inner_apply, conj_trivial] at hstep
        have := abs_add_le (Y i 0) s; rw [hs] at this; nlinarith
      have h1 := hbd (δ / 2) (abs_of_pos (by positivity))
      have h2 := hbd (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
      nlinarith [show Hmat i 0 ≤ 21 / 2 by nlinarith, show -(21 / 2 : ℝ) ≤ Hmat i 0 by nlinarith]
    refine (Matrix.spectralNorm_le_frobenius_norm Hmat).trans
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_)
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq, Fin.sum_univ_two, Fin.sum_univ_one]
    linarith [hentry 0, hentry 1]
  have hLip_grad : ∀ X₁ Y₁, X₁ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) →
      Y₁ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) →
      ‖gradf X₁ - gradf Y₁‖ ≤ Lf * ‖X₁ - Y₁‖ := fun X₁ Y₁ _ _ ↦ by
    have hdiff : gradf X₁ - gradf Y₁ = gradf (X₁ - Y₁) := by
      dsimp [gradf]; rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, hgrad_norm (X₁ - Y₁)]
    have h00 : |X₁ 0 0 - Y₁ 0 0| ≤ ‖X₁ - Y₁‖ := by
      simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
        Matrix.norm_apply_le_frobenius_norm (X₁ - Y₁) 0 0
    have h1Lf : 1 ≤ Lf := by dsimp [Lf]; linarith [Matrix.spectralNorm_nonneg (D ⊗ₖ C)]
    exact h00.trans (le_mul_of_one_le_left (norm_nonneg _) h1Lf)
  let B₀ : Fin 2 ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
  let B : ℕ → Fin 2 ↪o Fin 2 := fun _ ↦ B₀
  have hB_one : blockIndMat B₀.toEmbedding = 1 := blockIndMat_orderEmb_self_eq_one_fw B₀
  have hex_min : ∀ Z : Matrix (Fin 2) (Fin 1) ℝ,
      (exactBlockMinSet (gradf Z) hRow Z B₀.toEmbedding
        (reducedHessian H Z B₀.toEmbedding) 1).Nonempty := fun Z ↦ by
    let g : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦
      (obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding
        (reducedHessian H Z B₀.toEmbedding) 1 W).toReal
    have hg_cont : Continuous g := continuous_obcdExactEReal_toReal_witness (gradf Z) Z
      B₀.toEmbedding (reducedHessian H Z B₀.toEmbedding) 1
    obtain ⟨W₀, hW₀_st, hW₀_min⟩ :=
      (Matrix.isCompact_stiefelMatrixSet (Fin 2) (Fin 2)).exists_isMinOn
        ⟨1, Matrix.isOrthonormalCols_one⟩ hg_cont.continuousOn
    refine ⟨W₀, mem_exactBlockMinSet_iff.mpr ⟨hW₀_st, fun W hW ↦ ?_⟩⟩
    change obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding (reducedHessian H Z B₀.toEmbedding) 1
        W₀ ≤
      obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding (reducedHessian H Z B₀.toEmbedding) 1 W
    have hcoe : ∀ U, obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding
        (reducedHessian H Z B₀.toEmbedding) 1 U = (g U : EReal) := fun U ↦ by
      obtain ⟨r, hr⟩ : ∃ r : ℝ, obcdExactERealObj (gradf Z) hRow Z B₀.toEmbedding
          (reducedHessian H Z B₀.toEmbedding) 1 U = (r : EReal) :=
        ⟨_, by
          rw [obcdExactERealObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal_fw,
            ← EReal.coe_add]⟩
      dsimp only [g]
      rw [hr, EReal.toReal_coe]
    rw [hcoe W₀, hcoe W, EReal.coe_le_coe_iff]
    exact hW₀_min hW
  let stepV : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun Z ↦ Classical.choose (hex_min Z)
  let X₀ : Matrix (Fin 2) (Fin 1) ℝ := !![(3 / 5 : ℝ); (4 / 5 : ℝ)]
  let X : ℕ → Matrix (Fin 2) (Fin 1) ℝ :=
    Nat.rec X₀ fun _ Z ↦ blockUpdate Z B₀.toEmbedding (stepV Z)
  let Q : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    fun t ↦ reducedHessian H (X t) (B t).toEmbedding
  let V : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ stepV (X t)
  have hX₀_mem : X 0 ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [X, X₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hV : ∀ t, V t ∈ exactBlockMinSet (gradf (X t)) hRow (X t) (B t).toEmbedding (Q t) 1 :=
    fun t ↦ Classical.choose_spec (hex_min (X t))
  have hX_succ : ∀ t, X (t + 1) = blockUpdate (X t) (B t).toEmbedding (V t) := fun _ ↦ rfl
  have hX_mem : ∀ t, X t ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := fun t ↦ by
    induction t with
    | zero => exact hX₀_mem
    | succ t ih =>
      rw [hX_succ t]
      exact blockUpdate_mem_stiefelMatrixSet ih (B t).toEmbedding
        (mem_exactBlockMinSet_iff.mp (hV t)).1
  have hQ_symm : ∀ t, (Q t).IsSymm := fun t ↦ reducedHessian_isSymm hf.symm (X t) (B t).toEmbedding
  have hQ_psd : ∀ t, (Q t - reducedHessian H (X t) (B t).toEmbedding).PosSemidef := fun t ↦ by
    rw [sub_self]; exact Matrix.PosSemidef.zero
  have hQ_norm : ∀ t, (Q t).spectralNorm ≤ Lf := fun t ↦ by
    have hQt_eq : Q t = ((X t) * (X t)ᵀ) ⊗ₖ C := by
      dsimp [Q, H, B, D]
      rw [reducedHessian_kronecker]
      simp only [hB_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hXtX : (X t)ᵀ * X t = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp (hX_mem t))
    have hsum1 : (X t 0 0) ^ 2 + (X t 1 0) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hXtX 0) 0
    have hnorm_sq : ‖Q t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, hQt_eq]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, C, Matrix.diagonal_apply]
      norm_num
      nlinarith [hsum1, sq (X t 0 0 ^ 2 + X t 1 0 ^ 2)]
    have hnorm1 : ‖Q t‖ = 1 := by nlinarith [norm_nonneg (Q t)]
    have h1Lf : 1 ≤ Lf := by dsimp [Lf]; linarith [Matrix.spectralNorm_nonneg (D ⊗ₖ C)]
    exact (Matrix.spectralNorm_le_frobenius_norm (Q t)).trans (hnorm1 ▸ h1Lf)
  let V_rot : Matrix (Fin 2) (Fin 2) ℝ := !![(4 / 5 : ℝ), (-3 / 5 : ℝ); (3 / 5 : ℝ), (4 / 5 : ℝ)]
  have hV_rot_st : V_rot ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V_rot, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hobj_rot : obcdExactERealObj (gradf (X 0)) hRow (X 0) (B 0).toEmbedding (Q 0) 1 V_rot =
      ((511 / 50 : ℝ) : EReal) := by
    have hpen_rot : rowSepPenalty hRow (V_rot * ((blockIndMat (B 0).toEmbedding)ᵀ * X 0)) =
        (10 : EReal) := by
      rw [show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one, Matrix.transpose_one,
        Matrix.one_mul, rowSepPenalty_def, Fin.sum_univ_two]
      have hprod : V_rot * X 0 = !![(0 : ℝ); 1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [V_rot, X, X₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [hprod]
      simp [hRow, hReal]
      norm_cast
    have hw_rot : weightedNormSq (Q 0) (V_rot - 1) = 9 / 25 := by
      have hq := half_weightedNormSq_blockUpdate_sub_eq H (X 0) (B 0).toEmbedding V_rot
      have hup : blockUpdate (X 0) (B 0).toEmbedding V_rot - X 0 =
          !![(-3 / 5 : ℝ); (1 / 5 : ℝ)] := by
        rw [blockUpdate_def, add_sub_cancel_left, show (B 0).toEmbedding = B₀.toEmbedding from rfl,
          hB_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [V_rot, X, X₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have hwH : weightedNormSq H !![(-3 / 5 : ℝ); (1 / 5 : ℝ)] = 9 / 25 := by
        rw [weightedNormSq_def, dotProduct]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mulVec,
          dotProduct, H, D, C, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
          Matrix.vec]
        norm_num
      dsimp [Q]; linarith [hq, hup ▸ hwH]
    have hnorm_rot : ‖V_rot - 1‖ ^ 2 = 4 / 5 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
      simp [V_rot]; norm_num
    have hlin_rot : ⟪V_rot - 1, (blockIndMat (B 0).toEmbedding)ᵀ *
        (gradf (X 0) * (X 0)ᵀ) * blockIndMat (B 0).toEmbedding⟫_ℝ = -9 / 25 := by
      rw [show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two]
      simp [V_rot, gradf, C, D, X, X₀, Matrix.mul_apply]; norm_num
    rw [obcdExactERealObj_def, hpen_rot, weightedNormSq_add, weightedNormSq_smul,
      weightedNormSq_one, hw_rot, hnorm_rot, hlin_rot, one_mul,
      show (10 : EReal) = ((10 : ℝ) : EReal) by norm_cast,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    norm_num
  have hX1_ne : X 1 ≠ X 0 := by
    intro heq
    have hmin_rot : obcdExactERealObj (gradf (X 0)) hRow (X 0) (B 0).toEmbedding (Q 0) 1 (V 0) ≤
        obcdExactERealObj (gradf (X 0)) hRow (X 0) (B 0).toEmbedding (Q 0) 1 V_rot :=
      (mem_exactBlockMinSet_iff.mp (hV 0)).2 hV_rot_st
    rw [hobj_rot] at hmin_rot
    have hV0_mul : V 0 * ((blockIndMat (B 0).toEmbedding)ᵀ * X 0) = X 0 := by
      have h1 : X 1 = blockUpdate (X 0) (B 0).toEmbedding (V 0) := hX_succ 0
      rw [heq, blockUpdate_def, show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
        add_sub_cancel] at h1
      rw [show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one, Matrix.transpose_one,
        Matrix.one_mul]
      exact h1.symm
    have hpen_0 : rowSepPenalty hRow (V 0 * ((blockIndMat (B 0).toEmbedding)ᵀ * X 0)) =
        (14 : EReal) := by
      rw [hV0_mul, rowSepPenalty_def, Fin.sum_univ_two]
      dsimp only [hRow, hReal]
      rw [← EReal.coe_add, show (14 : EReal) = ((14 : ℝ) : EReal) by norm_cast,
        EReal.coe_eq_coe_iff]
      simp [X, X₀]; norm_num
    have hlin_0 : ⟪V 0 - 1, (blockIndMat (B 0).toEmbedding)ᵀ *
        (gradf (X 0) * (X 0)ᵀ) * blockIndMat (B 0).toEmbedding⟫_ℝ = 0 := by
      rw [show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one]
      have hV0_mul' : V 0 * X 0 = X 0 := by
        simpa only [show (B 0).toEmbedding = B₀.toEmbedding from rfl, hB_one,
          Matrix.transpose_one, Matrix.one_mul] using hV0_mul
      have hdiff0 : (V 0 - 1) * X 0 = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, hV0_mul', sub_self]
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.transpose_mul, hdiff0, Matrix.transpose_zero,
        Matrix.zero_mul, Matrix.trace_zero]
    have hw_nn : 0 ≤ weightedNormSq (Q 0 + (1 : ℝ) • 1) (V 0 - 1) := by
      have hpsd : (Q 0 + (1 : ℝ) • 1).PosSemidef :=
        (reducedHessian_posSemidef hf.posSemidef (X 0) (B 0).toEmbedding).add
          (Matrix.PosSemidef.one.smul (by norm_num))
      rw [weightedNormSq_def]
      exact hpsd.dotProduct_mulVec_nonneg (V 0 - 1).vec
    have hge14 : (14 : EReal) ≤
        obcdExactERealObj (gradf (X 0)) hRow (X 0) (B 0).toEmbedding (Q 0) 1 (V 0) := by
      rw [obcdExactERealObj_def, hpen_0, hlin_0, add_zero,
        show (14 : EReal) = ((14 : ℝ) : EReal) by norm_cast, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith
    have hlt := hge14.trans hmin_rot
    rw [show (14 : EReal) = ((14 : ℝ) : EReal) by norm_cast, EReal.coe_le_coe_iff] at hlt
    norm_num at hlt
  have hdec0 : (compositeObj f hRow (X 1)).toReal < (compositeObj f hRow (X 0)).toReal := by
    have hV0_ne1 : V 0 ≠ 1 := fun h1 ↦ hX1_ne ((hX_succ 0).trans (by rw [h1, blockUpdate_one]))
    have hnorm_pos : 0 < ‖V 0 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hV0_ne1)
    obtain ⟨hV0_st, hV0_min⟩ := mem_exactBlockMinSet_iff.mp (hV 0)
    have hbot : ∀ z, hRow z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
    have htop0 : rowSepPenalty hRow (X 0) ≠ ⊤ := by
      rw [rowSepPenalty_def, ← coe_finset_sum_ereal_fw]; exact EReal.coe_ne_top _
    have hdec := obcdExact_sufficient_decrease hf hbot (hX_mem 0) htop0 (B 0).toEmbedding
      (hQ_psd 0) zero_le_one hV0_st (hV0_min Matrix.isOrthonormalCols_one)
    rw [← hX_succ 0] at hdec
    have hpos : 0 < ((1 : ℝ) / 2) * ‖V 0 - 1‖ ^ 2 := by positivity
    linarith [hdec.2.2.2]
  obtain ⟨X_bar, t₀, η, ψ, U, hX_bar, hX_tend, hcrit, hKL, ht_ent, _, hs_V, hs_X, _, _⟩ :=
    obcd_kl_finite_length_fullBlock_semialgebraic (by norm_num) hf hLip_h hreg hsa one_pos
      hlf hlh hLip_grad hX₀_mem hQ_symm hQ_psd hQ_norm hV hX_succ
  have hrates := obcd_fullBlock_semialgebraic_convergence_rates (by norm_num) hf hLip_h hreg hsa
    one_pos hlf hlh hLip_grad hX₀_mem hQ_symm hQ_psd hQ_norm hV hX_succ
  exact ⟨C, D, f, gradf, H, Lf, hReal, X, B, Q, V, rfl, rfl, rfl, rfl, rfl, hf, hX_mem, hV,
    hX_succ, hX1_ne, hdec0,
    ⟨X_bar, t₀, η, ψ, U, hX_bar, hX_tend, hcrit, hKL, ht_ent, hs_V, hs_X⟩, hrates⟩

end NonVacuity

end Papers.arxiv_2304_03641
