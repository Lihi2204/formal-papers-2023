module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2303_08431.LeastSquares

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Sub-Gaussian Design Matrices and Invertibility of the Regression Second Moment

This file formalizes Vershynin's non-asymptotic minimum singular value lower bound for random
matrices with independent sub-Gaussian isotropic rows (`subgaussian_rows_min_singularValue`) and
establishes positive definiteness and invertibility of the population regression second-moment
matrix `popRegSecondMoment` from `arXiv:2303.08431v5`.

## Main declarations

* `Papers.arxiv_2303_08431.rowMat`, `vershyninD1`, `vershyninD2`,
  `subgaussian_rows_min_singularValue`: non-asymptotic lower bound on the smallest singular value
  and Gram quadratic form of a random matrix with independent sub-Gaussian isotropic rows.
* `Papers.arxiv_2303_08431.projPsi`, `projCtrl`, `inner_regFeature_eq`,
  `norm_sq_eq_projPsi_add_projCtrl`, `popRegSecondMoment`, `posDef_popRegSecondMoment`,
  `isUnit_popRegSecondMoment`: block decomposition and invertibility of the population regression
  second-moment matrix.

## Source correspondence

* `arxiv.tex`, Section 6.1.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 3. Minimum Singular Value of Matrices with Sub-Gaussian Isotropic Rows -/

/-- Empirical `N × k` matrix assembled from `N` random row vectors `Y i ω ∈ ℝ^k`. -/
def rowMat {Ω : Type*} {N k : ℕ} (Y : Fin N → Ω → EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    Matrix (Fin N) (Fin k) ℝ := Matrix.of fun i j ↦ Y i ω j

theorem rowMat_def {Ω : Type*} {N k : ℕ} (Y : Fin N → Ω → EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    rowMat Y ω = Matrix.of fun i j ↦ Y i ω j := by rfl

@[simp] theorem rowMat_apply {Ω : Type*} {N k : ℕ} (Y : Fin N → Ω → EuclideanSpace ℝ (Fin k))
    (ω : Ω) (i : Fin N) (j : Fin k) : rowMat Y ω i j = Y i ω j := by rfl

/-- Explicit positive constant `d₁(K) > 0` depending only on the sub-Gaussian parameter `K`. -/
def vershyninD1 (K : ℝ) : ℝ := 2 * max (1728 * K ^ 2) 1

/-- Explicit positive constant `d₂(K) > 0` depending only on the sub-Gaussian parameter `K`. -/
def vershyninD2 (K : ℝ) : ℝ := (vershyninD1 K)⁻¹ ^ 2

theorem vershyninD1_def (K : ℝ) : vershyninD1 K = 2 * max (1728 * K ^ 2) 1 := by rfl
theorem vershyninD2_def (K : ℝ) : vershyninD2 K = (vershyninD1 K)⁻¹ ^ 2 := by rfl

/-- Strict positivity of `vershyninD1 K` for every `K : ℝ`. -/
theorem vershyninD1_pos (K : ℝ) : 0 < vershyninD1 K := by
  rw [vershyninD1_def]; linarith [le_max_right (1728 * K ^ 2) 1]

/-- Strict positivity of `vershyninD2 K` for every `K : ℝ`. -/
theorem vershyninD2_pos (K : ℝ) : 0 < vershyninD2 K := by
  rw [vershyninD2_def]; exact sq_pos_of_pos (inv_pos.mpr (vershyninD1_pos K))

/-- Finite sums of integrable functions into a normed additive commutative group are integrable. -/
theorem integrable_finset_sum_normed {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Entrywise evaluation commutes with Bochner integration for integrable matrix-valued maps. -/
theorem matrix_integral_apply {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} {M : Ω → Matrix ι κ ℝ}
    (hInt : ∀ i j, Integrable (fun ω ↦ M ω i j) P) (i : ι) (j : κ) :
    (∫ ω, M ω ∂P) i j = ∫ ω, M ω i j ∂P := by
  classical
  let _ : TopologicalSpace (Matrix ι κ ℝ) :=
    Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
  let evalL : Matrix ι κ ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let singleL (r : ι) (s : κ) : ℝ →L[ℝ] Matrix ι κ ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ Matrix.single r s c
      map_add' := fun a b ↦ by
        ext r' s'; simp only [Matrix.single, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
      map_smul' := fun a b ↦ by
        ext r' s'
        simp only [Matrix.single, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }
  have hIntM : Integrable M P := by
    have heq : M = fun ω ↦ ∑ r : ι, ∑ s : κ, singleL r s (M ω r s) := by
      ext ω r' s'
      simp only [Matrix.sum_apply, singleL, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single r' (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by
          simp [Matrix.single, hr]) (fun hr ↦ (hr (Finset.mem_univ r')).elim),
        Finset.sum_eq_single s' (fun s _ hs ↦ by simp [Matrix.single, hs])
          (fun hs ↦ (hs (Finset.mem_univ s')).elim)]
      simp [Matrix.single]
    rw [heq]
    exact integrable_finset_sum_normed Finset.univ fun r _ ↦
      integrable_finset_sum_normed Finset.univ fun s _ ↦ (singleL r s).integrable_comp (hInt r s)
  exact (evalL.integral_comp_comm hIntM).symm

/-- Quadratic form identity `⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = ‖A.toEuclideanLin v‖^2`. -/
theorem inner_gram_toEuclideanLin {N k : ℕ} (A : Matrix (Fin N) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = ‖A.toEuclideanLin v‖ ^ 2 := by
  have hct : Aᵀ = Aᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm
  rw [hct, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

private lemma singularValue_min_ge_of_forall_norm_le {N k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin N) (Fin k) ℝ) {α : ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin k), α * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    α ≤ A.singularValue (k - 1) := by
  let T := A.toEuclideanLin
  have hfin : k - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; omega
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) := ⟨k - 1, hfin⟩
  have hTv : ‖T (T.rightSingularBasis idx)‖ = A.singularValue (k - 1) := by
    rw [Matrix.singularValue_def]; exact T.norm_apply_rightSingularBasis idx
  have hstep := h (T.rightSingularBasis idx)
  rwa [T.rightSingularBasis.orthonormal.1 idx, mul_one, hTv] at hstep

/-- High-probability lower bound on the smallest singular value (and Gram quadratic form) of a
random `N × k` matrix with independent `K`-sub-Gaussian isotropic rows. -/
theorem subgaussian_rows_min_singularValue {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) {K ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin N → Ω → EuclideanSpace ℝ (Fin k)}
    (h_indep : iIndepFun Y P) (hY_meas : ∀ i, Measurable (Y i))
    (hY_subg : ∀ i, IsSubgaussianTailVec (Y i) K P)
    (hY_iso : ∀ i, ∫ ω, Matrix.vecMulVec (Y i ω).ofLp (Y i ω).ofLp ∂P = 1) :
    let b := Real.sqrt N - vershyninD1 K * Real.sqrt k -
      Real.sqrt ((1 / vershyninD2 K) * Real.log (2 / ν))
    1 - ν ≤ P.real {ω | b ≤ (rowMat Y ω).singularValue (k - 1) ∧
      ∀ v : EuclideanSpace ℝ (Fin k),
        max 0 b ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, ((rowMat Y ω)ᵀ * rowMat Y ω).toEuclideanLin v⟫_ℝ} := by
  dsimp only
  set d₁ := vershyninD1 K; set d₂ := vershyninD2 K; set δ := Real.log (2 / ν)
  set b := Real.sqrt N - d₁ * Real.sqrt k - Real.sqrt ((1 / d₂) * δ)
  have hd₁_pos : 0 < d₁ := vershyninD1_pos K
  have h2div : 2 < 2 / ν := (lt_div_iff₀ hν.1).mpr (by nlinarith [hν.2])
  have hδ_pos : 0 < δ := Real.log_pos (by linarith)
  by_cases hb : b ≤ 0
  · have huniv : {ω | b ≤ (rowMat Y ω).singularValue (k - 1) ∧
        ∀ v : EuclideanSpace ℝ (Fin k),
          max 0 b ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, ((rowMat Y ω)ᵀ * rowMat Y ω).toEuclideanLin v⟫_ℝ} =
        Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, max_eq_left hb,
        zero_pow two_ne_zero, zero_mul, inner_gram_toEuclideanLin]
      exact ⟨hb.trans (Matrix.singularValue_nonneg _ _), fun _ ↦ sq_nonneg _⟩
    rw [huniv, probReal_univ]; linarith [hν.1]
  · push Not at hb
    let C_K : ℝ := max (1728 * K ^ 2) 1
    have hCK_ge : 1 ≤ C_K := le_max_right _ _
    have hCK_pos : 0 < C_K := by positivity
    have hd₁_eq : d₁ = 2 * C_K := rfl
    have hsqrt_d2 : Real.sqrt ((1 / d₂) * δ) = d₁ * Real.sqrt δ := by
      have h1d2 : 1 / d₂ = d₁ ^ 2 := by simp [d₂, d₁, vershyninD2_def]
      rw [h1d2, Real.sqrt_mul (sq_nonneg d₁), Real.sqrt_sq hd₁_pos.le]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hsqrt_sum : Real.sqrt (k + δ) ≤ Real.sqrt k + Real.sqrt δ := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (Nat.cast_nonneg k),
        Real.sq_sqrt hδ_pos.le]
      nlinarith [mul_nonneg (Real.sqrt_nonneg k) (Real.sqrt_nonneg δ)]
    let s : ℝ := Real.sqrt ((k + δ) / N)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_mul_sqrtN : s * Real.sqrt N = Real.sqrt (k + δ) := by
      simp only [s]; rw [Real.sqrt_div (by positivity), div_mul_cancel₀ _ hsqrtN_pos.ne']
    have h2CK_s : 2 * C_K * s < 1 := by
      refine (mul_lt_iff_lt_one_left hsqrtN_pos).mp ?_
      rw [mul_assoc, hs_mul_sqrtN, ← hd₁_eq]
      linarith [hb, hsqrt_d2, mul_le_mul_of_nonneg_left hsqrt_sum hd₁_pos.le]
    have hCK_s_le : C_K * s ≤ 1 := by linarith [mul_nonneg hCK_pos.le hs_nonneg]
    have hs_le_one : s ≤ 1 := by nlinarith
    have hs_sq : (k + δ) / N = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
    let Δ₀ : ℝ := 864 * K ^ 2 * (Real.sqrt ((k + δ) / N) + (k + δ) / N)
    have hΔ₀_le : Δ₀ ≤ C_K * s := by
      have h864 : 0 ≤ 864 * K ^ 2 := mul_nonneg (by norm_num) (sq_nonneg K)
      calc Δ₀ = 864 * K ^ 2 * (s + s ^ 2) := by
            change 864 * K ^ 2 * (s + (k + δ) / N) = _; rw [hs_sq]
        _ ≤ 864 * K ^ 2 * (2 * s) := mul_le_mul_of_nonneg_left (by nlinarith) h864
        _ = (1728 * K ^ 2) * s := by ring
        _ ≤ C_K * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nonneg
    have hpop : popSecondMoment Y P = 1 := by
      ext j₁ j₂; rw [popSecondMoment_apply]
      have hInt : ∀ i r₁ r₂,
          Integrable (fun ω ↦ Matrix.vecMulVec (Y i ω).ofLp (Y i ω).ofLp r₁ r₂) P := by
        intro i r₁ r₂
        let e₁ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single r₁ 1
        let e₂ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single r₂ 1
        have hm₁ : AEStronglyMeasurable (fun ω ↦ ⟪Y i ω, e₁⟫_ℝ) P :=
          ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable.comp
            (hY_meas i)).aestronglyMeasurable
        have hm₂ : AEStronglyMeasurable (fun ω ↦ ⟪Y i ω, e₂⟫_ℝ) P :=
          ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable.comp
            (hY_meas i)).aestronglyMeasurable
        refine ((hY_subg i).integrable_inner_mul_inner (hY_subg i) e₁ e₂ hm₁ hm₂).congr
          (ae_of_all _ fun ω ↦ ?_)
        simp [e₁, e₂, EuclideanSpace.inner_single_right, Matrix.vecMulVec_apply]
      have hentry : ∀ i,
          ∫ ω, (Y i ω).ofLp j₁ * (Y i ω).ofLp j₂ ∂P = (1 : Matrix (Fin k) (Fin k) ℝ) j₁ j₂ := by
        intro i; have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M j₁ j₂) (hY_iso i)
        rwa [matrix_integral_apply (hInt i) j₁ j₂] at h
      simp_rw [hentry]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN_pos.ne', one_mul]
    have htail := subgaussian_secondMoment_tail hN hδ_pos h_indep hY_meas hY_subg
    rw [hpop, show 2 * Real.exp (-δ) = ν by
      simp only [δ]; rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hν.1.ne']]
      at htail
    let Bad : Set Ω := {ω | Δ₀ < Matrix.spectralNorm (empSecondMoment Y ω - 1)}
    have hBad_meas : MeasurableSet Bad := by
      have hemp_meas : Measurable (fun ω ↦ empSecondMoment Y ω - 1) := by
        refine Measurable.of_eval fun j₁ ↦ Measurable.of_eval fun j₂ ↦ ?_
        simp only [Matrix.sub_apply, empSecondMoment_apply]
        refine Measurable.sub (Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
          _) measurable_const
        exact ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j₁).measurable.comp (hY_meas i)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j₂).measurable.comp (hY_meas i))
      let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
        { toFun := fun M ↦ LinearMap.toContinuousLinearMap M.toEuclideanLin
          map_add' := fun _ _ ↦ by ext x; simp
          map_smul' := fun _ _ ↦ by ext x; simp }
      have hspec_cont : Continuous (Matrix.spectralNorm : Matrix (Fin k) (Fin k) ℝ → ℝ) := by
        have heq : (Matrix.spectralNorm : Matrix (Fin k) (Fin k) ℝ → ℝ) = fun M ↦ ‖L M‖ := by
          ext M; exact Matrix.spectralNorm_def M
        rw [heq]; exact continuous_norm.comp L.continuous_of_finiteDimensional
      exact measurableSet_lt measurable_const (hspec_cont.measurable.comp hemp_meas)
    have hGood_prob : 1 - ν ≤ P.real Badᶜ := by
      rw [measureReal_compl hBad_meas, probReal_univ]; linarith [htail]
    refine hGood_prob.trans (measureReal_mono fun ω hω ↦ ?_)
    have hspec_le : Matrix.spectralNorm (empSecondMoment Y ω - 1) ≤ C_K * s :=
      (not_lt.mp hω).trans hΔ₀_le
    have hvec_bound : ∀ v : EuclideanSpace ℝ (Fin k),
        b * ‖v‖ ≤ ‖(rowMat Y ω).toEuclideanLin v‖ := by
      intro v
      have heq_g : (rowMat Y ω)ᵀ * rowMat Y ω = (N : ℝ) • empSecondMoment Y ω := by
        ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, rowMat_apply,
          Matrix.smul_apply, empSecondMoment_apply, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hN_pos.ne', one_mul]
      have hquad : ‖(rowMat Y ω).toEuclideanLin v‖ ^ 2 =
          (N : ℝ) * ⟪v, (empSecondMoment Y ω).toEuclideanLin v⟫_ℝ := by
        rw [← inner_gram_toEuclideanLin, heq_g]; simp [inner_smul_right]
      have hdiff : |⟪v, (empSecondMoment Y ω - 1).toEuclideanLin v⟫_ℝ| ≤ (C_K * s) * ‖v‖ ^ 2 :=
        (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm _ v)
            (norm_nonneg v)).trans <| by
              rw [mul_comm ‖v‖, mul_assoc, ← sq]
              exact mul_le_mul_of_nonneg_right hspec_le (sq_nonneg ‖v‖)
      have hinner_split : ⟪v, (empSecondMoment Y ω).toEuclideanLin v⟫_ℝ =
          ‖v‖ ^ 2 + ⟪v, (empSecondMoment Y ω - 1).toEuclideanLin v⟫_ℝ := by
        have hsub : (empSecondMoment Y ω - 1).toEuclideanLin v =
            (empSecondMoment Y ω).toEuclideanLin v - v := by simp
        rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq]; ring
      have h1mc : (1 - C_K * s) ^ 2 ≤ 1 - C_K * s := by
        nlinarith [mul_nonneg hCK_pos.le hs_nonneg, hCK_s_le]
      have hlow2 : (1 - C_K * s) ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (empSecondMoment Y ω).toEuclideanLin v⟫_ℝ :=
        (mul_le_mul_of_nonneg_right h1mc (sq_nonneg ‖v‖)).trans
          (by linarith [(abs_le.mp hdiff).1, hinner_split])
      have hquad_ge : (Real.sqrt N * (1 - C_K * s) * ‖v‖) ^ 2 ≤
          ‖(rowMat Y ω).toEuclideanLin v‖ ^ 2 := by
        rw [hquad]
        calc (Real.sqrt N * (1 - C_K * s) * ‖v‖) ^ 2
            = (N : ℝ) * ((1 - C_K * s) ^ 2 * ‖v‖ ^ 2) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring
          _ ≤ (N : ℝ) * ⟪v, (empSecondMoment Y ω).toEuclideanLin v⟫_ℝ :=
              mul_le_mul_of_nonneg_left hlow2 hN_pos.le
      have hb_le : b ≤ Real.sqrt N * (1 - C_K * s) := by
        have hexpand : Real.sqrt N * (1 - C_K * s) = Real.sqrt N - C_K * Real.sqrt (k + δ) := by
          rw [← hs_mul_sqrtN]; ring
        rw [hexpand]
        nlinarith [hsqrt_d2, hd₁_eq, hsqrt_sum, hCK_pos, Real.sqrt_nonneg k, Real.sqrt_nonneg δ]
      exact (mul_le_mul_of_nonneg_right hb_le (norm_nonneg v)).trans
        ((sq_le_sq₀ (mul_nonneg (mul_nonneg hsqrtN_pos.le (by linarith)) (norm_nonneg v))
          (norm_nonneg _)).mp hquad_ge)
    refine ⟨singularValue_min_ge_of_forall_norm_le hk (rowMat Y ω) hvec_bound, fun v ↦ ?_⟩
    rw [max_eq_right hb.le, inner_gram_toEuclideanLin, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hb.le (norm_nonneg v)) (hvec_bound v) 2

/-! ### 4. Invertibility of the Population Regression Second-Moment Matrix -/

/-- Projection of an augmented vector `s ∈ ℝ^{n + p + d}` onto the `(x, φ(x))` block `ℝ^{n ⊕ d}`. -/
def projPsi {n p d : ℕ} (s : EuclideanSpace ℝ (Fin (n + p + d))) :
    EuclideanSpace ℝ (Fin n ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ s (regIdxEquiv n p d (Sum.inl (Sum.inl i))))
    (fun l ↦ s (regIdxEquiv n p d (Sum.inr l))))

/-- Projection of an augmented vector `s ∈ ℝ^{n + p + d}` onto the control block `ℝ^p`. -/
def projCtrl {n p d : ℕ} (s : EuclideanSpace ℝ (Fin (n + p + d))) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ s (regIdxEquiv n p d (Sum.inl (Sum.inr j)))

theorem projPsi_def {n p d : ℕ} (s : EuclideanSpace ℝ (Fin (n + p + d))) :
    projPsi s =
      WithLp.toLp 2 (Sum.elim (fun i ↦ s (regIdxEquiv n p d (Sum.inl (Sum.inl i))))
        (fun l ↦ s (regIdxEquiv n p d (Sum.inr l)))) := by
  rfl

theorem projCtrl_def {n p d : ℕ} (s : EuclideanSpace ℝ (Fin (n + p + d))) :
    projCtrl s = WithLp.toLp 2 fun j ↦ s (regIdxEquiv n p d (Sum.inl (Sum.inr j))) := by
  rfl

@[simp] theorem projPsi_inl {n p d : ℕ} (s : EuclideanSpace ℝ (Fin (n + p + d))) (i : Fin n) :
    projPsi s (Sum.inl i) = s (regIdxEquiv n p d (Sum.inl (Sum.inl i))) := by
  rfl

@[simp] theorem projPsi_inr {n p d : ℕ} (s : EuclideanSpace ℝ (Fin (n + p + d))) (l : Fin d) :
    projPsi s (Sum.inr l) = s (regIdxEquiv n p d (Sum.inr l)) := by
  rfl

@[simp] theorem projCtrl_apply {n p d : ℕ} (s : EuclideanSpace ℝ (Fin (n + p + d))) (j : Fin p) :
    projCtrl s j = s (regIdxEquiv n p d (Sum.inl (Sum.inr j))) := by
  rfl

/-- Block inner-product decomposition
`⟪s, regFeature φ x u⟫_ℝ = ⟪projPsi s, psi φ x⟫_ℝ + ⟪projCtrl s, u⟫_ℝ`. -/
theorem inner_regFeature_eq {n p d : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (s : EuclideanSpace ℝ (Fin (n + p + d)))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) :
    ⟪s, regFeature φ x u⟫_ℝ = ⟪projPsi s, psi φ x⟫_ℝ + ⟪projCtrl s, u⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [← (regIdxEquiv n p d).sum_comp]
  simp only [Fintype.sum_sum_type, regFeature_state, regFeature_control, regFeature_feat,
    projPsi, projCtrl, psi_inl, psi_inr, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Squared Euclidean norm decomposition `‖s‖^2 = ‖projPsi s‖^2 + ‖projCtrl s‖^2`. -/
theorem norm_sq_eq_projPsi_add_projCtrl {n p d : ℕ}
    (s : EuclideanSpace ℝ (Fin (n + p + d))) :
    ‖s‖ ^ 2 = ‖projPsi s‖ ^ 2 + ‖projCtrl s‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← (regIdxEquiv n p d).sum_comp]
  simp only [Fintype.sum_sum_type, projPsi, projCtrl, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Population second-moment matrix `Σ = 𝔼[φ_reg(x₀, u₀) φ_reg(x₀, u₀)ᵀ]` of the augmented
covariate vector. -/
def popRegSecondMoment {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (u₀ : Ω → EuclideanSpace ℝ (Fin p))
    (P : Measure Ω) : Matrix (Fin (n + p + d)) (Fin (n + p + d)) ℝ :=
  ∫ ω, Matrix.vecMulVec (regFeature φ (x₀ ω) (u₀ ω)).ofLp (regFeature φ (x₀ ω) (u₀ ω)).ofLp ∂P

theorem popRegSecondMoment_def {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (u₀ : Ω → EuclideanSpace ℝ (Fin p)) (P : Measure Ω) :
    popRegSecondMoment φ x₀ u₀ P =
      ∫ ω, Matrix.vecMulVec (regFeature φ (x₀ ω) (u₀ ω)).ofLp
        (regFeature φ (x₀ ω) (u₀ ω)).ofLp ∂P := by rfl

/-- Quadratic form of `∫ Z Zᵀ ∂P` equals `∫ ⟪s, Z⟫_ℝ^2 ∂P` together with integrability. -/
theorem dotProduct_integral_vecMulVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hInt : ∀ i j, Integrable (fun ω ↦ Matrix.vecMulVec (Z ω).ofLp (Z ω).ofLp i j) P)
    (s : EuclideanSpace ℝ ι) :
    s.ofLp ⬝ᵥ ((∫ ω, Matrix.vecMulVec (Z ω).ofLp (Z ω).ofLp ∂P) *ᵥ s.ofLp) =
      ∫ ω, ⟪s, Z ω⟫_ℝ ^ 2 ∂P ∧
      Integrable (fun ω ↦ ⟪s, Z ω⟫_ℝ ^ 2) P := by
  have heq_fn : (fun ω ↦ ⟪s, Z ω⟫_ℝ ^ 2) =
      fun ω ↦ ∑ i, ∑ j, s i * (Matrix.vecMulVec (Z ω).ofLp (Z ω).ofLp i j * s j) := by
    ext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hInt_sq : Integrable (fun ω ↦ ⟪s, Z ω⟫_ℝ ^ 2) P := by
    rw [heq_fn]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hInt i j).mul_const _).const_mul _
  refine ⟨?_, hInt_sq⟩
  simp only [dotProduct, Matrix.mulVec]
  simp_rw [matrix_integral_apply hInt, Finset.mul_sum]
  rw [heq_fn, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hInt i j).mul_const _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ ((hInt i j).mul_const _).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_mul_const]

/-- Almost-everywhere norm bound transferred from a pushforward law `HasLaw x₀ μ₀ P`. -/
theorem ae_norm_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} {D₀ : ℝ} (hx₀ : HasLaw x₀ μ₀ P) (hbound : ∀ᵐ x ∂μ₀, ‖x‖ ≤ D₀) :
    ∀ᵐ ω ∂P, ‖x₀ ω‖ ≤ D₀ := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | D₀ < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hμ0 : μ₀ {x | D₀ < ‖x‖} = 0 := by
    rw [ae_iff] at hbound; convert hbound using 2; ext x; simp
  have hP0 : P (x₀ ⁻¹' {x | D₀ < ‖x‖}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hx₀.aemeasurable hmeas, hx₀.map_eq, hμ0]
  rw [ae_iff]; convert hP0 using 2; ext ω; simp

/-- Square-integrability of each coordinate of `regFeature φ (x₀ ω) (u₀ ω)` under
`InitDistrAssump` and square-integrable exploration control `u₀`. -/
theorem memLp_regFeature_coord {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ ℓ' D₀ σ_x : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hx₀ : HasLaw x₀ μ₀ P) (hu₀_sq : MemLp u₀ 2 P) (k : Fin (n + p + d)) :
    MemLp (fun ω ↦ regFeature φ (x₀ ω) (u₀ ω) k) 2 P := by
  rw [initDistrAssump_iff] at hμ₀
  have hae_x : ∀ᵐ ω ∂P, ‖x₀ ω‖ ≤ D₀ := ae_norm_le_of_hasLaw hx₀ hμ₀.2.2.2.1
  obtain ⟨s, rfl⟩ := (regIdxEquiv n p d).surjective k
  rcases s with (i | j) | l
  · simp only [regFeature_state]
    refine MemLp.of_bound ((PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable
      hx₀.aemeasurable).aestronglyMeasurable D₀ (hae_x.mono fun ω hω ↦ ?_)
    exact (PiLp.norm_apply_le (x₀ ω) i).trans hω
  · simp only [regFeature_control]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hu₀_sq
  · simp only [regFeature_feat]
    refine MemLp.of_bound (((PiLp.continuous_apply 2 _ l).comp hφ.continuous).measurable
      |>.comp_aemeasurable hx₀.aemeasurable).aestronglyMeasurable (ℓ * D₀)
      (hae_x.mono fun ω hω ↦ ?_)
    exact (PiLp.norm_apply_le (φ (x₀ ω)) l).trans
      ((hφ.norm_le (x₀ ω)).trans (mul_le_mul_of_nonneg_left hω hφ.pos_lip.le))

/-- Lower bound `σ_x ‖w‖^2 ≤ ∫ ⟪w, psi φ x⟫_ℝ^2 ∂μ₀` and square-integrability from
`InitDistrAssump`. -/
theorem psi_quad_ge {n d : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {ℓ ℓ' D₀ σ_x : ℝ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin d)) :
    σ_x * ‖w‖ ^ 2 ≤ ∫ x, ⟪w, psi φ x⟫_ℝ ^ 2 ∂μ₀ ∧
      Integrable (fun x ↦ ⟪w, psi φ x⟫_ℝ ^ 2) μ₀ := by
  rw [initDistrAssump_iff] at hμ₀
  have _ : IsProbabilityMeasure μ₀ := hμ₀.1
  have hInt_μ : ∀ r₁ r₂ : Fin n ⊕ Fin d,
      Integrable (fun x ↦ Matrix.vecMulVec (psi φ x).ofLp (psi φ x).ofLp r₁ r₂) μ₀ := by
    intro r₁ r₂
    have hm : ∀ r : Fin n ⊕ Fin d, MemLp (fun x ↦ psi φ x r) 2 μ₀ := fun r ↦
      MemLp.of_bound (((PiLp.continuous_apply 2 _ r).comp
        (continuous_psi hφ.continuous)).measurable.aestronglyMeasurable)
        (Real.sqrt (1 + ℓ ^ 2) * D₀) (hμ₀.2.2.2.1.mono fun x hx ↦
          (PiLp.norm_apply_le (psi φ x) r).trans
            ((norm_psi_le hφ x).trans (mul_le_mul_of_nonneg_left hx (by positivity))))
    exact (hm r₁).integrable_mul (hm r₂)
  obtain ⟨hpsi_eq, hInt_sq⟩ := dotProduct_integral_vecMulVec hInt_μ w
  have hdot_nn := hμ₀.2.2.2.2.dotProduct_mulVec_nonneg w.ofLp
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg, popPsiSecondMoment_def, star_trivial] at hdot_nn
  have hnorm_sq : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hpsi_eq, hnorm_sq] at hdot_nn
  exact ⟨hdot_nn, hInt_sq⟩

/-- Positive definiteness of the population regression second-moment matrix `Σ` whenever `x₀`
satisfies the initial state diversity assumption, `x₀` and `u₀` are independent, `u₀` is
square-integrable, and `0 < P(|⟪w, u₀⟫| > 0) < 1` for all `w ≠ 0`. -/
theorem posDef_popRegSecondMoment {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ ℓ' D₀ σ_x : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hx₀ : HasLaw x₀ μ₀ P) (hindep : IndepFun x₀ u₀ P) (hu₀_sq : MemLp u₀ 2 P)
    (hu₀_meas : Measurable u₀)
    (hu₀_exc : ∀ w : EuclideanSpace ℝ (Fin p), w ≠ 0 →
      0 < P.real {ω | 0 < |⟪w, u₀ ω⟫_ℝ|} ∧ P.real {ω | 0 < |⟪w, u₀ ω⟫_ℝ|} < 1) :
    (popRegSecondMoment φ x₀ u₀ P).PosDef := by
  let S_reg := popRegSecondMoment φ x₀ u₀ P
  have hInt : ∀ i j, Integrable
      (fun ω ↦ Matrix.vecMulVec (regFeature φ (x₀ ω) (u₀ ω)).ofLp
        (regFeature φ (x₀ ω) (u₀ ω)).ofLp i j) P :=
    fun i j ↦ (memLp_regFeature_coord hφ hμ₀ hx₀ hu₀_sq i).integrable_mul
      (memLp_regFeature_coord hφ hμ₀ hx₀ hu₀_sq j)
  have hHerm : S_reg.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [Matrix.transpose_apply, show S_reg = popRegSecondMoment φ x₀ u₀ P from rfl,
      popRegSecondMoment_def, matrix_integral_apply hInt j i, matrix_integral_apply hInt i j]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v hv ↦ ?_⟩
  let s : EuclideanSpace ℝ (Fin (n + p + d)) := WithLp.toLp 2 v
  have hs_ne : s ≠ 0 := fun h0 ↦ hv (by ext k; exact congrArg (fun z : EuclideanSpace ℝ _ ↦ z k) h0)
  obtain ⟨hquad_eq, hInt_sq⟩ := dotProduct_integral_vecMulVec hInt s
  rw [star_trivial, popRegSecondMoment_def]
  change 0 < s.ofLp ⬝ᵥ (_ *ᵥ s.ofLp)
  rw [hquad_eq, integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hInt_sq]
  have hsupp : Function.support (fun ω ↦ ⟪s, regFeature φ (x₀ ω) (u₀ ω)⟫_ℝ ^ 2) =
      {ω | 0 < |⟪s, regFeature φ (x₀ ω) (u₀ ω)⟫_ℝ|} := by
    ext ω; simp [Function.mem_support, abs_pos]
  rw [hsupp]
  by_cases hs₁₃ : projPsi s = 0
  · have hs₂_ne : projCtrl s ≠ 0 := fun hs₂ ↦ hs_ne <| by
      have hnsq := norm_sq_eq_projPsi_add_projCtrl s
      rw [hs₁₃, hs₂] at hnsq
      simp only [norm_zero, zero_pow two_ne_zero, add_zero] at hnsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
    have hset : {ω | 0 < |⟪s, regFeature φ (x₀ ω) (u₀ ω)⟫_ℝ|} =
        {ω | 0 < |⟪projCtrl s, u₀ ω⟫_ℝ|} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, inner_regFeature_eq, hs₁₃, inner_zero_left,
        zero_add]
    rw [hset]; exact (ENNReal.toReal_pos_iff.mp (hu₀_exc (projCtrl s) hs₂_ne).1).1
  · obtain ⟨hpsi_ge, hInt_psi_sq⟩ := psi_quad_ge hφ hμ₀ (projPsi s)
    have hσ_pos : 0 < σ_x := (initDistrAssump_iff.mp hμ₀).2.2.1
    have hpsi_quad_pos : 0 < ∫ x, ⟪projPsi s, psi φ x⟫_ℝ ^ 2 ∂μ₀ :=
      (mul_pos hσ_pos (sq_pos_of_pos (norm_pos_iff.mpr hs₁₃))).trans_le hpsi_ge
    let A_x : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < |⟪projPsi s, psi φ x⟫_ℝ|}
    have hAx_meas : MeasurableSet A_x :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (Continuous.inner (𝕜 := ℝ) continuous_const (continuous_psi hφ.continuous)).measurable)
    have hμAx_pos : 0 < μ₀ A_x := by
      rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hInt_psi_sq] at hpsi_quad_pos
      convert hpsi_quad_pos using 2; ext x; simp [A_x, Function.mem_support, abs_pos]
    have hPAx_pos : 0 < P (x₀ ⁻¹' A_x) := by
      rw [← hx₀.map_eq, Measure.map_apply_of_aemeasurable hx₀.aemeasurable hAx_meas] at hμAx_pos
      exact hμAx_pos
    let B_u : Set (EuclideanSpace ℝ (Fin p)) := {u | ⟪projCtrl s, u⟫_ℝ = 0}
    have hBu_meas : MeasurableSet B_u :=
      measurableSet_eq_fun (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable
        measurable_const
    have hPBu_pos : 0 < P (u₀ ⁻¹' B_u) := by
      by_cases hs₂ : projCtrl s = 0
      · have huniv : u₀ ⁻¹' B_u = Set.univ := by ext ω; simp [B_u, hs₂]
        rw [huniv, measure_univ]; exact zero_lt_one
      · have hcompl : u₀ ⁻¹' B_u = {ω | 0 < |⟪projCtrl s, u₀ ω⟫_ℝ|}ᶜ := by
          ext ω; simp [B_u, abs_pos]
        have hpos_meas : MeasurableSet {ω | 0 < |⟪projCtrl s, u₀ ω⟫_ℝ|} :=
          measurableSet_lt measurable_const
            ((continuous_abs.measurable.comp
              (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable).comp hu₀_meas)
        have hreal_pos : 0 < P.real (u₀ ⁻¹' B_u) := by
          rw [hcompl, measureReal_compl hpos_meas, probReal_univ]
          linarith [(hu₀_exc (projCtrl s) hs₂).2]
        exact (ENNReal.toReal_pos_iff.mp hreal_pos).1
    have hsub : x₀ ⁻¹' A_x ∩ u₀ ⁻¹' B_u ⊆ {ω | 0 < |⟪s, regFeature φ (x₀ ω) (u₀ ω)⟫_ℝ|} := by
      rintro ω ⟨hωx, hωu⟩
      simp only [Set.mem_preimage, A_x, B_u, Set.mem_ofPred_eq] at hωx hωu ⊢
      rwa [inner_regFeature_eq, hωu, add_zero]
    have hinter_eq :=
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hindep) A_x B_u hAx_meas hBu_meas
    exact (ENNReal.mul_pos hPAx_pos.ne' hPBu_pos.ne').trans_le (hinter_eq ▸ measure_mono hsub)

/-- Invertibility of the population regression second-moment matrix `Σ`. -/
theorem isUnit_popRegSecondMoment {Ω : Type*} [MeasurableSpace Ω] {n p d : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ ℓ' D₀ σ_x : ℝ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hx₀ : HasLaw x₀ μ₀ P) (hindep : IndepFun x₀ u₀ P) (hu₀_sq : MemLp u₀ 2 P)
    (hu₀_meas : Measurable u₀)
    (hu₀_exc : ∀ w : EuclideanSpace ℝ (Fin p), w ≠ 0 →
      0 < P.real {ω | 0 < |⟪w, u₀ ω⟫_ℝ|} ∧ P.real {ω | 0 < |⟪w, u₀ ω⟫_ℝ|} < 1) :
    IsUnit (popRegSecondMoment φ x₀ u₀ P) :=
  (posDef_popRegSecondMoment hφ hμ₀ hx₀ hindep hu₀_sq hu₀_meas hu₀_exc).isUnit

end Papers.arxiv_2303_08431

end
end
