module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11678.GlobalConvergence

/-!
# Generalized Dennis--Moré Convergence Condition

Formalization of Section 5.4 (Theorem 5.6, `work.tex:748–887`) of `arXiv:2301.11678v2`:

- **Division-free asymptotic Dennis--Moré theorem**: `convergence_dennis_more_isLittleO` proves
  `‖(C_k - D^p f(x_star))[s_k]‖_F = o(‖s_k‖_2)` without assuming `s_k ≠ 0`.
- **Square-summable quotient theorem (Theorem 5.6, Eq. (5.20), `work.tex:868`)**:
  `convergence_dennis_more` proves
  `Summable (fun k ↦ ‖(C_k - D^p f(x_star))[s_k]‖_F^2 / ‖s_k‖_2^2)` and
  `‖(C_k - D^p f(x_star))[s_k]‖_F / ‖s_k‖_2 → 0`.
- **Hölder `(L, α)` generalization (`work.tex:876–877`)**: `convergence_dennis_more_holder`.
- **PSB specialization & joint non-vacuity witness (`work.tex:884–886`)**:
  `convergence_dennis_more_psb` and `convergence_psb_cyclicBasis_joint_witness`.

## Main declarations

- `Papers.«arxiv-2301.11678».convergence_dennis_more_isLittleO`,
  `Papers.«arxiv-2301.11678».convergence_dennis_more`,
  `Papers.«arxiv-2301.11678».convergence_dennis_more_holder`,
  `Papers.«arxiv-2301.11678».convergence_dennis_more_psb`,
  `Papers.«arxiv-2301.11678».convergence_psb_cyclicBasis_joint_witness`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 5.4 (Theorem 5.6, `work.tex:748–887`).
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### Section 5.4: Generalized Dennis--Moré theorem -/

section GeneralizedDennisMore

private lemma summable_sq_of_summable_nonneg {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (hasum : Summable a) : Summable (fun k ↦ a k ^ 2) := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hasum.tendsto_atTop_zero 1 zero_lt_one
  refine Summable.of_norm_bounded_eventually_nat hasum
    (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
  have hk1 := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 k)] at hk1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [ha0 k]

private lemma frobNorm_sq_step_bound_one {n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (q + 1 : ℕ) f) {C₀ : Tensor n (q + 1)} (hC₀ : IsSymmetric C₀)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let C_star := iteratedFDeriv ℝ (q + 1) f x_star
    let Δ := fun j ↦ hosuSeq f (q + 1) C₀ W x j - C_star
    let s := fun j ↦ x (j + 1) - x j
    let E := fun j ↦ errorTensor (averagedDerivTensor f (q + 1) (x j) (s j)) C_star (W j) (s j)
    frobNorm (applyVec (Δ k) (s k)) ^ 2 ≤
      ‖s k‖ ^ 2 *
        (frobNorm (Δ k) ^ 2 * (W k).l2CondNumber ^ (2 * (q + 1)) -
          frobNorm (Δ (k + 1)) ^ 2 +
          frobNorm (E k) ^ 2 * (W k).l2CondNumber ^ (2 * (q + 1))) := by
  intro C_star Δ s E
  have hΔ_sym : IsSymmetric (Δ k) :=
    (isSymmetric_hosuSeq hC₀ W x k).sub (isSymmetric_iteratedFDeriv hf.contDiffAt)
  have hCt_sym : IsSymmetric (averagedDerivTensor f (q + 1) (x k) (s k)) :=
    isSymmetric_averagedDerivTensor hf _ _
  have hCs_sym : IsSymmetric C_star := isSymmetric_iteratedFDeriv hf.contDiffAt
  have horth_step :
      frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 =
        frobNorm (tensorMatMul (tensorMatMul (Δ k) (W k)) (scaledStepProj (W k) (s k))) ^ 2 +
          frobNorm (tensorMatMul (E k) (W k)) ^ 2 := by
    have hrec : Δ (k + 1) =
        hosuRecursive (hosuSeq f (q + 1) C₀ W x k)
          (averagedDerivTensor f (q + 1) (x k) (s k)) (W k) (s k) - C_star := by
      dsimp only [Δ, s]; rw [hosuSeq_succ_eq_hosuRecursive hf hC₀ hW x k]
    rw [hrec]
    exact frobNorm_sq_hosuRecursive_sub_eq (isSymmetric_hosuSeq hC₀ W x k) hCt_sym hCs_sym
      (hW k) (s k)
  have hstep_main :
      frobNorm (applyVec (Δ k) (s k)) ^ 2 ≤
        ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * ‖s k‖ ^ 2 *
          (frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
            frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
            frobNorm (tensorMatMul (E k) (W k)) ^ 2) := by
    by_cases hs : s k = 0
    · simp only [hs, applyVec_zero_right, frobNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, norm_zero, mul_zero, zero_mul]
      have hproj0 : scaledStepProj (W k) 0 = 1 := scaledStepProj_zero (W k)
      have horth0 : frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 =
          frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 + frobNorm (tensorMatMul (E k) (W k)) ^ 2 := by
        have h := horth_step
        rw [hs, hproj0, tensorMatMul_one] at h
        exact h
      linarith
    · let r := (W k)⁻¹.toEuclideanLin (s k)
      have hr_ne : r ≠ 0 := fun h0 ↦ hs <| by
        have hmul : (W k).toEuclideanLin ((W k)⁻¹.toEuclideanLin (s k)) = s k := by
          rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.mul_nonsing_inv (W k) ((W k).isUnit_iff_isUnit_det.mp (hW k))]
          simp
        rw [← hmul, show (W k)⁻¹.toEuclideanLin (s k) = 0 from h0, map_zero]
      have hsplit := frobNorm_sq_orthComplProj_split (tensorMatMul (Δ k) (W k)) hr_ne
      rw [← scaledStepProj_def] at hsplit
      have happly_r : applyVec (tensorMatMul (Δ k) (W k)) r =
          tensorMatMul (applyVec (Δ k) (s k)) (W k) := by
        dsimp only [r]
        rw [applyVec_tensorMatMul]
        congr 2
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_nonsing_inv (W k) ((W k).isUnit_iff_isUnit_det.mp (hW k))]
        simp
      have hinv_T := frobNorm_le_inv_pow_mul_frobNorm_tensorMatMul (applyVec (Δ k) (s k)) (hW k)
      have hinv_T_sq : frobNorm (applyVec (Δ k) (s k)) ^ 2 ≤
          ‖(W k)⁻¹‖ ^ (2 * q) * frobNorm (applyVec (tensorMatMul (Δ k) (W k)) r) ^ 2 := by
        rw [happly_r]
        have hpow := pow_le_pow_left₀ (frobNorm_nonneg _) hinv_T 2
        rwa [mul_pow, ← pow_mul, Nat.mul_comm q 2] at hpow
      have hr_norm : ‖r‖ ≤ ‖(W k)⁻¹‖ * ‖s k‖ := by
        dsimp only [r]
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.cstar_norm_def]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (W k)⁻¹).le_opNorm (s k)
      have hr_sq : ‖r‖ ^ 2 ≤ ‖(W k)⁻¹‖ ^ 2 * ‖s k‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hr_norm 2
      have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr_ne)
      have hquot : frobNorm (applyVec (tensorMatMul (Δ k) (W k)) r) ^ 2 ≤
          ‖r‖ ^ 2 *
            (frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
              frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
              frobNorm (tensorMatMul (E k) (W k)) ^ 2) := by
        have h1 : frobNorm (applyVec (tensorMatMul (Δ k) (W k)) r) ^ 2 / ‖r‖ ^ 2 ≤
            frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
              frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
              frobNorm (tensorMatMul (E k) (W k)) ^ 2 := by linarith
        exact (div_le_iff₀' hr_pos).mp h1
      have hnonneg_diff : 0 ≤ frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
          frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
          frobNorm (tensorMatMul (E k) (W k)) ^ 2 :=
        nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) hquot) hr_pos
      calc
        frobNorm (applyVec (Δ k) (s k)) ^ 2
            ≤ ‖(W k)⁻¹‖ ^ (2 * q) * frobNorm (applyVec (tensorMatMul (Δ k) (W k)) r) ^ 2 :=
              hinv_T_sq
        _ ≤ ‖(W k)⁻¹‖ ^ (2 * q) *
              (‖r‖ ^ 2 *
                (frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
                  frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
                  frobNorm (tensorMatMul (E k) (W k)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hquot (by positivity)
        _ ≤ ‖(W k)⁻¹‖ ^ (2 * q) *
              ((‖(W k)⁻¹‖ ^ 2 * ‖s k‖ ^ 2) *
                (frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
                  frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
                  frobNorm (tensorMatMul (E k) (W k)) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hr_sq hnonneg_diff) (by positivity)
        _ = ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * ‖s k‖ ^ 2 *
              (frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
                frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
                frobNorm (tensorMatMul (E k) (W k)) ^ 2) := by
              rw [show 2 * (q + 1) = 2 * q + 2 by omega, pow_add]; ring
  have hΔk_le : frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 ≤
      ‖W k‖ ^ (2 * (q + 1)) * frobNorm (Δ k) ^ 2 := by
    have h := pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_tensorMatMul_le (Δ k) (W k)) 2
    rwa [mul_pow, ← pow_mul, Nat.mul_comm (q + 1) 2] at h
  have hΔk1_le : frobNorm (Δ (k + 1)) ^ 2 ≤
      ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 := by
    have h := pow_le_pow_left₀ (frobNorm_nonneg _)
      (frobNorm_le_inv_pow_mul_frobNorm_tensorMatMul (Δ (k + 1)) (hW k)) 2
    rwa [mul_pow, ← pow_mul, Nat.mul_comm (q + 1) 2] at h
  have hEk_le : frobNorm (tensorMatMul (E k) (W k)) ^ 2 ≤
      ‖W k‖ ^ (2 * (q + 1)) * frobNorm (E k) ^ 2 := by
    have h := pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_tensorMatMul_le (E k) (W k)) 2
    rwa [mul_pow, ← pow_mul, Nat.mul_comm (q + 1) 2] at h
  have hcond_pow : ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * ‖W k‖ ^ (2 * (q + 1)) =
      (W k).l2CondNumber ^ (2 * (q + 1)) := by
    rw [Matrix.l2CondNumber_def, mul_comm ‖W k‖ ‖(W k)⁻¹‖, mul_pow]
  have hinner :
      ‖(W k)⁻¹‖ ^ (2 * (q + 1)) *
          (frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
            frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
            frobNorm (tensorMatMul (E k) (W k)) ^ 2) ≤
        frobNorm (Δ k) ^ 2 * (W k).l2CondNumber ^ (2 * (q + 1)) -
          frobNorm (Δ (k + 1)) ^ 2 +
          frobNorm (E k) ^ 2 * (W k).l2CondNumber ^ (2 * (q + 1)) := by
    calc
      ‖(W k)⁻¹‖ ^ (2 * (q + 1)) *
          (frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
            frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
            frobNorm (tensorMatMul (E k) (W k)) ^ 2)
          = ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
              ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
              ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * frobNorm (tensorMatMul (E k) (W k)) ^ 2 := by ring
      _ ≤ ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * (‖W k‖ ^ (2 * (q + 1)) * frobNorm (Δ k) ^ 2) -
            frobNorm (Δ (k + 1)) ^ 2 +
            ‖(W k)⁻¹‖ ^ (2 * (q + 1)) * (‖W k‖ ^ (2 * (q + 1)) * frobNorm (E k) ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hΔk_le
              (by positivity : 0 ≤ ‖(W k)⁻¹‖ ^ (2 * (q + 1))),
            mul_le_mul_of_nonneg_left hEk_le (by positivity : 0 ≤ ‖(W k)⁻¹‖ ^ (2 * (q + 1)))]
      _ = frobNorm (Δ k) ^ 2 * (W k).l2CondNumber ^ (2 * (q + 1)) -
            frobNorm (Δ (k + 1)) ^ 2 +
            frobNorm (E k) ^ 2 * (W k).l2CondNumber ^ (2 * (q + 1)) := by
          rw [← mul_assoc, hcond_pow, ← mul_assoc, hcond_pow]; ring
  calc
    frobNorm (applyVec (Δ k) (s k)) ^ 2
        ≤ ‖s k‖ ^ 2 *
            (‖(W k)⁻¹‖ ^ (2 * (q + 1)) *
              (frobNorm (tensorMatMul (Δ k) (W k)) ^ 2 -
                frobNorm (tensorMatMul (Δ (k + 1)) (W k)) ^ 2 +
                frobNorm (tensorMatMul (E k) (W k)) ^ 2)) := by
          simpa [mul_assoc, mul_left_comm] using hstep_main
    _ ≤ ‖s k‖ ^ 2 *
          (frobNorm (Δ k) ^ 2 * (W k).l2CondNumber ^ (2 * (q + 1)) -
            frobNorm (Δ (k + 1)) ^ 2 +
            frobNorm (E k) ^ 2 * (W k).l2CondNumber ^ (2 * (q + 1))) :=
        mul_le_mul_of_nonneg_left hinner (sq_nonneg _)

private theorem convergence_dennis_more_of_summable_error_one {n q : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (q + 1 : ℕ) f)
    {C₀ : Tensor n (q + 1)} (hC₀ : IsSymmetric C₀)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    (hsum_W : Summable (fun k ↦ ‖W k - 1‖))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    {a_err : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a_err k) (ha_sum : Summable a_err)
    (ha_bound : ∀ k,
      ‖averagedDerivTensor f (q + 1) (x k) (x (k + 1) - x k) -
        iteratedFDeriv ℝ (q + 1) f x_star‖ ≤ a_err k) :
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ Summable b ∧
      ∀ k, frobNorm (applyVec (hosuSeq f (q + 1) C₀ W x k -
        iteratedFDeriv ℝ (q + 1) f x_star) (x (k + 1) - x k)) ^ 2 ≤
          ‖x (k + 1) - x k‖ ^ 2 * b k := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p' : ℕ := q + 1
  let C_star : Tensor n p' := iteratedFDeriv ℝ p' f x_star
  let Δ : ℕ → Tensor n p' := fun k ↦ hosuSeq f p' C₀ W x k - C_star
  let s : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x (k + 1) - x k
  let P' : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ conjStepProj (W k) (s k)
  let E : ℕ → Tensor n p' := fun k ↦
    errorTensor (averagedDerivTensor f p' (x k) (s k)) C_star (W k) (s k)
  have hsum_W1 : Summable (fun k ↦ ‖W k - (1 : Matrix (Fin n) (Fin n) ℝ)‖) := hsum_W
  obtain ⟨hcond_lim, hcond_sum, hcond_pow_sum⟩ := by
    simpa using summable_l2CondNumber_sub_one hn hW isUnit_one hsum_W1
  have hcond_ge : ∀ k, 1 ≤ (W k).l2CondNumber := fun k ↦ Matrix.one_le_l2CondNumber (hW k)
  obtain ⟨K_κ, hK_κ⟩ := Metric.tendsto_atTop.mp hcond_lim 1 zero_lt_one
  let M_κ : ℝ := max 2 (∑ j ∈ Finset.range K_κ, (W j).l2CondNumber)
  have hMκ_ge1 : 1 ≤ M_κ := le_trans one_le_two (le_max_left _ _)
  have hcond_le : ∀ k, (W k).l2CondNumber ≤ M_κ := fun k ↦ by
    by_cases hk : k < K_κ
    · exact (Finset.single_le_sum (fun j _ ↦ (zero_le_one.trans (hcond_ge j)))
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · have hk1 := hK_κ k (Nat.not_lt.mp hk)
      rw [Real.dist_eq, abs_lt] at hk1
      linarith [le_max_left (2 : ℝ) (∑ j ∈ Finset.range K_κ, (W j).l2CondNumber)]
  let M_P : ℝ := Real.exp (∑' k, ((W k).l2CondNumber - 1))
  have hMP_ge1 : 1 ≤ M_P := Real.one_le_exp (tsum_nonneg fun k ↦ sub_nonneg.mpr (hcond_ge k))
  have hE_norm_le : ∀ k, ‖E k‖ ≤ (1 + M_κ ^ p') * a_err k := fun k ↦ by
    refine (opNorm_errorTensor_le _ _ _ _).trans ?_
    exact mul_le_mul (add_le_add_right (pow_le_pow_left₀ (zero_le_one.trans (hcond_ge k))
      (hcond_le k) p') 1) (ha_bound k) (norm_nonneg _) (by positivity)
  let C_op : ℝ := M_P ^ p' * (‖C₀ - C_star‖ + (1 + M_κ ^ p') * ∑' k, a_err k)
  have hCop_nonneg : 0 ≤ C_op := by
    have htsum : 0 ≤ ∑' k, a_err k := tsum_nonneg ha0
    positivity
  have hΔ_op_le : ∀ m : ℕ, ‖Δ m‖ ≤ C_op := fun m ↦ by
    have hexp := hosuSeq_sub_add_windowMatProd hf hC₀ hW x C_star 0 m
    simp only [Nat.zero_add] at hexp
    have hfirst : ‖tensorMatMul (C₀ - C_star) (windowMatProd P' 0 m)‖ ≤
        M_P ^ p' * ‖C₀ - C_star‖ :=
      ((opNorm_tensorMatMul_le _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_windowMatProd_conjStepProj_le_exp hn hW
          hcond_sum s 0 m) p') (norm_nonneg _))).trans_eq (mul_comm _ _)
    have hsecond : ‖∑ j ∈ Finset.range m,
        tensorMatMul (E j) (windowMatProd P' (j + 1) (m - 1 - j))‖ ≤
        M_P ^ p' * ((1 + M_κ ^ p') * ∑' k, a_err k) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range m,
          ‖tensorMatMul (E j) (windowMatProd P' (j + 1) (m - 1 - j))‖ ≤
            M_P ^ p' * ((1 + M_κ ^ p') * a_err j) := fun j _ ↦
        (opNorm_tensorMatMul_le _ _).trans (mul_le_mul (hE_norm_le j)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_windowMatProd_conjStepProj_le_exp hn hW
            hcond_sum s (j + 1) (m - 1 - j)) p') (pow_nonneg (norm_nonneg _) p')
              (mul_nonneg (add_nonneg zero_le_one (pow_nonneg (zero_le_one.trans hMκ_ge1) p'))
                (ha0 j)) |>.trans_eq (by ring))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ha_sum.sum_le_tsum (Finset.range m) fun k _ ↦ ha0 k)
        (add_nonneg zero_le_one (pow_nonneg (zero_le_one.trans hMκ_ge1) p')))
        (pow_nonneg (zero_le_one.trans hMP_ge1) p')
    dsimp only [Δ, p']
    rw [hexp, hosuSeq_zero]
    exact (norm_add_le _ _).trans
      ((add_le_add hfirst hsecond).trans_eq (by dsimp only [C_op, p']; ring))
  let C_Δ : ℝ := Real.sqrt ((n : ℝ) ^ p') * C_op
  have hCΔ_nonneg : 0 ≤ C_Δ := mul_nonneg (Real.sqrt_nonneg _) hCop_nonneg
  have hΔ_frob_le : ∀ m : ℕ, frobNorm (Δ m) ≤ C_Δ := fun m ↦
    (frobNorm_le_sqrt_pow_mul_opNorm (Δ m)).trans
      (mul_le_mul_of_nonneg_left (hΔ_op_le m) (Real.sqrt_nonneg _))
  let b : ℕ → ℝ := fun k ↦
    frobNorm (Δ k) ^ 2 * (W k).l2CondNumber ^ (2 * p') -
      frobNorm (Δ (k + 1)) ^ 2 +
      frobNorm (E k) ^ 2 * (W k).l2CondNumber ^ (2 * p')
  have hb_bound : ∀ k, frobNorm (applyVec (Δ k) (s k)) ^ 2 ≤ ‖s k‖ ^ 2 * b k := fun k ↦
    frobNorm_sq_step_bound_one hf hC₀ hW x x_star k
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦ by
    by_cases hs : s k = 0
    · dsimp only [b, Δ]
      have hsucc : hosuSeq f p' C₀ W x (k + 1) = hosuSeq f p' C₀ W x k := by
        rw [hosuSeq_succ, show x (k + 1) - x k = 0 from hs, hosuUpdate_def, hosuExplicit_zero_right]
      rw [hsucc]
      have h1 : 1 ≤ (W k).l2CondNumber ^ (2 * p') := one_le_pow₀ (hcond_ge k)
      have h2 : frobNorm (hosuSeq f p' C₀ W x k - C_star) ^ 2 * 1 ≤
          frobNorm (hosuSeq f p' C₀ W x k - C_star) ^ 2 * (W k).l2CondNumber ^ (2 * p') :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      linarith [mul_nonneg (sq_nonneg (frobNorm (E k)))
        (pow_nonneg (zero_le_one.trans (hcond_ge k)) (2 * p'))]
    · have hs_pos : 0 < ‖s k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
      exact nonneg_of_mul_nonneg_right (le_trans (sq_nonneg _) (hb_bound k)) hs_pos
  have ha_sq_sum : Summable (fun k ↦ a_err k ^ 2) := summable_sq_of_summable_nonneg ha0 ha_sum
  let C_tot : ℝ :=
    frobNorm (Δ 0) ^ 2 * (W 0).l2CondNumber ^ (2 * p') +
      C_Δ ^ 2 * (∑' k, ((W k).l2CondNumber ^ (2 * p') - 1)) +
      M_κ ^ (2 * p') * ((n : ℝ) ^ p' * (1 + M_κ ^ p') ^ 2) * (∑' k, a_err k ^ 2)
  have hb_sum : Summable b := by
    refine summable_of_sum_range_le (c := C_tot) hb_nonneg fun m ↦ ?_
    have hsplit_sum : ∑ k ∈ Finset.range m, b k =
        (∑ k ∈ Finset.range m, (frobNorm (Δ k) ^ 2 - frobNorm (Δ (k + 1)) ^ 2)) +
          (∑ k ∈ Finset.range m, frobNorm (Δ k) ^ 2 * ((W k).l2CondNumber ^ (2 * p') - 1)) +
          (∑ k ∈ Finset.range m, frobNorm (E k) ^ 2 * (W k).l2CondNumber ^ (2 * p')) := by
      simp only [b, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have htele : ∑ k ∈ Finset.range m, (frobNorm (Δ k) ^ 2 - frobNorm (Δ (k + 1)) ^ 2) ≤
        frobNorm (Δ 0) ^ 2 * (W 0).l2CondNumber ^ (2 * p') := by
      rw [Finset.sum_range_sub' (fun k ↦ frobNorm (Δ k) ^ 2) m]
      have h1 : 1 ≤ (W 0).l2CondNumber ^ (2 * p') := one_le_pow₀ (hcond_ge 0)
      have h2 : frobNorm (Δ 0) ^ 2 * 1 ≤ frobNorm (Δ 0) ^ 2 * (W 0).l2CondNumber ^ (2 * p') :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      linarith [sq_nonneg (frobNorm (Δ m))]
    have hcond_part : ∑ k ∈ Finset.range m,
        frobNorm (Δ k) ^ 2 * ((W k).l2CondNumber ^ (2 * p') - 1) ≤
        C_Δ ^ 2 * (∑' k, ((W k).l2CondNumber ^ (2 * p') - 1)) := by
      have hterm : ∀ k ∈ Finset.range m,
          frobNorm (Δ k) ^ 2 * ((W k).l2CondNumber ^ (2 * p') - 1) ≤
            C_Δ ^ 2 * ((W k).l2CondNumber ^ (2 * p') - 1) := fun k _ ↦
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (frobNorm_nonneg _) (hΔ_frob_le k) 2)
          (sub_nonneg.mpr (one_le_pow₀ (hcond_ge k)))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hcond_pow_sum (2 * p')).sum_le_tsum (Finset.range m)
        fun k _ ↦ sub_nonneg.mpr (one_le_pow₀ (hcond_ge k))) (sq_nonneg _)
    have hcoeff_nn : 0 ≤ M_κ ^ (2 * p') * ((n : ℝ) ^ p' * (1 + M_κ ^ p') ^ 2) :=
      mul_nonneg (pow_nonneg (zero_le_one.trans hMκ_ge1) _)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _))
    have hE_part : ∑ k ∈ Finset.range m, frobNorm (E k) ^ 2 * (W k).l2CondNumber ^ (2 * p') ≤
        M_κ ^ (2 * p') * ((n : ℝ) ^ p' * (1 + M_κ ^ p') ^ 2) * (∑' k, a_err k ^ 2) := by
      have hterm : ∀ k ∈ Finset.range m,
          frobNorm (E k) ^ 2 * (W k).l2CondNumber ^ (2 * p') ≤
            M_κ ^ (2 * p') * ((n : ℝ) ^ p' * (1 + M_κ ^ p') ^ 2) * a_err k ^ 2 := fun k _ ↦ by
        have hfrob_le : frobNorm (E k) ≤
            Real.sqrt ((n : ℝ) ^ p') * ((1 + M_κ ^ p') * a_err k) :=
          (frobNorm_le_sqrt_pow_mul_opNorm (E k)).trans
            (mul_le_mul_of_nonneg_left (hE_norm_le k) (Real.sqrt_nonneg _))
        have hfrob_sq : frobNorm (E k) ^ 2 ≤
            ((n : ℝ) ^ p' * (1 + M_κ ^ p') ^ 2) * a_err k ^ 2 := by
          have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hfrob_le 2
          rwa [mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg n) p'),
            ← mul_assoc] at hsq
        have hcond_pow := pow_le_pow_left₀ (zero_le_one.trans (hcond_ge k)) (hcond_le k) (2 * p')
        exact (mul_le_mul hfrob_sq hcond_pow
          (pow_nonneg (zero_le_one.trans (hcond_ge k)) _)
          (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _))
            (sq_nonneg _))).trans_eq (by ring)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ha_sq_sum.sum_le_tsum (Finset.range m)
        fun _ _ ↦ sq_nonneg _) hcoeff_nn
    rw [hsplit_sum]
    dsimp only [C_tot]
    linarith
  exact ⟨b, hb_nonneg, hb_sum, hb_bound⟩

private theorem convergence_dennis_more_of_summable_error {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ p f)
    {C₀ : Tensor n p} (hC₀ : IsSymmetric C₀)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    {W_star : Matrix (Fin n) (Fin n) ℝ} (hW_star : IsUnit W_star)
    (hsum_W : Summable (fun k ↦ ‖W k - W_star‖))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    {a_err : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a_err k) (ha_sum : Summable a_err)
    (ha_bound : ∀ k,
      ‖averagedDerivTensor f p (x k) (x (k + 1) - x k) - iteratedFDeriv ℝ p f x_star‖ ≤ a_err k) :
    ∃ b : ℕ → ℝ, (∀ k, 0 ≤ b k) ∧ Summable b ∧
      ∀ k, frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) ^ 2 ≤
          ‖x (k + 1) - x k‖ ^ 2 * b k := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Nat.succ_sub_one, castOrder_rfl]
  let f_bar : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (W_star.toEuclideanLin y)
  let x_bar : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ W_star⁻¹.toEuclideanLin (x k)
  let x_star_bar : EuclideanSpace ℝ (Fin n) := W_star⁻¹.toEuclideanLin x_star
  let W_bar : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ W_star⁻¹ * W k
  let C₀_bar : Tensor n (q + 1) := tensorMatMul C₀ W_star
  have hf_bar : ContDiff ℝ (q + 1 : ℕ) f_bar := contDiff_comp_toEuclideanLin hf W_star
  have hC₀_bar : IsSymmetric C₀_bar := hC₀.tensorMatMul W_star
  have hW_star_inv : IsUnit W_star⁻¹ :=
    let hdet := W_star.isUnit_iff_isUnit_det.mp hW_star
    ⟨⟨W_star⁻¹, W_star, Matrix.nonsing_inv_mul W_star hdet, Matrix.mul_nonsing_inv W_star hdet⟩,
      rfl⟩
  have hW_bar : ∀ k, IsUnit (W_bar k) := fun k ↦ hW_star_inv.mul (hW k)
  have hsum_W_bar : Summable (fun k ↦ ‖W_bar k - 1‖) := by
    have hle : ∀ k, ‖W_bar k - 1‖ ≤ ‖W_star⁻¹‖ * ‖W k - W_star‖ := fun k ↦ by
      rw [show W_bar k - 1 = W_star⁻¹ * (W k - W_star) by
        dsimp only [W_bar]
        simp [Matrix.mul_sub,
          Matrix.nonsing_inv_mul W_star (W_star.isUnit_iff_isUnit_det.mp hW_star)]]
      exact norm_mul_le _ _
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hsum_W.mul_left ‖W_star⁻¹‖)
  have ha_bar_bound : ∀ k,
      ‖averagedDerivTensor f_bar (q + 1) (x_bar k) (x_bar (k + 1) - x_bar k) -
        iteratedFDeriv ℝ (q + 1) f_bar x_star_bar‖ ≤
      ‖W_star‖ ^ (q + 1) * a_err k := fun k ↦ by
    have hs_bar : x_bar (k + 1) - x_bar k = W_star⁻¹.toEuclideanLin (x (k + 1) - x k) :=
      (map_sub _ _ _).symm
    have hlim_bar : iteratedFDeriv ℝ (q + 1) f_bar x_star_bar =
        tensorMatMul (iteratedFDeriv ℝ (q + 1) f x_star) W_star := by
      rw [iteratedFDeriv_comp_toEuclideanLin hf W_star]
      congr 2; dsimp only [x_star_bar]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_nonsing_inv W_star (W_star.isUnit_iff_isUnit_det.mp hW_star)]
      simp
    rw [hs_bar, averagedDerivTensor_comp_toEuclideanLin hf hW_star, hlim_bar, ← tensorMatMul_sub]
    exact ((opNorm_tensorMatMul_le _ _).trans
      (mul_le_mul_of_nonneg_right (ha_bound k) (pow_nonneg (norm_nonneg _) _))).trans_eq
        (mul_comm _ _)
  obtain ⟨b_bar, hb0, hb_sum, hb_le⟩ := convergence_dennis_more_of_summable_error_one hn hf_bar
    hC₀_bar hW_bar hsum_W_bar (fun k ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (ha0 k))
    (ha_sum.mul_left _) ha_bar_bound
  let C_scale : ℝ := ‖W_star⁻¹‖ ^ (2 * q) * ‖W_star⁻¹‖ ^ 2
  refine ⟨fun k ↦ C_scale * b_bar k, fun k ↦ mul_nonneg (by positivity) (hb0 k),
    hb_sum.mul_left C_scale, fun k ↦ ?_⟩
  have hΔ_bar :
      hosuSeq f_bar (q + 1) C₀_bar W_bar x_bar k - iteratedFDeriv ℝ (q + 1) f_bar x_star_bar =
        tensorMatMul (hosuSeq f (q + 1) C₀ W x k - iteratedFDeriv ℝ (q + 1) f x_star) W_star := by
    have hlim_bar : iteratedFDeriv ℝ (q + 1) f_bar x_star_bar =
        tensorMatMul (iteratedFDeriv ℝ (q + 1) f x_star) W_star := by
      rw [iteratedFDeriv_comp_toEuclideanLin hf W_star]
      congr 2; dsimp only [x_star_bar]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_nonsing_inv W_star (W_star.isUnit_iff_isUnit_det.mp hW_star)]
      simp
    rw [hosuSeq_comp_toEuclideanLin hf hC₀ hW hW_star x k, hlim_bar, ← tensorMatMul_sub]
  have hs_bar : x_bar (k + 1) - x_bar k = W_star⁻¹.toEuclideanLin (x (k + 1) - x k) :=
    (map_sub _ _ _).symm
  have happly_bar :
      applyVec
          (hosuSeq f_bar (q + 1) C₀_bar W_bar x_bar k -
            iteratedFDeriv ℝ (q + 1) f_bar x_star_bar)
          (x_bar (k + 1) - x_bar k) =
        tensorMatMul
          (applyVec (hosuSeq f (q + 1) C₀ W x k - iteratedFDeriv ℝ (q + 1) f x_star)
            (x (k + 1) - x k))
          W_star := by
    rw [hΔ_bar, hs_bar, applyVec_tensorMatMul]
    congr 2
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv W_star (W_star.isUnit_iff_isUnit_det.mp hW_star)]
    simp
  have hinv_T := frobNorm_le_inv_pow_mul_frobNorm_tensorMatMul
    (applyVec (hosuSeq f (q + 1) C₀ W x k - iteratedFDeriv ℝ (q + 1) f x_star)
      (x (k + 1) - x k)) hW_star
  have hinv_T_sq :
      frobNorm (applyVec (hosuSeq f (q + 1) C₀ W x k - iteratedFDeriv ℝ (q + 1) f x_star)
        (x (k + 1) - x k)) ^ 2 ≤
      ‖W_star⁻¹‖ ^ (2 * q) *
        frobNorm (applyVec (hosuSeq f_bar (q + 1) C₀_bar W_bar x_bar k -
          iteratedFDeriv ℝ (q + 1) f_bar x_star_bar) (x_bar (k + 1) - x_bar k)) ^ 2 := by
    rw [happly_bar]
    have hpow := pow_le_pow_left₀ (frobNorm_nonneg _) hinv_T 2
    rwa [mul_pow, ← pow_mul, Nat.mul_comm q 2] at hpow
  have hs_bar_norm : ‖x_bar (k + 1) - x_bar k‖ ≤ ‖W_star⁻¹‖ * ‖x (k + 1) - x k‖ := by
    rw [hs_bar, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.cstar_norm_def]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) W_star⁻¹).le_opNorm (x (k + 1) - x k)
  have hs_bar_sq : ‖x_bar (k + 1) - x_bar k‖ ^ 2 ≤ ‖W_star⁻¹‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hs_bar_norm 2
  calc
    frobNorm (applyVec (hosuSeq f (q + 1) C₀ W x k - iteratedFDeriv ℝ (q + 1) f x_star)
        (x (k + 1) - x k)) ^ 2
        ≤ ‖W_star⁻¹‖ ^ (2 * q) *
            frobNorm (applyVec (hosuSeq f_bar (q + 1) C₀_bar W_bar x_bar k -
              iteratedFDeriv ℝ (q + 1) f_bar x_star_bar) (x_bar (k + 1) - x_bar k)) ^ 2 :=
          hinv_T_sq
    _ ≤ ‖W_star⁻¹‖ ^ (2 * q) * (‖x_bar (k + 1) - x_bar k‖ ^ 2 * b_bar k) :=
          mul_le_mul_of_nonneg_left (hb_le k) (by positivity)
    _ ≤ ‖W_star⁻¹‖ ^ (2 * q) * ((‖W_star⁻¹‖ ^ 2 * ‖x (k + 1) - x k‖ ^ 2) * b_bar k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_bar_sq (hb0 k)) (by positivity)
    _ = ‖x (k + 1) - x k‖ ^ 2 * (C_scale * b_bar k) := by dsimp only [C_scale]; ring

private lemma summable_lipschitz_pair_error {n : ℕ} (L : ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hsum_x : Summable (fun k ↦ ‖x k - x_star‖)) :
    Summable (fun k ↦ (L / 2) * (‖x k - x_star‖ + ‖x (k + 1) - x_star‖)) := by
  have hshift : Summable (fun k ↦ ‖x (k + 1) - x_star‖) :=
    (summable_nat_add_iff 1).mpr hsum_x
  exact (hsum_x.add hshift).mul_left (L / 2)

/-- **Theorem 5.6 (division-free `IsLittleO` form, `work.tex:763–871`)**: if `1 ≤ p`, `f` is
`C^p` with `L`-Lipschitz `D^p f`, `C₀` is symmetric,
`W_k` are nonsingular with `∑ ‖W_k - W_star‖ < ∞` (`IsUnit W_star`), and `∑ ‖x_k - x_star‖ < ∞`,
then `‖(C_k - D^p f(x_star))[s_k]‖_F = o(‖s_k‖_2)` as `k → ∞`. -/
theorem convergence_dennis_more_isLittleO {n p : ℕ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiff ℝ p f)
    (hlip : Optimization.HasLipschitzIteratedFDeriv f p L)
    {C₀ : Tensor n p} (hC₀ : IsSymmetric C₀)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    {W_star : Matrix (Fin n) (Fin n) ℝ} (hW_star : IsUnit W_star)
    (hsum_W : Summable (fun k ↦ ‖W k - W_star‖))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hsum_x : Summable (fun k ↦ ‖x k - x_star‖)) :
    Asymptotics.IsLittleO Filter.atTop
      (fun k ↦ frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)))
      (fun k ↦ ‖x (k + 1) - x k‖) := by
  cases n with
  | zero =>
    rw [Asymptotics.isLittleO_iff]
    intro c _
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hs0 : x (k + 1) - x k = 0 := Subsingleton.elim _ _
    simp [hs0]
  | succ d =>
    let a_err : ℕ → ℝ := fun k ↦ (L / 2) * (‖x k - x_star‖ + ‖x (k + 1) - x_star‖)
    obtain ⟨b, hb0, hb_sum, hb_le⟩ := convergence_dennis_more_of_summable_error (Nat.succ_pos d)
      hp hf hC₀ hW hW_star hsum_W (a_err := a_err)
      (fun k ↦ mul_nonneg (div_nonneg hlip.nonneg zero_le_two)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (summable_lipschitz_pair_error L hsum_x)
      (fun k ↦ norm_averagedDerivTensor_sub_le_of_lipschitz hf hlip (x k) (x (k + 1)) x_star)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hb_sum.tendsto_atTop_zero (c ^ 2) (sq_pos_of_pos hc)
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hbk := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 k)] at hbk
    rw [Real.norm_of_nonneg (frobNorm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mp ?_
    have hle1 := hb_le k
    have hle2 : ‖x (k + 1) - x k‖ ^ 2 * b k ≤ ‖x (k + 1) - x k‖ ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_left hbk.le (sq_nonneg _)
    have hle3 : ‖x (k + 1) - x k‖ ^ 2 * c ^ 2 = (c * ‖x (k + 1) - x k‖) ^ 2 := by ring
    linarith

/-- **Theorem 5.6 (Eq. (5.20), `work.tex:763–871`, `work.tex:868`)**: for non-degenerate steps
`s_k = x_{k+1} - x_k ≠ 0`, both the squared
Dennis--Moré quotient series `∑ ‖(C_k - D^p f(x_star))[s_k]‖_F^2 / ‖s_k‖_2^2` converges and
`‖(C_k - D^p f(x_star))[s_k]‖_F / ‖s_k‖_2 → 0` as `k → ∞`. -/
theorem convergence_dennis_more {n p : ℕ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiff ℝ p f)
    (hlip : Optimization.HasLipschitzIteratedFDeriv f p L)
    {C₀ : Tensor n p} (hC₀ : IsSymmetric C₀)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    {W_star : Matrix (Fin n) (Fin n) ℝ} (hW_star : IsUnit W_star)
    (hsum_W : Summable (fun k ↦ ‖W k - W_star‖))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hsum_x : Summable (fun k ↦ ‖x k - x_star‖))
    (hs : ∀ k, x (k + 1) - x k ≠ 0) :
    Summable (fun k ↦
      frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) ^ 2 /
        ‖x (k + 1) - x k‖ ^ 2) ∧
    Filter.Tendsto (fun k ↦
      frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) /
        ‖x (k + 1) - x k‖) Filter.atTop (𝓝 0) := by
  cases n with
  | zero => exact absurd (Subsingleton.elim (x 1 - x 0) 0) (hs 0)
  | succ d =>
    let a_err : ℕ → ℝ := fun k ↦ (L / 2) * (‖x k - x_star‖ + ‖x (k + 1) - x_star‖)
    obtain ⟨b, _, hb_sum, hb_le⟩ := convergence_dennis_more_of_summable_error (Nat.succ_pos d)
      hp hf hC₀ hW hW_star hsum_W (a_err := a_err)
      (fun k ↦ mul_nonneg (div_nonneg hlip.nonneg zero_le_two)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (summable_lipschitz_pair_error L hsum_x)
      (fun k ↦ norm_averagedDerivTensor_sub_le_of_lipschitz hf hlip (x k) (x (k + 1)) x_star)
    have hquot_sum : Summable (fun k ↦
        frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
          (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) ^ 2 /
          ‖x (k + 1) - x k‖ ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k ↦ ?_) hb_sum
      have hs_pos : 0 < ‖x (k + 1) - x k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hs k))
      rw [div_le_iff₀' hs_pos]
      exact hb_le k
    refine ⟨hquot_sum, ?_⟩
    have hsq_lim := hquot_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq_lim ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk_lt := hK k hk
    have hq_nn : 0 ≤ frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) /
          ‖x (k + 1) - x k‖ := div_nonneg (frobNorm_nonneg _) (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))] at hk_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq_nn]
    refine (sq_lt_sq₀ hq_nn hε.le).mp ?_
    rwa [div_pow]

/-- **Hölder `(L, α)` generalization of Theorem 5.6 (`work.tex:876–877`)**: assuming
`‖D^p f(z) - D^p f(x_star)‖ ≤ L * ‖z - x_star‖ ^ α` and
`∑ ‖x_k - x_star‖ ^ α < ∞` (`0 ≤ L`, `0 < α`), the generalized Dennis--Moré condition holds. -/
theorem convergence_dennis_more_holder {n p : ℕ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L α : ℝ} (hf : ContDiff ℝ p f)
    (hL : 0 ≤ L) (hα : 0 < α)
    {C₀ : Tensor n p} (hC₀ : IsSymmetric C₀)
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : ∀ k, IsUnit (W k))
    {W_star : Matrix (Fin n) (Fin n) ℝ} (hW_star : IsUnit W_star)
    (hsum_W : Summable (fun k ↦ ‖W k - W_star‖))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hholder : ∀ z, ‖iteratedFDeriv ℝ p f z - iteratedFDeriv ℝ p f x_star‖ ≤ L * ‖z - x_star‖ ^ α)
    (hsum_x : Summable (fun k ↦ ‖x k - x_star‖ ^ α))
    (hs : ∀ k, x (k + 1) - x k ≠ 0) :
    Summable (fun k ↦
      frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) ^ 2 /
        ‖x (k + 1) - x k‖ ^ 2) ∧
    Filter.Tendsto (fun k ↦
      frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) /
        ‖x (k + 1) - x k‖) Filter.atTop (𝓝 0) := by
  cases n with
  | zero => exact absurd (Subsingleton.elim (x 1 - x 0) 0) (hs 0)
  | succ d =>
    let a_err : ℕ → ℝ := fun k ↦ L * (‖x k - x_star‖ ^ α + ‖x (k + 1) - x_star‖ ^ α)
    have hshift : Summable (fun k ↦ ‖x (k + 1) - x_star‖ ^ α) :=
      (summable_nat_add_iff 1).mpr hsum_x
    obtain ⟨b, _, hb_sum, hb_le⟩ := convergence_dennis_more_of_summable_error (Nat.succ_pos d)
      hp hf hC₀ hW hW_star hsum_W (a_err := a_err)
      (fun k ↦ mul_nonneg hL (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)))
      ((hsum_x.add hshift).mul_left L)
      (fun k ↦ norm_averagedDerivTensor_sub_le_of_holder hf hL hα hholder (x k) (x (k + 1)))
    have hquot_sum : Summable (fun k ↦
        frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
          (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) ^ 2 /
          ‖x (k + 1) - x k‖ ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k ↦ ?_) hb_sum
      have hs_pos : 0 < ‖x (k + 1) - x k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hs k))
      rw [div_le_iff₀' hs_pos]
      exact hb_le k
    refine ⟨hquot_sum, ?_⟩
    have hsq_lim := hquot_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq_lim ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk_lt := hK k hk
    have hq_nn : 0 ≤ frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ W x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) /
          ‖x (k + 1) - x k‖ := div_nonneg (frobNorm_nonneg _) (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))] at hk_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq_nn]
    refine (sq_lt_sq₀ hq_nn hε.le).mp ?_
    rwa [div_pow]

/-- **PSB specialization of Theorem 5.6 (`work.tex:884–886`)**:
with `W k = 1`, `∑ ‖x_k - x_star‖ < ∞` and `s_k ≠ 0` suffice for the generalized Dennis--Moré
condition without requiring positive definiteness. -/
theorem convergence_dennis_more_psb {n p : ℕ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiff ℝ p f)
    (hlip : Optimization.HasLipschitzIteratedFDeriv f p L)
    {C₀ : Tensor n p} (hC₀ : IsSymmetric C₀)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hsum_x : Summable (fun k ↦ ‖x k - x_star‖))
    (hs : ∀ k, x (k + 1) - x k ≠ 0) :
    Summable (fun k ↦
      frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ (fun _ ↦ 1) x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) ^ 2 /
        ‖x (k + 1) - x k‖ ^ 2) ∧
    Filter.Tendsto (fun k ↦
      frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p C₀ (fun _ ↦ 1) x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) /
        ‖x (k + 1) - x k‖) Filter.atTop (𝓝 0) :=
  convergence_dennis_more hp hf hlip hC₀ (fun _ ↦ isUnit_one) isUnit_one
    (by simp) hsum_x hs

/-- **Joint non-vacuity witness for the main convergence theorems**: for every positive dimension
`1 ≤ n`, every order `1 ≤ p`, and every limit point `x_star : EuclideanSpace ℝ (Fin n)`, the
smooth quadratic objective `f(y) = ⟪y, y⟫_ℝ`, zero initial tensor `C₀ = 0`, identity weights
`W k = 1`, and iterates `x = cyclicBasisIterates x_star hn` jointly satisfy all hypotheses of
both `convergence_psb_of_uniformlyLinearlyIndependent` and `convergence_dennis_more_psb`, yielding
both full tensor convergence `hosuSeq → D^p f(x_star)` and Dennis--Moré quotient convergence. -/
theorem convergence_psb_cyclicBasis_joint_witness {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (x_star : EuclideanSpace ℝ (Fin n)) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪y, y⟫_ℝ
    let x := cyclicBasisIterates x_star hn
    Filter.Tendsto (hosuSeq f p 0 (fun _ ↦ 1) x) Filter.atTop
      (𝓝 (iteratedFDeriv ℝ p f x_star)) ∧
    Filter.Tendsto (fun k ↦
      frobNorm (applyVec (castOrder (by omega : p = (p - 1) + 1)
        (hosuSeq f p 0 (fun _ ↦ 1) x k - iteratedFDeriv ℝ p f x_star)) (x (k + 1) - x k)) /
        ‖x (k + 1) - x k‖) Filter.atTop (𝓝 0) := by
  intro f x
  have hf : ContDiff ℝ p f := contDiff_id.inner ℝ contDiff_id
  have hfderiv1 : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ f y = (2 : ℝ) • (innerSL ℝ y) := fun y ↦ by
    have hd := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    change HasFDerivAt f _ y at hd
    rw [hd.fderiv]
    ext u
    simp [fderivInnerCLM_apply, real_inner_comm, two_mul]
  have hfderiv2_const : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ f) y = (2 : ℝ) • (innerSL ℝ) := fun y ↦ by
    rw [show fderiv ℝ f = fun z ↦ (2 : ℝ) • (innerSL ℝ z) from funext hfderiv1]
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) • (innerSL ℝ z))
        ((2 : ℝ) • (innerSL ℝ)) y :=
      (innerSL ℝ).hasFDerivAt.const_smul (2 : ℝ)
    exact hd.fderiv
  have hlip : Optimization.HasLipschitzIteratedFDeriv f p 2 := by
    refine ⟨by norm_num, fun y z ↦ ?_⟩
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    cases q with
    | zero =>
      refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg zero_le_two (norm_nonneg _))
        fun u ↦ ?_
      rw [sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
        hfderiv1 y, hfderiv1 z]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Fin.prod_univ_one]
      rw [← mul_sub, ← inner_sub_left, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (y - z) (u 0)) zero_le_two
    | succ q' =>
      cases q' with
      | zero =>
        have heq2 : iteratedFDeriv ℝ 2 f y = iteratedFDeriv ℝ 2 f z := by
          ext u
          rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfderiv2_const y,
            hfderiv2_const z]
        rw [heq2, sub_self, norm_zero]
        positivity
      | succ r =>
        have h2_const : ∃ C₂ : Tensor n 2, iteratedFDeriv ℝ 2 f = fun _ ↦ C₂ := by
          refine ⟨iteratedFDeriv ℝ 2 f 0, funext fun a ↦ ?_⟩
          ext u
          rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfderiv2_const a,
            hfderiv2_const 0]
        obtain ⟨C₂, hC₂⟩ := h2_const
        have hzero : ∀ k : ℕ, ∀ w : EuclideanSpace ℝ (Fin n),
            iteratedFDeriv ℝ (k + 3) f w = 0 := fun k ↦ by
          induction k with
          | zero =>
            intro w
            rw [show (0 + 3 : ℕ) = 2 + 1 from rfl, iteratedFDeriv_succ_eq_comp_left,
              Function.comp_apply, hC₂, fderiv_const_apply]
            simp
          | succ k ih =>
            intro w
            rw [show (k + 1 + 3 : ℕ) = (k + 3) + 1 from rfl, iteratedFDeriv_succ_eq_comp_left,
              Function.comp_apply,
              show iteratedFDeriv ℝ (k + 3) f = fun _ ↦ (0 : Tensor n (k + 3)) from funext ih,
              fderiv_const_apply]
            simp
        rw [hzero r y, hzero r z, sub_self, norm_zero]
        positivity
  have hsum_x : Summable (fun k ↦ ‖x k - x_star‖) :=
    summable_norm_cyclicBasisIterates_sub x_star hn
  have hs : ∀ k, x (k + 1) - x k ≠ 0 := fun k ↦ by
    dsimp only [x]
    rw [cyclicBasisIterates_sub_succ]
    exact cyclicBasisSteps_ne_zero n hn k
  have huli : IsUniformlyLinearlyIndependent (fun k ↦ x (k + 1) - x k) := by
    have hstep : (fun k ↦ x (k + 1) - x k) = cyclicBasisSteps n hn :=
      funext fun k ↦ cyclicBasisIterates_sub_succ x_star hn k
    rw [hstep]
    exact isUniformlyLinearlyIndependent_cyclicBasisSteps n hn
  exact ⟨convergence_psb_of_uniformlyLinearlyIndependent hp hf (isSymmetric_zero n p)
      (tendsto_cyclicBasisIterates x_star hn) huli,
    (convergence_dennis_more_psb hp hf hlip (isSymmetric_zero n p) hsum_x hs).2⟩

end GeneralizedDennisMore

end Papers.arxiv_2301_11678
