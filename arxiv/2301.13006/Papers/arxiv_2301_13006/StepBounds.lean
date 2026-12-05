module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yanxi Chen, Yu Huang, Yuejie Chi,
   H. Vincent Poor, Yuxin Chen, "Fast Computation of Optimal Transport via Entropy-Regularized
   Extragradient Methods", arXiv:2301.13006, https://arxiv.org/abs/2301.13006v2, DOI:
   https://doi.org/10.1137/23m1581443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13006.Identities
public import Papers.arxiv_2301_13006.IterBounds

/-!
# Active-Column and Off-Active-Column Prediction-Error Bounds

Formalization under standard Lean axioms of the active-column and off-active-column
prediction-error estimates of Li, Chen, Huang, Chi, Poor, and Chen, *Fast Computation of Optimal
Transport via Entropy-Regularized Extragradient Methods* (`arXiv:2301.13006`,
`arXiv:2301.13006`):

1. **Active-column prediction-error bound**: `predictionError_activeColSet_le`, splitting the
   bilinear prediction-error sums over `activeColSet` via weighted Young's inequality, 2D `Bool`
   Pinsker (`sq_bool_diff_le_two_mul_sum_mul_log_div`), and the weighted KL-Sedrakyan bound
   (`sum_mul_sq_sum_sub_le`).
2. **Off-active-column prediction-error bound**: `predictionError_off_activeColSet_le`, combining
   `τ₀`-step dual saturation with the `exp (-B)` dual tail estimates (`otMuAdj_neg_le_exp_neg`,
   `otMuMid_neg_le_exp_neg`, `otMu_neg_le_exp_neg`).
3. **Active `Fin 2` witness**: `exists_nontrivial_iterBounds_fin_two`, exercising the discrete
   Pinsker, KL-Sedrakyan, primal step/midpoint bounds (including `otPMid_ge_otP_of_log_card_le`),
   and early-iteration active-set coverage with boundary marginal `r 1 = 0`.

## Main declarations

* `Papers.arxiv_2301_13006.predictionError_activeColSet_le`
* `Papers.arxiv_2301_13006.predictionError_off_activeColSet_le`
* `Papers.arxiv_2301_13006.exists_nontrivial_iterBounds_fin_two`

## Source correspondence

Anchored to `arXiv:2301.13006`:
* `analysis.tex` (, ,
  lines 400–514): `predictionError_activeColSet_le`.
* `analysis_part2.tex` (, lines 284–305):
  `predictionError_off_activeColSet_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Elementwise
open InformationTheory

namespace Papers.arxiv_2301_13006

/-! ### 1. Active-column prediction-error bound -/

section Step2

private lemma mul_le_sq_div_two_mul_add_mul_sq_div_two {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    a * b ≤ a ^ 2 / (2 * w) + w * b ^ 2 / 2 := by
  have hsq : 0 ≤ (a - w * b) ^ 2 / (2 * w) := div_nonneg (sq_nonneg _) (by positivity)
  have heq : a ^ 2 / (2 * w) + w * b ^ 2 / 2 - a * b = (a - w * b) ^ 2 / (2 * w) := by
    field_simp [hw.ne']
    ring
  linarith

private lemma otParamEtaMu_mul_add_inv_le {κ : Type*} {C₁ C₂ C₃ ε : ℝ} {n : ℕ}
    {c : κ → ℝ} {j : κ} (hn_pos : (0 : ℝ) < n) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1) (hε : 0 < ε) (hnε : ε < n) (hcj : 0 ≤ c j) :
    otParamEtaMu C₁ C₂ C₃ n ε c j * (c j + (n : ℝ)⁻¹) ≤
      15 * C₂ * Real.sqrt (otParamB C₁ n ε) / C₃ := by
  have hB : 0 < otParamB C₁ n ε := otParamB_pos hC₁ hε hnε
  have hsqrt_nn : 0 ≤ Real.sqrt (otParamB C₁ n ε) := (Real.sqrt_pos.mpr hB).le
  have hden_pos : 0 < c j + C₃ / n := add_pos_of_nonneg_of_pos hcj (div_pos hC₃ hn_pos)
  have hratio : c j + (n : ℝ)⁻¹ ≤ (c j + C₃ / n) / C₃ := by
    rw [le_div_iff₀ hC₃]
    have hmul : c j * C₃ ≤ c j := mul_le_of_le_one_right hcj hC₃_le
    have hinv : (n : ℝ)⁻¹ * C₃ = C₃ / n := by ring
    linarith
  rw [otParamEtaMu_apply]
  calc (15 * C₂ * Real.sqrt (otParamB C₁ n ε) / (c j + C₃ / n)) * (c j + (n : ℝ)⁻¹)
      ≤ (15 * C₂ * Real.sqrt (otParamB C₁ n ε) / (c j + C₃ / n)) * ((c j + C₃ / n) / C₃) :=
        mul_le_mul_of_nonneg_left hratio (div_nonneg (by positivity) hden_pos.le)
    _ = 15 * C₂ * Real.sqrt (otParamB C₁ n ε) / C₃ := by
        field_simp [hden_pos.ne', hC₃.ne']

private lemma sum_mul_etaMu_sq_sum_sub_invEtaP_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ ε A : ℝ} {n : ℕ}
    {p q : ι → κ → ℝ} {J : Finset κ}
    (hn_pos : (0 : ℝ) < n) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hε : 0 < ε) (hnε : ε < n) (hr_nn : ∀ i, 0 ≤ r i) (hc_nn : ∀ j, 0 ≤ c j)
    (hp_pos : ∀ i k, 0 < p i k) (hp_sum : ∀ i, ∑ k, p i k = 1)
    (hq_pos : ∀ i k, 0 < q i k) (hq_sum : ∀ i, ∑ k, q i k = 1) (hA : 0 ≤ A)
    (hp_col : ∀ j ∈ J, ∑ i, r i * p i j ≤ A * (c j + (n : ℝ)⁻¹))
    (hq_col : ∀ j ∈ J, ∑ i, r i * q i j ≤ 5 * Real.exp 1 * (c j + (n : ℝ)⁻¹)) :
    ∑ j ∈ J, otParamEtaMu C₁ C₂ C₃ n ε c j * (∑ i, r i * (p i j - q i j)) ^ 2 ≤
      (2 / 3 * (2 * A + 5 * Real.exp 1) * (15 * C₂ ^ 2 / C₃)) *
        ∑ i, otParamInvEtaP C₁ C₂ n ε r i * discreteKLDiv (q i) (p i) := by
  have hB : 0 < otParamB C₁ n ε := otParamB_pos hC₁ hε hnε
  have hsqrt_pos : 0 < Real.sqrt (otParamB C₁ n ε) := Real.sqrt_pos.mpr hB
  let M : ℝ := (2 * A + 5 * Real.exp 1) * (15 * C₂ * Real.sqrt (otParamB C₁ n ε) / C₃)
  have hM0 : 0 ≤ M :=
    mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hsqrt_pos.le) hC₃.le)
  have hημ_nn : ∀ j ∈ J, 0 ≤ otParamEtaMu C₁ C₂ C₃ n ε c j := fun j _ ↦
    (otParamEtaMu_pos hC₁ hC₂ hC₃ hε hnε (hc_nn j)).le
  have hM_bound : ∀ j ∈ J,
      otParamEtaMu C₁ C₂ C₃ n ε c j * (2 * ∑ i, r i * p i j + ∑ i, r i * q i j) ≤ M :=
    fun j hj ↦ by
      have hcol : 2 * ∑ i, r i * p i j + ∑ i, r i * q i j ≤
          (2 * A + 5 * Real.exp 1) * (c j + (n : ℝ)⁻¹) := by
        linarith [hp_col j hj, hq_col j hj]
      have h1 := mul_le_mul_of_nonneg_left hcol (hημ_nn j hj)
      have h2 := otParamEtaMu_mul_add_inv_le hn_pos hC₁ hC₂ hC₃ hC₃_le hε hnε (hc_nn j)
      have h3 : (2 * A + 5 * Real.exp 1) *
          (otParamEtaMu C₁ C₂ C₃ n ε c j * (c j + (n : ℝ)⁻¹)) ≤ M := by
        simpa only [M] using
          mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * A + 5 * Real.exp 1)
      linarith
  have hsed := sum_mul_sq_sum_sub_le hr_nn hp_pos hp_sum (fun i k ↦ (hq_pos i k).le) hq_sum
    hημ_nn hM0 hM_bound
  have hr_inv : ∑ i, r i * ∑ k, q i k * Real.log (q i k / p i k) =
      otParamEtaPR C₁ C₂ n ε *
        ∑ i, otParamInvEtaP C₁ C₂ n ε r i * discreteKLDiv (q i) (p i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← discreteKLDiv_eq_sum, ← otParamInvEtaP_mul_otParamEtaPR r i hC₁ hC₂.ne' hε hnε]
    ring
  rw [hr_inv] at hsed
  have hcoeff : 2 * M * otParamEtaPR C₁ C₂ n ε / 3 =
      2 / 3 * (2 * A + 5 * Real.exp 1) * (15 * C₂ ^ 2 / C₃) := by
    dsimp only [M]
    rw [otParamEtaPR_def]
    field_simp [hC₃.ne', hsqrt_pos.ne']
  have h1 : ∑ j ∈ J, otParamEtaMu C₁ C₂ C₃ n ε c j * (∑ i, r i * (p i j - q i j)) ^ 2 ≤
      (2 * M * otParamEtaPR C₁ C₂ n ε / 3) *
        ∑ i, otParamInvEtaP C₁ C₂ n ε r i * discreteKLDiv (q i) (p i) := by
    linarith
  exact h1.trans_eq (by rw [hcoeff])

private lemma sum_bool_discreteKL_sq_div_two_mul_le {κ : Type*} [Fintype κ] {ημ : κ → ℝ}
    {μ₁ μ₂ : κ → Bool → ℝ} {J : Finset κ} (hημ : ∀ j, 0 < ημ j)
    (hμ₁ : ∀ j, ProbabilityTheory.IsProbDist (μ₁ j))
    (hμ₂ : ∀ j, ProbabilityTheory.IsProbDist (μ₂ j))
    (hμ₂_pos : ∀ j b, 0 < μ₂ j b) :
    ∑ j ∈ J, (μ₁ j true - μ₁ j false - μ₂ j true + μ₂ j false) ^ 2 / (2 * ημ j) ≤
      ∑ j, (ημ j)⁻¹ * discreteKLDiv (μ₁ j) (μ₂ j) := by
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun j ↦
    mul_nonneg (inv_nonneg.mpr (hημ j).le) (discreteKLDiv_nonneg (hμ₁ j).nonneg (hμ₂ j).nonneg
      (hμ₁ j).sum_eq_one (hμ₂ j).sum_eq_one (fun b hb ↦ absurd hb (hμ₂_pos j b).ne')))
  have hpin := sq_bool_diff_le_two_mul_sum_mul_log_div (hμ₁ j) (hμ₂ j)
    (fun b hb ↦ absurd hb (hμ₂_pos j b).ne')
  rw [← discreteKLDiv_eq_sum] at hpin
  calc (μ₁ j true - μ₁ j false - μ₂ j true + μ₂ j false) ^ 2 / (2 * ημ j)
      ≤ (2 * discreteKLDiv (μ₁ j) (μ₂ j)) / (2 * ημ j) :=
        div_le_div_of_nonneg_right hpin (mul_pos zero_lt_two (hημ j)).le
    _ = (ημ j)⁻¹ * discreteKLDiv (μ₁ j) (μ₂ j) := by field_simp [(hημ j).ne']

private lemma sum_invEtaP_mul_discreteKL_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {invEtaP : ι → ℝ} {p q : ι → κ → ℝ} (hinv : ∀ i, 0 ≤ invEtaP i)
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i))
    (hq : ∀ i, ProbabilityTheory.IsProbDist (q i)) (hq_pos : ∀ i k, 0 < q i k) :
    0 ≤ ∑ i, invEtaP i * discreteKLDiv (p i) (q i) :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hinv i) (discreteKLDiv_nonneg (hp i).nonneg
    (hq i).nonneg (hp i).sum_eq_one (hq i).sum_eq_one (fun k hk ↦ absurd hk (hq_pos i k).ne'))

/-- **Active-column prediction-error bound**:
on the active column set `J = {j | j ∈ activeColSet ... t}`, the two prediction-error sums are
bounded above by
`(1 - η) * genKL ... (pMid, μMid) (pPrev, μAdj) + genKL ... (pNext, μNext) (pMid, μMid)`. -/
theorem predictionError_activeColSet_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ ε : ℝ} {n : ℕ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hW : ‖W‖ ≤ 1) (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1) (hc_nn : ∀ j, 0 ≤ c j)
    (hη_le : otParamEta C₁ C₂ n ε ≤ 1 / 2)
    (hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1))
    (hS_log2 : 3 * otParamEtaPR C₁ C₂ n ε + otParamEta C₁ C₂ n ε * otParamB C₁ n ε ≤
      Real.log 2)
    (hB_exp : 2 * Real.exp (-otParamB C₁ n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹)
    (t : ℕ) :
    (let B := otParamB C₁ n ε
    let η := otParamEta C₁ C₂ n ε
    let ημ := otParamEtaMu C₁ C₂ C₃ n ε c
    let ηPR := otParamEtaPR C₁ C₂ n ε
    let invEtaP := otParamInvEtaP C₁ C₂ n ε r
    let J : Finset κ := by
      classical exact Finset.univ.filter (· ∈ activeColSet W r c B η ημ ηPR t)
    (∑ j ∈ J, (otMuMid W r c B η ημ ηPR (t + 1) j true -
        otMuMid W r c B η ημ ηPR (t + 1) j false -
        otMu W r c B η ημ ηPR (t + 1) j true +
        otMu W r c B η ημ ηPR (t + 1) j false) *
      ∑ i, r i * (otP W r c B η ημ ηPR t i j - otPMid W r c B η ημ ηPR (t + 1) i j)) +
    (∑ j ∈ J, (otMuMid W r c B η ημ ηPR (t + 1) j true -
        otMuMid W r c B η ημ ηPR (t + 1) j false -
        otMuAdj W r c B η ημ ηPR t j true +
        otMuAdj W r c B η ημ ηPR t j false) *
      ∑ i, r i * (otPMid W r c B η ημ ηPR (t + 1) i j - otP W r c B η ημ ηPR (t + 1) i j)) ≤
      (1 - η) * genKL invEtaP ημ
        (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1))
        (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t) +
      genKL invEtaP ημ
        (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1))
        (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1))) := by
  classical
  intro B η ημ ηPR invEtaP J
  have hκ_ne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hnε : ε < n := hε1.trans_le (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hn)
  have hn_pos : (0 : ℝ) < n := hε0.trans hnε
  have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ hn hε0 hnε
  have hη1 : η ≤ 1 := hη_le.trans (by norm_num)
  have h1mη : 0 < 1 - η := by linarith
  have hηPR_pos : 0 < ηPR := otParamEtaPR_pos hC₁ hC₂ hε0 hnε
  have hημ_pos : ∀ j, 0 < ημ j := fun j ↦ otParamEtaMu_pos hC₁ hC₂ hC₃ hε0 hnε (hc_nn j)
  have hB_exp' : 2 * Real.exp (-B) ≤ Real.exp 1 * (Fintype.card κ : ℝ)⁻¹ := hκ ▸ hB_exp
  let pPrev := otP W r c B η ημ ηPR t
  let pMid := otPMid W r c B η ημ ηPR (t + 1)
  let pNext := otP W r c B η ημ ηPR (t + 1)
  let μAdj := otMuAdj W r c B η ημ ηPR t
  let μMid := otMuMid W r c B η ημ ηPR (t + 1)
  let μNext := otMu W r c B η ημ ηPR (t + 1)
  let a₁ : κ → ℝ := fun j ↦ μMid j true - μMid j false - μNext j true + μNext j false
  let b₁ : κ → ℝ := fun j ↦ ∑ i, r i * (pPrev i j - pMid i j)
  let a₂ : κ → ℝ := fun j ↦ μMid j true - μMid j false - μAdj j true + μAdj j false
  let b₂ : κ → ℝ := fun j ↦ ∑ i, r i * (pMid i j - pNext i j)
  have hJ_mem : ∀ j ∈ J, j ∈ activeColSet W r c B η ημ ηPR t := fun j hj ↦
    (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (· ∈ activeColSet W r c B η ημ ηPR t)
      from hj)).2
  have hp_prev_col : ∀ j ∈ J, ∑ i, r i * pPrev i j ≤ 2 * Real.exp 1 * (c j + (n : ℝ)⁻¹) :=
    fun j hj ↦ by
      have hlt := (mem_activeColSet_iff W r c B η ημ ηPR t j).mp (hJ_mem j hj)
      rw [hκ] at hlt; exact hlt.le
  have hp_mid_col : ∀ j ∈ J, ∑ i, r i * pMid i j ≤ 5 * Real.exp 1 * (c j + (n : ℝ)⁻¹) :=
    fun j hj ↦ by
      have hlt := sum_mul_otPMid_lt_of_mem_activeColSet hW hη_pos.le hη1 hηPR_pos.le
        hr_nn hr_sum hS_log2 hB_exp' (hc_nn j) (hJ_mem j hj)
      rw [hκ] at hlt; exact hlt.le
  have hp_next_col : ∀ j ∈ J, ∑ i, r i * pNext i j ≤ 5 * Real.exp 1 * (c j + (n : ℝ)⁻¹) :=
    fun j hj ↦ by
      have hlt := sum_mul_otP_lt_of_mem_activeColSet hW hη_pos.le hη1 hηPR_pos.le
        hr_nn hr_sum hS_log2 hB_exp' (hc_nn j) (hJ_mem j hj)
      rw [hκ] at hlt; exact hlt.le
  have hsplit1 : ∑ j ∈ J, a₁ j * b₁ j ≤
      (∑ j ∈ J, a₁ j ^ 2 / (2 * ημ j)) + (1 / 2 : ℝ) * ∑ j ∈ J, ημ j * b₁ j ^ 2 := by
    calc ∑ j ∈ J, a₁ j * b₁ j
        ≤ ∑ j ∈ J, (a₁ j ^ 2 / (2 * ημ j) + ημ j * b₁ j ^ 2 / 2) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_sq_div_two_mul_add_mul_sq_div_two (hημ_pos j) _ _
      _ = (∑ j ∈ J, a₁ j ^ 2 / (2 * ημ j)) + (1 / 2 : ℝ) * ∑ j ∈ J, ημ j * b₁ j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have ha₁_kl : ∑ j ∈ J, a₁ j ^ 2 / (2 * ημ j) ≤
      ∑ j, (ημ j)⁻¹ * discreteKLDiv (μNext j) (μMid j) := by
    have hsq : ∀ j, a₁ j ^ 2 = (μNext j true - μNext j false - μMid j true + μMid j false) ^ 2 :=
      fun j ↦ by dsimp only [a₁]; ring
    simp_rw [hsq]
    exact sum_bool_discreteKL_sq_div_two_mul_le hημ_pos (isProbDist_otMu W r c B η ημ ηPR (t + 1))
      (isProbDist_otMuMid W r c B η ημ ηPR (t + 1)) (otMuMid_pos W r c B η ημ ηPR (t + 1))
  have hb₁_kl : (1 / 2 : ℝ) * ∑ j ∈ J, ημ j * b₁ j ^ 2 ≤
      (1 - η) * ∑ i, invEtaP i * discreteKLDiv (pMid i) (pPrev i) := by
    have hsed := sum_mul_etaMu_sq_sum_sub_invEtaP_le hn_pos hC₁ hC₂ hC₃ hC₃_le hε0 hnε hr_nn
      hc_nn (otP_pos W r c B η ημ ηPR t)
      (fun i ↦ (isProbDist_otP W r c B η ημ ηPR t i).sum_eq_one)
      (otPMid_pos W r c B η ημ ηPR (t + 1))
      (fun i ↦ (isProbDist_otPMid W r c B η ημ ηPR (t + 1) i).sum_eq_one)
      (by positivity) hp_prev_col hp_mid_col
    have hkl_nn := sum_invEtaP_mul_discreteKL_nonneg
      (fun i ↦ otParamInvEtaP_nonneg (C₁ := C₁) (n := n) (ε := ε) hC₂.le (hr_nn i))
      (isProbDist_otPMid W r c B η ημ ηPR (t + 1))
      (isProbDist_otP W r c B η ημ ηPR t) (otP_pos W r c B η ημ ηPR t)
    have hcoeff : (1 / 2 : ℝ) * (2 / 3 * (2 * (2 * Real.exp 1) + 5 * Real.exp 1) *
        (15 * C₂ ^ 2 / C₃)) ≤ 1 - η := by
      have h1 : 3 * Real.exp 1 * (15 * C₂ ^ 2 / C₃) ≤ 3 / 40 :=
        (mul_le_mul_of_nonneg_left hC_eta (by positivity)).trans_eq
          (by field_simp [(Real.exp_pos 1).ne'])
      linarith
    calc (1 / 2 : ℝ) * ∑ j ∈ J, ημ j * b₁ j ^ 2
        ≤ (1 / 2 : ℝ) * ((2 / 3 * (2 * (2 * Real.exp 1) + 5 * Real.exp 1) *
            (15 * C₂ ^ 2 / C₃)) * ∑ i, invEtaP i * discreteKLDiv (pMid i) (pPrev i)) :=
          mul_le_mul_of_nonneg_left hsed (by norm_num)
      _ = ((1 / 2 : ℝ) * (2 / 3 * (2 * (2 * Real.exp 1) + 5 * Real.exp 1) *
            (15 * C₂ ^ 2 / C₃))) * ∑ i, invEtaP i * discreteKLDiv (pMid i) (pPrev i) := by ring
      _ ≤ (1 - η) * ∑ i, invEtaP i * discreteKLDiv (pMid i) (pPrev i) :=
          mul_le_mul_of_nonneg_right hcoeff hkl_nn
  have hsplit2 : ∑ j ∈ J, a₂ j * b₂ j ≤
      ((1 - η) * ∑ j ∈ J, a₂ j ^ 2 / (2 * ημ j)) +
        (1 / (2 * (1 - η))) * ∑ j ∈ J, ημ j * b₂ j ^ 2 := by
    calc ∑ j ∈ J, a₂ j * b₂ j
        ≤ ∑ j ∈ J, (a₂ j ^ 2 / (2 * (ημ j / (1 - η))) + (ημ j / (1 - η)) * b₂ j ^ 2 / 2) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_sq_div_two_mul_add_mul_sq_div_two (div_pos (hημ_pos j) h1mη) _ _
      _ = ((1 - η) * ∑ j ∈ J, a₂ j ^ 2 / (2 * ημ j)) +
            (1 / (2 * (1 - η))) * ∑ j ∈ J, ημ j * b₂ j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          · field_simp [h1mη.ne', (hημ_pos j).ne']
          · field_simp [h1mη.ne']
  have ha₂_kl : (1 - η) * ∑ j ∈ J, a₂ j ^ 2 / (2 * ημ j) ≤
      (1 - η) * ∑ j, (ημ j)⁻¹ * discreteKLDiv (μMid j) (μAdj j) :=
    mul_le_mul_of_nonneg_left (sum_bool_discreteKL_sq_div_two_mul_le hημ_pos
      (isProbDist_otMuMid W r c B η ημ ηPR (t + 1)) (isProbDist_otMuAdj W r c B η ημ ηPR t)
      (otMuAdj_pos W r c B η ημ ηPR t)) h1mη.le
  have hb₂_kl : (1 / (2 * (1 - η))) * ∑ j ∈ J, ημ j * b₂ j ^ 2 ≤
      ∑ i, invEtaP i * discreteKLDiv (pNext i) (pMid i) := by
    have hsed := sum_mul_etaMu_sq_sum_sub_invEtaP_le hn_pos hC₁ hC₂ hC₃ hC₃_le hε0 hnε hr_nn
      hc_nn (otPMid_pos W r c B η ημ ηPR (t + 1))
      (fun i ↦ (isProbDist_otPMid W r c B η ημ ηPR (t + 1) i).sum_eq_one)
      (otP_pos W r c B η ημ ηPR (t + 1))
      (fun i ↦ (isProbDist_otP W r c B η ημ ηPR (t + 1) i).sum_eq_one)
      (by positivity) hp_mid_col hp_next_col
    have hkl_nn := sum_invEtaP_mul_discreteKL_nonneg
      (fun i ↦ otParamInvEtaP_nonneg (C₁ := C₁) (n := n) (ε := ε) hC₂.le (hr_nn i))
      (isProbDist_otP W r c B η ημ ηPR (t + 1))
      (isProbDist_otPMid W r c B η ημ ηPR (t + 1)) (otPMid_pos W r c B η ημ ηPR (t + 1))
    have hhalf : 1 / (2 * (1 - η)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hcoeff : 2 / 3 * (2 * (5 * Real.exp 1) + 5 * Real.exp 1) * (15 * C₂ ^ 2 / C₃) ≤ 1 := by
      have h1 : 10 * Real.exp 1 * (15 * C₂ ^ 2 / C₃) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hC_eta (by positivity)).trans_eq
          (by field_simp [(Real.exp_pos 1).ne']; norm_num)
      linarith
    calc (1 / (2 * (1 - η))) * ∑ j ∈ J, ημ j * b₂ j ^ 2
        ≤ 1 * ∑ j ∈ J, ημ j * b₂ j ^ 2 :=
          mul_le_mul_of_nonneg_right hhalf
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hημ_pos j).le (sq_nonneg _))
      _ ≤ (2 / 3 * (2 * (5 * Real.exp 1) + 5 * Real.exp 1) * (15 * C₂ ^ 2 / C₃)) *
            ∑ i, invEtaP i * discreteKLDiv (pNext i) (pMid i) := by rw [one_mul]; exact hsed
      _ ≤ 1 * ∑ i, invEtaP i * discreteKLDiv (pNext i) (pMid i) :=
          mul_le_mul_of_nonneg_right hcoeff hkl_nn
      _ = ∑ i, invEtaP i * discreteKLDiv (pNext i) (pMid i) := one_mul _
  have hgen1 : (1 - η) * genKL invEtaP ημ pMid μMid pPrev μAdj =
      (1 - η) * ∑ i, invEtaP i * discreteKLDiv (pMid i) (pPrev i) +
        (1 - η) * ∑ j, (ημ j)⁻¹ * discreteKLDiv (μMid j) (μAdj j) := by
    rw [genKL_apply]; ring
  have hgen2 : genKL invEtaP ημ pNext μNext pMid μMid =
      (∑ i, invEtaP i * discreteKLDiv (pNext i) (pMid i)) +
        ∑ j, (ημ j)⁻¹ * discreteKLDiv (μNext j) (μMid j) :=
    genKL_apply invEtaP ημ pNext μNext pMid μMid
  change (∑ j ∈ J, a₁ j * b₁ j) + (∑ j ∈ J, a₂ j * b₂ j) ≤
    (1 - η) * genKL invEtaP ημ pMid μMid pPrev μAdj + genKL invEtaP ημ pNext μNext pMid μMid
  linarith

end Step2

/-! ### 2. Off-active-column prediction-error bound -/

section Step3

private lemma abs_bool_diff_pair_le {q₁ q₂ : Bool → ℝ} {E : ℝ}
    (hq₁ : ProbabilityTheory.IsProbDist q₁) (hq₂ : ProbabilityTheory.IsProbDist q₂)
    (hle₁ : q₁ false ≤ E) (hle₂ : q₂ false ≤ E) :
    |q₁ true - q₁ false - q₂ true + q₂ false| ≤ 2 * E := by
  have hs₁ : q₁ true + q₁ false = 1 := by simpa [Fintype.sum_bool] using hq₁.sum_eq_one
  have hs₂ : q₂ true + q₂ false = 1 := by simpa [Fintype.sum_bool] using hq₂.sum_eq_one
  have heq : q₁ true - q₁ false - q₂ true + q₂ false = 2 * (q₂ false - q₁ false) := by linarith
  have hdiff : |q₂ false - q₁ false| ≤ E :=
    abs_le.mpr ⟨by linarith [hq₂.nonneg false], by linarith [hq₁.nonneg false]⟩
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma abs_sum_mul_sub_le_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {p₁ p₂ : ι → κ → ℝ} (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1)
    (hp₁ : ∀ i, ProbabilityTheory.IsProbDist (p₁ i))
    (hp₂ : ∀ i, ProbabilityTheory.IsProbDist (p₂ i)) (j : κ) :
    |∑ i, r i * (p₁ i j - p₂ i j)| ≤ 1 := by
  have htri : |∑ i, r i * (p₁ i j - p₂ i j)| ≤ ∑ i, r i * |p₁ i j - p₂ i j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hr_nn i)]
  have hterm : ∀ i, r i * |p₁ i j - p₂ i j| ≤ r i := fun i ↦ by
    have h1 := (hp₁ i).nonneg j
    have h1' := (hp₁ i).le_one j
    have h2 := (hp₂ i).nonneg j
    have h2' := (hp₂ i).le_one j
    have habs : |p₁ i j - p₂ i j| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa using mul_le_mul_of_nonneg_left habs (hr_nn i)
  exact htri.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq hr_sum)

private lemma mul_le_two_mul_of_abs_le {a b E : ℝ} (hE : 0 ≤ E) (ha : |a| ≤ 2 * E) (hb : |b| ≤ 1) :
    a * b ≤ 2 * E :=
  (le_abs_self _).trans
    ((abs_mul a b).symm ▸ (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq (mul_one _))

/-- **Off-active-column prediction-error bound**: on `Jc = {j | j ∉ activeColSet ... t}`,
the prediction-error sums are bounded by `8 * (n : ℝ) * Real.exp (-B)`. -/
theorem predictionError_off_activeColSet_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ ε : ℝ} {n : ℕ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hW : ‖W‖ ≤ 1) (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1) (hc_nn : ∀ j, 0 ≤ c j)
    (hη_le : otParamEta C₁ C₂ n ε ≤ 1 / 2)
    (hMadj : (1 + (n : ℝ) * Real.exp (-otParamB C₁ n ε)) *
      Real.exp (3 * otParamEtaPR C₁ C₂ n ε + otParamEta C₁ C₂ n ε * otParamB C₁ n ε) ≤
      Real.exp (1 / 2))
    (hgeom : Real.exp (-otParamB C₁ n ε) /
      (1 - Real.exp (-(3 * otParamEtaPR C₁ C₂ n ε + otParamEta C₁ C₂ n ε * otParamB C₁ n ε))) ≤
      (2 : ℝ)⁻¹ * (n : ℝ)⁻¹)
    (hΔ_nn : 0 ≤ 30 * C₂ * Real.sqrt (otParamB C₁ n ε) -
      otParamEta C₁ C₂ n ε * otParamB C₁ n ε)
    (hτ₀Δ : 2 * otParamB C₁ n ε ≤
      (Nat.floor (1 / (4 * (3 * otParamEtaPR C₁ C₂ n ε +
        otParamEta C₁ C₂ n ε * otParamB C₁ n ε))) : ℝ) *
        (30 * C₂ * Real.sqrt (otParamB C₁ n ε) - otParamEta C₁ C₂ n ε * otParamB C₁ n ε))
    (t : ℕ) :
    (let B := otParamB C₁ n ε
    let η := otParamEta C₁ C₂ n ε
    let ημ := otParamEtaMu C₁ C₂ C₃ n ε c
    let ηPR := otParamEtaPR C₁ C₂ n ε
    let Jc : Finset κ := by
      classical exact Finset.univ.filter (· ∉ activeColSet W r c B η ημ ηPR t)
    (∑ j ∈ Jc, (otMuMid W r c B η ημ ηPR (t + 1) j true -
        otMuMid W r c B η ημ ηPR (t + 1) j false -
        otMu W r c B η ημ ηPR (t + 1) j true +
        otMu W r c B η ημ ηPR (t + 1) j false) *
      ∑ i, r i * (otP W r c B η ημ ηPR t i j - otPMid W r c B η ημ ηPR (t + 1) i j)) +
    (∑ j ∈ Jc, (otMuMid W r c B η ημ ηPR (t + 1) j true -
        otMuMid W r c B η ημ ηPR (t + 1) j false -
        otMuAdj W r c B η ημ ηPR t j true +
        otMuAdj W r c B η ημ ηPR t j false) *
      ∑ i, r i * (otPMid W r c B η ημ ηPR (t + 1) i j - otP W r c B η ημ ηPR (t + 1) i j)) ≤
      8 * (n : ℝ) * Real.exp (-B)) := by
  classical
  intro B η ημ ηPR Jc
  let S : ℝ := 3 * ηPR + η * B
  let Δ : ℝ := 30 * C₂ * Real.sqrt B - η * B
  let τ₀ : ℕ := Nat.floor (1 / (4 * S))
  have hκ_ne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hnε : ε < n := hε1.trans_le (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hn)
  have hn_pos : (0 : ℝ) < n := hε0.trans hnε
  have hB : 0 < B := otParamB_pos hC₁ hε0 hnε
  have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ hn hε0 hnε
  have hη1 : η ≤ 1 := hη_le.trans (by norm_num)
  have hηPR_pos : 0 < ηPR := otParamEtaPR_pos hC₁ hC₂ hε0 hnε
  have hS_pos : 0 < S := by positivity
  have hτ₀S : (τ₀ : ℝ) * S ≤ 1 / 2 := by
    have hfl : (τ₀ : ℝ) ≤ 1 / (4 * S) := Nat.floor_le (div_nonneg zero_le_one (by positivity))
    calc (τ₀ : ℝ) * S ≤ (1 / (4 * S)) * S := mul_le_mul_of_nonneg_right hfl hS_pos.le
      _ = 1 / 4 := by field_simp [hS_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hMadj' : (1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp S ≤ Real.exp (1 / 2) :=
    hκ ▸ hMadj
  have hgeom' : Real.exp (-B) / (1 - Real.exp (-S)) ≤ (2 : ℝ)⁻¹ * (Fintype.card κ : ℝ)⁻¹ :=
    hκ ▸ hgeom
  have hterm : ∀ j ∈ Jc,
      (otMuMid W r c B η ημ ηPR (t + 1) j true - otMuMid W r c B η ημ ηPR (t + 1) j false -
          otMu W r c B η ημ ηPR (t + 1) j true + otMu W r c B η ημ ηPR (t + 1) j false) *
        (∑ i, r i * (otP W r c B η ημ ηPR t i j - otPMid W r c B η ημ ηPR (t + 1) i j)) +
      (otMuMid W r c B η ημ ηPR (t + 1) j true - otMuMid W r c B η ημ ηPR (t + 1) j false -
          otMuAdj W r c B η ημ ηPR t j true + otMuAdj W r c B η ημ ηPR t j false) *
        (∑ i, r i * (otPMid W r c B η ημ ηPR (t + 1) i j - otP W r c B η ημ ηPR (t + 1) i j)) ≤
      4 * Real.exp (-B) := by
    intro j hj
    have hj_not : j ∉ activeColSet W r c B η ημ ηPR t :=
      (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (· ∉ activeColSet W r c B η ημ ηPR t)
        from hj)).2
    have hημ_pos : 0 < ημ j := otParamEtaMu_pos hC₁ hC₂ hC₃ hε0 hnε (hc_nn j)
    have hΔ : Δ ≤ 2 * ημ j * (c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹) - η * B := by
      have hden_pos : 0 < c j + C₃ / n := add_pos_of_nonneg_of_pos (hc_nn j) (div_pos hC₃ hn_pos)
      have hnum : c j + C₃ / n ≤ c j + (3 / 2 : ℝ) * (n : ℝ)⁻¹ := by
        have h1 : C₃ / n ≤ (3 / 2 : ℝ) * (n : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hn_pos.le)
        linarith
      have h30 : 30 * C₂ * Real.sqrt B ≤
          2 * ημ j * (c j + (3 / 2 : ℝ) * (Fintype.card κ : ℝ)⁻¹) := by
        rw [hκ, show ημ j = 15 * C₂ * Real.sqrt B / (c j + C₃ / n) from
          otParamEtaMu_apply C₁ C₂ C₃ n ε c j]
        have heq : 2 * (15 * C₂ * Real.sqrt B / (c j + C₃ / n)) *
              (c j + (3 / 2 : ℝ) * (n : ℝ)⁻¹) =
            (30 * C₂ * Real.sqrt B) * ((c j + (3 / 2 : ℝ) * (n : ℝ)⁻¹) / (c j + C₃ / n)) := by
          ring
        rw [heq]
        exact le_mul_of_one_le_right (by positivity) ((one_le_div hden_pos).mpr hnum)
      dsimp only [Δ]; linarith
    have hadj_le := otMuAdj_neg_le_exp_neg hW hB.le hη_pos.le hη1 hηPR_pos.le hS_pos
      hr_nn hr_sum hMadj' hgeom' hτ₀S (hc_nn j) hημ_pos.le hΔ_nn hτ₀Δ hΔ hj_not
    have hmid_le := otMuMid_neg_le_exp_neg hW hB.le hη_pos.le hη1 hηPR_pos.le hS_pos
      hr_nn hr_sum hMadj' hgeom' hτ₀S (hc_nn j) hημ_pos.le hΔ_nn hτ₀Δ hΔ hj_not
    have hnext_le := otMu_neg_le_exp_neg hW hB.le hη_pos.le hη1 hηPR_pos.le hS_pos
      hr_nn hr_sum hMadj' hgeom' hτ₀S (hc_nn j) hημ_pos.le hΔ_nn hτ₀Δ hΔ hj_not
    have hprod1 := mul_le_two_mul_of_abs_le (Real.exp_pos (-B)).le
      (abs_bool_diff_pair_le (isProbDist_otMuMid W r c B η ημ ηPR (t + 1) j)
        (isProbDist_otMu W r c B η ημ ηPR (t + 1) j) hmid_le hnext_le)
      (abs_sum_mul_sub_le_one hr_nn hr_sum (isProbDist_otP W r c B η ημ ηPR t)
        (isProbDist_otPMid W r c B η ημ ηPR (t + 1)) j)
    have hprod2 := mul_le_two_mul_of_abs_le (Real.exp_pos (-B)).le
      (abs_bool_diff_pair_le (isProbDist_otMuMid W r c B η ημ ηPR (t + 1) j)
        (isProbDist_otMuAdj W r c B η ημ ηPR t j) hmid_le hadj_le)
      (abs_sum_mul_sub_le_one hr_nn hr_sum (isProbDist_otPMid W r c B η ημ ηPR (t + 1))
        (isProbDist_otP W r c B η ημ ηPR (t + 1)) j)
    linarith
  have hcard : (Jc.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ Jc).trans_eq hκ
  have hbound : ∑ _j ∈ Jc, (4 * Real.exp (-B)) ≤ 8 * (n : ℝ) * Real.exp (-B) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hexp_nn : 0 ≤ Real.exp (-B) := (Real.exp_pos _).le
    calc (Jc.card : ℝ) * (4 * Real.exp (-B)) ≤ (n : ℝ) * (4 * Real.exp (-B)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 8 * (n : ℝ) * Real.exp (-B) := by nlinarith [hn_pos, hexp_nn]
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum hterm).trans hbound

end Step3

/-! ### 3. Active `Fin 2` witness -/

section Witnesses

/-- Active nontrivial `Fin 2` witness with boundary marginal `r 1 = 0`, exercising
`l1NormVec_sq_le_two_mul_sum_mul_log_div`, `sq_bool_diff_le_two_mul_sum_mul_log_div`,
`three_mul_sq_sum_sub_le_sum_mul_kl`, `otP_le`, `otPMid_ge_otP_of_log_card_le`,
`otPMid_ge_otP`, and `eq_activeColSet_of_mul_le_one`. -/
theorem exists_nontrivial_iterBounds_fin_two :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : Nontrivial ι) (_ : Nontrivial κ)
      (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ),
      ‖W‖ ≤ 1 ∧ ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
      (∃ i, r i = 0) ∧ Real.log (Fintype.card κ) ≤ B ∧ 0 < B ∧ 0 < η ∧ η ≤ 1 ∧ 0 < ηPR ∧
      (∀ i₀, GameTheory.l1NormVec (otP W r c B η ημ ηPR 1 i₀ - otP W r c B η ημ ηPR 0 i₀) ^ 2 ≤
        2 * ∑ j, otP W r c B η ημ ηPR 1 i₀ j *
          Real.log (otP W r c B η ημ ηPR 1 i₀ j / otP W r c B η ημ ηPR 0 i₀ j)) ∧
      (∀ j₀, (otMu W r c B η ημ ηPR 1 j₀ true - otMu W r c B η ημ ηPR 1 j₀ false -
          otMuMid W r c B η ημ ηPR 1 j₀ true + otMuMid W r c B η ημ ηPR 1 j₀ false) ^ 2 ≤
        2 * ∑ b : Bool, otMu W r c B η ημ ηPR 1 j₀ b *
          Real.log (otMu W r c B η ημ ηPR 1 j₀ b / otMuMid W r c B η ημ ηPR 1 j₀ b)) ∧
      (∀ j₀, 3 * (∑ i, r i * (otP W r c B η ημ ηPR 0 i j₀ -
          otPMid W r c B η ημ ηPR 1 i j₀)) ^ 2 ≤
        (4 * ∑ i, r i * otP W r c B η ημ ηPR 0 i j₀ +
            2 * ∑ i, r i * otPMid W r c B η ημ ηPR 1 i j₀) *
          ∑ i, r i * ∑ k, otPMid W r c B η ημ ηPR 1 i k *
            Real.log (otPMid W r c B η ημ ηPR 1 i k / otP W r c B η ημ ηPR 0 i k)) ∧
      (∀ i₀ j₀, otP W r c B η ημ ηPR 1 i₀ j₀ ≤
        (otP W r c B η ημ ηPR 0 i₀ j₀ + Real.exp (-B)) * Real.exp (3 * ηPR + η * B)) ∧
      (∀ i₀ j₀, ((1 + Real.exp (-B)) * Real.exp (3 * ηPR + η * B))⁻¹ *
          otP W r c B η ημ ηPR 0 i₀ j₀ ≤
        otPMid W r c B η ημ ηPR 1 i₀ j₀) ∧
      (∀ i₀ j₀, ((1 + (Fintype.card κ : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B))⁻¹ *
          otP W r c B η ημ ηPR 0 i₀ j₀ ≤
        otPMid W r c B η ημ ηPR 1 i₀ j₀) ∧
      activeColSet W r c B η ημ ηPR 1 = Set.univ := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let r : Fin 2 → ℝ := Pi.single 0 1
  let c : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let B : ℝ := 10
  let η : ℝ := 1 / 100
  let ημ : Fin 2 → ℝ := fun _ ↦ 1
  let ηPR : ℝ := 1 / 100
  have hW : ‖W‖ ≤ 1 := by simp [W]
  have hr : ProbabilityTheory.IsProbDist r := ProbabilityTheory.isProbDist_pi_single 0
  have hc : ProbabilityTheory.IsProbDist c := GameTheory.isProbDist_uniform (A := Fin 2)
  have hlogB : Real.log (Fintype.card (Fin 2)) ≤ B := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, B]
    exact (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  have hS : 0 < 3 * ηPR + η * B := by norm_num [ηPR, η, B]
  have h1S : ((1 : ℕ) : ℝ) * (3 * ηPR + η * B) ≤ 1 := by norm_num [ηPR, η, B]
  have hexp_B : Real.exp (-B) ≤ 1 / 1024 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (1024 : ℝ) ≤ Real.exp B := by
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
        _ = Real.exp B := by rw [← Real.exp_nat_mul]; norm_num [B]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hpow).trans_eq (by norm_num)
  have hexp_S : Real.exp (-(3 * ηPR + η * B)) ≤ 100 / 113 := by
    have hlin : (113 / 100 : ℝ) ≤ Real.exp (3 * ηPR + η * B) := by
      have h := Real.add_one_le_exp (3 * ηPR + η * B)
      norm_num [ηPR, η, B] at h ⊢; exact h
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hlin).trans_eq (by norm_num)
  have hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
      (2 : ℝ)⁻¹ * (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    have hden : (13 / 113 : ℝ) ≤ 1 - Real.exp (-(3 * ηPR + η * B)) := by linarith
    have hdiv : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤
        (1 / 1024 : ℝ) / (13 / 113) :=
      div_le_div₀ (by norm_num) hexp_B (by norm_num) hden
    exact hdiv.trans (by norm_num [Fintype.card_fin])
  exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    W, r, c, B, η, ημ, ηPR, hW, hr, hc, ⟨1, by simp [r]⟩, hlogB, by norm_num [B],
    by norm_num [η], by norm_num [η], by norm_num [ηPR],
    fun i₀ ↦ l1NormVec_sq_le_two_mul_sum_mul_log_div
      (isProbDist_otP W r c B η ημ ηPR 1 i₀) (isProbDist_otP W r c B η ημ ηPR 0 i₀)
      (fun j hj ↦ absurd hj (otP_pos W r c B η ημ ηPR 0 i₀ j).ne'),
    fun j₀ ↦ sq_bool_diff_le_two_mul_sum_mul_log_div
      (isProbDist_otMu W r c B η ημ ηPR 1 j₀) (isProbDist_otMuMid W r c B η ημ ηPR 1 j₀)
      (fun b hb ↦ absurd hb (otMuMid_pos W r c B η ημ ηPR 1 j₀ b).ne'),
    fun j₀ ↦ three_mul_sq_sum_sub_le_sum_mul_kl hr.nonneg
      (otP_pos W r c B η ημ ηPR 0) (fun i ↦ (isProbDist_otP W r c B η ημ ηPR 0 i).sum_eq_one)
      (fun i k ↦ (otPMid_pos W r c B η ημ ηPR 1 i k).le)
      (fun i ↦ (isProbDist_otPMid W r c B η ημ ηPR 1 i).sum_eq_one) j₀,
    fun i₀ j₀ ↦ otP_le (r := r) (c := c) (ημ := ημ) hW (by norm_num [η]) (by norm_num [η])
      (by norm_num [ηPR]) 0 i₀ j₀,
    fun i₀ j₀ ↦ otPMid_ge_otP_of_log_card_le (r := r) (c := c) (ημ := ημ) hW (by norm_num [η])
      (by norm_num [η]) (by norm_num [ηPR]) hlogB 0 i₀ j₀,
    fun i₀ j₀ ↦ otPMid_ge_otP (r := r) (c := c) (ημ := ημ) hW (by norm_num [η])
      (by norm_num [η]) (by norm_num [ηPR]) 0 i₀ j₀,
    eq_activeColSet_of_mul_le_one hW (by norm_num [η]) (by norm_num [η]) (by norm_num [ηPR])
      hS hr.nonneg hr.sum_eq_one hgeom h1S hc.nonneg⟩

end Witnesses

end Papers.arxiv_2301_13006
end
