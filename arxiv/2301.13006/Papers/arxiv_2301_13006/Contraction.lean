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

public import PaperLib.MeasureTheory.OptimalTransport.Rounding
public import Papers.arxiv_2301_13006.StepBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometric KL Contraction, Polytope Rounding, and Conditional OT Convergence

Formalization under standard Lean axioms of the one-step and geometric KL contraction estimates,
$\ell^1$ saddle-point proximity, transport-polytope rounding projection, and conditional
end-to-end optimal transport guarantees (both normalized and general cost matrices) of Li, Chen,
Huang, Chi, Poor, and Chen, *Fast Computation of Optimal Transport via Entropy-Regularized
Extragradient Methods* (`arXiv:2301.13006`):

1. **One-step and geometric KL contraction**: `genKL_step_le`, `genKL_step_le_self`,
   `genKL_le_geom`, and `genKL_tmax_le_two_mul_sq_eps`.
2. **$\ell^1$ saddle proximity, polytope projection, and conditional convergence**:
   `sum_abs_otPHat_sub_reg_le`, `altschulerRound_projection`, the rounded extragradient output
   `otExtragradPlan`, its total-mass and polytope feasibility API (`sum_otExtragradPlan_eq_one`,
   `otExtragradPlan_mem_transportPolytope`), and end-to-end $\varepsilon$-optimality for
   normalized (`otExtragradPlan_mem_and_otCost_le_of_params_norm_one`) and general
   (`otExtragradPlan_mem_and_otCost_le_of_params`) cost matrices.
3. **Active `Fin 2` and sharpness witnesses**: nontrivial `Fin 2` witness with `‖W‖ = 2` and
   boundary marginal `r 1 = 0` exercising `genKL_step_le`, `genKL_le_geom`,
   `otExtragradPlan_mem_transportPolytope`, and `otExtragradPlan_mem_and_otCost_le_of_params`, plus
   a sharpness witness showing unbalanced marginals prevent polytope membership.

## Main declarations

* `Papers.arxiv_2301_13006.genKL_step_le`,
  `Papers.arxiv_2301_13006.genKL_step_le_self`,
  `Papers.arxiv_2301_13006.genKL_le_geom`,
  `Papers.arxiv_2301_13006.genKL_tmax_le_two_mul_sq_eps`
* `Papers.arxiv_2301_13006.sum_abs_otPHat_sub_reg_le`,
  `Papers.arxiv_2301_13006.altschulerRound_projection`
* `Papers.arxiv_2301_13006.otExtragradPlan`,
  `Papers.arxiv_2301_13006.otExtragradPlan_def`,
  `Papers.arxiv_2301_13006.otExtragradPlan_eq_of_norm_eq_one`,
  `Papers.arxiv_2301_13006.otExtragradPlan_nonneg`,
  `Papers.arxiv_2301_13006.otExtragradPlan_hasMarginals`,
  `Papers.arxiv_2301_13006.otExtragradPlan_mem_transportPolytope`,
  `Papers.arxiv_2301_13006.sum_otExtragradPlan_eq_one`,
  `Papers.arxiv_2301_13006.otExtragradPlan_mem_and_otCost_le_of_params_norm_one`,
  `Papers.arxiv_2301_13006.otExtragradPlan_mem_and_otCost_le_of_params`

## Source correspondence

Anchored to `arXiv:2301.13006`:
* `algorithm.tex` (, lines 100–109) and `algorithm_convert_P.tex`:
  `altschulerRound_projection`, `sum_otExtragradPlan_eq_one`,
  `otExtragradPlan_mem_transportPolytope` (specializing
  `PaperLib.MeasureTheory.OptimalTransport.Rounding`).
* `analysis.tex` (, ,
  , lines 158–222) and `analysis_part2.tex`
  (lines 308–329): `genKL_step_le`, `genKL_step_le_self`, `genKL_le_geom`,
  `genKL_tmax_le_two_mul_sq_eps`.
* `analysis.tex` (, lines 230–297), `algorithm.tex` (,
  lines 435–503), and `main_result.tex` (, ,
  lines 11–30):
  `sum_abs_otPHat_sub_reg_le`, `otExtragradPlan`,
  `otExtragradPlan_mem_and_otCost_le_of_params_norm_one`,
  `otExtragradPlan_mem_and_otCost_le_of_params`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Elementwise
open InformationTheory

namespace Papers.arxiv_2301_13006

/-! ### 1. One-step and geometric KL contraction -/

section Contraction

private lemma geom_contraction_le (a : ℕ → ℝ) {η E : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hE : 0 ≤ E)
    (hstep : ∀ s, a (s + 1) ≤ (1 - η) * a s + E) :
    ∀ t : ℕ, a t ≤ (1 - η) ^ t * a 0 + E / η := by
  have hrange : ∀ t : ℕ, a t ≤ (1 - η) ^ t * a 0 + E * ∑ k ∈ Finset.range t, (1 - η) ^ k := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : a (t + 1) ≤ (1 - η) * a t + E := hstep t
      have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hη1)
      have hpow : (1 - η) * ((1 - η) ^ t * a 0) = (1 - η) ^ (t + 1) * a 0 := by
        rw [← mul_assoc, ← pow_succ']
      have hsum : (1 - η) * (E * ∑ k ∈ Finset.range t, (1 - η) ^ k) + E =
          E * ∑ k ∈ Finset.range (t + 1), (1 - η) ^ k := by
        rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, Finset.mul_sum]
        simp only [pow_succ', ← Finset.mul_sum]
        ring
      linarith
  intro t
  have hne : 1 - η ≠ 1 := by linarith
  have hgeom : ∑ k ∈ Finset.range t, (1 - η) ^ k = (1 - (1 - η) ^ t) / η := by
    rw [geom_sum_eq hne, ← neg_div_neg_eq]
    ring_nf
  have hle : ∑ k ∈ Finset.range t, (1 - η) ^ k ≤ 1 / η := by
    rw [hgeom]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sub_nonneg.mpr hη1) t]) hη0.le
  have hmul : E * ∑ k ∈ Finset.range t, (1 - η) ^ k ≤ E / η := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hle hE
  exact (hrange t).trans (add_le_add le_rfl hmul)

/-- **One-step contraction against adjusted dual iterate**:
`genKL ... (p^{t+1}, μ^{t+1}) ≤ (1 - η) * genKL ... (p^t, μ^{t, trunc}) + 8 n exp (-B)`. -/
theorem genKL_step_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ ε : ℝ} {n : ℕ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hW : ‖W‖ ≤ 1) (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1) (hc_nn : ∀ j, 0 ≤ c j)
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hpStar_pos : ∀ i j, 0 < pStar i j)
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}
      (regGame W r c (otParamTauP C₂ n ε r) (otParamTauMu C₁ C₂ C₃ n ε c)) pStar μStar)
    (hη_le : otParamEta C₁ C₂ n ε ≤ 1 / 2)
    (hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1))
    (hS_log2 : 3 * otParamEtaPR C₁ C₂ n ε + otParamEta C₁ C₂ n ε * otParamB C₁ n ε ≤
      Real.log 2)
    (hB_exp : 2 * Real.exp (-otParamB C₁ n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹)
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
    let invEtaP := otParamInvEtaP C₁ C₂ n ε r
    genKL invEtaP ημ pStar μStar
        (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1)) ≤
      (1 - η) * genKL invEtaP ημ pStar μStar
          (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t) +
        8 * (n : ℝ) * Real.exp (-B)) := by
  classical
  intro B η ημ ηPR invEtaP
  let τp := otParamTauP C₂ n ε r
  let τμ := otParamTauMu C₁ C₂ C₃ n ε c
  have hκ_ne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hnε : ε < n := hε1.trans_le (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hn)
  have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ hn hε0 hnε
  have hτμ_pos : ∀ j, 0 < τμ j := fun j ↦ otParamTauMu_pos hC₁ hC₂ hC₃ hn hε0 hnε (hc_nn j)
  have hτp_nn : ∀ i, 0 ≤ τp i := fun i ↦ otParamTauP_nonneg n hC₂.le hε0.le (hr_nn i)
  have hr0 : ∀ i, τp i = 0 → r i = 0 := fun i hi ↦ otParamTauP_eq_zero_imp hC₂.ne' hn hε0.ne' hi
  have hημ_pos : ∀ j, 0 < ημ j := fun j ↦ otParamEtaMu_pos hC₁ hC₂ hC₃ hε0 hnε (hc_nn j)
  have hcoupl_PR : ∀ i, invEtaP i * ηPR = r i := fun i ↦
    otParamInvEtaP_mul_otParamEtaPR r i hC₁ hC₂.ne' hε0 hnε
  have hsucc := genKL_succ_eq W r c B η ημ ηPR invEtaP τp τμ hpStar hμStar hpStar_pos hsaddle
    hτμ_pos hτp_nn hr0 (fun j ↦ (hημ_pos j).ne')
    (fun j ↦ otParamTauMu_mul_otParamEtaMu C₂ hC₁ hC₃ hn hε0 hnε (hc_nn j))
    (fun i ↦ otParamEta_mul_otParamInvEtaP r i hC₁ hC₂.ne' hn hε0 hnε) hcoupl_PR
    (fun i hi ↦ by simp only [invEtaP, otParamInvEtaP_apply, hr0 i hi, mul_zero, zero_div]) t
  have hpred := predictionError_eq W r c B η ημ ηPR invEtaP hcoupl_PR (fun j ↦ (hημ_pos j).ne') t
  let f₁ : κ → ℝ := fun j ↦ (otMuMid W r c B η ημ ηPR (t + 1) j true -
      otMuMid W r c B η ημ ηPR (t + 1) j false -
      otMu W r c B η ημ ηPR (t + 1) j true + otMu W r c B η ημ ηPR (t + 1) j false) *
    ∑ i, r i * (otP W r c B η ημ ηPR t i j - otPMid W r c B η ημ ηPR (t + 1) i j)
  let f₂ : κ → ℝ := fun j ↦ (otMuMid W r c B η ημ ηPR (t + 1) j true -
      otMuMid W r c B η ημ ηPR (t + 1) j false -
      otMuAdj W r c B η ημ ηPR t j true + otMuAdj W r c B η ημ ηPR t j false) *
    ∑ i, r i * (otPMid W r c B η ημ ηPR (t + 1) i j - otP W r c B η ημ ηPR (t + 1) i j)
  have hsplit1 : ∑ j, f₁ j =
      (∑ j ∈ Finset.univ.filter (· ∈ activeColSet W r c B η ημ ηPR t), f₁ j) +
        ∑ j ∈ Finset.univ.filter (· ∉ activeColSet W r c B η ημ ηPR t), f₁ j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ activeColSet W r c B η ημ ηPR t) f₁).symm
  have hsplit2 : ∑ j, f₂ j =
      (∑ j ∈ Finset.univ.filter (· ∈ activeColSet W r c B η ημ ηPR t), f₂ j) +
        ∑ j ∈ Finset.univ.filter (· ∉ activeColSet W r c B η ημ ηPR t), f₂ j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ activeColSet W r c B η ημ ηPR t) f₂).symm
  have hact := predictionError_activeColSet_le hκ hn hε0 hε1 hC₁ hC₂ hC₃ hC₃_le hW hr_nn hr_sum
    hc_nn hη_le hC_eta hS_log2 hB_exp t
  have hoff := predictionError_off_activeColSet_le hκ hn hε0 hε1 hC₁ hC₂ hC₃ hC₃_le hW hr_nn
    hr_sum hc_nn hη_le hMadj hgeom hΔ_nn hτ₀Δ t
  have hη_kl_nn : 0 ≤ η * genKL invEtaP ημ
      (otPMid W r c B η ημ ηPR (t + 1)) (otMuMid W r c B η ημ ηPR (t + 1)) pStar μStar :=
    mul_nonneg hη_pos.le (genKL_nonneg (fun i ↦ otParamInvEtaP_nonneg hC₂.le (hr_nn i))
      (fun j ↦ (hημ_pos j).le) (isProbDist_otPMid W r c B η ημ ηPR (t + 1)) hpStar
      (isProbDist_otMuMid W r c B η ημ ηPR (t + 1)) hμStar
      (fun i j hj ↦ absurd hj (hpStar_pos i j).ne')
      (fun j b hb ↦ absurd hb
        (isSaddlePointOn_regGame_mu_pos hpStar hμStar hsaddle (hτμ_pos j) b).ne'))
  linarith

/-- **One-step contraction to the unadjusted iterate**: combining
`genKL_step_le` with `genKL_trunc_le_otParam` gives contraction wrt `otMu ... t`. -/
theorem genKL_step_le_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ ε : ℝ} {n : ℕ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hW : ‖W‖ ≤ 1) (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1)
    (hc_nn : ∀ j, 0 ≤ c j) (hc_sum : ∑ j, c j = 1)
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hpStar_pos : ∀ i j, 0 < pStar i j)
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}
      (regGame W r c (otParamTauP C₂ n ε r) (otParamTauMu C₁ C₂ C₃ n ε c)) pStar μStar)
    (hη_le : otParamEta C₁ C₂ n ε ≤ 1 / 2)
    (hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1))
    (hS_log2 : 3 * otParamEtaPR C₁ C₂ n ε + otParamEta C₁ C₂ n ε * otParamB C₁ n ε ≤
      Real.log 2)
    (hB_exp : 2 * Real.exp (-otParamB C₁ n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹)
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
    let invEtaP := otParamInvEtaP C₁ C₂ n ε r
    genKL invEtaP ημ pStar μStar
        (otP W r c B η ημ ηPR (t + 1)) (otMu W r c B η ημ ηPR (t + 1)) ≤
      (1 - η) * genKL invEtaP ημ pStar μStar
          (otP W r c B η ημ ηPR t) (otMu W r c B η ημ ηPR t) +
        (8 * (n : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B)) := by
  intro B η ημ ηPR invEtaP
  have hnε : ε < n := hε1.trans_le (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hn)
  have hB : 0 < B := otParamB_pos hC₁ hε0 hnε
  have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ hn hε0 hnε
  have hη1 : η ≤ 1 := hη_le.trans (by norm_num)
  have hstep := genKL_step_le hκ hn hε0 hε1 hC₁ hC₂ hC₃ hC₃_le hW hr_nn hr_sum hc_nn
    hpStar hμStar hpStar_pos hsaddle hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ t
  have hK_nn : 0 ≤ (2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) := by
    have hsqrt_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    positivity
  have hadj_le : genKL invEtaP ημ pStar μStar
        (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t) ≤
      genKL invEtaP ημ pStar μStar (otP W r c B η ημ ηPR t) (otMu W r c B η ημ ηPR t) +
        (2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) := by
    cases t with
    | zero => rw [otMuAdj_zero, otMu_zero]; linarith
    | succ s =>
      rw [otMuAdj_succ]
      exact genKL_trunc_le_otParam hκ hC₁ hC₂ hC₃ hε0 hnε hc_nn hc_sum pStar
        (otP W r c B η ημ ηPR (s + 1)) hμStar (otMu_pos W r c B η ημ ηPR (s + 1))
        (isProbDist_otMu W r c B η ημ ηPR (s + 1))
  have h1mη_mul := mul_le_mul_of_nonneg_left hadj_le (sub_nonneg.mpr hη1)
  have hK_shrink : (1 - η) * ((2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B)) ≤
      (2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) :=
    mul_le_of_le_one_left hK_nn (by linarith)
  linarith

/-- **Geometric KL contraction at arbitrary step `t`**. -/
theorem genKL_le_geom {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ ε : ℝ} {n : ℕ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hW : ‖W‖ ≤ 1) (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1)
    (hc_nn : ∀ j, 0 ≤ c j) (hc_sum : ∑ j, c j = 1)
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hpStar_pos : ∀ i j, 0 < pStar i j)
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}
      (regGame W r c (otParamTauP C₂ n ε r) (otParamTauMu C₁ C₂ C₃ n ε c)) pStar μStar)
    (hη_le : otParamEta C₁ C₂ n ε ≤ 1 / 2)
    (hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1))
    (hS_log2 : 3 * otParamEtaPR C₁ C₂ n ε + otParamEta C₁ C₂ n ε * otParamB C₁ n ε ≤
      Real.log 2)
    (hB_exp : 2 * Real.exp (-otParamB C₁ n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹)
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
    let invEtaP := otParamInvEtaP C₁ C₂ n ε r
    genKL invEtaP ημ pStar μStar
        (otP W r c B η ημ ηPR t) (otMu W r c B η ημ ηPR t) ≤
      (1 - η) ^ t * genKL invEtaP ημ pStar μStar otPInit otMuInit +
        (8 * (n : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) / η) := by
  intro B η ημ ηPR invEtaP
  have hnε : ε < n := hε1.trans_le (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hn)
  have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ hn hε0 hnε
  have hE_nn : 0 ≤ (8 * (n : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) := by
    have hsqrt_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    positivity
  let a : ℕ → ℝ := fun s ↦
    genKL invEtaP ημ pStar μStar (otP W r c B η ημ ηPR s) (otMu W r c B η ημ ηPR s)
  have hstep : ∀ s, a (s + 1) ≤ (1 - η) * a s +
      (8 * (n : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) :=
    fun s ↦ genKL_step_le_self hκ hn hε0 hε1 hC₁ hC₂ hC₃ hC₃_le hW hr_nn hr_sum hc_nn hc_sum
      hpStar hμStar hpStar_pos hsaddle hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ s
  simpa only [a, otP_zero, otMu_zero] using
    geom_contraction_le a hη_pos (hη_le.trans (by norm_num)) hE_nn hstep t

/-- **Terminal `2 ε^2` KL convergence at `tMax`**. -/
theorem genKL_tmax_le_two_mul_sq_eps {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ C₄ ε : ℝ} {n tMax : ℕ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hW : ‖W‖ ≤ 1) (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1)
    (hc_nn : ∀ j, 0 ≤ c j) (hc_sum : ∑ j, c j = 1)
    {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ}
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hpStar_pos : ∀ i j, 0 < pStar i j)
    (hsaddle : IsSaddlePointOn {p | ∀ i, ProbabilityTheory.IsProbDist (p i)}
      {μ | ∀ j, ProbabilityTheory.IsProbDist (μ j)}
      (regGame W r c (otParamTauP C₂ n ε r) (otParamTauMu C₁ C₂ C₃ n ε c)) pStar μStar)
    (hη_le : otParamEta C₁ C₂ n ε ≤ 1 / 2)
    (hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1))
    (hS_log2 : 3 * otParamEtaPR C₁ C₂ n ε + otParamEta C₁ C₂ n ε * otParamB C₁ n ε ≤
      Real.log 2)
    (hB_exp : 2 * Real.exp (-otParamB C₁ n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹)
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
    (hB_ge : 2 / 15 ≤ otParamB C₁ n ε)
    (htMax : C₄ / otParamEta C₁ C₂ n ε * Real.log ((n : ℝ) / ε) ≤ tMax)
    (hfirst : Real.exp (-C₄ * Real.log ((n : ℝ) / ε)) *
      (2 * Real.sqrt (otParamB C₁ n ε) * Real.log n / C₂) ≤ ε ^ 2)
    (hsecond : (8 * (n : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt (otParamB C₁ n ε))) *
      Real.exp (-otParamB C₁ n ε) / otParamEta C₁ C₂ n ε ≤ ε ^ 2) :
    (let B := otParamB C₁ n ε
    let η := otParamEta C₁ C₂ n ε
    let ημ := otParamEtaMu C₁ C₂ C₃ n ε c
    let ηPR := otParamEtaPR C₁ C₂ n ε
    let invEtaP := otParamInvEtaP C₁ C₂ n ε r
    genKL invEtaP ημ pStar μStar
        (otP W r c B η ημ ηPR tMax) (otMu W r c B η ημ ηPR tMax) ≤ 2 * ε ^ 2) := by
  intro B η ημ ηPR invEtaP
  have hκ_ne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hnε : ε < n := hε1.trans_le (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hn)
  have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ hn hε0 hnε
  have hη1 : η ≤ 1 := hη_le.trans (by norm_num)
  have hημ_pos : ∀ j, 0 < ημ j := fun j ↦ otParamEtaMu_pos hC₁ hC₂ hC₃ hε0 hnε (hc_nn j)
  have hgeom_t := genKL_le_geom hκ hn hε0 hε1 hC₁ hC₂ hC₃ hC₃_le hW hr_nn hr_sum hc_nn hc_sum
    hpStar hμStar hpStar_pos hsaddle hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ tMax
  have hinit_le := genKL_init_le_otParam hκ hn hC₂ hC₃ hC₃_le hB_ge hr_nn hr_sum hc_nn hc_sum
    hpStar hμStar
  have hinit_nn : 0 ≤ genKL invEtaP ημ pStar μStar otPInit otMuInit :=
    genKL_nonneg (fun i ↦ otParamInvEtaP_nonneg hC₂.le (hr_nn i)) (fun j ↦ (hημ_pos j).le)
      hpStar (fun _ ↦ isProbDist_otPInit _) hμStar (fun j ↦ isProbDist_otMuInit j)
      (fun i j hj ↦ absurd hj (otPInit_pos i j).ne')
      (fun j b hb ↦ absurd hb (otMuInit_pos j b).ne')
  have hpow_le : (1 - η) ^ tMax ≤ Real.exp (-C₄ * Real.log ((n : ℝ) / ε)) := by
    have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have h2 : (1 - η) ^ tMax ≤ Real.exp (-η) ^ tMax :=
      pow_le_pow_left₀ (sub_nonneg.mpr hη1) h1 tMax
    have h3 : Real.exp (-η) ^ tMax = Real.exp (-((tMax : ℝ) * η)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul_le : C₄ * Real.log ((n : ℝ) / ε) ≤ (tMax : ℝ) * η := by
      have hmul := mul_le_mul_of_nonneg_right htMax hη_pos.le
      have heq : (C₄ / η * Real.log ((n : ℝ) / ε)) * η = C₄ * Real.log ((n : ℝ) / ε) := by
        field_simp [hη_pos.ne']
      linarith
    exact h2.trans (h3.le.trans (Real.exp_le_exp.mpr (by linarith)))
  have hfirst_term : (1 - η) ^ tMax * genKL invEtaP ημ pStar μStar otPInit otMuInit ≤ ε ^ 2 := by
    calc (1 - η) ^ tMax * genKL invEtaP ημ pStar μStar otPInit otMuInit
        ≤ Real.exp (-C₄ * Real.log ((n : ℝ) / ε)) *
            genKL invEtaP ημ pStar μStar otPInit otMuInit :=
          mul_le_mul_of_nonneg_right hpow_le hinit_nn
      _ ≤ Real.exp (-C₄ * Real.log ((n : ℝ) / ε)) * (2 * Real.sqrt B * Real.log n / C₂) :=
          mul_le_mul_of_nonneg_left hinit_le (Real.exp_pos _).le
      _ ≤ ε ^ 2 := hfirst
  linarith

end Contraction

/-! ### 4. $\ell^1$ saddle proximity, `otExtragradPlan`, and end-to-end convergence -/

section EndToEnd

/-- **$\ell^1$ saddle-point proximity from `genKL`**: if `144 * C₂ ≤ √B` and
`genKL ... (otP ... tMax) (otMu ... tMax) ≤ 2 ε^2`, then
`∑ i, ∑ j, |otPHat ... tMax i j - rowScaledMatrix r pStar i j| ≤ ε / 6`. -/
theorem sum_abs_otPHat_sub_reg_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ ε : ℝ} {n : ℕ}
    {η : ℝ} {ημ : κ → ℝ} {ηPR : ℝ} {pStar : ι → κ → ℝ} {μStar : κ → Bool → ℝ} {tMax : ℕ}
    (hC₂ : 0 < C₂) (hε0 : 0 ≤ ε) (hημ : ∀ j, 0 ≤ ημ j)
    (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1)
    (hpStar : ∀ i, ProbabilityTheory.IsProbDist (pStar i))
    (hμStar : ∀ j, ProbabilityTheory.IsProbDist (μStar j))
    (hPinsker : 144 * C₂ ≤ Real.sqrt (otParamB C₁ n ε))
    (hgen : genKL (otParamInvEtaP C₁ C₂ n ε r) ημ pStar μStar
        (otP W r c (otParamB C₁ n ε) η ημ ηPR tMax)
        (otMu W r c (otParamB C₁ n ε) η ημ ηPR tMax) ≤
      2 * ε ^ 2) :
    ∑ i, ∑ j, |otPHat W r c (otParamB C₁ n ε) η ημ ηPR tMax i j -
        rowScaledMatrix r pStar i j| ≤
      ε / 6 := by
  let B := otParamB C₁ n ε
  let invEtaP := otParamInvEtaP C₁ C₂ n ε r
  have hι_ne : Nonempty ι :=
    by_contra fun hne ↦ by
      have h0 : ∑ i : ι, r i = 0 := Finset.sum_eq_zero fun i _ ↦ False.elim (hne ⟨i⟩)
      linarith
  have hκ_ne : Nonempty κ := (hpStar (Classical.arbitrary ι)).nonempty
  have hsqrt_pos : 0 < Real.sqrt B := by linarith
  let pT := otP W r c B η ημ ηPR tMax
  let μT := otMu W r c B η ημ ηPR tMax
  have hl1_eq : ∑ i, ∑ j, |otPHat W r c B η ημ ηPR tMax i j - rowScaledMatrix r pStar i j| =
      ∑ i, Real.sqrt (r i) * (Real.sqrt (r i) * GameTheory.l1NormVec (pStar i - pT i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hinner : ∑ j, |otPHat W r c B η ημ ηPR tMax i j - rowScaledMatrix r pStar i j| =
          r i * GameTheory.l1NormVec (pStar i - pT i) := by
        rw [GameTheory.l1NormVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [otPHat_apply, rowScaledMatrix_apply, ← mul_sub, abs_mul, abs_of_nonneg (hr_nn i),
          abs_sub_comm]
        rfl
      rw [hinner, ← mul_assoc, Real.mul_self_sqrt (hr_nn i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt (r i)) (fun i ↦ Real.sqrt (r i) * GameTheory.l1NormVec (pStar i - pT i))
  have hleft_sum : ∑ i : ι, Real.sqrt (r i) ^ 2 = 1 := by
    simpa [Real.sq_sqrt (hr_nn _)] using hr_sum
  have hright_sum : ∑ i : ι, (Real.sqrt (r i) * GameTheory.l1NormVec (pStar i - pT i)) ^ 2 ≤
      2 * ∑ i, r i * discreteKLDiv (pStar i) (pT i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpin := l1NormVec_sq_le_two_mul_sum_mul_log_div (hpStar i)
      (isProbDist_otP W r c B η ημ ηPR tMax i)
      (fun j hj ↦ absurd hj (otP_pos W r c B η ημ ηPR tMax i j).ne')
    rw [← discreteKLDiv_eq_sum] at hpin
    calc (Real.sqrt (r i) * GameTheory.l1NormVec (pStar i - pT i)) ^ 2
        = r i * GameTheory.l1NormVec (pStar i - pT i) ^ 2 := by rw [mul_pow, Real.sq_sqrt (hr_nn i)]
      _ ≤ 2 * (r i * discreteKLDiv (pStar i) (pT i)) := by
        linarith [mul_le_mul_of_nonneg_left hpin (hr_nn i)]
  have hr_inv_kl : ∑ i, r i * discreteKLDiv (pStar i) (pT i) =
      (C₂ / Real.sqrt B) * ∑ i, invEtaP i * discreteKLDiv (pStar i) (pT i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [invEtaP, otParamInvEtaP_apply]
    field_simp [hsqrt_pos.ne', hC₂.ne']
    ring
  have hμ_kl_nn : 0 ≤ ∑ j, (ημ j)⁻¹ * discreteKLDiv (μStar j) (μT j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hημ j))
      (discreteKLDiv_nonneg (hμStar j).nonneg
        (isProbDist_otMu W r c B η ημ ηPR tMax j).nonneg
        (hμStar j).sum_eq_one (isProbDist_otMu W r c B η ημ ηPR tMax j).sum_eq_one
        (fun b hb ↦ absurd hb (otMu_pos W r c B η ημ ηPR tMax j b).ne'))
  have hp_kl_le : ∑ i, invEtaP i * discreteKLDiv (pStar i) (pT i) ≤ 2 * ε ^ 2 := by
    have heq := genKL_apply invEtaP ημ pStar μStar pT μT; linarith
  have hsq_le : (∑ i, ∑ j, |otPHat W r c B η ημ ηPR tMax i j - rowScaledMatrix r pStar i j|) ^ 2 ≤
      (ε / 6) ^ 2 := by
    rw [hl1_eq]
    have hcs1 : (∑ i, Real.sqrt (r i) *
          (Real.sqrt (r i) * GameTheory.l1NormVec (pStar i - pT i))) ^ 2 ≤
        (4 * C₂ / Real.sqrt B) * ε ^ 2 := by
      rw [hleft_sum, one_mul] at hcs
      have h1 := hcs.trans hright_sum
      rw [hr_inv_kl] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_kl_le
        (div_nonneg hC₂.le hsqrt_pos.le)) (by norm_num))).trans_eq (by ring)
    have hratio : 4 * C₂ / Real.sqrt B ≤ 1 / 36 := by
      rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith
    exact hcs1.trans ((mul_le_mul_of_nonneg_right hratio (sq_nonneg ε)).trans_eq (by ring))
  have hnn : 0 ≤ ∑ i, ∑ j,
      |otPHat W r c B η ημ ηPR tMax i j - rowScaledMatrix r pStar i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact (sq_le_sq₀ hnn (div_nonneg hε0 (by norm_num))).mp hsq_le

/-- **Rounding projection onto the transport polytope**: for any entrywise nonnegative matrix `P`
and probability marginals `r, c`, `P.altschulerRound r c` is an entrywise nonnegative matrix of
total mass `1` in `Matrix.transportPolytope r c` (hence has row sums `r` and column sums `c`)
satisfying the `ℓ¹` perturbation bound
`∑ i, ∑ j, |P i j - P.altschulerRound r c i j| ≤
  2 * ((∑ i, |(∑ j, P i j) - r i|) + ∑ j, |(∑ i, P i j) - c j|)`. -/
theorem altschulerRound_projection {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    (hP : ∀ i j, 0 ≤ P i j)
    (hr : ProbabilityTheory.IsProbDist r) (hc : ProbabilityTheory.IsProbDist c) :
    (∀ i j, 0 ≤ P.altschulerRound r c i j) ∧
    (∑ i, ∑ j, P.altschulerRound r c i j = 1) ∧
    P.altschulerRound r c ∈ Matrix.transportPolytope r c ∧
    ∑ i, ∑ j, |P i j - P.altschulerRound r c i j| ≤
      2 * ((∑ i, |(∑ j, P i j) - r i|) + ∑ j, |(∑ i, P i j) - c j|) := by
  have hmass : ∑ i, r i = ∑ j, c j := hr.sum_eq_one.trans hc.sum_eq_one.symm
  have hmem := Matrix.altschulerRound_mem_transportPolytope hP hr.nonneg hc.nonneg hmass
  have hrow := ((Matrix.hasMarginals_def _ r c).mp (Matrix.mem_transportPolytope.mp hmem).2).1
  refine ⟨Matrix.altschulerRound_nonneg hP hr.nonneg hc.nonneg, ?_, hmem,
    Matrix.sum_abs_sub_altschulerRound_le hP hr.nonneg hc.nonneg hmass⟩
  simpa only [hrow] using hr.sum_eq_one

/-- Output of the entropy-regularized extragradient optimal transport algorithm, rescaling `(W, ε)`
by `‖W‖` before running `tMax` extragradient iterations
and rounding onto `Matrix.transportPolytope r c` via Altschuler–Weed–Rigollet rounding. -/
noncomputable def otExtragradPlan {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ) :
    Matrix ι κ ℝ :=
  let W₀ : Matrix ι κ ℝ := (‖W‖)⁻¹ • W
  let ε₀ : ℝ := ε / ‖W‖
  let n : ℕ := Fintype.card κ
  let B := otParamB C₁ n ε₀
  let η := otParamEta C₁ C₂ n ε₀
  let ημ := otParamEtaMu C₁ C₂ C₃ n ε₀ c
  let ηPR := otParamEtaPR C₁ C₂ n ε₀
  (otPHat W₀ r c B η ημ ηPR tMax).altschulerRound r c

/-- Definitional equality for `otExtragradPlan`. -/
theorem otExtragradPlan_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ) :
    otExtragradPlan W r c C₁ C₂ C₃ ε tMax =
      let W₀ : Matrix ι κ ℝ := (‖W‖)⁻¹ • W
      let ε₀ : ℝ := ε / ‖W‖
      let n : ℕ := Fintype.card κ
      let B := otParamB C₁ n ε₀
      let η := otParamEta C₁ C₂ n ε₀
      let ημ := otParamEtaMu C₁ C₂ C₃ n ε₀ c
      let ηPR := otParamEtaPR C₁ C₂ n ε₀
      (otPHat W₀ r c B η ημ ηPR tMax).altschulerRound r c := rfl

/-- When `‖W‖ = 1`, `otExtragradPlan` simplifies to rounding `otPHat W r c ... tMax` without
rescaling `W` or `ε`. -/
theorem otExtragradPlan_eq_of_norm_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} (hW : ‖W‖ = 1) (r : ι → ℝ) (c : κ → ℝ) (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ) :
    otExtragradPlan W r c C₁ C₂ C₃ ε tMax =
      (otPHat W r c (otParamB C₁ (Fintype.card κ) ε) (otParamEta C₁ C₂ (Fintype.card κ) ε)
        (otParamEtaMu C₁ C₂ C₃ (Fintype.card κ) ε c)
        (otParamEtaPR C₁ C₂ (Fintype.card κ) ε) tMax).altschulerRound r c := by
  rw [otExtragradPlan_def, hW, inv_one, one_smul, div_one]

/-- Entrywise nonnegativity of `otExtragradPlan` for nonnegative marginals `r, c`. -/
theorem otExtragradPlan_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ) (i : ι) (j : κ) :
    0 ≤ otExtragradPlan W r c C₁ C₂ C₃ ε tMax i j := by
  rw [otExtragradPlan_def]
  exact Matrix.altschulerRound_nonneg (otPHat_nonneg _ r c _ _ _ _ hr tMax) hr hc i j

/-- Exact marginal invariant `(otExtragradPlan ...).HasMarginals r c` for balanced nonnegative
marginals `r, c`. -/
theorem otExtragradPlan_hasMarginals {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ) :
    (otExtragradPlan W r c C₁ C₂ C₃ ε tMax).HasMarginals r c := by
  rw [otExtragradPlan_def]
  exact Matrix.altschulerRound_hasMarginals (otPHat_nonneg _ r c _ _ _ _ hr tMax) hr hc hmass

/-- Feasibility of `otExtragradPlan` in `Matrix.transportPolytope r c` for balanced nonnegative
marginals `r, c`. -/
theorem otExtragradPlan_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ} (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hmass : ∑ i, r i = ∑ j, c j) (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ) :
    otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c := by
  rw [otExtragradPlan_def]
  exact Matrix.altschulerRound_mem_transportPolytope
    (otPHat_nonneg _ r c _ _ _ _ hr tMax) hr hc hmass

/-- Total mass of `otExtragradPlan` equals `1` for probability marginals `r, c`. -/
theorem sum_otExtragradPlan_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) {r : ι → ℝ} {c : κ → ℝ}
    (hr : ProbabilityTheory.IsProbDist r) (hc : ProbabilityTheory.IsProbDist c)
    (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ) :
    ∑ i, ∑ j, otExtragradPlan W r c C₁ C₂ C₃ ε tMax i j = 1 := by
  have hmass : ∑ i, r i = ∑ j, c j := hr.sum_eq_one.trans hc.sum_eq_one.symm
  have hrow := ((Matrix.hasMarginals_def _ r c).mp
    (otExtragradPlan_hasMarginals W hr.nonneg hc.nonneg hmass C₁ C₂ C₃ ε tMax)).1
  simpa only [hrow] using hr.sum_eq_one

/-- **Normalized end-to-end optimal transport convergence**: when `‖W‖ = 1`, `0 < ε < 1`,
`2 ≤ Fintype.card κ = n`, and the parameter
conditions hold with `tMax ≥ C₄ / η * Real.log (n / ε)`, `otExtragradPlan` produces a feasible plan
within `ε` of every plan in `Matrix.transportPolytope r c`. -/
theorem otExtragradPlan_mem_and_otCost_le_of_params_norm_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ C₄ ε : ℝ} {n tMax : ℕ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hW : ‖W‖ = 1)
    (hr : ProbabilityTheory.IsProbDist r) (hc : ProbabilityTheory.IsProbDist c)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hη_le : otParamEta C₁ C₂ n ε ≤ 1 / 2)
    (hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1))
    (hS_log2 : 3 * otParamEtaPR C₁ C₂ n ε + otParamEta C₁ C₂ n ε * otParamB C₁ n ε ≤
      Real.log 2)
    (hB_exp : 2 * Real.exp (-otParamB C₁ n ε) ≤ Real.exp 1 * (n : ℝ)⁻¹)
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
    (hB_ge : 2 / 15 ≤ otParamB C₁ n ε)
    (htMax : C₄ / otParamEta C₁ C₂ n ε * Real.log ((n : ℝ) / ε) ≤ tMax)
    (hfirst : Real.exp (-C₄ * Real.log ((n : ℝ) / ε)) *
      (2 * Real.sqrt (otParamB C₁ n ε) * Real.log n / C₂) ≤ ε ^ 2)
    (hsecond : (8 * (n : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt (otParamB C₁ n ε))) *
      Real.exp (-otParamB C₁ n ε) / otParamEta C₁ C₂ n ε ≤ ε ^ 2)
    (hPinsker : 144 * C₂ ≤ Real.sqrt (otParamB C₁ n ε))
    (hC_tau : 4 * C₂ / (15 * C₁) + C₂ ≤ 1 / 4) :
    otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
      ∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε := by
  have hmass : ∑ i, r i = ∑ j, c j := hr.sum_eq_one.trans hc.sum_eq_one.symm
  refine ⟨otExtragradPlan_mem_transportPolytope W hr.nonneg hc.nonneg hmass C₁ C₂ C₃ ε tMax, ?_⟩
  intro PStar hPStar
  have hκ_ne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hnε : ε < n := hε1.trans_le (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hn)
  let B := otParamB C₁ n ε
  let η := otParamEta C₁ C₂ n ε
  let ημ := otParamEtaMu C₁ C₂ C₃ n ε c
  let ηPR := otParamEtaPR C₁ C₂ n ε
  let τp := otParamTauP C₂ n ε r
  let τμ := otParamTauMu C₁ C₂ C₃ n ε c
  have hτp_nn : ∀ i, 0 ≤ τp i := fun i ↦ otParamTauP_nonneg n hC₂.le hε0.le (hr.nonneg i)
  have hτμ_pos : ∀ j, 0 < τμ j := fun j ↦
    otParamTauMu_pos hC₁ hC₂ hC₃ hn hε0 hnε (hc.nonneg j)
  have hr0 : ∀ i, τp i = 0 → r i = 0 := fun i hi ↦
    otParamTauP_eq_zero_imp hC₂.ne' hn hε0.ne' hi
  obtain ⟨pStar, μStar, hpStar, hμStar, hsaddle, hpStar_pos, -, -, -⟩ :=
    exists_isSaddlePointOn_regGame_pos_softmax W r c hτp_nn hτμ_pos hr0
  have hgen := genKL_tmax_le_two_mul_sq_eps hκ hn hε0 hε1 hC₁ hC₂ hC₃ hC₃_le hW.le
    hr.nonneg hr.sum_eq_one hc.nonneg hc.sum_eq_one hpStar hμStar hpStar_pos hsaddle
    hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ hB_ge htMax hfirst hsecond
  have hημ_nn : ∀ j, 0 ≤ ημ j := fun j ↦ (otParamEtaMu_pos hC₁ hC₂ hC₃ hε0 hnε (hc.nonneg j)).le
  have hl1_reg := sum_abs_otPHat_sub_reg_le (W := W) (c := c) (η := η) (ηPR := ηPR)
    (tMax := tMax) hC₂ hε0.le hημ_nn hr.nonneg hr.sum_eq_one hpStar hμStar hPinsker hgen
  let pHat := otPHat W r c B η ημ ηPR tMax
  let pTilde := pHat.altschulerRound r c
  let pReg := rowScaledMatrix r pStar
  have hplan_eq : otExtragradPlan W r c C₁ C₂ C₃ ε tMax = pTilde := by
    rw [otExtragradPlan_eq_of_norm_eq_one hW, hκ]
  have hcost_round : otCost W pTilde - otCost W pHat ≤
      ∑ i, ∑ j, |pHat i j - pTilde i j| := by
    have hsub := (abs_le.mp (otCost_sub_le W pTilde pHat)).2
    rw [hW, one_mul] at hsub
    have heq : ∑ i, ∑ j, |pTilde i j - pHat i j| = ∑ i, ∑ j, |pHat i j - pTilde i j| :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
    linarith
  have hround_l1 : ∑ i, ∑ j, |pHat i j - pTilde i j| ≤
      2 * GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * otP W r c B η ημ ηPR tMax i j) - c) := by
    have h0 := Matrix.sum_abs_sub_altschulerRound_le
      (otPHat_nonneg W r c B η ημ ηPR hr.nonneg tMax) hr.nonneg hc.nonneg hmass
    have hrow0 : ∑ i, |∑ j, pHat i j - r i| = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [sum_otPHat_row W r c B η ημ ηPR tMax i, sub_self, abs_zero]
    have hcol_eq : ∑ j, |∑ i, pHat i j - c j| =
        GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * otP W r c B η ημ ηPR tMax i j) - c) := by
      rw [GameTheory.l1NormVec_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply, pHat, otPHat_apply]
    linarith
  have hcost_hat : otCost W pHat - otCost W pReg ≤ ∑ i, ∑ j, |pHat i j - pReg i j| := by
    have hsub := (abs_le.mp (otCost_sub_le W pHat pReg)).2
    rwa [hW, one_mul] at hsub
  have hcol_tri : GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * otP W r c B η ημ ηPR tMax i j) - c) ≤
      GameTheory.l1NormVec ((fun j ↦ ∑ i, r i * pStar i j) - c) +
        ∑ i, ∑ j, |pHat i j - pReg i j| := by
    rw [GameTheory.l1NormVec_apply, GameTheory.l1NormVec_apply]
    have hterm : ∀ j, |(∑ i, r i * otP W r c B η ημ ηPR tMax i j) - c j| ≤
        |(∑ i, r i * pStar i j) - c j| + ∑ i, |pHat i j - pReg i j| := fun j ↦ by
      have heq : (∑ i, r i * otP W r c B η ημ ηPR tMax i j) - c j =
          ((∑ i, r i * pStar i j) - c j) + ∑ i, (pHat i j - pReg i j) := by
        simp only [pHat, otPHat_apply, pReg, rowScaledMatrix_apply, Finset.sum_sub_distrib]
        ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Pi.sub_apply]
  have hreg_bound := otCost_add_two_mul_l1_le_of_isSaddlePointOn_regGame hW hτp_nn
    (fun j ↦ (hτμ_pos j).le) hpStar hμStar hsaddle hPStar
  have htau_bound := sum_otParamTau_le hκ hn hε0 hε1.le hC₁ hC₂.le hC₃_le
    hc.sum_eq_one hr.sum_eq_one hC_tau
  rw [hW, mul_one] at hreg_bound
  rw [hplan_eq]
  linarith

/-- **General end-to-end optimal transport convergence**: for any cost matrix `W : Matrix ι κ ℝ`
and `0 < ε < ‖W‖`, scaling by `‖W‖`
yields `otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c` and
`otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε` for every feasible plan
`PStar ∈ Matrix.transportPolytope r c`. -/
theorem otExtragradPlan_mem_and_otCost_le_of_params {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ} {C₁ C₂ C₃ C₄ ε : ℝ} {n tMax : ℕ}
    (hκ : Fintype.card κ = n) (hn : 2 ≤ n)
    (hr : ProbabilityTheory.IsProbDist r) (hc : ProbabilityTheory.IsProbDist c)
    (hε0 : 0 < ε) (hεW : ε < ‖W‖)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₃_le : C₃ ≤ 1)
    (hη_le : otParamEta C₁ C₂ n (ε / ‖W‖) ≤ 1 / 2)
    (hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1))
    (hS_log2 : 3 * otParamEtaPR C₁ C₂ n (ε / ‖W‖) +
      otParamEta C₁ C₂ n (ε / ‖W‖) * otParamB C₁ n (ε / ‖W‖) ≤ Real.log 2)
    (hB_exp : 2 * Real.exp (-otParamB C₁ n (ε / ‖W‖)) ≤ Real.exp 1 * (n : ℝ)⁻¹)
    (hMadj : (1 + (n : ℝ) * Real.exp (-otParamB C₁ n (ε / ‖W‖))) *
      Real.exp (3 * otParamEtaPR C₁ C₂ n (ε / ‖W‖) +
        otParamEta C₁ C₂ n (ε / ‖W‖) * otParamB C₁ n (ε / ‖W‖)) ≤ Real.exp (1 / 2))
    (hgeom : Real.exp (-otParamB C₁ n (ε / ‖W‖)) /
      (1 - Real.exp (-(3 * otParamEtaPR C₁ C₂ n (ε / ‖W‖) +
        otParamEta C₁ C₂ n (ε / ‖W‖) * otParamB C₁ n (ε / ‖W‖)))) ≤ (2 : ℝ)⁻¹ * (n : ℝ)⁻¹)
    (hΔ_nn : 0 ≤ 30 * C₂ * Real.sqrt (otParamB C₁ n (ε / ‖W‖)) -
      otParamEta C₁ C₂ n (ε / ‖W‖) * otParamB C₁ n (ε / ‖W‖))
    (hτ₀Δ : 2 * otParamB C₁ n (ε / ‖W‖) ≤
      (Nat.floor (1 / (4 * (3 * otParamEtaPR C₁ C₂ n (ε / ‖W‖) +
        otParamEta C₁ C₂ n (ε / ‖W‖) * otParamB C₁ n (ε / ‖W‖)))) : ℝ) *
        (30 * C₂ * Real.sqrt (otParamB C₁ n (ε / ‖W‖)) -
          otParamEta C₁ C₂ n (ε / ‖W‖) * otParamB C₁ n (ε / ‖W‖)))
    (hB_ge : 2 / 15 ≤ otParamB C₁ n (ε / ‖W‖))
    (htMax : C₄ / otParamEta C₁ C₂ n (ε / ‖W‖) * Real.log ((n : ℝ) / (ε / ‖W‖)) ≤ tMax)
    (hfirst : Real.exp (-C₄ * Real.log ((n : ℝ) / (ε / ‖W‖))) *
      (2 * Real.sqrt (otParamB C₁ n (ε / ‖W‖)) * Real.log n / C₂) ≤ (ε / ‖W‖) ^ 2)
    (hsecond : (8 * (n : ℝ) + 2 * (1 + C₃) /
      (15 * C₂ * Real.sqrt (otParamB C₁ n (ε / ‖W‖)))) *
      Real.exp (-otParamB C₁ n (ε / ‖W‖)) / otParamEta C₁ C₂ n (ε / ‖W‖) ≤ (ε / ‖W‖) ^ 2)
    (hPinsker : 144 * C₂ ≤ Real.sqrt (otParamB C₁ n (ε / ‖W‖)))
    (hC_tau : 4 * C₂ / (15 * C₁) + C₂ ≤ 1 / 4) :
    otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
      ∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε := by
  have hW_pos : 0 < ‖W‖ := hε0.trans hεW
  let W₀ : Matrix ι κ ℝ := (‖W‖)⁻¹ • W
  let ε₀ : ℝ := ε / ‖W‖
  have hW₀ : ‖W₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hW_pos.le),
      inv_mul_cancel₀ hW_pos.ne']
  have hε₀0 : 0 < ε₀ := div_pos hε0 hW_pos
  have hε₀1 : ε₀ < 1 := (div_lt_one hW_pos).mpr hεW
  have hnorm := otExtragradPlan_mem_and_otCost_le_of_params_norm_one hκ hn hW₀ hr hc hε₀0 hε₀1
    hC₁ hC₂ hC₃ hC₃_le hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ hB_ge htMax hfirst
    hsecond hPinsker hC_tau
  have hplan_eq : otExtragradPlan W r c C₁ C₂ C₃ ε tMax =
      otExtragradPlan W₀ r c C₁ C₂ C₃ ε₀ tMax := by
    rw [otExtragradPlan_def, otExtragradPlan_eq_of_norm_eq_one hW₀]
  refine ⟨hplan_eq ▸ hnorm.1, fun PStar hPStar ↦ ?_⟩
  have hcost_bound := hnorm.2 PStar hPStar
  have hscale : ∀ P : Matrix ι κ ℝ, otCost W P = ‖W‖ * otCost W₀ P := fun P ↦ by
    simp only [otCost_def, W₀, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hW_pos.ne']
  have hcost_plan := hscale (otExtragradPlan W₀ r c C₁ C₂ C₃ ε₀ tMax)
  have hcost_star := hscale PStar
  rw [hplan_eq, hcost_plan, hcost_star]
  have hmul := mul_le_mul_of_nonneg_left hcost_bound hW_pos.le
  have hε_eq : ‖W‖ * ε₀ = ε := mul_div_cancel₀ ε hW_pos.ne'
  linarith

end EndToEnd

/-! ### 5. Active `Fin 2` and sharpness witnesses -/

section Witnesses

private lemma witness_exp_neg_le_half_pow_100 {B : ℝ} (hB : 276 < B) :
    Real.exp (-B) ≤ (1 / 2 : ℝ) ^ 100 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2_pow : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
    calc (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) hexp1 100
      _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp (-B) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg 100] at h1
  have hinv : (Real.exp 100)⁻¹ ≤ ((2 : ℝ) ^ 100)⁻¹ := inv_anti₀ (by positivity) h2_pow
  exact h1.trans (hinv.trans_eq (by norm_num))

private lemma witness_madj_le {B S : ℝ} (hexpB : Real.exp (-B) ≤ (1 / 2 : ℝ) ^ 100)
    (hS : S < 79 / 4000000) :
    (1 + (2 : ℝ) * Real.exp (-B)) * Real.exp S ≤ Real.exp (1 / 2) := by
  have hexpS : Real.exp S ≤ 1 / (1 - 2 / 10 ^ 5) := by
    have h1 : 1 - (2 / 10 ^ 5 : ℝ) ≤ (Real.exp S)⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-S)]
    rw [one_div]
    exact (le_inv_comm₀ (by norm_num) (Real.exp_pos S)).mp h1
  have hpow_le : ((1 / 2 : ℝ) ^ 100) ≤ 1 / 1000 := by norm_num
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hprod1 : (1 + (2 : ℝ) * Real.exp (-B)) * Real.exp S ≤
      (1 + 2 / 1000) * (1 / (1 - 2 / 10 ^ 5)) :=
    mul_le_mul (by linarith) hexpS (Real.exp_pos _).le (by norm_num)
  have hprod2 : (1 + 2 / 1000 : ℝ) * (1 / (1 - 2 / 10 ^ 5)) ≤ 3 / 2 := by norm_num
  linarith

private lemma witness_geom_le {B S : ℝ} (hexpB : Real.exp (-B) ≤ (1 / 2 : ℝ) ^ 100)
    (hS_lo : (3 : ℝ) / (2 * 10 ^ 5) < S) :
    Real.exp (-B) / (1 - Real.exp (-S)) ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
  have h1 : 1 + (3 / (2 * 10 ^ 5) : ℝ) ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  have h2 : Real.exp (-S) ≤ 1 / (1 + 3 / (2 * 10 ^ 5)) := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (one_div _).symm
  have hden : (1 : ℝ) / 10 ^ 5 ≤ 1 - Real.exp (-S) := by linarith
  have hpow_le : ((1 / 2 : ℝ) ^ 100) ≤ 1 / 10 ^ 7 := by norm_num
  have hdiv : Real.exp (-B) / (1 - Real.exp (-S)) ≤ (1 / 10 ^ 7 : ℝ) / (1 / 10 ^ 5) :=
    div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 7) (by linarith) (by norm_num) hden
  linarith [show (1 / 10 ^ 7 : ℝ) / (1 / 10 ^ 5) ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num]

private lemma witness_params_fin_two (W : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ)
    (hW_norm : ‖W‖ = 2) (hr : ProbabilityTheory.IsProbDist r)
    (hc : ProbabilityTheory.IsProbDist c) :
    (let W₀ : Matrix (Fin 2) (Fin 2) ℝ := (‖W‖)⁻¹ • W
    let ε₀ : ℝ := (1 : ℝ) / ‖W‖
    let C₁ : ℝ := 200; let C₂ : ℝ := 1 / 10000; let C₃ : ℝ := 1; let C₄ : ℝ := 50; let ε : ℝ := 1
    let B := otParamB C₁ 2 ε₀
    let η := otParamEta C₁ C₂ 2 ε₀
    let ημ := otParamEtaMu C₁ C₂ C₃ 2 ε₀ c
    let ηPR := otParamEtaPR C₁ C₂ 2 ε₀
    let invEtaP := otParamInvEtaP C₁ C₂ 2 ε₀ r
    let tMax : ℕ := Nat.ceil (C₄ / η * Real.log ((2 : ℝ) / ε₀))
    ∃ (pStar : Fin 2 → Fin 2 → ℝ) (μStar : Fin 2 → Bool → ℝ),
      (∀ i, ProbabilityTheory.IsProbDist (pStar i)) ∧
      (∀ j, ProbabilityTheory.IsProbDist (μStar j)) ∧
      (∀ t : ℕ,
        genKL invEtaP ημ pStar μStar
            (otP W₀ r c B η ημ ηPR (t + 1)) (otMu W₀ r c B η ημ ηPR (t + 1)) ≤
          (1 - η) * genKL invEtaP ημ pStar μStar
              (otP W₀ r c B η ημ ηPR t) (otMuAdj W₀ r c B η ημ ηPR t) +
            8 * (2 : ℝ) * Real.exp (-B)) ∧
      (∀ t : ℕ,
        genKL invEtaP ημ pStar μStar
            (otP W₀ r c B η ημ ηPR t) (otMu W₀ r c B η ημ ηPR t) ≤
          (1 - η) ^ t * genKL invEtaP ημ pStar μStar otPInit otMuInit +
            (8 * (2 : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) / η) ∧
      otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
      (∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε)) := by
  intro W₀ ε₀ C₁ C₂ C₃ C₄ ε B η ημ ηPR invEtaP tMax
  have hW₀_norm : ‖W₀‖ = 1 := by
    rw [show W₀ = (‖W‖)⁻¹ • W from rfl, norm_smul, Real.norm_eq_abs, hW_norm]; norm_num
  have hε₀_eq : ε₀ = 1 / 2 := by rw [show ε₀ = (1 : ℝ) / ‖W‖ from rfl, hW_norm]
  have hε_lt_W : ε < ‖W‖ := by rw [hW_norm]; norm_num [ε]
  have hC₁ : 0 < C₁ := by norm_num [C₁]
  have hC₂ : 0 < C₂ := by norm_num [C₂]
  have hC₃ : 0 < C₃ := by norm_num [C₃]
  have hε₀0 : 0 < ε₀ := by norm_num [hε₀_eq]
  have hε₀1 : ε₀ < 1 := by norm_num [hε₀_eq]
  have hnε : ε₀ < (2 : ℕ) := by norm_num [hε₀_eq]
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4_eq : Real.log ((2 : ℝ) / ε₀) = 2 * Real.log 2 := by
    rw [hε₀_eq, show (2 : ℝ) / (1 / 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hB_lo : 276 < B := by
    rw [show B = C₁ * Real.log ((2 : ℝ) / ε₀) from otParamB_def C₁ 2 ε₀, hlog4_eq]
    norm_num [C₁]; linarith
  have hB_hi : B < 280 := by
    rw [show B = C₁ * Real.log ((2 : ℝ) / ε₀) from otParamB_def C₁ 2 ε₀, hlog4_eq]
    norm_num [C₁]; linarith
  have hsqrtB_lo : 16 < Real.sqrt B :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)).symm ▸
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
  have hsqrtB_hi : Real.sqrt B < 17 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)).symm ▸
      Real.sqrt_lt_sqrt (by linarith) (by norm_num; linarith)
  have hη_pos : 0 < η := otParamEta_pos hC₁ hC₂ le_rfl hε₀0 hnε
  have hη_lo : (1 : ℝ) / (3 * 10 ^ 9) < η := by
    rw [show η = C₂ ^ 2 * ε₀ / (Real.sqrt B * Real.log 2) from otParamEta_def C₁ C₂ 2 ε₀, hε₀_eq]
    have hden : Real.sqrt B * Real.log 2 < 12 :=
      (mul_lt_mul hsqrtB_hi hlog2_hi.le (Real.log_pos (by norm_num)) (by norm_num)).trans
        (by norm_num)
    rw [lt_div_iff₀ (mul_pos (by linarith) (by linarith))]
    calc (1 : ℝ) / (3 * 10 ^ 9) * (Real.sqrt B * Real.log 2)
        < (1 : ℝ) / (3 * 10 ^ 9) * 12 := by linarith
      _ ≤ C₂ ^ 2 * (1 / 2) := by norm_num [C₂]
  have hη_hi : η < 1 / 10 ^ 9 := by
    rw [show η = C₂ ^ 2 * ε₀ / (Real.sqrt B * Real.log 2) from otParamEta_def C₁ C₂ 2 ε₀, hε₀_eq]
    have hden : 11 < Real.sqrt B * Real.log 2 :=
      (by norm_num : (11 : ℝ) < 16 * (69 / 100)).trans
        (mul_lt_mul hsqrtB_lo hlog2_lo.le (by norm_num) (by linarith))
    rw [div_lt_iff₀ (mul_pos (by linarith) (by linarith))]
    calc C₂ ^ 2 * (1 / 2) < 1 / 10 ^ 9 * 11 := by norm_num [C₂]
      _ < 1 / 10 ^ 9 * (Real.sqrt B * Real.log 2) := by linarith
  have hη_le : η ≤ 1 / 2 := by linarith
  have hC_eta : 15 * C₂ ^ 2 / C₃ ≤ 1 / (40 * Real.exp 1) := by
    have h1 : 1 / (40 * (28 / 10 : ℝ)) ≤ 1 / (40 * Real.exp 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [Real.exp_one_lt_d9])
    norm_num [C₂, C₃] at h1 ⊢; linarith
  have hηPR_lo : (1 : ℝ) / (2 * 10 ^ 5) < ηPR := by
    rw [show ηPR = C₂ / Real.sqrt B from otParamEtaPR_def C₁ C₂ 2 ε₀, lt_div_iff₀ (by linarith)]
    norm_num [C₂]; linarith
  have hηPR_hi : ηPR < 1 / 160000 := by
    rw [show ηPR = C₂ / Real.sqrt B from otParamEtaPR_def C₁ C₂ 2 ε₀, div_lt_iff₀ (by linarith)]
    norm_num [C₂]; linarith
  have hηB_hi : η * B < 1 / 10 ^ 6 :=
    (mul_lt_mul hη_hi hB_hi.le (by linarith) (by norm_num)).trans (by norm_num)
  have hS_lo : (3 : ℝ) / (2 * 10 ^ 5) < 3 * ηPR + η * B := by
    have h1 : 0 < η * B := mul_pos hη_pos (by linarith); linarith
  have hS_hi : 3 * ηPR + η * B < 79 / 4000000 := by linarith
  have hS_log2 : 3 * ηPR + η * B ≤ Real.log 2 := by linarith
  have hexpB_le : Real.exp (-B) ≤ (1 / 2 : ℝ) ^ 100 := witness_exp_neg_le_half_pow_100 hB_lo
  have hB_exp : 2 * Real.exp (-B) ≤ Real.exp 1 * (2 : ℝ)⁻¹ := by
    have hpow_le : ((1 / 2 : ℝ) ^ 100) ≤ 1 / 2 := by norm_num
    linarith [Real.exp_one_gt_d9]
  have hMadj : (1 + (2 : ℝ) * Real.exp (-B)) * Real.exp (3 * ηPR + η * B) ≤ Real.exp (1 / 2) :=
    witness_madj_le hexpB_le hS_hi
  have hgeom : Real.exp (-B) / (1 - Real.exp (-(3 * ηPR + η * B))) ≤ (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ :=
    witness_geom_le hexpB_le hS_lo
  have hΔ_lo : 47 / 1000 < 30 * C₂ * Real.sqrt B - η * B := by
    have h30 : 48 / 1000 < 30 * C₂ * Real.sqrt B := by norm_num [C₂]; linarith
    linarith
  have hΔ_nn : 0 ≤ 30 * C₂ * Real.sqrt B - η * B :=
    (show (0 : ℝ) ≤ 47 / 1000 by norm_num).trans hΔ_lo.le
  have hτ₀Δ : 2 * B ≤ (Nat.floor (1 / (4 * (3 * ηPR + η * B))) : ℝ) *
      (30 * C₂ * Real.sqrt B - η * B) := by
    have hfl_ge : (12658 : ℝ) ≤ Nat.floor (1 / (4 * (3 * ηPR + η * B))) := by
      have h1 : (12658 : ℝ) ≤ 1 / (4 * (3 * ηPR + η * B)) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      exact_mod_cast Nat.le_floor (by exact_mod_cast h1)
    have hprod : 560 ≤ (Nat.floor (1 / (4 * (3 * ηPR + η * B))) : ℝ) *
        (30 * C₂ * Real.sqrt B - η * B) :=
      (by norm_num : (560 : ℝ) ≤ 12658 * (47 / 1000)).trans
        (mul_le_mul hfl_ge hΔ_lo.le (by norm_num) (by positivity))
    linarith
  have hfirst : Real.exp (-C₄ * Real.log ((2 : ℝ) / ε₀)) *
      (2 * Real.sqrt B * Real.log 2 / C₂) ≤ ε₀ ^ 2 := by
    have hexp_eq : Real.exp (-C₄ * Real.log ((2 : ℝ) / ε₀)) = ((1 / 2 : ℝ) ^ 100) := by
      rw [hlog4_eq,
        show -C₄ * (2 * Real.log 2) = -((100 : ℕ) * Real.log 2) by norm_num [C₄]; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    have hnum_le : 2 * Real.sqrt B * Real.log 2 / C₂ ≤ 300000 := by
      have hmul : 2 * Real.sqrt B * Real.log 2 ≤ 30 :=
        (mul_le_mul (by linarith : 2 * Real.sqrt B ≤ 2 * 17) hlog2_hi.le
          (Real.log_pos (by norm_num)).le (by norm_num)).trans (by norm_num)
      calc 2 * Real.sqrt B * Real.log 2 / C₂ = 2 * Real.sqrt B * Real.log 2 * 10000 := by
            norm_num [C₂]; ring
        _ ≤ 300000 := by linarith
    rw [hexp_eq, hε₀_eq]
    exact (mul_le_mul (by norm_num : ((1 / 2 : ℝ) ^ 100) ≤ 1 / 10 ^ 8) hnum_le (by positivity)
      (by norm_num)).trans (by norm_num)
  have hsecond : (8 * (2 : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) *
      Real.exp (-B) / η ≤ ε₀ ^ 2 := by
    have hden1 : 24 / 1000 ≤ 15 * C₂ * Real.sqrt B := by norm_num [C₂]; linarith
    have hdiv1 : 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B) ≤ 200 := by
      rw [div_le_iff₀ ((by norm_num : (0 : ℝ) < 24 / 1000).trans_le hden1)]
      norm_num [C₃]; linarith
    have hnum_le : (8 * (2 : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) ≤
        216 / 10 ^ 14 :=
      (mul_le_mul (by linarith : 8 * (2 : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B) ≤ 216)
        (hexpB_le.trans (by norm_num : ((1 / 2 : ℝ) ^ 100) ≤ (10 ^ 14 : ℝ)⁻¹))
        (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num)
    rw [hε₀_eq, div_le_iff₀ hη_pos]
    exact hnum_le.trans
      ((by norm_num : (216 / 10 ^ 14 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * (1 / (3 * 10 ^ 9))).trans
        (mul_le_mul_of_nonneg_left hη_lo.le (by norm_num)))
  obtain ⟨pStar, μStar, hpStar, hμStar, hsaddle, hpStar_pos, -, -, -⟩ :=
    exists_isSaddlePointOn_regGame_pos_softmax W₀ r c
      (fun i ↦ otParamTauP_nonneg 2 hC₂.le hε₀0.le (hr.nonneg i))
      (fun j ↦ otParamTauMu_pos hC₁ hC₂ hC₃ le_rfl hε₀0 hnε (hc.nonneg j))
      (fun i h ↦ otParamTauP_eq_zero_imp hC₂.ne' le_rfl hε₀0.ne' h)
  have hstep := fun t ↦ genKL_step_le (by simp : Fintype.card (Fin 2) = 2) le_rfl hε₀0 hε₀1
    hC₁ hC₂ hC₃ le_rfl hW₀_norm.le hr.nonneg hr.sum_eq_one hc.nonneg hpStar hμStar hpStar_pos
    hsaddle hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ t
  have hgeom_all := fun t ↦ genKL_le_geom (by simp : Fintype.card (Fin 2) = 2) le_rfl hε₀0 hε₀1
    hC₁ hC₂ hC₃ le_rfl hW₀_norm.le hr.nonneg hr.sum_eq_one hc.nonneg hc.sum_eq_one hpStar hμStar
    hpStar_pos hsaddle hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ t
  have hconv := otExtragradPlan_mem_and_otCost_le_of_params
    (by simp : Fintype.card (Fin 2) = 2) le_rfl hr hc (by norm_num [ε]) hε_lt_W
    hC₁ hC₂ hC₃ le_rfl hη_le hC_eta hS_log2 hB_exp hMadj hgeom hΔ_nn hτ₀Δ (by linarith)
    (Nat.le_ceil _) hfirst hsecond
    (by linarith [show 144 * C₂ ≤ 16 by norm_num [C₂]]) (by norm_num [C₁, C₂])
  exact ⟨pStar, μStar, hpStar, hμStar, hstep, hgeom_all, hconv.1, hconv.2⟩

/-- Active nontrivial `Fin 2` witness with scaled cost matrix `W = 2 • 1` (`‖W‖ = 2`), boundary
marginal `r 1 = 0`, and explicit parameters `C₁ = 200, C₂ = 1 / 10000, C₃ = 1, ε = 1`: exercises
`genKL_step_le`, `genKL_le_geom`, `otExtragradPlan_mem_transportPolytope`, and
`otExtragradPlan_mem_and_otCost_le_of_params` simultaneously. -/
theorem exists_nontrivial_stepBounds_fin_two :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι)
      (W : Matrix ι ι ℝ) (r c : ι → ℝ) (C₁ C₂ C₃ ε : ℝ) (tMax : ℕ)
      (pStar : ι → ι → ℝ) (μStar : ι → Bool → ℝ),
      let W₀ : Matrix ι ι ℝ := (‖W‖)⁻¹ • W
      let ε₀ : ℝ := ε / ‖W‖
      let n : ℕ := Fintype.card ι
      let B := otParamB C₁ n ε₀
      let η := otParamEta C₁ C₂ n ε₀
      let ημ := otParamEtaMu C₁ C₂ C₃ n ε₀ c
      let ηPR := otParamEtaPR C₁ C₂ n ε₀
      let invEtaP := otParamInvEtaP C₁ C₂ n ε₀ r
      ‖W‖ = 2 ∧ 0 < ε ∧ ε < ‖W‖ ∧
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧ (∃ i, r i = 0) ∧
      (∀ i, ProbabilityTheory.IsProbDist (pStar i)) ∧
      (∀ j, ProbabilityTheory.IsProbDist (μStar j)) ∧
      (∀ t : ℕ,
        genKL invEtaP ημ pStar μStar
            (otP W₀ r c B η ημ ηPR (t + 1)) (otMu W₀ r c B η ημ ηPR (t + 1)) ≤
          (1 - η) * genKL invEtaP ημ pStar μStar
              (otP W₀ r c B η ημ ηPR t) (otMuAdj W₀ r c B η ημ ηPR t) +
            8 * (n : ℝ) * Real.exp (-B)) ∧
      (∀ t : ℕ,
        genKL invEtaP ημ pStar μStar
            (otP W₀ r c B η ημ ηPR t) (otMu W₀ r c B η ημ ηPR t) ≤
          (1 - η) ^ t * genKL invEtaP ημ pStar μStar otPInit otMuInit +
            (8 * (n : ℝ) + 2 * (1 + C₃) / (15 * C₂ * Real.sqrt B)) * Real.exp (-B) / η) ∧
      otExtragradPlan W r c C₁ C₂ C₃ ε tMax ∈ Matrix.transportPolytope r c ∧
      (∀ PStar ∈ Matrix.transportPolytope r c,
        otCost W (otExtragradPlan W r c C₁ C₂ C₃ ε tMax) ≤ otCost W PStar + ε) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let r : Fin 2 → ℝ := Pi.single 0 1
  let c : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  have hW_norm : ‖W‖ = 2 := by
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by simp
    rw [show W = (2 : ℝ) • 1 from rfl, norm_smul, Real.norm_eq_abs, h1]; norm_num
  have hr : ProbabilityTheory.IsProbDist r := ProbabilityTheory.isProbDist_pi_single 0
  have hc : ProbabilityTheory.IsProbDist c := GameTheory.isProbDist_uniform (A := Fin 2)
  obtain ⟨pStar, μStar, hpStar, hμStar, hstep, hgeom_all, hmem, hcost⟩ :=
    witness_params_fin_two W r c hW_norm hr hc
  let tMax : ℕ := Nat.ceil (50 / otParamEta 200 (1 / 10000) 2 (1 / ‖W‖) *
    Real.log ((2 : ℝ) / (1 / ‖W‖)))
  refine ⟨Fin 2, inferInstance, inferInstance, W, r, c, 200, 1 / 10000, 1, 1, tMax,
    pStar, μStar, hW_norm, by norm_num, by rw [hW_norm]; norm_num, hr, hc, ⟨1, by simp [r]⟩,
    hpStar, hμStar, hstep, hgeom_all, hmem, hcost⟩

/-- Negative sharpness witness on `Fin 2`: when the marginals `(r, c)` are unbalanced
(`∑ i, r i ≠ ∑ j, c j`), `otExtragradPlan` cannot lie in `Matrix.transportPolytope r c`. -/
theorem exists_otExtragradPlan_not_mem_transportPolytope_of_sum_ne :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ),
      (∀ i, 0 ≤ r i) ∧ (∀ j, 0 ≤ c j) ∧ ∑ i, r i ≠ ∑ j, c j ∧
      otExtragradPlan W r c 1 1 1 1 0 ∉ Matrix.transportPolytope r c := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let r : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let c : Fin 2 → ℝ := fun _ ↦ 1
  have hmass : ∑ i, r i ≠ ∑ j, c j := by simp [r, c]
  refine ⟨W, r, c, fun _ ↦ by norm_num [r], fun _ ↦ by norm_num [c], hmass, ?_⟩
  rw [otExtragradPlan_def]
  exact Matrix.altschulerRound_not_mem_transportPolytope_of_sum_ne _ hmass

end Witnesses


end Papers.arxiv_2301_13006
end
