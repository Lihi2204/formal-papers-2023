module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.SeralmCoulombModel

/-!
# Concrete Repulsive Coulomb MMOT Non-Vacuity Witnesses for S-ERALM

Concrete non-degenerate 3-electron (`N = 2` blocks) equimass repulsive Coulomb multi-marginal
optimal transport (MMOT) instances jointly inhabiting all hypotheses of
`seralm_average_residual_prob_bound` (with strict subsampling `p* = 3 / 4 < 1` and strictly
positive joint event probability) and `seralm_asymptotic_average_residual_in_prob` (with refining
mesh size `K k = 2 ^ 20 * (k + 1) → +∞`) under standard Lean axioms.

## Main declarations

* `mmot_seralm_nonvacuity_witness`: concrete `K = 2 ^ 20`, `n_s = 3 * 2 ^ 38` (`p* = 3 / 4 < 1`)
  repulsive Coulomb MMOT non-vacuity witness for `seralm_average_residual_prob_bound`.
* `mmot_seralm_asymptotic_nonvacuity_witness`: concrete refining mesh sequence
  `K k = 2 ^ 20 * (k + 1)` repulsive Coulomb MMOT witness for
  `seralm_asymptotic_average_residual_in_prob`.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):
* Section 4, Theorem 2 and Corollary 2 and Section 5.1:
  `mmot_seralm_nonvacuity_witness`, `mmot_seralm_asymptotic_nonvacuity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2306_16763

private lemma exp_one_and_log_two_bounds :
    (2 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 4 ∧ 1 / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    have h1 := (by norm_num : (1 / 2 : ℝ) ≤ -(1 / 2) + 1).trans (Real.add_one_le_exp (-(1 / 2)))
    have hp : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have he4 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_lo : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_log (Real.exp_pos 1) (he4.trans_eq (by norm_num : (4 : ℝ) = 2 ^ 2))
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h; linarith
  exact ⟨he2, he4, hlog_lo, Real.log_exp 1 ▸ Real.log_le_log zero_lt_two he2⟩

private lemma mmot_seralm_nonvacuity_witness_aux (K n_s_val : ℕ)
    (hK_eq : K = 2 ^ 20) (hns_eq : n_s_val = 3 * 2 ^ 38) :
    let m : Fin 2 → ℕ := fun _ ↦ K
    let n : Fin 2 → ℕ := fun _ ↦ K
    let ρ : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    let a : ∀ i, Fin (m i) → ℝ := fun _ ↦ ρ
    let b : ∀ i, Fin (n i) → ℝ := fun _ ↦ ρ
    let bary : Fin K → ℝ := fun r ↦ (r : ℝ)
    let C : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun r c ↦ if r = c then 0 else |bary r - bary c|⁻¹
    let β : ℝ := 1 / (K : ℝ)
    let L : ℝ := Real.sqrt (2 : ℕ) *
      (‖fun l : Fin K ↦ (ρ l)⁻¹‖ * matNorm C + |β| * ‖fun l ↦ ((ρ l)⁻¹) ^ 2‖)
    let X₀ : BlockMatrix m n := fun i ↦ outerProd (a i) (b i)
    let fLow : ℝ := 0
    let tMax : ℕ := 1
    let lamHat : ℝ := 100
    let gamma : ℝ := 0
    let nu : ℝ := 1
    let c1 : ℝ := 2 * Real.exp 1
    let c2_hat : ℝ := 4 * Real.exp 2
    let eps : ℝ := 1
    let zeta : ℝ := 1
    let iota : ℝ := 1 / 8
    let n_s : Fin 2 → ℕ := fun _ ↦ n_s_val
    ∃ (X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n)
      (Feas : Set (SeralmSampleSpace m n tMax)),
      0 < L ∧ HasBlockLipschitzGrad a b L (mmotObj C ρ β) (mmotGrad C ρ β) ∧
      (∀ Y ∈ multiTransportPolytope a b, fLow ≤ mmotObj C ρ β Y) ∧
      IsAdaptedSeralmTrajectory a b (eralmOptimalStepSize a b L (mmotObj C ρ β X₀) fLow tMax)
        tMax X₀ X Xtilde ∧
      MeasurableSet Feas ∧
      HasSeralmKernelSampling a b (mmotGrad C ρ β) lamHat gamma nu c1 c2_hat eps n_s tMax
        X Xtilde Feas ∧
      (∀ i, 152 < m i + n i ∧
        Real.exp (Real.sqrt (seralmSpectralConst c1 eps zeta)) < ((m i + n i : ℕ) : ℝ)) ∧
      (∀ ω (t : Fin tMax) i j k,
        inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)) j k = 3 / 4 ∧
        (3 / 4 : ℝ) < 1) ∧
      0 < (seralmMeasure m n tMax).real {ω ∈ Feas |
        (∀ t : Fin tMax, IsSeralmStep a b (mmotGrad C ρ β) (fun _ ↦ lamHat)
          (fun _ ↦ eralmOptimalStepSize a b L (mmotObj C ρ β X₀) fLow tMax)
          (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
          (fun i ↦ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
          (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
        0 ≤ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax,
          totalResidual a b (mmotGrad C ρ β) (X ω t) ∧
        (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax,
          totalResidual a b (mmotGrad C ρ β) (X ω t) ≤
          seralmUpperBound a b L (mmotObj C ρ β X₀) fLow tMax lamHat gamma iota c2_hat
            (seralmSpectralConst c1 eps zeta) n_s} := by
  intro m n ρ a b bary C β L X₀ fLow tMax lamHat gamma nu c1 c2_hat eps zeta iota n_s
  obtain ⟨he2, he4, hlog2_lo, hlog2_hi⟩ := exp_one_and_log_two_bounds
  have hK_ge1024 : 1024 ≤ K := hK_eq ▸
    (by norm_num : 1024 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hK_r : (K : ℝ) = (2 : ℝ) ^ 20 := by rw [hK_eq, Nat.cast_pow, Nat.cast_ofNat]
  have hns_r : (n_s_val : ℝ) = 3 * (2 : ℝ) ^ 38 := by
    rw [hns_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  obtain ⟨hρ_nn, hρ_sum, hw_eq, _, _⟩ := equimass_margin_and_sampling (K := K) (by omega)
  have hC_eq : C = Matrix.of fun r c : Fin K ↦
      if r = c then 0 else |(r : ℝ) / 1 - (c : ℝ) / 1|⁻¹ := by
    ext r c; simp [C, bary]
  have hmmot1 := mmot_coulomb_bounds (K := K) (scale := 1) (by omega) zero_lt_one
  dsimp only at hmmot1; rw [← hC_eq] at hmmot1
  obtain ⟨hC_nn, hgrad4, hfX₀_pos, _, hL_pos, _, hstep_le1⟩ := hmmot1
  have hLip := hasBlockLipschitzGrad_mmotObj a b C ρ β
  have hfLow : ∀ Y ∈ multiTransportPolytope a b, fLow ≤ mmotObj C ρ β Y := fun Y hY ↦
    mmotObj_nonneg_of_nonneg hC_nn hρ_nn (by positivity)
      (fun i r c ↦ (mem_transportPolytope_iff.1 (hY i)).1 r c)
  have halpha := eralmOptimalStepSize_mem_Ioc (N := 2) (by norm_num) (fun _ ↦ hρ_nn) (fun _ ↦ hρ_nn)
    (fun _ ↦ hρ_sum) (fun _ ↦ hρ_sum) hL_pos hfX₀_pos Nat.zero_lt_one
    (by simpa only [tMax, Nat.cast_one, Nat.cast_ofNat] using hstep_le1)
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) hlog2_lo
  have h2K_r : ((K + K : ℕ) : ℝ) = (2 : ℝ) ^ 21 := by rw [Nat.cast_add, hK_r]; norm_num
  have hns_lb : 8 * ((K + K : ℕ) : ℝ) ^ (1 - 2 * (1 : ℝ)) *
      (Real.log ((K + K : ℕ) : ℝ)) ^ 4 /
      ((1 - 0) * minMarginWeight ρ ρ * (Real.log (1 + 1)) ^ 4) ≤ (n_s_val : ℝ) := by
    rw [hw_eq, h2K_r, show (1 + 1 : ℝ) = 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
      show (1 - 2 * (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, hK_r, hns_r]
    field_simp [hlog2_pos.ne']; norm_num
  have hns_cap : (n_s_val : ℝ) ≤ (K : ℝ) * (K : ℝ) := by rw [hK_r, hns_r]; norm_num
  obtain ⟨X, Xtilde, Feas, htraj, hFeas_m, hsamp_raw, hp_const, _, hFeas_high⟩ :=
    exists_equimass_seralm_model (K := K) (tMax := tMax) (n_s := n_s_val) (B := 1)
      (by omega) halpha (by norm_num : (0 : ℝ) < lamHat) (mmotGrad C ρ β)
      (fun Y hY i r c ↦ ⟨(hgrad4 Y hY i r c).1,
        (hgrad4 Y hY i r c).2.trans (by norm_num [lamHat])⟩)
      hns_lb hns_cap
  have hsamp : HasSeralmKernelSampling a b (mmotGrad C ρ β) lamHat gamma nu c1 c2_hat eps n_s
      tMax X Xtilde Feas := by
    simpa only [c1, c2_hat, mul_one, show (2 : ℝ) * 1 = 2 by norm_num] using hsamp_raw
  have hdim : ∀ i : Fin 2, 152 < m i + n i ∧
      Real.exp (Real.sqrt (seralmSpectralConst c1 eps zeta)) < ((m i + n i : ℕ) : ℝ) := fun _ ↦ by
    refine ⟨by dsimp only [m, n]; omega, ?_⟩
    have hc3_lt : seralmSpectralConst c1 eps zeta < 25 := by
      rw [seralmSpectralConst_def]; dsimp only [c1, eps, zeta]
      rw [show (1 + 1 : ℝ) = 2 by norm_num]
      have hsq : (Real.log 2) ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ hlog2_pos.le hlog2_hi 2).trans_eq (one_pow 2)
      calc 2 * Real.exp 1 * (2 + 1) * (Real.log 2) ^ 2 ≤ 24 * 1 :=
            mul_le_mul (by linarith) hsq (sq_nonneg _) (by norm_num)
        _ < 25 := by norm_num
    have hrt_lt : Real.sqrt (seralmSpectralConst c1 eps zeta) < 5 :=
      (Real.sqrt_lt_sqrt (seralmSpectralConst_pos (by dsimp only [c1]; positivity) zero_lt_one
        zero_le_one).le hc3_lt).trans_eq
        (by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hexp5 : Real.exp 5 ≤ 1024 := by
      rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he4 5).trans (by norm_num)
    dsimp only [m, n]; rw [h2K_r]
    exact (Real.exp_lt_exp.2 hrt_lt).trans_le (hexp5.trans (by norm_num))
  have hexp_neg_le : ∀ {x : ℝ}, 24 ≤ x → Real.exp (-x) ≤ 1 / 16777216 := fun {x} hx ↦ by
    have h24 : (16777216 : ℝ) ≤ Real.exp x :=
      ((show (16777216 : ℝ) = 2 ^ 24 by norm_num) ▸
        (pow_le_pow_left₀ zero_le_two he2 24).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)).trans (Real.exp_le_exp.2 hx)
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h24
  have hFeas_ge : 3 / 4 ≤ (seralmMeasure m n tMax).real Feas := by
    have hp_val : (n_s_val : ℝ) / ((K : ℝ) * (K : ℝ)) = 3 / 4 := by rw [hK_r, hns_r]; norm_num
    have h1 : (max 0 (1 - 2 * (K : ℝ) *
        Real.exp (-2 * (3 / 4 - 5 / 8) ^ 2 * (K : ℝ)))) ^ (2 * tMax) ≤
        (seralmMeasure m n tMax).real Feas := by
      simpa only [hp_val] using hFeas_high (by rw [hp_val]; norm_num)
    have he_small : Real.exp (-2 * (3 / 4 - 5 / 8) ^ 2 * (K : ℝ)) ≤ 1 / 16777216 := by
      rw [show -2 * (3 / 4 - 5 / 8) ^ 2 * (K : ℝ) = -(2 * (3 / 4 - 5 / 8) ^ 2 * (K : ℝ)) by ring]
      exact hexp_neg_le (x := 2 * (3 / 4 - 5 / 8) ^ 2 * (K : ℝ)) (by rw [hK_r]; norm_num)
    have hb_ge : (7 / 8 : ℝ) ≤ max 0 (1 - 2 * (K : ℝ) *
        Real.exp (-2 * (3 / 4 - 5 / 8) ^ 2 * (K : ℝ))) := by
      refine le_max_of_le_right ?_
      have := mul_le_mul_of_nonneg_left he_small (show (0 : ℝ) ≤ 2 * (K : ℝ) by positivity)
      rw [hK_r] at this ⊢; linarith
    have hp2 : (3 / 4 : ℝ) ≤ (max 0 (1 - 2 * (K : ℝ) *
        Real.exp (-2 * (3 / 4 - 5 / 8) ^ 2 * (K : ℝ)))) ^ (2 * tMax) := by
      dsimp only [tMax]; rw [mul_one]
      exact (by norm_num : (3 / 4 : ℝ) ≤ (7 / 8) ^ 2).trans (pow_le_pow_left₀ (by norm_num) hb_ge 2)
    exact hp2.trans h1
  have hstep_ge : ∀ i : Fin 2, (7 / 8 : ℝ) ≤ seralmStepProb (m i) (n i) eps zeta iota := fun _ ↦ by
    rw [seralmStepProb_def]; refine le_max_of_le_right ?_
    have hlog21 : Real.log ((m 0 + n 0 : ℕ) : ℝ) = 21 * Real.log 2 := by
      dsimp only [m, n]; rw [h2K_r, Real.log_pow, Nat.cast_ofNat]
    have harg1 : 24 ≤ 16 * zeta ^ 2 * (Real.log ((m 0 + n 0 : ℕ) : ℝ)) ^ 4 / eps ^ 4 := by
      rw [hlog21]; dsimp only [zeta, eps]
      have hpow : (1 / 16 : ℝ) ≤ (Real.log 2) ^ 4 :=
        (by norm_num : (1 / 16 : ℝ) = (1 / 2) ^ 4) ▸ pow_le_pow_left₀ (by norm_num) hlog2_lo 4
      linarith [show 16 * (1 : ℝ) ^ 2 * (21 * Real.log 2) ^ 4 / 1 ^ 4 =
        16 * 21 ^ 4 * (Real.log 2) ^ 4 by ring]
    have he1 : Real.exp (-16 * zeta ^ 2 * (Real.log ((m 0 + n 0 : ℕ) : ℝ)) ^ 4 / eps ^ 4) ≤
        1 / 16777216 := by
      rw [show -16 * zeta ^ 2 * (Real.log ((m 0 + n 0 : ℕ) : ℝ)) ^ 4 / eps ^ 4 =
        -(16 * zeta ^ 2 * (Real.log ((m 0 + n 0 : ℕ) : ℝ)) ^ 4 / eps ^ 4) by ring]
      exact hexp_neg_le harg1
    have he2' : Real.exp (-2 * iota ^ 2 * ((m 0 : ℝ) * (n 0 : ℝ))) ≤ 1 / 16777216 := by
      have harg2 : 24 ≤ 2 * iota ^ 2 * ((m 0 : ℝ) * (n 0 : ℝ)) := by
        dsimp only [m, n, iota]; rw [hK_r]; norm_num
      rw [show -2 * iota ^ 2 * ((m 0 : ℝ) * (n 0 : ℝ)) =
        -(2 * iota ^ 2 * ((m 0 : ℝ) * (n 0 : ℝ))) by ring]
      exact hexp_neg_le harg2
    dsimp only [m, n]; linarith
  have hjoint := (seralm_average_residual_prob_bound (N := 2) (by norm_num) (fun _ ↦ hρ_nn)
    (fun _ ↦ hρ_nn) (fun _ ↦ hρ_sum) (fun _ ↦ hρ_sum) hL_pos hLip fLow hfLow
    (by norm_num : (0 : ℝ) < lamHat) Nat.zero_lt_one htraj hsamp zero_lt_one
    (by norm_num : (0 : ℝ) < iota) hdim).2 hFeas_m
  have hprod_ge : (3 / 4 : ℝ) ≤ ∏ i : Fin 2, (seralmStepProb (m i) (n i) eps zeta iota) ^ tMax := by
    rw [Fin.prod_univ_two]; dsimp only [tMax]; rw [pow_one]
    exact (by norm_num : (3 / 4 : ℝ) ≤ (7 / 8) * (7 / 8)).trans
      (mul_le_mul (hstep_ge 0) (hstep_ge 1) (by norm_num) (seralmStepProb_nonneg _ _ _ _ _))
  have hpos_rhs : (0 : ℝ) <
      (∏ i : Fin 2, (seralmStepProb (m i) (n i) eps zeta iota) ^ tMax : ℝ) -
        (1 - (seralmMeasure m n tMax).real Feas) := sub_pos.2 (by linarith)
  refine ⟨X, Xtilde, Feas, hL_pos, hLip, hfLow, htraj, hFeas_m, hsamp, hdim, fun ω t i j k ↦
    ⟨(hp_const ω t i j k).trans (by rw [hK_r, hns_r]; norm_num), by norm_num⟩,
    hpos_rhs.trans_le hjoint⟩

/-- **Concrete 3-electron repulsive Coulomb MMOT non-vacuity witness for S-ERALM**:
on the `N = 2`, `K = 2 ^ 20` equimass 1D Coulomb MMOT instance with sample budget `n_s = 3 * 2 ^ 38`
(so every inclusion probability is strictly subsampled at `p* = 3 / 4 < 1`), all hypotheses of
`seralm_average_residual_prob_bound` hold jointly and the joint event where `Feas` holds, every
step is an exact `IsSeralmStep`, and `0 ≤ avgRes ω ≤ seralmUpperBound ...` has strictly positive
probability on `seralmMeasure`. -/
theorem mmot_seralm_nonvacuity_witness :
    let K : ℕ := 2 ^ 20
    let m : Fin 2 → ℕ := fun _ ↦ K
    let n : Fin 2 → ℕ := fun _ ↦ K
    let ρ : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    let a : ∀ i, Fin (m i) → ℝ := fun _ ↦ ρ
    let b : ∀ i, Fin (n i) → ℝ := fun _ ↦ ρ
    let bary : Fin K → ℝ := fun r ↦ (r : ℝ)
    let C : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun r c ↦ if r = c then 0 else |bary r - bary c|⁻¹
    let β : ℝ := 1 / (K : ℝ)
    let L : ℝ := Real.sqrt (2 : ℕ) *
      (‖fun l : Fin K ↦ (ρ l)⁻¹‖ * matNorm C + |β| * ‖fun l ↦ ((ρ l)⁻¹) ^ 2‖)
    let X₀ : BlockMatrix m n := fun i ↦ outerProd (a i) (b i)
    let fLow : ℝ := 0
    let tMax : ℕ := 1
    let lamHat : ℝ := 100
    let gamma : ℝ := 0
    let nu : ℝ := 1
    let c1 : ℝ := 2 * Real.exp 1
    let c2_hat : ℝ := 4 * Real.exp 2
    let eps : ℝ := 1
    let zeta : ℝ := 1
    let iota : ℝ := 1 / 8
    let n_s : Fin 2 → ℕ := fun _ ↦ 3 * 2 ^ 38
    ∃ (X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n)
      (Feas : Set (SeralmSampleSpace m n tMax)),
      0 < L ∧ HasBlockLipschitzGrad a b L (mmotObj C ρ β) (mmotGrad C ρ β) ∧
      (∀ Y ∈ multiTransportPolytope a b, fLow ≤ mmotObj C ρ β Y) ∧
      IsAdaptedSeralmTrajectory a b (eralmOptimalStepSize a b L (mmotObj C ρ β X₀) fLow tMax)
        tMax X₀ X Xtilde ∧
      MeasurableSet Feas ∧
      HasSeralmKernelSampling a b (mmotGrad C ρ β) lamHat gamma nu c1 c2_hat eps n_s tMax
        X Xtilde Feas ∧
      (∀ i, 152 < m i + n i ∧
        Real.exp (Real.sqrt (seralmSpectralConst c1 eps zeta)) < ((m i + n i : ℕ) : ℝ)) ∧
      (∀ ω (t : Fin tMax) i j k,
        inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)) j k = 3 / 4 ∧
        (3 / 4 : ℝ) < 1) ∧
      0 < (seralmMeasure m n tMax).real {ω ∈ Feas |
        (∀ t : Fin tMax, IsSeralmStep a b (mmotGrad C ρ β) (fun _ ↦ lamHat)
          (fun _ ↦ eralmOptimalStepSize a b L (mmotObj C ρ β X₀) fLow tMax)
          (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
          (fun i ↦ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
          (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
        0 ≤ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax,
          totalResidual a b (mmotGrad C ρ β) (X ω t) ∧
        (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax,
          totalResidual a b (mmotGrad C ρ β) (X ω t) ≤
          seralmUpperBound a b L (mmotObj C ρ β X₀) fLow tMax lamHat gamma iota c2_hat
            (seralmSpectralConst c1 eps zeta) n_s} :=
  mmot_seralm_nonvacuity_witness_aux (2 ^ 20) (3 * 2 ^ 38) rfl rfl

private lemma mmot_seralm_asymptotic_nonvacuity_witness_aux (B0 : ℕ) (hB0 : B0 = 2 ^ 20) :
    let K : ℕ → ℕ := fun k ↦ B0 * (k + 1)
    let m : ℕ → Fin 2 → ℕ := fun k _ ↦ K k
    let n : ℕ → Fin 2 → ℕ := fun k _ ↦ K k
    let ρ : ∀ k, Fin (K k) → ℝ := fun k _ ↦ (1 : ℝ) / (K k : ℝ)
    let a : ∀ k i, Fin (m k i) → ℝ := fun k _ ↦ ρ k
    let b : ∀ k i, Fin (n k i) → ℝ := fun k _ ↦ ρ k
    let lamHat : ℕ → ℝ := fun k ↦ 1 / ((K k : ℝ) * (Real.log (2 * (K k : ℝ))) ^ 2)
    let bary : ∀ k, Fin (K k) → ℝ := fun k r ↦ (r : ℝ) / lamHat k
    let C : ∀ k, Matrix (Fin (K k)) (Fin (K k)) ℝ :=
      fun k ↦ Matrix.of fun r c ↦ if r = c then 0 else |bary k r - bary k c|⁻¹
    let β : ℕ → ℝ := fun k ↦ lamHat k / (K k : ℝ)
    let L : ℕ → ℝ := fun k ↦ Real.sqrt (2 : ℕ) *
      (‖fun l : Fin (K k) ↦ (ρ k l)⁻¹‖ * matNorm (C k) +
        |β k| * ‖fun l ↦ ((ρ k l)⁻¹) ^ 2‖)
    let X₀ : ∀ k, BlockMatrix (m k) (n k) := fun k i ↦ outerProd (a k i) (b k i)
    let fLow : ℝ := 0
    let tMax : ℕ → ℕ := fun k ↦ (2 * K k) ^ 2
    let n_s : ℕ → Fin 2 → ℕ := fun k _ ↦ Nat.ceil
      (8 * ((2 * K k : ℕ) : ℝ) ^ (-(1 : ℝ)) * (Real.log ((2 * K k : ℕ) : ℝ)) ^ 4 /
        ((1 / ((K k : ℝ) ^ 2)) * (Real.log 2) ^ 4))
    ∃ (X Xtilde : ∀ k, SeralmSampleSpace (m k) (n k) (tMax k) → ℕ → BlockMatrix (m k) (n k))
      (Feas : ∀ k, Set (SeralmSampleSpace (m k) (n k) (tMax k))),
      HasDiscretizationScaling m n a b L (fun k ↦ mmotObj (C k) (ρ k) (β k))
        (fun k ↦ mmotGrad (C k) (ρ k) (β k)) fLow 1 1 1 ∧
      HasBalancedBlockSizes m n 1 ∧
      Tendsto (fun k ↦ ∑ i : Fin 2, (m k i + n k i)) atTop atTop ∧
      (∀ k, mmotObj (C k) (ρ k) (β k) (X₀ k) ≤ 10) ∧
      (∀ k, 0 < lamHat k) ∧
      Tendsto (fun k ↦ lamHat k * ∑ i : Fin 2, Real.sqrt ((m k i : ℝ) * (n k i : ℝ)) *
        Real.log ((m k i + n k i : ℕ) : ℝ)) atTop (nhds 0) ∧
      (∀ k, IsAdaptedSeralmTrajectory (a k) (b k)
        (eralmOptimalStepSize (a k) (b k) (L k) (mmotObj (C k) (ρ k) (β k) (X₀ k)) fLow (tMax k))
        (tMax k) (X₀ k) (X k) (Xtilde k)) ∧
      (∀ k, HasSeralmKernelSampling (a k) (b k) (mmotGrad (C k) (ρ k) (β k)) (lamHat k) 0 1
        (2 * Real.exp 4) (4 * Real.exp 8) 1 (n_s k) (tMax k) (X k) (Xtilde k) (Feas k)) ∧
      (∀ k, 0 < (seralmMeasure (m k) (n k) (tMax k)).real (Feas k)) ∧
      (∀ {δ : ℝ}, 0 < δ → Tendsto (fun k ↦ (seralmMeasure (m k) (n k) (tMax k)).real
        {ω | ω ∈ Feas k →
          0 ≤ (1 / (tMax k : ℝ)) * ∑ t ∈ Finset.range (tMax k),
            totalResidual (a k) (b k) (mmotGrad (C k) (ρ k) (β k)) (X k ω t) ∧
          (1 / (tMax k : ℝ)) * ∑ t ∈ Finset.range (tMax k),
            totalResidual (a k) (b k) (mmotGrad (C k) (ρ k) (β k)) (X k ω t) ≤ δ})
        atTop (nhds 1)) := by
  intro K m n ρ a b lamHat bary C β L X₀ fLow tMax n_s
  obtain ⟨_, he4, hlog2_lo, _⟩ := exp_one_and_log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) hlog2_lo
  have hB0_ge : 1024 ≤ B0 := hB0 ▸
    (by norm_num : 1024 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hB0_r : (B0 : ℝ) = (2 : ℝ) ^ 20 := by rw [hB0, Nat.cast_pow, Nat.cast_ofNat]
  have hK_ge : ∀ k, 1024 ≤ K k := fun k ↦ hB0_ge.trans (Nat.le_mul_of_pos_right B0 (Nat.succ_pos k))
  have hK_pos : ∀ k, (0 : ℝ) < (K k : ℝ) := fun k ↦ Nat.cast_pos.2 (by have := hK_ge k; omega)
  have h2K_eq : ∀ k (i : Fin 2), ((m k i + n k i : ℕ) : ℝ) = 2 * (K k : ℝ) := fun k _ ↦ by
    dsimp only [m, n]; push_cast; ring
  have hlog2K_ge : ∀ k, 1 ≤ Real.log (2 * (K k : ℝ)) := fun k ↦ by
    have h4 : Real.exp 1 ≤ 2 * (K k : ℝ) := he4.trans (by
      have : (2 : ℝ) ≤ (K k : ℝ) := Nat.cast_le.2 (Nat.le_trans (by decide : 2 ≤ 1024) (hK_ge k))
      linarith)
    exact Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) h4
  have hlam_pos : ∀ k, 0 < lamHat k := fun k ↦ by
    dsimp only [lamHat]; have := hK_pos k; have := hlog2K_ge k; positivity
  have hlam_le1 : ∀ k, lamHat k ≤ 1 := fun k ↦ by
    dsimp only [lamHat]; rw [div_le_one (by have := hK_pos k; have := hlog2K_ge k; positivity)]
    have hK1 : (1 : ℝ) ≤ (K k : ℝ) :=
      Nat.one_le_cast.2 (Nat.le_trans (by decide : 1 ≤ 1024) (hK_ge k))
    nlinarith [one_le_pow₀ (hlog2K_ge k) (n := 2)]
  have hmmot : ∀ k,
      (∀ r c, 0 ≤ C k r c) ∧
      (∀ Y ∈ multiTransportPolytope (a k) (a k), ∀ i r c,
        0 ≤ mmotGrad (C k) (ρ k) (β k) i Y r c ∧
        mmotGrad (C k) (ρ k) (β k) i Y r c ≤ 4 * lamHat k) ∧
      0 < mmotObj (C k) (ρ k) (β k) (X₀ k) ∧
      mmotObj (C k) (ρ k) (β k) (X₀ k) ≤ 10 * lamHat k ∧
      0 < L k ∧ L k ≤ Real.sqrt (2 : ℕ) * ((K k : ℝ) ^ 2 * lamHat k + (K k : ℝ) * lamHat k) ∧
      (mmotObj (C k) (ρ k) (β k) (X₀ k) - 0) /
        (2 * (maxDiamBound (a k) (a k)) ^ 2 * L k * (2 : ℝ) * (2 * Real.sqrt (2 : ℕ) + 1)) ≤ 1 :=
    fun k ↦ mmot_coulomb_bounds (by have := hK_ge k; omega) (hlam_pos k)
  have hL_ub : ∀ k, L k ≤ 1 * ∑ i : Fin 2, ((m k i + n k i : ℕ) : ℝ) ^ (1 : ℝ) := fun k ↦ by
    have hK2lam : (K k : ℝ) ^ 2 * lamHat k ≤ (K k : ℝ) := by
      dsimp only [lamHat]
      have hden : (K k : ℝ) ≤ (K k : ℝ) * (Real.log (2 * (K k : ℝ))) ^ 2 := by
        nlinarith [hK_pos k, one_le_pow₀ (hlog2K_ge k) (n := 2)]
      calc (K k : ℝ) ^ 2 * (1 / ((K k : ℝ) * (Real.log (2 * (K k : ℝ))) ^ 2))
          ≤ (K k : ℝ) ^ 2 * (1 / (K k : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (hK_pos k) hden) (sq_nonneg _)
        _ = (K k : ℝ) := by field_simp [(hK_pos k).ne']
    have hKlam := mul_le_of_le_one_right (hK_pos k).le (hlam_le1 k)
    have hrt2 : Real.sqrt (2 : ℕ) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hsum_eq : (1 : ℝ) * ∑ i : Fin 2, ((m k i + n k i : ℕ) : ℝ) ^ (1 : ℝ) =
        4 * (K k : ℝ) := by simp only [Fin.sum_univ_two, Real.rpow_one, h2K_eq]; ring
    rw [hsum_eq]
    have hmul := mul_le_mul_of_nonneg_right hrt2
      (by positivity : 0 ≤ (K k : ℝ) ^ 2 * lamHat k + (K k : ℝ) * lamHat k)
    exact (hmmot k).2.2.2.2.2.1.trans (by linarith)
  have hK1_nat : ∀ k, 1 ≤ K k := fun k ↦ Nat.le_trans (by decide : 1 ≤ 1024) (hK_ge k)
  have hdisc : HasDiscretizationScaling m n a b L (fun k ↦ mmotObj (C k) (ρ k) (β k))
      (fun k ↦ mmotGrad (C k) (ρ k) (β k)) fLow 1 1 1 :=
    ⟨zero_lt_one, zero_le_one, zero_lt_one, fun k _ ↦ ⟨hK1_nat k, hK1_nat k⟩,
      fun k Y hY ↦ mmotObj_nonneg_of_nonneg (hmmot k).1 (fun _ ↦ by positivity) (by positivity)
        (fun i r c ↦ (mem_transportPolytope_iff.1 (hY i)).1 r c),
      fun _ _ _ ↦ by positivity, fun _ _ _ ↦ by positivity,
      fun k _ ↦ (equimass_margin_and_sampling (hK1_nat k)).2.1,
      fun k _ ↦ (equimass_margin_and_sampling (hK1_nat k)).2.1,
      fun _ _ _ _ ↦ by simp [a, ρ], fun _ _ _ _ ↦ by simp [b, ρ],
      fun k ↦ ⟨(hmmot k).2.2.2.2.1, hasBlockLipschitzGrad_mmotObj (a k) (b k) (C k) (ρ k) (β k),
        hL_ub k⟩⟩
  have hbal : HasBalancedBlockSizes m n 1 := ⟨zero_le_one, fun k i i' ↦ by simp [m, n]⟩
  have hdiv : Tendsto (fun k ↦ ∑ i : Fin 2, (m k i + n k i)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      simp only [Fin.sum_univ_two, m, n, K]
      have hB0_pos : 0 < B0 := Nat.lt_of_lt_of_le (by decide : 0 < 1024) hB0_ge
      have h1 : k ≤ B0 * (k + 1) :=
        (Nat.le_add_right k 1).trans (Nat.le_mul_of_pos_left (k + 1) hB0_pos)
      exact (h1.trans (Nat.le_add_right (B0 * (k + 1)) (B0 * (k + 1)))).trans
        (Nat.le_add_right _ _))
      tendsto_natCast_atTop_atTop
  have hlam_tendsto : Tendsto (fun k ↦ lamHat k * ∑ i : Fin 2,
      Real.sqrt ((m k i : ℝ) * (n k i : ℝ)) * Real.log ((m k i + n k i : ℕ) : ℝ))
      atTop (nhds 0) := by
    have hmaj : Tendsto (fun k ↦ 2 / Real.log (2 * (K k : ℝ))) atTop (nhds 0) := by
      have hK_top : Tendsto (fun k ↦ 2 * (K k : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ by
          have : (k : ℝ) ≤ (K k : ℝ) := Nat.cast_le.2 (by dsimp only [K]; nlinarith)
          linarith) tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hK_top)
    refine squeeze_zero (fun k ↦ mul_nonneg (hlam_pos k).le (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by
        have h2 : (2 : ℝ) ≤ ((m k i + n k i : ℕ) : ℝ) := Nat.cast_le.2 (by
          dsimp [m, n]
          exact Nat.le_trans (by decide : 2 ≤ 2048) (Nat.add_le_add (hK_ge k) (hK_ge k)))
        linarith)))) (fun k ↦ ?_) hmaj
    simp only [Fin.sum_univ_two, h2K_eq]
    have hsq : Real.sqrt ((m k 0 : ℝ) * (n k 0 : ℝ)) = (K k : ℝ) := by
      dsimp only [m, n]; rw [← sq, Real.sqrt_sq (hK_pos k).le]
    rw [hsq]; refine le_of_eq ?_; dsimp only [lamHat]
    field_simp [(hK_pos k).ne', (zero_lt_one.trans_le (hlog2K_ge k)).ne']; ring
  let R : ℕ → ℝ := fun k ↦
    8 * ((2 * K k : ℕ) : ℝ) ^ (-(1 : ℝ)) * (Real.log ((2 * K k : ℕ) : ℝ)) ^ 4 /
      ((1 / ((K k : ℝ) ^ 2)) * (Real.log 2) ^ 4)
  have hR_eq : ∀ k, R k = 4 * (K k : ℝ) * (Real.log (2 * (K k : ℝ)) / Real.log 2) ^ 4 := fun k ↦ by
    dsimp only [R]; rw [Nat.cast_mul, Nat.cast_ofNat, Real.rpow_neg_one, div_pow]
    field_simp [(hK_pos k).ne', hlog2_pos.ne']; ring
  have hR_cap : ∀ k, (n_s k 0 : ℝ) ≤ (K k : ℝ) * (K k : ℝ) := fun k ↦ by
    let u : ℝ := (k + 1 : ℕ)
    have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (Nat.succ_pos k)
    let y : ℝ := Real.sqrt (Real.sqrt u)
    have hy1 : (1 : ℝ) ≤ y := Real.one_le_sqrt.2 (Real.one_le_sqrt.2 hu1)
    have hy4 : y ^ 4 = u := by
      calc y ^ 4 = ((Real.sqrt (Real.sqrt u)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt u) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = u := Real.sq_sqrt (by positivity)
    have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hK_eq : (K k : ℝ) = (2 : ℝ) ^ 20 * y ^ 4 := by
      have hu_eq : ((k + 1 : ℕ) : ℝ) = u := rfl
      dsimp only [K]; rw [Nat.cast_mul, hB0_r, hu_eq, ← hy4]
    have hlog2K : Real.log (2 * (K k : ℝ)) / Real.log 2 ≤ 21 * y := by
      have h2K : 2 * (K k : ℝ) = (2 : ℝ) ^ 21 * y ^ 4 := by rw [hK_eq]; ring
      rw [h2K, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_ofNat, Nat.cast_ofNat, add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
      have hdiv4 : 4 * Real.log y / Real.log 2 ≤ 8 * y - 8 := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith [hlog2_lo, hlogy]
      linarith
    have hR_le : R k + 1 ≤ (K k : ℝ) * (K k : ℝ) := by
      rw [hR_eq]
      have hpow := pow_le_pow_left₀ (div_nonneg (by linarith [hlog2K_ge k]) hlog2_pos.le) hlog2K 4
      have hmain : 4 * (K k : ℝ) * (21 * y) ^ 4 + 1 ≤ (K k : ℝ) * (K k : ℝ) := by
        rw [hK_eq]; have hy8 : 1 ≤ y ^ 8 := one_le_pow₀ hy1; nlinarith [sq_nonneg (y ^ 4)]
      nlinarith [hK_pos k]
    have hR_nn : 0 ≤ R k := by
      rw [show R k = 4 * (K k : ℝ) * (Real.log (2 * (K k : ℝ)) / Real.log 2) ^ 4 from hR_eq k]
      positivity
    exact (Nat.ceil_lt_add_one hR_nn).le.trans hR_le
  have hbuild : ∀ k, ∃ (Xk Xtildek : SeralmSampleSpace (m k) (n k) (tMax k) → ℕ →
        BlockMatrix (m k) (n k)) (Feask : Set (SeralmSampleSpace (m k) (n k) (tMax k))),
      IsAdaptedSeralmTrajectory (a k) (b k)
        (eralmOptimalStepSize (a k) (b k) (L k) (mmotObj (C k) (ρ k) (β k) (X₀ k)) fLow (tMax k))
        (tMax k) (X₀ k) Xk Xtildek ∧
      HasSeralmKernelSampling (a k) (b k) (mmotGrad (C k) (ρ k) (β k)) (lamHat k) 0 1
        (2 * Real.exp 4) (4 * Real.exp 8) 1 (n_s k) (tMax k) Xk Xtildek Feask ∧
      0 < (seralmMeasure (m k) (n k) (tMax k)).real Feask := fun k ↦ by
    obtain ⟨_, hρ_sum, hw_eq, _, _⟩ :=
      equimass_margin_and_sampling (K := K k) (by have := hK_ge k; omega)
    have htMax_pos : 0 < tMax k := Nat.pow_pos (by have := hK_ge k; omega)
    have hstep_k : (mmotObj (C k) (ρ k) (β k) (X₀ k) - 0) /
        (2 * (maxDiamBound (a k) (b k)) ^ 2 * L k * ((2 : ℕ) : ℝ) *
          (2 * Real.sqrt (2 : ℕ) + 1)) ≤ (tMax k : ℝ) := by
      have h1 : (mmotObj (C k) (ρ k) (β k) (X₀ k) - 0) /
          (2 * (maxDiamBound (a k) (b k)) ^ 2 * L k * ((2 : ℕ) : ℝ) *
            (2 * Real.sqrt (2 : ℕ) + 1)) ≤ 1 := by
        simpa only [Nat.cast_ofNat] using (hmmot k).2.2.2.2.2.2
      exact h1.trans (Nat.one_le_cast.2 htMax_pos)
    have halpha := eralmOptimalStepSize_mem_Ioc (N := 2) (by norm_num)
      (fun _ _ ↦ one_div_nonneg.2 (hK_pos k).le) (fun _ _ ↦ one_div_nonneg.2 (hK_pos k).le)
      (fun _ ↦ hρ_sum) (fun _ ↦ hρ_sum) (hmmot k).2.2.2.2.1
      (hmmot k).2.2.1 htMax_pos hstep_k
    have hns_lb_k : 8 * ((K k + K k : ℕ) : ℝ) ^ (1 - 2 * (1 : ℝ)) *
        (Real.log ((K k + K k : ℕ) : ℝ)) ^ 4 /
        ((1 - 0) * minMarginWeight (ρ k) (ρ k) * (Real.log (1 + 1)) ^ 4) ≤ (n_s k 0 : ℝ) := by
      refine (le_of_eq ?_).trans (Nat.le_ceil (R k))
      rw [hw_eq]; dsimp only [R]
      rw [show K k + K k = 2 * K k by ring, show (1 - 2 * (1 : ℝ)) = (-1 : ℝ) by norm_num,
        show (1 - 0 : ℝ) = 1 by norm_num, one_mul, ← sq, show (1 + 1 : ℝ) = 2 by norm_num]
    obtain ⟨Xk, Xtildek, Feask, htrajk, _, hsampk, _, hFeask_pos, _⟩ :=
      exists_equimass_seralm_model (K := K k) (tMax := tMax k) (n_s := n_s k 0) (B := 4)
        (by have := hK_ge k; omega) halpha (hlam_pos k)
        (mmotGrad (C k) (ρ k) (β k)) (hmmot k).2.1 hns_lb_k (hR_cap k)
    refine ⟨Xk, Xtildek, Feask, htrajk, ?_, hFeask_pos⟩
    have hns_eq : (fun _ : Fin 2 ↦ n_s k 0) = n_s k := funext fun i ↦ by fin_cases i <;> rfl
    simpa only [m, n, a, b, ρ, hns_eq, show (2 : ℝ) * 4 = 8 by norm_num] using hsampk
  let X : ∀ k, SeralmSampleSpace (m k) (n k) (tMax k) → ℕ → BlockMatrix (m k) (n k) :=
    fun k ↦ (hbuild k).choose
  let Xtilde : ∀ k, SeralmSampleSpace (m k) (n k) (tMax k) → ℕ → BlockMatrix (m k) (n k) :=
    fun k ↦ (hbuild k).choose_spec.choose
  let Feas : ∀ k, Set (SeralmSampleSpace (m k) (n k) (tMax k)) :=
    fun k ↦ (hbuild k).choose_spec.choose_spec.choose
  have hspec := fun k ↦ (hbuild k).choose_spec.choose_spec.choose_spec
  refine ⟨X, Xtilde, Feas, hdisc, hbal, hdiv,
    fun k ↦ (hmmot k).2.2.2.1.trans (show 10 * lamHat k ≤ 10 by linarith [hlam_le1 k]),
    hlam_pos, hlam_tendsto, fun k ↦ (hspec k).1, fun k ↦ (hspec k).2.1, fun k ↦ (hspec k).2.2, ?_⟩
  intro δ hδ
  have ht_lo : ∀ᶠ k in atTop,
      (1 / 2 : ℝ) * (∑ i : Fin 2, ((m k i + n k i : ℕ) : ℝ) ^ (2 : ℝ)) ≤ (tMax k : ℝ) :=
    Eventually.of_forall fun k ↦ by
      simp only [Fin.sum_univ_two, Real.rpow_two, h2K_eq]; dsimp only [tMax]; push_cast; linarith
  have ht_hi : ∀ᶠ k in atTop,
      (tMax k : ℝ) ≤ 1 * ∑ i : Fin 2, ((m k i + n k i : ℕ) : ℝ) ^ (2 : ℝ) :=
    Eventually.of_forall fun k ↦ by
      simp only [Fin.sum_univ_two, Real.rpow_two, h2K_eq]; dsimp only [tMax]; push_cast
      linarith [sq_nonneg (2 * (K k : ℝ))]
  have hns_lo_ev : ∀ᶠ k in atTop, ∀ i : Fin 2,
      (8 / (Real.log 2) ^ 4) * (((m k i : ℝ) * (n k i : ℝ) *
        (Real.log ((m k i + n k i : ℕ) : ℝ)) ^ 4) /
        (((m k i + n k i : ℕ) : ℝ) ^ (2 * (1 : ℝ) - 1))) ≤ (n_s k i : ℝ) :=
    Eventually.of_forall fun k i ↦ by
      refine (le_of_eq ?_).trans (Nat.le_ceil (R k))
      simp only [h2K_eq]; dsimp only [R, m, n]
      rw [show ((2 * K k : ℕ) : ℝ) = 2 * (K k : ℝ) by push_cast; ring, Real.rpow_neg_one,
        show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.rpow_one]
      field_simp [(hK_pos k).ne', hlog2_pos.ne']
  have hns_hi_ev : ∀ᶠ k in atTop, ∀ i : Fin 2, (n_s k i : ℝ) ≤
      (16 / (Real.log 2) ^ 4) * (((m k i : ℝ) * (n k i : ℝ) *
        (Real.log ((m k i + n k i : ℕ) : ℝ)) ^ 4) /
        (((m k i + n k i : ℕ) : ℝ) ^ (2 * (1 : ℝ) - 1))) :=
    Eventually.of_forall fun k i ↦ by
      have hR1 : 1 ≤ R k := by
        rw [hR_eq]
        have hK1 : (1 : ℝ) ≤ (K k : ℝ) := Nat.one_le_cast.2 (by have := hK_ge k; omega)
        have hq1 : 1 ≤ Real.log (2 * (K k : ℝ)) / Real.log 2 :=
          (one_le_div hlog2_pos).2 (Real.log_le_log zero_lt_two
            (by linarith : (2 : ℝ) ≤ 2 * (K k : ℝ)))
        nlinarith [one_le_pow₀ hq1 (n := 4)]
      have hceil_le : (n_s k i : ℝ) ≤ 2 * R k := by
        have hi_eq : (n_s k i : ℝ) = (Nat.ceil (R k) : ℝ) := by fin_cases i <;> rfl
        rw [hi_eq]; linarith [(Nat.ceil_lt_add_one (zero_le_one.trans hR1)).le]
      refine hceil_le.trans_eq ?_
      simp only [h2K_eq]; dsimp only [R, m, n]
      rw [show ((2 * K k : ℕ) : ℝ) = 2 * (K k : ℝ) by push_cast; ring, Real.rpow_neg_one,
        show (2 : ℝ) * 1 - 1 = 1 by norm_num, Real.rpow_one]
      field_simp [(hK_pos k).ne', hlog2_pos.ne']; ring
  exact (seralm_asymptotic_average_residual_in_prob (N := 2) (by norm_num) hdisc hbal hdiv
    (by norm_num : (1 : ℝ) < 2) (by norm_num) zero_lt_one (by positivity) (by positivity)
    (Eventually.of_forall fun k ↦
      (hmmot k).2.2.2.1.trans (show 10 * lamHat k ≤ 10 by linarith [hlam_le1 k]))
    ht_lo ht_hi hns_lo_ev hns_hi_ev (Eventually.of_forall hlam_pos) hlam_tendsto
    (Eventually.of_forall fun k ↦ (hspec k).1) (Eventually.of_forall fun k ↦ (hspec k).2.1)
    hδ).1

/-- **Concrete asymptotic repulsive Coulomb MMOT non-vacuity witness for S-ERALM**:
along the refining equimass 1D Coulomb MMOT sequence `K k = 2 ^ 20 * (k + 1)` (`N = 2` blocks)
with `lamHat k = 1 / (K k * log^2 (2 * K k))`, `tMax k = (2 * K k)^2` (`theta = 1`, `eta = 2`),
and sample sizes `n_s k _ = ⌈8 * (2 * K k)^(-1) * log^4 (2 * K k) / ((1 / (K k)^2) * log^4 2)⌉`,
all hypotheses of `seralm_asymptotic_average_residual_in_prob` hold jointly, `Feas k` has
strictly positive probability at every `k`, and the probability of the implication event
`{ω | ω ∈ Feas k → 0 ≤ avgRes k ω ∧ avgRes k ω ≤ δ}` (`(Feas k)ᶜ ∪ ...`) converges to `1`. -/
theorem mmot_seralm_asymptotic_nonvacuity_witness :
    let K : ℕ → ℕ := fun k ↦ 2 ^ 20 * (k + 1)
    let m : ℕ → Fin 2 → ℕ := fun k _ ↦ K k
    let n : ℕ → Fin 2 → ℕ := fun k _ ↦ K k
    let ρ : ∀ k, Fin (K k) → ℝ := fun k _ ↦ (1 : ℝ) / (K k : ℝ)
    let a : ∀ k i, Fin (m k i) → ℝ := fun k _ ↦ ρ k
    let b : ∀ k i, Fin (n k i) → ℝ := fun k _ ↦ ρ k
    let lamHat : ℕ → ℝ := fun k ↦ 1 / ((K k : ℝ) * (Real.log (2 * (K k : ℝ))) ^ 2)
    let bary : ∀ k, Fin (K k) → ℝ := fun k r ↦ (r : ℝ) / lamHat k
    let C : ∀ k, Matrix (Fin (K k)) (Fin (K k)) ℝ :=
      fun k ↦ Matrix.of fun r c ↦ if r = c then 0 else |bary k r - bary k c|⁻¹
    let β : ℕ → ℝ := fun k ↦ lamHat k / (K k : ℝ)
    let L : ℕ → ℝ := fun k ↦ Real.sqrt (2 : ℕ) *
      (‖fun l : Fin (K k) ↦ (ρ k l)⁻¹‖ * matNorm (C k) +
        |β k| * ‖fun l ↦ ((ρ k l)⁻¹) ^ 2‖)
    let X₀ : ∀ k, BlockMatrix (m k) (n k) := fun k i ↦ outerProd (a k i) (b k i)
    let fLow : ℝ := 0
    let tMax : ℕ → ℕ := fun k ↦ (2 * K k) ^ 2
    let n_s : ℕ → Fin 2 → ℕ := fun k _ ↦ Nat.ceil
      (8 * ((2 * K k : ℕ) : ℝ) ^ (-(1 : ℝ)) * (Real.log ((2 * K k : ℕ) : ℝ)) ^ 4 /
        ((1 / ((K k : ℝ) ^ 2)) * (Real.log 2) ^ 4))
    ∃ (X Xtilde : ∀ k, SeralmSampleSpace (m k) (n k) (tMax k) → ℕ → BlockMatrix (m k) (n k))
      (Feas : ∀ k, Set (SeralmSampleSpace (m k) (n k) (tMax k))),
      HasDiscretizationScaling m n a b L (fun k ↦ mmotObj (C k) (ρ k) (β k))
        (fun k ↦ mmotGrad (C k) (ρ k) (β k)) fLow 1 1 1 ∧
      HasBalancedBlockSizes m n 1 ∧
      Tendsto (fun k ↦ ∑ i : Fin 2, (m k i + n k i)) atTop atTop ∧
      (∀ k, mmotObj (C k) (ρ k) (β k) (X₀ k) ≤ 10) ∧
      (∀ k, 0 < lamHat k) ∧
      Tendsto (fun k ↦ lamHat k * ∑ i : Fin 2, Real.sqrt ((m k i : ℝ) * (n k i : ℝ)) *
        Real.log ((m k i + n k i : ℕ) : ℝ)) atTop (nhds 0) ∧
      (∀ k, IsAdaptedSeralmTrajectory (a k) (b k)
        (eralmOptimalStepSize (a k) (b k) (L k) (mmotObj (C k) (ρ k) (β k) (X₀ k)) fLow (tMax k))
        (tMax k) (X₀ k) (X k) (Xtilde k)) ∧
      (∀ k, HasSeralmKernelSampling (a k) (b k) (mmotGrad (C k) (ρ k) (β k)) (lamHat k) 0 1
        (2 * Real.exp 4) (4 * Real.exp 8) 1 (n_s k) (tMax k) (X k) (Xtilde k) (Feas k)) ∧
      (∀ k, 0 < (seralmMeasure (m k) (n k) (tMax k)).real (Feas k)) ∧
      (∀ {δ : ℝ}, 0 < δ → Tendsto (fun k ↦ (seralmMeasure (m k) (n k) (tMax k)).real
        {ω | ω ∈ Feas k →
          0 ≤ (1 / (tMax k : ℝ)) * ∑ t ∈ Finset.range (tMax k),
            totalResidual (a k) (b k) (mmotGrad (C k) (ρ k) (β k)) (X k ω t) ∧
          (1 / (tMax k : ℝ)) * ∑ t ∈ Finset.range (tMax k),
            totalResidual (a k) (b k) (mmotGrad (C k) (ρ k) (β k)) (X k ω t) ≤ δ})
        atTop (nhds 1)) :=
  mmot_seralm_asymptotic_nonvacuity_witness_aux (2 ^ 20) rfl

end Papers.arxiv_2306_16763
