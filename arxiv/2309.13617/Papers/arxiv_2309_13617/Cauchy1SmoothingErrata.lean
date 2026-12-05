module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy1SmoothingBase

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Problem 1 Literal Theorem 1.1 Disproof (`arXiv:2309.13617v1`)

Formalizes the counterexample refuting literal Theorem 1.1 (`erratum_literal_thm1_1_disproof`,
`fracCauchy.tex:437, 458–463`), building on `Cauchy1SmoothingBase`.

All declarations live in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section` and use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Set
open scoped InnerProductSpace Real Topology

section DisproofHelpers

private lemma exp_neg_le_one_sub_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - t / 2 := by
  have h1 : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith
  have h1t : 0 < 1 + t := by linarith
  have hexp : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  rw [Real.exp_neg]
  calc (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ h1t hexp
    _ ≤ 1 - t / 2 := (inv_le_iff_one_le_mul₀' h1t).mpr h1

private lemma twoMode_mem_and_sq {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (σ : ℝ) {j₀ k : ι} (hjk : j₀ ≠ k) (v : H) (hv : ∀ j, j ≠ j₀ → j ≠ k → b.repr v j = 0) :
    b.MemHilbertScale (eigSqrt lam) σ v ∧
      (b.hilbertScaleNorm (eigSqrt lam) σ v) ^ 2 =
        (lam j₀) ^ σ * (b.repr v j₀) ^ 2 + (lam k) ^ σ * (b.repr v k) ^ 2 := by
  classical
  have hsupp : ∀ j ∉ ({j₀, k} : Finset ι), (lam j) ^ σ * (b.repr v j) ^ 2 = 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hv j hj.1 hj.2, zero_pow two_ne_zero, mul_zero]
  refine ⟨(memHilbertScale_eigSqrt_iff b hlam σ v).mpr (summable_of_ne_finset_zero hsupp), ?_⟩
  rw [hilbertScaleNorm_eigSqrt_sq b hlam, tsum_eq_sum hsupp, Finset.sum_pair hjk]

private lemma literal_thm1_1_disproof_pointwise
    (hbd : ∃ C, ∀ j : ℕ, |(1 : ℝ) * (((j : ℝ) + 1) ^ 2 * Real.pi ^ 2) ^ (-(1 : ℝ))| ≤ C)
    {δ α Cml : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hL : 32 < Real.log (1 / δ))
    (hα : α ∈ Ioo (0 : ℝ) 1) (h1α : 1 - α = 2 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ))
    (hgam : (1 / 2 : ℝ) ≤ (1 - α) * Real.Gamma (1 - α))
    (hCml : ∀ z ≥ max 1 (Cml * Real.Gamma (1 - α)),
      Real.mittagLefflerOne α (-z) ≤ 2 / (Real.Gamma (1 - α) * z))
    {iStar k : ℕ} (hi_ge : 32 * Real.log (1 / δ) ≤ (iStar : ℝ)) (hk_ge1 : 1 ≤ k)
    (hk_ge_i : (iStar : ℝ) ≤ k) (hk_ge_ml : Cml * Real.Gamma (1 - α) ≤ k) :
    let b := HilbertBasis.stdL2Basis
    let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
    let A := smoothingOp b lam 1 1 hbd
    let uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-Real.pi) • b 0
    let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun y ↦ Real.exp (Real.pi * (y - 1)) • b 0
    let uPlus0Delta : lp (fun _ : ℕ ↦ ℝ) 2 := uPlus0 + δ • b k
    let uPlus0Tilde := smoothingIter A uPlus0Delta iStar
    ‖uPlus0Delta - uPlus0‖ ≤ δ ∧
    ‖uPlus0 - uPlus0Tilde‖ ≤ 2 * δ ∧
    b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - uPlus0Tilde) ≤ 2 * δ * √(Real.log (1 / δ)) ∧
    2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) ≤
      cylinderScaleNorm b lam 1 2 (fun y ↦ u y - facLapTraj b lam α uPlus0Tilde 0 y) := by
  dsimp only
  set b := HilbertBasis.stdL2Basis
  set lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
  set A := smoothingOp b lam 1 1 hbd
  set uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-Real.pi) • b 0
  set u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun y ↦ Real.exp (Real.pi * (y - 1)) • b 0
  set uPlus0Delta : lp (fun _ : ℕ ↦ ℝ) 2 := uPlus0 + δ • b k
  set uPlus0Tilde := smoothingIter A uPlus0Delta iStar
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
  have hlam_nn : ∀ n, 0 ≤ lam n := fun n ↦ (hlam_pos n).le
  have hL_pos : 0 < Real.log (1 / δ) := by linarith
  have h0k : (0 : ℕ) ≠ k := by omega
  have hrt_lamk_ge : (k : ℝ) ≤ √(lam k) := by
    dsimp only [lam]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq Real.pi_pos.le]
    calc (k : ℝ) ≤ ((k : ℝ) + 1) * 1 := by linarith
      _ ≤ ((k : ℝ) + 1) * Real.pi :=
          mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (by positivity)
  have hlamk_ge1 : 1 ≤ lam k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge1
    have h1rt : 1 ≤ √(lam k) := hk1.trans hrt_lamk_ge
    simpa [Real.mul_self_sqrt (hlam_nn k)] using mul_le_mul h1rt h1rt zero_le_one (by positivity)
  have hlam0_gt : 1 / 16 < (lam 0)⁻¹ := by
    dsimp only [lam]; norm_num; rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by positivity)
      (by nlinarith [Real.pi_gt_three, Real.pi_lt_four])
  have hlam0_lt1 : (lam 0)⁻¹ < 1 := by
    dsimp only [lam]; norm_num; exact inv_lt_one_of_one_lt₀ (by nlinarith [Real.pi_gt_three])
  have hpow0 : (1 - (lam 0)⁻¹) ^ iStar ≤ δ ^ 2 := by
    have hmul : 2 * Real.log (1 / δ) ≤ (iStar : ℝ) * (lam 0)⁻¹ :=
      (mul_le_mul hi_ge hlam0_gt.le (by norm_num) (by positivity)).trans_eq' (by ring)
    calc (1 - (lam 0)⁻¹) ^ iStar ≤ Real.exp (-(iStar : ℝ) * (lam 0)⁻¹) :=
          one_sub_pow_le_exp_neg_mul hlam0_lt1.le _
      _ ≤ Real.exp (-(2 * Real.log (1 / δ))) := Real.exp_le_exp.mpr (by linarith only [hmul])
      _ = δ ^ 2 := by
          rw [show -(2 * Real.log (1 / δ)) = ((2 : ℕ) : ℝ) * Real.log δ by
              rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log hδ0]
  have hrepr_u : ∀ j, b.repr uPlus0 j = if j = 0 then Real.exp (-Real.pi) else 0 := fun j ↦ by
    dsimp only [uPlus0]
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply,
      Pi.single_apply]
    by_cases h : j = 0 <;> simp [h]
  have hrepr_d : ∀ j, b.repr uPlus0Delta j =
      (if j = 0 then Real.exp (-Real.pi) else 0) + (if j = k then δ else 0) := fun j ↦ by
    dsimp only [uPlus0Delta]
    rw [map_add, lp.coeFn_add, Pi.add_apply, hrepr_u j, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, b.repr_self, lp.single_apply, Pi.single_apply]
    by_cases h : j = k <;> simp [h]
  have hrepr_t : ∀ j, b.repr uPlus0Tilde j =
      (1 - (1 - (lam j)⁻¹) ^ iStar) * b.repr uPlus0Delta j := fun j ↦ by
    dsimp only [uPlus0Tilde, A]
    rw [repr_smoothingIter, one_mul, Real.rpow_neg (hlam_nn j), Real.rpow_one]
  have hrepr_diff : ∀ j, b.repr (uPlus0 - uPlus0Tilde) j =
      b.repr uPlus0 j - b.repr uPlus0Tilde j := fun j ↦ by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
  have hsupp_diff : ∀ j, j ≠ 0 → j ≠ k → b.repr (uPlus0 - uPlus0Tilde) j = 0 :=
    fun j hj0 hjk ↦ by simp [hrepr_t j, hrepr_d j, hrepr_u j, hj0, hjk]
  have hsupp_t : ∀ j, j ≠ 0 → j ≠ k → b.repr uPlus0Tilde j = 0 := fun j hj0 hjk ↦ by
    simp [hrepr_t j, hrepr_d j, hj0, hjk]
  have hc0 : |b.repr (uPlus0 - uPlus0Tilde) 0| ≤ δ ^ 2 := by
    have heq0 : b.repr (uPlus0 - uPlus0Tilde) 0 =
        (1 - (lam 0)⁻¹) ^ iStar * Real.exp (-Real.pi) := by
      simp [hrepr_t 0, hrepr_d 0, hrepr_u 0, h0k]; ring
    rw [heq0, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_right (pow_nonneg (by linarith) _)
      (Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos]))).trans hpow0
  have hpowk := one_sub_one_sub_pow_bounds (inv_nonneg.mpr (hlam_nn k))
    (inv_le_one_of_one_le₀ hlamk_ge1) iStar
  have hrepr_tk : b.repr uPlus0Tilde k = (1 - (1 - (lam k)⁻¹) ^ iStar) * δ := by
    simp [hrepr_t k, hrepr_d k, h0k.symm]
  have hc1_eq : |b.repr (uPlus0 - uPlus0Tilde) k| = (1 - (1 - (lam k)⁻¹) ^ iStar) * δ := by
    have hk_diff : b.repr (uPlus0 - uPlus0Tilde) k = -((1 - (1 - (lam k)⁻¹) ^ iStar) * δ) := by
      rw [hrepr_diff k, hrepr_u k, ite_eq_right_iff.mpr fun h ↦ (h0k h.symm).elim,
        hrepr_tk, zero_sub]
    rw [hk_diff, abs_neg, abs_of_nonneg (mul_nonneg hpowk.1 hδ0.le)]
  have hc1 : |b.repr (uPlus0 - uPlus0Tilde) k| ≤ δ :=
    hc1_eq ▸ mul_le_of_le_one_left hδ0.le hpowk.2.1
  have hrt_pos : 0 < √(lam k) := Real.sqrt_pos.mpr (hlam_pos k)
  have h1c1 : √(lam k) * |b.repr (uPlus0 - uPlus0Tilde) k| ≤ δ := by
    rw [hc1_eq]
    calc √(lam k) * ((1 - (1 - (lam k)⁻¹) ^ iStar) * δ)
        ≤ √(lam k) * ((iStar : ℝ) * (lam k)⁻¹ * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowk.2.2 hδ0.le) hrt_pos.le
      _ = (iStar : ℝ) * (√(lam k) / lam k) * δ := by ring
      _ = (iStar : ℝ) * (√(lam k) / (√(lam k) * √(lam k))) * δ := by
          conv_lhs => arg 1; arg 2; arg 2; rw [← Real.mul_self_sqrt (hlam_nn k)]
      _ = ((iStar : ℝ) / √(lam k)) * δ := by field_simp [hrt_pos.ne']
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right ((div_le_one hrt_pos).mpr (hk_ge_i.trans hrt_lamk_ge))
          hδ0.le
      _ = δ := one_mul δ
  have h1c0 : √(lam 0) * |b.repr (uPlus0 - uPlus0Tilde) 0| ≤ δ := by
    have hrt0 : √(lam 0) = Real.pi := by
      dsimp only [lam]; rw [Nat.cast_zero, zero_add, one_pow, one_mul]
      exact Real.sqrt_sq Real.pi_pos.le
    have hδsq : δ ^ 2 ≤ 1 / 4 * δ :=
      (sq δ).symm ▸ mul_le_mul_of_nonneg_right hδ1.le hδ0.le
    rw [hrt0]
    calc Real.pi * |b.repr (uPlus0 - uPlus0Tilde) 0| ≤ 4 * δ ^ 2 :=
          mul_le_mul Real.pi_lt_four.le hc0 (abs_nonneg _) (by positivity)
      _ ≤ 4 * (1 / 4 * δ) := mul_le_mul_of_nonneg_left hδsq (by norm_num)
      _ = δ := by ring
  have h0mem := twoMode_mem_and_sq b hlam_nn 0 h0k (uPlus0 - uPlus0Tilde) hsupp_diff
  have h1mem := twoMode_mem_and_sq b hlam_nn 1 h0k (uPlus0 - uPlus0Tilde) hsupp_diff
  have h2sq : δ ^ 2 + δ ^ 2 ≤ (2 * δ) ^ 2 := by
    rw [show (2 * δ) ^ 2 = 4 * δ ^ 2 by ring]; linarith only [sq_nonneg δ]
  have hL2 : ‖uPlus0 - uPlus0Tilde‖ ≤ 2 * δ := by
    rw [← b.hilbertScaleNorm_zero_exp (eigSqrt lam)]
    refine (sq_le_sq₀ (b.hilbertScaleNorm_nonneg _ _ _) (by positivity)).mp ?_
    rw [h0mem.2, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
    have hδsq : δ ^ 2 ≤ δ := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hδ1] : δ ≤ 1) hδ0.le).trans_eq
        (one_mul δ)
    have hsq0 : (b.repr (uPlus0 - uPlus0Tilde) 0) ^ 2 ≤ δ ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) hδ0.le).mpr (hc0.trans hδsq)
      rwa [sq_abs] at h
    have hsq1 : (b.repr (uPlus0 - uPlus0Tilde) k) ^ 2 ≤ δ ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) hδ0.le).mpr hc1
      rwa [sq_abs] at h
    exact (add_le_add hsq0 hsq1).trans h2sq
  have hH1 : b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - uPlus0Tilde) ≤
      2 * δ * √(Real.log (1 / δ)) := by
    have hsq0 : lam 0 * (b.repr (uPlus0 - uPlus0Tilde) 0) ^ 2 ≤ δ ^ 2 := by
      have h := (sq_le_sq₀ (by positivity) hδ0.le).mpr h1c0
      rwa [mul_pow, Real.sq_sqrt (hlam_nn 0), sq_abs] at h
    have hsq1 : lam k * (b.repr (uPlus0 - uPlus0Tilde) k) ^ 2 ≤ δ ^ 2 := by
      have h := (sq_le_sq₀ (by positivity) hδ0.le).mpr h1c1
      rwa [mul_pow, Real.sq_sqrt (hlam_nn k), sq_abs] at h
    have hsq2 : (b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - uPlus0Tilde)) ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [h1mem.2, Real.rpow_one, Real.rpow_one]
      exact (add_le_add hsq0 hsq1).trans h2sq
    have hle2 : b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - uPlus0Tilde) ≤ 2 * δ :=
      (sq_le_sq₀ (b.hilbertScaleNorm_nonneg _ _ _) (by positivity)).mp hsq2
    exact hle2.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by linarith)))
  have hdelta_norm : ‖uPlus0Delta - uPlus0‖ ≤ δ := by
    dsimp only [uPlus0Delta]
    rw [add_sub_cancel_left, norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs,
      abs_of_pos hδ0]
  have huTilde_mem : b.MemHilbertScale (eigSqrt lam) 1 uPlus0Tilde :=
    (twoMode_mem_and_sq b hlam_nn 1 h0k uPlus0Tilde hsupp_t).1
  have herr_repr : ∀ y ∈ Ioo (0 : ℝ) 2, ∀ j,
      b.repr (u y - facLapTraj b lam α uPlus0Tilde 0 y) j =
        (if j = 0 then Real.exp (Real.pi * (y - 1)) else 0) -
          b.repr uPlus0Tilde j / Real.mittagLefflerOne α (-√(lam j) * y ^ α) := by
    intro y hy j
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply,
      repr_facLapTraj b hlam_nn hα.1 hα.2 hy.1.le huTilde_mem 0 j, facLapModeCoeff_def,
      map_zero, lp.coeFn_zero, Pi.zero_apply, zero_mul, add_zero]
    dsimp only [u]
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply,
      Pi.single_apply]
    by_cases hj : j = 0 <;> simp [hj]
  have herr_sq : ∀ y ∈ Ioo (0 : ℝ) 2,
      (b.hilbertScaleNorm (eigSqrt lam) 1 (u y - facLapTraj b lam α uPlus0Tilde 0 y)) ^ 2 =
      lam 0 * (Real.exp (Real.pi * (y - 1)) - b.repr uPlus0Tilde 0 /
          Real.mittagLefflerOne α (-√(lam 0) * y ^ α)) ^ 2 +
        lam k * (b.repr uPlus0Tilde k /
          Real.mittagLefflerOne α (-√(lam k) * y ^ α)) ^ 2 := by
    intro y hy
    have hsupp_e : ∀ j, j ≠ 0 → j ≠ k →
        b.repr (u y - facLapTraj b lam α uPlus0Tilde 0 y) j = 0 := fun j hj0 hjk ↦ by
      rw [herr_repr y hy j, ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim, hsupp_t j hj0 hjk]; norm_num
    have hm := twoMode_mem_and_sq b hlam_nn 1 h0k (u y - facLapTraj b lam α uPlus0Tilde 0 y) hsupp_e
    rw [hm.2, Real.rpow_one, Real.rpow_one, herr_repr y hy 0, herr_repr y hy k,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ (h0k h.symm).elim, zero_sub, neg_sq]
  have hint_err : IntegrableOn (fun y ↦ (b.hilbertScaleNorm (eigSqrt lam) 1
      (u y - facLapTraj b lam α uPlus0Tilde 0 y)) ^ 2) (Ioo 0 2) := by
    have hml_ne : ∀ (j : ℕ), ∀ y ∈ Icc (0 : ℝ) 2,
        Real.mittagLefflerOne α (-√(lam j) * y ^ α) ≠ 0 := fun j y hy ↦
      (mlOne_neg_pos hα.1 hα.2 (Real.sqrt_nonneg _) hy.1).ne'
    have hcont : ContinuousOn (fun y : ℝ ↦
        lam 0 * (Real.exp (Real.pi * (y - 1)) - b.repr uPlus0Tilde 0 /
          Real.mittagLefflerOne α (-√(lam 0) * y ^ α)) ^ 2 +
        lam k * (b.repr uPlus0Tilde k /
          Real.mittagLefflerOne α (-√(lam k) * y ^ α)) ^ 2) (Icc 0 2) :=
      (continuousOn_const.mul ((Continuous.continuousOn (by fun_prop)).sub
        (continuousOn_const.div (continuousOn_mlOne_neg_sqrt_rpow hα.1 _)
          (hml_ne 0)) |>.pow 2)).add
        (continuousOn_const.mul ((continuousOn_const.div
          (continuousOn_mlOne_neg_sqrt_rpow hα.1 _) (hml_ne k)).pow 2))
    exact IntegrableOn.congr_fun (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (fun y hy ↦ (herr_sq y hy).symm) measurableSet_Ioo
  have hmlConst1 : max 1 (Cml * Real.Gamma (1 - α)) ≤ √(lam k) :=
    max_le (Real.one_le_sqrt.mpr hlamk_ge1) (hk_ge_ml.trans hrt_lamk_ge)
  have h1sub_ge : (iStar : ℝ) / (2 * lam k) ≤ 1 - (1 - (lam k)⁻¹) ^ iStar := by
    let t : ℝ := (iStar : ℝ) * (lam k)⁻¹
    have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (hlam_nn k))
    have ht1 : t ≤ 1 := by
      dsimp only [t]; rw [← div_eq_mul_inv, div_le_one (hlam_pos k)]
      have hsq : √(lam k) ≤ lam k := by
        simpa [Real.mul_self_sqrt (hlam_nn k)] using
          mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hlamk_ge1) hrt_pos.le
      exact hk_ge_i.trans (hrt_lamk_ge.trans hsq)
    have hexp : (1 - (lam k)⁻¹) ^ iStar ≤ Real.exp (-t) := by
      simpa [t] using one_sub_pow_le_exp_neg_mul (inv_le_one_of_one_le₀ hlamk_ge1) iStar
    have hhalf := hexp.trans (exp_neg_le_one_sub_half ht0 ht1)
    dsimp only [t] at hhalf
    linarith [show (iStar : ℝ) * (lam k)⁻¹ / 2 = (iStar : ℝ) / (2 * lam k) by
      rw [← div_eq_mul_inv, div_div, mul_comm (lam k) 2]]
  have hpt_Ioo12 : ∀ y ∈ Ioo (1 : ℝ) 2,
      (2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ)) ^ 2 ≤
      (b.hilbertScaleNorm (eigSqrt lam) 1 (u y - facLapTraj b lam α uPlus0Tilde 0 y)) ^ 2 := by
    intro y hy12
    have hy02 : y ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hy12.1], hy12.2⟩
    have hz_ge : √(lam k) ≤ √(lam k) * y ^ α :=
      le_mul_of_one_le_right hrt_pos.le (Real.one_le_rpow hy12.1.le hα.1.le)
    have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα.2)
    have hml_ub : Real.mittagLefflerOne α (-√(lam k) * y ^ α) ≤
        2 / (Real.Gamma (1 - α) * √(lam k)) := by
      rw [show -√(lam k) * y ^ α = -(√(lam k) * y ^ α) by ring]
      refine (hCml _ (hmlConst1.trans hz_ge)).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hΓ_pos hrt_pos)
        (mul_le_mul_of_nonneg_left hz_ge hΓ_pos.le)
    have hml_pos := mlOne_neg_pos hα.1 hα.2 hrt_pos.le hy02.1.le
    have hinv_ml : Real.Gamma (1 - α) * √(lam k) / 2 ≤
        1 / Real.mittagLefflerOne α (-√(lam k) * y ^ α) := by
      rw [le_div_iff₀ hml_pos]
      calc Real.Gamma (1 - α) * √(lam k) / 2 * Real.mittagLefflerOne α (-√(lam k) * y ^ α)
          ≤ Real.Gamma (1 - α) * √(lam k) / 2 * (2 / (Real.Gamma (1 - α) * √(lam k))) :=
            mul_le_mul_of_nonneg_left hml_ub (by positivity)
        _ = 1 := by field_simp [hΓ_pos.ne', hrt_pos.ne']
    have hΓ_lb : 1 / (4 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ)) ≤ Real.Gamma (1 - α) := by
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ 2 * ((1 - α) * Real.Gamma (1 - α)) := by linarith
        _ = Real.Gamma (1 - α) * (4 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ)) := by rw [h1α]; ring
    have hnum_ge : (iStar : ℝ) * δ / (2 * lam k) ≤ b.repr uPlus0Tilde k := by
      rw [hrepr_tk]
      exact (mul_le_mul_of_nonneg_right h1sub_ge hδ0.le).trans_eq' (by ring)
    have hprod_ge := mul_le_mul hnum_ge hinv_ml (by positivity)
      ((by positivity : 0 ≤ (iStar : ℝ) * δ / (2 * lam k)).trans hnum_ge)
    rw [mul_one_div] at hprod_ge
    have hrt_prod := mul_le_mul_of_nonneg_left hprod_ge hrt_pos.le
    have hsimp : √(lam k) * (((iStar : ℝ) * δ / (2 * lam k)) *
          (Real.Gamma (1 - α) * √(lam k) / 2)) = ((iStar : ℝ) * δ * Real.Gamma (1 - α)) / 4 := by
      have hne : lam k ≠ 0 := (hlam_pos k).ne'
      calc _ = ((iStar : ℝ) * δ * Real.Gamma (1 - α)) *
              ((√(lam k) * √(lam k)) / (4 * lam k)) := by ring_nf
        _ = _ := by rw [Real.mul_self_sqrt (hlam_nn k)]; field_simp [hne]
    have hlin : 2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) ≤
        √(lam k) * (b.repr uPlus0Tilde k / Real.mittagLefflerOne α (-√(lam k) * y ^ α)) := by
      have hrpow_id : Real.log (1 / δ) / (Real.log (1 / δ)) ^ (3 / 4 : ℝ) =
          (Real.log (1 / δ)) ^ (1 / 4 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (1 / δ))]
        rw [← Real.rpow_sub hL_pos]; norm_num
      calc 2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ)
          = ((32 * Real.log (1 / δ)) * δ *
              (1 / (4 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ)))) / 4 := by
              rw [← hrpow_id]; field_simp [hδ0.ne']; norm_num
        _ ≤ ((iStar : ℝ) * δ * Real.Gamma (1 - α)) / 4 := div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right hi_ge hδ0.le) hΓ_lb
              (by positivity) (by positivity)) (by norm_num)
        _ = _ := hsimp.symm
        _ ≤ _ := hrt_prod
    have hsq_lin := (sq_le_sq₀ (by positivity) (mul_nonneg hrt_pos.le
      (div_nonneg (by rw [hrepr_tk]; exact mul_nonneg hpowk.1 hδ0.le) hml_pos.le))).mpr hlin
    have hsq_lin' : (2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ)) ^ 2 ≤
        lam k * (b.repr uPlus0Tilde k / Real.mittagLefflerOne α (-√(lam k) * y ^ α)) ^ 2 := by
      calc (2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ)) ^ 2
          ≤ (√(lam k) * (b.repr uPlus0Tilde k /
              Real.mittagLefflerOne α (-√(lam k) * y ^ α))) ^ 2 := hsq_lin
        _ = lam k * (b.repr uPlus0Tilde k /
              Real.mittagLefflerOne α (-√(lam k) * y ^ α)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (hlam_nn k)]
    rw [herr_sq y hy02]
    exact hsq_lin'.trans (le_add_of_nonneg_left (mul_nonneg (hlam_nn 0) (sq_nonneg _)))
  have hint_ge : (2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ)) ^ 2 ≤
      ∫ y in Ioo (0 : ℝ) 2,
        (b.hilbertScaleNorm (eigSqrt lam) 1 (u y - facLapTraj b lam α uPlus0Tilde 0 y)) ^ 2 := by
    have hc : ∫ _ in Ioo (1 : ℝ) 2, (2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ)) ^ 2 =
        (2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.toReal_ofReal zero_le_one, one_smul]
    exact (hc ▸ setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
      (hint_err.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl)) measurableSet_Ioo hpt_Ioo12).trans
      (setIntegral_mono_set hint_err (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hx ↦ Ioo_subset_Ioo (by norm_num) le_rfl hx))
  have hbound : 2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) ≤
      cylinderScaleNorm b lam 1 2 (fun y ↦ u y - facLapTraj b lam α uPlus0Tilde 0 y) := by
    rw [cylinderScaleNorm_def, cylinderScaleNormSq_def]
    exact ((Real.sqrt_sq (by positivity)).symm).trans_le (Real.sqrt_le_sqrt hint_ge)
  exact ⟨hdelta_norm, hL2, hH1, hbound⟩

end DisproofHelpers

/-- **Counterexample to literal Theorem 1.1 (`fracCauchy.tex:437, 458–463`):** literal
Theorem 1.1 allows `σ̃ ∈ {σ, σ + 1}` with `Y = L²(Ω)`. At `σ = 1, σ̃ = 1, l = 1, lbar = 2, μ = 1`,
for `u_+^†(y) = exp(π (y - 1)) φ₀` (`M = 1`), `i_*(δ) = ⌈32 log(1/δ)⌉`,
`δ̃(δ) = 2 δ √(log(1/δ))`, `1 - α(δ) = min (1/2) (δ̃(δ) (log(1/δ))^{1/4})`, and high-frequency
`L²`-noise `u_{+0}^δ - u_{+0} = δ φ_{k(δ)}`, ALL literal hypotheses hold while
`‖u - u^{α(δ), δ̃}‖_{L²(0,2; H¹)} ≥ (log(1/δ))^{1/4} → +∞`. -/
theorem erratum_literal_thm1_1_disproof :
    let b := HilbertBasis.stdL2Basis
    let lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
    let hbd := bounded_piSq_smoothingWeights
    let A := smoothingOp b lam 1 1 hbd
    let uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-Real.pi) • b 0
    let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun y ↦ Real.exp (Real.pi * (y - 1)) • b 0
    ∃ (iStar : ℝ → ℕ) (uPlus0Delta uPlus0Tilde : ℝ → lp (fun _ : ℕ ↦ ℝ) 2)
      (δTilde α : ℝ → ℝ),
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖uPlus0Delta δ - uPlus0‖ ≤ δ ∧
        uPlus0Tilde δ = smoothingIter A (uPlus0Delta δ) (iStar δ) ∧
        ‖uPlus0 - uPlus0Tilde δ‖ ≤ 2 * δ ∧
        b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - uPlus0Tilde δ) ≤ δTilde δ ∧
        α δ ∈ Ioo (0 : ℝ) 1) ∧
      Tendsto (fun δ ↦ (iStar δ : ℝ) / (32 * Real.log (1 / δ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto α (𝓝[>] 0) (𝓝[<] 1) ∧
      Tendsto (fun δ ↦ Real.Gamma (1 - α δ) * δTilde δ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ cylinderScaleNorm b lam 1 2
        (fun y ↦ u y - facLapTraj b lam (α δ) (uPlus0Tilde δ) 0 y)) (𝓝[>] 0) atTop := by
  classical
  dsimp only
  set b := HilbertBasis.stdL2Basis
  set lam : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by dsimp only [lam]; positivity
  have hbd : ∃ C, ∀ j, |(1 : ℝ) * (lam j) ^ (-(1 : ℝ))| ≤ C :=
    bounded_piSq_smoothingWeights
  let A := smoothingOp b lam 1 1 hbd
  let uPlus0 : lp (fun _ : ℕ ↦ ℝ) 2 := Real.exp (-Real.pi) • b 0
  let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun y ↦ Real.exp (Real.pi * (y - 1)) • b 0
  let iStar : ℝ → ℕ := fun δ ↦ Nat.ceil (32 * Real.log (1 / δ))
  let δTilde : ℝ → ℝ := fun δ ↦ 2 * δ * √(Real.log (1 / δ))
  let α : ℝ → ℝ := fun δ ↦ 1 - min (1 / 2) (δTilde δ * (Real.log (1 / δ)) ^ (1 / 4 : ℝ))
  let mlConst : ℝ → ℝ := fun δ ↦
    if h : α δ ∈ Ioo (0 : ℝ) 1 then
      (mittagLefflerOne_neg_le_two_div_Gamma_mul h.1 h.2).choose
    else 1
  let k : ℝ → ℕ := fun δ ↦
    max 1 (Nat.ceil (max (iStar δ : ℝ) (mlConst δ * Real.Gamma (1 - α δ))))
  let uPlus0Delta : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun δ ↦ uPlus0 + δ • b (k δ)
  let uPlus0Tilde : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun δ ↦ smoothingIter A (uPlus0Delta δ) (iStar δ)
  have hlog_atTop : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun δ ↦ by
      rw [Function.comp_apply, one_div]
  have hα_rate : Tendsto (fun δ : ℝ ↦ δTilde δ * (Real.log (1 / δ)) ^ (1 / 4 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_self_mul_log_div_nhdsGT_zero zero_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4))
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
    have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hprod : √(Real.log (1 / δ)) * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) =
        (Real.log (1 / δ)) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hL (by norm_num)]; norm_num
    dsimp only [δTilde]; rw [mul_assoc, hprod]; ring
  have hev_dom : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      32 < Real.log (1 / δ) ∧ δ < 1 / 4 ∧
      2 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ) < 1 / 2 ∧
      δTilde δ * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) = 2 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ) := by
    filter_upwards [hlog_atTop.eventually (Ioi_mem_atTop 32),
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
      hα_rate.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with δ hL hδ1 hsm
    have hprod : √(Real.log (1 / δ)) * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) =
        (Real.log (1 / δ)) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith : 0 < Real.log (1 / δ))]; norm_num
    have heq : δTilde δ * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) =
        2 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ) := by
      dsimp only [δTilde]; rw [mul_assoc, hprod]
    exact ⟨hL, hδ1.2, heq ▸ hsm, heq⟩
  have hα_tendsto : Tendsto α (𝓝[>] 0) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun δ : ℝ ↦ min (1 / 2) (δTilde δ * (Real.log (1 / δ)) ^ (1 / 4 : ℝ)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).min hα_rate
      exact (sub_zero (1 : ℝ)) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    · filter_upwards [hev_dom, self_mem_nhdsWithin] with δ ⟨_, _, _, heq⟩ (hδ0 : 0 < δ)
      have hpos : 0 < δTilde δ * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) := by rw [heq]; positivity
      dsimp only [α]; simp only [mem_Iio, sub_lt_self_iff]; exact lt_min (by norm_num) hpos
  have hev_gam : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ (1 - α δ) * Real.Gamma (1 - α δ) :=
    (tendsto_one_sub_mul_Gamma_nhdsLT_one.comp hα_tendsto).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hi_rate : Tendsto (fun δ ↦ (iStar δ : ℝ) / (32 * Real.log (1 / δ))) (𝓝[>] 0) (𝓝 1) := by
    have hlow : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ (iStar δ : ℝ) / (32 * Real.log (1 / δ)) := by
      filter_upwards [hev_dom] with δ ⟨hL, _⟩
      exact (one_le_div (by positivity)).mpr (Nat.le_ceil _)
    have hup : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (iStar δ : ℝ) / (32 * Real.log (1 / δ)) ≤ 1 + 1 / (32 * Real.log (1 / δ)) := by
      filter_upwards [hev_dom] with δ ⟨hL, _⟩
      have hlt : (iStar δ : ℝ) < 32 * Real.log (1 / δ) + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ (by positivity), add_mul, one_mul, one_div_mul_cancel (by positivity)]
      exact hlt.le
    have hinv : Tendsto (fun δ : ℝ ↦ 1 + 1 / (32 * Real.log (1 / δ))) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun δ : ℝ ↦ 1 / (32 * Real.log (1 / δ))) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_const_nhds (x := (32 : ℝ))).pos_mul_atTop (by norm_num) hlog_atTop)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv hlow hup
  have hΓ_rate : Tendsto (fun δ ↦ Real.Gamma (1 - α δ) * δTilde δ) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hlog_atTop.eventually (Ioi_mem_atTop (ε⁻¹ ^ 4)),
        hev_dom] with δ hL ⟨hL32, _⟩
      have hL_pos : 0 < Real.log (1 / δ) := by linarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hL_pos _),
        show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hL_pos.le,
        inv_lt_comm₀ (Real.rpow_pos_of_pos hL_pos _) hε]
      calc ε⁻¹ = (ε⁻¹ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (inv_pos.mpr hε).le]; norm_num
        _ < (Real.log (1 / δ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) (by simpa [Real.rpow_natCast] using hL) (by norm_num)
    have hprod := (tendsto_one_sub_mul_Gamma_nhdsLT_one.comp hα_tendsto).mul hrpow
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev_dom] with δ ⟨hL, _, hsm, heq⟩
    have hL_pos : 0 < Real.log (1 / δ) := by linarith
    have h1α : 1 - α δ = δTilde δ * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) := by
      dsimp only [α]; rw [sub_sub_cancel, heq, min_eq_right hsm.le, ← heq]
    have hmul : (Real.log (1 / δ)) ^ (1 / 4 : ℝ) * (Real.log (1 / δ)) ^ (-1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hL_pos]; norm_num
    dsimp only [Function.comp_def]
    calc (1 - α δ) * Real.Gamma (1 - α δ) * (Real.log (1 / δ)) ^ (-1 / 4 : ℝ)
        = Real.Gamma (1 - α δ) * ((1 - α δ) * (Real.log (1 / δ)) ^ (-1 / 4 : ℝ)) := by ring
      _ = Real.Gamma (1 - α δ) * δTilde δ := by congr 1; rw [h1α, mul_assoc, hmul, mul_one]
  have hmain : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (‖uPlus0Delta δ - uPlus0‖ ≤ δ ∧
        uPlus0Tilde δ = smoothingIter A (uPlus0Delta δ) (iStar δ) ∧
        ‖uPlus0 - uPlus0Tilde δ‖ ≤ 2 * δ ∧
        b.hilbertScaleNorm (eigSqrt lam) 1 (uPlus0 - uPlus0Tilde δ) ≤ δTilde δ ∧
        α δ ∈ Ioo (0 : ℝ) 1) ∧
      2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ) ≤ cylinderScaleNorm b lam 1 2
        (fun y ↦ u y - facLapTraj b lam (α δ) (uPlus0Tilde δ) 0 y) := by
    filter_upwards [hev_dom, hev_gam, self_mem_nhdsWithin] with δ ⟨hL, hδ1, hsm, heq⟩ hgam_lo
        (hδ0 : 0 < δ)
    have hα_mem : α δ ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [α]; rw [heq, min_eq_right hsm.le]
      have hpos : 0 < 2 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
    have h1α : 1 - α δ = 2 * δ * (Real.log (1 / δ)) ^ (3 / 4 : ℝ) := by
      dsimp only [α]; rw [sub_sub_cancel, heq, min_eq_right hsm.le]
    have hml_spec := (mittagLefflerOne_neg_le_two_div_Gamma_mul hα_mem.1 hα_mem.2).choose_spec
    have hmlC_eq : mlConst δ =
        (mittagLefflerOne_neg_le_two_div_Gamma_mul hα_mem.1 hα_mem.2).choose := by
      dsimp only [mlConst]; exact dite_eq_left hα_mem
    have hk_ge_ml : (mittagLefflerOne_neg_le_two_div_Gamma_mul hα_mem.1 hα_mem.2).choose *
        Real.Gamma (1 - α δ) ≤ k δ := by
      rw [← hmlC_eq]
      exact (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
    have hpt := literal_thm1_1_disproof_pointwise hbd hδ0 hδ1 hL hα_mem h1α hgam_lo hml_spec.2
      (Nat.le_ceil _) (le_max_left _ _)
      ((le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)))
      hk_ge_ml
    exact ⟨⟨hpt.1, rfl, hpt.2.1, hpt.2.2.1, hα_mem⟩, hpt.2.2.2⟩
  have hlow_atTop : Tendsto (fun δ : ℝ ↦ 2 * (Real.log (1 / δ)) ^ (1 / 4 : ℝ))
      (𝓝[>] 0) atTop :=
    (tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_atTop)
  exact ⟨iStar, uPlus0Delta, uPlus0Tilde, δTilde, α, hmain.mono fun _ h ↦ h.1, hi_rate,
    hα_tendsto, hΓ_rate, tendsto_atTop_mono' _ (hmain.mono fun _ h ↦ h.2) hlow_atTop⟩

end Papers.arxiv_2309_13617
