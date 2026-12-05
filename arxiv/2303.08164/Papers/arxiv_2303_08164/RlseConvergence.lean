module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Papers.arxiv_2303_08164.RlseEstimator

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Convergence of the Recursive Least Squares Sensitivity Estimator

Formalization of asymptotic convergence of the recursive least squares sensitivity estimator (rLSE)
to the weighted least squares (WLS) sensitivity estimator from Section IV
(`\label{sec:onlineEstimator}`, lines 304–326) of `arXiv:2303.08164v1` (Domínguez-García,
Zholbaryssov, Amuda, and Ajala), together with a nontrivial multi-bus non-vacuity witness, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Uniform cross-moment and Gram bounds**: `exists_abs_wlsCross_le_of_bounded` and
  `wlsGram_sub_posDef_of_uniform_pe`.
* **Asymptotic rLSE–WLS convergence**: `tendsto_rlseS_sub_wlsEstimate_zero` and
  `tendsto_rlseS_sub_wlsEstimate_zero_of_uniform_pe`.
* **Multi-bus non-vacuity witness**: `exists_rlse_wls_nontrivial_witness`.

## Source correspondence

Corresponds to `ACC_2023_Extended_Voltage_control.tex`,
Section IV (`\label{sec:onlineEstimator}`, lines 304–326):
* Convergence claim (lines 305–306) -> `tendsto_rlseS_sub_wlsEstimate_zero`,
  `tendsto_rlseS_sub_wlsEstimate_zero_of_uniform_pe` (with uniform bounds
  `exists_abs_wlsCross_le_of_bounded`, `wlsGram_sub_posDef_of_uniform_pe`).

## Formalization notes

* With `F₀ = 1` and `0 < lam < 1`, asymptotic convergence
  `rlseS - wlsEstimate → 0` (`tendsto_rlseS_sub_wlsEstimate_zero`) relies on a uniform lower bound
  `wlsGram lam dq k - ϱ • 1` (`0 < ϱ`) and uniform boundedness of `wlsCross` for `k ≥ k₀`.
-/

public section

namespace Papers.arxiv_2303_08164

open Filter Finset Matrix
open scoped Topology

/-! ### Private Matrix Difference Helper -/

private lemma inv_sub_inv_eq {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A)
    (hB : IsUnit B) : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  calc A⁻¹ - B⁻¹
      = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
          rw [mul_nonsing_inv B hBdet, nonsing_inv_mul A hAdet, Matrix.mul_one, Matrix.one_mul]
    _ = A⁻¹ * B * B⁻¹ - A⁻¹ * A * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (A⁻¹ * B - A⁻¹ * A) * B⁻¹ := (Matrix.sub_mul _ _ _).symm
    _ = A⁻¹ * (B - A) * B⁻¹ := by rw [← Matrix.mul_sub]

/-! ### Asymptotic Convergence of rLSE to WLS -/

section Convergence

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_inv_le_of_sub_posDef {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} {ϱ : ℝ}
    (hϱ : 0 < ϱ) (hPsub : (P - ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef) :
    ‖P⁻¹‖ ≤ 1 / ϱ := by
  have hP : P.PosDef := by
    rw [show P = (P - ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) +
        ϱ • (1 : Matrix (Fin m) (Fin m) ℝ) by abel]
    exact hPsub.add (PosDef.one.smul hϱ)
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set y : EuclideanSpace ℝ (Fin m) :=
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin m)).trans
      LinearMap.toContinuousLinearMap P⁻¹) x
  have hy_vec : y.ofLp = P⁻¹ *ᵥ x.ofLp := rfl
  have hPy : P *ᵥ y.ofLp = x.ofLp := by
    rw [hy_vec, mulVec_mulVec, mul_nonsing_inv P hPdet, one_mulVec]
  have hy_sq : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hquad : ϱ * ‖y‖ ^ 2 ≤ y.ofLp ⬝ᵥ (P *ᵥ y.ofLp) := by
    have hnn := hPsub.posSemidef.dotProduct_mulVec_nonneg y.ofLp
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← hy_sq, sub_nonneg] at hnn
    exact hnn
  have hinner : y.ofLp ⬝ᵥ x.ofLp ≤ ‖y‖ * ‖x‖ := by
    have hcs := real_inner_le_norm y x
    have heq : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ y x = y.ofLp ⬝ᵥ x.ofLp := by
      rw [PiLp.inner_apply]
      simp [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]
    rwa [heq] at hcs
  have hle : ϱ * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := hquad.trans (by rw [hPy]; exact hinner)
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]
    positivity
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hϱ]
    exact le_of_mul_le_mul_right (by nlinarith) hypos

private lemma l2_opNorm_le_of_abs_entry_le {n m : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hC : ∀ i j, |C i j| ≤ M) :
    ‖C‖ ≤ Real.sqrt (n * m) * M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have hCx : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m)).trans
      LinearMap.toContinuousLinearMap C x).ofLp = C *ᵥ x.ofLp := rfl
  rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    EuclideanSpace.norm_sq_eq]
  have hrow (i : Fin n) :
      ‖(C *ᵥ x.ofLp) i‖ ^ 2 ≤ (m : ℝ) * M ^ 2 * ∑ j : Fin m, ‖x j‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, mulVec, dotProduct]
    have hcs :=
      sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m)) (fun j ↦ C i j) (fun j ↦ x.ofLp j)
    have hCbd : ∑ j : Fin m, C i j ^ 2 ≤ (m : ℝ) * M ^ 2 := by
      have hle : ∑ j : Fin m, C i j ^ 2 ≤ ∑ _j : Fin m, M ^ 2 :=
        sum_le_sum fun j _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC i j) 2
      simpa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
    have hxsq : ∑ j : Fin m, x.ofLp j ^ 2 = ∑ j : Fin m, ‖x j‖ ^ 2 :=
      sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hxsq] at hcs
    calc (∑ j : Fin m, C i j * x.ofLp j) ^ 2
        ≤ (∑ j : Fin m, C i j ^ 2) * ∑ j : Fin m, ‖x j‖ ^ 2 := hcs
      _ ≤ ((m : ℝ) * M ^ 2) * ∑ j : Fin m, ‖x j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hCbd (sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (m : ℝ) * M ^ 2 * ∑ j : Fin m, ‖x j‖ ^ 2 := by ring
  calc ∑ i : Fin n,
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m)).trans
          LinearMap.toContinuousLinearMap C x) i‖ ^ 2
      = ∑ i : Fin n, ‖(C *ᵥ x.ofLp) i‖ ^ 2 := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [congrFun hCx i]
    _ ≤ ∑ _i : Fin n, ((m : ℝ) * M ^ 2 * ∑ j : Fin m, ‖x j‖ ^ 2) :=
        sum_le_sum fun i _ ↦ hrow i
    _ = (n : ℝ) * (m : ℝ) * M ^ 2 * ∑ j : Fin m, ‖x j‖ ^ 2 := by
        simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma abs_apply_le_l2_opNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin m) := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let v : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ e.ofLp)
  have hle := PiLp.norm_apply_le v i
  have hi : v i = A i j := by
    change (A *ᵥ (PiLp.single 2 j (1 : ℝ)).ofLp) i = A i j
    simp [PiLp.ofLp_single, Matrix.mulVec_single]
  rw [hi, Real.norm_eq_abs] at hle
  exact hle.trans (by simpa [v, he] using A.l2_opNorm_mulVec e)

/-- Uniform entrywise bound on `wlsCross lam dv dq k` when `0 ≤ lam < 1` and `dv`, `dq` are
uniformly bounded. -/
theorem exists_abs_wlsCross_le_of_bounded {n m : ℕ} {lam Mv Mq : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (hdv : ∀ l (i : Fin n), |dv l i| ≤ Mv) (hdq : ∀ l (j : Fin m), |dq l j| ≤ Mq) :
    ∃ M : ℝ, ∀ k (i : Fin n) (j : Fin m), |wlsCross lam dv dq k i j| ≤ M := by
  set Mv₀ := max Mv 0
  set Mq₀ := max Mq 0
  have hMv : 0 ≤ Mv₀ := le_max_right Mv 0
  have hMq : 0 ≤ Mq₀ := le_max_right Mq 0
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  refine ⟨Mv₀ * Mq₀ / (1 - lam), fun k i j ↦ ?_⟩
  rw [wlsCross_apply]
  have hsum_bd : ∑ l ∈ Icc 1 k, lam ^ (k - l) ≤ (1 - lam)⁻¹ := by
    have hgeom : ∑ l ∈ Icc 1 k, lam ^ (k - l) = ∑ r ∈ range k, lam ^ r := by
      refine sum_bij (fun l _ ↦ k - l) (fun l hl ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
      · rw [mem_range]
        have hl1 := (mem_Icc.mp hl).1
        have hlk := (mem_Icc.mp hl).2
        omega
      · have ha' := (mem_Icc.mp ha).2
        have hb' := (mem_Icc.mp hb).2
        omega
      · rw [mem_range] at hr
        refine ⟨k - r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hgeom, geom_sum_eq hlam1.ne]
    have hpow : 0 ≤ lam ^ k := pow_nonneg hlam0 k
    rw [div_le_iff_of_neg (by linarith : lam - 1 < 0)]
    have hmul : (1 - lam)⁻¹ * (lam - 1) = -1 := by
      have h1ne : 1 - lam ≠ 0 := h1lam.ne'
      field_simp
      ring
    linarith
  calc |∑ l ∈ Icc 1 k, lam ^ (k - l) * (dv l i * dq l j)|
      ≤ ∑ l ∈ Icc 1 k, |lam ^ (k - l) * (dv l i * dq l j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Icc 1 k, lam ^ (k - l) * (Mv₀ * Mq₀) := by
        refine sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _), abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul ((hdv l i).trans (le_max_left Mv 0)) ((hdq l j).trans (le_max_left Mq 0))
            (abs_nonneg _) hMv) (pow_nonneg hlam0 _)
    _ = (∑ l ∈ Icc 1 k, lam ^ (k - l)) * (Mv₀ * Mq₀) := (sum_mul _ _ _).symm
    _ ≤ (1 - lam)⁻¹ * (Mv₀ * Mq₀) :=
        mul_le_mul_of_nonneg_right hsum_bd (mul_nonneg hMv hMq)
    _ = Mv₀ * Mq₀ / (1 - lam) := by rw [div_eq_inv_mul]

/-- **Asymptotic agreement of rLSE with WLS**: if `0 < lam < 1`, `F₀.PosDef`, `wlsGram lam dq k`
is uniformly spectrally bounded below by `ϱ • 1` (`0 < ϱ`) for `k ≥ k₀`, and `wlsCross lam dv dq k`
has uniformly bounded entries for `k ≥ k₀`, then `rlseS lam dv dq S₀ F₀ k - wlsEstimate lam dv dq k`
converges to `0` as `k → ∞`. -/
theorem tendsto_rlseS_sub_wlsEstimate_zero {n m : ℕ} {lam ϱ : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hϱ : 0 < ϱ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (S₀ : Matrix (Fin n) (Fin m) ℝ) {F₀ : Matrix (Fin m) (Fin m) ℝ} (hF₀ : F₀.PosDef)
    (k₀ : ℕ)
    (hGram : ∀ k ≥ k₀, (wlsGram lam dq k - ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef)
    (hCross : ∃ M : ℝ, ∀ k ≥ k₀, ∀ (i : Fin n) (j : Fin m), |wlsCross lam dv dq k i j| ≤ M) :
    Tendsto (fun k ↦ rlseS lam dv dq S₀ F₀ k - wlsEstimate lam dv dq k) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hCross
  set M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  set K : ℝ :=
    ‖S₀ * F₀⁻¹‖ * (1 / ϱ) + (Real.sqrt (n * m) * M₀) * ((1 / ϱ) * ‖F₀⁻¹‖ * (1 / ϱ))
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ k ≥ k₀, ‖rlseS lam dv dq S₀ F₀ k - wlsEstimate lam dv dq k‖ ≤ lam ^ k * K := by
    intro k hk
    have hFk : (rlseF lam dq F₀ k).PosDef := rlseF_posDef hlam0 dq hF₀ k
    have hFk_inv_pd : (rlseF lam dq F₀ k)⁻¹.PosDef := hFk.inv
    have hFk_det : IsUnit (rlseF lam dq F₀ k).det := (isUnit_iff_isUnit_det _).mp hFk.isUnit
    have hBk_sub : (wlsGram lam dq k - ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := hGram k hk
    have hBk : (wlsGram lam dq k).PosDef := by
      rw [show wlsGram lam dq k =
          (wlsGram lam dq k - ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) +
            ϱ • (1 : Matrix (Fin m) (Fin m) ℝ) by abel]
      exact hBk_sub.add (PosDef.one.smul hϱ)
    have hAk_sub : ((rlseF lam dq F₀ k)⁻¹ - ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
      rw [rlseF_eq_inv_tikhonov hlam0 dq hF₀ k,
        show lam ^ k • F₀⁻¹ + wlsGram lam dq k - ϱ • (1 : Matrix (Fin m) (Fin m) ℝ) =
          (wlsGram lam dq k - ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) + lam ^ k • F₀⁻¹ by abel]
      exact hBk_sub.add (hF₀.inv.smul (pow_pos hlam0 k))
    have hFk_norm : ‖rlseF lam dq F₀ k‖ ≤ 1 / ϱ := by
      simpa only [nonsing_inv_nonsing_inv _ hFk_det] using
        l2_opNorm_inv_le_of_sub_posDef hϱ hAk_sub
    have hBk_inv_norm : ‖(wlsGram lam dq k)⁻¹‖ ≤ 1 / ϱ :=
      l2_opNorm_inv_le_of_sub_posDef hϱ hBk_sub
    have hC_norm : ‖wlsCross lam dv dq k‖ ≤ Real.sqrt (n * m) * M₀ :=
      l2_opNorm_le_of_abs_entry_le hM₀ fun i j ↦ (hM k hk i j).trans (le_max_left M 0)
    have hdiff : rlseS lam dv dq S₀ F₀ k - wlsEstimate lam dv dq k =
        lam ^ k • ((S₀ * F₀⁻¹) * rlseF lam dq F₀ k) -
          lam ^ k • (wlsCross lam dv dq k * (rlseF lam dq F₀ k * F₀⁻¹ * (wlsGram lam dq k)⁻¹)) := by
      rw [rlseS_eq_tikhonov hlam0 dv dq S₀ hF₀ k, wlsEstimate_def, Matrix.add_mul,
        Matrix.smul_mul]
      have hinv_diff : rlseF lam dq F₀ k - (wlsGram lam dq k)⁻¹ =
          -(lam ^ k • (rlseF lam dq F₀ k * F₀⁻¹ * (wlsGram lam dq k)⁻¹)) := by
        have h1 := inv_sub_inv_eq hFk_inv_pd.isUnit hBk.isUnit
        rw [nonsing_inv_nonsing_inv _ hFk_det, rlseF_eq_inv_tikhonov hlam0 dq hF₀ k,
          show wlsGram lam dq k - (lam ^ k • F₀⁻¹ + wlsGram lam dq k) = -(lam ^ k • F₀⁻¹) by abel,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul] at h1
        exact h1
      rw [show (lam ^ k • (S₀ * F₀⁻¹ * rlseF lam dq F₀ k) +
            wlsCross lam dv dq k * rlseF lam dq F₀ k) -
            wlsCross lam dv dq k * (wlsGram lam dq k)⁻¹ =
          lam ^ k • (S₀ * F₀⁻¹ * rlseF lam dq F₀ k) +
            wlsCross lam dv dq k * (rlseF lam dq F₀ k - (wlsGram lam dq k)⁻¹) by
          rw [Matrix.mul_sub]; abel, hinv_diff, Matrix.mul_neg, Matrix.mul_smul, sub_eq_add_neg]
    rw [hdiff]
    have hlam_nn : 0 ≤ lam ^ k := pow_nonneg hlam0.le k
    calc ‖lam ^ k • ((S₀ * F₀⁻¹) * rlseF lam dq F₀ k) -
            lam ^ k • (wlsCross lam dv dq k *
              (rlseF lam dq F₀ k * F₀⁻¹ * (wlsGram lam dq k)⁻¹))‖
        ≤ ‖lam ^ k • ((S₀ * F₀⁻¹) * rlseF lam dq F₀ k)‖ +
            ‖lam ^ k • (wlsCross lam dv dq k *
              (rlseF lam dq F₀ k * F₀⁻¹ * (wlsGram lam dq k)⁻¹))‖ := norm_sub_le _ _
      _ = lam ^ k * ‖(S₀ * F₀⁻¹) * rlseF lam dq F₀ k‖ +
            lam ^ k * ‖wlsCross lam dv dq k *
              (rlseF lam dq F₀ k * F₀⁻¹ * (wlsGram lam dq k)⁻¹)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam_nn]
      _ ≤ lam ^ k * (‖S₀ * F₀⁻¹‖ * ‖rlseF lam dq F₀ k‖) +
            lam ^ k * (‖wlsCross lam dv dq k‖ *
              (‖rlseF lam dq F₀ k‖ * ‖F₀⁻¹‖ * ‖(wlsGram lam dq k)⁻¹‖)) := by
          gcongr
          · exact l2_opNorm_mul _ _
          · exact (l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_left ((l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)))
                (norm_nonneg _))
      _ ≤ lam ^ k * (‖S₀ * F₀⁻¹‖ * (1 / ϱ)) +
            lam ^ k * ((Real.sqrt (n * m) * M₀) * ((1 / ϱ) * ‖F₀⁻¹‖ * (1 / ϱ))) := by
          gcongr
      _ = lam ^ k * K := by simp only [K]; ring
  have hpow : Tendsto (fun k : ℕ ↦ lam ^ k * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).mul_const K
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.norm_eq_abs] using squeeze_zero'
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (eventually_atTop.mpr ⟨k₀, fun k hk ↦
      (abs_apply_le_l2_opNorm _ i j).trans (hbound k hk)⟩) hpow

/-- Under uniform persistent excitation over windows of length `L + 1` with lower margin
`0 < ϱ₂` and `0 < lam ≤ 1`, the weighted Gram matrix `wlsGram lam dq k` satisfies the uniform
spectral lower bound `wlsGram lam dq k - (lam ^ L * ϱ₂) • 1` positive definite for all
`k ≥ L + 1`. -/
theorem wlsGram_sub_posDef_of_uniform_pe {m : ℕ} {lam ϱ₂ : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hϱ₂ : 0 < ϱ₂) (dq : ℕ → Fin m → ℝ) (L : ℕ)
    (hpe : ∀ k ≥ 1,
      (∑ t ∈ Icc k (k + L), vecMulVec (dq t) (dq t) -
        ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef) :
    ∀ k ≥ L + 1,
      (wlsGram lam dq k - (lam ^ L * ϱ₂) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
  intro k hk
  have _hmargin : 0 < lam ^ L * ϱ₂ := mul_pos (pow_pos hlam0 L) hϱ₂
  have hsub : Icc (k - L) k ⊆ Icc 1 k := Icc_subset_Icc (by omega) le_rfl
  have hsplit : wlsGram lam dq k =
      ∑ t ∈ Icc (k - L) k, lam ^ (k - t) • vecMulVec (dq t) (dq t) +
        ∑ t ∈ Icc 1 k \ Icc (k - L) k, lam ^ (k - t) • vecMulVec (dq t) (dq t) := by
    rw [wlsGram_def, ← sum_sdiff hsub, add_comm]
  have hlow : (∑ t ∈ Icc (k - L) k, vecMulVec (dq t) (dq t) -
      ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
    simpa [show k - L + L = k by omega] using hpe (k - L) (by omega)
  have hdecomp : wlsGram lam dq k - (lam ^ L * ϱ₂) • (1 : Matrix (Fin m) (Fin m) ℝ) =
      lam ^ L •
        (∑ t ∈ Icc (k - L) k, vecMulVec (dq t) (dq t) - ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ)) +
      (∑ t ∈ Icc (k - L) k, (lam ^ (k - t) - lam ^ L) • vecMulVec (dq t) (dq t) +
        ∑ t ∈ Icc 1 k \ Icc (k - L) k, lam ^ (k - t) • vecMulVec (dq t) (dq t)) := by
    have hsum_eq :
        ∑ t ∈ Icc (k - L) k, (lam ^ (k - t) - lam ^ L) • vecMulVec (dq t) (dq t) =
          ∑ t ∈ Icc (k - L) k, lam ^ (k - t) • vecMulVec (dq t) (dq t) -
            lam ^ L • ∑ t ∈ Icc (k - L) k, vecMulVec (dq t) (dq t) := by
      simp_rw [sub_smul, sum_sub_distrib, ← smul_sum]
    rw [hsplit, hsum_eq, smul_sub, smul_smul]
    abel
  have hpd1 : (lam ^ L •
      (∑ t ∈ Icc (k - L) k, vecMulVec (dq t) (dq t) -
        ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ))).PosDef :=
    hlow.smul (pow_pos hlam0 L)
  have hpsd_t (t : ℕ) : (vecMulVec (dq t) (dq t)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (dq t)
  have hpsd1 : (∑ t ∈ Icc (k - L) k,
      (lam ^ (k - t) - lam ^ L) • vecMulVec (dq t) (dq t)).PosSemidef := by
    refine posSemidef_sum _ fun t ht ↦ ?_
    have ht1 : k - L ≤ t := (mem_Icc.mp ht).1
    have hle : lam ^ L ≤ lam ^ (k - t) :=
      pow_le_pow_of_le_one hlam0.le hlam1 (by omega)
    exact (hpsd_t t).smul (sub_nonneg.mpr hle)
  have hpsd2 : (∑ t ∈ Icc 1 k \ Icc (k - L) k,
      lam ^ (k - t) • vecMulVec (dq t) (dq t)).PosSemidef :=
    posSemidef_sum _ fun t _ ↦ (hpsd_t t).smul (pow_nonneg hlam0.le _)
  rw [hdecomp]
  exact hpd1.add_posSemidef (hpsd1.add hpsd2)

/-- Asymptotic convergence of `rlseS` to `wlsEstimate` directly from uniform persistent
excitation and uniform entrywise bounds on `dv` and `dq`. -/
theorem tendsto_rlseS_sub_wlsEstimate_zero_of_uniform_pe {n m : ℕ} {lam ϱ₂ Mv Mq : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hϱ₂ : 0 < ϱ₂)
    (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (S₀ : Matrix (Fin n) (Fin m) ℝ) {F₀ : Matrix (Fin m) (Fin m) ℝ} (hF₀ : F₀.PosDef)
    (L : ℕ)
    (hpe : ∀ k ≥ 1,
      (∑ t ∈ Icc k (k + L), vecMulVec (dq t) (dq t) -
        ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef)
    (hdv : ∀ l (i : Fin n), |dv l i| ≤ Mv) (hdq : ∀ l (j : Fin m), |dq l j| ≤ Mq) :
    Tendsto (fun k ↦ rlseS lam dv dq S₀ F₀ k - wlsEstimate lam dv dq k) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_abs_wlsCross_le_of_bounded hlam0.le hlam1 dv dq hdv hdq
  exact tendsto_rlseS_sub_wlsEstimate_zero hlam0 hlam1 (mul_pos (pow_pos hlam0 L) hϱ₂)
    dv dq S₀ hF₀ (L + 1)
    (wlsGram_sub_posDef_of_uniform_pe hlam0 hlam1.le hϱ₂ dq L hpe)
    ⟨M, fun k _ i j ↦ hM k i j⟩

end Convergence

/-! ### Multi-Bus Non-Vacuity Witness -/

section Witness

private lemma fin_two_ne_zero_sq_sum_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1 <;> positivity

private lemma posDef_four_one_sub_twoOneOneTwo :
    ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.of ![![2, 1], ![1, 2]]).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hpos := fin_two_ne_zero_sq_sum_pos hx
  have hcalc : star x ⬝ᵥ (((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      Matrix.of ![![2, 1], ![1, 2]]) *ᵥ x) = (x 0 - x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    norm_num
    ring
  rw [hcalc]
  nlinarith [sq_nonneg (x 0 - x 1)]

private lemma posDef_twoOneOneTwo_sub_half_one :
    (Matrix.of ![![2, 1], ![1, 2]] - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hpos := fin_two_ne_zero_sq_sum_pos hx
  have hcalc : star x ⬝ᵥ ((Matrix.of ![![2, 1], ![1, 2]] -
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
      (x 0 + x 1) ^ 2 + (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    norm_num
    ring
  rw [hcalc]
  nlinarith [sq_nonneg (x 0 + x 1)]

private noncomputable def witnessSTrue : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![-1, 3]]

private noncomputable def witnessDq (l : ℕ) : Fin 2 → ℝ :=
  if l % 3 = 1 then ![1, 0] else if l % 3 = 2 then ![0, 1] else ![1, 1]

private lemma witnessDq_pe_sum (k : ℕ) :
    ∑ t ∈ Icc k (k + 2), vecMulVec (witnessDq t) (witnessDq t) =
      Matrix.of ![![2, 1], ![1, 2]] := by
  have hIcc : Icc k (k + 2) = {k, k + 1, k + 2} := by
    ext t
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  rw [hIcc, sum_insert (by simp), sum_insert (by simp), sum_singleton]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have hm1 : (k + 1) % 3 = 1 := by omega
    have hm2 : (k + 2) % 3 = 2 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessDq, hm, hm1, hm2] <;> norm_num
  · have hm1 : (k + 1) % 3 = 2 := by omega
    have hm2 : (k + 2) % 3 = 0 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessDq, hm, hm1, hm2] <;> norm_num
  · have hm1 : (k + 1) % 3 = 0 := by omega
    have hm2 : (k + 2) % 3 = 1 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessDq, hm, hm1, hm2] <;> norm_num

private lemma witness_gram_unif {k : ℕ} (hk : 2 ≤ k) :
    (wlsGram (1 / 2) witnessDq k - (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have hlam0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hlam1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  by_cases hk2 : k = 2
  · subst hk2
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨(wlsGram_isHermitian (1 / 2) witnessDq 2).sub
      (isHermitian_one.smul (IsSelfAdjoint.all _)), fun x hx ↦ ?_⟩
    have hIcc2 : Icc 1 2 = {1, 2} := by
      ext t
      simp only [mem_Icc, mem_insert, mem_singleton]
      omega
    have hcalc : star x ⬝ᵥ ((wlsGram (1 / 2) witnessDq 2 -
        (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) =
        (3 / 8 : ℝ) * x 0 ^ 2 + (7 / 8 : ℝ) * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        wlsGram_apply, hIcc2, sum_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        sum_singleton, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, witnessDq]
      norm_num
      ring
    have hpos := fin_two_ne_zero_sq_sum_pos hx
    rw [hcalc]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · have hk3 : 3 ≤ k := by omega
    have hsub3 : Icc (k - 2) k ⊆ Icc 1 k := Icc_subset_Icc (by omega) le_rfl
    have hsplit3 : wlsGram (1 / 2) witnessDq k =
        ∑ t ∈ Icc (k - 2) k, (1 / 2 : ℝ) ^ (k - t) • vecMulVec (witnessDq t) (witnessDq t) +
          ∑ t ∈ Icc 1 k \ Icc (k - 2) k,
            (1 / 2 : ℝ) ^ (k - t) • vecMulVec (witnessDq t) (witnessDq t) := by
      rw [wlsGram_def, ← sum_sdiff hsub3, add_comm]
    have hpe_tail : ∑ t ∈ Icc (k - 2) k, vecMulVec (witnessDq t) (witnessDq t) =
        Matrix.of ![![2, 1], ![1, 2]] := by
      simpa [show k - 2 + 2 = k by omega] using witnessDq_pe_sum (k - 2)
    have hdecomp : wlsGram (1 / 2) witnessDq k - (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        ((1 / 4 : ℝ) • (∑ t ∈ Icc (k - 2) k, vecMulVec (witnessDq t) (witnessDq t) -
          (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) +
          (∑ t ∈ Icc (k - 2) k,
              ((1 / 2 : ℝ) ^ (k - t) - (1 / 4 : ℝ)) • vecMulVec (witnessDq t) (witnessDq t) +
            ∑ t ∈ Icc 1 k \ Icc (k - 2) k,
              (1 / 2 : ℝ) ^ (k - t) • vecMulVec (witnessDq t) (witnessDq t)) := by
      have hsum_eq :
          ∑ t ∈ Icc (k - 2) k,
              ((1 / 2 : ℝ) ^ (k - t) - (1 / 4 : ℝ)) • vecMulVec (witnessDq t) (witnessDq t) =
            ∑ t ∈ Icc (k - 2) k,
                (1 / 2 : ℝ) ^ (k - t) • vecMulVec (witnessDq t) (witnessDq t) -
              (1 / 4 : ℝ) • ∑ t ∈ Icc (k - 2) k, vecMulVec (witnessDq t) (witnessDq t) := by
        simp_rw [sub_smul, sum_sub_distrib, ← smul_sum]
      rw [hsplit3, hsum_eq, smul_sub, smul_smul, show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by
        norm_num]
      abel
    have hpd_tail : ((1 / 4 : ℝ) • (∑ t ∈ Icc (k - 2) k, vecMulVec (witnessDq t) (witnessDq t) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef := by
      rw [hpe_tail]
      exact posDef_twoOneOneTwo_sub_half_one.smul (by norm_num)
    have hpsd_t (t : ℕ) : (vecMulVec (witnessDq t) (witnessDq t)).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (witnessDq t)
    have hpsd1 : (∑ t ∈ Icc (k - 2) k,
        ((1 / 2 : ℝ) ^ (k - t) - (1 / 4 : ℝ)) •
          vecMulVec (witnessDq t) (witnessDq t)).PosSemidef := by
      refine posSemidef_sum _ fun t ht ↦ ?_
      have ht1 : k - 2 ≤ t := (mem_Icc.mp ht).1
      have hle2 : k - t ≤ 2 := by omega
      have hpow_le : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - t) := by
        have h2 : (1 / 2 : ℝ) ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ (k - t) :=
          pow_le_pow_of_le_one hlam0.le hlam1 hle2
        have hlam2 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
        exact hlam2.trans_le h2
      exact (hpsd_t t).smul (sub_nonneg.mpr hpow_le)
    have hpsd2 : (∑ t ∈ Icc 1 k \ Icc (k - 2) k,
        (1 / 2 : ℝ) ^ (k - t) • vecMulVec (witnessDq t) (witnessDq t)).PosSemidef :=
      posSemidef_sum _ fun t _ ↦ (hpsd_t t).smul (pow_nonneg hlam0.le _)
    rw [hdecomp]
    exact hpd_tail.add_posSemidef (hpsd1.add hpsd2)

private lemma witness_bounds :
    (∀ l (j : Fin 2), |witnessDq l j| ≤ 1) ∧
      ∀ l (i : Fin 2), |(witnessSTrue *ᵥ witnessDq l) i| ≤ 4 := by
  have hdq_bd : ∀ l (j : Fin 2), |witnessDq l j| ≤ 1 := fun l j ↦ by
    by_cases h1 : l % 3 = 1
    · fin_cases j <;> simp [witnessDq, h1]
    · by_cases h2 : l % 3 = 2
      · fin_cases j <;> simp [witnessDq, h2]
      · fin_cases j <;> simp [witnessDq, h1, h2]
  refine ⟨hdq_bd, fun l i ↦ ?_⟩
  have h1 := hdq_bd l 0
  have h2 := hdq_bd l 1
  fin_cases i
  · have heq : (witnessSTrue *ᵥ witnessDq l) 0 = 2 * witnessDq l 0 + 1 * witnessDq l 1 := by
      simp [witnessSTrue, dotProduct, Fin.sum_univ_two]
    change |(witnessSTrue *ᵥ witnessDq l) 0| ≤ 4
    rw [heq]
    calc |2 * witnessDq l 0 + 1 * witnessDq l 1|
        ≤ |2 * witnessDq l 0| + |1 * witnessDq l 1| := abs_add_le _ _
      _ = 2 * |witnessDq l 0| + |witnessDq l 1| := by
          rw [abs_mul, abs_of_pos (by norm_num), one_mul]
      _ ≤ 4 := by linarith
  · have heq : (witnessSTrue *ᵥ witnessDq l) 1 = (-1) * witnessDq l 0 + 3 * witnessDq l 1 := by
      simp [witnessSTrue, dotProduct, Fin.sum_univ_two]
    change |(witnessSTrue *ᵥ witnessDq l) 1| ≤ 4
    rw [heq]
    calc |(-1) * witnessDq l 0 + 3 * witnessDq l 1|
        ≤ |(-1) * witnessDq l 0| + |3 * witnessDq l 1| := abs_add_le _ _
      _ = |witnessDq l 0| + 3 * |witnessDq l 1| := by
          rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-1 : ℝ) < 0),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          ring
      _ ≤ 4 := by linarith

/-- Concrete `2 × 2` non-vacuity witness: with forgetting factor `lam = 1 / 2`, non-diagonal true
sensitivity `S_true = !![2, 1; -1, 3]`, periodic persistently exciting inputs cycling through
`![1, 0]`, `![0, 1]`, `![1, 1]`, and noiseless responses `dv l = S_true *ᵥ dq l`, the sequence
`dq` is persistently exciting, `wlsGram` is positive definite at `k = 2` and `k = 3`,
`wlsEstimate` recovers `S_true`, shifted rLSE initialized at `k₀ = 2` matches `wlsEstimate` at
`k = 3`, and standard rLSE converges to `wlsEstimate`. -/
theorem exists_rlse_wls_nontrivial_witness :
    ∃ (lam : ℝ) (S_true : Matrix (Fin 2) (Fin 2) ℝ) (dq dv : ℕ → Fin 2 → ℝ),
      0 < lam ∧ lam < 1 ∧
      S_true 0 1 ≠ 0 ∧
      dq 1 = ![1, 0] ∧ dq 2 = ![0, 1] ∧ dq 3 = ![1, 1] ∧
      (∀ l, dv l = S_true *ᵥ dq l) ∧
      IsPersistentlyExciting dq ∧
      (wlsGram lam dq 2).PosDef ∧
      (wlsGram lam dq 3).PosDef ∧
      wlsEstimate lam dv dq 2 = S_true ∧
      wlsEstimate lam dv dq 3 = S_true ∧
      rlseFFrom 2 lam dq (wlsGram lam dq 2)⁻¹ 1 = (wlsGram lam dq 3)⁻¹ ∧
      rlseSFrom 2 lam dv dq (wlsEstimate lam dv dq 2) (wlsGram lam dq 2)⁻¹ 1 =
        wlsEstimate lam dv dq 3 ∧
      Tendsto (fun k ↦ rlseS lam dv dq 0 1 k - wlsEstimate lam dv dq k) atTop (𝓝 0) := by
  let lam : ℝ := 1 / 2
  let dv : ℕ → Fin 2 → ℝ := fun l ↦ witnessSTrue *ᵥ witnessDq l
  have hlam0 : 0 < lam := by norm_num [lam]
  have hlam1 : lam < 1 := by norm_num [lam]
  have hS01 : witnessSTrue 0 1 ≠ 0 := by simp [witnessSTrue]
  have hdq1 : witnessDq 1 = ![1, 0] := by simp [witnessDq]
  have hdq2 : witnessDq 2 = ![0, 1] := by simp [witnessDq]
  have hdq3 : witnessDq 3 = ![1, 1] := by simp [witnessDq]
  have hpe : IsPersistentlyExciting witnessDq := (isPersistentlyExciting_iff _).mpr fun k _ ↦
    ⟨2, 4, 1 / 2, by norm_num, by norm_num,
      by rw [witnessDq_pe_sum k]; exact posDef_four_one_sub_twoOneOneTwo,
      by rw [witnessDq_pe_sum k]; exact posDef_twoOneOneTwo_sub_half_one⟩
  have hspan (m₀ : ℕ) (hm₀ : 2 ≤ m₀) :
      Submodule.span ℝ (witnessDq '' (Icc 1 m₀ : Set ℕ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1mem : ![1, 0] ∈ witnessDq '' (Icc 1 m₀ : Set ℕ) :=
      ⟨1, mem_coe.mpr (mem_Icc.mpr ⟨le_rfl, by omega⟩), hdq1⟩
    have h2mem : ![0, 1] ∈ witnessDq '' (Icc 1 m₀ : Set ℕ) :=
      ⟨2, mem_coe.mpr (mem_Icc.mpr ⟨by omega, hm₀⟩), hdq2⟩
    have hx : x = x 0 • (![1, 0] : Fin 2 → ℝ) + x 1 • (![0, 1] : Fin 2 → ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span h1mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2mem))
  have hG2 : (wlsGram lam witnessDq 2).PosDef :=
    wlsGram_posDef_of_span_eq_top hlam0 (hspan 2 le_rfl)
  have hG3 : (wlsGram lam witnessDq 3).PosDef :=
    wlsGram_posDef_of_span_eq_top hlam0 (hspan 3 (by omega))
  have hEst2 : wlsEstimate lam dv witnessDq 2 = witnessSTrue :=
    wlsEstimate_eq_of_eq_mulVec lam dv witnessDq 2 witnessSTrue hG2.isUnit fun _ _ ↦ rfl
  have hEst3 : wlsEstimate lam dv witnessDq 3 = witnessSTrue :=
    wlsEstimate_eq_of_eq_mulVec lam dv witnessDq 3 witnessSTrue hG3.isUnit fun _ _ ↦ rfl
  have hF_step : rlseFFrom 2 lam witnessDq (wlsGram lam witnessDq 2)⁻¹ 1 =
      (wlsGram lam witnessDq 3)⁻¹ :=
    rlseFFrom_eq_wlsGram_inv hlam0 witnessDq 2 hG2 1
  have hS_step : rlseSFrom 2 lam dv witnessDq (wlsEstimate lam dv witnessDq 2)
      (wlsGram lam witnessDq 2)⁻¹ 1 = wlsEstimate lam dv witnessDq 3 :=
    rlseSFrom_eq_wlsEstimate hlam0 dv witnessDq 2 hG2 1
  obtain ⟨M, hM⟩ := exists_abs_wlsCross_le_of_bounded hlam0.le hlam1 dv witnessDq
    witness_bounds.2 witness_bounds.1
  have htend :
      Tendsto (fun k ↦ rlseS lam dv witnessDq 0 1 k - wlsEstimate lam dv witnessDq k)
        atTop (𝓝 0) :=
    tendsto_rlseS_sub_wlsEstimate_zero hlam0 hlam1 (by norm_num) dv witnessDq 0 PosDef.one 2
      (fun _ hk ↦ witness_gram_unif hk) ⟨M, fun k _ i j ↦ hM k i j⟩
  exact ⟨lam, witnessSTrue, witnessDq, dv, hlam0, hlam1, hS01, hdq1, hdq2, hdq3,
    fun _ ↦ rfl, hpe, hG2, hG3, hEst2, hEst3, hF_step, hS_step, htend⟩

end Witness

end Papers.arxiv_2303_08164
