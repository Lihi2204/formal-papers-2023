/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03482.AutomorphismPropagation

import PaperLib.Analysis.Complex.WeightedHardy.Kacnelson
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

/-!
# Sufficiency of Slowly Oscillating Weights on Weighted Hardy Spaces

This module formalizes Subsection 4.2 and the classical
applications and separating remarks of Section 4 of Pascal Lefèvre, Daniel Li, Hervé Queffélec,
and Luis Rodríguez-Piazza, *Characterization of weighted Hardy spaces on which all composition
operators are bounded* (`arXiv:2312.03482`):

- Exponential off-diagonal decay of Taylor coefficients for symbols holomorphic on a neighborhood of
  $\overline{\mathbb{D}}$.
- Dyadic-$\lambda$ block Schur + Hilbert–Schmidt weighted boundedness criterion for slowly
  oscillating weights.
- Sufficiency of `Complex.IsSlowlyOscillating β` for all symbols analytic on a neighborhood of
  $\overline{\mathbb{D}}$ and all disc automorphisms.
- Classical Dirichlet and Bergman applications together with sharp separating remarks.

## Main declarations

- `exists_exp_decay_taylorCoeff_pow_of_analytic_closedBall`: off-diagonal exponential
  Taylor coefficient decay for symbols analytic near $\overline{\mathbb{D}}$.
- `exists_weighted_schur_clm_of_offdiag_decay`: dyadic-$\lambda$ Schur +
  Hilbert–Schmidt diagonal similarity for slowly oscillating weights.
- `mapsToWeightedHardy_of_isSlowlyOscillating_of_analytic_closedBall`,
  `mapsToWeightedHardy_of_pos_of_isSlowlyOscillating_of_analytic_closedBall`,
  `mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating`,
  `mapsToWeightedHardy_discAutMap_of_pos_of_isSlowlyOscillating`: sufficiency of
  `Complex.IsSlowlyOscillating β` for symbols holomorphic on a neighborhood of
  $\overline{\mathbb{D}}$ and all Möbius disc automorphisms.
- `isSlowlyOscillating_dirichletWeight`,
  `forall_mapsToWeightedHardy_dirichletWeight_discAutMap`,
  `isSlowlyOscillating_bergmanWeight`,
  `forall_mapsToWeightedHardy_bergmanWeight_discAutMap`,
  `logSqDecayWeight`, `logSqDecayWeight_separates`,
  `factorialStepWeight_one_originFixing_not_isSlowlyOscillating`: classical
  applications and sharp separation witnesses.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{majo coeff}`: `exists_exp_decay_taylorCoeff_pow_of_analytic_closedBall`.
- `\label{lemma LU}`: `exists_weighted_schur_clm_of_offdiag_decay`.
- `\label{subsec: CS for T_a}`, `\label{theo CS T_a beta SO}`:
  `mapsToWeightedHardy_of_isSlowlyOscillating_of_analytic_closedBall`,
  `mapsToWeightedHardy_of_pos_of_isSlowlyOscillating_of_analytic_closedBall`,
  `mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating`,
  `mapsToWeightedHardy_discAutMap_of_pos_of_isSlowlyOscillating`.

## Formalization Notes

- In Lemma `\ref{majo coeff}`, the claim "$M(r) = e^{-\rho}$" fails when $\varphi \equiv 0$ (since
  $M(r) = 0$); taking $M_1 = \max(e^{-1}, \sup_{|z|=r} |\varphi(z)|) \in (0, 1)$ gives
  $M(r) \le e^{-\rho}$ with $\rho > 0$ uniformly, including $\varphi \equiv 0$.
- In Lemma `\ref{lemma LU}` (`main.tex` line 1255), the off-block check assumes $n \ge 1$ and omits
  $n = 0$; including $0 \in J_0$ covers $n = 0$ cleanly via $m \ge \lambda^2 \ge \lambda \cdot 0$.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

/-! ### Section 1: Sufficiency of Slow Oscillation -/

private lemma exists_closedBall_gt_one_subset_open {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Ω) :
    ∃ R : ℝ, 1 < R ∧ Metric.closedBall (0 : ℂ) R ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hct⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hΩ hsub
  refine ⟨1 + δ / 2, by linarith, fun w hw ↦ hct ?_⟩
  rw [mem_closedBall_zero_iff] at hw
  by_cases hw1 : ‖w‖ ≤ 1
  · exact Metric.mem_cthickening_of_dist_le w w δ (Metric.closedBall (0 : ℂ) 1)
      (mem_closedBall_zero_iff.mpr hw1) (by simp [hδ_pos.le])
  · have hw_pos : 0 < ‖w‖ := by linarith
    let y : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
    have hy_mem : y ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hdist : dist w y ≤ δ := by
      rw [dist_eq_norm, show w - y = (((1 - ‖w‖⁻¹ : ℝ) : ℂ)) * w by dsimp [y]; push_cast; ring,
        norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by have : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith),
        sub_mul, one_mul, inv_mul_cancel₀ hw_pos.ne']
      linarith
    exact Metric.mem_cthickening_of_dist_le w y δ (Metric.closedBall (0 : ℂ) 1) hy_mem hdist

private lemma norm_taylorCoeff_pow_le_of_sphere_bound {φ : ℂ → ℂ} {r K : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) r))
    (hsp : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖φ ζ‖ ≤ K) (m n : ℕ) :
    ‖iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ)‖ ≤ K ^ n / r ^ m := by
  have hd : DiffContOnCl ℂ (fun z : ℂ ↦ (φ z) ^ n) (Metric.ball (0 : ℂ) r) :=
    ((hdiff.pow n).mono closure_ball_subset_closedBall).diffContOnCl
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr hd (C := K ^ n)
    fun ζ hζ ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsp ζ hζ) n
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hm_pos]
  exact hcauchy.trans_eq (by ring)

/-- Off-diagonal exponential Taylor coefficient decay: if `φ : ℂ → ℂ` is a holomorphic disc self-map
(`IsDiscSelfMap φ`) extending holomorphically to an open neighborhood `Ω ⊇ Metric.closedBall 0 1`,
then there exist `b > 0` and `lam : ℕ` (`1 < lam`) such that for all `m, n : ℕ`,
- `lam * m ≤ n → ‖iteratedDeriv m (fun z ↦ φ z ^ n) 0 / m!‖ ≤ exp (-b * n)`,
- `lam * n ≤ m → ‖iteratedDeriv m (fun z ↦ φ z ^ n) 0 / m!‖ ≤ exp (-b * m)`. -/
theorem exists_exp_decay_taylorCoeff_pow_of_analytic_closedBall {φ : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Ω)
    (hφ_hol : DifferentiableOn ℂ φ Ω) (hφ : IsDiscSelfMap φ) :
    ∃ (b : ℝ) (lam : ℕ), 0 < b ∧ 1 < lam ∧ ∀ m n : ℕ,
      (lam * m ≤ n →
        ‖iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ)‖ ≤
          Real.exp (-b * (n : ℝ))) ∧
      (lam * n ≤ m →
        ‖iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ)‖ ≤
          Real.exp (-b * (m : ℝ))) := by
  let r₁ : ℝ := Real.exp (-1 : ℝ)
  have hr₁_pos : 0 < r₁ := Real.exp_pos _
  have hr₁_lt : r₁ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsp₁_sub : Metric.sphere (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) 1 := sphere_subset_ball hr₁_lt
  obtain ⟨z₁, hz₁_mem, hz₁_max⟩ := (isCompact_sphere (0 : ℂ) r₁).exists_isMaxOn
    ⟨(r₁ : ℂ), by simp [hr₁_pos.le]⟩ (hφ.1.continuousOn.norm.mono hsp₁_sub)
  let M₁ : ℝ := max ‖φ z₁‖ (Real.exp (-1 : ℝ))
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hM₁_lt : M₁ < 1 :=
    max_lt (mem_ball_zero_iff.mp (hφ.2 (hsp₁_sub hz₁_mem))) (Real.exp_lt_one_iff.mpr (by norm_num))
  let ρ : ℝ := -Real.log M₁
  have hρ_pos : 0 < ρ := neg_pos.mpr (Real.log_neg hM₁_pos hM₁_lt)
  have hsp₁_bd : ∀ ζ ∈ Metric.sphere (0 : ℂ) r₁, ‖φ ζ‖ ≤ Real.exp (-ρ) := fun ζ hζ ↦
    (by rw [neg_neg, Real.exp_log hM₁_pos] : M₁ = Real.exp (-ρ)) ▸
      (hz₁_max hζ).trans (le_max_left _ _)
  obtain ⟨R, hR_gt1, hR_sub⟩ := exists_closedBall_gt_one_subset_open hΩ_open hΩ_sub
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  let η : ℝ := Real.log R
  have hη_pos : 0 < η := Real.log_pos hR_gt1
  obtain ⟨z₂, _, hz₂_max⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn
    ⟨(R : ℂ), by simp [hR_pos.le]⟩
    (hφ_hol.continuousOn.norm.mono (sphere_subset_closedBall.trans hR_sub))
  let M₂ : ℝ := max ‖φ z₂‖ (Real.exp 1)
  have hM₂_gt1 : 1 < M₂ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (le_max_right _ _)
  let μ : ℝ := Real.log M₂
  have hspR_bd : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖φ ζ‖ ≤ Real.exp μ := fun ζ hζ ↦
    (Real.exp_log (zero_lt_one.trans hM₂_gt1)).symm ▸ (hz₂_max hζ).trans (le_max_left _ _)
  let lam : ℕ := Nat.ceil (max (2 / ρ) (2 * μ / η)) + 2
  let b : ℝ := min (ρ / 2) (η / 2)
  have hlam_rho : 2 / ρ ≤ (lam : ℝ) := (le_max_left _ _).trans ((Nat.le_ceil _).trans (by
    dsimp [lam]; push_cast; exact le_add_of_nonneg_right (by norm_num)))
  have hlam_eta : 2 * μ / η ≤ (lam : ℝ) := (le_max_right _ _).trans ((Nat.le_ceil _).trans (by
    dsimp [lam]; push_cast; exact le_add_of_nonneg_right (by norm_num)))
  refine ⟨b, lam, lt_min (half_pos hρ_pos) (half_pos hη_pos), by dsimp [lam]; omega,
    fun m n ↦ ⟨fun hmn ↦ ?_, fun hnm ↦ ?_⟩⟩
  · have hdiv := norm_taylorCoeff_pow_le_of_sphere_bound hr₁_pos
      (hφ.1.mono (closedBall_subset_ball hr₁_lt)) hsp₁_bd m n
    have hr₁m : (Real.exp (-ρ)) ^ n / r₁ ^ m = Real.exp ((m : ℝ) - ρ * (n : ℝ)) := by
      dsimp [r₁]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring
    have hmn_real : (lam : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hm_le : (m : ℝ) ≤ (ρ / 2) * (n : ℝ) := by
      have hmul := (mul_le_mul_of_nonneg_right hlam_rho (Nat.cast_nonneg m)).trans hmn_real
      have hcancel : (ρ / 2) * (2 / ρ * (m : ℝ)) = (m : ℝ) := by field_simp [hρ_pos.ne']
      exact (mul_le_mul_of_nonneg_left hmul (half_pos hρ_pos).le).trans_eq' hcancel
    have hbn : b * (n : ℝ) ≤ (ρ / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
    exact hdiv.trans (hr₁m ▸ Real.exp_le_exp.mpr (by linarith only [hm_le, hbn]))
  · have hdiv := norm_taylorCoeff_pow_le_of_sphere_bound hR_pos (hφ_hol.mono hR_sub) hspR_bd m n
    have hRm : (Real.exp μ) ^ n / R ^ m = Real.exp (μ * (n : ℝ) - η * (m : ℝ)) := by
      rw [show R = Real.exp η from (Real.exp_log hR_pos).symm, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring
    have hnm_real : (lam : ℝ) * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hn_le : μ * (n : ℝ) ≤ (η / 2) * (m : ℝ) := by
      have hmul := (mul_le_mul_of_nonneg_right hlam_eta (Nat.cast_nonneg n)).trans hnm_real
      have hcancel : (η / 2) * (2 * μ / η * (n : ℝ)) = μ * (n : ℝ) := by field_simp [hη_pos.ne']
      exact (mul_le_mul_of_nonneg_left hmul (half_pos hη_pos).le).trans_eq' hcancel
    have hbm : b * (m : ℝ) ≤ (η / 2) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m)
    exact hdiv.trans (hRm ▸ Real.exp_le_exp.mpr (by linarith only [hn_le, hbm]))

private lemma lp_summable_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.hasSum_norm hp x).summable

private lemma lp_tsum_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∑' n : ℕ, ‖x n‖ ^ 2 = ‖x‖ ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := (lp.hasSum_norm hp x).tsum_eq
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private noncomputable def diagCutoffCLM (S : Finset ℕ) (w : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if n ∈ S then (w n : ℂ) * x n else 0,
        memℓp_gen (by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [hn])⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> ring)
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring) }
    (∑ n ∈ S, |w n|) fun x ↦ by
      let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ if n ∈ S then (w n : ℂ) * x n else 0,
        memℓp_gen (by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            summable_of_ne_finset_zero (s := S) fun n hn ↦ by simp [hn])⟩
      have hy_sq : ‖y‖ ^ 2 = ∑ n ∈ S, |w n| ^ 2 * ‖x n‖ ^ 2 := by
        rw [← lp_tsum_norm_sq y, tsum_eq_sum (s := S) fun n hn ↦ by simp [y, hn]]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        change ‖(if n ∈ S then (w n : ℂ) * x n else 0)‖ ^ 2 = _
        simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hsq_le : ‖y‖ ^ 2 ≤ ((∑ k ∈ S, |w k|) * ‖x‖) ^ 2 := by
        rw [hy_sq, mul_pow]
        calc
          ∑ n ∈ S, |w n| ^ 2 * ‖x n‖ ^ 2
              ≤ ∑ n ∈ S, (∑ k ∈ S, |w k|) ^ 2 * ‖x n‖ ^ 2 := Finset.sum_le_sum fun n hn ↦
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
                  (Finset.single_le_sum (f := fun k ↦ |w k|) (fun _ _ ↦ abs_nonneg _) hn) 2)
                  (sq_nonneg _)
          _ = (∑ k ∈ S, |w k|) ^ 2 * ∑ n ∈ S, ‖x n‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ (∑ k ∈ S, |w k|) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
              (lp_tsum_norm_sq x ▸ (lp_summable_norm_sq x).sum_le_tsum S fun _ _ ↦ sq_nonneg _)
              (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg y)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg x))).mp hsq_le

private lemma diagCutoffCLM_apply (S : Finset ℕ) (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagCutoffCLM S w x n = if n ∈ S then (w n : ℂ) * x n else 0 := rfl

private lemma inner_diagCutoffCLM_left (S : Finset ℕ) (w : ℕ → ℝ)
    (y z : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪y, diagCutoffCLM S w z⟫_ℂ = ⟪diagCutoffCLM S w y, z⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [diagCutoffCLM_apply, RCLike.inner_apply]
  by_cases hn : n ∈ S
  · simp [hn, Complex.conj_ofReal]; ring
  · simp [hn]

private lemma norm_diagCutoffCLM_le_sqrt_sum (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ S, |w n| ≤ 1) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖diagCutoffCLM S w x‖ ≤ Real.sqrt (∑ n ∈ S, ‖x n‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← lp_tsum_norm_sq (diagCutoffCLM S w x),
    tsum_eq_sum (s := S) fun n hn ↦ by simp [diagCutoffCLM_apply, hn]]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [diagCutoffCLM_apply]
  simp only [hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hw n hn) 2)

private def blockJ (lam k : ℕ) : Finset ℕ :=
  if k = 0 then Finset.range lam else Finset.Ico (lam ^ k) (lam ^ (k + 1))

private def blockI (lam k : ℕ) : Finset ℕ :=
  if k = 0 then Finset.range (lam ^ 2) else Finset.Ico (lam ^ (k - 1)) (lam ^ (k + 2))

private lemma blockJ_nonempty {lam : ℕ} (hlam : 1 < lam) (k : ℕ) : (blockJ lam k).Nonempty := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨0, by simp [blockJ]; omega⟩
  · exact ⟨lam ^ k, by
      simp only [blockJ, hk0, ↓reduceIte, Finset.mem_Ico]
      exact ⟨le_rfl, Nat.pow_lt_pow_right hlam (Nat.lt_succ_self k)⟩⟩

private lemma blockI_nonempty {lam : ℕ} (hlam : 1 < lam) (k : ℕ) : (blockI lam k).Nonempty := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨0, by simp only [blockI, ↓reduceIte, Finset.mem_range]; positivity⟩
  · exact ⟨lam ^ (k - 1), by
      simp only [blockI, hk0, ↓reduceIte, Finset.mem_Ico]
      exact ⟨le_rfl, Nat.pow_lt_pow_right hlam (by omega)⟩⟩

private lemma blockJ_disjoint {lam : ℕ} (hlam : 1 < lam) :
    Pairwise (fun k₁ k₂ ↦ Disjoint (blockJ lam k₁) (blockJ lam k₂)) := by
  intro k₁ k₂ hne
  wlog hlt : k₁ < k₂
  · exact (this hlam hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  have hk₂0 : k₂ ≠ 0 := by omega
  have hn₂_ge : lam ^ k₂ ≤ n := by
    simp only [blockJ, hk₂0, ↓reduceIte, Finset.mem_Ico] at hn₂; exact hn₂.1
  have hn₁_lt : n < lam ^ (k₁ + 1) := by
    by_cases hk₁0 : k₁ = 0
    · subst hk₁0; simpa [blockJ] using hn₁
    · simp only [blockJ, hk₁0, ↓reduceIte, Finset.mem_Ico] at hn₁; exact hn₁.2
  have hpow : lam ^ (k₁ + 1) ≤ lam ^ k₂ := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma exists_mem_blockJ {lam : ℕ} (hlam : 1 < lam) (n : ℕ) :
    ∃ k : ℕ, n ∈ blockJ lam k := by
  by_cases hn : n < lam
  · exact ⟨0, by simp [blockJ, hn]⟩
  · have hlog_pos : Nat.log lam n ≠ 0 := fun h0 ↦ by
      have := Nat.lt_pow_succ_log_self hlam n
      rw [h0, Nat.succ_eq_add_one, zero_add, pow_one] at this; omega
    refine ⟨Nat.log lam n, ?_⟩
    simp only [blockJ, hlog_pos, ↓reduceIte, Finset.mem_Ico]
    exact ⟨Nat.pow_log_le_self lam (by omega), Nat.lt_pow_succ_log_self hlam n⟩

private lemma exists_interval_mem_blockI {lam : ℕ} (hlam : 1 < lam) (m : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, m ∈ blockI lam k → k ∈ Finset.Icc k₀ (k₀ + 2) := by
  by_cases hm : m < lam ^ 2
  · refine ⟨0, fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le k, ?_⟩⟩
    by_contra hgt
    have hk0 : k ≠ 0 := by omega
    simp only [blockI, hk0, ↓reduceIte, Finset.mem_Ico] at hk
    have hpow : lam ^ 2 ≤ lam ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · let p : ℕ := Nat.log lam m
    have hm0 : m ≠ 0 := by have := Nat.one_le_pow 2 lam (by omega); omega
    have hp_lo : lam ^ p ≤ m := Nat.pow_log_le_self lam hm0
    have hp_hi : m < lam ^ (p + 1) := Nat.lt_pow_succ_log_self hlam m
    have hp2 : 2 ≤ p := by
      by_contra hlt
      have : m < lam ^ 2 := hp_hi.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    refine ⟨p - 1, fun k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hk0 : k ≠ 0 := fun h0 ↦ by
      subst h0; simp only [blockI, ↓reduceIte, Finset.mem_range] at hk; omega
    simp only [blockI, hk0, ↓reduceIte, Finset.mem_Ico] at hk
    have hlt1 : p < k + 2 := (Nat.pow_lt_pow_iff_right hlam).mp (hp_lo.trans_lt hk.2)
    have hlt2 : k - 1 < p + 1 := (Nat.pow_lt_pow_iff_right hlam).mp (hk.1.trans_lt hp_hi)
    omega

private lemma off_block_implies_lam_mul_le {lam m n k : ℕ} (hlam : 1 < lam)
    (hn : n ∈ blockJ lam k) (hm : m ∉ blockI lam k) :
    (lam * m ≤ n ∧ 1 ≤ n) ∨ (lam * n ≤ m ∧ 1 ≤ m) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [blockJ, ↓reduceIte, Finset.mem_range] at hn
    simp only [blockI, ↓reduceIte, Finset.mem_range, not_lt] at hm
    right
    have hmul : lam * n < lam ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hn (by omega)
    exact ⟨by omega, (Nat.one_le_pow 2 lam (by omega)).trans hm⟩
  · simp only [blockJ, hk0, ↓reduceIte, Finset.mem_Ico] at hn
    simp only [blockI, hk0, ↓reduceIte, Finset.mem_Ico, not_and, not_lt] at hm
    by_cases hm_lo : m < lam ^ (k - 1)
    · left
      have hmul : lam * m < lam ^ k :=
        (Nat.mul_lt_mul_of_pos_left hm_lo (by omega)).trans_eq
          (by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)])
      exact ⟨hmul.le.trans hn.1, (Nat.one_le_pow k lam (by omega)).trans hn.1⟩
    · right
      have hm_hi : lam ^ (k + 2) ≤ m := hm (not_lt.mp hm_lo)
      have hmul : lam * n < lam ^ (k + 2) :=
        (Nat.mul_lt_mul_of_pos_left hn.2 (by omega)).trans_eq (pow_succ' lam (k + 1)).symm
      exact ⟨hmul.le.trans hm_hi, (Nat.one_le_pow (k + 2) lam (by omega)).trans hm_hi⟩

private noncomputable def hilbertSchmidtCols (M : ℕ → ℕ → ℂ)
    (hcol : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ M m n) 2)
    (hsum : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖M m n‖ ^ 2)) :
    lp (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ ℂ) 2) 2 :=
  let f : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ ⟨fun m ↦ M m n, hcol n⟩
  have hf : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact hsum.congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      exact lp_tsum_norm_sq (f n)
  ⟨f, hf⟩

private noncomputable def hilbertSchmidtMatrixOp (M : ℕ → ℕ → ℂ)
    (hcol : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ M m n) 2)
    (hsum : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖M m n‖ ^ 2)) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))).columnOperator
    (hilbertSchmidtCols M hcol hsum)

private lemma hilbertSchmidtMatrixOp_single_apply (M : ℕ → ℕ → ℂ)
    (hcol : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ M m n) 2)
    (hsum : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖M m n‖ ^ 2)) (m n : ℕ) :
    (hilbertSchmidtMatrixOp M hcol hsum (lp.single 2 n 1)) m = M m n := by
  let b0 : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
  have hb0 : b0 n = lp.single 2 n (1 : ℂ) := by
    apply (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).injective
    simpa [b0] using b0.repr_self n
  rw [← hb0, hilbertSchmidtMatrixOp, b0.columnOperator_apply_self]; rfl

private lemma summable_succ_pow_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * Real.exp (-δ * (n : ℝ))) := by
  have hlt : ‖Real.exp (-δ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := ((summable_pow_mul_geometric_of_norm_lt_one d hlt).comp_injective
    Nat.succ_injective).mul_left (Real.exp δ)
  refine h0.congr fun n ↦ ?_
  dsimp [Function.comp_def]
  have hexp : Real.exp δ * (Real.exp (-δ)) ^ (n + 1) = Real.exp (-δ * (n : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [← hexp]; push_cast; ring

private lemma exists_compact_ratio_bound_on_blocks {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β) {lam : ℕ} (hlam : 1 < lam) :
    ∃ K : ℝ, 0 < K ∧ ∀ k m n : ℕ, m ∈ blockI lam k → n ∈ blockJ lam k → β m / β n ≤ K := by
  obtain ⟨ρ, _, hρ_cpt, hρ_bd⟩ := (isSlowlyOscillating_iff_exists_compact_ratio_bound hpos).mp hSO
  let L : ℝ := ((lam ^ 2 : ℕ) : ℝ)
  have hL_pos : 0 < L := by positivity
  obtain ⟨K₁, hK₁⟩ := hρ_cpt (Set.Icc L⁻¹ L) isCompact_Icc
    (fun _ ht ↦ lt_of_lt_of_le (inv_pos.mpr hL_pos) ht.1)
  let IJ₀ := (blockI lam 0).product (blockJ lam 0)
  have hIJ₀_ne : IJ₀.Nonempty := (blockI_nonempty hlam 0).product (blockJ_nonempty hlam 0)
  let K₀ : ℝ := IJ₀.sup' hIJ₀_ne fun p ↦ β p.1 / β p.2
  refine ⟨max (max K₀ K₁) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun k m n hm hn ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (Finset.le_sup' (fun p : ℕ × ℕ ↦ β p.1 / β p.2)
      (Finset.mem_product.mpr ⟨hm, hn⟩ : (m, n) ∈ IJ₀)).trans
      ((le_max_left K₀ K₁).trans (le_max_left _ _))
  · simp only [blockI, hk0, ↓reduceIte, Finset.mem_Ico] at hm
    simp only [blockJ, hk0, ↓reduceIte, Finset.mem_Ico] at hn
    have hm1 : 1 ≤ m := (Nat.one_le_pow (k - 1) lam (by omega)).trans hm.1
    have hn1 : 1 ≤ n := (Nat.one_le_pow k lam (by omega)).trans hn.1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h_hi : (m : ℝ) / (n : ℝ) ≤ L := by
      have hmul : m ≤ lam ^ 2 * n := by
        calc
          m ≤ lam ^ (k + 2) := hm.2.le
          _ = lam ^ 2 * lam ^ k := by rw [← pow_add]; congr 1; omega
          _ ≤ lam ^ 2 * n := Nat.mul_le_mul_left (lam ^ 2) hn.1
      rw [div_le_iff₀ hn_pos]; simpa [L] using (Nat.cast_le (α := ℝ).mpr hmul)
    have h_lo : L⁻¹ ≤ (m : ℝ) / (n : ℝ) := by
      have hmul : n ≤ lam ^ 2 * m := by
        calc
          n ≤ lam ^ (k + 1) := hn.2.le
          _ = lam ^ 2 * lam ^ (k - 1) := by rw [← pow_add]; congr 1; omega
          _ ≤ lam ^ 2 * m := Nat.mul_le_mul_left (lam ^ 2) hm.1
      have hnm : (n : ℝ) / (m : ℝ) ≤ L :=
        (div_le_iff₀ hm_pos).mpr (by simpa [L] using (Nat.cast_le (α := ℝ).mpr hmul))
      simpa [inv_div] using inv_anti₀ (div_pos hn_pos hm_pos) hnm
    exact ((hρ_bd m n hm1 hn1).2.trans
      (hK₁ (Set.mem_image_of_mem ρ ⟨h_lo, h_hi⟩))).trans
      ((le_max_right K₀ K₁).trans (le_max_left _ _))

private lemma sum_blockI_norm_sq_le {lam : ℕ} (hlam : 1 < lam) (S : Finset ℕ)
    (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∑ k ∈ S, ∑ m ∈ blockI lam k, ‖y m‖ ^ 2 ≤ 3 * ‖y‖ ^ 2 := by
  let M : Finset ℕ := S.biUnion (blockI lam)
  have hsplit : ∑ k ∈ S, ∑ m ∈ blockI lam k, ‖y m‖ ^ 2 =
      ∑ m ∈ M, ∑ k ∈ S, if m ∈ blockI lam k then ‖y m‖ ^ 2 else 0 := by
    calc
      ∑ k ∈ S, ∑ m ∈ blockI lam k, ‖y m‖ ^ 2
          = ∑ k ∈ S, ∑ m ∈ M, if m ∈ blockI lam k then ‖y m‖ ^ 2 else 0 :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem _ hk)]
      _ = ∑ m ∈ M, ∑ k ∈ S, if m ∈ blockI lam k then ‖y m‖ ^ 2 else 0 := Finset.sum_comm
  have hpt : ∀ m : ℕ, (∑ k ∈ S, if m ∈ blockI lam k then ‖y m‖ ^ 2 else 0) ≤ 3 * ‖y m‖ ^ 2 :=
    fun m ↦ by
      obtain ⟨k₀, hk₀⟩ := exists_interval_mem_blockI hlam m
      have h1 : (∑ k ∈ S, if m ∈ blockI lam k then ‖y m‖ ^ 2 else 0) ≤
          ∑ k ∈ S ∩ Finset.Icc k₀ (k₀ + 2), ‖y m‖ ^ 2 := by
        rw [← Finset.sum_ite_mem]
        exact Finset.sum_le_sum fun k _ ↦ by
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (hk₀ k h1) h2
          · exact sq_nonneg _
          · exact le_rfl
      have hcard : (S ∩ Finset.Icc k₀ (k₀ + 2)).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Nat.card_Icc]; omega)
      exact (by simpa using h1 : _ ≤ ((S ∩ Finset.Icc k₀ (k₀ + 2)).card : ℝ) * ‖y m‖ ^ 2).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _))
  have hy_sum_le : ∑ m ∈ M, ‖y m‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    lp_tsum_norm_sq y ▸ (lp_summable_norm_sq y).sum_le_tsum M fun _ _ ↦ sq_nonneg _
  calc
    ∑ k ∈ S, ∑ m ∈ blockI lam k, ‖y m‖ ^ 2
        ≤ ∑ m ∈ M, 3 * ‖y m‖ ^ 2 := hsplit ▸ Finset.sum_le_sum fun m _ ↦ hpt m
    _ = 3 * ∑ m ∈ M, ‖y m‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hy_sum_le (by norm_num)

private lemma sum_blockJ_norm_sq_le {lam : ℕ} (hlam : 1 < lam) (S : Finset ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∑ k ∈ S, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← lp_tsum_norm_sq x, ← Finset.sum_biUnion (fun _ _ _ _ hne ↦ blockJ_disjoint hlam hne)]
  exact (lp_summable_norm_sq x).sum_le_tsum _ fun _ _ ↦ sq_nonneg _

private noncomputable def blockMk (β : ℕ → ℝ) {lam : ℕ} (hlam : 1 < lam) (k : ℕ) : ℝ :=
  (blockI lam k).sup' (blockI_nonempty hlam k) fun m ↦ Real.sqrt (β m)

private noncomputable def blockmk (β : ℕ → ℝ) {lam : ℕ} (hlam : 1 < lam) (k : ℕ) : ℝ :=
  (blockJ lam k).inf' (blockJ_nonempty hlam k) fun n ↦ Real.sqrt (β n)

private lemma blockMk_pos {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) {lam : ℕ} (hlam : 1 < lam)
    (k : ℕ) : 0 < blockMk β hlam k := by
  obtain ⟨m₀, hm₀⟩ := blockI_nonempty hlam k
  exact (Real.sqrt_pos.mpr (hpos m₀)).trans_le (Finset.le_sup' (fun m ↦ Real.sqrt (β m)) hm₀)

private lemma blockmk_pos {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) {lam : ℕ} (hlam : 1 < lam)
    (k : ℕ) : 0 < blockmk β hlam k :=
  (Finset.lt_inf'_iff (blockJ_nonempty hlam k)).mpr fun n _ ↦ Real.sqrt_pos.mpr (hpos n)

private noncomputable def blockOpPk (β : ℕ → ℝ) {lam : ℕ} (hlam : 1 < lam) (k : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  diagCutoffCLM (blockI lam k) (fun m ↦ Real.sqrt (β m) / blockMk β hlam k)

private noncomputable def blockOpQk (β : ℕ → ℝ) {lam : ℕ} (hlam : 1 < lam) (k : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  diagCutoffCLM (blockJ lam k) (fun n ↦ blockmk β hlam k / Real.sqrt (β n))

private noncomputable def blockOpRk (β : ℕ → ℝ)
    (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    {lam : ℕ} (hlam : 1 < lam) (k : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((blockMk β hlam k / blockmk β hlam k : ℝ) : ℂ) •
    (blockOpPk β hlam k ∘L A ∘L blockOpQk β hlam k)

private lemma blockOp_sum_norm_le {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) {lam : ℕ} (hlam : 1 < lam)
    {K : ℝ} (hK : ∀ k m n : ℕ, m ∈ blockI lam k → n ∈ blockJ lam k → β m / β n ≤ K)
    (S : Finset ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖∑ k ∈ S, blockOpRk β A hlam k x‖ ≤
      Real.sqrt (3 * K) * ‖A‖ * Real.sqrt (∑ k ∈ S, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) := by
  have hM_div_m : ∀ k : ℕ, blockMk β hlam k / blockmk β hlam k ≤ Real.sqrt K := fun k ↦ by
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup' (blockI_nonempty hlam k)
      (fun m ↦ Real.sqrt (β m))
    obtain ⟨n₀, hn₀, hn₀_eq⟩ := Finset.exists_mem_eq_inf' (blockJ_nonempty hlam k)
      (fun n ↦ Real.sqrt (β n))
    rw [blockMk, blockmk, hm₀_eq, hn₀_eq, ← Real.sqrt_div (hpos m₀).le]
    exact Real.sqrt_le_sqrt (hK k m₀ n₀ hm₀ hn₀)
  have hPk_bd : ∀ k m, m ∈ blockI lam k → |Real.sqrt (β m) / blockMk β hlam k| ≤ 1 :=
    fun k m hm ↦ by
      rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (blockMk_pos hpos hlam k).le),
        div_le_one (blockMk_pos hpos hlam k)]
      exact Finset.le_sup' (fun j ↦ Real.sqrt (β j)) hm
  have hQk_bd : ∀ k n, n ∈ blockJ lam k → |blockmk β hlam k / Real.sqrt (β n)| ≤ 1 :=
    fun k n hn ↦ by
      have hsq_pos : 0 < Real.sqrt (β n) := Real.sqrt_pos.mpr (hpos n)
      rw [abs_of_nonneg (div_nonneg (blockmk_pos hpos hlam k).le hsq_pos.le), div_le_one hsq_pos]
      exact Finset.inf'_le (fun j ↦ Real.sqrt (β j)) hn
  set z : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ k ∈ S, blockOpRk β A hlam k x
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; positivity
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzz : ‖z‖ ^ 2 = ‖⟪z, z⟫_ℂ‖ := by
      simp [inner_self_eq_norm_sq_to_K]
    have hterm : ∀ k ∈ S, ‖⟪z, blockOpRk β A hlam k x⟫_ℂ‖ ≤
        (Real.sqrt K * ‖A‖) *
          (Real.sqrt (∑ m ∈ blockI lam k, ‖z m‖ ^ 2) *
            Real.sqrt (∑ n ∈ blockJ lam k, ‖x n‖ ^ 2)) := fun k _ ↦ by
      have hk_eq : ⟪z, blockOpRk β A hlam k x⟫_ℂ =
          ((blockMk β hlam k / blockmk β hlam k : ℝ) : ℂ) *
            ⟪blockOpPk β hlam k z, A (blockOpQk β hlam k x)⟫_ℂ := by
        dsimp only [blockOpRk]
        rw [smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, blockOpPk, inner_diagCutoffCLM_left]
      rw [hk_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (blockMk_pos hpos hlam k).le (blockmk_pos hpos hlam k).le)]
      have hcs : ‖⟪blockOpPk β hlam k z, A (blockOpQk β hlam k x)⟫_ℂ‖ ≤
          ‖blockOpPk β hlam k z‖ * (‖A‖ * ‖blockOpQk β hlam k x‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
      have hP := norm_diagCutoffCLM_le_sqrt_sum (blockI lam k) _ (hPk_bd k) z
      have hQ := norm_diagCutoffCLM_le_sqrt_sum (blockJ lam k) _ (hQk_bd k) x
      calc
        blockMk β hlam k / blockmk β hlam k *
            ‖⟪blockOpPk β hlam k z, A (blockOpQk β hlam k x)⟫_ℂ‖
            ≤ Real.sqrt K * (‖blockOpPk β hlam k z‖ * (‖A‖ * ‖blockOpQk β hlam k x‖)) :=
              mul_le_mul (hM_div_m k) hcs (norm_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt K *
              (Real.sqrt (∑ m ∈ blockI lam k, ‖z m‖ ^ 2) *
                (‖A‖ * Real.sqrt (∑ n ∈ blockJ lam k, ‖x n‖ ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hP
                (mul_le_mul_of_nonneg_left hQ (norm_nonneg A))
                (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        _ = (Real.sqrt K * ‖A‖) *
              (Real.sqrt (∑ m ∈ blockI lam k, ‖z m‖ ^ 2) *
                Real.sqrt (∑ n ∈ blockJ lam k, ‖x n‖ ^ 2)) := by ring
    have hcs_fin : ∑ k ∈ S, Real.sqrt (∑ m ∈ blockI lam k, ‖z m‖ ^ 2) *
          Real.sqrt (∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) ≤
        Real.sqrt (∑ k ∈ S, ∑ m ∈ blockI lam k, ‖z m‖ ^ 2) *
          Real.sqrt (∑ k ∈ S, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans_eq ?_
      congr 2 <;> refine Finset.sum_congr rfl fun k _ ↦
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hz_sqrt : Real.sqrt (∑ k ∈ S, ∑ m ∈ blockI lam k, ‖z m‖ ^ 2) ≤ Real.sqrt 3 * ‖z‖ :=
      (Real.sqrt_le_sqrt (sum_blockI_norm_sq_le hlam S z)).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg z)])
    have hinner : ‖z‖ ^ 2 ≤
        Real.sqrt (3 * K) * ‖A‖ * Real.sqrt (∑ k ∈ S, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) * ‖z‖ := by
      rw [hzz, show ⟪z, z⟫_ℂ = ∑ k ∈ S, ⟪z, blockOpRk β A hlam k x⟫_ℂ from inner_sum _ _ _]
      refine (norm_sum_le _ _).trans (((Finset.sum_le_sum hterm).trans_eq
        (Finset.mul_sum _ _ _).symm).trans ?_)
      exact (mul_le_mul_of_nonneg_left (hcs_fin.trans (mul_le_mul_of_nonneg_right hz_sqrt
        (Real.sqrt_nonneg _))) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).trans_eq
        (by rw [Real.sqrt_mul (by norm_num)]; ring)
    exact le_of_mul_le_mul_right (hinner.trans_eq' (sq ‖z‖)) hz_pos

private lemma exists_blockOp_limit {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) {lam : ℕ} (hlam : 1 < lam)
    {K : ℝ} (hK : ∀ k m n : ℕ, m ∈ blockI lam k → n ∈ blockJ lam k → β m / β n ≤ K) :
    ∃ R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2, ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, blockOpRk β A hlam k x) atTop (𝓝 (R x)) := by
  have hsum_part : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      Summable (fun k : ℕ ↦ ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) := fun x ↦
    summable_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun N ↦ sum_blockJ_norm_sq_le hlam (Finset.range N) x)
  have h_cauchy : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, blockOpRk β A hlam k x) := fun x ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let B : ℝ := Real.sqrt (3 * K) * ‖A‖ + 1
    have hB_pos : 0 < B := by positivity
    let S_all : ℝ := ∑' k : ℕ, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2
    have hnorm_tail : Tendsto (fun N : ℕ ↦
        S_all - ∑ k ∈ Finset.range N, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) atTop (𝓝 (S_all - S_all)) :=
      tendsto_const_nhds.sub (hsum_part x).tendsto_sum_tsum_nat
    rw [sub_self] at hnorm_tail
    obtain ⟨N, hN⟩ := (hnorm_tail.eventually (gt_mem_nhds (by positivity : 0 < (ε / B) ^ 2))).exists
    refine ⟨N, fun M hMN K' hKN ↦ ?_⟩
    wlog hMK : M ≤ K' generalizing M K'
    · rw [dist_comm]; exact this K' hKN M hMN (le_of_not_ge hMK)
    rw [dist_eq_norm, norm_sub_rev, ← Finset.sum_Ico_eq_sub _ hMK]
    have hsum_ico : ∑ k ∈ Finset.Ico M K', ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2 ≤
        S_all - ∑ k ∈ Finset.range N, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2 := by
      have hsub_disj : Disjoint (Finset.range N) (Finset.Ico M K') := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
      have h1 : ∑ k ∈ Finset.range N, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2 +
          ∑ k ∈ Finset.Ico M K', ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2 ≤
          ∑ k ∈ Finset.range K', ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2 := by
        rw [← Finset.sum_union hsub_disj]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
          (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rcases Finset.mem_union.mp hk with hk | hk
        · exact Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (hMN.trans hMK))
        · exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have h2 := (hsum_part x).sum_le_tsum (Finset.range K')
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hsqrt_lt : Real.sqrt (∑ k ∈ Finset.Ico M K', ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) < ε / B := by
      rw [Real.sqrt_lt' (div_pos hε hB_pos)]; exact hsum_ico.trans_lt hN
    calc
      ‖∑ k ∈ Finset.Ico M K', blockOpRk β A hlam k x‖
          ≤ Real.sqrt (3 * K) * ‖A‖ *
              Real.sqrt (∑ k ∈ Finset.Ico M K', ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) :=
            blockOp_sum_norm_le hpos A hlam hK (Finset.Ico M K') x
      _ ≤ B * Real.sqrt (∑ k ∈ Finset.Ico M K', ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.sqrt_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hsqrt_lt hB_pos
      _ = ε := mul_div_cancel₀ ε hB_pos.ne'
  let Rfun : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 := fun x ↦
    (cauchySeq_tendsto_of_complete (h_cauchy x)).choose
  have hRlim : ∀ x, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, blockOpRk β A hlam k x)
      atTop (𝓝 (Rfun x)) :=
    fun x ↦ (cauchySeq_tendsto_of_complete (h_cauchy x)).choose_spec
  refine ⟨LinearMap.mkContinuous
    { toFun := Rfun
      map_add' := fun x y ↦ tendsto_nhds_unique (hRlim (x + y)) (by
        have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, blockOpRk β A hlam k (x + y)) =
            fun N : ℕ ↦ (∑ k ∈ Finset.range N, blockOpRk β A hlam k x) +
              (∑ k ∈ Finset.range N, blockOpRk β A hlam k y) :=
          funext fun N ↦ by simp only [map_add, Finset.sum_add_distrib]
        rw [heq]; exact (hRlim x).add (hRlim y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hRlim (c • x)) (by
        have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, blockOpRk β A hlam k (c • x)) =
            fun N : ℕ ↦ c • ∑ k ∈ Finset.range N, blockOpRk β A hlam k x :=
          funext fun N ↦ by simp only [map_smul, Finset.smul_sum]
        rw [heq]; exact (hRlim x).const_smul c) }
    (Real.sqrt (3 * K) * ‖A‖) fun x ↦ le_of_tendsto (hRlim x).norm (Eventually.of_forall fun N ↦ by
      have hsqrt : Real.sqrt (∑ k ∈ Finset.range N, ∑ n ∈ blockJ lam k, ‖x n‖ ^ 2) ≤ ‖x‖ :=
        (Real.sqrt_le_sqrt (sum_blockJ_norm_sq_le hlam (Finset.range N) x)).trans_eq
          (Real.sqrt_sq (norm_nonneg x))
      exact (blockOp_sum_norm_le hpos A hlam hK (Finset.range N) x).trans
        (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A)))),
    hRlim⟩

private lemma exists_blockR_clm {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) (hSO : IsSlowlyOscillating β)
    (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) {lam : ℕ} (hlam : 1 < lam) :
    ∃ R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ m n k : ℕ, n ∈ blockJ lam k →
        (R (lp.single 2 n 1)) m =
          if m ∈ blockI lam k then
            ((Real.sqrt (β m) / Real.sqrt (β n) : ℝ) : ℂ) * (A (lp.single 2 n 1)) m
          else 0 := by
  obtain ⟨K, _, hratio_bd⟩ := exists_compact_ratio_bound_on_blocks hpos hSO hlam
  obtain ⟨R, hRlim⟩ := exists_blockOp_limit hpos A hlam hratio_bd
  refine ⟨R, fun m n k hn ↦ ?_⟩
  have hRk_zero : ∀ k' : ℕ, k' ≠ k → blockOpRk β A hlam k' (lp.single 2 n 1) = 0 := fun k' hk' ↦ by
    have hn_not : n ∉ blockJ lam k' := Finset.disjoint_left.mp (blockJ_disjoint hlam hk'.symm) hn
    have hQ : blockOpQk β hlam k' (lp.single 2 n 1) = 0 := lp.ext (funext fun j ↦ by
      dsimp only [blockOpQk]; rw [diagCutoffCLM_apply]
      split_ifs with hj
      · by_cases hjn : j = n
        · subst hjn; exact absurd hj hn_not
        · simp [lp.single_apply, hjn]
      · rfl)
    simp [blockOpRk, hQ]
  have hev : ∀ᶠ N in atTop,
      (∑ j ∈ Finset.range N, blockOpRk β A hlam j (lp.single 2 n 1)) =
        blockOpRk β A hlam k (lp.single 2 n 1) := by
    filter_upwards [eventually_ge_atTop (k + 1)] with N hN
    exact Finset.sum_eq_single k (fun j _ hj ↦ hRk_zero j hj)
      (fun hk_mem ↦ absurd (Finset.mem_range.mpr hN) hk_mem)
  have hR_eq : R (lp.single 2 n 1) = blockOpRk β A hlam k (lp.single 2 n 1) :=
    tendsto_nhds_unique (hRlim (lp.single 2 n 1))
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  change (R (lp.single 2 n 1)) m = _
  rw [hR_eq]
  have hQ_eq : blockOpQk β hlam k (lp.single 2 n 1) =
      ((blockmk β hlam k / Real.sqrt (β n) : ℝ) : ℂ) • lp.single 2 n 1 :=
    lp.ext (funext fun j ↦ by
      dsimp only [blockOpQk]
      rw [diagCutoffCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      by_cases hjn : j = n
      · subst hjn; simp [hn]
      · split_ifs <;> simp [hjn])
  dsimp only [blockOpRk, blockOpPk]
  rw [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hQ_eq, map_smul, map_smul, lp.coeFn_smul, lp.coeFn_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, diagCutoffCLM_apply]
  split_ifs with hm
  · have hMk_ne : (blockMk β hlam k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (blockMk_pos hpos hlam k).ne'
    have hmk_ne : (blockmk β hlam k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (blockmk_pos hpos hlam k).ne'
    have hsq_n : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos n)).ne'
    push_cast; field_simp [hMk_ne, hmk_ne, hsq_n]
  · simp

private lemma exists_poly_ratio_bound_of_isSlowlyOscillating {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β) :
    ∃ (K : ℝ) (dpol : ℕ), 0 < K ∧ ∀ m n : ℕ,
      (m ≤ n → β m / β n ≤ K * ((n : ℝ) + 1) ^ dpol) ∧
      (n ≤ m → β m / β n ≤ K * ((m : ℝ) + 1) ^ dpol) := by
  obtain ⟨⟨c₁, hc₁, α, _, hdec_bd⟩, ⟨C₁, hC₁, γ, _, hgro_bd⟩⟩ :=
    isSlowlyOscillating_imp_decay_and_growth hpos hSO
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge α
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge γ
  let c₀ : ℝ := min (β 0) c₁
  let C₀ : ℝ := max (β 0) C₁
  have hc₀_pos : 0 < c₀ := lt_min (hpos 0) hc₁
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hβ_lo : ∀ n : ℕ, c₀ * (((n : ℝ) + 1) ^ k₁)⁻¹ ≤ β n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, zero_add, one_pow, inv_one, mul_one]; exact min_le_left _ _
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hpow_le : (n : ℝ) ^ α ≤ ((n : ℝ) + 1) ^ k₁ := by
        have h1 : (n : ℝ) ^ α ≤ (n : ℝ) ^ k₁ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hk₁
        exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) k₁)
      have hinv : (((n : ℝ) + 1) ^ k₁)⁻¹ ≤ (n : ℝ) ^ (-α) := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α) hpow_le
      exact (mul_le_mul_of_nonneg_left hinv hc₀_pos.le).trans
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by positivity) _)).trans
          (hdec_bd n hn1))
  have hβ_hi : ∀ m : ℕ, β m ≤ C₀ * ((m : ℝ) + 1) ^ k₂ := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.cast_zero, zero_add, one_pow, mul_one]; exact le_max_left _ _
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hpow_le : (m : ℝ) ^ γ ≤ ((m : ℝ) + 1) ^ k₂ := by
        have h1 : (m : ℝ) ^ γ ≤ (m : ℝ) ^ k₂ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) hk₂
        exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) k₂)
      exact (hgro_bd m hm1).trans
        (mul_le_mul (le_max_right _ _) hpow_le (Real.rpow_nonneg (by positivity) _) hC₀_pos.le)
  have hratio_le : ∀ m n : ℕ, β m / β n ≤ (C₀ / c₀) * ((m : ℝ) + 1) ^ k₂ * ((n : ℝ) + 1) ^ k₁ :=
    fun m n ↦ by
      have h1 : (β n)⁻¹ ≤ c₀⁻¹ * ((n : ℝ) + 1) ^ k₁ := by
        have hinv := inv_anti₀ (mul_pos hc₀_pos (inv_pos.mpr (by positivity))) (hβ_lo n)
        rwa [mul_inv, inv_inv] at hinv
      calc
        β m / β n = β m * (β n)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (C₀ * ((m : ℝ) + 1) ^ k₂) * (c₀⁻¹ * ((n : ℝ) + 1) ^ k₁) :=
            mul_le_mul (hβ_hi m) h1 (inv_nonneg.mpr (hpos n).le) (by positivity)
        _ = (C₀ / c₀) * ((m : ℝ) + 1) ^ k₂ * ((n : ℝ) + 1) ^ k₁ := by ring
  refine ⟨C₀ / c₀, k₁ + k₂, div_pos hC₀_pos hc₀_pos, fun m n ↦ ⟨fun hmn ↦ ?_, fun hnm ↦ ?_⟩⟩
  · have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    calc
      β m / β n ≤ (C₀ / c₀) * ((m : ℝ) + 1) ^ k₂ * ((n : ℝ) + 1) ^ k₁ := hratio_le m n
      _ ≤ (C₀ / c₀) * ((n : ℝ) + 1) ^ k₂ * ((n : ℝ) + 1) ^ k₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hm_le k₂) (div_pos hC₀_pos hc₀_pos).le)
            (by positivity)
      _ = (C₀ / c₀) * ((n : ℝ) + 1) ^ (k₁ + k₂) := by rw [pow_add]; ring
  · have hn_le : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
    calc
      β m / β n ≤ (C₀ / c₀) * ((m : ℝ) + 1) ^ k₂ * ((n : ℝ) + 1) ^ k₁ := hratio_le m n
      _ ≤ (C₀ / c₀) * ((m : ℝ) + 1) ^ k₂ * ((m : ℝ) + 1) ^ k₁ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn_le k₁) (by positivity)
      _ = (C₀ / c₀) * ((m : ℝ) + 1) ^ (k₁ + k₂) := by rw [pow_add]; ring

private lemma exists_remainder_hs_clm {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β) (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    (R : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    {lam : ℕ} {c b : ℝ} (hlam : 1 < lam) (hc : 0 < c) (hb : 0 < b)
    (hdecay : ∀ m n : ℕ,
      (lam * m ≤ n → ‖(A (lp.single 2 n 1)) m‖ ≤ c * Real.exp (-b * (n : ℝ))) ∧
      (lam * n ≤ m → ‖(A (lp.single 2 n 1)) m‖ ≤ c * Real.exp (-b * (m : ℝ))))
    (hR : ∀ m n k : ℕ, n ∈ blockJ lam k →
      (R (lp.single 2 n 1)) m =
        if m ∈ blockI lam k then
          ((Real.sqrt (β m) / Real.sqrt (β n) : ℝ) : ℂ) * (A (lp.single 2 n 1)) m
        else 0) :
    ∃ E : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ m n : ℕ, (E (lp.single 2 n 1)) m =
        ((Real.sqrt (β m) / Real.sqrt (β n) : ℝ) : ℂ) * (A (lp.single 2 n 1)) m -
          (R (lp.single 2 n 1)) m := by
  obtain ⟨K, dpol, hK_pos, hrat⟩ := exists_poly_ratio_bound_of_isSlowlyOscillating hpos hSO
  let Emat : ℕ → ℕ → ℂ := fun m n ↦
    ((Real.sqrt (β m) / Real.sqrt (β n) : ℝ) : ℂ) * (A (lp.single 2 n 1)) m -
      (R (lp.single 2 n 1)) m
  let U₁ : ℕ → ℕ → ℝ := fun m n ↦
    if lam * m ≤ n then K * ((n : ℝ) + 1) ^ dpol * c ^ 2 * Real.exp (-2 * b * (n : ℝ)) else 0
  let U₂ : ℕ → ℕ → ℝ := fun m n ↦
    if lam * n ≤ m then K * ((m : ℝ) + 1) ^ dpol * c ^ 2 * Real.exp (-2 * b * (m : ℝ)) else 0
  have hE_le : ∀ m n : ℕ, ‖Emat m n‖ ^ 2 ≤ U₁ m n + U₂ m n := fun m n ↦ by
    obtain ⟨k, hk⟩ := exists_mem_blockJ hlam n
    by_cases hm : m ∈ blockI lam k
    · have h0 : Emat m n = 0 := by
        dsimp only [Emat]; simp only [hR m n k hk, hm, ↓reduceIte, sub_self]
      rw [h0, norm_zero, sq, mul_zero]
      exact add_nonneg (by dsimp [U₁]; split_ifs <;> positivity)
        (by dsimp [U₂]; split_ifs <;> positivity)
    · have hnorm_sq : ‖Emat m n‖ ^ 2 = (β m / β n) * ‖(A (lp.single 2 n 1)) m‖ ^ 2 := by
        have hE_eq : Emat m n =
            ((Real.sqrt (β m) / Real.sqrt (β n) : ℝ) : ℂ) * (A (lp.single 2 n 1)) m := by
          dsimp only [Emat]; simp only [hR m n k hk, hm, ↓reduceIte, sub_zero]
        rw [hE_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow,
          div_pow, Real.sq_sqrt (hpos m).le, Real.sq_sqrt (hpos n).le]
      rcases off_block_implies_lam_mul_le hlam hk hm with ⟨hmn, _⟩ | ⟨hnm, _⟩
      · have hA_bd : ‖(A (lp.single 2 n 1)) m‖ ^ 2 ≤ c ^ 2 * Real.exp (-2 * b * (n : ℝ)) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) ((hdecay m n).1 hmn) 2
          rwa [mul_pow, ← Real.exp_nat_mul,
            show (2 : ℕ) * (-b * (n : ℝ)) = -2 * b * (n : ℝ) by push_cast; ring] at h1
        have hU₁ : ‖Emat m n‖ ^ 2 ≤ U₁ m n := by
          rw [hnorm_sq]; dsimp only [U₁]; simp only [hmn, ↓reduceIte]
          exact (mul_le_mul ((hrat m n).1 (by nlinarith)) hA_bd (sq_nonneg _)
            (by positivity)).trans_eq (by ring)
        exact hU₁.trans (le_add_of_nonneg_right (by dsimp [U₂]; split_ifs <;> positivity))
      · have hA_bd : ‖(A (lp.single 2 n 1)) m‖ ^ 2 ≤ c ^ 2 * Real.exp (-2 * b * (m : ℝ)) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) ((hdecay m n).2 hnm) 2
          rwa [mul_pow, ← Real.exp_nat_mul,
            show (2 : ℕ) * (-b * (m : ℝ)) = -2 * b * (m : ℝ) by push_cast; ring] at h1
        have hU₂ : ‖Emat m n‖ ^ 2 ≤ U₂ m n := by
          rw [hnorm_sq]; dsimp only [U₂]; simp only [hnm, ↓reduceIte]
          exact (mul_le_mul ((hrat m n).2 (by nlinarith)) hA_bd (sq_nonneg _)
            (by positivity)).trans_eq (by ring)
        exact hU₂.trans (le_add_of_nonneg_left (by dsimp [U₁]; split_ifs <;> positivity))
  have hsum_U₁_col : ∀ n : ℕ, Summable (fun m : ℕ ↦ U₁ m n) := fun n ↦
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm; simp [U₁, show ¬ lam * m ≤ n by nlinarith]
  have hsum_U₂_all : Summable (fun m : ℕ ↦ K * ((m : ℝ) + 1) ^ dpol * c ^ 2 *
      Real.exp (-2 * b * (m : ℝ))) :=
    ((summable_succ_pow_mul_exp_neg (by linarith : 0 < 2 * b) dpol).mul_left (K * c ^ 2)).congr
      fun _ ↦ by ring_nf
  have hsum_U₂_col : ∀ n : ℕ, Summable (fun m : ℕ ↦ U₂ m n) := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [U₂]; split_ifs <;> positivity)
      (fun m ↦ by dsimp [U₂]; split_ifs <;> [exact le_rfl; positivity]) hsum_U₂_all
  have hcol : ∀ n : ℕ, Memℓp (fun m : ℕ ↦ Emat m n) 2 := fun n ↦ by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ hE_le m n)
      ((hsum_U₁_col n).add (hsum_U₂_col n))
  have hsum_U₁_tsum : Summable (fun n : ℕ ↦ ∑' m : ℕ, U₁ m n) := by
    have hdom : Summable (fun n : ℕ ↦ K * c ^ 2 * ((n : ℝ) + 1) ^ (dpol + 1) *
        Real.exp (-2 * b * (n : ℝ))) :=
      ((summable_succ_pow_mul_exp_neg (by linarith : 0 < 2 * b) (dpol + 1)).mul_left
        (K * c ^ 2)).congr fun _ ↦ by ring_nf
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by
        dsimp [U₁]; split_ifs <;> positivity) (fun n ↦ ?_) hdom
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm; simp [U₁, show ¬ lam * m ≤ n by nlinarith]]
    calc
      ∑ m ∈ Finset.range (n + 1), U₁ m n
          ≤ ∑ _m ∈ Finset.range (n + 1),
              K * ((n : ℝ) + 1) ^ dpol * c ^ 2 * Real.exp (-2 * b * (n : ℝ)) :=
            Finset.sum_le_sum fun _ _ ↦ by dsimp [U₁]; split_ifs <;> [exact le_rfl; positivity]
      _ = K * c ^ 2 * ((n : ℝ) + 1) ^ (dpol + 1) * Real.exp (-2 * b * (n : ℝ)) := by
          simp [Nat.cast_add, Nat.cast_one, pow_succ']; ring
  have hsum_U₂_m : Summable (fun m : ℕ ↦ K * ((m : ℝ) + 1) ^ dpol * c ^ 2 *
      Real.exp (-b * (m : ℝ))) :=
    ((summable_succ_pow_mul_exp_neg hb dpol).mul_left (K * c ^ 2)).congr fun _ ↦ by ring_nf
  let C₂ : ℝ := ∑' m : ℕ, K * ((m : ℝ) + 1) ^ dpol * c ^ 2 * Real.exp (-b * (m : ℝ))
  have hsum_U₂_tsum : Summable (fun n : ℕ ↦ ∑' m : ℕ, U₂ m n) := by
    have hdom : Summable (fun n : ℕ ↦ C₂ * Real.exp (-b * (n : ℝ))) :=
      ((summable_succ_pow_mul_exp_neg hb 0).mul_left C₂).congr fun _ ↦ by simp
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by
        dsimp [U₂]; split_ifs <;> positivity) (fun n ↦ ?_) hdom
    have hpt : ∀ m : ℕ, U₂ m n ≤
        (K * ((m : ℝ) + 1) ^ dpol * c ^ 2 * Real.exp (-b * (m : ℝ))) *
          Real.exp (-b * (n : ℝ)) := fun m ↦ by
      dsimp [U₂]; split_ifs with hnm
      · have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by nlinarith : n ≤ m)
        have hexp_le : Real.exp (-2 * b * (m : ℝ)) ≤
            Real.exp (-b * (m : ℝ)) * Real.exp (-b * (n : ℝ)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)
      · positivity
    exact ((hsum_U₂_col n).tsum_le_tsum hpt (hsum_U₂_m.mul_right _)).trans_eq tsum_mul_right
  have hsum_E : Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖Emat m n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ by
        have hE_sum : Summable (fun m : ℕ ↦ ‖Emat m n‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ hE_le m n)
            ((hsum_U₁_col n).add (hsum_U₂_col n))
        exact (hE_sum.tsum_le_tsum (fun m ↦ hE_le m n)
          ((hsum_U₁_col n).add (hsum_U₂_col n))).trans_eq
          ((hsum_U₁_col n).tsum_add (hsum_U₂_col n)))
      (hsum_U₁_tsum.add hsum_U₂_tsum)
  exact ⟨hilbertSchmidtMatrixOp Emat hcol hsum_E,
    fun m n ↦ hilbertSchmidtMatrixOp_single_apply Emat hcol hsum_E m n⟩

/-- Dyadic-block Schur and Hilbert–Schmidt diagonal similarity: for any positive slowly oscillating
sequence `β : ℕ → ℝ` and any bounded linear operator `A : lp (fun _ ↦ ℂ) 2 →L[ℂ] lp (fun _ ↦ ℂ) 2`
whose matrix entries `(A (lp.single 2 n 1)) m` satisfy off-diagonal exponential decay (`lam * m ≤ n`
and `lam * n ≤ m` for some `1 < lam`, `c > 0`, `b > 0`), there exists a bounded linear operator
`Atilde` on `lp (fun _ ↦ ℂ) 2` with matrix entries `(Atilde (lp.single 2 n 1)) m = ((Real.sqrt (β m)
/ Real.sqrt (β n) : ℝ) : ℂ) * (A (lp.single 2 n 1)) m`. -/
theorem exists_weighted_schur_clm_of_offdiag_decay {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    (hSO : IsSlowlyOscillating β)
    (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
    (hdecay : ∃ (lam : ℕ) (c b : ℝ), 1 < lam ∧ 0 < c ∧ 0 < b ∧ ∀ m n : ℕ,
      (lam * m ≤ n → ‖(A (lp.single 2 n 1)) m‖ ≤ c * Real.exp (-b * (n : ℝ))) ∧
      (lam * n ≤ m → ‖(A (lp.single 2 n 1)) m‖ ≤ c * Real.exp (-b * (m : ℝ)))) :
    ∃ Atilde : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ m n : ℕ, (Atilde (lp.single 2 n 1)) m =
        ((Real.sqrt (β m) / Real.sqrt (β n) : ℝ) : ℂ) * (A (lp.single 2 n 1)) m := by
  obtain ⟨lam, c, b, hlam, hc, hb, hdec⟩ := hdecay
  obtain ⟨R, hR⟩ := exists_blockR_clm hpos hSO A hlam
  obtain ⟨E, hE⟩ := exists_remainder_hs_clm hpos hSO A R hlam hc hb hdec hR
  refine ⟨R + E, fun m n ↦ ?_⟩
  change (R (lp.single 2 n 1)) m + (E (lp.single 2 n 1)) m = _
  rw [hE m n]; ring

/-- Sufficiency of slow oscillation for overconvergent symbols: if `β` is a slowly oscillating disc
weight and `φ : ℂ → ℂ` is a holomorphic disc self-map (`IsDiscSelfMap φ`) extending holomorphically
to an open neighborhood `Ω ⊇ Metric.closedBall (0 : ℂ) 1`, then `MapsToWeightedHardy β φ` holds. -/
theorem mapsToWeightedHardy_of_isSlowlyOscillating_of_analytic_closedBall
    {β : ℕ → ℝ} [IsDiscWeight β] (hβ : IsSlowlyOscillating β)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Ω) (hφ_hol : DifferentiableOn ℂ φ Ω) :
    MapsToWeightedHardy β φ := by
  let hmap₁ := WeightedHardySpace.mapsToWeightedHardy_const_one hφ
  let C₁ := WeightedHardySpace.compositionCLM (fun _ : ℕ ↦ (1 : ℝ)) hφ hmap₁
  let b₁ := WeightedHardySpace.hilbertBasis (fun _ : ℕ ↦ (1 : ℝ))
  let A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := b₁.reprConjCLM C₁
  let a : ℕ → ℕ → ℂ := fun m n ↦ iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ)
  have hA_entry : ∀ m n : ℕ, (A (lp.single 2 n 1)) m = a m n := fun m n ↦ by
    rw [HilbertBasis.reprConjCLM_single_apply,
      WeightedHardySpace.inner_hilbertBasis_compositionCLM _ hφ hmap₁ m n]
    simp [a]
  obtain ⟨b, lam, hb_pos, hlam_gt1, hdec⟩ :=
    exists_exp_decay_taylorCoeff_pow_of_analytic_closedBall hΩ_open hΩ_sub hφ_hol hφ
  obtain ⟨Atilde, hAtilde⟩ := exists_weighted_schur_clm_of_offdiag_decay IsDiscWeight.pos hβ A
    ⟨lam, 1, b, hlam_gt1, zero_lt_one, hb_pos, fun m n ↦ by
      rw [hA_entry m n, one_mul, one_mul]; exact hdec m n⟩
  let bβ := WeightedHardySpace.hilbertBasis β
  let T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
    bβ.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L Atilde ∘L
      bβ.repr.toLinearIsometry.toContinuousLinearMap
  have hT_coeff : ∀ n m : ℕ, (T (WeightedHardySpace.monomial β n)).coeff m = a m n := fun n m ↦ by
    have hsqn : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
    have hsqm : (Real.sqrt (β m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos m)).ne'
    have hmon : WeightedHardySpace.monomial β n = (Real.sqrt (β n) : ℂ) • bβ n := by
      rw [WeightedHardySpace.hilbertBasis_apply, smul_smul, mul_inv_cancel₀ hsqn, one_smul]
    change (bβ.repr.symm (Atilde (bβ.repr (WeightedHardySpace.monomial β n)))).coeff m = a m n
    rw [hmon, map_smul, bβ.repr_self, map_smul, map_smul, WeightedHardySpace.coeff_smul,
      WeightedHardySpace.hilbertBasis_repr, WeightedHardySpace.coeff_weightedEll2Iso_symm,
      hAtilde m n, hA_entry m n, Complex.ofReal_div]
    field_simp [hsqn, hsqm]
  have hT_mono : ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      T (WeightedHardySpace.monomial β n) z = (φ z) ^ n := fun n z hz ↦ by
    have hφn : DifferentiableOn ℂ (fun w : ℂ ↦ (φ w) ^ n) (Metric.ball (0 : ℂ) 1) := hφ.1.pow n
    rw [(T (WeightedHardySpace.monomial β n)).apply_of_mem hz,
      ← Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) hz hφn]
    exact tsum_congr fun m ↦ by
      rw [hT_coeff n m]; dsimp [a]; rw [div_eq_inv_mul, sub_zero, mul_comm]
  intro f
  refine ⟨T f, fun z hz ↦ ?_⟩
  have hs1 := ((WeightedHardySpace.evalCLM β hz).comp T).hasSum
    (WeightedHardySpace.hasSum_coeff_smul_monomial f)
  have hs2 := f.hasSum_coeff_mul_pow (hφ.2 hz)
  simpa only [ContinuousLinearMap.comp_apply, WeightedHardySpace.evalCLM_apply,
    Function.comp_apply] using
    hs1.unique (hs2.congr_fun fun n ↦ by
      change (WeightedHardySpace.evalCLM β hz) (T (f.coeff n • WeightedHardySpace.monomial β n)) =
        f.coeff n * (φ z) ^ n
      rw [map_smul, map_smul, WeightedHardySpace.evalCLM_apply, hT_mono n hz, smul_eq_mul])

/-- Positive-sequence variant of `mapsToWeightedHardy_of_isSlowlyOscillating_of_analytic_closedBall`
constructing `@IsDiscWeight β` automatically via `hβ.isDiscWeight hpos`. -/
theorem mapsToWeightedHardy_of_pos_of_isSlowlyOscillating_of_analytic_closedBall
    {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n) (hβ : IsSlowlyOscillating β)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Ω) (hφ_hol : DifferentiableOn ℂ φ Ω) :
    @MapsToWeightedHardy β (hβ.isDiscWeight hpos) φ :=
  let hdisc := hβ.isDiscWeight hpos
  @mapsToWeightedHardy_of_isSlowlyOscillating_of_analytic_closedBall β hdisc hβ φ hφ Ω
    hΩ_open hΩ_sub hφ_hol

/-- Sufficiency of slow oscillation for disc automorphisms: for any slowly oscillating
disc weight `β`, every Möbius automorphism `discAutMap a` (`a ∈ Metric.ball (0 : ℂ) 1`) induces a
bounded composition operator on `WeightedHardySpace β`. -/
theorem mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : IsSlowlyOscillating β) {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    MapsToWeightedHardy β (discAutMap a) := by
  have han : AnalyticOnNhd ℂ (discAutMap a) (Metric.closedBall (0 : ℂ) 1) :=
    analyticOnNhd_discAutMap_closedBall (mem_ball_zero_iff.mp ha)
  exact mapsToWeightedHardy_of_isSlowlyOscillating_of_analytic_closedBall hβ
    (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha))
    (isOpen_analyticAt ℂ (discAutMap a)) han
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt

/-- Positive-sequence variant of `mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating`. -/
theorem mapsToWeightedHardy_discAutMap_of_pos_of_isSlowlyOscillating {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < β n) (hβ : IsSlowlyOscillating β)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    @MapsToWeightedHardy β (hβ.isDiscWeight hpos) (discAutMap a) :=
  let hdisc := hβ.isDiscWeight hpos
  @mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating β hdisc hβ a ha

/-! ### Section 2: Classical Applications and Separating Remarks -/

/-- The Dirichlet weight `dirichletWeight n = n + 1` is slowly oscillating. -/
theorem isSlowlyOscillating_dirichletWeight : IsSlowlyOscillating dirichletWeight := by
  refine ⟨1 / 3, 3, by norm_num, by norm_num, by norm_num, fun m n hlo hhi ↦ ?_⟩
  rw [dirichletWeight_apply, dirichletWeight_apply]
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩ <;>
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

/-- Every Möbius automorphism of `Metric.ball (0 : ℂ) 1` induces a bounded composition operator on
the Dirichlet space `WeightedHardySpace dirichletWeight`. -/
theorem forall_mapsToWeightedHardy_dirichletWeight_discAutMap :
    ∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy dirichletWeight (discAutMap a) := fun _ ha ↦
  mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating isSlowlyOscillating_dirichletWeight ha

/-- The Bergman weight `bergmanWeight n = 1 / (n + 1)` is slowly oscillating. -/
theorem isSlowlyOscillating_bergmanWeight : IsSlowlyOscillating bergmanWeight := by
  have heq : bergmanWeight = fun n : ℕ ↦ (dirichletWeight n)⁻¹ := funext fun n ↦ by
    rw [bergmanWeight_apply, dirichletWeight_apply, one_div]
  rw [heq]; exact isSlowlyOscillating_dirichletWeight.inv

/-- Every Möbius automorphism of `Metric.ball (0 : ℂ) 1` induces a bounded composition operator on
the Bergman space `WeightedHardySpace bergmanWeight`. -/
theorem forall_mapsToWeightedHardy_bergmanWeight_discAutMap :
    ∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy bergmanWeight (discAutMap a) := fun _ ha ↦
  mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating isSlowlyOscillating_bergmanWeight ha

/-- Subpolynomial antitone weight sequence `n ↦ exp (-c * (log (n + 1)) ^ 2)` (`c > 0`):
every origin-fixing disc self-map induces a bounded
composition operator on `H²(β)`, yet no nonzero Möbius automorphism does. -/
def logSqDecayWeight (c : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-c * (Real.log ((n : ℝ) + 1)) ^ 2)

theorem logSqDecayWeight_def (c : ℝ) (n : ℕ) :
    logSqDecayWeight c n = Real.exp (-c * (Real.log ((n : ℝ) + 1)) ^ 2) := rfl

@[simp, grind =] theorem logSqDecayWeight_apply (c : ℝ) (n : ℕ) :
    logSqDecayWeight c n = Real.exp (-c * (Real.log ((n : ℝ) + 1)) ^ 2) := rfl

theorem logSqDecayWeight_zero (c : ℝ) : logSqDecayWeight c 0 = 1 := by
  simp [logSqDecayWeight]

theorem logSqDecayWeight_pos (c : ℝ) (n : ℕ) : 0 < logSqDecayWeight c n := Real.exp_pos _

/-- For `c ≥ 0`, `logSqDecayWeight c` is antitone. -/
theorem antitone_logSqDecayWeight {c : ℝ} (hc : 0 ≤ c) : Antitone (logSqDecayWeight c) := by
  intro m n hmn
  rw [logSqDecayWeight_apply, logSqDecayWeight_apply, Real.exp_le_exp]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsq : (Real.log ((m : ℝ) + 1)) ^ 2 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hm1)
      (Real.log_le_log (by linarith) (by exact_mod_cast Nat.succ_le_succ hmn)) 2
  nlinarith

/-- For `c ≥ 0`, `logSqDecayWeight c` is a positive disc weight. -/
theorem isDiscWeight_logSqDecayWeight {c : ℝ} (hc : 0 ≤ c) : IsDiscWeight (logSqDecayWeight c) := by
  rw [Complex.isDiscWeight_iff_eventually_pow_le]
  refine ⟨logSqDecayWeight_pos c, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega)]; exact (logSqDecayWeight_pos c n).le
  · let δ : ℝ := -Real.log r
    have hδ : 0 < δ := neg_pos.mpr (Real.log_neg hr0 hr.2)
    have hr_eq : r = Real.exp (-δ) := by rw [neg_neg, Real.exp_log hr0]
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil ((32 * (c + 1) / δ) ^ 2)))] with n hn
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_eq : Real.log ((n : ℝ) + 1) =
        4 * Real.log (Real.sqrt (Real.sqrt ((n : ℝ) + 1))) := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx_pos.le]; ring
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := by
      rw [hlog_eq]
      have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos))
      linarith
    have hsq_le : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ 16 * Real.sqrt ((n : ℝ) + 1) :=
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring)
    have hsqrt_n : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      calc
        Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (4 * (n : ℝ)) :=
          Real.sqrt_le_sqrt
            (by have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1; linarith)
        _ = 2 * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]
    have hbound : 32 * (c + 1) / δ ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 * (c + 1) / δ)]
      exact Real.sqrt_le_sqrt
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn))
    have hδ_mul : 32 * (c + 1) * Real.sqrt (n : ℝ) ≤ δ * (n : ℝ) := by
      have h1 : 32 * (c + 1) ≤ δ * Real.sqrt (n : ℝ) :=
        by linarith [(div_le_iff₀ hδ).mp hbound]
      exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq
        (by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le])
    have hexp_le : c * (Real.log ((n : ℝ) + 1)) ^ 2 ≤ δ * (n : ℝ) :=
      (mul_le_mul (by linarith) (hsq_le.trans (by linarith)) (sq_nonneg _) (by positivity)).trans
        ((by ring : (c + 1) * (16 * (2 * Real.sqrt (n : ℝ))) =
          32 * (c + 1) * Real.sqrt (n : ℝ)) ▸ hδ_mul)
    calc
      r ^ n = Real.exp (-δ * (n : ℝ)) := by rw [hr_eq, ← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-c * (Real.log ((n : ℝ) + 1)) ^ 2) := Real.exp_le_exp.mpr (by linarith)
      _ = logSqDecayWeight c n := (logSqDecayWeight_apply c n).symm

/-- For `c > 0`, `logSqDecayWeight c` does not have polynomial decay. -/
theorem not_hasPolynomialDecay_logSqDecayWeight {c : ℝ} (hc : 0 < c) :
    ¬ HasPolynomialDecay (logSqDecayWeight c) := by
  rintro ⟨c₀, hc₀, α, _, hdecay⟩
  let T : ℝ := max 1 (α / c + |Real.log c₀| / c + 1)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (Real.exp T)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) :=
      (Real.one_le_exp (zero_le_one.trans (le_max_left 1 _))).trans_lt hn_gt
    exact_mod_cast this.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hL_gt : T < Real.log (n : ℝ) := by
    rw [← Real.log_exp T]; exact Real.log_lt_log (Real.exp_pos T) hn_gt
  have hL_pos : 0 < Real.log (n : ℝ) := (zero_lt_one.trans_le (le_max_left 1 _)).trans hL_gt
  have hstep := hdecay n hn1
  rw [logSqDecayWeight_apply] at hstep
  have hle_exp : Real.exp (-c * (Real.log ((n : ℝ) + 1)) ^ 2) ≤
      Real.exp (-c * (Real.log (n : ℝ)) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hn_pos (by linarith)
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log ((n : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hL_pos.le hlog_mono 2
    nlinarith
  have hc₀_exp : Real.exp (Real.log c₀ - α * Real.log (n : ℝ)) ≤
      Real.exp (-c * (Real.log (n : ℝ)) ^ 2) := by
    have h1 : c₀ * (n : ℝ) ^ (-α) = Real.exp (Real.log c₀ - α * Real.log (n : ℝ)) := by
      calc
        c₀ * (n : ℝ) ^ (-α) = Real.exp (Real.log c₀) * Real.exp (Real.log (n : ℝ) * -α) := by
          rw [Real.exp_log hc₀, Real.rpow_def_of_pos hn_pos]
        _ = Real.exp (Real.log c₀ - α * Real.log (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
    exact h1 ▸ hstep.trans hle_exp
  have hquad : c * (Real.log (n : ℝ)) ^ 2 ≤ α * Real.log (n : ℝ) - Real.log c₀ := by
    linarith [Real.exp_le_exp.mp hc₀_exp]
  have hcL : α + |Real.log c₀| + c < c * Real.log (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hL_gt) hc
    have heq : c * (α / c + |Real.log c₀| / c + 1) = α + |Real.log c₀| + c := by field_simp [hc.ne']
    linarith
  have hL_ge1 : 1 ≤ Real.log (n : ℝ) := (le_max_left 1 _).trans hL_gt.le
  have h1 : (α + |Real.log c₀| + c) * Real.log (n : ℝ) < c * (Real.log (n : ℝ)) ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hcL hL_pos]
  rw [add_mul, add_mul] at h1
  have h3 : |Real.log c₀| ≤ |Real.log c₀| * Real.log (n : ℝ) :=
    le_mul_of_one_le_right (abs_nonneg _) hL_ge1
  have hcL_pos : 0 < c * Real.log (n : ℝ) := mul_pos hc hL_pos
  linarith [neg_le_abs (Real.log c₀)]

/-- Subpolynomial separation witness: for every `c > 0`, `logSqDecayWeight c` is an
antitone disc weight for which every origin-fixing holomorphic disc self-map induces a bounded
composition operator on `WeightedHardySpace (logSqDecayWeight c)`, yet NO nonzero Möbius disc
automorphism `discAutMap a` (`a ∈ Metric.ball (0 : ℂ) 1`, `a ≠ 0`) does. -/
theorem logSqDecayWeight_separates {c : ℝ} (hc : 0 < c) :
    let hdisc := isDiscWeight_logSqDecayWeight hc.le
    Antitone (logSqDecayWeight c) ∧
      (∀ φ : ℂ → ℂ, IsDiscSelfMap φ → φ 0 = 0 →
        @MapsToWeightedHardy (logSqDecayWeight c) hdisc φ) ∧
      ¬ HasPolynomialDecay (logSqDecayWeight c) ∧
      ∀ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 →
        ¬ @MapsToWeightedHardy (logSqDecayWeight c) hdisc (discAutMap a) := by
  intro hdisc
  refine ⟨antitone_logSqDecayWeight hc.le,
    fun φ hφ hφ0 ↦ @WeightedHardySpace.mapsToWeightedHardy_of_antitone_of_map_zero
      (logSqDecayWeight c) hdisc (antitone_logSqDecayWeight hc.le) φ hφ hφ0,
    not_hasPolynomialDecay_logSqDecayWeight hc, fun a ha_ball ha_ne hmap ↦ ?_⟩
  exact not_hasPolynomialDecay_logSqDecayWeight hc
    (@hasPolynomialDecay_of_mapsToWeightedHardy_discAutMap (logSqDecayWeight c) hdisc a ha_ball
      ha_ne hmap)

/-- Separation witness: `factorialStepWeight 1` is an antitone
disc weight with polynomial decay (so every origin-fixing symbol induces a bounded composition
operator on `WeightedHardySpace (factorialStepWeight 1)`), yet it is not slowly oscillating. -/
theorem factorialStepWeight_one_originFixing_not_isSlowlyOscillating :
    let hdisc := (factorialStepWeight_separates zero_lt_one).1
    Antitone (factorialStepWeight 1) ∧
      HasPolynomialDecay (factorialStepWeight 1) ∧
      (∀ φ : ℂ → ℂ, IsDiscSelfMap φ → φ 0 = 0 →
        @MapsToWeightedHardy (factorialStepWeight 1) hdisc φ) ∧
      ¬ IsSlowlyOscillating (factorialStepWeight 1) := by
  intro hdisc
  obtain ⟨_, hant, _, _, hdec, hnotSO⟩ := factorialStepWeight_separates zero_lt_one
  exact ⟨hant, hdec,
    fun φ hφ hφ0 ↦ @WeightedHardySpace.mapsToWeightedHardy_of_antitone_of_map_zero
      (factorialStepWeight 1) hdisc hant φ hφ hφ0, hnotSO⟩

end Papers.arxiv_2312_03482
