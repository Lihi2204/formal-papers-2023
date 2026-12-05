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

public import Papers.arxiv_2312_03482.AutomorphismNecessity

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Analytic Power Tail Decay and Infinite Blaschke Product Convergence

This module formalizes Lemma 5.2, circle Parseval and Taylor-coefficient
identities, slowly oscillating index-selection lemmas, and infinite Blaschke product convergence
on the unit disc from Section 5 of Pascal Lefèvre, Daniel Li, Hervé
Queffélec, and Luis Rodríguez-Piazza, *Characterization of weighted Hardy spaces on which all
composition operators are bounded* (`arXiv:2312.03482`).

## Main declarations

- `exists_tsum_tail_taylorCoeff_pow_sq_le`,
  `exists_tsum_tail_iteratedDeriv_pow_sq_le`: Lemma 5.2,
  uniform tail $\ell^2$-decay $\sum_{j = N p}^\infty |\widehat{u^p}(j)|^2 \le \varepsilon$ for
  $p \ge 1$ when $u$ is analytic on a neighborhood of $\overline{\mathbb{D}}$.
- `tsum_norm_sq_taylorCoeffAtZero_eq_circleAverage`,
  `tsum_norm_sq_taylorCoeffAtZero_eq_one_of_norm_sphere`,
  `circleAverage_norm_sq_eq_tsum_of_ball`,
  `finset_sum_norm_sq_taylorCoeffAtZero_le_of_circleAverage_le`: circle Parseval
  and concentric Hardy-norm coefficient identities.
- `isSlowlyOscillating_of_forall_mapsToWeightedHardy_of_nonconstant`,
  `exists_large_ratio_indices_of_not_isEssentiallyDecreasing`: necessity of slow
  oscillation and unbounded-ratio index selection for non-essentially-decreasing weights.
- `blaschkeTerm`, `blaschkeDenomSet`,
  `norm_blaschkeTerm_pow_sub_linear_le`,
  `differentiableOn_tprod_blaschke_tail`,
  `isNonconstantDiscSymbol_tprod_blaschke`: convergence, holomorphy, Taylor
  approximation, and nonconstancy of infinite Blaschke products $\prod_{k=0}^\infty
  T_{a_k}(z^{n_k})$.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{crucial lemma}` (Lemma 5.2, lines 1912–1929):
  `exists_tsum_tail_taylorCoeff_pow_sq_le`,
  `exists_tsum_tail_iteratedDeriv_pow_sq_le`.
- `\label{example without ED}` (Theorem 5.1 preliminaries, lines 1886–1985):
  `exists_large_ratio_indices_of_not_isEssentiallyDecreasing`,
  `blaschkeTerm`, `norm_blaschkeTerm_pow_sub_linear_le`,
  `isNonconstantDiscSymbol_tprod_blaschke`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

/-! ### Section 1: Tail Square-Summability for Analytic Powers -/

/-- An open neighborhood of the closed unit disc contains a closed disc of radius `R > 1`. -/
theorem exists_closedBall_gt_one_subset_open {Ω : Set ℂ} (hΩ : IsOpen Ω)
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

private lemma norm_taylorCoeffAtZero_le_of_sphere_bound {f : ℂ → ℂ} {r K : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r))
    (hsp : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖f ζ‖ ≤ K) (m : ℕ) :
    ‖taylorCoeffAtZero f m‖ ≤ K / r ^ m := by
  rw [taylorCoeffAtZero_def, norm_div, Complex.norm_natCast]
  have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r) :=
    (hdiff.mono closure_ball_subset_closedBall).diffContOnCl
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr hd hsp
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hm_pos]
  exact hcauchy.trans_eq (by ring)

private lemma summable_norm_sq_taylorCoeffAtZero_of_closedBall {f : ℂ → ℂ} {R K : ℝ}
    (hR : 1 < R) (hdiff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R))
    (hsp : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖f ζ‖ ≤ K) :
    Summable (fun m : ℕ ↦ ‖taylorCoeffAtZero f m‖ ^ 2) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hinv_lt : (R⁻¹) ^ 2 < 1 := by
    have h1 : 0 < R⁻¹ := inv_pos.mpr hR_pos
    have h2 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    nlinarith
  have hgeom : Summable (fun m : ℕ ↦ K ^ 2 * ((R⁻¹) ^ 2) ^ m) :=
    (summable_geometric_of_lt_one (sq_nonneg _) hinv_lt).mul_left (K ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hgeom
  have hbd := norm_taylorCoeffAtZero_le_of_sphere_bound hR_pos hdiff hsp m
  calc
    ‖taylorCoeffAtZero f m‖ ^ 2 ≤ (K / R ^ m) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    _ = K ^ 2 * ((R⁻¹) ^ 2) ^ m := by
      rw [div_pow, div_eq_mul_inv, ← pow_mul, ← inv_pow, mul_comm m 2, pow_mul]

/-- Uniform tail $\ell^2$-decay of analytic powers: if `u : ℂ → ℂ` is holomorphic on an open
neighborhood `Ω` of `Metric.closedBall (0 : ℂ) 1`, then for every `ε > 0` there exists `N ≥ 1`
such that `∑' j, ‖taylorCoeffAtZero (fun z ↦ u z ^ p) (N * p + j)‖ ^ 2 ≤ ε` for all `p ≥ 1`. -/
theorem exists_tsum_tail_taylorCoeff_pow_sq_le {u : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Ω)
    (hu : DifferentiableOn ℂ u Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ p : ℕ, 1 ≤ p →
      Summable (fun j : ℕ ↦ ‖taylorCoeffAtZero (fun z : ℂ ↦ u z ^ p) (N * p + j)‖ ^ 2) ∧
        ∑' j : ℕ, ‖taylorCoeffAtZero (fun z : ℂ ↦ u z ^ p) (N * p + j)‖ ^ 2 ≤ ε := by
  obtain ⟨R, hR_gt1, hR_sub⟩ := exists_closedBall_gt_one_subset_open hΩ_open hΩ_sub
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn
    ⟨(R : ℂ), by simp [hR_pos.le]⟩
    (hu.continuousOn.norm.mono (sphere_subset_closedBall.trans hR_sub))
  let M : ℝ := max ‖u z₀‖ 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hsp : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖u ζ‖ ≤ M := fun ζ hζ ↦
    (hz₀ hζ).trans (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hR_gt1).eventually (eventually_ge_atTop M)).exists
  have hinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  have hinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR_gt1
  have hinv_sq_lt : (R⁻¹) ^ 2 < 1 := by nlinarith
  have hlim : Tendsto (fun k : ℕ ↦ ((R⁻¹) ^ 2) ^ k * (1 - (R⁻¹) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hinv_sq_lt).mul_const
      (1 - (R⁻¹) ^ 2)⁻¹
    rwa [zero_mul] at h
  obtain ⟨k, hk1, hk_le⟩ :=
    ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hε))).exists
  refine ⟨N₀ + k, by omega, fun p hp ↦ ?_⟩
  have hdiff_p : DifferentiableOn ℂ (fun z : ℂ ↦ u z ^ p) (Metric.closedBall (0 : ℂ) R) :=
    (hu.mono hR_sub).pow p
  have hsp_p : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖u ζ ^ p‖ ≤ M ^ p := fun ζ hζ ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsp ζ hζ) p
  have hsum_all :=
    summable_norm_sq_taylorCoeffAtZero_of_closedBall hR_gt1 hdiff_p hsp_p
  refine ⟨((summable_nat_add_iff ((N₀ + k) * p)).mpr hsum_all).congr fun j ↦ by rw [add_comm], ?_⟩
  have hgeom : Summable (fun j : ℕ ↦ (R⁻¹) ^ (2 * k) * ((R⁻¹) ^ 2) ^ j) :=
    (summable_geometric_of_lt_one (sq_nonneg _) hinv_sq_lt).mul_left ((R⁻¹) ^ (2 * k))
  have hterm : ∀ j : ℕ,
      ‖taylorCoeffAtZero (fun z : ℂ ↦ u z ^ p) ((N₀ + k) * p + j)‖ ^ 2 ≤
        (R⁻¹) ^ (2 * k) * ((R⁻¹) ^ 2) ^ j := fun j ↦ by
    have hcoeff := norm_taylorCoeffAtZero_le_of_sphere_bound hR_pos hdiff_p hsp_p ((N₀ + k) * p + j)
    have hMp : M ^ p ≤ R ^ (N₀ * p) := by
      rw [pow_mul]; exact pow_le_pow_left₀ hM_pos.le hN₀ p
    have hexp_le : N₀ * p + k + j ≤ (N₀ + k) * p + j := by
      have hkp : k * 1 ≤ k * p := Nat.mul_le_mul_left k hp
      linarith
    have hR_le : R ^ (N₀ * p + k + j) ≤ R ^ ((N₀ + k) * p + j) :=
      pow_le_pow_right₀ hR_gt1.le hexp_le
    have hratio : M ^ p / R ^ ((N₀ + k) * p + j) ≤ (R⁻¹) ^ (k + j) := by
      calc
        M ^ p / R ^ ((N₀ + k) * p + j)
            ≤ R ^ (N₀ * p) / R ^ (N₀ * p + k + j) :=
              div_le_div₀ (pow_nonneg hR_pos.le _) hMp (pow_pos hR_pos _) hR_le
        _ = (R ^ (k + j))⁻¹ := by
              rw [add_assoc (N₀ * p) k j, pow_add R (N₀ * p) (k + j),
                div_mul_cancel_left₀ (pow_pos hR_pos _).ne']
        _ = (R⁻¹) ^ (k + j) := (inv_pow R (k + j)).symm
    calc
      ‖taylorCoeffAtZero (fun z : ℂ ↦ u z ^ p) ((N₀ + k) * p + j)‖ ^ 2
          ≤ ((R⁻¹) ^ (k + j)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hcoeff.trans hratio) 2
      _ = (R⁻¹) ^ (2 * k) * ((R⁻¹) ^ 2) ^ j := by
            rw [← pow_mul, add_mul, pow_add, mul_comm k 2, mul_comm j 2]
            congr 1
            rw [pow_mul]
  calc
    ∑' j : ℕ, ‖taylorCoeffAtZero (fun z : ℂ ↦ u z ^ p) ((N₀ + k) * p + j)‖ ^ 2
        ≤ ∑' j : ℕ, (R⁻¹) ^ (2 * k) * ((R⁻¹) ^ 2) ^ j :=
          (hsum_all.comp_injective (add_right_injective _)).tsum_le_tsum hterm hgeom
    _ = ((R⁻¹) ^ 2) ^ k * (1 - (R⁻¹) ^ 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hinv_sq_lt, ← pow_mul,
            mul_comm 2 k]
    _ ≤ ε := hk_le.le

/-- Iterated-derivative form of uniform tail $\ell^2$-decay of analytic powers. -/
theorem exists_tsum_tail_iteratedDeriv_pow_sq_le {u : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Ω)
    (hu : DifferentiableOn ℂ u Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ p : ℕ, 1 ≤ p →
      Summable (fun j : ℕ ↦
        ‖iteratedDeriv (N * p + j) (fun z : ℂ ↦ u z ^ p) 0 / ((N * p + j).factorial : ℂ)‖ ^ 2) ∧
        ∑' j : ℕ,
          ‖iteratedDeriv (N * p + j) (fun z : ℂ ↦ u z ^ p) 0 /
            ((N * p + j).factorial : ℂ)‖ ^ 2 ≤ ε := by
  simpa only [taylorCoeffAtZero_def] using
    exists_tsum_tail_taylorCoeff_pow_sq_le hΩ_open hΩ_sub hu hε

/-! ### Section 2: Circle Parseval and Taylor Coefficient Calculus on the Disc -/

/-- A finite product of complex-differentiable functions on `U` is complex-differentiable on `U`. -/
theorem differentiableOn_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const (1 : ℂ)]
  | insert i s hi ih =>
    have heq : (fun z : ℂ ↦ ∏ j ∈ insert i s, f j z) = fun z : ℂ ↦ f i z * ∏ j ∈ s, f j z :=
      funext fun z ↦ Finset.prod_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- A finite sum of complex-differentiable functions on `U` is complex-differentiable on `U`. -/
theorem differentiableOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const (0 : ℂ)]
  | insert i s hi ih =>
    have heq : (fun z : ℂ ↦ ∑ j ∈ insert i s, f j z) = fun z : ℂ ↦ f i z + ∑ j ∈ s, f j z :=
      funext fun z ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Taylor coefficients at `0` depend only on the germ at `0`. -/
theorem taylorCoeffAtZero_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) (m : ℕ) :
    taylorCoeffAtZero f m = taylorCoeffAtZero g m := by
  rw [taylorCoeffAtZero_def, taylorCoeffAtZero_def, hfg.iteratedDeriv_eq m]

private lemma contDiffAt_zero_of_differentiableOn_ball {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r)) (m : ℕ) :
    ContDiffAt ℂ m f 0 :=
  (hf.analyticOnNhd isOpen_ball 0 (mem_ball_self hr)).contDiffAt.of_le le_top

/-- Linearity of Taylor coefficients at `0` under addition on a disc. -/
theorem taylorCoeffAtZero_add {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r)) (m : ℕ) :
    taylorCoeffAtZero (fun z : ℂ ↦ f z + g z) m =
      taylorCoeffAtZero f m + taylorCoeffAtZero g m := by
  rw [taylorCoeffAtZero_def, taylorCoeffAtZero_def, taylorCoeffAtZero_def,
    iteratedDeriv_fun_add (contDiffAt_zero_of_differentiableOn_ball hr hf m)
      (contDiffAt_zero_of_differentiableOn_ball hr hg m), add_div]

/-- Linearity of Taylor coefficients at `0` under subtraction on a disc. -/
theorem taylorCoeffAtZero_sub {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r)) (m : ℕ) :
    taylorCoeffAtZero (fun z : ℂ ↦ f z - g z) m =
      taylorCoeffAtZero f m - taylorCoeffAtZero g m := by
  rw [taylorCoeffAtZero_def, taylorCoeffAtZero_def, taylorCoeffAtZero_def,
    iteratedDeriv_fun_sub (contDiffAt_zero_of_differentiableOn_ball hr hf m)
      (contDiffAt_zero_of_differentiableOn_ball hr hg m), sub_div]

/-- Scalar multiplication of Taylor coefficients at `0`. -/
theorem taylorCoeffAtZero_const_mul (c : ℂ) (f : ℂ → ℂ) (m : ℕ) :
    taylorCoeffAtZero (fun z : ℂ ↦ c * f z) m = c * taylorCoeffAtZero f m := by
  rw [taylorCoeffAtZero_def, taylorCoeffAtZero_def, iteratedDeriv_const_mul_field, mul_div_assoc']

/-- Taylor coefficients at `0` of the monomial `z ↦ z ^ n`. -/
theorem taylorCoeffAtZero_pow_nat (n m : ℕ) :
    taylorCoeffAtZero (fun z : ℂ ↦ z ^ n) m = if m = n then 1 else 0 := by
  rw [taylorCoeffAtZero_def, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  · simp

/-- Linearity of Taylor coefficients at `0` over finite sums on a disc. -/
theorem taylorCoeffAtZero_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {r : ℝ}
    (hr : 0 < r) (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) (Metric.ball (0 : ℂ) r)) (m : ℕ) :
    taylorCoeffAtZero (fun z : ℂ ↦ ∑ i ∈ s, f i z) m =
      ∑ i ∈ s, taylorCoeffAtZero (f i) m := by
  rw [taylorCoeffAtZero_def,
    iteratedDeriv_fun_sum fun i hi ↦ contDiffAt_zero_of_differentiableOn_ball hr (hf i hi) m,
    Finset.sum_div]
  simp only [taylorCoeffAtZero_def]

/-- Cauchy product formula for Taylor coefficients at `0` on a disc. -/
theorem taylorCoeffAtZero_mul {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r)) (m : ℕ) :
    taylorCoeffAtZero (fun z : ℂ ↦ f z * g z) m =
      ∑ i ∈ Finset.range (m + 1), taylorCoeffAtZero f i * taylorCoeffAtZero g (m - i) := by
  rw [taylorCoeffAtZero_def,
    iteratedDeriv_fun_mul (contDiffAt_zero_of_differentiableOn_ball hr hf m)
      (contDiffAt_zero_of_differentiableOn_ball hr hg m), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [taylorCoeffAtZero_def, taylorCoeffAtZero_def]
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hdesc : (m.choose i : ℂ) * (i.factorial : ℂ) * ((m - i).factorial : ℂ) =
      (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hi_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hmi_ne : ((m - i).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
  field_simp [hm_ne, hi_ne, hmi_ne]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (m - i) g 0) * hdesc

private lemma iteratedDeriv_comp_const_mul_of_open {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (c : ℂ) (hmap : ∀ w ∈ V, c * w ∈ U) (n : ℕ) :
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      ∀ z ∈ V, iteratedDeriv n (fun w : ℂ ↦ f (c * w)) z = c ^ n * iteratedDeriv n f (c * z) := by
  induction n with
  | zero => intro f _ z _; simp
  | succ n ih =>
    intro f hf z hz
    have heq : Set.EqOn (deriv (fun w : ℂ ↦ f (c * w))) (fun w : ℂ ↦ c * deriv f (c * w)) V := by
      intro w hw
      have hd1 : HasDerivAt (fun u : ℂ ↦ c * u) c w := by
        simpa using (hasDerivAt_id w).const_mul c
      have hd2 : HasDerivAt f (deriv f (c * w)) (c * w) :=
        (hf.differentiableAt (hU.mem_nhds (hmap w hw))).hasDerivAt
      simpa [Function.comp_def, mul_comm] using (hd2.comp w hd1).deriv
    rw [iteratedDeriv_succ', heq.iteratedDeriv_of_isOpen hV n hz,
      iteratedDeriv_const_mul_field, ih (deriv f) (hf.deriv hU) z hz, ← iteratedDeriv_succ',
      pow_succ', mul_assoc]

private lemma taylorCoeffAtZero_comp_const_mul {f : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffAtZero (fun z : ℂ ↦ f ((r : ℂ) * z)) n =
      (r : ℂ) ^ n * taylorCoeffAtZero f n := by
  rw [taylorCoeffAtZero_def, taylorCoeffAtZero_def]
  have hmap : ∀ w ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg w]
  have hid := iteratedDeriv_comp_const_mul_of_open isOpen_ball isOpen_ball (r : ℂ) hmap n f hf 0
    (mem_ball_self zero_lt_one)
  rw [mul_zero] at hid
  rw [hid, mul_div_assoc']

/-- Vanishing of low-order Taylor coefficients at `0` under an `O(‖z‖ ^ d)` bound. -/
theorem taylorCoeffAtZero_eq_zero_of_norm_le_pow {H : ℂ → ℂ} {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hH : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) r₀))
    {d q : ℕ} (hq : q < d) (hbd : ∀ z ∈ Metric.ball (0 : ℂ) r₀, ‖H z‖ ≤ M * ‖z‖ ^ d) :
    taylorCoeffAtZero H q = 0 := by
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  let rseq : ℕ → ℝ := fun t ↦ r₀ / ((t : ℝ) + 2)
  have hr_pos : ∀ t : ℕ, 0 < rseq t := fun t ↦ by dsimp [rseq]; positivity
  have hr_lt : ∀ t : ℕ, rseq t < r₀ := fun t ↦ by
    dsimp [rseq]
    exact div_lt_self hr₀ (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hlim_r : Tendsto rseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [rseq, div_eq_mul_inv] using h1.const_mul r₀
  have hlim_pow : Tendsto (fun t : ℕ ↦ M * rseq t ^ (d - q)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℕ ↦ rseq t ^ (d - q)) atTop (𝓝 0) := by
      have hc := ((continuous_pow (d - q)).tendsto 0).comp hlim_r
      rw [zero_pow (by omega : d - q ≠ 0)] at hc
      exact hc
    have hm := hpow.const_mul M
    rwa [mul_zero] at hm
  refine ge_of_tendsto' hlim_pow fun t ↦ ?_
  have hsub : Metric.closedBall (0 : ℂ) (rseq t) ⊆ Metric.ball (0 : ℂ) r₀ :=
    closedBall_subset_ball (hr_lt t)
  have hc := norm_taylorCoeffAtZero_le_of_sphere_bound (hr_pos t) (hH.mono hsub)
    (fun ζ hζ ↦ by
      have hζ_norm : ‖ζ‖ = rseq t := mem_sphere_zero_iff_norm.mp hζ
      exact (hbd ζ (hsub (sphere_subset_closedBall hζ))).trans_eq (by rw [hζ_norm])) q
  refine hc.trans_eq ?_
  have hd_eq : d = q + (d - q) := (Nat.add_sub_of_le hq.le).symm
  conv_lhs => rw [hd_eq, pow_add]
  have hrq_ne : rseq t ^ q ≠ 0 := (pow_pos (hr_pos t) q).ne'
  field_simp [hrq_ne]

/-- Parseval identity equating the `ℓ²` Taylor-coefficient norm on `D` with the unit-circle
average. -/
theorem tsum_norm_sq_taylorCoeffAtZero_eq_circleAverage {h : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hh : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) R)) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffAtZero h n‖ ^ 2) ∧
      ∑' n : ℕ, ‖taylorCoeffAtZero h n‖ ^ 2 =
        Real.circleAverage (fun w : ℂ ↦ ‖h w‖ ^ 2) 0 1 := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_sphere (0 : ℂ) R).exists_isMaxOn
    ⟨(R : ℂ), by simp [hR_pos.le]⟩ (hh.continuousOn.norm.mono sphere_subset_closedBall)
  let K : ℝ := max ‖h z₀‖ 0
  have hsp : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖h ζ‖ ≤ K := fun ζ hζ ↦
    (hz₀ hζ).trans (le_max_left _ _)
  have hsum := summable_norm_sq_taylorCoeffAtZero_of_closedBall hR hh hsp
  refine ⟨hsum, ?_⟩
  let w₁ : ℕ → ℝ := fun _ ↦ 1
  have hsum₁ : Summable (fun n : ℕ ↦ ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 * w₁ n) :=
    hsum.congr fun n ↦ by simp [w₁, taylorCoeffAtZero_def]
  have hh_ball : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
    hh.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.le))
  let H : WeightedHardySpace w₁ := WeightedHardySpace.ofHolomorphicOn h hh_ball hsum₁
  let x : TauCeti.HardySpace := WeightedHardySpace.hardySpaceIso H
  have hx_norm : ‖x‖ ^ 2 = ∑' n : ℕ, ‖taylorCoeffAtZero h n‖ ^ 2 := by
    rw [WeightedHardySpace.hardySpaceIso.norm_map, H.norm_sq_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [H, w₁, taylorCoeffAtZero_def]
  have hlim₁ : Tendsto (fun r : ℝ ↦ Real.circleAverage (fun w : ℂ ↦ ‖h w‖ ^ 2) 0 r)
      (𝓝[<] 1) (𝓝 (‖x‖ ^ 2)) := by
    refine x.tendsto_circleAverage_norm_sq_diskFunction.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_sphere_iff_norm, sub_zero, abs_of_pos hr.1] at hw
      exact mem_ball_zero_iff.mpr (hw.trans_lt hr.2)
    rw [WeightedHardySpace.diskFunction_hardySpaceIso_of_mem H hw_ball,
      WeightedHardySpace.ofHolomorphicOn_apply_of_mem h hh_ball hsum₁ hw_ball]
  have hcont_h : ContinuousOn (fun w : ℂ ↦ ‖h w‖ ^ 2) {w : ℂ | ‖w - 0‖ ∈ Set.Icc (0 : ℝ) 1} := by
    have hset : {w : ℂ | ‖w - 0‖ ∈ Set.Icc (0 : ℝ) 1} = Metric.closedBall (0 : ℂ) 1 := by
      ext w; simp [Metric.mem_closedBall, dist_zero_right, norm_nonneg]
    rw [hset]
    exact (hh.continuousOn.mono (closedBall_subset_closedBall hR.le)).norm.pow 2
  have hcont_avg : ContinuousOn (Real.circleAverage (fun w : ℂ ↦ ‖h w‖ ^ 2) 0)
      (Set.Icc (0 : ℝ) 1) :=
    Real.ContinuousOn.circleAverage hcont_h fun _ hr ↦ hr.1
  have hnhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] 1 :=
    (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT zero_lt_one)).trans
      (nhdsWithin_mono 1 Ioo_subset_Icc_self)
  have hlim₂ : Tendsto (fun r : ℝ ↦ Real.circleAverage (fun w : ℂ ↦ ‖h w‖ ^ 2) 0 r)
      (𝓝[<] 1) (𝓝 (Real.circleAverage (fun w : ℂ ↦ ‖h w‖ ^ 2) 0 1)) :=
    (hcont_avg 1 (right_mem_Icc.mpr zero_le_one)).mono_left hnhds
  exact hx_norm.symm.trans (tendsto_nhds_unique hlim₁ hlim₂)

/-- Unit `ℓ²` Taylor-coefficient norm for functions analytic near `closedBall 0 1` of unit modulus
on `∂D`. -/
theorem tsum_norm_sq_taylorCoeffAtZero_eq_one_of_norm_sphere {h : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hh : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) R))
    (hsp : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖h ζ‖ = 1) :
    ∑' n : ℕ, ‖taylorCoeffAtZero h n‖ ^ 2 = 1 := by
  rw [(tsum_norm_sq_taylorCoeffAtZero_eq_circleAverage hR hh).2]
  refine Real.circleAverage_const_on_circle fun x hx ↦ ?_
  rw [abs_of_pos zero_lt_one] at hx
  rw [hsp x hx, one_pow]

/-- Circle-average Parseval identity on concentric circles `|w| = r < 1` for functions holomorphic
on `D`. -/
theorem circleAverage_norm_sq_eq_tsum_of_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffAtZero g n‖ ^ 2 * r ^ (2 * n)) ∧
      Real.circleAverage (fun w : ℂ ↦ ‖g w‖ ^ 2) 0 r =
        ∑' n : ℕ, ‖taylorCoeffAtZero g n‖ ^ 2 * r ^ (2 * n) := by
  have hrinv_gt1 : 1 < r⁻¹ := (one_lt_inv₀ hr.1).mpr hr.2
  let R : ℝ := (1 + r⁻¹) / 2
  have hR_gt1 : 1 < R := by dsimp [R]; linarith
  have hR_lt : R < r⁻¹ := by dsimp [R]; linarith
  let gr : ℂ → ℂ := fun z ↦ g ((r : ℂ) * z)
  have hgr_diff : DifferentiableOn ℂ gr (Metric.closedBall (0 : ℂ) R) := by
    refine hg.comp (differentiableOn_id.const_mul (r : ℂ)) fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have hmul : r * R < 1 := by
      have := mul_lt_mul_of_pos_left hR_lt hr.1
      rwa [mul_inv_cancel₀ hr.1.ne'] at this
    exact (mul_le_mul_of_nonneg_left hz hr.1.le).trans_lt hmul
  obtain ⟨hsum, havg⟩ := tsum_norm_sq_taylorCoeffAtZero_eq_circleAverage hR_gt1 hgr_diff
  have hterm : ∀ n : ℕ, ‖taylorCoeffAtZero gr n‖ ^ 2 = ‖taylorCoeffAtZero g n‖ ^ 2 * r ^ (2 * n) :=
    fun n ↦ by
      dsimp [gr]
      rw [taylorCoeffAtZero_comp_const_mul hr.1 hr.2 hg n, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le, mul_pow, ← pow_mul, mul_comm n 2, mul_comm]
  refine ⟨hsum.congr hterm, ?_⟩
  rw [Real.circleAverage_eq_circleAverage_zero_one]
  simpa only [add_zero, gr, hterm] using havg.symm

/-- Hardy-norm finite-sum bound from uniform concentric circle-average bounds on `(0, 1)`. -/
theorem finset_sum_norm_sq_taylorCoeffAtZero_le_of_circleAverage_le {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1)) (s : Finset ℕ) {B : ℝ}
    (hB : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Real.circleAverage (fun w : ℂ ↦ ‖F w‖ ^ 2) 0 r ≤ B) :
    ∑ n ∈ s, ‖taylorCoeffAtZero F n‖ ^ 2 ≤ B := by
  have hcont : Continuous (fun r : ℝ ↦ ∑ n ∈ s, ‖taylorCoeffAtZero F n‖ ^ 2 * r ^ (2 * n)) := by
    fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ ∑ n ∈ s, ‖taylorCoeffAtZero F n‖ ^ 2 * r ^ (2 * n))
      (𝓝[<] 1) (𝓝 (∑ n ∈ s, ‖taylorCoeffAtZero F n‖ ^ 2)) := by
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  obtain ⟨hsum, havg⟩ := circleAverage_norm_sq_eq_tsum_of_ball hF hr
  exact (hsum.sum_le_tsum s fun n _ ↦ mul_nonneg (sq_nonneg _)
    (pow_nonneg hr.1.le (2 * n))).trans (havg.symm.trans_le (hB r hr))

/-! ### Section 3: Infinite Blaschke Product Obstruction -/

/-- If every nonconstant holomorphic disc symbol induces a bounded composition operator on
`WeightedHardySpace β`, then `β` is slowly oscillating. -/
theorem isSlowlyOscillating_of_forall_mapsToWeightedHardy_of_nonconstant (β : ℕ → ℝ)
    [IsDiscWeight β]
    (hall : ∀ φ : ℂ → ℂ, IsNonconstantDiscSymbol φ → MapsToWeightedHardy β φ) :
    IsSlowlyOscillating β :=
  isSlowlyOscillating_of_mapsToWeightedHardy_discAutMap (by simp; norm_num) (by norm_num)
    (hall (discAutMap (1 / 2)) (isNonconstantDiscSymbol_discAutMap (by norm_num)))

private lemma le_pow_mul_of_isSlowlyOscillating {β : ℕ → ℝ} (hpos : ∀ n : ℕ, 0 < β n)
    {C : ℝ} (h1C : 1 < C)
    (hstep : ∀ m n : ℕ, (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) → β m / β n ≤ C)
    (r : ℕ) : ∀ u v : ℕ, u ≤ v → v ≤ 2 ^ r * u → β v ≤ C ^ r * β u := by
  induction r with
  | zero =>
    intro u v huv hv
    have heq : v = u := by omega
    subst heq; simp
  | succ r ih =>
    intro u v huv hv
    let w : ℕ := min v (2 ^ r * u)
    have huw : u ≤ w := le_min huv (Nat.le_mul_of_pos_left u (by positivity))
    have hw_hi : w ≤ 2 ^ r * u := min_le_right _ _
    have hwv : w ≤ v := min_le_left _ _
    have hv2w : v ≤ 2 * w := by
      rcases le_total v (2 ^ r * u) with hle | hge
      · dsimp [w]; rw [min_eq_left hle]; omega
      · dsimp [w]; rw [min_eq_right hge]; rw [pow_succ', mul_assoc] at hv; omega
    have h1 : β w ≤ C ^ r * β u := ih u w huw hw_hi
    have h2 : β v ≤ C * β w := by
      have hr := hstep v w
        (by linarith [(Nat.cast_le (α := ℝ)).mpr hwv, Nat.cast_nonneg (α := ℝ) w])
        (by exact_mod_cast hv2w)
      exact (div_le_iff₀ (hpos w)).mp hr
    calc
      β v ≤ C * β w := h2
      _ ≤ C * (C ^ r * β u) := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h1C.le)
      _ = C ^ (r + 1) * β u := by rw [pow_succ']; ring

/-- **Index-Selection Lemma**: if `β` is positive, slowly oscillating, and not essentially
decreasing, then for any `M₀ K₀ : ℕ` and `L : ℝ`, there exist `m n : ℕ` with `M₀ ≤ m`,
`K₀ * m ≤ n`, and `L * β m ≤ β n`. -/
theorem exists_large_ratio_indices_of_not_isEssentiallyDecreasing {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < β n) (hSO : IsSlowlyOscillating β)
    (hnotED : ¬ IsEssentiallyDecreasing β) (M₀ K₀ : ℕ) (L : ℝ) :
    ∃ m n : ℕ, M₀ ≤ m ∧ K₀ * m ≤ n ∧ L * β m ≤ β n := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨_, C, _, _, h1C, hratio⟩ := hSO
  have hpow := le_pow_mul_of_isSlowlyOscillating hpos h1C
    (fun m n h1 h2 ↦ (hratio m n h1 h2).2) K₀
  have hK₀_pow : K₀ ≤ 2 ^ K₀ := Nat.lt_two_pow_self.le
  let B₁ : ℝ := C ^ K₀
  have hB₁_ge1 : 1 ≤ B₁ := one_le_pow₀ h1C.le
  let L' : ℝ := max L 1
  have hL'_ge1 : 1 ≤ L' := le_max_right _ _
  let K₁ : ℝ := max B₁ L'
  have hK₁_ge1 : 1 ≤ K₁ := hB₁_ge1.trans (le_max_left _ _)
  have hlarge : ∀ m n : ℕ, M₀ ≤ m → m ≤ n → β n ≤ K₁ * β m := by
    intro m n hm hmn
    rcases le_or_gt n (K₀ * m) with hle | hgt
    · have hn2 : n ≤ 2 ^ K₀ * m := hle.trans (Nat.mul_le_mul_right m hK₀_pow)
      exact (hpow m n hmn hn2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos m).le)
    · have hlt := hcontra m n hm hgt.le
      exact hlt.le.trans
        (mul_le_mul_of_nonneg_right ((le_max_left L 1).trans (le_max_right B₁ L')) (hpos m).le)
  let S : Finset ℕ := Finset.Iic M₀
  have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
  let Bmax : ℝ := S.sup' hS_ne β
  let Bmin : ℝ := S.inf' hS_ne β
  have hBmin_pos : 0 < Bmin := (Finset.lt_inf'_iff hS_ne).mpr fun j _ ↦ hpos j
  let K₂ : ℝ := max (Bmax / Bmin) 1
  have hK₂_ge1 : 1 ≤ K₂ := le_max_right _ _
  have hsmall : ∀ m : ℕ, m ≤ M₀ → β M₀ ≤ K₂ * β m ∧ ∀ n : ℕ, n ≤ M₀ → β n ≤ K₂ * β m := by
    intro m hm
    have hβm : Bmin ≤ β m := Finset.inf'_le β (Finset.mem_Iic.mpr hm)
    have hstep : ∀ j ≤ M₀, β j ≤ K₂ * β m := fun j hj ↦ by
      have hβj : β j ≤ Bmax := Finset.le_sup' β (Finset.mem_Iic.mpr hj)
      calc
        β j ≤ (Bmax / Bmin) * Bmin := by rw [div_mul_cancel₀ _ hBmin_pos.ne']; exact hβj
        _ ≤ (Bmax / Bmin) * β m :=
          mul_le_mul_of_nonneg_left hβm (div_nonneg ((hpos j).le.trans hβj) hBmin_pos.le)
        _ ≤ K₂ * β m := mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos m).le
    exact ⟨hstep M₀ le_rfl, hstep⟩
  apply hnotED
  refine ⟨K₁ * K₂, one_le_mul_of_one_le_of_one_le hK₁_ge1 hK₂_ge1, fun m n hmn ↦ ?_⟩
  by_cases hm : M₀ ≤ m
  · exact (hlarge m n hm hmn).trans
      ((le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hK₁_ge1) (hpos m).le)
        hK₂_ge1).trans_eq (by ring))
  · have hm_le : m ≤ M₀ := by omega
    by_cases hn : n ≤ M₀
    · exact ((hsmall m hm_le).2 n hn).trans
        ((le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hK₂_ge1) (hpos m).le)
          hK₁_ge1).trans_eq (by ring))
    · have hn_ge : M₀ ≤ n := by omega
      calc
        β n ≤ K₁ * β M₀ := hlarge M₀ n le_rfl hn_ge
        _ ≤ K₁ * (K₂ * β m) :=
          mul_le_mul_of_nonneg_left (hsmall m hm_le).1 (zero_le_one.trans hK₁_ge1)
        _ = K₁ * K₂ * β m := (mul_assoc _ _ _).symm

/-- Elementary Blaschke factor `T_a(z ^ n) = (a + z ^ n) / (1 + a z ^ n)` for real `a` and `n
: ℕ`. -/
def blaschkeTerm (a : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  discAutMap (a : ℂ) (z ^ n)

/-- Pointwise evaluation of `blaschkeTerm`. -/
theorem blaschkeTerm_apply (a : ℝ) (n : ℕ) (z : ℂ) :
    blaschkeTerm a n z = discAutMap (a : ℂ) (z ^ n) := rfl

private lemma blaschkeTerm_eq_div (a : ℝ) (n : ℕ) (z : ℂ) :
    blaschkeTerm a n z = ((a : ℂ) + z ^ n) / (1 + (a : ℂ) * z ^ n) := by
  rw [blaschkeTerm_apply, discAutMap_def, Complex.conj_ofReal]

/-- Value of `blaschkeTerm a n` at `0` for `n ≥ 1`. -/
theorem blaschkeTerm_zero (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    blaschkeTerm a n 0 = (a : ℂ) := by
  rw [blaschkeTerm_apply, zero_pow (by omega), discAutMap_apply_zero]

/-- Strict unit-disc contraction `‖blaschkeTerm a n z‖ < 1` for `0 < a < 1`, `n ≥ 1`, and `z ∈
D`. -/
theorem norm_blaschkeTerm_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖blaschkeTerm a n z‖ < 1 := by
  rw [blaschkeTerm_apply, discAutMap_eq_blaschkeFactor_neg]
  have ha_norm : ‖-(a : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le]; exact ha1
  have hzn : z ^ n ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  exact norm_blaschkeFactor_lt_one ha_norm hzn

/-- Unimodularity `‖blaschkeTerm a n z‖ = 1` on the unit circle `∂D` for `0 < a < 1`. -/
theorem norm_blaschkeTerm_eq_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : ‖blaschkeTerm a n z‖ = 1 := by
  rw [blaschkeTerm_apply, discAutMap_eq_blaschkeFactor_neg]
  have ha_norm : ‖-(a : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le]; exact ha1
  have hzn : z ^ n ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_sphere_zero_iff_norm, norm_pow, hz, one_pow]
  exact norm_blaschkeFactor_eq_one ha_norm hzn

/-- Open domain on which the first `k` Blaschke factors `1 + a_j z^{n_j}` have nonzero
denominators. -/
def blaschkeDenomSet (a : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) : Set ℂ :=
  {z : ℂ | ∀ j ∈ Finset.range k, 1 + (a j : ℂ) * z ^ (n j) ≠ 0}

/-- Openness of `blaschkeDenomSet a n k`. -/
theorem isOpen_blaschkeDenomSet (a : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) :
    IsOpen (blaschkeDenomSet a n k) := by
  induction k with
  | zero =>
    have huniv : blaschkeDenomSet a n 0 = Set.univ := by ext z; simp [blaschkeDenomSet]
    rw [huniv]; exact isOpen_univ
  | succ k ih =>
    have heq : blaschkeDenomSet a n (k + 1) =
        {z : ℂ | 1 + (a k : ℂ) * z ^ (n k) ≠ 0} ∩ blaschkeDenomSet a n k := by
      ext z
      change (∀ j ∈ Finset.range (k + 1), _) ↔ _ ∧ (∀ j ∈ Finset.range k, _)
      simp only [Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h ↦ ⟨h k (Or.inr rfl), fun j hj ↦ h j (Or.inl hj)⟩,
        fun ⟨hk, hrest⟩ j hj ↦ hj.elim (hrest j) (fun heq ↦ heq ▸ hk)⟩
    rw [heq]
    exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.inter ih

/-- Inclusion of `closedBall 0 1` in `blaschkeDenomSet a n k` when `0 < a_j < 1` for `j < k`. -/
theorem closedBall_subset_blaschkeDenomSet {a : ℕ → ℝ} {n : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j < k, 0 < a j ∧ a j < 1) :
    Metric.closedBall (0 : ℂ) 1 ⊆ blaschkeDenomSet a n k := by
  intro z hz j hj
  have hjk : j < k := Finset.mem_range.mp hj
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hmul_lt : ‖(a j : ℂ) * z ^ (n j)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha j hjk).1.le, norm_pow]
    calc
      a j * ‖z‖ ^ (n j) ≤ a j * 1 ^ (n j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz1 _) (ha j hjk).1.le
      _ = a j := by simp
      _ < 1 := (ha j hjk).2
  intro h0
  have h1 : ‖(a j : ℂ) * z ^ (n j)‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
  linarith

/-- Holomorphy of finite Blaschke products on `blaschkeDenomSet a n k`. -/
theorem differentiableOn_finset_prod_blaschkeTerm (a : ℕ → ℝ) (n : ℕ → ℕ) (k : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∏ j ∈ Finset.range k, blaschkeTerm (a j) (n j) z)
      (blaschkeDenomSet a n k) := by
  refine differentiableOn_finset_prod _ _ fun j hj ↦ ?_
  have heq : blaschkeTerm (a j) (n j) =
      fun z : ℂ ↦ ((a j : ℂ) + z ^ (n j)) / (1 + (a j : ℂ) * z ^ (n j)) :=
    funext (blaschkeTerm_eq_div (a j) (n j))
  rw [heq]
  exact ((differentiableOn_id.pow (n j)).const_add _).div
    (((differentiableOn_id.pow (n j)).const_mul _).const_add _) fun z hz ↦ hz j hj

/-- Holomorphy of a single Blaschke factor `blaschkeTerm a n` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_blaschkeTerm_ball {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    DifferentiableOn ℂ (blaschkeTerm a n) (Metric.ball (0 : ℂ) 1) := by
  have hd := differentiableOn_finset_prod_blaschkeTerm (fun _ ↦ a) (fun _ ↦ n) 1
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ blaschkeDenomSet (fun _ ↦ a) (fun _ ↦ n) 1 :=
    ball_subset_closedBall.trans (closedBall_subset_blaschkeDenomSet fun _ _ ↦ ⟨ha0, ha1⟩)
  simpa using hd.mono hsub

private lemma norm_one_add_mul_ge_one_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {w : ℂ} {r : ℝ}
    (hr : ‖w‖ ≤ r) : 1 - r ≤ ‖1 + (a : ℂ) * w‖ := by
  have h1 : (1 : ℝ) ≤ ‖1 + (a : ℂ) * w‖ + ‖(a : ℂ) * w‖ := by
    simpa using norm_add_le (1 + (a : ℂ) * w) (-((a : ℂ) * w))
  have h2 : ‖(a : ℂ) * w‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    nlinarith [norm_nonneg w]
  linarith

private lemma norm_blaschkeTerm_sub_one_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ}
    (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖blaschkeTerm a n z - 1‖ ≤ (2 / (1 - r)) * (1 - a) := by
  have hzn : ‖z ^ n‖ ≤ r := by
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hz n).trans
      ((pow_le_pow_of_le_one hr0 hr1.le hn).trans_eq (pow_one r))
  have hden_ge : 1 - r ≤ ‖1 + (a : ℂ) * z ^ n‖ := norm_one_add_mul_ge_one_sub ha0 ha1 hzn
  have hden_pos : 0 < ‖1 + (a : ℂ) * z ^ n‖ := (sub_pos.mpr hr1).trans_le hden_ge
  have hden_ne : 1 + (a : ℂ) * z ^ n ≠ 0 := norm_pos_iff.mp hden_pos
  have hid : blaschkeTerm a n z - 1 =
      -(((1 - a : ℝ) : ℂ) * (1 - z ^ n)) / (1 + (a : ℂ) * z ^ n) := by
    rw [blaschkeTerm_eq_div, div_sub_one hden_ne]
    congr 1; push_cast; ring
  have hnum : ‖-(((1 - a : ℝ) : ℂ) * (1 - z ^ n))‖ ≤ 2 * (1 - a) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha1.le)]
    have h1w : ‖1 - z ^ n‖ ≤ 2 := by
      calc
        ‖1 - z ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ n‖ := norm_sub_le _ _
        _ ≤ 1 + r := by rw [norm_one]; linarith
        _ ≤ 2 := by linarith
    nlinarith [sub_nonneg.mpr ha1.le]
  rw [hid, norm_div]
  calc
    ‖-(((1 - a : ℝ) : ℂ) * (1 - z ^ n))‖ / ‖1 + (a : ℂ) * z ^ n‖
        ≤ (2 * (1 - a)) / (1 - r) :=
          div_le_div₀ (by positivity) hnum (sub_pos.mpr hr1) hden_ge
    _ = (2 / (1 - r)) * (1 - a) := by ring

/-- Quantitative `O(‖z‖ ^ d)` estimate for `blaschkeTerm a n z - a` on `Metric.ball (0 : ℂ) (1 /
2)`. -/
theorem norm_blaschkeTerm_sub_ofReal_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {d n : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    ‖blaschkeTerm a n z - (a : ℂ)‖ ≤ 4 * (1 - a) * ‖z‖ ^ d := by
  have hz_lt : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  have hzn_le_zd : ‖z ^ n‖ ≤ ‖z‖ ^ d := by
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg z) (by linarith) hdn
  have hzn_half : ‖z ^ n‖ ≤ 1 / 2 :=
    hzn_le_zd.trans ((pow_le_pow_of_le_one (norm_nonneg z) (by linarith) hd).trans_eq
      (pow_one ‖z‖) |>.trans hz_lt.le)
  have hden_ge : 1 / 2 ≤ ‖1 + (a : ℂ) * z ^ n‖ :=
    (by norm_num : (1 : ℝ) / 2 = 1 - 1 / 2) ▸ norm_one_add_mul_ge_one_sub ha0 ha1 hzn_half
  have hden_ne : 1 + (a : ℂ) * z ^ n ≠ 0 := norm_pos_iff.mp (by linarith)
  have hid : blaschkeTerm a n z - (a : ℂ) =
      (((1 - a ^ 2 : ℝ) : ℂ) * z ^ n) / (1 + (a : ℂ) * z ^ n) := by
    rw [blaschkeTerm_eq_div, div_sub' hden_ne]
    congr 1; push_cast; ring
  have h1a2 : 1 - a ^ 2 ≤ 2 * (1 - a) := by nlinarith
  have hnum : ‖(((1 - a ^ 2 : ℝ) : ℂ) * z ^ n)‖ ≤ 2 * (1 - a) * ‖z‖ ^ d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    exact mul_le_mul h1a2 hzn_le_zd (norm_nonneg _) (by positivity)
  rw [hid, norm_div]
  calc
    ‖(((1 - a ^ 2 : ℝ) : ℂ) * z ^ n)‖ / ‖1 + (a : ℂ) * z ^ n‖
        ≤ (2 * (1 - a) * ‖z‖ ^ d) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
    _ = 4 * (1 - a) * ‖z‖ ^ d := by ring

/-- Lipschitz bound `‖x ^ m - y ^ m‖ ≤ m * ‖x - y‖` on the closed unit ball. -/
theorem norm_pow_sub_pow_le {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) :
    ‖x ^ m - y ^ m‖ ≤ (m : ℝ) * ‖x - y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hid : x ^ (m + 1) - y ^ (m + 1) = (x ^ m - y ^ m) * x + y ^ m * (x - y) := by ring
    have hym : ‖y ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg y) hy
    rw [hid]
    calc
      ‖(x ^ m - y ^ m) * x + y ^ m * (x - y)‖
          ≤ ‖(x ^ m - y ^ m) * x‖ + ‖y ^ m * (x - y)‖ := norm_add_le _ _
      _ = ‖x ^ m - y ^ m‖ * ‖x‖ + ‖y ^ m‖ * ‖x - y‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((m : ℝ) * ‖x - y‖) * 1 + 1 * ‖x - y‖ :=
          add_le_add (mul_le_mul ih hx (norm_nonneg x) (by positivity))
            (mul_le_mul_of_nonneg_right hym (norm_nonneg _))
      _ = ((m + 1 : ℕ) : ℝ) * ‖x - y‖ := by push_cast; ring

private lemma norm_affine_pow_sub_linear_le {A B w : ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hABw : ‖A + B * w‖ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖(A + B * w) ^ m - (A ^ m + (m : ℂ) * A ^ (m - 1) * B * w)‖ ≤ ((m : ℝ) ^ 2) * ‖w‖ ^ 2 := by
  rcases m with _ | k
  · omega
  · induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      change ‖(A + B * w) ^ (k + 2) -
          (A ^ (k + 2) + ((k + 2 : ℕ) : ℂ) * A ^ (k + 1) * B * w)‖ ≤
        ((k + 2 : ℕ) : ℝ) ^ 2 * ‖w‖ ^ 2
      have hid : (A + B * w) ^ (k + 2) -
            (A ^ (k + 2) + ((k + 2 : ℕ) : ℂ) * A ^ (k + 1) * B * w) =
          ((A + B * w) ^ (k + 1) -
            (A ^ (k + 1) + ((k + 1 : ℕ) : ℂ) * A ^ k * B * w)) * (A + B * w) +
          ((k + 1 : ℕ) : ℂ) * A ^ k * B ^ 2 * w ^ 2 := by
        push_cast; ring
      have hterm2 : ‖((k + 1 : ℕ) : ℂ) * A ^ k * B ^ 2 * w ^ 2‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖w‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, norm_pow]
        have hAk : ‖A‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg A) hA
        have hB2 : ‖B‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg B) hB
        calc
          ((k + 1 : ℕ) : ℝ) * ‖A‖ ^ k * ‖B‖ ^ 2 * ‖w‖ ^ 2
              ≤ ((k + 1 : ℕ) : ℝ) * 1 * 1 * ‖w‖ ^ 2 := by gcongr
          _ = ((k + 1 : ℕ) : ℝ) * ‖w‖ ^ 2 := by ring
      have hsq_le : ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      rw [hid]
      calc
        ‖((A + B * w) ^ (k + 1) -
            (A ^ (k + 1) + ((k + 1 : ℕ) : ℂ) * A ^ k * B * w)) * (A + B * w) +
            ((k + 1 : ℕ) : ℂ) * A ^ k * B ^ 2 * w ^ 2‖
            ≤ ‖((A + B * w) ^ (k + 1) -
                (A ^ (k + 1) + ((k + 1 : ℕ) : ℂ) * A ^ k * B * w)) * (A + B * w)‖ +
              ‖((k + 1 : ℕ) : ℂ) * A ^ k * B ^ 2 * w ^ 2‖ := norm_add_le _ _
        _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * ‖w‖ ^ 2) * 1 + ((k + 1 : ℕ) : ℝ) * ‖w‖ ^ 2 := by
              rw [norm_mul]
              exact add_le_add (mul_le_mul (ih hk1) hABw (norm_nonneg _) (by positivity)) hterm2
        _ = (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) * ‖w‖ ^ 2 := by ring
        _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * ‖w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

/-- First-order Taylor approximation of `blaschkeTerm a n z ^ m` around `0` on `Metric.ball (0 : ℂ)
(1 / 2)`. -/
theorem norm_blaschkeTerm_pow_sub_linear_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
      ‖blaschkeTerm a n z ^ m -
          ((a : ℂ) ^ m + ((m : ℂ) * (a : ℂ) ^ (m - 1) * (1 - (a : ℂ) ^ 2)) * z ^ n)‖ ≤
        C * ‖z‖ ^ (2 * n) := by
  refine ⟨2 * (m : ℝ) + (m : ℝ) ^ 2, by positivity, fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hzn_half : ‖z ^ n‖ ≤ 1 / 2 := by
    rw [norm_pow]
    exact ((pow_le_pow_of_le_one (norm_nonneg z) (by linarith) hn).trans_eq
      (pow_one ‖z‖)).trans hz_lt.le
  have hden_ge : 1 / 2 ≤ ‖1 + (a : ℂ) * z ^ n‖ :=
    (by norm_num : (1 : ℝ) / 2 = 1 - 1 / 2) ▸ norm_one_add_mul_ge_one_sub ha0 ha1 hzn_half
  have hden_ne : 1 + (a : ℂ) * z ^ n ≠ 0 := norm_pos_iff.mp (by linarith)
  let P : ℂ := (a : ℂ) + (1 - (a : ℂ) ^ 2) * z ^ n
  have hdiff1 : blaschkeTerm a n z - P =
      -((a : ℂ) * (1 - (a : ℂ) ^ 2) * (z ^ n) ^ 2) / (1 + (a : ℂ) * z ^ n) := by
    rw [blaschkeTerm_eq_div, div_sub' hden_ne]
    dsimp [P]; congr 1; ring
  have h1a2_eq : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith)]
  have h1a2_norm : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ ≤ 1 := by rw [h1a2_eq]; nlinarith
  have hP_norm : ‖P‖ ≤ 1 := by
    dsimp [P]
    calc
      ‖(a : ℂ) + (1 - (a : ℂ) ^ 2) * z ^ n‖
          ≤ ‖(a : ℂ)‖ + ‖(1 : ℂ) - (a : ℂ) ^ 2‖ * ‖z ^ n‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
      _ ≤ a + (1 - a ^ 2) * (1 / 2) := by
            rw [Complex.norm_real, Real.norm_of_nonneg ha0.le, h1a2_eq]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left hzn_half (by nlinarith)) a
      _ ≤ 1 := by nlinarith [sq_nonneg (1 - a)]
  have h1 : ‖blaschkeTerm a n z - P‖ ≤ 2 * ‖z‖ ^ (2 * n) := by
    rw [hdiff1, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha0.le, norm_pow, norm_pow, ← pow_mul, mul_comm n 2]
    have hnum : a * ‖(1 : ℂ) - (a : ℂ) ^ 2‖ * ‖z‖ ^ (2 * n) ≤ 1 * 1 * ‖z‖ ^ (2 * n) := by
      gcongr
    calc
      a * ‖(1 : ℂ) - (a : ℂ) ^ 2‖ * ‖z‖ ^ (2 * n) / ‖1 + (a : ℂ) * z ^ n‖
          ≤ (1 * 1 * ‖z‖ ^ (2 * n)) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
      _ = 2 * ‖z‖ ^ (2 * n) := by ring
  have h2 : ‖blaschkeTerm a n z ^ m - P ^ m‖ ≤ 2 * (m : ℝ) * ‖z‖ ^ (2 * n) :=
    (norm_pow_sub_pow_le (norm_blaschkeTerm_lt_one ha0 ha1 hn hz_ball).le hP_norm m).trans
      ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)).trans_eq (by ring))
  have ha_norm : ‖(a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]; exact ha1.le
  have h3 : ‖P ^ m - ((a : ℂ) ^ m + ((m : ℂ) * (a : ℂ) ^ (m - 1) * (1 - (a : ℂ) ^ 2)) * z ^ n)‖ ≤
      (m : ℝ) ^ 2 * ‖z‖ ^ (2 * n) := by
    have hlin := norm_affine_pow_sub_linear_le ha_norm h1a2_norm hP_norm hm (w := z ^ n)
    have hzn2 : ‖z ^ n‖ ^ 2 = ‖z‖ ^ (2 * n) := by rw [norm_pow, ← pow_mul, mul_comm n 2]
    dsimp [P]
    rw [hzn2] at hlin
    exact hlin
  calc
    ‖blaschkeTerm a n z ^ m -
        ((a : ℂ) ^ m + ((m : ℂ) * (a : ℂ) ^ (m - 1) * (1 - (a : ℂ) ^ 2)) * z ^ n)‖
        ≤ ‖blaschkeTerm a n z ^ m - P ^ m‖ +
          ‖P ^ m - ((a : ℂ) ^ m + ((m : ℂ) * (a : ℂ) ^ (m - 1) * (1 - (a : ℂ) ^ 2)) * z ^ n)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * (m : ℝ) * ‖z‖ ^ (2 * n) + (m : ℝ) ^ 2 * ‖z‖ ^ (2 * n) := add_le_add h2 h3
    _ = (2 * (m : ℝ) + (m : ℝ) ^ 2) * ‖z‖ ^ (2 * n) := by ring

/-- Telescoping difference bound `‖∏' j, u j - ∏' j, v j‖ ≤ ∑' j, ‖u j - v j‖` for contractive
sequences. -/
theorem norm_tprod_sub_tprod_le {u v : ℕ → ℂ} (hu_bd : ∀ j : ℕ, ‖u j‖ ≤ 1)
    (hv_bd : ∀ j : ℕ, ‖v j‖ ≤ 1) (hu : Multipliable u) (hv : Multipliable v)
    (hsum : Summable (fun j : ℕ ↦ ‖u j - v j‖)) :
    ‖∏' j : ℕ, u j - ∏' j : ℕ, v j‖ ≤ ∑' j : ℕ, ‖u j - v j‖ := by
  have hfin : ∀ N : ℕ,
      ‖∏ j ∈ Finset.range N, u j - ∏ j ∈ Finset.range N, v j‖ ≤
        ∑ j ∈ Finset.range N, ‖u j - v j‖ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      have hid : (∏ j ∈ Finset.range N, u j) * u N - (∏ j ∈ Finset.range N, v j) * v N =
          (∏ j ∈ Finset.range N, u j - ∏ j ∈ Finset.range N, v j) * u N +
          (∏ j ∈ Finset.range N, v j) * (u N - v N) := by ring
      have hv_prod : ‖∏ j ∈ Finset.range N, v j‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hv_bd j
      rw [hid]
      calc
        ‖(∏ j ∈ Finset.range N, u j - ∏ j ∈ Finset.range N, v j) * u N +
            (∏ j ∈ Finset.range N, v j) * (u N - v N)‖
            ≤ ‖(∏ j ∈ Finset.range N, u j - ∏ j ∈ Finset.range N, v j) * u N‖ +
              ‖(∏ j ∈ Finset.range N, v j) * (u N - v N)‖ := norm_add_le _ _
        _ ≤ (∑ j ∈ Finset.range N, ‖u j - v j‖) * 1 + 1 * ‖u N - v N‖ := by
              rw [norm_mul, norm_mul]
              exact add_le_add (mul_le_mul ih (hu_bd N) (norm_nonneg _) (Finset.sum_nonneg
                fun _ _ ↦ norm_nonneg _)) (mul_le_mul_of_nonneg_right hv_prod (norm_nonneg _))
        _ = (∑ j ∈ Finset.range N, ‖u j - v j‖) + ‖u N - v N‖ := by ring
  exact le_of_tendsto_of_tendsto (hu.hasProd.tendsto_prod_nat.sub hv.hasProd.tendsto_prod_nat).norm
    hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)

private lemma hasProdUniformlyOn_blaschke_tail {a : ℕ → ℝ} {n : ℕ → ℕ}
    (ha0 : ∀ k : ℕ, 0 < a k) (ha1 : ∀ k : ℕ, a k < 1) (hn : ∀ k : ℕ, 1 ≤ n k)
    (hsum : Summable (fun k : ℕ ↦ 1 - a k)) (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasProdUniformlyOn (fun j : ℕ ↦ fun z : ℂ ↦ blaschkeTerm (a (m + j)) (n (m + j)) z)
      (fun z : ℂ ↦ ∏' j : ℕ, blaschkeTerm (a (m + j)) (n (m + j)) z)
      (Metric.closedBall (0 : ℂ) r) := by
  have hsum_shift : Summable (fun j : ℕ ↦ (2 / (1 - r)) * (1 - a (m + j))) :=
    ((summable_nat_add_iff m).mpr hsum).congr (fun j ↦ by rw [add_comm]) |>.mul_left (2 / (1 - r))
  have hprod := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun j : ℕ ↦ fun z : ℂ ↦ blaschkeTerm (a (m + j)) (n (m + j)) z - 1)
    (isCompact_closedBall (0 : ℂ) r) hsum_shift
    (Eventually.of_forall fun j z hz ↦
      norm_blaschkeTerm_sub_one_le (ha0 (m + j)) (ha1 (m + j)) (hn (m + j)) hr0 hr1 hz)
    fun j ↦ (((differentiableOn_blaschkeTerm_ball (ha0 (m + j)) (ha1 (m + j)) (n (m + j))).mono
      (closedBall_subset_ball hr1)).sub (differentiableOn_const (1 : ℂ))).continuousOn
  simpa only [add_sub_cancel] using hprod

/-- Holomorphy of tail infinite Blaschke products on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_tprod_blaschke_tail {a : ℕ → ℝ} {n : ℕ → ℕ}
    (ha0 : ∀ k : ℕ, 0 < a k) (ha1 : ∀ k : ℕ, a k < 1) (hn : ∀ k : ℕ, 1 ≤ n k)
    (hsum : Summable (fun k : ℕ ↦ 1 - a k)) (m : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∏' j : ℕ, blaschkeTerm (a (m + j)) (n (m + j)) z)
      (Metric.ball (0 : ℂ) 1) := by
  have hloc : HasProdLocallyUniformlyOn
      (fun j : ℕ ↦ fun z : ℂ ↦ blaschkeTerm (a (m + j)) (n (m + j)) z)
      (fun z : ℂ ↦ ∏' j : ℕ, blaschkeTerm (a (m + j)) (n (m + j)) z)
      (Metric.ball (0 : ℂ) 1) := by
    refine hasProdLocallyUniformlyOn_of_of_forall_exists_nhds fun x hx ↦ ?_
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    let r : ℝ := (‖x‖ + 1) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hxr : ‖x‖ < r := by dsimp [r]; linarith
    refine ⟨Metric.closedBall (0 : ℂ) r,
      nhdsWithin_le_nhds (Filter.mem_of_superset (Metric.ball_mem_nhds x (sub_pos.mpr hxr))
        fun y hy ↦ mem_closedBall_zero_iff.mpr ?_),
      hasProdUniformlyOn_blaschke_tail ha0 ha1 hn hsum m hr0 hr1⟩
    rw [mem_ball, dist_eq_norm] at hy
    calc
      ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
      _ ≤ ‖x‖ + (r - ‖x‖) := add_le_add_right hy.le _
      _ = r := by ring
  refine hloc.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
    (Eventually.of_forall fun N ↦ ?_) isOpen_ball
  exact differentiableOn_finset_prod _ _ fun j _ ↦
    differentiableOn_blaschkeTerm_ball (ha0 (m + j)) (ha1 (m + j)) (n (m + j))

/-- Pointwise multipliability of tail infinite Blaschke products on `Metric.ball (0 : ℂ) 1`. -/
theorem multipliable_tprod_blaschke_tail {a : ℕ → ℝ} {n : ℕ → ℕ}
    (ha0 : ∀ k : ℕ, 0 < a k) (ha1 : ∀ k : ℕ, a k < 1) (hn : ∀ k : ℕ, 1 ≤ n k)
    (hsum : Summable (fun k : ℕ ↦ 1 - a k)) (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Multipliable (fun j : ℕ ↦ blaschkeTerm (a (m + j)) (n (m + j)) z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
  exact ((hasProdUniformlyOn_blaschke_tail ha0 ha1 hn hsum m (norm_nonneg z) hz_lt).hasProd
    hz_mem).multipliable

/-- Unit-disc bound `‖∏' j, blaschkeTerm (a (m + j)) (n (m + j)) z‖ ≤ 1` for tail infinite Blaschke
products. -/
theorem norm_tprod_blaschke_tail_le_one {a : ℕ → ℝ} {n : ℕ → ℕ}
    (ha0 : ∀ k : ℕ, 0 < a k) (ha1 : ∀ k : ℕ, a k < 1) (hn : ∀ k : ℕ, 1 ≤ n k)
    (hsum : Summable (fun k : ℕ ↦ 1 - a k)) (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖∏' j : ℕ, blaschkeTerm (a (m + j)) (n (m + j)) z‖ ≤ 1 := by
  have hmul := multipliable_tprod_blaschke_tail ha0 ha1 hn hsum m hz
  refine le_of_tendsto' hmul.hasProd.tendsto_prod_nat.norm fun N ↦ ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _)
    fun j _ ↦ (norm_blaschkeTerm_lt_one (ha0 (m + j)) (ha1 (m + j)) (hn (m + j)) hz).le

/-- An infinite Blaschke product `∏' k, T_{a_k}(z^{n_k})` with `0 < a_k < 1`, `n_k ≥ 1`, and `∑ (1 -
a_k) < ∞` is a nonconstant holomorphic disc self-map. -/
theorem isNonconstantDiscSymbol_tprod_blaschke {a : ℕ → ℝ} {n : ℕ → ℕ}
    (ha0 : ∀ k : ℕ, 0 < a k) (ha1 : ∀ k : ℕ, a k < 1) (hn : ∀ k : ℕ, 1 ≤ n k)
    (hsum : Summable (fun k : ℕ ↦ 1 - a k)) :
    IsNonconstantDiscSymbol (fun z : ℂ ↦ ∏' k : ℕ, blaschkeTerm (a k) (n k) z) := by
  have h0_eq : (fun z : ℂ ↦ ∏' k : ℕ, blaschkeTerm (a k) (n k) z) =
      (fun z : ℂ ↦ ∏' j : ℕ, blaschkeTerm (a (0 + j)) (n (0 + j)) z) := by
    simp only [zero_add]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ∏' k : ℕ, blaschkeTerm (a k) (n k) z)
      (Metric.ball (0 : ℂ) 1) := by
    rw [h0_eq]; exact differentiableOn_tprod_blaschke_tail ha0 ha1 hn hsum 0
  have hmaps : Set.MapsTo (fun z : ℂ ↦ ∏' k : ℕ, blaschkeTerm (a k) (n k) z)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    dsimp only
    have hmul1 : Multipliable (fun j : ℕ ↦ blaschkeTerm (a (j + 1)) (n (j + 1)) z) := by
      have hm := multipliable_tprod_blaschke_tail ha0 ha1 hn hsum 1 hz
      exact hm.congr fun j ↦ by rw [show 1 + j = j + 1 by omega]
    have hsplit : ∏' k : ℕ, blaschkeTerm (a k) (n k) z =
        blaschkeTerm (a 0) (n 0) z * ∏' j : ℕ, blaschkeTerm (a (1 + j)) (n (1 + j)) z := by
      rw [tprod_eq_zero_mul' (f := fun j : ℕ ↦ blaschkeTerm (a j) (n j) z) hmul1]
      congr 1
      exact tprod_congr fun j ↦ by rw [show j + 1 = 1 + j by omega]
    rw [hsplit, norm_mul]
    calc
      ‖blaschkeTerm (a 0) (n 0) z‖ * ‖∏' j : ℕ, blaschkeTerm (a (1 + j)) (n (1 + j)) z‖
          ≤ ‖blaschkeTerm (a 0) (n 0) z‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_tprod_blaschke_tail_le_one ha0 ha1 hn hsum 1 hz)
              (norm_nonneg _)
      _ = ‖blaschkeTerm (a 0) (n 0) z‖ := mul_one _
      _ < 1 := norm_blaschkeTerm_lt_one (ha0 0) (ha1 0) (hn 0) hz
  refine ⟨⟨hdiff, hmaps⟩, ?_⟩
  let r₀ : ℝ := (a 0) ^ ((n 0 : ℝ)⁻¹)
  have hn0_pos : (0 : ℝ) < (n 0 : ℝ) := Nat.cast_pos.mpr (hn 0)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (ha0 0) _
  have hr₀_lt : r₀ < 1 := Real.rpow_lt_one (ha0 0).le (ha1 0) (inv_pos.mpr hn0_pos)
  let ω : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / (n 0 : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]
    rw [Complex.norm_exp]
    have hre : ((Real.pi : ℂ) * Complex.I / (n 0 : ℂ)).re = 0 := by
      have heq : (Real.pi : ℂ) * Complex.I / (n 0 : ℂ) =
          (((Real.pi / (n 0 : ℝ) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [heq]; simp
    rw [hre, Real.exp_zero]
  let z₀ : ℂ := (r₀ : ℂ) * ω
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    dsimp [z₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, hω_norm, mul_one]
    exact hr₀_lt
  have hz₀_pow : z₀ ^ (n 0) = -(a 0 : ℂ) := by
    dsimp [z₀, ω]
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (ha0 0).le,
      inv_mul_cancel₀ hn0_pos.ne', Real.rpow_one, ← Complex.exp_nat_mul]
    have harg : (n 0 : ℂ) * ((Real.pi : ℂ) * Complex.I / (n 0 : ℂ)) =
        (Real.pi : ℂ) * Complex.I :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (zero_lt_one.trans_le (hn 0)).ne')
    rw [harg, Complex.exp_pi_mul_I]
    ring
  have hφ₀_zero : blaschkeTerm (a 0) (n 0) z₀ = 0 := by
    rw [blaschkeTerm_apply, hz₀_pow, discAutMap_apply_neg_self]
  have hφ_z₀ : (∏' k : ℕ, blaschkeTerm (a k) (n k) z₀) = 0 := by
    have hmul : Multipliable (fun k : ℕ ↦ blaschkeTerm (a k) (n k) z₀) := by
      simpa only [zero_add] using multipliable_tprod_blaschke_tail ha0 ha1 hn hsum 0 hz₀_ball
    refine tendsto_nhds_unique hmul.hasProd.tendsto_prod_nat ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hN) hφ₀_zero).symm
  have hφ_zero : (∏' k : ℕ, blaschkeTerm (a k) (n k) 0) ≠ 0 := by
    have hcongr : (fun k : ℕ ↦ blaschkeTerm (a k) (n k) 0) =
        fun k : ℕ ↦ 1 + (((a k - 1 : ℝ) : ℂ)) := funext fun k ↦ by
      rw [blaschkeTerm_zero (a k) (hn k)]; push_cast; ring
    rw [hcongr]
    refine tprod_one_add_ne_zero_of_summable (fun k ↦ ?_) (hsum.congr fun k ↦ ?_)
    · have : 1 + (((a k - 1 : ℝ) : ℂ)) = (a k : ℂ) := by push_cast; ring
      rw [this]; exact Complex.ofReal_ne_zero.mpr (ha0 k).ne'
    · rw [Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr (ha1 k).le), neg_sub]
  refine ⟨z₀, hz₀_ball, ?_⟩
  dsimp only
  rw [hφ_z₀]
  exact hφ_zero.symm


end Papers.arxiv_2312_03482
