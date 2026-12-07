module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v5, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2312_08516.CaputoVolterra
public import Papers.arxiv_2312_08516.LinearVolterraFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Convergence Theory for the Shooting-Newton and Simplified Shooting-Newton Procedures

Establishes the local convergence, quadratic convergence, one-step linear convergence, simplified
iteration convergence, and sharpness results of Section 2 for `arXiv:2312.08516v5` under standard
Lean axioms:

- Pointwise Perron fixed-point theorem on `EuclideanSpace ℝ (Fin m)` via Schur-stable discrete
  operator norms, yielding local exponential convergence whenever the Jacobian at a fixed point has
  complex spectral radius strictly below `1`.
- Neighborhood determinant non-vanishing, matrix-inverse continuity/differentiability bridges,
  vanishing Fréchet derivative of `shootingNewtonMap` at a well-posed terminal root, and local
  exponential (and arbitrary-rate linear) convergence of Algorithm 1.
- Coordinate-slice second-order Taylor remainder formula via `sliceDerivPhi` and quadratic
  convergence of Algorithm 1 with sharp asymptotic `limsup` constant.
- Global existence, uniqueness, and exact one-step convergence of Algorithm 1 on non-autonomous
  affine-linear fractional problems in both Volterra flow and Caputo FDE-TVP formulations.
- Local exponential convergence of the simplified shooting-Newton procedure (Algorithm 2) and
  non-degenerate fractional-order sharpness counterexamples showing that neither one-step linear
  termination nor quadratic convergence holds in general for Algorithm 2.

## Main declarations

- `exists_nhds_exponential_convergence_of_hasFDerivAt_isSchurStable`,
  `exists_nhds_exponential_convergence_of_hasFDerivAt_spectralRadius_lt_one`.
- `exists_closedBall_det_ne_zero`, `hasFDerivAt_shootingNewtonMap_zero`,
  `shootingNewtonSeq_converges_of_perron`, `shootingNewtonSeq_contraction_of_perron`.
- `exists_sliceDerivPhi_taylor_remainder`, `shootingNewtonSeq_quadratic_step`,
  `shootingNewtonSeq_quadratic_convergence`.
- `shootingNewtonSeq_nonautoLinearFlow_one_step`,
  `shootingNewtonMap_of_isNonautoCaputoTVPSolution`.
- `hasFDerivAt_simplifiedShootingNewtonMap`,
  `simplifiedShootingNewtonSeq_converges_of_perron`,
  `simplifiedShootingNewton_remark3_sharpness`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v5`):
  - Remark 1 (`\label{wellposed}`, `\label{delta}`, lines 266–277):
    `exists_closedBall_det_ne_zero`, `continuousAt_inv_of_continuousAt`,
    `differentiableAt_inv_of_differentiableAt`.
  - Theorem 2 (`\label{perron}`, `\label{alg1}`, lines 302–315):
    `exists_nhds_exponential_convergence_of_hasFDerivAt_spectralRadius_lt_one`,
    `hasFDerivAt_shootingNewtonMap_zero`, `shootingNewtonSeq_converges_of_perron`,
    `shootingNewtonSeq_contraction_of_perron`.
  - Coordinate-slice Taylor expansion & Theorem 3 (`\label{quadratic}`, lines 320–350):
    `exists_sliceDerivPhi_taylor_remainder`, `shootingNewtonSeq_quadratic_step`,
    `shootingNewtonSeq_quadratic_convergence`.
  - Theorem 4 (`\label{linear}`, `\label{linp}`, lines 355–375):
    `existsUnique_nonautoLinearFlow_terminal_eq`, `shootingNewtonSeq_nonautoLinearFlow_one_step`,
    `shootingNewtonMap_of_isNonautoCaputoTVPSolution`.
  - Theorem 5 (`\label{perron1}`, `\label{alg2}`, lines 400–403) & Remark 3 (lines 406–408):
    `hasFDerivAt_simplifiedShootingNewtonMap`, `isWellPosedTVPRoot_of_spectralRadius_lt_one`,
    `simplifiedShootingNewtonSeq_converges_of_perron`,
    `simplifiedShootingNewton_remark3_sharpness`.
-/

public section

namespace Papers.arxiv_2312_08516

open Filter Finset MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### Pointwise Perron Fixed-Point Theorem -/

/-- Spectral-radius criterion for Schur stability across all dimensions `m : ℕ` (including
`m = 0`). -/
theorem isSchurStable_of_spectralRadius_lt_one {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ}
    (hr : spectralRadius ℂ (J.map Complex.ofRealHom) < 1) : J.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  by_contra! hle
  exact hμ (spectrum.mem_resolventSet_of_spectralRadius_lt (hr.trans_le (by exact_mod_cast hle)))

/-- Pointwise Perron fixed-point theorem under Schur stability (Lakshmikantham–Trigiante 1988,
Corollary 4.7.2): if `ρStar` is a fixed point of `Ψ` at which `Ψ` has Fréchet derivative
`Matrix.toEuclideanCLM J` for a Schur-stable matrix `J`, then the iterates `Ψ^[ℓ] ρ₀` converge
exponentially to `ρStar` on a closed ball around `ρStar`. -/
theorem exists_nhds_exponential_convergence_of_hasFDerivAt_isSchurStable {m : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρStar : EuclideanSpace ℝ (Fin m)} {J : Matrix (Fin m) (Fin m) ℝ}
    (hfp : Ψ ρStar = ρStar)
    (hderiv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) J) ρStar)
    (hJ : J.IsSchurStable) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
      ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
        (∀ ℓ : ℕ, ‖(Ψ^[ℓ] ρ₀) - ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
        Tendsto (fun ℓ ↦ Ψ^[ℓ] ρ₀) atTop (𝓝 ρStar) := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let L : E →L[ℝ] E := e J
  obtain ⟨M, hM_pos, γ₀, hγ₀, hpow_raw⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hJ
  have hpow : ∀ (k : ℕ) (v : E), ‖(L ^ k) v‖ ≤ M * γ₀ ^ k * ‖v‖ := by
    intro k v
    have h1 : (L ^ k) v = e (J ^ k) v := by rw [map_pow]
    have h2 : e (J ^ k) v = WithLp.toLp 2 ((J ^ k).mulVec v.ofLp) := by
      apply WithLp.ofLp_injective
      exact Matrix.ofLp_toEuclideanCLM (J ^ k) v
    rw [h1, h2]
    exact hpow_raw k v.ofLp
  let γ₁ : ℝ := (γ₀ + 1) / 2
  have hγ₁_gt : γ₀ < γ₁ := by dsimp [γ₁]; linarith [hγ₀.2]
  have hγ₁_pos : 0 < γ₁ := hγ₀.1.trans hγ₁_gt
  have hγ₁_lt : γ₁ < 1 := by dsimp [γ₁]; linarith [hγ₀.2]
  have hratio_nonneg : 0 ≤ γ₀ / γ₁ := div_nonneg hγ₀.1.le hγ₁_pos.le
  have hratio_lt : γ₀ / γ₁ < 1 := (div_lt_one hγ₁_pos).mpr hγ₁_gt
  have htend_K : Tendsto (fun k : ℕ ↦ γ₁ * M * (γ₀ / γ₁) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul (γ₁ * M)
  have hgap_pos : 0 < (1 - γ₁) / 4 := by linarith
  obtain ⟨K₀, hK₀⟩ :=
    (Metric.tendsto_nhds.mp htend_K ((1 - γ₁) / 4) hgap_pos).exists_forall_of_atTop
  let K : ℕ := K₀ + 1
  have hK_pos : 0 < K := Nat.succ_pos K₀
  have hK_small : γ₁ * M * (γ₀ / γ₁) ^ K ≤ (1 - γ₁) / 4 := by
    have hdist := hK₀ K (Nat.le_succ K₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  let N : E → ℝ := fun v ↦ ∑ k ∈ Finset.range K, (γ₁⁻¹) ^ k * ‖(L ^ k) v‖
  let C : ℝ := ∑ k ∈ Finset.range K, (γ₁⁻¹) ^ k * (M * γ₀ ^ k)
  have hC_pos : 0 < C := by
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK_pos
    have hγ₀_nn : 0 ≤ γ₀ := hγ₀.1.le
    have hle : (γ₁⁻¹) ^ 0 * (M * γ₀ ^ 0) ≤ C :=
      Finset.single_le_sum (f := fun k ↦ (γ₁⁻¹) ^ k * (M * γ₀ ^ k)) (fun k _ ↦ by positivity) h0
    have hM_le : M ≤ C := by simpa only [pow_zero, one_mul, mul_one] using hle
    exact hM_pos.trans_le hM_le
  have hN_lower : ∀ v : E, ‖v‖ ≤ N v := fun v ↦ by
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK_pos
    have hle : (γ₁⁻¹) ^ 0 * ‖(L ^ 0) v‖ ≤ N v :=
      Finset.single_le_sum (f := fun k ↦ (γ₁⁻¹) ^ k * ‖(L ^ k) v‖) (fun k _ ↦ by positivity) h0
    simpa [ContinuousLinearMap.one_def] using hle
  have hN_upper : ∀ v : E, N v ≤ C * ‖v‖ := fun v ↦ by
    dsimp only [N, C]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow k v) (by positivity)
  have hN_add : ∀ u w : E, N (u + w) ≤ N u + N w := fun u w ↦ by
    dsimp only [N]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_add, map_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  have hN_linear : ∀ v : E, N (L v) ≤ (γ₁ + (1 - γ₁) / 4) * N v := by
    intro v
    let f : ℕ → ℝ := fun k ↦ (γ₁⁻¹) ^ k * ‖(L ^ k) v‖
    have hshift : (∑ k ∈ Finset.range K, f k) + f K =
        (∑ k ∈ Finset.range K, f (k + 1)) + f 0 := by
      rw [← Finset.sum_range_succ, ← Finset.sum_range_succ']
    have hf_succ : (∑ k ∈ Finset.range K, f (k + 1)) = γ₁⁻¹ * N (L v) := by
      dsimp only [f, N]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hLk : (L ^ (k + 1)) v = (L ^ k) (L v) := by rw [pow_succ]; rfl
      rw [pow_succ', hLk, mul_assoc]
    have hf0 : 0 ≤ f 0 := by dsimp [f]; positivity
    have hinv_le : γ₁⁻¹ * N (L v) ≤ N v + (γ₁⁻¹) ^ K * ‖(L ^ K) v‖ := by
      dsimp only [f] at hshift
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinv_le hγ₁_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hγ₁_pos.ne', one_mul, mul_add] at hmul
    have htail : γ₁ * ((γ₁⁻¹) ^ K * ‖(L ^ K) v‖) ≤ ((1 - γ₁) / 4) * N v := by
      have h1 : γ₁ * ((γ₁⁻¹) ^ K * ‖(L ^ K) v‖) ≤
          (γ₁ * M * (γ₀ / γ₁) ^ K) * ‖v‖ := by
        calc γ₁ * ((γ₁⁻¹) ^ K * ‖(L ^ K) v‖)
            ≤ γ₁ * ((γ₁⁻¹) ^ K * (M * γ₀ ^ K * ‖v‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hpow K v) (by positivity)) hγ₁_pos.le
          _ = (γ₁ * M * (γ₀ / γ₁) ^ K) * ‖v‖ := by
              rw [div_pow, inv_pow, div_eq_mul_inv]; ring
      exact h1.trans ((mul_le_mul_of_nonneg_right hK_small (norm_nonneg v)).trans
        (mul_le_mul_of_nonneg_left (hN_lower v) (by positivity)))
    linarith
  let ε : ℝ := (1 - γ₁) / (4 * C)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have ho := hderiv.isLittleO.bound hε_pos
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp ho
  let δ₀ : ℝ := r / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hr_pos
  let γ : ℝ := γ₁ + (1 - γ₁) / 2
  have hγ_mem : γ ∈ Ioo (0 : ℝ) 1 := by
    dsimp [γ]; constructor <;> linarith
  have hstep : ∀ ξ : E, ‖ξ - ρStar‖ ≤ δ₀ → N (Ψ ξ - ρStar) ≤ γ * N (ξ - ρStar) := by
    intro ξ hξ
    have hξ_lt : ξ ∈ Metric.ball ρStar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hξ.trans_lt (half_lt_self hr_pos)
    have hrem_norm : ‖Ψ ξ - ρStar - L (ξ - ρStar)‖ ≤ ε * ‖ξ - ρStar‖ := by
      have hb := hr_ball ξ hξ_lt
      rwa [hfp] at hb
    have hsplit : Ψ ξ - ρStar = L (ξ - ρStar) + (Ψ ξ - ρStar - L (ξ - ρStar)) := by abel
    calc N (Ψ ξ - ρStar)
        ≤ N (L (ξ - ρStar)) + N (Ψ ξ - ρStar - L (ξ - ρStar)) := by
          nth_rw 1 [hsplit]; exact hN_add _ _
      _ ≤ (γ₁ + (1 - γ₁) / 4) * N (ξ - ρStar) + C * ‖Ψ ξ - ρStar - L (ξ - ρStar)‖ :=
          add_le_add (hN_linear _) (hN_upper _)
      _ ≤ (γ₁ + (1 - γ₁) / 4) * N (ξ - ρStar) + C * (ε * ‖ξ - ρStar‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hrem_norm hC_pos.le)
      _ = (γ₁ + (1 - γ₁) / 4) * N (ξ - ρStar) + ((1 - γ₁) / 4) * ‖ξ - ρStar‖ := by
          congr 1; dsimp [ε]; field_simp [hC_pos.ne']
      _ ≤ (γ₁ + (1 - γ₁) / 4) * N (ξ - ρStar) + ((1 - γ₁) / 4) * N (ξ - ρStar) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hN_lower _) (by positivity))
      _ = γ * N (ξ - ρStar) := by dsimp [γ]; ring
  let δ : ℝ := δ₀ / C
  have hδ_pos : 0 < δ := div_pos hδ₀_pos hC_pos
  refine ⟨δ, hδ_pos, C, hC_pos, γ, hγ_mem, fun ρ₀ hρ₀ ↦ ?_⟩
  have hN_init : N (ρ₀ - ρStar) ≤ δ₀ := by
    calc N (ρ₀ - ρStar) ≤ C * ‖ρ₀ - ρStar‖ := hN_upper _
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hρ₀ hC_pos.le
      _ = δ₀ := mul_div_cancel₀ δ₀ hC_pos.ne'
  have hiter_N : ∀ ℓ : ℕ, N ((Ψ^[ℓ] ρ₀) - ρStar) ≤ γ ^ ℓ * N (ρ₀ - ρStar) := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      have hpow_le_one : γ ^ ℓ ≤ 1 := pow_le_one₀ hγ_mem.1.le hγ_mem.2.le
      have hnorm_le : ‖(Ψ^[ℓ] ρ₀) - ρStar‖ ≤ δ₀ :=
        (hN_lower _).trans (ih.trans ((mul_le_of_le_one_left
          ((norm_nonneg _).trans (hN_lower _)) hpow_le_one).trans hN_init))
      rw [Function.iterate_succ_apply']
      calc N (Ψ (Ψ^[ℓ] ρ₀) - ρStar)
          ≤ γ * N ((Ψ^[ℓ] ρ₀) - ρStar) := hstep _ hnorm_le
        _ ≤ γ * (γ ^ ℓ * N (ρ₀ - ρStar)) := mul_le_mul_of_nonneg_left ih hγ_mem.1.le
        _ = γ ^ (ℓ + 1) * N (ρ₀ - ρStar) := by rw [← mul_assoc, ← pow_succ']
  have hbound : ∀ ℓ : ℕ, ‖(Ψ^[ℓ] ρ₀) - ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖ := fun ℓ ↦
    (hN_lower _).trans ((hiter_N ℓ).trans (by
      calc γ ^ ℓ * N (ρ₀ - ρStar)
          ≤ γ ^ ℓ * (C * ‖ρ₀ - ρStar‖) :=
            mul_le_mul_of_nonneg_left (hN_upper _) (pow_nonneg hγ_mem.1.le ℓ)
        _ = C * γ ^ ℓ * ‖ρ₀ - ρStar‖ := by ring))
  refine ⟨hbound, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have ht0 : Tendsto (fun ℓ : ℕ ↦ C * (γ ^ ℓ * ‖ρ₀ - ρStar‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2).mul_const
      ‖ρ₀ - ρStar‖).const_mul C
  exact ht0.congr fun ℓ ↦ by ring

/-- Pointwise Perron fixed-point theorem under the complex spectral-radius condition
`spectralRadius ℂ (J.map Complex.ofRealHom) < 1` (Lakshmikantham–Trigiante 1988,
Corollary 4.7.2). -/
theorem exists_nhds_exponential_convergence_of_hasFDerivAt_spectralRadius_lt_one {m : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρStar : EuclideanSpace ℝ (Fin m)} {J : Matrix (Fin m) (Fin m) ℝ}
    (hfp : Ψ ρStar = ρStar)
    (hderiv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) J) ρStar)
    (hr : spectralRadius ℂ (J.map Complex.ofRealHom) < 1) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
      ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
        (∀ ℓ : ℕ, ‖(Ψ^[ℓ] ρ₀) - ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
        Tendsto (fun ℓ ↦ Ψ^[ℓ] ρ₀) atTop (𝓝 ρStar) :=
  exists_nhds_exponential_convergence_of_hasFDerivAt_isSchurStable hfp hderiv
    (isSchurStable_of_spectralRadius_lt_one hr)

/-! ### Matrix Inverse Regularity and Local Convergence of Algorithm 1 -/

private lemma toEuclideanCLM_inv_apply_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.det ≠ 0) (w : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M⁻¹
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M w) = w := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  change (e M⁻¹ * e M) w = w
  rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), map_one]
  rfl

@[grind =] theorem shootingNewtonSeq_eq_iterate {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρ₀ : EuclideanSpace ℝ (Fin m)) (ℓ : ℕ) :
    shootingNewtonSeq yT ΦT η ρ₀ ℓ = (shootingNewtonMap yT ΦT η)^[ℓ] ρ₀ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [shootingNewtonSeq_succ, ih, Function.iterate_succ_apply']

@[grind =] theorem simplifiedShootingNewtonSeq_eq_iterate {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρ₀ : EuclideanSpace ℝ (Fin m)) (ℓ : ℕ) :
    simplifiedShootingNewtonSeq yT ΦHatT η ρ₀ ℓ =
      (simplifiedShootingNewtonMap yT ΦHatT η)^[ℓ] ρ₀ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [simplifiedShootingNewtonSeq_succ, ih, Function.iterate_succ_apply']

/-- Any root `yT ρStar = η` is a fixed point of `shootingNewtonMap`. -/
theorem shootingNewtonMap_fixedPoint {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)} (hyT : yT ρStar = η) :
    shootingNewtonMap yT ΦT η ρStar = ρStar := by
  simp [shootingNewtonMap_apply, hyT]

/-- Any root `yT ρStar = η` is a fixed point of `simplifiedShootingNewtonMap`. -/
theorem simplifiedShootingNewtonMap_fixedPoint {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)} (hyT : yT ρStar = η) :
    simplifiedShootingNewtonMap yT ΦHatT η ρStar = ρStar := by
  simp [simplifiedShootingNewtonMap_apply, hyT]

/-- Eventual determinant non-vanishing around a point where `ΦT` is continuous and nonsingular. -/
theorem eventually_det_ne_zero_of_continuousAt {m : ℕ}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {ρStar : EuclideanSpace ℝ (Fin m)}
    (hcont : ContinuousAt ΦT ρStar) (hdet : (ΦT ρStar).det ≠ 0) :
    ∀ᶠ ξ in 𝓝 ρStar, (ΦT ξ).det ≠ 0 := by
  have hdet_cont : ContinuousAt (fun ξ ↦ (ΦT ξ).det) ρStar :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hcont
  exact hdet_cont.eventually_ne hdet

/-- Closed-ball determinant stability around a well-posed terminal root: if `ΦT` is continuous at
`ρStar` and `(ΦT ρStar).det ≠ 0`, there exists `δ > 0` such that `‖ρStar - ρ‖ ≤ δ` implies
`(ΦT ρ).det ≠ 0`. -/
theorem exists_closedBall_det_ne_zero {m : ℕ}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {ρStar : EuclideanSpace ℝ (Fin m)}
    (hcont : ContinuousAt ΦT ρStar) (hdet : (ΦT ρStar).det ≠ 0) :
    ∃ δ > 0, ∀ ρ : EuclideanSpace ℝ (Fin m), ‖ρStar - ρ‖ ≤ δ → (ΦT ρ).det ≠ 0 := by
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_det_ne_zero_of_continuousAt hcont hdet)
  refine ⟨r / 2, half_pos hr_pos, fun ρ hρ ↦ hr_ball ρ ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  exact hρ.trans_lt (half_lt_self hr_pos)

/-- Continuity of the nonsingular matrix inverse `ξ ↦ (ΦT ξ)⁻¹` at `ρStar` when `ΦT` is
continuous at `ρStar` and `(ΦT ρStar).det ≠ 0`. -/
theorem continuousAt_inv_of_continuousAt {m : ℕ}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {ρStar : EuclideanSpace ℝ (Fin m)}
    (hcont : ContinuousAt ΦT ρStar) (hdet : (ΦT ρStar).det ≠ 0) :
    ContinuousAt (fun ξ ↦ (ΦT ξ)⁻¹) ρStar := by
  have hdet_cont : ContinuousAt (fun ξ ↦ (ΦT ξ).det) ρStar :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hcont
  have hadj_cont : ContinuousAt (fun ξ ↦ (ΦT ξ).adjugate) ρStar :=
    (Continuous.matrix_adjugate continuous_id).continuousAt.comp hcont
  have hinv_det : ContinuousAt (fun ξ ↦ ((ΦT ξ).det)⁻¹) ρStar := hdet_cont.inv₀ hdet
  refine (hinv_det.smul hadj_cont).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change (ΦT ξ).det⁻¹ • (ΦT ξ).adjugate = (ΦT ξ)⁻¹
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

/-- Differentiability of `ξ ↦ (ΦT ξ)⁻¹` at `ρStar` when `ΦT` is differentiable at `ρStar` and
`(ΦT ρStar).det ≠ 0`. -/
theorem differentiableAt_inv_of_differentiableAt {m : ℕ}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {ρStar : EuclideanSpace ℝ (Fin m)}
    (hdiff : DifferentiableAt ℝ ΦT ρStar) (hdet : (ΦT ρStar).det ≠ 0) :
    DifferentiableAt ℝ (fun ξ ↦ (ΦT ξ)⁻¹) ρStar := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hentry : ∀ i j : Fin m, DifferentiableAt ℝ (fun ξ ↦ ΦT ξ i j) ρStar := fun i j ↦
    differentiableAt_pi.mp ((hasFDerivAt_pi'.mp hdiff.hasFDerivAt i).differentiableAt) j
  have he_diff : DifferentiableAt ℝ (fun ξ ↦ e (ΦT ξ)) ρStar := by
    have hsum : (fun ξ ↦ e (ΦT ξ)) =
        fun ξ ↦ ∑ i : Fin m, ∑ j : Fin m, (ΦT ξ i j) • e (Matrix.single i j 1) := by
      ext ξ : 1
      nth_rw 1 [Matrix.matrix_eq_sum_single (ΦT ξ)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsingle : Matrix.single i j (ΦT ξ i j) =
          (ΦT ξ i j) • Matrix.single i j (1 : ℝ) := by ext r c; simp [Matrix.single]
      rw [hsingle, map_smul]
    rw [hsum]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hentry i j).smul_const _
  have hinv_e : (e (ΦT ρStar)).IsInvertible :=
    ⟨(ΦT ρStar).toEuclideanCLE hdet, (ΦT ρStar).coe_toEuclideanCLE hdet⟩
  have hmap_inv : DifferentiableAt ℝ ContinuousLinearMap.inverse (e (ΦT ρStar)) :=
    (hinv_e.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero
  let symmCLM : (E →L[ℝ] E) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := e.symm
      map_add' := map_add e.symm
      map_smul' := map_smul e.symm
      cont := Matrix.continuous_toEuclideanCLM_symm }
  have hinner : DifferentiableAt ℝ (ContinuousLinearMap.inverse ∘ fun ξ ↦ e (ΦT ξ)) ρStar :=
    hmap_inv.comp ρStar he_diff
  have hcomp : DifferentiableAt ℝ
      (⇑symmCLM ∘ (ContinuousLinearMap.inverse ∘ fun ξ ↦ e (ΦT ξ))) ρStar :=
    symmCLM.differentiableAt.comp ρStar hinner
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_det_ne_zero_of_continuousAt hdiff.continuousAt hdet] with ξ hξ
  have hiso : (e (ΦT ξ)).IsInvertible :=
    ⟨(ΦT ξ).toEuclideanCLE hξ, (ΦT ξ).coe_toEuclideanCLE hξ⟩
  have hinv_eq : (e (ΦT ξ)).inverse = e (ΦT ξ)⁻¹ := by
    ext v : 1
    exact hiso.inverse_apply_eq.mpr
      (Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hξ v).symm
  dsimp only [Function.comp_apply, symmCLM]
  change (ΦT ξ)⁻¹ = e.symm ((e (ΦT ξ)).inverse)
  rw [hinv_eq, StarAlgEquiv.symm_apply_apply]

private lemma hasFDerivAt_toEuclideanCLM_apply_sub {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {ρStar : EuclideanSpace ℝ (Fin m)}
    (hM : ContinuousAt M ρStar)
    (hy : HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A) ρStar) :
    HasFDerivAt
      (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (M ξ) (yT ξ - yT ρStar))
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (M ρStar * A)) ρStar := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have h1 : HasFDerivAt (fun ξ ↦ e (M ρStar) (yT ξ - yT ρStar))
      ((e (M ρStar)).comp (e A)) ρStar :=
    (e (M ρStar)).hasFDerivAt.comp ρStar (hy.sub_const (yT ρStar))
  have hmul : (e (M ρStar)).comp (e A) = e (M ρStar * A) := by
    change e (M ρStar) * e A = e (M ρStar * A)
    exact (map_mul e (M ρStar) A).symm
  have heM_cont : ContinuousAt (fun ξ ↦ e (M ξ)) ρStar :=
    Matrix.continuous_toEuclideanCLM.continuousAt.comp hM
  obtain ⟨C, hC_pos, hC_bound⟩ := hy.isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC_bound
  have hrem_deriv : HasFDerivAt
      (fun ξ ↦ (e (M ξ) - e (M ρStar)) (yT ξ - yT ρStar)) (0 : E →L[ℝ] E) ρStar := by
    rw [hasFDerivAt_iff_isLittleOTVS, Asymptotics.isLittleOTVS_iff_isLittleO]
    have ho : (fun ξ ↦ (e (M ξ) - e (M ρStar)) (yT ξ - yT ρStar)) =o[𝓝 ρStar]
        (fun ξ ↦ ξ - ρStar) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hsmall : ∀ᶠ ξ in 𝓝 ρStar, ‖e (M ξ) - e (M ρStar)‖ < c / C := by
        have ht : Tendsto (fun ξ ↦ e (M ξ)) (𝓝 ρStar) (𝓝 (e (M ρStar))) := heM_cont
        simpa [dist_eq_norm] using Metric.tendsto_nhds.mp ht (c / C) (div_pos hc hC_pos)
      filter_upwards [hsmall, hC_bound] with ξ hξ_M hξ_y
      calc ‖(e (M ξ) - e (M ρStar)) (yT ξ - yT ρStar)‖
          ≤ ‖e (M ξ) - e (M ρStar)‖ * ‖yT ξ - yT ρStar‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (c / C) * (C * ‖ξ - ρStar‖) :=
            mul_le_mul hξ_M.le hξ_y (norm_nonneg _) (div_pos hc hC_pos).le
        _ = c * ‖ξ - ρStar‖ := by field_simp [hC_pos.ne']
    simpa using ho
  have hsum := h1.add hrem_deriv
  rw [hmul, add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [sub_apply]
  abel

/-- At a well-posed terminal root `ρStar` where `yT` has Fréchet derivative `ΦT ρStar` and
`ξ ↦ (ΦT ξ)⁻¹` is continuous at `ρStar`, `ρStar` is a fixed point of `shootingNewtonMap` with
vanishing Fréchet derivative `0`. -/
theorem hasFDerivAt_shootingNewtonMap_zero {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)}
    (hroot : IsWellPosedTVPRoot yT ΦT η ρStar)
    (hy : HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)) ρStar)
    (hinv : ContinuousAt (fun ξ ↦ (ΦT ξ)⁻¹) ρStar) :
    shootingNewtonMap yT ΦT η ρStar = ρStar ∧
      HasFDerivAt (shootingNewtonMap yT ΦT η)
        (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) ρStar := by
  let E := EuclideanSpace ℝ (Fin m)
  rcases isWellPosedTVPRoot_iff.mp hroot with ⟨hyT, hdet⟩
  refine ⟨shootingNewtonMap_fixedPoint hyT, ?_⟩
  have hterm := hasFDerivAt_toEuclideanCLM_apply_sub hinv hy
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), map_one,
    ContinuousLinearMap.one_def, hyT] at hterm
  have hid : HasFDerivAt (fun ξ : E ↦ ξ) (ContinuousLinearMap.id ℝ E) ρStar :=
    hasFDerivAt_id (𝕜 := ℝ) ρStar
  have hsub := hid.sub hterm
  rw [sub_self] at hsub
  exact hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ξ ↦ shootingNewtonMap_apply yT ΦT η ξ)

/-- Local exponential convergence of the shooting-Newton procedure in a neighborhood of a
well-posed root `ρStar` when `yT` has Fréchet derivative `ΦT ρStar` and `ξ ↦ (ΦT ξ)⁻¹` is
differentiable at `ρStar`. -/
theorem shootingNewtonSeq_converges_of_perron {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)}
    (hroot : IsWellPosedTVPRoot yT ΦT η ρStar)
    (hy : HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)) ρStar)
    (hinv : DifferentiableAt ℝ (fun ξ ↦ (ΦT ξ)⁻¹) ρStar) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
      ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
        (∀ ℓ : ℕ, ‖shootingNewtonSeq yT ΦT η ρ₀ ℓ - ρStar‖ ≤ C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
        Tendsto (shootingNewtonSeq yT ΦT η ρ₀) atTop (𝓝 ρStar) := by
  obtain ⟨hfp, hderiv0⟩ := hasFDerivAt_shootingNewtonMap_zero hroot hy hinv.continuousAt
  have hderiv : HasFDerivAt (shootingNewtonMap yT ΦT η)
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) 0) ρStar := by simpa using hderiv0
  obtain ⟨δ, hδ, C, hC, γ, hγ, hconv⟩ :=
    exists_nhds_exponential_convergence_of_hasFDerivAt_isSchurStable hfp hderiv
      Matrix.isSchurStable_zero
  refine ⟨δ, hδ, C, hC, γ, hγ, fun ρ₀ hρ₀ ↦ ?_⟩
  rw [show shootingNewtonSeq yT ΦT η ρ₀ = fun ℓ ↦ (shootingNewtonMap yT ΦT η)^[ℓ] ρ₀ from
    funext (shootingNewtonSeq_eq_iterate _ _ _ _)]
  exact hconv ρ₀ hρ₀

/-- Arbitrary-rate linear contraction of `shootingNewtonSeq` near `ρStar`: because the Jacobian
of `shootingNewtonMap` vanishes at `ρStar`, for every `γ ∈ (0, 1)` there exists `δ > 0` on whose
closed ball around `ρStar` the iterates contract with unit prefactor `γ ^ ℓ`. -/
theorem shootingNewtonSeq_contraction_of_perron {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    (hroot : IsWellPosedTVPRoot yT ΦT η ρStar)
    (hy : HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)) ρStar)
    (hinv : DifferentiableAt ℝ (fun ξ ↦ (ΦT ξ)⁻¹) ρStar)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
      (∀ ℓ : ℕ, ‖shootingNewtonSeq yT ΦT η ρ₀ ℓ - ρStar‖ ≤ γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
      Tendsto (shootingNewtonSeq yT ΦT η ρ₀) atTop (𝓝 ρStar) := by
  obtain ⟨hfp, hderiv0⟩ := hasFDerivAt_shootingNewtonMap_zero hroot hy hinv.continuousAt
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hderiv0.isLittleO.bound hγ.1)
  refine ⟨r / 2, half_pos hr_pos, fun ρ₀ hρ₀ ↦ ?_⟩
  have hstep : ∀ ξ, ‖ξ - ρStar‖ ≤ r / 2 →
      ‖shootingNewtonMap yT ΦT η ξ - ρStar‖ ≤ γ * ‖ξ - ρStar‖ := by
    intro ξ hξ
    have hlt : ξ ∈ Metric.ball ρStar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hξ.trans_lt (half_lt_self hr_pos)
    have hb := hr_ball ξ hlt
    rw [hfp, zero_apply, sub_zero] at hb
    exact hb
  have hbound : ∀ ℓ : ℕ, ‖shootingNewtonSeq yT ΦT η ρ₀ ℓ - ρStar‖ ≤ γ ^ ℓ * ‖ρ₀ - ρStar‖ := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      have hle_rad : ‖shootingNewtonSeq yT ΦT η ρ₀ ℓ - ρStar‖ ≤ r / 2 :=
        ih.trans ((mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ hγ.1.le hγ.2.le)).trans hρ₀)
      rw [shootingNewtonSeq_succ]
      exact (hstep _ hle_rad).trans
        ((mul_le_mul_of_nonneg_left ih hγ.1.le).trans_eq (by rw [← mul_assoc, ← pow_succ']))
  refine ⟨hbound, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).mul_const ‖ρ₀ - ρStar‖

/-! ### Coordinate-Slice Taylor Remainder and Quadratic Convergence -/

/-- Coordinate-slice second-order Taylor formula along a segment in an open neighborhood `U`:
for each coordinate `i : Fin m` there exists `θ i ∈ [0, 1]` such that
`yT ρ = yT ρℓ + ΦT ρℓ (ρ - ρℓ) + (1 / 2) • sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • (ρ - ρℓ))
(ρ - ρℓ) (ρ - ρℓ)`. -/
theorem exists_sliceDerivPhi_taylor_remainder {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {ρℓ ρ : EuclideanSpace ℝ (Fin m)}
    (hU : IsOpen U) (hseg : segment ℝ ρℓ ρ ⊆ U)
    (hyT : ∀ ξ ∈ U, HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) ξ)
    (hΦT : ContDiffOn ℝ 1 (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) U) :
    ∃ θ : Fin m → ℝ, (∀ i : Fin m, θ i ∈ Icc (0 : ℝ) 1) ∧
      yT ρ = yT ρℓ + Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρℓ) (ρ - ρℓ) +
        (1 / 2 : ℝ) • sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • (ρ - ρℓ)) (ρ - ρℓ) (ρ - ρℓ) := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let ΦE : E → E →L[ℝ] E := fun ξ ↦ e (ΦT ξ)
  let v : E := ρ - ρℓ
  let γ : ℝ → E := fun s ↦ ρℓ + s • v
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := fun s hs ↦
    hseg ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, by ring, by
      dsimp only [γ, v]
      rw [sub_smul, one_smul, smul_sub]
      abel⟩
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add ρℓ
  have hcoord : ∀ i : Fin m, ∃ c ∈ Icc (0 : ℝ) 1,
      (yT ρ).ofLp i = (yT ρℓ).ofLp i + (ΦE ρℓ v).ofLp i +
        (1 / 2 : ℝ) * (fderiv ℝ ΦE (ρℓ + c • v) v v).ofLp i := by
    intro i
    let π : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    let evalV : (E →L[ℝ] E) →L[ℝ] ℝ := π.comp (ContinuousLinearMap.apply ℝ E v)
    let g : ℝ → ℝ := fun s ↦ π (yT (γ s))
    let g₁ : ℝ → ℝ := fun s ↦ evalV (ΦE (γ s))
    let g₂ : ℝ → ℝ := fun s ↦ evalV (fderiv ℝ ΦE (γ s) v)
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g₁ s) s := fun s hs ↦
      (π.hasFDerivAt.comp (γ s) (hyT (γ s) (hγ_mem s hs))).comp_hasDerivAt s (hγ_deriv s)
    have hg₁_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ s) s := fun s hs ↦ by
      have hΦ_diff : DifferentiableAt ℝ ΦE (γ s) :=
        (hΦT.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hγ_mem s hs))
      exact (evalV.hasFDerivAt.comp (γ s) hΦ_diff.hasFDerivAt).comp_hasDerivAt s (hγ_deriv s)
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    have hg₁_cont : ContinuousOn g₁ (Icc 0 1) :=
      fun s hs ↦ (hg₁_deriv s hs).continuousAt.continuousWithinAt
    let F : ℝ → ℝ := fun s ↦ g 1 - g s - (1 - s) * g₁ s
    let G : ℝ → ℝ := fun s ↦ (1 - s) ^ 2
    have hF_cont : ContinuousOn F (Icc 0 1) :=
      (continuousOn_const.sub hg_cont).sub ((continuousOn_const.sub continuousOn_id).mul hg₁_cont)
    have hG_cont : ContinuousOn G (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).pow 2
    have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (-(1 - s) * g₂ s) s := by
      intro s hs
      have h1s : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      have hprod := h1s.mul (hg₁_deriv s ⟨hs.1.le, hs.2.le⟩)
      have hsub := ((hasDerivAt_const s (g 1)).sub (hg_deriv s ⟨hs.1.le, hs.2.le⟩)).sub hprod
      exact hsub.congr_deriv (by ring)
    have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt G (-2 * (1 - s)) s := by
      intro s _
      have h1s : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact (h1s.pow 2).congr_deriv (by ring)
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F
      (fun s ↦ -(1 - s) * g₂ s) zero_lt_one hF_cont hF_deriv G
      (fun s ↦ -2 * (1 - s)) hG_cont hG_deriv
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
    have hcancel : (1 - c) * (2 * (g 1 - (g 0 + g₁ 0 + (1 / 2 : ℝ) * g₂ c))) = 0 := by
      dsimp only [F, G] at hratio
      linarith
    have heq_g : g 1 = g 0 + g₁ 0 + (1 / 2 : ℝ) * g₂ c := by
      rcases mul_eq_zero.mp hcancel with h0 | h0
      · exact absurd h0 h1c_pos.ne'
      · linarith
    refine ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
    have hγ0 : γ 0 = ρℓ := by simp [γ]
    have hγ1 : γ 1 = ρ := by dsimp [γ, v]; rw [one_smul]; abel
    dsimp only [g, g₁, g₂, evalV, π, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] at heq_g
    rw [hγ0, hγ1] at heq_g
    exact heq_g
  choose θ hθ_mem hθ_eq using hcoord
  refine ⟨θ, hθ_mem, ?_⟩
  apply WithLp.ofLp_injective
  ext i
  rw [WithLp.ofLp_add, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, sliceDerivPhi_apply_ofLp]
  exact hθ_eq i

/-- Single-step quadratic error representation and norm estimate for `shootingNewtonSeq` whenever
the segment between `ρ_ℓ` and `ρStar` lies in `U` and `det(ΦT ρ_ℓ) ≠ 0`. -/
theorem shootingNewtonSeq_quadratic_step {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {η ρStar ρ₀ : EuclideanSpace ℝ (Fin m)} {ℓ : ℕ}
    (hyStar : yT ρStar = η) (hU : IsOpen U)
    (hseg : segment ℝ (shootingNewtonSeq yT ΦT η ρ₀ ℓ) ρStar ⊆ U)
    (hdet : (ΦT (shootingNewtonSeq yT ΦT η ρ₀ ℓ)).det ≠ 0)
    (hyT : ∀ ξ ∈ U, HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) ξ)
    (hΦT : ContDiffOn ℝ 1 (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) U) :
    let ρℓ := shootingNewtonSeq yT ΦT η ρ₀ ℓ
    let eℓ := ρStar - ρℓ
    let eNext := ρStar - shootingNewtonSeq yT ΦT η ρ₀ (ℓ + 1)
    ∃ θ : Fin m → ℝ, (∀ i : Fin m, θ i ∈ Icc (0 : ℝ) 1) ∧
      eNext = -(1 / 2 : ℝ) • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρℓ)⁻¹
        (sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ) eℓ eℓ) ∧
      ‖eNext‖ ≤ ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρℓ)⁻¹‖ *
        ‖sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ)‖) * ‖eℓ‖ ^ 2 := by
  dsimp only
  set ρℓ := shootingNewtonSeq yT ΦT η ρ₀ ℓ
  set eℓ := ρStar - ρℓ
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  obtain ⟨θ, hθ_mem, htaylor⟩ := exists_sliceDerivPhi_taylor_remainder hU hseg hyT hΦT
  let rem := sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ) eℓ eℓ
  have hres : yT ρℓ - η = -(e (ΦT ρℓ) eℓ + (1 / 2 : ℝ) • rem) := by
    rw [← hyStar, htaylor]
    dsimp only [eℓ, rem]
    abel
  have heNext : ρStar - shootingNewtonSeq yT ΦT η ρ₀ (ℓ + 1) =
      -(1 / 2 : ℝ) • e (ΦT ρℓ)⁻¹ rem := by
    rw [shootingNewtonSeq_succ, shootingNewtonMap_apply]
    change ρStar - (ρℓ - e (ΦT ρℓ)⁻¹ (yT ρℓ - η)) = _
    rw [hres, map_neg, map_add, map_smul, toEuclideanCLM_inv_apply_self hdet eℓ]
    change ρStar - (ρℓ - -(eℓ + (1 / 2 : ℝ) • e (ΦT ρℓ)⁻¹ rem)) = _
    dsimp only [eℓ]
    rw [neg_smul]
    abel
  refine ⟨θ, hθ_mem, heNext, ?_⟩
  rw [heNext, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hrem_le : ‖rem‖ ≤ ‖sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ)‖ * ‖eℓ‖ ^ 2 := by
    dsimp only [rem]
    calc ‖sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ) eℓ eℓ‖
        ≤ ‖sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ) eℓ‖ * ‖eℓ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ)‖ * ‖eℓ‖) * ‖eℓ‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ)‖ * ‖eℓ‖ ^ 2 := by ring
  calc (1 / 2 : ℝ) * ‖e (ΦT ρℓ)⁻¹ rem‖
      ≤ (1 / 2 : ℝ) * (‖e (ΦT ρℓ)⁻¹‖ * ‖rem‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (‖e (ΦT ρℓ)⁻¹‖ *
          (‖sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ)‖ * ‖eℓ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrem_le (norm_nonneg _)) (by positivity)
    _ = ((1 / 2 : ℝ) * ‖e (ΦT ρℓ)⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun i ↦ ρℓ + θ i • eℓ)‖) * ‖eℓ‖ ^ 2 := by ring

private lemma norm_sliceDerivPhi_sub_le {m : ℕ}
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (cols₁ cols₂ : Fin m → EuclideanSpace ℝ (Fin m)) :
    let ΦE := fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)
    ‖sliceDerivPhi ΦT cols₁ - sliceDerivPhi ΦT cols₂‖ ≤
      ∑ i : Fin m, ‖fderiv ℝ ΦE (cols₁ i) - fderiv ℝ ΦE (cols₂ i)‖ *
        ‖EuclideanSpace.single i (1 : ℝ)‖ := by
  let E := EuclideanSpace ℝ (Fin m)
  let ΦE := fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)
  let S : ℝ := ∑ i : Fin m, ‖fderiv ℝ ΦE (cols₁ i) - fderiv ℝ ΦE (cols₂ i)‖ *
    ‖EuclideanSpace.single i (1 : ℝ)‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hS_nonneg (norm_nonneg u)) fun v ↦ ?_
  let w : E := (sliceDerivPhi ΦT cols₁ - sliceDerivPhi ΦT cols₂) u v
  have hw_sum : w = ∑ i : Fin m, (w.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
    apply WithLp.ofLp_injective
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · symm
      change (w.ofLp j • Pi.single j (1 : ℝ)) j = w.ofLp j
      simp
    · intro i _ hij
      change (w.ofLp i • Pi.single i (1 : ℝ)) j = 0
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  calc ‖w‖ ≤ ∑ i : Fin m, ‖(w.ofLp i) • EuclideanSpace.single i (1 : ℝ)‖ := by
        nth_rw 1 [hw_sum]; exact norm_sum_le _ _
    _ = ∑ i : Fin m, ‖w.ofLp i‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
    _ ≤ ∑ i : Fin m,
          (‖fderiv ℝ ΦE (cols₁ i) - fderiv ℝ ΦE (cols₂ i)‖ * ‖u‖ * ‖v‖) *
            ‖EuclideanSpace.single i (1 : ℝ)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hcoord : w.ofLp i =
            ((fderiv ℝ ΦE (cols₁ i) - fderiv ℝ ΦE (cols₂ i)) u v).ofLp i := by
          dsimp only [w]
          simp only [sub_apply, WithLp.ofLp_sub, Pi.sub_apply, sliceDerivPhi_apply_ofLp]
          rfl
        rw [hcoord]
        exact (PiLp.norm_apply_le _ i).trans
          ((ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg v)))
    _ = S * ‖u‖ * ‖v‖ := by
        dsimp only [S]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic convergence of the shooting-Newton procedure: if `ΦT` is continuously differentiable
on an open neighborhood `U` of a well-posed terminal root `ρStar` and
`shootingNewtonSeq yT ΦT η ρ₀` converges to `ρStar`, then the error sequence
`e_ℓ = ρStar - ρ_ℓ` satisfies the exact slice-derivative quadratic recurrence eventually and its
quadratic error ratios satisfy
`limsup_{ℓ → ∞} (‖e_{ℓ + 1}‖ / ‖e_ℓ‖ ^ 2) ≤ (1 / 2) * ‖(ΦT ρStar)⁻¹‖ * ‖sliceDerivPhi ΦT
(fun _ ↦ ρStar)‖`. -/
theorem shootingNewtonSeq_quadratic_convergence {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {η ρStar ρ₀ : EuclideanSpace ℝ (Fin m)}
    (hroot : IsWellPosedTVPRoot yT ΦT η ρStar)
    (hU : IsOpen U) (hρStar : ρStar ∈ U)
    (hyT : ∀ ξ ∈ U, HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) ξ)
    (hΦT : ContDiffOn ℝ 1 (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) U)
    (hconv : Tendsto (shootingNewtonSeq yT ΦT η ρ₀) atTop (𝓝 ρStar)) :
    let ρseq := shootingNewtonSeq yT ΦT η ρ₀
    let err := fun ℓ : ℕ ↦ ρStar - ρseq ℓ
    (∀ᶠ ℓ in atTop, (ΦT (ρseq ℓ)).det ≠ 0) ∧
    ∃ θ : ℕ → Fin m → ℝ,
      (∀ (ℓ : ℕ) (i : Fin m), θ ℓ i ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ ℓ in atTop, err (ℓ + 1) =
        -(1 / 2 : ℝ) • Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT (ρseq ℓ))⁻¹
          (sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ) (err ℓ) (err ℓ))) ∧
      (∀ᶠ ℓ in atTop, ‖err (ℓ + 1)‖ ≤
        ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT (ρseq ℓ))⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ)‖) * ‖err ℓ‖ ^ 2) ∧
      Tendsto (fun ℓ ↦
          (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT (ρseq ℓ))⁻¹‖ *
            ‖sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ)‖)
        atTop
        (𝓝 ((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun _ ↦ ρStar)‖)) ∧
      Filter.limsup (fun ℓ : ℕ ↦ ((‖err (ℓ + 1)‖ / ‖err ℓ‖ ^ 2 : ℝ) : EReal)) atTop ≤
        (((1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun _ ↦ ρStar)‖ : ℝ) : EReal) := by
  classical
  dsimp only
  set ρseq := shootingNewtonSeq yT ΦT η ρ₀
  set err := fun ℓ : ℕ ↦ ρStar - ρseq ℓ
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let ΦE : E → E →L[ℝ] E := fun ξ ↦ e (ΦT ξ)
  rcases isWellPosedTVPRoot_iff.mp hroot with ⟨hyStar, hdetStar⟩
  have hΦT_cont : ContinuousAt ΦT ρStar := by
    have he_cont : ContinuousAt ΦE ρStar :=
      hΦT.continuousOn.continuousAt (hU.mem_nhds hρStar)
    exact (Matrix.continuous_toEuclideanCLM_symm.continuousAt.comp he_cont).congr
      (Filter.Eventually.of_forall fun ξ ↦ StarAlgEquiv.symm_apply_apply e (ΦT ξ))
  have hev_det : ∀ᶠ ℓ in atTop, (ΦT (ρseq ℓ)).det ≠ 0 :=
    hconv.eventually (eventually_det_ne_zero_of_continuousAt hΦT_cont hdetStar)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU ρStar hρStar
  have hev_ball : ∀ᶠ ℓ in atTop, ρseq ℓ ∈ Metric.ball ρStar r :=
    hconv.eventually (Metric.ball_mem_nhds ρStar hr_pos)
  let good : ℕ → Prop := fun ℓ ↦ ρseq ℓ ∈ Metric.ball ρStar r ∧ (ΦT (ρseq ℓ)).det ≠ 0
  have hev_good : ∀ᶠ ℓ in atTop, good ℓ := hev_ball.and hev_det
  have hgood_step : ∀ ℓ, good ℓ →
      ∃ θℓ : Fin m → ℝ, (∀ i : Fin m, θℓ i ∈ Icc (0 : ℝ) 1) ∧
        err (ℓ + 1) = -(1 / 2 : ℝ) • e (ΦT (ρseq ℓ))⁻¹
          (sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θℓ i • err ℓ) (err ℓ) (err ℓ)) ∧
        ‖err (ℓ + 1)‖ ≤ ((1 / 2 : ℝ) * ‖e (ΦT (ρseq ℓ))⁻¹‖ *
          ‖sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θℓ i • err ℓ)‖) * ‖err ℓ‖ ^ 2 := by
    intro ℓ ⟨hball, hdet⟩
    have hseg : segment ℝ (ρseq ℓ) ρStar ⊆ U :=
      ((convex_ball ρStar r).segment_subset hball (Metric.mem_ball_self hr_pos)).trans hr_sub
    exact shootingNewtonSeq_quadratic_step hyStar hU hseg hdet hyT hΦT
  let θ : ℕ → Fin m → ℝ := fun ℓ ↦
    if h : good ℓ then (hgood_step ℓ h).choose else fun _ ↦ 0
  have hθ_mem : ∀ (ℓ : ℕ) (i : Fin m), θ ℓ i ∈ Icc (0 : ℝ) 1 := by
    intro ℓ i
    dsimp only [θ]
    split_ifs with h
    · exact (hgood_step ℓ h).choose_spec.1 i
    · exact ⟨le_rfl, zero_le_one⟩
  have hev_eq : ∀ᶠ ℓ in atTop, err (ℓ + 1) =
      -(1 / 2 : ℝ) • e (ΦT (ρseq ℓ))⁻¹
        (sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ) (err ℓ) (err ℓ)) := by
    filter_upwards [hev_good] with ℓ hℓ
    dsimp only [θ]
    split_ifs
    exact (hgood_step ℓ hℓ).choose_spec.2.1
  have hev_norm : ∀ᶠ ℓ in atTop, ‖err (ℓ + 1)‖ ≤
      ((1 / 2 : ℝ) * ‖e (ΦT (ρseq ℓ))⁻¹‖ *
        ‖sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ)‖) * ‖err ℓ‖ ^ 2 := by
    filter_upwards [hev_good] with ℓ hℓ
    dsimp only [θ]
    split_ifs
    exact (hgood_step ℓ hℓ).choose_spec.2.2
  have herr_zero : Tendsto err atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ρStar)).sub hconv
    rwa [sub_self] at hsub
  have hcol_tendsto : ∀ i : Fin m,
      Tendsto (fun ℓ ↦ ρseq ℓ + θ ℓ i • err ℓ) atTop (𝓝 ρStar) := by
    intro i
    have hsmul_zero : Tendsto (fun ℓ ↦ θ ℓ i • err ℓ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_)
        (tendsto_zero_iff_norm_tendsto_zero.mp herr_zero)
      have hmem := hθ_mem ℓ i
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hmem.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hmem.2
    simpa using hconv.add hsmul_zero
  have hfderiv_cont : ContinuousAt (fderiv ℝ ΦE) ρStar :=
    (hΦT.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hρStar)
  have hslice_tendsto : Tendsto
      (fun ℓ ↦ sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ)) atTop
      (𝓝 (sliceDerivPhi ΦT (fun _ ↦ ρStar))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun ℓ ↦ norm_sliceDerivPhi_sub_le ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ) (fun _ ↦ ρStar)) ?_
    let fn : Fin m → ℕ → ℝ := fun i ℓ ↦
      ‖fderiv ℝ ΦE (ρseq ℓ + θ ℓ i • err ℓ) - fderiv ℝ ΦE ρStar‖ *
        ‖EuclideanSpace.single i (1 : ℝ)‖
    have hfn_zero : ∀ i ∈ (Finset.univ : Finset (Fin m)), Tendsto (fn i) atTop (𝓝 0) :=
      fun i _ ↦ by
        have ht := tendsto_iff_norm_sub_tendsto_zero.mp
          (hfderiv_cont.tendsto.comp (hcol_tendsto i))
        simpa [fn] using ht.mul_const ‖EuclideanSpace.single i (1 : ℝ)‖
    have hsum0 : ∀ s : Finset (Fin m), (∀ i ∈ s, Tendsto (fn i) atTop (𝓝 0)) →
        Tendsto (fun ℓ ↦ ∑ i ∈ s, fn i ℓ) atTop (𝓝 0) := by
      intro s
      refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih hs ↦ ?_
      have ha0 := hs a (Finset.mem_insert_self a s)
      have hs0 := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using ha0.add hs0
    exact hsum0 Finset.univ hfn_zero
  have hinv_tendsto : Tendsto (fun ℓ ↦ e (ΦT (ρseq ℓ))⁻¹) atTop (𝓝 (e (ΦT ρStar)⁻¹)) :=
    (Matrix.continuous_toEuclideanCLM.continuousAt.comp
      (continuousAt_inv_of_continuousAt hΦT_cont hdetStar)).tendsto.comp hconv
  let B : ℕ → ℝ := fun ℓ ↦
    (1 / 2 : ℝ) * ‖e (ΦT (ρseq ℓ))⁻¹‖ *
      ‖sliceDerivPhi ΦT (fun i ↦ ρseq ℓ + θ ℓ i • err ℓ)‖
  let BStar : ℝ := (1 / 2 : ℝ) * ‖e (ΦT ρStar)⁻¹‖ * ‖sliceDerivPhi ΦT (fun _ ↦ ρStar)‖
  have hB_tendsto : Tendsto B atTop (𝓝 BStar) :=
    ((tendsto_const_nhds.mul hinv_tendsto.norm).mul hslice_tendsto.norm)
  have hev_ratio : ∀ᶠ ℓ in atTop, ‖err (ℓ + 1)‖ / ‖err ℓ‖ ^ 2 ≤ B ℓ := by
    filter_upwards [hev_norm] with ℓ hℓ
    have hB_nonneg : 0 ≤ B ℓ := by dsimp [B]; positivity
    rcases eq_or_lt_of_le (sq_nonneg ‖err ℓ‖) with h0 | hpos
    · rw [← h0, div_zero]; exact hB_nonneg
    · exact (div_le_iff₀ hpos).mpr hℓ
  have hlimsup : Filter.limsup (fun ℓ : ℕ ↦ ((‖err (ℓ + 1)‖ / ‖err ℓ‖ ^ 2 : ℝ) : EReal)) atTop ≤
      (BStar : EReal) := by
    have hle_ereal : ∀ᶠ ℓ in atTop,
        ((‖err (ℓ + 1)‖ / ‖err ℓ‖ ^ 2 : ℝ) : EReal) ≤ (B ℓ : EReal) :=
      hev_ratio.mono fun ℓ hℓ ↦ EReal.coe_le_coe_iff.mpr hℓ
    exact (Filter.limsup_le_limsup hle_ereal).trans_eq (EReal.tendsto_coe.mpr hB_tendsto).limsup_eq
  exact ⟨hev_det, θ, hθ_mem, hev_eq, hev_norm, hB_tendsto, hlimsup⟩

/-! ### Exact One-Step Convergence on Affine-Linear Problems -/

/-- Global existence and uniqueness of the initial value `ρStar` solving the terminal condition
`nonautoLinearFlow α T A b ρStar T = η` when `det(linearVariationalMatrix α T A T) ≠ 0`. -/
theorem existsUnique_nonautoLinearFlow_terminal_eq {m : ℕ} {α T : ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin m)}
    (η : EuclideanSpace ℝ (Fin m)) (hα : 0 < α) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hdet : (linearVariationalMatrix α T A T).det ≠ 0) :
    ∃! ρStar : EuclideanSpace ℝ (Fin m), nonautoLinearFlow α T A b ρStar T = η := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let M := linearVariationalMatrix α T A T
  let y₀T := nonautoLinearFlow α T A b 0 T
  let ρStar := e M⁻¹ (η - y₀T)
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hval : ∀ ρ, nonautoLinearFlow α T A b ρ T = y₀T + e M ρ := fun ρ ↦ by
    have hsub := nonautoLinearFlow_sub_eq_linearVariationalMatrix (b := b) ρ 0 hα hT hA hb hT_mem
    rw [sub_zero] at hsub
    exact eq_add_of_sub_eq' hsub
  refine ⟨ρStar, ?_, fun ρ hρ ↦ ?_⟩
  · dsimp only
    rw [hval ρStar]
    dsimp only [ρStar]
    rw [Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet]
    abel
  · have h1 : e M ρ = η - y₀T := by rw [← hρ, hval ρ]; abel
    have h2 := congr_arg (e M⁻¹) h1
    rw [toEuclideanCLM_inv_apply_self hdet ρ] at h2
    exact h2

/-- For any non-autonomous affine-linear fractional problem on `[0, T]` with continuous `A, b` and
`det(linearVariationalMatrix α T A T) ≠ 0`, the shooting-Newton procedure reaches the unique
well-posed terminal root `ρStar` in a single iteration from every initial guess `ρ₀`. -/
theorem shootingNewtonSeq_nonautoLinearFlow_one_step {m : ℕ} {α T : ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin m)}
    (η : EuclideanSpace ℝ (Fin m)) (hα : 0 < α) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hdet : (linearVariationalMatrix α T A T).det ≠ 0) :
    let yT := fun ρ ↦ nonautoLinearFlow α T A b ρ T
    let ΦT := fun _ : EuclideanSpace ℝ (Fin m) ↦ linearVariationalMatrix α T A T
    let ρStar := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
      (linearVariationalMatrix α T A T)⁻¹ (η - nonautoLinearFlow α T A b 0 T)
    IsWellPosedTVPRoot yT ΦT η ρStar ∧
      (∀ ρ : EuclideanSpace ℝ (Fin m), yT ρ = η ↔ ρ = ρStar) ∧
      (∀ ρ₀ : EuclideanSpace ℝ (Fin m), shootingNewtonSeq yT ΦT η ρ₀ 1 = ρStar) ∧
      (∀ (ρ₀ : EuclideanSpace ℝ (Fin m)) {ℓ : ℕ}, 1 ≤ ℓ →
        shootingNewtonSeq yT ΦT η ρ₀ ℓ = ρStar) := by
  dsimp only
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let M := linearVariationalMatrix α T A T
  let yT := fun ρ ↦ nonautoLinearFlow α T A b ρ T
  let ΦT := fun _ : EuclideanSpace ℝ (Fin m) ↦ M
  let ρStar := e M⁻¹ (η - yT 0)
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hyStar : yT ρStar = η := by
    have hsub := nonautoLinearFlow_sub_eq_linearVariationalMatrix (b := b)
      ρStar 0 hα hT hA hb hT_mem
    rw [sub_zero] at hsub
    dsimp only [yT, ρStar] at hsub ⊢
    rw [eq_add_of_sub_eq' hsub,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet]
    abel
  have hroot : IsWellPosedTVPRoot yT ΦT η ρStar :=
    isWellPosedTVPRoot_iff.mpr ⟨hyStar, hdet⟩
  have hiff : ∀ ρ, yT ρ = η ↔ ρ = ρStar := by
    intro ρ
    refine ⟨fun hρ ↦ ?_, fun h ↦ h ▸ hyStar⟩
    have hsub := nonautoLinearFlow_sub_eq_linearVariationalMatrix (b := b)
      ρ ρStar hα hT hA hb hT_mem
    have hzero : e M (ρ - ρStar) = 0 := by
      dsimp only [yT] at hρ hyStar
      rw [← hsub, hρ, hyStar, sub_self]
    have hinv := congr_arg (e M⁻¹) hzero
    rw [toEuclideanCLM_inv_apply_self hdet, map_zero] at hinv
    exact sub_eq_zero.mp hinv
  have hone : ∀ ρ₀, shootingNewtonMap yT ΦT η ρ₀ = ρStar := by
    intro ρ₀
    have hsub := nonautoLinearFlow_sub_eq_linearVariationalMatrix (b := b)
      ρ₀ ρStar hα hT hA hb hT_mem
    have hdiff : yT ρ₀ - η = e M (ρ₀ - ρStar) := by
      rw [← hyStar]
      exact hsub
    rw [shootingNewtonMap_apply, hdiff, toEuclideanCLM_inv_apply_self hdet]
    abel
  have hseq1 : ∀ ρ₀, shootingNewtonSeq yT ΦT η ρ₀ 1 = ρStar := fun ρ₀ ↦ by
    rw [shootingNewtonSeq_succ, shootingNewtonSeq_zero, hone]
  refine ⟨hroot, hiff, hseq1, fun ρ₀ {ℓ} hℓ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  clear hℓ
  induction k with
  | zero => exact hseq1 ρ₀
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, shootingNewtonSeq_succ, ih,
      shootingNewtonMap_fixedPoint hyStar]

/-- Caputo FDE-TVP formulation of one-step linear shooting-Newton convergence: if `yStar` solves
the non-autonomous affine-linear Caputo FDE-TVP `yStar^(α) = A(t) yStar + b(t)` with
`yStar(T) = η` and `y₀` solves the Caputo FDE-IVP with `y₀(0) = ρ₀`, then one shooting-Newton
update from `(ρ₀, y₀(T))` recovers the exact unknown initial condition `yStar(0)`. -/
theorem shootingNewtonMap_of_isNonautoCaputoTVPSolution {m : ℕ} {α T : ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin m)}
    {η ρ₀ : EuclideanSpace ℝ (Fin m)} {yStar y₀ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hdet : (linearVariationalMatrix α T A T).det ≠ 0)
    (hyStar : IsNonautoCaputoTVPSolution α T (linearField A b) η yStar)
    (hyStar_diff : DifferentiableOn ℝ yStar (Ioo 0 T))
    (hyStar_int : IntegrableOn (deriv yStar) (Ioo 0 T))
    (hy₀ : IsNonautoCaputoIVPSolution α T (linearField A b) ρ₀ y₀)
    (hy₀_diff : DifferentiableOn ℝ y₀ (Ioo 0 T))
    (hy₀_int : IntegrableOn (deriv y₀) (Ioo 0 T)) :
    ρ₀ - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
      (linearVariationalMatrix α T A T)⁻¹ (y₀ T - η) = yStar 0 := by
  rcases isNonautoCaputoTVPSolution_iff.mp hyStar with ⟨hyStar_cont, hyStar_cap, hyStar_T⟩
  have hyStar_ivp : IsNonautoCaputoIVPSolution α T (linearField A b) (yStar 0) yStar :=
    isNonautoCaputoIVPSolution_iff.mpr ⟨hyStar_cont, hyStar_cap, rfl⟩
  have hyStar_volt := isNonautoVolterraIVPSolution_of_isNonautoCaputoIVPSolution
    hα0 hα1 hyStar_ivp hyStar_diff hyStar_int
  have hy₀_volt := isNonautoVolterraIVPSolution_of_isNonautoCaputoIVPSolution
    hα0 hα1 hy₀ hy₀_diff hy₀_int
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hyStar_flow : yStar T = nonautoLinearFlow α T A b (yStar 0) T :=
    (existsUnique_nonautoLinearVolterraIVPSolution (yStar 0) hα0 hT hA hb).2
      yStar hyStar_volt hT_mem
  have hy₀_flow : y₀ T = nonautoLinearFlow α T A b ρ₀ T :=
    (existsUnique_nonautoLinearVolterraIVPSolution ρ₀ hα0 hT hA hb).2 y₀ hy₀_volt hT_mem
  have hsub := nonautoLinearFlow_sub_eq_linearVariationalMatrix (b := b)
    ρ₀ (yStar 0) hα0 hT hA hb hT_mem
  rw [hy₀_flow, ← hyStar_T, hyStar_flow, hsub, toEuclideanCLM_inv_apply_self hdet]
  abel

/-! ### Convergence and Sharpness of the Simplified Shooting-Newton Iteration -/

/-- At any terminal root `yT ρStar = η` where `yT` has Fréchet derivative `ΦT ρStar` and
`ξ ↦ (ΦHatT ξ)⁻¹` is continuous at `ρStar`, `ρStar` is a fixed point of
`simplifiedShootingNewtonMap` with Fréchet derivative `1 - (ΦHatT ρStar)⁻¹ * ΦT ρStar`. -/
theorem hasFDerivAt_simplifiedShootingNewtonMap {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)}
    (hyT : yT ρStar = η)
    (hy : HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)) ρStar)
    (hHat_inv : ContinuousAt (fun ξ ↦ (ΦHatT ξ)⁻¹) ρStar) :
    simplifiedShootingNewtonMap yT ΦHatT η ρStar = ρStar ∧
      HasFDerivAt (simplifiedShootingNewtonMap yT ΦHatT η)
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
          (1 - (ΦHatT ρStar)⁻¹ * ΦT ρStar)) ρStar := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  refine ⟨simplifiedShootingNewtonMap_fixedPoint hyT, ?_⟩
  have hterm := hasFDerivAt_toEuclideanCLM_apply_sub hHat_inv hy
  rw [hyT] at hterm
  have hid : HasFDerivAt (fun ξ : E ↦ ξ) (e 1) ρStar := by
    rw [map_one, ContinuousLinearMap.one_def]
    exact hasFDerivAt_id (𝕜 := ℝ) ρStar
  have hsub := hid.sub hterm
  rw [← map_sub] at hsub
  exact hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ξ ↦ simplifiedShootingNewtonMap_apply yT ΦHatT η ξ)

/-- If `yT ρStar = η` and the simplified Newton iteration matrix `1 - (ΦHatT ρStar)⁻¹ * ΦT ρStar`
has complex spectral radius strictly less than `1`, then `det(ΦT ρStar) ≠ 0`, so `ρStar` is
automatically a well-posed terminal root. -/
theorem isWellPosedTVPRoot_of_spectralRadius_lt_one {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)}
    (hyT : yT ρStar = η)
    (hr : spectralRadius ℂ ((1 - (ΦHatT ρStar)⁻¹ * ΦT ρStar).map Complex.ofRealHom) < 1) :
    IsWellPosedTVPRoot yT ΦT η ρStar := by
  rw [isWellPosedTVPRoot_iff]
  refine ⟨hyT, ?_⟩
  let J : Matrix (Fin m) (Fin m) ℝ := 1 - (ΦHatT ρStar)⁻¹ * ΦT ρStar
  have hJ : J.IsSchurStable := isSchurStable_of_spectralRadius_lt_one hr
  have hspec := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hJ
  intro hdet0
  have h1J_eq : 1 - J = (ΦHatT ρStar)⁻¹ * ΦT ρStar := sub_sub_cancel _ _
  have hdet_prod : (1 - J).det = 0 := by rw [h1J_eq, Matrix.det_mul, hdet0, mul_zero]
  have hmap : algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) 1 - J.map Complex.ofRealHom =
      (Complex.ofRealHom.mapMatrix) (1 - J) := by
    rw [map_one, map_sub, map_one, RingHom.mapMatrix_apply]
  have hnot_unit : ¬IsUnit
      (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) 1 - J.map Complex.ofRealHom) := by
    rw [hmap, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, hdet_prod, map_zero]
    exact not_isUnit_zero
  have hmem : (1 : ℂ) ∈ spectrum ℂ (J.map Complex.ofRealHom) :=
    spectrum.mem_iff.mpr hnot_unit
  have hlt := hspec 1 hmem
  norm_num at hlt

/-- Local exponential convergence of the simplified shooting-Newton procedure:
if `yT ρStar = η`, `yT` has Fréchet derivative `ΦT ρStar` at `ρStar`, `ΦHatT` is continuous and
nonsingular at `ρStar`, and `spectralRadius ℂ (1 - (ΦHatT ρStar)⁻¹ * ΦT ρStar) < 1`, then `ΦHatT`
is nonsingular near `ρStar`, `ρStar` is a well-posed terminal root, and
`simplifiedShootingNewtonSeq` converges exponentially to `ρStar` on a closed ball around `ρStar`. -/
theorem simplifiedShootingNewtonSeq_converges_of_perron {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)}
    (hyT : yT ρStar = η)
    (hy : HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ρStar)) ρStar)
    (hHat_cont : ContinuousAt ΦHatT ρStar)
    (hHat_det : (ΦHatT ρStar).det ≠ 0)
    (hr : spectralRadius ℂ ((1 - (ΦHatT ρStar)⁻¹ * ΦT ρStar).map Complex.ofRealHom) < 1) :
    IsWellPosedTVPRoot yT ΦT η ρStar ∧
      (∀ᶠ ξ in 𝓝 ρStar, (ΦHatT ξ).det ≠ 0) ∧
      ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ρ₀ : EuclideanSpace ℝ (Fin m), ‖ρ₀ - ρStar‖ ≤ δ →
          (∀ ℓ : ℕ, ‖simplifiedShootingNewtonSeq yT ΦHatT η ρ₀ ℓ - ρStar‖ ≤
            C * γ ^ ℓ * ‖ρ₀ - ρStar‖) ∧
          Tendsto (simplifiedShootingNewtonSeq yT ΦHatT η ρ₀) atTop (𝓝 ρStar) := by
  have hwp := isWellPosedTVPRoot_of_spectralRadius_lt_one hyT hr
  have hev_det := eventually_det_ne_zero_of_continuousAt hHat_cont hHat_det
  have hHat_inv := continuousAt_inv_of_continuousAt hHat_cont hHat_det
  obtain ⟨hfp, hderiv⟩ := hasFDerivAt_simplifiedShootingNewtonMap hyT hy hHat_inv
  obtain ⟨δ, hδ, C, hC, γ, hγ, hconv⟩ :=
    exists_nhds_exponential_convergence_of_hasFDerivAt_spectralRadius_lt_one hfp hderiv hr
  refine ⟨hwp, hev_det, δ, hδ, C, hC, γ, hγ, fun ρ₀ hρ₀ ↦ ?_⟩
  rw [show simplifiedShootingNewtonSeq yT ΦHatT η ρ₀ =
      fun ℓ ↦ (simplifiedShootingNewtonMap yT ΦHatT η)^[ℓ] ρ₀ from
    funext (simplifiedShootingNewtonSeq_eq_iterate _ _ _ _)]
  exact hconv ρ₀ hρ₀

/-- For the constant identity matrix field `A ≡ 1` of any dimension `m : ℕ`, order `α > 0`, and
horizon `T ≥ 0`, `linearVariationalMatrix α T (fun _ ↦ 1) T` is a positive scalar multiple of the
identity matrix with strictly positive determinant. -/
theorem det_linearVariationalMatrix_const_one_pos {m : ℕ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) :
    (∃ c : ℝ, 0 < c ∧
      linearVariationalMatrix α T (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) T =
        c • (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
    0 < (linearVariationalMatrix α T (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) T).det := by
  let A₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Φ₁ := linearVariationalMatrix α T A₁
  obtain ⟨hΦ₁_cont, hΦ₁_eq⟩ := isLinearVolterraVariationalSolution_iff.mp
    (existsUnique_linearVolterraVariationalSolution (A := A₁) hα hT continuousOn_const).1
  let φ : ℝ → ℝ := fun t ↦ Φ₁ t 0 0
  have hproj00 : Continuous fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0 :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    hproj00.continuousOn.comp hΦ₁_cont (mapsTo_image _ _)
  have hφ_eq : ∀ t ∈ Icc 0 T, φ t = 1 + riemannLiouvilleIntegral α 0 φ t := by
    intro t ht
    have hpt := congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (hΦ₁_eq t ht)
    dsimp only [Φ₁, A₁] at hpt
    rw [Matrix.add_apply, Matrix.one_apply_eq, matrixRLIntegral_apply] at hpt
    simpa only [one_mul] using hpt
  have hφ_pos : ∀ t ∈ Icc 0 T, 0 < φ t := by
    by_contra! hnot
    obtain ⟨t₁, ht₁, hφ_nonpos⟩ := hnot
    let ψ : ℝ → ℝ := fun t ↦ φ (Set.projIcc 0 T hT t)
    have hψ_cont : Continuous ψ :=
      hφ_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
        fun t ↦ (Set.projIcc 0 T hT t).2
    let S : Set ℝ := Icc 0 T ∩ {t : ℝ | ψ t ≤ 0}
    have hS_compact : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_le hψ_cont continuous_const)
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, by dsimp [ψ]; rwa [Set.projIcc_of_mem hT ht₁]⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_compact.sInf_mem hS_ne
    have ht₀_Icc : t₀ ∈ Icc 0 T := ht₀_mem.1
    have hφ_t₀ : φ t₀ ≤ 0 := by
      have h := ht₀_mem.2
      dsimp [ψ] at h
      rwa [Set.projIcc_of_mem hT ht₀_Icc] at h
    have hφ0 : φ 0 = 1 := by
      rw [hφ_eq 0 ⟨le_rfl, hT⟩, riemannLiouvilleIntegral_same, add_zero]
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h0 ↦ by
      rw [← h0, hφ0] at hφ_t₀
      norm_num at hφ_t₀
    have hpos_lt : ∀ x ∈ Ioo 0 t₀, 0 ≤ φ x := by
      intro x hx
      have hx_Icc : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le.trans ht₀_Icc.2⟩
      have hbdd : BddBelow S := ⟨0, fun y hy ↦ hy.1.1⟩
      have hx_not_S : x ∉ S := fun hmem ↦ by
        linarith [hx.2, csInf_le hbdd hmem]
      have hgt : 0 < ψ x := not_le.mp fun hle ↦ hx_not_S ⟨hx_Icc, hle⟩
      dsimp [ψ] at hgt
      rw [Set.projIcc_of_mem hT hx_Icc] at hgt
      exact hgt.le
    have hrl_nonneg : 0 ≤ riemannLiouvilleIntegral α 0 φ t₀ := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
      have htx : 0 < t₀ - x := sub_pos.mpr hx.2
      have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      rw [smul_eq_mul]
      exact mul_nonneg (by positivity) (hpos_lt x hx)
    linarith [hφ_eq t₀ ht₀_Icc]
  let Φm : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ φ t • 1
  have hΦm_sol : IsLinearVolterraVariationalSolution α T
      (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) Φm := by
    rw [isLinearVolterraVariationalSolution_iff]
    refine ⟨hφ_cont.smul continuousOn_const, fun t ht ↦ ?_⟩
    ext i j
    rw [Matrix.add_apply, matrixRLIntegral_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Φm, one_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact hφ_eq t ht
    · simp only [Φm, one_mul, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
        zero_add]
      exact (riemannLiouvilleIntegral_zero α 0 t).symm
  have hΦm_eq := (existsUnique_linearVolterraVariationalSolution hα hT
    (A := fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) continuousOn_const).2 Φm hΦm_sol ⟨hT, le_rfl⟩
  have hT_pos : 0 < φ T := hφ_pos T ⟨hT, le_rfl⟩
  refine ⟨⟨φ T, hT_pos, hΦm_eq.symm⟩, ?_⟩
  rw [← hΦm_eq]
  dsimp only [Φm]
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact pow_pos hT_pos m

private lemma spectralRadius_half_smul_one {m : ℕ} [NeZero m] :
    spectralRadius ℂ
      (((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).map Complex.ofRealHom) = 1 / 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  let JC : Matrix (Fin m) (Fin m) ℂ :=
    ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).map Complex.ofRealHom
  have hJC : JC = algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) (1 / 2 : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [JC, Algebra.algebraMap_eq_smul_one]
    · simp [JC, Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hij]
  have hmem_half : (1 / 2 : ℂ) ∈ spectrum ℂ JC := by
    rw [spectrum.mem_iff, hJC, sub_self]
    exact not_isUnit_zero
  have honly_half : ∀ μ ∈ spectrum ℂ JC, μ = (1 / 2 : ℂ) := by
    intro μ hμ
    by_contra hne
    have hunit : IsUnit (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ) μ - JC) := by
      rw [hJC, ← map_sub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map _
    exact spectrum.mem_iff.mp hμ hunit
  have hnnnorm_half : ‖(1 / 2 : ℂ)‖₊ = (1 / 2 : ℝ≥0) := by
    ext
    change ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ)
    norm_num
  have hnorm_half : (‖(1 / 2 : ℂ)‖₊ : ENNReal) = 1 / 2 := by
    rw [hnnnorm_half]
    norm_num
  change (⨆ μ ∈ quasispectrum ℂ JC, (‖μ‖₊ : ENNReal)) = 1 / 2
  rw [quasispectrum_eq_spectrum_union_zero ℂ JC]
  apply le_antisymm
  · refine iSup₂_le fun μ hμ ↦ ?_
    rcases hμ with hspec | rfl
    · rw [honly_half μ hspec, hnorm_half]
    · simp
  · have hmem_u : (1 / 2 : ℂ) ∈ spectrum ℂ JC ∪ {0} := Or.inl hmem_half
    exact hnorm_half ▸
      le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ JC ∪ {0}) ↦ (‖μ‖₊ : ENNReal)) (1 / 2 : ℂ) hmem_u

/-- Sharpness of linear convergence and failure of one-step linear termination for the simplified
shooting-Newton procedure on non-degenerate affine-linear fractional problems (`[NeZero m]`,
`0 < α`, `0 ≤ T`, `A ≡ 1`, `b ≡ 0`, `η = 0`, `ρStar = 0`, `ΦHatT = 2 • ΦT`):
1. Every hypothesis of `simplifiedShootingNewtonSeq_converges_of_perron` holds with exact iteration
   spectral radius `1 / 2 < 1`;
2. The full shooting-Newton procedure reaches `0` in one iteration from any `ρ₀`;
3. Yet for every nonzero initial guess `ρ₀ ≠ 0`, the simplified shooting-Newton procedure fails to
   reach `0` in one iteration (or any finite number of iterations), exhibits strict linear
   convergence with exact factor `1 / 2`, and fails quadratic convergence with
   `‖0 - ρ̂_{ℓ + 1}‖ / ‖0 - ρ̂_ℓ‖ ^ 2 → +∞`. -/
theorem simplifiedShootingNewton_remark3_sharpness {m : ℕ} [NeZero m] {α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) :
    let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ 1
    let yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
      fun ρ ↦ nonautoLinearFlow α T A 0 ρ T
    let ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ :=
      fun _ ↦ linearVariationalMatrix α T A T
    let ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ :=
      fun _ ↦ (2 : ℝ) • linearVariationalMatrix α T A T
    (yT 0 = 0 ∧
      HasFDerivAt yT (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT 0)) 0 ∧
      ContinuousAt ΦHatT 0 ∧
      (ΦHatT 0).det ≠ 0 ∧
      spectralRadius ℂ ((1 - (ΦHatT 0)⁻¹ * ΦT 0).map Complex.ofRealHom) = 1 / 2) ∧
    (∀ ρ₀ : EuclideanSpace ℝ (Fin m), shootingNewtonSeq yT ΦT 0 ρ₀ 1 = 0) ∧
    (∀ ρ₀ : EuclideanSpace ℝ (Fin m), ρ₀ ≠ 0 →
      (∀ ℓ : ℕ, simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ ℓ ≠ 0) ∧
      (∀ ℓ : ℕ, ‖0 - simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ (ℓ + 1)‖ =
        (1 / 2 : ℝ) * ‖0 - simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ ℓ‖) ∧
      Tendsto (fun ℓ : ℕ ↦
          ‖0 - simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ (ℓ + 1)‖ /
            ‖0 - simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ ℓ‖ ^ 2)
        atTop atTop) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin m)
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ 1
  let M : Matrix (Fin m) (Fin m) ℝ := linearVariationalMatrix α T A T
  let yT : E → E := fun ρ ↦ nonautoLinearFlow α T A 0 ρ T
  let ΦT : E → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ M
  let ΦHatT : E → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ (2 : ℝ) • M
  obtain ⟨⟨_, _, _⟩, hM_det_pos⟩ := det_linearVariationalMatrix_const_one_pos (m := m) hα hT
  have hM_det : M.det ≠ 0 := hM_det_pos.ne'
  have hy0_sol : IsNonautoVolterraIVPSolution α T (linearField A 0) 0 (fun _ ↦ 0) := by
    rw [isNonautoVolterraIVPSolution_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hzero_field : (fun x ↦ linearField A 0 x 0) = (0 : ℝ → E) := by
      ext x : 1; simp [linearField_apply]
    rw [hzero_field, riemannLiouvilleIntegral_zero, add_zero]
  have hyT0 : yT 0 = 0 :=
    ((existsUnique_nonautoLinearVolterraIVPSolution (m := m) (A := A) (b := 0)
      0 hα hT continuousOn_const continuousOn_const).2 (fun _ ↦ 0) hy0_sol ⟨hT, le_rfl⟩).symm
  have hyT_eq : yT = e M := by
    ext ρ : 1
    have hsub := nonautoLinearFlow_sub_eq_linearVariationalMatrix (A := A) (b := 0)
      ρ 0 hα hT continuousOn_const continuousOn_const ⟨hT, le_rfl⟩
    dsimp only [yT] at hyT0 ⊢
    rw [hyT0, sub_zero, sub_zero] at hsub
    exact hsub
  have hy_deriv : HasFDerivAt yT (e (ΦT 0)) 0 := by
    rw [hyT_eq]; exact (e M).hasFDerivAt
  have hHat_det : (ΦHatT 0).det ≠ 0 := by
    dsimp only [ΦHatT]
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) hM_det
  have hinv_prod : (ΦHatT 0)⁻¹ * ΦT 0 = (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    dsimp only [ΦHatT, ΦT]
    have hleft : (((1 / 2 : ℝ) • M⁻¹) * ((2 : ℝ) • M)) = 1 := by
      rw [smul_mul_smul_comm, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM_det)]
    have hinv2 : ((2 : ℝ) • M)⁻¹ = (1 / 2 : ℝ) • M⁻¹ := by
      have hmul := congr_arg (· * ((2 : ℝ) • M)⁻¹) hleft
      rw [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hHat_det),
        mul_one, one_mul] at hmul
      exact hmul.symm
    rw [hinv2, smul_mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM_det)]
  have h1_sub : 1 - (ΦHatT 0)⁻¹ * ΦT 0 = (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [hinv_prod]
    ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [Matrix.one_apply_ne hij]
  have hspec_eq :
      spectralRadius ℂ ((1 - (ΦHatT 0)⁻¹ * ΦT 0).map Complex.ofRealHom) = 1 / 2 := by
    rw [h1_sub]
    exact spectralRadius_half_smul_one
  have hone_step : ∀ ρ₀ : E, shootingNewtonSeq yT ΦT 0 ρ₀ 1 = 0 := by
    have h4 := shootingNewtonSeq_nonautoLinearFlow_one_step (A := A) (b := 0)
      0 hα hT continuousOn_const continuousOn_const hM_det
    dsimp only at h4
    intro ρ₀
    have h0_root : e M⁻¹ (0 - yT 0) = 0 := by rw [hyT0, sub_self, map_zero]
    exact (h4.2.2.1 ρ₀).trans h0_root
  have hsimp_map : ∀ ξ : E, simplifiedShootingNewtonMap yT ΦHatT 0 ξ = (1 / 2 : ℝ) • ξ := by
    intro ξ
    rw [simplifiedShootingNewtonMap_apply, sub_zero, hyT_eq]
    have hmul_app : e (ΦHatT 0)⁻¹ (e M ξ) = e ((ΦHatT 0)⁻¹ * ΦT 0) ξ := by
      dsimp only [ΦT]; rw [map_mul]; rfl
    rw [hmul_app, hinv_prod, map_smul, map_one, smul_apply, one_apply_eq_self]
    nth_rw 1 [← one_smul ℝ ξ]
    rw [← sub_smul]
    norm_num
  have hsimp_seq : ∀ (ρ₀ : E) (ℓ : ℕ),
      simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ ℓ = ((1 / 2 : ℝ) ^ ℓ) • ρ₀ := by
    intro ρ₀ ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      rw [simplifiedShootingNewtonSeq_succ, ih, hsimp_map, smul_smul, pow_succ']
  refine ⟨⟨hyT0, hy_deriv, continuousAt_const, hHat_det, hspec_eq⟩, hone_step, fun ρ₀ hρ₀ ↦ ?_⟩
  have hnorm_seq : ∀ ℓ : ℕ,
      ‖0 - simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ ℓ‖ = (1 / 2 : ℝ) ^ ℓ * ‖ρ₀‖ := by
    intro ℓ
    rw [zero_sub, norm_neg, hsimp_seq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos (by norm_num) ℓ)]
  refine ⟨fun ℓ h0 ↦ ?_, fun ℓ ↦ ?_, ?_⟩
  · rw [hsimp_seq, smul_eq_zero] at h0
    rcases h0 with hpow0 | hρ0
    · exact absurd hpow0 (pow_ne_zero ℓ (by norm_num))
    · exact hρ₀ hρ0
  · rw [hnorm_seq, hnorm_seq, pow_succ', mul_assoc]
  · have hρ_pos : 0 < ‖ρ₀‖ := norm_pos_iff.mpr hρ₀
    have hratio_eq : (fun ℓ : ℕ ↦
        ‖0 - simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ (ℓ + 1)‖ /
          ‖0 - simplifiedShootingNewtonSeq yT ΦHatT 0 ρ₀ ℓ‖ ^ 2) =
        fun ℓ : ℕ ↦ (1 / (2 * ‖ρ₀‖)) * (2 : ℝ) ^ ℓ := by
      ext ℓ
      rw [hnorm_seq, hnorm_seq, pow_succ', one_div (2 : ℝ), inv_pow]
      have h2_ne : (2 : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
      field_simp [h2_ne, hρ_pos.ne']
    rw [hratio_eq]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (div_pos one_pos (by positivity))

end Papers.arxiv_2312_08516
