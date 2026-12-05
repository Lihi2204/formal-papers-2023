module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.ContinuousDynamics
public import Papers.arxiv_2311_07939.SpectralGap
public import Papers.arxiv_2311_07939.CycleCounterexamples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Common Lyapunov Stability and Exponential Convergence under Switching Digraphs

Proves the repaired main convergence theorem (Theorem 2, `\label{thm_lyapunov}`) for
continuous-time distributed gradient-tracking optimization over switching weight-balanced
strongly connected digraphs via an explicit common Lyapunov functional, together with a finite
switching-topology family corollary and an intended-domain non-vacuity witness on a nonsymmetric
`3`-node directed cycle.

## Main declarations

* `Papers.«arxiv-2311.07939».tendsto_ctGradientTracking_of_stronglyConvex`: **Repaired Theorem 2
  (`\label{thm_lyapunov}`)**: for `m`-strongly convex `γ`-smooth local costs `f_i` on a
  finite-dimensional real Hilbert space `E` and switching weight-balanced digraphs `(W(t), A(t))`
  with uniform mirror-Laplacian spectral gaps `μ_W, μ_A > 0` and bounded out-weights, there
  exists `α₀ > 0` (independent of the switching path) such that for every `α ∈ (0, α₀)` and
  every solution `(x, y)` of (4)–(5) with exact gradient-tracking initialization
  `∑ i, y_i(0) = ∑ i, ∇ f_i(x_i(0))`, `(x_i(t), y_i(t))` converges exponentially to
  `(x*, 0)` as `t → ∞`, where `x*` is the unique global minimizer of problem (1).
* `Papers.«arxiv-2311.07939».tendsto_ctGradientTracking_of_switching_admissible`: specialization
  to any finite switching family `W_k, A_k` (`k : Fin (K + 1)`) of nonnegative weight-balanced
  strongly connected weight matrices under an arbitrary switching signal `q : ℝ → Fin (K + 1)`.
* `Papers.«arxiv-2311.07939».intendedDomain_nonVacuity_witness`: non-vacuity witness verifying all
  hypotheses of `exists_alpha_systemMatrix_spectrum_lhp` and
  `tendsto_ctGradientTracking_of_stronglyConvex` simultaneously on a nonsymmetric `3`-node
  directed-cycle network with distinct strongly convex quadratic objectives on `ℝ`.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Theorem 2 (`\label{thm_lyapunov}`): `tendsto_ctGradientTracking_of_stronglyConvex`,
    `tendsto_ctGradientTracking_of_switching_admissible`, `intendedDomain_nonVacuity_witness`.
-/

@[expose] public section

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2311_07939

section CommonLyapunov

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ctLyapunov_term1_bound [Nonempty V]
    {g : V → E → E} {γ α : ℝ} (hγ : 0 < γ) (hα_pos : 0 < α)
    (hf_lip : ∀ i x₁ x₂, ‖g i x₁ - g i x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (xt yt : V → E) (hGT : ∑ i, yt i = ∑ i, g i (xt i)) :
    let n : ℝ := (Fintype.card V : ℝ)
    let xbar : E := nodeAvg xt
    let ybar : E := nodeAvg yt
    let gbar : E := ∑ i, g i xbar
    ⟪gbar, -(α • ybar)⟫ ≤
      -(α / (2 * n)) * ‖gbar‖ ^ 2 + (α * γ ^ 2 / 2) * disagreementNormSq xt := by
  dsimp only
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set xbar : E := nodeAvg xt
  set ybar : E := nodeAvg yt
  set gbar : E := ∑ i, g i xbar
  set gsum : E := ∑ i, g i (xt i)
  set Nx : ℝ := Real.sqrt (disagreementNormSq xt)
  set Ng : ℝ := ‖gbar‖
  have hNx_sq : Nx ^ 2 = disagreementNormSq xt := Real.sq_sqrt (disagreementNormSq_nonneg xt)
  have hNx_nn : 0 ≤ Nx := Real.sqrt_nonneg _
  have hNg_nn : 0 ≤ Ng := norm_nonneg _
  have hCS_sum : (∑ i, ‖nodeDisagreement xt i‖) ^ 2 ≤ n * ∑ i, ‖nodeDisagreement xt i‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V ↦ (1 : ℝ))
      (fun i ↦ ‖nodeDisagreement xt i‖)
    simpa [n] using h
  have hgdiff_bound : ‖gsum - gbar‖ ≤ γ * Real.sqrt n * Nx := by
    calc ‖gsum - gbar‖ = ‖∑ i, (g i (xt i) - g i xbar)‖ := by
          simp [gsum, gbar, Finset.sum_sub_distrib]
      _ ≤ ∑ i, ‖g i (xt i) - g i xbar‖ := norm_sum_le _ _
      _ ≤ ∑ i, γ * ‖nodeDisagreement xt i‖ := Finset.sum_le_sum fun i _ ↦ hf_lip i (xt i) xbar
      _ = γ * ∑ i, ‖nodeDisagreement xt i‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ γ * (Real.sqrt n * Nx) := by
          refine mul_le_mul_of_nonneg_left ?_ hγ.le
          have hsq : (∑ i, ‖nodeDisagreement xt i‖) ^ 2 ≤ (Real.sqrt n * Nx) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hn_pos.le, hNx_sq]; exact hCS_sum
          have hnn : 0 ≤ Real.sqrt n * Nx := mul_nonneg (Real.sqrt_nonneg _) hNx_nn
          nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
            norm_nonneg (nodeDisagreement xt i)]
      _ = γ * Real.sqrt n * Nx := by ring
  have hybar_eq : ybar = n⁻¹ • gsum := by
    dsimp only [ybar]; rw [nodeAvg_def, hGT]
  rw [hybar_eq, inner_neg_right, inner_smul_right, inner_smul_right]
  have hsplit : ⟪gbar, gsum⟫ = Ng ^ 2 + ⟪gbar, gsum - gbar⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  rw [hsplit]
  have hcs : |⟪gbar, gsum - gbar⟫| ≤ Ng * (γ * Real.sqrt n * Nx) :=
    (abs_real_inner_le_norm gbar (gsum - gbar)).trans
      (mul_le_mul_of_nonneg_left hgdiff_bound hNg_nn)
  have hamgm :
      Ng * (γ * Real.sqrt n * Nx) ≤ (1 / 2 : ℝ) * Ng ^ 2 + (n * γ ^ 2 / 2) * Nx ^ 2 := by
    have hsq : 0 ≤ (Ng - γ * Real.sqrt n * Nx) ^ 2 := sq_nonneg _
    have hr : (γ * Real.sqrt n * Nx) ^ 2 = n * γ ^ 2 * Nx ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    nlinarith
  have hlow : (1 / 2 : ℝ) * Ng ^ 2 - (n * γ ^ 2 / 2) * Nx ^ 2 ≤ ⟪gbar, gsum⟫ := by
    have h1 : -(⟪gbar, gsum - gbar⟫) ≤ Ng * (γ * Real.sqrt n * Nx) :=
      (neg_le_abs _).trans hcs
    linarith
  have hαn : 0 ≤ α * n⁻¹ := mul_nonneg hα_pos.le (inv_nonneg.mpr hn_pos.le)
  have hmul := mul_le_mul_of_nonneg_left hlow hαn
  have h1 : -(α * (n⁻¹ * (Ng ^ 2 + ⟪gbar, gsum - gbar⟫))) = -(α * n⁻¹ * ⟪gbar, gsum⟫) := by
    rw [hsplit]; ring
  rw [h1, ← hNx_sq]
  have h2 : α * n⁻¹ * ((1 / 2 : ℝ) * Ng ^ 2 - n * γ ^ 2 / 2 * Nx ^ 2) =
      (α / (2 * n)) * Ng ^ 2 - (α * γ ^ 2 / 2) * Nx ^ 2 := by
    field_simp [hn_pos.ne']
  linarith

private lemma ctLyapunov_term2_bound [DecidableEq V] [Nonempty V] [FiniteDimensional ℝ E]
    {W : Matrix V V ℝ} (hW_bal : W.IsWeightBalanced) {μW α : ℝ}
    (hW_gap : HasSpectralGap W μW) (hα_pos : 0 < α)
    (xt yt : V → E) :
    let dx : V → E := fun i ↦ -∑ j, W i j • (xt i - xt j) - α • yt i
    ∑ i, ⟪nodeDisagreement xt i, dx i⟫ ≤
      -μW * disagreementNormSq xt +
        α * Real.sqrt (disagreementNormSq xt) * Real.sqrt (disagreementNormSq yt) := by
  dsimp only
  set xperp : V → E := nodeDisagreement xt
  set yperp : V → E := nodeDisagreement yt
  set ybar : E := nodeAvg yt
  set dx : V → E := fun i ↦ -∑ j, W i j • (xt i - xt j) - α • yt i
  set Nx : ℝ := Real.sqrt (disagreementNormSq xt)
  set Ny : ℝ := Real.sqrt (disagreementNormSq yt)
  have hNx_sq : Nx ^ 2 = disagreementNormSq xt := Real.sq_sqrt (disagreementNormSq_nonneg xt)
  have hNy_sq : Ny ^ 2 = disagreementNormSq yt := Real.sq_sqrt (disagreementNormSq_nonneg yt)
  have hNx_nn : 0 ≤ Nx := Real.sqrt_nonneg _
  have hNy_nn : 0 ≤ Ny := Real.sqrt_nonneg _
  have hdiff_eq : ∀ i j, xt i - xt j = xperp i - xperp j := fun i j ↦ by
    simp [xperp, nodeDisagreement_def]
  have hsplit : ∑ i, ⟪xperp i, dx i⟫ =
      -(∑ i, ⟪xperp i, ∑ j, W i j • (xperp i - xperp j)⟫) -
        α * ∑ i, ⟪xperp i, yperp i⟫ := by
    have h1 : ∀ i, ⟪xperp i, dx i⟫ =
        -⟪xperp i, ∑ j, W i j • (xperp i - xperp j)⟫ -
          α * ⟪xperp i, yperp i⟫ - α * ⟪xperp i, ybar⟫ := fun i ↦ by
      have hyi : yt i = yperp i + ybar := by
        dsimp only [yperp, ybar]; rw [nodeDisagreement_def, sub_add_cancel]
      have hdx_eq : dx i = -(∑ j, W i j • (xperp i - xperp j)) - α • yperp i - α • ybar := by
        dsimp only [dx]; simp_rw [hdiff_eq, hyi, smul_add]; abel
      rw [hdx_eq, inner_sub_right, inner_sub_right, inner_neg_right, inner_smul_right,
        inner_smul_right]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [sum_inner_nodeDisagreement_const xt ybar, mul_zero, sub_zero]
  rw [hsplit]
  have hgapW := sum_inner_dirichlet_ge_of_hasSpectralGap hW_bal hW_gap xperp
    (sum_nodeDisagreement xt)
  rw [← disagreementNormSq_def] at hgapW
  have hcs_xy : -(∑ i, ⟪xperp i, yperp i⟫) ≤ Nx * Ny := by
    have h1 : -(∑ i, ⟪xperp i, yperp i⟫) ≤ ∑ i, ‖xperp i‖ * ‖yperp i‖ := by
      have hneg : -(∑ i, ⟪xperp i, yperp i⟫) = ∑ i, -⟪xperp i, yperp i⟫ :=
        (Finset.sum_neg_distrib (f := fun i ↦ ⟪xperp i, yperp i⟫)).symm
      rw [hneg]
      exact Finset.sum_le_sum fun i _ ↦ (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ ‖xperp i‖) (fun i ↦ ‖yperp i‖)
    have hsq : (∑ i, ‖xperp i‖ * ‖yperp i‖) ^ 2 ≤ (Nx * Ny) ^ 2 := by
      rw [mul_pow, hNx_sq, hNy_sq]; exact hcs
    have hle : ∑ i, ‖xperp i‖ * ‖yperp i‖ ≤ Nx * Ny :=
      le_of_sq_le_sq hsq (mul_nonneg hNx_nn hNy_nn)
    exact h1.trans hle
  nlinarith [mul_le_mul_of_nonneg_left hcs_xy hα_pos.le]

private lemma ctLyapunov_term3_bound [DecidableEq V] [Nonempty V] [FiniteDimensional ℝ E]
    {W A : Matrix V V ℝ} {g : V → E → E} {γ μA BW α : ℝ}
    (hγ : 0 < γ) (hBW : 0 ≤ BW) (hα_pos : 0 < α)
    (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced) (hW_bd : ∀ i, W.outWeight i ≤ BW)
    (hA_bal : A.IsWeightBalanced) (hA_gap : HasSpectralGap A μA)
    (hf_lip : ∀ i x₁ x₂, ‖g i x₁ - g i x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (xt yt : V → E) (hGT : ∑ i, yt i = ∑ i, g i (xt i))
    (dg : V → E) (hdg_bound : ∀ i : V, ‖dg i‖ ≤ γ * ‖-∑ j, W i j • (xt i - xt j) - α • yt i‖) :
    let n : ℝ := (Fintype.card V : ℝ)
    let Nx : ℝ := Real.sqrt (disagreementNormSq xt)
    let Ny : ℝ := Real.sqrt (disagreementNormSq yt)
    let Ng : ℝ := ‖∑ i, g i (nodeAvg xt)‖
    let dy : V → E := fun i ↦ -∑ j, A i j • (yt i - yt j) + dg i
    ∑ i, ⟪nodeDisagreement yt i, dy i⟫ ≤
      -μA * Ny ^ 2 + (2 * γ * BW + α * γ ^ 2) * Nx * Ny +
        α * γ * Ny ^ 2 + (α * γ / Real.sqrt n) * Ng * Ny := by
  dsimp only
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set xbar : E := nodeAvg xt
  set ybar : E := nodeAvg yt
  set xperp : V → E := nodeDisagreement xt
  set yperp : V → E := nodeDisagreement yt
  set dx : V → E := fun i ↦ -∑ j, W i j • (xt i - xt j) - α • yt i
  set dy : V → E := fun i ↦ -∑ j, A i j • (yt i - yt j) + dg i
  set gbar : E := ∑ i, g i xbar
  set gsum : E := ∑ i, g i (xt i)
  set Nx : ℝ := Real.sqrt (disagreementNormSq xt)
  set Ny : ℝ := Real.sqrt (disagreementNormSq yt)
  set Ng : ℝ := ‖gbar‖
  have hNx_sq : Nx ^ 2 = disagreementNormSq xt := Real.sq_sqrt (disagreementNormSq_nonneg xt)
  have hNy_sq : Ny ^ 2 = disagreementNormSq yt := Real.sq_sqrt (disagreementNormSq_nonneg yt)
  have hNx_nn : 0 ≤ Nx := Real.sqrt_nonneg _
  have hNy_nn : 0 ≤ Ny := Real.sqrt_nonneg _
  have hCS_sum : ∀ (a : V → ℝ), (∑ i, a i) ^ 2 ≤ n * ∑ i, (a i) ^ 2 := fun a ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V ↦ (1 : ℝ)) a
    simpa [n] using h
  have hgdiff_bound : ‖gsum - gbar‖ ≤ γ * Real.sqrt n * Nx := by
    calc ‖gsum - gbar‖ = ‖∑ i, (g i (xt i) - g i xbar)‖ := by
          simp [gsum, gbar, Finset.sum_sub_distrib]
      _ ≤ ∑ i, ‖g i (xt i) - g i xbar‖ := norm_sum_le _ _
      _ ≤ ∑ i, γ * ‖xperp i‖ := Finset.sum_le_sum fun i _ ↦ hf_lip i (xt i) xbar
      _ = γ * ∑ i, ‖xperp i‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ γ * (Real.sqrt n * Nx) := by
          refine mul_le_mul_of_nonneg_left ?_ hγ.le
          have hcs := hCS_sum (fun i ↦ ‖xperp i‖)
          have hsq : (∑ i, ‖xperp i‖) ^ 2 ≤ (Real.sqrt n * Nx) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hn_pos.le, hNx_sq]; exact hcs
          have hnn : 0 ≤ Real.sqrt n * Nx := mul_nonneg (Real.sqrt_nonneg _) hNx_nn
          nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ norm_nonneg (xperp i)]
      _ = γ * Real.sqrt n * Nx := by ring
  have hdiff_eq : ∀ i j, yt i - yt j = yperp i - yperp j := fun i j ↦ by
    simp [yperp, nodeDisagreement_def]
  have hsplit : ∑ i, ⟪yperp i, dy i⟫ =
      -(∑ i, ⟪yperp i, ∑ j, A i j • (yperp i - yperp j)⟫) +
        ∑ i, ⟪yperp i, dg i⟫ := by
    simp only [dy, hdiff_eq, inner_add_right, inner_neg_right, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
  rw [hsplit]
  have hgapA := sum_inner_dirichlet_ge_of_hasSpectralGap hA_bal hA_gap yperp
    (sum_nodeDisagreement yt)
  rw [← disagreementNormSq_def, ← hNy_sq] at hgapA
  have hLx_sq : ∑ i, ‖∑ j, W i j • (xperp i - xperp j)‖ ^ 2 ≤ (2 * BW) ^ 2 * Nx ^ 2 := by
    have hstep : ∀ i, ‖∑ j, W i j • (xperp i - xperp j)‖ ^ 2 ≤
        BW * ∑ j, W i j * ‖xperp i - xperp j‖ ^ 2 := by
      intro i
      have htri : ‖∑ j, W i j • (xperp i - xperp j)‖ ≤
          ∑ j, W i j * ‖xperp i - xperp j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hW_nn i j)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ Real.sqrt (W i j)) (fun j ↦ Real.sqrt (W i j) * ‖xperp i - xperp j‖)
      have hlhs : ∑ j, Real.sqrt (W i j) * (Real.sqrt (W i j) * ‖xperp i - xperp j‖) =
          ∑ j, W i j * ‖xperp i - xperp j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hW_nn i j)]
      have hrhs1 : ∑ j, Real.sqrt (W i j) ^ 2 = W.outWeight i := by
        rw [Matrix.outWeight_def]
        exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hW_nn i j)
      have hrhs2 : ∑ j, (Real.sqrt (W i j) * ‖xperp i - xperp j‖) ^ 2 =
          ∑ j, W i j * ‖xperp i - xperp j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hW_nn i j)]
      rw [hlhs, hrhs1, hrhs2] at hcs
      have hsq_tri : ‖∑ j, W i j • (xperp i - xperp j)‖ ^ 2 ≤
          (∑ j, W i j * ‖xperp i - xperp j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsum_nn : 0 ≤ ∑ j, W i j * ‖xperp i - xperp j‖ ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW_nn i j) (sq_nonneg _)
      exact (hsq_tri.trans hcs).trans (mul_le_mul_of_nonneg_right (hW_bd i) hsum_nn)
    calc ∑ i, ‖∑ j, W i j • (xperp i - xperp j)‖ ^ 2
        ≤ ∑ i, BW * ∑ j, W i j * ‖xperp i - xperp j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = BW * ∑ i, ∑ j, W i j * ‖xperp i - xperp j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ BW * (4 * ∑ i, W.outWeight i * ‖xperp i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Matrix.sum_mul_norm_sub_sq_le_of_isWeightBalanced hW_nn hW_bal xperp) hBW
      _ ≤ BW * (4 * ∑ i, BW * ‖xperp i‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hW_bd i) (sq_nonneg _))
            (by norm_num)) hBW
      _ = (2 * BW) ^ 2 * Nx ^ 2 := by
          rw [← Finset.mul_sum, ← disagreementNormSq_def, ← hNx_sq]; ring
  have hybar_norm : ‖ybar‖ ≤ Ng / n + (γ / Real.sqrt n) * Nx := by
    have hybar_eq : ybar = n⁻¹ • gsum := by
      dsimp only [ybar]; rw [nodeAvg_def, hGT]
    rw [hybar_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have htri : ‖gsum‖ ≤ Ng + ‖gsum - gbar‖ := by
      simpa using norm_add_le gbar (gsum - gbar)
    have h1 : ‖gsum‖ ≤ Ng + γ * Real.sqrt n * Nx := htri.trans (by linarith [hgdiff_bound])
    have h2 : n⁻¹ * (Ng + γ * Real.sqrt n * Nx) = Ng / n + (γ / Real.sqrt n) * Nx := by
      have hrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hrt_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', hrt_pos.ne']
      linear_combination γ * Nx * hrt_sq
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
  have hterm1 : ∑ i, ‖yperp i‖ * ‖∑ j, W i j • (xperp i - xperp j)‖ ≤ 2 * BW * Nx * Ny := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ ‖yperp i‖) (fun i ↦ ‖∑ j, W i j • (xperp i - xperp j)‖)
    have hsq : (∑ i, ‖yperp i‖ * ‖∑ j, W i j • (xperp i - xperp j)‖) ^ 2 ≤
        (2 * BW * Nx * Ny) ^ 2 := by
      calc (∑ i, ‖yperp i‖ * ‖∑ j, W i j • (xperp i - xperp j)‖) ^ 2
          ≤ (∑ i, ‖yperp i‖ ^ 2) * ∑ i, ‖∑ j, W i j • (xperp i - xperp j)‖ ^ 2 := hcs
        _ ≤ Ny ^ 2 * ((2 * BW) ^ 2 * Nx ^ 2) := by
            rw [← disagreementNormSq_def, ← hNy_sq]
            exact mul_le_mul_of_nonneg_left hLx_sq (sq_nonneg _)
        _ = (2 * BW * Nx * Ny) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hterm3 : ∑ i, ‖yperp i‖ ≤ Real.sqrt n * Ny := by
    have hcs := hCS_sum (fun i ↦ ‖yperp i‖)
    have hsq : (∑ i, ‖yperp i‖) ^ 2 ≤ (Real.sqrt n * Ny) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le, hNy_sq]; exact hcs
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg n) hNy_nn)
  have hdx_split : ∀ i, ‖dx i‖ ≤
      ‖∑ j, W i j • (xperp i - xperp j)‖ + α * ‖yperp i‖ + α * ‖ybar‖ := fun i ↦ by
    have hdiff_x : ∀ j, xt i - xt j = xperp i - xperp j := fun j ↦ by
      simp [xperp, nodeDisagreement_def]
    have hyi : yt i = yperp i + ybar := by
      dsimp only [yperp, ybar]; rw [nodeDisagreement_def, sub_add_cancel]
    have heq : dx i = -(∑ j, W i j • (xperp i - xperp j)) +
        (-(α • yperp i) + -(α • ybar)) := by
      dsimp only [dx]; simp_rw [hdiff_x, hyi, smul_add]; abel
    rw [heq]
    calc ‖-(∑ j, W i j • (xperp i - xperp j)) + (-(α • yperp i) + -(α • ybar))‖
        ≤ ‖-(∑ j, W i j • (xperp i - xperp j))‖ + ‖-(α • yperp i) + -(α • ybar)‖ :=
          norm_add_le _ _
      _ ≤ ‖∑ j, W i j • (xperp i - xperp j)‖ + (‖-(α • yperp i)‖ + ‖-(α • ybar)‖) := by
          rw [norm_neg]; exact add_le_add (le_refl _) (norm_add_le _ _)
      _ = ‖∑ j, W i j • (xperp i - xperp j)‖ + α * ‖yperp i‖ + α * ‖ybar‖ := by
          simp only [norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le]; ring
  have hdg_sum : ∑ i, ⟪yperp i, dg i⟫ ≤
      (2 * γ * BW + α * γ ^ 2) * Nx * Ny + α * γ * Ny ^ 2 +
        (α * γ / Real.sqrt n) * Ng * Ny := by
    have hstep1 : ∑ i, ⟪yperp i, dg i⟫ ≤ ∑ i, ‖yperp i‖ * ‖dg i‖ :=
      Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _
    have hstep2 : ∑ i, ‖yperp i‖ * ‖dg i‖ ≤ ∑ i, ‖yperp i‖ * (γ * ‖dx i‖) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hdg_bound i) (norm_nonneg _)
    have hstep3 : ∑ i, ‖yperp i‖ * (γ * ‖dx i‖) ≤
        γ * ((∑ i, ‖yperp i‖ * ‖∑ j, W i j • (xperp i - xperp j)‖) +
          α * Ny ^ 2 + α * ‖ybar‖ * ∑ i, ‖yperp i‖) := by
      have hsub : ∀ i, ‖yperp i‖ * (γ * ‖dx i‖) ≤
          γ * (‖yperp i‖ * ‖∑ j, W i j • (xperp i - xperp j)‖ +
            α * ‖yperp i‖ ^ 2 + α * ‖ybar‖ * ‖yperp i‖) := fun i ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hdx_split i)
          (mul_nonneg (norm_nonneg (yperp i)) hγ.le)
        nlinarith
      have hle : (∑ i : V, ‖yperp i‖ * (γ * ‖dx i‖)) ≤
          ∑ i : V, γ * (‖yperp i‖ * ‖∑ j, W i j • (xperp i - xperp j)‖ +
            α * ‖yperp i‖ ^ 2 + α * ‖ybar‖ * ‖yperp i‖) :=
        Finset.sum_le_sum fun i _ ↦ hsub i
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← disagreementNormSq_def, ← hNy_sq] at hle
      exact hle
    have hstep4 : γ * ((∑ i, ‖yperp i‖ * ‖∑ j, W i j • (xperp i - xperp j)‖) +
          α * Ny ^ 2 + α * ‖ybar‖ * ∑ i, ‖yperp i‖) ≤
        γ * (2 * BW * Nx * Ny + α * Ny ^ 2 + α * (Ng / n + (γ / Real.sqrt n) * Nx) *
          (Real.sqrt n * Ny)) := by
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      have h3 : α * ‖ybar‖ * ∑ i, ‖yperp i‖ ≤
          α * (Ng / n + (γ / Real.sqrt n) * Nx) * (Real.sqrt n * Ny) := by
        have hnn1 : 0 ≤ α * ‖ybar‖ := mul_nonneg hα_pos.le (norm_nonneg _)
        have hnn2 : 0 ≤ Real.sqrt n * Ny := mul_nonneg (Real.sqrt_nonneg _) hNy_nn
        exact (mul_le_mul_of_nonneg_left hterm3 hnn1).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hybar_norm hα_pos.le) hnn2)
      exact add_le_add (add_le_add hterm1 (le_refl _)) h3
    have heq_rhs : γ * (2 * BW * Nx * Ny + α * Ny ^ 2 + α * (Ng / n + (γ / Real.sqrt n) * Nx) *
          (Real.sqrt n * Ny)) =
        (2 * γ * BW + α * γ ^ 2) * Nx * Ny + α * γ * Ny ^ 2 +
          (α * γ / Real.sqrt n) * Ng * Ny := by
      have hrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hrt_sq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      have h1 : (Ng / n + (γ / Real.sqrt n) * Nx) * Real.sqrt n =
          Ng * Real.sqrt n / n + γ * Nx := by
        field_simp [hn_pos.ne', hrt_pos.ne']
      have h2 : Ng * Real.sqrt n / n = Ng / Real.sqrt n := by
        rw [div_eq_div_iff hn_pos.ne' hrt_pos.ne', mul_assoc, hrt_sq]
      calc γ * (2 * BW * Nx * Ny + α * Ny ^ 2 + α * (Ng / n + (γ / Real.sqrt n) * Nx) *
            (Real.sqrt n * Ny))
          = γ * (2 * BW * Nx * Ny + α * Ny ^ 2 + α * ((Ng / n + (γ / Real.sqrt n) * Nx) *
              Real.sqrt n) * Ny) := by ring
        _ = γ * (2 * BW * Nx * Ny + α * Ny ^ 2 + α * (Ng / Real.sqrt n + γ * Nx) * Ny) := by
              rw [h1, h2]
        _ = (2 * γ * BW + α * γ ^ 2) * Nx * Ny + α * γ * Ny ^ 2 +
              (α * γ / Real.sqrt n) * Ng * Ny := by ring
    exact (hstep1.trans hstep2).trans (hstep3.trans (hstep4.trans_eq heq_rhs))
  linarith

/-- **Repaired Theorem 2 (`\label{thm_lyapunov}`, Common-Lyapunov Exponential Convergence)**:
Let `f : V → E → ℝ` be `m`-strongly convex, `γ`-smooth local cost functions on a
finite-dimensional real Hilbert space `E` with unique aggregate minimizer `xstar : E`
(`∑ i, g i xstar = 0`), where `g i = ∇ f_i`. Let `(W(t), A(t))` be an arbitrary switching
family of nonnegative weight-balanced matrices with uniform spectral gaps `μ_W, μ_A > 0` and
uniformly bounded row sums `outWeight (W t) i ≤ B_W`.

Then there exist explicit constants `c₂ > 0`, `α₀ > 0`, and `ρ > 0` (independent of the
switching signal and initial state) such that for every `α ∈ (0, α₀)` and every continuous-time
solution `(x, y)` of (4)–(5) with exact gradient-tracking initialization
`∑ i, y i 0 = ∑ i, g i (x i 0)`:
1. The Lyapunov energy decays exponentially:
   `V(x(t), y(t)) ≤ V(x(0), y(0)) * Real.exp (-(ρ * α) * t)` for all `t ≥ 0`;
2. Every node state `x i t` converges to `xstar` and every tracker `y i t` converges to `0`
   as `t → ∞`. -/
theorem tendsto_ctGradientTracking_of_stronglyConvex
    [DecidableEq V] [Nonempty V] [FiniteDimensional ℝ E]
    {f : V → E → ℝ} {g : V → E → E} {xstar : E}
    {m γ μW μA BW : ℝ}
    (hm : 0 < m) (hγ : 0 < γ) (hμW : 0 < μW) (hμA : 0 < μA) (hBW : 0 ≤ BW)
    (hf_grad : ∀ i x, HasGradientAt (f i) (g i x) x)
    (hf_lip : ∀ i x₁ x₂, ‖g i x₁ - g i x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hf_sc : ∀ i x₁ x₂, f i x₁ + ⟪g i x₁, x₂ - x₁⟫ + (m / 2) * ‖x₂ - x₁‖ ^ 2 ≤ f i x₂)
    (hxstar : ∑ i, g i xstar = 0) :
    ∃ c₂ α₀ ρ : ℝ, 0 < c₂ ∧ 0 < α₀ ∧ 0 < ρ ∧
      ∀ (W A : ℝ → Matrix V V ℝ) (α : ℝ) (x y : V → ℝ → E),
        (∀ t, (W t).IsNonnegWeightMatrix) →
        (∀ t, (W t).IsWeightBalanced) →
        (∀ t, HasSpectralGap (W t) μW) →
        (∀ t i, (W t).outWeight i ≤ BW) →
        (∀ t, (A t).IsWeightBalanced) →
        (∀ t, HasSpectralGap (A t) μA) →
        0 < α → α < α₀ →
        IsCTGradientTrackingSol W A α g x y →
        ∑ i, y i 0 = ∑ i, g i (x i 0) →
        (∀ t : ℝ, 0 ≤ t →
          ctLyapunovEnergy f xstar c₂ (fun i ↦ x i t) (fun i ↦ y i t) ≤
            ctLyapunovEnergy f xstar c₂ (fun i ↦ x i 0) (fun i ↦ y i 0) *
              Real.exp (-(ρ * α) * t)) ∧
        (∀ i, Filter.Tendsto (x i) Filter.atTop (nhds xstar)) ∧
        (∀ i, Filter.Tendsto (y i) Filter.atTop (nhds 0)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set L_W : ℝ := 2 * γ * BW + 1
  have hLW_pos : 0 < L_W := by positivity
  set c₂ : ℝ := (μW * μA) / (4 * L_W ^ 2)
  have hc₂_pos : 0 < c₂ := by positivity
  set K₁ : ℝ := 1 + c₂ * γ ^ 2
  set α₀ : ℝ := min (min (μW / (4 * γ ^ 2)) (μA / (8 * γ)))
    (min (min (Real.sqrt (c₂ * μW * μA / 8) / K₁) (μA / (8 * c₂ * γ ^ 2))) 1)
  have hK₁_pos : 0 < K₁ := by positivity
  have hα₀_pos : 0 < α₀ := by
    dsimp [α₀]
    refine lt_min (lt_min ?_ ?_) (lt_min (lt_min ?_ ?_) zero_lt_one) <;> positivity
  set ρ : ℝ := min (m / 2) (min (μW / (2 * α₀)) (μA / (2 * α₀)))
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]; refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c₂, α₀, ρ, hc₂_pos, hα₀_pos, hρ_pos,
    fun W A α x y hW_nn hW_bal hW_gap hW_bd hA_bal hA_gap hα_pos hα_lt hsol hinit ↦ ?_⟩
  have hGT : ∀ t : ℝ, ∑ i, y i t = ∑ i, g i (x i t) := fun t ↦ by
    have h := sum_y_sub_sum_grad_eq_const hA_bal hsol t
    rw [hinit, sub_self, sub_eq_zero] at h
    exact h
  have hPL := pl_inequality_of_stronglyConvex (xstar := xstar) hm hf_sc
  have hobj_lb := stronglyConvex_sub_min_ge hf_sc hxstar
  set Vfun : ℝ → ℝ := fun t ↦ ctLyapunovEnergy f xstar c₂ (fun i ↦ x i t) (fun i ↦ y i t)
  have hV_deriv : ∀ t : ℝ, ∃ dV : ℝ, HasDerivAt Vfun dV t ∧ dV ≤ -(ρ * α) * Vfun t := by
    intro t
    set xt : V → E := fun i ↦ x i t
    set yt : V → E := fun i ↦ y i t
    set xbar : E := nodeAvg xt
    set ybar : E := nodeAvg yt
    set xperp : V → E := nodeDisagreement xt
    set yperp : V → E := nodeDisagreement yt
    set dx : V → E := fun i ↦ -∑ j, W t i j • (xt i - xt j) - α • yt i
    set gbar : E := ∑ i, g i xbar
    have hxbar_deriv : HasDerivAt (fun s ↦ nodeAvg (fun i ↦ x i s)) (-(α • ybar)) t := by
      have hsum := (hasDerivAt_sum_x_of_isCTGradientTrackingSol hW_bal hsol t).const_smul n⁻¹
      have hderiv_eq : n⁻¹ • (-(α • ∑ i, y i t)) = -(α • ybar) := by
        dsimp only [ybar]; rw [nodeAvg_def, smul_neg, smul_comm]
      rw [hderiv_eq] at hsum
      convert hsum using 1
      funext s; simp [nodeAvg_def, n]
    have hF_deriv : HasDerivAt (fun s ↦ (∑ i, f i (nodeAvg (fun i ↦ x i s))) - ∑ i, f i xstar)
        ⟪gbar, -(α • ybar)⟫ t := by
      have hFgrad : HasGradientAt (fun z ↦ ∑ i, f i z) gbar xbar := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have h := HasFDerivAt.fun_sum (u := Finset.univ) (A := f)
          (A' := fun i ↦ (InnerProductSpace.toDual ℝ E) (g i xbar)) (x := xbar)
          (fun i _ ↦ (hf_grad i xbar).hasFDerivAt)
        simpa [gbar, map_sum] using h
      have hcomp := hFgrad.hasFDerivAt.comp_hasDerivAt t hxbar_deriv
      simpa [InnerProductSpace.toDual_apply_apply] using hcomp.sub_const (∑ i, f i xstar)
    have hxperp_deriv : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * disagreementNormSq (fun i ↦ x i s))
        (∑ i, ⟪xperp i, dx i⟫) t := by
      have hterm : ∀ i : V,
          HasDerivAt (fun s ↦ ‖nodeDisagreement (fun k ↦ x k s) i‖ ^ 2)
            (2 * ⟪xperp i, dx i - (-(α • ybar))⟫) t := by
        intro i
        have hi : HasDerivAt (fun s ↦ x i s - nodeAvg (fun k ↦ x k s)) (dx i - -(α • ybar)) t :=
          (hsol.hasDerivAt_x i t).sub hxbar_deriv
        have hsq := HasDerivWithinAt.inner ℝ (hi.hasDerivWithinAt (s := Set.univ))
          (hi.hasDerivWithinAt (s := Set.univ))
        rw [hasDerivWithinAt_univ] at hsq
        convert hsq using 1
        · funext s; rw [real_inner_self_eq_norm_sq, nodeDisagreement_def]
        · dsimp only [xperp, nodeDisagreement_def]
          rw [real_inner_comm (dx i - -(α • ybar))]; ring
      have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (1 / 2 : ℝ)
      have hsum' : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * disagreementNormSq (fun i ↦ x i s))
          ((1 / 2 : ℝ) * ∑ i, 2 * ⟪xperp i, dx i - -(α • ybar)⟫) t := by
        simpa only [disagreementNormSq_def] using hsum
      have hderiv_eq : (1 / 2 : ℝ) * ∑ i, 2 * ⟪xperp i, dx i - -(α • ybar)⟫ =
          ∑ i, ⟪xperp i, dx i⟫ := by
        have hcancel : ∑ i, ⟪xperp i, dx i - -(α • ybar)⟫ = ∑ i, ⟪xperp i, dx i⟫ := by
          simp only [inner_sub_right, Finset.sum_sub_distrib]
          rw [sum_inner_nodeDisagreement_const xt (-(α • ybar)), sub_zero]
        rw [← Finset.mul_sum, hcancel]; ring
      exact hderiv_eq ▸ hsum'
    choose dg hdg_g hdg_y using fun i ↦ hsol.hasDerivAt_grad i t
    set dy : V → E := fun i ↦ -∑ j, A t i j • (yt i - yt j) + dg i
    have hybar_deriv : HasDerivAt (fun s ↦ nodeAvg (fun i ↦ y i s))
        (n⁻¹ • ∑ i, dg i) t := by
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hdg_y i
      have hsimp : ∑ i, (-∑ j, A t i j • (yt i - yt j) + dg i) = ∑ i, dg i := by
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib,
          sum_weighted_diff_eq_zero_of_isWeightBalanced (hA_bal t), neg_zero, zero_add]
      rw [hsimp] at hsum
      have hconst := hsum.const_smul n⁻¹
      convert hconst using 1
      funext s; simp [nodeAvg_def, n]
    have hyperp_deriv : HasDerivAt (fun s ↦ (c₂ / 2 : ℝ) * disagreementNormSq (fun i ↦ y i s))
        (c₂ * ∑ i, ⟪yperp i, dy i⟫) t := by
      have hterm : ∀ i : V,
          HasDerivAt (fun s ↦ ‖nodeDisagreement (fun k ↦ y k s) i‖ ^ 2)
            (2 * ⟪yperp i, dy i - n⁻¹ • ∑ k, dg k⟫) t := by
        intro i
        have hi : HasDerivAt (fun s ↦ y i s - nodeAvg (fun k ↦ y k s))
            (dy i - n⁻¹ • ∑ k, dg k) t := (hdg_y i).sub hybar_deriv
        have hsq := HasDerivWithinAt.inner ℝ (hi.hasDerivWithinAt (s := Set.univ))
          (hi.hasDerivWithinAt (s := Set.univ))
        rw [hasDerivWithinAt_univ] at hsq
        convert hsq using 1
        · funext s; rw [real_inner_self_eq_norm_sq, nodeDisagreement_def]
        · dsimp only [yperp, nodeDisagreement_def]
          rw [real_inner_comm (dy i - n⁻¹ • ∑ k, dg k)]; ring
      have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (c₂ / 2 : ℝ)
      have hsum' : HasDerivAt (fun s ↦ (c₂ / 2 : ℝ) * disagreementNormSq (fun i ↦ y i s))
          ((c₂ / 2 : ℝ) * ∑ i, 2 * ⟪yperp i, dy i - n⁻¹ • ∑ k, dg k⟫) t := by
        simpa only [disagreementNormSq_def] using hsum
      have hderiv_eq : (c₂ / 2 : ℝ) * ∑ i, 2 * ⟪yperp i, dy i - n⁻¹ • ∑ k, dg k⟫ =
          c₂ * ∑ i, ⟪yperp i, dy i⟫ := by
        have hcancel : ∑ i, ⟪yperp i, dy i - n⁻¹ • ∑ k, dg k⟫ = ∑ i, ⟪yperp i, dy i⟫ := by
          simp only [inner_sub_right, Finset.sum_sub_distrib]
          rw [sum_inner_nodeDisagreement_const yt (n⁻¹ • ∑ k, dg k), sub_zero]
        rw [← Finset.mul_sum, hcancel]; ring
      exact hderiv_eq ▸ hsum'
    set dV : ℝ := ⟪gbar, -(α • ybar)⟫ + (∑ i, ⟪xperp i, dx i⟫) + c₂ * ∑ i, ⟪yperp i, dy i⟫
    refine ⟨dV, (hF_deriv.add hxperp_deriv).add hyperp_deriv, ?_⟩
    set Nx : ℝ := Real.sqrt (disagreementNormSq xt)
    set Ny : ℝ := Real.sqrt (disagreementNormSq yt)
    set Ng : ℝ := ‖gbar‖
    have hNx_sq : Nx ^ 2 = disagreementNormSq xt := Real.sq_sqrt (disagreementNormSq_nonneg xt)
    have hNy_sq : Ny ^ 2 = disagreementNormSq yt := Real.sq_sqrt (disagreementNormSq_nonneg yt)
    have hNx_nn : 0 ≤ Nx := Real.sqrt_nonneg _
    have hNy_nn : 0 ≤ Ny := Real.sqrt_nonneg _
    have hNg_nn : 0 ≤ Ng := norm_nonneg _
    have hdg_bound : ∀ i : V, ‖dg i‖ ≤ γ * ‖dx i‖ := by
      intro i
      have hslope_g := hasDerivAt_iff_tendsto_slope_zero.mp (hdg_g i)
      have hslope_x := hasDerivAt_iff_tendsto_slope_zero.mp (hsol.hasDerivAt_x i t)
      have hnorm_g := (continuous_norm.tendsto (dg i)).comp hslope_g
      have hnorm_x := ((continuous_norm.tendsto (dx i)).comp hslope_x).const_mul γ
      refine le_of_tendsto_of_tendsto hnorm_g hnorm_x ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_inv]
      have hlip := hf_lip i (x i (t + h)) (x i t)
      have hpos : 0 ≤ |h|⁻¹ := inv_nonneg.mpr (abs_nonneg h)
      calc |h|⁻¹ * ‖g i (x i (t + h)) - g i (x i t)‖
          ≤ |h|⁻¹ * (γ * ‖x i (t + h) - x i t‖) := mul_le_mul_of_nonneg_left hlip hpos
        _ = γ * (|h|⁻¹ * ‖x i (t + h) - x i t‖) := by ring
    have hT1 := ctLyapunov_term1_bound hγ hα_pos hf_lip xt yt (hGT t)
    have hT2 := ctLyapunov_term2_bound (hW_bal t) (hW_gap t) hα_pos xt yt
    have hT3 := ctLyapunov_term3_bound hγ hBW hα_pos (hW_nn t) (hW_bal t) (hW_bd t)
      (hA_bal t) (hA_gap t) hf_lip xt yt (hGT t) dg hdg_bound
    dsimp only at hT1 hT2 hT3
    have hα_le1 : α < μW / (4 * γ ^ 2) :=
      hα_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hα_le2 : α < μA / (8 * γ) :=
      hα_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hα_le3 : α < Real.sqrt (c₂ * μW * μA / 8) / K₁ :=
      hα_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hα_le4 : α < μA / (8 * c₂ * γ ^ 2) :=
      hα_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hcross1 : c₂ * (2 * γ * BW) * Nx * Ny ≤ (μW / 4) * Nx ^ 2 + (c₂ * μA / 4) * Ny ^ 2 := by
      refine lyapunov_cross_amgm_bound (by positivity) (by positivity) ?_ hNx_nn hNy_nn
      have hrt : 2 * Real.sqrt ((μW / 4) * (c₂ * μA / 4)) = (μW * μA) / (4 * L_W) := by
        have hprod : (μW / 4) * (c₂ * μA / 4) = ((μW * μA) / (8 * L_W)) ^ 2 := by
          dsimp [c₂]; field_simp [hLW_pos.ne']; ring
        rw [hprod, Real.sqrt_sq (by positivity)]; field_simp [hLW_pos.ne']; ring
      rw [hrt]
      have h1 : 2 * γ * BW ≤ L_W := by dsimp [L_W]; linarith
      dsimp [c₂]
      have h2 : μW * μA / (4 * L_W ^ 2) * (2 * γ * BW) ≤ μW * μA / (4 * L_W ^ 2) * L_W :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : μW * μA / (4 * L_W ^ 2) * L_W = μW * μA / (4 * L_W) := by
        field_simp [hLW_pos.ne']
      linarith
    have hcross2 : α * K₁ * Nx * Ny ≤ (μW / 4) * Nx ^ 2 + (c₂ * μA / 8) * Ny ^ 2 := by
      refine lyapunov_cross_amgm_bound (by positivity) (by positivity) ?_ hNx_nn hNy_nn
      have hrt : 2 * Real.sqrt ((μW / 4) * (c₂ * μA / 8)) = Real.sqrt (c₂ * μW * μA / 8) := by
        have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt4, ← Real.sqrt_mul (by norm_num)]
        congr 1; ring
      rw [hrt]
      exact ((lt_div_iff₀ hK₁_pos).mp hα_le3).le
    have hcross3 : c₂ * (α * γ / Real.sqrt n) * Ng * Ny ≤
        (α / (4 * n)) * Ng ^ 2 + (c₂ * μA / 8) * Ny ^ 2 := by
      refine lyapunov_cross_amgm_bound (by positivity) (by positivity) ?_ hNg_nn hNy_nn
      have hprod : (α / (4 * n)) * (c₂ * μA / 8) =
          (c₂ * α * γ / (2 * Real.sqrt n)) ^ 2 * (μA / (8 * c₂ * γ ^ 2 * α)) := by
        have hrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
        rw [div_pow, mul_pow, mul_pow, mul_pow, hrt_sq]
        field_simp [hn_pos.ne', hα_pos.ne', hc₂_pos.ne', hγ.ne']; ring
      have hge1 : 1 ≤ μA / (8 * c₂ * γ ^ 2 * α) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        have h1 : α * (8 * c₂ * γ ^ 2) < μA := (lt_div_iff₀ (by positivity)).mp hα_le4
        linarith
      have hsq_le : (c₂ * α * γ / (2 * Real.sqrt n)) ^ 2 ≤ (α / (4 * n)) * (c₂ * μA / 8) := by
        rw [hprod]
        exact le_mul_of_one_le_right (sq_nonneg _) hge1
      have hrt_le : c₂ * α * γ / (2 * Real.sqrt n) ≤ Real.sqrt ((α / (4 * n)) * (c₂ * μA / 8)) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
      have h2rt : c₂ * (α * γ / Real.sqrt n) = 2 * (c₂ * α * γ / (2 * Real.sqrt n)) := by ring
      linarith
    have hNx_coef : α * γ ^ 2 / 2 ≤ μW / 8 := by
      have h1 : α * (4 * γ ^ 2) < μW := (lt_div_iff₀ (by positivity)).mp hα_le1
      linarith
    have hNy_coef : c₂ * (α * γ) ≤ c₂ * μA / 8 := by
      have h1 : α * (8 * γ) < μA := (lt_div_iff₀ (by positivity)).mp hα_le2
      calc c₂ * (α * γ) = c₂ * (α * (8 * γ)) / 8 := by ring
        _ ≤ c₂ * μA / 8 := by gcongr
    have hdV_quad : dV ≤ -(α / (4 * n)) * Ng ^ 2 - (μW / 4) * Nx ^ 2 - (c₂ * μA / 4) * Ny ^ 2 := by
      have hT1' : ⟪gbar, -(α • ybar)⟫ ≤ -(α / (2 * n)) * Ng ^ 2 + (α * γ ^ 2 / 2) * Nx ^ 2 := by
        simpa only [← hNx_sq] using hT1
      have hT2' : ∑ i, ⟪xperp i, dx i⟫ ≤ -μW * Nx ^ 2 + α * Nx * Ny := by
        calc ∑ i, ⟪xperp i, dx i⟫ ≤ -μW * disagreementNormSq xt + α * Nx * Ny := hT2
          _ = -μW * Nx ^ 2 + α * Nx * Ny := by rw [← hNx_sq]
      have hT3_mul : c₂ * ∑ i, ⟪yperp i, dy i⟫ ≤
          -(c₂ * μA) * Ny ^ 2 + c₂ * (2 * γ * BW) * Nx * Ny +
            α * (c₂ * γ ^ 2) * Nx * Ny + c₂ * (α * γ) * Ny ^ 2 +
            c₂ * (α * γ / Real.sqrt n) * Ng * Ny := by
        have h1 := mul_le_mul_of_nonneg_left hT3 hc₂_pos.le
        linarith
      have hK1_eq : α * K₁ * Nx * Ny = α * Nx * Ny + α * (c₂ * γ ^ 2) * Nx * Ny := by
        dsimp [K₁]; ring
      have hdV_eq : dV = ⟪gbar, -(α • ybar)⟫ + (∑ i, ⟪xperp i, dx i⟫) +
          c₂ * ∑ i, ⟪yperp i, dy i⟫ := rfl
      have hNx2 : (α * γ ^ 2 / 2) * Nx ^ 2 ≤ (μW / 8) * Nx ^ 2 :=
        mul_le_mul_of_nonneg_right hNx_coef (sq_nonneg _)
      have hNy2 : c₂ * (α * γ) * Ny ^ 2 ≤ (c₂ * μA / 8) * Ny ^ 2 :=
        mul_le_mul_of_nonneg_right hNy_coef (sq_nonneg _)
      have hNg_eq : -(α / (2 * n)) * Ng ^ 2 = -2 * ((α / (4 * n)) * Ng ^ 2) := by ring
      have hNxW : -μW * Nx ^ 2 = -8 * ((μW / 8) * Nx ^ 2) := by ring
      have hNxW4 : (μW / 4) * Nx ^ 2 = 2 * ((μW / 8) * Nx ^ 2) := by ring
      have hNyA : -(c₂ * μA) * Ny ^ 2 = -8 * ((c₂ * μA / 8) * Ny ^ 2) := by ring
      have hNyA4 : (c₂ * μA / 4) * Ny ^ 2 = 2 * ((c₂ * μA / 8) * Ny ^ 2) := by ring
      have hNx8_nn : 0 ≤ (μW / 8) * Nx ^ 2 := by positivity
      have hNy8_nn : 0 ≤ (c₂ * μA / 8) * Ny ^ 2 := by positivity
      linarith [hT1', hT2', hT3_mul, hcross1, hcross2, hcross3, hK1_eq, hdV_eq, hNx2, hNy2, hNg_eq,
        hNxW, hNxW4, hNyA, hNyA4, hNx8_nn, hNy8_nn]
    have hρ1 : ρ ≤ m / 2 := min_le_left _ _
    have hρ2 : ρ ≤ μW / (2 * α₀) := (min_le_right _ _).trans (min_le_left _ _)
    have hρ3 : ρ ≤ μA / (2 * α₀) := (min_le_right _ _).trans (min_le_right _ _)
    have hF_nn : 0 ≤ (∑ i, f i xbar) - ∑ i, f i xstar := by
      have hlb := hobj_lb xbar
      have : 0 ≤ m * n / 2 * ‖xbar - xstar‖ ^ 2 := by positivity
      linarith
    have hterm_F : (ρ * α) * ((∑ i, f i xbar) - ∑ i, f i xstar) ≤ (α / (4 * n)) * Ng ^ 2 := by
      have hpl := hPL xbar
      have h1 : (m * α / 2) * ((∑ i, f i xbar) - ∑ i, f i xstar) ≤
          (m * α / 2) * ((2 * m * n)⁻¹ * Ng ^ 2) :=
        mul_le_mul_of_nonneg_left hpl (by positivity)
      have h2 : (m * α / 2) * ((2 * m * n)⁻¹ * Ng ^ 2) = (α / (4 * n)) * Ng ^ 2 := by
        field_simp [hm.ne', hn_pos.ne']; ring
      have h3 : (ρ * α) * ((∑ i, f i xbar) - ∑ i, f i xstar) ≤
          (m * α / 2) * ((∑ i, f i xbar) - ∑ i, f i xstar) := by
        have hρα : ρ * α ≤ m * α / 2 := by
          calc ρ * α ≤ (m / 2) * α := mul_le_mul_of_nonneg_right hρ1 hα_pos.le
            _ = m * α / 2 := by ring
        exact mul_le_mul_of_nonneg_right hρα hF_nn
      linarith
    have hterm_x : (ρ * α) * ((1 / 2 : ℝ) * Nx ^ 2) ≤ (μW / 4) * Nx ^ 2 := by
      have h1 : ρ * α ≤ μW / 2 := by
        have h2 : ρ * (2 * α₀) ≤ μW := (le_div_iff₀ (by positivity)).mp hρ2
        have h3 : ρ * (2 * α) ≤ ρ * (2 * α₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hρ_pos.le
        linarith
      calc (ρ * α) * ((1 / 2 : ℝ) * Nx ^ 2) = (ρ * α) / 2 * Nx ^ 2 := by ring
        _ ≤ (μW / 2) / 2 * Nx ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (μW / 4) * Nx ^ 2 := by ring
    have hterm_y : (ρ * α) * ((c₂ / 2 : ℝ) * Ny ^ 2) ≤ (c₂ * μA / 4) * Ny ^ 2 := by
      have h1 : ρ * α ≤ μA / 2 := by
        have h2 : ρ * (2 * α₀) ≤ μA := (le_div_iff₀ (by positivity)).mp hρ3
        have h3 : ρ * (2 * α) ≤ ρ * (2 * α₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hρ_pos.le
        linarith
      calc (ρ * α) * ((c₂ / 2 : ℝ) * Ny ^ 2) = c₂ * (ρ * α) / 2 * Ny ^ 2 := by ring
        _ ≤ c₂ * (μA / 2) / 2 * Ny ^ 2 := by gcongr
        _ = (c₂ * μA / 4) * Ny ^ 2 := by ring
    dsimp [Vfun]
    rw [ctLyapunovEnergy_def, ← hNx_sq, ← hNy_sq]
    linarith
  have hdecay : ∀ t : ℝ, 0 ≤ t → Vfun t ≤ Vfun 0 * Real.exp (-(ρ * α) * t) := by
    intro t ht
    set φ : ℝ → ℝ := fun s ↦ Real.exp ((ρ * α) * s) * Vfun s
    have hφ_deriv : ∀ s : ℝ, ∃ dφ : ℝ, HasDerivAt φ dφ s ∧ dφ ≤ 0 := by
      intro s
      obtain ⟨dV, hdV, hdV_le⟩ := hV_deriv s
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp ((ρ * α) * u))
          (Real.exp ((ρ * α) * s) * (ρ * α)) s := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (ρ * α)).exp
      refine ⟨Real.exp ((ρ * α) * s) * (ρ * α) * Vfun s + Real.exp ((ρ * α) * s) * dV,
        hexp.mul hdV, ?_⟩
      have hexp_pos : 0 < Real.exp ((ρ * α) * s) := Real.exp_pos _
      calc Real.exp ((ρ * α) * s) * (ρ * α) * Vfun s + Real.exp ((ρ * α) * s) * dV
          = Real.exp ((ρ * α) * s) * ((ρ * α) * Vfun s + dV) := by ring
        _ ≤ Real.exp ((ρ * α) * s) * 0 := mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
        _ = 0 := mul_zero _
    have hφ_anti : Antitone φ := by
      refine antitone_of_deriv_nonpos (fun s ↦ (hφ_deriv s).choose_spec.1.differentiableAt) ?_
      intro s
      obtain ⟨dφ, hdφ, hdφ_le⟩ := hφ_deriv s
      rw [hdφ.deriv]; exact hdφ_le
    have hle : Real.exp ((ρ * α) * t) * Vfun t ≤ Real.exp ((ρ * α) * 0) * Vfun 0 := hφ_anti ht
    rw [mul_zero, Real.exp_zero, one_mul] at hle
    have h1 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(ρ * α) * t)).le
    have hcancel : Real.exp ((ρ * α) * t) * Vfun t * Real.exp (-(ρ * α) * t) = Vfun t := by
      rw [mul_right_comm, ← Real.exp_add]
      have : (ρ * α) * t + -(ρ * α) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  have hV_nonneg : ∀ t : ℝ, 0 ≤ Vfun t := fun t ↦ by
    dsimp [Vfun]
    rw [ctLyapunovEnergy_def]
    have hF := hobj_lb (nodeAvg (fun i ↦ x i t))
    have hx := disagreementNormSq_nonneg (fun i ↦ x i t)
    have hy := disagreementNormSq_nonneg (fun i ↦ y i t)
    have : 0 ≤ m * n / 2 * ‖nodeAvg (fun i ↦ x i t) - xstar‖ ^ 2 := by positivity
    nlinarith
  have hV_lim : Filter.Tendsto Vfun Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall hV_nonneg)
      (Filter.eventually_atTop.mpr ⟨0, hdecay⟩) ?_
    have hneg : -(ρ * α) < 0 := neg_lt_zero.mpr (mul_pos hρ_pos hα_pos)
    have hexp := Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id)
    simpa using hexp.const_mul (Vfun 0)
  have hx_lim : ∀ i : V, Filter.Tendsto (x i) Filter.atTop (nhds xstar) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ t : ℝ, ‖x i t - xstar‖ ^ 2 ≤ (4 + 4 / (m * n)) * Vfun t := by
      intro t
      have htri : ‖x i t - xstar‖ ≤
          ‖nodeDisagreement (fun k ↦ x k t) i‖ + ‖nodeAvg (fun k ↦ x k t) - xstar‖ := by
        simpa [nodeDisagreement_def] using norm_add_le
          (x i t - nodeAvg (fun k ↦ x k t)) (nodeAvg (fun k ↦ x k t) - xstar)
      have hsq : ‖x i t - xstar‖ ^ 2 ≤
          2 * ‖nodeDisagreement (fun k ↦ x k t) i‖ ^ 2 +
            2 * ‖nodeAvg (fun k ↦ x k t) - xstar‖ ^ 2 := by
        nlinarith [sq_nonneg (‖nodeDisagreement (fun k ↦ x k t) i‖ -
          ‖nodeAvg (fun k ↦ x k t) - xstar‖), norm_nonneg (x i t - xstar)]
      have h1 : ‖nodeDisagreement (fun k ↦ x k t) i‖ ^ 2 ≤
          disagreementNormSq (fun k ↦ x k t) := by
        rw [disagreementNormSq_def]
        exact Finset.single_le_sum (f := fun k ↦ ‖nodeDisagreement (fun j ↦ x j t) k‖ ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h2 : (m * n / 2) * ‖nodeAvg (fun k ↦ x k t) - xstar‖ ^ 2 ≤
          (∑ k, f k (nodeAvg (fun j ↦ x j t))) - ∑ k, f k xstar :=
        hobj_lb (nodeAvg (fun j ↦ x j t))
      have hV_eq : Vfun t = ((∑ k, f k (nodeAvg (fun j ↦ x j t))) - ∑ k, f k xstar) +
          (1 / 2 : ℝ) * disagreementNormSq (fun k ↦ x k t) +
          (c₂ / 2 : ℝ) * disagreementNormSq (fun k ↦ y k t) := rfl
      have hF_le : (∑ k, f k (nodeAvg (fun j ↦ x j t))) - ∑ k, f k xstar ≤ Vfun t := by
        nlinarith [disagreementNormSq_nonneg (fun k ↦ x k t),
          disagreementNormSq_nonneg (fun k ↦ y k t)]
      have hd_le : (1 / 2 : ℝ) * disagreementNormSq (fun k ↦ x k t) ≤ Vfun t := by
        have hF_nn : 0 ≤ (∑ k, f k (nodeAvg (fun j ↦ x j t))) - ∑ k, f k xstar := by
          have : 0 ≤ m * n / 2 * ‖nodeAvg (fun k ↦ x k t) - xstar‖ ^ 2 := by positivity
          linarith
        nlinarith [disagreementNormSq_nonneg (fun k ↦ y k t)]
      have hmn_pos : 0 < m * n := mul_pos hm hn_pos
      have havg_le : ‖nodeAvg (fun k ↦ x k t) - xstar‖ ^ 2 ≤ (2 / (m * n)) * Vfun t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hmn_pos]
        linarith
      have h_rhs : (4 + 4 / (m * n)) * Vfun t = 4 * Vfun t + 2 * ((2 / (m * n)) * Vfun t) := by
        ring
      linarith [hsq, h1, hd_le, havg_le, h_rhs]
    have hsq_lim : Filter.Tendsto (fun t ↦ ‖x i t - xstar‖ ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hbound (by simpa using hV_lim.const_mul (4 + 4 / (m * n)))
    have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt_lim
  have hy_lim : ∀ i : V, Filter.Tendsto (y i) Filter.atTop (nhds 0) := by
    intro i
    have hybar_lim : Filter.Tendsto (fun t ↦ nodeAvg (fun k ↦ y k t)) Filter.atTop (nhds 0) := by
      have hsum_lim : Filter.Tendsto (fun t ↦ ∑ k, g k (x k t)) Filter.atTop (nhds 0) := by
        rw [← hxstar]
        have hterm : ∀ k : V,
            Filter.Tendsto (fun t ↦ g k (x k t)) Filter.atTop (nhds (g k xstar)) := fun k ↦ by
          have hcont : Continuous (g k) :=
            (LipschitzWith.of_dist_le_mul (K := ⟨γ, hγ.le⟩) fun a b ↦ by
              rw [dist_eq_norm, dist_eq_norm]
              exact hf_lip k a b).continuous
          exact (hcont.tendsto xstar).comp (hx_lim k)
        have hind : ∀ s : Finset V, Filter.Tendsto (fun t ↦ ∑ k ∈ s, g k (x k t)) Filter.atTop
            (nhds (∑ k ∈ s, g k xstar)) := fun s ↦ by
            induction s using Finset.induction with
            | empty => simp
            | insert j s hj ih =>
              simp only [Finset.sum_insert hj]
              exact (hterm j).add ih
        exact hind Finset.univ
      have heq : (fun t ↦ nodeAvg (fun k ↦ y k t)) = fun t ↦ n⁻¹ • ∑ k, g k (x k t) :=
        funext fun t ↦ by rw [nodeAvg_def, hGT t]
      rw [heq]
      simpa using hsum_lim.const_smul n⁻¹
    have hyperp_lim : Filter.Tendsto (fun t ↦ nodeDisagreement (fun k ↦ y k t) i)
        Filter.atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have hbound : ∀ t : ℝ, ‖nodeDisagreement (fun k ↦ y k t) i‖ ^ 2 ≤ (2 / c₂) * Vfun t := by
        intro t
        have h1 : ‖nodeDisagreement (fun k ↦ y k t) i‖ ^ 2 ≤
            disagreementNormSq (fun k ↦ y k t) := by
          rw [disagreementNormSq_def]
          exact Finset.single_le_sum (f := fun k ↦ ‖nodeDisagreement (fun j ↦ y j t) k‖ ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hV_eq : Vfun t = ((∑ k, f k (nodeAvg (fun j ↦ x j t))) - ∑ k, f k xstar) +
            (1 / 2 : ℝ) * disagreementNormSq (fun k ↦ x k t) +
            (c₂ / 2 : ℝ) * disagreementNormSq (fun k ↦ y k t) := rfl
        have hF_nn : 0 ≤ (∑ k, f k (nodeAvg (fun j ↦ x j t))) - ∑ k, f k xstar := by
          have := hobj_lb (nodeAvg (fun j ↦ x j t))
          have : 0 ≤ m * n / 2 * ‖nodeAvg (fun k ↦ x k t) - xstar‖ ^ 2 := by positivity
          linarith
        have hy_le : (c₂ / 2 : ℝ) * disagreementNormSq (fun k ↦ y k t) ≤ Vfun t := by
          nlinarith [disagreementNormSq_nonneg (fun k ↦ x k t)]
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₂_pos]
        nlinarith
      have hsq_lim : Filter.Tendsto (fun t ↦ ‖nodeDisagreement (fun k ↦ y k t) i‖ ^ 2)
          Filter.atTop (nhds 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) hbound (by simpa using hV_lim.const_mul (2 / c₂))
      have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt_lim
    have hsplit : y i = fun t ↦ nodeDisagreement (fun k ↦ y k t) i + nodeAvg (fun k ↦ y k t) :=
      funext fun t ↦ by simp [nodeDisagreement_def]
    rw [hsplit]
    simpa using hyperp_lim.add hybar_lim
  exact ⟨hdecay, hx_lim, hy_lim⟩

/-- **Finite switching-topology family corollary (Section III.A & Theorem 2)**:
Given any nonempty finite family `(W_k, A_k)` (`k : Fin (K + 1)`) of nonnegative weight-balanced
strongly connected weight matrices and an arbitrary switching signal `q : ℝ → Fin (K + 1)`,
uniform spectral gaps `μW, μA > 0` and uniform out-weight bound `BW ≥ 0` exist automatically,
so the continuous-time gradient-tracking trajectory converges exponentially to `(x*, 0)` for
every `α ∈ (0, α₀)`. -/
theorem tendsto_ctGradientTracking_of_switching_admissible
    [Nonempty V] [FiniteDimensional ℝ E]
    {K : ℕ} (W_fam A_fam : Fin (K + 1) → Matrix V V ℝ)
    (hW_nn : ∀ k, (W_fam k).IsNonnegWeightMatrix)
    (hW_bal : ∀ k, (W_fam k).IsWeightBalanced)
    (hW_conn : ∀ k, (W_fam k).IsStronglyConnected)
    (hA_bal : ∀ k, (A_fam k).IsWeightBalanced)
    (hA_conn : ∀ k, (A_fam k).IsStronglyConnected)
    (hA_nn : ∀ k, (A_fam k).IsNonnegWeightMatrix)
    {f : V → E → ℝ} {g : V → E → E} {xstar : E}
    {m γ : ℝ} (hm : 0 < m) (hγ : 0 < γ)
    (hf_grad : ∀ i x, HasGradientAt (f i) (g i x) x)
    (hf_lip : ∀ i x₁ x₂, ‖g i x₁ - g i x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hf_sc : ∀ i x₁ x₂, f i x₁ + ⟪g i x₁, x₂ - x₁⟫ + (m / 2) * ‖x₂ - x₁‖ ^ 2 ≤ f i x₂)
    (hxstar : ∑ i, g i xstar = 0) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ (q : ℝ → Fin (K + 1)) (α : ℝ) (x y : V → ℝ → E),
        0 < α → α < α₀ →
        IsCTGradientTrackingSol (fun t ↦ W_fam (q t)) (fun t ↦ A_fam (q t)) α g x y →
        ∑ i, y i 0 = ∑ i, g i (x i 0) →
        (∀ i, Filter.Tendsto (x i) Filter.atTop (nhds xstar)) ∧
        (∀ i, Filter.Tendsto (y i) Filter.atTop (nhds 0)) := by
  classical
  choose μW_fam hμW_pos hW_gap_fam using fun k ↦
    exists_pos_hasSpectralGap (hW_nn k) (hW_bal k) (hW_conn k)
  choose μA_fam hμA_pos hA_gap_fam using fun k ↦
    exists_pos_hasSpectralGap (hA_nn k) (hA_bal k) (hA_conn k)
  set μW : ℝ := Finset.univ.inf' Finset.univ_nonempty μW_fam
  set μA : ℝ := Finset.univ.inf' Finset.univ_nonempty μA_fam
  set BW : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun k ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (W_fam k).outWeight i))
  have hμW : 0 < μW := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hμW_pos k
  have hμA : 0 < μA := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hμA_pos k
  have hBW_le : ∀ k i, (W_fam k).outWeight i ≤ BW := fun k i ↦
    (Finset.le_sup' (fun j ↦ (W_fam k).outWeight j) (Finset.mem_univ i)).trans
      (Finset.le_sup' (fun k' ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ (W_fam k').outWeight j)) (Finset.mem_univ k))
  obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
  have hBW : 0 ≤ BW :=
    (Finset.sum_nonneg fun j _ ↦ hW_nn 0 i₀ j).trans (hBW_le 0 i₀)
  obtain ⟨_, α₀, _, _, hα₀_pos, _, hconv⟩ :=
    tendsto_ctGradientTracking_of_stronglyConvex hm hγ hμW hμA hBW hf_grad hf_lip hf_sc hxstar
  refine ⟨α₀, hα₀_pos, fun q α x y hα_pos hα_lt hsol hinit ↦ ?_⟩
  have hgapW_t : ∀ t, HasSpectralGap (W_fam (q t)) μW := fun t z hz ↦
    (mul_le_mul_of_nonneg_right (Finset.inf'_le μW_fam (Finset.mem_univ (q t)))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))).trans (hW_gap_fam (q t) z hz)
  have hgapA_t : ∀ t, HasSpectralGap (A_fam (q t)) μA := fun t z hz ↦
    (mul_le_mul_of_nonneg_right (Finset.inf'_le μA_fam (Finset.mem_univ (q t)))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i))).trans (hA_gap_fam (q t) z hz)
  have hres := hconv (fun t ↦ W_fam (q t)) (fun t ↦ A_fam (q t)) α x y
    (fun t ↦ hW_nn (q t)) (fun t ↦ hW_bal (q t)) hgapW_t (fun t i ↦ hBW_le (q t) i)
    (fun t ↦ hA_bal (q t)) hgapA_t hα_pos hα_lt hsol hinit
  exact ⟨hres.2.1, hres.2.2⟩

end CommonLyapunov

section NonVacuityWitness

/-- Concrete intended-domain non-vacuity witness on a `3`-node directed-cycle network
(`halfDirectedCycle3`, nonsymmetric, weight-balanced, strongly connected, sub-unit row sums)
with distinct strongly convex quadratic local costs `f_i(x) = ((i + 1) / 2) * (x - i)^2`
on `ℝ` (`m = 1`, `γ = 3`, unique minimizer `x* = 4/3`). Verifies that all hypotheses of
Theorem 1 (`exists_alpha_systemMatrix_spectrum_lhp`) and Repaired Theorem 2
(`tendsto_ctGradientTracking_of_stronglyConvex`) are simultaneously satisfied. -/
theorem intendedDomain_nonVacuity_witness :
    let W := halfDirectedCycle3
    let f : Fin 3 → ℝ → ℝ := fun i x ↦ ((i.val + 1 : ℝ) / 2) * (x - (i.val : ℝ)) ^ 2
    let g : Fin 3 → ℝ → ℝ := fun i x ↦ (i.val + 1 : ℝ) * (x - (i.val : ℝ))
    let H : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ Matrix.of fun _ _ ↦ (i.val + 1 : ℝ)
    let xstar : ℝ := 4 / 3
    IsAdmissibleWeightMatrix W ∧
      ¬ W.IsSymm ∧
      (∀ i, (H i).PosDef) ∧
      (∃ μ : ℝ, 0 < μ ∧ HasSpectralGap W μ) ∧
      (∀ i x, HasGradientAt (f i) (g i x) x) ∧
      (∀ i x₁ x₂, ‖g i x₁ - g i x₂‖ ≤ 3 * ‖x₁ - x₂‖) ∧
      (∀ i x₁ x₂, f i x₁ + ⟪g i x₁, x₂ - x₁⟫ + (1 / 2 : ℝ) * ‖x₂ - x₁‖ ^ 2 ≤ f i x₂) ∧
      ∑ i, g i xstar = 0 := by
  dsimp only
  have hW := halfDirectedCycle3_isAdmissible
  refine ⟨hW, halfDirectedCycle3_not_isSymm, ?_,
    exists_pos_hasSpectralGap hW.nonneg hW.balanced hW.stronglyConnected,
    ?_, ?_, ?_, ?_⟩
  · intro i
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext a b; fin_cases a; fin_cases b; rfl
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun k ↦ by fin_cases k; exact h0)
      have hpos : (0 : ℝ) < (i.val + 1 : ℝ) := by positivity
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Pi.star_apply,
        star_trivial]
      nlinarith [sq_pos_of_ne_zero hv0]
  · intro i x
    have h1 : HasDerivAt (fun y : ℝ ↦ y - (i.val : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
    have hp := hasDerivAt_pow 2 (x - (i.val : ℝ))
    have h2 : HasDerivAt (fun y : ℝ ↦ (y - (i.val : ℝ)) ^ 2)
        ((2 : ℕ) * (x - (i.val : ℝ)) ^ (2 - 1) * 1) x := by
      simpa [Function.comp_def] using hp.comp x h1
    have h3 : HasDerivAt (fun y : ℝ ↦ ((i.val + 1 : ℝ) / 2) * (y - (i.val : ℝ)) ^ 2)
        (((i.val + 1 : ℝ) / 2) * ((2 : ℕ) * (x - (i.val : ℝ)) ^ (2 - 1) * 1)) x :=
      h2.const_mul _
    have hderiv_eq : ((i.val + 1 : ℝ) / 2) * ((2 : ℕ) * (x - (i.val : ℝ)) ^ (2 - 1) * 1) =
        (i.val + 1 : ℝ) * (x - (i.val : ℝ)) := by norm_num; ring
    exact (hderiv_eq ▸ h3).hasGradientAt
  · intro i x₁ x₂
    have hle : (i.val + 1 : ℝ) ≤ 3 := by
      have : i.val ≤ 2 := Nat.lt_succ_iff.mp i.isLt
      exact_mod_cast Nat.add_le_add_right this 1
    have hpos : (0 : ℝ) ≤ i.val + 1 := by positivity
    simp only [Real.norm_eq_abs, show (i.val + 1 : ℝ) * (x₁ - ↑i.val) -
      (i.val + 1 : ℝ) * (x₂ - ↑i.val) = (i.val + 1 : ℝ) * (x₁ - x₂) by ring, abs_mul,
      abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · intro i x₁ x₂
    have hge : (1 : ℝ) ≤ (i.val + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x₂ - x₁)]
  · rw [Fin.sum_univ_three]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2311_07939
