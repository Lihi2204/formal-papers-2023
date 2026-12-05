module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18929.DPClipDynamics

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# DP-Clip21-GD Auxiliary Residual Claims and Implicit-Stepsize Counterexample

Auxiliary per-worker residual recursion, initial and inductive average-velocity bounds, radical
stepsize inequality, and compile-verified counterexample to the literal implicit stepsize branch
for `DP-Clip21-GD` (`arXiv:2305.18929v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_18929.dpClip21_norm_grad_sub_vel_le`: per-worker shift residual recursion.
* `Papers.arxiv_2305_18929.dpClip21_norm_avgVel_zero_le`,
  `Papers.arxiv_2305_18929.dpClip21_norm_avgVel_le_of_pos`,
  `Papers.arxiv_2305_18929.dpClip21_norm_avgVel_succ_le`: initial and inductive average velocity
  bounds in the active-clipping regime `τ < B`.
* `Papers.arxiv_2305_18929.dpClip21_four_mul_LMax_mul_sqrt_le`,
  `Papers.arxiv_2305_18929.dpClip21_four_mul_LMax_mul_sqrt_le_of_nu_pos`: radical-linear
  stepsize bound implying `4 * LMax * √(γ * φ₀) ≤ τ / 4`.
* `Papers.arxiv_2305_18929.not_exists_pos_stepsize_dpClip21_literal`: counterexample to the
  implicit stepsize inequality `γ ≤ φ₀ / (B - τ / 2)^2`.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Appendix N.1 (`claim:diff_v_f_DPClip`, `claim:v_0_DPCLip`, `claim:v_k_DPCLip`,
  `claim:stepsize_range_DPClip`): `dpClip21_norm_grad_sub_vel_le`,
  `dpClip21_norm_avgVel_zero_le`, `dpClip21_norm_avgVel_succ_le`,
  `dpClip21_norm_avgVel_le_of_pos`, `dpClip21_four_mul_LMax_mul_sqrt_le`,
  `dpClip21_four_mul_LMax_mul_sqrt_le_of_nu_pos`.

## Formalization Notes

* In `\eqref{eq:stepsize_DP_clipped_EF21}` (lines 1796 and 1824 of `Clip21-neurIPS.tex`), the
  third stepsize bound `γ ≤ φ₀ / (B - τ / 2)^2` is implicit in `γ` because
  `φ₀ = F₀ + (2 * γ / η) * (1 / n) * ∑ i, ‖∇ f_i(x₀) - v₀^i‖^2`. When `F₀ = 0` and most client
  gradients vanish at `x₀` while two clients have active clipping (`n = 10`, `τ = 1`, `B = 2`),
  `φ₀(γ) < (B - τ / 2)^2 * γ` for every `γ > 0`, every admissible `ν`, and every noise sequence
  `ζ` (`not_exists_pos_stepsize_dpClip21_literal`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

private lemma sqrt_add_le_dp (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [show (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt b ^ 2 by ring,
    Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma one_sub_div_sqrt_two_lt_half : 1 - 1 / Real.sqrt 2 < 1 / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hgt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := one_div_lt_one_div_of_lt hpos hlt
  linarith

/-! ### Auxiliary residual, velocity, and stepsize claims -/

section DPClipBasicClaims

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Per-worker shift residual recursion: for smooth client objectives bounded by `LMax`,
`‖∇ f_i(x_{k+1}) - v_k^i‖ ≤ max 0 (‖∇ f_i(x_k) - v_{k-1}^i‖ - τ) + ν + LMax * γ * ‖v_k‖`. -/
theorem dpClip21_norm_grad_sub_vel_le {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    {LMax γ τ ν : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hν : 0 ≤ ν)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L_i i ≤ LMax) (x₀ : E) (vInit : Fin n → E)
    (ζ : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)) -
        dpClip21Vel f γ τ ν x₀ vInit ζ k i‖ ≤
      max 0 (‖gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ k) -
          dpClip21PrevVel f γ τ ν x₀ vInit ζ k i‖ - τ) +
        ν + LMax * γ * ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ k‖ := by
  set xk := dpClip21Iter f γ τ ν x₀ vInit ζ k
  set xNext := dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)
  set vk := dpClip21Vel f γ τ ν x₀ vInit ζ k i
  set vPrev := dpClip21PrevVel f γ τ ν x₀ vInit ζ k i
  set vAvg := dpClip21AvgVel f γ τ ν x₀ vInit ζ k
  have h1 : ‖gradient (f i) xNext - vk‖ ≤
      ‖gradient (f i) xk - vk‖ + ‖gradient (f i) xNext - gradient (f i) xk‖ := by
    have hsplit : gradient (f i) xNext - vk =
        (gradient (f i) xk - vk) + (gradient (f i) xNext - gradient (f i) xk) := by module
    rw [hsplit]
    exact norm_add_le _ _
  have h2 : ‖gradient (f i) xk - vk‖ ≤
      max 0 (‖gradient (f i) xk - vPrev‖ - τ) + ν := by
    have hvk : vk = vPrev + clip τ (gradient (f i) xk - vPrev) + clip ν (ζ k i) :=
      dpClip21Vel_eq_prevVel_add_clip f γ τ ν x₀ vInit ζ k i
    have hsub : gradient (f i) xk - vk =
        -(clip τ (gradient (f i) xk - vPrev) - (gradient (f i) xk - vPrev)) -
          clip ν (ζ k i) := by
      rw [hvk]; module
    calc ‖gradient (f i) xk - vk‖
        ≤ ‖-(clip τ (gradient (f i) xk - vPrev) - (gradient (f i) xk - vPrev))‖ +
            ‖clip ν (ζ k i)‖ := by rw [hsub]; exact norm_sub_le _ _
      _ = max 0 (‖gradient (f i) xk - vPrev‖ - τ) + ‖clip ν (ζ k i)‖ := by
          rw [norm_neg, norm_clip_sub_eq_max hτ]
      _ ≤ max 0 (‖gradient (f i) xk - vPrev‖ - τ) + ν :=
          add_le_add le_rfl (norm_clip_le hν _)
  have h3 : ‖gradient (f i) xNext - gradient (f i) xk‖ ≤ LMax * γ * ‖vAvg‖ := by
    have hstep : xNext - xk = -(γ • vAvg) := by
      dsimp only [xNext, xk, vAvg]
      rw [dpClip21Iter_succ]
      module
    calc ‖gradient (f i) xNext - gradient (f i) xk‖
        ≤ L_i i * ‖xNext - xk‖ := (hf_i i).lipschitz xNext xk
      _ ≤ LMax * ‖xNext - xk‖ := mul_le_mul_of_nonneg_right (hLMax i) (norm_nonneg _)
      _ = LMax * γ * ‖vAvg‖ := by
          rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg hγ, mul_assoc]
  linarith

/-- Initial average velocity bound: when `vInit = 0`, `B > τ`, and `0 < γ ≤ 2 / L`,
`‖v₀‖ ≤ √(4 / γ * φ₀) + 2 * (B + ν - τ)`. -/
theorem dpClip21_norm_avgVel_zero_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L fLow γ τ ν η : ℝ} (hL : 0 < L) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 2 / L) (hτ : 0 ≤ τ) (hν : 0 ≤ ν) (hη : 0 < η)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ x : E, fLow ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
    {x₀ : E} (hB : τ < dpClip21MaxGradNorm hn f x₀) (ζ : ℕ → Fin n → E) :
    ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ 0‖ ≤
      Real.sqrt (4 / γ * dpClip21Lyapunov f fLow γ τ ν η x₀ 0 ζ 0) +
        2 * (dpClip21MaxGradNorm hn f x₀ + ν - τ) := by
  set fAvg : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set B : ℝ := dpClip21MaxGradNorm hn f x₀
  set φ₀ : ℝ := dpClip21Lyapunov f fLow γ τ ν η x₀ 0 ζ 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsplit : dpClip21AvgVel f γ τ ν x₀ 0 ζ 0 =
      gradient fAvg x₀ +
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀)) +
        ((n : ℝ)⁻¹ • ∑ i : Fin n, clip ν (ζ 0 i)) := by
    rw [dpClip21AvgVel_def, gradient_avg_eq hf_i x₀, ← smul_add, ← smul_add,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dpClip21Vel_zero]
    simp only [Pi.zero_apply, sub_zero, zero_add]
    module
  have hterm2 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀)‖ ≤
      B - τ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀)‖ ≤
        (n : ℝ) * (B - τ) := by
      calc ‖∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀)‖
          ≤ ∑ i : Fin n, ‖clip τ (gradient (f i) x₀) - gradient (f i) x₀‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, (B - τ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_clip_sub_eq_max hτ]
            exact max_le (by linarith)
              (sub_le_sub_right (norm_grad_le_dpClip21MaxGradNorm hn f x₀ i) τ)
        _ = (n : ℝ) * (B - τ) := by simp [nsmul_eq_mul]; ring
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀)‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (B - τ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      _ = B - τ := by field_simp [hn_pos.ne']
  have hterm3 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, clip ν (ζ 0 i)‖ ≤ ν := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ i : Fin n, clip ν (ζ 0 i)‖ ≤ (n : ℝ) * ν := by
      calc ‖∑ i : Fin n, clip ν (ζ 0 i)‖
          ≤ ∑ i : Fin n, ‖clip ν (ζ 0 i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ν := Finset.sum_le_sum fun i _ ↦ norm_clip_le hν _
        _ = (n : ℝ) * ν := by simp [nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, clip ν (ζ 0 i)‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ν) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      _ = ν := by field_simp [hn_pos.ne']
  have hg₀ : ‖gradient fAvg x₀‖ ≤ Real.sqrt (4 / γ * φ₀) := by
    have hsq := norm_grad_sq_le_two_mul_sub hf hlow x₀
    have hsub_le_φ : fAvg x₀ - fLow ≤ φ₀ := by
      dsimp only [φ₀]
      rw [dpClip21Lyapunov_def, dpClip21Iter_zero]
      have hnn : 0 ≤ (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradient (f i) x₀ - dpClip21Vel f γ τ ν x₀ 0 ζ 0 i‖ ^ 2) :=
        mul_nonneg (by positivity)
          (mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith
    have hφ_nn : 0 ≤ φ₀ := (sub_nonneg.2 (hlow x₀)).trans hsub_le_φ
    have h2L : 2 * L ≤ 4 / γ := by
      rw [le_div_iff₀ hγ_pos]
      have := (le_div_iff₀ hL).1 hγ_le
      linarith
    have hle_sq : ‖gradient fAvg x₀‖ ^ 2 ≤ 4 / γ * φ₀ :=
      hsq.trans ((mul_le_mul_of_nonneg_left hsub_le_φ (by positivity)).trans
        (mul_le_mul_of_nonneg_right h2L hφ_nn))
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hle_sq)
  have htri : ‖dpClip21AvgVel f γ τ ν x₀ 0 ζ 0‖ ≤
      ‖gradient fAvg x₀‖ + (B - τ) + ν := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hterm3 |>.trans
      (by linarith [hterm2]))
  linarith

/-- Average velocity bound at step `k ≥ 1` under the relaxed inductive bound
`‖v_{k-1}‖ ≤ √(4 / γ * φ₀) + 2 * (B - τ / 2)`. -/
theorem dpClip21_norm_avgVel_le_of_pos {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L C fLow γ τ ν η : ℝ} (hL : 0 < L)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (1 - 1 / Real.sqrt 2) / L)
    (hτ : 0 < τ) (hν_nonneg : 0 ≤ ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * C) + 2)))
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    {x₀ : E} (vInit : Fin n → E) (ζ : ℕ → Fin n → E) {k : ℕ} (hk : 1 ≤ k)
    (hB : τ < dpClip21MaxGradNorm hn f x₀)
    (hres : ∀ i : Fin n,
      ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ k) -
          dpClip21PrevVel f γ τ ν x₀ vInit ζ k i‖ ≤ dpClip21MaxGradNorm hn f x₀)
    (hv_prev : ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ (k - 1)‖ ≤
      Real.sqrt (4 / γ * dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0) +
        2 * (dpClip21MaxGradNorm hn f x₀ - τ / 2))
    (hg_prev : ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (dpClip21Iter f γ τ ν x₀ vInit ζ (k - 1))‖ ≤
      Real.sqrt (2 / γ * dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0) +
        Real.sqrt (2 * L * C) * ν) :
    ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ k‖ ≤
      Real.sqrt (4 / γ * dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0) +
        2 * (dpClip21MaxGradNorm hn f x₀ - τ / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hv_prev hg_prev
  set fAvg : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set B : ℝ := dpClip21MaxGradNorm hn f x₀
  set φ₀ : ℝ := dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0
  set xm := dpClip21Iter f γ τ ν x₀ vInit ζ m
  set xNext := dpClip21Iter f γ τ ν x₀ vInit ζ (m + 1)
  set vm := dpClip21AvgVel f γ τ ν x₀ vInit ζ m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsplit : dpClip21AvgVel f γ τ ν x₀ vInit ζ (m + 1) =
      gradient fAvg xNext +
        ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (clip τ (gradient (f i) xNext - dpClip21PrevVel f γ τ ν x₀ vInit ζ (m + 1) i) -
            (gradient (f i) xNext - dpClip21PrevVel f γ τ ν x₀ vInit ζ (m + 1) i))) +
        ((n : ℝ)⁻¹ • ∑ i : Fin n, clip ν (ζ (m + 1) i)) := by
    rw [dpClip21AvgVel_def, gradient_avg_eq hf_i xNext, ← smul_add, ← smul_add,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dpClip21Vel_eq_prevVel_add_clip]
    module
  have hterm2 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
      (clip τ (gradient (f i) xNext - dpClip21PrevVel f γ τ ν x₀ vInit ζ (m + 1) i) -
        (gradient (f i) xNext - dpClip21PrevVel f γ τ ν x₀ vInit ζ (m + 1) i))‖ ≤ B - τ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ i : Fin n,
        (clip τ (gradient (f i) xNext - dpClip21PrevVel f γ τ ν x₀ vInit ζ (m + 1) i) -
          (gradient (f i) xNext - dpClip21PrevVel f γ τ ν x₀ vInit ζ (m + 1) i))‖ ≤
        (n : ℝ) * (B - τ) := by
      calc _ ≤ ∑ i : Fin n, ‖clip τ (gradient (f i) xNext -
              dpClip21PrevVel f γ τ ν x₀ vInit ζ (m + 1) i) -
            (gradient (f i) xNext - dpClip21PrevVel f γ τ ν x₀ vInit ζ (m + 1) i)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, (B - τ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_clip_sub_eq_max hτ.le]
            exact max_le (by linarith) (sub_le_sub_right (hres i) τ)
        _ = (n : ℝ) * (B - τ) := by simp [nsmul_eq_mul]; ring
    calc _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (B - τ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      _ = B - τ := by field_simp [hn_pos.ne']
  have hterm3 : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, clip ν (ζ (m + 1) i)‖ ≤ ν := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ i : Fin n, clip ν (ζ (m + 1) i)‖ ≤ (n : ℝ) * ν := by
      calc ‖∑ i : Fin n, clip ν (ζ (m + 1) i)‖
          ≤ ∑ i : Fin n, ‖clip ν (ζ (m + 1) i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ν := Finset.sum_le_sum fun i _ ↦ norm_clip_le hν_nonneg _
        _ = (n : ℝ) * ν := by simp [nsmul_eq_mul]
    calc _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ν) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      _ = ν := by field_simp [hn_pos.ne']
  have hgNext : ‖gradient fAvg xNext‖ ≤ ‖gradient fAvg xm‖ + L * γ * ‖vm‖ := by
    have hstep : xNext - xm = -(γ • vm) := by
      dsimp only [xNext, xm, vm]
      rw [dpClip21Iter_succ]
      module
    have hlip : ‖gradient fAvg xNext - gradient fAvg xm‖ ≤ L * γ * ‖vm‖ :=
      (hf.lipschitz xNext xm).trans_eq (by
        rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_assoc])
    have htri_g : ‖gradient fAvg xNext‖ ≤
        ‖gradient fAvg xm‖ + ‖gradient fAvg xNext - gradient fAvg xm‖ := by
      calc ‖gradient fAvg xNext‖
          = ‖gradient fAvg xm + (gradient fAvg xNext - gradient fAvg xm)‖ := by congr 1; abel
        _ ≤ ‖gradient fAvg xm‖ + ‖gradient fAvg xNext - gradient fAvg xm‖ := norm_add_le _ _
    linarith
  have hLγ : L * γ ≤ 1 - 1 / Real.sqrt 2 := by
    have := (le_div_iff₀ hL).1 hγ_le
    linarith
  have h2Lγ : 2 * (L * γ) ≤ 1 := by linarith [one_sub_div_sqrt_two_lt_half]
  have hsqrt_rel : Real.sqrt (2 / γ * φ₀) = (1 / Real.sqrt 2) * Real.sqrt (4 / γ * φ₀) := by
    rcases le_or_gt 0 φ₀ with hφ | hφ
    · have h1 : 2 / γ * φ₀ = (1 / 2) * (4 / γ * φ₀) := by ring
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
    · have hneg1 : 2 / γ * φ₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos two_pos hγ_pos).le hφ.le
      have hneg2 : 4 / γ * φ₀ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos (by norm_num) hγ_pos).le hφ.le
      rw [Real.sqrt_eq_zero_of_nonpos hneg1, Real.sqrt_eq_zero_of_nonpos hneg2, mul_zero]
  have hν_prod : (Real.sqrt (2 * L * C) + 2) * ν ≤ τ / 2 := by
    have hden_pos : 0 < 2 * (Real.sqrt (2 * L * C) + 2) := by positivity
    have hmul := (le_div_iff₀ hden_pos).1 hν_le
    linarith
  have hν_tight : (Real.sqrt (2 * L * C) + 1) * ν ≤ τ / 2 := by
    linarith [hν_nonneg, hν_prod]
  have htri : ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ (m + 1)‖ ≤
      ‖gradient fAvg xm‖ + L * γ * ‖vm‖ + (B - τ) + ν := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hterm3 |>.trans
      (by linarith [hgNext, hterm2]))
  have hmul_v := mul_le_mul_of_nonneg_left hv_prev (mul_nonneg hL.le hγ_pos.le)
  have ht1 := mul_le_mul_of_nonneg_right (by linarith : L * γ + 1 / Real.sqrt 2 ≤ 1)
    (Real.sqrt_nonneg (4 / γ * φ₀))
  have ht2 := mul_le_mul_of_nonneg_right h2Lγ (by linarith : 0 ≤ B - τ / 2)
  linarith [hg_prev, hsqrt_rel]

/-- Average velocity bound at `m + 1` under the hypothesis
`‖v_m‖ ≤ √(4 / γ * φ₀) + 2 * (B + ν - τ)`. -/
theorem dpClip21_norm_avgVel_succ_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L C fLow γ τ ν η : ℝ} (hL : 0 < L)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ (1 - 1 / Real.sqrt 2) / L)
    (hτ : 0 < τ) (hν_nonneg : 0 ≤ ν)
    (hν_le : ν ≤ τ / (2 * (Real.sqrt (2 * L * C) + 2)))
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    {x₀ : E} (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (m : ℕ)
    (hB : τ < dpClip21MaxGradNorm hn f x₀)
    (hres : ∀ i : Fin n,
      ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ (m + 1)) -
          dpClip21Vel f γ τ ν x₀ vInit ζ m i‖ ≤ dpClip21MaxGradNorm hn f x₀)
    (hv_prev : ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ m‖ ≤
      Real.sqrt (4 / γ * dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0) +
        2 * (dpClip21MaxGradNorm hn f x₀ + ν - τ))
    (hg_prev : ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (dpClip21Iter f γ τ ν x₀ vInit ζ m)‖ ≤
      Real.sqrt (2 / γ * dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0) +
        Real.sqrt (2 * L * C) * ν) :
    ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ (m + 1)‖ ≤
      Real.sqrt (4 / γ * dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0) +
        2 * (dpClip21MaxGradNorm hn f x₀ - τ / 2) := by
  have hν_half : ν ≤ τ / 2 := by
    have hden : 2 ≤ 2 * (Real.sqrt (2 * L * C) + 2) := by
      linarith [Real.sqrt_nonneg (2 * L * C)]
    exact hν_le.trans (div_le_div_of_nonneg_left hτ.le two_pos hden)
  have hv_prev' : ‖dpClip21AvgVel f γ τ ν x₀ vInit ζ ((m + 1) - 1)‖ ≤
      Real.sqrt (4 / γ * dpClip21Lyapunov f fLow γ τ ν η x₀ vInit ζ 0) +
        2 * (dpClip21MaxGradNorm hn f x₀ - τ / 2) := by
    simpa only [Nat.add_sub_cancel] using hv_prev.trans (by linarith)
  exact dpClip21_norm_avgVel_le_of_pos hn hL hγ_pos hγ_le hτ hν_nonneg hν_le hf_i hf
    vInit ζ (Nat.succ_pos m) hB (by simpa using hres) hv_prev' (by simpa using hg_prev)

/-- Radical-linear stepsize bound for `DP-Clip21-GD`: under `0 < F₀ + G₀` and
`0 ≤ γ ≤ τ ^ 2 / (64 * LMax ^ 2 * (√F₀ + √(F₀ + G₀ * τ / (2 * √(2 * η) * LMax))) ^ 2)`,
we have `4 * LMax * √(γ * φ₀) ≤ τ / 4` for every raw noise sequence `ζ`. -/
theorem dpClip21_four_mul_LMax_mul_sqrt_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {fStar LMax γ τ ν : ℝ} (hτ : 0 < τ) (hν : 0 ≤ ν) (hLMax : 0 < LMax) (hγ_nonneg : 0 ≤ γ)
    {x₀ : E} (hF₀ : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar)
    (hpos : 0 < (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
      dpClip21ResidualBound f τ ν x₀)
    (hγ_le : γ ≤ τ ^ 2 / (64 * LMax ^ 2 *
      (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
        Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
          dpClip21ResidualBound f τ ν x₀ * τ /
            (2 * Real.sqrt (2 * dpClip21Eta hn f τ x₀) * LMax))) ^ 2))
    (ζ : ℕ → Fin n → E) :
    4 * LMax * Real.sqrt (γ * dpClip21Lyapunov f fStar γ τ ν
      (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0) ≤ τ / 4 := by
  set F₀ : ℝ := ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar
  set G₀ : ℝ := dpClip21ResidualBound f τ ν x₀
  set η : ℝ := dpClip21Eta hn f τ x₀
  set φ₀ : ℝ := dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0
  have hη_pos : 0 < η := dpClip21Eta_pos hn f hτ x₀
  have hG₀_nn : 0 ≤ G₀ := dpClip21ResidualBound_nonneg f τ ν x₀
  have hφ₀_le : φ₀ ≤ F₀ + (2 * γ / η) * G₀ ^ 2 :=
    dpClip21Lyapunov_zero_le f hγ_nonneg hτ.le hν hη_pos x₀ ζ
  have hγφ_le : γ * φ₀ ≤ γ * F₀ + (2 * γ * G₀ / Real.sqrt (2 * η)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hφ₀_le hγ_nonneg
    have hsq : (2 * γ * G₀ / Real.sqrt (2 * η)) ^ 2 = γ * ((2 * γ / η) * G₀ ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    linarith
  have hsqrt_le : Real.sqrt (γ * φ₀) ≤ Real.sqrt (γ * F₀) + 2 * γ * G₀ / Real.sqrt (2 * η) := by
    calc Real.sqrt (γ * φ₀)
        ≤ Real.sqrt (γ * F₀ + (2 * γ * G₀ / Real.sqrt (2 * η)) ^ 2) := Real.sqrt_le_sqrt hγφ_le
      _ ≤ Real.sqrt (γ * F₀) + Real.sqrt ((2 * γ * G₀ / Real.sqrt (2 * η)) ^ 2) :=
          sqrt_add_le_dp _ _ (by positivity) (by positivity)
      _ = Real.sqrt (γ * F₀) + 2 * γ * G₀ / Real.sqrt (2 * η) := by
          rw [Real.sqrt_sq (by positivity)]
  have hlin : 4 * LMax * Real.sqrt (γ * φ₀) ≤
      4 * LMax * Real.sqrt (γ * F₀) + (8 / Real.sqrt (2 * η)) * LMax * G₀ * γ := by
    linarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 4 * LMax),
      show 4 * LMax * (Real.sqrt (γ * F₀) + 2 * γ * G₀ / Real.sqrt (2 * η)) =
        4 * LMax * Real.sqrt (γ * F₀) + (8 / Real.sqrt (2 * η)) * LMax * G₀ * γ by ring]
  have hC_mul : 4 * (8 / Real.sqrt (2 * η)) * (1 / 4 : ℝ) * τ / ((4 : ℝ) ^ 2 * LMax) * G₀ =
      G₀ * τ / (2 * Real.sqrt (2 * η) * LMax) := by ring
  have hpos' : 0 < F₀ + 4 * (8 / Real.sqrt (2 * η)) * (1 / 4 : ℝ) * τ /
      ((4 : ℝ) ^ 2 * LMax) * G₀ := by
    rw [hC_mul]
    rcases lt_or_eq_of_le hF₀ with hF | hF
    · exact add_pos_of_pos_of_nonneg hF (by positivity)
    · have hG_pos : 0 < G₀ := by linarith
      linarith [show 0 < G₀ * τ / (2 * Real.sqrt (2 * η) * LMax) by positivity]
  have hγ_le' : γ ≤ 4 * (1 / 4 : ℝ) ^ 2 * τ ^ 2 /
      ((4 : ℝ) ^ 2 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
        4 * (8 / Real.sqrt (2 * η)) * (1 / 4 : ℝ) * τ / ((4 : ℝ) ^ 2 * LMax) * G₀)) ^ 2) := by
    rw [hC_mul, show 4 * (1 / 4 : ℝ) ^ 2 * τ ^ 2 = τ ^ 2 / 4 by ring, div_div,
      show 4 * ((4 : ℝ) ^ 2 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
        G₀ * τ / (2 * Real.sqrt (2 * η) * LMax))) ^ 2) =
        64 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
          G₀ * τ / (2 * Real.sqrt (2 * η) * LMax))) ^ 2 by ring]
    exact hγ_le
  linarith [stepsize_sqrt_linear_bound (by norm_num : (0 : ℝ) < 4) (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 4) hF₀ hG₀_nn hτ hLMax hpos' hγ_nonneg hγ_le']

/-- Unconditional radical-linear stepsize bound when `0 < ν` (since `0 < ν ≤ G₀` guarantees
`0 < F₀ + G₀` at every initialization `x₀`). -/
theorem dpClip21_four_mul_LMax_mul_sqrt_le_of_nu_pos {n : ℕ} (hn : 0 < n)
    {f : Fin n → E → ℝ} {fStar LMax γ τ ν : ℝ} (hτ : 0 < τ) (hν : 0 < ν)
    (hLMax : 0 < LMax) (hγ_nonneg : 0 ≤ γ)
    {x₀ : E} (hF₀ : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar)
    (hγ_le : γ ≤ τ ^ 2 / (64 * LMax ^ 2 *
      (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
        Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
          dpClip21ResidualBound f τ ν x₀ * τ /
            (2 * Real.sqrt (2 * dpClip21Eta hn f τ x₀) * LMax))) ^ 2))
    (ζ : ℕ → Fin n → E) :
    4 * LMax * Real.sqrt (γ * dpClip21Lyapunov f fStar γ τ ν
      (dpClip21Eta hn f τ x₀) x₀ 0 ζ 0) ≤ τ / 4 :=
  dpClip21_four_mul_LMax_mul_sqrt_le hn hτ hν.le hLMax hγ_nonneg hF₀
    (add_pos_of_nonneg_of_pos hF₀ (hν.trans_le (nu_le_dpClip21ResidualBound hn f τ hν.le x₀)))
    hγ_le ζ

end DPClipBasicClaims

/-! ### Counterexample to the literal implicit stepsize inequality -/

section DPClipStepsizeErratum

private lemma hasLipschitzGrad_half_sub_sq_dp (a : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (x - a) ^ 2 / 2) (fun x : ℝ ↦ x - a) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / 2) (x - a) x := by
      simpa using (((hasDerivAt_id x).sub_const a).pow 2).div_const 2
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  · rw [show (x - a) - (y - a) = x - y by ring, one_mul]

/-- Counterexample to the literal third stepsize inequality `γ ≤ φ₀ / (B - τ / 2) ^ 2`:
on `ℝ` with `n = 10` smooth `1`-Lipschitz-gradient quadratics (`f₀(x) = (x - 2)^2 / 2`,
`f₁(x) = (x + 2)^2 / 2`, and `f_i(x) = x^2 / 2` for `i ≥ 2`), the average objective
`fAvg(x) = x^2 / 2 + 2 / 5` is `1`-smooth and `1`-Polyak–Łojasiewicz with minimum `fStar = 2 / 5`,
`B = 2 > τ = 1` at `x₀ = 0`, `η = 1 / 2`, and for every admissible noise radius `ν` and raw noise
sequence `ζ`, no positive stepsize `γ > 0` satisfies `γ ≤ φ₀ / (B - τ / 2) ^ 2`. -/
theorem not_exists_pos_stepsize_dpClip21_literal :
    let f : Fin 10 → ℝ → ℝ := fun i x ↦
      if i.1 = 0 then (x - 2) ^ 2 / 2
      else if i.1 = 1 then (x + 2) ^ 2 / 2
      else x ^ 2 / 2
    let fAvg : ℝ → ℝ := fun x ↦ (10 : ℝ)⁻¹ * ∑ i : Fin 10, f i x
    let hn : 0 < 10 := by decide
    (∀ i : Fin 10, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i))) ∧
      TauCeti.HasLipschitzGrad 1 fAvg (gradient fAvg) ∧
      TauCeti.IsPolyakLojasiewicz 1 (2 / 5) fAvg (gradient fAvg) ∧
      dpClip21MaxGradNorm hn f (0 : ℝ) = 2 ∧
      dpClip21Eta hn f 1 (0 : ℝ) = 1 / 2 ∧
      ∀ (ν : ℝ), 0 ≤ ν →
        ν ≤ 1 / (2 * (Real.sqrt (2 * 1 * dpClip21NoiseConst (1 / 2) 1) + 2)) →
        ∀ (ζ : ℕ → Fin 10 → ℝ),
          ¬ ∃ γ : ℝ, 0 < γ ∧
            γ ≤ dpClip21Lyapunov f (2 / 5) γ 1 ν (dpClip21Eta hn f 1 0) 0 0 ζ 0 /
              (dpClip21MaxGradNorm hn f 0 - (1 : ℝ) / 2) ^ 2 := by
  intro f fAvg hn
  have hf_grad : ∀ i : Fin 10,
      TauCeti.HasLipschitzGrad 1 (f i)
        (fun x : ℝ ↦ if i.1 = 0 then x - 2 else if i.1 = 1 then x + 2 else x) := by
    intro i
    fin_cases i <;> simp only [f]
    · simpa using hasLipschitzGrad_half_sub_sq_dp 2
    · simpa [sub_neg_eq_add] using hasLipschitzGrad_half_sub_sq_dp (-2)
    all_goals simpa using hasLipschitzGrad_half_sub_sq_dp 0
  have hf_i : ∀ i : Fin 10, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i)) := by
    intro i
    have hg := funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq (hf_grad i))
    rw [hg]
    exact hf_grad i
  have hfAvg_eq : fAvg = fun x : ℝ ↦ x ^ 2 / 2 + 2 / 5 := by
    ext x
    simp only [fAvg, Fin.sum_univ_succ, Fin.sum_univ_zero, f]
    norm_num
    ring
  have hfAvg_raw : TauCeti.HasLipschitzGrad 1 fAvg (fun x : ℝ ↦ x) := by
    rw [hfAvg_eq]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + 2 / 5) x x := by
      simpa using (((hasDerivAt_id x).pow 2).div_const 2).add_const ((2 : ℝ) / 5)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have hfAvg_grad_eq : gradient fAvg = fun x : ℝ ↦ x :=
    funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hfAvg_raw)
  have hfAvg_smooth : TauCeti.HasLipschitzGrad 1 fAvg (gradient fAvg) := by
    rw [hfAvg_grad_eq]
    exact hfAvg_raw
  have hfAvg_pl : TauCeti.IsPolyakLojasiewicz 1 (2 / 5) fAvg (gradient fAvg) := by
    rw [TauCeti.isPolyakLojasiewicz_iff, hfAvg_grad_eq]
    refine ⟨zero_lt_one, fun x ↦ ?_⟩
    rw [hfAvg_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    constructor <;> nlinarith [sq_nonneg x]
  have hg0 : ∀ i : Fin 10, gradient (f i) 0 =
      if i.1 = 0 then -2 else if i.1 = 1 then 2 else 0 := by
    intro i
    rw [PaperLib.Optimization.HasLipschitzGrad.gradient_eq (hf_grad i) 0]
    split_ifs <;> ring
  have hB : dpClip21MaxGradNorm hn f 0 = 2 := by
    rw [dpClip21MaxGradNorm_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [hg0]
    · have hle := norm_grad_le_dpClip21MaxGradNorm hn f 0 ⟨1, by decide⟩
      rw [← dpClip21MaxGradNorm_def]
      simpa [hg0] using hle
  have hη : dpClip21Eta hn f 1 0 = 1 / 2 := by
    rw [dpClip21Eta_def]
    dsimp only
    rw [hB]
    norm_num
  refine ⟨hf_i, hfAvg_smooth, hfAvg_pl, hB, hη, ?_⟩
  intro ν hν_nn hν_le ζ ⟨γ, hγ_pos, hγ_le⟩
  have hν_quarter : ν ≤ 1 / 4 := by
    have hden : (4 : ℝ) ≤ 2 * (Real.sqrt (2 * 1 * dpClip21NoiseConst (1 / 2) 1) + 2) := by
      linarith [Real.sqrt_nonneg (2 * 1 * dpClip21NoiseConst (1 / 2) 1)]
    exact hν_le.trans (one_div_le_one_div_of_le (by norm_num) hden)
  have hF0 : ((10 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 10, f i 0 - 2 / 5 = 0 := by
    have h := congrFun hfAvg_eq 0
    dsimp only [fAvg] at h
    norm_num at h ⊢
    linarith
  exfalso
  rw [hB, hη] at hγ_le
  have hφ_direct : dpClip21Lyapunov f (2 / 5) γ 1 ν (1 / 2) 0 0 ζ 0 ≤
      4 * γ * ((10 : ℝ)⁻¹ * (2 * (1 + ν) ^ 2 + 8 * ν ^ 2)) := by
    rw [dpClip21Lyapunov_def]
    dsimp only
    rw [dpClip21Iter_zero, hF0, zero_add, show 2 * γ / (1 / 2 : ℝ) = 4 * γ by ring,
      show ((10 : ℕ) : ℝ) = 10 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have herr0 : ∀ i : Fin 10, i.1 = 0 ∨ i.1 = 1 →
        ‖gradient (f i) 0 - dpClip21Vel f γ 1 ν 0 0 ζ 0 i‖ ^ 2 ≤ (1 + ν) ^ 2 := by
      intro i hi
      rw [dpClip21Vel_zero]
      simp only [Pi.zero_apply, sub_zero, zero_add]
      have hgi : ‖gradient (f i) 0‖ = 2 := by
        rcases hi with h0 | h1
        · simp [hg0, h0]
        · simp [hg0, h1]
      have hsub : gradient (f i) 0 - (clip 1 (gradient (f i) 0) + clip ν (ζ 0 i)) =
          -(clip 1 (gradient (f i) 0) - gradient (f i) 0) - clip ν (ζ 0 i) := by module
      have hnorm : ‖gradient (f i) 0 - (clip 1 (gradient (f i) 0) + clip ν (ζ 0 i))‖ ≤
          1 + ν := by
        calc _ ≤ ‖-(clip 1 (gradient (f i) 0) - gradient (f i) 0)‖ + ‖clip ν (ζ 0 i)‖ := by
              rw [hsub]; exact norm_sub_le _ _
          _ = max 0 (‖gradient (f i) 0‖ - 1) + ‖clip ν (ζ 0 i)‖ := by
              rw [norm_neg, norm_clip_sub_eq_max zero_le_one]
          _ ≤ 1 + ν := by
              rw [hgi]
              exact add_le_add (by norm_num) (norm_clip_le hν_nn _)
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have herr_rest : ∀ i : Fin 10, i.1 ≠ 0 → i.1 ≠ 1 →
        ‖gradient (f i) 0 - dpClip21Vel f γ 1 ν 0 0 ζ 0 i‖ ^ 2 ≤ ν ^ 2 := by
      intro i h0 h1
      rw [dpClip21Vel_zero]
      simp only [Pi.zero_apply, sub_zero, zero_add]
      have hgi : gradient (f i) 0 = 0 := by simp [hg0, h0, h1]
      rw [hgi, clip_zero, zero_add, zero_sub, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_clip_le hν_nn _) 2
    calc ∑ i : Fin 10, ‖gradient (f i) 0 - dpClip21Vel f γ 1 ν 0 0 ζ 0 i‖ ^ 2
        ≤ ∑ i : Fin 10, (if i.1 = 0 ∨ i.1 = 1 then (1 + ν) ^ 2 else ν ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with h
          · exact herr0 i h
          · push Not at h
            exact herr_rest i h.1 h.2
      _ = 2 * (1 + ν) ^ 2 + 8 * ν ^ 2 := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
          norm_num
          ring
  have havg_lt : 4 * ((10 : ℝ)⁻¹ * (2 * (1 + ν) ^ 2 + 8 * ν ^ 2)) < (2 - (1 : ℝ) / 2) ^ 2 := by
    nlinarith [hν_nn, hν_quarter]
  have hdiv : γ * (2 - (1 : ℝ) / 2) ^ 2 ≤
      dpClip21Lyapunov f (2 / 5) γ 1 ν (1 / 2) 0 0 ζ 0 :=
    (le_div_iff₀ (by norm_num)).1 hγ_le
  nlinarith

end DPClipStepsizeErratum

end Papers.arxiv_2305_18929

end
