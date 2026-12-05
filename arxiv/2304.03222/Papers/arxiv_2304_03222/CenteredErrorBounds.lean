module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Warren Hare, Gabriel Jarry-Bolduc, and Chayne Planiden, "A matrix algebra approach to approximate
Hessians", arXiv:2304.03222, https://arxiv.org/abs/2304.03222 (DOI: 10.1093/imanum/drad056, IMA
Journal of Numerical Analysis, 2023). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2304_03222.ErrorBounds

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Bounds for the Generalized Centered Simplex Hessian

Third-order Taylor remainder calculus on Euclidean balls, Generalized Centered Simplex Hessian
(GCSH) error bounds in the general and uniform second-stage regimes (Theorem 4.3), order-2 accuracy
corollaries, and a non-degenerate `ℝ²` quartic-cubic witness jointly inhabiting all hypotheses of
Theorems 4.2 and 4.3 for Hare, Jarry-Bolduc, and Planiden, *A matrix algebra approach to
approximate Hessians* (`arXiv:2304.03222`, Section 4, lines 736–801).

## Source correspondence
- Third-order Taylor remainder on Euclidean balls (eqs. (766)–(770)):
  `abs_sub_taylor3_ball_le`.
- Theorem 4.3 (lines 736–792):
  `norm_centeredSimplexHessian_sub_projSubspacePair_le`,
  `norm_projSubspacePair_centeredSimplexHessian_sub_eq_and_le`,
  `norm_centeredSimplexHessianUnif_sub_projSubspacePairUnif_le`,
  `norm_projSubspacePairUnif_centeredSimplexHessianUnif_sub_eq_and_le`.
- Order-2 accuracy remarks (lines 794–799):
  `centeredSimplexHessian_order_two_scaling`,
  `providesOrderTwoAccuracy_centeredSimplexHessian_full`,
  `providesOrderTwoAccuracy_centeredSimplexHessianUnif_self`.
- Intended-domain `ℝ²` non-vacuity witness for Theorems 4.2 and 4.3:
  `exists_quartic_cubic_r2_joint_error_bound_witness`.
-/

public section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2304_03222

/-! ### 1. Third-order Taylor remainder on Euclidean balls -/

section ThirdOrderTaylor

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {Δbar L : ℝ}

private lemma fderiv_eq_inner_gradient {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (d : EuclideanSpace ℝ (Fin n)) : fderiv ℝ f x d = ⟪gradient f x, d⟫_ℝ := by
  have hg : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have heq := ContinuousLinearMap.ext_iff.mp (hf.hasFDerivAt.unique hg) d
  simpa only [innerSL_apply_apply] using heq

private lemma iteratedFDeriv_two_eq_hessianMatrix {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (u v : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 f x ![u, v] = u.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ v.ofLp) := by
  have hsymm := isSymm_hessianMatrix_of_contDiffAt hf
  rw [iteratedFDeriv_two_apply]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← TauCeti.inner_hessianOperator_left, ← toEuclideanCLM_hessianMatrix_eq,
    inner_hessianMatrix_mulVec, hsymm.dotProduct_mulVec_comm]

private lemma iteratedFDeriv_three_neg (x d : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 3 f x ![-d, -d, -d] = -iteratedFDeriv ℝ 3 f x ![d, d, d] := by
  have hvec : (![-d, -d, -d] : Fin 3 → EuclideanSpace ℝ (Fin n)) =
      fun i ↦ (-1 : ℝ) • ![d, d, d] i := by
    ext i; fin_cases i <;> simp
  rw [hvec, ContinuousMultilinearMap.map_smul_univ]
  norm_num

private lemma hasDerivAt_iteratedFDeriv_seg {d : EuclideanSpace ℝ (Fin n)} {k : ℕ} {t : ℝ}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) f (x₀ + t • d)) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k f (x₀ + s • d) (fun _ ↦ d))
      (iteratedFDeriv ℝ (k + 1) f (x₀ + t • d) (fun _ ↦ d)) t := by
  have hseg : HasDerivAt (fun s : ℝ ↦ x₀ + s • d) d t :=
    (((hasDerivAt_id t).smul_const d).const_add x₀).congr_deriv (by simp)
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x₀ + t • d) :=
    (hf.iteratedFDeriv_right (m := (1 : ℕ∞)) (i := k)
      (by exact_mod_cast (Nat.add_comm 1 k).le)).differentiableAt one_ne_zero
  let ev : (EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ℝ (fun _ ↦ d)
  have hcomp := (ev.hasFDerivAt.comp (x₀ + t • d) hdiff.hasFDerivAt).comp_hasDerivAt t hseg
  refine hcomp.congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply]
  exact (iteratedFDeriv_succ_apply_left (fun _ : Fin (k + 1) ↦ d)).symm

/-- **Third-order Taylor remainder bound on an open Euclidean ball**: if `f` is `C³` on
`Metric.ball x₀ Δbar` and `iteratedFDeriv ℝ 3 f` is `L`-Lipschitz on `Metric.ball x₀ Δbar`, then
for every step `d` with `x₀ + d ∈ Metric.ball x₀ Δbar`, the third-order Taylor remainder is at most
`(L / 24) * ‖d‖ ^ 4`. -/
theorem abs_sub_taylor3_ball_le (hΔbar : 0 < Δbar)
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    {d : EuclideanSpace ℝ (Fin n)} (hd : x₀ + d ∈ Metric.ball x₀ Δbar) :
    |f (x₀ + d) - f x₀ - ⟪gradient f x₀, d⟫_ℝ -
        (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ d.ofLp)) -
        (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f x₀ ![d, d, d]| ≤ (L / 24) * ‖d‖ ^ 4 := by
  have hx₀ : x₀ ∈ Metric.ball x₀ Δbar := Metric.mem_ball_self hΔbar
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • d ∈ Metric.ball x₀ Δbar := fun t ht ↦ by
    simpa using (convex_ball x₀ Δbar).add_smul_sub_mem hx₀ hd ht
  have hc3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f (x₀ + t • d) := fun t ht ↦
    (hf (x₀ + t • d) (hmem t ht)).contDiffAt (Metric.isOpen_ball.mem_nhds (hmem t ht))
  let g₀ : ℝ → ℝ := fun t ↦ f (x₀ + t • d)
  let g₁ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 1 f (x₀ + t • d) (fun _ ↦ d)
  let g₂ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 2 f (x₀ + t • d) (fun _ ↦ d)
  let g₃ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 3 f (x₀ + t • d) (fun _ ↦ d)
  let φ : ℝ → ℝ := fun t ↦
    g₀ t + (1 - t) * g₁ t + ((1 - t) ^ 2 / 2) * g₂ t + ((1 - t) ^ 3 / 6) * g₃ 0
  let φ' : ℝ → ℝ := fun t ↦ ((1 - t) ^ 2 / 2) * (g₃ t - g₃ 0)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    rw [Set.uIcc_of_le zero_le_one]; intro t ht
    have hct := hc3 t ht
    have hd₀ : HasDerivAt g₀ (g₁ t) t := by
      have h := hasDerivAt_iteratedFDeriv_seg (k := 0) (hct.of_le (by norm_num))
      simpa [g₀, g₁, iteratedFDeriv_zero_apply] using h
    have hd₁ : HasDerivAt g₁ (g₂ t) t :=
      hasDerivAt_iteratedFDeriv_seg (k := 1) (hct.of_le (by norm_num))
    have hd₂ : HasDerivAt g₂ (g₃ t) t :=
      hasDerivAt_iteratedFDeriv_seg (k := 2) hct
    have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have ht1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * g₁ s) ((-1) * g₁ t + (1 - t) * g₂ t) t :=
      h1t.mul hd₁
    have ht2 : HasDerivAt (fun s : ℝ ↦ ((1 - s) ^ 2 / 2) * g₂ s)
        (((2 * (1 - t) ^ 1 * (-1)) / 2) * g₂ t + ((1 - t) ^ 2 / 2) * g₃ t) t :=
      ((h1t.pow 2).div_const 2).mul hd₂
    have ht3 : HasDerivAt (fun s : ℝ ↦ ((1 - s) ^ 3 / 6) * g₃ 0)
        (((3 * (1 - t) ^ 2 * (-1)) / 6) * g₃ 0) t :=
      ((h1t.pow 3).div_const 6).mul_const (g₃ 0)
    exact (((hd₀.add ht1).add ht2).add ht3).congr_deriv (by dsimp [φ']; ring)
  have hg₃_cont : ContinuousOn g₃ (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have hseg_cont : ContinuousAt (fun s : ℝ ↦ x₀ + s • d) t :=
      Continuous.continuousAt (by fun_prop)
    have hcont3 : ContinuousAt (iteratedFDeriv ℝ 3 f) (x₀ + t • d) :=
      ((hc3 t ht).iteratedFDeriv_right (m := 0) (i := 3) (by norm_num)).continuousAt
    let ev3 : (EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ (fun _ ↦ d)
    have hcomp1 : ContinuousAt (fun s : ℝ ↦ iteratedFDeriv ℝ 3 f (x₀ + s • d)) t :=
      ContinuousAt.comp (g := iteratedFDeriv ℝ 3 f) (f := fun s : ℝ ↦ x₀ + s • d) hcont3 hseg_cont
    exact (ContinuousAt.comp (g := ev3)
      (f := fun s : ℝ ↦ iteratedFDeriv ℝ 3 f (x₀ + s • d))
      ev3.continuous.continuousAt hcomp1).continuousWithinAt
  have hint : IntervalIntegrable φ' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact ((Continuous.continuousOn (by fun_prop)).mul
      (hg₃_cont.sub continuousOn_const)).integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hφ1 : φ 1 = f (x₀ + d) := by simp [φ, g₀]
  have hc3_0 : ContDiffAt ℝ 3 f x₀ := by simpa using hc3 0 ⟨le_rfl, zero_le_one⟩
  have h1_eq : g₁ 0 = ⟪gradient f x₀, d⟫_ℝ := by
    simp only [g₁, zero_smul, add_zero, iteratedFDeriv_one_apply]
    exact fderiv_eq_inner_gradient (hc3_0.differentiableAt (by norm_num)) d
  have h2_eq : g₂ 0 = d.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ d.ofLp) := by
    have hfun : (fun _ : Fin 2 ↦ d) = ![d, d] := by ext i; fin_cases i <;> rfl
    simpa only [g₂, zero_smul, add_zero, hfun] using
      iteratedFDeriv_two_eq_hessianMatrix (hc3_0.of_le (by norm_num)) d d
  have h3_eq : g₃ 0 = iteratedFDeriv ℝ 3 f x₀ ![d, d, d] := by
    have hfun : (fun _ : Fin 3 ↦ d) = ![d, d, d] := by ext i; fin_cases i <;> rfl
    simp [g₃, hfun]
  have hφ0 : φ 0 = f x₀ + ⟪gradient f x₀, d⟫_ℝ +
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ d.ofLp)) +
      (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f x₀ ![d, d, d] := by
    simp only [φ, g₀, zero_smul, add_zero, sub_zero, one_mul, one_pow, h1_eq, h2_eq, h3_eq]
  have hrem_eq : f (x₀ + d) - f x₀ - ⟪gradient f x₀, d⟫_ℝ -
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ d.ofLp)) -
      (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f x₀ ![d, d, d] = ∫ t in (0 : ℝ)..1, φ' t := by
    linarith [hftc, hφ1, hφ0]
  have hbound_φ' : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖φ' t‖ ≤ (((1 - t) ^ 2 / 2) * t) * (L * ‖d‖ ^ 4) := fun t ht ↦ by
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hg3_diff : |g₃ t - g₃ 0| ≤ L * t * ‖d‖ ^ 4 := by
      have hsub : g₃ t - g₃ 0 =
          (iteratedFDeriv ℝ 3 f (x₀ + t • d) - iteratedFDeriv ℝ 3 f x₀) (fun _ ↦ d) := by
        simp [g₃]
      rw [hsub, ← Real.norm_eq_abs]
      calc ‖(iteratedFDeriv ℝ 3 f (x₀ + t • d) - iteratedFDeriv ℝ 3 f x₀) (fun _ ↦ d)‖
          ≤ ‖iteratedFDeriv ℝ 3 f (x₀ + t • d) - iteratedFDeriv ℝ 3 f x₀‖ *
              ∏ _i : Fin 3, ‖d‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ (L * ‖(x₀ + t • d) - x₀‖) * ‖d‖ ^ 3 := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact mul_le_mul_of_nonneg_right (hL _ (hmem t ht_Icc) x₀ hx₀) (by positivity)
        _ = L * t * ‖d‖ ^ 4 := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2)]
    exact (mul_le_mul_of_nonneg_left hg3_diff (by positivity)).trans_eq (by ring)
  have hint_poly : IntervalIntegrable (fun t : ℝ ↦ (((1 - t) ^ 2 / 2) * t) * (L * ‖d‖ ^ 4))
      volume 0 1 := (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hpoly_val : ∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 / 2) * t) * (L * ‖d‖ ^ 4) =
      (L / 24) * ‖d‖ ^ 4 := by
    let P : ℝ → ℝ := fun t ↦ (t ^ 2 / 4 - t ^ 3 / 3 + t ^ 4 / 8) * (L * ‖d‖ ^ 4)
    have hP : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt P ((((1 - t) ^ 2 / 2) * t) * (L * ‖d‖ ^ 4)) t := fun t _ ↦ by
      have hdP := ((((hasDerivAt_pow 2 t).div_const 4).sub
        ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 4 t).div_const 8)).mul_const (L * ‖d‖ ^ 4)
      exact hdP.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint_poly]
    dsimp [P]; ring
  rw [hrem_eq, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t ht ↦ hbound_φ' t ht) hint_poly).trans_eq hpoly_val

end ThirdOrderTaylor

/-! ### 2. Error bounds for the GCSH (Theorem 4.3) and order-2 accuracy -/

section GCSHErrorBounds

open scoped Matrix.Norms.L2Operator

variable {n m k₀ : ℕ} {k : Fin m → ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
variable {S : Matrix (Fin n) (Fin m) ℝ} {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ}
variable {Tbar : Matrix (Fin n) (Fin k₀) ℝ} {Δbar Δ₀ L : ℝ}

private lemma lipschitz_nonneg_of_matrixRadius_pos (hΔbar : 0 < Δbar) (hS : 0 < matrixRadius S)
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖) : 0 ≤ L := by
  have hm : Nonempty (Fin m) := nonempty_fin_of_matrixRadius_pos hS
  obtain ⟨i, hi⟩ := @exists_norm_colVec_eq_matrixRadius n m hm S
  let c : ℝ := Δbar / (2 * matrixRadius S)
  have hc_pos : 0 < c := div_pos hΔbar (mul_pos two_pos hS)
  have hnorm : ‖c • colVec S i‖ = Δbar / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hi]
    dsimp [c]; field_simp [hS.ne']
  have hy_ball : x₀ + c • colVec S i ∈ Metric.ball x₀ Δbar := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]; linarith
  have hstep := (norm_nonneg _).trans (hL (x₀ + c • colVec S i) hy_ball x₀
    (Metric.mem_ball_self hΔbar))
  rw [add_sub_cancel_left, hnorm] at hstep
  nlinarith

private lemma abs_centeredRowDiff_sub_hessian_le {s : EuclideanSpace ℝ (Fin n)} {rS : ℝ}
    {Tk : Matrix (Fin n) (Fin k₀) ℝ} (hΔbar : 0 < Δbar) (hL_nn : 0 ≤ L) (hs_norm : ‖s‖ ≤ rS)
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    (hball_pos : Metric.closedBall (x₀ + s) (matrixRadius Tk) ⊆ Metric.ball x₀ Δbar)
    (hball_neg : Metric.closedBall (x₀ - s) (matrixRadius Tk) ⊆ Metric.ball x₀ Δbar)
    (j : Fin k₀) :
    |centeredSimplexRowDiff f x₀ s Tk j -
        s.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ (colVec Tk j).ofLp)| ≤
      (1 / 8 : ℝ) * L * (rS + matrixRadius Tk) ^ 4 := by
  set t := colVec Tk j
  have ht_norm : ‖t‖ ≤ matrixRadius Tk := norm_colVec_le_matrixRadius Tk j
  have hrT_nn : 0 ≤ matrixRadius Tk := matrixRadius_nonneg Tk
  have hrS_nn : 0 ≤ rS := (norm_nonneg s).trans hs_norm
  have hs_pos : x₀ + s ∈ Metric.ball x₀ Δbar := hball_pos (Metric.mem_closedBall_self hrT_nn)
  have hs_neg : x₀ + (-s) ∈ Metric.ball x₀ Δbar := by
    simpa [sub_eq_add_neg] using hball_neg (Metric.mem_closedBall_self hrT_nn)
  have hst_pos : x₀ + (s + t) ∈ Metric.ball x₀ Δbar := by
    rw [← add_assoc]; exact hball_pos (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact ht_norm)
  have hst_neg : x₀ + (-(s + t)) ∈ Metric.ball x₀ Δbar := by
    have hmem : x₀ - s - t ∈ Metric.ball x₀ Δbar := hball_neg (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact ht_norm)
    convert hmem using 1; abel
  have ht_pos : x₀ + t ∈ Metric.ball x₀ Δbar := by
    have hmid1 : x₀ + s + t ∈ Metric.ball x₀ Δbar := by rwa [add_assoc]
    have hmid2 : x₀ - s + t ∈ Metric.ball x₀ Δbar := hball_neg (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact ht_norm)
    have hconv := (convex_ball x₀ Δbar) hmid1 hmid2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hconv using 1; module
  have ht_neg : x₀ + (-t) ∈ Metric.ball x₀ Δbar := by
    have hmid1 : x₀ + s - t ∈ Metric.ball x₀ Δbar := hball_pos (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact ht_norm)
    have hmid2 : x₀ - s - t ∈ Metric.ball x₀ Δbar := hball_neg (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact ht_norm)
    have hconv := (convex_ball x₀ Δbar) hmid1 hmid2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hconv using 1; module
  let R3 : EuclideanSpace ℝ (Fin n) → ℝ := fun d ↦
    f (x₀ + d) - f x₀ - ⟪gradient f x₀, d⟫_ℝ -
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ d.ofLp)) -
      (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f x₀ ![d, d, d]
  have hsymm : (hessianMatrix f x₀).IsSymm := isSymm_hessianMatrix_of_contDiffAt
    (((hf x₀ (Metric.mem_ball_self hΔbar)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hΔbar))).of_le (by norm_num))
  have hquad_add : (s + t).ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ (s + t).ofLp) =
      s.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ s.ofLp) + t.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ t.ofLp) +
        2 * (s.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ t.ofLp)) := by
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    rw [hsymm.dotProduct_mulVec_comm (x := t.ofLp) (y := s.ofLp)]; ring
  have hdecomp : centeredSimplexRowDiff f x₀ s Tk j -
      s.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ t.ofLp) =
      (1 / 2 : ℝ) * (R3 (s + t) + R3 (-(s + t)) - R3 s - R3 (-s) - R3 t - R3 (-t)) := by
    rw [centeredSimplexRowDiff_apply]
    have hp1 : x₀ + s + t = x₀ + (s + t) := add_assoc x₀ s t
    have hp2 : x₀ - s - t = x₀ + (-(s + t)) := by abel
    have hp3 : x₀ - s = x₀ + (-s) := sub_eq_add_neg x₀ s
    have hp4 : x₀ - t = x₀ + (-t) := sub_eq_add_neg x₀ t
    rw [hp1, hp2, hp3, hp4]
    simp only [R3, inner_neg_right, iteratedFDeriv_three_neg, WithLp.ofLp_neg, Matrix.mulVec_neg,
      neg_dotProduct, dotProduct_neg, neg_neg]
    rw [hquad_add]; ring
  have hR_le : ∀ {d : EuclideanSpace ℝ (Fin n)}, x₀ + d ∈ Metric.ball x₀ Δbar →
      ‖d‖ ≤ rS + matrixRadius Tk → |R3 d| ≤ (L / 24) * (rS + matrixRadius Tk) ^ 4 :=
    fun {d} hd hdn ↦ (abs_sub_taylor3_ball_le hΔbar hf hL hd).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d) hdn 4)
        (div_nonneg hL_nn (by norm_num)))
  have hst_le : ‖s + t‖ ≤ rS + matrixRadius Tk :=
    (norm_add_le s t).trans (add_le_add hs_norm ht_norm)
  have hs_le : ‖s‖ ≤ rS + matrixRadius Tk := hs_norm.trans (le_add_of_nonneg_right hrT_nn)
  have ht_le : ‖t‖ ≤ rS + matrixRadius Tk := ht_norm.trans (le_add_of_nonneg_left hrS_nn)
  have h6 : |R3 (s + t) + R3 (-(s + t)) - R3 s - R3 (-s) - R3 t - R3 (-t)| ≤
      6 * ((L / 24) * (rS + matrixRadius Tk) ^ 4) := by
    have htri : |R3 (s + t) + R3 (-(s + t)) - R3 s - R3 (-s) - R3 t - R3 (-t)| ≤
        |R3 (s + t)| + |R3 (-(s + t))| + |R3 s| + |R3 (-s)| + |R3 t| + |R3 (-t)| :=
      (abs_sub _ _).trans <| add_le_add ((abs_sub _ _).trans <| add_le_add
        ((abs_sub _ _).trans <| add_le_add ((abs_sub _ _).trans <| add_le_add
          (abs_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
    have b1 := hR_le hst_pos hst_le
    have b2 := hR_le hst_neg (by simpa only [norm_neg] using hst_le)
    have b3 := hR_le hs_pos hs_le
    have b4 := hR_le hs_neg (by simpa only [norm_neg] using hs_le)
    have b5 := hR_le ht_pos ht_le
    have b6 := hR_le ht_neg (by simpa only [norm_neg] using ht_le)
    linarith
  rw [hdecomp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left h6 (by norm_num)).trans_eq (by ring)

/-- **Core error bound for the generalized centered simplex Hessian**: without any rank condition on
`S` or `T`, if `f` is `C³` on `Metric.ball x₀ Δbar` with `L`-Lipschitz third Fréchet derivative and
the closed balls `Metric.closedBall (x₀ ± colVec S i) (matrixRadius (T i))` lie inside
`Metric.ball x₀ Δbar`, then `‖centeredSimplexHessian f x₀ S T - projSubspacePair S T (hessianMatrix
f x₀)‖` is bounded by `2 m √k L (Δ_u / Δ_l)² ‖(Ŝᵀ)†‖ (max_i ‖T̂_i†‖) Δ_u²`. -/
theorem norm_centeredSimplexHessian_sub_projSubspacePair_le (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hT : ∀ i : Fin m, 0 < matrixRadius (T i))
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    (hball_pos : ∀ i : Fin m,
      Metric.closedBall (x₀ + colVec S i) (matrixRadius (T i)) ⊆ Metric.ball x₀ Δbar)
    (hball_neg : ∀ i : Fin m,
      Metric.closedBall (x₀ - colVec S i) (matrixRadius (T i)) ⊆ Metric.ball x₀ Δbar) :
    ‖centeredSimplexHessian f x₀ S T - projSubspacePair S T (hessianMatrix f x₀)‖ ≤
      2 * (m : ℝ) * Real.sqrt (maxColCount k) * L * (maxRadius S T / minRadius S T) ^ 2 *
        ‖(normalizedMatrix S)ᵀ.pinv‖ * maxNormNormalizedPinv T * (maxRadius S T) ^ 2 := by
  have hL_nn := lipschitz_nonneg_of_matrixRadius_pos hΔbar hS hL
  rw [centeredSimplexHessian_eq_pinv_mul]
  exact (norm_pinv_mul_sub_projSubspacePair_le (S := S) (T := T) (H := hessianMatrix f x₀)
    (M := centeredSimplexHessianDiff f x₀ S T)
    (r := fun i ↦ (centeredSimplexRowDiff f x₀ (colVec S i) (T i)).ofLp)
    (C := (1 / 8 : ℝ) * L) (p := 4) (by norm_num) (mul_nonneg (by norm_num) hL_nn) hS hT
    (fun i q ↦ centeredSimplexHessianDiff_apply f x₀ S T i q) fun i j ↦
      abs_centeredRowDiff_sub_hessian_le hΔbar hL_nn (norm_colVec_le_matrixRadius S i) hf hL
        (hball_pos i) (hball_neg i) j).trans_eq (by simp only [show 4 - 2 = 2 from rfl]; ring)

/-- **Error bound and projection equality for the GCSH**: when `S` has full column rank or every
`T i` has full row rank, projecting the GCSH onto `(S, T)` leaves the approximation error unchanged
and satisfies the order-2 error bound. -/
theorem norm_projSubspacePair_centeredSimplexHessian_sub_eq_and_le (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hT : ∀ i : Fin m, 0 < matrixRadius (T i))
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    (hball_pos : ∀ i : Fin m,
      Metric.closedBall (x₀ + colVec S i) (matrixRadius (T i)) ⊆ Metric.ball x₀ Δbar)
    (hball_neg : ∀ i : Fin m,
      Metric.closedBall (x₀ - colVec S i) (matrixRadius (T i)) ⊆ Metric.ball x₀ Δbar)
    (hcase : S.rank = m ∨ ∀ i : Fin m, (T i).rank = n) :
    ‖projSubspacePair S T (centeredSimplexHessian f x₀ S T) -
          projSubspacePair S T (hessianMatrix f x₀)‖ =
        ‖centeredSimplexHessian f x₀ S T - projSubspacePair S T (hessianMatrix f x₀)‖ ∧
      ‖centeredSimplexHessian f x₀ S T - projSubspacePair S T (hessianMatrix f x₀)‖ ≤
        2 * (m : ℝ) * Real.sqrt (maxColCount k) * L * (maxRadius S T / minRadius S T) ^ 2 *
          ‖(normalizedMatrix S)ᵀ.pinv‖ * maxNormNormalizedPinv T * (maxRadius S T) ^ 2 :=
  ⟨by rw [projSubspacePair_centeredSimplexHessian f x₀ hcase],
    norm_centeredSimplexHessian_sub_projSubspacePair_le hΔbar hS hT hf hL hball_pos hball_neg⟩

/-- **Error bound for the uniform GCSH**: for a uniform second-stage direction matrix `Tbar`
(without any rank condition), the uniform GCSH error satisfies the sharper `2 √(mk)` order-2
bound. -/
theorem norm_centeredSimplexHessianUnif_sub_projSubspacePairUnif_le (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hTbar : 0 < matrixRadius Tbar)
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    (hball_pos : ∀ i : Fin m,
      Metric.closedBall (x₀ + colVec S i) (matrixRadius Tbar) ⊆ Metric.ball x₀ Δbar)
    (hball_neg : ∀ i : Fin m,
      Metric.closedBall (x₀ - colVec S i) (matrixRadius Tbar) ⊆ Metric.ball x₀ Δbar) :
    ‖centeredSimplexHessianUnif f x₀ S Tbar -
        projSubspacePairUnif S Tbar (hessianMatrix f x₀)‖ ≤
      2 * Real.sqrt (m * k₀ : ℝ) * L *
        (max (matrixRadius S) (matrixRadius Tbar) / min (matrixRadius S) (matrixRadius Tbar)) *
        ‖(normalizedMatrix S)ᵀ.pinv‖ * ‖(normalizedMatrix Tbar).pinv‖ *
        (max (matrixRadius S) (matrixRadius Tbar)) ^ 2 := by
  have hL_nn := lipschitz_nonneg_of_matrixRadius_pos hΔbar hS hL
  rw [centeredSimplexHessianUnif_eq_pinv_mul_pinv]
  exact (norm_pinv_mul_pinv_sub_projSubspacePairUnif_le (S := S) (Tbar := Tbar)
    (H := hessianMatrix f x₀)
    (D := Matrix.of fun i j ↦ centeredSimplexRowDiff f x₀ (colVec S i) Tbar j)
    (C := (1 / 8 : ℝ) * L) (p := 4) (by norm_num) (mul_nonneg (by norm_num) hL_nn)
    hS hTbar fun i j ↦ by
      rw [Matrix.of_apply]
      exact abs_centeredRowDiff_sub_hessian_le hΔbar hL_nn (norm_colVec_le_matrixRadius S i) hf hL
        (hball_pos i) (hball_neg i) j).trans_eq (by simp only [show 4 - 2 = 2 from rfl]; ring)

/-- **Combined projection equality and order-2 error bound for the uniform GCSH**. -/
theorem norm_projSubspacePairUnif_centeredSimplexHessianUnif_sub_eq_and_le (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hTbar : 0 < matrixRadius Tbar)
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    (hball_pos : ∀ i : Fin m,
      Metric.closedBall (x₀ + colVec S i) (matrixRadius Tbar) ⊆ Metric.ball x₀ Δbar)
    (hball_neg : ∀ i : Fin m,
      Metric.closedBall (x₀ - colVec S i) (matrixRadius Tbar) ⊆ Metric.ball x₀ Δbar) :
    ‖projSubspacePairUnif S Tbar (centeredSimplexHessianUnif f x₀ S Tbar) -
          projSubspacePairUnif S Tbar (hessianMatrix f x₀)‖ =
        ‖centeredSimplexHessianUnif f x₀ S Tbar -
          projSubspacePairUnif S Tbar (hessianMatrix f x₀)‖ ∧
      ‖centeredSimplexHessianUnif f x₀ S Tbar -
          projSubspacePairUnif S Tbar (hessianMatrix f x₀)‖ ≤
        2 * Real.sqrt (m * k₀ : ℝ) * L *
          (max (matrixRadius S) (matrixRadius Tbar) / min (matrixRadius S) (matrixRadius Tbar)) *
          ‖(normalizedMatrix S)ᵀ.pinv‖ * ‖(normalizedMatrix Tbar).pinv‖ *
          (max (matrixRadius S) (matrixRadius Tbar)) ^ 2 :=
  ⟨by rw [projSubspacePairUnif_centeredSimplexHessianUnif],
    norm_centeredSimplexHessianUnif_sub_projSubspacePairUnif_le hΔbar hS hTbar hf hL
      hball_pos hball_neg⟩

/-- **Order-2 scaling bound for the GCSH** under uniform positive scaling `Δ ↦ (Δ • S, Δ • T)`. -/
theorem centeredSimplexHessian_order_two_scaling (hΔbar : 0 < Δbar) (hS : 0 < matrixRadius S)
    (hT : ∀ i : Fin m, 0 < matrixRadius (T i)) (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    (hbound : Δ₀ * (matrixRadius S + maxTRadius T) < Δbar) :
    ∃ κ : ℝ, ∀ Δ ∈ Set.Ioc 0 Δ₀, ‖centeredSimplexHessian f x₀ (Δ • S) (fun i ↦ Δ • T i) -
      projSubspacePair S T (hessianMatrix f x₀)‖ ≤ κ * Δ ^ 2 := by
  refine ⟨2 * (m : ℝ) * Real.sqrt (maxColCount k) * L * (maxRadius S T / minRadius S T) ^ 2 *
    ‖(normalizedMatrix S)ᵀ.pinv‖ * maxNormNormalizedPinv T * (maxRadius S T) ^ 2, fun Δ hΔ ↦ ?_⟩
  have hΔ_pos := hΔ.1
  have hrad_lt : ∀ i : Fin m, Δ * (matrixRadius S + matrixRadius (T i)) < Δbar := fun i ↦
    (mul_le_mul hΔ.2 (add_le_add le_rfl (matrixRadius_le_maxTRadius T i))
      (add_nonneg hS.le (hT i).le) (hΔ_pos.le.trans hΔ.2)).trans_lt hbound
  have hmain := norm_centeredSimplexHessian_sub_projSubspacePair_le hΔbar
    (by rw [matrixRadius_smul, abs_of_pos hΔ_pos]; exact mul_pos hΔ_pos hS)
    (fun i ↦ by rw [matrixRadius_smul, abs_of_pos hΔ_pos]; exact mul_pos hΔ_pos (hT i)) hf hL
    (fun i y hy ↦ by
      rw [Metric.mem_closedBall, matrixRadius_smul, abs_of_pos hΔ_pos] at hy
      have hd : dist (x₀ + colVec (Δ • S) i) x₀ ≤ Δ * matrixRadius S := by
        rw [dist_eq_norm, add_sub_cancel_left, colVec_smul, norm_smul,
          Real.norm_of_nonneg hΔ_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_colVec_le_matrixRadius S i) hΔ_pos.le
      exact (dist_triangle _ _ _).trans_lt ((add_le_add hy hd).trans_lt (by linarith [hrad_lt i])))
    (fun i y hy ↦ by
      rw [Metric.mem_closedBall, matrixRadius_smul, abs_of_pos hΔ_pos] at hy
      have hd : dist (x₀ - colVec (Δ • S) i) x₀ ≤ Δ * matrixRadius S := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, colVec_smul, norm_smul,
          Real.norm_of_nonneg hΔ_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_colVec_le_matrixRadius S i) hΔ_pos.le
      exact (dist_triangle _ _ _).trans_lt ((add_le_add hy hd).trans_lt (by linarith [hrad_lt i])))
  rw [projSubspacePair_smul S T hΔ_pos.ne', normalizedMatrix_smul_pos hΔ_pos,
    maxNormNormalizedPinv_smul_pos hΔ_pos, maxRadius_smul_pos S T hΔ_pos,
    minRadius_smul_pos S T hΔ_pos, mul_div_mul_left _ _ hΔ_pos.ne'] at hmain
  exact hmain.trans_eq (by ring)

/-- **Order-2 accuracy of the full Hessian via the GCSH** when `S` and every `T i` have full row
rank `n`. -/
theorem providesOrderTwoAccuracy_centeredSimplexHessian_full (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hT : ∀ i : Fin m, 0 < matrixRadius (T i))
    (hS_rank : S.rank = n) (hT_rank : ∀ i : Fin m, (T i).rank = n)
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    (hbound : Δ₀ * (matrixRadius S + maxTRadius T) < Δbar) :
    ProvidesOrderNAccuracy 2 (hessianMatrix f x₀) x₀ Δ₀
      (fun Δ ↦ quadraticEval 0 0 (centeredSimplexHessian f x₀ (Δ • S) (fun i ↦ Δ • T i))) := by
  rw [providesOrderNAccuracy_iff]
  obtain ⟨κ, hκ⟩ := centeredSimplexHessian_order_two_scaling hΔbar hS hT hf hL hbound
  have hsymm := isSymm_hessianMatrix_of_contDiffAt
    (((hf x₀ (Metric.mem_ball_self hΔbar)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hΔbar))).of_le (by norm_num))
  refine ⟨κ, fun Δ hΔ ↦ ?_⟩
  rw [show hessianMatrix (quadraticEval 0 0 _) x₀ = _ from
      (hessianMatrix_def _ _).trans (hessianMatrixWithin_univ_quadraticEval _ _ _ _)]
  exact (norm_sub_symmetrize_le hsymm _).trans
    (by simpa only [projSubspacePair_eq_self_of_rank_eq hS_rank hT_rank] using hκ Δ hΔ)

/-- **Order-2 accuracy of the partial Hessian via the symmetric uniform GCSH** for nonzero `S`. -/
theorem providesOrderTwoAccuracy_centeredSimplexHessianUnif_self (hΔbar : 0 < Δbar)
    (hS : 0 < matrixRadius S) (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.ball x₀ Δbar, ∀ y ∈ Metric.ball x₀ Δbar,
      ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L * ‖x - y‖)
    (hbound : Δ₀ * (2 * matrixRadius S) < Δbar) :
    ProvidesOrderNAccuracy 2 (projSubspacePairUnif S S (hessianMatrix f x₀)) x₀ Δ₀
      (fun Δ ↦ quadraticEval 0 0 (centeredSimplexHessianUnif f x₀ (Δ • S) (Δ • S))) := by
  rw [providesOrderNAccuracy_iff]
  obtain ⟨κ, hκ⟩ := centeredSimplexHessian_order_two_scaling hΔbar hS (fun _ : Fin m ↦ hS) hf hL
    (by rw [@maxTRadius_const n m m (nonempty_fin_of_matrixRadius_pos hS) S]
        simpa [two_mul] using hbound)
  refine ⟨κ, fun Δ hΔ ↦ ?_⟩
  rw [show hessianMatrix (quadraticEval 0 0 _) x₀ = _ from (hessianMatrix_def _ _).trans
      (hessianMatrixWithin_univ_quadraticEval_of_isSymm
        (isSymm_centeredSimplexHessianUnif_self f x₀ _) x₀), norm_sub_rev]
  simpa only [centeredSimplexHessian_const, projSubspacePair_const] using hκ Δ hΔ

end GCSHErrorBounds

/-! ### 3. Intended-domain `ℝ²` non-vacuity witness for Theorems 4.2 and 4.3 -/

section NonVacuityWitness

open scoped Matrix.Norms.L2Operator

private noncomputable def witnessFunR2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 4 / 24 + (x 1) ^ 4 / 24 + (x 0) ^ 3 / 6

private noncomputable def witnessS : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 1 / 4; 0, 1 / 4]

private noncomputable def witnessTbar : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 4 : ℝ), 0; 1 / 4, 1 / 4]

private lemma iteratedFDeriv_three_quartic_div_24 (t : ℝ) :
    iteratedFDeriv ℝ 3 (fun y : ℝ ↦ y ^ 4 / 24) t =
      t • (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ) := by
  refine ContinuousMultilinearMap.ext fun m ↦ ?_
  have hd0 : deriv (fun y : ℝ ↦ y ^ 4 / 24) = fun y ↦ y ^ 3 / 6 := funext fun y ↦
    (((hasDerivAt_pow 4 y).div_const 24).congr_deriv (by ring)).deriv
  have hd1 : deriv (fun y : ℝ ↦ y ^ 3 / 6) = fun y ↦ y ^ 2 / 2 := funext fun y ↦
    (((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun y : ℝ ↦ y ^ 2 / 2) = fun y ↦ y := funext fun y ↦
    (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)).deriv
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq, hd0, hd1,
    hd2, smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Fin.prod_univ_three, smul_eq_mul]
  ring

private lemma iteratedFDeriv_three_cubic_div_6 (t : ℝ) :
    iteratedFDeriv ℝ 3 (fun y : ℝ ↦ y ^ 3 / 6) t =
      ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ := by
  refine ContinuousMultilinearMap.ext fun m ↦ ?_
  have hd1 : deriv (fun y : ℝ ↦ y ^ 3 / 6) = fun y ↦ y ^ 2 / 2 := funext fun y ↦
    (((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun y : ℝ ↦ y ^ 2 / 2) = fun y ↦ y := funext fun y ↦
    (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)).deriv
  have hd3 : deriv (fun y : ℝ ↦ y) = fun _ ↦ (1 : ℝ) := funext fun y ↦ (hasDerivAt_id y).deriv
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_eq_iterate]
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq, hd1, hd2,
    hd3, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Fin.prod_univ_three, smul_eq_mul]
  ring

private lemma iteratedFDeriv_three_witnessFunR2 (x : EuclideanSpace ℝ (Fin 2))
    (m : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 3 witnessFunR2 x m =
      (x 0 + 1) * (m 0 0 * m 1 0 * m 2 0) + x 1 * (m 0 1 * m 1 1 * m 2 1) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := (fun y : ℝ ↦ y ^ 4 / 24) ∘ p₀
  let q₁ : EuclideanSpace ℝ (Fin 2) → ℝ := (fun y : ℝ ↦ y ^ 4 / 24) ∘ p₁
  let c₀ : EuclideanSpace ℝ (Fin 2) → ℝ := (fun y : ℝ ↦ y ^ 3 / 6) ∘ p₀
  have hf_eq : witnessFunR2 = (q₀ + q₁) + c₀ := rfl
  have hc_q0 : ContDiff ℝ 3 q₀ :=
    (by fun_prop : ContDiff ℝ 3 (fun y : ℝ ↦ y ^ 4 / 24)).comp p₀.contDiff
  have hc_q1 : ContDiff ℝ 3 q₁ :=
    (by fun_prop : ContDiff ℝ 3 (fun y : ℝ ↦ y ^ 4 / 24)).comp p₁.contDiff
  have hc_c0 : ContDiff ℝ 3 c₀ :=
    (by fun_prop : ContDiff ℝ 3 (fun y : ℝ ↦ y ^ 3 / 6)).comp p₀.contDiff
  have hsum1 := iteratedFDeriv_add_apply (x := x) (f := q₀ + q₁) (g := c₀)
    ((hc_q0.add hc_q1).contDiffAt) hc_c0.contDiffAt
  have hsum2 := iteratedFDeriv_add_apply (x := x) (f := q₀) (g := q₁)
    hc_q0.contDiffAt hc_q1.contDiffAt
  have h1 : iteratedFDeriv ℝ 3 witnessFunR2 x =
      (iteratedFDeriv ℝ 3 q₀ x + iteratedFDeriv ℝ 3 q₁ x) + iteratedFDeriv ℝ 3 c₀ x := by
    rw [hf_eq]; exact hsum1.trans (congrArg (· + _) hsum2)
  rw [h1, add_apply, add_apply]
  dsimp only [q₀, q₁, c₀]
  rw [p₀.iteratedFDeriv_comp_right (by fun_prop : ContDiff ℝ 3 (fun y : ℝ ↦ y ^ 4 / 24)) x le_rfl,
    p₁.iteratedFDeriv_comp_right (by fun_prop : ContDiff ℝ 3 (fun y : ℝ ↦ y ^ 4 / 24)) x le_rfl,
    p₀.iteratedFDeriv_comp_right (by fun_prop : ContDiff ℝ 3 (fun y : ℝ ↦ y ^ 3 / 6)) x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_three_quartic_div_24, iteratedFDeriv_three_quartic_div_24,
    iteratedFDeriv_three_cubic_div_6]
  simp [p₀, p₁]; ring

private lemma matrixRadius_witnessS : matrixRadius witnessS = Real.sqrt 2 / 4 := by
  rw [matrixRadius_def, dite_eq_left_of_eq_true (eq_true ⟨0⟩)]
  have h0 : ‖colVec witnessS 0‖ = 1 / 4 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, witnessS]
  have h1 : ‖colVec witnessS 1‖ = Real.sqrt 2 / 4 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have hsq : ∑ i : Fin 2, ‖colVec witnessS 1 i‖ ^ 2 = 2 * (1 / 4) ^ 2 := by
      simp [Fin.sum_univ_two, witnessS]; norm_num
    rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro j _; fin_cases j
    · change ‖colVec witnessS 0‖ ≤ Real.sqrt 2 / 4
      rw [h0]; nlinarith [Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2), Real.sqrt_one]
    · change ‖colVec witnessS 1‖ ≤ Real.sqrt 2 / 4
      rw [h1]
  · simpa only [h1] using Finset.le_sup' (fun j : Fin 2 ↦ ‖colVec witnessS j‖) (Finset.mem_univ 1)

private lemma matrixRadius_witnessTbar : matrixRadius witnessTbar = Real.sqrt 2 / 4 := by
  rw [matrixRadius_def, dite_eq_left_of_eq_true (eq_true ⟨0⟩)]
  have h0 : ‖colVec witnessTbar 0‖ = Real.sqrt 2 / 4 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have hsq : ∑ i : Fin 2, ‖colVec witnessTbar 0 i‖ ^ 2 = 2 * (1 / 4) ^ 2 := by
      simp [Fin.sum_univ_two, witnessTbar]; norm_num
    rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have h1 : ‖colVec witnessTbar 1‖ = 1 / 4 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, witnessTbar]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro j _; fin_cases j
    · change ‖colVec witnessTbar 0‖ ≤ Real.sqrt 2 / 4
      rw [h0]
    · change ‖colVec witnessTbar 1‖ ≤ Real.sqrt 2 / 4
      rw [h1]; nlinarith [Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2), Real.sqrt_one]
  · simpa only [h0] using
      Finset.le_sup' (fun j : Fin 2 ↦ ‖colVec witnessTbar j‖) (Finset.mem_univ 0)

private lemma rank_witnessS : witnessS.rank = 2 := by
  refine Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr ?_)
  rw [Matrix.det_fin_two]; simp [witnessS]

private lemma rank_witnessTbar : witnessTbar.rank = 2 := by
  refine Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr ?_)
  rw [Matrix.det_fin_two]; simp [witnessTbar]

/-- **Joint intended-domain non-vacuity witness on `ℝ²`**: there exist a non-quadratic `C^∞`
quartic-cubic function `f : ℝ² → ℝ` with positive Hessian and third-derivative Lipschitz constants
and two distinct non-diagonal full-rank `2 × 2` direction matrices `S ≠ Tbar` jointly satisfying all
hypotheses of the GSH and GCSH error bounds and both full-Hessian order-1 and order-2 accuracy
theorems. -/
theorem exists_quartic_cubic_r2_joint_error_bound_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (S Tbar : Matrix (Fin 2) (Fin 2) ℝ) (L₂ L₃ : ℝ),
      S ≠ Tbar ∧ S.rank = 2 ∧ Tbar.rank = 2 ∧
      0 < matrixRadius S ∧ 0 < matrixRadius Tbar ∧ 0 < L₂ ∧ 0 < L₃ ∧
      TauCeti.HasLipschitzHessianOn L₂ f (Metric.closedBall 0 1) ∧
      ContDiffOn ℝ 3 f (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 f y‖ ≤ L₃ * ‖x - y‖) ∧
      (∀ i : Fin 2, Metric.closedBall (0 + colVec S i) (matrixRadius Tbar) ⊆ Metric.ball 0 1) ∧
      (∀ i : Fin 2, Metric.closedBall (0 - colVec S i) (matrixRadius Tbar) ⊆ Metric.ball 0 1) ∧
      ‖simplexHessianUnif f 0 S Tbar - projSubspacePairUnif S Tbar (hessianMatrix f 0)‖ ≤
        4 * Real.sqrt (2 * 2 : ℝ) * L₂ *
          (max (matrixRadius S) (matrixRadius Tbar) / min (matrixRadius S) (matrixRadius Tbar)) *
          ‖(normalizedMatrix S)ᵀ.pinv‖ * ‖(normalizedMatrix Tbar).pinv‖ *
          max (matrixRadius S) (matrixRadius Tbar) ∧
      ‖centeredSimplexHessianUnif f 0 S Tbar -
          projSubspacePairUnif S Tbar (hessianMatrix f 0)‖ ≤
        2 * Real.sqrt (2 * 2 : ℝ) * L₃ *
          (max (matrixRadius S) (matrixRadius Tbar) / min (matrixRadius S) (matrixRadius Tbar)) *
          ‖(normalizedMatrix S)ᵀ.pinv‖ * ‖(normalizedMatrix Tbar).pinv‖ *
          (max (matrixRadius S) (matrixRadius Tbar)) ^ 2 ∧
      ProvidesOrderNAccuracy 1 (hessianMatrix f 0) 0 1
        (fun Δ ↦ quadraticEval 0 0
          (simplexHessian f 0 (Δ • S) (fun _ ↦ Δ • Tbar))) ∧
      ProvidesOrderNAccuracy 2 (hessianMatrix f 0) 0 1
        (fun Δ ↦ quadraticEval 0 0
          (centeredSimplexHessian f 0 (Δ • S) (fun _ ↦ Δ • Tbar))) := by
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hS_pos : 0 < matrixRadius witnessS := by rw [matrixRadius_witnessS]; linarith
  have hT_pos : 0 < matrixRadius witnessTbar := by rw [matrixRadius_witnessTbar]; linarith
  have hne : witnessS ≠ witnessTbar := fun h ↦ by
    have := congrArg (fun M ↦ M 0 1) h; norm_num [witnessS, witnessTbar] at this
  have hconv := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have huniq : UniqueDiffOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    uniqueDiffOn_convex hconv ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩⟩
  have hf3_all : ContDiff ℝ 3 witnessFunR2 := by
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have h0 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := p₀.contDiff
    have h1 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := p₁.contDiff
    unfold witnessFunR2
    fun_prop
  have hLip2_raw := TauCeti.HasLipschitzHessianOn.of_contDiffOn_three_bound hconv huniq
    hf3_all.contDiffOn (fun _ _ _ ↦ (2 : ℝ)) fun z hz i j k ↦ by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq (hf3_all.contDiffAt) hz,
        iteratedFDeriv_three_witnessFunR2]
      have hz_norm : ‖z‖ ≤ 1 := by simpa using hz
      have hz0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 0).trans hz_norm)
      have hz1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 1).trans hz_norm)
      have hz01 : |z 0 + 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hz10 : |z 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> linarith
  have hLip2 : TauCeti.HasLipschitzHessianOn 8 witnessFunR2 (Metric.closedBall 0 1) :=
    hLip2_raw.mono (by
      simp only [Fin.sum_univ_two]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hLip3 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖iteratedFDeriv ℝ 3 witnessFunR2 x - iteratedFDeriv ℝ 3 witnessFunR2 y‖ ≤
          2 * ‖x - y‖ := fun x _ y _ ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    rw [sub_apply, iteratedFDeriv_three_witnessFunR2,
      iteratedFDeriv_three_witnessFunR2, Real.norm_eq_abs, Fin.prod_univ_three]
    have hm_coord : ∀ (a : Fin 3) (c : Fin 2), |m a c| ≤ ‖m a‖ := fun a c ↦
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (m a) c
    have hprod0 : |m 0 0 * m 1 0 * m 2 0| ≤ ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hm_coord 0 0) (hm_coord 1 0) (abs_nonneg _) (norm_nonneg _))
        (hm_coord 2 0) (abs_nonneg _) (by positivity)
    have hprod1 : |m 0 1 * m 1 1 * m 2 1| ≤ ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hm_coord 0 1) (hm_coord 1 1) (abs_nonneg _) (norm_nonneg _))
        (hm_coord 2 1) (abs_nonneg _) (by positivity)
    have hxy0 : |x 0 - y 0| ≤ ‖x - y‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - y) 0
    have hxy1 : |x 1 - y 1| ≤ ‖x - y‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - y) 1
    rw [show (x 0 + 1) * (m 0 0 * m 1 0 * m 2 0) + x 1 * (m 0 1 * m 1 1 * m 2 1) -
        ((y 0 + 1) * (m 0 0 * m 1 0 * m 2 0) + y 1 * (m 0 1 * m 1 1 * m 2 1)) =
        (x 0 - y 0) * (m 0 0 * m 1 0 * m 2 0) + (x 1 - y 1) * (m 0 1 * m 1 1 * m 2 1) by ring]
    calc |(x 0 - y 0) * (m 0 0 * m 1 0 * m 2 0) + (x 1 - y 1) * (m 0 1 * m 1 1 * m 2 1)|
        ≤ |x 0 - y 0| * |m 0 0 * m 1 0 * m 2 0| + |x 1 - y 1| * |m 0 1 * m 1 1 * m 2 1| :=
          (abs_add_le _ _).trans_eq (by
            rw [abs_mul (x 0 - y 0), abs_mul (x 1 - y 1)])
      _ ≤ ‖x - y‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) + ‖x - y‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) :=
          add_le_add (mul_le_mul hxy0 hprod0 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hxy1 hprod1 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖x - y‖ * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring
  have hsum_lt : 1 * (matrixRadius witnessS + maxTRadius (fun _ : Fin 2 ↦ witnessTbar)) < 1 := by
    rw [maxTRadius_const, matrixRadius_witnessS, matrixRadius_witnessTbar]; linarith
  have hcb_pos : ∀ i : Fin 2,
      Metric.closedBall (0 + colVec witnessS i) (matrixRadius witnessTbar) ⊆ Metric.ball 0 1 :=
    fun i y hy ↦ by
      rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]
      have hd : dist (0 + colVec witnessS i) 0 ≤ matrixRadius witnessS := by
        simpa using norm_colVec_le_matrixRadius witnessS i
      exact (dist_triangle _ _ _).trans_lt ((add_le_add hy hd).trans_lt
        (by rw [matrixRadius_witnessS, matrixRadius_witnessTbar]; linarith))
  have hcb_neg : ∀ i : Fin 2,
      Metric.closedBall (0 - colVec witnessS i) (matrixRadius witnessTbar) ⊆ Metric.ball 0 1 :=
    fun i y hy ↦ by
      rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]
      have hd : dist (0 - colVec witnessS i) 0 ≤ matrixRadius witnessS := by
        simpa using norm_colVec_le_matrixRadius witnessS i
      exact (dist_triangle _ _ _).trans_lt ((add_le_add hy hd).trans_lt
        (by rw [matrixRadius_witnessS, matrixRadius_witnessTbar]; linarith))
  have hb0 : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (matrixRadius witnessTbar) ⊆
      Metric.ball 0 1 := Metric.ball_subset_ball (by rw [matrixRadius_witnessTbar]; linarith)
  have hb1 : ∀ i : Fin 2,
      Metric.ball (0 + colVec witnessS i) (matrixRadius witnessTbar) ⊆ Metric.ball 0 1 :=
    fun i ↦ Metric.ball_subset_closedBall.trans (hcb_pos i)
  exact ⟨witnessFunR2, witnessS, witnessTbar, 8, 2, hne, rank_witnessS, rank_witnessTbar,
    hS_pos, hT_pos, by norm_num, by norm_num, hLip2, hf3_all.contDiffOn, hLip3, hcb_pos, hcb_neg,
    norm_simplexHessianUnif_sub_projSubspacePairUnif_le one_pos hS_pos hT_pos hLip2 hb0 hb1,
    norm_centeredSimplexHessianUnif_sub_projSubspacePairUnif_le one_pos hS_pos hT_pos
      hf3_all.contDiffOn hLip3 hcb_pos hcb_neg,
    providesOrderOneAccuracy_simplexHessian_full one_pos hS_pos (fun _ ↦ hT_pos) rank_witnessS
      (fun _ ↦ rank_witnessTbar) hLip2 hsum_lt.le,
    providesOrderTwoAccuracy_centeredSimplexHessian_full one_pos hS_pos (fun _ ↦ hT_pos)
      rank_witnessS (fun _ ↦ rank_witnessTbar) hf3_all.contDiffOn hLip3 hsum_lt⟩

end NonVacuityWitness

end Papers.arxiv_2304_03222
