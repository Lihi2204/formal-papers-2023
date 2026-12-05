module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Papers.arxiv_2304_00488.CriticalPoints
public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Gradient Flow, Mirror Structure, and Convergence Rates

This module formalizes the diagonal linear network gradient flow and its mirror flow structure
from Scott Pesme and Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks*
(`arXiv:2304.00488v1`).

## Main declarations

- `initWeight`, `dlnFlowFrom`, `dlnFlow`, `dlnBeta`: initialization `w₀ = (√2 * α • 1, 0)`, global
  forward ODE existence and uniqueness on `Set.Ici 0`, and induced prediction curve `β_t^α`.
- `dlnFlow_sq_sub_sq`, `dlnFlow_fst_gt_abs_snd`, `dlnFlow_eq_dlnInverseReparam`: conservation law
  `(u_t[i])² - (v_t[i])² = 2α²`, positivity, and inverse-reparameterization bijection.
- `norm_sq_dlnFlow_le`, `tendsto_dlnFlow_zero`, `tendsto_dlnBeta_zero`: fixed-time exponential
  norm bound and uniform collapse on `[0, T]` as `α → 0⁺`.
- `accelBeta`, `hasDerivWithinAt_accelBeta`, `gradRescaledHypEntropy_accelBeta_eq_neg_integral`:
  time-accelerated iterates and integral mirror flow equation.
- `antitoneOn_quadLoss_accelBeta`, `antitoneOn_bregmanDiv_accelBeta`, `quadLoss_accelBeta_sub_le`,
  `quadLoss_avg_accelBeta_sub_le`: monotonicity and `O(1 / (2t))` rates for `α ∈ (0, 1)`.

## Source correspondence

- `Sections/setup.tex` §1.2 (initialization, fixed-time collapse, `eq:rescaled_iterates`,
  `eq:process_integral_form`).
- `Appendix/appendix.tex` §C (`app:lemma:bijection`, `eq:app:process_integral_form`,
  `app:prop:convergence_rates`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Matrix Metric MeasureTheory Set Topology Real
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2304_00488

/-! ### Initialization and Norm Bounds -/

/-- Canonical diagonal linear network weight initialization `w₀ = (√2 * α • 1, 0)`. -/
@[expose] def initWeight (d : ℕ) (α : ℝ) : WeightSpace d :=
  WithLp.toLp 2 ((√2 * α) • onesVec d, 0)

theorem initWeight_def (d : ℕ) (α : ℝ) :
    initWeight d α = WithLp.toLp 2 ((√2 * α) • onesVec d, 0) := rfl

@[simp] theorem initWeight_fst (d : ℕ) (α : ℝ) :
    WithLp.fst (initWeight d α) = (√2 * α) • onesVec d := rfl

@[simp] theorem initWeight_snd (d : ℕ) (α : ℝ) : WithLp.snd (initWeight d α) = 0 := rfl

@[simp] theorem betaOfWeight_initWeight (d : ℕ) (α : ℝ) :
    betaOfWeight (initWeight d α) = 0 := by
  rw [initWeight_def, betaOfWeight_toLp, hadamard_zero_right]

private lemma norm_sq_euclidean_eq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]

/-- Squared Euclidean norm of `initWeight d α`. -/
theorem norm_sq_initWeight (d : ℕ) (α : ℝ) :
    ‖initWeight d α‖ ^ 2 = 2 * (d : ℝ) * α ^ 2 := by
  rw [initWeight_def, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_zero, zero_pow two_ne_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sq_euclidean_eq]
  simp only [onesVec_apply, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    mul_pow, Real.sq_sqrt zero_le_two]
  ring

private lemma inner_euclidean_eq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin d, u i * v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma betaOfWeight_apply' {d : ℕ} (w : WeightSpace d) (i : Fin d) :
    betaOfWeight w i = WithLp.fst w i * WithLp.snd w i := betaOfWeight_apply w i

private lemma dlnGrad_fst' {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    WithLp.fst (dlnGrad X y w) = hadamard (quadGrad X y (betaOfWeight w)) (WithLp.snd w) :=
  dlnGrad_fst X y w

private lemma dlnGrad_snd' {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    WithLp.snd (dlnGrad X y w) = hadamard (quadGrad X y (betaOfWeight w)) (WithLp.fst w) :=
  dlnGrad_snd X y w

private lemma weight_norm_fst_le {d : ℕ} (w : WeightSpace d) : ‖WithLp.fst w‖ ≤ ‖w‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).1
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))

private lemma weight_norm_snd_le {d : ℕ} (w : WeightSpace d) : ‖WithLp.snd w‖ ≤ ‖w‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).1
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _))

private lemma weight_norm_le_add {d : ℕ} (w : WeightSpace d) :
    ‖w‖ ≤ ‖WithLp.fst w‖ + ‖WithLp.snd w‖ :=
  (sq_le_sq₀ (norm_nonneg w) (by positivity)).1 (by
    rw [WithLp.prod_norm_sq_eq_of_L2, add_sq]
    linarith [mul_nonneg (norm_nonneg (WithLp.fst w)) (norm_nonneg (WithLp.snd w))])

private lemma norm_le_sum_abs {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ≤ ∑ i : Fin d, |z i| := by
  refine (sq_le_sq₀ (norm_nonneg z) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 ?_
  rw [norm_sq_euclidean_eq]
  have hgen : ∀ s : Finset (Fin d), ∑ i ∈ s, z i ^ 2 ≤ (∑ i ∈ s, |z i|) ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, sq_abs]
      linarith [show 0 ≤ 2 * |z a| * ∑ i ∈ s, |z i| by positivity]
  exact hgen Finset.univ

private lemma norm_hadamard_le {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg b))).1 ?_
  rw [mul_pow, norm_sq_euclidean_eq, norm_sq_euclidean_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hadamard_apply, mul_pow]
  have hbi : |b i| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b i
  exact mul_le_mul_of_nonneg_left
    (by simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg b)).2 hbi) (sq_nonneg _)

private lemma norm_hadamard_sub_hadamard_le {d : ℕ}
    (g₁ g₂ a₁ a₂ : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard g₁ a₁ - hadamard g₂ a₂‖ ≤ ‖g₁ - g₂‖ * ‖a₁‖ + ‖g₂‖ * ‖a₁ - a₂‖ := by
  have hdecomp : hadamard g₁ a₁ - hadamard g₂ a₂ =
      hadamard (g₁ - g₂) a₁ + hadamard g₂ (a₁ - a₂) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, hadamard_apply]; ring
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add (norm_hadamard_le _ _) (norm_hadamard_le _ _))

private lemma norm_betaOfWeight_le_half {d : ℕ} (w : WeightSpace d) :
    ‖betaOfWeight w‖ ≤ (2 : ℝ)⁻¹ * ‖w‖ ^ 2 := by
  refine (norm_le_sum_abs _).trans ((Finset.sum_le_sum
    (g := fun i ↦ (2 : ℝ)⁻¹ * (WithLp.fst w i ^ 2 + WithLp.snd w i ^ 2)) fun i _ ↦ ?_).trans_eq
    ?_)
  · rw [betaOfWeight_apply', abs_mul]
    nlinarith [sq_nonneg (|WithLp.fst w i| - |WithLp.snd w i|),
      sq_abs (WithLp.fst w i), sq_abs (WithLp.snd w i)]
  · rw [← Finset.mul_sum, WithLp.prod_norm_sq_eq_of_L2, norm_sq_euclidean_eq,
      norm_sq_euclidean_eq, Finset.sum_add_distrib]

private lemma norm_betaOfWeight_sub_le {d : ℕ} (w₁ w₂ : WeightSpace d) :
    ‖betaOfWeight w₁ - betaOfWeight w₂‖ ≤ ‖w₁ - w₂‖ * (‖w₁‖ + ‖w₂‖) := by
  have h1 : ‖WithLp.fst w₁ - WithLp.fst w₂‖ * ‖WithLp.snd w₁‖ ≤ ‖w₁ - w₂‖ * ‖w₁‖ :=
    mul_le_mul (by simpa only [WithLp.sub_fst] using weight_norm_fst_le (w₁ - w₂))
      (weight_norm_snd_le w₁) (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖WithLp.fst w₂‖ * ‖WithLp.snd w₁ - WithLp.snd w₂‖ ≤ ‖w₂‖ * ‖w₁ - w₂‖ :=
    mul_le_mul (weight_norm_fst_le w₂)
      (by simpa only [WithLp.sub_snd] using weight_norm_snd_le (w₁ - w₂))
      (norm_nonneg _) (norm_nonneg _)
  have heq : betaOfWeight w₁ - betaOfWeight w₂ =
      hadamard (WithLp.fst w₁) (WithLp.snd w₁) - hadamard (WithLp.fst w₂) (WithLp.snd w₂) := by
    ext i; rfl
  rw [heq]
  linarith [norm_hadamard_sub_hadamard_le (WithLp.fst w₁) (WithLp.fst w₂)
    (WithLp.snd w₁) (WithLp.snd w₂)]

private noncomputable def quadGradLipConst {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin d, ∑ i : Fin n, |X i j| * ‖matrixRow X i‖

private lemma quadGradLipConst_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    0 ≤ quadGradLipConst X := by dsimp [quadGradLipConst]; positivity

private lemma norm_quadGrad_sub_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    ‖quadGrad X y β₁ - quadGrad X y β₂‖ ≤ quadGradLipConst X * ‖β₁ - β₂‖ := by
  refine (norm_le_sum_abs _).trans ((Finset.sum_le_sum
    (g := fun j ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, |X i j| * ‖matrixRow X i‖) * ‖β₁ - β₂‖)
    fun j _ ↦ ?_).trans_eq ?_)
  · have heq : (quadGrad X y β₁ - quadGrad X y β₂) j =
        (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * ⟪β₁ - β₂, matrixRow X i⟫_ℝ := by
      simp only [PiLp.sub_apply, quadGrad_apply, inner_sub_left,
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, X i j * ⟪β₁ - β₂, matrixRow X i⟫_ℝ|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i j| * (‖matrixRow X i‖ * ‖β₁ - β₂‖) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, mul_comm ‖matrixRow X i‖]
              exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)))
            (inv_nonneg.2 (Nat.cast_nonneg n))
      _ = (n : ℝ)⁻¹ * (∑ i : Fin n, |X i j| * ‖matrixRow X i‖) * ‖β₁ - β₂‖ := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]; ring
  · dsimp [quadGradLipConst]; rw [← Finset.sum_mul, Finset.mul_sum]

private noncomputable def dlnGradBallBound {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (R : ℝ) : ℝ :=
  2 * (quadGradLipConst X * R ^ 2 + ‖quadGrad X y 0‖) * R

private noncomputable def dlnGradBallLip {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (R : ℝ) : ℝ≥0 :=
  ⟨2 * (quadGradLipConst X * (3 * R ^ 2) + ‖quadGrad X y 0‖),
    by have := quadGradLipConst_nonneg X; positivity⟩

private lemma norm_quadGrad_betaOfWeight_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {R : ℝ} {w : WeightSpace d} (hw : ‖w‖ ≤ R) :
    ‖quadGrad X y (betaOfWeight w)‖ ≤ quadGradLipConst X * R ^ 2 + ‖quadGrad X y 0‖ := by
  have hβ : ‖betaOfWeight w‖ ≤ R ^ 2 := by
    nlinarith [norm_betaOfWeight_le_half w, norm_nonneg w,
      (sq_le_sq₀ (norm_nonneg w) ((norm_nonneg w).trans hw)).2 hw]
  have htri : ‖quadGrad X y (betaOfWeight w)‖ - ‖quadGrad X y 0‖ ≤
      ‖quadGrad X y (betaOfWeight w) - quadGrad X y 0‖ := norm_sub_norm_le _ _
  have hsub := norm_quadGrad_sub_le X y (betaOfWeight w) 0
  rw [sub_zero] at hsub
  nlinarith [mul_le_mul_of_nonneg_left hβ (quadGradLipConst_nonneg X)]

private lemma norm_dlnGrad_le_on_closedBall {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {R : ℝ} {w : WeightSpace d}
    (hw : w ∈ Metric.closedBall (0 : WeightSpace d) R) :
    ‖dlnGrad X y w‖ ≤ dlnGradBallBound X y R := by
  have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hg := norm_quadGrad_betaOfWeight_le X y hwR
  have hnn : 0 ≤ quadGradLipConst X * R ^ 2 + ‖quadGrad X y 0‖ := (norm_nonneg _).trans hg
  have hle := weight_norm_le_add (dlnGrad X y w)
  rw [dlnGrad_fst', dlnGrad_snd'] at hle
  have h1 := (norm_hadamard_le _ (WithLp.snd w)).trans
    (mul_le_mul hg ((weight_norm_snd_le w).trans hwR) (norm_nonneg _) hnn)
  have h2 := (norm_hadamard_le _ (WithLp.fst w)).trans
    (mul_le_mul hg ((weight_norm_fst_le w).trans hwR) (norm_nonneg _) hnn)
  dsimp [dlnGradBallBound]; linarith

private lemma lipschitzOnWith_neg_dlnGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (dlnGradBallLip X y R) (fun w ↦ -dlnGrad X y w)
      (Metric.closedBall (0 : WeightSpace d) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
  rw [dist_neg_neg, dist_eq_norm]
  set g₁ := quadGrad X y (betaOfWeight w₁)
  set g₂ := quadGrad X y (betaOfWeight w₂)
  have hL := quadGradLipConst_nonneg X
  have hg_sub : ‖g₁ - g₂‖ ≤ quadGradLipConst X * (2 * R) * ‖w₁ - w₂‖ := by
    nlinarith [norm_quadGrad_sub_le X y (betaOfWeight w₁) (betaOfWeight w₂),
      norm_betaOfWeight_sub_le w₁ w₂,
      show ‖w₁ - w₂‖ * (‖w₁‖ + ‖w₂‖) ≤ ‖w₁ - w₂‖ * (2 * R) from
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)]
  have hg₂ := norm_quadGrad_betaOfWeight_le X y hw₂
  have hblock : ∀ {a₁ a₂ : EuclideanSpace ℝ (Fin d)}, ‖a₁‖ ≤ R → ‖a₁ - a₂‖ ≤ ‖w₁ - w₂‖ →
      ‖hadamard g₁ a₁ - hadamard g₂ a₂‖ ≤
        (quadGradLipConst X * (3 * R ^ 2) + ‖quadGrad X y 0‖) * ‖w₁ - w₂‖ :=
    fun {a₁ a₂} ha₁ ha_sub ↦ by
      have hA := mul_le_mul hg_sub ha₁ (norm_nonneg _) (by positivity)
      have hB := mul_le_mul hg₂ ha_sub (norm_nonneg _) ((norm_nonneg _).trans hg₂)
      linarith [norm_hadamard_sub_hadamard_le g₁ g₂ a₁ a₂]
  have hfst : ‖WithLp.fst (dlnGrad X y w₁ - dlnGrad X y w₂)‖ ≤
      (quadGradLipConst X * (3 * R ^ 2) + ‖quadGrad X y 0‖) * ‖w₁ - w₂‖ := by
    rw [WithLp.sub_fst, dlnGrad_fst', dlnGrad_fst']
    exact hblock ((weight_norm_snd_le w₁).trans hw₁)
      (by simpa only [WithLp.sub_snd] using weight_norm_snd_le (w₁ - w₂))
  have hsnd : ‖WithLp.snd (dlnGrad X y w₁ - dlnGrad X y w₂)‖ ≤
      (quadGradLipConst X * (3 * R ^ 2) + ‖quadGrad X y 0‖) * ‖w₁ - w₂‖ := by
    rw [WithLp.sub_snd, dlnGrad_snd', dlnGrad_snd']
    exact hblock ((weight_norm_fst_le w₁).trans hw₁)
      (by simpa only [WithLp.sub_fst] using weight_norm_fst_le (w₁ - w₂))
  rw [dist_eq_norm]
  change _ ≤ 2 * (quadGradLipConst X * (3 * R ^ 2) + ‖quadGrad X y 0‖) * ‖w₁ - w₂‖
  linarith [weight_norm_le_add (dlnGrad X y w₁ - dlnGrad X y w₂)]

/-! ### Growth Rate and Differential Inequalities -/

/-- Exponential quadratic norm growth rate `C₁` for the unrescaled gradient flow. -/
@[expose] def dlnGrowthRate {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ‖matrixRow X i‖ * |y i|

theorem dlnGrowthRate_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    dlnGrowthRate X y = 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ‖matrixRow X i‖ * |y i| :=
  rfl

theorem dlnGrowthRate_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ dlnGrowthRate X y := by
  rw [dlnGrowthRate_def]; positivity

private lemma inner_weight_dlnGrad_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    ⟪w, dlnGrad X y w⟫_ℝ = 2 * ⟪betaOfWeight w, quadGrad X y (betaOfWeight w)⟫_ℝ := by
  have hp : ⟪w, dlnGrad X y w⟫_ℝ =
      ⟪WithLp.fst w, WithLp.fst (dlnGrad X y w)⟫_ℝ +
        ⟪WithLp.snd w, WithLp.snd (dlnGrad X y w)⟫_ℝ :=
    WithLp.prod_inner_apply w (dlnGrad X y w)
  rw [hp, inner_euclidean_eq, inner_euclidean_eq, inner_euclidean_eq,
    dlnGrad_fst', dlnGrad_snd', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hadamard_apply, hadamard_apply, betaOfWeight_apply']; ring

private lemma inner_beta_quadGrad_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    ⟪β, quadGrad X y β⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪β, matrixRow X i⟫_ℝ * (⟪β, matrixRow X i⟫_ℝ - y i) := by
  rw [inner_euclidean_eq]
  have h1 : ∑ j : Fin d, β j * quadGrad X y β j =
      ∑ j : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ * (X i j * β j * (⟪β, matrixRow X i⟫_ℝ - y i)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [quadGrad_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, inner_matrixRow_eq]

private lemma two_inner_neg_dlnGrad_le_const {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    2 * ⟪w, -dlnGrad X y w⟫_ℝ ≤ if n = 0 then 0 else (n : ℝ)⁻¹ * ‖y‖ ^ 2 := by
  rw [inner_neg_right, inner_weight_dlnGrad_eq, inner_beta_quadGrad_eq]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, norm_sq_euclidean_eq]
    have hsum : -(∑ i : Fin n, y i ^ 2) / 4 ≤
        ∑ i : Fin n, ⟪betaOfWeight w, matrixRow X i⟫_ℝ *
          (⟪betaOfWeight w, matrixRow X i⟫_ℝ - y i) := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg (⟪betaOfWeight w, matrixRow X i⟫_ℝ - y i / 2)]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity]

private lemma two_inner_neg_dlnGrad_le_mul_norm_sq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    2 * ⟪w, -dlnGrad X y w⟫_ℝ ≤ dlnGrowthRate X y * ‖w‖ ^ 2 := by
  rw [inner_neg_right, inner_weight_dlnGrad_eq, inner_beta_quadGrad_eq, dlnGrowthRate_def]
  have h1 : -(∑ i : Fin n, ⟪betaOfWeight w, matrixRow X i⟫_ℝ *
      (⟪betaOfWeight w, matrixRow X i⟫_ℝ - y i)) ≤
      ∑ i : Fin n, ‖betaOfWeight w‖ * ‖matrixRow X i‖ * |y i| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs : ⟪betaOfWeight w, matrixRow X i⟫_ℝ * y i ≤
        ‖betaOfWeight w‖ * ‖matrixRow X i‖ * |y i| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _))
    nlinarith [sq_nonneg ⟪betaOfWeight w, matrixRow X i⟫_ℝ]
  have h2 : ∑ i : Fin n, ‖betaOfWeight w‖ * ‖matrixRow X i‖ * |y i| ≤
      (2 : ℝ)⁻¹ * ‖w‖ ^ 2 * ∑ i : Fin n, ‖matrixRow X i‖ * |y i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc]; gcongr; exact norm_betaOfWeight_le_half w
  nlinarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity]

/-- Any solution of `γ' = -dlnGrad X y ∘ γ` on `[0, T]` satisfies `‖γ t‖² ≤ ‖γ 0‖² + C₀ t`. -/
theorem norm_sq_le_add_of_hasDerivWithinAt_dlnGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → WeightSpace d}
    (hcont : ContinuousOn γ (Icc 0 T))
    (hderiv : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt γ (-dlnGrad X y (γ s)) (Set.Ioo 0 T) s) :
    ∀ t ∈ Icc 0 T,
      ‖γ t‖ ^ 2 ≤ ‖γ 0‖ ^ 2 + (if n = 0 then 0 else (n : ℝ)⁻¹ * ‖y‖ ^ 2) * t := by
  let C₀ : ℝ := if n = 0 then 0 else (n : ℝ)⁻¹ * ‖y‖ ^ 2
  have hanti : AntitoneOn (fun s ↦ ‖γ s‖ ^ 2 - C₀ * s) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (((continuous_norm.pow 2).comp_continuousOn hcont).sub
        (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ by
        rw [interior_Icc] at hs ⊢
        exact (hderiv s hs).norm_sq.fun_sub
          (by simpa using (hasDerivWithinAt_id s _).const_mul C₀))
      fun s hs ↦ by
        rw [interior_Icc] at hs
        exact sub_nonpos.2 (two_inner_neg_dlnGrad_le_const X y (γ s))
  intro t ht
  linarith [hanti ⟨le_rfl, hT⟩ ht ht.1]

private lemma antitoneOn_exp_neg_mul_of_hasDerivWithinAt {T k : ℝ} {g g' : ℝ → ℝ}
    (hc : ContinuousOn g (Icc 0 T))
    (hd : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt g (g' s) (Set.Ioo 0 T) s)
    (hle : ∀ s ∈ Set.Ioo 0 T, g' s ≤ k * g s) :
    AntitoneOn (fun s ↦ Real.exp (-k * s) * g s) (Icc 0 T) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (f' := fun s ↦ Real.exp (-k * s) * (g' s - k * g s))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc)
    (fun s hs ↦ by
      rw [interior_Icc] at hs ⊢
      have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-k * u))
          (Real.exp (-k * s) * (-k)) (Set.Ioo 0 T) s := by
        simpa using (((hasDerivAt_id s).const_mul (-k)).exp).hasDerivWithinAt
      exact (hexp.fun_mul (hd s hs)).congr_deriv (by ring))
    fun s hs ↦ by
      rw [interior_Icc] at hs
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 (hle s hs))

/-- Any solution of `γ' = -dlnGrad X y ∘ γ` on `[0, T]` satisfies
`‖γ t‖² ≤ ‖γ 0‖² * exp (C₁ t)`. -/
theorem norm_sq_le_mul_exp_of_hasDerivWithinAt_dlnGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → WeightSpace d}
    (hcont : ContinuousOn γ (Icc 0 T))
    (hderiv : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt γ (-dlnGrad X y (γ s)) (Set.Ioo 0 T) s) :
    ∀ t ∈ Icc 0 T, ‖γ t‖ ^ 2 ≤ ‖γ 0‖ ^ 2 * Real.exp (dlnGrowthRate X y * t) := by
  let C₁ : ℝ := dlnGrowthRate X y
  have hanti := antitoneOn_exp_neg_mul_of_hasDerivWithinAt (T := T) (k := C₁)
    ((continuous_norm.pow 2).comp_continuousOn hcont)
    (fun s hs ↦ (hderiv s hs).norm_sq)
    (fun s hs ↦ two_inner_neg_dlnGrad_le_mul_norm_sq X y (γ s))
  intro t ht
  have hle := hanti ⟨le_rfl, hT⟩ ht ht.1
  simp only [mul_zero, Real.exp_zero, one_mul,
    show -C₁ * t = -(C₁ * t) by ring, Real.exp_neg] at hle
  rw [mul_comm (‖γ 0‖ ^ 2), ← inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hle

private lemma eqOn_Icc_of_hasDerivWithinAt_dlnGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T) {γ₁ γ₂ : ℝ → WeightSpace d}
    (hcont₁ : ContinuousOn γ₁ (Icc 0 T))
    (hderiv₁ : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt γ₁ (-dlnGrad X y (γ₁ s)) (Set.Ioo 0 T) s)
    (hcont₂ : ContinuousOn γ₂ (Icc 0 T))
    (hderiv₂ : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt γ₂ (-dlnGrad X y (γ₂ s)) (Set.Ioo 0 T) s)
    (h0 : γ₁ 0 = γ₂ 0) :
    ∀ t ∈ Icc 0 T, γ₁ t = γ₂ t := by
  obtain ⟨R₁, hR₁⟩ :=
    ((isCompact_Icc.image_of_continuousOn hcont₁).image continuous_norm).bddAbove
  obtain ⟨R₂, hR₂⟩ :=
    ((isCompact_Icc.image_of_continuousOn hcont₂).image continuous_norm).bddAbove
  let R : ℝ := max 0 (max R₁ R₂)
  have hLip := lipschitzOnWith_neg_dlnGrad X y (le_max_left 0 (max R₁ R₂))
  let L : ℝ := (dlnGradBallLip X y R : ℝ)
  have hanti := antitoneOn_exp_neg_mul_of_hasDerivWithinAt (T := T) (k := 2 * L)
    (show ContinuousOn (fun s ↦ ‖γ₁ s - γ₂ s‖ ^ 2) (Icc 0 T) from
      fun s hs ↦ (hcont₁.fun_sub hcont₂ s hs).norm.pow 2)
    (fun s hs ↦ ((hderiv₁ s hs).fun_sub (hderiv₂ s hs)).norm_sq) (fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      have hb₁ : γ₁ s ∈ Metric.closedBall (0 : WeightSpace d) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hR₁ ⟨γ₁ s, ⟨s, hsIcc, rfl⟩, rfl⟩).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hb₂ : γ₂ s ∈ Metric.closedBall (0 : WeightSpace d) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hR₂ ⟨γ₂ s, ⟨s, hsIcc, rfl⟩, rfl⟩).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      have hdiff_le : ‖-dlnGrad X y (γ₁ s) - -dlnGrad X y (γ₂ s)‖ ≤ L * ‖γ₁ s - γ₂ s‖ := by
        simpa only [dist_eq_norm, L] using hLip.dist_le_mul (γ₁ s) hb₁ (γ₂ s) hb₂
      have hmul : ‖γ₁ s - γ₂ s‖ * ‖-dlnGrad X y (γ₁ s) - -dlnGrad X y (γ₂ s)‖ ≤
          L * ‖γ₁ s - γ₂ s‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)).trans_eq (by ring)
      linarith [real_inner_le_norm (γ₁ s - γ₂ s) (-dlnGrad X y (γ₁ s) - -dlnGrad X y (γ₂ s))])
  intro t ht
  have hle := hanti ⟨le_rfl, hT⟩ ht ht.1
  dsimp only at hle
  rw [h0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
  have hsq0 : ‖γ₁ t - γ₂ t‖ ^ 2 = 0 :=
    (mul_eq_zero.1 (le_antisymm hle (by positivity))).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))

/-! ### Global Existence and Uniqueness on `Set.Ici 0` -/

private noncomputable def dlnCutoffField {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (R : ℝ) (w : WeightSpace d) : WeightSpace d :=
  -dlnGrad X y (TauCeti.radialRetraction R w)

private lemma dlnCutoffField_lip {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    ∀ x : WeightSpace d, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (dlnCutoffField X y R) (Metric.ball x r) := fun _ ↦
  ⟨1, zero_lt_one, dlnGradBallLip X y R * 2,
    ((lipschitzOnWith_neg_dlnGrad X y hR).comp_radialRetraction hR).lipschitzOnWith⟩

private lemma dlnCutoffField_bdd {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : WeightSpace d, ‖dlnCutoffField X y R w‖ ≤ M :=
  ⟨dlnGradBallBound X y R, (norm_nonneg _).trans (norm_dlnGrad_le_on_closedBall X y
      (Metric.mem_closedBall_self (x := (0 : WeightSpace d)) hR)),
    fun w ↦ by
      rw [dlnCutoffField, norm_neg]
      exact norm_dlnGrad_le_on_closedBall X y (TauCeti.radialRetraction_mem_closedBall hR w)⟩

private noncomputable def cutoffRadius {n d : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (w₀ : WeightSpace d) (N : ℕ) : ℝ :=
  √(‖w₀‖ ^ 2 + (if n = 0 then 0 else (n : ℝ)⁻¹ * ‖y‖ ^ 2) * (N : ℝ)) + 1

private lemma cutoffRadius_nonneg {n d : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (w₀ : WeightSpace d) (N : ℕ) : 0 ≤ cutoffRadius y w₀ N := by dsimp [cutoffRadius]; positivity

private lemma norm_lt_cutoffRadius {n d : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (w₀ : WeightSpace d) (N : ℕ) : ‖w₀‖ < cutoffRadius y w₀ N := by
  have hnn : 0 ≤ (if n = 0 then 0 else (n : ℝ)⁻¹ * ‖y‖ ^ 2) * (N : ℝ) := by
    split_ifs <;> positivity
  have hle : ‖w₀‖ ≤ √(‖w₀‖ ^ 2 + (if n = 0 then 0 else (n : ℝ)⁻¹ * ‖y‖ ^ 2) * (N : ℝ)) :=
    (Real.sqrt_sq (norm_nonneg w₀)).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right hnn))
  dsimp [cutoffRadius]; linarith

private noncomputable def cutoffFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) (N : ℕ) (t : ℝ) : WeightSpace d :=
  ODE.boundedLipschitzFlow (dlnCutoffField X y (cutoffRadius y w₀ N))
    (dlnCutoffField_lip X y (cutoffRadius_nonneg y w₀ N))
    (dlnCutoffField_bdd X y (cutoffRadius_nonneg y w₀ N)) w₀ t

private lemma hasDerivAt_cutoffField {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) (N : ℕ) (s : ℝ) :
    HasDerivAt (cutoffFlow X y w₀ N)
      (dlnCutoffField X y (cutoffRadius y w₀ N) (cutoffFlow X y w₀ N s)) s :=
  ODE.hasDerivAt_boundedLipschitzFlow _ _ _ w₀ s

private lemma continuous_cutoffFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) (N : ℕ) :
    Continuous (cutoffFlow X y w₀ N) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_cutoffField X y w₀ N s).continuousAt

private lemma cutoffFlow_norm_lt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) (N : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) N, ‖cutoffFlow X y w₀ N t‖ < cutoffRadius y w₀ N := by
  let R := cutoffRadius y w₀ N
  let γ := cutoffFlow X y w₀ N
  have hcont := continuous_cutoffFlow X y w₀ N
  have hγ0 : γ 0 = w₀ := ODE.boundedLipschitzFlow_zero _ _ _ w₀
  by_contra! ⟨tbad, htbad_mem, htbad_ge⟩
  let B : Set ℝ := {s ∈ Icc (0 : ℝ) N | R ≤ ‖γ s‖}
  have hB_closed : IsClosed B := isClosed_Icc.inter (isClosed_le continuous_const hcont.norm)
  have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1.1⟩
  let t₁ : ℝ := sInf B
  have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem ⟨tbad, htbad_mem, htbad_ge⟩ hB_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦
    (norm_lt_cutoffRadius y w₀ N).not_ge (by simpa [← h0, hγ0] using ht₁_mem.2)
  have hderiv_Ioo : ∀ s ∈ Set.Ioo 0 t₁,
      HasDerivWithinAt γ (-dlnGrad X y (γ s)) (Set.Ioo 0 t₁) s := fun s hs ↦ by
    have hs_lt : ‖γ s‖ < R :=
      not_le.1 fun hge ↦ hs.2.not_ge (csInf_le hB_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, hge⟩)
    have hraw := (hasDerivAt_cutoffField X y w₀ N s).hasDerivWithinAt (s := Set.Ioo 0 t₁)
    rwa [dlnCutoffField, TauCeti.radialRetraction_of_norm_le hs_lt.le] at hraw
  have hsq_le : ‖γ t₁‖ ^ 2 ≤
      ‖γ 0‖ ^ 2 + (if n = 0 then 0 else (n : ℝ)⁻¹ * ‖y‖ ^ 2) * t₁ :=
    norm_sq_le_add_of_hasDerivWithinAt_dlnGrad X y ht₁_pos.le hcont.continuousOn
      hderiv_Ioo t₁ ⟨ht₁_pos.le, le_rfl⟩
  rw [hγ0] at hsq_le
  have hnorm_le : ‖γ t₁‖ ≤ √(‖w₀‖ ^ 2 + (if n = 0 then 0 else (n : ℝ)⁻¹ * ‖y‖ ^ 2) * N) :=
    (Real.le_sqrt_of_sq_le hsq_le).trans (Real.sqrt_le_sqrt
      (add_le_add_right (mul_le_mul_of_nonneg_left ht₁_mem.1.2 (by split_ifs <;> positivity)) _))
  exact (hnorm_le.trans_lt (by dsimp [R, cutoffRadius]; linarith)).not_ge ht₁_mem.2

private lemma hasDerivAt_cutoffFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) (N : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) N) :
    HasDerivAt (cutoffFlow X y w₀ N) (-dlnGrad X y (cutoffFlow X y w₀ N t)) t := by
  have hraw := hasDerivAt_cutoffField X y w₀ N t
  rwa [dlnCutoffField, TauCeti.radialRetraction_of_norm_le
    (cutoffFlow_norm_lt X y w₀ N t ht).le] at hraw

/-- Global forward gradient flow `w_t` of `F(w) = L(u ⊙ v)` starting from `w₀` for `t ≥ 0`. -/
noncomputable def dlnFlowFrom {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) (t : ℝ) : WeightSpace d :=
  if 0 ≤ t then cutoffFlow X y w₀ (Nat.floor t + 1) t else w₀

private lemma dlnFlowFrom_eq_cutoffFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) {T : ℝ} :
    ∀ t ∈ Icc 0 T, dlnFlowFrom X y w₀ t = cutoffFlow X y w₀ (Nat.floor T + 1) t := fun t ht ↦ by
  simp only [dlnFlowFrom, ht.1, ↓reduceIte]
  let N₁ := Nat.floor t + 1
  let N₂ := Nat.floor T + 1
  have ht₁ : t ∈ Icc (0 : ℝ) N₁ :=
    ⟨ht.1, by dsimp [N₁]; push_cast; exact (Nat.lt_floor_add_one t).le⟩
  have ht₂ : t ∈ Icc (0 : ℝ) N₂ :=
    ⟨ht.1, ht₁.2.trans (by exact_mod_cast Nat.add_le_add_right (Nat.floor_mono ht.2) 1)⟩
  exact eqOn_Icc_of_hasDerivWithinAt_dlnGrad X y ht.1
    (continuous_cutoffFlow X y w₀ N₁).continuousOn
    (fun _ hs ↦ (hasDerivAt_cutoffFlow X y w₀ N₁ ⟨hs.1.le, hs.2.le.trans ht₁.2⟩).hasDerivWithinAt)
    (continuous_cutoffFlow X y w₀ N₂).continuousOn
    (fun _ hs ↦ (hasDerivAt_cutoffFlow X y w₀ N₂ ⟨hs.1.le, hs.2.le.trans ht₂.2⟩).hasDerivWithinAt)
    (by simp [cutoffFlow, ODE.boundedLipschitzFlow_zero]) t ⟨ht.1, le_rfl⟩

@[simp] theorem dlnFlowFrom_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) :
    dlnFlowFrom X y w₀ 0 = w₀ := by
  simp [dlnFlowFrom, cutoffFlow, ODE.boundedLipschitzFlow_zero]

/-- `dlnFlowFrom` solves the gradient flow ODE `w' = -∇F(w)` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_dlnFlowFrom {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (dlnFlowFrom X y w₀) (-dlnGrad X y (dlnFlowFrom X y w₀ t)) (Ici 0) t := by
  let T := t + 1
  let M := Nat.floor T + 1
  have htM : t ∈ Icc (0 : ℝ) M :=
    ⟨ht, (by linarith : t ≤ T).trans (by dsimp [M]; push_cast; exact (Nat.lt_floor_add_one T).le)⟩
  have heq : dlnFlowFrom X y w₀ =ᶠ[𝓝[Ici 0] t] cutoffFlow X y w₀ M := by
    have hmem : Iio T ∈ 𝓝[Ici 0] t := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t < T))
    filter_upwards [inter_mem hmem self_mem_nhdsWithin] with s ⟨hs_lt, hs_ge⟩
    exact dlnFlowFrom_eq_cutoffFlow X y w₀ s ⟨hs_ge, hs_lt.le⟩
  have hval : dlnFlowFrom X y w₀ t = cutoffFlow X y w₀ M t :=
    dlnFlowFrom_eq_cutoffFlow X y w₀ t ⟨ht, by linarith⟩
  rw [hval]
  exact ((hasDerivAt_cutoffFlow X y w₀ M htM).hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq
    heq hval

/-- For `t > 0`, `dlnFlowFrom` is two-sided differentiable with derivative `-∇F(w_t)`. -/
theorem hasDerivAt_dlnFlowFrom {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dlnFlowFrom X y w₀) (-dlnGrad X y (dlnFlowFrom X y w₀ t)) t :=
  (hasDerivWithinAt_dlnFlowFrom X y w₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Continuity of `dlnFlowFrom X y w₀` on `Set.Ici 0`. -/
theorem continuousOn_dlnFlowFrom {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w₀ : WeightSpace d) :
    ContinuousOn (dlnFlowFrom X y w₀) (Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_dlnFlowFrom X y w₀ ht).continuousWithinAt

/-- Uniqueness of solutions to `γ' = -∇F(γ)` on `[0, T]` starting at `w₀`. -/
theorem eq_dlnFlowFrom {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {w₀ : WeightSpace d} {γ : ℝ → WeightSpace d} {T : ℝ}
    (hT : 0 ≤ T) (h0 : γ 0 = w₀) (hcont : ContinuousOn γ (Icc 0 T))
    (hderiv : ∀ s ∈ Set.Ioo 0 T, HasDerivWithinAt γ (-dlnGrad X y (γ s)) (Set.Ioo 0 T) s) :
    ∀ t ∈ Icc 0 T, γ t = dlnFlowFrom X y w₀ t :=
  eqOn_Icc_of_hasDerivWithinAt_dlnGrad X y hT hcont hderiv
    ((continuousOn_dlnFlowFrom X y w₀).mono Icc_subset_Ici_self)
    (fun _ hs ↦ (hasDerivWithinAt_dlnFlowFrom X y w₀ hs.1.le).mono
      (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_Ici_self))
    (h0.trans (dlnFlowFrom_zero X y w₀).symm)

/-- Global uniqueness of right-differentiable solutions on `Set.Ici 0` starting at `w₀`. -/
theorem eq_dlnFlowFrom_of_hasDerivWithinAt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {w₀ : WeightSpace d} {γ : ℝ → WeightSpace d}
    (h0 : γ 0 = w₀)
    (hderiv : ∀ s ≥ 0, HasDerivWithinAt γ (-dlnGrad X y (γ s)) (Ici 0) s) :
    ∀ t ≥ 0, γ t = dlnFlowFrom X y w₀ t := fun t ht ↦
  eq_dlnFlowFrom X y ht h0
    (fun _ hs ↦ (hderiv _ hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun _ hs ↦ (hderiv _ hs.1.le).mono (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_Ici_self))
    t ⟨ht, le_rfl⟩

/-- Weight trajectory `w_t^α` of gradient flow initialized at `initWeight d α`. -/
@[expose] noncomputable def dlnFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) : WeightSpace d :=
  dlnFlowFrom X y (initWeight d α) t

theorem dlnFlow_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) :
    dlnFlow X y α t = dlnFlowFrom X y (initWeight d α) t := rfl

@[simp] theorem dlnFlow_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    dlnFlow X y α 0 = initWeight d α := dlnFlowFrom_zero X y (initWeight d α)

/-- `dlnFlow X y α` solves the gradient flow ODE `w' = -∇F(w)` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_dlnFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (dlnFlow X y α) (-dlnGrad X y (dlnFlow X y α t)) (Ici 0) t :=
  hasDerivWithinAt_dlnFlowFrom X y (initWeight d α) ht

/-- For `t > 0`, `dlnFlow X y α` is two-sided differentiable with derivative `-∇F(w_t^α)`. -/
theorem hasDerivAt_dlnFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dlnFlow X y α) (-dlnGrad X y (dlnFlow X y α t)) t :=
  hasDerivAt_dlnFlowFrom X y (initWeight d α) ht

/-- Continuity of `dlnFlow X y α` on `Set.Ici 0`. -/
theorem continuousOn_dlnFlow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    ContinuousOn (dlnFlow X y α) (Ici 0) :=
  continuousOn_dlnFlowFrom X y (initWeight d α)

/-- Prediction trajectory `β_t^α = u_t^α ⊙ v_t^α` induced by the gradient flow `dlnFlow`. -/
@[expose] noncomputable def dlnBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  betaOfWeight (dlnFlow X y α t)

theorem dlnBeta_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) :
    dlnBeta X y α t = betaOfWeight (dlnFlow X y α t) := rfl

@[simp] theorem dlnBeta_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) : dlnBeta X y α 0 = 0 := by
  rw [dlnBeta_def, dlnFlow_zero, betaOfWeight_initWeight]

/-- Continuity of the prediction trajectory `dlnBeta X y α` on `Set.Ici 0`. -/
theorem continuousOn_dlnBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ContinuousOn (dlnBeta X y α) (Ici 0) :=
  (analyticOnNhd_betaOfWeight d).continuousOn.comp (continuousOn_dlnFlow X y α) (mapsTo_univ _ _)

/-! ### Conservation Law, Positivity, and Bijection (`app:lemma:bijection`) -/

private lemma hasDerivWithinAt_dlnFlow_fst_coord {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    HasDerivWithinAt (fun s ↦ WithLp.fst (dlnFlow X y α s) i)
      (-(quadGrad X y (dlnBeta X y α t) i * WithLp.snd (dlnFlow X y α t) i)) (Ici 0) t := by
  refine ((coordFstCLM d i).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_dlnFlow X y α ht)).congr_deriv ?_
  change -(WithLp.fst (dlnGrad X y (dlnFlow X y α t)) i) = _
  rw [dlnGrad_fst', hadamard_apply, dlnBeta_def]

private lemma hasDerivWithinAt_dlnFlow_snd_coord {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    HasDerivWithinAt (fun s ↦ WithLp.snd (dlnFlow X y α s) i)
      (-(quadGrad X y (dlnBeta X y α t) i * WithLp.fst (dlnFlow X y α t) i)) (Ici 0) t := by
  refine ((coordSndCLM d i).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_dlnFlow X y α ht)).congr_deriv ?_
  change -(WithLp.snd (dlnGrad X y (dlnFlow X y α t)) i) = _
  rw [dlnGrad_snd', hadamard_apply, dlnBeta_def]

/-- Hyperbolic conservation law along the gradient flow: `(u_t[i])^2 - (v_t[i])^2 = 2 * α^2`. -/
theorem dlnFlow_sq_sub_sq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    (WithLp.fst (dlnFlow X y α t) i) ^ 2 - (WithLp.snd (dlnFlow X y α t) i) ^ 2 = 2 * α ^ 2 := by
  have hconst := constant_of_has_deriv_right_zero
    (f := fun s ↦ (WithLp.fst (dlnFlow X y α s) i) ^ 2 - (WithLp.snd (dlnFlow X y α s) i) ^ 2)
    (fun _ hs ↦ (((hasDerivWithinAt_dlnFlow_fst_coord X y α hs.1 i).continuousWithinAt.pow 2).sub
      ((hasDerivWithinAt_dlnFlow_snd_coord X y α hs.1 i).continuousWithinAt.pow 2)).mono
      Icc_subset_Ici_self)
    (fun s hs ↦ ((((hasDerivWithinAt_dlnFlow_fst_coord X y α hs.1 i).pow 2).mono
        (Ici_subset_Ici.2 hs.1)).fun_sub
      (((hasDerivWithinAt_dlnFlow_snd_coord X y α hs.1 i).pow 2).mono
        (Ici_subset_Ici.2 hs.1))).congr_deriv (by ring))
    t ⟨ht, le_rfl⟩
  dsimp only at hconst
  rwa [dlnFlow_zero, initWeight_fst, initWeight_snd, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
    mul_one, PiLp.zero_apply, zero_pow two_ne_zero, sub_zero, mul_pow,
    Real.sq_sqrt zero_le_two] at hconst

/-- Coordinatewise positivity of `u_t[i] + v_t[i]` along the gradient flow for `α > 0`. -/
theorem dlnFlow_fst_add_snd_pos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (i : Fin d) :
    0 < WithLp.fst (dlnFlow X y α t) i + WithLp.snd (dlnFlow X y α t) i := by
  have hf0 : 0 < WithLp.fst (dlnFlow X y α 0) i + WithLp.snd (dlnFlow X y α 0) i := by
    rw [dlnFlow_zero, initWeight_fst, initWeight_snd, PiLp.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one, PiLp.zero_apply, add_zero]; positivity
  by_contra hle
  push Not at hle
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht
    (fun _ hs ↦ ((hasDerivWithinAt_dlnFlow_fst_coord X y α hs.1 i).continuousWithinAt.add
      (hasDerivWithinAt_dlnFlow_snd_coord X y α hs.1 i).continuousWithinAt).mono
      Icc_subset_Ici_self) ⟨hle, hf0.le⟩
  have hfs' : WithLp.fst (dlnFlow X y α s) i + WithLp.snd (dlnFlow X y α s) i = 0 := hfs
  have hsq := dlnFlow_sq_sub_sq X y α hs.1 i
  have hfac : (0 : ℝ) * (WithLp.fst (dlnFlow X y α s) i - WithLp.snd (dlnFlow X y α s) i) =
      2 * α ^ 2 := by rw [← hfs']; linarith
  rw [zero_mul] at hfac
  nlinarith [sq_pos_of_pos hα]

/-- Coordinatewise positivity of `u_t[i] - v_t[i]` along the gradient flow for `α > 0`. -/
theorem dlnFlow_fst_sub_snd_pos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (i : Fin d) :
    0 < WithLp.fst (dlnFlow X y α t) i - WithLp.snd (dlnFlow X y α t) i := by
  nlinarith [dlnFlow_fst_add_snd_pos X y hα ht i, dlnFlow_sq_sub_sq X y α ht i, sq_pos_of_pos hα]

/-- For `α > 0` and `t ≥ 0`, `|v_t[i]| < u_t[i]` coordinatewise. -/
theorem dlnFlow_fst_gt_abs_snd {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (i : Fin d) :
    |WithLp.snd (dlnFlow X y α t) i| < WithLp.fst (dlnFlow X y α t) i :=
  abs_lt.2 ⟨by linarith [dlnFlow_fst_add_snd_pos X y hα ht i],
    by linarith [dlnFlow_fst_sub_snd_pos X y hα ht i]⟩

/-- Coordinatewise positivity of `u_t[i]` along the gradient flow for `α > 0`. -/
theorem dlnFlow_fst_pos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (i : Fin d) :
    0 < WithLp.fst (dlnFlow X y α t) i :=
  (abs_nonneg _).trans_lt (dlnFlow_fst_gt_abs_snd X y hα ht i)

private lemma dlnInverseReparam_fst {d : ℕ} (αvec β : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    WithLp.fst (dlnInverseReparam αvec β) i = √(αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) := rfl

private lemma dlnInverseReparam_snd {d : ℕ} (αvec β : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    WithLp.snd (dlnInverseReparam αvec β) i =
      Real.sign (β i) * √(-αvec i ^ 2 + √(β i ^ 2 + αvec i ^ 4)) := rfl

private lemma inverseReparam_coord_eq {u v α : ℝ} (hu : 0 < u)
    (hcons : u ^ 2 - v ^ 2 = 2 * α ^ 2) :
    u = √(α ^ 2 + √((u * v) ^ 2 + α ^ 4)) ∧
      v = Real.sign (u * v) * √(-α ^ 2 + √((u * v) ^ 2 + α ^ 4)) := by
  have hrad : √((u * v) ^ 2 + α ^ 4) = (u ^ 2 + v ^ 2) / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (u ^ 2 + v ^ 2) / 2)]
    congr 1; rw [show α ^ 4 = ((u ^ 2 - v ^ 2) / 2) ^ 2 by rw [hcons]; ring]; ring
  rw [hrad]
  refine ⟨by rw [show α ^ 2 + (u ^ 2 + v ^ 2) / 2 = u ^ 2 by linarith, Real.sqrt_sq hu.le], ?_⟩
  rw [show -α ^ 2 + (u ^ 2 + v ^ 2) / 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hu hv), abs_of_neg hv]; ring
  · simp
  · rw [Real.sign_of_pos (mul_pos hu hv), abs_of_pos hv, one_mul]

/-- **Lemma 2 (`app:lemma:bijection`)**: for `α > 0` and `t ≥ 0`, the weight trajectory equals the
canonical inverse reparameterization `dlnInverseReparam (α • onesVec d) (dlnBeta X y α t)`. -/
theorem dlnFlow_eq_dlnInverseReparam {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    dlnFlow X y α t = dlnInverseReparam (α • onesVec d) (dlnBeta X y α t) := by
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_))
  · change WithLp.fst (dlnFlow X y α t) i =
      WithLp.fst (dlnInverseReparam (α • onesVec d) (dlnBeta X y α t)) i
    rw [dlnInverseReparam_fst, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      dlnBeta_def, betaOfWeight_apply']
    exact (inverseReparam_coord_eq (dlnFlow_fst_pos X y hα ht i) (dlnFlow_sq_sub_sq X y α ht i)).1
  · change WithLp.snd (dlnFlow X y α t) i =
      WithLp.snd (dlnInverseReparam (α • onesVec d) (dlnBeta X y α t)) i
    rw [dlnInverseReparam_snd, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      dlnBeta_def, betaOfWeight_apply']
    exact (inverseReparam_coord_eq (dlnFlow_fst_pos X y hα ht i) (dlnFlow_sq_sub_sq X y α ht i)).2

/-! ### Fixed-Time Collapse (`Sections/setup.tex:64`) -/

/-- Explicit exponential bound on `‖dlnFlow X y α t‖²` for `t ≥ 0`. -/
theorem norm_sq_dlnFlow_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dlnFlow X y α t‖ ^ 2 ≤ 2 * (d : ℝ) * α ^ 2 * Real.exp (dlnGrowthRate X y * t) := by
  have h := norm_sq_le_mul_exp_of_hasDerivWithinAt_dlnGrad X y ht
    ((continuousOn_dlnFlow X y α).mono Icc_subset_Ici_self)
    (fun _ hs ↦ (hasDerivWithinAt_dlnFlow X y α hs.1.le).mono
      (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_Ici_self)) t ⟨ht, le_rfl⟩
  rwa [dlnFlow_zero, norm_sq_initWeight] at h

/-- Explicit exponential bound on `‖dlnBeta X y α t‖` for `t ≥ 0`. -/
theorem norm_dlnBeta_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dlnBeta X y α t‖ ≤ (d : ℝ) * α ^ 2 * Real.exp (dlnGrowthRate X y * t) := by
  rw [dlnBeta_def]
  nlinarith [norm_betaOfWeight_le_half (dlnFlow X y α t), norm_sq_dlnFlow_le X y α ht]

private lemma tendstoUniformlyOn_zero_of_bound {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → ℝ → E) (T M : ℝ) (p : ℝ → ℝ) (hp : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ α > 0, ∀ t ∈ Icc 0 T, ‖f α t‖ ≤ M * p α) :
    TendstoUniformlyOn f (fun _ ↦ 0) (𝓝[>] 0) (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun α ↦ M * p α) (𝓝[>] 0) (𝓝 0) := by simpa using hp.const_mul M
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with α hα hlt t ht
  rw [dist_zero_left]
  exact (hbound α hα t ht).trans_lt hlt

/-- For any horizon `T`, `dlnFlow X y α t → 0` uniformly on `[0, T]` as `α → 0⁺`. -/
theorem tendsto_dlnFlow_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    TendstoUniformlyOn (fun α t ↦ dlnFlow X y α t) (fun _ ↦ 0) (𝓝[>] 0) (Icc 0 T) := by
  refine tendstoUniformlyOn_zero_of_bound _ T
    (√(2 * (d : ℝ) * Real.exp (dlnGrowthRate X y * max T 0))) id
    continuousWithinAt_id fun α hα t ht ↦ (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hα.le)).1 ?_
  have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0))
    (dlnGrowthRate_nonneg X y))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [norm_sq_dlnFlow_le X y α ht.1,
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) (sq_nonneg α)]

/-- For any horizon `T`, `dlnBeta X y α t → 0` uniformly on `[0, T]` as `α → 0⁺`. -/
theorem tendsto_dlnBeta_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    TendstoUniformlyOn (fun α t ↦ dlnBeta X y α t) (fun _ ↦ 0) (𝓝[>] 0) (Icc 0 T) := by
  have hp : Tendsto (fun α : ℝ ↦ α ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine tendstoUniformlyOn_zero_of_bound _ T
    ((d : ℝ) * Real.exp (dlnGrowthRate X y * max T 0)) (fun α ↦ α ^ 2) hp fun α _ t ht ↦ ?_
  have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left T 0))
    (dlnGrowthRate_nonneg X y))
  nlinarith [norm_dlnBeta_le X y α ht.1, mul_nonneg (Nat.cast_nonneg d) (sq_nonneg α)]

/-! ### Accelerated Iterates and Mirror Flow (`eq:rescaled_iterates`,
`eq:process_integral_form`) -/

private lemma hasDerivWithinAt_euclideanSpace_of_coord {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (h : ∀ i : Fin d, HasDerivWithinAt (fun u ↦ f u i) (f' i) s t) :
    HasDerivWithinAt f f' s t :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
    t (hasDerivWithinAt_pi.2 h)

private lemma hasDerivWithinAt_dlnBeta_coord {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    HasDerivWithinAt (fun s ↦ dlnBeta X y α s i)
      ((-2 : ℝ) * (√(dlnBeta X y α t i ^ 2 + α ^ 4) * quadGrad X y (dlnBeta X y α t) i))
      (Ici 0) t := by
  have hmul := (hasDerivWithinAt_dlnFlow_fst_coord X y α ht i).fun_mul
    (hasDerivWithinAt_dlnFlow_snd_coord X y α ht i)
  refine hmul.congr_deriv ?_
  let u := WithLp.fst (dlnFlow X y α t) i
  let v := WithLp.snd (dlnFlow X y α t) i
  have hcons : u ^ 2 - v ^ 2 = 2 * α ^ 2 := dlnFlow_sq_sub_sq X y α ht i
  have hβ : dlnBeta X y α t i = u * v := by rw [dlnBeta_def, betaOfWeight_apply']
  have hsum_sq : u ^ 2 + v ^ 2 = 2 * √(dlnBeta X y α t i ^ 2 + α ^ 4) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).1 (by
      rw [hβ, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (by positivity)]
      nlinarith [show 4 * α ^ 4 = (u ^ 2 - v ^ 2) ^ 2 by rw [hcons]; ring])
  calc -(quadGrad X y (dlnBeta X y α t) i * v) * v + u * -(quadGrad X y (dlnBeta X y α t) i * u)
      = -(u ^ 2 + v ^ 2) * quadGrad X y (dlnBeta X y α t) i := by ring
    _ = _ := by rw [hsum_sq]; ring

/-- Derivative of the unrescaled prediction flow `dlnBeta X y α` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_dlnBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (dlnBeta X y α)
      ((-2 : ℝ) • hadamard (WithLp.toLp 2 fun i ↦ √(dlnBeta X y α t i ^ 2 + α ^ 4))
        (quadGrad X y (dlnBeta X y α t)))
      (Ici 0) t :=
  hasDerivWithinAt_euclideanSpace_of_coord fun i ↦ by
    simpa only [PiLp.smul_apply, smul_eq_mul, hadamard_apply] using
      hasDerivWithinAt_dlnBeta_coord X y α ht i

/-- Two-sided derivative of the unrescaled prediction flow `dlnBeta X y α` at `t > 0`. -/
theorem hasDerivAt_dlnBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dlnBeta X y α)
      ((-2 : ℝ) • hadamard (WithLp.toLp 2 fun i ↦ √(dlnBeta X y α t i ^ 2 + α ^ 4))
        (quadGrad X y (dlnBeta X y α t))) t :=
  (hasDerivWithinAt_dlnBeta X y α ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Mirror-dual ODE for the unrescaled gradient flow:
`d/dt (∇φ_α(β_t^α)) = -∇L(β_t^α)` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_gradHypEntropy_dlnBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ≠ 0) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ gradHypEntropy d α (dlnBeta X y α s))
      (-quadGrad X y (dlnBeta X y α t)) (Ici 0) t := by
  refine hasDerivWithinAt_euclideanSpace_of_coord fun i ↦ ?_
  have harsinh :=
    (((hasDerivWithinAt_dlnBeta_coord X y α ht i).div_const (α ^ 2)).arsinh).const_mul (2 : ℝ)⁻¹
  change HasDerivWithinAt (fun s ↦ gradHypEntropy d α (dlnBeta X y α s) i) _ (Ici 0) t at harsinh
  refine harsinh.congr_deriv ?_
  simp only [PiLp.neg_apply, smul_eq_mul]
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hden : √(dlnBeta X y α t i ^ 2 + α ^ 4) =
      α ^ 2 * √(1 + (dlnBeta X y α t i / α ^ 2) ^ 2) := by
    rw [show dlnBeta X y α t i ^ 2 + α ^ 4 =
        (α ^ 2) ^ 2 * (1 + (dlnBeta X y α t i / α ^ 2) ^ 2) by field_simp [hα2]; ring,
      Real.sqrt_mul (sq_nonneg (α ^ 2)), Real.sqrt_sq (sq_nonneg α)]
  have hspos : √(1 + (dlnBeta X y α t i / α ^ 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  rw [hden]; field_simp [hα2, hspos]

/-- Accelerated prediction iterates `β̃_t^α = β_{ln(1/α) * t}^α`. -/
@[expose] noncomputable def accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  dlnBeta X y α (Real.log (1 / α) * t)

theorem accelBeta_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α t : ℝ) :
    accelBeta X y α t = dlnBeta X y α (Real.log (1 / α) * t) :=
  rfl

@[simp] theorem accelBeta_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    accelBeta X y α 0 = 0 := by
  rw [accelBeta_def, mul_zero, dlnBeta_zero]

/-- Continuity of the accelerated iterates `accelBeta X y α` on `Set.Ici 0` for `α ∈ (0, 1)`. -/
theorem continuousOn_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ContinuousOn (accelBeta X y α) (Ici 0) :=
  (continuousOn_dlnBeta X y α).comp (continuousOn_const.mul continuousOn_id)
    fun _ ht ↦ mul_nonneg (Real.log_pos (one_lt_one_div hα.1 hα.2)).le ht

/-- Time derivative of the accelerated iterates `accelBeta` on `Set.Ici 0` for `α ∈ (0, 1)`. -/
theorem hasDerivWithinAt_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (accelBeta X y α)
      ((-2 * Real.log (1 / α)) •
        hadamard (WithLp.toLp 2 fun i ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
          (quadGrad X y (accelBeta X y α t)))
      (Ici 0) t := by
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have hτ : HasDerivWithinAt (fun s : ℝ ↦ Real.log (1 / α) * s) (Real.log (1 / α)) (Ici 0) t := by
    simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul (Real.log (1 / α))
  refine ((hasDerivWithinAt_dlnBeta X y α (mul_nonneg hlog.le ht)).scomp t hτ
    fun _ hs ↦ mul_nonneg hlog.le hs).congr_deriv ?_
  rw [smul_smul, accelBeta_def]; congr 1; ring

/-- Two-sided time derivative of `accelBeta` at `t > 0` for `α ∈ (0, 1)`. -/
theorem hasDerivAt_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 < t) :
    HasDerivAt (accelBeta X y α)
      ((-2 * Real.log (1 / α)) •
        hadamard (WithLp.toLp 2 fun i ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
          (quadGrad X y (accelBeta X y α t))) t :=
  (hasDerivWithinAt_accelBeta X y hα ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Accelerated mirror flow differential equation `d/dt (∇φ̃_α(β̃_t^α)) = -∇L(β̃_t^α)`. -/
theorem hasDerivWithinAt_gradRescaledHypEntropy_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ gradRescaledHypEntropy d α (accelBeta X y α s))
      (-quadGrad X y (accelBeta X y α t)) (Ici 0) t := by
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have hτ : HasDerivWithinAt (fun s : ℝ ↦ Real.log (1 / α) * s) (Real.log (1 / α)) (Ici 0) t := by
    simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul (Real.log (1 / α))
  have hresc := ((hasDerivWithinAt_gradHypEntropy_dlnBeta X y hα.1.ne'
    (mul_nonneg hlog.le ht)).scomp t hτ fun _ hs ↦ mul_nonneg hlog.le hs).const_smul
    (Real.log (1 / α))⁻¹
  refine hresc.congr_deriv ?_
  rw [smul_smul, inv_mul_cancel₀ hlog.ne', one_smul, accelBeta_def]

/-- Two-sided derivative of `t ↦ ∇φ̃_α(β̃_t^α)` at `t > 0` for `α ∈ (0, 1)`. -/
theorem hasDerivAt_gradRescaledHypEntropy_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 < t) :
    HasDerivAt (fun s ↦ gradRescaledHypEntropy d α (accelBeta X y α s))
      (-quadGrad X y (accelBeta X y α t)) t :=
  (hasDerivWithinAt_gradRescaledHypEntropy_accelBeta X y hα ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Integral mirror equation (`eq:process_integral_form`, `eq:app:process_integral_form`):
`∇φ̃_α(β̃_t^α) = - ∫_{0}^{t} ∇L(β̃_s^α) ds` for `α ∈ (0, 1)` and `t ≥ 0`. -/
theorem gradRescaledHypEntropy_accelBeta_eq_neg_integral {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    gradRescaledHypEntropy d α (accelBeta X y α t) =
      -∫ s in (0 : ℝ)..t, quadGrad X y (accelBeta X y α s) := by
  have hlin : Continuous (quadGrad X y) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨quadGradLipConst X, quadGradLipConst_nonneg X⟩)
      fun a b ↦ by rw [dist_eq_norm]; exact norm_quadGrad_sub_le X y a b).continuous
  have hg_cont : ContinuousOn (fun s ↦ -quadGrad X y (accelBeta X y α s)) (Icc 0 t) :=
    (hlin.comp_continuousOn ((continuousOn_accelBeta X y hα).mono Icc_subset_Ici_self)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun _ hs ↦ (hasDerivWithinAt_gradRescaledHypEntropy_accelBeta X y hα
      hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hasDerivAt_gradRescaledHypEntropy_accelBeta X y hα hs.1).hasDerivWithinAt)
    (hg_cont.intervalIntegrable_of_Icc ht)
  rw [accelBeta_zero, gradRescaledHypEntropy_zero, sub_zero,
    intervalIntegral.integral_neg] at hftc
  exact hftc.symm

/-! ### Convergence Rates (`app:prop:convergence_rates`) -/

/-- Time derivative of `quadLoss X y ∘ accelBeta X y α` on `Set.Ici 0` for `α ∈ (0, 1)`. -/
theorem hasDerivWithinAt_quadLoss_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ quadLoss X y (accelBeta X y α s))
      (-2 * Real.log (1 / α) *
        ∑ i : Fin d, √(accelBeta X y α t i ^ 2 + α ^ 4) * quadGrad X y (accelBeta X y α t) i ^ 2)
      (Ici 0) t := by
  have hgrad := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_quadLoss X y (accelBeta X y α t))
  refine (hgrad.comp_hasDerivWithinAt t (hasDerivWithinAt_accelBeta X y hα ht)).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, inner_euclidean_eq]
  have hsum : ∑ i : Fin d, quadGrad X y (accelBeta X y α t) i *
      hadamard (WithLp.toLp 2 fun i ↦ √(accelBeta X y α t i ^ 2 + α ^ 4))
        (quadGrad X y (accelBeta X y α t)) i =
      ∑ i : Fin d, √(accelBeta X y α t i ^ 2 + α ^ 4) *
        quadGrad X y (accelBeta X y α t) i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hadamard_apply]; ring
  rw [hsum]

/-- **Proposition 3 (`app:prop:convergence_rates`, part 1)**: `L(β̃_t^α)` is antitone on
`Set.Ici 0` for `α ∈ (0, 1)`. -/
theorem antitoneOn_quadLoss_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    AntitoneOn (fun t ↦ quadLoss X y (accelBeta X y α t)) (Ici 0) := by
  have hlog : 0 ≤ Real.log (1 / α) := (Real.log_pos (one_lt_one_div hα.1 hα.2)).le
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (fun _ ht ↦ (hasDerivWithinAt_quadLoss_accelBeta X y hα ht).continuousWithinAt)
    (f' := fun t ↦ -2 * Real.log (1 / α) *
      ∑ i : Fin d, √(accelBeta X y α t i ^ 2 + α ^ 4) * quadGrad X y (accelBeta X y α t) i ^ 2)
    (fun t ht ↦ by
      rw [interior_Ici] at ht ⊢
      exact (hasDerivWithinAt_quadLoss_accelBeta X y hα ht.le).mono Ioi_subset_Ici_self)
    (fun t _ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))

/-- Time derivative of `t ↦ D_{φ̃_α}(β^⋆, β̃_t^α)` on `Set.Ici 0` for global minimizers `β^⋆`. -/
theorem hasDerivWithinAt_bregmanDiv_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t)
    {βstar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (quadLoss X y) univ βstar) :
    HasDerivWithinAt
      (fun s ↦ bregmanDiv (rescaledHypEntropy d α) (gradRescaledHypEntropy d α)
        βstar (accelBeta X y α s))
      (-2 * (quadLoss X y (accelBeta X y α t) - quadLoss X y βstar)) (Ici 0) t := by
  let β := accelBeta X y α
  let φ := rescaledHypEntropy d α
  let g := gradRescaledHypEntropy d α
  have hβ_deriv := hasDerivWithinAt_accelBeta X y hα ht
  have hφ_deriv := ((hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_rescaledHypEntropy hα.1.ne'
    (β t))).comp_hasDerivWithinAt t hβ_deriv).congr_deriv
    (by rw [InnerProductSpace.toDual_apply_apply])
  have hsub := ((hasDerivWithinAt_const t (Ici 0) (φ βstar)).fun_sub hφ_deriv).fun_sub
    ((hasDerivWithinAt_gradRescaledHypEntropy_accelBeta X y hα ht).inner ℝ
      (((hasDerivWithinAt_const t (Ici 0) βstar).fun_sub hβ_deriv).congr_deriv (zero_sub _)))
  change HasDerivWithinAt (fun s ↦ bregmanDiv φ g βstar (β s)) _ (Ici 0) t at hsub
  refine hsub.congr_deriv ?_
  rw [inner_neg_right, inner_neg_left,
    show βstar - β t = -(β t - βstar) by abel, inner_neg_right, neg_neg]
  linarith [inner_quadGrad_sub_eq X y (β := β t) hmin]

/-- **Proposition 3 (`app:prop:convergence_rates`, part 2)**: `D_{φ̃_α}(β^⋆, β̃_t^α)` is antitone
on `Set.Ici 0` for `α ∈ (0, 1)` and any global minimizer `β^⋆` of `L`. -/
theorem antitoneOn_bregmanDiv_accelBeta {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {βstar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (quadLoss X y) univ βstar) :
    AntitoneOn
      (fun t ↦ bregmanDiv (rescaledHypEntropy d α) (gradRescaledHypEntropy d α)
        βstar (accelBeta X y α t))
      (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (fun _ ht ↦ (hasDerivWithinAt_bregmanDiv_accelBeta X y hα ht hmin).continuousWithinAt)
    (f' := fun t ↦ -2 * (quadLoss X y (accelBeta X y α t) - quadLoss X y βstar))
    (fun t ht ↦ by
      rw [interior_Ici] at ht ⊢
      exact (hasDerivWithinAt_bregmanDiv_accelBeta X y hα ht.le hmin).mono Ioi_subset_Ici_self)
    (fun _ _ ↦ mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.2 (hmin (mem_univ _))))

private lemma integral_quadLoss_accelBeta_sub_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t)
    {βstar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (quadLoss X y) univ βstar) :
    ∫ s in (0 : ℝ)..t, (quadLoss X y (accelBeta X y α s) - quadLoss X y βstar) ≤
      rescaledHypEntropy d α βstar / 2 := by
  let D : ℝ → ℝ := fun s ↦
    bregmanDiv (rescaledHypEntropy d α) (gradRescaledHypEntropy d α) βstar (accelBeta X y α s)
  have hL_cont : ContinuousOn (fun s ↦ quadLoss X y (accelBeta X y α s)) (Icc 0 t) :=
    (analyticOnNhd_quadLoss X y).continuousOn.comp
      ((continuousOn_accelBeta X y hα).mono Icc_subset_Ici_self) (mapsTo_univ _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun _ hs ↦ (hasDerivWithinAt_bregmanDiv_accelBeta X y hα hs.1 hmin).continuousWithinAt.mono
      Icc_subset_Ici_self)
    (fun s hs ↦ ((hasDerivWithinAt_bregmanDiv_accelBeta X y hα hs.1.le hmin).hasDerivAt
      (Ici_mem_nhds hs.1)).hasDerivWithinAt)
    ((continuousOn_const.mul (hL_cont.sub continuousOn_const)).intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hD0 : D 0 = rescaledHypEntropy d α βstar := by
    dsimp [D]
    rw [bregmanDiv_def, accelBeta_zero, rescaledHypEntropy_zero, gradRescaledHypEntropy_zero,
      inner_zero_left, sub_zero, sub_zero]
  have hDt_nn : 0 ≤ D t :=
    bregmanDiv_nonneg_of_convexOn (strictConvexOn_rescaledHypEntropy hα).convexOn
      (hasGradientAt_rescaledHypEntropy hα.1.ne') βstar (accelBeta X y α t)
  linarith

/-- **Proposition 3 (`app:prop:convergence_rates`, part 3)**: for `α ∈ (0, 1)`, `t > 0`, and any
global minimizer `β^⋆` of `L`, `L(β̃_t^α) - L(β^⋆) ≤ φ̃_α(β^⋆) / (2t)`. -/
theorem quadLoss_accelBeta_sub_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 < t)
    {βstar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (quadLoss X y) univ βstar) :
    quadLoss X y (accelBeta X y α t) - quadLoss X y βstar ≤
      rescaledHypEntropy d α βstar / (2 * t) := by
  have hL_cont : ContinuousOn (fun s ↦ quadLoss X y (accelBeta X y α s) - quadLoss X y βstar)
      (Icc 0 t) :=
    ((analyticOnNhd_quadLoss X y).continuousOn.comp
      ((continuousOn_accelBeta X y hα).mono Icc_subset_Ici_self) (mapsTo_univ _ _)).sub
      continuousOn_const
  have hint_le := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun _ ↦ quadLoss X y (accelBeta X y α t) - quadLoss X y βstar) ht.le
    intervalIntegrable_const (hL_cont.intervalIntegrable_of_Icc ht.le) fun s hs ↦
      by linarith [antitoneOn_quadLoss_accelBeta X y hα hs.1 ht.le hs.2]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  rw [le_div_iff₀ (by positivity)]
  linarith [integral_quadLoss_accelBeta_sub_le X y hα ht.le hmin]

/-- **Proposition 3 (`app:prop:convergence_rates`, part 4)**: for `α ∈ (0, 1)`, `t > 0`, and any
global minimizer `β^⋆` of `L`, `L(t⁻¹ ∫₀^t β̃_s^α ds) - L(β^⋆) ≤ φ̃_α(β^⋆) / (2t)`. -/
theorem quadLoss_avg_accelBeta_sub_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 < t)
    {βstar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (quadLoss X y) univ βstar) :
    quadLoss X y (t⁻¹ • ∫ s in (0 : ℝ)..t, accelBeta X y α s) - quadLoss X y βstar ≤
      rescaledHypEntropy d α βstar / (2 * t) := by
  let μ : Measure ℝ := ENNReal.ofReal t⁻¹ • volume.restrict (Icc 0 t)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
      inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]⟩
  have hβ_cont : ContinuousOn (accelBeta X y α) (Icc 0 t) :=
    (continuousOn_accelBeta X y hα).mono Icc_subset_Ici_self
  have hL_cont : ContinuousOn (fun s ↦ quadLoss X y (accelBeta X y α s)) (Icc 0 t) :=
    (analyticOnNhd_quadLoss X y).continuousOn.comp hβ_cont (mapsTo_univ _ _)
  have hjensen : quadLoss X y (∫ s, accelBeta X y α s ∂μ) ≤
      ∫ s, quadLoss X y (accelBeta X y α s) ∂μ :=
    (convexOn_quadLoss X y).map_integral_le (analyticOnNhd_quadLoss X y).continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _)
      ((hβ_cont.integrableOn_Icc).smul_measure ENNReal.ofReal_ne_top)
      ((hL_cont.integrableOn_Icc).smul_measure ENNReal.ofReal_ne_top)
  rw [show ∫ s, accelBeta X y α s ∂μ = t⁻¹ • ∫ s in (0 : ℝ)..t, accelBeta X y α s by
    dsimp [μ]; rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 ht.le),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le],
    show ∫ s, quadLoss X y (accelBeta X y α s) ∂μ =
      t⁻¹ * ∫ s in (0 : ℝ)..t, quadLoss X y (accelBeta X y α s) by
    dsimp [μ]; rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 ht.le),
      smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.le]] at hjensen
  have hint_upper := integral_quadLoss_accelBeta_sub_le X y hα ht.le hmin
  rw [intervalIntegral.integral_sub (hL_cont.intervalIntegrable_of_Icc ht.le)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hint_upper
  have hmul := mul_le_mul_of_nonneg_left hint_upper (inv_nonneg.2 ht.le)
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
  linarith [show t⁻¹ * (rescaledHypEntropy d α βstar / 2) =
    rescaledHypEntropy d α βstar / (2 * t) by ring]

end Papers.arxiv_2304_00488
