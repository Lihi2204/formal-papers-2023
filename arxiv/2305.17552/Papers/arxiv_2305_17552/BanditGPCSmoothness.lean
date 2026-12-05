module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Smoothing
public import PaperLib.Optimization.Control.Disturbance.Basic
public import PaperLib.Optimization.Control.Disturbance.Envelope
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCBias
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bandit GPC State Unrolling, Stabilizability Reduction, and Idealized Cost Smoothness

Formalization of the `(h + 1)`-step causal closed-loop state unrolling, linear-feedback
stabilizability reduction, partial-gradient-to-Lipschitz bridge, and `ℓ²` / Frobenius gradient
Lipschitz bounds for unsmoothed and ball-smoothed idealized costs in Bandit GPC from Ghai, Gupta,
Xia, Singh, and Hazan (*Online Nonstochastic Model-Free Reinforcement Learning*,
arXiv:2305.17552v1), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.noiseTransferPhi`, `Papers.arxiv_2305_17552.banditGpcState_unroll`,
  `Papers.arxiv_2305_17552.stabilizedPlant`,
  `Papers.arxiv_2305_17552.ldsTraj_stabilizedPlant_eq`: noise-to-state transfer matrix,
  `(h + 1)`-step causal state unrolling, and linear-feedback stabilizability reduction.
- `Papers.arxiv_2305_17552.lipschitz_on_ball_of_gradient_bound`,
  `Papers.arxiv_2305_17552.contDiff_one_of_l2_grad_lipschitz`,
  `Papers.arxiv_2305_17552.l2_grad_lipschitz_multiBallSmooth_windowCostEval`,
  `Papers.arxiv_2305_17552.frob_grad_lipschitz_idealCost`,
  `Papers.arxiv_2305_17552.frob_grad_lipschitz_smoothedIdealCost`: partial-gradient-to-Lipschitz
  bridge and Frobenius gradient Lipschitz bounds for unsmoothed and ball-smoothed idealized costs.

## Source correspondence

- `proofs.tex`: `\label{dim-free-gpc}` (line 61),
  `\label{eq:state_unroll}` (lines 83--89), and the supporting smoothness lemma (lines 299--301).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`, Item 5 on
`\label{eq:state_unroll}`).
-/

public section

namespace Papers.arxiv_2305_17552

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Noise Transfer Matrix, State Unrolling, and Stabilizability Reduction -/

section UnrollingAndStabilizability

/-- Noise-to-state transfer matrix `Φ_i = A^i B` for a discrete-time linear plant. -/
def noiseTransferPhi {dx du : ℕ} (plant : Optimization.LinearPlant dx du) (i : ℕ) :
    Matrix (Fin dx) (Fin du) ℝ :=
  plant.A ^ i * plant.B

/-- Unapplied definitional unfolding of `noiseTransferPhi`. -/
theorem noiseTransferPhi_def {dx du : ℕ} (plant : Optimization.LinearPlant dx du) :
    noiseTransferPhi plant = fun i ↦ plant.A ^ i * plant.B := by rfl

/-- Evaluation of `noiseTransferPhi` at lag `i`. -/
@[simp, grind =]
theorem noiseTransferPhi_apply {dx du : ℕ} (plant : Optimization.LinearPlant dx du) (i : ℕ) :
    noiseTransferPhi plant i = plant.A ^ i * plant.B := by rfl

/-- Exact `(h + 1)`-step state unrolling along a causal Bandit GPC trajectory for `h ≤ t`. -/
theorem banditGpcState_unroll (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    {t : ℕ} (ht : h ≤ t) (ω : BanditSampleSpace T du) :
    banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ (t + 1) ω =
      Optimization.matMulVecEuc (plant.A ^ (h + 1))
          (banditGpcState T dx du h plant c w K hKne hKc hKconv M₀ η δ (t - h) ω) +
        ∑ i : Fin (2 * h + 1),
          Optimization.matMulVecEuc
            (Optimization.transferPsi plant h
              (fun j ↦ banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ
                (t - (h - j.1)) ω)
              i.1)
            (w ((t : ℤ) - i.1)) +
        δ • ∑ i : Fin (h + 1),
          Optimization.matMulVecEuc (noiseTransferPhi plant i.1)
            (banditNoise T du (t - i.1) ω) := by
  simp only [banditGpcState_def, noiseTransferPhi_apply]
  exact Optimization.ldsTraj_add_eq_unroll plant 0 h
    (fun s ↦ banditGpcPolicy T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)
    w δ (fun s ↦ banditNoise T du s ω)
    (fun s ↦ banditGpcControl T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)
    (fun s ↦ banditGpcControl_def T dx du h plant c w K hKne hKc hKconv M₀ η δ s ω)
    ht

/-- Closed-loop plant `(A + B K₀, B)` induced by a prestabilizing linear feedback gain `K₀`. -/
def stabilizedPlant {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K₀ : Matrix (Fin du) (Fin dx) ℝ) : Optimization.LinearPlant dx du :=
  ⟨plant.A + plant.B * K₀, plant.B⟩

/-- Definitional unfolding of `stabilizedPlant`. -/
theorem stabilizedPlant_def {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K₀ : Matrix (Fin du) (Fin dx) ℝ) :
    stabilizedPlant plant K₀ = ⟨plant.A + plant.B * K₀, plant.B⟩ := by rfl

/-- State transition matrix of `stabilizedPlant`. -/
@[simp, grind =]
theorem stabilizedPlant_A {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K₀ : Matrix (Fin du) (Fin dx) ℝ) :
    (stabilizedPlant plant K₀).A = plant.A + plant.B * K₀ := by rfl

/-- Control input matrix of `stabilizedPlant`. -/
@[simp, grind =]
theorem stabilizedPlant_B {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K₀ : Matrix (Fin du) (Fin dx) ℝ) :
    (stabilizedPlant plant K₀).B = plant.B := by rfl

/-- Playing augmented controls `u s = K₀ x s + v s` on `plant` produces the exact same state
trajectory as playing `v` directly on `stabilizedPlant plant K₀`. -/
theorem ldsTraj_stabilizedPlant_eq {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (K₀ : Matrix (Fin du) (Fin dx) ℝ) (x₀ : EuclideanSpace ℝ (Fin dx))
    (v : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℕ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    Optimization.ldsTraj plant x₀
        (fun s ↦ Optimization.matMulVecEuc K₀
          (Optimization.ldsTraj (stabilizedPlant plant K₀) x₀ v w s) + v s)
        w t =
      Optimization.ldsTraj (stabilizedPlant plant K₀) x₀ v w t := by
  induction t with
  | zero => simp [Optimization.ldsTraj_zero]
  | succ t ih =>
    rw [Optimization.ldsTraj_succ, Optimization.ldsTraj_succ, ih,
      Optimization.ldsNextState_def, Optimization.ldsNextState_def,
      stabilizedPlant_A, stabilizedPlant_B, Optimization.matMulVecEuc_add]
    have hadd :
        Optimization.matMulVecEuc (plant.A + plant.B * K₀)
          (Optimization.ldsTraj (stabilizedPlant plant K₀) x₀ v w t) =
        Optimization.matMulVecEuc plant.A
          (Optimization.ldsTraj (stabilizedPlant plant K₀) x₀ v w t) +
        Optimization.matMulVecEuc plant.B
          (Optimization.matMulVecEuc K₀
            (Optimization.ldsTraj (stabilizedPlant plant K₀) x₀ v w t)) := by
      rw [← Optimization.matMulVecEuc_mul]
      ext i
      simp only [Optimization.matMulVecEuc_apply, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib, PiLp.add_apply]
    rw [hadd]
    abel

end UnrollingAndStabilizability

/-! ### 2. Supporting Smoothness Claims and Partial-Gradient Bridge -/

section SmoothnessAndGradientBridge

private lemma matMulVecEuc_add_left {m n : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.matMulVecEuc (M₁ + M₂) x =
      Optimization.matMulVecEuc M₁ x + Optimization.matMulVecEuc M₂ x := by
  ext i
  simp [Optimization.matMulVecEuc_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Partial gradient norm bounds on `Metric.closedBall 0 D_xu` (`1 ≤ D_xu`) imply partial
Lipschitz continuity of a `C^1` stage cost in both state and control arguments. -/
theorem lipschitz_on_ball_of_gradient_bound {dx du : ℕ}
    {ct : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hcd : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ ct p.1 p.2))
    {G D_xu : ℝ} (hD1 : 1 ≤ D_xu)
    (hgrad : ∀ x u, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu →
      ‖gradient (fun y ↦ ct y u) x‖ ≤ G * max D_xu 1 ∧
        ‖gradient (fun v ↦ ct x v) u‖ ≤ G * max D_xu 1) :
    (∀ x y u, ‖x‖ ≤ D_xu → ‖y‖ ≤ D_xu → ‖u‖ ≤ D_xu →
        |ct x u - ct y u| ≤ G * D_xu * ‖x - y‖) ∧
      (∀ x u v, ‖x‖ ≤ D_xu → ‖u‖ ≤ D_xu → ‖v‖ ≤ D_xu →
        |ct x u - ct x v| ≤ G * D_xu * ‖u - v‖) := by
  have hdiff := hcd.differentiable one_ne_zero
  have hmax : max D_xu 1 = D_xu := max_eq_left hD1
  constructor
  · intro x y u hx hy hu
    have hdiff_x : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin dx) ↦ ct z u) := by
      change Differentiable ℝ
        ((fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ ct p.1 p.2) ∘
          fun z ↦ (z, u))
      exact hdiff.comp (differentiable_id.prodMk (differentiable_const u))
    have hbound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) D_xu,
        ‖fderiv ℝ (fun z' ↦ ct z' u) z‖ ≤ G * D_xu := fun z hz ↦ by
      have hgz := (hgrad z u (mem_closedBall_zero_iff.mp hz) hu).1
      rw [gradient, LinearIsometryEquiv.norm_map, hmax] at hgz
      exact hgz
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) D_xu)
      (fun z _ ↦ hdiff_x z) hbound (convex_closedBall 0 D_xu)
      (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
    simpa only [Real.norm_eq_abs] using hmvt
  · intro x u v hx hu hv
    have hdiff_u : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin du) ↦ ct x w) := by
      change Differentiable ℝ
        ((fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ ct p.1 p.2) ∘
          fun w ↦ (x, w))
      exact hdiff.comp ((differentiable_const x).prodMk differentiable_id)
    have hbound : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin du)) D_xu,
        ‖fderiv ℝ (fun w' ↦ ct x w') w‖ ≤ G * D_xu := fun w hw ↦ by
      have hgw := (hgrad x w hx (mem_closedBall_zero_iff.mp hw)).2
      rw [gradient, LinearIsometryEquiv.norm_map, hmax] at hgw
      exact hgw
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin du)) D_xu)
      (fun w _ ↦ hdiff_u w) hbound (convex_closedBall 0 D_xu)
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
    simpa only [Real.norm_eq_abs] using hmvt

/-- Joint differentiability together with an `ℓ²`-bilinear gradient Lipschitz bound implies
`ContDiff ℝ 1` regularity. -/
theorem contDiff_one_of_l2_grad_lipschitz {dx du : ℕ}
    {ct : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) → ℝ}
    (hdiff : Differentiable ℝ ct) {L : ℝ}
    (hlip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ ct p - fderiv ℝ ct q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) :
    ContDiff ℝ 1 ct := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, Metric.continuous_iff.mpr fun q ε hε ↦ ?_⟩
  let C : ℝ := 2 * max L 0 + 1
  have hC_pos : 0 < C := by positivity
  have hprod_le : ∀ z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      √(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ √2 * ‖z‖ := fun z ↦ by
    have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    have hsq : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
      have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    calc √(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
        ≤ √(2 * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √2 * ‖z‖ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg z)]
  have hop : ∀ p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      ‖fderiv ℝ ct p - fderiv ℝ ct q‖ ≤ (2 * max L 0) * ‖p - q‖ := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
    rw [Real.norm_eq_abs]
    calc |(fderiv ℝ ct p - fderiv ℝ ct q) d|
        ≤ L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) := hlip p q d
      _ ≤ max L 0 * √(‖(p - q).1‖ ^ 2 + ‖(p - q).2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) := by
          rw [Prod.fst_sub, Prod.snd_sub]
          gcongr; exact le_max_left L 0
      _ ≤ max L 0 * (√2 * ‖p - q‖) * (√2 * ‖d‖) := by
          gcongr
          · exact hprod_le (p - q)
          · exact hprod_le d
      _ = (2 * max L 0) * ‖p - q‖ * ‖d‖ := by
          calc max L 0 * (√2 * ‖p - q‖) * (√2 * ‖d‖)
              = max L 0 * (√2 * √2) * ‖p - q‖ * ‖d‖ := by ring
            _ = (2 * max L 0) * ‖p - q‖ * ‖d‖ := by
                rw [Real.mul_self_sqrt (by norm_num)]; ring
  refine ⟨ε / C, div_pos hε hC_pos, fun p hp ↦ ?_⟩
  rw [dist_eq_norm] at hp ⊢
  calc ‖fderiv ℝ ct p - fderiv ℝ ct q‖
      ≤ (2 * max L 0) * ‖p - q‖ := hop p
    _ ≤ C * ‖p - q‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hp hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma hasFDerivAt_multiBallSmooth_integral {h d : ℕ} (δ : ℝ)
    {F : (Fin h → EuclideanSpace ℝ (Fin d)) → ℝ} (hF : ContDiff ℝ 1 F)
    (u₀ : Fin h → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (Optimization.multiBallSmooth δ F)
      (∫ z, fderiv ℝ F (u₀ + δ • z) ∂Optimization.unitBallPiMeasure h d) u₀ := by
  have hK : IsCompact (Set.pi Set.univ fun i : Fin h ↦ Metric.closedBall (u₀ i) (1 + |δ|)) :=
    isCompact_univ_pi fun i ↦ isCompact_closedBall (u₀ i) (1 + |δ|)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.continuous_fderiv one_ne_zero).continuousOn
  have hK_unit : IsCompact (Set.pi Set.univ fun _ : Fin h ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hshift_cont : Continuous (fun z : Fin h → EuclideanSpace ℝ (Fin d) ↦ u₀ + δ • z) :=
    continuous_const.add (continuous_id.const_smul δ)
  have hint_F : Integrable (fun z ↦ F (u₀ + δ • z)) (Optimization.unitBallPiMeasure h d) := by
    obtain ⟨CF, hCF⟩ := hK_unit.exists_bound_of_continuousOn
      (hF.continuous.comp hshift_cont).continuousOn
    refine Integrable.of_bound (hF.continuous.comp hshift_cont).aestronglyMeasurable CF ?_
    filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
    exact hCF z fun i _ ↦ mem_closedBall_zero_iff.mpr (hz i)
  have hint_F' :
      Integrable (fun z ↦ fderiv ℝ F (u₀ + δ • z)) (Optimization.unitBallPiMeasure h d) := by
    obtain ⟨CF', hCF'⟩ := hK_unit.exists_bound_of_continuousOn
      ((hF.continuous_fderiv one_ne_zero).comp hshift_cont).continuousOn
    refine Integrable.of_bound
      ((hF.continuous_fderiv one_ne_zero).comp hshift_cont).aestronglyMeasurable CF' ?_
    filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
    exact hCF' z fun i _ ↦ mem_closedBall_zero_iff.mpr (hz i)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u z ↦ F (u + δ • z)) (F' := fun u z ↦ fderiv ℝ F (u + δ • z))
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds u₀ zero_lt_one)
    (Filter.Eventually.of_forall fun u ↦
      (hF.continuous.comp (continuous_const.add (continuous_id.const_smul δ))).aestronglyMeasurable)
    hint_F hint_F'.aestronglyMeasurable ?_ (integrable_const C) ?_
  · filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h d] with z hz
    intro u hu
    refine hC (u + δ • z) (Set.mem_pi.mpr fun i _ ↦ ?_)
    have hui : ‖u i - u₀ i‖ ≤ 1 := (norm_le_pi_norm (u - u₀) i).trans (mem_ball_iff_norm.mp hu).le
    rw [mem_closedBall_iff_norm, Pi.add_apply, Pi.smul_apply, add_sub_right_comm]
    calc ‖(u i - u₀ i) + δ • z i‖ ≤ ‖u i - u₀ i‖ + ‖δ • z i‖ := norm_add_le _ _
      _ = ‖u i - u₀ i‖ + |δ| * ‖z i‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 + |δ| * 1 := by gcongr; exact hz i
      _ = 1 + |δ| := by ring
  · exact ae_of_all _ fun z u _ ↦ by
      simpa [Function.comp_def] using
        (hF.differentiable one_ne_zero (u + δ • z)).hasFDerivAt.comp u
          ((hasFDerivAt_id u).add_const (δ • z))

private lemma contDiff_one_windowCostEval {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ)
    (hc : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)) :
    ContDiff ℝ 1 (windowCostEval plant h c w t) := by
  let L_state : (Fin h → EuclideanSpace ℝ (Fin du)) →L[ℝ]
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦
          (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1)
            (Optimization.matMulVecEuc plant.B (v ⟨h - 2 - j.1, by omega⟩)),
           if _hh : 1 ≤ h then v ⟨h - 1, by omega⟩ else 0)
        map_add' := fun u v ↦ Prod.ext
          (by ext i; simp [Optimization.matMulVecEuc_add, Finset.sum_add_distrib])
          (by split_ifs <;> simp)
        map_smul' := fun r v ↦ Prod.ext
          (by ext i; simp [Optimization.matMulVecEuc_smul, Finset.smul_sum])
          (by split_ifs <;> simp) }
  let offset : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
    (∑ j : Fin (h - 1), Optimization.matMulVecEuc (plant.A ^ j.1) (w ((t : ℤ) - 1 - j.1)), 0)
  have heq : windowCostEval plant h c w t =
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2) ∘
        fun v ↦ L_state v + offset := funext fun v ↦ by
    rw [windowCostEval_def]
    dsimp only [Function.comp_def, L_state, offset, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, add_zero]
    congr 1
    · simp only [Optimization.matMulVecEuc_add, Finset.sum_add_distrib]
    · simp
  rw [heq]
  exact hc.comp (L_state.contDiff.add contDiff_const)

/-- Multi-ball randomized smoothing preserves the `(2 * L * κ ^ 6 / α)` `ℓ²` window gradient
Lipschitz bound of `windowCostEval`. -/
theorem l2_grad_lipschitz_multiBallSmooth_windowCostEval {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ) {κ α L : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hc_diff : Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (hc_lip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) :
    ∀ u v ξ : Fin h → EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (Optimization.multiBallSmooth δ (windowCostEval plant h c w t)) u -
        fderiv ℝ (Optimization.multiBallSmooth δ (windowCostEval plant h c w t)) v) ξ| ≤
        (2 * L * κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) *
          √(∑ i : Fin h, ‖ξ i‖ ^ 2) := by
  intro u v ξ
  by_cases huv : u = v
  · subst huv; simp
  · have hF_cd : ContDiff ℝ 1 (windowCostEval plant h c w t) :=
      contDiff_one_windowCostEval plant h c w t (contDiff_one_of_l2_grad_lipschitz hc_diff hc_lip)
    let F := windowCostEval plant h c w t
    let μ := Optimization.unitBallPiMeasure h du
    have hfu := (hasFDerivAt_multiBallSmooth_integral δ hF_cd u).fderiv
    have hfv := (hasFDerivAt_multiBallSmooth_integral δ hF_cd v).fderiv
    have hint_F' : ∀ x : Fin h → EuclideanSpace ℝ (Fin du),
        Integrable (fun z ↦ fderiv ℝ F (x + δ • z)) μ := fun x ↦ by
      have hK_unit : IsCompact (Set.pi Set.univ fun _ : Fin h ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin du)) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
      have hsc : Continuous (fun z : Fin h → EuclideanSpace ℝ (Fin du) ↦ x + δ • z) :=
        continuous_const.add (continuous_id.const_smul δ)
      obtain ⟨CF', hCF'⟩ := hK_unit.exists_bound_of_continuousOn
        ((hF_cd.continuous_fderiv one_ne_zero).comp hsc).continuousOn
      refine Integrable.of_bound
        ((hF_cd.continuous_fderiv one_ne_zero).comp hsc).aestronglyMeasurable CF' ?_
      filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h du] with z hz
      exact hCF' z fun i _ ↦ mem_closedBall_zero_iff.mpr (hz i)
    let evξ : ((Fin h → EuclideanSpace ℝ (Fin du)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ξ
    have heval : (fderiv ℝ (Optimization.multiBallSmooth δ F) u -
        fderiv ℝ (Optimization.multiBallSmooth δ F) v) ξ =
        ∫ z, (fderiv ℝ F (u + δ • z) - fderiv ℝ F (v + δ • z)) ξ ∂μ := by
      change evξ (fderiv ℝ (Optimization.multiBallSmooth δ F) u -
        fderiv ℝ (Optimization.multiBallSmooth δ F) v) = _
      rw [hfu, hfv, ← integral_sub (hint_F' u) (hint_F' v)]
      exact (evξ.integral_comp_comm ((hint_F' u).sub (hint_F' v))).symm
    have hF_lip :=
      l2_grad_lipschitz_windowCostEval plant h c w t hA hα_pos hα_le hκ_one hB hc_diff hc_lip
    have hpt : ∀ z : Fin h → EuclideanSpace ℝ (Fin du),
        |(fderiv ℝ F (u + δ • z) - fderiv ℝ F (v + δ • z)) ξ| ≤
          (2 * L * κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) *
            √(∑ i : Fin h, ‖ξ i‖ ^ 2) := fun z ↦ by
      simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hF_lip (u + δ • z) (v + δ • z) ξ
    have hint_diff : Integrable
        (fun z ↦ |(fderiv ℝ F (u + δ • z) - fderiv ℝ F (v + δ • z)) ξ|) μ :=
      (evξ.integrable_comp ((hint_F' u).sub (hint_F' v))).abs
    rw [heval]
    calc |∫ z, (fderiv ℝ F (u + δ • z) - fderiv ℝ F (v + δ • z)) ξ ∂μ|
        ≤ ∫ z, |(fderiv ℝ F (u + δ • z) - fderiv ℝ F (v + δ • z)) ξ| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin h → EuclideanSpace ℝ (Fin du),
            (2 * L * κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) *
              √(∑ i : Fin h, ‖ξ i‖ ^ 2) ∂μ :=
          integral_mono hint_diff (integrable_const _) hpt
      _ = (2 * L * κ ^ 6 / α) * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) *
            √(∑ i : Fin h, ‖ξ i‖ ^ 2) := by
          rw [integral_const, probReal_univ, one_smul]

private lemma sum_norm_dacWindow_sq_le {h dx du : ℕ} {w : ℤ → EuclideanSpace ℝ (Fin dx)}
    {W : ℝ} (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (t : ℕ)
    (d : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) :
    √(∑ k : Fin h, ‖dacWindow h w t ((frobEquiv h du dx).symm d) k‖ ^ 2) ≤
      (h : ℝ) * W * ‖d‖ := by
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  let D : Fin h → Matrix (Fin du) (Fin dx) ℝ := (frobEquiv h du dx).symm d
  have hD_op_sq : ∀ j : Fin h, ‖D j‖ ^ 2 ≤ ∑ a : Fin du, ∑ b : Fin dx, (D j a b) ^ 2 := fun j ↦ by
    let F := √(∑ a : Fin du, ∑ b : Fin dx, (D j a b) ^ 2)
    have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
    have hDj_le : ‖D j‖ ≤ F := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ hF_nn fun x ↦ ?_
      have hmul_sq : ‖Optimization.matMulVecEuc (D j) x‖ ^ 2 ≤ F ^ 2 * ‖x‖ ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          sq_nonneg (D j a b)), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Finset.sum_mul]
        exact Finset.sum_le_sum fun a _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ D j a b) (fun b ↦ x b)
      exact (abs_le_of_sq_le_sq' (hmul_sq.trans_eq (by ring))
        (mul_nonneg hF_nn (norm_nonneg x))).2
    exact (pow_le_pow_left₀ (norm_nonneg _) hDj_le 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _))
  have hsum_op_sq : ∑ j : Fin h, ‖D j‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    calc ∑ j : Fin h, ‖D j‖ ^ 2
        ≤ ∑ j : Fin h, ∑ a : Fin du, ∑ b : Fin dx, (D j a b) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hD_op_sq j
      _ = ‖d‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Fintype.sum_prod_type]; rfl
  have hk_sq : ∀ k : Fin h, ‖dacWindow h w t D k‖ ^ 2 ≤ (h : ℝ) * W ^ 2 * ‖d‖ ^ 2 := fun k ↦ by
    have hk_norm : ‖dacWindow h w t D k‖ ≤ W * ∑ j : Fin h, ‖D j‖ := by
      rw [dacWindow_apply, Optimization.dacControl_def]
      calc ‖∑ j : Fin h, Optimization.matMulVecEuc (D j)
              (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)))‖
          ≤ ∑ j : Fin h, ‖Optimization.matMulVecEuc (D j)
              (w (((t - (h - 1 - k.1) : ℕ) : ℤ) - (j.1 + 1 : ℕ)))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin h, ‖D j‖ * W := Finset.sum_le_sum fun j _ ↦
            (Optimization.norm_matMulVecEuc_le _ _).trans
              (mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _))
        _ = W * ∑ j : Fin h, ‖D j‖ := by rw [← Finset.sum_mul, mul_comm]
    have hcs : (∑ j : Fin h, ‖D j‖) ^ 2 ≤ (h : ℝ) * ‖d‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin h ↦ (1 : ℝ))
        (fun j : Fin h ↦ ‖D j‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hsum_op_sq (Nat.cast_nonneg h))
    calc ‖dacWindow h w t D k‖ ^ 2
        ≤ (W * ∑ j : Fin h, ‖D j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk_norm 2
      _ = W ^ 2 * (∑ j : Fin h, ‖D j‖) ^ 2 := mul_pow _ _ 2
      _ ≤ W ^ 2 * ((h : ℝ) * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg W)
      _ = (h : ℝ) * W ^ 2 * ‖d‖ ^ 2 := by ring
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ k : Fin h, ‖dacWindow h w t D k‖ ^ 2
      ≤ ∑ _ : Fin h, ((h : ℝ) * W ^ 2 * ‖d‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ hk_sq k
    _ = ((h : ℝ) * W * ‖d‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma frob_fderiv_lipschitz_of_window {h dx du : ℕ}
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} {W : ℝ} (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (t : ℕ)
    {Ψ : (Fin h → EuclideanSpace ℝ (Fin du)) → ℝ} (hΨ_diff : Differentiable ℝ Ψ)
    {L_F : ℝ} (hL_F : 0 ≤ L_F)
    (hΨ_lip : ∀ u v ξ : Fin h → EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ Ψ u - fderiv ℝ Ψ v) ξ| ≤
        L_F * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) * √(∑ i : Fin h, ‖ξ i‖ ^ 2))
    (v₁ v₂ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) :
    ‖fderiv ℝ (fun y ↦ Ψ (dacWindow h w t ((frobEquiv h du dx).symm y))) v₁ -
      fderiv ℝ (fun y ↦ Ψ (dacWindow h w t ((frobEquiv h du dx).symm y))) v₂‖ ≤
      L_F * ((h : ℝ) ^ 2 * W ^ 2) * ‖v₁ - v₂‖ := by
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  let Λ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx) →L[ℝ] (Fin h → EuclideanSpace ℝ (Fin du)) :=
    LinearMap.toContinuousLinearMap ((dacWindowLM h w t).comp (frobEquiv h du dx).symm.toLinearMap)
  have hfderiv : ∀ y, fderiv ℝ (fun z ↦ Ψ (dacWindow h w t ((frobEquiv h du dx).symm z))) y =
      (fderiv ℝ Ψ (Λ y)).comp Λ := fun y ↦ by
    change fderiv ℝ (Ψ ∘ Λ) y = _
    exact ((hΨ_diff (Λ y)).hasFDerivAt.comp y Λ.hasFDerivAt).fderiv
  rw [hfderiv v₁, hfderiv v₂]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_
  rw [Real.norm_eq_abs, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have hsub_eq : ∑ i : Fin h, ‖Λ v₁ i - Λ v₂ i‖ ^ 2 = ∑ i : Fin h, ‖Λ (v₁ - v₂) i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Pi.sub_apply, ← map_sub]
  calc |(fderiv ℝ Ψ (Λ v₁) - fderiv ℝ Ψ (Λ v₂)) (Λ d)|
      ≤ L_F * √(∑ i : Fin h, ‖Λ v₁ i - Λ v₂ i‖ ^ 2) * √(∑ i : Fin h, ‖Λ d i‖ ^ 2) :=
        hΨ_lip (Λ v₁) (Λ v₂) (Λ d)
    _ = L_F * √(∑ i : Fin h, ‖dacWindow h w t ((frobEquiv h du dx).symm (v₁ - v₂)) i‖ ^ 2) *
          √(∑ i : Fin h, ‖dacWindow h w t ((frobEquiv h du dx).symm d) i‖ ^ 2) := by
        rw [hsub_eq]; rfl
    _ ≤ L_F * ((h : ℝ) * W * ‖v₁ - v₂‖) * ((h : ℝ) * W * ‖d‖) := by
        gcongr
        · exact sum_norm_dacWindow_sq_le hw t (v₁ - v₂)
        · exact sum_norm_dacWindow_sq_le hw t d
    _ = L_F * ((h : ℝ) ^ 2 * W ^ 2) * ‖v₁ - v₂‖ * ‖d‖ := by ring

private lemma nonneg_of_joint_grad_lipschitz {dx du : ℕ} (hpos : 0 < dx ∨ 0 < du)
    {ct : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) → ℝ} {L : ℝ}
    (hlip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ ct p - fderiv ℝ ct q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) :
    0 ≤ L := by
  rcases hpos with hdx | hdu
  · let e : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
      (EuclideanSpace.single ⟨0, hdx⟩ (1 : ℝ), 0)
    have htest := hlip e 0 e
    have he1 : ‖e.1 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).1‖ ^ 2 +
        ‖e.2 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).2‖ ^ 2 = 1 := by
      simp [e]
    have he2 : ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 = 1 := by simp [e]
    rw [he1, he2, Real.sqrt_one, mul_one, mul_one] at htest
    exact (abs_nonneg _).trans htest
  · let e : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
      (0, EuclideanSpace.single ⟨0, hdu⟩ (1 : ℝ))
    have htest := hlip e 0 e
    have he1 : ‖e.1 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).1‖ ^ 2 +
        ‖e.2 - (0 : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)).2‖ ^ 2 = 1 := by
      simp [e]
    have he2 : ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 = 1 := by simp [e]
    rw [he1, he2, Real.sqrt_one, mul_one, mul_one] at htest
    exact (abs_nonneg _).trans htest

/-- Frobenius-norm gradient Lipschitz continuity of the unsmoothed idealized cost
`v ↦ windowCostEval plant h c w t (dacWindow h w t ((frobEquiv h du dx).symm v))` under `L`-smooth
stage costs. -/
theorem frob_grad_lipschitz_idealCost {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) {κ α W L : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hc_diff : Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (hc_lip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (v₁ v₂ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) :
    ‖fderiv ℝ
        (fun y ↦ windowCostEval plant h c w t (dacWindow h w t ((frobEquiv h du dx).symm y))) v₁ -
      fderiv ℝ
        (fun y ↦ windowCostEval plant h c w t (dacWindow h w t ((frobEquiv h du dx).symm y))) v₂‖ ≤
      (2 * L * κ ^ 6 / α) * ((h : ℝ) ^ 2 * W ^ 2) * ‖v₁ - v₂‖ := by
  by_cases hpos : 0 < dx ∨ 0 < du
  · have hL_nn : 0 ≤ L := nonneg_of_joint_grad_lipschitz hpos hc_lip
    have hκ : 0 ≤ κ := by linarith
    have hF_diff : Differentiable ℝ (windowCostEval plant h c w t) :=
      (contDiff_one_windowCostEval plant h c w t
        (contDiff_one_of_l2_grad_lipschitz hc_diff hc_lip)).differentiable one_ne_zero
    exact frob_fderiv_lipschitz_of_window hw t hF_diff (by positivity)
      (l2_grad_lipschitz_windowCostEval plant h c w t hA hα_pos hα_le hκ_one hB hc_diff hc_lip)
      v₁ v₂
  · have hv : v₁ = v₂ := by
      ext ⟨_, a, _⟩; exact absurd a.isLt (by omega)
    subst hv; simp

/-- Frobenius-norm gradient Lipschitz continuity of `smoothedIdealCost` under `L`-smooth stage
costs. -/
theorem frob_grad_lipschitz_smoothedIdealCost {dx du : ℕ}
    (plant : Optimization.LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ) (t : ℕ) {κ α W L : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hc_diff : Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2))
    (hc_lip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (v₁ v₂ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) :
    ‖fderiv ℝ (fun y ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm y)) v₁ -
      fderiv ℝ (fun y ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm y)) v₂‖ ≤
      (2 * L * κ ^ 6 / α) * ((h : ℝ) ^ 2 * W ^ 2) * ‖v₁ - v₂‖ := by
  by_cases hpos : 0 < dx ∨ 0 < du
  · have hL_nn : 0 ≤ L := nonneg_of_joint_grad_lipschitz hpos hc_lip
    have hκ : 0 ≤ κ := by linarith
    have hF_cd : ContDiff ℝ 1 (windowCostEval plant h c w t) :=
      contDiff_one_windowCostEval plant h c w t (contDiff_one_of_l2_grad_lipschitz hc_diff hc_lip)
    have hΦ_diff : Differentiable ℝ
        (Optimization.multiBallSmooth δ (windowCostEval plant h c w t)) := fun u₀ ↦
      (hasFDerivAt_multiBallSmooth_integral δ hF_cd u₀).differentiableAt
    have heq : (fun y ↦ smoothedIdealCost plant h c w δ t ((frobEquiv h du dx).symm y)) =
        fun y ↦ Optimization.multiBallSmooth δ (windowCostEval plant h c w t)
          (dacWindow h w t ((frobEquiv h du dx).symm y)) :=
      funext fun y ↦ smoothedIdealCost_def plant h c w δ t _
    rw [heq]
    exact frob_fderiv_lipschitz_of_window hw t hΦ_diff (by positivity)
      (l2_grad_lipschitz_multiBallSmooth_windowCostEval plant h c w δ t hA hα_pos hα_le hκ_one hB
        hc_diff hc_lip) v₁ v₂
  · have hv : v₁ = v₂ := by
      ext ⟨_, a, _⟩; exact absurd a.isLt (by omega)
    subst hv; simp

end SmoothnessAndGradientBridge

end Papers.arxiv_2305_17552
