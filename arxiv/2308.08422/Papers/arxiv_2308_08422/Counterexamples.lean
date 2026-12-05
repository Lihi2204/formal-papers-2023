module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Norkin, Alois Pichler, Anton
   Kozyriev, "Constrained Global Optimization by Smoothing", arXiv:2308.08422,
   https://arxiv.org/abs/2308.08422. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08422.BallSGD
public import Papers.arxiv_2308_08422.GaussianSGD

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Counterexamples for Source Statement Discrepancies

Formal verification on genuine canonical Euclidean and Hilbert spaces of the source statement
discrepancies recorded in `README.md#formalization-notes` for Vladimir Norkin, Alois Pichler,
and Anton Kozyriev, *Constrained Global Optimization by Smoothing* (`arXiv:2308.08422`), under
standard Lean axioms:

1. **Nesterov–Spokoiny second-moment constant (`paper.tex:206`)**: for the `1`-Lipschitz linear
   functional `F(x) = x₀` on `EuclideanSpace ℝ (Fin 1)`, the Gaussian two-point second moment equals
   `3 > 1 = n · L²` (`nesterovSpokoiny_secondMoment_counterexample`).
2. **Theorem 2 radius bound and `t = 1` denominator (`paper.tex:212-235`)**: on `X = [-1, 1]`
   (`sup_{x ∈ X} ‖x‖ ≤ 1`), `F(x) = x` (`L = 1`), `x₁ = 1`, `x* = -1`, the initial suboptimality is
   `2`, violating the claimed `D = 1` constant-step bound `√(2(C + 1))` for all `0 ≤ C < 1` and
   yielding `0` on the right-hand side at `t = 1` where `√t - 1 = 0`
   (`theorem2_radius_counterexample`, `theorem2_horizon_one_counterexample`).
3. **Theorem 3 Gaussian smoothing bias, radius bound, and `t = 1` denominator
   (`paper.tex:336-360`)**: on `EuclideanSpace ℝ (Fin 4)` (`n = 4`), the `1`-Lipschitz norm
   `F(x) = ‖x‖` satisfies `F₁(0) - F(0) = 3 √(2π) / 4 > 1 = L h`
   (`gaussianSmoothing_bias_counterexample`), and on `X = [-1, 1]` with `D = 1`, `T = 1`, `K = 1`
   the initial suboptimality `2` exceeds `√2` (`theorem3_radius_counterexample`,
   `theorem3_horizon_one_counterexample`).
4. **Example 1 penalty signs (`paper.tex:408-412`)**: proved in `PolygonExample.lean`
   (`forall_lt_polygonPenaltyF3`, `not_bddAbove_polygonPenaltyF3`).
-/

public section

namespace Papers.arxiv_2308_08422

open MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

/-! ### Private helper lemmas on `EuclideanSpace ℝ (Fin 1)` -/

section Helpers

private lemma lipschitzWith_coordZero1 :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  change |(x - y).ofLp 0| ≤ ‖x - y‖
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x - y) 0

private lemma convexOn_coordZero1 :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_rfl]

private lemma norm_sq_E1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ballSmoothedFun_coordZero1 (h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    NonsmoothOptimization.ballSmoothedFun h
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) x = x.ofLp 0 := by
  have hlin : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        inner ℝ (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) z + 0 := by
    ext z
    simp [PiLp.inner_apply]
  rw [hlin, NonsmoothOptimization.ballSmoothedFun_affine]
  simp [PiLp.inner_apply]

private lemma gaussSmoothedFun_coordZero1 (h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gaussSmoothedFun h (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) x = x.ofLp 0 := by
  rw [gaussSmoothedFun_apply]
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (x + h • y).ofLp 0) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 + h * y.ofLp 0 := by
    ext y
    simp
  let clm : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun z ↦ z.ofLp 0
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  have hid : Integrable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin 1))) 1
      ENNReal.one_ne_top).integrable le_rfl
  have hint1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) := integrable_const _
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ h * y.ofLp 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    (clm.integrable_comp hid).const_mul h
  have hzero : ∫ y : EuclideanSpace ℝ (Fin 1), y.ofLp 0
      ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 0 := by
    have h1 : ∫ y : EuclideanSpace ℝ (Fin 1), clm y ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) =
        clm (∫ y : EuclideanSpace ℝ (Fin 1), y ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      clm.integral_comp_comm hid
    rw [integral_id_stdGaussian, map_zero] at h1
    exact h1
  simp_rw [heq]
  rw [integral_add hint1 hint2, integral_const, integral_const_mul, hzero]
  simp

private lemma mem_closedBall_one_toLp1 :
    (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_E1]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))]

private lemma mem_closedBall_one_toLpNeg1 :
    (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖(WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_E1]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1))]

private lemma unifAvgIterate_one {G : Type*} [AddCommGroup G] [Module ℝ G] (x : ℕ → G) :
    unifAvgIterate x 1 = x 0 := by
  simp [unifAvgIterate_def]

private lemma weightedAvgIterate_one {G : Type*} [AddCommGroup G] [Module ℝ G]
    {w : ℕ → ℝ} (hw : w 0 ≠ 0) (x : ℕ → G) :
    weightedAvgIterate w x 1 = x 0 := by
  simp [weightedAvgIterate_def, inv_smul_smul₀ hw]

end Helpers

/-! ### Counterexample 1: Nesterov–Spokoiny Second-Moment Constant (`paper.tex:206`) -/

section Counterexample1

/-- **Counterexample to `paper.tex:206`**: for the `1`-Lipschitz linear functional
`F(x) = x₀` on `EuclideanSpace ℝ (Fin 1)` (`n = 1`, `L = 1`) and any `h ≠ 0`, the Gaussian
two-point gradient estimator has second moment `3 > 1 = n · L²`. -/
theorem nesterovSpokoiny_secondMoment_counterexample {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0
    let n : ℝ := (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)
    let L : ℝ := 1
    LipschitzWith 1 F ∧
      ∫ η, ‖gaussTwoPointEstimator F h x η‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 3 ∧
      n * L ^ 2 <
        ∫ η, ‖gaussTwoPointEstimator F h x η‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
  intro F n L
  have hest : ∀ η : EuclideanSpace ℝ (Fin 1),
      ‖gaussTwoPointEstimator F h x η‖ ^ 2 = ‖η‖ ^ 4 := by
    intro η
    have hdiff : F (x + h • η) - F (x - h • η) = 2 * h * η.ofLp 0 := by
      dsimp [F]; simp; ring
    have hcoef : (1 / (2 * h)) * (F (x + h • η) - F (x - h • η)) = η.ofLp 0 := by
      rw [hdiff]; field_simp [hh]
    rw [gaussTwoPointEstimator_apply, hcoef, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← norm_sq_E1 η]
    ring
  have hint : ∫ η : EuclideanSpace ℝ (Fin 1), ‖η‖ ^ 4
      ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) = 3 := by
    have hmap : ∫ r : ℝ, r ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))).map (‖·‖) =
        ∫ η : EuclideanSpace ℝ (Fin 1), ‖η‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
      integral_map measurable_norm.aemeasurable
        (by fun_prop : Continuous fun r : ℝ ↦ r ^ 4).aestronglyMeasurable
    rw [← hmap, stdGaussian_map_norm, finrank_euclideanSpace_fin]
    have hform := TauCeti.Probability.integral_pow_chiMeasure (k := 1) (s := 1)
      zero_lt_one one_pos 4
    have h12 : ((1 : ℝ) + (4 : ℕ)) / 2 = (1 / 2 + 1) + 1 := by norm_num
    have hgam0 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    push_cast
    rw [hform, h12, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num)]
    norm_num
    field_simp
    ring
  simp_rw [hest]
  refine ⟨lipschitzWith_coordZero1, hint, ?_⟩
  have hn : n = 1 := by simp [n]
  rw [hint, hn]
  norm_num [L]

end Counterexample1

/-! ### Counterexample 2: Theorem 2 Radius Bound and `t = 1` Denominator (`paper.tex:212-235`) -/

section Counterexample2

/-- **Counterexample to Theorem 2 (`paper.tex:212-235`) under radius bound `sup_{x ∈ X} ‖x‖ ≤ D`**:
on `X = closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)`, every `x ∈ X` satisfies `‖x‖ ≤ 1` (`D = 1`),
`F(x) = x₀` is `1`-Lipschitz and convex, `x₁ = 1 ∈ X`, `x* = -1 ∈ X`, yet at `T = 1`, `K = 1`
the expected suboptimality equals `2`, strictly exceeding `(L D / √T) √(2 n / K) √(C + K / n)`
for every `0 ≤ C < 1`. -/
theorem theorem2_radius_counterexample {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1) :
    let n : ℝ := (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)
    let ρ : ℝ := 1 * Real.sqrt (n * (1 : ℕ)) /
      (1 * Real.sqrt (2 * (1 : ℕ) * (C + (1 : ℕ) / n)))
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖x‖ ≤ (1 : ℝ)) ∧
      (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) ∧
      ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) ∧
      ((1 : ℝ) * 1 / Real.sqrt (1 : ℕ)) * Real.sqrt (2 * n / (1 : ℕ)) *
        Real.sqrt (C + (1 : ℕ) / n) <
      ∫ ω, NonsmoothOptimization.ballSmoothedFun (1 / 10)
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (unifAvgIterate
          (fun τ ↦ ballSGDSequence (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
            (WithLp.toLp 2 ![1]) (fun _ ↦ ρ) (fun _ ↦ 1 / 10) 1 τ ω) 1)
        ∂(iidSeqMeasure
          (NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin 1)) 1)) -
        NonsmoothOptimization.ballSmoothedFun (1 / 10)
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (WithLp.toLp 2 ![-1]) := by
  intro n ρ
  have hval : ∀ ω, NonsmoothOptimization.ballSmoothedFun (1 / 10)
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (unifAvgIterate (fun τ ↦ ballSGDSequence (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (WithLp.toLp 2 ![1]) (fun _ ↦ ρ) (fun _ ↦ 1 / 10) 1 τ ω) 1) -
      NonsmoothOptimization.ballSmoothedFun (1 / 10)
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (WithLp.toLp 2 ![-1]) = 2 := by
    intro ω
    rw [unifAvgIterate_one, ballSGDSequence_zero, ballSmoothedFun_coordZero1,
      ballSmoothedFun_coordZero1]
    simp
    norm_num
  have hint : ∫ ω, NonsmoothOptimization.ballSmoothedFun (1 / 10)
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (unifAvgIterate (fun τ ↦ ballSGDSequence (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (WithLp.toLp 2 ![1]) (fun _ ↦ ρ) (fun _ ↦ 1 / 10) 1 τ ω) 1)
      ∂(iidSeqMeasure
        (NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin 1)) 1)) -
      NonsmoothOptimization.ballSmoothedFun (1 / 10)
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (WithLp.toLp 2 ![-1]) = 2 := by
    have hconst : ∀ ω, NonsmoothOptimization.ballSmoothedFun (1 / 10)
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (unifAvgIterate (fun τ ↦ ballSGDSequence (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (WithLp.toLp 2 ![1]) (fun _ ↦ ρ) (fun _ ↦ 1 / 10) 1 τ ω) 1) =
        NonsmoothOptimization.ballSmoothedFun (1 / 10)
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (WithLp.toLp 2 ![-1]) + 2 :=
      fun ω ↦ by linarith [hval ω]
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul]
    ring
  have hn : n = 1 := by simp [n]
  refine ⟨fun x hx ↦ by simpa [dist_zero_right] using hx, mem_closedBall_one_toLp1,
    mem_closedBall_one_toLpNeg1, lipschitzWith_coordZero1, convexOn_coordZero1, ?_⟩
  rw [hint, hn]
  simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one, one_mul]
  calc
    Real.sqrt 2 * Real.sqrt (C + 1) = Real.sqrt (2 * (C + 1)) :=
      (Real.sqrt_mul zero_le_two (C + 1)).symm
    _ < Real.sqrt 4 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq zero_le_two

/-- **Counterexample to Theorem 2 (`paper.tex:228, 232`) at `t = 1`**: for `t = 1`,
`√t - 1 = 0`, so the claimed upper bound evaluates to `0`, whereas the suboptimality at `t = 1`
equals `2 > 0`. -/
theorem theorem2_horizon_one_counterexample (C : ℝ) (hC : 0 ≤ C) :
    let n : ℝ := (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)
    let ρ : ℕ → ℝ := fun τ ↦ 2 * Real.sqrt (n * (1 : ℕ)) /
      (1 * Real.sqrt (2 * ((τ : ℝ) + 1) * (C + (1 : ℕ) / n)))
    let h : ℕ → ℝ := fun τ ↦ 1 * ρ τ / (1 : ℕ)
    ((2 : ℝ) * 1 / 2) * Real.sqrt (n / (1 : ℕ)) * Real.sqrt (2 + C + (1 : ℕ) / n) *
        ((2 + Real.log ((1 : ℕ) : ℝ)) / (Real.sqrt ((1 : ℕ) : ℝ) - 1)) = 0 ∧
      0 < ∫ ω, (weightedAvgIterate ρ
        (fun τ ↦ ballSGDSequence (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (WithLp.toLp 2 ![1]) ρ h 1 τ ω) 1).ofLp 0
        ∂(iidSeqMeasure
          (NonsmoothOptimization.uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin 1)) 1)) -
        (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)).ofLp 0 := by
  intro n ρ h
  have hρ0 : ρ 0 ≠ 0 := by
    dsimp [ρ]
    have hn : 0 < n := by simp [n]
    positivity
  have havg : ∀ ω, weightedAvgIterate ρ (fun τ ↦ ballSGDSequence
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (WithLp.toLp 2 ![1]) ρ h 1 τ ω) 1 = (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) :=
    fun ω ↦ by
      rw [weightedAvgIterate_one hρ0, ballSGDSequence_zero]
  refine ⟨by simp, ?_⟩
  simp_rw [havg]
  rw [integral_const, probReal_univ, one_smul]
  simp

end Counterexample2

/-!
### Counterexample 3: Theorem 3 Bias, Radius Bound, and `t = 1` Denominator (`paper.tex:336-360`)
-/

section Counterexample3

/-- **Counterexample to omitted `√n` in Gaussian smoothing bias (`paper.tex:315, 358`)**:
on `EuclideanSpace ℝ (Fin 4)` (`n = 4`), the `1`-Lipschitz norm `F(x) = ‖x‖` at `x = 0`, `h = 1`
satisfies `F₁(0) - F(0) = 3 √(2π) / 4 > 1 = L · h`. -/
theorem gaussianSmoothing_bias_counterexample :
    let E4 := EuclideanSpace ℝ (Fin 4)
    let F : E4 → ℝ := fun x ↦ ‖x‖
    let L : ℝ := 1
    let h : ℝ := 1
    LipschitzWith 1 F ∧
      gaussSmoothedFun h F 0 - F 0 = 3 * Real.sqrt (2 * Real.pi) / 4 ∧
      L * h < gaussSmoothedFun h F 0 - F 0 := by
  intro E4 F L h
  have hF : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact abs_norm_sub_norm_le x y
  have heq : gaussSmoothedFun h F 0 - F 0 = 3 * Real.sqrt (2 * Real.pi) / 4 := by
    rw [gaussSmoothedFun_apply]
    simp only [F, h, zero_add, one_smul, norm_zero, sub_zero]
    have hmap : ∫ r : ℝ, r ∂(stdGaussian E4).map (‖·‖) = ∫ y : E4, ‖y‖ ∂stdGaussian E4 :=
      integral_map measurable_norm.aemeasurable continuous_id.aestronglyMeasurable
    rw [← hmap, stdGaussian_map_norm, finrank_euclideanSpace_fin]
    have hform := TauCeti.Probability.integral_pow_chiMeasure (k := 4) (s := 1)
      (by norm_num) one_pos 1
    have h52 : ((4 : ℝ) + (1 : ℕ)) / 2 = (1 / 2 + 1) + 1 := by norm_num
    have h42 : (4 : ℝ) / 2 = 1 + 1 := by norm_num
    have hgam0 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [show (fun x : ℝ ↦ x) = (fun x : ℝ ↦ x ^ 1) by funext x; simp]
    push_cast
    rw [hform, h52, h42, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.Gamma_one_half_eq]
    have hsq : Real.sqrt 2 * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi) :=
      (Real.sqrt_mul zero_le_two Real.pi).symm
    field_simp
    push_cast
    rw [← Real.sqrt_eq_rpow]
    linarith [hsq]
  refine ⟨hF, heq, ?_⟩
  rw [heq]
  dsimp [L, h]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h4 : (4 : ℝ) = Real.sqrt 16 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans (by norm_num)
  have h3 : (3 : ℝ) = Real.sqrt 9 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)).symm.trans (by norm_num)
  have hsq : (4 : ℝ) < 3 * Real.sqrt (2 * Real.pi) := by
    calc
      (4 : ℝ) = Real.sqrt 16 := h4
      _ < Real.sqrt (9 * (2 * Real.pi)) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      _ = Real.sqrt 9 * Real.sqrt (2 * Real.pi) := Real.sqrt_mul (by norm_num) (2 * Real.pi)
      _ = 3 * Real.sqrt (2 * Real.pi) := by rw [← h3]
  linarith

/-- **Counterexample to Theorem 3 (`paper.tex:336-342`) under radius bound `sup_{x ∈ X} ‖x‖ ≤ D`**:
on `X = closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)` (`sup_{x ∈ X} ‖x‖ ≤ 1`, `D = 1`),
`F(x) = x₀` (`L = 1`), `K = 1`, `T = 1`, the expected suboptimality equals `2`, strictly
exceeding `(L D / √T) √(2 (1 + (n - 1) / K)) = √2`. -/
theorem theorem3_radius_counterexample :
    let n : ℝ := (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)
    let ρ : ℝ := 1 / (1 * Real.sqrt (2 * (1 : ℕ) * (1 + (n - 1) / (1 : ℕ))))
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖x‖ ≤ (1 : ℝ)) ∧
      (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ∧
      LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) ∧
      ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) ∧
      ((1 : ℝ) * 1 / Real.sqrt (1 : ℕ)) * Real.sqrt (2 * (1 + (n - 1) / (1 : ℕ))) <
      ∫ ω, gaussSmoothedFun 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (unifAvgIterate (fun τ ↦ gaussSGDSequence
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (WithLp.toLp 2 ![1]) (fun _ ↦ ρ) (fun _ ↦ 1) 1 τ ω) 1)
        ∂(iidSeqMeasure (gaussBatchMeasure (EuclideanSpace ℝ (Fin 1)) 1)) -
        gaussSmoothedFun 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
          (WithLp.toLp 2 ![-1]) := by
  intro n ρ
  have hval : ∀ ω, gaussSmoothedFun 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (unifAvgIterate (fun τ ↦ gaussSGDSequence
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (WithLp.toLp 2 ![1]) (fun _ ↦ ρ) (fun _ ↦ 1) 1 τ ω) 1) =
      gaussSmoothedFun 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (WithLp.toLp 2 ![-1]) + 2 := by
    intro ω
    rw [unifAvgIterate_one, gaussSGDSequence_zero, gaussSmoothedFun_coordZero1,
      gaussSmoothedFun_coordZero1]
    simp
    norm_num
  have hint : ∫ ω, gaussSmoothedFun 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (unifAvgIterate (fun τ ↦ gaussSGDSequence
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (WithLp.toLp 2 ![1]) (fun _ ↦ ρ) (fun _ ↦ 1) 1 τ ω) 1)
      ∂(iidSeqMeasure (gaussBatchMeasure (EuclideanSpace ℝ (Fin 1)) 1)) -
      gaussSmoothedFun 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (WithLp.toLp 2 ![-1]) = 2 := by
    simp_rw [hval]
    rw [integral_const, probReal_univ, one_smul]
    ring
  have hn : n = 1 := by simp [n]
  refine ⟨fun x hx ↦ by simpa [dist_zero_right] using hx, mem_closedBall_one_toLp1,
    mem_closedBall_one_toLpNeg1, lipschitzWith_coordZero1, convexOn_coordZero1, ?_⟩
  rw [hint, hn]
  simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one, sub_self, add_zero, one_mul]
  calc
    Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq zero_le_two

/-- **Counterexample to Theorem 3 (`paper.tex:347, 355`) at `t = 1`**: for `t = 1`,
`√t - 1 = 0`, so the claimed upper bound evaluates to `0`, whereas the suboptimality at `t = 1`
equals `2 > 0`. -/
theorem theorem3_horizon_one_counterexample :
    let n : ℝ := (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)
    let ρ : ℕ → ℝ := fun τ ↦ 2 / (1 * Real.sqrt (((τ : ℝ) + 1) * (1 + (n + 3) / (1 : ℕ))))
    let h : ℕ → ℝ := fun τ ↦ 1 * ρ τ / (1 : ℕ)
    ((2 : ℝ) * 1 / 2) * Real.sqrt (1 + (n + 3) / (1 : ℕ)) *
        ((2 + Real.log ((1 : ℕ) : ℝ)) / (Real.sqrt ((1 : ℕ) : ℝ) - 1)) = 0 ∧
      0 < ∫ ω, (weightedAvgIterate ρ
        (fun τ ↦ gaussSGDSequence (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (WithLp.toLp 2 ![1]) ρ h 1 τ ω) 1).ofLp 0
        ∂(iidSeqMeasure (gaussBatchMeasure (EuclideanSpace ℝ (Fin 1)) 1)) -
        (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)).ofLp 0 := by
  intro n ρ h
  have hρ0 : ρ 0 ≠ 0 := by
    dsimp [ρ]
    have hn : 0 < n := by simp [n]
    positivity
  have havg : ∀ ω, weightedAvgIterate ρ (fun τ ↦ gaussSGDSequence
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (WithLp.toLp 2 ![1]) ρ h 1 τ ω) 1 = (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) :=
    fun ω ↦ by
      rw [weightedAvgIterate_one hρ0, gaussSGDSequence_zero]
  refine ⟨by simp, ?_⟩
  simp_rw [havg]
  rw [integral_const, probReal_univ, one_smul]
  simp

end Counterexample3

end Papers.arxiv_2308_08422
