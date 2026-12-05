module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2309_09719.ClientDrift
public import Papers.arxiv_2309_09719.ScheduleComplexity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi

/-!
# Intended-Domain Non-Convex Heterogeneous Witness and Source-Discrepancy Counterexamples

Constructs a multi-client (`N = 2`), multi-dimensional (`d = 2`), smooth non-convex heterogeneous
federated optimization witness with positive-variance unbiased stochastic gradients on
`Measure.infinitePi` and schedule `witnessLogSchedule` (`witness_joint_assumptions_satisfied`),
and four counterexamples on smooth non-convex `EuclideanSpace ℝ (Fin d)` objectives documenting
the source discrepancies of Hao Sun et al., *"FedLALR: Client-Specific Adaptive Learning Rates
Achieve Linear Speedup for Non-IID Data"* (`arXiv:2309.09719v1`), under standard Lean axioms.

- **Non-vacuity (`4-Analysis.tex:5-16, 37-54, 117-125`)**: `witnessObj`, `witnessDist`,
  `witnessGradSample`, `witnessMeasure`, `witnessStream`, `witnessLogSchedule`,
  `witness_joint_assumptions_satisfied`.
- **E1 (`6-Appendix.tex:657, 666, 972, 1017`, `4-Analysis.tex:42`)**: `printedFixedIntervalPhi`,
  `counterexample_eps_gt_G_inf_bounds_and_phi`.
- **E2 (`4-Analysis.tex:42, 47-52`, `6-Appendix.tex:192, 197-202`)**: `scaledCosObj`,
  `counterexample_theorem1_printed_eps4_exponent`.
- **E3 (`6-Appendix.tex:164-165`, `6-Appendix-2.tex:55-59`)**: `printedRestartEq55RHS`,
  `counterexample_restart_momentum_lemma1_and_eq55`.
- **E4 (`6-Appendix-3.tex:183, 260, 334`)**: `counterexample_adaptive_nonmonotone_KT_pred`.
-/

public section
namespace Papers.arxiv_2309_09719
open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace Topology

/-! ### 0. Internal Smooth Separable Cosine Objective Infrastructure -/

private theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : |(a - b) / 2| = |a - b| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [abs_nonneg (Real.sin ((a - b) / 2)), abs_nonneg (a - b)]
private theorem one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2), Real.sin_sq_le_sq (x := θ / 2)]
private noncomputable def sepCosObj {d : ℕ} (w s : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, w j * (1 - Real.cos (s j * x j))
private theorem sepCosObj_nonneg {d : ℕ} {w s : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ sepCosObj w s x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sub_nonneg.mpr (Real.cos_le_one _))
private theorem hasGradientAt_sepCosObj {d : ℕ} (w s : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (sepCosObj w s)
      (WithLp.toLp 2 (fun j : Fin d ↦ w j * s j * Real.sin (s j * x j))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ j : Fin d, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      w j * (1 - Real.cos (s j * y j))) ((w j * s j * Real.sin (s j * x j)) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := fun j ↦ by
    have hp := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt).const_mul
      (s j) (x := x)
    refine ((hp.cos.const_sub (1 : ℝ)).const_mul (w j)).congr_fderiv ?_; ext v; simp; ring
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin d)))
    (A := fun j (y : EuclideanSpace ℝ (Fin d)) ↦ w j * (1 - Real.cos (s j * y j))) fun j _ ↦ hterm j
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp [sepCosObj])).congr_fderiv
      (by ext v; rw [toDual_eq_innerSL]; simp [PiLp.inner_apply, mul_comm])
private theorem gradient_sepCosObj {d : ℕ} (w s : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (sepCosObj w s) x = WithLp.toLp 2 (fun j : Fin d ↦ w j * s j * Real.sin (s j * x j)) :=
  (hasGradientAt_sepCosObj w s x).gradient
private theorem differentiable_sepCosObj {d : ℕ} (w s : Fin d → ℝ) :
    Differentiable ℝ (sepCosObj w s) := fun x ↦ (hasGradientAt_sepCosObj w s x).differentiableAt
private theorem continuous_gradient_sepCosObj {d : ℕ} (w s : Fin d → ℝ) :
    Continuous (∇ (sepCosObj w s)) := by
  simp_rw [funext (gradient_sepCosObj w s)]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp <| continuous_pi fun j ↦
    continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (EuclideanSpace.proj j).continuous))
private theorem hasLipschitzGrad_sepCosObj {d : ℕ} {w s : Fin d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ j : Fin d, |w j| * (s j) ^ 2 ≤ L) :
    TauCeti.HasLipschitzGrad L (sepCosObj w s) (∇ (sepCosObj w s)) := by
  rw [hasLipschitzGrad_gradient_iff]; refine ⟨hL, differentiable_sepCosObj w s, fun x y ↦ ?_⟩
  have hcoord : ∀ j : Fin d, |(∇ (sepCosObj w s) x - ∇ (sepCosObj w s) y) j| ≤ L * |(x - y) j| :=
    fun j ↦ by
      rw [PiLp.sub_apply, gradient_sepCosObj, gradient_sepCosObj]
      change |w j * s j * Real.sin (s j * x j) - w j * s j * Real.sin (s j * y j)| ≤ L * |x j - y j|
      rw [← mul_sub, abs_mul, abs_mul]
      have hsin : |Real.sin (s j * x j) - Real.sin (s j * y j)| ≤ |s j| * |x j - y j| :=
        (abs_sin_sub_sin_le _ _).trans_eq (by rw [← mul_sub, abs_mul])
      calc |w j| * |s j| * |Real.sin (s j * x j) - Real.sin (s j * y j)|
          ≤ |w j| * |s j| * (|s j| * |x j - y j|) := mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = (|w j| * (s j) ^ 2) * |x j - y j| := by rw [← sq_abs (s j)]; ring
        _ ≤ L * |x j - y j| := mul_le_mul_of_nonneg_right (hbound j) (abs_nonneg _)
  have hsq : ‖∇ (sepCosObj w s) x - ∇ (sepCosObj w s) y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hL (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq
private theorem norm_ofLp_gradient_sepCosObj_le {d : ℕ} {w s : Fin d → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hbound : ∀ j : Fin d, |w j * s j| ≤ G) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(∇ (sepCosObj w s) x).ofLp‖ ≤ G := by
  refine (norm_ofLp_le_iff hG).mpr fun j ↦ ?_; rw [gradient_sepCosObj]
  change |w j * s j * Real.sin (s j * x j)| ≤ G; rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
    (by linarith [hbound j])

/-! ### 1. Intended-Domain Non-Convex Heterogeneous Witness and Joint Non-Vacuity -/

/-- Two-client (`N = 2`), two-dimensional (`d = 2`) smooth non-convex heterogeneous objectives. -/
noncomputable def witnessObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then (1 / 4 : ℝ) * (1 - Real.cos (x 0)) + (1 / 8 : ℝ) * (1 - Real.cos (x 1))
  else (1 / 8 : ℝ) * (1 - Real.cos (x 0)) + (1 / 4 : ℝ) * (1 - Real.cos (x 1))
theorem witnessObj_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : witnessObj i x =
    if i = 0 then (1 / 4 : ℝ) * (1 - Real.cos (x 0)) + (1 / 8 : ℝ) * (1 - Real.cos (x 1))
    else (1 / 8 : ℝ) * (1 - Real.cos (x 0)) + (1 / 4 : ℝ) * (1 - Real.cos (x 1)) := by rfl
@[simp, grind =] theorem witnessObj_zero_client (y : EuclideanSpace ℝ (Fin 2)) :
    witnessObj 0 y =
      (1 / 4 : ℝ) * (1 - Real.cos (y 0)) + (1 / 8 : ℝ) * (1 - Real.cos (y 1)) := by rfl
@[simp, grind =] theorem witnessObj_one_client (y : EuclideanSpace ℝ (Fin 2)) :
    witnessObj 1 y =
      (1 / 8 : ℝ) * (1 - Real.cos (y 0)) + (1 / 4 : ℝ) * (1 - Real.cos (y 1)) := by rfl
private noncomputable def witnessWeight (i : Fin 2) : Fin 2 → ℝ :=
  if i = 0 then ![(1 / 4 : ℝ), (1 / 8 : ℝ)] else ![(1 / 8 : ℝ), (1 / 4 : ℝ)]
private theorem witnessObj_eq_sepCosObj (i : Fin 2) :
    witnessObj i = sepCosObj (witnessWeight i) (fun _ ↦ 1) := by
  ext x; fin_cases i <;> simp [witnessObj, sepCosObj, witnessWeight, Fin.sum_univ_two]
/-- Client heterogeneity of `witnessObj`: the two local objectives do not coincide. -/
theorem witnessObj_heterogeneous : ∃ x, witnessObj 0 x ≠ witnessObj 1 x :=
  ⟨WithLp.toLp 2 ![Real.pi, 0], by simp [witnessObj, Real.cos_pi]⟩
/-- Non-negativity `0 ≤ globalObj witnessObj x` of the witness global objective (`f_star = 0`). -/
theorem witnessObj_globalObj_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ globalObj witnessObj x := by
  rw [globalObj_def, Fin.sum_univ_two, witnessObj_eq_sepCosObj 0, witnessObj_eq_sepCosObj 1]
  have h0 := sepCosObj_nonneg (w := witnessWeight 0) (s := fun _ ↦ 1)
    (fun j ↦ by fin_cases j <;> simp [witnessWeight]) x
  have h1 := sepCosObj_nonneg (w := witnessWeight 1) (s := fun _ ↦ 1)
    (fun j ↦ by fin_cases j <;> simp [witnessWeight]) x; linarith
/-- Global minimum `globalObj witnessObj 0 = 0` attained at the origin. -/
@[simp] theorem witnessObj_globalObj_zero : globalObj witnessObj 0 = 0 := by
  simp [globalObj_def, witnessObj]
/-- Genuine non-convexity of `globalObj witnessObj` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_convexOn_globalObj_witnessObj : ¬ ConvexOn ℝ Set.univ (globalObj witnessObj) := by
  intro hconv; let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.pi, 0]
  have hmid := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hxy : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • y =
      WithLp.toLp 2 ![Real.pi, 0] := by ext j; fin_cases j <;> simp [y]
  have hgy : globalObj witnessObj y = 0 := by simp [globalObj_def, witnessObj, y, Real.cos_two_pi]
  have hgmid : globalObj witnessObj (WithLp.toLp 2 ![Real.pi, 0]) = 3 / 8 := by
    simp [globalObj_def, witnessObj, Real.cos_pi]; norm_num
  rw [hxy, witnessObj_globalObj_zero, hgy, hgmid] at hmid; norm_num at hmid
/-- Smoothness (`L = 1 / 4`) of each client objective in `witnessObj`. -/
theorem hasLipschitzGrad_witnessObj (i : Fin 2) :
    TauCeti.HasLipschitzGrad (1 / 4) (witnessObj i) (∇ (witnessObj i)) := by
  rw [witnessObj_eq_sepCosObj i]; refine hasLipschitzGrad_sepCosObj (by norm_num) fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [witnessWeight] <;> norm_num
/-- Uniform `L^∞` bound `‖(∇ (witnessObj i) x).ofLp‖ ≤ 1 / 4` on local true gradients. -/
theorem norm_ofLp_gradient_witnessObj_le (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(∇ (witnessObj i) x).ofLp‖ ≤ 1 / 4 := by
  rw [witnessObj_eq_sepCosObj i]
  refine norm_ofLp_gradient_sepCosObj_le (by norm_num) (fun j ↦ ?_) x
  fin_cases i <;> fin_cases j <;> simp [witnessWeight] <;> norm_num
/-- Uniform Bernoulli probability distribution on `Bool` for client `i : Fin 2`. -/
noncomputable def witnessDist (_i : Fin 2) : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
theorem witnessDist_def (i : Fin 2) : witnessDist i =
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl
instance instIsProbabilityMeasureWitnessDist (i : Fin 2) : IsProbabilityMeasure (witnessDist i) :=
  ⟨by simp only [witnessDist, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
private theorem integral_witnessDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (i : Fin 2) (h : Bool → E) :
    (∫ b, h b ∂(witnessDist i)) = (1 / 2 : ℝ) • h true + (1 / 2 : ℝ) • h false := by
  have ht : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (Integrable.of_finite (μ := Measure.dirac true)).smul_measure (by norm_num)
  have hf : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by norm_num)
  rw [witnessDist, integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num]
/-- Unbiased positive-variance stochastic gradient oracle on `Bool` adding `± 1 / 8` noise. -/
noncomputable def witnessGradSample (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  ∇ (witnessObj i) x + constVec 2 (if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
theorem witnessGradSample_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    witnessGradSample i x b =
      ∇ (witnessObj i) x + constVec 2 (if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ)) := by rfl
/-- Joint Borel measurability of `Function.uncurry (witnessGradSample i)` for each client `i`. -/
theorem measurable_witnessGradSample (i : Fin 2) :
    Measurable (Function.uncurry (witnessGradSample i)) := by
  have hg : Measurable (∇ (witnessObj i)) := by
    rw [witnessObj_eq_sepCosObj i]; exact (continuous_gradient_sepCosObj _ _).measurable
  exact (hg.comp measurable_fst).add
    ((measurable_of_countable (fun b : Bool ↦
      constVec 2 (if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ)))).comp measurable_snd)
/-- Unbiasedness of `witnessGradSample` with respect to `witnessDist`. -/
theorem integral_witnessGradSample (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ b, witnessGradSample i x b ∂(witnessDist i)) = ∇ (witnessObj i) x := by
  rw [integral_witnessDist]; ext j; simp [witnessGradSample]; ring
/-- Exact positive variance `1 / 32` of `witnessGradSample` under `witnessDist`. -/
theorem variance_witnessGradSample_eq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ b, ‖witnessGradSample i x b - ∇ (witnessObj i) x‖ ^ 2 ∂(witnessDist i)) = 1 / 32 := by
  have hnorm : ∀ b : Bool, ‖witnessGradSample i x b - ∇ (witnessObj i) x‖ ^ 2 = 1 / 32 := fun b ↦ by
    rw [witnessGradSample, add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    cases b <;> simp [constVec_apply] <;> norm_num
  simp_rw [hnorm]; rw [integral_witnessDist]; norm_num
/-- Variance bound `≤ (1 / 4) ^ 2` (`σ = 1 / 4`) and strict non-determinism (`≠ 0`). -/
theorem variance_witnessGradSample_le_and_ne_zero (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (∫ b, ‖witnessGradSample i x b - ∇ (witnessObj i) x‖ ^ 2 ∂(witnessDist i)) ≤ (1 / 4 : ℝ) ^ 2 ∧
      (∫ b, ‖witnessGradSample i x b - ∇ (witnessObj i) x‖ ^ 2 ∂(witnessDist i)) ≠ 0 := by
  rw [variance_witnessGradSample_eq]; constructor <;> norm_num
/-- Uniform `L^∞` bound `‖(witnessGradSample i x b).ofLp‖ ≤ 1 / 2` (`G_inf = 1 / 2`). -/
theorem norm_ofLp_witnessGradSample_le (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    ‖(witnessGradSample i x b).ofLp‖ ≤ 1 / 2 := by
  refine (norm_ofLp_le_iff (by norm_num)).mpr fun j ↦ ?_
  have hg := (norm_ofLp_le_iff (by norm_num)).mp (norm_ofLp_gradient_witnessObj_le i x) j
  rw [witnessGradSample, PiLp.add_apply, constVec_apply]
  have hn : |(if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ))| = 1 / 8 := by cases b <;> norm_num
  linarith [abs_add_le (∇ (witnessObj i) x j) (if b then (1 / 8 : ℝ) else -(1 / 8 : ℝ))]
/-- Infinite-product sample space `(ℕ × ℕ × Fin 2) → Bool` for closed-loop stochastic rollouts. -/
abbrev witnessProbSpace : Type := (ℕ × ℕ × Fin 2) → Bool
/-- Infinite-product probability measure on `witnessProbSpace` with marginals `witnessDist`. -/
noncomputable def witnessMeasure : Measure witnessProbSpace :=
  Measure.infinitePi (fun p : ℕ × ℕ × Fin 2 ↦ witnessDist p.2.2)
theorem witnessMeasure_def :
    witnessMeasure = Measure.infinitePi (fun p : ℕ × ℕ × Fin 2 ↦ witnessDist p.2.2) := by rfl
instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure]; infer_instance
/-- Coordinate sample stream `ω (t, k, i)` on `witnessProbSpace`. -/
def witnessStream (ω : witnessProbSpace) (t k : ℕ) (i : Fin 2) : Bool := ω (t, k, i)
theorem witnessStream_def (ω : witnessProbSpace) (t k : ℕ) (i : Fin 2) :
    witnessStream ω t k i = ω (t, k, i) := by rfl
@[simp, grind =] theorem witnessStream_apply (ω : witnessProbSpace) (t k : ℕ) (i : Fin 2) :
    witnessStream ω t k i = ω (t, k, i) := by rfl
/-- Measurability of each sample coordinate `ω ↦ witnessStream ω t k i`. -/
theorem measurable_witnessStream (t k : ℕ) (i : Fin 2) :
    Measurable (fun ω : witnessProbSpace ↦ witnessStream ω t k i) := measurable_pi_apply (t, k, i)
/-- Mutual independence of all sample coordinates `(t, k, i)` under `witnessMeasure`. -/
theorem iIndepFun_witnessStream : ProbabilityTheory.iIndepFun
    (fun (p : ℕ × ℕ × Fin 2) (ω : witnessProbSpace) ↦ witnessStream ω p.1 p.2.1 p.2.2)
    witnessMeasure :=
  ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
/-- Marginal distribution `witnessMeasure.map (fun ω ↦ witnessStream ω t k i) = witnessDist i`. -/
theorem map_witnessStream (t k : ℕ) (i : Fin 2) :
    witnessMeasure.map (fun ω ↦ witnessStream ω t k i) = witnessDist i :=
  Measure.infinitePi_map_eval (fun p : ℕ × ℕ × Fin 2 ↦ witnessDist p.2.2) (t, k, i)
/-- Concrete monotone logarithmic adaptive local-step schedule `max 1 ⌈log t⌉₊`. -/
noncomputable def witnessLogSchedule (t : ℕ) : ℕ := max 1 ⌈Real.log (t : ℝ)⌉₊
theorem witnessLogSchedule_def (t : ℕ) : witnessLogSchedule t = max 1 ⌈Real.log (t : ℝ)⌉₊ := by rfl
/-- Strict positivity `0 < witnessLogSchedule t` at every communication round `t`. -/
theorem witnessLogSchedule_pos (t : ℕ) : 0 < witnessLogSchedule t :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
/-- Monotonicity of `witnessLogSchedule`. -/
theorem monotone_witnessLogSchedule : Monotone witnessLogSchedule := by
  intro a b hab; rw [witnessLogSchedule, witnessLogSchedule]
  refine max_le_max le_rfl (Nat.ceil_mono ?_)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb; · simp
    · exact Real.log_nonneg (by exact_mod_cast hb)
  · exact Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)
/-- Pointwise dominance `Real.log (t : ℝ) ≤ witnessLogSchedule t` for every `t ≥ 1`. -/
theorem log_le_witnessLogSchedule {t : ℕ} (_ht : 1 ≤ t) :
    Real.log (t : ℝ) ≤ (witnessLogSchedule t : ℝ) :=
  (Nat.le_ceil (Real.log (t : ℝ))).trans (Nat.cast_le.mpr (le_max_right 1 _))
/-- Asymptotic growth `witnessLogSchedule t = O(log t)` as `t → ∞`. -/
theorem witnessLogSchedule_isBigO_log :
    (fun t : ℕ ↦ (witnessLogSchedule t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine isBigO_iff.mpr ⟨2 / Real.log (2 : ℝ) + 1, eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩⟩
  have hlogt_ge : Real.log (2 : ℝ) ≤ Real.log (t : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ht)
  have hlogt_pos : 0 < Real.log (t : ℝ) := hlog2.trans_le hlogt_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogt_pos.le, witnessLogSchedule]
  have hceil_lt := (Nat.ceil_lt_add_one hlogt_pos.le).le
  have hmax_le : ((max 1 ⌈Real.log (t : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 + Real.log (t : ℝ) := by
    rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
  linarith [
    (by field_simp [hlog2.ne'] : (2 : ℝ) = (2 / Real.log (2 : ℝ)) * Real.log (2 : ℝ)).trans_le
      (mul_le_mul_of_nonneg_left hlogt_ge (by positivity))]
/-- Joint non-vacuity certificate verifying that all standing and convergence hypotheses hold
simultaneously on the multi-client, multi-dimensional, smooth non-convex heterogeneous witness. -/
theorem witness_joint_assumptions_satisfied :
    ¬ ConvexOn ℝ Set.univ (globalObj witnessObj) ∧ (∃ x, witnessObj 0 x ≠ witnessObj 1 x) ∧
    (∀ x, 0 ≤ globalObj witnessObj x) ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad (1 / 4) (witnessObj i) (∇ (witnessObj i))) ∧
    IsProbabilityMeasure witnessMeasure ∧ (∀ i : Fin 2, IsProbabilityMeasure (witnessDist i)) ∧
    (∀ i : Fin 2, Measurable (Function.uncurry (witnessGradSample i))) ∧
    (∀ i x, (∫ b, witnessGradSample i x b ∂(witnessDist i)) = ∇ (witnessObj i) x) ∧
    (∀ i x,
      (∫ b, ‖witnessGradSample i x b - ∇ (witnessObj i) x‖ ^ 2 ∂(witnessDist i)) ≤ (1 / 4 : ℝ) ^ 2 ∧
      (∫ b, ‖witnessGradSample i x b - ∇ (witnessObj i) x‖ ^ 2 ∂(witnessDist i)) ≠ 0) ∧
    (∀ i x b, ‖(witnessGradSample i x b).ofLp‖ ≤ (1 / 2 : ℝ)) ∧
    ((0 : ℝ) < 1 / 4 ∧ (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 20 ∧ (3 / 20 : ℝ) ≤ 3 * (1 / 4) / (20 * (1 / 4))) ∧
    (∀ t k i, Measurable (fun ω : witnessProbSpace ↦ witnessStream ω t k i)) ∧
    ProbabilityTheory.iIndepFun (fun (p : ℕ × ℕ × Fin 2) (ω : witnessProbSpace) ↦
      witnessStream ω p.1 p.2.1 p.2.2) witnessMeasure ∧
    (∀ t k i, witnessMeasure.map (fun ω ↦ witnessStream ω t k i) = witnessDist i) ∧
    (∀ t, 0 < witnessLogSchedule t) ∧ Monotone witnessLogSchedule ∧
    (∀ t : ℕ, 1 ≤ t → Real.log (t : ℝ) ≤ (witnessLogSchedule t : ℝ)) ∧
    ((fun t : ℕ ↦ (witnessLogSchedule t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ))) :=
  ⟨not_convexOn_globalObj_witnessObj, witnessObj_heterogeneous, witnessObj_globalObj_nonneg,
    hasLipschitzGrad_witnessObj, inferInstance, fun _ ↦ inferInstance,
    measurable_witnessGradSample, integral_witnessGradSample,
    variance_witnessGradSample_le_and_ne_zero, norm_ofLp_witnessGradSample_le, by norm_num,
    measurable_witnessStream, iIndepFun_witnessStream, map_witnessStream, witnessLogSchedule_pos,
    monotone_witnessLogSchedule, fun _ ht ↦ log_le_witnessLogSchedule ht,
    witnessLogSchedule_isBigO_log⟩

/-! ### 2. Compiling Counterexamples on Genuine Smooth Non-Convex Carriers -/

/-- Parametric smooth non-convex client objective `c ^ 2 * (1 - cos (x 0 / c))` on `Fin 1 → ℝ`. -/
noncomputable def scaledCosObj (c : ℝ) (_i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  c ^ 2 * (1 - Real.cos (x 0 / c))
theorem scaledCosObj_def (c : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    scaledCosObj c i x = c ^ 2 * (1 - Real.cos (x 0 / c)) := by rfl
private theorem scaledCosObj_eq_sepCosObj (c : ℝ) (i : Fin 2) :
    scaledCosObj c i = sepCosObj (fun _ : Fin 1 ↦ c ^ 2) (fun _ : Fin 1 ↦ 1 / c) := by
  ext x; simp [scaledCosObj, sepCosObj, div_eq_inv_mul]
/-- Non-negativity `0 ≤ globalObj (scaledCosObj c) x` (`f_star = 0`) for any scale `c : ℝ`. -/
theorem scaledCosObj_globalObj_nonneg (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ globalObj (scaledCosObj c) x := by
  rw [globalObj_def, Fin.sum_univ_two, scaledCosObj_eq_sepCosObj c 0, scaledCosObj_eq_sepCosObj c 1]
  have h := sepCosObj_nonneg (w := fun _ : Fin 1 ↦ c ^ 2) (s := fun _ : Fin 1 ↦ 1 / c)
    (fun _ ↦ sq_nonneg c) x; linarith
/-- Exact gradient `∇ (scaledCosObj c i) x = constVec 1 (c * sin (x 0 / c))` for `0 < c`. -/
theorem gradient_scaledCosObj {c : ℝ} (hc : 0 < c) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (scaledCosObj c i) x = constVec 1 (c * Real.sin (x 0 / c)) := by
  rw [scaledCosObj_eq_sepCosObj c i, gradient_sepCosObj]; ext j; rw [constVec_apply]
  change c ^ 2 * (1 / c) * Real.sin (1 / c * x j) = c * Real.sin (x 0 / c)
  rw [Subsingleton.elim j 0]; field_simp [hc.ne']
/-- `1`-Lipschitz gradient property of `scaledCosObj c i` for every `0 < c`. -/
theorem hasLipschitzGrad_scaledCosObj {c : ℝ} (hc : 0 < c) (i : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (scaledCosObj c i) (∇ (scaledCosObj c i)) := by
  rw [scaledCosObj_eq_sepCosObj c i]; refine hasLipschitzGrad_sepCosObj zero_le_one fun _ ↦ ?_
  rw [abs_of_nonneg (sq_nonneg c)]; exact (by field_simp [hc.ne'] : c ^ 2 * (1 / c) ^ 2 = 1).le
/-- Uniform `L^∞` gradient bound `‖(∇ (scaledCosObj c i) x).ofLp‖ ≤ c` for `0 < c`. -/
theorem norm_ofLp_gradient_scaledCosObj_le {c : ℝ} (hc : 0 < c) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 1)) : ‖(∇ (scaledCosObj c i) x).ofLp‖ ≤ c := by
  rw [scaledCosObj_eq_sepCosObj c i]; refine norm_ofLp_gradient_sepCosObj_le hc.le (fun _ ↦ ?_) x
  rw [show c ^ 2 * (1 / c) = c by field_simp [hc.ne'], abs_of_pos hc]
private theorem norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (abs_nonneg (x 0)), hsq]
private theorem gradient_globalObj_const_fin2 {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : Differentiable ℝ h) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (globalObj (fun _ : Fin 2 ↦ h)) x = ∇ h x := by
  rw [gradient_globalObj (fun _ ↦ hdiff) x, Fin.sum_univ_two]; ext j
  simp [PiLp.smul_apply, smul_eq_mul]; ring
private theorem avg_grad_sq_scaledCosObj_ge {mom : MomentumStrategy} {c α β₁ β₂ M δ : ℝ} {T : ℕ}
    {g : ℕ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)} (hc : 0 < c) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hT : 0 < T) (hδ : δ ≤ c) (hm_bd : ∀ s : ℕ, 1 ≤ s → s ≤ T - 1 → ∀ i : Fin 2,
      |flatM mom .average (constVec 1 (Real.pi / 2 * c)) α β₁ β₂ c (fun _ ↦ 1) g s i 0| ≤ M)
    (hTM : ((T - 1 : ℕ) : ℝ) * (α * (M / c)) ≤ δ) :
    (c - δ) ^ 2 ≤ (1 / ((1 : ℝ) * (T : ℝ))) * ∑ r ∈ Finset.Icc 1 (1 * T),
      ‖∇ (globalObj (scaledCosObj c))
        (flatXBar mom .average (constVec 1 (Real.pi / 2 * c)) α β₁ β₂ c (fun _ ↦ 1) g r)‖ ^ 2 := by
  set x0 : EuclideanSpace ℝ (Fin 1) := constVec 1 (Real.pi / 2 * c)
  let xB := flatXBar mom .average x0 α β₁ β₂ c (fun _ ↦ 1) g
  set B : ℝ := α * (M / c); have hB : 0 ≤ B := by positivity
  have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ T - 1 → |xB (s + 1) 0 - xB s 0| ≤ B := fun s hs1 hsT ↦ by
    change |flatXBar mom .average x0 α β₁ β₂ c (fun _ ↦ 1) g (s + 1) 0 -
      flatXBar mom .average x0 α β₁ β₂ c (fun _ ↦ 1) g s 0| ≤ B
    rw [← PiLp.sub_apply,
      flatXBar_add_one_sub (K := fun _ ↦ 1) (by decide : 0 < 2) (fun _ ↦ zero_lt_one) s]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, PiLp.add_apply, hadamard_apply]
    have hprod : ∀ i : Fin 2, |flatM mom .average x0 α β₁ β₂ c (fun _ ↦ 1) g s i 0 *
        flatTheta mom .average x0 α β₁ β₂ c (fun _ ↦ 1) g s i 0| ≤ M / c := fun i ↦ by
      have hth := flatTheta_nonneg_and_le (mom := mom) (sync := .average) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (K := fun _ ↦ 1) (g := g) (by decide : 0 < 2) hc s i 0
      rw [abs_mul, abs_of_nonneg hth.1]
      exact (mul_le_mul (hm_bd s hs1 hsT i) hth.2 hth.1 hM).trans_eq (div_eq_mul_one_div M c).symm
    rw [Nat.cast_ofNat, abs_mul, abs_neg, abs_mul, abs_of_nonneg hα,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum := (abs_add_le _ _).trans (add_le_add (hprod 0) (hprod 1))
    exact mul_le_mul_of_nonneg_left (by linarith) hα
  have hind : ∀ n : ℕ, n ≤ T - 1 → |xB (n + 1) 0 - x0 0| ≤ (n : ℝ) * B := by
    intro n hn; induction n with
    | zero =>
      change |flatXBar _ _ _ _ _ _ _ _ _ (0 + 1) 0 - x0 0| ≤ _
      rw [zero_add, flatXBar_one (K := fun _ ↦ 1) (by decide : 0 < 2) zero_lt_one, sub_self,
        abs_zero, Nat.cast_zero, zero_mul]
    | succ m ihm =>
      have hm1 := ihm (by omega); have hs := hstep (m + 1) (by omega) hn
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [abs_sub_le (xB (m + 2) 0) (xB (m + 1) 0) (x0 0)]
  have hgrad_x0 : ‖∇ (globalObj (scaledCosObj c)) x0‖ = c := by
    have hdiff := (hasLipschitzGrad_gradient_iff.mp (hasLipschitzGrad_scaledCosObj hc 0)).2.1
    change ‖∇ (globalObj (fun _ : Fin 2 ↦ scaledCosObj c 0)) x0‖ = c
    rw [gradient_globalObj_const_fin2 hdiff x0, gradient_scaledCosObj hc 0 x0, norm_fin1,
      constVec_apply, constVec_apply, mul_div_cancel_right₀ _ hc.ne', Real.sin_pi_div_two,
      mul_one, abs_of_pos hc]
  have hglob_lip := hasLipschitzGrad_globalObj (by decide : 0 < 2)
    (fun i : Fin 2 ↦ hasLipschitzGrad_scaledCosObj hc i)
  have hpt : ∀ r ∈ Finset.Icc 1 (1 * T),
      (c - δ) ^ 2 ≤ ‖∇ (globalObj (scaledCosObj c)) (xB r)‖ ^ 2 := fun r hr ↦ by
    rw [Finset.mem_Icc, one_mul] at hr
    have hr_le : ((r - 1 : ℕ) : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hdr : ‖xB r - x0‖ ≤ δ := by
      rw [norm_fin1, PiLp.sub_apply]; have h1 := hind (r - 1) (by omega)
      rw [Nat.sub_add_cancel hr.1] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right hr_le hB).trans hTM)
    have hlip := hglob_lip.lipschitz x0 (xB r); rw [one_mul, norm_sub_rev x0] at hlip
    have hrev := norm_sub_norm_le
      (∇ (globalObj (scaledCosObj c)) x0) (∇ (globalObj (scaledCosObj c)) (xB r))
    exact pow_le_pow_left₀ (sub_nonneg.mpr hδ) (by linarith) 2
  have hsum := Finset.sum_le_sum hpt; have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcard : ((Finset.Icc 1 (1 * T)).card : ℝ) = (T : ℝ) := by
    rw [one_mul, Nat.card_Icc, show T + 1 - 1 = T by omega]
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hfac : (0 : ℝ) ≤ 1 / ((1 : ℝ) * (T : ℝ)) := by positivity
  exact (by field_simp [hTpos.ne'] : (c - δ) ^ 2 = (1 / ((1 : ℝ) * (T : ℝ))) *
    ((T : ℝ) * (c - δ) ^ 2)).trans_le (mul_le_mul_of_nonneg_left hsum hfac)

/-! #### Counterexample E1: Omission of `ε ≤ G_inf` -/

/-- Literal `Φ` residual expression as printed in the fixed-interval convergence bound. -/
@[expose] noncomputable def printedFixedIntervalPhi (N K T d : ℕ) (L G_inf ε σ β₁ α : ℝ) : ℝ :=
  2 * G_inf * ((((2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ)) / ((1 - β₁) ^ 2 * ε ^ 4) +
    ((K : ℝ) ^ 2 * L ^ 2 * G_inf ^ 2 / ε ^ 4) *
      (1 + 4 * (K : ℝ) ^ 2 * (1 - β₁) ^ 2 * (d : ℝ))) * α ^ 2)
    + (((2 - β₁) * G_inf ^ 2 * (K : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3) +
      3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) * G_inf ^ 2 / (2 * ε ^ 3 * (1 - β₁))) * (1 / (T : ℝ)))
    + (((5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2) / (8 * ε ^ 6 * (1 - β₁) ^ 2) *
      (2 * β₁ ^ 2 + (1 - β₁) ^ 2) + (5 * L * (K : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 *
        (G_inf ^ 2 - ε ^ 2) ^ 2) / (2 * ε ^ 6)) * (α * (N : ℝ) / (T : ℝ)))
    + (5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) * (α / (N : ℝ)))
/-- Without `ε ≤ G_inf`, a genuine smooth non-convex federated instance (`N = 2, d = 1, K = 1,
T = 1, L = 1 / 10, G_inf = 1 / 10, ε = 1, σ = 0, β₁ = 1 / 2, β₂ = 1 / 2, α = 1 / 10`) satisfies
all standing hypotheses while violating `vHat ≤ G_inf ^ 2`, `1 / G_inf ≤ θ`, both
`(G_inf ^ 2 - ε ^ 2)` variation bounds, and the literal fixed-interval bound. -/
theorem counterexample_eps_gt_G_inf_bounds_and_phi :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 10 : ℝ) * (1 - Real.cos (x 0))
    let x0 : EuclideanSpace ℝ (Fin 1) := constVec 1 (1 / 100)
    let g := realizedGrad .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1 (fun _ ↦ 1)
      (fun i x (_ : Unit) ↦ ∇ (f i) x) (fun _ _ _ ↦ ())
    (∀ x, 0 ≤ globalObj f x) ∧ (∀ i : Fin 2, TauCeti.HasLipschitzGrad (1 / 10) (f i) (∇ (f i))) ∧
    IsProbabilityMeasure (Measure.dirac ()) ∧
    (∀ i : Fin 2, Measurable (Function.uncurry (fun x (_ : Unit) ↦ ∇ (f i) x))) ∧
    (∀ i x, (∫ _s : Unit, ∇ (f i) x ∂(Measure.dirac ())) = ∇ (f i) x ∧
      (∫ _s : Unit, ‖∇ (f i) x - ∇ (f i) x‖ ^ 2 ∂(Measure.dirac ())) ≤ (0 : ℝ) ^ 2 ∧
      ‖(∇ (f i) x).ofLp‖ ≤ (1 / 10 : ℝ)) ∧
    ((0 : ℝ) < 1 / 10 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (1 / 10 : ℝ) ≤ 3 * 1 / (20 * (1 / 10))) ∧
    (1 / 10 : ℝ) ^ 2 <
      flatVHat .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1 (fun _ ↦ 1) g 1 0 0 ∧
    flatTheta .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1 (fun _ ↦ 1) g 1 0 0 <
      1 / (1 / 10 : ℝ) ∧
    2 * ((2 : ℝ) - 1) * 1 * 1 * ((1 / 10 : ℝ) ^ 2 - 1 ^ 2) < ∑ r ∈ Finset.Icc 1 1, ∑ i : Fin 2,
      ‖WithLp.toLp 1 (flatVHat .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1 (fun _ ↦ 1) g r i
        - flatVHatBar .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1 (fun _ ↦ 1) g r).ofLp‖ ∧
    (3 * (2 : ℝ) - 2) * 1 * ((1 / 10 : ℝ) ^ 2 - 1 ^ 2) < ∑ r ∈ Finset.Icc 1 1, ∑ i : Fin 2,
      ‖WithLp.toLp 1 (flatVHat .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1 (fun _ ↦ 1) g r i
        - flatVHat .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1 (fun _ ↦ 1)
          g (r - 1) i).ofLp‖ ∧
    (2 * (1 / 10 : ℝ) * (globalObj f (flatZ .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1
        (fun _ ↦ 1) g 1) - 0) / ((1 / 10 : ℝ) * 1 * 1) +
      printedFixedIntervalPhi 2 1 1 1 (1 / 10) (1 / 10) 1 0 (1 / 2) (1 / 10) < 0 ∧
    0 < (1 / ((1 : ℝ) * 1)) * ∑ r ∈ Finset.Icc 1 1, ‖∇ (globalObj f)
      (flatXBar .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1 (fun _ ↦ 1) g r)‖ ^ 2) := by
  intro f x0 g
  have hf_sep : ∀ i : Fin 2, f i = sepCosObj (fun _ : Fin 1 ↦ (1 / 10 : ℝ)) (fun _ ↦ 1) :=
    fun _ ↦ by ext x; simp [f, sepCosObj]
  have hf_nn : ∀ x, 0 ≤ globalObj f x := fun x ↦ by
    rw [globalObj_def, Fin.sum_univ_two]; dsimp only [f]; linarith [Real.cos_le_one (x 0)]
  have hvhat_ge : 1 ^ 2 ≤ flatVHat .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1
      (fun _ ↦ 1) g 1 0 0 := eps_sq_le_flatVHat (by decide) 1 0 0
  have htheta_le : flatTheta .syncAverage .average x0 (1 / 10) (1 / 2) (1 / 2) 1
      (fun _ ↦ 1) g 1 0 0 ≤ 1 / 1 := (flatTheta_nonneg_and_le (by decide) zero_lt_one 1 0 0).2
  have hfx0_le : globalObj f x0 ≤ 1 / 200000 := by
    rw [globalObj_def, Fin.sum_univ_two]; dsimp only [f]
    have hcos := one_sub_cos_le_half_sq (x0 0); rw [constVec_apply] at hcos ⊢; linarith
  have hgrad_pos : 0 < ‖∇ (globalObj f) x0‖ ^ 2 := by
    have hg_eq : globalObj f = globalObj (fun _ : Fin 2 ↦
        sepCosObj (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ 1)) := by
      ext y; simp [globalObj_def, f, sepCosObj]
    rw [hg_eq, gradient_globalObj_const_fin2 (differentiable_sepCosObj _ _) x0, gradient_sepCosObj,
      norm_fin1, sq_abs]; change 0 < ((1 / 10 : ℝ) * 1 * Real.sin (1 * x0 0)) ^ 2
    rw [one_mul, mul_one, constVec_apply]
    have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 100)
      (by linarith [Real.two_le_pi])
    positivity
  have hsum_nn : ∀ h : ℕ → Fin 2 → ℝ, (∀ r i, 0 ≤ h r i) →
      0 ≤ ∑ r ∈ Finset.Icc 1 1, ∑ i : Fin 2, h r i :=
    fun _ hh ↦ Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ hh r i
  refine ⟨hf_nn, fun i ↦ by
      rw [hf_sep i]; exact hasLipschitzGrad_sepCosObj (by norm_num) fun _ ↦ by norm_num,
    inferInstance, fun i ↦ by
      rw [hf_sep i]; exact (continuous_gradient_sepCosObj _ _).measurable.comp measurable_fst,
    fun i x ↦ ⟨by simp, by simp, by
      rw [hf_sep i]; exact norm_ofLp_gradient_sepCosObj_le (by norm_num) (fun _ ↦ by norm_num) x⟩,
    by norm_num, by linarith, by linarith,
    lt_of_lt_of_le (by norm_num) (hsum_nn _ fun _ _ ↦ norm_nonneg _),
    lt_of_lt_of_le (by norm_num) (hsum_nn _ fun _ _ ↦ norm_nonneg _),
    ?_, ?_⟩
  · rw [flatZ_one (K := fun _ ↦ 1) (by decide) zero_lt_one]
    dsimp only [printedFixedIntervalPhi]; norm_num at hfx0_le ⊢; linarith
  · simp only [Finset.Icc_self, Finset.sum_singleton, mul_one, div_one, one_mul]
    rwa [flatXBar_one (K := fun _ ↦ 1) (by decide) zero_lt_one]

/-! #### Counterexample E2: Printed `ε ^ 4` Denominator Exponent under `0 < ε ≤ G_inf` -/

private theorem abs_roundState_m_sync_k1_le {c β₁ : ℝ} (x0 : EuclideanSpace ℝ (Fin 1))
    (α β₂ ε : ℝ) {g : ℕ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    (hg : IsBoundedTrajectoryGrad g c) (t : ℕ) :
    |(roundState .syncAverage .average x0 α β₁ β₂ ε (fun _ ↦ 1) g t).m 0| ≤
      (t : ℝ) * (1 - β₁) * c := by
  induction t with | zero => simp | succ t ih =>
    rw [roundState_succ, serverUpdate_m]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, localRollout_succ,
      localRollout_zero, localStep_m, initLocalState_m, PiLp.add_apply, Nat.cast_add, Nat.cast_one]
    set rm := (roundState .syncAverage .average x0 α β₁ β₂ ε (fun _ ↦ 1) g t).m 0
    have hcl : ∀ i : Fin 2,
        |β₁ * rm + (1 - β₁) * g t 1 i 0| ≤ ((t : ℝ) + 1) * (1 - β₁) * c := fun i ↦ by
      have h1 := abs_add_le (β₁ * rm) ((1 - β₁) * g t 1 i 0)
      rw [abs_mul, abs_mul, abs_of_nonneg hβ₁0, abs_of_nonneg (sub_nonneg.mpr hβ₁1)] at h1
      linarith [mul_le_mul hβ₁1 ih (abs_nonneg _) zero_le_one,
        mul_le_mul_of_nonneg_left (hg.abs_apply_le t 1 i 0) (sub_nonneg.mpr hβ₁1)]
    have hsum := (abs_add_le _ _).trans (add_le_add (hcl 0) (hcl 1))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℕ))]; nlinarith
/-- Even when `0 < ε ≤ G_inf` holds (`ε = G_inf = 10 ^ 9`), the smooth non-convex federated
problem `scaledCosObj (10 ^ 9)` (`N = 2, d = 1, K = 1, T = 15, L = 1, σ = 0, β₁ = 999 / 1000,
β₂ = 1 / 2, α = 3 * c / 20`) satisfies every standing assumption of the fixed-interval bound
while strictly violating its literal printed formula containing `ε ^ 4` in the `α ^ 2` term. -/
theorem counterexample_theorem1_printed_eps4_exponent :
    let c : ℝ := (10 : ℝ) ^ 9; let x0 : EuclideanSpace ℝ (Fin 1) := constVec 1 (Real.pi / 2 * c)
    let α : ℝ := 3 * c / 20
    let g := realizedGrad .syncAverage .average x0 α (999 / 1000) (1 / 2) c (fun _ ↦ 1)
      (fun i x (_ : Unit) ↦ ∇ (scaledCosObj c i) x) (fun _ _ _ ↦ ())
    (∀ x, 0 ≤ globalObj (scaledCosObj c) x) ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (scaledCosObj c i) (∇ (scaledCosObj c i))) ∧
    IsProbabilityMeasure (Measure.dirac ()) ∧
    (∀ i : Fin 2, Measurable (Function.uncurry (fun x (_ : Unit) ↦ ∇ (scaledCosObj c i) x))) ∧
    (∀ i x, (∫ _s : Unit, ∇ (scaledCosObj c i) x ∂(Measure.dirac ())) = ∇ (scaledCosObj c i) x ∧
      (∫ _s : Unit, ‖∇ (scaledCosObj c i) x - ∇ (scaledCosObj c i) x‖ ^ 2
        ∂(Measure.dirac ())) ≤ (0 : ℝ) ^ 2 ∧ ‖(∇ (scaledCosObj c i) x).ofLp‖ ≤ c) ∧
    ((0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ 0 < c ∧ c ≤ c ∧ (0 : ℝ) < 999 / 1000 ∧ (999 / 1000 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < α ∧ α ≤ 3 * c / (20 * 1)) ∧
    2 * c * (globalObj (scaledCosObj c) (flatZ .syncAverage .average x0 α (999 / 1000) (1 / 2) c
        (fun _ ↦ 1) g 1) - 0) / (α * 1 * 15) +
      printedFixedIntervalPhi 2 1 15 1 1 c c 0 (999 / 1000) α <
      (1 / ((1 : ℝ) * (15 : ℕ))) * ∑ r ∈ Finset.Icc 1 (1 * 15), ‖∇ (globalObj (scaledCosObj c))
        (flatXBar .syncAverage .average x0 α (999 / 1000) (1 / 2) c (fun _ ↦ 1) g r)‖ ^ 2 := by
  intro c x0 α g; have hc : 0 < c := by dsimp only [c]; norm_num
  have hg_bd : IsBoundedTrajectoryGrad g c := isBoundedTrajectoryGrad_realizedGrad
    (fun i x _ ↦ norm_ofLp_gradient_scaledCosObj_le hc i x) _
  have hm_bd : ∀ s : ℕ, 1 ≤ s → s ≤ 15 - 1 → ∀ i : Fin 2,
      |flatM .syncAverage .average x0 α (999 / 1000) (1 / 2) c (fun _ ↦ 1) g s i 0| ≤
        (15 / 1000 : ℝ) * c := fun s hs1 hs14 i ↦ by
    have hcs : cumSteps (fun _ ↦ 1) (s - 1) + 1 = s := by rw [cumSteps_const, mul_one]; omega
    rw [← hcs, flatM_cumSteps_add (fun _ ↦ zero_lt_one) (s - 1) le_rfl le_rfl i, localM_succ,
      zero_add, localM_zero, initLocalState_m, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]; dsimp only
    have hm0 := abs_roundState_m_sync_k1_le (β₁ := 999 / 1000) x0 α (1 / 2) c
      (by norm_num) (by norm_num) hg_bd (s - 1)
    have hgi : |g (s - 1) 1 i 0| ≤ c := hg_bd.abs_apply_le (s - 1) 1 i 0
    have htri := abs_add_le ((999 / 1000 : ℝ) *
      (roundState .syncAverage .average x0 α (999 / 1000) (1 / 2) c (fun _ ↦ 1) g (s - 1)).m 0)
      ((1 - 999 / 1000 : ℝ) * g (s - 1) 1 i 0)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 999 / 1000),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 999 / 1000)] at htri
    have hs_le : ((s - 1 : ℕ) : ℝ) ≤ 14 := by exact_mod_cast (show s - 1 ≤ 14 by omega)
    nlinarith
  have hlhs := avg_grad_sq_scaledCosObj_ge (mom := .syncAverage) (α := α) (β₁ := 999 / 1000)
    (β₂ := 1 / 2) (M := (15 / 1000 : ℝ) * c) (δ := c / 20) (T := 15) (g := g) hc
    (by dsimp only [α, c]; norm_num) (by positivity) (by norm_num) (by linarith) hm_bd
    (by dsimp only [α, c]; norm_num)
  have hfx0 : globalObj (scaledCosObj c)
      (flatZ .syncAverage .average x0 α (999 / 1000) (1 / 2) c (fun _ ↦ 1) g 1) = c ^ 2 := by
    rw [flatZ_one (K := fun _ ↦ 1) (by decide) zero_lt_one, globalObj_def, Fin.sum_univ_two]
    simp [scaledCosObj_def, x0, mul_div_cancel_right₀ _ hc.ne', Real.cos_pi_div_two]; ring
  have hrhs : 2 * c * (globalObj (scaledCosObj c)
        (flatZ .syncAverage .average x0 α (999 / 1000) (1 / 2) c (fun _ ↦ 1) g 1) - 0) /
        (α * 1 * 15) + printedFixedIntervalPhi 2 1 15 1 1 c c 0 (999 / 1000) α <
      (c - c / 20) ^ 2 := by rw [hfx0]; dsimp only [c, α, printedFixedIntervalPhi]; norm_num
  exact ⟨scaledCosObj_globalObj_nonneg c, fun i ↦ hasLipschitzGrad_scaledCosObj hc i, inferInstance,
    fun i ↦ by
      rw [scaledCosObj_eq_sepCosObj c i]
      exact (continuous_gradient_sepCosObj _ _).measurable.comp measurable_fst,
    fun i x ↦ ⟨by simp, by simp, norm_ofLp_gradient_scaledCosObj_le hc i x⟩,
    by dsimp only [c, α]; norm_num, hrhs.trans_le hlhs⟩

/-! #### Counterexample E3: Restart Momentum (`mom = .restartZero`) Extrapolation and Telescoping -/

/-- Literal right-hand side of the unadjusted restart-momentum telescoping inequality. -/
@[expose] noncomputable def printedRestartEq55RHS
    (N K T d : ℕ) (fZ1 fStar L G_inf ε σ β₁ α : ℝ) : ℝ :=
  (fZ1 - fStar) / (α * (K : ℝ) * (T : ℝ)) + (5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) * (α / (N : ℝ))
    + (((2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ)) / ((1 - β₁) ^ 2 * ε ^ 4) +
      ((K : ℝ) ^ 2 * L ^ 2 * G_inf ^ 2 / ε ^ 4) *
        (4 * (K : ℝ) ^ 2 * (1 - β₁) ^ 2 * (d : ℝ))) * α ^ 2)
    + ((((2 - β₁) * G_inf ^ 2 * (K : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2)) / ((1 - β₁) * ε ^ 3) +
      (3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) * G_inf ^ 2) / (2 * ε ^ 3 * (1 - β₁))) *
        (1 / ((K : ℝ) * (T : ℝ))))
    + ((((5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2) / (8 * ε ^ 6 * (1 - β₁) ^ 2)) *
      (2 * β₁ ^ 2 + (1 - β₁) ^ 2) + (5 * L * (K : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 *
        (G_inf ^ 2 - ε ^ 2) ^ 2) / (2 * ε ^ 6)) * (α * (N : ℝ) / ((K : ℝ) * (T : ℝ))))
/-- Under the restart-momentum strategy (`mom = .restartZero`), even when `0 < ε ≤ 1` and
`ε ≤ G_inf` both hold (`L = G_inf = ε = 1, N = 2, d = 1, K = 1, T = 6000, σ = 0, β₁ = 19 / 20,
β₂ = 1 / 2, α = 1 / 1000 ≤ 3 * ε / (20 * L)`), the extrapolated iterate increment `flatZ 3 -
flatZ 2` differs strictly from the three-term `syncAverage` decomposition (for every `mPrev`),
and the unadjusted restart-momentum telescoping inequality fails strictly. -/
theorem counterexample_restart_momentum_lemma1_and_eq55 :
    let x0 : EuclideanSpace ℝ (Fin 1) := constVec 1 (Real.pi / 2)
    let g := realizedGrad .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1)
      (fun i x (_ : Unit) ↦ ∇ (scaledCosObj 1 i) x) (fun _ _ _ ↦ ())
    (∀ x, 0 ≤ globalObj (scaledCosObj 1) x) ∧
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (scaledCosObj 1 i) (∇ (scaledCosObj 1 i))) ∧
    IsProbabilityMeasure (Measure.dirac ()) ∧
    (∀ i : Fin 2, Measurable (Function.uncurry (fun x (_ : Unit) ↦ ∇ (scaledCosObj 1 i) x))) ∧
    (∀ i x, (∫ _s : Unit, ∇ (scaledCosObj 1 i) x ∂(Measure.dirac ())) = ∇ (scaledCosObj 1 i) x ∧
      (∫ _s : Unit, ‖∇ (scaledCosObj 1 i) x - ∇ (scaledCosObj 1 i) x‖ ^ 2
        ∂(Measure.dirac ())) ≤ (0 : ℝ) ^ 2 ∧ ‖(∇ (scaledCosObj 1 i) x).ofLp‖ ≤ (1 : ℝ)) ∧
    ((0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 19 / 20 ∧ (19 / 20 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 1000 ∧
      (1 / 1000 : ℝ) ≤ 3 * 1 / (20 * 1)) ∧
    (∀ mPrev : Fin 2 → EuclideanSpace ℝ (Fin 1),
      flatZ .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 3 -
        flatZ .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 2 ≠
      ((1 / 1000 : ℝ) * (19 / 20) / (1 - 19 / 20)) • ((1 / (2 : ℝ)) • ∑ i : Fin 2, hadamard
        (flatM .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 1 i)
        (flatTheta .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 1 i -
          flatTheta .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 2 i)) -
      (1 / 1000 : ℝ) • ((1 / (2 : ℝ)) • ∑ i : Fin 2, hadamard (flatG (fun _ ↦ 1) g 2 i)
        (flatTheta .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 2 i)) -
      ((1 / 1000 : ℝ) * (19 / 20) / (1 - 19 / 20)) • ((1 / (2 : ℝ)) • ∑ i : Fin 2, hadamard
        (localM .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1
          (fun _ ↦ 1) g 1 0 i - mPrev i)
        (flatTheta .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 2 i -
          localEta .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 1 0 i))) ∧
    printedRestartEq55RHS 2 1 6000 1 (globalObj (scaledCosObj 1)
      (flatZ .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 1))
      0 1 1 1 0 (19 / 20) (1 / 1000) < (1 / (2 * (1 : ℝ))) * ((1 / ((1 : ℝ) * (6000 : ℕ))) *
        ∑ r ∈ Finset.Icc 1 (1 * 6000), ‖∇ (globalObj (scaledCosObj 1))
          (flatXBar .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1
            (fun _ ↦ 1) g r)‖ ^ 2) := by
  intro x0 g; have hg_bd : IsBoundedTrajectoryGrad g 1 := isBoundedTrajectoryGrad_realizedGrad
    (fun i x _ ↦ norm_ofLp_gradient_scaledCosObj_le zero_lt_one i x) _
  let fTH := flatTheta .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g
  let lE := localEta .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g
  refine ⟨scaledCosObj_globalObj_nonneg 1, fun i ↦ hasLipschitzGrad_scaledCosObj zero_lt_one i,
    inferInstance, fun i ↦ by
      rw [scaledCosObj_eq_sepCosObj 1 i]
      exact (continuous_gradient_sepCosObj _ _).measurable.comp measurable_fst,
    fun i x ↦ ⟨by simp, by simp, norm_ofLp_gradient_scaledCosObj_le zero_lt_one i x⟩,
    by norm_num, fun mPrev heq ↦ ?_, ?_⟩
  · have hth_eq : ∀ r i, fTH r i 0 = 1 := fun r i ↦ by
      have hb : 1 / 1 ≤ fTH r i 0 ∧ fTH r i 0 ≤ 1 / 1 :=
        flatTheta_bounds (by decide) (by norm_num) (by norm_num) zero_lt_one le_rfl hg_bd r i 0
      linarith
    have heta_eq : ∀ i : Fin 2, lE 1 0 i 0 = 1 := fun i ↦ by
      have hb : 1 / 1 ≤ lE 1 0 i 0 ∧ lE 1 0 i 0 ≤ 1 / 1 :=
        localEta_bounds (by decide) (by norm_num) (by norm_num) zero_lt_one le_rfl hg_bd 1 0 i 0
      linarith
    have hm1 : ∀ i : Fin 2, flatM .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1
        (fun _ ↦ 1) g 1 i 0 = 1 / 20 := fun i ↦ by
      have hg01 : g 0 1 i 0 = 1 := by
        dsimp only [g]; rw [realizedGrad_eq_gradSample_localX, localX_one, roundState_zero,
          initServerState_x, gradient_scaledCosObj zero_lt_one i x0, constVec_apply, constVec_apply,
          div_one, Real.sin_pi_div_two, mul_one]
      have hfm := flatM_cumSteps_add (mom := .restartZero) (sync := .average) (x0 := x0)
        (α := 1 / 1000) (β₁ := 19 / 20) (β₂ := 1 / 2) (ε := 1) (K := fun _ ↦ 1) (g := g)
        (fun _ ↦ zero_lt_one) 0 le_rfl le_rfl i; simp only [cumSteps_zero, zero_add] at hfm
      rw [hfm, localM_succ, zero_add, localM_zero, initLocalState_m, PiLp.add_apply,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hg01]; norm_num
    have hl0 : ∀ i : Fin 2, localM .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1
        (fun _ ↦ 1) g (adapRound (fun _ ↦ 1) 2) (adapLocalStep (fun _ ↦ 1) 2 - 1) i 0 = 0 :=
      fun i ↦ by
        rw [show adapLocalStep (fun _ ↦ 1) 2 = 1 from
          le_antisymm (adapLocalStep_le (fun _ ↦ zero_lt_one) 2) (adapLocalStep_pos _ 2),
          Nat.sub_self, localM_zero, initLocalState_m, PiLp.zero_apply]
    have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    rw [flatZ_add_one_sub (by decide : 0 < 2) (fun _ ↦ zero_lt_one) (by norm_num)
      (by decide : 1 ≤ 2), flatMomentumDiff_def, show (2 - 1 : ℕ) = 1 from rfl] at heq0
    dsimp only [fTH, lE] at hth_eq heta_eq
    simp only [Nat.cast_ofNat, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, hadamard_apply, hth_eq, heta_eq, hm1, hl0, sub_self, mul_zero, zero_mul,
      add_zero] at heq0; linarith
  · have hm_bd : ∀ s : ℕ, 1 ≤ s → s ≤ 6000 - 1 → ∀ i : Fin 2,
        |flatM .restartZero .average (constVec 1 (Real.pi / 2 * 1)) (1 / 1000) (19 / 20) (1 / 2)
          1 (fun _ ↦ 1) g s i 0| ≤ 1 / 20 := fun s hs1 _ i ↦ by
      have hcs : cumSteps (fun _ ↦ 1) (s - 1) + 1 = s := by rw [cumSteps_const, mul_one]; omega
      rw [mul_one, ← hcs, flatM_cumSteps_add (fun _ ↦ zero_lt_one) (s - 1) le_rfl le_rfl i,
        localM_succ, zero_add, localM_zero, initLocalState_m, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have hgi : |g (s - 1) 1 i 0| ≤ 1 := hg_bd.abs_apply_le (s - 1) 1 i 0
      simp only [PiLp.zero_apply, mul_zero, zero_add, abs_mul]; norm_num; linarith
    have hlhs := avg_grad_sq_scaledCosObj_ge (mom := .restartZero) (c := 1) (α := 1 / 1000)
      (β₁ := 19 / 20) (β₂ := 1 / 2) (M := 1 / 20) (δ := 3 / 10) (T := 6000) (g := g)
      zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm_bd (by norm_num)
    rw [mul_one] at hlhs
    have hfx0 : globalObj (scaledCosObj 1)
        (flatZ .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 1) = 1 := by
      rw [flatZ_one (K := fun _ ↦ 1) (by decide) zero_lt_one, globalObj_def, Fin.sum_univ_two]
      simp [scaledCosObj_def, x0, Real.cos_pi_div_two]; norm_num
    have hrhs : printedRestartEq55RHS 2 1 6000 1 (globalObj (scaledCosObj 1)
        (flatZ .restartZero .average x0 (1 / 1000) (19 / 20) (1 / 2) 1 (fun _ ↦ 1) g 1))
        0 1 1 1 0 (19 / 20) (1 / 1000) < (1 / (2 * (1 : ℝ))) * (1 - 3 / 10 : ℝ) ^ 2 := by
      rw [hfx0]; dsimp only [printedRestartEq55RHS]; norm_num
    exact hrhs.trans_le (mul_le_mul_of_nonneg_left hlhs (by positivity))

/-! #### Counterexample E4: Adaptive `K (T - 1)` Bounds on Non-Monotone `O(log t)` Schedules -/

private def nonmonoLogSchedule : ℕ → ℕ | 0 => 60 | _ + 1 => 1
private theorem nonmonoLogSchedule_pos (t : ℕ) : 0 < nonmonoLogSchedule t := by
  cases t with | zero => decide | succ _ => simp [nonmonoLogSchedule]
private theorem nonmonoLogSchedule_isBigO_log :
    (fun t : ℕ ↦ (nonmonoLogSchedule t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine isBigO_iff.mpr ⟨1 / Real.log (2 : ℝ), eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hlog_ge : Real.log (2 : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ht)
  have hlog_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := hlog2.trans_le hlog_ge
  rw [nonmonoLogSchedule, Nat.cast_one, Real.norm_of_nonneg zero_le_one,
    Real.norm_of_nonneg hlog_pos.le]
  exact (by field_simp [hlog2.ne'] : (1 : ℝ) = (1 / Real.log (2 : ℝ)) * Real.log (2 : ℝ)).trans_le
    (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
/-- A positive adaptive local-step schedule satisfying `K t = O(log t)` (`K 0 = 60`,
`K (t + 1) = 1`) and a genuine smooth non-convex two-client problem (`N = 2, d = 1, T = 2, L = 2,
G_inf = 2, ε = 1, σ = 0, β₁ = 1 / 2, β₂ = 1 / 4, α = 1 / 1000 ≤ 3 * ε / (20 * L)`) satisfy all
standing hypotheses while violating all three `K (T - 1)` dispersion and client-drift bounds. -/
theorem counterexample_adaptive_nonmonotone_KT_pred :
    ∃ K : ℕ → ℕ, (∀ t, 0 < K t) ∧
      ((fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ))) ∧
      let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun i x ↦ if i = 0 then 2 * (1 - Real.cos (x 0)) else 0
      let x0 : EuclideanSpace ℝ (Fin 1) := constVec 1 (Real.pi / 2)
      let g := realizedGrad .syncAverage .average x0 (1 / 1000) (1 / 2) (1 / 4) 1 K
        (fun i x (_ : Unit) ↦ ∇ (f i) x) (fun _ _ _ ↦ ())
      (∀ x, 0 ≤ globalObj f x) ∧ (∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (f i) (∇ (f i))) ∧
      IsProbabilityMeasure (Measure.dirac ()) ∧
      (∀ i : Fin 2, Measurable (Function.uncurry (fun x (_ : Unit) ↦ ∇ (f i) x))) ∧
      (∀ i x, (∫ _s : Unit, ∇ (f i) x ∂(Measure.dirac ())) = ∇ (f i) x ∧
        (∫ _s : Unit, ‖∇ (f i) x - ∇ (f i) x‖ ^ 2 ∂(Measure.dirac ())) ≤ (0 : ℝ) ^ 2 ∧
        ‖(∇ (f i) x).ofLp‖ ≤ (2 : ℝ)) ∧
      ((0 : ℝ) < 2 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 / 2 ∧
        (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 1000 ∧
        (1 / 1000 : ℝ) ≤ 3 * 1 / (20 * 2)) ∧
      2 * ((2 : ℝ) - 1) * (K (2 - 1) : ℝ) * 1 * ((2 : ℝ) ^ 2 - 1 ^ 2) <
        ∑ r ∈ Finset.Icc 1 (cumSteps K 2), ∑ i : Fin 2,
          ‖WithLp.toLp 1 (flatVHat .syncAverage .average x0 (1 / 1000) (1 / 2) (1 / 4) 1 K g r i -
            flatVHatBar .syncAverage .average x0 (1 / 1000) (1 / 2) (1 / 4) 1 K g r).ofLp‖ ∧
      4 * (K (2 - 1) : ℝ) * ((2 : ℝ) - 1) ^ 2 * (1 : ℝ) ^ 2 * ((2 : ℝ) ^ 2 - 1 ^ 2) ^ 2 <
        ∑ r ∈ Finset.Icc 1 (cumSteps K 2), ∑ i : Fin 2,
          ‖flatVHat .syncAverage .average x0 (1 / 1000) (1 / 2) (1 / 4) 1 K g (r - 1) i -
            flatVHatBar .syncAverage .average x0 (1 / 1000) (1 / 2) (1 / 4) 1 K g (r - 1)‖ ^ 2 ∧
      (2 * (1 / 1000 : ℝ) ^ 2 * (K (2 - 1) : ℝ) ^ 2 * 1 * (2 : ℝ) ^ 2 / 1 ^ 2 +
          8 * (1 / 1000 : ℝ) ^ 2 * (K (2 - 1) : ℝ) ^ 4 * (1 - 1 / 2 : ℝ) ^ 2 * 1 *
            (2 : ℝ) ^ 2 / 1 ^ 2) <
        (1 / ((2 : ℝ) * (cumSteps K 2 : ℝ))) * ∑ r ∈ Finset.Icc 1 (cumSteps K 2), ∑ i : Fin 2,
          ‖flatXBar .syncAverage .average x0 (1 / 1000) (1 / 2) (1 / 4) 1 K g r -
            flatX .syncAverage .average x0 (1 / 1000) (1 / 2) (1 / 4) 1 K g r i‖ ^ 2 := by
  refine ⟨nonmonoLogSchedule, nonmonoLogSchedule_pos, nonmonoLogSchedule_isBigO_log, ?_⟩
  set K := nonmonoLogSchedule; have hK0 : nonmonoLogSchedule 0 = 60 := rfl
  have hcum2 : cumSteps K 2 = 61 := rfl
  have hK1 : (K (2 - 1) : ℝ) = 1 := by simp [K, nonmonoLogSchedule]
  intro f x0 g; let α : ℝ := 1 / 1000; let β₁ : ℝ := 1 / 2; let β₂ : ℝ := 1 / 4
  let lX := localX .syncAverage .average x0 α β₁ β₂ 1 K g
  let lM := localM .syncAverage .average x0 α β₁ β₂ 1 K g
  let lVH := localVHat .syncAverage .average x0 α β₁ β₂ 1 K g
  let lEta := localEta .syncAverage .average x0 α β₁ β₂ 1 K g
  let fX := flatX .syncAverage .average x0 α β₁ β₂ 1 K g
  let fXB := flatXBar .syncAverage .average x0 α β₁ β₂ 1 K g
  let fVH := flatVHat .syncAverage .average x0 α β₁ β₂ 1 K g
  let fVHB := flatVHatBar .syncAverage .average x0 α β₁ β₂ 1 K g
  have hf_sep : ∀ i : Fin 2, f i = sepCosObj (fun _ ↦ if i = 0 then (2 : ℝ) else 0) (fun _ ↦ 1) :=
    fun i ↦ by ext x; fin_cases i <;> simp [f, sepCosObj]
  have hf_nn : ∀ x, 0 ≤ globalObj f x := fun x ↦ by
    rw [globalObj_def, Fin.sum_univ_two]; simp only [f]; norm_num; linarith [Real.cos_le_one (x 0)]
  have hf_lip : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (f i) (∇ (f i)) := fun i ↦ by
    rw [hf_sep i]; refine hasLipschitzGrad_sepCosObj (by norm_num) fun _ ↦ ?_
    fin_cases i <;> norm_num
  have hf_bd : ∀ i x, ‖(∇ (f i) x).ofLp‖ ≤ 2 := fun i x ↦ by
    rw [hf_sep i]; refine norm_ofLp_gradient_sepCosObj_le (by norm_num) (fun _ ↦ ?_) x
    fin_cases i <;> norm_num
  have hg_bd : IsBoundedTrajectoryGrad g 2 :=
    isBoundedTrajectoryGrad_realizedGrad (fun i x _ ↦ hf_bd i x) _
  have heta_bd : ∀ κ, 1 / 2 ≤ lEta 0 κ 0 0 ∧ lEta 0 κ 0 0 ≤ 1 / 1 := fun κ ↦
    localEta_bounds (by decide) (by norm_num) (by norm_num) zero_lt_one (by norm_num) hg_bd 0 κ 0 0
  have hg1_zero : ∀ k : ℕ, g 0 k 1 = 0 := fun k ↦ by
    dsimp only [g]; rw [realizedGrad_def, hf_sep 1, gradient_sepCosObj]; ext j; simp
  have hcl1 : ∀ k : ℕ, lM 0 k 1 = 0 ∧
      localV .syncAverage .average x0 α β₁ β₂ 1 K g 0 k 1 0 ≤ 1 ∧ lVH 0 k 1 0 = 1 := fun k ↦ by
    induction k with | zero => dsimp only [lM, lVH]; simp [constVec_apply] | succ k ih =>
      obtain ⟨hm, hv, hvh⟩ := ih
      have hv_next : localV .syncAverage .average x0 α β₁ β₂ 1 K g 0 (k + 1) 1 0 ≤ 1 := by
        rw [localV_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
          smul_eq_mul, vecSq_apply, hg1_zero, PiLp.zero_apply]; dsimp only [β₂] at hv ⊢; nlinarith
      exact ⟨by dsimp only [lM] at hm ⊢; simp [localM_succ, hm, hg1_zero], hv_next, by
        dsimp only [lVH] at hvh ⊢; rw [localVHat_succ, sup_apply, hvh]; exact max_eq_left hv_next⟩
  have hx1_eq : ∀ k : ℕ, 1 ≤ k → lX 0 k 1 = x0 := fun k hk ↦ by
    dsimp only [lX]; rw [localX_eq_roundState_x_sub_sum 0 hk 1, roundState_zero, initServerState_x]
    ext j; simp [show localM _ _ _ _ _ _ _ _ _ 0 _ 1 = 0 from (hcl1 _).1, hadamard_def]
  have hx0_sum : ∀ k : ℕ, 1 ≤ k → x0 0 - lX 0 k 0 0 =
      ∑ κ ∈ Finset.Icc 1 (k - 1), α * (lM 0 κ 0 0 * lEta 0 κ 0 0) := fun k hk ↦ by
    dsimp only [lX]; rw [localX_eq_roundState_x_sub_sum 0 hk 0, roundState_zero, initServerState_x,
      PiLp.sub_apply, sub_sub_cancel, euclid_sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [PiLp.smul_apply, smul_eq_mul, hadamard_apply, lM, lEta]
  have hg0_lb : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → (44 / 25 : ℝ) ≤ g 0 k 0 0 := fun k hk1 hk60 ↦ by
    have hdist : |lX 0 k 0 0 - Real.pi / 2| ≤ 3 / 25 := by
      rw [abs_sub_comm, show Real.pi / 2 = x0 0 from (constVec_apply 1 (Real.pi / 2) 0).symm,
        hx0_sum k hk1]
      have hterm : ∀ κ ∈ Finset.Icc 1 (k - 1),
          |α * (lM 0 κ 0 0 * lEta 0 κ 0 0)| ≤ 1 / 500 := fun κ _ ↦ by
        have hm_le : |lM 0 κ 0 0| ≤ 2 :=
          abs_localM_le (by decide) (by norm_num) (by norm_num) (by norm_num) hg_bd 0 κ 0 0
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < α),
          abs_of_nonneg (a := lEta 0 κ 0 0) (by linarith [(heta_bd κ).1])]
        dsimp only [α]; nlinarith [hm_le, (heta_bd κ).1, (heta_bd κ).2]
      have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hs
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ 60 := by exact_mod_cast (show k - 1 ≤ 60 by omega)
      linarith
    have hsin := abs_sin_sub_sin_le (lX 0 k 0 0) (Real.pi / 2); rw [Real.sin_pi_div_two] at hsin
    dsimp only [g]; rw [realizedGrad_eq_gradSample_localX, hf_sep 0, gradient_sepCosObj]
    change (44 / 25 : ℝ) ≤ (if (0 : Fin 2) = 0 then (2 : ℝ) else 0) * 1 * Real.sin (1 * lX 0 k 0 0)
    simp only [↓reduceIte, mul_one, one_mul]; linarith [(abs_le.mp hsin).1, hdist]
  have hvhat0_1 : (5 / 2 : ℝ) ≤ lVH 0 1 0 0 := by
    dsimp only [lVH]; rw [localVHat_succ, sup_apply, localV_succ, localV_zero, roundState_zero,
      initServerState_vHat, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, constVec_apply,
      smul_eq_mul, smul_eq_mul, vecSq_apply]
    exact le_trans (by dsimp only [β₂]; nlinarith [hg0_lb 1 le_rfl (by omega)]) (le_max_right _ _)
  have hdisp_r : ∀ r : ℕ, 1 ≤ r → r ≤ 60 →
      (3 / 2 : ℝ) ≤ ∑ i : Fin 2, ‖WithLp.toLp 1 (fVH r i - fVHB r).ofLp‖ ∧
      (9 / 8 : ℝ) ≤ ∑ i : Fin 2, ‖fVH r i - fVHB r‖ ^ 2 := fun r hr1 _ ↦ by
    have hr_eq : cumSteps K 0 + r = r := by simp
    have hv0 : (5 / 2 : ℝ) ≤ fVH r 0 0 := by
      dsimp only [fVH]
      rw [← hr_eq, flatVHat_cumSteps_add nonmonoLogSchedule_pos 0 hr1 (by omega) 0]
      exact hvhat0_1.trans (localVHat_mono_k 0 hr1 0 0)
    have hv1 : fVH r 1 0 = 1 := by
      dsimp only [fVH]
      rw [← hr_eq, flatVHat_cumSteps_add nonmonoLogSchedule_pos 0 hr1 (by omega) 1]
      exact (hcl1 r).2.2
    have hvbar : fVHB r 0 = (fVH r 0 0 + 1) / 2 := by
      dsimp only [fVHB]; rw [flatVHatBar_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
        Fin.sum_univ_two]; change _ * (fVH r 0 0 + fVH r 1 0) = _; rw [hv1]; ring
    simp only [Fin.sum_univ_two, norm_toLp_one_eq_sum, Fin.sum_univ_one, norm_fin1, sq_abs,
      PiLp.sub_apply, hv1, hvbar]; set a := fVH r 0 0
    have ha1 : |a - (a + 1) / 2| = (a - 1) / 2 := by
      rw [show a - (a + 1) / 2 = (a - 1) / 2 by ring, abs_of_nonneg (by linarith)]
    have ha2 : |1 - (a + 1) / 2| = (a - 1) / 2 := by
      rw [show 1 - (a + 1) / 2 = -((a - 1) / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [ha1, ha2]; exact ⟨by linarith, by nlinarith⟩
  have hm0_lb : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → (22 / 25 : ℝ) ≤ lM 0 k 0 0 := by
    intro k hk1 hk60; induction k, hk1 using Nat.le_induction with
    | base =>
      dsimp only [lM]; rw [localM_succ, localM_zero, initLocalState_m, roundState_zero,
        initServerState_m, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, PiLp.zero_apply]; dsimp only [β₁]; linarith [hg0_lb 1 le_rfl (by omega)]
    | succ k _ ih =>
      dsimp only [lM]; rw [localM_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]; have ih' := ih (by omega); dsimp only [β₁, lM] at ih' ⊢
      linarith [hg0_lb (k + 1) (by omega) hk60]
  refine ⟨hf_nn, hf_lip, inferInstance, fun i ↦ by
      rw [hf_sep i]; exact (continuous_gradient_sepCosObj _ _).measurable.comp measurable_fst,
    fun i x ↦ ⟨by simp, by simp, hf_bd i x⟩, by norm_num, ?_, ?_, ?_⟩
  · have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun r ↦ ∑ i : Fin 2, ‖WithLp.toLp 1 (fVH r i - fVHB r).ofLp‖) (s := Finset.Icc 1 60)
      (t := Finset.Icc 1 (cumSteps K 2))
      (fun r hr ↦ by rw [hcum2]; rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hs := Finset.sum_le_sum fun r (hr : r ∈ Finset.Icc 1 60) ↦
      (hdisp_r r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2).1
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hs
    exact (by rw [hK1]; norm_num : _ < ((60 + 1 - 1 : ℕ) : ℝ) * (3 / 2)).trans_le (hs.trans hsub)
  · have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun r ↦ ∑ i : Fin 2, ‖fVH (r - 1) i - fVHB (r - 1)‖ ^ 2) (s := Finset.Icc 2 61)
      (t := Finset.Icc 1 (cumSteps K 2))
      (fun r hr ↦ by rw [hcum2]; rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hs := Finset.sum_le_sum fun r (hr : r ∈ Finset.Icc 2 61) ↦
      (hdisp_r (r - 1) (by rw [Finset.mem_Icc] at hr; omega)
        (by rw [Finset.mem_Icc] at hr; omega)).2
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hs
    exact (by rw [hK1]; norm_num : _ < ((61 + 1 - 2 : ℕ) : ℝ) * (9 / 8)).trans_le (hs.trans hsub)
  · have hterm_lb : ∀ r ∈ Finset.Icc 31 60,
        (2178 / 25 : ℝ) * α ^ 2 ≤ ∑ i : Fin 2, ‖fXB r - fX r i‖ ^ 2 := fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      have hfx : ∀ i, fX r i = lX 0 r i := fun i ↦ by
        dsimp only [fX, lX]; simpa only [cumSteps_zero, zero_add] using
          flatX_cumSteps_add nonmonoLogSchedule_pos 0 (k := r) (by omega) (by omega) i
      have hfx1 : fX r 1 = x0 := (hfx 1).trans (hx1_eq r (by omega))
      have hdrop : ((r - 1 : ℕ) : ℝ) * ((11 / 25 : ℝ) * α) ≤ x0 0 - lX 0 r 0 0 := by
        rw [hx0_sum r (by omega)]
        have hs : ∑ _κ ∈ Finset.Icc 1 (r - 1), (11 / 25 : ℝ) * α ≤
            ∑ κ ∈ Finset.Icc 1 (r - 1), α * (lM 0 κ 0 0 * lEta 0 κ 0 0) :=
          Finset.sum_le_sum fun κ hκ ↦ by
            rw [Finset.mem_Icc] at hκ; dsimp only [α]
            nlinarith [hm0_lb κ hκ.1 (by omega), (heta_bd κ).1]
        simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using hs
      have hr30 : (30 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 30 ≤ r - 1 by omega)
      have hdiff_ge : (66 / 5 : ℝ) * α ≤ x0 0 - fX r 0 0 := by
        rw [hfx 0]; dsimp only [α] at hdrop ⊢; nlinarith
      dsimp only [fXB, fX] at hfx1 hdiff_ge ⊢
      simp only [Fin.sum_univ_two, norm_fin1, sq_abs, flatXBar_def, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat, hfx1]
      set u := flatX .syncAverage .average x0 α β₁ β₂ 1 K g r 0 0
      have hid : (1 / (2 : ℝ) * (u + x0 0) - u) ^ 2 + (1 / (2 : ℝ) * (u + x0 0) - x0 0) ^ 2 =
          (1 / 2 : ℝ) * (x0 0 - u) ^ 2 := by ring
      rw [hid]; have hsq := pow_le_pow_left₀ (by dsimp only [α]; positivity) hdiff_ge 2
      linarith [show (1 / 2 : ℝ) * ((66 / 5 : ℝ) * α) ^ 2 = (2178 / 25 : ℝ) * α ^ 2 by ring]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun r ↦ ∑ i : Fin 2, ‖fXB r - fX r i‖ ^ 2) (s := Finset.Icc 31 60)
      (t := Finset.Icc 1 (cumSteps K 2))
      (fun r hr ↦ by rw [hcum2]; rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hs := Finset.sum_le_sum hterm_lb
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hs
    have htot := mul_le_mul_of_nonneg_left (hs.trans hsub)
      (by positivity : (0 : ℝ) ≤ 1 / ((2 : ℝ) * (cumSteps K 2 : ℝ)))
    refine lt_of_lt_of_le ?_ htot; rw [hK1, hcum2]; dsimp only [α]; norm_num

end Papers.arxiv_2309_09719
