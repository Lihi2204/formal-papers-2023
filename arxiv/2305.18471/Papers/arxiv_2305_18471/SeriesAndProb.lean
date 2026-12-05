module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.Defs

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Series Inequalities, Log-Linear Solver, Measurability, and Probability Tools

Foundational deterministic and probabilistic estimates for `arXiv:2305.18471v1`:
1. **Lemma 3 (`lem: summation_of_series`, `Appendix.tex:37–59`)**: inverse-cube-root,
   logarithmic, and inverse-square-root sum bounds (`0 < a 0`).
2. **Universal log-linear solver**: `X ≤ A + B * log X`, shifted (`le_of_le_add_mul_log_add`),
   and quadratic-logarithmic (`sq_le_of_sq_le_add_mul_log`) bounds.
3. **AdaGrad-Norm & AdaGrad pathwise bounds, adaptedness, and automatic integrability**.
4. **Conditional probability & expectation inequalities**: Cauchy–Schwarz, Jensen (`‖·‖^2`,
   `log`, `√·`), weighted Cauchy–Schwarz, and Markov tail bound for `minGradNormSq`.
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology

/-! ## Section 1: Series Summation Inequalities (Lemma 3) -/

private theorem sum_Icc_sub_prev {φ : ℕ → ℝ} (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (φ (t - 1) - φ t) = φ 0 - φ T := by
  induction T with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
private theorem inv_sqrt_sub_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v - u) / (Real.sqrt u * Real.sqrt v * (Real.sqrt u + Real.sqrt v)) =
      1 / Real.sqrt u - 1 / Real.sqrt v := by
  have hsu := (Real.sqrt_pos.mpr hu).ne'; have hsv := (Real.sqrt_pos.mpr hv).ne'
  have hsum : Real.sqrt u + Real.sqrt v ≠ 0 := by positivity
  rw [show v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt u + Real.sqrt v) by
    nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]]
  field_simp [hsu, hsv, hsum]

/-- Pointwise telescoping bound for the inverse-cube-root series (`Appendix.tex:41`). -/
theorem div_sqrt_cube_le_two_mul_inv_sqrt_sub {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / (Real.sqrt v) ^ 3 ≤ 2 * (1 / Real.sqrt u - 1 / Real.sqrt v) := by
  have hv := hu.trans_le huv; have hsu := Real.sqrt_le_sqrt huv
  have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by positivity)
    ((mul_le_mul (mul_le_mul_of_nonneg_right hsu (Real.sqrt_nonneg _)) (add_le_add hsu le_rfl)
      (by positivity) (by positivity)).trans_eq (by ring :
      Real.sqrt v * Real.sqrt v * (Real.sqrt v + Real.sqrt v) = 2 * (Real.sqrt v) ^ 3))
  rw [inv_sqrt_sub_eq hu hv] at h1
  linarith [show (v - u) / (Real.sqrt v) ^ 3 = 2 * ((v - u) / (2 * (Real.sqrt v) ^ 3)) by ring]

private theorem div_sqrt_mul_add_sq_le {u v w : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hwy : Real.sqrt u * Real.sqrt v ≤ w * (Real.sqrt u + Real.sqrt v)) :
    (v - u) / (w * (Real.sqrt u + Real.sqrt v) ^ 2) ≤ 1 / Real.sqrt u - 1 / Real.sqrt v := by
  have hv := hu.trans_le huv
  have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by positivity)
    ((mul_le_mul_of_nonneg_right hwy
      (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))).trans_eq (by rw [mul_assoc, ← sq]))
  rwa [inv_sqrt_sub_eq hu hv] at h1

/-- Pointwise telescoping bound for the squared-sum denominator (`Appendix.tex:44`). -/
theorem div_sqrt_add_sq_le_inv_sqrt_sub {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / (Real.sqrt v * (Real.sqrt u + Real.sqrt v) ^ 2) ≤ 1 / Real.sqrt u - 1 / Real.sqrt v :=
  div_sqrt_mul_add_sq_le hu huv (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (Real.sqrt_nonneg v)) (Real.sqrt_nonneg v) |>.trans_eq (by ring))

/-- Pointwise telescoping bound with `√u` in front (`Main_Results.tex:168`). -/
theorem div_sqrt_prev_add_sq_le_inv_sqrt_sub {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / (Real.sqrt u * (Real.sqrt u + Real.sqrt v) ^ 2) ≤ 1 / Real.sqrt u - 1 / Real.sqrt v :=
  div_sqrt_mul_add_sq_le hu huv
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg u)) (Real.sqrt_nonneg u))

private theorem partialSum_Icc_pos {a : ℕ → ℝ} (ha0 : 0 < a 0) (ha : ∀ i, 0 ≤ a i) (t : ℕ) :
    0 < ∑ s ∈ Finset.Icc 0 t, a s :=
  ha0.trans_le (Finset.single_le_sum (fun i _ ↦ ha i) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le t⟩))
private theorem sum_Icc_telescope_diff {a : ℕ → ℝ} {F : ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ha0 : 0 < a 0) (ha : ∀ i, 0 ≤ a i) (T : ℕ)
    (hpt : ∀ u v, 0 < u → u ≤ v → F (v - u) u v ≤ C * (1 / Real.sqrt u - 1 / Real.sqrt v)) :
    ∑ t ∈ Finset.Icc 1 T, F (a t) (∑ s ∈ Finset.Icc 0 (t - 1), a s) (∑ s ∈ Finset.Icc 0 t, a s) ≤
      C / Real.sqrt (a 0) := by
  refine (Finset.sum_le_sum (g := fun t ↦ C * (1 / Real.sqrt (∑ s ∈ Finset.Icc 0 (t - 1), a s) -
      1 / Real.sqrt (∑ s ∈ Finset.Icc 0 t, a s))) fun t ht ↦ ?_).trans ?_
  · have hsucc : ∑ s ∈ Finset.Icc 0 t, a s = (∑ s ∈ Finset.Icc 0 (t - 1), a s) + a t := by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      conv_lhs => rw [← Nat.sub_add_cancel ht1, Finset.sum_Icc_succ_top (by omega),
        Nat.sub_add_cancel ht1]
    simpa [show (∑ s ∈ Finset.Icc 0 t, a s) - ∑ s ∈ Finset.Icc 0 (t - 1), a s = a t by
      linarith] using hpt (∑ s ∈ Finset.Icc 0 (t - 1), a s) (∑ s ∈ Finset.Icc 0 t, a s)
      (partialSum_Icc_pos ha0 ha (t - 1)) (by linarith [ha t])
  rw [← Finset.mul_sum, sum_Icc_sub_prev (φ := fun k ↦ 1 / Real.sqrt (∑ s ∈ Finset.Icc 0 k, a s))]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hC).trans_eq (mul_one_div _ _)

/-- **Lemma 3 (Part 1)** (`lem: summation_of_series`, `Appendix.tex:41`). -/
theorem sum_div_sqrt_cube_le {a : ℕ → ℝ} (ha0 : 0 < a 0) (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, a t / (Real.sqrt (∑ s ∈ Finset.Icc 0 t, a s)) ^ 3 ≤
      2 / Real.sqrt (a 0) :=
  sum_Icc_telescope_diff (F := fun d _ v ↦ d / (Real.sqrt v) ^ 3) (by norm_num) ha0 ha T
    fun _ _ hu huv ↦ div_sqrt_cube_le_two_mul_inv_sqrt_sub hu huv

/-- **Lemma 3 (Part 2)** (`lem: summation_of_series`, `Appendix.tex:42`). -/
theorem sum_div_sum_le_log {a : ℕ → ℝ} (ha0 : 0 < a 0) (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, a t / (∑ s ∈ Finset.Icc 0 t, a s) ≤
      Real.log (∑ t ∈ Finset.Icc 0 T, a t) - Real.log (a 0) := by
  let b : ℕ → ℝ := fun i ↦ a (i + 1)
  have hsum (k : ℕ) : ∑ s ∈ Finset.Icc 0 k, a s = a 0 + ∑ j ∈ Finset.range k, b j := by
    induction k with | zero => simp | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, add_assoc]
  have hrew : ∑ t ∈ Finset.Icc 1 T, a t / (∑ s ∈ Finset.Icc 0 t, a s) =
      ∑ i ∈ Finset.range T, b i / (a 0 + ∑ j ∈ Finset.range (i + 1), b j) := by
    induction T with | zero => simp | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, ← hsum]
  rw [hrew, ← Real.log_div (partialSum_Icc_pos ha0 ha T).ne' ha0.ne', show (∑ t ∈ Finset.Icc 0
    T, a t) / a 0 = 1 + (∑ j ∈ Finset.range T, b j) / a 0 by rw [hsum T]; field_simp [ha0.ne']]
  exact Optimization.sum_range_div_add_partialSum_le_log ha0 (fun i ↦ ha (i + 1)) T

/-- **Lemma 3 (Part 3)** (`lem: summation_of_series`, `Appendix.tex:44`). -/
theorem sum_div_sqrt_add_sq_le {a : ℕ → ℝ} (ha0 : 0 < a 0) (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, a t / (Real.sqrt (∑ s ∈ Finset.Icc 0 t, a s) *
        (Real.sqrt (∑ s ∈ Finset.Icc 0 (t - 1), a s) +
          Real.sqrt (∑ s ∈ Finset.Icc 0 t, a s)) ^ 2) ≤ 1 / Real.sqrt (a 0) :=
  sum_Icc_telescope_diff (F := fun d u v ↦ d / (Real.sqrt v * (Real.sqrt u + Real.sqrt v) ^ 2))
    one_pos.le ha0 ha T fun _ _ hu huv ↦
      (div_sqrt_add_sq_le_inv_sqrt_sub hu huv).trans_eq (one_mul _).symm

/-- Companion to Lemma 3 (Part 3) with `√(S (t - 1))` in front (`Main_Results.tex:242`). -/
theorem sum_div_sqrt_prev_add_sq_le {a : ℕ → ℝ} (ha0 : 0 < a 0) (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, a t / (Real.sqrt (∑ s ∈ Finset.Icc 0 (t - 1), a s) *
        (Real.sqrt (∑ s ∈ Finset.Icc 0 (t - 1), a s) +
          Real.sqrt (∑ s ∈ Finset.Icc 0 t, a s)) ^ 2) ≤ 1 / Real.sqrt (a 0) :=
  sum_Icc_telescope_diff (F := fun d u v ↦ d / (Real.sqrt u * (Real.sqrt u + Real.sqrt v) ^ 2))
    one_pos.le ha0 ha T fun _ _ hu huv ↦
      (div_sqrt_prev_add_sq_le_inv_sqrt_sub hu huv).trans_eq (one_mul _).symm

/-! ## Section 2: Universal Log-Linear Inequality Solver -/

/-- Universal log-linear solver (`Main_Results.tex:301–303`). -/
theorem le_of_le_add_mul_log {A B X : ℝ} (hB : 0 ≤ B) (hX : 0 < X)
    (h : X ≤ A + B * Real.log X) : X ≤ 2 * A + 12 * B * Real.log (B + Real.exp 1) := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp only [zero_mul, add_zero, mul_zero] at h ⊢; linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hX (by positivity : (0 : ℝ) < 2 * B))
  rw [Real.log_div hX.ne' (by positivity)] at hlog
  have hmul : 2 * B * Real.log X - 2 * B * Real.log (2 * B) ≤ X - 2 * B :=
    ((mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * B)).trans_eq
      (by field_simp [hBpos.ne'])).trans_eq' (by ring)
  have hlogBe := Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr one_pos] : 1 < B + Real.exp 1)
  have hlog2B : Real.log (2 * B) ≤ 2 * Real.log (B + Real.exp 1) := (Real.log_le_log
    (by positivity) (by nlinarith [Real.one_lt_exp_iff.mpr one_pos] :
      2 * B ≤ (B + Real.exp 1) ^ 2)).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
  nlinarith

/-- Shifted log-linear solver for `X ≤ A + B * Real.log (X + C)`. -/
theorem le_of_le_add_mul_log_add {A B C X : ℝ} (hB : 0 ≤ B) (hXC : 0 < X + C)
    (h : X ≤ A + B * Real.log (X + C)) :
    X ≤ 2 * A + C + 12 * B * Real.log (B + Real.exp 1) := by
  linarith [le_of_le_add_mul_log hB hXC (by linarith : X + C ≤ (A + C) + B * Real.log (X + C))]

/-- Quadratic-logarithmic solver used for convergence rates (`Appendix.tex:432–441`). -/
theorem sq_le_of_sq_le_add_mul_log {A B C X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hX : 0 < X) (h : X ^ 2 ≤ A + (B * X + C) * Real.log X) :
    X ≤ max 1 (2 * Real.sqrt A + 12 * (B + C) * Real.log (B + C + Real.exp 1)) := by
  by_cases hX1 : X ≤ 1; · exact hX1.trans (le_max_left _ _)
  by_cases hXA : X ≤ Real.sqrt A
  · have : 0 ≤ Real.log (B + C + Real.exp 1) :=
      Real.log_nonneg (by linarith [Real.one_lt_exp_iff.mpr one_pos])
    exact (by nlinarith [Real.sqrt_nonneg A] : X ≤ 2 * Real.sqrt A + _).trans (le_max_right _ _)
  push Not at hX1 hXA; have hlog := Real.log_nonneg hX1.le
  have hC_le : C ≤ C * X := by nlinarith
  have hA_le : A ≤ Real.sqrt A * X := by nlinarith [Real.mul_self_sqrt hA, Real.sqrt_nonneg A]
  have hmul : X * X ≤ X * (Real.sqrt A + (B + C) * Real.log X) := by nlinarith
  exact (le_of_le_add_mul_log (by linarith) hX
    ((mul_le_mul_iff_right₀ hX).mp hmul)).trans (le_max_right _ _)

/-! ## Section 3: Pathwise Bounds, Adaptedness, and Automatic Integrability -/

theorem IsLSmooth.continuous_gradient {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) : Continuous (gradient f) := by
  rcases isLSmooth_iff.mp hf with ⟨hL, _, hLip⟩; rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  have heq : L * (ε / (L + 1)) + ε / (L + 1) = ε := by field_simp [show L + 1 ≠ 0 by linarith]
  rw [dist_eq_norm] at hy ⊢
  linarith [hLip y x, mul_le_mul_of_nonneg_left hy.le hL, div_pos hε (by linarith : 0 < L + 1)]

theorem IsLSmooth.continuous {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) : Continuous f := ((isLSmooth_iff.mp hf).2.1).continuous

theorem IsL0L1Smooth.continuous_gradient {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsL0L1Smooth L₀ L₁ f) : Continuous (gradient f) := by
  rcases isL0L1Smooth_iff.mp hf with ⟨hL₀, hL₁, _, hLip⟩; rw [Metric.continuous_iff]; intro x ε hε
  let M : ℝ := L₁ * ‖gradient f x‖ + L₀ + 1; have hM : 0 < M := by positivity
  refine ⟨min (1 / L₁) (ε / M), lt_min (div_pos one_pos hL₁) (div_pos hε hM), fun y hy ↦ ?_⟩
  rw [dist_comm, dist_eq_norm] at hy ⊢
  have h1 := hLip x y (hy.trans_le (min_le_left _ _)).le
  have h2 := mul_le_mul_of_nonneg_left (hy.trans_le (min_le_right _ _)).le
    (by positivity : 0 ≤ L₁ * ‖gradient f x‖ + L₀)
  exact (h1.trans h2).trans_lt ((mul_lt_mul_of_pos_right (by linarith) (div_pos hε hM)).trans_eq
    (mul_div_cancel₀ ε hM.ne'))

theorem IsL0L1Smooth.continuous {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsL0L1Smooth L₀ L₁ f) : Continuous f :=
  ((isL0L1Smooth_iff.mp hf).2.2.1).continuous

private theorem iter_sub_init_norm_le {Ω E : Type*} [NormedAddCommGroup E] {w : ℕ → Ω → E}
    {w₁ : E} {C : ℝ} (hC : 0 ≤ C) (hw0 : ∀ ω, w 0 ω = w₁) (hw1 : ∀ ω, w 1 ω = w₁)
    (hstep : ∀ k ≥ 1, ∀ ω, ‖w (k + 1) ω - w k ω‖ ≤ C) (t : ℕ) (ω : Ω) :
    ‖w t ω - w₁‖ ≤ (t : ℝ) * C := by
  induction t with | zero => simp [hw0 ω] | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk; · simp [hw1 ω, hC]
    have h1 := norm_add_le (w (k + 1) ω - w k ω) (w k ω - w₁)
    rw [sub_add_sub_cancel] at h1; rw [Nat.cast_add, Nat.cast_one]; linarith [h1, hstep k hk ω]

private theorem measurable_gradSum {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Add E]
    [MeasurableAdd₂ E] {d : ℕ} {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) {ν : ℕ → Ω → E} {ν₀ : E} {φ : EuclideanSpace ℝ (Fin d) → E}
    (hφ : Measurable φ) (h0 : ∀ ω, ν 0 ω = ν₀) (hs : ∀ k ω, ν (k + 1) ω = ν k ω + φ (g (k + 1) ω))
    (t : ℕ) : Measurable[gradFiltration g (t + 1)] (ν t) := by
  induction t with
  | zero => rw [show ν 0 = fun _ ↦ ν₀ from funext h0]; exact measurable_const
  | succ k ih =>
    rw [show ν (k + 1) = fun ω ↦ ν k ω + φ (g (k + 1) ω) from funext (hs k)]
    exact (ih.mono ((gradFiltration g).mono (Nat.le_succ (k + 1))) le_rfl).add
      (hφ.comp (measurable_gradFiltration_of_lt (by omega) (by omega) (hg (k + 1) (by omega))))

private theorem measurable_iterStep {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {d : ℕ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {ν : ℕ → Ω → E}
    (hν : ∀ k, Measurable[gradFiltration g (k + 1)] (ν k)) {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {w₁ : EuclideanSpace ℝ (Fin d)} (step : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hstep : Measurable (Function.uncurry step)) (h0 : ∀ ω, w 0 ω = w₁) (h1 : ∀ ω, w 1 ω = w₁)
    (hs : ∀ {k}, 1 ≤ k → ∀ ω, w (k + 1) ω = w k ω - step (ν k ω) (g k ω)) (t : ℕ) :
    Measurable[gradFiltration g t] (w t) := by
  induction t with
  | zero => rw [show w 0 = fun _ ↦ w₁ from funext h0]; exact measurable_const
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · rw [show w 1 = fun _ ↦ w₁ from funext h1]; exact measurable_const
    rw [show w (k + 1) = fun ω ↦ w k ω - step (ν k ω) (g k ω) from funext (hs hk)]
    exact (ih.mono ((gradFiltration g).mono (Nat.le_succ k)) le_rfl).sub (hstep.comp
      ((hν k).prodMk (measurable_gradFiltration_of_lt hk (Nat.lt_succ_self k) (hg k hk))))

section Helpers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
private theorem integrable_of_continuous_comp_closedBall {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) {w : Ω → EuclideanSpace ℝ (Fin d)}
    (hw : Measurable w) {w₁ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hw_bd : ∀ ω, ‖w ω - w₁‖ ≤ R) :
    Integrable (fun ω ↦ φ (w ω)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall w₁ R).exists_bound_of_continuousOn hφ.continuousOn
  exact Integrable.of_bound (hφ.measurable.comp hw).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hC (w ω) (mem_closedBall_iff_norm.mpr (hw_bd ω)))
private theorem integrable_log_of_ge_pos {X : Ω → ℝ} {c : ℝ} (hc : 0 < c) (hX : Measurable X)
    (hX_int : Integrable X μ) (hge : ∀ ω, c ≤ X ω) : Integrable (fun ω ↦ Real.log (X ω)) μ := by
  refine ((integrable_const |Real.log c|).add (hX_int.div_const c)).mono'
    (Real.measurable_log.comp hX).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hp := hc.trans_le (hge ω); have h1 := Real.log_le_sub_one_of_pos (div_pos hp hc)
  rw [Real.log_div hp.ne' hc.ne'] at h1; dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [Real.log_le_log hc (hge ω), neg_abs_le (Real.log c)],
    by linarith [le_abs_self (Real.log c), div_nonneg hp.le hc.le]⟩
private theorem integrable_sqrt_of_nonneg {X : Ω → ℝ} (hX : Measurable X)
    (hX_int : Integrable X μ) (hnn : ∀ ω, 0 ≤ X ω) : Integrable (fun ω ↦ Real.sqrt (X ω)) μ := by
  refine ((integrable_const (1 : ℝ)).add hX_int).mono'
    (Real.continuous_sqrt.measurable.comp hX).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith [hnn ω], by nlinarith [hnn ω]⟩
omit [IsFiniteMeasure μ] in
private theorem integrable_div_sqrt_of_ge {N D : Ω → ℝ} {c : ℝ} (hc : 0 < c) (hN : Measurable N)
    (hD : Measurable D) (hN_int : Integrable N μ) (hN_nn : ∀ ω, 0 ≤ N ω) (hD_ge : ∀ ω, c ≤ D ω) :
    Integrable (fun ω ↦ N ω / Real.sqrt (D ω)) μ := by
  refine (hN_int.div_const (Real.sqrt c)).mono'
    (hN.div (Real.continuous_sqrt.measurable.comp hD)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hN_nn ω) (Real.sqrt_nonneg _))]
  exact div_le_div_of_nonneg_left (hN_nn ω) (Real.sqrt_pos.mpr hc) (Real.sqrt_le_sqrt (hD_ge ω))
private theorem integrable_add_sum_Icc {φ : Ω → ℝ} (c : ℝ) {h : ℕ → Ω → ℝ}
    (hh : ∀ s ≥ 1, Integrable (h s) μ) (t : ℕ)
    (heq : ∀ ω, φ ω = c + ∑ s ∈ Finset.Icc 1 t, h s ω) : Integrable φ μ :=
  (funext heq : φ = _) ▸ (integrable_const c).add
    (integrable_finsetSum _ fun s hs ↦ hh s (Finset.mem_Icc.mp hs).1)
end Helpers

/-! ### AdaGrad-Norm Pathwise Bounds, Adaptedness, and Automatic Integrability -/

section AdaGradNormTools
variable {Ω : Type*} {d : ℕ}
theorem adaGradNormCond_ge_init (ν₀ : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ν₀ ≤ adaGradNormCond ν₀ g t ω := (adaGradNormCond_eq_sum ν₀ g t ω).symm ▸
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem adaGradNormCond_pos {ν₀ : ℝ} (hν : 0 < ν₀) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : Ω) : 0 < adaGradNormCond ν₀ g t ω := hν.trans_le (adaGradNormCond_ge_init ν₀ g t ω)

theorem adaGradNormCond_mono (ν₀ : ℝ) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℕ}
    (hst : s ≤ t) (ω : Ω) : adaGradNormCond ν₀ g s ω ≤ adaGradNormCond ν₀ g t ω := by
  rw [adaGradNormCond_eq_sum, adaGradNormCond_eq_sum]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
    fun _ _ _ ↦ sq_nonneg _) ν₀

theorem norm_g_sq_le_adaGradNormCond {ν₀ : ℝ} (hν : 0 ≤ ν₀) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) : ‖g t ω‖ ^ 2 ≤ adaGradNormCond ν₀ g t ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [adaGradNormCond_succ]
  exact le_add_of_nonneg_left (hν.trans (adaGradNormCond_ge_init ν₀ g k ω))

theorem norm_g_le_sqrt_adaGradNormCond {ν₀ : ℝ} (hν : 0 ≤ ν₀)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖g t ω‖ ≤ Real.sqrt (adaGradNormCond ν₀ g t ω) :=
  Real.le_sqrt_of_sq_le (norm_g_sq_le_adaGradNormCond hν g ht ω)

theorem adaGradNormIter_step_norm_le (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : ℝ}
    (hν : 0 < ν₀) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖adaGradNormIter η w₁ ν₀ g (t + 1) ω - adaGradNormIter η w₁ ν₀ g t ω‖ ≤ |η| := by
  have hpos := Real.sqrt_pos.mpr (adaGradNormCond_pos hν g t ω)
  rw [adaGradNormIter_succ_of_pos η w₁ ν₀ g ht ω, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_mul_eq_mul_div, mul_div_assoc]
  simpa using mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr
    (norm_g_le_sqrt_adaGradNormCond hν.le g ht ω)) (abs_nonneg η)

theorem adaGradNormIter_sub_init_norm_le (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : ℝ}
    (hν : 0 < ν₀) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ‖adaGradNormIter η w₁ ν₀ g t ω - w₁‖ ≤ (t : ℝ) * |η| :=
  iter_sub_init_norm_le (abs_nonneg η) (adaGradNormIter_zero η w₁ ν₀ g)
    (adaGradNormIter_one η w₁ ν₀ g) (fun _ hk ↦ adaGradNormIter_step_norm_le η w₁ hν g hk) t ω

section MeasAndInt
variable [MeasurableSpace Ω]
theorem stronglyMeasurable_adaGradNormCond (ν₀ : ℝ) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    StronglyMeasurable[gradFiltration g (t + 1)] (adaGradNormCond ν₀ g t) :=
  (measurable_gradSum hg (continuous_norm.pow 2).measurable
    (adaGradNormCond_zero ν₀ g) (adaGradNormCond_succ ν₀ g) t).stronglyMeasurable

theorem stronglyMeasurable_adaGradNormIter (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    StronglyMeasurable[gradFiltration g t] (adaGradNormIter η w₁ ν₀ g t) :=
  (measurable_iterStep hg (fun k ↦ (stronglyMeasurable_adaGradNormCond ν₀ hg k).measurable)
    (fun νx gx ↦ (η / Real.sqrt νx) • gx) (continuous_smul.measurable.comp ((measurable_const.div
      (Real.continuous_sqrt.measurable.comp measurable_fst)).prodMk measurable_snd))
    (adaGradNormIter_zero η w₁ ν₀ g) (adaGradNormIter_one η w₁ ν₀ g)
    (fun hk ↦ adaGradNormIter_succ_of_pos η w₁ ν₀ g hk) t).stronglyMeasurable

theorem stronglyMeasurable_grad_adaGradNormIter {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (gradient f)) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ gradient f (adaGradNormIter η w₁ ν₀ g t ω)) :=
  (hf.measurable.comp
    (stronglyMeasurable_adaGradNormIter η w₁ ν₀ hg t).measurable).stronglyMeasurable

private theorem measurable_adaGradNormCond (ν₀ : ℝ) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) : Measurable (adaGradNormCond ν₀ g t) :=
  (stronglyMeasurable_adaGradNormCond ν₀ hg t).measurable.mono ((gradFiltration g).le _) le_rfl

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem integrable_adaGradNormIter_comp {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : ℝ} (hν : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Integrable (fun ω ↦ φ (adaGradNormIter η w₁ ν₀ g t ω)) μ :=
  integrable_of_continuous_comp_closedBall hφ ((stronglyMeasurable_adaGradNormIter η w₁ ν₀ hg
    t).measurable.mono ((gradFiltration g).le t) le_rfl)
    (adaGradNormIter_sub_init_norm_le η w₁ hν g t)

theorem integrable_f_adaGradNormIter {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : ℝ} (hν : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Integrable (fun ω ↦ f (adaGradNormIter η w₁ ν₀ g t ω)) μ :=
  integrable_adaGradNormIter_comp hf η w₁ hν hg t

theorem integrable_sq_norm_grad_adaGradNormIter {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (gradient f)) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : ℝ}
    (hν : 0 < ν₀) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (t : ℕ) : Integrable (fun ω ↦ ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2) μ :=
  integrable_adaGradNormIter_comp ((continuous_norm.comp hf).pow 2) η w₁ hν hg t

theorem integrable_adaGradNormAux {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (gradient f)) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : ℝ}
    (hν : 0 < ν₀) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (t : ℕ) : Integrable (fun ω ↦ adaGradNormAux f η w₁ ν₀ g t ω) μ :=
  (funext (adaGradNormAux_def f η w₁ ν₀ g t)).symm ▸ integrable_div_sqrt_of_ge hν
    (((stronglyMeasurable_grad_adaGradNormIter hf η w₁ ν₀ hg t).measurable.mono
      ((gradFiltration g).le t) le_rfl).norm.pow_const 2) (measurable_adaGradNormCond ν₀ hg t)
    (integrable_sq_norm_grad_adaGradNormIter hf η w₁ hν hg t) (fun _ ↦ sq_nonneg _)
    (adaGradNormCond_ge_init ν₀ g t)

theorem integrable_adaGradNormCond (ν₀ : ℝ) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ‖g s ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (adaGradNormCond ν₀ g t) μ :=
  integrable_add_sum_Icc ν₀ hg2 t (adaGradNormCond_eq_sum ν₀ g t)

theorem integrable_log_adaGradNormCond {ν₀ : ℝ} (hν : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ‖g s ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ Real.log (adaGradNormCond ν₀ g t ω)) μ :=
  integrable_log_of_ge_pos hν (measurable_adaGradNormCond ν₀ hg t)
    (integrable_adaGradNormCond ν₀ hg2 t) (adaGradNormCond_ge_init ν₀ g t)

theorem integrable_sqrt_adaGradNormCond {ν₀ : ℝ} (hν : 0 < ν₀)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ‖g s ω‖ ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ Real.sqrt (adaGradNormCond ν₀ g t ω)) μ :=
  integrable_sqrt_of_nonneg (measurable_adaGradNormCond ν₀ hg t)
    (integrable_adaGradNormCond ν₀ hg2 t) (fun ω ↦ (adaGradNormCond_pos hν g t ω).le)
end MeasAndInt
end AdaGradNormTools

/-! ### Coordinatewise AdaGrad Pathwise Bounds, Adaptedness, and Automatic Integrability -/

section AdaGradCoordTools
variable {Ω : Type*} {d : ℕ}
theorem adaGradCond_ofLp_ge_init (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (l : Fin d) :
    ν₀.ofLp l ≤ (adaGradCond ν₀ g t ω).ofLp l := (adaGradCond_ofLp_eq_sum ν₀ g t ω l).symm ▸
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem adaGradCond_ofLp_pos {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (l : Fin d) :
    0 < (adaGradCond ν₀ g t ω).ofLp l := (hν l).trans_le (adaGradCond_ofLp_ge_init ν₀ g t ω l)

theorem adaGradCond_ofLp_mono (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {s t : ℕ} (hst : s ≤ t) (ω : Ω) (l : Fin d) :
    (adaGradCond ν₀ g s ω).ofLp l ≤ (adaGradCond ν₀ g t ω).ofLp l := by
  rw [adaGradCond_ofLp_eq_sum, adaGradCond_ofLp_eq_sum]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
    fun _ _ _ ↦ sq_nonneg _) (ν₀.ofLp l)

theorem sq_g_ofLp_le_adaGradCond {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 ≤ ν₀.ofLp l)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (l : Fin d) :
    ((g t ω).ofLp l) ^ 2 ≤ (adaGradCond ν₀ g t ω).ofLp l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [adaGradCond_ofLp_succ]
  exact le_add_of_nonneg_left ((hν l).trans (adaGradCond_ofLp_ge_init ν₀ g k ω l))

theorem abs_g_ofLp_le_sqrt_adaGradCond {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 ≤ ν₀.ofLp l)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (l : Fin d) :
    |(g t ω).ofLp l| ≤ Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_g_ofLp_le_adaGradCond hν g ht ω l)

theorem adaGradIter_step_norm_le (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖adaGradIter η w₁ ν₀ g (t + 1) ω - adaGradIter η w₁ ν₀ g t ω‖ ≤ |η| * Real.sqrt (d : ℝ) := by
  rw [adaGradIter_succ_of_pos η w₁ ν₀ g ht ω, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((norm_hadamardMul_sq _ _).trans_le
    ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun l _ ↦ ?_).trans_eq (by simp)))) (abs_nonneg η)
  rw [hadamardInvSqrt_ofLp, div_pow, one_pow, Real.sq_sqrt (adaGradCond_ofLp_pos hν g t ω l).le,
    one_div_mul_eq_div]
  exact (div_le_one (adaGradCond_ofLp_pos hν g t ω l)).mpr
    (sq_g_ofLp_le_adaGradCond (fun j ↦ (hν j).le) g ht ω l)

theorem adaGradIter_sub_init_norm_le (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ‖adaGradIter η w₁ ν₀ g t ω - w₁‖ ≤ (t : ℝ) * (|η| * Real.sqrt (d : ℝ)) :=
  iter_sub_init_norm_le (by positivity) (adaGradIter_zero η w₁ ν₀ g)
    (adaGradIter_one η w₁ ν₀ g) (fun _ hk ↦ adaGradIter_step_norm_le η w₁ hν g hk) t ω

private theorem measurable_ofLp (i : Fin d) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

section CoordMeasAndInt
variable [MeasurableSpace Ω]
theorem stronglyMeasurable_adaGradCond (ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    StronglyMeasurable[gradFiltration g (t + 1)] (adaGradCond ν₀ g t) :=
  (measurable_gradSum hg ((funext hadamardSq_def).symm ▸ (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_ofLp i).pow_const 2))
    (adaGradCond_zero ν₀ g) (adaGradCond_succ ν₀ g) t).stronglyMeasurable

theorem stronglyMeasurable_adaGradCond_ofLp (ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) (l : Fin d) :
    StronglyMeasurable[gradFiltration g (t + 1)] (fun ω ↦ (adaGradCond ν₀ g t ω).ofLp l) :=
  ((measurable_ofLp l).comp (stronglyMeasurable_adaGradCond ν₀ hg t).measurable).stronglyMeasurable

theorem stronglyMeasurable_adaGradIter (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    StronglyMeasurable[gradFiltration g t] (adaGradIter η w₁ ν₀ g t) := by
  have hstep : Function.uncurry (fun (νx gx : EuclideanSpace ℝ (Fin d)) ↦
      η • hadamardMul (hadamardInvSqrt νx) gx) = fun p ↦ WithLp.toLp 2 fun i ↦
        η * ((1 / Real.sqrt (p.1.ofLp i)) * p.2.ofLp i) := by
    ext p i; simp [Function.uncurry, hadamardMul_ofLp, hadamardInvSqrt_ofLp, smul_eq_mul]
  exact (measurable_iterStep hg (fun k ↦ (stronglyMeasurable_adaGradCond ν₀ hg k).measurable)
    (fun νx gx ↦ η • hadamardMul (hadamardInvSqrt νx) gx)
    (hstep ▸ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
      measurable_const.mul ((measurable_const.div (Real.continuous_sqrt.measurable.comp
        ((measurable_ofLp i).comp measurable_fst))).mul ((measurable_ofLp i).comp
          measurable_snd))))
    (adaGradIter_zero η w₁ ν₀ g) (adaGradIter_one η w₁ ν₀ g)
    (fun hk ↦ adaGradIter_succ_of_pos η w₁ ν₀ g hk) t).stronglyMeasurable

theorem stronglyMeasurable_grad_adaGradIter {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (gradient f)) (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    StronglyMeasurable[gradFiltration g t] (fun ω ↦ gradient f (adaGradIter η w₁ ν₀ g t ω)) :=
  (hf.measurable.comp (stronglyMeasurable_adaGradIter η w₁ ν₀ hg t).measurable).stronglyMeasurable

private theorem measurable_adaGradCond_ofLp (ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) (l : Fin d) :
    Measurable (fun ω ↦ (adaGradCond ν₀ g t ω).ofLp l) :=
  (stronglyMeasurable_adaGradCond_ofLp ν₀ hg t l).measurable.mono ((gradFiltration g).le _) le_rfl

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem integrable_adaGradIter_comp {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Integrable (fun ω ↦ φ (adaGradIter η w₁ ν₀ g t ω)) μ :=
  integrable_of_continuous_comp_closedBall hφ
    ((stronglyMeasurable_adaGradIter η w₁ ν₀ hg t).measurable.mono ((gradFiltration g).le t) le_rfl)
    (adaGradIter_sub_init_norm_le η w₁ hν g t)

theorem integrable_f_adaGradIter {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Integrable (fun ω ↦ f (adaGradIter η w₁ ν₀ g t ω)) μ :=
  integrable_adaGradIter_comp hf η w₁ hν hg t

theorem integrable_sq_norm_grad_adaGradIter {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (gradient f)) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Integrable (fun ω ↦ ‖gradient f (adaGradIter η w₁ ν₀ g t ω)‖ ^ 2) μ :=
  integrable_adaGradIter_comp ((continuous_norm.comp hf).pow 2) η w₁ hν hg t

theorem integrable_adaGradCoordAuxCoord {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (gradient f)) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (l : Fin d) (t : ℕ) :
    Integrable (fun ω ↦ adaGradCoordAuxCoord f η w₁ ν₀ g l t ω) μ := by
  simp_rw [adaGradCoordAuxCoord_def, partialDeriv_def]
  exact integrable_div_sqrt_of_ge (hν l) (((measurable_ofLp l).comp
    ((stronglyMeasurable_grad_adaGradIter hf η w₁ ν₀ hg t).measurable.mono
      ((gradFiltration g).le t) le_rfl)).pow_const 2) (measurable_adaGradCond_ofLp ν₀ hg t l)
    (integrable_adaGradIter_comp (μ := μ) (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) l).comp
      hf).pow 2) η w₁ hν hg t) (fun _ ↦ sq_nonneg _) (fun ω ↦ adaGradCond_ofLp_ge_init ν₀ g t ω l)

theorem integrable_adaGradCoordAux {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (gradient f)) (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d))
    {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Integrable (fun ω ↦ adaGradCoordAux f η w₁ ν₀ g t ω) μ :=
  (funext (adaGradCoordAux_def f η w₁ ν₀ g t)).symm ▸
    integrable_finsetSum _ fun l _ ↦ integrable_adaGradCoordAuxCoord hf η w₁ hν hg l t

theorem integrable_adaGradCond_ofLp (ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (l : Fin d)
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ((g s ω).ofLp l) ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ (adaGradCond ν₀ g t ω).ofLp l) μ :=
  integrable_add_sum_Icc (ν₀.ofLp l) hg2 t fun ω ↦ adaGradCond_ofLp_eq_sum ν₀ g t ω l

theorem integrable_log_adaGradCond_ofLp {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (l : Fin d)
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ((g s ω).ofLp l) ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ Real.log ((adaGradCond ν₀ g t ω).ofLp l)) μ :=
  integrable_log_of_ge_pos (hν l) (measurable_adaGradCond_ofLp ν₀ hg t l)
    (integrable_adaGradCond_ofLp ν₀ l hg2 t) (fun ω ↦ adaGradCond_ofLp_ge_init ν₀ g t ω l)

theorem integrable_sqrt_adaGradCond_ofLp {ν₀ : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (l : Fin d)
    (hg2 : ∀ s ≥ 1, Integrable (fun ω ↦ ((g s ω).ofLp l) ^ 2) μ) (t : ℕ) :
    Integrable (fun ω ↦ Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l)) μ :=
  integrable_sqrt_of_nonneg (measurable_adaGradCond_ofLp ν₀ hg t l)
    (integrable_adaGradCond_ofLp ν₀ l hg2 t) (fun ω ↦ (adaGradCond_ofLp_pos hν g t ω l).le)
end CoordMeasAndInt
end AdaGradCoordTools

/-! ## Section 4: Conditional Probability and Expectation Inequalities -/

private theorem sq_le_mul_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp only [zero_mul, zero_sub] at h; by_cases hb : b = 0; · simp [hb]
    have hbad := h ((c + 1) / (2 * b))
    rw [show -(2 * b * ((c + 1) / (2 * b))) + c = -1 by field_simp [hb]; ring] at hbad; linarith
  have hmin := h (b / a)
  rw [show a * (b / a) ^ 2 - 2 * b * (b / a) + c = c - b ^ 2 / a by field_simp [hapos.ne']; ring,
    sub_nonneg, div_le_iff₀ hapos] at hmin; linarith
private theorem weighted_sq_sub_eq {a x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (a * Real.sqrt (x / y) - Real.sqrt y) ^ 2 = a ^ 2 * (x / y) - 2 * a * Real.sqrt x + y := by
  have hm : Real.sqrt (x / y) * Real.sqrt y = Real.sqrt x := by
    rw [← Real.sqrt_mul (div_nonneg hx hy.le), div_mul_cancel₀ _ hy.ne']
  rw [sub_sq, mul_pow, Real.sq_sqrt (div_nonneg hx hy.le), Real.sq_sqrt hy.le]
  linear_combination -2 * a * hm

/-- Conditional Cauchy–Schwarz: `(𝔼[X * Y | m])^2 ≤ 𝔼[X^2 | m] * 𝔼[Y^2 | m]` a.e. -/
theorem sq_condExp_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    (hXY : Integrable (fun ω ↦ X ω * Y ω) μ) :
    (fun ω ↦ (μ[fun ω ↦ X ω * Y ω | m] ω) ^ 2) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω ↦ (X ω) ^ 2 | m] ω * μ[fun ω ↦ (Y ω) ^ 2 | m] ω := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ, 0 ≤ (q : ℝ) ^ 2 * μ[fun ω ↦ (X ω) ^ 2 | m] ω -
      2 * (q : ℝ) * μ[fun ω ↦ X ω * Y ω | m] ω + μ[fun ω ↦ (Y ω) ^ 2 | m] ω := fun q ↦ by
    have hnn : 0 ≤ᵐ[μ] ((q : ℝ) ^ 2 • (fun ω ↦ (X ω) ^ 2) -
        (2 * (q : ℝ)) • (fun ω ↦ X ω * Y ω)) + (fun ω ↦ (Y ω) ^ 2) := ae_of_all _ fun ω ↦ by
      dsimp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg ((q : ℝ) * X ω - Y ω)]
    have h1 := hX2.smul ((q : ℝ) ^ 2); have h2 := hXY.smul (2 * (q : ℝ))
    filter_upwards [condExp_nonneg (m := m) hnn, condExp_add (h1.sub h2) hY2 m,
      condExp_sub h1 h2 m, condExp_smul (μ := μ) ((q : ℝ) ^ 2) (fun ω ↦ (X ω) ^ 2) m,
      condExp_smul (μ := μ) (2 * (q : ℝ)) (fun ω ↦ X ω * Y ω) m] with ω hω ha hs hs1 hs2
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      at hω ha hs hs1 hs2; linarith
  filter_upwards [condExp_nonneg (m := m) (Eventually.of_forall fun ω ↦ sq_nonneg (X ω)),
    ae_all_iff.mpr hq] with ω ha hω
  refine sq_le_mul_of_quad_nonneg (by simpa using ha) fun t ↦ ?_
  let p : ℝ → ℝ := fun s ↦ μ[fun ω ↦ (X ω) ^ 2 | m] ω * s ^ 2 -
    2 * μ[fun ω ↦ X ω * Y ω | m] ω * s + μ[fun ω ↦ (Y ω) ^ 2 | m] ω
  have hcl : IsClosed (p ⁻¹' Set.Ici (0 : ℝ)) := isClosed_Ici.preimage (by fun_prop)
  exact closure_minimal (s := Set.range ((↑) : ℚ → ℝ))
    (by rintro _ ⟨q, rfl⟩; exact le_of_le_of_eq (hω q) (by dsimp [p]; ring))
    hcl (by rw [Rat.denseRange_cast.closure_eq]; exact Set.mem_univ t)

/-- Conditional vector Jensen inequality: `‖𝔼[X | m]‖^2 ≤ 𝔼[‖X‖^2 | m]` a.e. -/
theorem sq_norm_condExp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : MeasurableSpace Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    (fun ω ↦ ‖μ[X | m] ω‖ ^ 2) ≤ᵐ[μ] μ[fun ω ↦ ‖X ω‖ ^ 2 | m] := by
  simpa [Real.rpow_two] using Integrable.norm_condExp_rpow_le (p := 2) (m := m) (by norm_num)
    (by simpa [Real.rpow_two] using hX2)

/-- Conditional Jensen inequality for `Real.log`: `𝔼[log X | m] ≤ log (𝔼[X | m])` a.e. -/
theorem condExp_log_le_log_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX_pos : ∀ᵐ ω ∂μ, 0 < X ω) (hX_int : Integrable X μ)
    (hlog_int : Integrable (fun ω ↦ Real.log (X ω)) μ) :
    μ[fun ω ↦ Real.log (X ω) | m] ≤ᵐ[μ] fun ω ↦ Real.log (μ[X | m] ω) := by
  have hY_pos : ∀ᵐ ω ∂μ, 0 < μ[X | m] ω := by
    let A : Set Ω := μ[X | m] ⁻¹' Set.Iic 0
    have hA : MeasurableSet[m] A := measurableSet_Iic.preimage stronglyMeasurable_condExp.measurable
    rw [ae_iff, show {a | ¬0 < μ[X | m] a} = A by ext a; simp [A]]; by_contra hAne
    have hle : μ A ≤ μ (Function.support X ∩ A) := (measure_mono (t := Function.support X ∩ A ∪
      {ω | ¬0 < X ω}) fun ω hω ↦ if hx : 0 < X ω then Or.inl ⟨hx.ne', hω⟩ else Or.inr hx).trans
      ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp hX_pos, add_zero]))
    linarith [(setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae
        (hX_pos.mono fun _ h ↦ h.le)) hX_int.integrableOn).mpr
        ((pos_iff_ne_zero.mpr hAne).trans_le hle),
      (setIntegral_condExp hm hX_int hA).symm.trans_le (setIntegral_nonpos (hm _ hA) fun _ h ↦ h)]
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, 1 / ((n : ℝ) + 1) ≤ μ[X | m] ω →
      μ[fun ω ↦ Real.log (X ω) | m] ω ≤ Real.log (μ[X | m] ω) := fun n ↦ by
    let c : ℝ := 1 / ((n : ℝ) + 1); have hc : 0 < c := by positivity
    let E : Set Ω := μ[X | m] ⁻¹' Set.Ici c
    have hE : MeasurableSet[m] E := measurableSet_Ici.preimage stronglyMeasurable_condExp.measurable
    let φ : Ω → ℝ := E.indicator (fun ω ↦ 1 / μ[X | m] ω)
    let ψ : Ω → ℝ := E.indicator (fun ω ↦ Real.log (μ[X | m] ω) - 1)
    have hφ_sm : StronglyMeasurable[m] φ := (measurable_const.div
      stronglyMeasurable_condExp.measurable).stronglyMeasurable.indicator hE
    have hψ_sm : StronglyMeasurable[m] ψ :=
      ((Real.measurable_log.comp stronglyMeasurable_condExp.measurable).sub
        measurable_const).stronglyMeasurable.indicator hE
    have hφX_int : Integrable (φ * X) μ := (hX_int.abs.const_mul c⁻¹).mono'
      ((hφ_sm.mono hm).aestronglyMeasurable.mul hX_int.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ E
        · simpa [φ, hω, one_div, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc.trans_le hω).le]
            using mul_le_mul_of_nonneg_right (inv_anti₀ hc hω) (abs_nonneg (X ω))
        · dsimp only [Pi.mul_apply, φ]
          rw [Set.indicator_of_notMem hω, zero_mul, norm_zero]; positivity)
    have hψ_int : Integrable ψ μ := ((integrable_const |Real.log c - 1|).add
      integrable_condExp.abs).mono' (hψ_sm.mono hm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ E
        · dsimp only [Pi.add_apply, ψ]; rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [Real.log_le_log hc hω, neg_abs_le (Real.log c - 1),
              abs_nonneg (μ[X | m] ω)],
            by linarith [Real.log_le_sub_one_of_pos (hc.trans_le hω), le_abs_self (μ[X | m] ω),
              abs_nonneg (Real.log c - 1)]⟩
        · dsimp only [Pi.add_apply, ψ]; rw [Set.indicator_of_notMem hω, norm_zero]; positivity)
    have hpw : E.indicator (fun ω ↦ Real.log (X ω)) ≤ᵐ[μ] ψ + φ * X := by
      filter_upwards [hX_pos] with ω hXω; by_cases hω : ω ∈ E; swap; · simp [hω, ψ, φ]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hXω (hc.trans_le hω))
      rw [Real.log_div hXω.ne' (hc.trans_le hω).ne'] at h1
      simp only [Set.indicator_of_mem hω, Pi.add_apply, Pi.mul_apply, ψ, φ]
      linarith [show (1 / μ[X | m] ω) * X ω = X ω / μ[X | m] ω by ring]
    filter_upwards [condExp_mono (m := m) (hlog_int.indicator (hm _ hE)) (hψ_int.add hφX_int) hpw,
      condExp_indicator hlog_int hE, condExp_add hψ_int hφX_int m,
      condExp_mul_of_stronglyMeasurable_left hφ_sm hφX_int hX_int] with ω hmω hi ha hp hEω
    have hω : ω ∈ E := hEω
    rw [hi, Set.indicator_of_mem hω, ha, Pi.add_apply,
      condExp_of_stronglyMeasurable hm hψ_sm hψ_int, hp, Pi.mul_apply] at hmω
    simp only [ψ, φ, Set.indicator_of_mem hω] at hmω
    linarith [show (1 / μ[X | m] ω) * μ[X | m] ω = 1 by field_simp [(hc.trans_le hω).ne']]
  filter_upwards [hY_pos, ae_all_iff.mpr hstep] with ω hωpos hωall
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hωpos; exact hωall n hn.le

/-- Unconditional Jensen inequality for `Real.log`: `∫ log X ≤ log (∫ X)`. -/
theorem integral_log_le_log_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂μ, 0 < X ω)
    (hX_int : Integrable X μ) (hlog_int : Integrable (fun ω ↦ Real.log (X ω)) μ) :
    ∫ ω, Real.log (X ω) ∂μ ≤ Real.log (∫ ω, X ω ∂μ) := by
  have h := condExp_log_le_log_condExp (m := ⊥) bot_le hX_pos hX_int hlog_int
  rw [condExp_bot, condExp_bot] at h; exact (Filter.Eventually.exists h).choose_spec

/-- Weighted Cauchy–Schwarz inequality: `(∫ √A)^2 ≤ (∫ A/B) * (∫ B)`. -/
theorem sq_integral_sqrt_div_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ}
    (hA_nonneg : 0 ≤ᵐ[μ] A) (hB_pos : ∀ᵐ ω ∂μ, 0 < B ω) (hA_int : Integrable A μ)
    (hB_int : Integrable B μ) (hAB_int : Integrable (fun ω ↦ A ω / B ω) μ) :
    (∫ ω, Real.sqrt (A ω) ∂μ) ^ 2 ≤ (∫ ω, A ω / B ω ∂μ) * (∫ ω, B ω ∂μ) := by
  have hsqrt := ((hAB_int.add hB_int).div_const 2).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hA_int.aestronglyMeasurable)
    (hA_nonneg.mp (hB_pos.mono fun ω hBω hAω ↦ by
      dsimp only [Pi.zero_apply, Pi.div_apply, Pi.add_apply] at hAω ⊢
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith [weighted_sq_sub_eq (a := 1) hAω hBω,
        sq_nonneg (1 * Real.sqrt (A ω / B ω) - Real.sqrt (B ω))]))
  refine sq_le_mul_of_quad_nonneg (integral_nonneg_of_ae (hA_nonneg.mp (hB_pos.mono fun ω hBω hAω ↦
    div_nonneg hAω hBω.le))) fun t ↦ ?_
  have hint : 0 ≤ ∫ ω, (t ^ 2 * (A ω / B ω) - 2 * t * Real.sqrt (A ω) + B ω) ∂μ :=
    integral_nonneg_of_ae (hA_nonneg.mp (hB_pos.mono fun ω hBω hAω ↦ by
      dsimp only [Pi.zero_apply] at hAω ⊢
      linarith [weighted_sq_sub_eq (a := t) hAω hBω,
        sq_nonneg (t * Real.sqrt (A ω / B ω) - Real.sqrt (B ω))]))
  rw [integral_add (f := fun ω ↦ t ^ 2 * (A ω / B ω) - 2 * t * Real.sqrt (A ω)) (g := B)
      ((hAB_int.const_mul (t ^ 2)).sub (hsqrt.const_mul (2 * t))) hB_int,
    integral_sub (f := fun ω ↦ t ^ 2 * (A ω / B ω)) (g := fun ω ↦ 2 * t * Real.sqrt (A ω))
      (hAB_int.const_mul (t ^ 2)) (hsqrt.const_mul (2 * t)),
    integral_const_mul, integral_const_mul] at hint; linarith

/-- Square-root Jensen inequality: `∫ √X ≤ √(∫ X)` on a probability space. -/
theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nonneg : 0 ≤ᵐ[μ] X) (hX_int : Integrable X μ) :
    ∫ ω, Real.sqrt (X ω) ∂μ ≤ Real.sqrt (∫ ω, X ω ∂μ) := by
  have hcs := sq_integral_sqrt_div_le hX_nonneg (ae_of_all μ fun _ ↦ zero_lt_one)
    hX_int (integrable_const (1 : ℝ)) (by simpa using hX_int)
  simp only [div_one, integral_const, probReal_univ, smul_eq_mul, mul_one] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Markov high-probability convergence bound for `minGradNormSq` (`Main_Results.tex:308–310`). -/
theorem prob_minGradNormSq_le_of_sq_integral_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (gradient f)) {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} (hT : 1 ≤ T)
    (hw_meas : ∀ t ∈ Finset.Icc 1 T, Measurable (w t)) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hR_int : Integrable (fun ω ↦ Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2)) μ)
    (hbound : (∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2) ∂μ) ^ 2 ≤ M) :
    1 - δ ≤ μ.real {ω | minGradNormSq f (fun t ↦ w t ω) T ≤ M / ((T : ℝ) * δ ^ 2)} := by
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2
  let R : Ω → ℝ := fun ω ↦ Real.sqrt (S ω); let c : ℝ := M / ((T : ℝ) * δ ^ 2)
  let good : Set Ω := {ω | minGradNormSq f (fun t ↦ w t ω) T ≤ c}
  have hgood_meas : MeasurableSet good := by
    rw [show good = (⋂ t ∈ Finset.Icc 1 T, {ω | c < ‖gradient f (w t ω)‖ ^ 2})ᶜ by
      ext ω; simp only [good, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, not_forall,
        not_lt, minGradNormSq_def, hT, ↓reduceDIte, Finset.inf'_le_iff, exists_prop]]
    exact .compl (Finset.measurableSet_biInter (Finset.Icc 1 T) fun t ht ↦ measurableSet_lt
      measurable_const (((continuous_norm.comp hf).pow 2).measurable.comp (hw_meas t ht)))
  have hcompl_le : μ.real goodᶜ ≤ δ := by
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · have hR_nn : 0 ≤ᵐ[μ] R := ae_of_all μ fun _ ↦ Real.sqrt_nonneg _
      have hR0 : ∫ ω, R ω ∂μ = 0 :=
        le_antisymm (by nlinarith [integral_nonneg_of_ae hR_nn]) (integral_nonneg_of_ae hR_nn)
      have hnull : μ goodᶜ = 0 := measure_mono_null (fun ω hω ↦ by
        simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, c, zero_div] at hω
        exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hT) hω)
          (minGradNormSq_mul_le_sum f (fun t ↦ w t ω) hT))).ne')
        (ae_iff.mp ((integral_eq_zero_iff_of_nonneg_ae hR_nn hR_int).mp hR0))
      simp [measureReal_def, hnull, hδ.le]
    · have hε : 0 < Real.sqrt M / δ := div_pos (Real.sqrt_pos.mpr hMpos) hδ
      refine (measureReal_mono (s₁ := goodᶜ) (s₂ := {ω | Real.sqrt M / δ ≤ R ω})
        fun ω hω ↦ ?_).trans (le_of_mul_le_mul_left (calc
          (Real.sqrt M / δ) * μ.real {ω | Real.sqrt M / δ ≤ R ω} ≤ ∫ ω, R ω ∂μ :=
            mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ Real.sqrt_nonneg _)
              hR_int (Real.sqrt M / δ)
          _ ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hbound
          _ = (Real.sqrt M / δ) * δ := by field_simp [hδ.ne']) hε)
      simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have hTpos : (0 : ℝ) < T := by positivity
      rw [← Real.sqrt_sq hδ.le, ← Real.sqrt_div hM]
      exact Real.sqrt_le_sqrt (((mul_lt_mul_of_pos_left hω hTpos).trans_eq'
        (by simp only [c]; field_simp [hTpos.ne'])).trans_le
        (minGradNormSq_mul_le_sum f (fun t ↦ w t ω) hT)).le
  linarith [probReal_add_probReal_compl (μ := μ) hgood_meas]

end Papers.arxiv_2305_18471
