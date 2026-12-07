module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Ishizaki, Taichi Ichimura,
   Takahiro Kawaguchi, Yuichiro Yano, Yuko Hanado, "Higher-Order Allan Variance for Atomic
   Clocks of Arbitrary Order: Mathematical Foundation", arXiv:2302.05556 (v3),
   https://arxiv.org/abs/2302.05556, DOI: https://doi.org/10.1088/1681-7575/ad02fe. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Papers.arxiv_2302_05556.StateMatrix
public import TauCeti.Probability.BrownianMotion.TimeIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Iterated Brownian Integrals, Shifted Brownian Families, and Closed Gaussian Submodules

`L²` and pathwise theory of arbitrary-order iterated time integrals of mutually independent real
Brownian motions, increment shifts, cross-inner products, and closed Gaussian submodules for
atomic clock models (`arXiv:2302.05556v3`, `manuscript4.0.tex`).

## Main declarations

- `iteratedTimeIntegral_const_mul`, `iteratedTimeIntegral_add`, `shiftBrownian`,
  `isIndepPreBrownian_shiftBrownian`, `isIndepBrownian_shiftBrownian`.
- `iteratedBrownianL2`, `coeFn_iteratedBrownianL2`, `integral_iteratedBrownianL2`,
  `integral_iteratedTimeIntegral_brownian`, `inner_iteratedBrownianL2`, and orthogonality lemmas.
- `gaussianSpanSubmodule`, `hasGaussianLaw_of_mem_gaussianSpanSubmodule`,
  `hasGaussianLaw_pi_of_mem_gaussianSpanSubmodule`, `identDistrib_of_hasGaussianLaw_eq_crossMoment`.

## Source correspondence

Corresponds to `arXiv:2302.05556v3` (`manuscript4.0.tex`,
Sections II.A–II.B lines 220–415, Section III.B lines 521–665, and Section IV.B lines 997–1088).
-/

public section
noncomputable section
namespace Papers.arxiv_2302_05556

open Complex Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Scalar linearity and shift decomposition of `iteratedTimeIntegral` -/

/-- Scalar multiplication commutes with the $k$-fold iterated time integral. -/
theorem iteratedTimeIntegral_const_mul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedTimeIntegral k (fun s ↦ c * f s) t = c * iteratedTimeIntegral k f t := by
  induction k generalizing t with
  | zero => simp only [iteratedTimeIntegral_zero]
  | succ k ih => simp only [iteratedTimeIntegral_succ, ih, intervalIntegral.integral_const_mul]

/-- Time-shift Taylor-plus-increment expansion of `iteratedTimeIntegral k f (s + h)`. -/
theorem iteratedTimeIntegral_add {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) (s h : ℝ) :
    iteratedTimeIntegral k f (s + h) =
      (∑ l ∈ Finset.range (k + 1), h ^ l / (l.factorial : ℝ) * iteratedTimeIntegral (k - l) f s) +
        iteratedTimeIntegral k (fun r ↦ f (s + r) - f s) h := by
  cases k with
  | zero => simp [iteratedTimeIntegral_zero]
  | succ m =>
    rw [iteratedTimeIntegral_succ_eq_integral hf m (s + h)]
    have hker : Continuous fun u : ℝ ↦ (s + h - u) ^ m / (m.factorial : ℝ) * f u := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hker.intervalIntegrable 0 s) (hker.intervalIntegrable s (s + h))]
    have hI₁ : (∫ u in (0 : ℝ)..s, (s + h - u) ^ m / (m.factorial : ℝ) * f u) =
        ∑ l ∈ Finset.range (m + 1),
          h ^ l / (l.factorial : ℝ) * iteratedTimeIntegral (m + 1 - l) f s := by
      have hpt : (fun u : ℝ ↦ (s + h - u) ^ m / (m.factorial : ℝ) * f u) = fun u : ℝ ↦
          ∑ l ∈ Finset.range (m + 1), (h ^ l / (l.factorial : ℝ)) *
            ((s - u) ^ (m - l) / ((m - l).factorial : ℝ) * f u) := by
        ext u; rw [(by ring : s + h - u = h + (s - u)), add_pow, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hch : (m.choose l : ℝ) * (l.factorial : ℝ) * ((m - l).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlm
        field_simp; rw [← hch]; ring
      rw [hpt, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [intervalIntegral.integral_const_mul, (by omega : m + 1 - l = m - l + 1),
          ← iteratedTimeIntegral_succ_eq_integral hf (m - l) s]
      · exact fun l _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 s
    have hI₂ : (∫ u in s..(s + h), (s + h - u) ^ m / (m.factorial : ℝ) * f u) =
        h ^ (m + 1) / ((m + 1).factorial : ℝ) * iteratedTimeIntegral 0 f s +
          iteratedTimeIntegral (m + 1) (fun r ↦ f (s + r) - f s) h := by
      have hsh : (∫ u in s..(s + h), (s + h - u) ^ m / (m.factorial : ℝ) * f u) =
          ∫ r in (0 : ℝ)..h, (h - r) ^ m / (m.factorial : ℝ) * f (s + r) := by
        have hc := intervalIntegral.integral_comp_add_right
          (fun u : ℝ ↦ (s + h - u) ^ m / (m.factorial : ℝ) * f u) s (a := 0) (b := h)
        rw [zero_add, add_comm h s] at hc; rw [← hc]
        exact intervalIntegral.integral_congr fun r _ ↦ by
          rw [(by ring : s + h - (r + s) = h - r), add_comm r s]
      have hsp : (fun r : ℝ ↦ (h - r) ^ m / (m.factorial : ℝ) * f (s + r)) = fun r : ℝ ↦
          (h - r) ^ m / (m.factorial : ℝ) * f s +
            (h - r) ^ m / (m.factorial : ℝ) * (f (s + r) - f s) := by ext r; ring
      have hc_int : (∫ r in (0 : ℝ)..h, (h - r) ^ m / (m.factorial : ℝ) * f s) =
          h ^ (m + 1) / ((m + 1).factorial : ℝ) * f s := by
        have hsl := intervalIntegral.integral_comp_sub_left
          (fun v : ℝ ↦ v ^ m / (m.factorial : ℝ) * f s) h (a := 0) (b := h)
        rw [sub_self, sub_zero] at hsl
        rw [hsl, (by ext v; ring : (fun v : ℝ ↦ v ^ m / (m.factorial : ℝ) * f s) =
          fun v : ℝ ↦ (f s / (m.factorial : ℝ)) * v ^ m),
          intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
          sub_zero, Nat.factorial_succ, Nat.cast_mul]
        field_simp; push_cast; ring
      rw [hsh, hsp, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 h)
        ((by fun_prop : Continuous _).intervalIntegrable 0 h), hc_int, iteratedTimeIntegral_zero,
        ← iteratedTimeIntegral_succ_eq_integral (by fun_prop) m h]
    rw [hI₁, hI₂, Finset.sum_range_succ _ (m + 1), Nat.sub_self, add_assoc]

/-! ### 2. Shifted Brownian motion `shiftBrownian` -/

/-- Increment shift $(i, r, \omega) \mapsto W_i(t_0 + r, \omega) - W_i(t_0, \omega)$. -/
def shiftBrownian {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (i : ι) (r : ℝ≥0) (ω : Ω) : ℝ :=
  W i (t₀ + r) ω - W i t₀ ω

theorem shiftBrownian_def {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) :
    shiftBrownian W t₀ = fun i r ω ↦ W i (t₀ + r) ω - W i t₀ ω := by rfl

@[simp, grind =]
theorem shiftBrownian_apply {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (i : ι) (r : ℝ≥0)
    (ω : Ω) : shiftBrownian W t₀ i r ω = W i (t₀ + r) ω - W i t₀ ω := by rfl

/-- At elapsed time $0$, a shifted process evaluates to $0$. -/
@[grind =]
theorem shiftBrownian_eval_zero {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (i : ι) (ω : Ω) :
    shiftBrownian W t₀ i 0 ω = 0 := by simp [shiftBrownian_apply]

/-- Iterated shifting of a family of processes adds the shift times. -/
theorem shiftBrownian_shiftBrownian {ι Ω : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) :
    shiftBrownian (shiftBrownian W s) t = shiftBrownian W (s + t) := by
  ext i r ω; simp only [shiftBrownian_apply, add_assoc]; ring

/-- Shifting an `IsIndepPreBrownian` family by $t_0 \ge 0$ preserves `IsIndepPreBrownian`. -/
theorem isIndepPreBrownian_shiftBrownian {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P) (t₀ : ℝ≥0) :
    IsIndepPreBrownian (shiftBrownian W t₀) P :=
  ⟨hW.isProbabilityMeasure, fun i ↦ (hW.coord i).shift t₀,
    hW.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) (r : ℝ≥0) ↦ f (t₀ + r) - f t₀) (fun _ ↦ by fun_prop)⟩

/-- Shifting an `IsIndepBrownian` family by $t_0 \ge 0$ preserves `IsIndepBrownian`. -/
theorem isIndepBrownian_shiftBrownian {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepBrownian W P) (t₀ : ℝ≥0) :
    IsIndepBrownian (shiftBrownian W t₀) P :=
  ⟨isIndepPreBrownian_shiftBrownian hW.toIsIndepPreBrownian t₀,
    fun i ↦ ((hW.coord_isBrownianReal i).shift t₀).cont⟩

/-! ### 3. `L²(P)` iterated Brownian integral and inner products -/

/-- Native $L^2(P)$ $k$-fold iterated Bochner integral of a pre-Brownian motion `B`. -/
def iteratedBrownianL2 {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) : ℕ → ℝ → Lp ℝ 2 P
  | 0, t => hB.toL2 t.toNNReal
  | k + 1, t => ∫ s in (0 : ℝ)..t, iteratedBrownianL2 hB k s

theorem iteratedBrownianL2_def {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (k : ℕ) : iteratedBrownianL2 hB k =
      (fun (g : ℝ → Lp ℝ 2 P) t ↦ ∫ s in (0 : ℝ)..t, g s)^[k] (fun t ↦ hB.toL2 t.toNNReal) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; ext t; rw [iteratedBrownianL2, ih]

@[simp, grind =]
theorem iteratedBrownianL2_zero {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (t : ℝ) : iteratedBrownianL2 hB 0 t = hB.toL2 t.toNNReal := by rfl

@[simp, grind =]
theorem iteratedBrownianL2_succ {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (k : ℕ) (t : ℝ) :
    iteratedBrownianL2 hB (k + 1) t = ∫ s in (0 : ℝ)..t, iteratedBrownianL2 hB k s := by rfl

/-- For every positive integration order $k \ge 1$, `iteratedBrownianL2 hB k 0 = 0`. -/
theorem iteratedBrownianL2_eval_zero_of_pos {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) {k : ℕ} (hk : 1 ≤ k) :
    iteratedBrownianL2 hB k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [iteratedBrownianL2_succ]

/-- Continuity of `t ↦ iteratedBrownianL2 hB k t` from `ℝ` into `Lp ℝ 2 P`. -/
theorem continuous_iteratedBrownianL2 {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (k : ℕ) :
    Continuous (iteratedBrownianL2 hB k) := by
  induction k with
  | zero => exact hB.continuous_toL2_toNNReal
  | succ k ih =>
    change Continuous fun u ↦ ∫ s in (0 : ℝ)..u, iteratedBrownianL2 hB k s
    exact continuous_iff_continuousAt.mpr fun u ↦
      (ih.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt

private lemma tendsto_leftRiemannSum_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1),
        (t / ((n : ℝ) + 1)) • f ((i : ℝ) * t / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  rw [Metric.tendsto_atTop]; intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hf.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * t)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) * t / ((n : ℝ) + 1)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a (n + 1) = t := by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp
  have hmono : Monotone a := fun i j hij ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) ht) hn1.le
  have hstep (i : ℕ) : a (i + 1) - a i = t / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : t / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn1]
    have h1 : t / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ s in (0 : ℝ)..t, f s =
      ∑ i ∈ Finset.range (n + 1), ∫ s in a i..a (i + 1), f s := by
    rw [← ha0, ← haN]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      fun i _ ↦ hf.intervalIntegrable (a i) (a (i + 1))).symm
  have hsum_int : ∑ i ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) • f (a i) =
      ∑ i ∈ Finset.range (n + 1), ∫ _ in a i..a (i + 1), f (a i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const, hstep i]
  rw [dist_eq_norm, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a i..a (i + 1), f (a i)) - ∫ s in a i..a (i + 1), f s‖ ≤
        (t / ((n : ℝ) + 1)) * (ε / (2 * t)) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ai : a i ≤ a (i + 1) := hmono (Nat.le_succ i)
    have hait : a (i + 1) ≤ t := haN ▸ hmono (Finset.mem_range.mp hi)
    have hai0 : 0 ≤ a i := ha0 ▸ hmono (Nat.zero_le i)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i + 1))
      (f := fun s ↦ f (a i) - f s) (C := ε / (2 * t)) fun s hs ↦ by
        rw [uIoc_of_le hle_ai] at hs
        have hdist : dist (a i) s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
          linarith [sub_le_sub_right hs.2 (a i), hstep i, hstep_lt]
        rw [← dist_eq_norm]
        exact (hδ (a i) ⟨hai0, hle_ai.trans hait⟩ s ⟨hai0.trans hs.1.le, hs.2.trans hait⟩ hdist).le
    rw [abs_of_nonneg (sub_nonneg.mpr hle_ai), hstep i] at hnorm; linarith
  calc ‖∑ i ∈ Finset.range (n + 1),
        ((∫ _ in a i..a (i + 1), f (a i)) - ∫ s in a i..a (i + 1), f s)‖
      ≤ ∑ i ∈ Finset.range (n + 1),
          ‖(∫ _ in a i..a (i + 1), f (a i)) - ∫ s in a i..a (i + 1), f s‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) * (ε / (2 * t)) :=
        Finset.sum_le_sum hcell
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
    _ < ε := half_lt_self hε

private lemma lp_coeFn_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    (f : ι → Lp ℝ 2 P) : ⇑(∑ i ∈ s, f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, ⇑(f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa using hω
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact hadd.trans (congrArg (⇑(f a) ω + ·) hih)

/-- Almost-sure agreement of `iteratedBrownianL2` and `iteratedTimeIntegral` for $t \ge 0$. -/
theorem coeFn_iteratedBrownianL2 {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsBrownianReal B P) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ⇑(iteratedBrownianL2 hB.toIsPreBrownianReal k t) =ᵐ[P]
      fun ω ↦ iteratedTimeIntegral k (fun s ↦ B s.toNNReal ω) t := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  induction k generalizing t with
  | zero =>
    simpa only [iteratedBrownianL2_zero, iteratedTimeIntegral_zero] using
      hB.toIsPreBrownianReal.coeFn_toL2 t.toNNReal
  | succ k ih =>
    let g : ℝ → Lp ℝ 2 P := iteratedBrownianL2 hB.toIsPreBrownianReal k
    let S : ℕ → Lp ℝ 2 P := fun n ↦
      ∑ i ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) • g ((i : ℝ) * t / ((n : ℝ) + 1))
    have hlim : Tendsto S atTop (𝓝 (iteratedBrownianL2 hB.toIsPreBrownianReal (k + 1) t)) := by
      rw [iteratedBrownianL2_succ]
      exact tendsto_leftRiemannSum_of_continuous
        (continuous_iteratedBrownianL2 hB.toIsPreBrownianReal k) ht
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hS_ae : ∀ n : ℕ, ⇑(S n) =ᵐ[P] fun ω ↦ ∑ i ∈ Finset.range (n + 1),
        (t / ((n : ℝ) + 1)) *
          iteratedTimeIntegral k (fun s ↦ B s.toNNReal ω) ((i : ℝ) * t / ((n : ℝ) + 1)) := by
      intro n
      have hterm : ∀ i : ℕ,
          ⇑((t / ((n : ℝ) + 1)) • g ((i : ℝ) * t / ((n : ℝ) + 1))) =ᵐ[P] fun ω ↦
            (t / ((n : ℝ) + 1)) * iteratedTimeIntegral k (fun s ↦ B s.toNNReal ω)
              ((i : ℝ) * t / ((n : ℝ) + 1)) := fun i ↦ by
        filter_upwards [Lp.coeFn_smul (t / ((n : ℝ) + 1)) (g ((i : ℝ) * t / ((n : ℝ) + 1))),
          ih (by positivity : 0 ≤ (i : ℝ) * t / ((n : ℝ) + 1))] with ω hsmul hih
        dsimp only [g] at hsmul; rw [hsmul, Pi.smul_apply, smul_eq_mul, hih]
      filter_upwards [lp_coeFn_sum (Finset.range (n + 1))
        (fun i ↦ (t / ((n : ℝ) + 1)) • g ((i : ℝ) * t / ((n : ℝ) + 1))),
        ae_all_iff.mpr hterm] with ω hsum hterms
      dsimp only [S]; rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ hterms i
    filter_upwards [hB.cont, hφ_ae, ae_all_iff.mpr hS_ae] with ω hcont hω_L2 hω_S
    have hcont_k : Continuous (iteratedTimeIntegral k (fun s ↦ B s.toNNReal ω)) :=
      continuous_iteratedTimeIntegral (hcont.comp continuous_real_toNNReal) k
    have hpath : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), (t / ((n : ℝ) + 1)) *
          iteratedTimeIntegral k (fun s ↦ B s.toNNReal ω) ((i : ℝ) * t / ((n : ℝ) + 1)))
        atTop (𝓝 (iteratedTimeIntegral (k + 1) (fun s ↦ B s.toNNReal ω) t)) := by
      rw [iteratedTimeIntegral_succ]
      simpa only [smul_eq_mul] using tendsto_leftRiemannSum_of_continuous hcont_k ht
    have hsub_L2 : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (φ m + 1), (t / ((φ m : ℝ) + 1)) *
          iteratedTimeIntegral k (fun s ↦ B s.toNNReal ω) ((i : ℝ) * t / ((φ m : ℝ) + 1)))
        atTop (𝓝 (⇑(iteratedBrownianL2 hB.toIsPreBrownianReal (k + 1) t) ω)) := by
      simpa only [hω_S] using hω_L2
    exact tendsto_nhds_unique hsub_L2 (hpath.comp hφ_mono.tendsto_atTop)

private lemma inner_oneL2_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (g : Lp ℝ 2 P) :
    ⟪(memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)), g⟫_ℝ = ∫ ω, ⇑g ω ∂P := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ω hω
  simp only [RCLike.inner_apply, conj_trivial]; rw [hω, mul_one]

/-- Every $L^2(P)$ iterated Brownian integral has expectation zero. -/
theorem integral_iteratedBrownianL2 {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (k : ℕ) (t : ℝ) :
    ∫ ω, ⇑(iteratedBrownianL2 hB k t) ω ∂P = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [← inner_oneL2_eq_integral]
  induction k generalizing t with
  | zero =>
    rw [inner_oneL2_eq_integral, iteratedBrownianL2_zero,
      integral_congr_ae (hB.coeFn_toL2 t.toNNReal)]; exact hB.integral_eval t.toNNReal
  | succ k ih =>
    let oneL2 : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))
    rw [iteratedBrownianL2_succ]
    change (innerSL ℝ oneL2) (∫ s in (0 : ℝ)..t, iteratedBrownianL2 hB k s) = 0
    rw [← (innerSL ℝ oneL2).intervalIntegral_comp_comm
      ((continuous_iteratedBrownianL2 hB k).intervalIntegrable 0 t)]
    simp only [innerSL_apply_apply, oneL2, ih, intervalIntegral.integral_zero]

/-- Every pathwise iterated Brownian integral has expectation zero for $t \ge 0$. -/
theorem integral_iteratedTimeIntegral_brownian {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsBrownianReal B P) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, iteratedTimeIntegral k (fun s ↦ B s.toNNReal ω) t ∂P = 0 := by
  rw [← integral_congr_ae (coeFn_iteratedBrownianL2 hB k ht), integral_iteratedBrownianL2]

private lemma inner_iteratedBrownianL2_zero_left {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) (b : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ⟪iteratedBrownianL2 hB 0 t, iteratedBrownianL2 hB b s⟫_ℝ =
      (((b + 1).factorial : ℝ))⁻¹ * s ^ (b + 1) := by
  induction b generalizing s with
  | zero =>
    rw [iteratedBrownianL2_zero, iteratedBrownianL2_zero, hB.inner_toL2,
      min_eq_right (Real.toNNReal_mono hst), Real.coe_toNNReal s hs]; simp
  | succ b ih =>
    rw [iteratedBrownianL2_succ]
    change (innerSL ℝ (iteratedBrownianL2 hB 0 t))
      (∫ u in (0 : ℝ)..s, iteratedBrownianL2 hB b u) = _
    rw [← (innerSL ℝ (iteratedBrownianL2 hB 0 t)).intervalIntegral_comp_comm
      ((continuous_iteratedBrownianL2 hB b).intervalIntegrable 0 s)]
    simp only [innerSL_apply_apply]
    have hcongr : (∫ u in (0 : ℝ)..s, ⟪iteratedBrownianL2 hB 0 t, iteratedBrownianL2 hB b u⟫_ℝ) =
        ∫ u in (0 : ℝ)..s, (((b + 1).factorial : ℝ))⁻¹ * u ^ (b + 1) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hs] at hu; exact ih hu.1 (hu.2.trans hst)
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (by omega : b + 1 + 1 ≠ 0), sub_zero, Nat.factorial_succ (b + 1), Nat.cast_mul]
    field_simp; push_cast; ring

/-- Closed-form $L^2(P)$ inner product of $a$-fold and $b$-fold iterated Brownian integrals. -/
theorem inner_iteratedBrownianL2 {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (a b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ⟪iteratedBrownianL2 hB a t, iteratedBrownianL2 hB b t⟫_ℝ =
      (((a.factorial * b.factorial * (a + b + 1) : ℕ) : ℝ))⁻¹ * t ^ (a + b + 1) := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b t with
  | ind n ih =>
    subst hsum
    cases a with
    | zero =>
      rw [inner_iteratedBrownianL2_zero_left hB b ht le_rfl]
      have hfac : (b + 1).factorial = 1 * b.factorial * (0 + b + 1) := by
        rw [Nat.factorial_succ]; ring
      simp only [Nat.factorial_zero, zero_add, hfac]
    | succ a' =>
      cases b with
      | zero =>
        rw [real_inner_comm, inner_iteratedBrownianL2_zero_left hB (a' + 1) ht le_rfl]
        have hfac : (a' + 1 + 1).factorial = (a' + 1).factorial * 1 * (a' + 1 + 0 + 1) := by
          rw [Nat.factorial_succ (a' + 1)]; ring
        simp only [Nat.factorial_zero, add_zero, hfac]
      | succ b' =>
        let F : ℝ → ℝ :=
          fun u ↦ ⟪iteratedBrownianL2 hB (a' + 1) u, iteratedBrownianL2 hB (b' + 1) u⟫_ℝ
        let F' : ℝ → ℝ := fun u ↦
          ⟪iteratedBrownianL2 hB (a' + 1) u, iteratedBrownianL2 hB b' u⟫_ℝ +
            ⟪iteratedBrownianL2 hB a' u, iteratedBrownianL2 hB (b' + 1) u⟫_ℝ
        have hderiv : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt F (F' u) u := fun u _ ↦
          ((continuous_iteratedBrownianL2 hB a').integral_hasStrictDerivAt 0 u).hasDerivAt.inner ℝ
            ((continuous_iteratedBrownianL2 hB b').integral_hasStrictDerivAt 0 u).hasDerivAt
        have hF'_cont : Continuous F' :=
          ((continuous_iteratedBrownianL2 hB (a' + 1)).inner
            (continuous_iteratedBrownianL2 hB b')).add
            ((continuous_iteratedBrownianL2 hB a').inner
              (continuous_iteratedBrownianL2 hB (b' + 1)))
        have hftc :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF'_cont.intervalIntegrable 0 t)
        have hF0 : F 0 = 0 := by simp [F]
        rw [hF0, sub_zero] at hftc; change F t = _; rw [← hftc]
        let c₁ : ℝ := ((((a' + 1).factorial * b'.factorial * (a' + 1 + b' + 1) : ℕ) : ℝ))⁻¹
        let c₂ : ℝ := (((a'.factorial * (b' + 1).factorial * (a' + (b' + 1) + 1) : ℕ) : ℝ))⁻¹
        have hcongr :
            (∫ u in (0 : ℝ)..t, F' u) = ∫ u in (0 : ℝ)..t, (c₁ + c₂) * u ^ (a' + b' + 2) := by
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le ht] at hu; dsimp only [F', c₁, c₂]
          rw [ih (a' + 1 + b') (by omega) (a' + 1) b' hu.1 rfl,
            ih (a' + (b' + 1)) (by omega) a' (b' + 1) hu.1 rfl,
            (by omega : a' + 1 + b' + 1 = a' + b' + 2),
            (by omega : a' + (b' + 1) + 1 = a' + b' + 2), add_mul]
        rw [hcongr, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (by omega : a' + b' + 2 + 1 ≠ 0), sub_zero]
        dsimp only [c₁, c₂]
        rw [(by omega : a' + 1 + b' + 1 = a' + b' + 2),
          (by omega : a' + (b' + 1) + 1 = a' + b' + 2),
          (by omega : (a' + 1) + (b' + 1) + 1 = a' + b' + 3),
          (by omega : a' + b' + 2 + 1 = a' + b' + 3)]
        simp only [Nat.factorial_succ a', Nat.factorial_succ b', Nat.cast_mul]
        field_simp; push_cast; ring

/-- Orthogonality of `toL2` on $[0, s] \times [0, t]$ propagates to all iterated integrals. -/
theorem inner_iteratedBrownianL2_eq_zero_of_toL2 {Ω : Type*} [MeasurableSpace Ω]
    {B₁ B₂ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h0 : ∀ u ∈ Icc (0 : ℝ) s, ∀ v ∈ Icc (0 : ℝ) t,
      ⟪hB₁.toL2 u.toNNReal, hB₂.toL2 v.toNNReal⟫_ℝ = 0)
    (a b : ℕ) : ⟪iteratedBrownianL2 hB₁ a s, iteratedBrownianL2 hB₂ b t⟫_ℝ = 0 := by
  induction a generalizing s with
  | zero =>
    have h0_s : ∀ v ∈ Icc (0 : ℝ) t, ⟪hB₁.toL2 s.toNNReal, hB₂.toL2 v.toNNReal⟫_ℝ = 0 :=
      fun v hv ↦ h0 s ⟨hs, le_rfl⟩ v hv
    clear h0 hs
    induction b generalizing t with
    | zero => exact h0_s t ⟨ht, le_rfl⟩
    | succ b ihb =>
      rw [iteratedBrownianL2_succ]
      change (innerSL ℝ (iteratedBrownianL2 hB₁ 0 s))
        (∫ v in (0 : ℝ)..t, iteratedBrownianL2 hB₂ b v) = 0
      rw [← (innerSL ℝ (iteratedBrownianL2 hB₁ 0 s)).intervalIntegral_comp_comm
        ((continuous_iteratedBrownianL2 hB₂ b).intervalIntegrable 0 t)]
      refine (intervalIntegral.integral_congr fun v hv ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ht] at hv; exact ihb hv.1 fun w hw ↦ h0_s w ⟨hw.1, hw.2.trans hv.2⟩
  | succ a iha =>
    rw [iteratedBrownianL2_succ, real_inner_comm]
    change (innerSL ℝ (iteratedBrownianL2 hB₂ b t))
      (∫ u in (0 : ℝ)..s, iteratedBrownianL2 hB₁ a u) = 0
    rw [← (innerSL ℝ (iteratedBrownianL2 hB₂ b t)).intervalIntegral_comp_comm
      ((continuous_iteratedBrownianL2 hB₁ a).intervalIntegrable 0 s)]
    refine (intervalIntegral.integral_congr fun u hu ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hs] at hu; change ⟪iteratedBrownianL2 hB₂ b t, iteratedBrownianL2 hB₁ a u⟫_ℝ = 0
    rw [real_inner_comm]; exact iha hu.1 fun w hw v hv ↦ h0 w ⟨hw.1, hw.2.trans hu.2⟩ v hv

private lemma toL2_shift {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (t₀ v : ℝ≥0) :
    (hB.shift t₀).toL2 v = hB.toL2 (t₀ + v) - hB.toL2 t₀ := by
  rw [Lp.ext_iff]
  filter_upwards [(hB.shift t₀).coeFn_toL2 v, Lp.coeFn_sub (hB.toL2 (t₀ + v)) (hB.toL2 t₀),
    hB.coeFn_toL2 (t₀ + v), hB.coeFn_toL2 t₀] with ω h1 h2 h3 h4
  simp only [h1, h2, Pi.sub_apply, h3, h4]

private lemma inner_toL2_coord_of_ne {ι Ω : Type*} [MeasurableSpace Ω] {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsIndepPreBrownian W P) {i j : ι} (hij : i ≠ j) (u v : ℝ≥0) :
    ⟪(hW.coord i).toL2 u, (hW.coord j).toL2 v⟫_ℝ = 0 := by
  have := hW.isProbabilityMeasure; rw [L2.inner_def]
  have hcongr : (fun ω ↦ ⟪⇑((hW.coord i).toL2 u) ω, ⇑((hW.coord j).toL2 v) ω⟫_ℝ) =ᵐ[P]
      fun ω ↦ W i u ω * W j v ω := by
    filter_upwards [(hW.coord i).coeFn_toL2 u, (hW.coord j).coeFn_toL2 v] with ω hi hj
    simp only [RCLike.inner_apply, conj_trivial]; rw [hi, hj, mul_comm]
  have hind : IndepFun (W i u) (W j v) P :=
    (hW.iIndepFun.indepFun hij).comp (measurable_pi_apply u) (measurable_pi_apply v)
  rw [integral_congr_ae hcongr, hind.integral_fun_mul_eq_mul_integral
    ((hW.coord i).aemeasurable u).aestronglyMeasurable
    ((hW.coord j).aemeasurable v).aestronglyMeasurable, (hW.coord i).integral_eval u, zero_mul]

/-- Distinct coordinates of `IsIndepPreBrownian` have orthogonal iterated integrals. -/
theorem inner_iteratedBrownianL2_of_ne {ι Ω : Type*} [MeasurableSpace Ω] {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsIndepPreBrownian W P) {i j : ι} (hij : i ≠ j) (a b : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪iteratedBrownianL2 (hW.coord i) a s, iteratedBrownianL2 (hW.coord j) b t⟫_ℝ = 0 :=
  inner_iteratedBrownianL2_eq_zero_of_toL2 (hW.coord i) (hW.coord j) hs ht
    (fun u _ v _ ↦ inner_toL2_coord_of_ne hW hij u.toNNReal v.toNNReal) a b

/-- Distinct shifted coordinates of `IsIndepPreBrownian` have orthogonal iterated integrals. -/
theorem inner_iteratedBrownianL2_shift_of_ne {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P) {i j : ι} (hij : i ≠ j)
    (t₁ t₂ : ℝ≥0) (a b : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪iteratedBrownianL2 ((hW.coord i).shift t₁) a s,
      iteratedBrownianL2 ((hW.coord j).shift t₂) b t⟫_ℝ = 0 := by
  refine inner_iteratedBrownianL2_eq_zero_of_toL2 ((hW.coord i).shift t₁) ((hW.coord j).shift t₂)
    hs ht (fun u _ v _ ↦ ?_) a b
  rw [toL2_shift (hW.coord i), toL2_shift (hW.coord j), inner_sub_left, inner_sub_right,
    inner_sub_right, inner_toL2_coord_of_ne hW hij, inner_toL2_coord_of_ne hW hij,
    inner_toL2_coord_of_ne hW hij, inner_toL2_coord_of_ne hW hij]; ring

/-- Unshifted coordinate `i` and shifted coordinate `j` (`i ≠ j`) have orthogonal integrals. -/
theorem inner_iteratedBrownianL2_shift_right_of_ne {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P) {i j : ι} (hij : i ≠ j)
    (t₂ : ℝ≥0) (a b : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪iteratedBrownianL2 (hW.coord i) a s,
      iteratedBrownianL2 ((hW.coord j).shift t₂) b t⟫_ℝ = 0 := by
  refine inner_iteratedBrownianL2_eq_zero_of_toL2 (hW.coord i) ((hW.coord j).shift t₂) hs ht
    (fun u _ v _ ↦ ?_) a b
  rw [toL2_shift (hW.coord j), inner_sub_right, inner_toL2_coord_of_ne hW hij,
    inner_toL2_coord_of_ne hW hij, sub_zero]

/-- Shifted coordinate `i` and unshifted coordinate `j` (`i ≠ j`) have orthogonal integrals. -/
theorem inner_iteratedBrownianL2_shift_left_of_ne {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P) {i j : ι} (hij : i ≠ j)
    (t₁ : ℝ≥0) (a b : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ⟪iteratedBrownianL2 ((hW.coord i).shift t₁) a s,
      iteratedBrownianL2 (hW.coord j) b t⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_iteratedBrownianL2_shift_right_of_ne hW hij.symm t₁ b a ht hs

/-- Iterated integrals up to $s \le t_0$ are orthogonal to post-$t_0$ increment integrals. -/
theorem inner_iteratedBrownianL2_shift_of_le {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    {s : ℝ} {t₀ : ℝ≥0} {h : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t₀) (hh : 0 ≤ h) (a b : ℕ) :
    ⟪iteratedBrownianL2 hB a s, iteratedBrownianL2 (hB.shift t₀) b h⟫_ℝ = 0 := by
  refine inner_iteratedBrownianL2_eq_zero_of_toL2 hB (hB.shift t₀) hs0 hh (fun u hu v _ ↦ ?_) a b
  have hut₀ : u.toNNReal ≤ t₀ := Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hst)
  rw [toL2_shift hB, inner_sub_right, hB.inner_toL2, hB.inner_toL2,
    min_eq_left (hut₀.trans le_self_add), min_eq_left hut₀, sub_self]

/-- Iterated integrals of increments over non-overlapping intervals ($t_1 + h_1 \le t_2$) vanish. -/
theorem inner_iteratedBrownianL2_shift_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    {t₁ t₂ : ℝ≥0} {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hdisj : (t₁ : ℝ) + h₁ ≤ t₂)
    (a b : ℕ) :
    ⟪iteratedBrownianL2 (hB.shift t₁) a h₁, iteratedBrownianL2 (hB.shift t₂) b h₂⟫_ℝ = 0 := by
  refine inner_iteratedBrownianL2_eq_zero_of_toL2 (hB.shift t₁) (hB.shift t₂) hh₁ hh₂
    (fun u hu v _ ↦ ?_) a b
  have ht₁u_t₂ : t₁ + u.toNNReal ≤ t₂ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal u hu.1]; linarith [hu.2, hdisj]
  have ht₁_t₂ : t₁ ≤ t₂ := le_self_add.trans ht₁u_t₂
  rw [toL2_shift hB, toL2_shift hB, inner_sub_left, inner_sub_right, inner_sub_right,
    hB.inner_toL2, hB.inner_toL2, hB.inner_toL2, hB.inner_toL2,
    min_eq_left (ht₁u_t₂.trans le_self_add), min_eq_left ht₁u_t₂,
    min_eq_left (ht₁_t₂.trans le_self_add), min_eq_left ht₁_t₂]; ring

/-! ### 4. Closed Gaussian submodule and centered vector `IdentDistrib` -/

/-- Closed $L^2(P)$ linear span of all coordinate evaluations `(hW.coord i).toL2 u`. -/
def gaussianSpanSubmodule {ι Ω : Type*} [MeasurableSpace Ω] {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsIndepPreBrownian W P) : Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ
    { z : Lp ℝ 2 P | ∃ (i : ι) (u : ℝ≥0), z = (hW.coord i).toL2 u }).topologicalClosure

theorem gaussianSpanSubmodule_def {ι Ω : Type*} [MeasurableSpace Ω] {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsIndepPreBrownian W P) : gaussianSpanSubmodule hW =
      (Submodule.span ℝ
        { z : Lp ℝ 2 P | ∃ (i : ι) (u : ℝ≥0), z = (hW.coord i).toL2 u }).topologicalClosure := by
  rfl

/-- Every coordinate evaluation `(hW.coord i).toL2 u` belongs to `gaussianSpanSubmodule hW`. -/
theorem toL2_mem_gaussianSpanSubmodule {ι Ω : Type*} [MeasurableSpace Ω] {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsIndepPreBrownian W P) (i : ι) (u : ℝ≥0) :
    (hW.coord i).toL2 u ∈ gaussianSpanSubmodule hW :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, u, rfl⟩)

private lemma mem_closedSubmodule_intervalIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Submodule ℝ (Lp ℝ 2 P)} (hS : IsClosed (S : Set (Lp ℝ 2 P)))
    {f : ℝ → Lp ℝ 2 P} (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t)
    (hmem : ∀ s ∈ Icc (0 : ℝ) t, f s ∈ S) : (∫ s in (0 : ℝ)..t, f s) ∈ S := by
  refine hS.mem_of_tendsto (tendsto_leftRiemannSum_of_continuous hf ht)
    (Filter.Eventually.of_forall fun n ↦
      S.sum_mem fun j hj ↦ S.smul_mem _ (hmem _ ⟨by positivity, ?_⟩))
  have hj_lt : j < n + 1 := Finset.mem_range.mp hj
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hj_le : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj_lt.le
  nlinarith

/-- Every `iteratedBrownianL2 (hW.coord i) k t` ($t \ge 0$) is in `gaussianSpanSubmodule hW`. -/
theorem iteratedBrownianL2_mem_gaussianSpanSubmodule {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P) (i : ι) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    iteratedBrownianL2 (hW.coord i) k t ∈ gaussianSpanSubmodule hW := by
  induction k generalizing t with
  | zero => exact toL2_mem_gaussianSpanSubmodule hW i t.toNNReal
  | succ k ih =>
    rw [iteratedBrownianL2_succ]
    exact mem_closedSubmodule_intervalIntegral (Submodule.isClosed_topologicalClosure _)
      (continuous_iteratedBrownianL2 (hW.coord i) k) ht fun s hs ↦ ih hs.1

/-- Every shifted `iteratedBrownianL2 ((hW.coord i).shift t₀) k t` ($t \ge 0$) is in the span. -/
theorem iteratedBrownianL2_shift_mem_gaussianSpanSubmodule {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P) (i : ι) (t₀ : ℝ≥0)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedBrownianL2 ((hW.coord i).shift t₀) k t ∈ gaussianSpanSubmodule hW := by
  induction k generalizing t with
  | zero =>
    rw [iteratedBrownianL2_zero, toL2_shift (hW.coord i)]
    exact (gaussianSpanSubmodule hW).sub_mem
      (toL2_mem_gaussianSpanSubmodule hW i (t₀ + t.toNNReal))
      (toL2_mem_gaussianSpanSubmodule hW i t₀)
  | succ k ih =>
    rw [iteratedBrownianL2_succ]
    exact mem_closedSubmodule_intervalIntegral (Submodule.isClosed_topologicalClosure _)
      (continuous_iteratedBrownianL2 ((hW.coord i).shift t₀) k) ht fun s hs ↦ ih hs.1

private lemma integral_eq_zero_of_mem_gaussianSpanSubmodule {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P) {z : Lp ℝ 2 P}
    (hz : z ∈ gaussianSpanSubmodule hW) : ∫ ω, ⇑z ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  let oneL2 : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))
  rw [← inner_oneL2_eq_integral]
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ oneL2
  have hspan : Submodule.span ℝ { x : Lp ℝ 2 P | ∃ (i : ι) (u : ℝ≥0), x = (hW.coord i).toL2 u } ≤
      LinearMap.ker L.toLinearMap := by
    rw [Submodule.span_le]; rintro x ⟨i, u, rfl⟩; change ⟪oneL2, (hW.coord i).toL2 u⟫_ℝ = 0
    rw [inner_oneL2_eq_integral, integral_congr_ae ((hW.coord i).coeFn_toL2 u)]
    exact (hW.coord i).integral_eval u
  exact (isClosed_eq L.continuous continuous_const).closure_subset_iff.mpr hspan hz

private lemma hasGaussianLaw_of_mem_span_toL2 {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P) {g : Lp ℝ 2 P}
    (hg : g ∈ Submodule.span ℝ { x : Lp ℝ 2 P | ∃ (i : ι) (u : ℝ≥0), x = (hW.coord i).toL2 u }) :
    HasGaussianLaw (⇑g) P := by
  have := hW.isProbabilityMeasure; classical
  obtain ⟨n, c, q, rfl⟩ := Submodule.mem_span_set'.mp hg
  choose idx u hq using fun k : Fin n ↦ (q k).2
  let p : Fin n → ι × ℝ≥0 := fun k ↦ (idx k, u k)
  let J : Finset (ι × ℝ≥0) := Finset.univ.image p
  let L : (J → ℝ) →L[ℝ] ℝ := ∑ k : Fin n, c k • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : J ↦ ℝ) ⟨p k, Finset.mem_image_of_mem p (Finset.mem_univ k)⟩
  refine ((hW.isGaussianProcess_uncurry.hasGaussianLaw J).map_fun L).congr ?_
  have hterm : ∀ k : Fin n, ⇑(c k • (q k : Lp ℝ 2 P)) =ᵐ[P] fun ω ↦ c k * W (p k).1 (p k).2 ω :=
    fun k ↦ by
      rw [hq k]; dsimp only [p]
      filter_upwards [Lp.coeFn_smul (c k) ((hW.coord (idx k)).toL2 (u k)),
        (hW.coord (idx k)).coeFn_toL2 (u k)] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [lp_coeFn_sum Finset.univ (fun k : Fin n ↦ c k • (q k : Lp ℝ 2 P)),
    ae_all_iff.mpr hterm] with ω hsum hterms
  rw [hsum]; simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ (hterms k).symm

/-- Every element of `gaussianSpanSubmodule hW` has a centered real Gaussian law under `P`. -/
theorem hasGaussianLaw_of_mem_gaussianSpanSubmodule {ι Ω : Type*} [MeasurableSpace Ω]
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P)
    {z : Lp ℝ 2 P} (hz : z ∈ gaussianSpanSubmodule hW) : HasGaussianLaw (⇑z) P := by
  have := hW.isProbabilityMeasure
  obtain ⟨g, hg_mem, hg_lim⟩ := mem_closure_iff_seq_limit.mp hz
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg_lim).exists_seq_tendsto_ae
  let Z_seq : ℕ → Ω → ℝ := fun m ↦ ⇑(g (φ m))
  have hG : ∀ m, HasGaussianLaw (Z_seq m) P :=
    fun m ↦ hasGaussianLaw_of_mem_span_toL2 hW (hg_mem (φ m))
  have hmean : ∀ m, P[Z_seq m] = 0 := fun m ↦ integral_eq_zero_of_mem_gaussianSpanSubmodule hW
    (Submodule.le_topologicalClosure _ (hg_mem (φ m)))
  have hvar_eq : ∀ m, Var[Z_seq m; P] = ‖g (φ m)‖ ^ 2 := fun m ↦ by
    rw [variance_eq_integral (hG m).aemeasurable, hmean m]; simp only [sub_zero]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hvar : Tendsto (fun m ↦ Var[Z_seq m; P]) atTop (𝓝 (‖z‖ ^ 2)) := by
    simp_rw [hvar_eq]
    exact ((continuous_norm.pow 2).tendsto z).comp (hg_lim.comp hφ_mono.tendsto_atTop)
  have hZ_ae : AEMeasurable (⇑z) P := (Lp.aestronglyMeasurable z).aemeasurable
  have : IsProbabilityMeasure (P.map (⇑z)) := (Measure.isProbabilityMeasure_map_iff hZ_ae).mpr ‹_›
  have hmap : P.map (⇑z) = gaussianReal 0 (‖z‖ ^ 2).toNNReal := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    have hchar_seq (m : ℕ) :
        charFun (P.map (Z_seq m)) u = cexp (-(Var[Z_seq m; P] : ℂ) * (u : ℂ) ^ 2 / 2) := by
      rw [(hG m).map_eq_gaussianReal, hmean m, charFun_gaussianReal,
        Real.coe_toNNReal _ (variance_nonneg _ _)]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; congr 1; ring
    have hrhs : Tendsto (fun m ↦ charFun (P.map (Z_seq m)) u) atTop
        (𝓝 (charFun (gaussianReal 0 (‖z‖ ^ 2).toNNReal) u)) := by
      simp_rw [hchar_seq]; rw [charFun_gaussianReal]
      have hv_c : (((‖z‖ ^ 2).toNNReal : ℝ≥0) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.coe_toNNReal (‖z‖ ^ 2) (sq_nonneg ‖z‖)
      rw [hv_c, (by simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; congr 1; ring :
        cexp ((u : ℂ) * (0 : ℝ) * Complex.I - ((‖z‖ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2) =
          cexp (-((‖z‖ ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2))]
      exact ((by fun_prop : Continuous fun r : ℝ ↦ cexp (-(r : ℂ) * (u : ℂ) ^ 2 / 2)).tendsto
        (‖z‖ ^ 2)).comp hvar
    have hlhs : Tendsto (fun m ↦ charFun (P.map (Z_seq m)) u) atTop
        (𝓝 (charFun (P.map (⇑z)) u)) := by
      have hc : Continuous fun x : ℝ ↦ cexp ((u : ℂ) * (x : ℂ) * Complex.I) := by fun_prop
      simp_rw [charFun_apply_real, integral_map (hG _).aemeasurable hc.aestronglyMeasurable,
        integral_map hZ_ae hc.aestronglyMeasurable]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (hc.measurable.comp_aemeasurable (hG m).aemeasurable).aestronglyMeasurable)
        (integrable_const 1) (fun m ↦ Filter.Eventually.of_forall fun ω ↦ by
          rw [(by push_cast; ring : (u : ℂ) * (Z_seq m ω : ℂ) * Complex.I =
            ((u * Z_seq m ω : ℝ) : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I]) ?_
      filter_upwards [hφ_ae] with ω hω; exact (hc.tendsto (⇑z ω)).comp hω
    exact tendsto_nhds_unique hlhs hrhs
  exact (⟨hZ_ae, hmap⟩ : HasLaw (⇑z) (gaussianReal 0 (‖z‖ ^ 2).toNNReal) P).hasGaussianLaw

/-- Finite vectors a.e. equal to shifted `gaussianSpanSubmodule` elements are Gaussian. -/
theorem hasGaussianLaw_pi_of_mem_gaussianSpanSubmodule {ι Ω J : Type*} [MeasurableSpace Ω]
    [Finite J] {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsIndepPreBrownian W P)
    {X : Ω → J → ℝ} (c : J → ℝ) (z : J → Lp ℝ 2 P) (hz : ∀ j, z j ∈ gaussianSpanSubmodule hW)
    (hae : ∀ j, (fun ω ↦ X ω j) =ᵐ[P] fun ω ↦ c j + ⇑(z j) ω) : HasGaussianLaw X P := by
  have := hW.isProbabilityMeasure; cases nonempty_fintype J; classical
  let Z : Ω → J → ℝ := fun ω j ↦ ⇑(z j) ω
  have hZ_aemeas : AEMeasurable Z P :=
    AEMeasurable.of_eval fun j ↦ (Lp.aestronglyMeasurable (z j)).aemeasurable
  have hZ_gauss : IsGaussian (P.map Z) := by
    refine isGaussian_of_isGaussian_map fun L ↦ ?_
    rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hZ_aemeas]
    let zL : Lp ℝ 2 P := ∑ j : J, L (Pi.single j 1) • z j
    have hzL_mem : zL ∈ gaussianSpanSubmodule hW :=
      (gaussianSpanSubmodule hW).sum_mem fun j _ ↦ (gaussianSpanSubmodule hW).smul_mem _ (hz j)
    have hzL := hasGaussianLaw_of_mem_gaussianSpanSubmodule hW hzL_mem
    have hcongr : ⇑zL =ᵐ[P] (L ∘ Z) := by
      have hterm : ∀ j : J,
          ⇑(L (Pi.single j 1) • z j) =ᵐ[P] fun ω ↦ L (Pi.single j 1) * ⇑(z j) ω := fun j ↦ by
        filter_upwards [Lp.coeFn_smul (L (Pi.single j 1)) (z j)] with ω hω
        simp only [hω, Pi.smul_apply, smul_eq_mul]
      filter_upwards [lp_coeFn_sum Finset.univ (fun j : J ↦ L (Pi.single j 1) • z j),
        ae_all_iff.mpr hterm] with ω hsum hterms
      rw [hsum, Function.comp_apply,
        (by ext k; simp [Z, Pi.single_apply] : Z ω = ∑ j : J, ⇑(z j) ω • Pi.single j (1 : ℝ)),
        map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hterms j, map_smul, smul_eq_mul, mul_comm]
    exact (hzL.congr hcongr).isGaussian_map
  have hshift_aemeas : AEMeasurable (fun ω j ↦ c j + ⇑(z j) ω) P :=
    (measurable_const.add measurable_id).comp_aemeasurable hZ_aemeas
  have hshift_map : P.map (fun ω j ↦ c j + ⇑(z j) ω) = (P.map Z).map (fun x ↦ c + x) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const.add measurable_id).aemeasurable
      hZ_aemeas).symm
  have hshift_gauss : IsGaussian (P.map (fun ω j ↦ c j + ⇑(z j) ω)) := by
    rw [hshift_map]; infer_instance
  refine (@IsGaussian.hasGaussianLaw _ _ _ _ _ _ _ _ _ hshift_gauss hshift_aemeas).congr ?_
  filter_upwards [ae_all_iff.mpr hae] with ω hω; ext j; exact (hω j).symm

/-- Centered Gaussian vectors in $\mathbb{R}^d$ with equal cross-moments are `IdentDistrib`. -/
theorem identDistrib_of_hasGaussianLaw_eq_crossMoment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X Y : Ω → Fin d → ℝ} {P : Measure Ω} (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (hX0 : ∀ i, ∫ ω, X ω i ∂P = 0) (hY0 : ∀ i, ∫ ω, Y ω i ∂P = 0)
    (hcov : ∀ i j, ∫ ω, X ω i * X ω j ∂P = ∫ ω, Y ω i * Y ω j ∂P) :
    IdentDistrib X Y P P := by
  have := hX.isProbabilityMeasure
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  have := hX.isGaussian_map; have := hY.isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [hX.charFunDual_map_eq_fun L, hY.charFunDual_map_eq_fun L]
  let a : Fin d → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_apply : ∀ v : Fin d → ℝ, L v = ∑ i : Fin d, a i * v i := fun v ↦ by
    conv_lhs => rw [(by ext k; simp [Pi.single_apply] :
      v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ))]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hX_memLp : ∀ i : Fin d, MemLp (fun ω ↦ X ω i) 2 P :=
    fun i ↦ (hX.map_fun (ContinuousLinearMap.proj i)).memLp_two
  have hY_memLp : ∀ i : Fin d, MemLp (fun ω ↦ Y ω i) 2 P :=
    fun i ↦ (hY.map_fun (ContinuousLinearMap.proj i)).memLp_two
  have hmean : ∀ {Z : Ω → Fin d → ℝ}, (∀ i, MemLp (fun ω ↦ Z ω i) 2 P) →
      (∀ i, ∫ ω, Z ω i ∂P = 0) → ∫ ω, L (Z ω) ∂P = 0 := fun hZm hZ0 ↦ by
    simp_rw [hL_apply]
    rw [integral_finsetSum _ fun i _ ↦ ((hZm i).integrable one_le_two).const_mul (a i)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hZ0 i, mul_zero]
  have hvar_quad : ∀ {Z : Ω → Fin d → ℝ}, HasGaussianLaw Z P →
      (∀ i, MemLp (fun ω ↦ Z ω i) 2 P) → ∫ ω, L (Z ω) ∂P = 0 → Var[fun ω ↦ L (Z ω); P] =
        ∑ i : Fin d, ∑ j : Fin d, (a i * a j) * ∫ ω, Z ω i * Z ω j ∂P := by
    intro Z hZ hZm hZ_mean
    rw [variance_eq_integral (hZ.map_fun L).aemeasurable]
    change (∫ ω, (L (Z ω) - ∫ ω', L (Z ω') ∂P) ^ 2 ∂P) = _; rw [hZ_mean]
    have hsq : (fun ω ↦ (L (Z ω) - 0) ^ 2) =
        fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, (a i * a j) * (Z ω i * Z ω j) := by
      ext ω; rw [sub_zero, sq, hL_apply (Z ω), Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (a i * a j) _
      · exact fun j _ ↦ ((hZm i).integrable_mul (hZm j)).const_mul (a i * a j)
    · exact fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hZm i).integrable_mul (hZm j)).const_mul (a i * a j)
  have hmean_X := hmean hX_memLp hX0
  have hmean_Y := hmean hY_memLp hY0
  have hvar_eq : Var[fun ω ↦ L (X ω); P] = Var[fun ω ↦ L (Y ω); P] := by
    rw [hvar_quad hX hX_memLp hmean_X, hvar_quad hY hY_memLp hmean_Y]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcov i j]
  rw [hmean_X, hmean_Y, hvar_eq]

end Papers.arxiv_2302_05556
end
