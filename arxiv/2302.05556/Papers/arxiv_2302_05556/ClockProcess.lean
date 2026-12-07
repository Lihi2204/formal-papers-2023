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

public import Papers.arxiv_2302_05556.IIDGaussian
public import Papers.arxiv_2302_05556.IteratedBrownian

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Continuous-Time and Sampled Discrete-Time Atomic Clock Processes

Continuous-time and sampled discrete-time stochastic state-space models of arbitrary-order atomic
clocks driven by mutually independent real Brownian motions, integrated stochastic differential
equation representation, variation-of-constants transitions, exact state second-moment formulas,
step-noise orthogonality, and discrete-time IID Gaussianity of the sampled process noise
(`arXiv:2302.05556v3`, `manuscript4.0.tex`).

## Main declarations

- `clockMeanState`, `clockStochState`, `clockState`, `clockReading`, `clockReading_eq_sum`,
  `clockState_zero_ae`, `clockState_integral_sde_ae`.
- `clockStepNoise`, `clockState_add_of_continuous`, `clockState_add_ae`,
  `clockState_add_nat_mul_ae`, `discreteClockTime`, `discreteClockState`, `discreteClockReading`,
  `discreteClockNoise`, `discreteClockReading_eq_mulVec`, `discreteClockState_succ_ae`.
- `hasGaussianLaw_clockState`, `integral_clockState_eq`, `integral_clockStochState_mul_eq`,
  `integral_clockState_mul_eq`, `integral_clockState_mul_eq_sum`, `variance_clockState_coord_eq`,
  `integral_clockStepNoise_mul_eq_zero_of_le`, `integral_clockState_mul_clockStepNoise_eq_zero`,
  `isIIDGaussianVecProcess_discreteClockNoise`, `integral_discreteClockNoise_mul_eq`.

## Source correspondence

Corresponds to `arXiv:2302.05556v3` (`manuscript4.0.tex`,
Sections II.A–II.B lines 220–400 and Section IV.B Lemma 1 lines 997–1088).
-/

public section
noncomputable section
namespace Papers.arxiv_2302_05556

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### 1. Continuous-time clock state, reading, and integral SDE -/

section ContinuousModel
variable {Ω : Type*} {n : ℕ}

/-- Deterministic mean state trajectory $\overline{x}(t) = A_t c = \exp(t A) c$. -/
def clockMeanState (c : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := clockTransitionMatrix n t *ᵥ c
theorem clockMeanState_def (c : Fin n → ℝ) (t : ℝ) :
    clockMeanState c t = clockTransitionMatrix n t *ᵥ c := by rfl
@[simp, grind =] theorem clockMeanState_apply (c : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    clockMeanState c t i = (clockTransitionMatrix n t *ᵥ c) i := by rfl

/-- Coordinate polynomial expansion of `clockMeanState c t`. -/
theorem clockMeanState_eq_sum (c : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    clockMeanState c t i = ∑ m : Fin n,
      if i ≤ m then t ^ (m.1 - i.1) / ((m.1 - i.1).factorial : ℝ) * c m else 0 := by
  rw [clockMeanState_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [clockTransitionMatrix_apply]; split_ifs <;> ring

/-- At time $t = 0$, the deterministic mean state equals the initial vector $c$. -/
@[simp, grind =] theorem clockMeanState_zero (c : Fin n → ℝ) : clockMeanState c 0 = c := by
  rw [clockMeanState_def, clockTransitionMatrix_zero, Matrix.one_mulVec]

/-- Semigroup propagation of the deterministic mean state over an elapsed step $h$. -/
theorem clockMeanState_add (c : Fin n → ℝ) (s h : ℝ) :
    clockMeanState c (s + h) = clockTransitionMatrix n h *ᵥ clockMeanState c s := by
  rw [clockMeanState_def, clockMeanState_def, add_comm s h, clockTransitionMatrix_add,
    Matrix.mulVec_mulVec]

/-- Zero-mean stochastic state component $\xi(t, \omega) \in \mathbb{R}^n$. -/
def clockStochState (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) (i : Fin n) : ℝ :=
  ∑ m : Fin n,
    if i ≤ m then q m * iteratedTimeIntegral (m.1 - i.1) (fun s ↦ W m s.toNNReal ω) t else 0
theorem clockStochState_def (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    clockStochState q W t ω = fun i ↦ ∑ m : Fin n,
      if i ≤ m then q m * iteratedTimeIntegral (m.1 - i.1) (fun s ↦ W m s.toNNReal ω) t
      else 0 := by rfl
@[simp, grind =] theorem clockStochState_apply (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ)
    (ω : Ω) (i : Fin n) : clockStochState q W t ω i = ∑ m : Fin n,
      if i ≤ m then q m * iteratedTimeIntegral (m.1 - i.1) (fun s ↦ W m s.toNNReal ω) t
      else 0 := by rfl

/-- Continuous-time state vector $x(t, \omega) = \overline{x}(t) + \xi(t, \omega)$. -/
def clockState (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ clockMeanState c t i + clockStochState q W t ω i
theorem clockState_def (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    clockState c q W t ω = fun i ↦ clockMeanState c t i + clockStochState q W t ω i := by rfl
@[simp, grind =] theorem clockState_apply (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ)
    (ω : Ω) (i : Fin n) :
    clockState c q W t ω i = clockMeanState c t i + clockStochState q W t ω i := by rfl

/-- Continuous-time clock reading deviation $y(t, \omega) = (C x(t, \omega))_0$. -/
def clockReading (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (clockOutputMatrix n *ᵥ clockState c q W t ω) 0
theorem clockReading_def (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) :
    clockReading c q W = fun t ω ↦ (clockOutputMatrix n *ᵥ clockState c q W t ω) 0 := by rfl
@[simp, grind =] theorem clockReading_apply (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ)
    (ω : Ω) : clockReading c q W t ω = (clockOutputMatrix n *ᵥ clockState c q W t ω) 0 := by rfl

/-- For $1 \le n$, the clock reading equals the initial state coordinate $x_0(t, \omega)$. -/
theorem clockReading_eq_state_zero (hn : 1 ≤ n) (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (t : ℝ) (ω : Ω) : clockReading c q W t ω = clockState c q W t ω ⟨0, hn⟩ := by
  rw [clockReading_apply, clockOutputMatrix_mulVec_zero hn]

/-- Integral-model representation of the continuous-time clock reading deviation $y(t, \omega)$. -/
theorem clockReading_eq_sum (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    clockReading c q W t ω = (∑ m : Fin n, c m / (m.1.factorial : ℝ) * t ^ m.1) +
      ∑ m : Fin n, q m * iteratedTimeIntegral m.1 (fun s ↦ W m s.toNNReal ω) t := by
  cases n with
  | zero => simp [clockReading_apply, Matrix.mulVec, dotProduct]
  | succ n =>
    rw [clockReading_eq_state_zero (Nat.succ_pos n), clockState_apply, clockMeanState_eq_sum,
      clockStochState_apply]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      (Finset.sum_congr rfl fun m _ ↦ ?_)
    · simp only [Fin.le_def, Nat.zero_le, ↓reduceIte, Nat.sub_zero]; ring
    · simp only [Fin.le_def, Nat.zero_le, ↓reduceIte, Nat.sub_zero]

private lemma iteratedTimeIntegral_eval_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) (k : ℕ) :
    iteratedTimeIntegral k f 0 = 0 := by
  cases k with
  | zero => simpa only [iteratedTimeIntegral_zero] using hf0
  | succ k => simp only [iteratedTimeIntegral_succ, intervalIntegral.integral_same]

private lemma clockDriftMatrix_mulVec_apply (x : Fin n → ℝ) (i : Fin n) :
    (clockDriftMatrix n *ᵥ x) i = if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, clockDriftMatrix_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
    · simp only [↓reduceIte, one_mul]
    · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]

private lemma clockState_integral_sde_of_continuous (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    {ω : Ω} (hcont : ∀ m : Fin n, Continuous (W m · ω)) (t : ℝ) (i : Fin n) :
    clockState c q W t ω i =
      c i + (∫ s in (0 : ℝ)..t, (clockDriftMatrix n *ᵥ clockState c q W s ω) i) +
        q i * W i t.toNNReal ω := by
  let f : Fin n → ℝ → ℝ := fun m u ↦ W m u.toNNReal ω
  have hf : ∀ m, Continuous (f m) := fun m ↦ (hcont m).comp continuous_real_toNNReal
  let term : Fin n → ℕ → ℝ → ℝ := fun m k u ↦
    u ^ k / (k.factorial : ℝ) * c m + q m * iteratedTimeIntegral k (f m) u
  have hterm_cont : ∀ m k, Continuous (term m k) := fun m k ↦
    (by fun_prop : Continuous fun u : ℝ ↦ u ^ k / (k.factorial : ℝ) * c m).add
      (continuous_const.mul (continuous_iteratedTimeIntegral (hf m) k))
  have hterm_int : ∀ m k, ∫ s in (0 : ℝ)..t, term m k s = term m (k + 1) t := fun m k ↦ by
    dsimp only [term]
    have hadd1 := intervalIntegral.integral_add
      (f := fun s : ℝ ↦ s ^ k / (k.factorial : ℝ) * c m)
      (g := fun s : ℝ ↦ q m * iteratedTimeIntegral k (f m) s) (a := 0) (b := t) (μ := volume)
      ((by fun_prop : Continuous fun s : ℝ ↦ s ^ k / (k.factorial : ℝ) * c m).intervalIntegrable
        0 t)
      ((continuous_const.mul (continuous_iteratedTimeIntegral (hf m) k)).intervalIntegrable 0 t)
    rw [hadd1,
      (by ext s; ring : (fun s : ℝ ↦ s ^ k / (k.factorial : ℝ) * c m) =
        fun s ↦ (c m / (k.factorial : ℝ)) * s ^ k),
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, intervalIntegral.integral_const_mul,
      ← iteratedTimeIntegral_succ]
    congr 1; field_simp; push_cast; ring
  have hstate : ∀ u j, clockState c q W u ω j =
      ∑ m : Fin n, if j ≤ m then term m (m.1 - j.1) u else 0 := fun u j ↦ by
    rw [clockState_apply, clockMeanState_eq_sum, clockStochState_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp [term, f]
  rw [hstate t i, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    show (if i ≤ i then term i (i.1 - i.1) t else 0) = c i + q i * W i t.toNNReal ω by
      simp [term, f]]
  suffices hint : (∫ s in (0 : ℝ)..t, (clockDriftMatrix n *ᵥ clockState c q W s ω) i) =
      ∑ m ∈ Finset.univ.erase i, if i ≤ m then term m (m.1 - i.1) t else 0 by rw [hint]; ring
  simp_rw [clockDriftMatrix_mulVec_apply]
  by_cases hi : i.1 + 1 < n
  · let i' : Fin n := ⟨i.1 + 1, hi⟩
    rw [(by ext s; rw [dite_eq_left_of_eq_true (eq_true hi), hstate s i'] :
      (fun s : ℝ ↦ if h : i.1 + 1 < n then clockState c q W s ω ⟨i.1 + 1, h⟩ else 0) =
        fun s ↦ ∑ m : Fin n, if i' ≤ m then term m (m.1 - i'.1) s else 0),
      intervalIntegral.integral_finsetSum fun m _ ↦ by
        split_ifs
        · exact (hterm_cont m _).intervalIntegrable 0 t
        · exact continuous_const.intervalIntegrable 0 t,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [show ¬ i' ≤ i by simp only [i', Fin.le_def]; omega, ↓reduceIte,
      intervalIntegral.integral_zero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hne : m.1 ≠ i.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hm).1
    have hiff : i' ≤ m ↔ i ≤ m := by simp only [i', Fin.le_def]; omega
    by_cases him : i ≤ m
    · simp only [hiff.mpr him, him, ↓reduceIte, hterm_int,
        show m.1 - i.1 = (m.1 - i'.1) + 1 by dsimp only [i']; omega]
    · simp only [hiff.not.mpr him, him, ↓reduceIte, intervalIntegral.integral_zero]
  · rw [(by ext s; exact dite_eq_right_of_eq_false (eq_false hi) :
      (fun s : ℝ ↦ if h : i.1 + 1 < n then clockState c q W s ω ⟨i.1 + 1, h⟩ else 0) = fun _ ↦ 0),
      intervalIntegral.integral_zero]
    symm; refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hne : m.1 ≠ i.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hm).1
    simp [show ¬ i ≤ m by simp only [Fin.le_def]; omega]

/-! ### 2. Step noise, variation of constants, and sampled discrete-time model -/

/-- Continuous-time step-noise vector $\xi_{s, h}(\omega) \in \mathbb{R}^n$ over $[s, s + h]$. -/
def clockStepNoise (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (s h : ℝ) (ω : Ω) : Fin n → ℝ :=
  clockStochState q (shiftBrownian W s.toNNReal) h ω
theorem clockStepNoise_def (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (s h : ℝ) (ω : Ω) :
    clockStepNoise q W s h ω = clockStochState q (shiftBrownian W s.toNNReal) h ω := by rfl
@[simp, grind =] theorem clockStepNoise_apply (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (s h : ℝ)
    (ω : Ω) (i : Fin n) :
    clockStepNoise q W s h ω i = clockStochState q (shiftBrownian W s.toNNReal) h ω i := by rfl

private lemma iteratedTimeIntegral_congr_nonneg {g₁ g₂ : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hfg : ∀ r ∈ Icc (0 : ℝ) h, g₁ r = g₂ r) (k : ℕ) :
    iteratedTimeIntegral k g₁ h = iteratedTimeIntegral k g₂ h := by
  induction k generalizing h with
  | zero => simpa only [iteratedTimeIntegral_zero] using hfg h ⟨hh, le_rfl⟩
  | succ k ih =>
    simp only [iteratedTimeIntegral_succ]
    exact intervalIntegral.integral_congr fun r hr ↦
      ih (by rw [uIcc_of_le hh] at hr; exact hr.1) fun u hu ↦
        hfg u ⟨hu.1, hu.2.trans (by rw [uIcc_of_le hh] at hr; exact hr.2)⟩

/-- Pathwise variation-of-constants transition identity for `clockState` over $[s, s + h]$. -/
theorem clockState_add_of_continuous (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {ω : Ω} (hcont : ∀ m : Fin n, Continuous (W m · ω)) :
    clockState c q W (s + h) ω =
      clockTransitionMatrix n h *ᵥ clockState c q W s ω + clockStepNoise q W s h ω := by
  ext i
  have hstate_s : clockState c q W s ω = clockMeanState c s + clockStochState q W s ω := rfl
  rw [Pi.add_apply, clockState_apply, hstate_s, Matrix.mulVec_add, Pi.add_apply,
    ← clockMeanState_add c s h, clockMeanState_apply]
  suffices hstoch : clockStochState q W (s + h) ω i =
      (clockTransitionMatrix n h *ᵥ clockStochState q W s ω) i + clockStepNoise q W s h ω i by
    linarith
  let f : Fin n → ℝ → ℝ := fun m u ↦ W m u.toNNReal ω
  have hf : ∀ m, Continuous (f m) := fun m ↦ (hcont m).comp continuous_real_toNNReal
  have hshift_eq : ∀ m k, iteratedTimeIntegral k (fun r ↦ f m (s + r) - f m s) h =
      iteratedTimeIntegral k (fun r ↦ shiftBrownian W s.toNNReal m r.toNNReal ω) h :=
    fun m k ↦ iteratedTimeIntegral_congr_nonneg hh (fun r hr ↦ by
      dsimp only [f]; rw [Real.toNNReal_add hs hr.1, shiftBrownian_apply]) k
  have hlhs : clockStochState q W (s + h) ω i =
      (∑ m : Fin n, if i ≤ m then q m * ∑ l ∈ Finset.range (m.1 - i.1 + 1),
          h ^ l / (l.factorial : ℝ) * iteratedTimeIntegral (m.1 - i.1 - l) (f m) s else 0) +
        clockStepNoise q W s h ω i := by
    rw [clockStochState_apply, clockStepNoise_apply, clockStochState_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases him : i ≤ m
    · simp only [him, ↓reduceIte]
      change q m * iteratedTimeIntegral (m.1 - i.1) (f m) (s + h) = _
      rw [iteratedTimeIntegral_add (hf m) (m.1 - i.1) s h, hshift_eq m (m.1 - i.1), mul_add]
    · simp only [him, ↓reduceIte, add_zero]
  rw [hlhs]; congr 1; rw [Matrix.mulVec, dotProduct]
  simp_rw [clockTransitionMatrix_apply, clockStochState_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases him : i ≤ m
  · simp only [him, ↓reduceIte]
    have hfilter : (∑ j : Fin n,
        (if i ≤ j then h ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ) else 0) *
          if j ≤ m then q m * iteratedTimeIntegral (m.1 - j.1) (f m) s else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ j ≤ m),
          q m * (h ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ) *
            iteratedTimeIntegral (m.1 - j.1) (f m) s) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i ≤ j
      · by_cases hjm : j ≤ m
        · simp only [hij, hjm, ↓reduceIte, true_and]; ring
        · simp only [hij, hjm, ↓reduceIte, and_false, mul_zero]
      · simp only [hij, ↓reduceIte, false_and, zero_mul]
    change _ = ∑ j : Fin n,
      (if i ≤ j then h ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ) else 0) *
        if j ≤ m then q m * iteratedTimeIntegral (m.1 - j.1) (f m) s else 0
    rw [hfilter]
    refine Finset.sum_bij (fun l hl ↦ ⟨i.1 + l, by have := Finset.mem_range.mp hl; omega⟩)
      ?_ ?_ ?_ ?_
    · intro l hl; have := Finset.mem_range.mp hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    · intro l₁ _ l₂ _ heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj
      exact ⟨j.1 - i.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
    · intro l hl; have := Finset.mem_range.mp hl
      dsimp only; rw [(by omega : i.1 + l - i.1 = l), (by omega : m.1 - (i.1 + l) = m.1 - i.1 - l)]
  · simp only [him, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i ≤ j
    · simp [hij, show ¬ j ≤ m from fun hjm ↦ him (hij.trans hjm)]
    · simp [hij]

/-- Uniform sampling instant $t_k = \tau k$ for sampling period $\tau \in \mathbb{R}$. -/
def discreteClockTime (τ : ℝ) (k : ℕ) : ℝ := τ * (k : ℝ)
theorem discreteClockTime_def (τ : ℝ) : discreteClockTime τ = fun k : ℕ ↦ τ * (k : ℝ) := by rfl
@[simp, grind =] theorem discreteClockTime_apply (τ : ℝ) (k : ℕ) :
    discreteClockTime τ k = τ * (k : ℝ) := by rfl

/-- Sampled discrete-time clock state $x[k](\omega) = x(t_k, \omega) \in \mathbb{R}^n$. -/
def discreteClockState (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (k : ℕ) (ω : Ω) :
    Fin n → ℝ := clockState c q W (discreteClockTime τ k) ω
theorem discreteClockState_def (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (k : ℕ)
    (ω : Ω) : discreteClockState c q W τ k ω = clockState c q W (discreteClockTime τ k) ω := by rfl
@[simp, grind =] theorem discreteClockState_apply (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (τ : ℝ) (k : ℕ) (ω : Ω) (i : Fin n) :
    discreteClockState c q W τ k ω i = clockState c q W (discreteClockTime τ k) ω i := by rfl

/-- Sampled discrete-time clock reading deviation $y_\tau[k](\omega) = y(t_k, \omega)$. -/
def discreteClockReading (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (k : ℕ) (ω : Ω) :
    ℝ := clockReading c q W (discreteClockTime τ k) ω
theorem discreteClockReading_def (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) :
    discreteClockReading c q W τ = fun k ω ↦ clockReading c q W (discreteClockTime τ k) ω := by rfl
@[simp, grind =] theorem discreteClockReading_apply (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (τ : ℝ) (k : ℕ) (ω : Ω) :
    discreteClockReading c q W τ k ω = clockReading c q W (discreteClockTime τ k) ω := by rfl

/-- Discrete-time system process noise $v[k](\omega) \in \mathbb{R}^n$ over $[t_k, t_{k + 1}]$. -/
def discreteClockNoise (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (k : ℕ) (ω : Ω) :
    Fin n → ℝ := clockStepNoise q W (discreteClockTime τ k) τ ω
theorem discreteClockNoise_def (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ) (k : ℕ)
    (ω : Ω) : discreteClockNoise q W τ k ω = clockStepNoise q W (discreteClockTime τ k) τ ω := by
  rfl
@[simp, grind =] theorem discreteClockNoise_apply (q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ)
    (τ : ℝ) (k : ℕ) (ω : Ω) (i : Fin n) :
    discreteClockNoise q W τ k ω i = clockStepNoise q W (discreteClockTime τ k) τ ω i := by rfl

/-- Output equation $y_\tau[k] = (C x[k])_0$ of the sampled discrete-time clock model. -/
theorem discreteClockReading_eq_mulVec (c q : Fin n → ℝ) (W : Fin n → ℝ≥0 → Ω → ℝ) (τ : ℝ)
    (k : ℕ) (ω : Ω) : discreteClockReading c q W τ k ω =
      (clockOutputMatrix n *ᵥ discreteClockState c q W τ k ω) 0 := by
  rw [discreteClockReading_apply, clockReading_apply, discreteClockState_def]

end ContinuousModel

/-! ### 3. Almost-sure dynamics, `L²` moments, Lemma 1 covariance, and IID Gaussian noise -/

section MeasureModel
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Almost surely at time $t = 0$, the continuous-time clock state equals the initial vector $c$. -/
theorem clockState_zero_ae (hW : IsIndepBrownian W P) (c q : Fin n → ℝ) :
    ∀ᵐ ω ∂P, clockState c q W 0 ω = c := by
  filter_upwards [ae_all_iff.mpr fun m : Fin n ↦
    (hW.toIsIndepPreBrownian.coord m).eval_zero_ae_eq_zero] with ω hω0
  ext i; rw [clockState_apply, clockMeanState_zero, clockStochState_apply]
  suffices h0 : (∑ m : Fin n, if i ≤ m then
      q m * iteratedTimeIntegral (m.1 - i.1) (fun s ↦ W m s.toNNReal ω) 0 else 0) = 0 by
    rw [h0, add_zero]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  split_ifs
  · rw [iteratedTimeIntegral_eval_zero (by simpa only [Real.toNNReal_zero] using hω0 m), mul_zero]
  · rfl

/-- Almost-sure integrated stochastic differential equation satisfied by `clockState`. -/
theorem clockState_integral_sde_ae (hW : IsIndepBrownian W P) (c q : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, clockState c q W t ω i =
      c i + (∫ s in (0 : ℝ)..t, (clockDriftMatrix n *ᵥ clockState c q W s ω) i) +
        q i * W i t.toNNReal ω := by
  filter_upwards [ae_all_iff.mpr hW.ae_continuous] with ω hcont t _ i
  exact clockState_integral_sde_of_continuous c q W hcont t i

/-- Almost-sure variation-of-constants transition identity for `clockState`. -/
theorem clockState_add_ae (hW : IsIndepBrownian W P) (c q : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ s h : ℝ, 0 ≤ s → 0 ≤ h → clockState c q W (s + h) ω =
      clockTransitionMatrix n h *ᵥ clockState c q W s ω + clockStepNoise q W s h ω := by
  filter_upwards [ae_all_iff.mpr hW.ae_continuous] with ω hcont s h hs hh
  exact clockState_add_of_continuous c q W hs hh hcont

/-- Almost-sure $m$-step unrolled transition formula for `clockState` at $t + m \tau$. -/
theorem clockState_add_nat_mul_ae (hW : IsIndepBrownian W P) (c q : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ t τ : ℝ, 0 ≤ t → 0 ≤ τ → ∀ m : ℕ,
      clockState c q W (t + (m : ℝ) * τ) ω =
        clockTransitionMatrix n τ ^ m *ᵥ clockState c q W t ω +
          ∑ r : Fin m, clockTransitionMatrix n τ ^ (m - 1 - r.1) *ᵥ
            clockStepNoise q W (t + (r.1 : ℝ) * τ) τ ω := by
  filter_upwards [clockState_add_ae hW c q] with ω hadd t τ ht hτ m
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, Matrix.one_mulVec,
      Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    rw [(by push_cast; ring : t + ((m + 1 : ℕ) : ℝ) * τ = (t + (m : ℝ) * τ) + τ),
      hadd (t + (m : ℝ) * τ) τ (by positivity) hτ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum, add_assoc]
    congr 1; rw [Fin.sum_univ_castSucc]; congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [Fin.val_castSucc, Nat.add_sub_cancel, Matrix.mulVec_mulVec, ← pow_succ',
          show m - r.1 = (m - 1 - r.1) + 1 by omega]
    · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]

/-- Almost-sure one-step recursion $x[k + 1] = A_\tau x[k] + v[k]$ for $\tau \ge 0$. -/
theorem discreteClockState_succ_ae (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) : ∀ᵐ ω ∂P, ∀ k : ℕ, discreteClockState c q W τ (k + 1) ω =
      clockTransitionMatrix n τ *ᵥ discreteClockState c q W τ k ω +
        discreteClockNoise q W τ k ω := by
  filter_upwards [clockState_add_ae hW c q] with ω hadd k
  rw [discreteClockState_def, discreteClockState_def, discreteClockNoise_def,
    discreteClockTime_apply, discreteClockTime_apply, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  exact hadd (τ * (k : ℝ)) τ (by positivity) hτ

private lemma lp_coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 P) :
    ⇑(∑ i ∈ s, f i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, ⇑(f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω; simpa using hω
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact hadd.trans (congrArg (⇑(f a) ω + ·) hih)

private lemma integral_mul_eq_inner_of_ae {z₁ z₂ : Lp ℝ 2 P} {f₁ f₂ : Ω → ℝ}
    (h₁ : ⇑z₁ =ᵐ[P] f₁) (h₂ : ⇑z₂ =ᵐ[P] f₂) : ∫ ω, f₁ ω * f₂ ω ∂P = ⟪z₁, z₂⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  simp only [RCLike.inner_apply, conj_trivial]; rw [hω₁, hω₂, mul_comm]

private lemma inner_weightedUpperSum_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (q : Fin n → ℝ) (i j : Fin n) (u v : Fin n → E)
    (huv : ∀ m₁ m₂ : Fin n, ⟪u m₁, v m₂⟫_ℝ = 0) :
    ⟪∑ m₁ : Fin n, if i ≤ m₁ then q m₁ • u m₁ else 0,
      ∑ m₂ : Fin n, if j ≤ m₂ then q m₂ • v m₂ else 0⟫_ℝ = 0 := by
  rw [sum_inner]; refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
  by_cases hi : i ≤ m₁ <;> by_cases hj : j ≤ m₂ <;>
    simp [hi, hj, inner_smul_left, inner_smul_right, huv m₁ m₂]

private lemma integral_const_add_mul_const_add [IsProbabilityMeasure P] (a b : ℝ) {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, (a + X ω) * (b + Y ω) ∂P = a * b + ∫ ω, X ω * Y ω ∂P := by
  have hc0 : Integrable (fun _ : Ω ↦ a * b) P := integrable_const _
  have hc1 : Integrable (fun ω ↦ a * Y ω) P := (hY.integrable one_le_two).const_mul a
  have hc2 : Integrable (fun ω ↦ b * X ω) P := (hX.integrable one_le_two).const_mul b
  have hc01 : Integrable (fun ω ↦ a * b + a * Y ω) P := hc0.add hc1
  have hc012 : Integrable (fun ω ↦ (a * b + a * Y ω) + b * X ω) P := hc01.add hc2
  have hi1 := integral_add (f := fun ω ↦ (a * b + a * Y ω) + b * X ω)
    (g := fun ω ↦ X ω * Y ω) hc012 (hX.integrable_mul hY)
  have hi2 := integral_add (f := fun ω ↦ a * b + a * Y ω) (g := fun ω ↦ b * X ω) hc01 hc2
  have hi3 := integral_add (f := fun _ : Ω ↦ a * b) (g := fun ω ↦ a * Y ω) hc0 hc1
  rw [(by ext ω; ring : (fun ω ↦ (a + X ω) * (b + Y ω)) =
      fun ω ↦ ((a * b + a * Y ω) + b * X ω) + X ω * Y ω),
    hi1, hi2, hi3,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hY0, hX0]
  ring

private def clockStochStateL2 (hW : IsIndepPreBrownian W P) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    Lp ℝ 2 P :=
  ∑ m : Fin n, if i ≤ m then q m • iteratedBrownianL2 (hW.coord m) (m.1 - i.1) t else 0

private def clockStepNoiseL2 (hW : IsIndepPreBrownian W P) (q : Fin n → ℝ) (s h : ℝ) (i : Fin n) :
    Lp ℝ 2 P :=
  ∑ m : Fin n,
    if i ≤ m then q m • iteratedBrownianL2 ((hW.coord m).shift s.toNNReal) (m.1 - i.1) h else 0

private lemma coeFn_weightedIteratedL2 {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ m, IsBrownianReal (B m) P) (q : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    ⇑(∑ m : Fin n, if i ≤ m then q m • iteratedBrownianL2 (hB m).toIsPreBrownianReal (m.1 - i.1) t
        else 0) =ᵐ[P] fun ω ↦ ∑ m : Fin n,
          if i ≤ m then q m * iteratedTimeIntegral (m.1 - i.1) (fun s ↦ B m s.toNNReal ω) t
          else 0 := by
  let g : Fin n → Lp ℝ 2 P := fun m ↦
    if i ≤ m then q m • iteratedBrownianL2 (hB m).toIsPreBrownianReal (m.1 - i.1) t else 0
  have hterm : ∀ m, ⇑(g m) =ᵐ[P] fun ω ↦ if i ≤ m then
      q m * iteratedTimeIntegral (m.1 - i.1) (fun s ↦ B m s.toNNReal ω) t else 0 := fun m ↦ by
    dsimp only [g]; split_ifs
    · filter_upwards [Lp.coeFn_smul (q m)
          (iteratedBrownianL2 (hB m).toIsPreBrownianReal (m.1 - i.1) t),
        coeFn_iteratedBrownianL2 (hB m) (m.1 - i.1) ht] with ω hsmul hiter
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hiter]
    · exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [lp_coeFn_finsetSum Finset.univ g, ae_all_iff.mpr hterm] with ω hsum hterms
  exact hsum.trans (Finset.sum_congr rfl fun m _ ↦ hterms m)

private lemma coeFn_clockStochStateL2 (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    ⇑(clockStochStateL2 hW.toIsIndepPreBrownian q t i) =ᵐ[P]
      fun ω ↦ clockStochState q W t ω i :=
  coeFn_weightedIteratedL2 hW.coord_isBrownianReal q ht i

private lemma coeFn_clockStepNoiseL2 (hW : IsIndepBrownian W P) (q : Fin n → ℝ) (s : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (i : Fin n) :
    ⇑(clockStepNoiseL2 hW.toIsIndepPreBrownian q s h i) =ᵐ[P]
      fun ω ↦ clockStepNoise q W s h ω i := by
  filter_upwards [coeFn_weightedIteratedL2
    (fun m ↦ (hW.coord_isBrownianReal m).shift s.toNNReal) q hh i] with ω hω
  rw [clockStepNoise_apply, clockStochState_apply]; simp_rw [shiftBrownian_apply]; exact hω

private lemma memLp_clockStochState_coord (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : MemLp (fun ω ↦ clockStochState q W t ω i) 2 P :=
  (Lp.memLp (clockStochStateL2 hW.toIsIndepPreBrownian q t i)).ae_eq
    (coeFn_clockStochStateL2 hW q ht i)

/-- At every nonnegative time $t \ge 0$, `clockState c q W t` has a multivariate Gaussian law. -/
theorem hasGaussianLaw_clockState (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : HasGaussianLaw (clockState c q W t ·) P :=
  hasGaussianLaw_pi_of_mem_gaussianSpanSubmodule hW.toIsIndepPreBrownian (clockMeanState c t)
    (clockStochStateL2 hW.toIsIndepPreBrownian q t)
    (fun i ↦ (gaussianSpanSubmodule hW.toIsIndepPreBrownian).sum_mem fun m _ ↦ by
      split_ifs
      · exact (gaussianSpanSubmodule hW.toIsIndepPreBrownian).smul_mem _
          (iteratedBrownianL2_mem_gaussianSpanSubmodule hW.toIsIndepPreBrownian m (m.1 - i.1) ht)
      · exact (gaussianSpanSubmodule hW.toIsIndepPreBrownian).zero_mem)
    (fun i ↦ by filter_upwards [coeFn_clockStochStateL2 hW q ht i] with ω hω; simp [hω])

/-- Every coordinate of `clockState c q W t` belongs to $L^2(P)$ for $t \ge 0$. -/
theorem memLp_clockState_coord (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : MemLp (fun ω ↦ clockState c q W t ω i) 2 P :=
  ((hasGaussianLaw_clockState hW c q ht).map_fun (ContinuousLinearMap.proj i)).memLp_two

/-- Every coordinate of `clockState c q W t` is integrable under `P` for $t \ge 0$. -/
theorem integrable_clockState_coord (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : Integrable (fun ω ↦ clockState c q W t ω i) P := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  exact (memLp_clockState_coord hW c q ht i).integrable one_le_two

/-- Every pairwise coordinate product $x_i(t) x_j(t)$ is integrable under `P` for $t \ge 0$. -/
theorem integrable_clockState_mul (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    Integrable (fun ω ↦ clockState c q W t ω i * clockState c q W t ω j) P :=
  (memLp_clockState_coord hW c q ht i).integrable_mul (memLp_clockState_coord hW c q ht j)

/-- The stochastic state component `clockStochState q W t` has expectation zero for $t \ge 0$. -/
theorem integral_clockStochState_eq_zero (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : ∫ ω, clockStochState q W t ω i ∂P = 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  simp_rw [clockStochState_apply]; rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs
    · rw [integral_const_mul,
        integral_iteratedTimeIntegral_brownian (hW.coord_isBrownianReal m) (m.1 - i.1) ht, mul_zero]
    · exact integral_zero _ _
  · intro m _; split_ifs
    · exact (((Lp.memLp (iteratedBrownianL2 (hW.toIsIndepPreBrownian.coord m) (m.1 - i.1) t)).ae_eq
        (coeFn_iteratedBrownianL2 (hW.coord_isBrownianReal m) (m.1 - i.1) ht)).integrable
        one_le_two).const_mul (q m)
    · exact integrable_zero _ _ _

/-- The expected clock state at $t \ge 0$ equals `clockMeanState c t`. -/
theorem integral_clockState_eq (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    ∫ ω, clockState c q W t ω i ∂P = clockMeanState c t i := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  simp_rw [clockState_apply]
  rw [integral_add (integrable_const _) ((memLp_clockStochState_coord hW q ht i).integrable
    one_le_two), integral_const, probReal_univ, one_smul,
    integral_clockStochState_eq_zero hW q ht i, add_zero]

/-- Second-moment identity $\mathbb{E}[\xi_i(t) \xi_j(t)] = (Q_t)_{ij}$ for $t \ge 0$. -/
theorem integral_clockStochState_mul_eq (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    ∫ ω, clockStochState q W t ω i * clockStochState q W t ω j ∂P =
      clockDiscreteNoiseCov q t i j := by
  rw [integral_mul_eq_inner_of_ae (coeFn_clockStochStateL2 hW q ht i)
    (coeFn_clockStochStateL2 hW q ht j), clockDiscreteNoiseCov_apply_eq]
  dsimp only [clockStochStateL2]; rw [sum_inner]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single m]
  · by_cases hm : max i.1 j.1 ≤ m.1
    · have hi : i ≤ m := Fin.le_def.mpr (le_of_max_le_left hm)
      have hj : j ≤ m := Fin.le_def.mpr (le_of_max_le_right hm)
      simp only [hm, hi, hj, ↓reduceIte, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inner_iteratedBrownianL2 (hW.toIsIndepPreBrownian.coord m) (m.1 - i.1) (m.1 - j.1) ht,
        allanStateCovCoeff_def]; ring
    · simp only [hm, ↓reduceIte]
      by_cases hi : i ≤ m
      · simp [hi, show ¬ j ≤ m from fun hj ↦ hm (max_le hi hj)]
      · simp [hi]
  · intro m' _ hm'
    by_cases hi : i ≤ m <;> by_cases hj : j ≤ m' <;>
      simp [hi, hj, inner_smul_left, inner_smul_right,
        inner_iteratedBrownianL2_of_ne hW.toIsIndepPreBrownian hm'.symm _ _ ht ht]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Explicit polynomial expansion of $\mathbb{E}[\xi_i(t) \xi_j(t)]$ in `allanStateCovCoeff`. -/
theorem integral_clockStochState_mul_eq_sum (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    ∫ ω, clockStochState q W t ω i * clockStochState q W t ω j ∂P =
      ∑ m : Fin n, if max i.1 j.1 ≤ m.1 then
        allanStateCovCoeff i.1 j.1 m.1 * (q m) ^ 2 * t ^ ((m.1 - i.1) + (m.1 - j.1) + 1) else 0 :=
  (integral_clockStochState_mul_eq hW q ht i j).trans (clockDiscreteNoiseCov_apply_eq q t i j)

/-- Exact state second-moment formula decomposing $\mathbb{E}[x_i(t) x_j(t)]$ into deterministic
mean trend product plus polynomial stochastic covariance. -/
theorem integral_clockState_mul_eq (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    ∫ ω, clockState c q W t ω i * clockState c q W t ω j ∂P =
      clockMeanState c t i * clockMeanState c t j +
        ∑ m : Fin n, if max i.1 j.1 ≤ m.1 then
          allanStateCovCoeff i.1 j.1 m.1 * (q m) ^ 2 * t ^ ((m.1 - i.1) + (m.1 - j.1) + 1)
        else 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  simp_rw [clockState_apply]
  rw [integral_const_add_mul_const_add _ _ (memLp_clockStochState_coord hW q ht i)
      (memLp_clockStochState_coord hW q ht j) (integral_clockStochState_eq_zero hW q ht i)
      (integral_clockStochState_eq_zero hW q ht j),
    integral_clockStochState_mul_eq_sum hW q ht i j]

/-- Fully expanded polynomial second-moment formula for $\mathbb{E}[x_i(t) x_j(t)]$. -/
theorem integral_clockState_mul_eq_sum (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    ∫ ω, clockState c q W t ω i * clockState c q W t ω j ∂P =
      (∑ m : Fin n,
          if i ≤ m then t ^ (m.1 - i.1) / ((m.1 - i.1).factorial : ℝ) * c m else 0) *
        (∑ m : Fin n,
          if j ≤ m then t ^ (m.1 - j.1) / ((m.1 - j.1).factorial : ℝ) * c m else 0) +
      ∑ m : Fin n, if max i.1 j.1 ≤ m.1 then
        allanStateCovCoeff i.1 j.1 m.1 * (q m) ^ 2 * t ^ ((m.1 - i.1) + (m.1 - j.1) + 1)
      else 0 := by
  rw [integral_clockState_mul_eq hW c q ht i j, clockMeanState_eq_sum c t i,
    clockMeanState_eq_sum c t j]

/-- Closed-form polynomial variance of the $i$-th clock state coordinate at $t \ge 0$. -/
theorem variance_clockState_coord_eq (hW : IsIndepBrownian W P) (c q : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    Var[fun ω ↦ clockState c q W t ω i; P] = ∑ m : Fin n,
      if i ≤ m then allanStateCovCoeff i.1 i.1 m.1 * (q m) ^ 2 * t ^ (2 * (m.1 - i.1) + 1)
      else 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  rw [variance_eq_sub (memLp_clockState_coord hW c q ht i)]
  change (∫ ω, (clockState c q W t ω i) ^ 2 ∂P) - (∫ ω, clockState c q W t ω i ∂P) ^ 2 = _
  rw [(by ext ω; ring : (fun ω ↦ (clockState c q W t ω i) ^ 2) =
      fun ω ↦ clockState c q W t ω i * clockState c q W t ω i),
    integral_clockState_mul_eq hW c q ht i i, integral_clockState_eq hW c q ht i, sq,
    add_sub_cancel_left]
  exact Finset.sum_congr rfl fun m _ ↦ by by_cases him : i ≤ m <;> simp [him, two_mul]

/-- Every coordinate of `clockStepNoise q W s h` belongs to $L^2(P)$ for $h \ge 0$. -/
theorem memLp_clockStepNoise_coord (hW : IsIndepBrownian W P) (q : Fin n → ℝ) (s : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (i : Fin n) : MemLp (fun ω ↦ clockStepNoise q W s h ω i) 2 P :=
  memLp_clockStochState_coord (isIndepBrownian_shiftBrownian hW s.toNNReal) q hh i

/-- Every coordinate of `clockStepNoise q W s h` has expectation zero for $h \ge 0$. -/
theorem integral_clockStepNoise_eq_zero (hW : IsIndepBrownian W P) (q : Fin n → ℝ) (s : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (i : Fin n) : ∫ ω, clockStepNoise q W s h ω i ∂P = 0 :=
  integral_clockStochState_eq_zero (isIndepBrownian_shiftBrownian hW s.toNNReal) q hh i

/-- Second-moment matrix of `clockStepNoise q W s h` equals `clockDiscreteNoiseCov q h`. -/
theorem integral_clockStepNoise_mul_eq (hW : IsIndepBrownian W P) (q : Fin n → ℝ) (s : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (i j : Fin n) :
    ∫ ω, clockStepNoise q W s h ω i * clockStepNoise q W s h ω j ∂P =
      clockDiscreteNoiseCov q h i j :=
  integral_clockStochState_mul_eq (isIndepBrownian_shiftBrownian hW s.toNNReal) q hh i j

/-- Step-noise vectors over non-overlapping intervals ($s_1 + h_1 \le s_2$) are orthogonal. -/
theorem integral_clockStepNoise_mul_eq_zero_of_le (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {s₁ h₁ s₂ h₂ : ℝ} (hs₁ : 0 ≤ s₁) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hle : s₁ + h₁ ≤ s₂)
    (i j : Fin n) :
    ∫ ω, clockStepNoise q W s₁ h₁ ω i * clockStepNoise q W s₂ h₂ ω j ∂P = 0 := by
  have hdisj : (s₁.toNNReal : ℝ) + h₁ ≤ (s₂.toNNReal : ℝ) := by
    rwa [Real.coe_toNNReal s₁ hs₁, Real.coe_toNNReal s₂ (by linarith : 0 ≤ s₂)]
  rw [integral_mul_eq_inner_of_ae (coeFn_clockStepNoiseL2 hW q s₁ hh₁ i)
    (coeFn_clockStepNoiseL2 hW q s₂ hh₂ j)]
  refine inner_weightedUpperSum_eq_zero q i j _ _ fun m₁ m₂ ↦ ?_
  by_cases hm : m₁ = m₂
  · subst hm
    exact inner_iteratedBrownianL2_shift_disjoint (hW.toIsIndepPreBrownian.coord m₁)
      hh₁ hh₂ hdisj _ _
  · exact inner_iteratedBrownianL2_shift_of_ne hW.toIsIndepPreBrownian hm _ _ _ _ hh₁ hh₂

/-- The clock state at time $t \le s$ is entrywise orthogonal to `clockStepNoise q W s h`. -/
theorem integral_clockState_mul_clockStepNoise_eq_zero (hW : IsIndepBrownian W P)
    (c q : Fin n → ℝ) {t s h : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hh : 0 ≤ h) (i j : Fin n) :
    ∫ ω, clockState c q W t ω i * clockStepNoise q W s h ω j ∂P = 0 := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have hts_nn : t ≤ (s.toNNReal : ℝ) := by rwa [Real.coe_toNNReal s (ht.trans hts)]
  have h0 := integral_const_add_mul_const_add (clockMeanState c t i) 0
    (memLp_clockStochState_coord hW q ht i) (memLp_clockStepNoise_coord hW q s hh j)
    (integral_clockStochState_eq_zero hW q ht i) (integral_clockStepNoise_eq_zero hW q s hh j)
  simp only [zero_add, mul_zero] at h0; simp_rw [clockState_apply]
  rw [h0, integral_mul_eq_inner_of_ae (coeFn_clockStochStateL2 hW q ht i)
    (coeFn_clockStepNoiseL2 hW q s hh j)]
  refine inner_weightedUpperSum_eq_zero q i j _ _ fun m₁ m₂ ↦ ?_
  by_cases hm : m₁ = m₂
  · subst hm
    exact inner_iteratedBrownianL2_shift_of_le (hW.toIsIndepPreBrownian.coord m₁) ht hts_nn hh _ _
  · exact inner_iteratedBrownianL2_shift_right_of_ne hW.toIsIndepPreBrownian hm _ _ _ ht hh

/-- Second-moment matrix of `discreteClockNoise q W τ k` equals `clockDiscreteNoiseCov q τ`. -/
theorem integral_discreteClockNoise_mul_eq (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) (i j : Fin n) :
    ∫ ω, discreteClockNoise q W τ k ω i * discreteClockNoise q W τ k ω j ∂P =
      clockDiscreteNoiseCov q τ i j := by
  simp_rw [discreteClockNoise_apply]
  exact integral_clockStepNoise_mul_eq hW q (discreteClockTime τ k) hτ i j

/-- The sampled discrete-time process noise `discreteClockNoise q W τ` is an `n`-dimensional
`IsIIDGaussianVecProcess` for any sampling period $\tau \ge 0$. -/
theorem isIIDGaussianVecProcess_discreteClockNoise (hW : IsIndepBrownian W P) (q : Fin n → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) : IsIIDGaussianVecProcess (discreteClockNoise q W τ) P := by
  have hGP : IsGaussianProcess (discreteClockNoise q W τ) P := by
    refine ⟨fun I ↦ ?_⟩
    let X_flat : Ω → I × Fin n → ℝ := fun ω p ↦ discreteClockNoise q W τ p.1.1 ω p.2
    have hG_flat : HasGaussianLaw X_flat P :=
      hasGaussianLaw_pi_of_mem_gaussianSpanSubmodule hW.toIsIndepPreBrownian
        (fun _ : I × Fin n ↦ (0 : ℝ))
        (fun p : I × Fin n ↦
          clockStepNoiseL2 hW.toIsIndepPreBrownian q (discreteClockTime τ p.1.1) τ p.2)
        (fun p ↦ (gaussianSpanSubmodule hW.toIsIndepPreBrownian).sum_mem fun m _ ↦ by
          split_ifs
          · exact (gaussianSpanSubmodule hW.toIsIndepPreBrownian).smul_mem _
              (iteratedBrownianL2_shift_mem_gaussianSpanSubmodule hW.toIsIndepPreBrownian m
                (discreteClockTime τ p.1.1).toNNReal (m.1 - p.2.1) hτ)
          · exact (gaussianSpanSubmodule hW.toIsIndepPreBrownian).zero_mem)
        (fun p ↦ by
          filter_upwards [coeFn_clockStepNoiseL2 hW q (discreteClockTime τ p.1.1) hτ p.2]
            with ω hω
          simp only [X_flat, discreteClockNoise_apply, zero_add, hω])
    exact hG_flat.map_fun (LinearMap.toContinuousLinearMap
      { toFun x k i := x (k, i), map_add' _ _ := rfl, map_smul' _ _ := rfl })
  refine ⟨hGP, fun k ↦ ?_, fun k k' hkk' i j ↦ ?_⟩
  · exact identDistrib_of_hasGaussianLaw_eq_crossMoment
      (hGP.hasGaussianLaw_eval k) (hGP.hasGaussianLaw_eval 0)
      (fun i ↦ integral_clockStepNoise_eq_zero hW q (discreteClockTime τ k) hτ i)
      (fun i ↦ integral_clockStepNoise_eq_zero hW q (discreteClockTime τ 0) hτ i)
      (fun i j ↦ by
        rw [integral_discreteClockNoise_mul_eq hW q hτ k i j,
          integral_discreteClockNoise_mul_eq hW q hτ 0 i j])
  · simp_rw [discreteClockNoise_apply, discreteClockTime_apply]
    rcases lt_or_gt_of_ne hkk' with hlt | hgt
    · exact integral_clockStepNoise_mul_eq_zero_of_le hW q (by positivity) hτ hτ
        (by nlinarith [(by exact_mod_cast hlt : (k : ℝ) + 1 ≤ (k' : ℝ))]) i j
    · have hcomm :
          (fun ω ↦ clockStepNoise q W (τ * (k : ℝ)) τ ω i *
              clockStepNoise q W (τ * (k' : ℝ)) τ ω j) =
            fun ω ↦ clockStepNoise q W (τ * (k' : ℝ)) τ ω j *
              clockStepNoise q W (τ * (k : ℝ)) τ ω i := by ext ω; ring
      rw [hcomm]
      exact integral_clockStepNoise_mul_eq_zero_of_le hW q (by positivity) hτ hτ
        (by nlinarith [(by exact_mod_cast hgt : (k' : ℝ) + 1 ≤ (k : ℝ))]) j i

end MeasureModel

end Papers.arxiv_2302_05556
end
