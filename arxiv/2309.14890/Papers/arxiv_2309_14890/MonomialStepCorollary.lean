module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14890.MonomialRevival
public import Papers.arxiv_2309_14890.StepSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Step-Datum Monomial Dispersive Revival (Corollary 3.3)

Formalizes Corollary 3.3 (`\label{sol-ge-eqN-ivs}`, Equations `(3.14)`–`(3.15)`,
`fkoqy.tex:769-795`) of `arXiv:2309.14890`, expressing the monomial dispersive velocity series for
the step initial datum $\sigma$ at rational times $t^* = \pi p / q$ in terms of $N$-fold iterated
antiderivatives of piecewise-constant box combinations plus the odd-degree Taylor correction
$\sum_{j < \lfloor N/2 \rfloor} D_j x^{2j+1}$.

## Main declarations

* `Papers.«arxiv-2309.14890».monomialStepD`, `summable_monomialStepD_term`.
* `Papers.«arxiv-2309.14890».realIteratedAntideriv_sin_div_even`,
  `Papers.«arxiv-2309.14890».realIteratedAntideriv_cos_div_odd`.
* `Papers.«arxiv-2309.14890».monomialII_stepDatum_eq_real`,
  `Papers.«arxiv-2309.14890».monomialII_stepDatum_eq_box_antideriv`,
  `Papers.«arxiv-2309.14890».periodicBlockAntideriv_ofReal_eq`,
  `Papers.«arxiv-2309.14890».cor_sol_ge_eqN_ivs`.

## Source correspondence

* Corollary 3.3 (`\label{sol-ge-eqN-ivs}`, `(3.14)`–`(3.15)`, `fkoqy.tex:769-795`).

## Source notes

None in Corollary 3.3; all declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

private lemma tendsto_Icc_neg_atTop_cor :
    Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M) atTop atTop := by
  rw [tendsto_atTop]
  refine fun s ↦ eventually_atTop.mpr ⟨s.sup Int.natAbs, fun M hM k hk ↦ ?_⟩
  have hk_le : k.natAbs ≤ M := le_trans (Finset.le_sup (f := Int.natAbs) hk) hM
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma continuous_finset_sum_cor {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_cor {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {l : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Odd-index sine polynomial coefficient $D_j(t^*)$ in the step-datum monomial revival
expansion. -/
def monomialStepD (N p q j : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (j + 1) * 4 / (Real.pi * ((2 * j + 1).factorial : ℝ))) *
    ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
      ((2 * n + 1 : ℕ) : ℝ) ^ (N - 2 * j)

theorem monomialStepD_def :
    monomialStepD = fun (N p q j : ℕ) ↦
      ((-1 : ℝ) ^ (j + 1) * 4 / (Real.pi * ((2 * j + 1).factorial : ℝ))) *
        ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
          ((2 * n + 1 : ℕ) : ℝ) ^ (N - 2 * j) := by rfl

@[simp]
theorem monomialStepD_apply (N p q j : ℕ) :
    monomialStepD N p q j =
      ((-1 : ℝ) ^ (j + 1) * 4 / (Real.pi * ((2 * j + 1).factorial : ℝ))) *
        ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
          ((2 * n + 1 : ℕ) : ℝ) ^ (N - 2 * j) := by rfl

private lemma summable_sin_odd_pow_div {N m : ℕ} (hm : 1 < m) (t : ℝ) :
    Summable (fun n : ℕ ↦
      Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ m) := by
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr hm)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos (by positivity : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ)) m)]
  have hle : ((n + 1 : ℕ) : ℝ) ^ m ≤ ((2 * n + 1 : ℕ) : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)) m
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans
    (one_div_le_one_div_of_le (by positivity) hle)

/-- Absolute summability of the series defining `monomialStepD N p q j` for $j < N / 2$. -/
theorem summable_monomialStepD_term {N j : ℕ} (hj : j < N / 2) (p q : ℕ) :
    Summable (fun n : ℕ ↦
      Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
        ((2 * n + 1 : ℕ) : ℝ) ^ (N - 2 * j)) :=
  summable_sin_odd_pow_div (N := N) (m := N - 2 * j) (by omega) _

private lemma iteratedAntideriv_ofReal (M : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedAntideriv M (fun y ↦ (g y : ℂ)) x = (realIteratedAntideriv M g x : ℂ) := by
  induction M generalizing x with
  | zero => simp
  | succ M ih =>
      rw [iteratedAntideriv_succ, realIteratedAntideriv_succ, ← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun y _ ↦ ih y

private lemma intervalIntegrable_realIteratedAntideriv {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    ∀ (M : ℕ) (a b : ℝ), IntervalIntegrable (realIteratedAntideriv M g) volume a b
  | 0, a, b => by
      simpa only [show realIteratedAntideriv 0 g = g from funext (realIteratedAntideriv_zero g)]
        using hg a b
  | M + 1, a, b =>
      (by simpa only [show realIteratedAntideriv (M + 1) g =
          fun x ↦ ∫ y in (0 : ℝ)..x, realIteratedAntideriv M g y from
            funext (realIteratedAntideriv_succ M g)] using
          intervalIntegral.continuous_primitive
            (intervalIntegrable_realIteratedAntideriv hg M) 0 :
        Continuous (realIteratedAntideriv (M + 1) g)).intervalIntegrable a b

private lemma realIteratedAntideriv_const_mul (f : ℝ → ℝ) (c : ℝ) (M : ℕ) (x : ℝ) :
    realIteratedAntideriv M (fun y ↦ c * f y) x = c * realIteratedAntideriv M f x := by
  induction M generalizing x with
  | zero => simp
  | succ M ih =>
      simp only [realIteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y, intervalIntegral.integral_const_mul]

private lemma realIteratedAntideriv_sub {f g : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) (M : ℕ) (x : ℝ) :
    realIteratedAntideriv M (fun y ↦ f y - g y) x =
      realIteratedAntideriv M f x - realIteratedAntideriv M g x := by
  induction M generalizing x with
  | zero => simp
  | succ M ih =>
      simp only [realIteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_sub (intervalIntegrable_realIteratedAntideriv hf M 0 x)
          (intervalIntegrable_realIteratedAntideriv hg M 0 x)]

private lemma realIteratedAntideriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (M : ℕ) (x : ℝ) :
    realIteratedAntideriv M (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, realIteratedAntideriv M (f i) x := by
  induction M generalizing x with
  | zero => simp
  | succ M ih =>
      simp only [realIteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_finsetSum fun i hi ↦
          intervalIntegrable_realIteratedAntideriv (fun a b ↦ (hf i hi).intervalIntegrable a b)
            M 0 x]

private lemma realIteratedAntideriv_add_right (k m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    realIteratedAntideriv (k + m) f x = realIteratedAntideriv k (realIteratedAntideriv m f) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_right_comm, realIteratedAntideriv_succ, realIteratedAntideriv_succ]
      exact intervalIntegral.integral_congr fun y _ ↦ ih y

private lemma realIteratedAntideriv_id (k : ℕ) (x : ℝ) :
    realIteratedAntideriv k (fun y : ℝ ↦ y) x = x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [realIteratedAntideriv_succ, intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        Nat.factorial_succ (k + 1)]
      push_cast; field_simp

/-- Even-order trigonometric iterated antiderivative identity (`fkoqy.tex:788`). -/
theorem realIteratedAntideriv_sin_div_even {N : ℕ} (hNeven : Even N) {a : ℝ} (ha : a ≠ 0)
    (x : ℝ) :
    Real.sin (a * x) / a ^ (N + 1) =
      (-1 : ℝ) ^ (N / 2) * realIteratedAntideriv N (fun y ↦ Real.sin (a * y) / a) x +
        ∑ j ∈ Finset.range (N / 2),
          (-1 : ℝ) ^ j / (((2 * j + 1).factorial : ℝ) * a ^ (N - 2 * j)) * x ^ (2 * j + 1) := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hNeven
  rw [Nat.mul_div_right m two_pos]
  clear hNeven
  have h1 (y : ℝ) : realIteratedAntideriv 1 (fun u ↦ Real.sin (a * u) / a) y =
      (1 - Real.cos (a * y)) / a ^ 2 := by
    rw [realIteratedAntideriv_succ, show realIteratedAntideriv 0 (fun u ↦ Real.sin (a * u) / a) =
        fun u ↦ Real.sin (a * u) / a from funext (realIteratedAntideriv_zero _),
      intervalIntegral.integral_div]
    have hc := intervalIntegral.integral_comp_mul_left Real.sin ha (a := 0) (b := y)
    rw [mul_zero, integral_sin, Real.cos_zero, smul_eq_mul] at hc; rw [hc]; ring
  have h2 (w : ℝ) : realIteratedAntideriv 2 (fun u ↦ Real.sin (a * u) / a) w =
      (1 / a ^ 2) * w - (1 / a ^ 2) * (Real.sin (a * w) / a) := by
    rw [realIteratedAntideriv_succ, intervalIntegral.integral_congr fun y _ ↦ h1 y,
      intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable 0 w),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hc := intervalIntegral.integral_comp_mul_left Real.cos ha (a := 0) (b := w)
    rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hc
    rw [hc]; field_simp [ha]
  induction m with
  | zero => simp
  | succ k ih =>
      have hsplit : realIteratedAntideriv (2 * (k + 1)) (fun y ↦ Real.sin (a * y) / a) x =
          (1 / a ^ 2) * (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) -
            (1 / a ^ 2) * realIteratedAntideriv (2 * k) (fun y ↦ Real.sin (a * y) / a) x := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, realIteratedAntideriv_add_right,
          show realIteratedAntideriv 2 (fun y ↦ Real.sin (a * y) / a) =
            fun w ↦ (1 / a ^ 2) * w - (1 / a ^ 2) * (Real.sin (a * w) / a) from funext h2,
          realIteratedAntideriv_sub (fun u v ↦ (by fun_prop : Continuous _).intervalIntegrable u v)
            (fun u v ↦ (by fun_prop : Continuous _).intervalIntegrable u v),
          realIteratedAntideriv_const_mul, realIteratedAntideriv_const_mul,
          realIteratedAntideriv_id]
      have ih_div := congr_arg (· / a ^ 2) ih
      rw [show Real.sin (a * x) / a ^ (2 * k + 1) / a ^ 2 =
          Real.sin (a * x) / a ^ (2 * (k + 1) + 1) by
            rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, div_div, ← pow_add],
        add_div, Finset.sum_div] at ih_div
      have hterm_k : (-1 : ℝ) ^ k * realIteratedAntideriv (2 * k)
          (fun y ↦ Real.sin (a * y) / a) x / a ^ 2 =
          (-1 : ℝ) ^ (k + 1) * realIteratedAntideriv (2 * (k + 1))
            (fun y ↦ Real.sin (a * y) / a) x +
            (-1 : ℝ) ^ k / (((2 * k + 1).factorial : ℝ) * a ^ (2 * (k + 1) - 2 * k)) *
              x ^ (2 * k + 1) := by
        rw [hsplit, show 2 * (k + 1) - 2 * k = 2 by omega, pow_succ (-1 : ℝ)]; ring
      have hsum_eq :
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j / (((2 * j + 1).factorial : ℝ) *
              a ^ (2 * k - 2 * j)) * x ^ (2 * j + 1) / a ^ 2 =
            ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j / (((2 * j + 1).factorial : ℝ) *
              a ^ (2 * (k + 1) - 2 * j)) * x ^ (2 * j + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' : j < k := Finset.mem_range.mp hj
          rw [show 2 * (k + 1) - 2 * j = (2 * k - 2 * j) + 2 by omega, pow_add]; ring
      rw [ih_div, hterm_k, hsum_eq, Finset.sum_range_succ]; ring

/-- Odd-order trigonometric iterated antiderivative identity (`fkoqy.tex:792`). -/
theorem realIteratedAntideriv_cos_div_odd {N : ℕ} (hNodd : Odd N) {a : ℝ} (ha : a ≠ 0)
    (x : ℝ) :
    Real.sin (a * x) / a ^ (N + 1) =
      (-1 : ℝ) ^ (N / 2) * realIteratedAntideriv N (fun y ↦ Real.cos (a * y) / a) x +
        ∑ j ∈ Finset.range (N / 2),
          (-1 : ℝ) ^ j / (((2 * j + 1).factorial : ℝ) * a ^ (N - 2 * j)) * x ^ (2 * j + 1) := by
  obtain ⟨m, rfl⟩ := hNodd
  rw [show (2 * m + 1) / 2 = m by omega]
  have hinner : realIteratedAntideriv 1 (fun y ↦ Real.cos (a * y) / a) =
      fun y ↦ (1 / a) * (Real.sin (a * y) / a) := by
    ext y
    rw [realIteratedAntideriv_succ, show realIteratedAntideriv 0 (fun u ↦ Real.cos (a * u) / a) =
        fun u ↦ Real.cos (a * u) / a from funext (realIteratedAntideriv_zero _),
      intervalIntegral.integral_div]
    have hc := intervalIntegral.integral_comp_mul_left Real.cos ha (a := 0) (b := y)
    rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hc; rw [hc]; ring
  rw [show 2 * m + 1 = 2 * m + 1 from rfl, realIteratedAntideriv_add_right, hinner,
    realIteratedAntideriv_const_mul]
  have hev := congr_arg (· / a) (realIteratedAntideriv_sin_div_even (even_two_mul m) ha x)
  rw [Nat.mul_div_right m two_pos] at hev
  rw [show Real.sin (a * x) / a ^ (2 * m + 1 + 1) = (Real.sin (a * x) / a ^ (2 * m + 1)) / a by
      rw [pow_succ]; ring, hev, add_div, Finset.sum_div]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < m := Finset.mem_range.mp hj
    rw [show 2 * m + 1 - 2 * j = (2 * m - 2 * j) + 1 by omega, pow_succ]; ring

private lemma symmetric_monomialII_stepDatum_partialSum (N : ℕ) (t x : ℝ) (M : ℕ) :
    (∑ k ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), if k = 0 then (0 : ℂ) else
      periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) /
        (k : ℂ) ^ N * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      ((∑ n ∈ Finset.range M, -(4 / Real.pi) *
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ (N + 1)) *
        Real.sin ((2 * n + 1 : ℝ) * x) : ℝ) : ℂ) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, Complex.ofReal_add, ← ih]
      have hset : Finset.Icc (-((2 * (M + 1) : ℕ) : ℤ)) ((2 * (M + 1) : ℕ) : ℤ) =
          insert ((2 * M + 2 : ℕ) : ℤ) (insert (-((2 * M + 2 : ℕ) : ℤ))
            (insert ((2 * M + 1 : ℕ) : ℤ) (insert (-((2 * M + 1 : ℕ) : ℤ))
              (Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ))))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hev1 :
          periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) ((2 * M + 2 : ℕ) : ℤ) = 0 := by
        rw [periodicFourierCoeff_stepDatum]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨M + 1, by omega⟩ h
      have hev2 :
          periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) (-((2 * M + 2 : ℕ) : ℤ)) = 0 := by
        rw [periodicFourierCoeff_stepDatum]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨-(M + 1 : ℤ), by omega⟩ h
      have hodd1 : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) ((2 * M + 1 : ℕ) : ℤ) =
          2 * Complex.I / (Real.pi * ((2 * M + 1 : ℕ) : ℂ)) := by
        rw [periodicFourierCoeff_stepDatum]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨M, by omega⟩)
      have hodd2 : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) (-((2 * M + 1 : ℕ) : ℤ)) =
          -(2 * Complex.I / (Real.pi * ((2 * M + 1 : ℕ) : ℂ))) := by
        rw [periodicFourierCoeff_stepDatum,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨-(M : ℤ) - 1, by omega⟩),
          Int.cast_neg, Int.cast_natCast, mul_neg, div_neg]
      rw [hset,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp only [show ((2 * M + 2 : ℕ) : ℤ) ≠ 0 by omega,
        show -((2 * M + 2 : ℕ) : ℤ) ≠ 0 by omega,
        show ((2 * M + 1 : ℕ) : ℤ) ≠ 0 by omega,
        show -((2 * M + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte,
        hev1, hev2, hodd1, hodd2, zero_mul, zero_div, zero_add]
      let mR : ℝ := (2 * M + 1 : ℕ)
      let mC : ℂ := (mR : ℂ)
      have hmC : mC ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [mR]; positivity)
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      simp only [Int.cast_neg, Int.cast_natCast]
      have hmR_cast : ((2 * M + 1 : ℕ) : ℝ) = mR := rfl
      have hmC_cast : ((2 * M + 1 : ℕ) : ℂ) = mC := rfl
      rw [hmR_cast, hmC_cast]
      have hsin_symm : (Real.sin ((-mR) ^ N * t) : ℂ) / (-mC) ^ N =
          (Real.sin (mR ^ N * t) : ℂ) / mC ^ N := by
        rcases Nat.even_or_odd N with hev | hodd
        · rw [hev.neg_pow, hev.neg_pow]
        · rw [hodd.neg_pow, hodd.neg_pow, neg_mul, Real.sin_neg, Complex.ofReal_neg,
            neg_div_neg_eq]
      have hexp : Complex.exp (Complex.I * mC * (x : ℂ)) -
          Complex.exp (Complex.I * (-mC) * (x : ℂ)) = 2 * Complex.I * (Real.sin (mR * x) : ℂ) := by
        rw [show Complex.I * mC * (x : ℂ) = ((mR * x : ℝ) : ℂ) * Complex.I by simp [mC]; ring,
          show Complex.I * (-mC) * (x : ℂ) = ((-(mR * x) : ℝ) : ℂ) * Complex.I by simp [mC]; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
          Complex.sin_neg, Complex.ofReal_sin]; ring
      have hstep : 2 * Complex.I / (Real.pi * mC) * (Real.sin (mR ^ N * t) : ℂ) / mC ^ N *
            Complex.exp (Complex.I * mC * (x : ℂ)) +
          -(2 * Complex.I / (Real.pi * mC)) * (Real.sin ((-mR) ^ N * t) : ℂ) / (-mC) ^ N *
            Complex.exp (Complex.I * (-mC) * (x : ℂ)) =
          ((-(4 / Real.pi) * (Real.sin (mR ^ N * t) / mR ^ (N + 1)) *
            Real.sin (mR * x) : ℝ) : ℂ) := by
        rw [mul_div_assoc (-(2 * Complex.I / (Real.pi * mC))), hsin_symm]
        calc
          _ = (2 * Complex.I / (Real.pi * mC)) * ((Real.sin (mR ^ N * t) : ℂ) / mC ^ N) *
                (Complex.exp (Complex.I * mC * (x : ℂ)) -
                  Complex.exp (Complex.I * (-mC) * (x : ℂ))) := by ring
          _ = (2 * Complex.I / (Real.pi * mC)) * ((Real.sin (mR ^ N * t) : ℂ) / mC ^ N) *
                (2 * Complex.I * (Real.sin (mR * x) : ℂ)) := by rw [hexp]
          _ = ((-(4 / Real.pi) * (Real.sin (mR ^ N * t) / mR ^ (N + 1)) *
                Real.sin (mR * x) : ℝ) : ℂ) := by
              have hmR_ne : (mR : ℂ) ≠ 0 :=
                by exact_mod_cast (by dsimp [mR]; positivity : mR ≠ 0)
              simp only [mC, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
                Complex.ofReal_ofNat, Complex.ofReal_pow, pow_succ]
              field_simp [hpi, hmR_ne]
              linear_combination 4 * (Real.sin (mR ^ N * t) : ℂ) * (Real.sin (mR * x) : ℂ) *
                Complex.I_sq
      rw [← add_assoc, hstep,
        show (2 * (M : ℝ) + 1) = mR by dsimp [mR]; push_cast; ring, add_comm]

/-- Real one-sided series representation (`fkoqy.tex:784`) of `monomialII N stepDatum t x` for
every $N \ge 2$ and $t, x \in \mathbb{R}$. -/
theorem monomialII_stepDatum_eq_real {N : ℕ} (hN : 2 ≤ N) (t x : ℝ) :
    HasSum
      (fun n : ℕ ↦ -(4 / Real.pi) *
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ (N + 1)) *
        Real.sin ((2 * n + 1 : ℝ) * x))
      (monomialII N (fun y ↦ (stepDatum y : ℂ)) t x).re ∧
    monomialII N (fun y ↦ (stepDatum y : ℂ)) t x =
      ((monomialII N (fun y ↦ (stepDatum y : ℂ)) t x).re : ℂ) := by
  let a : ℕ → ℝ := fun n ↦ -(4 / Real.pi) *
    (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ (N + 1)) *
    Real.sin ((2 * n + 1 : ℝ) * x)
  have hsum_a : Summable a := by
    refine Summable.of_norm_bounded
      ((summable_sin_odd_pow_div (N := N) (m := N + 1) (by omega) t).norm.mul_left (4 / Real.pi))
      fun n ↦ ?_
    simp only [a, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hhas_R : Tendsto (fun M : ℕ ↦ ((∑ n ∈ Finset.range M, a n : ℝ) : ℂ))
      atTop (𝓝 ((∑' n : ℕ, a n : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hsum_a.hasSum.tendsto_sum_nat
  have htwo : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hhas_II := ((summable_monomialII_term hN boundedVariationOn_complex_stepDatum t x).hasSum
    |>.comp tendsto_Icc_neg_atTop_cor).comp htwo
  have heq : monomialII N (fun y ↦ (stepDatum y : ℂ)) t x = ((∑' n : ℕ, a n : ℝ) : ℂ) :=
    tendsto_nhds_unique (by simp only [monomialII_apply]; exact hhas_II)
      (hhas_R.congr fun M ↦ (symmetric_monomialII_stepDatum_partialSum N t x M).symm)
  rw [heq, Complex.ofReal_re]; exact ⟨hsum_a.hasSum, rfl⟩

private lemma tendsto_realIteratedAntideriv_ae_of_bound {S : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hS_cont : ∀ M : ℕ, Continuous (S M)) (hB : ∀ (M : ℕ) (z : ℝ), |S M z| ≤ B)
    (hB0 : 0 ≤ B) (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hae : ∀ᵐ z ∂volume, z ∈ Set.Ioc 0 (2 * Real.pi) → Tendsto (fun M ↦ S M z) atTop (𝓝 (g z))) :
    ∀ k : ℕ,
      (∀ M : ℕ, Continuous (realIteratedAntideriv k (S M))) ∧
      (∀ M : ℕ, ∀ x ∈ Set.Icc 0 (2 * Real.pi),
        |realIteratedAntideriv k (S M) x| ≤ B * (2 * Real.pi) ^ k) ∧
      (∀ᵐ z ∂volume, z ∈ Set.Ioc 0 (2 * Real.pi) →
        Tendsto (fun M ↦ realIteratedAntideriv k (S M) z) atTop
          (𝓝 (realIteratedAntideriv k g z)))
  | 0 => ⟨fun M ↦ by
        have h0 : realIteratedAntideriv 0 (S M) = S M := funext (realIteratedAntideriv_zero _)
        rw [h0]
        exact hS_cont M,
      fun M x _ ↦ by simpa using hB M x,
      hae.mono fun z hz hz_mem ↦ by simpa using hz hz_mem⟩
  | k + 1 => by
      obtain ⟨ih_cont, ih_bd, ih_ae⟩ :=
        tendsto_realIteratedAntideriv_ae_of_bound hS_cont hB hB0 hg_int hae k
      have hcont (M : ℕ) : Continuous (realIteratedAntideriv (k + 1) (S M)) := by
        have h1 : realIteratedAntideriv (k + 1) (S M) =
            fun x ↦ ∫ y in (0 : ℝ)..x, realIteratedAntideriv k (S M) y :=
          funext (realIteratedAntideriv_succ k (S M))
        rw [h1]
        exact intervalIntegral.continuous_primitive
          (fun a b ↦ (ih_cont M).intervalIntegrable a b) 0
      have hbd (M : ℕ) (x : ℝ) (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
          |realIteratedAntideriv (k + 1) (S M) x| ≤ B * (2 * Real.pi) ^ (k + 1) := by
        rw [realIteratedAntideriv_succ]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
          (C := B * (2 * Real.pi) ^ k) fun z hz ↦ by
            rw [Set.uIoc_of_le hx.1] at hz; rw [Real.norm_eq_abs]
            exact ih_bd M z ⟨hz.1.le, hz.2.trans hx.2⟩
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hle
        exact hle.trans (by
          rw [pow_succ (2 * Real.pi) k, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hB0 (pow_nonneg Real.two_pi_pos.le _)))
      refine ⟨hcont, hbd, ih_ae.mono fun x _ hx ↦ ?_⟩
      have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (Set.Ioc 0 x)) (F := fun M z ↦ realIteratedAntideriv k (S M) z)
        (f := realIteratedAntideriv k g) (bound := fun _ ↦ B * (2 * Real.pi) ^ k)
        (fun M ↦ (ih_cont M).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun M ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz ↦ by
          rw [Real.norm_eq_abs]; exact ih_bd M z ⟨hz.1.le, hz.2.trans hx.2⟩))
        (by rw [ae_restrict_iff' measurableSet_Ioc]
            exact ih_ae.mono fun z hz hzx ↦ hz ⟨hzx.1, hzx.2.trans hx.2⟩)
      simp_rw [← intervalIntegral.integral_of_le hx.1.le] at hdom
      simpa only [realIteratedAntideriv_succ] using hdom

private lemma tendsto_realIteratedAntideriv_succ_of_bound {S : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hS_cont : ∀ M : ℕ, Continuous (S M)) (hB : ∀ (M : ℕ) (z : ℝ), |S M z| ≤ B)
    (hB0 : 0 ≤ B) (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hae : ∀ᵐ z ∂volume, z ∈ Set.Ioc 0 (2 * Real.pi) → Tendsto (fun M ↦ S M z) atTop (𝓝 (g z)))
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    Tendsto (fun M ↦ realIteratedAntideriv (k + 1) (S M) x) atTop
      (𝓝 (realIteratedAntideriv (k + 1) g x)) := by
  obtain ⟨ih_cont, ih_bd, ih_ae⟩ :=
    tendsto_realIteratedAntideriv_ae_of_bound hS_cont hB hB0 hg_int hae k
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc 0 x)) (F := fun M z ↦ realIteratedAntideriv k (S M) z)
    (f := realIteratedAntideriv k g) (bound := fun _ ↦ B * (2 * Real.pi) ^ k)
    (fun M ↦ (ih_cont M).aestronglyMeasurable) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun M ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun z hz ↦ by
      rw [Real.norm_eq_abs]; exact ih_bd M z ⟨hz.1.le, hz.2.trans hx.2⟩))
    (by rw [ae_restrict_iff' measurableSet_Ioc]
        exact ih_ae.mono fun z hz hzx ↦ hz ⟨hzx.1, hzx.2.trans hx.2⟩)
  simp_rw [← intervalIntegral.integral_of_le hx.1] at hdom
  simpa only [realIteratedAntideriv_succ] using hdom

/-- **Corollary 3.3, $\mathrm{II}$-component (`\label{sol-ge-eqN-ivs}`, `fkoqy.tex:769-795`)**:
for $N \ge 2$, $p \in \mathbb{N}$, $q > 0$, and every $x \in [0, 2\pi]$, the real $\mathrm{II}$
step series equals $(-1)^{\lfloor N / 2 \rfloor}$ times the $N$-fold antiderivative of the box
combination plus $\sum_{j < \lfloor N/2 \rfloor} D_j x^{2j+1}$. -/
theorem monomialII_stepDatum_eq_box_antideriv {N : ℕ} (hN : 2 ≤ N) (p : ℕ) {q : ℕ} (hq : 0 < q)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    (monomialII N (fun y ↦ (stepDatum y : ℂ)) (Real.pi * (p : ℝ) / (q : ℝ)) x).re =
      (-1 : ℝ) ^ (N / 2) *
          realIteratedAntideriv N
            (fun z ↦ ∑ j ∈ Finset.range (2 * q),
              (if Even N then stepSinEvenCoeff N p q j else stepSinOddCoeff N p q j) *
                boxFun j q z) x +
        ∑ j ∈ Finset.range (N / 2), monomialStepD N p q j * x ^ (2 * j + 1) := by
  let t : ℝ := Real.pi * (p : ℝ) / (q : ℝ)
  let b : ℕ → ℝ := fun j ↦
    if Even N then stepSinEvenCoeff N p q j else stepSinOddCoeff N p q j
  let g_box : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (2 * q), b j * boxFun j q z
  let f_n : ℕ → ℝ → ℝ := fun n z ↦
    -(4 / Real.pi) * (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / (2 * n + 1 : ℝ)) *
      (if Even N then Real.sin ((2 * n + 1 : ℝ) * z) else Real.cos ((2 * n + 1 : ℝ) * z))
  let S : ℕ → ℝ → ℝ := fun M z ↦ ∑ n ∈ Finset.range M, f_n n z
  have hS_cont (M : ℕ) : Continuous (S M) := continuous_finset_sum_cor _ _ fun n _ ↦ by
    dsimp [f_n]; split_ifs <;> fun_prop
  have hg_int (u v : ℝ) : IntervalIntegrable g_box volume u v := by
    have hm : Measurable g_box := Finset.measurable_sum _ fun j _ ↦ by
      refine Measurable.const_mul ?_ _; simp only [boxFun_def]
      exact Measurable.ite
        ((MeasurableSet.const _).inter (measurableSet_Ici.inter measurableSet_Iio))
        measurable_const measurable_const
    have hbd (a c : ℝ) (hac : a ≤ c) : IntervalIntegrable g_box volume a c := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
      refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
        (M := ∑ j ∈ Finset.range (2 * q), |b j|) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, boxFun_apply]; split_ifs <;> simp [abs_nonneg]
    exact (le_total u v).elim (hbd u v) fun hvu ↦ (hbd v u hvu).symm
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ (M : ℕ) (z : ℝ), |S M z| ≤ B := by
    rcases Nat.even_or_odd N with hev | hodd
    · obtain ⟨B, hB⟩ := exists_bound_partialSum_stepSinEven (by omega : 1 ≤ N) hev p hq
      exact ⟨B, fun M z ↦ by simpa [S, f_n, hev, t] using hB M z⟩
    · obtain ⟨B, hB⟩ := exists_bound_partialSum_stepSinOdd (by omega : 1 ≤ N) hodd p hq
      have hne : ¬ Even N := Nat.not_even_iff_odd.mpr hodd
      exact ⟨B, fun M z ↦ by simpa [S, f_n, hne, t] using hB M z⟩
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hae : ∀ᵐ z ∂volume, z ∈ Set.Ioc 0 (2 * Real.pi) →
      Tendsto (fun M ↦ S M z) atTop (𝓝 (g_box z)) := by
    let P : Set ℝ :=
      ↑((Finset.range (2 * q + 1)).image (fun j : ℕ ↦ Real.pi * (j : ℝ) / (q : ℝ)))
    have hae_not : ∀ᵐ z ∂volume, z ∉ P := mem_ae_iff.mpr
      (by simpa [Set.compl_ofPred] using (Finset.finite_toSet _).measure_zero volume)
    refine hae_not.mono fun z hzP hz_mem ↦ ?_
    have hz_lt : z < 2 * Real.pi := lt_of_le_of_ne hz_mem.2 fun h_eq ↦ hzP
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨2 * q, Finset.mem_range.mpr (by omega), by
        push_cast; field_simp [hqR.ne']; rw [mul_comm, h_eq]⟩))
    let j₀ : ℕ := ⌊z * (q : ℝ) / Real.pi⌋₊
    have hnn : 0 ≤ z * (q : ℝ) / Real.pi :=
      div_nonneg (mul_nonneg hz_mem.1.le hqR.le) Real.pi_pos.le
    have hj₀ : j₀ < 2 * q :=
      (Nat.floor_lt hnn).mpr ((div_lt_iff₀ Real.pi_pos).mpr (by push_cast; nlinarith [hz_lt]))
    have hz_Ico :
        z ∈ Set.Ico (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ)) := by
      have hlt := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (z * (q : ℝ) / Real.pi))
      exact ⟨(div_le_iff₀ hqR).mpr (by linarith [(le_div_iff₀ Real.pi_pos).mp (Nat.floor_le hnn)]),
        (lt_div_iff₀ hqR).mpr (by linarith)⟩
    have hj₀_lt : Real.pi * (j₀ : ℝ) / (q : ℝ) < z := lt_of_le_of_ne hz_Ico.1 fun h_eq ↦ hzP
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j₀, Finset.mem_range.mpr (by omega), h_eq⟩))
    rcases Nat.even_or_odd N with hev | hodd
    · have hconv := beam_le1_sin_even hN hev p hq hj₀ ⟨hj₀_lt, hz_Ico.2⟩
      rw [hasOneSidedSum_iff] at hconv; simpa [S, f_n, g_box, b, hev, t] using hconv
    · have hconv := beam_le1_sin_odd hN hodd p hq hj₀ ⟨hj₀_lt, hz_Ico.2⟩
      have hne : ¬ Even N := Nat.not_even_iff_odd.mpr hodd
      rw [hasOneSidedSum_iff] at hconv; simpa [S, f_n, g_box, b, hne, t] using hconv
  obtain ⟨k, hkN⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ N)
  have hS_tend := tendsto_realIteratedAntideriv_succ_of_bound hS_cont hB hB0 hg_int hae k hx
  rw [← hkN] at hS_tend
  dsimp only [g_box, b] at hS_tend
  have hterm_eq (n : ℕ) :
      -(4 / Real.pi) *
          (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ (N + 1)) *
          Real.sin ((2 * n + 1 : ℝ) * x) =
        (-1 : ℝ) ^ (N / 2) * realIteratedAntideriv N (f_n n) x +
          ∑ j ∈ Finset.range (N / 2),
            ((-1 : ℝ) ^ (j + 1) * 4 / (Real.pi * ((2 * j + 1).factorial : ℝ))) *
              (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) /
                ((2 * n + 1 : ℕ) : ℝ) ^ (N - 2 * j)) * x ^ (2 * j + 1) := by
    let m : ℝ := (2 * n + 1 : ℕ)
    have hm : (2 * (n : ℝ) + 1) = m := by dsimp [m]; push_cast; ring
    have hm_ne : m ≠ 0 := by dsimp [m]; positivity
    have htrig : Real.sin (m * x) / m ^ (N + 1) =
        (-1 : ℝ) ^ (N / 2) * realIteratedAntideriv N
          (fun y ↦ (if Even N then Real.sin (m * y) else Real.cos (m * y)) / m) x +
          ∑ j ∈ Finset.range (N / 2),
            (-1 : ℝ) ^ j / (((2 * j + 1).factorial : ℝ) * m ^ (N - 2 * j)) * x ^ (2 * j + 1) := by
      rcases Nat.even_or_odd N with hev | hodd
      · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
        exact realIteratedAntideriv_sin_div_even hev hm_ne x
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)]
        exact realIteratedAntideriv_cos_div_odd hodd hm_ne x
    have hfn : f_n n = fun y ↦ (-(4 / Real.pi) * Real.sin (m ^ N * t)) *
        ((if Even N then Real.sin (m * y) else Real.cos (m * y)) / m) := by
      ext y; dsimp [f_n, m]; simp_rw [hm]; ring
    rw [hfn, realIteratedAntideriv_const_mul,
      show -(4 / Real.pi) * (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) /
          ((2 * n + 1 : ℕ) : ℝ) ^ (N + 1)) * Real.sin ((2 * (n : ℝ) + 1) * x) =
        (-(4 / Real.pi) * Real.sin (m ^ N * t)) * (Real.sin (m * x) / m ^ (N + 1)) by
        dsimp [m]; push_cast; ring,
      htrig, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ (-1 : ℝ)]; dsimp [m]; push_cast; ring
  have hpart (M : ℕ) :
      (∑ n ∈ Finset.range M, -(4 / Real.pi) *
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ (N + 1)) *
        Real.sin ((2 * n + 1 : ℝ) * x)) =
        (-1 : ℝ) ^ (N / 2) * realIteratedAntideriv N (S M) x +
          ∑ j ∈ Finset.range (N / 2),
            (((-1 : ℝ) ^ (j + 1) * 4 / (Real.pi * ((2 * j + 1).factorial : ℝ))) *
              ∑ n ∈ Finset.range M, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) /
                ((2 * n + 1 : ℕ) : ℝ) ^ (N - 2 * j)) * x ^ (2 * j + 1) := by
    rw [Finset.sum_congr rfl fun n _ ↦ hterm_eq n, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← realIteratedAntideriv_finset_sum _ _ fun n _ ↦ by dsimp [f_n]; split_ifs <;> fun_prop]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hD_tend : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (N / 2),
        (((-1 : ℝ) ^ (j + 1) * 4 / (Real.pi * ((2 * j + 1).factorial : ℝ))) *
          ∑ n ∈ Finset.range M, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) /
            ((2 * n + 1 : ℕ) : ℝ) ^ (N - 2 * j)) * x ^ (2 * j + 1))
      atTop (𝓝 (∑ j ∈ Finset.range (N / 2), monomialStepD N p q j * x ^ (2 * j + 1))) :=
    tendsto_finset_sum_cor _ fun j hj ↦ by
      rw [monomialStepD_apply]
      have hterm_j := (summable_monomialStepD_term (Finset.mem_range.mp hj) p q).hasSum
      exact (hterm_j.tendsto_sum_nat.const_mul _).mul_const _
  refine tendsto_nhds_unique (monomialII_stepDatum_eq_real hN t x).1.tendsto_sum_nat ?_
  have hsum_tend := (hS_tend.const_mul ((-1 : ℝ) ^ (N / 2))).add hD_tend
  exact hsum_tend.congr fun M ↦ (hpart M).symm

/-- On $[0, 2\pi)$, real iterated antiderivatives agree (via coercion) with
`periodicBlockAntideriv`. -/
theorem periodicBlockAntideriv_ofReal_eq (M : ℕ) (g : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (2 * Real.pi)) :
    periodicBlockAntideriv M (fun y ↦ (g y : ℂ)) x = (realIteratedAntideriv M g x : ℂ) := by
  rw [periodicBlockAntideriv_eq_iteratedAntideriv_of_mem_Ico M _ hx, iteratedAntideriv_ofReal]

/-- **Corollary 3.3 (`\label{sol-ge-eqN-ivs}`, `(3.9)`–`(3.10)`, `fkoqy.tex:769-795`)**: at
rational times $t^* = \pi p / q$ ($p \in \mathbb{N}, q > 0, N \ge 2$) and on every open
subinterval $(\pi j_0 / q, \pi (j_0 + 1) / q)$ ($j_0 < 2q$), the full step-datum series `(3.84)`
converges one-sidedly to the $\sigma^{j,q}$ revival sum plus $(-1)^{\lfloor N/2 \rfloor}
\partial_x^{-N} \sum b_j \sigma^{j,q}$ plus $\sum_{j < \lfloor N/2 \rfloor} D_j x^{2j+1}$. -/
theorem cor_sol_ge_eqN_ivs {N : ℕ} (hN : 2 ≤ N) (p : ℕ) {q j₀ : ℕ} (hq : 0 < q)
    (hj₀ : j₀ < 2 * q) {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi * (j₀ : ℝ) / (q : ℝ)) (Real.pi * ((j₀ : ℝ) + 1) / (q : ℝ))) :
    HasOneSidedSum
      (fun n : ℕ ↦
        -(4 / Real.pi) *
            (Real.cos (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
              (2 * n + 1 : ℝ)) *
            Real.sin ((2 * n + 1 : ℝ) * x) +
          -(4 / Real.pi) *
            (Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) /
              ((2 * n + 1 : ℕ) : ℝ) ^ (N + 1)) *
            Real.sin ((2 * n + 1 : ℝ) * x))
      ((∑ j ∈ Finset.range (2 * q), stepCosCoeff N p q j * boxFun j q x) +
        (-1 : ℝ) ^ (N / 2) *
          realIteratedAntideriv N
            (fun z ↦ ∑ j ∈ Finset.range (2 * q),
              (if Even N then stepSinEvenCoeff N p q j else stepSinOddCoeff N p q j) *
                boxFun j q z) x +
        ∑ j ∈ Finset.range (N / 2), monomialStepD N p q j * x ^ (2 * j + 1)) := by
  have hI := beam_le1_cos hN p hq hj₀ hx
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx_Icc : x ∈ Set.Icc 0 (2 * Real.pi) := by
    refine ⟨le_trans (by positivity) hx.1.le, le_trans hx.2.le ((div_le_iff₀ hqR).mpr ?_)⟩
    have : ((j₀ : ℝ) + 1) ≤ 2 * (q : ℝ) := by exact_mod_cast (by omega : j₀ + 1 ≤ 2 * q)
    nlinarith [Real.pi_pos]
  have hII := HasSum.hasOneSidedSum
    (monomialII_stepDatum_eq_real hN (Real.pi * (p : ℝ) / (q : ℝ)) x).1
  rw [monomialII_stepDatum_eq_box_antideriv hN p hq hx_Icc] at hII
  simpa only [add_assoc] using hI.add hII

end

end Papers.arxiv_2309_14890
