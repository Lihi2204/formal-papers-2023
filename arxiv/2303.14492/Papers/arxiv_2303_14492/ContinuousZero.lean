module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "Characterization of the
   Bernoulli polynomials via the Raabe functional equation", arXiv:2303.14492 (v1),
   https://arxiv.org/abs/2303.14492. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_14492.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# $\mathscr{C}^0$ Solutions at $n = 0$ and $\mathscr{C}^n$ Solutions of $(\mathbb{E}_{n, a})$

This module formalizes the Riemann-sum limit formulas for continuous Raabe solutions, the
characterization of continuous real solutions of $(\mathbb{E}_{0, a})$ ($a \ge 2$) as constant
functions, the discontinuous rational-indicator counterexample $\mathbf{1}_{\mathbb{Q}}$, and the
characterization of $\mathscr{C}^n(\mathbb{R}, \mathbb{R})$ solutions of $(\mathbb{E}_{n, a})$ as
scalar multiples of the Bernoulli polynomial $B_n$, following `arXiv:2303.14492v1` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14492.bernoulliFun_add_one_sub`: forward-difference identity
  $B_n(x + 1) - B_n(x) = n x^{n - 1}$.
- `Papers.arxiv_2303_14492.iteratedDeriv_bernoulliFun_self`: $n$-th derivative identity
  $B_n^{(n)}(x) = n!$.
- `Papers.arxiv_2303_14492.tendsto_leftRiemannSum_pow`,
  `Papers.arxiv_2303_14492.tendsto_div_pow_eq_unitIntervalIntegral`,
  `Papers.arxiv_2303_14492.unitIntervalIntegral_eq_pow_mul`: regular $a^k$-subdivision left
  Riemann sum convergence and moving-unit-interval rescaling.
- `Papers.arxiv_2303_14492.continuous_satisfiesRaabe_zero_iff`: continuous real solutions of
  $(\mathbb{E}_{0, a})$ ($a \ge 2$) are precisely the constant functions.
- `Papers.arxiv_2303_14492.indicatorRat`,
  `Papers.arxiv_2303_14492.indicatorRat_satisfiesRaabe_zero`,
  `Papers.arxiv_2303_14492.not_const_indicatorRat`: $\mathbf{1}_{\mathbb{Q}}$ solves
  $(\mathbb{E}_{0, a})$ for all $a \ge 1$ and is non-constant.
- `Papers.arxiv_2303_14492.contDiff_satisfiesRaabe_iff`: $\mathscr{C}^n(\mathbb{R}, \mathbb{R})$
  solutions of $(\mathbb{E}_{n, a})$ ($a \ge 2$) are precisely $x \mapsto c B_n(x)$.

## Source correspondence

- Equations (1.2) and (1.3) (`main.tex:105-106`):
  `iteratedDeriv_bernoulliFun_self`, `bernoulliFun_add_one_sub`.
- Equations (3.3) and (3.8) (`main.tex:262, 350`):
  `tendsto_leftRiemannSum_pow`, `tendsto_pow_mul_eq_unitIntervalIntegral`,
  `tendsto_div_pow_eq_unitIntervalIntegral`, `unitIntervalIntegral_eq_pow_mul`.
- Theorem 3.3 (`main.tex:252-313`): `continuous_satisfiesRaabe_zero_iff`.
- Remark 3.4 (`main.tex:315-317`): `indicatorRat`, `indicatorRat_satisfiesRaabe_zero`,
  `not_const_indicatorRat`.
- Corollary 3.5 (`main.tex:321-327`): `contDiff_satisfiesRaabe_iff`.
-/

public section

noncomputable section

open scoped BigOperators
open Filter Finset MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2303_14492

/-! ### Preliminary identities for Bernoulli functions and moving-unit-interval integrals -/

/-- Subtracting $c B_n$ from a solution of $(\mathbb{E}_{n, a})$ ($a \ge 1$) yields another
solution of $(\mathbb{E}_{n, a})$. -/
theorem SatisfiesRaabe.sub_bernoulliFun {n a : ℕ} (ha : 1 ≤ a) {f : ℝ → ℝ}
    (hf : SatisfiesRaabe ℝ n a f) (c : ℝ) :
    SatisfiesRaabe ℝ n a (fun x ↦ f x - c * bernoulliFun n x) := by
  have hf_mem : f ∈ raabeSubmodule ℝ n a := (mem_raabeSubmodule_iff n a f).mpr hf
  have hb_mem : bernoulliFun n ∈ raabeSubmodule ℝ n a :=
    (mem_raabeSubmodule_iff n a _).mpr (bernoulliFun_satisfiesRaabe n ha)
  have hsub := (raabeSubmodule ℝ n a).sub_mem hf_mem ((raabeSubmodule ℝ n a).smul_mem c hb_mem)
  exact (mem_raabeSubmodule_iff n a _).mp hsub

/-- Any function of the form $x \mapsto c B_n(x) + \tau(x)$ with $\tau$ solving
$(\mathbb{E}_{n, a})$ ($a \ge 1$) also solves $(\mathbb{E}_{n, a})$. -/
theorem satisfiesRaabe_bernoulliFun_add {n a : ℕ} (ha : 1 ≤ a) (c : ℝ) {τ : ℝ → ℝ}
    (hτ : SatisfiesRaabe ℝ n a τ) {f : ℝ → ℝ}
    (hf_eq : ∀ x : ℝ, f x = c * bernoulliFun n x + τ x) :
    SatisfiesRaabe ℝ n a f := by
  have hb_mem : bernoulliFun n ∈ raabeSubmodule ℝ n a :=
    (mem_raabeSubmodule_iff n a _).mpr (bernoulliFun_satisfiesRaabe n ha)
  have hτ_mem : τ ∈ raabeSubmodule ℝ n a := (mem_raabeSubmodule_iff n a τ).mpr hτ
  have hsum := (raabeSubmodule ℝ n a).add_mem ((raabeSubmodule ℝ n a).smul_mem c hb_mem) hτ_mem
  have heq : f = c • bernoulliFun n + τ := by ext x; exact hf_eq x
  rw [← heq] at hsum
  exact (mem_raabeSubmodule_iff n a f).mp hsum

/-- Forward-difference identity $B_n(x + 1) - B_n(x) = n x^{n - 1}$ for the real Bernoulli
functions on $\mathbb{R}$. -/
theorem bernoulliFun_add_one_sub (n : ℕ) (x : ℝ) :
    bernoulliFun n (x + 1) - bernoulliFun n x = (n : ℝ) * x ^ (n - 1) := by
  have hpol := congrArg (fun p : ℚ[X] ↦ (Polynomial.map (algebraMap ℚ ℝ) p).eval x)
    (Polynomial.bernoulli_comp_one_add_X n)
  simp only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_pow,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    ← bernoulliPolyR_def, bernoulliPolyR_eval] at hpol
  rw [add_comm x 1, hpol]
  ring

private theorem iteratedDeriv_bernoulliFun_le :
    ∀ (m n : ℕ), m ≤ n →
      _root_.iteratedDeriv m (bernoulliFun n) =
        fun x ↦ ((Nat.descFactorial n m : ℕ) : ℝ) * bernoulliFun (n - m) x
  | 0, n, _ => by
    ext x
    simp
  | m + 1, n, hmn => by
    rw [iteratedDeriv_succ, iteratedDeriv_bernoulliFun_le m n (by omega)]
    ext x
    have hd : HasDerivAt
        (fun y : ℝ ↦ ((Nat.descFactorial n m : ℕ) : ℝ) * bernoulliFun (n - m) y)
        (((Nat.descFactorial n m : ℕ) : ℝ) *
          (((n - m : ℕ) : ℝ) * bernoulliFun (n - m - 1) x)) x :=
      (hasDerivAt_bernoulliFun (n - m) x).const_mul ((Nat.descFactorial n m : ℕ) : ℝ)
    rw [hd.deriv, Nat.descFactorial_succ, Nat.sub_sub, Nat.cast_mul]
    ring

/-- The $n$-th derivative of the $n$-th real Bernoulli function is constantly $n!$. -/
theorem iteratedDeriv_bernoulliFun_self (n : ℕ) (x : ℝ) :
    _root_.iteratedDeriv n (bernoulliFun n) x = (Nat.factorial n : ℝ) := by
  have h := congrFun (iteratedDeriv_bernoulliFun_le n n le_rfl) x
  simpa [Nat.descFactorial_self, bernoulliFun_zero] using h

/-- For a continuous function $f : \mathbb{R} \to \mathbb{R}$, the moving-unit-interval integral
$y \mapsto \int_y^{y + 1} f(t)\,dt$ is continuous on $\mathbb{R}$. -/
theorem continuous_unitIntervalIntegral {f : ℝ → ℝ} (hf_cont : Continuous f) :
    Continuous (fun y : ℝ ↦ ∫ t in y..(y + 1), f t) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ hf_cont.intervalIntegrable a b
  have hprim : Continuous (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t) :=
    intervalIntegral.continuous_primitive hint 0
  have heq : (fun y : ℝ ↦ ∫ t in y..(y + 1), f t) =
      fun y : ℝ ↦ (∫ t in (0 : ℝ)..(y + 1), f t) - ∫ t in (0 : ℝ)..y, f t := by
    ext y
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 y) (hint y (y + 1))
    linarith
  rw [heq]
  exact (hprim.comp (continuous_id.add continuous_const)).sub hprim

/-- Fundamental theorem of calculus for the moving-unit-interval integral: if $f : \mathbb{R} \to
\mathbb{R}$ is continuous, then $y \mapsto \int_y^{y + 1} f(t)\,dt$ has derivative $f(y + 1) -
f(y)$ at every $y \in \mathbb{R}$. -/
theorem hasDerivAt_unitIntervalIntegral {f : ℝ → ℝ} (hf_cont : Continuous f) (y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in u..(u + 1), f t) (f (y + 1) - f y) y := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ hf_cont.intervalIntegrable a b
  have hd0 : ∀ v : ℝ, HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t) (f v) v :=
    fun v ↦ intervalIntegral.integral_hasDerivAt_right (hint 0 v)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 v)) hf_cont.continuousAt
  have hd1 : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..(u + 1), f t) (f (y + 1)) y := by
    simpa [Function.comp_def] using (hd0 (y + 1)).comp y ((hasDerivAt_id y).add_const 1)
  have hd_sub := hd1.sub (hd0 y)
  have heq : ((fun u : ℝ ↦ ∫ t in (0 : ℝ)..(u + 1), f t) -
      fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t) =
      fun u : ℝ ↦ ∫ t in u..(u + 1), f t := by
    ext u
    simp only [Pi.sub_apply]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u (u + 1))
    linarith
  rwa [heq] at hd_sub

private lemma tendsto_one_div_pow_atTop {a : ℕ} (ha : 2 ≤ a) :
    Filter.Tendsto (fun k : ℕ ↦ 1 / ((a : ℝ) ^ k)) Filter.atTop (nhds 0) := by
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hr0 : 0 ≤ (1 : ℝ) / (a : ℝ) := by positivity
  have hr1 : (1 : ℝ) / (a : ℝ) < 1 := (div_lt_one (by linarith)).mpr ha1
  simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1

/-- For any $x \in \mathbb{R}$ and integer $a \ge 2$, $x / a^\ell \to 0$ as $\ell \to \infty$. -/
theorem tendsto_div_pow_atTop (x : ℝ) {a : ℕ} (ha : 2 ≤ a) :
    Filter.Tendsto (fun l : ℕ ↦ x / (a : ℝ) ^ l) Filter.atTop (nhds 0) := by
  have h := (tendsto_one_div_pow_atTop ha).const_mul x
  rw [mul_zero] at h
  exact h.congr fun l ↦ by ring

/-- Convergence of regular $a^k$-subdivision left Riemann sums: for any continuous function
$f : \mathbb{R} \to \mathbb{R}$, integer $a \ge 2$, and $x \in \mathbb{R}$,
$\frac{1}{a^k} \sum_{\ell = 0}^{a^k - 1} f(x + \ell / a^k) \to \int_x^{x + 1} f(t)\,dt$ as
$k \to \infty$. -/
theorem tendsto_leftRiemannSum_pow {a : ℕ} (ha : 2 ≤ a) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (x : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (1 / ((a ^ k : ℕ) : ℝ)) *
        ∑ l ∈ Finset.range (a ^ k), f (x + (l : ℝ) / ((a ^ k : ℕ) : ℝ)))
      Filter.atTop (nhds (∫ t in x..(x + 1), f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc x (x + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hpow0 := (Metric.tendsto_atTop.mp (tendsto_one_div_pow_atTop ha)) δ hδ_pos
  obtain ⟨N, hN⟩ := hpow0
  refine ⟨N, fun k hk ↦ ?_⟩
  set M : ℕ := a ^ k
  have hM_ge : 1 ≤ M := one_le_pow₀ (by omega : 1 ≤ a)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hmesh : 1 / (M : ℝ) < δ := by
    have hdist := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    simpa [M] using hdist
  let p : ℕ → ℝ := fun l ↦ x + (l : ℝ) / (M : ℝ)
  have hp0 : p 0 = x := by simp [p]
  have hpM : p M = x + 1 := by simp [p, div_self hM_ne]
  have hint : ∀ l < M, IntervalIntegrable f volume (p l) (p (l + 1)) :=
    fun l _ ↦ hf_cont.intervalIntegrable _ _
  have hsplit : ∫ t in x..(x + 1), f t =
      ∑ l ∈ Finset.range M, ∫ t in (p l)..(p (l + 1)), f t := by
    have hs := (intervalIntegral.sum_integral_adjacent_intervals hint).symm
    rwa [hp0, hpM] at hs
  have hconst : ∀ l ∈ Finset.range M,
      (1 / (M : ℝ)) * f (p l) = ∫ _ in (p l)..(p (l + 1)), f (p l) := by
    intro l _
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hstep : p (l + 1) - p l = 1 / (M : ℝ) := by
      simp only [p, Nat.cast_add, Nat.cast_one]
      ring
    rw [hstep]
  have hdiff : (1 / ((a ^ k : ℕ) : ℝ)) *
        (∑ l ∈ Finset.range (a ^ k), f (x + (l : ℝ) / ((a ^ k : ℕ) : ℝ))) -
        ∫ t in x..(x + 1), f t =
      ∑ l ∈ Finset.range M, ∫ t in (p l)..(p (l + 1)), (f (p l) - f t) := by
    change (1 / (M : ℝ)) * (∑ l ∈ Finset.range M, f (p l)) - ∫ t in x..(x + 1), f t = _
    rw [Finset.mul_sum, Finset.sum_congr rfl hconst, hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (intervalIntegral.integral_sub intervalIntegrable_const
      (hf_cont.intervalIntegrable _ _)).symm
  rw [dist_eq_norm, hdiff]
  have hterm_le : ∀ l ∈ Finset.range M,
      ‖∫ t in (p l)..(p (l + 1)), (f (p l) - f t)‖ ≤ (ε / 2) * (1 / (M : ℝ)) := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hstep_pos : p l ≤ p (l + 1) := by
      simp only [p, Nat.cast_add, Nat.cast_one]
      have : (l : ℝ) / (M : ℝ) ≤ ((l : ℝ) + 1) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hM_pos.le
      linarith
    have hstep_abs : |p (l + 1) - p l| = 1 / (M : ℝ) := by
      have hstep : p (l + 1) - p l = 1 / (M : ℝ) := by
        simp only [p, Nat.cast_add, Nat.cast_one]
        ring
      rw [hstep, abs_of_pos (by positivity)]
    rw [← hstep_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Set.uIoc_of_le hstep_pos] at ht
    have hpl_mem : p l ∈ Set.Icc x (x + 1) := by
      refine ⟨?_, ?_⟩
      · simp only [p]
        have : 0 ≤ (l : ℝ) / (M : ℝ) := by positivity
        linarith
      · simp only [p]
        have hlM : (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast hl.le
        have : (l : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hlM
        linarith
    have ht_mem : t ∈ Set.Icc x (x + 1) := by
      refine ⟨le_trans hpl_mem.1 ht.1.le, le_trans ht.2 ?_⟩
      simp only [p, Nat.cast_add, Nat.cast_one]
      have hl1 : (l : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hl
      have : ((l : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hl1
      linarith
    have hdist_pt : dist (p l) t < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
      have hle : t - p l ≤ 1 / (M : ℝ) := by
        have hstep : p (l + 1) - p l = 1 / (M : ℝ) := by
          simp only [p, Nat.cast_add, Nat.cast_one]
          ring
        linarith [ht.2]
      exact lt_of_le_of_lt hle hmesh
    exact (hδ (p l) hpl_mem t ht_mem hdist_pt).le
  calc ‖∑ l ∈ Finset.range M, ∫ t in (p l)..(p (l + 1)), (f (p l) - f t)‖
      ≤ ∑ l ∈ Finset.range M, ‖∫ t in (p l)..(p (l + 1)), (f (p l) - f t)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range M, (ε / 2) * (1 / (M : ℝ)) := Finset.sum_le_sum hterm_le
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ < ε := half_lt_self hε

/-- If $f : \mathbb{R} \to \mathbb{R}$ is continuous and solves $(\mathbb{E}_{n, a})$ ($a \ge 2$),
then $\lim_{k \to \infty} f(a^k x) / a^{k n} = \int_x^{x + 1} f(t)\,dt$ for all
$x \in \mathbb{R}$. -/
theorem tendsto_div_pow_eq_unitIntervalIntegral (n : ℕ) {a : ℕ} (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf : SatisfiesRaabe ℝ n a f) (x : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ f ((a : ℝ) ^ k * x) / (a : ℝ) ^ (k * n))
      Filter.atTop (nhds (∫ t in x..(x + 1), f t)) := by
  have heq : ∀ k : ℕ,
      f ((a : ℝ) ^ k * x) / (a : ℝ) ^ (k * n) =
        (1 / ((a ^ k : ℕ) : ℝ)) *
          ∑ l ∈ Finset.range (a ^ k), f (x + (l : ℝ) / ((a ^ k : ℕ) : ℝ)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hpow := satisfiesRaabe_apply (hf.pow (by omega) hk1) x
      have hak_ne : ((a ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_pow] at hpow ⊢
      rw [hpow, mul_div_right_comm]
      congr 1
      rw [zpow_sub₀ (by positivity : (a : ℝ) ^ k ≠ 0), zpow_natCast, zpow_one, ← pow_mul]
      field_simp
  simpa only [heq] using tendsto_leftRiemannSum_pow ha hf_cont x

/-- Specialization to $n = 0$: if $f : \mathbb{R} \to \mathbb{R}$ is continuous and solves
$(\mathbb{E}_{0, a})$ ($a \ge 2$), then $\lim_{k \to \infty} f(a^k x) = \int_x^{x + 1} f(t)\,dt$
for all $x \in \mathbb{R}$. -/
theorem tendsto_pow_mul_eq_unitIntervalIntegral {a : ℕ} (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf : SatisfiesRaabe ℝ 0 a f) (x : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ f (((a ^ k : ℕ) : ℝ) * x))
      Filter.atTop (nhds (∫ t in x..(x + 1), f t)) := by
  simpa [Nat.cast_pow] using tendsto_div_pow_eq_unitIntervalIntegral 0 ha hf_cont hf x

/-- Rescaling identity for the unit-interval integral of a continuous solution of
$(\mathbb{E}_{n, a})$ ($a \ge 2$): for every $x \in \mathbb{R}$ and $\ell \in \mathbb{N}$,
$\int_x^{x + 1} f(t)\,dt = a^{\ell n} \int_{x / a^\ell}^{x / a^\ell + 1} f(t)\,dt$. -/
theorem unitIntervalIntegral_eq_pow_mul (n : ℕ) {a : ℕ} (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf : SatisfiesRaabe ℝ n a f) (x : ℝ) (l : ℕ) :
    ∫ t in x..(x + 1), f t =
      (a : ℝ) ^ (l * n) * ∫ t in (x / (a : ℝ) ^ l)..(x / (a : ℝ) ^ l + 1), f t := by
  have hal_ne : (a : ℝ) ^ l ≠ 0 := by positivity
  have haln_ne : (a : ℝ) ^ (l * n) ≠ 0 := by positivity
  have h1 := tendsto_div_pow_eq_unitIntervalIntegral n ha hf_cont hf (x / (a : ℝ) ^ l)
  have h1_shift := (Filter.tendsto_add_atTop_iff_nat l).mpr h1
  have h2 := (tendsto_div_pow_eq_unitIntervalIntegral n ha hf_cont hf x).const_mul
    (1 / (a : ℝ) ^ (l * n))
  have hcongr : (fun m : ℕ ↦
      f ((a : ℝ) ^ (m + l) * (x / (a : ℝ) ^ l)) / (a : ℝ) ^ ((m + l) * n)) =
      fun m : ℕ ↦ (1 / (a : ℝ) ^ (l * n)) * (f ((a : ℝ) ^ m * x) / (a : ℝ) ^ (m * n)) := by
    ext m
    have harg : (a : ℝ) ^ (m + l) * (x / (a : ℝ) ^ l) = (a : ℝ) ^ m * x := by
      rw [pow_add]
      field_simp
    rw [harg, add_mul, pow_add]
    ring
  rw [hcongr] at h1_shift
  have heq := tendsto_nhds_unique h2 h1_shift
  calc ∫ t in x..(x + 1), f t
      = (a : ℝ) ^ (l * n) * ((1 / (a : ℝ) ^ (l * n)) * ∫ t in x..(x + 1), f t) := by
        field_simp
    _ = (a : ℝ) ^ (l * n) * ∫ t in (x / (a : ℝ) ^ l)..(x / (a : ℝ) ^ l + 1), f t := by
        rw [heq]

/-! ### Continuous solutions of $(\mathbb{E}_{0, a})$ and the $\mathbf{1}_{\mathbb{Q}}$ remark -/

private lemma nat_sub_one_dvd_pow_sub_one (b : ℕ) (hb : 1 ≤ b) :
    ∀ k : ℕ, b - 1 ∣ b ^ k - 1
  | 0 => by simp
  | k + 1 => by
    have hbk : 1 ≤ b ^ k := one_le_pow₀ hb
    have hbbk : 1 ≤ b * b ^ k := by nlinarith
    have hsplit : b ^ (k + 1) - 1 = b * (b ^ k - 1) + (b - 1) := by
      rw [pow_succ']
      zify [hb, hbk, hbbk]
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right (nat_sub_one_dvd_pow_sub_one b hb k) b) dvd_rfl

/-- For any integer $a \ge 2$, the continuous real solutions of $(\mathbb{E}_{0, a})$ are
precisely the constant functions. -/
theorem continuous_satisfiesRaabe_zero_iff {a : ℕ} (ha : 2 ≤ a) {f : ℝ → ℝ}
    (hf_cont : Continuous f) :
    SatisfiesRaabe ℝ 0 a f ↔ ∃ c : ℝ, ∀ x : ℝ, f x = c := by
  constructor
  · intro hf
    set σ : ℝ := ∫ t in (0 : ℝ)..1, f t
    have h_int_const : ∀ x : ℝ, ∫ t in x..(x + 1), f t = σ := by
      intro x
      have hstep : ∀ l : ℕ,
          ∫ t in (x / (a : ℝ) ^ l)..(x / (a : ℝ) ^ l + 1), f t = ∫ t in x..(x + 1), f t := by
        intro l
        have h := unitIntervalIntegral_eq_pow_mul 0 ha hf_cont hf x l
        simpa using h.symm
      have hdiv0 := tendsto_div_pow_atTop x ha
      have htend_rhs : Filter.Tendsto
          (fun l : ℕ ↦ ∫ t in (x / (a : ℝ) ^ l)..(x / (a : ℝ) ^ l + 1), f t)
          Filter.atTop (nhds σ) := by
        have hc := (continuous_unitIntervalIntegral hf_cont).continuousAt.tendsto.comp hdiv0
        simpa [Function.comp_def, σ] using hc
      have htend_lhs : Filter.Tendsto
          (fun l : ℕ ↦ ∫ t in (x / (a : ℝ) ^ l)..(x / (a : ℝ) ^ l + 1), f t)
          Filter.atTop (nhds (∫ t in x..(x + 1), f t)) := by
        simpa only [hstep] using tendsto_const_nhds
      exact tendsto_nhds_unique htend_lhs htend_rhs
    have hper : Function.Periodic f 1 := by
      intro x
      have hd1 := hasDerivAt_unitIntervalIntegral hf_cont x
      have hd2 : HasDerivAt (fun u : ℝ ↦ ∫ t in u..(u + 1), f t) 0 x := by
        have heq : (fun u : ℝ ↦ ∫ t in u..(u + 1), f t) = fun _ ↦ σ := funext h_int_const
        rw [heq]
        exact hasDerivAt_const x σ
      linarith [hd1.unique hd2]
    have heq9 : ∀ x : ℝ,
        Filter.Tendsto (fun k : ℕ ↦ f (((a ^ k : ℕ) : ℝ) * x)) Filter.atTop (nhds σ) := by
      intro x
      rw [← h_int_const x]
      exact tendsto_pow_mul_eq_unitIntervalIntegral ha hf_cont hf x
    let E : Set ℝ :=
      {x : ℝ | ∃ (r : ℤ) (s : ℕ), 1 ≤ s ∧ x = (r : ℝ) / (((a ^ s : ℕ) : ℝ) - 1)}
    have hfE : ∀ x ∈ E, f x = σ := by
      rintro x ⟨r, s, hs1, rfl⟩
      have has_ge2 : 2 ≤ a ^ s := by
        calc 2 ≤ a ^ 1 := by simpa using ha
          _ ≤ a ^ s := Nat.pow_le_pow_right (by omega) hs1
      have hden_pos : (0 : ℝ) < ((a ^ s : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((a ^ s : ℕ) : ℝ) := by exact_mod_cast has_ge2
        linarith
      have hden_ne : ((a ^ s : ℕ) : ℝ) - 1 ≠ 0 := hden_pos.ne'
      have hsub_eq : ∀ k : ℕ,
          f (((a ^ (k * s) : ℕ) : ℝ) * ((r : ℝ) / (((a ^ s : ℕ) : ℝ) - 1))) =
            f ((r : ℝ) / (((a ^ s : ℕ) : ℝ) - 1)) := by
        intro k
        have hdvd : a ^ s - 1 ∣ (a ^ s) ^ k - 1 :=
          nat_sub_one_dvd_pow_sub_one (a ^ s) (by omega) k
        rw [← pow_mul, mul_comm s k] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have haks_ge1 : 1 ≤ a ^ (k * s) := one_le_pow₀ (by omega)
        have hqR : (((a ^ (k * s) : ℕ) : ℝ) - 1) =
            (((a ^ s : ℕ) : ℝ) - 1) * (q : ℝ) := by
          have hqN : ((a ^ (k * s) - 1 : ℕ) : ℝ) =
              (((a ^ s - 1) * q : ℕ) : ℝ) := congrArg Nat.cast hq
          rwa [Nat.cast_sub haks_ge1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a ^ s),
            Nat.cast_one] at hqN
        set x₀ : ℝ := (r : ℝ) / (((a ^ s : ℕ) : ℝ) - 1)
        have hshift : ((a ^ (k * s) : ℕ) : ℝ) * x₀ =
            x₀ + (((q : ℤ) * r : ℤ) : ℝ) * 1 := by
          have hdiff : ((a ^ (k * s) : ℕ) : ℝ) * x₀ - x₀ = (((q : ℤ) * r : ℤ) : ℝ) := by
            calc ((a ^ (k * s) : ℕ) : ℝ) * x₀ - x₀
                = (((a ^ (k * s) : ℕ) : ℝ) - 1) * x₀ := by ring
              _ = (((a ^ s : ℕ) : ℝ) - 1) * (q : ℝ) * ((r : ℝ) / (((a ^ s : ℕ) : ℝ) - 1)) := by
                  rw [hqR]
              _ = (q : ℝ) * (r : ℝ) := by field_simp
              _ = (((q : ℤ) * r : ℤ) : ℝ) := by simp
          linarith
        rw [hshift]
        exact hper.int_mul ((q : ℤ) * r) x₀
      have hmul_top : Filter.Tendsto (fun k : ℕ ↦ k * s) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k hs1) Filter.tendsto_id
      have htend1 := (heq9 ((r : ℝ) / (((a ^ s : ℕ) : ℝ) - 1))).comp hmul_top
      have htend2 : Filter.Tendsto
          (fun k : ℕ ↦ f (((a ^ (k * s) : ℕ) : ℝ) * ((r : ℝ) / (((a ^ s : ℕ) : ℝ) - 1))))
          Filter.atTop (nhds (f ((r : ℝ) / (((a ^ s : ℕ) : ℝ) - 1)))) := by
        simpa only [Function.comp_def, hsub_eq] using tendsto_const_nhds
      exact tendsto_nhds_unique htend2 htend1
    have hEdense : Dense E := by
      intro u
      let d : ℕ → ℝ := fun n ↦ ((a ^ (n + 1) : ℕ) : ℝ) - 1
      let seq : ℕ → ℝ := fun n ↦ ((⌊d n * u⌋ : ℤ) : ℝ) / d n
      have hd_pos : ∀ n : ℕ, 0 < d n := by
        intro n
        have : 2 ≤ a ^ (n + 1) := by
          calc 2 ≤ a ^ 1 := by simpa using ha
            _ ≤ a ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hR : (2 : ℝ) ≤ ((a ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast this
        dsimp [d]
        linarith
      have hseq_mem : ∀ n : ℕ, seq n ∈ E :=
        fun n ↦ ⟨⌊d n * u⌋, n + 1, by omega, rfl⟩
      have hbound : ∀ n : ℕ, 0 ≤ u - seq n ∧ u - seq n ≤ 1 / d n := by
        intro n
        have hdp := hd_pos n
        have hrew : u - seq n = Int.fract (d n * u) / d n := by
          have hd_ne : d n ≠ 0 := hdp.ne'
          dsimp [seq]
          rw [Int.fract, sub_div, mul_div_cancel_left₀ u hd_ne]
        rw [hrew]
        exact ⟨div_nonneg (Int.fract_nonneg _) hdp.le,
          div_le_div_of_nonneg_right (Int.fract_lt_one _).le hdp.le⟩
      have hd_inv_tendsto : Filter.Tendsto (fun n : ℕ ↦ 1 / d n) Filter.atTop (nhds 0) := by
        have hle : ∀ n : ℕ, 1 / d n ≤ 2 * (1 / ((a : ℝ) ^ (n + 1))) := by
          intro n
          have hdp := hd_pos n
          have han_ge2 : (2 : ℝ) ≤ (a : ℝ) ^ (n + 1) := by
            have : 2 ≤ a ^ (n + 1) := by
              calc 2 ≤ a ^ 1 := by simpa using ha
                _ ≤ a ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            exact_mod_cast this
          have hd_eq : d n = (a : ℝ) ^ (n + 1) - 1 := by simp [d]
          rw [hd_eq, mul_one_div]
          exact (div_le_div_iff₀ (by linarith) (by positivity)).mpr (by linarith)
        refine squeeze_zero (fun n ↦ div_nonneg zero_le_one (hd_pos n).le) hle ?_
        have hshift := (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_pow_atTop ha)
        simpa using hshift.const_mul 2
      have hsub0 : Filter.Tendsto (fun n : ℕ ↦ u - seq n) Filter.atTop (nhds 0) :=
        squeeze_zero (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2) hd_inv_tendsto
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds u) := by
        have := (tendsto_const_nhds (x := u)).sub hsub0
        simpa using this
      exact mem_closure_of_tendsto hseq_tendsto (Filter.Eventually.of_forall hseq_mem)
    have hclosed : IsClosed {x : ℝ | f x = σ} := isClosed_eq hf_cont continuous_const
    have huniv : closure E ⊆ {x : ℝ | f x = σ} := hclosed.closure_subset_iff.mpr hfE
    refine ⟨σ, fun x ↦ ?_⟩
    exact huniv (by rw [hEdense.closure_eq]; trivial)
  · rintro ⟨c, hc⟩
    rw [satisfiesRaabe_def]
    intro x
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_zero, zero_sub,
      zpow_neg_one]
    field_simp

/-- Indicator function $\mathbf{1}_{\mathbb{Q}} : \mathbb{R} \to \mathbb{R}$ of the rational
numbers inside $\mathbb{R}$. -/
def indicatorRat : ℝ → ℝ :=
  Set.indicator (Set.range (Rat.cast : ℚ → ℝ)) 1

theorem indicatorRat_def :
    indicatorRat = Set.indicator (Set.range (Rat.cast : ℚ → ℝ)) 1 := by
  rfl

@[simp]
theorem indicatorRat_of_mem {x : ℝ} (hx : x ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    indicatorRat x = 1 := by
  classical
  rw [indicatorRat_def, Set.indicator_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

@[simp]
theorem indicatorRat_of_notMem {x : ℝ} (hx : x ∉ Set.range (Rat.cast : ℚ → ℝ)) :
    indicatorRat x = 0 := by
  classical
  rw [indicatorRat_def, Set.indicator_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim

/-- The rational indicator function $\mathbf{1}_{\mathbb{Q}}$ solves $(\mathbb{E}_{0, a})$ for
every integer $a \ge 1$. -/
theorem indicatorRat_satisfiesRaabe_zero {a : ℕ} (ha : 1 ≤ a) :
    SatisfiesRaabe ℝ 0 a indicatorRat := by
  rw [satisfiesRaabe_def]
  intro x
  have ha0 : a ≠ 0 := by omega
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
  by_cases hx : x ∈ Set.range (Rat.cast : ℚ → ℝ)
  · rcases hx with ⟨q, rfl⟩
    have hmul_eq : indicatorRat ((a : ℝ) * (q : ℝ)) = 1 :=
      indicatorRat_of_mem ⟨(a : ℚ) * q, by push_cast; rfl⟩
    have hshift_eq : ∀ k ∈ Finset.range a,
        indicatorRat ((q : ℝ) + (k : ℝ) / (a : ℝ)) = 1 :=
      fun k _ ↦ indicatorRat_of_mem ⟨q + (k : ℚ) / (a : ℚ), by push_cast; rfl⟩
    rw [hmul_eq, Finset.sum_congr rfl hshift_eq, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_zero, zero_sub, zpow_neg_one]
    field_simp
  · have hmul_eq : indicatorRat ((a : ℝ) * x) = 0 := by
      refine indicatorRat_of_notMem fun ⟨q, hq⟩ ↦ hx ?_
      refine ⟨q / (a : ℚ), ?_⟩
      push_cast
      field_simp [haR]
      linarith
    have hshift_eq : ∀ k ∈ Finset.range a, indicatorRat (x + (k : ℝ) / (a : ℝ)) = 0 := by
      intro k _
      refine indicatorRat_of_notMem fun ⟨q, hq⟩ ↦ hx ?_
      refine ⟨q - (k : ℚ) / (a : ℚ), ?_⟩
      push_cast
      linarith
    rw [hmul_eq, Finset.sum_congr rfl hshift_eq, Finset.sum_const_zero, mul_zero]

/-- The rational indicator function $\mathbf{1}_{\mathbb{Q}}$ is not constant on $\mathbb{R}$. -/
theorem not_const_indicatorRat : ¬ ∃ c : ℝ, ∀ x : ℝ, indicatorRat x = c := by
  rintro ⟨c, hc⟩
  have h0 : indicatorRat 0 = 1 := indicatorRat_of_mem ⟨0, by simp⟩
  have hsqrt : indicatorRat (Real.sqrt 2) = 0 := indicatorRat_of_notMem irrational_sqrt_two
  linarith [hc 0, hc (Real.sqrt 2)]

/-! ### $\mathscr{C}^n(\mathbb{R}, \mathbb{R})$ solutions of $(\mathbb{E}_{n, a})$ -/

private theorem eq_zero_of_iteratedDeriv_eq_zero_of_satisfiesRaabe :
    ∀ (m : ℕ) {n a : ℕ}, m ≤ n → 2 ≤ a →
      ∀ {g : ℝ → ℝ}, (∀ j < m, Differentiable ℝ (_root_.iteratedDeriv j g)) →
        (∀ x : ℝ, _root_.iteratedDeriv m g x = 0) →
        SatisfiesRaabe ℝ n a g → ∀ x : ℝ, g x = 0
  | 0, _, _, _, _, _, _, hg0, _ => by
    intro x
    simpa using hg0 x
  | m + 1, n, a, hmn, ha, g, hdiff, hg0, hg_raabe => by
    have hn1 : 1 ≤ n := by omega
    have hdiff0 : Differentiable ℝ g := by
      simpa using hdiff 0 (by omega)
    have hderiv_raabe : SatisfiesRaabe ℝ (n - 1) a (_root_.deriv g) :=
      hg_raabe.deriv hn1 (by omega) hdiff0
    have hdiff_deriv : ∀ j < m, Differentiable ℝ (_root_.iteratedDeriv j (_root_.deriv g)) := by
      intro j hj
      rw [← iteratedDeriv_succ']
      exact hdiff (j + 1) (by omega)
    have hg0_deriv : ∀ x : ℝ, _root_.iteratedDeriv m (_root_.deriv g) x = 0 := by
      intro x
      rw [← iteratedDeriv_succ']
      exact hg0 x
    have hderiv_eq0 : ∀ x : ℝ, _root_.deriv g x = 0 :=
      eq_zero_of_iteratedDeriv_eq_zero_of_satisfiesRaabe m (by omega) ha hdiff_deriv
        hg0_deriv hderiv_raabe
    have hconst : ∀ x : ℝ, g x = g 0 := fun x ↦ is_const_of_deriv_eq_zero hdiff0 hderiv_eq0 x 0
    have h0 := satisfiesRaabe_apply hg_raabe 0
    simp only [mul_zero, zero_add, hconst, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h0
    have hpow : (a : ℝ) ^ ((n : ℤ) - 1) * ((a : ℝ) * g 0) = (a : ℝ) ^ n * g 0 := by
      have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_assoc, zpow_sub₀ haR, zpow_natCast, zpow_one]
      field_simp
    rw [hpow] at h0
    have han_gt1 : (1 : ℝ) < (a : ℝ) ^ n := by
      have : 2 ≤ a ^ n := by
        calc 2 ≤ a ^ 1 := by simpa using ha
          _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn1
      have hR : (2 : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast this
      linarith
    have hg0_val : g 0 = 0 := by nlinarith
    intro x
    rw [hconst x, hg0_val]

/-- For every $n \in \mathbb{N}_0$ and integer $a \ge 2$, the solutions of $(\mathbb{E}_{n, a})$
in $\mathscr{C}^n(\mathbb{R}, \mathbb{R})$ are precisely the scalar multiples $x \mapsto c B_n(x)$
of the $n$-th Bernoulli polynomial. -/
theorem contDiff_satisfiesRaabe_iff (n : ℕ) {a : ℕ} (ha : 2 ≤ a) {f : ℝ → ℝ}
    (hf_smooth : ContDiff ℝ n f) :
    SatisfiesRaabe ℝ n a f ↔ ∃ c : ℝ, ∀ x : ℝ, f x = c * bernoulliFun n x := by
  constructor
  · intro hf
    have hdiff_lt : ∀ j < n, Differentiable ℝ (_root_.iteratedDeriv j f) :=
      fun j hj ↦ hf_smooth.differentiable_iteratedDeriv j (by exact_mod_cast hj)
    have hcont_n : Continuous (_root_.iteratedDeriv n f) :=
      hf_smooth.continuous_iteratedDeriv' n
    have hraabe_n : SatisfiesRaabe ℝ 0 a (_root_.iteratedDeriv n f) := by
      simpa using hf.iteratedDeriv (by omega) le_rfl hdiff_lt
    obtain ⟨c₀, hc₀⟩ := (continuous_satisfiesRaabe_zero_iff ha hcont_n).mp hraabe_n
    set c : ℝ := c₀ / (Nat.factorial n : ℝ)
    set g : ℝ → ℝ := fun x ↦ f x - c * bernoulliFun n x
    have hbn_smooth : ContDiff ℝ n (fun x : ℝ ↦ c * bernoulliFun n x) :=
      (contDiff_const.mul (contDiff_bernoulliFun n)).of_le le_top
    have hg_smooth : ContDiff ℝ n g := hf_smooth.sub hbn_smooth
    have hg_raabe : SatisfiesRaabe ℝ n a g :=
      hf.sub_bernoulliFun (by omega) c
    have hg_iter : ∀ x : ℝ, _root_.iteratedDeriv n g x = 0 := by
      intro x
      have hsub : g = f - fun y ↦ c * bernoulliFun n y := rfl
      rw [hsub, iteratedDeriv_sub (hf_smooth.contDiffAt) (hbn_smooth.contDiffAt),
        iteratedDeriv_const_mul_field, hc₀ x, iteratedDeriv_bernoulliFun_self n x]
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      dsimp [c]
      field_simp
      ring
    have hg_zero : ∀ x : ℝ, g x = 0 :=
      eq_zero_of_iteratedDeriv_eq_zero_of_satisfiesRaabe n le_rfl ha
        (fun j hj ↦ hg_smooth.differentiable_iteratedDeriv j (by exact_mod_cast hj))
        hg_iter hg_raabe
    refine ⟨c, fun x ↦ ?_⟩
    have hx := hg_zero x
    dsimp [g] at hx
    linarith
  · rintro ⟨c, hc⟩
    have h0_raabe : SatisfiesRaabe ℝ n a 0 :=
      (mem_raabeSubmodule_iff n a (0 : ℝ → ℝ)).mp (raabeSubmodule ℝ n a).zero_mem
    exact satisfiesRaabe_bernoulliFun_add (by omega) c h0_raabe fun x ↦ by simp [hc x]

end Papers.arxiv_2303_14492
