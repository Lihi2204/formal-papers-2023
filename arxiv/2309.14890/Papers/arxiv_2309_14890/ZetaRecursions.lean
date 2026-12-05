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

public import Papers.arxiv_2309_14890.MonomialStepCorollary
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Odd-Harmonic Zeta/Beta Recursions and Explicit Evaluations (Section 3.1)

Formalizes Equations `(3.16)`–`(3.18)` and the explicit zeta/beta recursions and values of
`arXiv:2309.14890` (`fkoqy.tex:799-865`), including repaired lower
indices in the even/odd recursions (`fkoqy.tex:829, 831`), disproofs of printed $k = 0$ lower
indices (`not_summable_oddZetaSigma_zero`) and the printed $4\pi^2 / 3!$ coefficient in
`fkoqy.tex:861`, and $\tau(3) = \pi^3 / 32$, $\sigma(4) = \pi^4 / 96$, and $\zeta(4) = \pi^4 / 90$.
All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

/-! ### 1. Definitions (`fkoqy.tex:800-827`) -/

/-- $N$-fold iterated antiderivative $H_{p, q}^N(x)$ of the step-series box combination. -/
def monomialStepH (N p q : ℕ) (x : ℝ) : ℝ :=
  realIteratedAntideriv N
    (fun z ↦ ∑ j ∈ Finset.range (2 * q),
      (if Even N then stepSinEvenCoeff N p q j else stepSinOddCoeff N p q j) * boxFun j q z) x

theorem monomialStepH_def : monomialStepH = fun (N p q : ℕ) (x : ℝ) ↦
    realIteratedAntideriv N (fun z ↦ ∑ j ∈ Finset.range (2 * q),
      (if Even N then stepSinEvenCoeff N p q j else stepSinOddCoeff N p q j) * boxFun j q z)
      x := by rfl

@[simp]
theorem monomialStepH_apply (N p q : ℕ) (x : ℝ) : monomialStepH N p q x =
    realIteratedAntideriv N (fun z ↦ ∑ j ∈ Finset.range (2 * q),
      (if Even N then stepSinEvenCoeff N p q j else stepSinOddCoeff N p q j) * boxFun j q z)
      x := by rfl

/-- Odd-power sine series $S_l^N(t) = \sum_{n=0}^\infty \sin((2n+1)^N t) / (2n+1)^l$. -/
def oddPowSinSum (N l : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ l

theorem oddPowSinSum_def : oddPowSinSum = fun (N l : ℕ) (t : ℝ) ↦
    ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ l := by rfl

@[simp]
theorem oddPowSinSum_apply (N l : ℕ) (t : ℝ) : oddPowSinSum N l t =
    ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ l := by rfl

/-- Absolute summability of `oddPowSinSum N l t` for every $l \ge 2$. -/
theorem summable_oddPowSinSum_term (N : ℕ) {l : ℕ} (hl : 2 ≤ l) (t : ℝ) :
    Summable (fun n : ℕ ↦
      Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ N * t) / ((2 * n + 1 : ℕ) : ℝ) ^ l) := by
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < l))) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos (by positivity : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ)) l)]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)) l))

/-- Periodicity boundary sum $\Gamma_N$ at $t^* = \pi p / q$. -/
def gammaSum (N p q : ℕ) : ℝ :=
  if Even N then
    ∑ k ∈ Finset.Icc 1 (N / 2),
      (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k + 1) / ((N - 2 * k + 1).factorial : ℝ) *
        oddPowSinSum N (2 * k) (Real.pi * (p : ℝ) / (q : ℝ))
  else
    ∑ k ∈ Finset.Icc 1 ((N - 1) / 2),
      (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k) / ((N - 2 * k).factorial : ℝ) *
        oddPowSinSum N (2 * k + 1) (Real.pi * (p : ℝ) / (q : ℝ))

theorem gammaSum_def : gammaSum = fun (N p q : ℕ) ↦ if Even N then
    ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k + 1) /
      ((N - 2 * k + 1).factorial : ℝ) * oddPowSinSum N (2 * k) (Real.pi * (p : ℝ) / (q : ℝ))
  else ∑ k ∈ Finset.Icc 1 ((N - 1) / 2), (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k) /
      ((N - 2 * k).factorial : ℝ) *
      oddPowSinSum N (2 * k + 1) (Real.pi * (p : ℝ) / (q : ℝ)) := by rfl

theorem gammaSum_apply (N p q : ℕ) : gammaSum N p q = if Even N then
    ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k + 1) /
      ((N - 2 * k + 1).factorial : ℝ) * oddPowSinSum N (2 * k) (Real.pi * (p : ℝ) / (q : ℝ))
  else ∑ k ∈ Finset.Icc 1 ((N - 1) / 2), (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k) /
      ((N - 2 * k).factorial : ℝ) *
      oddPowSinSum N (2 * k + 1) (Real.pi * (p : ℝ) / (q : ℝ)) := by rfl

theorem gammaSum_even {N : ℕ} (hNeven : Even N) (p q : ℕ) : gammaSum N p q =
    ∑ k ∈ Finset.Icc 1 (N / 2), (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k + 1) /
      ((N - 2 * k + 1).factorial : ℝ) * oddPowSinSum N (2 * k) (Real.pi * (p : ℝ) / (q : ℝ)) := by
  rw [gammaSum_apply, ite_eq_left_iff.mpr fun h ↦ absurd hNeven h]

theorem gammaSum_odd {N : ℕ} (hNodd : Odd N) (p q : ℕ) : gammaSum N p q =
    ∑ k ∈ Finset.Icc 1 ((N - 1) / 2), (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k) /
      ((N - 2 * k).factorial : ℝ) *
      oddPowSinSum N (2 * k + 1) (Real.pi * (p : ℝ) / (q : ℝ)) := by
  rw [gammaSum_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hNodd)]

/-- Odd-index zeta series $\sigma(N) = \sum_{n=0}^\infty (2n+1)^{-N}$. -/
def oddZetaSigma (N : ℕ) : ℝ := ∑' n : ℕ, 1 / ((2 * n + 1 : ℕ) : ℝ) ^ N

theorem oddZetaSigma_def :
    oddZetaSigma = fun (N : ℕ) ↦ ∑' n : ℕ, 1 / ((2 * n + 1 : ℕ) : ℝ) ^ N := by rfl

@[simp]
theorem oddZetaSigma_apply (N : ℕ) :
    oddZetaSigma N = ∑' n : ℕ, 1 / ((2 * n + 1 : ℕ) : ℝ) ^ N := by rfl

/-- Absolute summability of `oddZetaSigma N` for every $N \ge 2$. -/
theorem summable_oddZetaSigma_term {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ N) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < N)))
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)) N)

/-- Odd-index alternating beta series $\tau(N) = \sum_{n=0}^\infty (-1)^n / (2n+1)^N$. -/
def oddBetaTau (N : ℕ) : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ N

theorem oddBetaTau_def :
    oddBetaTau = fun (N : ℕ) ↦ ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ N := by rfl

@[simp]
theorem oddBetaTau_apply (N : ℕ) :
    oddBetaTau N = ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ N := by rfl

/-- Absolute summability of `oddBetaTau N` for every $N \ge 2$. -/
theorem summable_oddBetaTau_term {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ N) := by
  refine Summable.of_norm_bounded (summable_oddZetaSigma_term hN) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (pow_pos (by positivity : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ)) N)]

/-! ### 2. Main Identity `(3.18)` (`\label{SN}`) -/

/-- At $x = 2\pi$, `(monomialII N stepDatum t (2 * π)).re = 0` for every $N$ and $t$. -/
theorem monomialII_stepDatum_two_pi (N : ℕ) (t : ℝ) :
    (monomialII N (fun y ↦ (stepDatum y : ℂ)) t (2 * Real.pi)).re = 0 := by
  let f : ℤ → ℂ := fun k ↦ if k = 0 then (0 : ℂ) else
    periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) /
      (k : ℂ) ^ N * Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ))
  have hf_re (k : ℤ) : (f k).re = 0 := by
    by_cases hk : k = 0
    · simp [f, hk]
    · dsimp only [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, periodicFourierCoeff_stepDatum]
      by_cases hev : Even k
      · simp [hev]
      · have hexp : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev, hexp, mul_one,
          show 2 * Complex.I / (Real.pi * (k : ℂ)) * (Real.sin ((k : ℝ) ^ N * t) : ℂ) /
              (k : ℂ) ^ N = Complex.I * ((2 * Real.sin ((k : ℝ) ^ N * t) /
              (Real.pi * (k : ℝ) ^ (N + 1)) : ℝ) : ℂ) by push_cast; rw [pow_succ]; ring,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  rw [monomialII_apply]; change (∑' k : ℤ, f k).re = 0
  by_cases hsum : Summable f
  · have hre : HasSum (fun k : ℤ ↦ (f k).re) (∑' k : ℤ, f k).re :=
      hsum.hasSum.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    rw [← hre.tsum_eq]; simp [hf_re]
  · rw [tsum_eq_zero_of_not_summable hsum, Complex.zero_re]

private lemma sum_range_eq_sum_Icc_sub (m : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, g j = ∑ k ∈ Finset.Icc 1 m, g (m - k) :=
  Finset.sum_bij (fun j _ ↦ m - j)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
    (fun _ hj₁ _ hj₂ h ↦ by
      have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂; omega)
    (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by
      have := Finset.mem_Icc.mp hk; omega⟩)
    (fun j hj ↦ congrArg g (by have := Finset.mem_range.mp hj; omega))

/-- For every $N \ge 2$, $p \in \mathbb{N}$, and $q > 0$,
$\Gamma_N = \frac{\pi}{4} H_{p,q}^N(2\pi)$. -/
theorem gammaSum_eq_pi_div_four_mul_monomialStepH {N : ℕ} (hN : 2 ≤ N) (p : ℕ) {q : ℕ}
    (hq : 0 < q) : gammaSum N p q = (Real.pi / 4) * monomialStepH N p q (2 * Real.pi) := by
  have heq := monomialII_stepDatum_eq_box_antideriv hN p hq ⟨Real.two_pi_pos.le, le_rfl⟩
  rw [monomialII_stepDatum_two_pi, ← monomialStepH_apply] at heq
  have hsign (m k : ℕ) (hk : k ≤ m) :
      (-1 : ℝ) ^ (m - k + 1) = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ k) := by
    conv_rhs => rw [show m = (m - k) + k by omega, pow_add]
    rw [pow_succ, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hreidx :
      ∑ j ∈ Finset.range (N / 2), monomialStepD N p q j * (2 * Real.pi) ^ (2 * j + 1) =
        -((-1 : ℝ) ^ (N / 2)) * (4 / Real.pi) * gammaSum N p q := by
    rw [sum_range_eq_sum_Icc_sub (N / 2)]
    rcases Nat.even_or_odd N with hNeven | hNodd
    · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hNeven
      rw [Nat.mul_div_right m two_pos, gammaSum_even (even_two_mul m),
        Nat.mul_div_right m two_pos, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := (Finset.mem_Icc.mp hk).2
      rw [monomialStepD_apply, hsign m k hkm, show 2 * (m - k) + 1 = 2 * m - 2 * k + 1 by omega,
        show 2 * m - 2 * (m - k) = 2 * k by omega, ← oddPowSinSum_apply]; ring
    · obtain ⟨m, rfl⟩ := hNodd
      rw [show (2 * m + 1) / 2 = m by omega, gammaSum_odd ⟨m, rfl⟩,
        show (2 * m + 1 - 1) / 2 = m by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm := (Finset.mem_Icc.mp hk).2
      rw [monomialStepD_apply, hsign m k hkm, show 2 * (m - k) + 1 = 2 * m + 1 - 2 * k by omega,
        show 2 * m + 1 - 2 * (m - k) = 2 * k + 1 by omega, ← oddPowSinSum_apply]; ring
  rw [hreidx] at heq
  have hsub : monomialStepH N p q (2 * Real.pi) - (4 / Real.pi) * gammaSum N p q = 0 :=
    (mul_eq_zero.mp (by linarith [heq] : (-1 : ℝ) ^ (N / 2) *
      (monomialStepH N p q (2 * Real.pi) - (4 / Real.pi) * gammaSum N p q) = 0)).resolve_left
      (pow_ne_zero _ (by norm_num))
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi] at hsub ⊢; linarith

/-! ### 3. Rational-Time Evaluations at $t_l^* = (2l - 1)\pi/2$ and Recursions -/

private lemma sin_pi_div_two_add_nat_mul_pi (k : ℕ) :
    Real.sin (Real.pi / 2 + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih, pow_succ]
                 ring

private lemma odd_even_pow_mod_four {N : ℕ} (hNeven : Even N) (n : ℕ) :
    (2 * n + 1) ^ N % 4 = 1 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hNeven
  have h2 : (2 * n + 1) ^ 2 % 4 = 1 := by
    rw [show (2 * n + 1) ^ 2 = 4 * (n ^ 2 + n) + 1 by ring]; omega
  rw [pow_mul, Nat.pow_mod, h2, one_pow]; decide

private lemma odd_odd_pow_eq {N : ℕ} (hNodd : Odd N) (n : ℕ) :
    ∃ u : ℕ, (2 * n + 1) ^ N = 4 * u + (2 * n + 1) := by
  obtain ⟨m, rfl⟩ := hNodd
  have hdiv := Nat.div_add_mod ((2 * n + 1) ^ (2 * m)) 4
  rw [odd_even_pow_mod_four (even_two_mul m) n] at hdiv
  refine ⟨((2 * n + 1) ^ (2 * m) / 4) * (2 * n + 1), ?_⟩
  conv_lhs => rw [pow_succ, ← hdiv]
  ring

/-- For even $N$, $S_m^N((2l - 1)\pi/2) = (-1)^{l-1} \sigma(m)$ (`fkoqy.tex:822`). -/
theorem oddPowSinSum_even_mul_half (N m l : ℕ) (hNeven : Even N) (hl : 1 ≤ l) :
    oddPowSinSum N m (Real.pi * ((2 * l - 1 : ℕ) : ℝ) / 2) =
      (-1 : ℝ) ^ (l - 1) * oddZetaSigma m := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [show q + 1 - 1 = q by omega, oddPowSinSum_apply, oddZetaSigma_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hdiv := Nat.div_add_mod ((2 * n + 1) ^ N) 4
  rw [odd_even_pow_mod_four hNeven n] at hdiv
  have hpow : ((2 * n + 1 : ℕ) : ℝ) ^ N = ((4 * ((2 * n + 1) ^ N / 4) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hdiv.symm
  rw [show ((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * ((2 * (q + 1) - 1 : ℕ) : ℝ) / 2) =
      (Real.pi / 2 + (q : ℝ) * Real.pi) +
        ((((2 * n + 1) ^ N / 4) * (2 * q + 1) : ℕ) : ℝ) * (2 * Real.pi) by
    rw [hpow, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]; push_cast; ring,
    Real.sin_add_nat_mul_two_pi, sin_pi_div_two_add_nat_mul_pi]; ring

/-- Specialization of `oddPowSinSum_even_mul_half` to $m = N$ (`fkoqy.tex:822`). -/
theorem oddPowSinSum_even_at_half (N l : ℕ) (hNeven : Even N) (hl : 1 ≤ l) :
    oddPowSinSum N N (Real.pi * ((2 * l - 1 : ℕ) : ℝ) / 2) =
      (-1 : ℝ) ^ (l - 1) * oddZetaSigma N :=
  oddPowSinSum_even_mul_half N N l hNeven hl

/-- For odd $N$, $S_m^N((2l - 1)\pi/2) = (-1)^{l-1} \tau(m)$ (`fkoqy.tex:824`). -/
theorem oddPowSinSum_odd_mul_half (N m l : ℕ) (hNodd : Odd N) (hl : 1 ≤ l) :
    oddPowSinSum N m (Real.pi * ((2 * l - 1 : ℕ) : ℝ) / 2) =
      (-1 : ℝ) ^ (l - 1) * oddBetaTau m := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [show q + 1 - 1 = q by omega, oddPowSinSum_apply, oddBetaTau_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨u, hu⟩ := odd_odd_pow_eq hNodd n
  have hpow : ((2 * n + 1 : ℕ) : ℝ) ^ N = ((4 * u + (2 * n + 1) : ℕ) : ℝ) := by exact_mod_cast hu
  rw [show ((2 * n + 1 : ℕ) : ℝ) ^ N * (Real.pi * ((2 * (q + 1) - 1 : ℕ) : ℝ) / 2) =
      (Real.pi / 2 + ((n + q : ℕ) : ℝ) * Real.pi) +
        ((u * (2 * q + 1) + n * q : ℕ) : ℝ) * (2 * Real.pi) by
    rw [hpow, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]; push_cast; ring,
    Real.sin_add_nat_mul_two_pi, sin_pi_div_two_add_nat_mul_pi, pow_add]; ring

/-- Specialization of `oddPowSinSum_odd_mul_half` to $m = N$ (`fkoqy.tex:824`). -/
theorem oddPowSinSum_odd_at_half (N l : ℕ) (hNodd : Odd N) (hl : 1 ≤ l) :
    oddPowSinSum N N (Real.pi * ((2 * l - 1 : ℕ) : ℝ) / 2) =
      (-1 : ℝ) ^ (l - 1) * oddBetaTau N :=
  oddPowSinSum_odd_mul_half N N l hNodd hl

private lemma solve_repaired_recursion {m : ℕ} {a x H : ℝ}
    (h : a + (-1 : ℝ) ^ m * (2 * Real.pi) * x = (Real.pi / 4) * H) :
    x = (-1 : ℝ) ^ m / 8 * (H - (4 / Real.pi) * a) := by
  have hmul := congr_arg ((-1 : ℝ) ^ m * ·) h
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [mul_add, ← mul_assoc, ← mul_assoc, hsq, one_mul] at hmul
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi] at hmul ⊢; linarith

/-- **Repaired even recursion (`fkoqy.tex:829`)**: for even $N \ge 2$, the lower summation index
starts at $k = 1$, expressing $\sigma(N)$ via $H_{1,2}^N(2\pi)$ and $\sigma(2k)$ ($1 \le k < N/2$).
-/
theorem oddZetaSigma_repaired_recursion {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) :
    oddZetaSigma N = (-1 : ℝ) ^ (N / 2) / 8 * (monomialStepH N 1 2 (2 * Real.pi) -
      (4 / Real.pi) * ∑ k ∈ Finset.Ico 1 (N / 2),
        (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k + 1) / ((N - 2 * k + 1).factorial : ℝ) *
          oddZetaSigma (2 * k)) := by
  have hsn := gammaSum_eq_pi_div_four_mul_monomialStepH hN 1 (by decide : 0 < 2)
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hNeven
  rw [gammaSum_even (even_two_mul m)] at hsn
  rw [Nat.mul_div_right m two_pos] at hsn ⊢
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from rfl,
    Finset.sum_Ico_succ_top (by omega : 1 ≤ m)] at hsn
  have hev (k : ℕ) : oddPowSinSum (2 * m) (2 * k) (Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) =
      oddZetaSigma (2 * k) := by
    simpa using oddPowSinSum_even_mul_half (2 * m) (2 * k) 1 (even_two_mul m) le_rfl
  simp_rw [hev] at hsn
  rw [show (-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m - 2 * m + 1) /
      ((2 * m - 2 * m + 1).factorial : ℝ) * oddZetaSigma (2 * m) =
      (-1 : ℝ) ^ m * (2 * Real.pi) * oddZetaSigma (2 * m) by simp] at hsn
  exact solve_repaired_recursion hsn

/-- **Repaired odd recursion (`fkoqy.tex:831`)**: for odd $N \ge 3$, the lower summation index
starts at $k = 1$, expressing $\tau(N)$ via $H_{1,2}^N(2\pi)$ and $\tau(2k+1)$
($1 \le k < (N-1)/2$). -/
theorem oddBetaTau_repaired_recursion {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    oddBetaTau N = (-1 : ℝ) ^ ((N - 1) / 2) / 8 * (monomialStepH N 1 2 (2 * Real.pi) -
      (4 / Real.pi) * ∑ k ∈ Finset.Ico 1 ((N - 1) / 2),
        (-1 : ℝ) ^ k * (2 * Real.pi) ^ (N - 2 * k) / ((N - 2 * k).factorial : ℝ) *
          oddBetaTau (2 * k + 1)) := by
  have hsn := gammaSum_eq_pi_div_four_mul_monomialStepH (by omega : 2 ≤ N) 1 (by decide : 0 < 2)
  obtain ⟨m, rfl⟩ := hNodd
  rw [gammaSum_odd ⟨m, rfl⟩] at hsn
  rw [show (2 * m + 1 - 1) / 2 = m by omega] at hsn ⊢
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from rfl,
    Finset.sum_Ico_succ_top (by omega : 1 ≤ m)] at hsn
  have hodd_h (k : ℕ) :
      oddPowSinSum (2 * m + 1) (2 * k + 1) (Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) =
        oddBetaTau (2 * k + 1) := by
    simpa using oddPowSinSum_odd_mul_half (2 * m + 1) (2 * k + 1) 1 ⟨m, rfl⟩ le_rfl
  simp_rw [hodd_h] at hsn
  rw [show (-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m + 1 - 2 * m) /
      ((2 * m + 1 - 2 * m).factorial : ℝ) * oddBetaTau (2 * m + 1) =
      (-1 : ℝ) ^ m * (2 * Real.pi) * oddBetaTau (2 * m + 1) by
    rw [show 2 * m + 1 - 2 * m = 1 by omega]; simp] at hsn
  exact solve_repaired_recursion hsn

/-- The $k = 0$ series $\sigma(0) = \sum_{n=0}^\infty 1$ in printed `fkoqy.tex:829` diverges. -/
theorem not_summable_oddZetaSigma_zero :
    ¬ Summable (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * 0)) := by
  simp [summable_const_iff]

/-- Disproof of the printed lower index $k = 0$ in `fkoqy.tex:829` at $N = 2$ for any nonzero
finite value `s₀ ≠ 0` assigned to $\sigma(0)$. -/
theorem oddZetaSigma_printed_k0_ne_at_two {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    (-1 : ℝ) ^ (2 / 2) / 8 * (monomialStepH 2 1 2 (2 * Real.pi) -
      (4 / Real.pi) * ∑ k ∈ Finset.range (2 / 2),
        (-1 : ℝ) ^ k * (2 * Real.pi) ^ (2 - 2 * k + 1) / ((2 - 2 * k + 1).factorial : ℝ) *
          (if k = 0 then s₀ else oddZetaSigma (2 * k))) ≠ oddZetaSigma 2 := by
  have hrep := oddZetaSigma_repaired_recursion (by decide : 2 ≤ 2) even_two
  rw [show Finset.Ico 1 (2 / 2) = ∅ by decide, Finset.sum_empty, mul_zero, sub_zero] at hrep
  rw [show 2 / 2 = 1 by decide, Finset.range_one, Finset.sum_singleton]
  simp only [pow_zero, mul_zero, tsub_zero, one_mul, Nat.factorial, ↓reduceIte, pow_one,
    Nat.succ_eq_add_one]
  rw [hrep]; intro heq
  exact hs₀ ((mul_eq_zero.mp (by linarith : (4 / Real.pi) * ((2 * Real.pi) ^ 3 / 6) * s₀ = 0)
    ).resolve_left (by positivity))

/-- Conditional Leibniz convergence $\tau(1) = \sum_{n=0}^\infty (-1)^n / (2n+1) = \pi / 4$. -/
theorem hasOneSidedSum_oddBetaTau_one :
    HasOneSidedSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 1) (Real.pi / 4) := by
  rw [hasOneSidedSum_iff]
  simpa [pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using Real.tendsto_sum_pi_div_four

/-- Disproof of printed $k = 0$ in `fkoqy.tex:831` at $N = 3$ via $\tau(1) = \pi / 4$. -/
theorem oddBetaTau_printed_k0_ne_at_three {τ₁ : ℝ}
    (hτ₁ : HasOneSidedSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 1) τ₁) :
    (-1 : ℝ) ^ ((3 - 1) / 2) / 8 * (monomialStepH 3 1 2 (2 * Real.pi) -
      (4 / Real.pi) * ∑ k ∈ Finset.range ((3 - 1) / 2),
        (-1 : ℝ) ^ k * (2 * Real.pi) ^ (3 - 2 * k) / ((3 - 2 * k).factorial : ℝ) *
          (if k = 0 then τ₁ else oddBetaTau (2 * k + 1))) ≠ oddBetaTau 3 := by
  have htau1 : τ₁ = Real.pi / 4 := hτ₁.unique hasOneSidedSum_oddBetaTau_one; subst htau1
  have hrep := oddBetaTau_repaired_recursion (by decide : 3 ≤ 3) (by decide : Odd 3)
  rw [show (3 - 1) / 2 = 1 by decide] at hrep ⊢
  rw [show Finset.Ico 1 1 = ∅ by decide, Finset.sum_empty, mul_zero, sub_zero] at hrep
  rw [Finset.range_one, Finset.sum_singleton]
  simp only [pow_zero, mul_zero, tsub_zero, one_mul, Nat.factorial, ↓reduceIte, pow_one,
    Nat.succ_eq_add_one]
  rw [hrep]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; intro heq
  have hcalc : (-1 : ℝ) / 8 * (-(4 / Real.pi) * ((2 * Real.pi) ^ 3 / 6 * (Real.pi / 4))) = 0 := by
    linarith
  field_simp [hpi] at hcalc; linarith [pow_pos Real.pi_pos 3]

/-! ### 4. Explicit Step-Series Box Coefficients and $N = 2, 3, 4$ Computations -/

private lemma stepSin_one_two_box_sums (N : ℕ) (hN : 1 ≤ N) :
    (Even N → ∀ j₀ < 4, stepSinEvenCoeff N 1 2 j₀ = if j₀ ≤ 1 then -1 else 1) ∧
    (Odd N → ∀ j₀ < 4, stepSinOddCoeff N 1 2 j₀ = if j₀ = 0 ∨ j₀ = 3 then -1 else 1) := by
  have hpow (m : ℕ) : Complex.exp (Complex.I * Real.pi * m / 2) = Complex.I ^ m := by
    rw [show Complex.I * Real.pi * m / 2 =
        (m : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_mul_I]; simp
  have hsin2 : Real.sin ((2 : ℝ) ^ N * (Real.pi / 2)) = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN
    rw [hm, pow_succ, show (2 : ℝ) ^ m * 2 * (Real.pi / 2) = ((2 ^ m : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_nat_mul_pi]
  have hterm {s₃ : ℝ} (hs₃ : Real.sin ((3 : ℝ) ^ N * (Real.pi / 2)) = s₃) (j : ℕ) :
      ((2 * (2 : ℂ))⁻¹ * ∑ r ∈ Finset.range (2 * 2),
        (Real.sin ((r : ℝ) ^ N * (Real.pi * 1 / 2)) : ℂ) *
          Complex.exp (Complex.I * Real.pi * j * r / 2)) =
        (4 : ℂ)⁻¹ * (Complex.I ^ j + (s₃ : ℂ) * Complex.I ^ (3 * j)) := by
    rw [show 2 * 2 = 4 by rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, mul_one, zero_pow (by omega : N ≠ 0), zero_mul, Real.sin_zero,
      Complex.ofReal_zero, one_pow, one_mul, Real.sin_pi_div_two, Complex.ofReal_one, hsin2,
      add_zero, hs₃]
    rw [show Complex.I * Real.pi * j * 3 / 2 = Complex.I * Real.pi * ((3 * j : ℕ) : ℂ) / 2 by
      push_cast; ring, hpow j, hpow (3 * j)]; norm_num
  constructor
  · intro hev j₀ hj₀
    have hs₃ : Real.sin ((3 : ℝ) ^ N * (Real.pi / 2)) = 1 := by
      have hdiv := Nat.div_add_mod ((2 * 1 + 1) ^ N) 4
      rw [odd_even_pow_mod_four hev 1] at hdiv
      have hp3 : (3 : ℝ) ^ N = ((4 * (3 ^ N / 4) + 1 : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
      rw [hp3, show ((4 * (3 ^ N / 4) + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          Real.pi / 2 + ((3 ^ N / 4 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [stepSinEvenCoeff_apply]; simp only [Nat.cast_one, Nat.cast_ofNat]
    simp_rw [hterm hs₃]; rw [show 2 * 2 = 4 by rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 by omega with rfl | rfl | rfl | rfl <;>
      simp [pow_succ] <;> norm_num
  · intro hodd j₀ hj₀
    have hs₃ : Real.sin ((3 : ℝ) ^ N * (Real.pi / 2)) = -1 := by
      obtain ⟨u, hu⟩ := odd_odd_pow_eq hodd 1
      have hp3 : (3 : ℝ) ^ N = ((4 * u + 3 : ℕ) : ℝ) := by exact_mod_cast hu
      rw [hp3, show ((4 * u + 3 : ℕ) : ℝ) * (Real.pi / 2) =
          (Real.pi / 2 + Real.pi) + (u : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [stepSinOddCoeff_apply]; simp only [Nat.cast_one, Nat.cast_ofNat]
    simp_rw [hterm hs₃]; rw [show 2 * 2 = 4 by rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rcases show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 by omega with rfl | rfl | rfl | rfl <;>
      simp [pow_succ] <;> norm_num

/-- Explicit odd-order box coefficients $\tilde{b}_j(1/2)$ for $N = 3$ (`fkoqy.tex:835`). -/
theorem stepSinOddCoeff_three_one_two :
    stepSinOddCoeff 3 1 2 0 = -1 ∧ stepSinOddCoeff 3 1 2 1 = 1 ∧
    stepSinOddCoeff 3 1 2 2 = 1 ∧ stepSinOddCoeff 3 1 2 3 = -1 := by
  have h := (stepSin_one_two_box_sums 3 (by decide)).2 (by decide : Odd 3)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [simpa using h 0 (by decide); simpa using h 1 (by decide);
    simpa using h 2 (by decide); simpa using h 3 (by decide)]

private lemma intervalIntegrable_realIteratedAntideriv_box (N : ℕ) :
    ∀ (M : ℕ) (a b : ℝ), IntervalIntegrable
      (realIteratedAntideriv M fun z ↦ ∑ j ∈ Finset.range (2 * 2),
        (if Even N then stepSinEvenCoeff N 1 2 j else stepSinOddCoeff N 1 2 j) * boxFun j 2 z)
      volume a b
  | 0, a, b => by
      let g : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (2 * 2),
        (if Even N then stepSinEvenCoeff N 1 2 j else stepSinOddCoeff N 1 2 j) * boxFun j 2 z
      have hg_meas : Measurable g := Finset.measurable_sum _ fun j _ ↦ by
        refine Measurable.const_mul ?_ _; simp only [boxFun_def]
        exact Measurable.ite ((MeasurableSet.const _).inter
          (measurableSet_Ici.inter measurableSet_Iio)) measurable_const measurable_const
      have hbd (u v : ℝ) (huv : u ≤ v) : IntervalIntegrable g volume u v := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
        refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hg_meas.aestronglyMeasurable
          (M := ∑ j ∈ Finset.range (2 * 2),
            |if Even N then stepSinEvenCoeff N 1 2 j else stepSinOddCoeff N 1 2 j|)
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul, boxFun_apply]; split_ifs <;> simp [abs_nonneg]
      rw [show realIteratedAntideriv 0 g = g from funext (realIteratedAntideriv_zero g)]
      exact (le_total a b).elim (hbd a b) fun hba ↦ (hbd b a hba).symm
  | M + 1, a, b => by
      let g : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (2 * 2),
        (if Even N then stepSinEvenCoeff N 1 2 j else stepSinOddCoeff N 1 2 j) * boxFun j 2 z
      have hcont : Continuous (realIteratedAntideriv (M + 1) g) := by
        rw [show realIteratedAntideriv (M + 1) g =
            fun x ↦ ∫ y in (0 : ℝ)..x, realIteratedAntideriv M g y from
          funext (realIteratedAntideriv_succ M g)]
        exact intervalIntegral.continuous_primitive
          (intervalIntegrable_realIteratedAntideriv_box N M) 0
      exact hcont.intervalIntegrable a b

private lemma antideriv_poly3 {f : ℝ → ℝ} {a b y : ℝ} (hya : a ≤ y) (hyb : y ≤ b)
    (hf_int : ∀ u v : ℝ, IntervalIntegrable f volume u v) (c₃ c₂ c₁ c₀ G₀ : ℝ)
    (hFa : ∫ z in (0 : ℝ)..a, f z = G₀)
    (hbranch : ∀ z ∈ Set.Ioo a b, f z = c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀) :
    ∫ z in (0 : ℝ)..y, f z = G₀ + (c₃ / 4 * (y ^ 4 - a ^ 4) +
      c₂ / 3 * (y ^ 3 - a ^ 3) + c₁ / 2 * (y ^ 2 - a ^ 2) + c₀ * (y - a)) := by
  have hae : ∀ᵐ z ∂volume, z ∈ Set.uIoc a y → f z = c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ := by
    rw [Set.uIoc_of_le hya]
    have hsub : {z : ℝ | ¬(z ∈ Set.Ioc a y → f z = c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀)} ⊆
        {y} := by
      intro z hz; simp only [Set.mem_ofPred_eq, not_imp] at hz
      rcases lt_or_eq_of_le hz.1.2 with hlt | rfl
      · exact absurd (hbranch z ⟨hz.1.1, hlt.trans_le hyb⟩) hz.2
      · exact Set.mem_singleton _
    exact mem_ae_iff.mpr (measure_mono_null hsub (measure_singleton y))
  let F : ℝ → ℝ := fun z ↦ c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀
  let G : ℝ → ℝ := fun z ↦ c₃ / 4 * z ^ 4 + c₂ / 3 * z ^ 3 + c₁ / 2 * z ^ 2 + c₀ * z
  have hderiv (z : ℝ) : HasDerivAt G (F z) z := by
    have d4 := (hasDerivAt_pow 4 z).const_mul (c₃ / 4)
    have d3 := (hasDerivAt_pow 3 z).const_mul (c₂ / 3)
    have d2 := (hasDerivAt_pow 2 z).const_mul (c₁ / 2)
    have d1 := (hasDerivAt_id z).const_mul c₀
    exact (((d4.add d3).add d2).add d1).congr_deriv (by simp [F]; ring)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 a) (hf_int a y), hFa,
    intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hderiv z) (hF_cont.intervalIntegrable a y)]
  dsimp [G]; ring

private lemma antideriv_pw2 {f : ℝ → ℝ} (hf : ∀ u v : ℝ, IntervalIntegrable f volume u v)
    (a₃ a₂ a₁ a₀ b₃ b₂ b₁ b₀ : ℝ)
    (hL : ∀ z ∈ Set.Ioo 0 Real.pi, f z = a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀)
    (hR : ∀ z ∈ Set.Ioo Real.pi (2 * Real.pi), f z = b₃ * z ^ 3 + b₂ * z ^ 2 + b₁ * z + b₀)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * Real.pi)) :
    ∫ z in (0 : ℝ)..y, f z =
      if y ≤ Real.pi then a₃ / 4 * y ^ 4 + a₂ / 3 * y ^ 3 + a₁ / 2 * y ^ 2 + a₀ * y
      else (a₃ / 4 * Real.pi ^ 4 + a₂ / 3 * Real.pi ^ 3 + a₁ / 2 * Real.pi ^ 2 + a₀ * Real.pi) +
        (b₃ / 4 * (y ^ 4 - Real.pi ^ 4) + b₂ / 3 * (y ^ 3 - Real.pi ^ 3) +
          b₁ / 2 * (y ^ 2 - Real.pi ^ 2) + b₀ * (y - Real.pi)) := by
  have hpi : ∫ z in (0 : ℝ)..Real.pi, f z =
      a₃ / 4 * Real.pi ^ 4 + a₂ / 3 * Real.pi ^ 3 + a₁ / 2 * Real.pi ^ 2 + a₀ * Real.pi := by
    rw [antideriv_poly3 Real.pi_pos.le le_rfl hf a₃ a₂ a₁ a₀ 0 (by simp) hL]; ring
  by_cases hyp : y ≤ Real.pi
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyp h,
      antideriv_poly3 hy.1 hyp hf a₃ a₂ a₁ a₀ 0 (by simp) hL]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyp,
      antideriv_poly3 (le_of_not_ge hyp) hy.2 hf b₃ b₂ b₁ b₀ _ hpi hR]

private lemma antideriv_pw3 {f : ℝ → ℝ} (hf : ∀ u v : ℝ, IntervalIntegrable f volume u v)
    (a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ : ℝ)
    (h1 : ∀ z ∈ Set.Ioo 0 (Real.pi / 2), f z = a₂ * z ^ 2 + a₁ * z + a₀)
    (h2 : ∀ z ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), f z = b₂ * z ^ 2 + b₁ * z + b₀)
    (h3 : ∀ z ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), f z = c₂ * z ^ 2 + c₁ * z + c₀)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * Real.pi)) :
    ∫ z in (0 : ℝ)..y, f z =
      if y ≤ Real.pi / 2 then a₂ / 3 * y ^ 3 + a₁ / 2 * y ^ 2 + a₀ * y
      else if y ≤ 3 * Real.pi / 2 then
        (a₂ / 3 * (Real.pi / 2) ^ 3 + a₁ / 2 * (Real.pi / 2) ^ 2 + a₀ * (Real.pi / 2)) +
          (b₂ / 3 * (y ^ 3 - (Real.pi / 2) ^ 3) + b₁ / 2 * (y ^ 2 - (Real.pi / 2) ^ 2) +
            b₀ * (y - Real.pi / 2))
      else
        (a₂ / 3 * (Real.pi / 2) ^ 3 + a₁ / 2 * (Real.pi / 2) ^ 2 + a₀ * (Real.pi / 2)) +
          (b₂ / 3 * ((3 * Real.pi / 2) ^ 3 - (Real.pi / 2) ^ 3) +
            b₁ / 2 * ((3 * Real.pi / 2) ^ 2 - (Real.pi / 2) ^ 2) +
            b₀ * (3 * Real.pi / 2 - Real.pi / 2)) +
          (c₂ / 3 * (y ^ 3 - (3 * Real.pi / 2) ^ 3) +
            c₁ / 2 * (y ^ 2 - (3 * Real.pi / 2) ^ 2) + c₀ * (y - 3 * Real.pi / 2)) := by
  have h1e : ∫ z in (0 : ℝ)..(Real.pi / 2), f z =
      a₂ / 3 * (Real.pi / 2) ^ 3 + a₁ / 2 * (Real.pi / 2) ^ 2 + a₀ * (Real.pi / 2) := by
    rw [antideriv_poly3 (by positivity) le_rfl hf 0 a₂ a₁ a₀ 0 (by simp)
      fun z hz ↦ by rw [h1 z hz]; ring]; ring
  have h2e : ∫ z in (0 : ℝ)..(3 * Real.pi / 2), f z =
      (a₂ / 3 * (Real.pi / 2) ^ 3 + a₁ / 2 * (Real.pi / 2) ^ 2 + a₀ * (Real.pi / 2)) +
        (b₂ / 3 * ((3 * Real.pi / 2) ^ 3 - (Real.pi / 2) ^ 3) +
          b₁ / 2 * ((3 * Real.pi / 2) ^ 2 - (Real.pi / 2) ^ 2) +
          b₀ * (3 * Real.pi / 2 - Real.pi / 2)) := by
    rw [antideriv_poly3 (by linarith [Real.pi_pos]) le_rfl hf 0 b₂ b₁ b₀ _ h1e
      fun z hz ↦ by rw [h2 z hz]; ring]; ring
  by_cases hy1 : y ≤ Real.pi / 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy1 h,
      antideriv_poly3 hy.1 hy1 hf 0 a₂ a₁ a₀ 0 (by simp) fun z hz ↦ by rw [h1 z hz]; ring]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy1]
    by_cases hy2 : y ≤ 3 * Real.pi / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy2 h,
        antideriv_poly3 (le_of_not_ge hy1) hy2 hf 0 b₂ b₁ b₀ _ h1e
          fun z hz ↦ by rw [h2 z hz]; ring]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy2,
        antideriv_poly3 (le_of_not_ge hy2) hy.2 hf 0 c₂ c₁ c₀ _ h2e
          fun z hz ↦ by rw [h3 z hz]; ring]; ring

private lemma monomialStepH_two_even_one_two {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    realIteratedAntideriv 2 (fun z ↦ ∑ j ∈ Finset.range (2 * 2),
        (if Even N then stepSinEvenCoeff N 1 2 j else stepSinOddCoeff N 1 2 j) *
          boxFun j 2 z) x =
      if x ≤ Real.pi then -x ^ 2 / 2 else (x ^ 2 - 4 * Real.pi * x + 2 * Real.pi ^ 2) / 2 := by
  let g : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (2 * 2),
    (if Even N then stepSinEvenCoeff N 1 2 j else stepSinOddCoeff N 1 2 j) * boxFun j 2 z
  have hb := (stepSin_one_two_box_sums N (by omega)).1 hNeven
  have hbox (j : ℕ) (hj : j < 4) {z : ℝ}
      (hz : z ∈ Set.Ico (Real.pi * (j : ℝ) / 2) (Real.pi * ((j : ℝ) + 1) / 2)) :
      g z = stepSinEvenCoeff N 1 2 j := by
    dsimp only [g]
    rw [sum_mul_boxFun_eq hj _ (by simpa [Nat.cast_ofNat] using hz),
      ite_eq_left_iff.mpr fun h ↦ absurd hNeven h]
  have hgL {z : ℝ} (hz : z ∈ Set.Ioo 0 Real.pi) : g z = -1 := by
    rcases lt_or_ge z (Real.pi / 2) with hz1 | hz1
    · rw [hbox 0 (by decide) ⟨by simpa using hz.1.le, by simpa using hz1⟩, hb 0 (by decide)]
      norm_num
    · rw [hbox 1 (by decide) ⟨by simp; linarith, by simp; linarith [hz.2]⟩, hb 1 (by decide)]
      norm_num
  have hgR {z : ℝ} (hz : z ∈ Set.Ioo Real.pi (2 * Real.pi)) : g z = 1 := by
    rcases lt_or_ge z (3 * Real.pi / 2) with hz1 | hz1
    · rw [hbox 2 (by decide) ⟨by simp; linarith [hz.1], by simp; linarith⟩, hb 2 (by decide)]
      norm_num
    · rw [hbox 3 (by decide) ⟨by simp; linarith, by simp; linarith [hz.2]⟩, hb 3 (by decide)]
      norm_num
  have h1 {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * Real.pi)) :
      realIteratedAntideriv 1 g y = if y ≤ Real.pi then -y else y - 2 * Real.pi := by
    rw [realIteratedAntideriv_succ,
      antideriv_pw2 (intervalIntegrable_realIteratedAntideriv_box N 0) 0 0 0 (-1) 0 0 0 1
        (fun z hz ↦ by rw [realIteratedAntideriv_zero]; change g z = _; rw [hgL hz]; ring)
        (fun z hz ↦ by rw [realIteratedAntideriv_zero]; change g z = _; rw [hgR hz]; ring) hy]
    split_ifs <;> ring
  change realIteratedAntideriv 2 g x = _
  rw [realIteratedAntideriv_succ,
    antideriv_pw2 (intervalIntegrable_realIteratedAntideriv_box N 1)
      0 0 (-1) 0 0 0 1 (-2 * Real.pi)
      (fun z hz ↦ by
        rw [h1 ⟨hz.1.le, hz.2.le.trans (by linarith [Real.pi_pos])⟩,
          ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]; ring)
      (fun z hz ↦ by
        rw [h1 ⟨by linarith [Real.pi_pos, hz.1], hz.2.le⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.1)]; ring) hx]
  split_ifs <;> ring

/-- Explicit piecewise quadratic formula for $H_{1,2}^2(x)$ on $[0, 2\pi]$ (`fkoqy.tex:447-452`).
-/
theorem monomialStepH_two_one_two {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    monomialStepH 2 1 2 x =
      if x ≤ Real.pi then -x ^ 2 / 2 else (x ^ 2 - 4 * Real.pi * x + 2 * Real.pi ^ 2) / 2 :=
  monomialStepH_two_even_one_two le_rfl even_two hx

/-- Exact boundary value $H_{1,2}^2(2\pi) = -\pi^2$. -/
theorem monomialStepH_two_one_two_two_pi : monomialStepH 2 1 2 (2 * Real.pi) = -(Real.pi ^ 2) := by
  rw [monomialStepH_two_one_two ⟨Real.two_pi_pos.le, le_rfl⟩,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos])]; ring

/-- Explicit evaluation $\sigma(2) = \sum_{n=0}^\infty (2n+1)^{-2} = \pi^2 / 8$ (`fkoqy.tex:456`,
derived directly from `(3.18)` at $N = 2$). -/
theorem oddZetaSigma_two_eq : oddZetaSigma 2 = Real.pi ^ 2 / 8 := by
  rw [oddZetaSigma_repaired_recursion le_rfl even_two,
    show Finset.Ico 1 (2 / 2) = ∅ by decide, Finset.sum_empty, mul_zero, sub_zero,
    monomialStepH_two_one_two_two_pi]; norm_num; ring

/-- Explicit three-branch piecewise cubic formula for $H_{1,2}^3(x)$ on $[0, 2\pi]$
(`fkoqy.tex:838-844`). -/
theorem monomialStepH_three_one_two {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    monomialStepH 3 1 2 x =
      if x ≤ Real.pi / 2 then -(1 / 6 : ℝ) * x ^ 3
      else if x ≤ 3 * Real.pi / 2 then
        (1 / 6 : ℝ) *
          (x ^ 3 - 3 * Real.pi * x ^ 2 + (3 * Real.pi ^ 2 / 2) * x - Real.pi ^ 3 / 4)
      else -(1 / 6 : ℝ) *
        (x ^ 3 - 6 * Real.pi * x ^ 2 + 12 * Real.pi ^ 2 * x - 13 * Real.pi ^ 3 / 2) := by
  let g : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (2 * 2),
    (if Even 3 then stepSinEvenCoeff 3 1 2 j else stepSinOddCoeff 3 1 2 j) * boxFun j 2 z
  obtain ⟨hb0, hb1, hb2, hb3⟩ := stepSinOddCoeff_three_one_two
  have hbox (j : ℕ) (hj : j < 4) {z : ℝ}
      (hz : z ∈ Set.Ico (Real.pi * (j : ℝ) / 2) (Real.pi * ((j : ℝ) + 1) / 2)) :
      g z = stepSinOddCoeff 3 1 2 j := by
    dsimp only [g]
    rw [sum_mul_boxFun_eq hj _ (by simpa [Nat.cast_ofNat] using hz),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hg0 {z : ℝ} (hz : z ∈ Set.Ioo 0 (Real.pi / 2)) : g z = -1 := by
    rw [hbox 0 (by decide) ⟨by simpa using hz.1.le, by simpa using hz.2⟩, hb0]
  have hg12 {z : ℝ} (hz : z ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) : g z = 1 := by
    rcases lt_or_ge z Real.pi with hz1 | hz1
    · rw [hbox 1 (by decide) ⟨by simp; linarith [hz.1], by simp; linarith⟩, hb1]
    · rw [hbox 2 (by decide) ⟨by simp; linarith, by simp; linarith [hz.2]⟩, hb2]
  have hg3 {z : ℝ} (hz : z ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi)) : g z = -1 := by
    rw [hbox 3 (by decide) ⟨by simp; linarith [hz.1], by simp; linarith [hz.2]⟩, hb3]
  have h1 {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * Real.pi)) : realIteratedAntideriv 1 g y =
      if y ≤ Real.pi / 2 then -y else if y ≤ 3 * Real.pi / 2 then y - Real.pi
      else 2 * Real.pi - y := by
    rw [realIteratedAntideriv_succ,
      antideriv_pw3 (intervalIntegrable_realIteratedAntideriv_box 3 0)
        0 0 (-1) 0 0 1 0 0 (-1)
        (fun z hz ↦ by rw [realIteratedAntideriv_zero]; change g z = _; rw [hg0 hz]; ring)
        (fun z hz ↦ by rw [realIteratedAntideriv_zero]; change g z = _; rw [hg12 hz]; ring)
        (fun z hz ↦ by rw [realIteratedAntideriv_zero]; change g z = _; rw [hg3 hz]; ring) hy]
    split_ifs <;> ring
  have h2 {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * Real.pi)) : realIteratedAntideriv 2 g y =
      if y ≤ Real.pi / 2 then -y ^ 2 / 2
      else if y ≤ 3 * Real.pi / 2 then y ^ 2 / 2 - Real.pi * y + Real.pi ^ 2 / 4
      else -y ^ 2 / 2 + 2 * Real.pi * y - 2 * Real.pi ^ 2 := by
    rw [realIteratedAntideriv_succ,
      antideriv_pw3 (intervalIntegrable_realIteratedAntideriv_box 3 1)
        0 (-1) 0 0 1 (-Real.pi) 0 (-1) (2 * Real.pi)
        (fun z hz ↦ by
          rw [h1 ⟨hz.1.le, by linarith [Real.pi_pos, hz.2]⟩,
            ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]; ring)
        (fun z hz ↦ by
          rw [h1 ⟨by linarith [Real.pi_pos, hz.1], by linarith [Real.pi_pos, hz.2]⟩,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.1),
            ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]; ring)
        (fun z hz ↦ by
          rw [h1 ⟨by linarith [Real.pi_pos, hz.1], hz.2.le⟩,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos, hz.1]),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.1)]; ring) hy]
    split_ifs <;> ring
  rw [monomialStepH_apply]; change realIteratedAntideriv 3 g x = _
  rw [realIteratedAntideriv_succ,
    antideriv_pw3 (intervalIntegrable_realIteratedAntideriv_box 3 2)
      (-1 / 2) 0 0 (1 / 2) (-Real.pi) (Real.pi ^ 2 / 4) (-1 / 2) (2 * Real.pi) (-2 * Real.pi ^ 2)
      (fun z hz ↦ by
        rw [h2 ⟨hz.1.le, by linarith [Real.pi_pos, hz.2]⟩,
          ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]; ring)
      (fun z hz ↦ by
        rw [h2 ⟨by linarith [Real.pi_pos, hz.1], by linarith [Real.pi_pos, hz.2]⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.1),
          ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]; ring)
      (fun z hz ↦ by
        rw [h2 ⟨by linarith [Real.pi_pos, hz.1], hz.2.le⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos, hz.1]),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.1)]; ring) hx]
  split_ifs <;> ring

/-- Exact boundary value $H_{1,2}^3(2\pi) = -\pi^3 / 4$. -/
theorem monomialStepH_three_one_two_two_pi :
    monomialStepH 3 1 2 (2 * Real.pi) = -(Real.pi ^ 3 / 4) := by
  rw [monomialStepH_three_one_two ⟨Real.two_pi_pos.le, le_rfl⟩,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos]),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos])]; ring

/-- Explicit evaluation $\tau(3) = \sum_{n=0}^\infty (-1)^n / (2n+1)^3 = \pi^3 / 32$
(`fkoqy.tex:848`). -/
theorem oddBetaTau_three_eq : oddBetaTau 3 = Real.pi ^ 3 / 32 := by
  rw [oddBetaTau_repaired_recursion (by decide : 3 ≤ 3) (by decide : Odd 3),
    show Finset.Ico 1 ((3 - 1) / 2) = ∅ by decide, Finset.sum_empty, mul_zero, sub_zero,
    monomialStepH_three_one_two_two_pi]; norm_num; ring

/-- `HasSum` form of $\tau(3) = \pi^3 / 32$ (`fkoqy.tex:848`). -/
theorem hasSum_oddBetaTau_three :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 3) (Real.pi ^ 3 / 32) := by
  rw [← oddBetaTau_three_eq, oddBetaTau_apply]
  exact (summable_oddBetaTau_term (by decide : 2 ≤ 3)).hasSum

/-- Explicit two-branch piecewise quartic formula for $H_{1,2}^4(x)$ on $[0, 2\pi]$
(`fkoqy.tex:852-857`). -/
theorem monomialStepH_four_one_two {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    monomialStepH 4 1 2 x =
      if x ≤ Real.pi then -(1 / 24 : ℝ) * x ^ 4
      else (1 / 24 : ℝ) *
        (x ^ 4 - 8 * Real.pi * x ^ 3 + 12 * Real.pi ^ 2 * x ^ 2 -
          8 * Real.pi ^ 3 * x + 2 * Real.pi ^ 4) := by
  let g : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (2 * 2),
    (if Even 4 then stepSinEvenCoeff 4 1 2 j else stepSinOddCoeff 4 1 2 j) * boxFun j 2 z
  have h2 {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * Real.pi)) : realIteratedAntideriv 2 g y =
      if y ≤ Real.pi then -y ^ 2 / 2 else (y ^ 2 - 4 * Real.pi * y + 2 * Real.pi ^ 2) / 2 :=
    monomialStepH_two_even_one_two (by decide : 2 ≤ 4) (by decide : Even 4) hy
  have h3 {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * Real.pi)) : realIteratedAntideriv 3 g y =
      if y ≤ Real.pi then -y ^ 3 / 6
      else y ^ 3 / 6 - Real.pi * y ^ 2 + Real.pi ^ 2 * y - Real.pi ^ 3 / 3 := by
    rw [realIteratedAntideriv_succ,
      antideriv_pw2 (intervalIntegrable_realIteratedAntideriv_box 4 2)
        0 (-1 / 2) 0 0 0 (1 / 2) (-2 * Real.pi) (Real.pi ^ 2)
        (fun z hz ↦ by
          rw [h2 ⟨hz.1.le, hz.2.le.trans (by linarith [Real.pi_pos])⟩,
            ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]; ring)
        (fun z hz ↦ by
          rw [h2 ⟨by linarith [Real.pi_pos, hz.1], hz.2.le⟩,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.1)]; ring) hy]
    split_ifs <;> ring
  rw [monomialStepH_apply]; change realIteratedAntideriv 4 g x = _
  rw [realIteratedAntideriv_succ,
    antideriv_pw2 (intervalIntegrable_realIteratedAntideriv_box 4 3)
      (-1 / 6) 0 0 0 (1 / 6) (-Real.pi) (Real.pi ^ 2) (-Real.pi ^ 3 / 3)
      (fun z hz ↦ by
        rw [h3 ⟨hz.1.le, hz.2.le.trans (by linarith [Real.pi_pos])⟩,
          ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]; ring)
      (fun z hz ↦ by
        rw [h3 ⟨by linarith [Real.pi_pos, hz.1], hz.2.le⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.1)]; ring) hx]
  split_ifs <;> ring

/-- Exact boundary value $H_{1,2}^4(2\pi) = -7\pi^4 / 12$. -/
theorem monomialStepH_four_one_two_two_pi :
    monomialStepH 4 1 2 (2 * Real.pi) = -(7 * Real.pi ^ 4 / 12) := by
  rw [monomialStepH_four_one_two ⟨Real.two_pi_pos.le, le_rfl⟩,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Real.pi_pos])]; ring

/-- Explicit evaluation $\sigma(4) = \sum_{n=0}^\infty (2n+1)^{-4} = \pi^4 / 96$
(`fkoqy.tex:861`). -/
theorem oddZetaSigma_four_eq : oddZetaSigma 4 = Real.pi ^ 4 / 96 := by
  rw [oddZetaSigma_repaired_recursion (by decide : 2 ≤ 4) (by decide : Even 4),
    show Finset.Ico 1 (4 / 2) = {1} by decide, Finset.sum_singleton,
    monomialStepH_four_one_two_two_pi, oddZetaSigma_two_eq]
  norm_num [Nat.factorial]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring

/-- `HasSum` form of $\sigma(4) = \pi^4 / 96$ (`fkoqy.tex:861`). -/
theorem hasSum_oddZetaSigma_four :
    HasSum (fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 96) := by
  rw [← oddZetaSigma_four_eq, oddZetaSigma_apply]
  exact (summable_oddZetaSigma_term (by decide : 2 ≤ 4)).hasSum

/-- Disproof of the printed coefficient $4\pi^2 / 3!$ (missing factor $8$ from
$(4/\pi)(2\pi)^3 / 3! = 32\pi^2 / 3!$) in `fkoqy.tex:861`. -/
theorem oddZetaSigma_four_printed_coeff_ne :
    (1 / 8 : ℝ) * (monomialStepH 4 1 2 (2 * Real.pi) +
      (4 * Real.pi ^ 2 / ((3 : ℕ).factorial : ℝ)) * oddZetaSigma 2) ≠ Real.pi ^ 4 / 96 := by
  rw [monomialStepH_four_one_two_two_pi, oddZetaSigma_two_eq]; norm_num [Nat.factorial]
  intro heq; linarith [pow_pos Real.pi_pos 4]

/-- Basel quartic identity $\zeta(4) = \sum_{n=1}^\infty n^{-4} = \pi^4 / 90$ (`fkoqy.tex:864`),
proved by even-odd splitting from $\sigma(4) = \pi^4 / 96$. -/
theorem hasSum_one_div_pow_four :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
  let f : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 4
  have hf_sum : Summable f := by
    rw [show f = fun n : ℕ ↦ 1 / (n : ℝ) ^ 4 by ext n; by_cases hn : n = 0 <;> simp [f, hn]]
    exact Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)
  have hsplit (M : ℕ) : ∑ n ∈ Finset.range (2 * M), f n =
      ∑ k ∈ Finset.range M, f (2 * k) + ∑ k ∈ Finset.range M, f (2 * k + 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
  have hev_term (k : ℕ) : f (2 * k) = (1 / 16 : ℝ) * f k := by
    by_cases hk : k = 0
    · simp [f, hk]
    · simp only [f, hk, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ↓reduceIte, Nat.cast_mul,
        Nat.cast_ofNat]; ring
  have h_lhs : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (2 * M), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    hf_sum.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)
  have ht_ev : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, f (2 * k)) atTop
      (𝓝 ((1 / 16 : ℝ) * (∑' k : ℕ, f k))) := by
    simp_rw [hev_term, ← Finset.mul_sum]; exact hf_sum.hasSum.tendsto_sum_nat.const_mul _
  have ht_odd : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, f (2 * k + 1)) atTop
      (𝓝 (Real.pi ^ 4 / 96)) := by
    simp_rw [show ∀ k : ℕ, f (2 * k + 1) = 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 4 by intro k; simp [f]]
    exact hasSum_oddZetaSigma_four.tendsto_sum_nat
  have hval := tendsto_nhds_unique h_lhs ((ht_ev.add ht_odd).congr fun M ↦ (hsplit M).symm)
  exact (by linarith : ∑' n : ℕ, f n = Real.pi ^ 4 / 90) ▸ hf_sum.hasSum

end

end Papers.arxiv_2309_14890
