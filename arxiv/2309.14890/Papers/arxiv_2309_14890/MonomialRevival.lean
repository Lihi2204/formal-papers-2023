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

public import Papers.arxiv_2309_14890.StepSeries
public import PaperLib.Analysis.Fourier.Modulus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Monomial Dispersive Revival: Repaired Theorem 3.1, Counterexample, and Corollary 3.3

Formalizes Section 3.1 through Corollary 3.3 of `arXiv:2309.14890`
(`fkoqy.tex:690-803`): Tauber–Jordan Fourier decay and convergence
of `monomialII` and `monomialPartialC`; equation `(3.8)` (`\label{parJ}`); disproof of printed
Theorem 3.1 (`\label{thm-ge-eq}`) at $N = 2, p = 1, q = 2, f = 0, g(x) = \cos x + \cos(4x)$;
repaired Theorem 3.1 via $L^2$ Fourier series convergence and `iteratedAntideriv_shift_sub`; and
Corollary 3.3 (`\label{sol-ge-eqN-ivs}`, `(3.9)`–`(3.10)`).

## Main declarations

* `Papers.«arxiv-2309.14890».periodicFourierCoeff_le_div_natAbs`, `monomialII`,
  `summable_monomialII_term`, `monomialPartialC`, `summable_monomialPartialC_term`.
* `Papers.«arxiv-2309.14890».iteratedAntideriv_exp`, `periodicBlockAntideriv_exp`,
  `iteratedAntideriv_shift_sub`.
* `Papers.«arxiv-2309.14890».thm_ge_eq_counterexample`, `monomialII_rational_eq_repaired`,
  `thm_ge_eq_repaired`.
* `Papers.«arxiv-2309.14890».monomialStepD`, `summable_monomialStepD_term`,
  `realIteratedAntideriv_sin_div_even`, `realIteratedAntideriv_cos_div_odd`,
  `monomialII_stepDatum_eq_real`, `monomialII_stepDatum_eq_box_antideriv`,
  `periodicBlockAntideriv_ofReal_eq`, `cor_sol_ge_eqN_ivs`.

## Source correspondence

* Equations `(3.4)`–`(3.5)`, `(3.8)`, Theorem 3.1 (`\label{thm-ge-eq}`), and Corollary 3.3
  (`\label{sol-ge-eqN-ivs}`, `(3.9)`–`(3.10)`).

## Source notes

Printed Theorem 3.1 (`\label{thm-ge-eq}`, `fkoqy.tex:706`) commutes $\partial_x^{-N}$ past
spatial shifts $x \mapsto x - \pi j / q$ without the degree-$(N-1)$ Taylor correction at
$-s = -\pi j / q$. `thm_ge_eq_counterexample` refutes printed `(3.3)` on $[3\pi/2, 2\pi)$ for
both `iteratedAntideriv` and `periodicBlockAntideriv` even for arbitrary weights `b : ℕ → ℂ`,
while `thm_ge_eq_repaired` proves the exact corrected identity. All declarations are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real ENNReal

local instance instFactTwoPiPosMR : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma tendsto_Icc_neg_atTop :
    Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M) atTop atTop := by
  rw [tendsto_atTop]
  refine fun s ↦ eventually_atTop.mpr ⟨s.sup Int.natAbs, fun M hM k hk ↦ ?_⟩
  have hk_le : k.natAbs ≤ M := le_trans (Finset.le_sup (f := Int.natAbs) hk) hM
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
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

/-! ### 1. Bounded-Variation Fourier Decay, `monomialII`, and `monomialPartialC` -/

/-- Tauber–Jordan $O(|k|^{-1})$ bound for `periodicFourierCoeff` of any bounded-variation function
on $[0, 2\pi]$. -/
theorem periodicFourierCoeff_le_div_natAbs {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, k ≠ 0 → ‖periodicFourierCoeff g k‖ ≤ C / (k.natAbs : ℝ) := by
  let C : ℝ := (‖g (2 * Real.pi) - g 0‖ +
    (eVariationOn g (Set.Icc 0 (2 * Real.pi))).toReal) / (2 * Real.pi)
  refine ⟨C, by positivity, fun k hk ↦ ?_⟩
  have hbd := MeasureTheory.norm_fourierCoeffOn_le_of_boundedVariationOn Real.two_pi_pos hbv hk
  rw [← periodicFourierCoeff_eq_fourierCoeffOn,
    show |(k : ℝ)| = (k.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
    at hbd
  exact hbd.trans_eq (by dsimp [C]; ring)

private lemma summable_fourier_sin_div {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) {N m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ m) := by
  obtain ⟨C, hC, hbd⟩ := periodicFourierCoeff_le_div_natAbs hbv
  refine Summable.of_norm_bounded ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left C)
    fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_intCast]
    have hkn : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hk_ge : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    have hnum : ‖periodicFourierCoeff g k‖ * |Real.sin ((k : ℝ) ^ N * t)| ≤ C / (k.natAbs : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg _)).trans
        ((mul_one _).trans_le (hbd k hk))
    calc
      ‖periodicFourierCoeff g k‖ * |Real.sin ((k : ℝ) ^ N * t)| / |(k : ℝ)| ^ m
        ≤ (C / (k.natAbs : ℝ)) / (k.natAbs : ℝ) ^ m := by
          rw [hkn]; exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = C / (k.natAbs : ℝ) ^ (m + 1) := by rw [div_div, ← pow_succ']
      _ ≤ C / (k.natAbs : ℝ) ^ 2 := div_le_div_of_nonneg_left hC (by positivity)
          (pow_le_pow_right₀ hk_ge (by omega : 2 ≤ m + 1))
      _ = C * (1 / (k : ℝ) ^ 2) := by rw [← hkn, sq_abs, mul_one_div]

/-- Bidirectional monomial velocity solution component $\mathrm{II}(t, x)$ from `(3.5)`
(`fkoqy.tex:734`). -/
def monomialII (N : ℕ) (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 then 0 else
    periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ N *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem monomialII_def :
    monomialII = fun (N : ℕ) (g : ℝ → ℂ) (t x : ℝ) ↦
      ∑' k : ℤ, if k = 0 then 0 else
        periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ N *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

@[simp]
theorem monomialII_apply (N : ℕ) (g : ℝ → ℂ) (t x : ℝ) :
    monomialII N g t x = ∑' k : ℤ, if k = 0 then 0 else
      periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ N *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

/-- Absolute summability of `monomialII N g t x` for $N \ge 2$ and $g$ of bounded variation. -/
theorem summable_monomialII_term {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ N *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  refine Summable.of_norm_bounded (summable_fourier_sin_div (N := N) (m := N) hbv
    (by omega) t).norm fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [hk, hexp]

/-- Taylor polynomial coefficient $C_j(t)$ from `(3.4)` (`\label{Cj}`, `fkoqy.tex:709`). -/
def monomialPartialC (N : ℕ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  (Complex.I ^ j / (j.factorial : ℂ)) * ∑' k : ℤ, if k = 0 then 0 else
    periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ (N - j)

theorem monomialPartialC_def :
    monomialPartialC = fun (N : ℕ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) ↦
      (Complex.I ^ j / (j.factorial : ℂ)) * ∑' k : ℤ, if k = 0 then 0 else
        periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ (N - j) := by rfl

@[simp]
theorem monomialPartialC_apply (N : ℕ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) :
    monomialPartialC N g t j =
      (Complex.I ^ j / (j.factorial : ℂ)) * ∑' k : ℤ, if k = 0 then 0 else
        periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ (N - j) := by rfl

/-- Absolute summability of `monomialPartialC N g t j` for $j < N$ and $g$ of bounded variation. -/
theorem summable_monomialPartialC_term {N j : ℕ} (hj : j < N) {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ (N - j)) :=
  summable_fourier_sin_div (N := N) (m := N - j) hbv (by omega) t

/-! ### 2. Equation `(3.8)`, Shifted Antiderivatives, and Repaired Theorem 3.1 -/

private lemma intervalIntegrable_iteratedAntideriv {g : ℝ → ℂ}
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    ∀ (M : ℕ) (a b : ℝ), IntervalIntegrable (iteratedAntideriv M g) volume a b
  | 0, a, b => by
      simpa only [show iteratedAntideriv 0 g = g from funext (iteratedAntideriv_zero g)] using
        hg a b
  | M + 1, a, b =>
      (by simpa only [show iteratedAntideriv (M + 1) g =
          fun x ↦ ∫ y in (0 : ℝ)..x, iteratedAntideriv M g y from
            funext (iteratedAntideriv_succ M g)] using
          intervalIntegral.continuous_primitive
            (intervalIntegrable_iteratedAntideriv hg M) 0 :
        Continuous (iteratedAntideriv (M + 1) g)).intervalIntegrable a b

private lemma iteratedAntideriv_const_mul (g : ℝ → ℂ) (c : ℂ) (M : ℕ) (x : ℝ) :
    iteratedAntideriv M (fun y ↦ c * g y) x = c * iteratedAntideriv M g x := by
  induction M generalizing x with
  | zero => simp only [iteratedAntideriv_zero]
  | succ M ih =>
      simp only [iteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y, intervalIntegral.integral_const_mul]

private lemma iteratedAntideriv_sub {f g : ℝ → ℂ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) (M : ℕ) (x : ℝ) :
    iteratedAntideriv M (fun y ↦ f y - g y) x =
      iteratedAntideriv M f x - iteratedAntideriv M g x := by
  induction M generalizing x with
  | zero => simp only [iteratedAntideriv_zero]
  | succ M ih =>
      simp only [iteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_sub (intervalIntegrable_iteratedAntideriv hf M 0 x)
          (intervalIntegrable_iteratedAntideriv hg M 0 x)]

private lemma iteratedAntideriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ∀ a b : ℝ, IntervalIntegrable (f i) volume a b) (M : ℕ) (x : ℝ) :
    iteratedAntideriv M (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, iteratedAntideriv M (f i) x := by
  induction M generalizing x with
  | zero => simp only [iteratedAntideriv_zero]
  | succ M ih =>
      simp only [iteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_finsetSum fun i hi ↦
          intervalIntegrable_iteratedAntideriv (hf i hi) M 0 x]

private lemma integral_cexp_const_mul (a : ℂ) (ha : a ≠ 0) (u v : ℝ) :
    ∫ y in u..v, Complex.exp (a * (y : ℂ)) =
      (Complex.exp (a * (v : ℂ)) - Complex.exp (a * (u : ℂ))) / a := by
  have hd : ∀ y ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) / a) (Complex.exp (a * (y : ℂ))) y :=
    fun y _ ↦ (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul a).cexp.div_const a).congr_deriv
      (by simp [mul_div_cancel_right₀ _ ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (a * (y : ℂ))).intervalIntegrable u v),
    sub_div]

private lemma integral_ofReal_pow (r : ℕ) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, (y : ℂ) ^ r = (x : ℂ) ^ (r + 1) / ((r + 1 : ℕ) : ℂ) := by
  have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) ((y : ℂ) ^ r) y := fun y _ ↦
    (((Complex.ofRealCLM.hasDerivAt (x := y)).pow (r + 1)).div_const _).congr_deriv (by
      simp only [Complex.ofRealCLM_apply]; push_cast; field_simp [hr1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y : ℝ ↦ (y : ℂ) ^ r).intervalIntegrable 0 x)]
  simp

/-- **Equation `(3.8)` (`\label{parJ}`, `fkoqy.tex:746`)** for `iteratedAntideriv` on
$\mathbb{R}$. -/
theorem iteratedAntideriv_exp (M : ℕ) {k : ℤ} (hk : k ≠ 0) (x : ℝ) :
    iteratedAntideriv M (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) / (Complex.I * (k : ℂ)) ^ M -
        ∑ j ∈ Finset.range M,
          (x : ℂ) ^ j / ((j.factorial : ℂ) * (Complex.I * (k : ℂ)) ^ (M - j)) := by
  let a : ℂ := Complex.I * (k : ℂ)
  have ha : a ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  change iteratedAntideriv M (fun y ↦ Complex.exp (a * (y : ℂ))) x = Complex.exp (a * (x : ℂ)) /
    a ^ M - ∑ j ∈ Finset.range M, (x : ℂ) ^ j / ((j.factorial : ℂ) * a ^ (M - j))
  induction M generalizing x with
  | zero => simp
  | succ M ih =>
      rw [iteratedAntideriv_succ, intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 x)
          ((continuous_finset_sum' _ _ fun j _ ↦ by fun_prop).intervalIntegrable 0 x),
        intervalIntegral.integral_div, integral_cexp_const_mul a ha 0 x, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, intervalIntegral.integral_finsetSum fun j _ ↦
          (by fun_prop : Continuous _).intervalIntegrable 0 x]
      have ht1 : (Complex.exp (a * (x : ℂ)) - 1) / a / a ^ M = Complex.exp (a * (x : ℂ)) /
          a ^ (M + 1) - (x : ℂ) ^ 0 / (((0 : ℕ).factorial : ℂ) * a ^ (M + 1 - 0)) := by
        rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, tsub_zero, pow_succ]
        field_simp [ha]
      have ht2 :
          ∑ j ∈ Finset.range M,
            (∫ y in (0 : ℝ)..x, (y : ℂ) ^ j / ((j.factorial : ℂ) * a ^ (M - j))) =
            ∑ j ∈ Finset.range M,
              (x : ℂ) ^ (j + 1) / (((j + 1).factorial : ℂ) * a ^ (M + 1 - (j + 1))) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have haM : a ^ (M - j) ≠ 0 := pow_ne_zero _ ha
          rw [intervalIntegral.integral_div, integral_ofReal_pow j x,
            show M + 1 - (j + 1) = M - j by omega, Nat.factorial_succ]
          push_cast; field_simp [hj1, hfj, haM]
      rw [ht1, ht2, Finset.sum_range_succ']; ring

/-- **Equation `(3.8)` (`\label{parJ}`, `fkoqy.tex:746`)** for `periodicBlockAntideriv` on
$[0, 2\pi)$. -/
theorem periodicBlockAntideriv_exp (M : ℕ) {k : ℤ} (hk : k ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (2 * Real.pi)) :
    periodicBlockAntideriv M (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) / (Complex.I * (k : ℂ)) ^ M -
        ∑ j ∈ Finset.range M,
          (x : ℂ) ^ j / ((j.factorial : ℂ) * (Complex.I * (k : ℂ)) ^ (M - j)) := by
  rw [periodicBlockAntideriv_eq_iteratedAntideriv_of_mem_Ico M _ hx]
  exact iteratedAntideriv_exp M hk x

/-- **Repaired spatial-shift identity for `iteratedAntideriv`**: shifting `g` by `s` introduces a
degree-$(M - 1)$ Taylor correction at `-s`. -/
theorem iteratedAntideriv_shift_sub {g : ℝ → ℂ}
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) (M : ℕ) (s x : ℝ) :
    iteratedAntideriv M (fun y ↦ g (y - s)) x =
      iteratedAntideriv M g (x - s) -
        ∑ r ∈ Finset.range M,
          iteratedAntideriv (M - r) g (-s) * (x : ℂ) ^ r / (r.factorial : ℂ) := by
  induction M generalizing x with
  | zero => simp
  | succ M ih =>
      have hcomp := intervalIntegrable_iteratedAntideriv hg M
      rw [iteratedAntideriv_succ, intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_sub (by simpa using (hcomp (0 - s) (x - s)).comp_sub_right s)
          ((continuous_finset_sum' _ _ fun r _ ↦ by fun_prop).intervalIntegrable 0 x)]
      have hmain : ∫ y in (0 : ℝ)..x, iteratedAntideriv M g (y - s) =
          iteratedAntideriv (M + 1) g (x - s) - iteratedAntideriv (M + 1) g (-s) := by
        rw [intervalIntegral.integral_comp_sub_right (iteratedAntideriv M g) s, zero_sub,
          ← intervalIntegral.integral_interval_sub_left (hcomp 0 (x - s)) (hcomp 0 (-s)),
          ← iteratedAntideriv_succ, ← iteratedAntideriv_succ]
      have hpoly :
          (∫ y in (0 : ℝ)..x, ∑ r ∈ Finset.range M,
            iteratedAntideriv (M - r) g (-s) * (y : ℂ) ^ r / (r.factorial : ℂ)) =
            ∑ r ∈ Finset.range M, iteratedAntideriv (M + 1 - (r + 1)) g (-s) *
              (x : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ) := by
        rw [intervalIntegral.integral_finsetSum fun r _ ↦
          (by fun_prop : Continuous _).intervalIntegrable 0 x]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        have hfr : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          integral_ofReal_pow r x, show M + 1 - (r + 1) = M - r by omega, Nat.factorial_succ]
        push_cast; field_simp [hr1, hfr]
      rw [hmain, hpoly, Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      ring

private lemma coeFn_finset_sum_Lp {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ p μ) :
    (↑↑(∑ i ∈ s, f i) : α → ℂ) =ᵐ[μ] fun a ↦ ∑ i ∈ s, (f i : α → ℂ) a := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ p μ] with a ha; simpa using ha
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma tendsto_integral_norm_sub_symmFourierPartialSum {h : ℝ → ℂ}
    (hbv : BoundedVariationOn h (Set.Icc 0 (2 * Real.pi))) :
    Tendsto (fun M : ℕ ↦
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        ‖h y - symmFourierPartialSum (periodicFourierCoeff h) M y‖) atTop (𝓝 0) := by
  have hint : IntervalIntegrable h volume 0 (2 * Real.pi) :=
    hbv.intervalIntegrable (by rw [Set.uIcc_of_le Real.two_pi_pos.le])
  have haesm := ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    hint).aestronglyMeasurable
  let C : ℝ := ‖h 0‖ + (eVariationOn h (Set.Icc 0 (2 * Real.pi))).toReal
  have hmemLp_Ioc : MemLp h 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    refine MemLp.of_bound haesm C ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun y hy ↦ ?_))
    have hdist := hbv.dist_le ⟨hy.1.le, hy.2⟩ ⟨le_rfl, Real.two_pi_pos.le⟩
    rw [dist_eq_norm] at hdist; linarith [norm_le_norm_sub_add (h y) (h 0)]
  let hLift : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) 0 h
  have hL2 : MemLp hLift 2 AddCircle.haarAddCircle :=
    ((by simpa [zero_add] using hmemLp_Ioc :
      MemLp h 2 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi)))).memLp_liftIoc).haarAddCircle
  let H : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) := hL2.toLp
  have hcoeff (k : ℤ) : fourierCoeff H k = periodicFourierCoeff h k := by
    rw [fourierCoeff_congr_ae hL2.coeFn_toLp, fourierCoeff_liftIoc_eq,
      periodicFourierCoeff_eq_fourierCoeffOn]
    congr 1; simp [zero_add]
  let S_Lp : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    fun M ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff H k • fourierLp 2 k
  have hL2_conv : Tendsto (fun M : ℕ ↦ ‖H - S_Lp M‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp
      ((hasSum_fourier_series_L2 H).comp tendsto_Icc_neg_atTop)).congr
      fun M ↦ by dsimp [Function.comp_apply, S_Lp]; rw [norm_sub_rev]
  have hS_ae (M : ℕ) : (S_Lp M : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun b ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, periodicFourierCoeff h k * fourier k b := by
    have hall : ∀ᵐ b ∂AddCircle.haarAddCircle, ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
        ((fourierCoeff H k • fourierLp (T := 2 * Real.pi) 2 k :
          Lp ℂ 2 AddCircle.haarAddCircle) : AddCircle (2 * Real.pi) → ℂ) b =
          periodicFourierCoeff h k * fourier k b :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ by
        filter_upwards [Lp.coeFn_smul (fourierCoeff H k) (fourierLp 2 k),
          coeFn_fourierLp (T := 2 * Real.pi) 2 k] with b hb1 hb2
        rw [hb1, Pi.smul_apply, smul_eq_mul, hb2, hcoeff k]
    filter_upwards [coeFn_finset_sum_Lp _ _, hall] with b hb1 hb2
    rw [hb1]; exact Finset.sum_congr rfl fun k hk ↦ hb2 k hk
  have hbound (M : ℕ) :
      ∫ y in (0 : ℝ)..(2 * Real.pi),
          ‖h y - symmFourierPartialSum (periodicFourierCoeff h) M y‖ ≤
        (2 * Real.pi) * ‖H - S_Lp M‖ := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have heq_on : Set.EqOn
        (fun y : ℝ ↦ ‖h y - symmFourierPartialSum (periodicFourierCoeff h) M y‖)
        (fun y : ℝ ↦ ‖hLift (y : AddCircle (2 * Real.pi)) -
          ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
            periodicFourierCoeff h k * fourier k (y : AddCircle (2 * Real.pi))‖)
        (Set.Ioc 0 (2 * Real.pi)) := fun y hy ↦ by
      dsimp only [hLift]
      rw [← AddCircle.liftIoc_coe_apply (p := 2 * Real.pi) (a := 0) (f := h)
        (by simpa [zero_add] using hy), symmFourierPartialSum_apply]
      simp_rw [fourier_two_pi_apply]
    rw [setIntegral_congr_fun measurableSet_Ioc heq_on]
    have hpre := AddCircle.integral_preimage (2 * Real.pi) 0
      (fun b : AddCircle (2 * Real.pi) ↦ ‖hLift b - ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        periodicFourierCoeff h k * fourier k b‖)
    rw [zero_add] at hpre
    rw [hpre, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    let F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) := H - S_Lp M
    have hae_sub : (fun b : AddCircle (2 * Real.pi) ↦
        ‖hLift b - ∑ k ∈ Finset.Icc (-(M : ℤ)) M, periodicFourierCoeff h k * fourier k b‖)
        =ᵐ[AddCircle.haarAddCircle] fun b ↦ ‖(F : AddCircle (2 * Real.pi) → ℂ) b‖ := by
      filter_upwards [hL2.coeFn_toLp, hS_ae M, Lp.coeFn_sub H (S_Lp M)] with b hb1 hb2 hb3
      dsimp only [F]; rw [hb3, Pi.sub_apply, ← hb1, ← hb2]
    rw [integral_congr_ae hae_sub,
      integral_norm_eq_lintegral_eNorm (Lp.memLp F).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.memLp F).aestronglyMeasurable, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp F).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  exact squeeze_zero
    (fun M ↦ intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _)
    hbound (by simpa using hL2_conv.const_mul (2 * Real.pi))

private lemma integral_periodic_nat_mul {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * Real.pi))
    (hint : ∀ a b : ℝ, IntervalIntegrable φ volume a b) (a : ℝ) (n : ℕ) :
    ∫ y in a..(a + (n : ℝ) * (2 * Real.pi)), φ y =
      (n : ℝ) * ∫ y in (0 : ℝ)..(2 * Real.pi), φ y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        ← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _), ih,
        show ∫ y in (a + (n : ℝ) * (2 * Real.pi))..
          (a + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi), φ y =
          ∫ y in (0 : ℝ)..(2 * Real.pi), φ y by
          simpa [zero_add] using hper.intervalIntegral_add_eq (a + (n : ℝ) * (2 * Real.pi)) 0]
      ring

private lemma tendsto_iteratedAntideriv_symmFourierPartialSum {h : ℝ → ℂ}
    (hper : Function.Periodic h (2 * Real.pi))
    (hbv : BoundedVariationOn h (Set.Icc 0 (2 * Real.pi))) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Tendsto (fun M : ℕ ↦ iteratedAntideriv m (symmFourierPartialSum (periodicFourierCoeff h) M) x)
      atTop (𝓝 (iteratedAntideriv m h x)) := by
  have hint_h : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b ↦
    (AddCircle.boundedVariationOn_Icc_of_periodic Real.two_pi_pos hper hbv
      (min a b) (max a b)).intervalIntegrable subset_rfl
  let S : ℕ → ℝ → ℂ := fun M ↦ symmFourierPartialSum (periodicFourierCoeff h) M
  have hint_S (M : ℕ) : ∀ a b : ℝ, IntervalIntegrable (S M) volume a b := by
    have hcont : Continuous (S M) := by
      rw [show S M = fun y : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          periodicFourierCoeff h k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) from
        funext (symmFourierPartialSum_apply _ M)]
      exact continuous_finset_sum' _ _ fun k _ ↦ by fun_prop
    exact fun a b ↦ hcont.intervalIntegrable a b
  have hS_per (M : ℕ) : Function.Periodic (S M) (2 * Real.pi) := fun y ↦ by
    simp only [S, symmFourierPartialSum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Complex.I * (k : ℂ) * ((y + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (k : ℂ) * (y : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let K : ℕ := Nat.ceil (|x| / (2 * Real.pi)) + 1
  let a : ℝ := -(K : ℝ) * (2 * Real.pi)
  let b : ℝ := (K : ℝ) * (2 * Real.pi)
  have hx_abs : |x| ≤ b := (div_le_iff₀ Real.two_pi_pos).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hab : a ≤ b := by dsimp [a, b]; linarith [abs_nonneg x]
  have ha0 : a ≤ 0 := by dsimp [a]; linarith [abs_nonneg x, hx_abs]
  have h0b : 0 ≤ b := le_trans (abs_nonneg x) hx_abs
  have hxIcc : x ∈ Set.Icc a b := ⟨by linarith [neg_le_abs x, hx_abs], (le_abs_self x).trans hx_abs⟩
  let δ₀ : ℕ → ℝ := fun M ↦ ∫ y in a..b, ‖h y - S M y‖
  have hδ₀_eq (M : ℕ) :
      δ₀ M = ((2 * K : ℕ) : ℝ) * ∫ y in (0 : ℝ)..(2 * Real.pi), ‖h y - S M y‖ := by
    have hb_eq : b = a + ((2 * K : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [a, b]; push_cast; ring
    dsimp only [δ₀]; rw [hb_eq]
    exact integral_periodic_nat_mul (fun y ↦ by rw [hper y, hS_per M y])
      (fun u v ↦ ((hint_h u v).sub (hint_S M u v)).norm) a (2 * K)
  have hδ₀_tend : Tendsto δ₀ atTop (𝓝 0) := by
    have h0 := (tendsto_integral_norm_sub_symmFourierPartialSum hbv).const_mul ((2 * K : ℕ) : ℝ)
    rw [mul_zero] at h0
    exact h0.congr fun M ↦ (hδ₀_eq M).symm
  have hstep : ∀ k M : ℕ, ∀ y ∈ Set.Icc a b,
      ‖iteratedAntideriv (k + 1) h y - iteratedAntideriv (k + 1) (S M) y‖ ≤ (b - a) ^ k * δ₀ M := by
    intro k
    induction k with
    | zero =>
        intro M y hy
        rw [pow_zero, one_mul, ← iteratedAntideriv_sub hint_h (hint_S M), iteratedAntideriv_succ,
          show iteratedAntideriv 0 (fun z ↦ h z - S M z) = fun z ↦ h z - S M z from
            funext (iteratedAntideriv_zero _)]
        have hsub : Set.uIoc 0 y ⊆ Set.uIoc a b := by
          rw [Set.uIoc_of_le hab, Set.uIoc_eq_union]
          exact Set.union_subset (fun z hz ↦ ⟨ha0.trans_lt hz.1, hz.2.trans hy.2⟩)
            (fun z hz ↦ ⟨hy.1.trans_lt hz.1, hz.2.trans h0b⟩)
        calc
          ‖∫ z in (0 : ℝ)..y, (h z - S M z)‖ ≤ |∫ z in (0 : ℝ)..y, ‖h z - S M z‖| :=
            intervalIntegral.norm_integral_le_abs_integral_norm
          _ ≤ |∫ z in a..b, ‖h z - S M z‖| := intervalIntegral.abs_integral_mono_interval hsub
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (((hint_h a b).sub (hint_S M a b)).norm)
          _ = δ₀ M := abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
    | succ k ih =>
        intro M y hy
        rw [← iteratedAntideriv_sub hint_h (hint_S M), iteratedAntideriv_succ]
        have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
          (f := iteratedAntideriv (k + 1) (fun t ↦ h t - S M t)) (C := (b - a) ^ k * δ₀ M)
          fun z hz ↦ by
            rw [iteratedAntideriv_sub hint_h (hint_S M) (k + 1) z]
            rcases (Set.uIcc_eq_union (a := (0 : ℝ)) (b := y) ▸
              Set.uIoc_subset_uIcc hz) with hz1 | hz2
            · exact ih M z ⟨ha0.trans hz1.1, hz1.2.trans hy.2⟩
            · exact ih M z ⟨hy.1.trans hz2.1, hz2.2.trans h0b⟩
        have hy_len : |y - 0| ≤ b - a := by
          rw [sub_zero, abs_le]; constructor <;> linarith [hy.1, hy.2]
        have hnonneg : 0 ≤ (b - a) ^ k * δ₀ M := mul_nonneg (pow_nonneg (sub_nonneg.mpr hab) k)
          (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
        calc
          ‖∫ z in (0 : ℝ)..y, iteratedAntideriv (k + 1) (fun t ↦ h t - S M t) z‖
            ≤ ((b - a) ^ k * δ₀ M) * |y - 0| := hle_int
          _ ≤ ((b - a) ^ k * δ₀ M) * (b - a) := mul_le_mul_of_nonneg_left hy_len hnonneg
          _ = (b - a) ^ (k + 1) * δ₀ M := by rw [pow_succ]; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun M ↦ by simpa [norm_sub_rev] using hstep k M x hxIcc)
    (by simpa using hδ₀_tend.const_mul ((b - a) ^ k))

private lemma periodicFourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun x ↦ ∑ i ∈ s, f i x) k = ∑ i ∈ s, periodicFourierCoeff (f i) k := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume 0 (2 * Real.pi) := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ)).intervalIntegrable _ _
    | @insert a t ha iht =>
        simp_rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a t)).add
          (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [periodicFourierCoeff_eq_integral]; simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [periodicFourierCoeff_add (hf a (Finset.mem_insert_self a s))
          (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma boundedVariationOn_sub_const_periodic {g : ℝ → ℂ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (s : ℝ) :
    BoundedVariationOn (fun y ↦ g (y - s)) (Set.Icc 0 (2 * Real.pi)) := by
  have hbv_shift := AddCircle.boundedVariationOn_Icc_of_periodic Real.two_pi_pos hper hbv
    (-s) (2 * Real.pi - s)
  have hmaps : Set.MapsTo (fun y : ℝ ↦ y - s) (Set.Icc 0 (2 * Real.pi))
      (Set.Icc (-s) (2 * Real.pi - s)) := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ((eVariationOn.comp_le_of_monotoneOn g (fun y ↦ y - s)
    (fun _ _ _ _ h ↦ sub_le_sub_right h s) hmaps).trans_lt hbv_shift.lt_top).ne

/-- **Repaired bidirectional monomial velocity identity (`\label{thm-ge-eq}` II-part)**: for all
$N \ge 2$, $p \in \mathbb{Z}$, $q > 0$, $2\pi$-periodic bounded-variation $g$, and all
$x \in \mathbb{R}$, `monomialII N g (π * p / q) x` equals the shifted `iteratedAntideriv N g`
combination with degree-$(N - 1)$ Taylor corrections plus $\sum_{j < N} C_j x^j$. -/
theorem monomialII_rational_eq_repaired {N : ℕ} (hN : 2 ≤ N) (p : ℤ) {q : ℕ} (hq : 0 < q)
    {g : ℝ → ℂ} (hper : Function.Periodic g (2 * Real.pi))
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    monomialII N g (Real.pi * (p : ℝ) / (q : ℝ)) x =
      Complex.I ^ N *
          ∑ j ∈ Finset.range (2 * q),
            sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) p q j *
              (iteratedAntideriv N g (x - Real.pi * (j : ℝ) / (q : ℝ)) -
                ∑ r ∈ Finset.range N,
                  iteratedAntideriv (N - r) g (-(Real.pi * (j : ℝ) / (q : ℝ))) *
                    (x : ℂ) ^ r / (r.factorial : ℂ)) +
        ∑ j ∈ Finset.range N,
          monomialPartialC N g (Real.pi * (p : ℝ) / (q : ℝ)) j * (x : ℂ) ^ j := by
  let t := Real.pi * (p : ℝ) / (q : ℝ)
  let b : ℕ → ℂ := sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) p q
  let h : ℝ → ℂ := fun y ↦ ∑ j ∈ Finset.range (2 * q), b j * g (y - Real.pi * (j : ℝ) / (q : ℝ))
  have hper_h : Function.Periodic h (2 * Real.pi) := fun y ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [show y + 2 * Real.pi - Real.pi * (j : ℝ) / (q : ℝ) =
      (y - Real.pi * (j : ℝ) / (q : ℝ)) + 2 * Real.pi by ring, hper]
  have hbv_j (j : ℕ) : BoundedVariationOn (fun y ↦ b j * g (y - Real.pi * (j : ℝ) / (q : ℝ)))
      (Set.Icc 0 (2 * Real.pi)) :=
    (LipschitzWith.of_dist_le_mul (K := ‖b j‖₊) fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, coe_nnNorm]).comp_boundedVariationOn
      (boundedVariationOn_sub_const_periodic hper hbv _)
  have hbv_h : BoundedVariationOn h (Set.Icc 0 (2 * Real.pi)) := by
    have hsum : ∀ s : Finset ℕ, BoundedVariationOn
        (fun y ↦ ∑ j ∈ s, b j * g (y - Real.pi * (j : ℝ) / (q : ℝ)))
        (Set.Icc 0 (2 * Real.pi)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]; rw [BoundedVariationOn,
            eVariationOn.constant_on fun _ ⟨_, _, hy⟩ _ ⟨_, _, hz⟩ ↦ hy ▸ hz ▸ rfl]
          exact ENNReal.zero_ne_top
      | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hbv_j a).add ih
    exact hsum (Finset.range (2 * q))
  have hcoeff_h (k : ℤ) : periodicFourierCoeff h k =
      periodicFourierCoeff g k * sinMultiplier ((Polynomial.X : Polynomial ℝ) ^ N) p q k := by
    rw [periodicFourierCoeff_finset_sum _ _ fun j _ ↦
      (hbv_j j).intervalIntegrable (by rw [Set.uIcc_of_le Real.two_pi_pos.le])]
    have hterm (j : ℕ) :
        periodicFourierCoeff (fun y ↦ b j * g (y - Real.pi * (j : ℝ) / (q : ℝ))) k =
          periodicFourierCoeff g k *
            (b j * Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ))) := by
      rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_sub_const hper]; push_cast
      rw [show -Complex.I * (k : ℂ) * ((Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) =
        -Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ) by ring]
      ring
    simp_rw [hterm, ← Finset.mul_sum, b, sinRevivalCoeff_eq_idftCoeff]
    congr 1
    exact sum_idftCoeff_mul_exp hq (sinMultiplier_periodic (isIntegralPolynomial_X_pow N) p hq) k
  have h_lhs : Tendsto (fun M : ℕ ↦
      Complex.I ^ N * iteratedAntideriv N (symmFourierPartialSum (periodicFourierCoeff h) M) x)
      atTop (𝓝 (Complex.I ^ N * iteratedAntideriv N h x)) :=
    (tendsto_iteratedAntideriv_symmFourierPartialSum hper_h hbv_h (by omega : 1 ≤ N) x).const_mul _
  have h_part (M : ℕ) :
      Complex.I ^ N * iteratedAntideriv N (symmFourierPartialSum (periodicFourierCoeff h) M) x =
        (∑ k ∈ Finset.Icc (-(M : ℤ)) M, if k = 0 then (0 : ℂ) else
            periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ N *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
          ∑ j ∈ Finset.range N, ((Complex.I ^ j / (j.factorial : ℂ)) *
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M, if k = 0 then (0 : ℂ) else
              periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) /
                (k : ℂ) ^ (N - j)) * (x : ℂ) ^ j := by
    rw [show symmFourierPartialSum (periodicFourierCoeff h) M = fun y : ℝ ↦
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, periodicFourierCoeff h k *
          Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) from
        funext (symmFourierPartialSum_apply _ M),
      iteratedAntideriv_finset_sum _ _ (fun _ _ u v ↦
        (by fun_prop : Continuous _).intervalIntegrable u v), Finset.mul_sum]
    have hsplit (k : ℤ) :
        Complex.I ^ N * iteratedAntideriv N
            (fun y ↦ periodicFourierCoeff h k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
          (if k = 0 then (0 : ℂ) else periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) /
            (k : ℂ) ^ N * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
          ∑ j ∈ Finset.range N, ((Complex.I ^ j / (j.factorial : ℂ)) *
            (if k = 0 then (0 : ℂ) else periodicFourierCoeff g k *
              (Real.sin ((k : ℝ) ^ N * t) : ℂ) / (k : ℂ) ^ (N - j))) * (x : ℂ) ^ j := by
      rw [iteratedAntideriv_const_mul]
      by_cases hk : k = 0
      · subst hk
        have h0 : periodicFourierCoeff h 0 = 0 := by
          rw [hcoeff_h 0, sinMultiplier_apply]; simp [zero_pow (by omega : N ≠ 0)]
        simp [h0]
      · simp only [hk, ↓reduceIte, hcoeff_h k, sinMultiplier_apply, Polynomial.eval_pow,
          Polynomial.eval_X]
        rw [show (k : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ)) = (k : ℝ) ^ N * t from rfl,
          iteratedAntideriv_exp N hk x, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
        have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        congr 1
        · rw [mul_pow]; field_simp [Complex.I_ne_zero, hkC]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hIN : Complex.I ^ N = Complex.I ^ j * Complex.I ^ (N - j) := by
            rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
          have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          rw [mul_pow, hIN]; field_simp [Complex.I_ne_zero, hkC, hfj]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h_rhs1 : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      if k = 0 then (0 : ℂ) else periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) /
        (k : ℂ) ^ N * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      atTop (𝓝 (monomialII N g t x)) :=
    ((summable_monomialII_term hN hbv t x).hasSum.comp tendsto_Icc_neg_atTop).congr fun _ ↦ rfl
  have h_rhs2 : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range N,
      ((Complex.I ^ j / (j.factorial : ℂ)) * ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        if k = 0 then (0 : ℂ) else periodicFourierCoeff g k * (Real.sin ((k : ℝ) ^ N * t) : ℂ) /
          (k : ℂ) ^ (N - j)) * (x : ℂ) ^ j)
      atTop (𝓝 (∑ j ∈ Finset.range N, monomialPartialC N g t j * (x : ℂ) ^ j)) :=
    tendsto_finset_sum' _ fun j hj ↦ by
      have hinner := ((summable_monomialPartialC_term (Finset.mem_range.mp hj) hbv t).hasSum.comp
        tendsto_Icc_neg_atTop).congr fun _ ↦ rfl
      simpa [monomialPartialC_apply] using
        (hinner.const_mul (Complex.I ^ j / (j.factorial : ℂ))).mul_const ((x : ℂ) ^ j)
  have heq_limit := tendsto_nhds_unique (h_lhs.congr h_part) (h_rhs1.sub h_rhs2)
  have hint_g : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    (AddCircle.boundedVariationOn_Icc_of_periodic Real.two_pi_pos hper hbv
      (min u v) (max u v)).intervalIntegrable subset_rfl
  have h_expand : iteratedAntideriv N h x =
      ∑ j ∈ Finset.range (2 * q), b j *
        (iteratedAntideriv N g (x - Real.pi * (j : ℝ) / (q : ℝ)) -
          ∑ r ∈ Finset.range N, iteratedAntideriv (N - r) g (-(Real.pi * (j : ℝ) / (q : ℝ))) *
            (x : ℂ) ^ r / (r.factorial : ℂ)) := by
    dsimp only [h]
    have hshift_int (j : ℕ) (hj : j ∈ Finset.range (2 * q)) (u v : ℝ) :
        IntervalIntegrable (fun y ↦ b j * g (y - Real.pi * (j : ℝ) / (q : ℝ))) volume u v := by
      have hi := (hint_g (u - Real.pi * (j : ℝ) / (q : ℝ))
        (v - Real.pi * (j : ℝ) / (q : ℝ))).comp_sub_right (Real.pi * (j : ℝ) / (q : ℝ))
      simp only [sub_add_cancel] at hi
      exact hi.const_mul (b j)
    rw [iteratedAntideriv_finset_sum _ _ hshift_int]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [iteratedAntideriv_const_mul, iteratedAntideriv_shift_sub hint_g N]
  rw [← h_expand]; linear_combination -heq_limit

/-- **Repaired Theorem 3.1 (`\label{thm-ge-eq}`, `fkoqy.tex:702-712`)**: at rational times
$t^* = \pi p / q$ ($0 < q$, $N \ge 2$), for $2\pi$-periodic bounded-variation $f, g$ with
$\langle g \rangle = 0$, the full solution series `(3.1)` / `(3.5)` converges (as a symmetric
Fourier sum) to the cosine revival combination of `dirichletMidpoint f` plus the repaired
basepoint-$0$ shifted iterated antiderivative formula for `monomialII`. -/
theorem thm_ge_eq_repaired {N : ℕ} (hN : 2 ≤ N) (p : ℤ) {q : ℕ} (hq : 0 < q)
    {f g : ℝ → ℂ} (hper_f : Function.Periodic f (2 * Real.pi))
    (hbv_f : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi)))
    (hper_g : Function.Periodic g (2 * Real.pi))
    (hbv_g : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi)))
    (hmean_g : periodicMean g = 0) (x : ℝ) :
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k *
            (Real.cos ((k : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) +
          (if k = 0 then periodicMean g * ((Real.pi * (p : ℝ) / (q : ℝ) : ℝ) : ℂ)
          else periodicFourierCoeff g k *
            (Real.sin ((k : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) / (k : ℂ) ^ N))
      x
      ((∑ j ∈ Finset.range (2 * q),
          cosRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) p q j *
            dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))) +
        (Complex.I ^ N *
          ∑ j ∈ Finset.range (2 * q),
            sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) p q j *
              (iteratedAntideriv N g (x - Real.pi * (j : ℝ) / (q : ℝ)) -
                ∑ r ∈ Finset.range N,
                  iteratedAntideriv (N - r) g (-(Real.pi * (j : ℝ) / (q : ℝ))) *
                    (x : ℂ) ^ r / (r.factorial : ℂ))) +
        ∑ j ∈ Finset.range N,
          monomialPartialC N g (Real.pi * (p : ℝ) / (q : ℝ)) j * (x : ℂ) ^ j) := by
  have hI := lemma_revival_representations_cos (isIntegralPolynomial_X_pow N) p hq hper_f hbv_f x
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hI
  have hII : HasSymmFourierSum
      (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
        periodicFourierCoeff g k *
          (Real.sin ((k : ℝ) ^ N * (Real.pi * (p : ℝ) / (q : ℝ))) : ℂ) / (k : ℂ) ^ N)
      x (monomialII N g (Real.pi * (p : ℝ) / (q : ℝ)) x) :=
    HasSum.hasSymmFourierSum (by
      simpa only [monomialII_apply] using
        ((summable_monomialII_term hN hbv_g (Real.pi * (p : ℝ) / (q : ℝ)) x).hasSum.congr_fun
          fun k ↦ by by_cases hk : k = 0 <;> simp [hk]))
  rw [monomialII_rational_eq_repaired hN p hq hper_g hbv_g x] at hII
  simpa [hmean_g, add_assoc] using hI.add hII

/-! ### 3. Disproof of Printed Theorem 3.1 (`\label{thm-ge-eq}`) -/

private lemma periodicFourierCoeff_cexp_int (n k : ℤ) :
    periodicFourierCoeff (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) k =
      if k = n then 1 else 0 := by
  rw [periodicFourierCoeff_eq_integral]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte]
    have h1 : (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) = fun _ ↦ (1 : ℂ) := by
      ext x; rw [← Complex.exp_add, show Complex.I * (k : ℂ) * (x : ℂ) +
        -Complex.I * (k : ℂ) * (x : ℂ) = 0 by ring, Complex.exp_zero]
    rw [h1, intervalIntegral.integral_const, sub_zero, Complex.real_smul, one_div]
    push_cast; field_simp [hpi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    let a : ℂ := Complex.I * ((n - k : ℤ) : ℂ)
    have ha : a ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hkn)))
    have hrew : (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) := by
      ext x; rw [← Complex.exp_add]; congr 1; dsimp [a]; push_cast; ring
    have hexp2 : Complex.exp (a * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show a * ((2 * Real.pi : ℝ) : ℂ) =
        ((n - k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp [a]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (n - k)
    rw [hrew, integral_cexp_const_mul a ha 0 (2 * Real.pi), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hexp2, sub_self, zero_div, mul_zero]

private lemma periodicFourierCoeff_cos_nat_mul (m : ℕ) (k : ℤ) :
    periodicFourierCoeff (fun x : ℝ ↦ (Real.cos ((m : ℝ) * x) : ℂ)) k =
      (1 / 2 : ℂ) * ((if k = (m : ℤ) then 1 else 0) + (if k = -(m : ℤ) then 1 else 0)) := by
  have heq : (fun x : ℝ ↦ (Real.cos ((m : ℝ) * x) : ℂ)) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (Complex.I * ((m : ℤ) : ℂ) * (x : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ)) := by
    ext x
    rw [show Complex.I * ((m : ℤ) : ℂ) * (x : ℂ) = (((m : ℝ) * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) = ((-((m : ℝ) * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [heq, periodicFourierCoeff_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    periodicFourierCoeff_const_mul, periodicFourierCoeff_const_mul,
    periodicFourierCoeff_cexp_int, periodicFourierCoeff_cexp_int, mul_add]

private lemma cos_four_sub_pi_half_mul (x : ℝ) (j : ℕ) :
    Complex.cos (4 * ((x - Real.pi * (j : ℝ) / 2 : ℝ) : ℂ)) = Complex.cos (4 * (x : ℂ)) := by
  rw [show (4 : ℂ) * ((x - Real.pi * (j : ℝ) / 2 : ℝ) : ℂ) =
      ((4 * (x - Real.pi * (j : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
    show (4 : ℂ) * (x : ℂ) = ((4 * x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    show 4 * (x - Real.pi * (j : ℝ) / 2) = 4 * x + ((-j : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_int_mul_two_pi]

private lemma not_exists_printed_weights_Ico :
    ¬ ∃ b : ℕ → ℂ, ∀ x ∈ Set.Ico (3 * Real.pi / 2) (2 * Real.pi),
      (Complex.I ^ 2 * ∑ j ∈ Finset.range 4, b j *
          ((17 / 16 : ℂ) - Complex.cos ((x - Real.pi * (j : ℝ) / 2 : ℝ) : ℂ) -
            (1 / 16 : ℂ) * Complex.cos (4 * ((x - Real.pi * (j : ℝ) / 2 : ℝ) : ℂ)))) +
        (1 : ℂ) = Complex.cos (x : ℂ) := by
  rintro ⟨b, hb⟩
  let S : ℂ := b 0 + b 1 + b 2 + b 3
  let A : ℂ := b 0 - b 2
  let B : ℂ := b 1 - b 3
  let φ : ℝ → ℂ := fun x ↦ (1 - (17 / 16 : ℂ) * S) + (A - 1) * Complex.cos (x : ℂ) +
    B * Complex.sin (x : ℂ) + ((1 / 16 : ℂ) * S) * Complex.cos (4 * (x : ℂ))
  let φ₁ : ℝ → ℂ := fun x ↦ -(A - 1) * Complex.sin (x : ℂ) + B * Complex.cos (x : ℂ) -
    ((1 / 4 : ℂ) * S) * Complex.sin (4 * (x : ℂ))
  let φ₂ : ℝ → ℂ := fun x ↦ -(A - 1) * Complex.cos (x : ℂ) - B * Complex.sin (x : ℂ) -
    S * Complex.cos (4 * (x : ℂ))
  have hφ_zero : ∀ x ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), φ x = 0 := fun x hx ↦ by
    have hbx := hb x ⟨hx.1.le, hx.2⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hbx
    have hc1 : Complex.cos ((x - Real.pi * ((1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) = Complex.sin (x : ℂ) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Nat.cast_one, mul_one,
        Real.cos_sub_pi_div_two]
    have hc2 : Complex.cos ((x - Real.pi * ((2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) =
        -Complex.cos (x : ℂ) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Nat.cast_ofNat,
        show x - Real.pi * 2 / 2 = x - Real.pi by ring, Real.cos_sub_pi]; simp
    have hc3 : Complex.cos ((x - Real.pi * ((3 : ℕ) : ℝ) / 2 : ℝ) : ℂ) =
        -Complex.sin (x : ℂ) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Nat.cast_ofNat,
        show x - Real.pi * 3 / 2 = x - Real.pi - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi]; simp
    simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, hc1, hc2, hc3,
      cos_four_sub_pi_half_mul, Complex.I_sq] at hbx
    dsimp only [φ, S, A, B]; linear_combination hbx
  have h4lin (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (4 : ℂ) * (t : ℂ)) 4 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul 4
  have hd1 (x : ℝ) : HasDerivAt φ (φ₁ x) x :=
    ((((hasDerivAt_const x (1 - (17 / 16 : ℂ) * S)).add
      ((Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal.const_mul (A - 1))).add
      ((Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal.const_mul B)).add
      (((Complex.hasDerivAt_cos (4 * (x : ℂ))).scomp x (h4lin x)).const_mul
        ((1 / 16 : ℂ) * S))).congr_deriv (by dsimp [φ₁]; ring)
  have hd2 (x : ℝ) : HasDerivAt φ₁ (φ₂ x) x :=
    ((((Complex.hasDerivAt_sin (x : ℂ)).comp_ofReal.const_mul (-(A - 1))).add
      ((Complex.hasDerivAt_cos (x : ℂ)).comp_ofReal.const_mul B)).sub
      (((Complex.hasDerivAt_sin (4 * (x : ℂ))).scomp x (h4lin x)).const_mul
        ((1 / 4 : ℂ) * S))).congr_deriv (by dsimp [φ₂]; ring)
  have hφ₁_zero : ∀ x ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), φ₁ x = 0 := fun x hx ↦
    (hd1 x).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds hx) hφ_zero))
  have hφ₂_zero : ∀ x ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), φ₂ x = 0 := fun x hx ↦
    (hd2 x).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds hx) hφ₁_zero))
  have hcomb : ∀ x ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      (1 - (17 / 16 : ℂ) * S) - ((15 / 16 : ℂ) * S) * Complex.cos (4 * (x : ℂ)) = 0 :=
    fun x hx ↦ by
      have h := congr_arg₂ (· + ·) (hφ_zero x hx) (hφ₂_zero x hx)
      dsimp only [φ, φ₂] at h; linear_combination h
  have hx1 := hcomb (13 * Real.pi / 8) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx2 := hcomb (7 * Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos1 : Complex.cos (4 * ((13 * Real.pi / 8 : ℝ) : ℂ)) = 0 := by
    rw [show (4 : ℂ) * ((13 * Real.pi / 8 : ℝ) : ℂ) = ((4 * (13 * Real.pi / 8) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cos,
      show 4 * (13 * Real.pi / 8) = Real.pi / 2 + (3 : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hcos2 : Complex.cos (4 * ((7 * Real.pi / 4 : ℝ) : ℂ)) = -1 := by
    rw [show (4 : ℂ) * ((7 * Real.pi / 4 : ℝ) : ℂ) = ((4 * (7 * Real.pi / 4) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cos,
      show 4 * (7 * Real.pi / 4) = Real.pi + (3 : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hcos1, mul_zero, sub_zero] at hx1; rw [hcos2] at hx2
  have hS : (15 / 16 : ℂ) * S = 0 := by linear_combination hx2 - hx1
  exact one_ne_zero (by linear_combination hx1 + (17 / 15 : ℂ) * hS : (1 : ℂ) = 0)

/-- **Counterexample refuting printed Theorem 3.1 (`\label{thm-ge-eq}`, `fkoqy.tex:706`)**: for
$N = 2, p = 1, q = 2, f = 0, g(x) = \cos x + \cos(4x)$, printed `(3.3)` fails everywhere with the
canonical weights `sinRevivalCoeff`, and admits no weights `b : ℕ → ℂ` on $[3\pi/2, 2\pi)$ for
either `iteratedAntideriv 2` or `periodicBlockAntideriv 2`. -/
theorem thm_ge_eq_counterexample :
    let g : ℝ → ℂ := fun x ↦ ((Real.cos x + Real.cos (4 * x) : ℝ) : ℂ)
    Function.Periodic g (2 * Real.pi) ∧
    BoundedVariationOn g (Set.Icc 0 (2 * Real.pi)) ∧
    periodicMean g = 0 ∧
    (∀ x : ℝ, iteratedAntideriv 2 g x =
      (17 / 16 : ℂ) - Complex.cos (x : ℂ) - (1 / 16 : ℂ) * Complex.cos (4 * (x : ℂ))) ∧
    (∀ x : ℝ, periodicBlockAntideriv 2 g x =
      (17 / 16 : ℂ) - Complex.cos (x : ℂ) - (1 / 16 : ℂ) * Complex.cos (4 * (x : ℂ))) ∧
    (∀ x : ℝ, monomialII 2 g (Real.pi / 2) x = Complex.cos (x : ℂ)) ∧
    monomialPartialC 2 g (Real.pi / 2) 0 = 1 ∧
    monomialPartialC 2 g (Real.pi / 2) 1 = 0 ∧
    (∀ x : ℝ,
      (Complex.I ^ 2 * ∑ j ∈ Finset.range 4,
          sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 j *
            iteratedAntideriv 2 g (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j =
        1 + Complex.cos (x : ℂ)) ∧
    (∀ x : ℝ,
      (Complex.I ^ 2 * ∑ j ∈ Finset.range 4,
          sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 j *
            periodicBlockAntideriv 2 g (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j =
        1 + Complex.cos (x : ℂ)) ∧
    (∀ x : ℝ,
      (Complex.I ^ 2 * ∑ j ∈ Finset.range 4,
          sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 j *
            iteratedAntideriv 2 g (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j ≠
        monomialII 2 g (Real.pi / 2) x) ∧
    (∀ x : ℝ,
      (Complex.I ^ 2 * ∑ j ∈ Finset.range 4,
          sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 j *
            periodicBlockAntideriv 2 g (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j ≠
        monomialII 2 g (Real.pi / 2) x) ∧
    (¬ ∃ b : ℕ → ℂ, ∀ x ∈ Set.Ico (3 * Real.pi / 2) (2 * Real.pi),
      (Complex.I ^ 2 * ∑ j ∈ Finset.range 4,
          b j * iteratedAntideriv 2 g (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j =
        monomialII 2 g (Real.pi / 2) x) ∧
    (¬ ∃ b : ℕ → ℂ, ∀ x ∈ Set.Ico (3 * Real.pi / 2) (2 * Real.pi),
      (Complex.I ^ 2 * ∑ j ∈ Finset.range 4,
          b j * periodicBlockAntideriv 2 g (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j =
        monomialII 2 g (Real.pi / 2) x) := by
  dsimp only
  let g : ℝ → ℂ := fun x ↦ ((Real.cos x + Real.cos (4 * x) : ℝ) : ℂ)
  have hper_g : Function.Periodic g (2 * Real.pi) := fun x ↦ by
    simp only [g, Real.cos_add_two_pi]
    rw [show 4 * (x + 2 * Real.pi) = 4 * x + (4 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hbv_g : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi)) := by
    let gr : ℝ → ℝ := fun x ↦ Real.cos x + Real.cos (4 * x)
    have hdrv (x : ℝ) : HasDerivAt gr (-Real.sin x - 4 * Real.sin (4 * x)) x :=
      ((Real.hasDerivAt_cos x).add ((Real.hasDerivAt_cos (4 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul 4))).congr_deriv (by ring)
    have hlip : LipschitzWith 5 gr :=
      lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hdrv x).differentiableAt) fun x ↦ by
        rw [(hdrv x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
        have h1 := Real.abs_sin_le_one x; have h4 := Real.abs_sin_le_one (4 * x)
        calc
          |-Real.sin x - 4 * Real.sin (4 * x)| ≤ |-Real.sin x| + |4 * Real.sin (4 * x)| :=
            abs_sub _ _
          _ ≤ ((5 : NNReal) : ℝ) := by rw [abs_neg, abs_mul]; norm_num; linarith
    have hbv_id : BoundedVariationOn id (Set.Icc 0 (2 * Real.pi)) := by
      rw [BoundedVariationOn, eVariationOn_id_Icc]; exact ENNReal.ofReal_ne_top
    exact (Complex.isometry_ofReal.lipschitzWith.comp hlip).comp_boundedVariationOn hbv_id
  have hcoeff_g (k : ℤ) : periodicFourierCoeff g k = (1 / 2 : ℂ) *
      ((if k = 1 then 1 else 0) + (if k = -1 then 1 else 0) +
        (if k = 4 then 1 else 0) + (if k = -4 then 1 else 0)) := by
    have hg_split : g = fun x ↦ (Real.cos ((1 : ℕ) * x) : ℂ) + (Real.cos ((4 : ℕ) * x) : ℂ) :=
      funext fun x ↦ by simp [g]
    rw [hg_split, periodicFourierCoeff_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      periodicFourierCoeff_cos_nat_mul 1 k, periodicFourierCoeff_cos_nat_mul 4 k]
    push_cast; ring
  have hmean_g : periodicMean g = 0 := by
    rw [← periodicFourierCoeff_zero_eq_periodicMean, hcoeff_g 0]; norm_num
  let G₁ : ℝ → ℂ := fun x ↦ Complex.sin (x : ℂ) + (1 / 4 : ℂ) * Complex.sin (4 * (x : ℂ))
  let G₂ : ℝ → ℂ :=
    fun x ↦ (17 / 16 : ℂ) - Complex.cos (x : ℂ) - (1 / 16 : ℂ) * Complex.cos (4 * (x : ℂ))
  have h4lin (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (4 : ℂ) * (t : ℂ)) 4 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul 4
  have hG₁_deriv (y : ℝ) : HasDerivAt G₁ (g y) y := by
    refine (((Complex.hasDerivAt_sin (y : ℂ)).comp_ofReal).add
      (((Complex.hasDerivAt_sin (4 * (y : ℂ))).scomp y (h4lin y)).const_mul
        (1 / 4 : ℂ))).congr_deriv ?_
    simp only [g, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_cos]; push_cast; ring
  have hG₂_deriv (y : ℝ) : HasDerivAt G₂ (G₁ y) y := by
    refine (((hasDerivAt_const y (17 / 16 : ℂ)).sub
      ((Complex.hasDerivAt_cos (y : ℂ)).comp_ofReal)).sub
      (((Complex.hasDerivAt_cos (4 * (y : ℂ))).scomp y (h4lin y)).const_mul
        (1 / 16 : ℂ))).congr_deriv ?_
    dsimp only [G₁]; simp only [smul_eq_mul]; ring
  have hG₁_int_pi (m : ℤ) : G₁ ((m : ℝ) * (2 * Real.pi)) = 0 := by
    dsimp only [G₁]
    rw [show (4 : ℂ) * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        ((4 * ((m : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      show (m : ℝ) * (2 * Real.pi) = 0 + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi,
      show 4 * (0 + (m : ℝ) * (2 * Real.pi)) = 0 + ((4 * m : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_int_mul_two_pi]; simp
  have hG₂_int_pi (m : ℤ) : G₂ ((m : ℝ) * (2 * Real.pi)) = 0 := by
    dsimp only [G₂]
    rw [show (4 : ℂ) * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        ((4 * ((m : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      show (m : ℝ) * (2 * Real.pi) = 0 + (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi,
      show 4 * (0 + (m : ℝ) * (2 * Real.pi)) = 0 + ((4 * m : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi]; simp; norm_num
  have hG₁_eq (m : ℤ) (y : ℝ) : ∫ z in ((m : ℝ) * (2 * Real.pi))..y, g z = G₁ y := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hG₁_deriv z)
      ((by fun_prop : Continuous g).intervalIntegrable _ _), hG₁_int_pi, sub_zero]
  have hG₂_eq (m : ℤ) (x : ℝ) : ∫ y in ((m : ℝ) * (2 * Real.pi))..x, G₁ y = G₂ x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hG₂_deriv y)
      ((by fun_prop : Continuous G₁).intervalIntegrable _ _), hG₂_int_pi, sub_zero]
  have hit1 (y : ℝ) : iteratedAntideriv 1 g y = G₁ y := by
    rw [iteratedAntideriv_succ]; simp_rw [iteratedAntideriv_zero]; simpa using hG₁_eq 0 y
  have hit2 (x : ℝ) : iteratedAntideriv 2 g x = G₂ x := by
    rw [iteratedAntideriv_succ, intervalIntegral.integral_congr fun y _ ↦ hit1 y]
    simpa using hG₂_eq 0 x
  have hpb1 (y : ℝ) : periodicBlockAntideriv 1 g y = G₁ y := by
    rw [periodicBlockAntideriv_succ]; simp_rw [periodicBlockAntideriv_zero]
    simpa [mul_comm] using hG₁_eq ⌊y / (2 * Real.pi)⌋ y
  have hpb2 (x : ℝ) : periodicBlockAntideriv 2 g x = G₂ x := by
    rw [periodicBlockAntideriv_succ, intervalIntegral.integral_congr fun y _ ↦ hpb1 y]
    simpa [mul_comm] using hG₂_eq ⌊x / (2 * Real.pi)⌋ x
  have hsin8 : Real.sin ((4 : ℝ) ^ 2 * (Real.pi / 2)) = 0 := by
    rw [show (4 : ℝ) ^ 2 * (Real.pi / 2) = (8 : ℕ) * Real.pi by ring, Real.sin_nat_mul_pi]
  have hsin8' : Real.sin ((-4 : ℝ) ^ 2 * (Real.pi / 2)) = 0 := by
    rw [show (-4 : ℝ) ^ 2 * (Real.pi / 2) = (8 : ℕ) * Real.pi by ring, Real.sin_nat_mul_pi]
  have hsum4 (F : ℤ → ℂ) (hF : ∀ k : ℤ, k = 0 ∨ periodicFourierCoeff g k = 0 → F k = 0) :
      (∑' k : ℤ, F k) = F (-4) + F (-1) + F 1 + F 4 := by
    rw [tsum_eq_sum (s := ({-4, -1, 1, 4} : Finset ℤ)) fun k hk ↦ hF k (Or.inr (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hcoeff_g k]; simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]))]
    simp only [Finset.sum_insert (by decide : (-4 : ℤ) ∉ ({-1, 1, 4} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1, 4} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({4} : Finset ℤ)), Finset.sum_singleton]
    ring
  have hII (x : ℝ) : monomialII 2 g (Real.pi / 2) x = Complex.cos (x : ℂ) := by
    rw [monomialII_apply, hsum4 _ fun k hk ↦ by
      rcases hk with rfl | h0
      · simp
      · split_ifs <;> simp [h0]]
    simp only [hcoeff_g, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, Int.cast_one, hsin8, hsin8']
    norm_num
    rw [show -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  have hC0 : monomialPartialC 2 g (Real.pi / 2) 0 = 1 := by
    rw [monomialPartialC_apply, hsum4 _ fun k hk ↦ by
      rcases hk with rfl | h0
      · simp
      · split_ifs <;> simp [h0]]
    simp [hcoeff_g, hsin8]; norm_num
  have hC1 : monomialPartialC 2 g (Real.pi / 2) 1 = 0 := by
    rw [monomialPartialC_apply, hsum4 _ fun k hk ↦ by
      rcases hk with rfl | h0
      · simp
      · split_ifs <;> simp [h0]]
    simp [hcoeff_g, hsin8]; norm_num
  have hb_vals :
      sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 0 = (1 / 2 : ℂ) ∧
      sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 1 = 0 ∧
      sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 2 = (-1 / 2 : ℂ) ∧
      sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 3 = 0 := by
    have hpow (m : ℕ) : Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2) = Complex.I ^ m := by
      rw [show Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2 =
        (m : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_assoc,
        Complex.exp_nat_mul, Complex.exp_mul_I]; simp
    have hform (j : ℕ) : sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 j =
        (4 : ℂ)⁻¹ * (Complex.I ^ j + Complex.I ^ (3 * j)) := by
      rw [sinRevivalCoeff_apply, show 2 * 2 = 4 from rfl]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.eval_pow, Polynomial.eval_X, Int.cast_one, mul_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      have hs2 : Real.sin ((2 : ℝ) ^ 2 * (Real.pi / 2)) = 0 := by
        rw [show (2 : ℝ) ^ 2 * (Real.pi / 2) = (2 : ℕ) * Real.pi by ring, Real.sin_nat_mul_pi]
      have hs3 : Real.sin ((3 : ℝ) ^ 2 * (Real.pi / 2)) = 1 := by
        rw [show (3 : ℝ) ^ 2 * (Real.pi / 2) = Real.pi / 2 + (2 : ℤ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
      rw [show (0 : ℝ) ^ 2 * (Real.pi / 2) = 0 by norm_num, Real.sin_zero,
        show (1 : ℝ) ^ 2 * (Real.pi / 2) = Real.pi / 2 by norm_num, Real.sin_pi_div_two, hs2, hs3]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero, Complex.ofReal_one, one_mul]
      rw [show Complex.I * (Real.pi : ℂ) * (j : ℂ) * 3 / 2 =
        Complex.I * (Real.pi : ℂ) * ((3 * j : ℕ) : ℂ) / 2 by push_cast; ring, hpow j, hpow (3 * j)]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hform] <;> norm_num [pow_succ, Complex.I_sq]
  have hcanon (x : ℝ) :
      (Complex.I ^ 2 * ∑ j ∈ Finset.range 4,
          sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ 2) 1 2 j *
            G₂ (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j =
        1 + Complex.cos (x : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hb_vals.1, hb_vals.2.1, hb_vals.2.2.1, hb_vals.2.2.2, hC0, hC1]
    have hc2 : Complex.cos ((x - Real.pi * ((2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) =
        -Complex.cos (x : ℂ) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Nat.cast_ofNat,
        show x - Real.pi * 2 / 2 = x - Real.pi by ring, Real.cos_sub_pi]; simp
    dsimp only [G₂]
    simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, hc2, cos_four_sub_pi_half_mul,
      Complex.I_sq]
    ring
  have hpoly (x : ℝ) :
      ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j = 1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hC0, hC1]
    simp
  dsimp only [g] at hit2 hpb2 hII hC0 hC1 hcanon hpoly
  refine ⟨hper_g, hbv_g, hmean_g, hit2, hpb2, hII, hC0, hC1,
    fun x ↦ by simpa only [hit2] using hcanon x,
    fun x ↦ by simpa only [hpb2] using hcanon x,
    fun x h ↦ by simp only [hit2, hcanon, hII] at h; exact one_ne_zero (by linear_combination h),
    fun x h ↦ by simp only [hpb2, hcanon, hII] at h; exact one_ne_zero (by linear_combination h),
    fun ⟨b, hb⟩ ↦ not_exists_printed_weights_Ico ⟨b, fun x hx ↦ by
      have h := hb x hx; simpa only [hit2, hpoly, hII] using h⟩,
    fun ⟨b, hb⟩ ↦ not_exists_printed_weights_Ico ⟨b, fun x hx ↦ by
      have h := hb x hx; simpa only [hpb2, hpoly, hII] using h⟩⟩

end

end Papers.arxiv_2309_14890
