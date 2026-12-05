module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Chico Vazquez, Andrew J. Horning,
   "The limiting distribution of a random variable transformed by Chebyshev Polynomials",
   arXiv:2310.17039, https://arxiv.org/abs/2310.17039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17039.Convergence

import PaperLib.Probability.Distributions.Scheffe
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Counterexamples and Non-Vacuity Witnesses

This module formalizes concrete counterexamples demonstrating the necessity of the boundary and
non-degeneracy hypotheses added to repair minor omissions in Javier Chico Vázquez and Andrew J.
Horning, *The limiting distribution of a random variable transformed by Chebyshev Polynomials*
(`arXiv:2310.17039`), together with concrete intended-domain probability distributions
satisfying all joint hypotheses of the main theorems.

## Main declarations

- `Papers.«arxiv-2310.17039».erratum_deg_zero_degenerate`: for $k = 0$, $T_0(X) = 1$ a.s. (law
  `Measure.dirac 1`), whereas `chebyshevTransformedPDFReal fX 0 = 0` (`\label{lemma}` requires
  $k \ge 1$).
- `Papers.«arxiv-2310.17039».erratum_sum_cos_degenerate_at_zero`: at $x = 0$, $\sum_{j=1}^1
  \cos(j x) = 1 \neq 0$, whereas the unguarded quotient in Eq. `\label{eq:sum_sines}` has
  vanishing denominator $\sin(0 / 2) = 0$.
- `Papers.«arxiv-2310.17039».erratum_modeSum_resonance_denominator`: for $l = 3, m = 2$ (where
  $2m = l + 1$), $\sin(\pi (l + 1) / (2m)) = 0$ in the unguarded four-sine formula of Section 5
  (lines 213–216).
- `Papers.«arxiv-2310.17039».uniformIccPDFReal` and
  `Papers.«arxiv-2310.17039».uniformIcc_satisfies_main_hypotheses`: non-vacuity witness on
  $[-1, 1]$ with $f_X(x) = \frac{1}{2} \mathbf{1}_{[-1, 1]}(x)$ ($\mu_0 = \frac{1}{2}$,
  $\mu_l = 0$ for $l \ge 1$).
- `Papers.«arxiv-2310.17039».linearIccPDFReal` and
  `Papers.«arxiv-2310.17039».linearIcc_satisfies_main_hypotheses`: non-symmetric non-vacuity
  witness on $[-1, 1]$ with $f_X(x) = \frac{1 + x}{2} \mathbf{1}_{[-1, 1]}(x)$
  ($\mu_0 = \frac{1}{2}$, $\mu_1 = \frac{1}{2}$, $\mu_l = 0$ for $l \ge 2$).

## Source correspondence

- `main.tex`, Eq. `\label{eq:sum_sines}` (line 77), Lemma
  `\label{lemma}` (lines 101–120), and Section 5 (lines 213–216); see also
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2310_17039

open MeasureTheory ProbabilityTheory Polynomial.Chebyshev Real Set Filter
open scoped ENNReal Topology

public section

/-- **Erratum 1 counterexample (`k = 0` in Lemma `\label{lemma}`, lines 101–120)**:
For $k = 0$, $T_0(X) = 1$ identically, so the pushforward law is `Measure.dirac 1`, whereas the
formula `chebyshevTransformedPDFReal fX 0` vanishes everywhere and induces the zero measure. -/
theorem erratum_deg_zero_degenerate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ℝ) (fX : ℝ → ℝ) :
    P.map (fun ω ↦ (T ℝ (0 : ℕ)).eval (X ω)) = Measure.dirac 1 ∧
      volume.withDensity (chebyshevTransformedPDF fX 0) = 0 := by
  refine ⟨?_, ?_⟩
  · have hT0 : ∀ ω : Ω, (T ℝ (0 : ℕ)).eval (X ω) = 1 := fun _ ↦ by simp
    simp_rw [hT0]
    rw [Measure.map_const, measure_univ, one_smul]
  · ext s hs
    rw [withDensity_apply _ hs, FunLike.coe_zero, Pi.zero_apply]
    exact setLIntegral_ofReal_zero_of_forall hs fun x _ ↦ by
      simp [chebyshevTransformedPDFReal_def, chebyshevSum_def]

/-- **Erratum 2 counterexample (unguarded denominator in Eq. `\label{eq:sum_sines}`, line 77)**:
At $x = 0$, the finite sum $\sum_{j=1}^1 \cos(j \cdot 0)$ equals $1$, whereas the unguarded
quotient $\frac{\sin(1 \cdot 0 / 2)\cos(2 \cdot 0 / 2)}{\sin(0 / 2)}$ has zero denominator. -/
theorem erratum_sum_cos_degenerate_at_zero :
    (∑ j ∈ Finset.Icc (1 : ℕ) 1, Real.cos ((j : ℝ) * 0)) = 1 ∧
      Real.sin ((1 : ℝ) * 0 / 2) * Real.cos (((1 : ℝ) + 1) * 0 / 2) /
        Real.sin (0 / 2) = 0 := by
  simp

/-- **Erratum 3 counterexample (resonant denominator `2 * m = l + 1` in Section 5, lines 213–216)**:
For $l = 3$ and $m = 2$, $2m = l + 1 = 4$, so $\sin(\pi (l + 1) / (2m)) = \sin(\pi) = 0$ and the
four-sine denominator vanishes, while `chebyshevModeSum 2 3 z = 0`. -/
theorem erratum_modeSum_resonance_denominator (z : ℝ) :
    Real.sin (Real.pi / (2 * (2 : ℝ)) * ((3 : ℝ) + 1)) = 0 ∧
      chebyshevModeSum 2 3 z = 0 := by
  refine ⟨?_, chebyshevModeSum_odd (by norm_num) (by decide : Odd 3) z⟩
  have harg : Real.pi / (2 * (2 : ℝ)) * ((3 : ℝ) + 1) = Real.pi := by ring
  rw [harg, Real.sin_pi]

/-- Uniform probability density on `[-1, 1]`: `f_X(x) = (1 / 2) 1_{[-1, 1]}(x)`. -/
@[expose] noncomputable def uniformIccPDFReal (x : ℝ) : ℝ :=
  if x ∈ Icc (-1 : ℝ) 1 then 1 / 2 else 0

/-- Joint satisfiability witness: `uniformIccPDFReal` satisfies every hypothesis of the main
theorems (`hasLaw_chebyshevT_of_hasLaw_withDensity`, `tendsto_chebyshevSum`,
`tendstoInDistribution_chebyshevT`, and `asymptotic_chebyshevSumEven`) with `μ 0 = 1 / 2` and
`μ (l + 1) = 0`. -/
theorem uniformIcc_satisfies_main_hypotheses :
    let μ : ℕ → ℝ := fun l ↦ if l = 0 then 1 / 2 else 0
    Measurable uniformIccPDFReal ∧
      (∀ x : ℝ, 0 ≤ uniformIccPDFReal x) ∧
      (∀ x ∉ Icc (-1 : ℝ) 1, uniformIccPDFReal x = 0) ∧
      (∫ x, uniformIccPDFReal x = 1) ∧
      Summable μ ∧
      Summable (fun l : ℕ ↦ (l : ℝ) ^ 2 * ‖μ l‖) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, uniformIccPDFReal x = ∑' l : ℕ, μ l * (T ℝ l).eval x) ∧
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (uniformIccPDFReal x)) := by
  intro μ
  have hmeas : Measurable uniformIccPDFReal :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hnn : ∀ x : ℝ, 0 ≤ uniformIccPDFReal x := by
    intro x; dsimp [uniformIccPDFReal]; split_ifs <;> norm_num
  have hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, uniformIccPDFReal x = 0 := by
    intro x hx; dsimp [uniformIccPDFReal]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hint_full : ∫ x, uniformIccPDFReal x = 1 := by
    have hrew : uniformIccPDFReal = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext x; simp [uniformIccPDFReal, Set.indicator]
    rw [hrew, integral_indicator measurableSet_Icc, setIntegral_const,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hint_integrable : Integrable uniformIccPDFReal volume := by
    have hrew : uniformIccPDFReal = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext x; simp [uniformIccPDFReal, Set.indicator]
    rw [hrew]
    exact (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc
  have hsum : Summable μ := by
    refine summable_of_ne_finset_zero (s := {0}) fun l hl ↦ ?_
    simp only [Finset.mem_singleton] at hl
    dsimp [μ]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hl
  have hsum_sq : Summable (fun l : ℕ ↦ (l : ℝ) ^ 2 * ‖μ l‖) := by
    refine summable_of_ne_finset_zero (s := {0}) fun l hl ↦ ?_
    simp only [Finset.mem_singleton] at hl
    dsimp [μ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl), abs_zero, mul_zero]
  have hseries : ∀ x ∈ Icc (-1 : ℝ) 1, uniformIccPDFReal x = ∑' l : ℕ, μ l * (T ℝ l).eval x := by
    intro x hx
    rw [tsum_eq_single 0]
    · dsimp [uniformIccPDFReal, μ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      simp
    · intro l hl
      dsimp [μ]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl), zero_mul]
  exact ⟨hmeas, hnn, hsupp, hint_full, hsum, hsum_sq, hseries,
    isProbabilityMeasure_withDensity_ofReal hint_integrable
      (Filter.Eventually.of_forall hnn) hint_full⟩

/-- Non-symmetric linear probability density on `[-1, 1]`:
`f_X(x) = ((1 + x) / 2) 1_{[-1, 1]}(x) = (1 / 2) T_0(x) + (1 / 2) T_1(x)`. -/
@[expose] noncomputable def linearIccPDFReal (x : ℝ) : ℝ :=
  if x ∈ Icc (-1 : ℝ) 1 then (1 + x) / 2 else 0

/-- Joint satisfiability witness: `linearIccPDFReal` satisfies every hypothesis of the main
theorems with nontrivial mode `μ 1 = 1 / 2` (`μ 0 = 1 / 2`, `μ 1 = 1 / 2`, `μ (l + 2) = 0`). -/
theorem linearIcc_satisfies_main_hypotheses :
    let μ : ℕ → ℝ := fun l ↦ if l = 0 ∨ l = 1 then 1 / 2 else 0
    Measurable linearIccPDFReal ∧
      (∀ x : ℝ, 0 ≤ linearIccPDFReal x) ∧
      (∀ x ∉ Icc (-1 : ℝ) 1, linearIccPDFReal x = 0) ∧
      (∫ x, linearIccPDFReal x = 1) ∧
      Summable μ ∧
      Summable (fun l : ℕ ↦ (l : ℝ) ^ 2 * ‖μ l‖) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, linearIccPDFReal x = ∑' l : ℕ, μ l * (T ℝ l).eval x) ∧
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (linearIccPDFReal x)) := by
  intro μ
  have hmeas : Measurable linearIccPDFReal :=
    Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  have hnn : ∀ x : ℝ, 0 ≤ linearIccPDFReal x := by
    intro x
    dsimp [linearIccPDFReal]
    split_ifs with hx
    · linarith [hx.1]
    · exact le_rfl
  have hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, linearIccPDFReal x = 0 := by
    intro x hx; dsimp [linearIccPDFReal]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hint_Icc : ∫ x in (-1 : ℝ)..1, (1 + x) / 2 = 1 := by
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t / 2 + t ^ 2 / 4) ((1 + x) / 2) x := by
      intro x _
      convert ((hasDerivAt_id' x).div_const 2).add (((hasDerivAt_pow 2 x)).div_const 4) using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have hint_full : ∫ x, linearIccPDFReal x = 1 := by
    have hrew : linearIccPDFReal = (Icc (-1 : ℝ) 1).indicator (fun x ↦ (1 + x) / 2) := by
      ext x; simp [linearIccPDFReal, Set.indicator]
    rw [hrew, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hint_Icc
  have hint_integrable : Integrable linearIccPDFReal volume := by
    have hrew : linearIccPDFReal = (Icc (-1 : ℝ) 1).indicator (fun x ↦ (1 + x) / 2) := by
      ext x; simp [linearIccPDFReal, Set.indicator]
    rw [hrew]
    exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  have hsum : Summable μ := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun l hl ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    dsimp [μ]
    exact ite_eq_right_iff.mpr (by tauto)
  have hsum_sq : Summable (fun l : ℕ ↦ (l : ℝ) ^ 2 * ‖μ l‖) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun l hl ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    dsimp [μ]
    rw [ite_eq_right_iff.mpr (by tauto), abs_zero, mul_zero]
  have hseries : ∀ x ∈ Icc (-1 : ℝ) 1, linearIccPDFReal x = ∑' l : ℕ, μ l * (T ℝ l).eval x := by
    intro x hx
    have htsum : (∑' l : ℕ, μ l * (T ℝ l).eval x) =
        ∑ l ∈ ({0, 1} : Finset ℕ), μ l * (T ℝ l).eval x := by
      refine tsum_eq_sum fun l hl ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      dsimp [μ]
      rw [ite_eq_right_iff.mpr (by tauto), zero_mul]
    rw [htsum, Finset.sum_pair (by norm_num)]
    dsimp [linearIccPDFReal, μ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    simp only [T_zero, Polynomial.eval_one, T_one, Polynomial.eval_X]
    ring
  exact ⟨hmeas, hnn, hsupp, hint_full, hsum, hsum_sq, hseries,
    isProbabilityMeasure_withDensity_ofReal hint_integrable
      (Filter.Eventually.of_forall hnn) hint_full⟩

end

end Papers.arxiv_2310_17039
