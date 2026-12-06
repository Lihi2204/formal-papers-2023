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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2310_17039.ModeExpansion

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Probability.Distributions.Scheffe
import Papers.arxiv_2310_17039.Convergence
import Papers.arxiv_2310_17039.Preliminaries

/-!
# Boundary Counterexamples and Non-Vacuity Witnesses

This module formalizes concrete counterexamples demonstrating the necessity of the boundary and
non-degeneracy hypotheses added to repair minor omissions in Javier Chico Vázquez and Andrew J.
Horning, *The limiting distribution of a random variable transformed by Chebyshev Polynomials*
(`arXiv:2310.17039`), together with concrete intended-domain probability distributions
satisfying all joint hypotheses of the main theorems.

## Main declarations

- `Papers.arxiv_2310_17039.erratum_deg_zero_degenerate`: for $k = 0$, $T_0(X) = 1$ a.s. (law
  `Measure.dirac 1`), whereas `chebyshevTransformedPDFReal fX 0 = 0` (Lemma 3.2 requires
  $k \ge 1$).
- `Papers.arxiv_2310_17039.erratum_sum_cos_degenerate_at_zero`: at $x = 0$, $\sum_{j=1}^1
  \cos(j x) = 1$, whereas the denominator $\sin(0 / 2) = 0$ in Eq. (2.4) vanishes.
- `Papers.arxiv_2310_17039.erratum_modeSum_resonance_denominator`: for $l = 3, m = 2$ (where
  $2m = l + 1$), $\sin(\pi (l + 1) / (2m)) = 0$ in the unguarded four-sine formula of Section 5
  (lines 213–216).
- `Papers.arxiv_2310_17039.erratum_asymptotic_odd_uniform_ne`: for
  $f_X = \frac{1}{2}\mathbf{1}_{[-1,1]}$ and $z = 1/2$, the Section 3.1 expansion does not hold for
  odd degrees $k = 2m + 1$.
- `Papers.arxiv_2310_17039.uniformIccPDFReal`,
  `Papers.arxiv_2310_17039.uniformIcc_satisfies_main_hypotheses`, and
  `Papers.arxiv_2310_17039.uniformIcc_satisfies_fourth_moment`: non-vacuity witness on
  $[-1, 1]$ with $f_X(x) = \frac{1}{2} \mathbf{1}_{[-1, 1]}(x)$ ($\mu_0 = \frac{1}{2}$,
  $\mu_l = 0$ for $l \ge 1$).
- `Papers.arxiv_2310_17039.linearIccPDFReal`,
  `Papers.arxiv_2310_17039.linearIcc_satisfies_main_hypotheses`, and
  `Papers.arxiv_2310_17039.linearIcc_satisfies_fourth_moment`: non-symmetric non-vacuity
  witness on $[-1, 1]$ with $f_X(x) = \frac{1 + x}{2} \mathbf{1}_{[-1, 1]}(x)$
  ($\mu_0 = \frac{1}{2}$, $\mu_1 = \frac{1}{2}$, $\mu_l = 0$ for $l \ge 2$).

## Source correspondence

- `main.tex`, Eq. (2.4) (line 77), Lemma 3.2 (lines 101–120), Section 3.1 (lines 122–131), and
  Section 5 (lines 213–216); see also `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2310_17039

open MeasureTheory ProbabilityTheory Polynomial.Chebyshev Real Set Filter
open scoped ENNReal Topology

public section

/-- **Erratum 1 counterexample (`k = 0` in Lemma 3.2, lines 101–120)**:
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

/-- **Erratum 2 counterexample (unguarded denominator in Eq. (2.4), line 77)**:
At $x = 0$, the finite sum $\sum_{j=1}^1 \cos(j \cdot 0)$ equals $1$, whereas the denominator
$\sin(0 / 2)$ in Eq. (2.4) vanishes. -/
theorem erratum_sum_cos_degenerate_at_zero :
    (∑ j ∈ Finset.Icc (1 : ℕ) 1, Real.cos ((j : ℝ) * 0)) = 1 ∧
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
@[expose, nolint defsWithUnderscore]
noncomputable def uniformIccPDFReal (x : ℝ) : ℝ :=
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
@[expose, nolint defsWithUnderscore]
noncomputable def linearIccPDFReal (x : ℝ) : ℝ :=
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

/-- Fourth-moment summability witness for `uniformIccPDFReal`
(`asymptotic_chebyshevSumEven_two_term`). -/
theorem uniformIcc_satisfies_fourth_moment :
    let μ : ℕ → ℝ := fun l ↦ if l = 0 then 1 / 2 else 0
    Summable (fun l : ℕ ↦ (l : ℝ) ^ 4 * ‖μ l‖) := by
  intro μ
  refine summable_of_ne_finset_zero (s := {0}) fun l hl ↦ ?_
  simp only [Finset.mem_singleton] at hl
  dsimp [μ]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl), abs_zero, mul_zero]

/-- Fourth-moment summability witness for `linearIccPDFReal`
(`asymptotic_chebyshevSumEven_two_term`). -/
theorem linearIcc_satisfies_fourth_moment :
    let μ : ℕ → ℝ := fun l ↦ if l = 0 ∨ l = 1 then 1 / 2 else 0
    Summable (fun l : ℕ ↦ (l : ℝ) ^ 4 * ‖μ l‖) := by
  intro μ
  refine summable_of_ne_finset_zero (s := {0, 1}) fun l hl ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  dsimp [μ]
  rw [ite_eq_right_iff.mpr (by tauto), abs_zero, mul_zero]

private lemma sin_le_taylor5_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    let f : ℝ → ℝ := fun s ↦ Real.sin s - (s - s ^ 3 / 6)
    have hf : MonotoneOn f (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s _ ↦ ?_
      have hsub : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6) (1 - s ^ 2 / 2) s := by
        convert (hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6) using 1
        norm_num
        ring
      have hd : HasDerivAt f (Real.cos s - (1 - s ^ 2 / 2)) s :=
        (Real.hasDerivAt_sin s).sub hsub
      rw [hd.deriv]
      exact sub_nonneg.mpr (Real.one_sub_sq_div_two_le_cos (x := s))
    have h0 := hf (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    dsimp [f] at h0
    norm_num at h0
    linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
    have hg : MonotoneOn g (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      have hpoly : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24)
          (-(s - s ^ 3 / 6)) s := by
        have hp := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)
        convert hp using 1
        norm_num
        ring
      have hd : HasDerivAt g (Real.sin s - (s - s ^ 3 / 6)) s := by
        convert hpoly.sub (Real.hasDerivAt_cos s) using 1
        ring
      rw [hd.deriv]
      exact sub_nonneg.mpr (h1 s (interior_subset hs))
    have h0 := hg (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    dsimp [g] at h0
    norm_num at h0
    linarith
  let h : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hh : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have hpoly : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
        (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      have hp := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)
      convert hp using 1
      norm_num
      ring
    have hd : HasDerivAt h (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t :=
      hpoly.sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    exact sub_nonneg.mpr (h2 t (interior_subset ht))
  have h0 := hh (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [h] at h0
  norm_num at h0
  linarith

private lemma chebyshevSum_odd_uniform_half (m : ℕ) (hm : 1 ≤ m) :
    chebyshevSum uniformIccPDFReal (2 * m + 1) (1 / 2) =
      (Real.cos (Real.pi / (3 * (2 * (m : ℝ) + 1))) +
        Real.cos (2 * Real.pi / (3 * (2 * (m : ℝ) + 1)))) /
      (2 * (2 * (m : ℝ) + 1) * Real.sin (Real.pi / (2 * (m : ℝ) + 1))) := by
  set k : ℝ := 2 * (m : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have harccos_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [chebyshevSum_two_mul_add_one, harccos_half]
  have hcast : ((2 * m + 1 : ℕ) : ℝ) = k := by push_cast; rfl
  have hunif : ∀ ψ ∈ Ioo 0 (k * Real.pi),
      scaledArccosDensity uniformIccPDFReal (2 * m + 1) ψ =
        (1 / (2 * k)) * Real.sin (ψ / k) := by
    intro ψ hψ
    rw [scaledArccosDensity_of_mem_Ioo (by simpa [hcast] using hψ), hcast]
    have hcos_mem : Real.cos (ψ / k) ∈ Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    dsimp [uniformIccPDFReal]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcos_mem h)]
    ring
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsum1 :
      (∑ j ∈ Finset.Icc (1 : ℕ) m,
        (scaledArccosDensity uniformIccPDFReal (2 * m + 1)
            (2 * Real.pi * (j : ℝ) - Real.pi / 3) +
          scaledArccosDensity uniformIccPDFReal (2 * m + 1)
            (2 * Real.pi * ((j : ℝ) - 1) + Real.pi / 3))) =
      (1 / (2 * k)) *
        ((∑ j ∈ Finset.Icc (1 : ℕ) m,
            Real.sin ((2 * Real.pi * (j : ℝ) - Real.pi / 3) / k)) +
          ∑ j ∈ Finset.Icc (1 : ℕ) m,
            Real.sin ((2 * Real.pi * ((j : ℝ) - 1) + Real.pi / 3) / k)) := by
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j hj ↦ ?_
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      exact hunif _ ⟨by nlinarith [Real.pi_pos], by dsimp [k]; nlinarith [Real.pi_pos]⟩
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      exact hunif _ ⟨by nlinarith [Real.pi_pos], by dsimp [k]; nlinarith [Real.pi_pos]⟩
  have hextra :
      scaledArccosDensity uniformIccPDFReal (2 * m + 1) (2 * Real.pi * (m : ℝ) + Real.pi / 3) =
        (1 / (2 * k)) * Real.sin ((2 * Real.pi * (m : ℝ) + Real.pi / 3) / k) :=
    hunif _ ⟨by positivity, by dsimp [k]; nlinarith [Real.pi_pos]⟩
  rw [hsum1, hextra]
  have hcombine :
      (∑ j ∈ Finset.Icc (1 : ℕ) m,
          Real.sin ((2 * Real.pi * ((j : ℝ) - 1) + Real.pi / 3) / k)) +
        Real.sin ((2 * Real.pi * (m : ℝ) + Real.pi / 3) / k) =
      ∑ j ∈ Finset.range (m + 1), Real.sin ((2 * Real.pi * (j : ℝ) + Real.pi / 3) / k) := by
    rw [Finset.sum_range_succ]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have := (Finset.mem_Icc.mp hj₁).1
      have := (Finset.mem_Icc.mp hj₂).1
      omega
    · intro r hr
      refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
        by omega⟩
    · intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [Nat.cast_sub hj1, Nat.cast_one]
  have hsin_pos : 0 < Real.sin (Real.pi / k) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hk_pos).mpr (by dsimp [k]; nlinarith [Real.pi_pos]))
  have hsin_ne : Real.sin (Real.pi / k) ≠ 0 := hsin_pos.ne'
  set F₁ : ℕ → ℝ := fun j ↦ Real.cos ((2 * Real.pi * (j : ℝ) + Real.pi - Real.pi / 3) / k)
  set F₂ : ℕ → ℝ := fun j ↦ Real.cos ((2 * Real.pi * (j : ℝ) - Real.pi + Real.pi / 3) / k)
  have htelesc1 :
      2 * Real.sin (Real.pi / k) *
          ∑ j ∈ Finset.Icc (1 : ℕ) m, Real.sin ((2 * Real.pi * (j : ℝ) - Real.pi / 3) / k) =
        Real.cos (2 * Real.pi / (3 * k)) + Real.cos (Real.pi / (3 * k)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.Icc (1 : ℕ) m,
        2 * Real.sin (Real.pi / k) * Real.sin ((2 * Real.pi * (j : ℝ) - Real.pi / 3) / k) =
          F₁ (j - 1) - F₁ j := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [mul_right_comm 2 (Real.sin (Real.pi / k)), Real.two_mul_sin_mul_sin]
      dsimp [F₁]
      rw [Nat.cast_sub hj1, Nat.cast_one]
      congr 2 <;> ring
    rw [Finset.sum_congr rfl hterm]
    have hsum_eq :
        ∑ j ∈ Finset.Icc (1 : ℕ) m, (F₁ (j - 1) - F₁ j) = F₁ 0 - F₁ m := by
      have hre : (∑ j ∈ Finset.Icc (1 : ℕ) m, (F₁ (j - 1) - F₁ j)) =
          ∑ r ∈ Finset.range m, (F₁ r - F₁ (r + 1)) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
        · intro j₁ hj₁ j₂ hj₂ h
          have := (Finset.mem_Icc.mp hj₁).1
          have := (Finset.mem_Icc.mp hj₂).1
          omega
        · intro r hr
          exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
            by omega⟩
        · intro j hj
          have hj1 := (Finset.mem_Icc.mp hj).1
          have : j - 1 + 1 = j := by omega
          rw [this]
      rw [hre, Finset.sum_range_sub' F₁ m]
    rw [hsum_eq]
    have hF10 : F₁ 0 = Real.cos (2 * Real.pi / (3 * k)) := by
      dsimp [F₁]
      congr 1
      ring
    have hF1m : F₁ m = -Real.cos (Real.pi / (3 * k)) := by
      dsimp [F₁]
      have harg : (2 * Real.pi * (m : ℝ) + Real.pi - Real.pi / 3) / k =
          Real.pi - Real.pi / (3 * k) := by
        dsimp [k]; field_simp
      rw [harg, Real.cos_pi_sub]
    rw [hF10, hF1m, sub_neg_eq_add]
  have htelesc2 :
      2 * Real.sin (Real.pi / k) *
          ∑ j ∈ Finset.range (m + 1), Real.sin ((2 * Real.pi * (j : ℝ) + Real.pi / 3) / k) =
        Real.cos (2 * Real.pi / (3 * k)) + Real.cos (Real.pi / (3 * k)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : ℕ,
        2 * Real.sin (Real.pi / k) * Real.sin ((2 * Real.pi * (j : ℝ) + Real.pi / 3) / k) =
          F₂ j - F₂ (j + 1) := by
      intro j
      rw [mul_right_comm 2 (Real.sin (Real.pi / k)), Real.two_mul_sin_mul_sin]
      dsimp [F₂]
      push_cast
      congr 2 <;> ring
    simp_rw [hterm, Finset.sum_range_sub' F₂ (m + 1)]
    have hF20 : F₂ 0 = Real.cos (2 * Real.pi / (3 * k)) := by
      dsimp [F₂]
      rw [← Real.cos_neg]
      congr 1
      norm_num
      ring
    have hF2m : F₂ (m + 1) = -Real.cos (Real.pi / (3 * k)) := by
      dsimp [F₂]
      have harg : (2 * Real.pi * ((m + 1 : ℕ) : ℝ) - Real.pi + Real.pi / 3) / k =
          Real.pi / (3 * k) + Real.pi := by
        push_cast; dsimp [k]; field_simp; ring
      rw [harg, Real.cos_add_pi]
    rw [hF20, hF2m, sub_neg_eq_add]
  set S₁ := ∑ j ∈ Finset.Icc (1 : ℕ) m, Real.sin ((2 * Real.pi * (j : ℝ) - Real.pi / 3) / k)
  set S₂ := ∑ j ∈ Finset.range (m + 1), Real.sin ((2 * Real.pi * (j : ℝ) + Real.pi / 3) / k)
  have htotal :
      (1 / (2 * k)) * S₁ + (1 / (2 * k)) * S₂ =
        (Real.cos (Real.pi / (3 * k)) + Real.cos (2 * Real.pi / (3 * k))) /
          (2 * k * Real.sin (Real.pi / k)) := by
    have hcomb_div : (1 / (2 * k)) * S₁ + (1 / (2 * k)) * S₂ = (S₁ + S₂) / (2 * k) := by ring
    rw [hcomb_div, div_eq_div_iff (by positivity) (by positivity)]
    calc
      (S₁ + S₂) * (2 * k * Real.sin (Real.pi / k)) =
          k * (2 * Real.sin (Real.pi / k) * S₁ + 2 * Real.sin (Real.pi / k) * S₂) := by ring
      _ = k * ((Real.cos (2 * Real.pi / (3 * k)) + Real.cos (Real.pi / (3 * k))) +
            (Real.cos (2 * Real.pi / (3 * k)) + Real.cos (Real.pi / (3 * k)))) := by
          rw [htelesc1, htelesc2]
      _ = (Real.cos (Real.pi / (3 * k)) + Real.cos (2 * Real.pi / (3 * k))) * (2 * k) := by ring
  calc
    (1 / (2 * k)) *
        ((∑ j ∈ Finset.Icc (1 : ℕ) m, Real.sin ((2 * Real.pi * (j : ℝ) - Real.pi / 3) / k)) +
          ∑ j ∈ Finset.Icc (1 : ℕ) m,
            Real.sin ((2 * Real.pi * ((j : ℝ) - 1) + Real.pi / 3) / k)) +
      (1 / (2 * k)) * Real.sin ((2 * Real.pi * (m : ℝ) + Real.pi / 3) / k) =
      (1 / (2 * k)) * S₁ +
        (1 / (2 * k)) *
          ((∑ j ∈ Finset.Icc (1 : ℕ) m,
              Real.sin ((2 * Real.pi * ((j : ℝ) - 1) + Real.pi / 3) / k)) +
            Real.sin ((2 * Real.pi * (m : ℝ) + Real.pi / 3) / k)) := by
        dsimp [S₁]; ring
    _ = (1 / (2 * k)) * S₁ + (1 / (2 * k)) * S₂ := by rw [hcombine]
    _ = _ := htotal

/-- **Erratum 4 counterexample (Section 3.1 expansion for odd degrees `k = 2m + 1`,
lines 123–128)**:
For `f_X = uniformIccPDFReal` (`μ 0 = 1/2`, `μ (l + 1) = 0`) and `z = 1 / 2`, the Section 3.1
two-term formula evaluated at odd `k = 2m + 1` differs from `chebyshevSum` at order `(2m + 1)^{-2}`
(specifically `S_{2m+1}(1/2) - (1/π - π/(18(2m+1)^2)) ≥ π/(36(2m+1)^2)` for large `m`), so the
Section 3.1 expansion holds only for even degrees `k = 2m` (Eq. (5.3)). -/
theorem erratum_asymptotic_odd_uniform_ne :
    ¬ ((fun m : ℕ ↦ chebyshevSum uniformIccPDFReal (2 * m + 1) (1 / 2) -
        (1 / Real.pi +
          (1 / ((2 * (m : ℝ) + 1) ^ 2)) *
            (Real.pi / 3 - (Real.pi - Real.arccos (1 / 2)) ^ 2 / Real.pi) *
            (1 / 2 : ℝ))) =O[atTop]
      fun m : ℕ ↦ 1 / ((2 * (m : ℝ) + 1) ^ 4)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨M₀, hM₀⟩
  have hpi3 : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hlb : ∀ m : ℕ, 5 ≤ m →
      Real.pi / (36 * (2 * (m : ℝ) + 1) ^ 2) ≤
        chebyshevSum uniformIccPDFReal (2 * m + 1) (1 / 2) -
          (1 / Real.pi +
            (1 / ((2 * (m : ℝ) + 1) ^ 2)) *
              (Real.pi / 3 - (Real.pi - Real.arccos (1 / 2)) ^ 2 / Real.pi) *
              (1 / 2 : ℝ)) := by
    intro m hm5
    set k : ℝ := 2 * (m : ℝ) + 1
    have hk_ge11 : (11 : ℝ) ≤ k := by
      have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      dsimp [k]; linarith
    have hk_pos : 0 < k := by linarith
    rw [chebyshevSum_odd_uniform_half m (by omega), hpi3]
    have hpred :
        1 / Real.pi + 1 / k ^ 2 * (Real.pi / 3 - (Real.pi - Real.pi / 3) ^ 2 / Real.pi) * (1 / 2) =
          1 / Real.pi - Real.pi / (18 * k ^ 2) := by
      field_simp; ring
    rw [hpred]
    have hsin_pos : 0 < Real.sin (Real.pi / k) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        ((div_lt_iff₀ hk_pos).mpr (by nlinarith [Real.pi_pos]))
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2 * k * Real.sin (Real.pi / k))]
    have hadd_eq :
        Real.pi / (36 * k ^ 2) + (1 / Real.pi - Real.pi / (18 * k ^ 2)) =
          1 / Real.pi - Real.pi / (36 * k ^ 2) := by ring
    rw [hadd_eq]
    set t := Real.pi / k
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one hk_pos]
      linarith [Real.pi_le_four]
    have hsin_le := sin_le_taylor5_of_nonneg ht0
    have hcos1 := Real.one_sub_sq_div_two_le_cos (x := t / 3)
    have hcos2 := Real.one_sub_sq_div_two_le_cos (x := 2 * t / 3)
    have harg1 : t / 3 = Real.pi / (3 * k) := by dsimp [t]; ring
    have harg2 : 2 * t / 3 = 2 * Real.pi / (3 * k) := by dsimp [t]; ring
    have hcos1' : 1 - (t / 3) ^ 2 / 2 ≤ Real.cos (Real.pi / (3 * k)) := harg1 ▸ hcos1
    have hcos2' : 1 - (2 * t / 3) ^ 2 / 2 ≤ Real.cos (2 * Real.pi / (3 * k)) := harg2 ▸ hcos2
    have hfac_nonneg : 0 ≤ 1 / Real.pi - Real.pi / (36 * k ^ 2) := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) Real.pi_pos]
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
      nlinarith
    have hmul_le :
        (1 / Real.pi - Real.pi / (36 * k ^ 2)) * (2 * k * Real.sin t) ≤
          (1 / Real.pi - Real.pi / (36 * k ^ 2)) *
            (2 * k * (t - t ^ 3 / 6 + t ^ 5 / 120)) := by
      gcongr
    have hpoly_eq :
        (1 / Real.pi - Real.pi / (36 * k ^ 2)) *
            (2 * k * (t - t ^ 3 / 6 + t ^ 5 / 120)) =
          2 - 7 / 18 * t ^ 2 + (1 / 60 + 1 / 108) * t ^ 4 - t ^ 6 / 2160 := by
      dsimp [t]
      field_simp
      ring
    have hpoly_le :
        2 - 7 / 18 * t ^ 2 + (1 / 60 + 1 / 108) * t ^ 4 - t ^ 6 / 2160 ≤
          (1 - (t / 3) ^ 2 / 2) + (1 - (2 * t / 3) ^ 2 / 2) := by
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith
      have ht4_le : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      have h4_mul : (1 / 60 + 1 / 108 : ℝ) * t ^ 4 ≤ 7 / 270 * t ^ 2 := by nlinarith
      have ht6_nonneg : 0 ≤ t ^ 6 := by positivity
      have hrhs : (1 - (t / 3) ^ 2 / 2) + (1 - (2 * t / 3) ^ 2 / 2) = 2 - 5 / 18 * t ^ 2 := by
        ring
      rw [hrhs]
      calc
        2 - 7 / 18 * t ^ 2 + (1 / 60 + 1 / 108) * t ^ 4 - t ^ 6 / 2160 ≤
            2 - 7 / 18 * t ^ 2 + 7 / 270 * t ^ 2 - 0 := by gcongr; positivity
        _ ≤ 2 - 5 / 18 * t ^ 2 := by
            have ht2_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
            linarith
    have hsin_t : Real.sin (Real.pi / k) = Real.sin t := rfl
    rw [hsin_t]
    exact hmul_le.trans (hpoly_eq ▸ hpoly_le.trans (add_le_add hcos1' hcos2'))
  obtain ⟨m, hm5, hmM, hmC⟩ : ∃ m : ℕ, 5 ≤ m ∧ M₀ ≤ m ∧
      36 * |C| / Real.pi < (2 * (m : ℝ) + 1) ^ 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (36 * |C| / Real.pi)
    refine ⟨max (max 5 M₀) n, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
    have hn' : 36 * |C| / Real.pi < (n : ℝ) := hn
    have hmn : (n : ℝ) ≤ (max (max 5 M₀) n : ℕ) := by exact_mod_cast le_max_right _ _
    have hm_nonneg : (0 : ℝ) ≤ (max (max 5 M₀) n : ℕ) := Nat.cast_nonneg _
    nlinarith
  have h1 := hM₀ m hmM
  have h2 := hlb m hm5
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / ((2 * (m : ℝ) + 1) ^ 4))] at h1
  have hk_pos : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hle_abs : Real.pi / (36 * (2 * (m : ℝ) + 1) ^ 2) ≤
      |chebyshevSum uniformIccPDFReal (2 * m + 1) (1 / 2) -
        (1 / Real.pi + (1 / ((2 * (m : ℝ) + 1) ^ 2)) *
          (Real.pi / 3 - (Real.pi - Real.arccos (1 / 2)) ^ 2 / Real.pi) * (1 / 2 : ℝ))| :=
    h2.trans (le_abs_self _)
  have hC_bound : Real.pi / (36 * (2 * (m : ℝ) + 1) ^ 2) ≤
      |C| * (1 / ((2 * (m : ℝ) + 1) ^ 4)) := by
    calc
      Real.pi / (36 * (2 * (m : ℝ) + 1) ^ 2) ≤ _ := hle_abs
      _ ≤ C * (1 / ((2 * (m : ℝ) + 1) ^ 4)) := h1
      _ ≤ |C| * (1 / ((2 * (m : ℝ) + 1) ^ 4)) := by gcongr; exact le_abs_self C
  rw [mul_one_div, le_div_iff₀ (by positivity)] at hC_bound
  have hcontra : (2 * (m : ℝ) + 1) ^ 2 ≤ 36 * |C| / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    have hmul : Real.pi * (2 * (m : ℝ) + 1) ^ 4 ≤
        |C| * (36 * (2 * (m : ℝ) + 1) ^ 2) := by
      have : Real.pi / (36 * (2 * (m : ℝ) + 1) ^ 2) * (2 * (m : ℝ) + 1) ^ 4 =
          Real.pi * (2 * (m : ℝ) + 1) ^ 4 / (36 * (2 * (m : ℝ) + 1) ^ 2) := by ring
      rw [this, div_le_iff₀ (by positivity)] at hC_bound
      exact hC_bound
    have hsq_pos : 0 < (2 * (m : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  linarith

end

end Papers.arxiv_2310_17039
