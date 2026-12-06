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

public import PaperLib.Probability.Distributions.EquilibriumArcsine
public import Papers.arxiv_2310_17039.TransformedDensity

import Papers.arxiv_2310_17039.ChebyshevLaw
import Papers.arxiv_2310_17039.Preliminaries
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Arcsine.Basic

/-!
# Invariance of the Equilibrium Arcsine / Shifted-Beta(1/2, 1/2) Measure under Chebyshev Polynomials

This module formalizes Theorem "The invariant measure" (Section 5, lines 151–163) of Javier Chico
Vázquez and Andrew J. Horning, *The limiting distribution of a random variable transformed by
Chebyshev Polynomials* (`arXiv:2310.17039`), directly on the canonical equilibrium arcsine density
`ProbabilityTheory.equilibriumArcsineDensity` and measure
`ProbabilityTheory.equilibriumArcsineMeasure`
(`PaperLib.Probability.Distributions.EquilibriumArcsine`).

## Main declarations

- `Papers.arxiv_2310_17039.equilibriumArcsineMeasure_eq_volume_withDensity`: presentation of
  `ProbabilityTheory.equilibriumArcsineMeasure` as `volume.withDensity` against the totalized
  density `ProbabilityTheory.equilibriumArcsineDensity`.
- `Papers.arxiv_2310_17039.scaledArccosDensity_equilibriumArcsine`: uniform density `(k * π)⁻¹`
  of `Ψ_k = k * arccos(X)` on `(0, k * π)` when `X ~ equilibriumArcsineMeasure` (`1 ≤ k`).
- `Papers.arxiv_2310_17039.chebyshevSum_equilibriumArcsine`: exact branch sum
  `S_k(z) = π⁻¹` on `(-1, 1)` for every `1 ≤ k`.
- `Papers.arxiv_2310_17039.chebyshevTransformedPDFReal_equilibriumArcsine`: fixed-point identity
  `f_k(z) = equilibriumArcsineDensity z` on `ℝ` for every `1 ≤ k` (both even and odd).
- `Papers.arxiv_2310_17039.invariant_measure_chebyshevT` and
  `Papers.arxiv_2310_17039.invariant_measure_shifted_beta`: Theorem "The invariant measure"
  asserting that $T_k(X) \sim \Gamma$ whenever $X \sim \Gamma$ (or $X = 2Y - 1$ with
  $Y \sim \mathrm{Beta}(1/2, 1/2)$) for all $k \ge 1$.

## Source correspondence

- `main.tex`, Section 3 (line 96) and Section 5, Theorem
  "The invariant measure" (lines 151–163).
-/

namespace Papers.arxiv_2310_17039

open MeasureTheory ProbabilityTheory Polynomial.Chebyshev Real Set Finset
open scoped ENNReal

public section

/-- Presentation of `ProbabilityTheory.equilibriumArcsineMeasure` as `volume.withDensity` against
the totalized density `ProbabilityTheory.equilibriumArcsineDensity`. -/
lemma equilibriumArcsineMeasure_eq_volume_withDensity :
    equilibriumArcsineMeasure =
      volume.withDensity fun x ↦ ENNReal.ofReal (equilibriumArcsineDensity x) := by
  rw [equilibriumArcsineMeasure_eq_withDensity]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    Set.inter_comm, ← setLIntegral_indicator measurableSet_Ioc]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  by_cases hx : x ∈ Ioc (-1 : ℝ) 1
  · simp [indicator_of_mem hx]
  · have h1 : 1 ≤ |x| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · exact (neg_le_abs x).trans' (by linarith)
      · exact (le_abs_self x).trans' hgt.le
    simp [indicator_of_notMem hx, equilibriumArcsineDensity_eq_zero_of_one_le_abs h1]

/-- On `(0, k * π)`, the density of `Ψ_k = k * arccos(X)` for `X ~ equilibriumArcsineMeasure` is
uniform equal to `(k * π)⁻¹` (Section 5, line 157). -/
theorem scaledArccosDensity_equilibriumArcsine {k : ℕ} (hk : 1 ≤ k) {ψ : ℝ}
    (hψ : ψ ∈ Ioo 0 ((k : ℝ) * Real.pi)) :
    scaledArccosDensity equilibriumArcsineDensity k ψ = 1 / ((k : ℝ) * Real.pi) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv : ψ / (k : ℝ) ∈ Ioo 0 Real.pi := by
    simp only [Set.mem_Ioo, div_pos_iff_of_pos_right hkpos, div_lt_iff₀ hkpos]
    rw [mul_comm Real.pi (k : ℝ)]
    exact hψ
  rw [scaledArccosDensity_of_mem_Ioo hψ, equilibriumArcsineDensity_def]
  have hsqrt : √(1 - Real.cos (ψ / (k : ℝ)) ^ 2) = Real.sin (ψ / (k : ℝ)) := by
    rw [← Real.sin_sq, Real.sqrt_sq (Real.sin_pos_of_mem_Ioo hdiv).le]
  have hsin_ne : Real.sin (ψ / (k : ℝ)) ≠ 0 := (Real.sin_pos_of_mem_Ioo hdiv).ne'
  rw [hsqrt, mul_inv]
  field_simp

/-- For `X ~ equilibriumArcsineMeasure` and any `1 ≤ k`, the branch sum `S_k(z)` equals `π⁻¹` on
`(-1, 1)` (Section 5, lines 160–162). -/
theorem chebyshevSum_equilibriumArcsine {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    chebyshevSum equilibriumArcsineDensity k z = 1 / Real.pi := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hβ0 : 0 < Real.arccos z := Real.arccos_pos.mpr hz.2
  have hβpi : Real.arccos z < Real.pi := Real.arccos_lt_pi.mpr hz.1
  have h_even_term : ∀ j ∈ Finset.Icc 1 (k / 2),
      scaledArccosDensity equilibriumArcsineDensity k (2 * Real.pi * (j : ℝ) - Real.arccos z) +
        scaledArccosDensity equilibriumArcsineDensity k
          (2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z) =
        2 / ((k : ℝ) * Real.pi) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have h2j_le_k : 2 * (j : ℝ) ≤ (k : ℝ) := by
      have : 2 * j ≤ k := by omega
      exact_mod_cast this
    have hmem1 : 2 * Real.pi * (j : ℝ) - Real.arccos z ∈ Ioo 0 ((k : ℝ) * Real.pi) := by
      refine ⟨by nlinarith [Real.pi_pos], ?_⟩
      nlinarith [Real.pi_pos]
    have hmem2 : 2 * Real.pi * ((j : ℝ) - 1) + Real.arccos z ∈ Ioo 0 ((k : ℝ) * Real.pi) := by
      refine ⟨by nlinarith [Real.pi_pos], ?_⟩
      nlinarith [Real.pi_pos]
    rw [scaledArccosDensity_equilibriumArcsine hk hmem1,
      scaledArccosDensity_equilibriumArcsine hk hmem2]
    ring
  rw [chebyshevSum_def, Finset.sum_congr rfl h_even_term, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨m, rfl⟩ := heven
    have hm : (m + m) / 2 = m := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, rfl⟩ h), hm, add_zero]
    push_cast
    field_simp
    ring
  · obtain ⟨m, rfl⟩ := hodd
    have hm : (2 * m + 1) / 2 = m := by omega
    rw [ite_eq_right_iff.mpr (by simp), hm]
    have hmem3 : 2 * Real.pi * (m : ℝ) + Real.arccos z ∈
        Ioo 0 (((2 * m + 1 : ℕ) : ℝ) * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      push_cast
      nlinarith [Real.pi_pos]
    rw [scaledArccosDensity_equilibriumArcsine hk hmem3]
    push_cast
    field_simp

/-- The equilibrium arcsine density is a fixed point of the Chebyshev density transformation for
every `1 ≤ k` (Section 5, lines 155–162). -/
theorem chebyshevTransformedPDFReal_equilibriumArcsine {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    chebyshevTransformedPDFReal equilibriumArcsineDensity k z = equilibriumArcsineDensity z := by
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · rw [chebyshevTransformedPDFReal_of_mem_Ioo hz, chebyshevSum_equilibriumArcsine hk hz,
      equilibriumArcsineDensity_def, Real.sqrt_inv, one_div, mul_inv, mul_comm]
  · have h1 : 1 ≤ |z| := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hz
      rcases hz with hle | hgt
      · exact (neg_le_abs z).trans' (by linarith)
      · exact (le_abs_self z).trans' hgt
    rw [chebyshevTransformedPDFReal_of_notMem_Ioo hz,
      equilibriumArcsineDensity_eq_zero_of_one_le_abs h1]

/-- **Theorem (The invariant measure, Section 5, lines 151–152)**:
For every `1 ≤ k`, `ProbabilityTheory.equilibriumArcsineMeasure` is invariant under `x ↦ T_k(x)`. -/
theorem invariant_measure_chebyshevT {k : ℕ} (hk : 1 ≤ k) :
    equilibriumArcsineMeasure.map (fun x : ℝ ↦ (T ℝ k).eval x) = equilibriumArcsineMeasure := by
  have h_id : HasLaw (id : ℝ → ℝ)
      (volume.withDensity fun x ↦ ENNReal.ofReal (equilibriumArcsineDensity x))
      equilibriumArcsineMeasure :=
    ⟨aemeasurable_id, by rw [Measure.map_id, equilibriumArcsineMeasure_eq_volume_withDensity]⟩
  have hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, equilibriumArcsineDensity x = 0 := by
    intro x hx
    have h1 : 1 ≤ |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · exact (neg_le_abs x).trans' (by linarith)
      · exact (le_abs_self x).trans' hgt.le
    exact equilibriumArcsineDensity_eq_zero_of_one_le_abs h1
  have hint : ∫ x, equilibriumArcsineDensity x = 1 := by
    have huniv := isProbabilityMeasure_equilibriumArcsineMeasure.measure_univ
    rw [equilibriumArcsineMeasure_eq_volume_withDensity, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at huniv
    have : IsFiniteMeasure
        (volume.withDensity fun x ↦ ENNReal.ofReal (equilibriumArcsineDensity x)) :=
      ⟨by simp [huniv]⟩
    rw [← ofReal_integral_eq_lintegral_ofReal
        (TauCeti.Probability.integrable_of_eq_withDensity rfl
          measurable_equilibriumArcsineDensity.aemeasurable
          (Filter.Eventually.of_forall equilibriumArcsineDensity_nonneg))
        (Filter.Eventually.of_forall equilibriumArcsineDensity_nonneg)] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  have h_law := hasLaw_chebyshevT_of_hasLaw_withDensity
    measurable_equilibriumArcsineDensity equilibriumArcsineDensity_nonneg hsupp hint h_id hk
  have hpdf_eq : chebyshevTransformedPDF equilibriumArcsineDensity k =
      fun z ↦ ENNReal.ofReal (equilibriumArcsineDensity z) := by
    ext z
    rw [chebyshevTransformedPDF_def, chebyshevTransformedPDFReal_equilibriumArcsine hk z]
  rw [hpdf_eq, ← equilibriumArcsineMeasure_eq_volume_withDensity] at h_law
  exact h_law.map_eq

/-- **Theorem (The invariant measure, shifted `Beta(1/2, 1/2)` formulation)**:
If `Y ~ Beta(1/2, 1/2)` on `[0, 1]` and `Γ = 2 * Y - 1`, then for every `1 ≤ k`,
`T_k(Γ)` has the same law as `Γ`. -/
theorem invariant_measure_shifted_beta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ}
    (hY : HasLaw Y (betaMeasure (1 / 2) (1 / 2)) P) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ (T ℝ k).eval (2 * Y ω - 1)) equilibriumArcsineMeasure P := by
  have haff_meas : Measurable (fun y : ℝ ↦ 2 * y - 1) := by fun_prop
  have hΓ : HasLaw (fun ω ↦ 2 * Y ω - 1) equilibriumArcsineMeasure P := by
    refine ⟨haff_meas.comp_aemeasurable hY.aemeasurable, ?_⟩
    rw [← Function.comp_def (fun y : ℝ ↦ 2 * y - 1) Y,
      ← AEMeasurable.map_map_of_aemeasurable haff_meas.aemeasurable hY.aemeasurable, hY.map_eq,
      ← TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
      ← equilibriumArcsineMeasure_eq_map_arcsineMeasure]
  have hTk_meas : Measurable (fun x : ℝ ↦ (T ℝ k).eval x) :=
    (Polynomial.continuous (T ℝ k)).measurable
  refine ⟨hTk_meas.comp_aemeasurable hΓ.aemeasurable, ?_⟩
  rw [← Function.comp_def (fun x : ℝ ↦ (T ℝ k).eval x) (fun ω ↦ 2 * Y ω - 1),
    ← AEMeasurable.map_map_of_aemeasurable hTk_meas.aemeasurable hΓ.aemeasurable, hΓ.map_eq,
    invariant_measure_chebyshevT hk]

end

end Papers.arxiv_2310_17039
