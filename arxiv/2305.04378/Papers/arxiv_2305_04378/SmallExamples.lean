module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.BootstrapPercolation
public import Papers.arxiv_2305_04378.FiniteLShapes
public import Papers.arxiv_2305_04378.PerturbedLine
public import Papers.arxiv_2305_04378.SmallExample223
public import Papers.arxiv_2305_04378.SmallExamplesCore
public import Papers.arxiv_2305_04378.SymmetricLineLower
public import Papers.arxiv_2305_04378.SymmetricLineTwo

/-!
# Classification of All 13 Zero-Sets Fitting in the $3 \times 3$ Box

This module assembles the complete classification of all 13 zero-sets (up to reflection symmetry)
with height and width at most $3$ from Section `\label{sec-examples}` (`lng2.tex` lines 670–866),
together with the lower and upper power bounds for the two unresolved small examples
$\{2, 2, 4\}$ (`example224ZeroSet`) and $\{3, 3, 4\}$ (`example334ZeroSet`).

## Main declarations

- All 13 $3 \times 3$ zero-sets:
  1. `example_1_pureCriticalPower` ($\{1\}$, $\gamma_c = 1/2$, pure)
  2. `example_2_pureCriticalPower` ($\{2\}$, $\gamma_c = 2/3$, pure)
  3. `example_3_pureCriticalPower` ($\{3\}$, $\gamma_c = 3/4$, pure)
  4. `example_1_2_pureCriticalPower` ($\{1, 2\}$, $\gamma_c = 1$, pure)
  5. `example_1_3_pureCriticalPower` ($\{1, 3\}$, $\gamma_c = 1$, pure)
  6. `example_2_2_criticalPower_not_pure` ($\{2, 2\}$, $\gamma_c = 1$, not pure,
     $T \asymp p^{-1} \log p^{-1}$)
  7. `example_2_3_criticalPower` ($\{2, 3\}$, $\gamma_c = 4/3$)
  8. `example_3_3_criticalPower` ($\{3, 3\}$, $\gamma_c = 4/3$)
  9. `example_1_1_3_pureCriticalPower` ($\{1, 1, 3\}$, $\gamma_c = 3/2$, pure)
  10. `example_1_2_3_pureCriticalPower` ($\{1, 2, 3\}$, $\gamma_c = 5/3$, pure)
  11. `example_2_2_3_pureCriticalPower` ($\{2, 2, 3\}$, $\gamma_c = 5/3$, pure)
  12. `example_2_3_3_criticalPower` ($\{2, 3, 3\}$, $\gamma_c = 2$)
  13. `example_3_3_3_criticalPower` ($\{3, 3, 3\}$, $\gamma_c = 2$)
- `classification_3x3_zeroSets`: combined summary of all 13 cases for $\rho \ge 3$.
- `example_2_2_4_power_bounds`: lower power $5/3$ and upper power $2$ for $\{2, 2, 4\}$.
- `example_3_3_4_power_bounds`: lower power $2$ and upper power $9/4$ for $\{3, 3, 4\}$.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378`):
- Section `\label{sec-examples}` (lines 670–866).

## Formalization Notes

None.
-/

open ProbabilityTheory
open scoped ENNReal unitInterval

namespace Papers.arxiv_2305_04378

public section

/-! ### 1. All 13 zero-sets fitting in the $3 \times 3$ box -/

/-- Case 1 ($\{1\}$): the unique voracious zero-set `lineGrowthZeroSet 1 1 = bootstrapZeroSet 1`
has pure critical power $\gamma_c = 1/2$. -/
theorem example_1_pureCriticalPower {ρ : ℕ} (hρ : 1 ≤ ρ) :
    IsPureCriticalPower (lineGrowthZeroSet 1 1) ρ (1 / 2) := by
  have h := prop_s_eq_one (r := 1) le_rfl hρ
  rwa [show ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 by norm_num] at h

/-- Case 2 ($\{2\}$): `lineGrowthZeroSet 2 1` has pure critical power $\gamma_c = 2/3$. -/
theorem example_2_pureCriticalPower {ρ : ℕ} (hρ : 2 ≤ ρ) :
    IsPureCriticalPower (lineGrowthZeroSet 2 1) ρ (2 / 3) := by
  have h := prop_s_eq_one (r := 2) (by decide) hρ
  rwa [show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 by norm_num] at h

/-- Case 3 ($\{3\}$): `lineGrowthZeroSet 3 1` has pure critical power $\gamma_c = 3/4$. -/
theorem example_3_pureCriticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsPureCriticalPower (lineGrowthZeroSet 3 1) ρ (3 / 4) := by
  have h := prop_s_eq_one (r := 3) (by decide) hρ
  rwa [show ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = 3 / 4 by norm_num] at h

/-- Case 4 ($\{1, 2\}$): `bootstrapZeroSet 2` has pure critical power $\gamma_c = 1$. -/
theorem example_1_2_pureCriticalPower {ρ : ℕ} (hρ : 2 ≤ ρ) :
    IsPureCriticalPower (bootstrapZeroSet 2) ρ 1 := by
  simpa using thm_bp (r := 2) (by decide) hρ

/-- Case 5 ($\{1, 3\}$): `smallLZeroSet 3` has pure critical power $\gamma_c = 1$. -/
theorem example_1_3_pureCriticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsPureCriticalPower (smallLZeroSet 3) ρ 1 :=
  prop_small_L (r := 3) (by decide) hρ

/-- Case 6 ($\{2, 2\}$): `lineGrowthZeroSet 2 2` has critical power $\gamma_c = 1$, which is
not pure, and satisfies $T \asymp p^{-1} \log(1/p)$. -/
theorem example_2_2_criticalPower_not_pure {ρ : ℕ} (hρ : 2 ≤ ρ) :
    IsCriticalPower (lineGrowthZeroSet 2 2) ρ 1 ∧
      ¬ IsPureCriticalPower (lineGrowthZeroSet 2 2) ρ 1 ∧
      StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet 2 2) ρ ξ₀ : ℝ≥0∞))
        (fun p ↦ (p : ℝ) ^ (-(1 : ℝ)) * Real.log (1 / (p : ℝ))) :=
  ⟨isCriticalPower_lineGrowthZeroSet_two hρ,
   not_isPureCriticalPower_lineGrowthZeroSet_two (by omega),
   thm_liner2_hitTime hρ⟩

/-- Case 7 ($\{2, 3\}$): `perturbedLineZeroSet 3 2` has critical power $\gamma_c = 4/3$. -/
theorem example_2_3_criticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsCriticalPower (perturbedLineZeroSet 3 2) ρ (4 / 3) := by
  have hγ : asymLineGamma 3 2 = 4 / 3 := by rw [asymLineGamma_def]; norm_num
  simpa [hγ] using prop_line_perturbed (r := 3) (s := 2) le_rfl (by decide) hρ

/-- Case 8 ($\{3, 3\}$): `lineGrowthZeroSet 3 2` has critical power $\gamma_c = 4/3$. -/
theorem example_3_3_criticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsCriticalPower (lineGrowthZeroSet 3 2) ρ (4 / 3) := by
  have hγ : asymLineGamma 3 2 = 4 / 3 := by rw [asymLineGamma_def]; norm_num
  simpa [hγ] using thm_line (r := 3) (s := 2) le_rfl (by decide) hρ

/-- Case 9 ($\{1, 1, 3\}$): `finiteLZeroSet 3 1 1` has pure critical power $\gamma_c = 3/2$. -/
theorem example_1_1_3_pureCriticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsPureCriticalPower (finiteLZeroSet 3 1 1) ρ (3 / 2) := by
  simpa [show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num] using
    (thm_L_finite (r := 3) hρ).1 (s := 1) le_rfl (by decide)

/-- Case 10 ($\{1, 2, 3\}$): `bootstrapZeroSet 3` has pure critical power $\gamma_c = 5/3$. -/
theorem example_1_2_3_pureCriticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsPureCriticalPower (bootstrapZeroSet 3) ρ (5 / 3) := by
  simpa using thm_bp (r := 3) (by decide) hρ

/-- Case 11 ($\{2, 2, 3\}$): `example223ZeroSet` has pure critical power $\gamma_c = 5/3$. -/
theorem example_2_2_3_pureCriticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsPureCriticalPower example223ZeroSet ρ (5 / 3) :=
  prop_223 hρ

/-- Case 12 ($\{2, 3, 3\}$): `perturbedLineZeroSet 3 3` has critical power $\gamma_c = 2$. -/
theorem example_2_3_3_criticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsCriticalPower (perturbedLineZeroSet 3 3) ρ 2 := by
  have hγ : asymLineGamma 3 3 = 2 := by rw [asymLineGamma_def]; norm_num
  simpa [hγ] using prop_line_perturbed (r := 3) (s := 3) (by decide) le_rfl hρ

/-- Case 13 ($\{3, 3, 3\}$): `lineGrowthZeroSet 3 3` has critical power $\gamma_c = 2$. -/
theorem example_3_3_3_criticalPower {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsCriticalPower (lineGrowthZeroSet 3 3) ρ 2 := by
  have hγ : asymLineGamma 3 3 = 2 := by rw [asymLineGamma_def]; norm_num
  simpa [hγ] using thm_line (r := 3) (s := 3) (by decide) le_rfl hρ

/-- Complete classification of all 13 zero-sets fitting in the $3 \times 3$ box for $\rho \ge 3$
(Section `\label{sec-examples}`, `lng2.tex` lines 672–859). -/
theorem classification_3x3_zeroSets {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsPureCriticalPower (lineGrowthZeroSet 1 1) ρ (1 / 2) ∧
    IsPureCriticalPower (lineGrowthZeroSet 2 1) ρ (2 / 3) ∧
    IsPureCriticalPower (lineGrowthZeroSet 3 1) ρ (3 / 4) ∧
    IsPureCriticalPower (bootstrapZeroSet 2) ρ 1 ∧
    IsPureCriticalPower (smallLZeroSet 3) ρ 1 ∧
    (IsCriticalPower (lineGrowthZeroSet 2 2) ρ 1 ∧
      ¬ IsPureCriticalPower (lineGrowthZeroSet 2 2) ρ 1) ∧
    IsCriticalPower (perturbedLineZeroSet 3 2) ρ (4 / 3) ∧
    IsCriticalPower (lineGrowthZeroSet 3 2) ρ (4 / 3) ∧
    IsPureCriticalPower (finiteLZeroSet 3 1 1) ρ (3 / 2) ∧
    IsPureCriticalPower (bootstrapZeroSet 3) ρ (5 / 3) ∧
    IsPureCriticalPower example223ZeroSet ρ (5 / 3) ∧
    IsCriticalPower (perturbedLineZeroSet 3 3) ρ 2 ∧
    IsCriticalPower (lineGrowthZeroSet 3 3) ρ 2 :=
  ⟨example_1_pureCriticalPower (by omega),
   example_2_pureCriticalPower (by omega),
   example_3_pureCriticalPower hρ,
   example_1_2_pureCriticalPower (by omega),
   example_1_3_pureCriticalPower hρ,
   ⟨(example_2_2_criticalPower_not_pure (by omega)).1,
    (example_2_2_criticalPower_not_pure (by omega)).2.1⟩,
   example_2_3_criticalPower hρ,
   example_3_3_criticalPower hρ,
   example_1_1_3_pureCriticalPower hρ,
   example_1_2_3_pureCriticalPower hρ,
   example_2_2_3_pureCriticalPower hρ,
   example_2_3_3_criticalPower hρ,
   example_3_3_3_criticalPower hρ⟩

/-! ### 2. Unresolved small examples $\{2, 2, 4\}$ and $\{3, 3, 4\}$ -/

/-- For $\{2, 2, 4\}$ (`example224ZeroSet`) with $\rho \ge 4$, $5/3$ is a lower power and $2$ is
an upper power (`lng2.tex` lines 861–863). -/
theorem example_2_2_4_power_bounds {ρ : ℕ} (hρ : 4 ≤ ρ) :
    IsLowerPower example224ZeroSet ρ (5 / 3) ∧
      IsUpperPower example224ZeroSet ρ 2 := by
  have hsub_lo : bootstrapZeroSet 3 ⊆ example224ZeroSet := by
    intro ⟨a, b⟩ h
    rw [mem_bootstrapZeroSet] at h
    rw [mem_example224ZeroSet]
    omega
  have hsub_hi : example224ZeroSet ⊆ finiteLZeroSet 4 2 1 := by
    intro ⟨a, b⟩ h
    rw [mem_example224ZeroSet] at h
    rw [mem_finiteLZeroSet]
    omega
  have hlo_bp : IsLowerPower (bootstrapZeroSet 3) ρ (5 / 3) :=
    ((isCriticalPower_def ..).mp ((isPureCriticalPower_def ..).mp
      (example_1_2_3_pureCriticalPower (by omega))).1).1
  have hhi_L4 : IsUpperPower (finiteLZeroSet 4 2 1) ρ 2 := by
    have hpure : IsPureCriticalPower (finiteLZeroSet 4 2 1) ρ ((4 : ℕ) / 2 : ℝ) :=
      (lemma_L4 (r := 4) (s := 2) (by decide) (by decide) hρ).1 (by decide)
    have h42 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [h42] at hpure
    exact ((isCriticalPower_def ..).mp ((isPureCriticalPower_def ..).mp hpure).1).2
  exact ⟨hlo_bp.mono_zeroSet (isLowerSet_bootstrapZeroSet 3) hsub_lo,
    hhi_L4.mono_zeroSet isLowerSet_example224ZeroSet hsub_hi⟩

/-- For $\{3, 3, 4\}$ (`example334ZeroSet`) with $\rho \ge 4$, $2$ is a lower power and $9/4$ is
an upper power (`lng2.tex` lines 864–865). -/
theorem example_3_3_4_power_bounds {ρ : ℕ} (hρ : 4 ≤ ρ) :
    IsLowerPower example334ZeroSet ρ 2 ∧
      IsUpperPower example334ZeroSet ρ (9 / 4) := by
  have hsub_lo : lineGrowthZeroSet 3 3 ⊆ example334ZeroSet := by
    intro ⟨a, b⟩ h
    rw [mem_lineGrowthZeroSet] at h
    rw [mem_example334ZeroSet]
    omega
  have hsub_hi : example334ZeroSet ⊆ lineGrowthZeroSet 4 3 := by
    intro ⟨a, b⟩ h
    rw [mem_example334ZeroSet] at h
    rw [mem_lineGrowthZeroSet]
    omega
  have hlo : IsLowerPower (lineGrowthZeroSet 3 3) ρ 2 :=
    ((isCriticalPower_def ..).mp (example_3_3_3_criticalPower (by omega))).1
  have hhi : IsUpperPower (lineGrowthZeroSet 4 3) ρ (9 / 4) := by
    have hγ : asymLineGamma 4 3 = 9 / 4 := by rw [asymLineGamma_def]; norm_num
    have hcrit : IsCriticalPower (lineGrowthZeroSet 4 3) ρ (9 / 4) := by
      simpa [hγ] using thm_line (r := 4) (s := 3) (by decide) (by decide) hρ
    exact ((isCriticalPower_def ..).mp hcrit).2
  exact ⟨hlo.mono_zeroSet (isLowerSet_lineGrowthZeroSet 3 3) hsub_lo,
    hhi.mono_zeroSet isLowerSet_example334ZeroSet hsub_hi⟩

end

end Papers.arxiv_2305_04378
