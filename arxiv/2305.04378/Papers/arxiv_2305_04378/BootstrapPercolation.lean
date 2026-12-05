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

public import Papers.arxiv_2305_04378.BootstrapLower
public import Papers.arxiv_2305_04378.BootstrapUpper
public import Papers.arxiv_2305_04378.PrelimBounds

/-!
# Bootstrap Percolation Pure Critical Power

This module assembles the pure critical power theorem for threshold-$r$
cross-neighborhood bootstrap percolation ($r \ge 1$, range $\rho \ge r$) under standard Lean
axioms by combining:

- `isPureCriticalPower_bootstrapZeroSet_one` (`PrelimBounds`) for $r = 1$ ($\hat{m} = 0$,
  $\gamma_c = 1/2$),
- `stochLe_crossOriginHitTime_bootstrapZeroSet` (`BootstrapUpper`) for
  $r \ge 2$, and
- `stochGe_crossOriginHitTime_bootstrapZeroSet` (`BootstrapLower`) for
  $r \ge 2$.

## Main declarations

- `Papers.arxiv_2305_04378.stochAsymp_crossOriginHitTime_bootstrapZeroSet`,
- `Papers.arxiv_2305_04378.thm_bp`,
- `Papers.arxiv_2305_04378.thm_bp_of_isSupercriticalCrossRange`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{thm-bp}` (lines 456–466, proof at lines 1381–1384): pure critical power
  $\gamma_c = \frac{(\hat{m} + 1)(2r - \hat{m})}{2(\hat{m} + 2)}$ where
  $\hat{m} = \left\lceil \frac{\sqrt{9 + 8r} - 5}{2} \right\rceil$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open ProbabilityTheory
open scoped ENNReal unitInterval

/-- Tight hitting-time scaling $T \asymp p^{-\gamma_c(r)}$ for threshold-$r$ cross-neighborhood
bootstrap percolation with $1 \le r \le \rho$. -/
theorem stochAsymp_crossOriginHitTime_bootstrapZeroSet {r ρ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ) :
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (bootstrapZeroSet r) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-bootstrapGamma r)) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [bootstrapGamma_one]
    exact ((isPureCriticalPower_def ..).mp (isPureCriticalPower_bootstrapZeroSet_one hρ)).2
  · rw [stochAsymp_def]
    exact ⟨stochLe_crossOriginHitTime_bootstrapZeroSet hr2 hρ,
      stochGe_crossOriginHitTime_bootstrapZeroSet hr2 (by omega)⟩

/-- **`\label{thm-bp}`**: For threshold-$r$ cross-neighborhood bootstrap percolation with
$1 \le r \le \rho$, let $\hat{m} = \left\lceil \frac{\sqrt{9 + 8r} - 5}{2} \right\rceil$
(`bootstrapMHat r`). Then $\gamma_c = \frac{(\hat{m} + 1)(2r - \hat{m})}{2(\hat{m} + 2)}$
(`bootstrapGamma r`) is the pure critical power. -/
theorem thm_bp {r ρ : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ) :
    IsPureCriticalPower (bootstrapZeroSet r) ρ (bootstrapGamma r) :=
  isPureCriticalPower_of_stochAsymp (bootstrapGamma_pos hr)
    (stochAsymp_crossOriginHitTime_bootstrapZeroSet hr hρ)

/-- **`\label{thm-bp}` (supercritical-range form)**: restated directly in terms of
`IsSupercriticalCrossRange (bootstrapZeroSet r) ρ`. -/
theorem thm_bp_of_isSupercriticalCrossRange {r ρ : ℕ} (hr : 1 ≤ r)
    (hρ : IsSupercriticalCrossRange (bootstrapZeroSet r) ρ) :
    IsPureCriticalPower (bootstrapZeroSet r) ρ (bootstrapGamma r) :=
  thm_bp hr (isSupercriticalCrossRange_bootstrapZeroSet.mp hρ)

end Papers.arxiv_2305_04378
