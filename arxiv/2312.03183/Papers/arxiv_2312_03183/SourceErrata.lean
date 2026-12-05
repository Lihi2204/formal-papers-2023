module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Takata, Aoto Takahashi, "Note on
   the summational invariant and corresponding local Maxwellian for the Enskog equation",
   arXiv:2312.03183, https://arxiv.org/abs/2312.03183, DOI: https://doi.org/10.3934/krm.2023040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03183.FarFieldAsymptotics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Formalization Notes Verification for `arXiv:2312.03183`

This module provides a compiling counterexample and sharp repair for a coefficient discrepancy in
the compiled LaTeX source of Shigeru Takata and Aoto Takahashi, *Note on the summational invariant
and corresponding local Maxwellian for the Enskog equation* (`arXiv:2312.03183`,
`Note20231128.tex`, Section 5, line 980).

## Main declarations

* `paperFarFieldAsymptoticCoeff`: the asymptotic quadratic coefficient $C \omega^2 / (2 R T)$
  printed on line 980 of `Note20231128.tex`.
* `trueFarFieldAsymptoticCoeff`: the exact quadratic coefficient
  $3 m \omega^2 / (8 \pi \sigma^3 R T)$.
* `farFieldCoeff_counterexample`: concrete unit-parameter witness
  ($\sigma = m = R = T = \omega = C = 1$) satisfying all standing hypotheses of the paper for which
  `lambertWRadialProfile 1 1 1 1 1 1 P / P ^ 2` converges to `3 / (8 * Real.pi)` rather than
  `paperFarFieldAsymptoticCoeff 1 1 1 1 = 1 / 2`.
* `paperFarFieldAsymptoticCoeff_eq_true_iff`: exact characterization showing that the printed
  asymptotic coefficient agrees with the true limit if and only if $C = 3 m / (4 \pi \sigma^3)$.

## Source correspondence

* `Note20231128.tex` (`arXiv:2312.03183`, line 980):
  discrepancy in the far-field quadratic coefficient of `\eqref{eq:LW}` as $P \to \infty$.

## Formalization Notes

* Line 980 of `Note20231128.tex` (`arXiv:2312.03183`) states $\rho(P) \approx [C\omega^2/(2RT)]P^2$
  as $P \to \infty$; `farFieldCoeff_counterexample` exhibits a concrete parameter choice where the
  limit is $3/(8\pi) \ne 1/2$, and `tendsto_lambertWRadialProfile_div_sq` establishes the repaired
  asymptotic limit $\frac{3 m \omega^2}{8 \pi \sigma^3 R T}$.
-/

public section

noncomputable section

open Filter Real
open scoped Topology

namespace Papers.arxiv_2312_03183

/-- The quadratic far-field coefficient $C \omega^2 / (2 R T)$ printed in `Note20231128.tex`
(`arXiv:2312.03183`, line 980). -/
def paperFarFieldAsymptoticCoeff (R T ω C : ℝ) : ℝ :=
  C * ω ^ 2 / (2 * R * T)

/-- Definitional unfolding of `paperFarFieldAsymptoticCoeff`. -/
theorem paperFarFieldAsymptoticCoeff_def (R T ω C : ℝ) :
    paperFarFieldAsymptoticCoeff R T ω C = C * ω ^ 2 / (2 * R * T) := by rfl

/-- The true quadratic far-field coefficient $3 m \omega^2 / (8 \pi \sigma^3 R T)$ of
`lambertWRadialProfile`. -/
def trueFarFieldAsymptoticCoeff (σ m R T ω : ℝ) : ℝ :=
  3 * m * ω ^ 2 / (8 * Real.pi * σ ^ 3 * R * T)

/-- Definitional unfolding of `trueFarFieldAsymptoticCoeff`. -/
theorem trueFarFieldAsymptoticCoeff_def (σ m R T ω : ℝ) :
    trueFarFieldAsymptoticCoeff σ m R T ω = 3 * m * ω ^ 2 / (8 * Real.pi * σ ^ 3 * R * T) := by
  rfl

/-- For positive physical parameters $\sigma, m, R, T, C > 0$ and $\omega \ne 0$, the printed
coefficient $C \omega^2 / (2 R T)$ equals the true limit $3 m \omega^2 / (8 \pi \sigma^3 R T)$ if
and only if $C = 3 m / (4 \pi \sigma^3)$. -/
theorem paperFarFieldAsymptoticCoeff_eq_true_iff {σ m R T ω C : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (hT : 0 < T) (hω : ω ≠ 0) :
    paperFarFieldAsymptoticCoeff R T ω C = trueFarFieldAsymptoticCoeff σ m R T ω ↔
      C = 3 * m / (4 * Real.pi * σ ^ 3) := by
  rw [paperFarFieldAsymptoticCoeff_def, trueFarFieldAsymptoticCoeff_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  constructor
  · intro h
    field_simp [hσ.ne', hR.ne', hT.ne', hpi, hω2] at h ⊢
    linarith
  · rintro rfl
    field_simp [hσ.ne', hR.ne', hT.ne', hpi]
    ring

/-- Concrete counterexample to the far-field asymptotic coefficient in `Note20231128.tex`
(`arXiv:2312.03183`, line 980): for $\sigma = m = R = T = \omega = C = 1$, all standing hypotheses
hold, the true limit is $3 / (8\pi)$, and $3 / (8\pi) \ne 1 / 2 = C \omega^2 / (2 R T)$. -/
theorem farFieldCoeff_counterexample :
    Tendsto (fun P : ℝ ↦ lambertWRadialProfile 1 1 1 1 1 1 P / P ^ 2)
      atTop (𝓝 (trueFarFieldAsymptoticCoeff 1 1 1 1 1)) ∧
    trueFarFieldAsymptoticCoeff 1 1 1 1 1 ≠ paperFarFieldAsymptoticCoeff 1 1 1 1 := by
  refine ⟨?_, ?_⟩
  · simpa [trueFarFieldAsymptoticCoeff_def] using
      tendsto_lambertWRadialProfile_div_sq zero_lt_one zero_lt_one zero_lt_one zero_lt_one
        one_ne_zero zero_lt_one
  · rw [trueFarFieldAsymptoticCoeff_def, paperFarFieldAsymptoticCoeff_def]
    intro h
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi0] at h
    linarith

end Papers.arxiv_2312_03183
