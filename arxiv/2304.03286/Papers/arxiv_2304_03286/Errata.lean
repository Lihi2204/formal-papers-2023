module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R Sowinski, Jonathan
   Carroll-Nellenback, Robert N Markwick, Jordi Piñero, Marcelo Gleiser, Artemy Kolchinsky,
   Gourab Ghoshal, Adam Frank, "Semantic Information in a model of Resource Gathering Agents",
   arXiv:2304.03286 (v2), https://arxiv.org/abs/2304.03286, DOI:
   https://doi.org/10.1103/PRXLife.1.023003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03286.Model
public import Papers.arxiv_2304_03286.SensorChannel

/-!
# Source Discrepancy Counterexamples

This module records compiling counterexamples for minor prose/formula typos in `main.tex`
(`arXiv:2304.03286v2`):

1. Section III (`main.tex`, lines 370--377, Eq. (11)): the unweighted prose fuel expression
   $s_0 + \epsilon \mathbb{E}_1[T]$ (omitting the Poisson encounter rate $2vr/\ell_{Re}^2$)
   does not solve $\mu V = s_0 + \epsilon V$ at $V(0) = \frac{s_0/\mu}{1 - v/v^\star}$.
   The rate-weighted identity is proved in `blindForager_fuel_balance_iff`.
2. Appendix B (`main.tex`, line 1295): the literal right-boundary reflection formula
   $x \mapsto L - x$ for $x > L$ yields negative coordinates outside $[0, L]$, whereas the
   reflected coordinate in $[0, L]$ is $2L - x$ (implemented in `reflectCoord`).

## Main declarations

* `Papers.arxiv_2304_03286.blindForager_unweighted_fuel_balance_ne`: counterexample on
  `canonicalForagerParams` in the intermediate velocity regime `v⋆ < v < v^⋆`.
* `Papers.arxiv_2304_03286.rightBoundary_literal_neg`: shows `L - x < 0` when `L < x`, while
  `(reflectCoord L x n).1 ∈ Set.Icc 0 L` for `x ∈ Set.Ioc L (2 * L)`.

## Source correspondence

* `main.tex`, Section III (lines 370--377, Eq. (11)) and Appendix B (line 1295); see also
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_03286

/-- On `canonicalForagerParams` (which lies strictly inside the intermediate regime
`v⋆ < v < v^⋆` and has initial fuel `s₀ = S / 2 = 2 > 0`), the unweighted prose fuel balance
`μ * V = s₀ + ε * V` fails at `V = blindForagerMinimalViability p s₀`, whereas the
rate-weighted balance `μ * V = s₀ + ε * (2 * v * r / ℓ_Re²) * V` holds by
`blindForager_fuel_balance_iff`. -/
theorem blindForager_unweighted_fuel_balance_ne :
    let p := canonicalForagerParams
    let s₀ : ℝ := p.S / 2
    let V := blindForagerMinimalViability p s₀
    lowerCriticalVelocity p < p.v ∧
      p.v < upperCriticalVelocity p ∧
      p.μ * V ≠ s₀ + p.ε * V := by
  dsimp only
  have hℓ : (eqResourceSpacing canonicalForagerParams) ^ 2 = 1 := by
    rw [eqResourceSpacing_sq]
    simp
  have hv_low : lowerCriticalVelocity canonicalForagerParams = 1 / 8 := by
    rw [lowerCriticalVelocity_def, hℓ]
    simp
    norm_num
  have hv_high : upperCriticalVelocity canonicalForagerParams = 1 / 2 := by
    rw [upperCriticalVelocity_def, hℓ]
    simp
  have hV : blindForagerMinimalViability canonicalForagerParams
      (canonicalForagerParams.S / 2) = 4 := by
    rw [blindForagerMinimalViability_def, hv_high]
    simp
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hv_low]
    simp
    norm_num
  · rw [hv_high]
    simp
    norm_num
  · rw [hV]
    simp

/-- For `0 ≤ L` and `L < x ≤ 2 * L`, the literal Appendix B formula `L - x` lies strictly below
`0` (outside `[0, L]`), whereas the reflected coordinate `(reflectCoord L x n).1 = 2 * L - x`
lies in `[0, L]`. -/
theorem rightBoundary_literal_neg {L x n : ℝ} (hL : 0 ≤ L) (hLx : L < x) (hx2L : x ≤ 2 * L) :
    L - x < 0 ∧ (reflectCoord L x n).1 ∈ Set.Icc 0 L := by
  refine ⟨by linarith, ?_⟩
  rw [reflectCoord_of_gt hL hLx]
  constructor <;> linarith

end Papers.arxiv_2304_03286
