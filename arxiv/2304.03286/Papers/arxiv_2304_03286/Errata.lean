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
# Source Discrepancy Counterexample for Unweighted Blind-Forager Fuel Balance

This module records a compiling counterexample on `canonicalForagerParams` showing that the
unweighted prose fuel expression $s_0 + \epsilon \mathbb{E}_1[T]$ in Section III
(`main.tex`, lines 352--360, omitting the Poisson encounter rate $2vr/\ell_{Re}^2$) does not solve
$\mu V = s_0 + \epsilon V$ at the minimal viability $V(0) = \frac{s_0/\mu}{1 - v/v^\star}$
(Eq. (10)).
The rate-weighted identity $\mu V = s_0 + \epsilon (2vr/\ell_{Re}^2) V$ is proved in
`Papers.arxiv_2304_03286.blindForager_fuel_balance_iff`.

## Main declarations

* `Papers.arxiv_2304_03286.blindForager_unweighted_fuel_balance_ne`: counterexample on
  `canonicalForagerParams` in the intermediate velocity regime `v⋆ < v < v^⋆`.

## Source correspondence

* `main.tex`, Section III (lines 352--360, Eq. (10)); see also `README.md#formalization-notes`.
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

end Papers.arxiv_2304_03286
