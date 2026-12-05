module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.MainTheorems

/-!
# Headline Forms of Corollary 1 (`arXiv:2310.04544v1`)

Exports the headline forms of **Corollary 1** (`\label{cor:1}`, `\eqref{eq:2.8}`,
`main.tex:258–260`) from `MainTheorems.lean`, conditional on `LindelofHypothesis` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2310_04544

/-- **Corollary 1** (`\label{cor:1}`, exponent form):
Assuming the Lindelöf Hypothesis (`LH`), `A(σ) = 0` for every `σ > 3/4`. -/
public theorem corollary_1_exponent (hLH : LindelofHypothesis) {σ : ℝ} (hσ : 3 / 4 < σ) :
    densityExponent σ = 0 :=
  corollary_1_exponent_of_lh hLH hσ

/-- **Corollary 1** (`\label{cor:1}`, `\eqref{eq:2.8}`):
Assuming the Lindelöf Hypothesis (`LH`), `N(σ, T) ≪_ε T^ε` for all `σ > 3/4` and `ε > 0`. -/
public theorem corollary_1 (hLH : LindelofHypothesis) {σ : ℝ} (hσ : 3 / 4 < σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaZeroCountBox σ T : ℝ) ≤ C * T ^ ε :=
  corollary_1_of_lh hLH hσ hε

end Papers.arxiv_2310_04544
