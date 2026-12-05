module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2306_05765.AveragedSteps
public import Papers.arxiv_2306_05765.GammaTrapezoid
public import Papers.arxiv_2306_05765.PerturbedSystem

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Jump of Slow Variables at Crossing the Separatrices

Formalization of Sections 3.2–3.6 of Anatoly Neishtadt, "On change of slow variables at crossing
the separatrices" (`arXiv:2306.05765`), establishing in Lean with standard Lean axioms:

1. **Combined expansions and main jump formula** (Sections 3.2–3.5):
   exact identities for `outerCombinedZ₀`, `passageDeltaZ`, `innerCombinedZ₀'`, equivalence
   `slowVarJumpRaw_eq_slowVarJump` (`\eqref{for_jump_0} = \eqref{z_3i}`), finite-$N$ remainder
   decomposition `asymptotic_jump_finite_N_eq`, and the $(N_{\mathrm{out}}, N_{\mathrm{in}}) \to
   (\infty, \infty)$ derivation `tendsto_asymptotic_jump_derivation`.
2. **Shift of slow time** (Section 3.6):
   canonical augmentation `PerturbedHamSystem.withSlowTime` ($\dot\tau = \varepsilon$) and
   specialization of `slowVarJump` to `slowTimeShift` (`\eqref{tau_3i}`).

## Main declarations

- `Papers.arxiv_2306_05765.outerCombinedZ₀`, `outerCombinedZ₀Simplified`,
  `outerCombinedZ₀_eq_simplified`, `passageEnergy'`, `passageDeltaZ`,
  `crossingParamFromOuter`, `crossingParam_rel`, `innerCombinedZ₀'`, `innerCombinedZ₀'Mid`,
  `innerCombinedZ₀'Simplified`: Section 3.2–3.4 combined formulas.
- `Papers.arxiv_2306_05765.slowVarJumpRaw`, `slowVarJump`, `slowVarJumpRaw_eq_slowVarJump`,
  `finiteNJumpApprox`, `asymptotic_jump_finite_N_eq`, `tendsto_asymptotic_jump_derivation`: main
  jump formula theorems.
- `Papers.arxiv_2306_05765.PerturbedHamSystem.withSlowTime`, `slowTimeShift`,
  `slowVarJump_withSlowTime_last`: Section 3.6 slow-time shift specialization.

## Source correspondence

From `slow_jump.tex`, Section 3:
- Section 3.2 (`\label{approaching}`, `\eqref{combined_outer}`): `outerCombinedZ₀`,
  `outerCombinedZ₀Simplified`, `outerCombinedZ₀_eq_simplified`.
- Section 3.3 (`\label{passage}`, `\eqref{combined_passage}`): `passageEnergy'`, `passageDeltaZ`,
  `crossingParamFromOuter`, `crossingParam_rel`.
- Section 3.4 (`\label{departure}`, `\eqref{combined_inner}`): `innerCombinedZ₀'`,
  `innerCombinedZ₀'Mid`, `innerCombinedZ₀'Simplified`, `innerCombinedZ₀'_eq_simplified`.
- Section 3.5 (`\label{jump_1}`, `\eqref{for_jump_0}`, `\eqref{z_3i}`): `slowVarJumpRaw`,
  `slowVarJump`, `slowVarJumpRaw_eq_slowVarJump`, `tendsto_asymptotic_jump_derivation`.
- Section 3.6 (`\label{jump_t}`, `\eqref{tau_3i}`): `PerturbedHamSystem.withSlowTime`,
  `slowTimeShift`, `slowVarJump_withSlowTime_last`.

## Formalization Notes

- Section 3.2(b): omitted $\varepsilon$ in $\xi_3 = h_0 / (\varepsilon\Theta_3)$, corrected in
  `outerCombinedZ₀` and `outerCombinedZ₀Simplified` (see `README.md#formalization-notes`).
- Minor typographical misprints ($\hat z_n$ for $\hat z_N$, omitted `+` in `\eqref{for_jump_0}`,
  and omitted closing parenthesis in `\eqref{z_3i}`/`\eqref{tau_3i}`) are corrected directly in
  the definitions.
-/

@[expose] public section

namespace Papers.arxiv_2306_05765

open Filter Topology

/-! ### Combined outer, passage, inner expansions and the main jump formula -/

section CombinedJumpFormula

variable {d : ℕ}

/-- Combined outer ($G_3$) formula for $z_0 - \hat z_{3,*}$ combining Steps (a)–(d) before
cancelling $\ln h_N$ and $\xi_3\ln\xi_3$. -/
noncomputable def outerCombinedZ₀ (ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ : ℝ)
    (fzC A₁ A₂ A₃ : EuclideanSpace ℝ (Fin d)) (h₀ hN : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let ξ₃ := h₀ / (ε * Θ₃)
  let θ₁ := Θ₁ / Θ₃
  let θ₂ := Θ₂ / Θ₃
  outerStepA a b₃ Θ₃ fzC A₃ h₀ +
    (ε * a * (1 / 2 * (θ₂ - θ₁) * (Real.log hN - Real.log h₀) +
      doubleLoopTrapLimit ξ₃ θ₁ θ₂)) • fzC +
    outerStepC ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ hN + (ε / 4) • (A₁ - A₂)

/-- Definitional equality for `outerCombinedZ₀`. -/
lemma outerCombinedZ₀_def (ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ : ℝ)
    (fzC A₁ A₂ A₃ : EuclideanSpace ℝ (Fin d)) (h₀ hN : ℝ) :
    outerCombinedZ₀ ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ fzC A₁ A₂ A₃ h₀ hN =
      let ξ₃ := h₀ / (ε * Θ₃)
      let θ₁ := Θ₁ / Θ₃
      let θ₂ := Θ₂ / Θ₃
      outerStepA a b₃ Θ₃ fzC A₃ h₀ +
        (ε * a * (1 / 2 * (θ₂ - θ₁) * (Real.log hN - Real.log h₀) +
          doubleLoopTrapLimit ξ₃ θ₁ θ₂)) • fzC +
        outerStepC ε a b₁ b₂ Θ₁ Θ₂ Θ₃ d₃ fzC A₃ hN + (ε / 4) • (A₁ - A₂) := rfl

/-- Simplified outer ($G_3$) formula for $z_0 - \hat z_{3,*}$ after cancelling $\ln h_N$ and
$\xi_3\ln \xi_3$. -/
noncomputable def outerCombinedZ₀Simplified (ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ : ℝ)
    (fzC A₁ A₂ A₃ : EuclideanSpace ℝ (Fin d)) (h₀ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let ξ₃ := h₀ / (ε * Θ₃)
  let θ₁ := Θ₁ / Θ₃
  let θ₂ := Θ₂ / Θ₃
  (-(1 / Θ₃)) • ((-2 * a * h₀ * Real.log (ε * Θ₃) + b₃ * h₀) • fzC + h₀ • A₃) +
    (2 * ε * a * (-1 / 2 * Real.log (2 * Real.pi / (Real.Gamma ξ₃ * Real.Gamma (ξ₃ + θ₁))) +
      1 / 2 * θ₂ * Real.log ξ₃)) • fzC -
    (ε * a / 2 * (θ₂ - θ₁) * Real.log h₀) • fzC -
    (ε / 2 * ((θ₁ * b₂ - θ₂ * b₁) + 2 * d₃ / Θ₃)) • fzC +
    (ε / 4 * (θ₂ - θ₁)) • A₃ + (ε / 4) • (A₁ - A₂)

/-- Definitional equality for `outerCombinedZ₀Simplified`. -/
lemma outerCombinedZ₀Simplified_def (ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ : ℝ)
    (fzC A₁ A₂ A₃ : EuclideanSpace ℝ (Fin d)) (h₀ : ℝ) :
    outerCombinedZ₀Simplified ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ fzC A₁ A₂ A₃ h₀ =
      let ξ₃ := h₀ / (ε * Θ₃)
      let θ₁ := Θ₁ / Θ₃
      let θ₂ := Θ₂ / Θ₃
      (-(1 / Θ₃)) • ((-2 * a * h₀ * Real.log (ε * Θ₃) + b₃ * h₀) • fzC + h₀ • A₃) +
        (2 * ε * a * (-1 / 2 * Real.log (2 * Real.pi / (Real.Gamma ξ₃ * Real.Gamma (ξ₃ + θ₁))) +
          1 / 2 * θ₂ * Real.log ξ₃)) • fzC -
        (ε * a / 2 * (θ₂ - θ₁) * Real.log h₀) • fzC -
        (ε / 2 * ((θ₁ * b₂ - θ₂ * b₁) + 2 * d₃ / Θ₃)) • fzC +
        (ε / 4 * (θ₂ - θ₁)) • A₃ + (ε / 4) • (A₁ - A₂) := rfl

/-- Exact cancellation of $\ln h_N$, $h_0$, and $\xi_3\ln\xi_3$ equating `outerCombinedZ₀` and
`outerCombinedZ₀Simplified` for positive $\varepsilon, \Theta_3, h_0$. -/
theorem outerCombinedZ₀_eq_simplified {ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ h₀ : ℝ}
    (hε : 0 < ε) (hΘ₃ : 0 < Θ₃) (hh₀ : 0 < h₀) (fzC A₁ A₂ A₃ : EuclideanSpace ℝ (Fin d))
    {hN : ℝ} (hhN : 0 < hN) :
    outerCombinedZ₀ ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ fzC A₁ A₂ A₃ h₀ hN =
      outerCombinedZ₀Simplified ε a b₁ b₂ b₃ Θ₁ Θ₂ Θ₃ d₃ fzC A₁ A₂ A₃ h₀ := by
  have hlog : Real.log h₀ = Real.log (ε * Θ₃) + Real.log (h₀ / (ε * Θ₃)) := by
    rw [← Real.log_mul (mul_pos hε hΘ₃).ne' (div_pos hh₀ (mul_pos hε hΘ₃)).ne']
    congr 1; field_simp [hε.ne', hΘ₃.ne']
  have hlogN : Real.log hN = Real.log h₀ + Real.log (hN / h₀) := by
    rw [← Real.log_mul hh₀.ne' (div_pos hhN hh₀).ne', mul_div_cancel₀ _ hh₀.ne']
  ext k
  simp only [outerCombinedZ₀_def, outerCombinedZ₀Simplified_def, outerStepA_apply, outerStepC_apply,
    doubleLoopTrapLimit_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hlog, hlogN]; field_simp [hΘ₃.ne']; ring

/-- Inner entry energy $h_0' = h_0 - \varepsilon\Theta_i$ across the separatrix passage. -/
def passageEnergy' (h₀ ε Θᵢ : ℝ) : ℝ := h₀ - ε * Θᵢ

/-- Definitional equality for `passageEnergy'`. -/
lemma passageEnergy'_def (h₀ ε Θᵢ : ℝ) :
    passageEnergy' h₀ ε Θᵢ = h₀ - ε * Θᵢ := rfl

/-- Pointwise evaluation of `passageEnergy'`. -/
@[simp, grind =]
lemma passageEnergy'_apply (h₀ ε Θᵢ : ℝ) :
    passageEnergy' h₀ ε Θᵢ = h₀ - ε * Θᵢ := rfl

/-- Change of slow variables $z_0' - z_0$ across the separatrix passage in $G_i$. -/
noncomputable def passageDeltaZ (ε a bᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (h₀ h₀' : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ε • ((-(a / 2) * Real.log h₀ - (a / 2) * Real.log (-h₀') + bᵢ) • fzC + Aᵢ)

/-- Definitional equality for `passageDeltaZ`. -/
lemma passageDeltaZ_def (ε a bᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (h₀ h₀' : ℝ) :
    passageDeltaZ ε a bᵢ fzC Aᵢ h₀ h₀' =
      ε • ((-(a / 2) * Real.log h₀ - (a / 2) * Real.log (-h₀') + bᵢ) • fzC + Aᵢ) := rfl

/-- Pointwise evaluation of `passageDeltaZ`. -/
@[simp, grind =]
lemma passageDeltaZ_apply (ε a bᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (h₀ h₀' : ℝ) :
    passageDeltaZ ε a bᵢ fzC Aᵢ h₀ h₀' =
      ε • ((-(a / 2) * Real.log h₀ - (a / 2) * Real.log (-h₀') + bᵢ) • fzC + Aᵢ) := rfl

/-- Crossing parameter $\xi_i = 1 - (\Theta_3 / \Theta_i)\xi_3$ determined from $\xi_3$. -/
noncomputable def crossingParamFromOuter (Θᵢ Θ₃ ξ₃ : ℝ) : ℝ := 1 - (Θ₃ / Θᵢ) * ξ₃

/-- Definitional equality for `crossingParamFromOuter`. -/
lemma crossingParamFromOuter_def (Θᵢ Θ₃ ξ₃ : ℝ) :
    crossingParamFromOuter Θᵢ Θ₃ ξ₃ = 1 - (Θ₃ / Θᵢ) * ξ₃ := rfl

/-- Pointwise evaluation of `crossingParamFromOuter`. -/
@[simp, grind =]
lemma crossingParamFromOuter_apply (Θᵢ Θ₃ ξ₃ : ℝ) :
    crossingParamFromOuter Θᵢ Θ₃ ξ₃ = 1 - (Θ₃ / Θᵢ) * ξ₃ := rfl

/-- Exact crossing-parameter duality $\xi_3 = \theta_{i3}(1 - \xi_i)$ and passage relation
$-h_0' / (\varepsilon\Theta_i) = \xi_i$. -/
theorem crossingParam_rel {ε Θᵢ Θ₃ ξ₃ : ℝ} (hε : ε ≠ 0) (hΘᵢ : Θᵢ ≠ 0) (hΘ₃ : Θ₃ ≠ 0) :
    (Θᵢ / Θ₃) * (1 - crossingParamFromOuter Θᵢ Θ₃ ξ₃) = ξ₃ ∧
      (-passageEnergy' (ε * Θ₃ * ξ₃) ε Θᵢ) / (ε * Θᵢ) = crossingParamFromOuter Θᵢ Θ₃ ξ₃ :=
  ⟨by simp only [crossingParamFromOuter_apply]; field_simp [hΘᵢ, hΘ₃]; ring,
    by simp only [passageEnergy'_apply, crossingParamFromOuter_apply]; field_simp [hε, hΘᵢ]; ring⟩

/-- Combined inner ($G_i$) formula for $z_0' - \hat z_{i,*}$ in terms of entry energy $h_0'$. -/
noncomputable def innerCombinedZ₀' (ε a bᵢ Θᵢ dᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (h₀' : ℝ) : EuclideanSpace ℝ (Fin d) :=
  innerStepA a bᵢ Θᵢ fzC Aᵢ h₀' +
    (-ε * a * singleLoopTrapLimit ((-h₀') / (ε * Θᵢ))) • fzC + innerStepC ε Θᵢ dᵢ fzC

/-- Definitional equality for `innerCombinedZ₀'`. -/
lemma innerCombinedZ₀'_def (ε a bᵢ Θᵢ dᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (h₀' : ℝ) :
    innerCombinedZ₀' ε a bᵢ Θᵢ dᵢ fzC Aᵢ h₀' =
      innerStepA a bᵢ Θᵢ fzC Aᵢ h₀' +
        (-ε * a * singleLoopTrapLimit ((-h₀') / (ε * Θᵢ))) • fzC + innerStepC ε Θᵢ dᵢ fzC := rfl

/-- Intermediate inner ($G_i$) formula for $z_0' - \hat z_{i,*}$ in terms of $\xi_i$. -/
noncomputable def innerCombinedZ₀'Mid (ε a bᵢ Θᵢ dᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (ξᵢ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-ε) • ((a * (ξᵢ * Real.log (ε * Θᵢ * ξᵢ) - ξᵢ) - bᵢ * ξᵢ) • fzC) + (ε * ξᵢ) • Aᵢ -
    (ε * a * singleLoopTrapLimit ξᵢ) • fzC + innerStepC ε Θᵢ dᵢ fzC

/-- Definitional equality for `innerCombinedZ₀'Mid`. -/
lemma innerCombinedZ₀'Mid_def (ε a bᵢ Θᵢ dᵢ : ℝ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d))
    (ξᵢ : ℝ) :
    innerCombinedZ₀'Mid ε a bᵢ Θᵢ dᵢ fzC Aᵢ ξᵢ =
      (-ε) • ((a * (ξᵢ * Real.log (ε * Θᵢ * ξᵢ) - ξᵢ) - bᵢ * ξᵢ) • fzC) + (ε * ξᵢ) • Aᵢ -
        (ε * a * singleLoopTrapLimit ξᵢ) • fzC + innerStepC ε Θᵢ dᵢ fzC := rfl

/-- Simplified inner ($G_i$) formula for $z_0' - \hat z_{i,*}$ after expanding the Gamma
trapezoidal limit and cancelling $\xi_i \ln \xi_i$. -/
noncomputable def innerCombinedZ₀'Simplified (ε a bᵢ Θᵢ dᵢ : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (ξᵢ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-ε) • ((a * ξᵢ * Real.log (ε * Θᵢ) - bᵢ * ξᵢ) • fzC) + (ε * ξᵢ) • Aᵢ -
    (ε * a * (-Real.log (Real.sqrt (2 * Real.pi) / Real.Gamma ξᵢ) + 1 / 2 * Real.log ξᵢ)) • fzC +
    innerStepC ε Θᵢ dᵢ fzC

/-- Definitional equality for `innerCombinedZ₀'Simplified`. -/
lemma innerCombinedZ₀'Simplified_def (ε a bᵢ Θᵢ dᵢ : ℝ)
    (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) (ξᵢ : ℝ) :
    innerCombinedZ₀'Simplified ε a bᵢ Θᵢ dᵢ fzC Aᵢ ξᵢ =
      (-ε) • ((a * ξᵢ * Real.log (ε * Θᵢ) - bᵢ * ξᵢ) • fzC) + (ε * ξᵢ) • Aᵢ -
        (ε * a * (-Real.log (Real.sqrt (2 * Real.pi) / Real.Gamma ξᵢ) +
          1 / 2 * Real.log ξᵢ)) • fzC + innerStepC ε Θᵢ dᵢ fzC := rfl

/-- Exact equivalence of `innerCombinedZ₀'`, `innerCombinedZ₀'Mid`, and
`innerCombinedZ₀'Simplified` for $h_0' = -\varepsilon\Theta_i\xi_i$ with $\varepsilon, \Theta_i,
\xi_i > 0$. -/
theorem innerCombinedZ₀'_eq_simplified {ε a bᵢ Θᵢ dᵢ ξᵢ : ℝ} (hε : 0 < ε) (hΘᵢ : 0 < Θᵢ)
    (hξᵢ : 0 < ξᵢ) (fzC Aᵢ : EuclideanSpace ℝ (Fin d)) :
    innerCombinedZ₀' ε a bᵢ Θᵢ dᵢ fzC Aᵢ (-(ε * Θᵢ * ξᵢ)) =
      innerCombinedZ₀'Mid ε a bᵢ Θᵢ dᵢ fzC Aᵢ ξᵢ ∧
    innerCombinedZ₀'Mid ε a bᵢ Θᵢ dᵢ fzC Aᵢ ξᵢ =
      innerCombinedZ₀'Simplified ε a bᵢ Θᵢ dᵢ fzC Aᵢ ξᵢ := by
  have harg : (-(-(ε * Θᵢ * ξᵢ))) / (ε * Θᵢ) = ξᵢ := by field_simp [hε.ne', hΘᵢ.ne']
  have habs : |-(ε * Θᵢ * ξᵢ)| = ε * Θᵢ * ξᵢ := by rw [abs_neg, abs_of_pos (by positivity)]
  have hlog := Real.log_mul (mul_pos hε hΘᵢ).ne' hξᵢ.ne'
  refine ⟨?_, ?_⟩ <;> ext k
  · simp only [innerCombinedZ₀'_def, innerCombinedZ₀'Mid_def, innerStepA_apply, innerStepC_def,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [harg, habs]; field_simp [hΘᵢ.ne']; ring
  · simp only [innerCombinedZ₀'Mid_def, innerCombinedZ₀'Simplified_def, singleLoopTrapLimit_def,
      innerStepC_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlog]; ring

/-- Raw combination of outer, inner, and passage slow-variable expansions before cross-domain
cancellation. -/
noncomputable def slowVarJumpRaw (ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ h₀ h₀' : ℝ)
    (fzC Aᵢ Aⱼ A₃ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  outerCombinedZ₀Simplified ε a bⱼ bᵢ b₃ Θⱼ Θᵢ Θ₃ d₃ fzC Aⱼ Aᵢ A₃ h₀ -
    innerCombinedZ₀'Simplified ε a bᵢ Θᵢ dᵢ fzC Aᵢ ξᵢ +
    passageDeltaZ ε a bᵢ fzC Aᵢ h₀ h₀'

/-- Definitional equality for `slowVarJumpRaw`. -/
lemma slowVarJumpRaw_def (ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ h₀ h₀' : ℝ)
    (fzC Aᵢ Aⱼ A₃ : EuclideanSpace ℝ (Fin d)) :
    slowVarJumpRaw ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ h₀ h₀' fzC Aᵢ Aⱼ A₃ =
      outerCombinedZ₀Simplified ε a bⱼ bᵢ b₃ Θⱼ Θᵢ Θ₃ d₃ fzC Aⱼ Aᵢ A₃ h₀ -
        innerCombinedZ₀'Simplified ε a bᵢ Θᵢ dᵢ fzC Aᵢ ξᵢ +
        passageDeltaZ ε a bᵢ fzC Aᵢ h₀ h₀' := rfl

/-- **Main jump formula** for $\Delta\hat z_* = \hat z_{i,*} - \hat z_{3,*}$ at crossing the
separatrix from $G_3$ to $G_i$ ($i = 1, 2$):
$$\Delta\hat z_* = \varepsilon f_{z,C} a\big(\xi_i - \tfrac{1}{2}\big)
\big(\ln(\varepsilon\Theta_i) - 2\theta_{i3}\ln(\varepsilon\Theta_3)\big) -
\varepsilon a f_{z,C}\ln\frac{(2\pi)^{3/2}}{\Gamma(\xi_i)\Gamma(\theta_{i3}(1-\xi_i))
\Gamma(1-\theta_{i3}\xi_i)} -
\varepsilon f_{z,C}\big(\xi_i - \tfrac{1}{2}\big)(b_i - \theta_{i3} b_3) -
\varepsilon\big(\xi_i - \tfrac{1}{2}\big)(A_i - \theta_{i3} A_3) +
\varepsilon\frac{f_{z,C}}{\Theta_i}(d_i - \theta_{i3} d_3).$$ -/
noncomputable def slowVarJump (ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ)
    (fzC Aᵢ A₃ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let θᵢ₃ := Θᵢ / Θ₃
  (ε * a * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃))) • fzC -
    (ε * a * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
      (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ)))) • fzC -
    (ε * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃)) • fzC -
    (ε * (ξᵢ - 1 / 2)) • (Aᵢ - θᵢ₃ • A₃) +
    (ε / Θᵢ * (dᵢ - θᵢ₃ * d₃)) • fzC

/-- Definitional equality for `slowVarJump`. -/
lemma slowVarJump_def (ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ)
    (fzC Aᵢ A₃ : EuclideanSpace ℝ (Fin d)) :
    slowVarJump ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ A₃ =
      let θᵢ₃ := Θᵢ / Θ₃
      (ε * a * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃))) • fzC -
        (ε * a * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
          (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ)))) • fzC -
        (ε * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃)) • fzC -
        (ε * (ξᵢ - 1 / 2)) • (Aᵢ - θᵢ₃ • A₃) +
        (ε / Θᵢ * (dᵢ - θᵢ₃ * d₃)) • fzC := rfl

private lemma log_gamma_combo {θᵢ₃ θⱼ₃ ξᵢ ξ₃ : ℝ} (hξᵢ₀ : 0 < ξᵢ) (hξᵢ₁ : ξᵢ < 1)
    (hθᵢ : 0 < θᵢ₃) (hθⱼ : 0 < θⱼ₃) (hθsum : θᵢ₃ + θⱼ₃ = 1) (hξ₃ : ξ₃ = θᵢ₃ * (1 - ξᵢ)) :
    Real.log (2 * Real.pi / (Real.Gamma ξ₃ * Real.Gamma (ξ₃ + θⱼ₃))) +
        Real.log (Real.sqrt (2 * Real.pi) / Real.Gamma ξᵢ) =
      Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
        (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) := by
  have hξ₃_pos : 0 < ξ₃ := by rw [hξ₃]; exact mul_pos hθᵢ (sub_pos.mpr hξᵢ₁)
  have hsum_eq : ξ₃ + θⱼ₃ = 1 - θᵢ₃ * ξᵢ := by rw [hξ₃]; linarith
  have hG1 := Real.Gamma_pos_of_pos hξᵢ₀
  have hG2 := Real.Gamma_pos_of_pos hξ₃_pos
  have hG3 := Real.Gamma_pos_of_pos (by linarith : 0 < ξ₃ + θⱼ₃)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi
  have hrpow : (2 * Real.pi) ^ (3 / 2 : ℝ) = (2 * Real.pi) * Real.sqrt (2 * Real.pi) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpi, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [← hξ₃, ← hsum_eq, hrpow, Real.log_div hpi.ne' (mul_pos hG2 hG3).ne',
    Real.log_div hsqrt.ne' hG1.ne', Real.log_div (mul_pos hpi hsqrt).ne'
      (mul_pos (mul_pos hG1 hG2) hG3).ne', Real.log_mul hpi.ne' hsqrt.ne',
    Real.log_mul hG2.ne' hG3.ne', Real.log_mul (mul_pos hG1 hG2).ne' hG3.ne',
    Real.log_mul hG1.ne' hG2.ne']
  ring

/-- **Main algebraic simplification theorem**: under the separatrix relations
$\Theta_3 = \Theta_i + \Theta_j$, $b_3 = b_i + b_j$, $A_3 = A_i + A_j$, and
$\xi_3 = \theta_{i3}(1 - \xi_i)$ with $0 < \xi_i < 1$, `slowVarJumpRaw` simplifies identically
to `slowVarJump`. -/
theorem slowVarJumpRaw_eq_slowVarJump {ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ ξ₃ h₀ h₀' : ℝ}
    (fzC Aᵢ Aⱼ A₃ : EuclideanSpace ℝ (Fin d))
    (hε : 0 < ε) (hΘᵢ : 0 < Θᵢ) (hΘⱼ : 0 < Θⱼ) (hΘ₃ : Θ₃ = Θᵢ + Θⱼ)
    (hb₃ : b₃ = bᵢ + bⱼ) (hA₃ : A₃ = Aᵢ + Aⱼ) (hξᵢ₀ : 0 < ξᵢ) (hξᵢ₁ : ξᵢ < 1)
    (hξ₃ : ξ₃ = Θᵢ / Θ₃ * (1 - ξᵢ)) (hh₀ : h₀ = ε * Θ₃ * ξ₃) (hh₀' : h₀' = -(ε * Θᵢ * ξᵢ)) :
    slowVarJumpRaw ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ h₀ h₀' fzC Aᵢ Aⱼ A₃ =
      slowVarJump ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ A₃ := by
  have hΘ₃_pos : 0 < Θ₃ := by linarith
  have hξ₃_pos : 0 < ξ₃ := by rw [hξ₃]; exact mul_pos (div_pos hΘᵢ hΘ₃_pos) (sub_pos.mpr hξᵢ₁)
  have hθsum : Θᵢ / Θ₃ + Θⱼ / Θ₃ = 1 := by rw [← add_div, ← hΘ₃, div_self hΘ₃_pos.ne']
  have hlogG := log_gamma_combo hξᵢ₀ hξᵢ₁ (div_pos hΘᵢ hΘ₃_pos) (div_pos hΘⱼ hΘ₃_pos)
    hθsum hξ₃
  have hlog_h0 : Real.log h₀ = Real.log (ε * Θ₃) + Real.log ξ₃ := by
    rw [hh₀, Real.log_mul (mul_pos hε hΘ₃_pos).ne' hξ₃_pos.ne']
  have hlog_h0' : Real.log (-h₀') = Real.log (ε * Θᵢ) + Real.log ξᵢ := by
    rw [hh₀', neg_neg, Real.log_mul (mul_pos hε hΘᵢ).ne' hξᵢ₀.ne']
  have hξ_arg : h₀ / (ε * Θ₃) = ξ₃ := by rw [hh₀]; field_simp [hε.ne', hΘ₃_pos.ne']
  have hA_eq : Aⱼ = A₃ - Aᵢ := by rw [hA₃]; abel
  have hb_eq : bⱼ = b₃ - bᵢ := by linarith
  have hΘ_eq : Θⱼ = Θ₃ - Θᵢ := by linarith
  have hlogG' : Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) / (Real.Gamma ξᵢ *
      Real.Gamma (Θᵢ / Θ₃ * (1 - ξᵢ)) * Real.Gamma (1 - Θᵢ / Θ₃ * ξᵢ))) =
      Real.log (2 * Real.pi / (Real.Gamma ξ₃ * Real.Gamma (ξ₃ + (Θ₃ - Θᵢ) / Θ₃))) +
        Real.log (Real.sqrt (2 * Real.pi) / Real.Gamma ξᵢ) := by
    simpa [hΘ_eq] using hlogG.symm
  ext k
  simp only [slowVarJumpRaw_def, slowVarJump_def, outerCombinedZ₀Simplified_def,
    innerCombinedZ₀'Simplified_def, passageDeltaZ_apply, innerStepC_def, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hA_eq]; simp only [PiLp.sub_apply]
  rw [hξ_arg, hlog_h0, hlog_h0', hb_eq, hΘ_eq, hlogG', hh₀, hξ₃]
  field_simp [hΘᵢ.ne', hΘ₃_pos.ne']; ring

/-- Finite-$(N_{\mathrm{out}}, N_{\mathrm{in}})$ assembly of Steps (a)–(d) and passage across the
separatrix. -/
noncomputable def finiteNJumpApprox (ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ : ℝ)
    (fzC Aᵢ Aⱼ A₃ gᵢ g₃ : EuclideanSpace ℝ (Fin d)) (Nout Nin : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  let h₀ := ε * Θ₃ * (Θᵢ / Θ₃ * (1 - ξᵢ))
  let h₀' := -(ε * Θᵢ * ξᵢ)
  let hOut := outerHGrid h₀ ε Θ₃ Nout
  let hIn := innerHGrid h₀' ε Θᵢ Nin
  (outerStepA a b₃ Θ₃ fzC A₃ h₀ +
    ∑ n ∈ Finset.range Nout, (outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
      outerDiscreteDeltaZ ε a b₃ Θⱼ Θ₃ fzC A₃ h₀ n) +
    (ε / Θ₃) • (outerAvgUh1 a bⱼ bᵢ b₃ Θⱼ Θᵢ d₃ hOut •
      (approxPeriod (2 * a) b₃ hOut • fzC + A₃)) +
    ε • outerAvgUz1 a bⱼ bᵢ b₃ Aⱼ Aᵢ g₃ hOut) -
  (innerStepA a bᵢ Θᵢ fzC Aᵢ h₀' +
    ∑ n ∈ Finset.range Nin, (innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n -
      innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n) +
    (ε / Θᵢ) • (innerAvgUh1 a bᵢ dᵢ hIn • (approxPeriod a bᵢ hIn • fzC + Aᵢ)) +
    ε • innerAvgUz1 a bᵢ gᵢ hIn) +
  passageDeltaZ ε a bᵢ fzC Aᵢ h₀ h₀'

/-- Definitional equality for `finiteNJumpApprox`. -/
lemma finiteNJumpApprox_def (ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ : ℝ)
    (fzC Aᵢ Aⱼ A₃ gᵢ g₃ : EuclideanSpace ℝ (Fin d)) (Nout Nin : ℕ) :
    finiteNJumpApprox ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ Aⱼ A₃ gᵢ g₃ Nout Nin =
      let h₀ := ε * Θ₃ * (Θᵢ / Θ₃ * (1 - ξᵢ))
      let h₀' := -(ε * Θᵢ * ξᵢ)
      let hOut := outerHGrid h₀ ε Θ₃ Nout
      let hIn := innerHGrid h₀' ε Θᵢ Nin
      (outerStepA a b₃ Θ₃ fzC A₃ h₀ +
        ∑ n ∈ Finset.range Nout, (outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
          outerDiscreteDeltaZ ε a b₃ Θⱼ Θ₃ fzC A₃ h₀ n) +
        (ε / Θ₃) • (outerAvgUh1 a bⱼ bᵢ b₃ Θⱼ Θᵢ d₃ hOut •
          (approxPeriod (2 * a) b₃ hOut • fzC + A₃)) +
        ε • outerAvgUz1 a bⱼ bᵢ b₃ Aⱼ Aᵢ g₃ hOut) -
      (innerStepA a bᵢ Θᵢ fzC Aᵢ h₀' +
        ∑ n ∈ Finset.range Nin, (innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n -
          innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n) +
        (ε / Θᵢ) • (innerAvgUh1 a bᵢ dᵢ hIn • (approxPeriod a bᵢ hIn • fzC + Aᵢ)) +
        ε • innerAvgUz1 a bᵢ gᵢ hIn) +
      passageDeltaZ ε a bᵢ fzC Aᵢ h₀ h₀' := rfl

/-- Exact finite-$(N_{\mathrm{out}}, N_{\mathrm{in}})$ decomposition separating `slowVarJump` from
the outer and inner Step (b), (c), (d) remainders. -/
theorem asymptotic_jump_finite_N_eq {ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ : ℝ}
    (fzC Aᵢ Aⱼ A₃ gᵢ g₃ : EuclideanSpace ℝ (Fin d))
    (hε : 0 < ε) (hΘᵢ : 0 < Θᵢ) (hΘⱼ : 0 < Θⱼ) (hΘ₃ : Θ₃ = Θᵢ + Θⱼ) (hb₃ : b₃ = bᵢ + bⱼ)
    (hA₃ : A₃ = Aᵢ + Aⱼ) (hξᵢ₀ : 0 < ξᵢ) (hξᵢ₁ : ξᵢ < 1) (Nout Nin : ℕ) :
    let h₀ := ε * Θ₃ * (Θᵢ / Θ₃ * (1 - ξᵢ))
    let h₀' := -(ε * Θᵢ * ξᵢ)
    let hOut := outerHGrid h₀ ε Θ₃ Nout
    let hIn := innerHGrid h₀' ε Θᵢ Nin
    finiteNJumpApprox ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ Aⱼ A₃ gᵢ g₃ Nout Nin -
      slowVarJump ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ A₃ =
      ((∑ n ∈ Finset.range Nout, (outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
          outerDiscreteDeltaZ ε a b₃ Θⱼ Θ₃ fzC A₃ h₀ n)) -
        (ε * a * (1 / 2 * (Θᵢ / Θ₃ - Θⱼ / Θ₃) * (Real.log hOut - Real.log h₀))) • fzC -
        (ε * a * doubleLoopTrapLimit (h₀ / (ε * Θ₃)) (Θⱼ / Θ₃) (Θᵢ / Θ₃)) • fzC) +
      ((ε / Θ₃) • (outerAvgUh1 a bⱼ bᵢ b₃ Θⱼ Θᵢ d₃ hOut •
          (approxPeriod (2 * a) b₃ hOut • fzC + A₃)) -
        outerStepC ε a bⱼ bᵢ Θⱼ Θᵢ Θ₃ d₃ fzC A₃ hOut) +
      (ε • outerAvgUz1 a bⱼ bᵢ b₃ Aⱼ Aᵢ g₃ hOut - (ε / 4) • (Aⱼ - Aᵢ)) -
      ((∑ n ∈ Finset.range Nin, (innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n -
          innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n)) -
        (-ε * a * singleLoopTrapLimit ((-h₀') / (ε * Θᵢ))) • fzC) -
      ((ε / Θᵢ) • (innerAvgUh1 a bᵢ dᵢ hIn • (approxPeriod a bᵢ hIn • fzC + Aᵢ)) -
        innerStepC ε Θᵢ dᵢ fzC) -
      (ε • innerAvgUz1 a bᵢ gᵢ hIn) := by
  intro h₀ h₀' hOut hIn
  have hΘ₃_pos : 0 < Θ₃ := by linarith
  have hh₀_pos : 0 < h₀ := by dsimp only [h₀]; have := sub_pos.mpr hξᵢ₁; positivity
  have hhOut_pos : 0 < hOut := by dsimp only [hOut, outerHGrid_apply]; positivity
  have hout := outerCombinedZ₀_eq_simplified (a := a) (b₁ := bⱼ) (b₂ := bᵢ) (b₃ := b₃) (Θ₁ := Θⱼ)
    (Θ₂ := Θᵢ) (d₃ := d₃) hε hΘ₃_pos hh₀_pos fzC Aⱼ Aᵢ A₃ hhOut_pos
  have hin := innerCombinedZ₀'_eq_simplified (a := a) (bᵢ := bᵢ) (dᵢ := dᵢ) hε hΘᵢ hξᵢ₀ fzC Aᵢ
  have hraw := slowVarJumpRaw_eq_slowVarJump (a := a) (dᵢ := dᵢ) (d₃ := d₃)
    fzC Aᵢ Aⱼ A₃ hε hΘᵢ hΘⱼ hΘ₃ hb₃ hA₃ hξᵢ₀ hξᵢ₁
    (rfl : Θᵢ / Θ₃ * (1 - ξᵢ) = Θᵢ / Θ₃ * (1 - ξᵢ)) (rfl : h₀ = h₀) (rfl : h₀' = h₀')
  rw [← hraw, slowVarJumpRaw_def, ← hout, ← hin.1.trans hin.2]
  simp only [finiteNJumpApprox_def, outerCombinedZ₀_def, innerCombinedZ₀'_def, h₀, h₀', hOut, hIn]
  have hξ_arg : -(-(ε * Θᵢ * ξᵢ)) / (ε * Θᵢ) = ξᵢ := by field_simp [hε.ne', hΘᵢ.ne']
  rw [hξ_arg]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma tendsto_abs_linear_log_nat {c : ℝ} (hc : c ≠ 0) (y₀ : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) (b : ℝ) :
    Tendsto (fun N : ℕ ↦ |c * Real.log (y₀ + (N : ℝ) * Δ) + b|) atTop atTop := by
  have harg : Tendsto (fun N : ℕ ↦ y₀ + (N : ℝ) * Δ) atTop atTop :=
    (tendsto_const_nhds (x := y₀)).add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hΔ)
  have hlog := Real.tendsto_log_atTop.comp harg
  have habs : Tendsto (fun x : ℝ ↦ |c * x + b|) atTop atTop := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · exact tendsto_abs_atBot_atTop.comp
        ((tendsto_id.const_mul_atTop_of_neg hc_neg).atBot_add tendsto_const_nhds)
    · exact tendsto_abs_atTop_atTop.comp
        ((tendsto_id.const_mul_atTop hc_pos).atTop_add tendsto_const_nhds)
  exact habs.comp hlog

/-- **Full asymptotic derivation of the main jump formula**: as $(N_{\mathrm{out}}, N_{\mathrm{in}})
\to (\infty, \infty)$, `finiteNJumpApprox` converges to `slowVarJump`. -/
theorem tendsto_asymptotic_jump_derivation {ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ : ℝ}
    (fzC Aᵢ Aⱼ A₃ gᵢ g₃ : EuclideanSpace ℝ (Fin d))
    (hε : 0 < ε) (ha : a ≠ 0) (hΘᵢ : 0 < Θᵢ) (hΘⱼ : 0 < Θⱼ) (hΘ₃ : Θ₃ = Θᵢ + Θⱼ)
    (hb₃ : b₃ = bᵢ + bⱼ) (hA₃ : A₃ = Aᵢ + Aⱼ) (hξᵢ₀ : 0 < ξᵢ) (hξᵢ₁ : ξᵢ < 1) :
    Tendsto (fun p : ℕ × ℕ ↦
      finiteNJumpApprox ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ Aⱼ A₃ gᵢ g₃ p.1 p.2)
      (atTop ×ˢ atTop) (𝓝 (slowVarJump ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ A₃)) := by
  have hΘ₃_pos : 0 < Θ₃ := by linarith
  set h₀ := ε * Θ₃ * (Θᵢ / Θ₃ * (1 - ξᵢ))
  set h₀' := -(ε * Θᵢ * ξᵢ)
  have hh₀ : 0 < h₀ := by have := sub_pos.mpr hξᵢ₁; positivity
  have hh₀' : h₀' < 0 := neg_lt_zero.mpr (mul_pos (mul_pos hε hΘᵢ) hξᵢ₀)
  have hΘ₃_comm : Θ₃ = Θⱼ + Θᵢ := by linarith
  have hB_out : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, (outerAvgDeltaZ ε a b₃ Θ₃ fzC A₃ h₀ n -
        outerDiscreteDeltaZ ε a b₃ Θⱼ Θ₃ fzC A₃ h₀ n)) -
      (ε * a * (1 / 2 * (Θᵢ / Θ₃ - Θⱼ / Θ₃) *
        (Real.log (outerHGrid h₀ ε Θ₃ N) - Real.log h₀))) • fzC -
      (ε * a * doubleLoopTrapLimit (h₀ / (ε * Θ₃)) (Θⱼ / Θ₃) (Θᵢ / Θ₃)) • fzC) atTop (𝓝 0) := by
    simpa using (tendsto_outerStepB (a := a) (b₃ := b₃) (Θ₃ := Θ₃)
      hε hΘⱼ hΘᵢ hΘ₃_comm hh₀ fzC A₃).sub_const
      ((ε * a * doubleLoopTrapLimit (h₀ / (ε * Θ₃)) (Θⱼ / Θ₃) (Θᵢ / Θ₃)) • fzC)
  have hB_in : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, (innerAvgDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n -
        innerDiscreteDeltaZ ε a bᵢ Θᵢ fzC Aᵢ h₀' n)) -
      (-ε * a * singleLoopTrapLimit ((-h₀') / (ε * Θᵢ))) • fzC) atTop (𝓝 0) := by
    simpa using (tendsto_innerStepB (a := a) (bᵢ := bᵢ) hε hΘᵢ hh₀' fzC Aᵢ).sub_const
      ((-ε * a * singleLoopTrapLimit ((-h₀') / (ε * Θᵢ))) • fzC)
  have htop_out := tendsto_abs_linear_log_nat
    (neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ha)) h₀ (mul_pos hε hΘ₃_pos) b₃
  have htop_in := tendsto_abs_linear_log_nat (neg_ne_zero.mpr ha) (-h₀') (mul_pos hε hΘᵢ) bᵢ
  have hden_out := tendsto_inv_atTop_zero.comp htop_out
  have hden_in := tendsto_inv_atTop_zero.comp htop_in
  have hhN_in : ∀ N : ℕ, innerHGrid h₀' ε Θᵢ N < 0 := fun N ↦ by
    simp only [innerHGrid_apply]; linarith [mul_nonneg (Nat.cast_nonneg N) (mul_pos hε hΘᵢ).le]
  have habs_in : ∀ N : ℕ, |innerHGrid h₀' ε Θᵢ N| = -h₀' + N * (ε * Θᵢ) := fun N ↦ by
    rw [abs_of_neg (hhN_in N), innerHGrid_apply]; ring
  have hden_out_ne : ∀ᶠ N : ℕ in atTop, -2 * a * Real.log (outerHGrid h₀ ε Θ₃ N) + b₃ ≠ 0 :=
    (htop_out.eventually_gt_atTop 0).mono fun N hN ↦ by
      simp only [outerHGrid_apply]; rw [show -2 * a = -(2 * a) by ring]; exact abs_pos.mp hN
  have hden_in_ne : ∀ᶠ N : ℕ in atTop, -a * Real.log |innerHGrid h₀' ε Θᵢ N| + bᵢ ≠ 0 :=
    (htop_in.eventually_gt_atTop 0).mono fun N hN ↦ by
      rw [habs_in N]; exact abs_pos.mp hN
  have hC_out : Tendsto (fun N : ℕ ↦
      (ε / Θ₃) • (outerAvgUh1 a bⱼ bᵢ b₃ Θⱼ Θᵢ d₃ (outerHGrid h₀ ε Θ₃ N) •
        (approxPeriod (2 * a) b₃ (outerHGrid h₀ ε Θ₃ N) • fzC + A₃)) -
      outerStepC ε a bⱼ bᵢ Θⱼ Θᵢ Θ₃ d₃ fzC A₃ (outerHGrid h₀ ε Θ₃ N)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ ↦
        |ε / Θ₃| * |((Θᵢ - Θⱼ) * b₃ / 4 + (Θⱼ * bᵢ - Θᵢ * bⱼ) / 2 + d₃)| *
          (|-(2 * a) * Real.log (h₀ + N * (ε * Θ₃)) + b₃|)⁻¹ * ‖A₃‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hden_out).mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
    filter_upwards [hden_out_ne] with N hden
    have hhN : 0 < outerHGrid h₀ ε Θ₃ N := by
      simp only [outerHGrid_apply]
      linarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (mul_pos hε hΘ₃_pos).le]
    have hT : approxPeriod (2 * a) b₃ (outerHGrid h₀ ε Θ₃ N) ≠ 0 := by
      rw [approxPeriod_of_pos (2 * a) b₃ hhN]; convert hden using 1; ring
    exact (norm_outerStepC_sub_le ε a bⱼ bᵢ b₃ Θⱼ Θᵢ Θ₃ d₃ fzC A₃ hhN hΘ₃_pos.ne' hT).trans_eq
      (by simp only [outerHGrid_apply, div_eq_mul_inv, neg_mul])
  have hD_out : Tendsto (fun N : ℕ ↦
      ε • outerAvgUz1 a bⱼ bᵢ b₃ Aⱼ Aᵢ g₃ (outerHGrid h₀ ε Θ₃ N) - (ε / 4) • (Aⱼ - Aᵢ))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ ↦
        |ε| * (|-(2 * a) * Real.log (h₀ + N * (ε * Θ₃)) + b₃|)⁻¹ *
          ‖(b₃ / 4) • (Aⱼ - Aᵢ) - (1 / 2 : ℝ) • (bᵢ • Aⱼ - bⱼ • Aᵢ) + g₃‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hden_out).mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
    filter_upwards [hden_out_ne] with N hden
    exact (norm_outerStepD_sub_le ε a bⱼ bᵢ b₃ Aⱼ Aᵢ g₃ hden).trans_eq
      (by simp only [outerHGrid_apply, div_eq_mul_inv, neg_mul])
  have hC_in : Tendsto (fun N : ℕ ↦
      (ε / Θᵢ) • (innerAvgUh1 a bᵢ dᵢ (innerHGrid h₀' ε Θᵢ N) •
        (approxPeriod a bᵢ (innerHGrid h₀' ε Θᵢ N) • fzC + Aᵢ)) -
      innerStepC ε Θᵢ dᵢ fzC) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ ↦
        |ε / Θᵢ| * |dᵢ| * (|-a * Real.log (-h₀' + N * (ε * Θᵢ)) + bᵢ|)⁻¹ * ‖Aᵢ‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hden_in).mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
    filter_upwards [hden_in_ne] with N hden
    have hT : approxPeriod a bᵢ (innerHGrid h₀' ε Θᵢ N) ≠ 0 := by rw [approxPeriod_def]; exact hden
    exact (norm_innerStepC_sub_le ε a bᵢ Θᵢ dᵢ fzC Aᵢ (hhN_in N) hT).trans_eq
      (by rw [habs_in N, div_eq_mul_inv])
  have hD_in : Tendsto (fun N : ℕ ↦ ε • innerAvgUz1 a bᵢ gᵢ (innerHGrid h₀' ε Θᵢ N))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ ↦
        |ε| * (|-a * Real.log (-h₀' + N * (ε * Θᵢ)) + bᵢ|)⁻¹ * ‖gᵢ‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hden_in).mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' ?_)
    filter_upwards [hden_in_ne] with N hden
    rw [norm_innerStepD_le ε a bᵢ gᵢ (hhN_in N) hden, habs_in N, div_eq_mul_inv]
  have hcomb : Tendsto (fun p : ℕ × ℕ ↦
      finiteNJumpApprox ε a bᵢ bⱼ b₃ Θᵢ Θⱼ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ Aⱼ A₃ gᵢ g₃ p.1 p.2 -
        slowVarJump ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ A₃) (atTop ×ˢ atTop) (𝓝 0) := by
    have h2 := (((((hB_out.comp tendsto_fst).add (hC_out.comp tendsto_fst)).add
      (hD_out.comp tendsto_fst)).sub (hB_in.comp tendsto_snd)).sub
      (hC_in.comp tendsto_snd)).sub (hD_in.comp tendsto_snd)
    rw [show (0 : EuclideanSpace ℝ (Fin d)) + 0 + 0 - 0 - 0 - 0 = 0 by simp] at h2
    exact h2.congr fun p ↦ (asymptotic_jump_finite_N_eq fzC Aᵢ Aⱼ A₃ gᵢ g₃
      hε hΘᵢ hΘⱼ hΘ₃ hb₃ hA₃ hξᵢ₀ hξᵢ₁ p.1 p.2).symm
  simpa using hcomb.add_const (slowVarJump ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ A₃)

end CombinedJumpFormula

/-! ### Shift of slow time -/

section SlowTimeShift

variable {d : ℕ}

/-- Canonical augmentation of a `PerturbedHamSystem d` with slow time $\tau$ ($\dot\tau =
\varepsilon$) as the $(d+1)$-st slow coordinate (`Fin.last d`). -/
def PerturbedHamSystem.withSlowTime (S : PerturbedHamSystem d) :
    PerturbedHamSystem (d + 1) where
  H := fun x ↦ S.H (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc))
  fp := fun x s ↦ S.fp (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s
  fq := fun x s ↦ S.fq (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s
  fz := fun x s ↦ WithLp.toLp 2
    (Fin.snoc (S.fz (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s).ofLp 1)
  saddleP := fun z ↦ S.saddleP (WithLp.toLp 2 (fun k : Fin d ↦ z.ofLp k.castSucc))
  saddleQ := fun z ↦ S.saddleQ (WithLp.toLp 2 (fun k : Fin d ↦ z.ofLp k.castSucc))

/-- Definitional equality for `PerturbedHamSystem.withSlowTime`. -/
lemma PerturbedHamSystem.withSlowTime_def (S : PerturbedHamSystem d) :
    S.withSlowTime =
      { H := fun x ↦ S.H (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc))
        fp := fun x s ↦ S.fp (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s
        fq := fun x s ↦ S.fq (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s
        fz := fun x s ↦ WithLp.toLp 2
          (Fin.snoc
            (S.fz (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s).ofLp 1)
        saddleP := fun z ↦ S.saddleP (WithLp.toLp 2 (fun k : Fin d ↦ z.ofLp k.castSucc))
        saddleQ := fun z ↦ S.saddleQ (WithLp.toLp 2 (fun k : Fin d ↦ z.ofLp k.castSucc)) } :=
  rfl

/-- Hamiltonian evaluation of `PerturbedHamSystem.withSlowTime`. -/
@[simp, grind =]
lemma PerturbedHamSystem.withSlowTime_H (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    S.withSlowTime.H x =
      S.H (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) := rfl

/-- Fast momentum perturbation of `PerturbedHamSystem.withSlowTime`. -/
@[simp, grind =]
lemma PerturbedHamSystem.withSlowTime_fp (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    S.withSlowTime.fp x s =
      S.fp (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s := rfl

/-- Fast position perturbation of `PerturbedHamSystem.withSlowTime`. -/
@[simp, grind =]
lemma PerturbedHamSystem.withSlowTime_fq (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    S.withSlowTime.fq x s =
      S.fq (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s := rfl

/-- Slow perturbation of `PerturbedHamSystem.withSlowTime`. -/
@[simp, grind =]
lemma PerturbedHamSystem.withSlowTime_fz (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    S.withSlowTime.fz x s = WithLp.toLp 2
      (Fin.snoc
        (S.fz (x.1, x.2.1, WithLp.toLp 2 (fun k : Fin d ↦ x.2.2.ofLp k.castSucc)) s).ofLp 1) :=
  rfl

/-- Saddle momentum coordinate of `PerturbedHamSystem.withSlowTime`. -/
@[simp, grind =]
lemma PerturbedHamSystem.withSlowTime_saddleP (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    S.withSlowTime.saddleP z =
      S.saddleP (WithLp.toLp 2 (fun k : Fin d ↦ z.ofLp k.castSucc)) := rfl

/-- Saddle position coordinate of `PerturbedHamSystem.withSlowTime`. -/
@[simp, grind =]
lemma PerturbedHamSystem.withSlowTime_saddleQ (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    S.withSlowTime.saddleQ z =
      S.saddleQ (WithLp.toLp 2 (fun k : Fin d ↦ z.ofLp k.castSucc)) := rfl

/-- The saddle slow velocity `fzSaddle` of `S.withSlowTime` has $(d+1)$-st coordinate $1$. -/
@[grind =]
lemma PerturbedHamSystem.withSlowTime_fzSaddle_last (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    (S.withSlowTime.fzSaddle z).ofLp (Fin.last d) = 1 := by
  rw [PerturbedHamSystem.fzSaddle_apply, PerturbedHamSystem.withSlowTime_fz]
  simp [Fin.snoc_last]

/-- The saddle-subtracted slow perturbation `Fz` of `S.withSlowTime` has $(d+1)$-st coordinate
$0$. -/
@[grind =]
lemma PerturbedHamSystem.withSlowTime_Fz_last (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    (S.withSlowTime.Fz x).ofLp (Fin.last d) = 0 := by
  rw [PerturbedHamSystem.Fz_apply, PerturbedHamSystem.withSlowTime_fz,
    PerturbedHamSystem.withSlowTime_fz]
  simp [Fin.snoc_last]

/-- The perturbed vector field of `S.withSlowTime` evolves slow time at rate $\dot\tau =
\varepsilon$. -/
@[grind =]
lemma PerturbedHamSystem.withSlowTime_perturbedField_last (S : PerturbedHamSystem d)
    (ε : ℝ) (x : ℝ × ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    (S.withSlowTime.perturbedField ε x).2.2.ofLp (Fin.last d) = ε := by
  rw [PerturbedHamSystem.perturbedField_snd_snd, PerturbedHamSystem.withSlowTime_fz]
  simp [Fin.snoc_last]

/-- **Shift of slow time** $\Delta\hat\tau_*$ for crossing $G_3 \to G_i$ ($i = 1, 2$), obtained
as the specialization $f_{z,C} = 1$, $A_i = A_3 = 0$ of `slowVarJump`. -/
noncomputable def slowTimeShift (ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ) : ℝ :=
  let θᵢ₃ := Θᵢ / Θ₃
  ε * a * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃)) -
    ε * a * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
      (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) -
    ε * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) + ε / Θᵢ * (dᵢ - θᵢ₃ * d₃)

/-- Definitional equality for `slowTimeShift`. -/
lemma slowTimeShift_def (ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ) :
    slowTimeShift ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ =
      let θᵢ₃ := Θᵢ / Θ₃
      ε * a * (ξᵢ - 1 / 2) * (Real.log (ε * Θᵢ) - 2 * θᵢ₃ * Real.log (ε * Θ₃)) -
        ε * a * Real.log ((2 * Real.pi) ^ (3 / 2 : ℝ) /
          (Real.Gamma ξᵢ * Real.Gamma (θᵢ₃ * (1 - ξᵢ)) * Real.Gamma (1 - θᵢ₃ * ξᵢ))) -
        ε * (ξᵢ - 1 / 2) * (bᵢ - θᵢ₃ * b₃) + ε / Θᵢ * (dᵢ - θᵢ₃ * d₃) := rfl

/-- Evaluating the slow-time coordinate `Fin.last d` of `slowVarJump` with $f_{\tau,C} = 1$ and
$A_i = A_3 = 0$ recovers `slowTimeShift`. -/
theorem slowVarJump_withSlowTime_last {ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ : ℝ}
    {fzC Aᵢ A₃ : EuclideanSpace ℝ (Fin (d + 1))} (hfz : fzC.ofLp (Fin.last d) = 1)
    (hAi : Aᵢ.ofLp (Fin.last d) = 0) (hA3 : A₃.ofLp (Fin.last d) = 0) :
    (slowVarJump ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ fzC Aᵢ A₃).ofLp (Fin.last d) =
      slowTimeShift ε a bᵢ b₃ Θᵢ Θ₃ dᵢ d₃ ξᵢ := by
  simp only [slowVarJump_def, slowTimeShift_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, hfz, hAi, hA3]; ring

end SlowTimeShift

end Papers.arxiv_2306_05765
