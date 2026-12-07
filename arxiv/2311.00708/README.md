# Two-Step Minimization Approach to Sobolev-Type Inequality with Bounded Potential in 1D

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vina Apriliani, Masato Kimura, and Hiroshi Ohtsuka, *Two-step minimization approach to Sobolev-type inequality with bounded potential in 1D* (`arXiv:2311.00708`, 2023).

## Formalization Notes

### 1. Domain of the Second Ratio Identity in Lemma `\label{lem-uab}`

- **Source location**: `arXiv:2311.00708`, Section 3, Lemma `\label{lem-uab}` (`main.tex` line 497).
- **Statement in source**: For `a, b ∈ ℝ` with `a ≤ b`, Lemma `\label{lem-uab}` states
  $$u_a(x) = \frac{u_b(x)}{u_b(a)} \quad (x \le a), \qquad u_b(x) = \frac{u_a(x)}{u_a(b)} \quad (x \ge a).$$
- **Note**: The domain printed on the second identity is `x ≥ a`, whereas the mathematically valid domain is `x ≥ b`. When `a < b`, the function `u_a(x)` decreases on `[a, b]` (achieving its maximum `u_a(a) = 1` at `x = a` and satisfying `0 < u_a(b) < 1`), while `u_b(x)` is increasing on `(-∞, b]` with `u_b(a) < u_b(b) = 1`. At `x = a`, the left-hand side satisfies `u_b(a) < 1`, whereas the right-hand side evaluates to `u_a(a) / u_a(b) = 1 / u_a(b) > 1`. Note that the proof of Lemma `\label{lem-uab}` (`main.tex` lines 501–509) and its downstream application to `b < a` (`main.tex` line 527) use the intended symmetric domain `x ≥ b`.
- **Lean verification and corrected formulation**:
  - **Counterexample for `x ≥ a`**: In [`Papers/arxiv_2311_00708/GreenAndRatios.lean`](Papers/arxiv_2311_00708/GreenAndRatios.lean), `not_firstMinSol_eq_div_at_left_of_lt` proves that for *every* bounded positive potential `V` and every `a < b`, `realLineEval (firstMinSol V b) a ≠ realLineEval (firstMinSol V a) a / realLineEval (firstMinSol V a) b`; `counterexample_firstMinSol_div_const_one` instantiates this explicitly on `V(x) ≡ 1`, `a = 0`, `b = 1` (`e⁻¹ ≠ 1 / e⁻¹`).
  - **Sharp amended statement**: `firstMinSol_eq_div_of_ge_right` in [`Papers/arxiv_2311_00708/GreenAndRatios.lean`](Papers/arxiv_2311_00708/GreenAndRatios.lean) proves `realLineEval (firstMinSol V b) x = realLineEval (firstMinSol V a) x / realLineEval (firstMinSol V a) b` for all `a ≤ b` and all `x ≥ b`.

## Source & Attribution

- **Title**: *Two-step minimization approach to Sobolev-type inequality with bounded potential in 1D*
- **Author(s)**: Vina Apriliani, Masato Kimura, Hiroshi Ohtsuka
- **Copyright**: Copyright © 2023 Vina Apriliani, Masato Kimura, Hiroshi Ohtsuka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.00708 (`arXiv:2311.00708v2`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formal mathematical definitions, propositions, lemmas, theorems, corollaries, and the explicit inhomogeneous example from Sections 1–5 of `arXiv:2311.00708` are formalized without `sorry`. (Section 6 consists solely of concluding remarks and open directions.)

## Section-to-Module Mapping

| Paper Section | Source Labels & Equations | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Sections 1–2 (Introduction & Decomposition) | `\eqref{bddV}`, `\eqref{rq}`, `\eqref{mV}`, `\eqref{MV}`, `\eqref{So-ineq-inhom}`, Proposition `\label{decomposition}` (`\eqref{infF}`) | [`Papers/arxiv_2311_00708/Decomposition.lean`](Papers/arxiv_2311_00708/Decomposition.lean) | `IsBoundedPotential`, `potentialInner`, `potentialEnergy`, `rayleighQuotient`, `sobolevMinConst`, `sobolevMinimizers`, `admissibleAt`, `firstMinValue`, `sobolevMinConst_eq_sInf_range_firstMinValue` |
| Section 3 (First Minimization & Comparison) | `\eqref{Fa}`, Theorem `\label{th1}` (`\eqref{uaua}`, `\eqref{p1}`–`\eqref{p3}`, `\eqref{ac}`), Comparison Principle | [`Papers/arxiv_2311_00708/FirstMinimization.lean`](Papers/arxiv_2311_00708/FirstMinimization.lean) | `firstMinSol`, `unique_firstMinSol`, `firstMinSol_le_of_ae_le`, `exp_neg_sqrt_v₁_le_firstMinSol`, `firstMinSol_le_exp_neg_sqrt_v₀`, `firstMinSol_deriv_bounds`, `memWkpLocReal_top_two_punctured_firstMinSol`, `ae_deriv_deriv_firstMinSol_eq`, `firstMinSol_const_eq_realLineExp` |
| Section 3 (Green Function & Two-Point Ratios) | `u_a'(a_±)`, `\eqref{F}`, Proposition `\eqref{Gxy}`, Lemma `\label{lem-uab}`, `\eqref{ua'}` | [`Papers/arxiv_2311_00708/GreenAndRatios.lean`](Papers/arxiv_2311_00708/GreenAndRatios.lean) | `leftDerivAt`, `rightDerivAt`, `firstMinValue_eq_leftDerivAt_sub_rightDerivAt`, `greenFunction`, `potentialInner_greenKernel`, `greenFunction_symm`, `firstMinSol_eq_div_of_le_left`, `firstMinSol_eq_div_of_ge_right`, `memWkpLocReal_top_one_leftDerivAt`, `memWkpLocReal_top_one_rightDerivAt` |
| Section 3 (Decaying Fundamental Solutions) | Theorem `\label{phipm}` (`\eqref{ivp}`, `\eqref{phi+}`, `\eqref{phi-}`, `\eqref{uax}`) | [`Papers/arxiv_2311_00708/FundamentalSolutions.lean`](Papers/arxiv_2311_00708/FundamentalSolutions.lean) | `fundSolPlus`, `fundSolMinus`, `memWkpLocReal_two_fundSolPlus`, `memWkpLocReal_two_fundSolMinus`, `tendsto_fundSolPlus_atTop`, `tendsto_fundSolMinus_atBot`, `fundSolPlus_bounds`, `fundSolMinus_bounds`, `firstMinSol_eq_piecewise_fundSol`, `unique_fundSolPlus`, `unique_fundSolMinus` |
| Section 4 (Second Minimization & Extremals) | Theorem `\label{FFF}` (`\eqref{F}`–`\eqref{F''}`), Theorem `\label{mV-th}`, `\eqref{lm}`, Theorem `\label{ppp}` (`\eqref{mVcond}`–`\eqref{MVempty}`), Corollary `\label{constantV}`, Theorem `\label{nondecreasingV}` | [`Papers/arxiv_2311_00708/SecondMinimization.lean`](Papers/arxiv_2311_00708/SecondMinimization.lean) | `hasDerivAt_firstMinValue`, `memWkpLocReal_top_two_firstMinValue`, `contDiff_two_firstMinValue_of_continuous`, `sobolevMinConst_bounds`, `criticalMinSet`, `sobolevMinConst_eq_min_liminf_sInf_criticalMinSet`, `sobolevMinimizers_eq`, `sobolevMinimizers_eq_empty_iff`, `sobolevMinConst_const`, `sobolevMinConst_of_monotone`, `strictMono_firstMinValue_and_sobolevMinimizers_eq_empty_of_monotone` |
| Section 5 (Potential Representation & Example) | `h_±`, `ℓ_±`, `H_±`, Proposition (`\eqref{L1}`–`\eqref{L5}`, `\eqref{VV}`), Theorem `\label{study4}`, Example (`\eqref{vp+}`–Section 5) | [`Papers/arxiv_2311_00708/PotentialRepresentation.lean`](Papers/arxiv_2311_00708/PotentialRepresentation.lean) | `fundSqPlus`, `fundSqMinus`, `logFundPlus`, `logFundMinus`, `intInvFundSqPlus`, `intInvFundSqMinus`, `wronskian_fundSol_eq`, `fundSolMinus_eq_mul_intInvFundSqPlus`, `mem_criticalMinSet_iff_logFundDeriv`, `mem_criticalMinSet_iff_fundSqPlus`, `mem_criticalMinSet_iff_fundSqMinus`, `examplePotential`, `criticalMinSet_examplePotential`, `sobolevMinConst_examplePotential`, `sobolevMinimizers_examplePotential` |
