# Analyticity and Supershift with Irregular Sampling (`arXiv:2312.05089`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, propositions, examples, lemmas, remarks, theorems, and
conjecture in F. Colombo, I. Sabadini, D. C. Struppa, and A. Yger, *Analyticity and supershift
with irregular sampling* (`arXiv:2312.05089`).

## Source & Attribution

- **Title**: *Analyticity and supershift with irregular sampling*
- **Author(s)**: F. Colombo, I. Sabadini, D. C. Struppa, A. Yger
- **Copyright**: Copyright © 2023 F. Colombo, I. Sabadini, D. C. Struppa, A. Yger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.05089 (`arXiv:2312.05089v1`); arXiv math.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (see [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- Formalizes Sections 1–3 of `arXiv:2312.05089v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:
  - **Section 1** (Preliminaries): frequency arrays (`FreqArray`), generalized trigonometric polynomials (`genTrigPoly`, Definition 1.1), superoscillating sequences (`IsSuperoscillating`, Definition 1.2), regular sampling arrays and polynomials (Definition 1.3, Example 1.4, Eqs. (1.3)–(1.4)), supershift and translation-commuting supershift properties (`HasSupershiftProperty`, Definition 1.5; Remark 1.6; `HasTranslationCommutingSupershiftProperty`, Definition 1.7), and regular $\mathbb{C}$-supershifts (`IsRegularSupershift`, `PaperLib.Complex.IsRegularSupershift`, Definition 1.8).
  - **Section 2** (Irregular Sampling and Analyticity): almost regular sampling via Minkowski sums (`almostRegularFreqArray`, Definition 2.1, Proposition 2.3), entire restrictions under regular and almost regular sampling (Theorem 2.4, Example 2.5), irregular sampling and Lagrange–Hermite interpolatory sequences (Definition 2.2, Theorem 2.6, Theorem 2.7), piecewise-entire non-differentiable and smooth mollified regular $\mathbb{C}$-supershifts (Theorem 2.8), and Kantorovich-type irregular extrapolation (Proposition 2.9, Remark 2.10).
  - **Section 3** (Further Properties of Regular $\mathbb{C}$-Supershifts): translation and reflection symmetry of regular $\mathbb{C}$-supershifts (Lemma 3.1), Bernstein–Taylor polynomials and derivative estimates (Remark 3.2), shifted Legendre expansions and $(\boldsymbol{\epsilon}, 1/M)$-numerical Taylor series (Proposition 3.3), the entire-continuation conjecture for regular $\mathbb{C}$-supershifts stated as a `Prop` predicate (`PaperLib.Complex.RegularSupershiftEntireConjecture`, Conjecture 3.4, in `PaperLib/Analysis/Complex/RegularSupershift.lean`), and entire analyticity of periodic continuous regular $\mathbb{C}$-supershifts via periodic autocorrelation and Fourier–Bernstein estimates (Theorem 3.6).

## Section-to-Module Mapping

| Paper Reference | Lean Module | Key Declarations (`namespace Papers.arxiv_2312_05089` unless qualified) |
| :--- | :--- | :--- |
| Definitions 1.1–1.3, 1.5, 1.7–1.8, Remark 1.6 | `Papers/arxiv_2312_05089/Defs.lean`, `PaperLib/Analysis/Complex/RegularSupershift.lean` | `FreqArray`, `genTrigPoly`, `IsParamTrigSeq`, `IsSuperoscillating`, `regularFreqArray`, `regularTrigPoly`, `regularTrigPoly_printed_phase_counterexample`, `HasSupershiftProperty`, `supershiftDomain`, `HasTranslationCommutingSupershiftProperty`, `IsRegularSupershift` |
| Definitions 2.1–2.2, $\mathrm{Exp}(\mathbb{C})$ Convergence | `Papers/arxiv_2312_05089/Defs.lean` | `IsAlmostRegularData`, `almostRegularFreqArray`, `almostRegularTrigPoly`, `IsIrregularSampling`, `lagrangeCoeff`, `lagrangeTrigPoly`, `TendstoUniformlyInExpC` |
| Example 1.4 (Eq. (1.4)) | `Papers/arxiv_2312_05089/OscillatorySampling.lean` | `regularTrigPoly_isSuperoscillating` |
| Proposition 2.3 | `Papers/arxiv_2312_05089/AlmostRegularSampling.lean` | `almostRegularTrigPoly_tendstoUniformlyInExpC`, `almostRegularTrigPoly_isSuperoscillating` |
| Theorem 2.4, Example 2.5 | `Papers/arxiv_2312_05089/EntireSupershift.lean` | `entire_restriction_hasTCSP`, `entire_restriction_regular_hasTCSP`, `entire_restriction_almostRegular_hasTCSP` |
| Theorem 2.6, Theorem 2.7 | `Papers/arxiv_2312_05089/LagrangeSupershift.lean` | `lagrangeTrigPoly_tendstoUniformlyInExpC`, `lagrangeTrigPoly_isSuperoscillating`, `entire_restriction_lagrange_hasTCSP` |
| Lemma 3.1 | `Papers/arxiv_2312_05089/SupershiftSymmetry.lean` | `isOpen_supershiftDomain`, `isRegularSupershift_translate_iff`, `regularTrigPoly_reflect_eq`, `isRegularSupershift_neg_iff` |
| Uniform-in-Family Supershift & Closure | `Papers/arxiv_2312_05089/RegularSupershiftFamily.lean` | `regularTrigPoly_family_tendstoUniformlyOn`, `entire_restriction_isRegularSupershift`, `isRegularSupershift_of_tcsp_uniform`, `IsRegularSupershift.add` |
| Theorem 2.8 (Part 1) | `Papers/arxiv_2312_05089/PiecewiseEntireSupershift.lean` | `piecewise_entire_isRegularSupershift_Ioo`, `piecewise_entire_isRegularSupershift`, `piecewise_entire_not_analyticOnNhd` |
| Theorem 2.8 (Part 2) | `Papers/arxiv_2312_05089/SmoothMollifiedSupershift.lean` | `mollifyConv`, `contDiffOn_mollifyConv`, `mollifyConv_isRegularSupershift`, `piecewise_entire_mollified_isRegularSupershift` |
| Proposition 2.9, Remark 2.10 | `Papers/arxiv_2312_05089/KantorovichExtrapolation.lean` | `kantorovichMap`, `kantorovichInv`, `kantorovichFreq`, `kantorovichFreq_printed_formula_counterexample`, `kantorovichFreqArray_isIrregularSampling`, `kantorovich_extrapolation`, `kantorovich_extrapolation_witness`, `kantorovich_exp_superoscillating` |
| Remark 3.2 (Setup), Shifted Legendre Basis (Eqs. (3.6)–(3.10)) | `Papers/arxiv_2312_05089/ShiftedLegendreBasis.lean` | `upsilon`, `posSupershiftDomain`, `bernsteinTaylorPoly`, `numTaylorCoeff`, `isRegularSupershift_iff_bernsteinTaylorPoly`, `shiftedLegendrePoly`, `shiftedLegendreBasis`, `legendreCoeff`, `numTaylorCoeff_mul_pow_eq_sum_legendreCoeff` |
| Remark 3.2, Proposition 3.3 | `Papers/arxiv_2312_05089/NumericalTaylorSeries.lean` | `orderedSimplex`, `numTaylorCoeff_smooth_eq_integral_simplex`, `norm_numTaylorCoeff_le`, `numTaylorSeries`, `numTaylorCoeff_rpow_inv_tendsto_zero`, `limsup_numTaylorCoeff_rpow_inv`, `numTaylorSeries_uniform_bounded_and_holomorphic` |
| Conjecture 3.4, Periodic Autocorrelation | `Papers/arxiv_2312_05089/PeriodicAutocorrelation.lean`, `PaperLib/Analysis/Complex/RegularSupershift.lean` | `PaperLib.Complex.RegularSupershiftEntireConjecture`, `regularSupershiftEntireConjecture_def`, `periodicAutocorr`, `isRegularSupershift_periodicAutocorr`, `periodicAutocorr_eq_tsum_fourier`, `exists_bernstein_fourier_uniform_bound` |
| Conjecture 3.4 (Converse & Periodic), Theorem 3.6 | `Papers/arxiv_2312_05089/PeriodicSupershift.lean` | `summable_periodicFourierCoeff_mul_exp`, `periodic_regularSupershift_exists_entire`, `regularSupershiftEntireConjecture_mpr`, `regularSupershiftEntireConjecture_periodic`, `periodic_regularSupershift_nonvacuity_witness` |

## Formalization Notes

### Statement and Formula Discrepancies

1. **Exponential prefactor sign in Example 1.4, Eq. (1.4) (`arXiv:2312.05089v1`)**:
   For $h_{N,\nu}^{\boldsymbol{\epsilon}} = 1 - 2(\nu + \epsilon_N (N - \nu))/N$ (Eq. (1.3)),
   Example 1.4 writes the closed form of $T_N^{\boldsymbol{\epsilon}}[\lambda](x)$ as
   $\exp(i \epsilon_N x) (\cos(x(1-\epsilon_N)/N) + i \lambda \sin(x(1-\epsilon_N)/N))^N$.
   Evaluating the binomial expansion
   $\sum_{\nu=0}^N \binom{N}{\nu} (\frac{1+\lambda}{2})^{N-\nu} (\frac{1-\lambda}{2})^\nu e^{i h_{N,\nu}^{\boldsymbol{\epsilon}} x}$
   directly yields $\exp(-i \epsilon_N x)$ instead of $\exp(i \epsilon_N x)$ (`regularTrigPoly_eq_mul_pow`
   in `Papers/arxiv_2312_05089/Defs.lean`). The printed positive-phase form is refuted under all
   standing assumptions (including `IsNullOffsetSeq ε`) by `regularTrigPoly_printed_phase_counterexample`
   using $\epsilon_1 = 1/2$, $\epsilon_N = 0$ for $N \ge 2$, at $N = 1$, $\lambda = 1$, and $x = \pi/2$,
   where the binomial sum equals $1$ while the positive-phase expression equals $i$. The
   asymptotic superoscillation conclusion in Example 1.4 is unaffected because $\epsilon_N \to 0$.

2. **Forward vs. inverse map in Proposition 2.9, Eq. (2.14) (`arXiv:2312.05089v1`)**:
   In Proposition 2.9, the first line of Eq. (2.14) defines the warped nodes by
   $h_{\rho_0,N,\nu}^{\boldsymbol{\epsilon}} = \Theta_{\rho_0}^{-1}(h_{N,\nu}^{\boldsymbol{\epsilon}})$,
   whereas the second line of Eq. (2.14) prints
   $\frac{2(1+\rho_0)}{\pi}\arctan(h_{N,\nu}^{\boldsymbol{\epsilon}} \tan \frac{\pi}{2(1+\rho_0)})$,
   repeating $\Theta_{\rho_0}$ instead of $\Theta_{\rho_0}^{-1}(\alpha) = \tan(\frac{\pi \alpha}{2(1+\rho_0)}) / \tan(\frac{\pi}{2(1+\rho_0)})$.
   The proof step $\Theta_{\rho_0}(h_{\rho_0,N,\nu}^{\boldsymbol{\epsilon}}) = h_{N,\nu}^{\boldsymbol{\epsilon}}$
   in the proof of Proposition 2.9 relies on the inverse $\Theta_{\rho_0}^{-1}$ (`kantorovichInv`, used by
   `kantorovichFreq` in `Papers/arxiv_2312_05089/KantorovichExtrapolation.lean`). The printed
   $\Theta_{\rho_0}$ formula is refuted under all standing assumptions by
   `kantorovichFreq_printed_formula_counterexample` at $\rho_0 = 1$, $\boldsymbol{\epsilon} = \boldsymbol{0}$,
   $N = 4$ (`n = 3`), and $\nu = 1$, where $h_{4,1}^{\boldsymbol{0}} = 1/2$ and
   `kantorovichFreq 1 ε 3 ⟨1, _⟩ = tan(π/8) < 1/2 < (4/π) arctan(1/2)`.

3. **Minor typographical notes (formalized as intended without alteration to the mathematics)**:
   - Proposition 2.9 writes $\mathcal{C}(\mathbb{R}, \mathbb{R})$ for the convergence space of the
     complex-valued extrapolants $a \mapsto \psi(a) \in \mathbb{C}$ (formalized as $\mathcal{C}(\mathbb{R}, \mathbb{C})$).
   - Proposition 3.3, Eq. (3.11) omits the modulus bars inside $(a_{M\kappa,\kappa}^{\boldsymbol{\epsilon}}(\Psi; b'))^{1/\kappa}$
     for the $\limsup_{\kappa \to \infty} \|a_{M\kappa,\kappa}^{\boldsymbol{\epsilon}}(\Psi; b')\|^{1/\kappa} = 0$
     growth rate estimate (`limsup_numTaylorCoeff_rpow_inv`, stated in `EReal` alongside the full
     limit `numTaylorCoeff_rpow_inv_tendsto_zero`).
