# On a Conjecture of Feigin, Wang and Yoshinaga (`arXiv:2311.09045`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hiraku Kawanoue's paper *On a conjecture of Feigin, Wang and Yoshinaga*
(`arXiv:2311.09045`). Every definition, intermediate lemma, proposition, main theorem, and
Saito-criterion basis consequence in the compiled TeX source (`main.tex`)
is formalized inside `namespace Papers.arxiv_2311_09045` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorems, and zero unproved
conjecture assumptions.

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2311.09045`). Note that lines
700–737 of `main.tex` are enclosed in a `\begin{comment}...\end{comment}` block and are not part of
the compiled document.

### 1. Swapped variable names in prose parity remark (`main.tex` line 108, `arXiv:2311.09045`)

- **Source text (`main.tex` lines 107–115)**:
  > "Then, since $\widetilde{f_i^m}(y,x)$ is odd in $x$ and even in $y$, it follows that
  > $\widetilde{\eta_i^m}(x-y) = \widetilde{f_i^m}(x,y) - \widetilde{f_i^m}(y,x) =
  > \widetilde{f_i^m}(x,-y) + \widetilde{f_i^m}(-y,x) \in ((x-y+m)_{2m+1})$."
- **Observation**: As recorded in `main.tex` lines 815–816 (and used in the displayed equality on
  lines 112–113), $\widetilde{f_i^m}(x, y)$ is odd in its first variable $x$ and even in its second
  variable $y$ (`Papers.arxiv_2311_09045.fTilde_neg_X` and
  `Papers.arxiv_2311_09045.fTilde_neg_Y`). Consequently, the swapped polynomial
  $\widetilde{f_i^m}(y, x)$ is **even** in $x$ and **odd** in $y$, rather than odd in $x$ and even
  in $y$. For instance, at $(i, m) = (0, 0)$, $\widetilde{f_0^0}(x, y) = x$ and
  $\widetilde{f_0^0}(y, x) = y$, whose evaluation at $(-1, 1)$ is $1 \neq -1$.
- **Formalization**:
  - Repaired parity lemmas: `Papers.arxiv_2311_09045.swapXY_fTilde_neg_X` and
    `Papers.arxiv_2311_09045.swapXY_fTilde_neg_Y` in `CatalanBasis.lean`.
  - Compiling counterexample to the literal prose wording:
    `Papers.arxiv_2311_09045.swapXY_fTilde_not_odd_in_X` in `CatalanBasis.lean`.
  - Downstream consequence on lines 110–115 (`descPoch_sub_dvd_fTilde_sub_swapXY` and
    `fTilde_sub_swapXY_mem_ideal` in `MainTheorem.lean`) holds without change via the displayed
    identity $\widetilde{f_i^m}(x, -y) + \widetilde{f_i^m}(-y, x) =
    \widetilde{f_i^m}(x, y) - \widetilde{f_i^m}(y, x)$.

### 2. Typographical slip in introductory conjecture display (`main.tex` line 123, `arXiv:2311.09045`)

- **Source text (`main.tex` lines 121–125)**:
  The introductory statement of Conjecture 5.5 of `[FWY]` displays the univariate-looking sum
  `$$\widetilde{f_i^m}(x+y) + \widetilde{f_i^m}(x+y) \in ((x+y+m)_{2m+1}).$$`
- **Observation**: $\widetilde{f_i^m}$ is a bivariate polynomial in $(x, y)$, and both the
  immediately preceding line 105 ($\widetilde{\eta_i^m}(x + y) \in ((x + y + m)_{2m+1})$) and the
  main Theorem statement on line 849 write the intended bivariate expression
  $\widetilde{f_i^m}(x, y) + \widetilde{f_i^m}(y, x) \in ((x + y + m)_{2m+1})$.
- **Formalization**: Formalized faithfully as the bivariate identity
  `Papers.arxiv_2311_09045.descPoch_add_dvd_fTilde_add_swapXY` and
  `Papers.arxiv_2311_09045.fTilde_add_swapXY_mem_ideal` in `MainTheorem.lean`.

## Source & Attribution

- **Title**: *On a conjecture of Feigin, Wang and Yoshinaga*
- **Author(s)**: Hiraku Kawanoue
- **Copyright**: Copyright © 2023 Hiraku Kawanoue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09045 (`arXiv:2311.09045v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

Feigin, Wang, and Yoshinaga (`[FWY]`, *Integral expressions for derivations of multiarrangements*)
introduced an integral polynomial

$$f_i^m(x, y) = \int_0^x t^{2i} (t^2 - x^2)^m (t^2 - y^2)^m \, dt
  = \sum_{k=0}^m c_{m,i,k} x^{2p - 2k + 1} y^{2k} \qquad (p = 2m + i),$$

its falling-factorial deformation

$$\widetilde{f_i^m}(x, y) = \sum_{k=0}^m c_{m,i,k} (x + p - k)_{2p - 2k + 1}
  (y + p - m)_k (y + m - p + k - 1)_k,$$

and the derivations
$\widetilde{\eta_i^m} = \widetilde{f_i^m}(x, y)\partial_x + \widetilde{f_i^m}(y, x)\partial_y$.
They conjectured (`Conjecture 5.5` in `[FWY]`) that for all $i, m \ge 0$,

$$\widetilde{f_i^m}(x, y) + \widetilde{f_i^m}(y, x) \in ((x + y + m)_{2m+1}),$$

which by Saito's criterion implies that $\widetilde{\eta_0^m}$ and $\widetilde{\eta_1^m}$ form a
free $\mathbb{Q}[x, y]$-basis for the logarithmic derivation module $D(\mathrm{Cat}(B_2, m))$ of
the extended Catalan affine arrangement of type $B_2$.

All statements are formulated on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Bivariate polynomials: `MvPolynomial (Fin 2) ℚ` (`X 0 = x`, `X 1 = y`), bridged to
  `Polynomial (Polynomial ℚ)` via `Polynomial.Bivariate.equivMvPolynomial`.
- Univariate rational functions: `RatFunc ℚ` for generic-$y$ rational identities in Section (3).
- Real integrals: `intervalIntegral` (`∫ t in (0 : ℝ)..x, ...`) and `Complex.betaIntegral`.
- Falling factorials: `_root_.descPochhammer` (`descPoch`) and integer-order falling/rising
  factorials (`descPochZ`).
- Logarithmic derivations & Saito's criterion: `Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)`,
  `HyperplaneArrangement.logDerAffineSubmodule`, `HyperplaneArrangement.affineMultiDefiningPoly`,
  `HyperplaneArrangement.saitoMatrix`, and `HyperplaneArrangement.affineMultiSaitoBasis`.

## Module Structure & Result Map

| Module | Paper lines (`main.tex`) | Key declarations (`namespace Papers.arxiv_2311_09045`) |
|:--- |:--- |:--- |
| `Defs.lean` | 45–66, 97–102, 164–190 | `descPoch`, `swapXY`, `coeffC`, `fPoly`, `fTilde`, `etaTilde`, `termF`, `partialS`, `two_mul_fTilde_eq_partialS_zero`, `fTilde_neg_X`, `fTilde_neg_Y`, `descPoch_X_add_m_dvd_fTilde` |
| `IntegralExpansion.lean` | 46–51, 86–90, 131–167 | `fInt`, `fInt_eq_eval_fPoly`, `fInt_eq_sum_betaIntegral`, `neg_one_pow_mul_coeffC_pos`, `neg_coeffC_0_m_mul_coeffC_1_0_eq_integral`, `coeffC_0_m_mul_coeffC_1_0_ne_zero` |
| `Recurrence.lean` | 185–338 | `termM`, `termM_eq`, `termM_eq_of_le` (`Lemma 1`), `termM_zero_eq`, `partialS_recurrence`, `fTilde_recurrence` (`Proposition 1`) |
| `HalfIntegerSum.lean` | 341–561 | `descPochZ`, `lem2_finset`, `lem2_tsum`, `lem2_ratFunc` (`Lemma 2`), `termG`, `partialU`, `termN`, `termN_eq` (`Lemma 3`), `termN_zero_eq_zero_ratFunc` |
| `HalfIntegerEval.lean` | 563–653 | `two_mul_fTilde_neg_half_sub`, `two_mul_fTilde_neg_half_sub_ratFunc`, `two_mul_fTilde_neg_half_sub_poly` (`Proposition 2`), `fTilde_eval_neg_half_sub_eq_zero`, `fTilde_eval_half_add_eq_zero` |
| `MainTheorem.lean` | 107–125, 657–875 | `totalDegree_fTilde_le`, `prop3_a`, `prop3_b` (`Proposition 3`), `descPoch_add_dvd_fTilde_add_swapXY`, `fTilde_add_swapXY_mem_ideal` (`Main Theorem` = Conjecture 5.5 of `[FWY]`), `descPoch_sub_dvd_fTilde_sub_swapXY` |
| `CatalanBasis.lean` | 39–125 | `catB2`, `catB2DefiningPoly`, `affineMultiDefiningPoly_catB2_eq`, `totalDegree_fTilde_eq`, `det_saitoMatrix_etaTilde_of_mem`, `det_saitoMatrix_etaTilde`, `etaTilde_mem_logDerAffineSubmodule`, `catB2BasisOfMem`, `catB2Basis`, `span_etaTilde_eq_logDerAffineSubmodule` |

See `## Formalization Notes` for formalization notes on minor typographical slips in the introductory section.
