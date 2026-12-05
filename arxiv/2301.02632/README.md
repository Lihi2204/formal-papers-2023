# A note on $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons (`arXiv:2301.02632v1`)

- **Authors**: Mobin Ahmad, Gazala, Mohd Bila (transliterated as Mohd Bilal in the manuscript text)
- **Title**: *A note on $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons*
- **Source**: `arXiv:2301.02632v1` (`math.GM`, submitted 2022-11-30, <https://arxiv.org/abs/2301.02632>)
- **Root Lean Module**: `Papers.arxiv_2301_02632` (`Papers/arxiv_2301_02632.lean`)

## Scope

This formalization covers all compiled mathematical definitions, connection and curvature identities, lemmas, propositions, theorems, corollaries, and the explicit 5-dimensional example in Sections 1–4 of `arXiv:2301.02632v1` (`main.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Two statements in `arXiv:2301.02632v1`—Remark 2.3 `(2.19)` and Corollary 3.3—contain generality or sign discrepancies as stated in the manuscript. Each is proved in its sharp amended form in the main modules, and compiling counterexamples on genuine 5-dimensional $LP$-Kenmotsu manifolds are formalized in `Papers/arxiv_2301_02632/Errata.lean` and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2301.02632v1`) | Lean Module | Key Declarations (`Papers.arxiv_2301_02632.*`) |
|:--- |:--- |:--- |
| Sections 1, 2, 4 (`(1.1)`–`(1.2)`, `(2.1)`–`(2.9)`, `(2.18)`–`(2.19)`, `(4.1)`) | `Papers/arxiv_2301_02632/Defs.lean` | `LorentzianAlmostParacontactMetric`, `IsLPKenmotsu`, `IsNuEinstein`, `HasCanonicalRicciForm`, `IsRicciYamabeSoliton`, `IsGradientRicciYamabeSoliton` |
| Section 2 (`(2.10)`–`(2.22)`, Lemma 2.4, Remark 2.5) | `Papers/arxiv_2301_02632/Preliminaries.lean` | `leviCivitaConnection_zeta`, `apply_curvatureTensor_zeta`, `curvatureTensor_zeta_left`, `curvatureTensor_zeta_right`, `curvatureTensor_zeta_left_right`, `ricciTensor_zeta_right`, `ricciTensor_zeta_zeta`, `ricciOpCLM_zeta`, `mvfderiv_scalarCurvature_zeta`, `hom_ricciOpCLM_zeta`, `hom_ricciOpCLM_zeta_left`, `scalarCurvature_eq_and_ricciTensor_eq_of_const` |
| Section 3 (`(3.1)`–`(3.15)`, Theorem 3.1, Corollaries 3.2–3.4, Theorem 3.5) | `Papers/arxiv_2301_02632/RicciYamabeSolitons.lean` | `ricciYamabeSoliton_lambda_eq_of_const_scalarCurvature`, `ricciSoliton_isShrinkingSoliton`, `yamabeSoliton_isExpandingSoliton`, `einsteinSoliton_isShrinkingSoliton`, `ricciYamabeSoliton_zeta_ricci_and_lambda`, `ricciYamabeSoliton_zeta_regime` |
| Section 4 (`(4.2)`–`(4.13)`, Theorem 4.2, Corollaries 4.3–4.5) | `Papers/arxiv_2301_02632/GradientSolitons.lean` | `IsGradientRicciYamabeSoliton.leviCivitaConnection_lorentzGrad`, `IsGradientRicciYamabeSoliton.curvatureTensor_lorentzGrad`, `IsGradientRicciYamabeSoliton.mvfderiv_potential_sub`, `gradientRicciYamabeSoliton_trivial_of_const_scalarCurvature`, `gradientRicciYamabeSoliton_einstein_and_lambda`, `gradientRicciSoliton_isShrinkingSoliton`, `gradientEinsteinSoliton_isShrinkingSoliton` |
| Section 4 (5-dimensional example manifold setup) | `Papers/arxiv_2301_02632/HalfSpace5.lean` | `E5`, `halfSpace5`, `basePoint5`, `flatConn5`, `isTorsionFree_flatConn5`, `curvatureOperator_flatConn5_const` |
| Section 4 (5-dimensional $LP$-Kenmotsu example) | `Papers/arxiv_2301_02632/Example5D.lean` | `metric5`, `isLorentzianMetric_metric5`, `frame5`, `lpStructure5`, `isLPKenmotsu_lpStructure5`, `curvatureTensor_metric5_apply`, `ricciTensor_metric5_apply`, `scalarCurvature_metric5`, `hasCanonicalRicciForm_lpStructure5`, `isGradientRicciYamabeSoliton_metric5` |
| Remark 2.3 `(2.19)` and Corollary 3.3 counterexamples | `Papers/arxiv_2301_02632/Errata.lean` | `yamabeSoliton_example5D_expanding`, `not_isShrinkingSoliton_of_yamabeSoliton_example5D`, `metric5Warped`, `lpStructure5Warped`, `isLPKenmotsu_lpStructure5Warped`, `ricciTensor_metric5Warped_basePoint5_e0_e2`, `not_hasCanonicalRicciForm_lpStructure5Warped` |

## Formalization Notes

The notes below record two mathematical discrepancies observed while formalizing M. Ahmad, Gazala, and M. Bilal (listed as Mohd Bila in arXiv metadata), *A note on $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons*, `arXiv:2301.02632v1` (`main.tex`), together with compiling Lean 4 counterexamples (`Papers/arxiv_2301_02632/Errata.lean`) and sharp amended theorems (`Papers/arxiv_2301_02632/Preliminaries.lean`, `Papers/arxiv_2301_02632/RicciYamabeSolitons.lean`).

### 1. Remark 2.3, Equation `(2.19)` (`main.tex`, lines 157–162, `arXiv:2301.02632v1`)

- **Statement in source**: Remark 2.3 states that on any $n$-dimensional $LP$-Kenmotsu manifold, the Ricci tensor satisfies
  $$S(E, F) = \left(\frac{r}{n - 1} - 1\right) g(E, F) + \left(\frac{r}{n - 1} - n\right) \nu(E)\nu(F).$$
- **Note**: Contracting this formula with $F = \zeta$ reproduces `(2.16)` ($S(E, \zeta) = (n - 1)\nu(E)$), and in dimension $n = 3$ every $LP$-Kenmotsu manifold satisfies this identity, but in dimensions $n \ge 4$ an $LP$-Kenmotsu manifold need not be $\nu$-Einstein: a warped product $I \times_{e^{-x_n}} F^{n-1}$ over a non-Einstein Riemannian manifold $F^{n-1}$ is $LP$-Kenmotsu while having non-isotropic horizontal Ricci curvature. Consequently, downstream results that invoke `(2.19)` (Lemma 2.4 `(2.20)` and `(2.22)`, Remark 2.5, Theorem 3.1, Corollaries 3.2–3.4, Theorem 4.2, and Corollaries 4.3–4.5) require `HasCanonicalRicciForm` as an explicit hypothesis.
- **Compiling counterexample (`Papers/arxiv_2301_02632/Errata.lean`)**: On the 5-dimensional open half-space `halfSpace5 = {x ∈ ℝ^5 : x_4 > 0}`, the warped-product Lorentzian metric
  $$g_{\mathrm{ex}}(u, w) = e^{-2 x_4}\left(u_0 w_0 + e^{2 x_0} u_1 w_1 + u_2 w_2 + u_3 w_3\right) - u_4 w_4$$
  (`metric5Warped`, `isLorentzianMetric_metric5Warped`) equipped with $\varphi_{\mathrm{ex}}(u) = (u_0, u_1, -u_2, -u_3, 0)$, $\zeta = \partial_4$, and $\nu(u) = -u_4$ (`lpStructure5Warped`) satisfies all $LP$-Kenmotsu axioms (`isLPKenmotsu_lpStructure5Warped`). However, at `basePoint5 = (0, 0, 0, 0, 1)`, its Ricci tensor evaluates to $4 e^{-2} - 1$ on $\partial_0$ and $4 e^{-2}$ on $\partial_2$ (`ricciTensor_metric5Warped_basePoint5_e0_e2`), whereas any metric satisfying `(2.19)` must take equal values on $\partial_0$ and $\partial_2$ because $g_{\mathrm{ex}}(\partial_0, \partial_0) = g_{\mathrm{ex}}(\partial_2, \partial_2) = e^{-2}$ and $\nu(\partial_0) = \nu(\partial_2) = 0$. This yields `not_hasCanonicalRicciForm_lpStructure5Warped : ¬ lpStructure5Warped.HasCanonicalRicciForm`.
- **Amended formalization**: `LorentzianAlmostParacontactMetric.HasCanonicalRicciForm` (`Papers/arxiv_2301_02632/Defs.lean`) is included as an explicit hypothesis in `Preliminaries.lean`, `RicciYamabeSolitons.lean`, and `GradientSolitons.lean` wherever `(2.19)` is used, while results that do not depend on `(2.19)` (`(2.10)`–`(2.17)`, `(2.21)`, and Theorem 3.5) are proved unconditionally for all $LP$-Kenmotsu manifolds.

### 2. Corollary 3.3 (`main.tex`, lines 300–303, `arXiv:2301.02632v1`)

- **Statement in source**: Setting $\sigma = 0$ and $\rho = 1$ (a Yamabe soliton) in Theorem 3.1, Corollary 3.3 computes $\Lambda = \frac{n(n - 1)}{2}$ from `(3.15)` and then concludes that a Yamabe soliton on an $n$-dimensional $LP$-Kenmotsu manifold with constant scalar curvature is shrinking.
- **Note**: For any dimension $n \ge 2$, $\Lambda = \frac{n(n - 1)}{2} > 0$, so the soliton is expanding ($\Lambda > 0$) rather than shrinking ($\Lambda < 0$).
- **Compiling counterexample (`Papers/arxiv_2301_02632/Errata.lean`)**: On the paper's own 5-dimensional $LP$-Kenmotsu manifold `(halfSpace5, metric5, lpStructure5)` (`n = 5`, constant scalar curvature $r = 20$, canonical Ricci form), the trivial Yamabe soliton ($\sigma = 0$, $\rho = 1$, $K = 0$) has $\Lambda = 10 > 0$, so it is expanding (`IsExpandingSoliton 10`) and not shrinking (`¬ IsShrinkingSoliton 10`) (`yamabeSoliton_example5D_expanding`, `not_isShrinkingSoliton_of_yamabeSoliton_example5D`).
- **Amended formalization**: `yamabeSoliton_isExpandingSoliton` (`Papers/arxiv_2301_02632/RicciYamabeSolitons.lean`) proves $\Lambda = n(n - 1) / 2$ and `IsExpandingSoliton Λ` for any $LP$-Kenmotsu manifold of dimension $n \ge 2$ (`1 ≤ m`) with constant scalar curvature and canonical Ricci form admitting a Yamabe soliton ($\sigma = 0$, $\rho = 1$).

## Source & Attribution

- **Original Work**: *A note on $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons*, by Mobin Ahmad, Gazala, and Mohd Bila, `arXiv:2301.02632v1` (<https://arxiv.org/abs/2301.02632>).
- **Copyright**: Copyright (c) 2022 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modification Notice**: This Lean 4 codebase is an adapted work in which the definitions, mathematical statements, and proofs of `arXiv:2301.02632v1` were translated and formalized in Lean 4, with sharp repairs and counterexamples documented in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement of this adaptation by the original authors is implied.
