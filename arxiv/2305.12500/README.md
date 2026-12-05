# Sharp Bounds for Second Hankel Determinant of Logarithmic Coefficients (`arXiv:2305.12500v1`)

Lean 4 formalization of Sanju Mandal, Partha Pratim Roy, and Molla Basir Ahamed, *Sharp bounds for second Hankel determinant of logarithmic coefficients for certain classes of univalent functions*, `arXiv:2305.12500v1` (2023-05-21, original language: English).

**Upfront mathematical note:** The upper bound asserted in `Theorem 2.1` (`\|H_{2,2}(F_f/2)\| \le (1272 + 113\sqrt{678})/32856`) holds, **but its sharpness claim (`main.tex:337`) is false** and has a counterexample formalized in Lean under standard Lean axioms (`Papers.arxiv_2305_12500.not_exists_isStarlikeSymmetricPoints_norm_logHankelDet_eq`). Using fourth-order Schur parameterization, the true sharp bound on $\mathcal{S}^*_S$ is $1/8$ (`norm_logHankelDet_two_two_le_one_eighth`), attained by `Example 1` (`f_2(z) = z/(1 - z^2)`). All other results—including `Theorem 2.3` and its sharpness $13/1080$ (verified via $g^*(z) = \frac{1}{2}\log\frac{1+z}{1-z}$) and `Example 2`—hold and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` and `## Refuted Key Results` below.

## Formalization Notes

The notes below record mathematical discrepancies verified in Lean 4 against `main.tex` (`arXiv:2305.12500v1`, 2023-05-21).

1. **Refuted sharpness claim in `Theorem 2.1` (`\label{th-2.1}`, `main.tex:337`, `arXiv:2305.12500v1`) and pole of `f₁` (`main.tex:401`)**:
   - **Claimed**: Equality holds in `|H_{2,2}(F_f/2)| ≤ (1272 + 113√678)/32856` for `f₁(z) = z / (1 - r₁ z) ∈ S^*_S`, where `r₁` is defined in `main.tex:401`.
   - **Verified discrepancy**: While the upper bound itself holds (`Papers.arxiv_2305_12500.starlikeSymm_norm_logHankelDet_two_two_le`), passing to triangle inequalities on the individual moduli `|c₃|` and `|c₄|` ignores cancellation governed by the fourth-order Schur parameters. Using `Complex.IsSchwarzMap.exists_coeff_one_to_four_repr` (`EfraimidisCoeff`), every `f ∈ S^*_S` actually satisfies `‖logHankelDet f 2 2‖ ≤ 1/8` (`Papers.arxiv_2305_12500.norm_logHankelDet_two_two_le_one_eighth`), strictly below `(1272 + 113√678)/32856` (`Papers.arxiv_2305_12500.one_eighth_lt_starlikeSymmBound`). Thus sharpness of `(1272 + 113√678)/32856` is false (`Papers.arxiv_2305_12500.not_exists_isStarlikeSymmetricPoints_norm_logHankelDet_eq`, with non-vacuity witness `Papers.arxiv_2305_12500.exists_isStarlikeSymmetricPoints`), and the true supremum on `S^*_S` is `1/8` (`Papers.arxiv_2305_12500.sSup_norm_logHankelDet_starlikeSymm`), attained by `f₂(z) = z / (1 - z²)` (`Papers.arxiv_2305_12500.starlikeSymmExampleTwo`). Moreover, the candidate parameter `r₁` in `main.tex:401` satisfies `r₁ > 1` (`Papers.arxiv_2305_12500.one_lt_starlikeSymmCandidateParam`), placing a pole at `z = 1 / r₁ ∈ Metric.ball 0 1` (`Papers.arxiv_2305_12500.not_isStarlikeSymmetricPoints_starlikeSymmCandidateF1`).
   - **Downstream results not formalized (depend on refuted sharpness claim in `Theorem 2.1`)**: None.

2. **Candidate extremal function `g₁` in the proof of `Theorem 2.3` (`\label{th-2.3}`, `main.tex:491-503`, `arXiv:2305.12500v1`)**:
   - **Claimed**: Equality `|H_{2,2}(F_{g₁}/2)| = 13/1080` is attained by `g₁(z) = -(1/r₂) log(1 - r₂ z) ∈ K_S`, where `r₂ = 2 (2/5)^{1/3} (13/7)^{1/6}` (`main.tex:493`).
   - **Verified discrepancy**: Both the upper bound `13/1080` (`Papers.arxiv_2305_12500.convexSymm_norm_logHankelDet_two_two_le`) and its sharpness (`Papers.arxiv_2305_12500.exists_isConvexSymmetricPoints_norm_logHankelDet_eq`) are true. However, `r₂⁶ = 3328 / 175 > 1`, so `r₂ > 1` (`Papers.arxiv_2305_12500.one_lt_convexSymmCandidateParam`), giving a logarithmic singularity at `z = 1 / r₂ ∈ Metric.ball 0 1` (`Papers.arxiv_2305_12500.not_isConvexSymmetricPoints_convexSymmCandidateG1`). In our formalization, sharpness is proved using the odd convex extremal `g*(z) = (1/2) log((1 + z)/(1 - z)) ∈ K_S` (`Papers.arxiv_2305_12500.convexSymmExtremal`, `Papers.arxiv_2305_12500.isConvexSymmetricPoints_convexSymmExtremal`), which corresponds to `(x, y) = (0, 1)` (`ω(z) = z²`) where `N(x, y)` achieves its maximum `3328`.

3. **Minor algebraic typos in the proof of `Theorem 2.1` (`main.tex:355` and `main.tex:372`, `arXiv:2305.12500v1`)**:
   - In `\eqref{eq-2.4}` (`main.tex:355`), the sixth term is printed as `36|c₃|³` rather than `36|c₂|³`; this is immediately corrected in `\eqref{eq-2.5}` and `M(x, y)` (`main.tex:364`), which use `36 y³`.
   - In the displayed formula for `∂M/∂x` (`main.tex:372`), the cross term `-72 x y` coming from `∂/∂x [36 y (1 - x² - y²)]` is omitted; this does not affect the bound `M(x, y) ≤ M_max`, which is proved directly via algebraic Bernstein certificates in `Papers.arxiv_2305_12500.starlikeSymmPolyM_le`.

## Source & Attribution

- **Title**: *Sharp bounds for second Hankel determinant of logarithmic coefficients for certain classes of univalent functions*
- **Author(s)**: Sanju Mandal, Partha Pratim Roy, Molla Basir Ahamed
- **Copyright**: Copyright © 2023 Sanju Mandal, Partha Pratim Roy, Molla Basir Ahamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.12500 (`arXiv:2305.12500v1`); arXiv math.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Sharpness claim in `Theorem 2.1` (`\label{th-2.1}`, `main.tex:337`, `arXiv:2305.12500v1`)**: The paper asserts that equality in $|H_{2,2}(F_f/2)| \le (1272 + 113\sqrt{678})/32856$ is attained for some $f \in \mathcal{S}^*_S$. This claim is disproved under standard Lean axioms by `Papers.arxiv_2305_12500.not_exists_isStarlikeSymmetricPoints_norm_logHankelDet_eq` (with non-vacuity witness `Papers.arxiv_2305_12500.exists_isStarlikeSymmetricPoints`), alongside the sharp fourth-order Schur upper bound `Papers.arxiv_2305_12500.norm_logHankelDet_two_two_le_one_eighth` ($\|H_{2,2}(F_f/2)\| \le 1/8 < (1272 + 113\sqrt{678})/32856$ for all $f \in \mathcal{S}^*_S$), the exact supremum `Papers.arxiv_2305_12500.sSup_norm_logHankelDet_starlikeSymm` ($\sup_{f \in \mathcal{S}^*_S} \|H_{2,2}(F_f/2)\| = 1/8$, attained by `starlikeSymmExampleTwo`), and `Papers.arxiv_2305_12500.not_isStarlikeSymmetricPoints_starlikeSymmCandidateF1` showing that the paper's extremal candidate $f_1(z) = z/(1 - r_1 z)$ (`main.tex:401`) has $r_1 > 1$ (`one_lt_starlikeSymmCandidateParam`) and a pole $1/r_1 \in \mathbb{D}$. See `## Formalization Notes`. Downstream results not formalized (depend on refuted `\label{th-2.1}` sharpness): None (all upper bounds, `Theorem 2.3`, `Example 1`, `Example 2`, and adjusted formulations are formalized under standard Lean axioms).

## Module Map

| Module | Contents |
|---|---|
| `PaperLib.Analysis.UnivalentFunctions.EfraimidisCoeff` | Reusable fourth-order Schur parameterization, Efraimidis Schwarz-coefficient bounds `norm_taylorCoeffZero_three_le` and `norm_taylorCoeffZero_four_le` (`Lemma 2.1`), and Blaschke-pair sharpness |
| `Papers.arxiv-2305.12500.Defs` | `\gamma_4, \gamma_5` (`\eqref{Leq-1.1}`), nine-term `logHankelDet_two_two_eq_taylorCoeffZero`, `IsStarlikeSymmetricPoints` ($\mathcal{S}^*_S$), `IsConvexSymmetricPoints` ($\mathcal{K}_S$), `\eqref{eq-2.1}`, `\eqref{eq-2.2}`, `\eqref{eq-2.7}`, `\eqref{eq-2.8}` |
| `Papers.arxiv-2305.12500.BoundsPoly` | `starlikeSymmPolyM` ($M(x,y)$), `convexSymmPolyN` ($N(x,y)$), and `schurModBound` ($36$-bound Bernstein certificates) |
| `Papers.arxiv-2305.12500.StarlikeSymmetric` | `Theorem 2.1` upper bound, sharp `1/8` bound, `Example 1`, sharpness refutation, and `f_1` radius verification |
| `Papers.arxiv-2305.12500.ConvexSymmetric` | `Theorem 2.3` (`13/1080`), sharp extremal `convexSymmExtremal`, `Example 2` (`35/55296`), and `g_1` radius verification |
| `Papers.arxiv-2305.12500` | Root module re-exporting all paper modules |
