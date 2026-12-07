# Linear multistep methods with repeated global Richardson extrapolation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. Fekete and L. Lóczi, *Linear multistep methods with repeated global Richardson extrapolation* (`arXiv:2307.01345v2`).

## Formalization Notes

1. **Insufficient starting-value hypothesis `\boxed{a3}` in Theorem `\label{convergencethm}`
   (`FL_ArXiv.tex:184-198, 219`)**:
   - **Compiled claim**: Assumption `\boxed{a3}` asks only that for $h \in [0, h_0]$ the $k$
     starting values $\{y_0(h), \dots, y_{k-1}(h)\}$ each be $\mathcal{O}(h^p)$-close to the exact
     solution values (with `FL_ArXiv.tex:185` also writing $y(0), \dots, y((k-1)h)$ with an
     implicit $t_0 = 0$ shift rather than $y(t_0 + j h)$). Step 3 of the proof of Theorem
     `\label{convergencethm}` (`FL_ArXiv.tex:219`) argues that $d_0 = \mathcal{O}(h^p)$ from
     `\boxed{a3}` suffices to invoke E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary
     Differential Equations I: Nonstiff Problems* (1993), Section III.9, Theorem 9.1 to obtain
     the asymptotic global error expansion `\eqref{globerror}` in powers of $h$.
   - **Mathematical issue**: Mere $\mathcal{O}(h^p)$-closeness of the starting values without an
     asymptotic expansion in powers of $h$ does not imply an asymptotic global error expansion or
     order-$p + 1$ convergence of $r_n^{[1]}(h)$. For Forward Euler (`abGeneral 1`, $k = p = 1$)
     on $y'(t) = 0$, $y(0) = 0$ over $[0, 1]$ with oscillatory starting values
     $y_0(h) = h \sin(\pi / (2 h))$ ($y_0(0) = 0$), assumptions `\boxed{a1}`–`\boxed{a4}` all
     hold with constant $C_0 = 1$, yet $y_n(h) = y_0(h)$ and along $h_m = 1 / (4 m + 1)$ we have
     $r_n^{[1]}(h_m) - y(1) = 2 y_{2n}(h_m / 2) - y_n(h_m) = -h_m$, so
     $r_n^{[1]}(h) - y(1) \ne \mathcal{O}(h^2)$.
   - **Formalization**:
     - Counterexample verified in `Papers.arxiv_2307_01345.convergencethm_counterexample_without_starting_expansion`
       (`Papers/arxiv_2307_01345/Convergence.lean`).
     - Adjusted formulations in `Papers/arxiv_2307_01345/Convergence.lean`:
       - `HasLMMStartingExpansion` and `convergencethm_general` assume the truncated asymptotic
         starting-value error expansion required by Hairer–Nørsett–Wanner Theorem 9.1.
       - `hasLMMStartingExpansion_of_contDiff`, `convergencethm_general_of_contDiff_start`, and
         `convergencethm` prove that `\boxed{a3}` together with $C^{p+\ell}$ (respectively
         $C^{p+3}$) smoothness of $h \mapsto y_j(h) - y(t_0 + j h)$ implies the required starting
         expansion and yields full order-$p + \ell$ convergence.

## Source & Attribution

- **Title**: *Linear multistep methods with repeated global Richardson extrapolation*
- **Author(s)**: Imre Fekete, Lajos Lóczi
- **Copyright**: Copyright © 2023 Imre Fekete, Lajos Lóczi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.01345 (`arXiv:2307.01345v2`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, theorems, corollaries, and proofs from Sections 1–3 of `FL_ArXiv.tex` (`arXiv:2307.01345v2`) are formalized in Lean 4:

- **Repeated Global Richardson Extrapolation (RGRE) and Order Cancellation (`Defs.lean`)**:
  - Recursive definition `rgreSeq` of $r_n^{[\ell]}(h)$ and explicit closed forms `rgreOne`, `rgreTwo`, `rgreThree` for $\ell = 1, 2, 3$ (`\eqref{egyszeresRE}`–`\eqref{haromszorosRE}`).
  - Equivalence `multipleRE_eq_rgreTwo` of multiple Richardson extrapolation $r_n^{\mathrm{multiple}}(h)$ with $r_n^{[2]}(h)$ (Remark `\label{rem:ismeteltRE}`).
  - Affine weight representation (`rgreWeight`, `sum_rgreWeight_eq_one`, `sum_rgreWeight_mul_inv_two_pow_eq_zero`), dyadic grid family adapter `dyadicGridFamily`, asymptotic expansion predicate `HasAsymptoticErrorExpansion`, and order-$p + \ell$ error-cancellation theorem `rgreSeq_sub_exact_norm_le` (plus `rgreOne_sub_exact_norm_le`, `rgreTwo_sub_exact_norm_le`, `rgreThree_sub_exact_norm_le`). Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Companion Matrix, Kronecker Minimal Polynomial, and Strict Stability (`KroneckerStability.lean`)**:
  - Backward-ordered companion matrix `paperCompanionMatrix` $A \in \mathbb{R}^{k \times k}$ (`\eqref{Amatrixdef}`), normalized rescaling `normalizeLMM`, exact characteristic polynomial `charpoly_paperCompanionMatrix`, eigenvector $1$ under consistency (`paperCompanionMatrix_mulVec_ones_of_isConsistent`, Remark at `FL_ArXiv.tex:188-190`), and strict root condition `SatisfiesPaperStrictRootCondition` (`\boxed{a4}`).
  - Coincidence of minimal polynomials $\mathfrak{M}_{M \otimes I_m} = \mathfrak{M}_M$ (`minpoly_kroneckerMap_one`, Lemma `\label{kroneckerminimal}`), eigenvalue multiplicity, and power-boundedness of $S = A \otimes I_m$ (`kroneckerMap_one_powerBounded_of_strictRootCondition`, Step 4 of Theorem `\label{convergencethm}`).
  - Root structure and strict root condition on canonical `LinearMultistep.adamsMethod`, `ab2`, `ab3`, and `am2`. Proved under standard Lean axioms.
- **General Base Method Families (`BaseMethods.lean`)**:
  - General $k$-step explicit Adams--Bashforth (`abGeneral k`, order $k$), implicit Adams--Moulton (`amGeneral k`, order $k + 1$), and normalized BDF (`bdfGeneral k`, order $k$) methods, together with uniqueness characterizations (`isConsistentOfOrder_adamsBashforth_iff_eq_abGeneral`, `isConsistentOfOrder_adamsMethod_iff_eq_amGeneral`), agreement with canonical fixed-step instances (`abGeneral_{one,two,three,four}`, `amGeneral_one`, `bdfGeneral_{one,two,three,seven}`), strict root condition and zero-stability for `abGeneral k` ($k \ge 1$), `amGeneral k` ($k \ge 1$), and `bdfGeneral k` ($1 \le k \le 6$), and zero-instability of `bdfGeneral 7`. Proved under standard Lean axioms.
- **Companion GLM One-Step Reformulation (`GLMReformulation.lean`)**:
  - Discrete multistep trajectories `IsLMMTrajectory` (`\eqref{multistepdefn}`), backward-ordered reference stage profile `lmmRefProfile`, ODE smoothness bootstrapping (`contDiffOn_ode_solution`), global cutoff extension (`exists_contDiff_ode_extension`), and `exists_lmm_glm_reformulation` establishing `\eqref{onestepreformulation}` and Steps 1–4 of Theorem `\label{convergencethm}` via Banach contraction and the implicit function theorem (including unconditional trajectory equivalence for explicit LMMs and local contraction-branch equivalence for implicit LMMs). Proved under standard Lean axioms.
- **Convergence Acceleration Theorem and Corollary (`Convergence.lean`)**:
  - Starting-value error expansion `HasLMMStartingExpansion` and smooth-procedure theorem `hasLMMStartingExpansion_of_contDiff` under standard Lean axioms.
  - Full asymptotic global error expansion (`hasAsymptoticErrorExpansion_of_lmm`) and Theorem `\label{convergencethm}` (`convergencethm_general`, `convergencethm_general_of_contDiff_start`, `convergencethm`), plus Corollary `\label{maincorollary}` for general families (`maincorollary_abGeneral`, `maincorollary_amGeneral`, `maincorollary_bdfGeneral`) and canonical fixed-step methods (`maincorollary_ab2`, `maincorollary_ab3`, `maincorollary_am2`, `maincorollary_bdf2`, `maincorollary_bdf3`), verified jointly on the 2-dimensional harmonic oscillator witness `convergencethm_nonvacuous_harmonic_ab2`.
  - Formalized sharpness counterexample `convergencethm_counterexample_without_starting_expansion` (proved under standard Lean axioms; see `## Formalization Notes`).
- **Linear Stability Analysis (`LinearStability.lean`)**:
  - Regions of absolute stability `lmmStabilityRegion` ($\mathcal{S}_{\mathrm{LMM}}$) and `rgreStabilityRegion` ($\mathcal{S}_{\mathrm{RGRE}}^{[\ell]}$) on $y' = \lambda y$.
  - Two-sided inclusion $\bigcap_{j=0}^\ell (2^j \mathcal{S}_{\mathrm{LMM}}) \subseteq \mathcal{S}_{\mathrm{RGRE}}^{[\ell]} \subseteq \mathcal{S}_{\mathrm{LMM}}$ (`iInter_pow_two_smul_subset_rgreStabilityRegion`, `rgreStabilityRegion_subset_lmmStabilityRegion`, Lemma `\label{stabregionlemma}`).
  - Preservation of $A(\alpha)$-stability angles (`hasAAlphaStability_rgreStabilityRegion_iff`, `bdf_rgre_aAlphaStabilityAngle_eq`, `bdfGeneral_rgre_aAlphaStabilityAngle_eq`, Lemma at `FL_ArXiv.tex:357-359`) and exact $A$-stability witness `aAlphaStabilityAngle_rgre_bdfGeneral_two` ($\alpha = \pi / 2$ for $\mathrm{BDF}2$-$\ell\mathrm{GRE}$).
  - Exact equality $\mathcal{S}_{\mathrm{RGRE}}^{[\ell]} = \mathcal{S}_{\mathrm{LMM}}$ when $\mathcal{S}_{\mathrm{LMM}}$ is convex and contains $0$ (`rgreStabilityRegion_eq_lmmStabilityRegion_of_convex`, instantiated to `abGeneral`, `amGeneral`, `bdfGeneral`, and unconditionally to `am2` in `rgreStabilityRegion_am2_eq`, Lemma `\label{convexlemma}`). Proved under standard Lean axioms.

### Scope Notes

- As detailed in `## Formalization Notes`, unaugmented `\boxed{a3}` (`FL_ArXiv.tex:184-185`) without an asymptotic expansion in powers of $h$ does not yield order-$p + 1$ convergence (`convergencethm_counterexample_without_starting_expansion`); our convergence theorems therefore either assume `HasLMMStartingExpansion` directly or derive it via `hasLMMStartingExpansion_of_contDiff` from `\boxed{a3}` plus $C^{p+\ell}$ (or $C^{p+3}$) smoothness of the starting errors, and generalize the implicit $t_0 = 0$ notation in `FL_ArXiv.tex:185` to arbitrary $t_0$. For implicit LMMs, `hbranch` isolates the local root branch near the exact solution $y$. In `LinearStability.lean`, `rgreStabilityRegion` quantifies over all dyadic levels $0 \le j \le \ell$ matching Lemma `\label{stabregionlemma}` (`FL_ArXiv.tex:292-296`) rather than the `FL_ArXiv.tex:287` typo `1 \le j \le \ell`.
- Section 4 (`\label{secnumerics}`) consists of numerical MATLAB experiments and empirical convergence tables and plots rather than formal theorems.

## Module Structure

- `Papers/arxiv_2307_01345/Defs.lean`: RGRE operators, closed forms for $\ell = 1, 2, 3$, multiple RE equivalence, and asymptotic error-expansion cancellation.
- `Papers/arxiv_2307_01345/KroneckerStability.lean`: Companion matrix spectral properties, Kronecker product minimal polynomial invariance, power boundedness, and Adams root condition.
- `Papers/arxiv_2307_01345/BaseMethods.lean`: General $\mathrm{AB}k$, $\mathrm{AM}k$, and $\mathrm{BDF}k$ families, consistency orders, uniqueness, strict root condition, and zero-stability.
- `Papers/arxiv_2307_01345/GLMReformulation.lean`: Smooth ODE cutoff extension and canonical companion-GLM one-step reformulation (Steps 1–4).
- `Papers/arxiv_2307_01345/Convergence.lean`: Starting-value expansion, Theorem `\label{convergencethm}`, Corollary `\label{maincorollary}`, counterexample, and 2D harmonic oscillator witness.
- `Papers/arxiv_2307_01345/LinearStability.lean`: Stability region inclusions, $A(\alpha)$-stability angle invariance, and convexity equality.
