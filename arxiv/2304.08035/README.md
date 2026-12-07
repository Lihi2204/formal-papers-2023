# Formalization of `arXiv:2304.08035v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Subhankar Mondal and M. Thamban Nair, *A source identification problem in
a bi-parabolic equation: convergence rates and some optimal results* (`arXiv:2304.08035v2`,
`2023-04-17` preprint).

All declarations live in `namespace Papers.arxiv_2304_08035` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms or
megatheorems, and zero open-conjecture hypotheses.

## Formalization Notes

Statement discrepancies observed between the compiled TeX of Subhankar Mondal and M. Thamban
Nair, *A source identification problem in a bi-parabolic equation: convergence rates and some
optimal results* (`main.tex`, `arXiv:2304.08035v2`, `2023-04-17`
preprint), and their repaired formal statements in `namespace Papers.arxiv_2304_08035`. Every
counterexample below is proved under standard Lean axioms on genuine weak $H^1_0(\Omega)$
Dirichlet Laplacian eigensystems over $\Omega = (0, 1)^2$ (`unitSquareDomain`) or general
$L^2(\Omega)$ data satisfying the source's standing assumptions.

---

### 1. Example 3.3: Differentiability Corner at $t = \pi/2$

- **Source location**: Section 3, Example 3.3 (`main.tex`,
  `arXiv:2304.08035v2`, lines 350–356), citing Assumption 3.1 (lines 339–345).
- **Note**: Example 3.3 defines $\psi \colon [0, \pi] \to \mathbb{R}$ piecewise by
  $\psi(t) = \frac{1}{48\sqrt{2}} \cos t$ for $t \in [0, \pi/2]$ and $\psi(t) = \cos t$ for
  $t \in [\pi/2, \pi]$. Although $\psi$ is continuous at $\pi/2$ (both pieces vanish there), its
  left-hand and right-hand derivatives at $\pi/2$ are $-\frac{1}{48\sqrt{2}}$ and $-1$,
  respectively, so $\psi$ is not differentiable at $t = \pi/2$ and does not literally satisfy
  the global differentiability requirement of Assumption 3.1(ii).
- **Formal counterexamples**:
  - `Papers.arxiv_2304_08035.not_differentiableWithinAt_examplePsi_Icc` and
    `Papers.arxiv_2304_08035.not_differentiableAt_examplePsi_pi_div_two` in
    [`StabilityEstimate.lean`](Papers/arxiv_2304_08035/StabilityEstimate.lean) prove that `examplePsi` is not
    differentiable at $\pi / 2$.
  - `Papers.arxiv_2304_08035.not_assumptionMain_examplePsi` proves
    `¬ AssumptionMain examplePsi Real.pi`.
- **Amended formulation & smooth witness**:
  - Theorem 3.5's integration-by-parts argument remains valid whenever $\psi \in C([0, \tau])$ is
    piecewise differentiable with bounded derivatives on $[0, t_{\mathrm{split}}]$ and
    $[t_{\mathrm{split}}, \tau]$ for some $t_{\mathrm{split}} \in [0, \tau]$
    (`PiecewiseAssumptionMain`), proved in `exists_modalEigenvalue_lower_bound_of_piecewise`.
    Example 3.3 satisfies `PiecewiseAssumptionMain` at $t_{\mathrm{split}} = \pi/2$
    (`piecewiseAssumptionMain_examplePsi`).
  - To confirm that literal Assumption 3.1(ii) is also genuinely inhabited without weakening,
    `smoothSignChangePsi` ($\psi(t) = t^6 - \frac{1}{64}$ on $[0, 2]$) gives a $C^\infty$
    sign-changing profile satisfying `AssumptionMain` (`contDiff_smoothSignChangePsi`,
    `assumptionMain_smoothSignChangePsi`).

---

### 2. Lemma 4.6(ii) and (iii): Limit Codomain and Zero-Data Degeneracy

- **Source location**: Subsection 4.2, Lemma 4.6 (`main.tex`, `arXiv:2304.08035v2`, lines 640–647).
- **Discrepancies**:
  1. **Lemma 4.6(ii)**: The limit as $\alpha \to +\infty$ is printed as
     $\lim_{\alpha \to +\infty} \zeta(\alpha) = h^\delta$, mixing the scalar value $\zeta(\alpha)
     \in \mathbb{R}$ with the vector $h^\delta \in L^2(\Omega)$ in place of its norm
     $\|h^\delta\|_{L^2(\Omega)}$.
  2. **Lemma 4.6(iii)**: $\zeta$ is claimed to be strictly increasing on $(0, \infty)$ without
     excluding $h^\delta = 0$, whereas $\zeta(\alpha) \equiv 0$ when $h^\delta = 0$.
- **Formal counterexample**:
  - `Papers.arxiv_2304_08035.not_strictMonoOn_discrepancyVal_zero` in
    [`Discrepancy.lean`](Papers/arxiv_2304_08035/Discrepancy.lean) shows that at $h^\delta = 0$, `discrepancyVal` vanishes
    identically and fails `StrictMonoOn` on $(0, \infty)$.
- **Amended formulations**:
  - `Papers.arxiv_2304_08035.tendsto_discrepancyVal_atTop` proves
    $\zeta(\alpha) \to \|h^\delta\|_{L^2(\Omega)}$ as $\alpha \to +\infty$.
  - `Papers.arxiv_2304_08035.strictMonoOn_discrepancyVal` proves strict monotonicity on
    $[0, \infty)$ under the explicit nonzero-data hypothesis $h^\delta \ne 0$.

---

### 3. Theorem 4.7(i)–(ii): Strict Upper Threshold and Missing $\delta \le 1$ Hypothesis

- **Source location**: Subsection 4.2, Theorem 4.7 (`main.tex`, `arXiv:2304.08035v2`,
  lines 650–662, 689, 773, 789).
- **Discrepancies**:
  1. **Non-strict upper threshold $\xi \delta^\sigma \le \|h^\delta\|_{L^2(\Omega)}$**: Because
     $\zeta(\alpha) < \|h^\delta\|_{L^2(\Omega)}$ for every $\alpha \ge 0$ when $h^\delta \ne 0$,
     equality $\xi \delta^\sigma = \|h^\delta\|_{L^2(\Omega)}$ prevents any $\alpha > 0$ from
     solving $\zeta(\alpha) = \xi \delta^\sigma$ in (ii), or $\zeta(\alpha) = \xi \delta$ in (i) at
     $\delta = 1$.
  2. **Missing $\delta \le 1$ hypothesis when $\sigma \in (0, 1)$**: The proof of (i) infers
     $\xi \delta \le \|h^\delta\|_{L^2(\Omega)}$ from
     $\xi \delta^\sigma \le \|h^\delta\|_{L^2(\Omega)}$ (implicit at line 689), and the proof of
     (ii) uses $\delta \le \delta^\sigma$ at lines 773 and 789. Both inequalities hold for
     $\sigma \in (0, 1)$ and $\delta > 0$ iff $\delta \le 1$. When $\delta > 1$:
     - in (i), one can have $\xi \delta^\sigma < \|h^\delta\|_{L^2(\Omega)} < \xi \delta$, so no
       discrepancy root $\alpha_\delta > 0$ solves $\zeta(\alpha_\delta) = \xi \delta$;
     - in (ii), even when $\xi \delta^\sigma < \|h^\delta\|_{L^2(\Omega)}$ yields a unique root
       $\alpha_\delta > 0$, the error $\|f - f_{\alpha_\delta}^\delta\|_{L^2(\Omega)}$ grows
       linearly in $\delta$ and exceeds $C_{\mathrm{apost}} \varrho^{\frac{2}{p+2}}
       \delta^{\frac{p\sigma}{p+2}} + C_5 \varrho \delta^{1-\sigma}$ for every choice of constants
       $(C_{\mathrm{apost}}, C_5) \in \mathbb{R}^2$.
- **Formal counterexamples** (all in [`APosteriori.lean`](Papers/arxiv_2304_08035/APosteriori.lean) on
  `unitSquareDomain` with `smoothSignChangePsi`):
  - `Papers.arxiv_2304_08035.not_exists_discrepancyParam_eq_norm` and
    `Papers.arxiv_2304_08035.exists_unitSquareDomain_apost_eq_norm_counterexample`:
    nonexistence of $\alpha_\delta > 0$ at equality $\xi \delta^\sigma = \|h^\delta\|_{L^2(\Omega)}$
    ($\delta = 1$).
  - `Papers.arxiv_2304_08035.exists_unitSquareDomain_apost_gt_one_no_root_counterexample`: root
    nonexistence in (i) at $\delta = 4$, $b = 4$, $\sigma = 1/2$, $\xi = 3/2$.
  - `Papers.arxiv_2304_08035.exists_unitSquareDomain_apost_gt_one_rate_counterexample`: rate
    failure in (ii) at $b = 2$, $p = 1$, $\sigma = 1/2$, $\xi = 2$ for arbitrary
    $(C_{\mathrm{apost}}, C_5) \in \mathbb{R}^2$.
- **Amended formulations**:
  - `qrm_err_est_apost_gt_two_sharp` removes $\delta \le 1$ completely for $b > 2$ by assuming the
    direct strict threshold $\xi \delta < \|h^\delta\|_{L^2(\Omega)}$.
  - `qrm_err_est_apost_gt_two`, `qrm_err_est_apost_eq_two`, `qrm_err_est_apost`,
    `qrm_err_est_apost_of_piecewise`, and `qrm_err_est_apost_of_assumptionMain` restore validity
    for $\xi \delta^\sigma < \|h^\delta\|_{L^2(\Omega)}$ under the added hypotheses $\delta \le 1$
    and strict `<`.
  - `qrmApostOp` and `norm_sub_qrmApostOp_le` extend the order-optimal $0 < p < b - 2$ estimate
    globally to all $\delta > 0$ without threshold restrictions by setting
    $R_{\mathrm{apost}}(h^\delta) = 0$ when $\|h^\delta\|_{L^2(\Omega)} \le \xi \delta$.

---

### 4. Theorem 5.1(i)–(ii): Factor of $2^{\frac{2}{p+2}}$ for the Two-Point Modulus

- **Source location**: Section 5, Theorem 5.1 (`main.tex`, `arXiv:2304.08035v2`,
  lines 877, 900–947).
- **Note**: On line 877, the paper defines the two-point modulus of continuity
  \[
    \omega(\delta, \mathcal{M}) = \sup\bigl\{\|\tilde{f}_1 - \tilde{f}_2\|_{L^2(\Omega)}:
      \tilde{f}_1, \tilde{f}_2 \in \mathcal{M},\; \|\mathbb{T}\tilde{f}_1 -
      \mathbb{T}\tilde{f}_2\|_{L^2(\Omega)} \le \delta\bigr\}.
  \]
  For symmetric, convex, bounded sets $\mathcal{M}$ such as $M_{r, p}$, the two-point modulus
  relates to the one-point modulus $\tilde{\omega}(\delta, \mathcal{M}) =
  \sup\{\|\tilde{f}\|_{L^2(\Omega)}: \tilde{f} \in \mathcal{M},\;
  \|\mathbb{T}\tilde{f}\|_{L^2(\Omega)} \le \delta\}$ by $\omega(\delta, \mathcal{M}) =
  2\,\tilde{\omega}(\delta / 2, \mathcal{M})$. Theorem 5.1(i) invokes Tautenhahn's one-point
  identity directly for $\omega(\delta, M_{r, p})$ when
  $\frac{\delta^2}{r^2} \in \mathbf{spec}(|\mathbb{T}|^{p+2})$, omitting a factor of
  $2^{\frac{2}{p+2}}$ and shifting the spectral condition from $(\delta/2)^2 / r^2$ to
  $\delta^2 / r^2$; Theorem 5.1(ii) omits the same $2^{\frac{2}{p+2}}$ factor in both conjectured
  upper bounds (and restricts $\delta$ to $r \sup_n |\mu_n|^{\frac{p+2}{2}}$ instead of
  $2 r \sup_n |\mu_n|^{\frac{p+2}{2}}$). Because $2^{\frac{p}{p+2}} \le 2$, Remark 5.4 remains unaffected.
- **Formal counterexamples**:
  - `Papers.arxiv_2304_08035.exists_modulusOfContinuity_gt_literal_minmax_i` (general) and
    `Papers.arxiv_2304_08035.exists_unitSquareDomain_minmax_i_counterexample` (on
    `unitSquareDomain` with `smoothSignChangePsi`, $r = p = 1$) in
    [`SpectralModulus.lean`](Papers/arxiv_2304_08035/SpectralModulus.lean): construct $\delta = r |\mu_0|^{\frac{p+2}{2}}$
    with $\frac{\delta^2}{r^2} \in \mathbf{spec}(|\mathbb{T}|^{p+2})$ for which
    $r^{\frac{2}{p+2}} \delta^{\frac{p}{p+2}} < \omega(\delta, M_{r, p})$ strictly.
  - `Papers.arxiv_2304_08035.exists_unitSquareDomain_minmax_ii_counterexample` in
    [`Optimality.lean`](Papers/arxiv_2304_08035/Optimality.lean): constructs on `unitSquareDomain` with
    `smoothSignChangePsi` small $p \in (0, 1)$ and off-spectrum $\delta > 0$ satisfying
    $\delta \le r \sup_n |\mu_n|^{\frac{p+2}{2}}$ for which both upper bounds in literal
    Theorem 5.1(ii) fail strictly simultaneously.
- **Amended formulations** (in [`SpectralModulus.lean`](Papers/arxiv_2304_08035/SpectralModulus.lean)):
  - `modulusOfContinuity_spectralSourceSet_le`: $\omega(\delta, M_{r, p}) \le
    2^{\frac{2}{p+2}} r^{\frac{2}{p+2}} \delta^{\frac{p}{p+2}}$ for all $r, p, \delta > 0$.
  - `modulusOfContinuity_spectralSourceSet_eq_repaired`: exact equality
    $\omega(\delta, M_{r, p}) = 2^{\frac{2}{p+2}} r^{\frac{2}{p+2}} \delta^{\frac{p}{p+2}}$
    whenever $\frac{(\delta/2)^2}{r^2} \in \mathbf{spec}(|\mathbb{T}|^{p+2})$.
  - `modulusOfContinuity_spectralSourceSet_two_sided_repaired`: sharp two-sided off-spectrum
    bounds with factor $2^{\frac{2}{p+2}}$ for all
    $0 < \delta \le 2 r \sup_n |\mu_n|^{\frac{p+2}{2}}$.
  - `onePointModulus_spectralSourceSet_eq_of_mem_spectrum` and
    `onePointModulus_spectralSourceSet_two_sided`: the corresponding unscaled formulas for the
    one-point modulus $\tilde{\omega}(\delta, M_{r, p})$.

## Source & Attribution

- **Title**: *A source identification problem in a bi-parabolic equation: convergence rates and some
  optimal results*
- **Creators / Authors**: Subhankar Mondal, M. Thamban Nair
- **Copyright**: Copyright © 2023 Subhankar Mondal, M. Thamban Nair (retained under the terms of
  CC BY 4.0)
- **Source Preprint**: [https://arxiv.org/abs/2304.08035](https://arxiv.org/abs/2304.08035)
  (`arXiv:2304.08035v2`, `2023-04-17`; arXiv `math.AP` (2023), `main.tex` and `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties or representations of any kind
  (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: All Lean 4 modules in `Papers/arxiv_2304_08035/`, as well
  as this `README.md`, are an AI-generated mathematical formalization adapted from the source
  preprint.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors
  (Subhankar Mondal and M. Thamban Nair), copyright holders, or Creative Commons is implied.

## Scope & Modeling Notes

- **Compiled-source coverage**: Every formalizable mathematical definition, assumption, lemma,
  theorem, example, and remark in compiled Sections 1–5 of `main.tex`
  (lines 1–1,093, strictly before `\end{document}`, excluding `%`-commented draft fragments) is
  formalized inside `namespace Papers.arxiv_2304_08035`. Section 6 (`conclusion`) is prose summary
  with no formal statements.
- **Spatial PDE & mild-solution framework**: The spatial Dirichlet Laplacian eigensystem
  (`IsDirichletLaplacianEigensystem`) is constructed on genuine weak $H^1_0(\Omega)$ Sobolev
  spaces (`W1p0 volume Ω 2`, `energyFormH1`, `IsDirichletEigenvalue`) with non-asymptotic
  variational Courant–Hilbert Weyl bounds for any nonempty bounded open domain
  $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$). In accordance with the paper's Definition 4.2 and
  equations (2.3) and (4.3) (`main.tex`, lines 279–281, 493–494), the forward and QRM
  bi-parabolic equations are formulated via their $C([0, \tau]; L^2(\Omega))$ mild modal series
  (`forwardMildSolution`, `qrmMildSolution`, `IsQrmMildSolution`), forward/regularized operators
  (`forwardOp`, `qrmForwardOp`, `qrmRegularizer`, `qrmDiscrepancyOp`), and Hilbert scales
  $\mathbb{H}_p$ rather than classical pointwise boundary traces.
- **Domain & assumption witnesses**: Concrete non-vacuity witnesses instantiate every major theorem
  family on the unit square $\Omega = (0, 1)^2$ (`unitSquareDomain`) with both the piecewise
  sign-changing profile of Example 3.3 (`examplePsi`) and a smooth $C^\infty$ polynomial profile
  (`smoothSignChangePsi`).
- **Source discrepancies**: Four statement discrepancies in `arXiv:2304.08035v2`—concerning the
  differentiability corner at $\pi/2$ in Example 3.3, the limit codomain and zero-data degeneracy
  in Lemma 4.6, the strictness and $\delta \le 1$ hypotheses in Theorem 4.7, and the two-point
  factor $2^{\frac{2}{p+2}}$ in Theorem 5.1—are documented with compiling counterexamples and
  sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Module (`Papers.arxiv_2304_08035.*`) | Key mathematical contents |
|:--- |:--- |:--- |
| Sections 1–2 (lines 174–335) | `Preliminaries` | `IsDirichletLaplacianEigensystem`, $\mathbb{H}_p$ scale bridges, $\mu_n(t)$ and modal ODE, `forwardMildSolution`, `forwardOp`, Picard criterion, Lemma 2.1 |
| Section 3 (lines 337–454) | `StabilityEstimate` | Assumption 3.1 (`AssumptionMain`), `PiecewiseAssumptionMain`, Remark 3.2, Example 3.3 + `smoothSignChangePsi`, Remark 3.4, Theorem 3.5, $S_{\varrho, p}$, Theorem 3.6 (`conditional_stability_estimate`) |
| Section 4 intro & 4.1 (lines 456–636) | `QuasiReversibility` | Example 4.1, Definition 4.2 (`IsQrmMildSolution`), $\mathbb{T}_\alpha$ & $\mathbb{T}_\alpha^{-1}$ (`qrmForwardOp`, `qrmRegularizer`, `qrmRegularizerScale`), Theorems 4.3–4.4, Remark 4.5 |
| Section 4.2, part 1 (lines 638–806) | `Discrepancy` | $\mathbb{B}_\alpha$ (`qrmDiscrepancyOp`), $\zeta(\alpha)$ (`discrepancyVal`), Lemma 4.6, `discrepancyParam`, residual stability, $\alpha^{-1}$ bounds |
| Section 4.2, part 2 (lines 649–811) | `APosteriori` | Theorem 4.7 (`qrm_err_est_apost`, sharp & amended forms), `qrmApostOp`, Remark 4.8, Theorem 4.7 counterexamples |
| Section 5, part 1 (lines 812–947) | `SpectralModulus` | $|\mathbb{T}|^\nu$, $\mathcal{D}_\nu$, $|\mathbb{T}|^{-\nu}$, $M_{r, p} \leftrightarrow S_{\varrho, p}$, modulus monotonicity/lower bounds, amended Theorem 5.1, Theorem 5.1(i) counterexamples |
| Section 5, part 2 (lines 900–993) | `Optimality` | Remarks 5.2–5.3, Theorem 5.1(ii) counterexample, `qrmAprioriOp`, worst-case bounds, Remark 5.4 order optimality (`qrmApriori_order_optimal`, `qrmApost_order_optimal`), Remark 5.5 |
