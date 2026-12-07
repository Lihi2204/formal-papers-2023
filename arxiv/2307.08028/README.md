# Differential and Linear Integral Operators Representing Polynomial Covariance Commutation Relations in $C^\infty$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2307.08028v1` inside `namespace Papers.arxiv_2307_08028`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye, *"Differential and linear integral operators representing polynomial covariance commutation relations in $C^\infty$"* (`arXiv:2307.08028v1`, `main.tex`), together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2307_08028` (proved under standard Lean axioms).

1. **Separable-kernel polynomial characterization (Corollary 3.1, `main.tex` lines 322–370; `SeparableKernel.lean`)**:
   - In condition 2(a) (`main.tex` lines 344–349), the exponential formula $c(s) = \exp\bigl(\int_{[\xi_0, s] \cap \Omega_a \cap \Omega_c} \dots\,d\tau\bigr)$ omits the multiplicative initial value $c(\xi_0)$ (so its right-hand side is strictly positive, excluding negative or rescaled solutions such as $a(t) = b(t) = t + 1$, $c(s) = -1 / (s + 1)^2$, $F(t) = t$ on $[0, 1]$), and requires $\lambda \in \mathbb{R} \setminus \{0\}$ (excluding $\lambda = 0$ solutions where $b = 0$ on $\Omega_a$ and $bc$ is constant). In addition, integrating over $[\xi_0, s] \cap \Omega_a \cap \Omega_c$ across zeros of $a$ or $a'$ need not converge when $\Omega_a$ has multiple connected components, and in conditions 2(c)–2(d) (`main.tex` lines 361, 364) the set difference is written $\mathrm{supp}\,a' \setminus \mathrm{supp}\,a \neq \emptyset$ rather than $([\alpha, \beta] \cap \mathrm{supp}\,a) \setminus \mathrm{supp}\,a' \neq \emptyset$ (cf. the proof at `main.tex` lines 428–429).
   - **Counterexamples**: `Papers.arxiv_2307_08028.cor_separable_rep_orig_counterexample_neg_c`, `Papers.arxiv_2307_08028.cor_separable_rep_orig_counterexample_zero_b`, and `Papers.arxiv_2307_08028.cor_separable_rep_orig_false`.
   - **Formalized statement**: `Papers.arxiv_2307_08028.cor_separable_rep_iff` allows $\lambda \in \mathbb{R}$ (requiring $bc$ constant when $\lambda = 0$ and $\Omega_a \neq \emptyset$), restores $c(\xi_0)$ on closed subintervals $[\xi_0, s] \subseteq \Omega_a$, and states the boundary-support conditions with $([\alpha, \beta] \cap \mathrm{supp}\,a) \setminus \mathrm{supp}\,a'$.

2. **Separable-kernel monomial characterization (Corollary 3.4, `main.tex` lines 559–623; `SeparableKernel.lean`)**:
   - The case split between $Q_{[\alpha, \beta]}(a, c) = 0 \wedge n \neq 1$ (item 1, line 576) and $Q_{[\alpha, \beta]}(a, c) \neq 0$ (item 2, line 577) omits the case $Q_{[\alpha, \beta]}(a, c) = 0 \wedge n = 1$, where $k_1 = \delta \neq 0$ (as noted in the proof at `main.tex` lines 628–633). When $Q_{[\alpha, \beta]}(a, c) = 0$ and $n = 1$, both branches of the literal statement hold vacuously even when $ABx \neq \delta BAx$ on $D_{[\alpha, \beta]}$.
   - **Counterexamples**: `Papers.arxiv_2307_08028.cor_separable_monomial_orig_counterexample` ($a(t) = t - 1/2$, $b = c = 1$, $n = 1$, $\delta = 1$ on $[0, 1]$) and `Papers.arxiv_2307_08028.cor_separable_monomial_orig_false`.
   - **Formalized statement**: `Papers.arxiv_2307_08028.cor_separable_monomial_rep_iff` replaces $Q_{[\alpha, \beta]}(a, c) \neq 0$ in item 2 by $Q_{[\alpha, \beta]}(a, c) \neq 0 \lor n = 1$, together with the repairs from item 1 above.

3. **Algebraic slips in the monomial compatibility remark (Remark 3, `main.tex` lines 684, 696, 760, 767, 773, 778, 786, 791, 798, 805; `CompatibilityRemarks.lean`)**:
   - For $a(t) = \nu_0 t^m$, the positivity test expressions on `main.tex` lines 684 and 696 carry an extra factor of $Q_{[\alpha, \beta]}(a, c)$ in the numerator $\frac{Q}{\nu_0} \cdot \frac{Q m (1 - \delta Q^{n-1})}{\beta^{m(1 - \delta Q^{n-1})} - \alpha^{m(1 - \delta Q^{n-1})}}$; when $Q < 0$, line 696 concludes that no real solution $\xi_0 > 0$ exists even when a solution lies in $[\alpha, \beta]$ (unlike the root formula on lines 690–691, which omits the extra $Q$).
   - For $a(t) = \nu_0 + \nu_1 t$, equation (19) (`main.tex` line 760, propagated to lines 767, 773, 778, and 791) writes $\frac{1}{\nu_1}$ instead of $\nu_1$ when inverting $\frac{1}{\nu_1(1 - \delta Q^{n-1})}$; line 786 omits the factor $\nu_1$ in the denominator $2\nu_1$ of $Q = \frac{(\nu_0 + \nu_1 \beta)^2 - (\nu_0 + \nu_1 \alpha)^2}{2\nu_1}$; and lines 798 and 805 write $\frac{Q}{\nu_0}$ in place of $\nu_1 Q$.
   - **Counterexamples**: `Papers.arxiv_2307_08028.remark_monomial_power_pos_root_orig_counterexample` and `Papers.arxiv_2307_08028.remark_monomial_affine_not_log_orig_counterexample`.
   - **Amended statements**: `Papers.arxiv_2307_08028.remark_monomial_power_pos_root_iff`, `Papers.arxiv_2307_08028.remark_monomial_affine_not_log`, `Papers.arxiv_2307_08028.remark_monomial_affine_pos_root_iff`, `Papers.arxiv_2307_08028.remark_monomial_affine_zero_exp`, and `Papers.arxiv_2307_08028.remark_monomial_affine_neg_base_rat_roots`.

4. **Denominator exponent in the parametric affine example (Example 3.6, `main.tex` line 889; `Examples.lean`)**:
   - On `main.tex` line 889, $c(t)$ is written $\frac{(\xi_0 + 2\gamma_0)^3}{(t + 2\gamma_0)^2}$ with exponent $2$ in the denominator, whereas the operator display on line 894 and the subsequent remark on line 911 use $(s + 2\gamma_0)^3$. With exponent $2$, neither $Q_{[0, 1]}(a, c) = 2$ nor $ABx = BA^2 x$ on $D_{[0, 1]}$ holds under $(2\gamma_0 + \xi_0)^3 = 8\gamma_0(1 + 2\gamma_0)$.
   - **Counterexample**: `Papers.arxiv_2307_08028.ex_affine_abba2_sq_denom_counterexample` ($\gamma_0 = 1/2$, $\xi_0 = 1$, $\lambda = 1$ on $[0, 1]$).
   - **Formalized statement**: `Papers.arxiv_2307_08028.affineParamC` and `Papers.arxiv_2307_08028.ex_affine_abba2` use denominator $(s + 2\gamma_0)^3$.

5. **Omitted factor $a(t)$ in the integral characterization of $AB = BA^n$ (Lemma 4, `main.tex` lines 1024, 1035, and the proof of Theorem 2, line 1079; `DiffIntOperator.lean`)**:
   - For $(Ax)(t) = a(t)\frac{dx}{dt}$ and $(Bx)(t) = \int_\alpha^\beta k(t, s) x(s)\,ds$, differentiation under the integral sign gives $(ABx)(t) = a(t) \int_\alpha^\beta \frac{\partial k(t, s)}{\partial t} x(s)\,ds$, but `main.tex` lines 1024, 1035, and 1079 omit the factor $a(t)$ on the left-hand side of the integral equivalence (whereas the PDE in Theorem 2, `main.tex` line 1067, retains $a(t)$).
   - **Counterexamples**: `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_nonzero_counterexample` (with $a \neq 0$, $k \neq 0$, $A \neq 0$, $B \neq 0$, and $a(0) = a(1) = 0$ on $[0, 1]$), `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_orig_counterexample`, and `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_orig_false`.
   - **Amended statements**: `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_repaired`, `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_repaired_apply`, and `Papers.arxiv_2307_08028.lem_repre_AB_eq_BAn_repaired_linearMap`.

6. **Sign under fractional power in the Riccati example (`main.tex` line 1117; `Examples.lean`)**:
   - In the real-valued separation-of-variables example on $(0, 1)$ (`main.tex` lines 1086–1121), line 1117 writes $e(s) = \frac{1}{(s(s - 1))^{3/2}\lambda_2 - 4s^3 + 6s^2 - 2s}$ for $0 < s < 1$ and $\lambda_2 \in \mathbb{R} \setminus \{0\}$. For every $s \in (0, 1)$, $s(s - 1) < 0$ so $(s(s - 1))^3 < 0$ has no real square root.
   - **Counterexample**: `Papers.arxiv_2307_08028.ex_diff_int_abba2_neg_base_no_real_sqrt`.
   - **Formalized statement**: `Papers.arxiv_2307_08028.riccatiE` and `Papers.arxiv_2307_08028.ex_diff_int_abba2_riccati_solution` replace $s(s - 1)$ by $s(1 - s) > 0$ on $(0, 1)$.

## Source & Attribution

- **Title**: *Differential and linear integral operators representing polynomial covariance commutation relations in $C^\infty$*
- **Author(s)**: Domingos Djinja, Sergei Silvestrov, Alex Behakanira Tumwesigye
- **Copyright**: Copyright © 2023 Domingos Djinja, Sergei Silvestrov, Alex Behakanira Tumwesigye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.08028 (`arXiv:2307.08028v1`, `arXiv:2307.08028`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, examples, and parameter compatibility remarks from `arXiv:2307.08028v1` are formalized and verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

Throughout the formalization, compact intervals $[\alpha, \beta]$ carry the standard nondegeneracy hypothesis $\alpha < \beta$ so that differentiation within `Set.Icc α β` is uniquely determined (`UniqueDiffOn ℝ (Set.Icc α β)`), and real fractional power formulas carry explicit positivity hypotheses on their bases (while negative-base rational-exponent root criteria are formulated directly in terms of real $l_2$-th roots). Minor statement discrepancies in `arXiv:2307.08028v1` are documented in `## Formalization Notes` alongside compiling counterexamples and amended statements.

## Module Map

| Module | Mathematical content | Source correspondence (`arXiv:2307.08028v1`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2307_08028.Preliminaries` | Dense-span vanishing for continuous linear operators and functionals (`lemma_clf_vanish_of_dense_span`), support-measure vanishing on $[\alpha, \beta]$ (`support_inter_eq_empty_of_volume_eq_zero`), and the fundamental lemma of the calculus of variations on $[\alpha, \beta]$ (`eqOn_zero_Icc_of_forall_zeroBoundary_integral_mul_eq_zero`) | Section 2 (Lemma 1, lines 203–221) and Section 3 (Lemma 2, lines 303–320) |
| `Papers.arxiv_2307_08028.SmoothIcc` | Real algebra `SmoothIcc α β` ($C^\infty[\alpha, \beta]$), zero-boundary submodule `zeroBoundarySubmodule α β` ($D_{[\alpha, \beta]}$), weighted differentiation `mulDiffOp`, smooth bivariate kernels `SmoothIccSq α β` ($C^\infty([\alpha, \beta]^2)$), kernel integral operators `integralKernelOp`, iterated kernels `iteratedKernel`, and polynomial action `polyKernelSum` | Section 2 & Section 3 (equation (2), lines 196–199, 225–244, 263–288) |
| `Papers.arxiv_2307_08028.IntDiffOperator` | Integral-differential operator commutation $ABx = BF(A)x$ on $C^\infty[\alpha, \beta]$ (`thm_int_diff_op_whole`), on $D_{[\alpha, \beta]}$ (`thm_int_diff_op_zero_boundary`, `thm_int_diff_op_cond_zero_boundary_iff`), and the kernel PDE $-\partial_s[b(s)k(t,s)] = b(t)\partial_t F_n(k(t,s))$ when $F(0) = 0$ (`thm_int_diff_op_pde_iff`) | Section 3, Theorem 1 (`main.tex` lines 232–299) |
| `Papers.arxiv_2307_08028.SeparableKernel` | Separable-kernel PDE (`cor_separable_pde_iff`), repaired necessary and sufficient characterizations of $ABx = BF(A)x$ (`cor_separable_rep_iff`) and $ABx = \delta BA^n x$ (`cor_separable_monomial_rep_iff`), counterexamples to the literal statements, and non-vacuity witness (`cor_separable_rep_nontrivial_witness`) | Section 3, Corollary 3.1 (lines 322–446) and Corollary 3.4 (lines 559–634) |
| `Papers.arxiv_2307_08028.Examples` | Constant-coefficient (`ex_const_coeffs`), orthogonal/disjoint-support (`ex_zero_inner_disjoint_supp`), logarithmic (`ex_log2_ab_eq_ban`), parametric affine and commutator difference (`ex_affine_abba2`, `remark_affine_defect`, `remark_affine_defect_of_op_ne_zero`), and differential-integral Riccati (`ex_diff_int_abba2_pde`, `ex_diff_int_abba2_riccati_ode`, `ex_diff_int_abba2_riccati_solution`, `ex_diff_int_abba2_exp_solutions`) examples | Section 3 Examples and Remark (`main.tex` lines 448–474, 637–649, 844–932, 1086–1121) |
| `Papers.arxiv_2307_08028.CompatibilityRemarks` | Polynomial compatibility equations (`remark_poly_compat_*`), reconstruction of $a$ from $b$ (`remark_reconstruct_a_from_b`), and monomial power/affine compatibility equations and root analyses (`remark_monomial_*`, `remark_irrational_exp_no_rational_rep`) | Section 3 Remarks (`main.tex` lines 476–534, 651–829) |
| `Papers.arxiv_2307_08028.DiffIntOperator` | Differential-integral iterated kernel formula for $BA^n$ (`lem_diff_int_op_iter`), repaired integral characterization of $AB = BA^n$ (`lem_repre_AB_eq_BAn_repaired`), PDE characterization of $AB = BF(A)$ when $a(\alpha) = a(\beta) = 0$ and $F(0) = 0$ (`thm_rep_diff_int_op`, `thm_rep_diff_int_op_monomial`), counterexamples, and non-vacuity witnesses (`thm_rep_diff_int_op_nonzero_witness`) | Section 3, Lemma 3, Lemma 4, and Theorem 2 (`main.tex` lines 935–1084) |
