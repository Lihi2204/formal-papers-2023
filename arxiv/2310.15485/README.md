# A Berry-Esseen Type Theorem for Finite Free Convolution (`arXiv:2310.15485`)

Lean 4 formalization of Octavio Arizmendi and Daniel Perales, *"A Berry-Esseen Type Theorem for Finite Free Convolution"* (`arXiv:2310.15485`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Formalization Notes

The notes below record minor mathematical statement discrepancies in Octavio Arizmendi and Daniel Perales, *"A Berry-Esseen Type Theorem for Finite Free Convolution"* (`arXiv:2310.15485`, `Berry_Esseen_Finite_Freeness.tex`), identified during Lean 4 formalization.

### 1. Theorem 1.1: Standardization Hypothesis $m_2 = 1$ vs. $\kappa_2 = 1$ ($m_2 = \frac{d-1}{d}$)

- **Source location**: `Berry_Esseen_Finite_Freeness.tex`, Section 1, Theorem 1.1 (lines 86–89), compared with Section 3, Lemmas 3.1–3.2 and Propositions 3.3 and 3.5 (lines 213–296).
- **Note**: Theorem 1.1 states the Berry--Esseen bound for a degree-$d$ polynomial $p$ whose empirical root measure $\mu_p$ has first two moments $m_1 = 0$ and $m_2 = 1$. However, by the finite free moment--cumulant relation $m_2 = \frac{d-1}{d}\kappa_2 + \kappa_1^2$ (Remark 2.5, line 195), the rescaled Hermite limit $h_d = D_{1/\sqrt{d}}(H_d)$ satisfies $\kappa_1(h_d) = 0$ and $\kappa_2(h_d) = 1$, which corresponds to $m_2(h_d) = \frac{d-1}{d} \ne 1$. In Section 3 (lines 214, 221, 230, and 278), the authors consistently state and prove the result under the intended finite-free standardization $\kappa_1(p) = 0$ and $\kappa_2(p) = 1$ (equivalently $m_1(p) = 0$ and $m_2(p) = \frac{d-1}{d}$ for $d \ge 2$).
- **Counterexample for $m_2(p) = 1$**: For $d = 2$, let $p(x) = x^2 - 1$, which is monic real-rooted with roots $\pm 1$, $m_1(p) = 0$, and $m_2(p) = 1$ (so $\kappa_2(p) = 2$). For every $n \ge 1$, $D_{1/\sqrt{n}}(p^{\boxplus_2 n}) = x^2 - 1$, whereas $D_{1/\sqrt{2}}(H_2)(x) = x^2 - \frac{1}{2}$ has roots $\pm \frac{1}{\sqrt{2}}$. Hence $L(D_{1/\sqrt{n}}(p^{\boxplus_2 n}), D_{1/\sqrt{2}}(H_2)) = L(x^2 - 1, x^2 - \frac{1}{2}) > 0$ is a strictly positive constant independent of $n$, so no constant $C_2$ satisfies $< C_2 / \sqrt{n}$ for all $n \ge 1$.
- **Formalization resolution**: Proved in `Papers.arxiv_2310_15485.berryEsseen_upper_bound` under $\kappa_1(p) = 0, \kappa_2(p) = 1$ (and in `berryEsseen_upper_bound_of_moments` under $m_1(p) = 0, m_2(p) = \frac{d-1}{d}$ for $d \ge 2$), with the $d = 2$ counterexample formalized in `Papers.arxiv_2310_15485.theorem_one_one_unit_second_moment_counterexample`.

### 2. Proposition 3.4: Single-Point Shift Exclusion $p \ne (x - c)^d$ ($\kappa_2(p) > 0$)

- **Source location**: `Berry_Esseen_Finite_Freeness.tex`, Section 3, Proposition 3.4 (lines 270–272).
- **Note**: Proposition 3.4 states that if $p \ne x^d$ is a real polynomial of degree $d$, then there exists $T > 0$ such that $p^{\boxplus_d t}$ has $d$ distinct real roots for all $t > T$. For $d \ge 2$ and any $c \ne 0$, the shifted power $p(x) = (x - c)^d$ is a monic real-rooted polynomial with $p \ne x^d$, yet $p^{\boxplus_d t}(x) = (x - t c)^d$ has a single root $t c$ of multiplicity $d$ for every $t \in \mathbb{R}$. The hypothesis required by the proof (and by Arizmendi--Perales, *J. Combin. Theory Ser. A* 155 (2018)) is $\kappa_2(p) > 0$, which for monic real-rooted polynomials of degree $d \ge 2$ is equivalent to $p \ne (x - c)^d$ for all $c \in \mathbb{R}$.
- **Formalization resolution**: Proved in `Papers.arxiv_2310_15485.exists_threshold_simple_real_roots_of_finiteFreeCumulant_two_pos` for all $d \ge 2$ and monic degree-$d$ polynomials with $\kappa_2(p) > 0$.

### 3. Proposition 3.5: Sub-Atomic Scale Condition $|m_3(p)| < 3\sqrt{n}$

- **Source location**: `Berry_Esseen_Finite_Freeness.tex`, Section 3, Proposition 3.5 (lines 277–296).
- **Note**: In the proof of Proposition 3.5 (line 292), the deduction from $L(\mu_{q_n}, \mu_h) < \eta$ with $\eta = \frac{\alpha}{3 d \sqrt{n}}$ to the rootwise bound $|\lambda_i(q_n) - \lambda_i(h)| < \eta$ for all $1 \le i \le d$ holds when $d \eta < 1$, i.e., $\alpha = |m_3(p)| < 3\sqrt{n}$ (which holds automatically for all $n \ge 1$ when $d = 3$ since $|m_3(p)| \le 2\sqrt{2} < 3$, and for all $n > d / 9$ for every $d \ge 2$ since $|m_3(p)| < \sqrt{d}$). For $d \ge 4$ and small $n \le \alpha^2 / 9$, the order-statistic shift $\lfloor d \eta \rfloor$ can be $\ge 1$, giving the unconditional lower bound $\min\bigl(\frac{1}{d}, \frac{\alpha}{3 d \sqrt{n}}\bigr)$.
- **Formalization resolution**: Proved in `Papers.arxiv_2310_15485.berryEsseen_lower_bound_subatomic` (for $\alpha < 3\sqrt{n}$), `berryEsseen_lower_bound_deg_three` (for $d = 3$ and all $n \ge 1$), and `berryEsseen_lower_bound_all_nat` (for all $d \ge 2$ and all $n \ge 1$).

### 4. Partition Block-Count Inequality in Equation `(3.1)` and Remark 3.7

- **Source location**: `Berry_Esseen_Finite_Freeness.tex`, Section 3, Equation `(3.1)` (line 245) and Remark 3.7 (line 303).
- **Note**: For a partition $\pi = \{V_1, \dots, V_r\} \in \mathcal{P}(j) \setminus \mathcal{P}_{12}(j)$ having at least one block of size $\ge 3$, the text writes $r \le j / 3$. When $\pi$ also contains blocks of size $1$ or $2$ (for example, $j = 5$, $r = 2$, block sizes $3 + 2$), $r \le j / 3$ does not hold. However, if $\pi$ has any block of size $1$ then $\kappa_\pi(q_n) = 0$ because $\kappa_1(q_n) = 0$, and otherwise every block has size $\ge 2$ with at least one block of size $\ge 3$, yielding $j \ge 3 + 2(r - 1) = 2r + 1$ and hence $r - j/2 \le -1/2$, so the stated exponent bound $|\kappa_\pi(q_n)| \le c^d n^{-1/2}$ holds verbatim (and analogously $j \ge 4 + 2(r - 1) = 2r + 2 \implies r - j/2 \le -1$ when $m_3(p) = 0$).
- **Formalization resolution**: Formalized via this exact case split in `Papers.arxiv_2310_15485.abs_prodCard_finiteFreeCumulant_le_inv_sqrt` and `abs_prodCard_finiteFreeCumulant_le_inv_of_rootMoment_three_eq_zero`.

## Source & Attribution

- **Title**: *A Berry-Esseen Type Theorem for Finite Free Convolution*
- **Author(s)**: Octavio Arizmendi, Daniel Perales
- **Copyright**: Copyright © 2023 Octavio Arizmendi, Daniel Perales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.15485 (`arXiv:2310.15485v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers all definitions, propositions, lemmas, theorems, and remarks of `arXiv:2310.15485` (`Berry_Esseen_Finite_Freeness.tex`, compiled lines 1–369) under standard Lean axioms:

1. **Finite free convolution, truncated $R$-transform, and partition-lattice cumulants** (`Papers.arxiv_2310_15485.FiniteFreeCumulants`, built on `PaperLib.Probability.FiniteFreeProbability.*`):
   - Finite free additive convolution $p \boxplus_d q$, iterated convolution powers $p^{\boxplus_d n}$, real convolution powers $p^{\boxplus_d t}$, polynomial dilation $D_\lambda p$, truncated $R$-transform $\widetilde{\mathcal{R}}_p^d(s)$, and finite free cumulants $\kappa_1(p), \dots, \kappa_d(p)$ (Definition 2.1).
   - Lehner-type cumulant characterization (polynomiality in moments with leading term $\frac{d^n}{(d)_n} m_n(p)$, homogeneity $\kappa_n(D_\lambda p) = \lambda^n \kappa_n(p)$, additivity $\kappa_n(p \boxplus_d q) = \kappa_n(p) + \kappa_n(q)$), coefficient--cumulant formula (Proposition 2.3), moment--cumulant inversion formulas in both directions (Proposition 2.4), and low-order formulas for $\kappa_1, \kappa_2, \kappa_3$ and $m_1, m_2, m_3$ (Remark 2.5).
   - Empirical root measure $\mu_p = \frac{1}{d}\sum_{i=1}^d \delta_{\lambda_i}$ and polynomial Lévy distance $L(p, q) = d_{\mathrm{L}}(\mu_p, \mu_q)$ (Section 2.3).
   - Root support bound $|\lambda_i| < \sqrt{d - 1}$ for standardized real-rooted polynomials ($\kappa_1(p) = 0$, $\kappa_2(p) = 1$) (Lemma 3.1) and explicit uniform cumulant bound $\max_{2 \le s \le d} |\kappa_s(p)| < c_d$ (Lemma 3.2).

2. **Berry--Esseen $O(n^{-1/2})$ upper bound and $O(n^{-1})$ third-moment refinement** (`Papers.arxiv_2310_15485.BerryEsseenUpper`):
   - Cumulant product decay $|\kappa_\pi(q_n)| \le c_d^d / \sqrt{n}$ on $\mathcal{P}(j) \setminus \mathcal{P}_{12}(j)$ for $q_n = D_{1/\sqrt{n}}(p^{\boxplus_d n})$ (`abs_prodCard_finiteFreeCumulant_le_inv_sqrt`) and signed-coefficient proximity $|a_j^{q_n} - a_j^{h_d}| \le c_d^d K_1(d) / \sqrt{n}$ (`abs_signedCoeff_sub_rescaledHermitePoly_le`).
   - Explicit constant $C_d > 0$ depending only on $d$ such that $L(D_{1/\sqrt{n}}(p^{\boxplus_d n}), D_{1/\sqrt{d}}(H_d)) < C_d / \sqrt{n}$ for all $n \ge 1$ (`berryEsseen_upper_bound`, `berryEsseen_upper_bound_of_moments`; Theorem 1.1 and Proposition 3.3).
   - Improved $O(1/n)$ convergence rate when $m_3(p) = 0$ (`berryEsseen_upper_bound_of_rootMoment_three_eq_zero`; Remark 3.7).

3. **Asymptotic real-rootedness, $\Omega(n^{-1/2})$ lower bound, and witnesses** (`Papers.arxiv_2310_15485.AsymptoticRealRoots`):
   - Existence of $T > 0$ such that $p^{\boxplus_d t}$ splits into $d$ distinct simple real roots for all $t > T$ whenever $\kappa_2(p) > 0$ (`exists_threshold_simple_real_roots_of_finiteFreeCumulant_two_pos`; Proposition 3.4).
   - Matching lower bound $L(D_{1/\sqrt{n}}(p^{\boxplus_d n}), D_{1/\sqrt{d}}(H_d)) \ge \frac{|m_3(p)|}{3 d \sqrt{n}}$ when $m_3(p) \ne 0$ in the sub-atomic regime $|m_3(p)| < 3\sqrt{n}$ (including all $n \ge 1$ for $d = 3$ and all $n > d / 9$ for every $d \ge 2$), plus the unconditional lower bound $\min\bigl(\frac{1}{d}, \frac{|m_3(p)|}{3 d \sqrt{n}}\bigr)$ for all $n \ge 1$ (`berryEsseen_lower_bound_subatomic`, `berryEsseen_lower_bound_deg_three`, `berryEsseen_lower_bound_all_nat`; Proposition 3.5).
   - Joint intended-domain witness $p_0(X) = X^3 - X - \frac{1}{6}$ (`berryEsseen_joint_witness`; Remark 3.6) and the unit-second-moment counterexample $p_1(X) = X^2 - 1$ (`theorem_one_one_unit_second_moment_counterexample`).

## Statement Correspondence

| Source Item (`Berry_Esseen_Finite_Freeness.tex`, `arXiv:2310.15485`) | Lean Declaration (`Papers.arxiv_2310_15485`) |
|:--- |:--- |
| Theorem 1.1 (L86–89) & Proposition 3.3 (L229–232) | `berryEsseen_upper_bound`, `berryEsseen_upper_bound_of_moments` |
| Definition 2.1 (L113–123) | `truncatedRTransform_coeff_eq_finiteFreeCumulant` |
| Section 2.1 Properties (1)–(3) (L129–135) | `finiteFreeCumulant_moment_polynomial_leading`, `finiteFreeCumulant_homogeneity`, `finiteFreeCumulant_additivity` |
| Definition 2.2 (L140–146) | `Finpartition`, `IncidenceAlgebra.mu`, `Finpartition.prodCard` |
| Proposition 2.3 (L164–169) | `signedCoeff_finpartition_cumulant` |
| Proposition 2.4 (L173–183) | `moment_cumulant_inversion_formulas` |
| Remark 2.5 (L185–198) | `lowOrder_cumulants_and_moments` |
| Section 2.3 (L201–208) | `Polynomial.rootDistribution`, `Polynomial.polyLevyDist` |
| Lemma 3.1 (L213–215) | `abs_root_lt_sqrt_sub_one`, `abs_rootMoment_le_sqrt_sub_one_pow` |
| Lemma 3.2 (L220–223) | `uniformCumulantBound`, `abs_finiteFreeCumulant_lt_uniformCumulantBound` |
| Proposition 3.4 (L270–272) | `exists_threshold_simple_real_roots_of_finiteFreeCumulant_two_pos` |
| Proposition 3.5 (L277–280) | `berryEsseen_lower_bound_subatomic`, `berryEsseen_lower_bound_deg_three`, `berryEsseen_lower_bound_all_nat` |
| Remark 3.6 (L298–299) | `standardizedCubicWitness`, `berryEsseen_joint_witness` |
| Remark 3.7 (L301–304) | `berryEsseen_upper_bound_of_rootMoment_three_eq_zero` |
