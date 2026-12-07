# Analysis of the Relative Entropy Asymmetry in the Regularization of Empirical Risk Minimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent Poor**,
*Analysis of the Relative Entropy Asymmetry in the Regularization of Empirical Risk Minimization*
(`arXiv:2306.07123v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record two statement-level discrepancies identified during the Lean 4 formalization
of Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, and H. Vincent Poor, *Analysis of the
Relative Entropy Asymmetry in the Regularization of Empirical Risk Minimization*
(`arXiv:2306.07123v1`). For each item, the Lean modules provide both a compiling counterexample on
canonical measure-theoretic carriers satisfying all standing assumptions of the paper and the sharp
amended theorem.

---

### 1. Lemma 5 (`\label{lemm_Type2_kset}`, Section IV, equation (34a)): Admissible Set $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$

#### Source Statement in `arXiv:2306.07123v1`

In Section IV of `ISIT2023Analysis_ERM_RER_AsymmetryCamReady.tex`, equations (31)–(33)
(`\label{EqType2LsetLamb2zero}`, lines
677–697) define the sublevel sets
$$\mathcal{L}_{\boldsymbol{z}}(\delta) \triangleq \left\{\boldsymbol{\theta} \in \mathcal{M} :
  \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}) \le \delta\right\},$$
the $Q$-essential infimum
$$\delta^\star_{Q,\boldsymbol{z}} \triangleq \inf\left\{\delta \ge 0 :
  Q\left(\mathcal{L}_{\boldsymbol{z}}(\delta)\right) > 0\right\},$$
and the level set
$$\mathcal{L}^\star_{Q,\boldsymbol{z}} \triangleq \left\{\boldsymbol{\theta} \in \mathcal{M} :
  \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}) = \delta^\star_{Q,\boldsymbol{z}}\right\}.$$
Earlier in Section IV, equations (14)–(16) (`\label{EqType2Krescaling}`, lines 476–494) define the normalizing
function $\bar{K}_{Q,\boldsymbol{z}}$ and its domain $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ as the
set of all $t \in (0, \infty)$ for which there exists $\bar{K}_{Q,\boldsymbol{z}}(t) \in
(-\delta^\star_{Q,\boldsymbol{z}}, \infty)$ satisfying
$$\int \frac{t}{\bar{K}_{Q,\boldsymbol{z}}(t) + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}
  \,\mathrm{d}Q(\boldsymbol{\theta}) = 1.$$
Lemma 5 (`\label{lemm_Type2_kset}`, equations (34a)–(34b), lines 726–745 of
`ISIT2023Analysis_ERM_RER_AsymmetryCamReady.tex`) states without additional hypotheses on the
behavior of $\mathsf{L}_{\boldsymbol{z}}$ near $\delta^\star_{Q,\boldsymbol{z}}$ that:

1. the set $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ in (16) is either the empty set or
   $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$ (equation (34a)); and
2. for all $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
   $\bar{K}_{Q,\boldsymbol{z}}(\lambda) \in (-\delta^\star_{Q,\boldsymbol{z}}, \infty)$ (equation
   (34b)).

#### Mathematical Analysis

Define the normalizing integral
$$\Phi(\beta) \triangleq \int \frac{1}{\beta + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}
  \,\mathrm{d}Q(\boldsymbol{\theta}) \quad\text{for }\beta > -\delta^\star_{Q,\boldsymbol{z}}.$$
For any probability measure $Q$ and non-negative $Q$-measurable empirical risk
$\mathsf{L}_{\boldsymbol{z}}$, $\Phi : (-\delta^\star_{Q,\boldsymbol{z}}, \infty) \to (0, \infty)$
is finite, positive, continuous, strictly decreasing, and satisfies
$\Phi(\beta) \le (\beta + \delta^\star_{Q,\boldsymbol{z}})^{-1} \to 0$ as $\beta \to \infty$.
Since $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ if and only if there exists
$\beta > -\delta^\star_{Q,\boldsymbol{z}}$ with $\Phi(\beta) = \lambda^{-1}$, the image of $\Phi$
is the open interval $(0, \sup_{\beta > -\delta^\star_{Q,\boldsymbol{z}}} \Phi(\beta))$, and
therefore $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = \{\Phi(\beta)^{-1}: \beta >
-\delta^\star_{Q,\boldsymbol{z}}\}$ is always the non-empty open upper ray
$$\bar{\mathcal{K}}_{Q,\boldsymbol{z}} =
  \left(\left(\sup_{\beta > -\delta^\star_{Q,\boldsymbol{z}}} \Phi(\beta)\right)^{-1},\,
    \infty\right).$$
In particular, $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is never empty, and
$$\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty) \iff
  \sup_{\beta > -\delta^\star_{Q,\boldsymbol{z}}}
    \int \frac{1}{\beta + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}
      \,\mathrm{d}Q(\boldsymbol{\theta}) = \infty.$$
When $Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) > 0$, one has
$\Phi(\beta) \ge Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) / (\beta +
\delta^\star_{Q,\boldsymbol{z}}) \to \infty$ as
$\beta \downarrow -\delta^\star_{Q,\boldsymbol{z}}$, so
$\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$ holds. However, when
$Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) = 0$ and
$M \triangleq \int (\mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}) -
\delta^\star_{Q,\boldsymbol{z}})^{-1}\,\mathrm{d}Q(\boldsymbol{\theta}) < \infty$, monotone
convergence yields $\sup_{\beta > -\delta^\star_{Q,\boldsymbol{z}}} \Phi(\beta) = M < \infty$, and
hence $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (1/M, \infty) \subsetneq (0, \infty)$ is neither
$\emptyset$ nor $(0, \infty)$.

Concretely, on $\mathcal{M} = \mathbb{R}$ with $Q$ equal to the uniform probability measure on
$[0, 1]$, single sample $z_1 = (0, 0)$, absolute-error loss $\ell(y_1, y_2) = |y_1 - y_2|$, and
predictor $f(\theta, x) = \sqrt{|\theta|}$, one has $\mathsf{L}_{\boldsymbol{z}}(\theta) =
\sqrt{|\theta|}$, $\delta^\star_{Q,\boldsymbol{z}} = 0$, and for every $\beta > 0$,
$$\Phi(\beta) = \int_0^1 \frac{1}{\beta + \sqrt{\theta}}\,\mathrm{d}\theta <
  \int_0^1 \frac{1}{\sqrt{\theta}}\,\mathrm{d}\theta = 2,$$
so $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (1/2, \infty)$ is bounded below away from $0$ (in
particular, $1/3 \notin \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ while
$\Phi(1)^{-1} \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$). Even if one relaxes the lower bound
$\beta > -\delta^\star_{Q,\boldsymbol{z}}$ and requires only $Q$-a.e. positivity of the
denominator $\beta + \mathsf{L}_{\boldsymbol{z}}(\theta) > 0$, every such $\beta$ still satisfies
$\beta \ge -\delta^\star_{Q,\boldsymbol{z}} = 0$, so $\int (\beta + \sqrt{|\theta|})^{-1}\,
\mathrm{d}Q(\theta) \le 2$ and $t = 1/3$ still admits no normalizing shift $\beta$ (whereas at the
boundary $\beta = 0 = -\delta^\star_{Q,\boldsymbol{z}}$ and $t = 1/2$, equation (34b) and the
strict inequality of Corollary 1 become equalities).

#### Formal Counterexample & Amended Theorems in Lean 4

- **Counterexample (`Papers/arxiv_2306_07123/TypeII.lean`)**:
  `Papers.arxiv_2306_07123.counterexample_lemm_Type2_kset` constructs the concrete probability
  space $(\mathbb{R}, \mathcal{B}(\mathbb{R}), Q)$, loss function $\ell$, dataset $\boldsymbol{z}$,
  and predictor $f$ above satisfying all standing hypotheses of Section II such that
  $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} \ne \emptyset$,
  $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} \ne (0, \infty)$, and $t = 1/3$ admits no normalizing
  shift $\beta \in \mathbb{R}$ with $\beta + \mathsf{L}_{\boldsymbol{z}} > 0$ $Q$-a.e.
- **Amended Theorems (`Papers/arxiv_2306_07123/TypeIINormalization.lean` and
  `Papers/arxiv_2306_07123/TypeII.lean`)**:
  - `Papers.arxiv_2306_07123.typeIIKFunction_mem_Ioi`,
    `Papers.arxiv_2306_07123.neg_deltaStar_le_of_ae_add_empiricalRisk_pos`,
    `Papers.arxiv_2306_07123.neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_measure_pos`, and
    `Papers.arxiv_2306_07123.neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_not_integrable`:
    equation (34b) together with non-tautological derivations of
    $\beta \ge -\delta^\star_{Q,\boldsymbol{z}}$ (and strict $\beta > -\delta^\star_{Q,\boldsymbol{z}}$)
    from $Q$-a.e. positivity of the density denominator.
  - `Papers.arxiv_2306_07123.typeIIKSet_nonempty`,
    `Papers.arxiv_2306_07123.mem_typeIIKSet_of_le`, and
    `Papers.arxiv_2306_07123.exists_typeIIKSet_eq_Ioi`: $\bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is
    always a nonempty open upper ray $(a, \infty)$ for some $a \ge 0$.
  - `Papers.arxiv_2306_07123.typeIIKSet_eq_Ioi_iff_unbounded`: exact characterization
    $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty) \iff \forall C \in \mathbb{R},\,
    \exists \beta > -\delta^\star_{Q,\boldsymbol{z}},\, C \le \Phi(\beta)$.
  - `Papers.arxiv_2306_07123.typeIIKSet_eq_Ioi_of_measure_riskMinLevelSet_pos`:
    $\bar{\mathcal{K}}_{Q,\boldsymbol{z}} = (0, \infty)$ whenever
    $Q(\mathcal{L}^\star_{Q,\boldsymbol{z}}) > 0$.

---

### 2. Theorem 1 and Lemma 3: Global Type-II Optimality Over $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$

#### Source Statement in `arXiv:2306.07123v1`

In Section IV of `ISIT2023Analysis_ERM_RER_AsymmetryCamReady.tex`, Theorem 1
(`\label{Theo_ERMType2RadNikMutualAbs}`, equations (14)–(17), lines 472–508) states that for all
$\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the unique solution to the Type-II ERM-RER
optimization problem in equation (12) (`\label{EqOpType2ERMRERNormal}`, lines 440–442) over the
full domain
$$\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) \triangleq \left\{P \in
  \triangle(\mathcal{M}, \mathcal{F}(\mathcal{M})) : Q \ll P\right\}$$
of equation (13) (`\label{DefSetTriangDown}`, lines 446–449) is the mutually absolutely continuous
measure $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}} \in
\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ with density
$$\frac{\mathrm{d}\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}}{\mathrm{d}Q}
  (\boldsymbol{\theta}) =
  \frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
    \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})}$$
of equation (17). This global optimality claim is derived from Lemma 2
(`\label{lemm_Type2RNDbigcirc}`, lines 544–614, which proves optimality for the ancillary problem
(18) over $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ defined in equation (19)) together
with Lemma 3 (`\label{lemm_RadNikDevMutualIneq}`, equation (27),
lines 622–631 of `ISIT2023Analysis_ERM_RER_AsymmetryCamReady.tex`), which states that for all
$\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$,
$$\min_{P \in \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) \setminus
    \bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))}
  \mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P) >
  \min_{P \in \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))}
  \mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P).$$

#### Mathematical Analysis

On the mutually absolutely continuous domain $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$,
Lemma 2 holds unconditionally for every $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$.
However, a measure $P \in \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) \setminus
\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ satisfies $Q \ll P$ without $P \ll Q$; its
Lebesgue decomposition with respect to $Q$ has the form
$$P = P_{\mathrm{ac}} + P_{\perp}, \qquad
  \mathrm{d}P_{\mathrm{ac}} = u(\boldsymbol{\theta})\,\mathrm{d}Q(\boldsymbol{\theta}), \qquad
  \alpha \triangleq P_{\perp}(\mathcal{M}) = 1 - \int u(\boldsymbol{\theta})
    \,\mathrm{d}Q(\boldsymbol{\theta}) \in (0, 1),$$
where $P_{\perp} \perp Q$ is supported outside the support of $Q$. Because $Q$ assigns zero measure
to the support of $P_{\perp}$, the reverse relative entropy $\mathsf{D}(Q \| P) =
-\int \log u(\boldsymbol{\theta})\,\mathrm{d}Q(\boldsymbol{\theta})$ depends only on $u$ and is
blind to the location of $P_{\perp}$ outside the support of $Q$, whereas the expected empirical
risk decomposes as
$$\mathsf{R}_{\boldsymbol{z}}(P) = \int \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})
  u(\boldsymbol{\theta})\,\mathrm{d}Q(\boldsymbol{\theta}) +
  \int \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})\,\mathrm{d}P_{\perp}(\boldsymbol{\theta}).$$
Comparing $P$ against $\bar{P} = \bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$
with density $g(\boldsymbol{\theta}) = \lambda / (\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
\mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}))$ gives the exact identity
$$\begin{aligned}
\left(\mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P)\right) -
\left(\mathsf{R}_{\boldsymbol{z}}(\bar{P}) + \lambda \mathsf{D}(Q \| \bar{P})\right)
&= \lambda \int \left(\frac{u(\boldsymbol{\theta})}{g(\boldsymbol{\theta})} - 1 -
  \log \frac{u(\boldsymbol{\theta})}{g(\boldsymbol{\theta})}\right)
  \,\mathrm{d}Q(\boldsymbol{\theta}) \\
&\quad + \int \left(\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
  \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})\right)
  \,\mathrm{d}P_{\perp}(\boldsymbol{\theta}).
\end{aligned}$$
By strict convexity of $t \mapsto t - 1 - \log t$, the first integral is always non-negative and
vanishes if and only if $u = g$ $Q$-a.e. (which forces $\alpha = 0$ and $P = \bar{P} \in
\bigcirc_Q$). The second integral is non-negative for all singular components $P_{\perp}$ if and
only if
$$\forall \boldsymbol{\theta} \in \mathcal{M},\quad
  0 \le \bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})$$
(which is automatically satisfied whenever $\bar{K}_{Q,\boldsymbol{z}}(\lambda) \ge 0$, or for all
$\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ whenever the $Q$-essential infimum equals the
global infimum, $\delta^\star_{Q,\boldsymbol{z}} = \inf_{\boldsymbol{\theta} \in \mathcal{M}}
\mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})$).

By contrast, when the ERM minimizer set $\mathcal{T}(\boldsymbol{z})$ lies outside the support of
$Q$ (a scenario explicitly discussed in Section IV-A, line 639, and Section IV-C, lines 813–820 of
`ISIT2023Analysis_ERM_RER_AsymmetryCamReady.tex`) so that
$\inf_{\boldsymbol{\theta} \in \mathcal{M}} \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}) <
\delta^\star_{Q,\boldsymbol{z}}$, and $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ is small
enough that $-\delta^\star_{Q,\boldsymbol{z}} < \bar{K}_{Q,\boldsymbol{z}}(\lambda) <
-\inf_{\boldsymbol{\theta} \in \mathcal{M}} \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta})$,
choosing $P_{\perp} = \alpha \delta_{\boldsymbol{\theta}^\star}$ at a point
$\boldsymbol{\theta}^\star \in \mathcal{M}$ with
$\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\boldsymbol{\theta}^\star) < 0$
makes the second term negative and yields a measure $P \in \bigtriangledown_Q \setminus \bigcirc_Q$
with strictly smaller Type-II objective than
$\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$.

Concretely, for $\mathcal{M} = \mathbb{R}$, $\ell(y_1, y_2) = |y_1 - y_2|$, $z_1 = (0, 0)$,
$f(\theta, x) = \theta$ (so $\mathsf{L}_{\boldsymbol{z}}(\theta) = |\theta|$), $Q = \delta_{10}$,
and $\lambda = 1$:
- $\delta^\star_{Q,\boldsymbol{z}} = 10$, $\bar{K}_{Q,\boldsymbol{z}}(1) = -9 \in (-10, \infty)$,
  and $\bar{P}^{(Q,1)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}} = \delta_{10}$ has Type-II
  objective $\mathsf{R}_{\boldsymbol{z}}(\delta_{10}) + 1 \cdot \mathsf{D}(\delta_{10} \|
  \delta_{10}) = 10$.
- The probability measure $P = \frac{1}{2} \delta_0 + \frac{1}{2} \delta_{10}$ belongs to
  $\bigtriangledown_Q \setminus \bigcirc_Q$ and has Type-II objective
  $\mathsf{R}_{\boldsymbol{z}}(P) + 1 \cdot \mathsf{D}(\delta_{10} \| P) = 5 + \log 2 < 10$.

#### Formal Counterexample & Amended Theorems in Lean 4

- **Counterexample (`Papers/arxiv_2306_07123/TypeIIOptimality.lean`)**:
  `Papers.arxiv_2306_07123.counterexample_Theo_ERMType2RadNikMutualAbs` formalizes the concrete
  counterexample above, proving that $P \in \bigtriangledown_Q \setminus \bigcirc_Q$ has strictly
  smaller Type-II objective than $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$.
- **Amended Theorems (`Papers/arxiv_2306_07123/TypeIIOptimality.lean`)**:
  - `Papers.arxiv_2306_07123.typeIIObjective_typeIIGibbsMeasure_le_of_mem_mutualACDomain` and
    `Papers.arxiv_2306_07123.typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_mutualACDomain`:
    unconditional unique optimality of
    $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ on
    $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ for all
    $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$ (Lemma 2).
  - `Papers.arxiv_2306_07123.typeIIObjective_typeIIGibbsMeasure_le_of_mem_typeIIDomain`,
    `Papers.arxiv_2306_07123.typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_typeIIDomain`,
    and
    `Papers.arxiv_2306_07123.typeIIObjective_typeIIGibbsMeasure_lt_of_mem_diff_mutualACDomain`:
    unique global optimality of
    $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ over
    $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ and strict suboptimality outside
    $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ under the condition
    $\forall \theta \in \mathcal{M},\, 0 \le \bar{K}_{Q,\boldsymbol{z}}(\lambda) +
    \mathsf{L}_{\boldsymbol{z}}(\theta)$ (Theorem 1 and Lemma 3).

## Source & Attribution

- **Title**: *Analysis of the Relative Entropy Asymmetry in the Regularization of Empirical Risk Minimization*
- **Author(s)**: Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, H. Vincent Poor
- **Copyright**: Copyright © 2023 Francisco Daunas, Iñaki Esnaola, Samir M. Perlaza, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.07123 (`arXiv:2306.07123v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Given a measurable model space $(\mathcal{M}, \mathcal{F}(\mathcal{M}))$, pattern space $\mathcal{X}$,
label space $\mathcal{Y}$, dataset $\boldsymbol{z} = ((x_1, y_1), \dots, (x_n, y_n)) \in
(\mathcal{X} \times \mathcal{Y})^n$, hypothesis mapping $f: \mathcal{M} \times \mathcal{X} \to
\mathcal{Y}$, and non-negative loss function $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, \infty)$
with $\ell(y, y) = 0$, the empirical risk of a model $\theta \in \mathcal{M}$ is
$$\mathsf{L}_{\boldsymbol{z}}(\theta) = \frac{1}{n} \sum_{i=1}^n \ell(f(\theta, x_i), y_i),$$
and the expected empirical risk under a probability measure
$P \in \triangle(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ is
$$\mathsf{R}_{\boldsymbol{z}}(P) = \int \mathsf{L}_{\boldsymbol{z}}(\theta)\,\mathrm{d}P(\theta).$$

Relative entropy (Kullback–Leibler divergence) $\mathsf{D}(\cdot \| \cdot)$ is not symmetric, so
regularizing $\mathsf{R}_{\boldsymbol{z}}(P)$ with respect to a reference probability measure
$Q \in \triangle(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ and regularization factor $\lambda > 0$
yields two distinct variational problems:

1. **Type-I ERM-RER** (Section III):
   $$\min_{P \in \triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))}
     \mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(P \| Q),$$
   where $\triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ is the set of probability measures
   $P \ll Q$. By Lemma 1, for every $\lambda \in \mathcal{K}_{Q,\boldsymbol{z}} = (0, \infty)$, the
   unique minimizer is the Gibbs-tilted probability measure
   $P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ with Radon–Nikodym derivative
   $$\frac{\mathrm{d}P^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}}{\mathrm{d}Q}
     (\theta) =
     \frac{\exp\left(-\frac{1}{\lambda}\mathsf{L}_{\boldsymbol{z}}(\theta)\right)}
       {\int \exp\left(-\frac{1}{\lambda}\mathsf{L}_{\boldsymbol{z}}(\nu)\right)\,\mathrm{d}Q(\nu)}.$$

2. **Type-II ERM-RER** (Section IV):
   $$\min_{P \in \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))}
     \mathsf{R}_{\boldsymbol{z}}(P) + \lambda \mathsf{D}(Q \| P),$$
   where $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ is the set of probability
   measures $P$ with $Q \ll P$, and $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M})) \subseteq
   \bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ is the subset of mutually absolutely
   continuous probability measures ($Q \ll P$ and $P \ll Q$). For every
   $\lambda \in \bar{\mathcal{K}}_{Q,\boldsymbol{z}}$, the normalization equation
   $$\int \frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta)}
     \,\mathrm{d}Q(\theta) = 1$$
   uniquely determines an infinitely differentiable ($C^\infty$), continuous, strictly increasing
   function $\bar{K}_{Q,\boldsymbol{z}}: \bar{\mathcal{K}}_{Q,\boldsymbol{z}} \to
   (-\delta^\star_{Q,\boldsymbol{z}}, \infty)$ (Lemmas 4–5), where
   $\delta^\star_{Q,\boldsymbol{z}} = \inf\{\delta \ge 0 : Q(\mathcal{L}_{\boldsymbol{z}}(\delta)) > 0\}$
   is the $Q$-essential infimum of $\mathsf{L}_{\boldsymbol{z}}$. The probability measure
   $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}} \in
   \bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ with density
   $$\frac{\mathrm{d}\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}}{\mathrm{d}Q}
     (\theta) =
     \frac{\lambda}{\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta)}$$
   is the unique minimizer on $\bigcirc_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$ (Lemma 2), and is
   the unique global minimizer on $\bigtriangledown_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))$
   whenever $\bar{K}_{Q,\boldsymbol{z}}(\lambda) + \mathsf{L}_{\boldsymbol{z}}(\theta) \ge 0$ for
   all $\theta \in \mathcal{M}$ (Theorem 1 and Lemma 3). Moreover, its expected empirical risk
   satisfies the exact closed-form identity
   $$\mathsf{R}_{\boldsymbol{z}}\left(\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}\right)
     = \lambda - \bar{K}_{Q,\boldsymbol{z}}(\lambda) < \lambda + \delta^\star_{Q,\boldsymbol{z}}$$
   (Lemma 6 and Corollary 1).

3. **Interplay Between Type-I and Type-II via Log Empirical Risk** (Section V):
   Defining the log empirical risk
   $$\mathsf{V}_{\boldsymbol{z},\lambda}(\theta) = \log\left(\bar{K}_{Q,\boldsymbol{z}}(\lambda) +
     \mathsf{L}_{\boldsymbol{z}}(\theta)\right)$$
   and expected log empirical risk
   $$\bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P) = \int \mathsf{V}_{\boldsymbol{z},\lambda}(\theta)
     \,\mathrm{d}P(\theta)$$
   (Definition 2), the Type-II measure
   $\bar{P}^{(Q,\lambda)}_{\Theta \mid \boldsymbol{Z}=\boldsymbol{z}}$ is the unique solution to the
   log-empirical-risk Type-I problem
   $$\min_{P \in \triangle_Q(\mathcal{M}, \mathcal{F}(\mathcal{M}))}
     \bar{\mathsf{R}}_{\boldsymbol{z},\lambda}(P) + \mathsf{D}(P \| Q)$$
   with unit regularization factor (Theorem 2).

Two statement-level discrepancies in `arXiv:2306.07123v1` (Lemma 5 and Theorem 1 / Lemma 3 when
$\inf_{\theta \in \mathcal{M}} \mathsf{L}_{\boldsymbol{z}}(\theta) <
\delta^\star_{Q,\boldsymbol{z}}$) are recorded with compiling counterexamples and sharp repaired
theorems in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Paper Section(s) & Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2306_07123.TypeI` | Sections II & III | `IsLossFunction`, `empiricalRisk`, `ermSolutions`, `expectedEmpiricalRisk`, `typeIDomain`, `typeIObjective`, `typeIKFunction`, `typeIKSet`, `typeIKSet_eq_Ioi`, `typeIGibbsDensity`, `typeIGibbsMeasure`, `typeIObjective_eq_add_klDiv`, `typeIObjective_typeIGibbsMeasure_le`, `typeIObjective_eq_iff_eq_typeIGibbsMeasure`, `lintegral_add_klDiv_eq_klDiv_typeIGibbsMeasure_add`, `lintegral_add_klDiv_typeIGibbsMeasure_le`, `lintegral_add_klDiv_eq_iff_eq_typeIGibbsMeasure` |
| `Papers.arxiv_2306_07123.TypeIINormalization` | Section IV Part A | `typeIIDomain`, `mutualACDomain`, `typeIIObjective`, `riskSublevelSet`, `deltaStar`, `riskMinLevelSet`, `typeIINormIntegral`, `typeIIKSet`, `typeIIKFunction`, `typeIIKFunction_mem_Ioi`, `integral_div_typeIIKFunction_add_empiricalRisk`, `strictMonoOn_typeIIKFunction`, `isOpen_typeIIKSet`, `contDiffOn_typeIIKFunction` |
| `Papers.arxiv_2306_07123.TypeII` | Section IV Part B | `neg_deltaStar_le_of_ae_add_empiricalRisk_pos`, `neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_measure_pos`, `neg_deltaStar_lt_of_ae_add_empiricalRisk_pos_of_not_integrable`, `exists_typeIIKSet_eq_Ioi`, `typeIIKSet_eq_Ioi_iff_unbounded`, `typeIIKSet_eq_Ioi_of_measure_riskMinLevelSet_pos`, `counterexample_lemm_Type2_kset`, `typeIIGibbsDensity`, `typeIIGibbsMeasure`, `expectedEmpiricalRisk_typeIIGibbsMeasure`, `expectedEmpiricalRisk_typeIIGibbsMeasure_lt` |
| `Papers.arxiv_2306_07123.TypeIIOptimality` | Section IV Part C | `typeIILagrangian`, `typeIILagrangian_toReal_rnDeriv_eq_typeIIObjective`, `typeIIGateauxDiff`, `hasDerivAt_typeIILagrangian`, `typeIIGateauxDiff_typeIIGibbsDensity_eq_zero`, `ae_eq_div_of_typeIIGateauxDiff_eq_zero`, `klDiv_typeIIGibbsMeasure_ne_top_of_integrable_ratio`, `typeIIObjective_typeIIGibbsMeasure_le_of_mem_mutualACDomain`, `typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_mutualACDomain`, `typeIIObjective_typeIIGibbsMeasure_le_of_mem_typeIIDomain`, `typeIIObjective_eq_iff_eq_typeIIGibbsMeasure_of_mem_typeIIDomain`, `typeIIObjective_typeIIGibbsMeasure_lt_of_mem_diff_mutualACDomain`, `counterexample_Theo_ERMType2RadNikMutualAbs` |
| `Papers.arxiv_2306_07123.LogEquivalence` | Section V | `logEmpiricalRisk`, `expectedLogEmpiricalRisk`, `logTypeIObjective`, `tilted_neg_logEmpiricalRisk_eq_typeIIGibbsMeasure`, `logTypeIObjective_eq_add_klDiv`, `logTypeIObjective_typeIIGibbsMeasure_le`, `logTypeIObjective_eq_iff_eq_typeIIGibbsMeasure`, `intended_domain_nonvacuity_euclideanSpace` |
| `Papers.arxiv_2306_07123` | All sections (Sections I–VI) | Paper umbrella module re-exporting all five modules |
