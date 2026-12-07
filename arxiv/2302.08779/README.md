# On the Convergence Result of the Gradient-Push Algorithm on Directed Graphs with Constant Stepsize

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Woocheol Choi, Doheon Kim, and Seok-Bae Yun, *"On the convergence result of
the gradient-push algorithm on directed graphs with constant stepsize"*, `arXiv:2302.08779v2`
(`math.OC`, 2023; v2 revised 2025).

## Formalization Notes

The notes below record three statement-level discrepancies identified while formalizing the compiled
`v2` source `Near_DGD-Direct_gp-revised-ver7_no_red.tex` (`arXiv:2302.08779v2`, 2023; v2 revised
2025-04-16). Each item is verified by a machine-checked counterexample on genuine strongly connected
directed graphs with self-loops satisfying `(G1)`, `(G2)`, `(F1)`, and `(F2)` in
`Papers/arxiv_2302_08779/ErrataAndWitnesses.lean`, and the sharp amended statement is proved in the
formalization.

### 1. Sign in the Appendix A Consensus Lemma (Lemma A.1, `-` vs. `+`)

- **Source location**: `Near_DGD-Direct_gp-revised-ver7_no_red.tex`, Appendix A (*An intuition
  behind the gradient-push algorithm*), Lemma A.1 and its proof (`arXiv:2302.08779v2`).
- **Note**: The statement of Lemma A.1 and the final three lines of its proof write a minus sign
  before the forcing supremum:
  \[
    \|w(t) - n\pi \otimes \bar{w}(t)\|
    \le D\zeta^t \|w(0)\| - \frac{(\alpha D)\zeta}{1 - \zeta} \sup_{s \ge 0} \|\nabla F(z(s))\|.
  \]
  When taking the triangle inequality on Eq. (A.4)
  ($w(t) - n\pi \otimes \bar{w}(t) = (W^t - \pi 1_n^\top) \otimes I_d (w(0))
  - \alpha \sum_{k=0}^{t-1} [(W^{t-k} - \pi 1_n^\top) \otimes I_d] \nabla F(z(k))$, noting also
  the harmless lower-index convention $k = 0$ vs. $k = 1$ in Eqs. (A.2)–(A.4) and the missing
  factor $n$ on the left-hand side of Eq. (A.3)), the norm of a difference is bounded above by the
  **sum** of norms rather than their difference. With the printed minus sign, setting $w(0) = 0$
  makes the right-hand side strictly negative whenever $\alpha > 0$ and the forcing is nonzero,
  whereas the left-hand side is a norm and hence nonnegative (and strictly positive at $t = 1$ on
  asymmetric digraphs).
- **Lean counterexample**: `Papers.arxiv_2302_08779.counterexample_section3_minus_sign`
  (`Papers/arxiv_2302_08779/ErrataAndWitnesses.lean`) disproves the `-` sign at $t = 1$ for *every*
  choice of graph constants $D > 0$ and $\zeta \in (0, 1)$ on `asymmetricThreeDigraph` (`(G1)` and
  `(G2)`).
- **Formalized statement**: `Papers.arxiv_2302_08779.exists_section3_consensus_bound`
  (`Papers/arxiv_2302_08779/KroneckerNorm.lean`) proves the exact bound with `+`:
  \[
    \|w(t) - n\pi \otimes \bar{w}(t)\|
    \le D\zeta^t \|w(0)\| + \frac{(\alpha D)\zeta}{1 - \zeta} \sup_{s \ge 0} \|\nabla F(z(s))\|,
  \]
  together with the exact `k = 0 .. t - 1` Duhamel identities `wPerturbedSeq_eq_pow_sub_sum`
  (Eq. (A.2)) and `wPerturbedSeq_sub_kronTensor_eq` (Eq. (A.4)).

### 2. Sum vs. Average Objective Scaling in Proposition 5.2 ($\gamma$ vs. $\gamma_n$)

- **Source location**: `Near_DGD-Direct_gp-revised-ver7_no_red.tex`, Section 1 Eq. (1.1), Section 3
  `(F1)`–`(F2)` and Theorems 3.2–3.3, and Section 5 Proposition 5.2 and its proof
  (`arXiv:2302.08779v2`).
- **Note**: Eq. (1.1) defines the aggregate objective as the unnormalized sum
  $f(x) = \sum_{i=1}^n f_i(x)$, `(F1)` assumes each $f_i$ is $L$-smooth, and `(F2)` assumes $f$ is
  $\beta$-strongly convex. However, in the proof of Proposition 5.2, Eq. (5.2) expands the average
  update as
  $\bar{w}(t+1) - w_* = \bar{w}(t) - w_* - \frac{\alpha}{n} \sum_{i=1}^n \nabla f_i(\bar{w}(t)) + \cdots$,
  and the subsequent display writes the unperturbed term as
  $\bar{w}(t) - w_* - \alpha \nabla f(\bar{w}(t))$ and applies Lemma 5.1 with parameters
  $(\beta, L)$, yielding $\gamma = \frac{\beta L}{L + \beta}$ and stepsize bound
  $\alpha \le \frac{2}{L + \beta}$ (as in Appendix A and Section 8, where the numerical experiments
  use the normalized objective $f = \frac{1}{n} \sum_{j=1}^n f_j$).
  - Under the unnormalized convention $f = \sum_{i=1}^n f_i$ of Eq. (1.1),
    $\frac{1}{n} \sum_{i=1}^n f_i$ is $(\beta / n)$-strongly convex and $L$-smooth (equivalently,
    $f$ is $\beta$-strongly convex and $(n L)$-smooth with effective stepsize $\alpha / n$), so the
    one-step contraction factor in Eqs. (5.3) and (5.1) is
    $\gamma_n = \frac{\beta L}{n L + \beta}$ under $\alpha \le \frac{2 n}{n L + \beta}$, rather
    than $\gamma = \frac{\beta L}{L + \beta}$.
  - In addition, Proposition 5.2 writes $\gamma = \frac{\beta L}{L + \beta} \in (0, 1)$, whereas
    for general $L, \beta > 0$ the quantity $\frac{\beta L}{L + \beta}$ scales linearly with
    $(L, \beta)$ and exceeds $1$ whenever $\beta, L > 2$ (only the product $\gamma \alpha$ is
    dimensionless and lies in $(0, 1]$ for $\alpha \le \frac{2}{L + \beta}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2302_08779.counterexample_lem_4_1_unnormalized_gamma`
    (`Papers/arxiv_2302_08779/ErrataAndWitnesses.lean`) constructs a directed 3-cycle with
    self-loops (`(G1)` and `(G2)`, non-symmetric digraph, $\pi = \frac{1}{3} 1_3$), $d = 1$,
    $f_0(x) = \frac{1}{2} x^2$, $f_1 = f_2 = 0$ ($L = 1$, $\beta = 1$ on `totalObjective f`, so
    $\gamma = \frac{1}{2} \in (0, 1)$), $\alpha = \frac{1}{2} \le \frac{2}{L + \beta} = 1$, and
    $w(0) = (1, 1, 1)$, for which all consensus error terms in Eq. (5.1) vanish at $t = 0$ yet
    $\|\bar{w}(1) - w_*\| = \frac{5}{6} > \frac{3}{4} = (1 - \gamma \alpha) \|\bar{w}(0) - w_*\|$.
  - `Papers.arxiv_2302_08779.counterexample_gamma_in_unit_interval` verifies $\gamma = 2 \notin (0, 1)$
    at $\beta = L = 4$.
- **Amended statements**: Both conventions are formalized in full:
  - Normalized average objective $f_{\mathrm{avg}} = \frac{1}{n} \sum_{i=1}^n f_i$ matching the
    proof of Proposition 5.2, Section 8, and Appendix A verbatim with
    $\gamma = \frac{\beta L}{L + \beta}$ and $\alpha \le \frac{2}{L + \beta}$:
    `norm_avgVec_wSeq_succ_sub_le_avg`, `uniform_bounded_avg`, `convergence_estimates_avg`, and
    `full_gradient_push_convergence_avg`.
  - Unnormalized sum objective $f = \sum_{i=1}^n f_i$ from Eq. (1.1) with the exact rate
    $\gamma_n = \frac{\beta L}{n L + \beta}$ and $\alpha \le \frac{2 n}{n L + \beta}$:
    `norm_avgVec_wSeq_succ_sub_le_total`, `uniform_bounded_total`, `convergence_estimates_total`,
    and `full_gradient_push_convergence_total`.

### 3. Omitted Subcriticality Condition $\rho < 1$ in Theorem 3.3

- **Source location**: `Near_DGD-Direct_gp-revised-ver7_no_red.tex`, Section 3 Theorem 3.3
  (Eq. (3.6)) and Section 7 proof of Theorem 3.3 (`arXiv:2302.08779v2`).
- **Note**: Theorem 3.3 is stated as a standalone implication assuming only `(F1)`, `(F2)`,
  $0 < \alpha \le \frac{2}{L + \beta}$, and uniform boundedness $A_t \le R$ for all $t \ge 0$
  (without assuming the second stepsize bound Eq. (3.5) of Theorem 3.2 or $\rho < 1$), and
  concludes Eq. (3.6):
  \[
    \|w(t) - n\pi \otimes \bar{w}(t)\|_{\pi \otimes 1_d}
    \le \rho^t \|w(0) - n\pi \otimes \bar{w}(0)\|_{\pi \otimes 1_d}
      + \frac{\alpha \sigma_W \bar{R}}{1 - \rho},
  \]
  whose proof in Section 7 invokes Lemma 7.1 on $B_{t+1} \le \rho B_t + \alpha \sigma_W \bar{R}$,
  which requires $\rho = \sigma_W (1 + \alpha L \delta) < 1$. The hypotheses
  $\alpha \le \frac{2}{L + \beta}$ and $\sup_{t \ge 0} A_t \le R$ alone do **not** imply
  $\rho < 1$: when $\rho > 1$, $1 - \rho < 0$, making
  $\frac{\alpha \sigma_W \bar{R}}{1 - \rho} < 0$ and falsifying Eq. (3.6) already at $t = 0$.
  In the second estimate of Theorem 3.3, the formalization also uses $\sigma_W$ consistently in
  place of the remnant $e^{-c}$ notation from Eq. (2.6).
- **Lean counterexample**: `Papers.arxiv_2302_08779.counterexample_thm_2_5_missing_rho_lt_one`
  (`Papers/arxiv_2302_08779/ErrataAndWitnesses.lean`) constructs the directed 4-cycle with
  self-loops (`(G1)` and `(G2)`, $\sigma_W \ge \frac{1}{\sqrt{2}}$), $d = 2$,
  $f_i(x_1, x_2) = \frac{1}{8} x_1^2 + 4 x_2^2$ ($L = 8$, $\frac{1}{4}$-strongly convex average cost
  and $1$-strongly convex total cost, $w_* = 0$), $\alpha = \frac{2}{9}$ (satisfying all stated
  upper bounds $\alpha \le \frac{2}{L + \beta}$), and antisymmetric initial state
  $w_0 = (e_0, 0, -e_0, 0)$ for which $\bar{w}(t) = 0 = w_*$ for every $t \in \mathbb{N}$ (so
  $A_t = 0 \le R = 1$ for all $t \ge 0$), while $\rho > 1$ and Eq. (3.6) fails at $t = 0$.
- **Formalized statement**: `convergence_estimates_avg` and `convergence_estimates_total`
  (`Papers/arxiv_2302_08779/Convergence.lean`) include the explicit hypothesis
  `rhoRate G hG1 hG2 α L < 1` ($\rho < 1$), and `uniform_bounded_avg`, `uniform_bounded_total`,
  `full_gradient_push_convergence_avg`, and `full_gradient_push_convergence_total` prove
  $\rho < 1$ unconditionally from the stepsize condition Eq. (3.5) of Theorem 3.2.

### 4. Minor Conventions Clarified in Formalization

- **Positive ambient dimension in Lemma 2.3**: `piKronOpNorm_kronecker_one`
  (`Papers/arxiv_2302_08779/KroneckerNorm.lean`) makes the implicit positive dimension hypothesis
  `0 < d` explicit (at $d = 0$, the Kronecker operator norm degenerates to $0$).
- **Single-round Push-Sum in Propositions 4.2 and 5.2**: The formalization follows Eq. (2.2) and
  the proofs of Propositions 4.2 and 5.2 (single consensus step per iteration; the brief mention
  of $\kappa(t) \ge 1$ in the statements is an unused remnant of multi-step consensus).

## Source & Attribution

- **Title**: *On the convergence result of the gradient-push algorithm on directed graphs with constant stepsize*
- **Author(s)**: Woocheol Choi, Doheon Kim, Seok-Bae Yun
- **Copyright**: Copyright © 2023–2025 Woocheol Choi, Doheon Kim, Seok-Bae Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.08779v2 (`arXiv:2302.08779v2`); arXiv `math.OC` (2023; v2 revised 2025-04-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, lemmas, propositions, and theorems in Sections 1–7 and Appendix A of
`Near_DGD-Direct_gp-revised-ver7_no_red.tex` (`arXiv:2302.08779v2`) are formalized inside
`namespace Papers.arxiv_2302_08779` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external megatheorems. Section 8 (*Numerical
experiments*) consists solely of empirical simulation plots (convex and nonconvex quadratic costs,
and a comparison of gradient-push, Push-DIGing, and their hybrid algorithm) and contains no
mathematical propositions or theorems.

Both objective-scaling conventions appearing in the paper — the normalized average objective
$f_{\mathrm{avg}}(x) = \frac{1}{|V|} \sum_{i \in V} f_i(x)$ used in the proof of Proposition 5.2,
Section 8, and Appendix A, and the unnormalized sum objective $f(x) = \sum_{i \in V} f_i(x)$ of
Eq. (1.1) with exact contraction rate $\gamma_n = \frac{\beta L}{|V| L + \beta}$ — are proved in
full; see `## Formalization Notes` for details and machine-checked counterexamples.

## Canonical Shared Carriers & Reusable Library Prerequisites

- **Directed graphs & column-stochastic Perron–Frobenius theory**: `Digraph V`
  (`PaperLib.Combinatorics.Digraph.Basic`), `Matrix.colStochastic`, `Matrix.IsIrreducible`, and
  `Matrix.IsPrimitive` (`Mathlib.LinearAlgebra.Matrix.Stochastic`,
  `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.{Irreducible, Primitive}`).
- **Euclidean & Kronecker linear algebra**: `EuclideanSpace ℝ (Fin d)`,
  `EuclideanSpace ℝ (V × Fin d)`, and Kronecker products `A ⊗ₖ B`
  (`Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.LinearAlgebra.Matrix.Kronecker`).
- **Smooth & strongly convex optimization**: `TauCeti.HasLipschitzGrad`, `StrongConvexOn Set.univ`,
  `existsUnique_isMinOn_of_strongConvexOn`, and
  `TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad`
  (`PaperLib.Analysis.Optimization.{Smoothness, StrongSmooth, ConvexGradient}`).
- **Forced scalar recurrences & coupled invariant boxes**:
  `PaperLib.Optimization.ForcedRecurrence.Basic` (`Optimization.linear_forced_const_le_div`,
  `Optimization.affine_recurrence_le_div`, `Optimization.exp_forced_recurrence_le`,
  `Optimization.multi_exp_forced_recurrence_le`, `Optimization.coupled_linear_invariant_box`,
  `Optimization.coupled_linear_invariant_box_bddAbove`).

## Section-to-Module Mapping

| Paper Section & Result (`arXiv:2302.08779v2`) | Lean Module | Main Declarations (`Papers.arxiv_2302_08779`) |
|---|---|---|
| Sec. 1–2: Graph assumptions `(G1)`–`(G2)`, push-sum matrix $W$ (Eq. (2.1)), stationary distribution $\pi$ (Eq. (2.4)), $W^\infty = \pi 1_n^\top$ (Eq. (2.5)), $\pi$-norm | `Papers/arxiv_2302_08779/GraphMixing.lean` | `HasSelfLoops`, `IsStronglyConnected`, `inNeighbors`, `outNeighbors`, `outDeg`, `pushWeightMatrix`, `pushWeightMatrix_mem_colStochastic`, `pushWeightMatrix_isIrreducible`, `pushWeightMatrix_isPrimitive`, `stationaryDist`, `stationaryDist_spec`, `stationaryDist_unique`, `limitMatrix`, `piInner`, `piNorm`, `piOpNorm` |
| Sec. 2–3: Lemma 2.1 ($\vertiii{W}_\pi = \vertiii{W^\infty}_\pi = 1$), Lemma 2.2 ($\sigma_W < 1$), Eqs. (2.6)–(2.7), Eq. (3.4) ($\delta$) | `Papers/arxiv_2302_08779/GraphMixing.lean` | `piOpNorm_pushWeightMatrix`, `piOpNorm_limitMatrix`, `sigmaW`, `sigmaW_lt_one`, `ySeq`, `piNorm_ySeq_sub_le`, `exists_ySeq_lower_bound`, `invYSup` |
| Sec. 2: Kronecker norm $\pi \otimes 1_d$, Lemma 2.3 ($\vertiii{A \otimes I_d}_{\pi \otimes 1_d} = \vertiii{A}_\pi$), norm equivalence | `Papers/arxiv_2302_08779/KroneckerNorm.lean` | `stackVec`, `kronTensor`, `kronAct`, `avgVec`, `piKronNorm`, `piKronOpNorm`, `piKronOpNorm_kronecker_one`, `norm_stackVec_le_sqrt_max_mul_piKronNorm`, `piKronNorm_le_inv_sqrt_min_mul_norm_stackVec` |
| Appendix A: Perturbed consensus Eq. (A.1), Eqs. (A.2)–(A.4), Lemma A.1 (repaired `+` sign) | `Papers/arxiv_2302_08779/KroneckerNorm.lean` | `wPerturbedSeq`, `wPerturbedSeq_eq_pow_sub_sum`, `wPerturbedSeq_sub_kronTensor_eq`, `exists_section3_consensus_bound` |
| Sec. 3: Cost assumptions `(F1)`–`(F2)` (Eq. (3.1)), unique minimizer $w_*$, Lemma 3.1 (Eqs. (3.2)–(3.3)) | `Papers/arxiv_2302_08779/KroneckerNorm.lean`, `Papers/arxiv_2302_08779/ConsensusAndDescent.lean` | `exists_uniform_lipschitz_of_local`, `totalObjective`, `avgObjective`, `existsUnique_minimizer`, `minimizer`, `piKronNorm_sub_kronTensor_le` |
| Sec. 1, 2 & 4: Gradient-push iterates Eqs. (1.2) and (2.2), Lemma 4.1, Proposition 4.2 (Eq. (4.3)) | `Papers/arxiv_2302_08779/ConsensusAndDescent.lean` | `gpTriple`, `xSeq`, `wSeq`, `zSeq`, `wSeq_succ_eq_kronAct_sub`, `avgVec_wSeq_succ`, `piKronNorm_zSeq_sub_avg_le`, `consensusCoeffD1`, `consensusCoeffD2`, `piKronNorm_wSeq_succ_sub_le` |
| Sec. 5: Coercivity Lemma 5.1, Proposition 5.2 (Eq. (5.1)) | `Papers/arxiv_2302_08779/ConsensusAndDescent.lean` | `inner_grad_sub_ge_nesterov`, `norm_sub_grad_step_le_harmonic`, `norm_avgVec_wSeq_succ_sub_le_avg`, `norm_avgVec_wSeq_succ_sub_le_total` |
| Sec. 3, 6 & 7: Theorem 3.2 (Eq. (3.5)), Lemmas 7.1 & 7.2, Theorem 3.3 (Eq. (3.6)), end-to-end $O(\alpha / (1 - \rho))$ convergence | `Papers/arxiv_2302_08779/Convergence.lean` | `lemma_5_2_const_forced`, `lemma_5_3_exp_forced`, `consensusErrorSeq_succ_le`, `exists_tail_threshold`, `invariantRadius`, `uniform_bounded_avg`, `uniform_bounded_total`, `stepsize_bound_iff_lt_div`, `convergence_estimates_avg`, `convergence_estimates_total`, `full_gradient_push_convergence_avg`, `full_gradient_push_convergence_total` |
| Intended-domain witness & formalization notes counterexamples | `Papers/arxiv_2302_08779/ErrataAndWitnesses.lean` | `asymmetricThreeDigraph`, `exists_intended_domain_witness`, `counterexample_section3_minus_sign`, `counterexample_gamma_in_unit_interval`, `counterexample_lem_4_1_unnormalized_gamma`, `counterexample_thm_2_5_missing_rho_lt_one` |
