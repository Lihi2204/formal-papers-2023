# Difference of Irrationality Measure Functions (`arXiv:2305.10264`)

## Source & Attribution

- **Title**: *Difference of irrationality measure functions*
- **Author(s)**: Viktoria Rudykh, Nikita Shulga
- **Copyright**: Copyright © 2023 Viktoria Rudykh, Nikita Shulga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.10264 (`arXiv:2305.10264`); DOI: https://doi.org/10.1007/s00605-023-01914-2; *Monatshefte für Mathematik* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2305.10264v2` (`main.tex`).
- **Scope**: Formalization of `arXiv:2305.10264v2` (Sections 1–5): all sound definitions, Dubickas's theorem (Theorem 1), Moshchevitin's finiteness lemmas (Lemmas 5–6), Kan–Moshchevitin inequality (Lemma 8), Moshchevitin's word-gap lemma (Lemma 9), Section 3 block propositions (Propositions 10–11, equations (14)–(15)) and case elimination (Figure 1), **Main Theorem 3**, **Theorem 2 / 2'**, **Remark 14**, sharp repaired versions of **Lemma 7**, **Theorem 4** (including equation (30)), and **Remarks 12–13**, together with explicit disproofs of the over-strong literal statements in Lemma 7, Remarks 12–13, and Theorem 4.

## Refuted Key Results

- **Theorem 4 exact attainment (`main.tex:487`, `arXiv:2305.10264v2`)**: The literal statement that there exist irrational numbers $\theta, \omega$ with $\theta \pm \omega \notin \mathbb{Z}$, at least one not equivalent to $\tau$, and $C_{\theta,\omega} = C_2$ is unconditionally refuted by `Papers.arxiv_2305_10264.not_theorem4_optimality` and `Papers.arxiv_2305_10264.irrationalitySilverConst_lt_irrationalityDiffConst_of_not_isCFEquiv_goldenRatio` (and inside $\theta \sim_c \omega \sim_c \sqrt{2}$ by `Papers.arxiv_2305_10264.not_exists_isCFEquiv_sqrt_two_irrationalityDiffConst_eq`); see `## Formalization Notes` below for the spectral gap above $C_2$ and the proved $\varepsilon$-optimality bound (equation (30)).
- **Remark 12 (`main.tex:1184`, `arXiv:2305.10264v2`)**: The literal statement that every $C_2' \in [\sqrt{\sqrt{2}+1}-1, \sqrt{2})$ is attained as $C_{\theta,\omega} = C_2'$ for some pair $\theta \sim_c \omega \sim_c \sqrt{2}$ with $\theta \pm \omega \notin \mathbb{Z}$ is refuted by `Papers.arxiv_2305_10264.not_remark1_sqrt_two` and `Papers.arxiv_2305_10264.not_surjective_irrationalityDiffConst_isCFEquiv_sqrt_two` (see `## Formalization Notes` below for the dense countable realization).
- **Remark 13 (`main.tex:1219`, `arXiv:2305.10264v2`)**: The literal statement that every $C_1' \in [\sqrt{\tau}-1, \tau-1)$ is attained as $C_{\alpha,\beta} = C_1'$ for some pair $\alpha \sim_c \beta \sim_c \tau$ with $\alpha \pm \beta \notin \mathbb{Z}$ is refuted by `Papers.arxiv_2305_10264.not_remark2_goldenRatio` and `Papers.arxiv_2305_10264.not_surjective_irrationalityDiffConst_isCFEquiv_goldenRatio` (see `## Formalization Notes` below for the dense countable realization and spectrum overlap).
Downstream results not formalized (depend on refuted claims): None. (Remark 14 uses only the strict upper bound $C_{\alpha',\beta'} < \tau - 1$ for $\alpha' \sim_c \beta' \sim_c \tau$ and is proved unconditionally.)

## Formalization Notes

1. **Lemma 7 (`main.tex:553-558`, `arXiv:2305.10264v2`) — minor repairable statement**:
   - The compiled text states that if $a_n = 2$, then $\min(\alpha_n, \alpha_{n+1}) \ge \sqrt{2} + 1$. Since $\alpha_n = 2 + 1/\alpha_{n+1}$ and $2 + 1/(\sqrt{2}+1) = \sqrt{2}+1$, if $\alpha_{n+1} < \sqrt{2}+1$ then $\alpha_n > \sqrt{2}+1$, and if $\alpha_{n+1} > \sqrt{2}+1$ then $\alpha_n < \sqrt{2}+1$, whereas the smaller of $\alpha_n, \alpha_{n+1}$ is strictly below $\sqrt{2}+1$ whenever $\alpha_{n+1} \ne \sqrt{2}+1$ (for instance, if $a_{n+1} \ge 3$ then $\alpha_n < 2 + \tfrac{1}{3} < \sqrt{2}+1$; if $a_{n+1} = 1$ then $\alpha_{n+1} < 2 < \sqrt{2}+1$). Thus the literal inequality fails whenever $\alpha$ is irrational, $a_n = 2$, and $\alpha_{n+1} \ne \sqrt{2} + 1$ (`Papers.arxiv_2305_10264.not_sqrt_two_add_one_le_min_cfIter_of_cfPartQuot_eq_two` at $\alpha = (\tau + 1)^{-1}$, $n = 1$).
   - The sharp repair $\max(\alpha_n, \alpha_{n+1}) \ge \sqrt{2} + 1$ (`Papers.arxiv_2305_10264.sqrt_two_add_one_le_max_cfIter_of_cfPartQuot_eq_two`, `sqrt_two_add_one_le_cfIter_or_succ_of_cfPartQuot_eq_two`) matches the proof in `main.tex:560-567` and suffices for all downstream results (`prop2_of_denomWord_block`, `forall_exists_irrationalityMeasureFun_diff_ge_silverConst`).
2. **Theorem 4 (`main.tex:487-492`, `1108-1180`) and Remarks 12–13 (`main.tex:1184-1235`, `arXiv:2305.10264v2`) — quadratic-field obstruction and unrestricted spectral gap**:
   - Extending the Section 3 block-elimination argument from $C_2$ to the rational threshold $\frac{277}{500} > C_2$ (`BlockElimination.lean`, `finite_isBoth_denomWord_of_eventually_diff_lt_of_lt`, `isCFEquiv_goldenRatio_or_sqrt_two_of_irrationalityDiffConst_lt`) proves that any irrational pair $(\theta, \omega)$ with $\theta \pm \omega \notin \mathbb{Z}$ and $C_{\theta,\omega} < \frac{277}{500}$ must have both $\theta$ and $\omega$ tail equivalent to either $\tau$ or $\sqrt{2}$.
   - For mixed pairs ($\tau$ and $\sqrt{2}$), Remark 14 (`le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two`) gives $C_{\theta,\omega} \ge \tau - 1 > \frac{277}{500} > C_2$. For $(\theta, \omega)$ with $\theta \sim_c \omega \sim_c \sqrt{2}$ and $\theta \pm \omega \notin \mathbb{Z}$, the convergent denominators have asymptotic ratio $\rho \in (1, \sqrt{2}+1) \cap \mathbb{Q}(\sqrt{2})$, so $C_{\theta,\omega} = \max(\rho, (\sqrt{2}+1)/\rho) - 1 \in (C_2, \sqrt{2}) \cap \mathbb{Q}(\sqrt{2})$ (`Papers.arxiv_2305_10264.exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two`). Because $\sqrt{\sqrt{2}+1} \notin \mathbb{Q}(\sqrt{2})$ (`rat_add_mul_sqrt_two_ne_sqrt_sqrt_two_add_one`), $C_{\theta,\omega} > C_2$ strictly (`not_exists_isCFEquiv_sqrt_two_irrationalityDiffConst_eq`). Together, these cases prove unconditionally that $C_{\theta,\omega} > C_2$ strictly for every irrational pair with $\theta \pm \omega \notin \mathbb{Z}$ and at least one not equivalent to $\tau$ (`irrationalitySilverConst_lt_irrationalityDiffConst_of_not_isCFEquiv_goldenRatio`, `not_theorem4_optimality`), and the realized set of constants in $[C_2, \sqrt{2})$ is countable (`not_surjective_irrationalityDiffConst_isCFEquiv_sqrt_two`, `not_remark1_sqrt_two`).
   - Analogously, for $\alpha \sim_c \beta \sim_c \tau$ with $\alpha \pm \beta \notin \mathbb{Z}$, $C_{\alpha,\beta} \in (C_1, \tau - 1) \cap \mathbb{Q}(\sqrt{5})$ (`exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_goldenRatio`), and since $\sqrt{\tau} \notin \mathbb{Q}(\sqrt{5})$ (`rat_add_mul_sqrt_five_ne_sqrt_goldenRatio`), $C_{\alpha,\beta} > C_1$ strictly and the realized set in $[C_1, \tau - 1)$ is countable (`not_surjective_irrationalityDiffConst_isCFEquiv_goldenRatio`, `not_remark2_goldenRatio`).
   - In the Section 4 proof (`main.tex:1112-1179`), choosing $(U, V) \in \mathbb{Z}^2$ depending on $\varepsilon > 0$ yields $\omega = \omega(\varepsilon) \sim_c \sqrt{2}$ satisfying equation (30) with $C_2 < C_{\sqrt{2}+1, \omega} < C_2 + \varepsilon$ (`forall_eps_exists_isCFEquiv_sqrt_two_diffConst_lt`), and varying the target exponent $x \in (0, 1)$ produces dense subsets of $[C_2, \sqrt{2})$ and $[C_1, \tau - 1)$ (`dense_irrationalityDiffConst_in_Ico_sqrt_two`, `dense_irrationalityDiffConst_in_Ico_goldenRatio`).
3. **Remark 14 (`main.tex:1241-1243`, `arXiv:2305.10264v2`)**:
   - `Papers.arxiv_2305_10264.irrationalityDiffConst_gt_of_isCFEquiv_goldenRatio_sqrt_two` proves $C_{\alpha',\beta'} < C_{\alpha,\beta}$ for all $\alpha \sim_c \tau$, $\beta \sim_c \sqrt{2}$, and all $\alpha' \sim_c \beta' \sim_c \tau$ (including when $\alpha' \pm \beta' \in \mathbb{Z}$, in which case $C_{\alpha',\beta'} = 0$ by `irrationalityDiffConst_eq_zero_of_add_or_sub_intCast`).

## Mathematical Overview & Section Mapping

For an irrational number $\alpha \in \mathbb{R}$, its irrationality measure function is
$$\psi_\alpha(x) = \min_{1 \le q \le x,\, q \in \mathbb{Z}} \|q\alpha\|$$
(`Real.irrationalityMeasureFun`), and for irrational $\alpha, \beta$ with $\alpha \pm \beta \notin \mathbb{Z}$,
$$C_{\alpha,\beta} = \sup \{ C : |\psi_\alpha(t) - \psi_\beta(t)| \ge C \cdot \min(\psi_\alpha(t), \psi_\beta(t)) \text{ for infinitely many } t \in \mathbb{N} \}$$
(`Papers.arxiv_2305_10264.irrationalityDiffConst`). Writing $\tau = \frac{\sqrt{5}+1}{2}$ (`Real.goldenRatio`), $C_1 = \sqrt{\tau} - 1$ (`irrationalityGoldenConst`), and $C_2 = \sqrt{\sqrt{2} + 1} - 1$ (`irrationalitySilverConst`), the formalization maps to `main.tex` as follows:

| Source Reference | Module (`Papers.arxiv_2305_10264.*`) | Key Lean Declarations |
|---|---|---|
| Section 1, Theorem 1 (Dubickas & Kan–Moshchevitin) | `WordBounds` | `infinite_distInt_lt_irrationalityMeasureFun`, `infinite_irrationalityMeasureFun_lt`, `infinite_irrationalityMeasureFun_sign_change`, `forall_exists_irrationalityMeasureFun_lt` |
| Section 1, Theorem 2 / 2' | `MainTheorem` | `forall_exists_irrationalityMeasureFun_diff_ge_goldenConst`, `le_irrationalityDiffConst_goldenConst` |
| Section 1 & Section 3, Main Theorem 3 | `MainTheorem` | `forall_exists_irrationalityMeasureFun_diff_ge_silverConst`, `le_irrationalityDiffConst_silverConst` |
| Section 1 & Section 4, Theorem 4 & equation (30) | `BlockElimination`, `OptimalityAndRemarks` | `forall_eps_exists_isCFEquiv_sqrt_two_diffConst_lt`, `exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two`, `irrationalitySilverConst_lt_irrationalityDiffConst_of_not_isCFEquiv_goldenRatio`, `not_theorem4_optimality` |
| Section 2, word `W` on `{B^j_i, Q^j, T_i}` | `WordLemmas` | `DenomLetter`, `denomUnionSet`, `denomUnionSeq`, `denomWord`, `denomWord_swap`, `denomWord_block_between_both` |
| Section 2, Lemma 5 (Moshchevitin Hilfssatz 3.i) | `WordLemmas` | `finite_convDen_eq_and_succ_eq`, `finite_subword_both_both` |
| Section 2, Lemma 6 (Moshchevitin Hilfssatz 3.ii) | `WordLemmas` | `finite_subword_both_left_both_one`, `finite_subword_both_right_both_one` |
| Section 2, Lemma 7 | `WordBounds` | `sqrt_two_add_one_le_max_cfIter_of_cfPartQuot_eq_two`, `sqrt_two_add_one_le_cfIter_or_succ_of_cfPartQuot_eq_two`, `not_sqrt_two_add_one_le_min_cfIter_of_cfPartQuot_eq_two` |
| Section 2, Lemma 8 | `WordBounds` | `irrationalityMeasureFun_convDen_pred_lt_of_convDen_succ_le`, `irrationalityMeasureFun_convDen_lt_of_left_lt_right` |
| Section 2, Lemma 9 | `WordBounds` | `exists_irrationalityMeasureFun_diff_ge_of_left_mem_denomWord`, `exists_irrationalityMeasureFun_diff_ge_of_right_mem_denomWord` |
| Section 3, Proposition 10 | `WordBlocks` | `prop1_of_denomWord_left`, `prop1_of_denomWord_right` |
| Section 3, Proposition 11 | `WordBlocks` | `prop2_of_denomWord_block` |
| Section 3, equations (14), (15) | `WordBlocks` | `convDen_add_eq_fib_mul`, `convDen_eq_fib_ratio_of_block_eq`, `convDen_succ_lt_of_block_gt` |
| Section 3, Figure 1 (Cases 1, 2.1, 2.2, 2.3.a, 2.3.b, 2.4 & finiteness of `B`) | `MainTheorem`, `BlockElimination` | `finite_isBoth_denomWord_of_eventually_diff_lt`, `finite_isBoth_denomWord_of_eventually_diff_lt_of_lt`, `isCFEquiv_goldenRatio_or_sqrt_two_of_irrationalityDiffConst_lt` |
| Section 4, quadratic-tail asymptotics & Kronecker interlacing | `PeriodicAsymptotics`, `PeriodicRatios` | `convDen_tail_binet`, `exists_tail_ratio_bounds_of_cfIter_eq`, `exists_asymptotic_ratio_of_isCFEquiv_sqrt_two`, `exists_isCFEquiv_sqrt_two_approx_const` |
| Section 5, Remark 12 | `OptimalityAndRemarks` | `dense_irrationalityDiffConst_in_Ico_sqrt_two`, `not_surjective_irrationalityDiffConst_isCFEquiv_sqrt_two`, `not_remark1_sqrt_two` |
| Section 5, Remark 13 | `OptimalityAndRemarks` | `dense_irrationalityDiffConst_in_Ico_goldenRatio`, `not_surjective_irrationalityDiffConst_isCFEquiv_goldenRatio`, `not_remark2_goldenRatio`, `exists_isCFEquiv_goldenRatio_gt_isCFEquiv_sqrt_two` |
| Section 5, Remark 14 | `OptimalityAndRemarks` | `forall_exists_irrationalityMeasureFun_diff_ge_of_isCFEquiv_goldenRatio_sqrt_two`, `le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two`, `irrationalityDiffConst_gt_of_isCFEquiv_goldenRatio_sqrt_two` |

## Shared Carrier Library

General, paper-independent definitions and theorems for the irrationality measure function `Real.irrationalityMeasureFun`, largest convergent denominator index `Dynamics.lastConvDenIdx`, continued-fraction tail equivalence `Real.IsCFEquiv`, plateau and reciprocal identities, and quadratic-field arithmetic in $\mathbb{Q}(\sqrt{5})$ and $\mathbb{Q}(\sqrt{2})$ are formalized in `PaperLib/NumberTheory/DiophantineApproximation/IrrationalityMeasure.lean` and re-used across all modules above.
