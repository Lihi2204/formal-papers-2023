# Conditional Rate-Distortion-Perception Trade-Off (`arXiv:2305.09318v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the conditional rate-distortion-perception coding theorems,
achievability and converse proofs, and unconstrained reductions from `arXiv:2305.09318v2`.

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing
`main.tex` (`arXiv:2305.09318v2`), together with explicit
counterexamples and verified repairs under the paper's standing assumptions.

### 1. Finite-$n$ Empirical vs. Coordinate-Marginal TV Inequality (Section II)

- **Source location**: Section II (Problem Setup and Main Result), unnumbered display immediately
  following Definition 4.
- **Source statement**: The paper states that for every $(n, M, M_0)$ code,
  $$\mathbb{E}_{\mathcal{C}}[d_{\mathrm{TV}}(\hat{P}_{X^n}, \hat{P}_{Y^n})] \le \max_i d_{\mathrm{TV}}(P_{X_i}, P_{Y_i}) \le d_{\mathrm{TV}}(P_{X^n}, P_{Y^n}).$$
- **Note**: For finite blocklength $n$, the first inequality fails because $\hat{P}_{X^n}$
  and $\hat{P}_{Y^n}$ are coupled realizations whose expected empirical total variation can
  strictly exceed $\max_i d_{\mathrm{TV}}(P_{X_i}, P_{Y_i})$ (and $d_{\mathrm{TV}}(P_{X^n}, P_{Y^n})$).
- **Lean counterexample**: `Papers.arxiv_2305_09318.exists_empirical_tv_gt_block_tv`
  (`Papers/arxiv_2305_09318/Defs.lean`): taking $\mathcal{X} = \mathrm{Bool}$, $\mathcal{Z} = \mathrm{Unit}$,
  $X_1 \sim \mathrm{Bern}(1/2)$, $n = 1$, $M = 2$, $M_0 = 1$, and the deterministic code
  $Y_1 = \neg X_1$, both $d_{\mathrm{TV}}(P_{X^1}, P_{Y^1}) = 0$ and
  $\max_i d_{\mathrm{TV}}(P_{X_i}, P_{Y_i}) = 0$, whereas
  $\mathbb{E}[d_{\mathrm{TV}}(\hat{P}_{X^1}, \hat{P}_{Y^1})] = 1 > 0$.
- **Verified repair**: What holds unconditionally (and is what Section V actually uses) is the
  time-mixed marginal bound
  $$d_{\mathrm{TV}}(P_{X_T}, P_{Y_T}) \le \mathbb{E}[d_{\mathrm{TV}}(\hat{P}_{X^n}, \hat{P}_{Y^n})]$$
  (`pmfTVDist_timeMixedMarginal_codeOutputPMF_le_codeEmpiricalPerception`), alongside
  $d_{\mathrm{TV}}(P_{X_T}, P_{Y_T}) \le \max_i d_{\mathrm{TV}}(P_{X_i}, P_{Y_i}) \le d_{\mathrm{TV}}(P_{X^n}, P_{Y^n})$
  (`pmfTVDist_timeMixedMarginal_codeOutputPMF_le_sup`,
  `pmfTVDist_coord_codeOutputPMF_le_codeStrongPerception`, and
  `pmfTVDist_timeMixedMarginal_codeOutputPMF_le_codeStrongPerception`).

### 2. Relaxed Strong-Perception Branch $\mathcal{R}_\gamma^{(s)+}$ for $\Pi < 1$ (Section II & Section IV)

- **Source location**: Section II (Definition 5, Theorem 2.1, and the discussion following
  Theorem 2.2) and Section IV (Achievability).
- **Source statement**: Theorem 2.1 asserts that every $(R, R_0, \Delta, \Pi) \in \mathcal{R}_\gamma^{(s)} =
  \mathcal{R}_\gamma^{(s)-} \cup \mathcal{R}_\gamma^{(s)+}$ is achievable under the strong perceptual
  constraint, where $\mathcal{R}_\gamma^{(s)+}$ only requires $\Pi \ge f(\Delta)$, $R_0 \ge 0$,
  $R \ge I(X; Y \mid Z) + \gamma$, and $\mathbb{E}[D(X, Y)] \le \Delta$ for some channel $P_{Y \mid XZ}$
  (without imposing $\Pi \ge \limsup_{n \to \infty} d_{\mathrm{TV}}(P_X^{\otimes n}, P_Y^{\otimes n})$ or
  requiring $R_0 > 0$).
- **Note**: In the discussion following Theorem 2.2, the paper treats $\Pi \ge f(\Delta)$ as rendering the strong
  perceptual constraint inactive (so that common randomness $R_0 > 0$ is unnecessary). However,
  because total variation is bounded by $1$, $f(\Delta)$ only witnesses a single-letter channel
  achieving rate $R(\Delta)$ (which does not satisfy $R \ge I(X; Y \mid Z) + \gamma$ with $R_0 = 0$
  unless $\Pi \ge 1$ or the achieving channel itself satisfies the asymptotic product-TV bound with
  sufficient common randomness). Indeed, when $f(\Delta) = 0 \le \Pi < 1$ and $R_0 = 0$, the witness
  $Y$ for $(R, 0, \Delta, \Pi) \in \mathcal{R}_\gamma^{(s)+}$ need not satisfy $P_Y = P_X$ even when
  $R > R(\Delta)$, and $R_0 = 0$ precludes the strong-perception likelihood-encoder construction.
- **Lean counterexamples**:
  `Papers.arxiv_2305_09318.exists_mem_strongPlusRegionGamma_not_isAchievableStrong` and
  `Papers.arxiv_2305_09318.exists_mem_strongRegionGamma_not_isAchievableStrong`
  (`Papers/arxiv_2305_09318/StrongPlusCounterexample.lean`): let $\mathcal{X} = \mathrm{Fin}\,3$
  with uniform distribution $P_X$, $\mathcal{Z} = \mathrm{Unit}$, cyclic $0$-$1$ distortion
  $D(x, y) = 0$ if $y \in \{x, x + 1\}$ and $1$ otherwise, $\Delta = 0$, $\Pi = 1/4$, $\gamma = 1/20$,
  $R = 13/20$, and $R_0 = 0$. The cyclic channel $W^\star(\cdot \mid x)$ uniform on $\{x, x + 1\}$
  has zero distortion, $P_Y = P_X$, $I(X; W^\star) = \log_2(3/2) \le 3/5 = 13/20 - 1/20$, and
  $R(0) = \log_2(3/2)$, giving $f(0) = 0 \le 1/4$. Thus $(13/20, 0, 0, 1/4) \in
  \mathcal{R}_{1/20}^{(s)+}(P_{XZ}, D) \subseteq \mathcal{R}_{1/20}^{(s)}(P_{XZ}, D)$. Yet a
  combinatorial counting and Markov argument over blocklengths $n \ge 60$ shows that any
  $(n, 2^{n(13/20 + \varepsilon)}, 2^{n\varepsilon})$ code with vanishing distortion must have
  strong perception loss strictly exceeding $1/2 > 1/4 + \varepsilon$, so
  $\neg \mathrm{IsAchievableStrong}\,P_{XZ}\,D\,(13/20)\,0\,0\,(1/4)$.
- **Verified repairs**:
  1. For $\mathcal{R}_\gamma^{(s)+}$ with $1 \le \Pi$, the perceptual constraint
     $d_{\mathrm{TV}}(P_{X^n}, P_{Y^n}) \le 1 \le \Pi$ holds automatically, so Theorem 2.1 holds
     verbatim (`IsBoundedDistortion.isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le`).
  2. Replacing $\mathcal{R}_\gamma^{(s)-} \cup \mathcal{R}_\gamma^{(s)+}$ by the unsplit
     Markov-chain region $\mathcal{R}_\gamma^{(s),\mathrm{full}}$ (`strongFullRegionGamma`,
     requiring $\exists (U, Y)$ with $X \perp Y \mid (U, Z)$, $R \ge I(X; U \mid Z) + \gamma$,
     $R + R_0 \ge I(Y; U \mid Z) + \gamma$, $\Delta \ge \mathbb{E}[D(X, Y)]$, and
     $\Pi \ge \limsup_{n \to \infty} d_{\mathrm{TV}}(P_X^{\otimes n}, P_Y^{\otimes n})$, with
     $\mathcal{R}_\gamma^{(s)-} \subseteq \mathcal{R}_\gamma^{(s),\mathrm{full}}$) recovers full
     unconditional achievability (`IsBoundedDistortion.isAchievableStrong_of_mem_strongFullRegionGamma`
     and `isAchievableStrong_of_mem_strongMinusRegionGamma`).

### Note on Section V Auxiliary Random Variable Notation

- In Section V (Converse), the paper informally writes $U := (T, M, K)$ while
  explicitly conditioning on $Z^n$ throughout the mutual-information chains. In `ConverseChannels.lean`
  and `Converse.lean`, defining $U := (T, M, K, Z^n)$ makes the single-letter Markov chain
  $X_T \perp Y_T \mid (U, Z_T)$ exact and agrees with Equations (5) and (6).

### Note on Theorem 2.4 Constraint-Set Nonemptiness Guards (`Real.sInf ∅ = 0`)

- In Section II (Theorem 2.4, `main.tex:329-335`), the infimum is over $\mathbb{R}_{\ge 0} \cup \{+\infty\}$,
  where $\inf \emptyset = +\infty$ renders the upper bound $R_{\mathrm{op}}^{(s)}(\Delta, \Pi) \le R^{(s)}(\Delta, \Pi)$
  vacuously true when the informational constraint set is empty. Because Lean's `Real.sInf` maps $\emptyset$
  to $0$ (while non-i.i.d. mixtures can achieve $(\Delta, \Pi)$ with strictly positive operational rate
  when $\Pi < 1$ even if no single-letter channel with $P_Y = P_X$ achieves distortion $\Delta$),
  `operationalStrongRDP_le_infoStrongRDP` and `operationalStrongRDP_le_operationalStrongIIDRDP` in
  `Converse.lean` carry explicit constraint-set nonemptiness hypotheses `hne`. By contrast,
  `infoStrongRDP_le_operationalStrongIIDRDP` and `operationalEmpiricalRDP_eq_infoEmpiricalRDP`
  hold unconditionally for all $\Delta, \Pi \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Conditional Rate-Distortion-Perception Trade-Off*
- **Author(s)**: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han
- **Copyright**: Copyright © 2023 Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.09318 (`arXiv:2305.09318v2`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Notes

- Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
  with no `sorry`s, no extra axioms, and no external axiomatized theorems.
- All declarations lie strictly inside `namespace Papers.arxiv_2305_09318`.
- **Converse hypothesis (Theorem 2.2 & Theorem 2.4)**: Following Theorem 2.2 and Theorem 2.4
  of `arXiv:2305.09318v2`, the
  strong-perception converse (`IsAchievableStrongIID.mem_closure_strongRegion`) and matching
  informational lower bound (`infoStrongRDP_le_operationalStrongIIDRDP`) assume that $(Y^n, Z^n)$
  are jointly i.i.d. across block coordinates at each blocklength $n$ with an arbitrary
  $n$-dependent single-letter law $P_{Y_1, Z_1}^{(n)}$ (`IsAchievableStrongIID`,
  `operationalStrongIIDRDP`), handled via Carathéodory support reduction and simplex compactness
  (`SupportReduction.lean`). Without that i.i.d. restriction, the upper bound
  `operationalStrongRDP_le_infoStrongRDP` holds at $R_0 = \infty$ whenever the informational
  constraint set is nonempty (guarding Lean's `Real.sInf ∅ = 0` convention), while
  `infoStrongRDP_le_operationalStrongIIDRDP` holds unconditionally.
- **Achievability of $\mathcal{R}_\gamma^{(s)+}$ (Theorem 2.1)**: As documented in `## Formalization Notes`,
  the unsplit strong-perception region $\mathcal{R}_\gamma^{(s),\mathrm{full}}$
  (`strongFullRegionGamma`) and the active branch $\mathcal{R}_\gamma^{(s)-}$ are achievable as
  stated, whereas the relaxed branch $\mathcal{R}_\gamma^{(s)+}$ (`strongPlusRegionGamma`)
  requires $1 \le \Pi$ when $R_0 = 0$ (`isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le`),
  as shown by the counterexamples `exists_mem_strongPlusRegionGamma_not_isAchievableStrong` and
  `exists_mem_strongRegionGamma_not_isAchievableStrong`.

## Module Map

| File | Contents |
|:--- |:--- |
| [`TotalVariation.lean`](Papers/arxiv_2305_09318/TotalVariation.lean) | `pmfTVDist` (Definition 3), Properties 1–4, Yassaee et al. Lemma 5, `empiricalPMF`, `timeMixedMarginal` bounds |
| [`Defs.lean`](Papers/arxiv_2305_09318/Defs.lean) | Bounded distortion, `CondRDPCode` (Definition 1 & Figure 1), regions, achievability, RDP functions, finite-$n$ TV inequality counterexample |
| [`ChannelSynthesisDefs.lean`](Papers/arxiv_2305_09318/ChannelSynthesisDefs.lean) | Conditioned local synthesis distributions and information-density quantities |
| [`ChannelSynthesis.lean`](Papers/arxiv_2305_09318/ChannelSynthesis.lean) | Non-asymptotic $L^2$ local channel synthesis bound, Lemma 2 (Cuff 2013 Cor. VII.6, including $\lfloor 2^{nR}\rfloor$ specialization), averaged i.i.d. corollary |
| [`EmpiricalConcentrate.lean`](Papers/arxiv_2305_09318/EmpiricalConcentrate.lean) | Empirical TV concentration, quantitative product-TV contraction, asymptotic product TV $0/1$ dichotomy, conditional DPI, compactness, Lemma 1 ($\mathcal{R}^{(s)} \subseteq \mathcal{R}^{(e)}$) |
| [`LikelihoodEncoderDefs.lean`](Papers/arxiv_2305_09318/LikelihoodEncoderDefs.lean) | Random codebook ensemble, likelihood encoder/decoder, `likelihoodCode`, auxiliary system `auxiliarySystemPMF` |
| [`LikelihoodEncoder.lean`](Papers/arxiv_2305_09318/LikelihoodEncoder.lean) | Exact TV identities (Equations (2)–(3)), strong perception triangle bound, codebook-averaged product identity (Equation (4)) |
| [`Achievability.lean`](Papers/arxiv_2305_09318/Achievability.lean) | Codebook variance concentration, derandomization, Theorem 2.1 |
| [`ConverseChannels.lean`](Papers/arxiv_2305_09318/ConverseChannels.lean) | Time-mixed single-letter channels (`U = (T, M, K, Z^n)`) and Equations (5)–(6) converse chains |
| [`SupportReduction.lean`](Papers/arxiv_2305_09318/SupportReduction.lean) | Carathéodory auxiliary-alphabet support reduction (`exists_auxChannels_card_le`) and fixed-alphabet channel-pair compactness (`exists_limit_auxChannels_of_seq`) |
| [`Converse.lean`](Papers/arxiv_2305_09318/Converse.lean) | Theorem 2.2, Theorems 2.3–2.4, Section VI reductions, strict trade-off & non-vacuity witnesses |
| [`StrongPlusCounterexample.lean`](Papers/arxiv_2305_09318/StrongPlusCounterexample.lean) | Counterexamples `exists_mem_strongPlusRegionGamma_not_isAchievableStrong` and `exists_mem_strongRegionGamma_not_isAchievableStrong` to unconstrained $\mathcal{R}_\gamma^{(s)+}$ achievability for $\Pi < 1$ |

## Main Declarations

- **Preliminary Properties & Local Channel Synthesis**:
  - `pmfTVDist_eq_iSup_abs_sub` (Definition 3), `pmfTVDist_channelJointPMF` (Property 1),
    `pmfTVDist_map_le` / `pmfTVDist_fst_le` / `pmfTVDist_snd_le` (Property 2),
    `pmfTVDist_triangle` (Property 3), `pmfTVDist_bind_le` (Property 4),
    `abs_expect_sub_le_mul_pmfTVDist` (Yassaee–Aref–Gohari Lemma 5),
    `pmfTVDist_timeMixedMarginal_codeOutputPMF_le_sup`,
    `pmfTVDist_coord_codeOutputPMF_le_codeStrongPerception`
  - `tendsto_localSynthesisExpectedTV_zero` & `tendsto_localSynthesisExpectedTV_floor_zero`
    (Lemma 2)
  - `strongRegion_subset_empiricalRegion` (Lemma 1)
- **Achievability (Theorem 2.1)**:
  - `IsBoundedDistortion.isAchievableEmpirical_of_mem_empiricalRegionGamma`
  - `IsBoundedDistortion.isAchievableStrong_of_mem_strongFullRegionGamma`
  - `IsBoundedDistortion.isAchievableStrong_of_mem_strongMinusRegionGamma`
  - `IsBoundedDistortion.isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le`
- **Converse & Rate-Distortion-Perception Functions (Theorems 2.2–2.4 & Section VI)**:
  - `exists_auxChannels_card_le` & `exists_limit_auxChannels_of_seq` (Carathéodory support
    reduction and compactness for $n$-dependent i.i.d. laws)
  - `IsAchievableEmpirical.mem_closure_empiricalRegion` (Theorem 2.2, empirical)
  - `IsAchievableStrongIID.mem_closure_strongRegion` (Theorem 2.2, strong under i.i.d. $(Y^n, Z^n)$)
  - `operationalEmpiricalRDP_eq_infoEmpiricalRDP` & `sInf_empiricalRegion_eq_infoEmpiricalRDP` (Theorem 2.3)
  - `operationalStrongRDP_le_infoStrongRDP`, `operationalStrongRDP_le_operationalStrongIIDRDP`,
    `infoStrongRDP_le_operationalStrongIIDRDP`, `sInf_strongFullRegion_eq_infoStrongRDP`
    (Theorem 2.4)
  - `infoEmpiricalRDP_eq_condRateDistortion_of_one_le`, `infoStrongRDP_eq_condRateDistortion_of_one_le`,
    `infoEmpiricalRDP_eq_condRateDistortion_of_perceptionThreshold_le`,
    `infoStrongRDP_eq_condRateDistortion_of_perceptionThreshold_le`,
    `condRateDistortion_eq_zero_of_unconstrained_distortion`,
    `infoEmpiricalRDP_eq_zero_of_unconstrained_distortion`,
    `infoStrongRDP_eq_zero_of_unconstrained_distortion`,
    `exists_bool_infoRDP_strict_tradeoff`, `exists_bool_mem_strongMinusRegionGamma`,
    `exists_bool_isAchievableStrongIID` (Section VI & witnesses)
- **Counterexamples**:
  - `exists_empirical_tv_gt_block_tv`,
    `exists_mem_strongPlusRegionGamma_not_isAchievableStrong`,
    `exists_mem_strongRegionGamma_not_isAchievableStrong`
