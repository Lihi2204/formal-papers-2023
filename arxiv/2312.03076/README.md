# XOR Lemmas for Communication via Marginal Information (`arXiv:2312.03076`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Siddharth Iyer and Anup Rao,
*XOR Lemmas for Communication via Marginal Information* (`arXiv:2312.03076`).

## Overview

This package formalizes the full marginal-information framework and all nine headline XOR and
direct-product theorems of Iyer and Rao (`arXiv:2312.03076`), completely `sorry`-free and verified
under standard Lean axioms:

- **Core definitions & preliminaries** (`Defs.lean`, `MkProtocolDist.lean`, `ProtocolMarginal.lean`,
  `MarginalInfoBounds.lean`, `Subroutines.lean`, `SendFin.lean`, `RoundSim.lean`, `FirstDiff.lean`):
  worst-case and distributional advantage (`adv`, `advDist`, `advRounds`, `advDistRounds`),
  success probability (`suc`, `sucDist`, `sucRounds`, `sucDistRounds`), $n$-fold XOR and tuple
  functions (`xorPow`, `tuplePow`), product input distributions (`prodDistPow`, `IsProductDist`),
  rectangular sets and distributions (`IsRectangularSet`, `IsRectangularDist`), protocol
  distributions (`IsProtocolDist`, `ProtocolCommBound`), marginal information (`marginalInfo`,
  `extMarginalInfo`), Pinsker's inequality, multiplicativity of rectangular distributions, round
  simulation (`round_sim`), and first-difference finding (`first_diff_protocol`).
- **Step 1 — Marginal information of efficient protocols** (`Trimming.lean`, `Step1.lean`):
  the trimming lemma (`trimming_lemma`), advantage-preserving rectangular subsets
  (`adv_preserving`, `adv_preserving_split`), `claim_info_rect_bounds`, and
  `thm_construct_rect_dist`.
- **Step 2 — Subadditivity and single-shot reduction** (`SubaddSplit.lean`, `SubaddPrune.lean`,
  `SubaddReduce.lean`, `Subadditivity.lean`, `SingleShot.lean`):
  `thm_subadditivity` and `thm_single_shot_marg_bound`.
- **Consequences of small marginal information** (`ConsequencesKL.lean`, `PinskerBound.lean`,
  `Consequences.lean`, `ConsequencesRounds.lean`):
  `prop_S_ub_lb`, `claim_q_S_lb`, `claim_mext_bounds`, `claim_R_dense_in_S`,
  `claim_R_bound_for_Braverman`, `lemma_pinsker_l1_bound`, and `lemma_mext_log_ratio_adv`.
- **Step 3 — Four compression theorems** (`SimReject.lean`, `SimGeneralDefs.lean`,
  `SimGeneralProto.lean`, `SimGeneralProb.lean`, `SimGeneralBadEvent.lean`, `SimGeneral.lean`,
  `SmoothingDefs.lean`, `SmoothingHelpers.lean`, `Smoothing.lean`, `DivConcentrateDefs.lean`,
  `DivConcentrateCond.lean`, `DivConcentrate.lean`, `SimExternalDefs.lean`,
  `SimExternalProto.lean`, `SimExternalProb.lean`, `SimExternalStep3.lean`,
  `SimExternalBadEvent.lean`, `SimExternal.lean`, `SimBoundedRoundDefs.lean`,
  `SimBoundedRoundDist.lean`, `SimBoundedRoundProb.lean`, `SimBoundedRound.lean`,
  `SimBravermanDefs.lean`, `SimBraverman.lean`):
  `thm_simulation`, `thm_smoothing`, `lemma_divconcentrate`, `thm_simulation_external`,
  `thm_bounded_round_sim`, and `thm_braverman_sim`.
- **Bridges, Yao's min-max principle, and headline XOR / direct-product theorems**
  (`YaoMinMax.lean`, `ProtocolBridges.lean`, `MainTheoremsReductions.lean`,
  `MainTheoremsHelpers.lean`, `MainTheorems.lean`):
  Farkas-based Yao min-max (`yao_adv`, `yao_suc`, `yao_advRounds`, `yao_sucRounds`),
  odd-majority amplification (`adv_le_of_amp_lt_half`), Walsh–Fourier tuple-to-XOR reduction
  (`sucDist_tuplePow_le_of_xorPow`, `sucDistRounds_tuplePow_le_of_xorPow`), all nine headline
  results (`thm_main`, `thm_main2`, `cor_tuple_worst`, `cor_tuple_dist`, `thm_main3_prod`,
  `cor_tuple_prod`, `thm_main_round`, `cor_tuple_round_dist`, `cor_tuple_round_worst`), and the
  unconditional non-degenerate witness `thm_nonvacuity_innerProduct2` on $\mathrm{IP}_2$ over
  $\{0, 1\}^2 \times \{0, 1\}^2$.
- **Compiling statement-level counterexamples** (`Counterexamples.lean`):
  public counterexample theorems backing the four statement-level repairs documented below.

### Upstream Reuse

- `CslibFrontier.Computability.Communication.Protocol` (`Cslib.Communication.Protocol`, `.run`,
  `.depth`, `.leafCount`, `.comap`, `.swap`, `.aliceSend`, `.bobSend`)
- `CslibFrontier.Computability.Communication.Randomized` (`Cslib.Communication.PublicCoin`,
  `PublicCoin.errorProb`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` (`Matrix.not_exists_mulVec_le_iff`)
- `CslibFrontier.Probability.Divergence`, `CslibFrontier.Probability.Product`, and
  `CslibFrontier.Probability.PMF.{Event,Expect,Map,ToReal}`
- Standard `Mathlib` probability, real analysis, logarithm/exponential, and finite combinatorics.

## Source & Attribution

- **Title**: *XOR Lemmas for Communication via Marginal Information*
- **Author(s)**: Siddharth Iyer, Anup Rao
- **Copyright**: Copyright © 2023 Siddharth Iyer, Anup Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03076v3 (`arXiv:2312.03076v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `arXiv:2312.03076`, four boundary conditions in intermediate statements
required mild clarifications to make the universal quantifiers true everywhere; each case is
witnessed by a compiling counterexample theorem in `Counterexamples.lean` under standard Lean
axioms, and the sharp repaired statements suffice for all nine headline theorems without change:

1. **Floored logarithm in subadditivity (`thm:subadditivity`, `subadd.tex:4-10`, `arXiv:2312.03076`)**:
   As written, the additive error term $O(I \log(\mathsf{M}_I(p, f \oplus g) / I))$ becomes
   arbitrarily negative as $\mathsf{M}_I(p, f \oplus g) / I \to 0^+$, which makes the stated bound
   fail for biased single-party distributions with tiny positive marginal information (witnessed by
   `Papers.arxiv_2312_03076.thm_subadditivity_literal_false`). Replacing $\log(M / I)$ by
   $\log_2 \max(1, M / I)$ yields the true statement formalized in `thm_subadditivity`, preserving
   the intended $O(I \log(M / I))$ growth whenever $M \ge 2 I$.
2. **Floored logarithm in single-shot reduction (`lem:single-shot-marg-bound`, `main.tex:154-156`,
   `arXiv:2312.03076`)**:
   For the same reason, the unfloored term $\Delta I \log(\mathsf{M}_I(p, f^{\oplus n}) / (n I))$
   becomes arbitrarily negative as $\mathsf{M}_I / (n I) \to 0^+$ (witnessed by
   `Papers.arxiv_2312_03076.thm_single_shot_marg_bound_literal_false`). Replacing it by
   $\Delta I (1 + \log_2 \max(1, M / (n I)))$ gives the sharp statement formalized in
   `thm_single_shot_marg_bound`, which is used directly in all headline XOR lemmas.
3. **Round count $C \ge 2$ in external-information compression (`simulationtheorem2`,
   `main.tex:167-169`, `arXiv:2312.03076`)**:
   At $C = 1$, the communication budget $\Delta I \log_2^2 C$ collapses to $0$, whereas a $1$-round
   protocol computing $x \oplus y$ on uniform inputs has zero external marginal information and
   zero $0$-bit advantage (witnessed by `Papers.arxiv_2312_03076.thm_simulation_external_c1_false`).
   Adding the natural condition $C \ge 2$ (which holds automatically in `thm_main3_prod` where
   $C_p = 2 d + 2 \ge 2$) gives the true statement formalized in `thm_simulation_external`.
4. **Round count $r \ge 2$ in bounded-round compression (`thm:bounded-round-sim`,
   `main.tex:177-179`, `arXiv:2312.03076`)**:
   At $r = 1$, the stated $r$-round simulation fails because a protocol distribution with $1$ round
   and $M_1 = \{0, 1\}$ has only one speaker, yet $\mathsf{M}_I$ can be small while no $1$-round
   protocol can achieve positive advantage on an XOR-type function (witnessed by
   `Papers.arxiv_2312_03076.thm_bounded_round_sim_r1_false`). Requiring $r \ge 2$ yields
   `thm_bounded_round_sim`; for `thm_main_round`, `cor_tuple_round_dist`, and
   `cor_tuple_round_worst`, the cases $r = 0$ and $r = 1$ are proved directly via
   `advDistRounds_zero_xorPow_lt`, `advDistRounds_one_xorPow_le`, and
   `sucDistRounds_tuplePow_leaf_le`.

## Fidelity Audit Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem `maintheorem` (`main.tex:34-36`) | `thm_main` | Source: $C > 1/\kappa$, $\mathsf{adv}(C, f) < 1/2$. Lean adds tacit $0 < n$ and `[Fintype X] [Fintype Y]`. | Exact match: $\mathsf{adv}(\kappa C \sqrt{n} / \log_2(C n), f^{\oplus n}) < \exp(-\kappa n)$. | `adv`, `xorPow` | Universe-polymorphic `Type*`, canonical `PublicCoin`, no extra hypotheses, non-vacuity via `thm_nonvacuity_innerProduct2`. | `FAITHFUL` |
| Definition `rectangular` (`main.tex:92-98`) | `IsRectangularSet`, `IsRectangularDist` | Exact match on finite `X, Y, M`. | Exact match: indicator/density factorizes into $x$- and $y$-dependent factors per transcript $m$. | `PMF`, `margXY` | Canonical `PMF` carrier, verified equivalence `isRectangularDist_iff_exists_real`. | `FAITHFUL` |
| Definition `marginaldef` (`main.tex:104-110`) | `marginalInfoDist`, `marginalInfo` | Source: $I \ge 1$, $\delta = 1/15$, protocol distribution $p$. Lean matches with `EReal` infimum over rectangular `q`. | Exact match: infimum over rectangular `q` of worst-case $\log_2(q(xym)/p(xym))$ plus KL and $-(12/\delta) I \log_2 \lvert\mathbb{E}[(-1)^f]\rvert$. | `IsRectangularDist`, `deltaConst`, `condXGivenYM`, `condYGivenXM`, `condAdv` | Exact `δ = 1/15`, totalized `⊤` outside support, `EReal` infimum. | `FAITHFUL` |
| Definition `extMarginalInfo` (`main.tex:116-122`) | `extMarginalInfoDist`, `extMarginalInfo` | Source: $I \ge 1$, $\delta = 1/15$, protocol distribution $p$. Lean matches with `EReal` infimum over rectangular `q`. | Exact match: replaces internal KL terms by external $\log_2(q(xy\mid m)/p(xy\mid m))$ term. | `IsRectangularDist`, `condXYGivenM`, `condAdv` | Exact `δ = 1/15`, proved equal to `marginalInfo` on product inputs (`extMarginalInfo_eq_marginalInfo_of_prod`). | `FAITHFUL` |
| Theorem `thm:construct-rect-dist` (`main.tex:142-145`) | `thm_construct_rect_dist` | Source: protocol $p$ of communication $C$, $I \ge 1$. Lean adds tacit $0 < \mathsf{expectedCondAdv}\,p\,f$ (required for $\log_2 A$). | Exact match: $\mathsf{M}_I(p, f) \le 2 C - (1 + 12/\delta) I \log_2 A + 560 I$. | `IsProtocolDist`, `ProtocolCommBound`, `marginalInfo`, `expectedCondAdv` | Exact constants (`2`, `1 + 12/δ`, `560`), canonical `IsProtocolDist`. | `FAITHFUL` |
| Theorem `lem:single-shot-marg-bound` (`main.tex:154-156`) | `thm_single_shot_marg_bound`, `thm_single_shot_marg_bound_literal_false` | Source: $I \ge 1$, $p$ for $f^{\oplus n}$ on $\mu^n$. Lean adds tacit $0 < n$, $0 < r$, $0 \le M_{\mathrm{val}}$. | Case-1 repair: floors $\log_2(M / (n I))$ to $1 + \log_2 \max(1, M / (n I))$ (see Formalization Notes #2). | `IsProtocolDist`, `prodDistPow`, `xorPow`, `marginalInfo` | Literal form disproved in `Counterexamples.lean`; preserves round count and $M'_j = M_j$ for $j > 1$. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem `simulationthoerem` (`main.tex:164-165`) | `thm_simulation` | Source: $\alpha > 0$, $I \ge 1$, $m_2, \dots, m_C \in \{0, 1\}$, $\mathsf{M}_I(p, f) \le \alpha I$. Exact match in Lean. | Exact match: $\mathsf{adv}_{p(xy)}(\Delta(I + \sqrt{C I} \log_2(C I)), f) \ge 1/\Delta$. | `IsProtocolDist`, `marginalInfo`, `advDist` | Handles all $C \ge 0$ (`C < 2` routed via bounded-round/trivial case), no extra hypotheses. | `FAITHFUL` |
| Theorem `simulationtheorem2` (`main.tex:167-169`) | `thm_simulation_external`, `thm_simulation_external_c1_false` | Source: $\alpha > 0$, $I \ge 1$, $m_2, \dots, m_C \in \{0, 1\}$, $\mathsf{M}^{\mathsf{ext}}_I(p, f) \le \alpha I$. Lean adds $2 \le C$ (see Formalization Notes #3). | Exact match: $\mathsf{adv}_{p(xy)}(\Delta I \log_2^2 C, f) \ge 1/\Delta$. | `IsProtocolDist`, `extMarginalInfo`, `advDist` | $C = 1$ disproved in `Counterexamples.lean`; $C \ge 2$ holds automatically in `thm_main3_prod`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem `thm:braverman-sim` (`main.tex:172-174`) | `thm_braverman_sim` | Source: $\alpha > 0$, $I \ge 1$, $\mathsf{M}_I(p, f) \le \alpha I$. Exact match in Lean (for arbitrary $C \in \mathbb{N}$). | Exact match: $\mathsf{adv}_{p(xy)}(\Delta I, f) \ge \exp(-\Delta I)$. | `IsProtocolDist`, `marginalInfo`, `advDist` | Exact communication-independent simulation; handles $C = 0$ via padding. | `FAITHFUL` |
| Theorem `thm:bounded-round-sim` (`main.tex:177-179`) | `thm_bounded_round_sim`, `thm_bounded_round_sim_r1_false` | Source: $\alpha > 0$, $I \ge 1$, $r$-round $p$ with $M_r = \{0, 1\}$, $\mathsf{M}_I(p, f) \le \alpha I$. Lean adds $2 \le r$ (see Formalization Notes #4). | Exact match: $\mathsf{adv}^r_{p(xy)}(\Delta r (I + \log_2 r), f) \ge 1/\Delta$. | `IsProtocolDist`, `marginalInfo`, `advDistRounds` | $r = 1$ disproved in `Counterexamples.lean`; $r = 0, 1$ handled separately in `thm_main_round`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem `maintheorem2` (`main.tex:205-207`) | `thm_main2` | Source: $C > 1/\kappa$, $\mathsf{adv}_\mu(C, f) \le \kappa$. Lean adds tacit $0 < n$ and `[Fintype X] [Fintype Y]`. | Exact match: $\mathsf{adv}_{\mu^n}(\kappa C \sqrt{n} / \log_2(C n), f^{\oplus n}) \le \exp(-\kappa n)$. | `advDist`, `prodDistPow`, `xorPow` | Universe-polymorphic `Type*`, exact budget and exponent. | `FAITHFUL` |
| Corollary 1 (`main.tex:216-219`) | `cor_tuple_worst` | Source: $C > 1/\kappa$, $\mathsf{adv}(C, f) < \kappa$. Lean adds tacit $0 < n$. | Exact match: $\mathsf{suc}(\kappa C \sqrt{n} / \log_2(C n), f^n) < \exp(-\kappa n)$. | `adv`, `suc`, `tuplePow` | Derived via `yao_adv`, `yao_suc`, and `cor_tuple_dist`. | `FAITHFUL` |
| Corollary 2 (`main.tex:220-223`) | `cor_tuple_dist` | Source: $C > 1/\kappa$, $\mathsf{adv}_\mu(C, f) < \kappa$. Lean adds tacit $0 < n$. | Exact match: $\mathsf{suc}_{\mu^n}(\kappa C \sqrt{n} / \log_2(C n), f^n) < \exp(-\kappa n)$. | `advDist`, `sucDist`, `prodDistPow`, `tuplePow` | Combines Walsh–Fourier reduction (`n ≥ N₀`) and single-coordinate projection (`n < N₀`). | `FAITHFUL` |
| Theorem `maintheorem3` (`main.tex:229-232`) | `thm_main3_prod` | Source: product $\mu$, $C > 1/\kappa$, $\mathsf{adv}_\mu(C, f) < \kappa$. Lean adds tacit $0 < n$. | Exact match: $\mathsf{adv}_{\mu^n}(\kappa C n / \log_2^2(C n), f^{\oplus n}) < \exp(-\kappa n)$. | `IsProductDist`, `advDist`, `prodDistPow`, `xorPow` | Uses `extMarginalInfo_eq_marginalInfo_of_prod` and `thm_simulation_external` ($C_p = 2 d + 2 \ge 2$). | `FAITHFUL` |
| Corollary 3 (`main.tex:236-239`) | `cor_tuple_prod` | Source: product $\mu$, $C > 1/\kappa$, $\mathsf{adv}_\mu(C, f) < \kappa$. Lean adds tacit $0 < n$. | Exact match: $\mathsf{suc}_{\mu^n}(\kappa C n / \log_2^2(C n), f^n) < \exp(-\kappa n)$. | `IsProductDist`, `advDist`, `sucDist`, `prodDistPow`, `tuplePow` | Full $n \ge 1$ coverage via `thm_main3_prod` and coordinate projection. | `FAITHFUL` |
| Theorem `maintheoremround` (`main.tex:241-244`) | `thm_main_round` | Source: $C > (r \log_2 r + 1)/\kappa$, $\mathsf{adv}^r_\mu(C, f) < \kappa$. Lean adds tacit $0 < n$ (holds for all $r \in \mathbb{N}$). | Exact match: $\mathsf{adv}^r_{\mu^n}((\kappa C / r - \log_2 r) n, f^{\oplus n}) < \exp(-\kappa n)$. | `advDistRounds`, `prodDistPow`, `xorPow` | Covers $r = 0$, $r = 1$, and $r \ge 2$ (with Bob-first player-swap symmetry). | `FAITHFUL` |
| Corollary 4 (`main.tex:247-248`) | `cor_tuple_round_dist` | Source: $C > 7 (r \log_2 r) / \kappa$, $\mathsf{adv}^r_\mu(C, f) < \kappa$. Lean adds tacit $0 < n$. | Exact match: $\mathsf{suc}^r_{\mu^n}((\kappa C / r - \log_2 r) n, f^n) < \exp(-\kappa n)$. | `advDistRounds`, `sucDistRounds`, `prodDistPow`, `tuplePow` | Covers $r = 0$, $r = 1$ (both $0 < C < 1$ via leaf counting and $C \ge 1$), and $r \ge 2$. | `FAITHFUL` |
| Corollary 5 (`main.tex:250-252`) | `cor_tuple_round_worst` | Source: $C > 7 (r \log_2 r) / \kappa$, $\mathsf{adv}^r(C, f) < \kappa$. Lean adds tacit $0 < n$. | Exact match: $\mathsf{suc}^r((\kappa C / r - \log_2 r) n, f^n) < \exp(-\kappa n)$. | `advRounds`, `sucRounds`, `tuplePow` | Derived via `yao_advRounds`, `yao_sucRounds`, and `cor_tuple_round_dist`. | `FAITHFUL` |
| Definition `IsProtocolDist` (`defs.tex:53-55`) | `IsProtocolDist`, `mkProtocolDist` | Alternating odd/even round factorization over `Transcript M`. | Exact match: $p(xym) = p(xy) p(m_0) \prod_{i \text{ odd}} p(m_i\mid x m_{<i}) \prod_{i \text{ even}} p(m_i\mid y m_{<i})$. | `Transcript`, `condMsgGivenX`, `condMsgGivenY`, `margXY`, `margM0` | Dependent finite alphabets `M : Fin (r + 1) → Type*`, constructive builder `mkProtocolDist`. | `FAITHFUL` |
| Proposition `cor:multiplicativity` (`defs.tex:76-84`) | `cor_multiplicativity`, `condXYGivenM_eq_mul_of_rect_prod` | Source: rectangular $v$ on product inputs $x_1 x_2, y_1 y_2$. Exact match in Lean. | Exact match: $v(xy\mid w) = v(y_1\mid w) v(x_2\mid w)$ and marginal factorization. | `IsRectangularDist`, `prodInputDist`, `margW` | Directly checked on product input spaces. | `FAITHFUL` |
| Lemma `extproduct` (`defs.tex:112-114`) | `extMarginalInfo_eq_marginalInfo_of_prod` | Source: $p(xy)$ is a product distribution. Exact match in Lean. | Exact match: $\mathsf{M}^{\mathsf{ext}}_I(p, f) = \mathsf{M}_I(p, f)$. | `IsProductDist`, `extMarginalInfo`, `marginalInfo` | Holds for all $I \in \mathbb{R}$ and all $p, f$. | `FAITHFUL` |
| Definition KL divergence (`defs.tex:131-134`) | `klDivBits` | Two PMFs $a, b$ on a finite type. | Exact match: $\sum_u a(u) \log_2(a(u)/b(u))$ (with standard $0 \log 0 = 0$ convention). | `PMF`, `Real.logb` | Grounded in `Cslib.Probability.PMF` divergence API. | `FAITHFUL` |
| Proposition `eq:div-non-neg`, `eq:pinsker-inequality` (`defs.tex:136-142`) | `klDivBits_nonneg`, `pinsker_l1_bits` | Source: distributions $a, b$ with $\mathrm{supp}(a) \subseteq \mathrm{supp}(b)$. Exact match in Lean. | Exact match: $D(a \Vert b) \ge 0$ and $\Vert a - b\Vert_1 \le \sqrt{2 \ln 2 \cdot D(a \Vert b)}$. | `klDivBits`, `l1Dist` | Standard Pinsker constant $\sqrt{2 \ln 2}$. | `FAITHFUL` |
| Lemma `lem:round-sim` (`defs.tex:158-166`) | `round_sim` | Source: distributions $u, v$, $\varepsilon > 0$, $D(u \Vert v) \le B$. Exact match in Lean. | Exact match: public-coin protocol with $O(B + \log(1/\varepsilon))$ bits outputting exact sample with probability $\ge 1 - \varepsilon$. | `RoundSimPkg`, `klDivBits` | Exact support/probability coupling used across Step 3 modules. | `FAITHFUL` |
| Lemma `lem:first-diff` (`defs.tex:171-173`) | `first_diff_protocol`, `first_diff_protocol_fintype` | Source: length-$C$ strings, error parameter $\varepsilon > 0$. Exact match in Lean. | Exact match: $O(\log(C / \varepsilon))$-bit public-coin protocol finding first differing coordinate with error $\le \varepsilon$. | `firstDiff`, `PublicCoin` | Used inside `SimGeneralProto.lean` and `SimGeneral.lean`. | `FAITHFUL` |
| Claim `claim:info-rect-bounds` (`reduction-comm.tex:9-17`) | `claim_info_rect_bounds` | Source: rectangular maximizer $R$ of `rectAdvObjective`, protocol $p$ of communication $C$. Exact match in Lean. | Exact match: rectangular $T \subseteq R$ with $p(T \mid R) \ge 1/4$, pointwise density/KL bounds, and advantage preservation. | `IsRectangularSet`, `rectAdvObjective`, `ProtocolCommBound` | Key engine of `thm_construct_rect_dist`. | `FAITHFUL` |
| Theorem `thm:subadditivity` (`subadd.tex:4-10`) | `thm_subadditivity`, `thm_subadditivity_literal_false` | Source: $f(x_1 y_1), g(x_2 y_2)$, independent inputs $\mu_1 \times \mu_2$, $\gamma \in [1/3, 2/3]$, $I \ge 1$. Lean adds tacit $r \ge 1$, $0 \le M_{\mathrm{val}}$. | Case-1 repair: additive error uses $3 I \log_2 \max(1, M_{\mathrm{val}}/I) + 754 I$ (see Formalization Notes #1). | `IsProtocolDist`, `prodInputDist`, `SplitM1`, `SplitM2`, `marginalInfo` | Literal unfloored form disproved in `Counterexamples.lean`; exact preservation of $M_j$ for $j > 1$. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Claim `claim:largeadv` (`subadd.tex:195-198`) | Proved inline inside `thm_subadditivity` (`Subadditivity.lean`) and `subadd_reduce_coord` (`SubaddReduce.lean`) | Source: partition $(U, L)$ of high/low conditional-advantage transcripts in Step 2. | Exact match: extracts subsets $U' \subseteq U, L' \subseteq L$ depending only on the respective halves while preserving advantage. | `condAdvGivenW`, `splitAdvObjective`, `adv_preserving_split` | Directly drives the coordinate splitting step of `thm_subadditivity`. | `FAITHFUL` |
| Lemma `lem:trimming-1` (`trimming.tex:4-7`) | `trimming_lemma` | Source: $0 < \kappa < 1$, distributions $a, b$. Exact match in Lean. | Exact match: rectangular set $R$ with $a(R) \ge 1 - \kappa$ and pointwise ratio control. | `IsRectangularSet`, `PMF` | Proved directly via greedy row/column pruning. | `FAITHFUL` |
| Lemma `lem:adv-preserving` (`argmax.tex:4-10`) | `adv_preserving` | Source: distribution $v$, Boolean $h$, rectangular maximizer $R$ of `rectAdvObjective`. Exact match in Lean. | Exact match: every rectangular $T \subseteq R$ satisfies conditional-advantage lower bound in terms of $v(T\mid R)^\delta$. | `IsRectangularSet`, `rectAdvObjective`, `expectedCondAdv` | Exact `δ`-exponent inequality. | `FAITHFUL` |
| Lemma `lem:advantage-preserving-1` (`argmax.tex:79-87`) | `adv_preserving_split` | Source: rectangular $q$ on product inputs, $f, g$, maximizer of `splitAdvObjective`. Exact match in Lean. | Exact match: two-coordinate advantage-preserving lower bound for rectangular subsets. | `IsRectangularDist`, `splitAdvObjective`, `condAdvGivenW` | Exact exponent and splitting inequality used in `Subadditivity.lean`. | `FAITHFUL` |
| Proposition `eq:S-ub-lb` (`consequences.tex:15-20`) | `prop_S_ub_lb` | Source: $(x, y, m) \in S_K$ with factorization $q / p = g_1 g_2$. Exact match in Lean. | Exact match: $-3(M + K I)/I - 1 \le \log_2(q(xym)/p(xym)) \le 3(M + K I)/I$. | `setS`, `exists_g1_g2_factorization` | Exact floor/ceiling rounding bounds. | `FAITHFUL` |
| Claim `claim:q(S)-lb` (`consequences.tex:32-34`) | `claim_q_S_lb` | Source: $K \ge 3$, rectangular $q$ with `marginalInfoDist I q p f ≤ M`. Exact match in Lean. | Exact match: $q(S_K^c), q(R_K^c \mid S_K) \le 5 \cdot 2^{-(M + K I)/I}$. | `setS`, `setR`, `marginalInfoDist` | Exact constant `5`. | `FAITHFUL` |
| Claim `claim:mext-bounds` (`consequences.tex:89-96`) | `claim_mext_bounds` | Source: $K \ge 2$, rectangular $q$ with `extMarginalInfoDist I q p f ≤ M`. Exact match in Lean. | Exact match: $q(S_K^c), q((R^{\mathsf{ext}}_K)^c \mid S_K) \le 4 \cdot 2^{-(M + K I)/I}$. | `setS`, `setRExt`, `extMarginalInfoDist` | Exact constant `4`. | `FAITHFUL` |
| Claim `claim:R-dense-in-S` (`consequences.tex:153-160`) | `claim_R_dense_in_S` | Source: $K \ge 3$, $r$-round protocol $p$, $q$ with `marginalInfoDist I q p f ≤ M`. Exact match in Lean. | Exact match: $q(T_K^c \mid S_K) \le 4 r \cdot 2^{-(M + K I)/I}$ for round-wise KL set $T_K$. | `setS`, `setTRounds`, `marginalInfoDist` | Used directly in `SimBoundedRoundProb.lean`. | `FAITHFUL` |
| Claim `claim:R-bound-for-Braverman` (`consequences.tex:237-243`) | `claim_R_bound_for_Braverman` | Source: $K \ge 1$, $q$ with `marginalInfoDist I q p f ≤ M`. Exact match in Lean. | Exact match: $q(R_b^c \mid S_K) \le 4 \cdot 2^{-(M + K I)/I}$. | `setS`, `setTBraverman`, `marginalInfoDist` | Used directly in `SimBraverman.lean`. | `FAITHFUL` |
| Lemma `eqn:pinskerbound-1`, `eqn:expectadbound` (`consequences.tex:279-284`) | `lemma_pinsker_l1_bound`, `expect_adv_ge_of_marginalInfoDist` | Source: $I \ge 1$, $q$ with `marginalInfoDist I q p f ≤ M`. Exact match in Lean. | Exact match: $\mathbb{E}_q[\sum_{i \ge 2} \Vert p(m_i\mid x m_{<i}) - p(m_i\mid y m_{<i})\Vert_1] \le \sqrt{2 \ln 2 \cdot C M}$ and advantage lower bound $2^{-\delta M / (12 I)}$. | `marginalInfoDist`, `pinsker_l1_bits`, `condAdv` | Exact Pinsker/Cauchy–Schwarz constant and advantage exponent. | `FAITHFUL` |
| Lemma `eq:mext-log-ratio-bound`, `eq:mext-adbound` (`consequences.tex:322-328`) | `lemma_mext_log_ratio_adv` | Source: $I \ge 1$, $q$ with `extMarginalInfoDist I q p f ≤ M`. Exact match in Lean. | Exact match: $\mathbb{E}_q[\log_2(q(xy\mid m)/p(xy\mid m))] \le M$ and $\mathbb{E}_q[\lvert\mathbb{E}_{q(xy\mid m)}[(-1)^f]\rvert] \ge 2^{-\delta M / (12 I)}$. | `extMarginalInfoDist`, `condXYGivenM`, `condAdv` | Used directly in `SimExternal.lean`. | `FAITHFUL` |
| Definition $\beta$-smooth (`sim-analysis-2.tex:218-220`) | `IsBetaSmooth` | Source: protocol $p$ with $m_2, \dots, m_C \in \{0, 1\}$, $\beta > 0$. Exact match in Lean. | Exact match: every round $i \ge 2$ satisfies $p(m_i\mid x m_{<i}) / p(m_i\mid m_{<i}) \in [1-\beta, 1+\beta]$ (and similarly for $y$). | `IsProtocolDist`, `condMsgGivenX`, `condMsgGivenY`, `condMsgGivenPrefix` | Exact multiplicative smoothness condition. | `FAITHFUL` |
| Theorem `thm:smoothing` (`sim-analysis-2.tex:224-226`) | `thm_smoothing`, `thm_smoothing_add_I` | Source: $C \ge 2$, $m_2, \dots, m_C \in \{0, 1\}$, $0 < \beta \le 1/4$, $I \ge 1$. Exact match in Lean. | Exact match: $\beta$-smooth protocol $p'$ of length $1 + (C - 1)(4 K + 1)$ with $K = \lceil \ln(8 C)/(4\beta^2) \rceil + 1$ and $\mathsf{M}^{\mathsf{ext}}_I(p', f) \le \mathsf{M}^{\mathsf{ext}}_I(p, f) + I$. | `IsBetaSmooth`, `extMarginalInfo`, `biasedBlockWeight` | Exact block-majority smoothing construction. | `FAITHFUL` |
| Lemma `divconcentrate` (`sim-analysis-2.tex:338-341`) | `lemma_divconcentrate` | Source: $\beta$-smooth $p$, frontier $r(xym)$ with $d_{r(xym)}(xym) \le D$. Exact match in Lean. | Exact match: $\Pr_p[\text{log-ratio deviation} > \dots] \le 4 \exp(-\dots)$ via Azuma–Hoeffding martingale concentration. | `IsBetaSmooth`, `IsFrontier`, `divCost`, `badFrontier` | Complete self-contained martingale proof (`DivConcentrateCond.lean`, `DivConcentrate.lean`). | `FAITHFUL` |
