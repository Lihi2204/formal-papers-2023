# The Communication Complexity of Set Intersection Under Product Distributions

Lean 4 (`v4.36.0`) formalization of *The Communication Complexity of Set Intersection Under Product Distributions* by Rotem Oshman and Tal Roth (LIPIcs ICALP 2023, Vol. 261, Article 95, DOI `10.4230/LIPIcs.ICALP.2023.95`). All definitions, theorems, upper-bound protocols, lower-bound proofs, and compiling counterexamples for two literal statement discrepancies are verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *The Communication Complexity of Set Intersection Under Product Distributions*
- **Author(s)**: Rotem Oshman and Tal Roth
- **Copyright**: Copyright © Rotem Oshman and Tal Roth (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2023-95`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2023.95; LIPIcs ICALP 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two numbered statements in the compiled source (`paper.md`) contain minor literal statement discrepancies relative to the paper's own intended claims and proofs. In each case, we formalize a public compiling counterexample to the literal statement under standard Lean axioms together with the sharp repaired theorem, and use the repaired statement throughout all downstream proofs:

1. **Lemma 9 (`paper.md:156`) — ratio vs. raw-probability conclusion**:
   - *Literal statement*: For $p, q \in (0, 1)$ and $\alpha \in (0, 1/2)$ with $D(q \parallel p) < p \alpha^2 / (4 \ln 2)$, the source writes $q / p \in ((1 - \alpha) p, (1 + \alpha) p)$ instead of $q \in ((1 - \alpha) p, (1 + \alpha) p)$ (equivalently $q / p \in (1 - \alpha, 1 + \alpha)$). When $q = p = 1/2$ and $\alpha = 1/4$, $D(q \parallel p) = 0 < p \alpha^2 / (4 \ln 2)$, yet $q / p = 1 \notin (3/8, 5/8)$.
   - *Counterexample*: `Papers.lipics_icalp_2023_95.lemma9_literal_counterexample` (`InfoTheory.lean`).
   - *Sharp repair*: `Papers.lipics_icalp_2023_95.lemma9_repaired` proves $q \in ((1 - \alpha) p, (1 + \alpha) p)$ and `Papers.lipics_icalp_2023_95.lemma9_repaired_ratio` proves $q / p \in (1 - \alpha, 1 + \alpha)$, which is used directly in the proof of Theorem 3 (`LowerBoundsBranchB.lean`).

2. **Proposition 18 (`paper.md:481`) — missing additive $+ k$ term for large $k$**:
   - *Literal statement*: For constants $\alpha \in (0, 1)$, $\epsilon \in (0, 1]$, $n > (1 / \epsilon)^{2 / \alpha}$, $k \ge 2$, and any product distribution $\mu$ with $s = \mathbb{E}_\mu[\lvert\boldsymbol{S}\rvert] \le n^{1-\alpha}$, the statement omits the additive $+ k$ term present in the paper's own proof at `paper.md:485` ($\tilde{O}(n^{(1 - \alpha/2)(1 - 1/k)} + k)$ for $k > \log n$), stating only $\tilde{O}(n^{(1 - \alpha/2)(1 - 1/k)} (s + 1)^{1/k})$. Fixing $\alpha = 1/2$, $\epsilon = 1/10$, $n = 10001$, and placing i.i.d. $\mathrm{Bern}(1 - 1/k)$ bits on coordinate $0$ (with all other coordinates identically $0$) gives $s = (1 - 1/k)^k \le 1 \le n^{1-\alpha}$ for every $k \ge 10$, yet any deterministic blackboard protocol with per-coordinate error $\le 1/10$ requires expected communication at least $k / 16$, which exceeds any $k$-independent bound $C \cdot n^{(1 - \alpha/2)(1 - 1/k)} (s + 1)^{1/k} (\log_2 n)^2$ for large $k$.
   - *Counterexample*: `Papers.lipics_icalp_2023_95.proposition18_literal_counterexample` (`SmallOverlap.lean`).
   - *Sharp repair*: `Papers.lipics_icalp_2023_95.proposition18_repaired` (`SmallOverlap.lean`) proves the deterministic coordinator protocol with per-coordinate error $\le \epsilon$ and expected communication cost at most $10 \cdot n^{(1 - \alpha/2)(1 - 1/k)} (s + 1)^{1/k} (\log_2 n)^2 + (\text{if } k \le \log_2 n \text{ then } 0 \text{ else } 2 k)$, matching the proof at `paper.md:483–487`.

## Communication Models

- Upper-bound protocols (`CoordinatorProtocol` in `Defs.lean`) communicate raw prefix-free bitstrings over private player-coordinator channels with explicit `IsPrefixFree` proofs and exact bit-length accounting (`totalCost`, `expectedCost`), including empty-message markers (`+ k` per round).
- Lower bounds (`WeakBlackboardProtocol` in `Defs.lean`) operate on deterministic binary shared-blackboard protocol trees in the paper's weak output model (`WeakOutputSpec`), where each leaf assigns a covering family of coordinate sets `sets : Fin k → Finset (Fin n)` and player-local output maps `outputVal j (X j) i`.

## Module Overview & Result Mapping

| Source Item (`paper.md`) | Lean Declaration(s) (`Papers.lipics_icalp_2023_95.*`) | Module |
| :--- | :--- | :--- |
| Section 3 models (`paper.md:75–98`) | `Input`, `intersection`, `ProductDist`, `BlackboardProtocol`, `WeakBlackboardProtocol`, `CoordinatorProtocol`, `RandomizedBlackboardProtocol` | `Defs.lean` |
| **Fact 4** (`paper.md:124`) | `min_le_binaryEntropyBits`, `min_le_entropy_bool` | `InfoTheory.lean` |
| **Lemma 5** (`paper.md:130`) | `lemma5_condMutualInfo_of_indep` | `InfoTheory.lean` |
| **Definition 6** (`paper.md:135`) | `klDivBits`, `binaryKLBits` | `InfoTheory.lean` |
| **Lemma 7** (`paper.md:145`) | `binaryKL_antitone_shift`, `lemma7_binaryKLBits_antitone_shift` | `InfoTheory.lean` |
| Pinsker's inequality (`paper.md:148`) | `pinsker_binaryKLBits` | `InfoTheory.lean` |
| **Fact 8** (`paper.md:152`) | `fact8_mutualInfo_eq_expect_klDivBits` | `InfoTheory.lean` |
| **Lemma 9** (`paper.md:156`) | `lemma9_literal_counterexample`, `lemma9_repaired`, `lemma9_repaired_ratio` | `InfoTheory.lean` |
| **Definition 10** (`paper.md:172`) | `IsApprox`, `IsMarginalApprox` | `BasicProtocol.lean` |
| **Theorem 11** (`paper.md:180`) | `baseProtocol`, `theorem11_baseProtocol` | `BasicProtocol.lean` |
| **Claim 12** (`paper.md:221`) | `claim12_baseProtocolOn_expectedCost` | `BasicProtocol.lean` |
| **Lemma 13** (`paper.md:246`) | `lemma13_idealized_cost_le` | `BasicProtocol.lean` |
| **Lemma 14** (`paper.md:333`) | `lemma14_approxBernoulli` | `BasicProtocol.lean` |
| **Theorem 1** (`paper.md:35`) | `theorem1_learning_intersection` | `BasicProtocol.lean` |
| **Lemma 15** (`paper.md:398`) | `lemma15_entropy_halving` | `EntropyCore.lean` |
| **Corollary 16** (`paper.md:436`) | `corollary16_entropy_final` | `EntropyCore.lean` |
| **Theorem 2** (`paper.md:45`) | `entropyProtocol`, `theorem2_entropy_protocol` | `EntropyProtocol.lean` |
| Section 4.4 large-$k$ protocol (`paper.md:440–468`) | `largeKProtocol`, `section44_singleSample_protocol` | `LargeKProtocol.lean` |
| **Observation 17** (`paper.md:474`) | `observation17_unknown_product_eq_worstCase` | `SmallOverlap.lean` |
| **Proposition 18** (`paper.md:481`) | `proposition18_literal_counterexample`, `proposition18_repaired` | `SmallOverlap.lean` |
| **Theorem 3** (`paper.md:51–55`) | `hardDist`, `theorem3_lower_bound` | `LowerBoundsCore.lean`, `LowerBoundsBranchB.lean`, `LowerBounds.lean` |

## Upstream Reuse

The formalization directly reuses `Mathlib` and `Cslib`/`CslibFrontier` probabilistic and information-theoretic infrastructure, including `Cslib.Probability.PMF` (`coin`, `pi`, `iid`, `entropy`, `conditionalEntropy`, `mutualInfo`, `condMutualInfo`, `conditionalSnd`, `dist`), `CslibFrontier.Probability.BinaryKL`, `CslibFrontier.Probability.Divergence`, `CslibFrontier.Probability.Divergence.Pi`, and `CslibFrontier.Probability.ProductConditioning`.
