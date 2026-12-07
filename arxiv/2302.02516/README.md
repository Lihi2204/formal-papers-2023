# Improved Bounds for Cross-Sperner Systems (`arXiv:2302.02516`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Natalie Behague, Akina Kuperus, Natasha Morrison, and Ashna Wright,
*"Improved Bounds for Cross-Sperner Systems"* (*The Electronic Journal of Combinatorics*,
DOI `https://doi.org/10.37236/11860`, 2024; source file `sperner20230201.tex`, `arXiv:2302.02516`).

## Formalization Notes

The notes below record three intermediate or boundary discrepancies identified in the compiled LaTeX
source `sperner20230201.tex` (`arXiv:2302.02516`), together with
formal Lean 4 counterexamples and amended statements proved under standard Lean axioms.

### 1. Intermediate AM–GM Inequality in Case 1 of Theorem `thm:sumpair` (odd `n`)

- **Source location**: Section 2, proof of Theorem , Case 1
  (`sperner20230201.tex`, line 266).
- **Statement in source**: The proof deduces from $|\mathcal{U}_{\mathcal{F}}||\mathcal{D}_{\mathcal{F}}| = 2^n$ via AM–GM that
  $$|\mathcal{U}_{\mathcal{F}}| + |\mathcal{D}_{\mathcal{F}}| \ge 2^{n/2 + 1} \ge 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil}.$$
- **Note**: For every odd $n = 2k + 1$,
  $2^{n/2 + 1} = 2\sqrt{2} \cdot 2^k < 3 \cdot 2^k = 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil}$,
  so the second inequality fails for all odd $n \in \mathbb{N}$. Case 1 of Theorem
   itself remains valid because $|F| \in \mathbb{N}$ is an integer, and the
  discrete sum $2^{n - |F|} + 2^{|F|}$ is minimized over integers $0 \le r \le n$ at
  $r = \lfloor n/2 \rfloor$, giving $2^{n - r} + 2^r \ge 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil}$ directly.
- **Lean counterexample**: `Papers.arxiv_2302_02516.erratum_sumpair_case1_odd_counterexample`
  in `Papers/arxiv_2302_02516/PairBounds.lean`.
- **Amended statements**: `Papers.arxiv_2302_02516.two_pow_half_le_two_pow_sub_add` and
  `Papers.arxiv_2302_02516.IsCrossSpernerPair.card_add_card_le` in
  `Papers/arxiv_2302_02516/PairBounds.lean`.

### 2. Auxiliary Inequality in Case 2 of Theorem `thm:sumpair` (`n = 2`)

- **Source location**: Section 2, proof of Theorem , Case 2
  (`sperner20230201.tex`, lines 281–284).
- **Statement in source**: The proof states that for all $n \ge 2$,
  $$2^{(n + 3)/2} - 4 \ge 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil} - 2.$$
- **Note**: At $n = 2$, the left-hand side is $2^{5/2} - 4 = 4\sqrt{2} - 4 \approx 1.65685$,
  whereas the right-hand side is $2^1 + 2^1 - 2 = 2$, so $2^{(2+3)/2} - 4 < 2^{\lfloor 2/2 \rfloor} + 2^{\lceil 2/2 \rceil} - 2$.
  The main theorem  itself remains valid for $n = 2$ because Case 2
  assumes $2 \le m \le 2^{n - 2}$, which forces $n \ge 3$ (when $n = 2$, any cross-Sperner pair
  has $m = |\mathcal{F}| = 1$ and is handled by Case 1). For all $n \ge 3$, the auxiliary
  inequality holds.
- **Lean counterexample**: `Papers.arxiv_2302_02516.erratum_sumpair_aux_n_two_counterexample`
  in `Papers/arxiv_2302_02516/PairBounds.lean`.
- **Amended statements**: `Papers.arxiv_2302_02516.rpow_add_three_div_two_sub_four_ge`
  (requiring $3 \le n$) and `Papers.arxiv_2302_02516.IsCrossSpernerPair.card_add_card_le`
  (valid for all $n \in \mathbb{N}$), in `Papers/arxiv_2302_02516/PairBounds.lean`.

### 3. Power-of-Two Corollary after Lemma `lem:sumlower` (`n = 1, k = 2, a = 1`)

- **Source location**: Section 4.1, Corollary following Lemma 
  (`sperner20230201.tex`, lines 538–543).
- **Statement in source**: Let $n, k \in \mathbb{N}$ and suppose $k = 2^a$ where $a$ has the
  same parity as $n$ and $n \ge 2(k - 1) - a$. Then
  $$\sigma(n, k) \ge 2^n - 2\sqrt{2^n k}\left(1 - \frac{1}{2^k}\right) + 2(k - 1).$$
- **Note**: At $(n, k, a) = (1, 2, 1)$, all stated hypotheses are satisfied ($k = 2^1 = 2$,
  $1 \equiv 1 \pmod 2$, and $1 \ge 2(2 - 1) - 1 = 1$). However, $\mathcal{P}([1]) = \{\emptyset, \{1\}\}$
  contains no cross-Sperner pair at all (as $\emptyset \subseteq \{1\}$), whereas the stated
  right-hand side is strictly positive, equal to $2^1 - 2\sqrt{2 \cdot 2}(1 - 1/4) + 2(1) = 1 > 0$.
  In the proof, setting $\ell = (n - a)/2 = 0$ produces the single-set antichain
  $\mathcal{A} = \{\{1\}\}$ with comparability number $c(\mathcal{A}) = 2 = 2^1$, leaving
  $\mathcal{F}_2 = \emptyset$ and violating the nonemptiness requirement on $\mathcal{F}_2$. Adding
  $n \ge 2$ excludes only this $(n, k, a) = (1, 2, 1)$ case.
- **Lean counterexample**: `Papers.arxiv_2302_02516.erratum_sumlower_cor_n_one_counterexample`
  in `Papers/arxiv_2302_02516/SumLower.lean` (proving both non-existence of any cross-Sperner pair
  in $\mathcal{P}(\mathrm{Fin}\ 1)$ and positivity of the right-hand side, as well as
  $\sigma(1, 2) < 1$).
- **Amended statements**: `Papers.arxiv_2302_02516.maxCrossSpernerSum_ge_of_pow_two` and
  `Papers.arxiv_2302_02516.maxCrossSpernerSum_ge_of_pow_two_clean` (with hypothesis
  `hn2 : 2 ≤ n`), in `Papers/arxiv_2302_02516/SumLower.lean`.

## Source & Attribution

- **Title**: *Improved Bounds for Cross-Sperner Systems*
- **Author(s)**: Natalie Behague, Akina Kuperus, Natasha Morrison, Ashna Wright
- **Copyright**: Copyright © 2024 Natalie Behague, Akina Kuperus, Natasha Morrison, Ashna Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.02516 (`arXiv:2302.02516v1`); DOI: https://doi.org/10.37236/11860; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formal mathematical definitions, intermediate lemmas, main theorems
  (Theorems `thm:compnum`, `thm:sumpair`, `thm:prodl`, `thm:produ`, and `thm:cleansum`),
  the explicit and asymptotic disproof of the Gerbner–Lemons–Palmer–Patkós–Szécsi (GLPP)
  conjecture (Section 1, lines 120–134), remarks, and explicit constructions in Sections 1–4 of
  `sperner20230201.tex` are formalized on `Finset (Finset α)` and `Fin k → Finset (Finset (Fin n))`
  with zero `sorry`s. Section 5 (`sec:conc`) contains only closing discussion, an open conjecture
  on the asymptotic constant of $\pi(n, k)$ (not assumed by any theorem), and numerical remarks
  referencing external work.
- **Boundary refinements**: Three intermediate or boundary inequalities in `sperner20230201.tex`
  fail as stated (the Case 1 AM–GM step for odd $n$ and the Case 2 auxiliary inequality at $n = 2$
  in Theorem `thm:sumpair`, and the power-of-two corollary at $(n, k, a) = (1, 2, 1)$ after Lemma
  `lem:sumlower`). All three are documented with explicit Lean counterexamples and repaired
  statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1 & 2 (definitions); Sec. 3.2 (`lem:combine`) | `Papers/arxiv_2302_02516/Defs.lean` | `IsCrossSperner`, `IsCrossSpernerPair`, `maxCrossSpernerProd`, `maxCrossSpernerSum`, `upsetClosure`, `downsetClosure`, `posetConvexHull`, `compSet`, `compNum`, `minCompNum`, `IsCrossSperner.union_split` |
| Sec. 2 (`ClosedUnderContainment`, `harriskleitman`, `thm:compnum`) | `Papers/arxiv_2302_02516/Comparability.lean` | `compNum_convexHull`, `harris_kleitman_upset_downset`, `compNum_ge`, `minCompNum_ge`, `IsCrossSpernerPair.card_add_compNum_le`, `compNum_singleton` |
| Sec. 1 (`eq:sumsqrt`, `eq:prod`, `eq:sumpair`); Sec. 2 (`thm:sumpair`) | `Papers/arxiv_2302_02516/PairBounds.lean` | `IsCrossSpernerPair.sqrt_card_add_sqrt_card_le`, `IsCrossSpernerPair.card_mul_card_le`, `IsCrossSpernerPair.card_add_card_le`, `prodPairWitnessLeft/Right`, `sumPairWitnessLeft/Right`, `two_pow_half_le_two_pow_sub_add`, `rpow_add_three_div_two_sub_four_ge`, `erratum_sumpair_case1_odd_counterexample`, `erratum_sumpair_aux_n_two_counterexample` |
| Sec. 1 & 3.1 (`thm:prodl`, `lem:prodlower`, `ex:const`) | `Papers/arxiv_2302_02516/ProductLower.lean` | `maxCrossSpernerProd_ge_of_gt_mul_logb`, `maxCrossSpernerProd_ge_of_pow_two`, `maxCrossSpernerProd_ge_exp_eventually`, `crossSpernerExample63` |
| Abstract & Sec. 1 (lines 120–134, GLPP conjecture & disproof) | `Papers/arxiv_2302_02516/ConjectureDisproof.lean` | `glppEllStar`, `maxCrossSpernerProd_ge_of_antichain`, `maxCrossSpernerProd_ge_glpp_lower`, `choose_half_le_two_pow_div_sqrt`, `GLPPConjecture`, `glpp_counterexample_four_eight`, `not_glppConjecture`, `maxCrossSpernerProd_exponentially_gt_glpp` |
| Sec. 1 (line 119); Sec. 3.2 (`thm:produ`, remarks) | `Papers/arxiv_2302_02516/ProductUpper.lean` | `maxCrossSpernerProd_le_two_pow`, `maxCrossSpernerProd_le_pow_div`, `IsCrossSperner.prod_card_le_half_pow`, `maxCrossSpernerProd_le_half_pow`, `maxCrossSpernerProd_le_even`, `maxCrossSpernerProd_lt_odd` |
| Sec. 4.1 (`lem:antichain`) | `Papers/arxiv_2302_02516/AntichainComp.lean` | `tailBlock`, `starAntichainMember`, `starAntichain`, `compNum_starAntichain` |
| Sec. 1 (lines 171–172); Sec. 4.1 (`lem:sumlower`, corollary) | `Papers/arxiv_2302_02516/SumLower.lean` | `maxCrossSpernerSum_ge_of_ge_sub_logb`, `maxCrossSpernerSum_ge_of_pow_two`, `maxCrossSpernerSum_ge_of_pow_two_clean`, `erratum_sumlower_cor_n_one_counterexample` |
| Sec. 1 & 4.2 (`lem:sumupper`, `thm:cleansum`) | `Papers/arxiv_2302_02516/SumUpper.lean` | `maxCrossSpernerSum_le_sub_sqrt`, `maxCrossSpernerSum_bounds` |
| Umbrella export | `Papers/arxiv_2302_02516.lean` | Re-exports all nine submodules under `Papers.arxiv_2302_02516` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2302_02516'
```
