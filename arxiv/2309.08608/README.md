# On Egorov's Theorem for Infinite Measure (`arXiv:2309.08608`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Semyon Litvinov's *On Egorov's Theorem for Infinite Measure* (`arXiv:2309.08608`, August 18, 2023).

## Formalization Notes

The notes below record statement discrepancies encountered when formalizing Semyon Litvinov, *On Egorov's Theorem for Infinite Measure* (`main.tex`, `arXiv:2309.08608`, dated August 18, 2023).

### 1. $L^\infty$ Norm Decomposition on Unions (Section 2, `main.tex` line 128)

- **Source text**: In Section 2 (`G_m = E_m ∪ (Ω \ F_m)`), `main.tex` line 128 writes
  $$\|(f_{n'} - f_{n''})\chi_{G_m}\|_\infty = \|(f_{n'} - f_{n''})\chi_{E_m}\|_\infty + \|(f_{n'} - f_{n''})\chi_{\Omega \setminus F_m}\|_\infty.$$
- **Note**: For sets $A, B \subseteq \Omega$, the essential supremum norm of a function on $A \cup B$ is the maximum $\max\{\|h \chi_A\|_\infty, \|h \chi_B\|_\infty\}$, not the sum $\|h \chi_A\|_\infty + \|h \chi_B\|_\infty$ (equality with the sum fails whenever both terms are strictly positive).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2309_08608.erratumSeq_union_norm_ne_add` in `Papers/arxiv_2309_08608/InfiniteEgorov.lean` exhibits a measurable sequence `erratumSeq` on `(PosReal, posLebesgue)` satisfying all hypotheses of Theorem 1.2 (`measurable_erratumSeq`, `tendstoAE_erratumSeq_zero`, `hasTailFiniteExceedance_erratumSeq_zero`) for which the sum equality fails for $E = (0, 1]$ and $\Omega \setminus E = (1, \infty)$ at indices $(n', n'') = (2, 3)$ (LHS is $1/2$, RHS is $1/2 + 1/2 = 1$).
  - Amended statements: `Papers.arxiv_2309_08608.eLpNormEssSup_union_eq_max` proves the exact maximum identity, and `Papers.arxiv_2309_08608.eLpNormEssSup_union_le_add` proves the upper bound $\le$ needed for the remainder of the Section 2 proof.

### 2. $\mathcal{L}^\infty(\Omega)$ Membership of Initial Terms in $\{f_n \chi_{E_m}\}$ and $\{f_n \chi_G\}$ (Section 2, `main.tex` lines 120, 139–141)

- **Source text**: Under the standing hypotheses of Theorem 1.2 ($\{f_n\} \subseteq \mathcal{L}^0(\Omega)$ and Equation `(1)`) together with the Section 2 reduction $f = 0$ a.e. (`main.tex` lines 108, 112), `main.tex` line 120 writes *"As the sequence $\{f_n \chi_{E_m}\}$ is Cauchy in $\mathcal{L}^\infty(\Omega)$ for each $m$"*, and lines 137–141 conclude from
  $$\|(f_{n'} - f_{n''})\chi_G\|_\infty \le \frac{3}{m} \quad \forall n', n'' \ge n(m)$$
  that *"the sequence $\{f_n \chi_G\}$ is also Cauchy in $\mathcal{L}^\infty(\Omega)$"* and hence *"there exists $f \in \mathcal{L}^\infty(\Omega)$ such that $\|f_n \chi_G - f\|_\infty \to 0$"*.
- **Note**: Even under the hypotheses of Theorem 1.2 and the Section 2 reduction $f = 0$ a.e., only the tail terms $f_n \chi_{E_m}$ ($n \ge n_2(m)$) and $f_n \chi_G$ ($n \ge n(1)$, equivalently `n ≥ Nseq 0` in 0-based indexing) are guaranteed to lie in $\mathcal{L}^\infty(\Omega)$, because $\|(f_n - f_{n_{\mathrm{ref}}})\chi_G\|_\infty \le 3$ and $f_{n_{\mathrm{ref}}}\chi_{E_1} \in \mathcal{L}^\infty(\Omega)$. The finitely many initial terms ($n < n_2(m)$ or $n < n(1)$) need not belong to $\mathcal{L}^\infty(\Omega)$, so the full sequences $\{f_n \chi_{E_m}\}_n$ and $\{f_n \chi_G\}_n$ need not lie in $\mathcal{L}^\infty(\Omega)$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2309_08608.decayingDiffSeq` and `Papers.arxiv_2309_08608.not_memLp_decayingDiffSeq_zero_indicator` in `Papers/arxiv_2309_08608/InfiniteEgorov.lean` satisfy every hypothesis of Theorem 1.2 and the Section 2 reduction $f = 0$ a.e. (`measurable_decayingDiffSeq`, `tendstoAE_decayingDiffSeq_zero`, `hasTailFiniteExceedance_decayingDiffSeq_zero`), yet for any set $G \subseteq (0, \infty)$ with $\mu(\Omega \setminus G) < \infty$, the initial term `decayingDiffSeq 0 * χ_G` does not belong to $L^\infty(\mu)$.
  - Repaired proof: `exists_good_set_of_zero` and `egorov_infinite_measure_zero` obtain $n_2(m)$ directly from `‖f n · χ_{E_m}‖_∞ → 0` (avoiding $\mathcal{L}^\infty$ membership of initial terms $n < n_2(m)$) and apply completeness of $L^\infty(\mu)$ (`cauchySeq_tendsto_of_complete`) to the shifted tail sequence $k \mapsto f(N_0 + k)\chi_G \in L^\infty(\mu)$ (where $N_0 = \max\{n_1(0), n_2(0)\}$), yielding $f_{\mathrm{lim}} \in L^\infty(\mu)$ with $\|(f_n - f_{\mathrm{lim}})\chi_G\|_\infty \to 0$ as $n \to \infty$.

### 3. Notation Note (Section 2, `main.tex` line 114)

- **Source text**: Line 114 defines $F_m = \{\sup_{n \ge n_m} |f_n| \ge 1/m\}$ after introducing $n_1(m)$ in line 112.
- **Note**: In context, $n_m$ denotes $n_1(m)$ from line 112; the Lean formalization (`exists_good_set_of_zero`) uses `n1 m` consistently.

## Source & Attribution

- **Title**: *On Egorov's Theorem for Infinite Measure*
- **Author(s)**: Semyon Litvinov
- **Copyright**: Copyright © 2023 Semyon Litvinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08608 (`arXiv:2309.08608v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, and examples of the preprint (`main.tex`, `arXiv:2309.08608`, dated August 18, 2023), unconditionally under standard Lean axioms:

- **Definition 1.1 (`(A.E.)` and `(A.U.)`)**: Formalized as `TendstoAE` and `TendstoAlmostUniform`, together with equivalences to Mathlib's `∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))`, `MeasureTheory.TendstoUniformlyOn`, and `MeasureTheory.lpNorm` convergence in $\mathcal{L}^\infty(\mu)$.
- **Theorem 1.1**: Classical finite-measure Egorov theorem (`egorov_finite_measure`).
- **Section 1 Counterexamples**: Positive half-line `(PosReal, posLebesgue)` with infinite measure (`posLebesgue_univ`) and sequences `seqIoc` ($\chi_{(n, n+1]}$) and `seqIci` ($\chi_{[n,\infty)}$) converging a.e. to `0` (`tendstoAE_seqIoc_zero`, `tendstoAE_seqIci_zero`) while failing to converge a.u. (`not_tendstoAlmostUniform_seqIoc_zero`, `not_tendstoAlmostUniform_seqIci_zero`).
- **Theorem 1.2 (, Equation )**: Litvinov's infinite-measure characterization of almost uniform convergence (`egorov_infinite_measure`: `TendstoAlmostUniform μ f g ↔ HasTailFiniteExceedance μ f g`), proved via Litvinov's Section 2 argument combining finite-measure Egorov on tail exceedance sets with completeness of $L^\infty(\mu)$. The Lean theorem generalizes the statement by omitting the unused infinite-measure hypothesis `μ Set.univ = ⊤`, and a non-vacuity witness (`egorov_infinite_measure_witness`) confirms joint satisfiability on `(PosReal, posLebesgue)` with an unbounded initial term `decayingSeq 0`.

Two minor proof-step discrepancies in Section 2 of the preprint (an equality instead of a maximum/inequality for $L^\infty$ norms on unions, and $L^\infty$ membership of initial terms before passing to a tail index) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Top-level umbrella | `Papers.arxiv_2309_08608` | Re-exports `Basic` and `InfiniteEgorov` |
| Section 1 (Definition 1.1, Theorem 1.1, counterexamples) | `Papers.arxiv_2309_08608.Basic` | `TendstoAE`, `TendstoAlmostUniform`, `HasTailFiniteExceedance`, `egorov_finite_measure`, `PosReal`, `posLebesgue`, `seqIoc`, `seqIci`, `not_tendstoAlmostUniform_seqIoc_zero`, `not_tendstoAlmostUniform_seqIci_zero` |
| Section 2 & Theorem 1.2 | `Papers.arxiv_2309_08608.InfiniteEgorov` | `hasTailFiniteExceedance_of_tendstoAlmostUniform`, `egorov_infinite_measure_zero`, `egorov_infinite_measure`, `decayingSeq`, `egorov_infinite_measure_witness`, `eLpNormEssSup_union_eq_max`, `erratumSeq_union_norm_ne_add`, `not_memLp_decayingDiffSeq_zero_indicator` |
