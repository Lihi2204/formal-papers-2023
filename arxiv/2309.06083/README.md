# On the weighted trigonometric Bojanov-Chebyshev extremal problem (`arXiv:2309.06083v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies between literal compiled statements or proof steps in Béla Nagy and Szilárd Gy. Révész, *"On the weighted trigonometric Bojanov-Chebyshev extremal problem"* (`arXiv:2309.06083v1`, `main.tex`) and the corresponding Lean formalizations were identified and resolved with compiling counterexamples in [Errata.lean](Papers/arxiv_2309_06083/Errata.lean).

---

### 1. Proposition `prop:mjstarcont` (all parts (a)–(c)): diagonal discontinuity for $n \ge 2$

- **Source location**: `main.tex`, lines 809–832 (`arXiv:2309.06083v1`).
- **Note**: Proposition `prop:mjstarcont` asserts that every arc maximum $m_k^*$ is extended continuous (under singularity of $K_j$ in part (a), or continuity of $J$ in part (b)) or upper semicontinuous (for upper semicontinuous $J$ in part (c)) on all of $\overline{L}$. For $n \ge 2$, however, at points on the diagonal $\Delta \subset \overline{L}$ where adjacent nodes coincide (for instance $(0, 0) \in \Delta$ when $n = 2$), the arc $I_0^*(\mathbf{y})$ collapses to the singleton $\{0\}$ so $m_0^*((0, 0)) = -\infty$ for the singular kernel $K(t) = \log\lvert\sin(\pi t)\rvert$ and $J \equiv 0$, whereas along $\mathbf{y}_m = (1/(m+3), 0) \in \overline{L} \setminus \Delta$ converging to $(0, 0)$ one has $m_0^*(\mathbf{y}_m) \ge -\log 2$ (using $I_0^*(\mathbf{y}_m) = [1/(m+3), 1]$). Hence $m_0^*$ fails to be upper semicontinuous (and therefore fails to be continuous) at $(0, 0)$ in all three parts (a)–(c). The proof in lines 859–873 assumes $I_k^*(\mathbf{a}) = \mathbb{T}$ when a limit point lies on $\Delta$, which holds only for $n = 1$ or the last arc; non-last degenerate arcs are singletons rather than $\mathbb{T}$.
- **Counterexample**: `Papers.arxiv_2309_06083.prop_mjstarcont_counterexample` in [Errata.lean](Papers/arxiv_2309_06083/Errata.lean) ($n = 2$, $K = \log\lvert\sin(\pi t)\rvert$, $J \equiv 0$).
- **Amended statements**: `torusArcMax_continuousOn_of_singular`, `torusArcMax_continuousOn_of_continuous`, and `torusArcMax_upperSemicontinuousOn` restrict to $\overline{L} \setminus \Delta$ for general $n \ge 1$, alongside full-$\overline{L}$ statements when $n = 1$ (`torusArcMax_continuousOn_of_one_of_*`, `torusArcMax_upperSemicontinuousOn_of_one`) and global continuity of $\underline{m}^*$ on all of $\overline{L}$ (`torusMaxInf_continuousOn_of_singular`) in [ContinuityPerturbation.lean](Papers/arxiv_2309_06083/ContinuityPerturbation.lean).

---

### 2. Lemma `lem:gen-max-perturbation`: strict pointwise inequalities at unmoved singular nodes

- **Source location**: `main.tex`, lines 1091–1096 (`arXiv:2309.06083v1`).
- **Note**: For strictly concave $K$, lines 1091–1096 state that the pointwise inequalities $F(\mathbf{w}', t) \le F(\mathbf{w}, t)$ ($i \in \mathcal{I}$) and $F(\mathbf{w}', t) \ge F(\mathbf{w}, t)$ ($j \in \mathcal{J}$) are strict at every $t$ in the respective arcs where $J(t) \ne -\infty$. When $K$ is singular ($K(0) = -\infty$) and $\ell \in \{1,\dots,n\}$ is an unmoved node ($w'_\ell = w_\ell$, occurring when $\{\ell-1,\ell\} \subset \mathcal{I}$ or $\{\ell-1,\ell\} \subset \mathcal{J}$), the point $t = w_\ell$ belongs to the adjacent arcs and satisfies $F(\mathbf{w}', w_\ell) = F(\mathbf{w}, w_\ell) = -\infty$ even when $J(w_\ell) \ne -\infty$.
- **Counterexample**: `Papers.arxiv_2309_06083.lem_genMaxPerturbation_strict_counterexample` in [Errata.lean](Papers/arxiv_2309_06083/Errata.lean) ($n = 3$, $K = \log\lvert\sin(\pi t)\rvert$, $\nu = (1, 1, 1)$, $J \equiv 0$, $\mathbf{w} = (0, 1/3, 2/3)$, $\mathcal{I} = \{0\}$, $\mathcal{J} = \{1, 2\}$, unmoved node $t = w_2 = 2/3$).
- **Formalized statement**: `gen_max_perturbation_torus` in [ContinuityPerturbation.lean](Papers/arxiv_2309_06083/ContinuityPerturbation.lean) guards the strict pointwise inequalities on the larger side by $f(\mathbf{w}, t) \ne -\infty$ and $F(\mathbf{w}, t) \ne -\infty$ (respectively $f(\mathbf{w}', t) \ne -\infty$ and $F(\mathbf{w}', t) \ne -\infty$), which preserves all downstream strict arc-maximum inequalities `m_k^*(w') < m_k^*(w)` / `m_k^*(w) < m_k^*(w')` when `m_k^*(w) ≠ -∞`.

---

### 3. Theorem `thm:partial-homeo`: omitted singularity hypothesis $K_j(0) = -\infty$

- **Source location**: `main.tex`, lines 2042–2056 (`arXiv:2309.06083v1`).
- **Note**: The statement of Theorem `thm:partial-homeo` asks only that $K_0, \dots, K_n$ be strictly concave $1$-periodic kernel functions, omitting the singularity hypothesis $K_j(0) = -\infty$ (`IsSingularKernel`), whereas the proof (lines 2061, 2064, 2079) relies directly on singularity both to ensure $\lim_{t \to a} J^*(t) = -\infty$ and to force admissible tuples out of the boundary $\overline{L} \setminus L$. Without singularity, bounded kernels such as $K(t) = \mathrm{fract}(t)(1 - \mathrm{fract}(t))$ yield bounded arc maxima, so the difference mapping cannot surject onto $\mathbb{R}^n$.
- **Counterexample**: `quadKernel` and `Papers.arxiv_2309_06083.thm_partialHomeo_nonsingular_counterexample` in [Errata.lean](Papers/arxiv_2309_06083/Errata.lean) ($n = 1$, $a = 0$, $K_0 = K_1 = \mathrm{quadKernel}$, $J \equiv 0$, giving $\lvert m_1^*(y) - m_0^*(y) \rvert \le 1/2$ for all $y \in Y^*(0)$).
- **Amended statements**: `partialTorusDiffHomeomorph` and `existsUnique_partialTorusEquioscillating` in [PartialHomeo.lean](Papers/arxiv_2309_06083/PartialHomeo.lean) explicitly include `hKs : ∀ j, SumOfTranslates.IsSingularKernel (K j)`.

---

### 4. Section 7 (`ex:counterexample` and Section 7.2): minimax/maximin symbol swap and local monotonicity claim

- **Source locations**: `main.tex`, lines 2130–2131 (`ex:counterexample`) and lines 2408–2410, 2425–2426 (Section 7.2) (`arXiv:2309.06083v1`).
- **Discrepancies**:
  1. **Symbol swap**: Following the paper's definitions in lines 725–729, $M^*(\overline{L}) := \inf_{\overline{L}} \overline{m}^*$ is the minimax value and $m^*(\overline{L}) := \sup_{\overline{L}} \underline{m}^*$ is the maximin value. In `ex:counterexample` (lines 2130–2131) and in Section 7.2 (lines 2425–2426), these symbols are transposed as $m^*(\overline{L}) = -2\log 2$, $M^*(\overline{L}) = -\log 2$ and $\widetilde{m}(\overline{L}) \le -2\log 2$, $\widetilde{M}(\overline{L}) \ge -\log 2$ (whereas lines 2372–2374 and lines 2433–2435 use the unswapped assignments $M(\overline{L}) = \widetilde{M}(\overline{L}) = -2\log 2$ and $m(\overline{L}) = -\log 2 \le \widetilde{m}(\overline{L})$).
  2. **Non-monotonicity on $(-1/12, 1/2]$**: In Section 7.2 (lines 2408–2410), the text asserts that for $\mathbf{y} = (7/12, 11/12)$, the pure sum of translates $f(\mathbf{y}, t)$ is strictly monotone increasing on $(-1/12, 1/2]$. Explicitly, on $[0, 1/2]$, $f(\mathbf{y}, t) = -2\log 2 + \log(1 + 2\sin(2\pi t))$, which peaks at $t = 1/4$ with $f(\mathbf{y}, 1/4) = -2\log 2 + \log 3 > -2\log 2 = f(\mathbf{y}, 1/2)$.
- **Counterexample**: `Papers.arxiv_2309_06083.exCounterexample_and_section7_2_errata` in [Errata.lean](Papers/arxiv_2309_06083/Errata.lean).
- **Amended formalization**: `exCounterexample_torusMinimax`, `exCounterexample_torusMaximin`, `contExField_torusMinimax`, and `contExField_minimax_lt_maximin` in [Counterexamples.lean](Papers/arxiv_2309_06083/Counterexamples.lean) prove the sharp values $M^*(\overline{L}) = -2\log 2 < -\log 2 = m^*(\overline{L})$ and $\widetilde{M}^*(\overline{L}) = -2\log 2 < -\log 2 \le \widetilde{m}^*(\overline{L})$, bounding $\widetilde{F}(\mathbf{y}_{\min}, t)$ on $(1, 3/2)$ directly via $\log(1 + 2\sin(2\pi s)) \le 2\sin(2\pi s) \le 4\pi s \le \alpha s$ on $[0, 1/4]$ and symmetry $s \mapsto 1/2 - s$.

## Source & Attribution

- **Title**: *On the weighted trigonometric Bojanov-Chebyshev extremal problem*
- **Author(s)**: Béla Nagy, Szilárd Gy. Révész
- **Copyright**: Copyright © 2023 Béla Nagy, Szilárd Gy. Révész (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06083 (`arXiv:2309.06083v1`, formalized version `arXiv:2309.06083v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, lemma, theorem, corollary, and counterexample in Sections 1–7 of `arXiv:2309.06083v1` is formalized in Lean 4 (`Papers.arxiv_2309_06083`) with zero `sorry`s and depends strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three statements (`prop:mjstarcont`, the strict pointwise claim in `lem:gen-max-perturbation`, and `thm:partial-homeo`) and two calculations in Section 7 require minor hypotheses or corrections relative to the literal text of `arXiv:2309.06083v1`. All amended statements are formalized faithfully in the corresponding modules, and compiling Lean counterexamples to the unamended statements are recorded in [Errata.lean](Papers/arxiv_2309_06083/Errata.lean) and explained in `## Formalization Notes`.

## Mathematical Architecture & Canonical Carriers

Rather than duplicating standard structures locally, all definitions and results are stated on shared canonical carriers:

- **Torus and extended reals**: `UnitAddCircle` ($\mathbb{T} = \mathbb{R}/\mathbb{Z}$) and `EReal` ($\mathbb{R} \cup \{\pm\infty\}$).
- **Trigonometric polynomials**: `AddCircle.realTrigPolySubspace` (`PaperLib/Analysis/Approximation/HaarSubspace.lean`).
- **Fenton's sum of translates framework** (`PaperLib/Analysis/SumOfTranslates/`):
  - `Defs.lean`: kernels (`IsKernelFun`, `IsPeriodicKernel`, `IsSingularKernel`, `IsStrictConcaveKernel`, `HasPeriodizedMonotonicity`), external fields (`IsFieldFunOnIcc`, `IsPeriodicFieldFun`), simplices (`closedIntervalSimplex`, `intervalSimplex`, `liftedCyclicSimplex`, `openLiftedCyclicSimplex`, `closedTorusSimplex`, `openTorusSimplex`, `torusDiag`), sums of translates, interval/arc maxima, minimax/maximin values, equioscillation, difference maps, and `logSinKernel`.
  - `Continuity.lean`: upper semicontinuity and continuity of `intervalMax`, `intervalMaxSup`, and `intervalMaxInf`.
  - `DifferenceMap.lean`: monotonicity and M-matrix / derivative bounds for `intervalDiffMap`.
  - `Lipschitz.lean`: local Lipschitz regularity of `intervalDiffMap` and finite-net truncated-branch bounds.
  - `AntiLipschitz.lean`: local anti-Lipschitz lower bounds on `intervalDiffMap` under $(PM_0)$.
  - `Comparison.lean`: widening/shortening inequalities and strict supremum comparison lemmas.
  - `Perturbation.lean`: multi-node perturbation theorems on `liftedCyclicSimplex` and `closedTorusSimplex`.
  - `TorusContinuity.lean`: continuity and upper semicontinuity of `torusMaxSup`, `liftedArcMax`, `torusArcMax`, and `torusMaxInf`.
  - `Homeomorphism.lean`: the Farkas–Nagy–Révész locally bi-Lipschitz homeomorphism theorem `intervalDiffHomeomorph` and unique equioscillation via invariance of domain.
  - `Extrema.lean`: general torus minimax and maximin equioscillation existence theorems (`exists_torusMinimax_equioscillating`, `exists_torusMaximin_equioscillating`).

## Section-to-Module Map

| Source section (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §1 & §2.1 (Trig polynomials, GTPs, log reduction) | [TrigPoly.lean](Papers/arxiv_2309_06083/TrigPoly.lean) | `realTrigPoly`, `realTrigPoly_conjugatePairFactorization`, `realTrigPoly_rootFactorization`, `genTrigPoly`, `monicGenTrigPoly`, `genTrigPoly_le_re`, `abs_realTrigPoly_isGenTrigPoly`, `weightedSupNorm`, `weightField`, `exp_torusMaxSup_weightField`, `exp_liftedArcMax_weightField` |
| §3 (Continuity & §3 Example) | [ContinuityPerturbation.lean](Papers/arxiv_2309_06083/ContinuityPerturbation.lean) | `intervalMaxSup_continuousOn`, `torusMaxSup_continuous`, `torusArcMax_continuousOn_of_singular`, `torusArcMax_continuousOn_of_continuous`, `torusArcMax_upperSemicontinuousOn`, `torusArcMax_continuousOn_of_one_of_singular`, `torusMaxInf_continuousOn_of_singular`, `discontinuousField_torusArcMax_not_continuous` |
| §4 (Perturbation & comparison lemmas) | [ContinuityPerturbation.lean](Papers/arxiv_2309_06083/ContinuityPerturbation.lean) | `widening_lemma_le`, `widening_lemma_lt`, `shortening_lemma_ge`, `shortening_lemma_gt`, `trivial_comparison_usc`, `trivial_comparison_continuousOn`, `gen_max_perturbation_torus`, `gen_max_perturbation_torus_open` |
| §1 `thm:Bojanov` & §5 (Minimax, maximin, §5.4 Example) | [Bojanov.lean](Papers/arxiv_2309_06083/Bojanov.lean) | `HasCyclicReOrder`, `bojanovMinimax`, `bojanovMinimax_eq_exp_torusMinimax`, `bojanovChebyshev_extremal`, `torusMinimax_strictConcave`, `torusMaximin_strictConcave`, `torusMinimax_general`, `torusMaximin_general`, `nonsingularKernel_counterexample` |
| §6 (Partial & unweighted homeomorphisms) | [PartialHomeo.lean](Papers/arxiv_2309_06083/PartialHomeo.lean) | `intervalDiffHomeomorph_of_periodicMonotone`, `existsUnique_intervalEquioscillating_of_periodicMonotone`, `partialTorusAdmissible`, `partialTorusDiffHomeomorph`, `locally_lipschitz_partialTorusDiffHomeomorph`, `existsUnique_partialTorusEquioscillating`, `tlmsDiffHomeomorph` |
| §7.1–§7.2 (`ex:counterexample`, continuous field) | [Counterexamples.lean](Papers/arxiv_2309_06083/Counterexamples.lean) | `exField`, `sumTranslates_exField_eq_log_cos`, `exCounterexample_torusMaximin`, `exCounterexample_torusMinimax`, `exCounterexample_equioscillating_family`, `contExField`, `contExField_torusMinimax`, `contExField_minimax_lt_maximin` |
| Statement discrepancies in `arXiv:2309.06083v1` | [Errata.lean](Papers/arxiv_2309_06083/Errata.lean) | `prop_mjstarcont_counterexample`, `lem_genMaxPerturbation_strict_counterexample`, `thm_partialHomeo_nonsingular_counterexample`, `exCounterexample_and_section7_2_errata` |
