# Co-Büchi Barrier Certificates for Discrete-time Dynamical Systems (`arXiv:2311.07695`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Co-Büchi Barrier Certificates for Discrete-time Dynamical Systems* by
Vishnu Murali, Ashutosh Trivedi, and Majid Zamani (`arXiv:2311.07695v1`). All definitions,
theorems, corollaries, lemmas, counterexamples, and case-study certificate verifications live
inside `namespace Papers.arxiv_2311_07695`, build on `Mathlib`, `TauCeti`, and `Cslib`, and
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Co-Buchi Barrier Certificates for Discrete-time Dynamical Systems*
- **Author(s)**: Vishnu Murali, Ashutosh Trivedi, Majid Zamani
- **Copyright**: Copyright © 2023 Vishnu Murali, Ashutosh Trivedi, Majid Zamani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.07695 (`arXiv:2311.07695v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every mathematical definition, theorem, lemma, and corollary in `main.tex` (`arXiv:2311.07695v1`) is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with
verified concrete examples (Examples 1, 3, and 4) and continuous-space verifications of the
room-temperature CBBCs from Case Studies 6.1 and 6.2. The algorithmic CEGIS synthesis loop in
Section 5.1 and runtime benchmarks / empirical plots in Section 6 are implementation procedures
rather than mathematical claims and are outside the scope of formal proof. Local repairs (the
inverted transition signs in Lemma 2, and decimal rounding in Example 1 and Case Study 6.2) are
documented in [Formalization Notes](#formalization-notes) below.

The formalization directly reuses upstream library carriers:

- `Cslib.Automata.NA`, `Cslib.Automata.NA.Buchi`, `Cslib.Automata.NA.Run`,
  `Cslib.Automata.ωAcceptor`, `Cslib.ωLanguage`, `Cslib.ωSequence`, `Cslib.ωSequence.infOcc`,
  `Cslib.LTS.Execution`, and `Cslib.LTS.OmegaExecution` for $\omega$-automata, runs, finite
  executions, and $\omega$-languages.
- `TauCeti.IsSemialgebraic` (`TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic`) to connect
  basic closed semi-algebraic sets in Section 5.2 to semialgebraic sets.
- `Mathlib`'s `IsSumSq` (`Mathlib.Algebra.Ring.SumsOfSquares`) and `MvPolynomial` for polynomial
  maps and sum-of-squares certificates.

## Module Overview

- `Papers/arxiv_2311_07695/Automata.lean`: bounded visit predicate `VisitsAtMost`, universal
  co-Büchi automata `UCA` and $k$-UCAs `BoundedUCA`, NBA/UCA duality, and $k$-UCA monotonicity and
  containment (Section 2.1).
- `Papers/arxiv_2311_07695/Barrier.lean`: discrete-time dynamical systems `DiscreteSystem`, traces,
  safety, standard barrier certificates (Definition 2.1, Theorem 1), Corollaries 1–2,
  counter-extended system `counterSystem`, nondeterministic systems `NondetSystem`, and co-Büchi
  barrier certificates (Definition 3.1, Theorem 2) (Sections 2.2–2.4, 3).
- `Papers/arxiv_2311_07695/Product.lean`: synchronous product `productSystem`, product CBBCs
  (Definition 4.1, including equivalence with the finite-maximum formulation), Theorem 3, and
  verification against UCAs and NBAs (Section 4).
- `Papers/arxiv_2311_07695/SumOfSquares.lean`: basic closed semi-algebraic sets and their
  `TauCeti.IsSemialgebraic` bridge, Lemma 1 (`isCoBuchiBarrier_of_sos`), public counterexample
  to literal Lemma 2 (`literalProductSOS_not_implies_isProductCoBuchiBarrier`), and repaired
  Lemma 2 (`isProductCoBuchiBarrier_of_sos`) (Section 5.2).
- `Papers/arxiv_2311_07695/Lifting.lean`: accepting-cycle unrolling `unroll`, language preservation
  `language_unroll`, double-unrolling triplet-label invariance, barrier-certificate `max`/`min`
  merging, state-triplet proof certificates `StateTripletProof`, loop erasure, soundness, and
  Theorem 4 (`lifting_theorem_unroll` and `lifting_theorem`) (Section 7).
- `Papers/arxiv_2311_07695/Examples.lean`: verified Examples 1, 3, and 4 (strict separation
  between CBBCs and the state triplet approach), continuous-space Case Studies 6.1 and 6.2, and
  polynomial SOS non-vacuity witnesses.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2311_07695.*`) |
| :--- | :--- |
| §2.1 NBA/UCA duality (`main.tex:196`) | `language_buchi_eq_compl_uca`, `language_uca_eq_compl_buchi` |
| §2.1 $k$-UCA monotonicity & containment (`main.tex:197-198`) | `language_boundedUCA_mono`, `language_boundedUCA_le_uca` |
| Definition 2.1 (`def:bar`, `main.tex:217-225`) | `IsBarrierCertificate` |
| Theorem 1 (Barriers imply safety, `main.tex:226-228`) | `isSafe_of_isBarrierCertificate` |
| Corollary 1 (`cor:kUCA_UCA`, `main.tex:250-253`) | `traces_le_uca_of_le_boundedUCA` |
| Corollary 2 (`cor:UCA_NBA`, `main.tex:255-258`) | `traces_disjoint_buchi_of_le_uca` |
| §3 Counter-extended safety reduction (`main.tex:270-285`) | `counterSystem`, `visitsAtMost_iff_counterSystem_isSafe` |
| Definition 3.1 (`def:cbar`, `main.tex:288-301`) | `IsCoBuchiBarrier` |
| Theorem 2 (`thm_fin_visit`, `main.tex:302-318`) | `visitsAtMost_of_isCoBuchiBarrier` |
| Example 1 (`ex:bar_visit_finite`, `main.tex:323-330`) | `example31_no_standard_barrier`, `example31_isCoBuchiBarrier`, `example31_visitsAtMost_two` |
| §4.1 Synchronous product (`main.tex:355-368`) | `productSystem`, `productAcceptSet` |
| Definition 4.1 (`def:cbar_prod`, `main.tex:375-388`) | `IsProductCoBuchiBarrier`, `isProductCoBuchiBarrier_iff_finsetMax` |
| Theorem 3 (`thm:barrier_UCA`, `main.tex:390-397`) | `traces_le_boundedUCA_of_isProductCoBuchiBarrier` |
| §4.3 UCA/NBA verification (`main.tex:411-422`) | `traces_le_uca_of_isProductCoBuchiBarrier`, `traces_disjoint_buchi_of_isProductCoBuchiBarrier` |
| Lemma 1 (`main.tex:513-516`) | `CoBuchiSOSCertificate`, `isCoBuchiBarrier_of_sos` |
| Lemma 2 (repaired, `main.tex:536-539`) | `ProductSOSCertificate`, `isProductCoBuchiBarrier_of_sos`, `literalProductSOS_not_implies_isProductCoBuchiBarrier` |
| Case Study 6.1 (`subsec:case_study_fin`, `main.tex:554-573`) | `roomTempVisit_isCoBuchiBarrier`, `roomTempVisit_visitsAtMost_four` |
| Case Study 6.2 (`subsec:case_studies_aut`, `main.tex:575-610`) | `roomTempAut_isProductCoBuchiBarrier`, `roomTempAut_traces_le_uca` |
| §7.1 Unrolling & invariance (`main.tex:629-641, 695-710`) | `unroll`, `language_unroll`, `unroll_start_disjoint_accept`, `double_unroll_triplet_labels` |
| Theorem 4 (`thm:subsumption`, `main.tex:618-621`) | `StateTripletProof`, `lifting_theorem_unroll`, `lifting_theorem` |
| Examples 3 & 4 (`main.tex:714-766`) | `example71StateTripletProof`, `example72NBA_language`, `example72_no_stateTripletProof`, `example72_has_productCBBC` |

## Formalization Notes

### Sign convention in the product SOS transition inequalities (Lemma 2, `main.tex:529-530`, `arXiv:2311.07695v1`)

In Section 5.2 (`main.tex:529-530`, Equations (34) and (35), `eq:sos_4`–`eq:sos_5`), the source
preprint states that the polynomials

$$-\mathcal{B}(x, \hat{\xi}, \ell) + \mathcal{B}(f(x), j, \ell) - \lambda_{\sigma_m}^T(x, \xi, \ell) g_{\sigma_m}(x)$$

(for $q_j \notin Q_{Acc}$) and

$$-\mathcal{B}(x, \hat{\xi}, \ell) + \mathcal{B}(f(x), j, \ell + 1) - \lambda_{\sigma_m}^T(x, \xi, \ell) g_{\sigma_m}(x)$$

(for $q_j \in Q_{Acc}$) are sum-of-squares, and concludes in Lemma 2 (`main.tex:536-539`) that
$\mathcal{B}$ satisfies Definition 4.1 (Equations (11)–(15)).

Because sum-of-squares polynomials evaluate nonnegatively everywhere, the printed signs imply
$\mathcal{B}(x, \hat{\xi}, \ell) \le \mathcal{B}(f(x), j, \ell)$ (respectively
$\mathcal{B}(x, \hat{\xi}, \ell) \le \mathcal{B}(f(x), j, \ell + 1)$) on $\mathcal{X}_{\sigma_m}$,
which is the reverse of Equations (14)–(15) (`main.tex:385-386`) and opposite to the
single-system SOS Equations (29)–(30) (`main.tex:509-510`).

- **Counterexample to the literal printed inequalities**:
  `Papers.arxiv_2311_07695.literalProductSOS_not_implies_isProductCoBuchiBarrier` (proved under
  standard Lean axioms in `Papers/arxiv_2311_07695/SumOfSquares.lean`) constructs a 1D polynomial
  system on $[0, 1]$ with $\mathcal{X}_0 = \{0\}$, $f(x) = x$, a 2-state automaton with
  $Q_0 = \{q_0\}$, $Q_{Acc} = \{q_1\}$, transitions $q_0 \to q_1$ and $q_1 \to q_1$, bound $k = 1$,
  and the sum-of-squares polynomial $\mathcal{B}(x, \xi, \ell) = x^2 + \ell^2$, satisfying all
  literal conditions of `LiteralProductSOSCertificate` (Equations (31)–(35) with $\varepsilon = 1$)
  while violating both Definition 4.1 (`IsProductCoBuchiBarrier`) and $k$-UCA containment
  ($TR(\mathfrak{S}, \mathcal{L}) \not\subseteq L(\mathcal{A}_{c,1})$).
- **Repaired statement**: Replacing the signs in Equations (34)–(35) by
  $\mathcal{B}(x, \hat{\xi}, \ell) - \mathcal{B}(f(x), j, \ell) - \lambda_{\sigma_m}^T g_{\sigma_m}(x)$
  and
  $\mathcal{B}(x, \hat{\xi}, \ell) - \mathcal{B}(f(x), j, \ell + 1) - \lambda_{\sigma_m}^T g_{\sigma_m}(x)$
  (`ProductSOSCertificate`) restores soundness, proved in
  `Papers.arxiv_2311_07695.isProductCoBuchiBarrier_of_sos` (with continuous-space polynomial
  non-vacuity witness `Papers.arxiv_2311_07695.sosProductWitness_nonempty`).

### Numerical rounding, notation, and proof construction notes (`arXiv:2311.07695v1`)

- **Example 1 (`main.tex:329`)**: The source prints
  $\mathcal{B}(x, i) = -0.166 i^2 - x + 0.8333 i + 0.33 x y - 0.66$, with $y$ in place of $i$ and
  truncated decimal approximations of $-1/6$, $5/6$, $1/3$, and $-2/3$ (with the truncated
  decimals, $\mathcal{B}(0, 1) = -0.166 + 0.8333 - 0.66 = 0.0073 > 0$, slightly violating
  Equation (7)). The formalization uses the exact rational polynomial
  $\mathcal{B}(x, i) = -\tfrac{1}{6} i^2 - x + \tfrac{5}{6} i + \tfrac{1}{3} x i - \tfrac{2}{3}$
  (`example31CBBC`).
- **Case Studies 6.1 & 6.2 (`main.tex:563, 609`)**: Case Study 6.1's exact printed polynomial
  satisfies Definition 3.1 across the full interval $[17, 40]$ (`roomTempVisit_isCoBuchiBarrier`).
  In Case Study 6.2 (`main.tex:609`), the printed coefficient $-0.01770\, x i \ell$ reflects
  rounding of $-0.4 \times 0.0442 = -0.01768$ (a $2 \times 10^{-5}$ discrepancy that slightly
  breaks non-increase near $x = 40$); using the unrounded product $-0.01768$ makes the polynomial
  satisfy Definition 4.1 across $[17, 40]$ (`roomTempAut_isProductCoBuchiBarrier`).
- **Lifting Theorem proof construction (`main.tex:618-621, 773-827`)**: Theorem 4
  (`thm:subsumption`) holds unconditionally as stated, and is formalized both as
  `lifting_theorem_unroll` ($k = 0$ on $\mathcal{A}'_b$) and `lifting_theorem` ($k = 1$ directly on
  $\mathcal{A}_b$). The formal proof uses loop erasure on timed product executions together with
  inductive reachability (`CounterReachable`) in the counter-extended synchronous product, avoiding
  extra compactness or distinct-middle-state side conditions.
