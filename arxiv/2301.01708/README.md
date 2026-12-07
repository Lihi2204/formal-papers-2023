# Extremal Problems for the Eccentricity Matrices of Complements of Trees (`arXiv:2301.01708v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Iswar Mahato and M. Rajesh Kannan, *Extremal problems for the eccentricity
matrices of complements of trees* (`arXiv:2301.01708v1`), in `namespace Papers.arxiv_2301_01708`.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
(`24-12-22.tex`) of Iswar Mahato and M. Rajesh Kannan,
*Extremal problems for the eccentricity matrices of complements of trees* (`arXiv:2301.01708v1`,
submitted 4 January 2023), together with concrete counterexamples on finite trees satisfying the
paper's standing assumptions and the amended theorems formalized in
`namespace Papers.arxiv_2301_01708` under standard Lean axioms.

*(Standing convention note: On lines 76–77 and 247 of `24-12-22.tex`, the authors establish the
paper-wide convention that $\mathcal{T}_n^c$ denotes the connected complements of trees on $n$
vertices, i.e., trees $T$ not isomorphic to the star $K_{1, n - 1}$, equivalently
$\mathrm{diam}(T) \ge 3$ for $n \ge 4$. All complement theorems in Sections 3–5 follow this
standing convention.)*

---

### 1. Typographical Omission of $x$ in Hofmeister's Cubic (Section 2, Theorem 2.6 & Section 4, Theorem 4.3)

- **Source location**: `24-12-22.tex`, line 212 (Theorem 2.6, item 2, citing
  Hofmeister 1997, Theorem 10) and line 431 (Theorem 4.3, item 2).
- **Printed statement**: On the even-order tree $T \cong T_{n,5}^{s-1,s-1}$ ($n = 2s + 4$,
  $s \ge 1$), $\lambda_2(T) = x > \sqrt{(n - 3)/2}$ (and $\xi_2(T^c) = 2x > \sqrt{2(n - 3)}$),
  where $x$ is the positive root of $x^3 + x^2 - (s + 1) - s = 0$.
- **Note**: The linear variable $x$ is omitted from the term $-(s + 1)x$ in Hofmeister's
  cubic $x^3 + x^2 - (s + 1)x - s = 0$. At $s = 1$ ($n = 6$, $D_{6,5}^{0,0} \cong P_6$), any
  positive real root $x$ of $x^3 + x^2 - 3 = 0$ satisfies $x < \sqrt{3/2} < \lambda_2(P_6)$ and
  $2x < \sqrt{6} < \xi_2(P_6^c)$.
- **Counterexamples**:
  - `Papers.arxiv_2301_01708.exists_counterexample_thm_2_6_misprinted_cubic`
    (`Papers/arxiv_2301_01708/AdjacencySecondEigenvalue.lean`)
  - `Papers.arxiv_2301_01708.counterexample_thm_4_3_misprinted_cubic`
    (`Papers/arxiv_2301_01708/SecondLargestComplement.lean`)
- **Formalization**: `hofmeisterCubic s = X^3 + X^2 - C (s + 1) * X - C s` and its unique
  positive root `hofmeisterRoot s` in `HofmeisterOdd.lean`, used in
  `adjSecondEigenvalue_endStarTree_five_eq_hofmeisterRoot`,
  `eccSecondEigenvalue_compl_endStarTree_five_eq_two_mul_hofmeisterRoot`, and
  `eccSecondEigenvalue_compl_eq_two_mul_hofmeisterRoot_of_iso`.

---

### 2. Superscript Typo and the $n = 8$ Cospectral Tree $T_{8,3}^{2,2}$ in Gutman's Lower Energy Ordering (Section 2, Lemma 2.2)

- **Source location**: `24-12-22.tex`, lines 216–219 (Lemma 2.2, citing
  Gutman 1977, Proposition 4).
- **Printed statement**: For a tree $T$ on $n \ge 2$ vertices not isomorphic to $K_{1, n - 1}$,
  $T_{n,3}^{0, n - 4}$, $T_{n,3}^{1, n - 3}$, or $T_{n,4}^{0, n - 5}$,
  $E_A(T) > E_A(T_{n,4}^{0, n - 5}) > E_A(T_{n,3}^{1, n - 3}) > E_A(T_{n,3}^{0, n - 4}) >
  E_A(K_{1, n - 1})$.
- **Note**: Besides the typographical superscript $T_{n,3}^{1, n - 3}$ for the order-$n$
  tree $T_{n,3}^{1, n - 5}$ ($1 + (n - 5) = n - 4$) and the threshold $n \ge 6$ needed for all
  four reference trees to exist on $n$ vertices and be pairwise non-isomorphic, the unqualified
  strict inequality $E_A(T) > E_A(T_{n,4}^{0, n - 5})$ omits the classical order-$8$ cospectral
  exception noted in Gutman (1977, Proposition 4): at $n = 8$, the balanced diameter-$3$ tree
  $T_{8,3}^{2,2}$ (`treeT3 2 2`) is non-isomorphic to $K_{1,7}$, $T_{8,3}^{0,4}$, $T_{8,3}^{1,3}$,
  and $T_{8,4}^{0,3}$ (`endStarTree 4 0 3`), yet has the exact same characteristic polynomial
  $X^4(X^4 - 7X^2 + 9)$ and adjacency energy $2\sqrt{13}$ as $T_{8,4}^{0,3}$. (Downstream Section 5
  is unaffected because Lemma 2.2 is invoked there only for trees with $\mathrm{diam}(T) \ge 4$,
  where $T_{n,4}^{0, n - 5}$ is the unique minimizer for every $n \ge 5$, including $n = 8$.)
- **Counterexamples**:
  - `Papers.arxiv_2301_01708.counterexample_lemma_2_2_treeT3_two_two`
  - `Papers.arxiv_2301_01708.exists_counterexample_lemma_2_2_cospectral_eight`
    (`Papers/arxiv_2301_01708/LowerTreeEnergyOrdering.lean`)
- **Formalization**: `energy_endStarTree_four_le_of_not_iso_four_smallest` (weak inequality for
  all $n \ge 6$), `energy_endStarTree_four_eq_iff_of_not_iso_four_smallest` (equality iff
  $n = 8 \land T \cong T_{8,3}^{2,2}$), `lower_tree_energy_ordering_chain_of_ne_eight` (strict
  5-term chain for $n \ge 6$, $n \ne 8$), and `energy_endStarTree_four_le_of_four_le_diam`
  (unconditional diameter-$\ge 4$ bound for all $n \ge 5$).

---

### 3. Prefactor $2\sqrt{\cdots}$ Instead of $\sqrt{\cdots / 2}$ in Corollary 4.1 (Section 4)

- **Source location**: `24-12-22.tex`, lines 381–385 (Corollary 4.1).
- **Printed statement**: If $T$ is a tree with diameter $3$, then
  $\xi_2(T^c) \ge 2\sqrt{4n + 1 - \sqrt{(4n + 1)^2 - 64(n - 3)}}$ with equality iff
  $T \cong T_{n,3}^{0, n - 4}$.
- **Note**: By Lemma 2.1 (line 119) and Theorem 4.1 (line 372; see also Theorem 4.2 line 422
  and Theorem 4.4 line 451), the value at $a = 0$ is
  $\xi_2((T_{n,3}^{0, n - 4})^c) = \sqrt{(4n + 1 - \sqrt{(4n + 1)^2 - 64(n - 3)}) / 2}$, whereas the
  printed formula in Corollary 4.1 places $2$ outside the square root instead of $/ 2$ inside. At
  $n = 4$ on $T_{4,3}^{0,0} \cong P_4$, $\xi_2((T_{4,3}^{0,0})^c) = 1 < 2\sqrt{2}$. *(Note also
  that Theorem 3.1 line 251, Theorem 4.1 line 366, and Theorem 5.1 line 460 display the second
  chain term as $T_{n,3}^{1, n - 3}$ instead of $T_{n,3}^{1, n - 5}$, and Theorem 4.1 line 366
  and proof line 409 display the balanced superscripts as
  $\lfloor (n - 2)/2 \rfloor, \lceil (n - 2)/2 \rceil$ where Corollary 4.2 lines 398 and 401 use
  $\lfloor (n - 4)/2 \rfloor, \lceil (n - 4)/2 \rceil$ so that $a + b = n - 4$.)*
- **Counterexample**:
  - `Papers.arxiv_2301_01708.counterexample_cor_4_1_printed_factor`
    (`Papers/arxiv_2301_01708/SecondLargestComplement.lean`)
- **Formalization**: `eccSecondEigenvalue_compl_ge_of_diam_eq_three` and
  `eccSecondEigenvalue_compl_eq_min_diam_three_iff` (`SecondLargestComplement.lean`).

---

### 4. Uncomplemented $\xi_2(T)$ Typo in Theorem 4.3 (Section 4)

- **Source location**: `24-12-22.tex`, lines 430–431 (Theorem 4.3).
- **Printed statement**: Items 1 and 2 write $\xi_2(T) \le \sqrt{2(n - 3)}$ and $\xi_2(T) = 2x$,
  whereas line 425 introduces the theorem for complements of trees and the proof on lines 435–445
  bounds and evaluates $\xi_2(T^c)$.
- **Note**: Without the complement superscript, $\xi_2(T) \le \sqrt{2(n - 3)}$ fails on
  paths of order $n \ge 13$: for $P_{13}$ (which has connected complement and is non-isomorphic to
  $D_{13,5}^{s-1,s-1}$), $\xi_2(P_{13}^c) \le \sqrt{20}$ holds while
  $\xi_2(P_{13}) \ge -6 + \sqrt{157} > 5 > \sqrt{20}$.
- **Counterexample**:
  - `Papers.arxiv_2301_01708.counterexample_thm_4_3_uncomplemented`
    (`Papers/arxiv_2301_01708/SecondLargestComplement.lean`)
- **Formalization**: `eccSecondEigenvalue_compl_le_sqrt_two_mul`,
  `eccSecondEigenvalue_compl_eq_sqrt_two_mul_iff`, and
  `eccSecondEigenvalue_compl_eq_two_mul_hofmeisterRoot_of_iso` (`SecondLargestComplement.lean`).

---

### 5. Small-Order Numerical Evaluations at $n = 5, 6$ in Appendix Table 1 and Theorems 5.2 & 5.3 (Section 5)

- **Source location**: `24-12-22.tex`, lines 601–620 (Theorems 5.2 and 5.3)
  and Appendix Table 1, lines 684–700 (Table 1).
- **Printed statement**: Theorem 5.2 asserts $E_{\mathcal{E}}(T^c) \ge
  E_{\mathcal{E}}((T_{n,3}^{0, n - 4})^c)$ with equality iff $T \cong T_{n,3}^{0, n - 4}$ for all
  $n \ge 4$, and Theorem 5.3 asserts $E_{\mathcal{E}}(T^c) \le E_{\mathcal{E}}(P_n^c)$ with
  equality iff $T \cong P_n$ for all $n \ge 4$, both referring to Appendix Table 1 for $n = 5, 6$.
- **Note**: In Appendix Table 1, the diameter-$3$ formula $2\sqrt{4n + 1 + 8\sqrt{(a+1)(b+1)}}$
  from Theorem 5.1 was numerically evaluated with $4n - 4$ in place of $4n + 1$:
  - At $n = 5$, $T_1 = T_{5,3}^{0,1}$ has $E_{\mathcal{E}}(T_1^c) = 2\sqrt{21 + 8\sqrt{2}} \approx
    11.3690$ (listed in Table 1 as $\approx 10.4528$), whereas $T_2 = P_5$ has
    $E_{\mathcal{E}}(P_5^c) = 2\sqrt{16 + 8\sqrt{3}} \approx 10.9282$. Hence at $n = 5$,
    $E_{\mathcal{E}}(P_5^c) < E_{\mathcal{E}}((T_{5,3}^{0,1})^c)$, so $P_5^c$ is the unique global
    minimizer and $(T_{5,3}^{0,1})^c$ is the unique global maximizer of $E_{\mathcal{E}}(T^c)$.
  - At $n = 6$, $T_3 = T_{6,3}^{0,2}$ has $E_{\mathcal{E}}(T_3^c) = 2\sqrt{25 + 8\sqrt{3}} \approx
    12.4670$ (listed in Table 1 as $\approx 11.6372$), whereas $T_6 = T_{6,4}^{0,1}$ has
    $E_{\mathcal{E}}((T_{6,4}^{0,1})^c) = 2\sqrt{20 + 8\sqrt{5}} \approx 12.3108$. Hence at
    $n = 6$, $(T_{6,4}^{0,1})^c$ is the unique global minimizer of $E_{\mathcal{E}}(T^c)$, while
    Theorem 5.3 holds at $n = 6$ ($E_{\mathcal{E}}(P_6^c) = 4(\csc(\pi / 14) - 1) \approx 13.9758$)
    and for all $n \ge 6$.
  - Notably, the final Nordhaus–Gaddum theorem (lines 661–665) remains **unconditionally true for
    all $n \ge 4$** (including $n = 5, 6$), because the larger $\mathcal{E}$-energy $E_{\mathcal{E}}(T)$
    of diameter-$\ge 4$ trees strictly outweighs the small-order deficit in $E_{\mathcal{E}}(T^c)$.
- **Counterexamples**:
  - `Papers.arxiv_2301_01708.counterexample_thm_5_2_and_5_3_order_five`
  - `Papers.arxiv_2301_01708.counterexample_thm_5_2_order_six`
    (`Papers/arxiv_2301_01708/EnergyComplement.lean`)
- **Formalized repairs**:
  - Theorem 5.2 for $n = 4$ and $n \ge 7$: `eccEnergy_compl_ge_treeT3_zero`,
    `eccEnergy_compl_eq_treeT3_zero_iff`; exact $n = 5$ minimizer: `eccEnergy_compl_min_order_five`,
    `eccEnergy_compl_eq_min_order_five_iff`; exact $n = 6$ minimizer:
    `eccEnergy_compl_min_order_six`, `eccEnergy_compl_eq_min_order_six_iff`.
  - Theorem 5.3 for $n = 4$ and $n \ge 6$: `eccEnergy_compl_le_pathGraph`,
    `eccEnergy_compl_eq_pathGraph_iff`; exact $n = 5$ maximizer: `eccEnergy_compl_max_order_five`,
    `eccEnergy_compl_eq_max_order_five_iff`.
  - Unconditional Nordhaus–Gaddum theorem for all $n \ge 4$: `eccEnergy_add_compl_ge`,
    `eccEnergy_add_compl_eq_iff` (`Papers/arxiv_2301_01708/NordhausGaddumEnergy.lean`).

## Source & Attribution

- **Title**: *Extremal problems for the eccentricity matrices of complements of trees*
- **Author(s)**: Iswar Mahato, M. Rajesh Kannan
- **Copyright**: Copyright © 2023 Iswar Mahato, M. Rajesh Kannan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01708 (`arXiv:2301.01708v1`, submitted 4 January 2023);
  arXiv `math.CO` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from `arXiv:2301.01708v1`. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved conjecture
  hypotheses. Every preliminary theorem cited in Section 2 (equitable quotient spectra, Lovász–Pelikán
  minimum tree spectral radius, Hofmeister's maximum $\lambda_1(T)$ and $\lambda_2(T)$ theorems,
  Yuan's minimum $\lambda_2(T)$ theorem, Gutman's tree energy orderings, and Mahato–Kannan's
  minimum $\xi_2(T)$ and $E_{\mathcal{E}}(T)$ theorems) is proved in full from first principles on
  `SimpleGraph V` and `Matrix V V ℝ`.
- **Standing convention**: Following lines 76–77 and 247 of `24-12-22.tex`, $\mathcal{T}_n^c$
  denotes the connected complements of finite trees on $n \ge 4$ vertices, i.e., trees $T$ with
  $\mathrm{diam}(T) \ge 3$ (equivalently, $T \not\cong K_{1, n - 1}$, characterized in
  `compl_connected_iff_three_le_diam` and `compl_connected_iff_not_iso_starGraph`).
- **Statement discrepancies**: Minor typographical and small-order numerical discrepancies in
  `arXiv:2301.01708v1` (Hofmeister's cubic linear term, the $n = 8$ cospectral tree $T_{8,3}^{2,2}$
  in Lemma 2.2, the prefactor in Corollary 4.1, the complement superscript in Theorem 4.3, and the
  Appendix Table 1 small-order evaluations at $n = 5, 6$ in Theorems 5.2 and 5.3) are documented
  with compiling counterexamples and sharp amended theorems (including exact global minimizers and
  maximizers at $n = 5, 6$) in `## Formalization Notes`. The final Nordhaus–Gaddum bound for
  $E_{\mathcal{E}}(T) + E_{\mathcal{E}}(T^c)$ holds unconditionally for all $n \ge 4$.

## Module Map

All modules reside in `Papers/arxiv_2301_01708/` under `namespace Papers.arxiv_2301_01708`.

| Module | Mathematical contents |
|:--- |:--- |
| `Papers/arxiv_2301_01708/Defs.lean` | `eccMatrix`, ordered real $\mathcal{E}$-eigenvalues, $\xi_1$, $\xi_2$, $\xi_n$, $E_{\mathcal{E}}$, $\lambda_2$, equitable partitions and quotient matrix spectrum containment, end-star path trees $T_{n,3}^{a,b}$ (`treeT3`) and $D_{n,d}^{a,b}$ (`endStarTree`), diameter-$3$ tree classification |
| `Papers/arxiv_2301_01708/TreeComplements.lean` | Connectedness of $T^c$ ($\mathrm{diam}(T) \ge 3$), exact identity $\mathcal{E}(T^c) = 2 A(T)$ for $\mathrm{diam}(T) \ge 4$, entrywise bound $2 A(T) \le \mathcal{E}(T^c)$ for $\mathrm{diam}(T) = 3$, exact $\mathcal{E}$-spectrum of $(T_{n,3}^{a,b})^c$ (Lemma 2.1) |
| `Papers/arxiv_2301_01708/PathEnergyAndCoulson.lean` | Path adjacency energy $E_A(P_n)$ (Theorem 2.2), elementary cotangent lower bound, Lovász–Pelikán minimum $\lambda_1(T)$ (Theorem 2.3), acyclic Sachs matching identity, Coulson's integral quasi-order, Gutman's star/path tree energy bounds (Lemma 2.3) |
| `Papers/arxiv_2301_01708/SpectralRadius.lean` | Hofmeister's second-maximum $\lambda_1(T)$ theorem (Theorem 2.4), Section 3 diameter-$3$ ordering and corollaries for $\xi_1(T^c)$, global minimum ($P_n^c$) and maximum ($(T_{n,3}^{0, n - 4})^c$) of $\xi_1(T^c)$, origin symmetry of $\mathrm{Spec}_{\mathcal{E}}(T^c)$, and global minimum and maximum of $\xi_n(T^c)$ |
| `Papers/arxiv_2301_01708/HofmeisterOdd.lean` | Yuan's minimum $\lambda_2(T) \ge 1$ theorem (Theorem 2.5), `hofmeisterCubic`, `hofmeisterRoot`, and odd-order extremal trees for $\lambda_2(T)$ |
| `Papers/arxiv_2301_01708/AdjacencySecondEigenvalue.lean` | Even-order extremal family $D_{2s+4,5}^{s-1,s-1}$ and complete Hofmeister maximum $\lambda_2(T)$ theorem (Theorem 2.6) |
| `Papers/arxiv_2301_01708/LowerTreeEnergyOrdering.lean` | Characteristic polynomials and matching counts of $T_{n,3}^{a,b}$ and $T_{n,4}^{0, n - 5}$, unconditional diameter-$\ge 4$ lower energy bound, Gutman's lower tree energy ordering (Lemma 2.2), and the $n = 8$ cospectral exception $T_{8,3}^{2,2}$ |
| `Papers/arxiv_2301_01708/TreeEccentricityEndpoint.lean` | Tree eccentricity endpoint formula $\varepsilon(x) = \max(d(x, v_0), d(x, v_d))$ and exact $\mathcal{E}$-spectra and energies of $T_{n,3}^{a,b}$ and $K_{1, n - 1}$ |
| `Papers/arxiv_2301_01708/TreeEccentricitySecondEigenvalue.lean` | Minimum second largest $\mathcal{E}$-eigenvalue $\xi_2(T)$ among non-star trees (Theorem 2.7) |
| `Papers/arxiv_2301_01708/TreeEccentricityBounds.lean` | Orthonormal variational bound and minimum $\mathcal{E}$-energy $E_{\mathcal{E}}(T)$ among trees on $n \ge 5$ vertices (Theorem 2.8) |
| `Papers/arxiv_2301_01708/SecondLargestComplement.lean` | Section 4 diameter-$3$ ordering and corollaries for $\xi_2(T^c)$, global minimum and maximum of $\xi_2(T^c)$, and Nordhaus–Gaddum lower bound for $\xi_2(T) + \xi_2(T^c)$ |
| `Papers/arxiv_2301_01708/EnergyComplement.lean` | Section 5 diameter-$3$ ordering and corollaries for $E_{\mathcal{E}}(T^c)$, exact $\mathcal{E}$-spectrum and energy of $(T_{n,4}^{0, n - 5})^c$ (Lemma 5.1), and global minimum and maximum of $E_{\mathcal{E}}(T^c)$ including exact $n = 5, 6$ minimizers and maximizers |
| `Papers/arxiv_2301_01708/NordhausGaddumEnergy.lean` | Unconditional Nordhaus–Gaddum lower bound and equality characterization for $E_{\mathcal{E}}(T) + E_{\mathcal{E}}(T^c)$ across all $n \ge 4$ (Theorem 5.4) |
