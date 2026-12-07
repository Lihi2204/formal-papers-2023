# Formalization of `arXiv:2305.05632v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benedek Kovács and Zoltán Lóránt Nagy, *"Avoiding intersections of given size in finite affine spaces AG(n,2)"* (`arXiv:2305.05632v3`, *Journal of Combinatorial Theory, Series A*, 2025, DOI `10.1016/j.jcta.2024.105959`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2305_05632.forcingSpectrumDensityConjecture` (Conjecture 1.11 / `maincon`, `main.tex:227–229`, $\lim_{n \to \infty} \rho(n; k, t) = 1$, defined in [`Defs.lean`](Papers/arxiv_2305_05632/Defs.lean), with its resolved $\ell \in \{0, 1\}$ cases proved unconditionally in [`FullFlats.lean`](Papers/arxiv_2305_05632/FullFlats.lean) and [`PowerTwoFlats.lean`](Papers/arxiv_2305_05632/PowerTwoFlats.lean)).

## Formalization Notes

During the formalization of Benedek Kovács and Zoltán Lóránt Nagy, *"Avoiding intersections of given size in finite affine spaces AG(n,2)"* (`arXiv:2305.05632v3`, *Journal of Combinatorial Theory, Series A*, 2025, DOI `10.1016/j.jcta.2024.105959`), five statement discrepancies in `main.tex` were identified and documented below, with adjusted formulations verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 3.10 (`th_signed`, `main.tex:468–474`): Missing Guard $s_2^*(t) \ge 2$

* **Original statement**: Proposition 3.10 (`th_signed`) states that for $0 < t < 2^k$, at least
  $$n + 2 + \frac{1}{2} \sum_{i = 2}^{s_2^*(t) - 1} \left[\binom{n + 1 - i}{i} 2^i + \binom{n + 1 - i}{i - 1} 2^{i - 1}\right]$$
  values are missing from $\mathrm{Sp}(n; k, t)$.
* **Note**: In the proof (`main.tex:473`), the leading $n + 2$ term arises from combining $m = 0$ with $n + 1$ integers in $[1, 2^n]$ having $i = 1$ nonzero CSD digit. When $s_2^*(t) = 1$, however, the condition $1 \le i \le s_2^*(t) - 1$ is vacuous, so no positive integers are excluded by Proposition 3.9 (`bin_nonadjacent_alak`).
* **Counterexample**: `Papers.arxiv_2305_05632.th_signed_counterexample` (`Lexicographic.lean`) verifies that at $(n, k, t) = (3, 2, 2)$, we have $k \le n$, $0 < t < 2^k$, and $s_2^*(2) = 1$, yet $\mathrm{Sp}(3; 2, 2) = [2, 6]$ omits only $4$ values in $[0, 2^3]$, strictly fewer than $3 + 2 + 0 = 5$.
* **Formalization**: `Papers.arxiv_2305_05632.th_signed` proves the first exclusion conjunct unconditionally for all $t > 0$ (and in particular for all $k \le n$ and $0 < t < 2^k$), and adds the hypothesis $2 \le s_2^*(t)$ (`2 ≤ csdWeight (t : ℤ)`) to the missing-value lower bound, under which the literal formula holds.

### 2. Theorem 1.10 (`3times2power`, `main.tex:221–223, 643–645`): Un-Asymptotic Density Inequality

* **Original statement**: Theorem 1.10 (`3times2power`) states that for every pair $(k, \ell)$ with $2 \le \ell \le k - 1$, the density of forcing sizes $m \in [0, \frac{1}{2^{\ell - 1}} \cdot 2^n]$ for $[k, 3 \cdot 2^{k - \ell}]$ tends to $1$ as $n \to \infty$, and concludes *"Hence $\rho(n; k, 3 \cdot 2^{k - \ell}) \ge \frac{1}{2^{\ell - 1}}$."* without an asymptotic $(1 - \varepsilon)$ factor or large-$n$ quantifier.
* **Note**: Unlike Theorem 1.8 (`2hatvany`, `main.tex:203–205`), which includes the $(1 - \varepsilon)$ factor for sufficiently large $n$, the un-asymptotic inequality $\rho(n; k, 3 \cdot 2^{k - \ell}) \ge \frac{1}{2^{\ell - 1}}$ fails in finite dimensions $n > k$.
* **Counterexample**: `Papers.arxiv_2305_05632.three_times_two_power_counterexample` (via `Papers.arxiv_2305_05632.three_times_two_power_at_4_3_2` in `ThreePowerTwoFlats.lean`) verifies that for $(n, k, \ell) = (4, 3, 2)$ — which satisfies $2 \le \ell \le k - 1$ and $k < n$ — at most $6$ sizes lie in $\mathrm{Sp}(4; 3, 6)$ (since $m < 6$ cannot form a $6$-set, $m \in \{7, 8, 9\}$ are avoided via hyperplanes, and $m \in \{15, 16\}$ are excluded by complementation), giving $\rho(4; 3, 6) \le \frac{3}{8} < \frac{1}{2} = \frac{1}{2^{2 - 1}}$.
* **Formalization**: `Papers.arxiv_2305_05632.three_times_two_power_density_liminf` and `Papers.arxiv_2305_05632.three_times_two_power` prove the asymptotic form matching Theorem 1.8 (`2hatvany`): for every $2 \le \ell \le k - 1$ and every $\varepsilon > 0$, there exists $N$ such that $\rho(n; k, 3 \cdot 2^{k - \ell}) \ge \frac{1 - \varepsilon}{2^{\ell - 1}}$ for all $n \ge N$.

### 3. Prose Sidon-Set Characterization (`main.tex:313–315`): Characteristic-$2$ Distinctness Condition

* **Original statement**: The prose in Section 2 defines a subset $S$ of an abelian group $A$ to be a *Sidon set* if the only solutions to $a + b = c + d$ with $a, b, c, d \in S$ (written $a, b, c, d \in A$ in the text) occur when $(a, b)$ is a permutation of $(c, d)$, and asserts that for $A = \mathbb{F}_2^n$, $S$ contains a $[2, 4]$-flat if and only if $S$ is not a Sidon set.
* **Note**: In characteristic $2$, $a + a = 0 = c + c$ for every $a, c \in \mathbb{F}_2^n$, so no subset $S \subseteq \mathbb{F}_2^n$ of cardinality $|S| \ge 2$ satisfies the unguarded permutation-only Sidon property (`Papers.arxiv_2305_05632.not_isAddSidon_of_card_ge_two` in `SmallCases.lean`).
* **Formalization**: `Papers.arxiv_2305_05632.IsBinarySidon` formalizes the standard characteristic-$2$ Sidon condition requiring sums of unordered pairs of *distinct* elements to be distinct ($a \ne b$, $c \ne d$, and $a + b = c + d \implies \{a, b\} = \{c, d\}$), yielding the exact equivalence `Papers.arxiv_2305_05632.exists_two_four_flat_iff_not_isBinarySidon` and the Bose–Ray-Chaudhuri results `sidon_prop_one` and `sidon_prop_two`.

### 4. Theorem 3.1 (`ujgur`, `main.tex:355–357`), Stirling Remark (`main.tex:375`), and Theorem 3.3 (`ujgur2`, `main.tex:384–386`): Omitted Domain Condition $c < q^k$

* **Original statements**: Theorem 3.1 (`ujgur`), the Stirling-approximation remark at the end of its proof (`main.tex:375`), and Theorem 3.3 (`ujgur2`, for $q > 2$) state lower bounds on the size of a $(k, c)$-subspace evasive set in $\mathbb{F}_2^n$ (resp. $\mathbb{F}_q^n$) for all $k \ge 1$, $c \ge k + 1$, and $n > k$, without the upper domain guard $c < 2^k$ (resp. $c < q^k$).
* **Note**: Whenever $c \ge q^k$ (which occurs already for $k = 1$, since $k + 1 = 2 = 2^1$, and whenever $c \ge q$), $\binom{q^k}{c + 1} = 0$, leaving the factor $\binom{q^k}{c + 1}^{-1 / c}$ in $K(k, c)$ and $K(q, k, c)$ undefined ($0^{-1 / c}$). Combinatorially, the $c \ge q^k$ regime is trivial because every $k$-flat has cardinality $q^k \le c$, so the full space $\mathbb{F}_q^n$ of size $q^n$ is $(k, c)$-subspace evasive. By contrast, the unguarded Stirling bound $2^{(n - k)(1 - k / c)} \cdot \frac{c^2}{2e(c + 1)} - 1$ in `main.tex:375` is strictly false when $c \ge 2^k$.
* **Counterexample**: `Papers.arxiv_2305_05632.exists_evasive_F2_explicit_counterexample` (`Evasive.lean`) verifies that at $(n, k, c) = (2, 1, 100)$ — which satisfies $k \ge 1$, $c \ge k + 1 \ge 2$, and $n > k$ — every subset $S \subseteq \mathbb{F}_2^2$ has $|S| \le 4$, whereas $2^{(2 - 1)(1 - 1 / 100)} \cdot \frac{100^2}{2e(101)} - 1 > 15$.
* **Formalization**: `Papers.arxiv_2305_05632.exists_evasive_F2`, `Papers.arxiv_2305_05632.exists_evasive_F2_explicit`, and `Papers.arxiv_2305_05632.exists_evasive_Fq` require the domain guard $c < 2^k$ (resp. $c < |F|^k$), while `Papers.arxiv_2305_05632.isSubspaceEvasive_univ` and `Papers.arxiv_2305_05632.exists_evasive_general` cover the full-space regime $c \ge |F|^k$.

### 5. Remark After the Sudakov–Tomon Theorem (`main.tex:156`): Dimension Typo $c = |\mathbb{F}|^n - 1$

* **Original statement**: The remark following the Sudakov–Tomon theorem states that $S \subseteq \mathbb{F}^n$ being non-$(k, c)$-evasive does not necessarily imply that $S$ contains a $k$-flat with $c + 1$ points, *"except when $c = |\mathbb{F}|^n - 1$"*, and then notes that the latter case is not covered because $\frac{k - \log_2(1 / \varepsilon)}{8 \varepsilon} < 2^{k - 3}$.
* **Note**: Since every $k$-flat in $\mathbb{F}^n$ has cardinality $|\mathbb{F}|^k$ rather than $|\mathbb{F}|^n$, the full-flat boundary value is $c = |\mathbb{F}|^k - 1$ (matching the subsequent comparison against $2^{k - 3}$); for $k < n$, no $k$-flat can contain $|\mathbb{F}|^n$ points.
* **Formalization**: `Papers.arxiv_2305_05632.not_isSubspaceEvasive_pow_sub_one_iff` (`Evasive.lean`) formalizes the sharp characterization at $c = |F|^k - 1$, alongside `Papers.arxiv_2305_05632.exists_not_isSubspaceEvasive_and_no_flatInter_eq_succ` and `Papers.arxiv_2305_05632.sudakov_tomon_threshold_lt_two_pow_sub_three`.

## Source & Attribution

- **Title**: *Avoiding intersections of given size in finite affine spaces AG(n,2)*
- **Author(s)**: Benedek Kovács, Zoltán Lóránt Nagy
- **Copyright**: Copyright © 2025 Benedek Kovács, Zoltán Lóránt Nagy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05632 (`arXiv:2305.05632v3`); DOI: https://doi.org/10.1016/j.jcta.2024.105959; Journal of Combinatorial Theory, Series A
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents & Corresponding Paper Results |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2305_05632/Defs.lean) | $k$-flats (`IsKFlat`), `cosetFlat`, `flatInter`, forcing relation (`IsForcing`), spectrum (`forcingSpectrum`), density (`spectrumDensity`), Conjecture `maincon` (`forcingSpectrumDensityConjecture`), `IsSubspaceEvasive`, `flatProfile` (`profilos`), parallel flat counts, least absolute residues, complementing (`complementing`), Gaussian binomial counts and Héger–Nagy bounds (`numk-flats`, `HN`), and balanced hyperplane lemma (`char`). |
| [`CSD.lean`](Papers/arxiv_2305_05632/CSD.lean) | Binary digit-sum subadditivity (`bin_sum`), signed-digit and canonical signed-digit (CSD) representations (`CSD_properties`), run replacement, uniqueness, block bijection (`csdBlockEquiv`), minimality, and subadditivity (`CSDbin_sum`). |
| [`CSDCount.lean`](Papers/arxiv_2305_05632/CSDCount.lean) | Logarithmic upper bound on CSD weight over $[0, c]$, MSB-first signed dyadic decomposition, and exact counting formulas for bounded-CSD-weight integers in $[0, 2^n]$. |
| [`HypercubeCuts.lean`](Papers/arxiv_2305_05632/HypercubeCuts.lean) | Hypercube graph $Q_n$ (`hypercubeF2`) isomorphic to `SimpleGraph.hypercubeGraph`, cumulative binary digit sum $\Psi$, Hart's isoperimetric bounds (`Hart1`, `Hart2`), crossing-edge bounds on $Q_n$ (`cutcrossing_edges`) and $k Q_n$ (`cutcrossing_edges_2`), and sum-of-squares bound (`sumofsquaresbound`). |
| [`Evasive.lean`](Papers/arxiv_2305_05632/Evasive.lean) | Probabilistic alteration bounds over $\mathbb{F}_2$ (`ujgur`, with Stirling counterexample `exists_evasive_F2_explicit_counterexample`) and $\mathbb{F}_q$ (`ujgur2`, `ujgur_gen`), full-space regime $c \ge |F|^k$ (`isSubspaceEvasive_univ`), threshold remark $c \le k$, Guruswami's evasive bound (`Guru`, `intro_evasive_cor`), and the Sudakov–Tomon non-evasiveness upper bound (`sudakov_tomon_not_evasive`) and accompanying remark (`not_isSubspaceEvasive_pow_sub_one_iff`, `exists_not_isSubspaceEvasive_and_no_flatInter_eq_succ`, `sudakov_tomon_threshold_lt_two_pow_sub_three`). |
| [`SmallCases.lean`](Papers/arxiv_2305_05632/SmallCases.lean) | Complete spectra for $k = 1$ and $k = 2$ ($t \ne 4$), characteristic-$2$ Sidon characterization (`IsBinarySidon`, `exists_two_four_flat_iff_not_isBinarySidon`), permutation-only Sidon counterexample (`not_isAddSidon_of_card_ge_two`), and the Bose–Ray-Chaudhuri construction (`sidon_prop_one`, `sidon_prop_two`). |
| [`SmallCases34.lean`](Papers/arxiv_2305_05632/SmallCases34.lean) | Exact spectrum $\mathrm{Sp}(n; 3, 4) = [4, 2^n - 4]$ (`forcingSpectrum_three_four`) and the $k \ge 4$ general-position remark (`not_forall_isForcing_half_flat_of_four_le`). |
| [`Lexicographic.lean`](Papers/arxiv_2305_05632/Lexicographic.lean) | Lexicographic construction $\mathcal{L}_m$ (`lexico`), dyadic flat decomposition, binary and CSD exclusions (`binalak`, `binalak_intro`, `bin_nonadjacent_alak`), repaired `th_signed` with counterexample at $(3, 2, 2)$, and evasive combinations (`combination_addition`, `combin_diff`, `combination_final`). |
| [`FullFlats.lean`](Papers/arxiv_2305_05632/FullFlats.lean) | Quotient lifting (`exists_kFlat_of_quotient_set`, `exists_kFlat_of_parallelFlatCount_forcing`), popular differences (`seged`), forcing full $k$-flats (`order2`, `order2_two_add_delta`), and the resolved $\ell = 0$ case of Conjecture `maincon` (`forcingSpectrumDensityConjecture_two_pow`). |
| [`PowerTwoFlats.lean`](Papers/arxiv_2305_05632/PowerTwoFlats.lean) | Half-full flats (`halfflat`), iterative subspace extension, Euler function positivity, power-of-two flat forcing (`induced_power2_flat`, `two_pow_sub_flat`), sharpness (`induced_power2_flat_sharpness`), and the resolved $\ell = 1$ case of Conjecture `maincon` (`forcingSpectrumDensityConjecture_two_pow_pred`). |
| [`AdditiveEnergy.lean`](Papers/arxiv_2305_05632/AdditiveEnergy.lean) | Additive energy identity (`addEnergy_eq_card_sq_add_four_sum`), equality characterization $E(S) = |S|^3$ iff $S$ is a flat (`addEnergy_eq_card_pow_three_iff`, `exists_card_eq_two_pow_of_addEnergy_eq`), $[2, 3]$-flat identity (`23flats_energy`), rich-difference bound (`manyrichdiff`, `manyrichdiff_real`), and main additive energy upper bound (`energybound`). |
| [`ThreePowerTwoFlats.lean`](Papers/arxiv_2305_05632/ThreePowerTwoFlats.lean) | Subspace extension for $t_0 = 3$, dyadic least-absolute-residue counting, amended Theorem `3times2power` (`three_times_two_power_interval_tendsto`, `three_times_two_power_density_liminf`, `three_times_two_power`), and counterexample at $(4, 3, 2)$ (`three_times_two_power_counterexample`). |

## Canonical Upstream Carriers Used

* `AffineSubspace F (Fin n → F)` and `Module.finrank` from `Mathlib`
* `qBinom`, `qBinom_eq_prod_div_prod`, `Nat.qBinom_pos`, and `Submodule.card_finrank_eq` from `PaperLib.LinearAlgebra.FiniteDimensional`
* `Nat.popcount`, `Nat.popcount_add_le`, and `Nat.popcount_le_log_succ` from `PaperLib.Data.Nat.Popcount`
* `SimpleGraph.hypercubeGraph` and subcube isoperimetry (`Subcube.initialBinFinset`, `Subcube.containedSubcubeCount_le_sum_popcountChoose`) from `PaperLib.Combinatorics`
* `Finset.addEnergy` (`Mathlib.Combinatorics.Additive.Energy`), `Set.IsAddSidon` (`PaperLib.Combinatorics.Additive.Sidon`), `eulerFunction` (`Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction`), and `GaloisField` (`Mathlib.FieldTheory.Finite.GaloisField`)
