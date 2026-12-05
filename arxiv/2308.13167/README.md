# Almost No Finite Subset of Integers Contains a $q^{th}$ Power Modulo Almost Every Prime

Lean 4 formalization of Bhawesh Mishra, *"Almost No Finite Subset of Integers Contains a $q^{th}$ Power Modulo Almost Every Prime"* (`arXiv:2308.13167v1`; *Functiones et Approximatio Commentarii Mathematici* 70, No. 1, 129–141, 2024; DOI `10.7169/facm/2122`).

## Formalization Notes

Source: Bhawesh Mishra, *"Almost No Finite Subset of Integers Contains a $q^{th}$ Power Modulo Almost Every Prime"*, `arXiv:2308.13167v1` (`Mishra_Density.tex`).

### 1. Proposition 2.2(2) (`Mishra_Density.tex`, Section 2.1.1, line 178)

#### Statement in the source

For an odd prime $q$ and a finite subset $B = \{b_j\}_{j=1}^\ell \subset \mathbb{Z}$ containing no perfect $q$-th power, Proposition 2.2 asserts the equivalence of:

1. For almost all primes $p$, $B$ contains a $q$-th power modulo $p$.
2. *"For every $(c_j)_{j=1}^\ell \in \mathbb{Z}^\ell$, there exists two subsets $A, B$ of $\{1, 2, \ldots, \ell\}$ with $|A| \not\equiv |B| \pmod{q}$ such that $\prod_{j \in A} b_j = g^q \prod_{j \in B} b_j$ for some non-zero integer $g$."*

Condition (2) is cited to M. Skałba, *"On sets which contain a $q^{th}$ power residue for almost all prime modulus"*, *Colloq. Math.* 102(1), 67–71 (2005), Theorem 10.2.

#### Note

Two typographical omissions appear in condition (2) as printed on line 178:

1. **Omitted exponent weights $c_j$**: Condition (2) quantifies universally over $(c_j)_{j=1}^\ell \in \mathbb{Z}^\ell$, but the exponents $c_j$ do not appear in $\prod_{j \in A} b_j = g^q \prod_{j \in B} b_j$ (whereas Skałba's Theorem 10.2 requires $\prod_{j \in A} b_j^{c_j} = g^q \prod_{j \in B} b_j^{c_j}$). Without the weights $c_j$, $(2) \implies (1)$ does not hold: for $q = 3$, the finite set $B = \{2, 4\} \subset \mathbb{Z}$ contains no perfect cube and satisfies the unweighted identity
   $$\prod_{a \in \{2, 4\}} a = 8 = 2^3 \cdot \prod_{b \in \emptyset} b$$
   with $|\{2, 4\}| = 2 \not\equiv 0 = |\emptyset| \pmod{3}$ and $g = 2 \in \mathbb{Z} \setminus \{0\}$, yet $B = \{2, 4\}$ does not contain a cube modulo almost every prime (by Corollary 2.3, since $|B| = 2 \le 3$ and neither $2$ nor $4$ is a perfect cube). This counterexample is verified in `Papers.arxiv_2308_13167.erratum_prop2_2_two_four` (`Papers/arxiv_2308_13167/HyperplaneObstruction.lean`).

2. **Integer vs. rational $q$-th power factor $g$**: Condition (2) (and its specialization to $c = (1, \ldots, 1)$ in Section 4, line 291) asks for a nonzero integer $g \in \mathbb{Z} \setminus \{0\}$ rather than a nonzero rational $g \in \mathbb{Q}^\times$. When distinct elements of $B$ carry coprime perfect $q$-th power factors, $(1) \implies (2)$ requires $g \in \mathbb{Q}^\times$ even at unit weights $c = (1, \ldots, 1)$: for $q = 3$, the $4$-element subset
   $$B = \{686, 6655, 21970, 98260\} = \{2 \cdot 7^3,\, 5 \cdot 11^3,\, 2 \cdot 5 \cdot 13^3,\, 2^2 \cdot 5 \cdot 17^3\} \subset \mathbb{Z}$$
   contains no perfect cube and contains a cube modulo almost every prime (its associated hyperplanes $x_1 = 0$, $x_2 = 0$, $x_1 + x_2 = 0$, $2x_1 + x_2 = 0$ cover $\mathbb{F}_3^2$), yet admits no subsets $A_1, A_2 \subseteq B$ with $|A_1| \not\equiv |A_2| \pmod{3}$ and $\prod_{a \in A_1} a = g^3 \prod_{b \in A_2} b$ for any nonzero integer $g \in \mathbb{Z}$ (whereas over $\mathbb{Q}^\times$, $686 \cdot 98260 = \left(\frac{2 \cdot 7 \cdot 17}{11}\right)^3 \cdot 6655$). This counterexample is verified in `Papers.arxiv_2308_13167.erratum_prop2_2_integer_ratio` (`Papers/arxiv_2308_13167/HyperplaneObstruction.lean`).

#### Amended statement and downstream impact

In `Papers/arxiv_2308_13167/LocalGlobalOdd.lean`, `containsQthPowerModAlmostAllPrimes_iff_forall_weights_exists_ratioPow` and `containsQthPowerModAlmostAllPrimes_iff_forall_weights_ratioPow` prove the sharp equivalence with $\prod_{a \in A_1} a^{c(a)} = g^q \prod_{b \in A_2} b^{c(b)}$ for $g \in \mathbb{Q} \setminus \{0\}$ under standard Lean axioms, and `exists_disjoint_ratioPow_of_containsQthPowerModAlmostAllPrimes` specializes to $c \equiv 1$ for Section 4. Because rational $q$-th power factors do not change the $q$-free radical $\mathrm{rad}_q(|b|)$ (`radQ_erase_eq_of_prod_eq_pow_mul_prod` in `Papers/arxiv_2308_13167/Counting.lean`), the Section 4 counting argument and Theorem 1.1 hold in full without modification.

## Source & Attribution

- **Title**: *Almost No Finite Subset of Integers Contains a $q^{th}$ Power Modulo Almost Every Prime*
- **Author(s)**: Bhawesh Mishra
- **Copyright**: Copyright © 2023 Bhawesh Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.13167 (`arXiv:2308.13167`, formalized version `arXiv:2308.13167v1`); DOI: https://doi.org/10.7169/facm/2122; Funct. Approximatio, Comment. Math. 70, No. 1, 129-141 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, worked example, lemma, proposition, corollary, remark, and theorem in the compiled source `Mishra_Density.tex` (`arXiv:2308.13167v1`) is formalized in `namespace Papers.arxiv_2308_13167` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, external megatheorems, or open-conjecture hypotheses.

See `## Formalization Notes` for a documented statement repair in Proposition 2.2(2) (`Mishra_Density.tex`, line 178) together with machine-checked counterexamples on integer subsets.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2308_13167/Defs.lean` | Symmetric intervals `symmInterval`, additive density `HasAdditiveDensity` and shift invariance (`HasAdditiveDensity.intShift`), multiplicative boxes `mulBox`, multiplicative density `HasMultiplicativeDensity` and scaling invariance (`HasMultiplicativeDensity.intScale`), worked examples on $4\mathbb{Z}$ and $\mathbb{Z} \setminus 4\mathbb{Z}$, relative prime density `HasRelativePrimeDensity` and bridge to `NumberField.Set.HasNaturalDensity`, modular $q$-th power predicates `ContainsQthPowerMod` and `ContainsQthPowerModAlmostAllPrimes`, $k$-subset densities `HasAdditiveSubsetDensity` and `HasMultiplicativeSubsetDensity`, asymptotic absorption helper `exists_pos_const_add_mul_le_of_tendsto_zero`, target family `qthPowerAlmostAllSubsets`, $q$-free radical `radQ`, and associated $\mathbb{F}_q$-hyperplanes `associatedHyperplanes`. |
| `Papers/arxiv_2308_13167/Counting.lean` | Perfect $q$-th power element and $k$-subset upper bounds in `symmInterval N` and `mulBox N` (Section 1.2; Section 2.1, Lemmas 2.4 and 2.5), subset-density zero squeeze lemmas, and combinatorial radical-determination bounds for Section 3 ($q = 2$) and Section 4 (odd $q$). |
| `Papers/arxiv_2308_13167/LocalGlobal.lean` | Single-integer local-global criterion via Capelli's criterion and Kronecker's polynomial density bound (`containsQthPowerModAlmostAllPrimes_singleton_iff`), Galois root-stabilizer conjugate-union characterizations (`containsQthPowerModAlmostAllPrimes_iff_factors_conjUnion_stabilizer`), and Proposition 2.1 (`containsQthPowerModAlmostAllPrimes_two_iff`). |
| `Papers/arxiv_2308_13167/LocalGlobalOdd.lean` | Fourier zero-sum theorem for $\mathbb{F}_q$-hyperplane coverings (`exists_disjoint_sum_eq_card_not_modEq_of_forall_dot_eq_zero`) and Proposition 2.2 equivalences between modular $q$-th power solvability, hyperplane coverings, all-prime solvability, and Skałba's weighted $q$-th power product criterion over $\mathbb{Q}^\times$. |
| `Papers/arxiv_2308_13167/HyperplaneObstruction.lean` | Corollary 2.3 small-cardinality obstruction (`k ≤ q`, `forall_prime_containsQthPowerMod_iff_exists_isPerfectPow_of_card_le`), Remark 1 explicit $(q+1)$-element family `remarkExampleSet` and infinitude of power-free sets in $\mathcal{S}_{q,k}$ for $k \ge q + 1$, and Proposition 2.2(2) counterexamples (`erratum_prop2_2_two_four`, `erratum_prop2_2_integer_ratio`). |
| `Papers/arxiv_2308_13167/MainTheorem.lean` | Section 3 ($q = 2$) and Section 4 (odd $q$) explicit sum and asymptotic counting bounds, unified Theorem 1.1 (`qthPowerAlmostAllSubsets_density_zero_and_bounds`), and Section 1.2 single-element and exceptional-polynomial density-zero corollaries (`IsExceptionalPoly`, `tendsto_card_isExceptionalPoly_image_symmInterval_div_zero`, `tendsto_card_isExceptionalPoly_image_mulBox_div_zero`). |
| `Papers/arxiv_2308_13167.lean` | Public umbrella module re-exporting all six submodules. |

## Main Results

- **Theorem 1.1**: `qthPowerAlmostAllSubsets_density_zero_and_bounds` (combining `hasAdditiveSubsetDensity_qthPowerAlmostAllSubsets_zero`, `exists_pos_card_qthPowerAlmostAllSubsets_symmInterval_le`, `hasMultiplicativeSubsetDensity_qthPowerAlmostAllSubsets_zero`, and `exists_pos_card_qthPowerAlmostAllSubsets_mulBox_le`).
- **Proposition 2.1**: `containsQthPowerModAlmostAllPrimes_two_iff` and `forall_prime_containsQthPowerMod_two_iff`.
- **Proposition 2.2**: `containsQthPowerModAlmostAllPrimes_iff_isHyperplaneCovering`, `containsQthPowerModAlmostAllPrimes_iff_forall_weights_exists_ratioPow`, and `containsQthPowerModAlmostAllPrimes_iff_forall_weights_ratioPow`.
- **Corollary 2.3**: `forall_prime_containsQthPowerMod_iff_exists_isPerfectPow_of_card_le` and `containsQthPowerModAlmostAllPrimes_iff_exists_isPerfectPow_of_card_le`.
- **Remark 1**: `containsQthPowerModAlmostAllPrimes_remarkExampleSet` and `infinite_qthPowerAlmostAllSubsets_noPerfectPow`.
- **Lemmas 2.4 & 2.5**: `exists_pos_card_powersetCard_symmInterval_isPerfectPow_le` and `exists_pos_card_powersetCard_mulBox_isPerfectPow_le`.
