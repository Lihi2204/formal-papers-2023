# Introducing $n$-Magic Groups and Characterizing $3$-Magic Finitely Generated Abelian Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Danielle Bowerman, Nicholas Fleece, and Matt Insall, *Introducing $n$-Magic Groups and Characterizing $3$-Magic Finitely Generated Abelian Groups* (`arXiv:2308.01858v1`).

## Formalization Notes

1. **Bottom-left entry typo in the odd-order witness matrix in the proof of Proposition 2.7 (`main.tex`, lines 122–126, `arXiv:2308.01858v1`)**
   - **Note**: In the proof of Proposition 2.7, the $3 \times 3$ matrix displayed for $C_{2k+1}^2 = \langle x, y \rangle$ is
     $$\begin{bmatrix} x^k & y^{k+1} & x^{k+1} y^k \\ x y^k & 1 & x^{2k} y^{k+1} \\ x^k y & y^k & x^{k+1} \end{bmatrix}$$
     whose third row, first column, and anti-diagonal each multiply to $x^{2k+1} y^{k+1} = y^{k+1} \neq 1$, whereas the remaining rows, columns, and main diagonal multiply to $1$. Under the centered parameterization $a = x^k$, $b = x^{k+1} y^k$ of Corollary 2.12, the $(3,1)$ entry is $b^{-1} = x^k y^{k+1}$ rather than $x^k y$. The statement of Proposition 2.7 itself holds as stated.
   - **Lean counterexample & repaired witness**: In `Papers/arxiv_2308_01858/CyclicFamilies.lean`, `paperOddSqMatrix k` defines the printed matrix in `Multiplicative (ZMod (2 * k + 1)) × Multiplicative (ZMod (2 * k + 1))`, `not_isMagicSquare_paperOddSqMatrix` proves `¬ IsMagicSquare (paperOddSqMatrix k)` for every `k ≥ 1`, and `oddSqSquare` / `isMagicSquareWith_oddSqSquare` formalize the corrected centered normalized magic square with magic product `1`.

## Source & Attribution

- **Title**: *Introducing $n$-Magic Groups and Characterizing $3$-Magic Finitely Generated Abelian Groups*
- **Author(s)**: Danielle Bowerman, Nicholas Fleece, Matt Insall
- **Copyright**: Copyright © 2023 Danielle Bowerman, Nicholas Fleece, Matt Insall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.01858 (`arXiv:2308.01858v1`); DOI: https://doi.org/10.32037/agta-2025-014; arXiv math.GR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, propositions, theorems, corollaries, and examples in `main.tex` (Sections 1–4, `arXiv:2308.01858v1`). All declarations live inside `namespace Papers.arxiv_2308_01858`.

## Section-to-Module Mapping

| Source item (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Definition 1.1 (`def:magicgroup`) | `Papers/arxiv_2308_01858/Defs.lean` | `finMulProd`, `IsMagicSquareWith`, `IsMagicSquare`, `rowProd`, `colProd`, `diagProd`, `antiDiagProd`, `IsMagic` |
| Proposition 2.1 (`prp:minimumorder`) | `Papers/arxiv_2308_01858/Defs.lean` | `pow_two_le_enatCard_of_isMagic`, `pow_two_le_card_of_isMagic` |
| Proposition 2.2 (`prp:subgroup`) | `Papers/arxiv_2308_01858/Defs.lean` | `isMagic_of_subgroup` |
| Theorem 2.3 (`thm:2-magic`) | `Papers/arxiv_2308_01858/Defs.lean` | `not_isMagic_two` |
| Corollary 2.4 (`cor:cancellation`) | `Papers/arxiv_2308_01858/Defs.lean` | `not_isMagic_two_of_isLeftCancelMul`, `not_isMagic_two_of_isCancelMul` |
| Proposition 2.5 (`prp:infinitegroup`) | `Papers/arxiv_2308_01858/CyclicFamilies.lean` | `loShuSquare`, `isMagicSquareWith_loShuSquare`, `isMagic_multiplicative_int_three`, `isMagic_three_of_fg_infinite` |
| Proposition 2.6 (`prp:cyclicgroups`) | `Papers/arxiv_2308_01858/CyclicFamilies.lean` | `cyclicThreeSquare`, `isMagicSquareWith_cyclicThreeSquare`, `isMagic_multiplicative_zmod_three_iff`, `isMagic_three_iff_nine_le_card_of_isCyclic` |
| Proposition 2.7 (`prp:cyclicgroups23`) | `Papers/arxiv_2308_01858/CyclicFamilies.lean` | `oddSqSquare`, `isMagicSquareWith_oddSqSquare`, `isMagic_prod_self_multiplicative_zmod_three_iff`, `isMagic_pi_fin_two_multiplicative_zmod_three_iff`, `isMagic_pi_fin_three_multiplicative_zmod_three_iff`, `paperOddSqMatrix`, `not_isMagicSquare_paperOddSqMatrix` |
| Proposition 2.8 (`prp:cyclicgroupsnsquaredn`) | `Papers/arxiv_2308_01858/CyclicFamilies.lean` | `isMagic_multiplicative_zmod_prod_sq_three_iff` |
| Definition 2.9 (`def:NormalizedMagicSquare`) | `Papers/arxiv_2308_01858/AbelianSquares.lean` | `IsNormalizedMagicSquare`, `IsCenteredNormalizedMagicSquare` |
| Proposition 2.10 (`prp:normalizing`) | `Papers/arxiv_2308_01858/AbelianSquares.lean` | `isMagic_iff_forall_exists_entry_eq_one`, `isMagic_iff_exists_isNormalizedMagicSquare` |
| Theorem 2.11 (`thm:abelianparameters`) | `Papers/arxiv_2308_01858/AbelianSquares.lean` | `abelianThreeSquare`, `magicProduct_eq_center_cube`, `eq_abelianThreeSquare_of_isMagicSquare`, `exists_eq_abelianThreeSquare_of_isMagicSquare`, `exists_three_generators_of_isMagicSquare` |
| Corollary 2.12 (`cor:abelianparameters`) | `Papers/arxiv_2308_01858/AbelianSquares.lean` | `centeredAbelianSquare`, `isCenteredNormalizedMagicSquare_centeredAbelianSquare_iff`, `isMagic_three_iff_exists_centeredAbelianSquare`, `isMagic_three_iff_exists_injective_centeredAbelianSquare` |
| Corollary 2.13 (`cor:abelianparameters2`) | `Papers/arxiv_2308_01858/AbelianSquares.lean` | `exists_two_generators_of_isNormalizedMagicSquare` |
| Proposition 2.14 (`prp:cyclicgroups4`) | `Papers/arxiv_2308_01858/PrimePowerFamilies.lean` | `not_isMagic_three_of_sq_eq_one`, `isMagic_pi_multiplicative_zmod_three_iff` |
| Proposition 2.15 (`prp:cyclicgroupsncubedn`) | `Papers/arxiv_2308_01858/PrimePowerFamilies.lean` | `c2c8Square`, `isMagic_multiplicative_zmod_two_prod_eight_three`, `isMagic_multiplicative_zmod_prod_pow_three_iff` |
| Proposition 2.16 (`prp:oddorder`) | `Papers/arxiv_2308_01858/PrimePowerFamilies.lean` | `exists_mulEquiv_pi_primePow`, `isMagic_three_of_odd_card` |
| Proposition 2.17 (`prp:2k4`) | `Papers/arxiv_2308_01858/EvenObstructions.lean` | `not_isMagic_three_prod_of_sq_eq_one`, `not_isMagic_three_prod_zmod_four_of_sq_eq_one`, `not_isMagic_three_pi_zmod_two_prod_zmod_four` |
| Proposition 2.18 (`prp:2k3`) | `Papers/arxiv_2308_01858/EvenObstructions.lean` | `not_isMagic_three_prod_zmod_three_of_sq_eq_one`, `not_isMagic_three_pi_zmod_two_prod_zmod_three` |
| Proposition 2.19 (`prp:c4c8`) | `Papers/arxiv_2308_01858/EvenObstructions.lean` | `c4c8Square`, `isMagicSquareWith_c4c8Square`, `isMagic_multiplicative_zmod_four_prod_eight_three` |
| Theorem 3.1 (`thm:abeliangroups`) | `Papers/arxiv_2308_01858/SylowTwoDecomposition.lean`, `Papers/arxiv_2308_01858/Characterization.lean` | `IsSylowTwoExponents`, `exists_sylowTwoExponents`, `isMagic_three_iff_of_isPGroup_two`, `isMagic_three_iff_of_even_not_isPGroup_two`, `isMagic_three_fg_abelian_characterization`, `isMagic_three_fg_abelian_iff` |
| Proposition 4.1 (`prp:naprimedivisor`) | `Papers/arxiv_2308_01858/Nonabelian.lean` | `isMagic_three_of_prime_dvd_card`, `isMagic_three_of_odd_prime_sq_dvd_card`, `isMagic_three_of_prime_or_odd_prime_sq_dvd_card` |
| Example 4.2 (`ex:c7c3`) | `Papers/arxiv_2308_01858/Nonabelian.lean` | `mulByFourAut`, `c7c3Action`, `c7c3Action_injective`, `c7c3Square`, `isMagicSquareWith_c7c3Square`, `isMagic_c7c3_canonical`, `isMagic_c7c3_of_injective`, `not_comm_c7c3`, `card_c7c3`, `not_covered_by_prime_divisor_criteria_21` |

## Source Notes

See `## Formalization Notes` for a minor typographical note on the odd-order witness matrix printed in the proof of Proposition 2.7 (`arXiv:2308.01858v1`).
