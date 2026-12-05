# Formalization of `arXiv:2310.11768v2`

## Source & Attribution

- **Title**: *On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$*
- **Author(s)**: Param Parekh, Paavan Parekh, Sourav Deb, Manish K Gupta
- **Copyright**: Copyright © 2023 Param Parekh, Paavan Parekh, Sourav Deb, Manish K Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.11768 (`arXiv:2310.11768v2`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all** mathematical definitions, constructions, lemmas, theorems, open-problem cases, examples, and computational tables in `main-25July.tex` (`arXiv:2310.11768v2`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- In addition to proving every compiled definition, lemma, theorem, example, and computational table of `arXiv:2310.11768v2`, all six cases of Open Problem  (including $\mathbb{Z}_{2^m}$, $\mathbb{Z}_{3^m}$, and arbitrary composite $n \ge 1$) are proved unconditionally without additional axioms or unproved hypotheses.
- For Theorem  (the finite-field class count $2q + 3 + \left(\frac{-4}{q}\right) + 2\left(\frac{-3}{q}\right)$), the odd-characteristic case (`(2 : F) ≠ 0`) is proved directly with Mathlib's `jacobiSym`, and the characteristic-agnostic statement holding in all characteristics (including $q = 2^m$) uses the Kronecker symbol `TauCeti.kroneckerSym`, matching the cited convention of Schoof (1987, Proposition 5.7) where $\left(\frac{-4}{2^m}\right) = 0$ and $\left(\frac{-3}{2^m}\right) = (-1)^m$.
- In `v2`, the authors corrected the closed-form formula for $\Delta^0(p^m)$ in Theorem  (`main-25July.tex:1223-1230`) and updated Table  (`main-25July.tex:1259-1274`) to include $5^7$ and $7^7$; both exact `v2` display formulas (`deltaZeroCount_prime_pow_v2_step1`, `deltaZeroCount_prime_pow_v2`) and all six entries of Table  (`nsredLB_v2_table`) are verified here.
- See [Formalization Notes](#formalization-notes) for two boundary-case discrepancies in Section 4 ( when $p \mid k$ and  at $a = 0$ when $k \nmid m$), together with compiling counterexamples and exact sharp repairs.

## Module Map

- `Papers/arxiv_2310_11768.lean`: Root umbrella module importing all submodules below.
- `Papers/arxiv_2310_11768/Basic.lean`: Core counting functions $N_r$, $N_g$, $C_r$, $C_g$, orbit sizes, `shortEllipticEquivPair`, short normal form rigidity (`2, 3 ∈ Rˣ`), uniform orbit-stabilizer formulas, and Chinese Remainder Theorem (CRT) multiplicativity over `ZMod.prodEquivPi` and `ZMod.equivPi`.
- `Papers/arxiv_2310_11768/FiniteFieldReduced.lean`: Section 3.1 reduced Weierstrass classification over finite fields with `2, 3 ≠ 0` (, , automorphism group orders `{2, 4, 6}`, ).
- `Papers/arxiv_2310_11768/FiniteFieldCharTwo.lean`: Characteristic-2 generalized curve count $q^5 - q^4$ and orbit-counting isomorphism class counts ($2q + 5$ for $q \equiv 1 \pmod 3$, $2q + 1$ for $q \equiv 2 \pmod 3$).
- `Papers/arxiv_2310_11768/FiniteFieldCharThree.lean`: Characteristic-3 generalized curve count $q^5 - q^4$ and orbit-counting isomorphism class counts ($2q + 4$ for $q \equiv 1 \pmod 4$, $2q + 2$ for $q \equiv 3 \pmod 4$).
- `Papers/arxiv_2310_11768/FiniteFieldGeneralized.lean`: Section 3.2 unified finite-field theorems ( in all characteristics, ,  via `TauCeti.kroneckerSym` and `jacobiSym`).
- `Papers/arxiv_2310_11768/PrimeResidues.lean`: Section 4 primitive-root characterization (`isPrimitiveRootMod`, `exists_isPrimitiveRootMod_iff`), power residue sets $A^k_u(n)$ and `isPowerResidue`, general Euler's criterion and unit multiplicities over cyclic $(\mathbb{Z}_n)^\times$, and prime-modulus specializations.
- `Papers/arxiv_2310_11768/PrimePowerResidues.lean`: Modulo-$p^m$ power residue classes, quadratic/cubic/sixth residue counts and multiplicities, zero-power fibers and CRT multiplicativity, and Example  (Tables –) over $\mathbb{Z}_{25}$ and $\mathbb{Z}_{3125}$.
- `Papers/arxiv_2310_11768/PrimePowerCriteria.lean`: Section 4 prime-power lifting, fiber multiplicity recursion, Case-1 counterexample and sharp repair for Theorem , unconditional $k$-th power residue count, and Case-1 counterexamples and sharp repairs for Lemma .
- `Papers/arxiv_2310_11768/ZModReduced.lean`: Section 5.1 reduced curve and class counts over $\mathbb{Z}_n$ (, ,  including automorphism-group CRT multiplicativity, , , ).
- `Papers/arxiv_2310_11768/ZModReducedTables.lean`: All 19 exact entries of Tables  and .
- `Papers/arxiv_2310_11768/ZModDeltaBound.lean`: Upper bound Theorem , exact prime-power count $\Delta^0(p^m)$ including both `v2` display formulas (`deltaZeroCount_prime_pow_v2_step1`, `deltaZeroCount_prime_pow_v2`), and all 6 entries of Table  (`nsredLB_v2_table`).
- `Papers/arxiv_2310_11768/ZModTwoThreeAut.lean`: Classification of Weierstrass automorphisms over $\mathbb{Z}_{2^m}$ and $\mathbb{Z}_{3^m}$ ($m \ge 2$), proving $|\mathrm{Aut}(W)| = 2$ for every elliptic Weierstrass curve over these prime powers.
- `Papers/arxiv_2310_11768/ZModGeneralized.lean`: Section 5.2 generalized curve counts $N_g(\mathbb{Z}_{p^m}) = \phi(p^{5m})$ and $N_g(\mathbb{Z}_n) = \prod N_g(\mathbb{Z}_{p_i^{e_i}}) = \phi(n^5)$, orbit size , and complete unconditional proof of all six cases of Open Problem  including $\mathbb{Z}_{2^m}$, $\mathbb{Z}_{3^m}$, and general composite $n \ge 1$.
- `Papers/arxiv_2310_11768/ZModGeneralizedTables.lean`: All 19 exact values of Tables  and  ($2 \le n \le 20$) and complete verification of all 12 class leaders over $\mathbb{Z}_5$ in Table .

## Source Correspondence Summary

| Source Item | Location (`main-25July.tex`) | Primary Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2 definitions | `130-185` | `numReducedCurves`, `numGeneralizedCurves`, `numReducedClasses`, `numGeneralizedClasses`, `numIsomReducedCurves`, `numIsomGeneralizedCurves` |
| Theorem  | `196-199` | `numReducedCurves_finiteField` |
| Theorem  | `206-209` | `numIsomReducedCurves_eq`, `numIsomReducedCurves_finiteField_eq` |
| Theorem  | `211-223` | `numReducedClasses_finiteField` |
| Theorem  | `229-307` | `numGeneralizedCurves_finiteField` |
| Theorem  | `309-315` | `numIsomGeneralizedCurves_finiteField_eq` |
| Theorem  | `317-320` | `numGeneralizedClasses_finiteField_kronecker`, `numGeneralizedClasses_finiteField_jacobi` |
| Section 4 definitions | `331-353` | `isPrimitiveRootMod`, `exists_isPrimitiveRootMod_iff`, `isSquare_zmod_five_iff`, `isPowerResidue`, `powerResidueSet` |
| Example , Tables – | `357-428` | `powerResidueSet_two_25_zero`, `zmod25_qr_table`, `natCard_powerResidueClass_two_5_2_one`, `natCard_powerResidueClass_two_5_5_*`, `natCard_powerResidueSet_two_3125_class_*` |
| Lemma  | `433-448` | `exists_pow_eq_iff_pow_div_gcd_eq_one_of_isCyclic`, `isPowerResidue_iff_pow_div_gcd_eq_one_of_isCyclic`, `card_filter_isUnit_and_isPowerResidue_of_isCyclic` |
| Lemma  | `451-455` | `natCard_powerResidueSet_of_isCyclic`, `card_filter_pow_eq_gcd_of_isCyclic` |
| Lemma  & remark | `468-478` | `isPowerResidue_mul_pow_prime_pow`, `dvd_padicValNat_of_isPowerResidue_prime_pow`, `isUnit_of_isPowerResidue_of_le` |
| Theorem  | `480-507` | `natCard_powerResidueSet_mul_pow_prime_pow`, `card_filter_pow_mul_pow_prime_pow` |
| Lemma  | `509-524` | `natCard_powerResidueSet_zero_prime_pow`, `natCard_powerResidueSet_two_zero_prime_pow`, `natCard_powerResidueSet_three_zero_prime_pow` |
| Theorem  & QR/CR corollaries | `525-554` | `occkth_counterexample_zmod_81`, `natCard_powerResidueSet_prime_pow_general`, `natCard_powerResidueSet_prime_pow_of_not_dvd`, `natCard_powerResidueSet_two_of_mem_class`, `natCard_powerResidueSet_three_*` |
| Lemma  & 6th-residue examples | `557-575` | `card_filter_isPowerResidue_prime_pow_general`, `natCard_isPowerResidue_prime_pow_general`, `card_filter_isSquare_and_cube_prime_pow_*` |
| Lemma  | `577-590` | `egec_counterexample_zero_zmod_five`, `egec_counterexample_zero_zmod_125`, `gcd_val_prime_pow_eq`, `isPowerResidue_prime_pow_iff_egec`, `isPowerResidue_prime_pow_iff_egec_all` |
| Theorem  | `741-752` | `numIsomReducedCurves_zmod_eq` |
| Theorem  | `813-857` | `numReducedCurves_zmod_prime_pow_eq_sub`, `numReducedCurves_zmod_prime_pow` |
| Theorem  | `1006-1072` | `card_autGroup_zmod_eq_prod_primeFactors`, `numIsomReducedCurves_zmod_eq_prod_primeFactors`, `numReducedCurves_zmod_eq_prod_and_totient_sq` |
| Theorem , Eq. , Table  | `1195-1274` | `numReducedCurves_le_upperBoundReducedCurves`, `deltaZeroCount_prime_pow`, `deltaZeroCount_prime_pow_v2_step1`, `deltaZeroCount_prime_pow_v2`, `nsredLB_v2_table` |
| Theorem , Eq.  | `1304-1436` | `sum_div_natCard_autGroup_zmod_prime_pow`, `numReducedClasses_zmod_prime_pow` |
| Theorem  | `1682-1763` | `numReducedClasses_zmod_eq_prod_primeFactors_of_odd`, `numReducedClasses_zmod_eq_prod_formula` |
| Theorem  | `1823-1843` | `numGeneralizedCurves_zmod_prime_pow_eq_sub`, `numGeneralizedCurves_zmod_prime_pow` |
| Theorem  | `1845-1851` | `numGeneralizedCurves_zmod_eq_prod_and_totient_pow_five`, `numGeneralizedCurves_zmod_eq_totient_pow_five` |
| Theorem  | `1854-1862` | `numIsomGeneralizedCurves_zmod_eq` |
| Open Problem  (Cases 1–6) | `1864-1881` | `numGeneralizedClasses_zmod_prime`, `numGeneralizedClasses_zmod_prime_pow_of_coprime_six`, `numGeneralizedClasses_zmod_two_pow`, `numGeneralizedClasses_zmod_three_pow`, `numGeneralizedClasses_zmod_eq_numReducedClasses_of_coprime_six`, `numGeneralizedClasses_zmod_eq_prod_formula` |
| Tables ,  | `1962-2023` | `numReducedCurves_nsred_table`, `numReducedClasses_icred_table` |
| Tables , ,  | `2169-2326` | `numGeneralizedCurves_nsgen_table`, `numGeneralizedClasses_icgen_table`, `icz4Table_verified`, `icz4Leaders_bijective_quotient` |

## Formalization Notes

This section records two boundary-case statement discrepancies identified during the Lean 4 formalization of `main-25July.tex` (`arXiv:2310.11768v2`, Param Parekh, Paavan Parekh, Sourav Deb, and Manish K Gupta, *"On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$"*). Both are repairable boundary issues (Case 1) with compiling counterexamples and exact sharp repairs; all downstream elliptic-curve classification results in Section 5 remain completely valid.

### 1. Theorem : Missing Exponent Reduction When $p \mid k$

- **Compiled location**: `main-25July.tex` (`arXiv:2310.11768v2`), Section 4, Theorem  and its proof, lines 525–548.
- **Statement in source**: For an odd prime $p$, $m \ge 1$, $k \ge 2$, and a nonzero $k$-th power residue $a \in \mathbb{Z}_{p^m}$ in class $[i]$ ($\gcd(a, p^m) = p^{k(i-1)}$, $1 \le i \le \lfloor (m-1)/k \rfloor + 1$), the source states that the multiplicity of $a$ is $\gcd(k, \phi(p^m)) \cdot p^{(i-1)(k-1)}$.
- **Discrepancy**: Iterating the recursion $\Omega(i, p^m) = p^{k-1} \Omega(i-1, p^{m-k})$ $(i - 1)$ times reduces the base modulus from $p^m$ to $p^{m - k(i-1)}$, yielding base term $\Omega(1, p^{m - k(i-1)}) = \gcd(k, \phi(p^{m - k(i-1)}))$ rather than $\Omega(1, p^m) = \gcd(k, \phi(p^m))$ (line 543). When $p \nmid k$ (including the paper's quadratic and cubic applications for $p > 3$), both $\gcd$ values equal $\gcd(k, p - 1)$ and the formula holds verbatim; when $p \mid k$ and $i \ge 2$, the exponent drop can strictly decrease the $\gcd$.
- **Counterexample**: `Papers.arxiv_2310_11768.occkth_counterexample_zmod_81` (`Papers/arxiv_2310_11768/PrimePowerCriteria.lean`) proves under all hypotheses of Theorem  that at $p = 3$, $m = 4$, $k = 3$, $i = 2$, the element $a = 27 \in \mathbb{Z}_{81}$ lies in class $[2]$ ($\gcd(27, 81) = 3^{3(2-1)}$) with exact multiplicity $|A^3_{27}(81)| = 9 \ne 27 = \gcd(3, \phi(81)) \cdot 3^{(2-1)(3-1)}$.
- **Sharp repair**: `Papers.arxiv_2310_11768.natCard_powerResidueSet_prime_pow_general` proves the exact unconditional formula
  $$|A^k_a(p^m)| = \gcd\!\bigl(k,\, \phi(p^{m - k(i-1)})\bigr) \cdot p^{(i-1)(k-1)}$$
  for every odd prime $p$, $m \ge 1$, $k \ge 1$, and $1 \le i \le \lfloor (m-1)/k \rfloor + 1$, and `Papers.arxiv_2310_11768.natCard_powerResidueSet_prime_pow_of_not_dvd` recovers the source's exact expression $\gcd(k, \phi(p^m)) \cdot p^{(i-1)(k-1)}$ whenever $p \nmid k$.

### 2. Lemma : Zero Element $a = 0$ When $k \nmid m$

- **Compiled location**: `main-25July.tex` (`arXiv:2310.11768v2`), Section 4, Lemma , lines 577–590.
- **Statement in source**: Stated for all $a \in \mathbb{Z}_{p^m}$ "including units and non units": writing $\gcd(a, p^m) = p^s$ and $a = \gamma p^s$, the congruence $x^k \equiv a \pmod{p^m}$ ($k \ge 2$) has a solution if and only if $s \equiv 0 \pmod k$ and $\gamma^{\phi(p^{m-s}) / \gcd(k, \phi(p^{m-s}))} \equiv 1 \pmod{p^{m-s}}$.
- **Discrepancy**: For $a = 0$ (which is a non-unit in $\mathbb{Z}_{p^m}$ and always a $k$-th power residue since $0^k = 0$), $\gcd(0, p^m) = p^m$ gives $s = m$. Whenever $k \nmid m$, the necessary condition $s \equiv 0 \pmod k$ fails.
- **Counterexamples**: `Papers.arxiv_2310_11768.egec_counterexample_zero_zmod_five` ($p = 5, m = 1, k = 2, a = 0$) and `Papers.arxiv_2310_11768.egec_counterexample_zero_zmod_125` ($p = 5, m = 3, k = 2, a = 0$) in `Papers/arxiv_2310_11768/PrimePowerCriteria.lean` prove under all hypotheses of Lemma  that $0$ is a quadratic residue while $\gcd(0, 5^m) = 5^m$ with $2 \nmid m$.
- **Sharp repair**: `Papers.arxiv_2310_11768.isPowerResidue_prime_pow_iff_egec` proves the exact equivalence of Lemma  for every nonzero $a \in \mathbb{Z}_{p^m}$ (odd prime $p$, $m \ge 1$, $k \ge 1$), and `Papers.arxiv_2310_11768.isPowerResidue_prime_pow_iff_egec_all` proves the complete criterion for all $a \in \mathbb{Z}_{p^m}$ by separating the $a = 0$ case.
