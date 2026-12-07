# Fermat's Last Theorem for Regular Primes (Short Paper)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of
*Fermat's Last Theorem for regular primes (short paper)* by Alex J. Best, Christopher Birkbeck,
Riccardo Brasca, and Eric Rodriguez Boidi (`arXiv:2305.08955v2`,
https://arxiv.org/abs/2305.08955).

## Formalization Notes

1. **Section 5, Theorem 4 (`main.tex:239-241`)**:
   The informal statement reads *"Let $p$ be a regular prime and let $u \in \mathbb{Z}[\zeta_p]^\times$. If $u \equiv a \bmod p$ for some $a \in \mathbb{Z}$, then there exists $v \in \mathbb{Z}[\zeta_p]^\times$ such that $u = v^p$."* It omits the hypothesis $p \neq 2$, even though Section 3 (lines 212–219) explicitly defines regularity for all primes $p$ and formalizes that $p = 2$ is a regular prime (`isRegularPrime_two`).
   - **Counterexample**: At $p = 2$, $K = \mathbb{Q}(\zeta_2) = \mathbb{Q}$ has $\mathcal{O}_K^\times = \{\pm 1\}$, and $u = -1$ is congruent to $-1 \in \mathbb{Z}$ modulo $2$, yet $-1$ is not a square in $\mathcal{O}_K^\times = (\mathbb{Z}[\zeta_2])^\times$ (nor in $\mathbb{Q}$).
   - **Formalization**: `Papers.arxiv_2305_08955.not_kummers_lemma_two` records the $p = 2$ witness (`IsRegularPrime 2` together with $u = -1$), `Papers.arxiv_2305_08955.not_kummers_lemma_unrestricted` disproves the unrestricted universal statement without $p \neq 2$, and `Papers.arxiv_2305_08955.kummers_lemma` formalizes the sharp statement under the added hypothesis `hp2 : p ≠ 2`.

## Source & Attribution

- **Title**: *Fermat's Last Theorem for regular primes* (compiled title in `main.tex`: *Fermat's Last Theorem for regular primes (short paper)*)
- **Author(s)**: Alex J. Best, Christopher Birkbeck, Riccardo Brasca, Eric Rodriguez Boidi
- **Copyright**: Copyright © 2023 Alexander J. Best, Christopher Birkbeck, Riccardo Brasca and Eric Rodriguez Boidi (`\Copyright{Alexander J. Best, Christopher Birkbeck, Riccardo Brasca and Eric Rodriguez Boidi}`)
- **Source**: https://arxiv.org/abs/2305.08955 (`arXiv:2305.08955v2`); published in *14th International Conference on Interactive Theorem Proving (ITP 2023)*, LIPIcs Vol. 268, Article No. 36 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, lemma, theorem, and code listing in the compiled source `main.tex` (`arXiv:2305.08955v2`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2305_08955`, with one minor repairable discrepancy in Section 5, Theorem 4 documented in `## Formalization Notes`:

- **Section 1 (Introduction)**:
  - Reduction of Fermat's Last Theorem to odd prime exponents (`fermatLastTheorem_iff_odd_primes`) and the $p = 3$ case (`fermatLastTheoremThree`, `fermatLastTheoremThree_int`).
  - Theorem 1 (`kummer_theorem` and `fermatLastTheoremFor_of_isRegularPrime`): Fermat's Last Theorem for odd regular primes $p \neq 2$, proved by splitting into Case I (`case_one`) and Case II (`case_two`).
  - Theorem 2 (`case_one`, `main.tex:118-120`): Case I of Fermat's Last Theorem for odd regular primes with $\gcd(xyz, p) = 1$.
  - Case II (`case_two`, `caseII`, `caseII_coprime`, `caseII_coprime_dvd_right`, and cyclotomic infinite descent `caseII_cyclotomic_descent` in $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$).
- **Section 2 (Cyclotomic fields)**:
  - Display factorization $x^p + y^p = \prod_{i=0}^{p-1} (x + \zeta^i y)$ (`pow_add_pow_eq_prod_add_zeta_pow_mul`, `pow_add_pow_eq_prod_add_mul_zeta_pow`, `pow_sub_pow_eq_prod_sub_zeta_pow_mul`).
  - Listing 1 (`is_cyclotomic_extension`, `isCyclotomicExtension_pnat_iff`), Listing 2 (`cyclotomic_field`, `cyclotomicField_isCyclotomicExtension`, `cyclotomicExtensionAlgEquiv`, `numberField_of_isCyclotomicExtension`), and the ring of integers $\mathcal{O}_{\mathbb{Q}(\zeta_{p^k})} = \mathbb{Z}[\zeta_{p^k}]$ (`isIntegralClosure_adjoin_singleton_prime_pow`, `cyclotomicRing_isIntegralClosure_prime_pow`).
  - Listing 3 (`discr_prime_pow`, `discr_prime_pow_nat`, `discr_odd_prime`): discriminant of the power basis of $\mathbb{Q}(\zeta_{p^k})$.
- **Section 3 (About the proof of case I)**:
  - Characteristic-zero $\mathbb{Q}$-algebra diamond (`ratAlgebra_cyclotomicField_eq`) and Listing 4 (`coe_coe_inv`: `coe_coe_inv`).
  - Complex conjugation (`galConj`, `galConjRingOfIntegers`), totally real cyclotomic elements (`IsGalConjReal`, `isGalConjReal_iff_mem_maximalRealSubfield`), Lemma 3 and Listing 5 (`unit_lemma_gal_conj`, `unit_lemma_gal_conj_nat`).
  - Listing 6 (`caseI`, `caseI_coprime_of_five_le`, `exists_real_unit_mul_zeta_pow_mul_pow_of_caseI`, `zmodCast_eq_of_real_unit_mul_zeta_pow_mul_pow`, and supporting ideal/power-basis lemmas).
  - Listing 7 (`IsRegularNumber`, `IsRegularPrime`) and regularity of $p = 2, 3, 5$ (`isRegularPrime_two`, `isRegularPrime_three`, `isRegularPrime_five`).
- **Section 4 (Integration to *mathlib*)**:
  - Narrative discussion of upstream *mathlib* integration (no new theorem statements).
- **Section 5 (Future work)**:
  - Theorem 4 (`kummers_lemma`, `main.tex:239-241`): Kummer's lemma for odd regular primes $p \neq 2$ (if $u \in \mathcal{O}_K^\times$ is congruent to a rational integer modulo $p$, then $u = v^p$ for some $v \in \mathcal{O}_K^\times$), proved via the norm congruence $u^{p-1} \equiv 1 \pmod{(\zeta_p - 1)^p}$, unramified Kummer theory (`PaperLib.NumberTheory.ModularityLifting.KummerExtension`), and Artin reciprocity.
  - Because Theorem 4 in `main.tex:239-241` omits $p \neq 2$ even though Section 3 proves $p = 2$ is regular, `not_kummers_lemma_two` and `not_kummers_lemma_unrestricted` provide an explicit counterexample ($p = 2$, $u = -1$) disproving the unrestricted statement; see `## Formalization Notes`.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2305_08955/Cyclotomic.lean`](Papers/arxiv_2305_08955/Cyclotomic.lean) | Sections 2 & 3 | Display factorization, Listings 1–3 (`is_cyclotomic_extension`, `cyclotomic_field`, `discr_prime_pow`), $\mathbb{Z}[\zeta_{p^k}]$, $\mathbb{Q}$-algebra coherence, and Listing 4 (`coe_coe_inv`) |
| [`Papers/arxiv_2305_08955/Units.lean`](Papers/arxiv_2305_08955/Units.lean) | Section 3 | Complex conjugation, real elements, Lemma 3 / Listing 5 (`unit_lemma_gal_conj`), Listing 7 (`IsRegularNumber`, `IsRegularPrime`), and $p = 2, 3, 5$ |
| [`Papers/arxiv_2305_08955/CaseIFactors.lean`](Papers/arxiv_2305_08955/CaseIFactors.lean) | Section 3 | Coprime ideal $p$-th power extraction, pairwise coprimality of $a + \zeta^i b$, $\alpha^p \equiv m \pmod{p}$, and power-basis congruence |
| [`Papers/arxiv_2305_08955/CaseI.lean`](Papers/arxiv_2305_08955/CaseI.lean) | Sections 1 & 3 | Reduction of FLT to odd primes, $p = 3$ FLT, Listing 6 (`caseI`), and Theorem 2 (`case_one`) |
| [`Papers/arxiv_2305_08955/KummersLemma.lean`](Papers/arxiv_2305_08955/KummersLemma.lean) | Section 5 | Norm congruence modulo $(\zeta_p - 1)^p$, unramified Kummer extension via Artin reciprocity, Theorem 4 (`kummers_lemma`), and $p = 2$ counterexamples |
| [`Papers/arxiv_2305_08955/CaseIIDescent.lean`](Papers/arxiv_2305_08955/CaseIIDescent.lean) | Section 1 | Congruence and divisibility helpers in $\mathbb{Z}[\zeta_p]$, shifting, and pairwise-coprime quotient factorization for Case II |
| [`Papers/arxiv_2305_08955/CaseII.lean`](Papers/arxiv_2305_08955/CaseII.lean) | Section 1 | Cyclotomic infinite descent (`caseII_cyclotomic_descent`), Case II (`caseII`, `case_two`), and Theorem 1 (`kummer_theorem`, `fermatLastTheoremFor_of_isRegularPrime`) |
