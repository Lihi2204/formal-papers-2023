# On Power Basis of a Class of Number Fields (`arXiv:2303.03138`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On power basis of a class of number fields*
- **Author(s)**: Anuj Jakhar, Sumandeep Kaur, Surender Kumar
- **Copyright**: Copyright © 2023 Anuj Jakhar, Sumandeep Kaur, Surender Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.03138 (`arXiv:2303.03138v1`, submitted 2023-03-06, staged in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and examples in the compiled paper
(`main.tex`, `arXiv:2303.03138v1`) are formalized faithfully in Lean 4
inside `namespace Papers.arxiv_2303_03138` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
and foundational theorems—in particular `NumberField`, `NumberField.RingOfIntegers` (`𝓞 K`),
`NumberField.discr`, `AdjoinRoot`, `Polynomial.resultant`, `Polynomial.discr`,
`TauCeti.NumberField.IntegralPrimitiveElement`, `PowerBasis.ofAdjoinEqTop'`,
`NumberField.padicValNat_discr_eq_sum_tame`, `Polynomial.resultant_eq_pow_mul_resultant_rem`,
`Polynomial.resultant_eq_pow_mul_prod_eval`, `Polynomial.trinomial_comp_X_pow_prime_pow`, and
`Polynomial.irreducible_map_rat_of_dumas`.
Where the source paper contains minor sign, formula, or hypothesis discrepancies (recorded under
`## Formalization Notes` below), both the sharp repaired theorems and compiling Lean counterexamples
plus explicit refutation theorems on genuine number-field and polynomial carriers are included.

## Formalization Notes

The following four discrepancies were identified in `main.tex`
(`arXiv:2303.03138`) during formalization. In each case, the sharp repaired theorem and all
downstream results are formalized, together with compiling counterexamples and explicit refutations
(`¬ (...)`) of the literal printed statements in [`ErrataCounterexamples.lean`](Papers/arxiv_2303_03138/ErrataCounterexamples.lean).

1. **Theorem 1.1, Condition (3) (`main.tex:327`, proof `main.tex:473–480`; inherited by Corollary 1.2 at `main.tex:335` and Corollary 1.6 at `main.tex:359`)**:
   Under the standing assumption $b^2 = 4ac$, if a prime $p$ satisfies $p \nmid a$ and $p \mid c$,
   then $p \mid b$ and $p^2 \mid b^2 = 4ac$, which forces $p^2 \mid c$ for both odd $p$ and $p = 2$.
   Consequently, in Dedekind's criterion for $f(x) = x^2(x^{n-2} + a) + bx + c$, the remainder
   polynomial $M(x)$ has constant term divisible by $p$, so $x$ divides both $\overline{M}(x)$ and
   $\bar{f}(x)$ (with multiplicity at least $2$), forcing $p \mid [\mathbb{Z}_K : \mathbb{Z}[\theta]]$
   even when $l = v_p(n - 2) \ge 1$ and the paper's subcases (I) or (II) hold.
   - *Counterexample & refutations*: $f(x) = x^5 + x^2 + 6x + 9$ ($a = 1, b = 6, c = 9, n = 5$) and
     $p = 3$, where $f$ is irreducible over $\mathbb{Q}$, $b^2 = 4ac$, $3 \mid D_f = 3^8 \cdot 3121$,
     $l = 1$, $3 \mid a_1 = 0$, and $3 \nmid b_1 = 2$, yet $3 \mid [\mathcal{O}_K : \mathbb{Z}[\theta]]$.
     Formalized in `erratum1_counterexample`, `printed_theorem1_1_false`,
     `printed_corollary1_2_false`, and `printed_corollary1_6_false`
     ([`ErrataCounterexamples.lean`](Papers/arxiv_2303_03138/ErrataCounterexamples.lean)).
   - *Repaired formalization*: in `SatisfiesIndexCondition` ([`IndexCriterion.lean`](Papers/arxiv_2303_03138/IndexCriterion.lean))
     and `not_dvd_index_iff_conditions` ([`MainTheorems.lean`](Papers/arxiv_2303_03138/MainTheorems.lean)), the branch
     $p \nmid a \land p \mid c$ evaluates to `False`, and `index_eq_one_iff_conditions`,
     `adjoin_eq_top_iff_conditions`, and `natAbs_discr_eq_prod` use this sharp condition.

2. **Corollary 1.4 (`main.tex:349`)**:
   Corollary 1.4 is stated for a monic polynomial $f(x) = x^n + ax^2 + bx + c \in \mathbb{Z}[x]$
   without explicitly repeating the standing quadrinomial assumptions $n \ge 3$ and $b^2 = 4ac$.
   Without $b^2 = 4ac$, $p = 2$ can divide $D_f$ without dividing $a$, and
   $\mathbb{Z}_K = \mathbb{Z}[\theta]$ can hold even when $2^2 \mid D_f$.
   - *Counterexample & refutation*: $f(x) = x^3 + 11x^2 - 11x - 11$ ($a = 11, b = -11, c = -11, n = 3$)
     is irreducible over $\mathbb{Q}$ (Eisenstein at $p = 11$), $c \ne \pm 1$ is squarefree, $a, b, c$
     have the same prime divisor $\{11\}$, $c \equiv 1 \pmod 4$, and $\mathcal{O}_K = \mathbb{Z}[\theta]$,
     yet $D_f = 2^2 \cdot 5 \cdot 11^2 \cdot 41$ satisfies $2 \mid D_f$, $2 \nmid a$, and $2^2 \mid D_f$.
     Formalized in `erratum2_counterexample` and `printed_corollary1_4_false`
     ([`ErrataCounterexamples.lean`](Papers/arxiv_2303_03138/ErrataCounterexamples.lean)).
   - *Repaired formalization*: `adjoin_eq_top_of_same_prime_factors_iff`
     ([`Corollaries.lean`](Papers/arxiv_2303_03138/Corollaries.lean)) includes `hn : 3 ≤ n` and `hb : b ^ 2 = 4 * a * c`
     (and omits the redundant `c ≠ ±1` and `2 ∣ c ∨ a ≡ 1 (mod 4) ∨ c ≡ 1 (mod 4)` hypotheses,
     which follow directly from `b^2 = 4ac` and equal prime divisors via
     `same_prime_factors_implies_paper_hyps`).

3. **Lemma 2.1(2)–(3) (`main.tex:366, 368`)**:
   Under the standard Sylvester resultant convention (`Polynomial.resultant`, matching Section 2,
   Eq. (2.1), $D_f = (-1)^{n(n-1)/2} R(f', f)$), Lemma 2.1(2) omits the sign factor
   $(-1)^{n(m - k)}$ in $R(f, g) = (-1)^{n(m - k)} b_n^{m - k} R(r, g)$, and Lemma 2.1(3) omits
   $(-1)^{mn}$ in $R(f, g) = (-1)^{mn} b_n^m \prod_{i=1}^n f(\gamma_i)$ (whereas under the
   transposed convention $R_{\text{alt}}(f, g) = (-1)^{mn} R(f, g)$ both identities hold without
   the extra signs).
   - *Counterexample & refutations*: $f(x) = x^3$, $g(x) = x - 2$, $q(x) = x^2 + 2x + 4$, $r(x) = 8$
     satisfies $f = gq + r$, $\deg r < \deg g$, and $g$ splits, yet $R(f, g) = -8$ whereas
     $b_1^{3 - 0} R(r, g) = 8$ and $b_1^3 f(2) = 8$. Formalized in `erratum3_counterexample`,
     `printed_lemma2_1_2_false`, `printed_lemma2_1_3_false`, and `printed_lemma2_1_false`
     ([`ErrataCounterexamples.lean`](Papers/arxiv_2303_03138/ErrataCounterexamples.lean)).
   - *Repaired formalization*: `resultant_eq_pow_mul_resultant_rem` includes
     `(-1) ^ (g.natDegree * (f.natDegree - r.natDegree))` and `resultant_eq_pow_mul_prod_eval`
     includes `(-1) ^ (f.natDegree * g.natDegree)` ([`Quadrinomial.lean`](Papers/arxiv_2303_03138/Quadrinomial.lean)).

4. **Section 2, Lemma 2.2(1), Eq. (2.2) (`main.tex:382`, proof `main.tex:388–391`) and Section 4, Example 4.2 (`main.tex:534`)**:
   - In Section 2, Lemma 2.2(1), Eq. (2.2) writes
     $D_f = (-1)^{n(n - 1)/2}\left[n^n (-c)^{n - 1} - 4(n - 2)^{n - 2}(b / 2)^n\right]$,
     whereas in Section 4, Example 4.2 (the specialization $a = c$, $b = 2c$) the paper writes
     $D_f = (-1)^{n(n - 1)/2} c^{n - 1}\left[(-1)^{n - 1} n^n - 4(n - 2)^{n - 2} c\right]$.
     Both discriminant formulas have the wrong relative sign when $n$ is even; the exact identities
     are $D_f = (-1)^{n(n - 1)/2}\left[n^n c^{n - 1} + (-1)^n \cdot 4(n - 2)^{n - 2}(b / 2)^n\right]$
     in Lemma 2.2(1) / Eq. (2.2), and
     $D_f = (-1)^{n(n - 1)/2} c^{n - 1}\left[n^n + (-1)^n \cdot 4(n - 2)^{n - 2} c\right]$
     in Example 4.2.
   - In Section 4, Example 4.2, the monogenicity equivalence for $f(x) = x^n + c(x^2 + 2x + 1)$ with
     $c \equiv 1 \pmod 4$ is stated as "$p^2 \nmid D_f$ for each prime $p \mid D_f$ with $p \nmid c$",
     omitting the restriction $p \ne 2$ (which holds automatically for $n = 5$ when $c$ is odd,
     since $D_f$ is then odd, but fails for even $n$ where $2 \mid b = 2c$ and $2^n \mid D_f$).
   - *Counterexamples & refutations*: for $f(x) = x^4 + x^2 + 2x + 1$ ($n = 4$), $D_f = 272$ rather than
     $-272$; for $f(x) = x^4 + 5x^2 + 10x + 5$ ($n = 4, c = 5 \equiv 1 \pmod 4$), $2 \nmid c$ and
     $2^2 \mid D_f = 2^4 \cdot 3 \cdot 5^3 \cdot 7$, yet $\mathcal{O}_K = \mathbb{Z}[\theta]$.
     Formalized in `erratum4_counterexample`, `printed_lemma2_2_1_false`, `printed_example2_discr_false`,
     `printed_example2_monogenicity_false`, and `printed_example2_false`
     ([`ErrataCounterexamples.lean`](Papers/arxiv_2303_03138/ErrataCounterexamples.lean)).
   - *Repaired formalization*: `discr_quadrinomial` ([`Quadrinomial.lean`](Papers/arxiv_2303_03138/Quadrinomial.lean)),
     `example2_discr`, `example2_adjoin_eq_top_iff`, and `example2_n5_adjoin_eq_top_iff`
     ([`WorkedExamples.lean`](Papers/arxiv_2303_03138/WorkedExamples.lean)).

## Section-to-Module Mapping

| Paper Reference | Description | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 2, Lemma 2.1 | Resultant swap, division-with-remainder identity (repaired), and root-product formula (repaired) | [`Quadrinomial.lean`](Papers/arxiv_2303_03138/Quadrinomial.lean) | `resultant_swap`, `resultant_eq_pow_mul_resultant_rem`, `resultant_eq_pow_mul_prod_eval` |
| Section 2, Eq. (2.1), Lemma 2.2 & Eq. (2.2) | Discriminant-resultant identity, quadrinomial discriminant `D_f` (repaired), and root congruence modulo `p^2` | [`Quadrinomial.lean`](Papers/arxiv_2303_03138/Quadrinomial.lean) | `discr_eq_neg_one_pow_mul_resultant_deriv`, `discr_quadrinomial`, `dvd_sq_discr_quadrinomial_iff`, `dvd_sq_discr_quadrinomial_iff_eval_zmod` |
| Section 2, Lemma 2.3 | Binary modulo-2 coprimality criterion for `(a + a^2)/2 x^2 + (ac + b/2) x + (c + c^2)/2` | [`Preliminaries.lean`](Papers/arxiv_2303_03138/Preliminaries.lean) | `modTwoAuxPoly`, `isCoprime_mod_two_aux` |
| Section 2, Theorem 2.4 | Dedekind's index criterion for `p ∤ [𝓞 K : ℤ[θ]]` | [`Preliminaries.lean`](Papers/arxiv_2303_03138/Preliminaries.lean) | `not_dvd_index_dedekind_iff` |
| Section 2, Lemma 2.5 | Prime-power expansion `(x^m + a x^s + b)^{p^k}` modulo `p` | [`Preliminaries.lean`](Papers/arxiv_2303_03138/Preliminaries.lean) | `trinomial_comp_X_pow_prime_pow` |
| Section 2, Theorem 2.6 | Tame prime-power valuation `v_p(d_K) = ∑ f_i (e_i - 1)` | [`Preliminaries.lean`](Papers/arxiv_2303_03138/Preliminaries.lean) | `padicValNat_discr_eq_sum_tame` |
| Section 1, Theorem 1.1 | Necessary and sufficient conditions for `p ∤ [𝓞 K : ℤ[θ]]` (repaired) | [`IndexCriterion.lean`](Papers/arxiv_2303_03138/IndexCriterion.lean), [`DoubleRootFactor.lean`](Papers/arxiv_2303_03138/DoubleRootFactor.lean), [`MainTheorems.lean`](Papers/arxiv_2303_03138/MainTheorems.lean) | `SatisfiesIndexCondition`, `quadrinomial_mod_prime_double_root_factor`, `not_dvd_index_case1`–`not_dvd_index_case5`, `not_dvd_index_iff_conditions` |
| Section 1, Corollary 1.2 | Characterization of `[𝓞 K : ℤ[θ]] = 1` and `𝓞 K = ℤ[θ]` (repaired) | [`Corollaries.lean`](Papers/arxiv_2303_03138/Corollaries.lean) | `index_eq_one_iff_conditions`, `adjoin_eq_top_iff_conditions` |
| Section 1, Corollary 1.3 | Monogenicity of binomials `x^n - c` for `n ≥ 2` (Jhorar–Khanduja 2016) | [`Corollaries.lean`](Papers/arxiv_2303_03138/Corollaries.lean) | `binomial_adjoin_eq_top_iff` |
| Section 1, Corollary 1.4 | Monogenicity when `a, b, c` share prime divisors (repaired) | [`Corollaries.lean`](Papers/arxiv_2303_03138/Corollaries.lean) | `adjoin_eq_top_of_same_prime_factors_iff` |
| Section 1, Proposition 1.5 | Exact exponent `v_p(d_K) = 1` for primes `p ∤ b` dividing `d_K` | [`LocalRamification.lean`](Papers/arxiv_2303_03138/LocalRamification.lean), [`DiscriminantPower.lean`](Papers/arxiv_2303_03138/DiscriminantPower.lean) | `sum_ramification_mul_inertia_le_two`, `ramificationIdx_eq_one_of_residue_ne`, `padicValNat_discr_eq_one_of_not_dvd` |
| Section 1, Corollary 1.6 | Explicit prime factorization of `|d_K|` (repaired) | [`DiscriminantPower.lean`](Papers/arxiv_2303_03138/DiscriminantPower.lean) | `natAbs_discr_eq_prod` |
| Section 4, Examples 4.1–4.2 | Worked families `x^7 + c(x^2 + 2x + 1)` and `x^n + c(x^2 + 2x + 1)`, Dumas irreducibility, counterexamples, and non-vacuity witnesses | [`WorkedExamples.lean`](Papers/arxiv_2303_03138/WorkedExamples.lean), [`ErrataCounterexamples.lean`](Papers/arxiv_2303_03138/ErrataCounterexamples.lean), [`Examples.lean`](Papers/arxiv_2303_03138/Examples.lean) | `irreducible_example2_of_nat_coprime`, `example1_discr`, `example1_not_dvd_index_of_dvd`, `example1_c2`, `example1_c5`, `example1_c7`, `example2_discr`, `example2_adjoin_eq_top_iff`, `example2_n5_concrete`, `erratum1_counterexample`–`erratum4_counterexample`, `printed_*_false`, `nonvacuity_*` |
