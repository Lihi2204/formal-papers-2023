# Formalization of *A note on $\theta_2$* (`arXiv:2303.08093v1`)

Lean 4 formalization of David T. Nguyen, *A note on $\theta_2$* (`arXiv:2303.08093v1`, 2023).

## Overview & Scope

This formalization establishes all lemmas, propositions, and main theorems of `arXiv:2303.08093v1`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms and zero `sorry`s:

- **Unconditional results**:
  - **Lemmas 1–12** (functional equations for $\zeta(s)$ and primitive $L(s, \chi)$, parity-separated
    character orthogonality and Gauss-sum / hyper-Kloosterman identities, Estermann's zeta function
    and $D_2(s; q, A)$ analytic continuation/polar structure/functional equations, Phragmén–Lindelöf
    convexity bounds for $D_2$, approximate functional equation for $L(1 - s, \chi) L(s, \overline{\chi})$,
    prime-modulus character decomposition of $D_2$, and Mellin inversion for smooth compactly
    supported weights).
  - **Theorem 1** (`theorem_one_prime_level_two_thirds`, `theorem_one_hasSmoothDivisorLevel`):
    unconditional proof that the divisor function $\tau_2$ has smooth-weight level of distribution
    $\theta_{W,2} = 2/3$ modulo primes.
  - **Unconditional refutations** of verified discrepancies in the preprint (including the literal
    unbounded-$N$ version of Proposition 1, the super-polynomial vertical decay claim in Lemma 9,
    the $t$-independent AFE weight in Lemma 10 for $t \neq 0$, and sign/factor discrepancies in
    Lemmas 3, 4, 5, and 11), paired with their sharp amended theorems (see `## Formalization Notes`).
  - **Selberg $\Lambda^2$-sieve exponent arithmetic** (Sections 1.1 and 2.1) and joint non-vacuity
    witnesses (`theorem_one_and_two_hypotheses_nonvacuous`).
- **Conditional results (explicitly assuming `conjectureLHPrime`)**:
  - **Amended Proposition 1** (`prop_onLH_repaired`, `prop_onLH_repaired_exists`): conditional on
    the prime-modulus Lindelöf hypothesis `conjectureLHPrime` (Conjecture 1 with the $t$-dependent
    approximate functional equation weight `DirichletCharacter.afeWeight`), bounds the logarithmic
    Kloosterman bilinear form $\sum_{N_1 < n < N} \tau_2(n) S(1, an; p) / n^s$ on
    $1 \le N_1 < N \le p$ by $O_\varepsilon(p^{1/2 + \varepsilon} N_1^{-1/2}(1 + |t|)^2)$.
  - **Theorem 2** (`theorem_two_prime_level_four_fifths`, `theorem_two_hasSmoothDivisorLevel`):
    conditional on `conjectureLHPrime`, improves the smooth-weight level of distribution of $\tau_2$
    modulo primes to $\theta_{W,2} = 4/5$.
- **Non-theorem context**: Historical citations in Section 1 (Selberg 1950s and 1990) and the
  explicitly heuristic physics-style Section 7 (*Heuristics for Conjecture 1*) are expository
  context rather than proved theorems of the paper.

## Module Map

### Supporting Library Modules (`PaperLib`)

- `PaperLib/NumberTheory/LSeries/Estermann.lean`: Estermann zeta function
  `LSeries.estermannZeta`, functional equation, meromorphic continuation, polar part, and residue at
  $s = 1$.
- `PaperLib/NumberTheory/LFunctions/ApproxFunctionalEq.lean`: approximate functional equation
  for products of primitive Dirichlet $L$-functions (`DirichletCharacter.afeWeight`,
  `DirichletCharacter.approxFunctionalEq_LFunction_mul`) and smooth-weight divisor distribution
  definitions (`ArithmeticFunction.IsSmoothMellinWeight`, `HasSmoothDivisorLevel`,
  `DivisorLevelOneConjecture`).

### Paper Modules (`Papers/arxiv_2303_08093/`)

| Module | Source Section / Labels | Key Declarations |
| --- | --- | --- |
| `CharacterSums.lean` | Section 3, Lemmas 1–5 & 12 | `fe_riemannZeta`, `fe_LFunction`, `sum_primChars_mul_conj`, `sum_evenPrimChars_mul_conj`, `sum_oddPrimChars_mul_conj`, `sum_evenPrimChars_mul_conj_gaussSum_pow`, `sum_oddPrimChars_mul_conj_gaussSum_pow`, `sum_evenPrimChars_mul_gaussSum`, `sum_oddPrimChars_mul_gaussSum`, `mellin_inversion_weight_integral` |
| `Defs.lean` | Sections 2 & 4 (`conj:LH`, `eq:535`, `eq:chan`, `eq:le`) | `paperStaticWeight`, `twistedBilinearSum`, `conjectureLH`, `conjectureLHPrime`, `conjectureLHStatic`, `smoothedDivisorSumAP`, `smoothedDivisorCoprimeSum`, `delta2w`, `c2w`, `l2w` |
| `D2Function.lean` | Section 3, Lemmas 6–8 & 11 | `D2`, `lemma_six_estermann_fe`, `lemma_six_estermann_polar`, `lemma_seven_D2_polar_part`, `lemma_seven_D2_residue`, `lemma_seven_D2_fe`, `lemma_eight_D2_fe_prime`, `lemma_eleven_D2_prime_eq` |
| `D2Convexity.lean` | Section 3, Lemma 9 | `lemma_nine_paper_counterexample_one`, `lemma_nine_paper_counterexample_prime`, `lemma_nine_D2_convexity_bound`, `lemma_nine_D2_convexity_critical_line`, `lemma_nine_D2_convexity_half_to_right` |
| `AfeCounterexample.lean` | Section 3, Lemma 10 | `lemma_ten_afe_central`, `lemma_ten_afe_repaired`, `lemma_ten_paper_static_weight_counterexample`, `sum_evenPrimChars_gaussSum_mul_LFunction_mul`, `sum_oddPrimChars_gaussSum_mul_LFunction_mul` |
| `TheoremOne.lean` | Section 4, Theorem 1 (`thm:1`) | `dualKernel`, `kloostermanDualIntegral`, `delta2w_sub_c2w_add_l2w_bound`, `norm_c2w_le`, `norm_l2w_le`, `theorem_one_prime_level_two_thirds`, `theorem_one_hasSmoothDivisorLevel` |
| `PropOnLH.lean` | Section 5, Proposition 1 refutation | `prop_onLH_unbounded_counterexample`, `prop_onLH_unbounded_coprime_counterexample`, `not_prop_onLH_unbounded` |
| `PropOnLHCritical.lean` | Section 5, critical-line bound | `exists_norm_D2_critical_line_onLH` |
| `PropOnLHRepaired.lean` | Section 5, amended Proposition 1 | `prop_onLH_repaired`, `prop_onLH_repaired_exists` |
| `TheoremTwo.lean` | Section 6, Theorem 2 (`thm:beatsSelberg`), Sections 1.1 & 2.1 | `norm_kloostermanDualIntegral_short_le`, `norm_kloostermanDualIntegral_long_le_onLH`, `theorem_two_prime_level_four_fifths`, `theorem_two_hasSmoothDivisorLevel`, `selbergLambda2`, `selberg_sieve_classification_four_fifths`, `theorem_one_and_two_hypotheses_nonvacuous` |

## Formalization Notes

Verified discrepancies between the compiled preprint (`arXiv:2303.08093v1`) and the repaired Lean
statements, together with compiling counterexamples proved under standard Lean axioms, are
documented in [Formalization Notes](#formalization-notes).

This document records verified mathematical discrepancies found during the Lean 4 formalization of
David T. Nguyen, *A note on $\theta_2$* (`arXiv:2303.08093v1`, compiled source
`main.tex`). Entries 1–7 and 9 each cite the exact compiled
location, a compiling Lean counterexample proved under the paper's standing assumptions, and the
sharp amended statement formalized in `Papers/arxiv_2303_08093/`, while Entry 8 records a compiled
LaTeX cross-reference typo.

1. **Lemma 3 (even primitive character orthogonality), `eq:orthogonalityeven` (`main.tex:809–820`)**:
   - **Note**: For odd prime $p$ and $A \equiv \pm B \pmod{p}$, the printed case value is
     $\frac{1}{2}(p - 2)$ rather than $\frac{1}{2}(p - 3)$ (from subtracting the principal
     character once instead of accounting for both $\pm B$ indicators).
   - **Counterexample**: `Papers.arxiv_2303_08093.orthogonality_even_paper_counterexample`
     (`CharacterSums.lean`) at $p = 3$, $A = B = 1$, where the sum is $0 \neq \frac{1}{2}(3 - 2)$.
   - **Formalization**: `Papers.arxiv_2303_08093.sum_evenPrimChars_mul_conj` (`CharacterSums.lean`),
     giving $\frac{1}{2}(p - 3)$ when $A \equiv \pm B \pmod{p}$ and $-1$ otherwise.

2. **Lemma 4 (parity-separated Gauss-sum powers), `eq:genKloosa` and `eq:genKloosOdd` (`main.tex:890–914`)**:
   - **Note**: In `eq:genKloosa`, the printed formula omits the $-an$ hyper-Kloosterman term
     and writes $\frac{1}{2}(p - 2)\,\mathrm{Kl}_k(an, p) + (-1)^{k+1}$ instead of
     $\frac{1}{2}(p - 1)(\mathrm{Kl}_k(an, p) + \mathrm{Kl}_k(-an, p)) + (-1)^{k+1}$. In
     `eq:genKloosOdd`, the printed formula omits the overall $(-1)^k$ sign factor arising from
     $\overline{\tau(\chi)} = -\tau(\overline{\chi})$ for odd $\chi$, adds rather than subtracts
     $\mathrm{Kl}_k(-an, p)$, and retains a spurious $+(-1)^k$ constant term.
   - **Counterexamples**: `Papers.arxiv_2303_08093.genKloos_even_paper_counterexample` and
     `Papers.arxiv_2303_08093.genKloos_odd_paper_counterexample` (`CharacterSums.lean`) at
     $p = 3$, $k = 2$, $u = 1$.
   - **Repairs**: `Papers.arxiv_2303_08093.sum_evenPrimChars_mul_conj_gaussSum_pow` and
     `Papers.arxiv_2303_08093.sum_oddPrimChars_mul_conj_gaussSum_pow` (`CharacterSums.lean`),
     giving $\frac{p-1}{2}(\mathrm{Kl}_k(u, p) + \mathrm{Kl}_k(-u, p)) + (-1)^{k+1}$ and
     $(-1)^k \frac{p-1}{2}(\mathrm{Kl}_k(u, p) - \mathrm{Kl}_k(-u, p))$, respectively.

3. **Lemma 5 (parity-separated linear Gauss sums), `lem:13`, `eq:801`, `eq:801c` (`main.tex:962–981`)**:
   - **Note**: Both identities omit the conjugate additive character term $e_p(-am\overline{n})$,
     `eq:801` writes $\frac{p-4}{2} e_p(am\overline{n}) - 1$ instead of
     $\frac{p-1}{2}(e_p(am\overline{n}) + e_p(-am\overline{n})) + 1$, and `eq:801c` writes
     $\frac{p-1}{2} e_p(am\overline{n})$ instead of
     $\frac{p-1}{2}(e_p(am\overline{n}) - e_p(-am\overline{n}))$.
   - **Counterexamples**: `Papers.arxiv_2303_08093.lem13_even_paper_counterexample` and
     `Papers.arxiv_2303_08093.lem13_odd_paper_counterexample` (`CharacterSums.lean`) at $p = 3$,
     $a = m = n = 1$.
   - **Repairs**: `Papers.arxiv_2303_08093.sum_evenPrimChars_mul_gaussSum` and
     `Papers.arxiv_2303_08093.sum_oddPrimChars_mul_gaussSum` (`CharacterSums.lean`), giving
     $\frac{p-1}{2}(e_p(am\overline{n}) + e_p(-am\overline{n})) + 1$ and
     $\frac{p-1}{2}(e_p(am\overline{n}) - e_p(-am\overline{n}))$, respectively.

4. **Lemma 9 (convexity bound for $D_2(s; q, A)$), `eq:D2convexbd`, `eq:D2convexbdoncriticalline` (`main.tex:1250–1298`)**:
   - **Note**: The lemma asserts super-polynomial vertical decay
     $|D_2(\frac{1}{2} + it; q, A)| \ll_{\varepsilon, B} q^{5/4 + \varepsilon}(1 + |t|)^{-B}$ for
     arbitrary $B > 0$. In the proof, replacing $|\Gamma(1 + \varepsilon - it)|$ by
     $|\Gamma(1 + \varepsilon)|$ and omitting $|\cos(\pi(-\varepsilon + it))| \asymp e^{\pi|t|}$
     misses the cancellation against the $e^{-\pi|t|}$ decay of $|\Gamma(1 + \varepsilon - it)|^2$,
     which leaves polynomial vertical growth $(1 + |t|)^{1 - \sigma + \varepsilon}$.
   - **Counterexamples**: `Papers.arxiv_2303_08093.lemma_nine_paper_counterexample_one` (at
     $q = 1, A = 1$) and `Papers.arxiv_2303_08093.lemma_nine_paper_counterexample_prime` (at the
     odd prime $q = 3, A = 1$), giving a counterexample to decay $(1 + |t|)^{-B}$ for every $B > 0$ (`D2Convexity.lean`).
   - **Repairs**: `Papers.arxiv_2303_08093.lemma_nine_D2_convexity_bound`,
     `Papers.arxiv_2303_08093.lemma_nine_D2_convexity_critical_line`, and
     `Papers.arxiv_2303_08093.lemma_nine_D2_convexity_half_to_right` (`D2Convexity.lean`),
     proving $|D_2(\sigma + it; q, A)| \ll_\varepsilon q^{-3\sigma/2 + 2 + \varepsilon}
     (1 + |t|)^{1 - \sigma + \varepsilon}$ on $0 \le \sigma \le 1$, $|t| \ge 1$ and
     $|D_2(\frac{1}{2} + it; q, A)| \ll_\varepsilon q^{5/4 + \varepsilon}(1 + |t|)^{1/2 + \varepsilon}$.

5. **Lemma 10 and Conjecture 1 (approximate functional equation weight), `lem:2`, `eq:AFE`, `eq:AFE2` (`main.tex:481–492, 1301–1315`)**:
   - **Note**: The cutoff weight $V_{\mathfrak{a}}(y)$ in `eq:AFE2` evaluates the Gamma-factor
     ratio at $s = 1/2$ ($t = 0$) rather than at $s = 1/2 + it$. While exact at $t = 0$, the
     resulting identity for $L(1 - s, \chi_1) L(s, \overline{\chi_1})$ fails on the critical line
     for general $t \neq 0$.
   - **Counterexample**: `Papers.arxiv_2303_08093.lemma_ten_paper_static_weight_counterexample`
     (`AfeCounterexample.lean`), showing at $p = 3$ and $\chi = \mathrm{oddCharModThree}$ that the
     identity with the $t$-independent weight `paperStaticWeight` fails for some $t \neq 0$.
   - **Repairs**: `Papers.arxiv_2303_08093.lemma_ten_afe_central` proves the exact $t = 0$
     identity; `Papers.arxiv_2303_08093.lemma_ten_afe_strip` and `lemma_ten_afe_repaired` prove
     the approximate functional equation with the $s$-dependent weight
     `DirichletCharacter.afeWeight (charParity χ) s`; and `conjectureLH` / `conjectureLHPrime`
     state Conjecture 1 with this $t$-dependent weight (`Defs.lean`, `AfeCounterexample.lean`).

6. **Lemma 11 (prime-modulus character decomposition of $D_2$), `eq:739b` (`main.tex:1317–1414`)**:
   - **Note**: Two errors appear in `eq:739b`: (a) the principal-character term omits the
     Euler factor at $p$, writing $(p - 1)^{-1}\zeta(s)^2$ instead of
     $(1 - 2 p^{1 - s} + p^{1 - 2s})(p - 1)^{-1}\zeta(s)^2$; and (b) after applying the functional
     equation to $L(s, \chi_1)$, the modulus power is written as $p^{s - 1}$ instead of $p^{-s}$
     (equivalently, after pulling out $p/(p-1)$, the prefactor is $p^{-s}$ rather than $p^{s-1}$).
   - **Counterexamples**: `Papers.arxiv_2303_08093.lemma_eleven_paper_zeta_coeff_counterexample`
     (at $p = 2, A = 1, s = 2$) and `Papers.arxiv_2303_08093.lemma_eleven_paper_p_pow_counterexample`
     (at $p = 3, A = 1, s = 3$) in `D2Function.lean`.
   - **Repairs**: `Papers.arxiv_2303_08093.D2_prime_eq_zeta_add_LFunction_sq` and
     `Papers.arxiv_2303_08093.lemma_eleven_D2_prime_eq` (`D2Function.lean`).

7. **Proposition 1 (logarithmic Kloosterman bilinear form on the Lindelöf Hypothesis), `prop:onLH`, `eq:750h` (`main.tex:496–512, 1693–1900`)**:
   - **Note**: Stated literally for arbitrary unbounded $1 \le N_1 < N$ with no upper bound
     on $N$ and no $t$-dependence on the right-hand side, `eq:750h` is false unconditionally: at
     $p = 3, a = 1, t = 0$, the Dirichlet series $D_2(s; 3, 1)$ has a nonzero double pole at
     $s = 1$ with leading coefficient $\mu(3)/3 = -1/3$, so by Abel summation its partial sums over
     $N_1 < n < N$ cannot be $O_\varepsilon(p^{1/2 + \varepsilon} N_1^{-1/2})$ uniformly as
     $N \to \infty$ (the same obstruction persists even if $n$ is restricted to $(n, p) = 1$, where
     the double-pole coefficient is $2/9 \neq 0$). In addition, bounding the Perron contour shift
     for general $t \in \mathbb{R}$ produces a polynomial factor in $(1 + |t|)$ (e.g. $(1 + |t|)^2$).
   - **Counterexamples**: `Papers.arxiv_2303_08093.prop_onLH_unbounded_counterexample`,
     `Papers.arxiv_2303_08093.prop_onLH_unbounded_coprime_counterexample`, and
     `Papers.arxiv_2303_08093.not_prop_onLH_unbounded` (`PropOnLH.lean`).
   - **Formalization**: `Papers.arxiv_2303_08093.prop_onLH_repaired` and
     `Papers.arxiv_2303_08093.prop_onLH_repaired_exists` (`PropOnLHRepaired.lean`), proving the
     sharp bound $O_\varepsilon(p^{1/2 + \varepsilon} N_1^{-1/2}(1 + |t|)^2)$ on the range
     $1 \le N_1 < N \le p$ actually required in Section 6 (Equation `eq:645d`), conditional on
     `conjectureLHPrime`.

8. **Theorem 2 hypothesis cross-reference, `thm:beatsSelberg` (`main.tex:531`)**:
   - **Note**: Line 531 prints "Assume Conjecture A for prime moduli
     $p$", whereas the surrounding discussion (`main.tex:528`) and the proof in Section 6
     (`main.tex:1904, 1979`) explicitly assume Conjecture 1 for prime moduli $p$
     (Conjecture A is the full level-$1$ conjecture).
   - **Formalization**: `Papers.arxiv_2303_08093.theorem_two_prime_level_four_fifths` and
     `Papers.arxiv_2303_08093.theorem_two_hasSmoothDivisorLevel` (`TheoremTwo.lean`) assume
     `conjectureLHPrime` in agreement with Section 6.

9. **Section 2.1 Selberg sieve set $S_5$, `eq:foursets` (`main.tex:571`)**:
   - **Note**: Line 561 correctly notes that lowering $\lambda_2$ from $14$ to $12$ eliminates
     $(\nu(n), \nu(n+2)) = (3, 2)$ since $\frac{4}{3} 2^3 + \frac{2}{3} 2^2 = \frac{40}{3} > 12$,
     leaving $\nu(n) \le 2, \nu(n+2) \le 3$ (value $\frac{32}{3} < 12$). However, the definition of
     $S_5$ at `main.tex:571` inadvertently swaps $n$ and $n + 2$ ("$n+2$ has at most two and $n$
     has at most three prime factors"). Furthermore, with `< 12 + ε` ($0 < \varepsilon < 4/3$), the
     boundary pair $(\nu(n), \nu(n+2)) = (3, 1)$ gives exact equality $12 < 12 + \varepsilon$.
   - **Counterexample and exact classification**: `selberg_sieve_S5_swap_counterexample`,
     `selberg_sieve_classification_four_fifths`, and
     `selberg_sieve_classification_four_fifths_strict` (`TheoremTwo.lean`).

## Source & Attribution

- **Title**: *A note on $\theta_2$*
- **Author(s)**: David T. Nguyen
- **Copyright**: Copyright © 2023 David T. Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.08093 (`arXiv:2303.08093v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
