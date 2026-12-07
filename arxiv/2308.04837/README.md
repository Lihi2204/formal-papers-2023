# A New Family of Perfect Polyphase Sequences with Low Cross-Correlation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dan Zhang and Staal A. Vinterbo, *"A New Family of Perfect Polyphase
Sequences with Low Cross-Correlation"* (`arXiv:2308.04837v1`, from
`main-final.tex`).

All formalized results are proved in Lean 4 (`v4.36.0`) with standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

All references below are to the compiled LaTeX source of Dan Zhang and Staal A. Vinterbo,
*"A New Family of Perfect Polyphase Sequences with Low Cross-Correlation"*, `arXiv:2308.04837v1`
(`main-final.tex`, lines 52--468).

### 1. Theorem 1: Upper Bound $R_c \le 2N$ vs. Strict Equality $R_c = 2N$

- **Source location (`arXiv:2308.04837v1`, Section 3, lines 369--412)**:
  For an arbitrary positive integer $N$, an $F(N) \times N$ Florentine array $C$ over
  $\mathbb{Z}_N$, and an arbitrary function $\sigma : \mathbb{Z}_N \to \mathbb{Z}_{N^2}$,
  Equation `(1)` defines the family $\mathcal{S}$ of generalized Frank
  sequences of period $N^2$, and Theorem 1 states that $\mathcal{S}$ is
  *"a family of perfect sequences of size $F(N)$ with $R_c = 2N$"*.
- **Note**:
  The proof on lines 406--411 applies Lemma 3 ($|\mathcal{N}^{\tau_1}_{(j, i)}| \le 2$) and the
  triangle inequality to deduce $|R_{\mathbf{s}_i, \mathbf{s}_j}(\tau)| \le 2N$ (in fact for all
  $0 \le \tau < N^2$, including $\tau = N^2 - 1$ omitted from $0 \le \tau < N^2 - 1$ on line 411).
  While the upper bound $R_c \le 2N$ holds unconditionally, strict equality $R_c = 2N$ does not
  hold for every choice of $(N, C, \omega, \sigma)$ allowed by the statement:
  1. **Order $N = 1$**: Line 369 allows any positive integer $N \ge 1$ and Table 2 (line 229) lists
     $F(1) = 1$. For $M = F(1) = 1$, $\mathcal{S}$ contains only one sequence, so there are no
     distinct pairs $\mathbf{s}_i \neq \mathbf{s}_j$ and $R_c = 0 \neq 2 = 2N$.
  2. **Order $N = 3$**: By Lemma 2 and Table 2 (line 231), $F(3) = 2$, and every $2 \times 3$
     Florentine array over $\mathbb{Z}_3$ has unique shift coincidence
     $|\mathcal{N}^l_{(j, i)}| = 1$ for all $i \neq j$ and $l \in \mathbb{Z}_3$. Hence for every
     $2 \times 3$ Florentine array $C$, every primitive $9$-th root of unity $\omega$, and every
     function $\sigma : \mathbb{Z}_3 \to \mathbb{Z}_9$, $|R_{\mathbf{s}_i, \mathbf{s}_j}(\tau)| = 3$
     for all $i \neq j$ and $\tau \in \mathbb{Z}_9$, giving $R_c = 3 \neq 6 = 2N$.
  3. **Phase alignment for general $\sigma$ (even when $F(N) \ge 2$ and $|\mathcal{N}^{\tau_1}_{(j, i)}| = 2$)**:
     When $|\mathcal{N}^{\tau_1}_{(j, i)}| = 2$ with distinct solutions $a \neq b$, the
     cross-correlation $R_{\mathbf{s}_i, \mathbf{s}_j}(\tau) = N (\omega^{E(a)} + \omega^{E(b)})$
     is a sum of two unit-modulus terms. By the parallelogram law on $\mathbb{C}$,
     $|R_{\mathbf{s}_i, \mathbf{s}_j}(\tau)| = 2N$ if and only if $E(a) \equiv E(b) \pmod{N^2}$,
     which requires in particular that
     $$\sigma(a + \tau_1) - \sigma(a) \equiv \sigma(b + \tau_1) - \sigma(b) \pmod{N}.$$
     For $N = 6$ ($F(6) = 6$) and the Table 1 $6 \times 6$ Florentine square (which attains
     $|\mathcal{N}^l_{(j, i)}| = 2$ on $54$ triples), choosing
     $\sigma(x) \in \{0, 1, 0, 2, 3, 5\} \subset \mathbb{Z}_{36}$ makes this congruence modulo $6$
     fail for every pair $(a, b)$ in every $2$-element coincidence set, yielding $R_c < 12 = 2N$ for
     every primitive $36$-th root of unity $\omega$.
- **Lean counterexamples and sharp amended statements**:
  - `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_one_eq` ($N = 1$, $R_c = 0$),
  - `FlorentineArray.card_numEqShiftFinset_three_eq_one` and
    `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_three_eq` ($N = 3$, $R_c = 3$ for all
    $(C, \omega, \sigma)$),
  - `Papers.arxiv_2308_04837.maxCrossCorr_exampleSixStrictLt` ($N = 6$, $R_c < 12$ for all $\omega$),
  - Repaired universal upper bound: `Papers.arxiv_2308_04837.norm_periodicCrossCorr_florentineFamily_le`
    and `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_le` ($R_c \le 2N$),
  - Repaired necessary and sufficient equality criterion:
    `Papers.arxiv_2308_04837.norm_periodicCrossCorr_florentineFamily_eq_two_mul_iff` and
    `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_eq_two_mul_iff`.

### 2. Example 1: Period, Exponent Factor, and Root-Order Typo

- **Source location (`arXiv:2308.04837v1`, Section 3, Example 1, lines 417--431)**:
  For $N = 6$ and $\sigma = 0$, lines 418--421 state:
  *"Then a set of sequences of period $225$ is defined as
  $\mathcal{S} = \{ \mathbf{s}_i \mid \mathbf{s}_i(t) = \omega_{15}^{\pi_i(t_1) t_2}, 1 \le i \le 6 \}$,
  where $t = t_1 + t_2 \cdot 6, 0 \le t_1, t_2 < 6$."* (Line 427 also prints $0 \le \tau < 6$ in the
  cross-correlation range.)
- **Note**:
  The period $225 = 15^2$ and primitive $15$-th root $\omega_{15}$ with unscaled exponent
  $\pi_i(t_1) t_2$ are typographical artifacts from an $N = 15$ example; for $N = 6$, Equation `(1)`
  requires period $N^2 = 36$, a primitive $36$-th root of unity $\omega_{36}$, and exponent
  $6 \cdot \pi_i(t_1) t_2$ (with $0 \le \tau < 36$). Evaluated literally on $\mathbb{Z}/36\mathbb{Z}$
  for any primitive $15$-th root of unity $\omega_{15}$, the sequence
  $t \mapsto \omega_{15}^{\pi_0(t_1) t_2}$ fails to be perfect.
- **Lean counterexample and repaired Example 1**:
  - `Papers.arxiv_2308_04837.not_isPerfectSequence_exampleOneLiteral`: for every primitive $15$-th root
    of unity $\omega$, `¬ IsPerfectSequence (exampleOneLiteralSeq ω 0)`.
  - `Papers.arxiv_2308_04837.norm_periodicCrossCorr_exampleOne`,
    `Papers.arxiv_2308_04837.maxCrossCorr_exampleOne`, and
    `Papers.arxiv_2308_04837.exists_florentineFamily_maxRows_six_rc_eq`: with period $36$ and a
    primitive $36$-th root of unity $\omega$, the Table 1 $6 \times 6$ Florentine square and
    $\sigma = 0$ yield $6$ perfect polyphase sequences with $R_a = 0$ and exact $R_c = 12$ attained at
    $(i, j, \tau) = (0, 1, 2)$.

### 3. Section 3 Prose Typo Defining $F(N)$

- **Source location (`arXiv:2308.04837v1`, Section 3, lines 369--370)**:
  *"Let $C$ be an $F(N) \times N$ Florentine array over $\mathbb{Z}_N$, where $F(N)$ is the maximum
  number such that an $F(N) \times N$ circular Florentine array exists."*
- **Note**:
  Section 2.1 (line 157) defines $F(n)$ as the maximum number of rows of a non-circular Florentine
  array and $F_c(n)$ as the maximum number of rows of a circular Florentine array; line 434 of
  Section 3 repeats the intended non-circular definition of $F(N)$. For even $N \ge 2$ (including
  $N = 6$ in Example 1), $F_c(N) = 1 < 2 \le F(N)$, and $F_c(6) = 1 < 6 = F(6)$.
- **Lean verification**:
  - `FlorentineArray.circularFlorentineMaxRows_eq_one_of_even`,
    `FlorentineArray.florentineMaxRows_six`, and
    `Papers.arxiv_2308_04837.circularFlorentineMaxRows_lt_florentineMaxRows_of_even`.

## Source & Attribution

- **Title**: *A New Family of Perfect Polyphase Sequences with Low Cross-Correlation*
- **Author(s) / Creator(s)**: Dan Zhang and Staal A. Vinterbo (Staal Amund Vinterbo)
- **Copyright Notice**: Copyright © 2023 Dan Zhang and Staal A. Vinterbo (retained under the
  Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2308.04837](https://arxiv.org/abs/2308.04837) (`arXiv:2308.04837v1`, submitted 2023-08-09)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical
  URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided without
  warranties of any kind (express, implied, statutory, or otherwise), in accordance with Section 5
  of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation
  (`README.md`) are an AI-generated formalization adapted from the source preprint.
  Modifications include translating the mathematical definitions, constructions, lemmas,
  theorems, tables, and examples into Lean 4, proving the Welch and Sarwate correlation bounds
  and the Kumar–Scholtz–Welch perfection criterion from first principles, characterizing the exact
  phase-alignment condition under which $R_c = 2N$ is attained, and recording boundary
  counterexamples in `## Formalization Notes`. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Mathematical Scope

The paper constructs families of perfect polyphase sequences of period $N^2$ with low periodic
cross-correlation by combining generalized Frank sequences with non-circular Florentine arrays.
Unlike circular Florentine array constructions (which have family size $F_c(N) = 1$ whenever $N$
is even), non-circular Florentine arrays exist with $F(N) \ge F_c(N + 1) \ge 2$ rows for all even
$N \ge 2$ and $F(N) = N$ rows whenever $N + 1$ is an odd prime.

Specifically, the formalization covers:

1. **Florentine arrays and extremal row bounds
   (`PaperLib.Combinatorics.FlorentineArray.{Basic,Bounds,Witnesses}`)**:
   - Tuscan-$k$, circular Tuscan-$k$, Florentine, and circular Florentine arrays and squares
     (`FlorentineArray.IsTuscanArray`, `FlorentineArray.IsCircularTuscanArray`,
     `FlorentineArray.IsFlorentineArray`, `FlorentineArray.IsCircularFlorentineArray`,
     `FlorentineArray.IsTuscanSquare`, `FlorentineArray.IsFlorentineSquare`), together with
     extremal row counts $F(n)$ (`FlorentineArray.florentineMaxRows`) and $F_c(n)$
     (`FlorentineArray.circularFlorentineMaxRows`).
   - **Lemma 1** (`FlorentineArray.circularFlorentineMaxRows_eq_one_of_even`,
     `FlorentineArray.circularFlorentineMaxRows_le_sub_one`,
     `FlorentineArray.minFac_sub_one_le_circularFlorentineMaxRows`,
     `FlorentineArray.circularFlorentineMaxRows_eq_sub_one_of_prime`): $F_c(n) = 1$ for even
     $n \ge 2$, $p - 1 \le F_c(n) \le n - 1$ for $n \ge 2$ with smallest prime factor $p$, and
     $F_c(p) = p - 1$ for prime $p$.
   - **Lemma 2** (`FlorentineArray.florentineMaxRows_le`,
     `FlorentineArray.circularFlorentineMaxRows_succ_le_florentineMaxRows`,
     `FlorentineArray.minFac_sub_one_le_florentineMaxRows`,
     `FlorentineArray.minFac_sub_one_le_florentineMaxRows_pred`,
     `FlorentineArray.sub_one_le_florentineMaxRows_of_prime`,
     `FlorentineArray.florentineMaxRows_pred_eq_of_prime`): $F(n) \le n$, $F_c(n + 1) \le F(n)$,
     and $F(p - 1) = p - 1$ for prime $p$.
   - **Lemma 3** (`FlorentineArray.numEqShiftFinset`, `FlorentineArray.card_numEqShiftFinset_le_two`,
     `FlorentineArray.exists_tight_numEqShiftFinset`): for any $m \times n$ Florentine array over
     $\mathbb{Z}/n\mathbb{Z}$, distinct rows $i \neq j$, and shift $l \in \mathbb{Z}/n\mathbb{Z}$,
     the coincidence set $\mathcal{N}^l_{(i, j)} = \{t \mid \beta_i(t) = \beta_j(t + l)\}$ has
     cardinality at most $2$, and the bound is tight on the $6 \times 6$ Florentine square
     ($\mathcal{N}^2_{(0, 1)} = \{3, 5\}$).
   - **Tables 1 & 2** (`FlorentineArray.florentineSixBySix`, `FlorentineArray.florentineSixBySeven`,
     `FlorentineArray.florentineMaxRows_two`, `FlorentineArray.florentineMaxRows_three`,
     `FlorentineArray.card_numEqShiftFinset_three_eq_one`, and prime-predecessor squares
     `florentineMaxRows_four` through `florentineMaxRows_thirty`).
2. **Periodic correlation metrics and lower bounds (`Papers.arxiv_2308_04837.Correlation`,
   `Papers.arxiv_2308_04837.CorrelationBounds`)**:
   - Periodic cross-correlation `Papers.arxiv_2308_04837.periodicCrossCorr`, auto-correlation
     `Papers.arxiv_2308_04837.periodicAutoCorr`, perfection
     `Papers.arxiv_2308_04837.IsPerfectSequence`, polyphase sequences
     `Papers.arxiv_2308_04837.IsPolyphaseSequence`, and family maxima $R_a$
     (`Papers.arxiv_2308_04837.maxAutoCorr`), $R_c$ (`Papers.arxiv_2308_04837.maxCrossCorr`),
     and $R_{\max}$ (`Papers.arxiv_2308_04837.maxCorr`).
   - First-principles proofs of the Welch lower bound (`Papers.arxiv_2308_04837.welch_bound`)
     and Sarwate lower bound (`Papers.arxiv_2308_04837.sarwate_bound`).
3. **Generalized Frank sequences (`Papers.arxiv_2308_04837.GeneralizedFrank`)**:
   - Base-$N$ two-digit decomposition on $\mathbb{Z}/N^2\mathbb{Z}$
     (`Papers.arxiv_2308_04837.lowDigit`, `Papers.arxiv_2308_04837.highDigit`,
     `Papers.arxiv_2308_04837.combineDigits`, `Papers.arxiv_2308_04837.digitsEquiv`,
     `Papers.arxiv_2308_04837.wrapCarry`), generalized Frank sequences
     `Papers.arxiv_2308_04837.generalizedFrankSeq`, and the master cross-correlation identity
     `Papers.arxiv_2308_04837.periodicCrossCorr_generalizedFrankSeq`.
   - **Lemma 4** (`Papers.arxiv_2308_04837.isPerfectSequence_generalizedFrankSeq`): every
     generalized Frank sequence associated with a primitive $N^2$-th root of unity $\omega$ and
     bijection $\pi : \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}/N\mathbb{Z}$ is perfect of period
     $N^2$, whereas using merely a primitive $N$-th root of unity fails perfection for $N \ge 2$
     (`Papers.arxiv_2308_04837.not_isPerfectSequence_of_base_root`).
4. **Florentine sequence families, bounds, and examples
   (`Papers.arxiv_2308_04837.FlorentineFamily`, `Papers.arxiv_2308_04837.Examples`)**:
   - Construction `Papers.arxiv_2308_04837.florentineFamily` and
     `Papers.arxiv_2308_04837.florentineFamilySet`, pairwise distinctness
     `Papers.arxiv_2308_04837.injective_florentineFamily`, polyphase membership
     `Papers.arxiv_2308_04837.isPolyphaseSequence_florentineFamily`, perfection
     `Papers.arxiv_2308_04837.isPerfectSequence_florentineFamily`, and $R_a = 0$
     (`Papers.arxiv_2308_04837.maxAutoCorr_florentineFamily`).
   - **Theorem 1** (`Papers.arxiv_2308_04837.norm_periodicCrossCorr_florentineFamily_le`,
     `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_le`,
     `Papers.arxiv_2308_04837.exists_florentineFamily_maxRows`): every $F(N) \times N$ Florentine
     array and arbitrary $\sigma : \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}/N^2\mathbb{Z}$ produces
     an injective family of $F(N)$ perfect polyphase sequences of period $N^2$ with $R_a = 0$ and
     $R_c \le 2N$, with exact equality $R_c = 2N$ characterized by phase alignment
     (`Papers.arxiv_2308_04837.norm_periodicCrossCorr_florentineFamily_eq_two_mul_iff`,
     `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_eq_two_mul_iff`).
   - **Section 1 & Table 1 comparison**
     (`Papers.arxiv_2308_04837.circularFlorentineMaxRows_lt_florentineMaxRows_of_even`): for every
     even $N \ge 2$, $F_c(N) = p - 1 = 1 < 2 \le F(N)$ (and $F(N) = N$ when $N + 1$ is prime).
   - **Example 1 & boundary counterexamples**
     (`Papers.arxiv_2308_04837.norm_periodicCrossCorr_exampleOne`,
     `Papers.arxiv_2308_04837.maxCrossCorr_exampleOne`,
     `Papers.arxiv_2308_04837.exists_florentineFamily_maxRows_six_rc_eq`,
     `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_three_eq`,
     `Papers.arxiv_2308_04837.maxCrossCorr_florentineFamily_one_eq`,
     `Papers.arxiv_2308_04837.maxCrossCorr_exampleSixStrictLt`,
     `Papers.arxiv_2308_04837.not_isPerfectSequence_exampleOneLiteral`).

*Scope note on Table 2*: Exact numerical values reported in Table 2 of the paper from external
exhaustive backtracking searches for composite orders where $F(n) < n$ ($n \in \{8, 11, 13, 14, 15,
17, 19, 20, 21, 23, 24, 25, 26, 27, 29\}$) are cited literature values from Taylor (1991) and Song
(1993) rather than re-computed inside Lean; all algebraic bounds of Lemmas 1–3, $F(1) = 1$,
$F(2) = 2$, $F(3) = 2$, and all prime-predecessor squares $F(p - 1) = p - 1$ for
$p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$ (including $F(6) = 6$) are formally proved.

## Section-to-Module Mapping

| Source Section (`arXiv:2308.04837v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`main-final.tex`, lines 103--144) | `Papers.arxiv_2308_04837.Correlation`, `Papers.arxiv_2308_04837.CorrelationBounds`, `Papers.arxiv_2308_04837.FlorentineFamily` | `periodicCrossCorr`, `periodicAutoCorr`, `IsPerfectSequence`, `IsPolyphaseSequence`, `maxAutoCorr`, `maxCrossCorr`, `maxCorr`, `welch_bound`, `sarwate_bound`, `circularFlorentineMaxRows_lt_florentineMaxRows_of_even` |
| Section 2.1, Defs & Lemma 1 (`\label{CircularFB}`, lines 149--166) | `PaperLib.Combinatorics.FlorentineArray.Basic`, `PaperLib.Combinatorics.FlorentineArray.Bounds` | `IsTuscanArray`, `IsCircularTuscanArray`, `IsFlorentineArray`, `IsCircularFlorentineArray`, `circularFlorentineMaxRows_eq_one_of_even`, `circularFlorentineMaxRows_le_sub_one`, `minFac_sub_one_le_circularFlorentineMaxRows`, `circularFlorentineMaxRows_eq_sub_one_of_prime` |
| Section 2.1, Lemma 2 (`\label{FB}`, lines 168--179) | `PaperLib.Combinatorics.FlorentineArray.Bounds` | `florentineMaxRows_le`, `circularFlorentineMaxRows_succ_le_florentineMaxRows`, `minFac_sub_one_le_florentineMaxRows`, `minFac_sub_one_le_florentineMaxRows_pred`, `sub_one_le_florentineMaxRows_of_prime`, `florentineMaxRows_pred_eq_of_prime` |
| Section 2.1, Tables 1 & 2 (`\label{Florentineexample}`, lines 180--243) | `PaperLib.Combinatorics.FlorentineArray.Witnesses` | `florentineSixBySix`, `florentineSixBySeven`, `florentineMaxRows_two`, `florentineMaxRows_three`, `florentineMaxRows_six`, `florentineMaxRows_four`--`florentineMaxRows_thirty` |
| Section 2.1, Lemma 3 (`\label{NumbofSolequation}`, lines 246--290) | `PaperLib.Combinatorics.FlorentineArray.Basic`, `PaperLib.Combinatorics.FlorentineArray.Witnesses` | `rowZMod`, `rowPerm`, `numEqShiftFinset`, `card_numEqShiftFinset_le_two`, `numEqShiftFinset_florentineSixBySixZMod`, `exists_tight_numEqShiftFinset` |
| Section 2.2, Lemma 4 (`\label{bent function}`, lines 297--326) | `Papers.arxiv_2308_04837.GeneralizedFrank` | `lowDigit`, `highDigit`, `combineDigits`, `digitsEquiv`, `wrapCarry`, `generalizedFrankSeq`, `periodicCrossCorr_generalizedFrankSeq`, `isPerfectSequence_generalizedFrankSeq`, `not_isPerfectSequence_of_base_root` |
| Section 3, Theorem 1 (`\label{maintheorem}`, Example 1, lines 328--438) | `Papers.arxiv_2308_04837.FlorentineFamily`, `Papers.arxiv_2308_04837.Examples` | `florentineFamily`, `florentineFamilySet`, `norm_periodicCrossCorr_florentineFamily_le`, `maxCrossCorr_florentineFamily_le`, `exists_florentineFamily_maxRows`, `maxCrossCorr_florentineFamily_eq_two_mul_iff`, `norm_periodicCrossCorr_exampleOne`, `maxCrossCorr_exampleOne`, counterexamples |
