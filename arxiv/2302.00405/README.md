# Rudin–Shapiro Sums Via Automata Theory and Logic (`arXiv:2302.00405v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Narad Rampersad and Jeffrey Shallit, *Rudin-Shapiro Sums Via Automata
Theory and Logic* (`arXiv:2302.00405v3`, 2023).

## Formalization Notes

Notes on compiled statements and figures in Narad Rampersad and Jeffrey Shallit, *Rudin-Shapiro
Sums Via Automata Theory and Logic* (`arXiv:2302.00405v3`, `rssums3.tex`):

1. **Zero count of $t(n)$ on $[0, 4^m / 2)$ at $m = 0$ (`rssums3.tex:1190`, `arXiv:2302.00405v3`,
   Section 9, Theorem 28, part (a))**
   - **Compiled statement**: For $n \in [0, 4^m / 2)$, $0$ appears as a value of $t(n)$ exactly
     $2^{m - 1}$ times, and $k$ appears exactly $2^m - k$ times for $1 \le k < 2^m$.
   - **Note**: The prose omits the hypothesis $m \ge 1$ for the $k = 0$ formula $2^{m - 1}$
     (whereas the accompanying `counta1` and `counta2` formulas in `rssums3.tex:1201-1204`
     explicitly include `x > 1`, i.e. $4^m > 1 \iff m \ge 1$). At $m = 0$, the condition
     $2n < 4^0$ holds only at $n = 0$, where $t(0) = 1 \ne 0$, giving $0$ occurrences of $0$
     rather than $2^{0 - 1} = 1/2$.
   - **Lean counterexample**:
     `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_zero_half_four_pow_zero_counterexample`
     (`Papers/arxiv_2302_00405/PreimageCounting.lean`).
   - **Formalized statement**: For every $m \ge 1$, $0$ appears as $t(n)$ for $n \in [0, 4^m / 2)$
     exactly $2^{m - 1}$ times (and for $1 \le k < 2^m$, which automatically entails $m \ge 1$,
     $k$ appears $2^m - k$ times), proved in
     `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_zero_lt_half_four_pow` and
     `Papers.arxiv_2302_00405.card_rudinShapiroT_eq_lt_half_four_pow`
     (`Papers/arxiv_2302_00405/PreimageCounting.lean`).

2. **Maximum of $s'(n)$ on $[4^k, 4^{k + 1})$ (`rssums3.tex:1416-1421`, `arXiv:2302.00405v3`,
   Section 11, Theorem 33, part (c), second paragraph)**
   - **Compiled statement**: For $k \ge 0$, the maximum value of $s'(n)$ for
     $n \in [4^k, 4^{k + 1})$ is $3 \cdot 4^{k - 1} - 2$ and $s'(n)$ attains this value only when
     $n = 4^{k + 1} - 1$.
   - **Note**: For every $k \neq 3$, the printed expression $3 \cdot 4^{k - 1} - 2$ differs
     from $s'(4^{k + 1} - 1)$. In particular, Table 2 (`rssums3.tex:1367`) gives $s'(3) = 4$ for
     $k = 0$ (whereas $3 \cdot 4^{-1} - 2 = -5/4$) and $s'(15) = 10$ for $k = 1$ (whereas
     $3 \cdot 4^0 - 2 = 1$).
   - **Lean counterexample**:
     `Papers.arxiv_2302_00405.rudinShapiroSPrime_max_printed_formula_counterexample`
     (`Papers/arxiv_2302_00405/ZeroZeroExtrema.lean`).
   - **Formalized statement**: For every $k \ge 0$, the maximum value of $s'(n)$ for
     $n \in [4^k, 4^{k + 1})$ is $3 \cdot 2^{k + 1} - 2$, attained uniquely at $n = 4^{k + 1} - 1$,
     proved in `Papers.arxiv_2302_00405.isGreatest_rudinShapiroSPrime_four_pow_Ico` and
     `Papers.arxiv_2302_00405.rudinShapiroSPrime_eq_max_four_pow_iff`
     (`Papers/arxiv_2302_00405/ZeroZeroExtrema.lean`).

3. **Upper bound for $t'(n)$ (`rssums3.tex:1435-1436`, `arXiv:2302.00405v3`, Section 11,
   Theorem 33, part (f))**
   - **Compiled statement**: For $n \ge 0$ we have $-\sqrt{24n/7} \le t'(n) \le 0$.
   - **Note**: As seen in Table 2 (`rssums3.tex:1368`) and the preceding remark working with
     the nonnegative shift $1 - t'(n)$ (`rssums3.tex:1378-1381`), $t'(n) = 1 > 0$ at
     $n = 0, 2, 10$ and more generally whenever $3n = 2(4^m - 1)$ for $m \ge 0$.
   - **Lean counterexample**:
     `Papers.arxiv_2302_00405.rudinShapiroTPrime_pos_counterexample`
     (`Papers/arxiv_2302_00405/ZeroZeroExtrema.lean`).
   - **Formalized statement**: For all $n \ge 0$, $-\sqrt{24n/7} \le t'(n) \le 1$; moreover,
     $t'(n) = 1$ if and only if $3n = 2(4^m - 1)$ for some $m \ge 0$, and $t'(n) \le 0$ for all
     other $n \ge 0$, proved in `Papers.arxiv_2302_00405.rudinShapiroTPrime_bounds_repaired`,
     `Papers.arxiv_2302_00405.rudinShapiroTPrime_eq_one_iff`, and
     `Papers.arxiv_2302_00405.rudinShapiroTPrime_le_zero_of_ne`
     (`Papers/arxiv_2302_00405/ZeroZeroExtrema.lean`).

## Source & Attribution

- **Title**: *Rudin-Shapiro Sums Via Automata Theory and Logic*
- **Author(s)**: Narad Rampersad, Jeffrey Shallit
- **Copyright**: Copyright © 2023 Narad Rampersad, Jeffrey Shallit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.00405 (`arXiv:2302.00405v3`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, automaton construction, lemma, proposition, theorem, corollary, and
remark across Sections 1–11 (Theorems, Lemmas, Corollaries, and Remarks 1–33 of `rssums3.tex`,
including Remarks 2–4 and 7) is formalized inside `namespace Papers.arxiv_2302_00405` and proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproved conjecture hypotheses.

Canonical upstream carriers reused include `TauCeti.rudinShapiro`, `TauCeti.rudinShapiroSign`,
`TauCeti.rudinShapiroSum`, `TauCeti.rudinShapiroAltSum`, `TauCeti.DFAO`, `TauCeti.IsAutomatic`,
`Real.SignedDigit`, and Mathlib's `DFA`, `RegularExpression`, `Nat.digits` / `Nat.ofDigits`,
`openSegment` / `segment`, `Filter.liminf`, and `Real.sqrt`.

## Module Map

| Module | Source Coverage (`rssums3.tex`) | Highlights |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 1, 2, and 4 (Theorem 5, Lemmas 6 and 8, Remark 7) | Inclusive sums `rudinShapiroS` ($s(n)$) and `rudinShapiroT` ($t(n)$), Table 1, most-significant-digit evaluations `msdValue` / `msdDigits`, coupled binary and base-$4$ recurrences, parity invariants, positivity $s(n) \ge 1$ and nonnegativity $t(n) \ge 0$, and core auxiliary functions $M_k$, $\omega(k)$, $m(k)$, $\alpha(k)$, $\alpha'(k)$ |
| `Automata.lean` | Section 3 and Section 4, Remark 7 (Figures 1–4, Theorem 1, Remarks 2–4) | Base-$4$ Rudin–Shapiro DFAO (`rs4DFAO` and Figure 1 `fig1Rs4DFAO` matching `rs4.pdf`), $4$-automaticity, $(b_1, b_2)$-synchronization (`IsSynchronizedBy`, `IsSynchronized`), discrepancy DFAs `rssDFA` / `rstDFA`, Myhill–Nerode minimized figure automata `synch1DFA` ($7$ live states, `ss.pdf`) and `synch2DFA` ($8$ live states, `tt.pdf`), signed-digit automaton `bm2DFA` (Figure 4, `bm2.pdf`), unique output existence, and inductive proof of Theorem 1 |
| `DyadicExtrema.lean` | Section 4 (Theorem 9) and Section 5 (Theorems 11–12) | Extrema of $s(n)$ on $[4^k, 4^{k+1}-1]$ (minimum $2^k + 1$ at $4^k$ and $(5 \cdot 4^k - 2)/3$, maximum $2^{k+2} - 1$ at $M_k$), dyadic shift recurrences for $s(n)$ and $t(n)$, and maximizers on $[2^{2k}, 2^{2k+1})$ |
| `LastOccurrence.lean` | Subsection 4.1 (Theorem 10) | `IsGreatest` characterization and strict monotonicity of $\omega(k)$, $(2, 4)$-synchronization of $\omega(k)$ and $\omega(n+1) - \omega(n)$, recurrences $\omega(2n) = 4\omega(n) + 3$ and $\omega(2n+1) = 4\omega(n+1) + 2$ ($n \ge 2$, $n + 1 \ne 2^r$), and sharp bound $\omega(s(n)) \le (10n - 2)/3$ with equality at $n = 2^{2i+1}$ |
| `SpecialValues.lean` | Section 6 (Theorems 13–17) | Special values of $s$ and $t$ (parts (a)–(l)), base-$4$ regular expressions for $t(n) = 0$ and $s(n) = t(n)$, half-block maxima of $t$ on $[4^k, 2 \cdot 4^k - 1]$ and $[2 \cdot 4^k, 4^{k+1} - 1]$, and pseudo-square shift identities (parts (a1)–(e)) |
| `Inequalities.lean` | Section 7 (Theorems 18, 22, 24; Lemmas 19, 20, 23, 25; Corollaries 21, 26) | Unboundedness of $s$ and $t$, pseudo-square bounds $(3n+7)/5 \le m(s(n)) \le 3n+1$ with infinite equality sets, lower bound $s(n) \ge \sqrt{(3n+7)/5}$, exceptional set $\{0,2\}^* \cup \{0,2\}^* 1 \{1,3\}^*$, interval partition $I_k$ and $J_{k,i} = [M_k - M_i, M_k - M_{i-1})$, upper bound $s(n) \le \sqrt{6n}$, $m(t(n)) \le n + 1$ with $(0 \cup 11^*0)^* 3^*$ equality characterization, $t(n) \le \sqrt{3n}$, and $\omega(k) \le \frac{5}{3} m(k) \le \frac{5}{3} k^2$ |
| `PreimageCounting.lean` | Section 8 (Theorem 27) and Section 9 (Theorem 28) | Injectivity and exact range of $n \mapsto (s(n), t(n), a(n))$, $\#\{k \mid s(k) = n\} = n$, infinitude of $\{n \mid t(n) = k\}$, and exact value counts of $t$ on $[0, 4^m/2)$ ($m \ge 1$) and $[0, 4^m)$ |
| `PlaneCurve.lean` | Subsection 9.1 (Figure 11, Theorems 29–30) and Section 10 (Theorems 31–32) | $3$-live-state $(2, 4)$-synchronized `alphaDFA`, $(2, 4)$-synchronization and closed forms $\alpha(k) = m(k)/2 - (2 \cdot 4^{\ell-1} + 1)/3$ and $\alpha'(k) = m(k) - 1$, lattice-point characterization and multiplicity $\le 2$ for $P_n = (s(n), t(n))$, and non-self-intersection on unordered lattice edges, open segments `openSegment ℝ`, and closed segments `segment ℝ` |
| `ZeroZeroAnalogue.lean` | Section 11 (Table 2, Theorem 33 (a)–(b)) | Overlapping `00`-count `count00`, $a'(n)$, $s'(n)$, $t'(n)$, Table 2 values ($0 \le n \le 15$), coupled binary and base-$4$ recurrences, and $(4, 2)$-synchronization of $s'(n)$ and $1 - t'(n)$ |
| `ZeroZeroExtrema.lean` | Section 11 (Theorem 33 (c)–(f)) | Extrema of $s'(n)$ on $[4^k, 4^{k+1})$, bounds $3\sqrt{n}/2 \le s'(n) \le \sqrt{75n/7}$, $\liminf_{n \to \infty} s'(n)/\sqrt{n} = \sqrt{3}$, global bounds $-\sqrt{24n/7} \le t'(n) \le 1$ and $t'(n) = 1 \iff \exists m, \, 3n = 2(4^m - 1)$, plus counterexamples for the two typographical formulas in parts (c) and (f) |

## Source Statement Notes

Three minor compiled-statement notes (the omitted $m \ge 1$ condition for $2^{m-1}$ at $m = 0$ in
Theorem 28(a), and two typographical expressions in the unproved concluding Theorem 33(c) and
Theorem 33(f)) are documented with formal counterexamples and sharp amended theorems in
`## Formalization Notes`.
