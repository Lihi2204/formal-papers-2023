# Pell and Pell-Lucas Numbers as Difference of Two Repdigits (`arXiv:2310.08422v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Pell and Pell-Lucas Numbers as difference of two repdigits*
- **Authors**: Bilizimbéyé Edjeou, Bernadette Faye
- **Source**: [https://arxiv.org/abs/2310.08422](https://arxiv.org/abs/2310.08422) (`arXiv:2310.08422v1`, 2023-10-12; compiled source `main.tex`)
- **Dedication / Copyright Status**: Dedicated to the public domain under the **CC0 1.0 Universal (CC0 1.0) Public Domain Dedication** (no copyright asserted by the original authors under CC0 1.0).
- **Source License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: As stated in Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode), the original work is made available as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in [`Papers/arxiv_2310_08422/`](Papers/arxiv_2310_08422/), together with this `README.md` and [Formalization Notes](#formalization-notes), are an AI-generated formalization adapted from `arXiv:2310.08422v1` and released under the repository Apache 2.0 license. No endorsement by or affiliation with the original authors is implied.

## Scope

This formalization covers all mathematical content in the compiled manuscript `arXiv:2310.08422v1` (Sections 1–3 and the unnumbered section "Proof of Theorem 2", strictly preceding `\end{document}`, excluding `%`-commented draft blocks such as the commented Legendre criterion).

Rather than passing external literature bounds or computational checks as assumptions or leaving small ranges unverified, every Dujella–Pethő reduction, de Weger bound, continued-fraction convergent gap, and exhaustive search (`0 ≤ k ≤ 65`) is proved directly in Lean, replacing SageMath searches with certified `10^68`-, `10^42`-, and `10^28`-scaled interval arithmetic.

## Module Guide

| Module | Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`RepdigitDiff.lean`](Papers/arxiv_2310_08422/RepdigitDiff.lean) | Base-`g` repdigit-difference bounds and fast `O((log_g N)^2)` Boolean recognizer | `pow_pred_le_repunit`, `pow_pred_le_mul_sub_one_repunit_sub`, `isRepdigitDiffMinLen`, `isRepdigitDiffMinLen_eq_true_iff_int` |
| [`Defs.lean`](Papers/arxiv_2310_08422/Defs.lean) | Section 1 and Section 2 height setup: bridges to `Nat.pell`/`Nat.pellLucas`, Binet formulas, size bounds, Diophantine predicates, exponent bounds, `ℚ(1 + √2)`, Weil heights | `pell_intCast_eq_lucasU`, `pellLucas_intCast_eq_lucasV`, `pellAlpha`, `pellBeta`, `pell_size_bounds`, `pellLucas_size_bounds`, `IsPellRepdigitDiff`, `IsPellLucasRepdigitDiff`, `pellField`, `absLogHeight₁_sqrt_two`, `absLogHeight₁_pellAlpha` |
| [`ReductionLemmas.lean`](Papers/arxiv_2310_08422/ReductionLemmas.lean) | Section 2 preliminaries: Matveev lemma, `distInt` and Dujella–Pethő reduction, coprime approximation bound, de Weger inequalities and `x = 0` counterexample | `matveev11_of_paper`, `pellField_matveev_three`, `distInt`, `dujellaPetho_of_pos`, `dujellaPetho_of_paper`, `dujellaPetho_lt_of_eps_le`, `abs_mul_sub_ge_of_coprime_approx`, `weber_repaired`, `weber_nonstrict`, `weber_counterexample_zero` |
| [`ScaledInterval.lean`](Papers/arxiv_2310_08422/ScaledInterval.lean) | Certified integer-scaled interval combinators on `PaperLib.Data.Rat.Interval.ScaledInterval`, nearest-integer gap checks, `2 atanh x` and `-log(1 - u)` series enclosures | `ivSmulNat`, `ivDivNat`, `ivDownscale`, `checkDistIntGap`, `distInt_ge_of_checkDistIntGap`, `ivAtanh2`, `ivNegLogOneSub` |
| [`LogBounds.lean`](Papers/arxiv_2310_08422/LogBounds.lean) | Irrationality of `α^k` and `α^k / √2`, `68`/`42`/`28`-digit log bounds, convergent approximations, BD1/BD2 gaps, `k ≤ 65` decidable checks | `pellAlpha_pow_irrat`, `pellAlpha_pow_div_sqrt_two_irrat`, `absLogHeight₁_nat_div_le`, `tau1_q70_approx`, `tau1_q42_approx`, `distInt_tau2_q46_le`, `isPellRepdigitDiff_iff_of_le_65`, `isPellLucasRepdigitDiff_iff_of_le_65` |
| [`PellProof.lean`](Papers/arxiv_2310_08422/PellProof.lean) | Section 3: Matveev elimination (`k < 1.5 · 10^30`, bootstrapped `k < 3 · 10^16`), BD1/BD2 reductions (`n - m ≤ 35`, `n - m ≤ 19`, `k < 65`), Theorem 1 | `pell_repdigit_diff_iff`, `pell_mem_of_isPellRepdigitDiff`, `pell_repdigit_diff_witnesses` |
| [`PellLucasProof.lean`](Papers/arxiv_2310_08422/PellLucasProof.lean) | Proof of Theorem 2: `n - m = 1 ∧ a₁ = a₂` exclusion via `Q_k % 4 = 2`, Matveev elimination, `a₁ = 9` coprime convergent reduction, BD1/BD2 reductions, Theorem 2, `Q_1 = 5` refutation | `pellLucas_one_ne_five`, `pellLucas_repdigit_diff_iff`, `pellLucas_mem_repaired_iff`, `pellLucas_mem_of_isPellLucasRepdigitDiff`, `pellLucas_repdigit_diff_witnesses` |

## Theorem Mapping

| Source Item | Location (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Equation (1) | Section 1 (`L279`) | `Papers.arxiv_2310_08422.pell_size_bounds` | Unconditional (standard Lean axioms) |
| Equation (2) | Section 1 (`L284`) | `Papers.arxiv_2310_08422.pellLucas_size_bounds` | Unconditional (standard Lean axioms) |
| Equation (3) | Section 1 (`L304`) | `Papers.arxiv_2310_08422.IsPellRepdigitDiff`, `Papers.arxiv_2310_08422.two_mul_lt_add_three_of_pell_eq_diff` | Unconditional (standard Lean axioms) |
| Equation (4) | Section 1 (`L308`) | `Papers.arxiv_2310_08422.IsPellLucasRepdigitDiff`, `Papers.arxiv_2310_08422.two_mul_lt_add_five_of_pellLucas_eq_diff` | Unconditional (standard Lean axioms) |
| Theorem 1 | Section 1 (`L318`) / Section 3 | `Papers.arxiv_2310_08422.pell_repdigit_diff_iff`, `Papers.arxiv_2310_08422.pell_mem_of_isPellRepdigitDiff`, `Papers.arxiv_2310_08422.pell_repdigit_diff_witnesses` | Uses `PaperLib.Real.matveev_linearForm_log` (`witnesses` standard Lean axioms only) |
| Theorem 2 | Section 1 (`L331`) / Proof of Theorem 2 | `Papers.arxiv_2310_08422.pellLucas_repdigit_diff_iff`, `Papers.arxiv_2310_08422.pellLucas_mem_repaired_iff`, `Papers.arxiv_2310_08422.pellLucas_mem_of_isPellLucasRepdigitDiff`, `Papers.arxiv_2310_08422.pellLucas_repdigit_diff_witnesses`, `Papers.arxiv_2310_08422.pellLucas_one_ne_five` | Repaired (`Q_1 = 2 ≠ 5`; uses `PaperLib.Real.matveev_linearForm_log`) |
| Equation (5) | Section 2 (`L357`) | `NumberField.absLogHeight₁_add_le`, `NumberField.absLogHeight₁_sub_le`, `NumberField.absLogHeight₁_mul_le`, `NumberField.absLogHeight₁_inv`, `NumberField.absLogHeight₁_pow`, `Papers.arxiv_2310_08422.absLogHeight₁_sqrt_two`, `Papers.arxiv_2310_08422.absLogHeight₁_pellAlpha`, `Papers.arxiv_2310_08422.absLogHeight₁_nat_div_le` | Unconditional (standard Lean axioms) |
| Theorem 3 | Section 2 (`L364`) | `Papers.arxiv_2310_08422.matveev11_of_paper`, `Papers.arxiv_2310_08422.pellField_matveev_three` | Uses `PaperLib.Real.matveev_linearForm_log` |
| Lemma 1 | Section 2 (`L385`) | `Papers.arxiv_2310_08422.dujellaPetho_of_paper`, `Papers.arxiv_2310_08422.dujellaPetho_lt_of_eps_le` | Unconditional (standard Lean axioms) |
| Lemma 2 | Section 2 (`L415`) | `Papers.arxiv_2310_08422.weber_repaired`, `Papers.arxiv_2310_08422.weber_nonstrict`, `Papers.arxiv_2310_08422.weber_counterexample_zero` | Repaired (`x = 0` counterexample; standard Lean axioms) |

## Axioms

All declarations in `Papers.arxiv_2310_08422` depend only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the single `PaperLib` `@[megatheorem]` declaration `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev's 2000 lower bound for linear forms in logarithms, invoked via `PaperLib.Real.matveev_linearForm_log`). All concrete witnesses, size bounds, height bounds, Dujella–Pethő reductions, de Weger inequalities, and finite-range checks (`k ≤ 65`) use standard Lean axioms only.

## Non-Vacuity & Proof Structure

Every main predicate and elimination bound is exercised on the paper's actual solutions (`Papers.arxiv_2310_08422.isPellRepdigitDiff_six`, `Papers.arxiv_2310_08422.not_isPellRepdigitDiff_one`, `Papers.arxiv_2310_08422.isPellLucasRepdigitDiff_seven`, `Papers.arxiv_2310_08422.not_isPellLucasRepdigitDiff_six`, `Papers.arxiv_2310_08422.pell_repdigit_diff_witnesses`, `Papers.arxiv_2310_08422.pellLucas_repdigit_diff_witnesses`).

Two minor mathematical gaps in the original reduction proof scripts are filled cleanly without altering the main theorems:
1. For `n - m = 1` in Theorem 2, `a₁ = a₂` gives `Q_k = a₁ · 10^m`, which is ruled out directly for `k ≥ 66` (`m ≥ 2` forces `4 ∣ Q_k`, contradicting `Q_k % 4 = 2`, while `m = 1` gives `Q_k ≤ 90 < Q_66`), and the case `n = m` (`d = 0`, `a₂ < a₁`) is handled uniformly alongside `n > m` in `pell_lambda2_bound` and `pellLucas_lambda2_bound` rather than invoking external repdigit classifications.
2. When `a₁ = 9` in Theorem 2, the linear form is homogeneous (`μ₁ = 0`); we certify `n - m ≤ 35` and `n - m ≤ 19` directly using `abs_mul_sub_ge_of_coprime_approx` on the convergents `p₇₀/q₇₀` and `p₄₂/q₄₂` of `τ₁ = log α / log 10`.

## Formalization Notes

This section records the verified mathematical discrepancies between the compiled manuscript `main.tex` (`arXiv:2310.08422v1`) and the formalized results, together with brief formalization notes on intermediate proof computations in Section 3 and the unnumbered section "Proof of Theorem 2".

---

### 1. Theorem 2 (`main.tex:331–343`, `arXiv:2310.08422v1`) — `Q_1 = 5` Listing

- **Compiled source statement**: Theorem 2 asserts that if $Q_k$ is expressible as a difference of two base-10 repdigits, then $Q_k \in \{2, 5, 6, 14, 34, 82, 478\}$, listing $Q_1 = 5 = 11 - 6$ among the solutions.
- **Discrepancy**: By definition (`main.tex:273`), the Pell-Lucas sequence satisfies $Q_0 = Q_1 = 2$ and $Q_{n+2} = 2 Q_{n+1} + Q_n$, so $Q_1 = 2 \neq 5$. Moreover, a straightforward two-step induction shows $Q_n \equiv 2 \pmod 4$ for every $n \ge 0$, so $5$ does not occur anywhere in the sequence $(Q_n)_{n \ge 0}$. (Note that $Q_1 = 2$ does satisfy $Q_1 = 11 - 9$, matching $Q_0 = 2 = 11 - 9$.)
- **Formalized counterexample**:
  - `Papers.arxiv_2310_08422.pellLucas_one_ne_five : Nat.pellLucas 1 ≠ 5` (`Papers/arxiv_2310_08422/PellLucasProof.lean`)
  - `Papers.arxiv_2310_08422.pellLucas_mod_four : ∀ n : ℕ, Nat.pellLucas n % 4 = 2` (`Papers/arxiv_2310_08422/Defs.lean`)
  - `Papers.arxiv_2310_08422.pellLucas_ne_five : ∀ n : ℕ, Nat.pellLucas n ≠ 5` (`Papers/arxiv_2310_08422/Defs.lean`)
- **Repaired formalization**:
  - `Papers.arxiv_2310_08422.pellLucas_repdigit_diff_iff` establishes exact index characterization `IsPellLucasRepdigitDiff k ↔ k ∈ ({0, 1, 2, 3, 4, 5, 7} : Finset ℕ)` for all `k : ℕ`.
  - `Papers.arxiv_2310_08422.pellLucas_mem_repaired_iff` establishes the exact iff characterization `IsPellLucasRepdigitDiff k ↔ Nat.pellLucas k ∈ ({2, 6, 14, 34, 82, 478} : Finset ℕ)`, while `Papers.arxiv_2310_08422.pellLucas_mem_of_isPellLucasRepdigitDiff` also confirms containment in the larger set `{2, 5, 6, 14, 34, 82, 478}` written in Theorem 2.
  - `Papers.arxiv_2310_08422.pellLucas_repdigit_diff_witnesses` certifies the explicit identities including `(Nat.pellLucas 1 : ℤ) = (1 * Nat.repunit 10 2 : ℤ) - (9 * Nat.repunit 10 1 : ℤ)` (`2 = 11 - 9`).

---

### 2. Lemma 2 (`main.tex:415–422`, `arXiv:2310.08422v1`) — Strict Inequalities at `x = 0`

- **Compiled source statement**: Lemma 2 states that for $a, x \in \mathbb{R}$ with $0 < a < 1$ and $|x| < a$,
  $$|\log(x + 1)| < \frac{-\log(1 - a)}{a} \cdot |x| \qquad \text{and} \qquad |x| < \frac{a}{1 - e^{-a}} \cdot |e^x - 1|.$$
- **Discrepancy**: At $x = 0$ (which satisfies $|0| = 0 < a$ for every $0 < a < 1$), both sides of each inequality evaluate to $0$, so strict inequality $0 < 0$ fails.
- **Formalized counterexample**:
  - `Papers.arxiv_2310_08422.weber_counterexample_zero` (`Papers/arxiv_2310_08422/ReductionLemmas.lean`), instantiated at `a = 1 / 2`, `x = 0`, proving `0 < a ∧ a < 1 ∧ |x| < a` while both strict inequalities fail.
- **Repaired formalization**:
  - `Papers.arxiv_2310_08422.weber_repaired` proves the strict inequalities under the added hypothesis `x ≠ 0`.
  - `Papers.arxiv_2310_08422.weber_nonstrict` proves the non-strict (`≤`) inequalities for all `|x| < a` including `x = 0`.

---

### 3. Formalization Notes on Section 3 and "Proof of Theorem 2" Intermediate Proof Computations

The following minor typographical and numerical slips appear in intermediate proof displays of Section 3 and the unnumbered section "Proof of Theorem 2" (`arXiv:2310.08422v1`) without affecting the main Diophantine classifications (Theorems 1 and 2):

- **Section 3 (Equation (10), `main.tex:478–483`)**: The inequality `10.12 · 10^{m-n}` in the display before Equation (10) writes `10.12` (with `9.81` inside `\log(9.81)`), and Equation (10) writes `(m - n) \log 10` rather than `(n - m) \log 10`. `PellProof.lean` (`pell_matveev_step1`) proves `((n - m : ℕ) : ℝ) * Real.log 10 < 23026 / 10000 + 3936437295666 * (648 / 100) * (1 + Real.log k)` (using the tighter height bound `A_3 = 648 / 100` rather than `10.9`, and `Real.log (981 / 100) ≤ 23026 / 10000`), giving the certified initial bound `k < 1.5 · 10^30` (used uniformly in place of the rounded `1.25 · 10^29`).
- **Section 3 (Equations (13) and (16), `main.tex:502, 569, 584`)**: Equation (13) places `2√2` in the denominator (`(a₁ - a₂ 10^{m-n}) / (9 · 2√2)`) and Equation (16) puts `9 · 2√2` in the denominator when rearranging `P_k = (α^k - β^k) / (2√2)`, whereas dividing `P_k` by `α^k / (2√2)` puts `2√2` in the numerator (`2√2 (a₁ - a₂ 10^{m-n}) / 9`). `PellProof.lean` and `LogBounds.lean` (`distInt_mu2Pell_q46_ge`) use the exact factor `2√2 (a₁ - a₂ 10^{m-n}) / 9`. (The stray `0 < 0 < ...` typo in Equations (16) and (29) is likewise cleaned up.)
- **Section 3 (before Equation (15), `main.tex:541`)**: The text writes `Choosing a := 0.1` alongside `0.981` and `-log(1 - 0.981) / 0.981`; in `PellProof.lean`, `n - m ≥ 2` restricts the perturbation strictly below `1 / 10`, allowing `a = 1 / 10` cleanly.
- **Section 3 (convergent indices in Equations (15)–(16), `main.tex:555–595`)**: The text alternates between `q_{67}` and `q_{68}` for `τ₁ = log α / log 10` and between `q_{42}` and `q_{44}` for `τ₂ = log 10 / log α`. `LogBounds.lean` uses certified explicit convergent values `q₇₀(τ₁)` (`qConvTau1Big`), `q₄₂(τ₁)` (`qConvTau1Small`), and `q₄₆(τ₂)` (`qConvTau2`), reducing directly to `n - m ≤ 35`, `k < 3 · 10^16`, `n - m ≤ 19`, and `k < 65`.
- **Proof of Theorem 2 (`main.tex:604`)**: The opening sentence swaps the cross-references for Theorem 2 and Equation (4), printing "equation (2)" and "Theorem 4" in the compiled text.
- **Proof of Theorem 2 (Equations (20)–(24), `main.tex:659, 699–711`)**: Equation (20) omits `\log 10` and reverses the sign (`m - n`), which propagates to the intermediate numerical bound `1.3 · 10^15` before Equation (25). `PellLucasProof.lean` proves `(n - m) * log 10` and carries out the `k < 1.5 · 10^30`, `n - m ≤ 35`, `k < 3 · 10^16`, `n - m ≤ 19`, `k < 65` elimination chain without splitting out an uncertified intermediate `n - m < 1.3 · 10^15` step.
- **Proof of Theorem 2 (`main.tex:720–746, 766–816`)**: Before Equation (25), `a = 0.1` is written where `21 / 10^2` is evaluated (`PellLucasProof.lean` restricts to `2 ≤ n - m` with `9.81 / 10^(n - m) < 1 / 10` so `a = 1 / 10` genuinely applies), the convergent index switches between `q_{70}` and `q_{38}`, the `a₁ = 9` bound uses explicit coprime convergent approximation via `abs_mul_sub_ge_of_coprime_approx`, and in the final BD2 reduction Equation (29) (`main.tex:813–815`) writes `B = 10` rather than `B = α` (and mixes `q_{68}` and `q_{69}`); `PellLucasProof.lean` applies `dujellaPetho_of_pos` with base `B = α` against `q₄₆(τ₂)` (`qConvTau2`), directly obtaining `k < 65`.
