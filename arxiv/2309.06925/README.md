# On Some Unramified Families of Motivic Euler Sums (`arXiv:2309.06925v1`)

Lean 4 formalization of **Ce Xu** and **Jianqiang Zhao**, *On some unramified families of motivic Euler sums*, `arXiv:2309.06925v1` (*Journal of Number Theory*, 2025, DOI `10.1016/j.jnt.2024.11.009`).

## Formalization Notes

The notes below record four minor typographical and boundary-term discrepancies encountered while formalizing **Ce Xu** and **Jianqiang Zhao**, *On some unramified families of motivic Euler sums*, `arXiv:2309.06925v1` (`main.tex`). None of the three coaction boundary discrepancies affect the validity of the main theorems: in each case, the surviving boundary cut produces an explicit pure tensor that matches across both sides of the equation under the inductive hypothesis.

---

### 1. Proposition 2.3 (`prop-singleES`), Equation `(2.4)` (`equ:2sd`, `main.tex:535–538`, `arXiv:2309.06925v1`)

- **Compiled source statement**: For $m = 2s \ge 2$ and $d \ge 1$, Proposition 2.3 (`\label{prop-singleES}`) states $\zeta^{\mathfrak{m}}(\{\overline{2s}\}_d) = c\,\zeta^{\mathfrak{m}}(2sd)$ with
  $$c = \frac{-2\,(2sd)!}{16^{sd}\,B_{2sd}} \sum_{\substack{\sum_{j=1}^s n_j = sd \\ n_j \in \mathbb{N}_0\;\forall j}} \left( \prod_{j=1}^s \frac{\bigl(1 + e^{\frac{\pi i}{2s}}\bigr)^{2n_j+1} + \bigl(1 - e^{\frac{\pi i}{2s}}\bigr)^{2n_j+1}}{2\,(2n_j+1)!} \, e^{\frac{\pi i}{s}\sum_{j=1}^{m} (2j-1)n_j} \right) \in \mathbb{Q},$$
  citing Shen and He (`[ShenHe2021, Thm. 2]`, *J. Number Theory* 228 (2021), 8–21).
- **Note**: Relative to Theorem 2 of Shen–He (2021), the displayed formula in `(2.4)` has two typographical slips:
  1. In the exponent $\frac{\pi i}{s}\sum_{j=1}^{m} (2j-1)n_j$, the upper limit is printed as $m$ ($= 2s$), whereas the composition tuple $(n_1, \dots, n_s)$ is defined only for $1 \le j \le s$.
  2. The outer parentheses place the factor $e^{\frac{\pi i}{s}\sum_{j=1}^s (2j-1)n_j}$ inside the scope of $\prod_{j=1}^s$ (raising it to the $s$-th power), whereas in Shen–He (2021, Theorem 2) the exponential factor multiplies $\prod_{j=1}^s (\cdots)$ once per tuple $(n_1, \dots, n_s)$ (equivalently, $\prod_{j=1}^s \bigl(\cdots \, e^{\frac{\pi i}{s}(2j-1)n_j}\bigr)$).
- **Compiling Lean counterexample**: At $(s, d) = (2, 1)$ ($m = 4 \ge 2$, $d = 1 \ge 1$), `Papers.arxiv_2309_06925.prop23LiteralParenthesized` evaluates the formula with upper limit $s$ and the exponential factor placed inside $\prod_{j=1}^s$ (using $0$-based $j \in \mathrm{Fin}\,s$, where $2j + 1 = 2(j + 1) - 1$). Theorem `Papers.arxiv_2309_06925.prop23_literalParenthesized_two_one_not_rat` (`OneBarTwoOne.lean`, proved under standard Lean axioms) shows that this parenthesization evaluates to $(-13 + 15i)/8 \notin \mathbb{Q}$ and differs from the true rational coefficient $c(2, 1) = -7/8$ (`MultipleZeta.shenHeCoeff_two_one`).
- **Formalized statement**: `MultipleZeta.shenHeCoeff` (`AlternatingEvenBlock.lean`) places $\exp\!\bigl(\frac{\pi i}{s}\sum_{j=1}^s (2j-1)n_j\bigr)$ outside $\prod_{j=1}^s$ with upper limit $s$; `MultipleZeta.eulerSum_replicate_neg_even` and `MultipleZeta.exists_rat_eq_shenHeCoeff` prove Shen–He's theorem and rationality under standard Lean axioms, and `Papers.arxiv_2309_06925.prop_singleES_even` (`SingleEulerSum.lean`) proves the motivic identity `(2.4)` for all $s \ge 1, d \ge 1$.

---

### 2. Section 5, Subsubsection 5.2.2 (`\label{sec:D_6n+5-bar21bar2}`, `main.tex:1837–1893`, `arXiv:2309.06925v1`)

- **Compiled source statement**: In the inductive step for `(1.5)` (`\label{equ:bar21bar2Motivic}`), Subsubsection 5.2.2 (`$r = 6n + 5$`, lines 1838–1840 and 1893) states that $D_{6n+5} \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k, \overline{2})$ vanishes because "$\rho(\{\overline{2}, 1\}_k, \overline{2})$ has period 6 so that every cut of $D_{6n+5}$ starts and ends with the same number", and concludes that `(5.5)` (`\label{equ:D_rbar21bar2}`) "actually vanishes on both sides" for $r = 6n + 5$.
- **Note**: Periodicity of the interior word $w = \rho(\{\overline{2}, 1\}_k, \overline{2})$ (of length $3k + 2$) equates $a_p$ and $a_{p + 6n + 6}$ for all cuts $1 \le p \le 3k + 2 - r$ (including the right-boundary cut, where $a_p = 1 = a_{3k+3}$ when $k$ is odd and $a_p = \overline{1}$ matches an interior $\overline{1}$ when $k$ is even), so every cut with $p \ge 1$ vanishes. At the left boundary $p = 0$, however, $a_0 = 0$ whereas $a_{6n+6} = -1$ (for even $k$) or $a_{6n+6} = +1$ (for odd $k$), so the $p = 0$ boundary cut has distinct endpoints for all $k$ (`pWord6_cutSum_mod_five` in `BarTwoOneUnramified.lean`). Likewise, on the right-hand side $-\sum_{\alpha+\beta=k} (-1)^\alpha D_{6n+5} \zeta^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$, the alternating sign leaves one matching uncanceled boundary tensor.
- **Compiling Lean counterexample**: At $n = 0, r = 5, k = 2$ ($r = 5 < 3k + 2 = 8$), `Papers.arxiv_2309_06925.sec522_cut_endpoints_ne` (`BarTwoOne.lean`, proved under standard Lean axioms) refutes the same-endpoint claim directly by showing $a_0 = 0 \ne -1 = a_6$ at $p = 0$. Furthermore, `Papers.arxiv_2309_06925.sec522_deriv_five_bar21bar2_two` and `Papers.arxiv_2309_06925.sec522_rhs_deriv_five_two` evaluate both sides explicitly:
  $$D_5 \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_2, \overline{2}) = \zeta^{\mathfrak{l}}(\overline{2}, 1, \overline{2}) \otimes \zeta^{\mathfrak{m}}(1, \overline{2}),$$
  $$D_5\Bigl(-\sum_{\alpha+\beta=2} (-1)^\alpha \zeta^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)\Bigr) = -\Bigl(\sum_{\alpha+\beta=1} (-1)^\alpha \zeta^{\mathfrak{l}}(3_\alpha, 2, 3_\beta)\Bigr) \otimes \zeta^{\mathfrak{m}}(3),$$
  where the right tensor factor $\zeta^{\mathfrak{m}}(1, \overline{2}) = \frac{1}{8}\zeta^{\mathfrak{m}}(3)$ is unconditionally nonzero (`Papers.arxiv_2309_06925.sec522_idxOneBar2_one_ne_zero`), and the pure tensor is nonzero whenever $\zeta^{\mathfrak{l}}(\overline{2}, 1, \overline{2}) \ne 0$ in $\mathcal{L}^2_5$ (`Papers.arxiv_2309_06925.sec522_deriv_five_bar21bar2_two_ne_zero`).
- **Amended derivation**: For all $k \ge 1$ and odd $q = 2n + 1 < k$ ($r = 3q + 2 = 6n + 5 < 3k + 2$), `Papers.arxiv_2309_06925.deriv_mod_five_idxBar21Bar2` (`BarTwoOneWords.lean`) and `Papers.arxiv_2309_06925.deriv_mod_five_sumAltMotivicThreeTwoThree` (`BarTwoOneDeriv.lean`) establish
  $$D_{3q+2} \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k, \overline{2}) = \zeta^{\mathfrak{l}}(\{\overline{2}, 1\}_q, \overline{2}) \otimes \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_{k-q}),$$
  $$D_{3q+2}\Bigl(-\sum_{\alpha+\beta=k} (-1)^\alpha \zeta^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)\Bigr) = -\Bigl(\sum_{\alpha+\beta=q} (-1)^\alpha \zeta^{\mathfrak{l}}(3_\alpha, 2, 3_\beta)\Bigr) \otimes \zeta^{\mathfrak{m}}(3_{k-q}),$$
  which agree after scaling by $2^{3k+1} = 2^{3q+1} \cdot 2^{3(k-q)}$ using `(1.4)` and the inductive hypothesis at $q < k$ (`Papers.arxiv_2309_06925.bar21bar2_motivic_step`, `BarTwoOne.lean`).

---

### 3. Section 5, Subsubsection 5.3.2 (`main.tex:2004–2006`, `arXiv:2309.06925v1`)

- **Compiled source statement**: In the inductive step for `(1.6)` (`\label{equ:bar21Motivic}`), Subsubsection 5.3.2 (`$r = 6n + 5$`, lines 2004–2006) states that the argument of Subsubsection 5.2.2 implies that both sides of `(5.11)` (`\label{equ:D_rbar21k}`) vanish when $r = 6n + 5$.
- **Note**: For $r = 6n + 5 < 3k$ ($q = 2n + 1 < k$), every cut on $\rho(\{\overline{2}, 1\}_k)$ with $p \ge 1$ vanishes by periodicity, whereas the left-boundary cut at $p = 0$ has $a_0 = 0 \ne a_{6n+6} \in \{\pm 1\}$ for every $k$ (both even and odd) and survives (`pWord6_cutSum_mod_five`), matching the surviving boundary tensor on $-2\sum_{\alpha+\beta=k-1}(-1)^\alpha D_{6n+5}\zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)$.
- **Compiling Lean counterexample**: At $n = 0, r = 5, k = 3$ ($r = 5 < 3k = 9$), `Papers.arxiv_2309_06925.sec532_cut_endpoints_ne` (`BarTwoOne.lean`, proved under standard Lean axioms) shows that the $p = 0$ cut on $\rho(\{\overline{2}, 1\}_3)$ has $a_0 = 0 \ne -1 = a_6$. Theorems `Papers.arxiv_2309_06925.sec532_deriv_five_bar21_three` and `Papers.arxiv_2309_06925.sec532_rhs_deriv_five_three` evaluate both sides explicitly:
  $$D_5 \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_3) = \zeta^{\mathfrak{l}}(\overline{2}, 1, \overline{2}) \otimes \zeta^{\mathfrak{m}}(1, \overline{2}, 1),$$
  $$D_5\Bigl(\zeta^{\mathfrak{m}}(3_3) - 2\sum_{\alpha+\beta=2}(-1)^\alpha \zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)\Bigr) = -2\Bigl(\sum_{\alpha+\beta=1}(-1)^\alpha \zeta^{\mathfrak{l}}(3_\alpha, 2, 3_\beta)\Bigr) \otimes \zeta_1^{\mathfrak{m}}(3),$$
  where the right tensor factor $\zeta^{\mathfrak{m}}(1, \overline{2}, 1)$ is unconditionally nonzero (`Papers.arxiv_2309_06925.sec532_idxOneBar2One_one_ne_zero`, via `ell_one_1_bar2_1_real_neg`), and the pure tensor is nonzero whenever $\zeta^{\mathfrak{l}}(\overline{2}, 1, \overline{2}) \ne 0$ in $\mathcal{L}^2_5$ (`Papers.arxiv_2309_06925.sec532_deriv_five_bar21_three_ne_zero`).
- **Amended derivation**: `Papers.arxiv_2309_06925.deriv_mod_five_idxBar21` (`BarTwoOneWords.lean`) and `Papers.arxiv_2309_06925.deriv_mod_five_rhs_bar21` (`BarTwoOneDeriv.lean`) give, for odd $q < k$,
  $$D_{3q+2} \zeta^{\mathfrak{m}}(\{\overline{2}, 1\}_k) = \zeta^{\mathfrak{l}}(\{\overline{2}, 1\}_q, \overline{2}) \otimes \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_{k-1-q}, 1),$$
  $$D_{3q+2}\Bigl(\zeta^{\mathfrak{m}}(3_k) - 2\sum_{\alpha+\beta=k-1}(-1)^\alpha \zeta_1^{\mathfrak{m}}(3_\alpha, 2, 3_\beta)\Bigr) = -2\Bigl(\sum_{\alpha+\beta=q}(-1)^\alpha \zeta^{\mathfrak{l}}(3_\alpha, 2, 3_\beta)\Bigr) \otimes \zeta_1^{\mathfrak{m}}(3_{k-1-q}),$$
  which match after scaling by $2^{3k} = 2 \cdot 2^{3q+1} \cdot 2^{3(k-1-q)+1}$ via the inductive hypotheses and `oneBar2One_motivic_shifted` (`Papers.arxiv_2309_06925.bar21_motivic_step`, `BarTwoOne.lean`).

---

### 4. Section 6, Subsubsection 6.2.3 (`\label{sec:D_6n+7-1bar2k1}`, `main.tex:2218–2279`, `arXiv:2309.06925v1`)

- **Compiled source statement**: In the inductive step for `(1.7)` (`\label{equ:12bar1Motivic}`), Subsubsection 6.2.3 (`$r = 6n + 7$`, lines 2219–2220 and 2278) states that $D_{6n+7} \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_k, 1) = 0$ and that both sides of `(6.3)` (`\label{equ:D_r1bar2k1}`) vanish for $r = 6n + 7 < 3k + 1$.
- **Note**: Attaching the final component $1$ to $\{1, \overline{2}\}_k$ changes the right boundary of $\rho(\{1, \overline{2}\}_k, 1)$ (of length $3k + 1$). For even $q = 2n + 2 \le k - 1$ ($r = 3q + 1 = 6n + 7 < 3k + 1$), all cuts at $0 \le p < 3k - 6n - 6$ cancel in pairs or by antisymmetry (including $p = 0$ against $p = 1$ via path reversal when $k$ is even), whereas the right-endpoint cut at $p = 3k - 6n - 6$ ($a_p = 0 \ne 1 = a_{3k+2}$) lacks a partner and survives for every $k$, both even and odd (`pWord6_cutSum_mod_one` in `BarTwoOneUnramified.lean`). A matching boundary tensor survives on $-3\sum_{\alpha+\beta=k,\, 2 \nmid \beta} D_{6n+7} \zeta^{\mathfrak{m}}(3_\alpha, 1, 3_\beta)$.
- **Compiling Lean counterexample**: At $n = 0, r = 7, k = 3$ ($r = 7 < 3k + 1 = 10$), `Papers.arxiv_2309_06925.sec623_cut_endpoints_ne` (`OneBarTwoOne.lean`, proved under standard Lean axioms) shows that the unpartnered $p = 3$ cut in $\rho(\{1, \overline{2}\}_3, 1)$ has distinct endpoints $a_3 = 0 \ne 1 = a_{11}$. Theorems `Papers.arxiv_2309_06925.sec623_deriv_seven_oneBar2One_three` and `Papers.arxiv_2309_06925.sec623_rhs_deriv_seven_three` evaluate both sides at $k = 3, r = 7$:
  $$D_7 \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_3, 1) = \zeta^{\mathfrak{l}}(\{1, \overline{2}\}_2, 1) \otimes \zeta^{\mathfrak{m}}(1, \overline{2}),$$
  $$D_7\Bigl(-3\sum_{\alpha+\beta=3,\, 2 \nmid \beta} \zeta^{\mathfrak{m}}(3_\alpha, 1, 3_\beta)\Bigr) = -3\Bigl(\sum_{\alpha+\beta=2,\, 2 \nmid \beta} \zeta^{\mathfrak{l}}(3_\alpha, 1, 3_\beta)\Bigr) \otimes \zeta^{\mathfrak{m}}(3),$$
  where the right factor $\zeta^{\mathfrak{m}}(1, \overline{2})$ is unconditionally nonzero (`sec522_idxOneBar2_one_ne_zero`), and the pure tensor is nonzero whenever $\zeta^{\mathfrak{l}}(\{1, \overline{2}\}_2, 1) \ne 0$ in $\mathcal{L}^2_7$ (`Papers.arxiv_2309_06925.sec623_deriv_seven_oneBar2One_three_ne_zero`).
- **Amended derivation**: For all even $q = 2n + 2 \le k$ ($r = 3q + 1 = 6n + 7$), `Papers.arxiv_2309_06925.deriv_mod_one_idxOneBar2One` (`OneBarTwoOne.lean`) and `Papers.arxiv_2309_06925.deriv_mod_seven_sumMotivicThreeOneThree` (`ThreeOneThree.lean`) prove
  $$D_{3q+1} \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_k, 1) = \zeta^{\mathfrak{l}}(\{1, \overline{2}\}_q, 1) \otimes \zeta^{\mathfrak{m}}(\{1, \overline{2}\}_{k-q}),$$
  $$D_{3q+1}\Bigl(\sum_{\alpha+\beta=k,\, 2 \nmid \beta} \zeta^{\mathfrak{m}}(3_\alpha, 1, 3_\beta)\Bigr) = \Bigl(\sum_{\alpha+\beta=q,\, 2 \nmid \beta} \zeta^{\mathfrak{l}}(3_\alpha, 1, 3_\beta)\Bigr) \otimes \zeta^{\mathfrak{m}}(3_{k-q}),$$
  which agree after scaling by $2^{3k-1} = 2^{3q-1} \cdot 2^{3(k-q)}$ using `(1.4)` and the inductive hypothesis at $q < k$ (`Papers.arxiv_2309_06925.oneBar2One_motivic_step`, `OneBarTwoOne.lean`).

## Source & Attribution

- **Title**: *On some unramified families of motivic Euler sums*
- **Author(s)**: Ce Xu, Jianqiang Zhao
- **Copyright**: Copyright © 2025 Ce Xu, Jianqiang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06925 (`arXiv:2309.06925v1`); DOI: https://doi.org/10.1016/j.jnt.2024.11.009; *Journal of Number Theory* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

This formalization introduces no custom axioms and no `sorry`s. In addition to the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), the motivic Euler sum theorems rely on a single `PaperLib` megatheorem pillar:

- `PaperLib.MultipleZeta.exists_canonical_motivicEulerSumRing` (`PaperLib.NumberTheory.MultipleZeta.MotivicDescent`): asserts existence of the canonical Deligne–Brown motivic Euler sum $\mathbb{Q}$-algebra $\mathcal{H}^2$ (Deligne 2010; Brown 2012) satisfying `MultipleZeta.IsCanonicalMotivicEulerSumRing` (graded pieces, Goncharov infinitesimal derivations $D_r$, unramified descent criterion Theorem 2.1, and period map).

All real-analytic identities (`PaperLib.MultipleZeta.zhao_one_neg_two_eval`, `MultipleZeta.eulerSum_replicate_neg_even`, `sum_mzv_three_four_three_eq`, `ell_one_bar21_real`, `ell_one_1_bar2_1_real_neg`) and the counterexamples (`prop23_literalParenthesized_two_one_not_rat`, `sec522_cut_endpoints_ne`, `sec532_cut_endpoints_ne`, `sec623_cut_endpoints_ne`) depend only on the standard Lean 4 axioms.

## Scope & Conditional Hypotheses

All paper-specific definitions, lemmas, propositions, and theorems live inside `namespace Papers.arxiv_2309_06925` and are stated on shared canonical multiple zeta and motivic Euler sum carriers from `PaperLib.NumberTheory.MultipleZeta.{AlternatingEvenBlock,Duality,MotivicEulerSum,MotivicDescent}`.

- **Explicit open-conjecture hypothesis**: Matching Theorem 1.6 (`thm:bar21bar2Motivic`) in `arXiv:2309.06925v1`, the explicit motivic MZV evaluations `(1.5)`–`(1.7)` (`bar21bar2_motivic`, `bar21_motivic`, `oneBar2One_motivic`) and the combined `thm_bar21bar2Motivic` take the real analytic evaluation conjecture Conjecture 1.5 (`MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`) as an explicit hypothesis binder `(hconj : HiroseSatoAlternatingTwoOneConjecture)`. All other main results — Theorem 1.1 (`thm_2bar3Motivic`), Theorem 1.2 (`thm_bar21Motivic`), Lemma 2.2 (`lem_D1`), Proposition 2.3 (`prop_singleES_unramified`, `prop_singleES_even`), equation `(1.4)` (`zhao_one_neg_two_motivic`, alongside Zhao's real evaluation `PaperLib.MultipleZeta.zhao_one_neg_two_eval`), Lemma 3.1 (`lem_2bar3Motivic`), Lemma 4.1 (`lem_2bar3_depth_le_three`), equation `(5.3)` (`ell_one_bar21_motivic`), and the Section 6 identity `motivicMZV_one_three_rep` (with real period specialization `sum_mzv_three_four_three_eq` and Shen–He's theorem `MultipleZeta.eulerSum_replicate_neg_even`) — require no conjectural hypothesis.
- **Compiled numbering note**: In `main.tex` (`arXiv:2309.06925v1`), line 808 opens `\subsection{Proof of base cases of Theorem \ref{thm:2bar3Motivic}}` inside Section 3 and `re`/`conj` share the `[thm]` counter, so the compiled document has Sections 1–6, Theorems 1.1, 1.2, 1.6, and 2.1, Conjectures 1.4 and 1.5, Lemmas 2.2, 3.1, and 4.1, and Proposition 2.3.
- **Statement and proof-step notes**: Four discrepancies in `arXiv:2309.06925v1` (the printed parenthesization and summation bound in `(2.4)` of Proposition 2.3, and boundary cut terms in Subsubsections 5.2.2, 5.3.2, and 6.2.3 that match across both sides rather than vanishing individually) are documented with compiling counterexamples and repaired derivations in `## Formalization Notes`.

## Section-to-Module Mapping

| Compiled source section (`arXiv:2309.06925v1`) | Module(s) | Key Lean declarations |
|:--- |:--- |:--- |
| **Section 1** — Introduction (`thm:2bar3Motivic`, `thm:bar21Motivic`, Conjectures 1.4–1.5, `thm:bar21bar2Motivic`) | `TwoBarThree.lean`, `BarTwoOneUnramified.lean`, `ZhaoLift.lean`, `OneBarTwoOne.lean` | `thm_2bar3Motivic`, `thm_bar21Motivic`, `zhao_one_neg_two_motivic`, `thm_bar21bar2Motivic`, `hiroseSatoUnramified_const_negTwo_three`, `hiroseSatoUnramified_const_three_negTwo`, `hiroseSatoUnramified_const_negTwo_one`, `hiroseSatoUnramified_const_one_negTwo`, `hiroseSatoUnramified_const_hypotheses` |
| **Section 2** — Motivic set-up (`thm-Glanois`, `lem:D1`, `prop-singleES`) | `Basic.lean`, `SingleEulerSum.lean` | `cutTerm`, `sum_range_eq_sum_survivors`, `lem_D1`, `prop_singleES_unramified`, `prop_singleES_even` |
| **Subsections 3.1–3.2** — Proof of `(1.4)` (`equ:1bar2MotivicAgain`, `equ:D_r1bar2`) | `ZhaoLift.lean` | `zhao_deriv_mod_one`, `zhao_deriv_mod_three`, `zhao_deriv_mod_five`, `three_deriv_mod_one`, `three_deriv_mod_three`, `three_deriv_mod_five`, `zhao_one_neg_two_motivic`, `eight_pow_zhao_one_neg_two_motivic` |
| **Subsections 3.3–3.8 & Section 4** — Proof of Lemma 3.1 (`lem:2bar3Motivic`), Lemma 4.1, and Theorem 1.1 | `TwoBarThreeBase.lean`, `TwoBarThree.lean` | `pWord`, `pWord_deriv_mod_one`, `pWord_deriv_mod_three`, `pWord_deriv_mod_five`, `pWord_deriv_mod_seven`, `pWord_deriv_mod_nine`, `pWord_isUnramified`, `lem_2bar3Motivic`, `lem_2bar3_depth_le_three`, `thm_2bar3Motivic` |
| **Section 5** — Proof of `(1.5)` and `(1.6)` in Theorem 1.6, Theorem 1.2 coaction stability, and Subsubsections 5.2.2 / 5.3.2 notes | `PeriodSixWords.lean`, `BarTwoOneBase.lean`, `BarTwoOneUnramified.lean`, `BarTwoOneWords.lean`, `BarTwoOneDeriv.lean`, `BarTwoOne.lean` | `pWord6`, `pWord6_isUnramified`, `ell_one_bar21_real`, `ell_one_bar21_motivic`, `ell_one_bar21bar2_motivic`, `bar21_motivic_step`, `bar21bar2_motivic_step`, `bar21bar2_motivic`, `bar21_motivic`, `sec522_cut_endpoints_ne`, `sec532_cut_endpoints_ne` |
| **Section 6** — Proof of `(1.7)` in Theorem 1.6, double-shuffle MZV identity, and Subsubsection 6.2.3 / Proposition 2.3 notes | `ThreeOneThreePeriod.lean`, `ThreeOneThreeWords.lean`, `ThreeOneThreeDeriv.lean`, `ThreeOneThreeDerivModFive.lean`, `ThreeOneThree.lean`, `OneBarTwoOne.lean` | `sum_mzv_three_four_three_eq`, `motivicMZV_one_three_eq_neg_three_sum`, `motivicMZV_one_three_rep`, `sum_motivicMZV_three_four_three_eq`, `ell_one_1_bar2_1_motivic`, `oneBar2One_motivic_step`, `oneBar2One_motivic`, `sec623_cut_endpoints_ne`, `prop23_literalParenthesized_two_one_not_rat` |
