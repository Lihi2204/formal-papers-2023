# Generalized Degenerate Stirling Numbers Arising from Degenerate Boson Normal Ordering

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and theorem numbers refer to compiled content in `main.tex` (`arXiv:2305.04302v1`; note that `Remark 1` shares the `theorem` counter, so the compiled theorem environments are numbered `Theorem 2` through `Theorem 11`).

### 1. Lower Summation Limit in Eqs. (21)–(22) and Theorem 3

- **Source location**: Section 2, Eqs. (21)–(22) and Theorem 3, `main.tex`, lines 332–357.
- **Note**: Eqs. (21)–(22) and Theorem 3 state for $r > s \ge 1$ and $n \ge 1$:
  $$\phi_n^{(r,s)} = \frac{(r-s)^{sn}}{e}\sum_{k=0}^\infty \frac{1}{k!}\prod_{l=1}^s \frac{\Gamma\bigl(n+\frac{k-l+1}{r-s}\bigr)}{\Gamma\bigl(\frac{k-l+1}{r-s}\bigr)}.$$
  However, for every index $0 \le k < s$, choosing $l = k + 1 \in \{1, \dots, s\}$ makes the denominator argument $\frac{k - l + 1}{r - s} = 0$, and for $s \ge 2$ at $k = 0$ (e.g. $r = 3, s = 2, n = 1, l = 2$) both numerator and denominator arguments ($0$ and $-1$) lie at nonpositive integer poles where $\lvert\Gamma(y)\rvert \to +\infty$.
- **Counterexample**: `eq_22_gamma_pole_witness` (`DobinskiGamma.lean`) verifies that whenever $1 \le s < r$ and $k < s$, there exists $l \in [1, s]$ with $\frac{k - l + 1}{r - s} = 0$ and `Filter.Tendsto (fun y : ℝ ↦ |Real.Gamma y|) (𝓝[≠] (((k : ℝ) - l + 1) / ((r : ℝ) - s))) Filter.atTop`, and explicitly verifies at $(r, s, n) = (3, 2, 1)$ with $k = 0, l = 2 \in [1, 2]$ that both denominator argument $-1$ and numerator argument $0$ have $\lvert\Gamma(y)\rvert \to +\infty$ on punctured neighborhoods.
- **Formalized statement**: Shifting the summation index to $k \ge s$ ($k = m + s$, $m \in \mathbb{N}$), where $(k)_s = 0$ for $0 \le k < s$ drops only zero terms in Eq. (18), keeps every $\Gamma$ argument strictly positive (`gamma_shift_arg_pos`), and yields the pole-free series `hasSum_genBellNumber_gamma_shift` and `genBellNumber_eq_gamma_series_shift` (`DobinskiGamma.lean`) for all $s < r$ and $1 \le n$.

### 2. Upper Summation Index in Eq. (34)

- **Source location**: Section 2, Eq. (34), `main.tex`, line 498.
- **Note**: Eq. (34) prints the upper summation bound on the right-hand side as $rs$:
  $$\prod_{k=0}^{n-1}\bigl[(a^\dag)^{r-s}((a^\dag)^s a^s - k\lambda)\bigr] = (a^\dag)^{n(r-s)} \sum_{k=0}^{rs} S_\lambda^{(r,s)}(n,k) (a^\dag)^k a^k,$$
  whereas Eq. (11) (line 208), the introductory display (line 99), and Eq. (13) (line 232) give the upper summation limit $ns$.
- **Counterexample**: For $r = s = 1$, $n = 2$, $\lambda = 0$, and coherent state $\lvert z \rangle$ at $z = 1$ inside `SymmetricFock.SymFock ℂ`, the left-hand side expectation equals $\langle 1 \mid (a^\dag a)^2 \mid 1 \rangle = 2$, whereas the sum truncated at $rs = 1$ equals $\sum_{k=0}^{1} S_2(2, k) \langle 1 \mid (a^\dag)^k a^k \mid 1 \rangle = 1$. Formalized in `BosonFockOperators.lean` as `eq_34_upper_bound_rs_counterexample`.
- **Formalized statement**: Using the upper bound $ns$, the identity holds in `Module.End ℂ smoothFockSubmodule` for all $s \le r$ and $n \in \mathbb{N}$ (`boson_genDegNormalOrder` in `BosonFockOperators.lean`).

### 3. Analytic Convergence Domain of Eq. (38) and Theorem 8

- **Source location**: Section 2, Eq. (38) and Theorem 8, `main.tex`, lines 559–576.
- **Note**: Eq. (38) and Theorem 8 write $\langle z \mid e_\lambda^{(a^\dag)^r a^r}(t) \mid z \rangle = \sum_{n=0}^{\infty} \phi_{n,\lambda}^{(r,r)}(\lvert z \rvert^2)\frac{t^n}{n!}$ as a scalar series equality for every positive integer $r$. While this identity holds term-by-term as a formal power series in $t$, the right-hand side series diverges analytically for all $r \ge 2$, nonzero $z \in \mathbb{C}$, nonzero $t \in \mathbb{C}$, and $\lambda \in \mathbb{R}$, because $\lvert \phi_{n,\lambda}^{(r,r)}(\lvert z \rvert^2) \rvert$ grows super-factorially in $n$.
- **Counterexample**: For every $r \ge 2$, $\lambda \in \mathbb{R}$, $z \ne 0$, and $t \ne 0$, `not_summable_genDegBellEval_diag_div_factorial` (`BosonCoherentStates.lean`) proves `¬ Summable (fun n : ℕ ↦ genDegBellEval (lam : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) r r n * (t ^ n / (n.factorial : ℂ)))`.
- **Formalized statement**: Eq. (38) / Theorem 8 is formalized in the formal power series ring $\mathbb{C}\llbracket X \rrbracket$ (`coherentState_genDegDiag_powerSeries` in `BosonCoherentStates.lean`).

## Source & Attribution

- **Title**: *Generalized degenerate stirling numbers arising from degenerate boson normal ordering*
- **Author(s)**: Taekyun Kim, Dae San Kim, Hye Kyung Kim
- **Copyright**: Copyright © 2023 Taekyun Kim, Dae San Kim, Hye Kyung Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04302 (`arXiv:2305.04302v1`, dated 2023-05-07); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, propositions, worked example, theorems, and generating-function identities from the compiled portion of `main.tex` (strictly preceding `\end{document}`, excluding commented lines; note that Remark 1 shares the LaTeX `theorem` counter, so the ten compiled `theorem` environments are numbered Theorems 2–11, matching Section 1 of the paper). All results are formalized inside `namespace Papers.arxiv_2305_04302` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`.

Three compiled source discrepancies are addressed explicitly (see `## Formalization Notes`):

- **Eqs. (21)–(22) and Theorem 3**: formalized using the pole-free shifted summation index $k = m + s$ ($m \in \mathbb{N}$), where every $\Gamma$ argument is strictly positive (`gamma_shift_arg_pos`, `genBellNumber_eq_gamma_series_shift`), alongside a counterexample proving analytic blowup $\lvert\Gamma(y)\rvert \to +\infty$ at the unshifted $0 \le k < s$ arguments (`eq_22_gamma_pole_witness`).
- **Eq. (34)**: formalized with the corrected upper summation limit $ns$ (`boson_genDegNormalOrder`), alongside a compiling counterexample disproving the printed $rs$ upper limit on `SymFock ℂ` (`eq_34_upper_bound_rs_counterexample`).
- **Eq. (38) and Theorem 8**: formalized in the formal exponential power series ring $\mathbb{C}\llbracket X \rrbracket$ (`coherentState_genDegDiag_powerSeries`), together with a proof that the numerical series $\sum_{n=0}^{\infty} \phi_{n,\lambda}^{(r,r)}(|z|^2) \frac{t^n}{n!}$ diverges for every $r \ge 2$, $z \ne 0$, $t \ne 0$, and $\lambda \in \mathbb{R}$ (`not_summable_genDegBellEval_diag_div_factorial`).

## Carrier Design

- **Algebraic and polynomial normal ordering**: generalized degenerate factorial polynomials `(x + j(r - s))_s - (n - 1 - j)\lambda` in `A[X]`, generalized degenerate $(r, s)$-Stirling numbers of the second kind $S_\lambda^{(r,s)}(n, k)$, degenerate $r$-Stirling numbers ${n+r \brace k+r}_{r,\lambda}$, and degenerate Bell/Lah polynomials over arbitrary commutative rings $A$ and commutative $\mathbb{Q}$-algebras $R$, connected to any Weyl pair `IsWeylPair` and instantiated concretely on polynomial differential operators `polyMulX A`, `polyDeriv A` (`Module.End A A[X]`), smooth real functions `smoothSubmodule ≤ (ℝ → ℝ)` (`ContDiff ℝ ⊤`), and bosonic Fock operators.
- **Analytic Dobiński, Gamma-ratio, and generating series**: real and complex `HasSum`/`tsum` identities (`Real.Gamma`, `Real.exp`, `Complex.exp`), with pole-free shifted indexing starting at $k = m + s$ for the Gamma-ratio series and convergent real/complex exponential generating series on $|\lambda t| < 1$ paired with formal identities in $R\llbracket X \rrbracket$.
- **Single-mode bosonic Fock space**: constructed on the smooth Fock subspace `smoothFockSubmodule ≤ SymFock ℂ` using the unbounded creation, annihilation, and number operators `createOp 1`, `annihilOp 1`, and `numberOp`, orthonormal number states `numberState n`, and normalized coherent states `coherentState z` in `SymFock ℂ`.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| [`GeneralizedDegenerateStirling.lean`](Papers/arxiv_2305_04302/GeneralizedDegenerateStirling.lean) | Sec. 1 (line 199), Sec. 2 Eqs. (11)–(15), Remark 1, Worked Example | `genDegFactPoly`, `genDegStirlingSecond`, `genStirlingSecond`, `isWeylPair_listProd_genDegNormalOrder`, `poly_normal_ordering_4_2_2`, `genDegBellPoly`, `genDegBellEval`, `genBellNumber`, `tendsto_genDegStirlingSecond_zero` |
| [`DegenerateLah.lean`](Papers/arxiv_2305_04302/DegenerateLah.lean) | Sec. 2 Remark 1(b), Eqs. (23)–(33), (49)–(52), Thms. 4–6 | `genDegStirlingSecond_diag_eq_zero_of_lt`, `genDegStirlingSecond_eq_inv_factorial_mul_sum_Icc_of_le`, `genDegStirlingSecond_eq_inv_factorial_mul_poly_eval_one`, `real_genDegStirlingSecond_eq_inv_factorial_mul_contDiff_eval_one`, `degLah`, `signedDegLah`, `genDegStirlingSecond_two_one_eq_degLah`, `signedDegLah_eq_neg_one_pow_mul_degLah` |
| [`DegenerateRBell.lean`](Papers/arxiv_2305_04302/DegenerateRBell.lean) | Sec. 2 Eqs. (39)–(45), Thms. 9–10 | `degRStirlingSecond`, `isWeylPair_euler_add_degDescFactorial_eq_sum`, `degRBellPoly`, `degRBell_powerSeries_eq`, `hasSum_degRBellEval`, `degRBellEval_succ_eq_sum_shift`, `degRBellEval_succ_eq_sum_degDescFactorial` |
| [`DobinskiGamma.lean`](Papers/arxiv_2305_04302/DobinskiGamma.lean) | Sec. 2 Eqs. (16)–(22), (46)–(48), Thms. 2, 3, 11 | `hasSum_genDegBellEval_dobinski`, `hasSum_genBellNumber_gamma_shift`, `genBellNumber_eq_gamma_series_shift`, `eq_22_gamma_pole_witness`, `hasSum_genDegBellEval_norm_sq_succ`, `tsum_genDegBellNumber_self_succ` |
| [`BosonFockOperators.lean`](Papers/arxiv_2305_04302/BosonFockOperators.lean) | Sec. 1 Eqs. (-2), (7)–(11), Sec. 2 Eqs. (13), (34)–(35), (41) | `smoothFockSubmodule`, `bosonAnnihil`, `bosonCreate`, `bosonNumber`, `numberState`, `smoothCoherentState`, `isWeylPair_bosonCreate_bosonAnnihil`, `boson_genDegNormalOrder`, `eq_34_upper_bound_rs_counterexample`, `hasSum_coherentState_bosonNumber_degExp` |
| [`BosonCoherentStates.lean`](Papers/arxiv_2305_04302/BosonCoherentStates.lean) | Sec. 2 Eqs. (36)–(38), (42)–(48), Thms. 7–11 | `genDegBellEval_diag_coherentState`, `coherentState_genDegDiag_powerSeries`, `not_summable_genDegBellEval_diag_div_factorial`, `degRBell_coherentState_powerSeries_eq`, `tsum_degRBell_coherentState_eq`, `coherentState_degFactOp_succ_bridge`, `genDegBellEval_diag_norm_sq_eq_tsum_numberState` |
