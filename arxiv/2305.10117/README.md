# Formalization of Masetti (`arXiv:2305.10117v1`)

Lean 4 formalization of Giulio Masetti, *"A new conjecture equivalent to Collatz conjecture"* (`arXiv:2305.10117v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies and conventions encountered when formalizing Giulio Masetti, *"A new conjecture equivalent to Collatz conjecture"* (`arXiv:2305.10117v1`, `main.tex`). All theorems in the formalization prove the amended statements unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Codomain of the Unweighted Arrival Sequence (Eq. 6, `main.tex:233–237`)

- **Source statement**: Equation (6) defines the unweighted arrival sequence $(a_{k,n})_{n > 0}$ via
  $$a_{k,n} := \delta_{n-k} + a_{k,2n} + \mathbbm{1}_{3 \mid (n-1)\text{ and }\frac{n-1}{3}\text{ is odd}} \cdot a_{k,(n-1)/3}$$
  and Conjecture 3 states that $a_{k,1} \ne 0$ for all $k \ge 1$.
- **Note**: Because the Collatz map has the cycle $1 \mapsto 4 \mapsto 2 \mapsto 1$, whenever a departure orbit reaches $1$ (for instance at $k = 1$ or $k = 5$), the state $1$ is visited infinitely often: $d_{k,i} = 1$ for infinitely many $i \ge 0$. Consequently, the unweighted hit count $a_{k,1}$ diverges to $+\infty$, and the unweighted recurrence admits **no** finite nonnegative real solution $(a_{k,n})_{n \ge 1} \in (\mathbb{R}_{\ge 0})^{\mathbb{N}_+}$.
- **Formalization & counterexamples**:
  - The unweighted hit-count sequence `unweightedArrival k n` is formalized with codomain `ℝ≥0∞` (`ENNReal`), where the recurrence `unweightedArrival_eq_recurrence` holds unconditionally and `arrivalConjecture_iff_collatzConjecture` proves equivalence with `NumberTheory.CollatzConjecture`.
  - The weighted sequence `weightedArrival wb wf k n` is formalized in `ℂ` under $\|w_b\| + \|w_f\| < 1$, where absolute convergence holds (`weightedArrival_eq_recurrence`) and `weightedArrival_one_ne_zero_iff_collatzConjecture` establishes equivalence for positive weights $w_b, w_f > 0$ with $w_b + w_f < 1$.
  - Non-existence of finite nonnegative real solutions to the unweighted recurrence at $k = 5$ and $k = 1$ is proved in `no_nonneg_real_unweighted_arrival_solution_five` and `no_nonneg_real_unweighted_arrival_solution_one` (`Equivalence.lean`).

### 2. Vanishing of the Forward Term at $n = 7$ and $n = 13$ in the $k = 5$ System (Section 5, `main.tex:324–328`)

- **Source statement**: In Section 5, when expanding the first 32 derivatives of Eq. (10) at $k = 5$, the displayed system writes:
  - $a_{5,7} = w_f a_{5,2} + w_b a_{5,14}$ (`main.tex:325`),
  - $a_{5,13} = w_f a_{5,4} + w_b a_{5,26}$ (`main.tex:327`),
  - and omits the first subscript in $a_8 = w_b a_{5,16}$ (`main.tex:325`).
- **Note**: In Eq. (6), the forward term $\mathbbm{1}_{3 \mid (n-1)\text{ and }(n-1)/3\text{ is odd}} \cdot w_f a_{k,(n-1)/3}$ includes the oddness condition on $(n-1)/3$. For $n = 7$, $(7 - 1)/3 = 2$ is **even**, and for $n = 13$, $(13 - 1)/3 = 4$ is **even**. Hence the indicator vanishes in both cases, and the exact recurrence equations are
  $$a_{5,7} = w_b a_{5,14}, \qquad a_{5,13} = w_b a_{5,26}.$$
  (This does not affect the cycle elimination $(1 - w_b^2 w_f) a_{5,1} = w_b^3 a_{5,8}$, which uses only the equations at $n \in \{1, 2, 4\}$.)
- **Formalization**: All 16 corrected equations at $k = 5$ are proved in `coeff_equations_five` (`Verification.lean`).

### 3. Off-by-One Index in the Vanishing of $A'_{5,i}(0)$ (Section 5, `main.tex:380–387`)

- **Source statement**: Section 5 states (`main.tex:380–382`, repeated at `main.tex:386–387`) that in Figure 2 ($k = 5$), *"for $i \le 5$ the value of $A'_{k,i}(0)$ is zero, but for $i = 6$ there is a qualitative change: $A'_{k,i}(0) \ne 0$"*.
- **Note**: With $A_{k,0}(x) = x^k$ and $A_{k,i+1}(x) = F(A_{k,i}, x)$ (Eqs. 12–13), the linear coefficient $A'_{5,i}(0)$ equals the weight accumulated along the length-$i$ backward trajectory $5 \to 16 \to 8 \to 4 \to 2 \to 1$, which requires $5$ steps (`departureSeq 5 5 = 1`). Thus $A'_{5,i}(0) = 0$ for $0 \le i \le 4$, whereas at $i = 5$ we already have
  $$A'_{5,5}(0) = w_f w_b^4 \ne 0$$
  (for $w_b = w_f = 0.45$, $A'_{5,5}(0) = 0.45^5 = 0.0184528125 \ne 0$, matching Figure 2(d)'s caption *"to check that $A'_{5,5}(0) \ne 0$"* at `main.tex:377`).
- **Formalization**: Proved in `deriv_iterateApprox_five_zero_of_le_four`, `deriv_iterateApprox_five_five_zero`, `deriv_iterateApprox_five_five_zero_ne_zero`, and `deriv_iterateApprox_five_five_zero_fig2` (`Verification.lean`).

### 4. Operator Norm Bounds $\|H_1\| = \|H_2\| = 1$ and Equation Label Typo (Section 3 & Section 6, `main.tex:273–274, 448–450`)

- **Source statement**:
  1. Section 6 (`main.tex:448–449`) states for $r = 1$ on bounded analytic functions on the open unit disk $B(0, 1)$: *"$\|H_1\| < 1$ and a rough estimate for $H_2$ is $\|H_2\| < r = 1$"*.
  2. Equation (9) (`main.tex:273–274`, and similarly `main.tex:298–299`) writes $A$ instead of $A_k$ on the right-hand side of the defining functional equation for $A_k$.
- **Note**:
  1. On the Banach space $H^\infty(\mathbb{D})$ of bounded analytic functions on the open unit disk $\mathbb{D} = B(0, 1)$ equipped with the supremum norm, both operators satisfy $\|H_1 g\| \le \|g\|$ and $\|H_2 g\| \le \|g\|$, so $\|H_1\| \le 1$ and $\|H_2\| \le 1$, and equality $\|H_1\| = 1$ and $\|H_2\| = 1$ is attained on the constant function $g(z) = 1$ (`norm_opH1_one`) and the identity function $g(z) = z$ (`norm_opH2_id`), respectively. Because $H = w_b H_1 + w_f H_2$, the combined operator norm still satisfies $\|H\| \le |w_b| \|H_1\| + |w_f| \|H_2\| = |w_b| + |w_f| < 1$ whenever $|w_b| + |w_f| < 1$, so the contraction argument and Neumann series $(I - H)^{-1} = \sum_{n \ge 0} H^n$ hold unchanged.
  2. In Eq. (9) and the generalized Eq. (4) generating-function equation (`main.tex:298–299`), the right-hand side evaluates $A_k$ (respectively $A_k^{(h)}$) rather than the invariant-measure series $A$.
- **Formalization**: Proved in `norm_opH1_apply_le`, `norm_opH2_apply_le`, `norm_opH1_one`, `norm_opH2_id`, `norm_opH_apply_le`, `contractingWith_arrivalAffineOp`, `arrivalFPS_eq`, and `genArrivalFPS_eq` (`AnalyticFixedPoint.lean`, `FormalPowerSeries.lean`).

## Source & Attribution

- **Title**: *A new conjecture equivalent to Collatz conjecture*
- **Author(s)**: Giulio Masetti
- **Copyright**: Copyright © 2023 Giulio Masetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.10117 (`arXiv:2305.10117v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

All definitions, equivalences, formal power series identities, numerical/symbolic verifications at $k = 5$, analytic fixed-point theorems on the open unit disk, and analytic continuation / local injectivity results in `arXiv:2305.10117v1` are formalized inside `namespace Papers.arxiv_2305_10117` on canonical `Mathlib` and `PaperLib` carriers (`PNat.collatzStep`, `NumberTheory.CollatzConjecture`, `PowerSeries`, `Complex.openUnitDisk`, `BoundedContinuousFunction`, `ContractingWith`, `riemannZeta`), with zero `sorry`s and zero non-standard axioms.

As noted in Section 2 of the preprint, proving the Collatz conjecture itself (or showing $A_k'(0) \ne 0$ for all $k \ge 1$) remains an open problem; the formalization proves all equivalence theorems between the Collatz conjecture and the arrival / generating-function conjectures unconditionally under standard Lean axioms.

## Module Overview

- [`Papers/arxiv_2305_10117.lean`](Papers/arxiv_2305_10117/) — top-level export module.
- [`Papers/arxiv_2305_10117/Defs.lean`](Papers/arxiv_2305_10117/Defs.lean) — Collatz step $\mathrm{Col}$, departure sequence $d_{k,i}$, generalized $T_h$ dynamics, $\mathrm{Col}$-invariant sequences, unweighted (`ℝ≥0∞`) and weighted (`‖wb‖ + ‖wf‖ < 1`) arrival sequences $a_{k,n}$, recurrence relations, and reachability characterization.
- [`Papers/arxiv_2305_10117/Equivalence.lean`](Papers/arxiv_2305_10117/Equivalence.lean) — equivalences between the Collatz conjecture and the invariant-measure, unweighted, and weighted arrival conjectures, plus non-existence of finite nonnegative real solutions to the unweighted recurrence at $k = 5$ and $k = 1$.
- [`Papers/arxiv_2305_10117/FormalPowerSeries.lean`](Papers/arxiv_2305_10117/FormalPowerSeries.lean) — formal power series functional equations in `PowerSeries ℂ` for $A(X)$, $A_k(X)$, $2 A_k(X^2)$, and the generalized $T_{h,+}$ series $A_k^{(h)}(X)$, and equivalence with $A_k'(0) = a_{k,1} \ne 0$.
- [`Papers/arxiv_2305_10117/Verification.lean`](Papers/arxiv_2305_10117/Verification.lean) — Section 5 verification at $k = 5$: the 16 coefficient equations, cycle elimination $(1 - w_b^2 w_f) a_{5,1} = w_b^3 a_{5,8}$, iteration approximations $A_{k,i}(z)$, real-axis reality, and derivative evaluation $A'_{5,i}(0) = 0$ for $i \le 4$ vs. $A'_{5,5}(0) = w_f w_b^4 \ne 0$.
- [`Papers/arxiv_2305_10117/AnalyticFixedPoint.lean`](Papers/arxiv_2305_10117/AnalyticFixedPoint.lean) — Section 6 Banach fixed-point construction of $A_k$ on the open unit disk `Complex.openUnitDisk` for $\|w_b\| + \|w_f\| < 1$, operator bounds $\|H_1\| = \|H_2\| = 1$ and non-commutativity $H_1 H_2 \ne H_2 H_1$, local uniform convergence $A_{k,i} \to A_k$, Taylor series and derivative $A_k'(0) = a_{k,1}$, analytic equivalence with the Collatz conjecture, Dirichlet series $D_k(s)$ holomorphy on $\{\mathrm{Re}(s) > 1\}$, and local injectivity criterion.
- `## Formalization Notes` — formalization notes on four minor statement discrepancies in `arXiv:2305.10117v1`.

## Source-to-Lean Correspondence

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2305_10117`) |
|:--- |:--- |
| Eq. (1) (`main.tex:92`) | `PNat.collatzStep` (`PaperLib.NumberTheory.Diophantine.Collatz`) |
| Eq. (2) (`main.tex:101`) | `departureSeq`, `departureSeq_zero`, `departureSeq_succ` |
| Conjecture 1 (`main.tex:110`) | `NumberTheory.CollatzConjecture`, `collatzConjecture_iff_nat` |
| Eq. (3) (`main.tex:150`) | `exists_departureSeq_eq_of_weightedArrival_ne_zero`, `weightedArrival_ne_zero_iff` |
| Eq. (4) (`main.tex:173`) | `genCollatzStep`, `genCollatzStep_three_true` |
| Eq. (5) (`main.tex:216`) | `IsColInvariantSeq`, `isColInvariantSeq_of_additive_invariant` |
| Conjecture 2 (`main.tex:225`) | `ArrivalMeasureConjecture`, `arrivalMeasureConjecture_iff_collatzConjecture` |
| Eq. (6) (`main.tex:233`) | `unweightedArrival`, `unweightedArrival_eq_recurrence`, `weightedArrival`, `weightedArrival_eq_recurrence` |
| Conjecture 3 (`main.tex:241`) | `ArrivalConjecture`, `arrivalConjecture_iff_collatzConjecture`, `weightedArrival_one_ne_zero_iff_collatzConjecture` |
| Eq. (7) (`main.tex:263`) | `invariantMeasureFPS`, `invariantMeasureFPS_eq` |
| Eqs. (8)–(9) (`main.tex:265,272`) | `arrivalFPS`, `arrivalFPS_eq` |
| Eq. (10) (`main.tex:279`) | `arrivalFPS_square_eq` |
| Conjecture 4 (`main.tex:286`) | `arrivalFPSCoeff_one_ne_zero_iff_collatzConjecture`, `AnalyticArrivalFPSConjecture`, `analyticArrivalFPSConjecture_iff_collatzConjecture` |
| Generalized FPS (`main.tex:297`) | `genOrbitWeight`, `genWeightedArrival`, `genArrivalFPS`, `genArrivalFPS_eq` |
| Section 5 $k = 5$ equations (`main.tex:323–335`) | `coeff_equations_five`, `weightedArrival_cycle_elimination`, `weightedArrival_five_eight_eq`, `weightedArrival_five_one_eq`, `weightedArrival_five_one_ne_zero_of_nonneg` |
| Eqs. (12)–(13) (`main.tex:343–348`) | `functionalStep`, `iterateApprox`, `iterateApprox_eq_sum`, `iterateApprox_im_eq_zero` |
| Figure 2 & $A'_{5,i}(0)$ (`main.tex:351–387`) | `deriv_iterateApprox_zero`, `deriv_iterateApprox_five_zero_of_le_four`, `deriv_iterateApprox_five_five_zero`, `deriv_iterateApprox_five_five_zero_ne_zero`, `deriv_iterateApprox_five_five_zero_fig2` |
| Figure 3 crossing $0$ (`main.tex:389–425`) | `iterateApprox_im_eq_zero` |
| Eqs. (14)–(17) (`main.tex:443–458`) | `BoundedAnalyticUnitDisk`, `opH1`, `opH2`, `opH`, `norm_opH1_apply_le`, `norm_opH2_apply_le`, `norm_opH1_one`, `norm_opH2_id`, `norm_opH_apply_le`, `opH1_comp_opH2_ne_opH2_comp_opH1`, `contractingWith_arrivalAffineOp`, `analyticArrivalFn`, `analyticArrivalFnExtend`, `analyticArrivalFn_eq_fixedPt`, `analyticArrivalFn_unique`, `analyticArrivalFnExtend_eq_functional`, `differentiableOn_analyticArrivalFnExtend`, `analyticOnNhd_analyticArrivalFnExtend`, `tendsto_iterateApprox_analyticArrivalFn`, `hasSum_analyticArrivalFnExtend`, `deriv_analyticArrivalFnExtend_zero`, `analyticArrivalFnExtend_im_eq_zero` |
| Section 7 Dirichlet series & local injectivity (`main.tex:497–516`) | `arrivalDirichletSeries`, `summable_norm_arrivalDirichletSeries_term`, `differentiableOn_arrivalDirichletSeries`, `deriv_ne_zero_of_analyticAt_of_injOn` |
