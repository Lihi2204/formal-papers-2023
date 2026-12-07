# Best Proximity Point of Generalized $\theta$-$\phi$-Proximal Non-Self Contractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Rossafi and Abdelkarim Kari, *Best proximity point of generalized $\theta-\phi-$proximal non-self contractions* (`arXiv:2309.08606v1`, submitted 2023-08-10).

## Formalization Notes

The notes below record three mathematical discrepancies between the literal compiled text of Mohamed Rossafi and Abdelkarim Kari, *Best proximity point of generalized $\theta-\phi-$proximal non-self contractions* (`main.tex`, `arXiv:2309.08606v1`, submitted 2023-08-10), and the amended statements formalized in `Papers/arxiv_2309_08606/`. All counterexamples below are proved in Lean 4 under standard Lean axioms in `Papers/arxiv_2309_08606/ExampleAndErrata.lean` inside `namespace Papers.arxiv_2309_08606`.

---

### 1. Distinctness Side Condition and Domain of $\theta$ in Definitions 3.1 and 3.2

- **Source location**: `main.tex` (`arXiv:2309.08606v1`), Section 2 (Definition 2.4, lines 95–96) and Section 3 (Definitions 3.1 and 3.2, lines 143 and 159; Theorems 3.3, 3.4, and 3.5, lines 161–550).
- **Note**: Definition 2.4 defines $\theta \colon (0, +\infty) \to (1, +\infty)$ strictly on positive real numbers. In Section 3, Definition 3.1 (line 143) states the contraction inequality for all $u_1, u_2, v_1, v_2 \in A$ with $u_1 \neq v_1$, and Definition 3.2 (line 159) states it for all $u_1, u_2, v_1, v_2 \in A$ with $T u_1 \neq T v_1$.
  1. When $u_1 = u_2$ and $u_1 \neq v_1$ (for instance, on $A = B = [0, 1] \subseteq \mathbb{R}$ with $T(x) = 0$ and $u_1 = u_2 = 0$, $v_1 = v_2 = 1$), $d(u_1, u_2) = 0 \notin (0, +\infty)$ lies outside the domain of $\theta$.
  2. When $A = B = [0, 1] \subseteq \mathbb{R}$ and $T = \mathrm{id}_{[0, 1]}$, the condition $d(u_1, T v_1) = d(A, B) = 0$ forces $u_1 = v_1$ and $T u_1 = T v_1$. Consequently, the literal contraction implications in Definitions 3.1 and 3.2 hold vacuously (e.g., with $\theta(t) = e^t$, $\varphi(t) = (t + 1)/2$, and $a = 1, b = c = h = 0$) while every other hypothesis of Theorems 3.3, 3.4, and 3.5 is satisfied. However, every $u \in [0, 1]$ is a best proximity point of $T$ (and $T u \neq T z$ for $u \neq z$), giving a counterexample to the uniqueness conclusions of Theorems 3.3, 3.4, and 3.5. Moreover, the uniqueness proofs in the paper (lines 350 and 513) apply the contraction inequality with $u_1 = v_1 = z$ and $u_2 = v_2 = u$.
- **Lean counterexamples**: `erratum1_uniqueness_counterexample` and `erratum1_domain_zero_counterexample` in `Papers/arxiv_2309_08606/ExampleAndErrata.lean`.
- **Formalized statement**: Replace $u_1 \neq v_1$ with $u_1 \neq u_2$ in Definition 3.1 (`IsGenThetaPhiProximalContraction1`) and $T u_1 \neq T v_1$ with $T u_1 \neq T u_2$ in Definition 3.2 (`IsGenThetaPhiProximalContraction2`), requiring the right-hand linear combination $R$ to be positive (equivalently extending $\theta$ continuously to $[0, +\infty)$ via `FixedPoint.thetaZeroExt`, where $\theta_0(0) = 1 = \lim_{t \to 0^+} \theta(t)$). Under this formulation, Theorems 3.3, 3.4, and 3.5 hold in full.

---

### 2. Parameter Sum Constraint in Definitions 3.1 and 3.2

- **Source location**: `main.tex` (`arXiv:2309.08606v1`), Section 3, Definitions 3.1 and 3.2 (lines 133 and 147) and Theorems 3.3, 3.4, and 3.5.
- **Note**: On lines 133 and 147, the parameter constraint on $a, b, c, h \ge 0$ is printed as `$a+b++2ch$, $c \neq 1$` (omitting $+c$ and the upper bound $\le 1$), whereas the proofs (lines 214, 222, 304, 340, 350, 396, 404, 486, and 514) explicitly use $a + b + c + 2h \le 1$. Without the upper bound $a + b + c + 2h \le 1$, taking $A = B = [1, +\infty) \subseteq \mathbb{R}$, $T(x) = 2x$, $\theta(t) = e^t$, $\varphi(t) = t^{3/4}$, and $a = 3, b = c = h = 0$ satisfies all other hypotheses of Theorems 3.3, 3.4, and 3.5 while $T$ has no best proximity point in $A$.
- **Lean counterexample**: `erratum2_existence_counterexample` in `Papers/arxiv_2309_08606/ExampleAndErrata.lean`.
- **Formalized statement**: Require $a + b + c + 2h \le 1$ alongside $a, b, c, h \ge 0$ and $c \neq 1$ in Definitions 3.1 and 3.2 (`IsGenThetaPhiProximalContraction1` and `IsGenThetaPhiProximalContraction2`).

---

### 3. Proximal Subsets and Auxiliary Functions in the Worked Example

- **Source location**: `main.tex` (`arXiv:2309.08606v1`), Section 3, Example 3.6 (lines 551–605).
- **Note**: For $X = \{\lambda_n : n \ge 1\}$ with $\lambda_n = \frac{n(n+1)}{2}$, $A = \{\lambda_{3n} : n \ge 1\}$, and $B = \{\lambda_{3n-1} : n \ge 1\}$, we have $d(A, B) = 3$, and $|\lambda_{3n} - \lambda_{3m-1}| = 3$ holds if and only if $n = m = 1$. Thus $A_0 = \{\lambda_3\}$ and $B_0 = \{\lambda_2\}$, rather than $A_0 = A$ and $B_0 = B$ as written on line 563 (for instance, $\lambda_6 = 21 \in A \setminus A_0$). Additionally, the calculation on lines 597–600 uses $\theta(t) = e^t + 1$, which satisfies $\lim_{t \to 0^+} \theta(t) = 2 \neq 1$ and therefore does not belong to $\Theta$, while $\varphi(t) = t^{1/2}$ from line 565 does not satisfy the contraction inequality globally across all pairs in $A \times A$ (for example at $(\lambda_3, \lambda_9)$, where $d(T\lambda_3, T\lambda_9) = 33 > \frac{1}{2} \cdot 39 = \frac{1}{2} d(\lambda_3, \lambda_9)$).
- **Lean counterexamples**: `erratum3_example_discrepancy` and `not_rpow_half_contraction_exampleT` in `Papers/arxiv_2309_08606/ExampleAndErrata.lean`.
- **Formalized statement**: Since $A_0 = \{\lambda_3\}$ and $B_0 = \{\lambda_2\}$ are singletons, $T(\lambda_{3n}) = \lambda_{3n-1}$ satisfies all hypotheses of Theorem 3.4 with $\theta(t) = e^t \in \Theta$ and $\varphi(t) = t^{1/2} \in \Phi$ (`isGenThetaPhiProximalContraction2_exampleT`), and also satisfies the global contraction inequality for all $u_1, u_2 \in A$ with $T u_1 \neq T u_2$ using $\theta(t) = e^t \in \Theta$ and the affine comparison function $\varphi(t) = \frac{1}{2} t + \frac{1}{2} \in \Phi$ (`isGenThetaPhiProximalContraction2_exampleT_global`), yielding the unique best proximity point $\lambda_3 = 6$ (`example_unique_bestProximityPoint`).

## Source & Attribution

- **Title**: *Best proximity point of generalized $\theta-\phi-$proximal non-self contractions*
- **Author(s)**: Mohamed Rossafi, Abdelkarim Kari
- **Copyright**: Copyright © 2023 Mohamed Rossafi, Abdelkarim Kari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08606 (`arXiv:2309.08606`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preliminary lemmas, main best proximity point theorems (incorporating the repairs documented in `## Formalization Notes`), and the Section 3 worked example (Example 3.6) from `main.tex` (`arXiv:2309.08606v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. In `theorem_3_3`, `theorem_3_4`, and `theorem_3_5`, nonemptiness of $A$ and $B$ follows directly from `Metric.HasWeakPProperty A B`; moreover, `theorem_3_3` absorbs closedness of $B$ into `Metric.IsApproximativelyCompactWRT B A`, and `theorem_3_4` omits the redundant hypotheses `IsClosed B` and `Metric.IsApproximativelyCompactWRT A B` on $T : A \to B$, strictly generalizing the paper statements.

## Module Map

- [Defs.lean](Papers/arxiv_2309_08606/Defs.lean):
  - Preliminary lemma `phi_one_and_lt_self` (Lemma 2.6): $\varphi(1) = 1$ and $\varphi(t) < t$ for $t > 1$ when $\varphi \in \Phi$.
  - Generalized $\theta$-$\phi$-proximal contractions $T : A \to B$ of the first and second kinds (`IsGenThetaPhiProximalContraction1`, `IsGenThetaPhiProximalContraction2`, Definitions 3.1 and 3.2) in `namespace Papers.arxiv_2309_08606`.
  - Proximal iteration sequences in $A$ (`IsProximalSeq`, `exists_isProximalSeq`) and shared four-point contraction convergence and limit-identification theorems (`cauchySeq_of_four_point_thetaPhi`, `isProximalSeq_cauchySeq_of_contraction1`, `isProximalSeq_image_cauchySeq_of_contraction2`, `isProximalSeq_cauchySeq_of_contraction2_of_weakPProperty`, `isBestProximityPoint_of_tendsto_of_contraction1`, `eq_of_isBestProximityPoint_of_contraction1`, `apply_eq_of_isBestProximityPoint_of_contraction2`, `eq_of_isBestProximityPoint_of_contraction2`).
- [MainTheorems.lean](Papers/arxiv_2309_08606/MainTheorems.lean):
  - **Theorem 3.3** (`theorem_3_3`, `tendsto_isBestProximityPoint_of_contraction1`): Existence, uniqueness, and proximal-sequence convergence for generalized $\theta$-$\phi$-proximal contractions of the first kind when $B$ is approximately compact with respect to $A$.
  - **Theorem 3.4** (`theorem_3_4`, `tendsto_isBestProximityPoint_of_contraction2`): Existence, uniqueness, proximal-sequence convergence, and image equality for continuous generalized $\theta$-$\phi$-proximal contractions of the second kind.
  - **Theorem 3.5** (`theorem_3_5`, `tendsto_isBestProximityPoint_of_contraction1_and_2`): Existence, uniqueness, and proximal-sequence convergence for mappings that are simultaneously generalized $\theta$-$\phi$-proximal contractions of the first and second kinds without approximate compactness or continuity hypotheses.
  - Specialization to self-mappings on `Set.univ` recovering the Zheng–Cai–Wang fixed-point theorem (`IsThetaPhiContraction.isGenThetaPhiProximalContraction1_univ`, `IsThetaPhiContraction.isGenThetaPhiProximalContraction2_univ`, `zheng_cai_wang_fixedPt_via_theorem_3_5`).
- [ExampleAndErrata.lean](Papers/arxiv_2309_08606/ExampleAndErrata.lean):
  - Worked example (Example 3.6) on the triangular-number metric space $X = \{\lambda_n : n \ge 1\}$ with $A = \{\lambda_{3n} : n \ge 1\}$, $B = \{\lambda_{3n-1} : n \ge 1\}$, $T : A \to B$, $d(A, B) = 3$, and unique best proximity point $\lambda_3 = 6$ (`example_unique_bestProximityPoint`, verifying also `isApproximativelyCompactWRT_exampleA_exampleB`, `isGenThetaPhiProximalContraction2_exampleT`, and `isGenThetaPhiProximalContraction2_exampleT_global`).
  - Lean counterexamples (`erratum1_uniqueness_counterexample`, `erratum1_domain_zero_counterexample`, `erratum2_existence_counterexample`, `erratum3_example_discrepancy`, `not_rpow_half_contraction_exampleT`) backing `## Formalization Notes`.
- Reusable metric-space best proximity infrastructure, $P$-property / weak $P$-property theory, and $\Theta$-$\Phi$ contraction theory reside in `PaperLib.Topology.FixedPoint.BestProximity`, `PaperLib.Topology.FixedPoint.WeakPProperty`, and `PaperLib.Topology.FixedPoint.ThetaPhiContraction`.
