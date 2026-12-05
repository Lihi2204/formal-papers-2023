# Formalization of `arXiv:2309.08458v1`

## Formalization Notes

Source formalized: Shengda Zeng, Stanisław Migórski, Domingo A. Tarzia, Lang Zou, and Van Thien Nguyen, *"A class of elliptic mixed boundary value problems with $(p,q)$-Laplacian: existence, comparison and optimal control"*, `arXiv:2309.08458v1` (published in *Z. Angew. Math. Phys.* **73**, 151 (2022), DOI: `10.1007/s00033-022-01789-7`).

All items below concern minor omitted standing hypotheses in preliminary or problem-setup statements of `arXiv:2309.08458v1`. Each discrepancy is paired with a counterexample on genuine Banach or Euclidean Sobolev spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and with the corresponding amended statement used in the main proofs.

---

### 1. Type $(S)_+$ Alone Does Not Imply Pseudomonotonicity (`main.tex`, Section 2, line 376)

- **Source location**: `main.tex`, Section 2, line 376 (`"If F is of type (S_+), then F is pseudomonotone"`).
- **Note**: In Section 2, an operator $F : Y \to Y^*$ is defined to be *pseudomonotone* (lines 360–367) if $F$ is bounded and satisfies the sequential implication $y_n \rightharpoonup y$ with $\limsup_{n \to \infty} \langle F y_n, y_n - y\rangle \le 0 \implies \langle F y, y - v\rangle \le \liminf_{n \to \infty} \langle F y_n, y_n - v\rangle$ for all $v \in Y$, whereas *type $(S)_+$* (lines 355–359) requires only $y_n \rightharpoonup y$ with $\limsup_{n \to \infty} \langle F y_n, y_n - y\rangle \le 0 \implies y_n \to y$ strongly in $Y$. Without boundedness and demicontinuity, type $(S)_+$ does not imply pseudomonotonicity: even on $Y = \mathbb{R}$ (where weak and norm convergence coincide), the bounded operator
  \[
    F(y)(z) = \begin{cases} z, & y = 0, \\ y z, & y \neq 0 \end{cases}
  \]
  is of type $(S)_+$ (for $y_n \to y$, strong convergence already holds automatically), yet for $y_n = 1/(n+1) \to 0$ one has $F(y_n)(1) = 1/(n+1) \to 0 \neq 1 = F(0)(1)$ (so demicontinuity fails at $0$; equivalently $\limsup_{n \to \infty} F(y_n)(y_n - 0) = 0 \le 0$, while at $v = -1$, $F(0)(0 - (-1)) = 1 > 0 = \liminf_{n \to \infty} F(y_n)(y_n - (-1))$). Note that where the paper applies this implication in Section 3 (`main.tex:631–641`, citing Migórski–Ochal–Sofonea, *Nonlinear Inclusions and Hemivariational Inequalities*, Theorem 3.69), the operator $A$ is already proved bounded and continuous in Proposition 6.
- **Counterexample in Lean**: `Papers.«arxiv-2309.08458».jumpSPlusOp`, `Papers.«arxiv-2309.08458».isBoundedDualOp_jumpSPlusOp`, `Papers.«arxiv-2309.08458».isTypeSPlusOp_jumpSPlusOp`, `Papers.«arxiv-2309.08458».not_isDemicontinuousOp_jumpSPlusOp`, `Papers.«arxiv-2309.08458».not_isPseudomonotoneOp_jumpSPlusOp`, and `Papers.«arxiv-2309.08458».exists_bounded_typeSPlus_not_pseudomonotone` (`Papers/arxiv-2309.08458/PseudomonotoneCounterexamples.lean`).
- **Amended statement in Lean**: `Papers.«arxiv-2309.08458».isPseudomonotoneOp_of_bounded_demicontinuous_typeSPlus` (`Papers/arxiv-2309.08458/Pseudomonotone.lean`), establishing that every bounded, demicontinuous operator of type $(S)_+$ on a real normed space is pseudomonotone.

---

### 2. Reflexivity of $Y$ in Brézis–Browder Surjectivity (`main.tex`, Section 2, Theorem 5, lines 404–408)

- **Source location**: `main.tex`, Section 2, line 335 (`"Let (Y, \|\cdot\|_Y) be a Banach space..."`), Theorem 4 (lines 387–400), and Theorem 5 (lines 404–408: `"Let Y be a Banach space and F : Y \to Y^* be pseudomonotone and coercive. Then F is surjective."`).
- **Note**: Section 2 introduces $(Y, \|\cdot\|_Y)$ as an arbitrary Banach space (both Theorem 4 on lines 387–400 and Theorem 5 on lines 404–408 assume only `"Let Y be a Banach space"`; reflexivity is first stated on line 445 for the Sobolev subspace $V$). On a non-reflexive Banach space, a bounded, norm-continuous, monotone (hence pseudomonotone) and coercive operator $F : Y \to Y^*$ need not be surjective, by James's characterization of reflexivity: on the separable non-reflexive Banach space $Y = C_0(\mathbb{N}, \mathbb{R}) = c_0$ of sequences vanishing at infinity, define Kuiper's smooth equivalent gauge $p_K : C_0(\mathbb{N}, \mathbb{R}) \to [0, \infty)$ (`kuiperGauge`) by $p_K(0) = 0$ and, for $u \neq 0$, as the unique $t > 0$ solving $\sum_{n=0}^\infty \psi(u(n)/t) = 1$, where $\psi(s) = \max(|s| - 1, 0)^2$ (satisfying $\frac{1}{2}\|u\|_\infty \le p_K(u) \le \|u\|_\infty$). Setting $\psi'(s) = 2(\max(s - 1, 0) - \max(-s - 1, 0))$ and $D(u) = \sum_{n=0}^\infty (u(n)/p_K(u))\,\psi'(u(n)/p_K(u)) = 2 + \sum_{n=0}^\infty |\psi'(u(n)/p_K(u))| \ge 2$, the associated duality operator (`kuiperDualOp`)
  \[
    F(0) = 0, \qquad F(u)(v) = \frac{p_K(u)}{D(u)} \sum_{n=0}^\infty \psi'\!\left(\frac{u(n)}{p_K(u)}\right) v(n) \quad (u \neq 0)
  \]
  is bounded ($\|F(u)\|_{c_0^*} \le \|u\|_\infty$), norm-continuous, monotone, pseudomonotone, and coercive ($F(u)(u) = p_K(u)^2 \ge \frac{1}{4}\|u\|_\infty^2$), yet the functional $f_0(v) = \sum_{n=0}^\infty 2^{-(n+1)} v(n) \in C_0(\mathbb{N}, \mathbb{R})^*$ satisfies $f_0(e_n) = 2^{-(n+1)} > 0$ for every $n \in \mathbb{N}$ whereas $F(u)(e_n) = 0$ for all sufficiently large $n$, so $f_0$ lies outside the range of $F$. In Section 3 (`main.tex:440–445`), Theorem 5 is applied exclusively to the closed Sobolev subspace $V \subseteq W^{1,p}(\Omega)$ ($1 < p < \infty$), which is reflexive.
- **Counterexample in Lean**: `Papers.«arxiv-2309.08458».kuiperDualOp`, `Papers.«arxiv-2309.08458».isPseudomonotoneOp_kuiperDualOp`, `Papers.«arxiv-2309.08458».isCoerciveDualOp_kuiperDualOp`, `Papers.«arxiv-2309.08458».not_surjective_kuiperDualOp`, `Papers.«arxiv-2309.08458».exists_banach_pseudomonotone_coercive_not_surjective`, and `Papers.«arxiv-2309.08458».not_surjective_inclusionInDoubleDual_c0` (`Papers/arxiv-2309.08458/PseudomonotoneCounterexamples.lean`).
- **Amended statement in Lean**: `Papers.«arxiv-2309.08458».surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp` (`Papers/arxiv-2309.08458/Pseudomonotone.lean`), assuming reflexivity `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)`.

---

### 3. Lower Bound $1 < \theta$ on the Reaction Exponent (`main.tex`, Section 1, line 183 & Section 3, line 642)

- **Source location**: `main.tex`, Section 1, line 183 (`"Let 1 < q < p < +\infty, \alpha, \beta, \mu > 0, b > 0 and \theta < p^*"`) and Section 3, proof of Theorem 8(ii), lines 642–646 (`"As concerns operator B, it is monotone and continuous, and satisfies \|Bu\|_{V^*} \le c_1 \|u\|_V^{\theta - 1} for all u \in V"`).
- **Note**: The standing parameter list writes $\theta < p^*$ without the lower bound $1 < \theta$. On the planar open unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ ($N = 2$, $p = 3$, $q = 2$, so $p^* = +\infty$) with $\Gamma_1 = \partial B(0, 1)$ and the smooth radial profile $u_1(x) = 1 - \|x\|^2 \in V$ (strictly positive everywhere on $B(0, 1)$, so $|u(x)|^{\theta - 2} u(x) = u(x)^{\theta - 1}$ involves no zero-base evaluation on $\Omega$):
  1. For $\theta = 3/4 \in (0, 1)$ ($\theta < p^*$) and $u_2 = 2 u_1 \in V$, both individual reaction integrals $\int_{B(0, 1)} \beta |u_i(x)|^{\theta - 2} u_i(x)(u_2(x) - u_1(x))\,dx$ ($i = 1, 2$) are finite (with bounded continuous integrands proportional to $(1 - \|x\|^2)^{3/4}$ on $B(0, 1)$), yet
     \[
       \langle B u_2 - B u_1, u_2 - u_1\rangle = \beta\bigl(2^{-1/4} - 1\bigr) \int_{B(0, 1)} (1 - \|x\|^2)^{3/4}\,dx < 0,
     \]
     so $B$ is not monotone.
  2. At the borderline exponent $\theta = 1 < p^*$, $B : V \to V^*$ is well-defined on all of $V$, yet the sequences $u_n^\pm = \pm \frac{1}{n+1} u_1 \to 0$ strongly in $V$ (strictly positive and strictly negative everywhere on $B(0, 1)$, respectively) satisfy $\langle B(u_n^\pm), u_1\rangle = \pm \beta \int_{B(0, 1)} (1 - \|x\|^2)\,dx \neq 0 = \langle B(0), u_1\rangle$ (with `reactionOpThetaOne` instantiating $\beta = 1$), so $B$ is neither norm-continuous nor demicontinuous at $0$.
- **Counterexamples in Lean**: `Papers.«arxiv-2309.08458».exists_sublinear_theta_reaction_not_monotone_unitBall2D` and `Papers.«arxiv-2309.08458».exists_theta_eq_one_reaction_not_continuous_unitBall2D` (`Papers/arxiv-2309.08458/BoundaryCounterexamples.lean`).
- **Amended statement in Lean**: All theorems involving the reaction operator $B$ (`reactionOp`) make the standard superlinear-subcritical range `1 < θ` and `ENNReal.ofReal θ < sobolevCriticalExp N p` explicit (`Papers/arxiv-2309.08458/{Defs,Operators,ExistenceComparison,OptimalControl}.lean`).

---

### 4. Closure Separation $\overline{\Gamma_1} \cap \overline{\Gamma_3} = \emptyset$ for Nonemptiness of the Mixed-Dirichlet Constraint Set $K$ (`main.tex`, Section 1, lines 180–182; Section 2, eq. (2.2), line 449; Section 3, Theorem 8(i), line 600)

- **Source location**: `main.tex`, Section 1, lines 180–182 (`"with a Lipschitz boundary \Gamma := \partial\Omega which is divided into three measurable and mutually disjoint parts \Gamma_1, \Gamma_2, and \Gamma_3 such that \Gamma_1 is of positive measure"`), Section 2, lines 449–451 (`K := \{u \in V \mid u = b \text{ on } \Gamma_3\}`, $b > 0$), Section 3, Theorem 8(i) (line 600: `"Problem 1 has a unique solution u_\infty \in K"`), and Section 4, Theorem 11(i) (lines 1102–1104).
- **Note**: Measurable mutual disjointness of $\Gamma_1, \Gamma_2, \Gamma_3$ allows $\overline{\Gamma_1} \cap \overline{\Gamma_3} \neq \emptyset$ (even when all three boundary arcs are smooth connected arcs of strictly positive surface measure, e.g. when $\Gamma_2$ does not separate $\Gamma_1$ from $\Gamma_3$). In the supercritical Sobolev regime $p > N$ (included in $1 < q < p < +\infty$), Morrey's embedding $W^{1,p}(\Omega) \hookrightarrow C^{0, 1 - N/p}(\overline{\Omega})$ implies that every $u \in W^{1,p}(\Omega)$ admits a continuous representative $f \in C(\overline{\Omega})$ whose restriction to $\partial\Omega$ agrees $\sigma_\partial$-almost everywhere with the Sobolev trace of $u$. On $\Omega = B(0, 1) \subset \mathbb{R}^2$ ($N = 2$) with $p = 3 > 2$, $q = 2$, $b = 1 > 0$, and the three mutually disjoint positive-surface-measure arcs
  \[
    \Gamma_1 = \{x \in \partial B(0, 1): x_1 > 0\}, \quad
    \Gamma_2 = \{x \in \partial B(0, 1): x_1 \le 0,\ x_2 < 0\}, \quad
    \Gamma_3 = \{x \in \partial B(0, 1): x_1 \le 0,\ x_2 \ge 0\},
  \]
  every open neighborhood of $(0, 1) \in \overline{\Gamma_1} \cap \overline{\Gamma_3}$ intersects both $\Gamma_1$ and $\Gamma_3$ in sets of positive $1$-dimensional Hausdorff surface measure. Consequently any $u \in K$ would force $0 = f(0, 1) = 1$, so $K = \emptyset$ and Problem 1 (hence also Problem 9) has no weak solution. (Theorem 8(i) cites Lemma 6 of Zeng–Migórski–Tarzia (2021), which shifts Problem 1 by a fixed boundary lift $u_0 \in K$, tacitly requiring $K \neq \emptyset$.)
- **Counterexample in Lean**: `Papers.«arxiv-2309.08458».isMixedBoundaryPartition_touching_arcs_unitBall2D`, `Papers.«arxiv-2309.08458».dirichletSetK_eq_empty_touching_arcs_unitBall2D`, and `Papers.«arxiv-2309.08458».not_exists_isWeakSolutionProblem1_touching_arcs_unitBall2D` (`Papers/arxiv-2309.08458/BoundaryCounterexamples.lean`).
- **Amended statement in Lean**: `Papers.«arxiv-2309.08458».nonempty_dirichletSetK_of_disjoint_closure` (`Papers/arxiv-2309.08458/Defs.lean`) proves via smooth compactly supported Urysohn cutoffs (`MeasureTheory.exists_w1p_boundary_const_of_disjoint_closure`) that `Disjoint (closure Γ₁) (closure Γ₃)` guarantees `(dirichletSetK hd hΩ p Γ₁ Γ₃ b).Nonempty` for all $1 \le p < \infty$ and $b \in \mathbb{R}$; solvability and asymptotic theorems involving Problem 1 are proved both under `(dirichletSetK ...).Nonempty` and under the geometric separation condition `Disjoint (closure Γ₁) (closure Γ₃)` (`Papers/arxiv-2309.08458/{Operators,ExistenceComparison,OptimalControl}.lean`).

---

### 5. Reflexivity of $Y$ in the Weak-$Y^*$ Characterization of Pseudomonotonicity (`main.tex`, Section 2, lines 335, 376–382)

- **Source location**: `main.tex`, Section 2, line 335 (`"Let (Y, \|\cdot\|_Y) be a Banach space"`), and lines 376–382 (`"Note that the operator F : Y \to Y^* is pseudomonotone if and only if it is bounded and y_n \to y weakly in Y with \limsup_{n\to\infty} \langle F y_n, y_n - y\rangle \le 0 entails \lim_{n\to\infty} \langle F y_n, y_n - y\rangle = 0 and F y_n \to F y weakly in Y^*."`).
- **Note**: For an arbitrary (possibly non-reflexive) Banach space $Y$, sequential pseudomonotonicity is characterized by $\text{weak}^*$ convergence $F y_n \overset{*}{\rightharpoonup} F y$ in $Y^*$ (i.e., $\langle F y_n, z\rangle \to \langle F y, z\rangle$ for all $z \in Y$), whereas weak convergence $F y_n \rightharpoonup F y$ in $\sigma(Y^*, Y^{**})$ requires reflexivity of $Y$. On the non-reflexive Banach space $Y = C_0(\mathbb{N}, \mathbb{R}) = c_0$, let $\theta_k(t) = \max(0, 1 - 2^{k+2}|t - 2^{-k}|)$ ($k \in \mathbb{N}$), whose supports $(\frac{3}{4}2^{-k}, \frac{5}{4}2^{-k})$ are pairwise disjoint, and define `weakConvOp` ($F : C_0(\mathbb{N}, \mathbb{R}) \to C_0(\mathbb{N}, \mathbb{R})^*$) by
  \[
    F(u)(v) = \sum_{k=0}^\infty \theta_k(u(0)) \max\bigl(0, 1 - 2^k |u(k+1)|\bigr)\,v(k+1).
  \]
  Because at most one bump index $k$ is nonzero for each $u$, $F$ is uniformly bounded ($\|F(u)\|_{c_0^*} \le 1$) and pseudomonotone on $C_0(\mathbb{N}, \mathbb{R})$. Yet for $y_n = 2^{-n} e_0 \to 0$ weakly (indeed strongly) in $C_0(\mathbb{N}, \mathbb{R})$, one has $\langle F(y_n), y_n - 0\rangle = 0$ (so $\limsup_{n\to\infty} \langle F(y_n), y_n - 0\rangle \le 0$) and $F(y_n)(v) = v(n+1)$ for all $v \in c_0$, whence the continuous functional $\Phi \in c_0^{**}$ given by $\Phi(\varphi) = \sum_{m=0}^\infty \varphi(e_m)$ (`dualSumFunctional`, bounded by $\|\Phi\| \le 1$) satisfies $\Phi(F(y_n)) = 1 \not\to 0 = \Phi(F(0))$, so $F(y_n)$ does not converge weakly in $c_0^*$ to $F(0)$.
- **Counterexample in Lean**: `Papers.«arxiv-2309.08458».weakConvOp`, `Papers.«arxiv-2309.08458».isBoundedDualOp_weakConvOp`, `Papers.«arxiv-2309.08458».isPseudomonotoneOp_weakConvOp`, and `Papers.«arxiv-2309.08458».exists_banach_pseudomonotone_not_tendsto_toWeakSpace_dual` (`Papers/arxiv-2309.08458/PseudomonotoneCounterexamples.lean`).
- **Amended statement in Lean**: `Papers.«arxiv-2309.08458».isPseudomonotoneOp_iff_tendsto_and_eval` establishes the exact general-Banach equivalence using $\text{weak}^*$ convergence in $Y^*$, while `Papers.«arxiv-2309.08458».isPseudomonotoneOp_iff_tendsto_and_toWeakSpace` establishes the weak-$Y^*$ equivalence under reflexivity `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)` (`Papers/arxiv-2309.08458/Pseudomonotone.lean`).

## Source & Attribution

- **Title**: *A class of elliptic mixed boundary value problems with $(p,q)$-Laplacian: existence, comparison and optimal control*
- **Author(s)**: Shengda Zeng, Stanisław Migórski, Domingo A. Tarzia, Lang Zou, and Van Thien Nguyen
- **Copyright**: Copyright © 2023 Shengda Zeng, Stanisław Migórski, Domingo A. Tarzia, Lang Zou, and Van Thien Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08458 (`arXiv:2309.08458v1`); DOI: `https://doi.org/10.1007/s00033-022-01789-7`; *Z. Angew. Math. Phys.* 73, 151 (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (`https://creativecommons.org/licenses/by/4.0/`, legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, propositions, examples, theorems, and remarks of `arXiv:2309.08458v1` (`main.tex`, Sections 1–4) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem`s. Five minor omitted standing hypotheses identified during formalization (see `## Formalization Notes`) are amended in the main theorems and accompanied by counterexamples on genuine Euclidean Sobolev and Banach spaces.

General-$p$ Sobolev trace compactness, truncation commutation, Euclidean partial boundary traces, mixed-Dirichlet $p$-Poincaré inequalities, and disjoint-closure smooth boundary lifts are developed in [`PaperLib/Analysis/Sobolev/LipschitzTraceLp.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/LipschitzTraceLp.lean), while all paper-specific arguments, operators, comparison principles, and optimal control results are formalized inside `namespace Papers.«arxiv-2309.08458»`.

## Section-to-Module Mapping

| Source Section / Results (`arXiv:2309.08458v1`) | Lean File | Main Declarations |
|:--- |:--- |:--- |
| §2 (Definitions, Theorems 4–5) | `Pseudomonotone.lean` | `IsBoundedDualOp`, `IsTypeSPlusOp`, `IsPseudomonotoneOp`, `IsCoerciveDualOp`, `isMaximalMonotoneDualOp_of_monotone_hemicontinuous`, `isPseudomonotoneOp_of_bounded_demicontinuous_typeSPlus`, `isPseudomonotoneOp_monotone_and_add`, `surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp` |
| §2 formalization notes counterexamples (line 376, lines 376–382, Theorem 5) | `PseudomonotoneCounterexamples.lean` | `jumpSPlusOp`, `exists_bounded_typeSPlus_not_pseudomonotone`, `kuiperDualOp`, `exists_banach_pseudomonotone_coercive_not_surjective`, `weakConvOp`, `exists_banach_pseudomonotone_not_tendsto_toWeakSpace_dual` |
| Nemytskii flux, signed power, $H(l)$, Example 7 | `Nemytskii.lean` | `pLaplaceFluxLp`, `tendsto_lp_of_tendsto_integral_inner_pLaplaceFluxLp_sub`, `signedPowerLp`, `IsRobinBoundaryKernel`, `robinNemytskiiLp`, `powerRobinKernel`, `isRobinBoundaryKernel_powerRobinKernel` |
| §1–§3 setup (eqs. (2.1)–(2.3), Definition 3, $A, B, L, f$, $H(0)$) | `Defs.lean` | `sobolevCriticalExp`, `IsMixedBoundaryPartition`, `pqEnergy`, `mixedSpaceV`, `dirichletSetK`, `dirichletSubmoduleK0`, `IsWeakSolutionProblem1`, `IsWeakSolutionProblem2`, `pqLaplaceOp`, `reactionOp`, `robinBoundaryOp`, `sourceFunctional`, `isWeakSolutionProblem2_iff_operator_eq`, `isWeakSolutionProblem1_iff_variational_eq`, `IsComparisonSignCondition` |
| §1 & §3 formalization notes counterexamples ($\theta \le 1$, $\overline{\Gamma_1} \cap \overline{\Gamma_3} \ne \emptyset$) | `BoundaryCounterexamples.lean` | `exists_sublinear_theta_reaction_not_monotone_unitBall2D`, `exists_theta_eq_one_reaction_not_continuous_unitBall2D`, `dirichletSetK_eq_empty_touching_arcs_unitBall2D`, `not_exists_isWeakSolutionProblem1_touching_arcs_unitBall2D` |
| §2 Proposition 6, §3 coercivity, solvability & $\alpha_n \to \infty$ | `Operators.lean` | `proposition6_pqLaplaceOp`, `isBoundedDualOp_reactionOp`, `isBoundedDualOp_robinBoundaryOp`, `isCoerciveDualOp_pqLaplace_add_reaction_add_robin`, `existsUnique_weakSolutionProblem1`, `existsUnique_weakSolutionProblem2`, `tendsto_weakSolutionProblem2_atTop` |
| §3 Theorem 8 (i)–(vii) | `ExistenceComparison.lean` | `posPartAboveV`, `posPartV`, `weakSolutionProblem1_le_b_ae`, `weakSolutionProblem2_le_b_ae_and_trace`, `weakSolutionProblem2_le_weakSolutionProblem1_ae`, `weakSolutionProblem2_mono_alpha_ae`, `theorem8_existence_comparison_convergence` |
| §4 Problems 9–10, Theorems 11–12, Remark 13 & joint 2D witness | `OptimalControl.lean` | `costProblem3`, `costProblem4`, `theorem11_optimal_control_existence`, `theorem12_optimal_control_asymptotics`, `theorem12_optimal_control_asymptotics_unique`, `remark13_grad_optimal_control_existence`, `remark13_grad_optimal_control_asymptotics`, `exists_unitBall2D_joint_model_verification` |

## Verification

- All declarations in `Papers/arxiv-2309.08458/` reside inside `namespace Papers.«arxiv-2309.08458»`.
- Axioms audited via `lake exe axioms --module`: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- Scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, static source checks, and non-vacuity checks pass on all modules.
