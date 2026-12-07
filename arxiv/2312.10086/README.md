# Formalization of `arXiv:2312.10086v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor missing hypotheses, convention clarifications, and typographical slips identified in the compiled LaTeX source of `arXiv:2312.10086v1` (*A Necessary Optimality Condition for Extended Weighted Generalized Fractional Optimal Control Problems*, by Houssine Zine, El Mehdi Lotfi, Delfim F. M. Torres, and Noura Yousfi) during formalization, along with the repaired formal statements and machine-checked counterexamples.

---

### 1. Non-vanishing control sensitivity $\partial f / \partial u \ne 0$ in Theorem 2

- **Source statement (`arXiv:2312.10086v1`, Section 3, Theorem 2)**: Theorem 2 states that if $(x, u)$ is a minimizer of the extended weighted generalized fractional optimal control problem (10)–(12), then there exists a costate $\lambda$ satisfying the Hamiltonian system (13) and the stationary condition (14):
  $$\frac{\partial \mathcal{H}}{\partial u}(t, x(t), \lambda(t), u(t)) = \frac{\partial L}{\partial u}(t, x(t), u(t)) + \lambda(t)\frac{\partial f}{\partial u}(t, x(t), u(t)) = 0.$$
- **Note**: Section 3 informally assumes the dynamic system is controllable (`main.tex`, line 300: *"assumed to be controllable"*) without defining controllability, and in Eq. (19) of the proof of Theorem 2, $\lambda(t)$ is chosen specifically to eliminate the coefficient $\left(\frac{\partial L}{\partial u} + \lambda \frac{\partial f}{\partial u}\right)$ of $\delta u(t)$ (i.e., $\lambda(t) = -\frac{\partial L / \partial u}{\partial f / \partial u}$), while admissible control variations $\delta u$ corresponding to state perturbations $\delta x$ are obtained implicitly from $\delta({^{R}_{a,w}D^{\alpha,\beta}} x) = \frac{\partial f}{\partial x}\delta x + \frac{\partial f}{\partial u}\delta u$. Because `IsEWGFOCPMinimizer` does not encode an unformalized controllability hypothesis, abnormal (singular) minimizers with $\partial f / \partial u(t, x(t), u(t)) = 0$ can violate Eq. (14).
- **Formalization repair**: `Papers.arxiv_2312_10086.necessary_optimality_ewgfocp` includes the constraint-qualification hypothesis `hreg : ∀ t ∈ Icc a b, partialU f t (x t) (u t) ≠ 0`, which holds automatically for control-affine dynamics with non-vanishing control coefficient (in particular for $f(t, x, u) = u$ in Theorem 3).
- **Counterexample (`Papers.arxiv_2312_10086.counterexample_ewgfocp_singular_control`)**: On $[0, 1]$ with $B \equiv 1$, $\alpha = 1/2$, $\beta = 1$, $w \equiv 1$, $U = \mathbb{R}$, $f(t, x, u) = u^2$, $L(t, x, u) = u$, and boundary values $x_a = x_b = 0$, the feasible set is the singleton $\{(0, 0)\}$ (violating controllability), so $(x, u) = (0, 0)$ is a global minimizer (`IsEWGFOCPMinimizer`), yet at $t = 0$ the stationary condition (14) requires $1 + \lambda(0) \cdot 0 = 0$, so no costate $\lambda : \mathbb{R} \to \mathbb{R}$ exists. This witnesses why `hreg` cannot be dropped from `necessary_optimality_ewgfocp` when controllability is omitted from `IsEWGFOCPMinimizer`.

---

### 2. Typographical slip $\partial L / \partial x$ for $\partial L / \partial u$ in Eq. (25)

- **Source statement (`arXiv:2312.10086v1`, Section 4, Theorem 3)**: In Theorem 3, Eq. (25) is printed as
  $$\frac{\partial L}{\partial x} + w(t)^2\,{^{R}D_{b,w}^{\alpha,\beta}} \frac{\frac{\partial L}{\partial x}}{w(t)^2} = 0.$$
- **Note**: The numerator inside the right-sided fractional derivative is a typographical slip for $\frac{\partial L}{\partial u}$. Eq. (27) in the paper's own proof explicitly writes $\frac{\partial L}{\partial u}$ in that numerator and uses $\frac{\partial H}{\partial u} - \lambda = \frac{\partial L}{\partial u}$ to equate it to $-\lambda$.
- **Formalization repair**: `Papers.arxiv_2312_10086.SatisfiesWeightedGenFracEulerLagrange` (and `weightedGenFrac_eulerLagrange`) states the equation with $\partial L / \partial u$ in the second numerator, matching Eq. (27).
- **Counterexample (`Papers.arxiv_2312_10086.counterexample_printed_eulerLagrange_typo`)**: On $[0, 1]$ with $B \equiv 1$, $\alpha = 1/2$, $\beta = 1$, $w \equiv 1$, $x_a = 1/2$, $x_b = 1$, and
  $$L(t, x, u) = \frac{1}{2}(u - 1)^2 + \left(x - \frac{1 + t}{2}\right) - \left(1 - \frac{t}{2}\right)(u - 1),$$
  the trajectory $x_0(t) = (1 + t)/2$ is an exact global minimizer (`IsFracVarMinimizer`) and satisfies the repaired Euler–Lagrange equation (`SatisfiesWeightedGenFracEulerLagrange`) identically on $[0, 1]$, whereas at $t = 1$ the printed formula with $\partial L / \partial x \equiv 1$ in the second numerator evaluates to $1 + {^{R}D_{1,1}^{1/2,1}}(1)(1) = 1 + 2 = 3 \ne 0$.

---

### 3. Kernel sign in Definition 2 (Eq. (7))

- **Source statement (`arXiv:2312.10086v1`, Section 2, Definition 2, Eq. (7))**: The right-weighted Riemann–Liouville fractional integral $^{RL}I_{b,w}^{\beta} f(x)$ is printed with $(x - s)^{\beta - 1}$ inside $\int_x^b (\cdot)\,ds$ for $x < b$.
- **Formalization adjustment**: Since $x - s < 0$ for $s \in (x, b)$, the standard right-sided kernel $(s - x)^{\beta - 1}$ (matching $(s - x)^\beta$ in Eq. (5)) is used in `MeasureTheory.rightWeightedRLIntegral`.

---

### 4. Weight regularity and `AC([a, b])` pairing in Theorem 1 and Remark 1

- **Source statement (`arXiv:2312.10086v1`, Section 2, Theorem 1 & Remark 1)**: Definitions 1–2 assume $w \in C^1([a, b])$ with $w > 0$, whereas Theorem 1 writes $\omega \in C^1(a, b)$ with $\omega > 0$ (and $w$ in Eqs. (8)–(9)), and Remark 1 notes that the costate $\lambda$ is absolutely continuous on a bounded closed interval and hence in $L^2$.
- **Formalization adjustment**: Theorems 1–3 consistently require $w \in C^1([a, b])$ (`ContDiffOn ℝ 1 w (Icc a b)`) with $w > 0$ on $[a, b]$ matching Definitions 1–2. In addition, `Papers.arxiv_2312_10086.integral_ac_mul_leftWeightedGenFracDeriv` explicitly pairs $x \in H^1(a, b)$ with `AbsolutelyContinuousOnInterval lam a b` (generalizing $\lambda \in H^1(a, b)$ in Eq. (9) per Remark 1).

---

### 5. Domain interval $[a, b]$, open control set $U$, and regularity hypotheses (`ContDiffOn ℝ 1`, `B α ≠ 0`)

- **Interval generalization**: Remark 1 and the opening paragraph of Section 3 refer to $[0, T]$, while Eqs. (10)–(14) and Theorems 2–3 use $[a, b]$. The formalization uniformly uses an arbitrary compact interval $[a, b]$ with $a < b$.
- **Open control set `IsOpen U`**: Section 3 explicitly assumes *"Let $U \subset \mathbb{R}$ be a given nonempty open set"* (`main.tex`, line 282); `necessary_optimality_ewgfocp` (and its Remark 2 corollaries) includes `hU : IsOpen U` explicitly, while nonemptiness of $U$ follows from the existence of an admissible control in `IsEWGFOCPMinimizer` on $[a, b]$ ($a < b$).
- **Explicit non-vanishing normalization `B α ≠ 0`**: The normalization weights $\phi(\alpha) = (1 - \alpha)/B(\alpha)$ and $\psi(\alpha) = \alpha/B(\alpha)$ implicitly require $B(\alpha) \ne 0$; this is made explicit as `hB : B α ≠ 0` in Theorems 1–3.
- **Continuous differentiability (`ContDiffOn ℝ 1`) on $[a, b] \times \mathbb{R} \times \mathbb{R}$**: Section 3 assumes $L, f : [a, b] \times \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ are differentiable with respect to all their arguments (and Section 4 assumes $L$ is differentiable). To justify dominated convergence, the implicit control variation in the proof of Theorem 2, and continuity of the costate $\lambda$ rigorously, `necessary_optimality_ewgfocp` (Theorem 2) and `weightedGenFrac_eulerLagrange` (Theorem 3) assume `ContDiffOn ℝ 1` regularity on `Icc a b ×ˢ univ ×ˢ univ`.

## Source & Attribution

- **Title**: *A Necessary Optimality Condition for Extended Weighted Generalized Fractional Optimal Control Problems*
- **Author(s)**: Houssine Zine, El Mehdi Lotfi, Delfim F. M. Torres, Noura Yousfi
- **Copyright**: Copyright © 2023 Houssine Zine, El Mehdi Lotfi, Delfim F. M. Torres, Noura Yousfi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10086 (`arXiv:2312.10086v1`); DOI: https://doi.org/10.1016/j.rico.2023.100356; *Results in Control and Optimization* 14 (2024), Art. 100356, 5 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all mathematical definitions, preliminary lemmas, main theorems, special-case remarks, and variational applications of `arXiv:2312.10086v1` inside `namespace Papers.arxiv_2312_10086`. Every theorem and lemma is proved completely with zero `sorry`s and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no additional axioms are introduced or imported.

All weighted generalized fractional operators and interval Sobolev spaces are built on shared canonical carriers in `PaperLib.Analysis.FractionalCalculus.WeightedGeneralized` (`MeasureTheory.MemIntervalH1`, representing $H^1(a, b)$ trajectories by their unique continuous representatives on $[a, b]$ with $W^{1,2}(a, b)$ weak derivatives so pointwise boundary evaluations $x(a) = x_a$ and $x(b) = x_b$ are unambiguous, `MeasureTheory.leftWeightedRLIntegral`, `MeasureTheory.rightWeightedRLIntegral`, `MeasureTheory.leftWeightedGenFracIntegral`, `MeasureTheory.rightWeightedGenFracIntegral`, `MeasureTheory.leftWeightedGenFracDeriv`, `MeasureTheory.rightWeightedGenFracDeriv`, and the boundary-free integration by parts identities `MeasureTheory.integral_mul_rightWeightedGenFracDeriv` and `MeasureTheory.integral_mul_leftWeightedGenFracDeriv`) and `PaperLib.Analysis.SpecialFunctions.MittagLeffler` (`Real.mittagLefflerOne`).

## Module Organization

- `Papers/arxiv_2312_10086/Preliminaries.lean`: Section 2 normalization weights (`genFracPhi`, `genFracPsi`, `genFracMu`), Mittag–Leffler series representation (Eq. (2)), $L^p$–$L^q$ Hölder pairing on $[a, b]$, and weighted generalized fractional integration by parts (Theorem 1, Eqs. (8)–(9), Remark 1).
- `Papers/arxiv_2312_10086/PontryaginMaximumPrinciple.lean`: Section 3 formulation of the Extended Weighted Generalized Fractional Optimal Control Problem (Eqs. (10)–(12)), Hamiltonian and augmented objective (Eqs. (15)–(16)), first variation (Eqs. (17)–(19)), weak Pontryagin maximum principle (Theorem 2), Caputo–Fabrizio / Atangana–Baleanu / weighted Atangana–Baleanu specializations (Remark 2), non-vacuity witness (`ewgfocp_minimizer_witness`), and singular-control counterexample (`counterexample_ewgfocp_singular_control`).
- `Papers/arxiv_2312_10086/EulerLagrange.lean`: Section 4 weighted generalized fractional calculus of variations problem (Eqs. (23)–(24)), weighted generalized fractional Euler–Lagrange equation (Theorem 3), special-case Euler–Lagrange corollaries (Remark 3), non-vacuity witness (`fracVar_minimizer_witness`), and counterexample to the printed $\partial L/\partial x$ typographical slip (`counterexample_printed_eulerLagrange_typo`).
- `## Formalization Notes`: Documentation of minor hypotheses, convention clarifications, and typographical slips identified and repaired during formalization, together with links to formal counterexamples.

## Source-to-Lean Correspondence

| Paper Reference (`arXiv:2312.10086v1`) | Lean Declaration (`Papers.arxiv_2312_10086`) |
|:--- |:--- |
| Section 2, normalization weights | `genFracPhi_eq`, `genFracPsi_eq`, `genFracMu_eq`, `genFracPhi_zero_eq_one`, `genFracPsi_div_phi`, `genFracPhi_mul_mu` |
| Section 2, Mittag–Leffler series (Eq. (2)) | `mittagLefflerOne_eq_tsum_pow_div_Gamma` |
| Section 2, Theorem 1 & Remark 1 (Eqs. (8)–(9)) | `integrableOn_mul_of_memLp_holderConjugate`, `intervalIntegrable_mul_of_memLp_holderConjugate`, `memLp_two_of_absolutelyContinuousOnInterval`, `integral_ac_mul_leftWeightedGenFracDeriv` |
| Section 3, EWGFOCP problem (Eqs. (10)–(12)) | `IsAdmissibleControl`, `IsAdmissiblePair`, `ewgfocpObjective`, `IsEWGFOCPMinimizer` |
| Section 3, Hamiltonian & augmented objective (Eqs. (15)–(16)) | `ewgfocpHamiltonian`, `ewgfocpAugmentedObjective`, `ewgfocpAugmentedObjective_eq_ewgfocpObjective`, `SatisfiesHamiltonianSystem`, `SatisfiesStationaryCondition` |
| Section 3, first variation (Eqs. (17)–(19)) | `firstVariation_augmentedObjective_eq` |
| Theorem 2 | `necessary_optimality_ewgfocp` |
| Remark 2 (items 1–3, Eqs. (20)–(22)) | `necessary_optimality_caputoFabrizio`, `necessary_optimality_atanganaBaleanu`, `necessary_optimality_weightedAtanganaBaleanu` |
| Section 4, variational problem (Eqs. (23)–(24)) | `fracVarFunctional`, `IsFracVarAdmissible`, `IsFracVarMinimizer`, `SatisfiesWeightedGenFracEulerLagrange` |
| Theorem 3 | `weightedGenFrac_eulerLagrange` |
| Remark 3 | `caputoFabrizio_eulerLagrange`, `atanganaBaleanu_eulerLagrange`, `weightedAtanganaBaleanu_eulerLagrange` |
