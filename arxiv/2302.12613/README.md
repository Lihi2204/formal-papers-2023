# The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs

Lean 4 formalization of Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613v1`). All sound definitions and results in Sections 2–4 are proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For **Theorem 4.1(ii)** (`main.tex:681–684`), the literal global attractivity domain $C([-\tau, 0], \mathbb{R}_+^4) \setminus \{0\}$ is refuted by `Papers.arxiv_2302_12613.BlackLeggedTickSystem.exists_tick_counterexample_not_tendsto_posEquilib` and sharply repaired on the maximal active initial cone `IsTickActiveHistory` by `Papers.arxiv_2302_12613.BlackLeggedTickSystem.theorem4_1_ii_repaired` (see `## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title**: *The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs*
- **Author(s)**: Xiao-Qiang Zhao
- **Copyright**: Copyright © 2023 Xiao-Qiang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.12613 (`arXiv:2302.12613` / `arXiv:2302.12613v1`, submitted 2023-02-24); arXiv math.DS (2023), `main.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 4.1(ii)** (`main.tex:681–684`, `arXiv:2302.12613v1`): Literal statement that for $\mathcal{R}_0 > 1$, the positive equilibrium $u^*$ of `(4.1)` is globally asymptotically stable in $C([-\tau, 0], \mathbb{R}_+^4) \setminus \{0\}$ is refuted under all standing assumptions of Section 4 by `Papers.arxiv_2302_12613.BlackLeggedTickSystem.exists_tick_counterexample_not_tendsto_posEquilib` (concrete witness) and `Papers.arxiv_2302_12613.BlackLeggedTickSystem.exists_not_tendsto_posEquilib_of_one_lt_R0` (arbitrary parameters with $\mathcal{R}_0 > 1$). See `## Formalization Notes` and the sharp repaired theorem `Papers.arxiv_2302_12613.BlackLeggedTickSystem.theorem4_1_ii_repaired`.
- **Downstream dependents**: None (Theorem 4.1(ii) is the final theorem of Section 4; its sharp repair on the maximal active initial cone `IsTickActiveHistory` is formalized as `Papers.arxiv_2302_12613.BlackLeggedTickSystem.theorem4_1_ii_repaired`).

## Formalization Notes

### Theorem 4.1(ii) (`main.tex:681–684`, `arXiv:2302.12613v1`): initial-history domain for global attractivity when $\mathcal{R}_0 > 1$

- **Compiled source statement**: In `main.tex:681–684`, Theorem 4.1(ii) states that if $\mathcal{R}_0 > 1$, then the spatially homogeneous black-legged tick system `(4.1)` admits a unique positive equilibrium $u^*$, and "$u^*$ is globally asymptotically stable in $C([-\tau, 0], \mathbb{R}_+^4) \setminus \{0\}$."
- **Mathematical observation**: In system `(4.1)` (`main.tex:605–610`), the right-hand side depends on the history segment $u_t = (L_t, N_t, (A_q)_t, (A_f)_t) \in C([-\tau, 0], \mathbb{R}_+^4)$ only through $L(t) = (u_t)_1(0)$, $N(t) = (u_t)_2(0)$, $A_q(t - \tau_2) = (u_t)_3(-\tau_2)$, and $A_f(t - \tau_1) = (u_t)_4(-\tau_1)$. Consequently, any continuous nonnegative nonzero initial history $\phi = (\phi_1, \phi_2, \phi_3, \phi_4) \in C([-\tau, 0], \mathbb{R}_+^4) \setminus \{0\}$ satisfying
  $$\phi_1(0) = 0, \qquad \phi_2(0) = 0, \qquad \phi_3|_{[-\tau_2, 0]} \equiv 0, \qquad \phi_4|_{[-\tau_1, 0]} \equiv 0$$
  (for instance, $\phi(\theta) = (-\theta, 0, 0, 0)$ for $\theta \in [-\tau, 0]$) generates the identically zero solution $u(t, \phi) = 0$ for all $t \ge 0$, which does not converge to $u^*$ even when $\mathcal{R}_0 > 1$.
- **Lean disproofs** (`Papers/arxiv_2302_12613/TickThreshold.lean`, proved under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`):
  - `Papers.arxiv_2302_12613.BlackLeggedTickSystem.tickSol_eq_zero_of_not_isTickActiveHistory`: for any parameters `p : BlackLeggedTickSystem` and any nonnegative initial history $\phi \notin \mathrm{IsTickActiveHistory}\, p$, the unique solution satisfies `p.tickSol ϕ t = 0` for all $t \ge 0$.
  - `Papers.arxiv_2302_12613.BlackLeggedTickSystem.counterexampleTickSystem` and `Papers.arxiv_2302_12613.BlackLeggedTickSystem.one_lt_counterexampleTickSystem_R0`: concrete valid parameter choice ($b = 64$, $r_i = 1$, $d_i = 1/20$, $\tau_1 = \tau_2 = 1$, $N_{\mathrm{cap}} = h = 1$) satisfying every positivity assumption of Section 4 with `1 < counterexampleTickSystem.R0`.
  - `Papers.arxiv_2302_12613.BlackLeggedTickSystem.exists_tick_counterexample_not_tendsto_posEquilib`: constructs $\phi \in C_+ \setminus \{0\}$ with `1 < p.R0`, `0 ≤ ϕ`, `ϕ ≠ 0`, `∀ t ≥ 0, p.tickSol ϕ t = 0`, and `¬ Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 p.posEquilib)`.
  - `Papers.arxiv_2302_12613.BlackLeggedTickSystem.exists_not_tendsto_posEquilib_of_one_lt_R0`: shows the same counterexample construction holds for every `p : BlackLeggedTickSystem` satisfying `1 < p.R0`.
- **Sharp repaired theorem** (`Papers/arxiv_2302_12613/TickThreshold.lean`):
  - `Papers.arxiv_2302_12613.BlackLeggedTickSystem.IsTickActiveHistory`: characterizes the maximal active initial cone inside $C_+$:
    $$\phi \ge 0 \quad \wedge \quad \bigl(\phi_1(0) > 0 \;\vee\; \phi_2(0) > 0 \;\vee\; \exists \theta \in [-\tau_2, 0],\, \phi_3(\theta) > 0 \;\vee\; \exists \theta \in [-\tau_1, 0],\, \phi_4(\theta) > 0\bigr).$$
  - `Papers.arxiv_2302_12613.BlackLeggedTickSystem.theorem4_1_ii_repaired`: establishes that for `1 < p.R0`:
    1. `p.posEquilib` is the unique nonzero nonnegative equilibrium of `(4.1)` and is strictly positive in all four components;
    2. `constHistory p.τ 4 p.posEquilib` is Lyapunov stable in $C_+$;
    3. every solution starting in `IsTickActiveHistory p` converges to `p.posEquilib` as $t \to \infty$ (both pointwise and in the history norm on $C([-\tau, 0], \mathbb{R}^4)$);
    4. `IsTickActiveHistory p` is maximal in $C_+$, as any $\phi \in C_+ \setminus \mathrm{IsTickActiveHistory}\, p$ yields `p.tickSol ϕ t = 0` for all $t \ge 0$.

## Scope

- **Mathematical scope**: Covers Sections 2, 3, and 4 of `main.tex` (lines 109–686):
  - **Section 2**: Stability modulus equivalence between autonomous cooperative finite-dimensional linear FDEs and their undelayed constant-evaluation ODE systems (**Theorem 2.1**), fundamental matrix $X(t)$ and Schumacher ramp approximation, variation-of-constants formula, **Lemma 2.1**, Riesz–Markov–Kakutani next-generation integral, $\mathcal{R}_0 = r(\hat{F}\hat{V}^{-1})$, **Theorems 2.2–2.3**, **Remarks 2.1–2.2**, and a concrete delayed $2$-compartment witness.
  - **Section 3**: Spectral radius positivity (**Lemma 3.1**), well-posedness and positivity of the solution $C_0$-semigroup $\mathcal{T}(t)$ for abstract autonomous linear FDEs on ordered Banach spaces, spectral mapping, Thieme's resolvent-positive sign theorem, Arzelà–Ascoli eventual compactness, **Theorem 3.1**, abstract basic reproduction number $\mathcal{R}_0 = r(\hat{\mathcal{F}} \circ \hat{\mathcal{V}}^{-1})$, **Theorem 3.2**, **Remark 3.1**, **Theorem 3.3**, **Remarks 3.2–3.3** (discussion), and an infinite-dimensional witness on $C(\mathbb{N} \cup \{\infty\}, \mathbb{R})$.
  - **Section 4**: The spatially homogeneous black-legged tick population FDE system `(4.1)`, its zero-equilibrium linearization `(4.2)`, the exact closed-form threshold $\mathcal{R}_0$ `(4.3)`, subhomogeneity of $g$ and of the solution maps of `(4.1)` on $C_+$, **Theorem 4.1(i)** ($\mathcal{R}_0 \le 1$ global asymptotic stability of $0$ in $C_+$) with an explicit $\mathcal{R}_0 \le 1$ witness, the disproof of the literal $C_+ \setminus \{0\}$ domain of **Theorem 4.1(ii)**, and the sharp repaired **Theorem 4.1(ii)** on the maximal active initial cone `IsTickActiveHistory` with a non-equilibrium active witness (see `## Formalization Notes`).

## Module Map

| Source section | Lean module(s) | Main formalizations |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2302_12613.lean` | Public re-export of all paper modules |
| §2 (`main.tex` L110–120, L181–186) | `MatrixModulus.lean`, `MatrixStability.lean` | `constHistory`, `constEvalMatrix`, `matrixStabilityModulus`, `matrixSpectralRadius`, Metzler Perron–Frobenius, Driessche–Watmough sign theorem |
| §2 (`main.tex` L121–190) | `FiniteDimSemigroup.lean`, `FiniteDimStability.lean`, `FiniteDimSpectral.lean` | `fdeSemigroup`, compactness for $t > \tau$, `(K)` decomposition, `fdeStabilityModulus`, spectral mapping, **Theorem 2.1** (`sign_fdeStabilityModulus_eq_of_isQuasimonotoneK`) |
| §2 (`main.tex` L191–367) | `FiniteDimFundamental.lean`, `FiniteDimR0.lean` | Signed RMK `extendCLM`, `fundamentalMatrix`, `schumacherRamp`, **Lemma 2.1** (`integral_fundamentalMatrix_eq_inv`), `fdeBasicReprodNumber`, **Theorems 2.2–2.3**, **Remarks 2.1–2.2**, `exists_delayed_fdeR0_witness` |
| §3 (`main.tex` L370–418) | `AbstractHistory.lean`, `AbstractMild.lean`, `AbstractStability.lean` | **Lemma 3.1** (`gelfandRadius_pos_of_map_mem_interior`), `abstractFdeSolution`, `abstractFdeSemigroup`, positivity under `(H)` |
| §3 (`main.tex` L419–490) | `SemigroupSpectral.lean`, `ThiemeResolvent.lean`, `AbstractCompact.lean`, `AbstractSpectral.lean` | Gelfand spectral mapping, compact positive Perron–Frobenius, Thieme resolvent sign theorem, eventual compactness, **Theorem 3.1** (`sign_growthBound_abstractFdeSemigroup_eq_complexSpectralBound`, `sign_growthBound_abstractFdeSemigroup_eq`) |
| §3 (`main.tex` L491–593) | `AbstractR0.lean` | `abstractBasicReprodNumber`, **Theorem 3.2** (`sign_growthBound_abstractFullSemigroup_eq`), **Remark 3.1**, **Theorem 3.3**, `exists_infiniteDimensional_abstractR0_witness` |
| §4 (`main.tex` L595–686) | `TickSystem.lean`, `TickModel.lean`, `TickThreshold.lean` | `BlackLeggedTickSystem`, `(4.1)`–`(4.3)` (`fdeBasicReprodNumber_tickF_tickV`), `tickSol_subhomogeneous`, `historyMap_tickSol_subhomogeneous`, `theorem4_1_i`, `exists_tickSystem_R0_le_one`, `exists_tick_counterexample_not_tendsto_posEquilib`, `theorem4_1_ii_repaired`, `exists_tick_active_nonEquilib_witness` |
