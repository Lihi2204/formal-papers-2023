# Topologically-Induced Suppression of Explosive Synchronization

Lean 4 formalization of Manuel Miranda, Mattia Frasca, and Ernesto Estrada, *"Topologically-induced suppression of explosive synchronization"* (`arXiv:2301.08000v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement, typographical, and modeling discrepancies in the compiled LaTeX source (`DraftCayley.tex`, `arXiv:2301.08000v2`) identified during formalization, together with their repairs, explicit hypothesis assumptions, and compiling Lean 4 counterexamples.

### 1. Pairwise Kuramoto Order Parameter Modulus Placement (`DraftCayley.tex`, Section II, Eq. `(2.3)`)

- **Source statement**: Eq. `(2.3)` defines the pairwise Kuramoto order parameter by
  $$r_{ij} = \langle \lvert e^{\mathrm{i}(\theta_i(t) - \theta_j(t))} \rvert \rangle_T,$$
  with the complex modulus placed inside the time average.
- **Note**: Because $\lvert e^{\mathrm{i}x} \rvert = 1$ for every real angle $x \in \mathbb{R}$, the right-hand side identically equals $1$ for every $T > 0$ and every phase trajectory $\theta$, independent of whether oscillators $i$ and $j$ are phase-coherent.
- **Formalization & counterexample**: `Papers.arxiv_2301_08000.pairwiseKuramotoOrder` formalizes the literal expression in Eq. `(2.3)` and `pairwiseKuramotoOrder_eq_one` proves it equals $1$ for all $T > 0$, while `pairwiseCoherence` places the modulus outside the time average. `erratum_pairwiseKuramotoOrder_trivial` (`ErrataCounterexamples.lean`) exhibits two oscillators at distinct frequencies ($\theta_0(t) = 0$, $\theta_1(t) = 2\pi t$) where `pairwiseKuramotoOrder 1 θ 0 1 = 1` whereas `pairwiseCoherence 1 θ 0 1 = 0`.

### 2. Sign of $(\omega_j - \Omega)\sin(\phi_1)$ in Locked Leaf Phases (`DraftCayley.tex`, Section III, Theorem III.1, Eq. `(3.1)`)

- **Source statement**: Eq. `(3.1)` (labeled `eqs:star`) prints the leaf cosine formula as
  $$\cos(\phi_j) = \frac{(\omega_j - \Omega)\sin(\phi_1) \pm \sqrt{(1 - \sin^2(\phi_1))\left(\sigma^2\left(\frac{k_1}{k_j}\right)^{2\alpha} - (\omega_j - \Omega)^2\right)}}{\sigma\left(\frac{k_1}{k_j}\right)^\alpha}.$$
- **Note**: Expanding $\cos(\phi_j) = \cos(\phi_1 + (\phi_j - \phi_1)) = \cos(\phi_1)\cos(\phi_j - \phi_1) - \sin(\phi_1)\sin(\phi_j - \phi_1)$ and substituting $\sin(\phi_j - \phi_1) = \frac{\omega_j - \Omega}{\sigma (k_1 / k_j)^\alpha}$ from Eq. `(3.4)` (labeled `eq:leaf`) produces $-(\omega_j - \Omega)\sin(\phi_1)$ in the numerator rather than $+(\omega_j - \Omega)\sin(\phi_1)$ (and in the proof of Theorem III.1, $(k_j / k_1)^{2\alpha}$ is printed in place of $(k_1 / k_j)^{2\alpha}$).
- **Formalization & counterexample**: `Papers.arxiv_2301_08000.star_phase_locked_analytic` (`StarPhaseLocking.lean`) proves Eq. `(3.1)` with the corrected leading numerator $-(\omega_j - \Omega)\sin(\phi_1)$. `erratum_eq9_positive_sign_fails` (`ErrataCounterexamples.lean`) verifies on the concrete phase-locked trajectory `starExampleTrajectory` on `SimpleGraph.starGraph (0 : Fin 3)` ($\alpha = 0$, $\sigma = 2/3$, $\Omega = 4/3$) that $\cos(\phi_1)$ differs from both branches with $+(\omega_1 - \Omega)\sin(\phi_0)$.

### 3. Intermediate Proof Expressions, Orientation Switch, and Continuum Hypotheses in Theorems III.2 and III.3 (`DraftCayley.tex`, Section III)

- **Source statement & adjustments**:
  1. In the proof of Theorem III.2 (`teor:finalspeed`), the sum over the $n - 1$ leaves $i = 2, \dots, n$ is written with prefactor $n$ rather than $n - 1$ before substituting $n - 1$ to obtain Eq. `(3.5)` (`eq:finalspeed`).
  2. In the proof of Theorem III.3 (`teor:odes`), the relative phase equation for $\phi_j = \theta_j - \theta_1$ prints natural-frequency difference $1 - n$ instead of $\omega_j - \omega_1 = 1 - (n - 1) = 2 - n$ and swaps the coupling exponents $(n - 1)^{-\alpha}$ and $(n - 1)^\alpha$ relative to Eqs. `(3.3)`–`(3.4)`.
  3. **Relative-phase orientation switch**: `star_leaf_hub_phase_diff_deriv` (`OttAntonsenReduction.lean`) uses the leaf-minus-hub orientation $\theta_j - \theta_c$, which yields $\Delta\omega = 2 - n$. By contrast, the polar ODE system Eq. `(3.6)` (`eqs:Rpsi`) in Theorem III.3 has $+(n - 2)$ in $\dot{\psi}$, corresponding to the reversed hub-minus-leaf orientation $\theta_c - \theta_j$ ($\Delta\omega = \omega_c - \omega_j = n - 2$). Accordingly, `ott_antonsen_complex_ode` is stated for a general frequency difference $\Delta\omega$, and `ott_antonsen_polar_ode` specializes $\Delta\omega = n - 2$ to match Eq. `(3.6)`.
  4. **Continuum limit & Ott–Antonsen closure**: In the proof of Theorem III.3, the complex Ott–Antonsen ODE prints $(n - 1)^{\alpha + 1 + (n - 1)^{-\alpha}}$ in the $z^2$ coefficient and omits a factor of $z$ in the $\lvert z \rvert^2$ term. Rather than formalizing a finite-$n \to \infty$ mean-field convergence theorem from `star_leaf_hub_phase_diff_deriv`, `ott_antonsen_complex_ode` takes the continuum density $\rho(t, \varphi)$ and its first Fourier mode $z(t)$ as explicit hypotheses: weak continuity-equation evolution (`hz`), unit normalization $\int_0^{2\pi} \rho(t, \varphi)\,d\varphi = 1$ (`hnorm`), `hz1 : z t = fourierMode 1 (ρ t)`, and the Ott–Antonsen closure ansatz `hz2 : fourierMode 2 (ρ t) = z t ^ 2`. Multiplying the resulting complex ODE by $e^{-\mathrm{i}\psi}$ yields the polar ODE system Eq. `(3.6)`.
- **Formalization**: `star_synchronized_final_angular_speed` (`StarPhaseLocking.lean`), `star_leaf_hub_phase_diff_deriv`, `ott_antonsen_complex_ode`, and `ott_antonsen_polar_ode` (`OttAntonsenReduction.lean`) formalize the exact algebraic derivations leading to Eq. `(3.5)` and Eq. `(3.6)`.

## Source & Attribution

- **Title**: *Topologically-induced suppression of explosive synchronization*
- **Author(s)**: Manuel Miranda, Mattia Frasca, Ernesto Estrada
- **Copyright**: Copyright © 2023 Manuel Miranda, Mattia Frasca, Ernesto Estrada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.08000 (`arXiv:2301.08000v2`); DOI: https://doi.org/10.1063/5.0142418; arXiv physics.soc-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical definitions, theorems, remarks, and deterministic graph constructions in `arXiv:2301.08000v2` (`DraftCayley.tex`):

- **Degree-biased Kuramoto model & order parameters (Section II, Eqs. `(2.1)`–`(2.6)`)**: degree-biased graph Laplacians $L_\alpha = \mathrm{diag}(K^{-\alpha} A K^\alpha) - K^{-\alpha} A K^\alpha$, identification $L_0 = L_c$ and zero row-sum / zero eigenvalue properties, the coupled Kuramoto ODE `(2.1)` with frequency-degree correlation $\omega_i = k_i$, the global Kuramoto order parameter $r(t) \in [0, 1]$ `(2.2)`, pairwise order parameters `(2.3)`, star leaf/hub coherence indicators $R_L$ and $R_H$ `(2.4)`–`(2.5)`, asymptotic ensemble-averaged angular speed $\Omega$ `(2.6)`, degree clusters $C_d$, and the symmetric cluster distance matrix $\Phi$ with maximum eigenvalue $\lambda$.
- **Star-graph phase-locked states and synchronized speed (Section III, Theorems III.1 & III.2; Section IV.A)**: rotating-frame equations `(3.3)`–`(3.4)` on `SimpleGraph.starGraph c`, the exact synchronized angular velocity $\Omega = \frac{(n-1)^{\alpha+1} + (n-1)^{1-\alpha}}{(n-1)^\alpha + (n-1)^{1-\alpha}}$ (Eq. `(3.5)`), specializations and ordering $\Omega_r < \Omega_c < \Omega_a$ ($n \ge 3$) and large-$n$ asymptotics, closed-form locked phases $\sin(\phi_c)$ and $\cos(\phi_j)$ (Eq. `(3.1)`), backward critical coupling $\sigma_c$ (Eq. `(3.2)`), and a concrete phase-locked trajectory on `SimpleGraph.starGraph (0 : Fin 3)` instantiating Theorems III.1 and III.2.
- **Ott–Antonsen reduction, critical thresholds & hysteresis gap (Section III, Theorem III.3 & Remarks III.4–III.5)**: finite-$n$ leaf-to-hub phase-difference ODE ($\theta_j - \theta_c$, $\Delta\omega = 2 - n$), continuum Ott–Antonsen complex amplitude ODE under continuity-equation (`hz`), normalization (`hnorm`), and Ott–Antonsen closure (`hz2`) hypotheses, polar decoupling at $\Delta\omega = n - 2$ ($\theta_c - \theta_j$) into the $(r, \psi)$ system (Eq. `(3.6)`), equilibrium classification into coherent ($r = 1$, $\sigma \ge \sigma_c$) and incoherent ($\psi = \pi/2$, $\sigma \le \sigma_s$) branches (Eqs. `(3.7)`–`(3.9)`), equality of $\sigma_c$ across both analytical derivations (Remark III.4), and strict positivity, ordering $\Delta\sigma(1) < \Delta\sigma(0) < \Delta\sigma(-1)$, and $n \to \infty$ asymptotics of the hysteresis width $\sigma_s - \sigma_c$ (Remark III.5).
- **Irregular Cayley trees (Section IV.A.1)**: depth-indexed inductive construction of irregular Cayley trees of maximum degree $k$, proof of the tree property (`SimpleGraph.IsTree`), exact orbit-depth degree formulas ($k$ at the root, $k - d$ at depth $d > 0$), degree-cluster identification, and vertex count $|V| = 81$ at $k = 5$.

Numerical ODE integration plots and Monte Carlo continuation experiments on Barabási–Albert networks in Sections IV–V are empirical simulations outside the formal theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2301_08000.lean` | Root umbrella importing all modules in `Papers.arxiv_2301_08000`. |
| `Papers/arxiv_2301_08000/Model.lean` | Degree-biased Laplacians `L_α`, Kuramoto dynamics `(2.1)`, global/pairwise order parameters `(2.2)`–`(2.5)`, limit angular speed `Ω` `(2.6)`, degree clusters, and cluster distance matrix `Φ` with maximum eigenvalue `λ`. |
| `Papers/arxiv_2301_08000/StarPhaseLocking.lean` | Rotating-frame ODEs `(3.3)`–`(3.4)`, Theorems III.1 and III.2, specializations and large-star asymptotics of `Ω`, and an explicit phase-locked solution on `starGraph (0 : Fin 3)`. |
| `Papers/arxiv_2301_08000/OttAntonsenReduction.lean` | Leaf-to-hub phase-difference ODE, continuum Ott–Antonsen reduction, polar `(r, ψ)` ODEs `(3.6)`, equilibrium branches and thresholds `σ_c, σ_s` (Theorem III.3), and Remarks III.4–III.5. |
| `Papers/arxiv_2301_08000/CayleyTree.lean` | Inductive irregular Cayley trees of maximum degree `k`, proof of `SimpleGraph.IsTree`, orbit degrees, degree-cluster decomposition, and vertex count at `k = 5`. |
| `Papers/arxiv_2301_08000/ErrataCounterexamples.lean` | Remark III.4 bridge between `starCriticalCoupling` and `odeCriticalCoupling`, plus compiling counterexamples for source statement discrepancies in `## Formalization Notes`. |
