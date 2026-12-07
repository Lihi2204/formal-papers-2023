# Experimenting with Discrete Dynamical Systems (`arXiv:2306.11929`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George Spahn and Doron Zeilberger, *Experimenting with Discrete Dynamical Systems* (`arXiv:2306.11929`, manuscript dated June 21, 2023; `main.tex`).

## Source & Attribution

- **Title**: *Experimenting with Discrete Dynamical Systems*
- **Author(s)**: George Spahn, Doron Zeilberger (Department of Mathematics, Rutgers University, New Brunswick)
- **Copyright**: Copyright © 2023 George Spahn, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.11929 (`arXiv:2306.11929v1`; `SOURCE_LICENSE.txt` records publication date `2023-06-20`, arXiv `math.CO` (2023), staged without version-pinned `arxiv_metadata.json`; manuscript dated June 21, 2023).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration in `Papers.arxiv_2306_11929` (and its supporting `PaperLib.Dynamics.DifferenceEquation.Contraction` module) is verified without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms, megatheorems, or open-conjecture hypotheses.
- **Mathematical coverage**: Formalizes every mathematical conjecture, example, periodicity computation, conserved invariant, a priori discriminant bound, and global/local stability criterion in the compiled preprint `main.tex`:
  - Preface logistic map ($0 \le \lambda \le 4$) invariance on $[0, 1]$ with sharpness at $\lambda > 4$, and positivity of degree-$1$ positive linear-fractional recurrences (with numerator non-degeneracy).
  - Full rigorous proofs of **Amleh–Ladas Conjectures 1, 2, 3, and (repaired) 4**, together with the quadratic Lyapunov function $v$, simplified functionals $v_{xy}, v_{yz}, F_{xy}, F_{yz}$, and asymptotic decay along trajectories for Conjecture 1.
  - Rigorous uniqueness, high-precision algebraic-root enclosures, $L^\infty$ contraction, and global convergence for **Random Eq. (1)** (turning the paper's numerical *Random Conjecture* into a formal proof), **Random Eq. (2)**, and the planar rational transformation `RRT(x, 2, 1, 30)` — plus local Schur–Jury stability, the Hogan–Zeilberger $r$-step norm-squared rational contraction criterion (instantiated at $r = 1$, $\alpha = 101/100$ on `RRT(x, 2, 1, 30)`), and the multiple-equilibrium obstruction to global stability.
  - Exact rational orbit formulas and global periodicity ($5$-periodicity of the second-order Lyness equation, $8$-periodicity of the third-order Lyness equation), a verified $\mathbb{Z}/65537\mathbb{Z}$ modular certificate showing the fourth-order Lyness orbit from $(1, 1, 1, 1)$ avoids $1$ for $4 \le n \le 1004$, conserved polynomial-over-product invariants for generalized Lyness equations of arbitrary order $k + 1$ (and $1 \le m \le 8$), sharp invariant boundedness, and explicit discriminant a priori lower/upper bounds for the second-order generalized Lyness equation.
- **Exploratory software vs. theorems**: The preprint also serves as a tutorial for the Maple packages `DRDS.txt` and `AmalGerry.txt` (numerical `NLPSolve` / `evalf` runs and external links to `oDRDS1.txt`–`oDRDS6.txt`), which are software illustrations rather than formal mathematical claims.
- **Errata**: Four minor statement discrepancies and formalization notes (with formal counterexamples and sharp repairs) are documented in [Formalization Notes](#formalization-notes) and proved in `Papers.arxiv_2306_11929.Errata`.

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Umbrella export | Entire paper | `Papers.arxiv_2306_11929` | Re-exports all seven modules in `namespace Papers.arxiv_2306_11929` |
| Shared recurrences, templates & periodic bridge | Lines 57–70, 145–197, 239–281, 319–362, 565–636 | `Papers.arxiv_2306_11929.Defs` | `logisticDelayStep`, `logisticDelayOrbit_mem_Icc`, `posLinearFractional_orbit_pos`, `amlehLadas1Step`–`4Step`, `conj2Period4Template`, `conj3Period5Template`, `conj4Period6Template`, `conj4MisprintedTemplate`, `lyness2Step`–`4Step`, `genLyness2Step`, `genLynessStep`, `randomEq1Step`, `randomEq2Step`, `planarRRTMap`, `periodicSeqOfFin` |
| Amleh–Ladas Conjecture 1 & Lyapunov analysis | Lines 84–92, 239–247, 511–560 | `Papers.arxiv_2306_11929.AmlehLadas1` | `conj1LyapunovV`, `conj1LyapunovV_eq_zero_iff`, `sInf_sq_dist_line_eq_two_thirds_conj1LyapunovV`, `conj1LyapunovV_oneStep_not_nonneg`, `conj1Vxy`, `conj1Vyz`, `conj1Fxy_vec`, `conj1Fxy_nonneg`, `conj1Fyz_nonneg`, `amlehLadas_conjecture1`, `amlehLadas_conjecture1_of_isDelaySolution`, `conj1LyapunovV_amlehLadas1Map_tendsto_zero` |
| Amleh–Ladas Conjectures 2 and 3 | Lines 249–269 | `Papers.arxiv_2306_11929.AmlehLadas23` | `conj2Period4Template_isDelaySolution`, `conj2Invariant`, `conj2_diff_eight_sub_four`, `amlehLadas_conjecture2`, `conj3Period5Template_isDelaySolution`, `conj3Invariant`, `conj3_diff_ten_sub_five`, `amlehLadas_conjecture3` |
| Amleh–Ladas Conjecture 4 (repaired) | Lines 273–281 | `Papers.arxiv_2306_11929.AmlehLadas4` | `isDelaySolution_periodicSeqOfFin_conj4Period6Template`, `conj4AltInv`, `delayOrbit_amlehLadas4Step_six_step_sub`, `delayOrbit_amlehLadas4Step_bdd`, `amlehLadas_conjecture4_repaired` |
| Random Eqs. (1)–(2), `RRT(x, 2, 1, 30)` & Proof Strategy | Lines 141–230, 314–476 | `Papers.arxiv_2306_11929.RandomExamples` | `eq1FixedPt_bounds`, `randomEq1_global_convergence`, `eq2FixedPt_bounds`, `randomEq2_global_convergence`, `existsUnique_rrtPosFixedPt`, `planarJacobianMatrix_planarRRTMap_isSchurStable`, `planarRRTMap_locallyAsymptoticallyStable`, `planarRRTMap_globallyAsymptoticallyStable`, `isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_rational`, `planarRRTEucMap_globallyAsymptoticallyStable`, `not_isDiscreteGloballyAsymptoticallyStableIn_of_two_locallyStable_fixedPts` |
| Periodic difference equations, invariants & discriminant bounds | Lines 563–659 | `Papers.arxiv_2306_11929.PeriodicAndInvariants` | `lyness2_orbit_formula`, `lyness2_periodic`, `lyness3_orbit_formula`, `lyness3_periodic`, `lyness4_unit_not_one`, `genLyness2Invariant_conserved`, `genLynessInvariant_conserved`, `genLyness_orbit_bounded`, `genLyness_order_le_eight_orbit_bounded`, `genLyness2_discriminant_ineq`, `genLyness2_apriori_bounds` |
| Source discrepancies & repairs | Lines 69, 279, 528–529, 642–648 | `Papers.arxiv_2306_11929.Errata` | `amlehLadas4_misprinted_not_cycle`, `not_amlehLadas4_misprinted_universal_shift`, `not_forall_bounded_of_nonneg_mvPolynomial_div_prod_invariant`, `genLyness2Step_orbit_bounded`, `conj1LyapunovV_eq_three_halves_sq_dist_line`, `not_forall_conj1LyapunovV_eq_sq_dist_line`, `not_forall_posLinearFractional_orbit_pos_without_num_pos` |

## Formalization Notes

Source: George Spahn and Doron Zeilberger, *Experimenting with Discrete Dynamical Systems*, `arXiv:2306.11929` (manuscript dated June 21, 2023; `main.tex`).

All items below are verified in `Papers.arxiv_2306_11929.Errata` (`Papers/arxiv_2306_11929/Errata.lean`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with sharp repaired statements and concrete non-vacuity witnesses.

1. **Period-six cycle template in Amleh–Ladas Conjecture 4 (`main.tex:273–281`, line 279)**
   - *Statement discrepancy*: The displayed period-six limiting template prints $(\phi, \psi, \phi/\psi, 1/\phi, 1/\psi, \phi/\psi)$, repeating $\phi/\psi$ in the third entry in place of $\psi/\phi$.
   - *Formal counterexample*: `Papers.arxiv_2306_11929.amlehLadas4_misprinted_not_cycle` shows that the literal template (`conj4MisprintedTemplate`) is not a delay solution whenever $\phi \ne \psi$, `Papers.arxiv_2306_11929.not_amlehLadas4_misprinted_universal` refutes asymptotic convergence to it from $(2, 1, 1/2)$ (via `not_amlehLadas4_misprinted_conjecture`), and `Papers.arxiv_2306_11929.not_amlehLadas4_misprinted_universal_shift` refutes asymptotic convergence even modulo cyclic phase shifts using the positive initial condition $(2, 3, 3/2)$.
   - *Repair*: Replacing coordinate $2$ by $\psi/\phi$ (`conj4Period6Template`) yields a genuine period-six solution (`Papers.arxiv_2306_11929.isDelaySolution_periodicSeqOfFin_conj4Period6Template`) to which every positive orbit converges (`Papers.arxiv_2306_11929.amlehLadas_conjecture4_repaired`).

2. **Boundedness from positive-coefficient rational invariants (`main.tex:642–648`)**
   - *Statement discrepancy*: The text states that any conserved invariant of the form $P(x_n, \dots, x_{n-k+1}) / (x_n \cdots x_{n-k+1}) = C$ with positive polynomial coefficients immediately implies that every positive solution sequence is bounded.
   - *Formal counterexample*: `Papers.arxiv_2306_11929.not_bounded_of_nonneg_mvPolynomial_div_prod_invariant` and `Papers.arxiv_2306_11929.not_forall_bounded_of_nonneg_mvPolynomial_div_prod_invariant` (using `Dynamics.unbounded_invSq_witness`) exhibit $P(X_0, X_1) = 1 + X_0^2 X_1^2$ (nonnegative coefficients, strictly positive on its support and at $0$) conserved along the positive recurrence $x_{n+1} = 1 / (x_n^2 x_{n-1})$ from $(2, 1)$, whose odd-index subsequence grows as $4^m \to \infty$.
   - *Repair*: Uniform positive lower and upper bounds hold once $P(0) > 0$ and each coordinate $i$ has a dominating monomial $X_i^{d_i} \prod_{j \ne i} X_j$ ($d_i \ge 2$) with strictly positive coefficient (`Dynamics.bounded_of_mvPolynomial_div_prod_invariant`), which holds for all generalized Lyness equations (`Papers.arxiv_2306_11929.genLyness_orbit_bounded`, `Papers.arxiv_2306_11929.genLyness2Step_orbit_bounded`, and non-vacuity witness `Papers.arxiv_2306_11929.bounded_of_mvPolynomial_div_prod_invariant_nonvacuous`).

3. **Euclidean distance factor for the Conjecture 1 Lyapunov function (`main.tex:528–529`)**
   - *Statement discrepancy*: The quadratic form $v(x, y, z) = 1 + x^2 + y^2 + z^2 - x - 2y - z + xy - xz + yz$ (`conj1LyapunovV`) is described as the square of the Euclidean distance from $(x, y, z)$ to the period-two line $\{(t, 1 - t, t) \mid t \in \mathbb{R}\}$.
   - *Formal check and scaling repair*: `Papers.arxiv_2306_11929.conj1LyapunovV_eq_three_halves_sq_dist_line` proves $v(x, y, z) = \frac{3}{2} \mathrm{dist}\bigl((x, y, z), L\bigr)^2$ identically on $\mathbb{R}^3$, while `Papers.arxiv_2306_11929.conj1LyapunovV_at_ones_ne_lineDistSq` and `Papers.arxiv_2306_11929.not_forall_conj1LyapunovV_eq_sq_dist_line` show $v(1, 1, 1) = 1 \ne 2/3$. Since the zero locus is unchanged, all Lyapunov convergence arguments remain valid.

4. **Numerator non-degeneracy guard for positive linear-fractional recurrences (`main.tex:67–70`)**
   - *Formalization note*: The Preface assumes nonnegative coefficients $a_i, b_i \ge 0$ with at least one strictly positive denominator coefficient (`0 < b₀ ∨ ∃ i, 0 < b i`) and positive initial conditions, stating that the action takes place in $(0, \infty)$. When all numerator coefficients vanish ($a_0 = \dots = a_k = 0$), the first iterate hits $0 \notin (0, \infty)$ (`Papers.arxiv_2306_11929.zero_num_posLinearFractional_orbit_zero`, `Papers.arxiv_2306_11929.not_forall_posLinearFractional_orbit_pos_without_num_pos`).
   - *Repair*: Adding numerator non-degeneracy (`0 < a₀ ∨ ∃ i, 0 < a i`) preserves $(0, \infty)$ for all $n \in \mathbb{N}$ (`Papers.arxiv_2306_11929.posLinearFractional_orbit_pos` and witness `Papers.arxiv_2306_11929.posLinearFractional_orbit_pos_witness`).
