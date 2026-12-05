# A Polarization Opinion Model Inspired by Bounded Confidence Communications (`arXiv:2312.14599v1`)

Lean 4 formalization of the polarization opinion model of Jacek Cyranka and Piotr B. Mucha (*A
Polarization Opinion Model Inspired by Bounded Confidence Communications*, `arXiv:2312.14599v1`),
formalizing the model definitions, convex-hull and gradient identities, Lyapunov monotonicity
(`L(\bar{z}(t))` convergence), unconditional 1D quadratic convergence and clustering, and the
pooled-sample stochastic convergence theorem, together with formal disproofs of Theorem 1's general
local-maximum and limit-stationarity claims (Section 3) and literal single-step fixed-`S` Theorem 2
(Section 4), all under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`);
general-dimension trajectory convergence and clustering conclusions (Section 3, Theorem 1 and Eq.
(19)) depend strictly on refuted Theorem 1 and are not formalized. See
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *A Polarization Opinion Model Inspired by Bounded Confidence Communications*
- **Author(s)**: Jacek Cyranka, Piotr B. Mucha
- **Copyright**: Copyright © 2023 Jacek Cyranka, Piotr B. Mucha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.14599 (`arXiv:2312.14599v1`); arXiv cs.MA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Detailed rational derivations and formal proofs for all statement discrepancies appear in
[Formalization Notes](#formalization-notes):

- **Refuted result**: Theorem 1 (Section 3, `ieee_new.tex:583-600`) with full-index leader
  selection (Eq. (15), `ieee_new.tex:511-513`, `arXiv:2312.14599v1`) — disproved in
  `Papers.arxiv_2312_14599.erratum_thm1_interior_saddle` under standard Lean axioms
  (`N = 3, D = 1`, `g(w) = \|w\|^2`, `\Delta t = 1/2`, `z_0 = (0, -1, 1)` stays fixed at a
  non-extreme point where `L` is not a local maximum even restricted to `CH(z_0)^3`; see
  [Formalization Notes](#formalization-notes), item 1a).
- **Refuted result**: Theorem 1 (Section 3, `ieee_new.tex:585`, and proof, `ieee_new.tex:620-621`)
  local-maximum claim (`arXiv:2312.14599v1`) — disproved in
  `Papers.arxiv_2312_14599.erratum_thm1_friendVCH_not_local_max` under standard Lean axioms
  (`N = 3, D = 2`, `g(x, y) = x^2` convex, even, nonnegative, `C^\infty`, `\Delta t = 1/2`,
  `z_0 = ((0, 1), (-1, 0), (1, 0))` stays fixed yet fails local maximality even inside
  `CH(z_0)^3`; see [Formalization Notes](#formalization-notes), item 1b).
- **Refuted result**: Theorem 1 (Section 3, `ieee_new.tex:583-600`, and proof,
  `ieee_new.tex:620-635`) limit-stationarity claims (`arXiv:2312.14599v1`) — disproved in
  `Papers.arxiv_2312_14599.erratum_thm1_limit_not_stationary` (`N = 6, D = 2`, `g(w) = \|w\|^2`,
  `\Delta t = 1/2`, convergent trajectory whose limit `V` satisfies `friendVCH g V 1 = 0`,
  `V (friendVCH g V 1) \ne V 1`, and `detStep g (1/2) V \ne V`) and witnessed in 1D by
  `Papers.arxiv_2312_14599.oneD_cluster_witness` (`N = 3, D = 1`,
  `z_0 = (0, -1, 1) \to V = (-1, -1, 1)` with `friendVCH g V 1 = 0 \ne 1`; see
  [Formalization Notes](#formalization-notes), item 1c).
  - **Downstream results not formalized (depend on refuted Theorem 1, Section 3, `ieee_new.tex:583-600`, and Eq. (19), `ieee_new.tex:641-654`)**:
    general-`(D, g)` pointwise trajectory convergence `z_l(t) \to V_k`, extreme-point cluster
    membership `V_p \in \mathrm{extremePoints}(CH(\bar{z}(\infty)))`, finite-time `[Clustering]`
    edge persistence `(k, m) \in E(t^*) \implies (k, m) \in E(t)` and `k, m \in I_p`, and eventual
    block-diagonal persistence of `C(G(t))` (Section 3, Eq. (19), `ieee_new.tex:641-654`).
    Conditional proofs assuming the refuted Theorem 1 local-maximum and `l(k) = k` steps are
    intentionally omitted; all sound general-`(D, g)` parts of Theorem 1 (Lyapunov monotonicity,
    convergence of `L(\bar{z}(t))`, vanishing directional increments
    `\theta[k, t] \cdot (z_{l(k)}(t) - z_k(t)) \to 0`, and `detStep_eq_self_iff_val`) are proved
    unconditionally in `DeterministicDynamics.lean`, and the full convergence, extreme-point
    clustering, and finite-time `[Clustering]` edge-persistence conclusions are proved
    unconditionally for 1D quadratic dynamics (`D = 1, g(w) = \|w\|^2`) by
    `Papers.arxiv_2312_14599.detTrajectory_quadratic_oneD_converges` (`DeterministicOneD.lean`),
    witnessed jointly by `Papers.arxiv_2312_14599.oneD_cluster_witness`.
- **Refuted result**: Theorem 2 (Section 4, `ieee_new.tex:707-708`, `ieee_new.tex:712-716`) literal
  fixed-`S` single-step claim (`arXiv:2312.14599v1`) — disproved in
  `Papers.arxiv_2312_14599.erratum_thm2_single_step_fixed_S` under standard Lean axioms
  (`N = 3, S = 1, D = 1`, `g(w) = \|w\|^2`, `z_0 = (-1, 1, 1/5)`,
  `IsPerturbationStable g z_0 2 (1/10)`, match probability `1/3` on `t \in (0, 1/20)`), whereas
  `Papers.arxiv_2312_14599.tendsto_prob_friendPooled_eq` proves the pooled `p S`-sample repair from
  the paper's proof (Section 4, Eqs. (27)–(28), `ieee_new.tex:760-768`), witnessed jointly by
  `Papers.arxiv_2312_14599.tendsto_prob_friendPooled_eq_nonvacuous` (see
  [Formalization Notes](#formalization-notes), item 2).

## Formalization Notes

All section, theorem, equation, and source-line citations below refer to the compiled preprint
`arXiv:2312.14599v1` (`ieee_new.tex`). Every formalized counterexample, witness, and repaired
theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

1. **Theorem 1: extreme-point leader restriction, local maxima, limit stationarity, and downstream clustering**
   (Section 3, Eq. (15) at `ieee_new.tex:511-513` and Theorem 1 at `ieee_new.tex:583-600`).
   - **(1a) Full-index vs. extreme-point leader selection (Section 3, Eq. (15), `ieee_new.tex:511-513`, and bulleted deterministic dynamics, `ieee_new.tex:568-569`)**:
     Equation (15) (`ieee_new.tex:511-513`) defines `l(k)` over all indices
     `j \in \{1, \dots, N\}` (`friendFull`), whereas the bulleted deterministic dynamics in
     Section 3 (`ieee_new.tex:568-569`) restrict `j` to `VCH(\bar{z}(t))` (`friendVCH`). Under
     `friendFull`, an interior agent with `\theta[k] = 0` can tie with itself (`j = k`) under
     `\mathrm{arg^*max}` and remain stationary at a non-extreme point that is not a local maximum
     of `L`.
     - **Formalized counterexample**: `Papers.arxiv_2312_14599.erratum_thm1_interior_saddle`
       (`Papers/arxiv_2312_14599/DeterministicCounterexamples.lean`) exhibits `N = 3, D = 1`,
       `g(w) = \|w\|^2`, `\Delta t = 1/2`, and `z_0 = (0, -1, 1)` where `friendFull` keeps
       `z(n) = z_0` stationary for all `n`, `z_0(0)` is not an extreme point of `CH(z_0)`, and `L`
       strictly increases under arbitrarily small perturbations inside `CH(z_0)`.
   - **(1b) Convergence of `L(\bar{z}(t))` to a local maximum (Section 3, Theorem 1, `ieee_new.tex:585`, and its proof, `ieee_new.tex:620-621`)**:
     Theorem 1 (`ieee_new.tex:585`; proof at `ieee_new.tex:620-621`) states that `L(\bar{z}(t))`
     tends to a local maximum as `t \to \infty` for any convex even function `g`. Even under
     `friendVCH` with `g \in C^\infty` convex, even, and nonnegative, a stationary trajectory need
     not tend to a local maximum of `L`, even when perturbations are restricted to configurations
     inside `CH(\bar{z}_0)`.
     - **Formalized counterexample**: `Papers.arxiv_2312_14599.erratum_thm1_friendVCH_not_local_max`
       (`Papers/arxiv_2312_14599/DeterministicCounterexamples.lean`) exhibits `N = 3, D = 2`,
       `g(x, y) = x^2`, `\Delta t = 1/2`, and `z_0 = ((0, 1), (-1, 0), (1, 0))` where all three
       agents are extreme points (`vchIndices z_0 = Finset.univ`), `detTrajectory g (1/2) z_0 n = z_0`
       for all `n`, yet arbitrarily small perturbations of agent `0` inside `CH(z_0)` strictly
       increase `L`.
   - **(1c) Limit stationarity `l(k) = k` / `V_{l(k)} = V_k` and downstream general-`(D, g)` clustering (Section 3, Theorem 1, `ieee_new.tex:583-600`, its proof, `ieee_new.tex:620-635`, and Eq. (19), `ieee_new.tex:641-654`)**:
     The proof of Theorem 1 states that trajectories tend to a stationary configuration where
     `l(k) = k` for each `k` (`ieee_new.tex:620`) and deduces from
     `|z_k(t) - z_{l(k)}(t)| \to 0` (`ieee_new.tex:628-630`, together with the local-maximum claim
     at `ieee_new.tex:621`) pointwise trajectory convergence `z_k(t) \to V_k` onto extreme points of
     `CH(\bar{z}(\infty))` (`ieee_new.tex:587-592`, `ieee_new.tex:634-635`), finite-time
     `[Clustering]` edge persistence `(k, m) \in E(t^*) \implies (k, m) \in E(t)` and
     `k, m \in I_p` (`ieee_new.tex:594-600`), and block-diagonal stabilization of `C(G(t))`
     (Section 3, Eq. (19), `ieee_new.tex:641-654`).
     - In 1D quadratic dynamics, multi-agent clusters (`|I_p| \ge 2`) already violate `l(k) = k`
       under `argStarMax` tie-breaking in favor of the smallest index in `VCH(V)`, even though
       `V (friendVCH g V k) = V k` holds in 1D: `Papers.arxiv_2312_14599.oneD_cluster_witness`
       (`Papers/arxiv_2312_14599/DeterministicLimitCounterexamples.lean`) exhibits `N = 3, D = 1`,
       `g(w) = \|w\|^2`, `\Delta t = 1/2`, `z_0 = (0, -1, 1) \to V = (-1, -1, 1)` with `N_\infty = 2`
       clusters, finite-time edge stabilization, and `friendVCH g V 1 = 0 \ne 1`.
     - In dimension `D \ge 2`, even positional limit stationarity `V (friendVCH g V k) = V k` and
       fixed-point equilibrium `detStep g \Delta t V = V` fail on convergent quadratic trajectories
       whenever `\theta[k, V]` is orthogonal to an edge joining `V_k` to an earlier extreme point
       `V_j` (`j < k`): `Papers.arxiv_2312_14599.erratum_thm1_limit_not_stationary`
       (`Papers/arxiv_2312_14599/DeterministicLimitCounterexamples.lean`) exhibits `N = 6, D = 2`,
       `g(w) = \|w\|^2`, `\Delta t = 1/2`, and
       `z_0 = [(0, 0), (0, 1), (1, 2), (0, 0), (0, 1), (99/100, 1985/1000)]` satisfying all
       standing hypotheses (`ConvexOn`, evenness, `ContDiff ℝ ⊤`, `0 \le g`, `0 < \Delta t < 1`).
       Along this trajectory only agent `5` moves (`c_n = (1/100)(1/2)^n \to 0`), converging to
       `V = [(0, 0), (0, 1), (1, 2), (0, 0), (0, 1), (1, 2)]`, yet `\theta[1, V] = (-2/3, 0)`
       selects `friendVCH g V 1 = 0`, giving `V (friendVCH g V 1) = (0, 0) \ne (0, 1) = V 1` and
       `detStep g (1/2) V \ne V`.
     - Because Theorem 1's general-`(D, g)` trajectory convergence, extreme-point cluster
       membership, finite-time `[Clustering]` edge persistence, and block-diagonal communication
       stability (Section 3, `ieee_new.tex:587-600`, Eq. (19) at `ieee_new.tex:641-654`) depend
       strictly on the refuted local-maximum (`ieee_new.tex:585`, `ieee_new.tex:621`) and
       `l(k) = k` (`ieee_new.tex:620`) steps in the proof of Theorem 1, no conditional wrappers
       for those downstream dependents are constructed (see
       [Refuted Key Results](#refuted-key-results)). Sound general-`(D, g)` Lyapunov monotonicity
       and increment convergence are proved unconditionally in `DeterministicDynamics.lean`, and
       unconditional 1D quadratic convergence, clustering, extreme-point membership, and
       finite-time `[Clustering]` edge persistence are proved by
       `Papers.arxiv_2312_14599.detTrajectory_quadratic_oneD_converges` (`DeterministicOneD.lean`),
       inhabited by `oneD_cluster_witness`.

2. **Theorem 2: pooled-sample vs. single-step fixed-`S` convergence**
   (Section 4, Theorem 2 at `ieee_new.tex:707-708`, `ieee_new.tex:712-716`, and Eqs. (27)–(28) at
   `ieee_new.tex:760-768`).
   Theorem 2 (`ieee_new.tex:707-708`, `ieee_new.tex:712-716`) states
   `P(\{l(k)[t] = l_S(k)[t]\}) \to 1` as `\Delta t \to 0` for fixed `N` and `S \le N` on an
   interval `(t_0, t_1)`. For a single time step using a fixed sample size `S`, the distribution of
   `l_S(k)` does not depend on `\Delta t` at `t_0` and stays bounded away from `1` on positive
   times `t \in (0, 1/20)` along `detTrajectory`. Instead, the proof of Theorem 2 in Section 4
   splits an interval `\Delta t_0` into `p = \lfloor \Delta t_0 / \Delta t \rfloor` steps and pools
   the `p` independent subsamples into an estimator `\theta_{pS}` of size `p S` (Eqs. (27)–(28),
   `ieee_new.tex:760-768`), using subadditivity of the support maximum (Eq. (29),
   `ieee_new.tex:771-777`).
   - **Formalized counterexample**: `Papers.arxiv_2312_14599.erratum_thm2_single_step_fixed_S`
     (`Papers/arxiv_2312_14599/StochasticCounterexample.lean`) constructs `N = 3, S = 1 \le N, D = 1`,
     `g(w) = \|w\|^2`, `z_0 = (-1, 1, 1/5)`, `k = 2`, proving `IsPerturbationStable g z_0 2 (1/10)`
     and `l(2)[0] = 1`, yet `l_S(2)[0] = 0 \ne 1` for sample `(1)`, the uniform single-step match
     probability on `detTrajectory` equals `1/3` for all `0 < \Delta t < 1` and `l \Delta t < 1/20`,
     and `P(l_S(2)[\lfloor t/\Delta t\rfloor \Delta t] = l(2)[\lfloor t/\Delta t\rfloor \Delta t])`
     fails to converge to `1` as `\Delta t \to 0^+` for every `t \in (0, 1/20)`.
   - **Formalized theorem & witness**: `Papers.arxiv_2312_14599.tendsto_prob_friendPooled_eq`
     (`Papers/arxiv_2312_14599/StochasticConvergence.lean`) proves
     `P(\forall l,\; l \Delta t \le \Delta t_0 \to l_{pS}(k)[t_0] = l(k)[t_0 + l \Delta t]) \to 1`
     as `\Delta t \to 0^+`, paired with `tendsto_prob_friendPooled_eq_nonvacuous`
     (`StochasticCounterexample.lean`) and `sum_sup_inner_subsample_ge` (`StochasticBounds.lean`).

3. **Minor notation discrepancies in display equations**:
   - Section 3, Eqs. (13)–(14) (`ieee_new.tex:500-501`, `ieee_new.tex:507`) write `z_{k(l)}` for
     `z_{l(k)}`, and Section 4, Eq. (28) (`ieee_new.tex:767`) writes `l = 0, \dots, k` for
     `l = 0, \dots, p`; both follow their mathematical meaning in
     `hasDerivAt_polarization_double_sum` and `tendsto_prob_friendPooled_eq`.
   - Section 3, immediately following Eq. (15) (`ieee_new.tex:516`), calls `\mathrm{arg^*max}` the
     smallest index among "minimizers" instead of maximizers; `argStarMax` selects the smallest
     index among maximizers, matching Eq. (15) (`ieee_new.tex:511-513`).
   - Section 4, Eq. (21) (`ieee_new.tex:682`) writes
     `P(|\theta(z_k) - \theta_S(z_k)| < \epsilon) \sim C(\epsilon)/\sqrt{S}` (complement-inverted
     relative to `1 - C(\sqrt{pS})^{-1}` in Eq. (27), `ieee_new.tex:761`); the formal tail bound
     `prob_norm_thetaPooled_sub_ge_le` proves
     `P(\|\theta_{pS}[k] - \theta[k]\| \ge \varepsilon) \le D^2 B^2 / (p S \varepsilon^2)` via
     Chebyshev's inequality.

## Scope

All formalized definitions, positive theorems, non-vacuity witnesses, and counterexamples are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero custom axioms.

- **Sections 2–4 and Algorithm 1** of the preprint (model definitions, convex-hull reduction, sound
  deterministic Theorem 1 Lyapunov results, unconditional 1D quadratic convergence and clustering,
  stochastic Theorem 2 pooled-sample convergence, and Algorithm 1's epoch operator) are formalized
  in Lean 4, together with formal disproofs of the refuted Theorem 1 and literal single-step
  Theorem 2 claims recorded in [Refuted Key Results](#refuted-key-results) and
  [Formalization Notes](#formalization-notes).
- **Sections 5–7** report empirical GPU/CPU stochastic simulation benchmarks (wall-time tables, MSE
  evaluations, and attractor density plots), PyTorch neural-network encoder-decoder experiments
  (`attention` and `UNet`), and informal concluding remarks, containing no mathematical theorems
  beyond Algorithm 1's epoch operator. Commented-out `Conjecture 1` and `\appendix` text in
  `ieee_new.tex` are uncompiled and excluded.

## Module Map

- [`Papers/arxiv_2312_14599.lean`](Papers/arxiv_2312_14599/): umbrella module importing the nine
  component modules below.
- [`Defs.lean`](Papers/arxiv_2312_14599/Defs.lean): configurations `Config N D`, individual and global polarization
  functionals `agentPolarization` (`L^k`) and `polarization` (`L`), gradient vector `thetaVec`,
  center of mass `centerOfMass`, directed communication graph `commEdge` and matrix `commMatrix`,
  convex hull `configConvexHull` (`CH`) and extreme-point vertices `vchIndices` (`VCH`),
  smallest-index tie-breaking selector `argStarMax`, deterministic/stochastic steps and trajectories
  (`friendFull`, `friendVCH`, `detStep`, `detTrajectory`, `thetaSubsample`, `friendSubsample`,
  `stochStep`, `stochSimLeader`, `stochSimEpoch`).
- [`ConvexHullAndGradient.lean`](Papers/arxiv_2312_14599/ConvexHullAndGradient.lean): odd gradient symmetry
  `gradient_neg_of_even`, continuous-time derivative `hasDerivAt_polarization`, quadratic gradient
  formula `thetaVec_normSq`, Krein–Milman extreme-point reduction `sup_linear_eq_sup_vchIndices`
  and `inner_thetaVec_friendVCH_eq_max`, and convex-hull nesting `configConvexHull_detStep_subset` /
  `configConvexHull_detTrajectory_antitone` / `configConvexHull_stochStep_subset` /
  `configConvexHull_stochSimEpoch_subset`.
- [`DeterministicDynamics.lean`](Papers/arxiv_2312_14599/DeterministicDynamics.lean): first-order convexity bound
  `polarization_subgradient_bound`, one-step lower bound `polarization_detStep_ge`, Lyapunov
  monotonicity `polarization_detStep_mono` and `polarization_detTrajectory_monotone`, trajectory
  boundedness `polarization_detTrajectory_bddAbove`, convergence of `L` and vanishing increments
  `tendsto_polarization_detTrajectory`, and fixed-point characterization `detStep_eq_self_iff_val`.
- [`DeterministicOneD.lean`](Papers/arxiv_2312_14599/DeterministicOneD.lean): quadratic step-increment lower bound
  `polarization_normSq_detStep_sub_ge` and unconditional 1D quadratic convergence, clustering,
  extreme-point limits, finite-time edge stabilization, and block-diagonal communication matrices
  `detTrajectory_quadratic_oneD_converges`.
- [`DeterministicCounterexamples.lean`](Papers/arxiv_2312_14599/DeterministicCounterexamples.lean): Theorem 1a/1b
  counterexamples `erratum_thm1_interior_saddle` and `erratum_thm1_friendVCH_not_local_max`.
- [`DeterministicLimitCounterexamples.lean`](Papers/arxiv_2312_14599/DeterministicLimitCounterexamples.lean): 1D quadratic
  cluster non-vacuity and index-sharpness witness `oneD_cluster_witness`, plus the 2D quadratic
  convergent-limit non-stationarity counterexample `erratum_thm1_limit_not_stationary` (item 1c).
- [`StochasticBounds.lean`](Papers/arxiv_2312_14599/StochasticBounds.lean): trajectory displacement and gradient Lipschitz
  bounds `norm_detTrajectory_sub_le` / `norm_thetaVec_detTrajectory_sub_le`, perturbation stability
  `IsPerturbationStable`, local constancy `friendVCH_locally_constant`, and subsample
  directional-support subadditivity `sum_sup_inner_subsample_ge`.
- [`StochasticConvergence.lean`](Papers/arxiv_2312_14599/StochasticConvergence.lean): pooled estimator `thetaPooled` /
  `friendPooled`, Chebyshev concentration `prob_norm_thetaPooled_sub_ge_le` (Section 4, Eq. (27)),
  and `\Delta t \to 0^+` convergence `tendsto_prob_friendPooled_eq` (Section 4, Eq. (28),
  Theorem 2).
- [`StochasticCounterexample.lean`](Papers/arxiv_2312_14599/StochasticCounterexample.lean): single-step fixed-`S`
  counterexample `erratum_thm2_single_step_fixed_S` and joint infinite-product-measure non-vacuity
  witness `tendsto_prob_friendPooled_eq_nonvacuous`.
