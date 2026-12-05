# Off-Policy Evaluation Beyond Overlap: Partial Identification Through Smoothness (`arXiv:2305.11812v1`)

Lean 4 formalization of the mathematical definitions, assumptions, lemmas, theorems, counterexamples
to literal source discrepancies, and sharp repaired results in:

> Samir Khan, Martin Saveski, and Johan Ugander, *"Off-policy evaluation beyond overlap: partial
> identification through smoothness"*, `arXiv:2305.11812v1` (2023).

All declarations live in `namespace Papers.«arxiv-2305.11812»` and are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Scope & Mathematical Summary

- **Model & Identifiability Split (Section 2 & Section 3)**: Multi-action contextual off-policy
  evaluation on general Borel pseudometric covariate spaces $(\mathcal{X}, d)$, exact action-sum
  reduction to binary actions, decomposition $\psi(P) = \psi_1(P) + \psi_2(P)$ into overlap and
  no-overlap contributions, unbiasedness and Kolmogorov weak-law consistency of the IPW estimator
  $\hat{\psi}_1$, invariance of the observed-data law $(X, A, AY)$ under `IsConsistentWith`, and
  asymptotic coverage of plug-in partial identification intervals (Theorem 1).
- **Manski, Lipschitz, Bounded-Lipschitz & Monotonicity Partial Identification (Sections 3.1–3.4,
  Section 6, Appendices A.1–A.2, B, D, E)**:
  - Exact population bounds, sample estimators, and interval consistency for the bounded-outcome
    Manski class $\mathcal{P}_{\ell, u}^{\mathrm{bdd}}$.
  - Closed-form optimal solutions via the metric triangle-inequality no-interaction property for
    both unbounded and bounded finite-sample Lipschitz linear programs (Theorems 2(a) and 5(a)),
    closed-form solutions for the Section 3.3 monotonicity LP via preorder transitivity, empirical
    overlap slope lower bound on $L$ (Section 6), full-overlap collapse to zero width (Appendix C),
    and exact equivalence to the empirical infimum in Ben-Michael et al. (Appendix E).
  - Sharp population McShane-Whitney partial identification bounds (Theorems 2(b) and 5(b)) and
    convergence in probability $\hat{\psi}_2^\mp \xrightarrow{\mathbb{P}} \psi_2^\mp$ (Theorems 2(c)
    and 5(c), together with Lemmas 1–3) proved on arbitrary Borel pseudometric covariate spaces
    without assuming compactness or attainment of the overlap supremum.
  - Exact and $c$-approximate nearest-neighbor conservative estimators and asymptotic interval
    coverage (Appendix B), plus the three-point counterexample in $\mathbb{R}^2$ refuting the
    no-interaction property under combined Lipschitz smoothness and componentwise monotonicity
    (Appendix D; note `contents/lip_mono.tex:17` calls the relation "dictionary order" in prose
    while explicitly defining the componentwise order $x_1 \le x_2 \land y_1 \le y_2$, which is
    formalized as `compOrder`).
- **Finite-Sample MSE Upper Bounds & Le Cam Minimax Lower Bounds (Section 4, Appendices A.3–A.5)**:
  - Counterexamples and sharp repairs for nearest-overlap-neighbor expected squared distance
    (Lemma 4) and finite-sample MSE decomposition (Theorem 3) in $\mathbb{R}^d$ for all $d \ge 1$.
  - Counterexamples to the inverted $(4L)^{-2d/(d+2)}$ exponent in literal Theorem 4 and sharp
    repaired Le Cam two-point minimax lower bound of order $n^{-2/(d+2)} L^{2d/(d+2)}$ over
    Gaussian-shift Lipschitz off-policy evaluation models on $[-1, 1]^d$ via exact observed-data KL
    divergence chain-rule Identities and Pinsker's inequality.
- **Empirical Section Note**: Numerical experiments and plots on the UCI Yeast and Yahoo! Front
  Page Today datasets in Section 5 and Appendix C (`contents/experiments.tex`,
  `contents/app_sims.tex`) are empirical evaluations; the analytical properties highlighted there
  (full-overlap collapse to zero interval width and overlap slope lower bounds on $L$) are
  formalized in `ConsistencyLemmas.lean`.

---

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2305.11812.lean` | Root umbrella re-exporting all 12 submodules |
| `Papers/arxiv-2305.11812/Model.lean` | Multi-action & binary OPE model, $\psi = \psi_1 + \psi_2$, IPW unbiasedness, `obsLaw`, `IsConsistentWith`, families, Assumptions 1–3, overlap conditional-mean uniqueness |
| `Papers/arxiv-2305.11812/IntervalAndManski.lean` | Theorem 1 (`interval_consistency`), IPW WLLN (`ipwSeqEstimator_tendstoInMeasure`), Manski population bounds & interval consistency, $\mathrm{Unif}([0, 1])$ witness |
| `Papers/arxiv-2305.11812/LipschitzLP.lean` | Theorems 2(a,b) and 5(a,b), McShane-Whitney extensions, Appendix B nearest-neighbor estimators & omitted-$L$ counterexample, Appendix D `lipMono_noInteraction_fails`, Appendix E Ben-Michael identity |
| `Papers/arxiv-2305.11812/ConsistencyLemmas.lean` | Section 3.3 monotonicity LP closed form, Lemmas 1–3, literal Assumption 3 counterexample (`lemma3_literal_counterexample`), countable dense overlap net |
| `Papers/arxiv-2305.11812/Consistency.lean` | Theorems 2(c) and 5(c) consistency in probability, `lip_interval_consistency`, `lipBounded_interval_consistency`, `nnCons_interval_consistency`, data-dependent `ipwShiftEst` instantiation |
| `Papers/arxiv-2305.11812/RatesUpperDefs.lean` | Euclidean ball volume `unitBallVol`, `nnOverlapDistSq`, `OverlapConeLowerBound`, half-cube cone verification |
| `Papers/arxiv-2305.11812/RatesUpperLemma4.lean` | Literal Lemma 4 counterexamples (`lemma4_literal_counterexample_*`) and repaired Lemma 4 (`expected_nnOverlapDistSq_le`) |
| `Papers/arxiv-2305.11812/RatesUpperLemmas.lean` | Cone-regularity $\psi_2^-$, joint measurability of `lpPointwiseLower`, leave-one-out coordinate MSE bound |
| `Papers/arxiv-2305.11812/RatesUpper.lean` | Literal Theorem 3 constant counterexample (`theorem3_literal_counterexample_factors`), repaired Theorem 3 (`mse_decomp_repaired`, `mse_decomp_repaired_half_n`), and non-vacuity witness |
| `Papers/arxiv-2305.11812/RatesLowerCube.lean` | Cube measures `unifCubeLaw`, corner cone geometry, `cornerMass`, McShane envelope bounds |
| `Papers/arxiv-2305.11812/RatesLowerKL.lean` | `gaussianShiftLaw`, observed-data KL chain rule `klDiv_obsLaw_gaussianShiftLaw`, corner `bumpFn` separation and KL bounds |
| `Papers/arxiv-2305.11812/RatesLower.lean` | Literal Theorem 4 counterexamples (`theorem4_literal_counterexample`, `lecam_proof_ineq_false`, `lecam_literal_bump_not_lipschitz`) and repaired Theorem 4 (`minimax_lower_bound_repaired`) |

---

## Key Theorem Correspondence

| Source Result | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Eq. `(2)`–`(3)` (`contents/model.tex:14-24`) | `multiActionValue_eq_integral_sum`, `multiActionValue_eq_sum_binary` | Multi-action to binary reduction |
| Eq. `(4)`–`(5)` (`contents/estimator.tex:14-24`) | `psi_eq_psi1_add_psi2`, `integral_ipwScore_obsLaw_eq_psi1`, `ipwSeqEstimator_tendstoInMeasure` | Overlap split & IPW consistency |
| Theorem 1 (`contents/estimator.tex:48-55`) | `interval_consistency`, `interval_consistency_measure` | Asymptotic interval validity |
| Section 3.1 Manski (`contents/estimator.tex:66-77`) | `psi2Inf_boundedFamily_eq`, `psi2Sup_boundedFamily_eq`, `manski_interval_consistency` | Exact bounds & consistency |
| Theorem 2(a) (`contents/estimator.tex:172-175`) | `lpPointwiseLower_isFeasible`, `sInf_lpObj_eq_psi2HatLip`, `sSup_lpObj_eq_psi2HatLipUpper` | Closed-form LP optimum |
| Theorem 2(b) (`contents/estimator.tex:176-179`) | `psi2Inf_lipschitzFamily_eq`, `psi2Sup_lipschitzFamily_eq` | Population McShane bounds |
| Theorem 2(c) (`contents/estimator.tex:180`) | `psi2SeqLip_tendstoInMeasure`, `psi2SeqLipUpper_tendstoInMeasure`, `lip_interval_consistency` | Under `SatisfiesOverlapDensity` (`README.md` (`## Formalization Notes`) §1) |
| Section 3.3 (`contents/estimator.tex:242-255`) | `sInf_lpObj_eq_psi2HatMono`, `sInf_lpObj_eq_psi2HatMonoBounded` | Monotonicity LP closed form |
| Theorem 3 / Eq. (16) (`contents/rates.tex:12-22`) | `theorem3_literal_counterexample_factors`, `mse_decomp_repaired`, `mse_decomp_repaired_half_n` | Counterexample + repaired MSE bound (`README.md` (`## Formalization Notes`) §2) |
| Theorem 4 (`contents/rates.tex:34-40`) | `theorem4_literal_counterexample`, `minimax_lower_bound_repaired`, `minimax_lower_bound_repaired_const` | Counterexamples + repaired minimax rate (`README.md` (`## Formalization Notes`) §3) |
| Theorem 5(a,b,c) (`contents/proofs.tex:35-51`) | `sInf_lpObj_eq_psi2HatLipBounded`, `psi2Inf_lipBoundedFamily_eq`, `psi2SeqLipBounded_tendstoInMeasure`, `lipBounded_interval_consistency` | Combined Lipschitz + bounded class |
| Lemmas 1–2 (`contents/proofs.tex:179-209`) | `abs_lpPointwiseLower_sub_le_sSup`, `abs_lpPointwiseLower_sub_mcShaneLower_le_two_mul_dist` | Envelope stability & discretization |
| Lemma 3 (`contents/proofs.tex:222-229`) | `lemma3_literal_counterexample`, `overlap_ball_miss_prob_tendsto_zero`, `nnIndex_overlap_dist_prob_tendsto_zero` | Counterexample + repaired convergence (`README.md` (`## Formalization Notes`) §1) |
| Lemma 4 (`contents/proofs.tex:443-446`) | `lemma4_literal_counterexample_unitSquare`, `expected_nnOverlapDistSq_le` | Counterexamples + repaired bound (`README.md` (`## Formalization Notes`) §2) |
| Appendix B (`contents/nn.tex:10-25`) | `nnLitEst_not_conservative`, `nnConsEst_le_psi2HatLip`, `nnApproxConsEst_le_psi2HatLip`, `nnCons_interval_consistency` | Counterexample + repaired conservative NN (`README.md` (`## Formalization Notes`) §4) |
| Appendix D (`contents/lip_mono.tex:15-28`) | `lipMono_noInteraction_fails` | Smoothness + monotonicity interaction counterexample |
| Appendix E (`contents/compare.tex:22-26`) | `benMichael_empirical_iInf_eq_psi2HatLip` | Exact empirical Lipschitz infimum |

See `README.md` (`## Formalization Notes`) for full details on all four source discrepancies, counterexamples, and repairs.

---

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source of
Samir Khan, Martin Saveski, and Johan Ugander, *"Off-policy evaluation beyond overlap: partial
identification through smoothness"* (`arXiv:2305.11812v1`), together with the corresponding
counterexample theorems and sharp repaired theorems proved in `namespace Papers.«arxiv-2305.11812»`
under standard Lean axioms. All items below are repairable discrepancies whose repaired statements
and downstream results are proved in the package.

---

### 1. Missing Overlap Restriction in Assumption 3(b) and Lemma 3

- **Source location**: Assumption 3(b) (`contents/estimator.tex:160-163`) and Lemma 3
  (`contents/proofs.tex:222-245`).
- **Literal statement**: Assumption 3(b) requires that for every $x$ with $\pi_b(x) > 0$ and every
  $\epsilon > 0$, either $P_{0,X}(\{x\}) > 0$ or there exists $\delta > 0$ such that
  $\mathbb{P}(d(X_i, x) \le \epsilon) > \delta$. Lemma 3 then claims that for
  $j^* = \arg\min_{j:\pi_b(X_j)>0} d(X_j, x)$, $\mathbb{P}(d(x, X_{j^*}) > \epsilon) \to 0$ as
  $n \to \infty$, rewriting $\{d(x, X_{j^*}) > \epsilon\}$ at `contents/proofs.tex:241` as
  $\{d(x, X_i) > \epsilon \text{ for } 1 \le i \le n\}$.
- **Discrepancy**: Because $j^*$ minimizes distance only over observations in the overlap region
  $\{j : \pi_b(X_j) > 0\}$, positive marginal probability $\mathbb{P}(d(X_i, x) \le \epsilon) > 0$
  does not imply positive probability of observing an *overlap* point near $x$: all mass of
  $B(x, \epsilon)$ except a $P_{0,X}$-null point $\{x\}$ may lie in the no-overlap region
  $\{\pi_b = 0\}$.
- **Lean counterexample**: `Papers.«arxiv-2305.11812».lemma3_literal_counterexample`
  (`Papers/arxiv-2305.11812/ConsistencyLemmas.lean`) constructs $P_{0,X} = \mathrm{Unif}([0, 1])$
  and $\pi_b(x) = \frac{1}{2}\mathbf{1}_{\{0\} \cup [3/4, 1]}(x)$, verifying
  `SatisfiesDensityAssumpLiteral` while showing that at $x = 0$ ($\pi_b(0) = 1/2 > 0$) and
  $\epsilon = 1/2$, no overlap observation ever falls within distance $1/2$ of $0$, so the
  nearest-overlap failure probability stays bounded below by $1/4$ for all $n \ge 1$.
- **Sharp repair**: `Papers.«arxiv-2305.11812».SatisfiesOverlapDensity`
  (`Papers/arxiv-2305.11812/Model.lean`) requires
  $\mathbb{P}(d(X_i, x) \le \epsilon \land \pi_b(X_i) > 0) > \delta$ in branch (b). Under this
  condition, Lemma 3 (`Papers.«arxiv-2305.11812».overlap_ball_miss_prob_tendsto_zero`,
  `Papers.«arxiv-2305.11812».nnIndex_overlap_dist_prob_tendsto_zero`) and Theorems 2(b,c) and
  5(b,c) (`Papers.«arxiv-2305.11812».psi2Inf_lipschitzFamily_eq`,
  `Papers.«arxiv-2305.11812».psi2SeqLip_tendstoInMeasure`,
  `Papers.«arxiv-2305.11812».psi2Inf_lipBoundedFamily_eq`,
  `Papers.«arxiv-2305.11812».psi2SeqLipBounded_tendstoInMeasure`) hold in full generality.

---

### 2. Boundary Cone Regularity, Overlap Restriction, and Quadratic-Split Constants in Lemma 4 and Theorem 3

- **Source location**: Theorem 3 (containing Eq. (16), `contents/rates.tex:12-22`), Proof of
  Theorem 3 (`contents/proofs.tex:337-363`), and Lemma 4 (`contents/proofs.tex:443-472`).
- **Literal statements**:
  1. Lemma 4 states that if $X_i$ has density lower bounded by $b$, then for $x^*$ and
     $j^* = \arg\min_{j:\pi_b(X_j)>0} d(X_j, x^*)$,
     $\mathbb{E}[d(x^*, X_{j^*})^2] \le 2 (c_d b n)^{-2/d}$, bounding
     $\mathbb{P}(d(x^*, X_j) \ge \sqrt{t}) \le (1 - c_d t^{d/2} b)_+$ at `contents/proofs.tex:453`
     as if every ball $B(x^*, \sqrt{t})$ of volume $\le 1/b$ were contained inside the overlap
     support.
  2. Theorem 3 states
     $\mathbb{E}[(\hat{\psi}_2^- - \psi_2^-)^2] \le 2\mathbb{E}[\|(\hat{\mu} - \mu)\mathbf{1}_{\pi_b > 0}\|_\infty^2] + 4 L^2 (c_d b n)^{-2/d} + \sigma^2 / n$.
     In `contents/proofs.tex:345,358-359`, the outer $(A + B)^2 \le 2 A^2 + 2 B^2$ factor of $2$ is
     not carried onto either term, and Lemma 2's bound $(2 L d(x^*, X_{j^*}))^2 = 4 L^2 d^2$ is
     substituted as $L^2 d^2$ at line 358.
- **Lean counterexamples**:
  - `Papers.«arxiv-2305.11812».lemma4_literal_counterexample_unitSquare`
    (`Papers/arxiv-2305.11812/RatesUpperLemma4.lean`): for $X_0 \sim \mathrm{Unif}([0, 1]^2)$
    ($d = 2, n = 1, b = 1$), full overlap $\pi_b \equiv 1$, and corner $x^* = 0$,
    $\mathbb{E}[\|X_0\|^2] = 2/3 > 2/\pi = 2(c_2 \cdot 1 \cdot 1)^{-2/2}$ because only one
    quadrant of $B(0, r)$ intersects $[0, 1]^2$.
  - `Papers.«arxiv-2305.11812».lemma4_literal_counterexample_1d`
    (`Papers/arxiv-2305.11812/RatesUpperLemma4.lean`): one-dimensional corner counterexample on
    $\mathrm{Unif}([0, 1])$ at $x^* = 0$ for $n = 2$.
  - `Papers.«arxiv-2305.11812».lemma4_literal_counterexample_noOverlap`
    (`Papers/arxiv-2305.11812/RatesUpperLemma4.lean`): shows failure for every $n \ge 2$ when
    $\pi_b$ has non-trivial no-overlap region inside $[0, 1]$.
  - `Papers.«arxiv-2305.11812».theorem3_literal_counterexample_factors`
    (`Papers/arxiv-2305.11812/RatesUpper.lean`): for $d = 1, n = 4, L = 0$,
    $X_i \sim \mathrm{Unif}([0, 1])$, and $\pi_b = \mathbf{1}_{[0, 1/2]}$, the exact MSE is
    $581/8192$ whereas the literal `(2, 4, 1)` upper bound is $9/128 = 576/8192 < 581/8192$.
- **Sharp repairs**:
  - `Papers.«arxiv-2305.11812».expected_nnOverlapDistSq_le`
    (`Papers/arxiv-2305.11812/RatesUpperLemma4.lean`) proves
    $\mathbb{E}[d_{\mathrm{nn}}^2] \le 2 (\alpha c_d b n)^{-2/d} + D^2 (1 - \alpha c_d b r_0^d)^n$
    for all $d \ge 1, n \ge 1$ under `OverlapConeLowerBound` (satisfied on $[0, 1]^d$ with
    half-cube overlap by `unifCube_overlapConeLowerBound`) and support diameter $D$.
  - `Papers.«arxiv-2305.11812».mse_decomp_repaired` and
    `Papers.«arxiv-2305.11812».mse_decomp_repaired_half_n`
    (`Papers/arxiv-2305.11812/RatesUpper.lean`) establish the finite-sample MSE bound with
    sound constants `(4, 32, 2)` (via a leave-one-out coordinate decomposition so $X_i$ and the
    remaining $n - 1$ sample points are independent) plus the exponentially small empty-overlap
    tail term, preserving the paper's $O((\log n / n)^{2/(d+2)})$ minimax rate.

---

### 3. Inverted Lipschitz Exponent, Threshold, and Shell Construction in Theorem 4

- **Source location**: Theorem 4 (`contents/rates.tex:34-40`) and Proof of Theorem 4
  (`contents/proofs.tex:368-436`).
- **Literal statements**: Theorem 4 claims that on $[-1, 1]^d$ with overlap $[-1/2, 1/2]^d$ and
  $n \ge 2^{1-d} L^2$,
  $\inf_{\hat{\psi}_2^-} \sup_{P \in \mathcal{P}_L^{\mathrm{Lip}}} \mathbb{E}_P[(\hat{\psi}_2^- - \psi_2^-)^2] \ge \frac{1}{16}\mathbb{E}[\pi_e(X_i)\mathbf{1}\{\pi_b(X_i)=0\}]^2 (2n)^{-2/(d+2)} (4L)^{-2d/(d+2)}$.
  In the proof:
  1. `contents/proofs.tex:378` places a bump of height $\epsilon$ across a shell of width
     $L\epsilon$ (slope $1/L$ instead of $L$, violating $L$-Lipschitzness whenever $0 < L < 1$);
  2. `contents/proofs.tex:426` asserts $(1 + x)^d - (1 - x)^d \le (1 + x)^d \le (2x)^d$ for
     $0 < x < 1$ (whereas $2x < 1 + x$ on $(0, 1)$);
  3. Solving the inverted KL bound $\frac{n}{2}(4L)^d \epsilon^{d+2} \le 1/4$ produces the negative
     power $(4L)^{-2d/(d+2)}$, which diverges to $+\infty$ as $L \to 0^+$ even though for $L = 0$
     constant-mean functions have bounded MSE.
- **Lean counterexamples** (`Papers/arxiv-2305.11812/RatesLower.lean`):
  - `Papers.«arxiv-2305.11812».lecam_proof_ineq_false`: refutes $(1 + x)^d \le (2x)^d$ for all
    $d \ge 1, x \in (0, 1)$ and refutes $(1 + x)^d - (1 - x)^d \le (2x)^d$ at $d = 2, x = 1/4$.
  - `Papers.«arxiv-2305.11812».lecam_literal_bump_not_lipschitz`: shows the literal shell bump of
    height $\epsilon$ over width $L\epsilon$ is not $L$-Lipschitz for $L = 1/2, \epsilon = 1/4$.
  - `Papers.«arxiv-2305.11812».theorem4_literal_counterexample`: exhibits an explicit estimator
    whose worst-case MSE over the Gaussian-shift Lipschitz model on $[-1, 1]$ is strictly smaller
    than the literal $(4L)^{-2d/(d+2)}$ lower bound at $n = 1, L = 1/16$ (satisfying
    $n \ge 2^{1-1} L^2$).
  - `Papers.«arxiv-2305.11812».theorem4_literal_threshold_inverted`: shows the literal expression
    exceeds any real bound $M$ as $L \to 0^+$ while $n \ge 2^{1-d} L^2$ remains satisfied.
- **Sharp repair**: Using a genuine $L$-Lipschitz bump `bumpFn` of height $\epsilon$ and support
  radius $\epsilon / L$ centered at the corner $(1/2, \dots, 1/2)$ of $[-1/2, 1/2]^d$, exact
  observed-data Gaussian KL chain-rule evaluation (`klDiv_obsLaw_bumpFn_le`), and Pinsker's
  inequality, `Papers.«arxiv-2305.11812».minimax_lower_bound_repaired` (together with
  `minimax_lower_bound_repaired_zeroAtOrigin` and `minimax_lower_bound_repaired_const` in
  `Papers/arxiv-2305.11812/RatesLower.lean`) proves the minimax lower bound of order
  $n^{-2/(d+2)} L^{2d/(d+2)}$, confirming minimax optimality in $n$ up to logarithmic factors and
  displaying the physically sound $L^{2d/(d+2)} \to 0$ scaling as $L \to 0^+$.

---

### 4. Missing Lipschitz Constant $L$ in Appendix B Conservative Nearest-Neighbor Display

- **Source location**: Appendix B (`contents/nn.tex:15`).
- **Literal statement**: After recalling $\hat{\psi}_2^-$ with $\hat{\mu}(X_j) - L d(X_i, X_j)$ in
  the opening display of Appendix B, line 15 defines
  $\hat{\psi}_2^{-,\mathrm{cons}} = \frac{1}{n}\sum_{i=1}^n \pi_e(X_i)(\hat{\mu}(X_{\mathrm{nn}(i)}) - d(X_i, X_{\mathrm{nn}(i)}))\mathbf{1}\{\pi_b(X_i)=0\}$
  and asserts $\hat{\psi}_2^- \ge \hat{\psi}_2^{-,\mathrm{cons}}$ (while line 25 notes that
  $\hat{\psi}_2^{-,\mathrm{cons}}$ can be recomputed for any value of $L$ in $O(n)$ operations).
- **Lean counterexample**: `Papers.«arxiv-2305.11812».nnLitEst_not_conservative`
  (`Papers/arxiv-2305.11812/LipschitzLP.lean`) shows on a two-point sample in $\mathbb{R}$ with
  $L = 2$ that the omitted-$L$ expression `nnLitEst` strictly exceeds `psi2HatLip`.
- **Sharp repair**: Restoring $L$ in `Papers.«arxiv-2305.11812».nnConsEst` and
  `Papers.«arxiv-2305.11812».nnApproxConsEst` (`Papers/arxiv-2305.11812/LipschitzLP.lean`),
  theorems `nnConsEst_le_psi2HatLip`, `nnApproxConsEst_le_psi2HatLip`,
  `nnConsEstBounded_le_psi2HatLipBounded`, `nnApproxConsEstBounded_le_psi2HatLipBounded`, and
  `Papers.«arxiv-2305.11812».nnCons_interval_consistency` (`Papers/arxiv-2305.11812/Consistency.lean`)
  establish conservativeness for both exact and $c$-approximate nearest neighbors as well as
  asymptotic interval coverage.

## Source & Attribution

- **Title**: *Off-policy evaluation beyond overlap: partial identification through smoothness*
- **Authors / Creators**: Samir Khan, Martin Saveski, Johan Ugander
- **Copyright**: Copyright © 2023 Samir Khan, Martin Saveski, Johan Ugander
- **Source**: `arXiv:2305.11812v1` — <https://arxiv.org/abs/2305.11812>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided under CC BY 4.0 without warranties of
  any kind (see CC BY 4.0 Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory and `Papers/arxiv-2305.11812.lean` constitute
  an adapted work (AI-generated Lean 4 formalization and companion documentation) derived from the
  `arXiv:2305.11812v1` LaTeX preprint; mathematical definitions, theorem statements, counterexamples
  to literal source discrepancies, and repaired proofs were translated and formalized in Lean 4.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original authors or licensors.
