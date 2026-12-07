# Weighted Birkhoff Averages and the Parameterization Method (`arXiv:2306.16597v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
mathematical theory in *Weighted Birkhoff Averages and the Parameterization Method* by David Blessing
and J. D. Mireles James (`arXiv:2306.16597v1`, *SIAM Journal on Applied Dynamical Systems*, 2024).

## Formalization Notes

The notes below record mathematical boundary cases and typographical discrepancies encountered while
formalizing the compiled source `invCirclesSubmission.tex`
(`arXiv:2306.16597v1`, David Blessing and J. D. Mireles James, *Weighted Birkhoff Averages and the
Parameterization Method*). Each item cites the exact compiled source location in
`arXiv:2306.16597v1`, points to a compiling counterexample on smooth intended-domain carriers in
`namespace Papers.arxiv_2306_16597`, and states the corresponding amended theorem proved under
standard Lean axioms.

---

### 1. Non-Negative Circle Metric Distance vs. Lifted Displacement in Equations (1)–(2)

- **Source location**: `arXiv:2306.16597v1`, Section 2.1,
  Equations (1)–(2), lines 463–478.
- **Note**: Equations (1)–(2) write the rotation number as the Cesàro limit of
  $\theta_{n+1} - \theta_n$ where $\theta - \sigma := \min(|\theta - \sigma|, |1 + \sigma - \theta|)$
  for $\theta, \sigma \in [0, 1)$. For $\theta, \sigma \in [0, 1)$, this expression is symmetric on
  pairs with $\sigma > \theta$ vs. wrap-around steps: whenever an orbit wraps past $1$ (i.e.,
  $\theta_n \in [1 - \rho, 1)$ and $\theta_{n+1} = \theta_n + \rho - 1 < \theta_n$ for rigid
  rotation $R_\rho$ with $\rho \in (0, 1/2)$), $\min(|\theta_{n+1} - \theta_n|, |1 + \theta_n - \theta_{n+1}|)
  = \min(1 - \rho, 2 - \rho) = 1 - \rho$ rather than $\rho$. Integrating over $[0, 1)$ yields
  $(1 - \rho)\rho + \rho(1 - \rho) = 2\rho(1 - \rho)$, which differs from $\rho$ whenever
  $\rho \in (0, 1) \setminus \{1/2\}$.
- **Compiling counterexample**: `Papers.arxiv_2306_16597.erratum_circlePosDiff_rotationNumber`
  (`Papers/arxiv-2306.16597/RotationBirkhoff.lean`) proves on `UnitAddCircle` that for rigid
  rotation $R_{1/4}$ starting at $0$, the Cesàro average of `paperCirclePosDiff` converges to
  $3/8 \ne 1/4$, and for the Diophantine rotation $R_{\sqrt{2}-1}$ (`Real.IsDiophantineWith (2/7) 2`),
  $2\rho(1 - \rho) = 6\sqrt{2} - 8 \ne \rho$ and neither the unweighted Birkhoff average nor the
  exponentially weighted Birkhoff average converges to $\rho$ for any initial point
  $\theta_0 \in \mathbb{R}$.
- **Formalization**: `Papers.arxiv_2306_16597.circleLiftDispObs`,
  `birkhoffAverage_circleLiftDispObs_eq`, `abs_birkhoffAverage_circleLiftDispObs_sub_le`, and
  `circleLiftDispObs_add_const_eq_fract_sub` (`Papers/arxiv-2306.16597/RotationBirkhoff.lean`)
  define the $1$-periodic degree-$1$ lift displacement observable $f_G(x \bmod 1) = G(x) - x$,
  prove exact telescoping $\frac{1}{N}\sum_{n=0}^{N-1} f_G(T^n(x_0 \bmod 1)) = \frac{G^N(x_0) - x_0}{N}$
  with uniform $O(1/N)$ convergence to the translation number $\tau(G)$, and recover
  $\mathrm{fract}(\mathrm{fract}(x + \rho) - \mathrm{fract}(x)) = \rho$ for rigid
  rotations $G(x) = x + \rho$ with $\rho \in [0, 1)$.

---

### 2. Composition $T \circ h$ vs. Topological Conjugation $h \circ T \circ h^{-1}$ for Ergodicity

- **Source location**: `arXiv:2306.16597v1`, Section 2.2,
  lines 497–500.
- **Note**: Lines 497–500 state that if $T : \mathbb{S}^1 \to \mathbb{S}^1$ is ergodic and
  $h : \mathbb{S}^1 \to \mathbb{S}^1$ is a homeomorphism, then the composition $T \circ h$ is
  ergodic (whereas lines 505–506 apply this to topological conjugacy). Right-composing an ergodic
  rotation $T = R_\rho$ with $h = R_{-\rho}$ yields the identity map, which is not ergodic with
  respect to Haar measure.
- **Compiling counterexample**: `Papers.arxiv_2306_16597.erratum_ergodic_comp_homeo`
  (`Papers/arxiv-2306.16597/RotationBirkhoff.lean`) proves for $\rho = \sqrt{2} - 1$ that
  `circleRotation ρ` is ergodic with respect to `AddCircle.haarAddCircle` and
  `circleRotation (-ρ)` is a circle homeomorphism, while their composition `circleRotation ρ ∘ circleRotation (-ρ)`
  is not ergodic with respect to `AddCircle.haarAddCircle`.
- **Formalization**: `Papers.arxiv_2306_16597.ergodic_map_of_semiconj`
  (`Papers/arxiv-2306.16597/RotationBirkhoff.lean`) proves that if $T$ is ergodic with respect to
  $\mu$ and $h$ is a measurable equivalence satisfying $h \circ T = S \circ h$, then $S$ is ergodic
  with respect to the pushforward measure `Measure.map h μ`.

---

### 3. Lebesgue/Haar Measure vs. Pushforward Invariant Measure $h_* \mu_{\mathrm{Haar}}$ in Equation (4)

- **Source location**: `arXiv:2306.16597v1`, Section 2.2,
  Equation (4), lines 525–544 and 599–602.
- **Note**: Equation (4) equates the time average of the displacement observable along a
  nonlinear orientation-preserving circle homeomorphism $T$ having irrational rotation number with
  its spatial integral $\int_{\mathbb{S}^1} f \,\mathrm{d}\mu$ against Lebesgue measure $\mu$ on
  $\mathbb{S}^1$. A nonlinear diffeomorphism $T = h \circ R_\rho \circ h^{-1}$ preserves the
  pushforward measure $h_* \mu$ rather than Lebesgue measure $\mu$: while the time average
  (both unweighted and exponentially weighted) converges everywhere to $\rho(T) = \int_{\mathbb{S}^1} f_G \,\mathrm{d}(h_* \mu)$,
  the Lebesgue integral $\int_0^1 (G(y) - y)\,\mathrm{d}y$ generally differs from $\rho(T)$.
- **Compiling counterexample**: `Papers.arxiv_2306_16597.erratum_ergodicRotationNum_lebesgue_vs_pushforward`
  (`Papers/arxiv-2306.16597/RotationBirkhoff.lean`) constructs the $C^\infty$ degree-$1$
  diffeomorphism $H(x) = x + \frac{1}{4\pi}\sin(2\pi x)$ and $G = H \circ (\cdot + \rho) \circ H^{-1}$
  with $\rho = \sqrt{2} - 1$, descending to a $C^\infty$ orientation-preserving circle
  diffeomorphism $T$ with $\rho(T) = \rho$. Both `birkhoffAverage` and `expWeightedBirkhoffAvg` of
  $f_G$ converge at every point of `UnitAddCircle` to $\rho = \int f_G \,\mathrm{d}(h_* \mu)$ (at
  rate $O_M(N^{-M})$ for `expWeightedBirkhoffAvg`), whereas
  $\int f_G \,\mathrm{d}\mu = \rho + \frac{1}{16\pi}\sin(2\pi\rho) \ne \rho$.
- **Formalization**: `Papers.arxiv_2306_16597.norm_expWeightedBirkhoffAvg_angularLift_sub_le` and
  `norm_expWeightedBirkhoffAvg_orbitAngle_sub_le` (`Papers/arxiv-2306.16597/RotationBirkhoff.lean`),
  together with `Dynamics.norm_expWeightedBirkhoffAvg_semiconj_circleRotation_sub_integral_le`
  (`PaperLib/Dynamics/Birkhoff/WeightedAverage.lean`), establish super-polynomial $O_M(N^{-M})$
  convergence to the pushforward invariant integral (which equals $\rho$ for any smooth degree-$1$
  angular lift because $G(\theta + \rho) - G(\theta) - \rho$ is a smooth $1$-periodic derivative
  with zero Haar mean).

---

### 4. Boundary Cases $\beta_* = -2$, $A_1(K_*) = 0$, and Non-Exact Domains in Lemma 2.3

- **Source location**: `arXiv:2306.16597v1`, Section 2.4.1,
  Lemma 2.3 and proof, lines 1079–1165.
- **Note**: In the proof of Lemma 2.3, substituting $F(K_*(\theta)) = (1 + \beta_*) K_*(\theta + \rho)$
  into the quadratic area integral $A_3(K_*) = \frac{1}{2}\int_0^1 \det(F(K_*(\theta)), (F \circ K_*)'(\theta))\,\mathrm{d}\theta$
  yields $A_3(K_*) = (1 + \beta_*)^2 A_2(K_*)$ rather than the linear factor $(1 + \beta_*) A_2(K_*)$
  printed at line 1153. Combining $A_3(K_*) = A_1(K_*) = A_2(K_*)$ with $(1 + \beta_*)^2 A_1(K_*) = A_1(K_*)$
  requires three standard geometric hypotheses that are implicit in the heuristic discussion:
  1. **$\beta_* \ne -2$** (or $\beta_* > -1$ near $0$): $(1 + \beta_*)^2 = 1$ admits the reflected
     root $\beta_* = -2$ ($1 + \beta_* = -1$).
  2. **$A_1(K_*) \ne 0$**: if $K_*$ encloses zero signed area (e.g., a constant or figure-eight curve),
     $(1 + \beta_*)^2 A_1(K_*) = A_1(K_*)$ does not constrain $\beta_*$.
  3. **Exactness / star-convexity of the domain $\Omega$**: on a punctured plane or annulus
     $\Omega \subset \mathbb{R}^2 \setminus \{0\}$, $\det DF = 1$ on $\Omega$ does not imply
     $A_3(K) = A_1(K)$ for loops winding around the hole unless $F$ is exact (or $\Omega$ is
     simply connected / star-convex).
- **Compiling counterexamples**: In `Papers/arxiv-2306.16597/ParameterizationUnfolding.lean`:
  - `erratum_unfolding_spurious_neg_two`: for the area-preserving rotation
    $F = R_{2\pi(\sqrt{2}-1) + \pi}$ on $\mathbb{R}^2$ and the unit circle $K_*(\theta) = (\cos 2\pi\theta, \sin 2\pi\theta)$
    ($A_1(K_*) = \pi \ne 0$), $\Psi(K_*, -2) = 0$ while $\beta_* = -2 \ne 0$ and
    $F(K_*(\theta)) = -K_*(\theta + \rho) \ne K_*(\theta + \rho)$.
  - `erratum_unfolding_zero_enclosed_area`: for the globally area-preserving hyperbolic linear
    diffeomorphism $F(x, y) = (2x, y / 2)$ on $\mathbb{R}^2$ and the non-constant $1$-periodic
    $C^\infty$ curve $K_*(\theta) = (\cos 2\pi\theta, 0)$ with $\rho = 0$, $A_1(K_*) = 0$ and
    $\Psi(1, K_*) = (0, 0)$ with $1 + \beta_* = 2 > 0$, while $\beta_* = 1 \ne 0$ and
    $F(K_*(0)) \ne K_*(0)$.
  - `erratum_annulus_nonexact_area`: on the open annulus
    $\Omega = \{z \in \mathbb{R}^2 : 1 < \|z\|^2 < 4\}$, the smooth area-preserving involution
    $F(x, y) = \bigl(\sqrt{(5 - r^2)/r^2}\, x,\, -\sqrt{(5 - r^2)/r^2}\, y\bigr)$ is a bijection
    $\Omega \to \Omega$ (`BijOn F Ω Ω`) with $\det DF \equiv 1$ on $\Omega$, yet
    $K(\theta) = \frac{3}{2}(\cos 2\pi\theta, \sin 2\pi\theta) \subset \Omega$ satisfies
    $A_3(K) = -\frac{11}{4}\pi \ne \frac{9}{4}\pi = A_1(K)$.
- **Formalization**: `Papers.arxiv_2306_16597.mappedLoopArea_eq_sq_mul_shiftedLoopArea`,
  `mappedLoopArea_eq_signedLoopArea_of_starConvex` (`Papers/arxiv-2306.16597/AreaPreservingLoop.lean`),
  and `unfolding_eq_zero_of_starConvex`, `IsAreaPreserving.unfolding_eq_zero`,
  `IsAreaPreserving.unfolding_eq_zero_of_neg_one_lt`, and `IsAreaPreserving.unfolding_homeomorph_conj`
  (`Papers/arxiv-2306.16597/ParameterizationUnfolding.lean`) prove $A_3(K_*) = (1 + \beta_*)^2 A_2(K_*)$
  and deduce $\beta_* = 0$ and full dynamical conjugacy whenever $F$ is area-preserving on a
  star-convex open set $\Omega$ (in particular $\Omega = \mathbb{R}^2$), $A_1(K_*) \ne 0$, and
  $\beta_* \ne -2$.

---

### 5. Second (Hyperbolic) Fixed Point of the Area-Preserving Hénon Map

- **Source location**: `arXiv:2306.16597v1`, Section 4.1, lines 1837–1842.
- **Note**: Line 1837 states that the area-preserving Hénon map
  $F_\alpha(x, y) = (x\cos\alpha - (y - x^2)\sin\alpha,\, x\sin\alpha + (y - x^2)\cos\alpha)$ has
  "one (and only one) fixed point -- at the origin and of elliptic stability type". Whenever
  $\sin\alpha \ne 0$ (including at $\alpha = \arccos(0.24)$ in line 1842), solving $F_\alpha(x, y) = (x, y)$
  gives a second fixed point
  $p_{\mathrm{hyp}}(\alpha) = \bigl(\frac{2(1 - \cos\alpha)}{\sin\alpha},\, \frac{2(1 - \cos\alpha)^2}{\sin^2\alpha}\bigr) \ne (0, 0)$
  whose Jacobian has trace $4 - 2\cos\alpha > 2$ (hyperbolic saddle).
- **Compiling counterexample**: `Papers.arxiv_2306_16597.erratum_henon_second_fixed_point` and
  `erratum_henon_second_fixed_point_paper_param` (`Papers/arxiv-2306.16597/HenonFourier.lean`) prove
  that for every $\alpha$ with $\sin\alpha \ne 0$ (and specifically $\alpha = \arccos(0.24)$),
  `henonHypFixedPt α ≠ (0, 0)` is a fixed point of `henonMap α` with Jacobian trace
  $4 - 2\cos\alpha > 2$ ($3.52$ at $\cos\alpha = 0.24$).
- **Formalization**: `Papers.arxiv_2306_16597.isFixedPt_henonMap_iff`
  (`Papers/arxiv-2306.16597/HenonFourier.lean`) proves that for $\sin\alpha \ne 0$, the fixed-point
  set of `henonMap α` is `{ (0, 0), henonHypFixedPt α }`, with `(0, 0)` elliptic when
  $|\cos\alpha| < 1$ (`henonMap_origin_elliptic`).

---

### 6. Typographical Omissions in the Hénon Fourier Fréchet Derivative $D\mathcal{F}$

- **Source location**: `arXiv:2306.16597v1`, Section 4.1.1, displayed formulas for
  $D\mathcal{F}(\beta, a, b)(\delta, u, v)$ (lines 2131–2138) and the operator matrix
  $D\mathcal{F}(\beta, a, b)$ (lines 2158–2168).
- **Note**:
  1. In lines 2135–2136, the scalar perturbation $\delta$ is omitted from the terms $-R_\rho a$ and
     $-R_\rho b$ (which should read $-\delta R_\rho a$ and $-\delta R_\rho b$, consistent with the
     first column of the operator matrix in lines 2162 and 2165).
  2. In line 2163, the $(2, 2)$ block of the operator matrix reads
     $\mathbf{C}_\alpha + 2\mathbf{C}_\alpha \mathbf{A} - (1 + \beta)\mathbf{R}_\rho$ instead of
     $\mathbf{C}_\alpha + 2\mathbf{S}_\alpha \mathbf{A} - (1 + \beta)\mathbf{R}_\rho$ (compare
     $+2\sin(\alpha)\,a * u$ in line 2135).
- **Compiling counterexamples**: `Papers.arxiv_2306_16597.erratum_henonFourierDeriv_missing_delta`
  and `erratum_henonFourierDeriv_matrix_cos_typo` (`Papers/arxiv-2306.16597/HenonFourier.lean`)
  prove on `AddLpOneAlgebra ℤ` that omitting $\delta$ fails linearity at $0$ whenever $a \ne 0$,
  and replacing $2\sin\alpha$ by $2\cos\alpha$ in the $(2, 2)$ entry fails `HasFDerivAt` whenever
  $\sin\alpha \ne \cos\alpha$ and $a \ne 0$ (including at $\alpha = \arccos(0.24)$).
- **Formalization**: `Papers.arxiv_2306_16597.henonFourierDerivCLM` and
  `hasFDerivAt_henonFourierOp` (`Papers/arxiv-2306.16597/HenonFourier.lean`) establish the exact
  Banach-space Fréchet derivative on $\mathbb{R} \times \ell^1(\mathbb{Z}) \times \ell^1(\mathbb{Z})$.

---

### 7. Seventh Component and Winding Multiples $\omega = 2\pi k$ in the Quadratic Standard Map Operator

- **Source location**: `arXiv:2306.16597v1`, Section 4.3.2,
  the quadratic Standard Map system and unfolding discussion, lines 2936–2960.
- **Note**:
  1. Line 2950 prints the seventh component of the quadratic Standard Map system as
     $Dc + c * Da - \gamma c - \omega s$, whereas the cosine companion ODE at line 2922 is
     $C' = -S K_1'$, which in Fourier space corresponds to $Dc + s * Da - \gamma c - \omega s$.
  2. Lines 2956–2959 state that if the initial conditions (components 2 and 3) and the sixth and
     seventh differential-equation components vanish on $1$-periodic sequences, then
     $\gamma = \omega = 0$ (and line 2960 has a minor slip $\cos(b)$ for $\cos(a)$). Because
     $e^{-2\pi i k \theta}$ is $1$-periodic for every $k \in \mathbb{Z}$, any integer multiple
     $\omega = 2\pi k$ ($k \in \mathbb{Z} \setminus \{0\}$) produces $1$-periodic smooth solutions
     $S(\theta) = \sin(K_1(\theta) - 2\pi k \theta)$ and $C(\theta) = \cos(K_1(\theta) - 2\pi k \theta)$
     satisfying both initial conditions at $\theta = 0$ and both coupled ODEs with $\gamma = 0$ and
     $\omega = 2\pi k \ne 0$; restricting $|\omega| < 2\pi$ (locally near $\omega = 0$) selects
     $k = 0$.
- **Compiling counterexamples**: In `Papers/arxiv-2306.16597/StandardMapQuadratic.lean`:
  - `erratum_stdMap_printed_seventh_component`: $K_1(\theta) = \sin(2\pi\theta)$,
    $C(\theta) = \exp(-\sin(2\pi\theta))$, $S(\theta) = 1 - \exp(-\sin(2\pi\theta))$,
    $\gamma = \omega = 0$ are $1$-periodic $C^\infty$ functions (with $\ell^1(\mathbb{Z})$ Fourier
    series) vanishing on the printed 2nd, 3rd, 6th, and 7th components while
    $S(1/4) \ne \sin(K_1(1/4))$ and $C(1/4) \ne \cos(K_1(1/4))$.
  - `erratum_stdMap_unfolding_winding_omega` and `erratum_stdMap_unfolding_winding_omega_sin`: for
    any nonzero $k \in \mathbb{Z}$, $\gamma = 0$, $\omega = 2\pi k \ne 0$,
    $S(\theta) = \sin(K_1(\theta) - 2\pi k \theta)$, and $C(\theta) = \cos(K_1(\theta) - 2\pi k \theta)$
    vanish on the repaired 2nd, 3rd, 6th, and 7th components in both function and Fourier space while
    $(S, C) \ne (\sin \circ K_1, \cos \circ K_1)$.
- **Formalization**: `Papers.arxiv_2306_16597.stdMapTrigUnfolding_iff`,
  `stdMapQuadraticFnOp_unfolding`, and `stdMapQuadraticFourierOp_unfolding`
  (`Papers/arxiv-2306.16597/StandardMapQuadratic.lean`) prove the exact equivalence with
  $\gamma = 0 \land (\exists k \in \mathbb{Z},\, \omega = 2\pi k)$ and establish full 7-component
  Standard Map unfolding under $|\omega| < 2\pi$, $A_1(K) \ne 0$, and $\beta \ne -2$.

---

### 8. Exponential vs. Polynomial Frequency Weight in the Section 5 Sobolev Norm Formula

- **Source location**: `arXiv:2306.16597v1`, Section 5, line
  3073.
- **Note**: Line 3073 prints the $d$-th Sobolev norm squared as
  $\|K\|_d^2 = \sum_{n \in \mathbb{Z}} (1 + d^2)^{|n|} \max(|a_n|^2, |b_n|^2)$, placing $|n|$ in the
  exponent rather than the polynomial Sobolev weight $(1 + |n|^2)^d$ (or $(1 + |n|)^{2d}$). With
  $(1 + d^2)^{|n|}$, even at $d = 1$ the weight is $2^{|n|}$, which diverges for real-analytic
  functions whose analyticity strip width satisfies $1 < \nu < \sqrt{2}$.
- **Compiling counterexample**: `Papers.arxiv_2306_16597.erratum_printed_sobolev_norm_analytic_blowup`
  (`Papers/arxiv-2306.16597/StandardMapContinuation.lean`) proves that $a_n = (4/3)^{-|n|}$, $b_n = 0$
  has a finite analytic strip (`HasFiniteAnalyticStrip (5/4) a b`), yet the printed series at $d = 1$
  fails to be summable.
- **Formalization**: `Papers.arxiv_2306_16597.memℓp_circleSobolev_of_hasFiniteAnalyticStrip` and
  `sobolev_breakdown_witness` (`Papers/arxiv-2306.16597/StandardMapContinuation.lean`) use the
  canonical periodic Sobolev weights `TauCeti.CircleSobolev.weight d n` (`(1 + |n|)^d`), proving
  that every analytic-strip sequence lies in `TauCeti.CircleSobolev d ℂ` for all $d \in \mathbb{R}$,
  whereas algebraic decay $a_n = (1 + |n|)^{-3}$ lies in $\ell^1(\mathbb{Z}) \cap H^1(\mathbb{T})$
  but blows up in $H^3(\mathbb{T})$.

## Source & Attribution

- **Title**: *Weighted Birkhoff Averages and the Parameterization Method*
- **Author(s)**: David Blessing, J. D. Mireles James
- **Copyright**: Copyright © 2024 David Blessing, J. D. Mireles James (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.16597 (`arXiv:2306.16597`, formalized version `arXiv:2306.16597v1`); DOI: https://doi.org/10.1137/23m1579546; SIAM Journal on Applied Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All mathematical definitions, operators, Banach-space Fréchet
  derivatives, ergodic and weighted-Birkhoff convergence bounds, unfolding lemmas, Fourier-projection
  equivalences, multiple-shooting theorems, polynomial/quadratic embeddings, and Sobolev breakdown
  diagnostics in Sections 2–5 of `invCirclesSubmission.tex`.
- **Out-of-scope empirical/expository material**: Introductory historical overview (Section 1),
  literature survey of a posteriori KAM theorems (Section 2.4), floating-point numerical
  experiments, timing tables, and phase-space plots in Sections 2.3–5, and concluding prose remarks
  (Section 6).
- **Formalization notes**: Boundary conditions and typographical discrepancies in the compiled preprint
  `arXiv:2306.16597v1` are documented with compiling counterexamples and sharp amended theorems in
  `## Formalization Notes`.

## Shared Mathematical Prerequisites

- `PaperLib.Dynamics.Birkhoff.WeightedAverage`: reusable theory of $C^\infty$ compactly supported
  bump weights $w(t) = \exp(-1/(t(1-t)))$ on $(0, 1)$, discrete normalized weights
  $\hat{w}_{N,n}$, exponentially weighted Birkhoff averages `Dynamics.expWeightedBirkhoffAvg`,
  iterated Abel summation by parts, periodic coboundary error bounds, and Das–Yorke super-polynomial
  $O_M(N^{-M})$ convergence on $C^\infty$ observables along Diophantine circle rotations and
  measure-preserving semiconjugacies.
- Reused upstream carriers: `UnitAddCircle`, `Dynamics.IsOrientationPreservingCircleHomeo`,
  `Dynamics.circleRotation`, `Dynamics.circleRotationNumber` (`PaperLib.Dynamics.Circle.MapLift`),
  `Real.IsDiophantineWith` (`PaperLib.Dynamics.Torus.SkewShift`), `Dynamics.planarDot`,
  `Dynamics.planarDet` (`PaperLib.Dynamics.Billiard.CollisionDifferential`),
  `DiscreteConvolution.AddLpOneAlgebra`, `AddCircle.fourierSynthesis`, `AddCircle.wienerNorm`,
  `DiscreteConvolution.AddLpOneAlgebra.shiftMultiplier` (`PaperLib.Analysis.Fourier.WienerAlgebra`,
  `PaperLib.Analysis.Fourier.WienerMultiplier`), `Dynamics.chirikovStandardMap`
  (`PaperLib.Dynamics.Hamiltonian.TwistMap.Basic`), and `TauCeti.CircleSobolev`
  (`TauCeti.Analysis.Sobolev.Circle.Basic`).

## Section-to-Module Mapping

| Paper Section (`invCirclesSubmission.tex`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Sections 2.1–2.3.1 & 3 (Circle maps, rotation numbers, weighted Birkhoff averages, Fourier initial guesses, $\ell^1$ defect bound) | `Papers/arxiv-2306.16597/RotationBirkhoff.lean` | Circle-lift characterization `continuous_isCircleMapLift_iff`; rational periodic points `exists_periodic_pt_of_circleRotationNumber_eq_div`; irrational orbit density `denseRange_iterate_of_semiconj_circleRotation`; lift-displacement observable `circleLiftDispObs` & $O(1/N)$ bound; ergodicity `ergodic_circleRotation` & pushforward `ergodic_map_of_semiconj`; Diophantine equivalence `paperDiophantine_iff_exists_isDiophantineWith`; super-polynomial $O_M(N^{-M})$ bounds `norm_expWeightedBirkhoffAvg_angularLift_sub_le` & `norm_weightedFourierCoeffEst_sub_le`; Wiener defect bound `sup_conjugacyDefect_le_wienerNorm`. |
| Section 2.4.1 (Area-preserving maps & enclosed loop area $A_1, A_2, A_3$) | `Papers/arxiv-2306.16597/AreaPreservingLoop.lean` | `IsAreaPreservingOn`, `IsAreaPreserving`, signed loop areas `signedLoopArea`, `shiftedLoopArea`, `mappedLoopArea`, exact quadratic scaling `mappedLoopArea_eq_sq_mul_shiftedLoopArea`, Stokes/Green enclosed-area invariance `mappedLoopArea_eq_signedLoopArea_of_starConvex` & `IsAreaPreserving.mappedLoopArea_eq_signedLoopArea`. |
| Section 2.4.1 (Unfolded operator $\Psi$ & Lemma 2.3) | `Papers/arxiv-2306.16597/ParameterizationUnfolding.lean` | `paramUnfoldedOp`, sharp unfolding theorems `unfolding_eq_zero_of_starConvex`, `IsAreaPreserving.unfolding_eq_zero`, `IsAreaPreserving.unfolding_eq_zero_of_neg_one_lt`, `IsAreaPreserving.unfolding_homeomorph_conj`, Diophantine rotation witness `unfolding_nonvacuity_diophantine_rotation`, and boundary counterexamples. |
| Section 2.5 (Newton's method, $D\Psi$, & Fourier shift representation) | `Papers/arxiv-2306.16597/LinearizedUnfolding.lean` | Banach-space operator `circleUnfoldedOp`, bounded Fréchet derivative `circleUnfoldedDerivCLM`, differentiability `hasFDerivAt_circleUnfoldedOp`, and $\ell^1(\mathbb{Z})$ shift/phase identities `fourierSynthesis_unit_shiftMultiplier_eq_circleRotation`, `paramPhaseDefect_fourierSynthesis_re`. |
| Sections 2.6 & 4.2.1 (Multiple shooting for period-$d$ invariant circle cycles) | `Papers/arxiv-2306.16597/MultipleShootingUnfolding.lean` | Conjugacy invariance of Poincaré rotation numbers `circleRotationNumber_eq_of_semiconj`, `circleRotationNumber_cycle_eq`; multiple-shooting operators `multiShootUnfoldedOp`, `multiShootShiftedUnfoldedOp`; period-$d$ unfolding and Kronecker orbit density `IsAreaPreserving.multiShoot_unfolding`, `IsAreaPreserving.multiShootShifted_unfolding`. |
| Remark 2.2 & Sections 4.1–4.2.1 (Area-preserving Hénon map, Fourier operator $\mathcal{F}$, Toeplitz $D\mathcal{F}$, period-$d$ cycles) | `Papers/arxiv-2306.16597/HenonFourier.lean` | `henonMap`, `isAreaPreserving_henonMap`, elliptic origin `henonMap_origin_elliptic`, fixed-point classification `isFixedPt_henonMap_iff`; Wiener-algebra conjugacy equivalence `henonFourierOp_eq_zero_iff_conjugacy`; truncated convolution `tendsto_truncatedConv`; Toeplitz identity `ofConv_mul_single_one`; Fréchet derivative `hasFDerivAt_henonFourierOp`; period-$d$ Fourier unfolding `henonMultiShootFourierOp_unfolding`; global $C^\infty$ period-$2$ disjoint-circle Diophantine witness `multiShoot_nonvacuity_period_two_disjoint`. |
| Sections 4.3 & 4.3.2 (Chirikov Standard Map & 7-component quadratic Fourier embedding) | `Papers/arxiv-2306.16597/StandardMapQuadratic.lean` | Smooth bijection `chirikovStandardEquiv`, `isAreaPreserving_chirikovStandardMap`, elliptic fixed point $(\pi, 0)$ `elliptic_fixedPt_chirikovStandardMap`; Fourier derivative multiplier `fourierDiffSeq`; coupled trigonometric ODE characterization `stdMapTrigUnfolding_iff`; full 7-component unfolding in $C^2$ (`stdMapQuadraticFnOp_unfolding`) and Wiener $\ell^1(\mathbb{Z})$ (`stdMapQuadraticFourierOp_unfolding`). |
| Section 5 (Discrete continuation in $\rho$ & Sobolev breakdown diagnostics) | `Papers/arxiv-2306.16597/StandardMapContinuation.lean` | Rational scaling of Diophantine numbers `isDiophantineWith_rat_mul`; analytic strip norm `analyticStripNorm` vs. `TauCeti.CircleSobolev` regularity `memℓp_circleSobolev_of_hasFiniteAnalyticStrip`; Sobolev breakdown witness `sobolev_breakdown_witness`. |
