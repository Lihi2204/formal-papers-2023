# An Affine Isoperimetric Inequality for Log-Concave Functions

Lean 4 formalization of Zengle Zhang and Jiazu Zhou, *An affine isoperimetric inequality for
log-concave functions* (`arXiv:2310.12413v1`).

## Formalization Notes

This section records two mathematical statement discrepancies and several minor typographic notes
encountered while formalizing Zengle Zhang and Jiazu Zhou, *An affine isoperimetric inequality for
log-concave functions* (`arXiv:2310.12413v1`, DOI `10.1016/j.aam.2025.102956`, CC BY 4.0) in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Mathematical Discrepancies and Resolutions

#### 1.1 Positivity Hypothesis $h_i > 0$ and Integrability in Lemma 5.3 (Section 5)

- **Paper statement**: Lemma 5.3 takes an isotropic embedding $h = (h_1, \dots, h_{n+1}):
  \mathbb{R}^n \to S^n$ of a Borel measure space $(\mathbb{R}^n, \nu)$ into $S^n$, defines
  $$T(y) = \int_{\mathbb{R}^n} h(x) \frac{\tau(y \cdot h(x))}{h_i(x)} \, \mathrm{d}\nu(x),$$
  and asserts
  $$\int_{T(\mathbb{R}^{n+1})} e^{-x_i} \, \mathrm{d}x \ge (n + 1)^{(n+1)/2}.$$
  The conditions $h_i(x) \ne 0$ and $h_i^{-1} \in L^1(\nu)$ are tacit in the statement, and the
  proof implicitly uses $h_i(x) > 0$ on $\mathrm{supp}(\nu)$ when taking $\log h_i(x)$ and applying
  the Ball--Barthe inequality to $\mathrm{d}T(y)$.
- **Analysis**: Because $\tau'(t) > 0$, the differential quadratic form
  $$\langle v, \mathrm{d}T(y) v \rangle
    = \int_{\mathbb{R}^n} \frac{\tau'(y \cdot h(x))}{h_i(x)} \langle v, h(x) \rangle^2
      \, \mathrm{d}\nu(x)$$
  is positive definite when $h_i(x) > 0$ across $\mathrm{supp}(\nu)$, whereas if $h_i$ takes both
  positive and negative values on $\mathrm{supp}(\nu)$ (even with $h_i(x) \ne 0$ and
  $|h_i|^{-1} \in L^1(\nu)$), positive and negative contributions can cancel so that the lower
  bound $(n + 1)^{(n+1)/2}$ fails.
- **Formalized counterexample and resolution**:
  - `lemma_5_3_counterexample_signed` (`TransportEquality.lean`) constructs an explicit $4$-atom
    isotropic embedding on $S^1$ ($n = 1$) at angles $\frac{\pi}{4}, \frac{3\pi}{4}, \frac{5\pi}{4},
    \frac{7\pi}{4}$ with $\nu = \frac{1}{2}\sum_{k=0}^3 \delta_k$. Here $h_2(x) = \pm
    \frac{\sqrt{2}}{2} \ne 0$ on $\mathrm{supp}(\nu)$ and $|h_2|^{-1} \in L^1(\nu)$, yet the image
    satisfies the wedge bound $T(\mathbb{R}^2) \subseteq \{(z_0, z_1) \in \mathbb{R}^2 : |z_0| \le
    z_1 - 2 \log 2\}$, giving $\int_{T(\mathbb{R}^2)} e^{-z_1} \, \mathrm{d}z \le 2 e^{-1} < 2$.
  - `lemma_5_3_lintegral`, `lemma_5_3_inequality`, `lemma_5_3_sphere_rigidity`, and
    `lemma_5_3_eq_iff` (`TransportLemma.lean`, `TransportEquality.lean`) establish the inequality
    and equality characterization under the positivity condition $h_i(x) > 0$ on $\mathrm{supp}(\nu)$
    and $h_i^{-1} \in L^1(\nu)$ (for measurable isotropic embeddings, as needed when pushing
    forward $\nabla \varphi$).
  - **Impact on the Main Theorem**: None. In the proof of Theorem 5.1, Lemma 5.3 is applied
    exclusively to $i = n + 1$ with $\bar{h}_{n+1}(x) = c_n \varphi^*(x) / |h(x)| > 0$ strictly
    positive on $\mathbb{R}^n \setminus \{0\}$.

#### 1.2 Equality Characterization in the Main Theorem / Theorem 5.1 (Section 1 & Section 5)

- **Paper statement**: The unnumbered introductory Theorem and Theorem 5.1 state that equality holds
  in Eq. `(1.5)` (restated in Theorem 5.1) if and only if $f(x) = e^{-\|x\|_K + 1}$ where $K$ is an
  origin-centered simplex. In the proof of Theorem 5.1, it is deduced from the equality condition
  $\bar{h}_{n+1}(x) = (n + 1)^{-1/2}$ of Lemma 5.3 that $\varphi^*$ is constant on
  $\mathrm{supp}(\mu_f)$.
- **Analysis**: In the proof of Theorem 5.1,
  $$\bar{h}(x)
    = \frac{\bigl(x_1, \dots, x_n, \frac{2}{n}\varphi^*(x)\bigr)}
           {\sqrt{|x|^2 + \frac{4}{n^2}\varphi^*(x)^2}}.$$
  Because $\bar{h}$ is homogeneous of degree $0$ under simultaneous scaling of $(x, \varphi^*(x))$,
  the condition $\bar{h}_{n+1}(x) = (n + 1)^{-1/2}$ together with orthonormal-frame rigidity on
  $S^n$ forces the normalized vectors $x / \varphi^*(x)$ for $x \in \mathrm{supp}(\mu_f) \setminus
  \{0\}$ to coincide with the vertices of a polar origin-centered simplex $\Delta^\circ$, so that
  $K_t(f^\circ) = \Delta^\circ$ is unconditionally an origin-centered simplex. However, mass along
  each dual-simplex ray can be split across multiple radii $r > 0$ with $\varphi^*(r q_j) = r$ for
  $r \in [1, 2]$ without altering $\bar{h}(r q_j)$, $K_t(f^\circ)$, or $\Gamma_{-2} f$.
- **Formalized counterexample and resolution (`EqualityAndPolar.lean`)**:
  - `radialSplitSimplexPotential`, `functional_lyz_equality_counterexample` (all $n \ge 1$), and
    `functional_lyz_equality_counterexample_dim2` ($n = 2$) define
    $$\varphi(y) = \max\bigl(\|y\|_{\Delta_c^n} - 1, \, 2\|y\|_{\Delta_c^n} - 2\bigr)$$
    over the canonical origin-centered simplex $\Delta_c^n \subset \mathbb{R}^n$, and prove that
    $f = e^{-\varphi} \in \mathrm{LC}_n$ satisfies $\varphi^*(x) > 0$ ($x \ne 0$) and
    $\varphi(y) > \varphi(0)$ ($y \ne 0$), has critical level $t = e^{-1}$, and attains exact
    equality $|K_t(f^\circ)| \, J(\Gamma_{-2} f) = C_{\mathrm{LYZ}}(n)$, whereas $\varphi^*$ takes
    both values $1$ and $2$ on $\mathrm{supp}(\mu_f) \setminus \{0\}$ and $\varphi$ is not of the
    form $y \mapsto \|y\|_K - c_0$ for any $K \subseteq \mathbb{R}^n$ and $c_0 \in \mathbb{R}$.
  - `isCenteredSimplex_polar_of_functional_lyz_eq` proves unconditionally that equality at finite
    `polarSupportSup φ` forces the polar level body $K_t(f^\circ)$ to be an origin-centered
    simplex, and `functional_lyz_eq_of_isCenteredSimplex` proves sufficiency for every
    origin-centered simplex potential $\varphi(y) = \|y\|_K - 1$.
  - `functional_lyz_eq_iff_gauge_of_const_on_support` proves the full `iff` characterization once
    $\varphi(y) > \varphi(0)$ ($y \ne 0$) and radial constancy of $\varphi^*$ on
    $\mathrm{supp}(\mu_f) \setminus \{0\}$ are assumed.
  - `lyz_polar_eq_iff` proves unconditionally that equality in the classical Lutwak--Yang--Zhang
    polar inequality Eq. `(1.4)` holds if and only if $K$ is an origin-centered simplex.

### 2. Minor Typographic and Technical Notes

1. **Support domain, product constancy, and measurability in Section 3**: Both the sphere
   Ball--Barthe inequality (Eq. `(3.5)`) and Proposition 3.1 write $\mathrm{supp}(\nu)$ where the
   support of the underlying measure $\mu$ is intended, and Proposition 3.1 writes
   "$l(x_1), \dots, l(x_{n+1})$ is constants" where constancy of the product
   $\prod_{j=1}^{n+1} l(x_j)$ on linearly independent tuples in $\mathrm{supp}(\mu)$ is intended
   (matching the sphere statement). In addition, integrability of $l$ and $\log l$ with respect to
   $\mu$ is tacit on non-compact $\mathbb{R}^n$, and Section 5 applies Lemma 5.3 to a Borel
   measurable embedding built from $\varphi^*$. These are formalized in `ball_barthe_sphere`,
   `ball_barthe_sphere_eq_iff`, `ball_barthe_isotropic_embedding`,
   `ball_barthe_isotropic_embedding_eq_iff`, and `ball_barthe_measurable`, using
   `IsMeasurableIsotropicEmbedding` alongside `IsIsotropicEmbedding`.
2. **Absolute value on $\det T$ in Corollary 4.1 (first)**: In the proof of the first Corollary 4.1
   ($\mathrm{GL}(n)$ invariance), the intermediate set is written $\{x : f^\circ(T x) \ge t\}$
   before rewriting via $(\varphi \circ T)^*(x) = \varphi^*(T^{-t} x)$ to $T^t K_t(f^\circ)$, and
   the Jacobian factor of $x \mapsto T x$ for general $T \in \mathrm{GL}(n)$ is written
   $(\det T)^{-1}$ rather than $|\det T|^{-1}$ (which cancels $|T^t K_t(f^\circ)| = |\det T| \,
   |K_t(f^\circ)|$); formalized with $|\det T|^{-1}$ in
   `volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv` and
   `ennreal_volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv`.
3. **Final line of Lemma 5.1**: After deriving $x_0 \in r \{x : f^\circ(x) \ge t\}$, the final line
   of the proof writes $r K_t(f)$ instead of $r K_t(f^\circ)$ (matching the lemma statement);
   formalized with $K_t(f^\circ)$ in
   `integral_inv_legendreTransform_smul_mem_smul_upperLevelSet`.
4. **Domain and codomain of $\tau$**: Before Eq. `(5.4)`, the text writes
   $\tau : (0, +\infty) \to \mathbb{R}$, whereas Eq. `(5.4)` defines the bijection
   $\tau : \mathbb{R} \to (0, +\infty)$ evaluated at $y \cdot h(x) \in \mathbb{R}$ throughout
   Section 5; formalized as `transportTau : ℝ → ℝ` with
   `range_transportTau : Set.range transportTau = Set.Ioi 0`.
5. **Index and measure-name typos in Lemma 5.3**: In the equality condition of Lemma 5.3, the
   product over $j = 1, \dots, n + 1$ writes $\prod_{j=1}^{n+1} \tau'(y \cdot h(x_i)) = C$ with
   $x_i$ instead of $x_j$ (whereas the proof writes $\prod_{j=1}^{n+1} \tau'(y \cdot h(x_j)) /
   h_i(x_j)$), and the Ball--Barthe equality clause in the proof writes $\mathrm{supp}(\mu)$
   instead of $\mathrm{supp}(\nu)$. Both are formalized with the intended index $x_j$ and support
   $\mathrm{supp}(\nu)$ in `lemma_5_3_sphere_rigidity` and `lemma_5_3_eq_iff`.

## Source & Attribution

- **Title**: *An affine isoperimetric inequality for log-concave functions*
- **Author(s)**: Zengle Zhang, Jiazu Zhou
- **Copyright**: Copyright © 2023 Zengle Zhang, Jiazu Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12413v1 (`arXiv:2310.12413v1`); DOI: https://doi.org/10.1016/j.aam.2025.102956; Advances in Applied Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All declarations reside in `namespace Papers.arxiv_2310_12413` and are re-exported by the
umbrella module `Papers/arxiv_2310_12413.lean`. Every theorem is proved from first principles
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine
`EuclideanSpace ℝ (Fin n)`, Mathlib `MeasureTheory`, and `ConvexBody` carriers, with no custom
axioms or unproved external assumptions:

- **Functional Lutwak--Yang--Zhang ellipsoid (`Section 4`)**: definition of $\Gamma_{-2} f$ for
  integrable log-concave functions $f = e^{-\varphi} \in \mathrm{LC}_n$, $\mathrm{GL}(n)$
  equivariance $\Gamma_{-2}(f \circ T) = (\Gamma_{-2} f) \circ T$, affine invariance of
  $|K_t(f^\circ)| \, J(\Gamma_{-2} f)$, exact identification
  $\Gamma_{-2}(e^{-\|\cdot\|_K^2 / 2}) = e^{-\|\cdot\|_{\Gamma_{-2} K}^2 / 2}$ on origin-interior
  convex bodies via the BV coarea formula, and fixed-point property $\Gamma_{-2} \gamma_n =
  \gamma_n$ for the standard Gaussian.
- **Ball--Barthe determinant inequality and Gaussian-exponential transport (`Sections 3 & 5`)**:
  full proof of the Ball--Barthe inequality on $S^n$ with orthonormal-support equality rigidity,
  properties of the Gaussian tail bijection $\tau : \mathbb{R} \to (0, \infty)$, and the
  dimensional-lift transport inequality (Lemma 5.3) together with its pushforward Dirac-frame
  equality characterization.
- **Functional and geometric LYZ polar inequalities (`Sections 1 & 5`)**:
  - Main functional affine isoperimetric inequality (`functional_lyz_polar_inequality`,
    `functional_lyz_strict_of_polarSupportSup_eq_top`, `functional_lyz_polar_inequality_ennreal`)
    with sharp constant
    $$C_{\mathrm{LYZ}}(n)
      = \frac{8^{n/2} (n + 1)^{(n+1)/2} \Gamma(n/2 + 1) \omega_n}{n! \, n^n}.$$
  - Unconditional polar-simplex rigidity (`isCenteredSimplex_polar_of_functional_lyz_eq`),
    centered-simplex equality (`functional_lyz_eq_of_isCenteredSimplex`), repaired functional
    equality `iff` (`functional_lyz_eq_iff_gauge_of_const_on_support`), and explicit
    radial-splitting counterexample (`functional_lyz_equality_counterexample`) to the unconditional
    converse direction; see [Formalization Notes](#formalization-notes) for details.
  - Classical Lutwak--Yang--Zhang polar inequality (`lyz_polar_inequality`) and its full
    origin-centered simplex equality `iff` (`lyz_polar_eq_iff`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2310_12413.lean` | Umbrella module re-exporting all 12 submodules |
| `Papers/arxiv_2310_12413/Defs.lean` | Core carriers: `IsLCFun`, `IsLogConcavePotential`, `lyzEllipsoidBody`, `legendreTransform`, `polarLogConcave`, `asplundSum`, `surfaceAreaMeasure`, `firstVariation`, `IsCenteredSimplex` |
| `Papers/arxiv_2310_12413/BallBarthe.lean` | Isotropic measures on $S^n$, `sphereMomentMatrix`, Ball--Barthe inequality and orthonormal rigidity |
| `Papers/arxiv_2310_12413/FunctionalPrelims.lean` | Surface-area moment identities, zero barycenter of $\mu_f$, integrability of $\varphi^*$, and positivity of the first variation $\delta J(f, f)$ |
| `Papers/arxiv_2310_12413/LyzEllipsoid.lean` | `lyzExponent`, `functionalLyzEllipsoid`, `lyzMatrix` positive definiteness, $\mathrm{GL}(n)$ equivariance (Property 4.1) and first Corollary 4.1 |
| `Papers/arxiv_2310_12413/GaugeLyz.lean` | Radial layer-cake and Gaussian gauge integrals, Legendre transforms and gradients of Minkowski gauges |
| `Papers/arxiv_2310_12413/PropertyGauge.lean` | BV coarea formula on convex-body gauges, Property 4.2, linear-gauge LYZ exponent, Gaussian fixed point (second Corollary 4.1) |
| `Papers/arxiv_2310_12413/KeyLemmas.lean` | Polar-containments (Lemma 5.1), finiteness remark, Minkowski-gauge PDE rigidity (Lemma 5.2), transport bijection `transportTau` |
| `Papers/arxiv_2310_12413/TransportLemma.lean` | Dimensional-lift transport map `transportMap`, Fréchet derivative, injectivity, Lemma 5.3 inequality |
| `Papers/arxiv_2310_12413/TransportEquality.lean` | Lemma 5.3 equality rigidity on $S^n$ and signed-coordinate counterexample (`lemma_5_3_counterexample_signed`) |
| `Papers/arxiv_2310_12413/CenteredSimplex.lean` | Canonical centered simplex, $\mathrm{GL}(n)$ transitivity, polar duality, exact LYZ volume products |
| `Papers/arxiv_2310_12413/MainTheorem.lean` | Critical polar threshold `criticalPolarLevel`, `functionalLyzLowerBound`, Theorem 5.1 inequality and level-set simplex rigidity |
| `Papers/arxiv_2310_12413/EqualityAndPolar.lean` | Infinite-product and `ℝ≥0∞` Main Theorem, classical LYZ polar inequality & `iff`, repaired functional `iff`, radial-splitting counterexample |

## Source-to-Lean Correspondence

| Paper Item (`Functional-LYZ-Inequality.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Classical LYZ polar inequality Eq. `(1.4)` (Section 1 & Section 5) | `lyzPolarLowerBound`, `lyz_polar_inequality`, `lyz_polar_eq_iff` |
| Main Theorem / Theorem 5.1, Eq. `(1.5)` (Section 1 & Section 5) | `polarSupportSup`, `criticalPolarLevel`, `functionalLyzLowerBound`, `functional_lyz_polar_inequality_of_level`, `functional_lyz_polar_inequality`, `functional_lyz_strict_of_polarSupportSup_eq_top`, `functional_lyz_polar_inequality_ennreal` |
| Main Theorem equality analysis (Section 1 & Section 5) | `functional_lyz_eq_of_isCenteredSimplex`, `isCenteredSimplex_polar_of_functional_lyz_eq`, `functional_lyz_eq_iff_gauge_of_const_on_support`, `radialSplitSimplexPotential`, `functional_lyz_equality_counterexample`, `functional_lyz_equality_counterexample_dim2` |
| Section 2.1 convex bodies, polar bodies, $\Gamma_{-2} K$ | `lyzSupportSq`, `lyzEllipsoidBody`, `gauge_lyzEllipsoidBody_sq`, `lyzEllipsoidBody_mapLinearEquiv`, `polarBody_mapLinearEquiv`, `IsCenteredSimplex` |
| Section 2.2 $\mathrm{LC}_n$, Legendre transform, Asplund sum, $\mu_f$, $\delta J$ | `IsLCFun`, `IsLogConcavePotential`, `totalMass`, `upperLevelSet`, `legendreTransform`, `polarLogConcave`, `asplundSum`, `surfaceAreaMeasure`, `firstVariation`, `integral_id_surfaceAreaMeasure_eq_zero`, `firstVariation_self_pos` |
| Definition 3.1 (isotropic embedding) | `IsIsotropicSphereMeasure`, `IsIsotropicEmbedding`, `IsMeasurableIsotropicEmbedding` |
| Proposition 3.1 (Ball--Barthe inequality) | `ball_barthe_sphere`, `ball_barthe_sphere_eq_iff`, `ball_barthe_isotropic_embedding`, `ball_barthe_isotropic_embedding_eq_iff`, `ball_barthe_measurable` |
| Definition 4.1 (functional LYZ ellipsoid, Eq. `(4.1)`) | `lyzExponent`, `functionalLyzEllipsoid`, `lyzMatrix`, `dotProduct_mulVec_lyzMatrix`, `posDef_lyzMatrix`, `totalMass_functionalLyzEllipsoid` |
| Property 4.1 ($\mathrm{GL}(n)$ equivariance, Eq. `(4.2)`) | `lyzExponent_comp_linearEquiv`, `functionalLyzEllipsoid_comp_linearEquiv` |
| Corollary 4.1 (first, $\mathrm{GL}(n)$ invariance) | `upperLevelSet_polarLogConcave_comp_linearEquiv`, `volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv`, `ennreal_volume_upperLevelSet_polar_mul_totalMass_lyz_comp_linearEquiv` |
| Property 4.2 (quadratic gauge identification) | `lyzExponent_half_gauge_sq`, `functionalLyzEllipsoid_exp_neg_half_gauge_sq`, `lyzExponent_gauge_sub` |
| Corollary 4.1 (second, Gaussian fixed point) | `lyzEllipsoidBody_unitBall`, `functionalLyzEllipsoid_gaussian` |
| Lemma 5.1 & finiteness remark | `integral_inv_legendreTransform_smul_mem_smul_upperLevelSet`, `exists_pos_level_of_finite_legendreTransform` |
| Lemma 5.2 (Minkowski gauge PDE rigidity, Eq. `(5.2)`) | `exists_convexBody_gauge_sub_of_ae_gradient_eq` |
| Transport function $\tau$ (Eq. `(5.4)`) | `transportTau`, `transportTau_integral_eq`, `range_transportTau`, `neg_transportTau_add_log_deriv`, `strictMono_transportTau`, `strictMono_deriv_transportTau` |
| Lemma 5.3 (mass-transport inequality, Eq. `(5.5)`) | `transportMap`, `transportDerivCLM`, `hasFDerivAt_transportMap`, `injective_transportMap`, `lemma_5_3_lintegral`, `lemma_5_3_inequality`, `lemma_5_3_sphere_rigidity`, `lemma_5_3_eq_iff`, `lemma_5_3_counterexample_signed` |
