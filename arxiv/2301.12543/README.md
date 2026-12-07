# Covariant Lyapunov Vectors as Global Solutions of a PDE on the Phase Space (`arXiv:2301.12543v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Massimo Marino and Doriano Brogioli, *"Covariant Lyapunov vectors as global solutions of a partial differential equation on the phase space"* (`arXiv:2301.12543v3`; compiled LaTeX manuscript in `lyapunov.tex` with the same title).

## Source & Attribution

- **Title**: *Covariant Lyapunov vectors as global solutions of a partial differential equation on the phase space*
- **Author(s)**: Massimo Marino, Doriano Brogioli
- **Copyright**: Copyright © 2023 Massimo Marino, Doriano Brogioli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.12543 (`arXiv:2301.12543v3`); DOI: https://doi.org/10.1088/1751-8121/ae1f6d; *J. Phys. A: Math. Theor.* 58, 485203 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

Every definition, theorem, counterexample, and witness in `Papers/arxiv_2301_12543/` lives strictly inside `namespace Papers.arxiv_2301_12543` and is proved completely (`0` `sorry`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all definitions, lemmas, propositions, coordinate specializations, geometric interpretations, and worked examples in Sections 2–8 of `lyapunov.tex` on finite-dimensional smooth Riemannian manifolds (`IsManifold`, `RiemannianBundle`, `IsContMDiffRiemannianBundle`, `TauCeti.flowOf`, `TauCeti.Foliation`, and `MeasureTheory.IsErgodicSemiflow`), together with:

1. **Sharp repaired hypotheses and 7 compiling counterexamples** (see `## Formalization Notes` below): smooth Riemannian counterexamples demonstrating the necessity of the strengthened trajectory-norm regularity in Definition 3.1 / Lemma 4.2 and of the explicit integrability, nondegeneracy, open-set measure-positivity, and linear-independence hypotheses in Lemma 4.3, Propositions 4.4, 4.5, 6.2, 6.3, 7.1, 7.2, 7.3, and the Section 7 logarithmic coefficient identity.
2. **Joint Anosov non-vacuity witness** (`Papers/arxiv_2301_12543/CatSuspension.lean`, `Papers/arxiv_2301_12543/AnosovWitness.lean`): explicit construction of the compact connected 3D Anosov cat-map suspension torus `(CatSuspension, catVectorField, catMeasure)` simultaneously satisfying all hypotheses and conclusions of the main theorems.
3. **Section 8 Hadamard–Gutzwiller geodesic-flow worked example** (`Papers/arxiv_2301_12543/PoincareDisc.lean`, `Papers/arxiv_2301_12543/PoincareAction.lean`, `Papers/arxiv_2301_12543/HadamardGutzwillerGeometry.lean`, `Papers/arxiv_2301_12543/HadamardGutzwiller.lean`): full formalization of the Poincaré-disc Sasaki metric, Cayley $\mathrm{SL}(2,\mathbb{R})$/$\mathrm{PSL}(2,\mathbb{R})$ isometries, compact connected genus-2 commutator-paired regular-octagon quotient manifold `HadamardGutzwiller`, explicit global CLFs `(hgField, hgUnstableField, hgStableField)` with `b = λ = ±1` everywhere, Moore–Mautner geodesic-flow ergodicity, and joint realization of Propositions 6.2 and 7.1–7.3 (`hadamardGutzwiller_section8_joint_witness`).
4. **Illustrative numerical plots**: Figure 1 (`hyperbolic.eps`, lines 360–369) illustrates the Hadamard–Gutzwiller CLVs formalized analytically in Section 8; Figure 2 (`grafico.eps`, lines 393–403) is a leapfrog numerical Poincaré-section illustration of the Hénon–Heiles system and contains no mathematical theorem or formal definition.

---

## Formalization Notes

The compiled LaTeX source `lyapunov.tex` (`arXiv:2301.12543v3`) leaves several regularity, integrability, and geometric nondegeneracy hypotheses tacit. Each is formalized with sharp hypotheses, a compiling smooth Riemannian counterexample showing necessity of the added assumption, and all downstream proofs:

### 1. Smooth Ambient Data and $C^1$ Trajectory-Norm Regularity in Definition 3.1 / Lemma 4.2

- **Source location**: `lyapunov.tex`, Section 3, Definition 3.1 (lines 455–465, specifically line 460) and Section 4, Lemma 4.2 (lines 552–779).
- **Clarification**: Definition 3.1 asks only that $\boldsymbol{v}$ be continuous on $D$ and that $\lVert\boldsymbol{v}(\boldsymbol{x})\rVert$ be "differentiable", while Lemma 4.2 applies the Fundamental Theorem of Calculus to $\frac{\mathrm{d}}{\mathrm{d}t}\ln\lVert\boldsymbol{v}(\Phi_t(\boldsymbol{x}_0))\rVert = -b(\Phi_t(\boldsymbol{x}_0))$ (Cauchy integral identity, Eq. (19)). In Lean, bare pointwise differentiability of $t \mapsto \lVert\boldsymbol{v}(\Phi_t(\boldsymbol{x}_0))\rVert$ does not guarantee Lebesgue/interval integrability of its derivative, so `IsCovariantLyapunovField` requires `ContDiff ℝ 1 (fun t ↦ ‖v (TauCeti.flowOf F t x)‖)` for all `x ∈ D` (and ambient manifolds, Riemannian metrics, and flow generators `F` are taken smooth, `C^∞`).
- **Compiling counterexample** (`Papers/arxiv_2301_12543/TrajectoryNormCounterexample.lean`):
  On `Euc1` ($\mathbb{R}^1$) with constant unit field `unitConstField` ($x \mapsto e_1$) and continuous field `oscCLF` having positive bounded everywhere-differentiable oscillatory norm `oscNorm t = 3 + t²/(1+t²) sin(1/t²)` (with `oscNorm 0 = 3`):
  - `differentiable_norm_flowOf_oscCLF`: `t ↦ ‖oscCLF (flowOf unitConstField t x)‖` is everywhere differentiable on `ℝ`;
  - `isCovariantLyapunovVector_oscCLF` and `isNondegenerateLyapunovExponentOn_unitConstField_zero`: `oscCLF` is everywhere a CLV with nondegenerate exponent `0`;
  - `not_intervalIntegrable_clfExponentField_oscCLF` and `log_clfTrajectoryRatio_oscCLF_ne_neg_integral`: `clfExponentField` fails `IntervalIntegrable` on `[0, 1]` (so Eq. (19) fails to exist as a Lebesgue/Bochner integral, holding classically only as an improper Riemann / Henstock–Kurzweil integral), and `log_clfTrajectoryRatio_oscCLF_ne_neg_integral` records the resulting Lean totalized Bochner-integral inequality (`intervalIntegral.integral_undef = 0`, giving `ln a(1) > 0 ≠ 0`).
- **Downstream preservation**: `Defs.lean` (`IsCovariantLyapunovField.normalizeVectorField`) and `FlowLieDeriv.lean` / `GlobalEquation.lean` (`hasFlowLieDerivAt_clfExponentField`, `log_clfTrajectoryRatio_eq_neg_integral`) establish the full Lemma 4.2–7.3 chain under `ContDiff ℝ 1` trajectory-norm regularity.

### 2. Integrability of $\mathcal{L}_{\boldsymbol{F}} c$ in Lemma 4.3

- **Source location**: `lyapunov.tex`, Section 4, Lemma 4.3 (lines 782–792; proof lines 793–822).
- **Clarification**: Lemma 4.3 assumes only that $c$ is differentiable and $\mu$-integrable under a $\mu$-preserving flow generated by $\boldsymbol{F}$, and differentiates $t \mapsto \int_X c(\Phi_t(\boldsymbol{x}))\,\mathrm{d}\mu(\boldsymbol{x})$ under the integral sign at $t = 0$ to conclude $\int_X \mathcal{L}_{\boldsymbol{F}} c(\boldsymbol{x})\,\mathrm{d}\mu(\boldsymbol{x}) = 0$. On noncompact manifolds, differentiability and $c \in L^1(\mu)$ do not guarantee $\mathcal{L}_{\boldsymbol{F}} c \in L^1(\mu)$, nor can $\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0}$ be interchanged with $\int_X \mathrm{d}\mu$ without an integrable domination / $L^1(\mu)$ bound on $\mathcal{L}_{\boldsymbol{F}} c$.
- **Compiling counterexample** (`Papers/arxiv_2301_12543/Counterexamples.lean`):
  On the smooth connected two-dimensional Riemannian cylinder `CauchyCylinder` ($\mathbb{R} \times \mathbb{R}/\mathbb{Z}$) with the Cauchy-weighted probability measure `cauchyCylinderMeasure` ($\mathrm{d}\mu(r,\theta) = \frac{1}{\pi(1+r^2)}\,\mathrm{d}r\,\mathrm{d}\theta$), complete smooth shear vector field `cauchyShearField` ($(r,\theta) \mapsto (0, r^2)$), and bounded smooth scalar `cauchySinScalar` ($(r,\theta) \mapsto \sin(2\pi\theta)$):
  - `isProbabilityMeasure_cauchyCylinderMeasure` and `isOpenPosMeasure_cauchyCylinderMeasure`: $\mu$ is a strictly positive probability measure;
  - `isCompleteVectorField_cauchyShearField` and `measurePreserving_flowOf_cauchyShearField`: the flow preserves $\mu$;
  - `contMDiff_cauchySinScalar` and `integrable_cauchySinScalar`: $c$ is $C^\infty$ and $\mu$-integrable;
  - `not_integrable_flowScalarLieDeriv_cauchySinScalar`: $\mathcal{L}_{\boldsymbol{F}} c(r,\theta) = 2\pi r^2\cos(2\pi\theta)$ fails to belong to $L^1(\mu)$ ($\int_{\mathbb{R}} \frac{r^2}{\pi(1+r^2)}\,\mathrm{d}r = \infty$).
- **Repaired theorems** (`Papers/arxiv_2301_12543/GlobalEquation.lean`):
  - `integral_flowScalarLieDeriv_eq_zero_of_invariant` and `integral_flowScalarLieDeriv_eq_zero` add `Integrable (flowScalarLieDeriv F c) μ`.
  - `integral_flowScalarLieDeriv_eq_zero_of_compactSpace` proves unconditionally (for $C^1$ scalar fields $c$) that on compact manifolds with a finite invariant measure both `Integrable (flowScalarLieDeriv F c) μ` and $\int_X \mathcal{L}_{\boldsymbol{F}} c\,\mathrm{d}\mu = 0$ hold.

### 3. Integrability of $\mathcal{L}_{\boldsymbol{F}} \ln \lVert \boldsymbol{v} \rVert$ and $b$ in Propositions 4.4, 4.5, 6.3, and Section 7

- **Source locations**:
  - `lyapunov.tex`, Section 4, Proposition 4.4 (lines 830–854; proof lines 856–890);
  - `lyapunov.tex`, Section 4, Proposition 4.5 (lines 899–921; proof lines 940–1013);
  - `lyapunov.tex`, Section 6, Proposition 6.3 (lines 1346–1366; proof lines 1367–1378);
  - `lyapunov.tex`, Section 7, logarithmic coefficient identity Eq. (66) (lines 1545–1564; Eq. (66) at line 1548).
- **Clarification**: Each statement assumes $\ln\lVert\boldsymbol{v}\rVert \in L^1(\mu)$ (and Proposition 4.5 also assumes $c = b + \mathcal{L}_{\boldsymbol{F}}\ln\lVert\boldsymbol{v}\rVert \in L^1(\mu)$, while Proposition 6.3 takes $X$ compact and $D \subseteq X$ with $\mu(D) = \mu(X)$), and then applies Lemma 4.3 to $\ln\lVert\boldsymbol{v}\rVert$ (or $\ln|c_{\bar i}| = -\ln\lVert\boldsymbol{v}_{\bar i}\rVert$) to conclude $\langle b \rangle = \langle c \rangle = \lambda$ (and $\int_X \mathcal{L}_{\boldsymbol{F}}\ln|c_{\bar i}|\,\mathrm{d}\mu = 0$). Even when $X$ is compact and $\mu(D) = \mu(X)$, if $D \subsetneq X$ then $\ln\lVert\boldsymbol{v}\rVert$ can belong to $L^\infty(X) \subset L^1(\mu)$ while oscillating rapidly near $X \setminus D$, causing $b$ and $\mathcal{L}_{\boldsymbol{F}}\ln\lVert\boldsymbol{v}\rVert$ to fail $L^1(\mu)$-integrability. (Similarly, Proposition 4.4 on noncompact manifolds requires integrability of $c = \mathrm{clfExponentField}(I, F, \mathrm{normalizeVectorField}(v))$ or $b$, together with $\mathcal{L}_{\boldsymbol{F}}\ln\lVert\boldsymbol{v}\rVert \in L^1(\mu)$.)
- **Compiling counterexample** (`Papers/arxiv_2301_12543/Counterexamples.lean`):
  On the compact connected 3D Anosov cat-map suspension torus `CatSuspension` (`CatSuspension.lean`) with ergodic Haar probability measure `catMeasure`, full-measure flow-invariant open domain `catNonzeroDomain = catZeroOrbitSetᶜ`, bounded potential `catOscPotential` (`abs_catOscPotential_le_one`), and smooth CLF `catGaugeCounterField := Real.exp (catOscPotential z) • catUnstableField z` on `catNonzeroDomain`:
  - `isCovariantLyapunovField_catGaugeCounterField` and `isNondegenerateLyapunovExponentOn_catNonzeroDomain`: `catGaugeCounterField` is a smooth CLF on `catNonzeroDomain` with nondegenerate exponent `catLyapunovExp > 0`;
  - `integrable_log_norm_catGaugeCounterField`: $\ln\lVert\boldsymbol{v}\rVert = \mathrm{catOscPotential} \in L^\infty(\mu) \subset L^1(\mu)$;
  - `hasFlowLieDerivAt_catGaugeCounterField`: $\mathcal{L}_{\boldsymbol{F}}\boldsymbol{v} + b\boldsymbol{v} = 0$ holds on `catNonzeroDomain` with $b = \lambda - \mathcal{L}_{\boldsymbol{F}}(\mathrm{catOscPotential})$ and $c = \lambda \in L^1(\mu)$;
  - `not_integrable_of_hasFlowLieDerivAt_catGaugeCounterField`: every scalar $b$ solving $\mathcal{L}_{\boldsymbol{F}}\boldsymbol{v} + b\boldsymbol{v} = 0$ on `catNonzeroDomain` fails to be `catMeasure`-integrable when $D \subsetneq X$.
- **Repaired theorems**:
  - `prop_global_equation_average`, `prop_global_equation_average_of_integrable`, and `prop_clf_of_global_equation` (`Papers/arxiv_2301_12543/GlobalEquation.lean`) explicitly assume `Integrable (flowScalarLieDeriv F (fun x ↦ Real.log ‖v x‖)) μ` (and `c` or `b` integrability where needed).
  - `prop_clf_of_global_equation_of_compactSpace` (`Papers/arxiv_2301_12543/NormalizedField.lean`) retains `Integrable (flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖)) μ` for the $\langle b \rangle = \langle c \rangle$ conclusion on proper subdomains $D \subsetneq X$, while `prop_clf_of_global_equation_of_compactSpace_univ` proves the claim unconditionally when $D = X$ and $\lVert\boldsymbol{v}\rVert$ is $C^1$ globally on compact $X$.
  - `eq_foliation_ci`, `eq_foliation_ci_of_hasFlowLieDerivAt`, and `eq_foliation_ci_of_foliation` (`Papers/arxiv_2301_12543/FoliationCompactConverse.lean`) state the pointwise identities unconditionally on $D$ and guard the phase-space average conclusions with the integrability hypotheses on $\beta$, $\ln\lVert\boldsymbol{v}\rVert$, and $\mathcal{L}_{\boldsymbol{F}}\ln\lVert\boldsymbol{v}\rVert$.

### 4. Noncompact Integrability in Proposition 6.2 (Eq. (46))

- **Source location**: `lyapunov.tex`, Section 6, Proposition 6.2 (Eq. (46), lines 1209–1222; proof lines 1224–1239; upper bound lines 1246–1297).
- **Clarification**: Proposition 6.2 assumes $\mu(X) < \infty$ (without compactness of $X$ or integrability of $\lVert\mathcal{L}_{\boldsymbol{F}} g\rVert$ or the Rayleigh quotient) and asserts $\lambda = \frac{1}{\mu(X)}\int_X \mathrm{d}\mu\,\frac{v^\mu(\mathcal{L}_{\boldsymbol{F}} g_{\mu\nu})v^\nu}{2\lVert\boldsymbol{v}\rVert^2}$. Applying Birkhoff's ergodic theorem to $c = \frac{v^\mu(\mathcal{L}_{\boldsymbol{F}} g_{\mu\nu})v^\nu}{2\lVert\boldsymbol{v}\rVert^2}$ on noncompact manifolds requires $c \in L^1(\mu)$.
- **Compiling counterexample** (`Papers/arxiv_2301_12543/MetricConverseCounterexamples.lean`):
  On the noncompact smooth Riemannian manifold `CatNonzeroConf` formed by equipping `catNonzeroOpen` ($\mathrm{CatSuspension} \setminus \mathrm{catZeroOrbitSet}$) with the conformally rescaled metric $g_{\mathrm{conf}} = e^{2\,\mathrm{catOscPotential}} g_{\mathrm{cat}}$, ergodic probability measure `catConfMeasure`, and vector fields `catConfField`, `catConfUnstableField`:
  - `not_compactSpace_catNonzeroConf`, `isProbabilityMeasure_catConfMeasure`, `isOpenPosMeasure_catConfMeasure`, `isCompleteVectorField_catConfField`, `measurePreserving_flowOf_catConfField`, `isErgodicSemiflow_flowOf_catConfField`: all noncompact hypotheses of Proposition 6.2 hold;
  - `isCovariantLyapunovField_catConfUnstableField` and `isNondegenerateLyapunovExponentOn_catConfField`: `catConfUnstableField` is a global $C^\infty$ CLF on `CatNonzeroConf` with nondegenerate Lyapunov exponent `catLyapunovExp > 0`;
  - `not_integrable_metricLieDeriv_div_catConfUnstableField` and `integral_metricLieDeriv_div_catConfUnstableField_ne`: the Rayleigh quotient equals $\mathrm{catLyapunovExp} + \mathcal{L}_{\boldsymbol{F}}(\mathrm{catOscPotential})$, which is not `catConfMeasure`-integrable, and its totalized integral average gives `0 ≠ catLyapunovExp`.
- **Repaired theorems** (`Papers/arxiv_2301_12543/NormalizedField.lean`):
  - `prop_lyapunov_exponent_integral` assumes integrability of the Rayleigh quotient;
  - `prop_lyapunov_exponent_integral_of_hilbertSchmidt` and `abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm` derive it from `Integrable (fun x ↦ hilbertSchmidtNorm (metricLieDeriv I F x)) μ`;
  - `prop_lyapunov_exponent_integral_of_compactSpace` and `abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm_of_compactSpace` prove Proposition 6.2 and the Hilbert–Schmidt upper bound unconditionally on compact manifolds.

### 5. Nondegeneracy Hypothesis in Proposition 7.1

- **Source location**: `lyapunov.tex`, Section 7, Proposition 7.1 (lines 1413–1421; proof lines 1423–1429).
- **Clarification**: Proposition 7.1 asks only that $\boldsymbol{v}(\boldsymbol{x})$ be a differentiable CLF linearly independent of $\boldsymbol{F}$ on $D$, leaving tacit that the Lyapunov exponent $\lambda$ of $\boldsymbol{v}$ is nondegenerate. When $\lambda$ has multiplicity $\ge 2$, a differentiable CLF $\boldsymbol{v}$ need not satisfy $\mathcal{L}_{\boldsymbol{F}}\boldsymbol{v} + b\boldsymbol{v} = 0$, so $(\boldsymbol{F}, \boldsymbol{v})$ need not be involutive and need not generate a 2-dimensional regular foliation.
- **Compiling counterexample** (`Papers/arxiv_2301_12543/MetricConverseCounterexamples.lean`):
  On `Euc3` ($\mathbb{R}^3$), define `degExpField` $(x_0, x_1, x_2) \mapsto (1, x_1, x_2)$ (whose Lyapunov exponent $1$ has multiplicity $2$ everywhere) and `degExpCLF` $(x_0, x_1, x_2) \mapsto (0, \cos x_0, \sin x_0)$:
  - `isCompleteVectorField_degExpField`, `isCovariantLyapunovField_degExpCLF`, `linearIndependent_degExpField_degExpCLF`: `degExpCLF` is a $C^\infty$ CLF on `Euc3` with exponent $1$, everywhere linearly independent of `degExpField`;
  - `not_isNondegenerateLyapunovExponentOn_degExpField`: the exponent $1$ is degenerate;
  - `mlieBracket_degExpField_degExpCLF_not_mem`, `not_isInvolutiveDistribution_degExpDistribution`, `isEmpty_foliation_degExpDistribution`, and `not_forall_exists_integralManifold_degExpDistribution`: $[\boldsymbol{F}, \boldsymbol{v}]_{\boldsymbol{x}} = (0, -\sin x_0 - \cos x_0, \cos x_0 - \sin x_0)$ never lies in $\mathrm{span}(\boldsymbol{F}(\boldsymbol{x}), \boldsymbol{v}(\boldsymbol{x}))$, so `degExpDistribution` is nowhere involutive and admits no $C^m$ foliation (for any $m \ge 1$) or covering family of $C^m$ ($m \ge 2$) 2-dimensional integral manifolds.
- **Repaired theorems** (`Papers/arxiv_2301_12543/Foliation.lean`):
  `mlieBracket_clf_mem_span`, `clfFoliation`, and `prop_clf_generates_foliation` explicitly include `IsNondegenerateLyapunovExponentOn I F (U : Set X) lam`.

### 6. Strict Positivity of $\mu$ and Linear Independence of $(\boldsymbol{F}, \boldsymbol{v}_1, \dots, \boldsymbol{v}_{n-1})$ in Propositions 7.2 & 7.3

- **Source locations**:
  - `lyapunov.tex`, Section 7, Proposition 7.2 (lines 1442–1458; proof lines 1460–1543);
  - `lyapunov.tex`, Section 7, Proposition 7.3 (lines 1569–1582; proof lines 1584–1589).
- **Clarification**: Proposition 7.2 explicitly states at lines 1443–1449 that $\mu$ is a finite positive measure and $\lVert\mathcal{L}_{\boldsymbol{F}} g\rVert \in L^1(\mu)$, while two geometric/measure hypotheses used in its proof (and inherited by Proposition 7.3) are left tacit in the formal statements:
  1. **Strict positivity of $\mu$ on nonempty open sets** (`μ.IsOpenPosMeasure`), so that $\mu$-a.e. agreement on an invariant domain forces global equality on every nonempty open set (rather than only non-negativity as a positive Borel measure).
  2. **Pointwise linear independence of $(\boldsymbol{F}, \boldsymbol{v}_1, \dots, \boldsymbol{v}_{n-1})$** (invoked directly in the proof at lines 1503–1505). Pairwise distinct nonzero exponents $\lambda_i$ imply linear independence when $\boldsymbol{F}$ is a $0$-CLF.
- **Compiling counterexamples** (`Papers/arxiv_2301_12543/FoliationMeasureCounterexamples.lean`):
  1. **Missing `μ.IsOpenPosMeasure` (`TwoCat`)**: On `TwoCat := CatSuspension ⊕ CatSuspension` with `twoCatMeasure` supported solely on `inl`, `isErgodicSemiflow_flowOf_twoCatField`, `not_isOpenPosMeasure_twoCatMeasure`, `flowOf_twoCatField_mem_leaf`, and `twoCatSplitFoliation_ne_span` exhibit an invariant foliation containing all trajectories while differing globally from every $\mathrm{span}(\boldsymbol{F}, \boldsymbol{v}_i)$.
  2. **Missing linear independence on a connected compact manifold (`CatSuspension`)**: With `isOpenPosMeasure_catMeasure` and duplicate nondegenerate CLFs `![catUnstableField, catUnstableField]`, `not_linearIndependent_dupCLFs` and `catWeakStableFoliation_ne_span_dupCLFs` show `catWeakStableFoliation` disagrees everywhere with $\mathrm{span}(\mathrm{catVectorField}, \mathrm{catUnstableField})$.
- **Repaired theorems**:
  - `prop_foliation_is_clf_foliation`, `prop_foliation_is_clf_foliation_sliceChart`, and `prop_foliation_is_clf_foliation_univ` (`Papers/arxiv_2301_12543/FoliationConverse.lean`), together with `prop_foliation_is_clf_foliation_of_compactSpace` and `prop_foliation_is_clf_foliation_of_compactSpace_univ` (`Papers/arxiv_2301_12543/FoliationCompactConverse.lean`), explicitly require `[μ.IsOpenPosMeasure]` and `hli : ∀ x ∈ U, LinearIndependent ℝ (Fin.cons (F x) (fun i ↦ v i x))`.
  - The `_of_distinct_le` variants derive `hli` automatically from `IsCovariantLyapunovField I F U F 0` (or `∀ x, F x ≠ 0` on compact `X`), `Function.Injective lam`, and `∀ i, lam i ≠ 0`.

### 7. Section 8 Hadamard–Gutzwiller Geodesic-Flow Realization

- **Source location**: `lyapunov.tex`, Section 8 (lines 1605–1676).
- **Formalization** (`PoincareDisc.lean`, `PoincareAction.lean`, `HadamardGutzwillerGeometry.lean`, `HadamardGutzwiller.lean`):
  - Constructs the unit tangent bundle `PoincareDiscUTB = D × (ℝ / 2πℤ)` with the Sasaki metric induced by $\mathrm{d}s = \frac{2}{1 - |z|^2}|\mathrm{d}z|$ and the three explicit vector fields `poincareGeodesicField` ($\boldsymbol{F}$), `poincareUnstableField` ($\boldsymbol{v}_+$), and `poincareStableField` ($\boldsymbol{v}_-$) from Section 8.
  - Proves $\mathrm{SL}(2,\mathbb{R})$/$\mathrm{PSL}(2,\mathbb{R})$ Cayley $\mathrm{SU}(1,1)$ Möbius isometries preserving the Sasaki metric and equivariantly preserving $(\boldsymbol{F}, \boldsymbol{v}_+, \boldsymbol{v}_-)$, establishing completeness of `poincareGeodesicField` and identifying its flow with right multiplication by `Dynamics.sl2Geodesic (t / 2)` via `poincareOrbitMap`.
  - Quotients by the torsion-free cocompact genus-2 Fuchsian group `hgSurfaceGroup = TopologicalSpace.hyperbolicSurfaceGroup 2 le_rfl` (`CommPolygonQuotient 2 ≃ₜ HyperbolicSurface 2 le_rfl`) to obtain the compact connected 3-manifold `HadamardGutzwiller`, global smooth CLF frame `(hgField, hgUnstableField, hgStableField)` with `b = λ = ±1` everywhere, homogeneous identification `hgHomeoSLQuot : SL(2, ℝ) ⧸ hgSLSubgroup ≃ₜ HadamardGutzwiller`, Haar-induced ergodic probability measure `hgMeasure` via Moore–Mautner (`isErgodicSemiflow_flowOf_hgField`), and the joint Section 8 witness `hadamardGutzwiller_section8_joint_witness`.
  - **Model-surface pairing clarification**: `.source/lyapunov.tex` (lines 1639–1641; Section 3, lines 376–377) obtains the genus-2 surface by identifying opposite sides (`0 ↔ 4, 1 ↔ 5, 2 ↔ 6, 3 ↔ 7`, the Bolza surface) of a regular hyperbolic octagon, whereas `hgSurfaceGroup = TopologicalSpace.hyperbolicSurfaceGroup 2 le_rfl` uses PaperLib's canonical commutator side-pairings (`0 ↔ 2, 1 ↔ 3, 4 ↔ 6, 5 ↔ 7`), yielding a non-isometric genus-2 hyperbolic surface in moduli space. Because the Sasaki metric and `(poincareGeodesicField, poincareUnstableField, poincareStableField)` are $\mathrm{PSL}(2,\mathbb{R})$-equivariant, the quotient manifold, global CLF PDE (`b = λ = ±1`), and Moore–Mautner geodesic-flow ergodicity apply identically to any compact genus-2 hyperbolic quotient.

---

## Module Map

| Module | Contents |
| :--- | :--- |
| [`MetricCalculus.lean`](Papers/arxiv_2301_12543/MetricCalculus.lean) | Basis-independent Hilbert–Schmidt norm of bilinear forms, Riemannian metric Lie derivative $\mathcal{L}_{\boldsymbol{F}} g$, inner-product time derivatives along linearized flows, and Euclidean formulas. |
| [`Defs.lean`](Papers/arxiv_2301_12543/Defs.lean) | Flow invariance, covariant Lyapunov vectors (`IsCovariantLyapunovVector`), distinct-exponent linear independence, metric invariance, nondegenerate exponents, and continuous CLFs (`IsCovariantLyapunovField`). |
| [`FlowLieDeriv.lean`](Papers/arxiv_2301_12543/FlowLieDeriv.lean) | Flow pullbacks, trajectory and scalar Lie derivatives along `TauCeti.flowOf`, Lie-bracket/commutator equivalence, normed-space variational ODE, Lemma 4.1, and Section 5 gauge transformations. |
| [`GlobalEquation.lean`](Papers/arxiv_2301_12543/GlobalEquation.lean) | Lemma 4.2, repaired Lemma 4.3 (`integral_flowScalarLieDeriv_eq_zero*`), two-sided continuous-time Birkhoff ergodic theorem, Propositions 4.4–4.5, gauge average invariance, and $\boldsymbol{F}$ as a $0$-CLF. |
| [`NormalizedField.lean`](Papers/arxiv_2301_12543/NormalizedField.lean) | Proposition 6.1 (`prop_normalized_clf_equation`), Proposition 6.2 integral formulas and Hilbert–Schmidt upper bounds, Euclidean specializations, and compact Proposition 6.3. |
| [`Foliation.lean`](Papers/arxiv_2301_12543/Foliation.lean) | Open-submanifold vector field restriction and zero-extension, flat-chart/leaf bridges, and Proposition 7.1 (`clfFoliation`, `prop_clf_generates_foliation`). |
| [`FoliationTangency.lean`](Papers/arxiv_2301_12543/FoliationTangency.lean) | Leaf-containment tangency of $\boldsymbol{F}$ and linearized-flow invariance of the foliation distribution. |
| [`FoliationLineSlope.lean`](Papers/arxiv_2301_12543/FoliationLineSlope.lean) | 1-dimensional intersection bundle, unit generator `foliationLineUnitVector`, and continuous PDE slope `foliationLineBeta`. |
| [`FoliationConverse.lean`](Papers/arxiv_2301_12543/FoliationConverse.lean) | Proposition 7.2 converse foliation-to-CLF identification (`prop_foliation_is_clf_foliation*`). |
| [`FoliationCompactConverse.lean`](Papers/arxiv_2301_12543/FoliationCompactConverse.lean) | Section 7 logarithmic coefficient identity (`eq_foliation_ci*`), global `0`-CLF on compact manifolds, and compact Proposition 7.3 (`prop_foliation_is_clf_foliation_of_compactSpace*`). |
| [`CatSuspension.lean`](Papers/arxiv_2301_12543/CatSuspension.lean) | 3D Anosov cat-map suspension torus `CatSuspension`, Sol-adapted metric, orthonormal eigenframe `(catVectorField, catUnstableField, catStableField)`, weak foliations, and ergodic Haar measure `catMeasure`. |
| [`TrajectoryNormCounterexample.lean`](Papers/arxiv_2301_12543/TrajectoryNormCounterexample.lean) | Counterexample (`oscCLF` on `Euc1`) showing failure of `IntervalIntegrable` and Eq. (19) in Lemma 4.2 under bare trajectory-norm differentiability (`lyapunov.tex`, line 460). |
| [`Counterexamples.lean`](Papers/arxiv_2301_12543/Counterexamples.lean) | Counterexamples on `CauchyCylinder` (Lemma 4.3) and `catGaugeCounterField` on `catNonzeroDomain` (Propositions 4.4, 4.5, 6.3, and the Section 7 logarithmic identity). |
| [`MetricConverseCounterexamples.lean`](Papers/arxiv_2301_12543/MetricConverseCounterexamples.lean) | Counterexamples on noncompact `CatNonzeroConf` (Proposition 6.2) and degenerate-exponent `Euc3` (Proposition 7.1). |
| [`FoliationMeasureCounterexamples.lean`](Papers/arxiv_2301_12543/FoliationMeasureCounterexamples.lean) | Counterexamples on disconnected `TwoCat` (missing `IsOpenPosMeasure`) and duplicate CLFs on `CatSuspension` (missing linear independence) for Propositions 7.2–7.3. |
| [`AnosovWitness.lean`](Papers/arxiv_2301_12543/AnosovWitness.lean) | Joint non-vacuity witnesses verifying all main theorems simultaneously on `CatSuspension` (`catSuspension_anosov_joint_witness`). |
| [`PoincareDisc.lean`](Papers/arxiv_2301_12543/PoincareDisc.lean) | Section 8 Poincaré-disc unit tangent bundle `PoincareDiscUTB`, Sasaki metric, explicit vector fields `(poincareGeodesicField, poincareUnstableField, poincareStableField)`, norms, and Lie brackets. |
| [`PoincareAction.lean`](Papers/arxiv_2301_12543/PoincareAction.lean) | Smooth $\mathrm{SL}(2,\mathbb{R})$ / $\mathrm{PSL}(2,\mathbb{R})$ Cayley isometric actions on `PoincareDiscUTB`, flow completeness, and `poincareOrbitMap` geodesic identification. |
| [`HadamardGutzwillerGeometry.lean`](Papers/arxiv_2301_12543/HadamardGutzwillerGeometry.lean) | Genus-2 commutator-paired regular-octagon quotient manifold `HadamardGutzwiller`, descended global CLF frame `(hgField, hgUnstableField, hgStableField)`, PDEs with `b = λ = ±1`, and nondegenerate exponents. |
| [`HadamardGutzwiller.lean`](Papers/arxiv_2301_12543/HadamardGutzwiller.lean) | Homogeneous homeomorphism `SL(2, ℝ) ⧸ hgSLSubgroup ≃ₜ HadamardGutzwiller`, Haar probability measure `hgMeasure`, Moore–Mautner ergodicity, and joint Section 8 witness `hadamardGutzwiller_section8_joint_witness`. |

---

## Theorem Correspondence

| Source Reference (`lyapunov.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Sec. 2, Def. 2.1 (Eq. (7), L297–308) | `IsCovariantLyapunovVector`, `IsCovariantLyapunovVector.mfderiv_flowOf`, `isFlowInvariant_setOf_exists_isCovariantLyapunovVector` | Formalized |
| Sec. 2, multiplicity / Oseledets splitting & metric independence (L310–337) | `linearIndependent_of_isCovariantLyapunovVector`, `IsNondegenerateLyapunovExponentOn`, `nondegenerateCLVSubmodule`, `finrank_nondegenerateCLVSubmodule`, `isCovariantLyapunovVector_withMetric_iff`, `isCovariantLyapunovVector_withMetric_iff_of_compactSpace` | Formalized |
| Sec. 3, Def. 3.1 (Eq. (28), L455–490, L768–774) | `IsCovariantLyapunovField`, `normalizeVectorField`, `IsCovariantLyapunovField.normalizeVectorField`; counterexample `not_intervalIntegrable_clfExponentField_oscCLF` | Repaired (see `## Formalization Notes` §1) |
| Sec. 4, Lemma 4.1 (Eqs. (9)–(12), L504–545) | `lemma_trajectory_gauge`, `hasFlowLieDerivAt_smul_gauge`, `hasFlowLieDerivAt_normalizeVectorField`, `tendsto_timeAverage_gauge_iff_atTop`, `tendsto_timeAverage_gauge_iff_atBot` | Formalized |
| Sec. 4, Lemma 4.2 (Eqs. (13)–(14), (22)–(23), L552–779) | `clfTrajectoryRatio`, `clfExponentField`, `flowPullback_eq_clfTrajectoryRatio_smul`, `hasFlowLieDerivAt_clfExponentField`, `eq_clfExponentField_of_hasFlowLieDerivAt`, `mlieBracket_eq_clfExponentField_smul`, `hasFlowLieDerivAt_commutator_iff`, `tendsto_timeAverage_clfExponentField_atTop`, `tendsto_timeAverage_clfExponentField_atBot`; counterexample `log_clfTrajectoryRatio_oscCLF_ne_neg_integral` | Repaired (see `## Formalization Notes` §1) |
| Sec. 4, Lemma 4.3 (L782–822) | `integral_flowScalarLieDeriv_eq_zero_of_invariant`, `integral_flowScalarLieDeriv_eq_zero`, `integral_flowScalarLieDeriv_eq_zero_of_compactSpace`; counterexample `not_integrable_flowScalarLieDeriv_cauchySinScalar` | Repaired (see `## Formalization Notes` §2) |
| Sec. 4, Prop. 4.4 (Eqs. (31)–(32), L830–890) | `prop_global_equation_average_normalized`, `prop_global_equation_average`, `prop_global_equation_average_of_integrable`, `integrable_log_norm_of_bdd`; counterexample `not_integrable_of_hasFlowLieDerivAt_catGaugeCounterField` | Repaired (see `## Formalization Notes` §3) |
| Sec. 4, Prop. 4.5 (Eq. (36), L899–1013) | `prop_clf_of_global_equation`; counterexample `not_integrable_of_hasFlowLieDerivAt_catGaugeCounterField` | Repaired (see `## Formalization Notes` §3) |
| Sec. 5, Gauge invariance (Eq. (41), L1044–1135) | `hasFlowLieDerivAt_exp_smul_gauge`, `average_gauge_transformed_eq` | Formalized |
| Sec. 6, Prop. 6.1 (Eqs. (44)–(45), (50), L1150–1204) | `hasDerivAt_norm_sq_flowOf_of_hasFlowLieDerivAt`, `eq_half_metricLieDeriv_of_hasFlowLieDerivAt_unit_on`, `prop_normalized_clf_equation`, `abs_half_metricLieDeriv_self_le` | Formalized |
| Sec. 6, Prop. 6.2 & upper bound (Eqs. (46), (51), L1209–1336) | `prop_lyapunov_exponent_integral`, `prop_lyapunov_exponent_integral_of_hilbertSchmidt`, `prop_lyapunov_exponent_integral_of_compactSpace`, `abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm`, `abs_lyapunov_exponent_le_integral_hilbertSchmidtNorm_of_compactSpace`, `clfExponentField_euclideanSpace_unit`, `lyapunov_exponent_integral_euclideanSpace`, `abs_lyapunov_exponent_le_euclideanSpace`; counterexamples on `CatNonzeroConf` | Repaired (see `## Formalization Notes` §4) |
| Sec. 6, Prop. 6.3 (L1346–1378) | `prop_clf_of_global_equation_of_compactSpace`, `prop_clf_of_global_equation_of_compactSpace_univ`; counterexample `not_integrable_of_hasFlowLieDerivAt_catGaugeCounterField` | Repaired (see `## Formalization Notes` §3) |
| Sec. 7, $\boldsymbol{F}$ as $0$-CLF (L1395–1401) | `exists_isCovariantLyapunovField_self_zero`, `exists_isCovariantLyapunovField_self_zero_of_compactSpace`, `isCovariantLyapunovField_self_zero_of_compactSpace_univ` | Formalized |
| Sec. 7, Prop. 7.1 (L1413–1429) | `mlieBracket_clf_mem_span`, `clfFoliation`, `sameLeaf_clfFoliation_flowOf`, `exists_isIntegralManifold_clfFoliation`, `prop_clf_generates_foliation`; counterexamples on `Euc3` | Repaired (see `## Formalization Notes` §5) |
| Sec. 7, Prop. 7.2 (L1442–1543) | `prop_foliation_is_clf_foliation`, `prop_foliation_is_clf_foliation_sliceChart`, `prop_foliation_is_clf_foliation_of_distinct_le`, `prop_foliation_is_clf_foliation_univ`, `prop_foliation_is_clf_foliation_univ_of_distinct_le`; counterexamples on `TwoCat` and `CatSuspension` | Repaired (see `## Formalization Notes` §6) |
| Sec. 7, Log coefficient identity (Eq. (66), L1545–1564) | `eq_foliation_ci`, `eq_foliation_ci_of_hasFlowLieDerivAt`, `eq_foliation_ci_of_foliation`; counterexample `not_integrable_of_hasFlowLieDerivAt_catGaugeCounterField` | Repaired (see `## Formalization Notes` §3) |
| Sec. 7, Prop. 7.3 (L1569–1589) | `prop_foliation_is_clf_foliation_of_compactSpace`, `prop_foliation_is_clf_foliation_of_compactSpace_of_distinct_le`, `prop_foliation_is_clf_foliation_of_compactSpace_univ`, `prop_foliation_is_clf_foliation_of_compactSpace_univ_of_distinct_le`; counterexamples on `TwoCat` and `CatSuspension` | Repaired (see `## Formalization Notes` §6) |
| Sec. 8, Hadamard–Gutzwiller geodesic flow (L1605–1676) | `PoincareDiscUTB`, `poincareGeodesicField`, `poincareUnstableField`, `poincareStableField`, `HadamardGutzwiller`, `hgField`, `hgUnstableField`, `hgStableField`, `hgMeasure`, `isErgodicSemiflow_flowOf_hgField`, `hgWeakUnstableFoliation`, `hgWeakStableFoliation`, `hadamardGutzwiller_section8_joint_witness` | Formalized (see `## Formalization Notes` §7) |

---

## Summary of the Seven Counterexamples

1. **Definition 3.1 / Lemma 4.2 (`oscCLF` on `Euc1`)**: `oscCLF` is continuous on `ℝ¹` with positive bounded everywhere-differentiable norm `oscNorm` (`differentiable_norm_flowOf_oscCLF`), and is everywhere a nondegenerate `0`-CLV, yet `clfExponentField` fails Lebesgue/Bochner `IntervalIntegrable` on `[0, 1]` (`not_intervalIntegrable_clfExponentField_oscCLF`; classically Eq. (19) fails to exist as a Lebesgue integral, holding only as an improper Riemann / Henstock–Kurzweil integral), with `log_clfTrajectoryRatio_oscCLF_ne_neg_integral` giving the resulting Lean totalized Bochner-integral inequality (`intervalIntegral.integral_undef = 0`, `ln a(1) > 0 ≠ 0`).
2. **Lemma 4.3 (`CauchyCylinder`)**: `cauchySinScalar` is smooth and integrable with respect to the flow-invariant probability measure `cauchyCylinderMeasure`, while `flowScalarLieDeriv cauchyShearField cauchySinScalar` is non-integrable (`not_integrable_flowScalarLieDeriv_cauchySinScalar`).
3. **Propositions 4.4, 4.5, 6.3, and the Section 7 logarithmic identity (`catGaugeCounterField` on `catNonzeroDomain`)**: on compact `CatSuspension` with ergodic Haar measure `catMeasure`, `catGaugeCounterField` is a smooth nondegenerate CLF on the full-measure invariant open domain `catNonzeroDomain` with bounded integrable log-norm, yet every PDE coefficient `b` fails `catMeasure`-integrability (`not_integrable_of_hasFlowLieDerivAt_catGaugeCounterField`).
4. **Proposition 6.2 (`CatNonzeroConf`)**: on the noncompact conformally rescaled domain `(catNonzeroOpen, catConfMetric)` with invariant ergodic probability measure `catConfMeasure`, the Rayleigh quotient for `catConfUnstableField` fails `catConfMeasure`-integrability and its Bochner integral average disagrees with `catLyapunovExp` (`not_integrable_metricLieDeriv_div_catConfUnstableField`, `integral_metricLieDeriv_div_catConfUnstableField_ne`).
5. **Proposition 7.1 (`Euc3`)**: `degExpCLF` is a smooth CLF on `Euc3` linearly independent of `degExpField` with degenerate Lyapunov exponent `1` (`not_isNondegenerateLyapunovExponentOn_degExpField`), and `span(degExpField, degExpCLF)` is nowhere involutive and admits no $C^m$ foliation (`isEmpty_foliation_degExpDistribution`) or covering family of 2D $C^m$ ($m \ge 2$) integral manifolds (`not_isInvolutiveDistribution_degExpDistribution`).
6. **Propositions 7.2 & 7.3 — missing open-set positivity (`TwoCat`)**: `twoCatMeasure` is an invariant ergodic probability measure on compact `TwoCat = CatSuspension ⊕ CatSuspension` supported on one component (`not_isOpenPosMeasure_twoCatMeasure`), allowing `twoCatSplitFoliation` to contain all flow orbits while differing globally from every `span(twoCatField, v_i)` (`twoCatSplitFoliation_ne_span`).
7. **Propositions 7.2 & 7.3 — missing linear independence (`CatSuspension` with duplicate CLFs)**: on compact connected `CatSuspension` with strictly positive `catMeasure`, the non-independent duplicate family `![catUnstableField, catUnstableField]` (`not_linearIndependent_dupCLFs`) fails to match the trajectory-containing `catWeakStableFoliation` (`catWeakStableFoliation_ne_span_dupCLFs`).

---

## Verification

On a clean build (`lake build`), `lake exe runLinter`, `lake exe module-system`, `lake exe axioms`, and `python3 .lake/packages/PaperLib/scripts/pre_commit.py` report zero errors or warnings, confirming `0` `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
