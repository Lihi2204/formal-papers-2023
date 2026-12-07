# Formalization of Savchenko–Skrypnik–Yevgenieva (`arXiv:2304.04499v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the weak Harnack inequality for functions in generalized Orlicz De Giorgi classes $DG^-_{\Phi}(\Omega)$ with local $L^s$-integrability ($s > 0$).

## Source & Attribution

- **Title**: *A note on the weak Harnack inequality for unbounded minimizers of elliptic functionals with generalized Orlicz growth*
- **Author(s)**: Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva
- **Copyright**: Copyright © 2025 Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.04499 (`arXiv:2304.04499v2`); DOI: https://doi.org/10.1007/s10231-025-01553-4; Annali di Matematica Pura ed Applicata
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All sections of the paper (`main.tex`)—conditions $(\Phi)$, $(\Phi_\lambda)$, $(\lambda)$, and $(A1\text{-}s_*)$, the classes $W^{1,\Phi(\cdot)}(\Omega)$ and $DG^-_{\Phi}(\Omega)$, Remarks 1.1 and 1.2, Lemmas 2.1–2.3, Lemma 3.1 (together with its full-ball upgrade), and Theorem 1.1—are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and a joint non-vacuity witness (`weakHarnack_affine_witness`) on a non-constant affine function and spatially inhomogeneous double-phase-type growth.

Statements that required minor guard hypotheses or adjusted constants relative to `main.tex` (Remark 1.1, Lemma 2.1, Lemma 2.2, and scaling/covering adjustments in Section 3) are documented with formal Lean counterexamples in [Formalization Notes](#formalization-notes).

## Module & Declaration Map

### Paper Modules (`Papers/arxiv_2304_04499/`)

- [Defs.lean](Papers/arxiv_2304_04499/Defs.lean):
  - `IsGenOrliczGrowth` (`mono_q`, `young_orlicz`, `continuousOn_Ici`, `aestronglyMeasurable_comp`): generalized Orlicz growth $(\Phi)$ and Carathéodory measurability.
  - `MemW1Phi`, `IsDeGiorgiMinus`, `InDeGiorgiMinus`, `IsGenOrliczGrowth.zero_isDeGiorgiMinus`: Orlicz-Sobolev energy class $W^{1,\Phi(\cdot)}(\Omega)$ and elliptic De Giorgi class $DG^-_{\Phi}(\Omega)$.
  - `phiSup`, `phiInf`, `HasPhiLambda`, `IsPhiLambdaStrict`, `HasLambdaDecay`, `HasA1sStar`: oscillation/decay conditions $(\Phi_\lambda)$, $(\lambda)$, and $(A1\text{-}s_*)$, plus logarithmic decay verification (`logNegPow_hasLambdaDecay`, `HasPhiLambda.toIsPhiLambdaStrict_logNegPow`).
  - `rem1_1_variableExponent`, `rem1_1_doublePhase_repaired`, `rem1_1_doublePhase_counterexample` (`_A`, `_borderline`), `rem1_2_const_one`, `rem1_2_const_one_symm`: Remarks 1.1 and 1.2.
- [LocalClustering.lean](Papers/arxiv_2304_04499/LocalClustering.lean):
  - `dist_add_le_of_ball_subset_ball`, `ball_eight_subset_of_subset_ball_eight`: Euclidean ball geometry helpers.
  - `lem2_1_counterexample`: counterexample to the unclamped radius formula in Lemma 2.1.
  - `lem2_1_repaired`, `lem2_1_ball`: cube and ball local clustering (Lemma 2.1).
- [EnergyCounterexample.lean](Papers/arxiv_2304_04499/EnergyCounterexample.lean):
  - `lem2_2_counterexample_unbounded`: 1D counterexample showing that without `0 < Φ^-` and `Φ^+ < ∞`, $(\Phi)$ and $DG^-_\Phi$ alone do not imply $L^p$ gradient integrability of truncations.
- [EnergyAndPositivity.lean](Papers/arxiv_2304_04499/EnergyAndPositivity.lean):
  - `lem2_2_part1_cleared`, `lem2_2_part1`, `lem2_2_part2`: cleared, guarded, and $(\Phi_\lambda)$-controlled $L^p$ energy estimates (Lemma 2.2).
  - `lem2_3`: expansion of positivity on balls (Lemma 2.3).
- [SubcubeCover.lean](Papers/arxiv_2304_04499/SubcubeCover.lean):
  - `exists_dense_openCube_of_ball`: pigeonhole subcube partition of a ball.
- [LowerBound.lean](Papers/arxiv_2304_04499/LowerBound.lean):
  - `lem3_1`: quantitative lower bound on `essInf` from half-ball density (Lemma 3.1).
- [LowerBoundBall.lean](Papers/arxiv_2304_04499/LowerBoundBall.lean):
  - `lem3_1_ball`: full-ball density upgrade of Lemma 3.1 via subcube pigeonholing and an 8-step radial expansion chain.
- [WeakHarnack.lean](Papers/arxiv_2304_04499/WeakHarnack.lean):
  - `weakHarnack`: main weak Harnack inequality under $u \in L^s(B_{2\rho}(x_0))$ ($s > 0$) and $B_{8\rho}(x_0) \subseteq B_R(z_\Phi) \subseteq \Omega$.
  - `weakHarnack_locallyIntegrable`: verbatim Theorem 1.1 specialization under $u \in L^s_{\mathrm{loc}}(\Omega)$, $s \ge q - p$, and $B_{8\rho}(x_0) \subseteq B_R(x_0) \subseteq \Omega$.
  - `weakHarnack_affine_witness`: explicit non-constant witness on $\Omega = B_4(0) \subseteq \mathbb{R}^2$ with $\Phi(x, v) = (1 + \lvert x\rvert^2 / 16) v^2$ and $u(x) = (x)_0 + 10$.

### Reusable Domain Prerequisites (`PaperLib/`)

- [PaperLib/Analysis/Sobolev/LocalClustering.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/LocalClustering.lean): DiBenedetto–Gianazza–Vespri local clustering for $W^{1,1}$ functions on open cubes (`MeasureTheory.localClustering_openCube`, `MeasureTheory.localClustering_openCube_of_gradient_le`) and Euclidean balls (`MeasureTheory.localClustering_ball`), plus non-vacuity witness `MeasureTheory.localClustering_openCube_const_witness`.
- [PaperLib/Analysis/PDE/DeGiorgiClassExt.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/DeGiorgiClassExt.lean): Ladyzhenskaya–Ural'tseva density decay (`PDE.exists_deGiorgi_density_decay_ball`), local lower bound (`PDE.exists_deGiorgi_lowerBound_ball`), quarter-ball lower bound (`PDE.exists_deGiorgi_quarter_lowerBound_ball`), and radial expansion of positivity on balls (`PDE.exists_deGiorgi_expansion_of_positivity_ball`).

## Formalization Notes

This document records statement discrepancies, missing regularity/positivity hypotheses, and scaling/covering adjustments identified during the Lean 4 formalization of `main.tex` (`arXiv:2304.04499v2`, *Annali di Matematica Pura ed Applicata*, DOI `10.1007/s10231-025-01553-4`). Every substantive discrepancy is witnessed by a compiling Lean counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Condition $(\Phi_\lambda)$ and Remark 1.1 (`main.tex:122-145`): Double-Phase Constants, Borderline Integrability, and Subball Quantification

1. **Scaling constant $A = K^{q-p}$ vs. $A = 1 + K$ (`rem1_1_doublePhase_counterexample_A`, `main.tex:141-143`)**:
   - **Source statement**: For $\Phi(x, v) = v^p + a(x)v^q$ with $\operatorname{osc}_{B_r(x_0)} a \le K r^a [\log(1/r)]^\beta$ ($K > 0$), Remark 1.1 asserts condition $(\Phi_\lambda)$ holds with $A = K^{q-p}$.
   - **Discrepancy**: Whenever $0 < K < 1$ and $p < q$, we have $K^{q-p} < 1$, whereas $\Phi(z, v) \le A\,\Phi(z, v)$ at a single point $z$ requires $A \ge 1$.
   - **Formalization**: `rem1_1_doublePhase_counterexample_A` (`Defs.lean`) disproves `HasPhiLambda` for $A = K^{q-p}$ whenever $0 < K < 1$ and $p < q$. The repaired theorem `rem1_1_doublePhase_repaired` establishes $(\Phi_\lambda)$ with $A = 1 + K$ for all $K > 0$.

2. **Borderline exponent $s = \frac{n(q-p)}{a+p-q}$ when $\beta > 0$ (`rem1_1_doublePhase_counterexample_borderline`, `main.tex:141-143`)**:
   - **Source statement**: Remark 1.1 states $(\Phi_\lambda)$ holds for $\frac{n(q-p)}{a+p-q} \le s \le \infty$ with $a \ge q-p$ and all $\beta \ge 0$.
   - **Discrepancy**: When $a = q - p$, the denominator $a + p - q$ vanishes (forcing $s = \infty$, whereas $(\Phi_\lambda)$ and Theorem 1.1 require finite $s > 0$), so the Lean theorems denote the Hölder exponent by `e` (to avoid clashing with the weight function `a`) and assume $q - p < e$. More significantly, when $\beta > 0$ and $s = \frac{n(q-p)}{e+p-q}$, the critical ratio in $(\Phi_\lambda)$ carries an uncompensated $[\log(1/r)]^\beta$ factor that diverges as $r \to 0^+$.
   - **Formalization**: `rem1_1_doublePhase_counterexample_borderline` (`Defs.lean`) constructs an explicit nonnegative weight $a(x) = (K/M_0) g(\min(\lVert x\rVert, t_0))$ satisfying $(\Phi)$ and the exact $\log$-Hölder oscillation bound for which $(\Phi_\lambda)$ fails for every $R > 0$ and $A > 0$ at $s = \frac{n(q-p)}{e+p-q}$. `rem1_1_doublePhase_repaired` proves $(\Phi_\lambda)$ under strict inequality $\frac{n(q-p)}{e+p-q} < s$ when $\beta > 0$ (and weak inequality $\le$ when $\beta = 0$).

3. **Condition $(\Phi_\lambda)$ endpoint $\lambda(r) \le 1$ and non-concentric subballs (`main.tex:122-130`)**:
   - **Source statement**: The definition of $(\Phi_\lambda)$ requires $\lambda(r) \in (0, 1)$, $\lim_{r \to 0} \lambda(r) = 0$, and $\lim_{r \to 0} r/\lambda(r) = 0$ on concentric pairs $B_r(x_0) \subset B_R(x_0) \subset \Omega$, while Remarks 1.1–1.2 take $\lambda(r) \equiv 1$ and Sections 2–3 invoke $(\Phi_\lambda)$ on shifted subballs $B_r(\bar x) \subset B_{8\rho}(x_0) \subset B_R(x_0)$.
   - **Formalization**: `HasPhiLambda` (`Defs.lean`) allows $\lambda(r) \in (0, 1]$ and quantifies over shifted subballs $B_r(y) \subseteq B_R(z) \subseteq \Omega$ so $\lambda \equiv 1$, logarithmic decay $\lambda(r) = [\log(1/r)]^{-\beta/(q-p)}$, and off-center De Giorgi subballs are handled uniformly, while `IsPhiLambdaStrict` preserves the strict $\lambda(r) < 1$, $\lambda(r) \to 0$, $r/\lambda(r) \to 0$ hypotheses (`HasPhiLambda.toIsPhiLambdaStrict_logNegPow`).

---

### 2. Lemma 2.1 (`main.tex:182-191`, Equations (2.1)–(2.2)): Clamping $\mathcal{K}$ and Subcube Containment

- **Source statement**: Lemma 2.1 defines $\bar r := \delta \alpha^2 \frac{(1-\xi)\nu}{\mathcal{K}} r$ for any $k \in \mathbb{R}^1$ and $\mathcal{K} > 0$, asserting existence of $\bar x \in K_r(y)$ with $\lvert \{K_{\bar r}(\bar x) : u \ge \xi k\}\rvert \ge (1-\nu)\lvert K_{\bar r}(y)\rvert$ without clamping $\mathcal{K}$ below or asserting $K_{\bar r}(\bar x) \subseteq K_r(y)$.
- **Discrepancy**:
  1. When $\mathcal{K} > 0$ is small relative to $\delta \alpha^2 (1-\xi)\nu$, the un-clamped formula gives $\bar r > r$, so $K_{\bar r}(\bar x)$ necessarily extends outside $K_r(y)$ and need not inherit the lower bound on $u$.
  2. The right-hand cube volume $\lvert K_{\bar r}(y)\rvert$ in (2.2) (`main.tex:189`) is a minor center typo for $\lvert K_{\bar r}(\bar x)\rvert$ (both cubes have the same Lebesgue measure).
- **Formalization**: `lem2_1_counterexample` (`LocalClustering.lean`) constructs a smooth compactly supported $u \in W^{1,1}$ satisfying (2.1) with $k = 1$, $\alpha = 1/2$, $\xi = \nu = 1/2$, and small $\mathcal{K} > 0$ where $\bar r = 8$ and **no** center $\bar x \in K_1(0)$ satisfies $K_8(\bar x) \subseteq K_1(0)$ or the density bound. `lem2_1_repaired` clamps $\mathcal{K}$ to $\max\{\mathcal{K}, 1\}$, establishes $K_{\bar r}(\bar x) \subseteq K_r(y)$, and holds for all $k \in \mathbb{R}$ matching `main.tex:187` (since $k < 0$ makes (2.1) impossible and $k = 0$ forces $u \ge 0$ a.e. on $K_r(y)$).

---

### 3. Lemmas 2.2 and 2.3 (`main.tex:196-212`, `main.tex:240-258`): Nondegeneracy, Upper Boundedness of $\Phi$, and Ambient $(\Phi_\lambda)$ Ball

1. **Nondegeneracy and upper boundedness in Lemma 2.2 (`main.tex:196-201`, Equation (2.3))**:
   - **Source statement**: The first part of Lemma 2.2 asserts the $L^p$ gradient energy bound (2.3) with ratio $\Phi^+_{B_r(\bar x)}(\lambda(r)k/r) / \Phi^-_{B_r(\bar x)}(\lambda(r)k/r)$ assuming only condition $(\Phi)$ and $u \in DG^-_\Phi(\Omega)$ (before assuming $(\Phi_\lambda)$).
   - **Discrepancy**: Without assuming $0 < \Phi^-_{B_r(\bar x)}(\lambda(r)k/r)$ and $\Phi^+_{B_r(\bar x)}(\lambda(r)k/r) < \infty$, the infimum $\Phi^-$ can vanish (making the quotient undefined or making the LHS $\int |\nabla(u-m)_-|^p$ diverge even when the weighted energy $\int \Phi(x, |\nabla u|)$ is finite).
   - **Formalization**: `lem2_2_counterexample_unbounded` (`EnergyCounterexample.lean`) constructs a 1D nonnegative function $u(x) = 3 + 3\,\mathrm{sgn}(x)\lvert x\rvert^{1/3} \in DG^-_{\Phi}(B_1(0))$ for $p = 3/2 < q = 3$ and $\Phi(x, v) = \lvert x\rvert^{2/3} v^2$ ($x \neq 0$), $\Phi(0, v) = v^2$, satisfying $(\Phi)$ on $B_1(0)$ while $\Phi^-_{B_{1/32}(0)}(5/(1/32)) = 0$ and $\lvert \nabla u\rvert^{3/2} = \lvert x\rvert^{-1} \notin L^1(B_{1/64}(0) \cap \{u < 5\})$. `lem2_2_part1_cleared` (`EnergyAndPositivity.lean`) proves the cleared-denominator inequality assuming upper boundedness (`BddAbove`), and `lem2_2_part1` proves the quotient bound (2.3) under the additional guard $0 < \Phi^-$.

2. **Ambient $(\Phi_\lambda)$ ball in Lemma 2.3 (`main.tex:240-258`)**:
   - **Source statement**: Lemma 2.3 assumes $B_r(\bar x) \subset B_\rho(x_0) \subset B_{8\rho}(x_0) \subset \Omega$ without explicitly naming the ambient $(\Phi_\lambda)$ ball $B_R(z) \subset \Omega$.
   - **Formalization**: `lem2_3` (`EnergyAndPositivity.lean`) makes the ambient containment $B_{3r/2}(\bar x) \subseteq B_R(z) \subseteq \Omega$ explicit so that every De Giorgi iteration subball $B_{s'}(y)$ with $y \in B_r(\bar x)$ and $s' \le r/2$ satisfies $B_{s'}(y) \subseteq B_R(z)$ for Lemma 2.2 part 2 (`lem2_2_part2`).

---

### 4. Section 3 (`main.tex:267-353`, Lemma 3.1, Equations (3.5), (3.7), (3.10)–(3.11), and Theorem 1.1 Proof): Typographical, Normalization, and Ball-Covering Adjustments

1. **Equation (3.5) denominator (`main.tex:287`)**: Equation (3.5) prints $\Phi^-_{B_\rho(x_0)}(\lambda(\bar\rho)\varepsilon N / \rho)$ with a stray $\bar\rho$ in place of $\rho$; the argument matching (2.3) on $B_\rho(x_0)$ is $\lambda(\rho)\varepsilon N / \rho$.
2. **Equation (3.7) $L^s$-average constant (`main.tex:299-302`)**: Theorem 1.1 and Lemma 3.1 assume $\left(\int_{B_{2\rho}(x_0)} u^s\,dx\right)^{1/s} \le d$, whereas (3.7) applies the bound with normalized average $\fint_{B_{2\rho}(x_0)} u^s\,dx$ without recording the volume factor $(\omega_n 2^n)^{-1/s}$ in $\varepsilon = (1 + \tilde d)^{-1} 4^{-n/s} \alpha^{1/s}$ (`dTilde := d * (ω * 2^n)^{-1/s}` in `lem3_1`).
3. **Discrete doubling step $j$ (`main.tex:331-337`, Equations (3.10)–(3.11))**: The text chooses $j$ by $2^j \bar r = \rho$, which generally has no integer solution. In `lem3_1_expand` (`LowerBound.lean`), choosing $j \ge 1$ so that $2^j(2\bar r) \in [3\rho/16, 3\rho/8)$ places an interior ball $B_{\rho/20}(y_0) \subseteq B_{2^j(2\bar r)}(\bar x) \cap B_{\rho/2}(x_0)$, allowing one final application of Lemma 2.3 to reach $B_{\rho/2}(x_0)$.
4. **Full-ball $B_\rho(x_0)$ vs. half-ball $B_{\rho/2}(x_0)$ in Theorem 1.1 (`main.tex:349-353`)**: The layer-cake estimate at the end of Section 3 invokes Lemma 3.1 to bound $\lvert \{B_\rho(x_0) : u > N\}\rvert$ on the full ball $B_\rho(x_0)$, whereas Lemma 3.1 takes a lower measure bound on the half-ball $B_{\rho/2}(x_0)$. `lem3_1_ball` (`LowerBoundBall.lean`) establishes the full-ball version by partitioning $Q(x_0, \rho)$ into subcubes (`exists_dense_openCube_of_ball`), applying `lem3_1` on a dense subball $B_{\rho/2}(z)$, and propagating the resulting pointwise lower bound back to $B_{\rho/2}(x_0)$ via an 8-step radial chain of Lemma 2.3 (`lem3_1_ball_chain`).
