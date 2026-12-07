# Gibbons' Conjecture for Entire Solutions of Master Equations (`arXiv:2304.07888v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Wenxiong Chen and Lingwei Ma, *"Gibbons' conjecture for entire solutions of master equations"*, `arXiv:2304.07888v1` (*Communications in Contemporary Mathematics*, 2024, `DOI: 10.1142/s0219199724500305`).

## Source & Attribution

- **Title**: *Gibbons' conjecture for entire solutions of master equations*
- **Author(s)**: Wenxiong Chen, Lingwei Ma
- **Copyright**: Copyright © 2024 Wenxiong Chen, Lingwei Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.07888 (`arXiv:2304.07888v1`); DOI: https://doi.org/10.1142/s0219199724500305; *Communications in Contemporary Mathematics* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Repairs

Every definition, construction, counterexample, lemma, theorem, remark, and corollary in `main.tex` has been formalized in Lean 4 on canonical `EuclideanSpace ℝ (Fin n)` and `FractionalHeat.masterOperator` carriers under standard Lean axioms, incorporating the source repairs and genuine-carrier counterexamples documented in [Formalization Notes](#formalization-notes):

- **Lemma 2.1**: the unguarded claim of a cutoff-independent constant $C_0(n, s)$ over all $\eta \in C_0^\infty(B_1(0) \times (-1, 1))$ with values in $[0, 1]$ is refuted by parabolic dilation (`Papers.arxiv_2304_07888.not_exists_uniform_cutoff_bound`, `Papers.arxiv_2304_07888.not_exists_uniform_compact_cutoff_bound`) and repaired via explicit $C^{2,1}$ derivative bounds (`Papers.arxiv_2304_07888.abs_masterOperator_cutoff_le_of_deriv_bounds`) and fixed-cutoff boundedness (`Papers.arxiv_2304_07888.exists_masterOperator_bound_of_smooth_cutoff`).
- **Theorem 1.1 & Section 4 Step 2**: the general non-autonomous statement omits uniform-in-$t$ boundedness and equicontinuity of $f(t, \cdot)$ on $[-1, 1]$ (refuted in Section 4 Step 2 by `not_tendsto_f_sub_of_continuous_tailNonincreasing`, `not_strict_sup_neg_of_tendstoUniformlyLastCoord`, `not_arzela_ascoli_subseq_of_tendstoUniformlyLastCoord`, and `not_uniform_lam_continuity_on_slab_times_univ` for `unboundedTimeF`, `fastTimeU`, and `periodicSpikeU` in `Papers/arxiv_2304_07888/AsymptoticWitnesses.lean`). Adding those two hypotheses yields the repaired theorem `Papers.arxiv_2304_07888.gibbons_conjecture_master_equation` (continuity in $t$ is not needed once they hold), which implies the unamended autonomous statement `Papers.arxiv_2304_07888.gibbons_conjecture_master_equation_autonomous` and the De Giorgi nonlinearity specialization `Papers.arxiv_2304_07888.gibbons_conjecture_deGiorgi` ($f(u) = u - u^3$).
- **Dimension $n \ge 1$ uniformity**: Section 4 Step 2's sliding proof in `Papers/arxiv_2304_07888/SlidingMonotonicity.lean` handles all $n \ge 1$ uniformly without relying on the $n \ge 2$ condition $|x'| > r$ in `main.tex:1229-1239`.

## Module Inventory

### Paper Modules (`Papers.arxiv_2304_07888`)

Organized as standalone modules under [Papers/arxiv_2304_07888/](Papers/arxiv_2304_07888/):

| Module | Main Results Formalized | Source Mapping |
| :--- | :--- | :--- |
| `ExteriorDensity` | Coordinate splitting $x = (x', x_n)$, `tiltedDir`, `HasUniformExteriorDensity`, half-space ($1/2$), double-slab ($1$), and slab-complement ($0$) density limits | `main.tex:448-451`, `545-593`, `861-870`, `1311-1314`, Fig. 6 |
| `Defs` | Directional/vertical sliding operators (`slideShift`, `slideFun`, `slideDiff`, `vertSlideFun`, `vertSlideDiff`), `TendstoUniformlyLastCoord`, `IsTailNonincreasing`, `parabolicCyl`, `rescaleCutoff`, `exteriorConeConst` | `main.tex:457-486`, `786-825`, `944-948`, `1001`, `1030-1033`, `1371-1376` |
| `WeightedAverage` | Theorem 1.2 (`weighted_average_inequality`), Remark 1.3 (`weighted_average_inequality_subsolution`), Corollary 1.3 (`maximum_principle_bounded_domain`), subsolution witness `exists_strict_subsolution_bounded_cylinder` | `main.tex:474-541`, `794-827` |
| `CutoffBounds` | Lemma 2.1 cutoff disproof (`not_exists_uniform_cutoff_bound`, `not_exists_uniform_compact_cutoff_bound`), $C^{2,1}$ & fixed-cutoff repairs, `canonicalCutoff`, Corollary 2.2 (`abs_masterOperator_rescaleCutoff_le`) | `main.tex:706-791` |
| `Counterexample` | Section 1 & Section 2 Counterexample 1 (`counterexampleX`, `counterexampleT`, `counterexampleU`, `exists_initial_exterior_counterexample`) | `main.tex:284-439`, `639-702`, Figs. 1--3 |
| `UnboundedMaximumPrinciple` | Theorem 1.4 (`maximum_principle_unbounded_domain`), Corollary 1.5 (`vertSlideDiff_neg_upperHalfSpace`, `monotonicity_upperHalfSpace`) | `main.tex:544-565`, `590-606`, `838-993` |
| `OneDimReduction` | Stationary 1D cylindrical reduction (`memSlowlyIncreasing_lastCoord_of_memWeightedLs`, `masterOperator_lastCoord_eq_oneD`) | `main.tex:575-606` |
| `HalfSpacePower` | Remark 1.5 unbounded half-space counterexample `halfSpacePower s` ($u(x) = (x_n)_+^s$, `remark_1_5_counterexample`) | `main.tex:575-586` |
| `HalfSpaceWitness` | Explicit $s = 1/2$ upper half-space witness `halfSpaceWitnessU` / `halfSpaceWitnessF` and `corollary_1_5_nonvacuity` | `main.tex:590-606`, `943-993` |
| `AsymptoticWitnesses` | Explicit entire $s = 1/2$ solution `(gibbonsWitnessU, gibbonsWitnessF)` and Step 2 non-compactness counterexamples (`unboundedTimeF`, `fastTimeU`, `periodicSpikeU`) | `main.tex:447-468`, `1097-1280` |
| `SlidingMonotonicity` | Section 4 Steps 1 & 2 directional and vertical sliding monotonicity (`slideDiff_nonpos_of_large`, `slideDiff_nonpos`, `slideDiff_neg`, `vertSlideDiff_neg`, `strictMono_lastCoord_of_masterEquation`) | `main.tex:1024-1378`, Figs. 4--5 |
| `GibbonsConjecture` | Section 4 Step 3 angular limit (`oneDimSymmetry_of_masterEquation`), Theorem 1.1 (`gibbons_conjecture_master_equation`, `gibbons_conjecture_master_equation_autonomous`), Remark 1.1 (`gibbons_conjecture_deGiorgi_nonlinearity`, `gibbons_conjecture_deGiorgi`), non-vacuity (`gibbons_conjecture_master_equation_nonvacuity`) | `main.tex:447-472`, `1369-1378` |

### Reusable `PaperLib` Modules

Paper-independent analytical foundations added in `PaperLib/Analysis/PDE/`:

- `PaperLib/Analysis/PDE/ParabolicHolder`: parabolic Hölder spaces $C^{2\alpha, \alpha}_{\mathrm{loc}}$ (`IsLocalParabolicHolder`).
- `PaperLib/Analysis/PDE/ParabolicHolderBounds`: uniform second-difference and local parabolic Hölder estimates.
- `PaperLib/Analysis/PDE/FractionalHeatKernel`: master heat kernel $K_s$, slow-growth space `MemSlowlyIncreasing`, exterior cone integrals.
- `PaperLib/Analysis/PDE/FractionalHeatOperator`: master operator $(\partial_t - \Delta)^s$, linearity, translations, past-maximum nonnegativity, strong past maximum principle (`eq_on_past_of_masterOperator_eq_zero`), symmetric integral representation, $C^{2,1}$ cutoff bounds.
- `PaperLib/Analysis/PDE/FractionalHeatRegularity`: spatial $C^s$ Hölder regularity for bounded profiles with bounded $(\partial_t - \Delta)^s u$.
- `PaperLib/Analysis/PDE/MarchaudAbelIdentity`: one-dimensional Marchaud–Abel tail representation identity and kernel bounds.
- `PaperLib/Analysis/PDE/MasterHeatSemigroup`: backward Gaussian heat evolution, heat-kernel moment/$L^1$ bounds, commutation with $\mathcal{M}_s$, smooth space-time mollification stability.
- `PaperLib/Analysis/PDE/MasterTemporalRegularity`: uniform temporal Hölder regularity, joint space-time uniform continuity (`uniformContinuous_of_bdd_masterOperator`), and equicontinuity of translates (`uniformEquicontinuous_translates_of_bdd_masterOperator`).

## Non-Vacuity & Counterexample Witnesses

- **Bounded-domain maximum principle (Corollary 1.3)**: `Papers.arxiv_2304_07888.exists_strict_subsolution_bounded_cylinder`.
- **Corollary 1.5 (upper half-space monotonicity)**: `Papers.arxiv_2304_07888.corollary_1_5_nonvacuity` ($s = 1/2$, $u(x, t) = \frac{2}{\pi} \arctan(\sqrt{(x_n)_+})$ in arbitrary dimension $n \ge 1$).
- **Theorem 1.1 (Gibbons' conjecture, repaired)**: `Papers.arxiv_2304_07888.gibbons_conjecture_master_equation_nonvacuity` ($s = 1/2$, $u(x, t) = \frac{2}{\pi} \arctan(x_n)$, $f(t, u) = \frac{1}{\pi} \sin(\pi u)$ in arbitrary dimension $n \ge 1$).
- **Refuted unguarded statements**: Lemma 2.1 (`not_exists_uniform_cutoff_bound`, `not_exists_uniform_compact_cutoff_bound`), Section 4 Step 2 without uniform-in-$t$ hypotheses (`not_tendsto_f_sub_of_continuous_tailNonincreasing`, `not_strict_sup_neg_of_tendstoUniformlyLastCoord`, `not_arzela_ascoli_subseq_of_tendstoUniformlyLastCoord`, `not_uniform_lam_continuity_on_slab_times_univ`), unbounded Remark 1.5 (`remark_1_5_counterexample`), and localized initial-data Counterexample 1 (`exists_initial_exterior_counterexample`).

## Formalization Notes

Wenxiong Chen and Lingwei Ma, *"Gibbons' conjecture for entire solutions of master equations"*, `arXiv:2304.07888v1` (*Communications in Contemporary Mathematics*, 2024, `DOI: 10.1142/s0219199724500305`).

Formalization audit and repair notes on the compiled LaTeX source (`main.tex`). All repaired statements and genuine-carrier counterexamples below are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 2.1 (`main.tex:706-711`, `780-784`) — Cutoff-Dependent Constant

### Statement in Source
Lemma 2.1 asserts that for every smooth compactly supported cutoff function $\eta \in C_0^\infty(B_1(0) \times (-1, 1))$ taking values in $[0, 1]$, there exists a positive constant $C_0 = C_0(n, s)$ depending only on $n$ and $s$ such that
\[
  \bigl|(\partial_t - \Delta)^s \eta(x, t)\bigr| \le C_0 \qquad \forall (x, t) \in B_1(0) \times (-1, 1).
\]

### Counterexample (Refuting the $\eta$-Independent Bound)
Applying parabolic dilation to a smooth bump $\eta \in C_0^\infty(B_1(0) \times (-1, 1))$ with $\eta(0, 0) = 1$, $\eta \ge 0$, and $(\partial_t - \Delta)^s \eta(0, 0) > 0$: for every integer $k \ge 1$, the rescaled cutoff
\[
  \eta_k(x, t) \coloneqq \eta(k x, k^2 t)
\]
remains in $C_0^\infty(B_1(0) \times (-1, 1))$ and takes values in $[0, 1]$, yet scaling of $(\partial_t - \Delta)^s$ gives
\[
  (\partial_t - \Delta)^s \eta_k(0, 0) = k^{2s} \, (\partial_t - \Delta)^s \eta(0, 0) \xrightarrow{k \to \infty} +\infty.
\]
Hence no constant $C_0(n, s)$ independent of $\eta$ can hold (even within the class of compactly supported smooth cutoffs on $B_1(0) \times (-1, 1)$ taking values in $[0, 1]$).

- **Formalized refutations**: `Papers.arxiv_2304_07888.not_exists_uniform_cutoff_bound` and `Papers.arxiv_2304_07888.not_exists_uniform_compact_cutoff_bound` (`Papers/arxiv_2304_07888/CutoffBounds.lean`).

### Repair
The argument in `main.tex:729-779` implicitly bounds $|\eta(x, t) - \eta(x, \tau)| \le M_t |t - \tau|$ and $\|D_x^2 \eta\| \le M_{xx}$. Explicitly recording these derivative bounds yields:
1. Quantitative bound (`Papers.arxiv_2304_07888.abs_masterOperator_cutoff_le_of_deriv_bounds`):
   \[
     \bigl|(\partial_t - \Delta)^s \eta(p)\bigr| \le C(n, s)\,(M_0 + M_t + M_{xx}) \qquad \forall p \in \mathbb{R}^n \times \mathbb{R}.
   \]
2. Fixed-cutoff bound (`Papers.arxiv_2304_07888.exists_masterOperator_bound_of_smooth_cutoff`): for any fixed $\eta \in C_0^\infty(B_1(0) \times (-1, 1))$ with values in $[0, 1]$, there exists $C_0(n, s, \eta) > 0$ bounding $|(\partial_t - \Delta)^s \eta|$ globally (which suffices for Corollary 2.2, Theorem 1.4, and Section 4 Step 2, all of which rescale a single fixed cutoff $\eta$).

---

### 2. Theorem 1.1 (`main.tex:447-468`) & Section 4 Step 2 (`main.tex:1097-1367`) — Uniform-in-$t$ Boundedness and Equicontinuity of $f(t, \cdot)$

### Issue in Source
Theorem 1.1 assumes only that $f(t, u)$ is jointly continuous on $\mathbb{R} \times [-1, 1]$ and tail-nonincreasing in $u$ on $[-1, -1 + \delta] \cup [1 - \delta, 1]$ for each fixed $t \in \mathbb{R}$, without uniform-in-$t$ boundedness of $|f(t, u)|$ on $\mathbb{R} \times [-1, 1]$ or uniform equicontinuity of $\{u \mapsto f(t, u) : t \in \mathbb{R}\}$ on $[-1, 1]$. Step 2 of Section 4 uses both missing properties:
1. **Equicontinuity of $f(t, \cdot)$ in Eq. (5.11) (`main.tex:1163-1175`)**: to pass from $u(x^k, t_k) - u(x^k + \lambda_0 \nu, t_k) \to 0$ (with possibly unbounded $|t_k| \to \infty$) to $f(t_k, u(x^k, t_k)) - f(t_k, u(x^k + \lambda_0 \nu, t_k)) \to 0$.
2. **Global uniform continuity of $u$ and Arzelà–Ascoli on translates (`main.tex:1178-1193`, Eq. (5.14), Eq. (5.17), `1262-1280`)**: to extract a uniformly convergent subsequence of $u_k(x, t) = u(x + \bar{x}^k, t + \bar{t}_k)$ and ensure uniform continuity of $u$ on $\mathbb{R}^n \times \mathbb{R}$ when sliding $\lambda_0$ down to $\lambda_0 - \varepsilon$. In the absence of global boundedness of $(\partial_t - \Delta)^s u = f(t, u)$, neither property follows from the standing hypotheses on $u$ and $f$.

### Explicit Counterexamples
- **`unboundedTimeF` (`Papers.arxiv_2304_07888.not_tendsto_f_sub_of_continuous_tailNonincreasing`)**: $f(t, u) = (1 + t^2)(u - u^3)$ is continuous on $\mathbb{R} \times [-1, 1]$ and tail-nonincreasing with $\delta = 1/4$, yet taking $t_k = k$, $a_k = (1 + k^2)^{-1}$, $b_k = 0$ gives $a_k - b_k \to 0$ while $f(t_k, a_k) - f(t_k, b_k) \to 1 \neq 0$.
- **`fastTimeU` (`Papers.arxiv_2304_07888.not_strict_sup_neg_of_tendstoUniformlyLastCoord`, `Papers.arxiv_2304_07888.not_arzela_ascoli_subseq_of_tendstoUniformlyLastCoord`)**: $u(x, t) = \frac{2}{\pi} \arctan((1 + t^2) x_n)$ belongs to $C^\infty(\mathbb{R}^n \times \mathbb{R})$, satisfies $|u| \le 1$, converges uniformly to $\pm 1$ as $x_n \to \pm\infty$, and satisfies $w_\lambda < 0$ everywhere for $\lambda > 0$, yet $\sup_{|x_n| \le a} w_\lambda = 0$ and the time-translates $(x, t) \mapsto u(x, t + k + 5)$ admit no uniformly convergent subsequence on $B_2(0) \times (-4, -1)$.
- **`periodicSpikeU` (`Papers.arxiv_2304_07888.not_uniform_lam_continuity_on_slab_times_univ`)**: an explicit globally $C^\infty$ bounded profile satisfying uniform convergence $\lim_{x_n \to \pm\infty} u(x', x_n, t) = \pm 1$ and $\sup_{|x_n| \le 2} w_1 < 0$, yet attaining strictly positive values of $w_\lambda$ inside $\{|x_n| \le 2\} \times \mathbb{R}$ for every $\lambda \in (0, 1)$, refuting the uniform continuity of $\lambda \mapsto \sup_{|x_n| \le a} w_\lambda$ asserted in Eq. (5.17) (`main.tex:1264-1279`) without global uniform continuity of $u$.

(All three counterexample constructions live in `Papers/arxiv_2304_07888/AsymptoticWitnesses.lean`.)

### Repair
Theorem 1.1 (`Papers.arxiv_2304_07888.gibbons_conjecture_master_equation` in `Papers/arxiv_2304_07888/GibbonsConjecture.lean`, plus `slideDiff_nonpos` and `slideDiff_neg` in `Papers/arxiv_2304_07888/SlidingMonotonicity.lean`) is repaired by replacing joint continuity of $f$ in $(t, u)$ with the two missing uniform-in-$t$ hypotheses on $f$ (continuity in $t$ is not needed once these hold):
1. $f$ is bounded on $\mathbb{R} \times [-1, 1]$ (`BddAbove ((fun q ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1))`), which guarantees global boundedness of $(\partial_t - \Delta)^s u$ and hence global parabolic uniform continuity of $u$ and equicontinuity of its space-time translates (`PaperLib/Analysis/PDE/MasterTemporalRegularity.lean`);
2. $\{u \mapsto f(t, u) : t \in \mathbb{R}\}$ is uniformly equicontinuous on $[-1, 1]$ (`UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1)`).

In the autonomous case $f = f(u)$ (`Papers.arxiv_2304_07888.gibbons_conjecture_master_equation_autonomous` and the De Giorgi case $f(u) = u - u^3$ in `Papers.arxiv_2304_07888.gibbons_conjecture_deGiorgi`), continuity of $f$ on $[-1, 1]$ automatically implies both hypotheses, so no additional assumption is needed.

---

### 3. Section 4 Step 2 (`main.tex:1229-1239`) — $n = 1$ Empty-Annulus Case

### Issue in Source
To avoid the support of the shifted cutoff $\bar{\eta}_k$ when concluding $w_\infty \equiv 0$ inside $B_R(0) \times (-R^2, -r^2)$ from $\int_{-\infty}^0 \int_{\mathbb{R}^n} (\cdots) \to 0$, `main.tex:1229-1239` chooses $(y, \tau) \in (B_R(0) \setminus B_r(0)) \times (-R^2, -r^2)$ with $|y'| > r$. When $n = 1$, $y'$ lies in $\mathbb{R}^0$, so no such point exists.

### Repair
Rather than taking $|y'| > r$, one directly restricts the nonnegative symmetric integral representation of $(\partial_t - \Delta)^s \bar{w}_k(0, 0)$ to the interior compact cylinder
\[
  K_2 \coloneqq \overline{B_R(0)} \times [-R^2, -2],
\]
on which $\eta_k(q_1 + \bar{x}^k, q_2 + \bar{t}_k) = 0$ identically because $q_2 \le -2$ and $\bar{t}_k < t_k + 1$ imply $q_2 + \bar{t}_k < t_k - 1$. The resulting proof in `Papers/arxiv_2304_07888/SlidingMonotonicity.lean` holds uniformly for every $n \ge 1$ (`[NeZero n]`) and produces $u_\infty(q) = u_\infty(q_1 + \lambda_0 \nu, q_2)$ throughout the interior $B_R(0) \times (-R^2, -2)$, yielding the desired periodicity contradiction at $t = -3$.

---

### 4. Minor Typo (`main.tex:1045`)

`main.tex:1045` states `"for sufficiently large $\tau$"`; in context (introducing the sliding shift $x^\lambda = x + \lambda \nu$ and proving Eq. (5.6) for $\lambda \ge 2a/\nu_n$), this refers to $\lambda$ (`slideDiff_nonpos_of_large` in `Papers/arxiv_2304_07888/SlidingMonotonicity.lean`).
