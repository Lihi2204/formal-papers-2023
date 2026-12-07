# Several Inequalities Concerning Interpolation in Classical Fourier Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Runzhe Zhang and Hua Wang, *"Several inequalities concerning interpolation in classical Fourier analysis"*, `arXiv:2303.01981v1` (submitted 2023-03-02).

## Formalization Notes

The notes below record three closely related statement and proof discrepancies encountered while formalizing Subsection 2.2 of Runzhe Zhang and Hua Wang, *"Several inequalities concerning interpolation in classical Fourier analysis"* (`arXiv:2303.01981v1`, `main.tex`), together with their Lean counterexamples in `Papers/arxiv_2303_01981/Benchmarks.lean` and amended formulations in `Papers/arxiv_2303_01981/MorreyBMOInterpolation.lean`.

Note on numbering: in `main.tex`, remarks share the section-level theorem counter, so the Morrey–$\mathrm{BMO}$ interpolation theorem (source label `Thm3`) compiles as **Theorem 2.10** and the indicator-truncation display (source label `diff`) compiles as **equation (2.9)**.

---

### 1. Indicator Truncation in $\mathrm{BMO}(\mathbb{R}^n)$ — Proof of Theorem 2.10, Equation (2.9) (`main.tex` lines 571–585)

- **Compiled source claim (`arXiv:2303.01981v1`)**: Inside the proof of Theorem 2.10, lines 571–574 of `main.tex` state that for any fixed cube $Q \subset \mathbb{R}^n$ and $f \in \mathrm{BMO}(\mathbb{R}^n)$, one has $f \chi_Q \in \mathrm{BMO}(\mathbb{R}^n)$ and
  $$\|f \chi_Q\|_{\mathrm{BMO}} \le 2 \|f\|_{\mathrm{BMO}}.$$
  In the accompanying derivation on line 582, for an arbitrary cube $\mathcal{R} \subset \mathbb{R}^n$, the identity
  $$\frac{2}{|\mathcal{R}|} \int_{\mathcal{R}} |(f \chi_Q)(y) - f_{\mathcal{R}}|\,dy = \frac{2}{|\mathcal{R}|} \int_{\mathcal{R} \cap Q} |f(y) - f_{\mathcal{R}}|\,dy$$
  is written.
- **Note**: On $\mathcal{R} \setminus Q$, one has $(f \chi_Q)(y) = 0$, so $|(f \chi_Q)(y) - f_{\mathcal{R}}| = |f_{\mathcal{R}}|$ rather than $0$. The integral over $\mathcal{R}$ therefore contains the additional boundary term $\frac{2}{|\mathcal{R}|} |f_{\mathcal{R}}| \cdot |\mathcal{R} \setminus Q|$, which need not be bounded by $\|f\|_{\mathrm{BMO}}$:
  1. Even for the constant function $f \equiv 1$ ($\|f\|_{\mathrm{BMO}} = 0$) and the unit cube $Q = [0, 1)^n$ ($n \ge 1$), $f \chi_Q = \chi_Q$ is nonconstant on $\mathbb{R}^n$, so $\|f \chi_Q\|_{\mathrm{BMO}} > 0 = 2 \|f\|_{\mathrm{BMO}}$.
  2. For $f(x) = \max(0, -\log \|x\|) \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$ ($n \ge 1$, $1 \le p < \infty$, $0 < \kappa < 1$) and $Q = [0, 1)^n$, evaluating the mean oscillation on small cubes $(-r, r)^n$ centered at the origin as $r \to 0^+$ shows that $f \chi_Q$ has unbounded mean oscillation across the boundary of $Q$, so $f \chi_Q \notin \mathrm{BMO}(\mathbb{R}^n)$.
- **Lean counterexamples (`Papers/arxiv_2303_01981/Benchmarks.lean`)**:
  - `Papers.arxiv_2303_01981.exists_memCubeBMO_indicator_norm_gt_two_mul`
  - `Papers.arxiv_2303_01981.not_memCubeBMO_indicator_truncNegLogNorm`

---

### 2. Dependence of the Morrey–$\mathrm{BMO}$ Embedding Constant on $\kappa$ — Theorem 2.10 (`main.tex` lines 462–470)

- **Compiled source claim (`arXiv:2303.01981v1`)**: Theorem 2.10 states that for $1 \le p < q < \infty$, $0 < \kappa < 1$, $n \ge 1$, and $f \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$, one has $f \in L^{q,\kappa}(\mathbb{R}^n)$ and
  $$\|f\|_{L^{q,\kappa}} \le \widetilde{C}(p, q, n) \, \|f\|_{L^{p,\kappa}}^{p/q} \, \|f\|_{\mathrm{BMO}}^{1 - p/q},$$
  where $\widetilde{C}(p, q, n) = \big[\frac{q}{q - p} + 2^{nq/p} + 2^{(n+1)q} \Gamma(q + 1) e^{b + q + 1}\big]^{1/q}$ with $b = (2^{n/p' + 1} e)^{-1}$ does not depend on $\kappa$.
- **Note**: While the qualitative embedding $L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n) \subseteq L^{q,\kappa}(\mathbb{R}^n)$ and the linear growth rate $\mathcal{O}(q)$ as $q \to \infty$ at each fixed $\kappa \in (0, 1)$ both hold, the embedding constant cannot be chosen independently of $\kappa$ as $\kappa \to 1^-$. Specifically, for $f(x) = \max(0, -\log \|x\|)$ on $\mathbb{R}^n$ ($n \ge 1$), one has $f \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$ for every $\kappa \in (0, 1)$ with $\|f\|_{\mathrm{BMO}} > 0$ independent of $\kappa$, while $\|f\|_{L^{r,\kappa}} \asymp (1 - \kappa)^{-1}$ as $\kappa \to 1^-$ for every $r \ge 1$. Consequently,
  $$\frac{\|f\|_{L^{q,\kappa}}}{\|f\|_{L^{p,\kappa}}^{p/q} \|f\|_{\mathrm{BMO}}^{1 - p/q}} \gtrsim (1 - \kappa)^{-(1 - p/q)} \xrightarrow{\kappa \to 1^-} +\infty,$$
  reflecting the endpoint collapse $L^{r,1}(\mathbb{R}^n) = L^\infty(\mathbb{R}^n)$ (Remark 1.3) together with $f \notin L^\infty(\mathbb{R}^n)$.
- **Lean counterexamples (`Papers/arxiv_2303_01981/Benchmarks.lean`)**:
  - `Papers.arxiv_2303_01981.not_exists_kappa_indep_morrey_bmo_const` (no $\kappa$-independent constant exists on $\kappa \in (0, 1)$ for any $n \ge 1$ and $1 \le p < q$)
  - `Papers.arxiv_2303_01981.exists_counterexample_paperMorreyBMOConst` (explicit violation of `paperMorreyBMOConst p q n` for every $n \ge 1$ and $1 \le p < q$)
- **Amended statement (`Papers/arxiv_2303_01981/MorreyBMOInterpolation.lean`)**:
  - `Papers.arxiv_2303_01981.memCubeMorrey_and_norm_le_of_inter_bmo` proves the embedding and norm inequality for all $n \ge 1$, $1 \le p < q$, and $\kappa < 1$ with the explicit constant `morreyBMOConst p q n κ` (combining localized Calderón–Zygmund decomposition on cubes of volume at least $(\|f\|_{L^{p,\kappa}} / \|f\|_{\mathrm{BMO}})^{p/(1-\kappa)}$ with John–Nirenberg oscillation moments and dyadic $\mathrm{BMO}$ average telescoping on smaller cubes, avoiding indicator truncation in $\mathrm{BMO}$).
  - `Papers.arxiv_2303_01981.exists_morreyBMOConst_le_mul_q` and `Papers.arxiv_2303_01981.isBigO_morreyBMOConst_atTop` prove that `morreyBMOConst p q n κ = O(q)` as $q \to \infty$ for every fixed $\kappa < 1$ (Remark 2.11(1)).

---

### 3. Dependence of the Morrey–$\mathrm{BMO}$ Bilinear Constant on $\kappa$ — Subsection 2.2 Applications (`main.tex` lines 656–669)

- **Compiled source claim (`arXiv:2303.01981v1`)**: Applying Theorem 2.10 with $q = 2p$ to the Morrey Hölder product bound $\|F \cdot G\|_{L^{p,\kappa}} \le \|F\|_{L^{2p,\kappa}} \|G\|_{L^{2p,\kappa}}$, lines 660–669 state the bilinear inequalities
  $$\|F \cdot G\|_{L^{p,\kappa}} \le C(p, n) \big(\|F\|_{L^{p,\kappa}} \|G\|_{\mathrm{BMO}} \cdot \|G\|_{L^{p,\kappa}} \|F\|_{\mathrm{BMO}}\big)^{1/2}$$
  and
  $$\|F \cdot G\|_{L^{p,\kappa}} \le C(p, n) \big(\|F\|_{L^{p,\kappa}} \|G\|_{\mathrm{BMO}} + \|G\|_{L^{p,\kappa}} \|F\|_{\mathrm{BMO}}\big)$$
  for $F, G \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$ ($1 \le p < \infty$, $0 < \kappa < 1$) with a constant $C(p, n)$ independent of $\kappa$.
- **Note**: Taking $F = G = f$ with $f(x) = \max(0, -\log \|x\|)$ gives $\|f^2\|_{L^{p,\kappa}} = \|f\|_{L^{2p,\kappa}}^2 \asymp (1 - \kappa)^{-2}$, whereas $\|f\|_{L^{p,\kappa}} \|f\|_{\mathrm{BMO}} \asymp (1 - \kappa)^{-1}$ as $\kappa \to 1^-$. Thus the optimal bilinear constant blows up at least at order $(1 - \kappa)^{-1}$ as $\kappa \to 1^-$ and must depend on $\kappa$.
- **Lean counterexamples (`Papers/arxiv_2303_01981/Benchmarks.lean`)**:
  - `Papers.arxiv_2303_01981.not_exists_kappa_indep_morrey_bmo_bilinear_const` (additive bilinear inequality, `main.tex` line 668)
  - `Papers.arxiv_2303_01981.not_exists_kappa_indep_morrey_bmo_bilinear_geom_const` (geometric-mean bilinear inequality, `main.tex` line 662)
- **Amended statements (`Papers/arxiv_2303_01981/MorreyBMOInterpolation.lean`)**:
  - `Papers.arxiv_2303_01981.memCubeMorrey_mul_and_norm_le_geom_bmo`
  - `Papers.arxiv_2303_01981.cubeMorreyNorm_mul_le_add_bmo` (with sharp AM–GM factor $1/2$)
  - `Papers.arxiv_2303_01981.cubeMorreyNorm_mul_le_mul_add_bmo` (with `(morreyBMOConst p (2 * p) n κ) ^ 2`)

---

### 4. Dimension Convention (`n ≥ 1`) and Real-Valued Logarithmic Powers (`Remark 1.2`)

- **Positive dimension (`1 ≤ n`)**: Throughout `main.tex` (lines 107, 262, 525), $\mathbb{N}$ denotes $\{1, 2, \dots\}$. In Lean, `n : ℕ` starts at `0`, and on the zero-dimensional space `EuclideanSpace ℝ (Fin 0)` (a singleton of volume `1`), every function is constant so `cubeBMONorm f = 0` identically while nonzero constants have positive $L^p$ and $L^{p,\kappa}$ norms, `‖x‖ = 0` everywhere, and `Real.log ‖x‖ = 0`. Accordingly, theorems that fail at `n = 0` (Remarks 1.1, 1.2, 2.3, 2.6(1), 2.6(3), 2.9, 2.11(1), Theorems 2.5 and 2.10, and the Morrey–$\mathrm{BMO}$ bilinear inequalities) carry the explicit hypothesis `(hn : 1 ≤ n)`.
- **Logarithmic powers in Remark 1.2 (`main.tex` line 134)**: Remark 1.2 states that for $\delta \ge 0$, $(\log |x|)^\delta \in \mathrm{BMO}(\mathbb{R}^n) \iff \delta \le 1$. Because $\log \|x\| < 0$ on the unit ball $\{\|x\| < 1\}$, real-valued powers for arbitrary real $\delta \ge 0$ require taking the absolute value of $\log \|x\|$, so `Papers.arxiv_2303_01981.memCubeBMO_abs_log_norm_rpow_iff` formalizes $x \mapsto |\log \|x\||^\delta$.

## Source & Attribution

- **Title**: *Several inequalities concerning interpolation in classical Fourier analysis*
- **Author(s)**: Runzhe Zhang, Hua Wang
- **Copyright**: Copyright © 2023 Runzhe Zhang, Hua Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.01981 (`arXiv:2303.01981`, formalized version `arXiv:2303.01981v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2303_01981` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The ambient space is `EuclideanSpace ℝ (Fin n)` endowed with the Euclidean norm `‖x‖` and $n$-dimensional Lebesgue measure `MeasureTheory.volume`. Axis-parallel cubes, weak Lebesgue spaces $WL^p(\mathbb{R}^n)$, bounded mean oscillation $\mathrm{BMO}(\mathbb{R}^n)$, Morrey spaces $L^{p,\kappa}(\mathbb{R}^n)$, and weak Morrey spaces $WL^{p,\kappa}(\mathbb{R}^n)$ are defined directly on `EuclideanSpace ℝ (Fin n)` and connected via exact norm and membership equivalences to `MeasureTheory.eLorentzNorm`, `TauCeti.bmoSeminorm` / `TauCeti.MemBMO`, and `MeasureTheory.eMorreySeminorm`.

Every theorem, quantitative remark, and bilinear application of `arXiv:2303.01981v1` is formalized:

- **Section 1 (Introduction)**:
  - Definitions and norm properties of $WL^p(\mathbb{R}^n)$, $\mathrm{BMO}(\mathbb{R}^n)$, $L^{p,\kappa}(\mathbb{R}^n)$, and $WL^{p,\kappa}(\mathbb{R}^n)$, together with the embeddings $L^p(\mathbb{R}^n) \subseteq WL^p(\mathbb{R}^n)$, $L^\infty(\mathbb{R}^n) \subseteq \mathrm{BMO}(\mathbb{R}^n)$, and $L^{p,\kappa}(\mathbb{R}^n) \subseteq WL^{p,\kappa}(\mathbb{R}^n)$.
  - **Remark 1.1**: strictness of $L^p(\mathbb{R}^n) \subsetneq WL^p(\mathbb{R}^n)$ via $F(x) = \|x\|^{-n/p}$ with $\|F\|_{WL^p} = |B(0, 1)|^{1/p}$.
  - **Remark 1.2**: strictness of $L^\infty(\mathbb{R}^n) \subsetneq \mathrm{BMO}(\mathbb{R}^n)$ via $x \mapsto \log \|x\|$, and the characterization $x \mapsto |\log \|x\||^\delta \in \mathrm{BMO}(\mathbb{R}^n) \iff \delta \le 1$ for $\delta \ge 0$.
  - **Remark 1.3**: scale endpoint identities $L^{p,0}(\mathbb{R}^n) = L^p(\mathbb{R}^n)$, $WL^{p,0}(\mathbb{R}^n) = WL^p(\mathbb{R}^n)$, and $L^{p,1}(\mathbb{R}^n) = L^\infty(\mathbb{R}^n)$ (via Lebesgue differentiation).
- **Subsection 2.1 (Lebesgue and $\mathrm{BMO}$ interpolation)**:
  - **Theorem 2.1**: $L^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq L^q(\mathbb{R}^n)$ with sharp constant $1$.
  - **Theorem 2.2**: $WL^p(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq L^q(\mathbb{R}^n)$ with sharp constant $(q / (q - p))^{1/q}$.
  - **Remark 2.3**: explicit nonvanishing functions attaining equality for the constants $1$ and $(q / (q - p))^{1/q}$.
  - **Theorem 2.4 (John–Nirenberg inequality)**: the John–Nirenberg inequality on axis-parallel cubes with explicit Grafakos constants $C_1 = e$ and $C_2 = (2^n e)^{-1}$ (proved from iterated Calderón–Zygmund decomposition).
  - **Theorem 2.5**: $L^p(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n) \subseteq L^q(\mathbb{R}^n)$ with the paper's exact closed-form constant $C(p, q, n)$.
  - **Remark 2.6(1) & (3)**: linear $\mathcal{O}(q)$ upper bound and logarithmic sharpness of $C(p, q, n)$ as $q \to \infty$, plus the Kozono–Taniuchi geometric-mean and additive bilinear estimates on $L^r(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$.
- **Subsection 2.2 (Morrey and $\mathrm{BMO}$ interpolation)**:
  - **Theorem 2.7**: $L^{p,\kappa}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq L^{q,\kappa}(\mathbb{R}^n)$ with sharp constant $1$.
  - **Theorem 2.8**: $WL^{p,\kappa}(\mathbb{R}^n) \cap L^\infty(\mathbb{R}^n) \subseteq L^{q,\kappa}(\mathbb{R}^n)$ with sharp constant $(q / (q - p))^{1/q}$.
  - **Remark 2.9**: exact attainment of $1$ on $L^{p,\kappa} \cap L^\infty$ and asymptotic optimality of $(q / (q - p))^{1/q}$ on $WL^{p,\kappa} \cap L^\infty$ for $0 < \kappa < 1$.
  - **Theorem 2.10, Remark 2.11(1), and Morrey–$\mathrm{BMO}$ bilinear estimates**: proved with an explicit $\kappa$-dependent constant `morreyBMOConst p q n κ` satisfying `morreyBMOConst p q n κ = O(q)` as $q \to \infty$ for every fixed $\kappa < 1$, together with sharpness of linear growth in $q$ and the Morrey Hölder product and Morrey–$\mathrm{BMO}$ bilinear inequalities. As documented in [Formalization Notes](#formalization-notes) and proved in `Benchmarks.lean`, indicator truncation does not preserve $\mathrm{BMO}(\mathbb{R}^n)$ (equation (2.9)), and the Morrey–$\mathrm{BMO}$ interpolation and bilinear constants necessarily depend on $(1 - \kappa)^{-1}$ as $\kappa \to 1^-$.

Purely expository background sentences in the second half of Remark 1.2 (citing Calderón–Zygmund and Riesz-potential operator bounds from Duoandikoetxea and Stein) and Remark 1.4 (citing Hardy–Littlewood maximal-operator and Cantor-type weak Morrey examples from Chiarenza–Frasca, Nakai, and Gunawan–Hakim–Nakai–Sawano), along with the open problems posed in Remarks 2.6(2) and 2.11(2), are literature commentary outside the paper's proved results.

## Section-to-Module Mapping

| Source section / item (`arXiv:2303.01981v1`) | Module | Key declarations |
|:--- |:--- |:--- |
| Coordinate-space John–Nirenberg (`C₁ = e`, `C₂ = (2^n e)⁻¹`), Calderón–Zygmund moment engines, dyadic average telescoping | `Papers/arxiv_2303_01981/Foundations.lean` | `volume_gt_sub_setAverage_closedBall_le`, `volume_gt_sub_setAverage_closedBall_le_of_memBMO`, `czBMOMomentConst`, `lintegral_rpow_le_czBMOMomentConst_of_memLp_memBMO`, `setLIntegral_closedBall_rpow_le_czBMOMomentConst_of_avg_le`, `abs_setAverage_closedBall_sub_le` |
| Section 1 (lines 107–136): cubes, $WL^p(\mathbb{R}^n)$, $\mathrm{BMO}(\mathbb{R}^n)$ | `Papers/arxiv_2303_01981/Spaces.lean` | `IsAxisCube`, `cubeAvg`, `MemWeakLp`, `weakLpNorm`, `eWeakLp_eq_eLorentzNorm`, `MemCubeBMO`, `cubeBMONorm`, `eCubeBMO_eq_bmoSeminorm` |
| Section 1 (lines 137–149), Remark 1.3: $L^{p,\kappa}(\mathbb{R}^n)$, $WL^{p,\kappa}(\mathbb{R}^n)$, $\kappa \in \{0, 1\}$ endpoints | `Papers/arxiv_2303_01981/MorreySpaces.lean` | `MemCubeMorrey`, `cubeMorreyNorm`, `eCubeMorrey_eq_eMorreySeminorm`, `MemWeakCubeMorrey`, `weakCubeMorreyNorm`, `eCubeMorrey_zero_kappa`, `eWeakCubeMorrey_zero_kappa`, `eCubeMorrey_one_kappa` |
| Section 1, Remarks 1.1 & 1.2; Subsection 2.2 statement-discrepancy counterexamples | `Papers/arxiv_2303_01981/Benchmarks.lean` | `radialWeakLpWitness`, `memWeakLp_radialWeakLpWitness`, `weakLpNorm_radialWeakLpWitness`, `not_memLp_radialWeakLpWitness`, `memCubeBMO_log_norm`, `not_memLp_top_log_norm`, `memCubeBMO_abs_log_norm_rpow_iff`, `not_memCubeBMO_indicator_truncNegLogNorm`, `not_exists_kappa_indep_morrey_bmo_const`, `exists_counterexample_paperMorreyBMOConst`, `not_exists_kappa_indep_morrey_bmo_bilinear_const`, `not_exists_kappa_indep_morrey_bmo_bilinear_geom_const` |
| Subsection 2.1: Theorems 2.1, 2.2, 2.4, 2.5 & Remarks 2.3, 2.6(1), 2.6(3) | `Papers/arxiv_2303_01981/LebesgueInterpolation.lean` | `memLp_and_lpNorm_le_of_inter_top`, `memLp_and_lpNorm_le_of_memWeakLp_inter_top`, `exists_attained_lp_inter_top_const_one`, `exists_attained_weakLp_inter_top_const`, `volumeReal_gt_sub_cubeAvg_le`, `exists_john_nirenberg_cube`, `lebesgueBMOConst`, `memLp_and_lpNorm_le_of_inter_bmo`, `exists_lebesgueBMOConst_le_mul_q`, `isBigO_lebesgueBMOConst_atTop`, `exists_memLp_inter_bmo_lpNorm_ge_mul_q`, `memLp_mul_and_lpNorm_le_geom_bmo`, `lpNorm_mul_le_add_bmo` |
| Subsection 2.2: Theorems 2.7, 2.8 & Remark 2.9 | `Papers/arxiv_2303_01981/MorreyInterpolation.lean` | `memCubeMorrey_and_norm_le_of_inter_top`, `memCubeMorrey_and_norm_le_of_weak_inter_top`, `exists_attained_morrey_inter_top_const_one`, `optimal_weakMorrey_inter_top_const` |
| Subsection 2.2: Theorem 2.10, Remark 2.11(1), Morrey & Morrey–$\mathrm{BMO}$ bilinear estimates | `Papers/arxiv_2303_01981/MorreyBMOInterpolation.lean` | `morreyBMOConst`, `memCubeMorrey_and_norm_le_of_inter_bmo`, `exists_morreyBMOConst_le_mul_q`, `isBigO_morreyBMOConst_atTop`, `exists_memCubeMorrey_inter_bmo_norm_ge_mul_q`, `memCubeMorrey_mul_and_norm_le`, `memCubeMorrey_mul_and_norm_le_geom_bmo`, `cubeMorreyNorm_mul_le_add_bmo`, `cubeMorreyNorm_mul_le_mul_add_bmo` |
