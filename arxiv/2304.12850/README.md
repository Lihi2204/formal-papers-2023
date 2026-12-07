# Existence and nonexistence of minimizer for Thomas-Fermi-Dirac-von Weizsäcker model on lattice graph

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yong Liu, Jun Wang, Kun Wang, and Wen Yang, *"Existence and nonexistence of minimizer for Thomas-Fermi-Dirac-von Weizsäcker model on lattice graph"* (`arXiv:2304.12850`). All mathematical definitions, intermediate lemmas, and main theorems (Theorems 1.1, 1.2, and 1.4) are proved completely in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Formalization Notes

The notes below record the mathematical statement and proof discrepancies encountered while formalizing Yong Liu, Jun Wang, Kun Wang, and Wen Yang, *"Existence and nonexistence of minimizer for Thomas-Fermi-Dirac-von Weizsäcker model on lattice graph"* (`arXiv:2304.12850`, DOI `10.1016/j.jde.2025.113360`; compiled source `Thomas-Fermi-discrete.tex`).

All counterexamples below compile in [`ErrataExamples.lean`](Papers/arxiv_2304_12850/ErrataExamples.lean) on the paper's genuine lattice, functional, and liquid-drop carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Constant Factor in the Gradient Length $|\nabla u|(x)$ (Section 1, line 338)

- **Compiled source**: Line 333 defines $\Gamma(u, v)(x) := \sum_{y \sim x} \frac{1}{2}(u(y) - u(x))(v(y) - v(x))$ and $\Gamma(u) := \Gamma(u, u)$, and lines 338–339 write
  $$|\nabla u|(x) := \sqrt{\Gamma(u)(x)} = \frac{1}{2}\left(\sum_{y \in \mathbb{V},\, y \sim x} (u(y) - u(x))^2\right)^{1/2}.$$
- **Note**: Pulling $\frac{1}{2}$ outside the square root produces $\frac{1}{\sqrt{2}}$, not $\frac{1}{2}$ (lines 349, 353, 857, 1023, and 1030 consistently use $|\nabla u(x)|^2 = \Gamma(u)(x) = \frac{1}{2}\sum_{y \sim x}(u(y)-u(x))^2$).
- **Counterexample**: On $\mathbb{Z}^3$ with $u = \delta_0$ at $x = 0$, $\sqrt{\Gamma(u)(0)} = \sqrt{3}$ whereas $\frac{1}{2}\sqrt{\sum_{y \sim 0}(u(y)-u(0))^2} = \frac{\sqrt{6}}{2}$; proved in `Papers.arxiv_2304_12850.erratum_grad_norm_factor`.
- **Formalized definition**: `Papers.arxiv_2304_12850.latticeGradSq` matches $\Gamma(u, u)(x) = \frac{1}{2}\sum_{y \sim x}(u(y)-u(x))^2$.

---

### 2. Ambient vs. Subset Supremum in $\mathrm{diam}(\Omega)$ (Section 2, line 479)

- **Compiled source**: Line 479 writes
  $$\textrm{diam}(\Omega) := \sup_{x,y \in \mathbb{Z}^3} d(x, y).$$
- **Note**: Taking the supremum over $x, y \in \mathbb{Z}^3$ yields $+\infty$ for every subset $\Omega \subset \mathbb{Z}^3$. In Section 5 (Lemma 5.3 / (5.7), lines 1283–1321), the argument relies on the subset diameter $\sup_{x,y \in \Omega} d(x, y)$ (so that $R < \frac{1}{2}\mathrm{diam}(\Omega)$ implies $\Omega \not\subseteq B_R(x)$ and $\mathrm{diam}(\Omega) \gtrsim V^{1/3}$).
- **Counterexample**: For any $N \in \mathbb{N}$ there exist $x, y \in \mathbb{Z}^3$ with $d(x,y) \ge N$, whereas for $\Omega = \{0\}$ the subset diameter is `latticeDiam {0} = 0` and $|\{0\} \cap B_2(0)| = 1 < 3$; proved in `Papers.arxiv_2304_12850.erratum_diam_ambient_unbounded`.
- **Formalized definition & repair**: `Papers.arxiv_2304_12850.latticeDiam` defines the subset diameter $\max_{x,y \in \Omega} \|x - y\|_1$, validating `card_le_seven_mul_latticeDiam_cube` and `card_inter_intL1Ball_ge_of_isLatticeConnected` (`LiquidDrop.lean`).

---

### 3. Inequality Direction and Uniformity in Proof of Lemma 3.1 (Section 3, lines 629–643)

- **Compiled source**: Lines 629–635 estimate
  $$(\theta - \theta^{4/3}) \sum_{y \in \mathbb{Z}^3} \varphi(y)^{8/3} \le (\theta - \theta^{4/3}) \|\varphi\|_{\ell^2(\mathbb{Z}^3)}^{8/3} \le (\theta - \theta^{4/3}) m^{4/3}$$
  for $\theta > 1$ using $\|\varphi\|_{\ell^{8/3}}^{8/3} \le \|\varphi\|_{\ell^2}^{8/3} = m^{4/3}$, and lines 638–643 pick $m$ small after fixing $\theta > 1$ before applying the bound at $\theta = m / m_1$ for arbitrary $m_1 \in (0, m)$.
- **Note**: Because $\theta > 1$ implies $\theta - \theta^{4/3} < 0$, replacing $\sum |\varphi|^{8/3}$ by its upper bound $m^{4/3}$ reverses the inequality. Moreover, fixing $m$ after fixing $\theta$ does not establish uniformity as $\theta = m / m_1 \to \infty$.
- **Counterexample**: For every $m > 0$ and $\theta > 1$, the two-site profile $u = \sqrt{m/2}(\delta_0 + \delta_{e_1})$ satisfies $u \in \ell^2(\mathbb{Z}^3)$, $\|u\|_{\ell^2}^2 = m$, and
  $$(\theta - \theta^{4/3}) m^{4/3} < (\theta - \theta^{4/3}) \sum_{y \in \mathbb{Z}^3} |u(y)|^{8/3};$$
  proved in `Papers.arxiv_2304_12850.erratum_lemma5_1_sign_reversal`.
- **Amended proof**: `Papers.arxiv_2304_12850.tfdwInf_lt_mul_of_lt` and `Papers.arxiv_2304_12850.tfdwInf_lt_add` (`SmallMassExistence.lean`) obtain the lower bound $\sum |\varphi|^{8/3} \ge \frac{1}{2} c_0 m_1^{5/3}$ from $I_{m_1} \le -c_0 m_1^{5/3}$ (`exists_tfdwInf_le_neg_mul_rpow`), control $\mathcal{E}(\varphi)$, $\sum |\varphi|^{10/3}$, and $D(\varphi, \varphi)$ in powers of $m_1$ via the discrete Gagliardo–Nirenberg and Hardy–Littlewood–Sobolev inequalities, and factor $\theta^{5/3} - \theta$ and $\theta^2 - \theta$ by $\theta^{4/3} - \theta$ to obtain a uniform threshold $m_* > 0$ valid for all $0 < m_1 < m \le m_*$.

---

### 4. Poincaré Lower Bound and $E'(\varphi_n)\varphi_n = 0$ in Proof of Theorem 1.1 Step 1 (Section 3, lines 683–704)

- **Compiled source**: Lines 683–686 deduce $E(\varphi_n) \ge \sum |\nabla \varphi_n|^2 - \sum \varphi_n^{8/3} \ge C m - m^{4/3}$ from the $H^1$–$\ell^2$ norm equivalence (1.9) and (2.3), line 687 asserts $E'(\varphi_n)\varphi_n = 0$ for an arbitrary minimizing sequence $\{\varphi_n\}$ (writing coefficient $1$ on $\sum |\nabla \varphi_n|^2$ in line 689), and lines 697–704 deduce $C m - m^{4/3} \le \lim_{n \to \infty} E(\varphi_n) \le \lim_{n \to \infty} \frac{5}{3} m \|\varphi_n\|_{\ell^\infty}^{2/3}$ to bound $\|\varphi_n\|_{\ell^\infty}$ away from $0$.
- **Note**: On the infinite lattice $\mathbb{Z}^3$, (1.9) equates $\|u\|_{H^1}^2 = \mathcal{E}(u) + \|u\|_{\ell^2}^2$ with $\|u\|_{\ell^2}^2$, not $\mathcal{E}(u)$ alone; there is no discrete Poincaré inequality $\mathcal{E}(u) \ge C \|u\|_{\ell^2}^2$. Consequently, for small $m > 0$, $I_m \le -c_0 m^{5/3} < 0 < C m - m^{4/3}$, so no minimizing sequence can satisfy $E(\varphi_n) \ge C m - m^{4/3}$ eventually (nor need arbitrary minimizing sequences satisfy $E'(\varphi_n)\varphi_n = 0$).
- **Counterexamples**:
  1. For every $C > 0$ and $m > 0$, radial tent profiles `tfdwTentProfile m N` satisfy $\|u\|_{\ell^2}^2 = m$ and $\mathcal{E}(u) < C m$ (`Papers.arxiv_2304_12850.erratum_no_poincare_lattice`).
  2. For every $C > 0$, sufficiently small $m > 0$ satisfies $I_m < C m - m^{4/3}$, so every minimizing sequence satisfies $E(\varphi_n) < C m - m^{4/3}$ eventually (`Papers.arxiv_2304_12850.erratum_theorem1_3_lower_bound_false`).
- **Amended proof**: `Papers.arxiv_2304_12850.exists_isTfdwMinimizer_of_small_mass` (`SmallMassExistence.lean`) establishes non-vanishing directly from $I_m \le -c_0 m^{5/3} < 0$, giving $\frac{1}{2} c_0 m^{5/3} \le \sum_y |\varphi_n(y)|^{8/3} \le m \|\varphi_n\|_{\ell^\infty}^{2/3}$ for large $n$.

---

### 5. Nonnegativity Assumption in Lemma 4.1 (Section 4, line 773)

- **Compiled source**: Lemma 4.1 (lines 771–775) states that for every minimizer $\varphi$ and every $x \in \mathbb{Z}^3$, $\varphi(x) \in [0, (4/5)^{3/2}]$ and $-\varphi^2(x) \lesssim F(\varphi^2) \le 0$ (after passing from $\varphi$ to $|\varphi|$ in the proof via $E(|\varphi|) \le E(\varphi)$).
- **Note**: Since $E(-\varphi) = E(\varphi)$ and $\|-\varphi\|_{\ell^2}^2 = \|\varphi\|_{\ell^2}^2$, $-|\varphi|$ is also a minimizer whenever $\varphi$ is, so $\varphi(x) \ge 0$ fails without a nonnegativity hypothesis whenever $m > 0$.
- **Counterexample**: Taking any small-mass minimizer $\varphi$ with $m > 0$ from `exists_isTfdwMinimizer_of_small_mass`, $\psi = -|\varphi|$ is also a mass-$m$ TFDW minimizer with $\psi(x_0) < 0$ at some site $x_0 \in \mathbb{Z}^3$; proved in `Papers.arxiv_2304_12850.erratum_lemma4_1_sign_needed`.
- **Amended statements**: `Papers.arxiv_2304_12850.abs_le_of_isTfdwMinimizer` proves $|\varphi(x)| \le (4/5)^{3/2}$ and $-\frac{1}{4}\varphi(x)^2 \le F(\varphi(x)^2) \le 0$ for every minimizer, and `Papers.arxiv_2304_12850.mem_Icc_of_isTfdwMinimizer_of_nonneg` proves $\varphi(x) \in [0, (4/5)^{3/2}]$ under the hypothesis `∀ x, 0 ≤ φ x` (`LargeMassNonexistence.lean`).

---

### 6. Shift Condition $|d| > 1$ in Proof of Lemma 5.2(ii) (Section 5, line 1254)

- **Compiled source**: Lines 1251–1263 split a disconnected minimizer $\Omega = \Omega_1 \cup \Omega_2$ and define $\widehat{\Omega} = \Omega_1 + (d + \Omega_2)$ with $|d| > 1$, asserting $|\partial \widehat{\Omega}| = |\partial \Omega_1| + |\partial \Omega_2|$, $|\widehat{\Omega}| = |\Omega_1| + |\Omega_2| = V$, and strictly smaller Coulomb energy than $\Omega$.
- **Note**: Requiring only $|d| > 1$ allows $d + \Omega_2$ to intersect $\Omega_1$, become adjacent to $\Omega_1$, or move closer to $\Omega_1$, failing cardinality preservation and increasing $E(\widehat{\Omega})$.
- **Counterexamples**:
  1. For $\Omega_1 = \{0\}$, $\Omega_2 = \{(2,0,0)\}$, and $d = (-2,0,0)$ ($\|d\|_1 = 2 > 1$), $\Omega_1 \cup \Omega_2$ is disconnected yet $|\Omega_1 \cup (d + \Omega_2)| = 1 \ne 2$ (`Papers.arxiv_2304_12850.erratum_lemma3_2_shift_not_disjoint`).
  2. For $\Omega_1 = \{0\}$, $\Omega_2 = \{(3,0,0)\}$, and $d = (-2,0,0)$ ($\|d\|_1 = 2 > 1$), $\Omega_1 \cup \Omega_2$ is disconnected and cardinality equals $2$, yet $E(\Omega_1 \cup (d + \Omega_2)) = 4 > \frac{8}{3} = E(\Omega_1 \cup \Omega_2)$ (`Papers.arxiv_2304_12850.erratum_lemma3_2_shift_energy_increases`).
- **Amended proof**: `Papers.arxiv_2304_12850.isLatticeConnected_of_isLiquidDropMinimizer` (`LiquidDrop.lean`) shifts $\Omega_2$ by an axis vector $t = (4R + 3) e_1$ where $\Omega \subseteq B^1_R(0)$, guaranteeing disjointness, non-adjacency, and strictly increased pairwise distances $\|a - (b + t)\|_1 > \|a - b\|_1$.

## Source & Attribution

- **Title**: *Existence and nonexistence of minimizer for Thomas-Fermi-Dirac-von Weizsäcker model on lattice graph*
- **Author(s)**: Yong Liu, Jun Wang, Kun Wang, Wen Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2304.12850 (`arXiv:2304.12850v2`); DOI: https://doi.org/10.1016/j.jde.2025.113360; *Journal of Differential Equations* (compiled source: `Thomas-Fermi-discrete.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Completeness & axioms**: All compiled formalizable definitions, lemmas, and main theorems in Sections 1–5 of `Thomas-Fermi-discrete.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical shared carriers**:
  - The 3-dimensional integer lattice $\mathbb{Z}^3$ is modeled on `Fin 3 → ℤ` with nearest-neighbor graph `SimpleGraph.intLatticeGraph 3`, $\ell_1$/$\ell_\infty$ norms and distances `Combinatorics.Grid.intL1Norm`, `Combinatorics.Grid.intL1Dist`, `Combinatorics.Grid.intLInfNorm`, `Combinatorics.Grid.intLInfDist`, balls `intL1Ball`/`intLInfBall`, and spheres `intL1Sphere` from `PaperLib.Combinatorics.Grid.IntLattice`.
  - Discrete Loomis–Whitney and Gagliardo–Nirenberg interpolation bounds on $\mathbb{Z}^3$ (`tsum_abs_rpow_eight_thirds_le`, `tsum_abs_rpow_ten_thirds_le`, `rpow_tsum_abs_rpow_twelve_fifths_le`) are imported from `PaperLib.Analysis.Sobolev.DiscreteLattice`.
  - Discrete $\ell^p$ monotonicity, Brézis–Lieb missing-term limits, nonlocal Brézis–Lieb splitting, and the discrete Hardy–Littlewood–Sobolev inequality on $\mathbb{Z}^N$ (`MeasureTheory.discreteL1RieszSum`, `exists_discreteL1RieszSum_le`, `tendsto_discreteL1RieszSum_abs_rpow_sub`, `tendsto_tsum_abs_rpow_sub`, `rpow_tsum_abs_rpow_le_of_le`) are imported from `PaperLib.MeasureTheory.Integral.DiscreteRiesz`.
- **Statement discrepancies**: Six discrepancies found during formalization of the compiled source (together with explicit repairs and Lean counterexamples) are recorded in `## Formalization Notes` and verified in [`ErrataExamples.lean`](Papers/arxiv_2304_12850/ErrataExamples.lean).

## Source-to-Module Map

| Source section / label | Description | Lean module | Main declaration(s) |
|:--- |:--- |:--- |:--- |
| Sec. 1 (L326–390), (1.9) | Discrete $\Delta$, $\Gamma$, $\lvert\nabla u\rvert^2$, $\mathcal{E}(u)$, $\ell^2$, $H^1$ norm equivalence | [`Defs.lean`](Papers/arxiv_2304_12850/Defs.lean) | `latticeLaplacian`, `latticeGamma`, `latticeGradSq`, `latticeDirichletEnergy`, `latticeL2Sq`, `MemLatticeL2`, `latticeH1Sq`, `MemLatticeH1`, `memLatticeH1_iff_memLatticeL2`, `latticeH1Sq_equiv_latticeL2Sq` |
| (1.10), (1.12), (1.13), Sec. 3 (L595–600) | Potential $F(s) = s^{5/3} - s^{4/3}$, Coulomb $D$, TFDW energy $E(\varphi)$, infimum $I_m$ | [`TfdwEnergy.lean`](Papers/arxiv_2304_12850/TfdwEnergy.lean) | `tfdwPot`, `tfdwPot_min_le`, `tfdwPot_min_lt`, `tfdwCoulomb`, `tfdwEnergy`, `tfdwInf`, `IsTfdwMinimizer`, `tfdwEnergy_abs_le`, `neg_quarter_mul_le_tfdwEnergy` |
| Sec. 1 (L368), Lemma 2.1, (1.11), (5.3) | Interior vertex boundary, $\lvert\partial B^1_R\rvert = 4R^2+2$, $\lvert B^1_R\rvert$, liquid drop functional | [`BallCounting.lean`](Papers/arxiv_2304_12850/BallCounting.lean) | `latticeVertexBoundary`, `card_intL1Sphere_three`, `three_mul_card_intL1Ball_three`, `card_intL1Ball_three_real`, `liquidDropCoulomb`, `liquidDropEnergy`, `liquidDropInf`, `IsLiquidDropMinimizer` |
| Lemma 2.2, Lemma 2.3, (2.3), Lemma 2.5, (4.1) | Brézis–Lieb, nonlocal Brézis–Lieb, $\ell^p$ monotonicity, discrete HLS, scaling, $\ell^2$-continuity, subadditivity, two-profile splitting | [`Preliminaries.lean`](Papers/arxiv_2304_12850/Preliminaries.lean) | `discrete_brezis_lieb_subset`, `discrete_nonlocal_brezis_lieb`, `discrete_lp_mono`, `discrete_hardy_littlewood_sobolev`, `tfdwEnergy_sqrt_smul`, `tendsto_tfdwEnergy_of_tendsto_latticeL2Sq`, `tfdwInf_add_le`, `tfdwEnergy_split_le_of_isTfdwMinimizer`, `tendsto_tfdwEnergy_sub` |
| (4.5), (4.4) | Radial tent profile $\psi_n$, $I_m \le 0$, small-mass bound $I_m \le -c_0 m^{5/3}$ | [`TentProfile.lean`](Papers/arxiv_2304_12850/TentProfile.lean) | `tfdwTentDenom`, `tfdwTentProfile`, `latticeL2Sq_tfdwTentProfile`, `latticeDirichletEnergy_tfdwTentProfile_le`, `tfdwInf_nonpos`, `exists_tfdwInf_le_neg_mul_rpow` |
| Sec. 3: (3.2), Lemma 3.1, Theorem 1.1 | Strict mass scaling and subadditivity of $I_m$, peak attainment, small-mass existence | [`SmallMassExistence.lean`](Papers/arxiv_2304_12850/SmallMassExistence.lean) | `tfdwInf_lt_mul_of_lt`, `tfdwInf_lt_add`, `exists_abs_eq_sup_of_memLatticeL2`, `exists_isTfdwMinimizer_of_small_mass` |
| Sec. 4: Lemma 4.1, Lemma 4.2, Lemma 4.3, Theorem 1.2 | Pointwise bound $(4/5)^{3/2}$, shell coupling, mass concentration ($C_0=128$), nonexistence for $m > 186624$ | [`LargeMassNonexistence.lean`](Papers/arxiv_2304_12850/LargeMassNonexistence.lean) | `abs_le_of_isTfdwMinimizer`, `mem_Icc_of_isTfdwMinimizer_of_nonneg`, `sum_sdiff_ball_sq_ge_of_isTfdwMinimizer`, `sum_union_ball_sq_ge_of_isTfdwMinimizer`, `latticeL2Sq_le_two_mul_ball_of_isTfdwMinimizer`, `not_isTfdwMinimizer_of_gt`, `exists_no_tfdwMinimizer_of_large_mass` |
| Sec. 2 (L469–480), Sec. 5: Lemma 5.1, Lemma 5.2, Lemma 5.3, Theorem 1.4 | Connectedness, diameter, liquid drop subadditivity, $E(V) \le V$, minimizer connectedness, $\frac{1}{6}V\log V$ Coulomb bound, nonexistence for $V > 3136$ | [`LiquidDrop.lean`](Papers/arxiv_2304_12850/LiquidDrop.lean) | `IsLatticeConnected`, `latticeDiam`, `card_le_seven_mul_latticeDiam_cube`, `liquidDropInf_add_le`, `liquidDropInf_le_self`, `isLatticeConnected_of_isLiquidDropMinimizer`, `card_inter_intL1Ball_ge_of_isLatticeConnected`, `liquidDropCoulomb_ge_of_isLatticeConnected`, `liquidDropCoulomb_ge_of_isLiquidDropMinimizer`, `not_isLiquidDropMinimizer_of_ge`, `exists_no_liquidDropMinimizer_of_large_volume` |
| Source discrepancy counterexamples | Counterexamples on genuine carriers for all compiled statement discrepancies | [`ErrataExamples.lean`](Papers/arxiv_2304_12850/ErrataExamples.lean) | `erratum_grad_norm_factor`, `erratum_diam_ambient_unbounded`, `erratum_lemma5_1_sign_reversal`, `erratum_no_poincare_lattice`, `erratum_theorem1_3_lower_bound_false`, `erratum_lemma4_1_sign_needed`, `erratum_lemma3_2_shift_not_disjoint`, `erratum_lemma3_2_shift_energy_increases` |
