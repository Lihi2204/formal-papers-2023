# On the Fractional Musielak–Sobolev Spaces in $\mathbb{R}^d$: Embedding Results & Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2302.09073v1` by Anouar Bahrouni, Hlel Missaoui, and Hichem Ounaies.

## Source & Attribution

- **Title**: *On the fractional Musielak-Sobolev spaces in R d : Embedding results & applications*
- **Author(s)**: Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies
- **Copyright**: Copyright © 2024 Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09073 (`arXiv:2302.09073`, pinned version `arXiv:2302.09073v1`); DOI: https://doi.org/10.1016/j.jmaa.2024.128284; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2302.09073v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, claims, remarks, and Section 8.1 benchmark examples of `arXiv:2302.09073v1` (`main.tex`) unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Several minor statement discrepancies in `arXiv:2302.09073v1` (such as swapped complementary Simonenko exponents, tacit two-point $(A_1)$ continuity, subcritical upper growth $s g^+ < d$, and $(\mathcal{B}_f)$ in Theorems 1.2–1.3, whole-space $(S_+)$ scaling, a variable-exponent Luxemburg norm prefactor, and variational positivity of $b$ in Problem $(\mathcal{P})$) are documented collegially in [Formalization Notes](#formalization-notes) alongside standard-Lean-axioms counterexamples and repaired statements that carry all downstream theorems through to the weak-solution existence theorem (Theorem 1.6).

## Formalization Notes

All discrepancies noted below are local, repairable statement or proof adjustments in `main.tex` (`arXiv:2302.09073v1`). Every counterexample listed below is proved in `Papers/arxiv_2302_09073/Counterexamples.lean` or `Papers/arxiv_2302_09073/CounterexamplesWholeSpace.lean` solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with joint standing-hypothesis non-vacuity verified in `Papers.arxiv_2302_09073.assumesG14_nonvacuous` and `Papers.arxiv_2302_09073.thmv_nonvacuous`. With these sharp adjustments, all main theorems of the paper (Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 1.4, Theorem 1.5, and Theorem 1.6) hold in full.

### 1. Complementary Simonenko Exponent Order (Remark 2.4, Lemma 2.5(3),(5), Lemma 4.2(2))

- **Source location**: `main.tex:467-469` (Remark 2.4), `main.tex:498-505` (Lemma 2.5(3),(5)), and `main.tex:853` (Lemma 4.2(2)), `arXiv:2302.09073v1`.
- **Observation**: Because $t \mapsto \frac{t}{t - 1}$ is strictly decreasing on $(1, \infty)$, $1 < g^- \le g^+$ gives $\widetilde{g}^+ = \frac{g^+}{g^+ - 1} \le \frac{g^-}{g^- - 1} = \widetilde{g}^-$. Consequently, $\widetilde{g}^+$ is the *lower* Simonenko index of $\widetilde{\widehat{G}}_x$ and $\widetilde{g}^-$ is its *upper* Simonenko index:
  $$\widetilde{g}^+ \le \frac{\widetilde{\widehat{g}}(x,t) t}{\widetilde{\widehat{G}}(x,t)} \le \widetilde{g}^-.$$
  In Remark 2.4 (`main.tex:467-468`), Lemma 2.5(3) (`main.tex:498`), and Lemma 4.2(2) (`main.tex:853`), the roles of $\widetilde{g}^-$ and $\widetilde{g}^+$ are swapped; in Lemma 2.5(5) (`main.tex:502-505`), the scaling envelope for $\widetilde{\widehat{G}}_x$ writes $(g^-, g^+)$ instead of $(\widetilde{g}^+, \widetilde{g}^-)$.
- **Counterexamples**: `Papers.arxiv_2302_09073.rem1_and_lemAux1_2_counterexample` and `Papers.arxiv_2302_09073.lem1_5_counterexample`.
- **Repaired statements**: `Papers.arxiv_2302_09073.rem1_complement_repaired`, `Papers.arxiv_2302_09073.lem1_3_repaired`, `Papers.arxiv_2302_09073.lem1_5_repaired`, and `Papers.arxiv_2302_09073.lemAux1_repaired`.

### 2. Radial Density Monotonicity in Lemma 2.8

- **Source location**: `main.tex:521-523` (Lemma 2.8), `arXiv:2302.09073v1`.
- **Observation**: Lemma 2.8 states that under $(g_1)$–$(g_4)$,
  $$\bigl(g_{x,y}(\tau) - g_{x,y}(\sigma)\bigr)(\tau - \sigma) \ge 4 G_{x,y}\!\left(\frac{\tau - \sigma}{2}\right), \qquad \forall \tau, \sigma \in \mathbb{R} \setminus \{0\},\ x, y \in \mathbb{R}^d.$$
  This inequality requires the radial density $t \mapsto a(x, y, t)$ to be nondecreasing on $(0, \infty)$ (when $g^- < 2$, a decreasing radial density can still satisfy $(g_1)$–$(g_5)$, $(\mathcal{B}_f)$, and $(A_1)$ while violating Lemma 2.8). Taking $d = 3$, $s = 1/2$, $g^- = g^+ = 3/2$, and $a(x, y, t) = t^{-1/2}$ (so $G_{x,y}(t) = \frac{2}{3}|t|^{3/2}$) at $\tau = 9$, $\sigma = 1$ gives $(g(9) - g(1))(9 - 1) = (3 - 1)\cdot 8 = 16 < \frac{64}{3} = 4 G\bigl(\frac{9 - 1}{2}\bigr)$. Lemma 2.8 is invoked in the paper's proof of Lemma 7.5 (`main.tex:1284, 1288`); in our formalization of Lemma 7.5 (`lemps_palais_smale`), monotonicity of the Musielak modular derivative suffices directly without invoking Lemma 2.8.
- **Counterexample**: `Papers.arxiv_2302_09073.lem55_counterexample` (with $d = 3$, $s = 1/2$, $g^- = g^+ = 3/2$, $a(x,y,t) = t^{-1/2}$, $\tau = 9$, $\sigma = 1$).
- **Repaired statement**: `Papers.arxiv_2302_09073.lem55_repaired` (under `MonotoneOn (a x y) (Ioi 0)`).

### 3. Subcritical Upper Bound $s g^+ < d$, $(\mathcal{B}_f)$, and Two-Point Local Continuity $(A_1)$ in Sobolev Embeddings

- **Source location**: `main.tex:554-558` (Lemma 2.10(2)), `main.tex:575-582` (Theorem 2.13), `main.tex:316-331` (Theorem 1.1), and `main.tex:340, 345` (Theorems 1.2 and 1.3), `arXiv:2302.09073v1`.
- **Observation**:
  1. Standing assumption $(g_4)$ (`main.tex:428`) writes $s g^- < d$ and $g^+ < g^-_* = \frac{d g^-}{d - s g^-}$, which allows $s g^+ \ge d$ (e.g. $d = 2$, $s = 2/3$, $g^- = 2$, $g^+ = 3 < g^-_* = 6$, where $s g^+ = 2 = d$). Lemma 2.10 (`main.tex:554`) explicitly assumes $g^-, g^+ \in (1, d/s)$ (i.e. $s g^+ < d$), and without $s g^+ < d$ the upper conjugate exponent $g^+_* = \frac{d g^+}{d - s g^+}$ is nonpositive or undefined and polynomial upper scaling of $\widehat{G}_x^*$ fails (for the double-phase kernel $a(x,y,t) = 1 + t$, i.e. $G_{x,y}(t) = |t|^2/2 + |t|^3/3$, in $d = 2, s = 2/3$, $\widehat{G}_x^*$ grows exponentially and fails polynomial scaling bounds for every pair of finite exponents).
  2. As in the cited literature (Harjulehto–Hästö, Chapter 6; Azroul–Benkirane–Shimi–Srati), Sobolev embeddings in variable-exponent and Musielak spaces require two-point local $(A_1)$ continuity (`MeasureTheory.TwoPointA1`). Without $(A_1)$, a two-point kernel with a diagonal jump between $x = y$ and $x \neq y$ satisfies $(g_1)$–$(g_5)$ and $(\mathcal{B}_f)$ while violating both the bounded-domain continuous embedding Theorem 2.13(1) and the whole-space continuous embedding Theorem 1.1(1).
  3. Theorems 1.2 and 1.3 (`main.tex:340, 345`) also omit $(\mathcal{B}_f)$ on $G_{x,y}$ from their statement hypotheses while invoking $(\mathcal{B}_f)$ on $\widehat{G}_x$ (as well as Theorem 1.1) in their proofs (`main.tex:953, 1013, 1048`).
- **Counterexamples**: `Papers.arxiv_2302_09073.lem2_2_without_subcritical_upper_counterexample` and `Papers.arxiv_2302_09073.thm2_and_thm1_without_twoPointA1_counterexample`.
- **Repaired statements**: `Papers.arxiv_2302_09073.lem2_2`, `Papers.arxiv_2302_09073.thm2_bounded_continuous_embedding`, `Papers.arxiv_2302_09073.thm2_bounded_compact_embedding`, `Papers.arxiv_2302_09073.thm1_1_continuous_embedding`, and `Papers.arxiv_2302_09073.thm1_2_continuous_embedding` (carried explicitly in `thm_comp1`, `thm_compact`, `thm_lions_sobolev`, `thm_lions`, `thm_strauss`, and `thm_weak_solution_exists`).

### 4. Whole-Space $(S_+)$ Convergence (Proposition 2.16)

- **Source location**: `main.tex:633-639` (Proposition 2.16), `arXiv:2302.09073v1`.
- **Observation**: On $\Omega = \mathbb{R}^d$, the homogeneous Gagliardo seminorm modular derivative $J'_{s, G_{x,y}}$ scales differently from the $L^{\widehat{G}_x}(\mathbb{R}^d)$ norm. For $d = 3$, $s = 1/2$, and $G_{x,y}(t) = |t|^2 / 2$, shifted $L^2$-mass-preserving dilations $v_k(x) = 2^{-3k/2} \varphi(2^{-k} x - c_k)$ converge weakly to $0$ in $W^{1/2, 2}(\mathbb{R}^3)$ and satisfy $\langle J'_{1/2, G}(v_k), v_k - 0 \rangle = 2^{-k} [v_0]_{1/2,2}^2 \to 0$, yet $\|v_k\|_{L^2(\mathbb{R}^3)} = \|\varphi\|_{L^2(\mathbb{R}^3)} > 0$. Strong convergence in $W^{s, G_{x,y}}(\Omega)$ holds either when $\limsup \langle (J'_{s, G} + \widehat{I}'_G)(u_n), u_n - u \rangle \le 0$ or when $u_n \to u$ strongly in $L^{\widehat{G}_x}(\Omega)$ (which holds in Section 7 via the compact embedding Theorem 1.2).
- **Counterexample**: `Papers.arxiv_2302_09073.prop_s_plus_unrepaired_counterexample`.
- **Repaired statements**: `Papers.arxiv_2302_09073.prop_s_plus_repaired_joint` and `Papers.arxiv_2302_09073.prop_s_plus_repaired_of_strong`.

### 5. Normalization Prefactor in Lemma 7.2

- **Source location**: `main.tex:1244-1248` (Lemma 7.2), `arXiv:2302.09073v1`.
- **Observation**: Under the $1/r(x)$-normalized variable-exponent modulars $\int \frac{1}{r(x)} |v(x)|^{r(x)}\,dx$, taking constant exponents $h_1 \equiv 9$, $h_2 \equiv 2$ ($h_1 h_2 \equiv 18$) and $u = \mathbf{1}_B$ on a ball $B \subset \mathbb{R}^d$ of measure $|B| = 18$ gives $\int_B \frac{1}{18} |u|^{18}\,dx = 1$, hence $\|u\|_{L^{h_1 h_2}} = 1$, whereas $\int_B \frac{1}{2} (|u|^9 / \lambda)^2\,dx = 9/\lambda^2$ gives $\||u|^{h_1}\|_{L^{h_2}} = 3 > 2 = \|u\|_{L^{h_1 h_2}}^{h_1^-} + \|u\|_{L^{h_1 h_2}}^{h_1^+}$. Inserting the prefactor $(\max(1, h_1^+))^{1/h_2^-}$ restores the inequality in full generality.
- **Counterexample**: `Papers.arxiv_2302_09073.lempx_unrepaired_counterexample`.
- **Repaired statement**: `Papers.arxiv_2302_09073.lempx_repaired`.

### 6. Variational Positivity of $b$ in Theorem 1.6 (and Proof-Internal Note on $\delta^+ p^+ = g^-_*$)

- **Source location**: `main.tex:389-398`, `main.tex:1252-1314` (Lemma 7.4, Lemma 7.5, Theorem 1.6), `arXiv:2302.09073v1`.
- **Observation**:
  1. `main.tex:392-398` requires only $b \in L^{\delta'(\cdot)}(\mathbb{R}^d)$ (condition `(B)`). When $b(x) \le 0$ a.e., testing the weak formulation of Problem $(\mathcal{P})$ (`main.tex:1224-1242`) with $v = u$ forces $u = 0$ a.e., so no nontrivial weak solution exists; `main.tex:1309-1311` implicitly assumes a test function $v \in \mathbb{E}$ with $b(x) \ge 0$ a.e. on $\{v \ne 0\}$ and $\int_{\mathbb{R}^d} \frac{b(x)}{p(x)} |v|^{p(x)}\,dx > 0$ (`AssumesWeightBVar`, automatic when $b \ge 0$ a.e. via `assumesWeightBVar_of_nonneg` and implied by local ball positivity `AssumesWeightBPos` via `assumesWeightBVar_of_weightBPos`), ensuring $\inf_{\mathbb{E}} I < 0$ (`thm_weak_solution_exists_of_neg_energy`) and yielding a nontrivial global minimizer.
  2. *Proof-internal note on the critical endpoint $\delta^+ p^+ = g^-_*$*: `main.tex:389` allows the non-strict upper bound $\delta^+ p^+ \le g^-_*$. At equality $\delta^+ p^+ = g^-_*$, essential slow growth $\frac{1}{\delta(x) p(x)} |t|^{\delta(x) p(x)} \prec\prec \widehat{G}_x^*(t)$ fails (`thmv_critical_exponent_not_slow_growth`), blocking the source proof's direct call to compact embedding Theorem 1.3 on $L^{\delta(\cdot)p(\cdot)}(\mathbb{R}^d)$ (`main.tex:1256, 1299`). Nevertheless, the $C^1$ variational calculus (`VariationalCalculus.lean`), Lemma 7.4 (`lemv1_coercive`), Lemma 7.5 (`lemps_palais_smale`), and Theorem 1.6 (`thm_weak_solution_exists`) all hold at the paper's stated non-strict bound $\delta^+ p^+ \le g^-_*$: uniform pointwise domination $(\delta(x)p(x))^{-1} |t|^{\delta(x)p(x)} \le K(\widehat{G}_x(t) + \widehat{G}_x^*(t))$ (`varPower_q_pointwise_dom`) still yields the continuous embedding $\mathbb{E} \hookrightarrow L^{\delta(\cdot)p(\cdot)}(\mathbb{R}^d)$ (`problemSubcriticalEmbeddingCLM`), and truncating $b = b_k + r_k$ with $b_k = b \mathbf{1}_{B_k(0) \cap \{|b| \le k\}}$ together with Theorem 1.2 (`thm_comp1`) yields the convergence of the reaction terms in Lemma 7.5 and Theorem 1.6.
- **Counterexamples / Obstructions**: `Papers.arxiv_2302_09073.thmv_nonpos_weight_no_nontrivial_solution` and `Papers.arxiv_2302_09073.thmv_critical_exponent_not_slow_growth`.
- **Repaired statements & non-vacuity**: `Papers.arxiv_2302_09073.thm_weak_solution_exists`, `Papers.arxiv_2302_09073.thm_weak_solution_exists_of_neg_energy`, `Papers.arxiv_2302_09073.thm_weak_solution_exists_of_weightBPos`, and `Papers.arxiv_2302_09073.thmv_nonvacuous`.

### 7. Proof-Internal Notes on Theorem 1.4 and Theorem 1.5

- **Moving centers in the concentration claim (`main.tex:1149-1167`)**: Negating $\lim_{n\to\infty} \sup_{y \in \mathbb{R}^d} \int_{B_r(y)} \widehat{G}_x(|u_n|)\,dx = 0$ produces a sequence of centers $y_n \in \mathbb{R}^d$ along a subsequence (`Papers.arxiv_2302_09073.thm_lions_claim_repaired`) rather than a single fixed point $y_0 \in \mathbb{R}^d$. Both `Papers.arxiv_2302_09073.thm_lions_sobolev` and `Papers.arxiv_2302_09073.thm_lions` are proved in full generality without any extra hypothesis by combining lattice-cube coverings with superlinear modular interpolation.
- **Non-radial kernels in Theorem 1.5 (`main.tex:1189`)**: The radial equidistribution step (`main.tex:1189`) applies radial equidistribution directly to $\int_{\mathbb{R}^d} \widehat{G}_x(|u_n|)\,dx$ even when $x \mapsto \widehat{G}_x(t)$ is not radially invariant. Using the spatially uniform Orlicz minorant $C_1 \cdot \Phi_{g^-, g^+}(t) \le \widehat{G}_x(t)$ from $(g_4)$ and $(\mathcal{B}_f)$, `Papers.arxiv_2302_09073.thm_strauss` proves radial decay and compact embedding for general non-radial $G_{x,y}$.

## Module Architecture

### Paper Modules (`Papers/arxiv_2302_09073/`)

| Module | Description |
| :--- | :--- |
| `Assumptions.lean` | Standing hypotheses `(g_1)-(g_5)`, `$(\mathcal{B}_f)$`, `(A_1)`, `(1.1)`, `(G_1)`, `(G_2)`, open-domain extension `extendDensity`, `assumesG5_of_lt_dim`, and non-vacuity `assumesG14_nonvacuous`. |
| `Preliminaries.lean` | Section 2 preliminaries (`rem1_*`, `young_ineq`, `lem1_*`, `lem3`, `lemhol`, `lem55_repaired`, `rem2_*`, `lem2_*`, `lemAux`, `weak_diff_gagliardo`, `prop_s_plus_*`, `joint_norm_properties`) plus `lempx_repaired` and `rempx`. |
| `ContinuousEmbedding.lean` | Bounded Lipschitz embeddings (`thm2_bounded_*`), lattice-cube modular estimates (`thm1_claim_unit_sphere_sup_lt_top`), and whole-space continuous embeddings (`thm1_1_continuous_embedding`, `thm1_2_continuous_embedding`). |
| `WeightedSpace.lean` | Coercive/decaying potentials `(V_1)-(V_2)`, reflexive separable Banach space `WeightedFractionalMusielakSobolev` ($\mathbb{E}$), and Section 4 lemmas (`lem33`, `lemAux1_repaired`, `lem4`). |
| `CompactEmbedding.lean` | Uniform exterior tail control (`thm_comp1_claim`) and whole-space compact embeddings (`thm_comp1`, `thm_compact`). |
| `LionsAndStrauss.lean` | Lions-type concentration-compactness lemma (`thm_lions_claim_repaired`, `thm_lions_sobolev`, `thm_lions`), radial space `RadialFractionalMusielakSobolev`, and Strauss radial compact embedding (`thm_strauss`). |
| `VariationalCalculus.lean` | Variable-exponent densities, weak solution predicate `IsWeakSolution`, energy functional `energyFunctional`, `C¹` Fréchet derivative `energyFDeriv`, and critical-point equivalence `fderiv_energyFunctional_eq_zero_iff`. |
| `ReactionConvergence.lean` | Reaction-term truncation convergence (`tendsto_reaction_pairing_zero`, `tendsto_reaction_modular_diff`) up to the critical endpoint $\delta^+ p^+ \le g^-_*$. |
| `Application.lean` | Coercivity (`lemv1_coercive`), Palais–Smale compactness (`lemps_palais_smale`), variational and local positivity conditions (`AssumesWeightBVar`, `AssumesWeightBPos`), weak-solution existence (`thm_weak_solution_exists`, `thm_weak_solution_exists_of_neg_energy`, `thm_weak_solution_exists_of_weightBPos`), and joint non-vacuity witness (`thmv_nonvacuous`). |
| `Examples.lean` | Section 8.1 benchmark kernels: variable-exponent (`example1_variable_exponent`), spatially homogeneous Orlicz (`example2_orlicz`), and nonlocal double-phase + operator splitting (`example3_double_phase`, `example3_double_phase_operator_splitting`). |
| `Counterexamples.lean` | Standard-Lean-axioms counterexamples for Remark 2.4, Lemma 2.5(5), Lemma 4.2(2), Lemma 2.8, Theorem 2.13 / Theorem 1.1 without $(A_1)$, and Lemma 2.10(2) without $s g^+ < d$. |
| `CounterexamplesWholeSpace.lean` | Standard-Lean-axioms counterexamples for unrepaired whole-space Proposition 2.16, Lemma 7.2, Theorem 1.6 at $b \le 0$, and proof-internal slow-growth obstruction at $\delta^+ p^+ = g^-_*$. |

### Reusable Background Modules (`PaperLib/Analysis/MusielakSobolev/`)

- `MusielakFunction.lean`, `MusielakDuality.lean`, `BanachSpace.lean`: $N$-functions, Young's complementary functions, Simonenko indices, $\Delta_2$-condition, Musielak–Orlicz modulars, Luxemburg Banach spaces, and uniform convexity/reflexivity/separability.
- `MusielakBrezisLieb.lean`, `MusielakCalculus.lean`, `EuclideanPacking.lean`: Brezis–Lieb modular splitting, $C^1$ modular Fréchet derivatives, and disjoint ball packing in Euclidean spaces.
- `FractionalSpace.lean`, `FractionalCalculus.lean`, `FractionalTranslation.lean`: Gagliardo measures, fractional Musielak–Sobolev Banach spaces $W^{s, G_{x,y}}(\Omega)$, weak Gagliardo derivatives and $(S_+)$ property, and translation continuity.
- `FractionalConjugate.lean`, `ConjugateScaling.lean`, `BoundedEmbedding.lean`, `BoundedEmbeddingWitnesses.lean`: Donaldson–Trudinger fractional conjugates $\widehat{G}_x^*$, scaling and slow-growth comparisons, proved bounded-domain continuous and compact embeddings (under standard Lean axioms), and sharpness witnesses.

## Complete Source-to-Lean Cross-Reference

All Lean declarations in the paper modules reside in `namespace Papers.arxiv_2302_09073`.

| Paper Item (`main.tex`) | Lines | Lean Declaration(s) |
| :--- | :--- | :--- |
| Standing assumptions `(g_1)-(g_5)`, `$(\mathcal{B}_f)$`, `(A_1)`, `(1.1)`, `(G_1)`, `(G_2)` | `261-364`, `564-574` | `AssumesG14`, `AssumesG5`, `AssumesBf`, `MeasureTheory.TwoPointA1`, `AssumesCA`, `AssumesG1`, `AssumesG2`, `assumesG5_of_lt_dim`, `assumesG14_nonvacuous` |
| Potential assumptions `(V_1)-(V_2)` and weighted space $\mathbb{E}$ | `332-338`, `808-815` | `AssumesV1`, `AssumesV2`, `AssumesV12`, `WeightedFractionalMusielakSobolev` |
| Theorem 1.1(1) (Whole-space critical continuous embedding) | `316-318`, `738-785` | `criticalWholeSpaceEmbeddingCLM`, `thm1_1_continuous_embedding` |
| Theorem 1.1(2) (Whole-space subcritical continuous embedding) | `319-331`, `786-805` | `subcriticalWholeSpaceEmbeddingCLM`, `thm1_2_continuous_embedding` |
| Theorem 1.2 (Compact embedding $\mathbb{E} \hookrightarrow L^{\widehat{G}_x}(\mathbb{R}^d)$) | `339-341`, `897-980` | `weightedDiagEmbeddingCLM`, `thm_comp1` |
| Theorem 1.3 (Compact embedding $\mathbb{E} \hookrightarrow L^{\widehat{A}_x}(\mathbb{R}^d)$ under `(G_1)` or `(G_2)`) | `344-364`, `981-1084` | `weightedSubcriticalEmbeddingCLM`, `thm_compact` |
| Theorem 1.4 (Lions-type vanishing lemma) | `367-375`, `1085-1176` | `thm_lions_sobolev`, `thm_lions` |
| Radial space $W^{s, G_{x,y}}_{\mathrm{rad}}(\mathbb{R}^d)$ & Theorem 1.5 (Strauss radial compact embedding) | `376-383`, `1177-1222` | `IsRadiallySymmetricFn`, `IsRadiallySymmetric`, `RadialFractionalMusielakSobolev`, `radialSubcriticalEmbeddingCLM`, `thm_strauss` |
| Theorem 1.6 (Existence of nontrivial weak solution to Problem $(\mathcal{P})$) | `385-398`, `1305-1315` | `AssumesProblemExponents`, `AssumesWeightBVar`, `AssumesWeightBPos`, `thm_weak_solution_exists`, `thm_weak_solution_exists_of_neg_energy`, `thm_weak_solution_exists_of_weightBPos`, `thmv_nonvacuous` |
| Definition 2.1 (Generalized $N$-function $G_{x,y}$) | `440-447` | `MeasureTheory.IsNFunction`, `MeasureTheory.IsGenNFunction`, `MeasureTheory.IsGenNFunctionDensity`, `MeasureTheory.twoPointNFunctionOfDensity` |
| Definition 2.2 ($\Delta_2$-condition) | `448-451` | `MeasureTheory.SatisfiesDelta2`, `MeasureTheory.HasUniformScalingBoundsOn` |
| Definition 2.3 (Equation (2.2), Complementary function $\widetilde{G}_{x,y}$) | `452-460` | `MeasureTheory.nComplement`, `MeasureTheory.genComplement` |
| Remark 2.4 (Simonenko bounds, complementary bounds, $\Delta_2$, Young's inequality) | `465-476` | `rem1_diag_simonenko`, `rem1_complement_repaired`, `rem1_delta2`, `young_ineq` |
| Musielak–Orlicz modular & Luxemburg space $L^{\widehat{G}_x}(\Omega)$ | `478-493` | `MeasureTheory.musielakIntegral`, `MeasureTheory.musielakLuxemburgNorm`, `MeasureTheory.MusielakOrliczSpace` |
| Lemma 2.5(1)–(5) (Scaling bounds for $\widehat{G}_x$ and $\widetilde{\widehat{G}}_x$) | `494-507` | `lem1_1`, `lem1_2`, `lem1_3_repaired`, `lem1_4`, `lem1_5_repaired` |
| Lemma 2.6 (Norm-modular upper bound $\|u\| \le J(u) + 1$) | `508-511` | `lem3` |
| Lemma 2.7 (Musielak–Orlicz Hölder inequality (2.6)) | `513-519` | `lemhol` |
| Lemma 2.8 (Two-point flux monotonicity lower bound $(g(\tau) - g(\sigma))(\tau - \sigma) \ge 4 G((\tau - \sigma)/2)$) | `521-523` | `lem55_repaired` |
| Fractional Musielak–Sobolev space $W^{s, G_{x,y}}(\Omega)$ & Remark 2.9 | `525-543` | `MeasureTheory.FractionalMusielakSobolev`, `rem2_banach_separable_reflexive` |
| Fractional Sobolev conjugate $\widehat{G}_x^*$ & Lemma 2.10(1)–(3) | `544-563` | `MeasureTheory.fracSobolevConjugate`, `MeasureTheory.fracSobolevConjugateExp`, `lem2_1`, `lem2_2`, `lem2_3` |
| Definition 2.11 (Fractional boundedness condition $(\mathcal{B}_f)$) | `564-569` | `AssumesBf`, `MeasureTheory.UniformUnitBoundsOn` |
| Definition 2.12 ($\widehat{A}_x \prec\prec \widehat{B}_x$, Essential slow growth) | `570-574` | `MeasureTheory.EssentialSlowGrowthOn` |
| Theorem 2.13(1),(2) (Bounded-domain continuous & compact embeddings) | `575-582` | `thm2_bounded_continuous_embedding`, `thm2_bounded_compact_embedding` |
| Lemma 2.14 (Auxiliary $N$-function $\widehat{R}_x$ and slow-growth comparison) | `583-615` | `lemAux`, `lemAux_uniform` |
| Definition 2.15 (Fractional Musielak $g_{x,y}$-Laplacian & functional $J_{s, G_{x,y}}$) | `617-632` | `twoPointFlux`, `MeasureTheory.fracGagliardoModular`, `MeasureTheory.fracGagliardoFDeriv`, `weak_diff_gagliardo` |
| Proposition 2.16 ($(S_+)$-type property of $J'_{s, G_{x,y}}$) | `633-639` | `prop_s_plus_repaired_joint`, `prop_s_plus_repaired_of_strong` |
| Remark 3.1, Lemma 3.2, Lemma 3.3 (Joint modular norm properties) | `645-737` | `MeasureTheory.FractionalMusielakSobolev.jointLuxemburgNorm`, `joint_norm_properties` |
| Claim (`main.tex:749-750`, Unit-sphere conjugate modular bound $C < \infty$) | `749-772` | `cube_conjugate_modular_le_jointModular_rpow`, `thm1_claim_unit_sphere_sup_lt_top` |
| Lemma 4.1 (Norm-modular inequalities on $\mathbb{E}$) | `816-845` | `lem33` |
| Lemma 4.2 (Unit-ball complementary scaling bounds) | `847-876` | `lemAux1_repaired` |
| Lemma 4.3 (Indicator norm bounds on finite-measure subsets) | `877-896` | `lem4` |
| Claim (`main.tex:911-930`, Uniform exterior ball modular decay (4.7)) | `911-973` | `thm_comp1_claim` |
| Claim (`main.tex:1149-1167`, Concentration centers in Lions' lemma) | `1149-1167` | `thm_lions_claim_repaired` |
| Definition 7.1 (Weak solution of Problem $(\mathcal{P})$ & $C^1$ energy $I$) | `1224-1242` | `IsWeakSolution`, `energyFunctional`, `energyFDeriv`, `hasFDerivAt_energyFunctional`, `contDiff_one_energyFunctional`, `fderiv_energyFunctional_eq_zero_iff` |
| Lemma 7.2 & Remark 7.3 (Weighted variable-exponent norm bound) | `1244-1251` | `lempx_repaired`, `rempx` |
| Lemma 7.4 (Coercivity and lower boundedness of $I$) | `1252-1266` | `lemv1_coercive` |
| Lemma 7.5 (Palais–Smale condition for $I$) | `1267-1304` | `lemps_palais_smale` |
| Section 8.1 Examples `(1)`, `(2)`, `(3)` & double-phase operator splitting | `1320-1350` | `example1_variable_exponent`, `example2_orlicz`, `example3_double_phase`, `example3_double_phase_operator_splitting` |

## Statement Discrepancies & Counterexamples

Full mathematical details, `main.tex:<line>` citations, repaired Lean statements, and standard-Lean-axioms counterexamples are documented in [Formalization Notes](#formalization-notes):

1. `Papers.arxiv_2302_09073.rem1_and_lemAux1_2_counterexample` & `Papers.arxiv_2302_09073.lem1_5_counterexample` — reversed complementary Simonenko exponents in Remark 2.4, Lemma 2.5(3),(5), and Lemma 4.2(2).
2. `Papers.arxiv_2302_09073.lem55_counterexample` — radial density monotonicity hypothesis needed in Lemma 2.8 when $g^- < 2$.
3. `Papers.arxiv_2302_09073.lem2_2_without_subcritical_upper_counterexample` & `Papers.arxiv_2302_09073.thm2_and_thm1_without_twoPointA1_counterexample` — explicit $s g^+ < d$, $(\mathcal{B}_f)$, and Harjulehto–Hästö two-point $(A_1)$ hypotheses in Lemma 2.10(2), Theorem 2.13, Theorem 1.1, Theorem 1.2, and Theorem 1.3.
4. `Papers.arxiv_2302_09073.prop_s_plus_unrepaired_counterexample` — mass-preserving dilation obstruction to Proposition 2.16 for $J'_{s, G}$ alone on $\mathbb{R}^d$.
5. `Papers.arxiv_2302_09073.lempx_unrepaired_counterexample` — $(\max(1, h_1^+))^{1/h_2^-}$ prefactor in Lemma 7.2.
6. `Papers.arxiv_2302_09073.thmv_nonpos_weight_no_nontrivial_solution` & `Papers.arxiv_2302_09073.thmv_critical_exponent_not_slow_growth` — variational positivity of $b$ in Theorem 1.6 and proof-internal slow-growth obstruction to compact embedding Theorem 1.3 at $\delta^+ p^+ = g^-_*$.
