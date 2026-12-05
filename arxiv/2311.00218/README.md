# Nonlocal 1-Laplacian Equation with $L^1$-Data (`arXiv:2311.00218v1`)

Lean 4 formalization of Dingding Li and Chao Zhang, *On the solutions of nonlocal 1-Laplacian equation with $L^1$-data*, Discrete Contin. Dyn. Syst. (2024), DOI `10.3934/dcds.2023148`, `arXiv:2311.00218v1` (`main.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or megatheorems.

## Source & Attribution

- **Title**: *On the solutions of nonlocal 1-Laplacian equation with $L^1$-data*
- **Author(s)**: Dingding Li, Chao Zhang
- **Copyright**: Copyright © 2023 Dingding Li, Chao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.00218 (`arXiv:2311.00218v1`); DOI: https://doi.org/10.3934/dcds.2023148; Discrete and Continuous Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2311.00218v1` (`main.tex`).
- **Carrier generality**: Formalized for an arbitrary nontrivial finite-dimensional real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]`), bounded smooth open domain `Ω : Set E` (`IsSmoothOpenDomain Ω`, `Bornology.IsBounded Ω`), fractional order `0 < s < 1`, and nonnegative source `f ∈ L¹(Ω)`.
- **Summary of statement notes**: All main results (`lem_3_1_memWspZero_one`, `pro_3_2_lorentz_sol`, `the_3_4_subseq_convergence`, and `the_1_2_exists_nonlocalOneLaplaceSol`) are proved unconditionally under standard Lean axioms. Three claims in Section 3 (the reversed inclusion remark after Lemma 3.1, the global $\mathbb{R}^N \times \mathbb{R}^N$ tail bound in Proposition 3.3 and `(3.8)`, and the $L^q(\Omega)$ boundedness of $\{u_p\}$ in the remark after Theorem 3.5) fail under the paper's standing assumptions; formal counterexamples and sharp repairs are proved and documented in [`## Formalization Notes`](#formalization-notes).

## Formalization Notes

### 1. Reversed Fractional Sobolev Inclusion in the Remark after Lemma 3.1

- **Source location**: `main.tex:415–421` (remark following Lemma 3.1, `arXiv:2311.00218v1`).
- **Source statement**: Suggests that applying Hölder's inequality in `(3.1)` rather than Young's inequality yields the continuous inclusion $W_0^{s',1}(\Omega) \subset W_0^{s,p}(\Omega)$ for $0 < s' < s < 1$ and $p \in (1, 2)$.
- **Mathematical note**: For every $p > 1$ and $0 < s' < s < 1$, the scaling exponent of the seminorm $[u]_{W^{s,p}(\mathbb{R}^N)}$ is $s - N/p > s' - N$ (the scaling exponent of $[u]_{W^{s',1}(\mathbb{R}^N)}$). Consequently, concentrating a smooth bump at fine scales or summing disjoint rescaled bumps on $\Omega = B_1(0) \subset E$ produces functions in $W_0^{s',1}(B_1(0)) \setminus W_0^{s,p}(B_1(0))$ and violates any continuous embedding bound $[u]_{W^{s,p}(E)} \le C \lVert u \rVert_{W^{s',1}(E)}$.
- **Formal disproof (`Papers/arxiv-2311.00218/Embedding.lean`)**:
  - `Papers.«arxiv-2311.00218».rem_3_1_not_continuous_wsp`: for any nontrivial finite-dimensional real inner product space $E$, $p > 1$, and $0 < s' < s < 1$, there is no constant $C \in \mathbb{R}$ such that $[u]_{W^{s,p}(E)} \le C \lVert u \rVert_{W^{s',1}(E)}$ for all $u \in W_0^{s',1}(B_1(0))$.
  - `Papers.«arxiv-2311.00218».rem_3_1_not_subset_wsp`: constructs an explicit disjoint-bubble series $u \in W_0^{s',1}(B_1(0))$ with $u \notin W_0^{s,p}(B_1(0))$.
- **Downstream impact**: Theorem 3.5 only relies on the forward uniform embedding $W_0^{s,p}(\Omega) \hookrightarrow W_0^{s',1}(\Omega)$ (`Papers.«arxiv-2311.00218».lem_3_1_memWspZero_one`), which holds as stated.

### 2. Global $\mathbb{R}^N \times \mathbb{R}^N$ Difference-Quotient Tail Bound in Proposition 3.3 and `(3.8)`

- **Source location**: `main.tex:429–442` (Proposition 3.3) and `main.tex:468–473` (`(3.8)`, `arXiv:2311.00218v1`).
- **Source statement**: For a renormalized solution $u_p$ of $(-\Delta)_p^s u_p = f$ with $0 \le f \in L^1(\Omega)$ and $s p < N$, Proposition 3.3 asserts the global $\mathbb{R}^N \times \mathbb{R}^N$ tail bound
  $$\mathrm{meas}\!\left(\left\{(x,y) \in \mathbb{R}^N \times \mathbb{R}^N : \frac{|u_p(x) - u_p(y)|}{|x-y|^{N/p + s}} > h\right\}\right) \le C h^{\frac{N(1-p)}{N-s}}$$
  for all $h > 0$, deduced via `(3.8)`, which claims $\Phi(k,0) \le C M^{N/(N-sp)} k^{N(1-p)/(N-sp)}$ on $\mathbb{R}^N \times \mathbb{R}^N$.
- **Mathematical note**: Because $u_p = 0$ a.e. on $\mathbb{R}^N \setminus \Omega$ (which has infinite Lebesgue measure), whenever $\{x \in \Omega : u_p(x) > k\}$ has positive measure, the product $\{x \in \Omega : u_p(x) > k\} \times \{y \in \mathbb{R}^N \setminus \Omega : u_p(y) = 0\}$ lies in the defining set of $\Phi(k,0)$, forcing $\Phi(k,0) = +\infty$. Similarly, on $\Omega = B_1(0)$ with constant datum $f \equiv 1$ and $s p^2 < N$, the global product set $\{(x,y) \in \mathbb{R}^N \times \mathbb{R}^N : |u_p(x)-u_p(y)| / |x-y|^{N/p+s} > h\}$ contains a shell product of volume $\gtrsim h^{-N/(N/p+s)}$ as $h \to 0^+$. Since $N/(N/p+s) > N(p-1)/(N-s)$ precisely when $s p^2 < N$, the global $\mathbb{R}^N \times \mathbb{R}^N$ bound fails as $h \to 0^+$.
- **Formal disproof (`Papers/arxiv-2311.00218/Counterexamples.lean`)**:
  - `Papers.«arxiv-2311.00218».erratum_pro_3_2_phi_top` and unconditional witness `Papers.«arxiv-2311.00218».erratum_pro_3_2_phi_top_exists`: prove $\Phi(k,0) = \top$ whenever $\mathrm{meas}(\Omega) < \infty$, $u = 0$ a.e. on $\Omega^c$, and $\mathrm{meas}\{x \in \Omega : u(x) > k\} > 0$ (and unconditionally for a nonnegative renormalized solution on $B_1(0)$ with $f \equiv 1$).
  - `Papers.«arxiv-2311.00218».erratum_pro_3_2_nonvacuous`: exhibits concrete parameters $s = 1/4$, $p = 3/2$ satisfying $0 < s < 1 < p$ and $s p^2 < N$ in every nontrivial finite-dimensional inner product space $E$.
  - `Papers.«arxiv-2311.00218».erratum_pro_3_2_global_false`: constructs a nonnegative renormalized solution $u$ on $\Omega = B_1(0)$ with $f \equiv 1$ for which no $C \in \mathbb{R}$ bounds the global $\mathbb{R}^N \times \mathbb{R}^N$ tail by $C h^{N(1-p)/(N-s)}$ for all $h > 0$.
- **Repaired statement (`Papers/arxiv-2311.00218/Asymptotics.lean`)**:
  - `Papers.«arxiv-2311.00218».pro_3_2_strip_tail`: proves the tail bound on the finite-measure interaction strip $A_\Omega = (\Omega \times \Omega_0) \cup (\Omega_0 \times \Omega)$ ($\Omega_0 = \Omega + B_1(0)$), where $\mathrm{meas}(A_\Omega) < \infty$ and $\Phi_{A_\Omega}(k,0) \le 2 \mathrm{meas}(\Omega_0) \mathrm{meas}\{x \in \Omega : |u_p(x)| > k\}$. This strip estimate is precisely what Theorem 3.5 invokes to bound `fracFlux p s u` uniformly in $L^q(A_\Omega)$ (`Papers.«arxiv-2311.00218».uniform_eLpNorm_fracFlux_le`).

### 3. Unboundedness of $\{u_p\}$ in $L^q(\Omega)$ in the Remark after Theorem 3.5

- **Source location**: `main.tex:639–641` (remark following Theorem 3.5, `arXiv:2311.00218v1`).
- **Source statement**: Claims that since $p > 1$ and $u_p \in L^{\frac{N(p-1)}{N-sp},\infty}(\Omega)$, the solution family $\{u_p\}$ is bounded in $L^q(\Omega)$ for all $1 \le q < \frac{N}{N-s} < \frac{N}{N-sp}$.
- **Mathematical note**: While $u_p \in L^{\frac{N(p-1)}{N-sp},\infty}(\Omega)$ for each fixed $p > 1$, the Lorentz exponent $\frac{N(p-1)}{N-sp}$ vanishes as $p \to 1^+$. Only the $(p-1)$-power flux $\{|u_p|^{p-2} u_p\}$ is uniformly bounded in $L^{\frac{N}{N-s},\infty}(\Omega)$ and hence in $L^q(\Omega)$ for $1 \le q < \frac{N}{N-s}$. For a constant positive source $f \equiv c_0$ on $\Omega = B_1(0)$ with $c_0$ sufficiently large relative to a bump test function's seminorm, coercivity forces $\int_{B_1(0)} |u_{p_n}| \ge c_0^{-1} 2^{p_n/(p_n-1)} \to +\infty$ as $p_n \to 1^+$, so $\int_{B_1(0)} |u_{p_n}|^q \to +\infty$ for every $q \ge 1$.
- **Formal disproof (`Papers/arxiv-2311.00218/Counterexamples.lean`)**:
  - `Papers.«arxiv-2311.00218».erratum_rem_after_3_4_unbounded`: constructs $c_0 > 0$, $p_n \to 1^+$, and nonnegative renormalized solutions $u_n$ on $B_1(0)$ with $f \equiv c_0$ such that for every $q \ge 1$, $|u_n|^q \in L^1(B_1(0))$ and $\int_{B_1(0)} |u_n|^q \to +\infty$.
- **Repaired statement (`Papers/arxiv-2311.00218/Asymptotics.lean`)**:
  - `Papers.«arxiv-2311.00218».uniform_eLpNorm_powerFlux_le` and `Papers.«arxiv-2311.00218».rem_3_4_powerFlux_bdd`: prove uniform boundedness in $L^q(\Omega)$ ($1 \le q < N/(N-s)$) for the power-flux sequence $\{|u_{p_n}|^{p_n-2} u_{p_n}\}$, which is the bound actually invoked in the proof of Theorem 3.5 and Section 4 Step 5.

### 4. Remark 3.4 Parameter Range and Definition 2.1 Truncation-Shell Normalization

- **Remark 3.4 (`main.tex:508–511`)**: Remark 3.4 restricts $p \in (1, 2)$, implicitly requiring $s p < N$ so the critical fractional Sobolev exponent $p^* = Np/(N - sp)$ in Proposition 3.3 stays finite and positive. When $\dim E = 1$ and $s \in [1/2, 1)$, $s \cdot p$ reaches $1$ inside $(1, 2)$; hence `Papers.«arxiv-2311.00218».rem_3_3_uniform_bounds` establishes uniformity across $p \in (1, p_0]$ for any $p_0 > 1$ with $s p_0 < \dim E$ (sufficient for all $p \to 1^+$), and `Papers.«arxiv-2311.00218».rem_3_3_uniform_bounds_two` specializes this to the full interval $p \in (1, 2)$ whenever $\dim E \ge 2$.
- **Definition 2.1 (`main.tex:235–264`, `main.tex:248`, `main.tex:298–337`)**: The minor subscript slip in Definition 2.1(2) (`main.tex:248`, writing $|u(x)-u(y)|^{p-1}$ instead of $|u_p(x)-u_p(y)|^{p-1}$) is normalized in `MeasureTheory.IsRenormalizedFracPLaplaceSol` (`Papers.«arxiv-2311.00218».def_2_1_iff_isRenormalizedFracPLaplaceSol`). In addition, `IsRenormalizedFracPLaplaceSol` pairs clauses (1)–(3) printed in `main.tex:235–264` with the standard unit-height truncation-shell decay condition $\lim_{h \to \infty} [T_{h+1}(u) - T_h(u)]_{W^{s,p}(E)} = 0$ from `[ZZ20]`/`[DMOP99]`, reflecting the paper's reliance on weak-approximation limits $T_k(u_{n,p}) \to T_k(u_p)$ in Lemma 2.4 (`main.tex:306–337`). Theorem 1.2 (`Papers.«arxiv-2311.00218».the_1_2_exists_nonlocalOneLaplaceSol`) is proved unconditionally with no `IsRenormalizedFracPLaplaceSol` assumption, and all counterexample witnesses satisfy the full `IsRenormalizedFracPLaplaceSol` predicate.

## Module Architecture

### Paper Formalization (`Papers.«arxiv-2311.00218»`)

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv-2311.00218.lean`](Papers/arxiv_2311_00218/) | Top-level umbrella re-exporting all modules of the formalization |
| [`Defs.lean`](Papers/arxiv_2311_00218/Defs.lean) | Unit neighborhood `interactionNbr`, strip `interactionStrip`, test space `IsW1InftyZero`, `evalCompactEReal`, `truncFlux`, `finiteFlux`, Definition 1.1 (`IsNonlocalOneLaplaceSol`), Definition 2.1 bridge, Remark 2.2, Lemmas 2.3 and 2.4 |
| [`Embedding.lean`](Papers/arxiv_2311_00218/Embedding.lean) | Lemma 3.1 uniform embedding $W_0^{s,p}(\Omega) \hookrightarrow W_0^{s',1}(\Omega)$ (`lem_3_1_memWspZero_one_Icc`, `lem_3_1_memWspZero_one`) and remark after Lemma 3.1 counterexamples (`rem_3_1_not_continuous_wsp`, `rem_3_1_not_subset_wsp`) |
| [`Asymptotics.lean`](Papers/arxiv_2311_00218/Asymptotics.lean) | `powerFlux`, `fracFlux`, Proposition 3.3 Lorentz regularity and repaired strip tail (`pro_3_2_levelSet_le`, `pro_3_2_lorentz_sol`, `pro_3_2_strip_tail`), Remark 3.4 (`rem_3_3_uniform_bounds`, `rem_3_3_uniform_bounds_two`), uniform $L^q$ flux bounds (`uniform_eLpNorm_fracFlux_le`, `uniform_eLpNorm_powerFlux_le`, `rem_3_4_powerFlux_bdd`) |
| [`Counterexamples.lean`](Papers/arxiv_2311_00218/Counterexamples.lean) | Formal disproofs of `(3.8)` (`erratum_pro_3_2_phi_top`, `erratum_pro_3_2_phi_top_exists`), global Proposition 3.3 (`erratum_pro_3_2_global_false`, `erratum_pro_3_2_nonvacuous`), weak-to-renormalized implication (`isRenormalizedFracPLaplaceSol_of_isWeakFracPLaplaceSol`), and Remark after Theorem 3.5 (`erratum_rem_after_3_4_unbounded`) |
| [`Convergence.lean`](Papers/arxiv_2311_00218/Convergence.lean) | Weak-times-strong pairing convergence, finite-measure weak compactness in `WeakSpace`, a.e. convergence via $\theta(u_p)$, and Theorem 3.5 (`the_3_4_subseq_convergence`) |
| [`LimitProperties.lean`](Papers/arxiv_2311_00218/LimitProperties.lean) | Good level sets (`exists_good_level_ge`), Section 4 Step 1 (`step_1_trunc_memWspZero`), Step 2 (`step_2_truncFlux_eLpNorm_le_one`), Step 3 (`step_3_truncFlux_sign_eq`) |
| [`LimitProblem.lean`](Papers/arxiv_2311_00218/LimitProblem.lean) | Section 4 Step 5 (`step_5_variational_ineq`), Theorem 1.2 existence (`exists_nonneg_nonlocalOneLaplaceSol`, `the_1_2_exists_nonlocalOneLaplaceSol`), and unit-ball non-triviality witness (`exists_not_zero_nonlocalOneLaplaceSol_ball`) |

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib.Analysis.Sobolev.FractionalEmbedding` — uniform Poincaré inequalities for $W_0^{s,p}(\Omega)$ and Rellich–Kondrachov compact embedding on bounded domains.
- `PaperLib.Analysis.Sobolev.CriticalFractionalEmbedding` — critical fractional Sobolev inequality $W_0^{s,p}(\Omega) \hookrightarrow L^{p^*}(\Omega)$ ($s p < N$) with uniform constants on $[1, p_0]$.
- `PaperLib.Analysis.FractionalPLaplacian.{WspMollification,SmoothDensity}` — Friedrichs mollification and smooth compactly supported density in $W_0^{s,p}(\Omega)$ on bounded smooth domains.
- `PaperLib.Analysis.FractionalPLaplacian.{WeakOperator,WeakDirichlet}` — weak fractional $p$-Laplacian operator, Minty–Browder / direct-method existence, and nonnegativity of weak solutions.
- `PaperLib.Analysis.FractionalPLaplacian.{RenormalizedDirichlet,RenormalizedEstimates,RenormalizedExistence}` — renormalized solutions for $L^1$ data, test-function extensions, energy estimates, and existence of nonnegative renormalized solutions.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Def 1.1 / `(4.2)` (`lines 150–182`) | `IsNonlocalOneLaplaceSol`, `interactionNbr`, `interactionStrip`, `truncFlux`, `finiteFlux`, `isNonlocalOneLaplaceSol_zero` | Faithful |
| Thm 1.2 (`lines 187–190`) | `exists_nonneg_nonlocalOneLaplaceSol`, `the_1_2_exists_nonlocalOneLaplaceSol`, `exists_not_zero_nonlocalOneLaplaceSol_ball` | Faithful |
| Rem after Thm 1.2 (`lines 192–194`) | `IsNonlocalOneLaplaceSol` | Prose commentary explaining condition (5) monotonicity/nonnegativity |
| Def 2.1 (`lines 235–264`) | `def_2_1_iff_isRenormalizedFracPLaplaceSol` (`IsRenormalizedFracPLaplaceSol`) | Normalized (`## Formalization Notes` §4) |
| Rem 2.2 (`lines 266–270`) | `rem_2_2_test_extension` | Faithful |
| Lem 2.3 (`lines 278–297`) | `lem_2_3_symmTrunc_gap` | Faithful |
| Lem 2.4 (`lines 298–337`) | `lem_2_4_symmTrunc_energy` | Faithful |
| Lem 3.1 (`lines 346–413`) | `lem_3_1_memWspZero_one_Icc`, `lem_3_1_memWspZero_one` | Faithful |
| Rem after Lem 3.1 (`lines 415–421`) | `rem_3_1_not_continuous_wsp`, `rem_3_1_not_subset_wsp` | Disproved (`## Formalization Notes` §1) |
| Prop 3.3 (`lines 429–507`) | `pro_3_2_levelSet_le`, `pro_3_2_lorentz_sol`, `pro_3_2_strip_tail`, `erratum_pro_3_2_phi_top`, `erratum_pro_3_2_phi_top_exists`, `erratum_pro_3_2_global_false` | Part 1 faithful; Part 2 global bound disproved & repaired on $A_\Omega$ (`## Formalization Notes` §2) |
| Rem 3.4 (`lines 508–511`) | `rem_3_3_uniform_bounds`, `rem_3_3_uniform_bounds_two` | Faithful on $(1, p_0]$ with $s p_0 < \dim E$, and $(1, 2)$ when $\dim E \ge 2$ (`## Formalization Notes` §4) |
| Thm 3.5 (`lines 513–638`) | `the_3_4_subseq_convergence`, `uniform_eLpNorm_fracFlux_le`, `uniform_eLpNorm_powerFlux_le` | Faithful |
| Rem after Thm 3.5 (`lines 639–641`) | `erratum_rem_after_3_4_unbounded`, `rem_3_4_powerFlux_bdd` | Disproved for $\{u_p\}$ & repaired for $\{|u_p|^{p-2} u_p\}$ (`## Formalization Notes` §3) |
| Sec 4 Steps 1–4 (`lines 662–888`) | `step_1_trunc_memWspZero`, `step_2_truncFlux_eLpNorm_le_one`, `step_3_truncFlux_sign_eq`, `the_3_4_subseq_convergence` | Faithful |
| Sec 4 Step 5 (`lines 891–1128`) | `step_5_variational_ineq` | Faithful |
