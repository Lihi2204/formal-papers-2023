# An analogue of Mahler's transference theorem for multiplicative Diophantine approximation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oleg N. German, *An analogue of Mahler's transference theorem for
multiplicative Diophantine approximation* (`arXiv:2301.01646v1`, submitted 2023-01-04).

## Formalization Notes

All references below are to Oleg N. German, *An analogue of Mahler's transference theorem for
multiplicative Diophantine approximation* (`arXiv:2301.01646v1`, 2023-01-04, `main.tex`). Both
Dyson's linear transference inequality (Eq. (4)) and German's multiplicative
transference inequality (Eq. (5)) hold unconditionally as
stated for all $m, n \ge 1$ with $m + n \ge 3$. Three statements in the preprint (the zero-vector
case of $\Pi'(\mathbf{z}) \le |\mathbf{z}|$, Theorem 2—which `main.tex` line 399 calls the main
result of the paper—and the parallelepiped characterization in Eq. (23)) require mild
non-degeneracy hypotheses that are noted below together with compiling counterexamples and repaired
formulations.

### 1. Zero-vector case of $\Pi'(\mathbf{z}) \le |\mathbf{z}|$ (Section 1, `main.tex` lines 222–225)

- **Source statement**: For every $\mathbf{z} \in \mathbb{Z}^k$,
  $|\mathbf{z}|^{1/k} \le \Pi'(\mathbf{z}) \le |\mathbf{z}|$.
- **Note**: At $\mathbf{z} = \mathbf{0} \in \mathbb{Z}^k$ ($k \ge 1$), one has
  $\Pi'(\mathbf{0}) = \prod_{i=1}^k \max(1, 0)^{1/k} = 1 > 0 = |\mathbf{0}|$.
- **Counterexample**: `Papers.arxiv_2301_01646.not_vecPiPrime_le_norm_int_zero` in
  `Papers/arxiv_2301_01646/MultiplicativeTransference.lean` proves
  `¬ vecPiPrime (fun _ : Fin k ↦ ((0 : ℤ) : ℝ)) ≤ ‖(0 : Fin k → ℤ)‖` for every `k > 0`.
- **Formalization**: Restrict the upper bound to nonzero integer vectors $\mathbf{z} \in \mathbb{Z}^k
  \setminus \{\mathbf{0}\}$, formalized in `Papers.arxiv_2301_01646.vecPiPrime_le_norm_of_int`
  (`Papers/arxiv_2301_01646/Basic.lean`). The lower bound $|\mathbf{z}|^{1/k} \le \Pi'(\mathbf{z})$
  holds for all $\mathbf{z} \in \mathbb{R}^k$ (`norm_rpow_le_vecPiPrime`).

### 2. Unprojected dual lattice point in Theorem 2 and Eq. (19) (Section 3, `main.tex` lines 401–420 and 500–502)

- **Source statement**: Theorem 2 (Eq. (17)) asserts that for arbitrary
  $\boldsymbol{\lambda} \in \mathbb{R}_+^m$ with $\Pi(\boldsymbol{\lambda}) \ge 1$ and arbitrary
  $\boldsymbol{\mu} \in \mathbb{R}_+^n$,
  $\mathcal{P}(\boldsymbol{\lambda}^\ast, \boldsymbol{\mu}^\ast) \cap \Lambda^\ast(\Theta) \neq \{\mathbf{0}\}$
  implies
  $c_1 \mathcal{P}(\hat{\boldsymbol{\lambda}}, \boldsymbol{\mu}) \cap \Lambda(\Theta) \neq \{\mathbf{0}\}$
  with $c_1 = (\sqrt{n+1})^{1/n}$. Its proof applies the orthogonal projection step
  Eq. (19) (`main.tex` lines 500–502):
  $\mathcal{P}(\boldsymbol{\lambda}^\ast, \boldsymbol{\mu}^\ast) \cap \Lambda^\ast \neq \{\mathbf{0}\}
  \implies \mathcal{P}(\boldsymbol{\lambda}^\ast_\downarrow, \boldsymbol{\mu}^\ast) \cap \Lambda^\ast_\downarrow \neq \{\mathbf{0}\}$.
- **Note**: When $\min_j \lambda_j < 1$ (so $p \ge 1$ coordinates are truncated), the kernel
  of the orthogonal projection onto the last $(m - p) + n$ coordinates contains integer vectors
  $(\mathbf{u}, \mathbf{0}) \in \Lambda^\ast(\Theta)$ supported on the $p$ truncated coordinates.
  Whenever $\lambda^\ast_{j_r} \ge 1$ for some $1 \le r \le p$, the dual vector
  $\mathbf{e}_{j_r} \in \Lambda^\ast(\Theta) \setminus \{\mathbf{0}\}$ lies in
  $\mathcal{P}(\boldsymbol{\lambda}^\ast, \boldsymbol{\mu}^\ast)$ yet projects to $\mathbf{0}$ in
  $\Lambda^\ast_\downarrow$, and the primal box
  $c_1 \mathcal{P}(\hat{\boldsymbol{\lambda}}, \boldsymbol{\mu})$ can meet $\Lambda(\Theta)$ only
  at $\mathbf{0}$.
- **Counterexample**: `Papers.arxiv_2301_01646.mult_mahler_unconditional_counterexample` in
  `Papers/arxiv_2301_01646/MultiplicativeMahler.lean` takes $m = 2$, $n = 2$ ($m + n = 4 \ge 3$),
  $\Theta = \frac{1}{2} I_2$, $\boldsymbol{\lambda} = (1/100, 100)$ ($\Pi(\boldsymbol{\lambda}) = 1$,
  $\hat{\boldsymbol{\lambda}} = (1, 1)$), and $\boldsymbol{\mu} = (1/10, 1/10)$, where
  $(1, 0, 0, 0) \in \mathcal{P}(\boldsymbol{\lambda}^\ast, \boldsymbol{\mu}^\ast) \cap
  \Lambda^\ast(\Theta) \setminus \{\mathbf{0}\}$, while both
  $\mathcal{P}(\boldsymbol{\lambda}^\ast_\downarrow, \boldsymbol{\mu}^\ast) \cap
  \Lambda^\ast_\downarrow = \{\mathbf{0}\}$ and
  $c_1 \mathcal{P}(\hat{\boldsymbol{\lambda}}, \boldsymbol{\mu}) \cap \Lambda(\Theta) = \{\mathbf{0}\}$.
- **Formalization**: Require the dual lattice point $\mathbf{w} \in \mathcal{P}(\boldsymbol{\lambda}^\ast,
  \boldsymbol{\mu}^\ast) \cap \Lambda^\ast(\Theta)$ to satisfy the permutation-independent
  condition `(∃ i : Fin n, w (Sum.inr i) ≠ 0) ∨ (∃ j : Fin m, w (Sum.inl j) ≠ 0 ∧ 1 ≤ lam j)`,
  formalized in `Papers.arxiv_2301_01646.mult_mahler_transference`: the first disjunct
  ($\mathbf{y} \neq \mathbf{0}$) ensures a nonzero orthogonal projection in $\Lambda^\ast_\downarrow$,
  while when $\mathbf{y} = \mathbf{0}$ the second disjunct forces
  $1 \le \lambda_j \le \prod_k \lambda_k \prod_i \mu_i$, so Minkowski's convex body theorem
  already yields a nonzero primal lattice point in
  $1 \cdot \mathcal{P}(\hat{\boldsymbol{\lambda}}, \boldsymbol{\mu}) \cap \Lambda(\Theta)$
  (`mult_mahler_transference_of_one_le_prod`, which applies unconditionally whenever
  $1 \le \prod_k \lambda_k \prod_i \mu_i$). As complementary corollaries, the unrestricted
  condition $\mathbf{w} \neq \mathbf{0}$ suffices both when $\lambda_j \ge 1$ for all $j$
  (`mult_mahler_transference_of_one_le`) and when $\lambda^\ast_j < 1$ for all $j$
  (`mult_mahler_transference_of_pseudocompoundLeft_lt_one`); `mult_mahler_transference_volume_witness`
  witnesses the $\mathbf{y} = \mathbf{0},\, w(\mathrm{inl}\,j) \neq 0,\, 1 \le \lambda_j$ regime on
  $m = 3, n = 1$.

### 3. Unprojected lattice-point condition in Eq. (23) (Section 4, `main.tex` lines 563–576)

- **Source statement**: Eq. (23) expresses
  $\omega_\times(\Theta)$ as the supremum of $\gamma \ge m/n$ for which arbitrarily large $t$
  admit $\mathcal{P} \in \mathcal{F}(t, \gamma)$ with $\mathcal{P} \cap \Lambda(\Theta) \neq \{\mathbf{0}\}$,
  and $\omega_\times(\Theta^\intercal)$ as the supremum of $\delta \ge n/m$ for which arbitrarily
  large $s$ admit $\mathcal{P} \in \mathcal{G}(s, \delta)$ with
  $\mathcal{P} \cap \Lambda^\ast(\Theta) \neq \{\mathbf{0}\}$.
- **Note**: Unlike the additive boxes in Eqs. (8)–(10)
  (where every error coordinate is bounded by $t^{-\gamma} < 1$ or $s^{-\delta} < 1$), in
  $\mathcal{F}(t, \gamma)$ for $n \ge 2$ only the geometric mean $\Pi(\boldsymbol{\mu}) = t^{-\gamma}$
  is constrained. Choosing $\boldsymbol{\mu} = (1, t^{-2\gamma})$ places the coordinate-axis vector
  $(0, 1, 0) \in \Lambda(\Theta) \setminus \{\mathbf{0}\}$ (with $\mathbf{x} = \mathbf{0}$) inside
  $\mathcal{P} \cap \Lambda(\Theta)$ for every $t > 1$ and every $\gamma$. Symmetrically, in
  $\mathcal{G}(s, \delta)$ for $m \ge 2$, choosing $\boldsymbol{\lambda} = (1, s^{-2\delta})$
  places $(1, 0, 0) \in \Lambda^\ast(\Theta) \setminus \{\mathbf{0}\}$ (with $\mathbf{y} = \mathbf{0}$)
  inside $\mathcal{P} \cap \Lambda^\ast(\Theta)$ for every $s > 1$ and every $\delta$. Thus both
  unprojected suprema evaluate to $+\infty$ even when $\omega_\times(\Theta)$ or
  $\omega_\times(\Theta^\intercal)$ is finite.
- **Counterexamples**: In `Papers/arxiv_2301_01646/MultiplicativeTransference.lean`,
  `omega_mult_primal_unrestricted_counterexample` takes $m = 1, n = 2$ ($m + n = 3$) and
  $\Theta = (\sqrt{2}, \sqrt{2})^\intercal$, where $\omega_\times(\Theta) = 1$ while the
  unprojected $\mathcal{F}(t, \gamma)$ supremum equals $\top$; symmetrically,
  `omega_mult_dual_unrestricted_counterexample` takes $m = 2, n = 1$ ($m + n = 3$) and
  $\Theta = (\sqrt{2}, \sqrt{2})$, where $\omega_\times(\Theta^\intercal) = 1$ while the
  unprojected $\mathcal{G}(s, \delta)$ supremum equals $\top$.
- **Formalization**: Require $\mathbf{z} \in \mathcal{P} \cap \Lambda(\Theta)$ to have a nonzero first-$m$
  block (`∃ j : Fin m, z (Sum.inl j) ≠ 0`, matching $\mathbf{x} \neq \mathbf{0}$ in Definition 2)
  and $\mathbf{w} \in \mathcal{P} \cap \Lambda^\ast(\Theta)$ to have a nonzero last-$n$ block
  (`∃ i : Fin n, w (Sum.inr i) ≠ 0`, matching $\mathbf{y} \neq \mathbf{0}$ in Definition 2 for
  $\Theta^\intercal$). These exact characterizations are proved in
  `multDiophantineExponent_eq_iSup_multPrimalFamily` and
  `multDiophantineExponent_transpose_eq_iSup_multDualFamily`. Together with the observation that
  $\min_i \mu^\ast_i \ge 1$ in $\mathcal{G}(s, \delta)$ implies
  $\mu_i \le s^{(n - m\delta)/(m + n - 1)} \to 0$ for $\delta > n / m$ (so the primal point produced
  by `mult_mahler_transference` automatically has $\mathbf{x} \neq \mathbf{0}$), they yield
  German's multiplicative transference inequality `mult_dyson_transference` unconditionally.

### Minor Typographical Notes

- `main.tex` line 393 (Eq. (14)): the prefix product is printed as
  $\lambda_{j_1} \cdot \ldots \cdot \lambda_{j_k}$ with subscript $j_k$ instead of $j_p$ (line 455
  uses $\lambda_1 \cdot \ldots \cdot \lambda_p$).
- `main.tex` lines 362 and 595: the dual-to-primal transference displays print
  $\omega(m\Theta^\intercal) + m - 1$ and $\omega_\times(m\Theta^\intercal) + m - 1$ instead of
  $m\,\omega(\Theta^\intercal) + m - 1$ and $m\,\omega_\times(\Theta^\intercal) + m - 1$ (matching
  lines 242, 246, 358, and 591).

## Source & Attribution

- **Title**: *An analogue of Mahler's transference theorem for multiplicative Diophantine approximation*
- **Author(s)**: Oleg N. German
- **Copyright**: Copyright © 2023 Oleg N. German (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01646 (`arXiv:2301.01646v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, and derivation in `arXiv:2301.01646v1` is formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.
The German–Evdokimov pseudocompound formulation of Mahler's transference theorem (Section 2,
Theorem 1 of the preprint) is proved unconditionally in the reusable geometry-of-numbers leaf
`PaperLib.NumberTheory.GeometryOfNumbers.PseudocompoundTransference` via hyperplane lattice
splitting, Vaaler's cube-slicing theorem, and Minkowski's second theorem.

Three statement discrepancies in `arXiv:2301.01646v1` (the zero-vector case of
$\Pi'(\mathbf{z}) \le |\mathbf{z}|$, the unprojected dual-lattice hypothesis in Section 3
Theorem 2, and the unprojected lattice-point condition in the multiplicative parallelepiped
characterization of Section 4) are documented with compiling counterexamples and proved in
repaired form in `## Formalization Notes` (alongside the Minkowski volume-$\ge 1$ corollary
`mult_mahler_transference_of_one_le_prod`). Both Dyson's linear transference inequality and
German's multiplicative transference inequality hold unconditionally as stated for all $m, n \ge 1$
with $m + n \ge 3$.

## Module Map

- **`PaperLib.NumberTheory.GeometryOfNumbers.PseudocompoundTransference`** — coordinate boxes
  `EuclideanSpace.coordBox`, pseudocompound weights `EuclideanSpace.pseudocompoundWeights` and
  boxes `EuclideanSpace.pseudocompound`, the hyperplane lattice covolume identity and bound
  `ZLattice.covolume_comap_orthogonal_span_singleton_le`, and the German–Evdokimov pseudocompound
  transference theorem `ZLattice.mahler_pseudocompound_transference`.
- **`Papers.arxiv_2301_01646.Basic`** — Section 1 geometric-mean functionals `vecPi` and
  `vecPiPrime`, ordinary and multiplicative Diophantine exponents `diophantineExponent` and
  `multDiophantineExponent`, trivial inequalities (`div_le_diophantineExponent`,
  `diophantineExponent_le_multDiophantineExponent`,
  `multDiophantineExponent_le_mul_diophantineExponent`), the $2 \times 1$ separation witness
  `sqrtTwoZero`, and the Dyson–German transference map `dysonTransferenceMap` on `ℝ≥0∞`.
- **`Papers.arxiv_2301_01646.DysonTransference`** — Section 2 unimodular lattices
  `primalLattice` and `dualLattice` (`dual_primalLattice_eq`, `covolume_primalLattice`), Dyson
  parallelepipeds `dysonPrimalBox` and `dysonDualBox`, lattice-box characterizations of
  $\omega(\Theta)$ and $\omega(\Theta^\intercal)$, the pseudocompound identity
  `dysonDualBox_eq_pseudocompound`, Dyson's transference inequality `dyson_transference`, and a
  sharpness witness `dysonTransference_sqrtTwoZero_witness`.
- **`Papers.arxiv_2301_01646.MultiplicativeMahler`** — Section 3 coordinate parallelepipeds
  `multBox`, pseudocompound weights `pseudocompoundLeft` / `pseudocompoundRight`
  (`pseudocompound_multBox`), the redistributed tuple `lambdaHat` (`one_le_lambdaHat`,
  `vecPi_lambdaHat`, `vecPiPrime_lambdaHat`), the repaired multiplicative analogue of Mahler's
  transference theorem (`mult_mahler_transference`, `mult_mahler_transference_of_one_le`,
  `mult_mahler_transference_of_one_le_prod`,
  `mult_mahler_transference_of_pseudocompoundLeft_lt_one`), the unprojected counterexample
  `mult_mahler_unconditional_counterexample`, and positive non-vacuity witnesses
  `mult_mahler_transference_witness` and `mult_mahler_transference_volume_witness`.
- **`Papers.arxiv_2301_01646.MultiplicativeTransference`** — Section 4 parallelepiped families
  `multPrimalFamily` and `multDualFamily`, box-inclusion equivalences, repaired parallelepiped
  characterizations `multDiophantineExponent_eq_iSup_multPrimalFamily` and
  `multDiophantineExponent_transpose_eq_iSup_multDualFamily`, counterexamples
  `omega_mult_primal_unrestricted_counterexample`, `omega_mult_dual_unrestricted_counterexample`,
  and `not_vecPiPrime_le_norm_int_zero`, pseudocompound inversion
  `pseudocompound_mem_multDualFamily_props`, German's multiplicative transference inequality
  `mult_dyson_transference`, and the sharpness witness `mult_dyson_transference_witness`.
