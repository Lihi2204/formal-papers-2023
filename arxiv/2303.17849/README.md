# On Rényi Differential Privacy in Statistics-Based Synthetic Data Generation (`arXiv:2303.17849v1`)

Lean 4 formalization of Takayuki Miura, Toshiki Shibahara, Masanobu Kii, Atsunori Ichikawa, Juko Yamamoto, and Koji Chida, *On R\'{e}nyi Differential Privacy in Statistics-Based Synthetic Data Generation* (`arXiv:2303.17849v1`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

**Scope note**: All definitions, matrix lemmas, difference representations, positive-definiteness criteria, $L_1$/$L_2$ bounds, the unbounded main theorem (`thm:main-private`), composition and $(\varepsilon, \delta)$-DP conversion results, and Section 5 Adult-dataset parameter threshold checks are proved unconditionally under standard Lean axioms. For the bounded-condition corollary (`cor:main-public`, `main.tex:351-379`), the literal statement without $1 < c$ fails when $\frac{1}{2} < c \le 1$ (disproved in `Papers.arxiv_2303_17849.cor_main_public_literal_false`), and adding the missing hypothesis $1 < c$ yields the repaired corollary (`Papers.arxiv_2303_17849.cor_main_public_repaired`); see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On R\'{e}nyi Differential Privacy in Statistics-Based Synthetic Data Generation*
- **Author(s)**: Takayuki Miura, Toshiki Shibahara, Masanobu Kii, Atsunori Ichikawa, Juko Yamamoto, Koji Chida
- **Copyright**: Copyright © 2023 Takayuki Miura, Toshiki Shibahara, Masanobu Kii, Atsunori Ichikawa, Juko Yamamoto, Koji Chida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17849 (`arXiv:2303.17849v1`); arXiv cs.CR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

- [Papers/arxiv_2303_17849.lean](Papers/arxiv_2303_17849/) — root export importing all paper modules.
- [Defs.lean](Papers/arxiv_2303_17849/Defs.lean) — normalized records $[-1, 1]^d$, sample mean $\mu_D$ and covariance $\Sigma_D$, covariance-floor class $\mathcal{D}_\sigma$, hypercube clipping map, multivariate Gaussian mechanisms $\mathcal{M}_G$ and $\mathcal{M}_G^n$, unbounded adjacency `UnboundedAddAdj`, bound functions $\varepsilon_{\alpha 1}, \varepsilon_{\alpha 2}, \varepsilon_\alpha, c, \mathrm{corBound}$, and `UnboundedCond`.
- [MatrixLemmas.lean](Papers/arxiv_2303_17849/MatrixLemmas.lean) — Harville symmetric matrix lemmas (`lem:a`, `lem:b`, `prop:matrices`), `posDef_invAlphaComb_iff`, inverse spectral bounds, real-exponent Bernoulli inequalities, and strict positivity of $\varepsilon_{\alpha 1}, \varepsilon_{\alpha 2}, \varepsilon_\alpha$.
- [BoundedAlgebra.lean](Papers/arxiv_2303_17849/BoundedAlgebra.lean) — direct $D_3 \to D_2$ bound `actualD32Bound`, monotonicity of `UnboundedCond`, interval equivalences (`cor_interval_iff`, `exists_cor_p_iff`, `exists_cor_p_max_iff`), emptiness of `corBoundSet` for $c \le 1$, the $D_3 \notin \mathcal{D}_\sigma$ counterexample, and Section 5 Adult-dataset parameter threshold checks.
- [DifferenceBounds.lean](Papers/arxiv_2303_17849/DifferenceBounds.lean) — mean/covariance differences (`lem:private-diff`), positive-definiteness (`lem:private-pos`), $L_1$ upper bounds (`lem:private-l1-max`), and $L_2$ lower bounds (`lem:private-l2-min`) for record addition ($s = 1$), removal ($s = -1$), and the reverse bounded bridge ($D_3 \to D_2$).
- [MainPrivate.lean](Papers/arxiv_2303_17849/MainPrivate.lean) — Gaussian and clipped-mechanism divergence bounds, relational $(\alpha, \varepsilon_\alpha)$-RDP for $\mathcal{M}_G$ (`thm_main_private`) and $\mathcal{M}_G^n$ (`thm_main_private_n`), $(\varepsilon, \delta)$-DP conversion (`thm_main_private_dp`, `thm_main_private_n_dp`), and joint unbounded non-vacuity witness (`exists_unbounded_main_private_witness`).
- [MainPublic.lean](Papers/arxiv_2303_17849/MainPublic.lean) — paper-level wrappers for `prop:composition`, `prop:rdp-dp`, `lem:triangle`, and `prop:rdiv-bound`; repaired bounded-condition RDP/DP theorems under $1 < c$ (`cor_main_public_repaired`, `cor_main_public_n_repaired`, `cor_main_public_dp_repaired`, `cor_main_public_n_dp_repaired`); literal `cor:main-public` disproof (`cor_main_public_literal_false`); and bounded non-vacuity witness (`exists_bounded_main_public_witness`).

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Notations, $\mathcal{D}$ (`main.tex:172-179`) | `IsNormalizedRecord`, `IsNormalizedDataset` |
| Neighboring datasets (`main.tex:184-190`) | `InformationTheory.AdjacentDatasets`, `UnboundedAddAdj`, `UnboundedSigmaAdj`, `BoundedSigmaAdj` |
| $(\varepsilon, \delta)$-DP, Rényi div., $(\alpha, \varepsilon)$-RDP (`main.tex:193-216`) | `InformationTheory.IsApproxIndistinguishable`, `IsDifferentiallyPrivate`, `IsRelationDP`, `renyiDiv`, `IsRenyiDP`, `IsRelationRenyiDP` |
| `prop:composition` (`main.tex:224-227, 257-258`) | `prop_composition_paper`, `prop_composition_relation_paper`, `prop_composition_pi_const_paper`, `thm_main_private_n`, `cor_main_public_n_repaired` |
| `prop:rdp-dp` (`main.tex:229-231`) | `prop_rdp_dp_paper`, `prop_rdp_dp_relation_paper`, `thm_main_private_dp`, `cor_main_public_dp_repaired` |
| `lem:triangle` (`main.tex:234-240`) | `lem_triangle_paper` |
| $\mathcal{M}_G, \mathcal{M}_G^n$, `pic:gen-algo` (`main.tex:244-267`) | `sampleMean`, `sampleCov`, `clipToCube`, `syntheticGaussian`, `syntheticMechanism`, `syntheticMechanismK`, `syntheticMechanismN` |
| `lem:a`, `lem:b`, `prop:matrices` (`main.tex:283-306`) | `posDef_mul_of_isHermitian`, `posDef_transpose_mul_mul`, `posDef_mul_mul_of_isHermitian` |
| $\mathcal{D}_\sigma$, $\tau$, `thm:main-private` (`main.tex:319-347`) | `InSigmaClass`, `tauParam`, `UnboundedCond`, `thm_main_private_unbounded_pair`, `thm_main_private`, `thm_main_private_n`, `exists_unbounded_main_private_witness` |
| `cor:main-public` (`main.tex:351-379`, repaired & disproved) | `cor_main_public_repaired`, `cor_main_public_literal_false`, `exists_bounded_main_public_witness` |
| `prop:rdiv-bound` (`main.tex:391-401`) | `prop_rdiv_bound_paper` |
| `lem:private-diff` (`main.tex:426-437`) | `sampleMean_sub_eq_of_unboundedAddAdj`, `sampleCov_sub_smul_of_unboundedAddAdj`, `sampleMean_sub_eq_of_unboundedRemoveAdj`, `sampleCov_sub_smul_of_unboundedRemoveAdj` |
| `lem:private-pos` (`main.tex:441-469`) | `posDef_invComb_of_unboundedAddAdj`, `posDef_invComb_of_unboundedRemoveAdj`, `posDef_invRevComb_of_unboundedAddAdj` |
| `lem:private-l1-max` (`main.tex:471-497`) | `l1_add_le`, `l1_remove_le`, `l1_rev_le` |
| `lem:private-l2-min` (`main.tex:500-545`) | `l2_add_ge`, `l2_remove_ge`, `l2_rev_ge` |
| Adult parameter thresholds (`main.tex:557-598`) | `tauParam_adult_eq`, `cParam_adult_10000_bounds`, `unboundedCond_adult_alpha4`, `boundedCond_adult_alpha4_10000_false`, `boundedCond_adult_alpha4_large` |

Note on Sections 5–7: Tables `tab:n-table`, `tab:epdelta-table` and Figure `pic:alpha-ep-curve` numerically instantiate the formalized composition (`thm_main_private_n`, `cor_main_public_n_repaired`) and $(\varepsilon, \delta)$-DP translation (`rdpToDpEps`) bounds for $d = 6, \sigma = 0.01$; Sections 6–7 are prose related work and conclusion.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2303_17849'
```

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` (`arXiv:2303.17849v1`).

### 1. Omitted `1 < c` threshold in Corollary `cor:main-public` (`main.tex:351-379`)

- **Compiled statement**: Corollary `\label{cor:main-public}` (`main.tex:351-366`) defines $c := \min\bigl\{n + 1, \frac{n^2}{\tau(n + 1) - n}\bigr\}$ and assumes $\alpha > 1$ together with $\alpha < \frac{c^2}{2c - 1}$, without requiring $1 < c$ (or $2c - 1 > 0$).
- **Discrepancy**: When $\frac{1}{2} < c \le 1$, we have $\frac{c^2}{2c - 1} > 1$, so parameters with $1 < \alpha < \frac{c^2}{2c - 1}$ exist. However, for any such $(\alpha, c)$, $\frac{c}{\alpha} < \frac{c - 1}{c - \alpha}$, so the infimum indexing interval $\bigl(\frac{c - 1}{c - \alpha}, \frac{c}{\alpha}\bigr)$ in Equation~(\ref{eqn:bound-public}) (`main.tex:363`) is empty (`Papers.arxiv_2303_17849.corBoundSet_empty_of_cParam_le_one`), giving `corBound d σ α n = 0` (`Papers.arxiv_2303_17849.corBound_eq_zero_of_cParam_le_one`), while distinct boundedly adjacent datasets in $\mathcal{D}_\sigma$ produce distinct output distributions with strictly positive Rényi divergence.
- **Concrete counterexample (`Papers.arxiv_2303_17849.cor_main_public_literal_false`)**: Taking $d = 1, n = 4, \sigma = \frac{3}{4}, \alpha = \frac{11}{10}$ yields $\tau = \frac{16}{3} > \frac{4}{5} = \frac{n}{n+1}$, $c = \frac{12}{17} \in (\frac{1}{2}, 1]$, $2c - 1 = \frac{7}{17} > 0$, $\alpha = \frac{11}{10} < \frac{144}{119} = \frac{c^2}{2c - 1}$, and `corBound 1 (3/4) (11/10) 4 = 0`, yet the Hamming-distance-$1$ datasets $D_1 = (-1, -1, 1, 1)$ and $D_2 = (-1, -1, 1, \frac{1}{2})$ both belong to $\mathcal{D}_{3/4}$ and satisfy $D_\alpha(\mathcal{M}_G(D_1) \Vert \mathcal{M}_G(D_2)) > 0$.
- **Repair (`Papers.arxiv_2303_17849.cor_main_public_repaired`)**: Adding the explicit hypothesis $1 < c$ (which also ensures $n > 0$, $d > 0$, $\sigma > 0$, and $\frac{n}{n+1} < \tau$) makes the weak-triangle interval nonempty and yields the exact bounded-condition RDP and $(\varepsilon, \delta)$-DP bounds (`Papers.arxiv_2303_17849.renyiDiv_syntheticMechanism_bounded_le`, `cor_main_public_repaired`, `cor_main_public_n_repaired`, `cor_main_public_dp_repaired`, `cor_main_public_n_dp_repaired`), jointly inhabited at $d = 1, n = 24, \sigma = \frac{1}{2}, \alpha = \frac{3}{2}$ (`Papers.arxiv_2303_17849.exists_bounded_main_public_witness`). Note that the Section 5 Adult-dataset evaluation ($d = 6, \sigma = 0.01, n \ge 10^4$) satisfies $c \ge 4.1679 > 1$ (`Papers.arxiv_2303_17849.cParam_adult_10000_bounds`), so all numerical evaluations remain inside the $1 < c$ regime.

### 2. Bridge dataset $D_3$ need not remain in $\mathcal{D}_\sigma$ (`main.tex:368`)

- **Compiled proof claim**: The proof of Corollary `\label{cor:main-public}` (`main.tex:368-370`) chooses a common $(n + 1)$-record extension $D_3$ of boundedly adjacent $D_1, D_2 \in \mathcal{D}_\sigma$ and applies Theorem `\label{thm:main-private}` to both pairs $(D_1, D_3)$ and $(D_3, D_2)$, which implicitly treats $D_3$ as belonging to $\mathcal{D}_\sigma$.
- **Counterexample (`Papers.arxiv_2303_17849.exists_adjacent_inSigmaClass_bridge_not_inSigmaClass`)**: For $d = 2, n = 5, \sigma = \frac{4}{5}$, the boundedly adjacent datasets $D_1, D_2 \in \mathcal{D}_{4/5}$ with records $\{(-1,-1), (-1,1), (1,-1), (1,1), (\pm 1, 0)\}$ satisfy $\Sigma_{D_1} = \Sigma_{D_2} = \mathrm{diag}(24/25, 4/5) \succeq \frac{4}{5} I_2$, yet their $6$-record extension $D_3 = \mathrm{snoc}(D_1, D_2(4))$ has second diagonal variance $\frac{2}{3} < \frac{4}{5}$, so $D_3 \notin \mathcal{D}_{4/5}$.
- **Repair**: The $D_1 \to D_3$ bound (`renyiDiv_syntheticMechanism_add_le`) only needs $D_1 \in \mathcal{D}_\sigma$ and $D_3 \in [-1, 1]^{d \times (n+1)}$, and the reverse $D_3 \to D_2$ bound (`renyiDiv_syntheticMechanism_rev_le`) only needs $D_2 \in \mathcal{D}_\sigma$ and $D_3 \in [-1, 1]^{d \times (n+1)}$. Moreover, this direct reverse bound `actualD32Bound d σ β n` is bounded above by the paper's $\varepsilon\bigl(\frac{p\alpha - 1}{p - 1}, n + 1\bigr)$ (`Papers.arxiv_2303_17849.actualD32Bound_le_epsUnbounded`, `renyiDiv_syntheticMechanism_rev_le_epsUnbounded`), so the formula in Equation~(\ref{eqn:bound-public}) holds without assuming $D_3 \in \mathcal{D}_\sigma$.

### 3. Minor notational notes in `main.tex`

- **`main.tex:252`**: Displays $\Sigma := \frac{1}{n} \sum_{i=1}^n x {}^t x - \mu {}^t \mu$ without subscript $i$ on $x_i$; formalized as $\frac{1}{n} \sum_{i=1}^n x_i {}^t x_i - \mu {}^t \mu$ (`Papers.arxiv_2303_17849.sampleCov`).
- **`main.tex:321`**: Writes $[-1,1]^{n \times d}$ (versus $[-1,1]^{d \times n}$ at `main.tex:178`) and omits the universal quantifier before $z \in S^{d-1}$; formalized as `∀ z, ‖z‖ = 1 → σ ≤ zᵀ Σ_D z` (`Papers.arxiv_2303_17849.InSigmaClass`).
- **`main.tex:420`**: In the record-removal case ($s = -1$), the proof refers to common records $x_1, \dots, x_n$ while $D_1$ has size $n$ and $D_2$ has size $n - 1$; formalized cleanly with $\#D_1 = n + 1$ and $\#D_2 = n$ (`sampleMean_sub_of_unboundedRemoveAdj`, `sampleCov_sub_smul_of_unboundedRemoveAdj`).
- **`main.tex:448`**: Writes $T_\alpha = \Sigma_1 \Sigma_\alpha \Sigma_2$ instead of $T_\alpha = \Sigma_1^{-1} \Sigma_\alpha \Sigma_2^{-1} = \Sigma_2^{-1} \Sigma_\alpha \Sigma_1^{-1}$; formalized with the exact inverse congruence (`Papers.arxiv_2303_17849.posDef_invAlphaComb_iff`).
- **`main.tex:522` and `535`**: At `main.tex:522`, the inequality direction for $\frac{\partial L_2}{\partial \lambda}$ is inverted (for $\alpha > 1$, the derivative is positive for $\lambda < \frac{s}{n + s}$ and negative for $\lambda > \frac{s}{n + s}$); $L_2$ is quasiconcave rather than quasiconvex on the parameter interval, so the minimum over $[0, \tau]$ (or $[-\tau, 0]$) still occurs at the endpoints. At `main.tex:535`, the proof writes $\sum r_i^2 > 0$, omitting the boundary case $x = \mu_1$ ($\lambda = 0$, where $L_2 = A$). Both cases are proved unconditionally in `Papers.arxiv_2303_17849.l2_add_ge`, `l2_remove_ge`, and `l2_rev_ge`.
