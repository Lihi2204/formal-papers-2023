# Polynomial-Free Unisolvence of Polyharmonic Splines at Random Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Len Bos, Alvise Sommariva, and Marco Vianello, *"A note on polynomial-free unisolvence of polyharmonic splines at random points"*.

## Formalization Notes

All items below refer strictly to the compiled LaTeX body of `unisolvence.tex` (`arXiv:2312.13710v1`, submitted 2023-12-21, lines 1–211 before `\end{document}`).

### 1. Sample size $n = 1$ in Theorem 1

- **Source location**: `unisolvence.tex` (`arXiv:2312.13710v1`), Theorem 1, line 76.
- **Note**: Theorem 1 asserts that *"for every $n \ge 1$ the matrix $V_n$ is a.s. nonsingular"*. However, as noted at the start of the proof (line 80), every polyharmonic spline satisfies $\phi(0) = 0$. Consequently, for $n = 1$ and any sample point $x_1 \in \Omega$, the $1 \times 1$ interpolation matrix is $V_1 = [\phi(\|x_1 - x_1\|_2)] = [\phi(0)] = [0]$, whose determinant vanishes identically. Thus $V_1$ is singular everywhere (and fails almost sure nonsingularity for every probability distribution on $\Omega$).
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2312_13710.interpolationMatrix_one_singular` (`Papers/arxiv_2312_13710/Examples.lean`) proves `¬ IsUnit (interpolationMatrix φ x)` for every polyharmonic spline `φ`, dimension `d`, and single-point configuration `x : Fin 1 → EuclideanSpace ℝ (Fin d)`.
  - `Papers.arxiv_2312_13710.not_ae_isUnit_interpolationMatrix_one` (`Papers/arxiv_2312_13710/Examples.lean`) disproves almost sure nonsingularity at $n = 1$ for the i.i.d. uniform sequence `unitBallSample` on the open unit disk `unitBall2` (`unitBallSample_satisfies_hypotheses`).
- **Amended formalization**: `Papers.arxiv_2312_13710.interpolationMatrix_ae_nonsingular` (`Papers/arxiv_2312_13710/Unisolvence.lean`) includes the sharp hypothesis `(hn : 2 ≤ n)` and establishes almost sure nonsingularity of $V_n$ for all $n \ge 2$.

### 2. Base case $n = 2$: determinant sign and unit-distance zeros of thin-plate splines

- **Source location**: `unisolvence.tex` (`arXiv:2312.13710v1`), Proof of Theorem 1, line 83.
- **Note**: Line 83 writes
  $$\det(V_2) = \phi_2(x_1)\phi_1(x_2) = \phi^2(\|x_1 - x_2\|_2) = 0 \iff x_1 = x_2.$$
  Two corrections are needed:
  1. Because the diagonal of $V_2 = \begin{pmatrix} 0 & \phi(\|x_1 - x_2\|_2) \\ \phi(\|x_1 - x_2\|_2) & 0 \end{pmatrix}$ is zero, its determinant is $\det(V_2) = -\phi^2(\|x_1 - x_2\|_2)$ rather than $+\phi^2(\|x_1 - x_2\|_2)$.
  2. While $\psi_\nu(r) = r^\nu$ vanishes on $[0, \infty)$ only at $r = 0$, a thin-plate spline $\phi_k(r) = r^{2k}\log r$ ($k \ge 1$) vanishes at both $r = 0$ and $r = 1$. Hence $\det(V_2) = 0$ also occurs for distinct points $x_1 \neq x_2$ at Euclidean distance $\|x_1 - x_2\|_2 = 1$ (which happens with positive probability if one point were fixed and the other supported on the unit sphere, though with probability zero for a continuous density on $\Omega \subseteq \mathbb{R}^d$).
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2312_13710.tps_two_distinct_singular_unit_dist` (`Papers/arxiv_2312_13710/Examples.lean`) exhibits two distinct points $x_0 = (0, 0)$ and $x_1 = (1, 0)$ in $\mathbb{R}^2$ whose $2 \times 2$ thin-plate spline interpolation matrix is singular (`¬ IsUnit ...`).
- **Amended formalization**:
  - `Papers.arxiv_2312_13710.det_interpolationMatrix_two` (`Papers/arxiv_2312_13710/Determinant.lean`) establishes the exact identity `(interpolationMatrix φ x).det = -(φ.eval ‖x 0 - x 1‖) ^ 2`.
  - `Papers.arxiv_2312_13710.ae_eval_norm_sub_ne_zero` (`Papers/arxiv_2312_13710/Unisolvence.lean`) proves that for $d \ge 2$ and any open connected $\Omega \subseteq \mathbb{R}^d$, $z \mapsto \phi(\|z - y\|_2)$ is real analytic and not identically zero on the connected punctured domain $\Omega \setminus \{y\}$, so its zero locus (including the unit sphere when $\phi$ is a thin-plate spline) is Lebesgue null; `isUnit_interpolationMatrix_two_ae` deduces that $V_2$ is almost surely nonsingular.

### 3. Base case $n = 3$: sign of off-diagonal entries and determinant for thin-plate splines

- **Source location**: `unisolvence.tex` (`arXiv:2312.13710v1`), Proof of Theorem 1, line 83.
- **Note**: For $n = 3$, line 83 invokes the property that $3 \times 3$ matrices $A = [a_{ij}]$ with zero diagonal and positive off-diagonal entries satisfy $\det(A) = a_{12}a_{23}a_{31} + a_{13}a_{21}a_{32} > 0$, asserting that this property holds a.s. for $V_3$ because the points are a.s. distinct. For thin-plate splines $\phi_k(r) = r^{2k}\log r$, however, $\phi_k(r) < 0$ for all $r \in (0, 1)$ and $\phi_k(1) = 0$. Therefore, on any domain $\Omega$ of diameter at most $1$ (such as an open ball $B(0, 1/2)$), every off-diagonal entry of $V_3$ for distinct points is strictly negative and $\det(V_3) = 2\phi_k(\|x_1 - x_2\|_2)\phi_k(\|x_2 - x_3\|_2)\phi_k(\|x_3 - x_1\|_2) < 0$; if any pairwise distance equals $1$, $\det(V_3) = 0$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2312_13710.tps_three_ball_neg_entries` (`Papers/arxiv_2312_13710/Examples.lean`) constructs three pairwise distinct points inside $B(0, 1/2) \subset \mathbb{R}^2$ whose $3 \times 3$ thin-plate spline interpolation matrix has strictly negative off-diagonal entries and strictly negative determinant.
- **Amended formalization**:
  - `Papers.arxiv_2312_13710.det_interpolationMatrix_three` (`Papers/arxiv_2312_13710/Determinant.lean`) establishes $\det(V_3) = 2\phi(\|x_0 - x_1\|_2)\phi(\|x_1 - x_2\|_2)\phi(\|x_2 - x_0\|_2)$ for all polyharmonic splines, and `Papers.arxiv_2312_13710.isUnit_interpolationMatrix_three_ae` (`Papers/arxiv_2312_13710/Unisolvence.lean`) deduces almost sure nonsingularity of $V_3$ directly from `ae_eval_norm_sub_ne_zero` for each of the three pairs.

## Source & Attribution

- **Title**: *A note on polynomial-free unisolvence of polyharmonic splines at random points*
- **Author(s)**: Len Bos, Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2023 Len Bos, Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.13710 (`arXiv:2312.13710v1`, submitted 2023-12-21); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

- **Compiled source covered**: Formalizes all definitions, Theorem 1, proof steps, and Remark 1 examples/counterexamples in the compiled LaTeX source `unisolvence.tex` (lines 1–211, stopping strictly at `\end{document}` and excluding uncompiled draft text after `\end{document}`).
- **Axioms**: Every declaration is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Sample-size range ($n \ge 2$)**: Theorem 1 in the compiled preprint states almost sure nonsingularity for all $n \ge 1$. Because every polyharmonic spline vanishes at $0$, the $1 \times 1$ matrix $V_1 = [0]$ is singular everywhere; accordingly, the main theorem `Papers.arxiv_2312_13710.interpolationMatrix_ae_nonsingular` is proved for all $n \ge 2$, while `Papers.arxiv_2312_13710.interpolationMatrix_one_singular` and `Papers.arxiv_2312_13710.not_ae_isUnit_interpolationMatrix_one` establish the $n = 1$ counterexample (see `## Formalization Notes`).

## Module & Declaration Map

| Module | Mathematical Content & Key Lean Declarations |
|:--- |:--- |
| `Papers.arxiv_2312_13710.Kernel` | `PolyharmonicSpline` (`tps` $\phi_k(r) = r^{2k}\log r$ with $k \ge 1$ and order $k + 1$; `radialPower` $\psi_\nu(r) = r^\nu$ with $0 < \nu \notin \mathbb{Z}$ and order $\lceil \nu / 2 \rceil$), `interpolationMatrix`, `isUnit_interpolationMatrix_radialPower_smul_iff`, `borderedMatrix`, `borderedDet`, `borderedDet_snoc_last`. |
| `Papers.arxiv_2312_13710.Determinant` | Off-center real analyticity (`analyticAt_polyharmonicSpline_norm_sub`), center singularity (`not_analyticAt_polyharmonicSpline_norm_sub`), open-set linear independence iff distinct centers (`linearIndependent_polyharmonicSpline_on_open_iff`), distinctness necessity (`injective_of_isUnit_interpolationMatrix`), explicit $2 \times 2$ and $3 \times 3$ determinants (`det_interpolationMatrix_two`, `det_interpolationMatrix_three`), Schur complement expansion (`borderedDet_eq_quadratic`), and non-vanishing on punctured open sets (`borderedDet_exists_ne_zero`). |
| `Papers.arxiv_2312_13710.Unisolvence` | Fubini null-slice lemma (`ae_notMem_of_indepFun`), a.s. pairwise distinctness (`ae_pairwise_ne_of_iIndepFun_hasLaw`), a.s. off-diagonal non-vanishing (`ae_eval_norm_sub_ne_zero`), $n = 2, 3$ base cases (`isUnit_interpolationMatrix_two_ae`, `isUnit_interpolationMatrix_three_ae`), inductive step (`isUnit_interpolationMatrix_succ_ae`), and Theorem 1 (`interpolationMatrix_ae_nonsingular`, `interpolationMatrix_ae_nonsingular_of_isPreconnected`, `interpolationMatrix_ae_nonsingular_subseq`, `tps_interpolationMatrix_ae_nonsingular`, `radialPower_interpolationMatrix_ae_nonsingular`, `radialPower_interpolationMatrix_smul_ae_nonsingular`). |
| `Papers.arxiv_2312_13710.Examples` | Unit-sphere TPS singularity (`tps_sphere_interpolationMatrix_singular`, `tpsSphereCenters`, `tps_sphere_witness_singular`), $\nu = 1$ distance-matrix invertibility for $n = 2, 3$ (`radialPower_one_interpolationMatrix_two_isUnit`, `radialPower_one_interpolationMatrix_three_isUnit`), intended-domain witness on the open unit disk (`unitBallSample_satisfies_hypotheses`), and compiling counterexamples for `## Formalization Notes`. |
| `PaperLib.Analysis.RadialBasis` | General radial basis kernel profiles (`RadialBasis.tpsKernel`, `RadialBasis.radialPowerKernel`), `RadialBasis.radialMatrix`, off-center real analyticity, center non-analyticity, open-set linear independence, and local real-analytic quadratic rigidity (`RadialBasis.exists_analyticAt_eqOn_Ioo_of_sq_eq_quadratic`, `RadialBasis.not_eventuallyEq_tpsKernel_quadratic`, `RadialBasis.not_eventuallyEq_radialPowerKernel_quadratic`). |
