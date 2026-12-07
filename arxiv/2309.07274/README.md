# Regularity of Singular Solutions to $p$-Poisson Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sullivan Francis MacDonald, *Regularity of Singular Solutions to $p$-Poisson Equations* (`arXiv:2309.07274v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Sobolev conjugate lower threshold on $W^{1,p}_0(\Omega)$ in the sharpness statement (`arXiv:2309.07274v1`, Section 1, Theorem 1, line 68; Section 5, Lemma 3, lines 251–256)**
   - **Note**: In Section 2 (line 98), the paper introduces $q \ge \frac{np}{np-n+p}$ as a standing assumption so that $f \in L^q(\Omega)$ defines a continuous linear functional on $W^{1,p}_0(\Omega) \hookrightarrow L^{\frac{np}{n-p}}(\Omega)$. However, Theorem 1 (line 64) and Lemma 3 (line 252) state the sharpness claim for $1 < q < \frac{n}{p}$ (respectively $q < \frac{n}{p}$) without repeating $q \ge \frac{np}{np-n+p}$. When $1 < p < n$ and $1 < q < \frac{np}{np-n+p}$, the critical $p$-Poisson exponent satisfies
     $$
     \frac{(p-1)qn}{n-pq} < \frac{np}{n-p}
     $$
     (`Papers.arxiv_2309_07274.sobolevConjugateExp_lt_pPoissonCritExponent_iff`). Because every weak solution $u$ is required by definition (Section 2, line 91) to belong to $W^{1,p}_0(\Omega)$, the Sobolev embedding on bounded $\Omega$ implies $u \in L^r(\Omega)$ for all $r \le \frac{np}{n-p}$ (`Papers.arxiv_2309_07274.memLp_value_of_le_sobolevConjugateExp`). Consequently, for $1 < q < \frac{np}{np-n+p}$ and $\frac{(p-1)qn}{n-pq} < r \le \frac{np}{n-p}$, no source $f \in L^q(\Omega)$ and weak solution $u \in W^{1,p}_0(\Omega)$ can satisfy $u \notin L^r(\Omega)$.
   - **Lean counterexample**: In [`Sharpness.lean`](Papers/arxiv_2309_07274/Sharpness.lean), `Papers.arxiv_2309_07274.counterexample_unitBallR3_subdual_sharpness` proves on $\Omega = B(0,1) \subseteq \mathbb{R}^3$ with $p = 2$, $q = \frac{11}{10} \in (1, \frac{3}{2})$, and $r = 5$ that $\frac{(p-1)qn}{n-pq} = \frac{33}{8} < 5 < 6 = \frac{np}{n-p}$, the Section 5 radial gradient (`sharpnessGrad 3 2 (11/10) (7/8)`) does not lie in $L^2(B(0,1))$, and there exist no $f \in L^{11/10}(B(0,1))$ and weak solution $u \in W^{1,2}_0(B(0,1))$ with $u \notin L^5(B(0,1))$.
   - **Amended statements**: Both on the unit ball $B(0,1)$ ([`Sharpness.lean`](Papers/arxiv_2309_07274/Sharpness.lean): `exists_unitBall_weakSol_not_memLp_of_lt`, `exists_unitBall_weakSol_not_memLp`) and on an arbitrary nonempty open domain $\Omega \subseteq \mathbb{R}^n$ including any nonempty bounded open domain ([`DomainSharpness.lean`](Papers/arxiv_2309_07274/DomainSharpness.lean): `exists_weakSol_not_memLp_of_lt`, `exists_weakSol_not_memLp`), the formalization establishes sharpness for all $1 \le q < \frac{n}{p}$ and every $r > \max\bigl\{\frac{np}{n-p}, \frac{(p-1)qn}{n-pq}\bigr\}$, and for every $r > \frac{(p-1)qn}{n-pq}$ under the standing dual-integrability hypothesis $\frac{np}{np-n+p} \le q < \frac{n}{p}$ (illustrated at $n = 3$, $p = 2$, $q = \frac{5}{4}$, $r = 13$ in `Papers.arxiv_2309_07274.witness_unitBallR3_superSobolev_singular_sol`).

2. **Nonnegativity hypothesis $0 \le \alpha$ in Lemma 2 (`arXiv:2309.07274v1`, Section 3, Lemma 2, lines 110–113)**
   - **Note**: Lemma 2 (line 110) states the distribution estimate $\lambda_u(\beta) \le \bigl(C\|f\|_q\lambda_u(\alpha)^{(q-1)/q}/(\beta-\alpha)^{p-1}\bigr)^{n/(n-p)}$ for arbitrary $\beta > \alpha$ without explicitly recording $\alpha \ge 0$, even though the proof compares the sign-sensitive slab truncation $\varphi = (u-\alpha)_+ - (u-\beta)_+$ against $\lambda_u(\alpha) = m(\{|u| > \alpha\})$ (and Section 4 restricts the recursive infimum to $0 \le \alpha < \beta$ on line 163). Without $\alpha \ge 0$, taking $f = 0$, $u = 0$, $\alpha = -2$, and $\beta = -1$ yields $\lambda_u(-1) = m(\Omega) > 0$ on the left-hand side while the right-hand side vanishes for every $C \in \mathbb{R}$.
   - **Lean counterexample**: In [`DistributionEstimate.lean`](Papers/arxiv_2309_07274/DistributionEstimate.lean), `Papers.arxiv_2309_07274.not_exists_absDistFun_le_of_nonneg_omitted` proves that on any nonempty bounded open domain $\Omega \subseteq \mathbb{R}^n$ with $1 < p < n$ and $1 < q$, no constant $C \in \mathbb{R}$ satisfies Lemma 2 for all $\alpha < \beta$.
   - **Amended statements**: `Papers.arxiv_2309_07274.exists_absDistFun_le_ennreal` and `Papers.arxiv_2309_07274.exists_absDistFun_le` explicitly include $0 \le \alpha$ alongside $\alpha < \beta$, matching the range used in Section 4 (`Regularity.lean`).

3. **Typographical exponent in the proof of Lemma 3 (`arXiv:2309.07274v1`, Section 5, line 268)**
   - **Note**: In the proof of Lemma 3 (line 268), the right-hand side of the radial $p$-Laplacian identity is written as $-|x|^{\ell - n/2}$, which is a typographical slip for $-|x|^{\ell - n/q}$ defined on line 260 (`Papers.arxiv_2309_07274.sharpnessSource`). The exact identity $-\operatorname{div}(|\nabla u|^{p-2}\nabla u) = -|x|^{\ell - n/q}$ in $\mathcal{D}'(B(0,1))$ is formalized for general $q$ in `Papers.arxiv_2309_07274.integral_pLaplaceVec_sharpnessGrad_eq`.

## Source & Attribution

- **Title**: *Regularity of Singular Solutions to $p$-Poisson Equations*
- **Author(s)**: Sullivan Francis MacDonald
- **Copyright**: Copyright © 2023 Sullivan Francis MacDonald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.07274 (`arXiv:2309.07274v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate estimates, main regularity theorems, and sharpness constructions of `arXiv:2309.07274v1` on genuine Sobolev spaces $W^{1,p}_0(\Omega)$ (`TauCeti.PDE.W1p0`) and Lebesgue spaces $L^q(\Omega)$, $L^r(\Omega)$ (`MeasureTheory.MemLp`, `MeasureTheory.eLpNorm`) over bounded open domains $\Omega \subseteq \mathbb{R}^n$ (and coordinate-free finite-dimensional real inner product spaces $E$ with $1 < p < \dim E$):

1. **Distribution functions, layer-cake identity, and weak $p$-Poisson solutions (Section 2)**:
   - Distribution function $\lambda_f(\alpha) = m(\{x \in \Omega : |f(x)| > \alpha\})$ (`absDistFun`), monotonicity, scaling, measurability, and the Cavalieri / layer-cake representation $\int_\Omega |f|^q\,dx = \int_0^\infty q\alpha^{q-1}\lambda_f(\alpha)\,d\alpha$ (`integral_abs_rpow_eq_integral_absDistFun`).
   - Sobolev conjugate exponent $p^* = np/(n-p)$, Hölder dual $(p^*)' = np/(np-n+p)$ (`sobolevDualExponent`), critical $p$-Poisson exponent $r_* = (p-1)qn/(n-pq)$ (`pPoissonCritExponent`), and the Gagliardo–Nirenberg–Sobolev inequality on $W^{1,p}_0(\Omega)$.
   - Weak solutions $u \in W^{1,p}_0(\Omega)$ of $-\operatorname{div}(|\nabla u|^{p-2}\nabla u) = f$ (`IsWeakPPoissonSol`), test-function density for bounded $\varphi \in W^{1,p}_0(\Omega)$ when $f \in L^1(\Omega)$ (`IsWeakPPoissonSol.pLaplacePairing_eq_of_ae_abs_le`), full $W^{1,p}_0(\Omega)$ test-function equivalence when $f \in L^q(\Omega)$ with $q \ge np/(np-n+p)$ (`isWeakPPoissonSol_iff_forall_w1p0`), and zero-source uniqueness (`IsWeakPPoissonSol.eq_zero_of_ae_zero`).
2. **Slab truncations and recursive distribution estimate (Section 3, Lemma 2)**:
   - Slab truncation test functions $\varphi = (u-\alpha)_+ - (u-\beta)_+ \in W^{1,p}_0(\Omega)$ (`slabTruncW1p0`), weak gradient formula $\nabla\varphi = \mathbf{1}_{\{\alpha < u < \beta\}}\nabla u$, and energy identity $\|\nabla\varphi\|_{L^p(\Omega)}^p = \int_\Omega f\varphi\,dx$.
   - Chebyshev–Sobolev lower bound (`sub_mul_measureReal_superlevel_rpow_le_slabTrunc`), Sobolev–Hölder upper bound (`toReal_eLpNorm_slabTrunc_rpow_le`), two-sided recursive distribution bound $\lambda_u(\beta) \le \bigl(C\|f\|_{L^q(\Omega)}\lambda_u(\alpha)^{1-1/q}/(\beta-\alpha)^{p-1}\bigr)^{n/(n-p)}$ for $1 < q \le \infty$ and $0 \le \alpha < \beta$ (`absDistFun_le_distBoundConst_ennreal`, `exists_absDistFun_le`), and necessity of $0 \le \alpha$ (`not_exists_absDistFun_le_of_nonneg_omitted`).
3. **Iterative distribution bounds and global $L^r(\Omega)$ regularity (Section 4 & Theorem 1)**:
   - Successive distribution approximations $\lambda_k(\beta)$ (`iteratedDistBound`), inductive comparison (`le_iteratedDistBound`), and dyadic recursion step (`iteratedDistBound_succ_le_half`).
   - Subcritical regime $1 < q < n/p$: algebraic tail bound $\lambda_v(\beta) \le \min\{M, C_2 \beta^{-r_*}\}$ (`le_min_rpow_subcritical`) and global regularity $u \in L^r(\Omega)$ with $\|u\|_{L^r(\Omega)} \le C\|f\|_{L^q(\Omega)}^{1/(p-1)}$ for every $0 < r < (p-1)qn/(n-pq)$ (`exists_memLp_and_norm_le_subcritical`).
   - Critical regime $q = n/p$: recursive bound $\lambda_k(\beta) \le M(k^k/\beta^k)^{(p-1)n/(n-p)}$ (`iteratedDistBound_critical_le`), exponential tail decay (`le_mul_exp_critical`), and global regularity $u \in L^r(\Omega)$ with $\|u\|_{L^r(\Omega)} \le C\|f\|_{L^{n/p}(\Omega)}^{1/(p-1)}$ for every $0 < r < \infty$ (`exists_memLp_and_norm_le_critical`).
4. **Radial and general-domain sharpness constructions (Section 5, Lemma 3 & Theorem 1)**:
   - Explicit radial source $f(x) = -\|x\|^{\ell - n/q} \in L^q(B(0,1))$ (`sharpnessSource`, `memLp_sharpnessSource`) and singular radial profile $u(x) = A(\|x\|^\alpha - 1)$ (`sharpnessProfile`) with blowup $u \notin L^{r_*+\varepsilon}(B(0,1))$ (`not_memLp_sharpnessProfile`) and distributional $p$-Poisson identity (`integral_pLaplaceVec_sharpnessGrad_eq`).
   - Exact $W^{1,p}_0(B(0,1))$ integrability threshold $\nabla u \in L^p(B(0,1)) \iff np/(n-p) < r_* + \varepsilon$ (`memLp_sharpnessGrad_iff`), collar-truncation lifting (`exists_sharpnessSol_w1p0`), and unit-ball sharpness (`exists_unitBall_weakSol_not_memLp_of_lt`, `exists_unitBall_weakSol_not_memLp`).
   - Smooth radial flux-cutoff, translation, and zero-extension lifting to any nonempty open domain $\Omega \subseteq \mathbb{R}^n$ (including any nonempty bounded open domain): sharpness for all $r > \max\{np/(n-p), (p-1)qn/(n-pq)\}$ (`exists_weakSol_not_memLp_of_lt`) and unconditional sharpness for all $r > (p-1)qn/(n-pq)$ when $np/(np-n+p) \le q < n/p$ (`exists_weakSol_not_memLp`). See `## Formalization Notes` for the sub-dual threshold analysis.

## Module Map

| Source section | Lean module | Main declarations (`Papers.arxiv_2309_07274`) |
|:--- |:--- |:--- |
| Section 2 (Eq. (3), Eq. (4)) | [`Preliminaries.lean`](Papers/arxiv_2309_07274/Preliminaries.lean) | `absDistFun`, `integral_abs_rpow_eq_integral_absDistFun`, `sobolevDualExponent`, `pPoissonCritExponent`, `IsWeakPPoissonSol`, `isWeakPPoissonSol_iff_forall_w1p0`, `IsWeakPPoissonSol.eq_zero_of_ae_zero` |
| Section 3 (Lemma 2) | [`DistributionEstimate.lean`](Papers/arxiv_2309_07274/DistributionEstimate.lean) | `slabTruncW1p0`, `sub_mul_measureReal_superlevel_rpow_le_slabTrunc`, `toReal_eLpNorm_slabTrunc_rpow_le`, `distBoundConst`, `absDistFun_le_distBoundConst`, `exists_absDistFun_le`, `not_exists_absDistFun_le_of_nonneg_omitted` |
| Section 4 & Theorem 1 (Eq. (2)) | [`Regularity.lean`](Papers/arxiv_2309_07274/Regularity.lean) | `iteratedDistBound`, `iterRatio`, `le_min_rpow_subcritical`, `le_mul_exp_critical`, `exists_memLp_and_norm_le_subcritical`, `exists_memLp_and_norm_le_critical` |
| Section 5 (Lemma 3, unit ball) | [`Sharpness.lean`](Papers/arxiv_2309_07274/Sharpness.lean) | `sharpnessSource`, `sharpnessProfile`, `memLp_sharpnessGrad_iff`, `exists_sharpnessSol_w1p0`, `exists_unitBall_weakSol_not_memLp_of_lt`, `exists_unitBall_weakSol_not_memLp`, `counterexample_unitBallR3_subdual_sharpness` |
| Section 1 & Section 5 (Theorem 1 on general $\Omega$) | [`DomainSharpness.lean`](Papers/arxiv_2309_07274/DomainSharpness.lean) | `exists_weakSol_not_memLp_of_lt`, `exists_weakSol_not_memLp` |
