# Minimum Number-Phase Uncertainty States via Weighted Bergman Spaces (`arXiv:2307.07152v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled source `main.tex` of Yi C. Huang, *Minimum number-phase uncertainty states via weighted Bergman spaces*, `arXiv:2307.07152v1`.

### 1. Composition and Leibniz Identities for $(N, \Phi_1)$ on $\mathcal{H}_1(\mathbb{D})$

- **Source location**: `arXiv:2307.07152v1`, Section 1, Example 1.1 (`main.tex`, lines 365–374).
- **Note**: For $N f(z) = z \frac{\partial}{\partial z} f(z)$ and the backward shift $\Phi_1 f(z) = \frac{f(z) - f(0)}{z}$ on $\mathcal{H}_1(\mathbb{D}) = H^2(\mathbb{D})$, line 372 writes $\Phi_1 N = N$ and $N \Phi_1 = N - \Phi_1$. Because $(N f)(0) = 0$, dividing $(N f)(z) = z f'(z)$ by $z$ removes the factor of $z$ and yields the ordinary derivative $\partial_z f(z)$ rather than $z f'(z)$.
- **Counterexample (`Papers/arxiv_2307_07152/AnalyticRepresentations.lean`)**: On the unit monomial state $e_1(z) = z \in \mathcal{H}_1(\mathbb{D})$ (`DiskHardySpace.hardyTaylorBasis 1`), we have $N e_1 = e_1$ and $\Phi_1 e_1 = e_0$, so:
  - $\Phi_1 (N e_1) = e_0 \neq e_1 = N e_1$ (`Papers.arxiv_2307_07152.hardyPhaseOp_hardyNumberOp_ne_self_basis_one`);
  - $N (\Phi_1 e_1) = 0 \neq e_1 - e_0 = (N - \Phi_1) e_1$ (`Papers.arxiv_2307_07152.hardyNumberOp_hardyPhaseOp_ne_sub_basis_one`).
  - More generally, for $f \in \mathcal{D}(N)$, $\Phi_1 N f = N f$ holds if and only if $f = f(0) e_0$ is constant (`Papers.arxiv_2307_07152.hardyPhaseOp_hardyNumberOp_eq_iff`).
- **Formalized statement**: For every $f \in \mathcal{D}(N) \subseteq \mathcal{H}_1(\mathbb{D})$ and $z \in \mathbb{D}$,
  $$(\Phi_1 N f)(z) = f'(z) \quad \text{and} \quad (N \Phi_1 f)(z) = f'(z) - (\Phi_1 f)(z),$$
  formalized in `Papers.arxiv_2307_07152.hardyPhaseOp_hardyNumberOp_apply_of_mem` and `Papers.arxiv_2307_07152.hardyNumberOp_hardyPhaseOp_apply_of_mem` (with $\Phi_1^* \Phi_1 N = N$ in `hardyPhaseOp_adjoint_hardyPhaseOp_hardyNumberOp`). Taking their difference preserves the stated commutator $[\Phi_1, N] = \Phi_1$ (`Papers.arxiv_2307_07152.hardyPhaseOp_hardyNumberOp_comm`).

### 2. Forward Shift $(\Phi_\lambda^*)^k$ vs. Multiplication by $z^k$ on $\mathcal{H}_\lambda(\mathbb{D})$ ($\lambda > 1$)

- **Source location**: `arXiv:2307.07152v1`, Section 1, Theorem 1.2 (equations (2)–(3), lines 385–402) and Section 2 (*Proof of Theorem 1.2*, line 426).
- **Note**: In $\mathcal{H}_\lambda(\mathbb{D})$ for $\lambda > 1$, the orthonormal basis $e_n(z) = \sqrt{\frac{\Gamma(n + \lambda)}{n!\, \Gamma(\lambda)}}\, z^n$ satisfies $\Phi_\lambda^* e_n = e_{n+1}$, whereas multiplication by $z^k$ acts as
  $$z^k e_n(z) = \sqrt{G_\lambda(n, k)}\, e_{n+k}(z), \qquad G_\lambda(n, k) := \frac{(n + k)!}{n!}\, \frac{\Gamma(n + \lambda)}{\Gamma(n + k + \lambda)}$$
  (`WeightedBergmanHilbert.mulPowCLM_bergmanBasis`). For $k \ge 1$ and $\lambda > 1$, $G_\lambda(n, k) < 1$ is strictly increasing in $n$ (`bergmanWeightFactor_lt_succ`). In line 426, solving $N f = w \Phi_\lambda^* f + k f$ by multiplying $g(z) = g(0) \sum_{n=0}^\infty \frac{w^n}{n!} e_n(z)$ by $z^k$ instead of applying $(\Phi_\lambda^*)^k$ introduces the extra factor $\sqrt{G_\lambda(n, k)}$ into the $e_{n+k}$-coefficients. While $f_{w,k}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n(z)$ satisfies the stated unit-norm criterion $I_{k,\lambda}(|w|^2) = (\bar{c} c)^{-1}$ (`norm_bergmanPaperState_eq_one_iff`) and coincides with a minimum uncertainty state when $k = 0$ (`isMinUncertaintyState_bergmanPaperState_zero`), it does not satisfy $N f = w \Phi_\lambda^* f + k f$ when $k \ge 1$, $w \neq 0$, and $\lambda > 1$, and equation (4) likewise fails for $f_{w,k}$ in that regime.
- **Counterexample (`Papers/arxiv_2307_07152/WeightedBergmanUncertainty.lean`)**: At $\lambda = 2 > 1$, $w = 1$, $k = 1$, and $c = (I_{1,2}(1))^{-1/2} > 0$, the state $f_{1,1,c}(z) = c z \sum_{n=0}^\infty \frac{1}{n!} e_n(z) \in \mathcal{H}_2(\mathbb{D})$ has unit norm ($\|f_{1,1,c}\|_{\mathcal{H}_2} = 1$, $I_{1,2}(|1|^2) = (\bar{c} c)^{-1}$) yet is not a minimum uncertainty state for $(N, \Phi_2)$ (`Papers.arxiv_2307_07152.not_isMinUncertaintyState_bergmanPaperState_two_one_one`).
- **Formalized statement**: For $\lambda > 1$, the minimum uncertainty states for $(N, \Phi_\lambda)$ in $\mathcal{H}_\lambda(\mathbb{D})$ are
  $$\tilde{f}_{w,k,c} = c (\Phi_\lambda^*)^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n = c \sum_{n=0}^\infty \frac{w^n}{n!} e_{n+k}$$
  with $(w, k) \in \mathbb{C} \times \mathbb{Z}_+$ and $c \in \mathbb{C}$ determined by $\sum_{n=0}^\infty \frac{|w|^{2n}}{(n!)^2} = (\bar{c} c)^{-1}$, satisfying $\langle N \rangle_{\tilde{f}_{w,k,c}} - w \overline{\langle \Phi_\lambda \rangle_{\tilde{f}_{w,k,c}}} = k$ (`Papers.arxiv_2307_07152.isMinUncertaintyState_bergman_iff`, `Papers.arxiv_2307_07152.expectation_bergmanCoherentState_sub`).

## Source & Attribution

- **Title**: *Minimum number-phase uncertainty states via weighted Bergman spaces*
- **Author(s)**: Yi C. Huang
- **Copyright**: Copyright © 2023 Yi C. Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.07152 (`arXiv:2307.07152v1`); arXiv math.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, examples, intermediate derivations, main classification theorems, and $\lambda \to 1^+$ Hardy-space limit results in `main.tex` (`arXiv:2307.07152v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conditional hypotheses:

1. **Hardy space $\mathcal{H}_1(\mathbb{D}) = H^2(\mathbb{D})$** (`Papers/arxiv_2307_07152/HardySpace.lean`): equips `Complex.DiskHardySpace 2` with its complex Hilbert-space structure via the linear isometric equivalence `DiskHardySpace.equivTauCetiHardy` with boundary Hardy space `TauCeti.HardySpace`, proves the radial-limit inner product formula `DiskHardySpace.tendsto_radialInner`, and constructs the orthonormal Taylor Hilbert basis $\{z^n : n \ge 0\}$ (`DiskHardySpace.hardyTaylorBasis`).
2. **Weighted Bergman Hilbert spaces $\mathcal{H}_\lambda(\mathbb{D})$ ($\lambda > 1$)** (`Papers/arxiv_2307_07152/WeightedBergmanSpace.lean`): constructs `WeightedBergmanHilbert lam` with probability-normalized weighted area measure $\frac{\lambda - 1}{\pi}(1 - |z|^2)^{\lambda - 2}\, \mathrm{d}A(z)$, proves completeness and inner-product/norm integral formulas, constructs the orthonormal monomial Hilbert basis $e_n(z) = \sqrt{\frac{\Gamma(n+\lambda)}{n!\Gamma(\lambda)}}\, z^n$ (`bergmanBasis`), and establishes properties of the Gamma weight factor $G_\lambda(n, k) = \frac{(n+k)!}{n!}\frac{\Gamma(n+\lambda)}{\Gamma(n+k+\lambda)}$ (`bergmanWeightFactor`) and multiplication by $z^k$ (`WeightedBergmanHilbert.mulPowCLM`).
3. **Hilbert-space number-phase operators and uncertainty classification** (`Papers/arxiv_2307_07152/NumberPhaseOperators.lean`): defines Dirac bra functionals (`bra`), the unbounded self-adjoint number operator $N$ (`numberOp`), the bounded exponential phase operator $\Phi$ (`phaseOp`) and its isometric adjoint $\Phi^*$, proves $[\Phi, N] = \Phi$ (`phaseOp_numberOp_comm`) and $N (\Phi^*)^k f = (\Phi^*)^k (N f + k f)$ (`numberOp_phaseOp_adjoint_pow`), establishes the Cauchy–Schwarz number-phase uncertainty inequality (`uncertainty_numberOp_phaseOp_ge`), and classifies minimum uncertainty states bijectively as normalized shifted coherent states `shiftedCoherentState b w k c` satisfying $\langle N \rangle_f - w \overline{\langle \Phi \rangle_f} = k$ (`isMinUncertaintyState_iff_shiftedCoherentState`, `expectation_shiftedCoherentState_sub`).
4. **Analytic differential and shift representations** (`Papers/arxiv_2307_07152/AnalyticRepresentations.lean`): realizes $(N, \Phi_\lambda)$ on $\mathcal{H}_\lambda(\mathbb{D})$ and $(N, \Phi_1)$ on $\mathcal{H}_1(\mathbb{D})$, proves $(N f)(z) = z f'(z)$ on $\mathbb{D}$, proves the backward-shift formula $(\Phi_1 f)(z) = (f(z) - f(0))/z$ and forward-shift formula $(\Phi_1^* f)(z) = z f(z)$ on $\mathcal{H}_1(\mathbb{D})$, and classifies minimum uncertainty states on $\mathcal{H}_1(\mathbb{D})$ as shifted Barut–Girardello states $c z^k e^{w z}$ (`isMinUncertaintyState_hardy_iff`).
5. **Weighted Bergman minimum uncertainty states and $\lambda \to 1^+$ limit** (`Papers/arxiv_2307_07152/WeightedBergmanUncertainty.lean`): formalizes the normalization series $I_{k,\lambda}(t)$ (`bergmanNormSeries`), analyzes the family $f_{w,k,c}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n(z)$ (`bergmanPaperState`) including its unit-norm condition (`norm_bergmanPaperState_eq_one_iff`), $\lambda \to 1^+$ Hardy limit (`tendsto_bergmanPaperState_apply_nhdsGT_one`), and $k = 0$ optimality (`isMinUncertaintyState_bergmanPaperState_zero`), and proves the complete classification of minimum uncertainty states on $\mathcal{H}_\lambda(\mathbb{D})$ ($\lambda > 1$) as `bergmanCoherentState lam w k c` (`isMinUncertaintyState_bergman_iff`, `expectation_bergmanCoherentState_sub`).

## Module Map

| Source (`arXiv:2307.07152v1`, `main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Hardy space $\mathcal{H}_1(\mathbb{D})$ & Taylor basis | `Papers/arxiv_2307_07152/HardySpace.lean` | `DiskHardySpace.equivTauCetiHardy`, `DiskHardySpace.tendsto_radialInner`, `DiskHardySpace.hardyTaylorBasis` |
| Section 1 & Section 2: Weighted Bergman space $\mathcal{H}_\lambda(\mathbb{D})$, basis $\{e_n\}$, weight factor $G(n, k)$ | `Papers/arxiv_2307_07152/WeightedBergmanSpace.lean` | `WeightedBergmanHilbert`, `bergmanBasis`, `bergmanWeightFactor`, `WeightedBergmanHilbert.mulPowCLM` |
| Section 1 & Section 2: Operators $N, \Phi, \Phi^*$, commutator (1), Cauchy–Schwarz derivation | `Papers/arxiv_2307_07152/NumberPhaseOperators.lean` | `numberOp`, `phaseOp`, `phaseOp_numberOp_comm`, `uncertainty_numberOp_phaseOp_ge`, `isMinUncertaintyState_iff_shiftedCoherentState` |
| Section 1 (Example 1.1) & Section 3: Analytic representations and Hardy-space Barut–Girardello states | `Papers/arxiv_2307_07152/AnalyticRepresentations.lean` | `bergmanNumberOp_apply_of_mem`, `hardyNumberOp_apply_of_mem`, `hardyPhaseOp_apply_of_mem_ne_zero`, `hardyCoherentState`, `isMinUncertaintyState_hardy_iff` |
| Section 1 (Theorem 1.2), Section 2 & Section 3: Weighted Bergman classification and $\lambda \to 1^+$ limit | `Papers/arxiv_2307_07152/WeightedBergmanUncertainty.lean` | `bergmanNormSeries`, `bergmanPaperState`, `bergmanCoherentState`, `isMinUncertaintyState_bergman_iff`, `expectation_bergmanCoherentState_sub` |
