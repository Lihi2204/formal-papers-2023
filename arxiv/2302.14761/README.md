# On the Convergence of Certain Indefinite Theta Series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Xiaoyu Zhang**, *On the convergence of certain indefinite theta series*,
`arXiv:2302.14761v1` (*Acta Arithmetica* 215 (2024), 309–325).

## Formalization Notes

The notes below record statement discrepancies in Xiaoyu Zhang, *On the convergence of certain
indefinite theta series*, `arXiv:2302.14761v1` (`main.tex`), along
with their compiling counterexamples and amended statements in `namespace Papers.arxiv_2302_14761`.

### 1. Isotropic Vectors `(C_j, C_j) = 0` in Theorem 1.1(1) (`main.tex`, lines 199, 536–540)

- **Source statement and proof step**: Theorem 1.1(1) (`\label{main theorem}`(1), line 199) asserts
  that for any nonzero vectors $\mathcal{C} = \{C_1, \dots, C_N\}$ in an inner product space $V$ of
  signature $(n, 2)$ satisfying `(I.1)`–`(I.3)`, (a) $\mathbf{w}(x; \mathcal{C})$ is constant on
  $V_{<0}$, and (b) the indefinite theta series $\theta_\mu(\tau)$ is termwise absolutely
  convergent. While assertion (a) holds in full generality including null vectors (`Winding.lean`:
  `windingSum_eq_of_mem_negCone`), assertion (b) requires strict negativity $(C_j, C_j) < 0$ when
  $n \ge 1$. In Case (3) of the proof of Theorem 1.1(1) (lines 536–540), when $(C_j, C_j) = 0$ and
  a boundary vector $x_0 \in \overline{U} \cap \overline{V}_{<0}$ is parallel to $C_j$, condition
  `(I.2)` gives $(x_0, C_{j-1}) = (x_0, C_{j+1}) = 0$, whereas line 538 writes
  $\mathrm{sgn}(x, C_{j-1}) + \mathrm{sgn}(x, C_{j+1}) = 0 + 0 = 0$ for an interior point
  $x \in U$ near $x_0$. Because $x \in \mathrm{Reg}(\mathcal{C})$ satisfies $(x, C_{j \pm 1}) \ne 0$
  and can have $\mathrm{sgn}(x, C_{j-1}) = \mathrm{sgn}(x, C_{j+1})$, $\Phi(x; \mathcal{C})$ need
  not vanish on $U$, and lattice cosets $\mu + L$ can visit $U$ infinitely often with bounded
  quadratic norm $(x, x)$.
- **Compiling counterexamples** (`Papers/arxiv_2302_14761/NullCounterexamples.lean`):
  - `exists_even_integral_lattice_not_summable_indefThetaTerm` constructs an even unimodular full
    $\mathbb{Z}$-lattice $L = \mathbb{Z}^4$ in signature $(2, 2)$ ($B(x, y) = x_0 y_2 + x_2 y_0 +
    x_1 y_3 + x_3 y_1$), $\mu = 0 \in L^\vee$, $v \in V_{<0}$, and 4 pairwise non-parallel
    primitive lattice vectors satisfying `(I.1)`–`(I.3)` and `NoThreeConsecutiveNull` (with a single
    null vector $C_0 = (1, 0, 0, 0)$) for which $\theta_0(\tau)$ has constant nonzero summand along
    $g_k = (k + 1, 1, 0, 1) \in L$ and diverges at every $\tau$ in the upper half-plane.
  - `exists_regSet_even_lattice_not_summable_indefThetaTerm` constructs an even integral full
    $\mathbb{Z}$-lattice $L = (2\mathbb{Z})^3$ in signature $(1, 2)$ ($B(x, y) = x_0 y_0 - x_1 y_1
    - x_2 y_2$), $\mu = 0 \in L^\vee$, $v \in V_{<0}$, and 4 pairwise non-parallel vectors
    satisfying `(I.1)`–`(I.3)` and `NoThreeConsecutiveNull` (with $C_0 = (1, 1, 0)$) together with
    an injective Pell sequence $x_m \in L \cap \mathrm{Reg}(\mathcal{C})$ lying strictly inside the
    open regular locus along which $B(x_m, x_m) = 4$ and $\Phi(x_m; \mathcal{C}) = 4$, so
    $\theta_0(\tau)$ diverges both in norm and conditionally at every $\tau$.
- **Amended theorems** (`Papers/arxiv_2302_14761/Convergence.lean`):
  `summable_norm_indefThetaTerm` and `summable_indefThetaTerm` establish termwise absolute
  convergence in the Funke–Kudla strict-negativity regime $\forall j,\; (C_j, C_j) < 0$ (where no
  $C_j$ is null; see `Boundary.lean`: `exists_open_nhds_windingSum_eq_of_mem_closure_negCone`), and
  `summable_norm_indefThetaTerm_of_sigPos_eq_zero` establishes convergence in definite signature
  $(0, 2)$ even when null vectors occur.

### 2. Explicit `PairwiseNonParallel` and `NoThreeConsecutiveNull` Hypotheses in Proposition 2.5 and Theorem 1.1(2) (`main.tex`, lines 204, 583, 586–601, 671)

- **Source statements and proof steps**:
  1. Proposition 2.5 (line 583) states that for any $N$ nonzero vectors $\mathcal{C}$ satisfying
     `(I.1)` and `(I.2)`, constancy of $\mathbf{w}(v; \mathcal{C})$ on $V_{<0}$ implies `(I.3)`,
     omitting the condition that no three consecutive vectors in $\mathcal{C}$ are all null (which
     is stated in Theorem 1.1(2) at line 204 and explicitly used at line 671 of the proof of
     Proposition 2.5).
  2. Both Proposition 2.5 (line 583) and Theorem 1.1(2) (line 204) omit the hypothesis that the
     vectors in $\mathcal{C}$ are pairwise non-parallel (`PairwiseNonParallel`). Lines 586–601 of
     the proof of Proposition 2.5 perturb $\mathcal{C}$ to pairwise non-parallel $\mathcal{C}'$
     preserving $\mathbf{w}(v; \mathcal{C}) = \mathbf{w}(v; \mathcal{C}')$ at a single fixed
     regular vector $v \in V_{<0} \cap \mathrm{Reg}(\mathcal{C})$, which does not ensure that
     $\mathbf{w}(-; \mathcal{C}')$ remains globally constant across $V_{<0}$: antiparallel or
     parallel pairs in $\mathcal{C}$ can cancel each other's sign jumps across $C_j^\perp$ while
     violating `(I.3)`.
- **Compiling counterexamples** (`Papers/arxiv_2302_14761/Converse.lean`):
  - `exists_strict_neg_injective_not_incidenceThree_of_summable` exhibits 4 pairwise distinct
    strictly negative lattice vectors (`(0, 2, 0)`, `(0, 0, 2)`, `(0, 4, 0)`, `(0, 0, -2)`) in the
    even integral lattice $(2\mathbb{Z})^3$ of signature $(1, 2)$ satisfying `(I.1)`, `(I.2)`, and
    `NoThreeConsecutiveNull`, with $\mathbf{w}(x; \mathcal{C}) = 0$ identically on $\mathbb{R}^3$
    and termwise absolutely convergent $\theta_0(\tau)$ at every $\tau$, yet violating `(I.3)`.
  - `exists_pairwiseNonParallel_three_null_not_incidenceThree` exhibits 3 pairwise non-parallel
    nonzero null vectors (`(1, 0, 0, 0)`, `(0, 1, 0, 0)`, `(-1, -1, 0, 0)`) in signature $(2, 2)$
    satisfying `(I.1)` and `(I.2)` with $\mathbf{w}(v; \mathcal{C}) = -1$ identically constant on
    $V_{<0}$, yet violating `(I.3)` since $(C_{j-1}, C_{j+1}) = 0$.
- **Amended theorems**: `incidenceThree_of_windingSum_const_on_negCone_inter_regSet` and
  `incidenceThree_of_windingSum_const_on_negCone` (`WindingConverse.lean`), together with
  `incidenceThree_of_summable_indefThetaTerm`, `incidenceThree_of_summable_norm_indefThetaTerm`, and
  `summable_norm_indefThetaTerm_iff_incidenceThree` (`Converse.lean`), include explicit
  `PairwiseNonParallel` and `NoThreeConsecutiveNull` hypotheses.

### 3. Modular Nome Sign Convention (`main.tex`, line 120 vs. lines 569–575)

- **Source formula**: Line 120 writes $q = e^{-2 i \pi \tau}$ for $\tau = u + v i$ with $v > 0$
  (for which $|q| = e^{2 \pi v} > 1$), whereas the Gaussian convergence estimates in §2 (lines
  569–575) evaluate $|q^{(x,x)/2}|$ using the standard modular nome $q = e^{2 \pi i \tau}$ so that
  $q^{(x,x)/2} = e^{\pi i (x,x) \tau}$ has modulus $e^{-\pi \mathrm{Im}(\tau) (x,x)}$.
- **Compiling counterexample** (`Papers/arxiv_2302_14761/Convergence.lean`):
  `not_summable_inverted_nome_lorentzStrictNegTriangle` proves that with $q = e^{-2 i \pi \tau}$
  ($q^{(x,x)/2} = e^{-\pi i B(x,x) \tau}$), the indefinite theta series for the strictly negative
  $(1, 2)$ 3-gon `lorentzStrictNegTriangle` over $(2\mathbb{Z})^3$ fails to be summable at every
  $\tau$ in the upper half-plane.
- **Formalization** (`Papers/arxiv_2302_14761/Defs.lean`): `indefThetaTerm` and `zwegersThetaTerm`
  use the standard modular nome factor $\exp(\pi i B(x, x) \tau)$.

### 4. Hyperplane-Crossing Sign Conditions and Coefficient (`main.tex`, lines 212–219)

- **Source formulas**: For the straight segment $\gamma_j(s) = (1 - s) C_j + s C_{j+1}$
  ($s \in [0, 1]$), lines 212 and 217 state that $\gamma_j$ passes through $v^\perp$ iff
  $(v, C_j)(v, C_{j+1}) \ge 0$ and lies outside $v^\perp$ iff $(v, C_j)(v, C_{j+1}) < 0$, and line
  219 states that if $\gamma(\mathcal{C})$ passes $r$ times through $v^\perp$ for
  $v \in \mathrm{Reg}(\mathcal{C})$, then $\mathbf{w}(v; \mathcal{C}) = N - 4r$. Because
  $(v, \gamma_j(s)) = (1 - s)(v, C_j) + s(v, C_{j+1})$ vanishes at some $s \in [0, 1]$ iff
  $(v, C_j)$ and $(v, C_{j+1})$ do not have the same strict sign, the conditions are reversed
  ($(v, C_j)(v, C_{j+1}) \le 0$ for intersecting $v^\perp$ and $> 0$ for missing $v^\perp$), and
  each of the $r$ crossing segments contributes $-1$ rather than $+1$ to the sum of $N$ terms, giving
  $\mathbf{w}(v; \mathcal{C}) = N - 2r$ with $r$ even ($N - 4k$ when $r = 2k$ counts pairs of
  crossings).
- **Compiling counterexample** (`Papers/arxiv_2302_14761/Convergence.lean`):
  `crossingCount_lorentzStrictNegTriangle_discrepancy` evaluates the regular negative vector
  `lorentzStrictNegBaseVec` on the $N = 3$ strictly negative triangle `lorentzStrictNegTriangle`,
  showing $r = 2$ crossings, $\mathbf{w}(v; \mathcal{C}) = -1 = 3 - 2 \cdot 2 \ne 3 - 4 \cdot 2$,
  an edge with $(v, C_0)(v, C_1) > 0$ disjoint from $v^\perp$, and an edge with
  $(v, C_1)(v, C_2) < 0$ intersecting $v^\perp$.
- **Amended theorems** (`Papers/arxiv_2302_14761/Defs.lean`):
  `exists_mem_Icc_bilin_polygonSegment_eq_zero_iff`,
  `forall_mem_Icc_bilin_polygonSegment_ne_zero_iff`, `windingSum_eq_sub_two_mul_crossingCount`, and
  `even_crossingCount_of_mem_regSet`.

## Source & Attribution

- **Title**: *On the convergence of certain indefinite theta series*
- **Author(s)**: Xiaoyu Zhang
- **Copyright**: Copyright © 2023 Xiaoyu Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.14761 (`arXiv:2302.14761v1`); DOI: https://doi.org/10.4064/aa230418-10-3; *Acta Arithmetica* 215 (2024), 309–325
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2302_14761` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or open-conjecture hypotheses:

- Every mathematical definition, geometric property, lemma, proposition, theorem, and remark in `arXiv:2302.14761v1` (`main.tex`, §1–§2) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`LinearMap.BilinForm`, `QuadraticForm`, `sigPos`/`sigNeg`, `IsZLattice`, and `UpperHalfPlane`).
- Four statement discrepancies in `arXiv:2302.14761v1` (strict negativity vs. isotropic vectors `(C_j, C_j) = 0` in Theorem 1.1(1) when `n ≥ 1`, explicit `PairwiseNonParallel` and `NoThreeConsecutiveNull` hypotheses in Proposition 2.5 and Theorem 1.1(2), the modular nome sign `q = e^{2 \pi i \tau}`, and hyperplane-crossing inequalities/coefficients) are accompanied by compiling counterexamples and sharp amended theorems; see `## Formalization Notes`.
- The motivational background paragraph in §1 (lines 228–250) recalling the non-holomorphic modular completion formula $\widehat{\theta}_\mu(\tau)$ via $E_2(C, C'; x)$ from Alexandrov–Banerjee–Manschot–Pioline (cited without proof or modular-transformation claims in this paper) is narrative context outside the paper's proved results.

## Module Map

| Module | Contents & Key Declarations |
|:--- |:--- |
| `Papers/arxiv_2302_14761/Defs.lean` | `negCone`, `regSet`, `IncidenceOne`, `IncidenceTwo`, `IncidenceThree`, `NoThreeConsecutiveNull`, `PairwiseNonParallel`, `windingSum`, `indefThetaKernel`, `indefThetaTerm`, `indefThetaSeries`, `zwegersKernel`, `zwegersThetaTerm`, `zwegersThetaSeries`, hyperplane crossings (`polygonSegment`, `crossingCount`, `windingSum_eq_sub_two_mul_crossingCount`, `even_crossingCount_of_mem_regSet`), Lemma 2.1 (`isLocallyConstant_windingSum_restrict_regSet`), segment non-positivity (`bilin_polygonSegment_self_nonpos`), signature diagonalization (`exists_linearEquiv_realSignatureForm`) |
| `Papers/arxiv_2302_14761/Winding.lean` | Lemma 2.2 (`bilin_prev_mul_next_lt_zero_of_mem_negCone`, `sign_prev_mul_sign_next_lt_zero_of_mem_negCone`), Lemma 2.3 (`isLocallyConstant_windingSum_restrict_negCone`, `windingSum_comp_eq_of_continuousOn_negCone`), negative-cone path-connectedness (`isPathConnected_negCone`), Lemma 2.4 & first assertion of Theorem 1.1(1) (`windingSum_eq_of_mem_negCone`, `indefThetaKernel_eq_zero_of_mem_negCone`, `indefThetaTerm_eq_zero_of_mem_negCone`) |
| `Papers/arxiv_2302_14761/Boundary.lean` | Open density of `regSet` and `negCone ∩ regSet` (`dense_regSet`, `closure_negCone_inter_regSet_eq`), light-cone closure (`closure_negCone_eq_self_nonpos`), uniform positive-definite quadratic lower bounds on closed cones disjoint from `{x \| B x x ≤ 0}` (`exists_pos_mul_norm_sq_le_of_forall_pos`, `exists_pos_mul_posDef_le_of_forall_pos`), open conical neighborhoods around `{x \| B x x ≤ 0} \ {0}` where `windingSum` is constant under strict negativity (`exists_open_nhds_windingSum_eq_of_mem_closure_negCone`) and where `zwegersKernel` vanishes in signature `(n, 1)` (`exists_open_nhds_zwegersKernel_eq_zero_of_nonpos`) |
| `Papers/arxiv_2302_14761/Convergence.lean` | Amended Theorem 1.1(1) convergence in the strict-negativity regime (`summable_norm_indefThetaTerm`, `summable_indefThetaTerm`) and in definite signature `(0, 2)` (`summable_norm_indefThetaTerm_of_sigPos_eq_zero`), Zwegers `(n, 1)` convergence (`summable_norm_zwegersThetaTerm`, `summable_zwegersThetaTerm`), explicit Lorentzian `(1, 2)` 3-gon witness (`lorentzStrictNegTriangle_properties`, `windingSum_lorentzStrictNegTriangle_eq_neg_one`), crossing and nome counterexamples (`crossingCount_lorentzStrictNegTriangle_discrepancy`, `not_summable_inverted_nome_lorentzStrictNegTriangle`) |
| `Papers/arxiv_2302_14761/NullCounterexamples.lean` | Counterexamples to un-amended Theorem 1.1(1) when isotropic vectors `B (C j) (C j) = 0` are permitted in indefinite signature: signature `(2, 2)` even unimodular lattice `ℤ^4` (`exists_even_integral_lattice_not_summable_indefThetaTerm`) and signature `(1, 2)` even lattice `(2ℤ)^3` with Pell sequence inside `regSet` (`exists_regSet_even_lattice_not_summable_indefThetaTerm`) |
| `Papers/arxiv_2302_14761/WindingConverse.lean` | Amended Proposition 2.5 (`incidenceThree_of_windingSum_const_on_negCone_inter_regSet`, `incidenceThree_of_windingSum_const_on_negCone`) |
| `Papers/arxiv_2302_14761/Converse.lean` | Amended Theorem 1.1(2) and equivalence (`indefThetaKernel_eq_zero_on_negCone_inter_regSet_of_summable`, `incidenceThree_of_summable_indefThetaTerm`, `incidenceThree_of_summable_norm_indefThetaTerm`, `summable_norm_indefThetaTerm_iff_incidenceThree`), odd-`N` (`N = 3`) non-vanishing winding and unshifted divergence (`windingSum_ne_zero_of_odd_of_mem_regSet`, `windingSum_ne_zero_of_odd_of_mem_negCone`, `not_summable_unshifted_theta_of_odd`), Remark 2.6 (`bilin_lt_zero_of_summable_zwegersThetaTerm`, `summable_norm_zwegersThetaTerm_iff_bilin_lt_zero`), and sharpness counterexamples (`exists_strict_neg_injective_not_incidenceThree_of_summable`, `exists_pairwiseNonParallel_three_null_not_incidenceThree`) |
