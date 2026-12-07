# Formalization of Daizhan Cheng: *From DK-STP to Non-square General Linear Algebras and General Linear Groups*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Daizhan Cheng, *From DK-STP to Non-square General Linear
Algebras and General Linear Groups*, `arXiv:2305.19794v2`
(`DKSTP-2.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external megatheorems.

## Source & Attribution

- **Title**: *From DK-STP to Non-square General Linear Algebras and General Linear Groups*
- **Author(s)**: Daizhan Cheng
- **Copyright**: Copyright © 2023 Daizhan Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.19794 (`arXiv:2305.19794v2`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all compiled definitions, constructions, lemmas,
  propositions, theorems, corollaries, examples, and diagrams in Sections 1–7, Appendix-1, and
  Appendix-2 of `DKSTP-2.tex` (including Figures `Fig. 1.1`,
  `Fig. 8.1`, and `Fig. 9.1`), reusing the upstream `PaperLib.Geometry.Lie.ImmersedSubgroup`
  Lie subalgebra–immersed Lie subgroup correspondence. Section 8 (*Concluding Remarks*) consists of
  prose outlook and future directions (`DKSTP-2.tex:2740–2796`).
- **Source note on section/label numbering**: In `DKSTP-2.tex`, Sections 6 and 7 are titled
  *STP-based General Linear Algebra* and *STP-based General Linear Group*, while internal LaTeX
  labels in the source file follow the author's earlier draft numbering (e.g., `d5.*`, `e10.*`,
  `t9.*`, `p7.*`, `p8.*`). Compiled section, theorem, proposition, lemma, corollary, remark, and
  example numbers are used throughout this document.
- **Statement discrepancies and repairs**: Where the source preprint contains local index, sign,
  domain, uniqueness, or homomorphism/surjectivity discrepancies, `## Formalization Notes` below
  records exact `DKSTP-2.tex` line citations alongside formal standard-Lean-axioms counterexample
  theorems and repaired formulations covering all downstream results.

## Module Map

| Module | Paper Section | Summary |
| :--- | :--- | :--- |
| [`Papers.arxiv_2305_19794`](Papers/arxiv_2305_19794/) | All | Public re-export umbrella for the paper formalization |
| `Papers.arxiv_2305_19794.Defs` | §§1–2.2, App-1 | Classical MM/MV/VV STPs, left/right/weighted DK-STPs, weight families, normal CDF weights |
| `Papers.arxiv_2305_19794.BlockBridge` | §§2.3–2.4 | Block multiplication rules, bridge matrices `\Psi`, staircase injectivity, Gram invertibility |
| `Papers.arxiv_2305_19794.AlgebraicLaws` | §3, App-1 | Distributivity, associativity, mixed products, iterated DK-STP powers |
| `Papers.arxiv_2305_19794.NonSquareRingDefs` | §§4.1–4.2 | Four non-unital DK-STP matrix rings, zero-row/col subrings, Kronecker all-ones/avg lemmas |
| `Papers.arxiv_2305_19794.NonSquareRing` | §§4.3–4.4 | `J_s`-Kronecker embeddings `\pi_1`, `\pi_2`, weighted counterexamples, scaling non-isomorphism |
| `Papers.arxiv_2305_19794.NonSquareRingIso` | §4.5 | Orthogonal/unitary Kronecker automorphisms, transpose/`^*` anti-isomorphisms and disproofs |
| `Papers.arxiv_2305_19794.DimensionFreeSpace` | §5.1 (part 1) | Dimension-free Euclidean space `\mathbb{R}^\infty`, pseudo-metric, inner-product quotient `\Omega` |
| `Papers.arxiv_2305_19794.DimensionFreeAction` | §5.1 (part 2) | Matrix monoids `\mathcal{M}` and `\Sigma`, continuous action on `\Omega`, discrete S-systems |
| `Papers.arxiv_2305_19794.DkDynamics` | §§5.2, 5.4 | DK-norm unboundedness & sharp bounds, `m \mid n` dichotomy, square restrictions `\Pi_A`, continuous-time ODEs |
| `Papers.arxiv_2305_19794.CayleyHamilton` | §5.3 | Generalized Cayley–Hamilton theorem, `\Pi`-determinant, `\Pi`-inverses, `\Pi`-eigenvalues/`\mathbb{C}^\infty` |
| `Papers.arxiv_2305_19794.GeneralLinearAlgebra` | §6, §7 center, App-2 | `\gl(m \times n, \mathbb{F})`, `\mathcal{D}_s`/`\mathcal{I}_s` subalgebras, Killing trace formula, centers, `\Gamma` matrix |
| `Papers.arxiv_2305_19794.GeneralLinearGroup` | §7.1 | Circle monoid `g_{m \times n}`, `E_{m \times n}(A)` unit criterion, unit manifold `M^0_{m \times n}`, circle exponential `E_0` |
| `Papers.arxiv_2305_19794.NonSquareGL` | §7.1, `Fig. 8.1` | Connected identity component `g^0_{m \times n}`, affine monoid `g^a_{m \times n}`, Lie group `\mathrm{GL}(m \times n, \mathbb{R})`, `\Exp = \pi \circ E_0`, conjugation |
| `Papers.arxiv_2305_19794.NonSquareLieSubgroups` | §7, `Fig. 9.1` | Lie algebra correspondence `\mathrm{Lie}(\mathrm{GL}(m \times n, \mathbb{R})) \simeq \gl(m \times n, \mathbb{R})`, `s \mid \gcd(m, n)` connected immersed Lie subgroups |
| `Papers.arxiv_2305_19794.NonSquareGLHomomorphisms` | §7, App-2(iii) | Lie algebra/group homomorphisms to `\gl(m, \mathbb{F})` and `\mathrm{GL}^+(m, \mathbb{R})`, non-isomorphism & non-surjectivity disproofs, `\Gamma_{2 \times 4}` row 36 |

## Formalization Notes

The following mathematical discrepancies were encountered in the compiled LaTeX source
(`DKSTP-2.tex`, `arXiv:2305.19794v2`). Each item is accompanied by
formal counterexample or disproof theorems and sharp repaired formulations proved under standard
Lean axioms inside `namespace Papers.arxiv_2305_19794`.

### 1. Index Ranges and Block-Multiplication Dimensions (§§2.2–2.3)

- **Entrywise column bound in Remark 2.7 (`DKSTP-2.tex:411, 436`, eqs. `(2.201)`, `(2.205)`, `arXiv:2305.19794v2`)**:
  For a product matrix `C \in M_{m \times q}`, the column index bound is printed as `j = [1, n]`
  instead of `j \in [1, q]`. Formalized with the exact column bound `j : Fin q` in `Defs.lean`
  (`rightDkStp_apply_eq_rightVvStp`, `weightedDkStp_apply_eq_weightedVvStp`,
  `weightedRightDkStp_apply_eq_weightedRightVvStp`).
- **Block count `\gcd(p, q)` vs. `\gcd(n, p)` and right-STP failure (`DKSTP-2.tex:462–494`, Proposition 2.9, Remark 2.10, `arXiv:2305.19794v2`)**:
  For `A \in M_{m \times n}` and `B \in M_{p \times q}`, Proposition 2.9 prints the
  inner block count as `r = \gcd(p, q)` rather than `r = \gcd(n, p)`, and swaps "rows" and
  "columns" relative to the displayed block matrices. In addition, Remark 2.10(i)
  extends the equal-block decomposition only to vector inner products, not to general right-STP or
  right DK-STP block multiplication.
  - Counterexample theorems (`BlockBridge.lean`):
    `Papers.arxiv_2305_19794.prop_2_9_gcd_erratum_witness` (`n = 3, p = 2, q = 2`, where
    `\gcd(p, q) = 2` does not divide `n = 3`),
    `Papers.arxiv_2305_19794.exists_rightVvStp_ne_sum_vecBlock`, and
    `Papers.arxiv_2305_19794.exists_rightDkStp_matBlock_ne`.
  - Repaired theorems: `Papers.arxiv_2305_19794.dkStp_matBlock`,
    `Papers.arxiv_2305_19794.dkStp_matBlock_gcd`,
    `Papers.arxiv_2305_19794.weightedDkStp_matBlock`, and
    `Papers.arxiv_2305_19794.weightedDkStp_matBlock_gcd` for any `r` dividing both `n` and `p`
    (in particular `r = Nat.gcd n p`).

### 2. Non-Square DK-STP Rings (§4)

- **Zero-row and zero-column subscript swap in Example 4.5(iii) (`DKSTP-2.tex:813`, `arXiv:2305.19794v2`)**:
  Prints `\Col_r(A)=0, \Row_s=0` with row/column swapped relative to the index sets
  `r \in \mathbf{r} \subset [1, m]` and `s \in \mathbf{s} \subset [1, n]`. Formalized with
  `rows ⊆ Fin m` and `cols ⊆ Fin n` in `NonSquareRingDefs.lean` (`rowColZeroSubring` and right and
  weighted variants).
- **Scaling non-isomorphism and weighted embeddings (`DKSTP-2.tex:902–1014`, Theorem 4.8, Remark 4.9, `arXiv:2305.19794v2`)**:
  1. Theorem 4.8 concludes `R(m \times n, \mathbb{F}) \simeq R(sm \times sn, \mathbb{F})`.
     When `1 \le m`, `1 \le n`, and `2 \le s`, the embeddings `\pi_1(A) = J_s \otimes A` and
     `\pi_2(A) = A \otimes J_s` map onto proper subrings of dimension `mn < s^2 mn`, and no ring
     isomorphism `R(m \times n, \mathbb{F}) \simeq+* R(sm \times sn, \mathbb{F})` exists over any
     characteristic-zero field.
  2. Remark 4.9 claims that all parts of Theorem 4.8 hold for
     `R^w_{\ttimes}` and `R^w_{\btimes}`. In fact, `\pi_2` is not multiplicative for general
     positive weights on `WeightedNonSquareRing`, and `\pi_1` is not multiplicative for general
     positive weights on `WeightedRightNonSquareRing`.
  - Counterexample / disproof theorems (`NonSquareRing.lean`):
    `Papers.arxiv_2305_19794.isEmpty_ringEquiv_scale`,
    `Papers.arxiv_2305_19794.exists_weighted_pi2_not_mul`, and
    `Papers.arxiv_2305_19794.exists_weightedRight_pi1_not_mul`.
  - Repaired theorems: `Papers.arxiv_2305_19794.pi1Hom`, `pi2Hom`,
    `pi1RangeEquivPi2Range`, `rightPi1Hom`, `rightPi2Hom`, `rightPi1RangeEquivPi2Range`,
    `weightedPi1Hom`, and `weightedRightPi2Hom`.
- **Transpose and conjugate-transpose anti-isomorphisms (`DKSTP-2.tex:1105–1121`, Proposition 4.13, eqs. `(4.8)`–`(4.9)`, Remark 4.14, `arXiv:2305.19794v2`)**:
  Claims that transpose `A \mapsto A^T` over `\mathbb{R}` and conjugate transpose `A \mapsto A^H`
  over `\mathbb{C}` are ring isomorphisms `R(m \times n, \mathbb{F}) \cong R(n \times m, \mathbb{F})`
  (and likewise for the right and weighted variants). Because `(A \ttimes B)^T = B^T \ttimes A^T`,
  these maps reverse multiplication—even in the square case `m = n = 2`—and for
  `1 \le m, 1 \le n, m \ne n` over characteristic-zero fields no ring isomorphism
  `R(m \times n, \mathbb{F}) \simeq+* R(n \times m, \mathbb{F})` exists. Moreover, weighted
  conjugate transpose over `\mathbb{C}` preserves reverse multiplication only under star-invariant
  weights.
  - Counterexample / disproof theorems (`NonSquareRingIso.lean`):
    `Papers.arxiv_2305_19794.exists_transpose_dkStp_ne`,
    `Papers.arxiv_2305_19794.exists_conjTranspose_dkStp_ne`,
    `Papers.arxiv_2305_19794.exists_transpose_dkStp_ne_square`,
    `Papers.arxiv_2305_19794.exists_transpose_rightDkStp_ne`,
    `Papers.arxiv_2305_19794.exists_transpose_weightedDkStp_ne`,
    `Papers.arxiv_2305_19794.exists_transpose_weightedRightDkStp_ne`,
    `Papers.arxiv_2305_19794.isEmpty_ringEquiv_transpose` (`_real`, `_complex`),
    `Papers.arxiv_2305_19794.isEmpty_weightedRingEquiv_transpose`, and
    `Papers.arxiv_2305_19794.isEmpty_rightRingEquiv_transpose_one`.
  - Repaired theorems: ring anti-isomorphisms into the multiplicative opposite `Rᵐᵒᵖ`:
    `transposeAntiEquiv`, `rightTransposeAntiEquiv`, `weightedTransposeAntiEquiv`,
    `weightedRightTransposeAntiEquiv`, `conjTransposeAntiEquiv`, `rightConjTransposeAntiEquiv`,
    `weightedConjTransposeAntiEquiv`, and `weightedRightConjTransposeAntiEquiv`.

### 3. Dimension-Free Action, Generalized Cayley–Hamilton, and Dynamics (§5)

- **DK-norm domain dependence (`DKSTP-2.tex:1268–1300`, Proposition 5.4, `(7.2.301)`, `arXiv:2305.19794v2`) and `\Phi_{4 \times 3}` dimensions (`DKSTP-2.tex:1410–1507`, Example 5.12(ii))**:
  1. Because `vvStp (A i) x = \lcm(n, p) \, (A_i \cdot x)` carries an input-dimension-dependent
     factor `\lcm(n, p)`, the ratio `\|A \ttimes x\| / \|x\|` is unbounded over `\mathbb{R}^\infty`
     for every nonzero matrix `A`. Even for fixed input dimension `p = n`, equality in `(7.2.301)`
     can fail (for instance at `x = \mathbf{1}_n` when rows have unequal non-orthogonal entries).
  2. In Example 5.12(ii), `\Phi_{4 \times 3}` (`bridgeRight 4 3`) is printed as a
     `3 \times 3` matrix rather than a `4 \times 3` all-ones matrix.
  - Counterexample / repaired theorems (`DkDynamics.lean`):
    `Papers.arxiv_2305_19794.dkOpRatio_unbounded_of_ne_zero`,
    `Papers.arxiv_2305_19794.dkStpAction_vvNorm_le`,
    `Papers.arxiv_2305_19794.dkStpAction_vvNorm_onesMat`,
    `Papers.arxiv_2305_19794.dkStp_vvNorm_onesVec_lt`, and
    `Papers.arxiv_2305_19794.example_7_2_6_rightSqRestrict`.
- **Cross-dimension `\Pi`-determinant, full rank vs. `\Pi`-invertibility, and `\Pi`-inverse non-uniqueness (`DKSTP-2.tex:1670–1686`, Proposition 5.18(ii), `(7.3.402)` and `DKSTP-2.tex:1723–1792`, Theorem 5.19, `arXiv:2305.19794v2`)**:
  1. Eq. `(7.3.402)` states `\Det(A \ttimes B) = \Det(A)\Det(B)` without dimension restriction; it
     holds when `A` and `B` have equal dimensions `(m, n)`, but fails across mismatched dimensions.
     Also, `\Pi`-invertibility implies full rank, whereas a full-rank non-square matrix need not be
     `\Pi`-invertible.
  2. Theorem 5.19 asserts uniqueness of a `\Pi`-inverse `B` solving `(7.3.5)`.
     Uniqueness holds when `m = n`, whereas for every `\Pi`-invertible `A \in M_{m \times n}` with
     `m \ne n`, there exist infinitely many (in particular at least two distinct) solutions to both
     `(7.3.5)` and `(7.3.10)`.
  - Counterexample / disproof theorems (`CayleyHamilton.lean`):
    `Papers.arxiv_2305_19794.exists_piDet_dkStp_ne_mul_cross_dim`,
    `Papers.arxiv_2305_19794.exists_full_rank_piDet_eq_zero`,
    `Papers.arxiv_2305_19794.not_unique_piInvLeft_of_lt`,
    `Papers.arxiv_2305_19794.not_unique_piInvRight_of_gt`, and
    `Papers.arxiv_2305_19794.exists_two_piInv_one_two`.
  - Repaired theorems: `Papers.arxiv_2305_19794.piDet_dkStp`,
    `Papers.arxiv_2305_19794.rank_eq_min_of_piDet_ne_zero`, and
    `Papers.arxiv_2305_19794.existsUnique_piInv_square`.
- **Continuous-time series dimension, omitted `t` factor, and orthogonality (`DKSTP-2.tex:1881–1938`, Proposition 5.25, eqs. `(8.2)`, `(8.5)`–`(8.6)`, `arXiv:2305.19794v2`)**:
  1. Eq. `(8.2)` solves `\dot{x} = A \ttimes x` when `x_0 \in \mathbb{R}^m`, whereas for `p \ne m`
     the series `(8.2)` remains in `\mathbb{R}^p` while `A \ttimes x(t) \in \mathbb{R}^m`,
     disagreeing even in the quotient space `\Omega`.
  2. In `(8.5)`–`(8.6)`, the `i = 1` term omits the scalar factor `t` multiplying `x_1` (and
     `\Pi_A \xi`), and the decomposition assumes `\eta_0 \in \mathrm{col}(\Pi_A)^\perp` implies
     `\Pi_A \eta_0 = 0`, which can fail for non-symmetric `\Pi_A`.
  - Counterexample theorems (`DkDynamics.lean`):
    `Papers.arxiv_2305_19794.prop_8_1_dim_mismatch_erratum_witness`,
    `Papers.arxiv_2305_19794.eq_8_5_missing_t_erratum_witness`, and
    `Papers.arxiv_2305_19794.perp_col_not_ker_witness`.
  - Repaired theorems: `Papers.arxiv_2305_19794.hasDerivAt_dkExpMap`,
    `Papers.arxiv_2305_19794.dkExpSeries_eq_dkExpMap`,
    `Papers.arxiv_2305_19794.dkExpMap_split_second_order`,
    `Papers.arxiv_2305_19794.dkExpMap_closed_form_decomp`, and
    `Papers.arxiv_2305_19794.dkExpMap_closed_form_of_isUnit`.

### 4. General Linear Algebra `\gl(m \times n, \mathbb{F})`, Centers, and `\Gamma_{2 \times 4}` (§§6–7, Appendix-2)

- **Killing form second factor (`DKSTP-2.tex:2114–2229`, Proposition 6.11, `(5.10)`, Example 6.12, `arXiv:2305.19794v2`)**:
  1. Eq. `(5.10)` prints `(Y^T \Psi_{m \times n}) \otimes I_n` instead of
     `(Y^T \Psi_{m \times n}) \otimes I_m`.
  2. In Example 6.12 (`DKSTP-2.tex:2203, 2208, 2216, 2229`), the displayed matrix `\ad_A`
     has `(3, 3)` entry `-2` instead of `2` (whereas all six computed Killing form traces
     `35, 5, -11, -6, -60, 60` match `2`), and the second terms print `\Psi_{3 \times 2}` instead
     of `\Psi_{2 \times 3}`.
  - Repaired theorems (`GeneralLinearAlgebra.lean`): `Papers.arxiv_2305_19794.killingForm_eq_trace`
    (with `I_m`) and `Papers.arxiv_2305_19794.example_5_9_killingForm` (verifying all six trace
    values).
- **Square Lie algebra center (`DKSTP-2.tex:2289–2348`, Example 7.2(i), `(10.2)`, Remark 7.3(i), `arXiv:2305.19794v2`)**:
  1. Eq. `(10.2)` claims `C(\gl(n, \mathbb{F})) = \{0\}` for all `n \ge 1`, whereas scalar matrices
     `\mathbb{F} \cdot I_n` form the center (`center = span {I_n}`). The nontriviality proof
     `center_eq_bot_of_ne` holds when `m \ne n`.
  2. Remark 7.3(i) states that `C(\mathcal{L}) = \{0\}` is necessary for a Lie group to
     exist; in `\gl(1 \times 1, \mathbb{R})` the center equals `\top \ne \bot`, `\exp(I_1) = e \ne 1`,
     and `\exp` maps `\gl(1 \times 1, \mathbb{R})` onto `(\mathbb{R}_{>0}, *) \le \mathrm{GL}(1, \mathbb{R})`.
  - Counterexample / disproof theorems (`GeneralLinearAlgebra.lean`):
    `Papers.arxiv_2305_19794.center_square_eq_span_one`,
    `Papers.arxiv_2305_19794.one_mem_center_squareMatrix`,
    `Papers.arxiv_2305_19794.center_squareMatrix_ne_bot`, and
    `Papers.arxiv_2305_19794.expOneOne_nonSquare_group_witness`.
- **Row 36 of `\Gamma_{2 \times 4}` in Appendix-2(iii) (`DKSTP-2.tex:3140`, `arXiv:2305.19794v2`)**:
  In 0-indexed row `36` (`(4, 4)` entry of `\ad_A`) of the `64 \times 8` matrix `\Gamma_{2 \times 4}`,
  the `(36, 0)` and `(36, 1)` entries are printed as `0, 0` instead of `1, 1`. Verified in
  `NonSquareGLHomomorphisms.lean` (`Papers.arxiv_2305_19794.gammaMatrix_two_four_row36_erratum`).

### 5. Non-Square General Linear Group `\mathrm{GL}(m \times n, \mathbb{R})` and Subgroups (§7)

- **Sign omission in the normal equation of Remark 7.9 (`DKSTP-2.tex:2461–2473`, eq. `(9.7)`, `arXiv:2305.19794v2`)**:
  Prints `V_c(A)` instead of `-V_c(A)` on the right-hand side of the normal equation `(9.7)` for
  `A^{\circ -1}`. Witnessed by `Papers.arxiv_2305_19794.remark_9_5_sign_erratum_witness` and
  repaired in `Papers.arxiv_2305_19794.colStackEquiv_circleInv_eq_normal`
  (`GeneralLinearGroup.lean`).
- **Single-exponential image vs. identity component and `(9.14)` (`DKSTP-2.tex:2497–2552`, Propositions 7.11–7.12, `(9.10)`–`(9.11)`, Proposition 7.13(ii), `(9.14)`, `arXiv:2305.19794v2`)**:
  1. Over `\mathbb{R}`, the single-exponential image `E_0(\mathcal{M}_{m \times n})` is not closed
     under circle multiplication and is not the full connected component of `0` in `M^0_{m \times n}`
     for `m = n = 2` (or generally `2 \le m \le n`): matrices `A` with `I_m + \Pi_A = \mathrm{diag}(-1, -2, 1, \dots)`
     have positive determinant and join to `0` in `M^0_{m \times n}`, yet lie outside `E_0` and
     `\Exp`.
  2. Eq. `(9.14)` truncates `\Exp(A)` at `i = n`, which disagrees with `I + E_0(A)` even for `m = n = 1`.
  - Counterexample / disproof theorems (`GeneralLinearGroup.lean`, `NonSquareGL.lean`,
    `NonSquareGLHomomorphisms.lean`):
    `Papers.arxiv_2305_19794.prop_9_7_not_pathConnected_component_witness`,
    `Papers.arxiv_2305_19794.prop_9_8_range_circleExp_not_subgroup_witness`,
    `Papers.arxiv_2305_19794.eq_9_14_finite_sum_erratum_witness`,
    `Papers.arxiv_2305_19794.NonSquareGL.exists_notMem_range_Exp_two`, and
    `Papers.arxiv_2305_19794.exists_notMem_range_Exp_of_le`.
  - Repaired formulation: defining `CircleUnitsPos m n` (`g^0_{m \times n}`) and `NonSquareGL m n`
    (`\mathrm{GL}(m \times n, \mathbb{R})`) via `{A | 0 < \det(I_m + \Pi_A)}` matches the exact
    identity connected component (`connectedComponentIn_circleUnitsSet_zero`,
    `CircleUnitsPos.range_toCircleUnits_eq_connectedComponent`), forms a connected smooth Lie group
    whose Lie algebra is `\gl(m \times n, \mathbb{R})`, is topologically generated by `\Exp`
    (`NonSquareGL.closure_range_Exp_eq_top`), and admits two-exponential surjectivity in the square
    case (`NonSquareGL.exists_eq_Exp_mul_Exp_square`).
- **Divisor `k = \lcm(m, n)` vs. `s \mid \gcd(m, n)` in Corollary 7.17 (`DKSTP-2.tex:2692–2695`, `arXiv:2305.19794v2`)**:
  States `1 < k = \lcm(m, n)` for embedding `\gl(m/k \times n/k, \mathbb{R})` via `I_k \otimes B`;
  whenever `m \ne n`, `\lcm(m, n)` fails to divide both `m` and `n`. Counterexample and repair in
  `NonSquareLieSubgroups.lean`: `Papers.arxiv_2305_19794.not_lcm_dvd_both_of_ne`,
  `Papers.arxiv_2305_19794.cor_9_13_lcm_erratum_witness`, `NonSquareGL.kronIdHom`,
  `NonSquareGL.kronIdHom_range_eq_immersedSubgroup`, and
  `NonSquareGL.kronIdDiffeomorphImmersedSubgroup` for `s \ne 0`, `s \mid m`, `s \mid n`.
- **Homomorphisms vs. isomorphisms and `\Exp` surjectivity in Theorem 7.18 (`DKSTP-2.tex:2699–2738`, eqs. `(9.140)`–`(9.160)`, `arXiv:2305.19794v2`)**:
  1. Equations `(9.140)` and `(9.160)` write `\simeq` between non-isomorphic objects: `\varphi` is a
     homomorphism rather than an isomorphism whenever `m \ne n`, and over `\mathbb{R}`
     `\mathrm{GL}(m \times n, \mathbb{R})` is connected while `\mathrm{GL}(m, \mathbb{R})` has two
     components (so even for `m = n = 1` they are neither homeomorphic nor group-isomorphic).
  2. Eq. `(9.150)` writes `\mathrm{GL}(m, \mathbb{R}) = \exp(\gl(m, \mathbb{R}))` and
     `\mathrm{GL}(m \times n, \mathbb{R}) = \Exp(\gl(m \times n, \mathbb{R}))`; `\exp(\gl(m, \mathbb{R}))`
     lies strictly inside `\mathrm{GL}^+(m, \mathbb{R}) < \mathrm{GL}(m, \mathbb{R})` for all `m \ge 1`,
     and `\Exp` is non-surjective whenever `2 \le m \le n`.
  - Counterexample / disproof theorems (`NonSquareGLHomomorphisms.lean`):
    `Papers.arxiv_2305_19794.NonSquareLieAlgebra.isEmpty_lieEquiv_matrix_of_ne`,
    `Papers.arxiv_2305_19794.NonSquareGL.not_injective_toGLHom_of_lt`,
    `Papers.arxiv_2305_19794.NonSquareGL.range_toGLPosHom_lt_top_of_lt`,
    `Papers.arxiv_2305_19794.glPos_lt_top`,
    `Papers.arxiv_2305_19794.reflectDiag_notMem_range_expGL`,
    `Papers.arxiv_2305_19794.glPos_one_ssubset_gl_one_witness`,
    `Papers.arxiv_2305_19794.exists_notMem_range_Exp_of_le`,
    `Papers.arxiv_2305_19794.isEmpty_homeomorph_GL`,
    `Papers.arxiv_2305_19794.isEmpty_mulEquiv_GL_one_one`, and
    `Papers.arxiv_2305_19794.isEmpty_diffeomorph_square_of_ne`.
  - Repaired theorems: `Papers.arxiv_2305_19794.NonSquareLieAlgebra.toSqRestrictLieHom`,
    `NonSquareGL.toGLHom`, `NonSquareGL.toGLPosHom`, `NonSquareGL.range_toGLHom_eq_glPos_of_le`,
    `NonSquareGL.toGLHom_injective_of_ge`, and the square-case isomorphism
    `Papers.arxiv_2305_19794.NonSquareGL.equivGLPos` onto `\mathrm{GL}^+(n, \mathbb{R})`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2305_19794
```
