# Lean 4 Formalization of `arXiv:2310.19979`

## Formalization Notes

The following discrepancies appear in the compiled LaTeX source (`ArXiv-Cheb-Fib.tex`, `arXiv:2310.19979`):

1. **Quotient by sum of all arc generators vs. setting one arc generator to zero (`Definition 1.5`, lines 156–171, and `Definition 3.2`, lines 602–612)**:
   - *Source statement*: Definition 1.5 writes $Col^{red}(D)$ with the relation $\sum_{a_i \in Arcs(D)} a_i = 0$ (line 168), whereas lines 124–129 (Definition 1.2) define $Col_n^{red}(D) = Col_n(D)/Col_n^{trivial}(D)$ via constant colorings ($f(a_i) = f(a_j)$) and Definition 3.2 writes $ABF_n^{Red}(D)$ with the relation $\sum_{a_i \in arcs(D)} a_i = 0$ (line 605) while stating in lines 610–611 that this "is equivalent to setting one arc, say $a_s$ equal to zero".
   - *Discrepancy*: For a diagram $D$ with $m$ generators (or $r$ distinct arcs), the augmentation map sends the sum of all $m$ generators to $m$ (and the sum of the $r$ distinct arcs to $r$) rather than $1$. Even for the knot diagram $D_2 = D(W_2)$ (`wheelDiagram 2`, which has $4$ crossings, $4$ distinct arcs, and $16$ half-edge generators), quotienting `FoxColoringGroup (wheelDiagram 2).toPDCode` by the sum of all $16$ half-edge generators (`sumZeroReducedFoxColoringGroup`) surjects onto $\mathbb{Z}/16\mathbb{Z}$ (the augmentation sends the sum of the $16$ half-edge generators to $16$, and the sum of the $4$ distinct arcs to $4$), whereas quotienting by a single base arc generator yields $\mathbb{Z}/5\mathbb{Z}$. Likewise, quotienting `ABFModule (wheelDiagram 2)` by the sum of all $16$ half-edge generators (`sumZeroReducedABFModule`) surjects onto $\mathbb{Z}/16\mathbb{Z}$ (at $t = -1$, since the augmentation sends the sum to $16 \equiv 0 \pmod{16}$ and the reduced module has order $5$), whereas `ReducedABFModule (wheelDiagram 2) _` is annihilated by $3 - t - t^{-1}$ (which evaluates to $5$ at $t = -1$).
   - *Formalized counterexamples & repair*: `Papers.arxiv_2310_19979.foxColoringAugmentation_sum_all_wheelDiagram_two`, `Papers.arxiv_2310_19979.foxColoringAugmentation_sum_four_arcs_wheelDiagram_two` (`WheelDiagram.lean`), `Papers.arxiv_2310_19979.sumZeroReducedFoxColoringGroup_wheelDiagram_two_not_equiv_zmod_five` (`FibonacciFoxGroup.lean`), `Papers.arxiv_2310_19979.alexanderAugmentation_sum_all_wheelDiagram_two` (`ABFAction.lean`), and `Papers.arxiv_2310_19979.sumZeroReducedABFModule_wheelDiagram_two_not_equiv_reduced` (`ABFModule.lean`). The main structure theorems (`reducedFoxColoringGroup_wheelDiagram` and `reducedABFModule_wheelDiagram`) are formalized on the single-base-arc quotients `ReducedFoxColoringGroup` and `ReducedABFModule`.

2. **Upper index shift in the even case of `Corollary 3.11` (lines 871–879)**:
   - *Source statement*: Corollary 3.11 states
     $$\sum_{j=0}^{n-2} S_j = \begin{cases} S_k(S_k + S_{k-1}) & \text{when } n = 2k, \\ S_{k-1}(S_{k-1} + S_k) & \text{when } n = 2k + 1. \end{cases}$$
   - *Discrepancy*: When $n = 2k$, the upper summation limit is $n - 2 = 2(k - 1)$, so Proposition 3.10(4) (line 853, $\sum_{i=0}^{2m} S_i = S_m(S_m + S_{m-1})$ with $m = k - 1$) gives $S_{k-1}(S_{k-1} + S_{k-2})$, whereas $S_k(S_k + S_{k-1})$ equals $\sum_{j=0}^{2k} S_j$. (Note that Lemma 3.13(1) on line 923 uses the corrected formula $S_{k-1}(S_{k-1} + S_{k-2})$.)
   - *Formalized counterexample & repair*: `Papers.arxiv_2310_19979.sum_range_chebS_even_counterexample` (at $k = 1, z = 3$, where $\sum_{j=0}^0 S_j(3) = 1 \neq 12 = 3(3 + 1) = S_1(3)(S_1(3) + S_0(3))$) and `Papers.arxiv_2310_19979.sum_range_chebS_even` (`ChebyshevIdentities.lean`).

3. **Diagonal sign in `Proposition 3.14` (lines 953–956) and `Subsection 3.3` (lines 984–990)**:
   - *Source statement*: Proposition 3.14 displays
     $$A_n = \begin{bmatrix} -g_n(g_{n+1} - t^{-1}g_{n-1}) & t^{-1}g_n g_{n-1} \\ t g_n g_{n+1} & -g_n(g_{n+1} - t g_{n-1}) \end{bmatrix},$$
     and Subsection 3.3 accordingly writes $A'_n = A_n/(-g_n)$ with diagonal entries $g_{n+1} - t^{-1}g_{n-1}$ and $g_{n+1} - t g_{n-1}$ (lines 987–988).
   - *Discrepancy*: By Lemma 3.13 (lines 909–910) and Lemma 3.5, the diagonal entries of $A_n$ are $-g_n(g_{n+1} + t^{-1}g_{n-1})$ and $-g_n(g_{n+1} + t g_{n-1})$, and those of $A'_n$ are $g_{n+1} + t^{-1}g_{n-1}$ and $g_{n+1} + t g_{n-1}$ (which is also required for the subsequent column operation $\text{col}_1 - \text{col}_2 \to \text{col}_1$ on line 999 to yield $g_{n+1}$ in the $(1,1)$-entry and $(-t-1)g_{n+1} + t g_{n-1}$ in the $(2,1)$-entry).
   - *Formalized counterexample & repair*: `Papers.arxiv_2310_19979.abfMatrix_two_entry_counterexample`, `Papers.arxiv_2310_19979.abfMatrix_eq_chebG`, and `Papers.arxiv_2310_19979.abfReducedMatrix` (`ABFAction.lean`).

## Source & Attribution

- **Title**: *Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs*
- **Author(s)**: Anthony Christiana, Huizheng Guo, Jozef H. Przytycki
- **Copyright**: Copyright © 2023 Anthony Christiana, Huizheng Guo, Jozef H. Przytycki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.19979 (`arXiv:2310.19979`); arXiv math.GT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers every compiled definition, lemma, proposition, theorem, and corollary in Sections 1–4 of `arXiv:2310.19979` (`ArXiv-Cheb-Fib.tex`, up to `\end{document}` at line 1285), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Wheel graph Tait diagrams and Fox coloring groups (Sections 1–2)**: `D_n = D(W_n)` is modeled via the `3`-braid closure `(wheelBraidWord n).closure` (`TauCeti.BraidWord.closure`), with `length_wheelBraidWord_eq_card_edgeFinset_wheelGraph` matching the edge count `2n` of `SimpleGraph.wheelGraph n`. The reduced Fox coloring group `ReducedFoxColoringGroup (wheelDiagram n) _` (quotienting by one base arc generator `a_s = 0`) is presented via the `2 × 2` matrix `foxMatrix n` (`A_{2n}`) and reduced via `GL₂(ℤ)` Smith normal form to `ZMod (Nat.fib (n - 1) + Nat.fib (n + 1)) × ZMod (Nat.fib (n - 1) + Nat.fib (n + 1))` for odd `n` and `ZMod (5 * Nat.fib n) × ZMod (Nat.fib n)` for even `n` (`reducedFoxColoringGroup_wheelDiagram`, Theorems 1.6 and 2.6, together with concrete specializations for `n = 2, 3, 4, 5, 6, 7`).
- **Chebyshev polynomials and Alexander-Burau-Fox modules (Section 3)**: `ABFModule D` and `ReducedABFModule D base` are built on `TauCeti.OrientedPDCode.AlexanderModule` over `ℤ[T;T⁻¹]` (`LaurentPolynomial ℤ`). Using integer-indexed Chebyshev polynomials `chebS` (`S_n(z)`) and `chebC` (`T_n(z)`) at `z = 1 - T - T⁻¹`, the `2 × 2` presentation matrix `abfMatrix (T 1) (T (-1)) n` (`A_n`) is reduced over `GL₂(ℤ[T;T⁻¹])` to yield `M_n^{Red}(D(W_n)) ≃ₗ[ℤ[T;T⁻¹]] (ℤ[T;T⁻¹] ⧸ (S_{k-1} + S_k)) × (ℤ[T;T⁻¹] ⧸ (S_{k-1} + S_k))` for `n = 2k + 1` and `(ℤ[T;T⁻¹] ⧸ (S_{k-1})) × (ℤ[T;T⁻¹] ⧸ ((3 - T - T⁻¹) * S_{k-1}))` for `n = 2k` (`reducedABFModule_wheelDiagram`, Theorem 3.3).
- **Unreduced Burau representation (Section 4)**: `paperBurau n t : BraidGroup n →* GL (Fin n) R` is constructed from `TauCeti.KnotTheory.burauGL` by strand reversal, verifying the `2 × 2` and `3 × 3` generator matrices, Reidemeister II invariance, and recovery of `abfMatrix` as the `(0, 2)`-minor of `B((σ₂⁻¹ σ₁)^m) - I₃` (`submatrix_paperBurau_three_twist_sub_one`).

Three minor notational discrepancies in the source preprint are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2310.19979`) | Lean Module (`Papers.arxiv_2310_19979.*`) | Key Formalized Declarations |
|---|---|---|
| Sec. 1, Defs. 1.1–1.5 | `WheelDiagram.lean` | `wheelBraidWord`, `wheelDiagram`, `length_wheelBraidWord_eq_card_edgeFinset_wheelGraph`, `FoxColoringGroup`, `ReducedFoxColoringGroup` |
| Sec. 1 & 2, Thms. 1.6, 2.6; Remarks 2.10–2.11; Prop. 2.12 | `FibonacciFoxGroup.lean` | `reducedFoxColoringGroup_wheelDiagram`, `_odd`, `_even`, `_two`..`_seven`, `intFib_mul_lucas`, `intFib_mul_lucas_sub`, `exists_gl2_goeritzReducedMatrix_eq_foxMatrix` |
| Sec. 2, Prop. 2.1; Lemmas 2.2–2.5, 2.7 | `FoxBraidAction.lean` | `foxBraidHom`, `foxBraidHom_alternating_sum`, `foxBraidHom_diff_eq_linear_comb`, `foxP_succ`, `foxQ_succ`, `foxPx_succ_eq_chebS`, `fib_two_mul_eq_chebS`, `foxMatrix`, `foxRelationMatrix_eq_foxMatrix` |
| Sec. 2, Proof of Thm. 2.6 | `WheelBraidCrossings.lean`, `WheelArcRelations.lean`, `FoxWheelPresentation.lean` | `reducedFoxColoringGroupWheelEquivCokernel` |
| Sec. 3.1, Thm. 3.8; Prop. 3.10; Cors. 3.11–3.12; Lemma 3.15 | `ChebyshevIdentities.lean` | `chebS`, `chebC`, `linear_recurrence_eq_chebS_sum`, `chebC_mul_chebC`, `chebS_mul_chebC`, `chebS_mul_chebS_nat`, `sum_range_chebS_even`, `sum_range_chebS_odd`, `chebS_two_mul`, `chebS_pair_sl2_reduce`, `chebS_consecutive_sum_pair_sl2_reduce` |
| Sec. 3, Defs. 3.1–3.2; Lemmas 3.4–3.7, 3.13; Cor. 3.9; Props. 3.14, 3.16 | `ABFAction.lean` | `ABFModule`, `ReducedABFModule`, `abfToFoxSpecialize`, `abfP_succ`, `abfQ_succ`, `abfPa_eq_chebS`, `abfPc_eq_chebS`, `abfPa_two_mul`, `abfMatrix`, `abfMatrix_eq_chebG`, `abfReducedMatrix`, `det_abfReducedMatrix_odd`, `det_abfReducedMatrix_even` |
| Sec. 3, Proof of Thm. 3.3 | `ABFTauRecurrence.lean`, `ABFPresentation.lean`, `ABFModule.lean` | `tauAbfMatrix_eq_abfMatrix`, `reducedAbfWheelEquivCokernel`, `exists_gl2_abfMatrix_odd`, `exists_gl2_abfMatrix_even`, `reducedABFModule_wheelDiagram` |
| Sec. 4, Lines 1113–1153 | `BurauRelation.lean` | `paperBurau`, `coe_paperBurau_two_sigma`, `coe_paperBurau_three_sigma_zero`, `coe_paperBurau_three_sigma_one`, `coe_paperBurau_three_sigma_one_inv`, `paperBurau_three_twist_mulVec`, `submatrix_paperBurau_three_twist_sub_one` |
