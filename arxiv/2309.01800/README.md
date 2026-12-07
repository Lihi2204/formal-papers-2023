# Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes (`arXiv:2309.01800v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicolas Resch, Chen Yuan, and Yihan Zhang,
*Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes*
(`arXiv:2309.01800v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer strictly to the compiled source of `arXiv:2309.01800v1`
(the source archive). Formal Lean 4 counterexamples on concrete
codes and distributions are verified in `Papers/arxiv_2309_01800/Errata.lean`.

### 1. Radius Parameter Inversion in Theorem 11 (`list-dec-function-props.tex:308-313`)

- **Source statement**: Assumes `rad_H(C) ≤ p` and states
  `E[(c₁,…,c_L) ∈ C^L]{ rad̄_ω(φ(c₁),…,φ(c_L)) } ≤ f(P_{q,p}, U_L)`.
- **Note**: In the proof (`list-dec-function-props.tex:316-323`), choosing
  a Chebyshev center `y` (normalized to `0^n`) and letting `p_i = max_x P_i(x)`
  yields `p' = (1/n) ∑_i p_i ≥ 1 - p` rather than `p' ≥ p`. Since
  `t ↦ f(P_{q,t}, U_L)` is monotonically decreasing on `[1/q, 1]`, when `p > 1/2`
  one can have `p' < p` and hence `f(P_{q,p'}, U_L) > f(P_{q,p}, U_L)`.
- **Counterexample (`Errata.lean`: `erratum_thm_concave`)**: For `q = 4`, `L = 3`,
  `n = 3`, `ω = U_3`, `p = 2/3 ∈ (1/4, 3/4)`, and the 3-word repetition code
  `C = {000, 111, 222} ⊆ [4]^3`, the center `(0, 1, 2)` gives `radCodeH C ≤ 2/3`,
  whereas the expected `avgRad (uniformDist 3)` equals `10/27 > 208/729 = fLD (Pqp 4 (2/3)) (uniformDist 3)`.
- **Amended statement (`ListDecConcavity.lean`: `expect_avgRad_le_fLD_Pqp`)**:
  Under `radCodeH C ≤ p` and `p ≤ 1 - 1 / q`, the upper bound is
  `fLD (Pqp q (1 - p)) (uniformDist L)`, which matches the usage in
  `list-dec-end.tex` (where `rad_H(C_3) ≤ 1 - 1/q - δ` gives `1 - p = 1/q + δ`).

### 2. Concavity Interval of `f_ℓ(P_{q,ℓ,p}, U_L)` in Proposition 21 (`list-rec-function-property.tex:130`)

- **Source statement**: For `q > ℓ ≥ 2` and `L > ℓ`, states that
  `p ↦ f_ℓ(P_{q,ℓ,p}, U_L)` is concave for `p ∈ [0, 1]`.
- **Note**: For `p < ℓ/q`, the weight `p / ℓ` on the top `ℓ` coordinates
  of `P_{q,ℓ,p}` is smaller than `(1 - p) / (q - ℓ)` on the remaining coordinates,
  and concavity can fail near `0`.
- **Counterexample (`Errata.lean`: `erratum_prop_lrschur_convex_concave`, `erratum_prop_lrschur_convex_jensen`)**:
  For `q = 3`, `ℓ = 2`, and `L = 3`, `fLR 2 (Pqlp 3 2 p) (uniformDist 3) = p^2 * (1 - p) / 2`,
  which violates Jensen's inequality on `[0, 1]` at `p₀ = 0`, `p₁ = 1/3` (midpoint
  `1/6` gives `5/432 < 1/54`).
- **Resolution in formalization**: The `[0, 1]` concavity assertion is omitted.
  Only the `Pqlp` extremal inequality (`fLR_le_fLR_Pqlp`), antitonicity on
  `[ℓ / q, 1]` (`fLR_Pqlp_antitoneOn`), and strict drop below `p_*(q, ℓ, L)`
  (`fLR_Pqlp_lt_pStarLR`) from `ListRecConcavity.lean`/`ListRecProps.lean` are
  needed for the main bound.

### 3. Code-Level Bound in Theorem 22 (`list-rec-function-property.tex:135-140`)

- **Source statement**: Assumes `rad_ℓ(C) ≤ p` and states
  `E[(c₁,…,c_L) ∈ C^L]{ rad̄_{ω,ℓ}(φ_ℓ(c₁),…,φ_ℓ(c_L)) } ≤ f_ℓ(P_{q,ℓ,p}, U_L)`.
- **Note**: As in item 1, `rad_ℓ(C) ≤ p` gives `(1/n) ∑_i p_i ≥ 1 - p`
  rather than `≥ p`, and the proof invokes the `[0, 1]` concavity claim from
  Proposition 21.
- **Counterexample (`Errata.lean`: `erratum_thm_lrconcave`)**: For `q = 5`, `ℓ = 2`,
  `L = 3`, `n = 7`, `ω = U_3`, `p = 4/7 ∈ (2/5, 3/5)`, and the 5-word code
  `errataCode2 ⊆ [5]^7`, the constant center `({0, 1})^7` witnesses
  `radCodeLR errataCode2 2 ≤ 4/7`, whereas the expected `avgRadLR (uniformDist 3)`
  equals `128/875 > 50/343 = fLR 2 (Pqlp 5 2 (4/7)) (uniformDist 3)`.
- **Resolution in formalization (`ListRecProps.lean`: `expect_avgRadLR_le_gap_of_radCodeLR`)**:
  Replaced in `list_recoverable_card_bound` by a direct coordinate Markov bound:
  whenever `radCodeLR C ℓ ≤ 1 - ℓ / q - δ` with `0 < δ ≤ 1 - ℓ / q`, at least
  a `δ / 2` fraction of coordinates have top-`ℓ` mass `≥ ℓ / q + δ / 2`, yielding
  a strictly positive gap below `pStarLR q ℓ L` without concavity.

### 4. Missing `L > ℓ` Hypothesis in Theorem 26 (`list-dec-constr.tex:33-49`) and Theorem 2 (`intro.tex:46-48`)

- **Source statements**: Theorem 26 assumes
  `q ≥ 3`, `ℓ ≥ 1`, `L ≥ 2` (omitting `ℓ < L` and `ℓ < q`, although the proof at
  `list-dec-constr.tex:151` explicitly assumes `L > ℓ`), and Theorem 2
  assumes `q ≥ 3` and `ℓ < q` (omitting `L > ℓ`, which is present in
  Theorem 1 at `intro.tex:41` and Theorem 25 at
  `list-rec-end.tex:4`).
- **Note**: Whenever `L ≤ ℓ ≤ q`, every `L`-tuple of words lies in a
  single list-recovery ball of radius `0`, so `plurL ℓ u = L` for all
  `u : Fin L → Fin q`, forcing `c_{q,ℓ,L} = 0`, `p_*(q, ℓ, L) = 0`, and `|C| < L`
  for every `(p, ℓ, L)`-list-recoverable code over `[q]`.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_constrConst_zero_of_le`: at `q = 3, ℓ = 2, L = 2`, both
    `constrConst 3 2 2 = 0` and `pStarLR 3 2 2 = 0`.
  - `erratum_listRecoverable_card_lt_of_le`: for all `L ≤ ℓ ≤ q`, any
    `(p, ℓ, L)`-list-recoverable code satisfies `C.card < L`.
  - `erratum_informal_lb_false_at_L_le_ell`: at `q = 3, ℓ = 2, L = 2`, no
    constant `c_lb > 0` admits `(pStarLR 3 2 2 + ε, 2, 2)`-list-recoverable
    codes of size at least `c_lb / ε` even for `ε ∈ (0, 1)`.
- **Amended statements (`CodeConstruction.lean`: `exists_listRecoverable_simplexCode`, `exists_code_listRecoverable_inv_eps`)**:
  Both theorems explicitly assume `1 ≤ ℓ`, `ℓ < q`, and `ℓ < L`.

## Source & Attribution

- **Title**: *Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes*
- **Author(s)**: Nicolas Resch, Chen Yuan, Yihan Zhang
- **Copyright**: Copyright © 2023 Nicolas Resch, Chen Yuan, Yihan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.01800 (`arXiv:2309.01800v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Compiled source scope**: `main.tex` (up to `\end{document}`
  at line 100, together with its `\input` sections: `intro.tex`, `prelims.tex`,
  `list-dec-radius.tex`, `list-dec-function-props.tex`, `list-dec-abundance.tex`,
  `list-dec-end.tex`, `list-rec-radius.tex`, `list-rec-function-property.tex`,
  `list-rec.tex`, `list-rec-end.tex`, `list-dec-constr.tex`, and Appendix A).
  Material after `\end{document}` and uncompiled orphan `.tex` files are excluded.
- **Axioms**: Every theorem in this development relies exclusively on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Parameter regime for upper bounds**: `list_decodable_card_bound` and
  `list_recoverable_card_bound` prove `|C| ≤ C₀ / ε` for `0 < ε ≤ 1`, matching the
  list-decoding/list-recovery parameter range `p ∈ [0, 1]` and the asymptotic `O(1/ε)`
  statements in `intro.tex`, `list-dec-end.tex`, and `list-rec-end.tex`.
- **Source statement repairs (see `## Formalization Notes` and `Errata.lean`)**:
  1. Theorem 11 (`expect_avgRad_le_fLD_Pqp`) uses `Pqp q (1 - p)` under
     `p ≤ 1 - 1 / q` rather than `Pqp q p`.
  2. The `[0, 1]` concavity assertion in Proposition 21 and
     Theorem 22 fail for `ℓ ≥ 2` and are omitted; `list_recoverable_card_bound`
     uses the direct coordinate Markov gap bound `expect_avgRadLR_le_gap_of_radCodeLR`.
  3. Theorem 26 (`exists_listRecoverable_simplexCode`) and
     Theorem 2 (`exists_code_listRecoverable_inv_eps`) explicitly include the
     required hypotheses `ℓ < q` and `ℓ < L`.

## Module Overview

All declarations live in `namespace Papers.arxiv_2309_01800`, built on canonical shared
types from `Mathlib` and `PaperLib` (`hammingDist`, `TauCeti.hammingBall`,
`Optimization.piStdSimplex`, `LinearProgramming.IsPrimalFeasible`,
`Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn`, `TauCeti.IsConvexPolyhedron`,
`TauCeti.IsSchurConvexOn`, and `Finset.IsHypergraphRamsey`).

| Source section | Lean module | Main results |
|:--- |:--- |:--- |
| §2 (`prelims.tex`) | `Defs.lean` | `IsListDecodable`, `IsListRecoverable`, `radH`, `radCodeH`, `radLR`, `radCodeLR`, `pStarLD`, `pStarLR`, `Pqp`, `Pqlp`, `fLD`, `fLR`, `tupleType` |
| §2, §3.1, §4.1, §5 | `SimplexDefs.lean` | `phi`, `phiVec`, `radRelaxed`, `avgRad`, `rhoLD`, `phiLR`, `radLRRelaxed`, `avgRadLR`, `avgOut`, `rhoLR` |
| Appendix A (`main.tex`) | `LinearProgramming.lean` | `IsBasicFeasibleSol`, `exists_basic_feasible_sol`, `exists_optimal_basic_feasible_sol` |
| §3.1 (`list-dec-radius.tex`) | `ListDecRadius.lean` | `radH_le_radRelaxed_add`, `avgRad_eq_sum_sub_maxOmega`, `radRelaxed_eq_sSup_avgRad`, `exists_finset_omega_radRelaxed` |
| §3.2 (`list-dec-function-props.tex`) | `ListDecProps.lean`, `ListDecSchur.lean`, `ListDecConcavity.lean` | `fLD_le_fLD_uniformDist`, `fLD_eq_fLD_uniformDist_iff`, `fLD_le_fLD_Pqp`, `fLD_Pqp_concaveOn`, `fLD_Pqp_antitoneOn`, `expect_avgRad_le_fLD_Pqp` |
| §3.3 (`list-dec-abundance.tex`) | `ListDecAbundance.lean` | `projCode`, `radCodeH_projection_subcode`, `exists_randomLike_or_biased_subcode` |
| §3.4 (`list-dec-end.tex`) | `ListDecMain.lean` | `exists_suffix_subcode_radRelaxed`, `exists_ramsey_radCodeH_bound`, `list_decodable_card_bound` |
| §4.1 (`list-rec-radius.tex`) | `ListRecRadius.lean` | `radLR_le_radLRRelaxed_add`, `avgRadLR_eq_sum_sub_maxOmegaLR`, `radLRRelaxed_eq_sSup_avgRadLR`, `exists_finset_omega_radLRRelaxed` |
| §4.2 (`list-rec-function-property.tex`) | `ListRecConcavity.lean`, `ListRecProps.lean` | `fLR_le_fLR_uniformDist`, `fLR_eq_fLR_uniformDist_iff`, `fLR_le_fLR_Pqlp`, `fLR_Pqlp_antitoneOn`, `fLR_Pqlp_lt_pStarLR`, `expect_avgRadLR_le_gap_of_radCodeLR` |
| §4.3 (`list-rec.tex`) | `ListRecAbundance.lean` | `radCodeLR_projection_subcode`, `exists_randomLike_or_biased_subcode_lr` |
| §4.4, §1.1 (`list-rec-end.tex`, `intro.tex`) | `ListRecMain.lean` | `exists_suffix_subcode_radLRRelaxed`, `exists_ramsey_radCodeLR_bound`, `list_recoverable_card_bound` |
| §5, §1.1 (`list-dec-constr.tex`, `intro.tex`) | `CodeConstruction.lean` | `balancedCols`, `simplexCode`, `constrConst_pos`, `multinomial_ratio_asymp`, `exists_listRecoverable_simplexCode`, `exists_code_listRecoverable_inv_eps` |
| Statement counterexamples | `Errata.lean` | `erratum_thm_concave`, `erratum_prop_lrschur_convex_concave`, `erratum_thm_lrconcave`, `erratum_listRecoverable_card_lt_of_le`, `erratum_informal_lb_false_at_L_le_ell` |
