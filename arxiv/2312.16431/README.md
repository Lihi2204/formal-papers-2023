# Formalization of `arXiv:2312.16431v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nobutaka Nakazono, *"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*, `arXiv:2312.16431v3`.

## Formalization Notes

This note records two localized calculation discrepancies encountered while formalizing Nobutaka Nakazono, *"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*, `arXiv:2312.16431v3` (`qPA4_A2NA1A1.tex`). Both are local, repairable discrepancies whose downstream theorem statements remain valid and are proved in full in this formalization.

---

### 1. Section 3.2, Proof of Lemma 3.3 (Eq. (3.20)): Action of $s_1$ on $g_2$

- **Source location**: `qPA4_A2NA1A1.tex`, lines 1074–1082 (equations for $s_1(g_{2l_2+2})$ inside the proof of Lemma 3.3 / Eq. (3.20)).
- **Source claim**: The proof asserts that applying $s_1$ to Eq. (2.14c) yields
  $$s_1(g_{2l_2+2}) = g_{2l_2+2}, \qquad l_2 = 0, \dots, N-1,$$
  and therefore $s_1(\mu(f_l)) = s_1(g_l) = g_l = \mu(f_l) = \mu(s_1(f_l))$ for $l = 1, \dots, 2N$.
- **Note**: The relation $s_1(g_{2l_2+2}) = g_{2l_2+2}$ holds for $l_2 = 1, \dots, N-1$, and likewise $s_1(g_{2l_1+3}) = g_{2l_1+3}$ holds for all $l_1 = 0, \dots, N-2$, as well as $s_1(g_1) = g_1$. However, at $l_2 = 0$, the transformation $s_1$ acts non-trivially on $f_2$ and $a_1$, so $s_1(g_2) \neq g_2$:
  $$s_1(g_2) = g_2 \frac{\varepsilon^2 a_1^{2N+1} - c^2 g_1}{\varepsilon^2 - a_1^{2N+1} c^2 g_1}.$$
  Because $\mu(f_2) = g_2$ and $\mu(a_1) = a_1$, $\mu(c) = \varepsilon / c$, $\mu(f_1) = g_1$, the right-hand side equals $\mu(s_1(f_2))$, preserving the lemma's conclusion $s_1 \mu = \mu s_1$.
- **Lean verification and repair** (`Papers.arxiv_2312_16431.ExtendedWeylMu`, under standard Lean axioms):
  - Refutation of literal $s_1(g_2) = g_2$ over every field $K$ and $N \ge 1$: `Papers.arxiv_2312_16431.s1_g2_ne_g2_counterexample`.
  - Sharp repaired evaluation at $l_2 = 0$ and unified identity for all $l_2 \in \{0, \dots, N-1\}$: `Papers.arxiv_2312_16431.s1Equiv_ratG_one`, `Papers.arxiv_2312_16431.s1Equiv_ratG_one_eq_mu_s1_varF`, and `Papers.arxiv_2312_16431.s1_g2l2_eq_mu_s1_f2l2`.
  - Unchanged lemma conclusion $s_1 \mu = \mu s_1$: `Papers.arxiv_2312_16431.s1Equiv_mul_muEquiv`.

---

### 2. Appendix B.3.1, Even $(1, 2h)$-Pair Reduction: Prefactor Sign and Exponents

- **Source location**: `qPA4_A2NA1A1.tex`, lines 1749–1758 (displays leading to the $(1, 2h)$-pair $q$-ODE in Appendix B.3.1).
- **Source claim**: Substituting $x_{l+2h} x_l = -p^2 \alpha^{(1)}(0)^2 \kappa(l)^2 (y_l + 1)/y_l^2$ into the $(2h-1)$-factor product
  $$y_{l+2h} y_l = p^3 \alpha^{(1)}(0)^2 \kappa(l)^2 \prod_{k=1}^{2h-1} x_{l+2h+k} x_{l+k}$$
  is printed as yielding
  $$y_{l+2h} y_l = p^{4h+3} \alpha^{(1)}(0)^{4h+2} \left(\prod_{k=0}^{2h-1} \kappa(l+k)^2\right) \prod_{k=1}^{2h-1} \frac{y_{l+k}+1}{y_{l+k}^2},$$
  with $q = p^2$ and $t_l = q^{4h+3} \alpha^{(1)}(0)^{4h+2} \prod_{k=0}^{2h-1} \kappa(l+k)^2$.
- **Note**: Expanding the $2h - 1$ factors contributes $(-1)^{2h-1} = -1$, $p^{3 + 2(2h-1)} = p^{4h+1}$, and $\alpha^{(1)}(0)^{2 + 2(2h-1)} = \alpha^{(1)}(0)^{4h}$, while $t_{l+1} = p^2 t_l = q t_l$ remains valid. Thus the exact prefactor is
  $$t_l = -p^{4h+1} \alpha^{(1)}(0)^{4h} \prod_{k=0}^{2h-1} \kappa(l+k)^2.$$
  For example, at $h = 1$, $p = 2$, $\alpha^{(1)}(0) = 1$, $\kappa \equiv 1$, the actual prefactor is $-2^5 = -32$ rather than $+2^7 = 128$ or $+4^7 = 16384$.
- **Lean verification and repair** (`Papers.arxiv_2312_16431.AppendixPairsAndLax`, under standard Lean axioms):
  - Counterexample over $\mathbb{C}$ satisfying all standing hypotheses of the $(1, 2)$-pair with every parameter and variable nonzero: `Papers.arxiv_2312_16431.evenPair_source_formula_counterexample`.
  - Sharp repaired prefactor, $(1, 2h)$-pair $q$-ODE, and time shift $t_l = (p^2)^l t_0$: `Papers.arxiv_2312_16431.evenT`, `Papers.arxiv_2312_16431.evenPair_y_eq`, and `Papers.arxiv_2312_16431.evenPair_t_shift`.

## Source & Attribution

- **Title**: *A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry*
- **Author(s)**: Nobutaka Nakazono
- **Copyright**: Copyright © 2023 Nobutaka Nakazono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.16431 (`arXiv:2312.16431v3`); arXiv nlin.SI (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules are formalized with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms. All paper-specific declarations live inside `namespace Papers.arxiv_2312_16431`.

Notes on scope and formalized repairs:

1. **Formalized calculation discrepancies**: Two literal formulas in `arXiv:2312.16431v3` were found to require repair during formalization—an intermediate step $s_1(g_2) = g_2$ in the Section 3.2 proof of Lemma 3.3 (Eq. (3.20)), and the prefactor exponent/sign in Appendix B.3.1 for the $(1, 2h)$-pair reduction. Both are explicitly refuted on genuine carriers and proved in sharp amended form; see [Formalization Notes](#formalization-notes).
2. **Remark 3.5 ($N = 1$ embedding into $\widetilde{W}(A_4^{(1)})$)**: In `RemarkA4Embedding.lean`, the abstract group embedding relations (`remark33_group_relations`), the faithful birational action of `a4S`, `a4Sigma`, `a4Iota` on the ambient root coordinates $\{{\bm u}_0, \dots, {\bm u}_4\}$ inside `RatFuncA4 K` (`a4_remark33_group_relations`), the parameter/variable dictionary (`a0Emb`, `a1Emb`, `a2Emb`, `bEmb`, `cEmb`, `qEmb`, `f1Emb`, `f2Emb`), and all induced parameter transformations and infinite-order properties (`not_isOfFinOrder_a4Emb_w0_mul_w1`, `not_isOfFinOrder_a4Emb_mu0_mul_mu1`) are proved. Because Remark 3.5 of `arXiv:2312.16431v3` cites `[JNS2016]` without listing the ambient $A_4^{(1)}$ rational formulas on ${\bm f}_1^{(i)}, {\bm f}_2^{(i)}$, `a4S`, `a4Sigma`, `a4Iota` act faithfully on the root/parameter subfield while fixing formal coordinates `a4ParamF2`, `a4ParamF3`.
3. **Appendix B conjectures (Appendix B, Table B.1)**: Appendix B.1 states explicit open conjectures for general $(n, L)$-pairs not previously proved in the literature. `AppendixPairsAndLax.lean` formalizes the $(n, L)$-, $(n, 0)$-, and $(1, L)$-pair definitions, Table B.1 order/parameter formulas and progression identities (`tableNLOrder`, `tableNLParamCount`), the Lax zero-curvature compatibility equivalence (`lax_compatibility_iff`) and $T_x$-monodromy structure (`Tx_lax_matrix_structure`), and the $(1, 2h)$ and $(1, 2h+1)$ reductions (Appendix B.3), while `AppendixDegenerations.lean` and `AppendixDegeneration2L.lean` prove the limit degenerations $(3, L) \to (2, L+1)$ and $(2, L) \to (1, L+1)$ (Appendix B.4). Section 1.1 (Background, historical context) and Section 4 (Concluding remarks) are non-theorem prose.

## Module Map

### Supporting Shared Infrastructure

- **`PaperLib.FieldTheory.RatFunc.Birational`**: General $K$-algebra automorphism infrastructure on multivariate rational function fields `FractionRing (MvPolynomial σ K)` (`RatFunc.mvX`, `RatFunc.mvRenameAlgEquiv`, `RatFunc.mvRatFuncAlgEquiv`, `RatFunc.mvSingleVarAlgEquiv`), regular-locus localization (`RatFunc.nonvanishingSubmonoid`, `RatFunc.evalAtPoint`, `RatFunc.nonvanishingToFractionRing_ne_zero_of_evalAtPoint_ne_zero`), and $\mathbb{Q}$-witnesses.

### Paper Modules (`Papers.arxiv_2312_16431.*`)

| Module | Paper Section / Labels | Main Contents |
|:--- |:--- |:--- |
| `Defs.lean` | §1–§3, App. A–B | `qPA4Step`, `qPA4Evolution`, 2D lattice system `Lattice2DPDE`, staircase reduction `Lattice1DODE`, `StaircaseParams`, field `RatFuncN K N`, `SymVar`, `varA`–`varLambda`, 3D cubes `evenCube`/`oddCube`, `(n, L)`-pair & `LaxState` definitions. |
| `LatticePDE.lean` | §2.1 (Eqs. (2.1)–(2.4)) | Symmetries `sigma2D`, `w2D`, `mu2D` preserving `Lattice2DPDE`, group relations, nonvanishing $\mathbb{C}$-solutions. |
| `LatticeCAC.lean` | App. A (Eqs. (A.2)–(A.3)) | Equivalence of `Lattice2DPDE` with alternating cubes $C^{(e)}_{l,m}$, $C^{(o)}_{l,m}$, tetrahedron identities, CAC coincidence, and $\mathbb{Q}$-witnesses. |
| `StaircaseReduction.lean` | §2.2 (Eq. (2.5), Lemmas 2.1, 2.4) | Equivalence with 1D staircase ODEs, parameter power laws, $2N$-th order $q$-ODEs `redFOdeEq`/`redGOdeEq`, induced `{σ, w, μ}` laws. |
| `StaircaseCoupling.lean` | §2.2 (Lemmas 2.2, 2.3, Eqs. (2.14)) | Algebraic coupling system `EqnsGF`, unique rational solution `solveGTuple`, rationality of $f(l), g(l)$ over `ratFuncSubfield`. |
| `WeylGeneratorsA2NA1.lean` | §3.1 (Eqs. (3.2)–(3.3)) | Birational automorphisms `sEquiv`, `w1Equiv`, `piEquiv` on `RatFuncN K N`, coordinate evaluation, and extensionality. |
| `WeylRelationsA2NA1.lean` | §3.1 (Eqs. (3.6)–(3.8)) | Derived generators `s0Equiv`, `sMod`, `w0Equiv`, `rEquiv`, cyclic $\pi$-conjugation, and $A_{2N}^{(1)}$ Coxeter relations. |
| `WeylReviewA2NA1.lean` | §3.1 (Eqs. (3.6), (3.8)) | Dihedral relation $\pi w_1 = w_1 \pi^{-1}$, infinite order of $\pi$ and $w_0 w_1$, involutions, and cross-generator relations. |
| `UniversalReduction.lean` | §2.2 (Eqs. (2.7), Lemmas 2.1–2.2) | Universal `univParams`, `ratF`, `ratG`, and `univU` in `RatFuncN K N`. |
| `UniversalWindow.lean` | §2.2 (Lemma 2.2) | Companion `univV`, specialization nonvanishing certifying `univGFRegular_varF`/`univGFRegular_ratG`, and `univ_solveGTuple_mu`. |
| `UniversalSymmetries.lean` | §2.2, §3.2 (Eqs. (2.4), (3.19)) | Birational automorphisms `muEquiv`, `sigmaEquiv`, `wEquiv` on `RatFuncN K N`, identifications $\sigma = \pi^2$, $w = w_1$, and group laws. |
| `WeylStructureA2NA1.lean` | §3.1 | Subgroups `subgroupS`, `subgroupW`, `subgroupR`, `weylGroupA2NA1`, `extWeylGroupA2NA1`, Coxeter faithfulness (`coxeterSystemS`, `coxeterSystemW`), and $(S \rtimes W_1) \rtimes R$. |
| `PainleveTranslations.lean` | §1 (Theorem 1.2), §3.1 (Remarks 3.1–3.2) | Translations `T0Equiv`, `T1Equiv`, `THatEquiv`, derivation `qPA4Evolution_T0Equiv`, $\pi$-iteration ODE `piIter_redFOdeEq`, `theorem_symmetry_A2NA1`. |
| `ExtendedWeylMu.lean` | §3.2 (Lemmas 3.3–3.4, Eqs. (3.20), (3.31)) | Counterexample `s1_g2_ne_g2_counterexample` and repair `s1_g2l2_eq_mu_s1_f2l2`, `s1Equiv_mul_muEquiv`, `mu0Equiv`/`mu1Equiv` relations, `coxeterSystemMu`, disjointness & orthogonality. |
| `RemarkA4Embedding.lean` | §3.2 (Remark 3.5, $N = 1$) | Abstract relations `remark33_group_relations`, $A_4^{(1)}$ coordinate realization (`a4S`, `a4Sigma`, `a4Iota`), parameter dictionary, and infinite-order elements. |
| `MainTheorem.lean` | §1 (Theorem 1.4, Remark 1.5), §3.2 (Remark 3.6) | Full symmetry groups `weylGroupA2NA1A1` / `extWeylGroupA2NA1A1`, semidirect/direct decomposition `((S ⋊ W₁) × Mu) ⋊ R`, `muEquiv`/`wTEquiv` non-membership in $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$, `wTEquiv`, and `theorem_main`. |
| `AppendixPairsAndLax.lean` | App. B intro, B.1–B.3 (Table B.1) | `(1, L)` equivalence, Table B.1 formulas, Lax compatibility `lax_compatibility_iff`, monodromy `Tx_lax_matrix_structure`, even/odd `(1, L)` reductions, and `evenPair_source_formula_counterexample`. |
| `AppendixDegenerations.lean` | App. B.4.1 | Limit degeneration `(3, L) -> (2, L + 1)` as $\xi \to 0^+$ (`degen3L_to_2L1`) and non-vacuity witness `degen3L_to_2L1_nonvacuous`. |
| `AppendixDegeneration2L.lean` | App. B.4.2 | Limit degeneration `(2, L) -> (1, L + 1)` as $\xi \to 0^+$ (`degen2L_to_1L1`) and non-vacuity witness `degen2L_to_1L1_nonvacuous`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2312_16431
lake exe axioms --module Papers.arxiv_2312_16431
```
