# Reflection Representations of Coxeter Groups and Homology of Coxeter Graphs (`arXiv:2306.12846`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Hongsheng Hu, *Reflection Representations of Coxeter Groups and Homology of Coxeter Graphs* (`arXiv:2306.12846`, dated November 23, 2023; published December 7, 2023 in *Algebras and Representation Theory*).

## Source & Attribution

- **Title**: *Reflection Representations of Coxeter Groups and Homology of Coxeter Graphs*
- **Author(s)**: Hongsheng Hu
- **Copyright**: Copyright © 2023 Hongsheng Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.12846v2 (`arXiv:2306.12846v2`, staged source `refl-rep.tex` dated November 23, 2023); DOI: https://doi.org/10.1007/s10468-023-10242-w; Algebras and Representation Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, counterexamples, and repaired statements across Sections 1–6 of the paper are formalized inside `namespace Papers.arxiv_2306_12846` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) without finite-dimensionality assumptions where the paper proves results on arbitrary complex vector spaces. Matrix-level and finite-rank duality/finiteness results assume finite rank (`[Finite B]` / `[Fintype B]`) matching the paper's statements.

Two statements in the compiled paper require sharpening (`Remark 4.16(2)` and `Example 6.10`); both are documented with explicit Lean counterexamples on canonical Coxeter systems and proved repaired versions in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Paper Section | Lean Module | Contents |
|---|---|---|
| §1 (Reflections, GGRs, R-reps, `stdGeomRep`) | [`Defs.lean`](Papers/arxiv_2306_12846/Defs.lean) | `IsReflectionFor`, `IsReflectionAt`, `IsReflection`, `IsReflectionRep`, `IsGeneralizedGeometricRep`, `IsRRep`, `stdGeomRep`, `stdGeomForm` |
| §2.1 (Dihedral `m < ∞`) | [`DihedralFinite.lean`](Papers/arxiv_2306_12846/DihedralFinite.lean) | `rhoK`, finite-order 2D dihedral classification (Lemmas 2.1–2.6), invariant bilinear & sesquilinear forms |
| §2.2 (Dihedral `m = ∞`: models) | [`DihedralInfinite.lean`](Papers/arxiv_2306_12846/DihedralInfinite.lean) | `varrhoRT`, `varrhoTR`, `varrhoZ`, infinite dihedral equivalence classification (Lemma 2.7) |
| §2.2 (Dihedral `m = ∞`: structure) | [`DihedralInfiniteStructure.lean`](Papers/arxiv_2306_12846/DihedralInfiniteStructure.lean) | Subrepresentations, invariants, and indecomposability on `varrhoRT`, `varrhoTR`, `varrhoZ` (Lemmas 2.7–2.8) |
| §2.2 (Dihedral `m = ∞`: full classification & forms) | [`DihedralInfiniteClassification.lean`](Papers/arxiv_2306_12846/DihedralInfiniteClassification.lean) | Exhaustive classification & invariant forms of `DihedralGroup 0` (Lemmas 2.7–2.10, Remarks 2.9, 2.11) |
| §3.1–§3.2 (`m_{rt} < ∞` GGRs & cocycles) | [`FiniteGGR.lean`](Papers/arxiv_2306_12846/FiniteGGR.lean) | `FiniteGGRAngle`, `FiniteGGRCoeff`, `assocCoxeterMatrix`, `assocGraph`, `ggrRep` (Lemma 3.5), `assocOneCocycle`, `assocChar`, Example 3.7 |
| §3.3 (`m_{rt} < ∞` classification & `End_W`) | [`FiniteClassification.lean`](Papers/arxiv_2306_12846/FiniteClassification.lean) | `GGRIsoClass`, invariance of `(ang, assocChar)` (Lemmas 3.8–3.11), Theorem 3.13 (`ggrClassificationEquiv`), Examples 3.15–3.16 (`Ã_n`), Cor. 3.17 |
| §3.3 (Remark 3.14 over `ℝ`) | [`FiniteClassificationReal.lean`](Papers/arxiv_2306_12846/FiniteClassificationReal.lean) | Real GGRs (`RealGGRCoeff`), real homology classification over `ℝˣ`, sign cocycles |
| §4.1 (Component decomposition & connected reducibility) | [`FiniteDecomposition.lean`](Papers/arxiv_2306_12846/FiniteDecomposition.lean) | Lemma 4.2 (`assocCoxeterMatrixGroupMulEquiv`, `compSubrepresentation`, `compDirectSumEquiv`, `compSubrepParabolicHomEquiv`), Prop. 4.3, Remark 4.4 |
| §4.1 (Matrix criterion & semisimplicity) | [`FiniteReducibility.lean`](Papers/arxiv_2306_12846/FiniteReducibility.lean) | `ggrMatrix`, Eq. `(4.1)`, Theorem 4.5 (`det A ≠ 0`), Example 4.6 (`Ã_n`), Cor. 4.7, Prop. 4.1 (Bourbaki) |
| §4.2 (R-representations & quotients) | [`FiniteRReps.lean`](Papers/arxiv_2306_12846/FiniteRReps.lean) | Theorem 4.10(1)–(3) (`SemisimpleRRepIsoClass`), Remark 4.11, Cor. 4.12, Example 4.13 (`Ã₂ × Ã₂`) |
| §4.3 (Invariant forms & finiteness) | [`BilinearForms.lean`](Papers/arxiv_2306_12846/BilinearForms.lean) | Theorem 4.14(1)–(2), Cor. 4.15, Remark 4.16(1)–(2) (incl. `Ã₂ ⊔ A₁` counterexample & repaired finiteness) |
| §4.3 (Descent to R-representations) | [`BilinearFormsDescent.lean`](Papers/arxiv_2306_12846/BilinearFormsDescent.lean) | Eq. `(4.7)`, Prop. 4.17(1)–(2) |
| §4.4 (Dual representations) | [`DualReps.lean`](Papers/arxiv_2306_12846/DualReps.lean) | Eqs. `(4.8)`–`(4.10)`, Lemma 4.18, `dualSubrep`, Theorem 4.19(1)–(3) |
| §5.1 (General GGRs, `m_{rt} = ∞` allowed) | [`GeneralGGR.lean`](Papers/arxiv_2306_12846/GeneralGGR.lean) | `GenDihedralParam`, `GenGGRShape`, `GenGGRCoeff`, `genGGRRep`, Lemma 5.1 |
| §5.1–§5.2 (General classification, R-reps & matrix `A`) | [`GeneralClassification.lean`](Papers/arxiv_2306_12846/GeneralClassification.lean) | Theorem 5.2 (`genGgrClassificationEquiv`), `End_W(V)`, Theorem 5.3 (`existsUnique_genGgr_surj_of_isRRep`), `genGGRMatrix` |
| §5.3 (Directed preorder & Example 5.5) | [`InfiniteReducibility.lean`](Papers/arxiv_2306_12846/InfiniteReducibility.lean) | `genArrow`, `genLE`, `genEquiv`, Cor. 5.4, Example 5.5 |
| §5.4 (Invariant forms with `m_{rt} = ∞` & general Bourbaki) | [`InfiniteBilinearForms.lean`](Papers/arxiv_2306_12846/InfiniteBilinearForms.lean) | §5.4 3-vertex counterexample, positive invariant bilinear form theorem without `infRT`/`infTR`, general Prop. 4.1 (Bourbaki) |
| §6.1 (Reflection factorization) | [`ReflectionFactorization.lean`](Papers/arxiv_2306_12846/ReflectionFactorization.lean) | Lemma 6.1, Lemma 6.2, Lemma 6.3, Theorem 6.4, Remark 6.5 (spanning sets, equivalence closure, quotient Coxeter system & factorization) |
| §6.2 (Partitions & classification of reflection representations) | [`ReflectionClassification.lean`](Papers/arxiv_2306_12846/ReflectionClassification.lean) | Admissible partitions `IsAdmissiblePartition` (Def. 6.6), Theorem 6.7, Examples 6.8–6.10 (`A_n`, `Ã_n`, incl. `Ã_3` counterexample & repaired classification) |
| Supporting homology library | [`PaperLib/Combinatorics/SimpleGraph/IntegralHomology.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/IntegralHomology.lean) | Spanning-forest fundamental cycle basis (`spanningForestBasis`, Lemma 2.12), `OneCocycle`, `toHomologyChar` |

## Formalization Notes

Compiled TeX source: `refl-rep.tex` (`arXiv:2306.12846`, published in *Algebras and Representation Theory*, DOI `10.1007/s10468-023-10242-w`).

---

### 1. Remark 4.16(2) — Finiteness of Generalized Geometric Representations Admitting Nonzero Invariant Bilinear Forms

* **Source location**: `refl-rep.tex` (`arXiv:2306.12846`), Remark 4.16(2) (lines 1379–1384).
* **Statement in source**: The remark states without connectedness or componentwise nonvanishing hypotheses that, for a finite-rank Coxeter system with finite Coxeter matrix entries, there are only finitely many generalized geometric representations of $W$ admitting a nonzero $W$-invariant bilinear form (arguing that the form restricts to each connected component $\widetilde{G}_i$ of $\widetilde{G}$ and forces $\chi_i$ on each component to take values in $\{\pm 1\}$).
* **Discrepancy**: If $\widetilde{G}$ is disconnected and a $W$-invariant bilinear form $\Phi$ vanishes identically on one or more connected components while remaining nonzero on another component, the homology character on the vanishing components is unconstrained and may vary continuously over $\mathbb{C}^\times$.
* **Lean counterexample**: `infinite_ggrIsoClass_admitting_nonzero_isInvariantForm` in [BilinearForms.lean](Papers/arxiv_2306_12846/BilinearForms.lean) constructs the `Fin 4` Coxeter matrix `remark415CounterexampleCoxeterMatrix` of type $\widetilde{A}_2 \sqcup A_1$ and the $\mathbb{C}^\times$-indexed family `remark415CounterexampleCoeff x`, showing that all resulting generalized geometric representations are pairwise non-isomorphic (`ggrRepIsoClass`) while every member admits the nonzero symmetric $W$-invariant bilinear form $\Phi_0(u, v) = u_3 v_3$.
* **Repaired statements**: Proved in [BilinearForms.lean](Papers/arxiv_2306_12846/BilinearForms.lean):
  1. `finite_ggrIsoClass_connected_admitting_nonzero_isInvariantForm`: finiteness holds when $\widetilde{G}$ (`c.assocGraph`) is connected.
  2. `finite_ggrIsoClass_all_components_nonzero_isInvariantForm`: finiteness holds when the $W$-invariant bilinear form restricts non-trivially to every connected component `compSubrepresentation cs c i`.

---

### 2. Example 6.10 — Non-trivial, Non-discrete Admissible Partitions of Type $\widetilde{A}_3$

* **Source location**: `refl-rep.tex` (`arXiv:2306.12846`), Example 6.10 (lines 1955–1963).
* **Statement in source**: For affine type $\widetilde{A}_n$ ($n \ge 2$) with generators $S = \{s_0, \dots, s_n\}$, the example gives the admissible partition $S = \{s_0\} \sqcup \{s_1, s_2\}$ for $n = 2$, states that every admissible partition is trivial or discrete for $n \ge 4$, and asserts for $n = 3$ that $S = \{s_0, s_2\} \sqcup \{s_1, s_3\}$ is the *only* non-trivial, non-discrete admissible partition.
* **Discrepancy**: For $n = 3$, splitting only one opposite pair of the $4$-cycle while leaving the remaining two vertices as singletons yields two additional non-trivial, non-discrete admissible partitions of $\widetilde{A}_3$: $\{\{s_0, s_2\}, \{s_1\}, \{s_3\}\}$ and $\{\{s_1, s_3\}, \{s_0\}, \{s_2\}\}$ (for any distinct parts, the Coxeter matrix entries between them are constant, either all $2$ or all $3$).
* **Lean counterexample**: `affineA3HalfPartitionEven_counterexample` and `not_forall_admissiblePartition_affineA3_eq_special` in [ReflectionClassification.lean](Papers/arxiv_2306_12846/ReflectionClassification.lean) exhibit `affineA3HalfPartitionEven` ($\{\{s_0, s_2\}, \{s_1\}, \{s_3\}\}$) on `affineACoxeterMatrix 3`, proving it is admissible, non-trivial, non-discrete, and distinct from `affineA3SpecialPartition` ($\{\{s_0, s_2\}, \{s_1, s_3\}\}$).
* **Repaired statements**: Proved in [ReflectionClassification.lean](Papers/arxiv_2306_12846/ReflectionClassification.lean):
  1. `isAdmissiblePartition_affineA3_nontrivial_nondiscrete_iff`: the non-trivial, non-discrete admissible partitions of $\widetilde{A}_3$ are precisely `affineA3SpecialPartition`, `affineA3HalfPartitionEven`, and `affineA3HalfPartitionOdd`.
  2. `isAdmissiblePartition_affineA3_no_singleton_iff`: `affineA3SpecialPartition` is the unique non-trivial admissible partition of $\widetilde{A}_3$ having no singleton parts.
  3. `isAdmissiblePartition_affineA2SpecialPartition` confirms the source's $n = 2$ non-trivial, non-discrete admissible partition $\{s_0\} \sqcup \{s_1, s_2\}$, and `isAdmissiblePartition_affineA_iff_trivial_or_discrete` proves that for $n \ge 4$, every admissible partition of $\widetilde{A}_n$ is trivial or discrete.
