# A Complex Analogue of the Goodman-Pollack-Wenger Theorem (`arXiv:2303.16467v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel McGinnis, *A complex analogue of the Goodman-Pollack-Wenger theorem* (`arXiv:2303.16467v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Daniel McGinnis, *A complex analogue of the Goodman-Pollack-Wenger theorem* (`arXiv:2303.16467v2`, `main.tex`).

### 1. Compactness Hypothesis in Theorem 3.4 (`arXiv:2303.16467v2`, `main.tex:196-199`)

- **Compiled source statement**: Theorem 3.4 (`main.tex`, lines 196–199 of `arXiv:2303.16467v2`) states that a finite family $\mathcal{F}$ of convex sets in $\mathbb{C}^d$ has a complex $(d - 1)$-transversal if and only if $\mathcal{F}$ is dependency-consistent with a set $P \subset \mathbb{C}^{d-1}$.
- **Formalization note**: The proof in `main.tex` (lines 212–234) relies on picking the unique nearest point $p_{\mathbf{x}, F} \mathbf{x}$ to $\mathbf{0}$ in the orthogonal projection $F_{\mathbf{x}}$ of each $F \in \mathcal{F}$ onto the complex line $P_{\mathbf{x}}$, together with continuous dependence of $p_{\mathbf{x}, F}$ on $\mathbf{x}$. For general non-compact (even bounded) convex sets, $F_{\mathbf{x}}$ need not be closed, so a closest point in $F_{\mathbf{x}}$ may fail to exist; more fundamentally, the theorem itself does not hold as stated without compactness, in contrast with the real Goodman–Pollack–Wenger theorem (Theorem 2.1), which reduces to compact polytopes by considering finitely many subfamily pairs. In addition, the formalization makes explicit two standing conventions of `main.tex`:
  1. `1 ≤ d`, guarding against natural-number subtraction underflow in `d - 1` (a `(-1)`-transversal in $\mathbb{C}^0$ is undefined, matching `goodman_pollack_wenger` in Theorem 2.1 and the Borsuk–Ulam real-dimension count in `borsuk_ulam_complex_sphere`);
  2. `∀ F ∈ 𝓕, F.Nonempty`, excluding empty member sets (the singleton family `{∅}` is compact, $\mathbb{R}$-convex, and vacuously dependency-consistent with $\{0\} \subseteq \mathbb{C}^{d-1}$ because no subfamily of cardinality $\le 1$ supports a nontrivial affine dependence, yet admits no transversal; Remark 3.2's `(2k + 3)`-reduction likewise requires nonemptiness).
  Accordingly, `Papers.arxiv_2303_16467.exists_isDependencyConsistent_imp_hasTransversal`, `Papers.arxiv_2303_16467.complex_goodman_pollack_wenger`, and `Papers.arxiv_2303_16467.complex_goodman_pollack_wenger_bounded` assume `1 ≤ d`, `∀ F ∈ 𝓕, F.Nonempty`, `∀ F ∈ 𝓕, Convex ℝ F`, and `∀ F ∈ 𝓕, IsCompact F` (whereas the forward direction `hasTransversal_imp_exists_isDependencyConsistent` requires none of these hypotheses).
- **Lean counterexamples without compactness (`Papers/arxiv_2303_16467/Errata.lean` and `Papers/arxiv_2303_16467/ErrataDimTwo.lean`)**:
  1. **Dimension $d = 1$ ($0$-transversals in $\mathbb{C}^1$)**: In `EuclideanSpace ℂ (Fin 1)` ($d = 1$, $d - 1 = 0$), consider the three nonempty, bounded, $\mathbb{R}$-convex sets:
     - $B_1 := \mathrm{conv}_{\mathbb{R}}\bigl(B(i, 1) \cup (0, 1)\bigr)$ (`errataSet₁`),
     - $B_2 := \mathrm{conv}_{\mathbb{R}}\bigl(B(i, 1) \cup (-1, 0)\bigr)$ (`errataSet₂`),
     - $B_3 := (-1, 1) \subset \mathbb{R} \subset \mathbb{C}$ (`errataSet₃`).
     Every pair intersects ($B_1 \cap B_2 \supset B(i, 1)$, $B_1 \cap B_3 \supset (0, 1)$, $B_2 \cap B_3 \supset (-1, 0)$), and for any nonzero complex scalars $a_1, a_2$ there exist $z_1 \in B_1$ and $z_2 \in B_2$ satisfying $a_1 z_1 + a_2 z_2 = 0$, so `errataFamily := {errataSet₁, errataSet₂, errataSet₃}` satisfies `IsDependencyConsistent errataFamily {(0 : EuclideanSpace ℂ (Fin 0))}` (`errataFamily_isDependencyConsistent`). However, `errataSet₁ ∩ errataSet₂ ∩ errataSet₃ = ∅` (`not_mem_errataSet_inter`), so `errataFamily` admits no complex $0$-transversal (`errataFamily_not_hasTransversal`), packaged as `Papers.arxiv_2303_16467.counterexample_thm_main_without_compactness`.
  2. **Dimension $d = 2$ ($1$-transversals in $\mathbb{C}^2$ with nontrivial target $P \subseteq \mathbb{C}^1$)**: Embedding $B_1, B_2, B_3$ into $\mathbb{C} \times \{0\} \subseteq \mathbb{C}^2$ via `errataLiftFirst` and adjoining the compact ball $\overline{B}((0, 1), 1/4)$ (`errataDimTwoBall`) yields a four-set family `errataDimTwoFamily` of nonempty, bounded, $\mathbb{R}$-convex sets in `EuclideanSpace ℂ (Fin 2)` that satisfies `IsDependencyConsistent errataDimTwoFamily errataDimTwoTarget` with `errataDimTwoTarget = {0, (1)} ⊆ ℂ^1` (`errataDimTwoFamily_isDependencyConsistent`) yet admits no complex $1$-transversal (`errataDimTwoFamily_not_hasTransversal`), packaged as `Papers.arxiv_2303_16467.counterexample_thm_main_without_compactness_dim_two` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A complex analogue of the Goodman-Pollack-Wenger theorem*
- **Author(s)**: Daniel McGinnis
- **Copyright**: Copyright © 2023 Daniel McGinnis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.16467 (`arXiv:2303.16467`, formalized version `arXiv:2303.16467v2`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2303_16467` and its supporting prerequisites in `PaperLib.Geometry.Convex.HyperplaneTransversal`, `PaperLib.Geometry.Convex.GoodmanPollackWenger`, and `PaperLib.Topology.BorsukUlam.OctahedralTucker` depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or conditional conjecture hypotheses.

- **Sections 1–2 (Real line and hyperplane transversals)**: We formalize Hadwiger's planar line transversal theorem, Kirchberger's `(k + 2)`-subfamily reduction for consistent separation, the Goodman–Pollack–Wenger hyperplane transversal theorem in $\mathbb{R}^d$ (`1 ≤ d`), and the contrapositive and sign-separated real affine-dependence lifting characterizations of consistent separation.
- **Section 3 (Complex hyperplane transversals)**: We formalize complex dependency-consistency (Definition 3.1), the Carathéodory `(2 * k + 3)`-subfamily reduction (Remark 3.2), the Euclidean Borsuk–Ulam theorem (Theorem 3.3) and its transport to the unit sphere in $\mathbb{C}^{d+1}$, the acute-angle line-projection inequalities (Figure 1), and both the unbounded and `(2 * d + 1)`-bounded forms of the complex Goodman–Pollack–Wenger theorem (Theorem 3.4).
- **Standing and compactness hypotheses in Theorem 3.4 (`## Formalization Notes`)**: While the forward ("only if") direction `hasTransversal_imp_exists_isDependencyConsistent` holds for arbitrary finite families in $\mathbb{C}^d$, the backward ("if") direction requires compactness (`∀ F ∈ 𝓕, IsCompact F`) in addition to `1 ≤ d`, nonemptiness (`∀ F ∈ 𝓕, F.Nonempty`), and $\mathbb{R}$-convexity. In `Papers/arxiv_2303_16467/Errata.lean` and `Papers/arxiv_2303_16467/ErrataDimTwo.lean` (documented in `## Formalization Notes`), we construct nonempty, bounded, $\mathbb{R}$-convex families in $\mathbb{C}^1$ (`0`-transversals, $P \subseteq \mathbb{C}^0$) and $\mathbb{C}^2$ (`1`-transversals, $P \subseteq \mathbb{C}^1$) that are dependency-consistent yet admit no complex $(d - 1)$-transversal (`counterexample_thm_main_without_compactness`, `counterexample_thm_main_without_compactness_dim_two`).

## Module Map

- `Papers/arxiv_2303_16467/RealTransversal.lean`: Hadwiger's theorem (`hadwiger_transversal`), Kirchberger `(k + 2)` reduction (`separatesConsistently_iff_card_add_le_two`), the real Goodman–Pollack–Wenger theorem (`goodman_pollack_wenger`), contrapositive and real affine-dependence lifting equivalences, and planar (`d = 2`) and spatial (`d = 3`) closed-ball witnesses.
- `Papers/arxiv_2303_16467/DependencyConsistency.lean`: Complex dependency-consistency (`IsDependencyConsistent`), bounded dependency-consistency (`IsBoundedDependencyConsistent`), Carathéodory `(2 * k + 3)` reduction (`isDependencyConsistent_iff_card_le_two_mul_add_three`), and positive/negative benchmark witnesses.
- `Papers/arxiv_2303_16467/ComplexTransversal.lean`: Euclidean Borsuk–Ulam theorem (`borsuk_ulam`) and complex-sphere bridge (`borsuk_ulam_complex_sphere`), acute-angle line-projection inequalities (`re_conj_lineProjScalar_mul_inner_pos`, `real_inner_lineProjScalar_smul_starProjection_pos`), and the complex Goodman–Pollack–Wenger theorems (`complex_goodman_pollack_wenger`, `complex_goodman_pollack_wenger_bounded`).
- `Papers/arxiv_2303_16467/ComplexBallWitnesses.lean`: Non-degenerate positive (`complexThreeBallsCollinear`) and negative (`complexThreeBallsNonCollinear`) triples of pairwise disjoint closed balls in $\mathbb{C}^2$.
- `Papers/arxiv_2303_16467/Errata.lean`: Non-compactness counterexample family in $\mathbb{C}^1$ (`counterexample_thm_main_without_compactness`).
- `Papers/arxiv_2303_16467/ErrataDimTwo.lean`: Lifted four-set non-compactness counterexample family for complex line transversals in $\mathbb{C}^2$ (`counterexample_thm_main_without_compactness_dim_two`).
- Upstream `PaperLib` dependencies:
  - `PaperLib/Geometry/Convex/HyperplaneTransversal.lean`: Division-ring-polymorphic theory of affine $k$-transversals (`AffineSubspace.IsTransversal`, `AffineSubspace.HasTransversal`, with equivalence bridges to real indexed-family predicates in `PaperLib.Geometry.Convex.Transversal.Basic`), ordered line transversals, inner-product hyperplanes (`AffineSubspace.hyperplaneOfInner`), consistent separation (`Convex.SeparatesConsistently`), and the Hilbert line-projection closest-scalar map (`Convex.lineProjScalar`).
  - `PaperLib/Geometry/Convex/GoodmanPollackWenger.lean`: Polytope reduction for consistent separation, general proof of the real Goodman–Pollack–Wenger theorem (`Convex.hasTransversal_iff_exists_separatesConsistently`), Hadwiger's theorem (`Convex.hadwiger_line_transversal`), and planar three-disk witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`, `arXiv:2303.16467v2`) | Lean declaration(s) in `Papers.arxiv_2303_16467` |
|:--- |:--- |
| Theorem 1.1, Hadwiger's theorem (`main.tex:116–118`) | `hadwiger_transversal` |
| Section 2, Kirchberger `(k + 2)` reduction (`main.tex:129–138`) | `separatesConsistently_iff_card_add_le_two` |
| Theorem 2.1 (`main.tex:140–142`) | `goodman_pollack_wenger` |
| Section 2, contrapositive & affine-dependence rephrasings (`main.tex:144–157`) | `separatesConsistently_iff_convexHull_inter_nonempty`, `separatesConsistently_iff_real_affine_dependence`, `goodman_pollack_wenger_iff_affine_dependence` |
| Definition 3.1 (`main.tex:168–178`) | `IsDependencyConsistent` |
| Remark 3.2 (`main.tex:180–187`, `main.tex:229`) | `IsBoundedDependencyConsistent`, `isDependencyConsistent_iff_card_le_two_mul_add_three`, `complex_goodman_pollack_wenger_bounded` |
| Theorem 3.3 (`main.tex:190–192`) | `borsuk_ulam`, `borsuk_ulam_complex_sphere` |
| Theorem 3.4 (`main.tex:196–235`) | `hasTransversal_imp_exists_isDependencyConsistent`, `exists_isDependencyConsistent_imp_hasTransversal`, `complex_goodman_pollack_wenger`, `counterexample_thm_main_without_compactness`, `counterexample_thm_main_without_compactness_dim_two` |
| Figure 1 (`main.tex:233–252`) | `re_conj_lineProjScalar_mul_inner_pos`, `starProjection_span_singleton_eq_inner_smul`, `re_conj_lineProjScalar_mul_of_starProjection_eq`, `real_inner_lineProjScalar_smul_starProjection_pos` |
