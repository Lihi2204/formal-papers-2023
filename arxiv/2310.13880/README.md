# An Elementary Problem in Galois Theory about the Roots of Irreducible Polynomials (`arXiv:2310.13880v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of M. Krithika and P. Vanchinathan, *An Elementary Problem in Galois Theory about the Roots of Irreducible Polynomials* (`arXiv:2310.13880v4`).

## Formalization Notes

The notes below record statement discrepancies discovered during formalization of M. Krithika and P. Vanchinathan, *An Elementary Problem in Galois Theory about the Roots of Irreducible Polynomials* (`arXiv:2310.13880v4`, compiled source `main.tex`, lines 1–626). All repairs and counterexamples compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`GroupNormalizers.lean`](Papers/arxiv_2310_13880/GroupNormalizers.lean).

### 1. Subsection 3.3 Lemma (`main.tex`, lines 486–494): Missing `|A| ≥ 2` Hypothesis

- **Compiled claim (`main.tex`, lines 486–494)**: For a finite set $\Omega$ and a proper nonempty subset $A \subsetneq \Omega$, the normalizer of $S_A$ (embedded in $S_\Omega$ as permutations fixing $A^c$ pointwise) is $S_A \times S_{A^c}$ (permutations preserving $A$), and the index $[N_{S_\Omega}(S_A) : S_A]$ equals $|S_{A^c}| = |A^c|!$.
- **Note**: When $|A| = 1$, the subgroup $S_A$ is the trivial subgroup $\{1\} \le S_\Omega$, which is normal in $S_\Omega$. Its normalizer is therefore all of $S_\Omega$ rather than the setwise stabilizer $S_A \times S_{A^c} \cong S_{A^c}$, and the index $[N_{S_\Omega}(S_A) : S_A]$ is $|\Omega|!$ rather than $|A^c|! = (|\Omega| - 1)!$ whenever $|\Omega| \ge 2$.
- **Lean counterexample**: `Papers.arxiv_2310_13880.fixingSubgroup_compl_singleton_counterexample` (`GroupNormalizers.lean`) instantiates $\Omega = \mathrm{Fin}\ 3$ and $A = \{0\}$ (nonempty and proper), proving
  - `Subgroup.normalizer (fixingSubgroup (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))ᶜ : Set (Equiv.Perm (Fin 3))) = ⊤`,
  - this normalizer differs from `MulAction.stabilizer (Equiv.Perm (Fin 3)) ({0} : Set (Fin 3))`, and
  - `(fixingSubgroup (Equiv.Perm (Fin 3)) {0}ᶜ).relIndex (Subgroup.normalizer _) = 6 ≠ 2 = Nat.factorial ({0} : Set (Fin 3))ᶜ.ncard`.
- **Formalization**: Assuming `2 ≤ A.ncard` (equivalently `s = ∅ ∨ 2 ≤ sᶜ.ncard` in the pointwise-fixer formulation), `Papers.arxiv_2310_13880.normalizer_fixingSubgroup_compl` and `Papers.arxiv_2310_13880.relIndex_normalizer_fixingSubgroup_compl` (and `relIndex_normalizer_fixingSubgroup`) prove that the normalizer equals `MulAction.stabilizer (Equiv.Perm Ω) A` and has relative index `Nat.factorial Aᶜ.ncard`.

### 2. Theorem 3 (`main.tex`, lines 163–169 and Abstract lines 49–52): Boundary Case `k = n - 1`

- **Compiled claim (`main.tex`, lines 163–169; Abstract lines 49–52; proof lines 476–495)**: Let $K$ be a perfect field admitting an irreducible degree-$n$ polynomial $f(x) \in K[x]$ with Galois group $S_n$. For any $k < n$, let $L_k$ be obtained by adjoining $k$ roots of $f$, and let $g(x)$ be the minimal polynomial over $K$ of a primitive element of $L_k$. Then $\deg g = n!/(n - k)!$ and $g$ has root cluster size $k!$.
- **Note**: The upper bound $k < n$ admits $k = n - 1$ (for $n \ge 2$). Because the sum (or product) of all $n$ roots of $f$ lies in $K$, adjoining any $n - 1$ roots already contains the remaining root and generates the entire splitting field $K_f$, which is Galois over $K$. By Example 1, any primitive element of $L_{n-1} = K_f$ has cluster size equal to its degree $n!$, rather than $(n - 1)!$. This matches the $|A^c| = n - k = 1$ boundary exception in Subsection 3.3 Lemma above. (For $k = 0$, $L_0 = K$ has degree $n!/n! = 1$ and cluster size $0! = 1$, which holds validly.)
- **Lean counterexample**: `Papers.arxiv_2310_13880.theorem3_k_eq_n_sub_one_counterexample` (`GroupNormalizers.lean`) instantiates $K = \mathbb{Q}$, $n = 3$, $k = 2$, and $f = X^3 - 2 \in \mathbb{Q}[X]$ (irreducible of degree $3$ with Galois group $S_3$), proving that any $2$-element subset `s` of `f.rootSet f.SplittingField` satisfies `IntermediateField.adjoin ℚ s = ⊤` and every primitive element `γ` of `L₂` satisfies `(minpoly ℚ γ).natDegree = 3! / (3 - 2)! = 6` and `polyClusterSize ℚ (minpoly ℚ γ) = 6 ≠ 2 = Nat.factorial 2`.
- **Formalization**: Under the sharp condition `k = 0 ∨ k + 2 ≤ n`, `Papers.arxiv_2310_13880.theorem3_adjoin_k_roots`, `Papers.arxiv_2310_13880.theorem3_adjoin_k_roots_hasFullSymmetricGaloisGroup`, and `Papers.arxiv_2310_13880.exists_irred_polyClusterSize_factorial` (`GroupNormalizers.lean`) establish `[L_k : K] = n! / (n - k)!`, `extensionClusterSize K L_k = k!`, and `polyClusterSize K g = k!`.

## Source & Attribution

- **Title**: *An Elementary Problem in Galois Theory about the Roots of Irreducible Polynomials*
- **Author(s)**: M Krithika, P Vanchinathan
- **Copyright**: Copyright © 2023 M Krithika, P Vanchinathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.13880v4 (`arXiv:2310.13880v4`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
- The compiled LaTeX scope is `main.tex` lines 1–626 (stopping at `\end{document}`; trailing post-`\end{document}` text is excluded).
- Every compiled definition, lemma, proposition, theorem, corollary, Example 1, Example 2, the dihedral Remark, and the Section 4 extension-level reformulation is formalized in `Papers.arxiv_2310_13880`.
- **Proposition 2 (Section 3.2)**: proved unconditionally over every algebraic number field `K` (`n ≥ 3`) by constructing monic degree-`n` irreducible polynomials over `K` with Galois group `S_n` (via residue-degree realization over primes unramified in `K`) and applying Theorem 3 at `k = 1`, alongside the paper's `A_n` normalizer argument (`polyClusterSize_eq_one_of_mulEquiv_alternatingGroup`).
- **Computational illustrations & open questions**: Section 1's odd-degree `X^n - p` benchmark and Section 5 Table Row 2 (`X^3 - 2` magnified by `X^3 - 3*X - 1`) are formally verified in `ClusterMagnification.lean`; Rows 1 and 3 of the Section 5 SAGE output table are computational illustrations not individually verified, and Section 6 consists of open research questions (1)–(4).
- **Formalization notes**: Subsection 3.3 Lemma (`|A| = 1`) and Theorem 3 (`k = n - 1`) require sharp boundary refinements (`|A| ≥ 2` and `k = 0 ∨ k + 2 ≤ n`); see `## Formalization Notes` for details, adjusted formulations, and compiling counterexamples.

## Module Map

- [`PaperLib/FieldTheory/IntermediateField/LinearDisjointTower.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/IntermediateField/LinearDisjointTower.lean): Paper-independent Jacobson tower characterization of linear disjointness (`IntermediateField.linearDisjoint_iff_linearDisjoint_extendScalars`), nonzero primitive-sum generation over infinite fields (`IntermediateField.exists_ne_zero_add_smul_adjoin_eq_sup`), and `ℝ / ℚ` witnesses.
- [`Basic.lean`](Papers/arxiv_2310_13880/Basic.lean): Definition 1 (`rootCluster`, `rootClusterSize`), Section 2 invariants (`polyClusterSize`, `numDistinctRootFields`, `polyNumDistinctRootFields`), Example 1, Theorem 4 (Perlis, parts (i)–(iv)), Corollary 1, and Section 4's `extensionClusterSize` and direct-product normalizer lemmas.
- [`DisjointCyclotomic.lean`](Papers/arxiv_2310_13880/DisjointCyclotomic.lean): Lemma 2 (Section 2), constructing infinitely many degree-`d` (`d ≥ 2`) Galois extensions of an arbitrary number field `F` linearly disjoint from a finite extension `K / F`.
- [`ClusterMagnification.lean`](Papers/arxiv_2310_13880/ClusterMagnification.lean): Lemma 1 (Section 2), Section 3.1 intermediate steps `(CL)/(LD1)/(LD2)`, Theorem 1 (Cluster Magnification, Section 1), Section 4 compositum magnification, and benchmarks (`X^n - p` and Section 5 Table Row 2).
- [`GroupNormalizers.lean`](Papers/arxiv_2310_13880/GroupNormalizers.lean): Proposition 1 (Section 2), alternating and dihedral cluster-size theorems, `n = 3` alternating sharpness witness, adjusted formulations of Subsection 3.3 Lemma and Theorem 3 (Section 1), and counterexamples at `|A| = 1` and `k = n - 1`.
- [`ExampleTwo.lean`](Papers/arxiv_2310_13880/ExampleTwo.lean): Example 2 (`X^4 - t*X^3 - X^2 + t*X + 1` for `t ≥ 4`), irreducibility over `ℚ`, root symmetry `-α⁻¹`, Galois group `4T3` / `DihedralGroup 4`, cluster size `2`, and explicit cluster `{α, -α⁻¹}`.
- [`NumberFieldApplications.lean`](Papers/arxiv_2310_13880/NumberFieldApplications.lean): Proposition 2 (Section 3.2) and Theorem 2 (Section 1, parts (a) and (b)).

## Build & Verification

```bash
lake build
lake exe axioms --all
```
