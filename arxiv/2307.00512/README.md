# Combinatorial Characterization of Minimal Vectors in Root Lattices $\mathbb{A}_n$ (`arXiv:2307.00512v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaoran Kong's paper *"A Correction on a Proof of a Combinatorial Property
of the Set of Minimal Vectors in Root Lattices $\mathbb{A}_n$"* (`arXiv:2307.00512v1`, 2023),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom
axioms or megatheorems.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of
`arXiv:2307.00512v1` (Xiaoran Kong, *"A Correction on a Proof of a Combinatorial Property of the
Set of Minimal Vectors in Root Lattices $\mathbb{A}_n$"*, 2023).

### 1. Section 3.3 (, `main.tex:211`): Sign in Cross-Block Projected Set $\mathcal{S}_2$

- **Compiled source statement (`main.tex:208–214`)**: For a type-$\mathbb{A}_n$ root set
  $\mathcal{S} = \{\pm f_i \mid 1 \leqslant i \leqslant n\} \cup \{\pm(f_i - f_j) \mid 1 \leqslant i < j \leqslant n\}$
  and the twisted basis $e_k = f_k$ ($1 \leqslant k \leqslant r$), $e_k = f_1 - f_k$
  ($r + 1 \leqslant k \leqslant n$), the paper writes that the compressed projection
  $\mathcal{S}' \subseteq M' = \mathrm{span}_{\mathbb{Z}}\{e_2, \dots, e_n\}$ decomposes as
  $\mathcal{S}' = \mathcal{S}_1 \cup \mathcal{S}_2$ where
  $$\mathcal{S}_2 = \{\pm(e_i - e_j) \mid 2 \leqslant i \leqslant r,\; r + 1 \leqslant j \leqslant n\}.$$
- **Note**: For $2 \leqslant i \leqslant r$ and $r + 1 \leqslant j \leqslant n$, the
  table in `main.tex:196–204` correctly records that the cross-block roots in $\mathcal{S}$ are
  $\pm(e_1 - e_i - e_j)$ (since $f_i - f_j = f_i - (f_1 - e_j) = -(e_1 - e_i - e_j)$). Suppressing
  the $e_1$-component of $\pm(e_1 - e_i - e_j)$ yields $\mp(e_i + e_j) \in M'$, whereas none of
  $e_i - e_j$, $(e_i - e_j) + e_1$, or $(e_i - e_j) - e_1$ belongs to $\mathcal{S}$.
- **Counterexample (`Papers.arxiv_2307_00512.projectedSet_twistedBasis_errata_counterexample`)**:
  On the concrete root lattice `TauCeti.IntegralLattice.zeroSumLattice 3` ($n = 3$) with its
  Korkine–Zolotareff basis $f$ and cut-off $r = 2$, $e_2 - e_3$ lies in the literal set
  `twistedProjErrataSet e 2` ($\{\pm(e_2 - e_3)\}$) but does not lie in
  `projectedSet e (typeASetOfBasis f)`, while $e_2 + e_3$ lies in
  `projectedSet e (typeASetOfBasis f)` but not in
  `twistedSubmodTailSet e 2 ∪ twistedProjErrataSet e 2`.
- **Adjusted formulation (`Papers.arxiv_2307_00512.projectedSet_twistedBasis_eq`,
  `disjoint_twistedSubmodTailSet_twistedProjExtra`, `ncard_twistedProjExtra`)**: Replacing
  $e_i - e_j$ by $e_i + e_j$ defines `twistedProjExtra e r`
  ($\{\pm(e_i + e_j) \mid 2 \leqslant i \leqslant r,\; r + 1 \leqslant j \leqslant n\}$), for
  which $\mathcal{S}' = \mathcal{S}_1 \sqcup \mathcal{S}_2^{\mathrm{corr}}$ holds for all
  $1 \leqslant r \leqslant n$, every element of $\mathcal{S}_2^{\mathrm{corr}}$ lies outside
  $\mathcal{S}$, and $|\mathcal{S}_2^{\mathrm{corr}}| / 2 = (r - 1)(n - r)$ matches the pair count
  stated at `main.tex:214`.

### 2. Proof Note on Section 2 (, `main.tex:126–132`)

- **Statement**: Lemma 6.1.7 (`twinSet_ncard_le`, `exists_tailBasis_extending_twinSet`) holds as
  stated without any hypothesis changes.
- **Formalization note**: In Martinet's proof reproduced in Section 2 (`main.tex:132`), replacing
  $e_2$ by $e_2 + e_3$ leaves the set $\mathcal{S}$, so characteristic-minor bounds relative to
  bases contained in $\mathcal{S}$ no longer apply directly to subsequent iterations in the
  modified basis. In `Papers/arxiv_2307_00512/OriginalProof.lean`, all $3 \times 3$
  characteristic-minor obstructions are evaluated in the initial sign-normalized $\mathcal{S}$-basis,
  establishing laminarity of the $\{0, 1\}$-coordinate supports of twin vectors and then performing
  unimodular basis replacements along minimal singleton supports.

## Source & Attribution

- **Title**: *A Correction on a Proof of a Combinatorial Property of the Set of Minimal Vectors in Root Lattices $\mathbb{A}_n$*
- **Author(s)**: Xiaoran Kong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2307.00512 (`arXiv:2307.00512v1`); arXiv math.CO (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

All definitions, intermediate lemmas, counterexamples, and main theorems of `arXiv:2307.00512v1`
are formalized inside `namespace Papers.arxiv_2307_00512` on canonical `Mathlib` free
`ℤ`-modules (`Module.Free ℤ M`, `Module.Finite ℤ M`, `Module.Basis (Fin n) ℤ M`) and the
`TauCeti` zero-sum coordinate root lattice `TauCeti.IntegralLattice.zeroSumLattice n`:

1. **Core Carriers & Determinant Bridges (`Papers/arxiv_2307_00512/Defs.lean`)**:
   - `typeASetOfBasis`, `ncard_typeASetOfBasis`: the type-$\mathbb{A}_n$ root set
     $\{\pm e_i\} \cup \{\pm(e_i - e_j) \mid i < j\}$ of cardinality $n(n + 1)$ for any
     `ℤ`-linearly independent tuple $e : \mathrm{Fin}\, n \to M$.
   - `IsHalfSystem`, `exists_isHalfSystem`, `IsHalfSystem.ncard_eq_two_mul`: antipodal
     half-systems and their cardinality identity $|\mathcal{S}| = 2|\overline{\mathcal{S}}|$.
   - `charMinor`, `IsCharDet`, `exists_basis_mem_of_hypotheses`: characteristic determinants of
     order $r \leqslant n$ and extraction of a `ℤ`-basis of $M$ contained in $\mathcal{S}$.
   - `submodTail`, `tailBasis`, `tailProj`, `twinSet`, `projectedSet`: the codimension-one
     submodule $M' = \mathrm{span}_{\mathbb{Z}}\{e_2, \dots, e_n\}$, coordinate projection, twin
     systems $\{x, e_1 + x\}$, and the projected set $\mathcal{S}' \subseteq M' \setminus \{0\}$.

2. **Section 2 — Characteristic Minors, Small Ranks & Twin-System Bound (`Papers/arxiv_2307_00512/OriginalProof.lean`)**:
   - `abs_charMinor_eq_abs_det`, `abs_charMinor_le_maxAbsDet`, `IsCharDet.abs_le_maxAbsDet`,
     `abs_repr_le_maxAbsDet`, `abs_charMinor_le_one`, `abs_repr_le_one`, `finite_of_hypotheses`:
     characteristic determinant and coordinate bounds (Lemma 6.1.5) and specialization to $K = 1$.
   - `eq_or_eq_neg_on_pair_of_ne_zero`, `not_mem_rootTriple`: coordinate sign alignment on pairs
     and exclusion of $(e_i - e_j, e_i - e_k, e_j + e_k)$ (Lemma 6.1.6).
   - `typeACharacterization_zero`, `typeACharacterization_one`, `typeACharacterization_two`,
     `typeACharacterization_three`: base-case proofs for ranks $n \in \{0, 1, 2, 3\}$.
   - `exists_tailBasis_extending_twinSet`, `twinSet_linearIndependent`, `twinSet_ncard_le`:
     extension of `twinSet B S` to a `ℤ`-basis of `submodTail B` and upper bound
     $|\mathrm{twinSet}(B, \mathcal{S})| \leqslant n - 1$ (Lemma 6.1.7).

3. **Sections 1 & 3 — Root Lattice $\mathbb{A}_n$, Prior Proof Gaps & Counterexample (`Papers/arxiv_2307_00512/MistakesAndCounterexample.lean`)**:
   - `korkineZolotareffBasis`, `vectorsOfNorm_one_zeroSumLattice`, `minimum_zeroSumLattice`,
     `vectorsOfNorm_two_zeroSumLattice_eq`, `vectorsOfNorm_minimum_zeroSumLattice_eq`,
     `zeroSumLattice_span_eq_top_of_linearIndependent`,
     `zeroSumLattice_satisfies_typeAHypotheses`: Korkine–Zolotareff basis $e_i = \varepsilon_0 - \varepsilon_i$
     of `zeroSumLattice n`, emptiness of the norm-1 shell, lattice minimum `2` ($n \neq 0$),
     equality of the minimal-vector shell `(zeroSumLattice n).vectorsOfNorm (zeroSumLattice n).minimum`
     and norm-2 shell with `typeASetOfBasis (korkineZolotareffBasis n)`, unimodularity of $n$
     independent minimal vectors (Proposition 6.1.1), and joint verification of all five hypotheses
     for every $n \in \mathbb{N}$.
   - `halfSystem_proj_not_halfSystem` and `projectedSet` lemmas: counterexample to projecting a
     half-system directly (Section 3.1) and verification of Kong's $\mathcal{S}'$ construction.
   - `shearBasis`, `shearBasis_mem_three_nonzero`, `shearBasis_counterexample_zeroSumLattice`:
     failure of the transformations $p_{i,j}$ to stabilize `typeASetOfBasis` (Section 3.2).
   - `twistedBasis`, `twistedBasis_typeASet_eq`, `projectedSet_twistedBasis_eq`,
     `projectedSet_twistedBasis_errata_counterexample`, `ncard_twistedProjExtra`: Section 3.3
     twisted-basis counterexample showing $(r - 1)(n - r)$ cross-block pairs outside $\mathcal{S}$,
     together with the counterexample and adjusted formulation documented in `## Formalization Notes`.

4. **Section 4 — Corrected Proof & Main Characterization (`Papers/arxiv_2307_00512/CorrectedProof.lean`)**:
   - `ncard_eq_two_add_projectedSet_add_two_mul_twinSet`, `projectedSet_satisfies_hypotheses`:
     exact cardinality decomposition $|\mathcal{S}| = 2 + |\mathcal{S}'| + 2|\mathrm{twinSet}|$
     and heredity of all five hypotheses to $\mathcal{S}' \subseteq M'$.
   - `exists_basis_sub_mem`, `exists_basis_sub_mem_of_projectedSet_ncard`:
     extraction of a `ℤ`-basis $e_1, \dots, e_n \in \mathcal{S}$ with $e_1 - e_i \in \mathcal{S}$
     ($2 \leqslant i \leqslant n$) and $|\mathcal{S}| = n(n + 1)$ directly from the five
     combinatorial hypotheses.
   - `classification_of_basis_with_star`, `arrangeTableEntry`,
     `arrangeTableEntry_mem`, `eq_setOf_arrangeTableEntry`: complete
     coordinate classification of $\mathcal{S}$ in $e$, exclusive dichotomy
     $e_i - e_j \in \mathcal{S} \iff e_1 - e_i - e_j \notin \mathcal{S}$, and signed
     upper-triangular table decomposition of $\mathcal{S}$.
   - `swapLastBasis`, `typeACharacterization`, `exists_halfSystem_card_and_basis`: simultaneous basis swap $e_j \mapsto e_1 - e_j$ aligning the last
     column, $3 \times 3$ minor elimination of remaining three-term vectors, and the full
     characterization theorem for all $n \in \mathbb{N}$.
