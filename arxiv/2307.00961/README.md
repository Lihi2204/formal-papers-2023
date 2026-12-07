# Embedding Tensors on 3-Hom-Lie Algebras (`arXiv:2307.00961v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wen Teng, Jiulin Jin, and Yu Zhang, *Embedding tensors on 3-Hom-Lie
algebras* (`arXiv:2307.00961v1`).

## Formalization Notes

The following discrepancies were identified while formalizing Wen Teng, Jiulin Jin, and Yu Zhang,
*Embedding tensors on 3-Hom-Lie algebras* (`main.tex`,
`arXiv:2307.00961v1`).

### 1. Definition 2.2 (`main.tex`, line 158): typographical substitution in the Hom-Leibniz identity

- **Compiled source statement**: Definition 2.2 prints the Hom-Leibniz identity as
  $$[\alpha(x), [y, z]] = [[x, y], \alpha(z)] + [\alpha(y), [x, y]]$$
  for all $x, y, z \in L$, with $[x, y]$ in the final term instead of $[x, z]$.
- **Note**: In the standard definition of a multiplicative left Hom-Leibniz algebra
  (Makhlouf–Silvestrov 2010), the final term is $[\alpha(y), [x, z]]$. The printed identity with
  $[x, y]$ fails even for standard Lie algebras with $\alpha = \mathrm{id}$.
- **Machine-checked counterexample**: `Papers.arxiv_2307_00961.not_literal_homLeibniz_misprint` in
  `Papers/arxiv_2307_00961/Witnesses.lean` exhibits the 2-dimensional non-abelian Lie algebra
  $\mathfrak{aff}_1(\mathbb{Q})$ (with $[e_0, e_1] = e_1$ and $\alpha = \mathrm{id}$, which is a
  genuine Hom-Leibniz algebra over a field of characteristic $0$) and $x = e_1, y = e_0, z = e_1$,
  for which the left-hand side is $0$ while the printed right-hand side is $-e_1 \ne 0$.
- **Amended formalization**: `Papers.arxiv_2307_00961.HomLeibnizAlgebra` in `Papers/arxiv_2307_00961/Defs.lean`
  uses the standard Hom-Leibniz identity
  $$[\alpha(x), [y, z]] = [[x, y], \alpha(z)] + [\alpha(y), [x, z]],$$
  under which the fundamental object algebra $(\wedge^2 L, [\cdot, \cdot]', \tilde{\alpha})$ is
  proved to be a Hom-Leibniz algebra in `Papers.arxiv_2307_00961.ThreeHomLieAlgebra.fundamentalHomLeibniz`.

### 2. Proposition 2.5 (`main.tex`, lines 197–225): converse implication of the hemisemidirect product characterization

- **Compiled source statement**: Proposition 2.5 states that for a 3-Hom-Lie algebra
  $(L, [\cdot, \cdot, \cdot], \alpha)$, a vector space $V$, $\beta \in \mathrm{End}(V)$, and a
  skew-symmetric linear map $\rho : \wedge^2 L \to \mathrm{End}(V)$, the triple $(V; \rho, \beta)$
  is a representation of $L$ (Definition 2.3, Eqs. (2.2)–(2.4)) *if and only if* the
  hemisemidirect product $(L \oplus V, [\cdot, \cdot, \cdot]_\rho, \alpha \oplus \beta)$ with
  $[x + u, y + v, z + w]_\rho = [x, y, z] + \rho(x, y)(w)$ is a 3-Hom-Leibniz algebra.
- **Note**: As reflected in the source proof (lines 207–225), which invokes only Eqs. (2.1),
  (2.2), and (2.3), the 3-Hom-Leibniz axioms for $(L \oplus V, [\cdot, \cdot, \cdot]_\rho,
  \alpha \oplus \beta)$ are equivalent precisely to Eqs. (2.2) and (2.3) and do not imply Eq. (2.4).
  The forward implication ("if $(V; \rho, \beta)$ is a representation, then $L \ltimes_\rho V$ is a
  3-Hom-Leibniz algebra") holds unconditionally, whereas the converse implication fails.
- **Machine-checked counterexample**: `Papers.arxiv_2307_00961.not_converse_hemisemidirect_rep` in
  `Papers/arxiv_2307_00961/EmbeddingTensor.lean` constructs, over any nontrivial commutative ring
  $K$ (in particular any field of characteristic $0$), the abelian 4-dimensional 3-Hom-Lie algebra
  $L = K^4$ ($[\cdot, \cdot, \cdot] = 0$, $\alpha = \mathrm{id}$), $V = K$ ($\beta = \mathrm{id}$),
  and the skew-symmetric action $\rho(u, v) = (u_0 v_1 - u_1 v_0 + u_2 v_3 - u_3 v_2)\,\mathrm{id}_K$.
  The hemisemidirect product $(L \oplus V, [\cdot, \cdot, \cdot]_\rho, \alpha \oplus \beta)$
  satisfies all 3-Hom-Leibniz axioms, while Eq. (2.4) fails on $(e_0, e_1, e_2, e_3)$ ($0 \ne 1$).
- **Amended formalization**:
  - Forward direction of Proposition 2.5: `Papers.arxiv_2307_00961.ThreeHomLieRep.hemisemidirect`
    (`Papers/arxiv_2307_00961/EmbeddingTensor.lean`).
  - Sharp biconditional characterization: `Papers.arxiv_2307_00961.hemisemidirect_isThreeHomLeibniz_iff`
    (`Papers/arxiv_2307_00961/EmbeddingTensor.lean`), proving that
    $(L \oplus V, [\cdot, \cdot, \cdot]_\rho, \alpha \oplus \beta)$ is a 3-Hom-Leibniz algebra if
    and only if $(\rho, \beta)$ satisfies Eqs. (2.2) and (2.3).

### 3. Section 3 (`main.tex`, lines 399–416): exterior-square vs. tensor-square cochains for general 3-Hom-Leibniz algebras

- **Compiled source statement**: Section 3 (`main.tex`, lines 400–415) defines an $n$-cochain
  ($n \ge 1$) on a general 3-Hom-Leibniz algebra $(\mathcal{L}, [\cdot, \cdot, \cdot]_{\mathcal{L}}, \alpha)$
  with coefficients in a representation $(V; l, m, r, \beta)$ as a linear map
  $f : (\wedge^2 \mathcal{L})^{\otimes (n-1)} \otimes \mathcal{L} \to V$, and writes the coboundary
  $(\delta f)(X_1, \dots, X_n, z)$ on $X_i = x_i \wedge y_i \in \wedge^2 \mathcal{L}$.
- **Note**: For an embedding tensor $T : V \to L$, the induced 3-Hom-Leibniz algebra
  $(V, [\cdot, \cdot, \cdot]_T, \beta)$ and representation $(L; l_T, m_T, r_T, \alpha)$ are
  skew-symmetric in every pair input (since $\rho : \wedge^2 L \to \mathrm{End}(V)$ and
  $[\cdot, \cdot, \cdot]$ are skew-symmetric), so the coboundary $\delta_T$ lifts cleanly to
  exterior-square cochains $\wedge^2 V$. For a general (non-skew-symmetric) 3-Hom-Leibniz algebra,
  however, $(\delta f)(x, y, z)$ need not vanish when $x = y$, so $\delta$ does not descend to
  $\wedge^2 \mathcal{L} \otimes \mathcal{L} \to V$ in general.
- **Machine-checked counterexample**:
  `Papers.arxiv_2307_00961.ThreeHomLeibnizRep.not_coboundary1_alternating_general` in
  `Papers/arxiv_2307_00961/HigherCohomology.lean` constructs the 1-dimensional 3-Hom-Leibniz algebra
  over $\mathbb{Q}$ with zero bracket (`[·, ·, ·] = 0`, $\alpha = \mathrm{id}$), the representation
  $l(x, y, u) = (xy)u$, $m = 0$, $r = 0$, $\beta = \mathrm{id}$, and
  $f = \mathrm{id} \in C^1_{3\mathrm{HLei}}$, for which $(\delta f)(1, 1, 1) = 1 \ne 0$.
- **Amended formalization**:
  - General 3-Hom-Leibniz 2-cochains (`ThreeHomLeibnizRep.Cochain2` in `Cohomology.lean`) and
    general $n$-cochains (`ThreeHomLeibnizRep.TensorCochainN` in `HigherCohomology.lean`, modeling
    $(\mathcal{L} \otimes \mathcal{L})^{\otimes (n-1)} \otimes \mathcal{L} \to V$) use $L \otimes L$,
    together with the full coboundary complex (`tensorCoboundaryN_comp_tensorCoboundaryN`,
    `TensorCohomologyN` for all $n \ge 1$ in `TensorCohomology.lean`); we also keep `CochainN` on
    $\wedge^2 \mathcal{L}$ and `coboundaryNOnPairs` (`Cohomology.lean`) matching the printed
    formula on pure pairs.
  - Embedding-tensor $n$-cochains `EmbeddingTensor.CochainN` (`EmbeddingTensorCohomology.lean`)
    faithfully use $\wedge^2 V$ as in `main.tex` (lines 402 and 541), with `coboundaryN`
    ($\delta_T$), `coboundaryN_comp_coboundaryN` ($\delta_T \circ \delta_T = 0$ in all degrees
    $n \ge 1$), and `CohomologyN` ($H^n_T(V, L)$ for all $n \ge 1$).

## Source & Attribution

- **Title**: *Embedding tensors on 3-Hom-Lie algebras*
- **Author(s)**: Wen Teng, Jiulin Jin, Yu Zhang
- **Source**: [https://arxiv.org/abs/2307.00961](https://arxiv.org/abs/2307.00961)
  (`arXiv:2307.00961v1`; source file `main.tex`)
- **Publication / DOI**: *Journal of Mathematical Research with Applications*, 44(2) (2024),
  187–198, DOI `10.3770/j.issn:2095-2651.2024.02.005`
- **Source Paper License**: CC0 1.0 Universal Public Domain Dedication
  ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/),
  legal code at
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)),
  provided without warranties (see Section 4(b) of CC0 1.0).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2307_00961/*.lean`) and
  accompanying documentation (`README.md`) are an AI-generated formalization adapted from the
  source preprint. Mathematical statements and proofs have been translated and formalized in
  Lean 4; no endorsement by or affiliation with the original authors is implied.

## Scope

- **Coverage**: Formalizes every definition, proposition, lemma, theorem, and example in Sections
  2–4 of `main.tex` over general commutative rings `K` wherever division is not needed, and over
  fields `K` of characteristic `0` (matching the paper's standing assumption) for the polynomial
  coefficient extraction in Section 4. In Section 3, all cochain spaces and cohomology groups
  $H^n_{3\mathrm{HLei}}(L, V)$ and $H^n_T(V, L)$ are formalized for every degree $n \ge 1$,
  including self-contained proofs under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) of $\delta \circ \delta = 0$ and $\delta_T \circ \delta_T = 0$ in all degrees
  $n \ge 1$ as well as $\delta_T \circ \delta_T = 0$ in degrees $0 \to 1 \to 2$ (Proposition 3.3).

## Mathematical Overview

1. **Core Algebraic Structures & Fundamental Objects (`Defs.lean`, `Witnesses.lean`)**:
   - Models 3-Hom-Lie algebras `(L, [·, ·, ·], α)` on Mathlib's `AlternatingMap K L L (Fin 3)`,
     regularity (`Function.Bijective α`), homomorphisms/isomorphisms, Hom-Leibniz algebras, the
     canonical fundamental object Hom-Leibniz algebra on Mathlib's exterior square `⋀[K]^2 L`
     (`exteriorPower K 2 L`), 3-Hom-Lie representations `(V; ρ, β)` with the adjoint representation,
     and 3-Hom-Leibniz algebras with homomorphisms and subalgebras.
   - Provides a concrete non-abelian 4-dimensional regular 3-Hom-Lie algebra `detThreeHomLie` with
     non-identity diagonal twist `diag(a, b, c, a * b * c)` and a refutation
     `not_literal_homLeibniz_misprint` of the typographical slip in Definition 2.2.
2. **Embedding Tensors & Examples (`EmbeddingTensor.lean`)**:
   - Constructs the hemisemidirect product 3-Hom-Leibniz algebra `L ⋉_ρ V` on `L × V`
     (Proposition 2.5 forward direction), proves the sharp biconditional characterization via
     Eqs. (2.2)–(2.3), and constructs a counterexample `not_converse_hemisemidirect_rep` showing
     that Eq. (2.4) does not follow from the hemisemidirect 3-Hom-Leibniz axioms.
   - Formalizes embedding tensors `T : V →ₗ[K] L` (Definition 2.6), their graph subalgebra
     characterization in `L ⋉_ρ V` (Theorem 2.7), the induced 3-Hom-Leibniz algebra
     `(V, [·, ·, ·]_T, β)` and homomorphism `T` (Proposition 2.8), embedding tensor homomorphisms
     and functoriality (Definition 2.9, Proposition 2.10), and all five examples (Examples
     2.11–2.15).
3. **Representations and Cohomology (`Cohomology.lean`, `HigherCohomology.lean`, `TensorCoboundarySquare.lean`, `TensorCohomology.lean`, `EmbeddingTensorCohomology.lean`)**:
   - Formalizes 3-Hom-Leibniz representations `(V; l, m, r, β)` (Definition 3.1, Eqs. 3.1–3.5) and
     proves Lemma 3.2 in full (including Eqs. (3.4) and (3.5)), constructing the representation
     `(L; l_T, m_T, r_T, α)` of `(V, [·, ·, ·]_T, β)` on `L`.
   - Defines `C¹_{3HLei}`, `C²_{3HLei}`, `C^n_{3HLei}`, `TensorCochainN`, the coboundary operators
     `δ` (`coboundary1`, `tensorCoboundaryN`) and `δ_T` (`coboundary0`, `coboundary1`,
     `coboundaryN`), and the degree-`0` cochain module `C⁰_T(V, L) = ⋀[K]^2 L^α` with operator
     `℘(a, b)`.
   - Proves Proposition 3.3 (`δ_T(℘(a, b)) = 0` and `δ_T ∘ δ_T = 0` on `C⁰_T → C¹_T → C²_T`),
     constructs `Z¹_T(V, L)`, `B¹_T(V, L)`, and `H¹_T(V, L) = Z¹_T(V, L) / B¹_T(V, L)`, and
     proves `δ ∘ δ = 0` and `δ_T ∘ δ_T = 0` in all degrees `n ≥ 1`, yielding the cohomology groups
     `H^n_{3HLei}(L, V)` and `H^n_T(V, L)` for every `n ≥ 1` (canonically matching `Cohomology1` at
     `n = 1`).
4. **Linear Deformations (`Deformation.lean`)**:
   - Formalizes linear deformations `T_t = T + t • I` (Definition 4.1), proves the full
     equivalence with Eqs. (4.1)–(4.4) over any field of characteristic `0`, deduces that `I` is
     an embedding tensor and a `1`-cocycle in `Z¹_T(V, L)` (Proposition 4.2), formalizes
     equivalence of linear deformations and conditions (1)–(3) (Definition 4.3), proves Theorem 4.4
     (`cohomologyClass1_eq_of_equivalent`), and verifies joint non-vacuity (including distinct
     nonzero deformations `I₁ ≠ I₂`) on `detThreeHomLie`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Def. 2.1 & Eq. (2.1) (lines 138–152) | `Defs.lean` | `ThreeHomLieAlgebra`, `ThreeHomLieAlgebra.IsRegular`, `ThreeHomLieHom`, `ThreeHomLieEquiv` |
| Sec. 2, Def. 2.2 (lines 154–163) | `Defs.lean`, `Witnesses.lean` | `HomLeibnizAlgebra`, `not_literal_homLeibniz_misprint` |
| Sec. 2, Fundamental objects `⋀² L` (lines 165–170) | `Defs.lean` | `ThreeHomLieAlgebra.fundamentalBracket`, `ThreeHomLieAlgebra.fundamentalTwist`, `ThreeHomLieAlgebra.fundamentalHomLeibniz` |
| Sec. 2, Def. 2.3 & Eqs. (2.2)–(2.4), Adjoint rep (lines 172–186) | `Defs.lean` | `ThreeHomLieRep`, `ThreeHomLieRep.IsRegular`, `ThreeHomLieAlgebra.adjointRep` |
| Sec. 2, Def. 2.4 & Eq. (2.5) (lines 188–195) | `Defs.lean` | `ThreeHomLeibnizAlgebra`, `ThreeHomLeibnizHom`, `ThreeHomLeibnizSubalgebra`, `ThreeHomLieAlgebra.toThreeHomLeibnizAlgebra` |
| Sec. 2, Prop. 2.5 (lines 197–225) | `EmbeddingTensor.lean` | `ThreeHomLieRep.hemisemidirect`, `hemisemidirect_isThreeHomLeibniz_iff`, `not_converse_hemisemidirect_rep` |
| Sec. 2, Def. 2.6 & Eqs. (2.6)–(2.7) (lines 228–236) | `EmbeddingTensor.lean` | `EmbeddingTensor`, `IsEmbeddingTensor` |
| Sec. 2, Thm. 2.7 (lines 240–254) | `EmbeddingTensor.lean` | `graphSubmodule`, `isEmbeddingTensor_iff_graph_isSubalgebra` |
| Sec. 2, Prop. 2.8 & Eq. (2.8) (lines 261–286) | `EmbeddingTensor.lean` | `EmbeddingTensor.inducedThreeHomLeibniz`, `EmbeddingTensor.toThreeHomLeibnizHom` |
| Sec. 2, Def. 2.9 & Prop. 2.10 (lines 288–322) | `EmbeddingTensor.lean` | `EmbeddingTensorHom`, `EmbeddingTensorEquiv`, `EmbeddingTensorHom.toThreeHomLeibnizHom` |
| Sec. 2, Examples 2.11–2.15 (lines 326–356) | `EmbeddingTensor.lean` | `EmbeddingTensor.idAdjoint`, `EmbeddingTensor.ofSquareZeroDerivation`, `EmbeddingTensor.ofStrongCondition`, `ThreeHomLieAlgebra.piAdjointRep`, `EmbeddingTensor.sumPiAdjoint`, `EmbeddingTensor.projPiAdjoint` |
| Sec. 3, Def. 3.1 & Eqs. (3.1)–(3.5) (lines 371–397) | `Cohomology.lean` | `ThreeHomLeibnizRep` |
| Sec. 3, Cochains, `δ² = 0`, & `H^n_{3HLei}` (lines 399–419) | `Cohomology.lean`, `HigherCohomology.lean`, `TensorCohomology.lean` | `Cochain1`, `Cochain2`, `CochainN`, `TensorCochainN`, `tensorCoboundaryN`, `tensorCoboundaryN_comp_tensorCoboundaryN`, `TensorCohomologyN`, `not_coboundary1_alternating_general` |
| Sec. 3, Lemma 3.2 (lines 422–483) | `Cohomology.lean` | `EmbeddingTensor.repLeft`, `EmbeddingTensor.repMid`, `EmbeddingTensor.repRight`, `EmbeddingTensor.inducedRep` |
| Sec. 3, `δ_T`, `C⁰_T`, `℘(a, b)` & Prop. 3.3 (lines 487–534) | `Cohomology.lean` | `EmbeddingTensor.Cochain0`, `EmbeddingTensor.wp`, `EmbeddingTensor.coboundary0`, `EmbeddingTensor.coboundary1`, `EmbeddingTensor.coboundary1_wp_eq_zero`, `EmbeddingTensor.coboundary1_comp_coboundary0`, `EmbeddingTensor.Cohomology1` |
| Sec. 3, Higher cohomology `C^n_T`, `δ_T² = 0`, `H^n_T(V, L)` (lines 487–496, 539–543) | `EmbeddingTensorCohomology.lean` | `EmbeddingTensor.CochainN`, `EmbeddingTensor.coboundaryN`, `EmbeddingTensor.coboundaryN_comp_coboundaryN`, `EmbeddingTensor.CocyclesN`, `EmbeddingTensor.CoboundariesN`, `EmbeddingTensor.CohomologyN`, `EmbeddingTensor.cohomologyNZeroEquiv` |
| Sec. 4, Def. 4.1 & Eqs. (4.1)–(4.4) (lines 552–578) | `Deformation.lean` | `EmbeddingTensor.IsLinearDeformation`, `EmbeddingTensor.isLinearDeformation_iff`, `EmbeddingTensor.IsLinearDeformation.toEmbeddingTensor` |
| Sec. 4, Prop. 4.2 (lines 580–587) | `Deformation.lean` | `EmbeddingTensor.IsLinearDeformation.infinitesimal_mem_cocycles1`, `EmbeddingTensor.IsLinearDeformation.infinitesimalCocycle` |
| Sec. 4, Def. 4.3 & Conditions (1)–(3) (lines 590–606) | `Deformation.lean` | `EmbeddingTensor.AreEquivalentDeformations`, `EmbeddingTensor.areEquivalentDeformations_iff_conditions` |
| Sec. 4, Thm. 4.4 (lines 609–620) | `Deformation.lean` | `EmbeddingTensor.cohomologyClass1_eq_of_equivalent`, `EmbeddingTensor.detThreeHomLie_equivalent_deformations_witness`, `EmbeddingTensor.detThreeHomLie_distinct_deformations_witness` |
