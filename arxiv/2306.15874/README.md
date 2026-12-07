# Extending Structures of Rota–Baxter Lie Algebras (`arXiv:2306.15874v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiao-song Peng and Yi Zhang, *"Extending structures of Rota-Baxter Lie algebras"* (`arXiv:2306.15874v1`, `main.tex`).

All definitions, intermediate lemmas, propositions, theorems, corollaries, and concrete non-abelian witnesses are proved with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems. Verified source discrepancies where literal printed equations require minor repair are logged under `## Formalization Notes` below together with formal counterexample theorems proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Extending structures of Rota-Baxter Lie algebras*
- **Author(s)**: Xiao-song Peng, Yi Zhang
- **Copyright**: Copyright © 2023 Xiao-song Peng, Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.15874 (`arXiv:2306.15874v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Dependencies

- **Namespace isolation**: Every paper-specific declaration lives strictly inside `namespace Papers.arxiv_2306_15874`.
- **Shared mathematical foundations**:
  - `PaperLib.Algebra.Lie.RotaBaxter`: weighted Rota–Baxter Lie operators (`LieAlgebra.IsRotaBaxterLieOperator`), conjugation, morphisms and equivalences (`RotaBaxterLieHom`, `RotaBaxterLieEquiv`), Rota–Baxter closed subalgebras and quotient ideals, left/right Rota–Baxter Lie modules (`IsLeftRotaBaxterModule`, `IsRightRotaBaxterModule`), matched pairs (`IsMatchedPair`, `IsRotaBaxterMatchedPair`), and concrete operators on `TauCeti.LieAlgebra.AffineLine`.
  - `PaperLib.LinearAlgebra.Dimension.CorankOne`: universe-polymorphic codimension-1 / corank-1 dimension utilities (with `Papers.arxiv_2306_15874.IsCorankOne` defined in `FlagExtensions.lean`).
  - `TauCeti` & `Mathlib`: Lie algebras, submodules, quotients, `TauCeti.LieAlgebra.AffineLine`, `TauCeti.heisenberg`, and `TauCeti.upperTriangular` / `TauCeti.strictLowerTriangular` inside $\mathfrak{gl}_2(\mathbb{Q})$.

## Module Structure & Source Coverage

| Module | Source section | Key formalized results |
| :--- | :--- | :--- |
| [`UnifiedProduct.lean`](Papers/arxiv_2306_15874/UnifiedProduct.lean) | Section 2 (`main.tex:252–480`) | `ExtendingMaps`, `UnifiedProductCore`, `IsExtendingStructure`, characterization `isUnifiedProduct_iff_isExtendingStructure` (Theorem 2.9), right Rota–Baxter module remark (`isRightRotaBaxterModule_of_isExtendingStructure`), canonical inclusion `inlRotaBaxterHom`, and counterexample `swapDiagExtendingMaps_printed_lhs_holds_not_extending`. |
| [`Extensions.lean`](Papers/arxiv_2306_15874/Extensions.lean) | Section 2 (`main.tex:296–328, 482–534`) | `Stabilizes`, `Costabilizes`, equivalence and cohomology relations (Definition 2.6), `Extd`, `ExtdPrime`, quotient surjection `extdPrimeToExtd_surjective`, unified-product isomorphism theorems (Theorem 2.11: `exists_extendingStructure_iso_of_extension`, `exists_extendingStructure_iso_of_subalgebra`, `exists_extendingStructure_iso_of_lieSubalgebra`), fixed-complement `extensionOfIsCompl` / `extendingStructureOfIsCompl`, and `AffineLine ℚ` witness. |
| [`Classification.lean`](Papers/arxiv_2306_15874/Classification.lean) | Section 2 (`main.tex:536–631`) | `IsUnifiedProductHomPair` and stabilizing morphism bijection `stabilizingRotaBaxterLieHomEquivPair` (Lemma 2.13), `ExtendingStructureEquiv` (Definition 2.14), `H2RBLie`, classification bijection `h2RBLieEquivExtd` (Theorem 2.15), cohomologous variant `h2CohomEquivExtdPrime`, quotient surjection `h2CohomToH2RBLie_surjective`, and strictness witness `affineLine_h2CohomToH2RBLie_not_injective`. |
| [`CrossedProducts.lean`](Papers/arxiv_2306_15874/CrossedProducts.lean) | Section 3.1 (`main.tex:633–695`) | `crossedExtendingMaps`, `IsCrossedSystem`, `isExtendingStructure_crossedExtendingMaps_iff`, `CrossedProduct`, ideal property `crossedInlIdeal`, Corollary 3.2 (`cor_crossed_complement`, `cor_crossed_quotient`), `NonAbelianRBExtension` equivalence (`exists_crossedSystem_equiv_of_nonAbelianExtension`), counterexample `swapDiag_crossedConditions_not_extending`, and witnesses on `TauCeti.heisenberg ℚ` and `AffineLine ℚ`. |
| [`MatchedPairs.lean`](Papers/arxiv_2306_15874/MatchedPairs.lean) | Section 3.2 (`main.tex:696–728`) | `bicrossedExtendingMaps`, `isExtendingStructure_bicrossedExtendingMaps_iff`, `RotaBaxterMatchedPair`, `BicrossedProduct`, factorization equivalence `exists_bicrossedProduct_equiv_of_factorizesThrough` (`[LS23, Proposition 3.14]`), embedding `factorizationClassesToH2RBLie` (Problem 3.7), and non-abelian $\mathfrak{gl}_2(\mathbb{Q})$ witness `gl2MatchedPair`. |
| [`FlagExtensions.lean`](Papers/arxiv_2306_15874/FlagExtensions.lean) | Section 4 (`main.tex:729–803`) | `HasCodimOneIn`, `IsCorankOne`, `IsFlagExtendingStructure`, recursive composition `isFlagExtendingStructure_trans`, `IsTwistedDerivation`, `IsExtendedDerivation`, `ExtendedDerivation`, `extendingStructureEquivExtendedDerivation`, `ExtendedDerivationEquiv`, classification `extdEquivExDerQuotient` (plus `OfFinrankOne` / `OfHasCodimOneIn` / `OfIsCorankOne`), and 3-dimensional `AffineLine ℚ` witness `affineLineWitness_threeDim_flag_extension`. |

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2306.15874v1`, Xiao-song Peng and Yi Zhang, *Extending structures of Rota-Baxter Lie algebras*). Counterexample theorems referenced here are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Left-hand side of the Rota–Baxter Lie identity (`main.tex:259`)

- **Compiled statement**: In Definition 2.1 (`main.tex:259`), the defining identity for a Rota–Baxter Lie operator $P$ of weight $\lambda$ is printed as
  $$P[g, h] = P([P(g), h] + [g, P(h)] + \lambda [g, h]),$$
  rather than $[P(g), P(h)] = P([P(g), h] + [g, P(h)] + \lambda [g, h])$. Elsewhere in the same paper—Equation (2) at `main.tex:213` and the proof of Theorem 2.9 at `main.tex:416`—the intended bracket $[P(g), P(h)]$ on the left-hand side is used.
- **Discrepancy and counterexample**: On the non-abelian $2$-dimensional Lie algebra `TauCeti.LieAlgebra.AffineLine ℚ`, the diagonal-swap operator `TauCeti.LieAlgebra.AffineLine.swapDiagOp ℚ` (defined by $(a, b) \mapsto (b, b)$) satisfies the printed relation $P[u, v] = P([P u, v] + [u, P v])$ at weight $\lambda = 0$ identically (`TauCeti.LieAlgebra.AffineLine.swapDiagOp_apply_lie_eq`), while failing the Rota–Baxter Lie identity (`TauCeti.LieAlgebra.AffineLine.not_isRotaBaxterLieOperator_swapDiagOp`). Moreover, `TauCeti.LieAlgebra.AffineLine.skewProjOp_apply_lie_ne` shows that even for a genuine weight-$(-1)$ Rota–Baxter Lie operator, the printed left-hand side $P[x, y]$ need not equal $P([P x, y] + [x, P y] - [x, y])$. In `UnifiedProduct.lean`, `Papers.arxiv_2306_15874.swapDiagExtendingMaps_printed_lhs_holds_not_extending` further witnesses an extending datum on `AffineLine ℚ` whose unified bracket satisfies the Lie algebra axioms and whose operator satisfies the printed $P[u, v]$ identity at weight $\lambda = 0$, while failing `IsExtendingStructure` (condition `(k)` of Theorem 2.9).
- **Resolution**: Throughout `PaperLib.Algebra.Lie.RotaBaxter` and `Papers/arxiv_2306_15874/`, Rota–Baxter Lie operators are defined by the standard identity `LieAlgebra.IsRotaBaxterLieOperator`, matching Equation (2) (`main.tex:213`) and the proof at `main.tex:416`.

### 2. Omitted Rota–Baxter Lie condition on $(V, P_2)$ in crossed systems (`main.tex:640`)

- **Compiled statement**: In Section 3.1 (`main.tex:640`), the characterization of crossed-product extending structures states that when $\triangleleft = 0$, an extending datum $(\triangleright, f, \{-,-\})$ is a Rota–Baxter Lie extending structure if and only if $(V, \{-,-\}, P_2)$ is a Lie algebra satisfying the six displayed compatibility equations (`main.tex:642–652`), without listing the requirement that $P_2$ is a Rota–Baxter Lie operator of weight $\lambda$ on $(V, \{-,-\})$ (which is subsequently included in the definition of a crossed system at `main.tex:655`).
- **Discrepancy and counterexample**: Because `main.tex:640` imposes no condition linking $P_2$ and $\{-,-\}$ when $\triangleleft = 0$, $\triangleright = 0$, $f = 0$, and $P_1 = 0$, the six displayed equations hold vacuously for any linear endomorphism $P_2$ on a Lie algebra $(V, \{-,-\})$ even when $P_2$ violates the Rota–Baxter Lie identity. In `CrossedProducts.lean`, `Papers.arxiv_2306_15874.swapDiag_crossedConditions_not_extending` proves this explicitly using `(V, P_2) = (TauCeti.LieAlgebra.AffineLine ℚ, TauCeti.LieAlgebra.AffineLine.swapDiagOp ℚ)` at weight $\lambda = 0$: it satisfies all six displayed equations (`main.tex:642–652`, formalized as `IsCrossedSystemConditions`) and the Lie algebra axioms on $V$, yet fails `IsExtendingStructure` (and hence `IsUnifiedProduct` via `isUnifiedProduct_iff_isExtendingStructure`).
- **Resolution**: `Papers.arxiv_2306_15874.IsCrossedSystem` and `Papers.arxiv_2306_15874.isExtendingStructure_crossedExtendingMaps_iff` include `LieAlgebra.IsRotaBaxterLieOperator lam P2` alongside the six compatibility equations, aligning `main.tex:640` with `main.tex:655` and Theorem 2.9.

### 3. Minor typographical and cross-reference notes

- **`main.tex:384` (Theorem 2.9, condition `(h)`)**: Prints `\plie([\lie, P_1(y)])` in place of `\plie([g, P_1(y)])`; the proof (`main.tex:433`) uses `[g, P_1(y)]`, formalized as `P_g ⁅a, Ω.P1 y⁆` in `IsRotaBaxterExtendingCompatibility`.
- **`main.tex:425, 428` (proof of Theorem 2.9)**: Prints `P_2(y) \trir \plie(y)` in place of `P_2(y) \trir \plie(g)` in intermediate steps (corrected at `main.tex:433`).
- **`main.tex:470` (Remark 2.10 after Theorem 2.9)**: Cites `(k)` together with `(b)` for the right Rota–Baxter module structure on `(V, P_2)`; the identity establishing this property is condition `(i)` (`Papers.arxiv_2306_15874.isRightRotaBaxterModule_of_isExtendingStructure` derives it from `cond2` and `cond9`).
- **`main.tex:521` (proof of Theorem 2.11)**: Prints `\plie(x) + P_1(x)` in place of `\plie(g) + P_1(x)`.
- **`main.tex:645`**: Missing closing parenthesis in `f(x, \{y, z\}`.
- **`main.tex:694`**: Omits $P_1$ from the crossed system quadruple under the omission convention (`main.tex:636`); in `Papers.arxiv_2306_15874.exists_crossedSystem_equiv_of_nonAbelianExtension`, the full `CrossedSystem` structure retains `P1` in general (as $P_1$ need not vanish unless the chosen complement $V$ is invariant under $P_{\mathfrak{k}}$).
- **`main.tex:710`**: In the definition of a matched pair of Rota–Baxter Lie algebras, `\tril : V \otimes \lie \to V` stands for `\mathfrak{h} \otimes \lie \to \mathfrak{h}`.
- **`main.tex:790`**: Prints `g \in g` in place of `g \in \lie`.
