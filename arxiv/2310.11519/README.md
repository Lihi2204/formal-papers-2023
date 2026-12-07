# Formalization of `arXiv:2310.11519v4` (*On some counterparts of Rickart $*$-algebras*)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Farhodjon Arzikulov and Utkirbek Khakimov, *"On some counterparts of Rickart $*$-algebras"* (`arXiv:2310.11519v4`; compiled source in `main.tex`).

## Scope

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2310_11519`.
- **Formalization notes & Repairs**: Several statements in `arXiv:2310.11519v4` require side conditions or refinements under literal reading (grammatical ambiguity in Theorem 2.2 (source label `1.2`), missing Condition (B) in Lemma 2.4 (source label `1.41`), vacuous `N² ≠ {0}` in Lemma 2.4 / Theorem 2.5 (source label `1.4`) / Theorem 2.11 (source label `2`), heterogeneous `ℝ`/`ℂ`/`ℍ[ℝ]` Wedderburn blocks in real Theorem 2.10 (source label `2.7`), omitted non-split `S ≃ₐ[ℝ] ℂ` branch in real Theorem 2.11, `ℬ₂` typo in Remark 2.7, universal Condition (B) failures on concrete examples, and vacuity of `indecomposable` under universal Condition (B) in complex Theorem 2.11). See `## Formalization Notes` for all compiling counterexamples and amended formulations.
- **Source coverage**:
  - Core definitions (`innerQuadAnn`, `sqSet`, `cubeSet`, `peirceCorner`, Condition (A), universal and existential Condition (B), almost inner RJ-algebras);
  - Examples 1–4 (generalized to non-unital `NormSymAlg` as well as unital `SymAlg`, `2k × 2k` real matrix subalgebras, `TrivSqZeroExt F (Fin n → F)`, `MulOpposite` invariance) and Remark 2.7 on 4D decompositions (`𝒜₁ = ℬ₁ ⊕ ℬ₂`, `𝒜₂ = As₄¹⁹`, `𝒞₁`, `𝒞₂`);
  - Nilpotent theory (`lemma_1_0`, `theorem_1_2`, `theorem_1_3`, `lemma_2_71`, `lemma_1_1`);
  - Real and complex semisimple and Wedderburn–Malcev classification (`matrix_not_isAlmostInnerRickart`, `semisimple_almostInnerRickart_classification_real`, `semisimple_almostInnerRickart_classification_complex`, `theorem_2_7_real`, `theorem_2_7_complex`, `proposition_333`, `remark_1027_*`);
  - Low-dimensional semisimple Levi characterizations (`lemma_1_41`, `theorem_1_4_*`, `theorem_2_*`, `theorem_2_decomposable_of_conditionB`, `remark_1007`);
  - Complete complex 2D and 3D tables (`table1_complex`, `table2_complex`) and concrete Jordan-isomorphic non-isomorphic pairs (`𝒜₂²`/`𝒜₂³`, `𝒜₃⁴`/`𝒜₃⁶`, `As₄¹⁹`/`As₄²⁰`);
  - Concrete counterexamples and joint non-vacuity witnesses (`ErrataWitnesses.lean`).
- **Note on `𝒜₄⁸` and `𝒜₄⁹`**: Example 4 (`main.tex` L158–163) cites four-dimensional algebras `𝒜₄⁸` and `𝒜₄⁹` from an external reference `[RRB]` without reproducing their multiplication tables in `main.tex`; the remaining three pairs tabulated or defined in the source (`𝒜₂²`/`𝒜₂³`, `𝒜₃⁴`/`𝒜₃⁶`, `As₄¹⁹`/`As₄²⁰`) together with the general opposite-algebra Jordan isomorphism (`normSymMulOppositeEquiv`, `symAlgMulOppositeEquiv`) and Condition (A)/(B) invariance (`isAlmostInnerRickart_nonUnital_mulOpposite_iff`, `satisfiesConditionB_nonUnital_mulOpposite_iff`) are proved in full.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2310_11519/Defs.lean` | Core definitions, Condition (A)/(B), almost inner RJ-algebras (Definition 2.6) |
| `Papers/arxiv_2310_11519/NilpotentTheory.lean` | Lemma 2.1 (`1.0`), Theorems 2.2–2.3 (`1.2`–`1.3`), Lemma 2.8 (`2.71`), Lemma 2.9 (`1.1`), polarization |
| `Papers/arxiv_2310_11519/Classification.lean` | Matrix obstructions, Theorem 2.10 (`2.7`, `ℝ`/`ℂ`), Proposition 2.13 (`333`), Remark 2.14 (inner RJ) |
| `Papers/arxiv_2310_11519/LowDimSemisimple.lean` | Lemma 2.4 (`1.41`), Theorem 2.5 (`1.4`), forward Theorem 2.11 (`2`, `ℝ`/`ℂ`), decomposability, Remark 2.12 (Peirce) |
| `Papers/arxiv_2310_11519/LowDimConverse.lean` | Converse Theorem 2.11 (`2`, `Case 1` and `Case 2`) and Peirce annihilator symmetry |
| `Papers/arxiv_2310_11519/LowDimTables.lean` | Tables 1 & 2 (`𝒜₂¹`–`𝒜₂⁴`, `𝒜₃¹`–`𝒜₃¹²`) on `LinearMap.BilinAlg`, `As₄¹⁹`, Jordan pairs |
| `Papers/arxiv_2310_11519/Examples.lean` | Examples 1–4 (`NormSymAlg`/`SymAlg`, `2k × 2k` matrices, `TrivSqZeroExt`, `MulOpposite`) |
| `Papers/arxiv_2310_11519/Remark4D.lean` | Remark 2.7: 4D decomposable (`𝒜₁ = ℬ₁ ⊕ ℬ₂`) and indecomposable (`TableAs419`, `𝒞₁`, `𝒞₂`) algebras |
| `Papers/arxiv_2310_11519/ErrataWitnesses.lean` | Counterexamples & joint witnesses (`ZeroMul`, `Counterexample141`, `DualNumber`, `ℍ[ℝ]`) |

## Formalization Notes

The notes below record statements in `main.tex` (`arXiv:2310.11519v4`) that require side conditions or refinements when interpreted literally under the paper's standing assumptions, together with compiling Lean counterexamples and amended formulations. Compiled LaTeX theorem numbers are given alongside the source `.tex` label identifiers used in Lean declaration names.

### 1. Theorem 2.2 (source label `1.2`; `main.tex` L181–208)

- **Source statement**: Theorem 2.2 (source label `1.2`) asserts that *"A nilpotent associative algebra that has no nilpotent elements with a nonzero square root is an almost inner Rickart algebra."* In English grammar this can be read either as forbidding nonzero nilpotent elements `a ≠ 0` with a square root, or literally as forbidding any nilpotent element `a` (including `a = 0`) with a nonzero square root `b ≠ 0` such that `b² = a`.
- **Counterexample under literal zero-nilpotent-element reading**: In the one-dimensional zero-multiplication algebra `ZeroMul F` (`F` any field, `x * y = 0`), `A` is nilpotent and almost inner Rickart (`isAlmostInnerRickart_zeroMul`), yet `a = 0` is nilpotent and admits the nonzero square root `b = ZeroMul.ofAdd 1 ≠ 0` with `b * b = 0` (`exists_nilpotent_nonzero_sq_root_zeroMul` in `Papers/arxiv_2310_11519/ErrataWitnesses.lean`).
- **Repair formalized**: `eq_zero_of_no_nonzero_elem_sq_root` and `theorem_1_2` (`Papers/arxiv_2310_11519/NilpotentTheory.lean`) formulate the intended non-existence of a nonzero square element (`IsElemNilpotent (b * b) → b * b = 0`), matching the converse characterization in Theorem 2.3 (source label `1.3`, `theorem_1_3`: `IsAlmostInnerRickart ⊥ ⊤ ↔ ∀ a, a * a = 0`).

### 2. Universal vs. Existential Condition (B) and Lemma 2.4 (source label `1.41`; `main.tex` L238–317, L493–522)

- **Source statement**: Condition (B) (`main.tex` L498–500) requires that *every* idempotent `e ∈ A` satisfying `^{\perp_q}{x} ∩ (S² ∪ N²) = e A e ∩ (S² ∪ N²)` must belong to `S`, and Lemma 2.4 (source label `1.41`, `main.tex` L238–248) omits Condition (B) and assumes `N² ≠ {0}` together with `S` one-dimensional simple and `N` commutative nilpotent of cube `0` (`N³ = {0}`).
- **Counterexamples**:
  1. In the two-dimensional algebra `TableA22 F` (`𝒜₂²`, with `e₁² = e₁`, `e₁ n₁ = n₁`, `n₁ e₁ = 0`, `n₁² = 0`), Condition (A) holds via idempotents in `S = F e₁` (`tableOneIdem2D_properties`), so existential Condition (B) holds; however, at `x = e₁`, the idempotent `e' = e₁ + n₁ ∉ S` also satisfies the Condition (A) equation, so literal universal Condition (B) fails (`not_satisfiesConditionB_tableA22` in `Papers/arxiv_2310_11519/LowDimTables.lean`, `tableA22_separates_conditionB` in `Papers/arxiv_2310_11519/ErrataWitnesses.lean`).
  2. In the four-dimensional real algebra `Counterexample141` (`LinearMap.BilinAlg mulC141`, with `p² = p`, `p n₁ = n₁ p = n₁`, `n₁² = n₂`, `p n₂ = n₂ p = n₂`, `p n₃ = n₃`, `n₃ p = 0`), all hypotheses of literal Lemma 2.4 and forward Theorem 2.5 hold (`isSimpleOneDimAlg_c141S`, `isTwoSided_c141N`, `isCommSubalg_c141N`, `isNilpotentSubalg_c141N`, `exists_sq_ne_zero_c141N`, `cube_eq_zero_c141N`, `isAlmostInnerRickart_c141`), yet at `x = n₁` the only witnessing idempotent is `p + n₃ ∉ S`, and condition `(1.3)` fails for every nonzero idempotent (`not_satisfiesExistentialConditionB_c141`, `not_satisfiesConditionB_c141`, `forall_idempotent_ne_zero_not_anticomm_c141N`, bundled in `counterexample141_refutes_literal_lemma_1_41_and_thm_1_4` in `Papers/arxiv_2310_11519/ErrataWitnesses.lean`).
- **Incompatibility of `N² ≠ {0}` in Theorem 2.5 (source label `1.4`) and Theorem 2.11 (source label `2`; `main.tex` L238–444, L606–1005)**: Under existential Condition (B) (`SatisfiesExistentialConditionB S N`, in particular under `IsAlmostInnerRickart S N` + `SatisfiesConditionB S N`), if `S` is one-dimensional simple (or two-dimensional split semisimple `F p₁ ⊕ F p₂`) and `N` is a commutative two-sided nilpotent ideal over a field of characteristic `≠ 2, 3`, then necessarily `x * y = 0` for all `x, y ∈ N` (`not_exists_sq_ne_zero_of_dim_one_comm_nilradical`, `theorem_2_not_sq_ne_zero` in `Papers/arxiv_2310_11519/LowDimSemisimple.lean`). Thus the `N² ≠ {0}` hypothesis in Lemma 2.4 and in the forward directions of Theorem 2.5 and Theorem 2.11 makes those forward hypotheses vacuously incompatible; dropping `N² ≠ {0}` yields non-vacuous characterizations (`lemma_1_41`, `theorem_1_4_forward`, `theorem_2_forward_split`, `theorem_2_forward_complex_of_existentialConditionB`, `theorem_2_forward_real`).

### 3. Non-Split `S ≃ₐ[ℝ] ℂ` Branch in Real Theorem 2.11 (source label `2`; `main.tex` L606–613)

- **Source statement**: Theorem 2.11 (source label `2`, `main.tex` L607–613) states that over `ℝ` or `ℂ`, an indecomposable finite-dimensional almost inner Rickart algebra satisfying Condition (B) with two-dimensional semisimple `S` and commutative nilpotent radical `N` splits as `S = ℝ p₁ ⊕ ℝ p₂` for two orthogonal nonzero idempotents `p₁, p₂`.
- **Counterexample**: The four-dimensional real algebra `DualNumber ℂ` (`ℂ[ε]`) is finite-dimensional (`finrank_complexDual = 4`), indecomposable into nontrivial complementary two-sided ideals (`indecomposable_complexDual`), satisfies Condition (A) and universal Condition (B) (`isAlmostInnerRickart_complexDual`, `satisfiesConditionB_complexDual`), and has two-dimensional semisimple Levi subalgebra `S ≃ ℂ` (`finrank_complexDualS = 2`, `isSemisimpleNonUnitalRing_complexDualS`) and commutative nilradical `N ≃ ℂ` (`N² = 0`), yet `S` contains no pair of nonzero orthogonal idempotents (`no_nonzero_orthogonal_idempotents_complexDualS`, bundled in `complexDual_refutes_literal_real_thm_2` in `Papers/arxiv_2310_11519/ErrataWitnesses.lean`).
- **Repair formalized**: `theorem_2_forward_complex` and `theorem_2_forward_complex_of_existentialConditionB` handle the complex case, while `theorem_2_forward_real` (`Papers/arxiv_2310_11519/LowDimSemisimple.lean`) proves the exact dichotomy over `ℝ` with `N² = 0` in both branches: either `↥S ≃ₐ[ℝ] ℂ` (with `∀ x ∈ N, ∀ y ∈ N, x * y = 0`) or `S` splits via two nonzero orthogonal idempotents `p₁, p₂ ∈ S`.

### 4. Remark 2.7 (4D Decomposition Remark) Typo (`ℬ₂`), `N² = 0`, and Universal Condition (B) Failures (`main.tex` L463–491, L1050–1140)

- **Typo in `ℬ₂` (`main.tex` L475 vs. L470)**: In defining `𝒜₁`, `main.tex` L470 sets `n₂ e₂ = n₂` (with `e₂ n₂ = 0`), whereas L475 prints `ℬ₂ = span{e₂, n₂}` with `e₂² = e₂, e₂ n₂ = n₂` instead of `n₂ e₂ = n₂`, which would prevent `𝒜₁ = ℬ₁ ⊕ ℬ₂` as an algebra direct sum. `Remark4D.lean` uses `n₂ e₂ = n₂` in `remarkA1B2` so `remarkA1ProdEquiv : RemarkA1 F ≃ₙₐ[F] ↥(remarkA1B1 F) × ↥(remarkA1B2 F)` holds cleanly.
- **`N² = 0` and universal Condition (B) failures**:
  1. In `Remark4D.lean`, all four subalgebras `ℬ₁, ℬ₂` (of `𝒜₁ = RemarkA1 F`) and `𝒞₁, 𝒞₂` (of `𝒜₂ = TableAs419 F = As₄¹⁹`) satisfy `N² = 0` (contradicting literal `N² ≠ {0}` in Theorem 2.5 (source label `1.4`), as explained in §2) and satisfy existential Condition (B) (`SatisfiesExistentialConditionB`) as well as `IsCompl`, `IsSimpleOneDimAlg`, `IsTwoSided`, `IsCommSubalg`, `IsNilpotentSubalg`, and `IsPeirce14Basis`; however, **all six** algebras/subalgebras `𝒜₁, ℬ₁, ℬ₂, 𝒜₂, 𝒞₁, 𝒞₂` fail universal `SatisfiesConditionB` (`remarkA1_properties`, `tableAs419_decomp_properties`, `not_satisfiesConditionB_tableAs419`).
  2. In `LowDimTables.lean`, the low-dimensional Table 1/2 algebras `TableA22 F` (`𝒜₂²`), `TableA23 F` (`𝒜₂³`), and `TableA37 F` (`𝒜₃⁷`, cited as matching Theorem 2.11 (source label `2`)) likewise satisfy Condition (A) and `SatisfiesExistentialConditionB` (and `TableA37 F` satisfies both `IsPeirce2Case1Basis` and `IsPeirce2Case2Basis`), while failing universal `SatisfiesConditionB` (`not_satisfiesConditionB_tableA22`, `not_satisfiesConditionB_tableA23`, `not_satisfiesConditionB_tableA37`).

### 5. Complex Theorem 2.11 (source label `2`) `indecomposable` + Universal Condition (B) Vacuity (`main.tex` L606–651)

- **Source statement**: Theorem 2.11 (source label `2`, `main.tex` L607–613) assumes an **indecomposable** finite-dimensional associative algebra `A = S ⊕ N` over `ℂ` satisfying Condition (A), universal Condition (B), two-dimensional semisimple `S`, commutative nilpotent `N`, and `N² ≠ {0}`.
- **Vacuity of `indecomposable` under universal Condition (B)**: Even after dropping `N² ≠ {0}`, universal `SatisfiesConditionB S N` in the split case `S = F p₁ ⊕ F p₂` (`char ≠ 2, 3`) forces `p₁ a = p₁ a p₁ = a p₁` for every `a ∈ N` (`p₁ + (p₁ a - p₁ a p₁)` is otherwise an idempotent outside `S` sharing the Condition (A) equation at `p₁ + p₂`). Hence `A` automatically decomposes as `I ⊕ J` for nontrivial complementary two-sided ideals `I = {z | p₁ z = z ∧ z p₁ = z}` (`p₁ ∈ I`) and `J = {z | p₁ z = 0 ∧ z p₁ = 0}` (`p₂ ∈ J`), formalized in `theorem_2_decomposable_of_conditionB` (`Papers/arxiv_2310_11519/LowDimSemisimple.lean`). Consequently, over `ℂ`, literal `main.tex` Theorem 2.11 remains vacuously unsatisfiable if both `indecomposable` and universal `SatisfiesConditionB` are retained.
- **Repairs and witnesses formalized**:
  - `theorem_2_forward_complex` retains universal `SatisfiesConditionB` and omits `indecomposable` (jointly inhabited with nonzero nilradical by `DualNumber ℂ × ℂ`, proved in `cdProd_witness_complex_thm2` in `Papers/arxiv_2310_11519/ErrataWitnesses.lean`).
  - `theorem_2_forward_complex_of_existentialConditionB` weakens universal `SatisfiesConditionB` to `SatisfiesExistentialConditionB`, accommodating indecomposable split algebras such as `TableA37 ℂ` and `TableAs419 ℂ`.

### 6. Heterogeneous Wedderburn Blocks in Real Theorem 2.10 (source label `2.7`; `main.tex` L553–602)

- **Source statement**: Theorem 2.10 (source label `2.7`, `main.tex` L558–560) writes `𝒜 = (e₁𝔽 ⊕ e₂𝔽 ⊕ … ⊕ eₘ𝔽) ∔ Nil(𝒜)` with `𝔽 = ℝ, ℂ, ℍ`, which read literally suggests a single uniform division algebra `𝔽` across all `m` blocks.
- **Counterexample / witness**: The eight-dimensional real algebra `Thm27Witness := DualNumber ℝ × ℂ × ℍ[ℝ]` satisfies all hypotheses of real Theorem 2.10 (`2.7`) with nontrivial nilradical (`thm27Witness_properties` in `Papers/arxiv_2310_11519/ErrataWitnesses.lean`), yet its three Peirce blocks `eᵢ S eᵢ` are simultaneously isomorphic to `ℝ`, `ℂ`, and `ℍ[ℝ]` (`thm27Block1RingEquiv`, `thm27Block2RingEquiv`, `thm27Block3RingEquiv`), and its semisimple subalgebra `thm27S` cannot be isomorphic to `Fin m → 𝔽` for any single `𝔽 ∈ {ℝ, ℂ, ℍ[ℝ]}` (`thm27_not_homogeneous_blocks`).
- **Repair formalized**: `theorem_2_7_real` (`Papers/arxiv_2310_11519/Classification.lean`) formalizes the accurate heterogeneous block decomposition via `D : Fin m → Type u` where each block `D i` is isomorphic as an `ℝ`-algebra to `ℝ`, `ℂ`, or `ℍ[ℝ]`.

## Source & Attribution

- **Title**: *On some counterparts of Rickart $*$-algebras*
- **Author(s)**: Farhodjon Arzikulov, Utkirbek Khakimov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.11519 (`arXiv:2310.11519v4`); arXiv math.RA (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
