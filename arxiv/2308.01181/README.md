# On Collatz Conjecture for Binary Polynomials (`arXiv:2308.01181`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luis H. Gallardo and Olivier Rahavandrainy's preprint *On Collatz Conjecture for binary polynomials* (`arXiv:2308.01181`), built over `(ZMod 2)[X]` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

The notes below record the statement discrepancies identified during formalization of Luis H. Gallardo and Olivier Rahavandrainy, *On Collatz Conjecture for binary polynomials*, main.tex (`arXiv:2308.01181`). Each entry cites the exact compiled source location, gives a compiling counterexample in `(ZMod 2)[X]` satisfying every standing and local assumption of the paper in [`Errata.lean`](Papers/arxiv_2308_01181/Errata.lean), and states the amended theorem proved under standard Lean axioms.

---

### 1. Theorem `collatz0` and Corollary `casell=0` (`main.tex`, lines 85--90 and 166--181)

#### Source Statement
For every nonzero binary polynomial `A ∈ (ZMod 2)[X]`, the sequences of even and odd Collatz iterates are stated to be `[A_0, ..., A_{2m-2}, X^2 + X]` (or `[A_2, ..., A_{2m-2}, X^2 + X]` in Corollary `casell=0`) and `[A_1, ..., A_{2m-1}, 1]`, with `m ∈ ℕ*` (`m ≥ 1`), `A_{2m} = X^2 + X`, `A_{2m+1} = 1`, and length `ℓ_A = m + 1 ≤ 2 ^ (deg(A) - 1)`.

#### Note
The statement fails on nonzero binary polynomials in three ways:

1. **Boundary `m = 0` when `oddPart A = 1`**: For `A = 1` (`deg(1) = 0`), `A = X` (`deg(X) = 1`), or higher-degree examples such as `A = M ^ 2 + 1 = (1 + M) ^ 2` (`deg = 4`, covered in Section 3.5 as `ℓ_{M^4+1} = 1`), the odd sequence already begins at `A_1 = 1` (`ℓ_A = 1`). For `A = 1`, `2 ^ (deg(1) - 1) = 2 ^ (-1) = 1 / 2 < 1 = ℓ_1` (even under truncated natural-number subtraction it gives `1`), and for `A = X`, `2 ^ (deg(X) - 1) = 1`, so no `m ≥ 1` can satisfy `m + 1 ≤ 2 ^ (deg(A) - 1)`.
2. **Even termination index `A_{2m}` vs `A_{2m+2}`**: Whenever `1 ≤ m` (minimal with `A_{2m+1} = 1`), the preceding odd iterate `A_{2m-1}` differs from `1` and has degree at least `2`, so `A_{2m} = 1 + M * A_{2m-1}` has degree at least `4` and cannot equal `X ^ 2 + X`. The polynomial `X ^ 2 + X = 1 + M` first appears at `A_{2m+2} = 1 + M * A_{2m+1}`. At `A = M` (`deg M = 2`), `A_1 = M ≠ 1`, `A_2 = 1 + M ^ 2 = (1 + M) ^ 2 ≠ X ^ 2 + X`, `A_3 = 1`, and `A_4 = X ^ 2 + X`, so `m = 1` fails `A_{2m} = X ^ 2 + X` while `m ≥ 2` violates `m + 1 ≤ 2 ^ (deg M - 1) = 2`.

#### Counterexamples and Adjusted formulation in `Errata.lean`
- `erratum_collatz0_X`, `erratum_collatz0_one`, `erratum_collatz0_oddPart_eq_one`, `erratum_collatz0_M_sq_add_one`: concrete nonzero counterexamples at `A = X`, `A = 1` (including `(2 : ℚ) ^ (-1) < 1`), `oddPart A = 1`, and `A = M ^ 2 + 1`.
- `erratum_collatz0_M`, `collatzEvenSeq_collatzStopIdx_ne_X_sq_add_X`: counterexample at `A = M` showing no `m : ℕ` satisfies `A_{2m} = X ^ 2 + X ∧ A_{2m+1} = 1 ∧ m + 1 ≤ 2 ^ (deg M - 1)`, together with the general degree obstruction `A_{2m} ≠ X ^ 2 + X` whenever `1 ≤ collatzStopIdx A`.
- `collatz0_repaired`: taking `m := collatzStopIdx A ≥ 0` (with `1 ≤ m ↔ oddPart A ≠ 1`), `collatzOddPrefix A = [A_1, ..., A_{2m+1}]` has length `m + 1`, no duplicates, starts at `oddPart A`, and ends at `1`; `collatzEvenPrefix A = [A_2, ..., A_{2m+2}]` has length `m + 1` and ends at `X ^ 2 + X`; `A_{2k+1} = 1` for `k ≥ m`, `A_{2k} = X ^ 2 + X` for `k ≥ m + 1`, `collatzLength A = m + 1`, and whenever `1 ≤ A.natDegree`, `collatzLength A ≤ 2 ^ (deg A - 1)`.

---

### 2. Corollary `cyclic` (`main.tex`, lines 142--144)

#### Source Statement
For every nonzero binary polynomial `A` (with `m ≥ 1` from Corollary `stationnaire`), there exists a positive integer `t ≤ deg(A)` such that `A_{2(m+t)} = A_{2m}` and `A_{2(m+t)+1} = A_{2m+1}`.

#### Note
When `A = 1`, `A` is nonzero and `deg(1) = 0`, so no integer `t ≥ 1` satisfies `t ≤ deg(A)`.

#### Counterexample and Adjusted formulation in `Errata.lean`
- `erratum_cyclic_one`: verifies `1 ≠ 0`, `¬ ∃ m t, 1 ≤ m ∧ 1 ≤ t ∧ t ≤ deg 1 ∧ ...`, and explicit stabilization with period `t = 1`.
- `cyclic_repaired`: proves eventual periodicity for every `A ≠ 0` with `t = 1` (and with `1 ≤ t ≤ (oddPolyDegSet p₁).card`), and proves `1 ≤ t ≤ A.natDegree` under the additional hypothesis `1 ≤ A.natDegree`.

---

### 3. Proposition `lemmecasM2r-2v` (`main.tex`, lines 202--304)

#### Source Statement
For `u, v ≥ 1`, `r ≥ 2`, `2 * v < 2 ^ r` with `2 ^ r - 2 * v` not a power of `2`, and `A = (M ^ (2 ^ r - 2 * v) + ... + M + 1) ^ (2 ^ u)`, the stopping length `ℓ_A` is stated to equal `2 ^ u * (2 * v - 1) + 1`.

#### Note
The formula `2 ^ u * (2 * v - 1) + 1` relies on the condition `2 * v ≤ 2 ^ (r - 1)` (i.e. `2 ^ (r - 1) ≤ 2 ^ r - 2 * v < 2 ^ r`). In the proof, when `s₁ ≥ 3` (`s₁ - 1 = 2 ^ {t₂} * s₂`), the reduction passes from `r` to `r' = r - t₁ - t₂`, which fails the local hypothesis `r' ≥ 2` when `2 ^ r - 2 * v < 2 ^ (r - 1)`.

At `(r, v, u) = (4, 5, 1)`:
- All stated conditions hold: `u = 1 ≥ 1`, `v = 5 ≥ 1`, `r = 4 ≥ 2`, `2 ^ 4 - 2 * 5 = 6` is positive and not a power of `2`.
- Yet `A = (M ^ 6 + ... + M + 1) ^ 2` satisfies `collatzLength A = 3`, whereas `2 ^ 1 * (2 * 5 - 1) + 1 = 19`.

#### Counterexample and Adjusted formulation in `Errata.lean`
- `erratum_lemmecasM2r_2v`: verifies all hypotheses at `(r, v, u) = (4, 5, 1)` and proves `collatzLength ((mGeomSum 6) ^ 2) = 3 ≠ 19`.
- `lemmecasM2r_2v_repaired`: proves the stated formula `2 ^ u * (2 * v - 1) + 1` sharply under `2 * v ≤ 2 ^ (r - 1)` (also proved in `Families.lean` as `family3_even_collatzLength`), and proves the exact formula `2 ^ u * (2 ^ s - (2 ^ r - 2 * v) - 1) + 1` for all `1 ≤ 2 * v < 2 ^ r`, where `s ≥ 1` is the unique exponent satisfying `2 ^ (s - 1) ≤ 2 ^ r - 2 * v < 2 ^ s` (`family3_even_collatzLength_general`).

---

### 4. Section 3.10 Conjectures `proppartcase` and `theorempartcase` (`main.tex`, lines 504--519)

#### Source Statement
Section 3.10 considers the family `{x ^ n + x + 1 : n ≥ 2}` and defines `s` as the greatest integer such that `n - 2 ^ (s + 1) ≥ 1`. Conjecture `proppartcase` states that for every positive integer `t ≤ s - 1`, the odd sequence contains `2 ^ t` polynomials of the same degree `d_t` (in particular `deg(A_5) = deg(A_7)` and `deg(A_9) = deg(A_{11}) = deg(A_{13}) = deg(A_{15})`). Conjecture `theorempartcase` states that `ℓ_A = 2 ^ s + 1`, and the text deduces it from `proppartcase` by writing the odd prefix as `[A_1, A_3, A_5, A_7, ..., A_{2m-1}, 1]` of length `m + 1 = 1 + 1 + 2 + 2^2 + ... + 2^{s-1} + 1 = 2^s + 1`.

#### Note
1. **Boundary `n = 2` vs `n ≥ 3`**: No non-negative integer `s : ℕ` satisfies `2 - 2 ^ (s + 1) ≥ 1`, and over `ℤ` the greatest such integer is `s = -1`, which gives `2 ^ (-1) + 1 = 3 / 2 ≠ 2 = ℓ_{X^2+X+1}`. Quantifying `s : ℕ` with `2 ^ (s + 1) < n` therefore restricts `TrinomialBlockConjectureLiteral`, `TrinomialBlockConjecture`, and `TrinomialLengthConjecture` to `n ≥ 3`, while the remaining `n = 2` case `collatzLength (X ^ 2 + X + 1) = 2` is proved unconditionally in `trinomial_two_collatzLength`.
2. **Literal `proppartcase` vs implicit partition structure**: The literal wording of Conjecture `proppartcase` (`TrinomialBlockConjectureLiteral`) is vacuous for `s ∈ {0, 1}` (`n ∈ {3, ..., 8}`) and does not alone upper-bound `ℓ_A`. The deduction at `main.tex`, lines 516--519 implicitly assumes that the odd prefix terminates at `A_{2^{s+1}+1} = 1` (`collatzOddSeq A (2 ^ s) = 1`), that `A_1 ≠ 1` and `A_3 ≠ 1` (for `s ≥ 1`), and that each `1 ≤ t ≤ s - 1` block occupies the exact index range `2 ^ t ≤ k < 2 ^ (t + 1)` with positive degree `d ≥ 1`. `TrinomialBlockConjecture` makes these implicit clauses explicit so that `trinomialLengthConjecture_of_trinomialBlockConjecture` holds, and `trinomialBlockConjectureLiteral_of_trinomialBlockConjecture` proves it implies `TrinomialBlockConjectureLiteral`.

#### Counterexamples and Adjusted formulation in `Errata.lean` and `ExamplesAndConjectures.lean`
- `erratum_theorempartcase_two`: verifies `collatzLength (X ^ 2 + X + 1) = 2`, `¬ ∃ s : ℕ, 2 ^ (s + 1) < 2`, and `(2 : ℚ) ^ (-1 : ℤ) + 1 ≠ 2` over `ℤ`.
- `TrinomialBlockConjectureLiteral`, `TrinomialBlockConjecture`, `TrinomialLengthConjecture`, `trinomialLengthConjecture_of_trinomialBlockConjecture`, `trinomialBlockConjectureLiteral_of_trinomialBlockConjecture`, and `trinomial_two_collatzLength` in `ExamplesAndConjectures.lean`.

## Source & Attribution

- **Title**: *On Collatz Conjecture for binary polynomials*
- **Author(s)**: Luis H. Gallardo, Olivier Rahavandrainy
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2308.01181 (`arXiv:2308.01181`); arXiv math.NT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact formalized source**: main.tex (`arXiv:2308.01181v2`, submitted 2023-08-02, updated 2023-08-31).
- **Open conjectures**: Conjecture `theofam3` (Section 3.9, `Family9Conjecture`) and Conjectures `proppartcase` and `theorempartcase` (Section 3.10, `TrinomialBlockConjectureLiteral`, `TrinomialBlockConjecture`, and `TrinomialLengthConjecture`) are open conjectures in the paper. They are defined as `Prop` predicates (with the Section 3.10 `s : ℕ` conjectures covering `n ≥ 3`, and `TrinomialBlockConjecture` incorporating the implicit odd-prefix partition/termination clauses from `main.tex`, lines 516--519), proved to satisfy `TrinomialBlockConjecture → TrinomialLengthConjecture` and `TrinomialBlockConjecture → TrinomialBlockConjectureLiteral`, proved unconditionally in the base cases (`n = 2 ^ u` for Section 3.9; `n ∈ {2, 3, 4}` for Section 3.10), and verified across all tabulated values (`n ∈ {9..16}` and `n ∈ {7, 8, 14, 15, 16, 17, 18}`).
- **Statement discrepancies**: Four boundary/hypothesis discrepancies in the compiled preprint (`Theorem collatz0` / `Corollary casell=0`, `Corollary cyclic`, `Proposition lemmecasM2r-2v`, and the `n = 2` boundary / implicit block-partition assumptions of Section 3.10) are documented with concrete `(ZMod 2)[X]` witnesses and proved adjusted formulations in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2308_01181/Errata.lean).

## Module Map

| Section(s) in `main.tex` | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| §§1, 2 (Lemmas `lesakbk`, `lesdkellk`), §3.11 (`shiftOne`) | [`Basic.lean`](Papers/arxiv_2308_01181/Basic.lean) | Characteristic-`2` identities, `M = X ^ 2 + X + 1`, `IsOddPoly`/`IsEvenPoly`, valuations `valX`/`valXAddOne`/`oddPart`, Collatz sequences, and `shiftOne : S ↦ S(X + 1)` equivariance |
| §§1–2 (`oddpolyn`, `ellCV`, `stationnaire`, `samedegrees`, `cyclic`, `lesAjodd=1`, `collatz0`, `casell=0`, `collatzconject`) | [`CountingAndTermination.lean`](Papers/arxiv_2308_01181/CountingAndTermination.lean) | Degree-`d` polynomial counting (`2 ^ (d - 2)` odd polynomials for `d ≥ 2`), degree convergence and pigeonhole periodicity, invertibility of the `t × t` circulant matrix `collatzCirculantMatrix t` with determinant `M ^ t + (1 + M) ^ t`, and termination `binaryPolyCollatzConjecture_holds` |
| §§3.1–3.8 (`lemmecas1j=0`, `lemmecasM2r`, `lemmecasM2r-2`, `lemmecasM2r-2v`, `corollM2v`, `cas2rmoinsj`, `partcase1`, `theofam2`, `theofam3`, `theofam5`) | [`Families.lean`](Papers/arxiv_2308_01181/Families.lean) | Master `(1 + M)`-chain telescoping, unified formula for `(mGeomSum n) ^ (2 ^ u)`, and explicit stopping lengths for the eight infinite families |
| §§3.5–3.11 (degree tables, `theofam3`, `proppartcase`, `theorempartcase`, `remarques`) | [`ExamplesAndConjectures.lean`](Papers/arxiv_2308_01181/ExamplesAndConjectures.lean) | Verified degree tables for §§3.5–3.10, `Family9Conjecture`, `TrinomialBlockConjectureLiteral`, `TrinomialBlockConjecture`, `TrinomialLengthConjecture`, `trinomialLengthConjecture_of_trinomialBlockConjecture`, unconditional cases, and reciprocal polynomial counterexample `A = X ^ 8 + X ^ 3 + 1` |
| §§1–2, 3.3, 3.10 (discrepancies and repairs) | [`Errata.lean`](Papers/arxiv_2308_01181/Errata.lean) | Concrete counterexamples and proved adjusted formulations for `Theorem collatz0`/`Corollary casell=0`, `Corollary cyclic`, `Proposition lemmecasM2r-2v`, and Section 3.10 `n = 2` boundary |

## Main Results Highlight

- **Termination (`CountingAndTermination.lean`)**: `binaryPolyCollatzConjecture_holds` proves `BinaryPolyCollatzConjecture`, showing every nonzero `A : (ZMod 2)[X]` reaches `A_{2k+1} = 1` and `A_{2k} = X * (X + 1)` for all `k ≥ collatzStopIdx A + 1`, with `collatzLength_le_two_pow_pred` proving `collatzLength A ≤ 2 ^ (A.natDegree - 1)` for `1 ≤ A.natDegree` (and `collatzLength 1 = 1`).
- **Circulant System (`CountingAndTermination.lean`)**: `det_collatzCirculantMatrix` proves `(collatzCirculantMatrix t).det = M ^ t + (1 + M) ^ t` by column-`0` Laplace expansion into upper/lower triangular minors, and `det_collatzCirculantMatrix_ne_zero` deduces unique stabilization at `1`.
- **Eight Infinite Families (`Families.lean`)**: All eight closed-form stopping-length families are derived from `collatzLength_one_add_M_pow_mul_one_add_M_pow_mul` and the unified strong-induction formula `collatzLength_mGeomSum_pow_two_pow`.
- **Tables, Conjectures, and Reciprocal Remark (`ExamplesAndConjectures.lean`)**: Every entry across the six tables in Sections 3.5–3.10 is proved unconditionally under standard Lean axioms, alongside the conjecture implication `trinomialLengthConjecture_of_trinomialBlockConjecture` and `reciprocal_not_collatz_commute`.
