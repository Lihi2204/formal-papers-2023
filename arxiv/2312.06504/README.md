# An infinite class of quantum codes derived from duadic constacyclic codes (`arXiv:2312.06504v2`)

## Source & Attribution

- **Title**: *An infinite class of quantum codes derived from duadic constacyclic codes*
- **Author(s)**: Reza Dastbasteh, Josu Etxezarreta Martinez, Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill
- **Copyright**: Copyright © 2023 Reza Dastbasteh, Josu Etxezarreta Martinez, Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.06504 (`arXiv:2312.06504v2`); arXiv cs.IT (2023; revised May 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and explicit constructions in Sections 2, 3, and 4 (including Sections 4.1–4.2 and the concrete structural examples in Section 4.3) of `arXiv:2312.06504v2` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or open conjectures assumed. For completeness, the formalization also retains additional constructions and examples that appeared in `arXiv:2312.06504v1` and were subsequently revised or removed in `arXiv:2312.06504v2` (see [Formalization Notes](#formalization-notes)).

### Verified Coverage and Computational Scope

- **Fully formalized theoretical results (`arXiv:2312.06504v2`)**:
  - **Section 2**: quaternary constacyclic codes over $\mathbb{F}_4$, defining sets inside $\Omega_a$, unique monic generator polynomials, monomial equivalence between $\omega$-constacyclic and cyclic codes when $\gcd(3, n) = 1$ (Theorem 2.3), Hermitian dual defining sets and dual-containment criterion $A \cap (-2A) = \emptyset$ (Theorem 2.4), constacyclic BCH bound (Theorem 2.5), trace-symplectic CRSS quantum stabilizer construction (Theorem 2.8), and Lisoněk lengthening with $e = |A \cap (-2A)|$ (Theorem 2.9 and remark).
  - **Section 3**: splitting characterization of minimal Hermitian dual-containing constacyclic codes (Proposition 3.1), fixed-coset divisibility criteria (Lemmas 3.2 and 3.3), the constructive splitting algorithm (Appendix A), and explicit splittings of $\Omega_\omega$ and $\Omega_1$ for lengths divisible by $3$ (Proposition 3.4 / Corollary 3.5 for $\Omega_\omega$; Proposition 3.6 / Corollary 3.7 for $\Omega_1$).
  - **Section 4 (intro)**: properties of duadic constacyclic codes (Theorem 4.1, sharpened to monomial equivalence for general $a \in \mathbb{F}_4^\ast$), general quantum duadic stabilizer code constructions (Theorem 4.2, Corollary 4.3), non-divisibility criteria for primes $p \equiv 5, 7 \pmod 8$ and products (Proposition 4.5, Corollary 4.6), and length-$75$ degenerate examples (Example 4.4).
  - **Section 4.1**: extended splittings for $\mu_{-2}$ (Theorem 4.7, established unconditionally under $\gcd(n_2, 2^{2j-1}+1) = 1$ for $b = -2$, and generalized to arbitrary $\mu_b$ under $|U_0| = 1$), even-like weight preservation $d(C_S) \le d(C_U) < n_2$ (Theorem 4.8, proved unconditionally for $b = -2$ and for general $\mu_b$ under $\gcd(3, n_2) = 1$), and infinite families of degenerate quantum codes with positive rate and unbounded distance (Corollaries 4.9 and 4.10).
  - **Section 4.2**: generator polynomial factorization Eq. (4.4) and odd-like minimum distance bounds and equality for non-trivial and trivial extended splittings (Theorem 4.11).
- **Additional constructions retained from `arXiv:2312.06504v1`**:
  - Preimage-lift splittings and quantum duadic product rules (`ProductQuantumCodes.lean`), the concrete extended-splitting examples of lengths $105$, $525$, and $21 \cdot 3^j$ (`Example2Codes.lean`, generalizing the third family from $j \ge 1$ to all $j : \mathbb{N}$), and the unnumbered BCH-based infinite family $[[5 \cdot 3^i + 1, 3^i - 1, d \ge 6]]_2$ (`BCHQuantumFamily.lean`, absent from v2 and repaired from v1's misstated dimension $3^i + 1$).
- **Exact concrete code parameters proved**:
  - `[[5, 1, 3]]_2` (non-degenerate, $a = \omega$) in `example_five_omega_code`;
  - `[[21, 3, 6]]_2` (non-degenerate, $a = \omega$, proved via BCH lower bound $\ge 5$, characteristic-$2$ Newton syndrome identities excluding weight-$5$ codewords, and explicit weight-$6$ odd-like codeword over $\mathbb{F}_4[\alpha]$) in `example_twentyone_omega_code`;
  - `[[105, 3, 18]]_2` (degenerate, `example_EX2_part1`), `[[525, 3, 54]]_2` (degenerate, `example_EX2_part2`), and `[[21 \cdot 3^j, 3^{j+1}, 6]]_2` for all $j \in \mathbb{N}$ (non-degenerate, `example_EX2_part3`).
- **Scope of Section 4.3 (Numerical computations) and Magma tables**:
  - Exhaustive Magma searches reported in Tables 1–2 (and Table 3 in v1), comparisons with Grassl's code tables, and exact Magma distance figures not derived algebraically in the text ($d(C) = d_o(C) = 11$ for $n = 39$, $d = 12$ for $n = 42$, and $d(C) = 4, d_o(C) = 9$ for $n = 75, a = \omega$ and $d(C_1) = 8, d_o(C_1) = 15$ for $n = 75, a = 1$ in Example 4.4) are outside the formalization.
  - Instead, `example_length_39_splitting` and `example_length_39_codes` verify the exact length-$39$ splitting of $\Omega_\omega$ modulo $117$, construct the $[[39, 3, d_o(C)]]_2$ and $[[42, 0, d]]_2$ codes, and prove $5 \le d(C) \le d_o(C)$, $13 \le d(E)$, $13 \le d_o(C)^2$, $\mathrm{Even}(d)$, and $6 \le d$. Similarly, `example_EX1_part1` ($n=75, a=\omega$) proves $5 \le d_o(C_1)$, $d(D_1) \le 4$, $d(C_1) \le 4$, and unconditional degeneracy, while `example_EX1_part2` ($n=75, a=1$) proves $5 \le d_o(C_1)$, $7 \le d(C_1) \le 8$, $d(D_1) \le 8$, and degeneracy whenever $8 < d_o(C_1)$.

## Section-to-Module Mapping

| Paper Location | Content | Lean Module(s) |
| --- | --- | --- |
| Preliminaries | `GF4`, Hermitian duality, `BinaryStabilizerCode`, `Ω_a`, `IsSplitting`, `oddLikeMinWeight` | [Defs.lean](Papers/arxiv_2312_06504/Defs.lean) |
| Section 2.1 | Constacyclic roots, generator polynomials, uniqueness, Theorem 2.3 | [ConstacyclicBackground.lean](Papers/arxiv_2312_06504/ConstacyclicBackground.lean), [ConstacyclicCodes.lean](Papers/arxiv_2312_06504/ConstacyclicCodes.lean) |
| Section 2.1 | Hermitian dual defining set, Theorem 2.4, constacyclic BCH bound (Theorem 2.5) | [ConstacyclicDuality.lean](Papers/arxiv_2312_06504/ConstacyclicDuality.lean) |
| Section 2.3 | Symplectic map, Theorem 2.8, Theorem 2.9, `e = \|A ∩ (-2A)\|` | [StabilizerBackground.lean](Papers/arxiv_2312_06504/StabilizerBackground.lean), [LisonekLengthening.lean](Papers/arxiv_2312_06504/LisonekLengthening.lean) |
| Section 3 | Proposition 3.1, Lemmas 3.2 & 3.3, constructive splitting algorithm (Appendix A) | [Splittings.lean](Papers/arxiv_2312_06504/Splittings.lean) |
| Section 3 | Order of `2` mod `3^k`, Proposition 3.4, Corollary 3.5, Proposition 3.6, Corollary 3.7 | [DivisibleThreeSplittings.lean](Papers/arxiv_2312_06504/DivisibleThreeSplittings.lean) |
| Section 4 (intro) | Theorem 4.1 (monomial/permutation equivalence, dimensions, duality, `d_o^2 ≥ d(C_1 ∩ C_2)`) | [DuadicProperties.lean](Papers/arxiv_2312_06504/DuadicProperties.lean) |
| Section 4 (intro) | Theorem 4.2, Corollary 4.3, Proposition 4.5, Corollary 4.6 | [QuantumDuadic.lean](Papers/arxiv_2312_06504/QuantumDuadic.lean) |
| Section 4 (intro) | Example 4.4 Parts (1) and (2) (`n = 75`, `a = ω` and `a = 1`) | [QuantumDuadicExamples.lean](Papers/arxiv_2312_06504/QuantumDuadicExamples.lean) |
| Section 4.1 | Extended splittings, Theorem 4.7 (`b = -2` & general `μ_b` with `\|U_0\| = 1`) | [ExtendedSplittings.lean](Papers/arxiv_2312_06504/ExtendedSplittings.lean) |
| Section 4.1 | Theorem 4.8, Corollary 4.9, Corollary 4.10 | [DegenerateFamilies.lean](Papers/arxiv_2312_06504/DegenerateFamilies.lean) |
| Section 4.2 | Eq. (4.4), Frobenius & root-choice invariance | [ExtendedCodeFactorization.lean](Papers/arxiv_2312_06504/ExtendedCodeFactorization.lean) |
| Section 4.2 | Theorem 4.11 (non-trivial & trivial cases), preimage-lift weight invariance | [ExtendedOddLikeDistance.lean](Papers/arxiv_2312_06504/ExtendedOddLikeDistance.lean) |
| Section 4.2 (v1) | Preimage-lift splittings and quantum duadic product corollary (retained from v1) | [ProductQuantumCodes.lean](Papers/arxiv_2312_06504/ProductQuantumCodes.lean) |
| Section 4 & v1 Notes | Unnumbered v1 BCH family `[[5*3^i+1, 3^i-1, d≥6]]_2`, `[[16, 4, 6]]_2` nonexistence, Theorem 4.1 Part (1) counterexample (`n=5, a=ω`) | [BCHQuantumFamily.lean](Papers/arxiv_2312_06504/BCHQuantumFamily.lean) |
| Sections 4.2–4.3 | `[[21, 3, 6]]_2` proof, `[[5, 1, 3]]_2`, v1 extended-splitting examples (`105`, `525`, `21·3^j`), `n = 39` & `42` bounds | [LengthTwentyOneCode.lean](Papers/arxiv_2312_06504/LengthTwentyOneCode.lean), [Example2Codes.lean](Papers/arxiv_2312_06504/Example2Codes.lean) |
| Section 4.1–4.2 Notes | Counterexamples to v1 general `μ_b` in Theorem 4.7 and consecutive-block divisibility Eq. (4.6) | [ExtendedSplittingErrata.lean](Papers/arxiv_2312_06504/ExtendedSplittingErrata.lean) |

## Formalization Notes

Below we record two mathematical subtleties identified in `arXiv:2312.06504v2` (items 1–2) together with machine-checked Lean counterexamples and repaired statements/proofs, followed by two notes documenting v1-specific statements that were already resolved or removed in `arXiv:2312.06504v2` (items 3–4).

---

### 1. Section 4, Theorem 4.1 Part (1): permutation vs monomial equivalence for `a ≠ 1`

- **Source location**: `arXiv:2312.06504v2` (and v1), Section 4 (*Quantum codes from duadic constacyclic codes*), Theorem 4.1 Part (1).
- **Observation**: Theorem 4.1 Part (1) states that for arbitrary `a ∈ 𝔽₄ˣ` and any `μ_{-2}`-splitting `(X, S₁, S₂)` of `Ω_a`, the pairs `(C₁, C₂)` and `(D₁, D₂)` satisfy `μ_{-2}(C₁) = C₂` and `μ_{-2}(D₁) = D₂` and are permutation equivalent. When `a ≠ 1` (`ord(a) = 3`), the action of `μ_{-2}` on `Ω_a = {3k + 1 : 0 ≤ k < n}` induces a coordinate permutation combined with non-trivial diagonal unit scalings from `𝔽₄ˣ` (monomial equivalence), which need not be a pure permutation equivalence.
- **Lean counterexample**: `Papers.arxiv_2312_06504.not_isPermutationEquivalent_duadic_omega_five` in [BCHQuantumFamily.lean](Papers/arxiv_2312_06504/BCHQuantumFamily.lean), showing that at `n = 5`, `a = ω`, `b = -2`, the `μ_{-2}`-splitting `(Z(10), Z(1), Z(7))` of `Ω_ω` modulo `15` produces even-like `ω`-constacyclic codes `D₁` and `D₂` that are not permutation equivalent (verified via their incompatible distributions of `(1, ω, ω²)`-symbol counts).
- **Formalized repair**: `Papers.arxiv_2312_06504.duadicCode_monomialEquiv` and `Papers.arxiv_2312_06504.duadicCode_properties` in [DuadicProperties.lean](Papers/arxiv_2312_06504/DuadicProperties.lean), proving monomial equivalence for every `a ∈ 𝔽₄ˣ` (preserving Hamming weights, dimensions, and odd-like minimum weights) and permutation equivalence when `a = 1`.

---

### 2. Section 4.2, Equations (4.5)–(4.6): consecutive-block divisibility in the proof of Theorem 4.11

- **Source location**: `arXiv:2312.06504v2` (and v1), Section 4.2 (*Odd-like distance of duadic codes constructed from extended splittings*), proof of Theorem 4.11, Equations (4.5)–(4.6).
- **Observation**: In the proof of Theorem 4.11, Equations (4.5)–(4.6) state that every codeword `v(x) = b(x) f(x) e(x^{n₁})` decomposes as `∑_{i=0}^{n₂-1} f(x) a_i(x)` where each summand `f(x) a_i(x)` is supported in `[i n₁, (i + 1) n₁ - 1]`. Equivalently, each consecutive `n₁`-coordinate block of `v(x)` would be divisible by `f(x)`. Because multiplication by `f(x)` shifts degrees across multiples of `n₁`, consecutive `n₁`-coordinate slices of `v(x)` are in general not divisible by `f(x)`.
- **Lean counterexample**: `Papers.arxiv_2312_06504.not_exists_block_divisible_by_genPoly` in [ExtendedSplittingErrata.lean](Papers/arxiv_2312_06504/ExtendedSplittingErrata.lean), taking `n₁ = 5`, `n₂ = 5`, `a = 1`, `f(x) = e(x) = x² + ω x + 1 ∣ x⁵ - 1`, and `v(x) = x⁴ f(x) e(x⁵)` (of degree `16 < 25` and divisible by `g(x) = f(x) e(x⁵) ∣ x²⁵ - 1`), whose `[0, 4]` block is `x⁴` and is not divisible by `f(x)`.
- **Formalized proof**: Theorem 4.11 itself remains completely valid and is proved in [ExtendedOddLikeDistance.lean](Papers/arxiv_2312_06504/ExtendedOddLikeDistance.lean) (`oddLikeMinDist_extSplit_bounds`, `oddLikeMinDist_extSplit_eq`, and `oddLikeMinDist_extSplit_trivial`) without using consecutive-block divisibility Eq. (4.6), by combining the strided-slice decomposition Eqs. (4.8)–(4.9) (`u_k(x) e(x)`) with reduction modulo `x^{n₁} - a` (or its Frobenius twist) and evaluation at `n₁`-th constacyclic roots.

---

### 3. Section 4.1, Theorem 4.7: `μ_{-2}` restriction in v2 vs general multiplier `μ_b` in v1

- **Source location**: `arXiv:2312.06504v2`, Section 4.1, Theorem 4.7 (revised from `arXiv:2312.06504v1`).
- **Version note**: In `arXiv:2312.06504v2`, Theorem 4.7 restricts to `μ_{-2}`-splittings, for which the divisibility assumption `gcd(n₂, 2^{2j-1} + 1) = 1` implies `|U₀| = 1` and the extended-splitting theorem holds unconditionally (`Papers.arxiv_2312_06504.extSplit_isSplitting_negTwo` in [ExtendedSplittings.lean](Papers/arxiv_2312_06504/ExtendedSplittings.lean)). In `arXiv:2312.06504v1`, the statement was formulated for an arbitrary multiplier `μ_b`, where `|U₀| > 1` can occur and elements of `extLiftU (U₀ \ {u₀})` are omitted from `S₀ ∪ S₁ ∪ S₂`.
- **Supplementary Lean results**: `Papers.arxiv_2312_06504.not_isSplitting_extSplit_of_general_multiplier` in [ExtendedSplittingErrata.lean](Papers/arxiv_2312_06504/ExtendedSplittingErrata.lean) verifies a counterexample to v1's general-multiplier formulation at `n₁ = 5`, `n₂ = 35`, `a = 1`, `b = 2` (`T₀ = Z(0)` mod `5`; `U₀ = Z(0) ∪ Z(5) ∪ Z(15)` with `|U₀| = 7` mod `35`), while `Papers.arxiv_2312_06504.extSplit_isSplitting_of_card_eq_one` in [ExtendedSplittings.lean](Papers/arxiv_2312_06504/ExtendedSplittings.lean) proves the general-multiplier generalization under the additional hypothesis `U₀.card = 1`.

---

### 4. Section 4.2 (`arXiv:2312.06504v1` only), unnumbered BCH family theorem: logical dimension `3^i + 1` vs `3^i - 1`

- **Source location**: `arXiv:2312.06504v1`, Section 4.2, unnumbered theorem following the concrete extended-splitting examples (absent from `arXiv:2312.06504v2`).
- **Version note**: This unnumbered theorem was removed in `arXiv:2312.06504v2`. In v1, the statement wrote `[[(5 × 3^i) + 1, 3^i + 1, d ≥ 6]]₂`, whereas the proof computed `k = dim(C_i) = 3^{i+1} - 1` and `e = 1`, yielding logical dimension `2k - n + e = 2(3^{i+1} - 1) - 5 · 3^i + 1 = 3^i - 1` (matching the explicit examples `[[16, 2, 6]]₂`, `[[46, 8, 6]]₂`, `[[136, 26, 6]]₂` listed immediately after the proof in v1). For `i = 1`, a `[[16, 4, d ≥ 6]]₂` binary stabilizer code is impossible by the symplectic MacWilliams/Krawtchouk linear programming bound.
- **Supplementary Lean results**: `Papers.arxiv_2312_06504.not_exists_quantum_code_16_4_6` in [BCHQuantumFamily.lean](Papers/arxiv_2312_06504/BCHQuantumFamily.lean) proves `¬ ∃ Q : BinaryStabilizerCode 16, Q.logicalDim = 4 ∧ 6 ≤ Q.minDist`, and `Papers.arxiv_2312_06504.exists_quantum_code_five_mul_three_pow_add_one` proves the corrected family `∀ i ≥ 1, ∃ Q : BinaryStabilizerCode (5 * 3 ^ i + 1), Q.logicalDim = 3 ^ i - 1 ∧ 6 ≤ Q.minDist`.
