# Quaternary Conjucyclic Codes with an Application to EAQEC Codes (`arXiv:2309.01983v1`)

Lean 4 formalization of Md Ajaharul Hossain and Ramakrishna Bandi, *"Quaternary Conjucyclic Codes with an Application to EAQEC Codes"* (`arXiv:2309.01983v1`, `acc_code.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Scope & Verification Summary

Every theoretical definition, proposition, lemma, theorem, and corollary across Sections 2–5 of `acc_code.tex` is formalized and proved unconditionally under standard Lean axioms inside `namespace Papers.«arxiv-2309.01983»`, alongside concrete verified code witnesses for Examples 1–6, Table 1 (Rows 1–3: lengths `7`, `10`, `14`), and Table 2 (Rows 1–3: lengths `3`, `9`, `15`):

- **`Papers/arxiv-2309.01983.lean`**: Top-level umbrella re-exporting all seven modules below.
- **`Papers/arxiv-2309.01983/TraceInnerProduct.lean`** (Section 2): Frobenius conjugation `x ↦ x ^ 2` and absolute trace on a finite field of order four, binary trace inner product `⟨a, b⟩ = Tr(a ⬝ᵥ b)`, trace dual `traceDual`, self-orthogonality, self-duality, additive complementary pairs (ACP), additive complementary trace dual (ACD) codes, entrywise matrix trace multiplication `traceMul`, mixed quaternary-binary trace product identities (Propositions 1 and 2), determinant criterion for ACD codes (Corollary 1), generator/parity-check criteria for dual containment (Proposition 3), and Example 1.
- **`Papers/arxiv-2309.01983/ConjucyclicCodes.lean`** (Section 3, lines 236–263): Conjucyclic shift `T`, additive conjucyclic (ACC) codes (`IsConjucyclicCode`), the `ZMod 2`-linear isomorphism `Ψ : (Fin (2 * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → F)`, correspondence `C = Ψ(D)` with binary cyclic codes of length `2n`, inner-product preservation `⟨Ψ a, Ψ b⟩ = a ⬝ᵥ b` (Proposition 4), and shifted trace inner products `⟨T^i(Ψ a), T^j(Ψ b)⟩ = σ^i a ⬝ᵥ σ^j b` (Proposition 5).
- **`Papers/arxiv-2309.01983/AdditiveComplementaryPairs.lean`** (Section 3, lines 247–311): Generator matrices of cyclic and ACC codes (Lemma 1), linear complementary pair rank conditions (Proposition 6), reciprocal parity polynomial identities (Proposition 7), cyclic complementary pair rank conditions (Corollary 2), ACP rank characterization and equivalence `C₁ ~ C₂^{\perp_{Tr}}` (Theorem 1), and Example 2 (including verification of the printed matrix discrepancy documented in `## Formalization Notes`).
- **`Papers/arxiv-2309.01983/TraceHull.lean`** (Section 3, lines 313–390): Euclidean hull `D ⊓ D^\perp` and trace hull `C ⊓ C^{\perp_{Tr}}`, hull isomorphism `traceHull (Ψ D) = Ψ (euclideanHull D)` (Proposition 8), least-common-multiple generator polynomial `p(x) = lcm(g(x), h^*(x))` and additive generator matrix of the trace hull (Proposition 9), exact hull dimension formula `dim_{F₂}(C ⊓ C^{\perp_{Tr}}) = p ↔ rank(G ⊙_{Tr} Gᵀ) = k - p` (Theorem 2), and Example 3.
- **`Papers/arxiv-2309.01983/TraceCodes.lean`** (Section 4, lines 391–474): Gray weight `w_G`, Gray distance `d_G`, Gray isometry `ϕ = Ψ⁻¹`, cyclicity of trace codes `Tr(C)` (Proposition 10), subcode inclusion `Tr(C) ⊆ C` (Proposition 11), combined projection `Φ = Tr ∘ Ψ` (Theorem 3) and generator polynomials `r(x)` and `t(x)`, orthogonality `Φ(a) ⬝ᵥ Φ(b) = 0` (Lemma 2), trace-dual containment `Tr(C^{\perp_{Tr}}) ⊆ Tr(C)^\perp` (Corollary 3), equality `Tr(C^{\perp_{Tr}}) = Tr(C)^\perp` under `t(x) ∣ (x^n - 1) / r^*(x)` (Theorem 4), and the LCD trace-code theorem (Theorem 5).
- **`Papers/arxiv-2309.01983/TraceCodeExamples.lean`** (Section 4, lines 446–523): Polynomial and subcode verifications for Examples 4, 5, and 6, together with exact parameter verifications (`[n, k_ACC, d_G]` and `[n, k_Tr, d_H]`) for Table 1 Rows 1–3 (`n = 7, 10, 14`).
- **`Papers/arxiv-2309.01983/EAQECCodes.lean`** (Section 5, lines 524–600): Symplectic stabilizer formalization of `[[n, k, d; c]]_q` EAQEC codes (`EAQECStabilizerCode`, `HasEAQECParams`), rate and net rate, CSS EAQEC construction (Proposition 12), parity-check hull rank formula (Lemma 3), EAQEC codes from trace codes of ACC codes (Theorem 6), and Table 2 maximal-entanglement EAQEC witnesses for Rows 1–3 (`[[3, 2, 2; 1]]_2`, `[[9, 2, 6; 7]]_2`, `[[15, 2, 10; 13]]_2`).

## Formalization Notes

The notes below record a discrepancy identified in the compiled LaTeX source (`acc_code.tex`, `arXiv:2309.01983v1`) during formal verification.

### 1. Swapped Generator Vectors and Transposed / Typographical Entry in Example 2 (`acc_code.tex`, Section 3, lines 306–309)

- **Location**: `acc_code.tex` (`arXiv:2309.01983v1`), Section 3, Example 2 (first example in Section 3), lines 306–309.
- **Note**:
  1. For $n = 7$ and $g_2(x) = (x^3 + x^2 + 1)^2 = 1 + x^4 + x^6$ with reciprocal $g_2^*(x) = (x^3 + x + 1)^2 = 1 + x^2 + x^6$ in $\mathbb{F}_2[x]$, applying the isomorphism $\Psi : \mathbb{F}_2^{14} \to \mathbb{F}_4^7$ yields
     $$\eta_{g_2(x)} = \Psi(\xi_{g_2(x)}) = (\omega^2, 0, \omega^2, 0, \omega^2, 0, 0), \qquad \eta_{g_2^*(x)} = \Psi(\xi_{g_2^*(x)}) = (\omega^2, 0, 0, 0, \omega^2, 0, \omega^2).$$
     Line 306 swaps these two vectors (writing $\eta_{g_2(x)} = (\omega^2, 0, \omega^2, 0, 0, 0, \omega^2)$ and $\eta_{g_2^*(x)} = (\omega^2, 0, 0, 0, \omega^2, 0, \omega^2)$).
  2. The $8 \times 8$ matrix displayed in line 309 for $G_{\eta_{g_2(x)}} \odot_{Tr} G_{\eta_{g_2^*(x)}}^T$ is instead the transpose $(G_{\eta_{g_2(x)}} \odot_{Tr} G_{\eta_{g_2^*(x)}}^T)^T = G_{\eta_{g_2^*(x)}} \odot_{Tr} G_{\eta_{g_2(x)}}^T$, with an additional typographical `1` at 0-indexed row `5`, column `1` (where the exact entry of $(G_{\eta_{g_2(x)}} \odot_{Tr} G_{\eta_{g_2^*(x)}}^T)^T$ is `0`).
- **Impact & Formalized Counterexample**: The rank conclusion $\operatorname{rank}(G_{\eta_{g_2(x)}} \odot_{Tr} G_{\eta_{g_2^*(x)}}^T) = 8 = 14 - 6$ remains true. In `Papers/arxiv-2309.01983/AdditiveComplementaryPairs.lean`, `Papers.«arxiv-2309.01983».example2_eta_vectors` establishes the exact vectors $\eta_{g_2(x)}$ and $\eta_{g_2^*(x)}$, and `Papers.«arxiv-2309.01983».example2_matrix_eq_and_errata` proves the inequality $\eta_{g_2(x)} \neq \eta_{g_2^*(x)}$, verifies the exact $8 \times 8$ transpose matrix `example2ExpectedMatrix2`, and exhibits the `(5, 1)` entry discrepancy (`0 ≠ 1`) against the printed matrix `example2PrintedMatrix2`.

## Source & Attribution

- **Title**: *Quaternary Conjucyclic Codes with an Application to EAQEC Codes*
- **Author(s)**: Md Ajaharul Hossain, Ramakrishna Bandi
- **Copyright**: Copyright © 2023 Md Ajaharul Hossain, Ramakrishna Bandi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.01983 (`arXiv:2309.01983v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
