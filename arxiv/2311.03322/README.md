# Infinite Primes From Integer Partitions

Formalization in Lean 4 of Anton Shakov's *"Infinite Primes From Integer Partitions"* (`arXiv:2311.03322v1`).

## Source & Attribution

- **Title**: *Infinite Primes From Integer Partitions*
- **Author(s)**: Anton Shakov
- **Copyright**: Copyright © 2023 Anton Shakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.03322 (`arXiv:2311.03322v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, example, lemma, theorem, and corollary in the compiled source (`main.tex`, `arXiv:2311.03322v1`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using Mathlib's `YoungDiagram` for Ferrers diagrams and `Nat.primeCounting` for $\pi(x)$.

## Module Overview

| Module | Source section | Main results |
|:--- |:--- |:--- |
| `Papers/arxiv_2311_03322/Bijection.lean` | Sections 1–2 (Eq. (1), Table 1, Remark 1) | 1-indexed prime enumeration `nthPrime`/`primeIndex`, bijection `ferrersEquiv : ℕ+ ≃ YoungDiagram`, prime-power rectangle formulas (`ferrers_two_pow`, `ferrers_nthPrime`), Ferrers diagrams for $1 \le n \le 10$ and partitions of $3$, row-length containment characterization `le_iff_rowLens` |
| `Papers/arxiv_2311_03322/PrimeBound.lean` | Abstract, Section 1, Section 3 (Lemma 1, Lemma 2, Theorem 1, Eq. (2)) | Monotonicity `ferrersInv_mono` and strict monotonicity `ferrersInv_strictMono`, rectangle subfigure count `ncard_Iic_rectangle`, rectangle bound `ferrers_le_rectangle_of_le_floor`, prime-counting lower bound `primeCounting_ge_div_logb`, divergence `tendsto_ferrers_primeCounting_bound`, and `infinite_primes` |
| `Papers/arxiv_2311_03322.lean` | Barrel export | Re-exports `Bijection` and `PrimeBound` |
