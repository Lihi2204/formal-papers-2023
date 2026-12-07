# A Note on the Partition Bound for One-Way Classical Communication Complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all compiled definitions, lemmas, and theorems in
`arXiv:2302.10431v1` by Srinivasan Arunachalam, Joao F. Doriguello, and Rahul Jain, proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A note on the partition bound for one-way classical communication complexity*
- **Author(s)**: Srinivasan Arunachalam, Joao F. Doriguello, Rahul Jain
- **Copyright**: Copyright © 2023 Srinivasan Arunachalam, Joao F. Doriguello, Rahul Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10431v1 (`arXiv:2302.10431v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- Partial two-party functions `f : X × Y → Z` on finite alphabets (`X`, `Z` nonempty; `Y` finite)
  are modeled as `f : X → Y → Option Z`, with defined domain `{(x, y) | (f x y).isSome}` and
  fibers `{(x, y) | f x y = some z}`. General multi-output (partial or total) relations
  `R ⊆ X × Y × Z` are modeled as `R : X → Y → Z → Prop`, with defined domain
  `{(x, y) | ∃ z, R x y z}` and fibers `{z | R x y z}`.
- One-way public-coin randomized protocols are formalized both with finite message alphabets
  `Fin M` (`oneWayCommComplexity ε f = log₂ M` and `oneWayCommComplexityRel ε R = log₂ M`,
  matching the logarithmic message cost `log T` in the paper's simulation) and with fixed-length
  bitstrings `Cslib.BitString c` (`(oneWayBitComplexity ε f : ℤ) = ⌈oneWayCommComplexity ε f⌉`
  via `oneWayBitComplexity_eq_ceil_comm`, and similarly `oneWayBitComplexityRel_eq_ceil_comm`).
- Strong linear-programming duality and attainment for Definition 2 are proved directly via
  `Matrix.exists_isGreatest_isLeast_dotProduct` from
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.

## Formalized Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2302_10431`) | Module |
| :--- | :--- | :--- |
| Definition 2 (`main.tex:194-218`) | `PrimalSolution`, `DualSolution`, `oneWayPartitionBound`, `oneWayPartitionDual`, `oneWayPartitionBound_eq_dual`, `oneWayPartitionBoundRel`, `oneWayPartitionDualRel`, `oneWayPartitionBoundRel_eq_dual` | `Defs.lean`, `Duality.lean` |
| Lemma 3 (`main.tex:222-266`) | `lemma_partition_eq_inv_efficiency`, `oneWayEfficiency_isGreatest`, `lemma_partition_eq_inv_efficiency_rel`, `oneWayEfficiencyRel_isGreatest` | `Efficiency.lean` |
| Lemma 4 (`main.tex:270-310`) | `lemma_comm_ge_log_inv_efficiency`, `lemma_bit_comm_ge_log_inv_efficiency`, `lemma_comm_ge_log_inv_efficiency_rel`, `lemma_bit_comm_ge_log_inv_efficiency_rel` | `Simulation.lean` |
| Lemma 5 (`main.tex:312-331`) | `lemma_comm_le_log_inv_efficiency`, `lemma_bit_comm_le_ceil_log_inv_efficiency`, `lemma_comm_le_log_inv_efficiency_rel`, `lemma_bit_comm_le_ceil_log_inv_efficiency_rel` | `Simulation.lean` |
| Theorem 1 (`main.tex:176-179`) | `main_theorem`, `main_theorem_bit`, `main_theorem_bit_add_one`, `main_theorem_rel`, `main_theorem_bit_rel`, `main_theorem_bit_add_one_rel` | `Main.lean` |

Concrete non-degenerate witnesses (`boolId_partitionBound_eq`, `boolId_complexity_values`,
`partial_nonvacuity_witness` on `Fin 3 → Fin 2 → Option Bool`, and
`totalRelation_nonvacuity_witness` on the multi-output total relation `totalSampleRel`) are
verified in `Main.lean`.

## Formalization Notes

- **Partial functions (`arXiv:2302.10431v1`) and general multi-output relations**: The staged
  manuscript `.source/main.tex` (`arXiv:2302.10431v1`, `main.tex:167,186,194-218`) states
  Definition 2, Lemmas 3–5, and Theorem 1 for partial functions `f : X × Y → Z`, whereas all
  arguments extend without change to arbitrary multi-output (partial or total) relations
  `R ⊆ X × Y × Z`. The formalization develops the full theory for arbitrary relations
  `R : X → Y → Z → Prop` (`*Rel` / `*_rel`) and derives every partial-function declaration for
  `f : X → Y → Option Z` as a direct specialization (`R x y z := f x y = some z`).
- **Message-alphabet `log₂ M` vs. integer bit-length complexity**: While `main.tex:186`
  introduces `R^1_ε` as bits communicated, the simulation in Lemma 5 (`main.tex:317,330`)
  chooses `T = log(1/δ) / eff^1_ε(f)` and bounds the communication by `log₂ T` without taking
  integer parts or rounding up to `⌈log₂ T⌉` bits. In Lean, choosing the integer trial count
  `T = ⌊log₂(1 / δ) / eff^1_ε⌋₊` satisfies `1 ≤ T`, `(1 - eff^1_ε) ^ T ≤ δ`, and
  `log₂ T ≤ log₂(1 / eff^1_ε) + log₂(log₂(1 / δ))` for all `δ ∈ (0, 1/2)` and
  `eff^1_ε ∈ (0, 1]` (`floor_logb_div_trial_bound`). Consequently, Lemma 5 and Theorem 1 hold
  verbatim for real message-alphabet complexity `oneWayCommComplexity` /
  `oneWayCommComplexityRel` (`main_theorem`, `main_theorem_rel`), and hold in the sharp ceiling
  and additive-`+1` forms for integer bitstring complexity `oneWayBitComplexity` /
  `oneWayBitComplexityRel` (`main_theorem_bit`, `main_theorem_bit_add_one`,
  `main_theorem_bit_rel`, `main_theorem_bit_add_one_rel`).

## Module Structure

- `Papers/arxiv_2302_10431/Defs.lean`: protocol models, bitstring/message-alphabet bridge,
  zero-communication efficiency, LP definitions, and partial-function/relation bridge lemmas.
- `Papers/arxiv_2302_10431/Duality.lean`: weak duality, attainment, and strong LP duality.
- `Papers/arxiv_2302_10431/Efficiency.lean`: equivalence `prt^1_ε = 1 / eff^1_ε`.
- `Papers/arxiv_2302_10431/Simulation.lean`: mutual simulations between one-way randomized and
  zero-communication protocols.
- `Papers/arxiv_2302_10431/Main.lean`: Theorem 1 (both partial-function and relation forms) and
  non-degenerate benchmark witnesses.
