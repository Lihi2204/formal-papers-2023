# Quantum Complexity for Discrete Logarithms and Related Problems (`arXiv:2307.03065`)

Lean 4 (`v4.36.0`) formalization of the compiled source (`main.tex`, Section 1: *The Adversarial Model*) of *Quantum Complexity for Discrete Logarithms and Related Problems* by Minki Hhan, Takashi Yamakawa, and Aaram Yun (`arXiv:2307.03065`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Complexity for Discrete Logarithms and Related Problems*
- **Author(s)**: Minki Hhan, Takashi Yamakawa, Aaram Yun
- **Copyright**: Copyright © 2023 Minki Hhan, Takashi Yamakawa, Aaram Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.03065 (`arXiv:2307.03065`); DOI: https://doi.org/10.1007/978-3-031-68391-6_1
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

The staged compiled source `main.tex` contains the abstract and Section 1 (*The Adversarial Model*), comprising Subsection 1.1 (*The Generic Group Models*), Subsection 1.2 (*Group-theoretic Problems*), Theorems 1.1 and 1.2, and Remarks 1–3. Every definition, remark, and theorem appearing in compiled `main.tex` is formalized inside `namespace Papers.arxiv_2307_03065` and re-exported by `Papers/arxiv_2307_03065.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2307_03065/GGM.lean` | Classical generic group model (`GGMTable`, `GGMOutput`, `GGMAlg`, `RandGGMAlg`), quantum-local classical-query adversaries (`QuantumLocalGGMAlg`, Remark 3 exact simulation `toRandGGMAlg_outputProb`), cyclic-group isomorphism `cyclicGroupEquivZMod`, and DL, CDH, DDH, and `m`-MDL problems and advantages. |
| `Papers/arxiv_2307_03065/QGGM.lean` | Single-query and parallel-query QGGM over `EuclideanSpace ℂ`, unitary group-operation and equality oracles (`qggmGroupOpUnitary`, `qggmEqUnitary`, `parallelGroupOpUnitary`, `parallelEqUnitary`), order-independence of admissible parallel queries (`foldGroupOps_order_independent`), local register unitaries (`liftLocalUnitary`), Born-rule readout via `Cslib.Quantum.measureOut`, QGGM advantages, Remark 1 (`mixed_parallel_query_splits`), and Remark 2 (`parallelGroupOpUnitary_one_eq_single`, `parallelEqUnitary_one_eq_single`, `MeasuredQGGMAlg.toGGMAlg_run`, `exists_measuredQGGM_simulating_ggm`). |
| `Papers/arxiv_2307_03065/ClassicalBounds.lean` | Symbolic affine-form execution (`AffineForm`, `symRun`, `symRun_agree`), prime-field linear/bilinear root-counting bounds, and Theorem 1.1 (`thm: GGM_DL`: `dlAdvantage_le`, `cdhAdvantage_le`, `ddhAdvantage_le`, `thm_ggm_dl_cdh_ddh_lower_bound`, `thm_ggm_dl_cdh_ddh_query_lower_bound`, and Remark 3 extension `thm_ggm_dl_cdh_ddh_quantum_local_bound`). |
| `Papers/arxiv_2307_03065/MDLBounds.lean` | Linear-algebraic collision-set encoding proof of Theorem 1.2 (`thm: GGM_MDL`: `mdlAdvantage_le_sum_choose`, `mdlAdvantage_le_yun`, `thm_ggm_mdl_lower_bound`, `thm_ggm_mdl_query_plus_m_lower_bound`, `thm_ggm_mdl_query_lower_bound`, and Remark 3 extension `thm_ggm_mdl_quantum_local_bound`), large-`m` sharpness construction (`mdlTableLookupAlg`, `mdl_large_m_query_counterexample`), and intended-domain non-vacuity witnesses (`witness_thm_ggm_dl_cdh_ddh_zmod5`, `witness_thm_ggm_mdl_zmod5`, `witness_quantumLocal_superposition`, `witness_parallelQGGM_nontrivial`). |
| `Papers/arxiv_2307_03065.lean` | Root umbrella re-exporting all four submodules. |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2307_03065`) |
| :--- | :--- |
| Classical GGM (`main.tex:360-381`) | `GGMTable`, `ggmInitTable`, `ggmGroupOpStep`, `GGMOutput`, `GGMAlg`, `GGMAlg.run`, `GGMAlg.maxGroupOps`, `RandGGMAlg` |
| Quantum GGM & Eq. (1) (`main.tex:383-411`) | `QGGMSpace`, `qggmInitTable`, `qggmGroupOpUnitary`, `qggmGroupOpUnitary_ket`, `qggmEqUnitary`, `qggmEqUnitary_ket` |
| Parallel-query QGGM (`main.tex:430-452`) | `ParallelQueryAdmissible`, `foldGroupOps_order_independent`, `parallelGroupOpUnitary`, `parallelEqUnitary`, `liftLocalUnitary`, `ParallelQGGMAlg`, `ParallelQGGMAlg.groupOpDepth`, `ParallelQGGMAlg.outputPMF` |
| Remark 1 (`main.tex:455-457`) | `MixedQueryDisjoint`, `mixed_parallel_query_splits` |
| Remark 2 (`main.tex:458-460`) | `parallelOneSpaceEquiv`, `parallelGroupOpUnitary_one_eq_single`, `parallelEqUnitary_one_eq_single`, `MeasuredQGGMAlg.toGGMAlg_run`, `exists_measuredQGGM_simulating_ggm` |
| Multiplicative cyclic group convention (`main.tex:463-468`) | `cyclicGroupEquivZMod`, `cyclicGroupEquivZMod_zero`, `cyclicGroupEquivZMod_one`, `dlog`, `pow_dlog`, `exists_generator_of_prime_card` |
| DL, CDH, DDH, `m`-MDL problems (`main.tex:476-510`) | `dlAdvantage`, `cdhAdvantage`, `ddhAdvantage`, `mdlAdvantage` (plus `*Rand`, `*Group`, `*QuantumLocal`, `qggm*Advantage`) |
| Theorem 1.1 (`thm: GGM_DL`, `main.tex:520-527`) | `thm_ggm_dl_cdh_ddh_lower_bound`, `thm_ggm_dl_cdh_ddh_query_lower_bound` |
| Theorem 1.2 (`thm: GGM_MDL`, `main.tex:528-535`) | `thm_ggm_mdl_lower_bound`, `thm_ggm_mdl_query_plus_m_lower_bound`, `thm_ggm_mdl_query_lower_bound` |
| Remark 3 (`remark: quantum_alg_in_GGM`, `main.tex:557-559`) | `QuantumLocalGGMAlg`, `QuantumLocalGGMAlg.toRandGGMAlg_outputProb`, `thm_ggm_dl_cdh_ddh_quantum_local_bound`, `thm_ggm_mdl_quantum_local_bound` |

## Formalization Notes

1. **Staged source scope (`main.tex`, `arXiv:2307.03065`)**: The staged source file `main.tex` compiles the abstract and Section 1 (*The Adversarial Model*), ending before the later sections summarized in the abstract (quantum lower bounds for QGGM, hybrid lower bounds, QRACM lower bounds, and the quantum multiple discrete logarithm algorithm). Accordingly, this formalization covers 100% of the mathematical models, remarks, and theorems present in compiled `main.tex` (Section 1), including full self-contained proofs under standard Lean axioms of the Maurer–Shoup DL/CDH/DDH bounds (Theorem 1.1), Yun's `m`-MDL bound (Theorem 1.2), and their Remark 3 extension to quantum-local classical-query adversaries.
2. **Parameter regime for the `Ω(√(m|G|))` query corollary of Theorem 1.2 (`thm: GGM_MDL`, `main.tex:528-535`)**: The advantage bound `Adv_{m-MDL}(A) ≤ e · (e (Q + m + 1)^2 / (2 m |G|))^m` (`thm_ggm_mdl_lower_bound`) holds unconditionally for all prime-order groups `G`, all `m ≥ 1`, and all `Q ≥ 1`, and yields the unconditional lower bound `(√(2c) / e) √(m |G|) ≤ Q + m + 1` for any adversary with advantage `≥ c ∈ (0, 1]` (`thm_ggm_mdl_query_plus_m_lower_bound`). For the second sentence of Theorem 1.2 ("In particular, any constant-advantage algorithm in the GGM solving the `m`-MDL problem makes at least `Ω(√(m|G|))` group operations"), `thm_ggm_mdl_query_lower_bound` establishes `Q ≥ (√(2c) / (2e)) √(m |G|)` under the natural regime `m + 1 ≤ (√(2c) / (2e)) √(m |G|)` (which holds for every fixed `m ≥ 1` and all sufficiently large prime `|G|`, or whenever `m = o(|G|)`). Without restricting `m` relative to `|G|`, the deterministic table-lookup algorithm `mdlTableLookupAlg` computes `2, ..., |G| - 1` using `|G| - 2` group operation queries and recovers all `m` discrete logarithms via free equality queries with advantage `1`; `mdl_large_m_query_counterexample` proves that for any constant `C > 0` and any prime `p`, choosing `m` sufficiently large yields `Q = max (p - 2) 1 < C √(m p)` with advantage `1`, showing that restricting `m` relative to `|G|` is necessary.
