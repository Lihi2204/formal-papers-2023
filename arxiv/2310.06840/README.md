# Hyperdimensional Computing as a Rescue for Efficient Privacy-Preserving Machine Learning-as-a-Service (`arXiv:2310.06840`)

Lean 4 formalization of the mathematical definitions, homomorphic evaluation algorithms,
correctness and operation-count properties, fixed-point quantization bounds, and
honest-but-curious client-data confidentiality reduction of HE-HDC from Jaewoo Park,
Chenghao Quan, Hyungon Moon, and Jongeun Lee (`arXiv:2310.06840`).

All declarations live in `namespace Papers.arxiv_2310_06840` and are proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Hyperdimensional Computing as a Rescue for Efficient Privacy-Preserving Machine Learning-as-a-Service*
- **Author(s)**: Jaewoo Park, Chenghao Quan, Hyungon Moon, Jongeun Lee
- **Copyright**: Copyright © 2023 Jaewoo Park, Chenghao Quan, Hyungon Moon, Jongeun Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.06840 (`arXiv:2310.06840`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper (`arXiv:2310.06840`) is an applied privacy-preserving machine learning paper
without numbered theorem environments. Sections III–IV present the mathematical formulation of
hyperdimensional computing (HDC), the CKKS homomorphic reduce-sum and multi-ciphertext packing
algorithms, the division-elimination and matrix-vector multiplication reductions, rescale
skipping and fixed-point quantization, and the honest-but-curious MLaaS threat model; these
mathematical and algorithmic claims are formalized in full below. Section V reports empirical
runtime and MNIST classification-accuracy measurements on Microsoft SEAL, which are outside the
scope of formal proof.

## Modules & Correspondence to `main.tex`

| Module | Source Reference | Key Formalized Declarations (`Papers.arxiv_2310_06840.*`) |
| :--- | :--- | :--- |
| `HDC.lean` | §III.A Eqs. (1)–(5) (`main.tex:200–237`), §IV.B Eqs. (6)–(8) (`main.tex:402–427`) | `Hypervector`, `randomProjectionEncode`, `norm_randomProjectionEncode_le`, `accumulateClass`, `cosineSimilarity`, `abs_cosineSimilarity_le_one`, `iterativeUpdateCorrect`, `iterativeUpdateMispredicted`, `cosineSimilarity_iterativeUpdateCorrect_ge`, `normalizeHypervector`, `cosineSimilarity_eq_normalized_div_queryNorm`, `cosineSimilarity_le_iff_normalized_inner_le`, `isMaxOn_cosineSimilarity_iff_normalized_inner`, `classifyByScores`, `classifyCosine_eq_classifyNormalizedInner`, `classMatrix`, `mvmScores`, `mvmScores_classMatrix_apply`, `classifyCosine_eq_classifyMVM` |
| `ReduceSum.lean` | §III.B Fig. 1 (`main.tex:264–266, 285`), §IV.B Cases 1–2 (`main.tex:436–446`), §IV.C (`main.tex:469`) | `cyclicRotate`, `reduceSum`, `reduceSum_eq_sum`, `numCiphertexts`, `numCiphertexts_eq_ceil_two_mul_div`, `numCiphertexts_eq_one_of_le`, `packChunk`, `case1DotProduct_eq_inner`, `naiveChunkedDotProduct`, `heHdcChunkedDotProduct`, `heHdcChunkedDotProduct_eq_naive`, `heHdcChunkedDotProduct_eq_inner`, `CkksOp`, `evalCkksLast`, `heHdcChunkedProgram`, `naiveChunkedProgram`, `counts_reduceSumProgram`, `counts_heHdcChunkedProgram`, `counts_naiveChunkedProgram`, `evalCkksLast_heHdcChunkedProgram_eq_inner`, `evalCkksLast_naiveChunkedProgram_eq_heHdc`, `case2_rotation_and_addition_savings`, `maxMulDepth_heHdcChunkedProgram` |
| `CKKS.lean` | §III.B Tables I–II (`main.tex:249–309`), §IV.C (`main.tex:462–470`), §IV.D (`main.tex:478–485`) | `CkksCiphertext`, `ckksDecrypt`, `ckksAdd`, `ckksPtMul`, `ckksSum`, `ckksDecrypt_add`, `ckksDecrypt_ptMul`, `ckksDecrypt_sum_ptMul_noise`, `ckksDecrypt_negacyclicEquiv`, `CkksModulusChain`, `table2LogN11`–`table2LogN14`, `table2_all_support_rescaleSkippedHeHdc`, `table2_row1_row2_degrees`, `rescaleSkip_noiseless_preserves_classification`, `rescaleSkip_noisy_preserves_unique_argmax`, `quantizeInt`, `quantizeReal`, `quantizeHypervector`, `quantizedIntDotProduct_cast_eq`, `abs_quantizeReal_sub_le`, `norm_quantizeHypervector_sub_le`, `abs_inner_quantized_sub_le`, `quantized_rescaleSkip_modular_preserves_argmax` |
| `Privacy.lean` | §III.C (`main.tex:346–350`), §IV.A (`main.tex:364–375`) | `encryptChunks`, `serverViewGame`, `serverViewAdvantage`, `hopAdversary`, `serverViewAdvantage_le_sum_indCpaAdvantage`, `serverViewAdvantage_le_mul_indCpaAdvantage`, `heHdcClientChunks`, `heHdc_client_privacy`, `heHdc_client_privacy_case1` |
| `EndToEnd.lean` | §IV.A–IV.D (`main.tex:364–485`) | `heHdc_end_to_end_pipeline`, `witness_case2_heHdc_pipeline`, `witness_ckks_negacyclic_decrypt`, `witnessElGamalPKE`, `witness_privacy_elgamal_zmod7` |
| `../arxiv-2310.06840.lean` | Umbrella export | Re-exports all five modules above. |

## Upstream Carriers Reused

- **Mathlib**: `EuclideanSpace ℝ (Fin D)` (`Mathlib.Analysis.InnerProductSpace.PiL2`),
  `Matrix.mulVec` / `Matrix.vecMul` (`Mathlib.Data.Matrix.Mul`), `IsMaxOn`
  (`Mathlib.Order.Filter.Extr`), `Nat.ceil` (`Mathlib.Algebra.Order.Floor.Semiring`),
  `round` / `abs_sub_round` (`Mathlib.Algebra.Order.Round`), `ZMod.valMinAbs`
  (`Mathlib.Data.ZMod.ValMinAbs`).
- **TauCeti**: `TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt`
  (`TauCeti.Data.ZMod.ValMinAbs`) for exact no-overflow centered modular decoding.
- **CslibFrontier**: `Cslib.Negacyclic` (`CslibFrontier.Foundations.Algebra.Negacyclic`) and
  `Cslib.Crypto.negacyclicEquiv` (`CslibFrontier.Crypto.Computational.SIS.Polynomial`) for
  the CKKS ciphertext polynomial ring `(ZMod Q)[X] / (X^N + 1)`;
  `Cslib.Crypto.Protocols.ExplicitCoinPKE` (`CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin`),
  `Cslib.OracleComp.pi` / `Cslib.ProbComp.eval_bind_pi_update`
  (`CslibFrontier.Languages.Probabilistic.Vector`), and
  `Cslib.Crypto.Game.advantage_hybrid_le_sum` (`CslibFrontier.Crypto.Game.Hybrid`) for the
  honest-but-curious multi-ciphertext client-data confidentiality reduction.

## Formalization Notes

1. **Parameter correspondence in Section IV.D (`main.tex:480`, `arXiv:2310.06840`)**: Section
   IV.D states that `log q` must not exceed `54` with highest-precision modulus chain `(27, 27)`
   when the polynomial degree `N` is `4096`. By contrast, Table II (`main.tex:303–304`) and
   Section V.C (`main.tex:552`) assign `log₂ q = 54` and `(27, 27)` to `N = 2048` (`log₂ N = 11`),
   whereas `N = 4096` (`log₂ N = 12`) has `log₂ q = 109` and `(54, 54)`. The formalization
   follows Table II (`table2LogN11`–`table2LogN14`) and records both parameter rows in
   `table2_row1_row2_degrees`.
2. **Non-degenerate norm, tie-breaking, and no-overflow hypotheses**: Eliminating division by
   `‖h_q‖` and normalizing `C^l` (`main.tex:405–412`) require `h_q ≠ 0` and `C^l ≠ 0` so that
   the denominators are positive. Classification invariance is proved both independently of
   tie-breaking via `IsMaxOn` (`isMaxOn_cosineSimilarity_iff_normalized_inner`) and for the
   deterministic smallest-index maximizer `classifyByScores`. Rescale skipping with fixed-point
   quantization (`main.tex:469–470, 480`) is stated with explicit top-1 margin `γ > 0`,
   combined quantization-plus-CKKS error bound `< γ / 2`, and centered no-overflow bound
   `2 * |score| < Q`.
3. **Honest-but-curious client-data confidentiality**: Section III.C (`main.tex:349`) and
   Section IV.A (`main.tex:368`) describe confidentiality informally under an honest-but-curious
   server that sees only encrypted query hypervectors. `Privacy.lean` formalizes this as a
   quantitative `k`-hybrid reduction from multi-ciphertext server-view indistinguishability to
   single-ciphertext IND-CPA (`Cslib.Crypto.Protocols.ExplicitCoinPKE.indCpaAdvantage`), giving
   advantage at most `numCiphertexts D (2 ^ r) * ε` (`≤ ε` in Case 1).
