# Efficient Skip Connections Realization for Secure Inference on Encrypted Data

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, observations, algebraic
identities, and homomorphic-encryption (HE) depth and bootstrapping results in
Nir Drucker and Itamar Zimerman, *Efficient Skip Connections Realization for Secure Inference on
Encrypted Data* (`arXiv:2306.06736`, DOI: `10.1007/978-3-031-34671-2_5`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This package formalizes every mathematical definition, observation, algebraic identity,
polynomial-representability result, and leveled-HE chain-index / bootstrapping scaling claim from
Sections 2–4 of `main.tex` (`arXiv:2306.06736`), together with
non-degenerate intended-domain witnesses. The empirical CIFAR-10 PyTorch training curves and
HElayers simulator CPU-time measurements reported in Section 4 (Tables 1–2 and Figures 1–3) are
experimental benchmarks rather than mathematical theorems and are not formalized as numerical
axioms; however, the bootstrap-count invariance and separation theorems mathematically explain the
exact bootstrap-count equalities and reductions observed in Tables 1 and 2.

## Source & Attribution

- **Title**: *Efficient Skip Connections Realization for Secure Inference on Encrypted Data*
- **Author(s)**: Nir Drucker, Itamar Zimerman
- **Copyright**: Copyright © 2023 Nir Drucker, Itamar Zimerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.06736 (`arXiv:2306.06736`); DOI: https://doi.org/10.1007/978-3-031-34671-2_5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Correspondence with Source

All declarations live in `namespace Papers.arxiv_2306_06736` and are re-exported by
`Papers/arxiv_2306_06736.lean`.

| Source reference (`main.tex`) | Module | Main Lean declarations |
| :--- | :--- | :--- |
| Section 2 (`main.tex:358-367`): exact, approximate (CKKS), and SIMD HE | `HomomorphicEncryption.lean` | `ExactHEScheme`, `CircuitHEScheme`, `CircuitHEScheme.eval_circuit_decrypt`, `CircuitHEScheme.eval_circuit_decrypt_simd`, `ApproxHEScheme`, `ApproxHEScheme.ofExact`, `polynomialMaskScheme_nonvacuous`, `polynomialNoiseApproxScheme_nonvacuous` |
| Section 2 (`main.tex:362-367`): `CIdx`, `ReScale`, `Bootstrap`, fan-out, tile-tensor reshaping, arithmetic-circuit depth | `ChainIndex.lean` | `LeveledCiphertext`, `TiledCiphertext`, `AlignStrategy`, `alignAndAdd`, `alignAndMul`, `fanout_prebootstrap_fewer_bootstraps`, `tileReshapeCost_eq_zero_of_eq`, `cidxInterpretation`, `leveledArithInterpretation`, `eval_leveledArith_fresh_correct`, `circuitMulDepth_le_depth`, `circuitMulDepth_comp_le` |
| Section 3.1 (`main.tex:378-385`): Observation 1 (Observation 3.1 of [e2e]) | `ChainIndex.lean` | `skipConnection`, `heSkipConnection`, `observation_3_1_part1`, `observation_3_1_part2_alignment_cost`, `observation_3_1_part2_depth_increase`, `observation_3_1_part2_post_layer_increase`, `observation_3_1`, `observation_3_1_nonvacuous` |
| Section 3.1 (`main.tex:387`, `402`): Dirac parameterization (matrix and 2D stride-1 convolution) & zero HE depth overhead | `DiracParameterization.lean` | `resnetLayer`, `diracWeight`, `diracLinearLayer`, `diracLinearLayer_eq_add`, `diracLinearLayer_eq_pointwise`, `ConvKernel2D`, `conv2D`, `diracConvKernel2D`, `diracConv2DLayer_eq_add`, `conv2D_one_by_one`, `dirac_zero_extra_depth_and_cost`, `diracConv2D_zero_extra_depth_and_cost`, `resnet_skip_incurs_alignment_overhead`, `diracConv2D_nonvacuous` |
| Section 3.1 (`main.tex:402`) & Section 4 (`main.tex:408`, Table 2): non-polynomiality of ReLU / MaxPool, AVGPooling, polynomial activation depth | `HEFriendlyLayers.lean` | `relu_not_polynomial`, `maxPool_not_mvPolynomial`, `avgPool_is_mvPolynomial`, `avgPool_is_affine`, `mvPolynomial_totalDegree_le_two_pow_mulDepth`, `univariate_poly_mulDepth_lower_bound`, `table2_activation_degree_depth_bounds`, `powTwoPowCircuit_spec`, `polyRangeCircuit_computes_poly`, `degree8_activation_witness` |
| Section 3.1 (`main.tex:387`, `395-403`) & Section 4 (`main.tex:408`, `464`): shared-source skip connections vs. vanilla mid-term skip connections | `SharedSourceSkip.lean` | `ExecState`, `execSkiplessNet`, `execSharedSourceNet`, `execVanillaSkipNet`, `sharedSource_eq_skipless_of_low_source`, `sharedSource_fresh_eq_skipless`, `sharedSource_bootstraps_independent_of_connections`, `sharedSource_zero_reshapes_of_matching_shapes`, `vanillaSkip_bootstrapHigh_bootstraps_linear`, `vanillaSkip_rescaleLow_bootstraps_separation`, `modifiedResNet50_fourStage_witness` |

## Upstream Libraries Used

- **`Cslib`**: `Cslib.Circuits.Circuit`, `Cslib.Circuits.Program`, `Cslib.Circuits.Wire`,
  `Cslib.Circuits.Homomorphism`, `Cslib.Circuits.Circuit.map_eval`,
  `Cslib.Circuits.Circuit.comp`, `Cslib.Circuits.Circuit.append`, `Cslib.Circuits.Circuit.depth`.
- **`CslibFrontier`**: `Cslib.Circuits.ArithOp`, `Cslib.Circuits.arithSignature`,
  `Cslib.Circuits.arithInterpretation`, `Cslib.Circuits.arithInterpretationWith`,
  `Cslib.Circuits.affineInterpretation`, `Cslib.Circuits.Circuit.eval_arithInterpretationWith_mvPolynomial`,
  `Cslib.Circuits.Program.wire_induction`.
- **`Mathlib`**: `RingHom`, `IsStrictOrderedRing`, `Matrix.diagonal`, `Matrix.mulVec`, `Polynomial`,
  `Polynomial.eq_zero_of_infinite_isRoot`, `MvPolynomial.totalDegree`, `Nat.clog`, `Nat.dist`.

## Formalization Notes

- **Approximate HE (CKKS) carrier (`main.tex:360`)**: `ApproxHEScheme` is formalized over an
  arbitrary linearly ordered ring `[Ring R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]`
  (generalizing `ℝ`, directly matching `|x - Dec(Enc(x))| ≤ ε`). The non-vacuity witness
  `polynomialNoiseApproxScheme` constructs a strictly approximate (`dec (enc 0) ≠ 0`) scheme
  satisfying the approximate equations globally on `ℝ`.
- **Shared-source chain-index condition (`main.tex:387`, `402`, `408`, Table 2)**:
  `sharedSource_eq_skipless_of_low_source` makes explicit the condition under which shared-source
  skip connections add zero bootstraps—namely that each shared-source branch enters at chain index
  `d_src` no larger than the trunk chain index at its merge point (which holds unconditionally when
  the initial branch is computed on the client side at `CIdx = 0` in the split-network setting of
  `main.tex:402`, formalized by `sharedSource_fresh_eq_skipless`). This explains both the exact
  bootstrap equality observed in Table 1 / Table 2 for degrees 4 (`784 = 784`) and 8
  (`1,888 = 1,888`) and why a higher-`CIdx` server-side branch can incur extra bootstraps when the
  trunk has recently bootstrapped (as in Table 2, degree 2: `1,480` vs. `1,304`).
- **Dirac parameterization convolution setting (`main.tex:387`, `402`)**: Both the matrix equation
  `σ((diag(a) I + W) x) = σ(diag(a) x + W x)` (`diracLinearLayer_eq_add`) and its stride-1
  multi-channel 2D convolutional counterpart (`diracConv2DLayer_eq_add`) are formalized over an
  arbitrary semiring `R`, directly reflecting the stride-1 convolutional blocks modified in
  ResNet50 (`main.tex:402`).
