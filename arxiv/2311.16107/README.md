# Formalization of `arXiv:2311.16107`: Substitution Box Using Trigonometric Transformation

Lean 4 formalization of Kashif Ishaq and Awais Ahmed Qarni, *"An Innovative Design of Substitution Box Using Trigonometric Transformation"* (`arXiv:2311.16107`), inside `namespace Papers.arxiv_2311_16107` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Innovative Design of Substitution Box Using Trigonometric Transformation*
- **Author(s)**: Kashif Ishaq, Awais Ahmed Qarni
- **Copyright**: Copyright © 2023 Kashif Ishaq, Awais Ahmed Qarni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.16107 (`arXiv:2311.16107`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, general `m × n` S-box security criteria, real-analytic properties of the piecewise trigonometric chaotic map, analysis of literal Algorithm 01, and exact pure-kernel (`decide +kernel`) evaluations of the paper's tabulated `Initial S-Box` (`paper.tex`, Initial S-Box table) and the standard FIPS-197 AES S-box:

- **Confirmed on `Initial S-Box`**: bijectivity (`initialSBox_bijective`, `initialSBox_spn_bijective`), all 64 SAC entries to 4 decimal places (`initialSBox_sacEntry_matches_paper`, exact mean `2075 / 4096`), all 64 BIC-SAC entries (`initialSBox_bicSacEntry_matches_paper`) and Fig. 7 average `0.5066` (`initialSBox_avgBicSac_matches_paper`, exact mean `3631 / 7168`), Section f Linear Approximation Probability `0.1406` (`initialSBox_linearApproxProb = 9 / 64`, `initialSBox_linearApproxProb_matches_paper`), optimal algebraic degree `7` on all 8 coordinates (`initialSBox_coord_algebraicDegree`), and positive local Lyapunov expansion of `trigChaoticMap` on `(0, 1/2)` and `(1/2, π/2)` (`log_abs_deriv_trigChaoticMap_pos_of_lt`, `log_abs_deriv_trigChaoticMap_pos_of_gt`).
- **Refuted under standard Lean axioms**: five quantitative/algorithmic claims of `arXiv:2311.16107` are disproved unconditionally with concrete witnesses (see `## Formalization Notes` below).
- **Omitted source tables**: the paper refers to a heuristic-evolved "Final S-Box", Table 10, and figure images that are not present in `paper.tex`; accordingly, concrete table evaluations target the tabulated `Initial S-Box` and the FIPS-197 AES benchmark S-box.

## Modules

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2311_16107.lean`](Papers/arxiv_2311_16107/) | Root export module re-exporting all submodules. |
| [`Defs.lean`](Papers/arxiv_2311_16107/Defs.lean) | Core definitions (`SBox`, Walsh sums, nonlinearity, LAP, SAC, BIC-SAC, BIC-NL, DDT, DAP, ANF/algebraic degree, `trigChaoticMap`, literal Algorithm 01, verbatim `Initial S-Box`, AES S-box, and reported tables) + semantic API lemmas. |
| [`Theory.lean`](Papers/arxiv_2311_16107/Theory.lean) | General-`n` cryptographic theorems: Walsh–Fourier–Hamming bridges, Parseval, covering radius (`≤ 120`, balanced `≤ 118`), bijectivity ↔ balanced components, SPN bijectivity, LAP–nonlinearity duality, SAC/BIC-SAC Fourier-weight identities and divisibility, DDT invariants, and ANF degree bounds. |
| [`ChaoticMap.lean`](Papers/arxiv_2311_16107/ChaoticMap.lean) | Real-analytic derivatives, positive local Lyapunov expansion, jump discontinuity at `1/2`, and pole unboundedness near `π/2` for `trigChaoticMap`; constant-output degeneracy of literal Algorithm 01. |
| [`FastTransform.lean`](Papers/arxiv_2311_16107/FastTransform.lean) | Verified complete binary tree `BTree` representations and proved-sound general FWHT, FMT, and histogram algorithms. |
| [`BitPacked.lean`](Papers/arxiv_2311_16107/BitPacked.lean) | General `w`-bit lane arithmetic on `ℕ`, `BitString 8` index-bit bridges, and verified 256-bit packed Boolean operations (`flip256`, `popcount256`, `fmt256`). |
| [`SwarEngines.lean`](Papers/arxiv_2311_16107/SwarEngines.lean) | Pure-kernel 10-bit-lane SWAR FWHT (`swarFwht`, `checkAll255Walsh`) and 9-bit-lane SWAR DDT histogram (`histBytes9`, `checkAll255Ddt`) verifiers with full soundness proofs. |
| [`InitialSBoxEval.lean`](Papers/arxiv_2311_16107/InitialSBoxEval.lean) | Exact kernel evaluation of `Initial S-Box`: bijectivity, SPN lifting, fixed points `{77, 203}`, opposite fixed point `{195}`, coordinate nonlinearities, all 64 SAC and 64 BIC-SAC entries, DDT witness `(250, 71) ↦ 12`, algebraic degree `7`, and ANF nonzero counts. |
| [`ExhaustiveBounds.lean`](Papers/arxiv_2311_16107/ExhaustiveBounds.lean) | Exhaustive 255-mask Walsh/LAP (`72`, vectorial NL `92`, LAP `9/64`, BIC-NL `≥ 92`), exhaustive 255-difference DDT/DAP (`12`, `3/64`), and FIPS-197 AES S-box verification (`NL = 112`, LAP `1/16`). |

## Upstream Reuse

The formalization directly builds on canonical carriers and theorems from `Cslib`, `CslibFrontier`, and `Mathlib`:

- **`Cslib`**: `Cslib.Foundations.Data.BitString` (`Cslib.BitString`, `Cslib.BitString.equivFin`, `Cslib.BitString.val_equivFin_eq_sum`, `Cslib.BitString.val_equivFin_false`).
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Data.BitString.Basic` (`Cslib.BooleanFunction`, `Cslib.BitString.signVal`),
  - `CslibFrontier.Foundations.Data.BitString.Parity.DotProduct` (`⬝ᵥ`, `single_dotProduct`, `zero_dotProduct`),
  - `CslibFrontier.Foundations.BooleanAnalysis.Fourier` (`Cslib.BitString.fourierCoeff`, `Cslib.BitString.parityOn`, Parseval identity),
  - `CslibFrontier.Foundations.BooleanAnalysis.Influence` (`Cslib.BitString.influence`, `Cslib.BitString.totalInfluence`, Fourier-weight identities),
  - `CslibFrontier.Foundations.BooleanAnalysis.Mobius` (Möbius inversion on `ZMod 2` for ANF reconstruction),
  - `CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks` (`Cslib.Crypto.SPN.SPNState`, `Cslib.Crypto.SPN.spnNetworkEquiv`, `Cslib.Crypto.SPN.bijective_spnNetworkEquiv`).
- **`Mathlib`**: `Mathlib.InformationTheory.Hamming` (`hammingDist`), `Mathlib.Analysis.SpecialFunctions.Trigonometric.*`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`, `Mathlib.Analysis.Calculus.Deriv.Basic`, `Mathlib.Data.ZMod.Basic`.

## Key Formalized Results

| Paper Section (`paper.tex`) | Key Lean Declarations (`namespace Papers.arxiv_2311_16107`) |
| :--- | :--- |
| Introduction & Background: S-box, SPN, Algebraic Degree, Differential Uniformity (`paper.tex`, Introduction & Background) | `SBox`, `spn_bijective_of_sbox`, `anf_reconstruction`, `algebraicDegree_le_sub_one_of_balanced`, `coord_algebraicDegree_le_sub_one_of_bijective`, `initialSBox_coord_algebraicDegree`, `initialSBox_coord_anfNonzeroCount` |
| Piecewise Trigonometric Chaotic Map & Lyapunov Expansion (`paper.tex`, Eq. (1)) | `trigChaoticMap`, `hasDerivAt_trigChaoticMap_of_lt`, `log_abs_deriv_trigChaoticMap_pos_of_lt`, `hasDerivAt_trigChaoticMap_of_gt`, `log_abs_deriv_trigChaoticMap_pos_of_gt`, `trigChaoticMap_not_continuousAt_half_zero`, `trigChaoticMap_unbounded_below_near_pi_div_two` |
| Algorithm 01 (`paper.tex`, Algorithm 01) | `algorithm01Byte`, `algorithm01Output`, `algorithm01Output_const`, `algorithm01_sbox_not_bijective`, `algorithm01_coordNonlinearity_zero`, `algorithm01_sacEntry_zero`, `algorithm01_differentialUniformity_eq_256` |
| Section a: Bijectivity (`paper.tex`, Section a & Initial S-Box table) | `bijective_iff_components_balanced`, `initialSBox_bijective`, `initialSBoxPerm`, `initialSBox_spn_bijective` |
| Section b: Nonlinearity & Table 3 (`paper.tex`, Section b & Table 3) | `boolNonlinearity_le_hammingDist_affine`, `exists_affine_hammingDist_eq_boolNonlinearity`, `parseval_walshSum`, `covering_radius_bound`, `boolNonlinearity_eight_le_120`, `balanced_boolNonlinearity_eight_le_118`, `initialSBox_coordNonlinearity`, `initialSBox_avgCoordNonlinearity`, `initialSBox_coordNonlinearity_ne_paperNlValues`, `initialSBox_vectorialNonlinearity` |
| Section c: Fixed Points (`paper.tex`, Section c) | `initialSBoxByte_fixed_77`, `initialSBoxByte_fixed_203`, `initialSBox_not_fixedPointFree`, `initialSBox_fixedPoints_eq`, `initialSBox_card_fixedPoints`, `initialSBox_oppositeFixedPoints_eq` |
| Section d: Strict Avalanche Criterion (`paper.tex`, Section d) | `sacEntry_eq_influence`, `sacEntry_eq_fourier_weight`, `even_sacCount`, `four_dvd_sacCount_of_balanced`, `initialSBox_sacCount_eq_matrix`, `initialSBox_sacEntry_matches_paper`, `initialSBox_avgSac` |
| Section e & Fig. 7: Bit Independence Criterion (`paper.tex`, Section e & Fig. 7) | `bicSacEntry_symm`, `bicSacEntry_eq_fourier_weight`, `initialSBox_bicSacCount_eq_matrix`, `initialSBox_bicSacEntry_matches_paper`, `initialSBox_avgBicSac`, `initialSBox_avgBicSac_matches_paper`, `initialSBox_bicNl_ge_92` |
| Section f: Linear Approximation Probability (`paper.tex`, Section f) | `linearBias_eq_abs_walshSum_div`, `linearApproxProb_eq_sub_vectorialNonlinearity`, `initialSBox_walsh_251_196`, `initialSBox_maxNontrivialWalsh`, `initialSBox_linearApproxProb`, `initialSBox_linearApproxProb_matches_paper` |
| Section g: Differential Approximation Probability & DDT (`paper.tex`, Section g) | `sum_ddtEntry_eq_two_pow`, `even_ddtEntry_of_ne_zero`, `even_differentialUniformity`, `two_le_differentialUniformity_of_bijective`, `differentialUniformity_symm`, `initialSBox_ddt_250_71`, `initialSBox_differentialUniformity_ge_12`, `initialSBox_differentialUniformity`, `initialSBox_differentialApproxProb`, `initialSBox_differentialUniformity_refutes_paper` |
| Conclusion: `109.5` Nonlinearity Optimality Claim (`paper.tex`, Conclusion) | `aesSBox_bijective`, `aesSBox_coordNonlinearity`, `aesSBox_avgCoordNonlinearity`, `aesSBox_maxNontrivialWalsh`, `aesSBox_vectorialNonlinearity`, `aesSBox_linearApproxProb`, `aesSBox_refutes_109_5_optimality` |

## Formalization Notes

### Refuted Source Claims

All five refutations below are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the verbatim objects from `paper.tex` (`arXiv:2311.16107`):

- **Algorithm 01 (`paper.tex`, Algorithm 01)** — disproved by `Papers.arxiv_2311_16107.algorithm01_sbox_not_bijective` (`Papers.arxiv_2311_16107.algorithm01Output_const`, `Papers.arxiv_2311_16107.algorithm01Output_not_bijective`, `Papers.arxiv_2311_16107.algorithm01_coordNonlinearity_zero`, `Papers.arxiv_2311_16107.algorithm01_sacEntry_zero`, `Papers.arxiv_2311_16107.algorithm01_differentialUniformity_eq_256`). In the printed pseudocode (`paper.tex`, Algorithm 01), neither `Xn` nor `Xa` is updated inside the `WHILE` loop and `W`/`Y` are unused when assigning `S[Loc]`, so for every real parameter pair `(xa, B)` (including `0 < X < 1`, `0 < A < 2`, `0 < B < 10^9`), the literal algorithm emits a constant 256-entry array with nonlinearity `0`, SAC `0`, and differential uniformity `256`.
- **Table 3 (`paper.tex`, Section b / Table 3)** — disproved by `Papers.arxiv_2311_16107.initialSBox_coordNonlinearity_ne_paperNlValues` (`Papers.arxiv_2311_16107.initialSBox_coordNonlinearity`, `Papers.arxiv_2311_16107.initialSBox_avgCoordNonlinearity`, `Papers.arxiv_2311_16107.initialSBox_vectorialNonlinearity`). Section b / Table 3 lists the eight coordinate nonlinearities as `[106, 106, 106, 106, 106, 108, 106, 108]` (average `106.5`), whereas direct kernel evaluation of the tabulated `Initial S-Box` gives `[106, 106, 106, 106, 106, 106, 104, 108]` (average `106`, vectorial nonlinearity `92`), refuting Table 3 at coordinates `5` and `6`.
- **Section c Fixed Points (`paper.tex`, Section c)** — disproved by `Papers.arxiv_2311_16107.initialSBox_not_fixedPointFree` (`Papers.arxiv_2311_16107.initialSBoxByte_fixed_77`, `Papers.arxiv_2311_16107.initialSBoxByte_fixed_203`, `Papers.arxiv_2311_16107.initialSBox_fixedPoints_eq`, `Papers.arxiv_2311_16107.initialSBox_card_fixedPoints`, `Papers.arxiv_2311_16107.initialSBox_oppositeFixedPoints_eq`). Note that `paper.tex` literally writes "no fixed points in the final S-Box" (which is unprinted in the paper), while `initialSBox_not_fixedPointFree` proves that the tabulated `Initial S-Box` fixes `77` (`row 4, col 13`) and `203` (`row 12, col 11`), with exact fixed-point set `{77, 203}` (cardinality `2`) and opposite fixed-point set `{195}`.
- **Section g DDT Table (`paper.tex`, Section g)** — disproved by `Papers.arxiv_2311_16107.initialSBox_differentialUniformity_refutes_paper` (`Papers.arxiv_2311_16107.initialSBox_ddt_250_71`, `Papers.arxiv_2311_16107.initialSBox_differentialUniformity`, `Papers.arxiv_2311_16107.initialSBox_differentialApproxProb`). The 16×16 DDT summary table (`paper.tex`, Section g) has maximum entry `10`, whereas `Initial S-Box` has `DDT(250, 71) = 12` and exact differential uniformity `12` (`DAP = 3 / 64 = 0.046875`).
- **Conclusion 109.5 Optimality Claim (`paper.tex`, Conclusion)** — disproved by `Papers.arxiv_2311_16107.aesSBox_refutes_109_5_optimality` (`Papers.arxiv_2311_16107.aesSBox_bijective`, `Papers.arxiv_2311_16107.aesSBox_coordNonlinearity`, `Papers.arxiv_2311_16107.aesSBox_avgCoordNonlinearity`, `Papers.arxiv_2311_16107.aesSBox_vectorialNonlinearity`). The Conclusion claims `109.5` is the highest nonlinearity score of any available S-box, whereas the standard bijective FIPS-197 AES S-box achieves coordinate nonlinearity `112`, mean coordinate nonlinearity `112`, and vectorial nonlinearity `112`, strictly exceeding `109.5`.

Downstream results not formalized (depend on refuted Algorithm 01 or on the unprinted Final S-Box): concrete numeric evaluations of the paper's heuristic-evolved "Final S-Box" (`paper.tex`, Sections c, f, Efficiency Analysis, and Conclusion), Table 10 timing benchmarks (`paper.tex`, Efficiency Analysis), and comparative figures referenced via missing image paths cannot be verified directly because the Final S-Box lookup table and image assets are absent from `paper.tex`.

### Conventions & Modeling Notes

- **SAC table bit-indexing convention (`paper.tex`, Section d)**: Under the nibble-swapped input-bit row permutation `r ↦ (r + 4) % 8` (pairing high-nibble rows `4..7` first and low-nibble rows `0..3` second in `BitString.equivFin 8` LSB-first order), every one of the 64 entries of `Initial S-Box` matches the 8×8 SAC table in Section d to exact 4-decimal rounding (`Papers.arxiv_2311_16107.initialSBox_sacEntry_matches_paper`), with exact mean `2075 / 4096 ≈ 0.5065918` (`Papers.arxiv_2311_16107.initialSBox_avgSac`). Likewise, all 64 BIC-SAC entries of `Initial S-Box` match Fig. 7 to 4 decimal places (`Papers.arxiv_2311_16107.initialSBox_bicSacEntry_matches_paper`), and the exact mean `3631 / 7168 ≈ 0.5065569` matches the Fig. 7 caption `0.5066` (`Papers.arxiv_2311_16107.initialSBox_avgBicSac_matches_paper`).
- **Algebraic degree terminology (`paper.tex`, Introduction & Background)**: The Introduction states that algebraic degree is "the count of the coefficient that has a non-zero value", whereas standard S-box cryptanalysis defines algebraic degree as the maximum Hamming weight among monomials with nonzero ANF coefficient. Both quantities are formalized (`algebraicDegree` and `anfNonzeroCount`): for `Initial S-Box`, every coordinate achieves the maximal balanced algebraic degree `7` (`Papers.arxiv_2311_16107.initialSBox_coord_algebraicDegree`), while the nonzero ANF monomial counts across the 8 coordinates are `[128, 126, 119, 126, 133, 123, 114, 119]` (`Papers.arxiv_2311_16107.initialSBox_coord_anfNonzeroCount`).
- **Piecewise trigonometric map domain and singularities (`paper.tex`, Eq. (1))**: In the display equation, the upper branch uses `0.52 + Xn + sin²(A * Xn)` for `x < 0.5` and the lower branch writes `1.5f + A / 2.0 - tan(Xn)` (formalized with the real literal `1.5`, interpreting the trailing `f` as a C/C++ float suffix). The map has positive local Lyapunov expansion `log |T_A'(x)| > 0` on `(0, 1/2)` for `0 < A ≤ π` (`Papers.arxiv_2311_16107.log_abs_deriv_trigChaoticMap_pos_of_lt`) and on `(1/2, π/2)` (`Papers.arxiv_2311_16107.log_abs_deriv_trigChaoticMap_pos_of_gt`), exhibits a jump discontinuity at `x = 1/2` (`Papers.arxiv_2311_16107.trigChaoticMap_not_continuousAt_half_zero`), and is unbounded below as `x → (π/2)⁻` (`Papers.arxiv_2311_16107.trigChaoticMap_unbounded_below_near_pi_div_two`).
- **Editorial remarks on the source text (`paper.tex`, arXiv:2311.16107)**: Section a repeats the Bifurcation paragraph, Section g repeats Section f's LAP narrative around the DDT table, and the Conclusion writes "propose a way to construct a non-bijective S-box" before referring to "the generated bijective S-boxes". The formalization follows the standard mathematical definitions of bijectivity, LAP, and DDT throughout.
