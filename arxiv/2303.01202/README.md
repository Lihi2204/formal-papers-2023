# A Survey of Fusion Frames in Hilbert Spaces (`arXiv:2303.01202v1`)

Lean 4 formalization of *A Survey of Fusion Frames in Hilbert Spaces* by Lukas Köhldorfer, Peter
Balazs, Pete Casazza, Sigrid Heineken, Clara Hollomey, Patricia Morillas, and Mitra Shamsabadi
(`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2303_01202`.

## Formalization Notes

This document records five repairable statement discrepancies observed while formalizing
*A Survey of Fusion Frames in Hilbert Spaces* (`arXiv:2303.01202v1`, `Main.tex`). In each case,
both a Hilbert-space counterexample to the literal unguarded statement and the sharp repaired
statement (together with all downstream results) are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2303_01202`.

### 1. Weight Constant in the Infinite Constant-Subspace Remark (`Main.tex:442`, `arXiv:2303.01202v1`)

- **Source statement**: Following Lemma 1 (`Main.tex:441–443`), the remark writes that if
  `v = (v_i)_{i ∈ I} ∈ ℓ²(I)` has `‖v‖_2 = 1`, then `(H, v_i)_{i ∈ I}` is a Parseval fusion frame
  for `H`, and illustrates this with `(H, 2^{-n})_{n=1}^∞`.
- **Note**: For `n ≥ 1`, `∑_{n=1}^∞ (2^{-n})^2 = ∑_{n=1}^∞ 4^{-n} = 1/3 ≠ 1`, so
  `(H, 2^{-n})_{n=1}^∞` is `(1/3)`-tight rather than Parseval on any nontrivial Hilbert space `H`.
  Using `v_n = (1 / √2)^n` (`n ≥ 1`) gives `∑_{n=1}^∞ v_n^2 = 1` and yields a Parseval fusion frame.
- **Formalization**:
  - Counterexample (`[Nontrivial H]`): `Papers.arxiv_2303_01202.not_isParsevalFusionFrame_inv_pow_two`
  - `(1/3)`-tightness of `(H, 2^{-(n+1)})_{n ∈ ℕ}`:
    `Papers.arxiv_2303_01202.isTightFusionFrameWithBound_one_third_inv_pow_two`
  - Parseval property of `(H, (1/√2)^{n+1})_{n ∈ ℕ}` (and general unit-`ℓ²` weights):
    `Papers.arxiv_2303_01202.isParsevalFusionFrame_inv_sqrt_two`,
    `Papers.arxiv_2303_01202.isParsevalFusionFrame_const_top_of_norm_sq_sum_eq_one`

### 2. Uniform Local-Dual Upper Bound in Cascaded Dual Reconstruction (`Main.tex:569–588`, `arXiv:2303.01202v1`)

- **Source statement**: Lemma 4 (`Main.tex:569–588`) lets `(V_i, v_i, f^{(i)})_{i ∈ I}` be a fusion
  frame system and lets `\tilde{f}^{(i)}` be an arbitrary dual frame of `f^{(i)}` in `V_i` for each
  `i ∈ I`, claiming that `(S_V⁻¹ (v_i \tilde{f}_{ij}))` is a dual frame of `(v_i f_{ij})` in `H`.
- **Note**: When `I` is infinite, Definition 3 bounds the primal local frame bounds
  `0 < A ≤ A_i ≤ B_i ≤ B < ∞`, which guarantees a uniform upper bound `(A⁻¹)` for the *canonical*
  local duals `S_{f^{(i)}}⁻¹ f^{(i)}`, whereas arbitrary alternate local duals `\tilde{f}^{(i)}` in
  `dim(V_i) ≥ 2` can have unbounded upper Bessel constants `B_i^d → ∞` so that neither
  `(v_i \tilde{f}_{ij})` nor `(S_V⁻¹ (v_i \tilde{f}_{ij}))` is Bessel in `H` (note that the authors
  explicitly include this uniform dual bound `sup_i B_i^d < ∞` when defining dual fusion frame
  systems in Subsection 6.3, `Main.tex:1700–1702`).
- **Formalization**:
  - Counterexample on `ℓ²(ℕ × Fin 2, 𝕜)`: `Papers.arxiv_2303_01202.exists_fusionFrameSystem_dual_not_bessel`
  - Repaired cascaded dual theorem (with uniform upper Bessel bound `B_d` on `\tilde{f}^{(i)}`):
    `Papers.arxiv_2303_01202.global_dual_frame_of_fusionFrameSystem`,
    `Papers.arxiv_2303_01202.fusionFrameCLM_eq_synthesis_comp_analysis_of_dual`
  - Unconditional corollaries for `[Finite I]` and for canonical local duals:
    `Papers.arxiv_2303_01202.global_dual_frame_of_fusionFrameSystem_of_finite`,
    `Papers.arxiv_2303_01202.global_dual_frame_of_canonical_local_duals`

### 3. Closedness of `V_k + \overline{\mathrm{span}}_{i ≠ k} V_i` in Subspace Minimality (`Main.tex:1035–1064`, `arXiv:2303.01202v1`)

- **Source statement**: Proposition 4 (`Main.tex:1035–1040`) states that if `φ^{(i)}` is a Riesz
  basis for `V_i` for every `i ∈ I`, then `(V_i)_{i ∈ I}` is minimal
  (`V_k ∩ \overline{\mathrm{span}}_{i ≠ k}(V_i) = {0}`) if and only if the combined family
  `(φ_{ij})_{i ∈ I, j ∈ J_i}` is minimal in `H`.
- **Note**: In the proof of `(i) ⇒ (ii)` (`Main.tex:1043–1053`), `φ_{km} ∈ \overline{\mathrm{span}}((φ_{kl})_{l ≠ m} ∪ (φ_{ij})_{i ≠ k})`
  implies `φ_{km} ∈ \overline{V_k + \overline{\mathrm{span}}_{i ≠ k}(V_i)}`, which equals the
  algebraic sum `\mathrm{span}_{l ≠ m}(φ_{kl}) + \overline{\mathrm{span}}_{i ≠ k}(V_i)` only when
  `V_k + \overline{\mathrm{span}}_{i ≠ k}(V_i)` is closed in `H`. In `ℓ²(ℕ, 𝕜)`, two closed
  infinite-dimensional subspaces `V_0, V_1` at zero Friedrichs angle satisfy `V_0 ∩ V_1 = {0}` while
  admitting local orthonormal bases whose union is not minimal. (Note that Theorem 16 is unaffected
  because there `(V, v)` is assumed to be a fusion frame.)
- **Formalization**:
  - Counterexample on `ℓ²(ℕ, 𝕜)`:
    `Papers.arxiv_2303_01202.exists_minimalSubspaceFamily_orthonormalBasis_not_isMinimalFamily`
  - Unconditional `(ii) ⇒ (i)`: `Papers.arxiv_2303_01202.isMinimalSubspaceFamily_of_isMinimalFamily`
  - Sharp repaired equivalence under closedness of `V_k ⊔ (⨆_{i ≠ k} V_i).topologicalClosure` (plus
    automatic specializations when `V_k` is finite-dimensional or `H` is finite-dimensional):
    `Papers.arxiv_2303_01202.isMinimalSubspaceFamily_iff_isMinimalFamily_of_isClosed_sup`,
    `Papers.arxiv_2303_01202.isMinimalSubspaceFamily_iff_isMinimalFamily_of_finiteDimensional`

### 4. Fiberwise Block vs. Ambient Moore–Penrose Bound for Left-Inverse Duals (`Main.tex:2000–2081`, `arXiv:2303.01202v1`)

- **Source statement**: Proposition 10 (`Main.tex:2000–2053`) and Proposition 11
  (`Main.tex:2058–2081`) define `W_i = L(C_{H, i}^*(H))` for a bounded left inverse
  `L ∈ \mathcal{L}(K_H^2, H)` of `C_V` and claim that `W_i` is closed (`Main.tex:2010`) and that
  `(w_i⁻¹ L C_{H, i}^* \tilde{φ}_{ij})` has lower frame bound `‖L^†‖⁻² \tilde{A}_i / w_i²`
  (`Main.tex:2015–2016`, citing the closed-range frame-image bound).
- **Note**: Even when `L` is surjective (hence has closed range `H`), an individual coordinate
  restriction `L_i = L ∘ C_{H, i}^* : H → H` need not have closed range, and when each `L_i` has
  closed range, the closed-range frame-image bound applies to `L_i` rather than `L`, yielding
  the lower bound `‖L_i^†‖⁻² \tilde{A}_i / w_i²`. On `ℝ²` (`|I| = 2`), `‖L_i^†‖` can strictly exceed
  `‖L^†‖`, making the claimed lower constant `‖L^†‖⁻² \tilde{A}_i / w_i²` strictly too large.
- **Formalization**:
  - Counterexample showing `‖L^†‖⁻² >` optimal fiberwise lower bound even on `ℝ²`:
    `Papers.arxiv_2303_01202.exists_leftInverse_ambient_moorePenrose_bound_strict_gt`
  - Sharp amended theorems under closed range of `L_i` and uniform fiberwise Moore–Penrose bound:
    `Papers.arxiv_2303_01202.isCompPreservingDualFusionFrame_leftInv_of_uniform_blockMP`,
    `Papers.arxiv_2303_01202.isDualFusionFrameSystem_leftInv_of_uniform_blockMP`,
    `Papers.arxiv_2303_01202.isDualFusionFrameSystem_leftInv_canonicalLocalDual_of_uniform_blockMP`

### 5. Non-Triviality of Subspaces `V_i ≠ {0}` in Finite-Dimensional Fusion Riesz Bases (`Main.tex:2629`, `arXiv:2303.01202v1`)

- **Source statement**: Proposition 14(ii) (`Main.tex:2625–2630`) states that a finite family
  `V = (V_i, v_i)_{i=1}^K` of subspaces of `H^L` with weights `v_i > 0` is a fusion Riesz basis for
  `H^L` if and only if `\mathrm{span} \bigcup_{i=1}^K V_i = H^L` and `∑_{i=1}^K \dim(V_i) = L`.
- **Note**: Definition 4 (`Main.tex:930`) explicitly requires every subspace in a fusion Riesz
  basis to be non-trivial (`V_i ≠ {0}`), whereas appending a zero subspace `V_2 = {0}` preserves
  both `\mathrm{span} \bigcup_i V_i = H^L` and `∑_i \dim(V_i) = L` while violating `V_i ≠ {0}`.
- **Formalization**:
  - Counterexample (`V = ![⊤, ⊥]` on `EuclideanSpace 𝕜 (Fin 1)`):
    `Papers.arxiv_2303_01202.exists_iSup_eq_top_sum_finrank_eq_not_isFusionRieszBasis`
  - Unconditional characterization (including `∀ i, V i ≠ ⊥`) and specialization under `∀ i, V i ≠ ⊥`:
    `Papers.arxiv_2303_01202.isFusionRieszBasis_iff_ne_bot_and_iSup_and_sum_finrank`,
    `Papers.arxiv_2303_01202.isFusionRieszBasis_iff_iSup_and_sum_finrank_of_ne_bot`

## Source & Attribution

- **Title**: *A Survey of Fusion Frames in Hilbert Spaces*
- **Author(s)**: Lukas Köhldorfer, Peter Balazs, Pete Casazza, Sigrid Heineken, Clara Hollomey, Patricia Morillas, Mitra Shamsabadi
- **Copyright**: Copyright © 2023 Lukas Köhldorfer, Peter Balazs, Pete Casazza, Sigrid Heineken, Clara Hollomey, Patricia Morillas, Mitra Shamsabadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.01202 (`arXiv:2303.01202v1`); DOI: https://doi.org/10.1007/978-3-031-41130-4_11; Sampling, Approximation, and Signal Analysis (Harmonic Analysis in the Spirit of J. Rowland Higgins), S. Casey, M. Dodson, J. Paulo, J. Ferreira and A. Zayed (Eds.) (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and concrete Hilbert-space
examples across Sections 2–7 and the mathematical formulations of Section 8 of `arXiv:2303.01202v1`
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Throughout
Sections 2–6 (and in the Richardson frame algorithm of Section 7), carriers are general complete
Hilbert spaces `[RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]` over
arbitrary index types `I`; `[FiniteDimensional 𝕜 H]` and `[Fintype I]` are assumed only where the
source restricts to finite-dimensional spaces or finite index sets.

Software-implementation descriptions for the MATLAB/Octave LTFAT toolbox (`frame`, `fuana`, `fusyn`,
`fudual`), numerical plots (Figures 1–7), and the topical reading list in Section 9 (`Further study`)
do not state additional mathematical theorems beyond the projection formula, three-dimensional
example, and region-selected mixed frame system formalized in `FiniteDimensional.lean`.

Five repairable statement discrepancies in `arXiv:2303.01202v1` (missing uniform local-dual bound
over infinite index sets, missing closed-sum hypothesis in infinite-dimensional subspace minimality,
fiberwise vs. ambient Moore–Penrose norm in left-inverse dual frame bounds, non-triviality `V_i ≠ ⊥`
in finite-dimensional fusion Riesz bases, and a weight scaling constant `(1/√2)^n` vs. `2^{-n}`) are
documented with both Hilbert-space counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Module | `Main.tex` Coverage | Mathematical Contents |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 2–6 | Core definitions: `HilbertDirectSum`, `SubspaceDirectSum`, `AmbientDirectSum`, classical frame sequences, fusion frames, fusion systems, `fusionSynthesisCLM`, `fusionAnalysisCLM`, `fusionFrameCLM`, `opMatrixEntry`, `IsBlockDiagOp`, `IsCompPreservingOp`, `IsFusionRieszBasis`, `IsOrthonormalFusionBasis`, `IsRieszDecomposition`, `IsMinimalSubspaceFamily`, `IsQDualFusionFrame`, `IsDualFusionFrameSystem` |
| `HilbertDirectSums.lean` | §3.1 (`Main.tex:655–919`) | Direct sum completeness, orthogonal complements of direct sum submodules, coordinate projections/inclusions, operator matrix entries, and bounded block-diagonal operators `blockDiagCLM` |
| `Preliminaries.lean` | §2 (`Main.tex:116–254`) | Closed-range lower bounds, Moore–Penrose pseudoinverses, positive operator square roots, and Bessel, Riesz, orthonormal, and minimal families |
| `ClassicalFrames.lean` | §2 (`Main.tex:255–385`) | Classical Hilbert frames, synthesis/analysis/frame operators, reconstruction, canonical and general dual frames, and frame sequences |
| `FusionFrames.lean` | §3 (`Main.tex:386–462`) | Basic fusion frame properties, finite-modification stability, weight-scaling lemmas, infinite constant-subspace examples, and global-local frame equivalence (`fusion_frame_system_iff_global_frame`) |
| `FusionOperators.lean` | §3 (`Main.tex:463–654`) | Adjointness of `D_V` and `C_V`, boundedness TFAE, unconditional convergence, invertibility and Loewner bounds of `S_V`, reconstruction formulas, cascaded dual frames, and operator characterizations |
| `RieszBases.lean` | §4 (`Main.tex:920–1065`) | Synthesis/analysis operator characterizations of fusion Riesz bases, weight bounds, and minimal subspace family characterizations (+ `ℓ²(ℕ)` non-closed-sum counterexample) |
| `MinimalSystems.lean` | §4 (`Main.tex:1066–1157`) | Parseval frame operator equality `S_{vφ} = S_V`, six-way equivalence for fusion Riesz systems (`fusion_riesz_system_tfae`), commutation/tight corollaries, and exact fusion frames (+ `ℝ³` counterexample) |
| `Operators.lean` | §5 (`Main.tex:1158–1295`) | Preservation and bounds of Bessel fusion sequences, fusion frames, and fusion Riesz bases under bounded, invertible, unitary, and projection operators |
| `OperatorRepresentations.lean` | §5 (`Main.tex:1296–1400`) | Surjective operator invariance (`U^* U V_i ⊆ V_i`), `ℓ²(ℕ)` surjective image counterexample, representations via images of orthonormal fusion bases, finite-dimensional trace formula, and `𝕜⁴` no-Parseval-rescaling counterexample |
| `Duality.lean` | §§6.1–6.4 (`Main.tex:1401–1943`) | Heineken–Morillas `Q`-duality, equivalent reconstruction/operator conditions, admissible operator set `D_Q`, block-diagonal/component-preserving reductions, and dual fusion frame systems |
| `DualFamilies.lean` | §6.5 (`Main.tex:1944–2083`) | Parameterization of all `Q`-dual fusion frames via bounded left inverses of `C_V` and fiberwise Moore–Penrose dual bounds (+ block vs. ambient Moore–Penrose counterexample) |
| `CanonicalDuals.lean` | §§6.6–6.8 (`Main.tex:2084–2301`) | Canonical dual fusion frames `(S_V⁻¹ V_i, w_i)`, boundedness iff `sup_i (v_i / w_i) < ∞`, minimal-norm synthesis property, duals of fusion Riesz bases, and explicit examples in `ℂ⁴`, `ℝ³`, and `ℝ⁴` |
| `SpecialDuals.lean` | §6.9 (`Main.tex:2302–2590`) | Identity-duality (`Q = 1`) characterizations, rank-1 `ℝ²` Riesz basis example, and Găvruța alternate dual fusion frames (`Q = ⨁ S_V⁻¹`) with `ℝ³` asymmetry example |
| `FiniteDimensional.lean` | §§7–8 (`Main.tex:2593–3050`) | Two-subspace `(U, Uᗮ)` Parseval pair, finite-dimensional characterizations of fusion frames and fusion Riesz bases, self-adjoint idempotents, optimal bounds and condition number of `S_V`, Richardson frame algorithm, and Section 8 formulations |
