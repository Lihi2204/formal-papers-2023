# Convex Geometry of ReLU-Layers, Injectivity on the Ball and Local Reconstruction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2307.09672v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record six statement discrepancies identified in the compiled LaTeX source
`camera_ready.tex` of Daniel Haider, Martin Ehler, and Peter Balazs,
*"Convex Geometry of ReLU-Layers, Injectivity on the Ball and Local Reconstruction"*
(`arXiv:2307.09672v1`, ICML 2023). For each item, the Lean 4 formalization provides both a
compiling counterexample satisfying the paper's standing assumptions and the amended statement
proved under standard Lean axioms.

---

### 1. Homogeneous ReLU-Frame Bounds (Eq. (6)) and Image-Ball Inclusion (Lemma 4.5)

- **Source location**: Section 3 (`camera_ready.tex:300–307`, Eq. (6)) and
  Section 4.2, Lemma 4.5 (`camera_ready.tex:689–700`, Eq. (18)).
- **Source statement**: For an `α`-rectifying frame `X` on `𝔹_r`, Eq. (6)
  states `A₀ ‖x‖² ≤ ∑_{i ∈ I} |ReLU(⟨x, x_i⟩ - α_i)|² ≤ B₀ ‖x‖²` for all `x ∈ 𝔹_r`, where `A₀` and
  `B₀` are the smallest and largest eigenvalues among the active frame operators `S_{I_x^α}` for
  `x ∈ 𝔹_r`, and Lemma 4.5 deduces `C_α(𝔹_r) ⊆ 𝔹_{r√B₀}^+`.
- **Note**: Unlike the zero-bias operator `C_0` studied in Proposition 2.2 of Bruna et al.
  (2014), `C_α` includes an affine shift by `-α`:
  1. Whenever `α_i < 0` for at least one index `i` (including the PBE biases `α^𝔹` of the
     Mercedes-Benz and Tetrahedron frames), `‖C_α(0)‖² = ∑_{i ∈ I} ReLU(-α_i)² > 0`, whereas
     `B₀ ‖0‖² = 0`. Likewise, on the 2D unit-norm omnidirectional `(3/2)`-tight Mercedes-Benz frame
     at its PBE bias `α^𝔹 = (-1/2, -1/2, -1/2)`, the unit input `x₀ = (0, 1) ∈ 𝔹_1` satisfies
     `‖C_{α^𝔹}(x₀)‖² = 9/4 > 3/2 ≥ (1 · √B₀)²`, so `C_{α^𝔹}(𝔹_1) ⊈ 𝔹_{√B₀}^+`.
  2. For general biases `α`, the homogeneous lower bound `A₀ ‖x‖² ≤ ‖C_α(x)‖²` (`A₀ > 0`) also
     fails: on the unit-norm omnidirectional `2`-tight cross frame `X = (e₁, e₂, -e₁, -e₂)` in `ℝ²`
     with `α = (-3/5, -4/5, 3/5, 4/5)`, `X` is `α`-rectifying on all of `ℝ²` (and `𝔹_1`), yet the
     unit vector `x₀ = (-3/5, -4/5) ∈ 𝕊 ⊆ 𝔹_1` satisfies `C_α(x₀) = 0`.
- **Compiling counterexamples**:
  - `Papers.arxiv_2307_09672.reluFrame_bounds_counterexample` (`Stability.lean`)
  - `Papers.arxiv_2307_09672.lem_image_counterexample_mercedesBenz` (`Stability.lean`)
  - `Papers.arxiv_2307_09672.reluFrame_upper_bound_counterexample` and
    `Papers.arxiv_2307_09672.lem_image_counterexample` (`FrameDefs.lean`)
- **Formalized repairs**:
  - At zero bias `α = 0`, the two-sided inequality `A₀ ‖x‖² ≤ ‖C_0(x)‖² ≤ B₀ ‖x‖²` with
    `0 < A₀ ≤ B₀` holds verbatim (`IsAlphaRectifying.reluLayer_zero_frame_bounds` in
    `Stability.lean`).
  - For nonnegative biases `α ≥ 0` (such as the Icosahedron PBE bias `α^𝔹 = 0`), the unshifted
    inclusion `C_α(𝔹_r) ⊆ 𝔹_{r√B₀}^+` holds verbatim
    (`reluLayer_mapsTo_nonnegClosedBall_of_nonneg` and
    `reluLayer_mapsTo_nonnegClosedBall_of_nonneg_maxOptimalUpperBound` in `FrameDefs.lean`).
  - For arbitrary biases `α`, `C_α(𝔹_r) ⊆ 𝔹_{r√B₀ + ‖ReLU(-α)‖₂}^+` and
    `A₀ ‖x‖² ≤ 2 ‖C_α(x)‖² + 2 ∑_{i ∈ I_x^α} α_i²`
    (`reluLayer_mapsTo_nonnegClosedBall_repaired` and `reluLayer_norm_sq_le_repaired` in
    `FrameDefs.lean`; `IsAlphaRectifying.norm_sq_le_reluLayer_add_bias` in `Stability.lean`).

---

### 2. Bias Scaling under Unit-Norm Weight Normalization

- **Source location**: Section 3, *"Restriction to `𝕊`"* (`camera_ready.tex:327–330`).
- **Source statement**: For nonzero frame vectors `X = (x_i)_{i ∈ I}`, `X` is `α`-rectifying if and
  only if `X̄ = (x_i · ‖x_i‖⁻¹)_{i ∈ I}` is `ᾱ`-rectifying with `ᾱ_i = α_i · ‖x_i‖`.
- **Note**: Because `⟨x, ‖x_i‖⁻¹ x_i⟩ ≥ ᾱ_i` is equivalent to `⟨x, x_i⟩ ≥ ‖x_i‖ ᾱ_i`,
  preserving the active index sets `I_x^α` requires `ᾱ_i = ‖x_i‖⁻¹ α_i` rather than
  `α_i · ‖x_i‖`. On the scaled omnidirectional frame `X = (1/2) X_{mb}` in `ℝ²` with bias
  `α = (-1/4, -1/4, -1/4)`, `X` is `α`-rectifying on `𝔹_1`, whereas `X̄ = X_{mb}` with
  `α_i ‖x_i‖ = -1/8` is not rectifying on `𝔹_1`.
- **Compiling counterexamples**:
  - `Papers.arxiv_2307_09672.normalization_scaling_counterexample_mercedesBenz` (`Stability.lean`)
  - `Papers.arxiv_2307_09672.normalization_scaling_counterexample` (`FrameDefs.lean`)
- **Formalization**: `Papers.arxiv_2307_09672.isAlphaRectifying_normalize_iff`
  (`FrameDefs.lean`) proves the equivalence with `ᾱ_i = ‖X_i‖⁻¹ * α_i`.

---

### 3. Facet-Subframe Spanning Criterion (Lemma 4.1)

- **Source location**: Section 4, Lemma 4.1 (`camera_ready.tex:442–444`) and
  Appendix A.2 (`camera_ready.tex:1120–1134`).
- **Source statement**: If `F` is a facet of `P_X` and `0 ∉ F`, then `X_{I_F}` is a frame.
- **Note**: In Appendix A.2 (`camera_ready.tex:1125–1128`), writing
  `F = {x ∈ P_X : ⟨a, x⟩ = b}` with `a ≠ 0`, the proof infers `b ≠ 0` from `0 ∉ F`. When
  `0 ∉ P_X`, however, the affine hyperplane `aff(F) = {x : ⟨a, x⟩ = 0}` can contain `0` (`b = 0`)
  while `0 ∉ F` simply because `F ⊆ P_X`; in that case `X_{I_F}` lies inside the proper subspace
  `{x : ⟨a, x⟩ = 0}` and is not a frame.
- **Compiling counterexample**: `Papers.arxiv_2307_09672.lem_zero_counterexample`
  (`PolytopeFacets.lean`), on a full-dimensional `4`-element unit-norm frame in `ℝ³`.
- **Formalized repairs**:
  - `Papers.arxiv_2307_09672.isFrame_subframe_facetIndices_of_not_mem_affineSpan`
    (`PolytopeFacets.lean`), assuming `0 ∉ affineSpan ℝ F`.
  - `Papers.arxiv_2307_09672.isFrame_subframe_facetIndices_of_zero_mem` (`PolytopeFacets.lean`),
    assuming `0 ∈ framePolytope X` and `0 ∉ F`. Both downstream uses in the paper — Lemma 4.2
    (where `0 ∈ int(P_X)`) and Theorem 4.6 (where facets in
    `J^+` with `0 ∈ aff(F)` lie in proper subspaces that cannot cover the open positive orthant,
    proved via `IsNonnegOmnidirectional.nonnegOrthant_subset_iUnion_good_facetCone`) — hold without
    additional hypotheses.

---

### 4. Ball-Radius Scaling from `𝔹` to `𝔹_r`

- **Source location**: Section 4.1 (`camera_ready.tex:494`) and Section 4.3, Algorithm 1
  (`camera_ready.tex:797`).
- **Source statement**: If `X` is `α^𝔹`-rectifying on the unit ball `𝔹`, then `X` is
  `(r⁻¹ · α^𝔹)`-rectifying on `𝔹_r` (`r > 0`), and line 11 of Algorithm 1 assigns
  `α_i^𝔹 ← y^* · r⁻¹`.
- **Note**: Parametrizing `𝔹_r = {r y : y ∈ 𝔹}` for `r > 0` (as noted at
  `camera_ready.tex:550`), `⟨r y, x_i⟩ ≥ r α_i` is equivalent to `⟨y, x_i⟩ ≥ α_i`, so scaling `𝔹`
  to `𝔹_r` multiplies the bias by `r` rather than `r⁻¹` (matching the qualitative observation in
  Section 3 that larger radii require more negative biases when `α^𝔹 < 0`). For the Mercedes-Benz
  frame (`α^𝔹 ≡ -1/2`) at `r = 2`, `(2⁻¹ · α^𝔹) ≡ -1/4` fails to be rectifying even on
  `𝔹_1 ⊆ 𝔹_2`.
- **Compiling counterexamples**:
  - `Papers.arxiv_2307_09672.radius_scaling_counterexample_mercedesBenz` (`Stability.lean`)
  - `Papers.arxiv_2307_09672.radius_scaling_counterexample` (`FrameDefs.lean`)
- **Formalized repairs**: `isAlphaRectifying_smul_closedBall_iff` and
  `isAlphaRectifying_smul_nonnegClosedBall_iff` (`FrameDefs.lean`),
  `IsOmnidirectional.isAlphaRectifying_smul_pbeBallBias` and
  `IsNonnegOmnidirectional.isAlphaRectifying_smul_pbeNonnegBallBias`
  (`PolytopeBiasEstimation.lean`), and `algPbe_repaired_eq_smul_pbeBallBias` (`Stability.lean`),
  scaling by `r • α^𝔹`.

---

### 5. Local Reconstruction via Facet Duals (Theorem 4.8)

- **Source location**: Section 4.4, Theorem 4.8 (`camera_ready.tex:813–831`).
- **Source statement**: If `X ⊆ 𝕊` is `α`-rectifying on `𝔹` and omnidirectional, then for every
  `x ∈ 𝔹` there is a facet `F_j` of `P_X` such that `D̃_{I_{F_j}} C_α x = x`.
- **Note**: For a simplicial facet (`|I_{F_j}| = n`), `D̃_{I_{F_j}} C_α x = x` holds if and
  only if every vertex of `F_j` is active at `x` (`I_{F_j} ⊆ I_x^α`, proved in
  `facetLeftInverse_reluLayer_eq_self_iff_of_card_eq`). An omnidirectional frame in `ℝ²` (`m = 5`)
  can be `α`-rectifying on `𝔹` with `α ≤ 0` via two non-adjacent active vertices `{0, 2}` that
  span `ℝ²` while every pentagon edge `F_j` contains an inactive vertex, so `D̃_{I_{F_j}} C_α x₀ ≠ x₀`
  for all facets `F_j`.
- **Compiling counterexample**: `Papers.arxiv_2307_09672.rec_counterexample`
  (`Reconstruction.lean`), on `EuclideanSpace ℝ (Fin 2)` with `m = 5`, unit-norm omnidirectional
  frame, and nonpositive bias `α = (-1, 0, -1, 0, 0)`.
- **Formalized repairs**:
  - `IsOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeBallBias` and
    `IsNonnegOmnidirectional.exists_isFacet_facetLeftInverse_reluLayer_eq_of_le_pbeNonnegBallBias`
    (`Reconstruction.lean`), proving facet reconstruction on `𝔹` and `𝔹^+` whenever `α ≤ α^𝔹`
    (in particular at the PBE biases `α = α^𝔹` and `α = α^{𝔹^+}`).
  - `exists_isFacet_facetLeftInverse_reluLayer_eq` (`Reconstruction.lean`), proving facet
    reconstruction whenever every `x ∈ K` admits an active facet `I_{F_j} ⊆ I_x^α` (matching the
    guard in Algorithm 2 and Section 4.5.2).
  - `leftInverse_canonicalDual_of_isAlphaRectifying` (`Reconstruction.lean`), proving exact
    reconstruction for arbitrary `α`-rectifying biases using the full active canonical dual
    `D̃_{I_x^α}`.

---

### 6. Positive-Facet Feasibility Program in Appendix B.1 (Remark 4.7)

- **Source location**: Section 4.2, Remark 4.7 and Appendix B.1 (`camera_ready.tex:1254–1260`).
- **Source statement**: For fixed `j`, `F_j ∩ ℝⁿ_+ ≠ ∅` may be checked via feasibility of
  `min ‖D_{I_{F_j}} c‖₂` subject to `c ≥ 0` and `∑_i c_i = 1`.
- **Note**: As displayed in the Appendix B.1 optimization program, the feasible set
  `{c ≥ 0 : ∑_i c_i = 1}` is the standard simplex on `I_{F_j}`, which is nonempty and compact for
  every facet `F_j` regardless of whether `F_j` meets `ℝⁿ_+`; the constraint
  `D_{I_{F_j}} c ∈ ℝⁿ_+` discussed in the sentence following that display is omitted from the
  program itself.
- **Compiling counterexample**:
  `Papers.arxiv_2307_09672.posFacet_unconstrained_norm_counterexample` (`Stability.lean`), on the
  bottom edge facet `conv{X₁, X₂}` of `mercedesBenzFrame` in `ℝ²`.
- **Formalization**: `Papers.arxiv_2307_09672.mem_posFacetSet_iff_exists_nonneg_synthesis`
  (`PolytopeBiasEstimation.lean`) proves `F ∈ posFacetSet X` if and only if there exists `c ≥ 0`
  with `∑_ℓ c_ℓ = 1` and `D_{I_F} c ∈ nonnegOrthant (Fin n)`.

## Source & Attribution

- **Title**: *Convex Geometry of ReLU-layers, Injectivity on the Ball and Local Reconstruction*
- **Author(s)**: Daniel Haider, Martin Ehler, Peter Balazs
- **Copyright**: Copyright © 2023 Daniel Haider, Martin Ehler, Peter Balazs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.09672 (`arXiv:2307.09672v1`); International Conference on Machine Learning 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, example, remark, and algorithmic formula in
Sections 2–4 and Appendices A–B of `arXiv:2307.09672v1` is formalized inside
`namespace Papers.arxiv_2307_09672` on shared `Mathlib`, `TauCeti`, and `PaperLib` inner-product
frame and convex-polytope carriers, proved strictly under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with no external megatheorems and no open-conjecture hypotheses:

- **Sections 2–3 & Appendix A.1** (`FrameDefs.lean`, `Stability.lean`): finite frame analysis,
  synthesis, frame operators, and canonical dual decomposition; ReLU-layers `C_α` and active index
  sets `I_x^α`; the `α`-rectifying condition (Definition 3.1) and injectivity of `C_α` on `𝔹_r`,
  `𝔹_r^+`, and general convex domains (Theorem 3.2); optimal lower and upper eigenvalue bounds
  `A₀` and `B₀`, exact zero-bias ReLU-frame bounds, and repaired bias-shifted bounds; inclusiveness,
  non-existence of a greatest upper bias, weight-normalization scaling, and basis/ball-radius
  trade-offs.
- **Section 4 & Appendix A.2** (`PolytopeFacets.lean`): frame polytopes `P_X`, vertex-facet index
  sets `I_F`, supporting-hyperplane representations, repaired facet-subframe spanning criteria
  (Lemma 4.1), omnidirectionality and its vertex-covering, conical-covering, and facet-frame
  consequences (Lemma 4.2), strict facet-separating hyperplanes, and the vertex-facet incidence and
  homogeneous weight matrices `V_X` and `C_{hom}` (Section 4.5.1).
- **Sections 4.1–4.3 & Appendices A.3, A.4, B.1** (`PolytopeBiasEstimation.lean`,
  `Stability.lean`): conical pieces `F_j^𝔹` and `F_j^𝕊`, Polytope Bias Estimation (`α^𝔹`, `α^𝕊`,
  `α^X`), the closed-ball PBE theorem and convex LP characterization (Theorem 4.4), image-ball
  estimates (Lemma 4.5), non-negative omnidirectionality and PBE on `𝔹_r^+` (Theorem 4.6),
  Algorithm 1 pairwise-correlation pre-check soundness, and positive-facet feasibility
  characterizations (Remark 4.7 / Appendix B.1).
- **Sections 4.4–4.5.2** (`Reconstruction.lean`): affine canonical dual left-inverses `D̃_L`, exact
  reconstruction residual decomposition and simplicial converse, and local reconstruction via facet
  duals on `𝔹_r` and `𝔹_r^+` (Theorem 4.8 and Algorithm 2).
- **Concrete Polytope Examples** (`SimplexExamples.lean`, `Icosahedron.lean`): exact PBE values,
  sharpness, ball injectivity, and local facet reconstruction for the 2D Mercedes-Benz frame
  (`α^𝔹 ≡ -1/2`), the 3D Tetrahedron frame (`α^X ≡ -1/3`, `α^𝔹 = α^𝕊 ≡ -1/√3`), the 3D regular
  Icosahedron frame (`α^X = α^𝕊 ≡ φ / (1 + φ²)`, `α^𝔹 ≡ 0`), and a 3D frame that is non-negatively
  omnidirectional without being omnidirectional.
- **Non-theorem empirical section**: Section 5 (*Numerical Experiments*) reports empirical SGD
  training curves on the Iris dataset and states no mathematical propositions or theorems.

Six statement discrepancies in `arXiv:2307.09672v1` (such as `r · α^𝔹` vs. `r⁻¹ · α^𝔹` radius
scaling, `‖x_i‖⁻¹ α_i` vs. `α_i ‖x_i‖` normalization scaling, `0 ∉ aff(F)` in Lemma 4.1, negative
bias terms at `x = 0` in Eq. (6) and Lemma 4.5, `α ≤ α^𝔹` in Theorem 4.8, and the
orthant constraint in Appendix B.1) are documented with compiling counterexamples and sharp
repairs in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2307_09672/FrameDefs.lean` | Frame operators, canonical duals, `reluLayer`, `IsAlphaRectifying`, Theorem 3.2, scaling laws, and Lemma 4.5 repairs |
| `Papers/arxiv_2307_09672/PolytopeFacets.lean` | `framePolytope`, `facetIndices`, Lemma 4.1 repairs & counterexample, `IsOmnidirectional`, Lemma 4.2, and `V_X` / `C_{hom}` |
| `Papers/arxiv_2307_09672/PolytopeBiasEstimation.lean` | `facetBallPiece`, `facetSpherePiece`, `pbeBallBias`, Theorem 4.4, convex LP equivalence, `IsNonnegOmnidirectional`, and Theorem 4.6 |
| `Papers/arxiv_2307_09672/Reconstruction.lean` | `facetLeftInverse`, active-subframe & facet reconstruction (Theorem 4.8 repairs), and 2D pentagon counterexample |
| `Papers/arxiv_2307_09672/SimplexExamples.lean` | Mercedes-Benz (`ℝ²`), Tetrahedron (`ℝ³`), and 3D non-negatively omnidirectional witness frames |
| `Papers/arxiv_2307_09672/Icosahedron.lean` | 3D regular Icosahedron frame (`Real.goldenRatio`), 20-facet symmetry classification, and exact PBE values |
| `Papers/arxiv_2307_09672/Stability.lean` | Optimal lower eigenvalue bounds `A₀`, zero-bias and shifted stability, Algorithm 1 pre-check, and 2D omnidirectional counterexamples |
