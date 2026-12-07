# Formalization of `arXiv:2303.00156v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Adrian P. C. Lim, *An unitary representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v4`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies found while formalizing Adrian P. C. Lim, *An unitary representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v4`, `main.tex`).

### 1. Non-continuity of the Section 4 unitary representation (Definition 4.1, Eq. (4.1))

- **Compiled statement (`arXiv:2303.00156v4`, Definition 4.1)**: Definition 4.1 (introducing Eq. (4.1)) states: *"There is a continuous unitary representation of the inhomogeneous ${\rm SL}(2,\mathbb{C})$, $\{\vec{a}, \Lambda\} \mapsto U(\vec{a}, \Lambda)$."*
- **Note**: Whenever the fiber inner product space $\mathcal{V}$ is nontrivial ($\mathcal{V} \neq \{0\}$), the map $g \mapsto U(g)$ defined by Eq. (4.1) is **not** strongly continuous (and not even weakly continuous) with respect to the natural product/Lie topology on $\mathbb{R}^4 \rtimes \mathrm{SL}(2, \mathbb{C})$ or the Poincaré group $\mathbb{R}^4 \rtimes L$.
  - Let $e \in \mathcal{V}$ be a unit vector, $S_0$ the unit square in the $x^2$–$x^3$ plane with standard frame $\{e_0, e_1\}$, and $v_0 = (S_0, e, \{e_0, e_1\}) \in \mathscr{H}$ (`‖v₀‖ = 1`).
  - For every nonzero time translation $\vec{a} = t e_0$ ($t \neq 0$), $\vec{a} + S_0$ lies in the distinct parallel affine slice $(t, 0)$, so $\langle U(t e_0, 1) v_0, v_0 \rangle = 0$ and $\|U(t e_0, 1) v_0 - v_0\| = \sqrt{2}$, whereas $U(0, 1) v_0 = v_0$.
  - Similarly, for every nonzero rapidity $\zeta \neq 0$ along the continuous curve $\zeta \mapsto \mathrm{diag}(e^{\zeta/2}, e^{-\zeta/2}) \in \mathrm{SL}(2, \mathbb{C})$ (`sl2BoostX3`), the frame $\{e_0, e_1\}$ transforms to a distinct frame ($(\Lambda \cdot e_0)^3 = \sinh \zeta \neq 0$), so $\langle U(0, \Lambda(\zeta)) v_0, v_0 \rangle = 0$ and $\|U(0, \Lambda(\zeta)) v_0 - v_0\| = \sqrt{2}$.
- **Formalized counterexamples and amended statement**:
  - Counterexamples proved under all standing paper assumptions in [UnitaryRepresentation.lean](Papers/arxiv_2303_00156/UnitaryRepresentation.lean):
    - `Papers.arxiv_2303_00156.not_continuous_translation_unitaryRep`
    - `Papers.arxiv_2303_00156.not_continuous_boost_unitaryRep`
    - `Papers.arxiv_2303_00156.not_stronglyContinuous_unitaryRep`
    - `Papers.arxiv_2303_00156.not_weaklyContinuous_unitaryRep`
  - Valid theorem proved for Theorem 4.3: `unitaryRep Hhat Phat` and `poincareUnitaryRep Hhat Phat` are algebraic group homomorphisms into bounded unitary operators on `QuantumHilbertSpace 𝒱` (`ContRepresentation` satisfying `ContRepresentation.IsUnitary`), formalized in `isUnitary_unitaryRep` and `isUnitary_poincareUnitaryRep`.

### 2. Regularity and non-nullness for curved surfaces in Lemma B.6 (`main.tex:644-646`)

- **Compiled statement (`arXiv:2303.00156v4`, Lemma B.6)**: Lemma B.6 states that for any compact time-like or space-like surface $S$ contained in a plane, $\int_S d\acute{\rho}$ and $\int_S d|\acute{\rho}|$ are Lorentz invariant.
- **Note**:
  - On planar time-like or space-like surfaces (`affineRectParam` with linearly independent generators spanning a space-like or time-like plane, or `canonRectParam` with $b^3 \neq 0$ and $|b^0| < |b^2|$ or $|b^2| < |b^0|$), the Minkowski Gram determinant is automatically constant and non-zero (`minkowskiGramDet_ne_zero_of_planar`), and Lorentz invariance of $\int_S d\acute{\rho}$ holds without any extra regularity or non-nullness hypotheses (`wickComplexIntegral_lorentz_invariant_planar`, `wickComplexIntegral_lorentz_invariant_canonRect`).
  - The generalized theorem `wickComplexIntegral_lorentz_invariant` applies to arbitrary $C^1$ parametrizations $\sigma : [0,1]^2 \to \mathbb{R}^4$ (`ContinuousOn (fderiv ℝ σ) unitSquare`) that remain non-null (`∀ p ∈ unitSquare, wickGramDet σ p ≠ 0`), ensuring that each individual coordinate-pair summand in Definition B.5 (`main.tex:639`) is Bochner integrable. (Without non-nullness, individual summands of $\int_S d\acute{\rho}$ can fail to be integrable even when $\int_S d|\acute{\rho}|$ is finite and unconditionally Lorentz invariant via `wickAbsIntegral_lorentz_invariant`.)

### 3. Non-triviality of $\mathcal{V}$ and non-degeneracy of rectangular pieces (Section 3, `main.tex:149, 151-157, 237, 241-249, 335-341`)

- **Non-separability (`main.tex:335-341`)**: Section 3 assumes $\mathcal{V}$ admits an orthonormal basis $\{E^\alpha\}_{\alpha=1}^N$ (`main.tex:149`), tacitly taking $N \ge 1$ ($\mathcal{V} \neq \{0\}$). When $\mathcal{V} = \{0\}$ (`Subsingleton 𝒱`), $\mathscr{H} = \{0\}$ is separable (`separableSpace_quantumHilbertSpace_of_subsingleton`). Accordingly, `not_separableSpace_quantumHilbertSpace` explicitly assumes `[Nontrivial 𝒱]`, which is shown to be exact in `not_separableSpace_quantumHilbertSpace_iff`.
- **Non-degenerate rectangular pieces (`main.tex:151-157, 237, 241-249`)**: Definition 3.4 specifies that each connected component $S_u$ is a space-like rectangular surface containing none, some, or all of its boundary. In `IsSpacelikeRectSet`, `b₂ ≠ 0 ∧ b₃ ≠ 0` encodes the non-degenerate 2-dimensional rectangle condition of Definition 3.2 (`|b⁰| < |b²|`) and Eq. (3.3) (`α, β ≠ 0`), excluding 1-dimensional line segments; any subset $Q$ with $(0,1)^2 \subseteq Q \subseteq [0,1]^2$ is permitted with no Borel measurability assumption on $Q$ (`IsSpacelikeRectSet.nullMeasurableSet`).

## Source & Attribution

- **Title**: *An unitary representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$*
- **Author(s)**: Adrian P. C. Lim
- **Copyright**: Copyright © 2023 Adrian P. C. Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.00156 (`arXiv:2303.00156v4`); arXiv math-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every definition, construction, lemma, and theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero external axiomatized pillars, and zero open-conjecture hypotheses.
- **Coverage**: All compiled definitions, remarks, lemmas, propositions, and theorems from Sections 1–4 and Appendices A–B of `arXiv:2303.00156v4` (`main.tex`) are formalized on canonical shared carriers (`EuclideanSpace ℝ (Fin 4)`, `TauCeti.Mostow.LorentzGroup 2`, `Matrix.SpecialLinearGroup (Fin 2) ℂ`, `SemidirectProduct`, `WithLp 2 (TauCeti.Complexification 𝒱)`, `PreInnerProductSpace.Core`, `SeparationQuotient`, `UniformSpace.Completion`, and `ContRepresentation.IsUnitary`).
- **Scope note on Section 4 continuity**: As proved in `UnitaryRepresentation.lean` (`not_continuous_translation_unitaryRep`, `not_continuous_boost_unitaryRep`, `not_stronglyContinuous_unitaryRep`, `not_weaklyContinuous_unitaryRep`) and documented in `## Formalization Notes`, the Section 4 representation `unitaryRep` (`poincareUnitaryRep`) is a genuine unitary group homomorphism into bounded operators on `QuantumHilbertSpace 𝒱`, rather than a strongly or weakly continuous representation with respect to the Lie-group topology whenever `𝒱` is nontrivial.

## Module Map

- [LorentzGroup.lean](Papers/arxiv_2303_00156/LorentzGroup.lean): Minkowski spacetime, `LorentzGroup4`, `OrthochronousLorentzGroup4`, `RestrictedLorentzGroup4`, and spatial orthogonal embeddings.
- [SpinorCovering.lean](Papers/arxiv_2303_00156/SpinorCovering.lean): Pauli matrices, path-connectedness of $\mathrm{SL}(2, \mathbb{C})$, surjectivity of `spinorToLorentz`, connectedness of $L_+^\uparrow$, and Knapp's theorem (`knapp_sl2C_finiteDim_unitary_trivial`).
- [PoincareGroup.lean](Papers/arxiv_2303_00156/PoincareGroup.lean): The four connected components of `LorentzGroup4`, `PoincareGroup`, `InhomogeneousSL2C`, physical boost formulas, and rapidity boosts `boostX1`, `boostX2`, `boostX3`, `spatialRotX3`.
- [SurfaceIntegrals.lean](Papers/arxiv_2303_00156/SurfaceIntegrals.lean): Appendix B Euclidean surface density `rhoSigma`, `surfaceAreaIntegral` (Corollary B.2), orthogonal invariance (Lemma B.4), Hausdorff $2$-measure identification, and reparametrization invariance.
- [WickSurfaceIntegrals.lean](Papers/arxiv_2303_00156/WickSurfaceIntegrals.lean): Appendix B Wick-rotated density `wickIntegrand`, `wickComplexIntegral`, `wickAbsIntegral` (Definition B.5), Minkowski Gram identity (Eq. (B.5)), Lorentz invariance (Lemma B.6, including unconditional planar theorems `wickComplexIntegral_lorentz_invariant_planar` and `wickComplexIntegral_lorentz_invariant_canonRect`), spatial coincidence, complex-valued timelike example, and Section 2 boost contrast.
- [SpacelikePlanes.lean](Papers/arxiv_2303_00156/SpacelikePlanes.lean): Rectangular planar surfaces (Definition 3.2), `IsSpacelikePlane` / `IsTimelikePlane` (Remark 3.3, Eqs. (3.1)–(3.2)), Lorentz invariance, and hyperbolic boost parametrizations (Eq. (3.3)).
- [SpacelikeSurfaces.lean](Papers/arxiv_2303_00156/SpacelikeSurfaces.lean): Space-like frames `SpacelikeFrame` (Definition 3.5), transverse coordinates `frameCoord`, `affineSlice`, `IsSpacelikeRectSet`, `SpacelikeSurface` (Definition 3.4), Poincaré / inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ group actions, and `n = 2` multi-piece surface examples (`twoSliceUnitSurface`, `twoFrameSurface`).
- [PlaneMeasure.lean](Papers/arxiv_2303_00156/PlaneMeasure.lean): Intrinsic two-dimensional Lebesgue slice measure `planeMeasure`, Lorentz-representative independence, affine Poincaré pushforward equivariance, rectangular measures, null-measurability of partial-boundary rectangles (`IsSpacelikeRectSet.nullMeasurableSet`), and change-of-variables formulas.
- [SurfacePieceInner.lean](Papers/arxiv_2303_00156/SurfacePieceInner.lean): Piece-level Euclidean (`euclidSurfaceInner`, Definition 3.11) and Wick-rotated (`wickSesqIntegral`, Definition 3.12) inner products, parametrization independence (`euclidSurfaceInner_reparam`, `wickSesqIntegral_reparam`), and boost non-invariance (`euclidRectInner_not_boost_invariant`).
- [SurfaceSections.lean](Papers/arxiv_2303_00156/SurfaceSections.lean): Continuous bounded `WithLp 2 (TauCeti.Complexification 𝒱)`-valued piece sections (`SurfacePieceSection`), multi-piece section families (`SurfaceSection`), and concrete `n = 2` multi-piece sections (`twoSliceUnitSection`, `twoFrameSection`).
- [SurfaceVectorSpace.lean](Papers/arxiv_2303_00156/SurfaceVectorSpace.lean): Frame-slice pre-Hilbert space `SurfaceVectorSpace 𝒱` (Eq. (3.4)), $L^2(\mathrm{planeMeasure})$ integrability, `surfaceSesqInner` (Definition 3.12), Wick integral bridge, and `SurfaceSection.toVector`.
- [QuantumHilbertSpace.lean](Papers/arxiv_2303_00156/QuantumHilbertSpace.lean): Hilbert completion `QuantumHilbertSpace 𝒱`, `SurfaceSection.toHilbert`, exact norm formulas on `n = 2` multi-piece sections (`norm_sq_twoSliceUnitSection`, `norm_sq_twoFrameSection`), and non-separability (`not_separableSpace_quantumHilbertSpace`, `not_separableSpace_quantumHilbertSpace_iff`).
- [SurfaceActions.lean](Papers/arxiv_2303_00156/SurfaceActions.lean): Phase factor cocycle, induced actions on `SurfacePieceSection`, `SurfaceSection` (`poincareActSurfaceSection`, `sl2ActSurfaceSection`), ambient space (`poincareActAmbient`), and `SurfaceVectorSpace` (`poincareActVec`) with equivariance and isometry proofs.
- [UnitaryRepresentation.lean](Papers/arxiv_2303_00156/UnitaryRepresentation.lean): Isometric lifts (`poincareActHilbertLIE`), `poincareUnitaryRep` and `unitaryRep` (Eq. (4.1)), unitarity theorems (Theorem 4.3), multi-piece and `n = 2` equivariance (`unitaryRep_apply_surfaceSection`, `unitaryRep_apply_twoFrameSection`), non-degeneracy, and discontinuity counterexamples.
- `## Formalization Notes`: Formal statement discrepancy notes and counterexamples for `arXiv:2303.00156v4`.
- [PaperLib.Analysis.InnerProductSpace.HilbertComplexification](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/HilbertComplexification.lean): Hilbert complexification API on `WithLp 2 (TauCeti.Complexification E)` (`WithLp.sesqInner`, `WithLp.complexificationOfRealLI`, `OrthonormalBasis.complexifyL2`) shared by `Papers/arxiv_2303_00156/`.
