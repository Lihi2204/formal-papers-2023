module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Cloet, Louise Arno, Desmond Kabus,
   Joeri Van der Veken, Alexander V. Panfilov, Hans Dierckx, "Scroll Waves and Filaments in
   excitable Media of higher spatial Dimension", arXiv:2304.14861,
   https://arxiv.org/abs/2304.14861, DOI: https://doi.org/10.1103/PhysRevLett.131.208401.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SubmanifoldVariation.FirstVariation
public import Papers.arxiv_2304_14861.SuperscrollDynamics

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# Generalized Area Dissipation Law, Minimal Surface Stationarity, and Concrete Witnesses

Formalization of the generalized area variation and stability results in Cloet et al.,
*Scroll Waves and Filaments in excitable Media of higher spatial Dimension*, `arXiv:2304.14861`
(`aps_paper.tex`, lines 374–389), together with concrete 3D/4D superfilament flow producers and a
compiling counterexample to the typographical `+ ω ∂_φ U` term in Eq. (7), under standard Lean
axioms:

1. **Generalized area dissipation law (Eq. 10, `aps_paper.tex:382–386`)**:
   `IsSuperfilamentFlowOn` (with time-dependent orthonormal normal frames `(N₁, N₂)`),
   `hasDerivAt_superfilamentArea_eq_neg_inner_meanCurvature` (Gauss's first variation law
   `dA/dt = -∫_F ⟪H, ∂_t X⟫ dV`), and `hasDerivAt_superfilamentArea` (`dA/dt = -γ₁ ∫_F ‖H‖² dV`,
   where the `γ₂ ε̄ · H` normal-rotation term drops out identically).
2. **Monotonicity, instability, stationarity, and 3D arc-length reduction (`aps_paper.tex:374,
   388`)**:
   `superfilamentArea_antitone_of_nonneg_tension` (`γ₁ ≥ 0`),
   `strict_decreasing_superfilamentArea_of_pos_tension` (`γ₁ > 0`),
   `superfilamentArea_strict_increasing_of_neg_tension` (`γ₁ < 0`),
   `stationary_superfilamentFlow_iff_minimal` (`∂_t X = 0 ↔ H = 0` when `γ₁² + γ₂² ≠ 0`),
   `not_exists_closed_stationary_superfilament` (no closed boundaryless stationary superfilaments
   in `ℝ^N`), and `hasDerivAt_filamentLength_dim3` (`N = 3`).
3. **Genuine witnesses, formal `IsSuperfilamentFlowOn` producers, and counterexample**:
   - Curved stationary minimal 4D superfilament (`saddleSurface4D`: `H = 0` while `II ≠ 0`) and
     shrinking drifting 4D sphere (`evolvingSphere4D`).
   - Concrete `IsSuperfilamentFlowOn` producers: `helixFlow3D` (3D binormal helix with
     time-varying tangent space when `γ₂ ≠ 0`), `circleFlow3D` (closed shrinking/drifting circle
     in `ℝ³` with `L'(t) < 0` for `γ₁ > 0`), and `isSuperfilamentFlowOn_evolvingSphere4D` (`S²`).
   - Counterexample `linearSpiral2D` to literal Eq. (7) (`+ ω ∂_φ U` at `aps_paper.tex:347`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14861

open Bundle Filter Function InnerProductSpace Laplacian Manifold MeasureTheory Metric Module
  PaperLib.Geometry.MinimalSurface PaperLib.Geometry.Riemannian
  PaperLib.Geometry.Riemannian.SubmanifoldVariation PaperLib.SubmanifoldVariation
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-- Slicewise smoothness of a jointly smooth one-parameter family on `U ×ˢ Set.univ`. -/
theorem contMDiff_slice_of_contMDiffOn_uncurry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : ℝ → M → F} {U : Set ℝ}
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    {τ : ℝ} (hτ : τ ∈ U) : ContMDiff I 𝓘(ℝ, F) ∞ (X τ) :=
  hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩

/-! ### 1. Generalized area dissipation law (Eq. 10) and stability regimes -/

section AreaDissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of immersions `X : ℝ → M → EuclideanSpace ℝ (Fin N)` on an open time interval
`U` evolves by the **superfilament equation of motion (Eq. 9)** with tension coefficients
`(γ₁, γ₂)` and time-dependent normal frame `(N₁, N₂)` if `(N₁ τ x, N₂ τ x)` is an orthonormal
normal pair along `X τ` and
`∂_t X τ x = γ₁ H_{X τ}(x) + γ₂ normalRot90 (N₁ τ x) (N₂ τ x) H_{X τ}(x)`. -/
def IsSuperfilamentFlowOn [IsManifold I ∞ M] {N : ℕ}
    (X : ℝ → M → EuclideanSpace ℝ (Fin N)) (U : Set ℝ) (γ₁ γ₂ : ℝ)
    (N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)),
    (∀ τ ∈ U, ∀ x : M,
      N₁ τ x ∈ (LinearMap.range (mvfderiv I (X τ) x).toLinearMap)ᗮ ∧
      N₂ τ x ∈ (LinearMap.range (mvfderiv I (X τ) x).toLinearMap)ᗮ ∧
      ‖N₁ τ x‖ = 1 ∧ ‖N₂ τ x‖ = 1 ∧ ⟪N₁ τ x, N₂ τ x⟫ = 0) ∧
    (∀ τ (hτ : τ ∈ U) (x : M),
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(TauCeti.inducedRiemannianMetric (n := ∞) (X τ)
          (contMDiff_slice_of_contMDiffOn_uncurry hX hτ) (hinj τ hτ)).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X τ)
          (contMDiff_slice_of_contMDiffOn_uncurry hX hτ) (hinj τ hτ))
      variationVelocity X τ x =
        superfilamentEOMMeanCurvatureRhs γ₁ γ₂ (N₁ τ x) (N₂ τ x)
          (NormedSpace.fromTangentSpace (X τ x)
            (immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X τ) x)))

theorem IsSuperfilamentFlowOn.smooth [IsManifold I ∞ M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      (Function.uncurry X) (U ×ˢ Set.univ) :=
  hflow.choose

theorem IsSuperfilamentFlowOn.immersion [IsManifold I ∞ M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) :
    ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x) :=
  hflow.choose_spec.choose

theorem IsSuperfilamentFlowOn.frame [IsManifold I ∞ M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) :
    ∀ τ ∈ U, ∀ x : M,
      N₁ τ x ∈ (LinearMap.range (mvfderiv I (X τ) x).toLinearMap)ᗮ ∧
      N₂ τ x ∈ (LinearMap.range (mvfderiv I (X τ) x).toLinearMap)ᗮ ∧
      ‖N₁ τ x‖ = 1 ∧ ‖N₂ τ x‖ = 1 ∧ ⟪N₁ τ x, N₂ τ x⟫ = 0 :=
  hflow.choose_spec.choose_spec.1

theorem IsSuperfilamentFlowOn.flow [IsManifold I ∞ M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) :
    ∀ τ (hτ : τ ∈ U) (x : M),
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(TauCeti.inducedRiemannianMetric (n := ∞) (X τ)
          (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ)
          (hflow.immersion τ hτ)).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X τ)
          (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ) (hflow.immersion τ hτ))
      variationVelocity X τ x =
        superfilamentEOMMeanCurvatureRhs γ₁ γ₂ (N₁ τ x) (N₂ τ x)
          (NormedSpace.fromTangentSpace (X τ x)
            (immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X τ) x)) :=
  hflow.choose_spec.choose_spec.2

private theorem mem_span_pair_of_finrank_eq_two {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : Submodule ℝ F}
    (hK : Module.finrank ℝ K = 2) {n₁ n₂ : F} (hn₁K : n₁ ∈ K) (hn₂K : n₂ ∈ K)
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (h₁₂ : ⟪n₁, n₂⟫ = 0) {w : F} (hw : w ∈ K) :
    w ∈ Submodule.span ℝ ({n₁, n₂} : Set F) := by
  let u : Fin 2 → K := ![⟨n₁, hn₁K⟩, ⟨n₂, hn₂K⟩]
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u, hn₁, hn₂, h₁₂, real_inner_comm]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ K := by simp [hK]
  let b :=
    (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent hcard).toOrthonormalBasis
      (by simpa using hu)
  have hb_coe : (b : Fin 2 → K) = u := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hsum := b.sum_repr ⟨w, hw⟩
  rw [Fin.sum_univ_two, hb_coe] at hsum
  have hval := congrArg Subtype.val hsum
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Submodule.coe_add, Submodule.coe_smul] at hval
  exact Submodule.mem_span_pair.mpr ⟨b.repr ⟨w, hw⟩ 0, b.repr ⟨w, hw⟩ 1, hval⟩

/-- **Gauss's first variation law for superfilament area (`aps_paper.tex:378–380`)**:
for any smooth family of immersions, `dA/dt = -∫_F ⟪H, ∂_t X⟫ dV`. -/
theorem hasDerivAt_superfilamentArea_eq_neg_inner_meanCurvature [I.Boundaryless] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} (hU : IsOpen U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x))
    {t : ℝ} (ht : t ∈ U) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(TauCeti.inducedRiemannianMetric
      (n := ∞) (X t) (contMDiff_slice_of_contMDiffOn_uncurry hX ht)
      (hinj t ht)).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X t)
        (contMDiff_slice_of_contMDiffOn_uncurry hX ht) (hinj t ht))
    let _ := Classical.propDecidable
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (contMDiff_slice_of_contMDiffOn_uncurry hX hτ) (hinj τ hτ) else 0)
      (-∫ x, inner ℝ (NormedSpace.fromTangentSpace (X t x)
          (immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x))
          (variationVelocity X t x)
        ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hX ht)
          (hinj t ht)) t := by
  intro _ _ _
  refine (hasDerivAt_inducedTotalVolume hU ht hX hinj).congr_deriv ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact congrArg (fun v ↦ inner ℝ v (variationVelocity X t x))
    (inducedMeanCurvature_def I (X t) _ (hinj t ht) x)

/-- **Generalized area dissipation law (Eq. 10, `aps_paper.tex:382–386`)**:
for any superfilament evolving under Eq. (9) (`∂_t X = γ₁ H + γ₂ ε̄ · H`), the pseudoscalar
normal-rotation term `γ₂ ε̄ · H` cancels identically against `H`, giving
`dA/dt = -γ₁ ∫_F ‖H‖² dV`. -/
theorem hasDerivAt_superfilamentArea [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} (hU : IsOpen U) {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) {t : ℝ} (ht : t ∈ U) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(TauCeti.inducedRiemannianMetric (n := ∞) (X t)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
        (hflow.immersion t ht)).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle
        (TauCeti.inducedRiemannianMetric (n := ∞) (X t)
          (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht))
    let _ := Classical.propDecidable
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ) (hflow.immersion τ hτ) else 0)
      (-γ₁ * ∫ x, ‖immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x‖ ^ 2
        ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
          (hflow.immersion t ht)) t := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(TauCeti.inducedRiemannianMetric
    (n := ∞) (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
    (hflow.immersion t ht)).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X t)
      (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht))
  refine (hasDerivAt_superfilamentArea_eq_neg_inner_meanCurvature hU hflow.smooth hflow.immersion
    ht).congr_deriv ?_
  have hpt : ∀ x : M, inner ℝ (NormedSpace.fromTangentSpace (X t x)
      (immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x))
      (variationVelocity X t x) =
      γ₁ * ‖immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x‖ ^ 2 := by
    intro x
    let Hvec := NormedSpace.fromTangentSpace (X t x)
      (immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x)
    have horth : inner ℝ Hvec (normalRot90 (N₁ t x) (N₂ t x) Hvec) = 0 := by
      rw [real_inner_comm]
      exact inner_normalRot90_self (N₁ t x) (N₂ t x) Hvec
    rw [hflow.flow t ht x, superfilamentEOMMeanCurvatureRhs_def, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, horth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
    congr 1
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rfl
  simp_rw [hpt, integral_const_mul]
  ring

/-- **Monotone area dissipation (`γ₁ ≥ 0`, `aps_paper.tex:388`)**: for nonnegative filament
tension `γ₁ ≥ 0`, the generalized surface area of a superfilament is nonincreasing on any
interval `[t₁, t₂] ⊆ U`. -/
theorem superfilamentArea_antitone_of_nonneg_tension [I.Boundaryless] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} (hU : IsOpen U) {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) (hγ₁ : 0 ≤ γ₁) {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hsub : Set.Icc t₁ t₂ ⊆ U) :
    inducedTotalVolume I M (X t₂)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth (hsub (Set.right_mem_Icc.mpr ht₁₂)))
        (hflow.immersion t₂ (hsub (Set.right_mem_Icc.mpr ht₁₂))) ≤
      inducedTotalVolume I M (X t₁)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth (hsub (Set.left_mem_Icc.mpr ht₁₂)))
        (hflow.immersion t₁ (hsub (Set.left_mem_Icc.mpr ht₁₂))) := by
  classical
  let φ : ℝ → ℝ := fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
    (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ) (hflow.immersion τ hτ) else 0
  let φ' : ℝ → ℝ := fun τ ↦ if hτ : τ ∈ U then
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(TauCeti.inducedRiemannianMetric (n := ∞) (X τ)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ)
        (hflow.immersion τ hτ)).toRiemannianMetric⟩;
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X τ)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ) (hflow.immersion τ hτ));
    -γ₁ * ∫ x, ‖immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X τ) x‖ ^ 2
      ∂(inducedVolume I M (X τ)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ) (hflow.immersion τ hτ))) else 0
  have hderiv : ∀ τ ∈ Set.Icc t₁ t₂, HasDerivAt φ (φ' τ) τ := fun τ hτ ↦ by
    simpa only [φ', dite_eq_left (hsub hτ)] using
      hasDerivAt_superfilamentArea hU hflow (hsub hτ)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
    (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt) (fun τ hτ ↦ by
      simp only [φ', dite_eq_left (hsub (interior_subset hτ))]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ₁)
        (integral_nonneg fun _ ↦ sq_nonneg _))
  simpa only [φ, dite_eq_left (hsub (Set.left_mem_Icc.mpr ht₁₂)),
    dite_eq_left (hsub (Set.right_mem_Icc.mpr ht₁₂))] using
    hanti (Set.left_mem_Icc.mpr ht₁₂) (Set.right_mem_Icc.mpr ht₁₂) ht₁₂

/-- **Strict area decrease under positive filament tension (`γ₁ > 0`, `aps_paper.tex:388`)**:
when `γ₁ > 0` and the mean curvature vector at time `t ∈ U` is nonzero at some point, the
generalized surface area has strictly negative time derivative at `t`. -/
theorem strict_decreasing_superfilamentArea_of_pos_tension [I.Boundaryless] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} (hU : IsOpen U) {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) (hγ₁ : 0 < γ₁) {t : ℝ} (ht : t ∈ U)
    (hH : ∃ x₀ : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(TauCeti.inducedRiemannianMetric
        (n := ∞) (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
        (hflow.immersion t ht)).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X t) _ _)
      immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x₀ ≠ 0) :
    let _ := Classical.propDecidable
    deriv (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ)
      (hflow.immersion τ hτ) else 0) t < 0 := by
  intro _
  let g_t := TauCeti.inducedRiemannianMetric (n := ∞) (X t)
    (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht)
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_t.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g_t
  rw [(hasDerivAt_superfilamentArea hU hflow ht).deriv]
  have hpos := integral_norm_sq_immersionMeanCurvature_pos
    (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht) hH
  have hpos' : 0 < ∫ x, ‖immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x‖ ^ 2
      ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
        (hflow.immersion t ht) := by
    have heq :
        (∫ x, ‖NormedSpace.fromTangentSpace (X t x)
            (immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x)‖ ^ 2
          ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
            (hflow.immersion t ht)) =
        (∫ x, ‖immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x‖ ^ 2
          ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
            (hflow.immersion t ht)) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      rfl
    rwa [← heq]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hγ₁) hpos'

/-- **Strict area growth under negative filament tension (`γ₁ < 0`, `aps_paper.tex:388`)**:
when `γ₁ < 0` and the mean curvature vector at time `t ∈ U` is nonzero at some point, the
generalized surface area has strictly positive time derivative at `t`. -/
theorem superfilamentArea_strict_increasing_of_neg_tension [I.Boundaryless] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {N : ℕ}
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} (hU : IsOpen U) {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) (hγ₁ : γ₁ < 0) {t : ℝ} (ht : t ∈ U)
    (hH : ∃ x₀ : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(TauCeti.inducedRiemannianMetric
        (n := ∞) (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
        (hflow.immersion t ht)).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X t) _ _)
      immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x₀ ≠ 0) :
    let _ := Classical.propDecidable
    0 < deriv (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ)
      (hflow.immersion τ hτ) else 0) t := by
  intro _
  let g_t := TauCeti.inducedRiemannianMetric (n := ∞) (X t)
    (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht)
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_t.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g_t
  rw [(hasDerivAt_superfilamentArea hU hflow ht).deriv]
  have hpos := integral_norm_sq_immersionMeanCurvature_pos
    (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht) hH
  have hpos' : 0 < ∫ x, ‖immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x‖ ^ 2
      ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
        (hflow.immersion t ht) := by
    have heq :
        (∫ x, ‖NormedSpace.fromTangentSpace (X t x)
            (immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x)‖ ^ 2
          ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
            (hflow.immersion t ht)) =
        (∫ x, ‖immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x‖ ^ 2
          ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
            (hflow.immersion t ht)) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      rfl
    rwa [← heq]
  exact mul_pos (neg_pos.mpr hγ₁) hpos'

/-- **Minimal surface stationarity (`aps_paper.tex:374`)**: when `γ₁² + γ₂² ≠ 0`, a point `x` of
a codimension-2 superfilament flow is stationary (`∂_t X(t, x) = 0`) if and only if the mean
curvature vanishes (`H_{X t}(x) = 0`). -/
theorem stationary_superfilamentFlow_iff_minimal [IsManifold I ∞ M] {N : ℕ}
    (hcodim : Module.finrank ℝ E + 2 = N)
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) (hγ : γ₁ ^ 2 + γ₂ ^ 2 ≠ 0)
    {t : ℝ} (ht : t ∈ U) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(TauCeti.inducedRiemannianMetric
      (n := ∞) (X t)
      (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
      (hflow.immersion t ht)).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric
        (n := ∞) (X t)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht))
    variationVelocity X t x = 0 ↔
      immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x = 0 := by
  intro _ _
  let H := NormedSpace.fromTangentSpace (X t x)
    (immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x)
  have hH_mem : H ∈ (LinearMap.range (mvfderiv I (X t) x).toLinearMap)ᗮ := by
    have hm := immersionMeanCurvature_mem_orthogonal I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x
    rw [Submodule.mem_orthogonal] at hm ⊢; rintro _ ⟨v, rfl⟩
    exact hm (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x v) ⟨v, rfl⟩
  obtain ⟨hn₁K, hn₂K, hn₁, hn₂, h12⟩ := hflow.frame t ht x
  have hK_dim : Module.finrank ℝ (LinearMap.range (mvfderiv I (X t) x).toLinearMap)ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (mvfderiv I (X t) x).toLinearMap)
    have hran : Module.finrank ℝ (LinearMap.range (mvfderiv I (X t) x).toLinearMap) =
        Module.finrank ℝ E :=
      LinearMap.finrank_range_of_inj (hflow.immersion t ht x)
    have hamb : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
    rw [hran, hamb] at hsum; omega
  have hH_span := mem_span_pair_of_finrank_eq_two hK_dim hn₁K hn₂K hn₁ hn₂ h12 hH_mem
  have hnot : ¬(γ₁ = 0 ∧ γ₂ = 0) := by rintro ⟨rfl, rfl⟩; norm_num at hγ
  have hH_iff : H = 0 ↔ immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x = 0 :=
    ⟨fun h0 ↦ (NormedSpace.fromTangentSpace (X t x)).injective (h0.trans (map_zero _).symm),
      fun h0 ↦ by simp [H, h0]⟩
  rw [hflow.flow t ht x, superfilamentEOMMeanCurvatureRhs_def,
    linear_comb_normalRot90_eq_zero_iff hn₁ hn₂ h12 hH_span γ₁ γ₂, hH_iff]; simp [hnot]

/-- **3D arc-length dissipation reduction (`N = 3`, `aps_paper.tex:388`)**: when `dim M = 1` and
`N = 3`, Eq. (10) reduces to the classical Biktashev–Holden–Zhang arc-length rate
`dL/dt = -γ₁ ∫ ‖γ''(s)‖² ds`. -/
theorem hasDerivAt_filamentLength_dim3 [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (hdim : Module.finrank ℝ E = 1)
    {X : ℝ → M → EuclideanSpace ℝ (Fin 3)} {U : Set ℝ} (hU : IsOpen U) {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsSuperfilamentFlowOn (I := I) X U γ₁ γ₂ N₁ N₂) {t : ℝ} (ht : t ∈ U)
    (v : ∀ x : M, TangentSpace I x) (hv : ∀ x : M, ‖mvfderiv I (X t) x (v x)‖ = 1) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(TauCeti.inducedRiemannianMetric
        (n := ∞) (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
        (hflow.immersion t ht)).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞)
        (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht))
    let _ := Classical.propDecidable
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ) (hflow.immersion τ hτ) else 0)
      (-γ₁ * ∫ x, ‖deriv (deriv (X t ∘ maximalGeodesic I M x (v x))) 0‖ ^ 2
        ∂inducedVolume I M (X t) (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
          (hflow.immersion t ht)) t := by
  intro _ _ _
  have hf := contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht
  have hinner := TauCeti.inducedRiemannianMetric_inner (n := ∞) (X t) hf (hflow.immersion t ht)
  have hk_eq : ∀ x : M,
      ‖immersionMeanCurvature I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X t) x‖ ^ 2 =
        ‖deriv (deriv (X t ∘ maximalGeodesic I M x (v x))) 0‖ ^ 2 := by
    intro x
    let γ := maximalGeodesic I M x (v x)
    have hs_nhds : geodesicInterval I M x (v x) ∈ 𝓝 (0 : ℝ) :=
      isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
    have hγ_geo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x (v x)
    have hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv (X t ∘ γ) s‖ = 1 := by
      filter_upwards [hs_nhds] with s hs
      have hvel_symm : mvfderiv I (X t) (γ s) (curveVelocity I γ s) = deriv (X t ∘ γ) s := by
        have hmc := mfderiv_comp_apply s ((hf (γ s)).mdifferentiableAt (by simp))
          ((hγ_geo.isGeodesicCurveOn.contMDiffOn.contMDiffAt
            (isOpen_geodesicInterval.mem_nhds hs)).mdifferentiableAt (by norm_num)) (1 : ℝ)
        rw [mfderiv_eq_fderiv] at hmc
        have hv1 : curveVelocity I γ s = mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) := curveVelocity_apply
        change NormedSpace.fromTangentSpace (X t (γ s))
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X t) (γ s) (curveVelocity I γ s)) = _
        rw [hv1, ← hmc]; rfl
      rw [← hvel_symm]
      have hnorm_v : inner ℝ (v x) (v x) = 1 :=
        (hinner x (v x) (v x)).trans (by rw [real_inner_self_eq_norm_sq, hv x, one_pow])
      have hnorm_f : inner ℝ (mvfderiv I (X t) (γ s) (curveVelocity I γ s))
          (mvfderiv I (X t) (γ s) (curveVelocity I γ s)) = 1 :=
        (hinner (γ s) _ _).symm.trans ((inner_curveVelocity_maximalGeodesic_self (I := I) hs).trans
          hnorm_v)
      rw [real_inner_self_eq_norm_sq] at hnorm_f
      nlinarith [norm_nonneg (mvfderiv I (X t) (γ s) (curveVelocity I γ s))]
    exact norm_sq_immersionMeanCurvature_eq_second_deriv_sq_of_finrank_eq_one hdim
      (hf.of_le (by simp)) hinner (hγ_geo.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs_nhds)
      (maximalGeodesic_zero x (v x)) hspeed
  simpa only [hk_eq] using hasDerivAt_superfilamentArea hU hflow ht

end AreaDissipation

section ClosedSuperfilament

/-- **Non-existence of closed boundaryless stationary superfilaments in `ℝ^N` (`aps_paper.tex:374,
388`)**: no nonempty closed boundaryless immersed (in particular, embedded)
`(N - 2)`-dimensional superfilament (`N ≥ 3`) in `ℝ^N` can be stationary under Eq. (9) when
`γ₁² + γ₂² ≠ 0`, showing why stationary minimal superfilaments require boundary anchoring. -/
theorem not_exists_closed_stationary_superfilament {k N : ℕ}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
    [IsManifold (𝓡 k) ∞ M] [CompactSpace M] [Nonempty M]
    (hk : 1 ≤ k) (hcodim : k + 2 = N)
    {X : ℝ → M → EuclideanSpace ℝ (Fin N)} {U : Set ℝ} {γ₁ γ₂ : ℝ}
    {N₁ N₂ : ℝ → M → EuclideanSpace ℝ (Fin N)}
    (hflow : IsSuperfilamentFlowOn (I := 𝓡 k) X U γ₁ γ₂ N₁ N₂) (hγ : γ₁ ^ 2 + γ₂ ^ 2 ≠ 0)
    {t : ℝ} (ht : t ∈ U)
    (hstat : ∀ x : M, variationVelocity X t x = 0) :
    False := by
  have hX_sm := contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht
  have hX_imm := hflow.immersion t ht
  let g_t := TauCeti.inducedRiemannianMetric (n := ∞) (X t) hX_sm hX_imm
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 k) y) := ⟨g_t.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun y : M ↦ TangentSpace (𝓡 k) y) := Bundle.instIsContMDiffRiemannianBundle g_t
  have hmin : ∀ x : M,
      immersionMeanCurvature (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (X t) x = 0 :=
    fun x ↦ (stationary_superfilamentFlow_iff_minimal
      (by simpa [finrank_euclideanSpace_fin] using hcodim) hflow hγ ht x).mp (hstat x)
  have hiso_imm : IsIsometricImmersion (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 2 (X t) :=
    (isIsometricImmersion_iff_contMDiff_inner_mfderiv
      (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mpr
      ⟨hX_sm.of_le (by simp),
        fun x v w ↦ (TauCeti.inducedRiemannianMetric_inner (X t) hX_sm hX_imm x v w).symm⟩
  obtain ⟨x₀, hx₀⟩ := not_forall_immersionMeanCurvature_eq_zero_euclidean
    (𝓡 k) (by simpa [finrank_euclideanSpace_fin] using hk) hiso_imm
  exact hx₀ (hmin x₀)

end ClosedSuperfilament

/-! ### 2. Concrete 4D witnesses and counterexample to literal Eq. (7) -/

section ConcreteWitnessesAndCounterexample

private theorem fderiv_saddleSurface4D (w v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ saddleSurface4D w v =
      !₂[v 0, v 1, w 1 * v 0 + w 0 * v 1, w 0 * v 0 - w 1 * v 1] := by
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let E0 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let E1 := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  let E2 := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  let E3 := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  have hfun : saddleSurface4D = fun z ↦
      P0 z • E0 + P1 z • E1 + (P0 z * P1 z) • E2 +
        ((2 : ℝ)⁻¹ • (P0 z * P0 z - P1 z * P1 z)) • E3 := by
    funext z; ext c
    fin_cases c <;> simp [saddleSurface4D_apply, P0, P1, E0, E1, E2, E3, sq, div_eq_inv_mul]
  let d0 := P0.hasFDerivAt (x := w)
  let d1 := P1.hasFDerivAt (x := w)
  have htot := (((d0.smul_const E0).fun_add (d1.smul_const E1)).fun_add
    ((d0.mul d1).smul_const E2)).fun_add
    ((((d0.mul d0).sub (d1.mul d1)).const_smul (2 : ℝ)⁻¹).smul_const E3)
  have htot' : HasFDerivAt saddleSurface4D _ w := htot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by rw [hfun]; simp)
  rw [htot'.fderiv]
  ext c; fin_cases c <;> simp [P0, P1, E0, E1, E2, E3] <;> ring

/-- **Curved minimal superfilament witness in `ℝ⁴` (`N = 4`)**: `saddleSurface4D` has vanishing
mean curvature vector `H(0) = 0` while its second fundamental form at `0` is nonzero. -/
theorem meanCurvatureVector_saddleSurface4D_zero :
    meanCurvatureVector saddleSurface4D 0 = 0 := by
  have hinj : Injective (fderiv ℝ saddleSurface4D 0) :=
    isSuperfilamentImmersionOn_saddleSurface4D.injective_fderiv (Set.mem_univ 0)
  have h2 : ContDiffAt ℝ 2 saddleSurface4D 0 :=
    isSuperfilamentImmersionOn_saddleSurface4D.contDiffAt (Set.mem_univ 0)
  have hfd0 (v : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ saddleSurface4D 0 v = !₂[v 0, v 1, 0, 0] := by
    simpa using fderiv_saddleSurface4D 0 v
  have horth : Orthonormal ℝ
      (fun m : Fin 2 ↦ fderiv ℝ saddleSurface4D 0 (EuclideanSpace.single m (1 : ℝ))) := by
    rw [orthonormal_iff_ite]; intro j k
    rw [hfd0, hfd0, PiLp.inner_apply, Fin.sum_univ_four]; fin_cases j <;> fin_cases k <;> simp
  let u : Fin 2 → (fderiv ℝ saddleSurface4D 0).range := fun m ↦
    ⟨fderiv ℝ saddleSurface4D 0 (EuclideanSpace.single m (1 : ℝ)), LinearMap.mem_range_self _ _⟩
  have hu : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun j k ↦ by
    simpa [u] using orthonormal_iff_ite.mp horth j k
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (fderiv ℝ saddleSurface4D 0).range := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin, Fintype.card_fin]
  let b := (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent
    hcard).toOrthonormalBasis (by simpa using hu)
  have he (m : Fin 2) : fderiv ℝ saddleSurface4D 0 (EuclideanSpace.single m (1 : ℝ)) = b m := by
    simp [b, u, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hH0_mem : meanCurvatureVector saddleSurface4D 0 ∈ (fderiv ℝ saddleSurface4D 0).rangeᗮ :=
    meanCurvatureVector_mem_orthogonal saddleSurface4D 0
  generalize hH0_eq : meanCurvatureVector saddleSurface4D 0 = H0 at hH0_mem ⊢
  have hH0_0 : H0 0 = 0 := by
    have hm := Submodule.inner_left_of_mem_orthogonal
      (LinearMap.mem_range_self (fderiv ℝ saddleSurface4D 0).toLinearMap
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) hH0_mem
    simpa [hfd0, PiLp.inner_apply, Fin.sum_univ_four] using hm
  have hH0_1 : H0 1 = 0 := by
    have hm := Submodule.inner_left_of_mem_orthogonal
      (LinearMap.mem_range_self (fderiv ℝ saddleSurface4D 0).toLinearMap
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) hH0_mem
    simpa [hfd0, PiLp.inner_apply, Fin.sum_univ_four] using hm
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let E0 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let E1 := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  let Lν : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((-H0 2) • P1 - H0 3 • P0).smulRight E0 + ((-H0 2) • P0 + H0 3 • P1).smulRight E1
  let ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun w ↦ Lν w + !₂[0, 0, H0 2, H0 3]
  have hν_orth : ∀ w : EuclideanSpace ℝ (Fin 2), ν w ∈ (fderiv ℝ saddleSurface4D w).rangeᗮ := by
    intro w; rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    change ⟪fderiv ℝ saddleSurface4D w v, ν w⟫ = 0
    rw [fderiv_saddleSurface4D, PiLp.inner_apply, Fin.sum_univ_four]
    simp [ν, Lν, P0, P1, E0, E1]; ring
  have hν_zero : ν 0 = H0 := by
    ext c; fin_cases c <;> simp [ν, Lν, P0, P1, E0, E1, hH0_0, hH0_1]
  have h1 := inner_sum_fderiv_normalField_eq_neg_meanCurvature hinj h2
    (Filter.Eventually.of_forall hν_orth) (Lν.hasFDerivAt.add_const _).differentiableAt b he
  rw [hν_zero, hH0_eq, Fin.sum_univ_two, hfd0, hfd0, (Lν.hasFDerivAt.add_const _).fderiv] at h1
  simpa [Lν, P0, P1, E0, E1, PiLp.inner_apply, Fin.sum_univ_four] using h1

/-- Consequently, `saddleSurface4D` is stationary at `0` under Eq. (9) for all `(γ₁, γ₂)`. -/
theorem superfilamentEOMMeanCurvatureRhs_saddleSurface4D_zero (gamma1 gamma2 : ℝ)
    (N₁ N₂ : EuclideanSpace ℝ (Fin 4)) :
    superfilamentEOMMeanCurvatureRhs gamma1 gamma2 N₁ N₂
      (meanCurvatureVector saddleSurface4D 0) = 0 := by
  simp [superfilamentEOMMeanCurvatureRhs_def, meanCurvatureVector_saddleSurface4D_zero]

/-- **Concrete 4D evolving spherical superfilament (`N = 4`, `S² × {z(t)} ⊂ ℝ⁴`)**:
shrinking radius `R(t) = √(R₀² - 4 γ₁ t)` and 4th-coordinate drift
`z(t) = (γ₂ / γ₁) (R₀ - √(R₀² - 4 γ₁ t))` for a unit vector `p ∈ ℝ³` (`‖p‖ = 1`). -/
def evolvingSphere4D (R0 gamma1 gamma2 t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  let R := Real.sqrt (R0 ^ 2 - 4 * gamma1 * t)
  let z := (gamma2 / gamma1) * (R0 - R)
  !₂[R * p 0, R * p 1, R * p 2, z]

/-- First unit normal vector `N₁(p) = (p₀, p₁, p₂, 0)` (radial normal in `ℝ³ × {0}`) along the
4D spherical superfilament `evolvingSphere4D`. -/
def sphereNormal1 (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0, p 1, p 2, 0]

/-- Second unit normal vector `N₂ = (0, 0, 0, 1)` along the 4th ambient axis of `ℝ⁴` for the
4D spherical superfilament `evolvingSphere4D`. -/
def sphereNormal2 : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 0, 0, 1]

theorem sphereNormalFrame_orthonormal {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    ‖sphereNormal1 p‖ = 1 ∧ ‖sphereNormal2‖ = 1 ∧ ⟪sphereNormal1 p, sphereNormal2⟫ = 0 := by
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have h1 : ‖p‖ ^ 2 = 1 := by rw [hp, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1; linarith
  refine ⟨?_, ?_, by rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [sphereNormal1, sphereNormal2]⟩
  · have hsq : ‖sphereNormal1 p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [sphereNormal1]; linarith
    nlinarith [norm_nonneg (sphereNormal1 p)]
  · have hsq : ‖sphereNormal2‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [sphereNormal2]
    nlinarith [norm_nonneg sphereNormal2]

private theorem hasDerivAt_normalRadialDrift {N : ℕ} {n₁ n₂ : EuclideanSpace ℝ (Fin N)}
    (hn₁ : ‖n₁‖ = 1) (h12 : ⟪n₁, n₂⟫ = 0)
    {c d R0 gamma1 gamma2 t : ℝ} (hc : c = 2 * d) (hγ₁ : gamma1 ≠ 0)
    (ht : c * gamma1 * t < R0 ^ 2) :
    let R := Real.sqrt (R0 ^ 2 - c * gamma1 * t)
    HasDerivAt (fun τ ↦ Real.sqrt (R0 ^ 2 - c * gamma1 * τ) • n₁ +
        ((gamma2 / gamma1) * (R0 - Real.sqrt (R0 ^ 2 - c * gamma1 * τ))) • n₂)
      (superfilamentEOMMeanCurvatureRhs gamma1 gamma2 n₁ n₂ (-(d / R) • n₁)) t := by
  intro R
  have hpos : 0 < R0 ^ 2 - c * gamma1 * t := sub_pos.mpr ht
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hlin : HasDerivAt (fun τ ↦ R0 ^ 2 - c * gamma1 * τ) (-c * gamma1) t :=
    (((hasDerivAt_id' t).const_mul (c * gamma1)).const_sub (R0 ^ 2)).congr_deriv (by ring)
  have hR_deriv : HasDerivAt (fun τ ↦ Real.sqrt (R0 ^ 2 - c * gamma1 * τ)) (-d * gamma1 / R) t :=
    (hlin.sqrt hpos.ne').congr_deriv (by dsimp only [R]; rw [hc]; field_simp)
  have hz_deriv : HasDerivAt
      (fun τ ↦ (gamma2 / gamma1) * (R0 - Real.sqrt (R0 ^ 2 - c * gamma1 * τ))) (d * gamma2 / R) t :=
    (((hasDerivAt_const t R0).sub hR_deriv).const_mul (gamma2 / gamma1)).congr_deriv
      (by field_simp; ring)
  have hn1_sq : ⟪n₁, n₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
  have hn21 : ⟪n₂, n₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  convert (hR_deriv.smul_const n₁).add (hz_deriv.smul_const n₂) using 1
  simp only [superfilamentEOMMeanCurvatureRhs_def, normalRot90_apply, real_inner_smul_right,
    hn1_sq, hn21, mul_one, mul_zero, zero_smul, zero_sub, smul_neg, smul_smul]
  rw [show -d * gamma1 / R = gamma1 * -(d / R) by ring,
    show d * gamma2 / R = -(gamma2 * -(d / R)) by ring, neg_smul]

/-- **Exact 4D spherical superfilament evolution & area dissipation witness (`N = 4`)**:
for any `R₀ > 0`, `γ₁ ≠ 0`, `γ₂ : ℝ`, time `t` with `4 γ₁ t < R₀²`, and unit vector `p ∈ S² ⊂ ℝ³`,
the 4D spherical superfilament `evolvingSphere4D` with mean curvature vector
`H(t, p) = -(2 / R(t)) • sphereNormal1 p` solves Eq. (9) (`∂_t X = γ₁ H + γ₂ ε̄ · H`) with both
radial shrinkage (`-2 γ₁ / R(t)`) and 4th-coordinate drift (`+2 γ₂ / R(t)`), and its area
`A(t) = 4 π (R₀² - 4 γ₁ t)` satisfies Eq. (10) (`A'(t) = -16 π γ₁ = -γ₁ (4 / R(t)²) (4 π R(t)²)`).
-/
theorem evolvingSphere4D_solves_eom_and_area_dissipation {R0 gamma1 gamma2 t : ℝ}
    (hγ₁ : gamma1 ≠ 0) (ht : 4 * gamma1 * t < R0 ^ 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    let R := Real.sqrt (R0 ^ 2 - 4 * gamma1 * t)
    let Hvec := (-(2 / R)) • sphereNormal1 p
    HasDerivAt (fun τ ↦ evolvingSphere4D R0 gamma1 gamma2 τ p)
      (superfilamentEOMMeanCurvatureRhs gamma1 gamma2 (sphereNormal1 p) sphereNormal2 Hvec) t ∧
    HasDerivAt (fun τ ↦ 4 * Real.pi * (R0 ^ 2 - 4 * gamma1 * τ))
      (-gamma1 * ((2 / R) ^ 2 * (4 * Real.pi * R ^ 2))) t := by
  intro R Hvec
  have hpos : 0 < R0 ^ 2 - 4 * gamma1 * t := sub_pos.mpr ht
  have hR_sq : R ^ 2 = R0 ^ 2 - 4 * gamma1 * t := Real.sq_sqrt hpos.le
  obtain ⟨hn₁, _, h12⟩ := sphereNormalFrame_orthonormal hp
  have hdecomp : (fun τ ↦ evolvingSphere4D R0 gamma1 gamma2 τ p) =
      fun τ ↦ Real.sqrt (R0 ^ 2 - 4 * gamma1 * τ) • sphereNormal1 p +
        ((gamma2 / gamma1) * (R0 - Real.sqrt (R0 ^ 2 - 4 * gamma1 * τ))) • sphereNormal2 := by
    funext τ; ext i; fin_cases i <;> simp [evolvingSphere4D, sphereNormal1, sphereNormal2]
  refine ⟨?_, ?_⟩
  · rw [hdecomp]; exact hasDerivAt_normalRadialDrift hn₁ h12 (c := 4) (d := 2) (by norm_num) hγ₁ ht
  · have hlin : HasDerivAt (fun τ ↦ R0 ^ 2 - 4 * gamma1 * τ) (-4 * gamma1) t :=
      (((hasDerivAt_id' t).const_mul (4 * gamma1)).const_sub (R0 ^ 2)).congr_deriv (by ring)
    convert hlin.const_mul (4 * Real.pi) using 1
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp; ring

/-- **Counterexample witness to literal Eq. (7) (`aps_paper.tex:347`)**: the harmonic rotating
2D field `U(ρ, φ) = (cos φ ρ₀ + sin φ ρ₁, -sin φ ρ₀ + cos φ ρ₁)` solves the 2D rotating wave
equation with `P = ![1, 1]`, linear rotational reaction `F(u) = (u₁, -u₀)`, and `ω = 1`. -/
def linearSpiral2D (ρ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos φ * ρ 0 + Real.sin φ * ρ 1, -Real.sin φ * ρ 0 + Real.cos φ * ρ 1]

private theorem hasDerivAt_linearSpiral2D_phi (ρ : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    HasDerivAt (fun ψ ↦ linearSpiral2D ρ ψ)
      ![-Real.sin φ * ρ 0 + Real.cos φ * ρ 1, -Real.cos φ * ρ 0 - Real.sin φ * ρ 1] φ := by
  have hdecomp : (fun ψ ↦ linearSpiral2D ρ ψ) =
      fun ψ ↦ Real.cos ψ • ![ρ 0, ρ 1] + Real.sin ψ • ![ρ 1, -ρ 0] := by
    funext ψ; ext s; fin_cases s <;> simp [linearSpiral2D]; ring
  rw [hdecomp]
  convert (((Real.hasDerivAt_cos φ).smul_const (![ρ 0, ρ 1] : Fin 2 → ℝ)).add
    ((Real.hasDerivAt_sin φ).smul_const (![ρ 1, -ρ 0] : Fin 2 → ℝ))) using 1
  ext s; fin_cases s <;> simp; ring

/-- `linearSpiral2D` is a genuine 2D rotating wave solution with frequency `ω = 1`. -/
theorem isRotatingSpiralWave2D_linearSpiral2D :
    IsRotatingSpiralWave2D ![1, 1] (fun u ↦ ![u 1, -u 0]) 1 linearSpiral2D := by
  rw [IsRotatingSpiralWave2D_def]; intro ρ φ
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let Ls : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ![Real.cos φ • P0 + Real.sin φ • P1, (-Real.sin φ) • P0 + Real.cos φ • P1]
  have hfun (s : Fin 2) : (fun x : EuclideanSpace ℝ (Fin 2) ↦ linearSpiral2D x φ s) = Ls s :=
    funext fun x ↦ by fin_cases s <;> simp [Ls, linearSpiral2D, P0, P1]
  have hlap_zero (s : Fin 2) : Δ (fun x ↦ linearSpiral2D x φ s) ρ = 0 := by
    rw [hfun s, TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (Ls s) = fun _ ↦ Ls s from funext fun _ ↦ (Ls s).fderiv,
      fderiv_const_apply, ContinuousLinearMap.map_zero]
  have hd_phi := hasDerivAt_linearSpiral2D_phi ρ φ
  refine ⟨fun s ↦ by rw [hfun s]; exact (Ls s).contDiff.contDiffAt,
    hd_phi.differentiableAt.hasDerivAt, fun s ↦ ?_⟩
  have hds : deriv (fun ψ ↦ linearSpiral2D ρ ψ s) φ =
      (![-Real.sin φ * ρ 0 + Real.cos φ * ρ 1,
        -Real.cos φ * ρ 0 - Real.sin φ * ρ 1] : Fin 2 → ℝ) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      s).hasFDerivAt.comp_hasDerivAt φ hd_phi).deriv
  rw [hds, hlap_zero s]; fin_cases s <;> simp [linearSpiral2D]; ring

/-- **Disproof of literal Eq. (7) (`aps_paper.tex:347`)**: for the stationary planar superfilament
(`divN = 0`, `vN = 0`, `ω̃ = 0`) carrying `linearSpiral2D` (`ω = 1`), the repaired Eq. (7) RHS
vanishes (`0`), whereas the literal Eq. (7) RHS (`+ ω ∂_φ U`) is nonzero at `ρ = !₂[1, 0]`, `φ = 0`.
-/
theorem linearizedRDERhsLiteral_linearSpiral2D_ne_zero :
    let ρ₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let dUdRho : Fin 2 → (Fin 2 → ℝ) := fun c ↦ ![linearSpiral2D (EuclideanSpace.single c 1) 0 0,
      linearSpiral2D (EuclideanSpace.single c 1) 0 1]
    let dUdPhi : Fin 2 → ℝ := deriv (fun ψ ↦ linearSpiral2D ρ₀ ψ) 0
    linearizedRDERhsRepaired ![1, 1] 0 0 0 dUdRho dUdPhi = 0 ∧
      linearizedRDERhsLiteral ![1, 1] 0 0 1 dUdRho dUdPhi ≠ 0 := by
  intro ρ₀ dUdRho dUdPhi
  have hd_phi : dUdPhi = ![0, -1] := by
    simpa [ρ₀] using (hasDerivAt_linearSpiral2D_phi ρ₀ 0).deriv
  refine ⟨by rw [linearizedRDERhsRepaired_def]; ext s; simp [Matrix.mulVec, dotProduct], ?_⟩
  intro heq; rw [linearizedRDERhsLiteral_def] at heq
  have h1 := congrFun heq 1; simp [hd_phi, Matrix.mulVec, dotProduct] at h1

end ConcreteWitnessesAndCounterexample

/-! ### 3. Concrete formal producers of `IsSuperfilamentFlowOn` -/

section ConcreteSuperfilamentFlows

local instance instFactFinrankEuc2 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance instFactFinrankEuc3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem norm_euc3_eq_one {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using h
  nlinarith [norm_nonneg (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))]

private theorem hasDerivAt_euc3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun x ↦ (!₂[f0 x, f1 x, f2 x] : EuclideanSpace ℝ (Fin 3)))
      !₂[d0, d1, d2] t := by
  let e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hdecomp : (fun x ↦ (!₂[f0 x, f1 x, f2 x] : EuclideanSpace ℝ (Fin 3))) =
      fun x ↦ f0 x • e0 + f1 x • e1 + f2 x • e2 := by
    funext x; ext i; fin_cases i <;> simp [e0, e1, e2]
  rw [hdecomp]
  refine (((h0.smul_const e0).add (h1.smul_const e1)).add (h2.smul_const e2)).congr_deriv ?_
  ext i; fin_cases i <;> simp [e0, e1, e2]

private theorem contMDiffOn_euc3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f0 f1 f2 : M → ℝ} {s : Set M} {n : ℕ∞ω}
    (h0 : ContMDiffOn I 𝓘(ℝ) n f0 s) (h1 : ContMDiffOn I 𝓘(ℝ) n f1 s)
    (h2 : ContMDiffOn I 𝓘(ℝ) n f2 s) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) n (fun x ↦ !₂[f0 x, f1 x, f2 x]) s := by
  have hdecomp : (fun x ↦ (!₂[f0 x, f1 x, f2 x] : EuclideanSpace ℝ (Fin 3))) = fun x ↦
      f0 x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        f1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        f2 x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext x; ext i; fin_cases i <;> simp
  rw [hdecomp]
  exact ((h0.smul contMDiffOn_const).add (h1.smul contMDiffOn_const)).add
    (h2.smul contMDiffOn_const)

/-- **3D helical binormal superfilament flow (`N = 3`, `γ₁ = 0`)**:
a helix evolving along its binormal `helixNormal1` with speed `(3 / 5) * γ₂`, whose tangent space
and normal frame vary in time whenever `γ₂ ≠ 0`. -/
def helixFlow3D (gamma2 τ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 / 5 : ℝ) * Real.cos (s + (4 / 5 : ℝ) * gamma2 * τ),
     (3 / 5 : ℝ) * Real.sin (s + (4 / 5 : ℝ) * gamma2 * τ),
     (4 / 5 : ℝ) * s - (9 / 25 : ℝ) * gamma2 * τ]

/-- First unit normal vector (binormal) along `helixFlow3D`. -/
def helixNormal1 (gamma2 τ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(4 / 5 : ℝ) * Real.sin (s + (4 / 5 : ℝ) * gamma2 * τ),
     (4 / 5 : ℝ) * Real.cos (s + (4 / 5 : ℝ) * gamma2 * τ),
     -(3 / 5 : ℝ)]

/-- Second unit normal vector (principal normal) along `helixFlow3D`. -/
def helixNormal2 (gamma2 τ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.cos (s + (4 / 5 : ℝ) * gamma2 * τ),
     -Real.sin (s + (4 / 5 : ℝ) * gamma2 * τ),
     0]

private def helixTangent3D (gamma2 τ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(3 / 5 : ℝ) * Real.sin (s + (4 / 5 : ℝ) * gamma2 * τ),
     (3 / 5 : ℝ) * Real.cos (s + (4 / 5 : ℝ) * gamma2 * τ),
     (4 / 5 : ℝ)]

private theorem hasDerivAt_helixFlow3D_s (gamma2 τ s : ℝ) :
    HasDerivAt (fun u ↦ helixFlow3D gamma2 τ u) (helixTangent3D gamma2 τ s) s := by
  have hθ : HasDerivAt (fun u : ℝ ↦ u + (4 / 5 : ℝ) * gamma2 * τ) 1 s :=
    (hasDerivAt_id' s).add_const _
  exact hasDerivAt_euc3 (((hθ.cos).const_mul (3 / 5 : ℝ)).congr_deriv (by ring))
    (((hθ.sin).const_mul (3 / 5 : ℝ)).congr_deriv (by ring))
    ((((hasDerivAt_id' s).const_mul (4 / 5 : ℝ)).sub_const _).congr_deriv (by ring))

private theorem norm_helixTangent3D (gamma2 τ s : ℝ) : ‖helixTangent3D gamma2 τ s‖ = 1 :=
  norm_euc3_eq_one <| by
    have htrig := Real.sin_sq_add_cos_sq (s + (4 / 5 : ℝ) * gamma2 * τ); nlinarith

private theorem mvfderiv_helixFlow3D (gamma2 τ s : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) s) :
    mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 τ) s v =
      NormedSpace.fromTangentSpace s v • helixTangent3D gamma2 τ s := by
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv,
    (hasDerivAt_helixFlow3D_s gamma2 τ s).hasFDerivAt.fderiv]; rfl

/-- **`helixFlow3D` is a genuine 3D superfilament flow (`N = 3`, `γ₁ = 0`)**:
it satisfies `IsSuperfilamentFlowOn` on `U = Set.univ` with time-varying orthonormal normal frame
`(helixNormal1 gamma2, helixNormal2 gamma2)`. -/
theorem isSuperfilamentFlowOn_helixFlow3D (gamma2 : ℝ) :
    IsSuperfilamentFlowOn (I := 𝓘(ℝ, ℝ)) (helixFlow3D gamma2) Set.univ 0 gamma2
      (helixNormal1 gamma2) (helixNormal2 gamma2) := by
  have hX : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Function.uncurry (helixFlow3D gamma2)) (Set.univ ×ˢ Set.univ) := by
    have hfst : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) := contMDiff_fst
    have hsnd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contMDiff_snd
    have hθ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun q : ℝ × ℝ ↦ q.2 + (4 / 5 : ℝ) * gamma2 * q.1) :=
      hsnd.add ((contMDiff_const (c := (4 / 5 : ℝ) * gamma2)).mul hfst)
    exact contMDiffOn_euc3
      (contMDiff_const.mul (Real.contDiff_cos.contMDiff.comp hθ)).contMDiffOn
      (contMDiff_const.mul (Real.contDiff_sin.contMDiff.comp hθ)).contMDiffOn
      ((contMDiff_const.mul hsnd).sub (contMDiff_const.mul hfst)).contMDiffOn
  have hinj : ∀ τ ∈ (Set.univ : Set ℝ), ∀ s : ℝ,
      Function.Injective (mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 τ) s) := by
    intro τ _ s v w hvw; simp only [mvfderiv_helixFlow3D] at hvw
    have hne : helixTangent3D gamma2 τ s ≠ 0 := fun h0 ↦ by
      have hn := norm_helixTangent3D gamma2 τ s; rw [h0, norm_zero] at hn; norm_num at hn
    exact (NormedSpace.fromTangentSpace s).injective (smul_left_injective ℝ hne hvw)
  have hn2 : ∀ τ s, ‖helixNormal2 gamma2 τ s‖ = 1 := fun τ s ↦ norm_euc3_eq_one <| by
    have htrig := Real.sin_sq_add_cos_sq (s + (4 / 5 : ℝ) * gamma2 * τ); nlinarith
  have h12 : ∀ τ s, ⟪helixNormal1 gamma2 τ s, helixNormal2 gamma2 τ s⟫ = 0 := fun τ s ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [helixNormal1, helixNormal2]; ring
  refine ⟨hX, hinj, fun τ _ s ↦ ⟨?_, ?_, ?_, hn2 τ s, h12 τ s⟩, fun τ hτ s ↦ ?_⟩
  · rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    have h0 : ⟪helixTangent3D gamma2 τ s, helixNormal1 gamma2 τ s⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [helixTangent3D, helixNormal1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
      have htrig := Real.sin_sq_add_cos_sq (s + (4 / 5 : ℝ) * gamma2 * τ); nlinarith
    change ⟪mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 τ) s v, helixNormal1 gamma2 τ s⟫ = 0
    rw [mvfderiv_helixFlow3D, real_inner_smul_left, h0, mul_zero]
  · rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    have h0 : ⟪helixTangent3D gamma2 τ s, helixNormal2 gamma2 τ s⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [helixTangent3D, helixNormal2]; ring
    change ⟪mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 τ) s v, helixNormal2 gamma2 τ s⟫ = 0
    rw [mvfderiv_helixFlow3D, real_inner_smul_left, h0, mul_zero]
  · exact norm_euc3_eq_one <| by
      have htrig := Real.sin_sq_add_cos_sq (s + (4 / 5 : ℝ) * gamma2 * τ); nlinarith
  · have hsm := contMDiff_slice_of_contMDiffOn_uncurry hX hτ
    let gτ := TauCeti.inducedRiemannianMetric (n := ∞) (helixFlow3D gamma2 τ) hsm (hinj τ hτ)
    let _ : RiemannianBundle (fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y) := ⟨gτ.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y) :=
      Bundle.instIsContMDiffRiemannianBundle gτ
    let c : ℝ → ℝ := fun u ↦ s + u
    have hderiv_comp : ∀ u : ℝ,
        HasDerivAt (helixFlow3D gamma2 τ ∘ c) (helixTangent3D gamma2 τ (s + u)) u := fun u ↦
      ((hasDerivAt_helixFlow3D_s gamma2 τ (s + u)).scomp u
        ((hasDerivAt_id' u).const_add s)).congr_deriv (by simp)
    have hc_speed : ∀ᶠ u in 𝓝 (0 : ℝ), ‖deriv (helixFlow3D gamma2 τ ∘ c) u‖ = 1 :=
      Filter.Eventually.of_forall fun u ↦ by rw [(hderiv_comp u).deriv, norm_helixTangent3D]
    have hd2 : deriv (deriv (helixFlow3D gamma2 τ ∘ c)) 0 =
        (3 / 5 : ℝ) • helixNormal2 gamma2 τ s := by
      rw [show deriv (helixFlow3D gamma2 τ ∘ c) = fun u ↦ helixTangent3D gamma2 τ (s + u) from
        funext fun u ↦ (hderiv_comp u).deriv]
      have hθ : HasDerivAt (fun u : ℝ ↦ s + u + (4 / 5 : ℝ) * gamma2 * τ) 1 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add s).add_const _
      have hd := hasDerivAt_euc3 ((hθ.sin).const_mul (-(3 / 5 : ℝ)))
        ((hθ.cos).const_mul (3 / 5 : ℝ)) (hasDerivAt_const (0 : ℝ) (4 / 5 : ℝ))
      change HasDerivAt (fun u ↦ helixTangent3D gamma2 τ (s + u)) _ 0 at hd
      rw [hd.deriv]; ext i; fin_cases i <;> simp [helixNormal2]
    have hc_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 c 0 :=
      (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
    have hH : NormedSpace.fromTangentSpace (helixFlow3D gamma2 τ s)
        (immersionMeanCurvature 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (helixFlow3D gamma2 τ) s) = (3 / 5 : ℝ) • helixNormal2 gamma2 τ s := by
      rw [immersionMeanCurvature_eq_deriv_deriv_of_unitSpeed (by simp) (hsm.of_le (by simp))
        (fun y u w ↦ TauCeti.inducedRiemannianMetric_inner (n := ∞) (helixFlow3D gamma2 τ)
          hsm (hinj τ hτ) y u w) hc_sm (add_zero s) hc_speed, hd2]
    have hvel : variationVelocity (helixFlow3D gamma2) τ s =
        ((3 / 5 : ℝ) * gamma2) • helixNormal1 gamma2 τ s := by
      have hθt : HasDerivAt (fun t : ℝ ↦ s + (4 / 5 : ℝ) * gamma2 * t) ((4 / 5 : ℝ) * gamma2) τ :=
        (((hasDerivAt_id' τ).const_mul ((4 / 5 : ℝ) * gamma2)).const_add s).congr_deriv (by ring)
      have hd := hasDerivAt_euc3 ((hθt.cos).const_mul (3 / 5 : ℝ))
        ((hθt.sin).const_mul (3 / 5 : ℝ))
        (((hasDerivAt_id' τ).const_mul ((9 / 25 : ℝ) * gamma2)).const_sub ((4 / 5 : ℝ) * s))
      change HasDerivAt (fun t ↦ helixFlow3D gamma2 t s) _ τ at hd
      rw [variationVelocity_def, hd.deriv]; ext i; fin_cases i <;> simp [helixNormal1] <;> ring
    have hn2_inner : ⟪helixNormal2 gamma2 τ s, helixNormal2 gamma2 τ s⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hn2 τ s, one_pow]
    change variationVelocity (helixFlow3D gamma2) τ s =
      superfilamentEOMMeanCurvatureRhs 0 gamma2 (helixNormal1 gamma2 τ s)
        (helixNormal2 gamma2 τ s) (NormedSpace.fromTangentSpace (helixFlow3D gamma2 τ s)
          (immersionMeanCurvature 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (helixFlow3D gamma2 τ) s))
    rw [hH, hvel, superfilamentEOMMeanCurvatureRhs_def, zero_smul, zero_add, normalRot90_apply,
      real_inner_smul_right, real_inner_smul_right, hn2_inner, h12 τ s, mul_one, mul_zero,
      zero_smul, sub_zero, smul_smul]; congr 1; ring

/-- Whenever `γ₂ ≠ 0`, the tangent space of `helixFlow3D` varies strictly with time `τ`. -/
theorem helixFlow3D_tangent_space_varies {gamma2 : ℝ} (hγ₂ : gamma2 ≠ 0) :
    ∃ τ₁ τ₂ : ℝ,
      LinearMap.range (mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 τ₁) 0).toLinearMap ≠
        LinearMap.range (mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 τ₂) 0).toLinearMap := by
  let τ₂ : ℝ := 5 * Real.pi / (8 * gamma2)
  refine ⟨0, τ₂, fun heq ↦ ?_⟩
  have hmem : helixTangent3D gamma2 τ₂ 0 ∈
      LinearMap.range (mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 0) 0).toLinearMap := by
    rw [heq]; refine ⟨(NormedSpace.fromTangentSpace (0 : ℝ)).symm (1 : ℝ), ?_⟩
    change mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 τ₂) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1) = helixTangent3D gamma2 τ₂ 0
    rw [mvfderiv_helixFlow3D, ContinuousLinearEquiv.apply_symm_apply, one_smul]
  obtain ⟨c, hc⟩ := hmem
  change mvfderiv 𝓘(ℝ, ℝ) (helixFlow3D gamma2 0) 0 c = helixTangent3D gamma2 τ₂ 0 at hc
  rw [mvfderiv_helixFlow3D] at hc
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hc
  have harg : (0 : ℝ) + (4 / 5 : ℝ) * gamma2 * τ₂ = Real.pi / 2 := by
    dsimp only [τ₂]; field_simp; ring
  simp only [helixTangent3D, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero,
    add_zero, Real.sin_zero, harg, Real.sin_pi_div_two] at h0
  norm_num at h0

/-- **Compact closed 1D shrinking and drifting circle flow (`N = 3`, `M = S¹`)**:
radius `R(τ) = √(R₀² - 2 γ₁ τ)` and axial drift `z(τ) = (γ₂ / γ₁) (R₀ - R(τ))`. -/
def circleFlow3D (R0 gamma1 gamma2 τ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 3) :=
  let R := Real.sqrt (R0 ^ 2 - 2 * gamma1 * τ)
  let z := (gamma2 / gamma1) * (R0 - R)
  !₂[R * p.1 0, R * p.1 1, z]

/-- Outward radial unit normal vector `(p₀, p₁, 0)` along `circleFlow3D`. -/
def circleNormal1 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 0, p.1 1, 0]

/-- Axial unit normal vector `(0, 0, 1)` along `circleFlow3D`. -/
def circleNormal2 : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 1]

private def sphereEmbed (k : ℕ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  ∑ i : Fin k, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))

private theorem sphereEmbed_castSucc (k : ℕ) (u : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    sphereEmbed k u j.castSucc = u j := by simp [sphereEmbed, Pi.single_apply]

private theorem sphereEmbed_last (k : ℕ) (u : EuclideanSpace ℝ (Fin k)) :
    sphereEmbed k u (Fin.last k) = 0 := by simp [sphereEmbed, Fin.castSucc_ne_last]

private theorem inner_sphereEmbed (k : ℕ) (u w : EuclideanSpace ℝ (Fin k)) :
    ⟪sphereEmbed k u, sphereEmbed k w⟫ = ⟪u, w⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [sphereEmbed_castSucc, sphereEmbed_last]

private theorem norm_sphereEmbed (k : ℕ) (u : EuclideanSpace ℝ (Fin k)) :
    ‖sphereEmbed k u‖ = ‖u‖ := by
  have hsq : ‖sphereEmbed k u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sphereEmbed]
  nlinarith [norm_nonneg (sphereEmbed k u), norm_nonneg u]

private theorem injective_sphereEmbed (k : ℕ) : Function.Injective (sphereEmbed k) :=
  fun u w h ↦ sub_eq_zero.mp <| by
    rw [← norm_eq_zero, ← norm_sphereEmbed, map_sub, h, sub_self, norm_zero]

private theorem inner_sphereEmbed_last (k : ℕ) (u : EuclideanSpace ℝ (Fin k)) :
    ⟪sphereEmbed k u, EuclideanSpace.single (Fin.last k) (1 : ℝ)⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [sphereEmbed_last, Fin.castSucc_ne_last]

private theorem norm_single_last (k : ℕ) :
    ‖(EuclideanSpace.single (Fin.last k) (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single (Fin.last k) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; simp [Fin.castSucc_ne_last]
  nlinarith [norm_nonneg (EuclideanSpace.single (Fin.last k) (1 : ℝ) :
    EuclideanSpace ℝ (Fin (k + 1)))]

private def sphereFlow (k : ℕ) (c R0 gamma1 gamma2 τ : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : EuclideanSpace ℝ (Fin (k + 1)) :=
  Real.sqrt (R0 ^ 2 - c * gamma1 * τ) • sphereEmbed k p.1 +
    ((gamma2 / gamma1) * (R0 - Real.sqrt (R0 ^ 2 - c * gamma1 * τ))) •
      EuclideanSpace.single (Fin.last k) (1 : ℝ)

private theorem contMDiffOn_sphereFlow {d : ℕ} (c R0 gamma1 gamma2 : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1 + 1))) ∞
      (Function.uncurry (sphereFlow (d + 1) c R0 gamma1 gamma2))
      ({τ : ℝ | c * gamma1 * τ < R0 ^ 2} ×ˢ Set.univ) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let U : Set ℝ := {τ | c * gamma1 * τ < R0 ^ 2}
  have hrad : ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞
      (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        Real.sqrt (R0 ^ 2 - c * gamma1 * q.1)) (U ×ˢ Set.univ) :=
    (((contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn (s := U)).sqrt
      fun _ hτ ↦ (sub_pos.mpr hτ).ne').contMDiffOn.comp
      (contMDiff_fst : ContMDiff (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ) ∞ Prod.fst).contMDiffOn fun _ h ↦ h.1
  have hcoe : ContMDiff (𝓘(ℝ).prod (𝓡 d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
      (fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (q.2 : EuclideanSpace ℝ (Fin (d + 1)))) :=
    (contMDiff_coe_sphere (m := ω) (n := d)).of_le le_top |>.comp
      (contMDiff_snd : ContMDiff (𝓘(ℝ).prod (𝓡 d)) (𝓡 d) ∞ Prod.snd)
  exact (hrad.smul ((sphereEmbed (d + 1)).contDiff.contMDiff.comp hcoe).contMDiffOn).add
    ((contMDiffOn_const.mul (contMDiffOn_const.sub hrad)).smul contMDiffOn_const)

private theorem mvfderiv_sphereFlow {d : ℕ}
    (c R0 gamma1 gamma2 τ : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (v : TangentSpace (𝓡 d) p) :
    mvfderiv (𝓡 d) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) p v =
      Real.sqrt (R0 ^ 2 - c * gamma1 * τ) •
        sphereEmbed (d + 1) (mvfderiv (𝓡 d) Subtype.val p v) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact mvfderiv_comp_hasFDerivAt
    (((sphereEmbed (d + 1)).hasFDerivAt.const_smul (Real.sqrt (R0 ^ 2 - c * gamma1 * τ))).add_const
      _) ((contMDiff_coe_sphere (m := 1) (n := d)).mdifferentiableAt one_ne_zero) v

private theorem injective_mvfderiv_sphereFlow {d : ℕ}
    (c R0 gamma1 gamma2 τ : ℝ) (hτ : c * gamma1 * τ < R0 ^ 2)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Function.Injective (mvfderiv (𝓡 d) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) p) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro v w hvw; simp only [mvfderiv_sphereFlow] at hvw
  exact injective_mvfderiv_subtypeVal_sphere p (injective_sphereEmbed (d + 1)
    (smul_right_injective (EuclideanSpace ℝ (Fin (d + 1 + 1)))
      (Real.sqrt_pos.mpr (sub_pos.mpr hτ)).ne' hvw))

private theorem sphereFlow_frame {d : ℕ}
    (c R0 gamma1 gamma2 τ : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let n₁ := sphereEmbed (d + 1) p.1
    let n₂ : EuclideanSpace ℝ (Fin (d + 1 + 1)) :=
      EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)
    n₁ ∈ (LinearMap.range
      (mvfderiv (𝓡 d) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) p).toLinearMap)ᗮ ∧
    n₂ ∈ (LinearMap.range
      (mvfderiv (𝓡 d) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) p).toLinearMap)ᗮ ∧
    ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫ = 0 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨?_, ?_, ?_, norm_single_last (d + 1), inner_sphereEmbed_last (d + 1) p.1⟩
  · rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    change ⟪mvfderiv (𝓡 d) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) p v,
      sphereEmbed (d + 1) p.1⟫ = 0
    rw [mvfderiv_sphereFlow, real_inner_smul_left, inner_sphereEmbed, real_inner_comm,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero]
  · rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    change ⟪mvfderiv (𝓡 d) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) p v,
      EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)⟫ = 0
    rw [mvfderiv_sphereFlow, real_inner_smul_left, inner_sphereEmbed_last, mul_zero]
  · rw [norm_sphereEmbed, mem_sphere_zero_iff_norm.mp p.2]

private theorem starProjection_orthogonal_range_mfderiv_eq {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : M → F) (x : M) (w : F) :
    NormedSpace.fromTangentSpace (f x)
      ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f x).toLinearMap)ᗮ.starProjection
        (w : TangentSpace 𝓘(ℝ, F) (f x))) =
      (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection w := by
  let KT := LinearMap.range (mfderiv I 𝓘(ℝ, F) f x).toLinearMap
  let KF := LinearMap.range (mvfderiv I f x).toLinearMap
  let eT : F ≃L[ℝ] TangentSpace 𝓘(ℝ, F) (f x) := (NormedSpace.fromTangentSpace (f x)).symm
  have hdecomp : eT (KF.starProjection w) + eT (KFᗮ.starProjection w) = eT w := by
    rw [← map_add, Submodule.starProjection_add_starProjection_orthogonal]
  have htan : eT (KF.starProjection w) ∈ KT := by
    obtain ⟨u, hu⟩ := Submodule.starProjection_apply_mem KF w; exact ⟨u, hu ▸ rfl⟩
  have hnor : eT (KFᗮ.starProjection w) ∈ KTᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u)
      (Submodule.starProjection_apply_mem KFᗮ w)
  exact congrArg (NormedSpace.fromTangentSpace (f x)) (show KTᗮ.starProjection (eT w) =
    eT (KFᗮ.starProjection w) by
    rw [← hdecomp, map_add, Submodule.starProjection_orthogonal_apply_eq_zero htan, zero_add,
      Submodule.starProjection_eq_self_iff.mpr hnor])

private theorem starProjection_orthogonal_eq_of_orthonormal_pair {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Submodule ℝ F} (hK : Module.finrank ℝ K = 2) {n₁ n₂ : F}
    (hn₁K : n₁ ∈ K) (hn₂K : n₂ ∈ K) (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (h₁₂ : ⟪n₁, n₂⟫ = 0)
    (w : F) : K.starProjection w = ⟪n₁, w⟫ • n₁ + ⟪n₂, w⟫ • n₂ := by
  let p := ⟪n₁, w⟫ • n₁ + ⟪n₂, w⟫ • n₂
  have hp : p ∈ K := K.add_mem (K.smul_mem _ hn₁K) (K.smul_mem _ hn₂K)
  have hw : w - p ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp
      (mem_span_pair_of_finrank_eq_two hK hn₁K hn₂K hn₁ hn₂ h₁₂ hu)
    have hn1_sq : ⟪n₁, n₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
    have hn2_sq : ⟪n₂, n₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
    have h21 : ⟪n₂, n₁⟫ = 0 := by rw [real_inner_comm, h₁₂]
    simp only [p, inner_add_left, real_inner_smul_left, inner_sub_right, inner_add_right,
      real_inner_smul_right, hn1_sq, hn2_sq, h₁₂, h21]; ring
  have h0 : K.starProjection (w - p) = 0 := by
    have hval := Submodule.starProjection_orthogonal_val (K := K) (w - p)
    rw [Submodule.starProjection_eq_self_iff.mpr hw] at hval; exact sub_eq_self.mp hval.symm
  conv_lhs => rw [(sub_add_cancel w p).symm]
  rw [map_add, h0, zero_add, Submodule.starProjection_eq_self_iff.mpr hp]

private theorem deriv_subtypeVal_maximalGeodesic {d : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1)]
    [RiemannianBundle (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      TangentSpace (𝓡 d) y)]
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) y)]
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (v : TangentSpace (𝓡 d) p) :
    deriv (Subtype.val ∘ maximalGeodesic (𝓡 d) _ p v) 0 = mvfderiv (𝓡 d) Subtype.val p v := by
  let γ := maximalGeodesic (𝓡 d) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) p v
  have hs_nhds : geodesicInterval (𝓡 d) _ p v ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_geo := isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓡 d) p v
  have hvel : (curveVelocity (𝓡 d) γ 0 : EuclideanSpace ℝ (Fin d)) = v := by
    have hinit := congrArg TotalSpace.snd hγ_geo.initial_eq
    rw [curveVelocityWithin_of_mem_nhds hs_nhds] at hinit; exact hinit
  have hmc := mfderiv_comp_apply (0 : ℝ)
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (d + 1))) (m := 1) (n := d)
      (γ 0)).mdifferentiableAt one_ne_zero)
    ((hγ_geo.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs_nhds).mdifferentiableAt (by norm_num))
    (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hmc
  have hv1 : curveVelocity (𝓡 d) γ 0 = mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ 0 (1 : ℝ) := curveVelocity_apply
  have hmc' := congrArg (NormedSpace.fromTangentSpace ((Subtype.val ∘ γ) 0)) hmc
  rw [← hv1] at hmc'
  have hcast : ∀ (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (hz : z = p)
      (w : TangentSpace (𝓡 d) z) (hw : (w : EuclideanSpace ℝ (Fin d)) = v),
      mvfderiv (𝓡 d) Subtype.val z w = mvfderiv (𝓡 d) Subtype.val p v := by
    rintro z rfl w hw; obtain rfl : w = v := hw; rfl
  exact (show deriv (Subtype.val ∘ γ) 0 =
    mvfderiv (𝓡 d) Subtype.val (γ 0) (curveVelocity (𝓡 d) γ 0) from hmc').trans
    (hcast (γ 0) (maximalGeodesic_zero p v) (curveVelocity (𝓡 d) γ 0) hvel)

private theorem inner_deriv_deriv_sphere_curve {d : ℕ}
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) 2 γ 0) :
    ⟪(γ 0).1, deriv (deriv (Subtype.val ∘ γ)) 0⟫ = -‖deriv (Subtype.val ∘ γ) 0‖ ^ 2 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let q : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := Subtype.val ∘ γ
  have hq : ContDiffAt ℝ 2 q 0 := contMDiffAt_iff_contDiffAt.mp
    (((contMDiff_coe_sphere (m := (2 : WithTop ℕ∞)) (n := d)).contMDiffAt).comp 0 hγ)
  have hq_unit : ∀ s, ⟪q s, q s⟫ = 1 := fun s ↦ by
    dsimp only [q, Function.comp_apply]
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (γ s).2, one_pow]
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ⟪q s, deriv q s⟫ = 0 :=
    (hq.eventually (by simp)).mono fun s (hs : ContDiffAt ℝ 2 q s) ↦ by
      have hd := ((hs.differentiableAt (by norm_num)).hasDerivAt.inner ℝ
        (hs.differentiableAt (by norm_num)).hasDerivAt).unique
        ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hq_unit))
      have hcomm := real_inner_comm (q s) (deriv q s); linarith
  have hdq0 : DifferentiableAt ℝ (deriv q) 0 :=
    ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd2 := ((hq.differentiableAt (by norm_num)).hasDerivAt.inner ℝ
    hdq0.hasDerivAt).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq h1)
  rw [real_inner_self_eq_norm_sq] at hd2
  change ⟪q 0, deriv (deriv q) 0⟫ = -‖deriv q 0‖ ^ 2; linarith

private theorem sphereFlow_meanCurvature {d : ℕ} (c R0 gamma1 gamma2 τ : ℝ)
    (hτ : c * gamma1 * τ < R0 ^ 2)
    (hX_sm : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1 + 1))) ∞
      (sphereFlow (d + 1) c R0 gamma1 gamma2 τ))
    (hinj : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Function.Injective (mvfderiv (𝓡 d) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) y))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    let _ : RiemannianBundle
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) y) :=
      ⟨(TauCeti.inducedRiemannianMetric (n := ∞) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ)
        hX_sm hinj).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) y) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞)
        (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) hX_sm hinj)
    NormedSpace.fromTangentSpace (sphereFlow (d + 1) c R0 gamma1 gamma2 τ p)
        (immersionMeanCurvature (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1 + 1)))
          (sphereFlow (d + 1) c R0 gamma1 gamma2 τ) p) =
      -((d : ℝ) / Real.sqrt (R0 ^ 2 - c * gamma1 * τ)) • sphereEmbed (d + 1) p.1 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let gτ := TauCeti.inducedRiemannianMetric (n := ∞) (sphereFlow (d + 1) c R0 gamma1 gamma2 τ)
    hX_sm hinj
  let _ : RiemannianBundle
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) y) :=
    ⟨gτ.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) y) :=
    Bundle.instIsContMDiffRiemannianBundle gτ
  let R := Real.sqrt (R0 ^ 2 - c * gamma1 * τ)
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hτ)).ne'
  let Xτ := sphereFlow (d + 1) c R0 gamma1 gamma2 τ
  let n₁ := sphereEmbed (d + 1) p.1
  let n₂ : EuclideanSpace ℝ (Fin (d + 1 + 1)) :=
    EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)
  have hK : Module.finrank ℝ (LinearMap.range (mvfderiv (𝓡 d) Xτ p).toLinearMap)ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (mvfderiv (𝓡 d) Xτ p).toLinearMap)
    have hran := LinearMap.finrank_range_of_inj (hinj p)
    have hamb : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1 + 1))) = d + 2 :=
      finrank_euclideanSpace_fin
    have htan : Module.finrank ℝ (TangentSpace (𝓡 d) p) = d := finrank_euclideanSpace_fin
    rw [hran, hamb, htan] at hsum; omega
  obtain ⟨hn₁K, hn₂K, hn₁, hn₂, h12⟩ := sphereFlow_frame c R0 gamma1 gamma2 τ p
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 d) p)
  have hterm : ∀ i, NormedSpace.fromTangentSpace (Xτ p)
      (immersionSecondFundamentalFormDiag (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1 + 1))) Xτ p
        (b i)) = -(1 / R) • n₁ := fun i ↦ by
    let v := b i
    let γ := maximalGeodesic (𝓡 d) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) p v
    let q : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := Subtype.val ∘ γ
    have hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) 2 γ 0 :=
      (isGeodesicCurveOnFrom_maximalGeodesic (I :=
        𝓡 d) p v).isGeodesicCurveOn.contMDiffOn.contMDiffAt
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)
    have hq_sm : ContDiffAt ℝ 2 q 0 := contMDiffAt_iff_contDiffAt.mp
      (((contMDiff_coe_sphere (m := (2 : WithTop ℕ∞)) (n := d)).contMDiffAt).comp 0 hγ_sm)
    let A : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1 + 1)) :=
      R • sphereEmbed (d + 1)
    have hderiv_ev : deriv (Xτ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ A (deriv q s) :=
      (hq_sm.eventually (by simp)).mono fun s (hs : ContDiffAt ℝ 2 q s) ↦
        ((A.hasFDerivAt.comp_hasDerivAt s
          (hs.differentiableAt (by norm_num)).hasDerivAt).add_const _).deriv
    have hdq_diff : DifferentiableAt ℝ (deriv q) 0 :=
      ((hq_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const (1 : ℝ))
    have hd2 : deriv (deriv (Xτ ∘ γ)) 0 = A (deriv (deriv q) 0) := by
      rw [hderiv_ev.deriv_eq]; exact (A.hasFDerivAt.comp_hasDerivAt 0 hdq_diff.hasDerivAt).deriv
    have hnorm_q : ‖deriv q 0‖ ^ 2 = 1 / R ^ 2 := by
      have hnorm_v : inner ℝ v v = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
      have hi : inner ℝ (mvfderiv (𝓡 d) Xτ p v) (mvfderiv (𝓡 d) Xτ p v) = 1 :=
        (TauCeti.inducedRiemannianMetric_inner (n := ∞) Xτ hX_sm hinj p v v).symm.trans hnorm_v
      rw [mvfderiv_sphereFlow, ← deriv_subtypeVal_maximalGeodesic p v, real_inner_smul_left,
        real_inner_smul_right, inner_sphereEmbed, real_inner_self_eq_norm_sq] at hi
      field_simp; linarith
    have hinn1 : ⟪n₁, A (deriv (deriv q) 0)⟫ = -(1 / R) := by
      have hdd := inner_deriv_deriv_sphere_curve hγ_sm
      change ⟪(γ 0).1, deriv (deriv q) 0⟫ = -‖deriv q 0‖ ^ 2 at hdd
      rw [show γ 0 = p from maximalGeodesic_zero p v, hnorm_q] at hdd
      simp only [n₁, A, smul_apply, real_inner_smul_right, inner_sphereEmbed, hdd]; field_simp
    have hinn2 : ⟪n₂, A (deriv (deriv q) 0)⟫ = 0 := by
      simp only [n₂, A, smul_apply, real_inner_smul_right]
      rw [real_inner_comm, inner_sphereEmbed_last, mul_zero]
    refine ((congrArg (NormedSpace.fromTangentSpace (Xτ p))
      (immersionSecondFundamentalFormDiag_euclidean (𝓡 d) (hX_sm.of_le (by simp)) p v)).trans
      ((starProjection_orthogonal_range_mfderiv_eq Xτ p _).trans
        (congrArg ((LinearMap.range (mvfderiv (𝓡 d) Xτ p).toLinearMap)ᗮ.starProjection)
          hd2))).trans ?_
    rw [starProjection_orthogonal_eq_of_orthonormal_pair hK hn₁K hn₂K hn₁ hn₂ h12,
      hinn1, hinn2, zero_smul, add_zero]
  change NormedSpace.fromTangentSpace (Xτ p)
    (immersionMeanCurvature (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1 + 1))) Xτ p) = _
  rw [immersionMeanCurvature_def, map_sum, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 d) p) = d := finrank_euclideanSpace_fin
  rw [hdim, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; ring

private theorem isSuperfilamentFlowOn_sphereFlow {d : ℕ} (c : ℝ) (hc : c = 2 * (d : ℝ))
    (R0 gamma1 gamma2 : ℝ) (hγ₁ : gamma1 ≠ 0) :
    IsSuperfilamentFlowOn (I := 𝓡 d)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      (sphereFlow (d + 1) c R0 gamma1 gamma2) {τ | c * gamma1 * τ < R0 ^ 2} gamma1 gamma2
      (fun _ p ↦ sphereEmbed (d + 1) p.1)
      (fun _ _ ↦ EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) := by
  let U : Set ℝ := {τ | c * gamma1 * τ < R0 ^ 2}
  let X := sphereFlow (d + 1) c R0 gamma1 gamma2
  have hX := contMDiffOn_sphereFlow (d := d) c R0 gamma1 gamma2
  have hinj : ∀ τ ∈ U, ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      Function.Injective (mvfderiv (𝓡 d) (X τ) p) :=
    fun τ hτ p ↦ injective_mvfderiv_sphereFlow c R0 gamma1 gamma2 τ hτ p
  refine ⟨hX, hinj, fun τ _ p ↦ sphereFlow_frame c R0 gamma1 gamma2 τ p, fun τ hτ p ↦ ?_⟩
  let gτ := TauCeti.inducedRiemannianMetric (n := ∞) (X τ)
    (contMDiff_slice_of_contMDiffOn_uncurry hX hτ) (hinj τ hτ)
  let _ : RiemannianBundle
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) y) :=
    ⟨gτ.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) y) :=
    Bundle.instIsContMDiffRiemannianBundle gτ
  have hH := sphereFlow_meanCurvature c R0 gamma1 gamma2 τ hτ
    (contMDiff_slice_of_contMDiffOn_uncurry hX hτ) (hinj τ hτ) p
  dsimp only at hH ⊢
  have hd := hasDerivAt_normalRadialDrift (n₁ := sphereEmbed (d + 1) p.1)
    (n₂ := EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ)) (gamma2 := gamma2)
    (by rw [norm_sphereEmbed, mem_sphere_zero_iff_norm.mp p.2])
    (inner_sphereEmbed_last (d + 1) p.1) hc hγ₁ hτ
  rw [hH, variationVelocity_def]; exact hd.deriv

private theorem circleFlow3D_eq_sphereFlow (R0 gamma1 gamma2 τ : ℝ) :
    circleFlow3D R0 gamma1 gamma2 τ = sphereFlow 2 2 R0 gamma1 gamma2 τ := by
  funext p; ext i; fin_cases i <;> simp [circleFlow3D, sphereFlow, sphereEmbed]

/-- **`circleFlow3D` is a compact closed 1D superfilament flow (`N = 3`, `M = S¹`)**:
for any `R₀` and `γ₁ ≠ 0`, `circleFlow3D R₀ γ₁ γ₂` satisfies `IsSuperfilamentFlowOn` on the open
time interval `{τ | 2 γ₁ τ < R₀²}` with normal frame `(circleNormal1, circleNormal2)`. -/
theorem isSuperfilamentFlowOn_circleFlow3D (R0 gamma1 gamma2 : ℝ) (hγ₁ : gamma1 ≠ 0) :
    IsSuperfilamentFlowOn (I := 𝓡 1)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (circleFlow3D R0 gamma1 gamma2) {τ | 2 * gamma1 * τ < R0 ^ 2} gamma1 gamma2
      (fun _ ↦ circleNormal1) (fun _ _ ↦ circleNormal2) := by
  have hX : circleFlow3D R0 gamma1 gamma2 = sphereFlow 2 2 R0 gamma1 gamma2 :=
    funext fun τ ↦ circleFlow3D_eq_sphereFlow R0 gamma1 gamma2 τ
  have hN1 : (fun _ : ℝ ↦ circleNormal1) =
      fun (_ : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦ sphereEmbed 2 p.1 := by
    funext _ p; ext i; fin_cases i <;> simp [circleNormal1, sphereEmbed]
  have hN2 : (fun (_ : ℝ) (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦ circleNormal2) =
      fun (_ : ℝ) (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦
        EuclideanSpace.single (Fin.last 2) (1 : ℝ) := by
    funext _ _; ext i; fin_cases i <;> simp [circleNormal2]
  rw [hX, hN1, hN2]
  exact isSuperfilamentFlowOn_sphereFlow (d := 1) 2 (by norm_num) R0 gamma1 gamma2 hγ₁

/-- **`evolvingSphere4D` is a compact closed 2D superfilament flow (`N = 4`, `M = S²`)**:
for any `R₀` and `γ₁ ≠ 0`, `fun τ p ↦ evolvingSphere4D R₀ γ₁ γ₂ τ p.1` satisfies
`IsSuperfilamentFlowOn` on `{τ | 4 γ₁ τ < R₀²}` with normal frame
`(sphereNormal1 p.1, sphereNormal2)`. -/
theorem isSuperfilamentFlowOn_evolvingSphere4D (R0 gamma1 gamma2 : ℝ) (hγ₁ : gamma1 ≠ 0) :
    IsSuperfilamentFlowOn (I := 𝓡 2)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (fun τ p ↦ evolvingSphere4D R0 gamma1 gamma2 τ p.1)
      {τ | 4 * gamma1 * τ < R0 ^ 2} gamma1 gamma2
      (fun _ p ↦ sphereNormal1 p.1) (fun _ _ ↦ sphereNormal2) := by
  have hX : (fun τ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      evolvingSphere4D R0 gamma1 gamma2 τ p.1) = sphereFlow 3 4 R0 gamma1 gamma2 := by
    funext τ p; ext i; fin_cases i <;> simp [evolvingSphere4D, sphereFlow, sphereEmbed,
      Fin.sum_univ_three]
  have hN1 : (fun (_ : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      sphereNormal1 p.1) = fun _ p ↦ sphereEmbed 3 p.1 := by
    funext _ p; ext i; fin_cases i <;> simp [sphereNormal1, sphereEmbed, Fin.sum_univ_three]
  have hN2 : (fun (_ : ℝ) (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ sphereNormal2) =
      fun (_ : ℝ) (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
        EuclideanSpace.single (Fin.last 3) (1 : ℝ) := by
    funext _ _; ext i; fin_cases i <;> simp [sphereNormal2]
  rw [hX, hN1, hN2]
  exact isSuperfilamentFlowOn_sphereFlow (d := 2) 4 (by norm_num) R0 gamma1 gamma2 hγ₁

private theorem circleFlow3D_unit_tangent (R0 gamma1 gamma2 t : ℝ)
    (ht : 2 * gamma1 * t < R0 ^ 2) :
    ∃ v : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, TangentSpace (𝓡 1) p,
      ∀ p, ‖mvfderiv (𝓡 1) (circleFlow3D R0 gamma1 gamma2 t) p (v p)‖ = 1 := by
  let R := Real.sqrt (R0 ^ 2 - 2 * gamma1 * t)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  let uTan : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (ℝ ∙ (p : EuclideanSpace ℝ (Fin 2)))ᗮ := fun p ↦
    ⟨(1 / R) • !₂[-p.1 1, p.1 0], by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring⟩
  refine ⟨fun p ↦ (TauCeti.sphereTangentEquiv p).symm (uTan p), fun p ↦ ?_⟩
  have hm : mvfderiv (𝓡 1) Subtype.val p ((TauCeti.sphereTangentEquiv p).symm (uTan p)) =
      (uTan p : EuclideanSpace ℝ (Fin 2)) := by
    rw [TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv]
    exact congrArg Subtype.val ((TauCeti.sphereTangentEquiv p).apply_symm_apply (uTan p))
  rw [circleFlow3D_eq_sphereFlow R0 gamma1 gamma2 t, mvfderiv_sphereFlow, hm]
  have hp_sq : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
    have h1 : ‖p.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1; linarith
  have hvec : ‖(!₂[-p.1 1, p.1 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(!₂[-p.1 1, p.1 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; linarith
    nlinarith [norm_nonneg (!₂[-p.1 1, p.1 0] : EuclideanSpace ℝ (Fin 2))]
  have hnorm_u : ‖(uTan p : EuclideanSpace ℝ (Fin 2))‖ = 1 / R := by
    simp only [uTan, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hR_pos), hvec,
      mul_one]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_sphereEmbed, hnorm_u]
  dsimp only [R]; field_simp

private def sphere2_basePoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[1, 0], mem_sphere_zero_iff_norm.mpr <| by
    have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))]⟩

/-- **3D shrinking circle length dissipation corollary (`N = 3`, `γ₁ > 0`)**:
applying `hasDerivAt_filamentLength_dim3` and `strict_decreasing_superfilamentArea_of_pos_tension`
to `circleFlow3D` gives the Biktashev–Holden–Zhang arc-length derivative and strictly negative
length rate `L'(t) < 0` when `0 < γ₁` and `2 γ₁ t < R₀²`. -/
theorem circleFlow3D_length_dissipation (R0 gamma1 gamma2 t : ℝ)
    (hγ₁ : 0 < gamma1) (ht : 2 * gamma1 * t < R0 ^ 2) :
    let U : Set ℝ := {τ | 2 * gamma1 * τ < R0 ^ 2}
    let X := circleFlow3D R0 gamma1 gamma2
    let hflow := isSuperfilamentFlowOn_circleFlow3D R0 gamma1 gamma2 hγ₁.ne'
    let _ : RiemannianBundle
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) y) :=
      ⟨(TauCeti.inducedRiemannianMetric (n := ∞) (X t)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
        (hflow.immersion t ht)).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) y) :=
      Bundle.instIsContMDiffRiemannianBundle
        (TauCeti.inducedRiemannianMetric (n := ∞) (X t)
          (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht))
    let _ := Classical.propDecidable
    (∃ v : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, TangentSpace (𝓡 1) p,
      (∀ p, ‖mvfderiv (𝓡 1) (X t) p (v p)‖ = 1) ∧
      HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume (𝓡 1) _ (X τ)
        (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ) (hflow.immersion τ hτ) else 0)
        (-gamma1 * ∫ p, ‖deriv (deriv (X t ∘ maximalGeodesic (𝓡 1) _ p (v p))) 0‖ ^ 2
          ∂inducedVolume (𝓡 1) _ (X t)
            (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht)
            (hflow.immersion t ht)) t) ∧
    deriv (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume (𝓡 1) _ (X τ)
      (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth hτ)
      (hflow.immersion τ hτ) else 0) t < 0 := by
  intro U X hflow instRB instCRB _
  have hU : IsOpen U := isOpen_lt (continuous_const.mul continuous_id) continuous_const
  obtain ⟨v, hv⟩ := circleFlow3D_unit_tangent R0 gamma1 gamma2 t ht
  refine ⟨⟨v, hv, hasDerivAt_filamentLength_dim3 (by simp) hU hflow ht v hv⟩, ?_⟩
  have hH_ne : ∀ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 3)),
      f = sphereFlow 2 2 R0 gamma1 gamma2 t →
      ∀ (hf_sm : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f)
        (hf_inj : ∀ y, Function.Injective (mvfderiv (𝓡 1) f y)),
      let _ : RiemannianBundle
          (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) y) :=
        ⟨(TauCeti.inducedRiemannianMetric (n := ∞) f hf_sm hf_inj).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
          (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) y) :=
        Bundle.instIsContMDiffRiemannianBundle
          (TauCeti.inducedRiemannianMetric (n := ∞) f hf_sm hf_inj)
      immersionMeanCurvature (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f sphere2_basePoint ≠ 0 := by
    rintro f rfl hf_sm hf_inj _ _ h0
    have hH := sphereFlow_meanCurvature (d := 1) 2 R0 gamma1 gamma2 t ht hf_sm hf_inj
      sphere2_basePoint
    dsimp only at hH
    have h0' : immersionMeanCurvature (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1 + 1)))
        (sphereFlow (1 + 1) 2 R0 gamma1 gamma2 t) sphere2_basePoint = 0 := h0
    rw [h0', map_zero] at hH
    have hnorm0 := congrArg norm hH.symm
    have hn : ‖sphereEmbed 2 sphere2_basePoint.1‖ = 1 := by
      rw [norm_sphereEmbed, mem_sphere_zero_iff_norm.mp sphere2_basePoint.2]
    simp only [Nat.cast_one, norm_smul, Real.norm_eq_abs, abs_neg, hn, mul_one, norm_zero,
      one_div, inv_eq_zero, abs_eq_zero] at hnorm0
    exact (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne' hnorm0
  exact strict_decreasing_superfilamentArea_of_pos_tension hU hflow hγ₁ ht
    ⟨sphere2_basePoint, hH_ne (X t) (circleFlow3D_eq_sphereFlow R0 gamma1 gamma2 t)
      (contMDiff_slice_of_contMDiffOn_uncurry hflow.smooth ht) (hflow.immersion t ht)⟩

end ConcreteSuperfilamentFlows

end Papers.arxiv_2304_14861

end
