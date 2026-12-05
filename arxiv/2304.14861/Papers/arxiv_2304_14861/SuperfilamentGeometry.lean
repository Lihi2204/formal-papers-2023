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

public import PaperLib.Geometry.Riemannian.SubmanifoldVariation.Weingarten
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Superfilament Submanifold Geometry, Parallel Normal Gauge, and Tubular Divergence

Formalization of the codimension-two differential geometry in Cloet et al., *Scroll Waves and
Filaments in excitable Media of higher spatial Dimension*, `arXiv:2304.14861` (`aps_paper.tex`,
lines 303–330), under standard Lean axioms and built directly on
`PaperLib.Geometry.Riemannian.SubmanifoldVariation.Weingarten`, `TauCeti.shapeOperator`, and
`TauCeti.meanCurvatureVector`:

1. **Codimension-two superfilament immersions and normal frames**:
   `IsSuperfilamentImmersionOn`, `normalSpace_finrank_eq_two`, and `IsSuperfilamentNormalFrameOn`
   for `(N - 2)`-dimensional submanifolds `X : EuclideanSpace ℝ (Fin (N - 2)) →
   EuclideanSpace ℝ (Fin N)`.
2. **Weingarten formula (Eq. 3)**: `superfilament_weingarten`, `superfilament_weingarten_frame`,
   and coordinate-direction specialization `superfilament_weingarten_coord`.
3. **Parallel normal gauge, 3D Bishop global frame, and higher-dimensional Ricci obstruction**:
   `superfilament_pointwise_parallel_gauge`, the explicit `intervalIntegral` Bishop angle
   `bishopAngle` and global 3D parallel frame `exists_bishop_parallel_frame_dim3` (`N = 3`), the
   Ricci obstruction `ricci_obstruction_parallel_gauge`, and an explicit `ℝ² → ℝ⁴` surface
   `saddleSurface4D` with `[S_{N₁}, S_{N₂}] ≠ 0` at `0` admitting no local `C²` parallel frame.
4. **Tubular normal coordinates (Eq. 4) and ambient divergence identity (Eq. 5)**:
   `superfilamentTubularMap`, `superfilamentTubularChart`, `superfilamentNormalExt`, normal fiber
   constancy `fderiv_superfilamentNormalExt_apply_normal`, all equalities of Eq. (5)
   (`div_superfilamentNormalExt_eq_neg_inner_meanCurvature`,
   `div_superfilamentNormalExt_eq_neg_trace_shapeOperator`,
   `div_superfilamentNormalExt_eq_sum_tangent_inner`), and
   `meanCurvatureVector_eq_neg_sum_div_normalExt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14861

open Filter Function Module PaperLib.SubmanifoldVariation TauCeti
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Codimension-2 superfilament immersions and orthonormal normal frames -/

section ImmersionAndFrame

/-- A map `X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)` is a
**superfilament immersion** on `U` if `2 ≤ N`, `U` is open, `X` is `C²` on `U`, and `DX(σ)` is
injective at every `σ ∈ U`. -/
def IsSuperfilamentImmersionOn {N : ℕ}
    (X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (U : Set (EuclideanSpace ℝ (Fin (N - 2)))) : Prop :=
  2 ≤ N ∧ IsOpen U ∧ ContDiffOn ℝ 2 X U ∧ ∀ σ ∈ U, Injective (fderiv ℝ X σ)

/-- Unfolding equivalence for `IsSuperfilamentImmersionOn`. -/
theorem isSuperfilamentImmersionOn_iff {N : ℕ}
    (X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (U : Set (EuclideanSpace ℝ (Fin (N - 2)))) :
    IsSuperfilamentImmersionOn X U ↔
      2 ≤ N ∧ IsOpen U ∧ ContDiffOn ℝ 2 X U ∧ ∀ σ ∈ U, Injective (fderiv ℝ X σ) :=
  Iff.rfl

theorem IsSuperfilamentImmersionOn.two_le {N : ℕ}
    {X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U) :
    2 ≤ N :=
  hX.1

theorem IsSuperfilamentImmersionOn.isOpen {N : ℕ}
    {X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U) :
    IsOpen U :=
  hX.2.1

theorem IsSuperfilamentImmersionOn.contDiffOn {N : ℕ}
    {X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U) :
    ContDiffOn ℝ 2 X U :=
  hX.2.2.1

theorem IsSuperfilamentImmersionOn.injective_fderiv {N : ℕ}
    {X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    {σ : EuclideanSpace ℝ (Fin (N - 2))} (hσ : σ ∈ U) :
    Injective (fderiv ℝ X σ) :=
  hX.2.2.2 σ hσ

theorem IsSuperfilamentImmersionOn.contDiffAt {N : ℕ}
    {X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    {σ : EuclideanSpace ℝ (Fin (N - 2))} (hσ : σ ∈ U) :
    ContDiffAt ℝ 2 X σ :=
  hX.contDiffOn.contDiffAt (hX.isOpen.mem_nhds hσ)

theorem IsSuperfilamentImmersionOn.differentiableAt {N : ℕ}
    {X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    {σ : EuclideanSpace ℝ (Fin (N - 2))} (hσ : σ ∈ U) :
    DifferentiableAt ℝ X σ :=
  (hX.contDiffAt hσ).differentiableAt (by norm_num)

/-- At an immersion point with `2 ≤ N`, the normal space `(DX(σ)).rangeᗮ` has dimension `2`. -/
theorem normalSpace_finrank_eq_two {N : ℕ} (hN : 2 ≤ N)
    {X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {σ : EuclideanSpace ℝ (Fin (N - 2))} (hinj : Injective (fderiv ℝ X σ)) :
    Module.finrank ℝ (fderiv ℝ X σ).rangeᗮ = 2 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (fderiv ℝ X σ).range
  have htan : Module.finrank ℝ (fderiv ℝ X σ).range = N - 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hamb : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  rw [htan, hamb] at hsum
  omega

theorem IsSuperfilamentImmersionOn.normalSpace_finrank_eq_two {N : ℕ}
    {X : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    {σ : EuclideanSpace ℝ (Fin (N - 2))} (hσ : σ ∈ U) :
    Module.finrank ℝ (fderiv ℝ X σ).rangeᗮ = 2 :=
  _root_.Papers.arxiv_2304_14861.normalSpace_finrank_eq_two hX.two_le (hX.injective_fderiv hσ)

/-- A pair `(N₁, N₂)` is a **superfilament normal frame** along `X` on `U` if it is a `C¹`
orthonormal normal pair on `U` in the sense of `SubmanifoldVariation.IsOrthonormalNormalPairOn`.
-/
def IsSuperfilamentNormalFrameOn {N : ℕ}
    (X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (U : Set (EuclideanSpace ℝ (Fin (N - 2)))) : Prop :=
  IsOrthonormalNormalPairOn X N₁ N₂ U ∧ ContDiffOn ℝ 1 N₁ U ∧ ContDiffOn ℝ 1 N₂ U

/-- Unfolding equivalence for `IsSuperfilamentNormalFrameOn`. -/
theorem isSuperfilamentNormalFrameOn_iff {N : ℕ}
    (X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (U : Set (EuclideanSpace ℝ (Fin (N - 2)))) :
    IsSuperfilamentNormalFrameOn X N₁ N₂ U ↔
      IsOrthonormalNormalPairOn X N₁ N₂ U ∧ ContDiffOn ℝ 1 N₁ U ∧ ContDiffOn ℝ 1 N₂ U :=
  Iff.rfl

theorem IsSuperfilamentNormalFrameOn.isOrthonormalNormalPairOn {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) :
    IsOrthonormalNormalPairOn X N₁ N₂ U :=
  hN.1

theorem IsSuperfilamentNormalFrameOn.contDiffOn_left {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) :
    ContDiffOn ℝ 1 N₁ U :=
  hN.2.1

theorem IsSuperfilamentNormalFrameOn.contDiffOn_right {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) :
    ContDiffOn ℝ 1 N₂ U :=
  hN.2.2

theorem IsSuperfilamentNormalFrameOn.isNormalFieldOn_frame {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (c : Fin 2) :
    IsNormalFieldOn X (![N₁, N₂] c) U := by
  fin_cases c
  · exact hN.isOrthonormalNormalPairOn.isNormalFieldOn_left
  · exact hN.isOrthonormalNormalPairOn.isNormalFieldOn_right

theorem IsSuperfilamentNormalFrameOn.mem_orthogonal_at {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    {σ : EuclideanSpace ℝ (Fin (N - 2))} (hσ : σ ∈ U) (c : Fin 2) :
    ![N₁, N₂] c σ ∈ (fderiv ℝ X σ).rangeᗮ :=
  (isNormalFieldOn_iff X (![N₁, N₂] c) U).mp (hN.isNormalFieldOn_frame c) σ hσ

theorem IsSuperfilamentNormalFrameOn.contDiffAt_frame {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hU : IsOpen U)
    (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hσ : σ ∈ U) (c : Fin 2) :
    ContDiffAt ℝ 1 (![N₁, N₂] c) σ := by
  fin_cases c
  · exact hN.contDiffOn_left.contDiffAt (hU.mem_nhds hσ)
  · exact hN.contDiffOn_right.contDiffAt (hU.mem_nhds hσ)

theorem IsSuperfilamentNormalFrameOn.differentiableAt_frame {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hU : IsOpen U)
    (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hσ : σ ∈ U) (c : Fin 2) :
    DifferentiableAt ℝ (![N₁, N₂] c) σ :=
  (hN.contDiffAt_frame hU hσ c).differentiableAt one_ne_zero

theorem IsSuperfilamentNormalFrameOn.orthonormal_at {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    {σ : EuclideanSpace ℝ (Fin (N - 2))} (hσ : σ ∈ U) :
    Orthonormal ℝ (fun c : Fin 2 ↦ ![N₁, N₂] c σ) := by
  obtain ⟨_, _, hn₁, hn₂, h12⟩ :=
    (isOrthonormalNormalPairOn_iff X N₁ N₂ U).mp hN.isOrthonormalNormalPairOn σ hσ
  rw [orthonormal_iff_ite]
  intro j k
  fin_cases j <;> fin_cases k <;> simp [hn₁, hn₂, h12, real_inner_comm]

theorem IsSuperfilamentNormalFrameOn.rotNormal {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    {θ : EuclideanSpace ℝ (Fin (N - 2)) → ℝ} (hθ : ContDiffOn ℝ 1 θ U) :
    IsSuperfilamentNormalFrameOn X (rotNormal₁ N₁ N₂ θ) (rotNormal₂ N₁ N₂ θ) U := by
  refine ⟨isOrthonormalNormalPairOn_rotNormal hN.isOrthonormalNormalPairOn θ, ?_, ?_⟩
  · have hfun : rotNormal₁ N₁ N₂ θ = fun x ↦ Real.cos (θ x) • N₁ x + Real.sin (θ x) • N₂ x :=
      funext (rotNormal₁_apply N₁ N₂ θ)
    rw [hfun]
    exact ((Real.contDiff_cos.comp_contDiffOn hθ).smul hN.contDiffOn_left).add
      ((Real.contDiff_sin.comp_contDiffOn hθ).smul hN.contDiffOn_right)
  · have hfun : rotNormal₂ N₁ N₂ θ = fun x ↦ -Real.sin (θ x) • N₁ x + Real.cos (θ x) • N₂ x :=
      funext (rotNormal₂_apply N₁ N₂ θ)
    rw [hfun]
    exact (((Real.contDiff_sin.comp_contDiffOn hθ).neg).smul hN.contDiffOn_left).add
      ((Real.contDiff_cos.comp_contDiffOn hθ).smul hN.contDiffOn_right)

end ImmersionAndFrame

/-! ### 2. Weingarten formula (Eq. 3) -/

section WeingartenEq3

/-- **Weingarten formula (Eq. 3)** for any differentiable normal vector field `Nc` along a
superfilament immersion `X`. -/
theorem superfilament_weingarten {N : ℕ}
    {X Nc : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    {σ : EuclideanSpace ℝ (Fin (N - 2))} (hσ : σ ∈ U)
    (hNc : IsNormalFieldOn X Nc U) (hNcd : DifferentiableAt ℝ Nc σ)
    (v : EuclideanSpace ℝ (Fin (N - 2))) :
    fderiv ℝ Nc σ v =
      -fderiv ℝ X σ (shapeOperator X σ (Nc σ) v) + normalDeriv X Nc σ v :=
  weingarten_eq (hX.injective_fderiv hσ) (hX.contDiffAt hσ)
    (hNc.eventually_mem_orthogonal hX.isOpen hσ) hNcd v

/-- **Weingarten formula (Eq. 3)** applied to each leg `c : Fin 2` of a superfilament normal frame.
-/
theorem superfilament_weingarten_frame {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hσ : σ ∈ U) (c : Fin 2) (v : EuclideanSpace ℝ (Fin (N - 2))) :
    fderiv ℝ (![N₁, N₂] c) σ v =
      -fderiv ℝ X σ (shapeOperator X σ (![N₁, N₂] c σ) v) +
        normalDeriv X (![N₁, N₂] c) σ v :=
  superfilament_weingarten hX hσ (hN.isNormalFieldOn_frame c)
    (hN.differentiableAt_frame hX.isOpen hσ c) v

/-- **Coordinate Weingarten formula (Eq. 3)**: specialization of `superfilament_weingarten_frame`
to the `m`-th coordinate direction `e_m = EuclideanSpace.single m 1`. -/
theorem superfilament_weingarten_coord {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hσ : σ ∈ U) (c : Fin 2) (m : Fin (N - 2)) :
    fderiv ℝ (![N₁, N₂] c) σ (EuclideanSpace.single m (1 : ℝ)) =
      -fderiv ℝ X σ (shapeOperator X σ (![N₁, N₂] c σ) (EuclideanSpace.single m (1 : ℝ))) +
        normalDeriv X (![N₁, N₂] c) σ (EuclideanSpace.single m (1 : ℝ)) :=
  superfilament_weingarten_frame hX hN hσ c (EuclideanSpace.single m (1 : ℝ))

/-- When the normal connection vanishes at `σ`, Eq. (3) reduces to `D_m N_c = -S_{N_c}(e_m)`. -/
theorem superfilament_weingarten_coord_of_normalDeriv_eq_zero {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hσ : σ ∈ U) (c : Fin 2) (m : Fin (N - 2))
    (hpar : normalDeriv X (![N₁, N₂] c) σ (EuclideanSpace.single m (1 : ℝ)) = 0) :
    fderiv ℝ (![N₁, N₂] c) σ (EuclideanSpace.single m (1 : ℝ)) =
      -fderiv ℝ X σ (shapeOperator X σ (![N₁, N₂] c σ) (EuclideanSpace.single m (1 : ℝ))) := by
  rw [superfilament_weingarten_coord hX hN hσ c m, hpar, add_zero]

end WeingartenEq3

/-! ### 3. Pointwise parallel gauge, 3D Bishop frame, and Ricci obstruction -/

section ParallelGaugeAndBishop

/-- **Pointwise parallel normal gauge** (`aps_paper.tex`, line 309): at any single point `σ₀ ∈ U`
of a codimension-2 superfilament immersion, an `SO(2)` rotation makes the normal connection vanish
at `σ₀`. -/
theorem superfilament_pointwise_parallel_gauge {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} (hX : IsSuperfilamentImmersionOn X U)
    (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) {σ₀ : EuclideanSpace ℝ (Fin (N - 2))}
    (hσ₀ : σ₀ ∈ U) :
    ∃ θ : EuclideanSpace ℝ (Fin (N - 2)) → ℝ, ContDiff ℝ ∞ θ ∧
      IsSuperfilamentNormalFrameOn X (rotNormal₁ N₁ N₂ θ) (rotNormal₂ N₁ N₂ θ) U ∧
      (∀ v, normalDeriv X (rotNormal₁ N₁ N₂ θ) σ₀ v = 0) ∧
      (∀ v, normalDeriv X (rotNormal₂ N₁ N₂ θ) σ₀ v = 0) := by
  obtain ⟨θ, hθ_sm, _, hpar₁, hpar₂⟩ := exists_normalDeriv_eq_zero_at hX.isOpen hσ₀
    hN.isOrthonormalNormalPairOn (hX.normalSpace_finrank_eq_two hσ₀)
    (hN.differentiableAt_frame hX.isOpen hσ₀ 0)
    (hN.differentiableAt_frame hX.isOpen hσ₀ 1)
  exact ⟨θ, hθ_sm, hN.rotNormal (hθ_sm.of_le (by norm_num)).contDiffOn, hpar₁, hpar₂⟩

/-- Normal connection torsion integrand `⟪N₁'(t), N₂(t)⟫` along a 3D filament curve
(`N = 3`, `N - 2 = 1`). -/
def bishopIntegrand
    (N₁ N₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ⟪fderiv ℝ N₁ (t • EuclideanSpace.single (0 : Fin 1) 1) (EuclideanSpace.single (0 : Fin 1) 1),
    N₂ (t • EuclideanSpace.single (0 : Fin 1) 1)⟫

/-- Pointwise evaluation of `bishopIntegrand`. -/
theorem bishopIntegrand_apply
    (N₁ N₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    bishopIntegrand N₁ N₂ t =
      ⟪fderiv ℝ N₁ (t • EuclideanSpace.single (0 : Fin 1) 1) (EuclideanSpace.single (0 : Fin 1) 1),
        N₂ (t • EuclideanSpace.single (0 : Fin 1) 1)⟫ :=
  (rfl)

/-- The Bishop gauge rotation angle `θ(σ) = -∫_{s₀}^{σ₀} ⟪N₁'(t), N₂(t)⟫ dt` for a 3D curve. -/
def bishopAngle
    (N₁ N₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
    (s₀ : ℝ) (σ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -∫ t in s₀..(σ 0), bishopIntegrand N₁ N₂ t

/-- Pointwise evaluation of `bishopAngle`. -/
theorem bishopAngle_apply
    (N₁ N₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
    (s₀ : ℝ) (σ : EuclideanSpace ℝ (Fin 1)) :
    bishopAngle N₁ N₂ s₀ σ = -∫ t in s₀..(σ 0), bishopIntegrand N₁ N₂ t :=
  (rfl)

private theorem fin1_eq_smul_single (v : EuclideanSpace ℝ (Fin 1)) :
    v = (v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp

private theorem continuousOn_bishopIntegrand_of_contDiffOn
    {N₁ N₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    (hN₁ : ContDiffOn ℝ 1 N₁ U) (hN₂ : ContDiffOn ℝ 1 N₂ U) :
    ContinuousOn (bishopIntegrand N₁ N₂)
      ((fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ⁻¹' U) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • e₀
  have hγ : Continuous γ := continuous_id.smul continuous_const
  intro t ht
  have hN₁t : ContDiffAt ℝ 1 N₁ (γ t) := hN₁.contDiffAt (hU.mem_nhds ht)
  have hN₂t : ContDiffAt ℝ 1 N₂ (γ t) := hN₂.contDiffAt (hU.mem_nhds ht)
  have hd_cont : ContinuousAt (fun x ↦ fderiv ℝ N₁ x e₀) (γ t) :=
    ((hN₁t.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  have h_inner : ContinuousAt (fun x ↦ ⟪fderiv ℝ N₁ x e₀, N₂ x⟫) (γ t) :=
    hd_cont.inner hN₂t.continuousAt
  exact (h_inner.comp hγ.continuousAt).continuousWithinAt

/-- Fundamental theorem of calculus for the 3D Bishop angle: along `s ↦ s • e₀`,
`θ'(s) = -⟪N₁'(s), N₂(s)⟫` at every point of a convex open domain `U`. -/
theorem hasDerivAt_bishopAngle
    {N₁ N₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    (hN₁ : ContDiffOn ℝ 1 N₁ U) (hN₂ : ContDiffOn ℝ 1 N₂ U)
    {σ₀ σ : EuclideanSpace ℝ (Fin 1)} (hσ₀ : σ₀ ∈ U) (hσ : σ ∈ U) :
    HasDerivAt
      (fun s : ℝ ↦ bishopAngle N₁ N₂ (σ₀ 0) (s • EuclideanSpace.single (0 : Fin 1) 1))
      (-⟪fderiv ℝ N₁ σ (EuclideanSpace.single (0 : Fin 1) 1), N₂ σ⟫) (σ 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  let I : Set ℝ := γ ⁻¹' U
  have hI_open : IsOpen I := hU.preimage γ.continuous
  have hI_conv : Convex ℝ I := hU_conv.linear_preimage γ.toLinearMap
  have hs₀ : σ₀ 0 ∈ I := by
    change ((σ₀ 0) • e₀) ∈ U
    rwa [← fin1_eq_smul_single]
  have hs : σ 0 ∈ I := by
    change ((σ 0) • e₀) ∈ U
    rwa [← fin1_eq_smul_single]
  have huIcc : Set.uIcc (σ₀ 0) (σ 0) ⊆ I := hI_conv.ordConnected.uIcc_subset hs₀ hs
  have hcont : ContinuousOn (bishopIntegrand N₁ N₂) I :=
    continuousOn_bishopIntegrand_of_contDiffOn hU hN₁ hN₂
  have hint : IntervalIntegrable (bishopIntegrand N₁ N₂) MeasureTheory.volume (σ₀ 0) (σ 0) :=
    (hcont.mono huIcc).intervalIntegrable
  have hcont_at : ContinuousAt (bishopIntegrand N₁ N₂) (σ 0) :=
    (hcont (σ 0) hs).continuousAt (hI_open.mem_nhds hs)
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter hI_open (σ 0) hs) hcont_at
  have hneg :
      HasDerivAt (fun s : ℝ ↦ -∫ t in (σ₀ 0)..s, bishopIntegrand N₁ N₂ t)
        (-bishopIntegrand N₁ N₂ (σ 0)) (σ 0) :=
    hderiv.fun_neg
  have heq_fun :
      (fun s : ℝ ↦ bishopAngle N₁ N₂ (σ₀ 0) (s • e₀)) =
        (fun s : ℝ ↦ -∫ t in (σ₀ 0)..s, bishopIntegrand N₁ N₂ t) := by
    funext s
    simp [bishopAngle_apply, e₀]
  have heq_val :
      -bishopIntegrand N₁ N₂ (σ 0) = -⟪fderiv ℝ N₁ σ e₀, N₂ σ⟫ := by
    rw [bishopIntegrand_apply, ← fin1_eq_smul_single σ]
  rw [heq_fun, ← heq_val]
  exact hneg

/-- **3D Bishop global parallel normal frame** (`N = 3`, Bishop 1975; `aps_paper.tex`, line 309):
any `C¹` orthonormal normal frame `(N₁, N₂)` along a `C²` immersed curve in `ℝ³` over a convex
open domain `U` (an open interval) admits a `C¹` `SO(2)` rotation to a globally parallel normal
frame (`∇^⊥ = 0` everywhere on `U`). -/
theorem exists_bishop_parallel_frame_dim3
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (3 - 2)) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin (3 - 2)))}
    (hX : IsSuperfilamentImmersionOn X U) (hU_conv : Convex ℝ U)
    (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U) :
    ∃ θ : EuclideanSpace ℝ (Fin (3 - 2)) → ℝ, ContDiffOn ℝ 1 θ U ∧
      IsSuperfilamentNormalFrameOn X (rotNormal₁ N₁ N₂ θ) (rotNormal₂ N₁ N₂ θ) U ∧
      (∀ σ ∈ U, ∀ v, normalDeriv X (rotNormal₁ N₁ N₂ θ) σ v = 0) ∧
      (∀ σ ∈ U, ∀ v, normalDeriv X (rotNormal₂ N₁ N₂ θ) σ v = 0) := by
  by_cases hUne : U.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    refine ⟨0, contDiffOn_const, hN.rotNormal contDiffOn_const, ?_, ?_⟩
    · intro σ hσ; simp [hUne] at hσ
    · intro σ hσ; simp [hUne] at hσ
  obtain ⟨σ₀, hσ₀⟩ := hUne
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let θ : EuclideanSpace ℝ (Fin 1) → ℝ := bishopAngle N₁ N₂ (σ₀ 0)
  let θ' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := fun τ ↦
    -(innerSL ℝ (N₂ τ)).comp (fderiv ℝ N₁ τ)
  have hθ_fderiv : ∀ τ ∈ U, HasFDerivAt θ (θ' τ) τ := by
    intro τ hτ
    have hd1 := hasDerivAt_bishopAngle hX.isOpen hU_conv hN.contDiffOn_left
      hN.contDiffOn_right hσ₀ hτ
    let P0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hcomp : (fun s : ℝ ↦ θ (s • e₀)) ∘ P0 = θ := by
      funext x
      simp only [comp_apply, P0, EuclideanSpace.coe_proj]
      rw [← fin1_eq_smul_single x]
    have hfd := hd1.comp_hasFDerivAt τ P0.hasFDerivAt
    rw [hcomp] at hfd
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [θ', smul_apply, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, P0, EuclideanSpace.coe_proj]
    have hv := congrArg (fun w ↦ ⟪fderiv ℝ N₁ τ w, N₂ τ⟫) (fin1_eq_smul_single v)
    rw [map_smul, real_inner_smul_left] at hv
    have hv' : ⟪N₂ τ, fderiv ℝ N₁ τ v⟫ =
        v 0 * ⟪N₂ τ, fderiv ℝ N₁ τ (EuclideanSpace.single (0 : Fin 1) 1)⟫ := by
      rw [real_inner_comm, hv, real_inner_comm (N₂ τ)]
    rw [hv', real_inner_comm (N₂ τ)]
    ring
  have hθ_cont : ContinuousOn θ' U := by
    intro τ hτ
    have hN₁τ : ContDiffAt ℝ 1 N₁ τ := hN.contDiffOn_left.contDiffAt (hX.isOpen.mem_nhds hτ)
    have hN₂τ : ContDiffAt ℝ 1 N₂ τ := hN.contDiffOn_right.contDiffAt (hX.isOpen.mem_nhds hτ)
    have hN₁d : ContinuousAt (fderiv ℝ N₁) τ := hN₁τ.continuousAt_fderiv one_ne_zero
    have hN₂c : ContinuousAt N₂ τ := hN₂τ.continuousAt
    have h_innerSL : ContinuousAt (fun y ↦ innerSL ℝ (N₂ y)) τ :=
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous.continuousAt.comp hN₂c
    exact (h_innerSL.clm_comp hN₁d).neg.continuousWithinAt
  have hθ_cd : ContDiffOn ℝ 1 θ U := by
    intro τ hτ
    exact (contDiffAt_one_iff.mpr
      ⟨θ', U, hX.isOpen.mem_nhds hτ, hθ_cont, hθ_fderiv⟩).contDiffWithinAt
  refine ⟨θ, hθ_cd, hN.rotNormal hθ_cd, ?_, ?_⟩
  · intro σ hσ v
    have hfd := (hθ_fderiv σ hσ).fderiv
    rw [normalDeriv_rotNormal₁_of_finrank_eq_two hX.isOpen hσ hN.isOrthonormalNormalPairOn
      (hX.normalSpace_finrank_eq_two hσ) (hN.differentiableAt_frame hX.isOpen hσ 0)
      (hN.differentiableAt_frame hX.isOpen hσ 1) θ (hθ_fderiv σ hσ).differentiableAt v, hfd]
    simp [θ', real_inner_comm _ (N₂ σ)]
  · intro σ hσ v
    have hfd := (hθ_fderiv σ hσ).fderiv
    rw [normalDeriv_rotNormal₂_of_finrank_eq_two hX.isOpen hσ hN.isOrthonormalNormalPairOn
      (hX.normalSpace_finrank_eq_two hσ) (hN.differentiableAt_frame hX.isOpen hσ 0)
      (hN.differentiableAt_frame hX.isOpen hσ 1) θ (hθ_fderiv σ hσ).differentiableAt v, hfd]
    simp [θ', real_inner_comm _ (N₂ σ)]

/-- **Codimension-2 Ricci obstruction to parallel normal frames** (`N ≥ 4`; `aps_paper.tex`,
line 309): if `(N₁, N₂)` is a `C²` orthonormal normal frame on `U` that is parallel along `X` on
`U`, then the shape operators `S_{N₁(σ)}` and `S_{N₂(σ)}` commute at every `σ ∈ U`. -/
theorem ricci_obstruction_parallel_gauge {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hσ : σ ∈ U)
    (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hN₁ : ContDiffOn ℝ 2 N₁ U) (hN₂ : ContDiffOn ℝ 2 N₂ U)
    (hpar : ∀ τ ∈ U, ∀ v, normalDeriv X N₁ τ v = 0) :
    shapeOperator X σ (N₁ σ) * shapeOperator X σ (N₂ σ) =
      shapeOperator X σ (N₂ σ) * shapeOperator X σ (N₁ σ) :=
  commutator_shapeOperator_eq_zero_of_normalDeriv_eq_zero hX.isOpen hσ (hX.contDiffAt hσ)
    (hX.injective_fderiv hσ) (hX.normalSpace_finrank_eq_two hσ) hN.isOrthonormalNormalPairOn
    hN₁ hN₂ fun τ hτ ↦ funext (hpar τ hτ)

end ParallelGaugeAndBishop

/-! ### 4. Concrete 4D non-commuting shape operators witness (`[S_{N₁}, S_{N₂}] ≠ 0`) -/

section SaddleSurface4DWitness

/-- Explicit 2D superfilament surface `X(u, v) = (u, v, u v, (u² - v²)/2)` in `ℝ⁴` (`N = 4`). -/
def saddleSurface4D (σ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[σ 0, σ 1, σ 0 * σ 1, (σ 0 ^ 2 - σ 1 ^ 2) / 2]

/-- Pointwise evaluation of `saddleSurface4D`. -/
theorem saddleSurface4D_apply (σ : EuclideanSpace ℝ (Fin 2)) :
    saddleSurface4D σ = !₂[σ 0, σ 1, σ 0 * σ 1, (σ 0 ^ 2 - σ 1 ^ 2) / 2] :=
  (rfl)

private def saddleLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 4) 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) 1)

private def saddleBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let E2 := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  let E3 := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 4))).flip E2 ∘L (P0.smulRight P1 + P1.smulRight P0)) +
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 4))).flip E3 ∘L (P0.smulRight P0 - P1.smulRight P1))

private theorem fderiv_saddleSurface4D (σ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ saddleSurface4D σ = saddleLin + saddleBilin σ := by
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let E0 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let E1 := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  let E2 := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  let E3 := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  have hfun : saddleSurface4D = fun v ↦
      P0 v • E0 + P1 v • E1 + (P0 v * P1 v) • E2 +
        ((2 : ℝ)⁻¹ • (P0 v * P0 v - P1 v * P1 v)) • E3 := by
    funext v; ext k
    fin_cases k <;> simp [saddleSurface4D_apply, P0, P1, E0, E1, E2, E3, sq, div_eq_inv_mul]
  have h0 : HasFDerivAt (fun v ↦ P0 v • E0) (P0.smulRight E0) σ := P0.hasFDerivAt.smul_const E0
  have h1 : HasFDerivAt (fun v ↦ P1 v • E1) (P1.smulRight E1) σ := P1.hasFDerivAt.smul_const E1
  have h2 : HasFDerivAt (fun v ↦ (P0 v * P1 v) • E2)
      ((P0 σ • P1 + P1 σ • P0).smulRight E2) σ := by
    convert (P0.hasFDerivAt.mul P1.hasFDerivAt).smul_const E2 using 1
  have h3 : HasFDerivAt (fun v ↦ ((2 : ℝ)⁻¹ • (P0 v * P0 v - P1 v * P1 v)) • E3)
      ((P0 σ • P0 - P1 σ • P1).smulRight E3) σ := by
    have hd := (((P0.hasFDerivAt (x := σ)).mul (P0.hasFDerivAt (x := σ))).sub
      ((P1.hasFDerivAt (x := σ)).mul (P1.hasFDerivAt (x := σ)))).const_smul (2 : ℝ)⁻¹
    refine hd.smul_const E3 |>.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply]
    congr 1
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
    ring
  rw [hfun, (((h0.fun_add h1).fun_add h2).fun_add h3).fderiv]
  ext w k
  fin_cases k <;> simp [saddleLin, saddleBilin, P0, P1, E0, E1, E2, E3, mul_comm]

private theorem fderiv_saddleSurface4D_zero : fderiv ℝ saddleSurface4D 0 = saddleLin := by
  rw [fderiv_saddleSurface4D, map_zero, add_zero]

private theorem injective_saddleLin : Injective saddleLin := by
  intro v w hvw
  ext k
  fin_cases k
  · simpa [saddleLin] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) hvw
  · simpa [saddleLin] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) hvw

private theorem inner_saddleLin (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪saddleLin v, saddleLin w⟫ = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [saddleLin, mul_comm]

private theorem single_two_mem_saddleLin_orth :
    EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ saddleLin.rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨v, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [saddleLin]

private theorem single_three_mem_saddleLin_orth :
    EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ saddleLin.rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨v, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [saddleLin]

private theorem secondFundamentalForm_saddleSurface4D_zero (v w : EuclideanSpace ℝ (Fin 2)) :
    secondFundamentalForm ℝ saddleSurface4D 0 v w =
      (v 0 * w 1 + v 1 * w 0) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) +
        (v 0 * w 0 - v 1 * w 1) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  have hfd : fderiv ℝ saddleSurface4D = fun σ ↦ saddleLin + saddleBilin σ :=
    funext fderiv_saddleSurface4D
  have hf2 : fderiv ℝ (fderiv ℝ saddleSurface4D) 0 = saddleBilin := by
    rw [hfd]
    have hd := ((hasFDerivAt_const saddleLin (0 : EuclideanSpace ℝ (Fin 2))).fun_add
      saddleBilin.hasFDerivAt).fderiv
    simpa only [zero_add] using hd
  have h2mem : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈
      (fderiv ℝ saddleSurface4D 0).rangeᗮ := by
    rw [fderiv_saddleSurface4D_zero]
    exact single_two_mem_saddleLin_orth
  have h3mem : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈
      (fderiv ℝ saddleSurface4D 0).rangeᗮ := by
    rw [fderiv_saddleSurface4D_zero]
    exact single_three_mem_saddleLin_orth
  have hmem :
      ((v 0 * w 1 + v 1 * w 0) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) +
        (v 0 * w 0 - v 1 * w 1) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) ∈
        (fderiv ℝ saddleSurface4D 0).rangeᗮ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ h2mem) (Submodule.smul_mem _ _ h3mem)
  have hsb : saddleBilin v w =
      (v 0 * w 1 + v 1 * w 0) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) +
        (v 0 * w 0 - v 1 * w 1) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [saddleBilin, mul_comm]
  rw [secondFundamentalForm_apply, hf2, hsb, Submodule.starProjection_eq_self_iff.mpr hmem]

/-- `saddleSurface4D` is a global superfilament immersion on `ℝ²` (`N = 4`). -/
theorem isSuperfilamentImmersionOn_saddleSurface4D :
    IsSuperfilamentImmersionOn (N := 4) saddleSurface4D Set.univ := by
  refine ⟨by norm_num, isOpen_univ, ?_, fun σ _ v w hvw ↦ ?_⟩
  · let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let E0 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    let E1 := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
    let E2 := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
    let E3 := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
    have hfun : saddleSurface4D = fun v ↦
        P0 v • E0 + P1 v • E1 + (P0 v * P1 v) • E2 +
          ((P0 v ^ 2 - P1 v ^ 2) / 2) • E3 := by
      funext v; ext k; fin_cases k <;> simp [saddleSurface4D_apply, P0, P1, E0, E1, E2, E3]
    rw [hfun]
    exact (((((P0.contDiff (n := (2 : WithTop ℕ∞))).smul contDiff_const).add
      ((P1.contDiff (n := (2 : WithTop ℕ∞))).smul contDiff_const)).add
      (((P0.contDiff (n := (2 : WithTop ℕ∞))).mul (P1.contDiff (n := (2 : WithTop ℕ∞)))).smul
        contDiff_const)).add
      (((((P0.contDiff (n := (2 : WithTop ℕ∞))).pow 2).sub
        ((P1.contDiff (n := (2 : WithTop ℕ∞))).pow 2)).div_const 2).smul
        contDiff_const)).contDiffOn
  · have h0 : (fderiv ℝ saddleSurface4D σ v) 0 = (fderiv ℝ saddleSurface4D σ w) 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) hvw
    have h1 : (fderiv ℝ saddleSurface4D σ v) 1 = (fderiv ℝ saddleSurface4D σ w) 1 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) hvw
    rw [fderiv_saddleSurface4D] at h0 h1
    simp only [add_apply, saddleLin, saddleBilin] at h0 h1
    ext k
    fin_cases k
    · simpa using h0
    · simpa using h1

/-- Explicit shape operator `S_{e₂} (v₀, v₁) = (v₁, v₀)` for `saddleSurface4D` at `0`. -/
theorem shapeOperator_saddleSurface4D_single_two (v : EuclideanSpace ℝ (Fin 2)) :
    shapeOperator saddleSurface4D 0 (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) v =
      !₂[v 1, v 0] := by
  let S : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap.smulRight
        (EuclideanSpace.single (0 : Fin 2) 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.smulRight
        (EuclideanSpace.single (1 : Fin 2) 1)
  have hS_eq : S = shapeOperator saddleSurface4D 0 (EuclideanSpace.single (2 : Fin 4) 1) := by
    have hinj : Injective (fderiv ℝ saddleSurface4D 0) :=
      isSuperfilamentImmersionOn_saddleSurface4D.injective_fderiv (Set.mem_univ 0)
    rw [eq_shapeOperator_iff hinj]
    intro x w
    rw [fderiv_saddleSurface4D_zero, inner_saddleLin, secondFundamentalForm_saddleSurface4D_zero,
      inner_add_right, real_inner_smul_right, real_inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [S]
    ring
  rw [← hS_eq]
  ext k
  fin_cases k <;> simp [S]

/-- Explicit shape operator `S_{e₃} (v₀, v₁) = (v₀, -v₁)` for `saddleSurface4D` at `0`. -/
theorem shapeOperator_saddleSurface4D_single_three (v : EuclideanSpace ℝ (Fin 2)) :
    shapeOperator saddleSurface4D 0 (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) v =
      !₂[v 0, -v 1] := by
  let S : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.smulRight
        (EuclideanSpace.single (0 : Fin 2) 1) -
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap.smulRight
        (EuclideanSpace.single (1 : Fin 2) 1)
  have hS_eq : S = shapeOperator saddleSurface4D 0 (EuclideanSpace.single (3 : Fin 4) 1) := by
    have hinj : Injective (fderiv ℝ saddleSurface4D 0) :=
      isSuperfilamentImmersionOn_saddleSurface4D.injective_fderiv (Set.mem_univ 0)
    rw [eq_shapeOperator_iff hinj]
    intro x w
    rw [fderiv_saddleSurface4D_zero, inner_saddleLin, secondFundamentalForm_saddleSurface4D_zero,
      inner_add_right, real_inner_smul_right, real_inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [S]
    ring
  rw [← hS_eq]
  ext k
  fin_cases k <;> simp [S]

/-- **Non-commuting shape operators witness in `ℝ⁴`**: `[S_{e₂}, S_{e₃}] ≠ 0` at `0` for
`saddleSurface4D`. -/
theorem commutator_shapeOperator_saddleSurface4D_ne_zero :
    shapeOperator saddleSurface4D 0 (EuclideanSpace.single (2 : Fin 4) 1) *
        shapeOperator saddleSurface4D 0 (EuclideanSpace.single (3 : Fin 4) 1) ≠
      shapeOperator saddleSurface4D 0 (EuclideanSpace.single (3 : Fin 4) 1) *
        shapeOperator saddleSurface4D 0 (EuclideanSpace.single (2 : Fin 4) 1) := by
  intro heq
  have h0 := congrArg (fun T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) ↦
    (T (EuclideanSpace.single (0 : Fin 2) 1)) 1) heq
  simp only [mul_apply_eq_comp, shapeOperator_saddleSurface4D_single_two,
    shapeOperator_saddleSurface4D_single_three] at h0
  norm_num [PiLp.single_apply] at h0

/-- **Genuine 4D Ricci obstruction**: `saddleSurface4D` admits no `C²` parallel normal frame on any
open neighborhood `U` of `0`. -/
theorem not_exists_local_parallel_frame_saddleSurface4D
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U)
    {N₁ N₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    (hN : IsSuperfilamentNormalFrameOn (N := 4) saddleSurface4D N₁ N₂ U)
    (hN₁ : ContDiffOn ℝ 2 N₁ U) (hN₂ : ContDiffOn ℝ 2 N₂ U)
    (hpar : ∀ τ ∈ U, ∀ v, normalDeriv saddleSurface4D N₁ τ v = 0) :
    False := by
  have hX_U : IsSuperfilamentImmersionOn (N := 4) saddleSurface4D U :=
    ⟨by norm_num, hU,
      isSuperfilamentImmersionOn_saddleSurface4D.contDiffOn.mono (Set.subset_univ _),
      fun σ _ ↦ isSuperfilamentImmersionOn_saddleSurface4D.injective_fderiv (Set.mem_univ σ)⟩
  have hcomm := ricci_obstruction_parallel_gauge hX_U h0 hN hN₁ hN₂ hpar
  obtain ⟨hmem₁, hmem₂, hn₁, hn₂, h12⟩ :=
    (isOrthonormalNormalPairOn_iff saddleSurface4D N₁ N₂ U).mp hN.isOrthonormalNormalPairOn 0 h0
  have hcoord01 : ∀ w ∈ (fderiv ℝ saddleSurface4D 0).rangeᗮ, w 0 = 0 ∧ w 1 = 0 := by
    intro w hw
    rw [fderiv_saddleSurface4D_zero, Submodule.mem_orthogonal'] at hw
    have hw0 := hw (saddleLin (EuclideanSpace.single 0 1)) ⟨_, rfl⟩
    have hw1 := hw (saddleLin (EuclideanSpace.single 1 1)) ⟨_, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_four] at hw0 hw1
    simp only [saddleLin, add_apply, ContinuousLinearMap.smulRight_apply] at hw0 hw1
    norm_num at hw0 hw1
    exact ⟨hw0, hw1⟩
  have hdecomp : ∀ w ∈ (fderiv ℝ saddleSurface4D 0).rangeᗮ,
      w = w 2 • EuclideanSpace.single (2 : Fin 4) 1 +
        w 3 • EuclideanSpace.single (3 : Fin 4) 1 := by
    intro w hw
    obtain ⟨hw0, hw1⟩ := hcoord01 w hw
    ext k
    fin_cases k <;> simp [hw0, hw1]
  let a := N₁ 0 2
  let b := N₁ 0 3
  let c := N₂ 0 2
  let d := N₂ 0 3
  have hN1_dec : N₁ 0 = a • EuclideanSpace.single (2 : Fin 4) 1 +
      b • EuclideanSpace.single (3 : Fin 4) 1 := hdecomp (N₁ 0) hmem₁
  have hN2_dec : N₂ 0 = c • EuclideanSpace.single (2 : Fin 4) 1 +
      d • EuclideanSpace.single (3 : Fin 4) 1 := hdecomp (N₂ 0) hmem₂
  have hS1 : shapeOperator saddleSurface4D 0 (N₁ 0) =
      a • shapeOperator saddleSurface4D 0 (EuclideanSpace.single 2 1) +
        b • shapeOperator saddleSurface4D 0 (EuclideanSpace.single 3 1) := by
    rw [hN1_dec, shapeOperator_add, shapeOperator_smul, shapeOperator_smul]
  have hS2 : shapeOperator saddleSurface4D 0 (N₂ 0) =
      c • shapeOperator saddleSurface4D 0 (EuclideanSpace.single 2 1) +
        d • shapeOperator saddleSurface4D 0 (EuclideanSpace.single 3 1) := by
    rw [hN2_dec, shapeOperator_add, shapeOperator_smul, shapeOperator_smul]
  have hdet_ne : a * d - b * c ≠ 0 := by
    have ha2 : a ^ 2 + b ^ 2 = 1 := by
      have hsq : ‖N₁ 0‖ ^ 2 = 1 := by rw [hn₁, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, (hcoord01 _ hmem₁).1,
        (hcoord01 _ hmem₁).2] at hsq
      simpa [a, b] using hsq
    have hc2 : c ^ 2 + d ^ 2 = 1 := by
      have hsq : ‖N₂ 0‖ ^ 2 = 1 := by rw [hn₂, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, (hcoord01 _ hmem₂).1,
        (hcoord01 _ hmem₂).2] at hsq
      simpa [c, d] using hsq
    have hdot : a * c + b * d = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_four, (hcoord01 _ hmem₁).1,
        (hcoord01 _ hmem₁).2] at h12
      simp only [RCLike.inner_apply, conj_trivial] at h12
      nlinarith
    have hsq1 : (a * d - b * c) ^ 2 = 1 := by
      nlinarith [sq_nonneg (a * d - b * c), ha2, hc2, hdot]
    intro h0det
    rw [h0det, zero_pow two_ne_zero] at hsq1
    norm_num at hsq1
  let S2 := shapeOperator saddleSurface4D 0 (EuclideanSpace.single (2 : Fin 4) 1)
  let S3 := shapeOperator saddleSurface4D 0 (EuclideanSpace.single (3 : Fin 4) 1)
  have hcomm' : (a • S2 + b • S3) * (c • S2 + d • S3) =
      (c • S2 + d • S3) * (a • S2 + b • S3) := by
    simpa [S2, S3, ← hS1, ← hS2] using hcomm
  have hlin : (a * d - b * c) • (S2 * S3 - S3 * S2) = 0 := by
    have hsub : (a • S2 + b • S3) * (c • S2 + d • S3) -
        (c • S2 + d • S3) * (a • S2 + b • S3) = 0 := sub_eq_zero.mpr hcomm'
    have hid : (a • S2 + b • S3) * (c • S2 + d • S3) -
        (c • S2 + d • S3) * (a • S2 + b • S3) =
        (a * d - b * c) • (S2 * S3 - S3 * S2) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      rw [mul_comm c a, mul_comm d b, mul_comm c b, mul_comm d a]
      module
    rw [← hid, hsub]
  exact commutator_shapeOperator_saddleSurface4D_ne_zero
    (sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_left hdet_ne))

end SaddleSurface4DWitness

/-! ### 5. Tubular normal coordinates (Eq. 4) and ambient divergence identity (Eq. 5) -/

section TubularAndDivergence

/-- **Tubular normal coordinate map (Eq. 4)** `Φ(σ, ρ) = X(σ) + ρ₀ N₁(σ) + ρ₁ N₂(σ)`. -/
def superfilamentTubularMap {N : ℕ}
    (X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (p : EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ)) : EuclideanSpace ℝ (Fin N) :=
  tubularMap X ![N₁, N₂] p

/-- Explicit coordinate formula for `superfilamentTubularMap` matching Eq. (4). -/
theorem superfilamentTubularMap_apply {N : ℕ}
    (X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (p : EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ)) :
    superfilamentTubularMap X N₁ N₂ p = X p.1 + p.2 0 • N₁ p.1 + p.2 1 • N₂ p.1 := by
  dsimp only [superfilamentTubularMap]
  simp [tubularMap_apply, Fin.sum_univ_two, add_assoc]

/-- On the zero normal section `(σ, 0)`, `superfilamentTubularMap` evaluates to `X σ`. -/
theorem superfilamentTubularMap_zero {N : ℕ}
    (X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (σ : EuclideanSpace ℝ (Fin (N - 2))) :
    superfilamentTubularMap X N₁ N₂ (σ, 0) = X σ := by
  simp [superfilamentTubularMap_apply]

/-- Local inverse tubular chart near `(σ, 0)` for a codimension-2 superfilament immersion `X`
and orthonormal normal frame `(N₁, N₂)`. -/
def superfilamentTubularChart {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ))
      (EuclideanSpace ℝ (Fin N)) :=
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - 2))) + 2 := by
    simp only [finrank_euclideanSpace_fin]
    have h2 : 2 ≤ N := hX.two_le
    omega
  tubularLocalHomeomorph (n := (1 : WithTop ℕ∞)) one_ne_zero
    ((hX.contDiffAt hσ).of_le (by norm_num))
    (fun k ↦ hN.contDiffAt_frame hX.isOpen hσ k)
    (hX.injective_fderiv hσ)
    (fun k ↦ hN.mem_orthogonal_at hσ k)
    (hN.orthonormal_at hσ)
    hdim

private theorem superfilamentTubularChart_def {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) :
    superfilamentTubularChart hX hN hσ =
      tubularLocalHomeomorph (n := (1 : WithTop ℕ∞)) one_ne_zero
        ((hX.contDiffAt hσ).of_le (by norm_num))
        (fun k ↦ hN.contDiffAt_frame hX.isOpen hσ k)
        (hX.injective_fderiv hσ)
        (fun k ↦ hN.mem_orthogonal_at hσ k)
        (hN.orthonormal_at hσ)
        (by
          simp only [finrank_euclideanSpace_fin]
          have h2 : 2 ≤ N := hX.two_le
          omega) :=
  (rfl)

/-- Underlying map of `superfilamentTubularChart` is `superfilamentTubularMap X N₁ N₂`. -/
@[simp]
theorem coe_superfilamentTubularChart {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) :
    (superfilamentTubularChart hX hN hσ :
        EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin N)) =
      superfilamentTubularMap X N₁ N₂ := by
  rw [superfilamentTubularChart_def, coe_tubularLocalHomeomorph]
  rfl

private theorem coe_superfilamentTubularChart_eq_tubularMap {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) :
    (superfilamentTubularChart hX hN hσ :
        EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin N)) =
      tubularMap X ![N₁, N₂] := by
  rw [coe_superfilamentTubularChart]
  rfl

/-- `(σ, 0)` belongs to the source of `superfilamentTubularChart`. -/
theorem mem_superfilamentTubularChart_source {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) :
    (σ, 0) ∈ (superfilamentTubularChart hX hN hσ).source := by
  rw [superfilamentTubularChart_def]
  exact mem_tubularLocalHomeomorph_source _ _ _ _ _ _ _

/-- `X σ` belongs to the target of `superfilamentTubularChart`. -/
theorem image_mem_superfilamentTubularChart_target {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) :
    X σ ∈ (superfilamentTubularChart hX hN hσ).target := by
  rw [superfilamentTubularChart_def]
  exact image_mem_tubularLocalHomeomorph_target _ _ _ _ _ _ _

/-- Ambient normal extension `N_c(y) = N_c(Φ⁻¹(y).1)` defined in the vicinity of `X(σ)`. -/
def superfilamentNormalExt {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ))
      (EuclideanSpace ℝ (Fin N)))
    (N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (c : Fin 2) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  normalExtension Φ ![N₁, N₂] c y

/-- Pointwise evaluation of `superfilamentNormalExt`. -/
theorem superfilamentNormalExt_apply {N : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ))
      (EuclideanSpace ℝ (Fin N)))
    (N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N))
    (c : Fin 2) (y : EuclideanSpace ℝ (Fin N)) :
    superfilamentNormalExt Φ N₁ N₂ c y = ![N₁, N₂] c (Φ.symm y).1 := by
  dsimp only [superfilamentNormalExt]
  rw [normalExtension_def]

/-- Constancy of `superfilamentNormalExt` along normal fibers in the tubular chart. -/
theorem superfilamentNormalExt_tubularMap {N : ℕ}
    {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ))
      (EuclideanSpace ℝ (Fin N))}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    (hΦ : (Φ : EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin N)) =
      superfilamentTubularMap X N₁ N₂)
    (c : Fin 2) {p : EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ)} (hp : p ∈ Φ.source) :
    superfilamentNormalExt Φ N₁ N₂ c (superfilamentTubularMap X N₁ N₂ p) = ![N₁, N₂] c p.1 := by
  have hΦ' : (Φ : EuclideanSpace ℝ (Fin (N - 2)) × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin N)) =
      tubularMap X ![N₁, N₂] := by
    rw [hΦ]
    rfl
  dsimp only [superfilamentNormalExt, superfilamentTubularMap]
  exact normalExtension_tubularMap hΦ' c hp

private theorem finrank_euclideanSpace_eq_add_two {N : ℕ} (hN : 2 ≤ N) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - 2))) + 2 := by
  simp only [finrank_euclideanSpace_fin]
  omega

/-- **Normal-fiber derivative vanishing** (`D_d N_c = 0` for `d ∈ {N-1, N}`; `aps_paper.tex`,
line 316): the ambient derivative of `superfilamentNormalExt` at `X σ` vanishes on any vector
`w ∈ (DX(σ)).rangeᗮ`. -/
theorem fderiv_superfilamentNormalExt_apply_normal {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) (c : Fin 2) {w : EuclideanSpace ℝ (Fin N)}
    (hw : w ∈ (fderiv ℝ X σ).rangeᗮ) :
    fderiv ℝ (superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c)
      (X σ) w = 0 := by
  have hfun : superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c =
      normalExtension (superfilamentTubularChart hX hN hσ) ![N₁, N₂] c :=
    rfl
  rw [hfun]
  exact fderiv_normalExtension_apply_normal (coe_superfilamentTubularChart_eq_tubularMap hX hN hσ)
    (mem_superfilamentTubularChart_source hX hN hσ) (hX.differentiableAt hσ)
    (fun j ↦ hN.differentiableAt_frame hX.isOpen hσ j) (hX.injective_fderiv hσ)
    (fun j ↦ hN.mem_orthogonal_at hσ j) (hN.orthonormal_at hσ)
    (finrank_euclideanSpace_eq_add_two hX.two_le) c hw

/-- Specialization of `fderiv_superfilamentNormalExt_apply_normal` to the normal frame legs
`N₁ σ` (`d = 0`) and `N₂ σ` (`d = 1`). -/
theorem fderiv_superfilamentNormalExt_apply_normal_leg {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) (c d : Fin 2) :
    fderiv ℝ (superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c)
      (X σ) (![N₁, N₂] d σ) = 0 :=
  fderiv_superfilamentNormalExt_apply_normal hX hN hσ c (hN.mem_orthogonal_at hσ d)

/-- Tangential derivative of `superfilamentNormalExt` at `X σ` agrees with `D(N_c)(σ)`. -/
theorem fderiv_superfilamentNormalExt_apply_tangent {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) (c : Fin 2) (v : EuclideanSpace ℝ (Fin (N - 2))) :
    fderiv ℝ (superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c)
      (X σ) (fderiv ℝ X σ v) = fderiv ℝ (![N₁, N₂] c) σ v := by
  have hfun : superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c =
      normalExtension (superfilamentTubularChart hX hN hσ) ![N₁, N₂] c :=
    rfl
  rw [hfun]
  exact fderiv_normalExtension_apply_tangent (coe_superfilamentTubularChart_eq_tubularMap hX hN hσ)
    (mem_superfilamentTubularChart_source hX hN hσ) (hX.differentiableAt hσ)
    (fun j ↦ hN.differentiableAt_frame hX.isOpen hσ j) (hX.injective_fderiv hσ)
    (fun j ↦ hN.mem_orthogonal_at hσ j) (hN.orthonormal_at hσ)
    (finrank_euclideanSpace_eq_add_two hX.two_le) c v

/-- **Ambient divergence identity (Eq. 5, outer equality)**:
`div(N_c)(X(σ)) = -⟪N_c(σ), H(σ)⟫`. -/
theorem div_superfilamentNormalExt_eq_neg_inner_meanCurvature {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) (c : Fin 2) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (fderiv ℝ (superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c)
          (X σ)).toLinearMap =
      -⟪![N₁, N₂] c σ, meanCurvatureVector X σ⟫ := by
  have hfun : superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c =
      normalExtension (superfilamentTubularChart hX hN hσ) ![N₁, N₂] c :=
    rfl
  rw [hfun]
  exact trace_fderiv_normalExtension (coe_superfilamentTubularChart_eq_tubularMap hX hN hσ)
    (mem_superfilamentTubularChart_source hX hN hσ) (hX.contDiffAt hσ) (hX.injective_fderiv hσ)
    (fun j ↦ (hN.isNormalFieldOn_frame j).eventually_mem_orthogonal hX.isOpen hσ)
    (fun j ↦ hN.differentiableAt_frame hX.isOpen hσ j) (hN.orthonormal_at hσ)
    (finrank_euclideanSpace_eq_add_two hX.two_le) c

/-- **Ambient divergence identity (Eq. 5, shape-operator trace)**:
`div(N_c)(X(σ)) = -tr(S_{N_c(σ)})`. -/
theorem div_superfilamentNormalExt_eq_neg_trace_shapeOperator {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) (c : Fin 2) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (fderiv ℝ (superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c)
          (X σ)).toLinearMap =
      -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (N - 2)))
        (shapeOperator X σ (![N₁, N₂] c σ)) := by
  rw [div_superfilamentNormalExt_eq_neg_inner_meanCurvature hX hN hσ c,
    inner_meanCurvatureVector]

/-- **Ambient divergence identity (Eq. 5, tangent frame expansion)**: for any orthonormal tangent
basis `e_m ↦ DX(σ)(e_m) = b_m` of `(DX(σ)).range`,
`div(N_c)(X(σ)) = ∑ m, ⟪DX(σ)(e_m), D(N_c)(σ)(e_m)⟫`. -/
theorem div_superfilamentNormalExt_eq_sum_tangent_inner {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) (c : Fin 2) {ι : Type*} [Fintype ι]
    {e : ι → EuclideanSpace ℝ (Fin (N - 2))}
    (b : OrthonormalBasis ι ℝ (fderiv ℝ X σ).range)
    (he : ∀ m, fderiv ℝ X σ (e m) = b m) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (fderiv ℝ (superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c)
          (X σ)).toLinearMap =
      ∑ m, ⟪fderiv ℝ X σ (e m), fderiv ℝ (![N₁, N₂] c) σ (e m)⟫ := by
  rw [div_superfilamentNormalExt_eq_neg_inner_meanCurvature hX hN hσ c]
  exact (inner_sum_fderiv_normalField_eq_neg_meanCurvature (hX.injective_fderiv hσ)
    (hX.contDiffAt hσ)
    ((hN.isNormalFieldOn_frame c).eventually_mem_orthogonal hX.isOpen hσ)
    (hN.differentiableAt_frame hX.isOpen hσ c) b he).symm

/-- **Coordinate specialization of Eq. (5)** when the pushed-forward coordinate tangent vectors
`DX(σ)(e_m)` are orthonormal at `σ`. -/
theorem div_superfilamentNormalExt_eq_sum_coord_of_orthonormal {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) (c : Fin 2)
    (hon : Orthonormal ℝ (fun m : Fin (N - 2) ↦
      fderiv ℝ X σ (EuclideanSpace.single m (1 : ℝ)))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (fderiv ℝ (superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c)
          (X σ)).toLinearMap =
      ∑ m : Fin (N - 2),
        ⟪fderiv ℝ X σ (EuclideanSpace.single m (1 : ℝ)),
          fderiv ℝ (![N₁, N₂] c) σ (EuclideanSpace.single m (1 : ℝ))⟫ := by
  let u : Fin (N - 2) → (fderiv ℝ X σ).range := fun m ↦
    ⟨fderiv ℝ X σ (EuclideanSpace.single m (1 : ℝ)), LinearMap.mem_range_self _ _⟩
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro j k
    simpa [u] using orthonormal_iff_ite.mp hon j k
  have hcard : Fintype.card (Fin (N - 2)) = Module.finrank ℝ (fderiv ℝ X σ).range := by
    rw [LinearMap.finrank_range_of_inj (hX.injective_fderiv hσ),
      finrank_euclideanSpace_fin, Fintype.card_fin]
  let b := (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent
    hcard).toOrthonormalBasis (by simpa using hu)
  have he (m : Fin (N - 2)) : fderiv ℝ X σ (EuclideanSpace.single m (1 : ℝ)) = b m := by
    simp [b, u, coe_basisOfLinearIndependentOfCardEqFinrank']
  exact div_superfilamentNormalExt_eq_sum_tangent_inner hX hN hσ c b he

/-- **Mean curvature vector from normal-extension divergences** (expanding `H` in the codimension-2
normal frame): `H(σ) = -∑ c, div(N_c)(X(σ)) • N_c(σ)`. -/
theorem meanCurvatureVector_eq_neg_sum_div_normalExt {N : ℕ}
    {X N₁ N₂ : EuclideanSpace ℝ (Fin (N - 2)) → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin (N - 2)))} {σ : EuclideanSpace ℝ (Fin (N - 2))}
    (hX : IsSuperfilamentImmersionOn X U) (hN : IsSuperfilamentNormalFrameOn X N₁ N₂ U)
    (hσ : σ ∈ U) :
    meanCurvatureVector X σ =
      -∑ c : Fin 2,
        (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
            (fderiv ℝ (superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c)
              (X σ)).toLinearMap) • ![N₁, N₂] c σ := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (N - 2))) + 2 := by
    simp only [finrank_euclideanSpace_fin]
    have h2 : 2 ≤ N := hX.two_le
    omega
  have hfun (c : Fin 2) :
      superfilamentNormalExt (superfilamentTubularChart hX hN hσ) N₁ N₂ c =
        normalExtension (superfilamentTubularChart hX hN hσ) ![N₁, N₂] c :=
    rfl
  simp_rw [hfun]
  exact meanCurvatureVector_eq_neg_sum_trace_fderiv_normalExtension
    (coe_superfilamentTubularChart_eq_tubularMap hX hN hσ)
    (mem_superfilamentTubularChart_source hX hN hσ) (hX.contDiffAt hσ) (hX.injective_fderiv hσ)
    (fun j ↦ (hN.isNormalFieldOn_frame j).eventually_mem_orthogonal hX.isOpen hσ)
    (fun j ↦ hN.differentiableAt_frame hX.isOpen hσ j) (hN.orthonormal_at hσ) hdim

end TubularAndDivergence

end Papers.arxiv_2304_14861

end
