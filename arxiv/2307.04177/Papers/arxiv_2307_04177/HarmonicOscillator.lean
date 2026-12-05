module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bravetti, S. Grillo, J. C. Marrero, E.
   Padron, "Kirillov structures and reduction of Hamiltonian systems by scaling and standard
   symmetries", arXiv:2307.04177 (v1), https://arxiv.org/abs/2307.04177. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_04177.Equivalence

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# The 2D Harmonic Oscillator: Polar Geometry, Symplectic Structure, and Symmetries

This module formalizes the geometric setup, symplectic structure, Hamiltonian dynamics, and
scaling/rotational symmetry actions for the 2D harmonic oscillator in Bravetti, Grillo, Marrero,
and Padrón, *"Kirillov structures and reduction of Hamiltonian systems by scaling and standard
symmetries"* (`arXiv:2307.04177v1`), under standard Lean axioms:

1. **Polar manifolds and tangent calculus**: `HO4 = ℝ⁺ × ℝ × ℝ⁺ × ℝ`, `HOP = ℝ⁺ × ℝ⁺ × ℝ`,
   `HOC = ℝ⁺ × ℝ × ℝ`, and `HOK = ℝ⁺ × ℝ`, together with coordinate derivatives and tangent-space
   identifications.
2. **Polar symplectic structure and Hamiltonian dynamics (`ex:STQho`)**: polar cotangent embedding
   `polarMap` into `T* ℝ²`, symplectic two-form `ω_Q` (`hoSymplecticForm`), Poisson bracket
   `\label{wP}`, Hamiltonian `H(r, θ, r', θ') = (r² + r'²)/2` (`hoHamiltonian`), and Hamiltonian
   vector field `X_H^{ω_Q}`.
3. **Scaling and rotational symmetries**: `ℝ⁺`-scaling action `s • (r, θ, r', θ') =
   (√s r, θ, √s r', θ')`, rotational symmetry `RotGroup`, all four smooth principal quotients
   (`hoStdQuotient`, `hoScaleQuotient`, `hoScaleQuotientP`, `hoStdQuotientC`),
   `hoSymplecticScalingAction`, `hoCompatibleSymmetries`, and `hoDoubleQuotient`.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Function Kirillov Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2307_04177

attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Manifolds, charts, and tangent calculus on `PosRealGroup` products -/

/-- Model with corners `𝓘(ℝ, ℝ)⁴` for `HO4`. -/
abbrev IHO4 := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
/-- 4D polar cotangent manifold `HO4 = ℝ⁺ × ℝ × ℝ⁺ × ℝ` with coordinates `(r, θ, r', θ')`. -/
abbrev HO4 := PosRealGroup × ℝ × PosRealGroup × ℝ
/-- Model with corners `𝓘(ℝ, ℝ)³` for `HOP` and `HOC`. -/
abbrev IHO3 := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
/-- Standard-reduced 3D Poisson manifold `HOP = ℝ⁺ × ℝ⁺ × ℝ` with coordinates `(r, r', α)`. -/
abbrev HOP := PosRealGroup × PosRealGroup × ℝ
/-- Scaling-reduced 3D contact manifold `HOC = ℝ⁺ × ℝ × ℝ` with coordinates `(ρ', θ, θ')`. -/
abbrev HOC := PosRealGroup × ℝ × ℝ
/-- Model with corners `𝓘(ℝ, ℝ)²` for `HOK`. -/
abbrev IHO2 := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)
/-- Twice-reduced 2D Jacobi manifold `HOK = ℝ⁺ × ℝ` with coordinates `(ρ', σ)`. -/
abbrev HOK := PosRealGroup × ℝ

/-- Standard tangent basis vector `∂₁` (`∂_r`) on `HO4`. -/
def ho4Basis₁ (p : HO4) : TangentSpace IHO4 p := ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))
/-- Standard tangent basis vector `∂₂` (`∂_θ`) on `HO4`. -/
def ho4Basis₂ (p : HO4) : TangentSpace IHO4 p := ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ))
/-- Standard tangent basis vector `∂₃` (`∂_{r'}`) on `HO4`. -/
def ho4Basis₃ (p : HO4) : TangentSpace IHO4 p := ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ))
/-- Standard tangent basis vector `∂₄` (`∂_{θ'}`) on `HO4`. -/
def ho4Basis₄ (p : HO4) : TangentSpace IHO4 p := ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ))

/-- Coordinate equivalence `TangentSpace IHO4 p ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ`. -/
def ho4TangentEquiv (p : HO4) : TangentSpace IHO4 p ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ := LinearEquiv.refl ℝ _
/-- Coordinate tuple of a tangent vector on `HO4` in `ℝ × ℝ × ℝ × ℝ`. -/
def ho4TangentCoords {p : HO4} (v : TangentSpace IHO4 p) : ℝ × ℝ × ℝ × ℝ := ho4TangentEquiv p v

/-- `ho4TangentCoords` agrees with the model-space identification `TangentSpace IHO4 p = ℝ⁴`. -/
theorem ho4TangentCoords_eq {p : HO4} (v : TangentSpace IHO4 p) :
    ho4TangentCoords v = v := by rfl

/-- Additivity of `ho4TangentCoords`. -/
@[simp] theorem ho4TangentCoords_add {p : HO4} (v w : TangentSpace IHO4 p) :
    ho4TangentCoords (v + w) = ho4TangentCoords v + ho4TangentCoords w :=
  (ho4TangentEquiv p).map_add v w
/-- Subtractivity of `ho4TangentCoords`. -/
@[simp] theorem ho4TangentCoords_sub {p : HO4} (v w : TangentSpace IHO4 p) :
    ho4TangentCoords (v - w) = ho4TangentCoords v - ho4TangentCoords w :=
  (ho4TangentEquiv p).map_sub v w
/-- Negation under `ho4TangentCoords`. -/
@[simp] theorem ho4TangentCoords_neg {p : HO4} (v : TangentSpace IHO4 p) :
    ho4TangentCoords (-v) = -ho4TangentCoords v := (ho4TangentEquiv p).map_neg v
/-- Scalar homogeneity of `ho4TangentCoords`. -/
@[simp] theorem ho4TangentCoords_smul {p : HO4} (c : ℝ) (v : TangentSpace IHO4 p) :
    ho4TangentCoords (c • v) = c • ho4TangentCoords v := (ho4TangentEquiv p).map_smul c v
/-- Coordinates of the basis vector `ho4Basis₁ p`. -/
@[simp] theorem ho4TangentCoords_basis₁ (p : HO4) :
    ho4TangentCoords (ho4Basis₁ p) = (1, 0, 0, 0) := by rfl
/-- Coordinates of the basis vector `ho4Basis₂ p`. -/
@[simp] theorem ho4TangentCoords_basis₂ (p : HO4) :
    ho4TangentCoords (ho4Basis₂ p) = (0, 1, 0, 0) := by rfl
/-- Coordinates of the basis vector `ho4Basis₃ p`. -/
@[simp] theorem ho4TangentCoords_basis₃ (p : HO4) :
    ho4TangentCoords (ho4Basis₃ p) = (0, 0, 1, 0) := by rfl
/-- Coordinates of the basis vector `ho4Basis₄ p`. -/
@[simp] theorem ho4TangentCoords_basis₄ (p : HO4) :
    ho4TangentCoords (ho4Basis₄ p) = (0, 0, 0, 1) := by rfl

private theorem ho4Tangent_decomp {p : HO4} (v : TangentSpace IHO4 p) :
    v = (ho4TangentCoords v).1 • ho4Basis₁ p + (ho4TangentCoords v).2.1 • ho4Basis₂ p +
      (ho4TangentCoords v).2.2.1 • ho4Basis₃ p + (ho4TangentCoords v).2.2.2 • ho4Basis₄ p := by
  apply (ho4TangentEquiv p).injective; change ho4TangentCoords v = ho4TangentCoords _; ext <;> simp

/-- Directional derivative of `PosRealGroup.val` along a tangent vector on `ℝ⁺`. -/
theorem mvfderiv_posRealVal (x : PosRealGroup) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ) PosRealGroup.val x v = v := by
  have h1 := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℝ)) (mem_chart_source ℝ x)
  have h2 := tangentCoordChange_self (I := 𝓘(ℝ, ℝ)) (x := x) (z := x) (v := v)
    (mem_extChartAt_source x)
  have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) PosRealGroup.val x v = v := by
    have hext := (hasMFDerivAt_extChartAt (I := 𝓘(ℝ, ℝ)) (mem_chart_source ℝ x)).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (extChartAt 𝓘(ℝ, ℝ) x) x v = v; rw [hext, h1]; exact h2
  rw [mvfderiv, ContinuousLinearMap.comp_apply, hmf]; rfl

/-- Directional derivative of the first coordinate `r` on `HO4`. -/
theorem mvfderiv_ho4_coord₁ (p : HO4) (v : TangentSpace IHO4 p) :
    mvfderiv IHO4 (fun q : HO4 ↦ q.1.val) p v = (ho4TangentCoords v).1 :=
  (TauCeti.mvfderiv_comp_fst_apply PosRealGroup.val p v).trans (mvfderiv_posRealVal p.1 v.1)

/-- Directional derivative of the second coordinate `θ` on `HO4`. -/
theorem mvfderiv_ho4_coord₂ (p : HO4) (v : TangentSpace IHO4 p) :
    mvfderiv IHO4 (fun q : HO4 ↦ q.2.1) p v = (ho4TangentCoords v).2.1 :=
  (TauCeti.mvfderiv_comp_snd_apply Prod.fst p v).trans
    ((TauCeti.mvfderiv_comp_fst_apply id p.2 v.2).trans
      (by rw [mvfderiv_eq_fderiv, fderiv_id]; rfl))

/-- Directional derivative of the third coordinate `r'` on `HO4`. -/
theorem mvfderiv_ho4_coord₃ (p : HO4) (v : TangentSpace IHO4 p) :
    mvfderiv IHO4 (fun q : HO4 ↦ q.2.2.1.val) p v = (ho4TangentCoords v).2.2.1 :=
  (TauCeti.mvfderiv_comp_snd_apply (fun r : ℝ × PosRealGroup × ℝ ↦ r.2.1.val) p v).trans
    ((TauCeti.mvfderiv_comp_snd_apply (fun s : PosRealGroup × ℝ ↦ s.1.val) p.2 v.2).trans
      ((TauCeti.mvfderiv_comp_fst_apply PosRealGroup.val p.2.2 v.2.2).trans
        (mvfderiv_posRealVal p.2.2.1 v.2.2.1)))

/-- Directional derivative of the fourth coordinate `θ'` on `HO4`. -/
theorem mvfderiv_ho4_coord₄ (p : HO4) (v : TangentSpace IHO4 p) :
    mvfderiv IHO4 (fun q : HO4 ↦ q.2.2.2) p v = (ho4TangentCoords v).2.2.2 :=
  (TauCeti.mvfderiv_comp_snd_apply (fun r : ℝ × PosRealGroup × ℝ ↦ r.2.2) p v).trans
    ((TauCeti.mvfderiv_comp_snd_apply Prod.snd p.2 v.2).trans
      ((TauCeti.mvfderiv_comp_snd_apply id p.2.2 v.2.2).trans
        (by rw [mvfderiv_eq_fderiv, fderiv_id]; rfl)))

/-- Scalar chain rule for `mvfderiv` under post-composition with a differentiable map `g : ℝ → ℝ`.
-/
theorem mvfderiv_real_comp {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {g : ℝ → ℝ} {g' : ℝ} {f : M → ℝ} {x : M}
    (hg : HasDerivAt g g' (f x)) (hf : MDifferentiableAt IM 𝓘(ℝ, ℝ) f x) (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ g (f y)) x v = g' * mvfderiv IM f x v := by
  have hc := mvfderiv_comp_apply x hg.differentiableAt.mdifferentiableAt hf v
  change mvfderiv IM (g ∘ f) x v = _
  rw [hc, mvfderiv_eq_fderiv, hg.hasFDerivAt.fderiv, ← mvfderiv_apply_eq_mfderiv_apply]
  change (toSpanSingleton ℝ g') (mvfderiv IM f x v) = g' * mvfderiv IM f x v
  rw [toSpanSingleton_apply, smul_eq_mul, mul_comm]

/-- Derivative of a pair map `y ↦ (f₁ y, f₂ y)` between manifolds. -/
theorem mfderiv_prod2 {EM HM M E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {f₁ : M → M₁} {f₂ : M → M₂} {x : M}
    (hf₁ : MDifferentiableAt IM I₁ f₁ x) (hf₂ : MDifferentiableAt IM I₂ f₂ x)
    (v : TangentSpace IM x) :
    mfderiv IM (I₁.prod I₂) (fun y ↦ (f₁ y, f₂ y)) x v =
      (mfderiv IM I₁ f₁ x v, mfderiv IM I₂ f₂ x v) :=
  let hd := hf₁.prodMk hf₂; Prod.ext (hd.mfderiv_fst_apply v).symm (hd.mfderiv_snd_apply v).symm

/-- Derivative of a triple map `y ↦ (f₁ y, (f₂ y, f₃ y))` between manifolds. -/
theorem mfderiv_prod3 {EM HM M E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    {f₁ : M → M₁} {f₂ : M → M₂} {f₃ : M → M₃} {x : M}
    (hf₁ : MDifferentiableAt IM I₁ f₁ x) (hf₂ : MDifferentiableAt IM I₂ f₂ x)
    (hf₃ : MDifferentiableAt IM I₃ f₃ x) (v : TangentSpace IM x) :
    mfderiv IM (I₁.prod (I₂.prod I₃)) (fun y ↦ (f₁ y, (f₂ y, f₃ y))) x v =
      (mfderiv IM I₁ f₁ x v, (mfderiv IM I₂ f₂ x v, mfderiv IM I₃ f₃ x v)) :=
  (mfderiv_prod2 hf₁ (hf₂.prodMk hf₃) v).trans (Prod.ext rfl (mfderiv_prod2 hf₂ hf₃ v))

/-! ### 2. Polar pullback, symplectic structure, and Hamiltonian dynamics (`ex:STQho`) -/

private def polarPair (q : PosRealGroup × ℝ) : ℝ × ℝ :=
  (q.1.val * Real.cos q.2, q.1.val * Real.sin q.2)

private theorem contMDiff_polarPair :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ polarPair :=
  ((PosRealGroup.contMDiff_val.comp contMDiff_fst).mul
      (Real.contDiff_cos.contMDiff.comp contMDiff_snd)).prodMk_space
    ((PosRealGroup.contMDiff_val.comp contMDiff_fst).mul
      (Real.contDiff_sin.contMDiff.comp contMDiff_snd))

private theorem mvfderiv_prodMk_space {EM HM M E₁ E₂ : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : M → E₁} {g : M → E₂} {x : M}
    (hf : MDifferentiableAt IM 𝓘(ℝ, E₁) f x) (hg : MDifferentiableAt IM 𝓘(ℝ, E₂) g x)
    (v : TangentSpace IM x) :
    mvfderiv IM (fun y ↦ (f y, g y)) x v = (mvfderiv IM f x v, mvfderiv IM g x v) := by
  have h1 := mvfderiv_comp_apply x
    (ContinuousLinearMap.fst ℝ E₁ E₂).differentiable.differentiableAt.mdifferentiableAt
    (hf.prodMk_space hg) v
  have h2 := mvfderiv_comp_apply x
    (ContinuousLinearMap.snd ℝ E₁ E₂).differentiable.differentiableAt.mdifferentiableAt
    (hf.prodMk_space hg) v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ← mvfderiv_apply_eq_mfderiv_apply] at h1 h2
  exact Prod.ext h1.symm h2.symm

private theorem mvfderiv_polarPair (q : PosRealGroup × ℝ)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q) :
    mvfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) polarPair q v =
      (Real.cos q.2 * (v.1 : ℝ) - q.1.val * Real.sin q.2 * v.2,
       Real.sin q.2 * (v.1 : ℝ) + q.1.val * Real.cos q.2 * v.2) := by
  have hr : MDifferentiableAt IHO2 𝓘(ℝ, ℝ) (fun u : PosRealGroup × ℝ ↦ u.1.val) q :=
    (PosRealGroup.contMDiff_val.comp contMDiff_fst).mdifferentiable (by simp) q
  have hθ : MDifferentiableAt IHO2 𝓘(ℝ, ℝ) (fun u : PosRealGroup × ℝ ↦ u.2) q :=
    mdifferentiableAt_snd
  have hcos : MDifferentiableAt IHO2 𝓘(ℝ, ℝ) (fun u : PosRealGroup × ℝ ↦ Real.cos u.2) q :=
    ((Real.contDiff_cos (n := ∞)).contMDiff.comp contMDiff_snd).mdifferentiable (by simp) q
  have hsin : MDifferentiableAt IHO2 𝓘(ℝ, ℝ) (fun u : PosRealGroup × ℝ ↦ Real.sin u.2) q :=
    ((Real.contDiff_sin (n := ∞)).contMDiff.comp contMDiff_snd).mdifferentiable (by simp) q
  have hvr : mvfderiv IHO2 (fun u : PosRealGroup × ℝ ↦ u.1.val) q v = v.1 :=
    (TauCeti.mvfderiv_comp_fst_apply PosRealGroup.val q v).trans (mvfderiv_posRealVal q.1 v.1)
  have hvθ : mvfderiv IHO2 (fun u : PosRealGroup × ℝ ↦ u.2) q v = v.2 := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_snd]; rfl
  change mvfderiv IHO2 (fun y : PosRealGroup × ℝ ↦
    (((fun u : PosRealGroup × ℝ ↦ u.1.val) * fun u : PosRealGroup × ℝ ↦ Real.cos u.2) y,
     ((fun u : PosRealGroup × ℝ ↦ u.1.val) * fun u : PosRealGroup × ℝ ↦ Real.sin u.2) y)) q v = _
  rw [mvfderiv_prodMk_space (hr.mul hcos) (hr.mul hsin) v]
  refine Prod.ext ?_ ?_
  · have hm := congrArg (fun L : TangentSpace IHO2 q →L[ℝ] ℝ ↦ L v) (mvfderiv_mul hr hcos)
    simp only [add_apply, smul_apply, smul_eq_mul] at hm
    rw [hm, hvr, mvfderiv_real_comp (Real.hasDerivAt_cos q.2) hθ v, hvθ]; ring
  · have hm := congrArg (fun L : TangentSpace IHO2 q →L[ℝ] ℝ ↦ L v) (mvfderiv_mul hr hsin)
    simp only [add_apply, smul_apply, smul_eq_mul] at hm
    rw [hm, hvr, mvfderiv_real_comp (Real.hasDerivAt_sin q.2) hθ v, hvθ]; ring

/-- Polar cotangent embedding `(r, θ, r', θ') ↦ ((r cos θ, r sin θ), (r' cos θ', r' sin θ'))`
into `(ℝ × ℝ) × (ℝ × ℝ) ≅ T* ℝ²` (`ex:STQho`, eq. `\label{id}`). -/
def polarMap (p : HO4) : (ℝ × ℝ) × (ℝ × ℝ) := (polarPair (p.1, p.2.1), polarPair (p.2.2.1, p.2.2.2))

/-- Explicit coordinate expansion of `polarMap`. -/
theorem polarMap_def (p : HO4) :
    polarMap p = ((p.1.val * Real.cos p.2.1, p.1.val * Real.sin p.2.1),
      (p.2.2.1.val * Real.cos p.2.2.2, p.2.2.1.val * Real.sin p.2.2.2)) := by rfl

/-- Smoothness of the radial coordinate `r` on `HO4`. -/
theorem contMDiff_ho4_r : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun p : HO4 ↦ p.1.val) :=
  PosRealGroup.contMDiff_val.comp contMDiff_fst
/-- Smoothness of the angular coordinate `θ` on `HO4`. -/
theorem contMDiff_ho4_θ : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun p : HO4 ↦ p.2.1) :=
  contMDiff_fst.comp contMDiff_snd
/-- Smoothness of the momentum radial coordinate `r'` on `HO4`. -/
theorem contMDiff_ho4_r' : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun p : HO4 ↦ p.2.2.1.val) :=
  PosRealGroup.contMDiff_val.comp (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))
/-- Smoothness of the momentum angular coordinate `θ'` on `HO4`. -/
theorem contMDiff_ho4_θ' : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun p : HO4 ↦ p.2.2.2) :=
  contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)

/-- Smoothness of `polarMap : HO4 → (ℝ × ℝ) × (ℝ × ℝ)`. -/
theorem contMDiff_polarMap : ContMDiff IHO4 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞ polarMap :=
  (contMDiff_polarPair.comp (contMDiff_fst.prodMk contMDiff_ho4_θ)).prodMk_space
    (contMDiff_polarPair.comp (contMDiff_snd.comp contMDiff_snd))

/-- Differential of `polarMap` in polar tangent coordinates on `HO4`. -/
theorem mvfderiv_polarMap (p : HO4) (v : TangentSpace IHO4 p) :
    mvfderiv IHO4 polarMap p v =
      ((Real.cos p.2.1 * (ho4TangentCoords v).1 -
          p.1.val * Real.sin p.2.1 * (ho4TangentCoords v).2.1,
        Real.sin p.2.1 * (ho4TangentCoords v).1 +
          p.1.val * Real.cos p.2.1 * (ho4TangentCoords v).2.1),
       (Real.cos p.2.2.2 * (ho4TangentCoords v).2.2.1 -
          p.2.2.1.val * Real.sin p.2.2.2 * (ho4TangentCoords v).2.2.2,
        Real.sin p.2.2.2 * (ho4TangentCoords v).2.2.1 +
          p.2.2.1.val * Real.cos p.2.2.2 * (ho4TangentCoords v).2.2.2)) := by
  have hfst : ContMDiff IHO4 𝓘(ℝ, ℝ) ∞ (fun q : HO4 ↦ q.1) := contMDiff_fst
  have h1 : ContMDiff IHO4 IHO2 ∞ (fun q : HO4 ↦ (q.1, q.2.1)) := hfst.prodMk contMDiff_ho4_θ
  have h2 : ContMDiff IHO4 IHO2 ∞ (fun q : HO4 ↦ q.2.2) := contMDiff_snd.comp contMDiff_snd
  have hc1 := mvfderiv_comp_apply p (contMDiff_polarPair.mdifferentiable (by simp) _)
    (h1.mdifferentiable (by simp) p) v
  have hc2 := mvfderiv_comp_apply p (contMDiff_polarPair.mdifferentiable (by simp) _)
    (h2.mdifferentiable (by simp) p) v
  let w1 : TangentSpace IHO2 (p.1, p.2.1) := ((ho4TangentCoords v).1, (ho4TangentCoords v).2.1)
  let w2 : TangentSpace IHO2 p.2.2 := ((ho4TangentCoords v).2.2.1, (ho4TangentCoords v).2.2.2)
  have hd1 : mfderiv IHO4 IHO2 (fun q : HO4 ↦ (q.1, q.2.1)) p v = w1 := by
    refine (mfderiv_prod2 (hfst.mdifferentiable (by simp) p)
      (contMDiff_ho4_θ.mdifferentiable (by simp) p) v).trans
      (Prod.ext (by rw [mfderiv_fst]; rfl) ?_)
    rw [← mvfderiv_apply_eq_mfderiv_apply]; exact mvfderiv_ho4_coord₂ p v
  have hd2 : mfderiv IHO4 IHO2 (fun q : HO4 ↦ q.2.2) p v = w2 := by
    change mfderiv IHO4 IHO2 (Prod.snd ∘ Prod.snd) p v = w2
    rw [mfderiv_comp p mdifferentiableAt_snd mdifferentiableAt_snd,
      ContinuousLinearMap.comp_apply, mfderiv_snd, mfderiv_snd]; rfl
  change mvfderiv IHO4 (fun q : HO4 ↦ ((polarPair ∘ fun q : HO4 ↦ (q.1, q.2.1)) q,
    (polarPair ∘ fun q : HO4 ↦ q.2.2) q)) p v = _
  rw [mvfderiv_prodMk_space ((contMDiff_polarPair.comp h1).mdifferentiable (by simp) p)
    ((contMDiff_polarPair.comp h2).mdifferentiable (by simp) p) v]
  exact Prod.ext
    (hc1.trans ((congrArg (mvfderiv IHO2 polarPair (p.1, p.2.1)) hd1).trans
      (mvfderiv_polarPair (p.1, p.2.1) w1)))
    (hc2.trans ((congrArg (mvfderiv IHO2 polarPair p.2.2) hd2).trans
      (mvfderiv_polarPair p.2.2 w2)))

/-- Canonical symplectic form `dx ∧ dp_x + dy ∧ dp_y` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
def canonicalSymplecticR4 : SymplecticForm ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (stdSymplecticForm (V := WithLp 2 (ℝ × ℝ))).transport
    ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).prodCongr (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)))

/-- Explicit bilinear evaluation of `canonicalSymplecticR4`. -/
theorem canonicalSymplecticR4_apply (u w : (ℝ × ℝ) × (ℝ × ℝ)) :
    canonicalSymplecticR4 u w = u.1.1 * w.2.1 - u.2.1 * w.1.1 + u.1.2 * w.2.2 - u.2.2 * w.1.2 := by
  rw [canonicalSymplecticR4, SymplecticForm.transport_apply]
  change stdSymplecticForm (V := WithLp 2 (ℝ × ℝ))
      (WithLp.toLp 2 u.1, WithLp.toLp 2 u.2) (WithLp.toLp 2 w.1, WithLp.toLp 2 w.2) = _
  rw [stdSymplecticForm_apply]; simp [WithLp.prod_inner_apply]; ring

/-- **Polar symplectic two-form `ω_Q` on `HO4`** (`ex:STQho`), pullback of
`dx ∧ dp_x + dy ∧ dp_y` along `polarMap`. -/
def hoSymplecticForm : SmoothTwoForm IHO4 HO4 :=
  SmoothForm.mpullback polarMap contMDiff_polarMap canonicalSymplecticR4.constSmooth

/-- Pullback definition of `hoSymplecticForm`. -/
theorem hoSymplecticForm_def :
    hoSymplecticForm =
      SmoothForm.mpullback polarMap contMDiff_polarMap canonicalSymplecticR4.constSmooth := by rfl

/-- **Explicit polar coordinate formula for `ω_Q`** (`ex:STQho`):
`ω_Q = cos(θ - θ') dr ∧ dr' + r' sin(θ - θ') dr ∧ dθ' - r sin(θ - θ') dθ ∧ dr'`
`+ r r' cos(θ - θ') dθ ∧ dθ'`. -/
theorem eval₂_hoSymplecticForm (p : HO4) (v w : TangentSpace IHO4 p) :
    hoSymplecticForm.eval₂ p v w =
      Real.cos (p.2.1 - p.2.2.2) *
        ((ho4TangentCoords v).1 * (ho4TangentCoords w).2.2.1 -
         (ho4TangentCoords w).1 * (ho4TangentCoords v).2.2.1) +
      p.2.2.1.val * Real.sin (p.2.1 - p.2.2.2) *
        ((ho4TangentCoords v).1 * (ho4TangentCoords w).2.2.2 -
         (ho4TangentCoords w).1 * (ho4TangentCoords v).2.2.2) -
      p.1.val * Real.sin (p.2.1 - p.2.2.2) *
        ((ho4TangentCoords v).2.1 * (ho4TangentCoords w).2.2.1 -
         (ho4TangentCoords w).2.1 * (ho4TangentCoords v).2.2.1) +
      p.1.val * p.2.2.1.val * Real.cos (p.2.1 - p.2.2.2) *
        ((ho4TangentCoords v).2.1 * (ho4TangentCoords w).2.2.2 -
         (ho4TangentCoords w).2.1 * (ho4TangentCoords v).2.2.2) := by
  rw [hoSymplecticForm_def, SmoothForm.eval₂_mpullback,
    canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq,
    mvfderiv_polarMap, mvfderiv_polarMap, canonicalSymplecticR4_apply,
    Real.cos_sub, Real.sin_sub]; ring

/-- `hoSymplecticForm` is closed (`dω_Q = 0`). -/
theorem isClosed_hoSymplecticForm : hoSymplecticForm.IsClosed :=
  (SymplecticForm.isClosed_constSmooth canonicalSymplecticR4).mpullback polarMap contMDiff_polarMap

/-- `hoSymplecticForm` is fiberwise nondegenerate on `HO4` (since `r > 0` and `r' > 0`). -/
theorem isNondegenerate_hoSymplecticForm : hoSymplecticForm.IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro p v hv
  set c := Real.cos (p.2.1 - p.2.2.2); set s := Real.sin (p.2.1 - p.2.2.2)
  have hr : p.1.val ≠ 0 := p.1.pos.ne'; have hr' : p.2.2.1.val ≠ 0 := p.2.2.1.pos.ne'
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have h1 := hv (ho4Basis₁ p); have h2 := hv (ho4Basis₂ p)
  have h3 := hv (ho4Basis₃ p); have h4 := hv (ho4Basis₄ p)
  rw [eval₂_hoSymplecticForm] at h1 h2 h3 h4
  simp only [ho4TangentCoords_basis₁, ho4TangentCoords_basis₂,
    ho4TangentCoords_basis₃, ho4TangentCoords_basis₄] at h1 h2 h3 h4
  set u : ℝ × ℝ × ℝ × ℝ := ho4TangentCoords v
  have hv1 : u.1 = 0 := by
    have k : (c ^ 2 + s ^ 2) * u.1 * p.2.2.1.val = 0 := by
      linear_combination p.2.2.1.val * c * h3 + s * h4
    rw [hcs, one_mul] at k; exact (mul_eq_zero.mp k).resolve_right hr'
  have hv2 : u.2.1 = 0 := by
    have k : p.1.val * p.2.2.1.val * (c ^ 2 + s ^ 2) * u.2.1 = 0 := by
      linear_combination -p.2.2.1.val * s * h3 + c * h4
    rw [hcs, mul_one] at k; exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero hr hr')
  have hv3 : u.2.2.1 = 0 := by
    have k : p.1.val * (c ^ 2 + s ^ 2) * u.2.2.1 = 0 := by
      linear_combination -p.1.val * c * h1 + s * h2
    rw [hcs, mul_one] at k; exact (mul_eq_zero.mp k).resolve_left hr
  have hv4 : u.2.2.2 = 0 := by
    have k : p.1.val * p.2.2.1.val * (c ^ 2 + s ^ 2) * u.2.2.2 = 0 := by
      linear_combination -p.1.val * s * h1 - c * h2
    rw [hcs, mul_one] at k; exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero hr hr')
  apply (ho4TangentEquiv p).injective; rw [map_zero]
  exact Prod.ext hv1 (Prod.ext hv2 (Prod.ext hv3 hv4))

/-- **`hoSymplecticForm` is a smooth symplectic form on `HO4`** (`ex:STQho`). -/
theorem isSymplectic_hoSymplecticForm : hoSymplecticForm.IsSymplectic :=
  ⟨isClosed_hoSymplecticForm, isNondegenerate_hoSymplecticForm⟩

/-- **2D harmonic oscillator Hamiltonian `H(r, θ, r', θ') = (r² + r'²) / 2`** (`\label{eq:Hho}`). -/
def hoHamiltonian : C^∞⟮IHO4, HO4; ℝ⟯ :=
  ⟨fun p ↦ (p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2,
    ((contMDiff_ho4_r.pow 2).add (contMDiff_ho4_r'.pow 2)).div_const 2⟩

/-- Pointwise evaluation of `hoHamiltonian`. -/
@[simp] theorem hoHamiltonian_apply (p : HO4) :
    hoHamiltonian p = (p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2 := by rfl

private theorem mvfderiv_hoHamiltonian (p : HO4) (v : TangentSpace IHO4 p) :
    mvfderiv IHO4 hoHamiltonian p v =
      p.1.val * (ho4TangentCoords v).1 + p.2.2.1.val * (ho4TangentCoords v).2.2.1 := by
  have heq : (hoHamiltonian : HO4 → ℝ) =
      (2⁻¹ : ℝ) • ((fun q : HO4 ↦ q.1.val ^ 2) + (fun q : HO4 ↦ q.2.2.1.val ^ 2)) := by
    funext q; simp [Pi.add_apply]; ring
  rw [heq, mvfderiv_const_smul_field, smul_apply,
    mvfderiv_add ((contMDiff_ho4_r.pow 2).mdifferentiable (by simp) p)
      ((contMDiff_ho4_r'.pow 2).mdifferentiable (by simp) p),
    add_apply,
    mvfderiv_real_comp (g := fun x : ℝ ↦ x ^ 2) (f := fun q : HO4 ↦ q.1.val)
      (hasDerivAt_pow 2 p.1.val) (contMDiff_ho4_r.mdifferentiable (by simp) p) v,
    mvfderiv_real_comp (g := fun x : ℝ ↦ x ^ 2) (f := fun q : HO4 ↦ q.2.2.1.val)
      (hasDerivAt_pow 2 p.2.2.1.val) (contMDiff_ho4_r'.mdifferentiable (by simp) p) v,
    mvfderiv_ho4_coord₁, mvfderiv_ho4_coord₃]
  simp only [smul_eq_mul]; ring

/-- **Exact formula for `hoSymplecticForm.hamiltonianVectorField`** (`\label{wP}`;
`ι_{X_F} ω_Q = +dF` has opposite sign to the paper's `ι_{X_F} ω_Q = -dF`). -/
theorem hamiltonianVectorField_hoSymplecticForm_apply (F : C^∞⟮IHO4, HO4; ℝ⟯) (p : HO4) :
    hoSymplecticForm.hamiltonianVectorField F p =
      (Real.cos (p.2.1 - p.2.2.2) * mvfderiv IHO4 F p (ho4Basis₃ p) +
         Real.sin (p.2.1 - p.2.2.2) / p.2.2.1.val * mvfderiv IHO4 F p (ho4Basis₄ p)) •
        ho4Basis₁ p +
      (-(Real.sin (p.2.1 - p.2.2.2) / p.1.val) * mvfderiv IHO4 F p (ho4Basis₃ p) +
         Real.cos (p.2.1 - p.2.2.2) / (p.1.val * p.2.2.1.val) *
           mvfderiv IHO4 F p (ho4Basis₄ p)) •
        ho4Basis₂ p +
      (-Real.cos (p.2.1 - p.2.2.2) * mvfderiv IHO4 F p (ho4Basis₁ p) +
         Real.sin (p.2.1 - p.2.2.2) / p.1.val * mvfderiv IHO4 F p (ho4Basis₂ p)) •
        ho4Basis₃ p +
      (-(Real.sin (p.2.1 - p.2.2.2) / p.2.2.1.val) * mvfderiv IHO4 F p (ho4Basis₁ p) -
         Real.cos (p.2.1 - p.2.2.2) / (p.1.val * p.2.2.1.val) *
           mvfderiv IHO4 F p (ho4Basis₂ p)) •
        ho4Basis₄ p := by
  symm
  refine (isNondegenerate_hoSymplecticForm.isInvertible_flat p).injective
    (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [isNondegenerate_hoSymplecticForm.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply,
    eval₂_hoSymplecticForm]
  conv_rhs => rw [ho4Tangent_decomp w]
  simp only [map_add, ContinuousLinearMap.map_smul, smul_eq_mul, ho4TangentCoords_add,
    ho4TangentCoords_smul, ho4TangentCoords_basis₁, ho4TangentCoords_basis₂,
    ho4TangentCoords_basis₃, ho4TangentCoords_basis₄, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, mul_zero, add_zero, zero_add, mul_one]
  have hr : p.1.val ≠ 0 := p.1.pos.ne'; have hr' : p.2.2.1.val ≠ 0 := p.2.2.1.pos.ne'
  have hcs : Real.cos (p.2.1 - p.2.2.2) ^ 2 + Real.sin (p.2.1 - p.2.2.2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  field_simp [hr, hr']
  linear_combination
    ((ho4TangentCoords w).1 * p.1.val * p.2.2.1.val * mvfderiv IHO4 F p (ho4Basis₁ p) +
     (ho4TangentCoords w).2.1 * p.1.val * p.2.2.1.val * mvfderiv IHO4 F p (ho4Basis₂ p) +
     (ho4TangentCoords w).2.2.1 * p.1.val * p.2.2.1.val * mvfderiv IHO4 F p (ho4Basis₃ p) +
     (ho4TangentCoords w).2.2.2 * p.1.val * p.2.2.1.val * mvfderiv IHO4 F p (ho4Basis₄ p)) * hcs

/-- **2D harmonic oscillator Hamiltonian vector field `X_H^{ω_Q}`** (`ex:STQho`; exact negative
of the paper's convention since `ι_{X_H} ω_Q = +dH` vs `ι_{X_H} ω_Q = -dH`). -/
theorem hamiltonianVectorField_hoHamiltonian (p : HO4) :
    hoSymplecticForm.hamiltonianVectorField hoHamiltonian p =
      (p.2.2.1.val * Real.cos (p.2.1 - p.2.2.2)) • ho4Basis₁ p -
      (p.2.2.1.val * Real.sin (p.2.1 - p.2.2.2) / p.1.val) • ho4Basis₂ p -
      (p.1.val * Real.cos (p.2.1 - p.2.2.2)) • ho4Basis₃ p -
      (p.1.val * Real.sin (p.2.1 - p.2.2.2) / p.2.2.1.val) • ho4Basis₄ p := by
  rw [hamiltonianVectorField_hoSymplecticForm_apply, mvfderiv_hoHamiltonian, mvfderiv_hoHamiltonian,
    mvfderiv_hoHamiltonian, mvfderiv_hoHamiltonian]
  apply (ho4TangentEquiv p).injective; change ho4TangentCoords _ = ho4TangentCoords _
  ext <;> simp <;> ring

/-- Coordinate tuple of `hoSymplecticForm.hamiltonianVectorField hoHamiltonian p` on `HO4`. -/
theorem ho4TangentCoords_hamiltonianVectorField_hoHamiltonian (p : HO4) :
    ho4TangentCoords (hoSymplecticForm.hamiltonianVectorField hoHamiltonian p) =
      (p.2.2.1.val * Real.cos (p.2.1 - p.2.2.2),
       -(p.2.2.1.val * Real.sin (p.2.1 - p.2.2.2) / p.1.val),
       -(p.1.val * Real.cos (p.2.1 - p.2.2.2)),
       -(p.1.val * Real.sin (p.2.1 - p.2.2.2) / p.2.2.1.val)) := by
  rw [hamiltonianVectorField_hoHamiltonian]; ext <;> simp

/-- **Explicit symplectic Poisson bracket on `HO4`** (`ex:STQho`, `\label{wP}`; negated relative
to `\label{wP}` due to `ι_{X_F} ω_Q = +dF`). -/
theorem symplecticPoissonBracket_hoSymplecticForm_apply (F G : C^∞⟮IHO4, HO4; ℝ⟯) (p : HO4) :
    SmoothTwoForm.symplecticPoissonBracket hoSymplecticForm isNondegenerate_hoSymplecticForm
        F G p =
      Real.cos (p.2.1 - p.2.2.2) *
        (mvfderiv IHO4 F p (ho4Basis₁ p) * mvfderiv IHO4 G p (ho4Basis₃ p) -
         mvfderiv IHO4 F p (ho4Basis₃ p) * mvfderiv IHO4 G p (ho4Basis₁ p)) +
      (Real.sin (p.2.1 - p.2.2.2) / p.2.2.1.val) *
        (mvfderiv IHO4 F p (ho4Basis₁ p) * mvfderiv IHO4 G p (ho4Basis₄ p) -
         mvfderiv IHO4 F p (ho4Basis₄ p) * mvfderiv IHO4 G p (ho4Basis₁ p)) -
      (Real.sin (p.2.1 - p.2.2.2) / p.1.val) *
        (mvfderiv IHO4 F p (ho4Basis₂ p) * mvfderiv IHO4 G p (ho4Basis₃ p) -
         mvfderiv IHO4 F p (ho4Basis₃ p) * mvfderiv IHO4 G p (ho4Basis₂ p)) +
      (Real.cos (p.2.1 - p.2.2.2) / (p.1.val * p.2.2.1.val)) *
        (mvfderiv IHO4 F p (ho4Basis₂ p) * mvfderiv IHO4 G p (ho4Basis₄ p) -
         mvfderiv IHO4 F p (ho4Basis₄ p) * mvfderiv IHO4 G p (ho4Basis₂ p)) := by
  rw [SmoothTwoForm.symplecticPoissonBracket_apply,
    isNondegenerate_hoSymplecticForm.poissonBracket_eq_mvfderiv,
    hamiltonianVectorField_hoSymplecticForm_apply]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-! ### 3. Scaling & rotational symmetries and double quotient diagram -/

/-- Smooth square-root homomorphism `s ↦ √s` on `PosRealGroup`. -/
def PosRealGroup.sqrtHom : PosRealGroup →* PosRealGroup where
  toFun s := ⟨Real.sqrt s.val, Real.sqrt_pos.mpr s.pos⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; exact Real.sqrt_mul a.pos.le b.val

/-- Underlying real value of `PosRealGroup.sqrtHom s`. -/
@[simp] theorem PosRealGroup.val_sqrtHom (s : PosRealGroup) :
    (PosRealGroup.sqrtHom s).val = Real.sqrt s.val := by rfl

/-- Smoothness of `PosRealGroup.sqrtHom`. -/
theorem PosRealGroup.contMDiff_sqrtHom : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ PosRealGroup.sqrtHom := by
  apply ContMDiff.of_comp_isOpenEmbedding PosRealGroup.isOpenEmbedding_val
  intro s
  exact (((contDiffAt_id (x := s.val)).sqrt s.pos.ne').contMDiffAt).comp s
    (PosRealGroup.contMDiff_val s)

private theorem posReal_sqrt_sq_self (x : PosRealGroup) : PosRealGroup.sqrtHom (x * x) = x := by
  ext; exact Real.sqrt_mul_self x.pos.le

private theorem posReal_sqrt_div_sq_mul (x y : PosRealGroup) :
    PosRealGroup.sqrtHom ((y * x⁻¹) * (y * x⁻¹)) * x = y := by
  rw [posReal_sqrt_sq_self, mul_assoc, inv_mul_cancel, mul_one]

/-- `PosRealGroup` scaling action `s • (r, θ, r', θ') = (√s * r, θ, √s * r', θ')` on `HO4`. -/
instance instMulActionPosRealHO4 : MulAction PosRealGroup HO4 where
  smul s p := (PosRealGroup.sqrtHom s * p.1, p.2.1, PosRealGroup.sqrtHom s * p.2.2.1, p.2.2.2)
  one_smul p := by obtain ⟨r, θ, r', θ'⟩ := p; simp [HSMul.hSMul]
  mul_smul a b p := by obtain ⟨r, θ, r', θ'⟩ := p; simp [HSMul.hSMul, map_mul, mul_assoc]

/-- Coordinate formula for the `PosRealGroup` scaling action on `HO4`. -/
@[simp] theorem posReal_smul_ho4 (s : PosRealGroup) (p : HO4) :
    s • p = (PosRealGroup.sqrtHom s * p.1, p.2.1, PosRealGroup.sqrtHom s * p.2.2.1, p.2.2.2) := by
  rfl

instance instContMDiffSMulPosRealHO4 : ContMDiffSMul 𝓘(ℝ, ℝ) IHO4 ∞ PosRealGroup HO4 where
  contMDiff_smul :=
    have hsq := PosRealGroup.contMDiff_sqrtHom.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := IHO4))
    (ContMDiff.mul hsq (contMDiff_fst.comp contMDiff_snd)).prodMk
      ((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).prodMk
        ((ContMDiff.mul hsq
          (contMDiff_fst.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))).prodMk
          (contMDiff_snd.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))))

instance instContMDiffConstSMulPosRealHO4 : ContMDiffConstSMul IHO4 ∞ PosRealGroup HO4 where
  contMDiff_const_smul s := ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s

/-- `PosRealGroup` scaling action `s • (r, r', α) = (√s * r, √s * r', α)` on `HOP`. -/
instance instMulActionPosRealHOP : MulAction PosRealGroup HOP where
  smul s p := (PosRealGroup.sqrtHom s * p.1, PosRealGroup.sqrtHom s * p.2.1, p.2.2)
  one_smul p := by obtain ⟨r, r', α⟩ := p; simp [HSMul.hSMul]
  mul_smul a b p := by obtain ⟨r, r', α⟩ := p; simp [HSMul.hSMul, map_mul, mul_assoc]

/-- Coordinate formula for the `PosRealGroup` scaling action on `HOP`. -/
@[simp] theorem posReal_smul_hop (s : PosRealGroup) (p : HOP) :
    s • p = (PosRealGroup.sqrtHom s * p.1, PosRealGroup.sqrtHom s * p.2.1, p.2.2) := by
  rfl

instance instContMDiffSMulPosRealHOP : ContMDiffSMul 𝓘(ℝ, ℝ) IHO3 ∞ PosRealGroup HOP where
  contMDiff_smul :=
    have hsq := PosRealGroup.contMDiff_sqrtHom.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := IHO3))
    (ContMDiff.mul hsq (contMDiff_fst.comp contMDiff_snd)).prodMk
      ((ContMDiff.mul hsq (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))

instance instContMDiffConstSMulPosRealHOP : ContMDiffConstSMul IHO3 ∞ PosRealGroup HOP where
  contMDiff_const_smul s := ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) s

/-- Smooth 1D rotational Lie group `RotGroup` (`ℝ` under angle translation, lifting `S¹` to the
universal cover `(θ, θ') ∈ ℝ × ℝ` with generator `ξ_S = ∂_θ + ∂_{θ'}`). -/
@[ext]
structure RotGroup where
  /-- Underlying rotation angle in `ℝ`. -/
  val : ℝ

namespace RotGroup

instance instCommGroup : CommGroup RotGroup where
  mul a b := ⟨a.val + b.val⟩
  one := ⟨0⟩
  inv a := ⟨-a.val⟩
  mul_assoc a b c := RotGroup.ext (add_assoc a.val b.val c.val)
  one_mul a := RotGroup.ext (zero_add a.val)
  mul_one a := RotGroup.ext (add_zero a.val)
  inv_mul_cancel a := RotGroup.ext (neg_add_cancel a.val)
  mul_comm a b := RotGroup.ext (add_comm a.val b.val)

/-- Angle of the identity element in `RotGroup`. -/
@[simp] theorem val_one : (1 : RotGroup).val = 0 := by rfl
/-- Angle of a product in `RotGroup`. -/
@[simp] theorem val_mul (a b : RotGroup) : (a * b).val = a.val + b.val := by rfl
/-- Angle of an inverse in `RotGroup`. -/
@[simp] theorem val_inv (a : RotGroup) : a⁻¹.val = -a.val := by rfl

instance instTopologicalSpace : TopologicalSpace RotGroup :=
  TopologicalSpace.induced RotGroup.val inferInstance

private def homeoReal : RotGroup ≃ₜ ℝ where
  toFun := RotGroup.val
  invFun t := ⟨t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- `RotGroup.val` is an open embedding into `ℝ`. -/
theorem isOpenEmbedding_val : Topology.IsOpenEmbedding RotGroup.val :=
  homeoReal.isOpenEmbedding

instance instChartedSpace : ChartedSpace ℝ RotGroup := isOpenEmbedding_val.singletonChartedSpace
instance instIsManifold : IsManifold 𝓘(ℝ, ℝ) ∞ RotGroup := isOpenEmbedding_val.isManifold_singleton
instance instT2Space : T2Space RotGroup := isOpenEmbedding_val.t2Space

/-- Smoothness of `RotGroup.val`. -/
theorem contMDiff_val : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ RotGroup.val :=
  contMDiff_isOpenEmbedding isOpenEmbedding_val

/-- Smoothness of `RotGroup.mk`. -/
theorem contMDiff_mk : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ (⟨t⟩ : RotGroup)) :=
  ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val contMDiff_id

instance instLieGroup : LieGroup 𝓘(ℝ, ℝ) ∞ RotGroup where
  contMDiff_mul := ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val
    ((contMDiff_val.comp contMDiff_fst).add (contMDiff_val.comp contMDiff_snd))
  contMDiff_inv := ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_val contMDiff_val.neg

end RotGroup

/-- Standard rotational symmetry `g • (r, θ, r', θ') = (r, θ + g, r', θ' + g)` on `HO4`. -/
instance instMulActionRotHO4 : MulAction RotGroup HO4 where
  smul g p := (p.1, p.2.1 + g.val, p.2.2.1, p.2.2.2 + g.val)
  one_smul p := by obtain ⟨r, θ, r', θ'⟩ := p; simp [HSMul.hSMul]
  mul_smul a b p := by
    obtain ⟨r, θ, r', θ'⟩ := p; simp only [HSMul.hSMul, RotGroup.val_mul]; ext <;> simp <;> ring

/-- Coordinate formula for the `RotGroup` action on `HO4`. -/
@[simp] theorem rot_smul_ho4 (g : RotGroup) (p : HO4) :
    g • p = (p.1, p.2.1 + g.val, p.2.2.1, p.2.2.2 + g.val) := by rfl

instance instContMDiffSMulRotHO4 : ContMDiffSMul 𝓘(ℝ, ℝ) IHO4 ∞ RotGroup HO4 where
  contMDiff_smul :=
    have hg := RotGroup.contMDiff_val.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := IHO4))
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).add hg).prodMk
        ((contMDiff_fst.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))).prodMk
          ((contMDiff_snd.comp (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))).add hg)))

instance instContMDiffConstSMulRotHO4 : ContMDiffConstSMul IHO4 ∞ RotGroup HO4 where
  contMDiff_const_smul g := ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) g

/-- Commutativity of rotational and scaling symmetries on `HO4`. -/
instance instSMulCommClassRotPosRealHO4 : SMulCommClass RotGroup PosRealGroup HO4 where
  smul_comm _ _ _ := rfl

/-- Induced rotational action `g • (ρ', θ, θ') = (ρ', θ + g, θ' + g)` on `HOC`. -/
instance instMulActionRotHOC : MulAction RotGroup HOC where
  smul g c := (c.1, c.2.1 + g.val, c.2.2 + g.val)
  one_smul c := by obtain ⟨ρ', θ, θ'⟩ := c; simp [HSMul.hSMul]
  mul_smul a b c := by
    obtain ⟨ρ', θ, θ'⟩ := c; simp only [HSMul.hSMul, RotGroup.val_mul]; ext <;> simp <;> ring

/-- Coordinate formula for the `RotGroup` action on `HOC`. -/
@[simp] theorem rot_smul_hoc (g : RotGroup) (c : HOC) :
    g • c = (c.1, c.2.1 + g.val, c.2.2 + g.val) := by rfl

instance instContMDiffSMulRotHOC : ContMDiffSMul 𝓘(ℝ, ℝ) IHO3 ∞ RotGroup HOC where
  contMDiff_smul :=
    have hg := RotGroup.contMDiff_val.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := IHO3))
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).add hg).prodMk
        ((contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)).add hg))

instance instContMDiffConstSMulRotHOC : ContMDiffConstSMul IHO3 ∞ RotGroup HOC where
  contMDiff_const_smul g := ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) g

/-- Smooth principal quotient `hoStdQuotient : HO4 → HOP` (`(r, θ, r', θ') ↦ (r, r', θ - θ')`,
`ex:2dho1`). -/
def hoStdQuotient : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) RotGroup IHO4 HO4 IHO3 HOP where
  proj p := (p.1, p.2.2.1, p.2.1 - p.2.2.2)
  contMDiff_proj :=
    contMDiff_fst.prodMk
      ((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).prodMk
        (contMDiff_ho4_θ.sub contMDiff_ho4_θ'))
  surjective_proj q := ⟨(q.1, q.2.2, q.2.1, 0), by simp⟩
  proj_smul g p := by ext <;> simp
  exists_smul_eq {x y} h := by
    refine ⟨⟨y.2.2.2 - x.2.2.2⟩, ?_⟩
    have h1 : x.1 = y.1 := (Prod.mk.inj h).1
    have h2 : x.2.2.1 = y.2.2.1 := (Prod.mk.inj (Prod.mk.inj h).2).1
    have h3 : x.2.1 - x.2.2.2 = y.2.1 - y.2.2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
    ext
    · exact congrArg PosRealGroup.val h1
    · rw [rot_smul_ho4]; linarith
    · exact congrArg PosRealGroup.val h2
    · rw [rot_smul_ho4]; ring
  smul_injective {g₁ g₂ x} h := by
    have h4 : x.2.2.2 + g₁.val = x.2.2.2 + g₂.val := congrArg (fun z : HO4 ↦ z.2.2.2) h
    exact RotGroup.ext (by linarith)
  exists_local_section _ :=
    ⟨Set.univ, fun q ↦ (q.1, q.2.2, q.2.1, 0), isOpen_univ, mem_univ _,
      (contMDiff_fst.prodMk ((contMDiff_snd.comp contMDiff_snd).prodMk
        ((contMDiff_fst.comp contMDiff_snd).prodMk contMDiff_const))).contMDiffOn,
      fun q _ ↦ by simp,
      fun p ↦ ⟨p.2.2.2⟩, (RotGroup.contMDiff_mk.comp contMDiff_ho4_θ').contMDiffOn,
      fun p _ ↦ by ext <;> simp⟩

/-- Pointwise formula for `hoStdQuotient.proj`. -/
@[simp] theorem hoStdQuotient_proj (p : HO4) :
    hoStdQuotient.proj p = (p.1, p.2.2.1, p.2.1 - p.2.2.2) := by rfl

/-- Unapplied function identity for `hoStdQuotient.proj`. -/
theorem hoStdQuotient_proj_def :
    hoStdQuotient.proj = fun p : HO4 ↦ (p.1, p.2.2.1, p.2.1 - p.2.2.2) := by rfl

/-- Smooth principal quotient `hoScaleQuotient : HO4 → HOC` (`(r, θ, r', θ') ↦ (r'/r, θ, θ')`,
`ex:STQho`). -/
def hoScaleQuotient : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IHO4 HO4 IHO3 HOC where
  proj p := (p.2.2.1 * p.1⁻¹, p.2.1, p.2.2.2)
  contMDiff_proj :=
    (ContMDiff.mul (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd))
      contMDiff_fst.inv).prodMk (contMDiff_ho4_θ.prodMk contMDiff_ho4_θ')
  surjective_proj c := ⟨(1, c.2.1, c.1, c.2.2), by simp⟩
  proj_smul s p := by
    ext
    · simp only [posReal_smul_ho4, PosRealGroup.val_mul, PosRealGroup.val_inv,
        PosRealGroup.val_sqrtHom]
      field_simp [(Real.sqrt_pos.mpr s.pos).ne']
    · rfl
    · rfl
  exists_smul_eq {x y} h := by
    refine ⟨(y.1 * x.1⁻¹) * (y.1 * x.1⁻¹), ?_⟩
    have h1 : y.2.2.1 * y.1⁻¹ = x.2.2.1 * x.1⁻¹ := (Prod.mk.inj h.symm).1
    have h2 : x.2.1 = y.2.1 := (Prod.mk.inj (Prod.mk.inj h).2).1
    have h3 : x.2.2.2 = y.2.2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
    have h3' : PosRealGroup.sqrtHom ((y.1 * x.1⁻¹) * (y.1 * x.1⁻¹)) * x.2.2.1 = y.2.2.1 := by
      rw [posReal_sqrt_sq_self, mul_comm (y.1 * x.1⁻¹), mul_left_comm x.2.2.1, ← h1,
        mul_comm y.2.2.1, mul_inv_cancel_left]
    exact Prod.ext (posReal_sqrt_div_sq_mul x.1 y.1) (Prod.ext h2 (Prod.ext h3' h3))
  smul_injective {s₁ s₂ x} h := by
    have h1 : Real.sqrt s₁.val * x.1.val = Real.sqrt s₂.val * x.1.val :=
      congrArg (fun z : HO4 ↦ z.1.val) h
    have hsq : Real.sqrt s₁.val = Real.sqrt s₂.val := mul_right_cancel₀ x.1.pos.ne' h1
    ext; rw [← Real.mul_self_sqrt s₁.pos.le, ← Real.mul_self_sqrt s₂.pos.le, hsq]
  exists_local_section _ :=
    ⟨Set.univ, fun c ↦ (1, c.2.1, c.1, c.2.2), isOpen_univ, mem_univ _,
      (contMDiff_const.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))).contMDiffOn,
      fun c _ ↦ by simp,
      fun p ↦ p.1 * p.1, (ContMDiff.mul contMDiff_fst contMDiff_fst).contMDiffOn,
      fun p _ ↦ by
        simp only [posReal_smul_ho4, posReal_sqrt_sq_self, mul_one, mul_comm p.2.2.1,
          mul_inv_cancel_left]⟩

/-- Pointwise formula for `hoScaleQuotient.proj`. -/
@[simp] theorem hoScaleQuotient_proj (p : HO4) :
    hoScaleQuotient.proj p = (p.2.2.1 * p.1⁻¹, p.2.1, p.2.2.2) := by rfl

/-- Unapplied function identity for `hoScaleQuotient.proj`. -/
theorem hoScaleQuotient_proj_def :
    hoScaleQuotient.proj = fun p : HO4 ↦ (p.2.2.1 * p.1⁻¹, p.2.1, p.2.2.2) := by rfl

/-- Smooth principal quotient `hoScaleQuotientP : HOP → HOK` (`(r, r', α) ↦ (r'/r, α)`,
`ex:2dho1`). -/
def hoScaleQuotientP : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) PosRealGroup IHO3 HOP IHO2 HOK where
  proj p := (p.2.1 * p.1⁻¹, p.2.2)
  contMDiff_proj :=
    (ContMDiff.mul (contMDiff_fst.comp contMDiff_snd) contMDiff_fst.inv).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  surjective_proj k := ⟨(1, k.1, k.2), by simp⟩
  proj_smul s p := by
    ext
    · simp only [posReal_smul_hop, PosRealGroup.val_mul, PosRealGroup.val_inv,
        PosRealGroup.val_sqrtHom]
      field_simp [(Real.sqrt_pos.mpr s.pos).ne']
    · rfl
  exists_smul_eq {x y} h := by
    refine ⟨(y.1 * x.1⁻¹) * (y.1 * x.1⁻¹), ?_⟩
    have h1 : y.2.1 * y.1⁻¹ = x.2.1 * x.1⁻¹ := (Prod.mk.inj h.symm).1
    have h2 : x.2.2 = y.2.2 := (Prod.mk.inj h).2
    have h2' : PosRealGroup.sqrtHom ((y.1 * x.1⁻¹) * (y.1 * x.1⁻¹)) * x.2.1 = y.2.1 := by
      rw [posReal_sqrt_sq_self, mul_comm (y.1 * x.1⁻¹), mul_left_comm x.2.1, ← h1,
        mul_comm y.2.1, mul_inv_cancel_left]
    exact Prod.ext (posReal_sqrt_div_sq_mul x.1 y.1) (Prod.ext h2' h2)
  smul_injective {s₁ s₂ x} h := by
    have h1 : Real.sqrt s₁.val * x.1.val = Real.sqrt s₂.val * x.1.val :=
      congrArg (fun z : HOP ↦ z.1.val) h
    have hsq : Real.sqrt s₁.val = Real.sqrt s₂.val := mul_right_cancel₀ x.1.pos.ne' h1
    ext; rw [← Real.mul_self_sqrt s₁.pos.le, ← Real.mul_self_sqrt s₂.pos.le, hsq]
  exists_local_section _ :=
    ⟨Set.univ, fun k ↦ (1, k.1, k.2), isOpen_univ, mem_univ _,
      (contMDiff_const.prodMk (contMDiff_fst.prodMk contMDiff_snd)).contMDiffOn,
      fun k _ ↦ by simp,
      fun p ↦ p.1 * p.1, (ContMDiff.mul contMDiff_fst contMDiff_fst).contMDiffOn,
      fun p _ ↦ by
        simp only [posReal_smul_hop, posReal_sqrt_sq_self, mul_one, mul_comm p.2.1,
          mul_inv_cancel_left]⟩

/-- Pointwise formula for `hoScaleQuotientP.proj`. -/
@[simp] theorem hoScaleQuotientP_proj (p : HOP) :
    hoScaleQuotientP.proj p = (p.2.1 * p.1⁻¹, p.2.2) := by rfl

/-- Unapplied function identity for `hoScaleQuotientP.proj`. -/
theorem hoScaleQuotientP_proj_def :
    hoScaleQuotientP.proj = fun p : HOP ↦ (p.2.1 * p.1⁻¹, p.2.2) := by rfl

/-- Smooth principal quotient `hoStdQuotientC : HOC → HOK` (`(ρ', θ, θ') ↦ (ρ', θ - θ')`,
`ex:2dho2`). -/
def hoStdQuotientC : SmoothPrincipalQuotient 𝓘(ℝ, ℝ) RotGroup IHO3 HOC IHO2 HOK where
  proj c := (c.1, c.2.1 - c.2.2)
  contMDiff_proj :=
    contMDiff_fst.prodMk
      ((contMDiff_fst.comp contMDiff_snd).sub (contMDiff_snd.comp contMDiff_snd))
  surjective_proj k := ⟨(k.1, k.2, 0), by simp⟩
  proj_smul g c := by ext <;> simp
  exists_smul_eq {x y} h := by
    refine ⟨⟨y.2.2 - x.2.2⟩, ?_⟩
    have h1 : x.1 = y.1 := (Prod.mk.inj h).1
    have h2 : x.2.1 - x.2.2 = y.2.1 - y.2.2 := (Prod.mk.inj h).2
    ext
    · exact congrArg PosRealGroup.val h1
    · rw [rot_smul_hoc]; linarith
    · rw [rot_smul_hoc]; ring
  smul_injective {g₁ g₂ x} h := by
    have h3 : x.2.2 + g₁.val = x.2.2 + g₂.val := congrArg (fun c : HOC ↦ c.2.2) h
    exact RotGroup.ext (by linarith)
  exists_local_section _ :=
    ⟨Set.univ, fun k ↦ (k.1, k.2, 0), isOpen_univ, mem_univ _,
      (contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)).contMDiffOn,
      fun k _ ↦ by simp,
      fun c ↦ ⟨c.2.2⟩,
      (RotGroup.contMDiff_mk.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffOn,
      fun c _ ↦ by ext <;> simp⟩

/-- Pointwise formula for `hoStdQuotientC.proj`. -/
@[simp] theorem hoStdQuotientC_proj (c : HOC) :
    hoStdQuotientC.proj c = (c.1, c.2.1 - c.2.2) := by rfl

/-- Unapplied function identity for `hoStdQuotientC.proj`. -/
theorem hoStdQuotientC_proj_def :
    hoStdQuotientC.proj = fun c : HOC ↦ (c.1, c.2.1 - c.2.2) := by rfl

private theorem polarMap_posReal_smul (s : PosRealGroup) (p : HO4) :
    polarMap (s • p) = Real.sqrt s.val • polarMap p := by
  ext <;> simp [polarMap, polarPair, mul_assoc]

private theorem polarMap_rot_smul (g : RotGroup) (p : HO4) :
    polarMap (g • p) =
      ((Real.cos g.val * (polarMap p).1.1 - Real.sin g.val * (polarMap p).1.2,
        Real.sin g.val * (polarMap p).1.1 + Real.cos g.val * (polarMap p).1.2),
       (Real.cos g.val * (polarMap p).2.1 - Real.sin g.val * (polarMap p).2.2,
        Real.sin g.val * (polarMap p).2.1 + Real.cos g.val * (polarMap p).2.2)) := by
  ext <;> simp [polarMap, polarPair, Real.cos_add, Real.sin_add] <;> ring

private theorem mpullback_polarMap_linear {φ : HO4 → HO4} (hφ : ContMDiff IHO4 IHO4 ∞ φ)
    (L : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ))
    (hcomp : polarMap ∘ φ = L ∘ polarMap) (p : HO4) (v w : TangentSpace IHO4 p) :
    (SmoothForm.mpullback φ hφ hoSymplecticForm).eval₂ p v w =
      canonicalSymplecticR4 (L (mvfderiv IHO4 polarMap p v))
        (L (mvfderiv IHO4 polarMap p w)) := by
  rw [SmoothForm.eval₂_mpullback, hoSymplecticForm_def, SmoothForm.eval₂_mpullback,
    canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq]
  have h1 := (mvfderiv_comp_apply p ((contMDiff_polarMap (φ p)).mdifferentiableAt (by simp))
    ((hφ p).mdifferentiableAt (by simp)) v).symm
  have h2 := (mvfderiv_comp_apply p ((contMDiff_polarMap (φ p)).mdifferentiableAt (by simp))
    ((hφ p).mdifferentiableAt (by simp)) w).symm
  have h3 := mvfderiv_comp_apply p L.differentiable.differentiableAt.mdifferentiableAt
    ((contMDiff_polarMap p).mdifferentiableAt (by simp)) v
  have h4 := mvfderiv_comp_apply p L.differentiable.differentiableAt.mdifferentiableAt
    ((contMDiff_polarMap p).mdifferentiableAt (by simp)) w
  rw [hcomp] at h1 h2
  rw [h1, h2, h3, h4, mvfderiv_eq_fderiv, L.fderiv]; rfl

/-- **Symplectic scaling law `φ_s^* ω_Q = s • ω_Q`** (`ex:STQho`). -/
theorem mpullback_posReal_hoSymplecticForm (s : PosRealGroup) :
    SmoothForm.mpullback (fun p : HO4 ↦ s • p) (contMDiff_const_smul s) hoSymplecticForm =
      posRealCharacter.eval s • hoSymplecticForm := by
  let scaleL : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    Real.sqrt s.val • ContinuousLinearMap.id ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  apply SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
  rw [mpullback_polarMap_linear (contMDiff_const_smul s) scaleL
    (funext fun q ↦ polarMap_posReal_smul s q) p v w]
  conv_rhs => rw [SmoothBundleForm.eval₂_apply]
  change canonicalSymplecticR4 (Real.sqrt s.val • mvfderiv IHO4 polarMap p v)
      (Real.sqrt s.val • mvfderiv IHO4 polarMap p w) =
    posRealCharacter.eval s * (hoSymplecticForm.1 p) ![v, w]
  rw [posRealCharacter_eval, ← SmoothBundleForm.eval₂_apply, hoSymplecticForm_def,
    SmoothForm.eval₂_mpullback, canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq,
    canonicalSymplecticR4_apply, canonicalSymplecticR4_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hsq : Real.sqrt s.val * Real.sqrt s.val = s.val := Real.mul_self_sqrt s.pos.le
  linear_combination
    (((mvfderiv IHO4 polarMap p v).1.1 * (mvfderiv IHO4 polarMap p w).2.1 -
      (mvfderiv IHO4 polarMap p v).2.1 * (mvfderiv IHO4 polarMap p w).1.1 +
      (mvfderiv IHO4 polarMap p v).1.2 * (mvfderiv IHO4 polarMap p w).2.2 -
      (mvfderiv IHO4 polarMap p v).2.2 * (mvfderiv IHO4 polarMap p w).1.2)) * hsq

/-- **`IsSymplecticScalingAction` for the 2D harmonic oscillator** (`ex:STQho`). -/
theorem hoSymplecticScalingAction :
    IsSymplecticScalingAction hoScaleQuotient posRealCharacter hoSymplecticForm hoHamiltonian where
  isSymplectic := isSymplectic_hoSymplecticForm
  mpullback_symplectic := mpullback_posReal_hoSymplecticForm
  hamiltonian_mem := by
    rw [SmoothPrincipalQuotient.mem_homogeneousFunctions]
    intro s p
    simp only [posReal_smul_ho4, hoHamiltonian_apply, PosRealGroup.val_mul,
      PosRealGroup.val_sqrtHom, posRealCharacter_eval]
    have hsq : Real.sqrt s.val ^ 2 = s.val := Real.sq_sqrt s.pos.le
    calc ((Real.sqrt s.val * p.1.val) ^ 2 + (Real.sqrt s.val * p.2.2.1.val) ^ 2) / 2
        = Real.sqrt s.val ^ 2 * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) := by ring
      _ = s.val * ((p.1.val ^ 2 + p.2.2.1.val ^ 2) / 2) := by rw [hsq]

/-- **Rotational invariance `(Φ_g)^* ω_Q = ω_Q`** (`ex:2dho1`). -/
theorem mpullback_rot_hoSymplecticForm (g : RotGroup) :
    SmoothForm.mpullback (fun p : HO4 ↦ g • p) (contMDiff_const_smul g) hoSymplecticForm =
      hoSymplecticForm := by
  let rotBlock : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (Real.cos g.val • LinearMap.fst ℝ ℝ ℝ - Real.sin g.val • LinearMap.snd ℝ ℝ ℝ).prod
      (Real.sin g.val • LinearMap.fst ℝ ℝ ℝ + Real.cos g.val • LinearMap.snd ℝ ℝ ℝ)
  let rotL : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    LinearMap.toContinuousLinearMap (rotBlock.prodMap rotBlock)
  apply SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
  rw [mpullback_polarMap_linear (contMDiff_const_smul g) rotL
    (funext fun q ↦ polarMap_rot_smul g q) p v w,
    hoSymplecticForm_def, SmoothForm.eval₂_mpullback,
    canonicalSymplecticR4.eval₂_constSmooth_mfderiv_eq,
    canonicalSymplecticR4_apply, canonicalSymplecticR4_apply]
  set u1 := mvfderiv IHO4 polarMap p v
  set u2 := mvfderiv IHO4 polarMap p w
  simp only [rotL, rotBlock, LinearMap.coe_toContinuousLinearMap', LinearMap.prodMap_apply,
    LinearMap.prod_apply, Function.prod, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
  have hcs : Real.cos g.val ^ 2 + Real.sin g.val ^ 2 = 1 := Real.cos_sq_add_sin_sq g.val
  linear_combination
    (u1.1.1 * u2.2.1 - u1.2.1 * u2.1.1 + u1.1.2 * u2.2.2 - u1.2.2 * u2.1.2) * hcs

/-- **`CompatibleSymmetries` for the 2D harmonic oscillator** (`ex:2dho1`). -/
theorem hoCompatibleSymmetries :
    CompatibleSymmetries hoStdQuotient hoScaleQuotient posRealCharacter
      hoSymplecticForm hoHamiltonian where
  symplecticScaling := hoSymplecticScalingAction
  mpullback_std_symplectic := mpullback_rot_hoSymplecticForm
  hamiltonian_std_invariant _ _ := rfl
  smul_comm _ _ _ := rfl

/-- **`CommutingDoubleQuotient` for the 2D harmonic oscillator** (`ex:2dho1`, `ex:2dho2`). -/
theorem hoDoubleQuotient :
    CommutingDoubleQuotient hoStdQuotient hoScaleQuotient hoScaleQuotientP hoStdQuotientC where
  proj_std_smul_scale _ _ := rfl
  proj_scale_smul_std g p := by ext <;> simp

end Papers.arxiv_2307_04177
