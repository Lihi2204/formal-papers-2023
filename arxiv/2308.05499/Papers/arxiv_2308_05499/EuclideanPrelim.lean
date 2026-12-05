module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Ayla Erdur Kara,
   "Singular Minimal Ruled Surfaces", arXiv:2308.05499 (v1), https://arxiv.org/abs/2308.05499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Euclidean Preliminaries: Singular Minimal Surfaces, Catenaries, and Ruled Surfaces

Foundational Euclidean definitions and calculus from Section 1 (and Euclidean Eq. (3) in
Section 2) of Muhittin Evren Aydin and Ayla Erdur Kara, *"Singular Minimal Ruled Surfaces"*
(`arXiv:2308.05499v1`), formalized under standard Lean axioms on $\mathbb{R}^3$
(`EuclideanSpace ℝ (Fin 3)`):

- `euclideanHalfSpace`, `potentialAlphaEnergy`, `IsSingularMinimalOn`,
  `isSingularMinimalOn_zero_iff`: open half-space $\mathbb{R}^3_+(\vec{v})$, potential
  $\alpha$-energy, singular minimality PDE, and $\alpha = 0$ minimal reduction.
- `planarUnitNormal2`, `planarSignedCurvature2`, `IsPlanarAlphaCatenary`, `planeUnitNormal3`,
  `planeSignedCurvature3`, `planeSignedCurvature3_eq_frenetCurvature`, `IsAlphaCatenaryInPlane`,
  `isAlphaCatenaryInPlane_of_isPlanarAlphaCatenary`: planar $\alpha$-catenaries and ambient lifts.
- `ruledSurface`, `paramTangent_ruledSurface`, `paramSecondDeriv_ruledSurface`,
  `IsCylindricalDirectionOn`, `IsPlanarSurfaceOn`, `IsAlphaCatenaryCylinderOn`, and the
  classical catenary-cylinder witness `isSingularMinimalOn_catenaryCylinder`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{intro}`, lines 88–127): `euclideanHalfSpace`,
    `potentialAlphaEnergy`, `IsSingularMinimalOn`, `isSingularMinimalOn_zero_iff`,
    `IsPlanarAlphaCatenary`, `IsAlphaCatenaryInPlane`, `ruledSurface`, `IsCylindricalDirectionOn`,
    `IsPlanarSurfaceOn`, `IsAlphaCatenaryCylinderOn`.

## Formalization Notes

None in the Euclidean preliminaries; see `README.md#formalization-notes` for Section 2 and
Section 4 items.
-/

@[expose] public section

open Function Matrix MeasureTheory Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Euclidean Half-Space, Potential Energy, and Singular Minimal Surfaces -/

section EuclideanPreliminaries

/-- Open Euclidean half-space
$\mathbb{R}^3_+(\vec{v}) = \{q \in \mathbb{R}^3 \mid \langle q, \vec{v} \rangle > 0\}$. -/
def euclideanHalfSpace (v : ℝ³) : Set ℝ³ :=
  {q : ℝ³ | 0 < inner ℝ q v}

/-- Definitional unfolding of `euclideanHalfSpace`. -/
theorem euclideanHalfSpace_def (v : ℝ³) :
    euclideanHalfSpace v = {q : ℝ³ | 0 < inner ℝ q v} := rfl

/-- Membership characterization for `euclideanHalfSpace`. -/
@[simp, grind =]
theorem mem_euclideanHalfSpace_iff (v q : ℝ³) :
    q ∈ euclideanHalfSpace v ↔ 0 < inner ℝ q v := Iff.rfl

/-- Potential $\alpha$-energy $E(X) = \int_U \langle X(p), \vec{v} \rangle^{\alpha} \, dM^2$ of
a parametrized surface $X : \mathbb{R}^2 \to \mathbb{R}^3$ over $U \subseteq \mathbb{R}^2$ in
direction $\vec{v}$. -/
def potentialAlphaEnergy (α : ℝ) (v : ℝ³) (X : ℝ² → ℝ³) (U : Set ℝ²) : ℝ :=
  ∫ p in U, (inner ℝ (X p) v) ^ α * ParametricSurface.surfaceAreaElement X p

/-- Definitional unfolding of `potentialAlphaEnergy`. -/
theorem potentialAlphaEnergy_def (α : ℝ) (v : ℝ³) (X : ℝ² → ℝ³) (U : Set ℝ²) :
    potentialAlphaEnergy α v X U =
      ∫ p in U, (inner ℝ (X p) v) ^ α * ParametricSurface.surfaceAreaElement X p := rfl

/-- When $\alpha = 0$, the potential $\alpha$-energy over $U$ reduces to the parametric surface
area integral $\int_U \|X_s \times X_t\| \, dA$. -/
theorem potentialAlphaEnergy_zero (v : ℝ³) (X : ℝ² → ℝ³) (U : Set ℝ²) :
    potentialAlphaEnergy 0 v X U = ∫ p in U, ParametricSurface.surfaceAreaElement X p := by
  simp [potentialAlphaEnergy_def]

/-- A parametrized surface $X : \mathbb{R}^2 \to \mathbb{R}^3$ is an **$\alpha$-singular minimal
surface** on $U \subseteq \mathbb{R}^2$ in direction $\vec{v}$ if at every $p \in U$, $X$ is
regular (`normalCross X p ≠ 0`), $X(p) \in \mathbb{R}^3_+(\vec{v})$, and
$2 H(p) = \alpha \langle N(p), \vec{v} \rangle / \langle X(p), \vec{v} \rangle$. -/
def IsSingularMinimalOn (α : ℝ) (v : ℝ³) (X : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  ∀ p ∈ U,
    ParametricSurface.normalCross X p ≠ 0 ∧
      X p ∈ euclideanHalfSpace v ∧
      2 * ParametricSurface.meanCurvature X p =
        α * (inner ℝ (ParametricSurface.unitNormal X p) v / inner ℝ (X p) v)

/-- Definitional unfolding of `IsSingularMinimalOn`. -/
theorem isSingularMinimalOn_def (α : ℝ) (v : ℝ³) (X : ℝ² → ℝ³) (U : Set ℝ²) :
    IsSingularMinimalOn α v X U =
      (∀ p ∈ U,
        ParametricSurface.normalCross X p ≠ 0 ∧
          X p ∈ euclideanHalfSpace v ∧
          2 * ParametricSurface.meanCurvature X p =
            α * (inner ℝ (ParametricSurface.unitNormal X p) v / inner ℝ (X p) v)) := rfl

/-- Membership-style characterization of `IsSingularMinimalOn`. -/
@[simp, grind =]
theorem isSingularMinimalOn_iff (α : ℝ) (v : ℝ³) (X : ℝ² → ℝ³) (U : Set ℝ²) :
    IsSingularMinimalOn α v X U ↔
      ∀ p ∈ U,
        ParametricSurface.normalCross X p ≠ 0 ∧
          X p ∈ euclideanHalfSpace v ∧
          2 * ParametricSurface.meanCurvature X p =
            α * (inner ℝ (ParametricSurface.unitNormal X p) v / inner ℝ (X p) v) := Iff.rfl

/-- Antitonicity of `IsSingularMinimalOn` under subset restriction. -/
theorem IsSingularMinimalOn.mono {α : ℝ} {v : ℝ³} {X : ℝ² → ℝ³} {U V : Set ℝ²}
    (h : IsSingularMinimalOn α v X U) (hVU : V ⊆ U) :
    IsSingularMinimalOn α v X V := fun p hp ↦ h p (hVU hp)

/-- When $\alpha = 0$, singular minimality reduces to regularity, landing in the open half-space
$\mathbb{R}^3_+(\vec{v})$, and vanishing mean curvature $H = 0$. -/
theorem isSingularMinimalOn_zero_iff (v : ℝ³) (X : ℝ² → ℝ³) (U : Set ℝ²) :
    IsSingularMinimalOn 0 v X U ↔
      ∀ p ∈ U,
        ParametricSurface.normalCross X p ≠ 0 ∧
          X p ∈ euclideanHalfSpace v ∧
          ParametricSurface.meanCurvature X p = 0 := by
  simp [isSingularMinimalOn_iff]

/-- Unit normal vector $n(s) = \|\gamma'(s)\|^{-1} (\gamma_2'(s), -\gamma_1'(s))$ of a planar
curve $\gamma : \mathbb{R} \to \mathbb{R}^2$. -/
def planarUnitNormal2 (γ : ℝ → ℝ²) (s : ℝ) : ℝ² :=
  ‖deriv γ s‖⁻¹ • toLp 2 ![deriv γ s 1, -deriv γ s 0]

/-- Definitional unfolding of `planarUnitNormal2`. -/
theorem planarUnitNormal2_def (γ : ℝ → ℝ²) (s : ℝ) :
    planarUnitNormal2 γ s = ‖deriv γ s‖⁻¹ • toLp 2 ![deriv γ s 1, -deriv γ s 0] := rfl

/-- Signed curvature $\kappa(s) = \|\gamma'(s)\|^{-2} \langle n(s), \gamma''(s) \rangle$ of a
planar curve $\gamma : \mathbb{R} \to \mathbb{R}^2$. -/
def planarSignedCurvature2 (γ : ℝ → ℝ²) (s : ℝ) : ℝ :=
  (‖deriv γ s‖ ^ 2)⁻¹ * inner ℝ (planarUnitNormal2 γ s) (deriv (deriv γ) s)

/-- Definitional unfolding of `planarSignedCurvature2`. -/
theorem planarSignedCurvature2_def (γ : ℝ → ℝ²) (s : ℝ) :
    planarSignedCurvature2 γ s =
      (‖deriv γ s‖ ^ 2)⁻¹ * inner ℝ (planarUnitNormal2 γ s) (deriv (deriv γ) s) := rfl

/-- A regular planar curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ is an **$\alpha$-catenary** on
$I \subseteq \mathbb{R}$ with respect to $\vec{v} \in \mathbb{R}^2$ if $\gamma(s)$ stays in the
open half-plane $\langle \gamma(s), \vec{v} \rangle > 0$ and satisfies
$\kappa(s) = \alpha \langle n(s), \vec{v} \rangle / \langle \gamma(s), \vec{v} \rangle$. -/
def IsPlanarAlphaCatenary (α : ℝ) (v : ℝ²) (γ : ℝ → ℝ²) (I : Set ℝ) : Prop :=
  ∀ s ∈ I,
    deriv γ s ≠ 0 ∧
      0 < inner ℝ (γ s) v ∧
      planarSignedCurvature2 γ s =
        α * (inner ℝ (planarUnitNormal2 γ s) v / inner ℝ (γ s) v)

/-- Definitional unfolding of `IsPlanarAlphaCatenary`. -/
theorem isPlanarAlphaCatenary_def (α : ℝ) (v : ℝ²) (γ : ℝ → ℝ²) (I : Set ℝ) :
    IsPlanarAlphaCatenary α v γ I =
      (∀ s ∈ I,
        deriv γ s ≠ 0 ∧
          0 < inner ℝ (γ s) v ∧
          planarSignedCurvature2 γ s =
            α * (inner ℝ (planarUnitNormal2 γ s) v / inner ℝ (γ s) v)) := rfl

@[simp, grind =]
theorem isPlanarAlphaCatenary_iff (α : ℝ) (v : ℝ²) (γ : ℝ → ℝ²) (I : Set ℝ) :
    IsPlanarAlphaCatenary α v γ I ↔
      ∀ s ∈ I,
        deriv γ s ≠ 0 ∧
          0 < inner ℝ (γ s) v ∧
          planarSignedCurvature2 γ s =
            α * (inner ℝ (planarUnitNormal2 γ s) v / inner ℝ (γ s) v) := Iff.rfl

/-- Unit normal vector $n(s) = \|\gamma'(s)\|^{-1} (\gamma'(s) \times w_0)$ in the plane
orthogonal to a unit vector $w_0 \in \mathbb{R}^3$. -/
def planeUnitNormal3 (w₀ : ℝ³) (γ : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  ‖deriv γ s‖⁻¹ • InnerProductGeometry.cross3 (deriv γ s) w₀

/-- Definitional unfolding of `planeUnitNormal3`. -/
theorem planeUnitNormal3_def (w₀ : ℝ³) (γ : ℝ → ℝ³) (s : ℝ) :
    planeUnitNormal3 w₀ γ s = ‖deriv γ s‖⁻¹ • InnerProductGeometry.cross3 (deriv γ s) w₀ := rfl

/-- Signed planar curvature $\kappa(s) = \|\gamma'(s)\|^{-2} \langle n(s), \gamma''(s) \rangle$ of
a curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ lying in a plane orthogonal to $w_0$. -/
def planeSignedCurvature3 (w₀ : ℝ³) (γ : ℝ → ℝ³) (s : ℝ) : ℝ :=
  (‖deriv γ s‖ ^ 2)⁻¹ * inner ℝ (planeUnitNormal3 w₀ γ s) (deriv (deriv γ) s)

/-- Definitional unfolding of `planeSignedCurvature3`. -/
theorem planeSignedCurvature3_def (w₀ : ℝ³) (γ : ℝ → ℝ³) (s : ℝ) :
    planeSignedCurvature3 w₀ γ s =
      (‖deriv γ s‖ ^ 2)⁻¹ * inner ℝ (planeUnitNormal3 w₀ γ s) (deriv (deriv γ) s) := rfl

private lemma norm_planeUnitNormal3 {w₀ : ℝ³} (hw₀ : ‖w₀‖ = 1) {γ : ℝ → ℝ³} {s : ℝ}
    (hreg : deriv γ s ≠ 0) (horth : inner ℝ (deriv γ s) w₀ = 0) :
    ‖planeUnitNormal3 w₀ γ s‖ = 1 := by
  rw [planeUnitNormal3, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    InnerProductGeometry.norm_cross3_of_inner_eq_zero horth, hw₀, mul_one,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hreg)]

/-- Whenever a curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ stays orthogonal to a unit vector
$w_0$ along a neighborhood of $s$ and $\kappa(s) \ge 0$, its signed planar curvature coincides with
its unsigned Frenet curvature `InnerProductGeometry.frenetCurvature γ s`. -/
theorem planeSignedCurvature3_eq_frenetCurvature {w₀ : ℝ³} (hw₀ : ‖w₀‖ = 1) {γ : ℝ → ℝ³}
    {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) (hreg : deriv γ s ≠ 0)
    (horth_ev : (fun t ↦ inner ℝ (deriv γ t) w₀) =ᶠ[nhds s] 0)
    (hκ_nonneg : 0 ≤ planeSignedCurvature3 w₀ γ s) :
    planeSignedCurvature3 w₀ γ s = InnerProductGeometry.frenetCurvature γ s := by
  have horth0 : inner ℝ (deriv γ s) w₀ = 0 := horth_ev.eq_of_nhds
  have hderiv_diff : DifferentiableAt ℝ (deriv γ) s := by
    have hfn : deriv γ = fun t ↦ fderiv ℝ γ t 1 := by funext t; rfl
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℝ³ 1).differentiableAt.comp s
      ((hγ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hd_orth : inner ℝ (deriv (deriv γ) s) w₀ = 0 := by
    have hd0 : HasDerivAt (fun t ↦ inner ℝ (deriv γ t) w₀) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq horth_ev
    have hd1 : HasDerivAt (fun t ↦ inner ℝ (deriv γ t) w₀)
        (inner ℝ (deriv (deriv γ) s) w₀) s := by
      simpa using (hderiv_diff.hasDerivAt.inner ℝ (hasDerivAt_const s w₀))
    exact hd1.unique hd0
  let T := InnerProductGeometry.curveTangent γ s
  let n := planeUnitNormal3 w₀ γ s
  have hT_norm : ‖T‖ = 1 := InnerProductGeometry.norm_curveTangent hreg
  have hn_norm : ‖n‖ = 1 := norm_planeUnitNormal3 hw₀ hreg horth0
  have hT_orth : inner ℝ T w₀ = 0 := by
    simp [T, InnerProductGeometry.curveTangent_def, real_inner_smul_left, horth0]
  have hn_def : n = InnerProductGeometry.cross3 T w₀ := by
    simp [n, T, planeUnitNormal3, InnerProductGeometry.curveTangent_def]
  have hfr : InnerProductGeometry.IsRightHandedFrame3 T w₀ n :=
    InnerProductGeometry.isRightHandedFrame3_iff T w₀ n |>.mpr
      ⟨hT_norm, hw₀, hT_orth, hn_def⟩
  have hdd_exp : deriv (deriv γ) s =
      inner ℝ (deriv (deriv γ) s) T • T +
        inner ℝ (deriv (deriv γ) s) w₀ • w₀ +
        inner ℝ (deriv (deriv γ) s) n • n := by
    have he := hfr.eq_inner_smul_add (deriv (deriv γ) s)
    simpa [real_inner_comm] using he
  have hacc : InnerProductGeometry.curveNormalAccel γ s =
      inner ℝ n (deriv (deriv γ) s) • n := by
    let a := deriv (deriv γ) s
    change InnerProductGeometry.curveNormalAccel γ s = inner ℝ n a • n
    have ha_exp : a = inner ℝ a T • T + inner ℝ a n • n := by
      change deriv (deriv γ) s = _
      rw [hdd_exp, hd_orth, zero_smul, add_zero]
    have hT_def : T = ‖deriv γ s‖⁻¹ • deriv γ s :=
      InnerProductGeometry.curveTangent_def γ s
    have hd_eq : deriv γ s = ‖deriv γ s‖ • T := by
      rw [hT_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
    have hda : inner ℝ a (deriv γ s) = inner ℝ a T * ‖deriv γ s‖ := by
      conv_lhs => rw [hd_eq, real_inner_smul_right, mul_comm]
    have hn0 : ‖deriv γ s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    have hcoeff :
        (‖deriv γ s‖ ^ 2)⁻¹ * (inner ℝ a T * ‖deriv γ s‖) * ‖deriv γ s‖ = inner ℝ a T := by
      field_simp [hn0]
    have hproj_eq :
        (‖deriv γ s‖ ^ 2)⁻¹ • inner ℝ a (deriv γ s) • deriv γ s = inner ℝ a T • T := by
      rw [hda, smul_smul]
      conv_lhs => arg 2; rw [hd_eq]
      rw [smul_smul, hcoeff]
    rw [InnerProductGeometry.curveNormalAccel_def]
    change a - (‖deriv γ s‖ ^ 2)⁻¹ • inner ℝ a (deriv γ s) • deriv γ s = inner ℝ n a • n
    rw [hproj_eq]
    conv_lhs => lhs; rw [ha_exp]
    rw [add_sub_cancel_left, real_inner_comm]
  have hnorm_acc : ‖InnerProductGeometry.curveNormalAccel γ s‖ =
      |inner ℝ n (deriv (deriv γ) s)| := by
    rw [hacc, norm_smul, Real.norm_eq_abs, hn_norm, mul_one]
  have hinner_nonneg : 0 ≤ inner ℝ n (deriv (deriv γ) s) := by
    rw [planeSignedCurvature3] at hκ_nonneg
    have hsq : 0 < (‖deriv γ s‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hreg))
    exact nonneg_of_mul_nonneg_right hκ_nonneg hsq
  rw [InnerProductGeometry.frenetCurvature_def, hnorm_acc, abs_of_nonneg hinner_nonneg,
    planeSignedCurvature3]

/-- An ambient curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is an **$\alpha$-catenary** in a
plane orthogonal to a unit vector $w_0$ ($\|w_0\| = 1$, $\langle w_0, \vec{v} \rangle = 0$) along
$I \subseteq \mathbb{R}$ if $\gamma'(s)$ is nonzero and orthogonal to $w_0$,
$\langle \gamma(s), \vec{v} \rangle > 0$, and
$\kappa(s) = \alpha \langle n(s), \vec{v} \rangle / \langle \gamma(s), \vec{v} \rangle$. -/
def IsAlphaCatenaryInPlane (α : ℝ) (v w₀ : ℝ³) (γ : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ‖w₀‖ = 1 ∧ inner ℝ w₀ v = 0 ∧
    ∀ s ∈ I,
      deriv γ s ≠ 0 ∧
        inner ℝ (deriv γ s) w₀ = 0 ∧
        0 < inner ℝ (γ s) v ∧
        planeSignedCurvature3 w₀ γ s =
          α * (inner ℝ (planeUnitNormal3 w₀ γ s) v / inner ℝ (γ s) v)

/-- Definitional unfolding of `IsAlphaCatenaryInPlane`. -/
theorem isAlphaCatenaryInPlane_def (α : ℝ) (v w₀ : ℝ³) (γ : ℝ → ℝ³) (I : Set ℝ) :
    IsAlphaCatenaryInPlane α v w₀ γ I =
      (‖w₀‖ = 1 ∧ inner ℝ w₀ v = 0 ∧
        ∀ s ∈ I,
          deriv γ s ≠ 0 ∧
            inner ℝ (deriv γ s) w₀ = 0 ∧
            0 < inner ℝ (γ s) v ∧
            planeSignedCurvature3 w₀ γ s =
              α * (inner ℝ (planeUnitNormal3 w₀ γ s) v / inner ℝ (γ s) v)) := rfl

@[simp, grind =]
theorem isAlphaCatenaryInPlane_iff (α : ℝ) (v w₀ : ℝ³) (γ : ℝ → ℝ³) (I : Set ℝ) :
    IsAlphaCatenaryInPlane α v w₀ γ I ↔
      ‖w₀‖ = 1 ∧ inner ℝ w₀ v = 0 ∧
        ∀ s ∈ I,
          deriv γ s ≠ 0 ∧
            inner ℝ (deriv γ s) w₀ = 0 ∧
            0 < inner ℝ (γ s) v ∧
            planeSignedCurvature3 w₀ γ s =
              α * (inner ℝ (planeUnitNormal3 w₀ γ s) v / inner ℝ (γ s) v) := Iff.rfl

/-- Lifting a 2D $\alpha$-catenary $\gamma : \mathbb{R} \to \mathbb{R}^2$ into an oriented
orthonormal frame $\{e_0, e_1\}$ of $w_0^\perp$ in $\mathbb{R}^3$ (with $e_0 \times e_1 = w_0$)
yields an ambient $\alpha$-catenary in the plane orthogonal to $w_0$. -/
theorem isAlphaCatenaryInPlane_of_isPlanarAlphaCatenary {α : ℝ} {v₂ : ℝ²} {γ : ℝ → ℝ²}
    {I : Set ℝ} {e₀ e₁ w₀ v₃ : ℝ³}
    (hf : InnerProductGeometry.IsRightHandedFrame3 e₀ e₁ w₀)
    (hv₃ : v₃ = v₂ 0 • e₀ + v₂ 1 • e₁)
    (hγ : IsPlanarAlphaCatenary α v₂ γ I) :
    IsAlphaCatenaryInPlane α v₃ w₀ (fun s ↦ γ s 0 • e₀ + γ s 1 • e₁) I := by
  let LCLM : ℝ² →L[ℝ] ℝ³ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight e₀ +
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight e₁
  let γ₃ : ℝ → ℝ³ := fun s ↦ γ s 0 • e₀ + γ s 1 • e₁
  have hLCLM_apply : ∀ x : ℝ², LCLM x = x 0 • e₀ + x 1 • e₁ := fun x ↦ rfl
  have hγ₃_eq : γ₃ = LCLM ∘ γ := by
    funext s; exact (hLCLM_apply (γ s)).symm
  have hLCLM_inner : ∀ x y : ℝ², inner ℝ (LCLM x) (LCLM y) = inner ℝ x y := fun x y ↦ by
    rw [hLCLM_apply, hLCLM_apply, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_n_t, hf.inner_n_n,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have hLCLM_norm : ∀ x : ℝ², ‖LCLM x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hLCLM_inner]
  have hLCLM_inj : Function.Injective LCLM := by
    intro x y hxy
    have hnorm0 : ‖LCLM (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hLCLM_norm, norm_eq_zero, sub_eq_zero] at hnorm0
    exact hnorm0
  have hleft_inv_LCLM : ∀ x : ℝ²,
      toLp 2 ![inner ℝ (LCLM x) e₀, inner ℝ (LCLM x) e₁] = x := fun x ↦ by
    ext k; fin_cases k
    · change inner ℝ (LCLM x) e₀ = x 0
      rw [hLCLM_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hf.inner_t_t, hf.inner_n_t]
      ring
    · change inner ℝ (LCLM x) e₁ = x 1
      rw [hLCLM_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hf.inner_t_n, hf.inner_n_n]
      ring
  have hv₃_eq : v₃ = LCLM v₂ := by rw [hv₃, hLCLM_apply]
  have hw₀v₃ : inner ℝ w₀ v₃ = 0 := by
    rw [hv₃, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hf.inner_b_t, hf.inner_b_n, mul_zero, mul_zero, add_zero]
  refine ⟨hf.norm_b, hw₀v₃, fun s hs ↦ ?_⟩
  obtain ⟨hreg, hv_pos, hκ⟩ := hγ s hs
  have hγ_diff : DifferentiableAt ℝ γ s := by
    by_contra hnd
    exact hreg (deriv_zero_of_not_differentiableAt hnd)
  have hd_γ₃ : deriv γ₃ s = LCLM (deriv γ s) := by
    rw [hγ₃_eq]; exact (LCLM.hasFDerivAt.comp_hasDerivAt s hγ_diff.hasDerivAt).deriv
  have hd_fun : deriv γ₃ = LCLM ∘ deriv γ := by
    funext t
    by_cases ht : DifferentiableAt ℝ γ t
    · rw [hγ₃_eq]; exact (LCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
    · have hnd3 : ¬ DifferentiableAt ℝ γ₃ t := fun h3 ↦ by
        have hcomp : γ = (fun r : ℝ³ ↦ toLp 2 ![inner ℝ r e₀, inner ℝ r e₁]) ∘ γ₃ := by
          funext r; rw [Function.comp_apply, hγ₃_eq, Function.comp_apply, hleft_inv_LCLM]
        have hinner0 : Differentiable ℝ (fun r : ℝ³ ↦ inner ℝ r e₀) :=
          Differentiable.inner ℝ differentiable_id (differentiable_const e₀)
        have hinner1 : Differentiable ℝ (fun r : ℝ³ ↦ inner ℝ r e₁) :=
          Differentiable.inner ℝ differentiable_id (differentiable_const e₁)
        have hmap : DifferentiableAt ℝ (fun r : ℝ³ ↦ toLp 2 ![inner ℝ r e₀, inner ℝ r e₁])
            (γ₃ t) := by
          rw [differentiableAt_euclidean]
          intro i; fin_cases i <;> [exact hinner0 (γ₃ t); exact hinner1 (γ₃ t)]
        exact ht (hcomp ▸ hmap.comp t h3)
      rw [deriv_zero_of_not_differentiableAt hnd3, Function.comp_apply,
        deriv_zero_of_not_differentiableAt ht, map_zero]
  have hdd_γ₃ : deriv (deriv γ₃) s = LCLM (deriv (deriv γ) s) := by
    by_cases h2 : DifferentiableAt ℝ (deriv γ) s
    · rw [hd_fun]; exact (LCLM.hasFDerivAt.comp_hasDerivAt s h2.hasDerivAt).deriv
    · have hnd2 : ¬ DifferentiableAt ℝ (deriv γ₃) s := fun h23 ↦ by
        have hcomp : deriv γ =
            (fun r : ℝ³ ↦ toLp 2 ![inner ℝ r e₀, inner ℝ r e₁]) ∘ deriv γ₃ := by
          funext t; rw [Function.comp_apply, hd_fun, Function.comp_apply, hleft_inv_LCLM]
        have hinner0 : Differentiable ℝ (fun r : ℝ³ ↦ inner ℝ r e₀) :=
          Differentiable.inner ℝ differentiable_id (differentiable_const e₀)
        have hinner1 : Differentiable ℝ (fun r : ℝ³ ↦ inner ℝ r e₁) :=
          Differentiable.inner ℝ differentiable_id (differentiable_const e₁)
        have hmap : DifferentiableAt ℝ (fun r : ℝ³ ↦ toLp 2 ![inner ℝ r e₀, inner ℝ r e₁])
            (deriv γ₃ s) := by
          rw [differentiableAt_euclidean]
          intro i; fin_cases i <;> [exact hinner0 (deriv γ₃ s); exact hinner1 (deriv γ₃ s)]
        exact h2 (hcomp ▸ hmap.comp s h23)
      rw [deriv_zero_of_not_differentiableAt hnd2, deriv_zero_of_not_differentiableAt h2, map_zero]
  have hcross_LCLM : ∀ u : ℝ²,
      InnerProductGeometry.cross3 (LCLM u) w₀ = LCLM (toLp 2 ![u 1, -u 0]) := fun u ↦ by
    rw [hLCLM_apply, hLCLM_apply, InnerProductGeometry.cross3_add_left,
      InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_left,
      hf.cross3_t_b, hf.cross3_n_b]
    change u 0 • (-e₁) + u 1 • e₀ = u 1 • e₀ + (-u 0) • e₁
    module
  have hnorm_d : ‖deriv γ₃ s‖ = ‖deriv γ s‖ := by rw [hd_γ₃, hLCLM_norm]
  have hn_eq : planeUnitNormal3 w₀ γ₃ s = LCLM (planarUnitNormal2 γ s) := by
    rw [planeUnitNormal3, planarUnitNormal2, hnorm_d, hd_γ₃, hcross_LCLM, map_smul]
  refine ⟨fun h0 ↦ hreg (hLCLM_inj (by rw [← hd_γ₃, h0, map_zero])), ?_, ?_, ?_⟩
  · change inner ℝ (deriv γ₃ s) w₀ = 0
    rw [hd_γ₃, hLCLM_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_t_b, hf.inner_n_b, mul_zero, mul_zero, add_zero]
  · change 0 < inner ℝ (γ₃ s) v₃
    rw [hγ₃_eq, Function.comp_apply, hv₃_eq, hLCLM_inner]; exact hv_pos
  · change planeSignedCurvature3 w₀ γ₃ s = α * (inner ℝ (planeUnitNormal3 w₀ γ₃ s) v₃ /
        inner ℝ (γ₃ s) v₃)
    rw [planeSignedCurvature3, hnorm_d, hn_eq, hdd_γ₃, hLCLM_inner, ← planarSignedCurvature2,
      hκ, hγ₃_eq, Function.comp_apply, hv₃_eq, hLCLM_inner, hLCLM_inner]

/-- Standard ruled surface parametrization $X(s, t) = \gamma(s) + t w(s)$ in $\mathbb{R}^3$. -/
def ruledSurface (γ w : ℝ → ℝ³) (p : ℝ²) : ℝ³ :=
  γ (p 0) + p 1 • w (p 0)

/-- Definitional unfolding of `ruledSurface`. -/
theorem ruledSurface_def (γ w : ℝ → ℝ³) (p : ℝ²) :
    ruledSurface γ w p = γ (p 0) + p 1 • w (p 0) := rfl

/-- Coordinate evaluation of `ruledSurface` at `toLp 2 ![s, t]`. -/
@[simp, grind =]
theorem ruledSurface_apply (γ w : ℝ → ℝ³) (s t : ℝ) :
    ruledSurface γ w (toLp 2 ![s, t]) = γ s + t • w s := rfl

private lemma hasFDerivAt_piLp_proj_zero (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q 0) (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) p :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt

private lemma hasFDerivAt_piLp_proj_one (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q 1) (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) p :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt

/-- First coordinate partial derivatives of a `C¹` ruled surface $X(s, t) = \gamma(s) + t w(s)$:
$\partial_0 X(s, t) = \gamma'(s) + t w'(s)$ and $\partial_1 X(s, t) = w(s)$. -/
theorem paramTangent_ruledSurface {γ w : ℝ → ℝ³} {p : ℝ²}
    (hγ : DifferentiableAt ℝ γ (p 0)) (hw : DifferentiableAt ℝ w (p 0)) (i : Fin 2) :
    ParametricSurface.paramTangent (ruledSurface γ w) p i =
      if i = 0 then deriv γ (p 0) + p 1 • deriv w (p 0) else w (p 0) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hγp : HasFDerivAt (fun q : ℝ² ↦ γ (q 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ (p 0))).comp P0) p :=
    hγ.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_piLp_proj_zero p)
  have hwp : HasFDerivAt (fun q : ℝ² ↦ w (q 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv w (p 0))).comp P0) p :=
    hw.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_piLp_proj_zero p)
  have hsmul := (hasFDerivAt_piLp_proj_one p).smul hwp
  have hX : HasFDerivAt (ruledSurface γ w)
      (((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ (p 0))).comp P0) +
        (p 1 • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv w (p 0))).comp P0) +
          P1.smulRight (w (p 0)))) p := hγp.fun_add hsmul
  rw [ParametricSurface.paramTangent_def, hX.fderiv]
  fin_cases i <;> simp [P0, P1]

/-- Second coordinate partial derivatives of a `C²` ruled surface $X(s, t) = \gamma(s) + t w(s)$:
$\partial_0 \partial_0 X = \gamma'' + t w''$,
$\partial_0 \partial_1 X = \partial_1 \partial_0 X = w'$,
and $\partial_1 \partial_1 X = 0$. -/
theorem paramSecondDeriv_ruledSurface {γ w : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (p 0)) (hw : ContDiffAt ℝ 2 w (p 0)) (i j : Fin 2) :
    ParametricSurface.paramSecondDeriv (ruledSurface γ w) p i j =
      match i, j with
      | 0, 0 => deriv (deriv γ) (p 0) + p 1 • deriv (deriv w) (p 0)
      | 0, 1 => deriv w (p 0)
      | 1, 0 => deriv w (p 0)
      | 1, 1 => 0 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hγ_ev : ∀ᶠ s in nhds (p 0), DifferentiableAt ℝ γ s :=
    ((hγ.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  have hw_ev : ∀ᶠ s in nhds (p 0), DifferentiableAt ℝ w s :=
    ((hw.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  have hP0_cont : ContinuousAt (fun q : ℝ² ↦ q 0) p := P0.continuous.continuousAt
  have hγ_q : ∀ᶠ q in nhds p, DifferentiableAt ℝ γ (q 0) := hP0_cont.eventually hγ_ev
  have hw_q : ∀ᶠ q in nhds p, DifferentiableAt ℝ w (q 0) := hP0_cont.eventually hw_ev
  have hdγ_diff : DifferentiableAt ℝ (deriv γ) (p 0) := by
    have hfn : deriv γ = fun t ↦ fderiv ℝ γ t 1 := by funext t; rfl
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℝ³ 1).differentiableAt.comp (p 0)
      ((hγ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hdw_diff : DifferentiableAt ℝ (deriv w) (p 0) := by
    have hfn : deriv w = fun t ↦ fderiv ℝ w t 1 := by funext t; rfl
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℝ³ 1).differentiableAt.comp (p 0)
      ((hw.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hw_diff : DifferentiableAt ℝ w (p 0) := hw.differentiableAt (by norm_num)
  rw [ParametricSurface.paramSecondDeriv_def]
  fin_cases j <;> dsimp
  · have hev0 : (fun q : ℝ² ↦ ParametricSurface.paramTangent (ruledSurface γ w) q 0) =ᶠ[nhds p]
        fun q ↦ deriv γ (q 0) + q 1 • deriv w (q 0) := by
      filter_upwards [hγ_q, hw_q] with q hγq hwq
      simp [paramTangent_ruledSurface hγq hwq 0]
    have hdγp : HasFDerivAt (fun q : ℝ² ↦ deriv γ (q 0))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv γ) (p 0))).comp P0) p := by
      exact HasFDerivAt.comp p (hdγ_diff.hasDerivAt.hasFDerivAt) (hasFDerivAt_piLp_proj_zero p)
    have hdwp : HasFDerivAt (fun q : ℝ² ↦ deriv w (q 0))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv w) (p 0))).comp P0) p := by
      exact HasFDerivAt.comp p (hdw_diff.hasDerivAt.hasFDerivAt) (hasFDerivAt_piLp_proj_zero p)
    have hsmul := (hasFDerivAt_piLp_proj_one p).smul hdwp
    have hD := (hdγp.fun_add hsmul).congr_of_eventuallyEq hev0
    rw [hD.fderiv]
    fin_cases i <;> simp [P0]
  · have hev1 : (fun q : ℝ² ↦ ParametricSurface.paramTangent (ruledSurface γ w) q 1) =ᶠ[nhds p]
        fun q ↦ w (q 0) := by
      filter_upwards [hγ_q, hw_q] with q hγq hwq
      simp [paramTangent_ruledSurface hγq hwq 1]
    have hwp : HasFDerivAt (fun q : ℝ² ↦ w (q 0))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv w (p 0))).comp P0) p :=
      hw_diff.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_piLp_proj_zero p)
    have hD := hwp.congr_of_eventuallyEq hev1
    rw [hD.fderiv]
    fin_cases i <;> simp [P0]

/-- A ruling direction field $w : \mathbb{R} \to \mathbb{R}^3$ is **cylindrical** on
$I \subseteq \mathbb{R}$ if $w'(s) = 0$ for every $s \in I$. -/
def IsCylindricalDirectionOn (w : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, deriv w s = 0

/-- Definitional unfolding of `IsCylindricalDirectionOn`. -/
theorem isCylindricalDirectionOn_def (w : ℝ → ℝ³) (I : Set ℝ) :
    IsCylindricalDirectionOn w I = (∀ s ∈ I, deriv w s = 0) := rfl

@[simp, grind =]
theorem isCylindricalDirectionOn_iff (w : ℝ → ℝ³) (I : Set ℝ) :
    IsCylindricalDirectionOn w I ↔ ∀ s ∈ I, deriv w s = 0 := Iff.rfl

/-- A parametrized surface $X : \mathbb{R}^2 \to \mathbb{R}^3$ is **planar** on $U$ if its image
on $U$ lies in an affine plane $\{q \in \mathbb{R}^3 \mid \langle q, n \rangle = c\}$ for a unit
vector $n$. -/
def IsPlanarSurfaceOn (X : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  ∃ n : ℝ³, ∃ c : ℝ, ‖n‖ = 1 ∧ ∀ p ∈ U, inner ℝ (X p) n = c

/-- Definitional unfolding of `IsPlanarSurfaceOn`. -/
theorem isPlanarSurfaceOn_def (X : ℝ² → ℝ³) (U : Set ℝ²) :
    IsPlanarSurfaceOn X U =
      (∃ n : ℝ³, ∃ c : ℝ, ‖n‖ = 1 ∧ ∀ p ∈ U, inner ℝ (X p) n = c) := rfl

@[simp, grind =]
theorem isPlanarSurfaceOn_iff (X : ℝ² → ℝ³) (U : Set ℝ²) :
    IsPlanarSurfaceOn X U ↔ ∃ n : ℝ³, ∃ c : ℝ, ‖n‖ = 1 ∧ ∀ p ∈ U, inner ℝ (X p) n = c := Iff.rfl

/-- A parametrized surface $X : \mathbb{R}^2 \to \mathbb{R}^3$ is an **$\alpha$-catenary cylinder**
over $I \times J \subseteq \mathbb{R}^2$ in direction $\vec{v}$ if there exist a unit ruling
direction $w_0 \perp \vec{v}$ and a $C^2$ base curve $\beta$ orthogonal to $w_0$ forming an
$\alpha$-catenary in the plane $w_0^\perp$ such that $X(s, t) = \beta(s) + u(s, t) w_0$. -/
def IsAlphaCatenaryCylinderOn (α : ℝ) (v : ℝ³) (X : ℝ² → ℝ³) (I J : Set ℝ) : Prop :=
  ∃ w₀ : ℝ³, ∃ β : ℝ → ℝ³,
    ‖w₀‖ = 1 ∧ inner ℝ w₀ v = 0 ∧ ContDiffOn ℝ 2 β I ∧
      IsAlphaCatenaryInPlane α v w₀ β I ∧
      ∀ s ∈ I, ∀ t ∈ J, ∃ u : ℝ, X (toLp 2 ![s, t]) = β s + u • w₀

/-- Definitional unfolding of `IsAlphaCatenaryCylinderOn`. -/
theorem isAlphaCatenaryCylinderOn_def (α : ℝ) (v : ℝ³) (X : ℝ² → ℝ³) (I J : Set ℝ) :
    IsAlphaCatenaryCylinderOn α v X I J =
      (∃ w₀ : ℝ³, ∃ β : ℝ → ℝ³,
        ‖w₀‖ = 1 ∧ inner ℝ w₀ v = 0 ∧ ContDiffOn ℝ 2 β I ∧
          IsAlphaCatenaryInPlane α v w₀ β I ∧
          ∀ s ∈ I, ∀ t ∈ J, ∃ u : ℝ, X (toLp 2 ![s, t]) = β s + u • w₀) := rfl

@[simp, grind =]
theorem isAlphaCatenaryCylinderOn_iff (α : ℝ) (v : ℝ³) (X : ℝ² → ℝ³) (I J : Set ℝ) :
    IsAlphaCatenaryCylinderOn α v X I J ↔
      ∃ w₀ : ℝ³, ∃ β : ℝ → ℝ³,
        ‖w₀‖ = 1 ∧ inner ℝ w₀ v = 0 ∧ ContDiffOn ℝ 2 β I ∧
          IsAlphaCatenaryInPlane α v w₀ β I ∧
          ∀ s ∈ I, ∀ t ∈ J, ∃ u : ℝ, X (toLp 2 ![s, t]) = β s + u • w₀ := Iff.rfl

private lemma hasDerivAt_catenaryCurve (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (toLp 2 ![0, r, Real.cosh r] : ℝ³))
      (toLp 2 ![0, 1, Real.sinh s]) s := by
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun r : ℝ ↦ (toLp 2 ![0, r, Real.cosh r] : ℝ³)) =
      fun r ↦ r • e1 + Real.cosh r • e2 := by
    funext r; ext k; fin_cases k <;> simp [e1, e2]
  have h1 := (hasDerivAt_id' s).smul_const e1
  have h2 := (Real.hasDerivAt_cosh s).smul_const e2
  rw [hfun]
  convert h1.add h2 using 1
  ext k; fin_cases k <;> simp [e1, e2]

private lemma hasDerivAt_catenaryCurve_deriv (s : ℝ) :
    HasDerivAt (deriv (fun r : ℝ ↦ (toLp 2 ![0, r, Real.cosh r] : ℝ³)))
      (toLp 2 ![0, 0, Real.cosh s]) s := by
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hdfun : deriv (fun r : ℝ ↦ (toLp 2 ![0, r, Real.cosh r] : ℝ³)) =
      fun r ↦ e1 + Real.sinh r • e2 := by
    funext r; rw [(hasDerivAt_catenaryCurve r).deriv]
    ext k; fin_cases k <;> simp [e1, e2]
  have h2 := (Real.hasDerivAt_sinh s).smul_const e2
  rw [hdfun]
  convert (hasDerivAt_const s e1).add h2 using 1
  ext k; fin_cases k <;> simp [e2]

/-- Benchmark witness: the classical catenary cylinder $(s, t) \mapsto (t, s, \cosh s)$ is a
$1$-singular minimal surface (`IsSingularMinimalOn 1 e₂`) and a $1$-catenary cylinder
(`IsAlphaCatenaryCylinderOn 1 e₂`) over $\mathbb{R}^2$ in the vertical direction
$\vec{v} = (0, 0, 1)$. -/
theorem isSingularMinimalOn_catenaryCylinder :
    let v : ℝ³ := EuclideanSpace.single 2 1
    let X : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 1, p 0, Real.cosh (p 0)]
    IsSingularMinimalOn 1 v X Set.univ ∧
      IsAlphaCatenaryCylinderOn 1 v X Set.univ Set.univ := by
  dsimp only
  let v : ℝ³ := EuclideanSpace.single 2 1
  let w₀ : ℝ³ := EuclideanSpace.single 0 1
  let β : ℝ → ℝ³ := fun s ↦ toLp 2 ![0, s, Real.cosh s]
  let X : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 1, p 0, Real.cosh (p 0)]
  have hX_ruled : X = ruledSurface β (fun _ ↦ w₀) := by
    funext p; ext k; fin_cases k <;> simp [X, β, w₀, ruledSurface_def]
  have hβ_diff : ∀ s, DifferentiableAt ℝ β s :=
    fun s ↦ (hasDerivAt_catenaryCurve s).differentiableAt
  have hβ_cd : ContDiff ℝ 2 β := by
    rw [contDiff_euclidean]
    intro k; fin_cases k
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_id.cosh
  have hX_tan : ∀ p : ℝ², ∀ i : Fin 2,
      ParametricSurface.paramTangent X p i =
        if i = 0 then toLp 2 ![0, 1, Real.sinh (p 0)] else w₀ := fun p i ↦ by
    rw [hX_ruled, paramTangent_ruledSurface (hβ_diff (p 0)) (differentiableAt_const w₀),
      deriv_const, smul_zero, add_zero, (hasDerivAt_catenaryCurve (p 0)).deriv]
  have hX_sec : ∀ p : ℝ², ∀ i j : Fin 2,
      ParametricSurface.paramSecondDeriv X p i j =
        if i = 0 ∧ j = 0 then toLp 2 ![0, 0, Real.cosh (p 0)] else 0 := fun p i j ↦ by
    rw [hX_ruled, paramSecondDeriv_ruledSurface (hβ_cd.contDiffAt) contDiffAt_const,
      (hasDerivAt_catenaryCurve_deriv (p 0)).deriv]
    have hdw : deriv (fun _ : ℝ ↦ w₀) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    fin_cases i <;> fin_cases j <;> simp [hdw]
  have hnc_eq : ∀ p : ℝ²,
      ParametricSurface.normalCross X p = toLp 2 ![0, Real.sinh (p 0), -1] := fun p ↦ by
    rw [ParametricSurface.normalCross_def, hX_tan p 0, hX_tan p 1]
    ext k; fin_cases k <;> simp [w₀, cross_apply]
  have hnc_norm : ∀ p : ℝ², ‖ParametricSurface.normalCross X p‖ = Real.cosh (p 0) := fun p ↦ by
    rw [hnc_eq p]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change 0 ^ 2 + Real.sinh (p 0) ^ 2 + (-1 : ℝ) ^ 2 = Real.cosh (p 0) ^ 2
    linarith [Real.cosh_sq_sub_sinh_sq (p 0)]
  have hnc_ne : ∀ p : ℝ², ParametricSurface.normalCross X p ≠ 0 := fun p h0 ↦ by
    have hnorm := hnc_norm p
    rw [h0, norm_zero] at hnorm
    linarith [Real.cosh_pos (p 0)]
  have hunitN : ∀ p : ℝ²,
      ParametricSurface.unitNormal X p =
        (Real.cosh (p 0))⁻¹ • toLp 2 ![0, Real.sinh (p 0), -1] := fun p ↦ by
    rw [ParametricSurface.unitNormal_def, hnc_norm p, hnc_eq p]
  have hsm : IsSingularMinimalOn 1 v X Set.univ := fun p _ ↦ by
    have hI00 : ParametricSurface.firstFundForm X p 0 0 = Real.cosh (p 0) ^ 2 := by
      rw [ParametricSurface.firstFundForm_apply, hX_tan p 0]
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three]
      change 0 * 0 + 1 * 1 + Real.sinh (p 0) * Real.sinh (p 0) = Real.cosh (p 0) ^ 2
      linarith [Real.cosh_sq_sub_sinh_sq (p 0)]
    have hI01 : ParametricSurface.firstFundForm X p 0 1 = 0 := by
      rw [ParametricSurface.firstFundForm_apply, hX_tan p 0, hX_tan p 1]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, w₀]
    have hI11 : ParametricSurface.firstFundForm X p 1 1 = 1 := by
      rw [ParametricSurface.firstFundForm_apply, hX_tan p 1]
      simp [w₀]
    have hII00 : ParametricSurface.secondFundFormMat X p 0 0 = -1 := by
      rw [ParametricSurface.secondFundFormMat_apply, hX_sec p 0 0, hunitN p,
        real_inner_smul_right]
      simp only [↓reduceIte, and_self, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_three]
      have hc0 : Real.cosh (p 0) ≠ 0 := (Real.cosh_pos (p 0)).ne'
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      field_simp [hc0]
    have hII01 : ParametricSurface.secondFundFormMat X p 0 1 = 0 := by
      rw [ParametricSurface.secondFundFormMat_apply, hX_sec p 0 1]; simp
    have hII10 : ParametricSurface.secondFundFormMat X p 1 0 = 0 := by
      rw [ParametricSurface.secondFundFormMat_apply, hX_sec p 1 0]; simp
    have hII11 : ParametricSurface.secondFundFormMat X p 1 1 = 0 := by
      rw [ParametricSurface.secondFundFormMat_apply, hX_sec p 1 1]; simp
    have hH : ParametricSurface.meanCurvature X p = -(1 / 2 : ℝ) * (Real.cosh (p 0))⁻¹ ^ 2 := by
      rw [ParametricSurface.meanCurvature_eq_div (hnc_ne p), hI00, hI01, hI11, hII00, hII01, hII10,
        hII11]
      have hc0 : Real.cosh (p 0) ≠ 0 := (Real.cosh_pos (p 0)).ne'
      field_simp [hc0]
      ring
    have hXv : inner ℝ (X p) v = Real.cosh (p 0) := by
      simp [X, v, EuclideanSpace.inner_single_right]
    have hNv : inner ℝ (ParametricSurface.unitNormal X p) v = -(Real.cosh (p 0))⁻¹ := by
      rw [hunitN p, real_inner_smul_left]
      simp [v, EuclideanSpace.inner_single_right]
    refine ⟨hnc_ne p, ?_, ?_⟩
    · rw [mem_euclideanHalfSpace_iff, hXv]; exact Real.cosh_pos (p 0)
    · rw [hH, hXv, hNv]
      have hc0 : Real.cosh (p 0) ≠ 0 := (Real.cosh_pos (p 0)).ne'
      field_simp [hc0]
  have hcat : IsAlphaCatenaryCylinderOn 1 v X Set.univ Set.univ := by
    refine ⟨w₀, β, by simp [w₀], by simp [w₀, v, EuclideanSpace.inner_single_right],
      hβ_cd.contDiffOn, ⟨by simp [w₀], by simp [w₀, v, EuclideanSpace.inner_single_right],
        fun s _ ↦ ?_⟩, fun s _ t _ ↦ ⟨t, by simp [hX_ruled]⟩⟩
    have hdβ : deriv β s = toLp 2 ![0, 1, Real.sinh s] := (hasDerivAt_catenaryCurve s).deriv
    have hddβ : deriv (deriv β) s = toLp 2 ![0, 0, Real.cosh s] :=
      (hasDerivAt_catenaryCurve_deriv s).deriv
    have hnorm_dβ : ‖deriv β s‖ = Real.cosh s := by
      rw [hdβ]
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change 0 ^ 2 + (1 : ℝ) ^ 2 + Real.sinh s ^ 2 = Real.cosh s ^ 2
      linarith [Real.cosh_sq_sub_sinh_sq s]
    have hn_eq : planeUnitNormal3 w₀ β s = (Real.cosh s)⁻¹ • toLp 2 ![0, Real.sinh s, -1] := by
      rw [planeUnitNormal3, hnorm_dβ, hdβ]
      congr 1
      ext k; fin_cases k <;>
        simp [InnerProductGeometry.cross3_apply_zero, InnerProductGeometry.cross3_apply_one,
          InnerProductGeometry.cross3_apply_two, w₀]
    have hc0 : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    refine ⟨fun h0 ↦ by
      have h1 := congrArg (fun x : ℝ³ ↦ x 1) h0
      simp [hdβ] at h1, ?_, ?_, ?_⟩
    · rw [hdβ]; simp [w₀, EuclideanSpace.inner_single_right]
    · change 0 < inner ℝ (β s) v
      have hβv : inner ℝ (β s) v = Real.cosh s := by
        simp [β, v, EuclideanSpace.inner_single_right]
      rw [hβv]; exact Real.cosh_pos s
    · rw [planeSignedCurvature3, hnorm_dβ, hn_eq, hddβ, real_inner_smul_left]
      have hκ_lhs : inner ℝ (toLp 2 ![0, Real.sinh s, -1] : ℝ³) (toLp 2 ![0, 0, Real.cosh s]) =
          -Real.cosh s := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      have hnv : inner ℝ (planeUnitNormal3 w₀ β s) v = -(Real.cosh s)⁻¹ := by
        rw [hn_eq, real_inner_smul_left]; simp [v, EuclideanSpace.inner_single_right]
      have hβv : inner ℝ (β s) v = Real.cosh s := by
        simp [β, v, EuclideanSpace.inner_single_right]
      rw [hκ_lhs, ← hn_eq, hnv, hβv]
      field_simp [hc0]
  exact ⟨hsm, hcat⟩

end EuclideanPreliminaries

end Papers.arxiv_2308_05499

end
