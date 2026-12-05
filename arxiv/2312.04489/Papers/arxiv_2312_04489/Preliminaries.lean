module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, José A.
   Álvarez-García, "Surfaces associated with first-order ODEs", arXiv:2312.04489,
   https://arxiv.org/abs/2312.04489. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Planar ODEs, Differential Forms, and Lie Point Symmetries

This module establishes the planar ODE, differential-form, and Lie-point-symmetry foundations for
`Papers/arxiv-2312.04489`.

## Main declarations

* `Plane`, `I2`, `coordX`, `coordU`, `basisX`, `basisU`, `mkPlane`, `partialXField`,
  `partialUField`: planar coordinates and coordinate vector fields on open subsets `U ⊆ ℝ²`.
* `dirDeriv`, `odeVecField`, `IsODESolution`, `graphCurve`, `IsFirstIntegral`: directional
  derivatives, the associated vector field `A = ∂_x + φ ∂_u`, graph curves `γ_f(t) = (t, f t)`,
  and first integrals `A(F) = 0`.
* `stdAreaForm`, `dxForm`, `duForm`, `odeForm`, `IsIntegratingFactor`: the standard area form
  `Ω = dx ∧ du`, the characteristic one-form `ω = i_A Ω = -φ dx + du`, integrating factors,
  local quadrature via the Poincaré lemma, and volume preservation `L_A(μ Ω) = 0`.
* `IsLiePointSymmetry`, `IsPointwiseIndep`, `IsSymmetrizingFactor`,
  `isSymmetrizingFactor_iff_inv_isIntegratingFactor`: Lie point symmetries and symmetrizing
  factors.

## Source correspondence

* Section 1 & Section 2.1 (`arXiv:2312.04489`): ODE setup, `odeForm`, `IsIntegratingFactor`,
  `IsLiePointSymmetry`, `IsSymmetrizingFactor`, and Lemma 2.4 (`lem:factor`).
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2312_04489

/-! ### Planar Coordinates, Vector Fields, and First-Order ODEs -/

section PlanarSetup

/-- The Euclidean plane `ℝ²` modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The canonical manifold model with corners on `Plane`. -/
abbrev I2 : ModelWithCorners ℝ Plane Plane := 𝓘(ℝ, Plane)

/-- The first coordinate vector `∂_x` in `Plane`. -/
def basisX : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

theorem basisX_def : basisX = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- The second coordinate vector `∂_u` in `Plane`. -/
def basisU : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem basisU_def : basisU = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- Construct a point `(x, u)` in `Plane`. -/
def mkPlane (x u : ℝ) : Plane := !₂[x, u]

theorem mkPlane_def (x u : ℝ) : mkPlane x u = !₂[x, u] := rfl

/-- The `x`-coordinate function on `Plane`. -/
def coordX (p : Plane) : ℝ := p 0

theorem coordX_def (p : Plane) : coordX p = p 0 := rfl

/-- The `u`-coordinate function on `Plane`. -/
def coordU (p : Plane) : ℝ := p 1

theorem coordU_def (p : Plane) : coordU p = p 1 := rfl

@[simp]
theorem mkPlane_zero (x u : ℝ) : mkPlane x u 0 = x := by
  simp [mkPlane]

@[simp]
theorem mkPlane_one (x u : ℝ) : mkPlane x u 1 = u := by
  simp [mkPlane]

@[simp]
theorem coordX_mkPlane (x u : ℝ) : coordX (mkPlane x u) = x := by
  simp [coordX]

@[simp]
theorem coordU_mkPlane (x u : ℝ) : coordU (mkPlane x u) = u := by
  simp [coordU]

@[simp]
theorem basisX_zero : basisX 0 = 1 := by
  simp [basisX]

@[simp]
theorem basisX_one : basisX 1 = 0 := by
  simp [basisX]

@[simp]
theorem basisU_zero : basisU 0 = 0 := by
  simp [basisU]

@[simp]
theorem basisU_one : basisU 1 = 1 := by
  simp [basisU]

@[simp]
theorem coordX_basisX : coordX basisX = 1 := by
  simp [coordX]

@[simp]
theorem coordU_basisX : coordU basisX = 0 := by
  simp [coordU]

@[simp]
theorem coordX_basisU : coordX basisU = 0 := by
  simp [coordX]

@[simp]
theorem coordU_basisU : coordU basisU = 1 := by
  simp [coordU]

@[simp]
theorem coordX_zero : coordX 0 = 0 := by
  simp [coordX]

@[simp]
theorem coordU_zero : coordU 0 = 0 := by
  simp [coordU]

@[simp]
theorem coordX_add (v w : Plane) : coordX (v + w) = coordX v + coordX w := by
  simp [coordX]

@[simp]
theorem coordU_add (v w : Plane) : coordU (v + w) = coordU v + coordU w := by
  simp [coordU]

@[simp]
theorem coordX_neg (v : Plane) : coordX (-v) = -coordX v := by
  simp [coordX]

@[simp]
theorem coordU_neg (v : Plane) : coordU (-v) = -coordU v := by
  simp [coordU]

@[simp]
theorem coordX_smul (c : ℝ) (v : Plane) : coordX (c • v) = c * coordX v := by
  simp [coordX, smul_eq_mul]

@[simp]
theorem coordU_smul (c : ℝ) (v : Plane) : coordU (c • v) = c * coordU v := by
  simp [coordU, smul_eq_mul]

@[simp]
theorem mkPlane_coord (p : Plane) : mkPlane (coordX p) (coordU p) = p := by
  ext i
  fin_cases i <;> simp [coordX, coordU]

theorem plane_eq_coord_sum (v : Plane) : v = v 0 • basisX + v 1 • basisU := by
  ext i
  fin_cases i <;> simp

theorem linearIndependent_basisX_basisU : LinearIndependent ℝ ![basisX, basisU] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : (∑ j : Fin 2, c j • ![basisX, basisU] j) 0 = (0 : Plane) 0 := congrArg (· 0) hc
  have h1 : (∑ j : Fin 2, c j • ![basisX, basisU] j) 1 = (0 : Plane) 1 := congrArg (· 1) hc
  fin_cases i
  · simpa [Fin.sum_univ_two] using h0
  · simpa [Fin.sum_univ_two] using h1

theorem contDiff_mkPlane : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ mkPlane p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ mkPlane p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • basisX + p.2 • basisU := by
    ext p i
    fin_cases i <;> simp
  rw [h]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

theorem hasFDerivAt_mkPlane (x u : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ mkPlane p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight basisX +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight basisU) (x, u) := by
  have h : (fun p : ℝ × ℝ ↦ mkPlane p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • basisX + p.2 • basisU := by
    ext p i
    fin_cases i <;> simp
  rw [h]
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, u))).smul_const basisX).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, u))).smul_const basisU)

/-- Smoothness on an open set `U : Opens Plane` from `ContDiffOn ℝ ∞` on `Plane`. -/
theorem contMDiff_comp_val_of_contDiffOn {U : Opens Plane} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Plane → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContMDiff I2 𝓘(ℝ, F) ∞ (fun p : U ↦ f p.1) := fun p ↦
  (hf.contDiffAt (U.isOpen.mem_nhds p.2)).contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt

/-- The coordinate vector field `∂_x` on an open subset `U ⊆ ℝ²`. -/
def partialXField (U : Opens Plane) (p : U) : TangentSpace I2 p :=
  (tangentSpaceCastModel I2 p).symm basisX

/-- The coordinate vector field `∂_u` on an open subset `U ⊆ ℝ²`. -/
def partialUField (U : Opens Plane) (p : U) : TangentSpace I2 p :=
  (tangentSpaceCastModel I2 p).symm basisU

@[simp]
theorem partialXField_apply (U : Opens Plane) (p : U) :
    tangentSpaceCastModel I2 p (partialXField U p) = basisX :=
  (tangentSpaceCastModel I2 p).apply_symm_apply basisX

@[simp]
theorem partialUField_apply (U : Opens Plane) (p : U) :
    tangentSpaceCastModel I2 p (partialUField U p) = basisU :=
  (tangentSpaceCastModel I2 p).apply_symm_apply basisU

private theorem mpullback_const_open (U : Opens Plane) (v : Plane) :
    mpullback I2 I2 (Subtype.val : U → Plane)
        (fun y : Plane ↦ (tangentSpaceCastModel I2 y).symm v) =
      fun p : U ↦ (tangentSpaceCastModel I2 p).symm v := by
  funext p
  rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val (I := I2) p,
    ContinuousLinearMap.inverse_equiv]
  simp only [ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]
  rfl

/-- Constant coordinate vector fields on `U : Opens Plane` are smooth sections of `TU`. -/
theorem contMDiff_constField_open (U : Opens Plane) (v : Plane) :
    ContMDiff I2 I2.tangent ∞
      (fun p : U ↦ (⟨p, (tangentSpaceCastModel I2 p).symm v⟩ : TangentBundle I2 U)) := by
  have hconst : ContMDiff I2 I2.tangent ∞
      (fun y : Plane ↦
        (⟨y, (tangentSpaceCastModel I2 y).symm v⟩ : TangentBundle I2 Plane)) := by
    have hv : ContDiff ℝ (∞ : ℕ∞ω) (fun _ : Plane ↦ v) := contDiff_const
    exact (contMDiff_vectorSpace_iff_contDiff (n := (∞ : ℕ∞ω))
      (V := fun y : Plane ↦ (tangentSpaceCastModel I2 y).symm v)).2 hv
  have h := hconst.mpullback_vectorField (contMDiff_subtype_val (I := I2) (U := U))
    (fun p ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val (I := I2) p]
      exact ContinuousLinearMap.isInvertible_equiv) (le_refl ∞)
  simpa only [mpullback_const_open] using h

theorem contMDiff_partialXField (U : Opens Plane) :
    ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (partialXField U p : TangentBundle I2 U)) :=
  contMDiff_constField_open U basisX

theorem contMDiff_partialUField (U : Opens Plane) :
    ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (partialUField U p : TangentBundle I2 U)) :=
  contMDiff_constField_open U basisU

theorem mlieBracket_constField_open (U : Opens Plane) (v w : Plane) (p : U) :
    mlieBracket I2 (fun q : U ↦ (tangentSpaceCastModel I2 q).symm v)
      (fun q : U ↦ (tangentSpaceCastModel I2 q).symm w) p = 0 := by
  let V : Π y : Plane, TangentSpace I2 y := fun y ↦ (tangentSpaceCastModel I2 y).symm v
  let W : Π y : Plane, TangentSpace I2 y := fun y ↦ (tangentSpaceCastModel I2 y).symm w
  have hV : MDifferentiableAt I2 I2.tangent (fun y : Plane ↦ (V y : TangentBundle I2 Plane)) p.1 :=
    (((contMDiff_vectorSpace_iff_contDiff (E := Plane) (n := (1 : ℕ∞ω)) (V := V)).2
      (contDiff_const : ContDiff ℝ (1 : ℕ∞ω) fun _ : Plane ↦ v)) p.1).mdifferentiableAt
      one_ne_zero
  have hW : MDifferentiableAt I2 I2.tangent (fun y : Plane ↦ (W y : TangentBundle I2 Plane)) p.1 :=
    (((contMDiff_vectorSpace_iff_contDiff (E := Plane) (n := (1 : ℕ∞ω)) (V := W)).2
      (contDiff_const : ContDiff ℝ (1 : ℕ∞ω) fun _ : Plane ↦ w)) p.1).mdifferentiableAt
      one_ne_zero
  have h := mpullback_mlieBracket (I := I2) (I' := I2) (f := (Subtype.val : U → Plane))
    (V := V) (W := W) (n := (2 : ℕ∞ω)) hV hW
    ((contMDiff_subtype_val (I := I2) (U := U) (n := (2 : ℕ∞ω))).contMDiffAt)
    (by simp)
  have hzero : mlieBracket I2 V W p.1 = 0 := by
    apply (tangentSpaceCastModel I2 p.1).injective
    have h0 := mlieBracket_const_model_space (𝕜 := ℝ) (F := Plane) v w p.1
    rw [map_zero]
    exact h0
  have hpull0 : mpullback I2 I2 (Subtype.val : U → Plane) (mlieBracket I2 V W) p = 0 := by
    rw [mpullback_apply, hzero, map_zero]
  rw [hpull0, mpullback_const_open, mpullback_const_open] at h
  exact h.symm

@[simp]
theorem mlieBracket_partialXField_partialUField (U : Opens Plane) (p : U) :
    mlieBracket I2 (partialXField U) (partialUField U) p = 0 :=
  mlieBracket_constField_open U basisX basisU p

theorem linearIndependent_partialX_partialU (U : Opens Plane) (p : U) :
    LinearIndependent ℝ ![partialXField U p, partialUField U p] := by
  have h := linearIndependent_basisX_basisU.map'
    (tangentSpaceCastModel I2 p).symm.toLinearMap
    (LinearMap.ker_eq_bot.2 (tangentSpaceCastModel I2 p).symm.injective)
  convert h using 1
  ext i
  fin_cases i <;> rfl

/-- Any tangent vector at `p : U` expands uniquely in `{∂_x, ∂_u}`. -/
theorem tangent_eq_coord_sum (U : Opens Plane) (p : U) (v : TangentSpace I2 p) :
    v = coordX (tangentSpaceCastModel I2 p v) • partialXField U p +
      coordU (tangentSpaceCastModel I2 p v) • partialUField U p := by
  apply (tangentSpaceCastModel I2 p).injective
  simp only [map_add, map_smul, partialXField_apply, partialUField_apply]
  exact plane_eq_coord_sum (tangentSpaceCastModel I2 p v)

/-- Directional derivative `V(f)` of a function `f : M → F` along a vector field `V`. -/
def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Π x : M, TangentSpace I x) (f : M → F) (x : M) : F :=
  mvfderiv I f x (V x)

theorem dirDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Π x : M, TangentSpace I x) (f : M → F) (x : M) :
    dirDeriv V f x = mvfderiv I f x (V x) :=
  rfl

section DirDerivLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem dirDeriv_add_field (V W : Π x : M, TangentSpace I x) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) (x : M) :
    dirDeriv (V + W) f x = dirDeriv V f x + dirDeriv W f x := by
  simp [dirDeriv_def, map_add]

theorem dirDeriv_smul_field (c : M → ℝ) (V : Π x : M, TangentSpace I x) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) (x : M) :
    dirDeriv (fun y ↦ c y • V y) f x = c x • dirDeriv V f x := by
  simp [dirDeriv_def, map_smul]

theorem dirDeriv_const (V : Π x : M, TangentSpace I x) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : M) :
    dirDeriv V (fun _ ↦ c) x = 0 := by
  simp only [dirDeriv_def, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]
  rfl

theorem dirDeriv_add (V : Π x : M, TangentSpace I x) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : M → F} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) :
    dirDeriv V (f + g) x = dirDeriv V f x + dirDeriv V g x := by
  simp [dirDeriv_def, mvfderiv_add hf hg]

theorem dirDeriv_sub (V : Π x : M, TangentSpace I x) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : M → F} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) :
    dirDeriv V (f - g) x = dirDeriv V f x - dirDeriv V g x := by
  simp [dirDeriv_def, mvfderiv_sub hf hg]

theorem dirDeriv_const_smul (V : Π x : M, TangentSpace I x) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {f : M → F} {x : M}
    (hf : MDiffAt f x) :
    dirDeriv V (fun y ↦ c • f y) x = c • dirDeriv V f x := by
  simp [dirDeriv_def, TauCeti.mvfderiv_const_smul hf c]

theorem dirDeriv_mul (V : Π x : M, TangentSpace I x) {f g : M → ℝ} {x : M}
    (hf : MDiffAt f x) (hg : MDiffAt g x) :
    dirDeriv V (f * g) x = f x * dirDeriv V g x + dirDeriv V f x * g x := by
  simp only [dirDeriv_def, mvfderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

theorem dirDeriv_neg (V : Π x : M, TangentSpace I x) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {x : M} :
    dirDeriv V (fun y ↦ -f y) x = -dirDeriv V f x := by
  rw [dirDeriv_def, dirDeriv_def]
  have h : (fun y ↦ -f y) = (-1 : ℝ) • f := funext fun y ↦ by simp
  rw [h, TauCeti.mvfderiv_const_smul_field f x (-1)]
  simp

theorem dirDeriv_exp (V : Π x : M, TangentSpace I x) {f : M → ℝ} {x : M}
    (hf : MDiffAt f x) :
    dirDeriv V (fun y ↦ Real.exp (f y)) x = Real.exp (f x) * dirDeriv V f x := by
  rw [dirDeriv_def, dirDeriv_def]
  have h := congrFun (congrArg DFunLike.coe
    (TauCeti.mvfderiv_scalar_comp hf (Real.differentiableAt_exp))) (V x)
  rw [Function.comp_def, Real.deriv_exp] at h
  exact h.trans (smul_eq_mul _ _)

theorem dirDeriv_log (V : Π x : M, TangentSpace I x) {f : M → ℝ} {x : M}
    (hf : MDiffAt f x) (hfx : f x ≠ 0) :
    dirDeriv V (fun y ↦ Real.log (f y)) x = dirDeriv V f x / f x := by
  rw [dirDeriv_def, dirDeriv_def]
  have h := congrFun (congrArg DFunLike.coe
    (TauCeti.mvfderiv_scalar_comp hf (Real.differentiableAt_log hfx))) (V x)
  rw [Function.comp_def, Real.deriv_log] at h
  change mvfderiv I (fun y ↦ Real.log (f y)) x (V x) = (f x)⁻¹ * mvfderiv I f x (V x) at h
  exact h.trans (by rw [div_eq_inv_mul])

theorem dirDeriv_mlieBracket [CompleteSpace E] [IsManifold I (minSmoothness ℝ 2) M]
    {V W : Π x : M, TangentSpace I x} {f : M → ℝ} {x : M} (hf : CMDiffAt 2 f x)
    (hV : MDiffAt (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDiffAt (fun y ↦ (W y : TangentBundle I M)) x) :
    dirDeriv (mlieBracket I V W) f x =
      dirDeriv V (dirDeriv W f) x - dirDeriv W (dirDeriv V f) x :=
  mvfderiv_mlieBracket (I := I) (V := V) (W := W) hf (by simp) hV hW

theorem contMDiff_dirDeriv [IsManifold I 2 M] {n : ℕ∞ω}
    {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (hV : ContMDiff I I.tangent n (fun y ↦ (V y : TangentBundle I M)))
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I 𝓘(ℝ) n (dirDeriv V f) :=
  (hf.contMDiff_mvfderiv_apply le_rfl).comp hV

end DirDerivLemmas

theorem dirDeriv_comp_val {U : Opens Plane} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : Plane) {f : Plane → F} {p : U} (hf : DifferentiableAt ℝ f p.1) :
    dirDeriv (fun q : U ↦ (tangentSpaceCastModel I2 q).symm v) (fun q : U ↦ f q.1) p =
      fderiv ℝ f p.1 v := by
  have h0 : dirDeriv (fun q : U ↦ (tangentSpaceCastModel I2 q).symm v) (fun q : U ↦ f q.1) p =
      mvfderiv I2 f p.1 ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) p)
        ((tangentSpaceCastModel I2 p).symm v)) := by
    rw [dirDeriv_def, show (fun q : U ↦ f q.1) = f ∘ Subtype.val from rfl,
      mvfderiv_comp_apply p hf.mdifferentiableAt
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  rw [h0, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  have h1 : mvfderiv I2 f p.1 ((tangentSpaceCastModel I2 p).symm v) =
      fderiv ℝ f p.1 ((tangentSpaceCastModel I2 p).symm v) :=
    TauCeti.mvfderiv_eq_fderiv_apply f p.1 _
  rw [h1]
  exact congrArg (fderiv ℝ f p.1) ((tangentSpaceCastModel I2 p).apply_symm_apply v)

@[simp]
theorem dirDeriv_coordX {U : Opens Plane} (V : Π p : U, TangentSpace I2 p) (p : U) :
    dirDeriv V (fun q : U ↦ coordX q.1) p = coordX (tangentSpaceCastModel I2 p (V p)) := by
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL : (fun q : U ↦ coordX q.1) = ⇑L ∘ Subtype.val := rfl
  have h0 : dirDeriv V (fun q : U ↦ coordX q.1) p =
      mvfderiv I2 (⇑L) p.1 ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) p) (V p)) := by
    rw [dirDeriv_def, hL,
      mvfderiv_comp_apply p L.differentiableAt.mdifferentiableAt
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  rw [h0, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  have h1 : mvfderiv I2 (⇑L) p.1 (V p) = fderiv ℝ (⇑L) p.1 (V p) :=
    TauCeti.mvfderiv_eq_fderiv_apply (⇑L) p.1 _
  rw [h1, L.fderiv]
  rfl

@[simp]
theorem dirDeriv_coordU {U : Opens Plane} (V : Π p : U, TangentSpace I2 p) (p : U) :
    dirDeriv V (fun q : U ↦ coordU q.1) p = coordU (tangentSpaceCastModel I2 p (V p)) := by
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hL : (fun q : U ↦ coordU q.1) = ⇑L ∘ Subtype.val := rfl
  have h0 : dirDeriv V (fun q : U ↦ coordU q.1) p =
      mvfderiv I2 (⇑L) p.1 ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) p) (V p)) := by
    rw [dirDeriv_def, hL,
      mvfderiv_comp_apply p L.differentiableAt.mdifferentiableAt
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  rw [h0, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  have h1 : mvfderiv I2 (⇑L) p.1 (V p) = fderiv ℝ (⇑L) p.1 (V p) :=
    TauCeti.mvfderiv_eq_fderiv_apply (⇑L) p.1 _
  rw [h1, L.fderiv]
  rfl

theorem dirDeriv_partialXField_coordX (U : Opens Plane) (p : U) :
    dirDeriv (partialXField U) (fun q : U ↦ coordX q.1) p = 1 := by
  rw [dirDeriv_coordX, partialXField_apply, coordX_basisX]

theorem dirDeriv_partialXField_coordU (U : Opens Plane) (p : U) :
    dirDeriv (partialXField U) (fun q : U ↦ coordU q.1) p = 0 := by
  rw [dirDeriv_coordU, partialXField_apply, coordU_basisX]

theorem dirDeriv_partialUField_coordX (U : Opens Plane) (p : U) :
    dirDeriv (partialUField U) (fun q : U ↦ coordX q.1) p = 0 := by
  rw [dirDeriv_coordX, partialUField_apply, coordX_basisU]

theorem dirDeriv_partialUField_coordU (U : Opens Plane) (p : U) :
    dirDeriv (partialUField U) (fun q : U ↦ coordU q.1) p = 1 := by
  rw [dirDeriv_coordU, partialUField_apply, coordU_basisU]

/-- The vector field `A = ∂_x + φ(x, u) ∂_u` associated to the ODE `du/dx = φ(x, u)`. -/
def odeVecField {U : Opens Plane} (φ : U → ℝ) (p : U) : TangentSpace I2 p :=
  partialXField U p + φ p • partialUField U p

theorem odeVecField_def {U : Opens Plane} (φ : U → ℝ) (p : U) :
    odeVecField φ p = partialXField U p + φ p • partialUField U p :=
  rfl

@[simp]
theorem tangentSpaceCastModel_odeVecField {U : Opens Plane} (φ : U → ℝ) (p : U) :
    tangentSpaceCastModel I2 p (odeVecField φ p) = basisX + φ p • basisU := by
  simp [odeVecField]

theorem coordX_odeVecField {U : Opens Plane} (φ : U → ℝ) (p : U) :
    coordX (tangentSpaceCastModel I2 p (odeVecField φ p)) = 1 := by
  simp [coordX]

theorem coordU_odeVecField {U : Opens Plane} (φ : U → ℝ) (p : U) :
    coordU (tangentSpaceCastModel I2 p (odeVecField φ p)) = φ p := by
  simp [coordU]

theorem odeVecField_ne_zero {U : Opens Plane} (φ : U → ℝ) (p : U) :
    odeVecField φ p ≠ 0 := by
  intro h
  have hx := congrArg (fun v ↦ coordX (tangentSpaceCastModel I2 p v)) h
  simp only [map_zero] at hx
  rw [coordX_odeVecField] at hx
  exact one_ne_zero (hx.trans (by simp [coordX]))

theorem contMDiff_odeVecField {U : Opens Plane} {φ : U → ℝ} (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (odeVecField φ p : TangentBundle I2 U)) :=
  (contMDiff_partialXField U).add_section (hφ.smul_section (contMDiff_partialUField U))

theorem dirDeriv_odeVecField {U : Opens Plane} (φ : U → ℝ) (f : U → ℝ) (p : U) :
    dirDeriv (odeVecField φ) f p =
      dirDeriv (partialXField U) f p + φ p * dirDeriv (partialUField U) f p := by
  change mvfderiv I2 f p (partialXField U p + φ p • partialUField U p) = _
  rw [map_add, map_smul, smul_eq_mul, dirDeriv_def, dirDeriv_def]

/-- A smooth function `f : I → ℝ` on an open interval `I` is a solution of `du/dx = φ` on `I` if
`(t, f t) ∈ U` and `f'(t) = φ(t, f t)` for all `t ∈ I`. -/
structure IsODESolution {U : Opens Plane} (φ : U → ℝ) (f : ℝ → ℝ) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  contDiffOn : ContDiffOn ℝ ∞ f I
  mapsTo : ∀ t ∈ I, mkPlane t (f t) ∈ U
  deriv_eq : ∀ t ∈ I, ∀ h : mkPlane t (f t) ∈ U, deriv f t = φ ⟨mkPlane t (f t), h⟩

/-- The graph curve `γ_f(t) = (t, f t)` in `U`, using a fallback point `p₀` outside the domain. -/
def graphCurve (U : Opens Plane) (p₀ : U) (f : ℝ → ℝ) (t : ℝ) : U := by
  classical
  exact if h : mkPlane t (f t) ∈ U then ⟨mkPlane t (f t), h⟩ else p₀

theorem graphCurve_of_mem {U : Opens Plane} {p₀ : U} {f : ℝ → ℝ} {t : ℝ}
    (ht : mkPlane t (f t) ∈ U) :
    graphCurve U p₀ f t = ⟨mkPlane t (f t), ht⟩ := by
  classical
  simp [graphCurve, ht]

theorem contMDiffOn_graphCurve {U : Opens Plane} {p₀ : U} {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hmem : ∀ t ∈ I, mkPlane t (f t) ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ) I2 ∞ (graphCurve U p₀ f) I := by
  rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff U]
  have hcomp : Set.EqOn (Subtype.val ∘ graphCurve U p₀ f) (fun t ↦ mkPlane t (f t)) I := by
    intro t ht
    simp [graphCurve_of_mem (hmem t ht)]
  refine (contMDiffOn_iff_contDiffOn.2 ?_).congr hcomp
  exact contDiff_mkPlane.contDiffOn.comp (contDiffOn_id.prodMk hf) (mapsTo_univ _ _)

theorem isMIntegralCurveOn_graphCurve_iff {U : Opens Plane} {p₀ : U} {φ : U → ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f I)
    (hmem : ∀ t ∈ I, mkPlane t (f t) ∈ U) :
    IsMIntegralCurveOn (graphCurve U p₀ f) (odeVecField φ) I ↔
      ∀ t ∈ I, ∀ h : mkPlane t (f t) ∈ U, deriv f t = φ ⟨mkPlane t (f t), h⟩ := by
  constructor
  · intro h t ht htU
    have ht_nhds : I ∈ 𝓝 t := hI.mem_nhds ht
    have hcurve := (h t ht).hasMFDerivAt ht_nhds
    have hsub := ((contMDiff_subtype_val (I := I2) (U := U)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp t hcurve
    have hval : (Subtype.val ∘ graphCurve U p₀ f) =ᶠ[𝓝 t] fun r ↦ mkPlane r (f r) := by
      filter_upwards [ht_nhds] with r hr
      simp [graphCurve_of_mem (hmem r hr)]
    have hfd : HasDerivAt f (deriv f t) t :=
      ((hf.contDiffAt ht_nhds).differentiableAt (by simp)).hasDerivAt
    have hmk : HasFDerivAt (fun r ↦ mkPlane r (f r))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (basisX + deriv f t • basisU)) t := by
      have hm := (hasFDerivAt_mkPlane t (f t)).comp t
        ((hasDerivAt_id t).hasFDerivAt.prodMk hfd.hasFDerivAt)
      refine hm.congr_fderiv ?_
      ext
      simp [basisX, basisU]
    have hsub' := (hsub.congr_of_eventuallyEq hval.symm).hasFDerivAt
    have hdx := hmk.unique hsub'
    have hvec : basisX + deriv f t • basisU =
        tangentSpaceCastModel I2 (⟨mkPlane t (f t), htU⟩ : U)
          (odeVecField φ (⟨mkPlane t (f t), htU⟩ : U)) := by
      have h1 := DFunLike.congr_fun hdx 1
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at h1
      have h1' : (tangentSpaceCastModel I2 (⟨mkPlane t (f t), htU⟩ : U))
          (odeVecField φ (⟨mkPlane t (f t), htU⟩ : U)) =
          ((tangentSpaceCast I2 ((Subtype.val ∘ graphCurve U p₀ f) t)
              (mkPlane t (f t))).toContinuousLinearMap ∘L
            mfderiv I2 I2 (Subtype.val : U → Plane) (graphCurve U p₀ f t) ∘L
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (odeVecField φ (graphCurve U p₀ f t))) 1 := by
        have hgt : graphCurve U p₀ f t = (⟨mkPlane t (f t), htU⟩ : U) := graphCurve_of_mem htU
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
          TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_coe]
        have hop : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2)
            (graphCurve U p₀ f t)) (odeVecField φ (graphCurve U p₀ f t)) =
            (odeVecField φ (graphCurve U p₀ f t) : TangentSpace I2 (graphCurve U p₀ f t).1) :=
          TauCeti.Manifold.tangentSpaceOpenEquiv_apply _ _
        rw [hop]
        change (tangentSpaceCastModel I2 (⟨mkPlane t (f t), htU⟩ : U))
            (odeVecField φ (⟨mkPlane t (f t), htU⟩ : U)) =
            tangentSpaceCast I2 ((Subtype.val ∘ graphCurve U p₀ f) t) (mkPlane t (f t))
              (odeVecField φ (graphCurve U p₀ f t))
        have hcast : ∀ (q : U) (hq : q = (⟨mkPlane t (f t), htU⟩ : U)),
            tangentSpaceCastModel I2 (⟨mkPlane t (f t), htU⟩ : U)
              (odeVecField φ (⟨mkPlane t (f t), htU⟩ : U)) =
            tangentSpaceCast I2 (Subtype.val q) (mkPlane t (f t)) (odeVecField φ q) := by
          intro q hq
          subst hq
          rfl
        exact hcast (graphCurve U p₀ f t) hgt
      exact h1.trans h1'.symm
    have hcu := congrArg coordU hvec
    simpa [coordU] using hcu
  · intro h t ht
    have ht_nhds : I ∈ 𝓝 t := hI.mem_nhds ht
    have hfd : HasDerivAt f (deriv f t) t :=
      ((hf.contDiffAt ht_nhds).differentiableAt (by simp)).hasDerivAt
    have hmk : HasDerivAt (fun r ↦ mkPlane r (f r)) (basisX + deriv f t • basisU) t := by
      have hm := ((hasFDerivAt_mkPlane t (f t)).comp t
        ((hasDerivAt_id t).hasFDerivAt.prodMk hfd.hasFDerivAt)).hasDerivAt
      refine hm.congr_deriv ?_
      ext i
      fin_cases i <;> simp [basisX, basisU]
    have hval : (Subtype.val ∘ graphCurve U p₀ f) =ᶠ[𝓝 t] fun r ↦ mkPlane r (f r) := by
      filter_upwards [ht_nhds] with r hr
      simp [graphCurve_of_mem (hmem r hr)]
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I2 (Subtype.val ∘ graphCurve U p₀ f) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (basisX + deriv f t • basisU)) :=
      (hmk.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hval
    have hmd_graph : MDifferentiableAt 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t := by
      have hsub_at : ContMDiffAt 𝓘(ℝ, ℝ) I2 ∞ (graphCurve U p₀ f) t :=
        ((contMDiffOn_graphCurve hf hmem).contMDiffAt ht_nhds)
      exact hsub_at.mdifferentiableAt (by simp)
    have hmfd := hcomp.mfderiv
    have hcomp_eq : mfderiv 𝓘(ℝ, ℝ) I2 (Subtype.val ∘ graphCurve U p₀ f) t =
        (mfderiv I2 I2 (Subtype.val : U → Plane) (graphCurve U p₀ f t)).comp
          (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t) :=
      mfderiv_comp t ((contMDiff_subtype_val (I := I2) (U := U)).mdifferentiableAt
        one_ne_zero) hmd_graph
    have hvel := DFunLike.congr_fun (hmfd.symm.trans hcomp_eq) (1 : ℝ)
    change (1 : ℝ) • (basisX + deriv f t • basisU) =
        mfderiv I2 I2 (Subtype.val : U → Plane) (graphCurve U p₀ f t)
          (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t (1 : ℝ)) at hvel
    rw [one_smul, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hvel
    have hvel' : tangentSpaceCastModel I2 (graphCurve U p₀ f t)
        (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t (1 : ℝ)) =
        basisX + deriv f t • basisU := hvel.symm
    have hode : mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t (1 : ℝ) =
        odeVecField φ (graphCurve U p₀ f t) := by
      apply (tangentSpaceCastModel I2 (graphCurve U p₀ f t)).injective
      rw [hvel', graphCurve_of_mem (hmem t ht), tangentSpaceCastModel_odeVecField,
        h t ht (hmem t ht)]
    have hasm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) I t
        (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t) :=
      hmd_graph.hasMFDerivAt.hasMFDerivWithinAt
    refine hasm.congr_mfderiv (ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_)
    have hsmul : x • (1 : ℝ) = x := mul_one x
    have hmap : mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t x =
        x • mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t (1 : ℝ) := by
      calc mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t x
          = mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t (x • (1 : ℝ)) := by rw [hsmul]
        _ = x • mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t (1 : ℝ) :=
            (mfderiv 𝓘(ℝ, ℝ) I2 (graphCurve U p₀ f) t).map_smul x (1 : ℝ)
    rw [hmap, hode]
    rfl

end PlanarSetup

/-! ### First Integrals, Differential Forms, and Integrating Factors -/

section FormsAndSymmetries

/-- `F` is a first integral of a vector field `A` if `F` is smooth and `A(F) = 0`. -/
def IsFirstIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (A : Π x : M, TangentSpace I x) (F : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ F ∧ ∀ x : M, dirDeriv A F x = 0

theorem isFirstIntegral_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (A : Π x : M, TangentSpace I x) (F : M → ℝ) :
    IsFirstIntegral A F ↔ ContMDiff I 𝓘(ℝ) ∞ F ∧ ∀ x : M, dirDeriv A F x = 0 :=
  Iff.rfl

/-- A first integral `F` is constant along every integral curve of `A`. -/
theorem IsFirstIntegral.const_along_integralCurve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {A : Π x : M, TangentSpace I x} {F : M → ℝ}
    (hF : IsFirstIntegral A F) {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s) (ho : IsOpen s)
    (hγ : IsMIntegralCurveOn γ A s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    F (γ t₁) = F (γ t₂) := by
  have hd : ∀ t ∈ s, HasDerivAt (F ∘ γ) 0 t := by
    intro t ht
    have h1 := TauCeti.Manifold.hasDerivAt_comp_curve (hF.1.mdifferentiable (by simp) (γ t))
      ((hγ t ht).hasMFDerivAt (ho.mem_nhds ht))
    have hz : mvfderiv I F (γ t) (A (γ t)) = 0 := hF.2 (γ t)
    rwa [hz] at h1
  exact ho.is_const_of_deriv_eq_zero hs
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

theorem contMDiff_coordX (U : Opens Plane) :
    ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ coordX p.1) := by
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL : (fun p : U ↦ coordX p.1) = ⇑L ∘ Subtype.val := rfl
  rw [hL]
  exact L.contDiff.contMDiff.comp contMDiff_subtype_val

theorem contMDiff_coordU (U : Opens Plane) :
    ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ coordU p.1) := by
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hL : (fun p : U ↦ coordU p.1) = ⇑L ∘ Subtype.val := rfl
  rw [hL]
  exact L.contDiff.contMDiff.comp contMDiff_subtype_val

/-- The coordinate `1`-form `dx` on `U : Opens Plane`. -/
def dxForm (U : Opens Plane) : TauCeti.SmoothForm I2 U ℝ 1 :=
  TauCeti.mextDerivₗ I2 0 (TauCeti.SmoothForm.ofFunction (I := I2)
    ⟨fun p : U ↦ coordX p.1, contMDiff_coordX U⟩)

/-- The coordinate `1`-form `du` on `U : Opens Plane`. -/
def duForm (U : Opens Plane) : TauCeti.SmoothForm I2 U ℝ 1 :=
  TauCeti.mextDerivₗ I2 0 (TauCeti.SmoothForm.ofFunction (I := I2)
    ⟨fun p : U ↦ coordU p.1, contMDiff_coordU U⟩)

@[simp]
theorem dxForm_apply (U : Opens Plane) (p : U) (v : TangentSpace I2 p) :
    (dxForm U).1 p ![v] = coordX (tangentSpaceCastModel I2 p v) := by
  let fx : C^∞⟮I2, U; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun q : U ↦ coordX q.1, contMDiff_coordX U⟩
  have h1 : (TauCeti.SmoothForm.ofFunction (I := I2) fx :
      TauCeti.RoughForm I2 U ℝ 0) =
      TauCeti.RoughForm.ofFunction I2 fun q : U ↦ coordX q.1 := by
    rw [TauCeti.SmoothForm.coe_ofFunction]
    rfl
  change (TauCeti.mextDerivₗ I2 0 (TauCeti.SmoothForm.ofFunction (I := I2) fx)).1 p ![v] = _
  rw [TauCeti.mextDerivₗ_apply, h1, TauCeti.mextDeriv_ofFunction_apply]
  exact dirDeriv_coordX (fun _ ↦ v) p

@[simp]
theorem duForm_apply (U : Opens Plane) (p : U) (v : TangentSpace I2 p) :
    (duForm U).1 p ![v] = coordU (tangentSpaceCastModel I2 p v) := by
  let fu : C^∞⟮I2, U; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun q : U ↦ coordU q.1, contMDiff_coordU U⟩
  have h1 : (TauCeti.SmoothForm.ofFunction (I := I2) fu :
      TauCeti.RoughForm I2 U ℝ 0) =
      TauCeti.RoughForm.ofFunction I2 fun q : U ↦ coordU q.1 := by
    rw [TauCeti.SmoothForm.coe_ofFunction]
    rfl
  change (TauCeti.mextDerivₗ I2 0 (TauCeti.SmoothForm.ofFunction (I := I2) fu)).1 p ![v] = _
  rw [TauCeti.mextDerivₗ_apply, h1, TauCeti.mextDeriv_ofFunction_apply]
  exact dirDeriv_coordU (fun _ ↦ v) p

/-- The standard area `2`-form `Ω = dx ∧ du` on `U : Opens Plane`. -/
def stdAreaForm (U : Opens Plane) : TauCeti.SmoothForm I2 U ℝ 2 :=
  TauCeti.SmoothForm.wedge (dxForm U) (duForm U)

@[simp]
theorem stdAreaForm_apply (U : Opens Plane) (p : U) (v w : TangentSpace I2 p) :
    (stdAreaForm U).1 p ![v, w] =
      coordX (tangentSpaceCastModel I2 p v) * coordU (tangentSpaceCastModel I2 p w) -
        coordX (tangentSpaceCastModel I2 p w) * coordU (tangentSpaceCastModel I2 p v) := by
  simp [stdAreaForm, TauCeti.SmoothForm.wedge_apply_one_one]

theorem stdAreaForm_partialX_partialU (U : Opens Plane) (p : U) :
    (stdAreaForm U).1 p ![partialXField U p, partialUField U p] = 1 := by
  simp

/-- The characteristic `1`-form `ω = i_A Ω = -φ dx + du` of the ODE `du/dx = φ`. -/
def odeForm {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    TauCeti.SmoothForm I2 U ℝ 1 :=
  ⟨TauCeti.RoughForm.interior (odeVecField φ) (stdAreaForm U).1,
    ((stdAreaForm U).isSmoothForm.interior (contMDiff_odeVecField hφ)).mem_smoothBundleForms⟩

@[simp]
theorem odeForm_apply {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : U) (v : TangentSpace I2 p) :
    (odeForm φ hφ).1 p ![v] =
      -φ p * coordX (tangentSpaceCastModel I2 p v) +
        coordU (tangentSpaceCastModel I2 p v) := by
  rw [odeForm, TauCeti.RoughForm.interior_apply]
  have hvec : Matrix.vecCons (odeVecField φ p) ![v] = ![odeVecField φ p, v] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, stdAreaForm_apply]
  simp only [coordX_odeVecField, coordU_odeVecField]
  ring

theorem odeForm_odeVecField {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : U) : (odeForm φ hφ).1 p ![odeVecField φ p] = 0 := by
  simp only [odeForm_apply, coordX_odeVecField, coordU_odeVecField]
  ring

theorem odeForm_partialUField {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : U) : (odeForm φ hφ).1 p ![partialUField U p] = 1 := by
  simp

/-- A smooth function `μ : U → ℝ` is an integrating factor for `ω` if `μ ω` is closed
(`d(μ ω) = 0`), matching `dF = μ ω` locally (and the paper's `d(μ ω) = 0`). -/
def IsIntegratingFactor {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (μ : U → ℝ) : Prop :=
  ContMDiff I2 𝓘(ℝ) ∞ μ ∧
    TauCeti.mextDeriv (fun p : U ↦ μ p • (odeForm φ hφ).1 p) = 0

theorem isIntegratingFactor_iff {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (μ : U → ℝ) :
    IsIntegratingFactor φ hφ μ ↔
      ContMDiff I2 𝓘(ℝ) ∞ μ ∧
        TauCeti.mextDeriv (fun p : U ↦ μ p • (odeForm φ hφ).1 p) = 0 :=
  Iff.rfl

/-- Exact exterior derivative of `μ ω` on `U : Opens Plane`:
`d(μ ω) = (A(μ) + φ_u μ) dx ∧ du`. -/
theorem mextDeriv_smul_odeForm {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {μ : U → ℝ} (hμ : ContMDiff I2 𝓘(ℝ) ∞ μ) (p : U) :
    TauCeti.mextDeriv (fun q : U ↦ μ q • (odeForm φ hφ).1 q) p
        ![partialXField U p, partialUField U p] =
      dirDeriv (odeVecField φ) μ p + dirDeriv (partialUField U) φ p * μ p := by
  have hω_md := (odeForm φ hφ).mdifferentiable
  have hμ_md := hμ.mdifferentiable (by simp)
  rw [TauCeti.mextDeriv_fun_smul_apply (hμ_md p) (hω_md p)]
  have hdω : TauCeti.mextDeriv (odeForm φ hφ).1 p ![partialXField U p, partialUField U p] =
      dirDeriv (partialUField U) φ p := by
    rw [TauCeti.SmoothForm.mextDeriv_apply_one
      ((contMDiff_partialXField U).mdifferentiable (by simp) p)
      ((contMDiff_partialUField U).mdifferentiable (by simp) p)]
    simp only [odeForm_apply, partialXField_apply, partialUField_apply, coordX_basisX,
      coordU_basisX, coordX_basisU, coordU_basisU, mul_one, mul_zero, add_zero, zero_add,
      mlieBracket_partialXField_partialUField]
    have hconst : mvfderiv I2 (fun _ : U ↦ (1 : ℝ)) p (partialXField U p) = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]
      rfl
    have hneg : mvfderiv I2 (fun y : U ↦ -φ y) p (partialUField U p) =
        -dirDeriv (partialUField U) φ p := by
      rw [← dirDeriv_def, dirDeriv_neg]
    simp only [neg_mul] at hneg ⊢
    rw [hconst, hneg]
    have h0' : (odeForm φ hφ).1 p ![0] = 0 := by simp [coordX, coordU]
    have h0'' : -(φ p * coordX (tangentSpaceCastModel I2 p 0)) +
        coordU (tangentSpaceCastModel I2 p 0) = (odeForm φ hφ).1 p ![0] := by
      rw [odeForm_apply]
      ring
    rw [h0'', h0', sub_zero, zero_sub, neg_neg]
  rw [hdω, odeForm_apply, odeForm_apply]
  simp only [partialXField_apply, partialUField_apply, coordX_basisX, coordU_basisX,
    coordX_basisU, coordU_basisU, mul_one, mul_zero, add_zero, zero_add, ← dirDeriv_def]
  rw [dirDeriv_odeVecField]
  ring

theorem isIntegratingFactor_iff_pde {U : Opens Plane} (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    {μ : U → ℝ} (hμ : ContMDiff I2 𝓘(ℝ) ∞ μ) :
    IsIntegratingFactor φ hφ μ ↔
      ∀ p : U, dirDeriv (odeVecField φ) μ p + dirDeriv (partialUField U) φ p * μ p = 0 := by
  rw [isIntegratingFactor_iff]
  refine ⟨fun ⟨_, hcl⟩ p ↦ ?_, fun hpde ↦ ⟨hμ, funext fun p ↦ ?_⟩⟩
  · have h := congrArg (fun α : TauCeti.RoughForm I2 U ℝ 2 ↦
      α p ![partialXField U p, partialUField U p]) hcl
    simpa [mextDeriv_smul_odeForm φ hφ hμ p] using h
  · ext v
    have h0 := tangent_eq_coord_sum U p (v 0)
    have h1 := tangent_eq_coord_sum U p (v 1)
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    set a₀ := coordX (tangentSpaceCastModel I2 p (v 0))
    set b₀ := coordU (tangentSpaceCastModel I2 p (v 0))
    set a₁ := coordX (tangentSpaceCastModel I2 p (v 1))
    set b₁ := coordU (tangentSpaceCastModel I2 p (v 1))
    let α := TauCeti.mextDeriv (fun q : U ↦ μ q • (odeForm φ hφ).1 q) p
    have hskew (x y : TangentSpace I2 p) : α ![x, y] = -α ![y, x] := by
      have hs := α.map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)
      have hswap' : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
        ext i; fin_cases i <;> rfl
      rw [ContinuousAlternatingMap.coe_toAlternatingMap] at hs
      rw [hswap'] at hs
      linarith
    have hself (x : TangentSpace I2 p) : α ![x, x] = 0 := by
      have h := hskew x x
      linarith
    have hlin_l (c₁ c₂ : ℝ) (x₁ x₂ y : TangentSpace I2 p) :
        α ![c₁ • x₁ + c₂ • x₂, y] = c₁ * α ![x₁, y] + c₂ * α ![x₂, y] := by
      have ha := α.toAlternatingMap.map_vecCons_add ![y] (c₁ • x₁) (c₂ • x₂)
      have hs1 := α.toAlternatingMap.map_vecCons_smul ![y] c₁ x₁
      have hs2 := α.toAlternatingMap.map_vecCons_smul ![y] c₂ x₂
      have hv0 : Matrix.vecCons (c₁ • x₁ + c₂ • x₂) ![y] = ![c₁ • x₁ + c₂ • x₂, y] := by
        ext i; fin_cases i <;> rfl
      have hv1 : Matrix.vecCons (c₁ • x₁) ![y] = ![c₁ • x₁, y] := by
        ext i; fin_cases i <;> rfl
      have hv2 : Matrix.vecCons (c₂ • x₂) ![y] = ![c₂ • x₂, y] := by
        ext i; fin_cases i <;> rfl
      have hv1' : Matrix.vecCons x₁ ![y] = ![x₁, y] := by
        ext i; fin_cases i <;> rfl
      have hv2' : Matrix.vecCons x₂ ![y] = ![x₂, y] := by
        ext i; fin_cases i <;> rfl
      change α.toAlternatingMap ![c₁ • x₁ + c₂ • x₂, y] =
        c₁ * α.toAlternatingMap ![x₁, y] + c₂ * α.toAlternatingMap ![x₂, y]
      rw [← hv0, ha, hv1, hv2, ← hv1, ← hv2, hs1, hs2, hv1', hv2']
      simp [smul_eq_mul]
    have hlin_r (c₁ c₂ : ℝ) (x y₁ y₂ : TangentSpace I2 p) :
        α ![x, c₁ • y₁ + c₂ • y₂] = c₁ * α ![x, y₁] + c₂ * α ![x, y₂] := by
      rw [hskew, hlin_l, hskew y₁ x, hskew y₂ x]
      ring
    have hexp : α ![v 0, v 1] =
        (a₀ * b₁ - a₁ * b₀) * α ![partialXField U p, partialUField U p] := by
      conv_lhs => rw [h0, h1]
      rw [hlin_l, hlin_r, hlin_r, hself (partialXField U p), hself (partialUField U p),
        hskew (partialUField U p) (partialXField U p)]
      ring
    change α ![v 0, v 1] = 0
    rw [hexp]
    have hpde0 : α ![partialXField U p, partialUField U p] = 0 := by
      rw [show α ![partialXField U p, partialUField U p] =
          TauCeti.mextDeriv (fun q : U ↦ μ q • (odeForm φ hφ).1 q) p
            ![partialXField U p, partialUField U p] from rfl,
        mextDeriv_smul_odeForm φ hφ hμ p, hpde p]
    rw [hpde0, mul_zero]

/-- Local quadrature via the Poincaré lemma: an integrating factor `μ` yields a smooth local
primitive `F` satisfying `dF = μ ω` near every point `p₀ ∈ U`, and hence a local first integral
of `A = ∂_x + φ ∂_u`. -/
theorem exists_nhds_firstIntegral_of_isIntegratingFactor {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {μ : U → ℝ} (hμ : IsIntegratingFactor φ hφ μ) (p₀ : U) :
    ∃ W ∈ 𝓝 p₀, ∃ F : U → ℝ, ContMDiff I2 𝓘(ℝ) ∞ F ∧
      ∀ p ∈ W, (∀ v : TangentSpace I2 p, mvfderiv I2 F p v = μ p * (odeForm φ hφ).1 p ![v]) ∧
        dirDeriv (odeVecField φ) F p = 0 := by
  let θ : TauCeti.SmoothForm I2 U ℝ 1 :=
    ⟨fun p ↦ μ p • (odeForm φ hφ).1 p,
      ((odeForm φ hφ).isSmoothForm.fun_smul hμ.1).mem_smoothBundleForms⟩
  have hcl : ∀ᶠ y in 𝓝 p₀, TauCeti.mextDeriv θ.1 y = 0 :=
    Eventually.of_forall fun y ↦ congrFun hμ.2 y
  have hθr : TauCeti.IsSmoothForm I2 (⊤ : ℕ∞) θ.1 := by
    rw [← show ((⊤ : ℕ∞) : WithTop ℕ∞) = ∞ from rfl]
    exact θ.isSmoothForm
  obtain ⟨W, hW, ψ, hψ, hdψ⟩ := TauCeti.exists_mextDeriv_eq_nhds (r := ⊤) le_top hθr hcl
  refine ⟨W, hW, fun p ↦ ψ p 0, ?_, fun p hp ↦ ⟨fun v ↦ ?_, ?_⟩⟩
  · have hψ0 : TauCeti.RoughForm.ofFunction I2 (fun p ↦ ψ p 0) = ψ :=
      (TauCeti.RoughForm.eq_ofFunction ψ).symm
    have hsm : TauCeti.IsSmoothForm I2 ∞ (TauCeti.RoughForm.ofFunction I2 (fun p ↦ ψ p 0)) := by
      simpa only [hψ0] using hψ
    exact (TauCeti.isSmoothForm_ofFunction_iff.mp hsm)
  · have hd := congrArg (fun α : TangentSpace I2 p [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![v]) (hdψ p hp)
    have hψ0 : TauCeti.RoughForm.ofFunction I2 (fun q ↦ ψ q 0) = ψ :=
      (TauCeti.RoughForm.eq_ofFunction ψ).symm
    rw [← hψ0, TauCeti.mextDeriv_ofFunction] at hd
    simpa [θ] using hd
  · have hd := congrArg (fun α : TangentSpace I2 p [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![odeVecField φ p])
      (hdψ p hp)
    have hψ0 : TauCeti.RoughForm.ofFunction I2 (fun q ↦ ψ q 0) = ψ :=
      (TauCeti.RoughForm.eq_ofFunction ψ).symm
    rw [← hψ0, TauCeti.mextDeriv_ofFunction] at hd
    rw [dirDeriv_def]
    have hd' : mvfderiv I2 (fun q ↦ ψ q 0) p (odeVecField φ p) =
        μ p * (odeForm φ hφ).1 p ![odeVecField φ p] := by
      simpa [θ] using hd
    simpa only [odeForm_odeVecField, mul_zero] using hd'

/-- The flow of `A` preserves the rescaled area form `μ Ω` (`L_A(μ Ω) = 0`) whenever `μ` is an
integrating factor of `ω`. -/
theorem mlieDerivForm_odeVecField_smul_stdAreaForm_eq_zero {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {μ : U → ℝ} (hμ : IsIntegratingFactor φ hφ μ) :
    TauCeti.mlieDerivForm (odeVecField φ) (fun p : U ↦ μ p • (stdAreaForm U).1 p) = 0 := by
  have hsm : TauCeti.IsSmoothForm I2 ∞ (fun p : U ↦ μ p • (stdAreaForm U).1 p) :=
    (stdAreaForm U).isSmoothForm.fun_smul hμ.1
  let σ : TauCeti.SmoothForm I2 U ℝ 2 := ⟨_, hsm.mem_smoothBundleForms⟩
  have hmd : MDifferentiable I2 (I2.prod 𝓘(ℝ, Plane [⋀^Fin 2]→L[ℝ] ℝ))
      (fun p : U ↦ TotalSpace.mk' (Plane [⋀^Fin 2]→L[ℝ] ℝ) p (μ p • (stdAreaForm U).1 p)) :=
    σ.mdifferentiable
  have hA : MDifferentiable I2 I2.tangent
      (fun p : U ↦ (odeVecField φ p : TangentBundle I2 U)) :=
    (contMDiff_odeVecField hφ).mdifferentiable (by simp)
  have hclosed : TauCeti.mextDeriv (fun p : U ↦ μ p • (stdAreaForm U).1 p) = 0 :=
    TauCeti.mextDeriv_eq_zero_of_finrank_le (by simp) _
  rw [TauCeti.mlieDerivForm_eq_mextDeriv_interior hmd hA hclosed]
  have hinter : TauCeti.RoughForm.interior (odeVecField φ)
      (fun p : U ↦ μ p • (stdAreaForm U).1 p) = fun p : U ↦ μ p • (odeForm φ hφ).1 p := by
    ext p v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, TauCeti.RoughForm.interior_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact congrArg (μ p * ·) (TauCeti.RoughForm.interior_apply _ _ _ _).symm
  rw [hinter]
  exact hμ.2

/-- A vector field `V` on `U` is a **Lie point symmetry** of `du/dx = φ` if `[V, A] = ρ A`
for some smooth function `ρ : U → ℝ`. -/
def IsLiePointSymmetry {U : Opens Plane} (φ : U → ℝ) (V : Π p : U, TangentSpace I2 p) : Prop :=
  ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)) ∧
    ∃ ρ : U → ℝ, ContMDiff I2 𝓘(ℝ) ∞ ρ ∧
      ∀ p : U, mlieBracket I2 V (odeVecField φ) p = ρ p • odeVecField φ p

theorem isLiePointSymmetry_iff {U : Opens Plane} (φ : U → ℝ) (V : Π p : U, TangentSpace I2 p) :
    IsLiePointSymmetry φ V ↔
      ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (V p : TangentBundle I2 U)) ∧
        ∃ ρ : U → ℝ, ContMDiff I2 𝓘(ℝ) ∞ ρ ∧
          ∀ p : U, mlieBracket I2 V (odeVecField φ) p = ρ p • odeVecField φ p :=
  Iff.rfl

/-- Two vector fields `X` and `Y` on `U` are pointwise linearly independent everywhere on `U`. -/
def IsPointwiseIndep {U : Opens Plane} (X Y : Π p : U, TangentSpace I2 p) : Prop :=
  ∀ p : U, LinearIndependent ℝ ![X p, Y p]

theorem isPointwiseIndep_iff {U : Opens Plane} (X Y : Π p : U, TangentSpace I2 p) :
    IsPointwiseIndep X Y ↔ ∀ p : U, LinearIndependent ℝ ![X p, Y p] :=
  Iff.rfl

/-- Given a smooth vector field `X` pointwise linearly independent of `A`, a smooth function `δ`
is a **symmetrizing factor** for `X` with respect to `du/dx = φ` if `δ X` is a Lie point
symmetry of `du/dx = φ`. -/
def IsSymmetrizingFactor {U : Opens Plane} (φ : U → ℝ) (X : Π p : U, TangentSpace I2 p)
    (δ : U → ℝ) : Prop :=
  ContMDiff I2 𝓘(ℝ) ∞ δ ∧ IsLiePointSymmetry φ (fun p : U ↦ δ p • X p)

theorem isSymmetrizingFactor_iff {U : Opens Plane} (φ : U → ℝ) (X : Π p : U, TangentSpace I2 p)
    (δ : U → ℝ) :
    IsSymmetrizingFactor φ X δ ↔
      ContMDiff I2 𝓘(ℝ) ∞ δ ∧ IsLiePointSymmetry φ (fun p : U ↦ δ p • X p) :=
  Iff.rfl

private theorem mlieBracket_smul_left_vecField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] {f : M → ℝ} {V W : Π x : M, TangentSpace I x} {x : M}
    (hf : MDiffAt f x) (hV : MDiffAt (T% V) x) :
    mlieBracket I (fun y ↦ f y • V y) W x =
      f x • mlieBracket I V W x - dirDeriv W f x • V x := by
  have h := mlieBracket_smul_left (I := I) (f := f) (V := V) (W := W) hf hV
  change mlieBracket I (f • V) W x = _
  rw [h, sub_eq_add_neg, add_comm]
  congr 1
  have hd : mvfderiv I f x (W x) = dirDeriv W f x := rfl
  rw [← hd]
  exact neg_smul _ _

/-- Any vector field `X` satisfying `i_X ω = 1` is pointwise linearly independent of `A`. -/
theorem isPointwiseIndep_of_odeForm_eq_one {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {X : Π p : U, TangentSpace I2 p}
    (hωX : ∀ p : U, (odeForm φ hφ).1 p ![X p] = 1) :
    IsPointwiseIndep X (odeVecField φ) := by
  intro p
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : c 0 • X p + c 1 • odeVecField φ p = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc
  have hω0 : (odeForm φ hφ).1 p ![c 0 • X p + c 1 • odeVecField φ p] = 0 := by
    rw [hsum]
    simp [coordX, coordU]
  have hadd := ((odeForm φ hφ).1 p).toAlternatingMap.map_vecCons_add ![]
    (c 0 • X p) (c 1 • odeVecField φ p)
  have hs0 := ((odeForm φ hφ).1 p).toAlternatingMap.map_vecCons_smul ![] (c 0) (X p)
  have hs1 := ((odeForm φ hφ).1 p).toAlternatingMap.map_vecCons_smul ![] (c 1) (odeVecField φ p)
  have hc0 : c 0 = 0 := by
    have hvsum : Matrix.vecCons (c 0 • X p + c 1 • odeVecField φ p) ![] =
        ![c 0 • X p + c 1 • odeVecField φ p] := by ext j; fin_cases j; rfl
    have hv0 : Matrix.vecCons (c 0 • X p) ![] = ![c 0 • X p] := by ext j; fin_cases j; rfl
    have hv1 : Matrix.vecCons (c 1 • odeVecField φ p) ![] = ![c 1 • odeVecField φ p] := by
      ext j; fin_cases j; rfl
    have hvX : Matrix.vecCons (X p) ![] = ![X p] := by ext j; fin_cases j; rfl
    have hvA : Matrix.vecCons (odeVecField φ p) ![] = ![odeVecField φ p] := by
      ext j; fin_cases j; rfl
    change ((odeForm φ hφ).1 p).toAlternatingMap ![c 0 • X p + c 1 • odeVecField φ p] = 0 at hω0
    rw [← hvsum, hadd, hv0, hv1, ← hv0, ← hv1, hs0, hs1, hvX, hvA] at hω0
    have hω0' : c 0 * (odeForm φ hφ).1 p ![X p] + c 1 * (odeForm φ hφ).1 p ![odeVecField φ p] = 0 :=
      hω0
    rw [hωX p, odeForm_odeVecField φ hφ p] at hω0'
    linarith
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hsum
    by_contra h1
    exact odeVecField_ne_zero φ p ((smul_eq_zero.mp hsum).resolve_left h1)
  fin_cases i
  · exact hc0
  · exact hc1

/-- For a smooth vector field `X` with `i_X ω = 1` and a nowhere-vanishing smooth function
`δ : U → ℝ`, `δ` is a symmetrizing factor of `X` with respect to `du/dx = φ` iff `1 / δ` is an
integrating factor of `ω = -φ dx + du`. -/
theorem isSymmetrizingFactor_iff_inv_isIntegratingFactor {U : Opens Plane} (φ : U → ℝ)
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) {X : Π p : U, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (X p : TangentBundle I2 U)))
    (hωX : ∀ p : U, (odeForm φ hφ).1 p ![X p] = 1)
    {δ : U → ℝ} (hδ : ContMDiff I2 𝓘(ℝ) ∞ δ) (hδ0 : ∀ p : U, δ p ≠ 0) :
    IsSymmetrizingFactor φ X δ ↔ IsIntegratingFactor φ hφ (fun p ↦ (δ p)⁻¹) := by
  have hinv_sm : ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ (δ p)⁻¹) := fun p ↦
    (hδ p).inv₀ (hδ0 p)
  have hωXA (p : U) : (odeForm φ hφ).1 p ![mlieBracket I2 X (odeVecField φ) p] =
      dirDeriv (partialUField U) φ p := by
    have hX_md := hX.mdifferentiable (by simp) p
    have hA_md := (contMDiff_odeVecField hφ).mdifferentiable (by simp) p
    have hω_md := (odeForm φ hφ).mdifferentiableAt p
    have hc := TauCeti.mextDeriv_apply_one hω_md hX_md hA_md
    have h0 : mvfderiv I2 (fun q : U ↦ (odeForm φ hφ).1 q ![odeVecField φ q]) p (X p) = 0 := by
      have hfun : (fun q : U ↦ (odeForm φ hφ).1 q ![odeVecField φ q]) = fun _ ↦ 0 :=
        funext fun q ↦ odeForm_odeVecField φ hφ q
      have hc0 : mvfderiv I2 (fun _ : U ↦ (0 : ℝ)) p (X p) = 0 := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]
        rfl
      rw [hfun]
      exact hc0
    have h1 : mvfderiv I2 (fun q : U ↦ (odeForm φ hφ).1 q ![X q]) p (odeVecField φ p) = 0 := by
      have hfun : (fun q : U ↦ (odeForm φ hφ).1 q ![X q]) = fun _ ↦ 1 :=
        funext fun q ↦ hωX q
      have hc1 : mvfderiv I2 (fun _ : U ↦ (1 : ℝ)) p (odeVecField φ p) = 0 := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]
        rfl
      rw [hfun]
      exact hc1
    rw [h0, h1, sub_zero, zero_sub] at hc
    have hdω_basis : TauCeti.mextDeriv (odeForm φ hφ).1 p ![partialXField U p, partialUField U p] =
        dirDeriv (partialUField U) φ p := by
      rw [TauCeti.SmoothForm.mextDeriv_apply_one
        ((contMDiff_partialXField U).mdifferentiable (by simp) p)
        ((contMDiff_partialUField U).mdifferentiable (by simp) p)]
      simp only [odeForm_apply, partialXField_apply, partialUField_apply, coordX_basisX,
        coordU_basisX, coordX_basisU, coordU_basisU, mul_one, mul_zero, add_zero, zero_add,
        mlieBracket_partialXField_partialUField]
      have hconst : mvfderiv I2 (fun _ : U ↦ (1 : ℝ)) p (partialXField U p) = 0 := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]
        rfl
      have hneg : mvfderiv I2 (fun y : U ↦ -φ y) p (partialUField U p) =
          -dirDeriv (partialUField U) φ p := by
        rw [← dirDeriv_def, dirDeriv_neg]
      simp only [neg_mul] at hneg ⊢
      rw [hconst, hneg]
      have h0' : (odeForm φ hφ).1 p ![0] = 0 := by simp [coordX, coordU]
      have h0'' : -(φ p * coordX (tangentSpaceCastModel I2 p 0)) +
          coordU (tangentSpaceCastModel I2 p 0) = (odeForm φ hφ).1 p ![0] := by
        rw [odeForm_apply]
        ring
      rw [h0'', h0', sub_zero, zero_sub, neg_neg]
    set xX := coordX (tangentSpaceCastModel I2 p (X p))
    set uX := coordU (tangentSpaceCastModel I2 p (X p))
    have hdet : xX * φ p - 1 * uX = -1 := by
      have h := hωX p
      rw [odeForm_apply] at h
      linarith
    have hX_exp : X p = xX • partialXField U p + uX • partialUField U p :=
      tangent_eq_coord_sum U p (X p)
    have hA_exp : odeVecField φ p = (1 : ℝ) • partialXField U p + φ p • partialUField U p := by
      rw [odeVecField_def, one_smul]
    let β := TauCeti.mextDeriv (odeForm φ hφ).1 p
    have hskew (a b : TangentSpace I2 p) : β ![a, b] = -β ![b, a] := by
      have hs := β.map_swap ![a, b] (by decide : (0 : Fin 2) ≠ 1)
      have hswap' : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
        ext i; fin_cases i <;> rfl
      rw [ContinuousAlternatingMap.coe_toAlternatingMap] at hs
      rw [hswap'] at hs
      linarith
    have hself (a : TangentSpace I2 p) : β ![a, a] = 0 := by
      have h := hskew a a
      linarith
    have hlin_l (c₁ c₂ : ℝ) (a₁ a₂ b : TangentSpace I2 p) :
        β ![c₁ • a₁ + c₂ • a₂, b] = c₁ * β ![a₁, b] + c₂ * β ![a₂, b] := by
      have ha := β.toAlternatingMap.map_vecCons_add ![b] (c₁ • a₁) (c₂ • a₂)
      have hs1 := β.toAlternatingMap.map_vecCons_smul ![b] c₁ a₁
      have hs2 := β.toAlternatingMap.map_vecCons_smul ![b] c₂ a₂
      have hv0 : Matrix.vecCons (c₁ • a₁ + c₂ • a₂) ![b] = ![c₁ • a₁ + c₂ • a₂, b] := by
        ext i; fin_cases i <;> rfl
      have hv1 : Matrix.vecCons (c₁ • a₁) ![b] = ![c₁ • a₁, b] := by
        ext i; fin_cases i <;> rfl
      have hv2 : Matrix.vecCons (c₂ • a₂) ![b] = ![c₂ • a₂, b] := by
        ext i; fin_cases i <;> rfl
      have hv1' : Matrix.vecCons a₁ ![b] = ![a₁, b] := by
        ext i; fin_cases i <;> rfl
      have hv2' : Matrix.vecCons a₂ ![b] = ![a₂, b] := by
        ext i; fin_cases i <;> rfl
      change β.toAlternatingMap ![c₁ • a₁ + c₂ • a₂, b] =
        c₁ * β.toAlternatingMap ![a₁, b] + c₂ * β.toAlternatingMap ![a₂, b]
      rw [← hv0, ha, hv1, hv2, ← hv1, ← hv2, hs1, hs2, hv1', hv2']
      simp [smul_eq_mul]
    have hlin_r (c₁ c₂ : ℝ) (a b₁ b₂ : TangentSpace I2 p) :
        β ![a, c₁ • b₁ + c₂ • b₂] = c₁ * β ![a, b₁] + c₂ * β ![a, b₂] := by
      rw [hskew, hlin_l, hskew b₁ a, hskew b₂ a]
      ring
    have hdωXA : β ![X p, odeVecField φ p] =
        (xX * φ p - 1 * uX) * β ![partialXField U p, partialUField U p] := by
      conv_lhs => rw [hX_exp, hA_exp]
      rw [hlin_l, hlin_r, hlin_r, hself (partialXField U p), hself (partialUField U p),
        hskew (partialUField U p) (partialXField U p)]
      ring
    rw [hdet] at hdωXA
    have hdω' : TauCeti.mextDeriv (odeForm φ hφ).1 p ![X p, odeVecField φ p] =
        -dirDeriv (partialUField U) φ p := by
      calc TauCeti.mextDeriv (odeForm φ hφ).1 p ![X p, odeVecField φ p]
          = β ![X p, odeVecField φ p] := rfl
        _ = (-1) * dirDeriv (partialUField U) φ p := by rw [hdωXA, ← hdω_basis]
        _ = -dirDeriv (partialUField U) φ p := by ring
    linarith [hc]
  have hbr_X (p : U) :
      (odeForm φ hφ).1 p ![mlieBracket I2 (fun q ↦ δ q • X q) (odeVecField φ) p] =
        δ p * dirDeriv (partialUField U) φ p - dirDeriv (odeVecField φ) δ p := by
    rw [mlieBracket_smul_left_vecField (hδ.mdifferentiable (by simp) p)
      (hX.mdifferentiable (by simp) p)]
    let α₁ := (odeForm φ hφ).1 p
    have hv_sub : ![δ p • mlieBracket I2 X (odeVecField φ) p -
        dirDeriv (odeVecField φ) δ p • X p] =
        Matrix.vecCons (δ p • mlieBracket I2 X (odeVecField φ) p +
          (-dirDeriv (odeVecField φ) δ p) • X p) ![] := by
      ext i; fin_cases i; simp [sub_eq_add_neg]
    have hmap : α₁ ![δ p • mlieBracket I2 X (odeVecField φ) p -
        dirDeriv (odeVecField φ) δ p • X p] =
        δ p * α₁ ![mlieBracket I2 X (odeVecField φ) p] -
          dirDeriv (odeVecField φ) δ p * α₁ ![X p] := by
      have h1 := α₁.toAlternatingMap.map_vecCons_add ![]
        (δ p • mlieBracket I2 X (odeVecField φ) p) ((-dirDeriv (odeVecField φ) δ p) • X p)
      have hs1 := α₁.toAlternatingMap.map_vecCons_smul ![]
        (δ p) (mlieBracket I2 X (odeVecField φ) p)
      have hs2 := α₁.toAlternatingMap.map_vecCons_smul ![]
        (-dirDeriv (odeVecField φ) δ p) (X p)
      have hv1' : Matrix.vecCons (mlieBracket I2 X (odeVecField φ) p) ![] =
          ![mlieBracket I2 X (odeVecField φ) p] := by ext i; fin_cases i; rfl
      have hv2' : Matrix.vecCons (X p) ![] = ![X p] := by ext i; fin_cases i; rfl
      change α₁.toAlternatingMap _ = _
      rw [hv_sub, h1, hs1, hs2, hv1', hv2']
      simp [smul_eq_mul, sub_eq_add_neg]
    change α₁ _ = _
    rw [hmap, show α₁ ![mlieBracket I2 X (odeVecField φ) p] = dirDeriv (partialUField U) φ p from
      hωXA p, show α₁ ![X p] = 1 from hωX p, mul_one]
  have hderiv_inv (p : U) : dirDeriv (odeVecField φ) (fun q : U ↦ (δ q)⁻¹) p =
      -(dirDeriv (odeVecField φ) δ p) / (δ p ^ 2) := by
    have hmul : (fun q : U ↦ δ q * (δ q)⁻¹) = fun _ ↦ 1 := funext fun q ↦ mul_inv_cancel₀ (hδ0 q)
    have h0 := dirDeriv_mul (odeVecField φ) (hδ.mdifferentiable (by simp) p)
      (hinv_sm.mdifferentiable (by simp) p)
    have h1 : dirDeriv (odeVecField φ) (δ * fun q ↦ (δ q)⁻¹) p = 0 := by
      rw [show (δ * fun q : U ↦ (δ q)⁻¹) = fun _ ↦ 1 from hmul, dirDeriv_const]
    rw [h1] at h0
    have h0' : δ p * dirDeriv (odeVecField φ) (fun q ↦ (δ q)⁻¹) p +
        dirDeriv (odeVecField φ) δ p * (δ p)⁻¹ = 0 := by
      simpa using h0.symm
    have hdiv : dirDeriv (odeVecField φ) (fun q : U ↦ (δ q)⁻¹) p =
        -(dirDeriv (odeVecField φ) δ p * (δ p)⁻¹) / δ p :=
      eq_div_of_mul_eq (hδ0 p) (by linarith [h0'])
    rw [hdiv]
    ring
  rw [isSymmetrizingFactor_iff, isLiePointSymmetry_iff,
    isIntegratingFactor_iff_pde φ hφ hinv_sm]
  constructor
  · rintro ⟨_, _, ρ, _, hbr⟩ p
    have hbrp := congrArg (fun v ↦ (odeForm φ hφ).1 p ![v]) (hbr p)
    have hω_smul : (odeForm φ hφ).1 p ![ρ p • odeVecField φ p] = 0 := by
      have hs := ((odeForm φ hφ).1 p).toAlternatingMap.map_vecCons_smul ![]
        (ρ p) (odeVecField φ p)
      have hv1 : Matrix.vecCons (ρ p • odeVecField φ p) ![] =
          ![ρ p • odeVecField φ p] := by ext i; fin_cases i; rfl
      have hv2 : Matrix.vecCons (odeVecField φ p) ![] =
          ![odeVecField φ p] := by ext i; fin_cases i; rfl
      change ((odeForm φ hφ).1 p).toAlternatingMap ![ρ p • odeVecField φ p] = 0
      rw [← hv1, hs, hv2, smul_eq_mul]
      change ρ p * (odeForm φ hφ).1 p ![odeVecField φ p] = 0
      rw [odeForm_odeVecField φ hφ p, mul_zero]
    rw [hω_smul, hbr_X p] at hbrp
    rw [hderiv_inv p]
    have hδp : δ p ≠ 0 := hδ0 p
    field_simp
    linarith
  · intro hpde
    have hδX_sm : ContMDiff I2 I2.tangent ∞
        (fun p : U ↦ ((δ p • X p : TangentSpace I2 p) : TangentBundle I2 U)) :=
      hδ.smul_section hX
    refine ⟨hδ, hδX_sm, ?_⟩
    have hvanish (p : U) :
        (odeForm φ hφ).1 p ![mlieBracket I2 (fun q ↦ δ q • X q) (odeVecField φ) p] = 0 := by
      rw [hbr_X p]
      have hp := hpde p
      rw [hderiv_inv p] at hp
      have hδp : δ p ≠ 0 := hδ0 p
      field_simp at hp
      linarith
    have hbasis (p : U) (w : TangentSpace I2 p) (hw : (odeForm φ hφ).1 p ![w] = 0) :
        w = coordX (tangentSpaceCastModel I2 p w) • odeVecField φ p := by
      rw [odeForm_apply] at hw
      apply (tangentSpaceCastModel I2 p).injective
      rw [map_smul, tangentSpaceCastModel_odeVecField]
      ext i
      fin_cases i
      · simp [coordX]
      · have h0' : (basisX : Plane) 1 = 0 := basisX_one
        have h1' : (basisU : Plane) 1 = 1 := basisU_one
        change (tangentSpaceCastModel I2 p w) 1 =
            coordX (tangentSpaceCastModel I2 p w) * (basisX 1 + φ p * basisU 1)
        rw [h0', h1']
        have hu : coordU (tangentSpaceCastModel I2 p w) =
            φ p * coordX (tangentSpaceCastModel I2 p w) := by linarith
        simpa [coordU] using hu.trans (mul_comm _ _)
    let ρ : U → ℝ := fun p ↦ coordX (tangentSpaceCastModel I2 p
      (mlieBracket I2 (fun q ↦ δ q • X q) (odeVecField φ) p))
    have hbr_sm : ContMDiff I2 I2.tangent ∞
        (fun p : U ↦ (mlieBracket I2 (fun q ↦ δ q • X q) (odeVecField φ) p : TangentBundle I2 U)) :=
      contMDiff_mlieBracket hδX_sm (contMDiff_odeVecField hφ)
    have hρ_sm : ContMDiff I2 𝓘(ℝ) ∞ ρ := by
      intro p
      have hmv := (ContMDiffAt.contMDiffAt_mvfderiv_apply ((contMDiff_coordX U) p) le_rfl).comp
        p (hbr_sm p)
      simpa only [Function.comp_def, ← dirDeriv_def, dirDeriv_coordX] using hmv
    refine ⟨ρ, hρ_sm, fun p ↦ hbasis p _ (hvanish p)⟩

end FormsAndSymmetries

end Papers.arxiv_2312_04489
