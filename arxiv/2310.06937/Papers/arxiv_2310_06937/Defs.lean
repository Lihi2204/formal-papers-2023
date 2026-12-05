module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Calin Iulian Martin, "Liouville-type results for time-dependent stratified water flows over
variable bottom in the \beta-plane approximation", arXiv:2310.06937 (Physics of Fluids, 2023,
DOI 10.1063/5.0156126), https://arxiv.org/abs/2310.06937. Original paper copyright (c) 2023
Calin Iulian Martin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Three-Dimensional Stratified Water Flows in the Equatorial $\beta$-Plane

This module defines the physical parameters, fluid domains, coordinate partial derivatives,
differential operators, governing Euler equations, incompressibility conditions, kinematic and
dynamic boundary conditions, vorticity vectors, and single-layer / two-layer solution predicates
for time-dependent three-dimensional stratified geophysical water flows over a variable bottom
in the equatorial $\beta$-plane approximation.

## Main declarations

* `Papers.arxiv_2310_06937.Vec3`: the three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`
  with coordinates $(x, y, z)$ corresponding to longitude, latitude, and local vertical.
* `Papers.arxiv_2310_06937.mkVec3`: constructor for points `(x, y, z)` in `Vec3`.
* `Papers.arxiv_2310_06937.Params`: physical parameters $(\omega, R, g)$ with $\omega > 0$, $R > 0$,
  $g > 0$, and derived Coriolis gradient $\beta = 2\omega / R$.
* `Papers.arxiv_2310_06937.layerClosed`, `Papers.arxiv_2310_06937.layerOpen`: closed and open fluid
  layers bounded below by $z = h_-(x, y)$ and above by $z = h_+(x, y)$.
* `Papers.arxiv_2310_06937.lowerDomain`, `Papers.arxiv_2310_06937.upperDomain`,
  `Papers.arxiv_2310_06937.lowerInterior`, `Papers.arxiv_2310_06937.upperInterior`: the two fluid
  layers $D_\eta(t)$ and $D_{\eta, \tilde\eta}(t)$ and their interiors.
* `Papers.arxiv_2310_06937.pderiv`, `Papers.arxiv_2310_06937.pderivX`,
  `Papers.arxiv_2310_06937.pderivY`, `Papers.arxiv_2310_06937.pderivZ`,
  `Papers.arxiv_2310_06937.tderiv`: spatial coordinate partial derivatives and time derivative on
  `Vec3`.
* `Papers.arxiv_2310_06937.div3`, `Papers.arxiv_2310_06937.curl3`,
  `Papers.arxiv_2310_06937.vorticity3`, `Papers.arxiv_2310_06937.HasConstantVorticity`,
  `Papers.arxiv_2310_06937.IsSpatiallyBoundedOn`: divergence, vorticity (curl), constant-vorticity
  predicate, and spatial boundedness on a layer.
* `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer`: classical $C^2$ (with $C^2$ pressure) solution
  of the equatorial $\beta$-plane Euler and incompressibility equations in an open layer with
  positive density $\rho > 0$.
* `Papers.arxiv_2310_06937.betaPlaneResidualX`, `Papers.arxiv_2310_06937.betaPlaneResidualY`,
  `Papers.arxiv_2310_06937.betaPlaneResidualZ`: the three momentum residuals of the equatorial
  $\beta$-plane Euler equations (Eq. (2.1)).
* `Papers.arxiv_2310_06937.IsKinematicFreeSurface`, `Papers.arxiv_2310_06937.IsKinematicInterface`,
  `Papers.arxiv_2310_06937.IsKinematicBed`, `Papers.arxiv_2310_06937.IsInterfacePressureBalance`,
  `Papers.arxiv_2310_06937.IsDynamicFreeSurface`: boundary conditions at the bed, interface, and
  free surface.
* `Papers.arxiv_2310_06937.IsTwoLayerBetaPlaneFlow`: complete two-layer stratified water wave flow
  combining the lower and upper layer equations and all boundary conditions.

## Source correspondence

* `Liouville_interface_betaplane_archiv_version.tex` (Section 2, arXiv:2310.06937):
  * Fluid domains $D_\eta(t)$ and $D_{\eta, \tilde\eta}(t)$: `lowerDomain`, `upperDomain`,
    `lowerInterior`, `upperInterior`.
  * Governing equations Eqs. (2.1)–(2.4): `betaPlaneResidualX`, `betaPlaneResidualY`,
    `betaPlaneResidualZ`, `IsBetaPlaneEulerLayer`, `IsTwoLayerBetaPlaneFlow`.
  * Boundary conditions Eqs. (2.5)–(2.9): `IsKinematicFreeSurface`, `IsKinematicInterface`,
    `IsKinematicBed`, `IsInterfacePressureBalance`, `IsDynamicFreeSurface`.
  * Vorticity vectors Eq. (2.10): `curl3`, `vorticity3`, `HasConstantVorticity`.

See `README.md#formalization-notes` for typographical notes in Eq. (2.5) and for the
pressure-gauge integration constant analysis in Theorem 2.1.
-/

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Set Filter InnerProductSpace Laplacian

namespace Papers.«arxiv_2310_06937»

/-! ### Section 1: Spatial coordinates and partial derivatives -/

/-- Three-dimensional Euclidean space `ℝ³` with standard Cartesian coordinates `(x, y, z)`:
index `0` is longitude `x`, index `1` is latitude `y`, and index `2` is vertical `z`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a point `(x, y, z)` in `Vec3`. -/
def mkVec3 (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

theorem mkVec3_def (x y z : ℝ) : mkVec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp, grind =]
theorem mkVec3_apply_zero (x y z : ℝ) : mkVec3 x y z 0 = x := rfl

@[simp, grind =]
theorem mkVec3_apply_one (x y z : ℝ) : mkVec3 x y z 1 = y := rfl

@[simp, grind =]
theorem mkVec3_apply_two (x y z : ℝ) : mkVec3 x y z 2 = z := rfl

@[simp]
theorem mkVec3_eta (p : Vec3) : mkVec3 (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

/-- Coordinate-wise extensionality for `Vec3`. -/
theorem vec3_ext {p q : Vec3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i <;> assumption

/-- Standard basis vector `e_i` in `Vec3`. -/
def eBasis (i : Fin 3) : Vec3 := EuclideanSpace.single i 1

theorem eBasis_def (i : Fin 3) : eBasis i = EuclideanSpace.single i 1 := rfl

@[simp, grind =]
theorem eBasis_apply (i j : Fin 3) : eBasis i j = if j = i then 1 else 0 := by
  simp [eBasis, EuclideanSpace.single, PiLp.single_apply]

@[simp, grind =]
theorem norm_eBasis (i : Fin 3) : ‖eBasis i‖ = 1 := by
  rw [eBasis_def]
  simp [PiLp.norm_single (p := 2) (β := fun _ : Fin 3 ↦ ℝ) i (1 : ℝ)]

/-- Coordinate partial derivative `∂_i f(p) = Df(p)(e_i)` for a function `f : Vec3 → F`. -/
def pderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : Vec3 → F) (p : Vec3) : F :=
  fderiv ℝ f p (eBasis i)

theorem pderiv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : Vec3 → F) (p : Vec3) :
    pderiv i f p = fderiv ℝ f p (eBasis i) := rfl

/-- Spatial derivative in the longitudinal (`x`) direction. -/
abbrev pderivX {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Vec3 → F) (p : Vec3) :
    F :=
  pderiv 0 f p

theorem pderivX_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → F) (p : Vec3) :
    pderivX f p = pderiv 0 f p := rfl

/-- Spatial derivative in the latitudinal (`y`) direction. -/
abbrev pderivY {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Vec3 → F) (p : Vec3) :
    F :=
  pderiv 1 f p

theorem pderivY_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → F) (p : Vec3) :
    pderivY f p = pderiv 1 f p := rfl

/-- Spatial derivative in the vertical (`z`) direction. -/
abbrev pderivZ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Vec3 → F) (p : Vec3) :
    F :=
  pderiv 2 f p

theorem pderivZ_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → F) (p : Vec3) :
    pderivZ f p = pderiv 2 f p := rfl

/-- Time derivative `∂_t f(p, t)` for a time-dependent field `f : Vec3 → ℝ → F`. -/
def tderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) (p : Vec3) (t : ℝ) : F :=
  deriv (fun s ↦ f p s) t

theorem tderiv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vec3 → ℝ → F) (p : Vec3) (t : ℝ) :
    tderiv f p t = deriv (fun s ↦ f p s) t := rfl

/-- Two-dimensional horizontal space `ℝ²` with coordinates `(x, y)`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a horizontal point `(x, y)` in `Vec2`. -/
def mkVec2 (x y : ℝ) : Vec2 :=
  WithLp.toLp 2 ![x, y]

theorem mkVec2_def (x y : ℝ) : mkVec2 x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =]
theorem mkVec2_apply_zero (x y : ℝ) : mkVec2 x y 0 = x := rfl

@[simp, grind =]
theorem mkVec2_apply_one (x y : ℝ) : mkVec2 x y 1 = y := rfl

/-- Partial derivative with respect to `x` of a scalar function `(x, y) ↦ f(x, y)`. -/
def hderivX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' y) x

theorem hderivX_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    hderivX f x y = deriv (fun x' ↦ f x' y) x := rfl

/-- Partial derivative with respect to `y` of a scalar function `(x, y) ↦ f(x, y)`. -/
def hderivY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' ↦ f x y') y

theorem hderivY_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    hderivY f x y = deriv (fun y' ↦ f x y') y := rfl

/-- Partial derivative with respect to `x` of a surface function `(x, y, t) ↦ η(x, y, t)`. -/
def sderivX (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun x' ↦ η x' y t) x

theorem sderivX_def (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    sderivX η x y t = deriv (fun x' ↦ η x' y t) x := rfl

/-- Partial derivative with respect to `y` of a surface function `(x, y, t) ↦ η(x, y, t)`. -/
def sderivY (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun y' ↦ η x y' t) y

theorem sderivY_def (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    sderivY η x y t = deriv (fun y' ↦ η x y' t) y := rfl

/-- Partial derivative with respect to `t` of a surface function `(x, y, t) ↦ η(x, y, t)`. -/
def sderivT (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun t' ↦ η x y t') t

theorem sderivT_def (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    sderivT η x y t = deriv (fun t' ↦ η x y t') t := rfl

section PderivAPI

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp, grind =]
theorem pderiv_zero (i : Fin 3) (p : Vec3) : pderiv i (fun _ : Vec3 ↦ (0 : F)) p = 0 := by
  simp [pderiv]

@[simp, grind =]
theorem pderiv_zero_fun (i : Fin 3) (p : Vec3) : pderiv i (0 : Vec3 → F) p = 0 :=
  pderiv_zero i p

@[simp]
theorem pderiv_const (i : Fin 3) (c : F) (p : Vec3) : pderiv i (fun _ : Vec3 ↦ c) p = 0 := by
  simp [pderiv]

theorem pderiv_add {f g : Vec3 → F} {p : Vec3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderiv i (fun q ↦ f q + g q) p = pderiv i f p + pderiv i g p := by
  simp [pderiv, fderiv_fun_add hf hg]

theorem pderiv_sub {f g : Vec3 → F} {p : Vec3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderiv i (fun q ↦ f q - g q) p = pderiv i f p - pderiv i g p := by
  simp [pderiv, fderiv_fun_sub hf hg]

theorem pderiv_neg (i : Fin 3) (f : Vec3 → F) (p : Vec3) :
    pderiv i (fun q ↦ -f q) p = -pderiv i f p := by
  simp [pderiv, fderiv_fun_neg]

theorem pderiv_const_mul {f : Vec3 → ℝ} {p : Vec3} (i : Fin 3) (c : ℝ)
    (hf : DifferentiableAt ℝ f p) :
    pderiv i (fun q ↦ c * f q) p = c * pderiv i f p := by
  simpa [pderiv, smul_eq_mul] using
    congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (eBasis i)) (fderiv_const_mul hf c)

theorem pderiv_mul {f g : Vec3 → ℝ} {p : Vec3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pderiv i (fun q ↦ f q * g q) p = pderiv i f p * g p + f p * pderiv i g p := by
  have h := congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (eBasis i)) (fderiv_fun_mul hf hg)
  simpa [pderiv, smul_eq_mul, mul_comm, add_comm] using h

theorem pderiv_congr_nhds {f g : Vec3 → F} {p : Vec3} (i : Fin 3) (h : f =ᶠ[𝓝 p] g) :
    pderiv i f p = pderiv i g p := by
  simp [pderiv, h.fderiv_eq]

theorem pderiv_coord (i j : Fin 3) (p : Vec3) :
    pderiv i (fun q : Vec3 ↦ q j) p = if j = i then 1 else 0 := by
  have h : (fun q : Vec3 ↦ q j) = (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) := rfl
  rw [pderiv, h, ContinuousLinearMap.fderiv]
  simp [eBasis]

theorem pderiv_add_three {f g h : Vec3 → F} {p : Vec3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    pderiv i (fun q ↦ f q + g q + h q) p = pderiv i f p + pderiv i g p + pderiv i h p := by
  have hfg : DifferentiableAt ℝ (fun q ↦ f q + g q) p := hf.fun_add hg
  rw [pderiv_add i hfg hh, pderiv_add i hf hg]

theorem pderiv_const_mul_add_three {f g h : Vec3 → ℝ} {p : Vec3} (i : Fin 3) (a b c : ℝ)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    pderiv i (fun q ↦ a * f q + b * g q + c * h q) p =
      a * pderiv i f p + b * pderiv i g p + c * pderiv i h p := by
  rw [pderiv_add_three i (hf.const_mul a) (hg.const_mul b) (hh.const_mul c),
    pderiv_const_mul i a hf, pderiv_const_mul i b hg, pderiv_const_mul i c hh]

theorem pderiv_eq_deriv_line {f : Vec3 → F} {p : Vec3} (i : Fin 3)
    (hf : DifferentiableAt ℝ f p) :
    pderiv i f p = deriv (fun s : ℝ ↦ f (p + s • eBasis i)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ p + s • eBasis i) (eBasis i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (eBasis i) |>.const_add p
  have h2 : HasDerivAt (fun s : ℝ ↦ f (p + s • eBasis i)) (fderiv ℝ f p (eBasis i)) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • eBasis i) := by
      simpa using hf.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 h1
  exact h2.deriv.symm

/-- `pderiv i f` inherits `ContDiffAt` of order `n` from `ContDiffAt` of order `n + 1`. -/
theorem contDiffAt_pderiv {n : ℕ} {f : Vec3 → F} {p : Vec3} (i : Fin 3)
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f p) :
    ContDiffAt ℝ (n : ℕ) (pderiv i f) p := by
  have h1 : ContDiffAt ℝ (n : ℕ) (fderiv ℝ f) p := by
    have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by
      push_cast; rfl
    rw [this] at hf
    exact hf.fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

/-- `pderiv i f` inherits `ContDiffOn` of order `n` on an open set `U`. -/
theorem contDiffOn_pderiv {n : ℕ} {f : Vec3 → F} {U : Set Vec3} (i : Fin 3)
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ContDiffOn ℝ (n : ℕ) (pderiv i f) U :=
  fun p hp ↦ (contDiffAt_pderiv i ((hf p hp).contDiffAt (hU.mem_nhds hp))).contDiffWithinAt

/-- Symmetry of mixed second partial derivatives (Schwarz's theorem) at a `C²` point. -/
theorem pderiv_comm {f : Vec3 → F} {p : Vec3} (i j : Fin 3)
    (hf : ContDiffAt ℝ 2 f p) :
    pderiv i (pderiv j f) p = pderiv j (pderiv i f) p :=
  (TauCeti.fderiv_fderiv_apply_comm hf (by simp) (eBasis i) (eBasis j)).symm

/-- The Euclidean Laplacian `Δ f` on `Vec3` equals `∂_x² f + ∂_y² f + ∂_z² f`. -/
theorem laplacian_eq_sum_pderiv {f : Vec3 → F} {p : Vec3}
    (hf : ContDiffAt ℝ 2 f p) :
    Δ f p = pderivX (pderivX f) p + pderivY (pderivY f) p + pderivZ (pderivZ f) p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.hasFDerivAt_fderiv (le_refl 2)).differentiableAt
  have hsum := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hfd
  have he : ∀ i : Fin 3, EuclideanSpace.basisFun (Fin 3) ℝ i = eBasis i := fun i ↦ by
    ext j
    simp [eBasis, EuclideanSpace.basisFun_apply]
  rw [hsum, Fin.sum_univ_three]
  simp only [he, pderivX, pderivY, pderivZ, pderiv]
  abel

/-- The Euclidean Laplacian `Δ f` on `Vec3` expressed directly via `pderiv 0`, `pderiv 1`,
and `pderiv 2`. -/
theorem laplacian_eq_sum_pderiv_three {f : Vec3 → F} {p : Vec3}
    (hf : ContDiffAt ℝ 2 f p) :
    Δ f p = pderiv 0 (pderiv 0 f) p + pderiv 1 (pderiv 1 f) p + pderiv 2 (pderiv 2 f) p :=
  laplacian_eq_sum_pderiv hf

/-- Product rule for the Laplacian of `y * f(x, y, z)`: `Δ(y f) = y Δf + 2 ∂_y f`. -/
theorem laplacian_coord_one_mul {f : Vec3 → ℝ} {p : Vec3}
    (hf : ContDiffAt ℝ 2 f p) :
    Δ (fun q : Vec3 ↦ q 1 * f q) p = p 1 * Δ f p + 2 * pderivY f p := by
  have hy : ContDiffAt ℝ 2 (fun q : Vec3 ↦ q 1) p :=
    (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt
  have hprod : ContDiffAt ℝ 2 (fun q : Vec3 ↦ q 1 * f q) p := hy.mul hf
  rw [laplacian_eq_sum_pderiv hprod, laplacian_eq_sum_pderiv hf]
  have hfd_f : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hfd_y : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (fun r : Vec3 ↦ r 1) q :=
    Filter.Eventually.of_forall fun q ↦
      (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt
  have h1 : ∀ i : Fin 3, (pderiv i (fun q : Vec3 ↦ q 1 * f q)) =ᶠ[𝓝 p]
      (fun q : Vec3 ↦ (if (1 : Fin 3) = i then 1 else 0) * f q + q 1 * pderiv i f q) := fun i ↦ by
    filter_upwards [hfd_f, hfd_y] with q hfq hyq
    rw [pderiv_mul i hyq hfq, pderiv_coord i 1 q]
  have hpx : pderiv 0 (pderiv 0 (fun q : Vec3 ↦ q 1 * f q)) p = p 1 * pderiv 0 (pderiv 0 f) p := by
    rw [pderiv_congr_nhds 0 (h1 0)]
    have h0 : (fun q : Vec3 ↦ (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) * f q +
        q 1 * pderiv 0 f q) = fun q : Vec3 ↦ q 1 * pderiv 0 f q := by
      ext q; simp
    rw [h0, pderiv_mul 0 (hy.differentiableAt (by norm_num))
      ((contDiffAt_pderiv 0 hf).differentiableAt (by norm_num)), pderiv_coord 0 1 p]
    simp
  have hpz : pderiv 2 (pderiv 2 (fun q : Vec3 ↦ q 1 * f q)) p = p 1 * pderiv 2 (pderiv 2 f) p := by
    rw [pderiv_congr_nhds 2 (h1 2)]
    have h2 : (fun q : Vec3 ↦ (if (1 : Fin 3) = 2 then (1 : ℝ) else 0) * f q +
        q 1 * pderiv 2 f q) = fun q : Vec3 ↦ q 1 * pderiv 2 f q := by
      ext q; simp
    rw [h2, pderiv_mul 2 (hy.differentiableAt (by norm_num))
      ((contDiffAt_pderiv 2 hf).differentiableAt (by norm_num)), pderiv_coord 2 1 p]
    simp
  have hpy : pderiv 1 (pderiv 1 (fun q : Vec3 ↦ q 1 * f q)) p =
      2 * pderiv 1 f p + p 1 * pderiv 1 (pderiv 1 f) p := by
    rw [pderiv_congr_nhds 1 (h1 1)]
    have h1' : (fun q : Vec3 ↦ (if (1 : Fin 3) = 1 then (1 : ℝ) else 0) * f q +
        q 1 * pderiv 1 f q) = fun q : Vec3 ↦ f q + q 1 * pderiv 1 f q := by
      ext q; simp
    have hmul_diff : DifferentiableAt ℝ (fun q : Vec3 ↦ q 1 * pderiv 1 f q) p :=
      (hy.differentiableAt (by norm_num)).fun_mul
        ((contDiffAt_pderiv 1 hf).differentiableAt (by norm_num))
    rw [h1', pderiv_add 1 (hf.differentiableAt (by norm_num)) hmul_diff,
      pderiv_mul 1 (hy.differentiableAt (by norm_num))
        ((contDiffAt_pderiv 1 hf).differentiableAt (by norm_num)),
      pderiv_coord 1 1 p]
    simp only [↓reduceIte, one_mul]
    ring
  change pderiv 0 (pderiv 0 (fun q : Vec3 ↦ q 1 * f q)) p +
      pderiv 1 (pderiv 1 (fun q : Vec3 ↦ q 1 * f q)) p +
      pderiv 2 (pderiv 2 (fun q : Vec3 ↦ q 1 * f q)) p =
    p 1 * (pderiv 0 (pderiv 0 f) p + pderiv 1 (pderiv 1 f) p + pderiv 2 (pderiv 2 f) p) +
      2 * pderiv 1 f p
  rw [hpx, hpy, hpz]
  ring

/-- The Laplacian commutes with coordinate partial derivatives on `C³` points. -/
theorem laplacian_pderiv {f : Vec3 → F} {p : Vec3} (i : Fin 3)
    (hf : ContDiffAt ℝ 3 f p) :
    Δ (pderiv i f) p = pderiv i (Δ f) p := by
  have hpi : ContDiffAt ℝ 2 (pderiv i f) p := contDiffAt_pderiv i hf
  rw [laplacian_eq_sum_pderiv hpi]
  have hev : (Δ f) =ᶠ[𝓝 p]
      (fun q ↦ (pderiv 0 (pderiv 0 f) q + pderiv 1 (pderiv 1 f) q) + pderiv 2 (pderiv 2 f) q) := by
    filter_upwards [hf.eventually (by simp)] with q hq
    exact laplacian_eq_sum_pderiv (hq.of_le (by norm_num))
  rw [pderiv_congr_nhds i hev]
  have hcd2 : ∀ j : Fin 3, ContDiffAt ℝ 1 (pderiv j (pderiv j f)) p := fun j ↦
    contDiffAt_pderiv j (contDiffAt_pderiv j hf)
  have hd : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv j (pderiv j f)) p := fun j ↦
    (hcd2 j).differentiableAt (by norm_num)
  have hsum01 : DifferentiableAt ℝ (fun q ↦ pderiv 0 (pderiv 0 f) q + pderiv 1 (pderiv 1 f) q) p :=
    (hd 0).add (hd 1)
  rw [pderiv_add i hsum01 (hd 2), pderiv_add i (hd 0) (hd 1)]
  have hswap : ∀ j : Fin 3, pderiv j (pderiv j (pderiv i f)) p =
      pderiv i (pderiv j (pderiv j f)) p := fun j ↦ by
    have hcd_j : ContDiffAt ℝ 2 (pderiv j f) p := contDiffAt_pderiv j hf
    have hev_ji : pderiv j (pderiv i f) =ᶠ[𝓝 p] pderiv i (pderiv j f) := by
      filter_upwards [hf.eventually (by simp)] with q hq
      exact pderiv_comm j i (hq.of_le (by norm_num))
    rw [pderiv_congr_nhds j hev_ji, pderiv_comm j i hcd_j]
  change (pderiv 0 (pderiv 0 (pderiv i f)) p + pderiv 1 (pderiv 1 (pderiv i f)) p) +
      pderiv 2 (pderiv 2 (pderiv i f)) p =
    (pderiv i (pderiv 0 (pderiv 0 f)) p + pderiv i (pderiv 1 (pderiv 1 f)) p) +
      pderiv i (pderiv 2 (pderiv 2 f)) p
  rw [hswap 0, hswap 1, hswap 2]

/-- A function whose `x`, `y`, and `z` partial derivatives vanish on a connected open set
`U` is constant on `U`. -/
theorem eq_of_pderiv_eq_zero_on_connected {U : Set Vec3} (hU : IsOpen U) (hconn : IsConnected U)
    {f : Vec3 → ℝ} (hf : DifferentiableOn ℝ f U)
    (hx : ∀ p ∈ U, pderivX f p = 0)
    (hy : ∀ p ∈ U, pderivY f p = 0)
    (hz : ∀ p ∈ U, pderivZ f p = 0)
    {p q : Vec3} (hp : p ∈ U) (hq : q ∈ U) : f p = f q := by
  have hzero : U.EqOn (fderiv ℝ f) 0 := fun r hr ↦ by
    ext v
    have hv : v = v 0 • eBasis 0 + v 1 • eBasis 1 + v 2 • eBasis 2 := by
      apply vec3_ext <;> simp
    rw [hv]
    simp only [map_add, map_smul, Pi.zero_apply, zero_apply]
    have h0 : fderiv ℝ f r (eBasis 0) = 0 := hx r hr
    have h1 : fderiv ℝ f r (eBasis 1) = 0 := hy r hr
    have h2 : fderiv ℝ f r (eBasis 2) = 0 := hz r hr
    simp [h0, h1, h2]
  exact hU.is_const_of_fderiv_eq_zero hconn.isPreconnected hf hzero hp hq

end PderivAPI

/-! ### Section 2: Divergence, vorticity (curl), and physical parameters -/

/-- Spatial divergence `u_x + v_y + w_z` of a three-component velocity field `(u, v, w)`. -/
def div3 (u v w : Vec3 → ℝ) (p : Vec3) : ℝ :=
  pderivX u p + pderivY v p + pderivZ w p

theorem div3_def (u v w : Vec3 → ℝ) (p : Vec3) :
    div3 u v w p = pderivX u p + pderivY v p + pderivZ w p := rfl

@[simp, grind =]
theorem div3_apply (u v w : Vec3 → ℝ) (p : Vec3) :
    div3 u v w p = pderivX u p + pderivY v p + pderivZ w p := rfl

/-- Spatial vorticity (curl) `(w_y - v_z, u_z - w_x, v_x - u_y)` of a three-component
velocity field `(u, v, w)` (Eq. `\label{vort_def}`). -/
def curl3 (u v w : Vec3 → ℝ) (p : Vec3) : Vec3 :=
  mkVec3 (pderivY w p - pderivZ v p)
         (pderivZ u p - pderivX w p)
         (pderivX v p - pderivY u p)

theorem curl3_def (u v w : Vec3 → ℝ) (p : Vec3) :
    curl3 u v w p = mkVec3 (pderivY w p - pderivZ v p)
                           (pderivZ u p - pderivX w p)
                           (pderivX v p - pderivY u p) := rfl

@[simp, grind =]
theorem curl3_apply_zero (u v w : Vec3 → ℝ) (p : Vec3) :
    curl3 u v w p 0 = pderivY w p - pderivZ v p := rfl

@[simp, grind =]
theorem curl3_apply_one (u v w : Vec3 → ℝ) (p : Vec3) :
    curl3 u v w p 1 = pderivZ u p - pderivX w p := rfl

@[simp, grind =]
theorem curl3_apply_two (u v w : Vec3 → ℝ) (p : Vec3) :
    curl3 u v w p 2 = pderivX v p - pderivY u p := rfl

/-- Time-dependent vorticity vector `Ω(p, t) = curl (u(·, t), v(·, t), w(·, t))` at `(p, t)`. -/
def vorticity3 (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) : Vec3 :=
  curl3 (fun q ↦ u q t) (fun q ↦ v q t) (fun q ↦ w q t) p

theorem vorticity3_def (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    vorticity3 u v w p t = curl3 (fun q ↦ u q t) (fun q ↦ v q t) (fun q ↦ w q t) p := rfl

@[simp, grind =]
theorem vorticity3_apply_zero (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    vorticity3 u v w p t 0 = pderivY (fun q ↦ w q t) p - pderivZ (fun q ↦ v q t) p := rfl

@[simp, grind =]
theorem vorticity3_apply_one (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    vorticity3 u v w p t 1 = pderivZ (fun q ↦ u q t) p - pderivX (fun q ↦ w q t) p := rfl

@[simp, grind =]
theorem vorticity3_apply_two (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    vorticity3 u v w p t 2 = pderivX (fun q ↦ v q t) p - pderivY (fun q ↦ u q t) p := rfl

/-- Physical parameters for the equatorial $\beta$-plane approximation:
Earth's angular velocity `ω > 0`, Earth's radius `R > 0`, and gravitational acceleration `g > 0`.
The Coriolis parameter gradient is `β = 2 ω / R`. -/
@[ext]
structure Params where
  /-- Angular velocity of Earth's rotation (`ω > 0`). -/
  omega : ℝ
  /-- Radius of the Earth (`R > 0`). -/
  radius : ℝ
  /-- Gravitational acceleration (`g > 0`). -/
  gravity : ℝ
  /-- Strict positivity of Earth's angular velocity. -/
  hOmega : 0 < omega
  /-- Strict positivity of Earth's radius. -/
  hRadius : 0 < radius
  /-- Strict positivity of gravitational acceleration. -/
  hGravity : 0 < gravity

/-- The $\beta$-plane parameter `β = 2 ω / R`. -/
def Params.beta (c : Params) : ℝ := 2 * c.omega / c.radius

theorem Params.beta_def (c : Params) : c.beta = 2 * c.omega / c.radius := rfl

/-- Strict positivity of the $\beta$-plane parameter `β = 2 ω / R > 0`. -/
theorem Params.beta_pos (c : Params) : 0 < c.beta := by
  rw [Params.beta_def]
  exact div_pos (mul_pos two_pos c.hOmega) c.hRadius

/-- Exact relation `-ω² / β = -ω R / 2` used in the zonal drift velocity formula. -/
theorem Params.neg_omega_sq_div_beta (c : Params) :
    -(c.omega ^ 2) / c.beta = -(c.omega * c.radius / 2) := by
  have hω : c.omega ≠ 0 := c.hOmega.ne'
  have hR : c.radius ≠ 0 := c.hRadius.ne'
  rw [Params.beta_def]
  field_simp [hω, hR]

/-- Exact relation `β * (-ω R / 2) + ω² = 0`. -/
theorem Params.beta_mul_drift_add_omega_sq (c : Params) :
    c.beta * (-(c.omega * c.radius / 2)) + c.omega ^ 2 = 0 := by
  have hR : c.radius ≠ 0 := c.hRadius.ne'
  rw [Params.beta_def]
  field_simp [hR]
  ring

/-- Exact relation `2 ω (-ω R / 2) + ω² R = 0` canceling vertical Coriolis and centripetal terms. -/
theorem Params.coriolis_centripetal_cancel (c : Params) :
    2 * c.omega * (-(c.omega * c.radius / 2)) + c.omega ^ 2 * c.radius = 0 := by
  ring

/-! ### Section 3: Fluid domains for stratified two-layer water waves -/

/-- Closed fluid layer bounded below by `z = hLow(x, y)` and above by `z = hHigh(x, y)`:
`{(x, y, z) : hLow(x, y) ≤ z ≤ hHigh(x, y)}`. -/
def layerClosed (hLow hHigh : ℝ → ℝ → ℝ) : Set Vec3 :=
  {p : Vec3 | hLow (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ hHigh (p 0) (p 1)}

theorem layerClosed_def (hLow hHigh : ℝ → ℝ → ℝ) :
    layerClosed hLow hHigh = {p : Vec3 | hLow (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ hHigh (p 0) (p 1)} := rfl

@[simp, grind =]
theorem mem_layerClosed {hLow hHigh : ℝ → ℝ → ℝ} {p : Vec3} :
    p ∈ layerClosed hLow hHigh ↔ hLow (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ hHigh (p 0) (p 1) := Iff.rfl

/-- Open interior of a fluid layer bounded strictly between `z = hLow(x, y)` and `z = hHigh(x, y)`:
`{(x, y, z) : hLow(x, y) < z < hHigh(x, y)}`. -/
def layerOpen (hLow hHigh : ℝ → ℝ → ℝ) : Set Vec3 :=
  {p : Vec3 | hLow (p 0) (p 1) < p 2 ∧ p 2 < hHigh (p 0) (p 1)}

theorem layerOpen_def (hLow hHigh : ℝ → ℝ → ℝ) :
    layerOpen hLow hHigh = {p : Vec3 | hLow (p 0) (p 1) < p 2 ∧ p 2 < hHigh (p 0) (p 1)} := rfl

@[simp, grind =]
theorem mem_layerOpen {hLow hHigh : ℝ → ℝ → ℝ} {p : Vec3} :
    p ∈ layerOpen hLow hHigh ↔ hLow (p 0) (p 1) < p 2 ∧ p 2 < hHigh (p 0) (p 1) := Iff.rfl

/-- `layerOpen` is contained in `layerClosed`. -/
theorem layerOpen_subset_layerClosed (hLow hHigh : ℝ → ℝ → ℝ) :
    layerOpen hLow hHigh ⊆ layerClosed hLow hHigh :=
  fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩

/-- `layerOpen hLow hHigh` is open when `hLow` and `hHigh` are continuous in `(x, y)`. -/
theorem isOpen_layerOpen {hLow hHigh : ℝ → ℝ → ℝ}
    (hLowCont : Continuous (fun q : ℝ × ℝ ↦ hLow q.1 q.2))
    (hHighCont : Continuous (fun q : ℝ × ℝ ↦ hHigh q.1 q.2)) :
    IsOpen (layerOpen hLow hHigh) := by
  have hproj : Continuous (fun p : Vec3 ↦ (p 0, p 1)) :=
    (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
  have h2 : Continuous (fun p : Vec3 ↦ p 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
  exact (isOpen_lt (hLowCont.comp hproj) h2).inter (isOpen_lt h2 (hHighCont.comp hproj))

/-- Continuity of `mkVec3` from continuous coordinate functions. -/
theorem continuous_mkVec3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a ↦ mkVec3 (f a) (g a) (h a)) := by
  have hpi : Continuous (fun a : α ↦ ![f a, g a, h a]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi

/-- `layerOpen hLow hHigh` is path-connected (hence connected) when `hLow < hHigh` everywhere
and both boundary functions are continuous. -/
theorem isConnected_layerOpen {hLow hHigh : ℝ → ℝ → ℝ}
    (hLowCont : Continuous (fun q : ℝ × ℝ ↦ hLow q.1 q.2))
    (hHighCont : Continuous (fun q : ℝ × ℝ ↦ hHigh q.1 q.2))
    (hsep : ∀ x y, hLow x y < hHigh x y) :
    IsConnected (layerOpen hLow hHigh) := by
  have hmid_mem : ∀ x y : ℝ, mkVec3 x y ((hLow x y + hHigh x y) / 2) ∈ layerOpen hLow hHigh := by
    intro x y
    simp only [mem_layerOpen, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    have h := hsep x y
    constructor <;> linarith
  have hpc : IsPathConnected (layerOpen hLow hHigh) := by
    refine ⟨mkVec3 0 0 ((hLow 0 0 + hHigh 0 0) / 2), hmid_mem 0 0, ?_⟩
    intro p hp
    have h1 : JoinedIn (layerOpen hLow hHigh)
        (mkVec3 0 0 ((hLow 0 0 + hHigh 0 0) / 2))
        (mkVec3 (p 0) (p 1) ((hLow (p 0) (p 1) + hHigh (p 0) (p 1)) / 2)) := by
      refine ⟨{
        toFun := fun s ↦
          mkVec3 ((s : ℝ) * p 0) ((s : ℝ) * p 1)
            ((hLow ((s : ℝ) * p 0) ((s : ℝ) * p 1) + hHigh ((s : ℝ) * p 0) ((s : ℝ) * p 1)) / 2)
        continuous_toFun := by
          have hxy : Continuous (fun s : unitInterval ↦ ((s : ℝ) * p 0, (s : ℝ) * p 1)) :=
            (continuous_subtype_val.mul continuous_const).prodMk
              (continuous_subtype_val.mul continuous_const)
          exact continuous_mkVec3
            (continuous_subtype_val.mul continuous_const)
            (continuous_subtype_val.mul continuous_const)
            (((hLowCont.comp hxy).add (hHighCont.comp hxy)).div_const 2)
        source' := by
          apply vec3_ext <;> simp
        target' := by
          apply vec3_ext <;> simp
      }, fun s ↦ hmid_mem ((s : ℝ) * p 0) ((s : ℝ) * p 1)⟩
    have h2 : JoinedIn (layerOpen hLow hHigh)
        (mkVec3 (p 0) (p 1) ((hLow (p 0) (p 1) + hHigh (p 0) (p 1)) / 2)) p := by
      set z0 := (hLow (p 0) (p 1) + hHigh (p 0) (p 1)) / 2
      refine ⟨{
        toFun := fun s ↦ mkVec3 (p 0) (p 1) ((1 - (s : ℝ)) * z0 + (s : ℝ) * p 2)
        continuous_toFun :=
          continuous_mkVec3 continuous_const continuous_const
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const))
        source' := by
          apply vec3_ext <;> simp [z0]
        target' := by
          apply vec3_ext <;> simp
      }, fun s ↦ ?_⟩
      change mkVec3 (p 0) (p 1) ((1 - (s : ℝ)) * z0 + (s : ℝ) * p 2) ∈ layerOpen hLow hHigh
      simp only [mem_layerOpen, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
      have hs0 : (0 : ℝ) ≤ s := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have hsep_p := hsep (p 0) (p 1)
      have hz0_lo : hLow (p 0) (p 1) < z0 := by dsimp [z0]; linarith
      have hz0_hi : z0 < hHigh (p 0) (p 1) := by dsimp [z0]; linarith
      obtain ⟨hp_lo, hp_hi⟩ := hp
      have h1s : 0 ≤ 1 - (s : ℝ) := by linarith
      constructor
      · rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
        · rw [← hs_eq]; linarith
        · have h1 : (1 - (s : ℝ)) * hLow (p 0) (p 1) ≤ (1 - (s : ℝ)) * z0 :=
            mul_le_mul_of_nonneg_left hz0_lo.le h1s
          have h2 : (s : ℝ) * hLow (p 0) (p 1) < (s : ℝ) * p 2 :=
            mul_lt_mul_of_pos_left hp_lo hs_pos
          linarith
      · rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
        · rw [← hs_eq]; linarith
        · have h1 : (1 - (s : ℝ)) * z0 ≤ (1 - (s : ℝ)) * hHigh (p 0) (p 1) :=
            mul_le_mul_of_nonneg_left hz0_hi.le h1s
          have h2 : (s : ℝ) * p 2 < (s : ℝ) * hHigh (p 0) (p 1) :=
            mul_lt_mul_of_pos_left hp_hi hs_pos
          linarith
    exact h1.trans h2
  exact hpc.isConnected

/-- Lower fluid domain `D_η(t) = {(x, y, z) : b(x, y) ≤ z ≤ η(x, y, t)}`. -/
def lowerDomain (b : ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Set Vec3 :=
  layerClosed b (fun x y ↦ η x y t)

theorem lowerDomain_def (b : ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    lowerDomain b η t = layerClosed b (fun x y ↦ η x y t) := rfl

@[simp, grind =]
theorem mem_lowerDomain {b : ℝ → ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {p : Vec3} :
    p ∈ lowerDomain b η t ↔ b (p 0) (p 1) ≤ p 2 ∧ p 2 ≤ η (p 0) (p 1) t := Iff.rfl

/-- Open interior of the lower fluid domain `{(x, y, z) : b(x, y) < z < η(x, y, t)}`. -/
def lowerInterior (b : ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Set Vec3 :=
  layerOpen b (fun x y ↦ η x y t)

theorem lowerInterior_def (b : ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    lowerInterior b η t = layerOpen b (fun x y ↦ η x y t) := rfl

@[simp, grind =]
theorem mem_lowerInterior {b : ℝ → ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {p : Vec3} :
    p ∈ lowerInterior b η t ↔ b (p 0) (p 1) < p 2 ∧ p 2 < η (p 0) (p 1) t := Iff.rfl

/-- Upper fluid domain `D_{η, η̃}(t) = {(x, y, z) : η(x, y, t) ≤ z ≤ η̃(x, y, t)}`. -/
def upperDomain (η ηTilde : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Set Vec3 :=
  layerClosed (fun x y ↦ η x y t) (fun x y ↦ ηTilde x y t)

theorem upperDomain_def (η ηTilde : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    upperDomain η ηTilde t = layerClosed (fun x y ↦ η x y t) (fun x y ↦ ηTilde x y t) := rfl

@[simp, grind =]
theorem mem_upperDomain {η ηTilde : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {p : Vec3} :
    p ∈ upperDomain η ηTilde t ↔ η (p 0) (p 1) t ≤ p 2 ∧ p 2 ≤ ηTilde (p 0) (p 1) t := Iff.rfl

/-- Open interior of the upper fluid domain `{(x, y, z) : η(x, y, t) < z < η̃(x, y, t)}`. -/
def upperInterior (η ηTilde : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Set Vec3 :=
  layerOpen (fun x y ↦ η x y t) (fun x y ↦ ηTilde x y t)

theorem upperInterior_def (η ηTilde : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    upperInterior η ηTilde t = layerOpen (fun x y ↦ η x y t) (fun x y ↦ ηTilde x y t) := rfl

@[simp, grind =]
theorem mem_upperInterior {η ηTilde : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {p : Vec3} :
    p ∈ upperInterior η ηTilde t ↔ η (p 0) (p 1) t < p 2 ∧ p 2 < ηTilde (p 0) (p 1) t := Iff.rfl

/-! ### Section 4: Governing equations and boundary conditions -/

/-- A single-layer classical solution `(u, v, w, P)` of the three-dimensional incompressible
Euler equations in the equatorial $\beta$-plane approximation (Eqs. `\label{Euler_eq}` and
`\label{mass_cons}`, or Eqs. `\label{Euler_eq_tilde}` and `\label{mass_cons_up}`) on a
time-dependent open layer `U(t) ⊆ ℝ³` with constant density `ρ > 0`.

Regularity: for each time `t`, `(u(·, t), v(·, t), w(·, t))` is `C²` on `U(t)`, `P(·, t)` is `C²`
on `U(t)` (so pressure cross-derivatives commute when taking the curl to obtain the vorticity
equation), and `u, v, w` are differentiable in time at every `(p, t)` with `p ∈ U(t)` with
spatial derivatives commuting with time derivatives (specifically, `t ↦ curl(u, v, w)(p, t)` is
consistent with `p ↦ (u_t, v_t, w_t)(p, t)` via `ContDiffOn` of the time derivatives). -/
structure IsBetaPlaneEulerLayer (c : Params) (ρ : ℝ) (U : ℝ → Set Vec3)
    (u v w P : Vec3 → ℝ → ℝ) : Prop where
  /-- Strictly positive fluid density `ρ > 0`. -/
  hρ : 0 < ρ
  /-- For every time `t`, the spatial domain `U t` is open. -/
  isOpen_dom : ∀ t, IsOpen (U t)
  /-- Spatial `C²` regularity of `u(·, t)` on `U t`. -/
  contDiff_u : ∀ t, ContDiffOn ℝ 2 (fun p ↦ u p t) (U t)
  /-- Spatial `C²` regularity of `v(·, t)` on `U t`. -/
  contDiff_v : ∀ t, ContDiffOn ℝ 2 (fun p ↦ v p t) (U t)
  /-- Spatial `C²` regularity of `w(·, t)` on `U t`. -/
  contDiff_w : ∀ t, ContDiffOn ℝ 2 (fun p ↦ w p t) (U t)
  /-- Spatial `C²` regularity of the pressure `P(·, t)` on `U t`. -/
  contDiff_P : ∀ t, ContDiffOn ℝ 2 (fun p ↦ P p t) (U t)
  /-- Spatial differentiability of `u_t(·, t)` on `U t`. -/
  diff_ut : ∀ t, DifferentiableOn ℝ (fun p ↦ tderiv u p t) (U t)
  /-- Spatial differentiability of `v_t(·, t)` on `U t`. -/
  diff_vt : ∀ t, DifferentiableOn ℝ (fun p ↦ tderiv v p t) (U t)
  /-- Spatial differentiability of `w_t(·, t)` on `U t`. -/
  diff_wt : ∀ t, DifferentiableOn ℝ (fun p ↦ tderiv w p t) (U t)
  /-- Time differentiability of `u(p, ·)` at each `(p, t)` with `p ∈ U t`. -/
  diff_t_u : ∀ t, ∀ p ∈ U t, DifferentiableAt ℝ (fun s ↦ u p s) t
  /-- Time differentiability of `v(p, ·)` at each `(p, t)` with `p ∈ U t`. -/
  diff_t_v : ∀ t, ∀ p ∈ U t, DifferentiableAt ℝ (fun s ↦ v p s) t
  /-- Time differentiability of `w(p, ·)` at each `(p, t)` with `p ∈ U t`. -/
  diff_t_w : ∀ t, ∀ p ∈ U t, DifferentiableAt ℝ (fun s ↦ w p s) t
  /-- Schwarz symmetry between `∂_t` and spatial `∂_i` for `u` on `U t`. -/
  comm_tu : ∀ t, ∀ p ∈ U t, ∀ i : Fin 3,
    pderiv i (fun q ↦ tderiv u q t) p = deriv (fun s ↦ pderiv i (fun q ↦ u q s) p) t
  /-- Schwarz symmetry between `∂_t` and spatial `∂_i` for `v` on `U t`. -/
  comm_tv : ∀ t, ∀ p ∈ U t, ∀ i : Fin 3,
    pderiv i (fun q ↦ tderiv v q t) p = deriv (fun s ↦ pderiv i (fun q ↦ v q s) p) t
  /-- Schwarz symmetry between `∂_t` and spatial `∂_i` for `w` on `U t`. -/
  comm_tw : ∀ t, ∀ p ∈ U t, ∀ i : Fin 3,
    pderiv i (fun q ↦ tderiv w q t) p = deriv (fun s ↦ pderiv i (fun q ↦ w q s) p) t
  /-- First Euler momentum equation (`x`-component):
  `u_t + u u_x + v u_y + w u_z + 2 ω w - β y v = -P_x / ρ`. -/
  euler_x : ∀ t, ∀ p ∈ U t,
    tderiv u p t + u p t * pderivX (fun q ↦ u q t) p + v p t * pderivY (fun q ↦ u q t) p +
      w p t * pderivZ (fun q ↦ u q t) p + 2 * c.omega * w p t - c.beta * p 1 * v p t =
      -(pderivX (fun q ↦ P q t) p / ρ)
  /-- Second Euler momentum equation (`y`-component):
  `v_t + u v_x + v v_y + w v_z + β y u + ω² y = -P_y / ρ`. -/
  euler_y : ∀ t, ∀ p ∈ U t,
    tderiv v p t + u p t * pderivX (fun q ↦ v q t) p + v p t * pderivY (fun q ↦ v q t) p +
      w p t * pderivZ (fun q ↦ v q t) p + c.beta * p 1 * u p t + c.omega ^ 2 * p 1 =
      -(pderivY (fun q ↦ P q t) p / ρ)
  /-- Third Euler momentum equation (`z`-component):
  `w_t + u w_x + v w_y + w w_z - 2 ω u - ω² R = -P_z / ρ - g`. -/
  euler_z : ∀ t, ∀ p ∈ U t,
    tderiv w p t + u p t * pderivX (fun q ↦ w q t) p + v p t * pderivY (fun q ↦ w q t) p +
      w p t * pderivZ (fun q ↦ w q t) p - 2 * c.omega * u p t - c.omega ^ 2 * c.radius =
      -(pderivZ (fun q ↦ P q t) p / ρ) - c.gravity
  /-- Incompressibility (mass conservation) condition `u_x + v_y + w_z = 0`. -/
  incomp : ∀ t, ∀ p ∈ U t, div3 (fun q ↦ u q t) (fun q ↦ v q t) (fun q ↦ w q t) p = 0

/-- Residual of the longitudinal (`x`) equatorial $\beta$-plane Euler momentum equation
(Eq. `\label{Euler_eq}`):
`u_t + u u_x + v u_y + w u_z + 2 ω w - β y v + P_x / ρ`. -/
def betaPlaneResidualX (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (p : Vec3) (t : ℝ) : ℝ :=
  tderiv u p t + u p t * pderivX (fun q ↦ u q t) p + v p t * pderivY (fun q ↦ u q t) p +
    w p t * pderivZ (fun q ↦ u q t) p + 2 * c.omega * w p t - c.beta * p 1 * v p t +
    pderivX (fun q ↦ P q t) p / ρ

theorem betaPlaneResidualX_def (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (p : Vec3) (t : ℝ) :
    betaPlaneResidualX c ρ u v w P p t =
      tderiv u p t + u p t * pderivX (fun q ↦ u q t) p + v p t * pderivY (fun q ↦ u q t) p +
        w p t * pderivZ (fun q ↦ u q t) p + 2 * c.omega * w p t - c.beta * p 1 * v p t +
        pderivX (fun q ↦ P q t) p / ρ := rfl

/-- Residual of the latitudinal (`y`) equatorial $\beta$-plane Euler momentum equation
(Eq. `\label{Euler_eq}`):
`v_t + u v_x + v v_y + w v_z + β y u + ω² y + P_y / ρ`. -/
def betaPlaneResidualY (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (p : Vec3) (t : ℝ) : ℝ :=
  tderiv v p t + u p t * pderivX (fun q ↦ v q t) p + v p t * pderivY (fun q ↦ v q t) p +
    w p t * pderivZ (fun q ↦ v q t) p + c.beta * p 1 * u p t + c.omega ^ 2 * p 1 +
    pderivY (fun q ↦ P q t) p / ρ

theorem betaPlaneResidualY_def (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (p : Vec3) (t : ℝ) :
    betaPlaneResidualY c ρ u v w P p t =
      tderiv v p t + u p t * pderivX (fun q ↦ v q t) p + v p t * pderivY (fun q ↦ v q t) p +
        w p t * pderivZ (fun q ↦ v q t) p + c.beta * p 1 * u p t + c.omega ^ 2 * p 1 +
        pderivY (fun q ↦ P q t) p / ρ := rfl

/-- Residual of the vertical (`z`) equatorial $\beta$-plane Euler momentum equation
(Eq. `\label{Euler_eq}`):
`w_t + u w_x + v w_y + w w_z - 2 ω u - ω² R + P_z / ρ + g`. -/
def betaPlaneResidualZ (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (p : Vec3) (t : ℝ) : ℝ :=
  tderiv w p t + u p t * pderivX (fun q ↦ w q t) p + v p t * pderivY (fun q ↦ w q t) p +
    w p t * pderivZ (fun q ↦ w q t) p - 2 * c.omega * u p t - c.omega ^ 2 * c.radius +
    pderivZ (fun q ↦ P q t) p / ρ + c.gravity

theorem betaPlaneResidualZ_def (c : Params) (ρ : ℝ) (u v w P : Vec3 → ℝ → ℝ)
    (p : Vec3) (t : ℝ) :
    betaPlaneResidualZ c ρ u v w P p t =
      tderiv w p t + u p t * pderivX (fun q ↦ w q t) p + v p t * pderivY (fun q ↦ w q t) p +
        w p t * pderivZ (fun q ↦ w q t) p - 2 * c.omega * u p t - c.omega ^ 2 * c.radius +
        pderivZ (fun q ↦ P q t) p / ρ + c.gravity := rfl

theorem IsBetaPlaneEulerLayer.betaPlaneResidualX_eq_zero {c : Params} {ρ : ℝ}
    {U : ℝ → Set Vec3} {u v w P : Vec3 → ℝ → ℝ}
    (hl : IsBetaPlaneEulerLayer c ρ U u v w P) {t : ℝ} {p : Vec3} (hp : p ∈ U t) :
    betaPlaneResidualX c ρ u v w P p t = 0 := by
  rw [betaPlaneResidualX_def]
  linarith [hl.euler_x t p hp]

theorem IsBetaPlaneEulerLayer.betaPlaneResidualY_eq_zero {c : Params} {ρ : ℝ}
    {U : ℝ → Set Vec3} {u v w P : Vec3 → ℝ → ℝ}
    (hl : IsBetaPlaneEulerLayer c ρ U u v w P) {t : ℝ} {p : Vec3} (hp : p ∈ U t) :
    betaPlaneResidualY c ρ u v w P p t = 0 := by
  rw [betaPlaneResidualY_def]
  linarith [hl.euler_y t p hp]

theorem IsBetaPlaneEulerLayer.betaPlaneResidualZ_eq_zero {c : Params} {ρ : ℝ}
    {U : ℝ → Set Vec3} {u v w P : Vec3 → ℝ → ℝ}
    (hl : IsBetaPlaneEulerLayer c ρ U u v w P) {t : ℝ} {p : Vec3} (hp : p ∈ U t) :
    betaPlaneResidualZ c ρ u v w P p t = 0 := by
  rw [betaPlaneResidualZ_def]
  linarith [hl.euler_z t p hp]

/-- Constant vorticity predicate on a time-dependent domain `U(t)`: there exists a constant
vector `Ω₀ ∈ ℝ³` (independent of space `(x, y, z)` and time `t`) such that `curl u(p, t) = Ω₀`
for all `t` and `p ∈ U t`. -/
def HasConstantVorticity (U : ℝ → Set Vec3) (u v w : Vec3 → ℝ → ℝ) : Prop :=
  ∃ Ω₀ : Vec3, ∀ t, ∀ p ∈ U t, vorticity3 u v w p t = Ω₀

theorem hasConstantVorticity_def (U : ℝ → Set Vec3) (u v w : Vec3 → ℝ → ℝ) :
    HasConstantVorticity U u v w =
      ∃ Ω₀ : Vec3, ∀ t, ∀ p ∈ U t, vorticity3 u v w p t = Ω₀ := rfl

@[simp, grind =]
theorem hasConstantVorticity_iff {U : ℝ → Set Vec3} {u v w : Vec3 → ℝ → ℝ} :
    HasConstantVorticity U u v w ↔
      ∃ Ω₀ : Vec3, ∀ t, ∀ p ∈ U t, vorticity3 u v w p t = Ω₀ := Iff.rfl

/-- Boundedness of a scalar field `f(p, t)` on `U(t)` uniformly in space for each fixed `t`
(i.e. `f(·, t) ∈ L^∞(U(t))`, written pointwise for continuous functions). -/
def IsSpatiallyBoundedOn (U : ℝ → Set Vec3) (f : Vec3 → ℝ → ℝ) : Prop :=
  ∀ t, ∃ M : ℝ, ∀ p ∈ U t, |f p t| ≤ M

theorem isSpatiallyBoundedOn_def (U : ℝ → Set Vec3) (f : Vec3 → ℝ → ℝ) :
    IsSpatiallyBoundedOn U f = (∀ t, ∃ M : ℝ, ∀ p ∈ U t, |f p t| ≤ M) := rfl

@[simp, grind =]
theorem isSpatiallyBoundedOn_iff {U : ℝ → Set Vec3} {f : Vec3 → ℝ → ℝ} :
    IsSpatiallyBoundedOn U f ↔ ∀ t, ∃ M : ℝ, ∀ p ∈ U t, |f p t| ≤ M := Iff.rfl

/-- Kinematic boundary condition on the free surface `z = η̃(x, y, t)` (Eq. `\label{kin_fs}`):
`w̃ = η̃_t + ũ η̃_x + ṽ η̃_y` on `z = η̃(x, y, t)`. -/
def IsKinematicFreeSurface (ηTilde : ℝ → ℝ → ℝ → ℝ) (uTilde vTilde wTilde : Vec3 → ℝ → ℝ) : Prop :=
  ∀ x y t,
    wTilde (mkVec3 x y (ηTilde x y t)) t =
      sderivT ηTilde x y t +
        uTilde (mkVec3 x y (ηTilde x y t)) t * sderivX ηTilde x y t +
        vTilde (mkVec3 x y (ηTilde x y t)) t * sderivY ηTilde x y t

theorem isKinematicFreeSurface_def (ηTilde : ℝ → ℝ → ℝ → ℝ)
    (uTilde vTilde wTilde : Vec3 → ℝ → ℝ) :
    IsKinematicFreeSurface ηTilde uTilde vTilde wTilde =
      (∀ x y t,
        wTilde (mkVec3 x y (ηTilde x y t)) t =
          sderivT ηTilde x y t +
            uTilde (mkVec3 x y (ηTilde x y t)) t * sderivX ηTilde x y t +
            vTilde (mkVec3 x y (ηTilde x y t)) t * sderivY ηTilde x y t) := rfl

/-- Kinematic boundary conditions on the interface `z = η(x, y, t)` (Eq. `\label{kin_int}`):
both upper and lower velocities satisfy `w = η_t + u η_x + v η_y` on `z = η(x, y, t)`. -/
def IsKinematicInterface (η : ℝ → ℝ → ℝ → ℝ)
    (u v w uTilde vTilde wTilde : Vec3 → ℝ → ℝ) : Prop :=
  (∀ x y t,
    wTilde (mkVec3 x y (η x y t)) t =
      sderivT η x y t +
        uTilde (mkVec3 x y (η x y t)) t * sderivX η x y t +
        vTilde (mkVec3 x y (η x y t)) t * sderivY η x y t) ∧
  (∀ x y t,
    w (mkVec3 x y (η x y t)) t =
      sderivT η x y t +
        u (mkVec3 x y (η x y t)) t * sderivX η x y t +
        v (mkVec3 x y (η x y t)) t * sderivY η x y t)

theorem isKinematicInterface_def (η : ℝ → ℝ → ℝ → ℝ)
    (u v w uTilde vTilde wTilde : Vec3 → ℝ → ℝ) :
    IsKinematicInterface η u v w uTilde vTilde wTilde =
      ((∀ x y t,
        wTilde (mkVec3 x y (η x y t)) t =
          sderivT η x y t +
            uTilde (mkVec3 x y (η x y t)) t * sderivX η x y t +
            vTilde (mkVec3 x y (η x y t)) t * sderivY η x y t) ∧
      (∀ x y t,
        w (mkVec3 x y (η x y t)) t =
          sderivT η x y t +
            u (mkVec3 x y (η x y t)) t * sderivX η x y t +
            v (mkVec3 x y (η x y t)) t * sderivY η x y t)) := rfl

/-- Kinematic boundary condition on the bed `z = b(x, y)` (Eq. `\label{kin_bed}`):
`w = u b_x + v b_y` on `z = b(x, y)`. -/
def IsKinematicBed (b : ℝ → ℝ → ℝ) (u v w : Vec3 → ℝ → ℝ) : Prop :=
  ∀ x y t,
    w (mkVec3 x y (b x y)) t =
      u (mkVec3 x y (b x y)) t * hderivX b x y +
        v (mkVec3 x y (b x y)) t * hderivY b x y

theorem isKinematicBed_def (b : ℝ → ℝ → ℝ) (u v w : Vec3 → ℝ → ℝ) :
    IsKinematicBed b u v w =
      (∀ x y t,
        w (mkVec3 x y (b x y)) t =
          u (mkVec3 x y (b x y)) t * hderivX b x y +
            v (mkVec3 x y (b x y)) t * hderivY b x y) := rfl

/-- Balance of forces (continuity of pressure) across the interface `z = η(x, y, t)`
(Eq. `\label{bal_int}`). -/
def IsInterfacePressureBalance (η : ℝ → ℝ → ℝ → ℝ) (P PTilde : Vec3 → ℝ → ℝ) : Prop :=
  ∀ x y t, P (mkVec3 x y (η x y t)) t = PTilde (mkVec3 x y (η x y t)) t

theorem isInterfacePressureBalance_def (η : ℝ → ℝ → ℝ → ℝ) (P PTilde : Vec3 → ℝ → ℝ) :
    IsInterfacePressureBalance η P PTilde =
      (∀ x y t, P (mkVec3 x y (η x y t)) t = PTilde (mkVec3 x y (η x y t)) t) := rfl

/-- Dynamic boundary condition on the free surface `z = η̃(x, y, t)` (Eq. `\label{dyn_bc}`):
`P̃(x, y, η̃(x, y, t), t) = p(x + (ω R / 2) t, y)`. -/
def IsDynamicFreeSurface (c : Params) (ηTilde : ℝ → ℝ → ℝ → ℝ)
    (pSurf : ℝ → ℝ → ℝ) (PTilde : Vec3 → ℝ → ℝ) : Prop :=
  ∀ x y t, PTilde (mkVec3 x y (ηTilde x y t)) t = pSurf (x + c.omega * c.radius / 2 * t) y

theorem isDynamicFreeSurface_def (c : Params) (ηTilde : ℝ → ℝ → ℝ → ℝ)
    (pSurf : ℝ → ℝ → ℝ) (PTilde : Vec3 → ℝ → ℝ) :
    IsDynamicFreeSurface c ηTilde pSurf PTilde =
      (∀ x y t,
        PTilde (mkVec3 x y (ηTilde x y t)) t = pSurf (x + c.omega * c.radius / 2 * t) y) := rfl

/-- Complete two-layer stratified geophysical water flow in the equatorial $\beta$-plane
approximation (`\label{threedimeuler}`, Eqs. `\label{Euler_eq}`–`\label{dyn_bc}`). -/
structure IsTwoLayerBetaPlaneFlow (c : Params) (ρ ρTilde : ℝ)
    (b : ℝ → ℝ → ℝ) (η ηTilde : ℝ → ℝ → ℝ → ℝ) (pSurf : ℝ → ℝ → ℝ)
    (u v w P uTilde vTilde wTilde PTilde : Vec3 → ℝ → ℝ) : Prop where
  /-- Differentiability of the bottom boundary `(x, y) ↦ b(x, y)`. -/
  diff_b : Differentiable ℝ (fun q : ℝ × ℝ ↦ b q.1 q.2)
  /-- Differentiability of the prescribed free-surface pressure `(X, Y) ↦ p(X, Y)`. -/
  diff_pSurf : Differentiable ℝ (fun q : ℝ × ℝ ↦ pSurf q.1 q.2)
  /-- Continuity of the interface `η(·, ·, t)` at each time `t`. -/
  cont_η : ∀ t, Continuous (fun q : ℝ × ℝ ↦ η q.1 q.2 t)
  /-- Continuity of the free surface `η̃(·, ·, t)` at each time `t`. -/
  cont_ηTilde : ∀ t, Continuous (fun q : ℝ × ℝ ↦ ηTilde q.1 q.2 t)
  /-- Time differentiability of the interface `t ↦ η(x, y, t)`. -/
  diff_η_t : ∀ x y, Differentiable ℝ (fun t ↦ η x y t)
  /-- Longitudinal differentiability of the interface `x ↦ η(x, y, t)`. -/
  diff_η_x : ∀ y t, Differentiable ℝ (fun x ↦ η x y t)
  /-- Latitudinal differentiability of the interface `y ↦ η(x, y, t)`. -/
  diff_η_y : ∀ x t, Differentiable ℝ (fun y ↦ η x y t)
  /-- Time differentiability of the free surface `t ↦ η̃(x, y, t)`. -/
  diff_ηTilde_t : ∀ x y, Differentiable ℝ (fun t ↦ ηTilde x y t)
  /-- Longitudinal differentiability of the free surface `x ↦ η̃(x, y, t)`. -/
  diff_ηTilde_x : ∀ y t, Differentiable ℝ (fun x ↦ ηTilde x y t)
  /-- Latitudinal differentiability of the free surface `y ↦ η̃(x, y, t)`. -/
  diff_ηTilde_y : ∀ x t, Differentiable ℝ (fun y ↦ ηTilde x y t)
  /-- Non-degeneracy of the lower layer: `b(x, y) < η(x, y, t)` everywhere. -/
  lt_b_η : ∀ x y t, b x y < η x y t
  /-- Non-degeneracy of the upper layer: `η(x, y, t) < η̃(x, y, t)` everywhere. -/
  lt_η_ηTilde : ∀ x y t, η x y t < ηTilde x y t
  /-- Continuity of the lower-layer zonal velocity `u(·, t)` up to `∂D_η(t)`. -/
  cont_lower_u : ∀ t, ContinuousOn (fun p ↦ u p t) (lowerDomain b η t)
  /-- Continuity of the lower-layer meridional velocity `v(·, t)` up to `∂D_η(t)`. -/
  cont_lower_v : ∀ t, ContinuousOn (fun p ↦ v p t) (lowerDomain b η t)
  /-- Continuity of the lower-layer vertical velocity `w(·, t)` up to `∂D_η(t)`. -/
  cont_lower_w : ∀ t, ContinuousOn (fun p ↦ w p t) (lowerDomain b η t)
  /-- Continuity of the lower-layer pressure `P(·, t)` up to `∂D_η(t)`. -/
  cont_lower_P : ∀ t, ContinuousOn (fun p ↦ P p t) (lowerDomain b η t)
  /-- Continuity of the upper-layer zonal velocity `ũ(·, t)` up to `∂D_{η, η̃}(t)`. -/
  cont_upper_u : ∀ t, ContinuousOn (fun p ↦ uTilde p t) (upperDomain η ηTilde t)
  /-- Continuity of the upper-layer meridional velocity `ṽ(·, t)` up to `∂D_{η, η̃}(t)`. -/
  cont_upper_v : ∀ t, ContinuousOn (fun p ↦ vTilde p t) (upperDomain η ηTilde t)
  /-- Continuity of the upper-layer vertical velocity `w̃(·, t)` up to `∂D_{η, η̃}(t)`. -/
  cont_upper_w : ∀ t, ContinuousOn (fun p ↦ wTilde p t) (upperDomain η ηTilde t)
  /-- Continuity of the upper-layer pressure `P̃(·, t)` up to `∂D_{η, η̃}(t)`. -/
  cont_upper_P : ∀ t, ContinuousOn (fun p ↦ PTilde p t) (upperDomain η ηTilde t)
  /-- Lower layer solves the equatorial $\beta$-plane Euler and incompressibility equations. -/
  lowerEuler : IsBetaPlaneEulerLayer c ρ (lowerInterior b η) u v w P
  /-- Upper layer solves the equatorial $\beta$-plane Euler and incompressibility equations. -/
  upperEuler : IsBetaPlaneEulerLayer c ρTilde (upperInterior η ηTilde) uTilde vTilde wTilde PTilde
  /-- Kinematic boundary condition on the free surface `z = η̃(x, y, t)`. -/
  kinFS : IsKinematicFreeSurface ηTilde uTilde vTilde wTilde
  /-- Kinematic boundary conditions on the interface `z = η(x, y, t)`. -/
  kinInt : IsKinematicInterface η u v w uTilde vTilde wTilde
  /-- Kinematic boundary condition on the bottom `z = b(x, y)`. -/
  kinBed : IsKinematicBed b u v w
  /-- Pressure continuity across the interface `z = η(x, y, t)`. -/
  balInt : IsInterfacePressureBalance η P PTilde
  /-- Dynamic boundary condition on the free surface `z = η̃(x, y, t)`. -/
  dynBC : IsDynamicFreeSurface c ηTilde pSurf PTilde

section TwoLayerHelpers

variable {c : Params} {ρ ρTilde : ℝ} {b : ℝ → ℝ → ℝ} {η ηTilde : ℝ → ℝ → ℝ → ℝ}
  {pSurf : ℝ → ℝ → ℝ} {u v w P uTilde vTilde wTilde PTilde : Vec3 → ℝ → ℝ}

/-- Continuity of the bottom boundary `b` on `ℝ × ℝ`. -/
theorem IsTwoLayerBetaPlaneFlow.cont_b
    (h : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf
      u v w P uTilde vTilde wTilde PTilde) :
    Continuous (fun q : ℝ × ℝ ↦ b q.1 q.2) :=
  h.diff_b.continuous

/-- Differentiability of the surface pressure slice `X ↦ pSurf X y`. -/
theorem IsTwoLayerBetaPlaneFlow.diff_pSurf_x
    (h : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf
      u v w P uTilde vTilde wTilde PTilde) (y : ℝ) :
    Differentiable ℝ (fun X ↦ pSurf X y) :=
  h.diff_pSurf.comp (differentiable_id.prodMk (differentiable_const y))

/-- Continuity of the interface `t ↦ η(x, y, t)` in time. -/
theorem IsTwoLayerBetaPlaneFlow.cont_η_t
    (h : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf
      u v w P uTilde vTilde wTilde PTilde) (x y : ℝ) :
    Continuous (fun t ↦ η x y t) :=
  (h.diff_η_t x y).continuous

/-- Continuity of the free surface `t ↦ η̃(x, y, t)` in time. -/
theorem IsTwoLayerBetaPlaneFlow.cont_ηTilde_t
    (h : IsTwoLayerBetaPlaneFlow c ρ ρTilde b η ηTilde pSurf
      u v w P uTilde vTilde wTilde PTilde) (x y : ℝ) :
    Continuous (fun t ↦ ηTilde x y t) :=
  (h.diff_ηTilde_t x y).continuous

end TwoLayerHelpers

end Papers.«arxiv_2310_06937»
