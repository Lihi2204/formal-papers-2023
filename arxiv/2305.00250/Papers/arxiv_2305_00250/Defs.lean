module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Ning, Fuqun Han, Jun Zou, "A
   direct sampling-based deep learning approach for inverse medium scattering problems",
   arXiv:2305.00250, https://arxiv.org/abs/2305.00250, DOI:
   https://doi.org/10.1088/1361-6420/ad0dba. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Definitions for the Direct Sampling-Based Deep Learning Approach (DSM-DL)

Core mathematical definitions for inverse medium scattering in `ℝ²` and `ℝ³`: free-space and
far-field Helmholtz Green's functions, Euclidean surface measure on `∂B(0, R)`, the direct
sampling integral operator `𝒯`, near-field, far-field, normalized, and half-aperture index
functions, the Lippmann–Schwinger scattered-field equation, 2D rotation and reflection operators,
and the rotation-averaged DSM-DL reconstruction scheme.

## Main declarations

* `Papers.arxiv_2305_00250.freeSpaceGreen`: free-space outgoing Helmholtz Green's function in `ℝ²`
  and `ℝ³`.
* `Papers.arxiv_2305_00250.farFieldGreen`: far-field Helmholtz Green's function `G^∞(x, ŷ)`.
* `Papers.arxiv_2305_00250.sphereSurfaceMeasure`: Euclidean surface measure on `∂B(0, R)`.
* `Papers.arxiv_2305_00250.dsmOperator`: direct sampling operator
  `𝒯(u)(x) = ⟨u, G(x, ·)⟩_{L²(S)}`.
* `Papers.arxiv_2305_00250.nearFieldIndex`, `Papers.arxiv_2305_00250.normalizedNearFieldIndex`:
  near-field DSM index functions `Φ(x)` and `Φ̂(x)`.
* `Papers.arxiv_2305_00250.farFieldIndex`, `Papers.arxiv_2305_00250.normalizedFarFieldIndex`:
  far-field DSM index functions `Φ^∞(x)` and `Φ̂^∞(x)`.
* `Papers.arxiv_2305_00250.IsLippmannSchwingerSolution`: Lippmann–Schwinger integral equation for
  the scattered field `u^s`.
* `Papers.arxiv_2305_00250.rotationEquiv`, `Papers.arxiv_2305_00250.rotationOp`,
  `Papers.arxiv_2305_00250.reflectEquiv`, `Papers.arxiv_2305_00250.reflectOp`: 2D rotation and
  line-reflection maps and their induced operators on functions.

## Source correspondence

* `dl_dsm27april23.tex` (`arXiv:2305.00250`):
  * Equations (1)–(5): medium contrast `η = ε_r - 1`, induced current density `I = η u`,
    Lippmann–Schwinger data equation `\label{data equation}`, and free-space Green's function `G`.
  * Equations (6)–(8), `\label{operator}`: near-field index functions `Φ`, `Φ̂` and operator `𝒯`.
  * Equations (12)–(15): far-field index functions `Φ^∞`, `Φ̂^∞` and far-field Green's function
    `G^∞`.
  * Equations (17)–(22), `\label{AlgorithmDLDSM}`: DSM-DL operator composition, scaled inputs,
    average index function `Φ_{ave}`, and training update.
  * Equations (23)–(26): 2D rotation `R_φ`, `ℛ_φ` and reflection `S_d`, `𝒮_d` operators.
  * Equations (28)–(33), `\label{halfInd}`: rotation-averaged reconstruction, relative `L²`
    error `R_e`, and half-circle aperture index function `Φ^Γ_p`.

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_00250

/-! ### Spatial domains, spheres, and Euclidean surface measure -/

/-- Canonical `N`-dimensional real Euclidean space `ℝ^N`. -/
abbrev Euc (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- Surface area of the unit sphere `𝕊^{N-1} ⊂ ℝ^N` (`2π` for `N = 2`, `4π` for `N = 3`). -/
def unitSphereArea (N : ℕ) : ℝ :=
  if N = 2 then 2 * Real.pi else if N = 3 then 4 * Real.pi else 1

@[simp]
theorem unitSphereArea_two : unitSphereArea 2 = 2 * Real.pi := by
  simp [unitSphereArea]

@[simp]
theorem unitSphereArea_three : unitSphereArea 3 = 4 * Real.pi := by
  simp [unitSphereArea]

theorem unitSphereArea_pos (N : ℕ) : 0 < unitSphereArea N := by
  unfold unitSphereArea
  split_ifs <;> positivity

/-- Radial scaling homeomorphism from the unit sphere `𝕊^{N-1}` to `∂B(0, R)` for `R > 0`. -/
def unitToSphere {N : ℕ} (R : ℝ) (hR : 0 < R) :
    sphere (0 : Euc N) 1 ≃ₜ sphere (0 : Euc N) R where
  toFun y := ⟨R • (y : Euc N), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le,
      mem_sphere_zero_iff_norm.mp y.2, mul_one]⟩
  invFun y := ⟨R⁻¹ • (y : Euc N), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      mem_sphere_zero_iff_norm.mp y.2, inv_mul_cancel₀ hR.ne']⟩
  left_inv y := by
    ext
    simp [smul_smul, inv_mul_cancel₀ hR.ne']
  right_inv y := by
    ext
    simp [smul_smul, mul_inv_cancel₀ hR.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem coe_unitToSphere {N : ℕ} (R : ℝ) (hR : 0 < R) (y : sphere (0 : Euc N) 1) :
    ((unitToSphere R hR y : sphere (0 : Euc N) R) : Euc N) = R • (y : Euc N) := by
  rw [unitToSphere]; rfl

@[simp]
theorem coe_unitToSphere_symm {N : ℕ} (R : ℝ) (hR : 0 < R) (y : sphere (0 : Euc N) R) :
    (((unitToSphere R hR).symm y : sphere (0 : Euc N) 1) : Euc N) = R⁻¹ • (y : Euc N) := by
  rw [unitToSphere]; rfl

/-- Euclidean surface measure `dS` on `S = ∂B(0, R) ⊂ ℝ^N` (`R > 0`), obtained by pushing forward
the normalized invariant sphere measure by `ŷ ↦ R • ŷ` and scaling by
`unitSphereArea N * R^{N-1}`. For `R ≤ 0`, defaults to `0`. -/
def sphereSurfaceMeasure (N : ℕ) (R : ℝ) : Measure (sphere (0 : Euc N) R) :=
  if hR : 0 < R then
    ENNReal.ofReal (unitSphereArea N * R ^ (N - 1)) •
      (TauCeti.Probability.uniformSphereMeasure (Euc N)).map (unitToSphere R hR)
  else
    0

theorem sphereSurfaceMeasure_of_pos {N : ℕ} {R : ℝ} (hR : 0 < R) :
    sphereSurfaceMeasure N R =
      ENNReal.ofReal (unitSphereArea N * R ^ (N - 1)) •
        (TauCeti.Probability.uniformSphereMeasure (Euc N)).map (unitToSphere R hR) := by
  simp [sphereSurfaceMeasure, hR]

instance instIsFiniteMeasure_sphereSurfaceMeasure (N : ℕ) (R : ℝ) :
    IsFiniteMeasure (sphereSurfaceMeasure N R) := by
  by_cases hR : 0 < R
  · rw [sphereSurfaceMeasure_of_pos hR]
    have : IsFiniteMeasure
        ((TauCeti.Probability.uniformSphereMeasure (Euc N)).map (unitToSphere R hR)) :=
      Measure.isFiniteMeasure_map (TauCeti.Probability.uniformSphereMeasure (Euc N))
        ⇑(unitToSphere R hR)
    exact ⟨by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  · simp only [sphereSurfaceMeasure, hR, ↓reduceDIte]
    exact MeasureTheory.isFiniteMeasureZero

/-- Integral over `∂B(0, R)` (`R > 0`) expressed as `unitSphereArea N * R^{N-1}` times the
integral over the unit sphere `𝕊^{N-1}` with respect to `uniformSphereMeasure`. -/
theorem integral_sphereSurfaceMeasure {N : ℕ} {R : ℝ} (hR : 0 < R)
    {f : sphere (0 : Euc N) R → ℂ} (hf : Measurable f) :
    ∫ y, f y ∂sphereSurfaceMeasure N R =
      ((unitSphereArea N * R ^ (N - 1) : ℝ) : ℂ) *
        ∫ yHat, f (unitToSphere R hR yHat)
          ∂TauCeti.Probability.uniformSphereMeasure (Euc N) := by
  rw [sphereSurfaceMeasure_of_pos hR, integral_smul_measure,
    integral_map (unitToSphere R hR).continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by have := unitSphereArea_pos N; positivity)]
  simp [Complex.real_smul]

/-- Total surface area of `∂B(0, R)` (`R > 0`) equals `unitSphereArea N * R ^ (N - 1)`. -/
theorem sphereSurfaceMeasure_univ {N : ℕ} [Nontrivial (Euc N)] {R : ℝ} (hR : 0 < R) :
    sphereSurfaceMeasure N R Set.univ = ENNReal.ofReal (unitSphereArea N * R ^ (N - 1)) := by
  rw [sphereSurfaceMeasure_of_pos hR, _root_.smul_apply, smul_eq_mul,
    Measure.map_apply (unitToSphere R hR).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]

/-- Real total surface area `(sphereSurfaceMeasure N R).real Set.univ` is strictly positive for
`R > 0` in nontrivial Euclidean space (`N ≥ 1`). -/
theorem sphereSurfaceMeasure_real_univ_pos {N : ℕ} [Nontrivial (Euc N)] {R : ℝ} (hR : 0 < R) :
    0 < (sphereSurfaceMeasure N R).real Set.univ := by
  rw [Measure.real_def, sphereSurfaceMeasure_univ hR,
    ENNReal.toReal_ofReal (mul_nonneg (unitSphereArea_pos N).le (pow_nonneg hR.le _))]
  exact mul_pos (unitSphereArea_pos N) (pow_pos hR _)

/-- Orthogonal invariance of `sphereSurfaceMeasure N R` under any linear isometry equivalence
`T : Euc N ≃ₗᵢ[ℝ] Euc N`. -/
theorem linearIsometryEquiv_map_sphereSurfaceMeasure {N : ℕ} (R : ℝ)
    (T : Euc N ≃ₗᵢ[ℝ] Euc N) :
    (sphereSurfaceMeasure N R).map (Subtype.map T fun x hx ↦ by simpa using hx) =
      sphereSurfaceMeasure N R := by
  by_cases hR : 0 < R
  · rw [sphereSurfaceMeasure_of_pos hR,
      Measure.map_smul _ (T.continuous.measurable.subtype_map _).aemeasurable,
      Measure.map_map (T.continuous.measurable.subtype_map _)
        (unitToSphere R hR).continuous.measurable]
    have hcomm :
        (Subtype.map T fun x hx ↦ by simpa using hx) ∘ (unitToSphere R hR) =
          (unitToSphere R hR) ∘ (Subtype.map T fun x hx ↦ by simpa using hx) := by
      ext y
      simp [map_smul]
    rw [hcomm, ← Measure.map_map (unitToSphere R hR).continuous.measurable
      (T.continuous.measurable.subtype_map _), T.map_uniformSphereMeasure]
  · simp [sphereSurfaceMeasure, hR]

/-! ### Helmholtz Green's functions and Lippmann–Schwinger scattering -/

/-- Incident plane wave `u^i(x; d) = exp(i k ⟨x, d⟩)` with wavenumber `k` and direction `d`. -/
def incidentPlaneWave {N : ℕ} (k : ℝ) (d x : Euc N) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪x, d⟫_ℝ : ℂ))

theorem incidentPlaneWave_def {N : ℕ} (k : ℝ) (d x : Euc N) :
    incidentPlaneWave k d x = Complex.exp (Complex.I * (k : ℂ) * (⟪x, d⟫_ℝ : ℂ)) := by
  rw [incidentPlaneWave]

/-- Free-space Helmholtz Green's function `G(x, y)` in `ℝ²` (`(i/4) H_0^{(1)}(k ‖x - y‖)`) and
`ℝ³` (`exp(-i k ‖x - y‖) / (4π ‖x - y‖)`), vanishing on the diagonal `x = y`. Note that this
follows the literal Eq. (4) formula in `arXiv:2305.00250`; see `freeSpaceGreenOutgoing` for the
sign-consistent outgoing `ℝ³` kernel `exp(+i k ‖x - y‖) / (4π ‖x - y‖)` matching Eqs. (2), (14),
and (15). -/
def freeSpaceGreen (N : ℕ) (k : ℝ) (x y : Euc N) : ℂ :=
  if x = y then 0
  else if N = 2 then
    (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖x - y‖ : ℝ) : ℂ)
  else
    Complex.exp (-Complex.I * ((k * ‖x - y‖ : ℝ) : ℂ)) /
      ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)

theorem freeSpaceGreen_def (N : ℕ) (k : ℝ) (x y : Euc N) :
    freeSpaceGreen N k x y =
      if x = y then 0
      else if N = 2 then
        (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖x - y‖ : ℝ) : ℂ)
      else
        Complex.exp (-Complex.I * ((k * ‖x - y‖ : ℝ) : ℂ)) /
          ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ) := by
  rw [freeSpaceGreen]

theorem continuous_freeSpaceGreen_sphere {N : ℕ} {k R : ℝ} (hk : 0 < k)
    {x : Euc N} (hx : ‖x‖ < R) :
    Continuous (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreen N k x (y : Euc N)) := by
  have hne : ∀ y : sphere (0 : Euc N) R, x ≠ (y : Euc N) := by
    intro y hxy
    have hy : ‖(y : Euc N)‖ = R := mem_sphere_zero_iff_norm.mp y.2
    linarith [hxy ▸ hy]
  have hnorm_pos : ∀ y : sphere (0 : Euc N) R, 0 < ‖x - (y : Euc N)‖ := fun y ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hne y))
  have heq :
      (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreen N k x (y : Euc N)) =
        fun y : sphere (0 : Euc N) R ↦
          if N = 2 then
            (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)
          else
            Complex.exp (-Complex.I * ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)) /
              ((4 * Real.pi * ‖x - (y : Euc N)‖ : ℝ) : ℂ) := by
    ext y
    simp [freeSpaceGreen_def, hne y]
  rw [heq]
  split_ifs
  · refine continuous_const.mul ?_
    rw [continuous_iff_continuousAt]
    intro y
    have hslit : ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simpa using mul_pos hk (hnorm_pos y)
    have hg : Continuous (fun y : sphere (0 : Euc N) R ↦ ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)) := by
      fun_prop
    have hf := (Complex.analyticOnNhd_hankelH1 0 _ hslit).continuousAt
    exact hf.comp (x := y) hg.continuousAt
  · refine Continuous.div (by fun_prop) (by fun_prop) (fun y ↦ ?_)
    have : 4 * Real.pi * ‖x - (y : Euc N)‖ ≠ 0 := by
      have := hnorm_pos y
      positivity
    exact Complex.ofReal_ne_zero.mpr this

/-- Continuity of `y ↦ freeSpaceGreen N k x y` on `{y ∈ ∂B(0, R) | y ≠ x}` for any `x : Euc N`
and `k > 0`. -/
theorem continuousOn_freeSpaceGreen_sphere {N : ℕ} {k R : ℝ} (hk : 0 < k) (x : Euc N) :
    ContinuousOn (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreen N k x (y : Euc N))
      {y : sphere (0 : Euc N) R | (y : Euc N) ≠ x} := by
  have heq : Set.EqOn (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreen N k x (y : Euc N))
      (fun y : sphere (0 : Euc N) R ↦
        if N = 2 then
          (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)
        else
          Complex.exp (-Complex.I * ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)) /
            ((4 * Real.pi * ‖x - (y : Euc N)‖ : ℝ) : ℂ))
      {y : sphere (0 : Euc N) R | (y : Euc N) ≠ x} := by
    intro y hy
    simp [freeSpaceGreen_def, Ne.symm hy]
  refine ContinuousOn.congr ?_ heq
  split_ifs
  · refine continuousOn_const.mul ?_
    have hg : Continuous (fun y : sphere (0 : Euc N) R ↦
        ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)) := by fun_prop
    refine (Complex.analyticOnNhd_hankelH1 0).continuousOn.comp hg.continuousOn fun y hy ↦ ?_
    rw [Complex.mem_slitPlane_iff]
    left
    have hpos : 0 < ‖x - (y : Euc N)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    simpa using mul_pos hk hpos
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    have hpos : 0 < ‖x - (y : Euc N)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Measurability of `y ↦ freeSpaceGreen N k x y` on `∂B(0, R)` for every `x : Euc N` (including
points outside or on the sphere) when `k > 0`. -/
theorem measurable_freeSpaceGreen_sphere {N : ℕ} {k R : ℝ} (hk : 0 < k) (x : Euc N) :
    Measurable (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreen N k x (y : Euc N)) := by
  have hsub : ({y : sphere (0 : Euc N) R | (y : Euc N) ≠ x}ᶜ).Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hy₁ hy₂
    exact Subtype.ext (hy₁.trans hy₂.symm)
  exact (continuousOn_freeSpaceGreen_sphere hk x).measurable_of_countable_compl hsub.countable

@[simp]
theorem freeSpaceGreen_self (N : ℕ) (k : ℝ) (x : Euc N) :
    freeSpaceGreen N k x x = 0 := by
  simp [freeSpaceGreen]

theorem freeSpaceGreen_two {k : ℝ} {x y : Euc 2} (hxy : x ≠ y) :
    freeSpaceGreen 2 k x y =
      (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖x - y‖ : ℝ) : ℂ) := by
  simp [freeSpaceGreen, hxy]

theorem freeSpaceGreen_three {k : ℝ} {x y : Euc 3} (hxy : x ≠ y) :
    freeSpaceGreen 3 k x y =
      Complex.exp (-Complex.I * ((k * ‖x - y‖ : ℝ) : ℂ)) /
        ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ) := by
  simp [freeSpaceGreen, hxy]

theorem freeSpaceGreen_comm (N : ℕ) (k : ℝ) (x y : Euc N) :
    freeSpaceGreen N k x y = freeSpaceGreen N k y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp [freeSpaceGreen, hxy, hyx, norm_sub_rev]

theorem freeSpaceGreen_linearIsometryEquiv {N : ℕ} (k : ℝ) (T : Euc N ≃ₗᵢ[ℝ] Euc N)
    (x y : Euc N) :
    freeSpaceGreen N k (T x) (T y) = freeSpaceGreen N k x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hTxy : T x ≠ T y := fun h ↦ hxy (T.injective h)
    have hnorm : ‖T x - T y‖ = ‖x - y‖ := by
      rw [← map_sub, T.norm_map]
    simp [freeSpaceGreen, hxy, hTxy, hnorm]

/-- Sign-consistent outgoing free-space Helmholtz Green's function: `(i/4) H_0^{(1)}(k ‖x - y‖)`
in `ℝ²` (identical to `freeSpaceGreen 2`) and `exp(+i k ‖x - y‖) / (4π ‖x - y‖)` in `ℝ³` (matching
the outgoing `+i k |x|` convention of Eqs. (2), (14), and (15)). -/
def freeSpaceGreenOutgoing (N : ℕ) (k : ℝ) (x y : Euc N) : ℂ :=
  if x = y then 0
  else if N = 2 then
    (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖x - y‖ : ℝ) : ℂ)
  else
    Complex.exp (Complex.I * ((k * ‖x - y‖ : ℝ) : ℂ)) /
      ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)

theorem freeSpaceGreenOutgoing_def (N : ℕ) (k : ℝ) (x y : Euc N) :
    freeSpaceGreenOutgoing N k x y =
      if x = y then 0
      else if N = 2 then
        (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖x - y‖ : ℝ) : ℂ)
      else
        Complex.exp (Complex.I * ((k * ‖x - y‖ : ℝ) : ℂ)) /
          ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ) := by
  rw [freeSpaceGreenOutgoing]

@[simp]
theorem freeSpaceGreenOutgoing_self (N : ℕ) (k : ℝ) (x : Euc N) :
    freeSpaceGreenOutgoing N k x x = 0 := by
  simp [freeSpaceGreenOutgoing]

theorem freeSpaceGreenOutgoing_two (k : ℝ) (x y : Euc 2) :
    freeSpaceGreenOutgoing 2 k x y = freeSpaceGreen 2 k x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [freeSpaceGreenOutgoing, freeSpaceGreen, hxy]

theorem freeSpaceGreenOutgoing_three {k : ℝ} {x y : Euc 3} (hxy : x ≠ y) :
    freeSpaceGreenOutgoing 3 k x y =
      Complex.exp (Complex.I * ((k * ‖x - y‖ : ℝ) : ℂ)) /
        ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ) := by
  simp [freeSpaceGreenOutgoing, hxy]

theorem freeSpaceGreenOutgoing_three_eq_star {k : ℝ} (x y : Euc 3) :
    freeSpaceGreenOutgoing 3 k x y = star (freeSpaceGreen 3 k x y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [freeSpaceGreenOutgoing_three hxy, freeSpaceGreen_three hxy, star_div₀,
      Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      neg_neg]

theorem continuous_freeSpaceGreenOutgoing_sphere {N : ℕ} {k R : ℝ} (hk : 0 < k)
    {x : Euc N} (hx : ‖x‖ < R) :
    Continuous (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreenOutgoing N k x (y : Euc N)) := by
  have hne : ∀ y : sphere (0 : Euc N) R, x ≠ (y : Euc N) := by
    intro y hxy
    have hy : ‖(y : Euc N)‖ = R := mem_sphere_zero_iff_norm.mp y.2
    linarith [hxy ▸ hy]
  have hnorm_pos : ∀ y : sphere (0 : Euc N) R, 0 < ‖x - (y : Euc N)‖ := fun y ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hne y))
  have heq :
      (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreenOutgoing N k x (y : Euc N)) =
        fun y : sphere (0 : Euc N) R ↦
          if N = 2 then
            (Complex.I / 4) * Complex.hankelH1 0 ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)
          else
            Complex.exp (Complex.I * ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)) /
              ((4 * Real.pi * ‖x - (y : Euc N)‖ : ℝ) : ℂ) := by
    ext y
    simp [freeSpaceGreenOutgoing_def, hne y]
  rw [heq]
  split_ifs
  · refine continuous_const.mul ?_
    rw [continuous_iff_continuousAt]
    intro y
    have hslit : ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simpa using mul_pos hk (hnorm_pos y)
    have hg : Continuous (fun y : sphere (0 : Euc N) R ↦ ((k * ‖x - (y : Euc N)‖ : ℝ) : ℂ)) := by
      fun_prop
    exact (Complex.analyticOnNhd_hankelH1 0 _ hslit).continuousAt.comp (x := y) hg.continuousAt
  · refine Continuous.div (by fun_prop) (by fun_prop) (fun y ↦ ?_)
    have := hnorm_pos y
    exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Far-field Helmholtz Green's function `G^∞(x, ŷ)` in `ℝ²` and `ℝ³`. -/
def farFieldGreen (N : ℕ) (k : ℝ) (x : Euc N) (yHat : sphere (0 : Euc N) 1) : ℂ :=
  if N = 2 then
    (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) /
        ((Real.sqrt (8 * k * Real.pi) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc N)⟫_ℝ : ℂ))
  else
    ((1 / (4 * Real.pi) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc N)⟫_ℝ : ℂ))

theorem farFieldGreen_def (N : ℕ) (k : ℝ) (x : Euc N) (yHat : sphere (0 : Euc N) 1) :
    farFieldGreen N k x yHat =
      if N = 2 then
        (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) /
            ((Real.sqrt (8 * k * Real.pi) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc N)⟫_ℝ : ℂ))
      else
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc N)⟫_ℝ : ℂ)) := by
  rw [farFieldGreen]

theorem measurable_farFieldGreen (N : ℕ) (k : ℝ) (x : Euc N) :
    Measurable (fun yHat : sphere (0 : Euc N) 1 ↦ farFieldGreen N k x yHat) := by
  simp_rw [farFieldGreen_def]
  split_ifs <;> fun_prop

theorem farFieldGreen_two (k : ℝ) (x : Euc 2) (yHat : sphere (0 : Euc 2) 1) :
    farFieldGreen 2 k x yHat =
      (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) /
          ((Real.sqrt (8 * k * Real.pi) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc 2)⟫_ℝ : ℂ)) := by
  simp [farFieldGreen]

theorem farFieldGreen_three (k : ℝ) (x : Euc 3) (yHat : sphere (0 : Euc 3) 1) :
    farFieldGreen 3 k x yHat =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (⟪x, (yHat : Euc 3)⟫_ℝ : ℂ)) := by
  simp [farFieldGreen]

/-- Medium contrast `η(x) = ε_r(x) - 1`. -/
def mediumContrast {N : ℕ} (εr : Euc N → ℝ) (x : Euc N) : ℝ :=
  εr x - 1

theorem mediumContrast_def {N : ℕ} (εr : Euc N → ℝ) (x : Euc N) :
    mediumContrast εr x = εr x - 1 := by
  rw [mediumContrast]

/-- Induced current density `I(x) = η(x) u(x)` for total field `u = u^i + u^s`. -/
def inducedCurrentDensity {N : ℕ} (εr : Euc N → ℝ) (u : Euc N → ℂ) (x : Euc N) : ℂ :=
  ((mediumContrast εr x : ℝ) : ℂ) * u x

theorem inducedCurrentDensity_def {N : ℕ} (εr : Euc N → ℝ) (u : Euc N → ℂ) (x : Euc N) :
    inducedCurrentDensity εr u x = ((εr x - 1 : ℝ) : ℂ) * u x := by
  rw [inducedCurrentDensity, mediumContrast]

/-- Lippmann–Schwinger integral equation for the scattered field `u^s` generated by relative
permittivity `ε_r` and incident field `u^i` at wavenumber `k`:
`u^s(x) = k² ∫_{ℝ^N} G(x, y) (ε_r(y) - 1) (u^i(y) + u^s(y)) dy`. -/
def IsLippmannSchwingerSolution {N : ℕ} (k : ℝ) (εr : Euc N → ℝ)
    (ui us : Euc N → ℂ) : Prop :=
  ∀ x : Euc N,
    Integrable
      (fun y : Euc N ↦ freeSpaceGreen N k x y * inducedCurrentDensity εr (ui + us) y)
      volume ∧
    us x = ((k ^ 2 : ℝ) : ℂ) *
      ∫ y : Euc N, freeSpaceGreen N k x y * inducedCurrentDensity εr (ui + us) y

theorem isLippmannSchwingerSolution_def {N : ℕ} (k : ℝ) (εr : Euc N → ℝ)
    (ui us : Euc N → ℂ) :
    IsLippmannSchwingerSolution k εr ui us ↔
      ∀ x : Euc N,
        Integrable
          (fun y : Euc N ↦ freeSpaceGreen N k x y * inducedCurrentDensity εr (ui + us) y)
          volume ∧
        us x = ((k ^ 2 : ℝ) : ℂ) *
          ∫ y : Euc N, freeSpaceGreen N k x y * inducedCurrentDensity εr (ui + us) y := by
  rw [IsLippmannSchwingerSolution]

/-- When the homogeneous background satisfies `ε_r(y) = 1` outside a domain `Ω`, the
Lippmann–Schwinger integral over `ℝ^N` coincides with the domain integral `∫ y in Ω, ...`
(Eq. (3)). -/
theorem isLippmannSchwingerSolution_setIntegral_of_eqOn {N : ℕ} {k : ℝ} {εr : Euc N → ℝ}
    {ui us : Euc N → ℂ} {Ω : Set (Euc N)} (hbg : ∀ y ∉ Ω, εr y = 1)
    (hsol : IsLippmannSchwingerSolution k εr ui us) (x : Euc N) :
    us x = ((k ^ 2 : ℝ) : ℂ) *
      ∫ y in Ω, freeSpaceGreen N k x y * inducedCurrentDensity εr (ui + us) y := by
  rw [(hsol x).2]
  congr 1
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  simp [inducedCurrentDensity_def, hbg y hy]

/-- In a homogeneous background `ε_r ≡ 1`, the zero scattered field `u^s ≡ 0` solves the
Lippmann–Schwinger equation for every incident field. -/
theorem isLippmannSchwingerSolution_homogeneous {N : ℕ} (k : ℝ) (ui : Euc N → ℂ) :
    IsLippmannSchwingerSolution k (fun _ ↦ 1) ui (fun _ ↦ 0) := by
  intro x
  have hzero :
      (fun y : Euc N ↦
        freeSpaceGreen N k x y * inducedCurrentDensity (fun _ ↦ 1) (ui + fun _ ↦ 0) y) =
        fun _ ↦ 0 := by
    ext y
    simp [inducedCurrentDensity, mediumContrast]
  rw [hzero]
  exact ⟨integrable_zero _ _ _, by simp⟩

/-! ### Direct sampling operator and index functions -/

/-- Direct sampling integral operator
`𝒯(u)(x) = ⟨u, G(x, ·)⟩_{L²(S)} = ∫_S u(y) star(G(x, y)) dS(y)`
for `u : ∂B(0, R) → ℂ` and `x ∈ ℝ^N`. -/
def dsmOperator (N : ℕ) (k R : ℝ) (u : sphere (0 : Euc N) R → ℂ) (x : Euc N) : ℂ :=
  ∫ y : sphere (0 : Euc N) R, u y * star (freeSpaceGreen N k x (y : Euc N))
    ∂sphereSurfaceMeasure N R

theorem dsmOperator_def (N : ℕ) (k R : ℝ) (u : sphere (0 : Euc N) R → ℂ) (x : Euc N) :
    dsmOperator N k R u x =
      ∫ y : sphere (0 : Euc N) R, u y * star (freeSpaceGreen N k x (y : Euc N))
        ∂sphereSurfaceMeasure N R := by
  rw [dsmOperator]

/-- Outgoing direct sampling integral operator using `freeSpaceGreenOutgoing`. -/
def dsmOperatorOutgoing (N : ℕ) (k R : ℝ) (u : sphere (0 : Euc N) R → ℂ) (x : Euc N) : ℂ :=
  ∫ y : sphere (0 : Euc N) R, u y * star (freeSpaceGreenOutgoing N k x (y : Euc N))
    ∂sphereSurfaceMeasure N R

theorem dsmOperatorOutgoing_def (N : ℕ) (k R : ℝ) (u : sphere (0 : Euc N) R → ℂ) (x : Euc N) :
    dsmOperatorOutgoing N k R u x =
      ∫ y : sphere (0 : Euc N) R, u y * star (freeSpaceGreenOutgoing N k x (y : Euc N))
        ∂sphereSurfaceMeasure N R := by
  rw [dsmOperatorOutgoing]

/-- `L²(S)`-domain direct sampling operator mapping `u ∈ Lp ℂ 2 (sphereSurfaceMeasure N R)` to
functions on an open subdomain `Ω ⊆ B(0, R)`. -/
def dsmOperatorLp (N : ℕ) (k R : ℝ) (Ω : Set (Euc N))
    (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Ω) : ℂ :=
  dsmOperator N k R (u : sphere (0 : Euc N) R → ℂ) (x : Euc N)

theorem dsmOperatorLp_def (N : ℕ) (k R : ℝ) (Ω : Set (Euc N))
    (u : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Ω) :
    dsmOperatorLp N k R Ω u x = dsmOperator N k R (u : sphere (0 : Euc N) R → ℂ) (x : Euc N) := by
  rw [dsmOperatorLp]

/-- Phased near-field DSM index function `𝒯(u^s)(x)` (Remark 1). -/
def phasedNearFieldIndex (N : ℕ) (k R : ℝ) (us : sphere (0 : Euc N) R → ℂ) (x : Euc N) : ℂ :=
  dsmOperator N k R us x

theorem phasedNearFieldIndex_def (N : ℕ) (k R : ℝ) (us : sphere (0 : Euc N) R → ℂ) (x : Euc N) :
    phasedNearFieldIndex N k R us x = dsmOperator N k R us x := by
  rw [phasedNearFieldIndex]

/-- Near-field DSM index function `Φ(x) = |⟨u^s, G(x, ·)⟩_{L²(S)}|`. -/
def nearFieldIndex (N : ℕ) (k R : ℝ) (us : sphere (0 : Euc N) R → ℂ) (x : Euc N) : ℝ :=
  ‖dsmOperator N k R us x‖

theorem nearFieldIndex_def (N : ℕ) (k R : ℝ) (us : sphere (0 : Euc N) R → ℂ) (x : Euc N) :
    nearFieldIndex N k R us x = ‖dsmOperator N k R us x‖ := by
  rw [nearFieldIndex]

theorem nearFieldIndex_nonneg (N : ℕ) (k R : ℝ) (us : sphere (0 : Euc N) R → ℂ) (x : Euc N) :
    0 ≤ nearFieldIndex N k R us x :=
  norm_nonneg _

/-- Outgoing near-field DSM index function `Φ^R(x) = |⟨u^s, G_{out}(x, ·)⟩_{L²(S)}|`. -/
def nearFieldIndexOutgoing (N : ℕ) (k R : ℝ) (us : sphere (0 : Euc N) R → ℂ) (x : Euc N) : ℝ :=
  ‖dsmOperatorOutgoing N k R us x‖

theorem nearFieldIndexOutgoing_def (N : ℕ) (k R : ℝ)
    (us : sphere (0 : Euc N) R → ℂ) (x : Euc N) :
    nearFieldIndexOutgoing N k R us x = ‖dsmOperatorOutgoing N k R us x‖ := by
  rw [nearFieldIndexOutgoing]

theorem nearFieldIndexOutgoing_two (k R : ℝ) (us : sphere (0 : Euc 2) R → ℂ) (x : Euc 2) :
    nearFieldIndexOutgoing 2 k R us x = nearFieldIndex 2 k R us x := by
  simp only [nearFieldIndexOutgoing_def, nearFieldIndex_def, dsmOperatorOutgoing_def,
    dsmOperator_def, freeSpaceGreenOutgoing_two]

/-- Normalized near-field DSM index function
`Φ̂(x) = |⟨u^s, G(x, ·)⟩_{L²(S)}| / (‖u^s‖_{L²(S)} ‖G(x, ·)‖_{L²(S)})`. -/
def normalizedNearFieldIndex (N : ℕ) (k R : ℝ)
    (us : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Euc N) : ℝ :=
  nearFieldIndex N k R (us : sphere (0 : Euc N) R → ℂ) x /
    (‖us‖ * (∫ y : sphere (0 : Euc N) R,
      ‖freeSpaceGreen N k x (y : Euc N)‖ ^ 2 ∂sphereSurfaceMeasure N R) ^ ((1 : ℝ) / 2))

theorem normalizedNearFieldIndex_nonneg (N : ℕ) (k R : ℝ)
    (us : Lp ℂ 2 (sphereSurfaceMeasure N R)) (x : Euc N) :
    0 ≤ normalizedNearFieldIndex N k R us x := by
  unfold normalizedNearFieldIndex
  exact div_nonneg (nearFieldIndex_nonneg N k R _ x) (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))

/-- Cauchy–Schwarz upper bound `Φ̂(x) ≤ 1` for the normalized near-field index function when
`k > 0` and `‖x‖ < R`. -/
theorem normalizedNearFieldIndex_le_one {N : ℕ} {k R : ℝ} (hk : 0 < k)
    (us : Lp ℂ 2 (sphereSurfaceMeasure N R)) {x : Euc N} (hx : ‖x‖ < R) :
    normalizedNearFieldIndex N k R us x ≤ 1 := by
  unfold normalizedNearFieldIndex
  by_cases hden : ‖us‖ * (∫ y : sphere (0 : Euc N) R,
      ‖freeSpaceGreen N k x (y : Euc N)‖ ^ 2 ∂sphereSurfaceMeasure N R) ^ ((1 : ℝ) / 2) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  have hden_pos : 0 < ‖us‖ * (∫ y : sphere (0 : Euc N) R,
      ‖freeSpaceGreen N k x (y : Euc N)‖ ^ 2 ∂sphereSurfaceMeasure N R) ^ ((1 : ℝ) / 2) :=
    lt_of_le_of_ne (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)) (Ne.symm hden)
  rw [div_le_one hden_pos, nearFieldIndex_def, dsmOperator_def]
  have hcont : Continuous (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreen N k x (y : Euc N)) :=
    continuous_freeSpaceGreen_sphere hk hx
  have : CompactSpace (sphere (0 : Euc N) R) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc N) R)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hmemG : MemLp (fun y : sphere (0 : Euc N) R ↦ freeSpaceGreen N k x (y : Euc N)) 2
      (sphereSurfaceMeasure N R) :=
    MemLp.of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ hC y (Set.mem_univ y))
  let gLp : Lp ℂ 2 (sphereSurfaceMeasure N R) := hmemG.toLp _
  have hg_ae : (gLp : sphere (0 : Euc N) R → ℂ) =ᵐ[sphereSurfaceMeasure N R]
      fun y : sphere (0 : Euc N) R ↦ freeSpaceGreen N k x (y : Euc N) :=
    MemLp.coeFn_toLp hmemG
  have hinner_eq : ⟪gLp, us⟫_ℂ =
      ∫ y : sphere (0 : Euc N) R,
        (us : sphere (0 : Euc N) R → ℂ) y * star (freeSpaceGreen N k x (y : Euc N))
        ∂sphereSurfaceMeasure N R := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (hg_ae.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy, RCLike.inner_apply, Complex.star_def]
  have hnorm_gLp : ‖gLp‖ = (∫ y : sphere (0 : Euc N) R,
      ‖freeSpaceGreen N k x (y : Euc N)‖ ^ 2 ∂sphereSurfaceMeasure N R) ^ ((1 : ℝ) / 2) := by
    have hsq : ‖gLp‖ ^ 2 = ∫ y : sphere (0 : Euc N) R,
        ‖freeSpaceGreen N k x (y : Euc N)‖ ^ 2 ∂sphereSurfaceMeasure N R := by
      have hin : (⟪gLp, gLp⟫_ℂ).re = ‖gLp‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [← hin, MeasureTheory.L2.inner_def]
      have hre : (∫ y : sphere (0 : Euc N) R, ⟪gLp y, gLp y⟫_ℂ ∂sphereSurfaceMeasure N R).re =
          ∫ y : sphere (0 : Euc N) R, ‖freeSpaceGreen N k x (y : Euc N)‖ ^ 2
            ∂sphereSurfaceMeasure N R := by
        have hint : Integrable (fun y : sphere (0 : Euc N) R ↦ ⟪gLp y, gLp y⟫_ℂ)
            (sphereSurfaceMeasure N R) :=
          L2.integrable_inner gLp gLp
        change Complex.reCLM (∫ y : sphere (0 : Euc N) R, ⟪gLp y, gLp y⟫_ℂ
          ∂sphereSurfaceMeasure N R) = _
        rw [← Complex.reCLM.integral_comp_comm hint]
        refine integral_congr_ae (hg_ae.mono fun y hy ↦ ?_)
        dsimp only
        rw [hy, inner_self_eq_norm_sq_to_K]
        norm_cast
      exact hre
    rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [← hinner_eq]
  exact (norm_inner_le_norm gLp us).trans_eq (by rw [hnorm_gLp, mul_comm])

/-- Far-field DSM index function `Φ^∞(x) = |⟨u^∞, G^∞(x, ·)⟩_{L²(𝕊^{N-1})}|`. -/
def farFieldIndex (N : ℕ) (k : ℝ) (uInf : sphere (0 : Euc N) 1 → ℂ) (x : Euc N) : ℝ :=
  ‖∫ yHat : sphere (0 : Euc N) 1,
    uInf yHat * star (farFieldGreen N k x yHat)
      ∂sphereSurfaceMeasure N 1‖

theorem farFieldIndex_def (N : ℕ) (k : ℝ) (uInf : sphere (0 : Euc N) 1 → ℂ) (x : Euc N) :
    farFieldIndex N k uInf x =
      ‖∫ yHat : sphere (0 : Euc N) 1,
        uInf yHat * star (farFieldGreen N k x yHat)
          ∂sphereSurfaceMeasure N 1‖ := by
  rw [farFieldIndex]

theorem farFieldIndex_nonneg (N : ℕ) (k : ℝ) (uInf : sphere (0 : Euc N) 1 → ℂ) (x : Euc N) :
    0 ≤ farFieldIndex N k uInf x :=
  norm_nonneg _

theorem continuous_farFieldGreen (N : ℕ) (k : ℝ) (x : Euc N) :
    Continuous (fun yHat : sphere (0 : Euc N) 1 ↦ farFieldGreen N k x yHat) := by
  simp_rw [farFieldGreen_def]
  split_ifs <;> fun_prop

/-- Normalized far-field DSM index function `Φ̂^∞(x)`. -/
def normalizedFarFieldIndex (N : ℕ) (k : ℝ)
    (uInf : Lp ℂ 2 (sphereSurfaceMeasure N 1)) (x : Euc N) : ℝ :=
  farFieldIndex N k (uInf : sphere (0 : Euc N) 1 → ℂ) x /
    (‖uInf‖ * (∫ yHat : sphere (0 : Euc N) 1,
      ‖farFieldGreen N k x yHat‖ ^ 2 ∂sphereSurfaceMeasure N 1) ^ ((1 : ℝ) / 2))

theorem normalizedFarFieldIndex_nonneg (N : ℕ) (k : ℝ)
    (uInf : Lp ℂ 2 (sphereSurfaceMeasure N 1)) (x : Euc N) :
    0 ≤ normalizedFarFieldIndex N k uInf x := by
  unfold normalizedFarFieldIndex
  exact div_nonneg (farFieldIndex_nonneg N k _ x) (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))

/-- Cauchy–Schwarz upper bound `Φ̂^∞(x) ≤ 1` for the normalized far-field index function. -/
theorem normalizedFarFieldIndex_le_one (N : ℕ) (k : ℝ)
    (uInf : Lp ℂ 2 (sphereSurfaceMeasure N 1)) (x : Euc N) :
    normalizedFarFieldIndex N k uInf x ≤ 1 := by
  unfold normalizedFarFieldIndex
  by_cases hden : ‖uInf‖ * (∫ yHat : sphere (0 : Euc N) 1,
      ‖farFieldGreen N k x yHat‖ ^ 2 ∂sphereSurfaceMeasure N 1) ^ ((1 : ℝ) / 2) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  have hden_pos : 0 < ‖uInf‖ * (∫ yHat : sphere (0 : Euc N) 1,
      ‖farFieldGreen N k x yHat‖ ^ 2 ∂sphereSurfaceMeasure N 1) ^ ((1 : ℝ) / 2) :=
    lt_of_le_of_ne (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)) (Ne.symm hden)
  rw [div_le_one hden_pos, farFieldIndex_def]
  have hcont : Continuous (fun yHat : sphere (0 : Euc N) 1 ↦ farFieldGreen N k x yHat) :=
    continuous_farFieldGreen N k x
  have : CompactSpace (sphere (0 : Euc N) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc N) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hmemG : MemLp (fun yHat : sphere (0 : Euc N) 1 ↦ farFieldGreen N k x yHat) 2
      (sphereSurfaceMeasure N 1) :=
    MemLp.of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun yHat ↦ hC yHat (Set.mem_univ yHat))
  let gLp : Lp ℂ 2 (sphereSurfaceMeasure N 1) := hmemG.toLp _
  have hg_ae : (gLp : sphere (0 : Euc N) 1 → ℂ) =ᵐ[sphereSurfaceMeasure N 1]
      fun yHat : sphere (0 : Euc N) 1 ↦ farFieldGreen N k x yHat :=
    MemLp.coeFn_toLp hmemG
  have hinner_eq : ⟪gLp, uInf⟫_ℂ =
      ∫ yHat : sphere (0 : Euc N) 1,
        (uInf : sphere (0 : Euc N) 1 → ℂ) yHat * star (farFieldGreen N k x yHat)
        ∂sphereSurfaceMeasure N 1 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae (hg_ae.mono fun yHat hy ↦ ?_)
    dsimp only
    rw [hy, RCLike.inner_apply, Complex.star_def]
  have hnorm_gLp : ‖gLp‖ = (∫ yHat : sphere (0 : Euc N) 1,
      ‖farFieldGreen N k x yHat‖ ^ 2 ∂sphereSurfaceMeasure N 1) ^ ((1 : ℝ) / 2) := by
    have hsq : ‖gLp‖ ^ 2 = ∫ yHat : sphere (0 : Euc N) 1,
        ‖farFieldGreen N k x yHat‖ ^ 2 ∂sphereSurfaceMeasure N 1 := by
      have hin : (⟪gLp, gLp⟫_ℂ).re = ‖gLp‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [← hin, MeasureTheory.L2.inner_def]
      have hint : Integrable (fun yHat : sphere (0 : Euc N) 1 ↦ ⟪gLp yHat, gLp yHat⟫_ℂ)
          (sphereSurfaceMeasure N 1) :=
        L2.integrable_inner gLp gLp
      change Complex.reCLM (∫ yHat : sphere (0 : Euc N) 1, ⟪gLp yHat, gLp yHat⟫_ℂ
        ∂sphereSurfaceMeasure N 1) = _
      rw [← Complex.reCLM.integral_comp_comm hint]
      refine integral_congr_ae (hg_ae.mono fun yHat hy ↦ ?_)
      dsimp only
      rw [hy, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [← hinner_eq]
  exact (norm_inner_le_norm gLp uInf).trans_eq (by rw [hnorm_gLp, mul_comm])

/-- Half-circle limited-aperture index function
`Φ^Γ(x) = |∫_{Γ} u^s(y) star(G(x, y)) dS(y)|` on the upper semicircle
`Γ = {(y₀, y₁) ∈ S : y₁ ≥ 0}`. -/
def halfCircleIndex (k R : ℝ) (us : sphere (0 : Euc 2) R → ℂ) (x : Euc 2) : ℝ :=
  ‖∫ y : sphere (0 : Euc 2) R in {y | 0 ≤ (y : Euc 2) 1},
    us y * star (freeSpaceGreen 2 k x (y : Euc 2)) ∂sphereSurfaceMeasure 2 R‖

/-! ### 2D rotation and reflection symmetries -/

/-- Counterclockwise rotation `R_φ` by angle `φ` on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
def rotationEquiv (φ : ℝ) : Euc 2 ≃ₗᵢ[ℝ] Euc 2 where
  toFun x := !₂[Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1]
  invFun x := !₂[Real.cos φ * x 0 + Real.sin φ * x 1, -Real.sin φ * x 0 + Real.cos φ * x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc Real.cos φ * (Real.cos φ * x 0 - Real.sin φ * x 1) +
            Real.sin φ * (Real.sin φ * x 0 + Real.cos φ * x 1)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * x 0 := by ring
        _ = x 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc -Real.sin φ * (Real.cos φ * x 0 - Real.sin φ * x 1) +
            Real.cos φ * (Real.sin φ * x 0 + Real.cos φ * x 1)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * x 1 := by ring
        _ = x 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  right_inv x := by
    ext i
    fin_cases i
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc Real.cos φ * (Real.cos φ * x 0 + Real.sin φ * x 1) -
            Real.sin φ * (-Real.sin φ * x 0 + Real.cos φ * x 1)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * x 0 := by ring
        _ = x 0 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc Real.sin φ * (Real.cos φ * x 0 + Real.sin φ * x 1) +
            Real.cos φ * (-Real.sin φ * x 0 + Real.cos φ * x 1)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * x 1 := by ring
        _ = x 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    calc (Real.cos φ * x 0 - Real.sin φ * x 1) ^ 2 + (Real.sin φ * x 0 + Real.cos φ * x 1) ^ 2
        = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]

@[simp]
theorem rotationEquiv_zero_apply (φ : ℝ) (x : Euc 2) :
    rotationEquiv φ x 0 = Real.cos φ * x 0 - Real.sin φ * x 1 := by
  rw [rotationEquiv]; rfl

@[simp]
theorem rotationEquiv_one_apply (φ : ℝ) (x : Euc 2) :
    rotationEquiv φ x 1 = Real.sin φ * x 0 + Real.cos φ * x 1 := by
  rw [rotationEquiv]; rfl

@[simp]
theorem rotationEquiv_symm (φ : ℝ) :
    (rotationEquiv φ).symm = rotationEquiv (-φ) := by
  ext x : 1
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, rotationEquiv_zero_apply, rotationEquiv_one_apply,
      Real.cos_neg, Real.sin_neg]
    linear_combination x.ofLp 0 * (Real.cos_sq_add_sin_sq φ).symm
  · simp only [Fin.mk_one, Fin.isValue, rotationEquiv_zero_apply, rotationEquiv_one_apply,
      Real.cos_neg, Real.sin_neg]
    linear_combination x.ofLp 1 * (Real.cos_sq_add_sin_sq φ).symm

@[simp]
theorem rotationEquiv_zero_angle :
    rotationEquiv 0 = LinearIsometryEquiv.refl ℝ (Euc 2) := by
  ext x i
  fin_cases i <;> simp

theorem rotationEquiv_add (φ₁ φ₂ : ℝ) (x : Euc 2) :
    rotationEquiv (φ₁ + φ₂) x = rotationEquiv φ₁ (rotationEquiv φ₂ x) := by
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Action of `R_φ` on a polar-angle unit vector `(cos α, sin α)`. -/
theorem rotationEquiv_unitVector (φ α : ℝ) :
    rotationEquiv φ !₂[Real.cos α, Real.sin α] = !₂[Real.cos (α + φ), Real.sin (α + φ)] := by
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Rotation operator `ℛ_φ(f)(x) = f(R_{-φ}(x))` on functions over `ℝ²`. -/
def rotationOp {α : Type*} (φ : ℝ) (f : Euc 2 → α) (x : Euc 2) : α :=
  f (rotationEquiv (-φ) x)

@[simp]
theorem rotationOp_apply {α : Type*} (φ : ℝ) (f : Euc 2 → α) (x : Euc 2) :
    rotationOp φ f x = f (rotationEquiv (-φ) x) := by
  rw [rotationOp]

@[simp]
theorem rotationOp_zero {α : Type*} (f : Euc 2 → α) :
    rotationOp 0 f = f := by
  ext x
  simp

theorem rotationOp_add {α : Type*} (φ₁ φ₂ : ℝ) (f : Euc 2 → α) :
    rotationOp (φ₁ + φ₂) f = rotationOp φ₁ (rotationOp φ₂ f) := by
  ext x
  simp only [rotationOp_apply, neg_add_rev]
  rw [← rotationEquiv_add, add_comm (-φ₂) (-φ₁)]

/-- Orthogonal reflection `S_d(x) = 2 ⟨x, d⟩ d - x` across the line spanned by a unit direction
`d ∈ ℝ²` (`‖d‖ = 1`). -/
def reflectEquiv (d : Euc 2) (hd : ‖d‖ = 1) : Euc 2 ≃ₗᵢ[ℝ] Euc 2 where
  toFun x := (2 * ⟪x, d⟫_ℝ) • d - x
  invFun x := (2 * ⟪x, d⟫_ℝ) • d - x
  map_add' x y := by
    rw [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    rw [real_inner_smul_left, RingHom.id_apply, ← mul_assoc, mul_comm (2 : ℝ) c, mul_assoc,
      ← smul_smul, ← smul_sub]
  left_inv x := by
    have hdd : ⟪d, d⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hd, one_pow]
    have hinner : ⟪(2 * ⟪x, d⟫_ℝ) • d - x, d⟫_ℝ = ⟪x, d⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, hdd]
      ring
    dsimp only
    rw [hinner]
    abel
  right_inv x := by
    have hdd : ⟪d, d⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hd, one_pow]
    have hinner : ⟪(2 * ⟪x, d⟫_ℝ) • d - x, d⟫_ℝ = ⟪x, d⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, hdd]
      ring
    dsimp only
    rw [hinner]
    abel
  norm_map' x := by
    change ‖(2 * ⟪x, d⟫_ℝ) • d - x‖ = ‖x‖
    have hdd : ⟪d, d⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hd, one_pow]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    calc ⟪(2 * ⟪x, d⟫_ℝ) • d - x, (2 * ⟪x, d⟫_ℝ) • d - x⟫_ℝ
        = ⟪(2 * ⟪x, d⟫_ℝ) • d, (2 * ⟪x, d⟫_ℝ) • d⟫_ℝ -
            ⟪(2 * ⟪x, d⟫_ℝ) • d, x⟫_ℝ - ⟪x, (2 * ⟪x, d⟫_ℝ) • d⟫_ℝ + ⟪x, x⟫_ℝ := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right]
          ring
      _ = ⟪x, x⟫_ℝ := by
          simp only [real_inner_smul_left, real_inner_smul_right, hdd, real_inner_comm d x]
          ring

@[simp]
theorem reflectEquiv_apply (d : Euc 2) (hd : ‖d‖ = 1) (x : Euc 2) :
    reflectEquiv d hd x = (2 * ⟪x, d⟫_ℝ) • d - x := by
  rw [reflectEquiv]; rfl

@[simp]
theorem reflectEquiv_symm (d : Euc 2) (hd : ‖d‖ = 1) :
    (reflectEquiv d hd).symm = reflectEquiv d hd := by
  ext x : 1
  rw [LinearIsometryEquiv.symm_apply_eq]
  simp only [reflectEquiv_apply]
  have hdd : ⟪d, d⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hd, one_pow]
  have hinner : ⟪(2 * ⟪x, d⟫_ℝ) • d - x, d⟫_ℝ = ⟪x, d⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, hdd]
    ring
  rw [hinner]
  abel

theorem reflectEquiv_self (d : Euc 2) (hd : ‖d‖ = 1) :
    reflectEquiv d hd d = d := by
  have hdd : ⟪d, d⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hd, one_pow]
  rw [reflectEquiv_apply, hdd, mul_one, two_smul, add_sub_cancel_right]

/-- Polar-coordinate formula for `S_d` when `d = (cos θ_d, sin θ_d)` and `x = r (cos α, sin α)`. -/
theorem reflectEquiv_polar (θd r α : ℝ) :
    have hd : ‖(!₂[Real.cos θd, Real.sin θd] : Euc 2)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    reflectEquiv !₂[Real.cos θd, Real.sin θd] hd !₂[r * Real.cos α, r * Real.sin α] =
      !₂[r * Real.cos (2 * θd - α), r * Real.sin (2 * θd - α)] := by
  intro hd
  have hinner :
      ⟪(!₂[r * Real.cos α, r * Real.sin α] : Euc 2), !₂[Real.cos θd, Real.sin θd]⟫_ℝ =
        r * Real.cos α * Real.cos θd + r * Real.sin α * Real.sin θd := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial]
    ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, reflectEquiv_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hinner, Matrix.cons_val_zero]
    have hcos : Real.cos (2 * θd - α) =
        (2 * Real.cos θd ^ 2 - 1) * Real.cos α + 2 * Real.sin θd * Real.cos θd * Real.sin α := by
      rw [Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
    rw [hcos]
    ring
  · simp only [Fin.mk_one, Fin.isValue, reflectEquiv_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, hinner, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsin : Real.sin (2 * θd - α) =
        2 * Real.sin θd * Real.cos θd * Real.cos α + (2 * Real.sin θd ^ 2 - 1) * Real.sin α := by
      have h1 : Real.cos (2 * θd) = 1 - 2 * Real.sin θd ^ 2 := by
        rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq θd]
        ring
      rw [Real.sin_sub, Real.sin_two_mul, h1]
      ring
    rw [hsin]
    ring

/-- Symmetry (reflection) operator `𝒮_d(f)(x) = f(S_d(x))` on functions over `ℝ²`. -/
def reflectOp {α : Type*} (d : Euc 2) (hd : ‖d‖ = 1) (f : Euc 2 → α) (x : Euc 2) : α :=
  f (reflectEquiv d hd x)

@[simp]
theorem reflectOp_apply {α : Type*} (d : Euc 2) (hd : ‖d‖ = 1) (f : Euc 2 → α) (x : Euc 2) :
    reflectOp d hd f x = f (reflectEquiv d hd x) := by
  rw [reflectOp]

@[simp]
theorem reflectOp_involutive {α : Type*} (d : Euc 2) (hd : ‖d‖ = 1) (f : Euc 2 → α) :
    reflectOp d hd (reflectOp d hd f) = f := by
  ext x
  simp only [reflectOp_apply]
  have h : (reflectEquiv d hd) ((reflectEquiv d hd) x) = x := by
    conv_lhs => arg 1; rw [← reflectEquiv_symm d hd]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  rw [h]

/-! ### Equispaced incident directions, DSM-DL averaging, and metrics -/

/-- `i`-th equispaced incident direction `d_i = (cos(2π i / N_i), sin(2π i / N_i))` for
`i : Fin N_i`. -/
def equispacedDirection (N_i : ℕ) (i : Fin N_i) : Euc 2 :=
  !₂[Real.cos (2 * Real.pi * (i : ℝ) / (N_i : ℝ)),
     Real.sin (2 * Real.pi * (i : ℝ) / (N_i : ℝ))]

theorem equispacedDirection_def (N_i : ℕ) (i : Fin N_i) :
    equispacedDirection N_i i =
      !₂[Real.cos (2 * Real.pi * (i : ℝ) / (N_i : ℝ)),
         Real.sin (2 * Real.pi * (i : ℝ) / (N_i : ℝ))] := by
  rw [equispacedDirection]

theorem norm_equispacedDirection (N_i : ℕ) (i : Fin N_i) :
    ‖equispacedDirection N_i i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [equispacedDirection, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- Discrete rotation angle `φ_j = 2π j / N_i` for `j : Fin N_i`. -/
def discreteRotationAngle (N_i : ℕ) (j : Fin N_i) : ℝ :=
  2 * Real.pi * (j : ℝ) / (N_i : ℝ)

theorem discreteRotationAngle_def (N_i : ℕ) (j : Fin N_i) :
    discreteRotationAngle N_i j = 2 * Real.pi * (j : ℝ) / (N_i : ℝ) := by
  rw [discreteRotationAngle]

/-- Average index function `Φ_{ave}(x) = (1 / N_i) ∑_{p : Fin N_i} Φ_p(x)`. -/
def averageIndexFunction {N : ℕ} (N_i : ℕ) (Φs : Fin N_i → Euc N → ℝ) (x : Euc N) : ℝ :=
  ((N_i : ℝ)⁻¹) * ∑ p : Fin N_i, Φs p x

theorem averageIndexFunction_def {N : ℕ} (N_i : ℕ) (Φs : Fin N_i → Euc N → ℝ) (x : Euc N) :
    averageIndexFunction N_i Φs x = ((N_i : ℝ)⁻¹) * ∑ p : Fin N_i, Φs p x := by
  rw [averageIndexFunction]

/-- Rotation-averaged DSM-DL reconstruction
`ε̃_r = (1 / N_i) ∑_{j : Fin N_i} ℛ_{-φ_j}(𝒢_Θ(Φ^d_{ℛ_{φ_j}(ε_r)}))`. -/
def rotationAveragedReconstruction (N_i : ℕ)
    (net : (Fin N_i → Euc 2 → ℝ) → (Euc 2 → ℝ))
    (augmentedChannels : Fin N_i → (Fin N_i → Euc 2 → ℝ)) : Euc 2 → ℝ :=
  fun x ↦ ((N_i : ℝ)⁻¹) * ∑ j : Fin N_i,
    rotationOp (-discreteRotationAngle N_i j) (net (augmentedChannels j)) x

theorem rotationAveragedReconstruction_def (N_i : ℕ)
    (net : (Fin N_i → Euc 2 → ℝ) → (Euc 2 → ℝ))
    (augmentedChannels : Fin N_i → (Fin N_i → Euc 2 → ℝ)) (x : Euc 2) :
    rotationAveragedReconstruction N_i net augmentedChannels x =
      ((N_i : ℝ)⁻¹) * ∑ j : Fin N_i,
        rotationOp (-discreteRotationAngle N_i j) (net (augmentedChannels j)) x := by
  rw [rotationAveragedReconstruction]

/-- Scaled DSM-DL input channels `(2 / C) * Φ_p(x)` (Section 3, line 248). -/
def scaledIndexChannels {N : ℕ} (N_i : ℕ) (C : ℝ) (Φs : Fin N_i → Euc N → ℝ) :
    Fin N_i → Euc N → ℝ :=
  fun p x ↦ (2 / C) * Φs p x

theorem scaledIndexChannels_def {N : ℕ} (N_i : ℕ) (C : ℝ) (Φs : Fin N_i → Euc N → ℝ)
    (p : Fin N_i) (x : Euc N) :
    scaledIndexChannels N_i C Φs p x = (2 / C) * Φs p x := by
  rw [scaledIndexChannels]

/-- Two-term `π`-rotation-averaged DSM-DL reconstruction
`ε̃_r = (1 / 2) (𝒢_Θ(Φ_{ε_r}) + ℛ_π(𝒢_Θ(Φ_{ℛ_π(ε_r)})))` (Eq. (31), line 446). -/
def twoTermRotationAveragedReconstruction (N_i : ℕ)
    (net : (Fin N_i → Euc 2 → ℝ) → (Euc 2 → ℝ))
    (channels0 channelsPi : Fin N_i → Euc 2 → ℝ) : Euc 2 → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * (net channels0 x + rotationOp Real.pi (net channelsPi) x)

theorem twoTermRotationAveragedReconstruction_def (N_i : ℕ)
    (net : (Fin N_i → Euc 2 → ℝ) → (Euc 2 → ℝ))
    (channels0 channelsPi : Fin N_i → Euc 2 → ℝ) (x : Euc 2) :
    twoTermRotationAveragedReconstruction N_i net channels0 channelsPi x =
      (1 / 2 : ℝ) * (net channels0 x + rotationOp Real.pi (net channelsPi) x) := by
  rw [twoTermRotationAveragedReconstruction]

/-- ReLU activation function `f(x) = max(0, x)`. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Relative `L²` reconstruction error `R_e = ‖ε̃_r - ε_r‖_{L²} / ‖ε_r‖_{L²}`. -/
def relativeL2Error {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (εRec εTrue : Lp ℝ 2 μ) : ℝ :=
  ‖εRec - εTrue‖ / ‖εTrue‖

end Papers.arxiv_2305_00250
