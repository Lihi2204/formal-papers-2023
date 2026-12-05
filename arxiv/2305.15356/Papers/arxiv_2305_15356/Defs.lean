module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Foundational Definitions for Time-Zero Limits of Kaden's Spirals and 2D Euler

Core mathematical objects from Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* Planar coordinate bridges (`toComplex`, `ofComplex`, `perp`, `planarCurl2D`) and the horizontal
  half-line slit $\Sigma = \{(x_1, 0) : x_1 \ge 0\}$ (`halfLineSlit`, `halfLineSlitC`).
* Kaden's self-similar spiral parametrization (`kadenRadius`, `kadenAngle`, `kadenSpiralParam`,
  `kadenSpiralRadiusParam`, `kadenSpiralCurve`), Kaden vorticity measures $\omega_t$
  (`kadenDensity`, `kadenVorticityMeasure`), and the time-zero limit vorticity measure $\omega_0$
  (`timeZeroVorticityMeasure`).
* Planar Biot–Savart velocity operators (`biotSavartVelocity`, `biotSavartVelocityC`,
  `timeZeroVelocity`, `kadenVelocity`, `kadenProfile`) and complex inner/outer vorticity moments
  $m_{r,n}(\omega)$ and $M_{r,k}(\omega)$ (`innerMoment`, `outerMoment`).
* Symmetric Cauchy principal value on $(0, \infty)$ (`cauchyPVPos`, `HasCauchyPVPos`), weak
  steady-state 2D incompressible Euler equations (`convectiveWeakPairing`,
  `IsWeakSteadyEuler`), slit vortex-sheet regularity (`SlitVortexSheet`), and boundary momentum
  fluxes (`circleMomentumFlux`, `slitMomentumFlux`).

## Source correspondence

* Section 1 (`\label{definicje}`–`\label{momenty_zewn}`): `kadenRadius`, `kadenAngle`,
  `kadenSpiralParam`, `kadenDensity`, `kadenVorticityMeasure`, `timeZeroVorticityMeasure`,
  `biotSavartVelocity`, `biotSavartVelocityC`, `innerMoment`, `outerMoment`.
* Section 2 (`\label{raz}`–`\label{dwa}`): `halfLineSlit`, `planarCurl2D`,
  `convectiveWeakPairing`, `IsWeakSteadyEuler`, `SlitVortexSheet`, `circleMomentumFlux`,
  `slitMomentumFlux`.
* Section 3–4: `cauchyPVPos`, `HasCauchyPVPos`,
  `timeZeroVelocity`, `kadenVelocity`, `kadenProfile`.

## Formalization notes

In Lemma 2.1 (`\label{lemat}`, `\eqref{zlematu}`), the slit boundary integral is stated with
$+\frac{1}{2}(\|v^+\|^2 - \|v^-\|^2)\phi_1 + \phi \cdot (v^+ - v^-) v_2^+$; integrating by parts
with the outward unit normal $(0, -1)$ from $\{x_2 > 0\}$ and $(0, 1)$ from $\{x_2 < 0\}$ yields
`slitMomentumFlux` with $+\frac{1}{2}(\|v^+\|^2 - \|v^-\|^2)\phi_2 -
\langle \phi, v^+ - v^- \rangle v_2^+$ (see `README.md` `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions Gradient InnerProductSpace Interval Real ENNReal

/-! ### Planar coordinates, rotation, and differential operators -/

/-- Canonical identification of $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with the complex plane
$\mathbb{C}$ via $(x_1, x_2) \mapsto x_1 + i x_2$. -/
def toComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨x 0, x 1⟩

/-- Canonical identification of $\mathbb{C}$ with $\mathbb{R}^2$ via
$z \mapsto (\mathrm{Re}\,z, \mathrm{Im}\,z)$. -/
def ofComplex (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z.re, z.im]

theorem toComplex_def (x : EuclideanSpace ℝ (Fin 2)) : toComplex x = ⟨x 0, x 1⟩ := by rfl

theorem ofComplex_def (z : ℂ) : ofComplex z = !₂[z.re, z.im] := by rfl

@[simp, grind =]
theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := by
  apply Complex.ext <;> simp [toComplex, ofComplex]

@[simp]
theorem ofComplex_toComplex (x : EuclideanSpace ℝ (Fin 2)) : ofComplex (toComplex x) = x := by
  ext i
  fin_cases i <;> simp [toComplex, ofComplex]

@[simp]
theorem toComplex_apply_re (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).re = x 0 := by rfl

@[simp]
theorem toComplex_apply_im (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).im = x 1 := by rfl

@[simp]
theorem ofComplex_apply_zero (z : ℂ) : ofComplex z 0 = z.re := by rfl

@[simp]
theorem ofComplex_apply_one (z : ℂ) : ofComplex z 1 = z.im := by rfl

@[simp]
theorem toComplex_zero : toComplex (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
  Complex.ext rfl rfl

@[simp]
theorem toComplex_add (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex (x + y) = toComplex x + toComplex y :=
  Complex.ext rfl rfl

@[simp]
theorem toComplex_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex (x - y) = toComplex x - toComplex y :=
  Complex.ext rfl rfl

@[simp]
theorem toComplex_neg (x : EuclideanSpace ℝ (Fin 2)) : toComplex (-x) = -toComplex x :=
  Complex.ext rfl rfl

@[simp]
theorem toComplex_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex (c • x) = (c : ℂ) * toComplex x := by
  apply Complex.ext <;> simp [toComplex]

@[simp]
theorem ofComplex_zero : ofComplex 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem ofComplex_add (z w : ℂ) : ofComplex (z + w) = ofComplex z + ofComplex w := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem ofComplex_sub (z w : ℂ) : ofComplex (z - w) = ofComplex z - ofComplex w := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem ofComplex_neg (z : ℂ) : ofComplex (-z) = -ofComplex z := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem ofComplex_real_mul (c : ℝ) (z : ℂ) : ofComplex ((c : ℂ) * z) = c • ofComplex z := by
  ext i
  fin_cases i <;> simp [ofComplex]

theorem ofComplex_smul (c : ℝ) (z : ℂ) : ofComplex (c • z) = c • ofComplex z := by
  rw [Complex.real_smul, ofComplex_real_mul]

theorem toComplex_inj {x y : EuclideanSpace ℝ (Fin 2)} : toComplex x = toComplex y ↔ x = y :=
  ⟨fun h ↦ by simpa using congrArg ofComplex h, congrArg toComplex⟩

theorem ofComplex_inj {z w : ℂ} : ofComplex z = ofComplex w ↔ z = w :=
  ⟨fun h ↦ by simpa using congrArg toComplex h, congrArg ofComplex⟩

@[simp]
theorem norm_toComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplex x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, EuclideanSpace.norm_sq_eq]
  simp [Complex.normSq_apply, Fin.sum_univ_two, sq]

@[simp]
theorem norm_ofComplex (z : ℂ) : ‖ofComplex z‖ = ‖z‖ := by
  rw [← norm_toComplex, toComplex_ofComplex]

@[fun_prop]
theorem continuous_toComplex : Continuous toComplex := by
  have h : toComplex = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    ext x
    apply Complex.ext <;> simp [toComplex]
  rw [h]
  fun_prop

@[fun_prop]
theorem measurable_toComplex : Measurable toComplex :=
  continuous_toComplex.measurable

@[fun_prop]
theorem continuous_ofComplex : Continuous ofComplex := by
  have h : ofComplex =
      fun z : ℂ ↦ z.re • EuclideanSpace.single 0 1 + z.im • EuclideanSpace.single 1 1 := by
    ext z i
    fin_cases i <;> simp [ofComplex]
  rw [h]
  fun_prop

@[fun_prop]
theorem measurable_ofComplex : Measurable ofComplex :=
  continuous_ofComplex.measurable

/-- Counterclockwise $\pi/2$ rotation $x^\perp = (-x_2, x_1)$ on $\mathbb{R}^2$. -/
def perp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-x 1, x 0]

theorem perp_def (x : EuclideanSpace ℝ (Fin 2)) : perp x = !₂[-x 1, x 0] := by rfl

@[simp, grind =]
theorem perp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : perp x 0 = -x 1 := by rfl

@[simp, grind =]
theorem perp_apply_one (x : EuclideanSpace ℝ (Fin 2)) : perp x 1 = x 0 := by rfl

@[simp]
theorem perp_zero : perp (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i
  fin_cases i <;> simp [perp]

@[simp]
theorem perp_add (x y : EuclideanSpace ℝ (Fin 2)) : perp (x + y) = perp x + perp y := by
  ext i
  fin_cases i <;> simp [perp]; ring

@[simp]
theorem perp_sub (x y : EuclideanSpace ℝ (Fin 2)) : perp (x - y) = perp x - perp y := by
  ext i
  fin_cases i <;> simp [perp]; ring

@[simp]
theorem perp_neg (x : EuclideanSpace ℝ (Fin 2)) : perp (-x) = -perp x := by
  ext i
  fin_cases i <;> simp [perp]

@[simp]
theorem perp_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : perp (c • x) = c • perp x := by
  ext i
  fin_cases i <;> simp [perp, mul_neg]

@[simp]
theorem perp_perp (x : EuclideanSpace ℝ (Fin 2)) : perp (perp x) = -x := by
  ext i
  fin_cases i <;> simp [perp]

theorem perp_eq_rotQuarterFinTwoₗᵢ (x : EuclideanSpace ℝ (Fin 2)) :
    perp x = EuclideanSpace.rotQuarterFinTwoₗᵢ x := by
  ext i
  fin_cases i <;> rfl

@[fun_prop]
theorem continuous_perp : Continuous perp := by
  have h : perp = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-x 1) • EuclideanSpace.single 0 1 + (x 0) • EuclideanSpace.single 1 1 := by
    ext x i
    fin_cases i <;> simp [perp]
  rw [h]
  fun_prop

@[fun_prop]
theorem measurable_perp : Measurable perp :=
  continuous_perp.measurable

@[simp]
theorem toComplex_perp (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex (perp x) = Complex.I * toComplex x := by
  apply Complex.ext <;> simp [toComplex, perp]

@[simp]
theorem ofComplex_I_mul (z : ℂ) : ofComplex (Complex.I * z) = perp (ofComplex z) := by
  apply Function.LeftInverse.injective ofComplex_toComplex
  simp

@[simp]
theorem norm_perp (x : EuclideanSpace ℝ (Fin 2)) : ‖perp x‖ = ‖x‖ := by
  rw [← norm_toComplex, toComplex_perp, norm_mul, Complex.norm_I, one_mul, norm_toComplex]

theorem inner_ofComplex (z w : ℂ) :
    ⟪ofComplex z, ofComplex w⟫_ℝ = (z * star w).re := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, ofComplex]
  ring

/-- Scalar planar vorticity $\mathrm{curl}\,v(x) = \partial_1 v_2(x) - \partial_2 v_1(x)$
on $\mathbb{R}^2$, coinciding with `TauCeti.PDE.scalarCurl2D`. -/
abbrev planarCurl2D :
    (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  TauCeti.PDE.scalarCurl2D

/-- The non-negative horizontal half-line $\Sigma = \{(x_1, 0) \in \mathbb{R}^2 : x_1 \ge 0\}$. -/
def halfLineSlit : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 1 = 0}

/-- The non-negative real half-line
$\Sigma_{\mathbb{C}} = \{z \in \mathbb{C} : \mathrm{Re}\,z \ge 0,\, \mathrm{Im}\,z = 0\}$. -/
def halfLineSlitC : Set ℂ :=
  {z | 0 ≤ z.re ∧ z.im = 0}

theorem halfLineSlit_def :
    halfLineSlit = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0} := by rfl

theorem halfLineSlitC_def :
    halfLineSlitC = {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by rfl

@[simp]
theorem mem_halfLineSlit_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ halfLineSlit ↔ 0 ≤ x 0 ∧ x 1 = 0 := Iff.rfl

@[simp]
theorem mem_halfLineSlitC_iff {z : ℂ} :
    z ∈ halfLineSlitC ↔ 0 ≤ z.re ∧ z.im = 0 := Iff.rfl

theorem toComplex_mem_halfLineSlitC_iff {x : EuclideanSpace ℝ (Fin 2)} :
    toComplex x ∈ halfLineSlitC ↔ x ∈ halfLineSlit := Iff.rfl

theorem ofComplex_mem_halfLineSlit_iff {z : ℂ} :
    ofComplex z ∈ halfLineSlit ↔ z ∈ halfLineSlitC := Iff.rfl

@[fun_prop]
theorem continuous_slitEmbed :
    Continuous (fun s : ℝ ↦ (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))) := by
  have h : (fun s : ℝ ↦ (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))) =
      fun s : ℝ ↦ ofComplex (s : ℂ) := by
    ext s i
    fin_cases i <;> simp [ofComplex]
  rw [h]
  exact continuous_ofComplex.comp Complex.continuous_ofReal

@[fun_prop]
theorem measurable_slitEmbed :
    Measurable (fun s : ℝ ↦ (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))) :=
  continuous_slitEmbed.measurable

/-! ### Kaden's spirals and time-zero vorticity measures -/

/-- Self-similarity vorticity exponent $\alpha = 2 - \frac{1}{\mu} \in (0, 1)$
for $\mu \in (1/2, 1)$. -/
def kadenExponent (μ : ℝ) : ℝ :=
  2 - 1 / μ

theorem kadenExponent_def (μ : ℝ) : kadenExponent μ = 2 - 1 / μ := by rfl

/-- Radial coordinate $R(\Gamma, t) = \Gamma^{\frac{\mu}{2\mu - 1}}$ of Kaden's spiral. -/
def kadenRadius (μ Γ : ℝ) : ℝ :=
  Γ ^ (μ / (2 * μ - 1))

theorem kadenRadius_def (μ Γ : ℝ) : kadenRadius μ Γ = Γ ^ (μ / (2 * μ - 1)) := by rfl

/-- Angular coordinate $\Theta(\Gamma, t) = \frac{t}{2\pi} \Gamma^{\frac{1}{1 - 2\mu}}$
of Kaden's spiral. -/
def kadenAngle (μ Γ t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) * Γ ^ (1 / (1 - 2 * μ))

theorem kadenAngle_def (μ Γ t : ℝ) :
    kadenAngle μ Γ t = (t / (2 * Real.pi)) * Γ ^ (1 / (1 - 2 * μ)) := by rfl

/-- Cumulative-circulation parametrization
$Z(\Gamma, t) = R(\Gamma, t) e^{i \Theta(\Gamma, t)}$ of Kaden's spiral. -/
def kadenSpiralParam (μ Γ t : ℝ) : ℂ :=
  (kadenRadius μ Γ : ℂ) * Complex.exp (Complex.I * (kadenAngle μ Γ t : ℂ))

theorem kadenSpiralParam_def (μ Γ t : ℝ) :
    kadenSpiralParam μ Γ t =
      (kadenRadius μ Γ : ℂ) * Complex.exp (Complex.I * (kadenAngle μ Γ t : ℂ)) := by rfl

/-- Radial-arc-length parametrization
$s \mapsto s \exp\bigl(\frac{i t}{2\pi} s^{-1/\mu}\bigr)$ of Kaden's spiral for $s > 0$. -/
def kadenSpiralRadiusParam (μ t s : ℝ) : ℂ :=
  (s : ℂ) * Complex.exp (Complex.I * ((t / (2 * Real.pi)) * s ^ (-1 / μ) : ℝ))

theorem kadenSpiralRadiusParam_def (μ t s : ℝ) :
    kadenSpiralRadiusParam μ t s =
      (s : ℂ) * Complex.exp (Complex.I * ((t / (2 * Real.pi)) * s ^ (-1 / μ) : ℝ)) := by rfl

/-- Kaden's spiral curve
$\Sigma_t = \{0\} \cup \{s \exp(\frac{it}{2\pi} s^{-1/\mu}) : s > 0\}$ in $\mathbb{C}$. -/
def kadenSpiralCurve (μ t : ℝ) : Set ℂ :=
  insert 0 ((kadenSpiralRadiusParam μ t) '' Ioi 0)

theorem kadenSpiralCurve_def (μ t : ℝ) :
    kadenSpiralCurve μ t = insert 0 ((kadenSpiralRadiusParam μ t) '' Ioi 0) := by rfl

@[simp]
theorem mem_kadenSpiralCurve_iff {μ t : ℝ} {z : ℂ} :
    z ∈ kadenSpiralCurve μ t ↔ z = 0 ∨ ∃ s > 0, kadenSpiralRadiusParam μ t s = z :=
  Iff.rfl

@[fun_prop]
theorem measurable_kadenSpiralRadiusParam (μ t : ℝ) :
    Measurable (kadenSpiralRadiusParam μ t) := by
  rw [show kadenSpiralRadiusParam μ t = fun s : ℝ ↦
      (s : ℂ) * Complex.exp (Complex.I *
        ((t / (2 * Real.pi) * s ^ (-1 / μ) : ℝ) : ℂ)) by
    ext s; exact kadenSpiralRadiusParam_def μ t s]
  fun_prop

theorem norm_kadenSpiralRadiusParam (μ t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖kadenSpiralRadiusParam μ t s‖ = s := by
  rw [kadenSpiralRadiusParam, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Radial vorticity density $g_t(s) = (2 - \frac{1}{\mu}) s^{1 - 1/\mu}$
along Kaden's spiral. -/
def kadenDensity (μ s : ℝ) : ℝ :=
  (2 - 1 / μ) * s ^ (1 - 1 / μ)

theorem kadenDensity_def (μ s : ℝ) :
    kadenDensity μ s = (2 - 1 / μ) * s ^ (1 - 1 / μ) := by rfl

/-- Vorticity measure $\omega_t$ on $\mathbb{C}$ supported on Kaden's spiral with radial density
$g_t(s) = (2 - 1/\mu) s^{1 - 1/\mu}$ on $(0, \infty)$. -/
def kadenVorticityMeasure (μ t : ℝ) : Measure ℂ :=
  Measure.map (kadenSpiralRadiusParam μ t)
    ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (kadenDensity μ s)))

theorem kadenVorticityMeasure_def (μ t : ℝ) :
    kadenVorticityMeasure μ t =
      Measure.map (kadenSpiralRadiusParam μ t)
        ((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun s ↦ ENNReal.ofReal (kadenDensity μ s))) := by rfl

/-- Time-zero limit vorticity measure
$d\omega_0(x_1, x_2) = \alpha x_1^{\alpha - 1} \chi_{(0,\infty)}(x_1) \delta_0(x_2)\, dx_1\, dx_2$
on $\mathbb{R}^2$. -/
def timeZeroVorticityMeasure (α : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map (fun s : ℝ ↦ !₂[s, 0])
    ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun s ↦ ENNReal.ofReal (α * s ^ (α - 1))))

theorem timeZeroVorticityMeasure_def (α : ℝ) :
    timeZeroVorticityMeasure α =
      Measure.map (fun s ↦ !₂[s, 0])
        ((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun s ↦ ENNReal.ofReal (α * s ^ (α - 1)))) := by rfl

/-! ### Biot–Savart velocity operators and complex vorticity moments -/

/-- Planar Biot–Savart velocity field
$v(x) = \frac{1}{2\pi} \int_{\mathbb{R}^2} \frac{(x - y)^\perp}{\|x - y\|^2}\, d\omega(y)$
on $\mathbb{R}^2$. -/
def biotSavartVelocity (ω : Measure (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (2 * Real.pi)) • ∫ y, (1 / ‖x - y‖ ^ 2) • perp (x - y) ∂ω

theorem biotSavartVelocity_def (ω : Measure (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    biotSavartVelocity ω x =
      (1 / (2 * Real.pi)) • ∫ y, (1 / ‖x - y‖ ^ 2) • perp (x - y) ∂ω := by
  rfl

/-- Complex-form planar Biot–Savart velocity field
$v(z) = \frac{i}{2\pi} \int_{\mathbb{C}} \frac{1}{\overline{z} - \overline{u}}\, d\omega(u)$
on $\mathbb{C}$. -/
def biotSavartVelocityC (ω : Measure ℂ) (z : ℂ) : ℂ :=
  (Complex.I / (2 * Real.pi)) * ∫ u, (star z - star u)⁻¹ ∂ω

theorem biotSavartVelocityC_def (ω : Measure ℂ) (z : ℂ) :
    biotSavartVelocityC ω z = (Complex.I / (2 * Real.pi)) * ∫ u, (star z - star u)⁻¹ ∂ω := by
  rfl

/-- Time-zero limit velocity field $v_\alpha$ corresponding to $\omega_0$ with exponent $\alpha$. -/
def timeZeroVelocity (α : ℝ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  biotSavartVelocity (timeZeroVorticityMeasure α)

theorem timeZeroVelocity_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    timeZeroVelocity α x = biotSavartVelocity (timeZeroVorticityMeasure α) x := by rfl

/-- Self-similar Kaden spiral velocity field $v(\cdot, t)$ corresponding to $\omega_t$
in complex coordinates. -/
def kadenVelocity (μ t : ℝ) : ℂ → ℂ :=
  biotSavartVelocityC (kadenVorticityMeasure μ t)

theorem kadenVelocity_def (μ t : ℝ) (z : ℂ) :
    kadenVelocity μ t z = biotSavartVelocityC (kadenVorticityMeasure μ t) z := by rfl

/-- Self-similar Kaden spiral profile $w(z) = v(z, 1)$ at unit time $t = 1$. -/
def kadenProfile (μ : ℝ) : ℂ → ℂ :=
  kadenVelocity μ 1

theorem kadenProfile_def (μ : ℝ) (z : ℂ) :
    kadenProfile μ z = kadenVelocity μ 1 z := by rfl

/-- Complex inner moment $m_{r,n}(\omega) = \int_{B(0,r)} u^n\, d\omega(u)$
of a measure $\omega$ on $\mathbb{C}$. -/
def innerMoment (ω : Measure ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  ∫ u in Metric.ball (0 : ℂ) r, u ^ n ∂ω

theorem innerMoment_def (ω : Measure ℂ) (r : ℝ) (n : ℕ) :
    innerMoment ω r n = ∫ u in Metric.ball (0 : ℂ) r, u ^ n ∂ω := by rfl

/-- Complex outer moment $M_{r,k}(\omega) = \int_{\mathbb{C} \setminus B(0,r)} u^{-k}\, d\omega(u)$
of a measure $\omega$ on $\mathbb{C}$. -/
def outerMoment (ω : Measure ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  ∫ u in (Metric.ball (0 : ℂ) r)ᶜ, u ^ (-(k : ℤ)) ∂ω

theorem outerMoment_def (ω : Measure ℂ) (r : ℝ) (k : ℕ) :
    outerMoment ω r k = ∫ u in (Metric.ball (0 : ℂ) r)ᶜ, u ^ (-(k : ℤ)) ∂ω := by rfl

/-! ### Symmetric Cauchy principal value and weak steady 2D Euler equations -/

/-- Symmetric Cauchy principal value
$\mathrm{PV}\int_0^\infty f(t)\, dt =
\lim_{\varepsilon \to 0^+} \bigl(\int_0^{s-\varepsilon} f(t)\, dt +
\int_{s+\varepsilon}^\infty f(t)\, dt\bigr)$ around a point $s > 0$. -/
def cauchyPVPos (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ))
    (fun ε ↦ (∫ t in (0 : ℝ)..(s - ε), f t) + ∫ t in Ioi (s + ε), f t)

theorem cauchyPVPos_def (f : ℝ → ℝ) (s : ℝ) :
    cauchyPVPos f s = limUnder (𝓝[>] (0 : ℝ))
      (fun ε ↦ (∫ t in (0 : ℝ)..(s - ε), f t) + ∫ t in Ioi (s + ε), f t) := by rfl

/-- Convergence predicate asserting that the symmetric Cauchy principal value of $f$
on $(0, \infty)$ around $s > 0$ exists and equals $L$, requiring local excised integrability
on $[0, s - \varepsilon]$ and $(s + \varepsilon, \infty)$ as $\varepsilon \to 0^+$. -/
def HasCauchyPVPos (f : ℝ → ℝ) (s L : ℝ) : Prop :=
  0 < s ∧
  (∀ᶠ ε in 𝓝[>] (0 : ℝ),
    IntervalIntegrable f volume 0 (s - ε) ∧ IntegrableOn f (Ioi (s + ε)) volume) ∧
  Tendsto (fun ε ↦ (∫ t in (0 : ℝ)..(s - ε), f t) + ∫ t in Ioi (s + ε), f t)
    (𝓝[>] (0 : ℝ)) (𝓝 L)

theorem hasCauchyPVPos_iff (f : ℝ → ℝ) (s L : ℝ) :
    HasCauchyPVPos f s L ↔
      0 < s ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntervalIntegrable f volume 0 (s - ε) ∧ IntegrableOn f (Ioi (s + ε)) volume) ∧
      Tendsto (fun ε ↦ (∫ t in (0 : ℝ)..(s - ε), f t) + ∫ t in Ioi (s + ε), f t)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := Iff.rfl

theorem HasCauchyPVPos.pos {f : ℝ → ℝ} {s L : ℝ} (h : HasCauchyPVPos f s L) : 0 < s :=
  h.1

theorem HasCauchyPVPos.eventually_integrable {f : ℝ → ℝ} {s L : ℝ} (h : HasCauchyPVPos f s L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntervalIntegrable f volume 0 (s - ε) ∧ IntegrableOn f (Ioi (s + ε)) volume :=
  h.2.1

theorem HasCauchyPVPos.tendsto {f : ℝ → ℝ} {s L : ℝ} (h : HasCauchyPVPos f s L) :
    Tendsto (fun ε ↦ (∫ t in (0 : ℝ)..(s - ε), f t) + ∫ t in Ioi (s + ε), f t)
      (𝓝[>] (0 : ℝ)) (𝓝 L) :=
  h.2.2

theorem HasCauchyPVPos.cauchyPVPos_eq {f : ℝ → ℝ} {s L : ℝ} (h : HasCauchyPVPos f s L) :
    cauchyPVPos f s = L :=
  h.tendsto.limUnder_eq

example : ¬ HasCauchyPVPos (fun _ : ℝ ↦ (1 : ℝ)) 1 1 := by
  rintro ⟨_, hint, _⟩
  obtain ⟨ε, hε⟩ := hint.exists
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (1 + ε)) volume := hε.2
  rw [integrableOn_const_iff] at h1
  rcases h1 with h0 | hlt
  · simp at h0
  · exact absurd hlt (by simp [Real.volume_Ioi])

/-- Convective weak pairing $\int_{\mathbb{R}^2} \sum_{i,j=1}^2 v_i v_j \partial_i \phi_j\, dx$
against a smooth compactly supported test vector field
$\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$. -/
def convectiveWeakPairing (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), ∑ i : Fin 2, ∑ j : Fin 2,
    v x i * v x j *
      fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i (1 : ℝ))

theorem convectiveWeakPairing_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2))) :
    convectiveWeakPairing v φ =
      ∫ x : EuclideanSpace ℝ (Fin 2), ∑ i : Fin 2, ∑ j : Fin 2,
        v x i * v x j * fderiv ℝ (fun y ↦ φ y j) x (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Weak steady-state 2D incompressible Euler equations: $v \in L^2_{\mathrm{loc}}(\mathbb{R}^2)$
satisfies $\int_{\mathbb{R}^2} \sum_{i,j} v_i v_j \partial_i \phi_j\, dx = 0$ for every
divergence-free $\phi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R}^2)$ and
$\int_{\mathbb{R}^2} v \cdot \nabla \psi\, dx = 0$ for every
$\psi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R})$. -/
def IsWeakSteadyEuler (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume ∧
  (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)),
    (∀ x, TauCeti.PDE.pointwiseDiv (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x =
      0) → convectiveWeakPairing v φ = 0) ∧
  (∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
    ∫ x, ⟪v x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0)

theorem isWeakSteadyEuler_iff (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsWeakSteadyEuler v ↔
      LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume ∧
      (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), EuclideanSpace ℝ (Fin 2)),
        (∀ x, TauCeti.PDE.pointwiseDiv
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0) →
          convectiveWeakPairing v φ = 0) ∧
      (∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
        ∫ x, ⟪v x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0) := Iff.rfl

/-- Upper-side extension of a slit velocity field $v$ with upper trace $v^+$ onto
$\{x \in \mathbb{R}^2 : x_1 > 0,\, x_2 \ge 0\}$. -/
def upperSlitExt (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (vPlus : ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if x 1 = 0 then vPlus (x 0) else v x

theorem upperSlitExt_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (vPlus : ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    upperSlitExt v vPlus x = if x 1 = 0 then vPlus (x 0) else v x := by rfl

@[simp]
theorem upperSlitExt_of_zero {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus : ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    upperSlitExt v vPlus x = vPlus (x 0) := by
  rw [upperSlitExt_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem upperSlitExt_of_ne {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus : ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) :
    upperSlitExt v vPlus x = v x := by
  rw [upperSlitExt_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Lower-side extension of a slit velocity field $v$ with lower trace $v^-$ onto
$\{x \in \mathbb{R}^2 : x_1 > 0,\, x_2 \le 0\}$. -/
def lowerSlitExt (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (vMinus : ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if x 1 = 0 then vMinus (x 0) else v x

theorem lowerSlitExt_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (vMinus : ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    lowerSlitExt v vMinus x = if x 1 = 0 then vMinus (x 0) else v x := by rfl

@[simp]
theorem lowerSlitExt_of_zero {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vMinus : ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    lowerSlitExt v vMinus x = vMinus (x 0) := by
  rw [lowerSlitExt_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem lowerSlitExt_of_ne {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vMinus : ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) :
    lowerSlitExt v vMinus x = v x := by
  rw [lowerSlitExt_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Regularity, irrotationality/incompressibility off the slit $\Sigma$, two-sided continuity up
to $\Sigma \setminus \{0\}$, normal velocity matching, and origin $L^2$-vanishing conditions
for a steady vortex sheet along $\Sigma$. -/
def SlitVortexSheet (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiffOn ℝ ⊤ v halfLineSlitᶜ ∧
  (∀ x ∈ halfLineSlitᶜ, TauCeti.PDE.pointwiseDiv v x = 0 ∧ planarCurl2D v x = 0) ∧
  ContinuousOn (upperSlitExt v vPlus) {x | 0 < x 0 ∧ 0 ≤ x 1} ∧
  ContinuousOn (lowerSlitExt v vMinus) {x | 0 < x 0 ∧ x 1 ≤ 0} ∧
  (∀ s > 0, vPlus s 1 = vMinus s 1) ∧
  LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume ∧
  Tendsto (fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖v x‖ ^ 2)
    (𝓝[>] 0) (𝓝 0)

theorem slitVortexSheet_iff (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)) :
    SlitVortexSheet v vPlus vMinus ↔
      ContDiffOn ℝ ⊤ v halfLineSlitᶜ ∧
      (∀ x ∈ halfLineSlitᶜ, TauCeti.PDE.pointwiseDiv v x = 0 ∧ planarCurl2D v x = 0) ∧
      ContinuousOn (upperSlitExt v vPlus) {x | 0 < x 0 ∧ 0 ≤ x 1} ∧
      ContinuousOn (lowerSlitExt v vMinus) {x | 0 < x 0 ∧ x 1 ≤ 0} ∧
      (∀ s > 0, vPlus s 1 = vMinus s 1) ∧
      LocallyIntegrable (fun x ↦ ‖v x‖ ^ 2) volume ∧
      Tendsto (fun r : ℝ ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖v x‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Circle boundary momentum flux at radius $r > 0$ with outward normal $n = -x/r$ to $B(0,r)^c$:
$\int_{\partial B(0,r)} ((v \cdot n)(v \cdot \phi) - \frac{1}{2}\|v\|^2 (n \cdot \phi))\,dS$. -/
def circleMomentumFlux (v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    let e := ofComplex (circleMap 0 1 θ)
    let x := ofComplex (circleMap 0 r θ)
    (⟪v x, -e⟫_ℝ * ⟪v x, φ x⟫_ℝ - (1 / 2) * ‖v x‖ ^ 2 * ⟪-e, φ x⟫_ℝ) * r

theorem circleMomentumFlux_def (v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (r : ℝ) :
    circleMomentumFlux v φ r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        let e := ofComplex (circleMap 0 1 θ)
        let x := ofComplex (circleMap 0 r θ)
        (⟪v x, -e⟫_ℝ * ⟪v x, φ x⟫_ℝ - (1 / 2) * ‖v x‖ ^ 2 * ⟪-e, φ x⟫_ℝ) * r := by rfl

/-- Slit boundary momentum flux along $(r, \infty)$ for a vortex sheet with traces $v^\pm$:
$\int_r^\infty \bigl(\frac{1}{2}(\|v^+(s)\|^2 - \|v^-(s)\|^2) \phi_2(s,0) -
\langle \phi(s,0), v^+(s) - v^-(s) \rangle v^+_2(s)\bigr)\,ds$. -/
def slitMomentumFlux (vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  ∫ s in Ioi r,
    ((1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) * φ !₂[s, 0] 1 -
      ⟪φ !₂[s, 0], vPlus s - vMinus s⟫_ℝ * vPlus s 1)

theorem slitMomentumFlux_def (vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    slitMomentumFlux vPlus vMinus φ r =
      ∫ s in Ioi r,
        ((1 / 2) * (‖vPlus s‖ ^ 2 - ‖vMinus s‖ ^ 2) * φ !₂[s, 0] 1 -
          ⟪φ !₂[s, 0], vPlus s - vMinus s⟫_ℝ * vPlus s 1) := by rfl

/-! ### Kernel bridge lemma -/

/-- Equivalence between the planar real Biot–Savart kernel
$\frac{1}{2\pi} \frac{(x-y)^\perp}{\|x-y\|^2}$ and the complex form
$\frac{i}{2\pi (\overline{z} - \overline{u})}$. -/
theorem toComplex_biotSavart_kernel (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex ((1 / (2 * Real.pi)) • ((1 / ‖x - y‖ ^ 2) • perp (x - y))) =
      (Complex.I / (2 * Real.pi)) * (star (toComplex x) - star (toComplex y))⁻¹ := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hz : toComplex x - toComplex y ≠ 0 := by
      intro h
      apply hxy
      apply Function.LeftInverse.injective ofComplex_toComplex
      rw [sub_eq_zero.mp h]
    have hnorm : (‖x - y‖ : ℂ) ^ 2 =
        (toComplex x - toComplex y) * (star (toComplex x) - star (toComplex y)) := by
      rw [← norm_toComplex (x - y), toComplex_sub, ← Complex.ofReal_pow, Complex.sq_norm,
        ← Complex.mul_conj, starRingEnd_apply, star_sub]
    have hstar : star (toComplex x) - star (toComplex y) ≠ 0 := by
      rw [← star_sub, star_ne_zero]
      exact hz
    have hnorm_ne : (‖x - y‖ : ℂ) ^ 2 ≠ 0 := by
      rw [hnorm]
      exact mul_ne_zero hz hstar
    have hsmul : toComplex ((1 / (2 * Real.pi)) • ((1 / ‖x - y‖ ^ 2) • perp (x - y))) =
        ((1 / (2 * Real.pi) * (1 / ‖x - y‖ ^ 2) : ℝ) : ℂ) *
          (Complex.I * (toComplex x - toComplex y)) := by
      apply Complex.ext
      · simp only [toComplex_apply_re, toComplex_apply_im, PiLp.smul_apply, PiLp.sub_apply,
          perp_apply_zero, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
        ring
      · simp only [toComplex_apply_re, toComplex_apply_im, PiLp.smul_apply, PiLp.sub_apply,
          perp_apply_one, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
        ring
    rw [hsmul]
    push_cast
    rw [hnorm]
    field_simp [hnorm_ne, hz, hstar, Real.pi_ne_zero]

end Papers.arxiv_2305_15356
