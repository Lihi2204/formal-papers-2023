module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.NonlinearGoursat.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn

/-!
# Hodograph Inversion Map and Global Bi-Lipschitz Injectivity

Constructs the hodograph-to-physical inversion map `(x, y) = Φ(t, χ)` via the exact closed 1-form
in `(t, χ)` coordinates, establishes boundary traces along `BC` (`t = 0`) and `AB` (`χ = 0`),
proves path-independence, boundary-inclusive slice differentiability, interior `C¹` regularity,
and global bi-Lipschitz injectivity on `[0, δ₁]²` via `(t², χ)` coordinates, following Barthwal
and Raja Sekhar (`arXiv:2306.13974v1`). The global `C¹` inverse `Ψ` and Section 5.2
physical-plane verification reside in `PhysicalVerification`.

## Main declarations

* `invPxHat`, `invPyHat`, `invPx`, `invPy`, `invQx`, `invQy`, `invX`, `invY`, `invMap`:
  desingularized 1-form components and inversion potential anchored at `(xB, yB)`.
* `invQx_of_ne_zero`, `invQy_of_ne_zero`, `invQx_zero`, `invQy_zero`, `invMap_zero_zero`,
  `invMap_along_posChar`, `invMap_along_sonicCurve`: pointwise evaluations and boundary traces.
* `inv_oneForm_closed`, `invX_eq_add_integral_fst`, `invY_eq_add_integral_fst`,
  `hasDerivWithinAt_invX_fst`, `hasDerivWithinAt_invX_snd`, `hasDerivWithinAt_invY_fst`,
  `hasDerivWithinAt_invY_snd`, `continuousOn_invMap`, `contDiffOn_invMap`: closedness, Fubini
  exactness, boundary-inclusive slice derivatives, and interior `C¹` regularity.
* `invMap_jacobian_hat`, `invMap_jacobian`, `invMap_sq_hasDerivWithinAt`,
  `exists_delta_invMap_biLipschitz_inj`: Jacobian determinant and `(t², χ)` global bi-Lipschitz
  injectivity on `[0, δ₁]²`.

## Source correspondence

* `main.tex` (`arXiv:2306.13974v1`): Section 5.1 (`\eqref{eq: 5.1}`–
  `\eqref{eq: 5.78}`, lines 965–1032).

## Formalization Notes

None for the exact 1-form inversion and global injectivity formalized here (the upstream `κ₀ ≠ 0`
continuity discrepancy and Tricomi-cusp characteristic geometry are documented in `RelativisticMHD`
and `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. Exact 1-Form `(Px, Qx)`, `(Py, Qy)` and Inversion Potential -/

/-- Desingularized `t`-component `P̂_x = -W̃ cos(r + arccos t) / (2 F(t))`. -/
def invPxHat (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) : ℝ :=
  -W (t, χ) * (t * Real.cos (barR t - χ) - Real.sqrt (1 - t ^ 2) * Real.sin (barR t - χ)) /
    (2 * F t)
/-- Desingularized `t`-component `P̂_y = -W̃ sin(r + arccos t) / (2 F(t))`. -/
def invPyHat (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) : ℝ :=
  -W (t, χ) * (t * Real.sin (barR t - χ) + Real.sqrt (1 - t ^ 2) * Real.cos (barR t - χ)) /
    (2 * F t)
/-- `t`-component `P_x = t * P̂_x` of the `x`-coordinate 1-form. -/
def invPx (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) : ℝ := t * invPxHat F barR W t χ
/-- `t`-component `P_y = t * P̂_y` of the `y`-coordinate 1-form. -/
def invPy (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) : ℝ := t * invPyHat F barR W t χ
/-- `χ`-component `Q_x` of the `x`-coordinate 1-form, extended continuously to `t = 0`. -/
def invQx (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (t χ : ℝ) : ℝ :=
  (Real.cos (barR t - χ) * (W (t, χ) + Z (t, χ)) - Real.sqrt (1 - t ^ 2) * Real.sin (barR t - χ) *
    (if t = 0 then -2 * a₁ χ else (W (t, χ) - Z (t, χ)) / t)) / (4 * Real.sqrt (1 - t ^ 2))
/-- `χ`-component `Q_y` of the `y`-coordinate 1-form, extended continuously to `t = 0`. -/
def invQy (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (t χ : ℝ) : ℝ :=
  (Real.sin (barR t - χ) * (W (t, χ) + Z (t, χ)) + Real.sqrt (1 - t ^ 2) * Real.cos (barR t - χ) *
    (if t = 0 then -2 * a₁ χ else (W (t, χ) - Z (t, χ)) / t)) / (4 * Real.sqrt (1 - t ^ 2))
/-- Physical `x`-coordinate potential anchored at `(0, 0) ↦ xB`. -/
def invX (xB : ℝ) (F barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  xB + (∫ s in (0 : ℝ)..p.1, invPx F barR W s 0) + ∫ η in (0 : ℝ)..p.2, invQx barR W Z a₁ p.1 η
/-- Physical `y`-coordinate potential anchored at `(0, 0) ↦ yB`. -/
def invY (yB : ℝ) (F barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  yB + (∫ s in (0 : ℝ)..p.1, invPy F barR W s 0) + ∫ η in (0 : ℝ)..p.2, invQy barR W Z a₁ p.1 η
/-- Hodograph-to-physical inversion map `Φ(t, χ) = (invX (t, χ), invY (t, χ))`. -/
def invMap (xB yB : ℝ) (F barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (invX xB F barR W Z a₁ p, invY yB F barR W Z a₁ p)

theorem invPxHat_def (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) :
    invPxHat F barR W t χ = -W (t, χ) *
      (t * Real.cos (barR t - χ) - Real.sqrt (1 - t ^ 2) * Real.sin (barR t - χ)) / (2 * F t) :=
  by rfl
theorem invPyHat_def (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) :
    invPyHat F barR W t χ = -W (t, χ) *
      (t * Real.sin (barR t - χ) + Real.sqrt (1 - t ^ 2) * Real.cos (barR t - χ)) / (2 * F t) :=
  by rfl
theorem invPx_def (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) :
    invPx F barR W t χ = t * invPxHat F barR W t χ := by rfl
theorem invPy_def (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) :
    invPy F barR W t χ = t * invPyHat F barR W t χ := by rfl
theorem invQx_def (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (t χ : ℝ) :
    invQx barR W Z a₁ t χ = (Real.cos (barR t - χ) * (W (t, χ) + Z (t, χ)) -
      Real.sqrt (1 - t ^ 2) * Real.sin (barR t - χ) *
        (if t = 0 then -2 * a₁ χ else (W (t, χ) - Z (t, χ)) / t)) /
          (4 * Real.sqrt (1 - t ^ 2)) := by rfl
theorem invQy_def (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (t χ : ℝ) :
    invQy barR W Z a₁ t χ = (Real.sin (barR t - χ) * (W (t, χ) + Z (t, χ)) +
      Real.sqrt (1 - t ^ 2) * Real.cos (barR t - χ) *
        (if t = 0 then -2 * a₁ χ else (W (t, χ) - Z (t, χ)) / t)) /
          (4 * Real.sqrt (1 - t ^ 2)) := by rfl
theorem invX_def (xB : ℝ) (F barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    invX xB F barR W Z a₁ p = xB + (∫ s in (0 : ℝ)..p.1, invPx F barR W s 0) +
      ∫ η in (0 : ℝ)..p.2, invQx barR W Z a₁ p.1 η := by rfl
theorem invY_def (yB : ℝ) (F barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    invY yB F barR W Z a₁ p = yB + (∫ s in (0 : ℝ)..p.1, invPy F barR W s 0) +
      ∫ η in (0 : ℝ)..p.2, invQy barR W Z a₁ p.1 η := by rfl
theorem invMap_def (xB yB : ℝ) (F barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    invMap xB yB F barR W Z a₁ p = (invX xB F barR W Z a₁ p, invY yB F barR W Z a₁ p) := by rfl

private lemma invPxHat_rot (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) :
    invPxHat F (fun s ↦ barR s - Real.pi / 2) W t χ = invPyHat F barR W t χ := by
  rw [invPxHat_def, invPyHat_def, show barR t - Real.pi / 2 - χ = (barR t - χ) - Real.pi / 2 by
    ring, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; ring
private lemma invPx_rot (F barR : ℝ → ℝ) (W : ℝ × ℝ → ℝ) (t χ : ℝ) :
    invPx F (fun s ↦ barR s - Real.pi / 2) W t χ = invPy F barR W t χ := by
  rw [invPx_def, invPy_def, invPxHat_rot]
private lemma invQx_rot (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (t χ : ℝ) :
    invQx (fun s ↦ barR s - Real.pi / 2) W Z a₁ t χ = invQy barR W Z a₁ t χ := by
  rw [invQx_def, invQy_def, show barR t - Real.pi / 2 - χ = (barR t - χ) - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; ring
private lemma invX_rot (yB : ℝ) (F barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    invX yB F (fun s ↦ barR s - Real.pi / 2) W Z a₁ p = invY yB F barR W Z a₁ p := by
  rw [invX_def, invY_def]; simp_rw [invPx_rot, invQx_rot]

/-- Characteristic-angle expansion of `invQx` for `t ≠ 0`. -/
theorem invQx_of_ne_zero (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0)
    (χ : ℝ) :
    invQx barR W Z a₁ t χ =
      (W (t, χ) * (t * Real.cos (barR t - χ) - Real.sqrt (1 - t ^ 2) * Real.sin (barR t - χ)) +
        Z (t, χ) * (t * Real.cos (barR t - χ) + Real.sqrt (1 - t ^ 2) * Real.sin (barR t - χ))) /
          (4 * t * Real.sqrt (1 - t ^ 2)) := by
  rw [invQx_def]; simp only [ht, ↓reduceIte]; field_simp [ht]; ring

/-- Characteristic-angle expansion of `invQy` for `t ≠ 0`. -/
theorem invQy_of_ne_zero (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) {t : ℝ} (ht : t ≠ 0)
    (χ : ℝ) :
    invQy barR W Z a₁ t χ =
      (W (t, χ) * (t * Real.sin (barR t - χ) + Real.sqrt (1 - t ^ 2) * Real.cos (barR t - χ)) +
        Z (t, χ) * (t * Real.sin (barR t - χ) - Real.sqrt (1 - t ^ 2) * Real.cos (barR t - χ))) /
          (4 * t * Real.sqrt (1 - t ^ 2)) := by
  rw [invQy_def]; simp only [ht, ↓reduceIte]; field_simp [ht]; ring

/-- Sonic-line (`t = 0`) evaluation of `invQx`. -/
theorem invQx_zero (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₀ a₁ : ℝ → ℝ) {r₂ χ : ℝ}
    (hr : barR 0 = r₂) (hW : W (0, χ) = a₀ χ) (hZ : Z (0, χ) = a₀ χ) :
    invQx barR W Z a₁ 0 χ = (Real.cos (r₂ - χ) * a₀ χ + Real.sin (r₂ - χ) * a₁ χ) / 2 := by
  rw [invQx_def, hr, hW, hZ]; norm_num; ring

/-- Sonic-line (`t = 0`) evaluation of `invQy`. -/
theorem invQy_zero (barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₀ a₁ : ℝ → ℝ) {r₂ χ : ℝ}
    (hr : barR 0 = r₂) (hW : W (0, χ) = a₀ χ) (hZ : Z (0, χ) = a₀ χ) :
    invQy barR W Z a₁ 0 χ = (Real.sin (r₂ - χ) * a₀ χ - Real.cos (r₂ - χ) * a₁ χ) / 2 := by
  rw [invQy_def, hr, hW, hZ]; norm_num; ring

/-- Origin anchor value `invMap (0, 0) = (xB, yB)`. -/
@[simp] theorem invMap_zero_zero (xB yB : ℝ) (F barR : ℝ → ℝ) (W Z : ℝ × ℝ → ℝ) (a₁ : ℝ → ℝ) :
    invMap xB yB F barR W Z a₁ (0, 0) = (xB, yB) := by simp [invMap_def, invX_def, invY_def]

/-- Boundary trace along `χ = 0` (`AB`): Tricomi-cusp positive characteristic integral. -/
theorem invMap_along_posChar {xB yB δ : ℝ} {F barR b₀ a₁ : ℝ → ℝ} {W Z : ℝ × ℝ → ℝ}
    (hδ : δ ≤ 1) (hb : ∀ s ∈ Icc 0 δ, W (s, 0) = b₀ s) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    invX xB F barR W Z a₁ (t, 0) =
        xB - ∫ s in (0 : ℝ)..t, s * b₀ s * Real.cos (barR s + Real.arccos s) / (2 * F s) ∧
      invY yB F barR W Z a₁ (t, 0) =
        yB - ∫ s in (0 : ℝ)..t, s * b₀ s * Real.sin (barR s + Real.arccos s) / (2 * F s) := by
  have hs_sub : ∀ s ∈ Set.uIcc (0 : ℝ) t, s ∈ Icc 0 δ ∧ s ∈ Icc (-1 : ℝ) 1 := fun s hs ↦ by
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨⟨hs.1, hs.2.trans ht.2⟩, ⟨by linarith [hs.1], hs.2.trans (ht.2.trans hδ)⟩⟩
  refine ⟨?_, ?_⟩
  · rw [invX_def, intervalIntegral.integral_same, add_zero, sub_eq_add_neg,
      ← intervalIntegral.integral_neg]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; obtain ⟨hsδ, hs1⟩ := hs_sub s hs
    rw [invPx_def, invPxHat_def, hb s hsδ, sub_zero, Real.cos_add, Real.cos_arccos hs1.1 hs1.2,
      Real.sin_arccos]; ring
  · rw [invY_def, intervalIntegral.integral_same, add_zero, sub_eq_add_neg,
      ← intervalIntegral.integral_neg]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; obtain ⟨hsδ, hs1⟩ := hs_sub s hs
    rw [invPy_def, invPyHat_def, hb s hsδ, sub_zero, Real.sin_add, Real.cos_arccos hs1.1 hs1.2,
      Real.sin_arccos]; ring

/-- Boundary trace along `t = 0` (`BC`): exact recovery of the sonic curve `y = φ(x)` from
`a₀(χ) = -1 / â₀(r₂ - χ)` and `a₁(χ) = â₁(r₂ - χ) / â₀(r₂ - χ)²`. -/
theorem invMap_along_sonicCurve {xB yB r₂ δ : ℝ} {F barR a₀ a₁ xHat φ φ' θ' : ℝ → ℝ}
    {W Z : ℝ × ℝ → ℝ} (hδ : 0 < δ) (hbarR0 : barR 0 = r₂) (hxB : xHat r₂ = xB) (hyB : φ xB = yB)
    (ha₀_c : ContinuousOn a₀ (Icc 0 δ)) (ha₁_c : ContinuousOn a₁ (Icc 0 δ))
    (hW0 : ∀ η ∈ Icc 0 δ, W (0, η) = a₀ η) (hZ0 : ∀ η ∈ Icc 0 δ, Z (0, η) = a₀ η)
    (hx_d : ∀ η ∈ Icc 0 δ,
      HasDerivWithinAt (fun u ↦ xHat (r₂ - u)) (-(θ' (xHat (r₂ - η)))⁻¹) (Icc 0 δ) η)
    (hφ_d : ∀ η ∈ Icc 0 δ, HasDerivWithinAt (fun u ↦ φ (xHat (r₂ - u)))
      (-(φ' (xHat (r₂ - η)) / θ' (xHat (r₂ - η)))) (Icc 0 δ) η)
    (hθ'_ne : ∀ η ∈ Icc 0 δ, θ' (xHat (r₂ - η)) ≠ 0)
    (hden_ne : ∀ η ∈ Icc 0 δ, Real.cos (r₂ - η) + φ' (xHat (r₂ - η)) * Real.sin (r₂ - η) ≠ 0)
    (ha₀_eq : ∀ η ∈ Icc 0 δ, let x := xHat (r₂ - η); let r := r₂ - η
      a₀ η = -(θ' x / (2 * (φ' x * Real.sin r + Real.cos r)))⁻¹)
    (ha₁_eq : ∀ η ∈ Icc 0 δ, let x := xHat (r₂ - η); let r := r₂ - η
      let â₀ := θ' x / (2 * (φ' x * Real.sin r + Real.cos r))
      a₁ η = (â₀ * (φ' x * Real.cos r - Real.sin r) / (Real.cos r + φ' x * Real.sin r)) / â₀ ^ 2)
    {χ : ℝ} (hχ : χ ∈ Icc 0 δ) :
    invX xB F barR W Z a₁ (0, χ) = xHat (r₂ - χ) ∧
      invY yB F barR W Z a₁ (0, χ) = φ (xHat (r₂ - χ)) := by
  have hQ_eq : ∀ η ∈ Icc 0 δ, invQx barR W Z a₁ 0 η = -(θ' (xHat (r₂ - η)))⁻¹ ∧
      invQy barR W Z a₁ 0 η = -(φ' (xHat (r₂ - η)) / θ' (xHat (r₂ - η))) := fun η hη ↦ by
    set r := r₂ - η with hr_def
    set x := xHat r with hx_def
    have hθ : θ' x ≠ 0 := hθ'_ne η hη
    have hd : Real.cos r + φ' x * Real.sin r ≠ 0 := hden_ne η hη
    have hd' : φ' x * Real.sin r + Real.cos r ≠ 0 := by rwa [add_comm]
    have ha0 : a₀ η = -2 * (φ' x * Real.sin r + Real.cos r) / θ' x := by
      have h : a₀ η = -(θ' x / (2 * (φ' x * Real.sin r + Real.cos r)))⁻¹ := ha₀_eq η hη
      rw [h]; field_simp [hθ, hd']
    have ha1 : a₁ η = 2 * (φ' x * Real.cos r - Real.sin r) / θ' x := by
      have h : a₁ η =
          ((θ' x / (2 * (φ' x * Real.sin r + Real.cos r))) * (φ' x * Real.cos r - Real.sin r) /
            (Real.cos r + φ' x * Real.sin r)) /
            (θ' x / (2 * (φ' x * Real.sin r + Real.cos r))) ^ 2 := ha₁_eq η hη
      rw [h]; field_simp [hθ, hd, hd']; ring
    rw [invQx_zero barR W Z a₀ a₁ hbarR0 (hW0 η hη) (hZ0 η hη),
      invQy_zero barR W Z a₀ a₁ hbarR0 (hW0 η hη) (hZ0 η hη), ha0, ha1, ← hr_def]
    exact ⟨by field_simp [hθ]; linear_combination -(Real.cos_sq_add_sin_sq r),
      by field_simp [hθ]; linear_combination -φ' x * Real.cos_sq_add_sin_sq r⟩
  have hconst : ∀ {f g : ℝ → ℝ}, ContinuousOn g (Icc 0 δ) →
      (∀ η ∈ Icc 0 δ, HasDerivWithinAt f (g η) (Icc 0 δ) η) → f 0 = 0 →
      f χ = ∫ η in (0 : ℝ)..χ, g η := fun {f g} hg hf hf0 ↦ by
    have hsub := (convex_Icc 0 δ).ordConnected.uIcc_subset ⟨le_rfl, hδ.le⟩ hχ
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hχ.1
      (fun η hη ↦ (hf η (hsub (by rwa [Set.uIcc_of_le hχ.1]))).continuousWithinAt.mono
        (Icc_subset_Icc_right hχ.2))
      (fun η hη ↦ (hf η ⟨hη.1.le, hη.2.le.trans hχ.2⟩).hasDerivAt
        (Icc_mem_nhds hη.1 (hη.2.trans_le hχ.2))) ((hg.mono hsub).intervalIntegrable)]
  have hQx_c : ContinuousOn (fun η ↦ invQx barR W Z a₁ 0 η) (Icc 0 δ) :=
    (((Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn.mul ha₀_c).add
      ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn.mul
        ha₁_c)).div_const 2 |>.congr fun η hη ↦
      invQx_zero barR W Z a₀ a₁ hbarR0 (hW0 η hη) (hZ0 η hη)
  have hQy_c : ContinuousOn (fun η ↦ invQy barR W Z a₁ 0 η) (Icc 0 δ) :=
    (((Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn.mul ha₀_c).sub
      ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn.mul
        ha₁_c)).div_const 2 |>.congr fun η hη ↦
      invQy_zero barR W Z a₀ a₁ hbarR0 (hW0 η hη) (hZ0 η hη)
  refine ⟨?_, ?_⟩
  · rw [invX_def, intervalIntegral.integral_same, add_zero]
    linarith [hconst hQx_c (fun η hη ↦ by rw [(hQ_eq η hη).1]; exact (hx_d η hη).sub_const xB)
      (by simp [hxB])]
  · rw [invY_def, intervalIntegral.integral_same, add_zero]
    linarith [hconst hQy_c (fun η hη ↦ by rw [(hQ_eq η hη).2]; exact (hφ_d η hη).sub_const yB)
      (by simp [hxB, hyB])]

/-! ### 2. Closedness, Potential Construction, and `C¹` Regularity -/

private lemma hasDerivAt_sqrt_one_sub_sq {t : ℝ} (ht2 : t ^ 2 < 1) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) (-(t / Real.sqrt (1 - t ^ 2))) t := by
  refine (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).sqrt
    (by linarith)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht2)).ne'
  field_simp [hs_ne]; ring

private lemma integral_hasDerivWithinAt_Icc {a b x : ℝ} {f : ℝ → ℝ} (ha : a ∈ Icc 0 b)
    (hx : x ∈ Icc 0 b) (hf : ContinuousOn f (Icc 0 b)) :
    HasDerivWithinAt (fun t ↦ ∫ s in a..t, f s) (f x) (Icc 0 b) x := by
  have : Fact (x ∈ Icc 0 b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono ((convex_Icc 0 b).ordConnected.uIcc_subset ha hx)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)

private lemma inv_oneForm_closed_alg {t s B F C S W Z Wχ : ℝ}
    (ht : t ≠ 0) (hs : s ≠ 0) (hF_ne : F ≠ 0) (hs2 : s ^ 2 = 1 - t ^ 2)
    (hF : F = (1 - t ^ 2) * (B + (1 - t ^ 2))) :
    let c₁ := (B + 2 - t ^ 2) / (2 * F); let c₂ := (B + 2 * (1 - t ^ 2)) / F
    let Wt := -(2 * t ^ 2 * s / F) * Wχ + (W - Z) / (2 * t) + t * c₁ * (W - Z) - t * c₂ * W
    let Zt := (Z - W) / (2 * t) + t * c₁ * (Z - W) - t * c₂ * Z
    let rt := t ^ 2 * s / F
    ((-S * rt * (W + Z) + C * (Wt + Zt)) * (4 * s) - C * (W + Z) * (4 * (-t / s))) / (4 * s) ^ 2 -
      ((C * rt * (W - Z) + S * (Wt - Zt)) * (4 * t) - S * (W - Z) * 4) / (4 * t) ^ 2 =
    -(t / (2 * F)) * (Wχ * (t * C - s * S) + W * (t * S + s * C)) := by
  intro c₁ c₂ Wt Zt rt; dsimp only [rt, Wt, Zt, c₁, c₂]
  have h1 : 1 - t ^ 2 = s ^ 2 := hs2.symm
  have h2 : B + 2 - t ^ 2 = B + 1 + s ^ 2 := by linarith
  have hF' : F = s ^ 2 * (B + s ^ 2) := by rw [hF, h1]
  have hBs : B + s ^ 2 ≠ 0 := fun h0 ↦ hF_ne (by rw [hF', h0, mul_zero])
  rw [h1, h2, hF']; field_simp [ht, hs, hBs]
  linear_combination 2 * t ^ 2 * S * s * (W - Z) * hs2

private lemma hasDerivAt_invQx_fst {F B barR a₁ : ℝ → ℝ} {W Z : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {dWt dWχ dZt : ℝ} (ht : p.1 ∈ Ioo 0 1) (hF : F p.1 = (1 - p.1 ^ 2) * (B p.1 + (1 - p.1 ^ 2)))
    (hFpos : 0 < F p.1) (hbarR : HasDerivAt barR (p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) p.1)
    (hWt : HasDerivAt (fun s ↦ W (s, p.2)) dWt p.1) (hZt : HasDerivAt (fun s ↦ Z (s, p.2)) dZt p.1)
    (hpdeW : dWt + (2 * p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * dWχ =
      (W p - Z p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (W p - Z p) -
        p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * W p)
    (hpdeZ : dZt = (Z p - W p) / (2 * p.1) +
      p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (Z p - W p) -
        p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * Z p) :
    HasDerivAt (fun s ↦ invQx barR W Z a₁ s p.2) (-(p.1 / (2 * F p.1)) *
      (dWχ * (p.1 * Real.cos (barR p.1 - p.2) - Real.sqrt (1 - p.1 ^ 2) * Real.sin (barR p.1 - p.2))
        + W p * (p.1 * Real.sin (barR p.1 - p.2) +
          Real.sqrt (1 - p.1 ^ 2) * Real.cos (barR p.1 - p.2)))) p.1 := by
  have ht2 : p.1 ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have hs_pos : 0 < Real.sqrt (1 - p.1 ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hC_d := (Real.hasDerivAt_cos (barR p.1 - p.2)).comp p.1 (hbarR.sub_const p.2)
  have hS_d := (Real.hasDerivAt_sin (barR p.1 - p.2)).comp p.1 (hbarR.sub_const p.2)
  have ht1 := (hC_d.mul (hWt.add hZt)).div ((hasDerivAt_sqrt_one_sub_sq ht2).const_mul 4)
    (mul_ne_zero (by norm_num) hs_pos.ne')
  have ht2' := (hS_d.mul (hWt.sub hZt)).div ((hasDerivAt_id p.1).const_mul 4)
    (mul_ne_zero (by norm_num) ht.1.ne')
  have hev : (fun s ↦ invQx barR W Z a₁ s p.2) =ᶠ[𝓝 p.1] fun s ↦
      Real.cos (barR s - p.2) * (W (s, p.2) + Z (s, p.2)) / (4 * Real.sqrt (1 - s ^ 2)) -
        Real.sin (barR s - p.2) * (W (s, p.2) - Z (s, p.2)) / (4 * s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [invQx_def]; simp only [hs.1.ne', ↓reduceIte]
    have hs_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])).ne'
    field_simp [hs.1.ne', hs_ne]
  refine (ht1.sub ht2').congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hWt_eq : dWt = -(2 * p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * dWχ +
      (W p - Z p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (W p - Z p) -
      p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * W p := by linarith
  have halg := inv_oneForm_closed_alg ht.1.ne' hs_pos.ne' hFpos.ne' (Real.sq_sqrt (by linarith)) hF
    (C := Real.cos (barR p.1 - p.2)) (S := Real.sin (barR p.1 - p.2))
    (W := W p) (Z := Z p) (Wχ := dWχ)
  dsimp only at halg; rw [← halg, hWt_eq, hpdeZ]; simp [neg_div, mul_one]

private lemma hasDerivWithinAt_invPx_snd {F barR : ℝ → ℝ} {W : ℝ × ℝ → ℝ} {s : Set ℝ}
    {t χ dWχ : ℝ} (hWχ : HasDerivWithinAt (fun η ↦ W (t, η)) dWχ s χ) :
    HasDerivWithinAt (fun η ↦ invPx F barR W t η) (-(t / (2 * F t)) *
      (dWχ * (t * Real.cos (barR t - χ) - Real.sqrt (1 - t ^ 2) * Real.sin (barR t - χ)) +
        W (t, χ) * (t * Real.sin (barR t - χ) + Real.sqrt (1 - t ^ 2) * Real.cos (barR t - χ))))
      s χ := by
  have hr : HasDerivWithinAt (fun η ↦ barR t - η) (-1) s χ := by
    simpa using (hasDerivWithinAt_const χ s (barR t)).fun_sub (hasDerivWithinAt_id χ s)
  have hC : HasDerivWithinAt (fun η ↦ Real.cos (barR t - η)) (Real.sin (barR t - χ)) s χ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (barR t - χ)).comp_hasDerivWithinAt χ hr
  have hS : HasDerivWithinAt (fun η ↦ Real.sin (barR t - η)) (-Real.cos (barR t - χ)) s χ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (barR t - χ)).comp_hasDerivWithinAt χ hr
  have hfull : HasDerivWithinAt (fun η ↦ invPx F barR W t η)
      (t * (((-dWχ) * (t * Real.cos (barR t - χ) - Real.sqrt (1 - t ^ 2) * Real.sin (barR t - χ)) +
        (-W (t, χ)) * (t * Real.sin (barR t - χ) -
          Real.sqrt (1 - t ^ 2) * (-Real.cos (barR t - χ)))) / (2 * F t))) s χ := by
    simpa only [invPx_def, invPxHat_def] using
      ((((hWχ.fun_neg).fun_mul ((hC.const_mul t).fun_sub
        (hS.const_mul (Real.sqrt (1 - t ^ 2))))).div_const (2 * F t)).const_mul t)
  exact hfull.congr_deriv (by ring)

/-- Exact closedness `∂_t Qx = ∂_χ Px` and `∂_t Qy = ∂_χ Py` on `(0, 1) × ℝ` whenever `(W̃, Z̃)`
satisfies the shifted linear hodograph PDE `(4.15)` at `p`. -/
theorem inv_oneForm_closed {F B barR a₁ : ℝ → ℝ} {W Z : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {dWt dWχ dZt : ℝ}
    (ht : p.1 ∈ Ioo 0 1) (hF : F p.1 = (1 - p.1 ^ 2) * (B p.1 + (1 - p.1 ^ 2)))
    (hFpos : 0 < F p.1) (hbarR : HasDerivAt barR (p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) p.1)
    (hWt : HasDerivAt (fun s ↦ W (s, p.2)) dWt p.1) (hWχ : HasDerivAt (fun η ↦ W (p.1, η)) dWχ p.2)
    (hZt : HasDerivAt (fun s ↦ Z (s, p.2)) dZt p.1)
    (hpdeW : dWt + (2 * p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * dWχ =
      (W p - Z p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (W p - Z p) -
        p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * W p)
    (hpdeZ : dZt = (Z p - W p) / (2 * p.1) +
      p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (Z p - W p) -
        p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * Z p) :
    partialFst (fun q ↦ invQx barR W Z a₁ q.1 q.2) p =
        partialSnd (fun q ↦ invPx F barR W q.1 q.2) p ∧
      partialFst (fun q ↦ invQy barR W Z a₁ q.1 q.2) p =
        partialSnd (fun q ↦ invPy F barR W q.1 q.2) p := by
  have hx : ∀ (r : ℝ → ℝ), HasDerivAt r (p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) p.1 →
      partialFst (fun q ↦ invQx r W Z a₁ q.1 q.2) p =
        partialSnd (fun q ↦ invPx F r W q.1 q.2) p := fun r hr ↦ by
    rw [partialFst_def, partialSnd_def,
      (hasDerivAt_invQx_fst ht hF hFpos hr hWt hZt hpdeW hpdeZ).deriv,
      ((hasDerivWithinAt_invPx_snd (s := univ) hWχ.hasDerivWithinAt).hasDerivAt
        Filter.univ_mem).deriv]
  exact ⟨hx barR hbarR, by
    simpa only [invQx_rot, invPx_rot] using hx (fun s ↦ barR s - Real.pi / 2) (hbarR.sub_const _)⟩

section PotentialAndInverse

variable {xB yB δ : ℝ} {F B barR a₁ : ℝ → ℝ} {W Z : ℝ × ℝ → ℝ}
variable (hδ : δ ∈ Ioo (0 : ℝ) 1) (hF_c : ContinuousOn F (Icc 0 δ))
variable (hF_pos : ∀ t ∈ Icc 0 δ, 0 < F t) (hbarR_c : ContinuousOn barR (Icc 0 δ))
variable (ha₁_c : ContinuousOn a₁ (Icc 0 δ)) (hW_c : ContinuousOn W (Icc 0 δ ×ˢ Icc 0 δ))
variable (hZ_c : ContinuousOn Z (Icc 0 δ ×ˢ Icc 0 δ))
variable (hdiff : ∃ C ≥ 0, ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, |W p - Z p + 2 * a₁ p.2 * p.1| ≤ C * p.1 ^ 2)

include hF_c hF_pos hbarR_c hW_c in
private lemma continuousOn_invPxHat_aux :
    ContinuousOn (fun p : ℝ × ℝ ↦ invPxHat F barR W p.1 p.2) (Icc 0 δ ×ˢ Icc 0 δ) := by
  have hfst : ContinuousOn Prod.fst (Icc 0 δ ×ˢ Icc 0 δ) := continuous_fst.continuousOn
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ barR p.1 - p.2) (Icc 0 δ ×ˢ Icc 0 δ) :=
    (hbarR_c.comp hfst fun _ hp ↦ hp.1).sub continuous_snd.continuousOn
  have hs : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.1 ^ 2)) (Icc 0 δ ×ˢ Icc 0 δ) :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt.continuousOn
  have heq : (fun p : ℝ × ℝ ↦ invPxHat F barR W p.1 p.2) = fun p ↦ -W p *
      (p.1 * Real.cos (barR p.1 - p.2) - Real.sqrt (1 - p.1 ^ 2) * Real.sin (barR p.1 - p.2)) /
        (2 * F p.1) := funext fun _ ↦ invPxHat_def _ _ _ _ _
  rw [heq]
  exact ((hW_c.neg).mul ((hfst.mul (Real.continuous_cos.comp_continuousOn h1)).sub
      (hs.mul (Real.continuous_sin.comp_continuousOn h1)))).div
    (continuousOn_const.mul (hF_c.comp hfst fun _ hp ↦ hp.1)) fun p hp ↦
      mul_ne_zero two_ne_zero (hF_pos p.1 hp.1).ne'

include hδ hbarR_c ha₁_c hW_c hZ_c hdiff in
private lemma continuousOn_invQx_aux :
    ContinuousOn (fun p : ℝ × ℝ ↦ invQx barR W Z a₁ p.1 p.2) (Icc 0 δ ×ˢ Icc 0 δ) := by
  obtain ⟨C, hC, hbd⟩ := hdiff
  have hfst : ContinuousOn Prod.fst (Icc 0 δ ×ˢ Icc 0 δ) := continuous_fst.continuousOn
  have hsnd : ContinuousOn Prod.snd (Icc 0 δ ×ˢ Icc 0 δ) := continuous_snd.continuousOn
  let rem : ℝ × ℝ → ℝ := fun p ↦ if p.1 = 0 then 0 else (W p - Z p + 2 * a₁ p.2 * p.1) / p.1
  have hrem_c : ContinuousOn rem (Icc 0 δ ×ˢ Icc 0 δ) := fun p hp ↦ by
    rcases eq_or_lt_of_le hp.1.1 with hp0 | hppos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      refine ⟨ε / (C + 1), div_pos hε (by linarith), fun q hq hd ↦ ?_⟩
      rw [Real.dist_eq, show rem p = 0 by simp [rem, ← hp0], sub_zero]
      rcases eq_or_lt_of_le hq.1.1 with hq0 | hqpos
      · simpa [rem, ← hq0] using hε
      · have hq1 : q.1 < ε / (C + 1) := by
          have hle : |q.1 - p.1| ≤ dist q p := by
            rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
          have : q.1 = |q.1 - p.1| := by rw [← hp0, sub_zero, abs_of_pos hqpos]
          linarith
        have hle : |rem q| ≤ C * q.1 := by
          rw [show rem q = (W q - Z q + 2 * a₁ q.2 * q.1) / q.1 by simp [rem, hqpos.ne'],
            abs_div, abs_of_pos hqpos]
          exact (div_le_div_of_nonneg_right (hbd q hq) hqpos.le).trans_eq
            (by field_simp [hqpos.ne'])
        calc |rem q| ≤ (C + 1) * q.1 := by nlinarith
          _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hq1 (by linarith)
          _ = ε := by field_simp [show C + 1 ≠ 0 by linarith]
    · have hnum : ContinuousWithinAt (fun q : ℝ × ℝ ↦ (W q - Z q + 2 * a₁ q.2 * q.1) / q.1)
          (Icc 0 δ ×ˢ Icc 0 δ) p :=
        (((hW_c p hp).sub (hZ_c p hp)).add ((continuousWithinAt_const.mul
          ((ha₁_c p.2 hp.2).comp (hsnd p hp) fun _ hq ↦ hq.2)).mul
            (hfst p hp))).div (hfst p hp) hppos.ne'
      refine hnum.congr_of_eventuallyEq ?_ (by simp [rem, hppos.ne'])
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds
        hppos)] with q hq; simp [rem, hq.ne']
  have hD_c : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 = 0 then -2 * a₁ p.2 else (W p - Z p) / p.1)
      (Icc 0 δ ×ˢ Icc 0 δ) := by
    rw [show (fun p : ℝ × ℝ ↦ if p.1 = 0 then -2 * a₁ p.2 else (W p - Z p) / p.1) =
        fun p ↦ -2 * a₁ p.2 + rem p by ext p; by_cases h : p.1 = 0 <;> [simp [rem, h];
          (simp only [rem, h, ↓reduceIte]; field_simp [h]; ring)]]
    exact (continuousOn_const.mul (ha₁_c.comp hsnd fun _ hp ↦ hp.2)).add hrem_c
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ barR p.1 - p.2) (Icc 0 δ ×ˢ Icc 0 δ) :=
    (hbarR_c.comp hfst fun _ hp ↦ hp.1).sub hsnd
  have hs : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.1 ^ 2)) (Icc 0 δ ×ˢ Icc 0 δ) :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt.continuousOn
  have heq : (fun p : ℝ × ℝ ↦ invQx barR W Z a₁ p.1 p.2) = fun p ↦
      (Real.cos (barR p.1 - p.2) * (W p + Z p) - Real.sqrt (1 - p.1 ^ 2) *
        Real.sin (barR p.1 - p.2) * (if p.1 = 0 then -2 * a₁ p.2 else (W p - Z p) / p.1)) /
          (4 * Real.sqrt (1 - p.1 ^ 2)) := funext fun _ ↦ invQx_def _ _ _ _ _ _
  rw [heq]
  exact (((Real.continuous_cos.comp_continuousOn h1).mul (hW_c.add hZ_c)).sub
    ((hs.mul (Real.continuous_sin.comp_continuousOn h1)).mul hD_c)).div
      (continuousOn_const.mul hs) fun p hp ↦ mul_ne_zero (by norm_num)
        (Real.sqrt_pos.mpr (by nlinarith [hp.1.1, hp.1.2, hδ.2])).ne'

include hF_c hF_pos hbarR_c hW_c in
private lemma continuousOn_invPyHat_aux :
    ContinuousOn (fun p : ℝ × ℝ ↦ invPyHat F barR W p.1 p.2) (Icc 0 δ ×ˢ Icc 0 δ) := by
  have heq : (fun p : ℝ × ℝ ↦ invPyHat F barR W p.1 p.2) =
      fun p ↦ invPxHat F (fun s ↦ barR s - Real.pi / 2) W p.1 p.2 :=
    funext fun p ↦ (invPxHat_rot F barR W p.1 p.2).symm
  have hr : ContinuousOn (fun s ↦ barR s - Real.pi / 2) (Icc 0 δ) :=
    hbarR_c.sub continuousOn_const
  rw [heq]; exact continuousOn_invPxHat_aux hF_c hF_pos hr hW_c

include hδ hbarR_c ha₁_c hW_c hZ_c hdiff in
private lemma continuousOn_invQy_aux :
    ContinuousOn (fun p : ℝ × ℝ ↦ invQy barR W Z a₁ p.1 p.2) (Icc 0 δ ×ˢ Icc 0 δ) := by
  have heq : (fun p : ℝ × ℝ ↦ invQy barR W Z a₁ p.1 p.2) =
      fun p ↦ invQx (fun s ↦ barR s - Real.pi / 2) W Z a₁ p.1 p.2 :=
    funext fun p ↦ (invQx_rot barR W Z a₁ p.1 p.2).symm
  have hr : ContinuousOn (fun s ↦ barR s - Real.pi / 2) (Icc 0 δ) :=
    hbarR_c.sub continuousOn_const
  rw [heq]; exact continuousOn_invQx_aux hδ hr ha₁_c hW_c hZ_c hdiff

private def invClosedH (F barR : ℝ → ℝ) (W Wχ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(q.1 / (2 * F q.1)) *
    (Wχ q * (q.1 * Real.cos (barR q.1 - q.2) - Real.sqrt (1 - q.1 ^ 2) * Real.sin (barR q.1 - q.2))
      + W q * (q.1 * Real.sin (barR q.1 - q.2) +
        Real.sqrt (1 - q.1 ^ 2) * Real.cos (barR q.1 - q.2)))

include hF_c hF_pos hbarR_c hW_c in
private lemma continuousOn_invClosedH {Wχ : ℝ × ℝ → ℝ}
    (hWχ_c : ContinuousOn Wχ (Icc 0 δ ×ˢ Icc 0 δ)) :
    ContinuousOn (invClosedH F barR W Wχ) (Icc 0 δ ×ˢ Icc 0 δ) := by
  have hfst : ContinuousOn Prod.fst (Icc 0 δ ×ˢ Icc 0 δ) := continuous_fst.continuousOn
  have hsnd : ContinuousOn Prod.snd (Icc 0 δ ×ˢ Icc 0 δ) := continuous_snd.continuousOn
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ barR q.1 - q.2) (Icc 0 δ ×ˢ Icc 0 δ) :=
    (hbarR_c.comp hfst fun _ hq ↦ hq.1).sub hsnd
  have hs : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sqrt (1 - q.1 ^ 2)) (Icc 0 δ ×ˢ Icc 0 δ) :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt.continuousOn
  exact ((hfst.div (continuousOn_const.mul (hF_c.comp hfst fun _ hq ↦ hq.1)) fun q hq ↦
      mul_ne_zero two_ne_zero (hF_pos q.1 hq.1).ne').neg).mul
    ((hWχ_c.mul ((hfst.mul (Real.continuous_cos.comp_continuousOn h1)).sub
      (hs.mul (Real.continuous_sin.comp_continuousOn h1)))).add
    (hW_c.mul ((hfst.mul (Real.continuous_sin.comp_continuousOn h1)).add
      (hs.mul (Real.continuous_cos.comp_continuousOn h1)))))

private lemma integral_eq_sub_of_hasDerivAt_Ioo {δ : ℝ} (hδ : 0 < δ) {H Q : ℝ × ℝ → ℝ}
    (hH_c : ContinuousOn H (Icc 0 δ ×ˢ Icc 0 δ))
    (hQ_c : ContinuousOn Q (Icc 0 δ ×ˢ Icc 0 δ))
    (hQ_d : ∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ, HasDerivAt (fun s ↦ Q (s, p.2)) (H p) p.1)
    {t : ℝ} (ht : t ∈ Icc 0 δ) :
    ∀ η ∈ Icc 0 δ, ∫ s in (0 : ℝ)..t, H (s, η) = Q (t, η) - Q (0, η) := by
  have h0δ : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hQ_open : ∀ η ∈ Ioo 0 δ, ∫ s in (0 : ℝ)..t, H (s, η) = Q (t, η) - Q (0, η) := by
    intro η hη; rcases eq_or_lt_of_le ht.1 with ht0 | htpos
    · simp [← ht0]
    · have hsl : ContinuousOn (fun s : ℝ ↦ (s, η)) (Icc 0 δ) :=
        continuousOn_id.prodMk continuousOn_const
      have hH_s : ContinuousOn (fun s ↦ H (s, η)) (Icc 0 δ) :=
        hH_c.comp hsl fun _ hs ↦ ⟨hs, Ioo_subset_Icc_self hη⟩
      have hQ_s : ContinuousOn (fun s ↦ Q (s, η)) (Icc 0 δ) :=
        hQ_c.comp hsl fun _ hs ↦ ⟨hs, Ioo_subset_Icc_self hη⟩
      have h_eps : ∀ ε ∈ Ioo 0 t, ∫ s in ε..t, H (s, η) = Q (t, η) - Q (ε, η) := fun ε hε ↦ by
        have hu_sub : Set.uIcc ε t ⊆ Icc 0 δ := by
          rw [Set.uIcc_of_le hε.2.le]; exact Icc_subset_Icc hε.1.le ht.2
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
          (hQ_s.mono (Icc_subset_Icc hε.1.le ht.2))
          (fun s hs ↦ hQ_d (s, η) ⟨⟨hε.1.trans hs.1, hs.2.trans_le ht.2⟩, hη⟩)
          ((hH_s.mono hu_sub).intervalIntegrable)
      have : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo htpos.ne]; exact left_mem_Icc.mpr htpos.le)
      have hint_c : ContinuousWithinAt (fun ε ↦ ∫ s in ε..t, H (s, η)) (Icc 0 δ) 0 :=
        (((continuousOn_const (c := ∫ s in (0 : ℝ)..t, H (s, η))).sub fun ε hε ↦
          (integral_hasDerivWithinAt_Icc h0δ hε hH_s).continuousWithinAt) 0 h0δ).congr
          (fun ε hε ↦ by
            have := intervalIntegral.integral_add_adjacent_intervals
              ((hH_s.mono ((convex_Icc 0 δ).ordConnected.uIcc_subset h0δ hε)).intervalIntegrable
                (μ := volume))
              ((hH_s.mono ((convex_Icc 0 δ).ordConnected.uIcc_subset hε ht)).intervalIntegrable
                (μ := volume))
            dsimp only [Pi.sub_apply]; linarith) (by simp)
      exact tendsto_nhds_unique
        (hint_c.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
        (((continuousWithinAt_const.sub (hQ_s 0 h0δ)).mono
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).congr'
            (eventually_nhdsWithin_of_forall fun ε hε ↦ (h_eps ε hε).symm))
  have hvs : ∀ x : ℝ, ContinuousOn (fun η : ℝ ↦ (x, η)) (Icc 0 δ) := fun _ ↦
    continuousOn_const.prodMk continuousOn_id
  have hL_c : ContinuousOn (fun η ↦ ∫ s in (0 : ℝ)..t, H (s, η)) (Icc 0 δ) :=
    (TauCeti.PDE.continuousOn_horizontalIntegral_rect_banach h0δ hH_c).comp
      (hvs t) fun _ hη ↦ ⟨ht, hη⟩
  have hR_c : ContinuousOn (fun η ↦ Q (t, η) - Q (0, η)) (Icc 0 δ) :=
    (hQ_c.comp (hvs t) fun _ hη ↦ ⟨ht, hη⟩).sub (hQ_c.comp (hvs 0) fun _ hη ↦ ⟨h0δ, hη⟩)
  intro η hη
  have : (𝓝[Ioo 0 δ] η).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hδ.ne])
  exact tendsto_nhds_unique ((hL_c η hη).mono_left (nhdsWithin_mono η Ioo_subset_Icc_self))
    (((hR_c η hη).mono_left (nhdsWithin_mono η Ioo_subset_Icc_self)).congr'
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hQ_open u hu).symm))

include hδ hF_c hF_pos hbarR_c ha₁_c hW_c hZ_c hdiff in
/-- Path-independence identity for `invX` on `[0, δ] × [0, δ]` via Fubini and `ε → 0⁺`. -/
theorem invX_eq_add_integral_fst (hF_eq : ∀ t ∈ Ioo 0 δ, F t = (1 - t ^ 2) * (B t + (1 - t ^ 2)))
    (hbarR_d : ∀ t ∈ Ioo 0 δ, HasDerivAt barR (t ^ 2 * Real.sqrt (1 - t ^ 2) / F t) t)
    {Wχ : ℝ × ℝ → ℝ} (hWχ_c : ContinuousOn Wχ (Icc 0 δ ×ˢ Icc 0 δ))
    (hWχ : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, HasDerivWithinAt (fun η ↦ W (p.1, η)) (Wχ p) (Icc 0 δ) p.2)
    (hPDE : ∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ, ∃ dWt dZt,
      HasDerivAt (fun s ↦ W (s, p.2)) dWt p.1 ∧ HasDerivAt (fun s ↦ Z (s, p.2)) dZt p.1 ∧
      dWt + (2 * p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * Wχ p =
        (W p - Z p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (W p - Z p) -
          p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * W p ∧
      dZt = (Z p - W p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (Z p - W p) -
        p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * Z p)
    {p : ℝ × ℝ} (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ) :
    invX xB F barR W Z a₁ p =
      invX xB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPx F barR W s p.2 := by
  have hfst : ContinuousOn Prod.fst (Icc 0 δ ×ˢ Icc 0 δ) := continuous_fst.continuousOn
  have h_hslice : ∀ y : ℝ, ContinuousOn (fun s : ℝ ↦ (s, y)) (Icc 0 δ) := fun _ ↦
    continuousOn_id.prodMk continuousOn_const
  have h_vslice : ∀ x : ℝ, ContinuousOn (fun η : ℝ ↦ (x, η)) (Icc 0 δ) := fun _ ↦
    continuousOn_const.prodMk continuousOn_id
  have hH_c := continuousOn_invClosedH hF_c hF_pos hbarR_c hW_c hWχ_c
  have hQx_c := continuousOn_invQx_aux hδ hbarR_c ha₁_c hW_c hZ_c hdiff
  have hPx_c : ContinuousOn (fun q : ℝ × ℝ ↦ invPx F barR W q.1 q.2) (Icc 0 δ ×ˢ Icc 0 δ) := by
    have heq : (fun q : ℝ × ℝ ↦ invPx F barR W q.1 q.2) =
        fun q ↦ q.1 * invPxHat F barR W q.1 q.2 := funext fun _ ↦ invPx_def _ _ _ _ _
    rw [heq]; exact hfst.mul (continuousOn_invPxHat_aux hF_c hF_pos hbarR_c hW_c)
  have h0δ : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.1.le⟩
  have hPx_int : ∀ s ∈ Icc 0 δ,
      ∫ η in (0 : ℝ)..p.2, invClosedH F barR W Wχ (s, η) =
        invPx F barR W s p.2 - invPx F barR W s 0 := fun s hs ↦ by
    have hPx_v : ContinuousOn (fun η ↦ invPx F barR W s η) (Icc 0 δ) :=
      hPx_c.comp (h_vslice s) fun _ hη ↦ ⟨hs, hη⟩
    have hH_v : ContinuousOn (fun η ↦ invClosedH F barR W Wχ (s, η)) (Icc 0 δ) :=
      hH_c.comp (h_vslice s) fun _ hη ↦ ⟨hs, hη⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.2.1
      (hPx_v.mono (Icc_subset_Icc_right hp.2.2))
      (fun η hη ↦ (hasDerivWithinAt_invPx_snd (hWχ (s, η) ⟨hs, hη.1.le,
        hη.2.le.trans hp.2.2⟩)).hasDerivAt (Icc_mem_nhds hη.1 (hη.2.trans_le hp.2.2)))
      ((hH_v.mono ((convex_Icc 0 δ).ordConnected.uIcc_subset h0δ hp.2)).intervalIntegrable)
  have hQx_int : ∀ η ∈ Icc 0 δ, ∫ s in (0 : ℝ)..p.1, invClosedH F barR W Wχ (s, η) =
      invQx barR W Z a₁ p.1 η - invQx barR W Z a₁ 0 η :=
    integral_eq_sub_of_hasDerivAt_Ioo hδ.1 hH_c hQx_c (fun q hq ↦ by
      obtain ⟨dWt, dZt, hWt, hZt, hpW, hpZ⟩ := hPDE q hq
      exact hasDerivAt_invQx_fst ⟨hq.1.1, hq.1.2.trans hδ.2⟩ (hF_eq q.1 hq.1)
        (hF_pos q.1 (Ioo_subset_Icc_self hq.1)) (hbarR_d q.1 hq.1) hWt hZt hpW hpZ) hp.1
  have hswap := TauCeti.PDE.intervalIntegral_swap_of_continuousOn_banach h0δ hp.1 h0δ hp.2 hH_c
  have hLHS : (∫ s in (0 : ℝ)..p.1, ∫ η in (0 : ℝ)..p.2, invClosedH F barR W Wχ (s, η)) =
      (∫ s in (0 : ℝ)..p.1, invPx F barR W s p.2) - ∫ s in (0 : ℝ)..p.1, invPx F barR W s 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      hPx_int s ((convex_Icc 0 δ).ordConnected.uIcc_subset h0δ hp.1 hs)]
    exact intervalIntegral.integral_sub
      (((hPx_c.comp (h_hslice p.2) fun _ hs ↦ ⟨hs, hp.2⟩).mono
        ((convex_Icc 0 δ).ordConnected.uIcc_subset h0δ hp.1)).intervalIntegrable)
      (((hPx_c.comp (h_hslice 0) fun _ hs ↦ ⟨hs, h0δ⟩).mono
        ((convex_Icc 0 δ).ordConnected.uIcc_subset h0δ hp.1)).intervalIntegrable)
  have hRHS : (∫ η in (0 : ℝ)..p.2, ∫ s in (0 : ℝ)..p.1, invClosedH F barR W Wχ (s, η)) =
      (∫ η in (0 : ℝ)..p.2, invQx barR W Z a₁ p.1 η) -
        ∫ η in (0 : ℝ)..p.2, invQx barR W Z a₁ 0 η := by
    rw [intervalIntegral.integral_congr fun η hη ↦
      hQx_int η ((convex_Icc 0 δ).ordConnected.uIcc_subset h0δ hp.2 hη)]
    exact intervalIntegral.integral_sub
      (((hQx_c.comp (h_vslice p.1) fun _ hη ↦ ⟨hp.1, hη⟩).mono
        ((convex_Icc 0 δ).ordConnected.uIcc_subset h0δ hp.2)).intervalIntegrable)
      (((hQx_c.comp (h_vslice 0) fun _ hη ↦ ⟨h0δ, hη⟩).mono
        ((convex_Icc 0 δ).ordConnected.uIcc_subset h0δ hp.2)).intervalIntegrable)
  rw [invX_def, invX_def, intervalIntegral.integral_same, add_zero]; linarith

include hδ hF_c hF_pos hbarR_c ha₁_c hW_c hZ_c hdiff in
/-- Path-independence identity for `invY` on `[0, δ] × [0, δ]`. -/
theorem invY_eq_add_integral_fst (hF_eq : ∀ t ∈ Ioo 0 δ, F t = (1 - t ^ 2) * (B t + (1 - t ^ 2)))
    (hbarR_d : ∀ t ∈ Ioo 0 δ, HasDerivAt barR (t ^ 2 * Real.sqrt (1 - t ^ 2) / F t) t)
    {Wχ : ℝ × ℝ → ℝ} (hWχ_c : ContinuousOn Wχ (Icc 0 δ ×ˢ Icc 0 δ))
    (hWχ : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, HasDerivWithinAt (fun η ↦ W (p.1, η)) (Wχ p) (Icc 0 δ) p.2)
    (hPDE : ∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ, ∃ dWt dZt,
      HasDerivAt (fun s ↦ W (s, p.2)) dWt p.1 ∧ HasDerivAt (fun s ↦ Z (s, p.2)) dZt p.1 ∧
      dWt + (2 * p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * Wχ p =
        (W p - Z p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (W p - Z p) -
          p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * W p ∧
      dZt = (Z p - W p) / (2 * p.1) + p.1 * ((B p.1 + 2 - p.1 ^ 2) / (2 * F p.1)) * (Z p - W p) -
        p.1 * ((B p.1 + 2 * (1 - p.1 ^ 2)) / F p.1) * Z p)
    {p : ℝ × ℝ} (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ) :
    invY yB F barR W Z a₁ p =
      invY yB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPy F barR W s p.2 := by
  rw [← invX_rot, ← invX_rot]; simp_rw [← invPx_rot]
  exact invX_eq_add_integral_fst (xB := yB) hδ hF_c hF_pos (hbarR_c.sub continuousOn_const) ha₁_c
    hW_c hZ_c hdiff hF_eq (fun t ht ↦ (hbarR_d t ht).sub_const _) hWχ_c hWχ hPDE hp

include hδ hbarR_c ha₁_c hW_c hZ_c hdiff in
/-- Boundary-inclusive `χ`-derivative of `invX` on `[0, δ] × [0, δ]`. -/
theorem hasDerivWithinAt_invX_snd {p : ℝ × ℝ} (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ) :
    HasDerivWithinAt (fun η ↦ invX xB F barR W Z a₁ (p.1, η))
      (invQx barR W Z a₁ p.1 p.2) (Icc 0 δ) p.2 := by
  have hslice : ContinuousOn (fun η : ℝ ↦ (p.1, η)) (Icc 0 δ) :=
    continuousOn_const.prodMk continuousOn_id
  have hd := (hasDerivWithinAt_const p.2 (Icc 0 δ)
    (xB + ∫ s in (0 : ℝ)..p.1, invPx F barR W s 0)).add
    (integral_hasDerivWithinAt_Icc ⟨le_rfl, hδ.1.le⟩ hp.2
      ((continuousOn_invQx_aux hδ hbarR_c ha₁_c hW_c hZ_c hdiff).comp hslice
        fun _ hη ↦ ⟨hp.1, hη⟩))
  rw [zero_add] at hd
  exact hd.congr (fun _ _ ↦ (invX_def _ _ _ _ _ _ _).symm) (invX_def _ _ _ _ _ _ _).symm

include hδ hbarR_c ha₁_c hW_c hZ_c hdiff in
/-- Boundary-inclusive `χ`-derivative of `invY` on `[0, δ] × [0, δ]`. -/
theorem hasDerivWithinAt_invY_snd {p : ℝ × ℝ} (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ) :
    HasDerivWithinAt (fun η ↦ invY yB F barR W Z a₁ (p.1, η))
      (invQy barR W Z a₁ p.1 p.2) (Icc 0 δ) p.2 := by
  have hr : ContinuousOn (fun s ↦ barR s - Real.pi / 2) (Icc 0 δ) :=
    hbarR_c.sub continuousOn_const
  have h := hasDerivWithinAt_invX_snd (xB := yB) (F := F) hδ hr ha₁_c hW_c hZ_c hdiff hp
  rw [invQx_rot] at h
  exact h.congr (fun _ _ ↦ (invX_rot _ _ _ _ _ _ _).symm) (invX_rot _ _ _ _ _ _ _).symm

include hδ hF_c hF_pos hbarR_c hW_c in
/-- Boundary-inclusive `t`-derivative of `invX` on `[0, δ] × [0, δ]`, given path-independence. -/
theorem hasDerivWithinAt_invX_fst {p : ℝ × ℝ}
    (hpath : ∀ t ∈ Icc 0 δ, invX xB F barR W Z a₁ (t, p.2) =
      invX xB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..t, invPx F barR W s p.2)
    (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ) :
    HasDerivWithinAt (fun t ↦ invX xB F barR W Z a₁ (t, p.2))
      (invPx F barR W p.1 p.2) (Icc 0 δ) p.1 := by
  have hPx_c : ContinuousOn (fun t ↦ invPx F barR W t p.2) (Icc 0 δ) := by
    have heq : (fun t ↦ invPx F barR W t p.2) = fun t ↦ t * invPxHat F barR W t p.2 :=
      funext fun _ ↦ invPx_def _ _ _ _ _
    have hslice : ContinuousOn (fun t : ℝ ↦ (t, p.2)) (Icc 0 δ) :=
      continuousOn_id.prodMk continuousOn_const
    rw [heq]; exact continuousOn_id.mul ((continuousOn_invPxHat_aux hF_c hF_pos hbarR_c hW_c).comp
      hslice fun _ ht ↦ ⟨ht, hp.2⟩)
  have hd := (hasDerivWithinAt_const p.1 (Icc 0 δ) (invX xB F barR W Z a₁ (0, p.2))).add
    (integral_hasDerivWithinAt_Icc ⟨le_rfl, hδ.1.le⟩ hp.1 hPx_c)
  rw [zero_add] at hd; exact hd.congr hpath (hpath p.1 hp.1)

include hδ hF_c hF_pos hbarR_c hW_c in
/-- Boundary-inclusive `t`-derivative of `invY` on `[0, δ] × [0, δ]`, given path-independence. -/
theorem hasDerivWithinAt_invY_fst {p : ℝ × ℝ}
    (hpath : ∀ t ∈ Icc 0 δ, invY yB F barR W Z a₁ (t, p.2) =
      invY yB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..t, invPy F barR W s p.2)
    (hp : p ∈ Icc 0 δ ×ˢ Icc 0 δ) :
    HasDerivWithinAt (fun t ↦ invY yB F barR W Z a₁ (t, p.2))
      (invPy F barR W p.1 p.2) (Icc 0 δ) p.1 := by
  have hp' : ∀ t ∈ Icc 0 δ, invX yB F (fun s ↦ barR s - Real.pi / 2) W Z a₁ (t, p.2) =
      invX yB F (fun s ↦ barR s - Real.pi / 2) W Z a₁ (0, p.2) +
        ∫ s in (0 : ℝ)..t, invPx F (fun s ↦ barR s - Real.pi / 2) W s p.2 := fun t ht ↦ by
    rw [invX_rot, invX_rot]; simp_rw [invPx_rot]; exact hpath t ht
  have hr : ContinuousOn (fun s ↦ barR s - Real.pi / 2) (Icc 0 δ) :=
    hbarR_c.sub continuousOn_const
  have h := hasDerivWithinAt_invX_fst (xB := yB) hδ hF_c hF_pos hr hW_c hp' hp
  rw [invPx_rot] at h
  exact h.congr (fun _ _ ↦ (invX_rot _ _ _ _ _ _ _).symm) (invX_rot _ _ _ _ _ _ _).symm

include hδ hF_c hF_pos hbarR_c ha₁_c hW_c hZ_c hdiff in
/-- Joint continuity of `invMap` on the closed square `[0, δ] × [0, δ]`. -/
theorem continuousOn_invMap :
    ContinuousOn (invMap xB yB F barR W Z a₁) (Icc 0 δ ×ˢ Icc 0 δ) := by
  have hfst : ContinuousOn Prod.fst (Icc 0 δ ×ˢ Icc 0 δ) := continuous_fst.continuousOn
  have hX : ∀ (x₀ : ℝ) (r : ℝ → ℝ), ContinuousOn r (Icc 0 δ) →
      ContinuousOn (invX x₀ F r W Z a₁) (Icc 0 δ ×ˢ Icc 0 δ) := fun x₀ r hr ↦ by
    have hP0 : ContinuousOn (fun t ↦ invPx F r W t 0) (Icc 0 δ) := by
      have heq : (fun t ↦ invPx F r W t 0) = fun t ↦ t * invPxHat F r W t 0 :=
        funext fun _ ↦ invPx_def _ _ _ _ _
      have hslice : ContinuousOn (fun t : ℝ ↦ (t, (0 : ℝ))) (Icc 0 δ) :=
        continuousOn_id.prodMk continuousOn_const
      rw [heq]; exact continuousOn_id.mul ((continuousOn_invPxHat_aux hF_c hF_pos hr hW_c).comp
        hslice fun _ ht ↦ ⟨ht, ⟨le_rfl, hδ.1.le⟩⟩)
    have hint1 : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, invPx F r W s 0) (Icc 0 δ) :=
      fun t ht ↦ (integral_hasDerivWithinAt_Icc ⟨le_rfl, hδ.1.le⟩ ht hP0).continuousWithinAt
    have hcont := ((continuousOn_const (c := x₀)).add (hint1.comp hfst fun _ hp ↦ hp.1)).add
      (TauCeti.PDE.continuousOn_verticalIntegral_rect_banach
        (⟨le_rfl, hδ.1.le⟩ : (0 : ℝ) ∈ Icc 0 δ)
        (continuousOn_invQx_aux hδ hr ha₁_c hW_c hZ_c hdiff))
    exact hcont.congr fun p _ ↦ invX_def _ _ _ _ _ _ p
  have hY : ContinuousOn (invY yB F barR W Z a₁) (Icc 0 δ ×ˢ Icc 0 δ) :=
    (hX yB (fun s ↦ barR s - Real.pi / 2) (hbarR_c.sub continuousOn_const)).congr
      fun p _ ↦ (invX_rot _ _ _ _ _ _ p).symm
  exact ((hX xB barR hbarR_c).prodMk hY).congr fun p _ ↦ invMap_def _ _ _ _ _ _ _ p

include hδ hF_c hF_pos hbarR_c ha₁_c hW_c hZ_c hdiff in
/-- Interior `C¹` regularity and exact partial derivatives of `invMap` on `(0, δ) × (0, δ)`. -/
theorem contDiffOn_invMap
    (hpathX : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invX xB F barR W Z a₁ p =
      invX xB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPx F barR W s p.2)
    (hpathY : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invY yB F barR W Z a₁ p =
      invY yB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPy F barR W s p.2) :
    ContDiffOn ℝ 1 (invMap xB yB F barR W Z a₁) (Ioo 0 δ ×ˢ Ioo 0 δ) ∧
      ∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ,
        partialFst (invX xB F barR W Z a₁) p = invPx F barR W p.1 p.2 ∧
        partialSnd (invX xB F barR W Z a₁) p = invQx barR W Z a₁ p.1 p.2 ∧
        partialFst (invY yB F barR W Z a₁) p = invPy F barR W p.1 p.2 ∧
        partialSnd (invY yB F barR W Z a₁) p = invQy barR W Z a₁ p.1 p.2 := by
  have hsub : Ioo 0 δ ×ˢ Ioo 0 δ ⊆ Icc 0 δ ×ˢ Icc 0 δ :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hAux : ∀ (x₀ : ℝ) (r : ℝ → ℝ), ContinuousOn r (Icc 0 δ) →
      (∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invX x₀ F r W Z a₁ p =
        invX x₀ F r W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPx F r W s p.2) →
      ContDiffOn ℝ 1 (invX x₀ F r W Z a₁) (Ioo 0 δ ×ˢ Ioo 0 δ) ∧
        ∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ, partialFst (invX x₀ F r W Z a₁) p = invPx F r W p.1 p.2 ∧
          partialSnd (invX x₀ F r W Z a₁) p = invQx r W Z a₁ p.1 p.2 := fun x₀ r hr hpX ↦ by
    have hP_c : ContinuousOn (fun p : ℝ × ℝ ↦ invPx F r W p.1 p.2) (Icc 0 δ ×ˢ Icc 0 δ) := by
      rw [show (fun p : ℝ × ℝ ↦ invPx F r W p.1 p.2) = fun p ↦ p.1 * invPxHat F r W p.1 p.2 from
        funext fun _ ↦ invPx_def _ _ _ _ _]
      exact continuous_fst.continuousOn.mul (continuousOn_invPxHat_aux hF_c hF_pos hr hW_c)
    have h1 : ∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ, HasDerivAt (fun t ↦ invX x₀ F r W Z a₁ (t, p.2))
        (invPx F r W p.1 p.2) p.1 := fun p hp ↦
      (hasDerivWithinAt_invX_fst hδ hF_c hF_pos hr hW_c
        (fun t ht ↦ hpX (t, p.2) ⟨ht, Ioo_subset_Icc_self hp.2⟩) (hsub hp)).hasDerivAt
        (Icc_mem_nhds hp.1.1 hp.1.2)
    have h2 : ∀ p ∈ Ioo 0 δ ×ˢ Ioo 0 δ, HasDerivAt (fun η ↦ invX x₀ F r W Z a₁ (p.1, η))
        (invQx r W Z a₁ p.1 p.2) p.2 := fun p hp ↦
      (hasDerivWithinAt_invX_snd hδ hr ha₁_c hW_c hZ_c hdiff (hsub hp)).hasDerivAt
        (Icc_mem_nhds hp.2.1 hp.2.2)
    have hcd : ContDiffOn ℝ 1 (invX x₀ F r W Z a₁) (Ioo 0 δ ×ˢ Ioo 0 δ) := by
      simpa using TauCeti.PDE.contDiffOn_succ_of_hasDerivAt_slices_banach (k := 0)
        (isOpen_Ioo.prod isOpen_Ioo) (contDiffOn_zero.mpr (hP_c.mono hsub))
        (contDiffOn_zero.mpr ((continuousOn_invQx_aux hδ hr ha₁_c hW_c hZ_c hdiff).mono hsub))
        h1 h2
    exact ⟨hcd, fun p hp ↦ ⟨(h1 p hp).deriv, (h2 p hp).deriv⟩⟩
  obtain ⟨hcdX, hpX⟩ := hAux xB barR hbarR_c hpathX
  obtain ⟨hcdY', hpY'⟩ := hAux yB (fun s ↦ barR s - Real.pi / 2) (hbarR_c.sub continuousOn_const)
    fun p hp ↦ by rw [invX_rot, invX_rot]; simp_rw [invPx_rot]; exact hpathY p hp
  have hYeq : invY yB F barR W Z a₁ = invX yB F (fun s ↦ barR s - Real.pi / 2) W Z a₁ :=
    funext fun p ↦ (invX_rot _ _ _ _ _ _ p).symm
  refine ⟨(hcdX.prodMk (hYeq ▸ hcdY')).congr fun p _ ↦ invMap_def _ _ _ _ _ _ _ p, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hpX p hp; obtain ⟨h3, h4⟩ := hpY' p hp
  rw [invPx_rot] at h3; rw [invQx_rot] at h4; exact ⟨h1, h2, hYeq ▸ h3, hYeq ▸ h4⟩

/-! ### 3. Jacobian, `(t², χ)` Global Bi-Lipschitz Injectivity, and `C¹` Inverse -/

/-- Desingularized Jacobian determinant `P̂_x Q_y - Q_x P̂_y = W̃ Z̃ / (4 F)` on `[0, 1) × ℝ`. -/
theorem invMap_jacobian_hat {t χ : ℝ} (ht2 : t ^ 2 < 1) (hF : F t ≠ 0)
    (h0 : t = 0 → W (0, χ) = Z (0, χ)) :
    invPxHat F barR W t χ * invQy barR W Z a₁ t χ -
      invQx barR W Z a₁ t χ * invPyHat F barR W t χ = W (t, χ) * Z (t, χ) / (4 * F t) := by
  by_cases ht0 : t = 0
  · subst ht0; rw [invPxHat_def, invPyHat_def, invQx_def, invQy_def, h0 rfl]
    norm_num; field_simp [hF]
    linear_combination 2 * Z (0, χ) ^ 2 * Real.sin_sq_add_cos_sq (barR 0 - χ)
  · have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht2)).ne'
    rw [invPxHat_def, invPyHat_def, invQx_of_ne_zero _ _ _ _ ht0, invQy_of_ne_zero _ _ _ _ ht0]
    field_simp [ht0, hs_ne, hF]
    linear_combination 2 * t * Real.sqrt (1 - t ^ 2) * W (t, χ) * Z (t, χ) *
      Real.sin_sq_add_cos_sq (barR t - χ)

/-- Jacobian determinant `P_x Q_y - Q_x P_y = t W̃ Z̃ / (4 F)` of `invMap` on `[0, 1) × ℝ`. -/
theorem invMap_jacobian {t χ : ℝ} (ht2 : t ^ 2 < 1) (hF : F t ≠ 0) :
    invPx F barR W t χ * invQy barR W Z a₁ t χ -
      invQx barR W Z a₁ t χ * invPy F barR W t χ = t * W (t, χ) * Z (t, χ) / (4 * F t) := by
  by_cases ht0 : t = 0
  · simp [ht0, invPx_def, invPy_def]
  · rw [invPx_def, invPy_def]
    linear_combination t * invMap_jacobian_hat (F := F) (barR := barR) (a₁ := a₁) (W := W) (Z := Z)
      ht2 hF (fun h0 ↦ absurd h0 ht0)

private lemma integral_mul_sqrt_comp {h : ℝ → ℝ} (hδ0 : 0 < δ) (hh : ContinuousOn h (Icc 0 δ))
    {s : ℝ} (hs : s ∈ Icc 0 (δ ^ 2)) :
    (∫ τ in (0 : ℝ)..Real.sqrt s, τ * h τ) = ∫ u in (0 : ℝ)..s, h (Real.sqrt u) / 2 := by
  have hsq : ∀ u ∈ Icc 0 (δ ^ 2), Real.sqrt u ∈ Icc 0 δ := fun u hu ↦
    ⟨Real.sqrt_nonneg u, (Real.sqrt_le_sqrt hu.2).trans_eq (Real.sqrt_sq hδ0.le)⟩
  have h2_c : ContinuousOn (fun u ↦ h (Real.sqrt u) / 2) (Icc 0 (δ ^ 2)) :=
    (hh.comp Real.continuous_sqrt.continuousOn hsq).div_const 2
  let g : ℝ → ℝ := fun t ↦ (∫ u in (0 : ℝ)..t ^ 2, h (Real.sqrt u) / 2) -
    ∫ τ in (0 : ℝ)..t, τ * h τ
  have hg_d : ∀ t ∈ Icc 0 δ, HasDerivWithinAt g 0 (Icc 0 δ) t := fun t ht ↦ by
    have ht2 : t ^ 2 ∈ Icc 0 (δ ^ 2) := ⟨sq_nonneg t, sq_le_sq' (by linarith [ht.1, hδ0]) ht.2⟩
    have hpow : HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * t) (Icc 0 δ) t := by
      simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Icc 0 δ)
    have hcomp : HasDerivWithinAt (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u ^ 2, h (Real.sqrt v) / 2)
        ((h (Real.sqrt (t ^ 2)) / 2) * (2 * t)) (Icc 0 δ) t :=
      HasDerivWithinAt.comp (h := fun u : ℝ ↦ u ^ 2) t
        (integral_hasDerivWithinAt_Icc ⟨le_rfl, sq_nonneg δ⟩ ht2 h2_c) hpow
        fun u hu ↦ ⟨sq_nonneg u, sq_le_sq' (by linarith [hu.1, hδ0]) hu.2⟩
    have hd1 := integral_hasDerivWithinAt_Icc ⟨le_rfl, hδ0.le⟩ ht (continuousOn_id.mul hh)
    refine (hcomp.sub hd1).congr_deriv ?_
    simp only [Real.sqrt_sq ht.1, Pi.mul_apply, id_eq]; ring
  have hle := (convex_Icc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg_d
    (fun _ _ ↦ by simp) ⟨le_rfl, hδ0.le⟩ (hsq s hs)
  have h0 : g (Real.sqrt s) = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))
  simp only [g, Real.sq_sqrt hs.1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_same, sub_self] at h0
  linarith

include hδ hF_c hF_pos hbarR_c ha₁_c hW_c hZ_c hdiff in
/-- Differentiability of `Φ_sq (s, χ) = invMap (√s, χ)` on `[0, δ²] × [0, δ]` (including `s = 0`)
and strict positivity of its `(0, 0)` Jacobian determinant `a₀(0)² / (8 F(0))`. -/
theorem invMap_sq_hasDerivWithinAt
    (hpathX : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invX xB F barR W Z a₁ p =
      invX xB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPx F barR W s p.2)
    (hpathY : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invY yB F barR W Z a₁ p =
      invY yB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPy F barR W s p.2) :
    (∀ p ∈ Icc 0 (δ ^ 2) ×ˢ Icc 0 δ,
      HasDerivWithinAt (fun u ↦ invX xB F barR W Z a₁ (Real.sqrt u, p.2))
        (invPxHat F barR W (Real.sqrt p.1) p.2 / 2) (Icc 0 (δ ^ 2)) p.1 ∧
      HasDerivWithinAt (fun u ↦ invY yB F barR W Z a₁ (Real.sqrt u, p.2))
        (invPyHat F barR W (Real.sqrt p.1) p.2 / 2) (Icc 0 (δ ^ 2)) p.1 ∧
      HasDerivWithinAt (fun η ↦ invX xB F barR W Z a₁ (Real.sqrt p.1, η))
        (invQx barR W Z a₁ (Real.sqrt p.1) p.2) (Icc 0 δ) p.2 ∧
      HasDerivWithinAt (fun η ↦ invY yB F barR W Z a₁ (Real.sqrt p.1, η))
        (invQy barR W Z a₁ (Real.sqrt p.1) p.2) (Icc 0 δ) p.2) ∧
    (∀ a₀ : ℝ → ℝ, W (0, 0) = a₀ 0 → Z (0, 0) = a₀ 0 →
      (invPxHat F barR W 0 0 / 2) * invQy barR W Z a₁ 0 0 -
        invQx barR W Z a₁ 0 0 * (invPyHat F barR W 0 0 / 2) = a₀ 0 ^ 2 / (8 * F 0)) := by
  have hsq : ∀ u ∈ Icc 0 (δ ^ 2), Real.sqrt u ∈ Icc 0 δ := fun u hu ↦
    ⟨Real.sqrt_nonneg u, (Real.sqrt_le_sqrt hu.2).trans_eq (Real.sqrt_sq hδ.1.le)⟩
  have hX_s : ∀ (x₀ : ℝ) (r : ℝ → ℝ), ContinuousOn r (Icc 0 δ) →
      (∀ q ∈ Icc 0 δ ×ˢ Icc 0 δ, invX x₀ F r W Z a₁ q =
        invX x₀ F r W Z a₁ (0, q.2) + ∫ τ in (0 : ℝ)..q.1, invPx F r W τ q.2) →
      ∀ p ∈ Icc 0 (δ ^ 2) ×ˢ Icc 0 δ,
        HasDerivWithinAt (fun u ↦ invX x₀ F r W Z a₁ (Real.sqrt u, p.2))
          (invPxHat F r W (Real.sqrt p.1) p.2 / 2) (Icc 0 (δ ^ 2)) p.1 := fun x₀ r hr hpX p hp ↦ by
    have hslice : ContinuousOn (fun τ : ℝ ↦ (τ, p.2)) (Icc 0 δ) :=
      continuousOn_id.prodMk continuousOn_const
    have hh : ContinuousOn (fun τ ↦ invPxHat F r W τ p.2) (Icc 0 δ) :=
      (continuousOn_invPxHat_aux hF_c hF_pos hr hW_c).comp hslice fun _ ht ↦ ⟨ht, hp.2⟩
    have hd := (hasDerivWithinAt_const p.1 (Icc 0 (δ ^ 2)) (invX x₀ F r W Z a₁ (0, p.2))).add
      (integral_hasDerivWithinAt_Icc ⟨le_rfl, sq_nonneg δ⟩ hp.1
        ((hh.comp Real.continuous_sqrt.continuousOn hsq).div_const 2))
    rw [zero_add] at hd
    refine hd.congr (fun u hu ↦ ?_) ?_
    · rw [hpX (Real.sqrt u, p.2) ⟨hsq u hu, hp.2⟩]; simp_rw [invPx_def]
      rw [integral_mul_sqrt_comp hδ.1 hh hu]; rfl
    · rw [hpX (Real.sqrt p.1, p.2) ⟨hsq p.1 hp.1, hp.2⟩]; simp_rw [invPx_def]
      rw [integral_mul_sqrt_comp hδ.1 hh hp.1]; rfl
  refine ⟨fun p hp ↦ ⟨hX_s xB barR hbarR_c hpathX p hp, ?_,
    hasDerivWithinAt_invX_snd hδ hbarR_c ha₁_c hW_c hZ_c hdiff (p := (Real.sqrt p.1, p.2))
      ⟨hsq p.1 hp.1, hp.2⟩,
    hasDerivWithinAt_invY_snd hδ hbarR_c ha₁_c hW_c hZ_c hdiff (p := (Real.sqrt p.1, p.2))
      ⟨hsq p.1 hp.1, hp.2⟩⟩, fun a₀ hW0 hZ0 ↦ ?_⟩
  · have hr : ContinuousOn (fun s ↦ barR s - Real.pi / 2) (Icc 0 δ) :=
      hbarR_c.sub continuousOn_const
    have h := hX_s yB (fun s ↦ barR s - Real.pi / 2) hr
      (fun q hq ↦ by rw [invX_rot, invX_rot]; simp_rw [invPx_rot]; exact hpathY q hq) p hp
    rw [invPxHat_rot] at h
    exact h.congr (fun _ _ ↦ (invX_rot _ _ _ _ _ _ _).symm) (invX_rot _ _ _ _ _ _ _).symm
  · have hj := invMap_jacobian_hat (F := F) (barR := barR) (a₁ := a₁) (W := W) (Z := Z)
      (t := 0) (χ := 0) (by norm_num) (hF_pos 0 ⟨le_rfl, hδ.1.le⟩).ne' (fun _ ↦ by rw [hW0, hZ0])
    rw [hW0, hZ0] at hj; linear_combination hj / 2

private def prodCLE (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let det := a * d - b * c
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Linv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((d / det) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-b / det) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-c / det) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a / det) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  ContinuousLinearEquiv.equivOfInverse L Linv
    (fun v ↦ by
      have hdet' : det ≠ 0 := hdet
      ext <;> simp only [L, Linv, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
        field_simp [hdet'] <;> dsimp only [det] <;> ring)
    (fun v ↦ by
      have hdet' : det ≠ 0 := hdet
      ext <;> simp only [L, Linv, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
        field_simp [hdet'] <;> dsimp only [det] <;> ring)

private lemma biLipschitz_of_partial_near_linear {a b c₀ : ℝ} {Φ D₁ D₂ : ℝ × ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)} (hc₀ : 0 < c₀)
    (hL_apply : ∀ v : ℝ × ℝ, L v = v.1 • D₁ (0, 0) + v.2 • D₂ (0, 0))
    (hL_lb : ∀ v : ℝ × ℝ, c₀ * ‖v‖ ≤ ‖L v‖)
    (hd₁ : ∀ p ∈ Icc 0 a ×ˢ Icc 0 b,
      HasDerivWithinAt (fun u ↦ Φ (u, p.2)) (D₁ p) (Icc 0 a) p.1)
    (hd₂ : ∀ p ∈ Icc 0 a ×ˢ Icc 0 b,
      HasDerivWithinAt (fun η ↦ Φ (p.1, η)) (D₂ p) (Icc 0 b) p.2)
    (hsmall : ∀ z ∈ Icc 0 a ×ˢ Icc 0 b,
      ‖D₁ z - D₁ (0, 0)‖ ≤ c₀ / 4 ∧ ‖D₂ z - D₂ (0, 0)‖ ≤ c₀ / 4)
    {p q : ℝ × ℝ} (hp : p ∈ Icc 0 a ×ˢ Icc 0 b) (hq : q ∈ Icc 0 a ×ˢ Icc 0 b) :
    (c₀ / 2) * ‖q - p‖ ≤ ‖Φ q - Φ p‖ := by
  have hsub1 := (convex_Icc 0 a).ordConnected.uIcc_subset hp.1 hq.1
  have hsub2 := (convex_Icc 0 b).ordConnected.uIcc_subset hp.2 hq.2
  have hm1 := (convex_uIcc p.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ Φ (u, p.2) - u • D₁ (0, 0)) (f' := fun u ↦ D₁ (u, p.2) - D₁ (0, 0))
    (C := c₀ / 4)
    (fun u hu ↦ ((hd₁ (u, p.2) ⟨hsub1 hu, hp.2⟩).mono hsub1).sub
      (by simpa using ((hasDerivAt_id u).smul_const (D₁ (0, 0))).hasDerivWithinAt))
    (fun u hu ↦ (hsmall (u, p.2) ⟨hsub1 hu, hp.2⟩).1) Set.left_mem_uIcc Set.right_mem_uIcc
  have hm2 := (convex_uIcc p.2 q.2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun η ↦ Φ (q.1, η) - η • D₂ (0, 0)) (f' := fun η ↦ D₂ (q.1, η) - D₂ (0, 0))
    (C := c₀ / 4)
    (fun η hη ↦ ((hd₂ (q.1, η) ⟨hq.1, hsub2 hη⟩).mono hsub2).sub
      (by simpa using ((hasDerivAt_id η).smul_const (D₂ (0, 0))).hasDerivWithinAt))
    (fun η hη ↦ (hsmall (q.1, η) ⟨hq.1, hsub2 hη⟩).2) Set.left_mem_uIcc Set.right_mem_uIcc
  have hsplit : (Φ q - Φ p) - L (q - p) =
      ((Φ (q.1, p.2) - q.1 • D₁ (0, 0)) - (Φ (p.1, p.2) - p.1 • D₁ (0, 0))) +
      ((Φ (q.1, q.2) - q.2 • D₂ (0, 0)) - (Φ (q.1, p.2) - p.2 • D₂ (0, 0))) := by
    rw [hL_apply, Prod.fst_sub, Prod.snd_sub, sub_smul, sub_smul]; abel
  have herr : ‖(Φ q - Φ p) - L (q - p)‖ ≤ (c₀ / 2) * ‖q - p‖ := by
    rw [hsplit]
    have h1 := hm1.trans (mul_le_mul_of_nonneg_left (norm_fst_le (q - p)) (by positivity))
    have h2 := hm2.trans (mul_le_mul_of_nonneg_left (norm_snd_le (q - p)) (by positivity))
    exact (norm_add_le _ _).trans (by linarith)
  have htri : ‖L (q - p)‖ ≤ ‖Φ q - Φ p‖ + ‖(Φ q - Φ p) - L (q - p)‖ := by
    simpa using norm_sub_le (Φ q - Φ p) ((Φ q - Φ p) - L (q - p))
  linarith [hL_lb (q - p)]

private lemma prodCLE_lower_bound {d₁ d₂ : ℝ × ℝ} (hdet : d₁.1 * d₂.2 - d₂.1 * d₁.2 ≠ 0) :
    ∃ (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (c₀ : ℝ), 0 < c₀ ∧
      (∀ v : ℝ × ℝ, L v = v.1 • d₁ + v.2 • d₂) ∧ (∀ v : ℝ × ℝ, c₀ * ‖v‖ ≤ ‖L v‖) := by
  let e := prodCLE d₁.1 d₂.1 d₁.2 d₂.2 hdet
  let K : ℝ := ‖(e.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨e, K⁻¹, inv_pos.mpr hK,
    fun v ↦ by ext <;> simp [e, prodCLE, mul_comm], fun v ↦ ?_⟩
  have h2 : ‖v‖ ≤ K * ‖e v‖ := by
    simpa using ((e.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ).le_opNorm (e v)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))
  exact (inv_mul_le_iff₀ hK).mpr h2

private lemma exists_delta_biLipschitz_of_partials {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {Φsq D₁ D₂ : ℝ × ℝ → ℝ × ℝ}
    (hdet : (D₁ (0, 0)).1 * (D₂ (0, 0)).2 - (D₂ (0, 0)).1 * (D₁ (0, 0)).2 ≠ 0)
    (hD₁_c : ContinuousOn D₁ (Icc 0 (δ ^ 2) ×ˢ Icc 0 δ))
    (hD₂_c : ContinuousOn D₂ (Icc 0 (δ ^ 2) ×ˢ Icc 0 δ))
    (hd₁ : ∀ z ∈ Icc 0 (δ ^ 2) ×ˢ Icc 0 δ,
      HasDerivWithinAt (fun u ↦ Φsq (u, z.2)) (D₁ z) (Icc 0 (δ ^ 2)) z.1)
    (hd₂ : ∀ z ∈ Icc 0 (δ ^ 2) ×ˢ Icc 0 δ,
      HasDerivWithinAt (fun η ↦ Φsq (z.1, η)) (D₂ z) (Icc 0 δ) z.2) :
    ∃ δ₁ ∈ Ioc 0 δ, ∃ c > 0,
      ∀ p ∈ Icc 0 (δ₁ ^ 2) ×ˢ Icc 0 δ₁, ∀ q ∈ Icc 0 (δ₁ ^ 2) ×ˢ Icc 0 δ₁,
        c * ‖q - p‖ ≤ ‖Φsq q - Φsq p‖ := by
  obtain ⟨L, c₀, hc₀_pos, hL_apply, hL_lb⟩ := prodCLE_lower_bound hdet
  have h0m : ((0 : ℝ), (0 : ℝ)) ∈ Icc 0 (δ ^ 2) ×ˢ Icc 0 δ :=
    ⟨⟨le_rfl, sq_nonneg δ⟩, ⟨le_rfl, hδ.1.le⟩⟩
  obtain ⟨η₁, hη₁, hB₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hD₁_c (0, 0) h0m) (c₀ / 4) (by positivity)
  obtain ⟨η₂, hη₂, hB₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hD₂_c (0, 0) h0m) (c₀ / 4) (by positivity)
  set δ₁ := min δ (min (η₁ / 2) (η₂ / 2))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ.1 (lt_min (half_pos hη₁) (half_pos hη₂))
  have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
  have hsq_le : δ₁ ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hδ₁_le
  have hbox_sub : Icc 0 (δ₁ ^ 2) ×ˢ Icc 0 δ₁ ⊆ Icc 0 (δ ^ 2) ×ˢ Icc 0 δ :=
    Set.prod_mono (Icc_subset_Icc_right hsq_le) (Icc_subset_Icc_right hδ₁_le)
  have hbox_small : ∀ z ∈ Icc 0 (δ₁ ^ 2) ×ˢ Icc 0 δ₁,
      ‖D₁ z - D₁ (0, 0)‖ ≤ c₀ / 4 ∧ ‖D₂ z - D₂ (0, 0)‖ ≤ c₀ / 4 := fun z hz ↦ by
    have hd0 : dist z (0, 0) ≤ δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
      exact max_le (hz.1.2.trans (by nlinarith [hδ₁_le.trans_lt hδ.2])) hz.2.2
    exact ⟨(dist_eq_norm (D₁ z) (D₁ (0, 0)) ▸ hB₁ (hbox_sub hz) (hd0.trans_lt
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁)))).le,
      (dist_eq_norm (D₂ z) (D₂ (0, 0)) ▸ hB₂ (hbox_sub hz) (hd0.trans_lt
      (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη₂)))).le⟩
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_le⟩, c₀ / 2, by positivity, fun p hp q hq ↦
    biLipschitz_of_partial_near_linear hc₀_pos hL_apply hL_lb
      (fun z hz ↦ (hd₁ z (hbox_sub hz)).mono (Icc_subset_Icc_right hsq_le))
      (fun z hz ↦ (hd₂ z (hbox_sub hz)).mono (Icc_subset_Icc_right hδ₁_le))
      hbox_small hp hq⟩

include hδ hF_c hF_pos hbarR_c ha₁_c hW_c hZ_c hdiff in
/-- Global bi-Lipschitz bound in `(t², χ)` coordinates and global injectivity of `invMap` on the
entire closed square `[0, δ₁] × [0, δ₁]` (including both boundaries `t = 0` and `χ = 0`). -/
theorem exists_delta_invMap_biLipschitz_inj
    (hpathX : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invX xB F barR W Z a₁ p =
      invX xB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPx F barR W s p.2)
    (hpathY : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invY yB F barR W Z a₁ p =
      invY yB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPy F barR W s p.2)
    {a₀ : ℝ → ℝ} (hW0 : W (0, 0) = a₀ 0) (hZ0 : Z (0, 0) = a₀ 0) (ha0 : a₀ 0 ≠ 0) :
    ∃ δ₁ ∈ Ioc 0 δ, ∃ c > 0,
      (∀ p ∈ Icc 0 (δ₁ ^ 2) ×ˢ Icc 0 δ₁, ∀ q ∈ Icc 0 (δ₁ ^ 2) ×ˢ Icc 0 δ₁,
        c * ‖q - p‖ ≤
          ‖invMap xB yB F barR W Z a₁ (Real.sqrt q.1, q.2) -
            invMap xB yB F barR W Z a₁ (Real.sqrt p.1, p.2)‖) ∧
      InjOn (invMap xB yB F barR W Z a₁) (Icc 0 δ₁ ×ˢ Icc 0 δ₁) := by
  let Φsq : ℝ × ℝ → ℝ × ℝ := fun p ↦ invMap xB yB F barR W Z a₁ (Real.sqrt p.1, p.2)
  let D₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (invPxHat F barR W (Real.sqrt p.1) p.2 / 2, invPyHat F barR W (Real.sqrt p.1) p.2 / 2)
  let D₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (invQx barR W Z a₁ (Real.sqrt p.1) p.2, invQy barR W Z a₁ (Real.sqrt p.1) p.2)
  obtain ⟨hd, hdet0⟩ := invMap_sq_hasDerivWithinAt (xB := xB) (yB := yB) hδ hF_c hF_pos hbarR_c
    ha₁_c hW_c hZ_c hdiff hpathX hpathY
  have hdet_pos : 0 < (D₁ (0, 0)).1 * (D₂ (0, 0)).2 - (D₂ (0, 0)).1 * (D₁ (0, 0)).2 := by
    rw [show (D₁ (0, 0)).1 * (D₂ (0, 0)).2 - (D₂ (0, 0)).1 * (D₁ (0, 0)).2 = a₀ 0 ^ 2 / (8 * F 0)
      by simpa [D₁, D₂] using hdet0 a₀ hW0 hZ0]
    exact div_pos (sq_pos_of_ne_zero ha0) (mul_pos (by norm_num) (hF_pos 0 ⟨le_rfl, hδ.1.le⟩))
  have hsq : ∀ q ∈ Icc 0 (δ ^ 2) ×ˢ Icc 0 δ, (Real.sqrt q.1, q.2) ∈ Icc 0 δ ×ˢ Icc 0 δ :=
    fun q hq ↦ ⟨⟨Real.sqrt_nonneg _,
      (Real.sqrt_le_sqrt hq.1.2).trans_eq (Real.sqrt_sq hδ.1.le)⟩, hq.2⟩
  have hmap_c : ContinuousOn (fun q : ℝ × ℝ ↦ (Real.sqrt q.1, q.2)) (Icc 0 (δ ^ 2) ×ˢ Icc 0 δ) :=
    ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hD₁_c : ContinuousOn D₁ (Icc 0 (δ ^ 2) ×ˢ Icc 0 δ) :=
    (((((continuousOn_invPxHat_aux hF_c hF_pos hbarR_c hW_c).comp hmap_c hsq).div_const 2).prodMk
      (((continuousOn_invPyHat_aux hF_c hF_pos hbarR_c hW_c).comp hmap_c hsq).div_const 2)).congr
      fun _ _ ↦ rfl)
  have hD₂_c : ContinuousOn D₂ (Icc 0 (δ ^ 2) ×ˢ Icc 0 δ) :=
    ((((continuousOn_invQx_aux hδ hbarR_c ha₁_c hW_c hZ_c hdiff).comp hmap_c hsq).prodMk
      ((continuousOn_invQy_aux hδ hbarR_c ha₁_c hW_c hZ_c hdiff).comp hmap_c hsq)).congr
      fun _ _ ↦ rfl)
  have hΦeq : ∀ u η, Φsq (u, η) =
      (invX xB F barR W Z a₁ (Real.sqrt u, η), invY yB F barR W Z a₁ (Real.sqrt u, η)) :=
    fun _ _ ↦ invMap_def _ _ _ _ _ _ _ _
  obtain ⟨δ₁, hδ₁, c, hc, hbilip⟩ :=
    exists_delta_biLipschitz_of_partials hδ hdet_pos.ne' hD₁_c hD₂_c
    (fun z hz ↦ HasDerivWithinAt.congr ((hd z hz).1.prodMk (hd z hz).2.1)
      (fun _ _ ↦ hΦeq _ _) (hΦeq _ _))
    (fun z hz ↦ HasDerivWithinAt.congr ((hd z hz).2.2.1.prodMk (hd z hz).2.2.2)
      (fun _ _ ↦ hΦeq _ _) (hΦeq _ _))
  refine ⟨δ₁, hδ₁, c, hc, hbilip, fun p hp q hq heq ↦ ?_⟩
  have h0 : c * ‖(q.1 ^ 2, q.2) - (p.1 ^ 2, p.2)‖ ≤ 0 := by
    simpa [Φsq, Real.sqrt_sq hp.1.1, Real.sqrt_sq hq.1.1, heq] using hbilip (p.1 ^ 2, p.2)
      ⟨⟨sq_nonneg _, sq_le_sq' (by linarith [hp.1.1, hδ₁.1]) hp.1.2⟩, hp.2⟩ (q.1 ^ 2, q.2)
      ⟨⟨sq_nonneg _, sq_le_sq' (by linarith [hq.1.1, hδ₁.1]) hq.1.2⟩, hq.2⟩
  have hpeq : (q.1 ^ 2, q.2) = (p.1 ^ 2, p.2) := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)))
  exact Prod.ext (by nlinarith [hp.1.1, hq.1.1, congrArg Prod.fst hpeq])
    (congrArg Prod.snd hpeq).symm

end PotentialAndInverse

end Papers.arxiv_2306_13974
