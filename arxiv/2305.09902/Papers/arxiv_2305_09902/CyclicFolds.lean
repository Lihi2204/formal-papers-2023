module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09902.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Cyclic Folds: Rescaling, Grazing, and Piecewise Exact Solutions

Formalization of Section 3.1–3.2 (rescaling, all-negative periodic orbit, grazing tangency,
piecewise exact solutions, `\label{v1}` sign discrepancy, compatibility system, and the symmetric
periodic orbit at the cyclic fold) of Budd and Kuske (`arXiv:2305.09902v1`) for the periodically
forced non-smooth scalar ODE without slow drift (`ε = 0`): `dx/dt = 2 |x| - μ + A cos(ω t)`.
The Poincaré return map, exact `cyclicFoldMu`, and Lemma B(i) live in `CyclicFoldBifurcation.lean`.

## Main results

* **Rescaling**: `nonSmoothSol_rescale`, `grazingMu_rescale`,
  `cyclicFoldMu_rescale`, together with `ω ↦ -ω` symmetry `cyclicFoldMu_neg_omega`.
* **All-negative periodic orbit & grazing bifurcation**:
  `Qplus`, `Qminus`, `negPeriodicOrbit`, `negPeriodicOrbit_eq_cos`,
  `isNonautPeriodicODESol_negPeriodicOrbit`, `nonSmoothSol_sub_negPeriodicOrbit_eq_of_nonpos`,
  and `grazing_tangency`.
* **Piecewise exact solutions, compatibility system, & `\label{v1}` counterexample** (`\label{4}`,
  `\label{v1}`–`\label{10}`): `piecePos`, `pieceNeg`, `pieceNegV1`,
  `v1_positive_exponent_counterexample`, `compatibility_iff_algebraic_system`, and the explicit
  symmetric `(2π / ω)`-periodic orbit `symmetric_periodic_sol_at_cf` at `a = 0, b = π`.

## Source correspondence

* `final1D.tex`, Section 3.1–3.2: equations `\label{o1}`–`\label{o2}`, `\label{v1}`–`\label{10}`.

## Formalization notes

* In `final1D.tex` equation `\label{v1}` (line 380), the negative-region solution is printed
  with positive exponential `e^{2(t - b/ω)}` instead of `e^{-2(t - b/ω)}`; see
  `deriv_pieceNegV1_eq_iff` and `v1_positive_exponent_counterexample`.
* In `final1D.tex` equations `\label{7}`–`\label{10}`, the arguments `a, b` in `Q^{\pm}(a),
  Q^{\pm}(b)` denote the boundary times `a/ω, b/ω` in `Q^{\pm}(t)`.
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

/-- Derivative identity for `nonSmoothSol μ 0 A ω x₀` with constant parameter `μ`. -/
theorem hasDerivAt_nonSmoothSol_constMu (μ A ω x₀ s : ℝ) :
    HasDerivAt (nonSmoothSol μ 0 A ω x₀)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) s (nonSmoothSol μ 0 A ω x₀ s)) s := by
  have h := hasDerivAt_nonSmoothSol μ 0 A ω x₀ s
  rw [driftParam_def] at h
  simpa only [zero_mul, sub_zero] using h

private lemma vf_lip_le (μ A ω s y₁ y₂ : ℝ) (hy : y₂ ≤ y₁) :
    nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) s y₁ -
      nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) s y₂ ≤ 2 * (y₁ - y₂) := by
  have h := norm_nonSmoothVF_sub_le (fun _ ↦ μ) (oscForcing A ω) s y₁ y₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy)] at h
  exact (le_abs_self _).trans h

private lemma hasDerivAt_mul_sin (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
  ((Real.hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)).congr_deriv
    (by ring)

private lemma hasDerivAt_mul_cos (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
  ((Real.hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)).congr_deriv
    (by ring)

private lemma hasDerivAt_mul_exp (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)).congr_deriv
    (by ring)

/-! ### 1. Rescaling and Frequency Sign Symmetry -/

/-- Exact forcing-amplitude rescaling (`final1D.tex`): for `0 < A`,
`x(t) = A y(t)` with `μ = A ν` reduces `dx/dt = 2|x| - μ + A cos(ω t)` to `A = 1`. -/
theorem nonSmoothSol_rescale {A ν ω y₀ t : ℝ} (hA : 0 < A) :
    nonSmoothSol (A * ν) 0 A ω (A * y₀) t = A * nonSmoothSol ν 0 1 ω y₀ t := by
  let γ : ℝ → ℝ := fun s ↦ A * nonSmoothSol ν 0 1 ω y₀ s
  have hγ_d : ∀ s : ℝ,
      HasDerivAt γ (nonSmoothVF (driftParam (A * ν) 0) (oscForcing A ω) s (γ s)) s := fun s ↦ by
    refine ((hasDerivAt_nonSmoothSol ν 0 1 ω y₀ s).const_mul A).congr_deriv ?_
    simp only [nonSmoothVF_apply, driftParam_apply, oscForcing_apply, γ, abs_mul, abs_of_pos hA]
    ring
  exact (eq_nonSmoothSol_of_hasDerivAt (by simp [γ]) hγ_d t).symm

/-- Scaling of the grazing threshold: `grazingMu A ω = A * grazingMu 1 ω`. -/
theorem grazingMu_rescale (A ω : ℝ) : grazingMu A ω = A * grazingMu 1 ω := by
  simp only [grazingMu_apply]; ring

/-- Evenness of `oscForcing A ω` in `ω`. -/
theorem oscForcing_neg_omega (A ω t : ℝ) : oscForcing A (-ω) t = oscForcing A ω t := by
  simp only [oscForcing_apply, neg_mul, Real.cos_neg]

/-- Evenness of `nonSmoothSol` in `ω`. -/
theorem nonSmoothSol_neg_omega (μ₀ ε A ω x₀ t : ℝ) :
    nonSmoothSol μ₀ ε A (-ω) x₀ t = nonSmoothSol μ₀ ε A ω x₀ t := by
  refine eq_nonSmoothSol_of_hasDerivAt (nonSmoothSol_zero_time μ₀ ε A (-ω) x₀) (fun s ↦ ?_) t
  simpa only [nonSmoothVF_apply, oscForcing_neg_omega] using
    hasDerivAt_nonSmoothSol μ₀ ε A (-ω) x₀ s

/-- Evenness of `grazingMu` in `ω`. -/
theorem grazingMu_neg_omega (A ω : ℝ) : grazingMu A (-ω) = grazingMu A ω := by
  simp only [grazingMu_apply, neg_sq]

private lemma periodic_neg_iff {α : Type*} (f : ℝ → α) (T : ℝ) :
    Function.Periodic f (-T) ↔ Function.Periodic f T := by
  constructor <;> intro h t
  · have ht := h (t + T); simpa [add_assoc] using ht.symm
  · have ht := h (t - T); simpa [sub_eq_add_neg, add_assoc] using ht.symm

/-- Frequency sign symmetry of `(2π / ω)`-periodic ODE solutions. -/
theorem isNonautPeriodicODESol_neg_omega_iff (μ A ω : ℝ) (x : ℝ → ℝ) :
    ODE.IsNonautPeriodicODESol (2 * Real.pi / (-ω))
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A (-ω))) x ↔
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x := by
  have hdiv : 2 * Real.pi / (-ω) = -(2 * Real.pi / ω) := by ring
  simp only [ODE.isNonautPeriodicODESol_iff, hdiv, periodic_neg_iff, nonSmoothVF_apply,
    oscForcing_neg_omega]

/-- Frequency sign symmetry `cyclicFoldMu A (-ω) = cyclicFoldMu A ω`. -/
theorem cyclicFoldMu_neg_omega (A ω : ℝ) : cyclicFoldMu A (-ω) = cyclicFoldMu A ω := by
  simp only [cyclicFoldMu_def]
  congr 1; ext μ
  exact exists_congr fun x ↦ isNonautPeriodicODESol_neg_omega_iff μ A ω x

/-- No `(2π / ω)`-periodic solution exists when `μ < -|A|` (`ω ≠ 0`), since `x' > 0` everywhere. -/
theorem not_periodic_of_lt_neg_abs {μ A ω : ℝ} (hω : ω ≠ 0) (hμ : μ < -|A|)
    {x : ℝ → ℝ} (hx : ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) x) : False := by
  rw [ODE.isNonautPeriodicODESol_iff] at hx
  let T : ℝ := |2 * Real.pi / ω|
  have hT_pos : 0 < T := abs_pos.mpr (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω)
  have hperT : Function.Periodic x T := by
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · rw [show T = -(2 * Real.pi / ω) from abs_of_neg (div_neg_of_pos_of_neg (by positivity) hneg),
        periodic_neg_iff]; exact hx.1
    · rw [show T = 2 * Real.pi / ω from abs_of_pos (div_pos (by positivity) hpos)]; exact hx.1
  have hmono : StrictMono x := strictMono_of_deriv_pos fun t ↦ by
    rw [(hx.2 t).deriv, nonSmoothVF_apply]
    linarith [neg_abs_le (oscForcing A ω t), abs_oscForcing_le A ω t, abs_nonneg (x t)]
  have hlt := hmono hT_pos
  have hper0 := hperT 0; rw [zero_add] at hper0; linarith

private lemma isNonautPeriodicODESol_rescale_iff {A μ ω : ℝ} (hA : 0 < A) (x : ℝ → ℝ) :
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ A * μ) (oscForcing A ω)) (fun t ↦ A * x t) ↔
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing 1 ω)) x := by
  simp only [ODE.isNonautPeriodicODESol_iff, Function.Periodic]
  constructor
  · rintro ⟨hper, hd⟩
    refine ⟨fun t ↦ mul_left_cancel₀ hA.ne' (hper t), fun t ↦ ?_⟩
    have hd' := (hd t).const_mul A⁻¹
    rw [show (fun s ↦ A⁻¹ * (A * x s)) = x from funext fun s ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]] at hd'
    refine hd'.congr_deriv ?_
    simp only [nonSmoothVF_apply, oscForcing_apply, abs_mul, abs_of_pos hA]
    field_simp [hA.ne']
  · rintro ⟨hper, hd⟩
    refine ⟨fun t ↦ by rw [hper t], fun t ↦ ((hd t).const_mul A).congr_deriv ?_⟩
    simp only [nonSmoothVF_apply, oscForcing_apply, abs_mul, abs_of_pos hA]; ring

/-! ### 2. Particular Solutions, All-Negative Orbit, and Grazing -/

/-- Particular sinusoidal solution `Q⁺(t)` for `x' = 2 x - μ + A cos(ω t)` in `S⁺`. -/
noncomputable def Qplus (A ω t : ℝ) : ℝ :=
  (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t))

theorem Qplus_def (A ω : ℝ) :
    Qplus A ω = fun t ↦ (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) := by
  rfl

@[simp, grind =]
theorem Qplus_apply (A ω t : ℝ) :
    Qplus A ω t = (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) := by rfl

/-- Particular sinusoidal solution `Q⁻(t)` for `x' = -2 x - μ + A cos(ω t)` in `S⁻`. -/
noncomputable def Qminus (A ω t : ℝ) : ℝ :=
  (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) + 2 * Real.cos (ω * t))

theorem Qminus_def (A ω : ℝ) :
    Qminus A ω = fun t ↦ (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) + 2 * Real.cos (ω * t)) := by
  rfl

@[simp, grind =]
theorem Qminus_apply (A ω t : ℝ) :
    Qminus A ω t = (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) + 2 * Real.cos (ω * t)) := by rfl

/-- All-negative `(2π / ω)`-periodic orbit `x_neg(t) = -μ / 2 + Q⁻(t)`. -/
noncomputable def negPeriodicOrbit (μ A ω t : ℝ) : ℝ :=
  -μ / 2 + Qminus A ω t

theorem negPeriodicOrbit_def (μ A ω : ℝ) :
    negPeriodicOrbit μ A ω = fun t ↦ -μ / 2 + Qminus A ω t := by rfl

@[simp, grind =]
theorem negPeriodicOrbit_apply (μ A ω t : ℝ) :
    negPeriodicOrbit μ A ω t = -μ / 2 + Qminus A ω t := by rfl

/-- Evenness of `negPeriodicOrbit` in `ω`. -/
theorem negPeriodicOrbit_neg_omega (μ A ω t : ℝ) :
    negPeriodicOrbit μ A (-ω) t = negPeriodicOrbit μ A ω t := by
  simp only [negPeriodicOrbit_apply, Qminus_apply, neg_sq, neg_mul, Real.sin_neg, Real.cos_neg]
  ring

/-- Periodicity of `Qplus A ω` with period `2 * π / ω` for `ω ≠ 0`. -/
theorem periodic_Qplus {ω : ℝ} (A : ℝ) (hω : ω ≠ 0) :
    Function.Periodic (Qplus A ω) (2 * Real.pi / ω) := fun t ↦ by
  simp only [Qplus_apply, show ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi by field_simp [hω],
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Periodicity of `Qminus A ω` with period `2 * π / ω` for `ω ≠ 0`. -/
theorem periodic_Qminus {ω : ℝ} (A : ℝ) (hω : ω ≠ 0) :
    Function.Periodic (Qminus A ω) (2 * Real.pi / ω) := fun t ↦ by
  simp only [Qminus_apply, show ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi by field_simp [hω],
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Periodicity of `negPeriodicOrbit μ A ω` with period `2 * π / ω` for `ω ≠ 0`. -/
theorem periodic_negPeriodicOrbit {ω : ℝ} (μ A : ℝ) (hω : ω ≠ 0) :
    Function.Periodic (negPeriodicOrbit μ A ω) (2 * Real.pi / ω) := fun t ↦ by
  simp only [negPeriodicOrbit_apply, periodic_Qminus A hω t]

/-- Derivative identity `d/dt Q⁺(t) = 2 Q⁺(t) + A cos(ω t)`. -/
theorem hasDerivAt_Qplus (A ω t : ℝ) :
    HasDerivAt (Qplus A ω) (2 * Qplus A ω t + oscForcing A ω t) t := by
  have hcomb := (((hasDerivAt_mul_sin ω t).const_mul ω).sub
    ((hasDerivAt_mul_cos ω t).const_mul 2)).const_mul (A / (4 + ω ^ 2))
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [Qplus_apply])).congr_deriv ?_
  have hden : 4 + ω ^ 2 ≠ 0 := by positivity
  simp only [Qplus_apply, oscForcing_apply]; field_simp [hden]; ring

/-- Derivative identity `d/dt Q⁻(t) = -2 Q⁻(t) + A cos(ω t)`. -/
theorem hasDerivAt_Qminus (A ω t : ℝ) :
    HasDerivAt (Qminus A ω) (-2 * Qminus A ω t + oscForcing A ω t) t := by
  have hcomb := (((hasDerivAt_mul_sin ω t).const_mul ω).add
    ((hasDerivAt_mul_cos ω t).const_mul 2)).const_mul (A / (4 + ω ^ 2))
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [Qminus_apply])).congr_deriv ?_
  have hden : 4 + ω ^ 2 ≠ 0 := by positivity
  simp only [Qminus_apply, oscForcing_apply]; field_simp [hden]; ring

/-- Derivative identity for `negPeriodicOrbit`: `x' = -2 x - μ + A cos(ω t)`. -/
theorem hasDerivAt_negPeriodicOrbit (μ A ω t : ℝ) :
    HasDerivAt (negPeriodicOrbit μ A ω)
      (-2 * negPeriodicOrbit μ A ω t - μ + oscForcing A ω t) t := by
  refine ((hasDerivAt_Qminus A ω t).const_add (-μ / 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [negPeriodicOrbit_apply]) |>.congr_deriv ?_
  simp only [negPeriodicOrbit_apply]; ring

/-- Phase-amplitude form of `Qminus` with phase lag `φ = arctan(ω / 2)`. -/
theorem Qminus_eq_cos (A ω t : ℝ) :
    Qminus A ω t =
      (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (ω * t - Real.arctan (ω / 2)) := by
  have hpos : 0 < 4 + ω ^ 2 := by positivity
  have hsq4 : Real.sqrt (1 + (ω / 2) ^ 2) = Real.sqrt (4 + ω ^ 2) / 2 := by
    rw [show 1 + (ω / 2) ^ 2 = (4 + ω ^ 2) / 4 by ring, Real.sqrt_div hpos.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcos : Real.cos (Real.arctan (ω / 2)) = 2 / Real.sqrt (4 + ω ^ 2) := by
    rw [Real.cos_arctan, hsq4]; field_simp [Real.sqrt_ne_zero'.mpr hpos]
  have hsin : Real.sin (Real.arctan (ω / 2)) = ω / Real.sqrt (4 + ω ^ 2) := by
    rw [Real.sin_arctan, hsq4]; field_simp [Real.sqrt_ne_zero'.mpr hpos]
  rw [Real.cos_sub, hcos, hsin, Qminus_apply]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]; rw [Real.sq_sqrt hpos.le]; ring

/-- Phase-amplitude representation (`final1D.tex`):
`negPeriodicOrbit μ A ω t = -μ / 2 + (A / √(4 + ω²)) * cos(ω t - arctan(ω / 2))`. -/
theorem negPeriodicOrbit_eq_cos (μ A ω t : ℝ) :
    negPeriodicOrbit μ A ω t =
      -μ / 2 + (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (ω * t - Real.arctan (ω / 2)) := by
  rw [negPeriodicOrbit_apply, Qminus_eq_cos]

/-- For `0 < A` and `grazingMu A ω ≤ μ`, `negPeriodicOrbit μ A ω t ≤ 0` everywhere. -/
theorem negPeriodicOrbit_nonpos {A μ : ℝ} (hA : 0 < A) (ω : ℝ) (hμ : grazingMu A ω ≤ μ)
    (t : ℝ) : negPeriodicOrbit μ A ω t ≤ 0 := by
  rw [negPeriodicOrbit_eq_cos]
  have h2 : grazingMu A ω / 2 = A / Real.sqrt (4 + ω ^ 2) := by
    rw [grazingMu_eq_two_mul_div_sqrt]; ring
  have hle := mul_le_of_le_one_right (div_nonneg hA.le (Real.sqrt_nonneg (4 + ω ^ 2)))
    (Real.cos_le_one (ω * t - Real.arctan (ω / 2)))
  linarith

/-- For `0 < A` and `grazingMu A ω < μ`, `negPeriodicOrbit μ A ω t < 0` everywhere. -/
theorem negPeriodicOrbit_neg {A μ : ℝ} (hA : 0 < A) (ω : ℝ) (hμ : grazingMu A ω < μ)
    (t : ℝ) : negPeriodicOrbit μ A ω t < 0 := by
  rw [negPeriodicOrbit_eq_cos]
  have h2 : grazingMu A ω / 2 = A / Real.sqrt (4 + ω ^ 2) := by
    rw [grazingMu_eq_two_mul_div_sqrt]; ring
  have hle := mul_le_of_le_one_right (div_nonneg hA.le (Real.sqrt_nonneg (4 + ω ^ 2)))
    (Real.cos_le_one (ω * t - Real.arctan (ω / 2)))
  linarith

/-- For `0 < A`, `ω ≠ 0`, and `grazingMu A ω ≤ μ`, `negPeriodicOrbit μ A ω` is a global
`(2π / ω)`-periodic solution of the non-smooth ODE. -/
theorem isNonautPeriodicODESol_negPeriodicOrbit {A μ ω : ℝ} (hA : 0 < A) (hω : ω ≠ 0)
    (hμ : grazingMu A ω ≤ μ) :
    ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (negPeriodicOrbit μ A ω) := by
  rw [ODE.isNonautPeriodicODESol_iff]
  refine ⟨periodic_negPeriodicOrbit μ A hω, fun t ↦ ?_⟩
  refine (hasDerivAt_negPeriodicOrbit μ A ω t).congr_deriv ?_
  rw [nonSmoothVF_apply, abs_of_nonpos (negPeriodicOrbit_nonpos hA ω hμ t)]; ring

/-- Scaling of `cyclicFoldMu`: for `0 < A`, `cyclicFoldMu A ω = A * cyclicFoldMu 1 ω`
(`final1D.tex`). -/
theorem cyclicFoldMu_rescale {A : ℝ} (hA : 0 < A) (ω : ℝ) :
    cyclicFoldMu A ω = A * cyclicFoldMu 1 ω := by
  by_cases hω : ω = 0
  · subst hω
    have hzero : ∀ B : ℝ, cyclicFoldMu B 0 = 0 := fun B ↦ by
      rw [cyclicFoldMu_def]
      have huniv : {μ : ℝ | ∃ x : ℝ → ℝ, ODE.IsNonautPeriodicODESol (2 * Real.pi / 0)
          (nonSmoothVF (fun _ ↦ μ) (oscForcing B 0)) x} = univ := by
        ext μ; refine ⟨fun _ ↦ mem_univ μ, fun _ ↦ ⟨nonSmoothSol μ 0 B 0 0, ?_⟩⟩
        rw [ODE.isNonautPeriodicODESol_iff]
        exact ⟨fun t ↦ by simp, fun t ↦ hasDerivAt_nonSmoothSol_constMu μ B 0 0 t⟩
      rw [huniv, Real.sInf_univ]
    rw [hzero A, hzero 1, mul_zero]
  · simp only [cyclicFoldMu_def]
    let S : ℝ → Set ℝ := fun B ↦ {μ : ℝ | ∃ x : ℝ → ℝ,
      ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
        (nonSmoothVF (fun _ ↦ μ) (oscForcing B ω)) x}
    have hS1_ne : (S 1).Nonempty :=
      ⟨grazingMu 1 ω, negPeriodicOrbit (grazingMu 1 ω) 1 ω,
        isNonautPeriodicODESol_negPeriodicOrbit one_pos hω le_rfl⟩
    have hS1_lb : ∀ ν ∈ S 1, -|1| ≤ ν := fun ν ⟨_, hx⟩ ↦ by
      by_contra! hlt; exact not_periodic_of_lt_neg_abs hω hlt hx
    have hSA_eq : S A = (A * ·) '' S 1 := by
      ext μ; constructor
      · rintro ⟨x, hx⟩
        refine ⟨μ / A, ⟨fun t ↦ x t / A, (isNonautPeriodicODESol_rescale_iff hA _).mp ?_⟩,
          mul_div_cancel₀ μ hA.ne'⟩
        simpa only [mul_div_cancel₀ _ hA.ne'] using hx
      · rintro ⟨ν, ⟨y, hy⟩, rfl⟩
        exact ⟨fun t ↦ A * y t, (isNonautPeriodicODESol_rescale_iff hA y).mpr hy⟩
    change sInf (S A) = A * sInf (S 1)
    rw [hSA_eq]
    have hSA_bdd : BddBelow ((A * ·) '' S 1) := ⟨A * (-|1|), by
      rintro _ ⟨ν, hν, rfl⟩; exact mul_le_mul_of_nonneg_left (hS1_lb ν hν) hA.le⟩
    refine le_antisymm ?_ (le_csInf (hS1_ne.image _) fun _ ⟨ν, hν, hEq⟩ ↦
      hEq ▸ mul_le_mul_of_nonneg_left (csInf_le ⟨-|1|, hS1_lb⟩ hν) hA.le)
    rw [mul_comm]
    refine (div_le_iff₀ hA).mp (le_csInf hS1_ne fun ν hν ↦ ?_)
    rw [div_le_iff₀ hA, mul_comm]; exact csInf_le hSA_bdd ⟨ν, hν, rfl⟩

/-- Any trajectory starting at `x₀ ≤ negPeriodicOrbit μ A ω 0` remains below
`negPeriodicOrbit μ A ω t` (and hence `≤ 0`) for all `t ≥ 0` when `grazingMu A ω ≤ μ`. -/
theorem nonSmoothSol_le_negPeriodicOrbit {A μ ω x₀ t : ℝ} (hA : 0 < A)
    (hμ : grazingMu A ω ≤ μ) (hx₀ : x₀ ≤ negPeriodicOrbit μ A ω 0) (ht : 0 ≤ t) :
    nonSmoothSol μ 0 A ω x₀ t ≤ negPeriodicOrbit μ A ω t := by
  have horb_d : ∀ s : ℝ, HasDerivAt (negPeriodicOrbit μ A ω)
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω) s (negPeriodicOrbit μ A ω s)) s := fun s ↦ by
    refine (hasDerivAt_negPeriodicOrbit μ A ω s).congr_deriv ?_
    rw [nonSmoothVF_apply, abs_of_nonpos (negPeriodicOrbit_nonpos hA ω hμ s)]; ring
  exact ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 2)
    (F := nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (by norm_num)
    (continuous_nonSmoothSol μ 0 A ω x₀).continuousOn
    (continuous_iff_continuousAt.mpr fun s ↦ (horb_d s).continuousAt).continuousOn
    (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu μ A ω x₀ s) (fun s _ ↦ horb_d s)
    (fun s _ y₁ y₂ hy ↦ vf_lip_le μ A ω s y₁ y₂ hy) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (by simpa only [nonSmoothSol_zero_time] using hx₀) t ⟨ht, le_rfl⟩

/-- Exponential convergence identity in `S⁻`: if `nonSmoothSol μ 0 A ω x₀` stays `≤ 0` on
`[0, ∞)`, then `x(t) - negPeriodicOrbit(t) = (x₀ - negPeriodicOrbit(0)) * exp(-2 t)`. -/
theorem nonSmoothSol_sub_negPeriodicOrbit_eq_of_nonpos {μ A ω x₀ : ℝ}
    (hnonpos : ∀ t ≥ 0, nonSmoothSol μ 0 A ω x₀ t ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    nonSmoothSol μ 0 A ω x₀ t - negPeriodicOrbit μ A ω t =
      (x₀ - negPeriodicOrbit μ A ω 0) * Real.exp (-2 * t) := by
  let diff : ℝ → ℝ := fun s ↦ nonSmoothSol μ 0 A ω x₀ s - negPeriodicOrbit μ A ω s
  let g : ℝ → ℝ := fun s ↦ diff s * Real.exp (2 * s)
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
    have hsol : HasDerivAt (nonSmoothSol μ 0 A ω x₀)
        (-2 * nonSmoothSol μ 0 A ω x₀ s - μ + oscForcing A ω s) s := by
      refine (hasDerivAt_nonSmoothSol_constMu μ A ω x₀ s).congr_deriv ?_
      rw [nonSmoothVF_apply, abs_of_nonpos (hnonpos s hs.1.le)]; ring
    exact ((hsol.sub (hasDerivAt_negPeriodicOrbit μ A ω s)).mul
      (hasDerivAt_mul_exp 2 s)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hg_const : g t = g 0 := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rfl
    · by_contra hne
      have hg_cont : ContinuousOn g (Icc 0 t) :=
        (((continuous_nonSmoothSol μ 0 A ω x₀).sub (continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_negPeriodicOrbit μ A ω s).continuousAt)).mul (by fun_prop)).continuousOn
      obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope g hlt hg_cont
        (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c hc).deriv, eq_comm, div_eq_zero_iff] at hmvc
      rcases hmvc with hnum | hden
      · exact hne (sub_eq_zero.mp hnum)
      · linarith
  have hmul := congrArg (· * Real.exp (-2 * t)) hg_const
  dsimp only [g, diff] at hmul
  have hcan : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
  rwa [mul_assoc, hcan, mul_one, mul_zero, Real.exp_zero, mul_one, nonSmoothSol_zero_time] at hmul

/-- Exponential attraction of every all-negative trajectory to `negPeriodicOrbit`. -/
theorem tendsto_nonSmoothSol_sub_negPeriodicOrbit_of_nonpos {μ A ω x₀ : ℝ}
    (hnonpos : ∀ t ≥ 0, nonSmoothSol μ 0 A ω x₀ t ≤ 0) :
    Tendsto (fun t ↦ nonSmoothSol μ 0 A ω x₀ t - negPeriodicOrbit μ A ω t) atTop (𝓝 0) := by
  have hev : (fun t ↦ nonSmoothSol μ 0 A ω x₀ t - negPeriodicOrbit μ A ω t) =ᶠ[atTop]
      fun t ↦ (x₀ - negPeriodicOrbit μ A ω 0) * Real.exp (-2 * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact nonSmoothSol_sub_negPeriodicOrbit_eq_of_nonpos hnonpos ht
  refine (tendsto_congr' hev).mpr ?_
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  simpa only [neg_mul, mul_zero] using hexp.const_mul (x₀ - negPeriodicOrbit μ A ω 0)

/-- Grazing tangency (`final1D.tex`): at `μ = grazingMu A ω` and
`t_g = arctan(ω / 2) / ω`, `negPeriodicOrbit` satisfies `x(t_g) = x'(t_g) = 0` and
`x''(t_g) = -A ω² / √(4 + ω²) < 0`. -/
theorem grazing_tangency {A ω : ℝ} (hA : 0 < A) (hω : ω ≠ 0) :
    let t_g := Real.arctan (ω / 2) / ω
    let x := negPeriodicOrbit (grazingMu A ω) A ω
    x t_g = 0 ∧ deriv x t_g = 0 ∧
      deriv (deriv x) t_g = -A * ω ^ 2 / Real.sqrt (4 + ω ^ 2) ∧
      deriv (deriv x) t_g < 0 := by
  intro t_g x
  have hx_eq : x = fun t ↦ -grazingMu A ω / 2 +
      (A / Real.sqrt (4 + ω ^ 2)) * Real.cos (ω * t - Real.arctan (ω / 2)) :=
    funext (negPeriodicOrbit_eq_cos (grazingMu A ω) A ω)
  have harg : ω * t_g - Real.arctan (ω / 2) = 0 := by dsimp only [t_g]; field_simp [hω]; ring
  have hval : x t_g = 0 := by
    rw [hx_eq]; dsimp only
    rw [harg, Real.cos_zero, mul_one, grazingMu_eq_two_mul_div_sqrt]; ring
  have hderiv_fn : ∀ t : ℝ, HasDerivAt x
      (-(A * ω / Real.sqrt (4 + ω ^ 2)) * Real.sin (ω * t - Real.arctan (ω / 2))) t := fun t ↦ by
    have hm : HasDerivAt (fun s : ℝ ↦ ω * s - Real.arctan (ω / 2)) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).sub_const (Real.arctan (ω / 2))
    have hmul := (((Real.hasDerivAt_cos (ω * t - Real.arctan (ω / 2))).comp t hm).const_mul
      (A / Real.sqrt (4 + ω ^ 2))).const_add (-grazingMu A ω / 2)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv (by ring)
    simp only [Function.comp_apply, hx_eq]
  have hd_eq : deriv x = fun t ↦
      -(A * ω / Real.sqrt (4 + ω ^ 2)) * Real.sin (ω * t - Real.arctan (ω / 2)) :=
    funext fun t ↦ (hderiv_fn t).deriv
  have hd2 : HasDerivAt (deriv x)
      (-(A * ω ^ 2 / Real.sqrt (4 + ω ^ 2)) * Real.cos (ω * t_g - Real.arctan (ω / 2))) t_g := by
    have hm : HasDerivAt (fun s : ℝ ↦ ω * s - Real.arctan (ω / 2)) ω t_g := by
      simpa using ((hasDerivAt_id t_g).const_mul ω).sub_const (Real.arctan (ω / 2))
    have hsin := ((Real.hasDerivAt_sin (ω * t_g - Real.arctan (ω / 2))).comp t_g hm).const_mul
      (-(A * ω / Real.sqrt (4 + ω ^ 2)))
    refine (hsin.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv (by ring)
    simp only [Function.comp_apply, hd_eq]
  have hd2_val : deriv (deriv x) t_g = -A * ω ^ 2 / Real.sqrt (4 + ω ^ 2) := by
    rw [hd2.deriv, harg, Real.cos_zero, mul_one]; ring
  have hd2_neg : deriv (deriv x) t_g < 0 := by
    rw [hd2_val]
    have hdiv := div_pos (mul_pos hA (sq_pos_of_ne_zero hω))
      (Real.sqrt_pos.mpr (by positivity : 0 < 4 + ω ^ 2))
    linarith [show -A * ω ^ 2 / Real.sqrt (4 + ω ^ 2) =
      -(A * ω ^ 2 / Real.sqrt (4 + ω ^ 2)) by ring]
  exact ⟨hval, by rw [hd_eq]; dsimp only; rw [harg, Real.sin_zero, mul_zero], hd2_val, hd2_neg⟩

/-! ### 3. Piecewise Exact Solutions, Discrepancy in `\label{v1}`, and Compatibility System -/

/-- Exact piecewise solution in `S⁺`: `x⁺(t) = μ/2 + C⁺ exp(2(t - a/ω)) + Q⁺(t)`. -/
noncomputable def piecePos (μ A ω a Cp t : ℝ) : ℝ :=
  μ / 2 + Cp * Real.exp (2 * (t - a / ω)) + Qplus A ω t

theorem piecePos_def (μ A ω a Cp : ℝ) :
    piecePos μ A ω a Cp = fun t ↦ μ / 2 + Cp * Real.exp (2 * (t - a / ω)) + Qplus A ω t := by
  rfl

@[simp, grind =]
theorem piecePos_apply (μ A ω a Cp t : ℝ) :
    piecePos μ A ω a Cp t = μ / 2 + Cp * Real.exp (2 * (t - a / ω)) + Qplus A ω t := by rfl

/-- Exact piecewise solution in `S⁻`: `x⁻(t) = -μ/2 + C⁻ exp(-2(t - b/ω)) + Q⁻(t)`. -/
noncomputable def pieceNeg (μ A ω b Cm t : ℝ) : ℝ :=
  -μ / 2 + Cm * Real.exp (-2 * (t - b / ω)) + Qminus A ω t

theorem pieceNeg_def (μ A ω b Cm : ℝ) :
    pieceNeg μ A ω b Cm =
      fun t ↦ -μ / 2 + Cm * Real.exp (-2 * (t - b / ω)) + Qminus A ω t := by rfl

@[simp, grind =]
theorem pieceNeg_apply (μ A ω b Cm t : ℝ) :
    pieceNeg μ A ω b Cm t = -μ / 2 + Cm * Real.exp (-2 * (t - b / ω)) + Qminus A ω t := by rfl

/-- `piecePos` satisfies `x' = 2 x - μ + A cos(ω t)` everywhere. -/
theorem hasDerivAt_piecePos (μ A ω a Cp t : ℝ) :
    HasDerivAt (piecePos μ A ω a Cp) (2 * piecePos μ A ω a Cp t - μ + oscForcing A ω t) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ 2 * (s - a / ω)) 2 t := by
    simpa using ((hasDerivAt_id t).sub_const (a / ω)).const_mul 2
  have h := ((((Real.hasDerivAt_exp (2 * (t - a / ω))).comp t hm).const_mul Cp).const_add
    (μ / 2)).add (hasDerivAt_Qplus A ω t)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [piecePos_apply])).congr_deriv ?_
  simp only [piecePos_apply]; ring

/-- `pieceNeg` satisfies `x' = -2 x - μ + A cos(ω t)` everywhere. -/
theorem hasDerivAt_pieceNeg (μ A ω b Cm t : ℝ) :
    HasDerivAt (pieceNeg μ A ω b Cm) (-2 * pieceNeg μ A ω b Cm t - μ + oscForcing A ω t) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ -2 * (s - b / ω)) (-2) t := by
    simpa using ((hasDerivAt_id t).sub_const (b / ω)).const_mul (-2)
  have h := ((((Real.hasDerivAt_exp (-2 * (t - b / ω))).comp t hm).const_mul Cm).const_add
    (-μ / 2)).add (hasDerivAt_Qminus A ω t)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [pieceNeg_apply])).congr_deriv ?_
  simp only [pieceNeg_apply]; ring

/-- On `S⁺` (`0 ≤ piecePos`), `piecePos` solves the non-smooth ODE. -/
theorem isNonautODESolOn_piecePos {μ A ω a Cp : ℝ} {S : Set ℝ}
    (hnonneg : ∀ t ∈ S, 0 ≤ piecePos μ A ω a Cp t) :
    ODE.IsNonautODESolOn (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (piecePos μ A ω a Cp) S :=
  fun t ht ↦ ((hasDerivAt_piecePos μ A ω a Cp t).congr_deriv
    (by rw [nonSmoothVF_apply, abs_of_nonneg (hnonneg t ht)])).hasDerivWithinAt

/-- On `S⁻` (`pieceNeg ≤ 0`), `pieceNeg` solves the non-smooth ODE. -/
theorem isNonautODESolOn_pieceNeg {μ A ω b Cm : ℝ} {S : Set ℝ}
    (hnonpos : ∀ t ∈ S, pieceNeg μ A ω b Cm t ≤ 0) :
    ODE.IsNonautODESolOn (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (pieceNeg μ A ω b Cm) S :=
  fun t ht ↦ ((hasDerivAt_pieceNeg μ A ω b Cm t).congr_deriv
    (by rw [nonSmoothVF_apply, abs_of_nonpos (hnonpos t ht)]; ring)).hasDerivWithinAt

/-- Misprinted negative-region formula from `final1D.tex`, `\label{v1}` (line 380) with positive
exponential `+2(t - b/ω)`. -/
noncomputable def pieceNegV1 (μ A ω b Cm t : ℝ) : ℝ :=
  -μ / 2 + Cm * Real.exp (2 * (t - b / ω)) + Qminus A ω t

theorem pieceNegV1_def (μ A ω b Cm : ℝ) :
    pieceNegV1 μ A ω b Cm =
      fun t ↦ -μ / 2 + Cm * Real.exp (2 * (t - b / ω)) + Qminus A ω t := by rfl

@[simp, grind =]
theorem pieceNegV1_apply (μ A ω b Cm t : ℝ) :
    pieceNegV1 μ A ω b Cm t = -μ / 2 + Cm * Real.exp (2 * (t - b / ω)) + Qminus A ω t := by rfl

/-- Exact derivative of the `\label{v1}` formula, showing the spurious defect
`4 * Cm * exp(2 * (t - b / ω))`. -/
theorem hasDerivAt_pieceNegV1 (μ A ω b Cm t : ℝ) :
    HasDerivAt (pieceNegV1 μ A ω b Cm)
      (-2 * pieceNegV1 μ A ω b Cm t - μ + oscForcing A ω t +
        4 * Cm * Real.exp (2 * (t - b / ω))) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ 2 * (s - b / ω)) 2 t := by
    simpa using ((hasDerivAt_id t).sub_const (b / ω)).const_mul 2
  have h := ((((Real.hasDerivAt_exp (2 * (t - b / ω))).comp t hm).const_mul Cm).const_add
    (-μ / 2)).add (hasDerivAt_Qminus A ω t)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [pieceNegV1_apply])).congr_deriv ?_
  simp only [pieceNegV1_apply]; ring

/-- The `\label{v1}` formula solves `x' = -2 x - μ + A cos(ω t)` if and only if `C⁻ = 0`. -/
theorem deriv_pieceNegV1_eq_iff (μ A ω b Cm t : ℝ) :
    deriv (pieceNegV1 μ A ω b Cm) t = -2 * pieceNegV1 μ A ω b Cm t - μ + oscForcing A ω t ↔
      Cm = 0 := by
  rw [(hasDerivAt_pieceNegV1 μ A ω b Cm t).deriv]
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linarith : 4 * (Cm * Real.exp (2 * (t - b / ω))) = 0) with h4 | hce
    · norm_num at h4
    · exact (mul_eq_zero.mp hce).resolve_right (Real.exp_ne_zero _)
  · rintro rfl; ring

/-- Source discrepancy disproof for `final1D.tex` (`\label{v1}`, line 380): with
`μ = 3, A = 1, ω = 1, C⁻ = 1, b = 0, t = 0`, the point lies strictly inside `S⁻` (`x(0) < 0`) yet
fails both `x' = -2x - μ + A cos(ω t)` and the non-smooth ODE. -/
theorem v1_positive_exponent_counterexample :
    let x := pieceNegV1 3 1 1 0 1
    x 0 < 0 ∧
      deriv x 0 ≠ -2 * x 0 - 3 + oscForcing 1 1 0 ∧
      deriv x 0 ≠ nonSmoothVF (fun _ ↦ 3) (oscForcing 1 1) 0 (x 0) := by
  intro x
  have hx0 : x 0 = -1 / 10 := by simp [x]; norm_num
  have hd0 : deriv x 0 = 11 / 5 := by
    rw [(hasDerivAt_pieceNegV1 3 1 1 0 1 0).deriv]; simp; norm_num
  refine ⟨by rw [hx0]; norm_num, ?_, ?_⟩
  · rw [hx0, hd0, oscForcing_apply, mul_zero, Real.cos_zero]; norm_num
  · rw [hx0, hd0, nonSmoothVF_apply, oscForcing_apply, mul_zero, Real.cos_zero]; norm_num

/-- Equivalence between the boundary compatibility conditions (`final1D.tex`) and
the algebraic system (`\label{7}`–`\label{10}`). -/
theorem compatibility_iff_algebraic_system {μ A ω a b Cp Cm : ℝ} (hω : ω ≠ 0) :
    (piecePos μ A ω a Cp (a / ω) = 0 ∧
      piecePos μ A ω a Cp (b / ω) = 0 ∧
      pieceNeg μ A ω b Cm (b / ω) = 0 ∧
      pieceNeg μ A ω b Cm (a / ω + 2 * Real.pi / ω) = 0) ↔
    (μ / 2 + Cp + Qplus A ω (a / ω) = 0 ∧
      μ / 2 + Cp * Real.exp (2 * (b - a) / ω) + Qplus A ω (b / ω) = 0 ∧
      -μ / 2 + Cm + Qminus A ω (b / ω) = 0 ∧
      -μ / 2 + Cm * Real.exp (-2 * (2 * Real.pi + a - b) / ω) + Qminus A ω (a / ω) = 0) := by
  have h1 : 2 * (a / ω - a / ω) = 0 := by ring
  have h2 : 2 * (b / ω - a / ω) = 2 * (b - a) / ω := by ring
  have h3 : -2 * (b / ω - b / ω) = 0 := by ring
  have h4 : -2 * (a / ω + 2 * Real.pi / ω - b / ω) = -2 * (2 * Real.pi + a - b) / ω := by ring
  have hQ : Qminus A ω (a / ω + 2 * Real.pi / ω) = Qminus A ω (a / ω) :=
    periodic_Qminus A hω (a / ω)
  simp only [piecePos_apply, pieceNeg_apply, h1, h2, h3, h4, hQ, Real.exp_zero, mul_one]

/-- Algebraic verification of `\label{7}`–`\label{10}` for the symmetric orbit at `a = 0, b = π`
when `μ = (4 A / (4 + ω²)) cosh(π / ω) / sinh(π / ω)`. -/
theorem symmetric_algebraic_system_sol {A ω : ℝ} (hω : 0 < ω) :
    let μ := (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω)
    let Cp := 2 * A / (4 + ω ^ 2) - μ / 2
    let Cm := μ / 2 + 2 * A / (4 + ω ^ 2)
    piecePos μ A ω 0 Cp 0 = 0 ∧
      piecePos μ A ω 0 Cp (Real.pi / ω) = 0 ∧
      pieceNeg μ A ω Real.pi Cm (Real.pi / ω) = 0 ∧
      pieceNeg μ A ω Real.pi Cm (2 * Real.pi / ω) = 0 := by
  intro μ Cp Cm
  set u : ℝ := Real.pi / ω
  have h4ω : 4 + ω ^ 2 ≠ 0 := by positivity
  have hexp_ne : Real.exp (2 * u) - 1 ≠ 0 := by
    have : 1 < Real.exp (2 * u) :=
      Real.one_lt_exp_iff.mpr (mul_pos two_pos (div_pos Real.pi_pos hω))
    linarith
  have hmu_exp : μ = (4 * A / (4 + ω ^ 2)) * (Real.exp (2 * u) + 1) / (Real.exp (2 * u) - 1) := by
    dsimp only [μ]; rw [Real.cosh_eq, Real.sinh_eq]
    rw [show Real.exp u + Real.exp (-u) = (Real.exp (2 * u) + 1) * Real.exp (-u) by
        rw [add_mul, ← Real.exp_add, show 2 * u + -u = u by ring, one_mul],
      show Real.exp u - Real.exp (-u) = (Real.exp (2 * u) - 1) * Real.exp (-u) by
        rw [sub_mul, ← Real.exp_add, show 2 * u + -u = u by ring, one_mul]]
    field_simp [h4ω, hexp_ne, Real.exp_ne_zero (-u)]
  have hQ0p : Qplus A ω 0 = -2 * A / (4 + ω ^ 2) := by
    simp only [Qplus_apply, mul_zero, Real.sin_zero, Real.cos_zero]; ring
  have hQpip : Qplus A ω u = 2 * A / (4 + ω ^ 2) := by
    simp only [Qplus_apply, u]; rw [mul_div_cancel₀ _ hω.ne', Real.sin_pi, Real.cos_pi]; ring
  have hQpim : Qminus A ω u = -2 * A / (4 + ω ^ 2) := by
    simp only [Qminus_apply, u]; rw [mul_div_cancel₀ _ hω.ne', Real.sin_pi, Real.cos_pi]; ring
  have hQ2pim : Qminus A ω (2 * Real.pi / ω) = 2 * A / (4 + ω ^ 2) := by
    simp only [Qminus_apply]; rw [mul_div_cancel₀ _ hω.ne', Real.sin_two_pi, Real.cos_two_pi]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [piecePos_apply, zero_div, sub_zero, mul_zero, Real.exp_zero, mul_one, hQ0p]
    dsimp only [Cp]; ring
  · simp only [piecePos_apply, zero_div, sub_zero]
    rw [hQpip]; dsimp only [Cp]; rw [hmu_exp]
    field_simp [h4ω, hexp_ne]; ring
  · simp only [pieceNeg_apply]
    rw [show -2 * (Real.pi / ω - Real.pi / ω) = 0 by ring, Real.exp_zero, mul_one]
    rw [show Qminus A ω (Real.pi / ω) = Qminus A ω u from rfl, hQpim]; dsimp only [Cm]; ring
  · simp only [pieceNeg_apply, hQ2pim,
      show -2 * (2 * Real.pi / ω - Real.pi / ω) = -(2 * u) by dsimp only [u]; ring, Real.exp_neg]
    dsimp only [Cm]; rw [hmu_exp]; field_simp [h4ω, hexp_ne, Real.exp_ne_zero (2 * u)]; ring

private lemma symmetric_mu_lt_grazingMu {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω) <
      grazingMu A ω := by
  have hu_pos : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  have hsinh_pos : 0 < Real.sinh (Real.pi / ω) := Real.sinh_pos_iff.mpr hu_pos
  have h4ω : 0 < 4 + ω ^ 2 := by positivity
  have hu_lt_sinh : Real.pi / ω < Real.sinh (Real.pi / ω) := by
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope Real.sinh hu_pos Real.continuous_sinh.continuousOn
      (fun s _ ↦ (Real.hasDerivAt_sinh s).differentiableAt.differentiableWithinAt)
    rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero] at hmv
    have hcosh_gt : 1 < Real.cosh c := by
      have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc.1
      have hsq : 1 < Real.cosh c ^ 2 := by rw [Real.cosh_sq']; nlinarith [sq_pos_of_pos hsc]
      nlinarith [Real.cosh_pos c]
    exact (one_lt_div hu_pos).mp (hmv ▸ hcosh_gt)
  have hpi_gt_2 : 2 < Real.pi := by
    have hsin : Real.sin (Real.pi / 6) < Real.pi / 6 := Real.sin_lt (by positivity)
    rw [Real.sin_pi_div_six] at hsin; linarith
  have h2_lt_ωsinh : 2 < ω * Real.sinh (Real.pi / ω) := by
    have h1 := mul_lt_mul' hpi_gt_2.le hu_lt_sinh hu_pos.le Real.pi_pos
    have hm := mul_lt_mul_of_pos_left h1 hω
    have hl : ω * (2 * (Real.pi / ω)) = Real.pi * 2 := by field_simp [hω.ne']
    have hr : ω * (Real.pi * Real.sinh (Real.pi / ω)) =
        Real.pi * (ω * Real.sinh (Real.pi / ω)) := by ring
    exact lt_of_mul_lt_mul_left (by linarith) Real.pi_pos.le
  have hcosh_sq : 4 * Real.cosh (Real.pi / ω) ^ 2 <
      (4 + ω ^ 2) * Real.sinh (Real.pi / ω) ^ 2 := by
    rw [Real.cosh_sq']; nlinarith [show 4 < (ω * Real.sinh (Real.pi / ω)) ^ 2 by nlinarith]
  have h2cosh : 2 * Real.cosh (Real.pi / ω) <
      Real.sqrt (4 + ω ^ 2) * Real.sinh (Real.pi / ω) := by
    have hsq_lt : (2 * Real.cosh (Real.pi / ω)) ^ 2 <
        (Real.sqrt (4 + ω ^ 2) * Real.sinh (Real.pi / ω)) ^ 2 := by
      calc (2 * Real.cosh (Real.pi / ω)) ^ 2 = 4 * Real.cosh (Real.pi / ω) ^ 2 := by ring
        _ < (4 + ω ^ 2) * Real.sinh (Real.pi / ω) ^ 2 := hcosh_sq
        _ = (Real.sqrt (4 + ω ^ 2) * Real.sinh (Real.pi / ω)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h4ω.le]
    have h_abs := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos (mul_pos two_pos (Real.cosh_pos _)),
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr h4ω) hsinh_pos)] at h_abs
  rw [grazingMu_eq_two_mul_div_sqrt, div_lt_div_iff₀ hsinh_pos (Real.sqrt_pos.mpr h4ω)]
  have hsqrt_ne : Real.sqrt (4 + ω ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h4ω).ne'
  calc 4 * A / (4 + ω ^ 2) * Real.cosh (Real.pi / ω) * Real.sqrt (4 + ω ^ 2)
      = (A / Real.sqrt (4 + ω ^ 2)) * (2 * (2 * Real.cosh (Real.pi / ω))) := by
          field_simp [hsqrt_ne]; rw [Real.sq_sqrt h4ω.le]; ring
    _ < (A / Real.sqrt (4 + ω ^ 2)) * (2 * (Real.sqrt (4 + ω ^ 2) * Real.sinh (Real.pi / ω))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2cosh zero_lt_two)
            (div_pos hA (Real.sqrt_pos.mpr h4ω))
    _ = 2 * A * Real.sinh (Real.pi / ω) := by field_simp [hsqrt_ne]

/-- Strict positivity of the upper piece `x⁺ > 0` on `(0, π / ω)` for the symmetric orbit. -/
theorem symmetric_piecePos_pos {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    let μ := (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω)
    let Cp := 2 * A / (4 + ω ^ 2) - μ / 2
    ∀ t ∈ Ioo 0 (Real.pi / ω), 0 < piecePos μ A ω 0 Cp t := by
  intro μ Cp t ht
  have hsys := symmetric_algebraic_system_sol (A := A) hω
  set x : ℝ → ℝ := piecePos μ A ω 0 Cp
  have hcont : Continuous x :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_piecePos μ A ω 0 Cp s).continuousAt
  have hT : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  by_contra! hnonpos
  have hmin_exists : ∃ t_m ∈ Ioo 0 (Real.pi / ω), IsMinOn x (Icc 0 (Real.pi / ω)) t_m := by
    obtain ⟨m, hmI, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT.le⟩ hcont.continuousOn
    rcases lt_or_eq_of_le (hm_min ⟨ht.1.le, ht.2.le⟩) with hneg | _
    · have hxm_neg : x m < 0 := hneg.trans_le hnonpos
      exact ⟨m, ⟨lt_of_le_of_ne hmI.1 (fun h ↦ by subst h; linarith [hsys.1]),
        lt_of_le_of_ne hmI.2 (fun h ↦ by subst h; linarith [hsys.2.1])⟩, hm_min⟩
    · have hxt_le : x t ≤ x m := by linarith [hnonpos, hm_min ⟨le_rfl, hT.le⟩, hsys.1]
      exact ⟨t, ht, fun s hs ↦ hxt_le.trans (hm_min hs)⟩
  obtain ⟨t_m, htm_Ioo, htm_min⟩ := hmin_exists
  have hdx_zero : deriv x t_m = 0 :=
    (htm_min.isLocalMin (Icc_mem_nhds htm_Ioo.1 htm_Ioo.2)).deriv_eq_zero
  let v : ℝ → ℝ := fun s ↦ 2 * x s - μ + oscForcing A ω s
  have hv_eq : ∀ s : ℝ, deriv x s = v s := fun s ↦ (hasDerivAt_piecePos μ A ω 0 Cp s).deriv
  have hv_m : v t_m = 0 := by rw [← hv_eq, hdx_zero]
  have hv_deriv : HasDerivAt v (2 * v t_m - A * ω * Real.sin (ω * t_m)) t_m := by
    have hcos_d : HasDerivAt (oscForcing A ω) (-A * ω * Real.sin (ω * t_m)) t_m :=
      (((hasDerivAt_mul_cos ω t_m).const_mul A).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [oscForcing_apply])).congr_deriv (by ring)
    exact ((((hasDerivAt_piecePos μ A ω 0 Cp t_m).const_mul 2).sub_const μ).add
      hcos_d).congr_deriv (by ring)
  have hsin_pos : 0 < Real.sin (ω * t_m) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω htm_Ioo.1)
      (by nlinarith [mul_lt_mul_of_pos_left htm_Ioo.2 hω, mul_div_cancel₀ Real.pi hω.ne'])
  have hdv_neg : 2 * v t_m - A * ω * Real.sin (ω * t_m) < 0 := by
    rw [hv_m, mul_zero, zero_sub]; have hAω := mul_pos hA hω; nlinarith
  have hev : ∀ᶠ r in 𝓝[>] t_m, slope v t_m r < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hv_deriv).mono_left
      (nhdsWithin_mono (s := Ioi t_m) t_m fun _ hs ↦ ne_of_gt (Set.mem_Ioi.mp hs))).eventually
      (gt_mem_nhds hdv_neg)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let s : ℝ := min (t_m + δ / 2) (Real.pi / ω)
  have hs_gt : t_m < s := lt_min (by linarith) htm_Ioo.2
  obtain ⟨c, hc, hmvc⟩ := exists_deriv_eq_slope x hs_gt hcont.continuousOn
    (fun r _ ↦ (hasDerivAt_piecePos μ A ω 0 Cp r).differentiableAt.differentiableWithinAt)
  have hdist : dist c t_m < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    linarith [hc.2, min_le_left (t_m + δ / 2) (Real.pi / ω)]
  have hslope_c : slope v t_m c < 0 := hball ⟨hdist, mem_Ioi.mpr hc.1⟩
  rw [slope_def_field, hv_m, sub_zero, div_lt_iff₀ (sub_pos.mpr hc.1), zero_mul] at hslope_c
  have hdx_c : deriv x c < 0 := by rw [hv_eq]; exact hslope_c
  rw [hmvc, div_lt_iff₀ (sub_pos.mpr hs_gt), zero_mul] at hdx_c
  linarith [show x t_m ≤ x s from htm_min ⟨(htm_Ioo.1.trans hs_gt).le, min_le_right _ _⟩]

/-- Strict negativity of the lower piece `x⁻ < 0` on `(π / ω, 2π / ω)` for the symmetric orbit. -/
theorem symmetric_pieceNeg_neg {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    let μ := (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω)
    let Cm := μ / 2 + 2 * A / (4 + ω ^ 2)
    ∀ t ∈ Ioo (Real.pi / ω) (2 * Real.pi / ω), pieceNeg μ A ω Real.pi Cm t < 0 := by
  intro μ Cm t ht
  let Cp : ℝ := 2 * A / (4 + ω ^ 2) - μ / 2
  have hsys := symmetric_algebraic_system_sol (A := A) hω
  let f₁ : ℝ → ℝ := fun s ↦ -piecePos μ A ω 0 Cp (2 * Real.pi / ω - s)
  let f₂ : ℝ → ℝ := pieceNeg μ A ω Real.pi Cm
  have hf₁_d : ∀ s : ℝ, HasDerivAt f₁ (-2 * f₁ s - μ + oscForcing A ω s) s := fun s ↦ by
    have hm : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi / ω - r) (-1) s :=
      ((hasDerivAt_const s (2 * Real.pi / ω)).sub (hasDerivAt_id s)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    refine ((hasDerivAt_piecePos μ A ω 0 Cp (2 * Real.pi / ω - s)).comp s hm).neg
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    have hcos : oscForcing A ω (2 * Real.pi / ω - s) = oscForcing A ω s := by
      simp only [oscForcing_apply]
      rw [show ω * (2 * Real.pi / ω - s) = 2 * Real.pi - ω * s by field_simp [hω.ne'],
        Real.cos_two_pi_sub]
    dsimp only [f₁]; linarith [hcos]
  have hsym_eq : f₁ t = f₂ t := by
    let g : ℝ → ℝ := fun r ↦ (f₁ r - f₂ r) * Real.exp (2 * r)
    have hg_d : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦
      (((hf₁_d r).sub (hasDerivAt_pieceNeg μ A ω Real.pi Cm r)).mul
        (hasDerivAt_mul_exp 2 r)).congr_deriv (by simp only [Pi.sub_apply]; ring)
    have hg_const := is_const_of_deriv_eq_zero (fun r ↦ (hg_d r).differentiableAt)
      (fun r ↦ (hg_d r).deriv) t (Real.pi / ω)
    have hpi0 : g (Real.pi / ω) = 0 := by
      dsimp only [g, f₁, f₂]
      rw [show 2 * Real.pi / ω - Real.pi / ω = Real.pi / ω by ring, hsys.2.1, hsys.2.2.1]; ring
    rw [hpi0] at hg_const
    linarith [(mul_eq_zero.mp hg_const).resolve_right (Real.exp_ne_zero _)]
  have h2pi : 2 * Real.pi / ω = Real.pi / ω + Real.pi / ω := by ring
  have hpos := symmetric_piecePos_pos hA hω (2 * Real.pi / ω - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp only [f₁, f₂] at hsym_eq; linarith

/-- Explicit symmetric `(2π / ω)`-periodic solution at `a = 0, b = π` when
`μ = (4 A / (4 + ω²)) cosh(π / ω) / sinh(π / ω)` (`0 < A, 0 < ω`). -/
theorem symmetric_periodic_sol_at_cf {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    let μ := (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω)
    nonSmoothSol μ 0 A ω 0 (2 * Real.pi / ω) = 0 ∧
      ODE.IsNonautPeriodicODESol (2 * Real.pi / ω)
        (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (nonSmoothSol μ 0 A ω 0) ∧
      (∀ t ∈ Ioo 0 (Real.pi / ω), 0 < nonSmoothSol μ 0 A ω 0 t) ∧
      (∀ t ∈ Ioo (Real.pi / ω) (2 * Real.pi / ω), nonSmoothSol μ 0 A ω 0 t < 0) := by
  intro μ
  let Cp : ℝ := 2 * A / (4 + ω ^ 2) - μ / 2
  let Cm : ℝ := μ / 2 + 2 * A / (4 + ω ^ 2)
  let T : ℝ := 2 * Real.pi / ω
  let T₂ : ℝ := Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  have hT₂_pos : 0 < T₂ := div_pos Real.pi_pos hω
  have hT₂_lt : T₂ < T := by
    have h2 : T = T₂ + T₂ := by dsimp only [T, T₂]; ring
    linarith
  have hsys := symmetric_algebraic_system_sol (A := A) hω
  let γ : ℝ → ℝ := fun t ↦ if t ≤ T₂ then piecePos μ A ω 0 Cp t else pieceNeg μ A ω Real.pi Cm t
  have hγ_T₂ : piecePos μ A ω 0 Cp T₂ = pieceNeg μ A ω Real.pi Cm T₂ := by rw [hsys.2.1, hsys.2.2.1]
  have hγ_cont : Continuous γ :=
    Continuous.if_le (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_piecePos μ A ω 0 Cp s).continuousAt)
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_pieceNeg μ A ω Real.pi Cm s).continuousAt)
      continuous_id continuous_const fun t ht ↦ by rw [ht]; exact hγ_T₂
  have hγ0 : γ 0 = 0 := by
    dsimp only [γ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hT₂_pos.le h]; exact hsys.1
  have hγT : γ T = 0 := by
    dsimp only [γ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hT₂_lt.not_ge]; exact hsys.2.2.2
  have hγ_pos_Ioo := symmetric_piecePos_pos hA hω
  have hγ_neg_Ioo := symmetric_pieceNeg_neg hA hω
  have hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ
      (nonSmoothVF (driftParam μ 0) (oscForcing A ω) t (γ t)) (Icc 0 T) t := by
    intro t ht
    rw [nonSmoothVF_apply, driftParam_apply, zero_mul, sub_zero]
    rcases lt_trichotomy t T₂ with hlt | rfl | hgt
    · have hev : γ =ᶠ[𝓝 t] piecePos μ A ω 0 Cp :=
        Filter.mem_of_superset (Iio_mem_nhds hlt) fun _ hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hs) h
      have hnn : 0 ≤ piecePos μ A ω 0 Cp t :=
        ht.1.eq_or_lt.elim (fun h ↦ h ▸ hsys.1.ge) fun ht0 ↦ (hγ_pos_Ioo t ⟨ht0, hlt⟩).le
      have hγt : γ t = piecePos μ A ω 0 Cp t := ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
      exact (((hasDerivAt_piecePos μ A ω 0 Cp t).congr_deriv
        (by rw [hγt, abs_of_nonneg hnn])).congr_of_eventuallyEq hev).hasDerivWithinAt
    · have hγT₂ : γ T₂ = 0 := by
        dsimp only [γ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact hsys.2.1
      have hleft : HasDerivWithinAt γ (2 * |γ T₂| - μ + oscForcing A ω T₂) (Iic T₂) T₂ :=
        ((hasDerivAt_piecePos μ A ω 0 Cp T₂).congr_deriv (by
          rw [hsys.2.1, hγT₂, abs_zero, mul_zero, zero_sub])).hasDerivWithinAt.congr
          (fun _ hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
          (by rw [hγT₂, hsys.2.1])
      have hright : HasDerivWithinAt γ (2 * |γ T₂| - μ + oscForcing A ω T₂) (Ici T₂) T₂ :=
        ((hasDerivAt_pieceNeg μ A ω Real.pi Cm T₂).congr_deriv (by
          rw [hsys.2.2.1, hγT₂, abs_zero]; ring)).hasDerivWithinAt.congr
          (fun s hs ↦ (mem_Ici.mp hs).eq_or_lt.elim
            (fun h ↦ h ▸ by
              dsimp only [γ]
              rw [ite_eq_left_iff.mpr fun h1 ↦ absurd le_rfl h1]
              exact hγ_T₂)
            (fun h ↦ by dsimp only [γ]; rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h.not_ge]))
          (by rw [hγT₂, hsys.2.2.1])
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion.hasDerivWithinAt
    · have hev : γ =ᶠ[𝓝 t] pieceNeg μ A ω Real.pi Cm :=
        Filter.mem_of_superset (Ioi_mem_nhds hgt) fun _ hs ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs)
      have hnp : pieceNeg μ A ω Real.pi Cm t ≤ 0 :=
        ht.2.eq_or_lt.elim (fun h ↦ h ▸ hsys.2.2.2.le) fun htT ↦ (hγ_neg_Ioo t ⟨hgt, htT⟩).le
      have hγt : γ t = pieceNeg μ A ω Real.pi Cm t :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge
      exact (((hasDerivAt_pieceNeg μ A ω Real.pi Cm t).congr_deriv
        (by rw [hγt, abs_of_nonpos hnp]; ring)).congr_of_eventuallyEq hev).hasDerivWithinAt
  have heqOn := eqOn_nonSmoothSol_of_hasDerivWithinAt hT_pos.le hγ_cont.continuousOn hγ0 hγ_deriv
  have hsolT : nonSmoothSol μ 0 A ω 0 T = 0 := by rw [← heqOn ⟨hT_pos.le, le_rfl⟩, hγT]
  have hper_sol : ODE.IsNonautPeriodicODESol T
      (nonSmoothVF (fun _ ↦ μ) (oscForcing A ω)) (nonSmoothSol μ 0 A ω 0) := by
    rw [ODE.isNonautPeriodicODESol_iff]
    refine ⟨fun t ↦ eq_nonSmoothSol_of_hasDerivAt (x₀ := 0)
        (γ := fun r ↦ nonSmoothSol μ 0 A ω 0 (r + T))
        (show nonSmoothSol μ 0 A ω 0 (0 + T) = 0 by simpa only [zero_add] using hsolT)
        (fun s ↦ ?_) t, fun t ↦ hasDerivAt_nonSmoothSol_constMu μ A ω 0 t⟩
    have hm : HasDerivAt (fun r : ℝ ↦ r + T) 1 s := by
      simpa using (hasDerivAt_id s).add_const T
    have hd := (hasDerivAt_nonSmoothSol μ 0 A ω 0 (s + T)).comp s hm
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [nonSmoothVF_apply, driftParam_apply, zero_mul, sub_zero, mul_one]
    rw [periodic_oscForcing A hω.ne' s]
  refine ⟨hsolT, hper_sol, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← heqOn ⟨ht.1.le, ht.2.le.trans hT₂_lt.le⟩]
    dsimp only [γ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h]; exact hγ_pos_Ioo t ht
  · rw [← heqOn ⟨hT₂_pos.le.trans ht.1.le, ht.2.le⟩]
    dsimp only [γ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.not_ge]; exact hγ_neg_Ioo t ht


end Papers.arxiv_2305_09902
