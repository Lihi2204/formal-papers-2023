module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Regularisation of Neural Networks (`arXiv:2303.11617`, Section 3)

Formalization of Section 3 (*Regularisation of neural networks*) of Alexandre Magueresse and
Santiago Badia, *"Adaptive quadratures for nonlinear approximation of low-dimensional PDEs using
smooth neural networks"* (`arXiv:2303.11617`).

1. **Section 3.1**: 1D Nitsche Poisson ReLU example `nitsche1DBilinear`, `nitsche1DLinearReLU`,
   `nitsche1DEnergy` for $u(x) = \mathrm{ReLU}(x + c)$ on $[-1, 1]$: piecewise energy formula,
   discontinuity at $-1$, monotonicity for $\beta > 0$, kinks $\mp 1/2$ and non-differentiability
   at $0$, global minimum at $0$ for $\beta > 1$, and sharpness for $\beta \le 1$.
2. **Section 3.2**: Three smooth regularisations of ReLU (`reluSmoothSqrt` /
   $\mathrm{ReLU}_\varepsilon$, `reluSmoothLogCosh`, `reluSmoothErf`), 1st and 2nd derivatives,
   properties (i)–(iv) (`ContDiff ℝ ⊤`, `ConvexOn`, `StrictMono`, `ρ ε x - ρ ε (-x) = x`,
   `relu x < ρ ε x`, `ρ ε 0 = ε`, `⨆ x, |relu x - ρ ε x| = ε`,
   `eLpNorm (relu - ρ ε) ⊤ volume = ENNReal.ofReal ε`), and `ANN.contDiff_realize`.

## Main declarations

- **Section 3.1**: `nitscheReLUSol`, `reluRightDeriv`, `hasDerivWithinAt_relu_Ici`,
  `nitscheReLUSolDeriv`, `hasDerivWithinAt_nitscheReLUSol_Ici`, `nitsche1DBilinear`,
  `nitsche1DLinearReLU`, `nitsche1DEnergy`, `nitsche1DEnergy_eq_of_lt_neg_one`,
  `nitsche1DEnergy_eq_of_mem_Icc`, `nitsche1DEnergy_eq_of_one_lt`,
  `not_continuousAt_nitsche1DEnergy_neg_one`, `strictAntiOn_nitsche1DEnergy_Icc`,
  `strictMonoOn_nitsche1DEnergy_Ici`, `hasDerivWithinAt_nitsche1DEnergy_Iic_zero`,
  `hasDerivWithinAt_nitsche1DEnergy_Ici_zero`, `not_differentiableAt_nitsche1DEnergy_zero`,
  `isMinOn_nitsche1DEnergy_zero`, `nitsche1DEnergy_neg_two_le_zero`,
  `not_isMinOn_nitsche1DEnergy_zero`.
- **Section 3.2**: `reluSmoothSqrt`, `reluSmoothLogCosh`, `reluSmoothErf`, derivatives,
  properties (i)–(iv), and `contDiff_realize_*` theorems.

## Source correspondence

From `src/3.regularisation.tex`:
Subsection 3.1 corresponds to `nitscheReLUSol`, `reluRightDeriv`, `nitscheReLUSolDeriv`,
`nitsche1DBilinear`, `nitsche1DLinearReLU`, `nitsche1DEnergy`, and their piecewise,
discontinuity, monotonicity, kink, and minimality theorems. Subsection 3.2 corresponds to
`reluSmoothSqrt`, `reluSmoothLogCosh`,
`reluSmoothErf`, their `hasDerivAt_*`, `hasDerivAt_deriv_*`, `contDiff_*`, `convexOn_*`,
`strictMono_*`, `*_sub_neg`, `relu_lt_*`, `*_zero`, `abs_relu_sub_*_le`,
`iSup_abs_relu_sub_*`, `eLpNorm_relu_sub_*`, and `contDiff_realize_*` theorems.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open MeasureTheory Filter Set Real
open scoped Topology

/-! ### Section 3.1: Limitations of CPWL Activation Functions -/

section NitscheExample

/-- One-layer translated ReLU ansatz `u(x) = ReLU(x + c)` on `ℝ`. -/
def nitscheReLUSol (c x : ℝ) : ℝ := NeuralNetwork.relu (x + c)

lemma nitscheReLUSol_def (c x : ℝ) : nitscheReLUSol c x = NeuralNetwork.relu (x + c) := rfl

@[simp, grind =]
lemma nitscheReLUSol_apply (c x : ℝ) : nitscheReLUSol c x = NeuralNetwork.relu (x + c) := rfl

/-- Right-hand derivative `x ↦ 1` for `0 ≤ x` and `0` for `x < 0` of `NeuralNetwork.relu`. -/
def reluRightDeriv (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

lemma reluRightDeriv_def (x : ℝ) : reluRightDeriv x = if 0 ≤ x then 1 else 0 := rfl

@[simp, grind =]
lemma reluRightDeriv_of_nonneg {x : ℝ} (hx : 0 ≤ x) : reluRightDeriv x = 1 := by
  simp [reluRightDeriv, hx]

@[simp, grind =]
lemma reluRightDeriv_of_neg {x : ℝ} (hx : x < 0) : reluRightDeriv x = 0 := by
  simp [reluRightDeriv, hx]

/-- `reluRightDeriv x` is the right-hand derivative of `NeuralNetwork.relu` at every `x : ℝ`. -/
theorem hasDerivWithinAt_relu_Ici (x : ℝ) :
    HasDerivWithinAt NeuralNetwork.relu (reluRightDeriv x) (Set.Ici x) x := by
  by_cases hx : 0 ≤ x
  · rw [reluRightDeriv_of_nonneg hx]
    exact (hasDerivWithinAt_id x (Set.Ici x)).congr
      (fun y hy ↦ NeuralNetwork.relu_eq_self_of_nonneg (hx.trans hy))
      (NeuralNetwork.relu_eq_self_of_nonneg hx)
  · have hx' : x < 0 := not_le.mp hx
    rw [reluRightDeriv_of_neg hx']
    refine (hasDerivWithinAt_const x (Set.Ici x) (0 : ℝ)).congr_of_eventuallyEq ?_
      (NeuralNetwork.relu_eq_zero_of_nonpos hx'.le)
    exact Filter.eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hx'))
      fun y hy ↦ NeuralNetwork.relu_eq_zero_of_nonpos (Set.mem_Iio.mp hy).le

/-- Right-hand spatial derivative `x ↦ reluRightDeriv (x + c)` of `nitscheReLUSol c`. -/
def nitscheReLUSolDeriv (c x : ℝ) : ℝ := reluRightDeriv (x + c)

lemma nitscheReLUSolDeriv_def (c x : ℝ) :
    nitscheReLUSolDeriv c x = reluRightDeriv (x + c) := rfl

@[simp, grind =]
lemma nitscheReLUSolDeriv_apply (c x : ℝ) :
    nitscheReLUSolDeriv c x = reluRightDeriv (x + c) := rfl

/-- `nitscheReLUSolDeriv c x` is the right-hand derivative of `nitscheReLUSol c` at `x`. -/
theorem hasDerivWithinAt_nitscheReLUSol_Ici (c x : ℝ) :
    HasDerivWithinAt (nitscheReLUSol c) (nitscheReLUSolDeriv c x) (Set.Ici x) x := by
  have hcomp := (hasDerivWithinAt_relu_Ici (x + c)).comp x
    ((hasDerivWithinAt_id x (Set.Ici x)).add_const c)
    (fun y hy ↦ by change x + c ≤ y + c; linarith [Set.mem_Ici.mp hy])
  change HasDerivWithinAt (fun y ↦ NeuralNetwork.relu (y + c)) (reluRightDeriv (x + c))
    (Set.Ici x) x
  simpa [Function.comp_def] using hcomp

/-- Symmetric Nitsche bilinear form on `[-1, 1]` with penalty `β : ℝ` and outward unit normals
`n(-1) = -1` and `n(1) = +1`. -/
def nitsche1DBilinear (β : ℝ) (u u' v v' : ℝ → ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, u' x * v' x) - (u' 1 * v 1 - u' (-1) * v (-1)) -
    (u 1 * v' 1 - u (-1) * v' (-1)) + β * (u (-1) * v (-1) + u 1 * v 1)

lemma nitsche1DBilinear_def (β : ℝ) (u u' v v' : ℝ → ℝ) :
    nitsche1DBilinear β u u' v v' =
      (∫ x in (-1 : ℝ)..1, u' x * v' x) - (u' 1 * v 1 - u' (-1) * v (-1)) -
        (u 1 * v' 1 - u (-1) * v' (-1)) + β * (u (-1) * v (-1) + u 1 * v 1) := rfl

/-- Nitsche linear form on `[-1, 1]` for the Poisson problem `u'' = f''` with manufactured
solution `f = NeuralNetwork.relu` (so `f'' = δ₀` evaluates `-⟨f'', v⟩ = -v 0`). -/
def nitsche1DLinearReLU (β : ℝ) (v v' : ℝ → ℝ) : ℝ :=
  -v 0 - (NeuralNetwork.relu (-1) * (-v' (-1)) + NeuralNetwork.relu 1 * v' 1) +
    β * (NeuralNetwork.relu (-1) * v (-1) + NeuralNetwork.relu 1 * v 1)

lemma nitsche1DLinearReLU_def (β : ℝ) (v v' : ℝ → ℝ) :
    nitsche1DLinearReLU β v v' =
      -v 0 - (NeuralNetwork.relu (-1) * (-v' (-1)) + NeuralNetwork.relu 1 * v' 1) +
        β * (NeuralNetwork.relu (-1) * v (-1) + NeuralNetwork.relu 1 * v 1) := rfl

@[simp, grind =]
lemma nitsche1DLinearReLU_eq (β : ℝ) (v v' : ℝ → ℝ) :
    nitsche1DLinearReLU β v v' = -v 0 - v' 1 + β * v 1 := by
  rw [nitsche1DLinearReLU_def, NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num),
    NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
  ring

/-- Nitsche energy functional `J(c) = (1/2) a(u_c, u_c) - ℓ(u_c)` for `u_c(x) = ReLU(x + c)`. -/
def nitsche1DEnergy (β c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * nitsche1DBilinear β (nitscheReLUSol c) (nitscheReLUSolDeriv c)
      (nitscheReLUSol c) (nitscheReLUSolDeriv c) -
    nitsche1DLinearReLU β (nitscheReLUSol c) (nitscheReLUSolDeriv c)

lemma nitsche1DEnergy_def (β c : ℝ) :
    nitsche1DEnergy β c =
      (1 / 2 : ℝ) * nitsche1DBilinear β (nitscheReLUSol c) (nitscheReLUSolDeriv c)
          (nitscheReLUSol c) (nitscheReLUSolDeriv c) -
        nitsche1DLinearReLU β (nitscheReLUSol c) (nitscheReLUSolDeriv c) := rfl

private lemma integral_sq_nitscheReLUSolDeriv_lt_neg_one {c : ℝ} (hc : c < -1) :
    (∫ x in (-1 : ℝ)..1, nitscheReLUSolDeriv c x * nitscheReLUSolDeriv c x) = 0 := by
  have hzero : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      nitscheReLUSolDeriv c x * nitscheReLUSolDeriv c x = 0 := fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    simp [show x + c < 0 by linarith [hx.2]]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

private lemma integral_sq_nitscheReLUSolDeriv_mem_Icc {c : ℝ} (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1) :
    (∫ x in (-1 : ℝ)..1, nitscheReLUSolDeriv c x * nitscheReLUSolDeriv c x) = 1 + c := by
  let f : ℝ → ℝ := fun x ↦ nitscheReLUSolDeriv c x * nitscheReLUSolDeriv c x
  have h1 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 : ℝ) (-c) → f x = 0 := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ -c} = 0)] with x hxne hx
    rw [Set.uIoc_of_le (by linarith : (-1 : ℝ) ≤ -c)] at hx
    simp [f, show x + c < 0 by linarith [lt_of_le_of_ne hx.2 hxne]]
  have h2 : Set.EqOn f (fun _ ↦ (1 : ℝ)) (Set.uIcc (-c) 1) := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith : -c ≤ (1 : ℝ))] at hx
    simp [f, show 0 ≤ x + c by linarith [hx.1]]
  have hint1 : IntervalIntegrable f volume (-1) (-c) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [h1] with x hx hmem; exact (hx hmem).symm))
  have hint2 : IntervalIntegrable f volume (-c) 1 :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr (Set.EqOn.symm (h2.mono Set.uIoc_subset_uIcc))
  change (∫ x in (-1 : ℝ)..1, f x) = 1 + c
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_zero,
    intervalIntegral.integral_congr h2, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_sq_nitscheReLUSolDeriv_one_lt {c : ℝ} (hc : 1 < c) :
    (∫ x in (-1 : ℝ)..1, nitscheReLUSolDeriv c x * nitscheReLUSolDeriv c x) = 2 := by
  have hone : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      nitscheReLUSolDeriv c x * nitscheReLUSolDeriv c x = 1 := fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    simp [show 0 ≤ x + c by linarith [hx.1]]
  rw [intervalIntegral.integral_congr hone, intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- Exact formula for `nitsche1DEnergy β c` when `c < -1`: `J(c) = 0`. -/
theorem nitsche1DEnergy_eq_of_lt_neg_one (β : ℝ) {c : ℝ} (hc : c < -1) :
    nitsche1DEnergy β c = 0 := by
  rw [nitsche1DEnergy_def, nitsche1DBilinear_def, nitsche1DLinearReLU_eq,
    integral_sq_nitscheReLUSolDeriv_lt_neg_one hc]
  have hm1 : (-1 : ℝ) + c < 0 := by linarith
  have h0 : (0 : ℝ) + c < 0 := by linarith
  have hp1 : (1 : ℝ) + c < 0 := by linarith
  simp only [nitscheReLUSol_apply, nitscheReLUSolDeriv_apply,
    NeuralNetwork.relu_eq_zero_of_nonpos hm1.le, NeuralNetwork.relu_eq_zero_of_nonpos h0.le,
    NeuralNetwork.relu_eq_zero_of_nonpos hp1.le, reluRightDeriv_of_neg hm1,
    reluRightDeriv_of_neg hp1]
  ring

/-- Exact formula for `nitsche1DEnergy β c` on `[-1, 1]`:
`J(c) = (1 / 2) * (β * c ^ 2 + |c| - (β - 1))`. -/
theorem nitsche1DEnergy_eq_of_mem_Icc (β : ℝ) {c : ℝ} (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1) :
    nitsche1DEnergy β c = (1 / 2 : ℝ) * (β * c ^ 2 + |c| - (β - 1)) := by
  rw [nitsche1DEnergy_def, nitsche1DBilinear_def, nitsche1DLinearReLU_eq,
    integral_sq_nitscheReLUSolDeriv_mem_Icc hc₁ hc₂]
  simp only [nitscheReLUSol_apply, nitscheReLUSolDeriv_apply,
    NeuralNetwork.relu_eq_zero_of_nonpos (by linarith : (-1 : ℝ) + c ≤ 0),
    NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ (1 : ℝ) + c),
    reluRightDeriv_of_nonneg (by linarith : 0 ≤ (1 : ℝ) + c), zero_add]
  rcases le_total c 0 with hc0 | hc0
  · rw [abs_of_nonpos hc0, NeuralNetwork.relu_eq_zero_of_nonpos hc0]; ring
  · rw [abs_of_nonneg hc0, NeuralNetwork.relu_eq_self_of_nonneg hc0]; ring

/-- Exact formula for `nitsche1DEnergy β c` when `1 < c`:
`J(c) = (1 / 2) * (2 * β * c ^ 2 - 2 * (β - 1) * c)`. -/
theorem nitsche1DEnergy_eq_of_one_lt (β : ℝ) {c : ℝ} (hc : 1 < c) :
    nitsche1DEnergy β c = (1 / 2 : ℝ) * (2 * β * c ^ 2 - 2 * (β - 1) * c) := by
  rw [nitsche1DEnergy_def, nitsche1DBilinear_def, nitsche1DLinearReLU_eq,
    integral_sq_nitscheReLUSolDeriv_one_lt hc]
  simp only [nitscheReLUSol_apply, nitscheReLUSolDeriv_apply, zero_add,
    NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ (-1 : ℝ) + c),
    NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ c),
    NeuralNetwork.relu_eq_self_of_nonneg (by linarith : 0 ≤ (1 : ℝ) + c),
    reluRightDeriv_of_nonneg (by linarith : 0 ≤ (-1 : ℝ) + c),
    reluRightDeriv_of_nonneg (by linarith : 0 ≤ (1 : ℝ) + c)]
  ring

/-- Value of the Nitsche ReLU energy at `c = -1`: `J(-1) = 1`. -/
@[simp, grind =]
theorem nitsche1DEnergy_neg_one (β : ℝ) : nitsche1DEnergy β (-1) = 1 := by
  rw [nitsche1DEnergy_eq_of_mem_Icc β le_rfl (by norm_num)]; norm_num

/-- Left-hand limit of `nitsche1DEnergy β` at `c = -1` equals `0`. -/
theorem tendsto_nitsche1DEnergy_nhdsLT_neg_one (β : ℝ) :
    Tendsto (nitsche1DEnergy β) (𝓝[<] (-1)) (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (nitsche1DEnergy_eq_of_lt_neg_one β (Set.mem_Iio.mp hc)).symm)

/-- Right-hand limit of `nitsche1DEnergy β` at `c = -1` equals `1`. -/
theorem tendsto_nitsche1DEnergy_nhdsGE_neg_one (β : ℝ) :
    Tendsto (nitsche1DEnergy β) (𝓝[≥] (-1)) (𝓝 1) := by
  have hcont : Continuous fun c : ℝ ↦ (1 / 2 : ℝ) * (β * c ^ 2 + |c| - (β - 1)) := by fun_prop
  have h0 := (hcont.continuousAt (x := (-1 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ici (-1)))
  rw [show (1 / 2 : ℝ) * (β * (-1 : ℝ) ^ 2 + |(-1 : ℝ)| - (β - 1)) = 1 by norm_num] at h0
  exact h0.congr' (by
    filter_upwards [Icc_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1)] with c hc
    exact (nitsche1DEnergy_eq_of_mem_Icc β hc.1 hc.2).symm)

/-- `nitsche1DEnergy β` is discontinuous at `c = -1` for every `β : ℝ`. -/
theorem not_continuousAt_nitsche1DEnergy_neg_one (β : ℝ) :
    ¬ ContinuousAt (nitsche1DEnergy β) (-1) := by
  intro hcont
  have h0 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_nitsche1DEnergy_nhdsLT_neg_one β)
  rw [nitsche1DEnergy_neg_one] at h0; norm_num at h0

/-- For `0 < β`, `nitsche1DEnergy β` is strictly decreasing on `[-1, 0]`. -/
theorem strictAntiOn_nitsche1DEnergy_Icc {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (nitsche1DEnergy β) (Set.Icc (-1) 0) := by
  intro x hx y hy hxy
  rw [nitsche1DEnergy_eq_of_mem_Icc β hx.1 (hx.2.trans (by norm_num)),
    nitsche1DEnergy_eq_of_mem_Icc β hy.1 (hy.2.trans (by norm_num)),
    abs_of_nonpos hx.2, abs_of_nonpos hy.2]
  have hprod : 0 < (y - x) * (1 - β * (x + y)) :=
    mul_pos (sub_pos.mpr hxy) (by nlinarith [add_nonpos hx.2 hy.2])
  linarith

private lemma strictMonoOn_nitsche1DEnergy_Icc_zero_one {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (nitsche1DEnergy β) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [nitsche1DEnergy_eq_of_mem_Icc β (by linarith [hx.1]) hx.2,
    nitsche1DEnergy_eq_of_mem_Icc β (by linarith [hy.1]) hy.2,
    abs_of_nonneg hx.1, abs_of_nonneg hy.1]
  have hprod : 0 < (y - x) * (β * (x + y) + 1) :=
    mul_pos (sub_pos.mpr hxy) (by nlinarith [hx.1, hy.1])
  linarith

/-- For `0 < β`, `nitsche1DEnergy β` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_nitsche1DEnergy_Ici {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (nitsche1DEnergy β) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hone_lt : ∀ {a b : ℝ}, 1 ≤ a → a < b → nitsche1DEnergy β a < nitsche1DEnergy β b := by
    intro a b ha hab
    rw [nitsche1DEnergy_eq_of_one_lt β (lt_of_le_of_lt ha hab)]
    have hprod : 0 < (b - a) * (β * (a + b - 1) + 1) := mul_pos (sub_pos.mpr hab) (by nlinarith)
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [nitsche1DEnergy_eq_of_mem_Icc β (by norm_num) le_rfl]; norm_num at hprod ⊢; linarith
    · rw [nitsche1DEnergy_eq_of_one_lt β ha']; linarith
  rcases le_or_gt y 1 with hy1 | hy1
  · exact strictMonoOn_nitsche1DEnergy_Icc_zero_one hβ ⟨hx, hxy.le.trans hy1⟩ ⟨hy, hy1⟩ hxy
  · rcases le_or_gt x 1 with hx1 | hx1
    · exact lt_of_le_of_lt ((strictMonoOn_nitsche1DEnergy_Icc_zero_one hβ).monotoneOn
        ⟨hx, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1) (hone_lt le_rfl hy1)
    · exact hone_lt hx1.le hxy

/-- Left-hand derivative of `nitsche1DEnergy β` at `c = 0` is `-1 / 2`. -/
theorem hasDerivWithinAt_nitsche1DEnergy_Iic_zero (β : ℝ) :
    HasDerivWithinAt (nitsche1DEnergy β) (-1 / 2 : ℝ) (Set.Iic 0) 0 := by
  have hg : HasDerivWithinAt (fun c : ℝ ↦ (1 / 2 : ℝ) * (β * c ^ 2 - c - (β - 1)))
      (-1 / 2 : ℝ) (Set.Iic 0) 0 := by
    convert ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul β).sub (hasDerivAt_id' 0) |>.sub_const
      (β - 1)).const_mul (1 / 2 : ℝ)).hasDerivWithinAt using 1; norm_num
  refine hg.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 0)] with c hc
    rw [nitsche1DEnergy_eq_of_mem_Icc β hc.1 (hc.2.trans (by norm_num)), abs_of_nonpos hc.2]
    ring
  · rw [nitsche1DEnergy_eq_of_mem_Icc β (by norm_num) (by norm_num)]; simp

/-- Right-hand derivative of `nitsche1DEnergy β` at `c = 0` is `1 / 2`. -/
theorem hasDerivWithinAt_nitsche1DEnergy_Ici_zero (β : ℝ) :
    HasDerivWithinAt (nitsche1DEnergy β) (1 / 2 : ℝ) (Set.Ici 0) 0 := by
  have hg : HasDerivWithinAt (fun c : ℝ ↦ (1 / 2 : ℝ) * (β * c ^ 2 + c - (β - 1)))
      (1 / 2 : ℝ) (Set.Ici 0) 0 := by
    convert ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul β).add (hasDerivAt_id' 0) |>.sub_const
      (β - 1)).const_mul (1 / 2 : ℝ)).hasDerivWithinAt using 1; norm_num
  refine hg.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with c hc
    rw [nitsche1DEnergy_eq_of_mem_Icc β (by linarith [hc.1]) hc.2, abs_of_nonneg hc.1]
  · rw [nitsche1DEnergy_eq_of_mem_Icc β (by norm_num) (by norm_num)]; simp

/-- `nitsche1DEnergy β` is not differentiable at `c = 0` for any `β : ℝ`. -/
theorem not_differentiableAt_nitsche1DEnergy_zero (β : ℝ) :
    ¬ DifferentiableAt ℝ (nitsche1DEnergy β) 0 := by
  intro hdiff
  have hl := (uniqueDiffWithinAt_Iic 0).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
    (hasDerivWithinAt_nitsche1DEnergy_Iic_zero β)
  have hr := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
    (hasDerivWithinAt_nitsche1DEnergy_Ici_zero β)
  linarith

/-- Value of `nitsche1DEnergy β` at `c = 0`: `J(0) = -(β - 1) / 2`. -/
@[simp, grind =]
theorem nitsche1DEnergy_zero (β : ℝ) : nitsche1DEnergy β 0 = -(β - 1) / 2 := by
  rw [nitsche1DEnergy_eq_of_mem_Icc β (by norm_num) (by norm_num), abs_zero]; ring

/-- For `1 < β`, `nitsche1DEnergy β 0 < 0`. -/
theorem nitsche1DEnergy_zero_neg {β : ℝ} (hβ : 1 < β) : nitsche1DEnergy β 0 < 0 := by
  rw [nitsche1DEnergy_zero]; linarith

/-- For `1 < β`, `c = 0` is a global minimizer of `nitsche1DEnergy β` on `ℝ`. -/
theorem isMinOn_nitsche1DEnergy_zero {β : ℝ} (hβ : 1 < β) :
    IsMinOn (nitsche1DEnergy β) Set.univ 0 := by
  intro c _; change nitsche1DEnergy β 0 ≤ nitsche1DEnergy β c; rw [nitsche1DEnergy_zero]
  rcases lt_or_ge c (-1) with hc1 | hc1
  · rw [nitsche1DEnergy_eq_of_lt_neg_one β hc1]; linarith
  · rcases le_or_gt c 1 with hc2 | hc2
    · rw [nitsche1DEnergy_eq_of_mem_Icc β hc1 hc2]
      linarith [mul_nonneg (by linarith : 0 ≤ β) (sq_nonneg c), abs_nonneg c]
    · rw [nitsche1DEnergy_eq_of_one_lt β hc2]
      nlinarith [show 0 < β * ((c - 1 / 2) ^ 2 + 1 / 4) by positivity]

/-- Sharpness of `1 < β`: when `β ≤ 1`, `J(-2) = 0 ≤ J(0)`. -/
theorem nitsche1DEnergy_neg_two_le_zero {β : ℝ} (hβ : β ≤ 1) :
    nitsche1DEnergy β (-2) = 0 ∧ nitsche1DEnergy β (-2) ≤ nitsche1DEnergy β 0 := by
  have hneg2 : nitsche1DEnergy β (-2) = 0 := nitsche1DEnergy_eq_of_lt_neg_one β (by norm_num)
  exact ⟨hneg2, by rw [hneg2, nitsche1DEnergy_zero]; linarith⟩

/-- Sharpness of `1 < β`: when `β < 1`, `c = 0` is not a global minimizer of `J`. -/
theorem not_isMinOn_nitsche1DEnergy_zero {β : ℝ} (hβ : β < 1) :
    ¬ IsMinOn (nitsche1DEnergy β) Set.univ 0 := fun hmin ↦ by
  have hle : nitsche1DEnergy β 0 ≤ nitsche1DEnergy β (-2) := hmin (Set.mem_univ (-2))
  rw [nitsche1DEnergy_zero, nitsche1DEnergy_eq_of_lt_neg_one β (by norm_num)] at hle; linarith

end NitscheExample

/-! ### Section 3.2: Three Smooth Regularisations of ReLU -/

section SmoothHelpers

private lemma strictMono_convexOn_of_deriv2_pos {ρ ρ' ρ'' : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt ρ (ρ' x) x) (hp1 : ∀ x, 0 < ρ' x)
    (h2 : ∀ x, HasDerivAt ρ' (ρ'' x) x) (hp2 : ∀ x, 0 ≤ ρ'' x) :
    StrictMono ρ ∧ ConvexOn ℝ Set.univ ρ := by
  refine ⟨strictMono_of_hasDerivAt_pos h1 hp1, ?_⟩
  have hm : Monotone (deriv ρ) := by
    rw [show deriv ρ = ρ' from funext fun x ↦ (h1 x).deriv]
    exact monotone_of_deriv_nonneg (fun x ↦ (h2 x).differentiableAt)
      fun x ↦ (h2 x).deriv.symm ▸ hp2 x
  exact hm.convexOn_univ_of_deriv fun x ↦ (h1 x).differentiableAt

private lemma abs_relu_sub_le_of_props {ρ : ℝ → ℝ} {ε : ℝ}
    (hmono : Monotone ρ) (hsym : ∀ x, ρ x - ρ (-x) = x)
    (hlt : ∀ x, NeuralNetwork.relu x < ρ x) (h0 : ρ 0 = ε) (x : ℝ) :
    |NeuralNetwork.relu x - ρ x| ≤ ε := by
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hlt x))]
  rcases le_total x 0 with hx | hx
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos hx, sub_zero]; exact (hmono hx).trans_eq h0
  · rw [NeuralNetwork.relu_eq_self_of_nonneg hx, show ρ x - x = ρ (-x) by linarith [hsym x]]
    exact (hmono (neg_nonpos.mpr hx)).trans_eq h0

private lemma iSup_abs_relu_sub_of_props {ρ : ℝ → ℝ} {ε : ℝ}
    (hbound : ∀ x, |NeuralNetwork.relu x - ρ x| ≤ ε) (h0 : ρ 0 = ε) (hε : 0 ≤ ε) :
    (⨆ x : ℝ, |NeuralNetwork.relu x - ρ x|) = ε := by
  refine le_antisymm (ciSup_le hbound) ?_
  calc ε = |NeuralNetwork.relu 0 - ρ 0| := by
        rw [NeuralNetwork.relu_zero, h0, zero_sub, abs_neg, abs_of_nonneg hε]
    _ ≤ ⨆ x : ℝ, |NeuralNetwork.relu x - ρ x| :=
        le_ciSup ⟨ε, Set.forall_mem_range.mpr hbound⟩ 0

private lemma eLpNorm_relu_sub_of_props {ρ : ℝ → ℝ} {ε : ℝ} (hcont : Continuous ρ)
    (hbound : ∀ x, |NeuralNetwork.relu x - ρ x| ≤ ε) (h0 : ρ 0 = ε) (hε : 0 ≤ ε) :
    eLpNorm (fun x ↦ NeuralNetwork.relu x - ρ x) ⊤ volume = ENNReal.ofReal ε := by
  let g : ℝ → ℝ := fun x ↦ NeuralNetwork.relu x - ρ x
  have hgcont : Continuous g := NeuralNetwork.continuous_relu.sub hcont
  refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
  · simpa using eLpNorm_le_of_ae_bound (p := ⊤) hgcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  · rw [eLpNorm_exponent_top hgcont.aestronglyMeasurable] at hlt
    let U : Set ℝ := {x : ℝ | eLpNormEssSup g volume < ‖g x‖ₑ}
    have hUopen : IsOpen U := isOpen_lt continuous_const hgcont.eNorm
    have h0U : (0 : ℝ) ∈ U := by
      change eLpNormEssSup g volume < ‖g 0‖ₑ
      rwa [Real.eNorm_eq_ofReal_abs, show |g 0| = ε by simp [g, h0, abs_of_nonneg hε]]
    have hae : ∀ᵐ x ∂volume, ¬ (eLpNormEssSup g volume < ‖g x‖ₑ) := by
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with x hx; exact not_lt.mpr hx
    exact (hUopen.measure_pos volume ⟨0, h0U⟩).ne' (by simpa [U] using ae_iff.mp hae)

end SmoothHelpers

/-! #### Family 1: Square-Root Regularisation (`ReLU_ε`) -/

section SqrtFamily

/-- First smooth regularisation of `ReLU` (square-root smoothing `ReLU_ε`), defined with
`γ = 2 * ε` by `(x + γ * √(1 + (x / γ) ^ 2)) / 2`. -/
def reluSmoothSqrt (ε x : ℝ) : ℝ :=
  let γ := 2 * ε
  (x + γ * √(1 + (x / γ) ^ 2)) / 2

lemma reluSmoothSqrt_def (ε x : ℝ) :
    reluSmoothSqrt ε x = (x + (2 * ε) * √(1 + (x / (2 * ε)) ^ 2)) / 2 := rfl

/-- Simplified square-root form `(x + √(x ^ 2 + 4 * ε ^ 2)) / 2` for `0 < ε`. -/
theorem reluSmoothSqrt_eq_of_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    reluSmoothSqrt ε x = (x + √(x ^ 2 + 4 * ε ^ 2)) / 2 := by
  have hγ : 0 < 2 * ε := by positivity
  rw [reluSmoothSqrt_def]; congr 2
  calc 2 * ε * √(1 + (x / (2 * ε)) ^ 2)
      = √((2 * ε) ^ 2) * √(1 + (x / (2 * ε)) ^ 2) := by rw [Real.sqrt_sq hγ.le]
    _ = √((2 * ε) ^ 2 * (1 + (x / (2 * ε)) ^ 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = √(x ^ 2 + 4 * ε ^ 2) := by congr 1; field_simp; ring

private lemma hasDerivAt_sqrt_quad (ε x : ℝ) (hpos : x ^ 2 + 4 * ε ^ 2 ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ √(y ^ 2 + 4 * ε ^ 2)) (2 * x / (2 * √(x ^ 2 + 4 * ε ^ 2))) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 4 * ε ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (4 * ε ^ 2)
  exact hinner.sqrt hpos

/-- First derivative of `reluSmoothSqrt ε` for `0 < ε`: `(1 + x / √(x ^ 2 + 4 * ε ^ 2)) / 2`. -/
theorem hasDerivAt_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (reluSmoothSqrt ε) ((1 + x / √(x ^ 2 + 4 * ε ^ 2)) / 2) x := by
  rw [show reluSmoothSqrt ε = fun y ↦ (y + √(y ^ 2 + 4 * ε ^ 2)) / 2 from
    funext (reluSmoothSqrt_eq_of_pos hε)]
  have hpos : x ^ 2 + 4 * ε ^ 2 ≠ 0 := by positivity
  convert ((hasDerivAt_id' x).add (hasDerivAt_sqrt_quad ε x hpos)).div_const 2 using 1
  field_simp

/-- Second derivative of `reluSmoothSqrt ε` for `0 < ε`:
`2 * ε ^ 2 / ((x ^ 2 + 4 * ε ^ 2) * √(x ^ 2 + 4 * ε ^ 2))`. -/
theorem hasDerivAt_deriv_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun y ↦ (1 + y / √(y ^ 2 + 4 * ε ^ 2)) / 2)
      (2 * ε ^ 2 / ((x ^ 2 + 4 * ε ^ 2) * √(x ^ 2 + 4 * ε ^ 2))) x := by
  have hpos : 0 < x ^ 2 + 4 * ε ^ 2 := by positivity
  have hsqpos : 0 < √(x ^ 2 + 4 * ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hquot := (hasDerivAt_id' x).div (hasDerivAt_sqrt_quad ε x hpos.ne') hsqpos.ne'
  convert (hquot.const_add 1).div_const 2 using 1
  field_simp; rw [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + ε ^ 2 * 4)]; ring

/-- Property (i): for `0 < ε`, `reluSmoothSqrt ε` is `ContDiff ℝ ⊤`. -/
theorem contDiff_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ⊤ (reluSmoothSqrt ε) := by
  rw [show reluSmoothSqrt ε = fun x ↦ (x + √(x ^ 2 + 4 * ε ^ 2)) / 2 from
    funext (reluSmoothSqrt_eq_of_pos hε)]
  exact (contDiff_id.add
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun x ↦ by positivity)).div_const 2

private lemma strictMono_and_convexOn_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) :
    StrictMono (reluSmoothSqrt ε) ∧ ConvexOn ℝ Set.univ (reluSmoothSqrt ε) := by
  refine strictMono_convexOn_of_deriv2_pos (hasDerivAt_reluSmoothSqrt hε) (fun x ↦ ?_)
    (hasDerivAt_deriv_reluSmoothSqrt hε) (fun x ↦ by positivity)
  have hlt : |x| < √(x ^ 2 + 4 * ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
  have hdiv : -1 < x / √(x ^ 2 + 4 * ε ^ 2) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith [(abs_lt.mp hlt).1])
  linarith

/-- Property (ii): for `0 < ε`, `reluSmoothSqrt ε` is globally convex on `ℝ`. -/
theorem convexOn_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ Set.univ (reluSmoothSqrt ε) :=
  (strictMono_and_convexOn_reluSmoothSqrt hε).2

/-- Property (ii): for `0 < ε`, `reluSmoothSqrt ε` is strictly increasing on `ℝ`. -/
theorem strictMono_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) : StrictMono (reluSmoothSqrt ε) :=
  (strictMono_and_convexOn_reluSmoothSqrt hε).1

/-- Property (ii): antisymmetry `reluSmoothSqrt ε x - reluSmoothSqrt ε (-x) = x`. -/
@[simp, grind =]
theorem reluSmoothSqrt_sub_neg (ε x : ℝ) : reluSmoothSqrt ε x - reluSmoothSqrt ε (-x) = x := by
  simp only [reluSmoothSqrt_def, neg_div, neg_sq]; ring

/-- Property (iii): for `0 < ε`, `NeuralNetwork.relu x < reluSmoothSqrt ε x` everywhere. -/
theorem relu_lt_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    NeuralNetwork.relu x < reluSmoothSqrt ε x := by
  rw [reluSmoothSqrt_eq_of_pos hε x]
  have hlt : |x| < √(x ^ 2 + 4 * ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
  rcases le_total x 0 with hx | hx
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos hx]; linarith [(abs_lt.mp hlt).1]
  · rw [NeuralNetwork.relu_eq_self_of_nonneg hx]; linarith [le_abs_self x]

/-- Weak dominance: for `0 < ε`, `NeuralNetwork.relu x ≤ reluSmoothSqrt ε x`. -/
theorem relu_le_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    NeuralNetwork.relu x ≤ reluSmoothSqrt ε x := (relu_lt_reluSmoothSqrt hε x).le

/-- Value at zero: `reluSmoothSqrt ε 0 = ε`. -/
@[simp, grind =]
theorem reluSmoothSqrt_zero (ε : ℝ) : reluSmoothSqrt ε 0 = ε := by simp [reluSmoothSqrt_def]

/-- Property (iv): pointwise bound `|relu x - reluSmoothSqrt ε x| ≤ ε` for `0 < ε`. -/
theorem abs_relu_sub_reluSmoothSqrt_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |NeuralNetwork.relu x - reluSmoothSqrt ε x| ≤ ε :=
  abs_relu_sub_le_of_props (strictMono_reluSmoothSqrt hε).monotone (reluSmoothSqrt_sub_neg ε)
    (relu_lt_reluSmoothSqrt hε) (reluSmoothSqrt_zero ε) x

/-- Property (iv): `⨆ x, |relu x - reluSmoothSqrt ε x| = ε` for `0 < ε`. -/
theorem iSup_abs_relu_sub_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) :
    (⨆ x : ℝ, |NeuralNetwork.relu x - reluSmoothSqrt ε x|) = ε :=
  iSup_abs_relu_sub_of_props (abs_relu_sub_reluSmoothSqrt_le hε) (reluSmoothSqrt_zero ε) hε.le

/-- Property (iv): `eLpNorm (fun x ↦ relu x - reluSmoothSqrt ε x) ⊤ volume = ENNReal.ofReal ε`
for `0 < ε`. -/
theorem eLpNorm_relu_sub_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun x ↦ NeuralNetwork.relu x - reluSmoothSqrt ε x) ⊤ volume = ENNReal.ofReal ε :=
  eLpNorm_relu_sub_of_props (contDiff_reluSmoothSqrt hε).continuous
    (abs_relu_sub_reluSmoothSqrt_le hε) (reluSmoothSqrt_zero ε) hε.le

/-- Every feedforward neural network activated by `reluSmoothSqrt ε` (`0 < ε`) is `ContDiff ℝ k`
for every regularity order `k` (including `k = ⊤`). -/
theorem contDiff_realize_reluSmoothSqrt (Φ : NeuralNetwork.ANN) {ε : ℝ} (hε : 0 < ε)
    {k : WithTop ℕ∞} : ContDiff ℝ k (Φ.realize (reluSmoothSqrt ε)) :=
  Φ.contDiff_realize ((contDiff_reluSmoothSqrt hε).of_le le_top)

end SqrtFamily

/-! #### Family 2: Log-Cosh Regularisation -/

section LogCoshFamily

/-- Second smooth regularisation of `ReLU` (log-cosh smoothing), defined with
`γ = (2 / Real.log 2) * ε` by `(x + γ * Real.log (2 * Real.cosh (x / γ))) / 2`. -/
def reluSmoothLogCosh (ε x : ℝ) : ℝ :=
  let γ := 2 / Real.log 2 * ε
  (x + γ * Real.log (2 * Real.cosh (x / γ))) / 2

lemma reluSmoothLogCosh_def (ε x : ℝ) :
    reluSmoothLogCosh ε x =
      (x + (2 / Real.log 2 * ε) * Real.log (2 * Real.cosh (x / (2 / Real.log 2 * ε)))) / 2 :=
  rfl

/-- Softplus equivalence for `0 < ε`:
`reluSmoothLogCosh ε x = (ε / Real.log 2) * Real.log (1 + Real.exp (Real.log 2 * x / ε))`. -/
theorem reluSmoothLogCosh_eq_log_one_add_exp {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    reluSmoothLogCosh ε x =
      (ε / Real.log 2) * Real.log (1 + Real.exp (Real.log 2 * x / ε)) := by
  let γ : ℝ := 2 / Real.log 2 * ε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ : 0 < γ := by positivity
  have hcosh : 2 * Real.cosh (x / γ) = Real.exp (-(x / γ)) * (1 + Real.exp (2 * x / γ)) := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, show -(x / γ) + 2 * x / γ = x / γ by ring]
    ring
  have hlog :
      Real.log (2 * Real.cosh (x / γ)) = -(x / γ) + Real.log (1 + Real.exp (2 * x / γ)) := by
    rw [hcosh, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
  rw [reluSmoothLogCosh_def]; change (x + γ * Real.log (2 * Real.cosh (x / γ))) / 2 = _; rw [hlog]
  rw [show 2 * x / γ = Real.log 2 * x / ε by dsimp [γ]; field_simp,
    ← show γ / 2 = ε / Real.log 2 by dsimp [γ]; field_simp]
  field_simp; ring

/-- First derivative of `reluSmoothLogCosh ε` for `0 < ε`:
`Real.sigmoid (Real.log 2 * x / ε)`. -/
theorem hasDerivAt_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (reluSmoothLogCosh ε) (Real.sigmoid (Real.log 2 * x / ε)) x := by
  rw [show reluSmoothLogCosh ε = fun y ↦
      (ε / Real.log 2) * Real.log (1 + Real.exp (Real.log 2 * y / ε)) from
    funext (reluSmoothLogCosh_eq_log_one_add_exp hε)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have houter := (Real.hasDerivAt_log_one_add_exp (Real.log 2 * x / ε)).comp x
    (((hasDerivAt_id' x).const_mul (Real.log 2)).div_const ε)
  change HasDerivAt (fun y : ℝ ↦ Real.log (1 + Real.exp (Real.log 2 * y / ε))) _ x at houter
  convert houter.const_mul (ε / Real.log 2) using 1; field_simp

/-- Second derivative of `reluSmoothLogCosh ε`:
`(Real.log 2 / ε) * (Real.sigmoid (Real.log 2 * x / ε) *
(1 - Real.sigmoid (Real.log 2 * x / ε)))`. -/
theorem hasDerivAt_deriv_reluSmoothLogCosh (ε x : ℝ) :
    HasDerivAt (fun y ↦ Real.sigmoid (Real.log 2 * y / ε))
      ((Real.log 2 / ε) *
        (Real.sigmoid (Real.log 2 * x / ε) * (1 - Real.sigmoid (Real.log 2 * x / ε)))) x := by
  have hcomp := (Real.hasDerivAt_sigmoid (Real.log 2 * x / ε)).comp x
    (((hasDerivAt_id' x).const_mul (Real.log 2)).div_const ε)
  change HasDerivAt (fun y : ℝ ↦ Real.sigmoid (Real.log 2 * y / ε)) _ x at hcomp
  convert hcomp using 1; ring

/-- Property (i): for `0 < ε`, `reluSmoothLogCosh ε` is `ContDiff ℝ ⊤`. -/
theorem contDiff_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ⊤ (reluSmoothLogCosh ε) := by
  rw [show reluSmoothLogCosh ε = fun x ↦
      (ε / Real.log 2) * Real.log (1 + Real.exp (Real.log 2 * x / ε)) from
    funext (reluSmoothLogCosh_eq_log_one_add_exp hε)]
  have hexp : ContDiff ℝ ⊤ fun x : ℝ ↦ 1 + Real.exp (Real.log 2 * x / ε) :=
    contDiff_const.add (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const ε))
  exact contDiff_const.mul (hexp.log fun x ↦ by positivity)

private lemma strictMono_and_convexOn_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) :
    StrictMono (reluSmoothLogCosh ε) ∧ ConvexOn ℝ Set.univ (reluSmoothLogCosh ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine strictMono_convexOn_of_deriv2_pos (hasDerivAt_reluSmoothLogCosh hε)
    (fun x ↦ Real.sigmoid_pos _) (hasDerivAt_deriv_reluSmoothLogCosh ε) fun x ↦ ?_
  have hs0 : 0 ≤ Real.sigmoid (Real.log 2 * x / ε) := (Real.sigmoid_pos _).le
  have hs1 : 0 ≤ 1 - Real.sigmoid (Real.log 2 * x / ε) := sub_nonneg.mpr (Real.sigmoid_le_one _)
  positivity

/-- Property (ii): for `0 < ε`, `reluSmoothLogCosh ε` is globally convex on `ℝ`. -/
theorem convexOn_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (reluSmoothLogCosh ε) :=
  (strictMono_and_convexOn_reluSmoothLogCosh hε).2

/-- Property (ii): for `0 < ε`, `reluSmoothLogCosh ε` is strictly increasing on `ℝ`. -/
theorem strictMono_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) : StrictMono (reluSmoothLogCosh ε) :=
  (strictMono_and_convexOn_reluSmoothLogCosh hε).1

/-- Property (ii): antisymmetry `reluSmoothLogCosh ε x - reluSmoothLogCosh ε (-x) = x`. -/
@[simp, grind =]
theorem reluSmoothLogCosh_sub_neg (ε x : ℝ) :
    reluSmoothLogCosh ε x - reluSmoothLogCosh ε (-x) = x := by
  simp only [reluSmoothLogCosh_def, neg_div, Real.cosh_neg]; ring

/-- Property (iii): for `0 < ε`, `NeuralNetwork.relu x < reluSmoothLogCosh ε x` everywhere. -/
theorem relu_lt_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    NeuralNetwork.relu x < reluSmoothLogCosh ε x := by
  have hpos : ∀ y : ℝ, 0 < reluSmoothLogCosh ε y := fun y ↦ by
    rw [reluSmoothLogCosh_eq_log_one_add_exp hε y]
    exact mul_pos (div_pos hε (Real.log_pos one_lt_two))
      (Real.log_pos (by linarith [Real.exp_pos (Real.log 2 * y / ε)]))
  exact max_lt (by linarith [reluSmoothLogCosh_sub_neg ε x, hpos (-x)]) (hpos x)

/-- Weak dominance: for `0 < ε`, `NeuralNetwork.relu x ≤ reluSmoothLogCosh ε x`. -/
theorem relu_le_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    NeuralNetwork.relu x ≤ reluSmoothLogCosh ε x := (relu_lt_reluSmoothLogCosh hε x).le

/-- Value at zero: `reluSmoothLogCosh ε 0 = ε`. -/
@[simp, grind =]
theorem reluSmoothLogCosh_zero (ε : ℝ) : reluSmoothLogCosh ε 0 = ε := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp [reluSmoothLogCosh_def, Real.cosh_zero]; field_simp

/-- Property (iv): pointwise bound `|relu x - reluSmoothLogCosh ε x| ≤ ε` for `0 < ε`. -/
theorem abs_relu_sub_reluSmoothLogCosh_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |NeuralNetwork.relu x - reluSmoothLogCosh ε x| ≤ ε :=
  abs_relu_sub_le_of_props (strictMono_reluSmoothLogCosh hε).monotone
    (reluSmoothLogCosh_sub_neg ε) (relu_lt_reluSmoothLogCosh hε) (reluSmoothLogCosh_zero ε) x

/-- Property (iv): `⨆ x, |relu x - reluSmoothLogCosh ε x| = ε` for `0 < ε`. -/
theorem iSup_abs_relu_sub_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) :
    (⨆ x : ℝ, |NeuralNetwork.relu x - reluSmoothLogCosh ε x|) = ε :=
  iSup_abs_relu_sub_of_props (abs_relu_sub_reluSmoothLogCosh_le hε) (reluSmoothLogCosh_zero ε) hε.le

/-- Property (iv): `eLpNorm (fun x ↦ relu x - reluSmoothLogCosh ε x) ⊤ volume = ENNReal.ofReal ε`
for `0 < ε`. -/
theorem eLpNorm_relu_sub_reluSmoothLogCosh {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun x ↦ NeuralNetwork.relu x - reluSmoothLogCosh ε x) ⊤ volume = ENNReal.ofReal ε :=
  eLpNorm_relu_sub_of_props (contDiff_reluSmoothLogCosh hε).continuous
    (abs_relu_sub_reluSmoothLogCosh_le hε) (reluSmoothLogCosh_zero ε) hε.le

/-- Every feedforward neural network activated by `reluSmoothLogCosh ε` (`0 < ε`) is
`ContDiff ℝ k` for every regularity order `k` (including `k = ⊤`). -/
theorem contDiff_realize_reluSmoothLogCosh (Φ : NeuralNetwork.ANN) {ε : ℝ} (hε : 0 < ε)
    {k : WithTop ℕ∞} : ContDiff ℝ k (Φ.realize (reluSmoothLogCosh ε)) :=
  Φ.contDiff_realize ((contDiff_reluSmoothLogCosh hε).of_le le_top)

end LogCoshFamily

/-! #### Family 3: Error-Function Mollifier Regularisation -/

section ErfFamily

/-- Third smooth regularisation of `ReLU` (Gaussian-mollified Dirac integration), defined with
`γ = 2 * √π * ε` by `(x + x * erf (x / γ) + (γ / √π) * exp (-(x / γ) ^ 2)) / 2`. -/
def reluSmoothErf (ε x : ℝ) : ℝ :=
  let γ := 2 * √Real.pi * ε
  (x + x * TauCeti.Real.erf (x / γ) + γ / √Real.pi * Real.exp (-(x / γ) ^ 2)) / 2

lemma reluSmoothErf_def (ε x : ℝ) :
    reluSmoothErf ε x =
      (x + x * TauCeti.Real.erf (x / (2 * √Real.pi * ε)) +
        (2 * √Real.pi * ε) / √Real.pi * Real.exp (-(x / (2 * √Real.pi * ε)) ^ 2)) / 2 := rfl

private def erfCoeff (n : ℕ) : ℝ :=
  if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) / ((((n - 1) / 2).factorial : ℝ) * n) else 0

private lemma erfCoeff_even (k : ℕ) : erfCoeff (2 * k) = 0 := by simp [erfCoeff]

private lemma erfCoeff_odd (k : ℕ) :
    erfCoeff (2 * k + 1) = (-1 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1)) := by
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  simp only [erfCoeff, hodd, ↓reduceIte, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega : 0 < 2)]
  push_cast; ring

private lemma abs_erfCoeff_odd_mul_pow_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    |erfCoeff (2 * k + 1)| * r ^ (2 * k + 1) ≤ r * ((r ^ 2) ^ k / (k.factorial : ℝ)) := by
  rw [erfCoeff_odd, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * (2 * k + 1))]
  calc 1 / ((k.factorial : ℝ) * (2 * k + 1)) * r ^ (2 * k + 1)
      = r * ((r ^ 2) ^ k / ((k.factorial : ℝ) * (2 * k + 1))) := by ring
    _ ≤ r * ((r ^ 2) ^ k / (k.factorial : ℝ)) := by
        gcongr; exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_cast; omega)

private lemma summable_erfCoeff_norm (r' : NNReal) :
    Summable fun n ↦ ‖FormalMultilinearSeries.ofScalars ℝ erfCoeff n‖ * (r' : ℝ) ^ n := by
  refine Summable.even_add_odd (by simp [erfCoeff_even]) ?_
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((Real.summable_pow_div_factorial ((r' : ℝ) ^ 2)).mul_left (r' : ℝ))
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  exact abs_erfCoeff_odd_mul_pow_le k r'.coe_nonneg

private lemma hasDerivAt_erfSeries (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∑' k : ℕ, erfCoeff (2 * k + 1) * y ^ (2 * k + 1))
      (Real.exp (-x ^ 2)) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hu : Summable fun k : ℕ ↦ (R ^ 2) ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial (R ^ 2)
  have hderiv_k : ∀ (k : ℕ) (y : ℝ),
      HasDerivAt (fun z : ℝ ↦ erfCoeff (2 * k + 1) * z ^ (2 * k + 1))
        (((-1 : ℝ) ^ k / (k.factorial : ℝ)) * y ^ (2 * k)) y := fun k y ↦ by
    rw [erfCoeff_odd]
    convert (hasDerivAt_pow (2 * k + 1) y).const_mul
      ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1))) using 1
    have hnz : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  have hbound : ∀ (k : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      ‖((-1 : ℝ) ^ k / (k.factorial : ℝ)) * y ^ (2 * k)‖ ≤ (R ^ 2) ^ k / (k.factorial : ℝ) := by
    intro k y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr k.factorial_pos), abs_pow, one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq' (by linarith [abs_nonneg y]) hy.le) k
  have hhd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected (fun k z _ ↦ hderiv_k k z) hbound
    (Metric.mem_ball_self hR) (by simp)
    (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have heval : (∑' k : ℕ, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ (2 * k)) =
      Real.exp (-x ^ 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun k ↦ by rw [neg_eq_neg_one_mul (x ^ 2), mul_pow]; ring
  rwa [heval] at hhd

private lemma integral_exp_neg_sq_eq_odd (x : ℝ) :
    (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) =
      ∑' k : ℕ, erfCoeff (2 * k + 1) * x ^ (2 * k + 1) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 x
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_erfSeries y) hint

private lemma ofScalarsSum_erfCoeff_eq_odd (x : ℝ) :
    FormalMultilinearSeries.ofScalarsSum (E := ℝ) erfCoeff x =
      ∑' k : ℕ, erfCoeff (2 * k + 1) * x ^ (2 * k + 1) := by
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]; simp_rw [smul_eq_mul]
  have hsum_odd : Summable fun k ↦ erfCoeff (2 * k + 1) * x ^ (2 * k + 1) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|x| ^ 2)).mul_left |x|) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact abs_erfCoeff_odd_mul_pow_le k (abs_nonneg x)
  have hsum_even : Summable fun k ↦ erfCoeff (2 * k) * x ^ (2 * k) := by simp [erfCoeff_even]
  have hsplit := tsum_even_add_odd (f := fun n ↦ erfCoeff n * x ^ n) hsum_even hsum_odd
  rw [← hsplit, show (∑' k, erfCoeff (2 * k) * x ^ (2 * k)) = 0 by simp [erfCoeff_even], zero_add]

private lemma contDiff_erf : ContDiff ℝ ⊤ TauCeti.Real.erf := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ erfCoeff
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm p summable_erfCoeff_norm
  have hana : AnalyticOnNhd ℝ p.sum Set.univ := by simpa [hrad] using p.analyticOnNhd
  have heq : TauCeti.Real.erf = fun x ↦ (2 / √Real.pi) * p.sum x := by
    ext x; rw [TauCeti.Real.erf_def, integral_exp_neg_sq_eq_odd]
    exact congrArg ((2 / √Real.pi) * ·) (ofScalarsSum_erfCoeff_eq_odd x).symm
  rw [heq]; exact contDiff_const.mul hana.contDiff

/-- First derivative of `reluSmoothErf ε` for `0 < ε`:
`(1 + TauCeti.Real.erf (x / (2 * √Real.pi * ε))) / 2`. -/
theorem hasDerivAt_reluSmoothErf {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (reluSmoothErf ε) ((1 + TauCeti.Real.erf (x / (2 * √Real.pi * ε))) / 2) x := by
  let γ : ℝ := 2 * √Real.pi * ε
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hγ : 0 < γ := by positivity
  have herf := (TauCeti.Real.hasDerivAt_erf (x / γ)).comp x ((hasDerivAt_id' x).div_const γ)
  change HasDerivAt (fun y : ℝ ↦ TauCeti.Real.erf (y / γ)) _ x at herf
  have hexp_arg : HasDerivAt (fun y : ℝ ↦ -(y / γ) ^ 2) (-(2 * (x / γ) * (1 / γ))) x := by
    convert (((hasDerivAt_id' x).div_const γ).pow 2).neg using 1; ring
  have hsum : HasDerivAt (reluSmoothErf ε)
      ((1 + (1 * TauCeti.Real.erf (x / γ) +
        x * (2 / √Real.pi * Real.exp (-(x / γ) ^ 2) * (1 * γ⁻¹))) +
        γ / √Real.pi * (Real.exp (-(x / γ) ^ 2) * -(2 * (x / γ) * (1 / γ)))) / 2) x :=
    (((hasDerivAt_id' x).add ((hasDerivAt_id' x).mul herf)).add
      ((hexp_arg.exp).const_mul (γ / √Real.pi))).div_const 2
  convert hsum using 1; field_simp; ring

/-- Second derivative of `reluSmoothErf ε` for `0 < ε`:
`1 / (2 * Real.pi * ε) * Real.exp (-(x / (2 * √Real.pi * ε)) ^ 2)`. -/
theorem hasDerivAt_deriv_reluSmoothErf {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun y ↦ (1 + TauCeti.Real.erf (y / (2 * √Real.pi * ε))) / 2)
      ((1 / (2 * Real.pi * ε)) * Real.exp (-(x / (2 * √Real.pi * ε)) ^ 2)) x := by
  let γ : ℝ := 2 * √Real.pi * ε
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hγ : 0 < γ := by positivity
  have h := (((TauCeti.Real.hasDerivAt_erf (x / γ)).comp x
    ((hasDerivAt_id' x).div_const γ)).const_add 1).div_const 2
  change HasDerivAt (fun y : ℝ ↦ (1 + TauCeti.Real.erf (y / γ)) / 2) _ x at h
  have hcoef : 1 / (2 * Real.pi * ε) = 2 / √Real.pi * (1 * γ⁻¹) / 2 := by
    calc 1 / (2 * Real.pi * ε) = 1 / (2 * (√Real.pi * √Real.pi) * ε) := by
          rw [Real.mul_self_sqrt Real.pi_pos.le]
      _ = 2 / √Real.pi * (1 * γ⁻¹) / 2 := by dsimp [γ]; field_simp
  rw [hcoef]; convert h using 1; dsimp [γ]; ring

/-- Property (i): `reluSmoothErf ε` is `ContDiff ℝ ⊤` for every `ε : ℝ`. -/
theorem contDiff_reluSmoothErf (ε : ℝ) : ContDiff ℝ ⊤ (reluSmoothErf ε) := by
  let γ : ℝ := 2 * √Real.pi * ε
  have h1 : ContDiff ℝ ⊤ fun x : ℝ ↦ x * TauCeti.Real.erf (x / γ) :=
    contDiff_id.mul (contDiff_erf.comp (contDiff_id.div_const γ))
  have h2 : ContDiff ℝ ⊤ fun x : ℝ ↦ γ / √Real.pi * Real.exp (-(x / γ) ^ 2) :=
    contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_id.div_const γ).pow 2).neg))
  exact ((contDiff_id.add h1).add h2).div_const 2

private lemma strictMono_and_convexOn_reluSmoothErf {ε : ℝ} (hε : 0 < ε) :
    StrictMono (reluSmoothErf ε) ∧ ConvexOn ℝ Set.univ (reluSmoothErf ε) := by
  refine strictMono_convexOn_of_deriv2_pos (hasDerivAt_reluSmoothErf hε) (fun x ↦ ?_)
    (hasDerivAt_deriv_reluSmoothErf hε) (fun x ↦ by positivity)
  linarith [TauCeti.Real.neg_one_lt_erf (x / (2 * √Real.pi * ε))]

/-- Property (ii): for `0 < ε`, `reluSmoothErf ε` is globally convex on `ℝ`. -/
theorem convexOn_reluSmoothErf {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ Set.univ (reluSmoothErf ε) :=
  (strictMono_and_convexOn_reluSmoothErf hε).2

/-- Property (ii): for `0 < ε`, `reluSmoothErf ε` is strictly increasing on `ℝ`. -/
theorem strictMono_reluSmoothErf {ε : ℝ} (hε : 0 < ε) : StrictMono (reluSmoothErf ε) :=
  (strictMono_and_convexOn_reluSmoothErf hε).1

/-- Property (ii): antisymmetry `reluSmoothErf ε x - reluSmoothErf ε (-x) = x`. -/
@[simp, grind =]
theorem reluSmoothErf_sub_neg (ε x : ℝ) : reluSmoothErf ε x - reluSmoothErf ε (-x) = x := by
  simp only [reluSmoothErf_def, neg_div, TauCeti.Real.erf_neg, neg_sq]; ring

private lemma mul_one_sub_erf_le {t : ℝ} (ht : 0 < t) :
    t * (1 - TauCeti.Real.erf t) ≤ Real.exp (-t ^ 2) / √Real.pi := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hbound : ∀ M : ℝ, t ≤ M →
      TauCeti.Real.erf M - TauCeti.Real.erf t ≤ Real.exp (-t ^ 2) / (t * √Real.pi) := fun M hM ↦ by
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume t M :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s ^ 2)).intervalIntegrable t M
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (s / t) * Real.exp (-s ^ 2)) volume t M :=
      (by fun_prop : Continuous fun s : ℝ ↦ (s / t) * Real.exp (-s ^ 2)).intervalIntegrable t M
    have hi0 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume 0 t :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s ^ 2)).intervalIntegrable 0 t
    have hsplit : TauCeti.Real.erf M - TauCeti.Real.erf t =
        (2 / √Real.pi) * ∫ s in t..M, Real.exp (-s ^ 2) := by
      rw [TauCeti.Real.erf_def, TauCeti.Real.erf_def, ← mul_sub]; congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hint1]; ring
    have hle := intervalIntegral.integral_mono_on hM hint1 hint2 fun s hs ↦
      le_mul_of_one_le_left (Real.exp_pos _).le ((one_le_div ht).mpr hs.1)
    have hd : ∀ s ∈ Set.uIcc t M, HasDerivAt (fun y : ℝ ↦ -Real.exp (-y ^ 2) / (2 * t))
        ((s / t) * Real.exp (-s ^ 2)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-(2 * s)) s := by
        convert (hasDerivAt_pow 2 s).neg using 1; ring
      convert (h1.exp.neg.div_const (2 * t)) using 1; field_simp
    have h2 : ∫ s in t..M, Real.exp (-s ^ 2) ≤ Real.exp (-t ^ 2) / (2 * t) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2] at hle
      exact hle.trans (by
        calc (-Real.exp (-M ^ 2) / (2 * t) - -Real.exp (-t ^ 2) / (2 * t))
            = (Real.exp (-t ^ 2) - Real.exp (-M ^ 2)) / (2 * t) := by ring
          _ ≤ Real.exp (-t ^ 2) / (2 * t) :=
            div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (by positivity))
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp)
  have h1 := le_of_tendsto (TauCeti.Real.tendsto_erf_atTop.sub_const _)
    (eventually_atTop.mpr ⟨t, hbound⟩)
  exact (mul_le_mul_of_nonneg_left h1 ht.le).trans_eq (by field_simp)

/-- Property (iii): for `0 < ε`, `NeuralNetwork.relu x < reluSmoothErf ε x` everywhere. -/
theorem relu_lt_reluSmoothErf {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    NeuralNetwork.relu x < reluSmoothErf ε x := by
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hnonneg : ∀ y : ℝ, 0 ≤ reluSmoothErf ε y := fun y ↦ by
    let γ : ℝ := 2 * √Real.pi * ε
    have hγ : 0 < γ := by positivity
    rw [reluSmoothErf_def]
    change 0 ≤ (y + y * TauCeti.Real.erf (y / γ) + γ / √Real.pi * Real.exp (-(y / γ) ^ 2)) / 2
    rcases le_or_gt 0 y with hy | hy
    · have h1 : 0 ≤ 1 + TauCeti.Real.erf (y / γ) := by
        linarith [TauCeti.Real.neg_one_lt_erf (y / γ)]
      have h2 : 0 ≤ y * (1 + TauCeti.Real.erf (y / γ)) := mul_nonneg hy h1
      have h3 : 0 ≤ γ / √Real.pi * Real.exp (-(y / γ) ^ 2) := by positivity
      linarith
    · let t : ℝ := -y / γ
      have ht : 0 < t := div_pos (neg_pos.mpr hy) hγ
      have hy_eq : y = -(γ * t) := by dsimp [t]; field_simp
      rw [show y / γ = -t by dsimp [t]; ring, TauCeti.Real.erf_neg, neg_sq,
        show y + y * (-TauCeti.Real.erf t) + γ / √Real.pi * Real.exp (-t ^ 2) =
          γ * (Real.exp (-t ^ 2) / √Real.pi - t * (1 - TauCeti.Real.erf t)) by rw [hy_eq]; ring]
      exact div_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr (mul_one_sub_erf_le ht))) (by norm_num)
  have hpos : ∀ y : ℝ, 0 < reluSmoothErf ε y := fun y ↦
    (hnonneg (y - 1)).trans_lt (strictMono_reluSmoothErf hε (by linarith))
  exact max_lt (by linarith [reluSmoothErf_sub_neg ε x, hpos (-x)]) (hpos x)

/-- Weak dominance: for `0 < ε`, `NeuralNetwork.relu x ≤ reluSmoothErf ε x`. -/
theorem relu_le_reluSmoothErf {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    NeuralNetwork.relu x ≤ reluSmoothErf ε x := (relu_lt_reluSmoothErf hε x).le

/-- Value at zero: `reluSmoothErf ε 0 = ε`. -/
@[simp, grind =]
theorem reluSmoothErf_zero (ε : ℝ) : reluSmoothErf ε 0 = ε := by
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp [reluSmoothErf_def]; field_simp

/-- Property (iv): pointwise bound `|relu x - reluSmoothErf ε x| ≤ ε` for `0 < ε`. -/
theorem abs_relu_sub_reluSmoothErf_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |NeuralNetwork.relu x - reluSmoothErf ε x| ≤ ε :=
  abs_relu_sub_le_of_props (strictMono_reluSmoothErf hε).monotone
    (reluSmoothErf_sub_neg ε) (relu_lt_reluSmoothErf hε) (reluSmoothErf_zero ε) x

/-- Property (iv): `⨆ x, |relu x - reluSmoothErf ε x| = ε` for `0 < ε`. -/
theorem iSup_abs_relu_sub_reluSmoothErf {ε : ℝ} (hε : 0 < ε) :
    (⨆ x : ℝ, |NeuralNetwork.relu x - reluSmoothErf ε x|) = ε :=
  iSup_abs_relu_sub_of_props (abs_relu_sub_reluSmoothErf_le hε) (reluSmoothErf_zero ε) hε.le

/-- Property (iv): `eLpNorm (fun x ↦ relu x - reluSmoothErf ε x) ⊤ volume = ENNReal.ofReal ε`
for `0 < ε`. -/
theorem eLpNorm_relu_sub_reluSmoothErf {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun x ↦ NeuralNetwork.relu x - reluSmoothErf ε x) ⊤ volume = ENNReal.ofReal ε :=
  eLpNorm_relu_sub_of_props (contDiff_reluSmoothErf ε).continuous
    (abs_relu_sub_reluSmoothErf_le hε) (reluSmoothErf_zero ε) hε.le

/-- Every feedforward neural network activated by `reluSmoothErf ε` is `ContDiff ℝ k`
for every regularity order `k` (including `k = ⊤`). -/
theorem contDiff_realize_reluSmoothErf (Φ : NeuralNetwork.ANN) (ε : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Φ.realize (reluSmoothErf ε)) :=
  Φ.contDiff_realize ((contDiff_reluSmoothErf ε).of_le le_top)

end ErfFamily

end Papers.arxiv_2303_11617
