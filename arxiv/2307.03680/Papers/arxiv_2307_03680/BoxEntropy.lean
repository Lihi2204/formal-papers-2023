module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henryk Gzyl, "Ill-posed linear inverse
   problems with box constraints: A new convex optimization approach", arXiv:2307.03680,
   https://arxiv.org/abs/2307.03680. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Reference Measure, Moment Generating Function, and Box Entropy

This module formalizes Section 1 (Preliminaries, reference product measure, Laplace transform,
moment generating function, and Legendre–Fenchel dual) of Henryk Gzyl, *Ill-posed linear inverse
problems with box constraints: A new convex optimization approach* (`arXiv:2307.03680`), under
standard Lean axioms.

## Main declarations

### Reference measure and Laplace transform
* `Papers.arxiv_2307_03680.boxRefMeasure1D` and `Papers.arxiv_2307_03680.boxRefMeasure`:
  the two-point Dirac reference measure $\delta_a + \delta_b$ on $\mathbb{R}$ and its product
  measure $\bigotimes_j (\delta_{a_j} + \delta_{b_j})$ on $\mathbb{R}^\iota$.
* `Papers.arxiv_2307_03680.integral_boxRefMeasure1D` and
  `Papers.arxiv_2307_03680.laplaceTransform_boxRefMeasure`: integration against the 1D reference
  measure and the multi-dimensional Laplace transform
  $\int \exp(\langle \tau, \xi \rangle)\, dQ(\xi) = \prod_j (e^{a_j \tau_j} + e^{b_j \tau_j})$.

### Moment generating function and gradient bijection
* `Papers.arxiv_2307_03680.mgf1D`, `Papers.arxiv_2307_03680.mgfDeriv1D`, and
  `Papers.arxiv_2307_03680.mgfInv1D`: the 1D log-Laplace moment generating function
  $M(\tau) = \ln(e^{a\tau} + e^{b\tau})$, its derivative $M'(\tau)$, and its explicit inverse
  $(M')^{-1}(\xi) = \frac{1}{b - a} \ln\bigl(\frac{\xi - a}{b - \xi}\bigr)$.
* `Papers.arxiv_2307_03680.bijOn_mgfDeriv1D`,
  `Papers.arxiv_2307_03680.tendsto_mgfDeriv1D_atTop`, and
  `Papers.arxiv_2307_03680.tendsto_mgfDeriv1D_atBot`: smoothness, strict convexity of $M$,
  strict monotonicity and bijectivity of $M' : \mathbb{R} \to (a, b)$, and endpoint limits.
* `Papers.arxiv_2307_03680.mgf`, `Papers.arxiv_2307_03680.mgfGrad`,
  `Papers.arxiv_2307_03680.mgfInv`, `Papers.arxiv_2307_03680.hasGradientAt_mgf`,
  `Papers.arxiv_2307_03680.strictConvexOn_mgf`, and `Papers.arxiv_2307_03680.bijOn_mgfGrad`:
  the multi-dimensional moment generating function, its gradient on `EuclideanSpace ℝ ι`, strict
  convexity, and bijectivity onto the open box $\prod_j (a_j, b_j)$.

### Legendre–Fenchel dual (box entropy)
* `Papers.arxiv_2307_03680.boxEntropy1D`,
  `Papers.arxiv_2307_03680.fenchelConjugate_mgf1D_eq`, and
  `Papers.arxiv_2307_03680.fenchelConjugate_mgf1D_eq_top`: the 1D box entropy
  $\psi(\xi) = \frac{\xi - a}{b - a}\ln\bigl(\frac{\xi - a}{b - a}\bigr) +
  \frac{b - \xi}{b - a}\ln\bigl(\frac{b - \xi}{b - a}\bigr)$ as the Legendre–Fenchel conjugate of
  `mgf1D` on $[a, b]$ (taking value $+\infty$ outside $[a, b]$), together with Fenchel–Young
  inequalities, interior derivative, and strict convexity on $[a, b]$.
* `Papers.arxiv_2307_03680.boxEntropy`, `Papers.arxiv_2307_03680.fenchelConjugate_mgf_eq`,
  `Papers.arxiv_2307_03680.fenchelConjugate_mgf_eq_top`,
  `Papers.arxiv_2307_03680.hasGradientAt_boxEntropy`,
  `Papers.arxiv_2307_03680.mgfGrad_gradient_boxEntropy`,
  `Papers.arxiv_2307_03680.gradient_boxEntropy_mgfGrad`, and
  `Papers.arxiv_2307_03680.strictConvexOn_boxEntropy`: the multi-dimensional box entropy as the
  Legendre–Fenchel conjugate of `mgf` with respect to `innerₗ (EuclideanSpace ℝ ι)`, its gradient
  reciprocity with `mgfGrad`, and strict convexity on $\prod_j [a_j, b_j]$.

## Source correspondence

Formalizes Section 1 of `main.tex` (`arXiv:2307.03680`), covering
the reference product measure and Laplace transform, the moment generating function and its
coordinatewise bijection onto the open box, and the Legendre–Fenchel dual computation and
derivative reciprocity.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_03680

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Reference product measure and Laplace transform -/

/-- The 1D reference measure `δ_a + δ_b` supported on the endpoints `{a, b}` of an interval. -/
def boxRefMeasure1D (a b : ℝ) : Measure ℝ :=
  Measure.dirac a + Measure.dirac b

/-- Definitional unfolding of `boxRefMeasure1D`. -/
theorem boxRefMeasure1D_def (a b : ℝ) :
    boxRefMeasure1D a b = Measure.dirac a + Measure.dirac b :=
  rfl

/-- Evaluation of `boxRefMeasure1D` on a measurable set. -/
@[simp, grind =]
theorem boxRefMeasure1D_apply (a b : ℝ) (s : Set ℝ) :
    boxRefMeasure1D a b s = s.indicator 1 a + s.indicator 1 b := by
  simp [boxRefMeasure1D]

/-- The 1D two-point reference measure `boxRefMeasure1D a b` is a finite measure. -/
instance instIsFiniteMeasureBoxRefMeasure1D (a b : ℝ) :
    IsFiniteMeasure (boxRefMeasure1D a b) := by
  rw [boxRefMeasure1D_def]
  infer_instance

/-- Integration against `boxRefMeasure1D a b` sums the values at `a` and `b`. -/
theorem integral_boxRefMeasure1D (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(boxRefMeasure1D a b) = f a + f b := by
  rw [boxRefMeasure1D_def,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]

/-- The product reference measure `⨂ j, (δ_{a j} + δ_{b j})` on `ι → ℝ`. -/
def boxRefMeasure {ι : Type*} [Fintype ι] (a b : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun j => boxRefMeasure1D (a j) (b j)

/-- Definitional unfolding of `boxRefMeasure`. -/
theorem boxRefMeasure_def {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    boxRefMeasure a b = Measure.pi fun j => boxRefMeasure1D (a j) (b j) :=
  rfl

/-- Evaluation of `boxRefMeasure` on a set. -/
@[simp, grind =]
theorem boxRefMeasure_apply {ι : Type*} [Fintype ι] (a b : ι → ℝ) (s : Set (ι → ℝ)) :
    boxRefMeasure a b s = Measure.pi (fun j => boxRefMeasure1D (a j) (b j)) s :=
  rfl

/-- The product reference measure `boxRefMeasure a b` is a finite measure. -/
instance instIsFiniteMeasureBoxRefMeasure {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    IsFiniteMeasure (boxRefMeasure a b) := by
  rw [boxRefMeasure_def]
  infer_instance

/-- The Laplace transform of `boxRefMeasure a b` factors into
`∏ j, (exp (a j * τ j) + exp (b j * τ j))`. -/
theorem laplaceTransform_boxRefMeasure {ι : Type*} [Fintype ι] (a b τ : ι → ℝ) :
    ∫ ξ, Real.exp (∑ j, τ j * ξ j) ∂(boxRefMeasure a b) =
      ∏ j, (Real.exp (a j * τ j) + Real.exp (b j * τ j)) := by
  rw [boxRefMeasure_def]
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun j x => Real.exp (τ j * x))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [integral_boxRefMeasure1D]
  ring_nf

/-! ### Moment generating function and gradient bijection -/

/-- The 1D cumulant/moment generating function `M(τ) = log (exp (a * τ) + exp (b * τ))`. -/
def mgf1D (a b τ : ℝ) : ℝ :=
  Real.log (Real.exp (a * τ) + Real.exp (b * τ))

/-- Definitional unfolding of `mgf1D`. -/
theorem mgf1D_def (a b τ : ℝ) :
    mgf1D a b τ = Real.log (Real.exp (a * τ) + Real.exp (b * τ)) :=
  rfl

/-- Evaluation of `mgf1D`. -/
@[simp, grind =]
theorem mgf1D_apply (a b τ : ℝ) :
    mgf1D a b τ = Real.log (Real.exp (a * τ) + Real.exp (b * τ)) :=
  rfl

private theorem exp_add_exp_pos (a b τ : ℝ) :
    0 < Real.exp (a * τ) + Real.exp (b * τ) :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem exp_add_exp_ne_zero (a b τ : ℝ) :
    Real.exp (a * τ) + Real.exp (b * τ) ≠ 0 :=
  (exp_add_exp_pos a b τ).ne'

/-- The 1D moment generating function `mgf1D a b` is smooth (`C^∞`). -/
theorem contDiff_mgf1D (a b : ℝ) : ContDiff ℝ ⊤ (mgf1D a b) := by
  refine ContDiff.log ?_ fun τ => exp_add_exp_ne_zero a b τ
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- The 1D moment generating function `mgf1D a b` is differentiable everywhere. -/
theorem differentiable_mgf1D (a b : ℝ) : Differentiable ℝ (mgf1D a b) :=
  (contDiff_mgf1D a b).differentiable (by simp)

/-- The derivative `M'(τ) = (a * exp (a * τ) + b * exp (b * τ)) / (exp (a * τ) + exp (b * τ))`
of `mgf1D a b`. -/
def mgfDeriv1D (a b τ : ℝ) : ℝ :=
  (a * Real.exp (a * τ) + b * Real.exp (b * τ)) / (Real.exp (a * τ) + Real.exp (b * τ))

/-- Definitional unfolding of `mgfDeriv1D`. -/
theorem mgfDeriv1D_def (a b τ : ℝ) :
    mgfDeriv1D a b τ =
      (a * Real.exp (a * τ) + b * Real.exp (b * τ)) / (Real.exp (a * τ) + Real.exp (b * τ)) :=
  rfl

/-- Evaluation of `mgfDeriv1D`. -/
@[simp, grind =]
theorem mgfDeriv1D_apply (a b τ : ℝ) :
    mgfDeriv1D a b τ =
      (a * Real.exp (a * τ) + b * Real.exp (b * τ)) / (Real.exp (a * τ) + Real.exp (b * τ)) :=
  rfl

/-- `mgf1D a b` has derivative `mgfDeriv1D a b τ` at every `τ : ℝ`. -/
theorem hasDerivAt_mgf1D (a b τ : ℝ) :
    HasDerivAt (mgf1D a b) (mgfDeriv1D a b τ) τ := by
  have ha : HasDerivAt (fun t => Real.exp (a * t)) (a * Real.exp (a * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul a).exp
  have hb : HasDerivAt (fun t => Real.exp (b * t)) (b * Real.exp (b * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul b).exp
  exact (ha.add hb).log (exp_add_exp_ne_zero a b τ)

/-- The derivative of `mgf1D a b` at `τ` is `mgfDeriv1D a b τ`. -/
theorem deriv_mgf1D (a b τ : ℝ) :
    deriv (mgf1D a b) τ = mgfDeriv1D a b τ :=
  (hasDerivAt_mgf1D a b τ).deriv

/-- `mgfDeriv1D a b` is smooth (`C^∞`). -/
theorem contDiff_mgfDeriv1D (a b : ℝ) : ContDiff ℝ ⊤ (mgfDeriv1D a b) := by
  refine ContDiff.div ?_ ?_ fun τ => exp_add_exp_ne_zero a b τ
  · exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  · exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Distance from `mgfDeriv1D a b τ` to the left endpoint `a`. -/
theorem mgfDeriv1D_sub_left (a b τ : ℝ) :
    mgfDeriv1D a b τ - a =
      (b - a) * Real.exp (b * τ) / (Real.exp (a * τ) + Real.exp (b * τ)) := by
  rw [mgfDeriv1D_def]
  have hne := exp_add_exp_ne_zero a b τ
  field_simp [hne]
  ring

/-- Distance from the right endpoint `b` to `mgfDeriv1D a b τ`. -/
theorem right_sub_mgfDeriv1D (a b τ : ℝ) :
    b - mgfDeriv1D a b τ =
      (b - a) * Real.exp (a * τ) / (Real.exp (a * τ) + Real.exp (b * τ)) := by
  rw [mgfDeriv1D_def]
  have hne := exp_add_exp_ne_zero a b τ
  field_simp [hne]
  ring

/-- When `a < b`, `mgfDeriv1D a b τ` lies strictly inside `(a, b)`. -/
theorem mgfDeriv1D_mem_Ioo {a b : ℝ} (h : a < b) (τ : ℝ) :
    mgfDeriv1D a b τ ∈ Set.Ioo a b := by
  have hba : 0 < b - a := sub_pos.mpr h
  have hden : 0 < Real.exp (a * τ) + Real.exp (b * τ) := exp_add_exp_pos a b τ
  constructor
  · rw [← sub_pos, mgfDeriv1D_sub_left]
    positivity
  · rw [← sub_pos, right_sub_mgfDeriv1D]
    positivity

/-- Ratio identity `(mgfDeriv1D a b τ - a) / (b - mgfDeriv1D a b τ) = exp ((b - a) * τ)`
for `a < b`. -/
theorem div_mgfDeriv1D_eq_exp {a b : ℝ} (h : a < b) (τ : ℝ) :
    (mgfDeriv1D a b τ - a) / (b - mgfDeriv1D a b τ) = Real.exp ((b - a) * τ) := by
  rw [mgfDeriv1D_sub_left, right_sub_mgfDeriv1D]
  have hba : b - a ≠ 0 := (sub_pos.mpr h).ne'
  have hden : Real.exp (a * τ) + Real.exp (b * τ) ≠ 0 := exp_add_exp_ne_zero a b τ
  have ha : Real.exp (a * τ) ≠ 0 := Real.exp_ne_zero _
  rw [div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ hba, ← Real.exp_sub]
  ring_nf

/-- Explicit inverse `(M')⁻¹(ξ) = (1 / (b - a)) * log ((ξ - a) / (b - ξ))` on `(a, b)`. -/
def mgfInv1D (a b ξ : ℝ) : ℝ :=
  (1 / (b - a)) * Real.log ((ξ - a) / (b - ξ))

/-- Definitional unfolding of `mgfInv1D`. -/
theorem mgfInv1D_def (a b ξ : ℝ) :
    mgfInv1D a b ξ = (1 / (b - a)) * Real.log ((ξ - a) / (b - ξ)) :=
  rfl

/-- Evaluation of `mgfInv1D`. -/
@[simp, grind =]
theorem mgfInv1D_apply (a b ξ : ℝ) :
    mgfInv1D a b ξ = (1 / (b - a)) * Real.log ((ξ - a) / (b - ξ)) :=
  rfl

/-- `mgfInv1D a b` is a left inverse to `mgfDeriv1D a b` on `ℝ` when `a < b`. -/
theorem mgfInv1D_mgfDeriv1D {a b : ℝ} (h : a < b) (τ : ℝ) :
    mgfInv1D a b (mgfDeriv1D a b τ) = τ := by
  rw [mgfInv1D_def, div_mgfDeriv1D_eq_exp h, Real.log_exp]
  have hba : b - a ≠ 0 := (sub_pos.mpr h).ne'
  field_simp [hba]

/-- `mgfInv1D a b` is a right inverse to `mgfDeriv1D a b` on `(a, b)` when `a < b`. -/
theorem mgfDeriv1D_mgfInv1D {a b ξ : ℝ} (h : a < b) (hξ : ξ ∈ Set.Ioo a b) :
    mgfDeriv1D a b (mgfInv1D a b ξ) = ξ := by
  set τ := mgfInv1D a b ξ
  have hτ : τ = mgfInv1D a b ξ := rfl
  have hba : 0 < b - a := sub_pos.mpr h
  have hxa : 0 < ξ - a := sub_pos.mpr hξ.1
  have hbx : 0 < b - ξ := sub_pos.mpr hξ.2
  have hexp : Real.exp ((b - a) * τ) = (ξ - a) / (b - ξ) := by
    have hmul : (b - a) * τ = Real.log ((ξ - a) / (b - ξ)) := by
      rw [hτ, mgfInv1D_def]
      field_simp [hba.ne']
    rw [hmul, Real.exp_log (div_pos hxa hbx)]
  have hsub : mgfDeriv1D a b τ - a = ξ - a := by
    rw [mgfDeriv1D_sub_left]
    have ha : Real.exp (a * τ) ≠ 0 := Real.exp_ne_zero _
    have hsplit : Real.exp (b * τ) = Real.exp ((b - a) * τ) * Real.exp (a * τ) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit, hexp]
    field_simp [ha, hbx.ne']
    ring
  linarith

private theorem hasDerivAt_mgfDeriv1D (a b τ : ℝ) :
    HasDerivAt (mgfDeriv1D a b)
      ((b - a) ^ 2 * Real.exp ((a + b) * τ) / (Real.exp (a * τ) + Real.exp (b * τ)) ^ 2) τ := by
  have ha : HasDerivAt (fun t => Real.exp (a * t)) (a * Real.exp (a * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul a).exp
  have hb : HasDerivAt (fun t => Real.exp (b * t)) (b * Real.exp (b * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul b).exp
  have hnum : HasDerivAt (fun t => a * Real.exp (a * t) + b * Real.exp (b * t))
      (a * (a * Real.exp (a * τ)) + b * (b * Real.exp (b * τ))) τ :=
    (ha.const_mul a).add (hb.const_mul b)
  have hden : HasDerivAt (fun t => Real.exp (a * t) + Real.exp (b * t))
      (a * Real.exp (a * τ) + b * Real.exp (b * τ)) τ :=
    ha.add hb
  refine (hnum.div hden (exp_add_exp_ne_zero a b τ)).congr_deriv ?_
  have hexp : Real.exp ((a + b) * τ) = Real.exp (a * τ) * Real.exp (b * τ) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  ring

/-- When `a < b`, `mgfDeriv1D a b` is strictly increasing on `ℝ`. -/
theorem strictMono_mgfDeriv1D {a b : ℝ} (h : a < b) :
    StrictMono (mgfDeriv1D a b) := by
  refine strictMono_of_deriv_pos fun τ => ?_
  rw [(hasDerivAt_mgfDeriv1D a b τ).deriv]
  have hba : 0 < b - a := sub_pos.mpr h
  have hden : 0 < Real.exp (a * τ) + Real.exp (b * τ) := exp_add_exp_pos a b τ
  positivity

/-- When `a < b`, `mgf1D a b` is strictly convex on `ℝ`. -/
theorem strictConvexOn_mgf1D {a b : ℝ} (h : a < b) :
    StrictConvexOn ℝ Set.univ (mgf1D a b) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (differentiable_mgf1D a b).continuous ?_
  have hfun : deriv (mgf1D a b) = mgfDeriv1D a b := funext (deriv_mgf1D a b)
  rw [hfun]
  exact strictMono_mgfDeriv1D h

/-- When `a < b`, `mgfDeriv1D a b` is a bijection from `ℝ` onto `(a, b)`. -/
theorem bijOn_mgfDeriv1D {a b : ℝ} (h : a < b) :
    Set.BijOn (mgfDeriv1D a b) Set.univ (Set.Ioo a b) :=
  ⟨fun τ _ => mgfDeriv1D_mem_Ioo h τ,
   fun _ _ _ _ hEq => (strictMono_mgfDeriv1D h).injective hEq,
   fun ξ hξ => ⟨mgfInv1D a b ξ, Set.mem_univ _, mgfDeriv1D_mgfInv1D h hξ⟩⟩

/-- As `τ → +∞`, `mgfDeriv1D a b τ` converges to `b` when `a < b`. -/
theorem tendsto_mgfDeriv1D_atTop {a b : ℝ} (h : a < b) :
    Tendsto (mgfDeriv1D a b) atTop (𝓝 b) := by
  have hsub : a - b < 0 := sub_neg.mpr h
  have hexp : Tendsto (fun τ => Real.exp ((a - b) * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hsub)
  have hnum : Tendsto (fun τ => a * Real.exp ((a - b) * τ) + b) atTop (𝓝 (a * 0 + b)) :=
    (hexp.const_mul a).add tendsto_const_nhds
  have hden : Tendsto (fun τ => Real.exp ((a - b) * τ) + 1) atTop (𝓝 (0 + 1)) :=
    hexp.add tendsto_const_nhds
  have hdiv : Tendsto
      (fun τ => (a * Real.exp ((a - b) * τ) + b) / (Real.exp ((a - b) * τ) + 1))
      atTop (𝓝 ((a * 0 + b) / (0 + 1))) :=
    hnum.div hden (by norm_num)
  have hlim : (a * 0 + b) / (0 + 1) = b := by ring
  rw [hlim] at hdiv
  refine hdiv.congr fun τ => ?_
  rw [mgfDeriv1D_def]
  have hb : Real.exp (b * τ) ≠ 0 := Real.exp_ne_zero _
  have hsplit : Real.exp (a * τ) = Real.exp ((a - b) * τ) * Real.exp (b * τ) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit]
  field_simp [hb]

/-- As `τ → -∞`, `mgfDeriv1D a b τ` converges to `a` when `a < b`. -/
theorem tendsto_mgfDeriv1D_atBot {a b : ℝ} (h : a < b) :
    Tendsto (mgfDeriv1D a b) atBot (𝓝 a) := by
  have hsub : 0 < b - a := sub_pos.mpr h
  have hexp : Tendsto (fun τ => Real.exp ((b - a) * τ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hsub)
  have hnum : Tendsto (fun τ => a + b * Real.exp ((b - a) * τ)) atBot (𝓝 (a + b * 0)) :=
    tendsto_const_nhds.add (hexp.const_mul b)
  have hden : Tendsto (fun τ => 1 + Real.exp ((b - a) * τ)) atBot (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  have hdiv : Tendsto
      (fun τ => (a + b * Real.exp ((b - a) * τ)) / (1 + Real.exp ((b - a) * τ)))
      atBot (𝓝 ((a + b * 0) / (1 + 0))) :=
    hnum.div hden (by norm_num)
  have hlim : (a + b * 0) / (1 + 0) = a := by ring
  rw [hlim] at hdiv
  refine hdiv.congr fun τ => ?_
  rw [mgfDeriv1D_def]
  have ha : Real.exp (a * τ) ≠ 0 := Real.exp_ne_zero _
  have hsplit : Real.exp (b * τ) = Real.exp ((b - a) * τ) * Real.exp (a * τ) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit]
  field_simp [ha]

/-- Multi-dimensional moment generating function `M(τ) = ∑ j, mgf1D (a j) (b j) (τ j)`. -/
def mgf {ι : Type*} [Fintype ι] (a b τ : ι → ℝ) : ℝ :=
  ∑ j, mgf1D (a j) (b j) (τ j)

/-- Definitional unfolding of `mgf`. -/
theorem mgf_def {ι : Type*} [Fintype ι] (a b τ : ι → ℝ) :
    mgf a b τ = ∑ j, mgf1D (a j) (b j) (τ j) :=
  rfl

/-- Evaluation of `mgf`. -/
@[simp, grind =]
theorem mgf_apply {ι : Type*} [Fintype ι] (a b τ : ι → ℝ) :
    mgf a b τ = ∑ j, mgf1D (a j) (b j) (τ j) :=
  rfl

/-- Coordinatewise gradient of `mgf`: `mgfGrad a b τ j = mgfDeriv1D (a j) (b j) (τ j)`. -/
def mgfGrad {ι : Type*} (a b τ : ι → ℝ) (j : ι) : ℝ :=
  mgfDeriv1D (a j) (b j) (τ j)

/-- Definitional unfolding of `mgfGrad`. -/
theorem mgfGrad_def {ι : Type*} (a b τ : ι → ℝ) (j : ι) :
    mgfGrad a b τ j = mgfDeriv1D (a j) (b j) (τ j) :=
  rfl

/-- Evaluation of `mgfGrad`. -/
@[simp, grind =]
theorem mgfGrad_apply {ι : Type*} (a b τ : ι → ℝ) (j : ι) :
    mgfGrad a b τ j = mgfDeriv1D (a j) (b j) (τ j) :=
  rfl

/-- Coordinatewise inverse gradient `mgfInv a b ξ j = mgfInv1D (a j) (b j) (ξ j)`. -/
def mgfInv {ι : Type*} (a b ξ : ι → ℝ) (j : ι) : ℝ :=
  mgfInv1D (a j) (b j) (ξ j)

/-- Definitional unfolding of `mgfInv`. -/
theorem mgfInv_def {ι : Type*} (a b ξ : ι → ℝ) (j : ι) :
    mgfInv a b ξ j = mgfInv1D (a j) (b j) (ξ j) :=
  rfl

/-- Evaluation of `mgfInv`. -/
@[simp, grind =]
theorem mgfInv_apply {ι : Type*} (a b ξ : ι → ℝ) (j : ι) :
    mgfInv a b ξ j = mgfInv1D (a j) (b j) (ξ j) :=
  rfl

private def coordProjL {ι : Type*} (j : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ : ι => ℝ) j

private theorem hasGradientAt_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (hf : ∀ j, HasDerivAt (f j) (f' j) (x j)) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι => ∑ j, f j (y j)) (WithLp.toLp 2 f') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) := (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ ι => ∑ j, f j (y j))
      (∑ j, f' j • (coordProjL j).comp e) x := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact (hf j).comp_hasFDerivAt x ((coordProjL j).comp e).hasFDerivAt
  convert hsum using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, coordProjL, e,
    mul_comm]

private theorem strictConvexOn_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (s : ι → Set ℝ) (hf : ∀ j, StrictConvexOn ℝ (s j) (f j)) :
    StrictConvexOn ℝ {x : ι → ℝ | ∀ j, x j ∈ s j} (fun x => ∑ j, f j (x j)) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy u v hu hv huv j
    exact (hf j).1 (hx j) (hy j) hu hv huv
  · intro x hx y hy hxy u v hu hv huv
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · intro j _
      exact (hf j).convexOn.2 (hx j) (hy j) hu.le hv.le huv
    · exact (hf j₀).2 (hx j₀) (hy j₀) hj₀ hu hv huv

/-- Fréchet derivative of `mgf a b` on `ι → ℝ`. -/
theorem hasFDerivAt_mgf {ι : Type*} [Fintype ι] (a b τ : ι → ℝ) :
    HasFDerivAt (mgf a b)
      (∑ j, mgfGrad a b τ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) τ := by
  refine HasFDerivAt.fun_sum fun j _ => ?_
  exact (hasDerivAt_mgf1D (a j) (b j) (τ j)).comp_hasFDerivAt (h₂ := mgf1D (a j) (b j)) τ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt

/-- Gradient of `mgf a b` on `EuclideanSpace ℝ ι`. -/
theorem hasGradientAt_mgf {ι : Type*} [Fintype ι] (a b : ι → ℝ) (τ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun x : EuclideanSpace ℝ ι => mgf a b x) (WithLp.toLp 2 (mgfGrad a b τ)) τ :=
  hasGradientAt_sum (fun j t => mgf1D (a j) (b j) t) (mgfGrad a b τ) τ
    fun j => hasDerivAt_mgf1D (a j) (b j) (τ j)

/-- `mgf a b` is smooth (`C^∞`) on `ι → ℝ`. -/
theorem contDiff_mgf {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ContDiff ℝ ⊤ (mgf a b) := by
  refine ContDiff.sum (s := Finset.univ) fun j _ => ?_
  exact (contDiff_mgf1D (a j) (b j)).comp (coordProjL j).contDiff

/-- When `∀ j, a j < b j`, `mgf a b` is strictly convex on `ι → ℝ`. -/
theorem strictConvexOn_mgf {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j) :
    StrictConvexOn ℝ Set.univ (mgf a b) := by
  have huniv : (Set.univ : Set (ι → ℝ)) = {x : ι → ℝ | ∀ j, x j ∈ (Set.univ : Set ℝ)} := by
    ext x
    simp
  rw [huniv]
  exact strictConvexOn_sum (fun j t => mgf1D (a j) (b j) t) (fun _ => Set.univ)
    fun j => strictConvexOn_mgf1D (h j)

/-- When `∀ j, a j < b j`, `mgfGrad a b` is a bijection from `ι → ℝ` onto the open box
`{ξ | ∀ j, ξ j ∈ Set.Ioo (a j) (b j)}`. -/
theorem bijOn_mgfGrad {ι : Type*} {a b : ι → ℝ} (h : ∀ j, a j < b j) :
    Set.BijOn (mgfGrad a b) Set.univ {ξ | ∀ j, ξ j ∈ Set.Ioo (a j) (b j)} :=
  ⟨fun τ _ j => mgfDeriv1D_mem_Ioo (h j) (τ j),
   fun _ _ _ _ hEq => funext fun j => (strictMono_mgfDeriv1D (h j)).injective (congr_fun hEq j),
   fun ξ hξ => ⟨mgfInv a b ξ, Set.mem_univ _, funext fun j => mgfDeriv1D_mgfInv1D (h j) (hξ j)⟩⟩

/-! ### Legendre–Fenchel dual (box entropy) -/

/-- The 1D box entropy
`ψ(ξ) = ((ξ - a) / (b - a)) * log ((ξ - a) / (b - a)) +
((b - ξ) / (b - a)) * log ((b - ξ) / (b - a))`. -/
def boxEntropy1D (a b ξ : ℝ) : ℝ :=
  ((ξ - a) / (b - a)) * Real.log ((ξ - a) / (b - a)) +
    ((b - ξ) / (b - a)) * Real.log ((b - ξ) / (b - a))

/-- Definitional unfolding of `boxEntropy1D`. -/
theorem boxEntropy1D_def (a b ξ : ℝ) :
    boxEntropy1D a b ξ =
      ((ξ - a) / (b - a)) * Real.log ((ξ - a) / (b - a)) +
        ((b - ξ) / (b - a)) * Real.log ((b - ξ) / (b - a)) :=
  rfl

/-- Evaluation of `boxEntropy1D`. -/
@[simp, grind =]
theorem boxEntropy1D_apply (a b ξ : ℝ) :
    boxEntropy1D a b ξ =
      ((ξ - a) / (b - a)) * Real.log ((ξ - a) / (b - a)) +
        ((b - ξ) / (b - a)) * Real.log ((b - ξ) / (b - a)) :=
  rfl

/-- `boxEntropy1D a b` vanishes at the left endpoint `a` when `a ≠ b`. -/
theorem boxEntropy1D_left {a b : ℝ} (h : a ≠ b) :
    boxEntropy1D a b a = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  simp [div_self hba]

/-- `boxEntropy1D a b` vanishes at the right endpoint `b` when `a ≠ b`. -/
theorem boxEntropy1D_right {a b : ℝ} (h : a ≠ b) :
    boxEntropy1D a b b = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  simp [div_self hba]

/-- `boxEntropy1D a b ξ ≤ 0` for `ξ ∈ [a, b]` when `a < b`. -/
theorem boxEntropy1D_nonpos {a b ξ : ℝ} (h : a < b) (hξ : ξ ∈ Set.Icc a b) :
    boxEntropy1D a b ξ ≤ 0 := by
  have hba : 0 < b - a := sub_pos.mpr h
  have hp0 : 0 ≤ (ξ - a) / (b - a) := div_nonneg (sub_nonneg.mpr hξ.1) hba.le
  have hp1 : (ξ - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hξ.2 a)
  have hq0 : 0 ≤ (b - ξ) / (b - a) := div_nonneg (sub_nonneg.mpr hξ.2) hba.le
  have hq1 : (b - ξ) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_left hξ.1 b)
  rw [boxEntropy1D_def]
  exact add_nonpos (Real.mul_log_nonpos hp0 hp1) (Real.mul_log_nonpos hq0 hq1)

private theorem sub_mgf1D_eq_boxEntropy1D_of_mem_Ioo {a b ξ : ℝ} (h : a < b)
    (hξ : ξ ∈ Set.Ioo a b) :
    ξ * mgfInv1D a b ξ - mgf1D a b (mgfInv1D a b ξ) = boxEntropy1D a b ξ := by
  set τ := mgfInv1D a b ξ
  have hτ : τ = mgfInv1D a b ξ := rfl
  have hba : 0 < b - a := sub_pos.mpr h
  have hxa : 0 < ξ - a := sub_pos.mpr hξ.1
  have hbx : 0 < b - ξ := sub_pos.mpr hξ.2
  have hexp : Real.exp ((b - a) * τ) = (ξ - a) / (b - ξ) := by
    have hmul : (b - a) * τ = Real.log ((ξ - a) / (b - ξ)) := by
      rw [hτ, mgfInv1D_def]
      field_simp [hba.ne']
    rw [hmul, Real.exp_log (div_pos hxa hbx)]
  have hsum : Real.exp (a * τ) + Real.exp (b * τ) = Real.exp (a * τ) * ((b - a) / (b - ξ)) := by
    have hsplit : Real.exp (b * τ) = Real.exp ((b - a) * τ) * Real.exp (a * τ) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit, hexp]
    field_simp [hbx.ne']
    ring
  have hlog : mgf1D a b τ = a * τ + Real.log ((b - a) / (b - ξ)) := by
    rw [mgf1D_def, hsum, Real.log_mul (Real.exp_ne_zero _) (div_pos hba hbx).ne', Real.log_exp]
  rw [hlog]
  have hlog1 : Real.log ((ξ - a) / (b - ξ)) =
      Real.log ((ξ - a) / (b - a)) - Real.log ((b - ξ) / (b - a)) := by
    rw [← Real.log_div (div_pos hxa hba).ne' (div_pos hbx hba).ne']
    congr 1
    field_simp [hba.ne', hbx.ne']
  have hlog2 : Real.log ((b - a) / (b - ξ)) = -Real.log ((b - ξ) / (b - a)) := by
    rw [← inv_div (b - ξ) (b - a), Real.log_inv]
  rw [boxEntropy1D_def]
  have htau : τ = (1 / (b - a)) *
      (Real.log ((ξ - a) / (b - a)) - Real.log ((b - ξ) / (b - a))) := by
    rw [hτ, mgfInv1D_def, hlog1]
  rw [htau, hlog2]
  field_simp [hba.ne']
  ring

private theorem sub_mgf1D_lt_of_ne {a b ξ τ : ℝ} (h : a < b) (hξ : ξ ∈ Set.Ioo a b)
    (hne : τ ≠ mgfInv1D a b ξ) :
    ξ * τ - mgf1D a b τ < boxEntropy1D a b ξ := by
  set τ₀ := mgfInv1D a b ξ
  rw [← sub_mgf1D_eq_boxEntropy1D_of_mem_Ioo h hξ]
  have hderiv : ∀ t, HasDerivAt (mgf1D a b) (mgfDeriv1D a b t) t := hasDerivAt_mgf1D a b
  have hder0 : mgfDeriv1D a b τ₀ = ξ := mgfDeriv1D_mgfInv1D h hξ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (mgf1D a b) (mgfDeriv1D a b) hlt
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t)
    have hcm : mgfDeriv1D a b c < ξ := hder0 ▸ strictMono_mgfDeriv1D h hc.2
    have hpos : 0 < τ₀ - τ := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hslope
    have hineq : mgf1D a b τ₀ - mgf1D a b τ < ξ * (τ₀ - τ) := by
      rw [← hslope]
      exact mul_lt_mul_of_pos_right hcm hpos
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (mgf1D a b) (mgfDeriv1D a b) hgt
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t)
    have hcm : ξ < mgfDeriv1D a b c := hder0 ▸ strictMono_mgfDeriv1D h hc.1
    have hpos : 0 < τ - τ₀ := sub_pos.mpr hgt
    rw [eq_div_iff hpos.ne'] at hslope
    have hineq : ξ * (τ - τ₀) < mgf1D a b τ - mgf1D a b τ₀ := by
      rw [← hslope]
      exact mul_lt_mul_of_pos_right hcm hpos
    linarith

private lemma mgf1D_eq_left_add (a b τ : ℝ) :
    mgf1D a b τ = a * τ + Real.log (1 + Real.exp ((b - a) * τ)) := by
  rw [mgf1D_def]
  have ha : Real.exp (a * τ) ≠ 0 := Real.exp_ne_zero _
  have hsplit : Real.exp (a * τ) + Real.exp (b * τ) =
      Real.exp (a * τ) * (1 + Real.exp ((b - a) * τ)) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    ring_nf
  rw [hsplit, Real.log_mul ha (by positivity), Real.log_exp]

private lemma mgf1D_eq_right_add (a b τ : ℝ) :
    mgf1D a b τ = b * τ + Real.log (Real.exp ((a - b) * τ) + 1) := by
  rw [mgf1D_def]
  have hb : Real.exp (b * τ) ≠ 0 := Real.exp_ne_zero _
  have hsplit : Real.exp (a * τ) + Real.exp (b * τ) =
      Real.exp (b * τ) * (Real.exp ((a - b) * τ) + 1) := by
    rw [mul_add, mul_one, ← Real.exp_add]
    ring_nf
  rw [hsplit, Real.log_mul hb (by positivity), Real.log_exp]

private theorem left_sub_mgf1D_lt_zero {a b : ℝ} (h : a < b) (τ : ℝ) :
    a * τ - mgf1D a b τ < 0 := by
  have hba : 0 < b - a := sub_pos.mpr h
  have hgt : 1 < 1 + Real.exp ((b - a) * τ) := lt_add_of_pos_right 1 (Real.exp_pos _)
  have hlog : 0 < Real.log (1 + Real.exp ((b - a) * τ)) := Real.log_pos hgt
  rw [mgf1D_eq_left_add]
  linarith

private theorem right_sub_mgf1D_lt_zero {a b : ℝ} (h : a < b) (τ : ℝ) :
    b * τ - mgf1D a b τ < 0 := by
  have hba : 0 < b - a := sub_pos.mpr h
  have hgt : 1 < Real.exp ((a - b) * τ) + 1 := lt_add_of_pos_left 1 (Real.exp_pos _)
  have hlog : 0 < Real.log (Real.exp ((a - b) * τ) + 1) := Real.log_pos hgt
  rw [mgf1D_eq_right_add]
  linarith

/-- Fenchel–Young inequality for `mgf1D` and `boxEntropy1D` on `[a, b]`. -/
theorem mul_sub_mgf1D_le_boxEntropy1D {a b ξ : ℝ} (h : a < b) (hξ : ξ ∈ Set.Icc a b) (τ : ℝ) :
    ξ * τ - mgf1D a b τ ≤ boxEntropy1D a b ξ := by
  rcases eq_or_lt_of_le hξ.1 with rfl | hlt1
  · rw [boxEntropy1D_left h.ne]
    exact (left_sub_mgf1D_lt_zero h τ).le
  · rcases eq_or_lt_of_le hξ.2 with rfl | hlt2
    · rw [boxEntropy1D_right h.ne]
      exact (right_sub_mgf1D_lt_zero h τ).le
    · by_cases htau : τ = mgfInv1D a b ξ
      · rw [htau, sub_mgf1D_eq_boxEntropy1D_of_mem_Ioo h ⟨hlt1, hlt2⟩]
      · exact (sub_mgf1D_lt_of_ne h ⟨hlt1, hlt2⟩ htau).le

/-- Fenchel–Young equality holds for `ξ ∈ [a, b]` if and only if `mgfDeriv1D a b τ = ξ`. -/
theorem mul_sub_mgf1D_eq_boxEntropy1D_iff {a b ξ : ℝ} (h : a < b) (hξ : ξ ∈ Set.Icc a b) (τ : ℝ) :
    ξ * τ - mgf1D a b τ = boxEntropy1D a b ξ ↔ mgfDeriv1D a b τ = ξ := by
  rcases eq_or_lt_of_le hξ.1 with rfl | hlt1
  · rw [boxEntropy1D_left h.ne]
    refine ⟨fun hEq => absurd hEq (left_sub_mgf1D_lt_zero h τ).ne, fun hEq => ?_⟩
    exact absurd hEq (mgfDeriv1D_mem_Ioo h τ).1.ne'
  · rcases eq_or_lt_of_le hξ.2 with rfl | hlt2
    · rw [boxEntropy1D_right h.ne]
      refine ⟨fun hEq => absurd hEq (right_sub_mgf1D_lt_zero h τ).ne, fun hEq => ?_⟩
      exact absurd hEq (mgfDeriv1D_mem_Ioo h τ).2.ne
    · have hIoo : ξ ∈ Set.Ioo a b := ⟨hlt1, hlt2⟩
      constructor
      · intro hEq
        by_contra hne
        have htau : τ ≠ mgfInv1D a b ξ := fun h1 => hne (h1 ▸ mgfDeriv1D_mgfInv1D h hIoo)
        exact (sub_mgf1D_lt_of_ne h hIoo htau).ne hEq
      · intro hEq
        have htau : τ = mgfInv1D a b ξ := by
          rw [← hEq, mgfInv1D_mgfDeriv1D h τ]
        rw [htau, sub_mgf1D_eq_boxEntropy1D_of_mem_Ioo h hIoo]

/-- For `ξ ∈ [a, b]` and `a < b`, the 1D Legendre–Fenchel conjugate of `mgf1D a b` equals
`boxEntropy1D a b ξ`. -/
theorem fenchelConjugate_mgf1D_eq {a b ξ : ℝ} (h : a < b) (hξ : ξ ∈ Set.Icc a b) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun τ => (mgf1D a b τ : EReal)) ξ =
      (boxEntropy1D a b ξ : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le _ fun τ => ?_
    rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff, mul_comm τ ξ]
    exact mul_sub_mgf1D_le_boxEntropy1D h hξ τ
  · rcases eq_or_lt_of_le hξ.1 with hxa | hlt1
    · rw [← hxa, boxEntropy1D_left h.ne]
      have hba : 0 < b - a := sub_pos.mpr h
      have hexp : Tendsto (fun τ => Real.exp ((b - a) * τ)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hba)
      have hlog : Tendsto (fun τ => -Real.log (1 + Real.exp ((b - a) * τ))) atBot
          (𝓝 (-Real.log (1 + 0))) :=
        ((tendsto_const_nhds.add hexp).log (by norm_num)).neg
      have hzero : -Real.log (1 + 0) = (0 : ℝ) := by simp
      rw [hzero] at hlog
      have htend : Tendsto
          (fun τ : ℝ => (((LinearMap.mul ℝ ℝ τ a : ℝ) : EReal) - (mgf1D a b τ : EReal)))
          atBot (𝓝 (0 : EReal)) := by
        refine (continuous_coe_real_ereal.tendsto 0).comp (hlog.congr fun τ => ?_)
        rw [LinearMap.mul_apply', mul_comm τ a, mgf1D_eq_left_add]
        ring
      exact le_of_tendsto' htend fun τ =>
        TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t => (mgf1D a b t : EReal)) τ a
    · rcases eq_or_lt_of_le hξ.2 with hxb | hlt2
      · rw [hxb, boxEntropy1D_right h.ne]
        have hsub : a - b < 0 := sub_neg.mpr h
        have hexp : Tendsto (fun τ => Real.exp ((a - b) * τ)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hsub)
        have hlog : Tendsto (fun τ => -Real.log (Real.exp ((a - b) * τ) + 1)) atTop
            (𝓝 (-Real.log (0 + 1))) :=
          ((hexp.add tendsto_const_nhds).log (by norm_num)).neg
        have hzero : -Real.log (0 + 1) = (0 : ℝ) := by simp
        rw [hzero] at hlog
        have htend : Tendsto
            (fun τ : ℝ => (((LinearMap.mul ℝ ℝ τ b : ℝ) : EReal) - (mgf1D a b τ : EReal)))
            atTop (𝓝 (0 : EReal)) := by
          refine (continuous_coe_real_ereal.tendsto 0).comp (hlog.congr fun τ => ?_)
          rw [LinearMap.mul_apply', mul_comm τ b, mgf1D_eq_right_add]
          ring
        exact le_of_tendsto' htend fun τ =>
          TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t => (mgf1D a b t : EReal)) τ b
      · have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
          (fun τ => (mgf1D a b τ : EReal)) (mgfInv1D a b ξ) ξ
        rwa [LinearMap.mul_apply', ← EReal.coe_sub, mul_comm (mgfInv1D a b ξ) ξ,
          sub_mgf1D_eq_boxEntropy1D_of_mem_Ioo h ⟨hlt1, hlt2⟩] at hle

/-- For `ξ ∉ [a, b]` and `a < b`, the 1D Legendre–Fenchel conjugate of `mgf1D a b` is `⊤`. -/
theorem fenchelConjugate_mgf1D_eq_top {a b ξ : ℝ} (h : a < b) (hξ : ξ ∉ Set.Icc a b) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun τ => (mgf1D a b τ : EReal)) ξ = ⊤ := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
  rcases hξ with hxa | hbx
  · have hxa' : ξ - a < 0 := sub_neg.mpr hxa
    have hba : 0 < b - a := sub_pos.mpr h
    have hlin : Tendsto (fun τ : ℝ => (ξ - a) * τ) atBot atTop :=
      tendsto_id.const_mul_atBot_of_neg hxa'
    have hexp : Tendsto (fun τ : ℝ => Real.exp ((b - a) * τ)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hba)
    have hlog : Tendsto (fun τ : ℝ => Real.log (1 + Real.exp ((b - a) * τ))) atBot
        (𝓝 (Real.log (1 + 0))) :=
      (tendsto_const_nhds.add hexp).log (by norm_num)
    have hsub : Tendsto (fun τ : ℝ => (ξ - a) * τ - Real.log (1 + Real.exp ((b - a) * τ)))
        atBot atTop :=
      hlin.atTop_add hlog.neg
    have htend : Tendsto
        (fun τ : ℝ => (((LinearMap.mul ℝ ℝ τ ξ : ℝ) : EReal) - (mgf1D a b τ : EReal)))
        atBot (𝓝 ⊤) := by
      refine EReal.tendsto_coe_atTop.comp (hsub.congr fun τ => ?_)
      rw [LinearMap.mul_apply', mul_comm τ ξ, mgf1D_eq_left_add]
      ring
    exact top_le_iff.mp (le_of_tendsto' htend fun τ =>
      TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t => (mgf1D a b t : EReal)) τ ξ)
  · have hxb' : 0 < ξ - b := sub_pos.mpr hbx
    have hab : a - b < 0 := sub_neg.mpr h
    have hlin : Tendsto (fun τ : ℝ => (ξ - b) * τ) atTop atTop :=
      tendsto_id.const_mul_atTop hxb'
    have hexp : Tendsto (fun τ : ℝ => Real.exp ((a - b) * τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hab)
    have hlog : Tendsto (fun τ : ℝ => Real.log (Real.exp ((a - b) * τ) + 1)) atTop
        (𝓝 (Real.log (0 + 1))) :=
      (hexp.add tendsto_const_nhds).log (by norm_num)
    have hsub : Tendsto (fun τ : ℝ => (ξ - b) * τ - Real.log (Real.exp ((a - b) * τ) + 1))
        atTop atTop :=
      hlin.atTop_add hlog.neg
    have htend : Tendsto
        (fun τ : ℝ => (((LinearMap.mul ℝ ℝ τ ξ : ℝ) : EReal) - (mgf1D a b τ : EReal)))
        atTop (𝓝 ⊤) := by
      refine EReal.tendsto_coe_atTop.comp (hsub.congr fun τ => ?_)
      rw [LinearMap.mul_apply', mul_comm τ ξ, mgf1D_eq_right_add]
      ring
    exact top_le_iff.mp (le_of_tendsto' htend fun τ =>
      TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (fun t => (mgf1D a b t : EReal)) τ ξ)

/-- On the open interval `(a, b)`, `boxEntropy1D a b` has derivative `mgfInv1D a b ξ`. -/
theorem hasDerivAt_boxEntropy1D {a b ξ : ℝ} (h : a < b) (hξ : ξ ∈ Set.Ioo a b) :
    HasDerivAt (boxEntropy1D a b) (mgfInv1D a b ξ) ξ := by
  have hba : 0 < b - a := sub_pos.mpr h
  have hxa : 0 < ξ - a := sub_pos.mpr hξ.1
  have hbx : 0 < b - ξ := sub_pos.mpr hξ.2
  have hp : HasDerivAt (fun x => (x - a) / (b - a)) (1 / (b - a)) ξ := by
    simpa using ((hasDerivAt_id ξ).sub_const a).div_const (b - a)
  have hq : HasDerivAt (fun x => (b - x) / (b - a)) (-1 / (b - a)) ξ := by
    simpa [neg_div] using ((hasDerivAt_const ξ b).sub (hasDerivAt_id ξ)).div_const (b - a)
  have hp_pos : (ξ - a) / (b - a) ≠ 0 := (div_pos hxa hba).ne'
  have hq_pos : (b - ξ) / (b - a) ≠ 0 := (div_pos hbx hba).ne'
  have h1 := (Real.hasDerivAt_mul_log hp_pos).comp ξ hp
  have h2 := (Real.hasDerivAt_mul_log hq_pos).comp ξ hq
  refine (h1.add h2).congr_deriv ?_
  rw [mgfInv1D_def]
  have hlog : Real.log ((ξ - a) / (b - ξ)) =
      Real.log ((ξ - a) / (b - a)) - Real.log ((b - ξ) / (b - a)) := by
    rw [← Real.log_div hp_pos hq_pos]
    congr 1
    field_simp [hba.ne', hbx.ne']
  rw [hlog]
  ring

/-- On `(a, b)`, the derivative of `boxEntropy1D a b` equals `mgfInv1D a b ξ`. -/
theorem deriv_boxEntropy1D {a b ξ : ℝ} (h : a < b) (hξ : ξ ∈ Set.Ioo a b) :
    deriv (boxEntropy1D a b) ξ = mgfInv1D a b ξ :=
  (hasDerivAt_boxEntropy1D h hξ).deriv

/-- When `a < b`, `boxEntropy1D a b` is strictly convex on `[a, b]`. -/
theorem strictConvexOn_boxEntropy1D {a b : ℝ} (h : a < b) :
    StrictConvexOn ℝ (Set.Icc a b) (boxEntropy1D a b) := by
  have hcont : Continuous (boxEntropy1D a b) := by
    have hp : Continuous fun x : ℝ => (x - a) / (b - a) :=
      (continuous_id.sub continuous_const).div_const _
    have hq : Continuous fun x : ℝ => (b - x) / (b - a) :=
      (continuous_const.sub continuous_id).div_const _
    exact (Real.continuous_mul_log.comp hp).add (Real.continuous_mul_log.comp hq)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc a b) hcont.continuousOn ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [deriv_boxEntropy1D h hx, deriv_boxEntropy1D h hy]
  rw [← (strictMono_mgfDeriv1D h).lt_iff_lt, mgfDeriv1D_mgfInv1D h hx, mgfDeriv1D_mgfInv1D h hy]
  exact hxy

/-- Multi-dimensional box entropy `Ψ(ξ) = ∑ j, boxEntropy1D (a j) (b j) (ξ j)`. -/
def boxEntropy {ι : Type*} [Fintype ι] (a b ξ : ι → ℝ) : ℝ :=
  ∑ j, boxEntropy1D (a j) (b j) (ξ j)

/-- Definitional unfolding of `boxEntropy`. -/
theorem boxEntropy_def {ι : Type*} [Fintype ι] (a b ξ : ι → ℝ) :
    boxEntropy a b ξ = ∑ j, boxEntropy1D (a j) (b j) (ξ j) :=
  rfl

/-- Evaluation of `boxEntropy`. -/
@[simp, grind =]
theorem boxEntropy_apply {ι : Type*} [Fintype ι] (a b ξ : ι → ℝ) :
    boxEntropy a b ξ = ∑ j, boxEntropy1D (a j) (b j) (ξ j) :=
  rfl

/-- `boxEntropy a b ξ ≤ 0` on the box `∏ j, [a j, b j]` when `∀ j, a j < b j`. -/
theorem boxEntropy_nonpos {ι : Type*} [Fintype ι] {a b ξ : ι → ℝ} (h : ∀ j, a j < b j)
    (hξ : ∀ j, ξ j ∈ Set.Icc (a j) (b j)) :
    boxEntropy a b ξ ≤ 0 :=
  Finset.sum_nonpos fun j _ => boxEntropy1D_nonpos (h j) (hξ j)

/-- Multi-dimensional Fenchel–Young inequality `ξ ⬝ᵥ τ - mgf a b τ ≤ boxEntropy a b ξ`
on the box `∏ j, [a j, b j]`. -/
theorem dotProduct_sub_mgf_le_boxEntropy {ι : Type*} [Fintype ι] {a b ξ : ι → ℝ}
    (h : ∀ j, a j < b j) (hξ : ∀ j, ξ j ∈ Set.Icc (a j) (b j)) (τ : ι → ℝ) :
    dotProduct ξ τ - mgf a b τ ≤ boxEntropy a b ξ := by
  simp only [dotProduct, mgf_def, boxEntropy_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => mul_sub_mgf1D_le_boxEntropy1D (h j) (hξ j) (τ j)

/-- On the box `{ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Icc (a j) (b j)}`, the
Legendre–Fenchel conjugate of `mgf a b` with respect to the Euclidean inner product equals
`boxEntropy a b ξ`. -/
theorem fenchelConjugate_mgf_eq {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j)
    {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ {ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Icc (a j) (b j)}) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (fun τ : EuclideanSpace ℝ ι => (mgf a b τ : EReal)) ξ =
      (boxEntropy a b ξ : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le _ fun τ => ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hinner : inner ℝ τ ξ = dotProduct (⇑ξ) (⇑τ) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
    rw [hinner]
    exact dotProduct_sub_mgf_le_boxEntropy h hξ τ
  · refine le_of_forall_lt fun z hz => ?_
    induction z with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ ι))
        (f := fun τ : EuclideanSpace ℝ ι => (mgf a b τ : EReal)) (x := 0)
        (EReal.coe_ne_top _) ξ)
    | top =>
      exact absurd hz not_top_lt
    | coe r =>
      rw [EReal.coe_lt_coe_iff] at hz
      let r' : ℝ := (r + boxEntropy a b ξ) / 2
      have hr1 : r < r' := by
        dsimp only [r']
        linarith
      have hr2 : r' < boxEntropy a b ξ := by
        dsimp only [r']
        linarith
      have hsub_pos : 0 < boxEntropy a b ξ - r' := sub_pos.mpr hr2
      set δ : ℝ := (boxEntropy a b ξ - r') / (Fintype.card ι + 1)
      have hδ : 0 < δ := by positivity
      have hcoord : ∀ j : ι, ∃ t : ℝ,
          boxEntropy1D (a j) (b j) (ξ j) - δ < ξ j * t - mgf1D (a j) (b j) t := by
        intro j
        have hfc := fenchelConjugate_mgf1D_eq (h j) (hξ j)
        have hlt : ((boxEntropy1D (a j) (b j) (ξ j) - δ : ℝ) : EReal) <
            TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
              (fun t => (mgf1D (a j) (b j) t : EReal)) (ξ j) := by
          rw [hfc, EReal.coe_lt_coe_iff]
          linarith
        rw [TauCeti.fenchelConjugate_apply] at hlt
        obtain ⟨t, ht⟩ := lt_iSup_iff.mp hlt
        rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_lt_coe_iff, mul_comm t (ξ j)] at ht
        exact ⟨t, ht⟩
      choose t ht using hcoord
      set τ : EuclideanSpace ℝ ι := WithLp.toLp 2 t
      have hterm : (r' : EReal) ≤
          (((innerₗ (EuclideanSpace ℝ ι) τ ξ : ℝ) : EReal) - (mgf a b τ : EReal)) := by
        rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hinner : inner ℝ τ ξ = ∑ j, ξ j * t j := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          rfl
        rw [hinner, mgf_def]
        have hsub : (∑ j, ξ j * t j) - ∑ j, mgf1D (a j) (b j) (t j) =
            ∑ j, (ξ j * t j - mgf1D (a j) (b j) (t j)) :=
          (Finset.sum_sub_distrib _ _).symm
        rw [hsub]
        rcases isEmpty_or_nonempty ι with hempty | hne
        · simp only [Finset.univ_eq_empty, Finset.sum_empty]
          have hbe : boxEntropy a b ξ = 0 := by simp
          linarith
        · have hsum_lt : ∑ j, (boxEntropy1D (a j) (b j) (ξ j) - δ) <
              ∑ j, (ξ j * t j - mgf1D (a j) (b j) (t j)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ht j
          have hcard : ∑ _j : ι, δ = (Fintype.card ι : ℝ) * δ := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_sub_distrib, hcard, ← boxEntropy_def] at hsum_lt
          have hfrac : (Fintype.card ι : ℝ) / (Fintype.card ι + 1) < 1 :=
            (div_lt_one (by positivity)).mpr (lt_add_one _)
          have hbound : (Fintype.card ι : ℝ) * δ < boxEntropy a b ξ - r' := by
            calc (Fintype.card ι : ℝ) * δ
                = ((Fintype.card ι : ℝ) / (Fintype.card ι + 1)) * (boxEntropy a b ξ - r') := by
                    dsimp [δ]
                    ring
              _ < 1 * (boxEntropy a b ξ - r') := mul_lt_mul_of_pos_right hfrac hsub_pos
              _ = boxEntropy a b ξ - r' := one_mul _
          linarith
      exact (EReal.coe_lt_coe_iff.mpr hr1).trans_le
        (hterm.trans (TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
          (fun u : EuclideanSpace ℝ ι => (mgf a b u : EReal)) τ ξ))

/-- Off the box `{ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Icc (a j) (b j)}`, the
Legendre–Fenchel conjugate of `mgf a b` is `⊤`. -/
theorem fenchelConjugate_mgf_eq_top {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j)
    {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∉ {ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Icc (a j) (b j)}) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (fun τ : EuclideanSpace ℝ ι => (mgf a b τ : EReal)) ξ = ⊤ := by
  classical
  simp only [Set.mem_ofPred_eq, not_forall] at hξ
  obtain ⟨j₀, hj₀⟩ := hξ
  have htop1D := fenchelConjugate_mgf1D_eq_top (h j₀) hj₀
  set C : ℝ := ∑ j ∈ Finset.univ.erase j₀, mgf1D (a j) (b j) 0
  refine top_le_iff.mp ?_
  have hle : (⊤ : EReal) - (C : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
        (fun τ : EuclideanSpace ℝ ι => (mgf a b τ : EReal)) ξ := by
    rw [← htop1D, TauCeti.fenchelConjugate_apply, ← EReal.iSup_sub_coe]
    refine iSup_le fun t => ?_
    let τ : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single j₀ t)
    have htau : τ.ofLp = Pi.single j₀ t := rfl
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (fun u : EuclideanSpace ℝ ι => (mgf a b u : EReal)) τ ξ
    have hinner : innerₗ (EuclideanSpace ℝ ι) τ ξ = t * ξ j₀ := by
      rw [innerₗ_apply_apply]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change (∑ j, ξ j * τ.ofLp j) = t * ξ j₀
      simp_rw [htau, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, mul_comm]
    have hmgf : mgf a b τ = mgf1D (a j₀) (b j₀) t + C := by
      rw [mgf_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      congr 1
      · rw [htau, Pi.single_eq_same]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        change mgf1D (a j) (b j) (τ.ofLp j) = mgf1D (a j) (b j) 0
        rw [htau, Pi.single_eq_of_ne hne]
    rw [LinearMap.mul_apply', ← EReal.coe_sub, ← EReal.coe_sub]
    rw [hinner, hmgf] at hsub
    rwa [show t * ξ j₀ - mgf1D (a j₀) (b j₀) t - C =
      t * ξ j₀ - (mgf1D (a j₀) (b j₀) t + C) by ring]
  rw [EReal.top_sub_coe] at hle
  exact hle

/-- On the open box `{ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Ioo (a j) (b j)}`, `boxEntropy a b`
has gradient `WithLp.toLp 2 (mgfInv a b ξ)`. -/
theorem hasGradientAt_boxEntropy {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j)
    {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ {ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Ioo (a j) (b j)}) :
    HasGradientAt (fun x : EuclideanSpace ℝ ι => boxEntropy a b x)
      (WithLp.toLp 2 (mgfInv a b ξ)) ξ :=
  hasGradientAt_sum (fun j x => boxEntropy1D (a j) (b j) x) (mgfInv a b ξ) ξ
    fun j => hasDerivAt_boxEntropy1D (h j) (hξ j)

/-- On the open box `{ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Ioo (a j) (b j)}`, the gradient of
`boxEntropy a b` equals `WithLp.toLp 2 (mgfInv a b ξ)`. -/
theorem gradient_boxEntropy_eq {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j)
    {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ {ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Ioo (a j) (b j)}) :
    gradient (fun x : EuclideanSpace ℝ ι => boxEntropy a b x) ξ =
      WithLp.toLp 2 (mgfInv a b ξ) :=
  (hasGradientAt_boxEntropy h hξ).gradient

/-- Reciprocity `mgfGrad a b (∇ boxEntropy a b ξ) = ξ` on the open box. -/
theorem mgfGrad_gradient_boxEntropy {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j)
    {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ {ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Ioo (a j) (b j)}) :
    mgfGrad a b (gradient (fun x : EuclideanSpace ℝ ι => boxEntropy a b x) ξ :
      EuclideanSpace ℝ ι) = ξ := by
  rw [gradient_boxEntropy_eq h hξ]
  ext j
  change mgfDeriv1D (a j) (b j) (mgfInv1D (a j) (b j) (ξ j)) = ξ j
  exact mgfDeriv1D_mgfInv1D (h j) (hξ j)

/-- Reciprocity `∇ boxEntropy a b (mgfGrad a b τ) = τ` for `τ : ι → ℝ`. -/
theorem gradient_boxEntropy_mgfGrad {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j)
    (τ : ι → ℝ) :
    gradient (fun x : EuclideanSpace ℝ ι => boxEntropy a b x)
      (WithLp.toLp 2 (mgfGrad a b τ)) = WithLp.toLp 2 τ := by
  have hξ : WithLp.toLp 2 (mgfGrad a b τ) ∈
      {ξ : EuclideanSpace ℝ ι | ∀ j, ξ j ∈ Set.Ioo (a j) (b j)} :=
    fun j => mgfDeriv1D_mem_Ioo (h j) (τ j)
  rw [gradient_boxEntropy_eq h hξ]
  ext j
  change mgfInv1D (a j) (b j) (mgfDeriv1D (a j) (b j) (τ j)) = τ j
  exact mgfInv1D_mgfDeriv1D (h j) (τ j)

/-- When `∀ j, a j < b j`, `boxEntropy a b` is strictly convex on the box
`{ξ : ι → ℝ | ∀ j, ξ j ∈ Set.Icc (a j) (b j)}`. -/
theorem strictConvexOn_boxEntropy {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j) :
    StrictConvexOn ℝ {ξ : ι → ℝ | ∀ j, ξ j ∈ Set.Icc (a j) (b j)} (boxEntropy a b) :=
  strictConvexOn_sum (fun j x => boxEntropy1D (a j) (b j) x)
    (fun j => Set.Icc (a j) (b j))
    fun j => strictConvexOn_boxEntropy1D (h j)

end Papers.arxiv_2307_03680

end

end
