module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Smooth Function Carrier and General-Scale Scarf II Differential Operators

Formalization of the smooth complex-valued function carrier `Papers.arxiv_2309_06044.SmoothFun`,
the general-scale ($\gamma \in \mathbb{R}$) Scarf II potential (`\label{v}` and line 479), and the
associated real and complex Darboux factorizations and intertwining relations in Acar, Acevedo, and
Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Carrier & building blocks**: `smoothFunSubmodule`, `SmoothFun`, `mkSmoothFun`,
  `smoothFun_ext`, `contDiff_val`, `differentiable_val`, `continuous_val`, `contDiff_deriv_val`,
  `differentiable_deriv_val`, `conjSmooth`, `derivEnd`, `mulSmoothEnd`, `contDiff_ofReal_sinh_mul`,
  `contDiff_ofReal_cosh_mul`, `contDiff_inv_ofReal_cosh_mul`, `contDiff_ofReal_tanh_mul`,
  `contDiff_shiftWeight`, `contDiff_scarfWeight`.
* **General-scale ($\gamma \in \mathbb{R}$) operators & factorizations**: `scarfPotentialGen`,
  `scarfPotentialScale`, `scarfPotentialGen_eq_scarfPotentialScale`, `scarfHamiltonianScale`,
  `realShiftScalePlus`, `realShiftScaleMinus`, `realFactorEnergyScale`, `complexShiftScalePlus`,
  `complexShiftScaleMinus`, `complexFactorEnergyScale`, `scarfHamiltonianScale_eq_realShiftScale`,
  `scarfHamiltonianScale_eq_realShiftScale_add`,
  `realShiftScaleMinus_mul_scarfHamiltonianScale`,
  `realShiftScalePlus_mul_scarfHamiltonianScale`,
  `scarfHamiltonianScale_eq_complexShiftScale`,
  `scarfHamiltonianScale_eq_complexShiftScale_add`,
  `complexShiftScaleMinus_mul_scarfHamiltonianScale`,
  `complexShiftScalePlus_mul_scarfHamiltonianScale`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{v}` (lines 55–57) and line 479:
  general-$\gamma$ Scarf II potential and its simultaneous real ($\Delta\beta = \pm\gamma$) and
  complex ($\Delta\alpha = \pm\gamma i$) Darboux factorizations (`scarfPotentialGen`,
  `scarfPotentialScale`, `scarfHamiltonianScale`, `scarfHamiltonianScale_eq_realShiftScale`,
  `scarfHamiltonianScale_eq_complexShiftScale`).

## Formalization Notes

None (see `ShiftOperators.lean`, `AdjointsAndLattice.lean`, `LeftHierarchy.lean`,
`ComplexHierarchy.lean`, `ComplexBilinearOrthogonality.lean`, and `ComplexPotentialAlgebra.lean`
for source discrepancies).
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2309_06044

/-! ### 1. Canonical Smooth Function Carrier & Operator Building Blocks -/

/-- The $\mathbb{C}$-submodule of smooth ($C^\infty$) complex-valued functions on $\mathbb{R}$. -/
def smoothFunSubmodule : Submodule ℂ (ℝ → ℂ) where
  carrier := {f : ℝ → ℂ | ContDiff ℝ ∞ f}
  zero_mem' := by change ContDiff ℝ ∞ (fun _ ↦ (0 : ℂ)); exact contDiff_const
  add_mem' {a b} ha hb := by change ContDiff ℝ ∞ (fun x ↦ a x + b x); exact ha.add hb
  smul_mem' c {a} ha := by change ContDiff ℝ ∞ (fun x ↦ c * a x); exact contDiff_const.mul ha

/-- Definitional carrier of `smoothFunSubmodule`. -/
theorem smoothFunSubmodule_def : smoothFunSubmodule.carrier = {f : ℝ → ℂ | ContDiff ℝ ∞ f} := by rfl

/-- Membership criterion for `smoothFunSubmodule`. -/
@[simp, grind =] theorem mem_smoothFunSubmodule_iff {f : ℝ → ℂ} :
    f ∈ smoothFunSubmodule ↔ ContDiff ℝ ∞ f := by rfl

/-- Type of smooth ($C^\infty$) functions $\mathbb{R} \to \mathbb{C}$. -/
abbrev SmoothFun : Type := smoothFunSubmodule

/-- Bundles `f : ℝ → ℂ` with its $C^\infty$ regularity proof as an element of `SmoothFun`. -/
def mkSmoothFun (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) : SmoothFun :=
  ⟨f, mem_smoothFunSubmodule_iff.mpr hf⟩

/-- Definitional unfolding of `mkSmoothFun`. -/
theorem mkSmoothFun_def (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    mkSmoothFun f hf = ⟨f, mem_smoothFunSubmodule_iff.mpr hf⟩ := by rfl

/-- Underlying function of `mkSmoothFun`. -/
@[simp, grind =] theorem val_mkSmoothFun (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    (mkSmoothFun f hf).val = f := by rfl

/-- Pointwise extensionality for `SmoothFun`. -/
theorem smoothFun_ext {f g : SmoothFun} (h : ∀ x : ℝ, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

/-- Every `f : SmoothFun` is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_val (f : SmoothFun) : ContDiff ℝ ∞ f.val :=
  mem_smoothFunSubmodule_iff.mp f.2

/-- Every `f : SmoothFun` is $\mathbb{R}$-differentiable everywhere on $\mathbb{R}$. -/
@[fun_prop] theorem differentiable_val (f : SmoothFun) : Differentiable ℝ f.val :=
  (contDiff_infty_iff_deriv.mp (contDiff_val f)).1

/-- Every `f : SmoothFun` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_val (f : SmoothFun) : Continuous f.val := (contDiff_val f).continuous

/-- The derivative of any `f : SmoothFun` is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop] theorem contDiff_deriv_val (f : SmoothFun) : ContDiff ℝ ∞ (deriv f.val) :=
  (contDiff_infty_iff_deriv.mp (contDiff_val f)).2

/-- The derivative of any `f : SmoothFun` is $\mathbb{R}$-differentiable on $\mathbb{R}$. -/
@[fun_prop] theorem differentiable_deriv_val (f : SmoothFun) : Differentiable ℝ (deriv f.val) :=
  (contDiff_infty_iff_deriv.mp (contDiff_deriv_val f)).1

/-- Pointwise complex conjugation on `SmoothFun`. -/
def conjSmooth (f : SmoothFun) : SmoothFun :=
  mkSmoothFun (fun x ↦ star (f.val x)) (Complex.conjCLE.contDiff.comp (contDiff_val f))

/-- Definitional formula for `conjSmooth`. -/
theorem conjSmooth_def (f : SmoothFun) : (conjSmooth f).val = fun x ↦ star (f.val x) := by rfl

/-- Pointwise evaluation of `conjSmooth`. -/
@[simp, grind =] theorem val_conjSmooth (f : SmoothFun) (x : ℝ) :
    (conjSmooth f).val x = star (f.val x) := by rfl

/-- Pointwise complex conjugation is involutive on `SmoothFun`. -/
@[simp, grind =] theorem conjSmooth_conjSmooth (f : SmoothFun) : conjSmooth (conjSmooth f) = f :=
  smoothFun_ext fun x ↦ star_star (f.val x)

/-- Complex conjugation commutes with differentiation on `SmoothFun`. -/
theorem deriv_conjSmooth_val (f : SmoothFun) (x : ℝ) :
    deriv (conjSmooth f).val x = star (deriv f.val x) :=
  (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (differentiable_val f x).hasDerivAt).deriv

/-- The differentiation operator $d/dx$ as a $\mathbb{C}$-linear endomorphism of `SmoothFun`. -/
noncomputable def derivEnd : Module.End ℂ SmoothFun where
  toFun f := mkSmoothFun (deriv f.val) (contDiff_deriv_val f)
  map_add' f g := smoothFun_ext fun x ↦ deriv_add (differentiable_val f x) (differentiable_val g x)
  map_smul' c f := smoothFun_ext fun x ↦ by
    change deriv (fun y ↦ c * f.val y) x = c * deriv f.val x
    exact deriv_const_mul c (differentiable_val f x)

/-- Definitional formula for `derivEnd`. -/
theorem derivEnd_def (f : SmoothFun) : (derivEnd f).val = deriv f.val := by rfl

/-- Pointwise evaluation of `derivEnd`. -/
@[simp, grind =] theorem val_derivEnd_apply (f : SmoothFun) (x : ℝ) :
    (derivEnd f).val x = deriv f.val x := by rfl

/-- Pointwise multiplication by a smooth function `w : ℝ → ℂ` on `SmoothFun`. -/
def mulSmoothEnd (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) : Module.End ℂ SmoothFun where
  toFun f := mkSmoothFun (fun x ↦ w x * f.val x) (hw.mul (contDiff_val f))
  map_add' f g := smoothFun_ext fun x ↦ mul_add (w x) (f.val x) (g.val x)
  map_smul' c f := smoothFun_ext fun x ↦ mul_left_comm (w x) c (f.val x)

/-- Definitional formula for `mulSmoothEnd`. -/
theorem mulSmoothEnd_def (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w) (f : SmoothFun) :
    (mulSmoothEnd w hw f).val = fun x ↦ w x * f.val x := by rfl

/-- Pointwise evaluation of `mulSmoothEnd`. -/
@[simp, grind =] theorem val_mulSmoothEnd_apply (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (f : SmoothFun) (x : ℝ) : (mulSmoothEnd w hw f).val x = w x * f.val x := by rfl

/-- Smoothness ($C^\infty$) of $x \mapsto \sinh(\gamma x)$ coerced to $\mathbb{C}$. -/
theorem contDiff_ofReal_sinh_mul (γ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.sinh (γ * x) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))

/-- Smoothness ($C^\infty$) of $x \mapsto \cosh(\gamma x)$ coerced to $\mathbb{C}$. -/
theorem contDiff_ofReal_cosh_mul (γ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.cosh (γ * x) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))

/-- Smoothness ($C^\infty$) of $x \mapsto (\cosh(\gamma x))^{-1}$ coerced to $\mathbb{C}$. -/
theorem contDiff_inv_ofReal_cosh_mul (γ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ((Real.cosh (γ * x) : ℂ))⁻¹) :=
  (contDiff_ofReal_cosh_mul γ).inv fun x ↦
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos (γ * x)).ne'

/-- Smoothness ($C^\infty$) of $x \mapsto \tanh(\gamma x)$ coerced to $\mathbb{C}$. -/
theorem contDiff_ofReal_tanh_mul (γ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.tanh (γ * x) : ℂ)) := by
  rw [show (fun x : ℝ ↦ (Real.tanh (γ * x) : ℂ)) =
    fun x : ℝ ↦ (Real.sinh (γ * x) : ℂ) * ((Real.cosh (γ * x) : ℂ))⁻¹ by
      ext x; rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, div_eq_mul_inv]]
  exact (contDiff_ofReal_sinh_mul γ).mul (contDiff_inv_ofReal_cosh_mul γ)

/-- Smoothness ($C^\infty$) of the first-order Scarf II weight
$a / \cosh(\gamma x) + b \tanh(\gamma x)$. -/
theorem contDiff_shiftWeight (a b : ℂ) (γ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ a / (Real.cosh (γ * x) : ℂ) + b * (Real.tanh (γ * x) : ℂ)) := by
  simpa only [div_eq_mul_inv] using
    (contDiff_const.mul (contDiff_inv_ofReal_cosh_mul γ)).add
      (contDiff_const.mul (contDiff_ofReal_tanh_mul γ))

/-- Smoothness ($C^\infty$) of the Scarf II potential weight
$(p + q \sinh(\gamma x)) / \cosh^2(\gamma x)$. -/
theorem contDiff_scarfWeight (p q : ℂ) (γ : ℝ) :
    ContDiff ℝ ∞
      (fun x : ℝ ↦ (p + q * (Real.sinh (γ * x) : ℂ)) / (Real.cosh (γ * x) : ℂ) ^ 2) := by
  rw [show (fun x : ℝ ↦ (p + q * (Real.sinh (γ * x) : ℂ)) / (Real.cosh (γ * x) : ℂ) ^ 2) =
    fun x : ℝ ↦ (p + q * (Real.sinh (γ * x) : ℂ)) * (((Real.cosh (γ * x) : ℂ))⁻¹ ^ 2) by
      ext x; rw [div_eq_mul_inv, inv_pow]]
  exact (contDiff_const.add (contDiff_const.mul (contDiff_ofReal_sinh_mul γ))).mul
    ((contDiff_inv_ofReal_cosh_mul γ).pow 2)

private lemma end_ext_val {L₁ L₂ : Module.End ℂ SmoothFun}
    (h : ∀ (f : SmoothFun) (x : ℝ), (L₁ f).val x = (L₂ f).val x) : L₁ = L₂ :=
  LinearMap.ext fun f ↦ smoothFun_ext (h f)

private lemma hasDerivAt_ofReal_sinh_mul (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.sinh (γ * y) : ℂ)) ((γ : ℂ) * (Real.cosh (γ * x) : ℂ)) x := by
  have h0 : HasDerivAt (fun y : ℝ ↦ γ * y) γ x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul γ
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, mul_comm] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h0.sinh

private lemma hasDerivAt_ofReal_cosh_mul (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.cosh (γ * y) : ℂ)) ((γ : ℂ) * (Real.sinh (γ * x) : ℂ)) x := by
  have h0 : HasDerivAt (fun y : ℝ ↦ γ * y) γ x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul γ
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, mul_comm] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h0.cosh

private lemma hasDerivAt_inv_ofReal_cosh_mul (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((Real.cosh (γ * y) : ℂ))⁻¹)
      (-((γ : ℂ) * (Real.sinh (γ * x) : ℂ)) / (Real.cosh (γ * x) : ℂ) ^ 2) x :=
  (hasDerivAt_ofReal_cosh_mul γ x).inv (Complex.ofReal_ne_zero.mpr (Real.cosh_pos (γ * x)).ne')

private lemma hasDerivAt_ofReal_tanh_mul (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.tanh (γ * y) : ℂ))
      ((γ : ℂ) / (Real.cosh (γ * x) : ℂ) ^ 2) x := by
  have hc : (Real.cosh (γ * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (γ * x)).ne'
  rw [show (fun y : ℝ ↦ (Real.tanh (γ * y) : ℂ)) =
    fun y : ℝ ↦ (Real.sinh (γ * y) : ℂ) / (Real.cosh (γ * y) : ℂ) by
      ext y; rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]]
  refine ((hasDerivAt_ofReal_sinh_mul γ x).div (hasDerivAt_ofReal_cosh_mul γ x) hc).congr_deriv ?_
  have h_id : (Real.cosh (γ * x) : ℂ) ^ 2 - (Real.sinh (γ * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (γ * x)
  linear_combination (γ : ℂ) * h_id / (Real.cosh (γ * x) : ℂ) ^ 2

private lemma deriv_shiftWeight (a b : ℂ) (γ x : ℝ) :
    deriv (fun y : ℝ ↦ a / (Real.cosh (γ * y) : ℂ) + b * (Real.tanh (γ * y) : ℂ)) x =
      (-a * (γ : ℂ) * (Real.sinh (γ * x) : ℂ) + b * (γ : ℂ)) / (Real.cosh (γ * x) : ℂ) ^ 2 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a / (Real.cosh (γ * y) : ℂ))
      (a * (-((γ : ℂ) * (Real.sinh (γ * x) : ℂ)) / (Real.cosh (γ * x) : ℂ) ^ 2)) x := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv_ofReal_cosh_mul γ x).const_mul a
  have hsum : deriv (fun y : ℝ ↦ a / (Real.cosh (γ * y) : ℂ) + b * (Real.tanh (γ * y) : ℂ)) x = _ :=
    (h1.add ((hasDerivAt_ofReal_tanh_mul γ x).const_mul b)).deriv
  rw [hsum]; ring

private lemma factor_val_of_superpotential {Lp Lm : Module.End ℂ SmoothFun}
    (w : ℝ → ℂ) (hw : Differentiable ℝ w) (μ : ℂ)
    (hLp : ∀ (g : SmoothFun) (y : ℝ), (Lp g).val y = -deriv g.val y + w y * g.val y)
    (hLm : ∀ (g : SmoothFun) (y : ℝ), (Lm g).val y = deriv g.val y + w y * g.val y)
    (f : SmoothFun) (x : ℝ) :
    ((Lp * Lm + algebraMap ℂ (Module.End ℂ SmoothFun) μ) f).val x =
      -deriv (deriv f.val) x + (w x ^ 2 - deriv w x + μ) * f.val x := by
  change (Lp (Lm f)).val x + μ * f.val x = _
  rw [hLp (Lm f) x, funext (hLm f),
    deriv_fun_add (differentiable_deriv_val f x) ((hw x).fun_mul (differentiable_val f x)),
    deriv_fun_mul (hw x) (differentiable_val f x)]
  ring

private lemma partner_val_of_superpotential {Lp Lm : Module.End ℂ SmoothFun}
    (w : ℝ → ℂ) (hw : Differentiable ℝ w) (μ : ℂ)
    (hLp : ∀ (g : SmoothFun) (y : ℝ), (Lp g).val y = -deriv g.val y + w y * g.val y)
    (hLm : ∀ (g : SmoothFun) (y : ℝ), (Lm g).val y = deriv g.val y + w y * g.val y)
    (f : SmoothFun) (x : ℝ) :
    ((Lm * Lp + algebraMap ℂ (Module.End ℂ SmoothFun) μ) f).val x =
      -deriv (deriv f.val) x + (w x ^ 2 + deriv w x + μ) * f.val x := by
  change (Lm (Lp f)).val x + μ * f.val x = _
  have hneg : deriv (fun y ↦ -deriv f.val y) x = -deriv (deriv f.val) x := deriv.neg
  rw [hLm (Lp f) x, funext (hLp f),
    deriv_fun_add (differentiable_deriv_val f x).fun_neg ((hw x).fun_mul (differentiable_val f x)),
    hneg, deriv_fun_mul (hw x) (differentiable_val f x)]
  ring

private lemma shiftWeight_sq_sub_deriv (a b : ℂ) (γ x : ℝ) :
    (a / (Real.cosh (γ * x) : ℂ) + b * (Real.tanh (γ * x) : ℂ)) ^ 2 -
        deriv (fun y : ℝ ↦ a / (Real.cosh (γ * y) : ℂ) + b * (Real.tanh (γ * y) : ℂ)) x - b ^ 2 =
      (a ^ 2 - b ^ 2 - b * (γ : ℂ) + a * (2 * b + (γ : ℂ)) * (Real.sinh (γ * x) : ℂ)) /
        (Real.cosh (γ * x) : ℂ) ^ 2 := by
  rw [deriv_shiftWeight, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  have hc : (Real.cosh (γ * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (γ * x)).ne'
  have h_id : (Real.cosh (γ * x) : ℂ) ^ 2 - (Real.sinh (γ * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (γ * x)
  field_simp [hc]; linear_combination -b ^ 2 * h_id

private lemma shiftWeight_sq_add_deriv (a b : ℂ) (γ x : ℝ) :
    (a / (Real.cosh (γ * x) : ℂ) + b * (Real.tanh (γ * x) : ℂ)) ^ 2 +
        deriv (fun y : ℝ ↦ a / (Real.cosh (γ * y) : ℂ) + b * (Real.tanh (γ * y) : ℂ)) x - b ^ 2 =
      (a ^ 2 - b ^ 2 + b * (γ : ℂ) + a * (2 * b - (γ : ℂ)) * (Real.sinh (γ * x) : ℂ)) /
        (Real.cosh (γ * x) : ℂ) ^ 2 := by
  rw [deriv_shiftWeight, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  have hc : (Real.cosh (γ * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (γ * x)).ne'
  have h_id : (Real.cosh (γ * x) : ℂ) ^ 2 - (Real.sinh (γ * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (γ * x)
  field_simp [hc]; linear_combination -b ^ 2 * h_id

private lemma intertwine_of_factorizations {H₁ H₂ Lp Lm : Module.End ℂ SmoothFun} {μ : ℂ}
    (h1 : H₁ = Lp * Lm + algebraMap ℂ (Module.End ℂ SmoothFun) μ)
    (h2 : H₂ = Lm * Lp + algebraMap ℂ (Module.End ℂ SmoothFun) μ) :
    Lm * H₁ = H₂ * Lm ∧ Lp * H₂ = H₁ * Lp :=
  ⟨by rw [h1, mul_add, ← mul_assoc, ← Algebra.commutes, ← add_mul, ← h2],
   by rw [h2, mul_add, ← mul_assoc, ← Algebra.commutes, ← add_mul, ← h1]⟩

/-! ### 2. General-Scale ($\gamma \in \mathbb{R}$) Scarf II Potential & Factorizations -/

/-- General Scarf II potential in $(A, B, \gamma)$ parameterization:
$(B^2 - (A + \gamma/2)^2 + \gamma^2/4 + 2 B (A + \gamma/2) \sinh(\gamma x)) / \cosh^2(\gamma x)$. -/
noncomputable def scarfPotentialGen (A B : ℂ) (γ x : ℝ) : ℂ :=
  (B ^ 2 - (A + (γ : ℂ) / 2) ^ 2 + (γ : ℂ) ^ 2 / 4 +
    2 * B * (A + (γ : ℂ) / 2) * Real.sinh (γ * x)) / (Real.cosh (γ * x)) ^ 2

/-- Definitional unfolding of `scarfPotentialGen`. -/
theorem scarfPotentialGen_def (A B : ℂ) (γ x : ℝ) :
    scarfPotentialGen A B γ x =
      (B ^ 2 - (A + (γ : ℂ) / 2) ^ 2 + (γ : ℂ) ^ 2 / 4 +
        2 * B * (A + (γ : ℂ) / 2) * Real.sinh (γ * x)) / (Real.cosh (γ * x)) ^ 2 := by rfl

/-- General-scale Scarf II potential in $(\alpha, \beta, \gamma)$ parameterization:
$(\alpha^2 - \beta^2 + \gamma^2/4 + 2 \alpha \beta \sinh(\gamma x)) / \cosh^2(\gamma x)$. -/
noncomputable def scarfPotentialScale (α β : ℂ) (γ x : ℝ) : ℂ :=
  (α ^ 2 - β ^ 2 + (γ : ℂ) ^ 2 / 4 + 2 * α * β * Real.sinh (γ * x)) / (Real.cosh (γ * x)) ^ 2

/-- Definitional unfolding of `scarfPotentialScale`. -/
theorem scarfPotentialScale_def (α β : ℂ) (γ x : ℝ) :
    scarfPotentialScale α β γ x =
      (α ^ 2 - β ^ 2 + (γ : ℂ) ^ 2 / 4 + 2 * α * β * Real.sinh (γ * x)) /
        (Real.cosh (γ * x)) ^ 2 := by rfl

/-- Reparameterization $V(A, B, \gamma, x) = V_{B, A + \gamma/2, \gamma}(x)$. -/
theorem scarfPotentialGen_eq_scarfPotentialScale (A B : ℂ) (γ x : ℝ) :
    scarfPotentialGen A B γ x = scarfPotentialScale B (A + (γ : ℂ) / 2) γ x := by rfl

/-- General-scale Scarf II Hamiltonian $-d^2/dx^2 + V_{\alpha,\beta,\gamma}(x)$. -/
noncomputable def scarfHamiltonianScale (α β : ℂ) (γ : ℝ) : Module.End ℂ SmoothFun :=
  -(derivEnd * derivEnd) + mulSmoothEnd (scarfPotentialScale α β γ)
    (contDiff_scarfWeight (α ^ 2 - β ^ 2 + (γ : ℂ) ^ 2 / 4) (2 * α * β) γ)

/-- Definitional formula for `scarfHamiltonianScale`. -/
theorem scarfHamiltonianScale_def (α β : ℂ) (γ : ℝ) (f : SmoothFun) :
    (scarfHamiltonianScale α β γ f).val =
      fun x ↦ -deriv (deriv f.val) x + scarfPotentialScale α β γ x * f.val x := by rfl

/-- Pointwise evaluation of `scarfHamiltonianScale`. -/
@[simp, grind =] theorem val_scarfHamiltonianScale_apply (α β : ℂ) (γ : ℝ) (f : SmoothFun)
    (x : ℝ) : (scarfHamiltonianScale α β γ f).val x =
      -deriv (deriv f.val) x + scarfPotentialScale α β γ x * f.val x := by rfl

/-- General-scale real raising operator
$-d/dx + \alpha / \cosh(\gamma x) + (\beta - \gamma/2)\tanh(\gamma x)$. -/
noncomputable def realShiftScalePlus (α β : ℂ) (γ : ℝ) : Module.End ℂ SmoothFun :=
  -derivEnd + mulSmoothEnd
    (fun x ↦ α / Real.cosh (γ * x) + (β - (γ : ℂ) / 2) * Real.tanh (γ * x))
    (contDiff_shiftWeight α (β - (γ : ℂ) / 2) γ)

/-- Definitional formula for `realShiftScalePlus`. -/
theorem realShiftScalePlus_def (α β : ℂ) (γ : ℝ) (f : SmoothFun) :
    (realShiftScalePlus α β γ f).val = fun x ↦ -deriv f.val x +
      (α / Real.cosh (γ * x) + (β - (γ : ℂ) / 2) * Real.tanh (γ * x)) * f.val x := by rfl

/-- Pointwise evaluation of `realShiftScalePlus`. -/
@[simp, grind =] theorem val_realShiftScalePlus_apply (α β : ℂ) (γ : ℝ) (f : SmoothFun) (x : ℝ) :
    (realShiftScalePlus α β γ f).val x = -deriv f.val x +
      (α / Real.cosh (γ * x) + (β - (γ : ℂ) / 2) * Real.tanh (γ * x)) * f.val x := by rfl

/-- General-scale real lowering operator
$d/dx + \alpha / \cosh(\gamma x) + (\beta - \gamma/2)\tanh(\gamma x)$. -/
noncomputable def realShiftScaleMinus (α β : ℂ) (γ : ℝ) : Module.End ℂ SmoothFun :=
  derivEnd + mulSmoothEnd
    (fun x ↦ α / Real.cosh (γ * x) + (β - (γ : ℂ) / 2) * Real.tanh (γ * x))
    (contDiff_shiftWeight α (β - (γ : ℂ) / 2) γ)

/-- Definitional formula for `realShiftScaleMinus`. -/
theorem realShiftScaleMinus_def (α β : ℂ) (γ : ℝ) (f : SmoothFun) :
    (realShiftScaleMinus α β γ f).val = fun x ↦ deriv f.val x +
      (α / Real.cosh (γ * x) + (β - (γ : ℂ) / 2) * Real.tanh (γ * x)) * f.val x := by rfl

/-- Pointwise evaluation of `realShiftScaleMinus`. -/
@[simp, grind =] theorem val_realShiftScaleMinus_apply (α β : ℂ) (γ : ℝ) (f : SmoothFun) (x : ℝ) :
    (realShiftScaleMinus α β γ f).val x = deriv f.val x +
      (α / Real.cosh (γ * x) + (β - (γ : ℂ) / 2) * Real.tanh (γ * x)) * f.val x := by rfl

/-- General-scale real factorization energy $\mu_{\beta,\gamma} = -(\beta - \gamma/2)^2$. -/
noncomputable def realFactorEnergyScale (β : ℂ) (γ : ℝ) : ℂ := -(β - (γ : ℂ) / 2) ^ 2

/-- Definitional formula for `realFactorEnergyScale`. -/
theorem realFactorEnergyScale_def (β : ℂ) (γ : ℝ) :
    realFactorEnergyScale β γ = -(β - (γ : ℂ) / 2) ^ 2 := by rfl

/-- General-scale complex raising operator
$-d/dx + i \beta / \cosh(\gamma x) - i (\alpha - \frac{\gamma}{2} i) \tanh(\gamma x)$. -/
noncomputable def complexShiftScalePlus (α β : ℂ) (γ : ℝ) : Module.End ℂ SmoothFun :=
  -derivEnd + mulSmoothEnd
    (fun x ↦ Complex.I * β / Real.cosh (γ * x) -
      Complex.I * (α - (γ : ℂ) / 2 * Complex.I) * Real.tanh (γ * x))
    (by simpa only [sub_eq_add_neg, neg_mul] using
      contDiff_shiftWeight (Complex.I * β) (-(Complex.I * (α - (γ : ℂ) / 2 * Complex.I))) γ)

/-- Definitional formula for `complexShiftScalePlus`. -/
theorem complexShiftScalePlus_def (α β : ℂ) (γ : ℝ) (f : SmoothFun) :
    (complexShiftScalePlus α β γ f).val = fun x ↦ -deriv f.val x +
      (Complex.I * β / Real.cosh (γ * x) -
        Complex.I * (α - (γ : ℂ) / 2 * Complex.I) * Real.tanh (γ * x)) * f.val x := by rfl

/-- Pointwise evaluation of `complexShiftScalePlus`. -/
@[simp, grind =] theorem val_complexShiftScalePlus_apply (α β : ℂ) (γ : ℝ) (f : SmoothFun)
    (x : ℝ) : (complexShiftScalePlus α β γ f).val x = -deriv f.val x +
      (Complex.I * β / Real.cosh (γ * x) -
        Complex.I * (α - (γ : ℂ) / 2 * Complex.I) * Real.tanh (γ * x)) * f.val x := by rfl

/-- General-scale complex lowering operator
$d/dx + i \beta / \cosh(\gamma x) - i (\alpha - \frac{\gamma}{2} i) \tanh(\gamma x)$. -/
noncomputable def complexShiftScaleMinus (α β : ℂ) (γ : ℝ) : Module.End ℂ SmoothFun :=
  derivEnd + mulSmoothEnd
    (fun x ↦ Complex.I * β / Real.cosh (γ * x) -
      Complex.I * (α - (γ : ℂ) / 2 * Complex.I) * Real.tanh (γ * x))
    (by simpa only [sub_eq_add_neg, neg_mul] using
      contDiff_shiftWeight (Complex.I * β) (-(Complex.I * (α - (γ : ℂ) / 2 * Complex.I))) γ)

/-- Definitional formula for `complexShiftScaleMinus`. -/
theorem complexShiftScaleMinus_def (α β : ℂ) (γ : ℝ) (f : SmoothFun) :
    (complexShiftScaleMinus α β γ f).val = fun x ↦ deriv f.val x +
      (Complex.I * β / Real.cosh (γ * x) -
        Complex.I * (α - (γ : ℂ) / 2 * Complex.I) * Real.tanh (γ * x)) * f.val x := by rfl

/-- Pointwise evaluation of `complexShiftScaleMinus`. -/
@[simp, grind =] theorem val_complexShiftScaleMinus_apply (α β : ℂ) (γ : ℝ) (f : SmoothFun)
    (x : ℝ) : (complexShiftScaleMinus α β γ f).val x = deriv f.val x +
      (Complex.I * β / Real.cosh (γ * x) -
        Complex.I * (α - (γ : ℂ) / 2 * Complex.I) * Real.tanh (γ * x)) * f.val x := by rfl

/-- General-scale complex factorization energy
$\mu_{\alpha,\gamma} = (\alpha - \frac{\gamma}{2} i)^2$. -/
noncomputable def complexFactorEnergyScale (α : ℂ) (γ : ℝ) : ℂ :=
  (α - (γ : ℂ) / 2 * Complex.I) ^ 2

/-- Definitional formula for `complexFactorEnergyScale`. -/
theorem complexFactorEnergyScale_def (α : ℂ) (γ : ℝ) :
    complexFactorEnergyScale α γ = (α - (γ : ℂ) / 2 * Complex.I) ^ 2 := by rfl

/-- General-scale real factorization
$H_{\alpha,\beta,\gamma} = A_{\alpha,\beta,\gamma}^+ A_{\alpha,\beta,\gamma}^- +
\mu_{\beta,\gamma}$. -/
theorem scarfHamiltonianScale_eq_realShiftScale (α β : ℂ) (γ : ℝ) :
    scarfHamiltonianScale α β γ =
      realShiftScalePlus α β γ * realShiftScaleMinus α β γ +
        algebraMap ℂ (Module.End ℂ SmoothFun) (realFactorEnergyScale β γ) := by
  refine end_ext_val fun f x ↦ ?_
  rw [val_scarfHamiltonianScale_apply, factor_val_of_superpotential _
    (contDiff_infty_iff_deriv.mp (contDiff_shiftWeight α (β - (γ : ℂ) / 2) γ)).1
    _ (val_realShiftScalePlus_apply α β γ) (val_realShiftScaleMinus_apply α β γ),
    realFactorEnergyScale_def, ← sub_eq_add_neg, shiftWeight_sq_sub_deriv, scarfPotentialScale_def]
  ring

/-- Partner general-scale real factorization ($\Delta \beta = \gamma$). -/
theorem scarfHamiltonianScale_eq_realShiftScale_add (α β : ℂ) (γ : ℝ) :
    scarfHamiltonianScale α β γ =
      realShiftScaleMinus α (β + γ) γ * realShiftScalePlus α (β + γ) γ +
        algebraMap ℂ (Module.End ℂ SmoothFun) (realFactorEnergyScale (β + γ) γ) := by
  refine end_ext_val fun f x ↦ ?_
  rw [val_scarfHamiltonianScale_apply, partner_val_of_superpotential _
    (contDiff_infty_iff_deriv.mp (contDiff_shiftWeight α (β + (γ : ℂ) - (γ : ℂ) / 2) γ)).1
    _ (val_realShiftScalePlus_apply α (β + γ) γ) (val_realShiftScaleMinus_apply α (β + γ) γ),
    realFactorEnergyScale_def, ← sub_eq_add_neg, shiftWeight_sq_add_deriv, scarfPotentialScale_def]
  ring

/-- General-scale real lowering intertwining relation ($\Delta \beta = -\gamma$). -/
theorem realShiftScaleMinus_mul_scarfHamiltonianScale (α β : ℂ) (γ : ℝ) :
    realShiftScaleMinus α β γ * scarfHamiltonianScale α β γ =
      scarfHamiltonianScale α (β - γ) γ * realShiftScaleMinus α β γ := by
  have h2 := scarfHamiltonianScale_eq_realShiftScale_add α (β - γ) γ
  rw [sub_add_cancel] at h2
  exact (intertwine_of_factorizations (scarfHamiltonianScale_eq_realShiftScale α β γ) h2).1

/-- General-scale real raising intertwining relation ($\Delta \beta = +\gamma$). -/
theorem realShiftScalePlus_mul_scarfHamiltonianScale (α β : ℂ) (γ : ℝ) :
    realShiftScalePlus α β γ * scarfHamiltonianScale α (β - γ) γ =
      scarfHamiltonianScale α β γ * realShiftScalePlus α β γ := by
  have h2 := scarfHamiltonianScale_eq_realShiftScale_add α (β - γ) γ
  rw [sub_add_cancel] at h2
  exact (intertwine_of_factorizations (scarfHamiltonianScale_eq_realShiftScale α β γ) h2).2

private lemma scarfHamiltonianScale_mul_I_eq (α β : ℂ) (γ : ℝ) :
    scarfHamiltonianScale (Complex.I * β) (-Complex.I * α) γ = scarfHamiltonianScale α β γ :=
  end_ext_val fun f x ↦ by
    rw [val_scarfHamiltonianScale_apply, val_scarfHamiltonianScale_apply, scarfPotentialScale_def,
      scarfPotentialScale_def]
    have hnum : (Complex.I * β) ^ 2 - (-Complex.I * α) ^ 2 + (γ : ℂ) ^ 2 / 4 +
        2 * (Complex.I * β) * (-Complex.I * α) * Real.sinh (γ * x) =
        α ^ 2 - β ^ 2 + (γ : ℂ) ^ 2 / 4 + 2 * α * β * Real.sinh (γ * x) := by
      linear_combination (β ^ 2 - α ^ 2 - 2 * α * β * Real.sinh (γ * x)) * Complex.I_sq
    rw [hnum]

private lemma complexShiftScale_eq_realShiftScale (α β : ℂ) (γ : ℝ) :
    complexShiftScalePlus α β γ = realShiftScalePlus (Complex.I * β) (-Complex.I * α) γ ∧
      complexShiftScaleMinus α β γ = realShiftScaleMinus (Complex.I * β) (-Complex.I * α) γ ∧
      complexFactorEnergyScale α γ = realFactorEnergyScale (-Complex.I * α) γ := by
  have hb : -Complex.I * (α - (γ : ℂ) / 2 * Complex.I) = -Complex.I * α - (γ : ℂ) / 2 := by
    linear_combination (γ : ℂ) / 2 * Complex.I_sq
  refine ⟨end_ext_val fun f x ↦ ?_, end_ext_val fun f x ↦ ?_, ?_⟩
  · rw [val_complexShiftScalePlus_apply, val_realShiftScalePlus_apply]
    linear_combination hb * Real.tanh (γ * x) * f.val x
  · rw [val_complexShiftScaleMinus_apply, val_realShiftScaleMinus_apply]
    linear_combination hb * Real.tanh (γ * x) * f.val x
  · rw [complexFactorEnergyScale_def, realFactorEnergyScale_def, ← hb]
    linear_combination (α - (γ : ℂ) / 2 * Complex.I) ^ 2 * Complex.I_sq

/-- General-scale complex factorization
$H_{\alpha,\beta,\gamma} = C_{\alpha,\beta,\gamma}^+ C_{\alpha,\beta,\gamma}^- +
\mu_{\alpha,\gamma}$. -/
theorem scarfHamiltonianScale_eq_complexShiftScale (α β : ℂ) (γ : ℝ) :
    scarfHamiltonianScale α β γ =
      complexShiftScalePlus α β γ * complexShiftScaleMinus α β γ +
        algebraMap ℂ (Module.End ℂ SmoothFun) (complexFactorEnergyScale α γ) := by
  obtain ⟨hp, hm, he⟩ := complexShiftScale_eq_realShiftScale α β γ
  rw [← scarfHamiltonianScale_mul_I_eq α β γ, hp, hm, he]
  exact scarfHamiltonianScale_eq_realShiftScale (Complex.I * β) (-Complex.I * α) γ

/-- Partner general-scale complex factorization ($\Delta \alpha = \gamma i$). -/
theorem scarfHamiltonianScale_eq_complexShiftScale_add (α β : ℂ) (γ : ℝ) :
    scarfHamiltonianScale α β γ =
      complexShiftScaleMinus (α + (γ : ℂ) * Complex.I) β γ *
          complexShiftScalePlus (α + (γ : ℂ) * Complex.I) β γ +
        algebraMap ℂ (Module.End ℂ SmoothFun)
          (complexFactorEnergyScale (α + (γ : ℂ) * Complex.I) γ) := by
  obtain ⟨hp, hm, he⟩ := complexShiftScale_eq_realShiftScale (α + (γ : ℂ) * Complex.I) β γ
  have hshift : -Complex.I * (α + (γ : ℂ) * Complex.I) = -Complex.I * α + (γ : ℂ) := by
    linear_combination -(γ : ℂ) * Complex.I_sq
  rw [← scarfHamiltonianScale_mul_I_eq α β γ, hp, hm, he, hshift]
  exact scarfHamiltonianScale_eq_realShiftScale_add (Complex.I * β) (-Complex.I * α) γ

/-- General-scale complex lowering intertwining relation ($\Delta \alpha = -\gamma i$). -/
theorem complexShiftScaleMinus_mul_scarfHamiltonianScale (α β : ℂ) (γ : ℝ) :
    complexShiftScaleMinus α β γ * scarfHamiltonianScale α β γ =
      scarfHamiltonianScale (α - (γ : ℂ) * Complex.I) β γ * complexShiftScaleMinus α β γ := by
  have h2 := scarfHamiltonianScale_eq_complexShiftScale_add (α - (γ : ℂ) * Complex.I) β γ
  rw [sub_add_cancel] at h2
  exact (intertwine_of_factorizations (scarfHamiltonianScale_eq_complexShiftScale α β γ) h2).1

/-- General-scale complex raising intertwining relation ($\Delta \alpha = +\gamma i$). -/
theorem complexShiftScalePlus_mul_scarfHamiltonianScale (α β : ℂ) (γ : ℝ) :
    complexShiftScalePlus α β γ * scarfHamiltonianScale (α - (γ : ℂ) * Complex.I) β γ =
      scarfHamiltonianScale α β γ * complexShiftScalePlus α β γ := by
  have h2 := scarfHamiltonianScale_eq_complexShiftScale_add (α - (γ : ℂ) * Complex.I) β γ
  rw [sub_add_cancel] at h2
  exact (intertwine_of_factorizations (scarfHamiltonianScale_eq_complexShiftScale α β γ) h2).2

end Papers.arxiv_2309_06044
