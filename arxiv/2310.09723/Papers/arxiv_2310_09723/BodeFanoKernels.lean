module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A generalization of
   the achievable rate of a MISO system using Bode-Fano wideband matching theory",
   arXiv:2310.09723 (v1), https://arxiv.org/abs/2310.09723v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bode-Fano Kernels, Bounds, and Rational Scattering Roots

Formalization of the rational impedance-to-scattering transformation, the Bode-Fano transmission-
zero root equation, and the three-case table of Bode-Fano integral kernels and upper bounds for
imaginary-axis roots, open right half-plane roots, and roots at infinity.

## Main declarations

* `rationalLoadScattering`, `rationalLoadScattering_add_ne_zero`,
  `rationalLoadScattering_normSq_sub`, `rationalLoadScattering_norm_le_one`,
  `rationalLoadScattering_norm_lt_one`: rational Cayley transform and passivity contraction bounds.
* `IsBodeFanoRoot`, `isBodeFanoRoot_neg`, `isBodeFanoRoot_conj`,
  `isBodeFanoRoot_imagAxis_iff`: root equation `S_eq(-s) * S_eq(s) - 1 = 0` and its symmetries.
* `table1ImagAxisXi`, `table1ImagAxisXi_zero`, `table1ImagAxisXi_nonneg`,
  `integral_table1ImagAxisXi_zero`, `table1ImagAxisBound`: imaginary-axis kernel and bound.
* `table1RHPTypoXi`, `rhpRootXi`, `rhpRootXi_eq`, `rhpRootXi_pos`, `rhpRootXi_continuous`,
  `integrableOn_rhpRootXi`, `integral_rhpRootXi`, `integral_rhpRootXi_pos`,
  `integrableOn_rhpRootXi_Ioi`, `integral_rhpRootXi_Ioi`, `table1RHPBound`, `rhpBoxCarRatio`,
  `table1_row2_typo_counterexample`: open right half-plane kernel, closed-form arctan integral,
  frequency-flat reflection ratio, and counterexample witnessing the constant-frequency typo.
* `table1InfXi`, `integral_table1InfXi`, `table1InfBound`: root-at-infinity kernel and bound.

## Source correspondence

Read against `main_Nitish_TWC_preprint.tex` (`arXiv:2310.09723v1`):

* Appendix A (`\label{app: Seq s}`, L2059–2065): `rationalLoadScattering` and passivity bounds.
* Appendix B (`\label{app: fbfi bfi}`, Eq. `\label{eqn: seq root}` `(26)`, L2069–2097):
  `IsBodeFanoRoot` and symmetries.
* Table 1 (`\label{tab: eval bf functions}`, L2048–2056) and Section 4.3 (`Eq. (25)`, L1689–1691):
  `table1ImagAxisXi`, `table1ImagAxisBound`, `table1RHPTypoXi`, `rhpRootXi`, `table1RHPBound`,
  `rhpBoxCarRatio`, `table1_row2_typo_counterexample`, `table1InfXi`, `table1InfBound`.
-/

public section
noncomputable section

namespace Papers.arxiv_2310_09723

open MeasureTheory Set Filter

/-! ### Section 1: Rational Impedance-to-Scattering Transformation -/

/-- Rational impedance-to-scattering Cayley transform `(Z_eq - Z₀) / (Z_eq + Z₀)`. -/
def rationalLoadScattering (Z_eq Z₀ : ℂ) : ℂ :=
  (Z_eq - Z₀) / (Z_eq + Z₀)

/-- Defining formula for `rationalLoadScattering`. -/
theorem rationalLoadScattering_def :
    rationalLoadScattering = fun Z_eq Z₀ ↦ (Z_eq - Z₀) / (Z_eq + Z₀) := by rfl

/-- Pointwise evaluation of `rationalLoadScattering`. -/
@[simp]
theorem rationalLoadScattering_apply (Z_eq Z₀ : ℂ) :
    rationalLoadScattering Z_eq Z₀ = (Z_eq - Z₀) / (Z_eq + Z₀) := by rfl

/-- The denominator `Z_eq + Z₀` is nonzero when `0 < Z₀.re` and `0 ≤ Z_eq.re`. -/
theorem rationalLoadScattering_add_ne_zero {Z_eq Z₀ : ℂ} (hZ₀ : 0 < Z₀.re) (hZ : 0 ≤ Z_eq.re) :
    Z_eq + Z₀ ≠ 0 := by
  intro h
  have hre : (Z_eq + Z₀).re = 0 := by simp [h]
  simp only [Complex.add_re] at hre
  linarith

/-- General complex norm-squared deficit identity for `rationalLoadScattering`. -/
theorem rationalLoadScattering_normSq_sub_general {Z_eq Z₀ : ℂ} (hden : Z_eq + Z₀ ≠ 0) :
    1 - ‖rationalLoadScattering Z_eq Z₀‖ ^ 2 =
      (4 * (Z_eq.re * Z₀.re + Z_eq.im * Z₀.im)) / ‖Z_eq + Z₀‖ ^ 2 := by
  have hnorm_pos : 0 < ‖Z_eq + Z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  rw [rationalLoadScattering_apply, norm_div, div_pow, one_sub_div hnorm_pos.ne']
  congr 1
  have hadd : ‖Z_eq + Z₀‖ ^ 2 = (Z_eq.re + Z₀.re) ^ 2 + (Z_eq.im + Z₀.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hsub : ‖Z_eq - Z₀‖ ^ 2 = (Z_eq.re - Z₀.re) ^ 2 + (Z_eq.im - Z₀.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [hadd, hsub]
  ring

/-- Norm-squared deficit identity for `rationalLoadScattering` with real positive characteristic
impedance (`0 < Z₀.re`, `Z₀.im = 0`) and passive load impedance (`0 ≤ Z_eq.re`). -/
theorem rationalLoadScattering_normSq_sub {Z_eq Z₀ : ℂ} (hZ₀ : 0 < Z₀.re) (hZ₀_im : Z₀.im = 0)
    (hZ : 0 ≤ Z_eq.re) :
    1 - ‖rationalLoadScattering Z_eq Z₀‖ ^ 2 = (4 * Z_eq.re * Z₀.re) / ‖Z_eq + Z₀‖ ^ 2 := by
  have hden := rationalLoadScattering_add_ne_zero hZ₀ hZ
  rw [rationalLoadScattering_normSq_sub_general hden, hZ₀_im]
  ring

/-- A passive load (`0 ≤ Z_eq.re`) with real positive characteristic impedance (`0 < Z₀.re`,
`Z₀.im = 0`) has scattering magnitude at most `1`. -/
theorem rationalLoadScattering_norm_le_one {Z_eq Z₀ : ℂ} (hZ₀ : 0 < Z₀.re) (hZ₀_im : Z₀.im = 0)
    (hZ : 0 ≤ Z_eq.re) :
    ‖rationalLoadScattering Z_eq Z₀‖ ≤ 1 := by
  have hsub : 0 ≤ 1 - ‖rationalLoadScattering Z_eq Z₀‖ ^ 2 := by
    rw [rationalLoadScattering_normSq_sub hZ₀ hZ₀_im hZ]; positivity
  nlinarith [norm_nonneg (rationalLoadScattering Z_eq Z₀)]

/-- A strictly passive load (`0 < Z_eq.re`) with real positive characteristic impedance
(`0 < Z₀.re`, `Z₀.im = 0`) has scattering magnitude strictly less than `1`. -/
theorem rationalLoadScattering_norm_lt_one {Z_eq Z₀ : ℂ} (hZ₀ : 0 < Z₀.re) (hZ₀_im : Z₀.im = 0)
    (hZ : 0 < Z_eq.re) :
    ‖rationalLoadScattering Z_eq Z₀‖ < 1 := by
  have hnorm_pos : 0 < ‖Z_eq + Z₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (rationalLoadScattering_add_ne_zero hZ₀ hZ.le))
  have hsub : 0 < 1 - ‖rationalLoadScattering Z_eq Z₀‖ ^ 2 := by
    rw [rationalLoadScattering_normSq_sub hZ₀ hZ₀_im hZ.le]; positivity
  nlinarith [norm_nonneg (rationalLoadScattering Z_eq Z₀)]

/-! ### Section 2: Bode-Fano Root Equation and Symmetries -/

/-- Bode-Fano transmission-zero root equation `S_eq(-s) * S_eq(s) - 1 = 0`. -/
def IsBodeFanoRoot (S_eq : ℂ → ℂ) (s : ℂ) : Prop :=
  S_eq (-s) * S_eq s - 1 = 0

/-- Defining formula for `IsBodeFanoRoot`. -/
theorem isBodeFanoRoot_def :
    IsBodeFanoRoot = fun S_eq s ↦ S_eq (-s) * S_eq s - 1 = 0 := by rfl

/-- Equivalence between `IsBodeFanoRoot S_eq s` and `S_eq (-s) * S_eq s = 1`. -/
@[simp]
theorem isBodeFanoRoot_iff (S_eq : ℂ → ℂ) (s : ℂ) :
    IsBodeFanoRoot S_eq s ↔ S_eq (-s) * S_eq s = 1 := by
  exact sub_eq_zero

/-- The Bode-Fano root set is symmetric under negation `s ↦ -s`. -/
theorem isBodeFanoRoot_neg (S_eq : ℂ → ℂ) (s : ℂ) :
    IsBodeFanoRoot S_eq (-s) ↔ IsBodeFanoRoot S_eq s := by
  simp [mul_comm]

/-- For a real-symmetric scattering function (`S_eq (star w) = star (S_eq w)`), the Bode-Fano
root set is closed under complex conjugation. -/
theorem isBodeFanoRoot_conj {S_eq : ℂ → ℂ} (hreal : ∀ w, S_eq (star w) = star (S_eq w)) (s : ℂ) :
    IsBodeFanoRoot S_eq (star s) ↔ IsBodeFanoRoot S_eq s := by
  rw [isBodeFanoRoot_iff, isBodeFanoRoot_iff]
  have hneg : -star s = star (-s) := by simp
  rw [hneg, hreal (-s), hreal s, ← star_mul, mul_comm (S_eq s) (S_eq (-s))]
  exact ⟨fun h ↦ by simpa using congrArg star h, fun h ↦ by simp [h]⟩

/-- For a real-symmetric scattering function, a purely imaginary frequency `j * ω` is a Bode-Fano
root if and only if the reflection magnitude equals `1`. -/
theorem isBodeFanoRoot_imagAxis_iff {S_eq : ℂ → ℂ} (hreal : ∀ w, S_eq (star w) = star (S_eq w))
    (ω : ℝ) :
    IsBodeFanoRoot S_eq (Complex.I * ω) ↔ ‖S_eq (Complex.I * ω)‖ = 1 := by
  rw [isBodeFanoRoot_iff]
  have hstar : -(Complex.I * (ω : ℂ)) = star (Complex.I * (ω : ℂ)) := by simp [mul_comm]
  rw [hstar, hreal (Complex.I * ω), Complex.star_def, Complex.conj_mul']
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre : ((‖S_eq (Complex.I * ω)‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using h
  have hsq : ‖S_eq (Complex.I * ω)‖ ^ 2 = 1 := by exact_mod_cast hre
  nlinarith [norm_nonneg (S_eq (Complex.I * ω))]

/-! ### Section 3: Imaginary-Axis Root Kernel and Bound -/

/-- Bode-Fano frequency kernel `ξ_{BF,i}(f)` for an imaginary-axis root `s_i = j 2π f_i`. -/
def table1ImagAxisXi (f_i f : ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) * (1 / (f_i - f) ^ 2 + 1 / (f_i + f) ^ 2)

/-- Defining formula for `table1ImagAxisXi`. -/
theorem table1ImagAxisXi_def :
    table1ImagAxisXi =
      fun f_i f ↦ (1 / (4 * Real.pi ^ 2)) * (1 / (f_i - f) ^ 2 + 1 / (f_i + f) ^ 2) := by rfl

/-- Pointwise evaluation of `table1ImagAxisXi`. -/
theorem table1ImagAxisXi_apply (f_i f : ℝ) :
    table1ImagAxisXi f_i f =
      (1 / (4 * Real.pi ^ 2)) * (1 / (f_i - f) ^ 2 + 1 / (f_i + f) ^ 2) := by rfl

/-- At `f_i = 0` (root at the origin), `table1ImagAxisXi 0 f = 1 / (2 * π^2 * f^2)`. -/
theorem table1ImagAxisXi_zero (f : ℝ) :
    table1ImagAxisXi 0 f = 1 / (2 * Real.pi ^ 2 * f ^ 2) := by
  rw [table1ImagAxisXi_apply]
  by_cases hf : f = 0
  · simp [hf]
  · simp only [zero_sub, zero_add, neg_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

/-- The imaginary-axis Bode-Fano kernel is everywhere nonnegative. -/
theorem table1ImagAxisXi_nonneg (f_i f : ℝ) : 0 ≤ table1ImagAxisXi f_i f := by
  rw [table1ImagAxisXi_apply]; positivity

/-- Passband integral of `table1ImagAxisXi 0` on `[fMin, fMax]` for `0 < fMin ≤ fMax`. -/
theorem integral_table1ImagAxisXi_zero {fMin fMax : ℝ} (hfMin : 0 < fMin) (hle : fMin ≤ fMax) :
    ∫ f in Set.Icc fMin fMax, table1ImagAxisXi 0 f =
      (1 / (2 * Real.pi ^ 2)) * (1 / fMin - 1 / fMax) := by
  have hcongr : EqOn (table1ImagAxisXi 0) (fun f ↦ (1 / (2 * Real.pi ^ 2)) * (f ^ 2)⁻¹)
      (Set.Icc fMin fMax) := fun f _ ↦ by rw [table1ImagAxisXi_zero]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_const_mul]
  have hderiv : ∀ f ∈ Set.uIcc fMin fMax, HasDerivAt (fun x : ℝ ↦ -(x⁻¹)) ((f ^ 2)⁻¹) f := by
    intro f hf
    rw [Set.uIcc_of_le hle] at hf
    simpa [neg_neg] using (hasDerivAt_inv (lt_of_lt_of_le hfMin hf.1).ne').fun_neg
  have hint : IntervalIntegrable (fun f : ℝ ↦ (f ^ 2)⁻¹) volume fMin fMax := by
    refine ContinuousOn.intervalIntegrable fun f hf ↦ ?_
    rw [Set.uIcc_of_le hle] at hf
    exact ((continuousAt_id.pow 2).inv₀
      (pow_ne_zero 2 (lt_of_lt_of_le hfMin hf.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Bode-Fano upper bound `B_{BF,i}` for an imaginary-axis root `s_i = j 2π f_i`. -/
def table1ImagAxisBound {Np Nz : ℕ} (p_eq : Fin Np → ℂ) (z_eq : Fin Nz → ℂ) (f_i : ℝ) : ℂ :=
  -((∑ ℓ, (p_eq ℓ - Complex.I * (2 * Real.pi * f_i))⁻¹) +
    (∑ m, (z_eq m + Complex.I * (2 * Real.pi * f_i))⁻¹))

/-- Defining formula for `table1ImagAxisBound`. -/
theorem table1ImagAxisBound_def {Np Nz : ℕ} :
    table1ImagAxisBound (Np := Np) (Nz := Nz) =
      fun (p_eq : Fin Np → ℂ) (z_eq : Fin Nz → ℂ) (f_i : ℝ) ↦
        -((∑ ℓ, (p_eq ℓ - Complex.I * (2 * Real.pi * f_i))⁻¹) +
          (∑ m, (z_eq m + Complex.I * (2 * Real.pi * f_i))⁻¹)) := by rfl

/-- Pointwise evaluation of `table1ImagAxisBound`. -/
theorem table1ImagAxisBound_apply {Np Nz : ℕ} (p_eq : Fin Np → ℂ) (z_eq : Fin Nz → ℂ) (f_i : ℝ) :
    table1ImagAxisBound p_eq z_eq f_i =
      -((∑ ℓ, (p_eq ℓ - Complex.I * (2 * Real.pi * f_i))⁻¹) +
        (∑ m, (z_eq m + Complex.I * (2 * Real.pi * f_i))⁻¹)) := by rfl

/-- Specialization of `table1ImagAxisBound` at `f_i = 0`. -/
theorem table1ImagAxisBound_zero {Np Nz : ℕ} (p_eq : Fin Np → ℂ) (z_eq : Fin Nz → ℂ) :
    table1ImagAxisBound p_eq z_eq 0 = -((∑ ℓ, (p_eq ℓ)⁻¹) + (∑ m, (z_eq m)⁻¹)) := by
  simp [table1ImagAxisBound_apply]

/-! ### Section 4: Open Right Half-Plane Root Kernel, Integrals, and Erratum Witness -/

/-- Verbatim open right half-plane kernel expression containing the constant-frequency subscript
typo `f_i` in place of the frequency variable `f`. -/
def table1RHPTypoXi (s_i : ℂ) (f_i _f : ℝ) : ℝ :=
  (1 / (s_i - Complex.I * (2 * Real.pi * f_i)) +
    1 / (s_i + Complex.I * (2 * Real.pi * f_i))).re

/-- Defining formula for `table1RHPTypoXi`. -/
theorem table1RHPTypoXi_def :
    table1RHPTypoXi =
      fun (s_i : ℂ) (f_i _f : ℝ) ↦
        (1 / (s_i - Complex.I * (2 * Real.pi * f_i)) +
          1 / (s_i + Complex.I * (2 * Real.pi * f_i))).re := by rfl

/-- Pointwise evaluation of `table1RHPTypoXi`. -/
theorem table1RHPTypoXi_apply (s_i : ℂ) (f_i f : ℝ) :
    table1RHPTypoXi s_i f_i f =
      (1 / (s_i - Complex.I * (2 * Real.pi * f_i)) +
        1 / (s_i + Complex.I * (2 * Real.pi * f_i))).re := by rfl

/-- Corrected Bode-Fano frequency kernel `ξ_{BF,i}(f)` for an open right half-plane root
`s_i` (`Re s_i > 0`), depending on the integration frequency `f`. -/
def rhpRootXi (s_i : ℂ) (f : ℝ) : ℝ :=
  (1 / (s_i - Complex.I * (2 * Real.pi * f)) +
    1 / (s_i + Complex.I * (2 * Real.pi * f))).re

/-- Defining formula for `rhpRootXi`. -/
theorem rhpRootXi_def :
    rhpRootXi =
      fun (s_i : ℂ) (f : ℝ) ↦
        (1 / (s_i - Complex.I * (2 * Real.pi * f)) +
          1 / (s_i + Complex.I * (2 * Real.pi * f))).re := by rfl

/-- Pointwise evaluation of `rhpRootXi`. -/
theorem rhpRootXi_apply (s_i : ℂ) (f : ℝ) :
    rhpRootXi s_i f =
      (1 / (s_i - Complex.I * (2 * Real.pi * f)) +
        1 / (s_i + Complex.I * (2 * Real.pi * f))).re := by rfl

/-- The verbatim typo expression ignores `f` and equals `rhpRootXi s_i f_i`. -/
@[simp]
theorem table1RHPTypoXi_eq_rhpRootXi (s_i : ℂ) (f_i f : ℝ) :
    table1RHPTypoXi s_i f_i f = rhpRootXi s_i f_i := by rfl

/-- Explicit real-algebraic formula for the open right half-plane kernel `rhpRootXi`. -/
theorem rhpRootXi_eq (s_i : ℂ) (f : ℝ) :
    rhpRootXi s_i f =
      s_i.re / (s_i.re ^ 2 + (s_i.im - 2 * Real.pi * f) ^ 2) +
      s_i.re / (s_i.re ^ 2 + (s_i.im + 2 * Real.pi * f) ^ 2) := by
  rw [rhpRootXi_apply, Complex.add_re, one_div, one_div, Complex.inv_re, Complex.inv_re,
    Complex.normSq_apply, Complex.normSq_apply]
  have h1re : (s_i - Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ))).re = s_i.re := by simp
  have h1im : (s_i - Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ))).im =
      s_i.im - 2 * Real.pi * f := by simp [mul_assoc]
  have h2re : (s_i + Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ))).re = s_i.re := by simp
  have h2im : (s_i + Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ))).im =
      s_i.im + 2 * Real.pi * f := by simp [mul_assoc]
  rw [h1re, h1im, h2re, h2im]
  simp only [sq]

/-- The open right half-plane kernel `rhpRootXi s_i` is strictly positive whenever `0 < s_i.re`. -/
theorem rhpRootXi_pos {s_i : ℂ} (hs : 0 < s_i.re) (f : ℝ) : 0 < rhpRootXi s_i f := by
  rw [rhpRootXi_eq]; positivity

/-- The open right half-plane kernel `rhpRootXi s_i` is continuous on `ℝ` when `0 < s_i.re`. -/
theorem rhpRootXi_continuous {s_i : ℂ} (hs : 0 < s_i.re) : Continuous (rhpRootXi s_i) := by
  rw [funext (rhpRootXi_eq s_i)]
  have h1 : Continuous fun f : ℝ ↦ s_i.re ^ 2 + (s_i.im - 2 * Real.pi * f) ^ 2 := by fun_prop
  have h2 : Continuous fun f : ℝ ↦ s_i.re ^ 2 + (s_i.im + 2 * Real.pi * f) ^ 2 := by fun_prop
  exact (continuous_const.div h1 fun _ ↦ by positivity).add
    (continuous_const.div h2 fun _ ↦ by positivity)

/-- `rhpRootXi s_i` is integrable on every compact band `[fMin, fMax]` when `0 < s_i.re`. -/
theorem integrableOn_rhpRootXi {s_i : ℂ} (hs : 0 < s_i.re) (fMin fMax : ℝ) :
    IntegrableOn (rhpRootXi s_i) (Set.Icc fMin fMax) :=
  (rhpRootXi_continuous hs).continuousOn.integrableOn_Icc

private def rhpRootXiAntideriv (s_i : ℂ) (f : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (Real.arctan ((2 * Real.pi * f - s_i.im) / s_i.re) +
     Real.arctan ((2 * Real.pi * f + s_i.im) / s_i.re))

private theorem hasDerivAt_rhpRootXiAntideriv {s_i : ℂ} (hs : 0 < s_i.re) (f : ℝ) :
    HasDerivAt (rhpRootXiAntideriv s_i) (rhpRootXi s_i f) f := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha : s_i.re ≠ 0 := hs.ne'
  have hlin1 : HasDerivAt (fun x : ℝ ↦ (2 * Real.pi * x - s_i.im) / s_i.re)
      (2 * Real.pi / s_i.re) f := by
    simpa [mul_one] using (((hasDerivAt_id f).const_mul (2 * Real.pi)).sub_const s_i.im).div_const
      s_i.re
  have hlin2 : HasDerivAt (fun x : ℝ ↦ (2 * Real.pi * x + s_i.im) / s_i.re)
      (2 * Real.pi / s_i.re) f := by
    simpa [mul_one] using (((hasDerivAt_id f).const_mul (2 * Real.pi)).add_const s_i.im).div_const
      s_i.re
  have hsum : HasDerivAt (rhpRootXiAntideriv s_i)
      ((1 / (2 * Real.pi)) *
        (1 / (1 + ((2 * Real.pi * f - s_i.im) / s_i.re) ^ 2) * (2 * Real.pi / s_i.re) +
         1 / (1 + ((2 * Real.pi * f + s_i.im) / s_i.re) ^ 2) * (2 * Real.pi / s_i.re))) f :=
    (((Real.hasDerivAt_arctan _).comp f hlin1).fun_add
      ((Real.hasDerivAt_arctan _).comp f hlin2)).const_mul (1 / (2 * Real.pi))
  convert hsum using 1
  rw [rhpRootXi_eq]
  have hd1 : s_i.re ^ 2 + (s_i.im - 2 * Real.pi * f) ^ 2 ≠ 0 := by positivity
  have hd2 : s_i.re ^ 2 + (s_i.im + 2 * Real.pi * f) ^ 2 ≠ 0 := by positivity
  have hq1 : 1 + ((2 * Real.pi * f - s_i.im) / s_i.re) ^ 2 ≠ 0 := by positivity
  have hq2 : 1 + ((2 * Real.pi * f + s_i.im) / s_i.re) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Closed-form arctan formula for the passband integral of `rhpRootXi s_i` on `[fMin, fMax]`
whenever `0 < s_i.re` and `fMin ≤ fMax`. -/
theorem integral_rhpRootXi {s_i : ℂ} (hs : 0 < s_i.re) {fMin fMax : ℝ} (hle : fMin ≤ fMax) :
    ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f =
      (1 / (2 * Real.pi)) *
        ((Real.arctan ((2 * Real.pi * fMax - s_i.im) / s_i.re) +
          Real.arctan ((2 * Real.pi * fMax + s_i.im) / s_i.re)) -
         (Real.arctan ((2 * Real.pi * fMin - s_i.im) / s_i.re) +
          Real.arctan ((2 * Real.pi * fMin + s_i.im) / s_i.re))) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun f _ ↦ hasDerivAt_rhpRootXiAntideriv hs f)
      ((rhpRootXi_continuous hs).intervalIntegrable fMin fMax)]
  simp only [rhpRootXiAntideriv]
  ring

/-- The passband integral of `rhpRootXi s_i` over `[fMin, fMax]` (`fMin < fMax`) is strictly
positive whenever `0 < s_i.re`. -/
theorem integral_rhpRootXi_pos {s_i : ℂ} (hs : 0 < s_i.re) {fMin fMax : ℝ} (hlt : fMin < fMax) :
    0 < ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f := by
  rw [integral_rhpRootXi hs hlt.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (2 * Real.pi * fMin - s_i.im) / s_i.re < (2 * Real.pi * fMax - s_i.im) / s_i.re :=
    div_lt_div_of_pos_right (by nlinarith) hs
  have h2 : (2 * Real.pi * fMin + s_i.im) / s_i.re < (2 * Real.pi * fMax + s_i.im) / s_i.re :=
    div_lt_div_of_pos_right (by nlinarith) hs
  have hdiff : 0 <
      (Real.arctan ((2 * Real.pi * fMax - s_i.im) / s_i.re) +
       Real.arctan ((2 * Real.pi * fMax + s_i.im) / s_i.re)) -
      (Real.arctan ((2 * Real.pi * fMin - s_i.im) / s_i.re) +
       Real.arctan ((2 * Real.pi * fMin + s_i.im) / s_i.re)) := by
    linarith [Real.arctan_strictMono h1, Real.arctan_strictMono h2]
  positivity

private theorem tendsto_rhpRootXiAntideriv_atTop {s_i : ℂ} (hs : 0 < s_i.re) :
    Tendsto (rhpRootXiAntideriv s_i) atTop (nhds (1 / 2 : ℝ)) := by
  have hscale : 0 < 2 * Real.pi / s_i.re := by have := Real.pi_pos; positivity
  have hlin1 : Tendsto (fun f : ℝ ↦ (2 * Real.pi * f - s_i.im) / s_i.re) atTop atTop :=
    ((tendsto_id.const_mul_atTop hscale).atTop_add
      (tendsto_const_nhds (x := -s_i.im / s_i.re))).congr fun f ↦ by simp only [id_eq]; ring
  have hlin2 : Tendsto (fun f : ℝ ↦ (2 * Real.pi * f + s_i.im) / s_i.re) atTop atTop :=
    ((tendsto_id.const_mul_atTop hscale).atTop_add
      (tendsto_const_nhds (x := s_i.im / s_i.re))).congr fun f ↦ by simp only [id_eq]; ring
  have hat1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hlin1
  have hat2 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hlin2
  have hlim := (hat1.add hat2).const_mul (1 / (2 * Real.pi))
  have hval : (1 / (2 * Real.pi)) * (Real.pi / 2 + Real.pi / 2) = (1 / 2 : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  rwa [hval] at hlim

/-- The corrected kernel `rhpRootXi s_i` is integrable on `(0, ∞)` whenever `0 < s_i.re`. -/
theorem integrableOn_rhpRootXi_Ioi {s_i : ℂ} (hs : 0 < s_i.re) :
    IntegrableOn (rhpRootXi s_i) (Set.Ioi (0 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun f _ ↦ hasDerivAt_rhpRootXiAntideriv hs f)
    (fun f _ ↦ (rhpRootXi_pos hs f).le) (tendsto_rhpRootXiAntideriv_atTop hs)

/-- The improper integral of `rhpRootXi s_i` over `(0, ∞)` equals `1 / 2` for every open right
half-plane root `s_i` (`0 < s_i.re`). -/
theorem integral_rhpRootXi_Ioi {s_i : ℂ} (hs : 0 < s_i.re) :
    ∫ f in Set.Ioi (0 : ℝ), rhpRootXi s_i f = 1 / 2 := by
  have h0 : rhpRootXiAntideriv s_i 0 = 0 := by
    simp only [rhpRootXiAntideriv]
    have hneg : (2 * Real.pi * 0 - s_i.im) / s_i.re = -((2 * Real.pi * 0 + s_i.im) / s_i.re) := by
      ring
    rw [hneg, Real.arctan_neg]; ring
  simpa [h0] using integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun f _ ↦ hasDerivAt_rhpRootXiAntideriv hs f) (fun f _ ↦ (rhpRootXi_pos hs f).le)
    (tendsto_rhpRootXiAntideriv_atTop hs)

/-- Bode-Fano upper bound `B_{BF,i}` for an open right half-plane root `s_i` (`Re s_i > 0`). -/
def table1RHPBound {Nz : ℕ} (S_eq : ℂ → ℂ) (z_eq : Fin Nz → ℂ) (s_i : ℂ) : ℝ :=
  -Real.log ‖S_eq s_i * (∏ m, (s_i + z_eq m)) / (∏ m, (s_i - z_eq m))‖

/-- Defining formula for `table1RHPBound`. -/
theorem table1RHPBound_def {Nz : ℕ} :
    table1RHPBound (Nz := Nz) =
      fun (S_eq : ℂ → ℂ) (z_eq : Fin Nz → ℂ) (s_i : ℂ) ↦
        -Real.log ‖S_eq s_i * (∏ m, (s_i + z_eq m)) / (∏ m, (s_i - z_eq m))‖ := by rfl

/-- Pointwise evaluation of `table1RHPBound`. -/
theorem table1RHPBound_apply {Nz : ℕ} (S_eq : ℂ → ℂ) (z_eq : Fin Nz → ℂ) (s_i : ℂ) :
    table1RHPBound S_eq z_eq s_i =
      -Real.log ‖S_eq s_i * (∏ m, (s_i + z_eq m)) / (∏ m, (s_i - z_eq m))‖ := by rfl

/-- `table1RHPBound` is nonnegative whenever the Blaschke-adjusted norm is at most `1`. -/
theorem table1RHPBound_nonneg {Nz : ℕ} {S_eq : ℂ → ℂ} {z_eq : Fin Nz → ℂ} {s_i : ℂ}
    (hnorm : ‖S_eq s_i * (∏ m, (s_i + z_eq m)) / (∏ m, (s_i - z_eq m))‖ ≤ 1) :
    0 ≤ table1RHPBound S_eq z_eq s_i := by
  rw [table1RHPBound_apply, neg_nonneg]
  exact Real.log_nonpos (norm_nonneg _) hnorm

/-- Frequency-flat reflection ratio `r_i` for an open right half-plane Bode-Fano constraint on
the passband `[fMin, fMax]`. -/
def rhpBoxCarRatio {Nz : ℕ} (S_eq : ℂ → ℂ) (z_eq : Fin Nz → ℂ) (s_i : ℂ) (fMin fMax : ℝ) : ℝ :=
  Real.exp (-table1RHPBound S_eq z_eq s_i / ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f)

/-- Defining formula for `rhpBoxCarRatio`. -/
theorem rhpBoxCarRatio_def {Nz : ℕ} :
    rhpBoxCarRatio (Nz := Nz) =
      fun (S_eq : ℂ → ℂ) (z_eq : Fin Nz → ℂ) (s_i : ℂ) (fMin fMax : ℝ) ↦
        Real.exp (-table1RHPBound S_eq z_eq s_i / ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f) := by
  rfl

/-- Pointwise evaluation of `rhpBoxCarRatio`. -/
theorem rhpBoxCarRatio_apply {Nz : ℕ} (S_eq : ℂ → ℂ) (z_eq : Fin Nz → ℂ) (s_i : ℂ)
    (fMin fMax : ℝ) :
    rhpBoxCarRatio S_eq z_eq s_i fMin fMax =
      Real.exp (-table1RHPBound S_eq z_eq s_i / ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f) := by
  rfl

/-- Explicit logarithmic form of `rhpBoxCarRatio`. -/
theorem rhpBoxCarRatio_eq {Nz : ℕ} (S_eq : ℂ → ℂ) (z_eq : Fin Nz → ℂ) (s_i : ℂ) (fMin fMax : ℝ) :
    rhpBoxCarRatio S_eq z_eq s_i fMin fMax =
      Real.exp (Real.log ‖S_eq s_i * (∏ m, (s_i + z_eq m)) / (∏ m, (s_i - z_eq m))‖ /
        ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f) := by
  rw [rhpBoxCarRatio_apply, table1RHPBound_apply, neg_neg]

/-- The constant passband transmission `1 - rhpBoxCarRatio` saturates the open right half-plane
Bode-Fano integral constraint over `[fMin, fMax]`. -/
theorem rhpBoxCarRatio_bodeFano_eq {Nz : ℕ} {S_eq : ℂ → ℂ} {z_eq : Fin Nz → ℂ} {s_i : ℂ}
    {fMin fMax : ℝ} (hs : 0 < s_i.re) (hlt : fMin < fMax) :
    ∫ f in Set.Icc fMin fMax,
      rhpRootXi s_i f * Real.log (1 / (1 - (1 - rhpBoxCarRatio S_eq z_eq s_i fMin fMax))) =
      table1RHPBound S_eq z_eq s_i := by
  have hint_pos : 0 < ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f :=
    integral_rhpRootXi_pos hs hlt
  have hlog : Real.log (1 / (1 - (1 - rhpBoxCarRatio S_eq z_eq s_i fMin fMax))) =
      table1RHPBound S_eq z_eq s_i / ∫ f in Set.Icc fMin fMax, rhpRootXi s_i f := by
    rw [sub_sub_cancel, one_div, Real.log_inv, rhpBoxCarRatio_apply, Real.log_exp,
      neg_div, neg_neg]
  simp only [hlog, MeasureTheory.integral_mul_const]
  exact mul_div_cancel₀ _ hint_pos.ne'

/-- Counterexample witnessing the constant-frequency subscript typo in the open right half-plane
row of the kernel table: at `s₀ = 1` (`0 < s₀.re`) and `f_i = 0`, `table1RHPTypoXi 1 0` is
constantly `2`, disagrees with `rhpRootXi 1` at `f = 1`, and is not integrable on `(0, ∞)`. -/
theorem table1_row2_typo_counterexample :
    0 < (1 : ℂ).re ∧
    table1RHPTypoXi (1 : ℂ) 0 1 ≠ rhpRootXi (1 : ℂ) 1 ∧
    ¬ IntegrableOn (table1RHPTypoXi (1 : ℂ) 0) (Set.Ioi (0 : ℝ)) := by
  have hre : 0 < (1 : ℂ).re := by simp
  have htypo_eq : ∀ f : ℝ, table1RHPTypoXi (1 : ℂ) 0 f = 2 := fun f ↦ by
    rw [table1RHPTypoXi_eq_rhpRootXi, rhpRootXi_eq]; norm_num
  have hne : table1RHPTypoXi (1 : ℂ) 0 1 ≠ rhpRootXi (1 : ℂ) 1 := by
    rw [htypo_eq 1, rhpRootXi_eq]
    simp only [Complex.one_re, Complex.one_im, one_pow, zero_sub, zero_add, neg_sq, mul_one]
    have hpi : 0 < (2 * Real.pi) ^ 2 := by positivity
    have hlt : 1 / (1 + (2 * Real.pi) ^ 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hnotint : ¬ IntegrableOn (table1RHPTypoXi (1 : ℂ) 0) (Set.Ioi (0 : ℝ)) := by
    rw [show table1RHPTypoXi (1 : ℂ) 0 = fun _ ↦ (2 : ℝ) from funext htypo_eq,
      MeasureTheory.integrableOn_const_iff]
    push Not
    exact ⟨by norm_num, Real.volume_Ioi.ge⟩
  exact ⟨hre, hne, hnotint⟩

/-! ### Section 5: Root at Infinity Kernel and Bound -/

/-- Bode-Fano frequency kernel `ξ_{BF,i}(f) = 1` for a root at infinity `s_i = ∞`. -/
def table1InfXi (_f : ℝ) : ℝ := 1

/-- Defining formula for `table1InfXi`. -/
theorem table1InfXi_def : table1InfXi = fun _f ↦ (1 : ℝ) := by rfl

/-- Pointwise evaluation of `table1InfXi`. -/
@[simp]
theorem table1InfXi_apply (f : ℝ) : table1InfXi f = 1 := by rfl

/-- The root-at-infinity kernel is integrable on every compact band `[fMin, fMax]`. -/
theorem integrableOn_table1InfXi (fMin fMax : ℝ) :
    IntegrableOn table1InfXi (Set.Icc fMin fMax) := by
  rw [table1InfXi_def]; exact integrableOn_const (by simp)

/-- The passband integral of `table1InfXi` on `[fMin, fMax]` equals `fMax - fMin`. -/
theorem integral_table1InfXi {fMin fMax : ℝ} (hle : fMin ≤ fMax) :
    ∫ f in Set.Icc fMin fMax, table1InfXi f = fMax - fMin := by
  simp [table1InfXi_def, hle]

/-- Bode-Fano upper bound `B_{BF,i}` for a root at infinity `s_i = ∞`. -/
def table1InfBound {Np Nz : ℕ} (p_eq : Fin Np → ℂ) (z_eq : Fin Nz → ℂ) : ℂ :=
  -(1 / 2 : ℂ) * (∑ ℓ, p_eq ℓ + ∑ m, z_eq m)

/-- Defining formula for `table1InfBound`. -/
theorem table1InfBound_def {Np Nz : ℕ} :
    table1InfBound (Np := Np) (Nz := Nz) =
      fun (p_eq : Fin Np → ℂ) (z_eq : Fin Nz → ℂ) ↦
        -(1 / 2 : ℂ) * (∑ ℓ, p_eq ℓ + ∑ m, z_eq m) := by rfl

/-- Pointwise evaluation of `table1InfBound`. -/
theorem table1InfBound_apply {Np Nz : ℕ} (p_eq : Fin Np → ℂ) (z_eq : Fin Nz → ℂ) :
    table1InfBound p_eq z_eq = -(1 / 2 : ℂ) * (∑ ℓ, p_eq ℓ + ∑ m, z_eq m) := by rfl

end Papers.arxiv_2310_09723
