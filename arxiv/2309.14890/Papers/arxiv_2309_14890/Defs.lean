module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Core Definitions and Periodic Fourier API for Bidirectional Dispersive Revival

This module develops the foundational analytic and algebraic definitions for the periodic
initial-boundary value theory of bidirectional dispersive hyperbolic equations on $[0, 2\pi]$,
following `arXiv:2309.14890` (`fkoqy.tex`).

## Main declarations

* `Papers.«arxiv-2309.14890».periodicFourierCoeff`, `Papers.«arxiv-2309.14890».periodicMean`,
  `Papers.«arxiv-2309.14890».dirichletMidpoint`,
  `Papers.«arxiv-2309.14890».symmFourierPartialSum`,
  `Papers.«arxiv-2309.14890».HasSymmFourierSum`, `Papers.«arxiv-2309.14890».HasOneSidedSum`:
  $2\pi$-periodic Fourier coefficients, spatial mean, Dirichlet midpoint value, symmetric Fourier
  partial sums, and conditional convergence predicates.
* `Papers.«arxiv-2309.14890».stepDatum`, `Papers.«arxiv-2309.14890».unitStepDatum`,
  `Papers.«arxiv-2309.14890».boxFun`: $2\pi$-periodic Riemann step datum $\sigma$, unit step datum
  $\tilde{\sigma}$, and subinterval indicator box functions $\sigma^{j,q}$, together with their
  periodicity, bounded-variation, and Fourier-coefficient formulas.
* `Papers.«arxiv-2309.14890».IsIntegralPolynomial`: real polynomials with integer coefficients and
  their modular evaluation periodicity modulo $2q$.
* `Papers.«arxiv-2309.14890».beamFIntegral`, `Papers.«arxiv-2309.14890».beamHIntegral`,
  `Papers.«arxiv-2309.14890».beamH`, `Papers.«arxiv-2309.14890».beamHLiteral`,
  `Papers.«arxiv-2309.14890».beamSlopeC`: iterated primitives $F$ and $H$, piecewise quadratic
  representation, literal printed coefficient variant, and linear slope series $C(t^*)$ for the
  linear beam equation.
* `Papers.«arxiv-2309.14890».iteratedAntideriv`,
  `Papers.«arxiv-2309.14890».realIteratedAntideriv`,
  `Papers.«arxiv-2309.14890».periodicBlockAntideriv`, `Papers.«arxiv-2309.14890».polyQ`,
  `Papers.«arxiv-2309.14890».periodicConv`: iterated antiderivative operators $\partial_x^{-M}$,
  recursively defined polynomials $Q_N$ with $\widehat{Q_N}(k) = k^{-N}$, and $2\pi$-periodic
  convolution.

## Source correspondence

* Equations `\label{f-fs1}`–`\label{f-fs2}` and Section 3.2 mean notation `\langle g \rangle`
  (`fkoqy.tex:666-671, 875`): `periodicFourierCoeff`, `periodicMean`.
* Equation `(2.2)` (`\label{iv-s}`, `fkoqy.tex:244-250`) and unit step (`fkoqy.tex:320-335, 638`):
  `stepDatum`, `unitStepDatum`, `periodicFourierCoeff_stepDatum`,
  `periodicFourierCoeff_unitStepDatum`.
* Equation `(2.4)` (`\label{box}`, `fkoqy.tex:268-272`): `boxFun`.
* Definition 2.3 (`\label{in-po}`, `fkoqy.tex:293-295`): `IsIntegralPolynomial`.
* Equations `(2.13)` and `(2.15)` (`\label{Hx}`, `\label{C}`, `fkoqy.tex:405-429`):
  `beamFIntegral`, `beamHIntegral`, `beamH`, `beamHLiteral`, `beamSlopeC`.
* Equation `(3.7)` (`\label{minus1}`, `fkoqy.tex:697-700`): `periodicBlockAntideriv`, alongside
  basepoint-$0$ primitives `iteratedAntideriv` and `realIteratedAntideriv`.
* Definition 3.4 (`\label{QN-Pol-Def}`, Equation `(3.20)` `\label{QN-Poly}`, `fkoqy.tex:883-890`):
  `polyQ`.
* Definition 3.6 (`\label{Periodic Conv Def}`, Equation `(3.22)` `\label{Periodic Conv}`,
  `fkoqy.tex:923-930`): `periodicConv`.

## Source notes

In Equation `(2.13)` (`\label{Hx}`, `fkoqy.tex:405-419`), the linear coefficient $h_1$ on the
$j$-th subinterval $[\pi j / q, \pi (j + 1) / q]$ ($j \ge 1$) is printed as
$(\pi / q) \sum_{m=0}^{j-1} (b_m - m b_m)$ rather than the true primitive coefficient
$(\pi / q) ((\sum_{m=0}^{j-1} b_m) - j b_j)$. Both `beamH` (with the repaired coefficient) and
`beamHLiteral` (with the literal printed coefficient) are defined here so downstream modules prove
both the exact identity `beamH = beamHIntegral` and a concrete counterexample to the literal
formula. All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

/-! ### 1. $2\pi$-Periodic Fourier & Series Convergence Infrastructure -/

/-- Local `Fact (0 < 2 * π)` instance for `AddCircle (2 * π)` Fourier analysis. -/
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- The $k$-th character on `AddCircle (2 * π)` evaluated at a real angle `x` equals
$\exp(i k x)$. -/
theorem fourier_two_pi_apply (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- The $(-k)$-th character on `AddCircle (2 * π)` evaluated at a real angle `x` equals
$\exp(-i k x)$. -/
theorem fourier_neg_two_pi_apply (k : ℤ) (x : ℝ) :
    fourier (-k) (x : AddCircle (2 * Real.pi)) =
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [fourier_two_pi_apply]
  push_cast
  ring_nf

/-- The $k$-th $2\pi$-periodic complex Fourier coefficient
$\widehat{f}(k) = \frac{1}{2\pi} \int_0^{2\pi} f(x) e^{-i k x}\,dx$. -/
def periodicFourierCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos f k

theorem periodicFourierCoeff_def :
    periodicFourierCoeff = fun (f : ℝ → ℂ) (k : ℤ) ↦ fourierCoeffOn Real.two_pi_pos f k := by
  rfl

theorem periodicFourierCoeff_eq_fourierCoeffOn (f : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff f k = fourierCoeffOn Real.two_pi_pos f k := by
  rfl

/-- Integral representation of `periodicFourierCoeff` over $[0, 2\pi]$. -/
theorem periodicFourierCoeff_eq_integral (f : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff f k =
      (1 / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [periodicFourierCoeff_eq_fourierCoeffOn, fourierCoeffOn_eq_integral]
  simp only [sub_zero, smul_eq_mul, one_div, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply, mul_comm]
  congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]
  ring

theorem periodicFourierCoeff_congr_ae {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] g) (k : ℤ) :
    periodicFourierCoeff f k = periodicFourierCoeff g k := by
  simpa only [periodicFourierCoeff_eq_fourierCoeffOn] using
    congr_fun (fourierCoeffOn_congr_ae Real.two_pi_pos h) k

theorem periodicFourierCoeff_add {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun x ↦ f x + g x) k =
      periodicFourierCoeff f k + periodicFourierCoeff g k := by
  rw [periodicFourierCoeff_eq_integral, periodicFourierCoeff_eq_integral,
    periodicFourierCoeff_eq_integral]
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
    fun_prop
  have hf' : IntervalIntegrable
      (fun x ↦ f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
      volume 0 (2 * Real.pi) := hf.mul_continuousOn hcont.continuousOn
  have hg' : IntervalIntegrable
      (fun x ↦ g x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
      volume 0 (2 * Real.pi) := hg.mul_continuousOn hcont.continuousOn
  have hfg : (fun x ↦ (f x + g x) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x ↦ f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) +
        g x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
    ext x
    ring
  rw [hfg, intervalIntegral.integral_add hf' hg', mul_add]

theorem periodicFourierCoeff_sub {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun x ↦ f x - g x) k =
      periodicFourierCoeff f k - periodicFourierCoeff g k := by
  rw [periodicFourierCoeff_eq_integral, periodicFourierCoeff_eq_integral,
    periodicFourierCoeff_eq_integral]
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
    fun_prop
  have hf' : IntervalIntegrable
      (fun x ↦ f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
      volume 0 (2 * Real.pi) := hf.mul_continuousOn hcont.continuousOn
  have hg' : IntervalIntegrable
      (fun x ↦ g x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)))
      volume 0 (2 * Real.pi) := hg.mul_continuousOn hcont.continuousOn
  have hfg : (fun x ↦ (f x - g x) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x ↦ f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) -
        g x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
    ext x
    ring
  rw [hfg, intervalIntegral.integral_sub hf' hg', mul_sub]

theorem periodicFourierCoeff_const_mul (c : ℂ) (f : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff (fun x ↦ c * f x) k = c * periodicFourierCoeff f k := by
  rw [periodicFourierCoeff_eq_integral, periodicFourierCoeff_eq_integral]
  have hcf : (fun x : ℝ ↦ c * f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ c * (f x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by
    ext x
    ring
  rw [hcf, intervalIntegral.integral_const_mul]
  ring

/-- Spatial translation of a $2\pi$-periodic function multiplies its $k$-th Fourier coefficient by
$e^{-i k s}$. -/
theorem periodicFourierCoeff_sub_const {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (s : ℝ) (k : ℤ) :
    periodicFourierCoeff (fun x ↦ f (x - s)) k =
      Complex.exp (-Complex.I * (k : ℂ) * (s : ℂ)) * periodicFourierCoeff f k := by
  rw [periodicFourierCoeff_eq_integral, periodicFourierCoeff_eq_integral]
  let g : ℝ → ℂ := fun u ↦ f u * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro u
    simp only [g, hper u]
    have hexp :
        -Complex.I * (k : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * (k : ℂ) * (u : ℂ) +
            ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift :
      (fun x : ℝ ↦ f (x - s) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (s : ℂ)) * g (x - s) := by
    ext x
    simp only [g]
    have hexp :
        -Complex.I * (k : ℂ) * (x : ℂ) =
          -Complex.I * (k : ℂ) * (s : ℂ) +
            (-Complex.I * (k : ℂ) * ((x - s : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add]
    ring
  rw [hshift, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right g s]
  have hper_int :
      ∫ u in (0 - s)..(2 * Real.pi - s), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    have h := hg_per.intervalIntegral_add_eq (-s) 0
    simpa [sub_eq_add_neg, add_comm] using h
  rw [hper_int]
  ring

/-- The $2\pi$-periodic spatial mean
$\langle g \rangle = \frac{1}{2\pi} \int_0^{2\pi} g(y)\,dy$. -/
def periodicMean (g : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), g y

theorem periodicMean_def :
    periodicMean =
      fun (g : ℝ → ℂ) ↦ (1 / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), g y := by
  rfl

theorem periodicMean_apply (g : ℝ → ℂ) :
    periodicMean g = (1 / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), g y := by
  rfl

@[simp]
theorem periodicMean_const (c : ℂ) : periodicMean (fun _ ↦ c) = c := by
  rw [periodicMean_apply, intervalIntegral.integral_const]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  simp only [sub_zero, Complex.real_smul, one_div]
  push_cast
  field_simp [hpi]

/-- The $0$-th Fourier coefficient of $g$ coincides with its spatial mean $\langle g \rangle$. -/
theorem periodicFourierCoeff_zero_eq_periodicMean (g : ℝ → ℂ) :
    periodicFourierCoeff g 0 = periodicMean g := by
  rw [periodicFourierCoeff_eq_integral, periodicMean_apply]
  simp

/-- Subtracting the spatial mean produces a function of zero spatial mean on $[0, 2\pi]$. -/
theorem periodicMean_sub_periodicMean {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    periodicMean (fun y ↦ g y - periodicMean g) = 0 := by
  rw [periodicMean_apply, intervalIntegral.integral_sub hg intervalIntegrable_const, mul_sub,
    ← periodicMean_apply, ← periodicMean_apply, periodicMean_const, sub_self]

/-- The Dirichlet midpoint $\frac{1}{2}(f(x^-) + f(x^+))$ at $x \in \mathbb{R}$. -/
def dirichletMidpoint (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Function.leftLim f x + Function.rightLim f x) / 2

theorem dirichletMidpoint_def :
    dirichletMidpoint =
      fun (f : ℝ → ℂ) (x : ℝ) ↦ (Function.leftLim f x + Function.rightLim f x) / 2 := by
  rfl

theorem dirichletMidpoint_apply (f : ℝ → ℂ) (x : ℝ) :
    dirichletMidpoint f x = (Function.leftLim f x + Function.rightLim f x) / 2 := by
  rfl

/-- At a continuity point, the Dirichlet midpoint coincides with the pointwise value. -/
theorem dirichletMidpoint_of_continuousAt {f : ℝ → ℂ} {x : ℝ} (h : ContinuousAt f x) :
    dirichletMidpoint f x = f x := by
  rw [dirichletMidpoint_apply, h.continuousWithinAt.leftLim_eq, h.continuousWithinAt.rightLim_eq]
  ring

private lemma map_sub_const_nhdsLT (a s : ℝ) :
    map (fun t : ℝ ↦ t - s) (𝓝[<] a) = 𝓝[<] (a - s) := by
  let e : ℝ ≃o ℝ := OrderIso.subRight s
  have hpre : e ⁻¹' Set.Iio (a - s) = Set.Iio a := by
    ext t
    exact sub_lt_sub_iff_right s
  calc
    map (fun t : ℝ ↦ t - s) (𝓝[<] a) = map e (𝓝[e ⁻¹' Set.Iio (a - s)] a) := by rw [hpre]; rfl
    _ = 𝓝[<] (a - s) :=
      e.toHomeomorph.isOpenEmbedding.map_nhdsWithin_preimage_eq (Set.Iio (a - s)) a

private lemma map_sub_const_nhdsGT (a s : ℝ) :
    map (fun t : ℝ ↦ t - s) (𝓝[>] a) = 𝓝[>] (a - s) := by
  let e : ℝ ≃o ℝ := OrderIso.subRight s
  have hpre : e ⁻¹' Set.Ioi (a - s) = Set.Ioi a := by
    ext t
    exact sub_lt_sub_iff_right s
  calc
    map (fun t : ℝ ↦ t - s) (𝓝[>] a) = map e (𝓝[e ⁻¹' Set.Ioi (a - s)] a) := by rw [hpre]; rfl
    _ = 𝓝[>] (a - s) :=
      e.toHomeomorph.isOpenEmbedding.map_nhdsWithin_preimage_eq (Set.Ioi (a - s)) a

/-- Spatial translation commutes with `dirichletMidpoint`. -/
theorem dirichletMidpoint_sub_const (f : ℝ → ℂ) (s x : ℝ) :
    dirichletMidpoint (fun y ↦ f (y - s)) x = dirichletMidpoint f (x - s) := by
  have hL : Function.leftLim (fun y ↦ f (y - s)) x = Function.leftLim f (x - s) := by
    have hmap := map_sub_const_nhdsLT x s
    have htend (z : ℂ) :
        Tendsto (fun y ↦ f (y - s)) (𝓝[<] x) (𝓝 z) ↔ Tendsto f (𝓝[<] (x - s)) (𝓝 z) := by
      rw [← hmap, tendsto_map'_iff]
      rfl
    have hne : (𝓝[<] x).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hne' : (𝓝[<] (x - s)).NeBot := nhdsWithin_Iio_neBot le_rfl
    by_cases hex : ∃ z, Tendsto f (𝓝[<] (x - s)) (𝓝 z)
    · obtain ⟨z, hz⟩ := hex
      rw [leftLim_eq_of_tendsto hz, leftLim_eq_of_tendsto ((htend z).mpr hz)]
    · rw [leftLim_eq_of_not_tendsto _ hex, leftLim_eq_of_not_tendsto]
      exact fun ⟨z, hz⟩ ↦ hex ⟨z, (htend z).mp hz⟩
  have hR : Function.rightLim (fun y ↦ f (y - s)) x = Function.rightLim f (x - s) := by
    have hmap := map_sub_const_nhdsGT x s
    have htend (z : ℂ) :
        Tendsto (fun y ↦ f (y - s)) (𝓝[>] x) (𝓝 z) ↔ Tendsto f (𝓝[>] (x - s)) (𝓝 z) := by
      rw [← hmap, tendsto_map'_iff]
      rfl
    have hne : (𝓝[>] x).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hne' : (𝓝[>] (x - s)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    by_cases hex : ∃ z, Tendsto f (𝓝[>] (x - s)) (𝓝 z)
    · obtain ⟨z, hz⟩ := hex
      rw [rightLim_eq_of_tendsto hz, rightLim_eq_of_tendsto ((htend z).mpr hz)]
    · rw [rightLim_eq_of_not_tendsto _ hex, rightLim_eq_of_not_tendsto]
      exact fun ⟨z, hz⟩ ↦ hex ⟨z, (htend z).mp hz⟩
  rw [dirichletMidpoint_apply, dirichletMidpoint_apply, hL, hR]

/-- Symmetric partial sum $\sum_{k = -M}^M c_k e^{i k x}$ of a complex Fourier series. -/
def symmFourierPartialSum (c : ℤ → ℂ) (M : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem symmFourierPartialSum_def :
    symmFourierPartialSum = fun (c : ℤ → ℂ) (M : ℕ) (x : ℝ) ↦
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

@[simp]
theorem symmFourierPartialSum_apply (c : ℤ → ℂ) (M : ℕ) (x : ℝ) :
    symmFourierPartialSum c M x =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

/-- Compatibility between `symmFourierPartialSum` of `periodicFourierCoeff f` and the
`AddCircle (2 * π)` symmetric partial sum. -/
theorem symmFourierPartialSum_periodicFourierCoeff_eq (f : ℝ → ℂ) (M : ℕ) (x : ℝ) :
    symmFourierPartialSum (periodicFourierCoeff f) M x =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        fourier k (x : AddCircle (2 * Real.pi)) • fourierCoeffOn Real.two_pi_pos f k := by
  rw [symmFourierPartialSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourier_two_pi_apply, periodicFourierCoeff_eq_fourierCoeffOn, smul_eq_mul, mul_comm]

/-- Pointwise convergence of the symmetric Fourier partial sums $\sum_{k=-M}^M c_k e^{i k x}$ to
$S$ as $M \to \infty$. -/
def HasSymmFourierSum (c : ℤ → ℂ) (x : ℝ) (S : ℂ) : Prop :=
  Tendsto (fun M : ℕ ↦ symmFourierPartialSum c M x) atTop (𝓝 S)

theorem hasSymmFourierSum_def :
    HasSymmFourierSum = fun (c : ℤ → ℂ) (x : ℝ) (S : ℂ) ↦
      Tendsto (fun M : ℕ ↦ symmFourierPartialSum c M x) atTop (𝓝 S) := by
  rfl

@[simp]
theorem hasSymmFourierSum_iff (c : ℤ → ℂ) (x : ℝ) (S : ℂ) :
    HasSymmFourierSum c x S ↔
      Tendsto (fun M : ℕ ↦ symmFourierPartialSum c M x) atTop (𝓝 S) := by
  rfl

theorem HasSymmFourierSum.unique {c : ℤ → ℂ} {x : ℝ} {S₁ S₂ : ℂ}
    (h₁ : HasSymmFourierSum c x S₁) (h₂ : HasSymmFourierSum c x S₂) : S₁ = S₂ :=
  tendsto_nhds_unique (hasSymmFourierSum_iff _ _ _ |>.mp h₁)
    (hasSymmFourierSum_iff _ _ _ |>.mp h₂)

theorem HasSymmFourierSum.add {c₁ c₂ : ℤ → ℂ} {x : ℝ} {S₁ S₂ : ℂ}
    (h₁ : HasSymmFourierSum c₁ x S₁) (h₂ : HasSymmFourierSum c₂ x S₂) :
    HasSymmFourierSum (fun k ↦ c₁ k + c₂ k) x (S₁ + S₂) := by
  rw [hasSymmFourierSum_iff] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr fun M ↦ ?_
  simp only [symmFourierPartialSum_apply, ← Finset.sum_add_distrib, add_mul]

theorem HasSymmFourierSum.sub {c₁ c₂ : ℤ → ℂ} {x : ℝ} {S₁ S₂ : ℂ}
    (h₁ : HasSymmFourierSum c₁ x S₁) (h₂ : HasSymmFourierSum c₂ x S₂) :
    HasSymmFourierSum (fun k ↦ c₁ k - c₂ k) x (S₁ - S₂) := by
  rw [hasSymmFourierSum_iff] at h₁ h₂ ⊢
  refine (h₁.sub h₂).congr fun M ↦ ?_
  simp only [symmFourierPartialSum_apply, ← Finset.sum_sub_distrib, sub_mul]

theorem HasSymmFourierSum.const_mul (w : ℂ) {c : ℤ → ℂ} {x : ℝ} {S : ℂ}
    (h : HasSymmFourierSum c x S) :
    HasSymmFourierSum (fun k ↦ w * c k) x (w * S) := by
  rw [hasSymmFourierSum_iff] at h ⊢
  refine (h.const_mul w).congr fun M ↦ ?_
  simp only [symmFourierPartialSum_apply, Finset.mul_sum, mul_assoc]

/-- Unconditional summability of $\sum_{k \in \mathbb{Z}} c_k e^{i k x}$ implies symmetric
Fourier partial-sum convergence. -/
theorem HasSum.hasSymmFourierSum {c : ℤ → ℂ} {x : ℝ} {S : ℂ}
    (h : HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) S) :
    HasSymmFourierSum c x S := by
  rw [hasSymmFourierSum_iff]
  have hIcc : Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop := by
    rw [tendsto_atTop]
    intro s
    refine eventually_atTop.mpr ⟨s.sup Int.natAbs, fun M hM k hk ↦ ?_⟩
    have hk_le : k.natAbs ≤ M := le_trans (Finset.le_sup (f := Int.natAbs) hk) hM
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact h.comp hIcc

/-- Convergence of one-sided series $\sum_{n=0}^\infty a_n = \lim_{M \to \infty}
\sum_{n < M} a_n$. -/
def HasOneSidedSum (a : ℕ → ℝ) (S : ℝ) : Prop :=
  Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, a n) atTop (𝓝 S)

theorem hasOneSidedSum_def :
    HasOneSidedSum = fun (a : ℕ → ℝ) (S : ℝ) ↦
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, a n) atTop (𝓝 S) := by
  rfl

@[simp]
theorem hasOneSidedSum_iff (a : ℕ → ℝ) (S : ℝ) :
    HasOneSidedSum a S ↔ Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, a n) atTop (𝓝 S) := by
  rfl

theorem HasOneSidedSum.unique {a : ℕ → ℝ} {S₁ S₂ : ℝ}
    (h₁ : HasOneSidedSum a S₁) (h₂ : HasOneSidedSum a S₂) : S₁ = S₂ :=
  tendsto_nhds_unique (hasOneSidedSum_iff _ _ |>.mp h₁) (hasOneSidedSum_iff _ _ |>.mp h₂)

theorem HasOneSidedSum.add {a₁ a₂ : ℕ → ℝ} {S₁ S₂ : ℝ}
    (h₁ : HasOneSidedSum a₁ S₁) (h₂ : HasOneSidedSum a₂ S₂) :
    HasOneSidedSum (fun n ↦ a₁ n + a₂ n) (S₁ + S₂) := by
  rw [hasOneSidedSum_iff] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr fun M ↦ ?_
  rw [Finset.sum_add_distrib]

theorem HasOneSidedSum.sub {a₁ a₂ : ℕ → ℝ} {S₁ S₂ : ℝ}
    (h₁ : HasOneSidedSum a₁ S₁) (h₂ : HasOneSidedSum a₂ S₂) :
    HasOneSidedSum (fun n ↦ a₁ n - a₂ n) (S₁ - S₂) := by
  rw [hasOneSidedSum_iff] at h₁ h₂ ⊢
  refine (h₁.sub h₂).congr fun M ↦ ?_
  rw [Finset.sum_sub_distrib]

theorem HasOneSidedSum.const_mul (c : ℝ) {a : ℕ → ℝ} {S : ℝ}
    (h : HasOneSidedSum a S) :
    HasOneSidedSum (fun n ↦ c * a n) (c * S) := by
  rw [hasOneSidedSum_iff] at h ⊢
  refine (h.const_mul c).congr fun M ↦ ?_
  rw [Finset.mul_sum]

/-- Unconditional summability on $\mathbb{N}$ implies `HasOneSidedSum`. -/
theorem HasSum.hasOneSidedSum {a : ℕ → ℝ} {S : ℝ} (h : HasSum a S) :
    HasOneSidedSum a S := by
  rw [hasOneSidedSum_iff]
  exact h.tendsto_sum_nat

/-! ### 2. Step Datum $\sigma$, Unit Step $\tilde{\sigma}$, and Box Function $\sigma^{j,q}$ -/

/-- The $2\pi$-periodic Riemann step datum $\sigma(x)$, equal to $-1$ on $[0, \pi)$ and $1$ on
$[\pi, 2\pi)$. -/
def stepDatum (x : ℝ) : ℝ :=
  if x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) < Real.pi then -1 else 1

theorem stepDatum_def :
    stepDatum = fun (x : ℝ) ↦
      if x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) < Real.pi then -1 else 1 := by
  rfl

theorem stepDatum_apply (x : ℝ) :
    stepDatum x = if x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) < Real.pi then -1 else 1 := by
  rfl

/-- The $2\pi$-periodic unit step datum $\tilde{\sigma}(x)$, equal to $0$ on $[0, \pi)$ and $1$
on $[\pi, 2\pi)$. -/
def unitStepDatum (x : ℝ) : ℝ :=
  if x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) < Real.pi then 0 else 1

theorem unitStepDatum_def :
    unitStepDatum = fun (x : ℝ) ↦
      if x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) < Real.pi then 0 else 1 := by
  rfl

theorem unitStepDatum_apply (x : ℝ) :
    unitStepDatum x =
      if x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) < Real.pi then 0 else 1 := by
  rfl

/-- Affine relation $\sigma(x) = 2 \tilde{\sigma}(x) - 1$ between the step data. -/
theorem stepDatum_eq_two_mul_unitStepDatum_sub_one (x : ℝ) :
    stepDatum x = 2 * unitStepDatum x - 1 := by
  rw [stepDatum_apply, unitStepDatum_apply]
  split_ifs <;> norm_num

private lemma floor_add_two_pi_div (x : ℝ) :
    (x + 2 * Real.pi) - 2 * Real.pi * (⌊(x + 2 * Real.pi) / (2 * Real.pi)⌋ : ℝ) =
      x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hdiv : (x + 2 * Real.pi) / (2 * Real.pi) = x / (2 * Real.pi) + 1 := by
    field_simp [hpi]
  rw [hdiv, Int.floor_add_one]
  push_cast
  ring

/-- The unit step datum $\tilde{\sigma}$ is $2\pi$-periodic. -/
theorem periodic_unitStepDatum : Function.Periodic unitStepDatum (2 * Real.pi) := by
  intro x
  simp only [unitStepDatum_apply, floor_add_two_pi_div]

/-- The Riemann step datum $\sigma$ is $2\pi$-periodic. -/
theorem periodic_stepDatum : Function.Periodic stepDatum (2 * Real.pi) := by
  intro x
  simp only [stepDatum_apply, floor_add_two_pi_div]

private lemma floor_div_two_pi_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * Real.pi)) :
    ⌊x / (2 * Real.pi)⌋ = 0 := by
  apply Int.floor_eq_iff.mpr
  constructor
  · simpa using div_nonneg hx.1 Real.two_pi_pos.le
  · simpa using (div_lt_one Real.two_pi_pos).mpr hx.2

/-- On $[0, \pi)$, `unitStepDatum` evaluates to $0$. -/
theorem unitStepDatum_of_mem_Ico_zero_pi {x : ℝ} (hx : x ∈ Set.Ico 0 Real.pi) :
    unitStepDatum x = 0 := by
  have hx2 : x ∈ Set.Ico 0 (2 * Real.pi) := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  rw [unitStepDatum_apply, floor_div_two_pi_of_mem_Ico hx2]
  simp [hx.2]

/-- On $[\pi, 2\pi)$, `unitStepDatum` evaluates to $1$. -/
theorem unitStepDatum_of_mem_Ico_pi_two_pi {x : ℝ} (hx : x ∈ Set.Ico Real.pi (2 * Real.pi)) :
    unitStepDatum x = 1 := by
  have hx2 : x ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  rw [unitStepDatum_apply, floor_div_two_pi_of_mem_Ico hx2]
  simp [not_lt.mpr hx.1]

/-- On $[0, \pi)$, `stepDatum` evaluates to $-1$. -/
theorem stepDatum_of_mem_Ico_zero_pi {x : ℝ} (hx : x ∈ Set.Ico 0 Real.pi) :
    stepDatum x = -1 := by
  rw [stepDatum_eq_two_mul_unitStepDatum_sub_one, unitStepDatum_of_mem_Ico_zero_pi hx]
  norm_num

/-- On $[\pi, 2\pi)$, `stepDatum` evaluates to $1$. -/
theorem stepDatum_of_mem_Ico_pi_two_pi {x : ℝ} (hx : x ∈ Set.Ico Real.pi (2 * Real.pi)) :
    stepDatum x = 1 := by
  rw [stepDatum_eq_two_mul_unitStepDatum_sub_one, unitStepDatum_of_mem_Ico_pi_two_pi hx]
  norm_num

private lemma monotone_ge_indicator (a : ℝ) :
    Monotone (fun x : ℝ ↦ if a ≤ x then (1 : ℝ) else 0) := by
  intro x y hxy
  dsimp only
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (le_trans h₁ hxy) h₂
  · norm_num
  · exact le_rfl

/-- The unit step datum has bounded variation on $[0, 2\pi]$. -/
theorem boundedVariationOn_unitStepDatum :
    BoundedVariationOn unitStepDatum (Set.Icc 0 (2 * Real.pi)) := by
  let f₁ : ℝ → ℝ := fun x ↦ if Real.pi ≤ x then 1 else 0
  let f₂ : ℝ → ℝ := fun x ↦ if 2 * Real.pi ≤ x then 1 else 0
  have hb₁ : BoundedVariationOn f₁ (Set.Icc 0 (2 * Real.pi)) :=
    ((monotone_ge_indicator Real.pi).monotoneOn _).boundedVariationOn (C := 1) fun x _ ↦ by
      dsimp only [f₁]
      split_ifs <;> norm_num
  have hb₂ : BoundedVariationOn f₂ (Set.Icc 0 (2 * Real.pi)) :=
    ((monotone_ge_indicator (2 * Real.pi)).monotoneOn _).boundedVariationOn (C := 1) fun x _ ↦ by
      dsimp only [f₂]
      split_ifs <;> norm_num
  have hsub : BoundedVariationOn (f₁ - f₂) (Set.Icc 0 (2 * Real.pi)) :=
    hb₁.sub hb₂
  refine hsub.congr fun x hx ↦ ?_
  rcases lt_or_ge x (2 * Real.pi) with hx_lt | hx_ge
  · rcases lt_or_ge x Real.pi with hpi_lt | hpi_ge
    · rw [unitStepDatum_of_mem_Ico_zero_pi ⟨hx.1, hpi_lt⟩]
      simp [f₁, f₂, not_le.mpr hpi_lt, not_le.mpr hx_lt]
    · rw [unitStepDatum_of_mem_Ico_pi_two_pi ⟨hpi_ge, hx_lt⟩]
      simp [f₁, f₂, hpi_ge, not_le.mpr hx_lt]
  · have hx_eq : x = 2 * Real.pi := le_antisymm hx.2 hx_ge
    subst hx_eq
    have h0 : unitStepDatum (2 * Real.pi) = 0 := by
      have := periodic_unitStepDatum 0
      simpa [unitStepDatum_of_mem_Ico_zero_pi ⟨le_rfl, Real.pi_pos⟩] using this
    rw [h0]
    have hpi_le : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    simp [f₁, f₂, hpi_le]

/-- The Riemann step datum has bounded variation on $[0, 2\pi]$. -/
theorem boundedVariationOn_stepDatum :
    BoundedVariationOn stepDatum (Set.Icc 0 (2 * Real.pi)) := by
  have hconst2 : BoundedVariationOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Icc 0 (2 * Real.pi)) := by
    rw [BoundedVariationOn,
      eVariationOn.constant_on (Set.subsingleton_singleton.anti fun y hy ↦ by
        rcases hy with ⟨_, _, rfl⟩
        exact Set.mem_singleton (2 : ℝ))]
    exact ENNReal.zero_ne_top
  have hconst1 : BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 (2 * Real.pi)) := by
    rw [BoundedVariationOn,
      eVariationOn.constant_on (Set.subsingleton_singleton.anti fun y hy ↦ by
        rcases hy with ⟨_, _, rfl⟩
        exact Set.mem_singleton (1 : ℝ))]
    exact ENNReal.zero_ne_top
  have hmul : BoundedVariationOn ((fun _ : ℝ ↦ (2 : ℝ)) * unitStepDatum)
      (Set.Icc 0 (2 * Real.pi)) :=
    hconst2.mul boundedVariationOn_unitStepDatum
  have hsub : BoundedVariationOn (((fun _ : ℝ ↦ (2 : ℝ)) * unitStepDatum) - (fun _ : ℝ ↦ (1 : ℝ)))
      (Set.Icc 0 (2 * Real.pi)) :=
    hmul.sub hconst1
  refine hsub.congr fun x _ ↦ ?_
  exact (stepDatum_eq_two_mul_unitStepDatum_sub_one x).symm

/-- Complex-valued coercion of `stepDatum` has bounded variation on $[0, 2\pi]$. -/
theorem boundedVariationOn_complex_stepDatum :
    BoundedVariationOn (fun x ↦ (stepDatum x : ℂ)) (Set.Icc 0 (2 * Real.pi)) :=
  (Complex.isometry_ofReal.lipschitzWith).comp_boundedVariationOn boundedVariationOn_stepDatum

/-- Complex-valued coercion of `unitStepDatum` has bounded variation on $[0, 2\pi]$. -/
theorem boundedVariationOn_complex_unitStepDatum :
    BoundedVariationOn (fun x ↦ (unitStepDatum x : ℂ)) (Set.Icc 0 (2 * Real.pi)) :=
  (Complex.isometry_ofReal.lipschitzWith).comp_boundedVariationOn boundedVariationOn_unitStepDatum

private lemma ae_imp_uIoc_of_eqOn_Ioo {α : Type*} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → α}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → f x = g x := by
  rw [Set.uIoc_of_le hab]
  have hsub : {x : ℝ | ¬(x ∈ Set.Ioc a b → f x = g x)} ⊆ {b} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_imp] at hx
    rcases lt_or_eq_of_le hx.1.2 with hlt | h_eq
    · exact absurd (h x ⟨hx.1.1, hlt⟩) hx.2
    · exact Set.mem_singleton_iff.mpr h_eq
  exact mem_ae_iff.mpr (measure_mono_null hsub (measure_singleton b))

/-- Integral of `stepDatum` over $[0, 2\pi]$ vanishes. -/
theorem integral_stepDatum_eq_zero :
    ∫ x in (0 : ℝ)..(2 * Real.pi), stepDatum x = 0 := by
  have hi₁ : IntervalIntegrable stepDatum volume 0 Real.pi :=
    boundedVariationOn_stepDatum.intervalIntegrable (by
      rw [Set.uIcc_of_le Real.pi_pos.le]
      exact fun x hx ↦ ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩)
  have hi₂ : IntervalIntegrable stepDatum volume Real.pi (2 * Real.pi) :=
    boundedVariationOn_stepDatum.intervalIntegrable (by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact fun x hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_congr_ae
      (ae_imp_uIoc_of_eqOn_Ioo Real.pi_pos.le fun x hx ↦
        stepDatum_of_mem_Ico_zero_pi ⟨hx.1.le, hx.2⟩),
    intervalIntegral.integral_congr_ae
      (ae_imp_uIoc_of_eqOn_Ioo (by linarith [Real.pi_pos]) fun x hx ↦
        stepDatum_of_mem_Ico_pi_two_pi ⟨hx.1.le, hx.2⟩)]
  simp
  ring

/-- Spatial mean of `stepDatum` over $[0, 2\pi]$ vanishes. -/
theorem periodicMean_stepDatum :
    periodicMean (fun x ↦ (stepDatum x : ℂ)) = 0 := by
  rw [periodicMean_apply, intervalIntegral.integral_ofReal, integral_stepDatum_eq_zero]
  simp

/-- Fourier coefficients of the $2\pi$-periodic unit step datum $\tilde{\sigma}$. -/
theorem periodicFourierCoeff_unitStepDatum (k : ℤ) :
    periodicFourierCoeff (fun x ↦ (unitStepDatum x : ℂ)) k =
      if k = 0 then (1 / 2 : ℂ)
      else if Even k then 0
      else Complex.I / (Real.pi * (k : ℂ)) := by
  rw [periodicFourierCoeff_eq_integral]
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  have hE_cont : Continuous E := by
    dsimp [E]
    fun_prop
  have hu_int₁ : IntervalIntegrable (fun x : ℝ ↦ (unitStepDatum x : ℂ)) volume 0 Real.pi :=
    boundedVariationOn_complex_unitStepDatum.intervalIntegrable (by
      rw [Set.uIcc_of_le Real.pi_pos.le]
      exact fun x hx ↦ ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩)
  have hu_int₂ : IntervalIntegrable (fun x : ℝ ↦ (unitStepDatum x : ℂ))
      volume Real.pi (2 * Real.pi) :=
    boundedVariationOn_complex_unitStepDatum.intervalIntegrable (by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact fun x hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  have hi₁ : IntervalIntegrable (fun x : ℝ ↦ (unitStepDatum x : ℂ) * E x) volume 0 Real.pi :=
    hu_int₁.mul_continuousOn hE_cont.continuousOn
  have hi₂ : IntervalIntegrable (fun x : ℝ ↦ (unitStepDatum x : ℂ) * E x)
      volume Real.pi (2 * Real.pi) :=
    hu_int₂.mul_continuousOn hE_cont.continuousOn
  have hae₁ : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 Real.pi → (unitStepDatum x : ℂ) * E x = 0 :=
    ae_imp_uIoc_of_eqOn_Ioo Real.pi_pos.le fun x hx ↦ by
      simp [unitStepDatum_of_mem_Ico_zero_pi ⟨hx.1.le, hx.2⟩]
  have hae₂ : ∀ᵐ x ∂volume, x ∈ Set.uIoc Real.pi (2 * Real.pi) →
      (unitStepDatum x : ℂ) * E x = E x :=
    ae_imp_uIoc_of_eqOn_Ioo (by linarith [Real.pi_pos]) fun x hx ↦ by
      simp [unitStepDatum_of_mem_Ico_pi_two_pi ⟨hx.1.le, hx.2⟩]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_congr_ae hae₁, intervalIntegral.integral_congr_ae hae₂,
    intervalIntegral.integral_zero, zero_add]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, E, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast
    field_simp [hpi]
    ring
  · simp only [hk, ↓reduceIte]
    let c : ℂ := -Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc Real.pi (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c) (E x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ)) * c / c) x := (hd1.cexp).div_const c
      have hmul : Complex.exp (c * (x : ℂ)) * c / c = E x := by
        dsimp [E, c]
        exact mul_div_cancel_right₀ _ hc
      rwa [hmul] at hd2
    have hint_eq : ∫ x in Real.pi..(2 * Real.pi), E x =
        (Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) - Complex.exp (c * (Real.pi : ℂ))) / c := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hE_cont.intervalIntegrable Real.pi (2 * Real.pi))
      simpa [sub_div] using h
    rw [hint_eq]
    have hexp2 : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : c * ((2 * Real.pi : ℝ) : ℂ) =
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp2]
    by_cases heven : Even k
    · simp only [heven, ↓reduceIte]
      rcases heven with ⟨m, rfl⟩
      have hexp1 : Complex.exp (c * (Real.pi : ℂ)) = 1 := by
        have harg : c * (Real.pi : ℂ) = ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          dsimp [c]
          push_cast
          ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, sub_self, zero_div, mul_zero]
    · simp only [heven, ↓reduceIte]
      have hodd : Odd k := Int.not_even_iff_odd.mp heven
      rcases hodd with ⟨m, rfl⟩
      have hexp1 : Complex.exp (c * (Real.pi : ℂ)) = -1 := by
        have harg : c * (Real.pi : ℂ) =
            ((-m - 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
              (Real.pi : ℂ) * Complex.I := by
          dsimp [c]
          push_cast
          ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
          Complex.exp_pi_mul_I]
      rw [hexp1]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hk' : ((2 * m + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      dsimp [c]
      field_simp [hpi, hk', Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring

/-- Fourier coefficients of the $2\pi$-periodic Riemann step datum $\sigma$. -/
theorem periodicFourierCoeff_stepDatum (k : ℤ) :
    periodicFourierCoeff (fun x ↦ (stepDatum x : ℂ)) k =
      if Even k then 0 else 2 * Complex.I / (Real.pi * (k : ℂ)) := by
  have hrel : (fun x : ℝ ↦ (stepDatum x : ℂ)) =
      fun x : ℝ ↦ (2 : ℂ) * (unitStepDatum x : ℂ) - (1 : ℂ) := by
    ext x
    exact_mod_cast stepDatum_eq_two_mul_unitStepDatum_sub_one x
  have hi_u : IntervalIntegrable (fun x : ℝ ↦ (unitStepDatum x : ℂ)) volume 0 (2 * Real.pi) :=
    boundedVariationOn_complex_unitStepDatum.intervalIntegrable (by
      rw [Set.uIcc_of_le Real.two_pi_pos.le])
  rw [hrel, periodicFourierCoeff_sub (hi_u.const_mul 2) intervalIntegrable_const,
    periodicFourierCoeff_const_mul, periodicFourierCoeff_unitStepDatum]
  by_cases hk : k = 0
  · subst hk
    simp [periodicFourierCoeff_zero_eq_periodicMean]
  · have hconst0 : periodicFourierCoeff (fun _ : ℝ ↦ (1 : ℂ)) k = 0 := by
      rw [periodicFourierCoeff_eq_integral]
      let c : ℂ := -Complex.I * (k : ℂ)
      have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
            ((1 : ℂ) * Complex.exp (c * (x : ℂ))) x := by
        intro x _
        have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
          simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
            (Complex.exp (c * (x : ℂ)) * c / c) x := (hd1.cexp).div_const c
        have hmul : Complex.exp (c * (x : ℂ)) * c / c = (1 : ℂ) * Complex.exp (c * (x : ℂ)) := by
          rw [mul_div_cancel_right₀ _ hc, one_mul]
        rwa [hmul] at hd2
      have hcont : Continuous fun x : ℝ ↦ (1 : ℂ) * Complex.exp (c * (x : ℂ)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable 0 (2 * Real.pi))]
      have hexp2 : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have harg : c * ((2 * Real.pi : ℝ) : ℂ) =
            ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          dsimp [c]
          push_cast
          ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
      rw [hexp2, hexp0, sub_self, mul_zero]
    rw [hconst0, sub_zero]
    simp only [hk, ↓reduceIte]
    split_ifs <;> ring

/-- Box indicator function $\sigma^{j,q}(x)$ supported on $[\pi j / q, \pi (j + 1) / q)$ for
$0 \le j < 2q$. -/
def boxFun (j q : ℕ) (x : ℝ) : ℝ :=
  if j < 2 * q ∧ Real.pi * (j : ℝ) / (q : ℝ) ≤ x ∧ x < Real.pi * ((j : ℝ) + 1) / (q : ℝ) then 1
  else 0

theorem boxFun_def :
    boxFun = fun (j q : ℕ) (x : ℝ) ↦
      if j < 2 * q ∧ Real.pi * (j : ℝ) / (q : ℝ) ≤ x ∧ x < Real.pi * ((j : ℝ) + 1) / (q : ℝ)
      then 1 else 0 := by
  rfl

theorem boxFun_apply (j q : ℕ) (x : ℝ) :
    boxFun j q x =
      if j < 2 * q ∧ Real.pi * (j : ℝ) / (q : ℝ) ≤ x ∧ x < Real.pi * ((j : ℝ) + 1) / (q : ℝ)
      then 1 else 0 := by
  rfl

/-- `boxFun j q` evaluates to $1$ on its supporting half-open subinterval when $j < 2q$. -/
theorem boxFun_eq_one {j q : ℕ} (hj : j < 2 * q) {x : ℝ}
    (hx : x ∈ Set.Ico (Real.pi * (j : ℝ) / (q : ℝ)) (Real.pi * ((j : ℝ) + 1) / (q : ℝ))) :
    boxFun j q x = 1 := by
  rw [boxFun_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, hx.1, hx.2⟩ h

/-- Distinct subinterval indices have disjoint supports, so `boxFun j' q x = 0` when
$j' \ne j$. -/
theorem boxFun_eq_zero_of_ne {j j' q : ℕ} (hq : 0 < q) (hne : j' ≠ j) {x : ℝ}
    (hx : x ∈ Set.Ico (Real.pi * (j : ℝ) / (q : ℝ)) (Real.pi * ((j : ℝ) + 1) / (q : ℝ))) :
    boxFun j' q x = 0 := by
  rw [boxFun_apply]
  refine ite_eq_right_iff.mpr ?_
  rintro ⟨_, hle, hlt⟩
  exfalso
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rcases lt_or_gt_of_ne hne with hlt_j | hgt_j
  · have hj1 : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_j
    have hbound : Real.pi * ((j' : ℝ) + 1) / (q : ℝ) ≤ Real.pi * (j : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj1 Real.pi_pos.le) hq'.le
    linarith [hx.1]
  · have hj1 : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt_j
    have hbound : Real.pi * ((j : ℝ) + 1) / (q : ℝ) ≤ Real.pi * (j' : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj1 Real.pi_pos.le) hq'.le
    linarith [hx.2]

/-- A real linear combination $\sum_{m=0}^{2q-1} c_m \sigma^{m,q}(x)$ evaluates to $c_j$ on the
$j$-th subinterval $[\pi j / q, \pi (j + 1) / q)$. -/
theorem sum_mul_boxFun_eq {j q : ℕ} (hj : j < 2 * q) (c : ℕ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (Real.pi * (j : ℝ) / (q : ℝ)) (Real.pi * ((j : ℝ) + 1) / (q : ℝ))) :
    ∑ m ∈ Finset.range (2 * q), c m * boxFun m q x = c j := by
  have hq : 0 < q := by omega
  rw [Finset.sum_eq_single j]
  · rw [boxFun_eq_one hj hx, mul_one]
  · intro m _ hm_ne
    rw [boxFun_eq_zero_of_ne hq hm_ne hx, mul_zero]
  · intro hj_not_mem
    exact absurd (Finset.mem_range.mpr hj) hj_not_mem

/-- Complex linear combination variant of `sum_mul_boxFun_eq`. -/
theorem sum_complex_mul_boxFun_eq {j q : ℕ} (hj : j < 2 * q) (c : ℕ → ℂ) {x : ℝ}
    (hx : x ∈ Set.Ico (Real.pi * (j : ℝ) / (q : ℝ)) (Real.pi * ((j : ℝ) + 1) / (q : ℝ))) :
    ∑ m ∈ Finset.range (2 * q), c m * (boxFun m q x : ℂ) = c j := by
  have hq : 0 < q := by omega
  rw [Finset.sum_eq_single j]
  · rw [boxFun_eq_one hj hx, Complex.ofReal_one, mul_one]
  · intro m _ hm_ne
    rw [boxFun_eq_zero_of_ne hq hm_ne hx, Complex.ofReal_zero, mul_zero]
  · intro hj_not_mem
    exact absurd (Finset.mem_range.mpr hj) hj_not_mem

/-! ### 3. Integral Polynomials -/

/-- A real polynomial $P \in \mathbb{R}[X]$ is an integral polynomial if all of its coefficients
lie in $\mathbb{Z}$, equivalently $P$ is the image of some $Q \in \mathbb{Z}[X]$. -/
def IsIntegralPolynomial (P : Polynomial ℝ) : Prop :=
  ∃ Q : Polynomial ℤ, P = Q.map (Int.castRingHom ℝ)

theorem isIntegralPolynomial_def :
    IsIntegralPolynomial =
      fun (P : Polynomial ℝ) ↦ ∃ Q : Polynomial ℤ, P = Q.map (Int.castRingHom ℝ) := by
  rfl

theorem isIntegralPolynomial_iff_exists (P : Polynomial ℝ) :
    IsIntegralPolynomial P ↔ ∃ Q : Polynomial ℤ, P = Q.map (Int.castRingHom ℝ) := by
  rfl

@[simp]
theorem isIntegralPolynomial_iff_forall_coeff {P : Polynomial ℝ} :
    IsIntegralPolynomial P ↔ ∀ n : ℕ, ∃ c : ℤ, P.coeff n = c := by
  rw [isIntegralPolynomial_iff_exists]
  constructor
  · rintro ⟨Q, rfl⟩ n
    exact ⟨Q.coeff n, by simp⟩
  · intro h
    choose c hc using h
    refine ⟨∑ n ∈ P.support, Polynomial.monomial n (c n), ?_⟩
    ext n
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n]
      · simp [hc n]
      · intro m _ hm_ne
        exact ite_eq_right_iff.mpr fun hmn ↦ absurd hmn hm_ne
      · intro hn_not
        exact absurd hn hn_not
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.notMem_support_iff.mp hn]
      · intro m hm
        exact ite_eq_right_iff.mpr fun hmn ↦ absurd (hmn ▸ hm) hn

/-- Every monomial $X^N$ is an integral polynomial. -/
theorem isIntegralPolynomial_X_pow (N : ℕ) :
    IsIntegralPolynomial ((Polynomial.X : Polynomial ℝ) ^ N) := by
  rw [isIntegralPolynomial_iff_exists]
  exact ⟨(Polynomial.X : Polynomial ℤ) ^ N, by simp⟩

/-- Integer evaluations of an integral polynomial are periodic modulo $2q$: for every $k \in
\mathbb{Z}$ and $q \in \mathbb{N}$, $P(k + 2q) - P(k)$ is an integer multiple of $2q$. -/
theorem IsIntegralPolynomial.exists_eval_add_two_mul_eq {P : Polynomial ℝ}
    (hP : IsIntegralPolynomial P) (k : ℤ) (q : ℕ) :
    ∃ m : ℤ, P.eval (((k + 2 * (q : ℤ) : ℤ) : ℝ)) - P.eval (k : ℝ) =
      2 * (q : ℝ) * (m : ℝ) := by
  rw [isIntegralPolynomial_iff_exists] at hP
  rcases hP with ⟨Q, rfl⟩
  let k' : ℤ := k + 2 * (q : ℤ)
  have hdvd : (k' - k) ∣ (Polynomial.eval k' Q - Polynomial.eval k Q) :=
    Polynomial.sub_dvd_eval_sub k' k Q
  have hsub : k' - k = 2 * (q : ℤ) := by dsimp [k']; ring
  rw [hsub] at hdvd
  rcases hdvd with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have he₁ : (Q.map (Int.castRingHom ℝ)).eval ((k' : ℤ) : ℝ) =
      ((Polynomial.eval k' Q : ℤ) : ℝ) := by
    simp
  have he₂ : (Q.map (Int.castRingHom ℝ)).eval (k : ℝ) =
      ((Polynomial.eval k Q : ℤ) : ℝ) := by
    simp
  rw [he₁, he₂]
  have hm_cast : ((Polynomial.eval k' Q : ℤ) : ℝ) - ((Polynomial.eval k Q : ℤ) : ℝ) =
      ((2 * (q : ℤ) * m : ℤ) : ℝ) := by
    exact_mod_cast hm
  rw [hm_cast]
  push_cast
  ring

/-! ### 4. Linear Beam Piecewise Quadratic Primitives $F$, $H$, and $C(t^*)$ -/

/-- First primitive $F(y) = \int_0^y \sum_{j=0}^{2q-1} b_j \sigma^{j,q}(z)\,dz$ of a piecewise
constant box combination. -/
def beamFIntegral (q : ℕ) (b : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, ∑ j ∈ Finset.range (2 * q), b j * boxFun j q z

theorem beamFIntegral_def :
    beamFIntegral = fun (q : ℕ) (b : ℕ → ℝ) (y : ℝ) ↦
      ∫ z in (0 : ℝ)..y, ∑ j ∈ Finset.range (2 * q), b j * boxFun j q z := by
  rfl

@[simp]
theorem beamFIntegral_apply (q : ℕ) (b : ℕ → ℝ) (y : ℝ) :
    beamFIntegral q b y = ∫ z in (0 : ℝ)..y, ∑ j ∈ Finset.range (2 * q), b j * boxFun j q z := by
  rfl

/-- Second primitive $H(x) = \int_0^x F(y)\,dy$ of a piecewise constant box combination. -/
def beamHIntegral (q : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, beamFIntegral q b y

theorem beamHIntegral_def :
    beamHIntegral = fun (q : ℕ) (b : ℕ → ℝ) (x : ℝ) ↦ ∫ y in (0 : ℝ)..x, beamFIntegral q b y := by
  rfl

@[simp]
theorem beamHIntegral_apply (q : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    beamHIntegral q b x = ∫ y in (0 : ℝ)..x, beamFIntegral q b y := by
  rfl

/-- Subinterval branch index $\min(2q - 1, \lfloor x q / \pi \rfloor_+)$ on $[0, 2\pi]$, clamping
the right endpoint $x = 2\pi$ to the final branch $2q - 1$. -/
def beamBranchIndex (q : ℕ) (x : ℝ) : ℕ :=
  min (2 * q - 1) ⌊x * (q : ℝ) / Real.pi⌋₊

theorem beamBranchIndex_def :
    beamBranchIndex = fun (q : ℕ) (x : ℝ) ↦ min (2 * q - 1) ⌊x * (q : ℝ) / Real.pi⌋₊ := by
  rfl

theorem beamBranchIndex_apply (q : ℕ) (x : ℝ) :
    beamBranchIndex q x = min (2 * q - 1) ⌊x * (q : ℝ) / Real.pi⌋₊ := by
  rfl

/-- On $[\pi j / q, \pi (j + 1) / q)$ with $j < 2q$, `beamBranchIndex q x` selects branch `j`. -/
theorem beamBranchIndex_of_mem_Ico {j q : ℕ} (hj : j < 2 * q) {x : ℝ}
    (hx : x ∈ Set.Ico (Real.pi * (j : ℝ) / (q : ℝ)) (Real.pi * ((j : ℝ) + 1) / (q : ℝ))) :
    beamBranchIndex q x = j := by
  have hq : 0 < q := by omega
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hle : (j : ℝ) ≤ x * (q : ℝ) / Real.pi := by
    have h1 : Real.pi * (j : ℝ) ≤ x * (q : ℝ) := (div_le_iff₀ hq').mp hx.1
    exact (le_div_iff₀ hpi).mpr (by linarith)
  have hlt : x * (q : ℝ) / Real.pi < (j : ℝ) + 1 := by
    have h1 : x * (q : ℝ) < Real.pi * ((j : ℝ) + 1) := (lt_div_iff₀ hq').mp hx.2
    exact (div_lt_iff₀ hpi).mpr (by linarith)
  have hfloor : ⌊x * (q : ℝ) / Real.pi⌋₊ = j :=
    Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hle) |>.mpr ⟨hle, hlt⟩
  rw [beamBranchIndex_apply, hfloor]
  omega

/-- At the right endpoint $x = 2\pi$ ($q > 0$), `beamBranchIndex q (2 * π)` equals $2q - 1$. -/
theorem beamBranchIndex_two_pi {q : ℕ} (hq : 0 < q) :
    beamBranchIndex q (2 * Real.pi) = 2 * q - 1 := by
  rw [beamBranchIndex_apply]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
  have hval : 2 * Real.pi * (q : ℝ) / Real.pi = ((2 * q : ℕ) : ℝ) := by
    push_cast
    field_simp [hpi]
  rw [hval, Nat.floor_natCast]
  omega

/-- Repaired linear coefficient
$h_1(j) = \frac{\pi}{q}\left((\sum_{m=0}^{j-1} b_m) - j b_j\right)$
of the piecewise quadratic primitive $H(x)$ on branch $j \ge 1$. -/
def beamHLinearCoeff (q : ℕ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Real.pi / (q : ℝ)) * ((∑ m ∈ Finset.range j, b m) - (j : ℝ) * b j)

theorem beamHLinearCoeff_def :
    beamHLinearCoeff = fun (q : ℕ) (b : ℕ → ℝ) (j : ℕ) ↦
      (Real.pi / (q : ℝ)) * ((∑ m ∈ Finset.range j, b m) - (j : ℝ) * b j) := by
  rfl

@[simp]
theorem beamHLinearCoeff_apply (q : ℕ) (b : ℕ → ℝ) (j : ℕ) :
    beamHLinearCoeff q b j =
      (Real.pi / (q : ℝ)) * ((∑ m ∈ Finset.range j, b m) - (j : ℝ) * b j) := by
  rfl

/-- Literal printed linear coefficient $\frac{\pi}{q} \sum_{m=0}^{j-1} (b_m - m b_m)$ on branch
$j \ge 1$. -/
def beamHLiteralLinearCoeff (q : ℕ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Real.pi / (q : ℝ)) * ∑ m ∈ Finset.range j, (b m - (m : ℝ) * b m)

theorem beamHLiteralLinearCoeff_def :
    beamHLiteralLinearCoeff = fun (q : ℕ) (b : ℕ → ℝ) (j : ℕ) ↦
      (Real.pi / (q : ℝ)) * ∑ m ∈ Finset.range j, (b m - (m : ℝ) * b m) := by
  rfl

@[simp]
theorem beamHLiteralLinearCoeff_apply (q : ℕ) (b : ℕ → ℝ) (j : ℕ) :
    beamHLiteralLinearCoeff q b j =
      (Real.pi / (q : ℝ)) * ∑ m ∈ Finset.range j, (b m - (m : ℝ) * b m) := by
  rfl

/-- Constant coefficient $h_0(j)$ of the piecewise quadratic primitive $H(x)$ on branch
$j \ge 1$. -/
def beamHConstCoeff (q : ℕ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Real.pi ^ 2 / (q : ℝ) ^ 2) *
    ((∑ m ∈ Finset.Ico 1 j, ((∑ i ∈ Finset.range m, b i) + b m / 2)) +
      ((j : ℝ) ^ 2 / 2) * b j - (j : ℝ) * (∑ m ∈ Finset.range j, b m) + b 0 / 2)

theorem beamHConstCoeff_def :
    beamHConstCoeff = fun (q : ℕ) (b : ℕ → ℝ) (j : ℕ) ↦
      (Real.pi ^ 2 / (q : ℝ) ^ 2) *
        ((∑ m ∈ Finset.Ico 1 j, ((∑ i ∈ Finset.range m, b i) + b m / 2)) +
          ((j : ℝ) ^ 2 / 2) * b j - (j : ℝ) * (∑ m ∈ Finset.range j, b m) + b 0 / 2) := by
  rfl

@[simp]
theorem beamHConstCoeff_apply (q : ℕ) (b : ℕ → ℝ) (j : ℕ) :
    beamHConstCoeff q b j =
      (Real.pi ^ 2 / (q : ℝ) ^ 2) *
        ((∑ m ∈ Finset.Ico 1 j, ((∑ i ∈ Finset.range m, b i) + b m / 2)) +
          ((j : ℝ) ^ 2 / 2) * b j - (j : ℝ) * (∑ m ∈ Finset.range j, b m) + b 0 / 2) := by
  rfl

/-- Piecewise quadratic closed form of $H(x)$ on $[0, 2\pi]$ using the repaired linear coefficient
`beamHLinearCoeff`. -/
def beamH (q : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  let j := beamBranchIndex q x
  if j = 0 then (1 / 2 : ℝ) * b 0 * x ^ 2
  else (1 / 2 : ℝ) * b j * x ^ 2 + beamHLinearCoeff q b j * x + beamHConstCoeff q b j

theorem beamH_def :
    beamH = fun (q : ℕ) (b : ℕ → ℝ) (x : ℝ) ↦
      let j := beamBranchIndex q x
      if j = 0 then (1 / 2 : ℝ) * b 0 * x ^ 2
      else (1 / 2 : ℝ) * b j * x ^ 2 + beamHLinearCoeff q b j * x + beamHConstCoeff q b j := by
  rfl

theorem beamH_apply (q : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    beamH q b x =
      let j := beamBranchIndex q x
      if j = 0 then (1 / 2 : ℝ) * b 0 * x ^ 2
      else (1 / 2 : ℝ) * b j * x ^ 2 + beamHLinearCoeff q b j * x + beamHConstCoeff q b j := by
  rfl

/-- Piecewise quadratic closed form of $H(x)$ on $[0, 2\pi]$ using the literal printed linear
coefficient `beamHLiteralLinearCoeff`. -/
def beamHLiteral (q : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  let j := beamBranchIndex q x
  if j = 0 then (1 / 2 : ℝ) * b 0 * x ^ 2
  else (1 / 2 : ℝ) * b j * x ^ 2 + beamHLiteralLinearCoeff q b j * x + beamHConstCoeff q b j

theorem beamHLiteral_def :
    beamHLiteral = fun (q : ℕ) (b : ℕ → ℝ) (x : ℝ) ↦
      let j := beamBranchIndex q x
      if j = 0 then (1 / 2 : ℝ) * b 0 * x ^ 2
      else
        (1 / 2 : ℝ) * b j * x ^ 2 + beamHLiteralLinearCoeff q b j * x +
          beamHConstCoeff q b j := by
  rfl

theorem beamHLiteral_apply (q : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    beamHLiteral q b x =
      let j := beamBranchIndex q x
      if j = 0 then (1 / 2 : ℝ) * b 0 * x ^ 2
      else
        (1 / 2 : ℝ) * b j * x ^ 2 + beamHLiteralLinearCoeff q b j * x +
          beamHConstCoeff q b j := by
  rfl

/-- Linear slope series
$C(t) = -\frac{4}{\pi} \sum_{n=0}^\infty \frac{\sin((2n+1)^2 t)}{(2n+1)^2}$
for the linear beam equation. -/
def beamSlopeC (t : ℝ) : ℝ :=
  -(4 / Real.pi) * ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / ((2 * n + 1 : ℕ) : ℝ) ^ 2

theorem beamSlopeC_def :
    beamSlopeC = fun (t : ℝ) ↦
      -(4 / Real.pi) *
        ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
  rfl

@[simp]
theorem beamSlopeC_apply (t : ℝ) :
    beamSlopeC t =
      -(4 / Real.pi) *
        ∑' n : ℕ, Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
  rfl

/-- Absolute summability of the series defining `beamSlopeC t` for every $t \in \mathbb{R}$. -/
theorem summable_beamSlopeC_term (t : ℝ) :
    Summable (fun n : ℕ ↦
      Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
  have hdom : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact (summable_nat_add_iff 1).mpr hp
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_sq]
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle_n : ((n + 1 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1)
  have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hn1.le hle_n 2
  calc
    |Real.sin (((2 * n + 1 : ℕ) : ℝ) ^ 2 * t)| / ((2 * n + 1 : ℕ) : ℝ) ^ 2
      ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hsq

/-! ### 5. Iterated Antiderivatives $\partial_x^{-M}$, Polynomials $Q_N$, and Convolution -/

/-- Basepoint-$0$ $M$-fold complex iterated antiderivative $\int_0^x \cdots \int_0^{y_2} g$. -/
def iteratedAntideriv : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, g, x => g x
  | M + 1, g, x => ∫ y in (0 : ℝ)..x, iteratedAntideriv M g y

theorem iteratedAntideriv_def :
    iteratedAntideriv = fun (M : ℕ) (g : ℝ → ℂ) (x : ℝ) ↦ iteratedAntideriv M g x := by
  rfl

@[simp]
theorem iteratedAntideriv_zero (g : ℝ → ℂ) (x : ℝ) :
    iteratedAntideriv 0 g x = g x := by
  rfl

@[simp]
theorem iteratedAntideriv_succ (M : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    iteratedAntideriv (M + 1) g x = ∫ y in (0 : ℝ)..x, iteratedAntideriv M g y := by
  rfl

/-- Basepoint-$0$ $M$-fold real iterated antiderivative $\int_0^x \cdots \int_0^{y_2} g$. -/
def realIteratedAntideriv : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g, x => g x
  | M + 1, g, x => ∫ y in (0 : ℝ)..x, realIteratedAntideriv M g y

theorem realIteratedAntideriv_def :
    realIteratedAntideriv = fun (M : ℕ) (g : ℝ → ℝ) (x : ℝ) ↦ realIteratedAntideriv M g x := by
  rfl

@[simp]
theorem realIteratedAntideriv_zero (g : ℝ → ℝ) (x : ℝ) :
    realIteratedAntideriv 0 g x = g x := by
  rfl

@[simp]
theorem realIteratedAntideriv_succ (M : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    realIteratedAntideriv (M + 1) g x = ∫ y in (0 : ℝ)..x, realIteratedAntideriv M g y := by
  rfl

/-- Blockwise $2\pi$-periodic $M$-fold antiderivative $\partial_x^{-M}$, integrating at each stage
from the left $2\pi$-period endpoint $2\pi \lfloor x / (2\pi) \rfloor$ to $x$. -/
def periodicBlockAntideriv : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, g, x => g x
  | M + 1, g, x =>
      ∫ y in (2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ))..x, periodicBlockAntideriv M g y

theorem periodicBlockAntideriv_def :
    periodicBlockAntideriv =
      fun (M : ℕ) (g : ℝ → ℂ) (x : ℝ) ↦ periodicBlockAntideriv M g x := by
  rfl

@[simp]
theorem periodicBlockAntideriv_zero (g : ℝ → ℂ) (x : ℝ) :
    periodicBlockAntideriv 0 g x = g x := by
  rfl

@[simp]
theorem periodicBlockAntideriv_succ (M : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    periodicBlockAntideriv (M + 1) g x =
      ∫ y in (2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ))..x, periodicBlockAntideriv M g y := by
  rfl

/-- On $[0, 2\pi)$, `periodicBlockAntideriv` agrees with `iteratedAntideriv` at every order
$M$. -/
theorem periodicBlockAntideriv_eq_iteratedAntideriv_of_mem_Ico (M : ℕ) (g : ℝ → ℂ) :
    ∀ {x : ℝ}, x ∈ Set.Ico 0 (2 * Real.pi) →
      periodicBlockAntideriv M g x = iteratedAntideriv M g x := by
  induction M with
  | zero => intro x _; rfl
  | succ M ih =>
      intro x hx
      rw [periodicBlockAntideriv_succ, iteratedAntideriv_succ, floor_div_two_pi_of_mem_Ico hx]
      simp only [Int.cast_zero, mul_zero]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hy
      exact ih ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩

/-- Recursively defined degree-$N$ polynomial $Q_N : \mathbb{R} \to \mathbb{C}$ whose nonzero
Fourier coefficients on $[0, 2\pi]$ satisfy $\widehat{Q_N}(k) = k^{-N}$. -/
def polyQ : ℕ → ℝ → ℂ
  | 0, _ => 0
  | N + 1, x =>
      (-Complex.I) ^ (N + 1) * (x : ℂ) ^ (N + 1) /
          ((-1 : ℂ) ^ N * ((N + 1).factorial : ℂ)) -
        ∑ l ∈ (Finset.Ico 1 (N + 1)).attach,
          have : l.1 < N + 1 := (Finset.mem_Ico.mp l.2).2
          ((-1 : ℂ) ^ ((l.1 : ℤ) - ((N + 1 : ℕ) : ℤ)) /
              (-Complex.I) ^ ((l.1 : ℤ) - ((N + 1 : ℕ) : ℤ))) *
            ((2 * Real.pi : ℂ) ^ (N + 1 - l.1) / ((N + 1 - l.1 + 1).factorial : ℂ)) *
            polyQ l.1 x

@[simp]
theorem polyQ_zero (x : ℝ) : polyQ 0 x = 0 := by
  simp [polyQ]

/-- Recursive formula for $Q_N(x)$ for every $N \ge 1$. -/
theorem polyQ_of_pos {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    polyQ N x =
      (-Complex.I) ^ N * (x : ℂ) ^ N / ((-1 : ℂ) ^ (N - 1) * (N.factorial : ℂ)) -
        ∑ l ∈ Finset.Ico 1 N,
          ((-1 : ℂ) ^ ((l : ℤ) - (N : ℤ)) / (-Complex.I) ^ ((l : ℤ) - (N : ℤ))) *
            ((2 * Real.pi : ℂ) ^ (N - l) / ((N - l + 1).factorial : ℂ)) * polyQ l x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [polyQ]
  simp only [add_tsub_cancel_right]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (m + 1)) fun l ↦
    ((-1 : ℂ) ^ ((l : ℤ) - ((m + 1 : ℕ) : ℤ)) / (-Complex.I) ^ ((l : ℤ) - ((m + 1 : ℕ) : ℤ))) *
      ((2 * Real.pi : ℂ) ^ (m + 1 - l) / ((m + 1 - l + 1).factorial : ℂ)) * polyQ l x

/-- Explicit formula $Q_1(x) = -i x$. -/
theorem polyQ_one (x : ℝ) : polyQ 1 x = -Complex.I * (x : ℂ) := by
  rw [polyQ_of_pos le_rfl]
  simp

/-- Explicit formula $Q_2(x) = \frac{1}{2} x^2 - \pi x$. -/
theorem polyQ_two (x : ℝ) : polyQ 2 x = (x : ℂ) ^ 2 / 2 - (Real.pi : ℂ) * (x : ℂ) := by
  rw [polyQ_of_pos (by decide : 1 ≤ 2)]
  have hIco : Finset.Ico (1 : ℕ) 2 = {1} := rfl
  rw [hIco, Finset.sum_singleton, polyQ_one]
  norm_num [Nat.factorial, zpow_neg, zpow_one, Complex.I_sq]
  ring_nf
  simp [Complex.I_sq]

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
  | @insert a s ha ih =>
      have hfun : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) =
          fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every `polyQ N` is continuous on $\mathbb{R}$. -/
theorem continuous_polyQ (N : ℕ) : Continuous (polyQ N) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      rcases eq_or_ne N 0 with rfl | hN0
      · have h0 : polyQ 0 = fun _ : ℝ ↦ (0 : ℂ) := funext polyQ_zero
        rw [h0]
        exact continuous_const
      · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
        have heq : polyQ N = fun x : ℝ ↦
            (-Complex.I) ^ N * (x : ℂ) ^ N / ((-1 : ℂ) ^ (N - 1) * (N.factorial : ℂ)) -
              ∑ l ∈ Finset.Ico 1 N,
                ((-1 : ℂ) ^ ((l : ℤ) - (N : ℤ)) / (-Complex.I) ^ ((l : ℤ) - (N : ℤ))) *
                  ((2 * Real.pi : ℂ) ^ (N - l) / ((N - l + 1).factorial : ℂ)) * polyQ l x := by
          ext x
          exact polyQ_of_pos hN x
        rw [heq]
        refine Continuous.sub (by fun_prop) (continuous_finset_sum_real _ _ fun l hl ↦ ?_)
        exact continuous_const.mul (ih l (Finset.mem_Ico.mp hl).2)

/-- Normalized $2\pi$-periodic convolution $(f * g)(x) = \frac{1}{2\pi} \int_0^{2\pi} f(x - y)
g(y)\,dy$. -/
def periodicConv (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), f (x - y) * g y

theorem periodicConv_def :
    periodicConv = fun (f g : ℝ → ℂ) (x : ℝ) ↦
      (1 / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), f (x - y) * g y := by
  rfl

@[simp]
theorem periodicConv_apply (f g : ℝ → ℂ) (x : ℝ) :
    periodicConv f g x =
      (1 / (2 * Real.pi)) * ∫ y in (0 : ℝ)..(2 * Real.pi), f (x - y) * g y := by
  rfl

end

end Papers.arxiv_2309_14890
