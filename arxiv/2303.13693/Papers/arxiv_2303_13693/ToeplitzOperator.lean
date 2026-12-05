module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Papers.arxiv_2303_13693.Defs
public import TauCeti.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Bi-Infinite Toeplitz Hilbert Operator and Symbol Spectrum (Section 2.1)

This module formalizes the symbol calculus and spectral theory of the bi-infinite Toeplitz
Hilbert operator $T$ on $\ell^2(\mathbb{Z})$ from Section 2.1 (, Eq.
`\eqref{E:Toep}`) of Martin Costabel's *Convergence of a simple discretization of the finite
Hilbert transformation* (`arXiv:2303.13693v2`):

1. **Toeplitz symbol and Fourier coefficients (`\eqref{E:Toep}`)**:
   `toeplitzSymbolLp` in $L^\infty(\mathbb{T}_{2\pi})$ lifts `toeplitzSymbol` from $(-\pi, \pi]$,
   has $k$-th Fourier coefficient equal to `discreteHilbertEntry 0 k = 1 / (i \pi k)` ($k \ne 0$,
   $0$ for $k = 0$), and defines a bounded self-adjoint multiplication operator `toeplitzMultOp`
   on $L^2(\mathbb{T}_{2\pi})$ of norm at most $1$.
2. **Bi-infinite Toeplitz operator $T$ on $\ell^2(\mathbb{Z})$ (`toeplitzHilbertOp`)**:
   conjugating `toeplitzMultOp` via `fourierBasis.repr` yields
   `toeplitzHilbertOp : l2Int →L[ℂ] l2Int` with matrix entries
   `(toeplitzHilbertOp (lp.single 2 n 1)) m = discreteHilbertEntry m n`, self-adjointness,
   operator norm `≤ 1`, numerical range inside $[-1, 1]$, and both spectrum and closure of
   numerical range equal to $[-1, 1]$.

## Main declarations

- `Papers.arxiv_2303_13693.toeplitzSymbolLift`,
  `Papers.arxiv_2303_13693.toeplitzSymbolLp`,
  `Papers.arxiv_2303_13693.fourierCoeff_toeplitzSymbolLp`.
- `Papers.arxiv_2303_13693.toeplitzMultOp`,
  `Papers.arxiv_2303_13693.toeplitzHilbertOp`,
  `Papers.arxiv_2303_13693.toeplitzHilbertOp_single_apply`,
  `Papers.arxiv_2303_13693.toeplitzHilbertOp_apply`,
  `Papers.arxiv_2303_13693.isSelfAdjoint_toeplitzHilbertOp`,
  `Papers.arxiv_2303_13693.norm_toeplitzHilbertOp_le`,
  `Papers.arxiv_2303_13693.numericalRange_toeplitzHilbertOp_subset`,
  `Papers.arxiv_2303_13693.spectrum_toeplitzHilbertOp`,
  `Papers.arxiv_2303_13693.closure_numericalRange_toeplitzHilbertOp`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.1
  (, Eq. `\eqref{E:Toep}`):
  `toeplitzSymbolLift`, `toeplitzSymbolLp`, `fourierCoeff_toeplitzSymbolLp`, `toeplitzMultOp`,
  `toeplitzHilbertOp`, `toeplitzHilbertOp_single_apply`, `toeplitzHilbertOp_apply`,
  `isSelfAdjoint_toeplitzHilbertOp`, `norm_toeplitzHilbertOp_le`,
  `numericalRange_toeplitzHilbertOp_subset`, `spectrum_toeplitzHilbertOp`,
  `closure_numericalRange_toeplitzHilbertOp`.

## Formalization Notes

- In `Conv1D-v2.tex` Eq. `\eqref{E:Toep}` (line 147), the entry is printed with $(m - n)$ in the
  denominator; following the $(n - m)$ orientation of Sections 2.2–3.4 (`discreteHilbertEntry m n`),
  the corresponding symbol multiplier on $L^2(\mathbb{T}_{2\pi})$ is $-\sigma_T(\tau)$.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-! ### 1. Toeplitz Symbol in $L^\infty(\mathbb{T}_{2\pi})$ and Fourier Coefficients -/

/-- Periodic lift of `toeplitzSymbol` from `(-π, π]` to `AddCircle (2 * π)`. -/
def toeplitzSymbolLift : AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIoc (2 * Real.pi) (-Real.pi) toeplitzSymbol

/-- Unfolding lemma for `toeplitzSymbolLift`. -/
theorem toeplitzSymbolLift_def :
    toeplitzSymbolLift = AddCircle.liftIoc (2 * Real.pi) (-Real.pi) toeplitzSymbol :=
  rfl

/-- Pointwise bound `‖toeplitzSymbol τ‖ ≤ 1` for `τ ∈ (-π, π]`. -/
theorem norm_toeplitzSymbol_le_one {τ : ℝ} (hτ : τ ∈ Ioc (-Real.pi) Real.pi) :
    ‖toeplitzSymbol τ‖ ≤ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · rw [toeplitzSymbol_of_neg hlt, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 : -Real.pi < τ := hτ.1
    have h2 : τ / Real.pi < 0 := div_neg_of_neg_of_pos hlt hpi
    have h3 : -1 < τ / Real.pi := by
      rw [lt_div_iff₀ hpi]
      linarith
    constructor <;> linarith
  · simp
  · rw [toeplitzSymbol_of_pos hgt, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 : τ ≤ Real.pi := hτ.2
    have h2 : 0 < τ / Real.pi := div_pos hgt hpi
    have h3 : τ / Real.pi ≤ 1 := (div_le_one hpi).mpr h1
    constructor <;> linarith

/-- Measurability of `toeplitzSymbol` on `ℝ`. -/
theorem measurable_toeplitzSymbol : Measurable toeplitzSymbol := by
  have heq : toeplitzSymbol = fun τ : ℝ ↦
      if τ = 0 then (0 : ℂ) else (((if τ < 0 then (-1 : ℝ) else 1) - τ / Real.pi : ℝ) : ℂ) := by
    funext τ; exact toeplitzSymbol_def τ
  rw [heq]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Complex.measurable_ofReal.comp (Measurable.sub ?_ (measurable_id.div_const Real.pi))
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- `toeplitzSymbolLift` belongs to `L∞` on `AddCircle (2 * π)`. -/
theorem memLp_toeplitzSymbolLift :
    MemLp toeplitzSymbolLift ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  have hsub : MemLp toeplitzSymbol ∞
      (volume.restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) := by
    refine MemLp.of_bound measurable_toeplitzSymbol.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    refine norm_toeplitzSymbol_le_one ⟨hτ.1, ?_⟩
    linarith [hτ.2]
  exact hsub.memLp_liftIoc.haarAddCircle

/-- The Toeplitz symbol $\sigma_T(\tau) = \mathrm{sign}\,\tau - \tau/\pi$ as an element of
$L^\infty(\mathbb{T}_{2\pi})$. -/
def toeplitzSymbolLp : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  memLp_toeplitzSymbolLift.toLp toeplitzSymbolLift

/-- Unfolding lemma for `toeplitzSymbolLp`. -/
theorem toeplitzSymbolLp_def :
    toeplitzSymbolLp = memLp_toeplitzSymbolLift.toLp toeplitzSymbolLift :=
  rfl

/-- Almost-everywhere representative of `toeplitzSymbolLp`. -/
theorem coeFn_toeplitzSymbolLp :
    (toeplitzSymbolLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      toeplitzSymbolLift :=
  memLp_toeplitzSymbolLift.coeFn_toLp

/-- `‖toeplitzSymbolLp‖ ≤ 1` in $L^\infty(\mathbb{T}_{2\pi})$. -/
theorem norm_toeplitzSymbolLp_le : ‖toeplitzSymbolLp‖ ≤ 1 := by
  rw [toeplitzSymbolLp_def, Lp.norm_toLp]
  have hle : eLpNorm toeplitzSymbolLift ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≤
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) Set.univ ^ (∞ : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal 1 := by
    refine eLpNorm_le_of_ae_bound memLp_toeplitzSymbolLift.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hx : (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) x : ℝ) ∈ Ioc (-Real.pi) Real.pi := by
      have h := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) x).2
      exact ⟨h.1, by linarith [h.2]⟩
    exact norm_toeplitzSymbol_le_one hx
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_one] at hle
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- `toeplitzSymbolLp` is real-valued (`star toeplitzSymbolLp = toeplitzSymbolLp`). -/
theorem star_toeplitzSymbolLp : star toeplitzSymbolLp = toeplitzSymbolLp := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star toeplitzSymbolLp, coeFn_toeplitzSymbolLp] with x hstar hx
  rw [hstar, Pi.star_apply, hx]
  have hreal : ∀ τ : ℝ, star (toeplitzSymbol τ) = toeplitzSymbol τ := fun τ ↦ by
    rw [toeplitzSymbol_def]
    split_ifs <;> simp
  exact hreal _

/-- Elementary integral $\int_0^\pi (1 - t/\pi) \sin(k t)\,dt = 1 / k$ for
$k \in \mathbb{Z} \setminus \{0\}$. -/
private lemma integral_one_sub_div_pi_mul_sin {k : ℤ} (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..Real.pi, (1 - t / Real.pi) * Real.sin ((k : ℝ) * t)) = 1 / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set F : ℝ → ℝ := fun t ↦
    -(1 - t / Real.pi) * (Real.cos ((k : ℝ) * t) / (k : ℝ)) -
      Real.sin ((k : ℝ) * t) / (Real.pi * (k : ℝ) ^ 2)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - t / Real.pi) * Real.sin ((k : ℝ) * t)) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 - s / Real.pi)) (1 / Real.pi) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ s / Real.pi) (1 / Real.pi) t := by
        simpa using (hasDerivAt_id t).div_const Real.pi
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / Real.pi) (-(1 / Real.pi)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub h0).congr_deriv (by ring)
      exact h1.neg.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.cos ((k : ℝ) * s) / (k : ℝ))
        (-Real.sin ((k : ℝ) * t)) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((k : ℝ) * s))
          (-Real.sin ((k : ℝ) * t) * (k : ℝ)) t :=
        (Real.hasDerivAt_cos ((k : ℝ) * t)).comp t hmul
      refine (hcos.div_const (k : ℝ)).congr_deriv ?_
      field_simp
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * s) / (Real.pi * (k : ℝ) ^ 2))
        (Real.cos ((k : ℝ) * t) / (Real.pi * (k : ℝ))) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * s))
          (Real.cos ((k : ℝ) * t) * (k : ℝ)) t :=
        (Real.hasDerivAt_sin ((k : ℝ) * t)).comp t hmul
      refine (hsin.div_const (Real.pi * (k : ℝ) ^ 2)).congr_deriv ?_
      field_simp
    refine ((hd1.mul hd2).sub hd3).congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t / Real.pi) * Real.sin ((k : ℝ) * t)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (1 - t / Real.pi) * Real.sin ((k : ℝ) * t)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin_pi : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
  simp [F, hpi, hsin_pi]

/-- Fourier coefficient identity for the Toeplitz symbol \eqref{E:Toep}:
`fourierCoeff toeplitzSymbolLp k = discreteHilbertEntry 0 k` for every `k : ℤ`. -/
theorem fourierCoeff_toeplitzSymbolLp (k : ℤ) :
    fourierCoeff toeplitzSymbolLp k = discreteHilbertEntry 0 k := by
  rw [fourierCoeff_congr_ae coeFn_toeplitzSymbolLp, toeplitzSymbolLift_def,
    fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  have hlen : (-Real.pi + 2 * Real.pi) - (-Real.pi) = 2 * Real.pi := by ring
  have hfourier : ∀ {T : ℝ}, T = 2 * Real.pi → ∀ t : ℝ,
      fourier (-k) (t : AddCircle T) =
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := fun hT t ↦ by
    subst hT
    rw [fourier_coe_apply]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  simp_rw [hfourier hlen, smul_eq_mul, hlen]
  have hint_pos : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * toeplitzSymbol t)
      volume 0 Real.pi := by
    refine ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) *
          ((1 - t / Real.pi : ℝ) : ℂ)).intervalIntegrable 0 Real.pi).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le Real.pi_pos.le] at ht
    rw [toeplitzSymbol_of_pos ht.1]
  have hint_neg : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * toeplitzSymbol t)
      volume (-Real.pi) 0 := by
    refine ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) *
          ((-1 - t / Real.pi : ℝ) : ℂ)).intervalIntegrable (-Real.pi) 0).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht hne
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
    rw [toeplitzSymbol_of_neg (lt_of_le_of_ne ht.2 hne)]
  have hbound_pi : (-Real.pi + 2 * Real.pi : ℝ) = Real.pi := by ring
  rw [hbound_pi, ← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hneg_eq : (∫ t in (-Real.pi)..0,
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * toeplitzSymbol t) =
      -∫ t in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * ((1 - t / Real.pi : ℝ) : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (f := fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * toeplitzSymbol t)
    simp only [neg_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t _ htmem
    rw [uIoc_of_le Real.pi_pos.le] at htmem
    have hpos : 0 < t := htmem.1
    rw [toeplitzSymbol_of_neg (neg_lt_zero.mpr hpos)]
    push_cast
    have hexp : -Complex.I * (k : ℂ) * -(t : ℂ) = Complex.I * (k : ℂ) * (t : ℂ) := by ring
    rw [hexp]
    ring
  have hpos_eq : (∫ t in (0 : ℝ)..Real.pi,
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * toeplitzSymbol t) =
      ∫ t in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * ((1 - t / Real.pi : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t htmem
    rw [uIoc_of_le Real.pi_pos.le] at htmem
    rw [toeplitzSymbol_of_pos htmem.1]
  rw [hneg_eq, hpos_eq]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * ((1 - t / Real.pi : ℝ) : ℂ))
      volume 0 Real.pi :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
        ((1 - t / Real.pi : ℝ) : ℂ)).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * ((1 - t / Real.pi : ℝ) : ℂ))
      volume 0 Real.pi :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) *
        ((1 - t / Real.pi : ℝ) : ℂ)).intervalIntegrable 0 Real.pi
  rw [neg_add_eq_sub, ← intervalIntegral.integral_sub hint2 hint1]
  have hsin_id : (∫ t in (0 : ℝ)..Real.pi,
      (Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) * ((1 - t / Real.pi : ℝ) : ℂ) -
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) * ((1 - t / Real.pi : ℝ) : ℂ))) =
      (-2 * Complex.I) *
        (((∫ t in (0 : ℝ)..Real.pi, (1 - t / Real.pi) * Real.sin ((k : ℝ) * t)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h1 : -Complex.I * (k : ℂ) * (t : ℂ) = (((-((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have h2 : Complex.I * (k : ℂ) * (t : ℂ) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    simp only [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hsin_id]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [integral_one_sub_div_pi_mul_sin hk, discreteHilbertEntry_of_ne (Ne.symm hk),
      Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    push_cast
    rw [sub_zero]
    calc (1 / (2 * (Real.pi : ℂ))) * (-2 * Complex.I * (1 / (k : ℂ)))
        = (-(Complex.I * Complex.I)) / (Complex.I * (Real.pi : ℂ) * (k : ℂ)) := by
          field_simp [hpi, hkC, Complex.I_ne_zero]
      _ = 1 / (Complex.I * (Real.pi : ℂ) * (k : ℂ)) := by
          rw [Complex.I_mul_I, neg_neg]

/-! ### 2. Bi-Infinite Toeplitz Operator $T$ on $\ell^2(\mathbb{Z})$ -/

/-- Multiplication operator $f \mapsto -\sigma_T f$ on $L^2(\mathbb{T}_{2\pi})$ corresponding
to the $(n - m)$ kernel orientation of `discreteHilbertEntry`. -/
def toeplitzMultOp :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) →L[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (-toeplitzSymbolLp) • f
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (-toeplitzSymbolLp) (f + g),
          Lp.coeFn_lpSMul (r := 2) (-toeplitzSymbolLp) f,
          Lp.coeFn_lpSMul (r := 2) (-toeplitzSymbolLp) g,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((-toeplitzSymbolLp) • f) ((-toeplitzSymbolLp) • g)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.smul_apply', Pi.add_apply, h2, h3, h4, Pi.add_apply,
          Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (-toeplitzSymbolLp) (c • f),
          Lp.coeFn_lpSMul (r := 2) (-toeplitzSymbolLp) f,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((-toeplitzSymbolLp) • f)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply', Pi.smul_apply, h2, h3, Pi.smul_apply,
          Pi.smul_apply', smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring }
    1
    (fun f ↦ by
      rw [one_mul]
      calc ‖(-toeplitzSymbolLp) • f‖ ≤ ‖-toeplitzSymbolLp‖ * ‖f‖ := Lp.norm_smul_le _ _
        _ = ‖toeplitzSymbolLp‖ * ‖f‖ := by rw [norm_neg]
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right norm_toeplitzSymbolLp_le (norm_nonneg f)
        _ = ‖f‖ := one_mul _)

/-- Pointwise application of `toeplitzMultOp`. -/
@[simp]
theorem toeplitzMultOp_apply (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    toeplitzMultOp f = (-toeplitzSymbolLp) • f :=
  rfl

/-- Operator norm bound `‖toeplitzMultOp‖ ≤ 1`. -/
theorem norm_toeplitzMultOp_le : ‖toeplitzMultOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `toeplitzMultOp` is self-adjoint on $L^2(\mathbb{T}_{2\pi})$. -/
theorem isSelfAdjoint_toeplitzMultOp : IsSelfAdjoint toeplitzMultOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [coe_coe, toeplitzMultOp_apply]
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (-toeplitzSymbolLp) g,
    Lp.coeFn_lpSMul (r := 2) (-toeplitzSymbolLp) f,
    Lp.coeFn_neg toeplitzSymbolLp, coeFn_toeplitzSymbolLp] with x h1 h2 hneg hsym
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply', hneg, Pi.neg_apply, hsym, smul_eq_mul,
    smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_neg]
  have hreal : ∀ τ : ℝ, (starRingEnd ℂ) (toeplitzSymbol τ) = toeplitzSymbol τ := fun τ ↦ by
    rw [toeplitzSymbol_def]
    split_ifs <;> simp
  have hreal_x : (starRingEnd ℂ) (toeplitzSymbolLift x) = toeplitzSymbolLift x := by
    rw [toeplitzSymbolLift_def, AddCircle.liftIoc]
    exact hreal _
  rw [hreal_x]
  ring

/-- The bi-infinite Toeplitz operator $T : \ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ defined by
conjugating `toeplitzMultOp` with `fourierBasis.repr`. -/
def toeplitzHilbertOp : l2Int →L[ℂ] l2Int :=
  (fourierBasis (T := 2 * Real.pi)).repr.toLinearIsometry.toContinuousLinearMap ∘L
    toeplitzMultOp ∘L
    (fourierBasis (T := 2 * Real.pi)).repr.symm.toLinearIsometry.toContinuousLinearMap

/-- Unfolding lemma for `toeplitzHilbertOp`. -/
theorem toeplitzHilbertOp_def :
    toeplitzHilbertOp =
      (fourierBasis (T := 2 * Real.pi)).repr.toLinearIsometry.toContinuousLinearMap ∘L
        toeplitzMultOp ∘L
        (fourierBasis (T := 2 * Real.pi)).repr.symm.toLinearIsometry.toContinuousLinearMap :=
  rfl

/-- Matrix entry formula `(toeplitzHilbertOp (lp.single 2 n 1)) m = discreteHilbertEntry m n`
for \eqref{E:Toep}. -/
theorem toeplitzHilbertOp_single_apply (m n : ℤ) :
    (toeplitzHilbertOp (lp.single 2 n 1)) m = discreteHilbertEntry m n := by
  rw [toeplitzHilbertOp_def, comp_apply, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.coe_toLinearIsometry,
    HilbertBasis.repr_symm_single, toeplitzMultOp_apply, fourierBasis_repr,
    TauCeti.fourierCoeff_smul_fourierBasis,
    fourierCoeff_congr_ae (Lp.coeFn_neg toeplitzSymbolLp)]
  have hneg : fourierCoeff (-(toeplitzSymbolLp : AddCircle (2 * Real.pi) → ℂ)) (m - n) =
      -fourierCoeff toeplitzSymbolLp (m - n) := by
    simp [fourierCoeff, integral_neg]
  rw [hneg, fourierCoeff_toeplitzSymbolLp]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hmn0 : (0 : ℤ) ≠ m - n := by omega
    rw [discreteHilbertEntry_of_ne hmn, discreteHilbertEntry_of_ne hmn0]
    push_cast
    have hd1 : (Complex.I * (Real.pi : ℂ) * ((m : ℂ) - (n : ℂ) - 0)) ≠ 0 := by
      have h1 : (m : ℂ) - (n : ℂ) - 0 ≠ 0 := by
        have hsub : m - n ≠ 0 := sub_ne_zero.mpr hmn
        have hsub' : ((m - n : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hsub
        push_cast at hsub'
        exact_mod_cast (by simpa using hsub' : (m : ℝ) - (n : ℝ) - 0 ≠ 0)
      exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) h1
    have hd2 : (Complex.I * (Real.pi : ℂ) * ((n : ℂ) - (m : ℂ))) ≠ 0 := by
      have h2 : (n : ℂ) - (m : ℂ) ≠ 0 := by
        have hsub : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
        have hsub' : ((n - m : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hsub
        push_cast at hsub'
        exact_mod_cast hsub'
      exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) h2
    rw [← neg_div, div_eq_div_iff hd1 hd2]
    ring

private def coordEvalCLM {α : Type*} (i : α) : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x i)

private lemma lp_single_eq_smul_one {α : Type*} [DecidableEq α] (i : α) (c : ℂ) :
    lp.single (E := fun _ : α ↦ ℂ) 2 i c = c • lp.single (E := fun _ : α ↦ ℂ) 2 i 1 := by
  ext j
  simp [lp.single_apply, Pi.single_apply]

/-- Bi-infinite Toeplitz matrix-vector product formula
`(toeplitzHilbertOp x) m = ∑' n : ℤ, discreteHilbertEntry m n * x n` for \eqref{E:Toep}. -/
theorem toeplitzHilbertOp_apply (x : l2Int) (m : ℤ) :
    (toeplitzHilbertOp x) m = ∑' n : ℤ, discreteHilbertEntry m n * x n := by
  have hsum := ((coordEvalCLM m ∘L toeplitzHilbertOp).hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x))
  have hterm : (fun n : ℤ ↦ (coordEvalCLM m ∘L toeplitzHilbertOp) (lp.single 2 n (x n))) =
      fun n : ℤ ↦ discreteHilbertEntry m n * x n := by
    ext n
    change coordEvalCLM m (toeplitzHilbertOp (lp.single 2 n (x n))) =
      discreteHilbertEntry m n * x n
    rw [lp_single_eq_smul_one, map_smul, map_smul, smul_eq_mul, mul_comm]
    congr 1
    exact toeplitzHilbertOp_single_apply m n
  rw [hterm] at hsum
  exact hsum.tsum_eq.symm

/-- `toeplitzHilbertOp` is self-adjoint on $\ell^2(\mathbb{Z})$. -/
theorem isSelfAdjoint_toeplitzHilbertOp : IsSelfAdjoint toeplitzHilbertOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪toeplitzHilbertOp x, y⟫_ℂ = ⟪x, toeplitzHilbertOp y⟫_ℂ
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_toeplitzMultOp
  set U := (fourierBasis (T := 2 * Real.pi)).repr
  have hU_apply : ∀ z : l2Int, toeplitzHilbertOp z = U (toeplitzMultOp (U.symm z)) := fun _ ↦ rfl
  rw [hU_apply x, hU_apply y]
  calc ⟪U (toeplitzMultOp (U.symm x)), y⟫_ℂ
      = ⟪toeplitzMultOp (U.symm x), U.symm y⟫_ℂ := by
          rw [← U.inner_map_map (toeplitzMultOp (U.symm x)) (U.symm y), U.apply_symm_apply]
    _ = ⟪U.symm x, toeplitzMultOp (U.symm y)⟫_ℂ := hsym _ _
    _ = ⟪x, U (toeplitzMultOp (U.symm y))⟫_ℂ := by
          rw [← U.inner_map_map (U.symm x) (toeplitzMultOp (U.symm y)), U.apply_symm_apply]

/-- Operator norm bound `‖toeplitzHilbertOp‖ ≤ 1`. -/
theorem norm_toeplitzHilbertOp_le : ‖toeplitzHilbertOp‖ ≤ 1 := by
  rw [toeplitzHilbertOp_def]
  set U_fwd := (fourierBasis (T := 2 * Real.pi)).repr.toLinearIsometry.toContinuousLinearMap
  set U_bwd := (fourierBasis (T := 2 * Real.pi)).repr.symm.toLinearIsometry.toContinuousLinearMap
  calc ‖U_fwd ∘L toeplitzMultOp ∘L U_bwd‖
      ≤ ‖U_fwd‖ * ‖toeplitzMultOp ∘L U_bwd‖ := opNorm_comp_le _ _
    _ ≤ 1 * (‖toeplitzMultOp‖ * ‖U_bwd‖) := by
        gcongr
        · exact LinearIsometry.norm_toContinuousLinearMap_le _
        · exact opNorm_comp_le _ _
    _ ≤ 1 * (1 * 1) := by
        gcongr
        · exact norm_toeplitzMultOp_le
        · exact LinearIsometry.norm_toContinuousLinearMap_le _
    _ = 1 := by ring

/-- The numerical range of `toeplitzHilbertOp` is contained in `[-1, 1]`. -/
theorem numericalRange_toeplitzHilbertOp_subset :
    toeplitzHilbertOp.numericalRange ⊆ Complex.ofReal '' Icc (-1 : ℝ) 1 := by
  intro z hz
  have him : z.im = 0 :=
    (toeplitzHilbertOp.isSelfAdjoint_iff_im_eq_zero_on_numericalRange.mp
      isSelfAdjoint_toeplitzHilbertOp) z hz
  have hnorm : ‖z‖ ≤ 1 :=
    (norm_le_opNorm_of_mem_numericalRange hz).trans norm_toeplitzHilbertOp_le
  have habs : |z.re| ≤ 1 := by
    have hzq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
    rw [← hzq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  exact ⟨z.re, abs_le.mp habs, Complex.ext rfl (by simp [him])⟩

private lemma mem_spectrum_toeplitzMultOp_of_mem_Ioo_abs_lt_one {ξ : ℝ}
    (hξ1 : -1 < ξ) (hξ2 : ξ < 1) (hξ0 : ξ ≠ 0) :
    (ξ : ℂ) ∈ spectrum ℂ toeplitzMultOp := by
  set t₀ : ℝ := if ξ < 0 then Real.pi * (1 + ξ) else -Real.pi * (1 - ξ)
  have ht₀_mem : t₀ ∈ Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi := by
    by_cases hneg : ξ < 0
    · simp only [t₀, hneg, ↓reduceIte]
      exact Or.inr ⟨mul_pos Real.pi_pos (by linarith), by nlinarith [Real.pi_pos]⟩
    · simp only [t₀, hneg, ↓reduceIte]
      have hpos : 0 < ξ := lt_of_le_of_ne (not_lt.mp hneg) hξ0.symm
      exact Or.inl ⟨by nlinarith [Real.pi_pos],
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by linarith)⟩
  set δ₀ : ℝ := min (min (t₀ + Real.pi) (Real.pi - t₀)) |t₀|
  have hδ₀ : 0 < δ₀ := by
    rcases ht₀_mem with h1 | h2
    · refine lt_min (lt_min (by linarith [h1.1]) (by linarith [h1.2, Real.pi_pos])) ?_
      exact abs_pos.mpr h1.2.ne
    · refine lt_min (lt_min (by linarith [h2.1, Real.pi_pos]) (by linarith [h2.2])) ?_
      exact abs_pos.mpr h2.1.ne'
  set ε : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos hδ₀ (by positivity)
  have hsub_Ioc : ∀ n : ℕ,
      Ioo (t₀ - ε n) (t₀ + ε n) ⊆ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    intro n t ht
    have hε_lt : ε n < δ₀ := div_lt_self hδ₀ (by linarith)
    have h1 : δ₀ ≤ t₀ + Real.pi := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ₀ ≤ Real.pi - t₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsym_on : ∀ n : ℕ, ∀ t ∈ Ioo (t₀ - ε n) (t₀ + ε n),
      -toeplitzSymbol t = (((ξ + (t - t₀) / Real.pi : ℝ) : ℂ)) := by
    intro n t ht
    have hε_lt : ε n < δ₀ := div_lt_self hδ₀ (by linarith)
    have h3 : δ₀ ≤ |t₀| := min_le_right _ _
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    by_cases hneg : ξ < 0
    · have ht₀_eq : t₀ = Real.pi * (1 + ξ) := by simp [t₀, hneg]
      have ht₀_pos : 0 < t₀ := by rw [ht₀_eq]; exact mul_pos Real.pi_pos (by linarith)
      have ht_pos : 0 < t := by
        rw [abs_of_pos ht₀_pos] at h3; linarith [ht.1]
      rw [toeplitzSymbol_of_pos ht_pos]
      push_cast
      simp only [ht₀_eq]
      push_cast
      field_simp
      ring
    · have ht₀_eq : t₀ = -Real.pi * (1 - ξ) := by simp [t₀, hneg]
      have ht₀_neg : t₀ < 0 := by
        rw [ht₀_eq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by linarith)
      have ht_neg : t < 0 := by
        rw [abs_of_neg ht₀_neg] at h3; linarith [ht.2]
      rw [toeplitzSymbol_of_neg ht_neg]
      push_cast
      simp only [ht₀_eq]
      push_cast
      field_simp
      ring
  set f : ℕ → ℝ → ℂ := fun n ↦
    (Ioo (t₀ - ε n) (t₀ + ε n)).indicator (fun _ ↦ 1)
  have hf_mem : ∀ n : ℕ, MemLp (f n) 2
      (volume.restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) := fun n ↦ by
    refine MemLp.of_bound
      (Measurable.aestronglyMeasurable (measurable_const.indicator measurableSet_Ioo)) 1 ?_
    refine .of_forall fun t ↦ ?_
    by_cases ht : t ∈ Ioo (t₀ - ε n) (t₀ + ε n) <;> simp [f, ht]
  set gLift : ℕ → AddCircle (2 * Real.pi) → ℂ := fun n ↦
    AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (f n)
  have hg_mem : ∀ n : ℕ, MemLp (gLift n) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    fun n ↦ (hf_mem n).memLp_liftIoc.haarAddCircle
  set φ : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    fun n ↦ (hg_mem n).toLp (gLift n)
  have hφ_norm : ∀ n : ℕ, ‖φ n‖ = Real.sqrt (ε n / Real.pi) := fun n ↦ by
    rw [Lp.norm_toLp, (hg_mem n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have h1 : (∫ x : AddCircle (2 * Real.pi), ‖gLift n x‖ ^ 2 ∂AddCircle.haarAddCircle) =
        (2 * Real.pi)⁻¹ *
          ∫ t in Ioc (-Real.pi) (-Real.pi + 2 * Real.pi), ‖f n t‖ ^ 2 := by
      rw [AddCircle.integral_haarAddCircle,
        ← AddCircle.integral_preimage (2 * Real.pi) (-Real.pi) (fun x ↦ ‖gLift n x‖ ^ 2),
        smul_eq_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp [gLift, AddCircle.liftIoc_coe_apply ht]
    have h2 : (∫ t in Ioc (-Real.pi) (-Real.pi + 2 * Real.pi), ‖f n t‖ ^ 2) = 2 * ε n := by
      have hterm : (fun t : ℝ ↦ ‖f n t‖ ^ 2) =
          (Ioo (t₀ - ε n) (t₀ + ε n)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext t
        by_cases ht : t ∈ Ioo (t₀ - ε n) (t₀ + ε n) <;> simp [f, ht]
      rw [hterm, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (hsub_Ioc n),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [hε_pos n])]
      ring
    rw [h1, h2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : (2 * Real.pi)⁻¹ * (2 * ε n) = ε n / Real.pi := by field_simp
    rw [hsimp, show ((2 : ℝ)⁻¹ : ℝ) = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  have hφ_pos : ∀ n : ℕ, 0 < ‖φ n‖ := fun n ↦ by
    rw [hφ_norm]
    exact Real.sqrt_pos.mpr (div_pos (hε_pos n) Real.pi_pos)
  set u : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    fun n ↦ ((‖φ n‖ : ℝ)⁻¹ : ℂ) • φ n
  have hu : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (hφ_pos n).ne']
  set L : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) →L[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    (ξ : ℂ) • (1 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) →L[ℂ] _) - toeplitzMultOp
  have hbound : ∀ n : ℕ, ‖L (u n)‖ ≤ ε n / Real.pi := fun n ↦ by
    have hscaled : L (u n) = ((‖φ n‖ : ℝ)⁻¹ : ℂ) • L (φ n) := by
      simp [u, map_smul]
    rw [hscaled, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hφ_bound : ‖L (φ n)‖ ≤ (ε n / Real.pi) * ‖φ n‖ := by
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε n / Real.pi)]
      rw [← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
      have hc_enorm : ENNReal.ofReal (ε n / Real.pi) = ‖(ε n / Real.pi : ℝ)‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      have hle : eLpNorm (L (φ n)) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≤
          ‖(ε n / Real.pi : ℝ)‖ₑ *
            eLpNorm (φ n) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
        rw [← eLpNorm_const_smul (ε n / Real.pi) (φ n : AddCircle (2 * Real.pi) → ℂ) 2
          (AddCircle.haarAddCircle (T := 2 * Real.pi))]
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (L (φ n))) ?_
        filter_upwards [Lp.coeFn_sub ((ξ : ℂ) • φ n) ((-toeplitzSymbolLp) • φ n),
          Lp.coeFn_smul (ξ : ℂ) (φ n),
          Lp.coeFn_lpSMul (r := 2) (-toeplitzSymbolLp) (φ n),
          Lp.coeFn_neg toeplitzSymbolLp, coeFn_toeplitzSymbolLp,
          (hg_mem n).coeFn_toLp] with x hsub hsmul1 hsmul2 hneg hsym hφx
        simp only [L, sub_apply, smul_apply, one_def, id_apply, toeplitzMultOp_apply]
        rw [hsub, Pi.sub_apply, hsmul1, Pi.smul_apply, hsmul2, Pi.smul_apply', hneg,
          Pi.neg_apply, hsym, smul_eq_mul, smul_eq_mul, ← sub_mul, norm_mul, Pi.smul_apply,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hφx]
        set τ : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) x : ℝ)
        by_cases hτ : τ ∈ Ioo (t₀ - ε n) (t₀ + ε n)
        · have hlift_sym : toeplitzSymbolLift x = toeplitzSymbol τ := rfl
          rw [hlift_sym, hsym_on n τ hτ]
          have hdiff : (ξ : ℂ) - (((ξ + (τ - t₀) / Real.pi : ℝ) : ℂ)) =
              (((t₀ - τ) / Real.pi : ℝ) : ℂ) := by
            push_cast; ring
          rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
          have habs_t : |t₀ - τ| ≤ ε n := abs_le.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right habs_t Real.pi_pos.le) (norm_nonneg _)
        · have hfz : gLift n x = 0 := by simp [gLift, AddCircle.liftIoc, f, τ, hτ]
          simp [hfz]
      simpa only [hc_enorm] using hle
    calc ‖φ n‖⁻¹ * ‖L (φ n)‖
        ≤ ‖φ n‖⁻¹ * ((ε n / Real.pi) * ‖φ n‖) :=
          mul_le_mul_of_nonneg_left hφ_bound (by positivity)
      _ = ε n / Real.pi := by
          rw [mul_comm (ε n / Real.pi), ← mul_assoc, inv_mul_cancel₀ (hφ_pos n).ne', one_mul]
  by_contra hnot
  have hunit : IsUnit L := by
    simpa [L, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
  set R := hunit.unit.inv
  have h1 : ∀ n, (1 : ℝ) ≤ ‖R‖ * (ε n / Real.pi) := fun n ↦ by
    have hru : R (L (u n)) = u n := DFunLike.congr_fun hunit.unit.inv_val (u n)
    calc (1 : ℝ) = ‖u n‖ := (hu n).symm
      _ = ‖R (L (u n))‖ := by rw [hru]
      _ ≤ ‖R‖ * ‖L (u n)‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (ε n / Real.pi) := mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg R)
  have htend_eps : Tendsto (fun n : ℕ ↦ ‖R‖ * (ε n / Real.pi)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h1' : Tendsto (fun n : ℕ ↦ ε n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h0
    simpa using tendsto_const_nhds.mul (h1'.div_const Real.pi)
  exact not_le_of_gt zero_lt_one (ge_of_tendsto' htend_eps h1)

/-- The spectrum of `toeplitzHilbertOp` is `[-1, 1]`. -/
theorem spectrum_toeplitzHilbertOp :
    spectrum ℂ toeplitzHilbertOp = Complex.ofReal '' Icc (-1 : ℝ) 1 := by
  have hclosed_Icc : IsClosed (Complex.ofReal '' Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  apply Subset.antisymm
  · exact toeplitzHilbertOp.spectrum_subset_closure_numericalRange.trans
      (closure_minimal numericalRange_toeplitzHilbertOp_subset hclosed_Icc)
  · have hspec_eq : spectrum ℂ toeplitzHilbertOp = spectrum ℂ toeplitzMultOp := by
      set U := (fourierBasis (T := 2 * Real.pi)).repr
      set U_fwd := U.toLinearIsometry.toContinuousLinearMap
      set U_bwd := U.symm.toLinearIsometry.toContinuousLinearMap
      have hfb : U_fwd ∘L U_bwd = 1 := ContinuousLinearMap.ext fun x ↦ U.apply_symm_apply x
      have hbf : U_bwd ∘L U_fwd = 1 := ContinuousLinearMap.ext fun x ↦ U.symm_apply_apply x
      let Φ : (Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) ≃ₐ[ℂ]
          (l2Int →L[ℂ] l2Int) :=
        { toFun := fun T ↦ U_fwd ∘L T ∘L U_bwd
          invFun := fun S ↦ U_bwd ∘L S ∘L U_fwd
          left_inv := fun T ↦ by
            calc U_bwd ∘L (U_fwd ∘L T ∘L U_bwd) ∘L U_fwd
                = (U_bwd ∘L U_fwd) ∘L T ∘L (U_bwd ∘L U_fwd) := by simp only [comp_assoc]
              _ = 1 ∘L T ∘L 1 := by rw [hbf]
              _ = T := by ext x; simp
          right_inv := fun S ↦ by
            calc U_fwd ∘L (U_bwd ∘L S ∘L U_fwd) ∘L U_bwd
                = (U_fwd ∘L U_bwd) ∘L S ∘L (U_fwd ∘L U_bwd) := by simp only [comp_assoc]
              _ = 1 ∘L S ∘L 1 := by rw [hfb]
              _ = S := by ext x; simp
          map_mul' := fun T₁ T₂ ↦ by
            change U_fwd ∘L (T₁ ∘L T₂) ∘L U_bwd =
              (U_fwd ∘L T₁ ∘L U_bwd) ∘L (U_fwd ∘L T₂ ∘L U_bwd)
            calc U_fwd ∘L (T₁ ∘L T₂) ∘L U_bwd
                = U_fwd ∘L T₁ ∘L (1 ∘L T₂) ∘L U_bwd := by ext x; simp
              _ = U_fwd ∘L T₁ ∘L ((U_bwd ∘L U_fwd) ∘L T₂) ∘L U_bwd := by rw [hbf]
              _ = (U_fwd ∘L T₁ ∘L U_bwd) ∘L (U_fwd ∘L T₂ ∘L U_bwd) := by simp only [comp_assoc]
          map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.ext fun x ↦ by
            simp only [comp_apply, add_apply, map_add]
          commutes' := fun c ↦ ContinuousLinearMap.ext fun x ↦ by
            change U_fwd (c • U_bwd x) = c • x
            rw [map_smul]
            congr 1
            exact U.apply_symm_apply x }
      have hconj : Φ toeplitzMultOp = toeplitzHilbertOp := rfl
      rw [← hconj]
      exact AlgEquiv.spectrum_eq Φ toeplitzMultOp
    rw [hspec_eq]
    have hsub_open :
        Complex.ofReal '' (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) ⊆ spectrum ℂ toeplitzMultOp := by
      rintro _ ⟨ξ, hξ | hξ, rfl⟩
      · exact mem_spectrum_toeplitzMultOp_of_mem_Ioo_abs_lt_one hξ.1 (by linarith [hξ.2]) hξ.2.ne
      · exact mem_spectrum_toeplitzMultOp_of_mem_Ioo_abs_lt_one (by linarith [hξ.1]) hξ.2 hξ.1.ne'
    have hclosure_eq :
        closure (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) = Icc (-1 : ℝ) 1 := by
      rw [closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
      ext x
      simp only [mem_union, mem_Icc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      · rintro ⟨h1, h2⟩
        rcases le_or_gt x 0 with hx | hx
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨hx.le, h2⟩
    have himg_sub :
        Complex.ofReal '' Icc (-1 : ℝ) 1 ⊆
          closure (Complex.ofReal '' (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1)) := by
      rw [← hclosure_eq]
      exact image_closure_subset_closure_image Complex.continuous_ofReal
    exact himg_sub.trans (closure_minimal hsub_open (spectrum.isClosed toeplitzMultOp))

/-- The closure of the numerical range of `toeplitzHilbertOp` is `[-1, 1]`. -/
theorem closure_numericalRange_toeplitzHilbertOp :
    closure toeplitzHilbertOp.numericalRange = Complex.ofReal '' Icc (-1 : ℝ) 1 := by
  have hclosed_Icc : IsClosed (Complex.ofReal '' Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  apply Subset.antisymm
  · exact closure_minimal numericalRange_toeplitzHilbertOp_subset hclosed_Icc
  · rw [← spectrum_toeplitzHilbertOp]
    exact toeplitzHilbertOp.spectrum_subset_closure_numericalRange

end Papers.arxiv_2303_13693
