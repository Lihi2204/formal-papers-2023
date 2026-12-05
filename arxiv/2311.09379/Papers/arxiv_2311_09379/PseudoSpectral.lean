module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
   Jean-Christophe Nave, Kai Schneider, "A Characteristic Mapping Method for Vlasov-Poisson with
   Extreme Resolution Properties", arXiv:2311.09379, https://arxiv.org/abs/2311.09379v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Krah, Xi-Yuan Yin, Julius Bergmann,
Jean-Christophe Nave, and Kai Schneider, "A Characteristic Mapping Method for Vlasov--Poisson
with Extreme Resolution Properties", arXiv:2311.09379 (v2), https://arxiv.org/abs/2311.09379v2
(Commun. Comput. Phys., 35 (2024), pp. 905-937, DOI: 10.4208/cicp.OA-2024-0012).
Original paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09379/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Pseudo-Spectral Discretization of Vlasov--Poisson on $\mathbb{T}^2$

This module formalizes the continuous Fourier transform, spectral projectors, Fourier--Poisson
potential inversion, discrete pseudo-spectral dealiasing, and $L^2$/mass conservation laws of the
periodic one-plus-one-dimensional Vlasov--Poisson discretization on $\mathbb{T}^2 = [0, 2\pi]^2$.

## Main declarations

* `planarFourierMode`: planar Fourier mode $e^{i (k_1 x + k_2 v)}$ on $\mathbb{R}^2$.
* `fourierCoeffTorus2D`: normalized Fourier coefficient on $[0, 2\pi]^2$.
* `fourierTransform1D`, `fourierTransform2D`: unnormalized 1D and 2D
  periodic Fourier transforms on $[0, 2\pi]$ and $[0, 2\pi]^2$.
* `fourierProjAsym`, `fourierProjSym`,
  `fourierProjSymReal`: asymmetric and symmetric spectral cutoff projectors, with
  mode orthogonality (`integral_planarFourierMode_mul_star`), idempotence
  (`fourierProjSym_idem`), reality preservation
  (`fourierProjSym_im_eq_zero`), and $L^2([0, 2\pi]^2)$ self-adjointness
  (`integral_fourierProjSymReal_mul_eq`).
* `fourierTransform1D_marginal_eq_fourierTransform2D`,
  `fourierTransform1D_deriv_deriv_eq`,
  `fourierTransform1D_poisson_eq`: marginal identity, second-derivative symbol, and
  Fourier--Poisson potential formula for $k_x \ne 0$.
* `torusGridNode`, `dftCoeff2D`,
  `pseudoSpectralProjSym`: discrete grid nodes, 2D DFT coefficients, and discrete
  symmetric cutoff projector.
* `pseudoSpectralProjSym_mul_eq_fourierProjSym`: sharp Orszag 2/3-rule dealiasing
  equivalence for $3 k_C < N$.
* `pseudoSpectral_ne_fourierGalerkin_at_three_mul`: smooth positive counterexample at
  $k_C = 1, N = 3$ showing aliasing at $N = 3 k_C$ under inclusive bounds $|\mathbf{k}| \le k_C$.
* `IsFourierGalerkinVPOn`, `deriv_torusL2NormSq_eq_zero`,
  `torusL2NormSq_eq_of_isPreconnected`, `deriv_torusMass_eq_zero`,
  `torusMass_eq_of_isPreconnected`,
  `integral_fourierProjSymReal_advection_eq_zero`,
  `isFourierGalerkinVPOn_travelingWave`: Fourier--Galerkin Vlasov--Poisson system,
  exact $L^2$-norm and mass conservation, RK3 single-step mass preservation, and traveling-wave
  witness.

## Source correspondence

* Section `sec:pseudo-spectral`:
  * Equation `eq:Fourierprojector`: `planarFourierMode`,
    `fourierCoeffTorus2D`, `fourierProjAsym`,
    `fourierProjSym`, `fourierProjSymReal`.
  * Equations for 1D/2D Fourier transforms and `eq:Vlasov--Poisson-fft`:
    `fourierTransform1D`, `fourierTransform2D`,
    `fourierTransform1D_marginal_eq_fourierTransform2D`,
    `fourierTransform1D_poisson_eq`.
  * 2/3-rule dealiasing and equivalence with Fourier--Galerkin (Section `sec:pseudo-spectral` and
    Section `sec:numtest`, $k_C = 85$ at $N = 256$): `pseudoSpectralProjSym`,
    `pseudoSpectralProjSym_mul_eq_fourierProjSym`,
    `pseudoSpectral_ne_fourierGalerkin_at_three_mul`.
  * Conservation of $L^2$-norm and total mass (Sections `sec:pseudo-spectral` and `sec:numtest`):
    `IsFourierGalerkinVPOn`, `torusL2NormSq_eq_of_isPreconnected`,
    `torusMass_eq_of_isPreconnected`,
    `integral_fourierProjSymReal_advection_eq_zero`.

## Formalization Notes

* In Section `sec:pseudo-spectral`, the dealiasing discussion for the quadratic product writes an
  inclusive mode bound $|\mathbf{k}| \le k_C$ together with $N = 3 k_C$ grid points per direction.
  With inclusive cutoff $|\mathbf{k}| \le k_C$, the boundary product mode $2 k_C$ satisfies
  $2 k_C \equiv -k_C \pmod{3 k_C}$ and aliases onto the retained mode $-k_C$ when $N = 3 k_C$
  (`pseudoSpectral_ne_fourierGalerkin_at_three_mul`). Exact dealiasing for
  $|\mathbf{k}| \le k_C$ holds under the strict inequality $3 k_C < N$
  (`pseudoSpectralProjSym_mul_eq_fourierProjSym`), which is satisfied by the concrete
  numerical choice $k_C = 85$ at $N = 256$ ($3 \cdot 85 = 255 < 256$).
-/

@[expose] public section

namespace Papers.arxiv_2311_09379

open scoped ComplexConjugate Interval

/-! ### 1. Continuous Fourier Modes, Transforms, and Spectral Projectors on $\mathbb{T}^2$ -/
/-- Planar Fourier basis mode $(x, v) \mapsto \exp(i (k_1 x + k_2 v))$ on $\mathbb{R}^2$. -/
noncomputable def planarFourierMode (k : ℤ × ℤ) (z : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2))

theorem planarFourierMode_def (k : ℤ × ℤ) (z : ℝ × ℝ) :
    planarFourierMode k z = Complex.exp (Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2)) := rfl
@[simp] theorem planarFourierMode_zero (z : ℝ × ℝ) : planarFourierMode (0, 0) z = 1 := by
  simp [planarFourierMode]

@[simp] theorem planarFourierMode_at_zero (k : ℤ × ℤ) : planarFourierMode k (0, 0) = 1 := by
  simp [planarFourierMode]
/-- Separability of a planar Fourier mode into 1D spatial and velocity exponential factors. -/
theorem planarFourierMode_eq_mul_exp (k : ℤ × ℤ) (x v : ℝ) :
    planarFourierMode k (x, v) =
      Complex.exp (Complex.I * (k.1 : ℂ) * x) * Complex.exp (Complex.I * (k.2 : ℂ) * v) := by
  rw [planarFourierMode, ← Complex.exp_add]; congr 1; ring
/-- Product of planar Fourier modes adds wavevectors. -/
theorem planarFourierMode_mul (k m : ℤ × ℤ) (z : ℝ × ℝ) :
    planarFourierMode k z * planarFourierMode m z = planarFourierMode (k + m) z := by
  simp only [planarFourierMode, ← Complex.exp_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
  congr 1; ring
/-- Complex conjugation of a planar Fourier mode negates its wavevector. -/
theorem star_planarFourierMode (k : ℤ × ℤ) (z : ℝ × ℝ) :
    star (planarFourierMode k z) = planarFourierMode (-k) z := by
  simp only [planarFourierMode, Complex.star_def, ← Complex.exp_conj, map_mul, map_add,
    Complex.conj_I, Complex.conj_ofReal, map_intCast, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  congr 1; ring

private lemma contDiff_planarFourierMode (k : ℤ × ℤ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planarFourierMode k) := by
  change ContDiff ℝ n (fun z : ℝ × ℝ ↦ Complex.exp (Complex.I *
    ((k.1 : ℂ) * Complex.ofRealCLM z.1 + (k.2 : ℂ) * Complex.ofRealCLM z.2)))
  fun_prop
/-- Normalized two-dimensional Fourier coefficient on $[0, 2\pi]^2$:
$\widehat{f}_{\mathbf{k}} = (2\pi)^{-2} \int_0^{2\pi}\int_0^{2\pi}
f(x, v) e^{-i \mathbf{k}\cdot(x,v)}\,\mathrm{d}v\,\mathrm{d}x$. -/
noncomputable def fourierCoeffTorus2D (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  (1 / (2 * Real.pi) ^ 2) * ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
    f (x, v) * Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * v))

theorem fourierCoeffTorus2D_def (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fourierCoeffTorus2D f k = (1 / (2 * Real.pi) ^ 2) *
      ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
        f (x, v) * Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * v)) := rfl
/-- Unnormalized one-dimensional Fourier transform on $[0, 2\pi]$:
$\mathcal{F}[\phi](k_x) = \int_0^{2\pi} \phi(x) e^{-i k_x x}\,\mathrm{d}x$. -/
noncomputable def fourierTransform1D (φ : ℝ → ℂ) (kx : ℤ) : ℂ :=
  ∫ x in 0..(2 * Real.pi), φ x * Complex.exp (-Complex.I * (kx : ℂ) * x)

theorem fourierTransform1D_def (φ : ℝ → ℂ) (kx : ℤ) :
    fourierTransform1D φ kx =
      ∫ x in 0..(2 * Real.pi), φ x * Complex.exp (-Complex.I * (kx : ℂ) * x) := rfl
/-- Unnormalized two-dimensional Fourier transform on $[0, 2\pi]^2$:
$\mathcal{F}[f](k_x, k_v) = \int_0^{2\pi}\int_0^{2\pi}
f(x, v) e^{-i (k_x x + k_v v)}\,\mathrm{d}v\,\mathrm{d}x$. -/
noncomputable def fourierTransform2D (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
    f (x, v) * Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * v))

theorem fourierTransform2D_def (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fourierTransform2D f k = ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
      f (x, v) * Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * v)) := rfl
/-- The normalized Fourier coefficient equals $(2\pi)^{-2}$ times the unnormalized 2D transform. -/
theorem fourierCoeffTorus2D_eq_fourierTransform2D (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fourierCoeffTorus2D f k = (1 / (2 * Real.pi) ^ 2) * fourierTransform2D f k := rfl
/-- Asymmetric Fourier projector on $[0, 2\pi]^2$ summing over $[-N/2, N/2)^2$. -/
noncomputable def fourierProjAsym (N : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑ k ∈ Finset.Ico (-(N : ℤ) / 2) ((N : ℤ) / 2) ×ˢ Finset.Ico (-(N : ℤ) / 2) ((N : ℤ) / 2),
    fourierCoeffTorus2D f k * planarFourierMode k z

theorem fourierProjAsym_def (N : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    fourierProjAsym N f z =
      ∑ k ∈ Finset.Ico (-(N : ℤ) / 2) ((N : ℤ) / 2) ×ˢ Finset.Ico (-(N : ℤ) / 2) ((N : ℤ) / 2),
        fourierCoeffTorus2D f k * planarFourierMode k z := rfl
/-- Symmetric cutoff Fourier projector on $[0, 2\pi]^2$ summing over $[-k_C, k_C]^2$. -/
noncomputable def fourierProjSym (kC : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ),
    fourierCoeffTorus2D f k * planarFourierMode k z

theorem fourierProjSym_def (kC : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    fourierProjSym kC f z =
      ∑ k ∈ Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ),
        fourierCoeffTorus2D f k * planarFourierMode k z := rfl
/-- Real-valued symmetric cutoff Fourier projector on $[0, 2\pi]^2$. -/
noncomputable def fourierProjSymReal (kC : ℕ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (fourierProjSym kC (fun p ↦ (f p : ℂ)) z).re

theorem fourierProjSymReal_def (kC : ℕ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    fourierProjSymReal kC f z = (fourierProjSym kC (fun p ↦ (f p : ℂ)) z).re := rfl
private abbrev symModeBox (kC : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ)

private lemma neg_mem_symModeBox_iff {kC : ℕ} {k : ℤ × ℤ} :
    -k ∈ symModeBox kC ↔ k ∈ symModeBox kC := by
  simp only [symModeBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg]; omega
/-- Fundamental 1D exponential orthogonality integral on $[0, 2\pi]$. -/
theorem integral_exp_I_int_mul (n : ℤ) :
    (∫ x in 0..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * x)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    set c : ℂ := Complex.I * (n : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]],
        HasDerivAt (fun y : ℝ ↦ Complex.exp (c * y) / c) (Complex.exp (c * x)) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (hd1.cexp).div_const c
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * x)) MeasureTheory.volume
        0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show c * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp [c]; push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]; simp
/-- Exact $L^2([0, 2\pi]^2)$ orthogonality of planar Fourier modes. -/
theorem integral_planarFourierMode_mul_star (k m : ℤ × ℤ) :
    (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
      planarFourierMode k (x, v) * star (planarFourierMode m (x, v))) =
      if k = m then ((2 * Real.pi) ^ 2 : ℂ) else 0 := by
  have hprod : ∀ x v : ℝ,
      planarFourierMode k (x, v) * star (planarFourierMode m (x, v)) =
        Complex.exp (Complex.I * (((k.1 - m.1 : ℤ) : ℂ) * x)) *
          Complex.exp (Complex.I * (((k.2 - m.2 : ℤ) : ℂ) * v)) := by
    intro x v
    rw [star_planarFourierMode, planarFourierMode_mul, planarFourierMode_eq_mul_exp]
    simp [sub_eq_add_neg, mul_assoc]
  simp_rw [hprod, ← mul_assoc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, integral_exp_I_int_mul]
  by_cases h1 : k.1 - m.1 = 0 <;> by_cases h2 : k.2 - m.2 = 0
  · have hkm : k = m := Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    simp [hkm, sq]
  · have hkm : k ≠ m := fun h ↦ h2 (by simp [h])
    simp [h2, hkm]
  · have hkm : k ≠ m := fun h ↦ h1 (by simp [h])
    simp [h1, hkm]
  · have hkm : k ≠ m := fun h ↦ h1 (by simp [h])
    simp [h1, hkm]
/-- Normalized Fourier coefficient of a single planar Fourier mode. -/
theorem fourierCoeffTorus2D_planarFourierMode (m k : ℤ × ℤ) :
    fourierCoeffTorus2D (planarFourierMode m) k = if m = k then 1 else 0 := by
  have hexp : ∀ x v : ℝ,
      Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * v)) =
        star (planarFourierMode k (x, v)) := fun x v ↦ by
    rw [star_planarFourierMode, planarFourierMode]
    congr 1; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
  simp_rw [fourierCoeffTorus2D, hexp, integral_planarFourierMode_mul_star]
  have hpi : (2 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  by_cases hmk : m = k
  · subst hmk; simp [hpi]
  · simp [hmk]

private lemma fourierCoeffTorus2D_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ × ℝ → ℂ)
    (hg : ∀ i ∈ S, Continuous (g i)) (k : ℤ × ℤ) :
    fourierCoeffTorus2D (fun z ↦ ∑ i ∈ S, g i z) k =
      ∑ i ∈ S, fourierCoeffTorus2D (g i) k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fourierCoeffTorus2D]
  | @insert a s ha ih =>
    have ha_cont : Continuous (g a) := hg a (Finset.mem_insert_self a s)
    have hs_cont : Continuous (fun z ↦ ∑ i ∈ s, g i z) :=
      continuous_finsetSum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    let kernel : ℝ × ℝ → ℂ := fun z ↦
      Complex.exp (-Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2))
    have hk_cont : Continuous kernel := by dsimp [kernel]; fun_prop
    have hint_v (h : ℝ × ℝ → ℂ) (hh : Continuous h) (x : ℝ) :
        IntervalIntegrable (fun v ↦ h (x, v) * kernel (x, v)) MeasureTheory.volume
          0 (2 * Real.pi) :=
      ((hh.mul hk_cont).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint_x (h : ℝ × ℝ → ℂ) (hh : Continuous h) :
        IntervalIntegrable (fun x ↦ ∫ v in 0..(2 * Real.pi), h (x, v) * kernel (x, v))
          MeasureTheory.volume 0 (2 * Real.pi) :=
      (contDiff_zero.mp
        ((contDiff_zero.mpr (hh.mul hk_cont)).parametric_intervalIntegral)).intervalIntegrable _ _
    simp only [Finset.sum_insert ha]
    rw [← ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]
    have hinner : ∀ x : ℝ,
        (∫ v in 0..(2 * Real.pi), (g a (x, v) + ∑ i ∈ s, g i (x, v)) * kernel (x, v)) =
          (∫ v in 0..(2 * Real.pi), g a (x, v) * kernel (x, v)) +
            ∫ v in 0..(2 * Real.pi), (∑ i ∈ s, g i (x, v)) * kernel (x, v) := fun x ↦ by
      simp_rw [add_mul]
      exact intervalIntegral.integral_add (hint_v _ ha_cont x) (hint_v _ hs_cont x)
    change (1 / (2 * ↑Real.pi) ^ 2) * (∫ x in 0..(2 * Real.pi),
      ∫ v in 0..(2 * Real.pi), (g a (x, v) + ∑ i ∈ s, g i (x, v)) * kernel (x, v)) =
      fourierCoeffTorus2D (g a) k + fourierCoeffTorus2D (fun z ↦ ∑ i ∈ s, g i z) k
    simp_rw [hinner]
    rw [intervalIntegral.integral_add (hint_x _ ha_cont) (hint_x _ hs_cont), mul_add]; rfl
/-- Coefficient extraction on any finite planar trigonometric polynomial. -/
theorem fourierCoeffTorus2D_sum_planarFourierMode (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ)
    (k : ℤ × ℤ) :
    fourierCoeffTorus2D (fun z ↦ ∑ m ∈ S, c m * planarFourierMode m z) k =
      if k ∈ S then c k else 0 := by
  have hcont : ∀ m ∈ S, Continuous (fun z ↦ c m * planarFourierMode m z) := fun m _ ↦
    continuous_const.mul (contDiff_planarFourierMode m (n := 0)).continuous
  rw [fourierCoeffTorus2D_finset_sum S (fun m z ↦ c m * planarFourierMode m z) hcont]
  have hterm : ∀ m : ℤ × ℤ, fourierCoeffTorus2D (fun z ↦ c m * planarFourierMode m z) k =
      c m * fourierCoeffTorus2D (planarFourierMode m) k := fun m ↦ by
    unfold fourierCoeffTorus2D; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
  simp_rw [hterm, fourierCoeffTorus2D_planarFourierMode, mul_ite, mul_one, mul_zero]; simp
/-- Symmetric cutoff Fourier projector is idempotent on $\mathbb{R}^2 \to \mathbb{C}$. -/
theorem fourierProjSym_idem (kC : ℕ) (f : ℝ × ℝ → ℂ) :
    fourierProjSym kC (fourierProjSym kC f) = fourierProjSym kC f := by
  ext z; unfold fourierProjSym
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fourierCoeffTorus2D_sum_planarFourierMode]; simp [hk]
/-- The asymmetric Fourier projector is idempotent on all functions $\mathbb{R}^2 \to \mathbb{C}$.
-/
theorem fourierProjAsym_idem (N : ℕ) (f : ℝ × ℝ → ℂ) :
    fourierProjAsym N (fourierProjAsym N f) = fourierProjAsym N f := by
  ext z; unfold fourierProjAsym
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fourierCoeffTorus2D_sum_planarFourierMode]; simp [hk]
/-- Conjugation symmetry $\overline{\widehat{f}_{\mathbf{k}}} = \widehat{f}_{-\mathbf{k}}$ for
real-valued functions on $\mathbb{R}^2$. -/
theorem conj_fourierCoeffTorus2D_of_im_eq_zero {f : ℝ × ℝ → ℂ} (hf : ∀ z, (f z).im = 0)
    (k : ℤ × ℤ) :
    conj (fourierCoeffTorus2D f k) = fourierCoeffTorus2D f (-k) := by
  unfold fourierCoeffTorus2D
  rw [map_mul, ← intervalIntegral.intervalIntegral_conj]
  simp_rw [← intervalIntegral.intervalIntegral_conj, map_mul,
    Complex.conj_eq_iff_im.mpr (hf _), ← Complex.exp_conj]
  congr 1
  · simp [map_pow, map_ofNat]
  · refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun v _ ↦ ?_
    congr 2
    simp only [map_mul, map_neg, map_add, Complex.conj_I, Complex.conj_ofReal, map_intCast,
      Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

/-- Reality preservation: if $f$ has zero imaginary part everywhere, then so does its symmetric
Fourier projection $P_{k_C} f$. -/
theorem fourierProjSym_im_eq_zero (kC : ℕ) {f : ℝ × ℝ → ℂ} (hf : ∀ z, (f z).im = 0)
    (z : ℝ × ℝ) :
    (fourierProjSym kC f z).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change conj (∑ k ∈ symModeBox kC, fourierCoeffTorus2D f k * planarFourierMode k z) =
    ∑ k ∈ symModeBox kC, fourierCoeffTorus2D f k * planarFourierMode k z
  rw [map_sum]
  simp_rw [map_mul, conj_fourierCoeffTorus2D_of_im_eq_zero hf, ← Complex.star_def,
    star_planarFourierMode]
  exact Finset.sum_equiv (Equiv.neg (ℤ × ℤ)) (fun _ ↦ neg_mem_symModeBox_iff.symm) fun _ _ ↦ rfl

/-- Casting `fourierProjSymReal` back to `ℂ` agrees identically with `fourierProjSym`. -/
@[simp]
theorem coe_fourierProjSymReal (kC : ℕ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    (fourierProjSymReal kC f z : ℂ) = fourierProjSym kC (fun p ↦ (f p : ℂ)) z :=
  Complex.ext rfl (fourierProjSym_im_eq_zero kC (fun _ ↦ Complex.ofReal_im _) z).symm

/-- The real-valued symmetric cutoff Fourier projector is idempotent. -/
theorem fourierProjSymReal_idem (kC : ℕ) (f : ℝ × ℝ → ℝ) :
    fourierProjSymReal kC (fourierProjSymReal kC f) = fourierProjSymReal kC f := by
  ext z; apply Complex.ofReal_injective
  rw [coe_fourierProjSymReal, coe_fourierProjSymReal,
    show (fun p ↦ (fourierProjSymReal kC f p : ℂ)) =
      fourierProjSym kC (fun p ↦ (f p : ℂ)) from funext (coe_fourierProjSymReal kC f),
    fourierProjSym_idem]

private lemma integral_fourierProjSym_mul_eq_sum (kC : ℕ) {f g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
      fourierProjSym kC f (x, v) * g (x, v)) = ((2 * Real.pi) ^ 2 : ℂ) *
        ∑ k ∈ symModeBox kC, fourierCoeffTorus2D f k * fourierCoeffTorus2D g (-k) := by
  have hterm_cont (k : ℤ × ℤ) :
      Continuous (fun z : ℝ × ℝ ↦ fourierCoeffTorus2D f k * planarFourierMode k z * g z) :=
    (continuous_const.mul (contDiff_planarFourierMode k (n := 0)).continuous).mul hg
  have hinner : ∀ x : ℝ, (∫ v in 0..(2 * Real.pi), fourierProjSym kC f (x, v) * g (x, v)) =
      ∑ k ∈ symModeBox kC, ∫ v in 0..(2 * Real.pi),
        fourierCoeffTorus2D f k * planarFourierMode k (x, v) * g (x, v) := fun x ↦ by
    change (∫ v in 0..(2 * Real.pi),
      (∑ k ∈ symModeBox kC, fourierCoeffTorus2D f k * planarFourierMode k (x, v)) * g (x, v)) = _
    simp_rw [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum fun k _ ↦
      ((hterm_cont k).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : ∀ x v : ℝ, fourierCoeffTorus2D f k * planarFourierMode k (x, v) * g (x, v) =
        fourierCoeffTorus2D f k * (g (x, v) *
          Complex.exp (-Complex.I * (((-k).1 : ℂ) * x + ((-k).2 : ℂ) * v))) := fun x v ↦ by
      rw [planarFourierMode]; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring_nf
    simp_rw [hexp, intervalIntegral.integral_const_mul]; unfold fourierCoeffTorus2D
    have hpi : (2 * (Real.pi : ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    set I_g : ℂ := ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
      g (x, v) * Complex.exp (-Complex.I * (((-k).1 : ℂ) * x + ((-k).2 : ℂ) * v))
    calc fourierCoeffTorus2D f k * I_g = ((2 * (Real.pi : ℂ)) ^ 2 *
          (1 / (2 * (Real.pi : ℂ)) ^ 2)) * (fourierCoeffTorus2D f k * I_g) := by
            rw [mul_one_div_cancel hpi, one_mul]
      _ = ((2 * (Real.pi : ℂ)) ^ 2) *
            (fourierCoeffTorus2D f k * ((1 / (2 * (Real.pi : ℂ)) ^ 2) * I_g)) := by ring
  · intro k _
    exact (contDiff_zero.mp
      ((contDiff_zero.mpr (hterm_cont k)).parametric_intervalIntegral)).intervalIntegrable _ _

/-- Self-adjointness of `fourierProjSymReal` with respect to the $L^2([0, 2\pi]^2)$ inner
product. -/
theorem integral_fourierProjSymReal_mul_eq (kC : ℕ) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
      fourierProjSymReal kC f (x, v) * g (x, v)) =
      ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
        f (x, v) * fourierProjSymReal kC g (x, v) := by
  apply Complex.ofReal_injective
  simp_rw [← intervalIntegral.integral_ofReal, Complex.ofReal_mul, coe_fourierProjSymReal]
  have hfc : Continuous (fun p : ℝ × ℝ ↦ (f p : ℂ)) := Complex.continuous_ofReal.comp hf
  have hgc : Continuous (fun p : ℝ × ℝ ↦ (g p : ℂ)) := Complex.continuous_ofReal.comp hg
  have hcomm : ∀ x v : ℝ, (f (x, v) : ℂ) * fourierProjSym kC (fun p ↦ (g p : ℂ)) (x, v) =
      fourierProjSym kC (fun p ↦ (g p : ℂ)) (x, v) * (f (x, v) : ℂ) := fun _ _ ↦ mul_comm _ _
  simp_rw [hcomm]
  rw [integral_fourierProjSym_mul_eq_sum kC hgc, integral_fourierProjSym_mul_eq_sum kC hfc]
  congr 1
  refine Finset.sum_equiv (Equiv.neg (ℤ × ℤ)) (fun _ ↦ neg_mem_symModeBox_iff.symm) fun k _ ↦ ?_
  simp [mul_comm]

/-! ### 2. Fourier--Poisson Equation on $\mathbb{T}$ and $\mathbb{T}^2$ -/

/-- Marginal identity: the 1D Fourier transform of $\int_0^{2\pi} f(x, v)\,\mathrm{d}v$ equals
the 2D Fourier transform evaluated at $(k_x, 0)$. -/
theorem fourierTransform1D_marginal_eq_fourierTransform2D (f : ℝ × ℝ → ℂ) (kx : ℤ) :
    fourierTransform1D (fun x ↦ ∫ v in 0..(2 * Real.pi), f (x, v)) kx =
      fourierTransform2D f (kx, 0) := by
  unfold fourierTransform1D fourierTransform2D
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← intervalIntegral.integral_mul_const]; simp [mul_assoc]

/-- First-derivative symbol of the 1D Fourier transform for $2\pi$-periodic $C^1$ complex
profiles. -/
theorem fourierTransform1D_deriv_eq {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hper : Function.Periodic φ (2 * Real.pi)) (kx : ℤ) :
    fourierTransform1D (deriv φ) kx = Complex.I * (kx : ℂ) * fourierTransform1D φ kx := by
  unfold fourierTransform1D
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (kx : ℂ) * x)
  have he_deriv : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]],
      HasDerivAt e (e x * (-Complex.I * (kx : ℂ))) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ (-Complex.I * (kx : ℂ)) * (y : ℂ))
        (-Complex.I * (kx : ℂ)) x := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (kx : ℂ))
    simpa [e, mul_assoc] using hd1.cexp
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasDerivAt) he_deriv
    (hφ.continuous_deriv_one.intervalIntegrable _ _)
    ((by dsimp [e]; fun_prop : Continuous fun x ↦ e x * (-Complex.I * (kx : ℂ))).intervalIntegrable
      _ _)
  have he2pi : e (2 * Real.pi) = e 0 := by
    dsimp [e]; rw [show -Complex.I * (kx : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      ((-kx : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]; simp
  rw [show φ (2 * Real.pi) = φ 0 by simpa using hper 0, he2pi, sub_self] at hibp
  rw [intervalIntegral.integral_add (f := fun x ↦ deriv φ x * e x)
    (g := fun x ↦ φ x * (e x * (-Complex.I * (kx : ℂ))))
    ((hφ.continuous_deriv_one.mul (by dsimp [e]; fun_prop)).intervalIntegrable _ _)
    ((hφ.continuous.mul (by dsimp [e]; fun_prop)).intervalIntegrable _ _)] at hibp
  have hpull : (∫ x in 0..(2 * Real.pi), φ x * (e x * (-Complex.I * (kx : ℂ)))) =
      -(Complex.I * (kx : ℂ) * ∫ x in 0..(2 * Real.pi), φ x * e x) := by
    rw [show (fun x ↦ φ x * (e x * (-Complex.I * (kx : ℂ)))) =
        fun x ↦ (-Complex.I * (kx : ℂ)) * (φ x * e x) by ext x; ring,
      intervalIntegral.integral_const_mul]; ring
  rw [hpull] at hibp
  change (∫ x in 0..(2 * Real.pi), deriv φ x * e x) =
    Complex.I * (kx : ℂ) * ∫ x in 0..(2 * Real.pi), φ x * e x
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hibp)

/-- Second-derivative symbol of the 1D Fourier transform for $2\pi$-periodic $C^2$ real potentials:
$\mathcal{F}[\partial_{xx}\phi](k_x) = -k_x^2 \mathcal{F}[\phi](k_x)$. -/
theorem fourierTransform1D_deriv_deriv_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : Function.Periodic φ (2 * Real.pi)) (kx : ℤ) :
    fourierTransform1D (fun x ↦ ((deriv (deriv φ) x : ℝ) : ℂ)) kx =
      -((kx : ℂ) ^ 2) * fourierTransform1D (fun x ↦ (φ x : ℂ)) kx := by
  have hφ1 : ContDiff ℝ (1 : ℕ) (deriv φ) := ContDiff.deriv' (n := 1) (f := φ) hφ
  have hcoe_φ : ContDiff ℝ 1 (fun x ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))
  have hcoe_φ' : ContDiff ℝ 1 (fun x ↦ ((deriv φ x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ1
  have hderiv_coe : ∀ g : ℝ → ℝ, Differentiable ℝ g →
      deriv (fun x ↦ (g x : ℂ)) = fun x ↦ ((deriv g x : ℝ) : ℂ) := fun g hg ↦ by
    ext x
    have hcomp : HasDerivAt (fun y : ℝ ↦ (g y : ℂ)) (((deriv g x : ℝ) : ℂ)) x := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one,
        Complex.real_smul, mul_one] using Complex.ofRealCLM.hasDerivAt.scomp x (hg x).hasDerivAt
    exact hcomp.deriv
  rw [← hderiv_coe (deriv φ) (hφ1.differentiable one_ne_zero),
    fourierTransform1D_deriv_eq hcoe_φ' (fun x ↦ by simp [hper.deriv x]) kx,
    ← hderiv_coe φ ((hφ.of_le (by norm_num)).differentiable one_ne_zero),
    fourierTransform1D_deriv_eq hcoe_φ (fun x ↦ by simp [hper x]) kx]
  ring_nf; rw [Complex.I_sq]; ring

/-- Fourier--Poisson inversion theorem on $\mathbb{T}$: if $\phi \in C^2(\mathbb{R})$ is
$2\pi$-periodic, $f \in C(\mathbb{R}^2)$, and
$\partial_{xx}\phi + 1 - l \int_0^{2\pi} f\,\mathrm{d}v = 0$, then for every nonzero mode
$k_x \ne 0$,
$\hat{\phi}(k_x) = k_x^{-2}(\mathcal{F}[1](k_x) - l \hat{f}(k_x, 0))
  = -(l / k_x^2)\hat{f}(k_x, 0)$. -/
theorem fourierTransform1D_poisson_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : Function.Periodic φ (2 * Real.pi)) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {l : ℝ}
    (hpoisson : ∀ x, deriv (deriv φ) x + 1 - l * (∫ v in 0..(2 * Real.pi), f (x, v)) = 0)
    {kx : ℤ} (hkx : kx ≠ 0) :
    fourierTransform1D (fun x ↦ (φ x : ℂ)) kx =
        (1 / (kx : ℂ) ^ 2) * (fourierTransform1D (fun _ ↦ 1) kx -
          (l : ℂ) * fourierTransform2D (fun p ↦ (f p : ℂ)) (kx, 0)) ∧
      fourierTransform1D (fun x ↦ (φ x : ℂ)) kx =
        -((l : ℂ) / (kx : ℂ) ^ 2) * fourierTransform2D (fun p ↦ (f p : ℂ)) (kx, 0) := by
  have hpoint : ∀ x : ℝ, ((deriv (deriv φ) x : ℝ) : ℂ) =
      -((1 : ℂ) - (l : ℂ) * ∫ v in 0..(2 * Real.pi), (f (x, v) : ℂ)) := fun x ↦ by
    have hx := congrArg Complex.ofReal (hpoisson x)
    simp only [Complex.ofReal_zero, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul] at hx
    rw [← intervalIntegral.integral_ofReal] at hx; linear_combination hx
  have hlhs := fourierTransform1D_deriv_deriv_eq hφ hper kx
  rw [show (fun x ↦ ((deriv (deriv φ) x : ℝ) : ℂ)) =
      fun x ↦ -((1 : ℂ) - (l : ℂ) * ∫ v in 0..(2 * Real.pi), (f (x, v) : ℂ)) from
      funext hpoint] at hlhs
  let M : ℝ → ℂ := fun x ↦ ∫ v in 0..(2 * Real.pi), (f (x, v) : ℂ)
  have hM_cont : Continuous M := contDiff_zero.mp
    ((contDiff_zero.mpr (Complex.continuous_ofReal.comp hf)).parametric_intervalIntegral)
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (kx : ℂ) * x)
  have he_cont : Continuous e := by dsimp [e]; fun_prop
  have hrhs_split : fourierTransform1D (fun x ↦ -((1 : ℂ) - (l : ℂ) * M x)) kx =
      -(fourierTransform1D (fun _ ↦ 1) kx - (l : ℂ) * fourierTransform1D M kx) := by
    unfold fourierTransform1D
    change (∫ x in 0..(2 * Real.pi), -((1 : ℂ) - (l : ℂ) * M x) * e x) =
      -((∫ x in 0..(2 * Real.pi), (1 : ℂ) * e x) - (l : ℂ) * ∫ x in 0..(2 * Real.pi), M x * e x)
    simp_rw [neg_mul, intervalIntegral.integral_neg, sub_mul]; congr 1
    rw [intervalIntegral.integral_sub (f := fun x ↦ (1 : ℂ) * e x)
      (g := fun x ↦ (l : ℂ) * M x * e x) ((continuous_const.mul he_cont).intervalIntegrable _ _)
      (((continuous_const.mul hM_cont).mul he_cont).intervalIntegrable _ _)]
    congr 1; simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul (l : ℂ) _
  rw [hrhs_split, fourierTransform1D_marginal_eq_fourierTransform2D (fun p ↦ (f p : ℂ)) kx] at hlhs
  have hkx2 : (kx : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hkx)
  have heq1 : fourierTransform1D (fun x ↦ (φ x : ℂ)) kx =
      (1 / (kx : ℂ) ^ 2) * (fourierTransform1D (fun _ ↦ 1) kx -
        (l : ℂ) * fourierTransform2D (fun p ↦ (f p : ℂ)) (kx, 0)) := by
    have hmul : (kx : ℂ) ^ 2 * fourierTransform1D (fun x ↦ (φ x : ℂ)) kx =
        fourierTransform1D (fun _ ↦ 1) kx -
          (l : ℂ) * fourierTransform2D (fun p ↦ (f p : ℂ)) (kx, 0) := by linear_combination hlhs
    rw [← hmul, ← mul_assoc, one_div_mul_cancel hkx2, one_mul]
  have hft1 : fourierTransform1D (fun _ ↦ 1) kx = 0 := by
    unfold fourierTransform1D
    rw [show (fun x : ℝ ↦ (1 : ℂ) * Complex.exp (-Complex.I * (kx : ℂ) * x)) =
        fun x : ℝ ↦ Complex.exp (Complex.I * ((-kx : ℤ) : ℂ) * x) by
        ext x; simp only [Int.cast_neg, one_mul]; ring_nf, integral_exp_I_int_mul]; simp [hkx]
  refine ⟨heq1, ?_⟩; rw [heq1, hft1, zero_sub]; ring

/-! ### 3. Discrete Pseudo-Spectral Transform & Orszag 2/3-Rule Dealiasing Equivalence -/

/-- Equidistant periodic grid nodes $x_j = 2\pi j / N$ on $[0, 2\pi)$ for `j : Fin N`. -/
noncomputable def torusGridNode (N : ℕ) (j : Fin N) : ℝ :=
  2 * Real.pi * (j : ℝ) / N

theorem torusGridNode_def (N : ℕ) (j : Fin N) :
    torusGridNode N j = 2 * Real.pi * (j : ℝ) / N := rfl

/-- Discrete 2D Fourier coefficient on the $N \times N$ equidistant torus grid. -/
noncomputable def dftCoeff2D (N : ℕ) (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) : ℂ :=
  (1 / (N : ℂ) ^ 2) *
    ∑ j : Fin N, ∑ m : Fin N,
      f (torusGridNode N j, torusGridNode N m) *
        Complex.exp (-Complex.I * ((k.1 : ℂ) * torusGridNode N j + (k.2 : ℂ) * torusGridNode N m))

theorem dftCoeff2D_def (N : ℕ) (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    dftCoeff2D N f k =
      (1 / (N : ℂ) ^ 2) *
        ∑ j : Fin N, ∑ m : Fin N,
          f (torusGridNode N j, torusGridNode N m) *
            Complex.exp
              (-Complex.I * ((k.1 : ℂ) * torusGridNode N j + (k.2 : ℂ) * torusGridNode N m)) := rfl

/-- Discrete pseudo-spectral projector with symmetric cutoff $[-k_C, k_C]^2$ on the $N \times N$
grid. -/
noncomputable def pseudoSpectralProjSym (N kC : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ),
    dftCoeff2D N f k * planarFourierMode k z

theorem pseudoSpectralProjSym_def (N kC : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    pseudoSpectralProjSym N kC f z =
      ∑ k ∈ Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ),
        dftCoeff2D N f k * planarFourierMode k z := rfl

/-- Discrete 1D root-of-unity orthogonality sum on `Fin N`:
$(1 / N) \sum_{j = 0}^{N - 1} e^{i m x_j} = \mathbf{1}_{N \mid m}$ for $0 < N$. -/
theorem dft_root_of_unity_sum {N : ℕ} (hN : 0 < N) (m : ℤ) :
    (1 / (N : ℂ)) * ∑ j : Fin N, Complex.exp (Complex.I * (m : ℂ) * torusGridNode N j) =
      if (N : ℤ) ∣ m then 1 else 0 := by
  let ω : ℂ := Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi / N))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I * (m : ℂ) * torusGridNode N j) = ω ^ (j : ℕ) := fun j ↦ by
    rw [torusGridNode, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) N]
  have hω_one_iff : ω = 1 ↔ (N : ℤ) ∣ m := by
    dsimp [ω]; rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨q, hq⟩
      have hre : (m : ℂ) * (2 * Real.pi / N) = (q : ℂ) * (2 * Real.pi) := by
        apply mul_left_cancel₀ Complex.I_ne_zero
        calc Complex.I * ((m : ℂ) * (2 * Real.pi / N)) = (q : ℂ) * (2 * Real.pi * Complex.I) := by
              simpa [mul_assoc] using hq
          _ = Complex.I * ((q : ℂ) * (2 * Real.pi)) := by ring
      have hreal : (m : ℝ) * (2 * Real.pi / N) = (q : ℝ) * (2 * Real.pi) := by
        have hre_z := congrArg Complex.re hre
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have h2re : (2 : ℂ).re = 2 := by rfl
        simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
          Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
          Complex.natCast_im, mul_zero, Complex.normSq_natCast, h2re, zero_div, add_zero] at hre_z
        have hmul_div : 2 * Real.pi * (N : ℝ) / ((N : ℝ) * N) = 2 * Real.pi / N := by
          field_simp [hN_pos.ne']
        rwa [hmul_div] at hre_z
      have hmq : (m : ℝ) / N = (q : ℝ) := mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        (by calc (m : ℝ) / N * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi / N) := by ring
              _ = (q : ℝ) * (2 * Real.pi) := hreal)
      have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hmqZ : (m : ℝ) = ((N : ℤ) * q : ℤ) := by
        push_cast; linarith [(div_eq_iff hN_real).mp hmq]
      exact ⟨q, by exact_mod_cast hmqZ⟩
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      push_cast
      field_simp [hN0]
  by_cases hdiv : (N : ℤ) ∣ m
  · simp [hdiv, hω_one_iff.mpr hdiv, hN0]
  · have hω1 : ω ≠ 1 := fun h ↦ hdiv (hω_one_iff.mp h)
    have hωN : ω ^ N = 1 := by
      dsimp [ω]
      have hexp : (N : ℂ) * (Complex.I * (m : ℂ) * (2 * Real.pi / N)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0]
      rw [← Complex.exp_nat_mul, hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω1, hωN, sub_self, zero_div, mul_zero]; simp [hdiv]

/-- Discrete 2D orthogonality of planar Fourier modes on the $N \times N$ grid:
$(1 / N^2) \sum_{j,m} e^{i p \cdot (x_j, v_m)} e^{-i k \cdot (x_j, v_m)}$ detects aliasing
modulo $N$ in each component. -/
theorem dftCoeff2D_planarFourierMode {N : ℕ} (hN : 0 < N) (p k : ℤ × ℤ) :
    dftCoeff2D N (planarFourierMode p) k =
      if (N : ℤ) ∣ p.1 - k.1 ∧ (N : ℤ) ∣ p.2 - k.2 then 1 else 0 := by
  unfold dftCoeff2D
  have hterm : ∀ j m : Fin N,
      planarFourierMode p (torusGridNode N j, torusGridNode N m) *
          Complex.exp (-Complex.I * ((k.1 : ℂ) * torusGridNode N j +
            (k.2 : ℂ) * torusGridNode N m)) =
        Complex.exp (Complex.I * ((p.1 - k.1 : ℤ) : ℂ) * torusGridNode N j) *
          Complex.exp (Complex.I * ((p.2 - k.2 : ℤ) : ℂ) * torusGridNode N m) := fun j m ↦ by
    rw [planarFourierMode, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (1 / (N : ℂ) ^ 2) * ((∑ j : Fin N,
      Complex.exp (Complex.I * ((p.1 - k.1 : ℤ) : ℂ) * torusGridNode N j)) *
        ∑ m : Fin N, Complex.exp (Complex.I * ((p.2 - k.2 : ℤ) : ℂ) * torusGridNode N m)) =
      ((1 / (N : ℂ)) * ∑ j : Fin N,
        Complex.exp (Complex.I * ((p.1 - k.1 : ℤ) : ℂ) * torusGridNode N j)) *
        ((1 / (N : ℂ)) * ∑ m : Fin N,
          Complex.exp (Complex.I * ((p.2 - k.2 : ℤ) : ℂ) * torusGridNode N m)) by ring,
    dft_root_of_unity_sum hN (p.1 - k.1), dft_root_of_unity_sum hN (p.2 - k.2)]
  split_ifs <;> simp_all

/-- Finite-sum linearity of `dftCoeff2D`. -/
theorem dftCoeff2D_finset_sum {ι : Type*} (N : ℕ) (S : Finset ι) (g : ι → ℝ × ℝ → ℂ)
    (k : ℤ × ℤ) :
    dftCoeff2D N (fun z ↦ ∑ i ∈ S, g i z) k = ∑ i ∈ S, dftCoeff2D N (g i) k := by
  unfold dftCoeff2D; simp_rw [Finset.sum_mul]
  have hswap : ∀ j : Fin N,
      (∑ m : Fin N, ∑ i ∈ S, g i (torusGridNode N j, torusGridNode N m) *
          Complex.exp (-Complex.I * ((k.1 : ℂ) * torusGridNode N j +
            (k.2 : ℂ) * torusGridNode N m))) =
        ∑ i ∈ S, ∑ m : Fin N, g i (torusGridNode N j, torusGridNode N m) *
          Complex.exp (-Complex.I * ((k.1 : ℂ) * torusGridNode N j +
            (k.2 : ℂ) * torusGridNode N m)) := fun j ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N))) (t := S), Finset.mul_sum]

/-- Sharp repaired Orszag 2/3-rule dealiasing theorem: whenever $3 k_C < N$, the discrete
pseudo-spectral projector `pseudoSpectralProjSym N kC` agrees identically with the continuous
Fourier--Galerkin projector `fourierProjSym kC` on the product $F \cdot G$ of any two
trigonometric polynomials supported in $[-k_C, k_C]^2$. -/
theorem pseudoSpectralProjSym_mul_eq_fourierProjSym {N kC : ℕ} (hN : 3 * kC < N)
    (cF cG : ℤ × ℤ → ℂ) :
    pseudoSpectralProjSym N kC
        (fun z ↦
          (∑ p ∈ Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ),
            cF p * planarFourierMode p z) *
          (∑ q ∈ Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ),
            cG q * planarFourierMode q z)) =
      fourierProjSym kC
        (fun z ↦
          (∑ p ∈ Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ),
            cF p * planarFourierMode p z) *
          (∑ q ∈ Finset.Icc (-(kC : ℤ)) (kC : ℤ) ×ˢ Finset.Icc (-(kC : ℤ)) (kC : ℤ),
            cG q * planarFourierMode q z)) := by
  let B : Finset (ℤ × ℤ) := symModeBox kC
  let B2 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := B ×ˢ B
  have hprod_eq :
      (fun z : ℝ × ℝ ↦
        (∑ p ∈ B, cF p * planarFourierMode p z) * (∑ q ∈ B, cG q * planarFourierMode q z)) =
        fun z : ℝ × ℝ ↦ ∑ pq ∈ B2, (cF pq.1 * cG pq.2) * planarFourierMode (pq.1 + pq.2) z := by
    ext z; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun pq _ ↦ ?_; rw [← planarFourierMode_mul]; ring
  ext z; unfold pseudoSpectralProjSym fourierProjSym
  refine Finset.sum_congr rfl fun k hk ↦ ?_; congr 1
  rw [hprod_eq, dftCoeff2D_finset_sum]
  have hcont_pq : ∀ pq ∈ B2,
      Continuous (fun z ↦ cF pq.1 * cG pq.2 * planarFourierMode (pq.1 + pq.2) z) := fun pq _ ↦
    continuous_const.mul (contDiff_planarFourierMode (pq.1 + pq.2) (n := 0)).continuous
  rw [fourierCoeffTorus2D_finset_sum B2
    (fun pq z ↦ cF pq.1 * cG pq.2 * planarFourierMode (pq.1 + pq.2) z) hcont_pq]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hconst_dft : ∀ (a : ℂ) (m : ℤ × ℤ), dftCoeff2D N (fun z ↦ a * planarFourierMode m z) k =
      a * dftCoeff2D N (planarFourierMode m) k := fun a m ↦ by
    unfold dftCoeff2D; simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  have hconst_cont : ∀ (a : ℂ) (m : ℤ × ℤ),
      fourierCoeffTorus2D (fun z ↦ a * planarFourierMode m z) k =
        a * fourierCoeffTorus2D (planarFourierMode m) k := fun a m ↦ by
    unfold fourierCoeffTorus2D; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
  rw [hconst_dft, hconst_cont, dftCoeff2D_planarFourierMode (by omega) (pq.1 + pq.2) k,
    fourierCoeffTorus2D_planarFourierMode]
  have hpq_mem := Finset.mem_product.mp hpq
  have hk1 := Finset.mem_Icc.mp (Finset.mem_product.mp hk).1
  have hk2 := Finset.mem_Icc.mp (Finset.mem_product.mp hk).2
  have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hpq_mem.1).1
  have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hpq_mem.1).2
  have hq1 := Finset.mem_Icc.mp (Finset.mem_product.mp hpq_mem.2).1
  have hq2 := Finset.mem_Icc.mp (Finset.mem_product.mp hpq_mem.2).2
  have hdiv_small : ∀ d : ℤ, -(N : ℤ) < d → d < N → ((N : ℤ) ∣ d ↔ d = 0) := by
    intro d hlo hhi; refine ⟨?_, fun h ↦ h ▸ dvd_zero _⟩; rintro ⟨r, hr⟩
    have hr0 : r = 0 := by
      by_contra hrne
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · have : (N : ℤ) * r ≤ -N := by nlinarith
        omega
      · have : (N : ℤ) ≤ (N : ℤ) * r := by nlinarith
        omega
    subst hr0; simpa using hr
  have heqv : ((N : ℤ) ∣ (pq.1 + pq.2).1 - k.1 ∧ (N : ℤ) ∣ (pq.1 + pq.2).2 - k.2) ↔
      pq.1 + pq.2 = k := by
    rw [hdiv_small _ (by simp only [Prod.fst_add]; omega) (by simp only [Prod.fst_add]; omega),
      hdiv_small _ (by simp only [Prod.snd_add]; omega) (by simp only [Prod.snd_add]; omega),
      sub_eq_zero, sub_eq_zero, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add] at heqv ⊢
  rw [if_congr heqv rfl rfl]

private lemma hasDerivAt_const_add_mul_cos (a b α β : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a + b * Real.cos (α * y + β)) (-b * α * Real.sin (α * x + β)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ α * y + β) α x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
      simpa only [id, mul_one] using (hasDerivAt_id x).const_mul α
    simpa using h1.add_const β
  have hcos := ((Real.hasDerivAt_cos (α * x + β)).comp x hlin).const_mul b
  have hfull := hcos.const_add a
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_apply]
  · ring

private lemma complex_ofReal_cos_eq (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) := by
  rw [Complex.ofReal_cos, Complex.cos, mul_comm (θ : ℂ) Complex.I,
    show -(θ : ℂ) * Complex.I = -Complex.I * θ by ring]
  ring

private lemma complex_ofReal_sin_eq (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin, mul_comm (θ : ℂ) Complex.I,
    show -(θ : ℂ) * Complex.I = -Complex.I * θ by ring]
  field_simp [Complex.I_ne_zero]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc Complex.I ^ 2 * (Complex.exp (-(Complex.I * ↑θ)) - Complex.exp (Complex.I * ↑θ))
      = (-1) * (Complex.exp (-(Complex.I * ↑θ)) - Complex.exp (Complex.I * ↑θ)) := by rw [hI]
    _ = Complex.exp (Complex.I * ↑θ) - Complex.exp (-(Complex.I * ↑θ)) := by ring

private lemma sum_symModeBox_one (g : ℤ × ℤ → ℂ) :
    ∑ k ∈ symModeBox 1, g k =
      g (-1, -1) + g (-1, 0) + g (-1, 1) + g (0, -1) + g (0, 0) +
        g (0, 1) + g (1, -1) + g (1, 0) + g (1, 1) := by
  have hbox : symModeBox 1 =
      {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} := by
    decide
  rw [hbox]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma fourierProjSymReal_eq_of_eq_sum {kC : ℕ} {f : ℝ × ℝ → ℝ} {c : ℤ × ℤ → ℂ}
    (hf : (fun z ↦ (f z : ℂ)) = fun z ↦ ∑ k ∈ symModeBox kC, c k * planarFourierMode k z) :
    fourierProjSymReal kC f = f := by
  ext z; apply Complex.ofReal_injective; rw [coe_fourierProjSymReal]; unfold fourierProjSym
  change (∑ k ∈ symModeBox kC, fourierCoeffTorus2D (fun w ↦ (f w : ℂ)) k * planarFourierMode k z) =
    (f z : ℂ)
  rw [hf]
  have hcoeff : ∀ k ∈ symModeBox kC,
      fourierCoeffTorus2D (fun w ↦ ∑ m ∈ symModeBox kC, c m * planarFourierMode m w) k = c k :=
    fun k hk ↦ by rw [fourierCoeffTorus2D_sum_planarFourierMode]; simp [hk]
  have hsum_eq :
      (∑ k ∈ symModeBox kC,
          fourierCoeffTorus2D (fun w ↦ ∑ m ∈ symModeBox kC, c m * planarFourierMode m w) k *
            planarFourierMode k z) =
        ∑ k ∈ symModeBox kC, c k * planarFourierMode k z :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]
  exact hsum_eq.trans (congrFun hf z).symm

/-- Explicit smooth positive counterexample showing that the boundary condition $N = 3 k_C$ with
inclusive $|\mathbf{k}| \le k_C$ fails dealiasing: for $k_C = 1$, $N = 3$,
$f_N(x, v) = 1 + \frac{1}{4}\cos x + \frac{1}{4}\cos(x + v)$ is strictly positive in
$\mathrm{ran}(P_{1})$ and $u_N(x, v) = (0, \frac{1}{4}\sin x)$ comes from
$\phi_N(x) = -\frac{1}{4}\cos x$ solving Poisson with $l = 1/(2\pi)$, yet the discrete and
continuous $(-1, 1)$-modes of $u_N \cdot \nabla f_N$ differ because $2 \equiv -1 \pmod 3$. -/
theorem pseudoSpectral_ne_fourierGalerkin_at_three_mul :
    let fN : ℝ × ℝ → ℝ := fun z ↦ 1 + (1 / 4) * Real.cos z.1 + (1 / 4) * Real.cos (z.1 + z.2)
    let φN : ℝ → ℝ := fun x ↦ -(1 / 4) * Real.cos x
    let uN : ℝ × ℝ → ℝ × ℝ := fun z ↦ (0, deriv φN z.1)
    let adv : ℝ × ℝ → ℂ := fun z ↦
      ((uN z).1 * deriv (fun x ↦ fN (x, z.2)) z.1 +
        (uN z).2 * deriv (fun v ↦ fN (z.1, v)) z.2 : ℂ)
    (∀ z, 0 < fN z) ∧
      (∀ x, deriv (deriv φN) x + 1 -
        (1 / (2 * Real.pi)) * (∫ v in 0..(2 * Real.pi), fN (x, v)) = 0) ∧
      fourierProjSymReal 1 fN = fN ∧
      dftCoeff2D 3 adv (-1, 1) ≠ fourierCoeffTorus2D adv (-1, 1) ∧
      pseudoSpectralProjSym 3 1 adv ≠ fourierProjSym 1 adv := by
  intro fN φN uN adv
  have hf_pos : ∀ z, 0 < fN z := fun z ↦ by
    dsimp [fN]; linarith [Real.neg_one_le_cos z.1, Real.neg_one_le_cos (z.1 + z.2)]
  have hφ_deriv : ∀ x, deriv φN x = (1 / 4) * Real.sin x := fun x ↦ by
    have hd := hasDerivAt_const_add_mul_cos 0 (-(1 / 4)) 1 0 x
    have hfun : (fun y ↦ 0 + -(1 / 4 : ℝ) * Real.cos (1 * y + 0)) = φN := by
      ext y; dsimp [φN]; ring_nf
    rw [← hfun, hd.deriv]; ring_nf
  have hφ_d2 : ∀ x, deriv (deriv φN) x = (1 / 4) * Real.cos x := fun x ↦ by
    rw [show deriv φN = fun y ↦ (1 / 4 : ℝ) * Real.sin y from funext hφ_deriv]
    exact ((Real.hasDerivAt_sin x).const_mul (1 / 4 : ℝ)).deriv
  have hpoisson : ∀ x, deriv (deriv φN) x + 1 -
      (1 / (2 * Real.pi)) * (∫ v in 0..(2 * Real.pi), fN (x, v)) = 0 := by
    intro x; rw [hφ_d2 x]
    have hint_cos : ∫ v in 0..(2 * Real.pi), Real.cos (x + v) = 0 := by
      have hd : ∀ v ∈ [[(0 : ℝ), 2 * Real.pi]],
          HasDerivAt (fun w : ℝ ↦ Real.sin (x + w)) (Real.cos (x + v)) v := fun v _ ↦ by
        have hlin : HasDerivAt (fun w : ℝ ↦ x + w) 1 v := by
          simpa using (hasDerivAt_id v).const_add x
        exact ((Real.hasDerivAt_sin (x + v)).comp v hlin).congr_deriv (mul_one _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)]
      simp [Real.sin_add_two_pi]
    have hint_f : ∫ v in 0..(2 * Real.pi), fN (x, v) =
        (2 * Real.pi) * (1 + (1 / 4) * Real.cos x) := by
      dsimp [fN]
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ 1 + (1 / 4 : ℝ) * Real.cos x)
          MeasureTheory.volume 0 (2 * Real.pi) := continuous_const.intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun v : ℝ ↦ (1 / 4 : ℝ) * Real.cos (x + v))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul
          (Real.continuous_cos.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ 1 + (1 / 4 : ℝ) * Real.cos x)
          (g := fun v : ℝ ↦ (1 / 4 : ℝ) * Real.cos (x + v)) h1 h2,
        intervalIntegral.integral_const_mul, hint_cos, mul_zero, add_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hint_f]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc (1 / 4 : ℝ) * Real.cos x + 1 -
          1 / (2 * Real.pi) * (2 * Real.pi * (1 + 1 / 4 * Real.cos x)) =
        (1 / 4 : ℝ) * Real.cos x + 1 - (1 + 1 / 4 * Real.cos x) := by
          rw [← mul_assoc, one_div_mul_cancel h2pi, one_mul]
      _ = 0 := by ring
  let cF : ℤ × ℤ → ℂ := fun k ↦
    if k = (0, 0) then 1
    else if k = (1, 0) ∨ k = (-1, 0) ∨ k = (1, 1) ∨ k = (-1, -1) then (1 / 8 : ℂ) else 0
  have hcos1 (z : ℝ × ℝ) : (Real.cos z.1 : ℂ) =
      (1 / 2 : ℂ) * (planarFourierMode (1, 0) z + planarFourierMode (-1, 0) z) := by
    rw [complex_ofReal_cos_eq]; simp [planarFourierMode]
  have hcos2 (z : ℝ × ℝ) : (Real.cos (z.1 + z.2) : ℂ) =
      (1 / 2 : ℂ) * (planarFourierMode (1, 1) z + planarFourierMode (-1, -1) z) := by
    rw [complex_ofReal_cos_eq]; simp only [planarFourierMode, Int.cast_one, one_mul, Int.cast_neg,
      neg_one_mul, Complex.ofReal_add]; congr 2; ring_nf
  have hfN_sum : (fun z ↦ (fN z : ℂ)) =
      fun z ↦ ∑ k ∈ symModeBox 1, cF k * planarFourierMode k z := by
    ext z; rw [sum_symModeBox_one]; dsimp [fN, cF]
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    rw [hcos1 z, hcos2 z, planarFourierMode_zero]; norm_num; ring
  have hf_proj : fourierProjSymReal 1 fN = fN := fourierProjSymReal_eq_of_eq_sum hfN_sum
  have hadv_formula : ∀ z : ℝ × ℝ,
      adv z = (((1 / 4 : ℝ) * Real.sin z.1) * (-(1 / 4 : ℝ) * Real.sin (z.1 + z.2)) : ℂ) := by
    intro z
    have hdv : deriv (fun v ↦ fN (z.1, v)) z.2 = -(1 / 4 : ℝ) * Real.sin (z.1 + z.2) := by
      have hd := hasDerivAt_const_add_mul_cos (1 + (1 / 4) * Real.cos z.1) (1 / 4) 1 z.1 z.2
      have hfun : (fun y : ℝ ↦ 1 + (1 / 4 : ℝ) * Real.cos z.1 +
          (1 / 4 : ℝ) * Real.cos (1 * y + z.1)) = fun v ↦ fN (z.1, v) := by
        ext v; dsimp [fN]; ring_nf
      rw [← hfun, hd.deriv, show 1 * z.2 + z.1 = z.1 + z.2 by ring]; ring
    dsimp [adv, uN]; rw [hφ_deriv, hdv]; simp
  have hadv_exp : adv = fun z ↦
      (1 / 64 : ℂ) * planarFourierMode (2, 1) z - (1 / 64 : ℂ) * planarFourierMode (0, 1) z -
        (1 / 64 : ℂ) * planarFourierMode (0, -1) z +
        (1 / 64 : ℂ) * planarFourierMode (-2, -1) z := by
    ext z; rw [hadv_formula z]
    have hsin1 : (Real.sin z.1 : ℂ) =
        (planarFourierMode (1, 0) z - planarFourierMode (-1, 0) z) / (2 * Complex.I) := by
      rw [complex_ofReal_sin_eq]; simp only [planarFourierMode, Int.cast_one, one_mul,
        Int.cast_zero, zero_mul, add_zero, Int.cast_neg, neg_one_mul]; congr 2; ring_nf
    have hsin2 : (Real.sin (z.1 + z.2) : ℂ) =
        (planarFourierMode (1, 1) z - planarFourierMode (-1, -1) z) / (2 * Complex.I) := by
      rw [complex_ofReal_sin_eq]; simp only [planarFourierMode, Int.cast_one, one_mul, Int.cast_neg,
        neg_one_mul, Complex.ofReal_add]; congr 2; ring_nf
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hsin1, hsin2]
    have hmul :
        ((1 / 4 : ℂ) * ((planarFourierMode (1, 0) z - planarFourierMode (-1, 0) z) /
            (2 * Complex.I))) *
          (-(1 / 4 : ℂ) * ((planarFourierMode (1, 1) z - planarFourierMode (-1, -1) z) /
            (2 * Complex.I))) =
          (1 / 64 : ℂ) *
            (planarFourierMode (1, 0) z * planarFourierMode (1, 1) z -
              planarFourierMode (1, 0) z * planarFourierMode (-1, -1) z -
              planarFourierMode (-1, 0) z * planarFourierMode (1, 1) z +
              planarFourierMode (-1, 0) z * planarFourierMode (-1, -1) z) := by
      field_simp [Complex.I_ne_zero]; have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      calc -((planarFourierMode (1, 0) z - planarFourierMode (-1, 0) z) *
            (planarFourierMode (1, 1) z - planarFourierMode (-1, -1) z) * 64)
          = (planarFourierMode (1, 0) z - planarFourierMode (-1, 0) z) *
              (planarFourierMode (1, 1) z - planarFourierMode (-1, -1) z) * (-1) * 64 := by ring
        _ = (planarFourierMode (1, 0) z - planarFourierMode (-1, 0) z) *
              (planarFourierMode (1, 1) z - planarFourierMode (-1, -1) z) * Complex.I ^ 2 * 64 := by
            rw [hI]
        _ = 4 ^ 2 * 2 ^ 2 * Complex.I ^ 2 *
              (planarFourierMode (1, 0) z * (planarFourierMode (1, 1) z -
                planarFourierMode (-1, -1) z) -
                planarFourierMode (-1, 0) z * planarFourierMode (1, 1) z +
                planarFourierMode (-1, 0) z * planarFourierMode (-1, -1) z) := by ring
    rw [hmul, planarFourierMode_mul, planarFourierMode_mul, planarFourierMode_mul,
      planarFourierMode_mul]; norm_num; ring
  let S : Finset (ℤ × ℤ) := {(2, 1), (0, 1), (0, -1), (-2, -1)}
  let cA : ℤ × ℤ → ℂ := fun m ↦
    if m = (2, 1) then (1 / 64 : ℂ) else if m = (0, 1) then -(1 / 64 : ℂ)
    else if m = (0, -1) then -(1 / 64 : ℂ) else if m = (-2, -1) then (1 / 64 : ℂ) else 0
  have hadv_sum : adv = fun z ↦ ∑ m ∈ S, cA m * planarFourierMode m z := by
    ext z; rw [hadv_exp]; simp [S, cA, Finset.sum_insert, Finset.sum_singleton]; ring
  have hdft_val : dftCoeff2D 3 adv (-1, 1) = (1 / 64 : ℂ) := by
    rw [hadv_sum, dftCoeff2D_finset_sum]
    have hconst : ∀ m : ℤ × ℤ, dftCoeff2D 3 (fun z ↦ cA m * planarFourierMode m z) (-1, 1) =
        cA m * dftCoeff2D 3 (planarFourierMode m) (-1, 1) := fun m ↦ by
      unfold dftCoeff2D; simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    simp_rw [hconst, dftCoeff2D_planarFourierMode (by omega : 0 < 3)]; norm_num [S, cA]
  have hcont_val : fourierCoeffTorus2D adv (-1, 1) = 0 := by
    rw [hadv_sum, fourierCoeffTorus2D_sum_planarFourierMode]; simp [S]
  have hcoeff_ne : dftCoeff2D 3 adv (-1, 1) ≠ fourierCoeffTorus2D adv (-1, 1) := by
    rw [hdft_val, hcont_val]; norm_num
  have hproj_ne : pseudoSpectralProjSym 3 1 adv ≠ fourierProjSym 1 adv := by
    intro heq
    have hcoeff_eq := congrArg (fun g ↦ fourierCoeffTorus2D g (-1, 1)) heq
    unfold pseudoSpectralProjSym fourierProjSym at hcoeff_eq
    rw [fourierCoeffTorus2D_sum_planarFourierMode,
      fourierCoeffTorus2D_sum_planarFourierMode] at hcoeff_eq
    have hmem : (-1, (1 : ℤ)) ∈ symModeBox 1 := by decide
    simp only [hmem, ↓reduceIte] at hcoeff_eq; exact hcoeff_ne hcoeff_eq
  exact ⟨hf_pos, hpoisson, hf_proj, hcoeff_ne, hproj_ne⟩

/-! ### 4. Exact $L^2$-Norm and Total Mass Conservation of Fourier--Galerkin VP -/

/-- Predicate characterizing a classical Fourier--Galerkin Vlasov--Poisson solution `f_N` with
symmetric cutoff `kC` on a time set `I` under a $2\pi$-periodic divergence-free velocity field
`u_N`. -/
def IsFourierGalerkinVPOn (kC : ℕ) (I : Set ℝ) (u_N : ℝ → ℝ × ℝ → ℝ × ℝ)
    (f_N : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ f_N p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ u_N p.1 p.2) ∧
    (∀ t x v, f_N t (x + 2 * Real.pi, v) = f_N t (x, v) ∧
      f_N t (x, v + 2 * Real.pi) = f_N t (x, v)) ∧
    (∀ t x v, u_N t (x + 2 * Real.pi, v) = u_N t (x, v) ∧
      u_N t (x, v + 2 * Real.pi) = u_N t (x, v)) ∧
    (∀ t ∈ I, ∀ z : ℝ × ℝ,
      deriv (fun x ↦ (u_N t (x, z.2)).1) z.1 + deriv (fun v ↦ (u_N t (z.1, v)).2) z.2 = 0) ∧
    (∀ t ∈ I, fourierProjSymReal kC (f_N t) = f_N t) ∧
    (∀ t ∈ I, ∀ z : ℝ × ℝ,
      deriv (fun s ↦ f_N s z) t +
        fourierProjSymReal kC (fun w ↦
          (u_N t w).1 * deriv (fun x ↦ f_N t (x, w.2)) w.1 +
            (u_N t w).2 * deriv (fun v ↦ f_N t (w.1, v)) w.2) z = 0)

theorem isFourierGalerkinVPOn_def (kC : ℕ) (I : Set ℝ) (u_N : ℝ → ℝ × ℝ → ℝ × ℝ)
    (f_N : ℝ → ℝ × ℝ → ℝ) : IsFourierGalerkinVPOn kC I u_N f_N ↔
      ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ f_N p.1 p.2) ∧
        ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ u_N p.1 p.2) ∧
        (∀ t x v, f_N t (x + 2 * Real.pi, v) = f_N t (x, v) ∧
          f_N t (x, v + 2 * Real.pi) = f_N t (x, v)) ∧
        (∀ t x v, u_N t (x + 2 * Real.pi, v) = u_N t (x, v) ∧
          u_N t (x, v + 2 * Real.pi) = u_N t (x, v)) ∧
        (∀ t ∈ I, ∀ z : ℝ × ℝ, deriv (fun x ↦ (u_N t (x, z.2)).1) z.1 +
          deriv (fun v ↦ (u_N t (z.1, v)).2) z.2 = 0) ∧
        (∀ t ∈ I, fourierProjSymReal kC (f_N t) = f_N t) ∧
        (∀ t ∈ I, ∀ z : ℝ × ℝ, deriv (fun s ↦ f_N s z) t + fourierProjSymReal kC (fun w ↦
          (u_N t w).1 * deriv (fun x ↦ f_N t (x, w.2)) w.1 +
            (u_N t w).2 * deriv (fun v ↦ f_N t (w.1, v)) w.2) z = 0) := Iff.rfl

private lemma swap_integral_0_2pi {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), F (x, v)) =
      ∫ v in 0..(2 * Real.pi), ∫ x in 0..(2 * Real.pi), F (x, v) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hint_on : MeasureTheory.IntegrableOn F
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) MeasureTheory.volume :=
    (hF.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc |>.trans
        (by rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]))
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun x v ↦ F (x, v)) hint_on

private lemma hasDerivAt_fst_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) (x v : ℝ) :
    HasDerivAt (fun x' ↦ F (x', v)) (deriv (fun x' ↦ F (x', v)) x) x :=
  ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasDerivAt

private lemma hasDerivAt_snd_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) (x v : ℝ) :
    HasDerivAt (fun v' ↦ F (x, v')) (deriv (fun v' ↦ F (x, v')) v) v :=
  ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero v).hasDerivAt

private lemma continuous_deriv_fst_slice {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun x' ↦ F (x', p.2)) p.1) := by
  have heq : ∀ p : ℝ × ℝ, deriv (fun x' ↦ F (x', p.2)) p.1 = fderiv ℝ F p (1, 0) := fun p ↦ by
    have hcomp : HasFDerivAt (fun x' : ℝ ↦ (x', p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hf := ((hF.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hcomp).hasDerivAt
    exact hf.deriv
  simp_rw [heq]; exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_snd_slice {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun v' ↦ F (p.1, v')) p.2) := by
  have heq : ∀ p : ℝ × ℝ, deriv (fun v' ↦ F (p.1, v')) p.2 = fderiv ℝ F p (0, 1) := fun p ↦ by
    have hcomp : HasFDerivAt (fun v' : ℝ ↦ (p.1, v')) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hf := ((hF.differentiable one_ne_zero p).hasFDerivAt.comp p.2 hcomp).hasDerivAt
    exact hf.deriv
  simp_rw [heq]; exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integral_1D_ibp_vanish {a b a' b' : ℝ → ℝ}
    (ha : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]], HasDerivAt a (a' x) x)
    (hb : ∀ x ∈ [[(0 : ℝ), 2 * Real.pi]], HasDerivAt b (b' x) x)
    (ha' : IntervalIntegrable a' MeasureTheory.volume 0 (2 * Real.pi))
    (hb' : IntervalIntegrable b' MeasureTheory.volume 0 (2 * Real.pi))
    (ha_per : a (2 * Real.pi) = a 0) (hb_per : b (2 * Real.pi) = b 0) :
    ∫ x in 0..(2 * Real.pi), a x * b' x = -(∫ x in 0..(2 * Real.pi), a' x * b x) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul ha hb ha' hb'
  rw [ha_per, hb_per, sub_self, zero_sub] at hibp; exact hibp

/-- Integration by parts on $[0, 2\pi]^2$: for any $C^1$ $2\pi$-periodic velocity field `U` with
zero divergence and any $C^1$ $2\pi$-periodic scalar field `F`, the advection integral
$\int_0^{2\pi}\int_0^{2\pi} (U \cdot \nabla F) \cdot G\,\mathrm{d}v\,\mathrm{d}x$ is
skew-symmetric in $(F, G)$, and in particular vanishes when $G = F$ or $G = 1$. -/
theorem integral_advection_mul_eq_neg {U : ℝ × ℝ → ℝ × ℝ} (hU : ContDiff ℝ 1 U)
    (hU_per : ∀ x v, U (x + 2 * Real.pi, v) = U (x, v) ∧ U (x, v + 2 * Real.pi) = U (x, v))
    (hdiv : ∀ z : ℝ × ℝ,
      deriv (fun x ↦ (U (x, z.2)).1) z.1 + deriv (fun v ↦ (U (z.1, v)).2) z.2 = 0)
    {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hF_per : ∀ x v, F (x + 2 * Real.pi, v) = F (x, v) ∧ F (x, v + 2 * Real.pi) = F (x, v))
    (hG_per : ∀ x v, G (x + 2 * Real.pi, v) = G (x, v) ∧ G (x, v + 2 * Real.pi) = G (x, v)) :
    (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
      ((U (x, v)).1 * deriv (fun x' ↦ F (x', v)) x +
        (U (x, v)).2 * deriv (fun v' ↦ F (x, v')) v) * G (x, v)) =
      -(∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
        F (x, v) * ((U (x, v)).1 * deriv (fun x' ↦ G (x', v)) x +
          (U (x, v)).2 * deriv (fun v' ↦ G (x, v')) v)) := by
  have hFx_cont := continuous_deriv_fst_slice hF
  have hFv_cont := continuous_deriv_snd_slice hF
  have hGx_cont := continuous_deriv_fst_slice hG
  have hGv_cont := continuous_deriv_snd_slice hG
  have hU1x_cont := continuous_deriv_fst_slice hU.fst
  have hU2v_cont := continuous_deriv_snd_slice hU.snd
  have hU1_cont : Continuous (fun p : ℝ × ℝ ↦ (U p).1) := hU.continuous.fst
  have hU2_cont : Continuous (fun p : ℝ × ℝ ↦ (U p).2) := hU.continuous.snd
  have hx_ibp : ∀ v : ℝ,
      (∫ x in 0..(2 * Real.pi), (U (x, v)).1 * deriv (fun x' ↦ F (x', v)) x * G (x, v)) =
        -(∫ x in 0..(2 * Real.pi), F (x, v) * ((U (x, v)).1 * deriv (fun x' ↦ G (x', v)) x +
          deriv (fun x' ↦ (U (x', v)).1) x * G (x, v))) := fun v ↦ by
    have hibp := integral_1D_ibp_vanish
      (a := fun x ↦ (U (x, v)).1 * G (x, v)) (b := fun x ↦ F (x, v))
      (a' := fun x ↦ deriv (fun x' ↦ (U (x', v)).1) x * G (x, v) +
        (U (x, v)).1 * deriv (fun x' ↦ G (x', v)) x) (b' := fun x ↦ deriv (fun x' ↦ F (x', v)) x)
      (fun x _ ↦ (hasDerivAt_fst_slice hU.fst x v).mul (hasDerivAt_fst_slice hG x v))
      (fun x _ ↦ hasDerivAt_fst_slice hF x v)
      (((hU1x_cont.comp (continuous_id.prodMk continuous_const)).mul
          (hG.continuous.comp (continuous_id.prodMk continuous_const)) |>.add
        ((hU1_cont.comp (continuous_id.prodMk continuous_const)).mul
          (hGx_cont.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _)
      ((hFx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (by have h1 : (U (2 * Real.pi, v)).1 = (U (0, v)).1 := by
            simpa [zero_add] using congrArg Prod.fst (hU_per 0 v).1
          have h2 : G (2 * Real.pi, v) = G (0, v) := by simpa [zero_add] using (hG_per 0 v).1
          rw [h1, h2])
      (by simpa [zero_add] using (hF_per 0 v).1)
    rw [show (fun x ↦ (U (x, v)).1 * deriv (fun x' ↦ F (x', v)) x * G (x, v)) =
        fun x ↦ ((U (x, v)).1 * G (x, v)) * deriv (fun x' ↦ F (x', v)) x from funext fun x ↦
        by ring,
      show (fun x ↦ F (x, v) * ((U (x, v)).1 * deriv (fun x' ↦ G (x', v)) x +
          deriv (fun x' ↦ (U (x', v)).1) x * G (x, v))) =
        fun x ↦ (deriv (fun x' ↦ (U (x', v)).1) x * G (x, v) +
          (U (x, v)).1 * deriv (fun x' ↦ G (x', v)) x) * F (x, v) from funext fun x ↦
        by ring]
    exact hibp
  have hv_ibp : ∀ x : ℝ,
      (∫ v in 0..(2 * Real.pi), (U (x, v)).2 * deriv (fun v' ↦ F (x, v')) v * G (x, v)) =
        -(∫ v in 0..(2 * Real.pi), F (x, v) * ((U (x, v)).2 * deriv (fun v' ↦ G (x, v')) v +
          deriv (fun v' ↦ (U (x, v')).2) v * G (x, v))) := fun x ↦ by
    have hibp := integral_1D_ibp_vanish
      (a := fun v ↦ (U (x, v)).2 * G (x, v)) (b := fun v ↦ F (x, v))
      (a' := fun v ↦ deriv (fun v' ↦ (U (x, v')).2) v * G (x, v) +
        (U (x, v)).2 * deriv (fun v' ↦ G (x, v')) v) (b' := fun v ↦ deriv (fun v' ↦ F (x, v')) v)
      (fun v _ ↦ (hasDerivAt_snd_slice hU.snd x v).mul (hasDerivAt_snd_slice hG x v))
      (fun v _ ↦ hasDerivAt_snd_slice hF x v)
      (((hU2v_cont.comp (continuous_const.prodMk continuous_id)).mul
          (hG.continuous.comp (continuous_const.prodMk continuous_id)) |>.add
        ((hU2_cont.comp (continuous_const.prodMk continuous_id)).mul
          (hGv_cont.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _)
      ((hFv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (by have h1 : (U (x, 2 * Real.pi)).2 = (U (x, 0)).2 := by
            simpa [zero_add] using congrArg Prod.snd (hU_per x 0).2
          have h2 : G (x, 2 * Real.pi) = G (x, 0) := by simpa [zero_add] using (hG_per x 0).2
          rw [h1, h2])
      (by simpa [zero_add] using (hF_per x 0).2)
    rw [show (fun v ↦ (U (x, v)).2 * deriv (fun v' ↦ F (x, v')) v * G (x, v)) =
        fun v ↦ ((U (x, v)).2 * G (x, v)) * deriv (fun v' ↦ F (x, v')) v from funext fun v ↦
        by ring,
      show (fun v ↦ F (x, v) * ((U (x, v)).2 * deriv (fun v' ↦ G (x, v')) v +
          deriv (fun v' ↦ (U (x, v')).2) v * G (x, v))) =
        fun v ↦ (deriv (fun v' ↦ (U (x, v')).2) v * G (x, v) +
          (U (x, v)).2 * deriv (fun v' ↦ G (x, v')) v) * F (x, v) from funext fun v ↦
        by ring]
    exact hibp
  let T1 : ℝ × ℝ → ℝ := fun p ↦ (U p).1 * deriv (fun x' ↦ F (x', p.2)) p.1 * G p
  let T2 : ℝ × ℝ → ℝ := fun p ↦ (U p).2 * deriv (fun v' ↦ F (p.1, v')) p.2 * G p
  let R1 : ℝ × ℝ → ℝ := fun p ↦
    F p * ((U p).1 * deriv (fun x' ↦ G (x', p.2)) p.1 + deriv (fun x' ↦ (U (x', p.2)).1) p.1 * G p)
  let R2 : ℝ × ℝ → ℝ := fun p ↦
    F p * ((U p).2 * deriv (fun v' ↦ G (p.1, v')) p.2 + deriv (fun v' ↦ (U (p.1, v')).2) p.2 * G p)
  have hT1_cont : Continuous T1 := (hU1_cont.mul hFx_cont).mul hG.continuous
  have hT2_cont : Continuous T2 := (hU2_cont.mul hFv_cont).mul hG.continuous
  have hR1_cont : Continuous R1 :=
    hF.continuous.mul ((hU1_cont.mul hGx_cont).add (hU1x_cont.mul hG.continuous))
  have hR2_cont : Continuous R2 :=
    hF.continuous.mul ((hU2_cont.mul hGv_cont).add (hU2v_cont.mul hG.continuous))
  have hint_inner (H : ℝ × ℝ → ℝ) (hH : Continuous H) (x : ℝ) :
      IntervalIntegrable (fun v ↦ H (x, v)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hint_outer (H : ℝ × ℝ → ℝ) (hH : Continuous H) :
      IntervalIntegrable (fun x ↦ ∫ v in 0..(2 * Real.pi), H (x, v)) MeasureTheory.volume
        0 (2 * Real.pi) :=
    (contDiff_zero.mp ((contDiff_zero.mpr hH).parametric_intervalIntegral)).intervalIntegrable _ _
  have hlhs_split :
      (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
        ((U (x, v)).1 * deriv (fun x' ↦ F (x', v)) x +
          (U (x, v)).2 * deriv (fun v' ↦ F (x, v')) v) * G (x, v)) =
        (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), T1 (x, v)) +
          ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), T2 (x, v) := by
    have hadd_v : ∀ x : ℝ, (∫ v in 0..(2 * Real.pi),
        ((U (x, v)).1 * deriv (fun x' ↦ F (x', v)) x +
          (U (x, v)).2 * deriv (fun v' ↦ F (x, v')) v) * G (x, v)) =
        (∫ v in 0..(2 * Real.pi), T1 (x, v)) + ∫ v in 0..(2 * Real.pi), T2 (x, v) := fun x ↦ by
      simp_rw [add_mul]
      exact intervalIntegral.integral_add (hint_inner T1 hT1_cont x) (hint_inner T2 hT2_cont x)
    simp_rw [hadd_v]
    exact intervalIntegral.integral_add (hint_outer T1 hT1_cont) (hint_outer T2 hT2_cont)
  have hT1_eq : (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), T1 (x, v)) =
      -(∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), R1 (x, v)) := by
    rw [swap_integral_0_2pi hT1_cont, swap_integral_0_2pi hR1_cont]
    simp_rw [T1, R1, hx_ibp, intervalIntegral.integral_neg]
  have hT2_eq : (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), T2 (x, v)) =
      -(∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), R2 (x, v)) := by
    simp_rw [T2, R2, hv_ibp, intervalIntegral.integral_neg]
  have hR_sum : (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), R1 (x, v)) +
        (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), R2 (x, v)) =
      ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
        F (x, v) * ((U (x, v)).1 * deriv (fun x' ↦ G (x', v)) x +
          (U (x, v)).2 * deriv (fun v' ↦ G (x, v')) v) := by
    rw [← intervalIntegral.integral_add (hint_outer R1 hR1_cont) (hint_outer R2 hR2_cont)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← intervalIntegral.integral_add (hint_inner R1 hR1_cont x) (hint_inner R2 hR2_cont x)]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hd := hdiv (x, v); dsimp [R1, R2]; linear_combination (F (x, v) * G (x, v)) * hd
  rw [hlhs_split, hT1_eq, hT2_eq, ← neg_add, hR_sum]

/-- For any $C^1$ $2\pi$-periodic divergence-free velocity field `U` and $C^1$ $2\pi$-periodic
scalar field `F`, the projected advection $\int_{[0,2\pi]^2} P_{k_C}(U \cdot \nabla F) = 0$.
In particular, every explicit Runge--Kutta step (such as RK3) preserves total mass exactly. -/
theorem integral_fourierProjSymReal_advection_eq_zero (kC : ℕ) {U : ℝ × ℝ → ℝ × ℝ}
    (hU : ContDiff ℝ 1 U)
    (hU_per : ∀ x v, U (x + 2 * Real.pi, v) = U (x, v) ∧ U (x, v + 2 * Real.pi) = U (x, v))
    (hdiv : ∀ z : ℝ × ℝ,
      deriv (fun x ↦ (U (x, z.2)).1) z.1 + deriv (fun v ↦ (U (z.1, v)).2) z.2 = 0)
    {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hF_per : ∀ x v, F (x + 2 * Real.pi, v) = F (x, v) ∧ F (x, v + 2 * Real.pi) = F (x, v)) :
    ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
      fourierProjSymReal kC (fun w ↦
        (U w).1 * deriv (fun x ↦ F (x, w.2)) w.1 +
          (U w).2 * deriv (fun v ↦ F (w.1, v)) w.2) (x, v) = 0 := by
  let A : ℝ × ℝ → ℝ := fun w ↦
    (U w).1 * deriv (fun x ↦ F (x, w.2)) w.1 + (U w).2 * deriv (fun v ↦ F (w.1, v)) w.2
  have hA_cont : Continuous A :=
    (hU.continuous.fst.mul (continuous_deriv_fst_slice hF)).add
      (hU.continuous.snd.mul (continuous_deriv_snd_slice hF))
  have hP1 : fourierProjSymReal kC (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext z; apply Complex.ofReal_injective; rw [coe_fourierProjSymReal]; unfold fourierProjSym
    have h1 : (fun w : ℝ × ℝ ↦ (1 : ℂ)) = fun w ↦ planarFourierMode (0, 0) w := by ext w; simp
    have hcoeff : ∀ k : ℤ × ℤ, fourierCoeffTorus2D (fun _ ↦ (1 : ℂ)) k =
        if (0, 0) = k then 1 else 0 := fun k ↦ by
      rw [h1]; exact fourierCoeffTorus2D_planarFourierMode (0, 0) k
    have h00 : (0, (0 : ℤ)) ∈ symModeBox kC := by simp [symModeBox]
    change (∑ k ∈ symModeBox kC,
      fourierCoeffTorus2D (fun _ ↦ (1 : ℂ)) k * planarFourierMode k z) = 1
    simp only [hcoeff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, h00, ↓reduceIte,
      planarFourierMode_zero]
  have h1 : (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), fourierProjSymReal kC A (x, v)) =
      ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
        fourierProjSymReal kC A (x, v) * (1 : ℝ) :=
    intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun v _ ↦ (mul_one _).symm
  rw [h1, integral_fourierProjSymReal_mul_eq kC hA_cont continuous_const, hP1]
  have h2 : (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), A (x, v) * (1 : ℝ)) =
      ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), A (x, v) :=
    intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun v _ ↦ mul_one _
  rw [h2]
  have hskew := integral_advection_mul_eq_neg hU hU_per hdiv hF (contDiff_const : ContDiff ℝ 1
    (fun _ : ℝ × ℝ ↦ (1 : ℝ))) hF_per (fun _ _ ↦ ⟨rfl, rfl⟩)
  simpa [A, deriv_const] using hskew

private lemma hasDerivAt_double_integral_0_2pi {φ : ℝ → ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ φ p.1 p.2)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), φ s (x, v))
      (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), deriv (fun s ↦ φ s (x, v)) t) t := by
  have hsq1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ∫ v in 0..(2 * Real.pi), φ p.1 (p.2, v)) :=
    (hφ.comp (contDiff_fst.fst.prodMk
      (contDiff_fst.snd.prodMk contDiff_snd))).parametric_intervalIntegral
  have hinner_deriv : ∀ x : ℝ, HasDerivAt (fun s ↦ ∫ v in 0..(2 * Real.pi), φ s (x, v))
      (∫ v in 0..(2 * Real.pi), deriv (fun s ↦ φ s (x, v)) t) t := fun x ↦ by
    let g : ℝ → ℝ → ℝ := fun s v ↦ φ s (x, v)
    have hg_cd : ContDiff ℝ 1 g.uncurry :=
      hφ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (f := g) (x₀ := t) (u := Set.univ) Filter.univ_mem (a := 0) (b := 2 * Real.pi)
      hg_cd.contDiffOn
    have hderiv_eq : ∀ v : ℝ, fderiv ℝ (fun s ↦ g s v) t 1 =
        deriv (fun s ↦ φ s (x, v)) t := fun v ↦ by
      have hf_diff : DifferentiableAt ℝ (fun s ↦ φ s (x, v)) t :=
        (hφ.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
          one_ne_zero t
      change fderiv ℝ (fun s ↦ φ s (x, v)) t 1 = _
      rw [hf_diff.hasDerivAt.hasFDerivAt.fderiv]; simp
    have hint_g : IntervalIntegrable (fun v ↦ fderiv ℝ (fun s ↦ g s v) t) MeasureTheory.volume
        0 (2 * Real.pi) := by
      have hcd_v : ∀ v : ℝ, fderiv ℝ (fun s ↦ g s v) t =
          (fderiv ℝ g.uncurry (t, v)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := fun v ↦ by
        have hcomp : HasFDerivAt (fun s : ℝ ↦ (s, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
          (hasFDerivAt_id t).prodMk (hasFDerivAt_const (𝕜 := ℝ) v t)
        exact (((hg_cd.differentiable one_ne_zero (t, v)).hasFDerivAt).comp t hcomp).fderiv
      simp_rw [hcd_v]
      exact (((hg_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const).intervalIntegrable _ _
    have hd_clm := hfd.hasDerivAt
    rw [ContinuousLinearMap.intervalIntegral_apply hint_g 1] at hd_clm
    simpa only [hderiv_eq] using hd_clm
  let G : ℝ → ℝ → ℝ := fun s x ↦ ∫ v in 0..(2 * Real.pi), φ s (x, v)
  have hG_cd : ContDiff ℝ 1 G.uncurry := hsq1
  have houter_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := G) (x₀ := t) (u := Set.univ) Filter.univ_mem (a := 0) (b := 2 * Real.pi)
    hG_cd.contDiffOn
  have hG'_cont : Continuous (fun x ↦ fderiv ℝ (fun s ↦ G s x) t) := by
    have hcd_x : ∀ x : ℝ, fderiv ℝ (fun s ↦ G s x) t =
        (fderiv ℝ G.uncurry (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := fun x ↦ by
      have hcomp : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t)
      exact (((hG_cd.differentiable one_ne_zero (t, x)).hasFDerivAt).comp t hcomp).fderiv
    simp_rw [hcd_x]
    exact ((hG_cd.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have houter_deriv := houter_fd.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply (hG'_cont.intervalIntegrable _ _) 1]
    at houter_deriv
  have hG_fderiv_eq : ∀ x : ℝ, fderiv ℝ (fun s ↦ G s x) t 1 =
      ∫ v in 0..(2 * Real.pi), deriv (fun s ↦ φ s (x, v)) t := fun x ↦ by
    change fderiv ℝ (fun s ↦ ∫ v in 0..(2 * Real.pi), φ s (x, v)) t 1 = _
    rw [(hinner_deriv x).hasFDerivAt.fderiv]; simp
  simp_rw [hG_fderiv_eq] at houter_deriv; exact houter_deriv

/-- Time derivative of the $L^2([0, 2\pi]^2)$ squared norm of a Fourier--Galerkin Vlasov--Poisson
solution vanishes identically on an open time interval `I`. -/
theorem deriv_torusL2NormSq_eq_zero {kC : ℕ} {I : Set ℝ} (_hI : IsOpen I)
    {u_N : ℝ → ℝ × ℝ → ℝ × ℝ} {f_N : ℝ → ℝ × ℝ → ℝ}
    (hVP : IsFourierGalerkinVPOn kC I u_N f_N) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), (f_N s (x, v)) ^ 2) t = 0 := by
  rcases hVP with ⟨hf_cd, hu_cd, hf_per, hu_per, hdiv, hband, hgal⟩
  have hsq_cd : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ (f_N p.1 p.2) ^ 2) :=
    (hf_cd.of_le (by norm_num)).pow 2
  have hderiv_all :=
    (hasDerivAt_double_integral_0_2pi (φ := fun s z ↦ (f_N s z) ^ 2) hsq_cd t).deriv
  change deriv (fun s ↦ ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), (f_N s (x, v)) ^ 2) t =
    _ at hderiv_all
  rw [hderiv_all]
  have hderiv_sq : ∀ x v : ℝ, deriv (fun s ↦ (f_N s (x, v)) ^ 2) t =
      2 * f_N t (x, v) * deriv (fun s ↦ f_N s (x, v)) t := fun x v ↦ by
    have hf_diff : DifferentiableAt ℝ (fun s ↦ f_N s (x, v)) t :=
      ((hf_cd.of_le (by norm_num)).comp
        (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable one_ne_zero t
    have hpow : HasDerivAt (fun s ↦ f_N s (x, v) ^ 2)
        (2 * f_N t (x, v) * deriv (fun s ↦ f_N s (x, v)) t) t := by
      have hp := hf_diff.hasDerivAt.mul hf_diff.hasDerivAt
      have heq : (fun s ↦ f_N s (x, v) ^ 2) = fun s ↦ f_N s (x, v) * f_N s (x, v) := by
        ext s; ring
      rw [heq]; convert hp using 1; ring
    exact hpow.deriv
  simp_rw [hderiv_sq]
  have hft_cd : ContDiff ℝ 1 (f_N t) :=
    (hf_cd.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hut_cd : ContDiff ℝ 1 (u_N t) := hu_cd.comp (contDiff_const.prodMk contDiff_id)
  let A : ℝ × ℝ → ℝ := fun w ↦
    (u_N t w).1 * deriv (fun x ↦ f_N t (x, w.2)) w.1 +
      (u_N t w).2 * deriv (fun v ↦ f_N t (w.1, v)) w.2
  have hA_cont : Continuous A :=
    (hut_cd.continuous.fst.mul (continuous_deriv_fst_slice hft_cd)).add
      (hut_cd.continuous.snd.mul (continuous_deriv_snd_slice hft_cd))
  have hgal_t : ∀ x v : ℝ,
      2 * f_N t (x, v) * deriv (fun s ↦ f_N s (x, v)) t =
        -(2 : ℝ) * (fourierProjSymReal kC A (x, v) * f_N t (x, v)) := fun x v ↦ by
    have hdt : deriv (fun s ↦ f_N s (x, v)) t = -fourierProjSymReal kC A (x, v) := by
      linarith [hgal t ht (x, v)]
    rw [hdt]; ring
  simp_rw [hgal_t, intervalIntegral.integral_const_mul]
  have hself :
      (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi),
        fourierProjSymReal kC A (x, v) * f_N t (x, v)) =
        ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), A (x, v) * f_N t (x, v) := by
    rw [integral_fourierProjSymReal_mul_eq kC hA_cont hft_cd.continuous, hband t ht]
  rw [hself]
  have hskew := integral_advection_mul_eq_neg hut_cd (hu_per t) (hdiv t ht) hft_cd hft_cd
    (hf_per t) (hf_per t)
  have hzero :
      (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), A (x, v) * f_N t (x, v)) = 0 := by
    have heq_symm : (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), f_N t (x, v) * A (x, v)) =
        ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), A (x, v) * f_N t (x, v) :=
      intervalIntegral.integral_congr fun x _ ↦
        intervalIntegral.integral_congr fun v _ ↦ mul_comm _ _
    linarith [hskew, heq_symm]
  rw [hzero, mul_zero]

/-- Exact $L^2([0, 2\pi]^2)$ norm conservation across any preconnected open time interval `I`. -/
theorem torusL2NormSq_eq_of_isPreconnected {kC : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {u_N : ℝ → ℝ × ℝ → ℝ × ℝ} {f_N : ℝ → ℝ × ℝ → ℝ}
    (hVP : IsFourierGalerkinVPOn kC I u_N f_N) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), (f_N t₁ (x, v)) ^ 2) =
      ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), (f_N t₂ (x, v)) ^ 2 := by
  have hsq_cd : ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ (f_N p.1 p.2) ^ 2) :=
    (hVP.1.of_le (by norm_num)).pow 2
  have hdiff : Differentiable ℝ
      (fun s ↦ ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), (f_N s (x, v)) ^ 2) :=
    fun s ↦ (hasDerivAt_double_integral_0_2pi (φ := fun u z ↦ (f_N u z) ^ 2)
      hsq_cd s).differentiableAt
  exact hI.is_const_of_deriv_eq_zero hIc hdiff.differentiableOn
    (fun s hs ↦ deriv_torusL2NormSq_eq_zero hI hVP hs) ht₁ ht₂

/-- Time derivative of the total mass
$\int_0^{2\pi}\int_0^{2\pi} f_N(x,v,t)\,\mathrm{d}v\,\mathrm{d}x$ of a Fourier--Galerkin
Vlasov--Poisson solution vanishes identically on an open time interval `I`. -/
theorem deriv_torusMass_eq_zero {kC : ℕ} {I : Set ℝ} (_hI : IsOpen I)
    {u_N : ℝ → ℝ × ℝ → ℝ × ℝ} {f_N : ℝ → ℝ × ℝ → ℝ}
    (hVP : IsFourierGalerkinVPOn kC I u_N f_N) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s ↦ ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), f_N s (x, v)) t = 0 := by
  rcases hVP with ⟨hf_cd, hu_cd, hf_per, hu_per, hdiv, _, hgal⟩
  rw [(hasDerivAt_double_integral_0_2pi (hf_cd.of_le (by norm_num)) t).deriv]
  have hft_cd : ContDiff ℝ 1 (f_N t) :=
    (hf_cd.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hut_cd : ContDiff ℝ 1 (u_N t) := hu_cd.comp (contDiff_const.prodMk contDiff_id)
  have hgal_t : ∀ x v : ℝ, deriv (fun s ↦ f_N s (x, v)) t =
      -fourierProjSymReal kC (fun w ↦ (u_N t w).1 * deriv (fun x' ↦ f_N t (x', w.2)) w.1 +
        (u_N t w).2 * deriv (fun v' ↦ f_N t (w.1, v')) w.2) (x, v) := fun x v ↦ by
    linarith [hgal t ht (x, v)]
  simp_rw [hgal_t, intervalIntegral.integral_neg]
  rw [integral_fourierProjSymReal_advection_eq_zero kC hut_cd (hu_per t) (hdiv t ht) hft_cd
    (hf_per t), neg_zero]

/-- Exact total mass conservation across any preconnected open time interval `I`. -/
theorem torusMass_eq_of_isPreconnected {kC : ℕ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {u_N : ℝ → ℝ × ℝ → ℝ × ℝ} {f_N : ℝ → ℝ × ℝ → ℝ}
    (hVP : IsFourierGalerkinVPOn kC I u_N f_N) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    (∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), f_N t₁ (x, v)) =
      ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), f_N t₂ (x, v) := by
  have hdiff : Differentiable ℝ
      (fun s ↦ ∫ x in 0..(2 * Real.pi), ∫ v in 0..(2 * Real.pi), f_N s (x, v)) :=
    fun s ↦ (hasDerivAt_double_integral_0_2pi (hVP.1.of_le (by norm_num)) s).differentiableAt
  exact hI.is_const_of_deriv_eq_zero hIc hdiff.differentiableOn
    (fun s hs ↦ deriv_torusMass_eq_zero hI hVP hs) ht₁ ht₂

/-- Concrete nontrivial traveling-wave witness of `IsFourierGalerkinVPOn`:
$f_N(t, x, v) = 1 + \frac{1}{2}\cos(x - c t)$ under constant drift $u_N(t, x, v) = (c, 0)$ with
symmetric cutoff $k_C = 1$. -/
theorem isFourierGalerkinVPOn_travelingWave (c : ℝ) :
    IsFourierGalerkinVPOn 1 Set.univ (fun _ _ ↦ (c, 0))
      (fun t z ↦ 1 + (1 / 2) * Real.cos (z.1 - c * t)) := by
  let f : ℝ → ℝ × ℝ → ℝ := fun t z ↦ 1 + (1 / 2) * Real.cos (z.1 - c * t)
  refine ⟨?_, contDiff_const,
    fun t x v ↦ ⟨by simp only [add_sub_right_comm, Real.cos_add_two_pi], rfl⟩,
    fun t x v ↦ ⟨rfl, rfl⟩, fun t _ z ↦ by simp, ?_, ?_⟩
  · change ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) ↦ 1 + (1 / 2 : ℝ) * Real.cos (p.2.1 - c * p.1))
    fun_prop
  · intro t _
    let e_m : ℂ := Complex.exp (-Complex.I * (c * t : ℝ))
    let e_p : ℂ := Complex.exp (Complex.I * (c * t : ℝ))
    let cF : ℤ × ℤ → ℂ := fun k ↦
      if k = (0, 0) then 1 else if k = (1, 0) then (1 / 4 : ℂ) * e_m
      else if k = (-1, 0) then (1 / 4 : ℂ) * e_p else 0
    refine fourierProjSymReal_eq_of_eq_sum (c := cF) ?_
    ext w; rw [sum_symModeBox_one]
    have hcos : (Real.cos (w.1 - c * t) : ℂ) = (1 / 2 : ℂ) *
        (e_m * planarFourierMode (1, 0) w + e_p * planarFourierMode (-1, 0) w) := by
      rw [complex_ofReal_cos_eq]; dsimp [e_m, e_p, planarFourierMode]
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, Int.cast_neg,
        neg_one_mul]
      rw [show Complex.I * ↑(w.1 - c * t) = -Complex.I * ↑(c * t) + Complex.I * ↑w.1 by
          push_cast; ring,
        show -Complex.I * ↑(w.1 - c * t) = Complex.I * ↑(c * t) + Complex.I * -↑w.1 by
          push_cast; ring, Complex.exp_add, Complex.exp_add]
    dsimp [f, cF]; simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hcos, planarFourierMode_zero]; norm_num; ring
  · intro t _ z
    have hdt : deriv (fun s ↦ f s z) t = (c / 2) * Real.sin (z.1 - c * t) := by
      have hd := hasDerivAt_const_add_mul_cos 1 (1 / 2) (-c) z.1 t
      rw [show (fun s ↦ f s z) = fun y ↦ 1 + (1 / 2 : ℝ) * Real.cos (-c * y + z.1) from
        funext fun y ↦ by dsimp [f]; ring_nf, hd.deriv, show -c * t + z.1 = z.1 - c * t by ring]
      ring
    have hadv : (fun w : ℝ × ℝ ↦
        c * deriv (fun x ↦ f t (x, w.2)) w.1 + 0 * deriv (fun v ↦ f t (w.1, v)) w.2) =
        fun w ↦ -(c / 2) * Real.sin (w.1 - c * t) := by
      ext w
      have hdx : deriv (fun x ↦ f t (x, w.2)) w.1 = -(1 / 2 : ℝ) * Real.sin (w.1 - c * t) := by
        have hd := hasDerivAt_const_add_mul_cos 1 (1 / 2) 1 (-(c * t)) w.1
        rw [show (fun x ↦ f t (x, w.2)) = fun y ↦ 1 + (1 / 2 : ℝ) * Real.cos (1 * y + -(c * t))
            from funext fun y ↦ by dsimp [f]; ring_nf,
          hd.deriv, show 1 * w.1 + -(c * t) = w.1 - c * t by ring]
        ring
      rw [hdx, zero_mul, add_zero]; ring
    rw [hdt, hadv]
    let e_m : ℂ := Complex.exp (-Complex.I * (c * t : ℝ))
    let e_p : ℂ := Complex.exp (Complex.I * (c * t : ℝ))
    let cA : ℤ × ℤ → ℂ := fun k ↦ if k = (1, 0) then (-(c : ℂ) / 4) / Complex.I * e_m
      else if k = (-1, 0) then ((c : ℂ) / 4) / Complex.I * e_p else 0
    have hproj_eq : fourierProjSymReal 1 (fun w : ℝ × ℝ ↦ -(c / 2) * Real.sin (w.1 - c * t)) =
        fun w : ℝ × ℝ ↦ -(c / 2) * Real.sin (w.1 - c * t) := by
      refine fourierProjSymReal_eq_of_eq_sum (c := cA) ?_
      ext w; rw [sum_symModeBox_one]
      have hsin : (Real.sin (w.1 - c * t) : ℂ) = (e_m * planarFourierMode (1, 0) w -
            e_p * planarFourierMode (-1, 0) w) / (2 * Complex.I) := by
        rw [complex_ofReal_sin_eq]; dsimp [e_m, e_p, planarFourierMode]
        simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, Int.cast_neg,
          neg_one_mul]
        rw [show Complex.I * ↑(w.1 - c * t) = -Complex.I * ↑(c * t) + Complex.I * ↑w.1 by
            push_cast; ring,
          show -Complex.I * ↑(w.1 - c * t) = Complex.I * ↑(c * t) + Complex.I * -↑w.1 by
            push_cast; ring, Complex.exp_add, Complex.exp_add]
      dsimp [cA]; simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_ofNat]; rw [hsin]
      have hmul : -(c : ℂ) / 2 * ((e_m * planarFourierMode (1, 0) w -
            e_p * planarFourierMode (-1, 0) w) / (2 * Complex.I)) =
          (-(c : ℂ) / 4) / Complex.I * e_m * planarFourierMode (1, 0) w +
            ((c : ℂ) / 4) / Complex.I * e_p * planarFourierMode (-1, 0) w := by
        field_simp [Complex.I_ne_zero]; ring
      rw [show -(c / 2 : ℂ) = -(c : ℂ) / 2 by ring, hmul]; norm_num; ring
    rw [hproj_eq]; ring
end Papers.arxiv_2311_09379
