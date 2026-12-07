module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v2), https://arxiv.org/abs/2302.05108v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Focusing Nonlocal NLS Equation, Linear System, and Integrability

Formalizes the focusing and defocusing nonlocal nonlinear Schr\"odinger (NLS) equations, the
Hilbert transform sign convention and Hardy projection Fourier action, the linear PDE system
and its compatibility conditions yielding both the focusing nonlocal NLS equation and its complex
conjugate, the infinite hierarchy of conservation laws via the eigenfunction recursion, and the
equivalence with the G\'erard--Lenzmann Lax pair.

## Main declarations

- `Papers.arxiv_2302_05108.hilbertTransform`: Hilbert transform with `(y - x)` denominator.
- `Papers.arxiv_2302_05108.hardyProjPlus`, `hardyProjMinus`: Hardy projections `P_+` and `P_-`.
- `Papers.arxiv_2302_05108.fnnlsResidual`, `IsFnnlsSolution`: focusing nonlocal NLS equation.
- `Papers.arxiv_2302_05108.defocusingFnnlsResidual`, `IsDefocusingFnnlsSolution`: defocusing
  nonlocal NLS equation.
- `Papers.arxiv_2302_05108.compatibility_fnnls_of_linearSystem`,
  `compatibility_conj_fnnls_of_linearSystem`: compatibility of the linear PDE system.
- `Papers.arxiv_2302_05108.eigenRecursor`, `conservedIntegral`: recursion for conserved
  densities and explicit formulas for `I_1`, `I_2`, `I_3`.
- `Papers.arxiv_2302_05108.glLaxL`, `glLaxB`, `linLaxL`, `linLaxB`, `linLaxL_eq_glLaxL`,
  `linLaxB_eq_glLaxB`: equivalence of Lax pairs.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v2`):
  Section 1.1–1.2 (`(1.1a)`–`(1.1c)`, `(1.2)`, `(1.3)`–`(1.6)`) and
  Appendix A.1–A.3 (`(A.1)`–`(A.30)`).

## Formalization Notes

- Intermediate print typos in `(A.3)` (`2\sigma` instead of `\sigma`), `(A.4)` (`(1-iH)` instead
  of `(1+iH)` in the `\sigma\psi^-` term), and `(A.26)` (`u^* u \phi` instead of `u^* \phi`
  inside `(T_u T_{u^*})^2 \phi`); the resulting equations `(A.4)`-consequence and `(A.27)`–`(A.29)`
  in the source are exact and formalized cleanly here.
-/

namespace Papers.arxiv_2302_05108

open Complex Filter MeasureTheory Topology

public noncomputable section

private lemma i_sq_eq : Complex.I ^ 2 = -1 := by
  rw [sq, Complex.I_mul_I]

private lemma conj_mul_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, ofReal_pow]

private lemma deriv_eq_zero_of_zero {f f' : ℝ → ℂ} (hf : ∀ x, f x = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) : f' x = 0 := by
  have h1 := congrArg (fun g ↦ deriv g x) (funext hf)
  simp only [deriv_const'] at h1
  rw [(hd x).deriv] at h1
  exact h1

/-! ### Section 1.1: Hilbert transform, Hardy projections, and nonlocal NLS equations -/

/-- Hilbert transform on the real line `(1.1b)` with `(y - x)` in the denominator. -/
def hilbertTransform (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.hilbertTransformPV u x

theorem hilbertTransform_def :
    hilbertTransform = fun u x ↦ -Complex.hilbertTransformPV u x := by
  unfold hilbertTransform; rfl

@[simp]
theorem hilbertTransform_apply (u : ℝ → ℂ) (x : ℝ) :
    hilbertTransform u x = -Complex.hilbertTransformPV u x := by
  unfold hilbertTransform; rfl

/-- Positive Hardy projection operator `P_+ = (1 / 2) (1 - i H)`. -/
def hardyProjPlus (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (u x - Complex.I * H u x)

@[simp]
theorem hardyProjPlus_apply (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (x : ℝ) :
    hardyProjPlus H u x = (1 / 2 : ℂ) * (u x - Complex.I * H u x) := by
  unfold hardyProjPlus; rfl

/-- Negative Hardy projection operator `P_- = -(1 / 2) (1 + i H)`. -/
def hardyProjMinus (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / 2 : ℂ) * (u x + Complex.I * H u x)

@[simp]
theorem hardyProjMinus_apply (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (x : ℝ) :
    hardyProjMinus H u x = -(1 / 2 : ℂ) * (u x + Complex.I * H u x) := by
  unfold hardyProjMinus; rfl

/-- Decomposition `P_+ u - P_- u = u`. -/
theorem hardyProjPlus_sub_hardyProjMinus (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (x : ℝ) :
    hardyProjPlus H u x - hardyProjMinus H u x = u x := by
  simp only [hardyProjPlus_apply, hardyProjMinus_apply]
  ring

/-- Action of `P_+` on positive-frequency Fourier modes `e^{i k x}` (`k > 0`). -/
theorem hardyProjPlus_fourierMode_pos {H : (ℝ → ℂ) → (ℝ → ℂ)} {k x : ℝ} (hk : 0 < k)
    (hH : H (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      Complex.I * (Real.sign k : ℂ) * Complex.exp (Complex.I * k * x)) :
    hardyProjPlus H (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      Complex.exp (Complex.I * k * x) := by
  simp only [hardyProjPlus_apply, hH, Real.sign_of_pos hk, ofReal_one]
  linear_combination -(1 / 2 : ℂ) * Complex.exp (Complex.I * k * x) * i_sq_eq

/-- Action of `P_+` on negative-frequency Fourier modes `e^{i k x}` (`k < 0`). -/
theorem hardyProjPlus_fourierMode_neg {H : (ℝ → ℂ) → (ℝ → ℂ)} {k x : ℝ} (hk : k < 0)
    (hH : H (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      Complex.I * (Real.sign k : ℂ) * Complex.exp (Complex.I * k * x)) :
    hardyProjPlus H (fun y ↦ Complex.exp (Complex.I * k * y)) x = 0 := by
  simp only [hardyProjPlus_apply, hH, Real.sign_of_neg hk, ofReal_neg, ofReal_one]
  linear_combination (1 / 2 : ℂ) * Complex.exp (Complex.I * k * x) * i_sq_eq

/-- Action of `P_+` on the zero-frequency Fourier mode (`k = 0`). -/
theorem hardyProjPlus_fourierMode_zero {H : (ℝ → ℂ) → (ℝ → ℂ)} {x : ℝ}
    (hH : H (fun y : ℝ ↦ Complex.exp (Complex.I * (0 : ℝ) * y)) x =
      Complex.I * (Real.sign 0 : ℂ) * Complex.exp (Complex.I * (0 : ℝ) * x)) :
    hardyProjPlus H (fun y : ℝ ↦ Complex.exp (Complex.I * (0 : ℝ) * y)) x = (1 / 2 : ℂ) := by
  rw [hardyProjPlus_apply, hH]
  simp

/-- Action of `P_-` on positive-frequency Fourier modes `e^{i k x}` (`k > 0`). -/
theorem hardyProjMinus_fourierMode_pos {H : (ℝ → ℂ) → (ℝ → ℂ)} {k x : ℝ} (hk : 0 < k)
    (hH : H (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      Complex.I * (Real.sign k : ℂ) * Complex.exp (Complex.I * k * x)) :
    hardyProjMinus H (fun y ↦ Complex.exp (Complex.I * k * y)) x = 0 := by
  simp only [hardyProjMinus_apply, hH, Real.sign_of_pos hk, ofReal_one]
  linear_combination -(1 / 2 : ℂ) * Complex.exp (Complex.I * k * x) * i_sq_eq

/-- Action of `P_-` on negative-frequency Fourier modes `e^{i k x}` (`k < 0`). -/
theorem hardyProjMinus_fourierMode_neg {H : (ℝ → ℂ) → (ℝ → ℂ)} {k x : ℝ} (hk : k < 0)
    (hH : H (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      Complex.I * (Real.sign k : ℂ) * Complex.exp (Complex.I * k * x)) :
    hardyProjMinus H (fun y ↦ Complex.exp (Complex.I * k * y)) x =
      -Complex.exp (Complex.I * k * x) := by
  simp only [hardyProjMinus_apply, hH, Real.sign_of_neg hk, ofReal_neg, ofReal_one]
  linear_combination (1 / 2 : ℂ) * Complex.exp (Complex.I * k * x) * i_sq_eq

/-- Residual `i u_t - u_xx + i u (1 - i H)(|u|^2)_x` of the focusing nonlocal NLS equation. -/
def fnnlsResidual (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ u x s) t -
    deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
    Complex.I * u x t *
      (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x -
        Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x)

@[simp]
theorem fnnlsResidual_apply (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    fnnlsResidual H u x t =
      Complex.I * deriv (fun s ↦ u x s) t -
        deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
        Complex.I * u x t *
          (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x -
            Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x) := by
  unfold fnnlsResidual; rfl

/-- Predicate stating that `u` solves the focusing nonlocal NLS equation everywhere. -/
def IsFnnlsSolution (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, fnnlsResidual H u x t = 0

theorem IsFnnlsSolution_def :
    IsFnnlsSolution = fun H u ↦ ∀ x t, fnnlsResidual H u x t = 0 := by
  unfold IsFnnlsSolution; rfl

/-- Equivalent form `u_t + i u_xx + u (1 - i H)(|u|^2)_x = 0` of the focusing nonlocal NLS
equation. -/
theorem fnnlsResidual_eq_zero_iff (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    fnnlsResidual H u x t = 0 ↔
      deriv (fun s ↦ u x s) t +
        Complex.I * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
        u x t *
          (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x -
            Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x) = 0 := by
  simp only [fnnlsResidual_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : Complex.I * (Complex.I * deriv (fun s ↦ u x s) t -
        deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
        Complex.I * u x t * (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x -
          Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x)) = 0 := by
      rw [h, mul_zero]
    linear_combination -hmul + (deriv (fun s ↦ u x s) t + u x t *
      (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x -
        Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x)) * i_sq_eq
  · have hmul : Complex.I * (deriv (fun s ↦ u x s) t +
        Complex.I * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
        u x t * (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x -
          Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x)) = 0 := by
      rw [h, mul_zero]
    linear_combination hmul - deriv (fun y ↦ deriv (fun z ↦ u z t) y) x * i_sq_eq

/-- Residual `i u_t - u_xx - i u (1 - i H)(|u|^2)_x` of the defocusing nonlocal NLS equation. -/
def defocusingFnnlsResidual (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * deriv (fun s ↦ u x s) t -
    deriv (fun y ↦ deriv (fun z ↦ u z t) y) x -
    Complex.I * u x t *
      (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x -
        Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x)

@[simp]
theorem defocusingFnnlsResidual_apply (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    defocusingFnnlsResidual H u x t =
      Complex.I * deriv (fun s ↦ u x s) t -
        deriv (fun y ↦ deriv (fun z ↦ u z t) y) x -
        Complex.I * u x t *
          (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x -
            Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x) := by
  unfold defocusingFnnlsResidual; rfl

/-- Predicate stating that `u` solves the defocusing nonlocal NLS equation everywhere. -/
def IsDefocusingFnnlsSolution (H : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, defocusingFnnlsResidual H u x t = 0

theorem IsDefocusingFnnlsSolution_def :
    IsDefocusingFnnlsSolution = fun H u ↦ ∀ x t, defocusingFnnlsResidual H u x t = 0 := by
  unfold IsDefocusingFnnlsSolution; rfl

/-! ### Section 1.2 & Appendix A.1: Linear PDE system and compatibility conditions -/

/-- Residual `i φ_x + λ φ + u ψ^+` of the spatial linear equation `(1.3)`. -/
def linearEq13 (lam u ψp φ φx : ℂ) : ℂ :=
  Complex.I * φx + lam * φ + u * ψp

@[simp]
theorem linearEq13_apply (lam u ψp φ φx : ℂ) :
    linearEq13 lam u ψp φ φx = Complex.I * φx + lam * φ + u * ψp := by
  unfold linearEq13; rfl

/-- Residual `ψ^+ - σ ψ^- - u^* φ` of the algebraic coupling relation `(1.4)`. -/
def linearEq14 (sig u φ ψp ψm : ℂ) : ℂ :=
  ψp - sig * ψm - starRingEnd ℂ u * φ

@[simp]
theorem linearEq14_apply (sig u φ ψp ψm : ℂ) :
    linearEq14 sig u φ ψp ψm = ψp - sig * ψm - starRingEnd ℂ u * φ := by
  unfold linearEq14; rfl

/-- Residual `i φ_t - 2 i λ φ_x + φ_xx - 2 i u_x ψ^+ - κ φ` of `(1.5)`. -/
def linearEq15 (lam kap ux ψp φ φx φxx φt : ℂ) : ℂ :=
  Complex.I * φt - 2 * Complex.I * lam * φx + φxx - 2 * Complex.I * ux * ψp - kap * φ

@[simp]
theorem linearEq15_apply (lam kap ux ψp φ φx φxx φt : ℂ) :
    linearEq15 lam kap ux ψp φ φx φxx φt =
      Complex.I * φt - 2 * Complex.I * lam * φx + φxx - 2 * Complex.I * ux * ψp - kap * φ := by
  unfold linearEq15; rfl

/-- Residual `i ψ^+_t - 2 i λ ψ^+_x + ψ^+_xx - i [(1 - i H)(|u|^2)_x - i κ] ψ^+` of `(1.6)`. -/
def linearEq16Plus (lam kap hPlusAbsSqx ψp ψpx ψpxx ψpt : ℂ) : ℂ :=
  Complex.I * ψpt - 2 * Complex.I * lam * ψpx + ψpxx -
    Complex.I * (hPlusAbsSqx - Complex.I * kap) * ψp

@[simp]
theorem linearEq16Plus_apply (lam kap hPlusAbsSqx ψp ψpx ψpxx ψpt : ℂ) :
    linearEq16Plus lam kap hPlusAbsSqx ψp ψpx ψpxx ψpt =
      Complex.I * ψpt - 2 * Complex.I * lam * ψpx + ψpxx -
        Complex.I * (hPlusAbsSqx - Complex.I * kap) * ψp := by
  unfold linearEq16Plus; rfl

/-- Residual `i ψ^-_t - 2 i λ ψ^-_x + ψ^-_xx - i [(-1 - i H)(|u|^2)_x - i κ] ψ^-` of `(1.6)`. -/
def linearEq16Minus (lam kap hMinusAbsSqx ψm ψmx ψmxx ψmt : ℂ) : ℂ :=
  Complex.I * ψmt - 2 * Complex.I * lam * ψmx + ψmxx -
    Complex.I * (hMinusAbsSqx - Complex.I * kap) * ψm

@[simp]
theorem linearEq16Minus_apply (lam kap hMinusAbsSqx ψm ψmx ψmxx ψmt : ℂ) :
    linearEq16Minus lam kap hMinusAbsSqx ψm ψmx ψmxx ψmt =
      Complex.I * ψmt - 2 * Complex.I * lam * ψmx + ψmxx -
        Complex.I * (hMinusAbsSqx - Complex.I * kap) * ψm := by
  unfold linearEq16Minus; rfl

/-- Algebraic compatibility identity `(A.1)`–`(A.2)` at a point: from `(1.3)`, `(1.5)`, and
`(1.6)` for `ψ^+`, the focusing nonlocal NLS equation holds whenever `ψ^+ ≠ 0`. -/
theorem compatibility_fnnls_jet {lam kap u ux uxx ut hPlusAbsSqx : ℂ}
    {φ φx φxx φxxx φt φxt ψp ψpx ψpxx ψpt : ℂ}
    (h13 : linearEq13 lam u ψp φ φx = 0)
    (h13x : Complex.I * φxx + lam * φx + ux * ψp + u * ψpx = 0)
    (h13xx : Complex.I * φxxx + lam * φxx + uxx * ψp + 2 * ux * ψpx + u * ψpxx = 0)
    (h13t : Complex.I * φxt + lam * φt + ut * ψp + u * ψpt = 0)
    (h15 : linearEq15 lam kap ux ψp φ φx φxx φt = 0)
    (h15x : Complex.I * φxt - 2 * Complex.I * lam * φxx + φxxx -
      2 * Complex.I * (uxx * ψp + ux * ψpx) - kap * φx = 0)
    (h16p : linearEq16Plus lam kap hPlusAbsSqx ψp ψpx ψpxx ψpt = 0)
    (hψp : ψp ≠ 0) :
    ut + Complex.I * uxx + u * hPlusAbsSqx = 0 := by
  simp only [linearEq13_apply, linearEq15_apply, linearEq16Plus_apply] at h13 h15 h16p
  have hprod : (ut + Complex.I * uxx + u * hPlusAbsSqx) * ψp = 0 := by
    linear_combination
      h13t - h15x + Complex.I * lam * h15 + Complex.I * u * h16p -
      Complex.I * h13xx - 2 * lam * h13x + Complex.I * kap * h13 +
      (-lam * φt + 2 * lam ^ 2 * φx - u * ψpt + 2 * lam * u * ψpx +
        u * hPlusAbsSqx * ψp - Complex.I * u * kap * ψp + φxxx - kap * φx +
        2 * lam * ux * ψp) * i_sq_eq
  exact (mul_eq_zero.mp hprod).resolve_right hψp

/-- Algebraic compatibility identity `(A.3)`–`(A.4)` at a point: from `(1.3)`, `(1.4)`, `(1.5)`,
and `(1.6)` for `ψ^±`, the complex conjugate of the focusing nonlocal NLS equation holds whenever
`φ ≠ 0`. -/
theorem compatibility_conj_fnnls_jet {sig lam kap u ux uConj uxConj uxxConj utConj : ℂ}
    {absSqx hAbsSqx φ φx φxx φt ψp ψpx ψpxx ψpt ψm ψmx ψmxx ψmt : ℂ}
    (habs : absSqx = uxConj * u + uConj * ux)
    (h13 : linearEq13 lam u ψp φ φx = 0)
    (h14 : ψp - sig * ψm - uConj * φ = 0)
    (h14x : ψpx - sig * ψmx - (uxConj * φ + uConj * φx) = 0)
    (h14xx : ψpxx - sig * ψmxx - (uxxConj * φ + 2 * uxConj * φx + uConj * φxx) = 0)
    (h14t : ψpt - sig * ψmt - (utConj * φ + uConj * φt) = 0)
    (h15 : linearEq15 lam kap ux ψp φ φx φxx φt = 0)
    (h16p : linearEq16Plus lam kap (absSqx - Complex.I * hAbsSqx) ψp ψpx ψpxx ψpt = 0)
    (h16m : linearEq16Minus lam kap (-absSqx - Complex.I * hAbsSqx) ψm ψmx ψmxx ψmt = 0)
    (hφ : φ ≠ 0) :
    -utConj + Complex.I * uxxConj - uConj * (absSqx + Complex.I * hAbsSqx) = 0 := by
  simp only [linearEq13_apply, linearEq15_apply, linearEq16Plus_apply,
    linearEq16Minus_apply] at h13 h15 h16p h16m
  have hprod :
      (-utConj + Complex.I * uxxConj - uConj * (absSqx + Complex.I * hAbsSqx)) * φ = 0 := by
    linear_combination
      h14t + Complex.I * h16p - Complex.I * sig * h16m - Complex.I * uConj * h15 -
      Complex.I * h14xx - 2 * lam * h14x - 2 * uxConj * h13 - 2 * ψp * habs +
      (absSqx + Complex.I * hAbsSqx + Complex.I * kap) * h14 +
      (-ψpt + 2 * lam * ψpx + (absSqx - Complex.I * hAbsSqx - Complex.I * kap) * ψp +
        sig * ψmt - 2 * lam * sig * ψmx -
        sig * (-absSqx - Complex.I * hAbsSqx - Complex.I * kap) * ψm +
        uConj * φt - 2 * lam * uConj * φx - 2 * uConj * ux * ψp) * i_sq_eq
  exact (mul_eq_zero.mp hprod).resolve_right hφ

private lemma deriv_fst_eq_fderiv {f : ℝ → ℝ → ℂ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, t)) :
    deriv (fun y ↦ f y t) x = fderiv ℝ (Function.uncurry f) (x, t) (1, 0) := by
  have hcomp := (hf.hasFDerivAt.comp x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))).hasDerivAt
  rw [show (fun y ↦ f y t) = Function.uncurry f ∘ fun y ↦ (y, t) from rfl, hcomp.deriv]
  simp

private lemma deriv_snd_eq_fderiv {f : ℝ → ℝ → ℂ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, t)) :
    deriv (fun s ↦ f x s) t = fderiv ℝ (Function.uncurry f) (x, t) (0, 1) := by
  have hcomp : HasDerivAt (fun s ↦ f x s)
      ((fderiv ℝ (Function.uncurry f) (x, t) ∘SL
        ((ContinuousLinearMap.toSpanSingleton ℝ 0).prod
          (ContinuousLinearMap.toSpanSingleton ℝ 1))) 1) t :=
    (hf.hasFDerivAt.comp t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).hasDerivAt
  rw [hcomp.deriv]
  simp

private lemma mixed_partial_comm {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (x t : ℝ) :
    deriv (fun s ↦ deriv (fun y ↦ f y s) x) t = deriv (fun y ↦ deriv (fun s ↦ f y s) t) x := by
  have hdiff : ∀ p, DifferentiableAt ℝ (Function.uncurry f) p :=
    fun p ↦ (hf.differentiable (by simp)).differentiableAt
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry f) := hf
  rw [contDiff_succ_iff_fderiv] at h2
  have hfd := h2.2.2
  rw [show (fun s ↦ deriv (fun y ↦ f y s) x) = fun s ↦ fderiv ℝ (Function.uncurry f) (x, s) (1, 0)
        from funext fun s ↦ deriv_fst_eq_fderiv (hdiff (x, s)),
      show (fun y ↦ deriv (fun s ↦ f y s) t) = fun y ↦ fderiv ℝ (Function.uncurry f) (y, t) (0, 1)
        from funext fun y ↦ deriv_snd_eq_fderiv (hdiff (y, t))]
  have hd1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (Function.uncurry f) (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (0, 1) (1, 0)) t := by
    have happ : HasFDerivAt (fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L (1, 0))
        (ContinuousLinearMap.apply ℝ ℂ (1, 0)) (fderiv ℝ (Function.uncurry f) (x, t)) :=
      (ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt
    have hcomp := happ.comp (x, t) ((hfd.differentiable (by simp)).differentiableAt.hasFDerivAt)
    have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (Function.uncurry f) (x, s) (1, 0))
        ((((ContinuousLinearMap.apply ℝ ℂ (1, 0)) ∘SL
          fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t)) ∘SL
          ((ContinuousLinearMap.toSpanSingleton ℝ 0).prod
            (ContinuousLinearMap.toSpanSingleton ℝ 1))) 1) t :=
      (hcomp.comp t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).hasDerivAt
    exact h1.congr_deriv (by simp)
  have hd2 : HasDerivAt (fun y : ℝ ↦ fderiv ℝ (Function.uncurry f) (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, t) (1, 0) (0, 1)) x := by
    have happ : HasFDerivAt (fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L (0, 1))
        (ContinuousLinearMap.apply ℝ ℂ (0, 1)) (fderiv ℝ (Function.uncurry f) (x, t)) :=
      (ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt
    have hcomp := happ.comp (x, t) ((hfd.differentiable (by simp)).differentiableAt.hasFDerivAt)
    have h1 := (hcomp.comp x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))).hasDerivAt
    have h2' : HasDerivAt (fun y : ℝ ↦ fderiv ℝ (Function.uncurry f) (y, t) (0, 1)) _ x := h1
    exact h2'.congr_deriv (by simp)
  rw [hd1.deriv, hd2.deriv]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

private lemma contDiff_partial_fst {f : ℝ → ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ ((n : ℕ) + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry fun y s ↦ deriv (fun z ↦ f z s) y) := by
  have heq : (Function.uncurry fun y s ↦ deriv (fun z ↦ f z s) y) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p (1, 0) :=
    funext fun p ↦ deriv_fst_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)
  rw [heq]
  rw [contDiff_succ_iff_fderiv] at hf
  exact (ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp hf.2.2

private lemma diffAt_fst_slice {f : ℝ → ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ ((n : ℕ) + 1) (Function.uncurry f)) (y t : ℝ) :
    DifferentiableAt ℝ (fun z ↦ f z t) y :=
  ((hf.differentiable (by simp)).comp
    (differentiable_id.prodMk (differentiable_const t))).differentiableAt

private lemma diffAt_snd_slice {f : ℝ → ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ ((n : ℕ) + 1) (Function.uncurry f)) (x s : ℝ) :
    DifferentiableAt ℝ (fun r ↦ f x r) s :=
  ((hf.differentiable (by simp)).comp
    ((differentiable_const x).prodMk differentiable_id)).differentiableAt

private lemma diffAt_snd_deriv_fst_slice {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ 3 (Function.uncurry f)) (y t : ℝ) :
    DifferentiableAt ℝ (fun z ↦ deriv (fun r ↦ f z r) t) y := by
  rw [show (fun z ↦ deriv (fun r ↦ f z r) t) = fun z ↦ fderiv ℝ (Function.uncurry f) (z, t) (0, 1)
    from funext fun z ↦ deriv_snd_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
  have h3 : ContDiff ℝ ((2 : ℕ) + 1) (Function.uncurry f) := hf
  rw [contDiff_succ_iff_fderiv] at h3
  exact (((ContinuousLinearMap.apply ℝ ℂ (0, 1)).contDiff.comp h3.2.2).differentiable
    (by simp)).differentiableAt.comp y (differentiableAt_id.prodMk (differentiableAt_const t))

/-- Full PDE compatibility theorem (Appendix A.1): if `C^3` fields `u, φ, ψ^+` solve `(1.3)`,
`(1.5)`, and `(1.6)` for `ψ^+` everywhere on `ℝ × ℝ`, and `ψ^+(x, t) ≠ 0`, then `u` satisfies the
focusing nonlocal NLS equation `(1.1a)` at `(x, t)`. -/
theorem compatibility_fnnls_of_linearSystem {H : (ℝ → ℂ) → (ℝ → ℂ)} {lam kap : ℂ}
    {u φ ψp : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ 3 (Function.uncurry u))
    (hφ : ContDiff ℝ 3 (Function.uncurry φ))
    (hψp : ContDiff ℝ 3 (Function.uncurry ψp))
    (heq13 : ∀ y s, linearEq13 lam (u y s) (ψp y s) (φ y s) (deriv (fun z ↦ φ z s) y) = 0)
    (heq15 : ∀ y s, linearEq15 lam kap (deriv (fun z ↦ u z s) y) (ψp y s) (φ y s)
      (deriv (fun z ↦ φ z s) y) (deriv (fun z ↦ deriv (fun w ↦ φ w s) z) y)
      (deriv (fun r ↦ φ y r) s) = 0)
    (heq16p : ∀ y s, linearEq16Plus lam kap
      (deriv (fun z ↦ (Complex.normSq (u z s) : ℂ)) y -
        Complex.I * H (fun z ↦ deriv (fun w ↦ (Complex.normSq (u w s) : ℂ)) z) y)
      (ψp y s) (deriv (fun z ↦ ψp z s) y)
      (deriv (fun z ↦ deriv (fun w ↦ ψp w s) z) y)
      (deriv (fun r ↦ ψp y r) s) = 0)
    {x t : ℝ} (hψp_ne : ψp x t ≠ 0) :
    fnnlsResidual H u x t = 0 := by
  have hu1 := contDiff_partial_fst (n := 2) hu
  have hφ1 := contDiff_partial_fst (n := 2) hφ
  have hφ2 := contDiff_partial_fst (n := 1) hφ1
  have hψp1 := contDiff_partial_fst (n := 2) hψp
  have h13x_all : ∀ y, Complex.I * deriv (fun z ↦ deriv (fun w ↦ φ w t) z) y +
      lam * deriv (fun z ↦ φ z t) y +
      (deriv (fun z ↦ u z t) y * ψp y t + u y t * deriv (fun z ↦ ψp z t) y) = 0 :=
    fun y ↦ deriv_eq_zero_of_zero (fun z ↦ heq13 z t) (fun z ↦ by
      simp only [linearEq13_apply]
      exact (((diffAt_fst_slice (n := 1) hφ1 z t).hasDerivAt.const_mul Complex.I).fun_add
        ((diffAt_fst_slice (n := 2) hφ z t).hasDerivAt.const_mul lam)).fun_add
        ((diffAt_fst_slice (n := 2) hu z t).hasDerivAt.fun_mul
          (diffAt_fst_slice (n := 2) hψp z t).hasDerivAt)) y
  have h13xx : Complex.I * deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ φ w t) z) y) x +
      lam * deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x +
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x * ψp x t +
      2 * deriv (fun y ↦ u y t) x * deriv (fun y ↦ ψp y t) x +
      u x t * deriv (fun y ↦ deriv (fun z ↦ ψp z t) y) x = 0 := by
    have hd := deriv_eq_zero_of_zero h13x_all (fun y ↦
      (((diffAt_fst_slice (n := 0) hφ2 y t).hasDerivAt.const_mul Complex.I).fun_add
        ((diffAt_fst_slice (n := 1) hφ1 y t).hasDerivAt.const_mul lam)).fun_add
        (((diffAt_fst_slice (n := 1) hu1 y t).hasDerivAt.fun_mul
          (diffAt_fst_slice (n := 2) hψp y t).hasDerivAt).fun_add
          ((diffAt_fst_slice (n := 2) hu y t).hasDerivAt.fun_mul
            (diffAt_fst_slice (n := 1) hψp1 y t).hasDerivAt))) x
    linear_combination hd
  have h13t : Complex.I * deriv (fun y ↦ deriv (fun s ↦ φ y s) t) x +
      lam * deriv (fun s ↦ φ x s) t +
      deriv (fun s ↦ u x s) t * ψp x t + u x t * deriv (fun s ↦ ψp x s) t = 0 := by
    have hd := deriv_eq_zero_of_zero (fun s ↦ heq13 x s) (fun s ↦ by
      simp only [linearEq13_apply]
      exact (((diffAt_snd_slice (n := 1) hφ1 x s).hasDerivAt.const_mul Complex.I).fun_add
        ((diffAt_snd_slice (n := 2) hφ x s).hasDerivAt.const_mul lam)).fun_add
        ((diffAt_snd_slice (n := 2) hu x s).hasDerivAt.fun_mul
          (diffAt_snd_slice (n := 2) hψp x s).hasDerivAt)) t
    have hφ2d : ContDiff ℝ 2 (Function.uncurry φ) := hφ.of_le (by decide)
    rw [mixed_partial_comm hφ2d x t] at hd
    linear_combination hd
  have h15x : Complex.I * deriv (fun y ↦ deriv (fun s ↦ φ y s) t) x -
      2 * Complex.I * lam * deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x +
      deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ φ w t) z) y) x -
      2 * Complex.I * (deriv (fun y ↦ deriv (fun z ↦ u z t) y) x * ψp x t +
        deriv (fun y ↦ u y t) x * deriv (fun y ↦ ψp y t) x) -
      kap * deriv (fun y ↦ φ y t) x = 0 := by
    have h15_eq : ∀ y, Complex.I * deriv (fun r ↦ φ y r) t -
        (2 * Complex.I * lam) * deriv (fun z ↦ φ z t) y +
        deriv (fun z ↦ deriv (fun w ↦ φ w t) z) y -
        (2 * Complex.I) * (deriv (fun z ↦ u z t) y * ψp y t) -
        kap * φ y t = 0 := by
      intro y
      have hy := heq15 y t
      simp only [linearEq15_apply] at hy
      linear_combination hy
    exact deriv_eq_zero_of_zero h15_eq (fun y ↦
      (((((diffAt_snd_deriv_fst_slice hφ y t).hasDerivAt.const_mul Complex.I).fun_sub
        ((diffAt_fst_slice (n := 1) hφ1 y t).hasDerivAt.const_mul (2 * Complex.I * lam))).fun_add
        (diffAt_fst_slice (n := 0) hφ2 y t).hasDerivAt).fun_sub
        (((diffAt_fst_slice (n := 1) hu1 y t).hasDerivAt.fun_mul
          (diffAt_fst_slice (n := 2) hψp y t).hasDerivAt).const_mul (2 * Complex.I))).fun_sub
        ((diffAt_fst_slice (n := 2) hφ y t).hasDerivAt.const_mul kap)) x
  have h13x : Complex.I * deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x +
      lam * deriv (fun y ↦ φ y t) x +
      deriv (fun y ↦ u y t) x * ψp x t + u x t * deriv (fun y ↦ ψp y t) x = 0 := by
    linear_combination h13x_all x
  rw [fnnlsResidual_eq_zero_iff]
  exact compatibility_fnnls_jet (heq13 x t) h13x h13xx h13t (heq15 x t) h15x (heq16p x t) hψp_ne

private lemma hasDerivAt_conj {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ starRingEnd ℂ (g y)) (starRingEnd ℂ g') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hg

/-- Full PDE compatibility theorem (Appendix A.1, `(A.3)`–`(A.4)`): if `C^2` fields
`u, φ, ψ^+, ψ^-` solve `(1.3)`–`(1.6)` everywhere on `ℝ × ℝ`, and `φ(x, t) ≠ 0`, then `u^*`
satisfies the complex conjugate of the focusing nonlocal NLS equation at `(x, t)`. -/
theorem compatibility_conj_fnnls_of_linearSystem {H : (ℝ → ℂ) → (ℝ → ℂ)} {sig lam kap : ℂ}
    {u φ ψp ψm : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hψp : ContDiff ℝ 2 (Function.uncurry ψp))
    (hψm : ContDiff ℝ 2 (Function.uncurry ψm))
    (heq13 : ∀ y s, linearEq13 lam (u y s) (ψp y s) (φ y s) (deriv (fun z ↦ φ z s) y) = 0)
    (heq14 : ∀ y s, linearEq14 sig (u y s) (φ y s) (ψp y s) (ψm y s) = 0)
    (heq15 : ∀ y s, linearEq15 lam kap (deriv (fun z ↦ u z s) y) (ψp y s) (φ y s)
      (deriv (fun z ↦ φ z s) y) (deriv (fun z ↦ deriv (fun w ↦ φ w s) z) y)
      (deriv (fun r ↦ φ y r) s) = 0)
    (heq16p : ∀ y s, linearEq16Plus lam kap
      (deriv (fun z ↦ (Complex.normSq (u z s) : ℂ)) y -
        Complex.I * H (fun z ↦ deriv (fun w ↦ (Complex.normSq (u w s) : ℂ)) z) y)
      (ψp y s) (deriv (fun z ↦ ψp z s) y)
      (deriv (fun z ↦ deriv (fun w ↦ ψp w s) z) y)
      (deriv (fun r ↦ ψp y r) s) = 0)
    (heq16m : ∀ y s, linearEq16Minus lam kap
      (-deriv (fun z ↦ (Complex.normSq (u z s) : ℂ)) y -
        Complex.I * H (fun z ↦ deriv (fun w ↦ (Complex.normSq (u w s) : ℂ)) z) y)
      (ψm y s) (deriv (fun z ↦ ψm z s) y)
      (deriv (fun z ↦ deriv (fun w ↦ ψm w s) z) y)
      (deriv (fun r ↦ ψm y r) s) = 0)
    {x t : ℝ} (hφ_ne : φ x t ≠ 0) :
    -starRingEnd ℂ (deriv (fun s ↦ u x s) t) +
      Complex.I * starRingEnd ℂ (deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) -
      starRingEnd ℂ (u x t) *
        (deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x +
          Complex.I * H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z t) : ℂ)) y) x) = 0 := by
  have hu1 := contDiff_partial_fst (n := 1) hu
  have hφ1 := contDiff_partial_fst (n := 1) hφ
  have hψp1 := contDiff_partial_fst (n := 1) hψp
  have hψm1 := contDiff_partial_fst (n := 1) hψm
  have habs : deriv (fun y ↦ (Complex.normSq (u y t) : ℂ)) x =
      starRingEnd ℂ (deriv (fun y ↦ u y t) x) * u x t +
        starRingEnd ℂ (u x t) * deriv (fun y ↦ u y t) x := by
    have hfn : (fun y ↦ (Complex.normSq (u y t) : ℂ)) =
        fun y ↦ starRingEnd ℂ (u y t) * u y t :=
      funext fun y ↦ (conj_mul_eq_normSq (u y t)).symm
    rw [hfn]
    exact ((hasDerivAt_conj (diffAt_fst_slice (n := 1) hu x t).hasDerivAt).fun_mul
      (diffAt_fst_slice (n := 1) hu x t).hasDerivAt).deriv
  have h14x_all : ∀ y, deriv (fun z ↦ ψp z t) y - sig * deriv (fun z ↦ ψm z t) y -
      (starRingEnd ℂ (deriv (fun z ↦ u z t) y) * φ y t +
        starRingEnd ℂ (u y t) * deriv (fun z ↦ φ z t) y) = 0 :=
    fun y ↦ deriv_eq_zero_of_zero (fun z ↦ heq14 z t) (fun z ↦ by
      simp only [linearEq14_apply]
      exact ((diffAt_fst_slice (n := 1) hψp z t).hasDerivAt.fun_sub
        ((diffAt_fst_slice (n := 1) hψm z t).hasDerivAt.const_mul sig)).fun_sub
        ((hasDerivAt_conj (diffAt_fst_slice (n := 1) hu z t).hasDerivAt).fun_mul
          (diffAt_fst_slice (n := 1) hφ z t).hasDerivAt)) y
  have h14xx : deriv (fun y ↦ deriv (fun z ↦ ψp z t) y) x -
      sig * deriv (fun y ↦ deriv (fun z ↦ ψm z t) y) x -
      (starRingEnd ℂ (deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) * φ x t +
        2 * starRingEnd ℂ (deriv (fun y ↦ u y t) x) * deriv (fun y ↦ φ y t) x +
        starRingEnd ℂ (u x t) * deriv (fun y ↦ deriv (fun z ↦ φ z t) y) x) = 0 := by
    have hd := deriv_eq_zero_of_zero h14x_all (fun y ↦
      ((diffAt_fst_slice (n := 0) hψp1 y t).hasDerivAt.fun_sub
        ((diffAt_fst_slice (n := 0) hψm1 y t).hasDerivAt.const_mul sig)).fun_sub
        (((hasDerivAt_conj (diffAt_fst_slice (n := 0) hu1 y t).hasDerivAt).fun_mul
          (diffAt_fst_slice (n := 1) hφ y t).hasDerivAt).fun_add
          ((hasDerivAt_conj (diffAt_fst_slice (n := 1) hu y t).hasDerivAt).fun_mul
            (diffAt_fst_slice (n := 0) hφ1 y t).hasDerivAt))) x
    linear_combination hd
  have h14t : deriv (fun s ↦ ψp x s) t - sig * deriv (fun s ↦ ψm x s) t -
      (starRingEnd ℂ (deriv (fun s ↦ u x s) t) * φ x t +
        starRingEnd ℂ (u x t) * deriv (fun s ↦ φ x s) t) = 0 :=
    deriv_eq_zero_of_zero (fun s ↦ heq14 x s) (fun s ↦ by
      simp only [linearEq14_apply]
      exact ((diffAt_snd_slice (n := 1) hψp x s).hasDerivAt.fun_sub
        ((diffAt_snd_slice (n := 1) hψm x s).hasDerivAt.const_mul sig)).fun_sub
        ((hasDerivAt_conj (diffAt_snd_slice (n := 1) hu x s).hasDerivAt).fun_mul
          (diffAt_snd_slice (n := 1) hφ x s).hasDerivAt)) t
  have h14_0 := heq14 x t
  simp only [linearEq14_apply] at h14_0
  exact compatibility_conj_fnnls_jet habs (heq13 x t) h14_0 (h14x_all x) h14xx h14t
    (heq15 x t) (heq16p x t) (heq16m x t) hφ_ne

/-! ### Appendix A.2: Conservation laws -/

/-- From `(A.6)` (`ψ^+ - ψ^- - u^* φ = 0`) and the projection properties `P_+(ψ^+ - 1) = ψ^+ - 1`
and `P_+(ψ^- - 1) = 0`, we obtain `ψ^+ = 1 + P_+(u^* φ)`. -/
theorem hardyProjPlus_psiPlus_of_linear14 {Pplus : (ℝ → ℂ) → (ℝ → ℂ)}
    (hP_sub : ∀ f g x, Pplus (fun y ↦ f y - g y) x = Pplus f x - Pplus g x)
    {u φ ψp ψm : ℝ → ℂ}
    (h14 : ∀ y, linearEq14 1 (u y) (φ y) (ψp y) (ψm y) = 0)
    (hP_p : ∀ x, Pplus (fun y ↦ ψp y - 1) x = ψp x - 1)
    (hP_m : ∀ x, Pplus (fun y ↦ ψm y - 1) x = 0) (x : ℝ) :
    ψp x = 1 + Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x := by
  have heq : (fun y ↦ starRingEnd ℂ (u y) * φ y) = fun y ↦ (ψp y - 1) - (ψm y - 1) := by
    ext y
    have hy := h14 y
    simp only [linearEq14_apply, one_mul] at hy
    linear_combination -hy
  rw [heq, hP_sub, hP_p, hP_m]
  ring

/-- Equation `(A.8)` from `(A.5)` and `ψ^+ = 1 + P_+(u^* φ)`. -/
theorem reduced_linear_A8 {lam u φ φx Pplus_uConj_φ : ℂ}
    (hA5 : Complex.I * φx + lam * φ + u * (1 + Pplus_uConj_φ) = 0) :
    Complex.I * φx + lam * φ + u * Pplus_uConj_φ + u = 0 := by
  linear_combination hA5

/-- Equation `(A.9)` from `(A.7)` and `ψ^+ = 1 + P_+(u^* φ)`. -/
theorem reduced_linear_A9 {lam ux φx φxx φt Pplus_uConj_φ : ℂ}
    (hA7 : Complex.I * φt - 2 * Complex.I * lam * φx + φxx -
      2 * Complex.I * ux * (1 + Pplus_uConj_φ) = 0) :
    Complex.I * φt - 2 * Complex.I * lam * φx + φxx -
      2 * Complex.I * ux * Pplus_uConj_φ - 2 * Complex.I * ux = 0 := by
  linear_combination hA7

/-- Eliminating `λ φ_x` between `(A.9)` and the `x`-derivative of `(A.8)` yields `(A.10)`:
`i φ_t - φ_xx + 2 i u P_+(u^* φ)_x = 0`. -/
theorem reduced_evolution_A10 {lam u ux φx φxx φt Pplus_uConj_φ Pplus_uConj_φ_x : ℂ}
    (hA8x : Complex.I * φxx + lam * φx + ux * Pplus_uConj_φ + u * Pplus_uConj_φ_x + ux = 0)
    (hA9 : Complex.I * φt - 2 * Complex.I * lam * φx + φxx -
      2 * Complex.I * ux * Pplus_uConj_φ - 2 * Complex.I * ux = 0) :
    Complex.I * φt - φxx + 2 * Complex.I * u * Pplus_uConj_φ_x = 0 := by
  linear_combination hA9 + 2 * Complex.I * hA8x - 2 * φxx * i_sq_eq

/-- Pointwise conservation law `(A.11)` for the generating density `u^* φ`:
`i (u^* φ)_t = (u^* φ_x - u^*_x φ)_x - i (u^* |u|^2 φ)_x + H(|u|^2)_x u^* φ - |u|^2 H(u^* φ)_x`. -/
theorem generating_density_time_deriv_A11
    {u ux uConj uxConj uxxConj utConj φ φx φxx φt hAbsSqx hProd_x : ℂ}
    (hconj_nls : -utConj + Complex.I * uxxConj -
      uConj * ((uxConj * u + uConj * ux) + Complex.I * hAbsSqx) = 0)
    (hA10 : Complex.I * φt - φxx +
      2 * Complex.I * u * ((1 / 2 : ℂ) * ((uxConj * φ + uConj * φx) - Complex.I * hProd_x)) = 0) :
    Complex.I * (utConj * φ + uConj * φt) =
      ((uConj * φxx - uxxConj * φ) -
        Complex.I * ((uxConj * u + uConj * ux) * (uConj * φ) +
          (uConj * u) * (uxConj * φ + uConj * φx))) +
      (hAbsSqx * uConj * φ - (uConj * u) * hProd_x) := by
  linear_combination
    -Complex.I * φ * hconj_nls + uConj * hA10 +
    (uxxConj * φ - hAbsSqx * uConj * φ + uConj * u * hProd_x) * i_sq_eq

/-- Integrating `(A.11)` over `ℝ` shows that `∫ x, (u^* φ)_t dx = 0` when the boundary flux
`F(x) = u^* φ_x - u^*_x φ - i u^* |u|^2 φ` vanishes at `±∞` and `H` satisfies
`∫ f H(g_x) = ∫ g H(f_x)`. -/
theorem integral_generating_density_time_deriv_eq_zero
    {F F' dens_t term1 term2 : ℝ → ℂ}
    (hpoint : ∀ x, Complex.I * dens_t x = F' x + (term1 x - term2 x))
    (hF_deriv : ∀ x, HasDerivAt F (F' x) x)
    (hF'_int : Integrable F')
    (hF_bot : Tendsto F atBot (𝓝 0))
    (hF_top : Tendsto F atTop (𝓝 0))
    (hskew : ∫ x, term1 x = ∫ x, term2 x)
    (hterm1_int : Integrable term1) (hterm2_int : Integrable term2) :
    ∫ x, dens_t x = 0 := by
  have hF'_zero : ∫ x, F' x = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hF_deriv hF'_int hF_bot hF_top, sub_self]
  have hdiff_zero : ∫ x, (term1 x - term2 x) = 0 := by
    rw [integral_sub hterm1_int hterm2_int, hskew, sub_self]
  have hid : ∫ x, Complex.I * dens_t x = 0 := by
    rw [show (fun x ↦ Complex.I * dens_t x) = fun x ↦ F' x + (term1 x - term2 x)
          from funext hpoint,
        integral_add (f := F') (g := fun x ↦ term1 x - term2 x) hF'_int
          (hterm1_int.sub hterm2_int),
        hF'_zero, hdiff_zero, add_zero]
  rw [integral_const_mul] at hid
  exact (mul_eq_zero.mp hid).resolve_left Complex.I_ne_zero

/-- Recursive sequence of conserved eigenfunction coefficients `(A.12)` (0-indexed: `j = 0` is
`φ_1 = u`, and `φ_{j+2} = i φ_{j+1, x} + u P_+(u^* φ_{j+1})`). -/
@[expose] def eigenRecursor (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) : ℕ → (ℝ → ℂ)
  | 0 => u
  | j + 1 => fun x ↦ Complex.I * deriv (eigenRecursor Pplus u j) x +
      u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * eigenRecursor Pplus u j y) x

@[simp]
theorem eigenRecursor_zero (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) :
    eigenRecursor Pplus u 0 = u := rfl

@[simp]
theorem eigenRecursor_succ (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    eigenRecursor Pplus u (j + 1) x =
      Complex.I * deriv (eigenRecursor Pplus u j) x +
        u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * eigenRecursor Pplus u j y) x := rfl

/-- Conserved quantity `I_{j+1} = ∫_{-∞}^∞ u^* φ_{j+1} dx` `(A.13)`. -/
@[expose] def conservedIntegral (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (j : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (u x) * eigenRecursor Pplus u j x

@[simp]
theorem conservedIntegral_apply (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (j : ℕ) :
    conservedIntegral Pplus u j =
      ∫ x : ℝ, starRingEnd ℂ (u x) * eigenRecursor Pplus u j x := rfl

/-- Explicit formula `(A.14)` for the second eigenfunction coefficient
`φ_2 = i u_x + u P_+(|u|^2)`. -/
theorem eigenRecursor_one_eq_A14 (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) (x : ℝ) :
    eigenRecursor Pplus u 1 x =
      Complex.I * deriv u x + u x * Pplus (fun y ↦ (Complex.normSq (u y) : ℂ)) x := by
  simp only [eigenRecursor_succ, eigenRecursor_zero]
  rw [show (fun y ↦ starRingEnd ℂ (u y) * u y) = fun y ↦ (Complex.normSq (u y) : ℂ)
    from funext fun y ↦ conj_mul_eq_normSq (u y)]

/-- Explicit formula `(A.15)` for the third eigenfunction coefficient `φ_3`. -/
theorem eigenRecursor_two_eq_A15 {Pplus : (ℝ → ℂ) → (ℝ → ℂ)}
    (hP_add : ∀ f g x, Pplus (fun y ↦ f y + g y) x = Pplus f x + Pplus g x)
    (hP_smul : ∀ (c : ℂ) f x, Pplus (fun y ↦ c * f y) x = c * Pplus f x)
    {u : ℝ → ℂ}
    (hu2 : Differentiable ℝ (fun y ↦ deriv u y))
    (hup : Differentiable ℝ (fun y ↦ u y * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y))
    (x : ℝ) :
    eigenRecursor Pplus u 2 x =
      -deriv (fun y ↦ deriv u y) x +
        Complex.I * deriv (fun y ↦ u y * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x +
        u x * (Complex.I * Pplus (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x +
          Pplus (fun y ↦ (Complex.normSq (u y) : ℂ) *
            Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x) := by
  rw [eigenRecursor_succ, show eigenRecursor Pplus u 1 = fun y ↦ Complex.I * deriv u y +
      u y * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y
    from funext (eigenRecursor_one_eq_A14 Pplus u)]
  have hd : deriv (fun y ↦ Complex.I * deriv u y +
      u y * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x =
      Complex.I * deriv (fun y ↦ deriv u y) x +
        deriv (fun y ↦ u y * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x :=
    (((hu2 x).hasDerivAt.const_mul Complex.I).add (hup x).hasDerivAt).deriv
  have hprod : (fun y ↦ starRingEnd ℂ (u y) *
      (Complex.I * deriv u y + u y * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y)) =
      fun y ↦ Complex.I * (starRingEnd ℂ (u y) * deriv u y) +
        (Complex.normSq (u y) : ℂ) * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y := by
    ext y
    calc
      starRingEnd ℂ (u y) * (Complex.I * deriv u y +
          u y * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y)
        = Complex.I * (starRingEnd ℂ (u y) * deriv u y) +
            (starRingEnd ℂ (u y) * u y) * Pplus (fun z ↦ (Complex.normSq (u z) : ℂ)) y := by
          ring
      _ = _ := by rw [conj_mul_eq_normSq (u y)]
  rw [hd, hprod, hP_add, hP_smul]
  linear_combination deriv (fun y ↦ deriv u y) x * i_sq_eq

/-- First conserved quantity `I_1 = ∫_{-∞}^∞ |u|^2 dx` `(A.16)`. -/
theorem conservedIntegral_zero_eq_A16 (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u : ℝ → ℂ) :
    conservedIntegral Pplus u 0 = ∫ x : ℝ, (Complex.normSq (u x) : ℂ) := by
  simp only [conservedIntegral_apply, eigenRecursor_zero]
  congr 1
  exact funext fun x ↦ conj_mul_eq_normSq (u x)

/-- Second conserved quantity `I_2 = ∫_{-∞}^∞ [1/2 |u|^4 + (i/2)(u^* u_x - u^*_x u)] dx`
`(A.17)`. -/
theorem conservedIntegral_one_eq_A17 {H : (ℝ → ℂ) → (ℝ → ℂ)} {u : ℝ → ℂ}
    (habs_deriv : ∀ x, HasDerivAt (fun y ↦ (Complex.normSq (u y) : ℂ))
      (starRingEnd ℂ (deriv u x) * u x + starRingEnd ℂ (u x) * deriv u x) x)
    (habs_deriv_int : Integrable (fun x ↦
      starRingEnd ℂ (deriv u x) * u x + starRingEnd ℂ (u x) * deriv u x))
    (habs_bot : Tendsto (fun y ↦ (Complex.normSq (u y) : ℂ)) atBot (𝓝 0))
    (habs_top : Tendsto (fun y ↦ (Complex.normSq (u y) : ℂ)) atTop (𝓝 0))
    (hskew_self : ∫ x : ℝ, (Complex.normSq (u x) : ℂ) *
      H (fun y ↦ (Complex.normSq (u y) : ℂ)) x = 0)
    (hint1 : Integrable (fun x : ℝ ↦
      (1 / 2 : ℂ) * (Complex.normSq (u x) : ℂ) ^ 2 +
        (Complex.I / 2) * (starRingEnd ℂ (u x) * deriv u x - starRingEnd ℂ (deriv u x) * u x)))
    (hint2 : Integrable (fun x : ℝ ↦
      (Complex.I / 2) * (starRingEnd ℂ (deriv u x) * u x + starRingEnd ℂ (u x) * deriv u x)))
    (hint3 : Integrable (fun x : ℝ ↦
      -(Complex.I / 2) * ((Complex.normSq (u x) : ℂ) *
        H (fun y ↦ (Complex.normSq (u y) : ℂ)) x))) :
    conservedIntegral (hardyProjPlus H) u 1 =
      ∫ x : ℝ, ((1 / 2 : ℂ) * (Complex.normSq (u x) : ℂ) ^ 2 +
        (Complex.I / 2) * (starRingEnd ℂ (u x) * deriv u x - starRingEnd ℂ (deriv u x) * u x)) := by
  let f1 : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * (Complex.normSq (u x) : ℂ) ^ 2 +
    (Complex.I / 2) * (starRingEnd ℂ (u x) * deriv u x - starRingEnd ℂ (deriv u x) * u x)
  let f2 : ℝ → ℂ := fun x ↦
    (Complex.I / 2) * (starRingEnd ℂ (deriv u x) * u x + starRingEnd ℂ (u x) * deriv u x)
  let f3 : ℝ → ℂ := fun x ↦
    -(Complex.I / 2) * ((Complex.normSq (u x) : ℂ) * H (fun y ↦ (Complex.normSq (u y) : ℂ)) x)
  have hpoint : (fun x : ℝ ↦ starRingEnd ℂ (u x) * eigenRecursor (hardyProjPlus H) u 1 x) =
      fun x : ℝ ↦ (f1 x + f2 x) + f3 x := by
    ext x
    rw [eigenRecursor_one_eq_A14, hardyProjPlus_apply]
    dsimp [f1, f2, f3]
    calc
      starRingEnd ℂ (u x) * (Complex.I * deriv u x + u x * ((1 / 2 : ℂ) *
          ((Complex.normSq (u x) : ℂ) - Complex.I * H (fun y ↦ (Complex.normSq (u y) : ℂ)) x)))
        = Complex.I * (starRingEnd ℂ (u x) * deriv u x) + (starRingEnd ℂ (u x) * u x) *
            ((1 / 2 : ℂ) * ((Complex.normSq (u x) : ℂ) -
              Complex.I * H (fun y ↦ (Complex.normSq (u y) : ℂ)) x)) := by ring
      _ = _ := by rw [conj_mul_eq_normSq (u x)]; ring
  rw [conservedIntegral_apply, hpoint,
    integral_add (f := fun x ↦ f1 x + f2 x) (g := f3) (hint1.add hint2) hint3,
    integral_add (f := f1) (g := f2) hint1 hint2]
  dsimp [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul,
    integral_of_hasDerivAt_of_tendsto habs_deriv habs_deriv_int habs_bot habs_top, hskew_self]
  ring

/-- Third conserved quantity `I_3` `(A.18)` evaluated via integration by parts, skew-adjointness of
the Hilbert transform, and Tricomi's identity `∫ f (H f)^2 = (1/3) ∫ f^3`. -/
theorem conservedIntegral_two_eq_A18 {H : (ℝ → ℂ) → (ℝ → ℂ)} {u : ℝ → ℂ}
    (hH_add : ∀ f g x, H (fun y ↦ f y + g y) x = H f x + H g x)
    (hH_smul : ∀ (c : ℂ) f x, H (fun y ↦ c * f y) x = c * H f x)
    (hu2 : Differentiable ℝ (fun y ↦ deriv u y))
    (hup : Differentiable ℝ (fun y ↦ u y *
      hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y))
    (hibp1 : ∫ x : ℝ, -starRingEnd ℂ (u x) * deriv (fun y ↦ deriv u y) x =
      ∫ x : ℝ, starRingEnd ℂ (deriv u x) * deriv u x)
    (hibp2 : ∫ x : ℝ, Complex.I * (starRingEnd ℂ (u x) *
        deriv (fun y ↦ u y * hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x) =
      ∫ x : ℝ, -Complex.I * (starRingEnd ℂ (deriv u x) *
        (u x * hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) x)))
    (hskew_ux : ∫ x : ℝ, (Complex.normSq (u x) : ℂ) *
        H (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x =
      -∫ x : ℝ, (starRingEnd ℂ (u x) * deriv u x) *
        H (fun y ↦ (Complex.normSq (u y) : ℂ)) x)
    (hibp_H : ∫ x : ℝ, -(1 / 2 : ℂ) * ((starRingEnd ℂ (deriv u x) * u x +
        starRingEnd ℂ (u x) * deriv u x) * H (fun y ↦ (Complex.normSq (u y) : ℂ)) x) =
      ∫ x : ℝ, (1 / 2 : ℂ) * ((Complex.normSq (u x) : ℂ) *
        H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x))
    (hskew_sq : ∫ x : ℝ, (Complex.normSq (u x) : ℂ) *
        H (fun y ↦ (Complex.normSq (u y) : ℂ) ^ 2) x =
      -∫ x : ℝ, (Complex.normSq (u x) : ℂ) ^ 2 *
        H (fun y ↦ (Complex.normSq (u y) : ℂ)) x)
    (htricomi : ∫ x : ℝ, (Complex.normSq (u x) : ℂ) *
        H (fun y ↦ (Complex.normSq (u y) : ℂ) * H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x =
      -(1 / 3 : ℂ) * ∫ x : ℝ, (Complex.normSq (u x) : ℂ) ^ 3)
    (hint_t1 : Integrable (fun x : ℝ ↦ -starRingEnd ℂ (u x) * deriv (fun y ↦ deriv u y) x))
    (hint_t2 : Integrable (fun x : ℝ ↦ Complex.I * (starRingEnd ℂ (u x) *
      deriv (fun y ↦ u y * hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x)))
    (hint_t3 : Integrable (fun x : ℝ ↦ Complex.I * ((Complex.normSq (u x) : ℂ) *
      hardyProjPlus H (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x)))
    (hint_t4 : Integrable (fun x : ℝ ↦ (Complex.normSq (u x) : ℂ) *
      hardyProjPlus H (fun y ↦ (Complex.normSq (u y) : ℂ) *
        hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x))
    (hint_f3 : Integrable (fun x : ℝ ↦ (Complex.normSq (u x) : ℂ) ^ 3))
    (hint_f_Hux : Integrable (fun x : ℝ ↦ (Complex.normSq (u x) : ℂ) *
      H (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x))
    (hint_f_Hf2 : Integrable (fun x : ℝ ↦ (Complex.normSq (u x) : ℂ) *
      H (fun y ↦ (Complex.normSq (u y) : ℂ) ^ 2) x))
    (hint_f_HfHf : Integrable (fun x : ℝ ↦ (Complex.normSq (u x) : ℂ) *
      H (fun y ↦ (Complex.normSq (u y) : ℂ) * H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x))
    (hint_f2H : Integrable (fun x : ℝ ↦ (Complex.normSq (u x) : ℂ) ^ 2 *
      H (fun y ↦ (Complex.normSq (u y) : ℂ)) x))
    (hint_ux_f : Integrable (fun x : ℝ ↦ starRingEnd ℂ (deriv u x) * u x *
      (Complex.normSq (u x) : ℂ)))
    (hint_ux_Hf : Integrable (fun x : ℝ ↦ starRingEnd ℂ (deriv u x) * u x *
      H (fun y ↦ (Complex.normSq (u y) : ℂ)) x))
    (hint_uux_f : Integrable (fun x : ℝ ↦ starRingEnd ℂ (u x) * deriv u x *
      (Complex.normSq (u x) : ℂ)))
    (hint_uux_Hf : Integrable (fun x : ℝ ↦ starRingEnd ℂ (u x) * deriv u x *
      H (fun y ↦ (Complex.normSq (u y) : ℂ)) x))
    (hint_fHf_x : Integrable (fun x : ℝ ↦ (Complex.normSq (u x) : ℂ) *
      H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x))
    (hint_ux2 : Integrable (fun x : ℝ ↦ starRingEnd ℂ (deriv u x) * deriv u x)) :
    conservedIntegral (hardyProjPlus H) u 2 =
      ∫ x : ℝ, ((1 / 3 : ℂ) * (Complex.normSq (u x) : ℂ) ^ 3 +
        (Complex.I / 2) * (starRingEnd ℂ (u x) * deriv u x - starRingEnd ℂ (deriv u x) * u x) *
          (Complex.normSq (u x) : ℂ) +
        (1 / 2 : ℂ) * (Complex.normSq (u x) : ℂ) *
          H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x +
        starRingEnd ℂ (deriv u x) * deriv u x) := by
  have hP_add : ∀ f g x, hardyProjPlus H (fun y ↦ f y + g y) x =
      hardyProjPlus H f x + hardyProjPlus H g x := fun f g x ↦ by
    simp only [hardyProjPlus_apply, hH_add]; ring
  have hP_smul : ∀ (c : ℂ) f x, hardyProjPlus H (fun y ↦ c * f y) x =
      c * hardyProjPlus H f x := fun c f x ↦ by
    simp only [hardyProjPlus_apply, hH_smul]; ring
  let t1 : ℝ → ℂ := fun x ↦ -starRingEnd ℂ (u x) * deriv (fun y ↦ deriv u y) x
  let t2 : ℝ → ℂ := fun x ↦ Complex.I * (starRingEnd ℂ (u x) *
    deriv (fun y ↦ u y * hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x)
  let t3 : ℝ → ℂ := fun x ↦ Complex.I * ((Complex.normSq (u x) : ℂ) *
    hardyProjPlus H (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x)
  let t4 : ℝ → ℂ := fun x ↦ (Complex.normSq (u x) : ℂ) *
    hardyProjPlus H (fun y ↦ (Complex.normSq (u y) : ℂ) *
      hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x
  have hsplit : conservedIntegral (hardyProjPlus H) u 2 =
      ((∫ x : ℝ, t1 x) + (∫ x : ℝ, t2 x)) + (∫ x : ℝ, t3 x) + (∫ x : ℝ, t4 x) := by
    rw [conservedIntegral_apply,
      ← integral_add (f := t1) (g := t2) hint_t1 hint_t2,
      ← integral_add (f := fun x ↦ t1 x + t2 x) (g := t3) (hint_t1.add hint_t2) hint_t3,
      ← integral_add (f := fun x ↦ (t1 x + t2 x) + t3 x) (g := t4)
        ((hint_t1.add hint_t2).add hint_t3) hint_t4]
    congr 1; ext x
    rw [eigenRecursor_two_eq_A15 hP_add hP_smul hu2 hup]
    dsimp [t1, t2, t3, t4]
    calc
      starRingEnd ℂ (u x) * (-deriv (fun y ↦ deriv u y) x +
          Complex.I *
            deriv (fun y ↦ u y * hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x +
          u x * (Complex.I * hardyProjPlus H (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x +
            hardyProjPlus H (fun y ↦ (Complex.normSq (u y) : ℂ) *
              hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x))
        = -starRingEnd ℂ (u x) * deriv (fun y ↦ deriv u y) x + Complex.I * (starRingEnd ℂ (u x) *
            deriv (fun y ↦ u y * hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x) +
          Complex.I * ((starRingEnd ℂ (u x) * u x) *
            hardyProjPlus H (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x) +
          (starRingEnd ℂ (u x) * u x) * hardyProjPlus H (fun y ↦ (Complex.normSq (u y) : ℂ) *
            hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x := by ring
      _ = _ := by rw [conj_mul_eq_normSq (u x)]
  let gHf : ℝ → ℂ := fun x ↦
    starRingEnd ℂ (deriv u x) * u x * H (fun y ↦ (Complex.normSq (u y) : ℂ)) x +
      starRingEnd ℂ (u x) * deriv u x * H (fun y ↦ (Complex.normSq (u y) : ℂ)) x
  let gDiff : ℝ → ℂ := fun x ↦
    starRingEnd ℂ (u x) * deriv u x * (Complex.normSq (u x) : ℂ) -
      starRingEnd ℂ (deriv u x) * u x * (Complex.normSq (u x) : ℂ)
  have h2 : (∫ x : ℝ, t2 x) =
      -(Complex.I / 2) * (∫ x : ℝ, starRingEnd ℂ (deriv u x) * u x *
        (Complex.normSq (u x) : ℂ)) -
      (1 / 2 : ℂ) * (∫ x : ℝ, starRingEnd ℂ (deriv u x) * u x *
        H (fun y ↦ (Complex.normSq (u y) : ℂ)) x) := by
    dsimp [t2]; rw [hibp2]
    let a2 : ℝ → ℂ := fun x ↦ -(Complex.I / 2) *
      (starRingEnd ℂ (deriv u x) * u x * (Complex.normSq (u x) : ℂ))
    let b2 : ℝ → ℂ := fun x ↦ -(1 / 2 : ℂ) *
      (starRingEnd ℂ (deriv u x) * u x * H (fun y ↦ (Complex.normSq (u y) : ℂ)) x)
    have hid2 : (fun x : ℝ ↦ -Complex.I * (starRingEnd ℂ (deriv u x) *
        (u x * hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) x))) =
        fun x : ℝ ↦ a2 x + b2 x := by
      ext x; simp only [hardyProjPlus_apply, a2, b2]
      linear_combination (1 / 2 : ℂ) * (starRingEnd ℂ (deriv u x) * u x *
        H (fun y ↦ (Complex.normSq (u y) : ℂ)) x) * i_sq_eq
    rw [hid2, integral_add (f := a2) (g := b2) (hint_ux_f.const_mul _) (hint_ux_Hf.const_mul _)]
    dsimp [a2, b2]; rw [integral_const_mul, integral_const_mul]; ring
  have h3 : (∫ x : ℝ, t3 x) =
      (Complex.I / 2) * (∫ x : ℝ, starRingEnd ℂ (u x) * deriv u x *
        (Complex.normSq (u x) : ℂ)) -
      (1 / 2 : ℂ) * (∫ x : ℝ, starRingEnd ℂ (u x) * deriv u x *
        H (fun y ↦ (Complex.normSq (u y) : ℂ)) x) := by
    let a3 : ℝ → ℂ := fun x ↦ (Complex.I / 2) *
      (starRingEnd ℂ (u x) * deriv u x * (Complex.normSq (u x) : ℂ))
    let b3 : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) *
      ((Complex.normSq (u x) : ℂ) * H (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x)
    have hid3 : t3 = fun x : ℝ ↦ a3 x + b3 x := by
      ext x; simp only [t3, hardyProjPlus_apply, a3, b3]
      linear_combination -(1 / 2 : ℂ) * ((Complex.normSq (u x) : ℂ) *
        H (fun y ↦ starRingEnd ℂ (u y) * deriv u y) x) * i_sq_eq
    rw [hid3, integral_add (f := a3) (g := b3) (hint_uux_f.const_mul _) (hint_f_Hux.const_mul _)]
    dsimp [a3, b3]; rw [integral_const_mul, integral_const_mul, hskew_ux]; ring
  have hterm23 : (∫ x : ℝ, t2 x) + (∫ x : ℝ, t3 x) =
      (∫ x : ℝ, (Complex.I / 2) * gDiff x) +
      (∫ x : ℝ, (1 / 2 : ℂ) * ((Complex.normSq (u x) : ℂ) *
        H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x)) := by
    rw [h2, h3, ← hibp_H]
    dsimp only [gHf, gDiff]
    simp only [add_mul]
    rw [integral_const_mul, integral_const_mul,
      integral_add hint_ux_Hf hint_uux_Hf, integral_sub hint_uux_f hint_ux_f]
    ring
  let c1 : ℝ → ℂ := fun x ↦ (1 / 4 : ℂ) * (Complex.normSq (u x) : ℂ) ^ 3
  let c2 : ℝ → ℂ := fun x ↦ -(Complex.I / 4) *
    ((Complex.normSq (u x) : ℂ) * H (fun y ↦ (Complex.normSq (u y) : ℂ) ^ 2) x)
  let c3 : ℝ → ℂ := fun x ↦ -(Complex.I / 4) *
    ((Complex.normSq (u x) : ℂ) ^ 2 * H (fun y ↦ (Complex.normSq (u y) : ℂ)) x)
  let c4 : ℝ → ℂ := fun x ↦ -(1 / 4 : ℂ) *
    ((Complex.normSq (u x) : ℂ) * H (fun y ↦ (Complex.normSq (u y) : ℂ) *
      H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x)
  have hterm4 : (∫ x : ℝ, t4 x) = ∫ x : ℝ, (1 / 3 : ℂ) * (Complex.normSq (u x) : ℂ) ^ 3 := by
    have hid4 : t4 = fun x : ℝ ↦ ((c1 x + c2 x) + c3 x) + c4 x := by
      ext x
      have hinner : (fun y ↦ (Complex.normSq (u y) : ℂ) *
          hardyProjPlus H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) =
          fun y ↦ (1 / 2 : ℂ) * (Complex.normSq (u y) : ℂ) ^ 2 +
            (-(Complex.I / 2)) * ((Complex.normSq (u y) : ℂ) *
              H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) := by
        ext y; simp only [hardyProjPlus_apply]; ring
      simp only [t4]
      rw [hinner, hardyProjPlus_apply, hH_add, hH_smul, hH_smul]
      simp only [c1, c2, c3, c4]
      linear_combination (1 / 4 : ℂ) * ((Complex.normSq (u x) : ℂ) *
        H (fun y ↦ (Complex.normSq (u y) : ℂ) *
          H (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x) * i_sq_eq
    rw [hid4,
      integral_add (f := fun x ↦ (c1 x + c2 x) + c3 x) (g := c4)
        (((hint_f3.const_mul _).add (hint_f_Hf2.const_mul _)).add (hint_f2H.const_mul _))
        (hint_f_HfHf.const_mul _),
      integral_add (f := fun x ↦ c1 x + c2 x) (g := c3)
        ((hint_f3.const_mul _).add (hint_f_Hf2.const_mul _)) (hint_f2H.const_mul _),
      integral_add (f := c1) (g := c2) (hint_f3.const_mul _) (hint_f_Hf2.const_mul _)]
    dsimp [c1, c2, c3, c4]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hskew_sq, htricomi, integral_const_mul]
    ring
  have ht1_eq : (∫ x : ℝ, t1 x) = ∫ x : ℝ, starRingEnd ℂ (deriv u x) * deriv u x := hibp1
  rw [hsplit, add_assoc (∫ x : ℝ, t1 x) (∫ x : ℝ, t2 x) (∫ x : ℝ, t3 x),
    ht1_eq, hterm23, hterm4]
  let q1 : ℝ → ℂ := fun x ↦ (1 / 3 : ℂ) * (Complex.normSq (u x) : ℂ) ^ 3
  let q2 : ℝ → ℂ := fun x ↦ (Complex.I / 2) * gDiff x
  let q3 : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * ((Complex.normSq (u x) : ℂ) *
    H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x)
  let q4 : ℝ → ℂ := fun x ↦ starRingEnd ℂ (deriv u x) * deriv u x
  have hq2_int : Integrable q2 := (hint_uux_f.sub hint_ux_f).const_mul (Complex.I / 2)
  have hrhs : (∫ x : ℝ, ((q1 x + q2 x) + q3 x) + q4 x) =
      ((∫ x : ℝ, q1 x) + (∫ x : ℝ, q2 x)) + (∫ x : ℝ, q3 x) + (∫ x : ℝ, q4 x) := by
    rw [integral_add (f := fun x ↦ (q1 x + q2 x) + q3 x) (g := q4)
        (((hint_f3.const_mul (1 / 3 : ℂ)).add hq2_int).add (hint_fHf_x.const_mul (1 / 2 : ℂ)))
        hint_ux2,
      integral_add (f := fun x ↦ q1 x + q2 x) (g := q3)
        ((hint_f3.const_mul (1 / 3 : ℂ)).add hq2_int) (hint_fHf_x.const_mul (1 / 2 : ℂ)),
      integral_add (f := q1) (g := q2) (hint_f3.const_mul (1 / 3 : ℂ)) hq2_int]
  have hgoal_eq : (∫ x : ℝ, ((1 / 3 : ℂ) * (Complex.normSq (u x) : ℂ) ^ 3 +
      (Complex.I / 2) * (starRingEnd ℂ (u x) * deriv u x - starRingEnd ℂ (deriv u x) * u x) *
        (Complex.normSq (u x) : ℂ) +
      (1 / 2 : ℂ) * (Complex.normSq (u x) : ℂ) *
        H (fun y ↦ deriv (fun z ↦ (Complex.normSq (u z) : ℂ)) y) x +
      starRingEnd ℂ (deriv u x) * deriv u x)) =
      ∫ x : ℝ, ((q1 x + q2 x) + q3 x) + q4 x := by
    congr 1; ext x; dsimp [q1, q2, q3, q4, gDiff]; ring
  rw [hgoal_eq, hrhs]
  dsimp [q1, q2, q3, q4]
  ring

/-! ### Appendix A.3: Equivalent form of the Lax pair -/

/-- Toeplitz operator `T_u φ = P_+(u φ)` `(A.21)`. -/
@[expose] def toeplitzOp (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u φ : ℝ → ℂ) : ℝ → ℂ :=
  Pplus (fun x ↦ u x * φ x)

@[simp]
theorem toeplitzOp_apply (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u φ : ℝ → ℂ) (x : ℝ) :
    toeplitzOp Pplus u φ x = Pplus (fun y ↦ u y * φ y) x := rfl

/-- Spatial G\'erard--Lenzmann Lax operator `L_u φ = -i φ_x - T_u T_{u^*} φ` `(A.20)`. -/
@[expose] def glLaxL (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * deriv φ x -
    toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ) x

@[simp]
theorem glLaxL_apply (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u φ : ℝ → ℂ) (x : ℝ) :
    glLaxL Pplus u φ x =
      -Complex.I * deriv φ x -
        toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ) x := rfl

/-- Temporal G\'erard--Lenzmann Lax operator `B_u` `(A.21)`. -/
@[expose] def glLaxB (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (deriv u y)) φ) x +
    toeplitzOp Pplus (fun y ↦ deriv u y)
      (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ) x -
    Complex.I *
      toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y))
        (toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ))) x

@[simp]
theorem glLaxB_apply (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u φ : ℝ → ℂ) (x : ℝ) :
    glLaxB Pplus u φ x =
      -toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (deriv u y)) φ) x +
        toeplitzOp Pplus (fun y ↦ deriv u y)
          (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ) x -
        Complex.I *
          toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y))
            (toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ))) x := rfl

/-- Spatial Lax operator `L φ = -i φ_x - u P_+(u^* φ)` from the linear system `(A.24)`. -/
@[expose] def linLaxL (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * deriv φ x - u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x

@[simp]
theorem linLaxL_apply (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (u φ : ℝ → ℂ) (x : ℝ) :
    linLaxL Pplus u φ x =
      -Complex.I * deriv φ x - u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x := rfl

/-- Temporal Lax operator `B φ = i φ_xx + 2 λ φ_x + 2 u_x P_+(u^* φ) - i κ φ` `(A.25)`. -/
@[expose] def linLaxB (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (lam kap : ℂ) (u φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.I * deriv (deriv φ) x + 2 * lam * deriv φ x +
    2 * deriv u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x - Complex.I * kap * φ x

@[simp]
theorem linLaxB_apply (Pplus : (ℝ → ℂ) → (ℝ → ℂ)) (lam kap : ℂ) (u φ : ℝ → ℂ) (x : ℝ) :
    linLaxB Pplus lam kap u φ x =
      Complex.I * deriv (deriv φ) x + 2 * lam * deriv φ x +
        2 * deriv u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x - Complex.I * kap * φ x := rfl

/-- Identity `(A.26)`: `T_u T_{u^*} φ = u P_+(u^* φ)` when multiplication by `u` preserves the
range of `P_+`. -/
theorem toeplitzOp_mul_conj_eq {Pplus : (ℝ → ℂ) → (ℝ → ℂ)} {u φ : ℝ → ℂ}
    (hu_proj : ∀ g x, Pplus (fun y ↦ u y * Pplus g y) x = u x * Pplus g x) (x : ℝ) :
    toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ) x =
      u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x :=
  hu_proj (fun y ↦ starRingEnd ℂ (u y) * φ y) x

/-- Identity `(A.26)` iterated: `(T_u T_{u^*})^2 φ = u P_+(u^* u P_+(u^* φ))`. -/
theorem toeplitzOp_mul_conj_sq_eq {Pplus : (ℝ → ℂ) → (ℝ → ℂ)} {u φ : ℝ → ℂ}
    (hu_proj : ∀ g x, Pplus (fun y ↦ u y * Pplus g y) x = u x * Pplus g x) (x : ℝ) :
    toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y))
      (toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ))) x =
      u x * Pplus (fun y ↦ starRingEnd ℂ (u y) *
        (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y)) x := by
  have hinner : toeplitzOp Pplus u (toeplitzOp Pplus (fun y ↦ starRingEnd ℂ (u y)) φ) =
      fun y ↦ u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y :=
    funext (toeplitzOp_mul_conj_eq hu_proj)
  rw [hinner]
  exact hu_proj (fun y ↦ starRingEnd ℂ (u y) *
    (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y)) x

/-- Spatial Lax operator equivalence `L = L_u` (`(A.20)` and `(A.24)`). -/
theorem linLaxL_eq_glLaxL {Pplus : (ℝ → ℂ) → (ℝ → ℂ)} {u φ : ℝ → ℂ}
    (hu_proj : ∀ g x, Pplus (fun y ↦ u y * Pplus g y) x = u x * Pplus g x) (x : ℝ) :
    linLaxL Pplus u φ x = glLaxL Pplus u φ x := by
  simp only [linLaxL_apply, glLaxL_apply, toeplitzOp_mul_conj_eq hu_proj]

/-- Second spatial derivative identity `(A.27)` for an eigenfunction `L φ = λ φ`. -/
theorem second_deriv_of_linLaxL_eigen {Pplus : (ℝ → ℂ) → (ℝ → ℂ)} {lam : ℂ} {u φ : ℝ → ℂ}
    (hP_add : ∀ f g x, Pplus (fun y ↦ f y + g y) x = Pplus f x + Pplus g x)
    (hP_smul : ∀ (c : ℂ) f x, Pplus (fun y ↦ c * f y) x = c * Pplus f x)
    (hP_deriv : ∀ g x, deriv (Pplus g) x = Pplus (deriv g) x)
    (heigen : ∀ y, linLaxL Pplus u φ y = lam * φ y)
    (hu : Differentiable ℝ u)
    (hφ : Differentiable ℝ φ)
    (hP_diff : Differentiable ℝ (Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y)))
    (hconj_diff : Differentiable ℝ (fun y ↦ starRingEnd ℂ (u y)))
    (hconj_deriv : ∀ y, deriv (fun z ↦ starRingEnd ℂ (u z)) y = starRingEnd ℂ (deriv u y))
    (x : ℝ) :
    deriv (deriv φ) x =
      Complex.I * deriv u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x +
        Complex.I * u x * Pplus (fun y ↦ starRingEnd ℂ (deriv u y) * φ y) x -
        u x * Pplus (fun y ↦ starRingEnd ℂ (u y) *
          (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y)) x -
        2 * lam * u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x -
        lam ^ 2 * φ x := by
  have hφx : ∀ y, deriv φ y =
      Complex.I * (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y) +
        Complex.I * lam * φ y := by
    intro y
    have hy := heigen y
    simp only [linLaxL_apply] at hy
    linear_combination Complex.I * hy + deriv φ y * i_sq_eq
  rw [show deriv φ = fun y ↦ Complex.I * (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y) +
      Complex.I * lam * φ y from funext hφx]
  have hd_prod : deriv (fun y ↦ starRingEnd ℂ (u y) * φ y) =
      fun y ↦ starRingEnd ℂ (deriv u y) * φ y +
        starRingEnd ℂ (u y) * (Complex.I * (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y) +
          Complex.I * lam * φ y) := by
    ext y
    have hcp : HasDerivAt (fun z ↦ starRingEnd ℂ (u z) * φ z)
        (deriv (fun z ↦ starRingEnd ℂ (u z)) y * φ y +
          starRingEnd ℂ (u y) * deriv φ y) y :=
      (hconj_diff y).hasDerivAt.mul (hφ y).hasDerivAt
    rw [hcp.deriv, hconj_deriv y, hφx y]
  have hcomp : HasDerivAt (fun y ↦
      Complex.I * (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y) +
        Complex.I * lam * φ y)
      (Complex.I * (deriv u x * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) x +
        u x * deriv (Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z)) x) +
        (Complex.I * lam) * deriv φ x) x :=
    (((hu x).hasDerivAt.mul (hP_diff x).hasDerivAt).const_mul Complex.I).add
      ((hφ x).hasDerivAt.const_mul (Complex.I * lam))
  rw [hcomp.deriv, hP_deriv, hd_prod, hφx x]
  have hsplit_fn : (fun y ↦ starRingEnd ℂ (deriv u y) * φ y +
      starRingEnd ℂ (u y) * (Complex.I * (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y) +
        Complex.I * lam * φ y)) =
      fun y ↦ starRingEnd ℂ (deriv u y) * φ y +
        (Complex.I * (starRingEnd ℂ (u y) *
          (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y)) +
         (Complex.I * lam) * (starRingEnd ℂ (u y) * φ y)) := by
    ext y; ring
  rw [hsplit_fn, hP_add, hP_add, hP_smul, hP_smul]
  linear_combination
    (u x * Pplus (fun y ↦ starRingEnd ℂ (u y) *
      (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y)) x +
     2 * lam * u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x +
     lam ^ 2 * φ x) * i_sq_eq

/-- Temporal Lax operator equivalence `B = B_u` when `κ = λ^2` `(A.28)`–`(A.29)`. -/
theorem linLaxB_eq_glLaxB {Pplus : (ℝ → ℂ) → (ℝ → ℂ)} {lam : ℂ} {u φ : ℝ → ℂ}
    (hu_proj : ∀ g x, Pplus (fun y ↦ u y * Pplus g y) x = u x * Pplus g x)
    (hux_proj : ∀ g x, Pplus (fun y ↦ deriv u y * Pplus g y) x = deriv u x * Pplus g x)
    (hP_add : ∀ f g x, Pplus (fun y ↦ f y + g y) x = Pplus f x + Pplus g x)
    (hP_smul : ∀ (c : ℂ) f x, Pplus (fun y ↦ c * f y) x = c * Pplus f x)
    (hP_deriv : ∀ g x, deriv (Pplus g) x = Pplus (deriv g) x)
    (heigen : ∀ y, linLaxL Pplus u φ y = lam * φ y)
    (hu : Differentiable ℝ u)
    (hφ : Differentiable ℝ φ)
    (hP_diff : Differentiable ℝ (Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y)))
    (hconj_diff : Differentiable ℝ (fun y ↦ starRingEnd ℂ (u y)))
    (hconj_deriv : ∀ y, deriv (fun z ↦ starRingEnd ℂ (u z)) y = starRingEnd ℂ (deriv u y))
    (x : ℝ) :
    linLaxB Pplus lam (lam ^ 2) u φ x = glLaxB Pplus u φ x := by
  have hφx : deriv φ x =
      Complex.I * (u x * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) x) +
        Complex.I * lam * φ x := by
    have hx := heigen x
    simp only [linLaxL_apply] at hx
    linear_combination Complex.I * hx + deriv φ x * i_sq_eq
  have hφxx := second_deriv_of_linLaxL_eigen hP_add hP_smul hP_deriv heigen hu hφ
    hP_diff hconj_diff hconj_deriv x
  have hBu : glLaxB Pplus u φ x =
      deriv u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x -
        u x * Pplus (fun y ↦ starRingEnd ℂ (deriv u y) * φ y) x -
        Complex.I * (u x * Pplus (fun y ↦ starRingEnd ℂ (u y) *
          (u y * Pplus (fun z ↦ starRingEnd ℂ (u z) * φ z) y)) x) := by
    rw [glLaxB_apply, toeplitzOp_mul_conj_sq_eq hu_proj]
    simp only [toeplitzOp_apply, hu_proj, hux_proj]
    ring
  simp only [linLaxB_apply]
  rw [hφxx, hφx, hBu]
  linear_combination
    (deriv u x * Pplus (fun y ↦ starRingEnd ℂ (u y) * φ y) x +
      u x * Pplus (fun y ↦ starRingEnd ℂ (deriv u y) * φ y) x) * i_sq_eq

/-- Eigenfunction recursion expressed in powers of `L`: `φ_{j+1} = (-1)^j L^j u`. -/
theorem eigenRecursor_eq_pow_linLaxL {Pplus : (ℝ → ℂ) → (ℝ → ℂ)}
    (hP_smul : ∀ (c : ℂ) f x, Pplus (fun y ↦ c * f y) x = c * Pplus f x)
    (u : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    eigenRecursor Pplus u j x = (-1 : ℂ) ^ j * (linLaxL Pplus u)^[j] u x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [eigenRecursor_succ, show eigenRecursor Pplus u j = fun y ↦ (-1 : ℂ) ^ j *
          (linLaxL Pplus u)^[j] u y from funext ih,
        Function.iterate_succ_apply', linLaxL_apply, deriv_const_mul_field]
    rw [show (fun y ↦ starRingEnd ℂ (u y) * ((-1 : ℂ) ^ j * (linLaxL Pplus u)^[j] u y)) =
          fun y ↦ (-1 : ℂ) ^ j * (starRingEnd ℂ (u y) * (linLaxL Pplus u)^[j] u y)
        from funext fun y ↦ by ring,
      hP_smul, pow_succ]
    ring

/-- Eigenfunction recursion expressed in powers of the G\'erard--Lenzmann Lax operator `L_u`:
`φ_{j+1} = (-1)^j L_u^j u` `(A.30)`. -/
theorem eigenRecursor_eq_pow_glLaxL {Pplus : (ℝ → ℂ) → (ℝ → ℂ)}
    (hP_smul : ∀ (c : ℂ) f x, Pplus (fun y ↦ c * f y) x = c * Pplus f x)
    {u : ℝ → ℂ}
    (hu_proj : ∀ g x, Pplus (fun y ↦ u y * Pplus g y) x = u x * Pplus g x)
    (j : ℕ) (x : ℝ) :
    eigenRecursor Pplus u j x = (-1 : ℂ) ^ j * (glLaxL Pplus u)^[j] u x := by
  have hLop : linLaxL Pplus u = glLaxL Pplus u := by
    ext φ y
    exact linLaxL_eq_glLaxL hu_proj y
  rw [eigenRecursor_eq_pow_linLaxL hP_smul u j x, hLop]

/-- Conserved quantity `(A.30)` in Lax operator form:
`I_{j+1} = (-1)^j ∫_{-∞}^∞ u^* L_u^j u dx`. -/
theorem conservedIntegral_eq_pow_glLaxL {Pplus : (ℝ → ℂ) → (ℝ → ℂ)}
    (hP_smul : ∀ (c : ℂ) f x, Pplus (fun y ↦ c * f y) x = c * Pplus f x)
    {u : ℝ → ℂ}
    (hu_proj : ∀ g x, Pplus (fun y ↦ u y * Pplus g y) x = u x * Pplus g x)
    (j : ℕ) :
    conservedIntegral Pplus u j =
      (-1 : ℂ) ^ j * ∫ x : ℝ, starRingEnd ℂ (u x) * (glLaxL Pplus u)^[j] u x := by
  rw [conservedIntegral_apply, ← integral_const_mul]
  congr 1
  exact funext fun x ↦ by rw [eigenRecursor_eq_pow_glLaxL hP_smul hu_proj j x]; ring

end

end Papers.arxiv_2302_05108
