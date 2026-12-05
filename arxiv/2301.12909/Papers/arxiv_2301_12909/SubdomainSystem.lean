module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subdomain BVP and Block System for Heterogeneous 1D DNWR

Formalizes the Laplace-transformed 1D subdomain boundary value problems, recursive flux elimination,
and $m \times m$ block-matrix formulation (`\eqref{DNWR20}`) for the Dirichlet-Neumann Waveform
Relaxation (DNWR) algorithm in heterogeneous media from Sana and Mandal (`arXiv:2301.12909v1`).
Explicit matrix inverses, the transfer matrix $\hat{\rho}(s)$, and the symmetric/even-subdomain
specializations live in `Papers.arxiv_2301_12909.TransferMatrix`.

## Main declarations

* `SplitParams`: asymmetric heterogeneous 1D subdomain geometry (`mL + 1 + mR` subdomains).
* `SplitParams.h`, `SplitParams.θStar`, `SplitParams.σ`, `SplitParams.γ`, `SplitParams.reflect`:
  effective lengths, optimal relaxation parameters, complex hyperbolic symbols, and spatial
  reflection.
* `SplitParams.uHatMid`, `SplitParams.uHatLeft`, `SplitParams.uHatRight`, `SplitParams.zHatL`,
  `SplitParams.zHatR`: explicit subdomain BVP solutions and recursive interface fluxes satisfying
  the second-order ODE, Dirichlet BCs, and flux matching (`\eqref{DNWR1}`, `\eqref{DNWR2}`,
  `\eqref{DNWR5}`--`\eqref{DNWR13}`).
* `SplitParams.wBarL`, `SplitParams.wBarR`, `SplitParams.zBarL`, `SplitParams.zBarR`,
  `SplitParams.T_L`, `SplitParams.T_R`, `SplitParams.U_L`, `SplitParams.U_R`,
  `SplitParams.D_L`, `SplitParams.D_R`, `SplitParams.P_L`, `SplitParams.P_R`,
  `SplitParams.E_L`, `SplitParams.E_R`: rescaled vectors and block matrices
  (`Appendix.tex:35-105`).
* `SplitParams.wHatNext`, `SplitParams.dnwr20_left`, `SplitParams.dnwr20_right`:
  interface relaxation update (`\eqref{DNWR3}`--`\eqref{DNWR4}`) and block equations
  `\eqref{DNWR20}`.

## Source correspondence

* `Proof_DNWR.tex`:
  - `\label{DNWR1}`, `\label{DNWR2}`: subdomain ODEs, Dirichlet BCs, and flux matching.
  - `\label{DNWR3}`, `\label{DNWR4}`: interface relaxation update (`wHatNext`).
* `Appendix.tex`:
  - `\label{DNWR5}`--`\label{DNWR20}`: explicit solutions, rescaled vectors, block matrices,
    and rescaled update system (`dnwr20_left`, `dnwr20_right`).

## Formalization Notes

Reconciled minor typographical discrepancies in `arXiv:2301.12909v1` (while preserving exact
mathematical identities across the BVP, block system, and reflection symmetry):
* `Proof_DNWR.tex:7` writes $\hat{w}_{m+1}^{(k)}$ for the Dirichlet BC $\hat{w}_{m+1}^{(k-1)}$.
* `Proof_DNWR.tex:34` (`\eqref{DNWR4}`) writes $\hat{u}_\iota^{(k)}(x_\iota)$ for
  $\hat{u}_{\iota+1}^{(k)}(x_\iota)$ (`Model_Problem_and_Algorithms.tex:58` has $u_{i+1}^{(k)}$).
* `Appendix.tex:19` (`\eqref{DNWR9}`) writes $\hat{z}_{\iota+1}^{(k)}$ for $\hat{z}_\iota^{(k)}$.
-/

@[expose] public section

namespace Papers.arxiv_2301_12909

open scoped Matrix

/-! ### Core asymmetric two-sided subdomain geometry -/

/-- Heterogeneous 1D DNWR geometry with `mL` left interfaces, one middle Dirichlet-Dirichlet
subdomain (`mL`), and `mR` right interfaces (`mL + 1 + mR` subdomains total). -/
@[ext]
structure SplitParams (mL mR : ℕ) where
  /-- Positive count of left artificial interfaces. -/
  hmL : 0 < mL
  /-- Positive count of right artificial interfaces. -/
  hmR : 0 < mR
  /-- Subdomain lengths `a_0, ..., a_{mL + mR}`. -/
  a : Fin (mL + 1 + mR) → ℝ
  /-- Positive diffusion coefficients `κ_0, ..., κ_{mL + mR}`. -/
  κ : Fin (mL + 1 + mR) → ℝ
  /-- Positivity of all subdomain lengths. -/
  ha_pos : ∀ j, 0 < a j
  /-- Positivity of all diffusion coefficients. -/
  hκ_pos : ∀ j, 0 < κ j
  /-- Interface and outer boundary coordinates `x_0 < ... < x_{mL + mR + 1}`. -/
  x : Fin (mL + mR + 2) → ℝ
  /-- Compatibility between coordinates and lengths: `x_{j+1} - x_j = a_j`. -/
  hx_step : ∀ j : Fin (mL + 1 + mR),
    x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩ = a j

namespace SplitParams

section Geometry

variable {mL mR : ℕ} (p : SplitParams mL mR)

/-- Effective scaled length `h_j = a_j / √(κ_j)` on subdomain `j`. -/
noncomputable def h (j : Fin (mL + 1 + mR)) : ℝ :=
  p.a j / Real.sqrt (p.κ j)

/-- Positivity of the effective scaled length `h_j`. -/
theorem h_pos (j : Fin (mL + 1 + mR)) : 0 < p.h j :=
  div_pos (p.ha_pos j) (Real.sqrt_pos.mpr (p.hκ_pos j))

/-- Positivity of `√(κ_j)`. -/
lemma sqrt_κ_pos (j : Fin (mL + 1 + mR)) : 0 < Real.sqrt (p.κ j) :=
  Real.sqrt_pos.mpr (p.hκ_pos j)

/-- Nonvanishing of `(√(κ_j) : ℂ)`. -/
lemma sqrt_κ_ne_zero (j : Fin (mL + 1 + mR)) : (Real.sqrt (p.κ j) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (p.sqrt_κ_pos j).ne'

/-- Nonvanishing of `(κ_j : ℂ)`. -/
lemma κ_ne_zero (j : Fin (mL + 1 + mR)) : (p.κ j : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (p.hκ_pos j).ne'

/-- Square identity `(√(κ_j) : ℂ) ^ 2 = (κ_j : ℂ)`. -/
lemma sqrt_κ_sq (j : Fin (mL + 1 + mR)) :
    (Real.sqrt (p.κ j) : ℂ) ^ 2 = (p.κ j : ℂ) := by
  exact_mod_cast Real.sq_sqrt (p.hκ_pos j).le

/-- Complex hyperbolic sine symbol `σ_j(z) = sinh (h_j * z)`. -/
noncomputable def σ (j : Fin (mL + 1 + mR)) (z : ℂ) : ℂ :=
  Complex.sinh ((p.h j : ℂ) * z)

/-- Complex hyperbolic cosine symbol `γ_j(z) = cosh (h_j * z)`. -/
noncomputable def γ (j : Fin (mL + 1 + mR)) (z : ℂ) : ℂ :=
  Complex.cosh ((p.h j : ℂ) * z)

/-- If `σ_j(z) ≠ 0`, then `z ≠ 0`. -/
theorem ne_zero_of_σ_ne_zero {j : Fin (mL + 1 + mR)} {z : ℂ} (hσ : p.σ j z ≠ 0) :
    z ≠ 0 := by
  rintro rfl
  simp [σ] at hσ

/-- Nonvanishing of `σ_j(z)` when `0 < z.re`. -/
theorem σ_ne_zero_of_re_pos {j : Fin (mL + 1 + mR)} {z : ℂ} (hz : 0 < z.re) :
    p.σ j z ≠ 0 := by
  have hw : 0 < ((p.h j : ℂ) * z).re := by
    simpa [Complex.mul_re] using mul_pos (p.h_pos j) hz
  intro hzero
  have hzero' : (Complex.exp ((p.h j : ℂ) * z) - Complex.exp (-((p.h j : ℂ) * z))) / 2 = 0 :=
    hzero
  have heq : Complex.exp ((p.h j : ℂ) * z) = Complex.exp (-((p.h j : ℂ) * z)) :=
    sub_eq_zero.mp (div_eq_zero_iff.mp hzero' |>.resolve_right two_ne_zero)
  have hnorm : Real.exp ((p.h j : ℂ) * z).re = Real.exp (-((p.h j : ℂ) * z)).re := by
    simpa [Complex.norm_exp] using congrArg norm heq
  have hre : ((p.h j : ℂ) * z).re = -((p.h j : ℂ) * z).re :=
    Real.exp_injective hnorm
  linarith

/-- Nonvanishing of `γ_j(z)` when `0 < z.re`. -/
theorem γ_ne_zero_of_re_pos {j : Fin (mL + 1 + mR)} {z : ℂ} (hz : 0 < z.re) :
    p.γ j z ≠ 0 := by
  have hw : 0 < ((p.h j : ℂ) * z).re := by
    simpa [Complex.mul_re] using mul_pos (p.h_pos j) hz
  intro hzero
  have hzero' : (Complex.exp ((p.h j : ℂ) * z) + Complex.exp (-((p.h j : ℂ) * z))) / 2 = 0 :=
    hzero
  have heq : Complex.exp ((p.h j : ℂ) * z) = -Complex.exp (-((p.h j : ℂ) * z)) :=
    eq_neg_of_add_eq_zero_left (div_eq_zero_iff.mp hzero' |>.resolve_right two_ne_zero)
  have hnorm : Real.exp ((p.h j : ℂ) * z).re = Real.exp (-((p.h j : ℂ) * z)).re := by
    simpa [Complex.norm_exp, norm_neg] using congrArg norm heq
  have hre : ((p.h j : ℂ) * z).re = -((p.h j : ℂ) * z).re :=
    Real.exp_injective hnorm
  linarith

/-- Left interface index embedding `Fin mL ↪ Fin (mL + mR)`. -/
def ifaceL (mL mR : ℕ) (i : Fin mL) : Fin (mL + mR) :=
  ⟨i.1, by omega⟩

/-- Right interface index embedding `Fin mR ↪ Fin (mL + mR)`. -/
def ifaceR (mL mR : ℕ) (r : Fin mR) : Fin (mL + mR) :=
  ⟨mL + r.1, by omega⟩

/-- Middle Dirichlet-Dirichlet subdomain index `mL`. -/
def subMid (mL mR : ℕ) : Fin (mL + 1 + mR) :=
  ⟨mL, by omega⟩

/-- Left endpoint coordinate of subdomain `j`. -/
def leftX (j : Fin (mL + 1 + mR)) : ℝ :=
  p.x ⟨j.1, by omega⟩

/-- Right endpoint coordinate of subdomain `j`. -/
def rightX (j : Fin (mL + 1 + mR)) : ℝ :=
  p.x ⟨j.1 + 1, by omega⟩

@[simp]
lemma rightX_sub_leftX (j : Fin (mL + 1 + mR)) :
    p.rightX j - p.leftX j = p.a j :=
  p.hx_step j

/-- Optimal relaxation parameter `θ*_i` on interface `i : Fin (mL + mR)`. -/
noncomputable def θStar (i : Fin (mL + mR)) : ℝ :=
  if i.1 < mL then
    1 / (1 + Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩))
  else
    1 / (1 + Real.sqrt (p.κ ⟨i.1, by omega⟩ / p.κ ⟨i.1 + 1, by omega⟩))

/-- Positivity of `θStar i`. -/
theorem θStar_pos (i : Fin (mL + mR)) : 0 < p.θStar i := by
  by_cases hi : i.1 < mL
  · simp only [θStar, hi, ↓reduceIte]
    positivity
  · simp only [θStar, hi, ↓reduceIte]
    positivity

/-- Strict upper bound `θStar i < 1`. -/
theorem θStar_lt_one (i : Fin (mL + mR)) : p.θStar i < 1 := by
  by_cases hi : i.1 < mL
  · have hsqrt : 0 < Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) :=
      Real.sqrt_pos.mpr (div_pos (p.hκ_pos _) (p.hκ_pos _))
    simp only [θStar, hi, ↓reduceIte, one_div]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  · have hsqrt : 0 < Real.sqrt (p.κ ⟨i.1, by omega⟩ / p.κ ⟨i.1 + 1, by omega⟩) :=
      Real.sqrt_pos.mpr (div_pos (p.hκ_pos _) (p.hκ_pos _))
    simp only [θStar, hi, ↓reduceIte, one_div]
    exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Spatial reflection `SplitParams mL mR → SplitParams mR mL` reversing subdomains and
coordinates. -/
def reflect : SplitParams mR mL where
  hmL := p.hmR
  hmR := p.hmL
  a j := p.a ⟨mL + mR - j.1, by omega⟩
  κ j := p.κ ⟨mL + mR - j.1, by omega⟩
  ha_pos j := p.ha_pos _
  hκ_pos j := p.hκ_pos _
  x k := -p.x ⟨mL + mR + 1 - k.1, by omega⟩
  hx_step j := by
    have hstep := p.hx_step ⟨mL + mR - j.1, by omega⟩
    dsimp only
    have h1 : (⟨mL + mR + 1 - j.1, by omega⟩ : Fin (mL + mR + 2)) =
        ⟨(mL + mR - j.1) + 1, by omega⟩ := by
      ext; dsimp; omega
    have h2 : (⟨mL + mR + 1 - (j.1 + 1), by omega⟩ : Fin (mL + mR + 2)) =
        ⟨mL + mR - j.1, by omega⟩ := by
      ext; dsimp; omega
    rw [h1, h2]
    linarith

@[simp]
lemma reflect_h (j : Fin (mR + 1 + mL)) :
    p.reflect.h j = p.h ⟨mL + mR - j.1, by omega⟩ :=
  rfl

@[simp]
lemma reflect_σ (j : Fin (mR + 1 + mL)) (z : ℂ) :
    p.reflect.σ j z = p.σ ⟨mL + mR - j.1, by omega⟩ z :=
  rfl

@[simp]
lemma reflect_γ (j : Fin (mR + 1 + mL)) (z : ℂ) :
    p.reflect.γ j z = p.γ ⟨mL + mR - j.1, by omega⟩ z :=
  rfl

@[simp]
lemma reflect_θStar (i : Fin (mR + mL)) :
    p.reflect.θStar i = p.θStar ⟨mL + mR - 1 - i.1, by omega⟩ := by
  by_cases hi : i.1 < mR
  · have hi' : ¬(mL + mR - 1 - i.1 < mL) := by omega
    simp only [θStar, reflect, hi, hi', ↓reduceIte]
    have h1 : (⟨mL + mR - (i.1 + 1), by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL + mR - 1 - i.1, by omega⟩ := by
      ext; dsimp; omega
    have h2 : (⟨mL + mR - i.1, by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨(mL + mR - 1 - i.1) + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [h1, h2]
  · have hi' : mL + mR - 1 - i.1 < mL := by omega
    simp only [θStar, reflect, hi, hi', ↓reduceIte]
    have h1 : (⟨mL + mR - i.1, by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨(mL + mR - 1 - i.1) + 1, by omega⟩ := by
      ext; dsimp; omega
    have h2 : (⟨mL + mR - (i.1 + 1), by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL + mR - 1 - i.1, by omega⟩ := by
      ext; dsimp; omega
    rw [h1, h2]

end Geometry

/-! ### Laplace-transformed 1D subdomain BVP solutions and ODE verification -/

section SubdomainBVP

private lemma hasDerivAt_ofReal_sub (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((t - x₀ : ℝ) : ℂ)) (1 : ℂ) x := by
  simpa using ((hasDerivAt_id x).sub_const x₀).ofReal_comp

private lemma hasDerivAt_ofReal_const_sub (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((x₀ - t : ℝ) : ℂ)) (-1 : ℂ) x := by
  simpa using ((hasDerivAt_const x x₀).sub (hasDerivAt_id x)).ofReal_comp

private lemma hasDerivAt_sinh_sub (c : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.sinh (((t - x₀ : ℝ) : ℂ) * c))
      (c * Complex.cosh (((x - x₀ : ℝ) : ℂ) * c)) x := by
  have h1 := (hasDerivAt_ofReal_sub x₀ x).mul_const c
  simpa [mul_comm] using! (Complex.hasDerivAt_sinh _).comp x h1

private lemma hasDerivAt_cosh_sub (c : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cosh (((t - x₀ : ℝ) : ℂ) * c))
      (c * Complex.sinh (((x - x₀ : ℝ) : ℂ) * c)) x := by
  have h1 := (hasDerivAt_ofReal_sub x₀ x).mul_const c
  simpa [mul_comm] using! (Complex.hasDerivAt_cosh _).comp x h1

private lemma hasDerivAt_sinh_const_sub (c : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.sinh (((x₀ - t : ℝ) : ℂ) * c))
      (-c * Complex.cosh (((x₀ - x : ℝ) : ℂ) * c)) x := by
  have h1 := (hasDerivAt_ofReal_const_sub x₀ x).mul_const c
  simpa [mul_comm, neg_mul] using! (Complex.hasDerivAt_sinh _).comp x h1

private lemma hasDerivAt_cosh_const_sub (c : ℂ) (x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cosh (((x₀ - t : ℝ) : ℂ) * c))
      (-c * Complex.sinh (((x₀ - x : ℝ) : ℂ) * c)) x := by
  have h1 := (hasDerivAt_ofReal_const_sub x₀ x).mul_const c
  simpa [mul_comm, neg_mul] using! (Complex.hasDerivAt_cosh _).comp x h1

private lemma ode_from_second_deriv {f f' : ℝ → ℂ} {κ : ℝ} (hκ : (κ : ℂ) ≠ 0) {z : ℂ}
    (h1 : ∀ t, HasDerivAt f (f' t) t)
    (h2 : ∀ t, HasDerivAt f' ((z ^ 2 / (κ : ℂ)) * f t) t) (x : ℝ) :
    (κ : ℂ) * deriv^[2] f x - z ^ 2 * f x = 0 := by
  have hdf : deriv f = f' := funext fun t ↦ (h1 t).deriv
  have hd2 : deriv^[2] f x = (z ^ 2 / (κ : ℂ)) * f x := by
    change deriv (deriv f) x = _
    rw [hdf]
    exact (h2 x).deriv
  rw [hd2]
  field_simp [hκ]
  ring

variable {mL mR : ℕ} (p : SplitParams mL mR)

private lemma arg_eq_hz (j : Fin (mL + 1 + mR)) (z : ℂ) :
    ((p.a j : ℝ) : ℂ) * (z / (Real.sqrt (p.κ j) : ℂ)) = (p.h j : ℂ) * z := by
  simp only [h, Complex.ofReal_div]
  ring

/-- Backward-recursive left interface flux `ẑ_μ` for `d = mL - 1 - μ`
(`\eqref{DNWR10}`-`\eqref{DNWR11}`). -/
noncomputable def zHatLDown (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) : ℕ → ℂ
  | 0 =>
    let iL : Fin (mL + mR) := ⟨mL - 1, by have := p.hmL; omega⟩;
    let iR : Fin (mL + mR) := ⟨mL, by have := p.hmR; omega⟩;
    let jM := subMid mL mR;
    (-(z / Real.sqrt (p.κ jM))) * (p.γ jM z / p.σ jM z) * wPrev iL +
      (z / Real.sqrt (p.κ jM)) * (1 / p.σ jM z) * wPrev iR
  | d + 1 =>
    if hd : d + 1 < mL then
      let μ := mL - 1 - (d + 1);
      let j1 : Fin (mL + 1 + mR) := ⟨μ + 1, by omega⟩;
      let j2 : Fin (mL + 1 + mR) := ⟨μ + 2, by omega⟩;
      let iμ : Fin (mL + mR) := ⟨μ, by omega⟩;
      (-(z / Real.sqrt (p.κ j1))) * (p.σ j1 z / p.γ j1 z) * wPrev iμ +
        (p.κ j2 / (p.κ j1 * p.γ j1 z)) * zHatLDown z wPrev d
    else 0

/-- Left interface normal flux vector `ẑ_μ` (`1 ≤ μ ≤ mL`, 0-indexed). -/
noncomputable def zHatL (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (μ : Fin mL) : ℂ :=
  p.zHatLDown z wPrev (mL - 1 - μ.1)

/-- Explicit flux formula `\eqref{DNWR11}` at the middle-left interface `mL - 1`. -/
theorem zHatL_last (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    p.zHatL z wPrev ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩ =
      -(z / Real.sqrt (p.κ (subMid mL mR))) *
          (p.γ (subMid mL mR) z / p.σ (subMid mL mR) z) *
          wPrev ⟨mL - 1, by have := p.hmL; omega⟩ +
        (z / Real.sqrt (p.κ (subMid mL mR))) * (1 / p.σ (subMid mL mR) z) *
          wPrev ⟨mL, by have := p.hmR; omega⟩ := by
  simp [zHatL, zHatLDown]

/-- Recursive flux formula `\eqref{DNWR10}` for `μ + 1 < mL`. -/
theorem zHatL_step (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) {μ : Fin mL} (hμ : μ.1 + 1 < mL) :
    p.zHatL z wPrev μ =
      -(z / Real.sqrt (p.κ ⟨μ.1 + 1, by omega⟩)) *
          (p.σ ⟨μ.1 + 1, by omega⟩ z / p.γ ⟨μ.1 + 1, by omega⟩ z) *
          wPrev (ifaceL mL mR μ) +
        (p.κ ⟨μ.1 + 2, by omega⟩ / (p.κ ⟨μ.1 + 1, by omega⟩ * p.γ ⟨μ.1 + 1, by omega⟩ z)) *
          p.zHatL z wPrev ⟨μ.1 + 1, hμ⟩ := by
  have hd : mL - 1 - μ.1 = (mL - 1 - (μ.1 + 1)) + 1 := by omega
  have hlt : (mL - 1 - (μ.1 + 1)) + 1 < mL := by omega
  have hμeq : mL - 1 - ((mL - 1 - (μ.1 + 1)) + 1) = μ.1 := by omega
  rw [zHatL, hd, zHatLDown]
  simp only [hlt, ↓reduceDIte, hμeq, ifaceL, zHatL]

/-- Forward-recursive right interface flux `ẑ_{mL + r}` (`\eqref{DNWR12}`-`\eqref{DNWR13}`). -/
noncomputable def zHatRUp (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) : ℕ → ℂ
  | 0 =>
    let iL : Fin (mL + mR) := ⟨mL - 1, by have := p.hmL; omega⟩;
    let iR : Fin (mL + mR) := ⟨mL, by have := p.hmR; omega⟩;
    let jM := subMid mL mR;
    (z / Real.sqrt (p.κ jM)) * (1 / p.σ jM z) * wPrev iL -
      (z / Real.sqrt (p.κ jM)) * (p.γ jM z / p.σ jM z) * wPrev iR
  | r + 1 =>
    if hr : r + 1 < mR then
      let jPrev : Fin (mL + 1 + mR) := ⟨mL + r, by omega⟩;
      let jCur : Fin (mL + 1 + mR) := ⟨mL + r + 1, by omega⟩;
      let iCur : Fin (mL + mR) := ⟨mL + r + 1, by omega⟩;
      (p.κ jPrev / (p.κ jCur * p.γ jCur z)) * zHatRUp z wPrev r -
        (z / Real.sqrt (p.κ jCur)) * (p.σ jCur z / p.γ jCur z) * wPrev iCur
    else 0

/-- Right interface normal flux vector `ẑ_{mL + 1 + r}` (`0 ≤ r < mR`). -/
noncomputable def zHatR (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (r : Fin mR) : ℂ :=
  p.zHatRUp z wPrev r.1

/-- Explicit flux formula `\eqref{DNWR12}` at the middle-right interface `r = 0`. -/
theorem zHatR_zero (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    p.zHatR z wPrev ⟨0, p.hmR⟩ =
      (z / Real.sqrt (p.κ (subMid mL mR))) * (1 / p.σ (subMid mL mR) z) *
          wPrev ⟨mL - 1, by have := p.hmL; omega⟩ -
        (z / Real.sqrt (p.κ (subMid mL mR))) *
          (p.γ (subMid mL mR) z / p.σ (subMid mL mR) z) *
          wPrev ⟨mL, by have := p.hmR; omega⟩ := by
  simp [zHatR, zHatRUp]

/-- Recursive flux formula `\eqref{DNWR13}` for `r + 1 < mR`. -/
theorem zHatR_succ (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) {r : ℕ} (hr : r + 1 < mR) :
    p.zHatR z wPrev ⟨r + 1, hr⟩ =
      (p.κ ⟨mL + r, by omega⟩ / (p.κ ⟨mL + r + 1, by omega⟩ * p.γ ⟨mL + r + 1, by omega⟩ z)) *
          p.zHatR z wPrev ⟨r, Nat.lt_of_succ_lt hr⟩ -
        (z / Real.sqrt (p.κ ⟨mL + r + 1, by omega⟩)) *
          (p.σ ⟨mL + r + 1, by omega⟩ z / p.γ ⟨mL + r + 1, by omega⟩ z) *
          wPrev ⟨mL + r + 1, by omega⟩ := by
  simp [zHatR, zHatRUp, hr]

/-- Reflection correspondence between `zHatR` and `zHatL` on `p.reflect`. -/
theorem zHatR_eq_zHatL_reflect (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (r : Fin mR) :
    p.zHatR z wPrev r =
      p.reflect.zHatL z (fun i ↦ wPrev ⟨mL + mR - 1 - i.1, by omega⟩) (Fin.rev r) := by
  rcases r with ⟨r, hr⟩
  induction r with
  | zero =>
    have hrev : Fin.rev (⟨0, hr⟩ : Fin mR) = ⟨mR - 1, Nat.sub_lt p.hmR Nat.one_pos⟩ := by
      ext; dsimp
    rw [hrev, p.zHatR_zero, p.reflect.zHatL_last]
    have hm1 : (⟨mL + mR - (subMid mR mL).1, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
      ext; dsimp [subMid]; omega
    have hiL : (⟨mL + mR - 1 - (mR - 1), by omega⟩ : Fin (mL + mR)) =
        ⟨mL, by have := p.hmR; omega⟩ := by
      ext; dsimp; omega
    have hiR : (⟨mL + mR - 1 - mR, by omega⟩ : Fin (mL + mR)) =
        ⟨mL - 1, by have := p.hmL; omega⟩ := by
      ext; dsimp; omega
    have hκ : p.reflect.κ (subMid mR mL) = p.κ (subMid mL mR) := by
      change p.κ ⟨mL + mR - (subMid mR mL).1, by omega⟩ = p.κ (subMid mL mR)
      rw [hm1]
    have hγ : p.reflect.γ (subMid mR mL) z = p.γ (subMid mL mR) z := by
      rw [reflect_γ, hm1]
    have hσ : p.reflect.σ (subMid mR mL) z = p.σ (subMid mL mR) z := by
      rw [reflect_σ, hm1]
    rw [hκ, hγ, hσ, hiL, hiR]
    ring
  | succ r ih =>
    have hr0 : r < mR := Nat.lt_of_succ_lt hr
    have hrev_lt : (Fin.rev (⟨r + 1, hr⟩ : Fin mR)).1 + 1 < mR := by
      dsimp; omega
    have hrev_succ : (⟨(Fin.rev (⟨r + 1, hr⟩ : Fin mR)).1 + 1, hrev_lt⟩ : Fin mR) =
        Fin.rev ⟨r, hr0⟩ := by
      ext; dsimp; omega
    rw [p.zHatR_succ z wPrev hr, p.reflect.zHatL_step z _ hrev_lt, hrev_succ, ← ih hr0]
    have hκ1 : p.reflect.κ ⟨(Fin.rev (⟨r + 1, hr⟩ : Fin mR)).1 + 1, by omega⟩ =
        p.κ ⟨mL + r + 1, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; dsimp; omega
    have hκ2 : p.reflect.κ ⟨(Fin.rev (⟨r + 1, hr⟩ : Fin mR)).1 + 2, by omega⟩ =
        p.κ ⟨mL + r, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; dsimp; omega
    have hγ1 : p.reflect.γ ⟨(Fin.rev (⟨r + 1, hr⟩ : Fin mR)).1 + 1, by omega⟩ z =
        p.γ ⟨mL + r + 1, by omega⟩ z := by
      rw [reflect_γ]; congr 1; ext; dsimp; omega
    have hσ1 : p.reflect.σ ⟨(Fin.rev (⟨r + 1, hr⟩ : Fin mR)).1 + 1, by omega⟩ z =
        p.σ ⟨mL + r + 1, by omega⟩ z := by
      rw [reflect_σ]; congr 1; ext; dsimp; omega
    have hi : (⟨mL + mR - 1 - (ifaceL mR mL (Fin.rev ⟨r + 1, hr⟩)).1, by omega⟩ :
        Fin (mL + mR)) = ⟨mL + r + 1, by omega⟩ := by
      ext; dsimp [ifaceL]; omega
    rw [hκ1, hκ2, hγ1, hσ1, hi]
    ring

/-- Explicit solution `\eqref{DNWR5}` on the middle subdomain `mL`. -/
noncomputable def uHatMid (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (x : ℝ) : ℂ :=
  let j := subMid mL mR
  let c := z / (Real.sqrt (p.κ j) : ℂ)
  let iL : Fin (mL + mR) := ⟨mL - 1, by have := p.hmL; omega⟩
  let iR : Fin (mL + mR) := ⟨mL, by have := p.hmR; omega⟩
  (p.σ j z)⁻¹ *
    (wPrev iR * Complex.sinh (((x - p.leftX j : ℝ) : ℂ) * c) +
      wPrev iL * Complex.sinh (((p.rightX j - x : ℝ) : ℂ) * c))

/-- Explicit solution `\eqref{DNWR6}` on left subdomain `μ : Fin mL`. -/
noncomputable def uHatLeft (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mL → ℂ)
    (μ : Fin mL) (x : ℝ) : ℂ :=
  let j : Fin (mL + 1 + mR) := ⟨μ.1, by omega⟩
  let jNext : Fin (mL + 1 + mR) := ⟨μ.1 + 1, by omega⟩
  let c := z / (Real.sqrt (p.κ j) : ℂ)
  let wL := if h0 : μ.1 = 0 then 0 else wPrev ⟨μ.1 - 1, by omega⟩
  (p.γ j z)⁻¹ *
    (((p.κ jNext : ℂ) * zFlux μ / (z * (Real.sqrt (p.κ j) : ℂ))) *
        Complex.sinh (((x - p.leftX j : ℝ) : ℂ) * c) +
      wL * Complex.cosh (((p.rightX j - x : ℝ) : ℂ) * c))

/-- Explicit solution `\eqref{DNWR7}` on right subdomain `r : Fin mR` (`mL + 1 + r`). -/
noncomputable def uHatRight (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mR → ℂ)
    (r : Fin mR) (x : ℝ) : ℂ :=
  let j : Fin (mL + 1 + mR) := ⟨mL + 1 + r.1, by omega⟩
  let jPrev : Fin (mL + 1 + mR) := ⟨mL + r.1, by omega⟩
  let c := z / (Real.sqrt (p.κ j) : ℂ)
  let wR := if hr : r.1 + 1 < mR then wPrev ⟨mL + r.1 + 1, by omega⟩ else 0
  (p.γ j z)⁻¹ *
    (wR * Complex.cosh (((x - p.leftX j : ℝ) : ℂ) * c) +
      ((p.κ jPrev : ℂ) * zFlux r / (z * (Real.sqrt (p.κ j) : ℂ))) *
        Complex.sinh (((p.rightX j - x : ℝ) : ℂ) * c))

/-- Reflection identity relating `uHatRight` and `p.reflect.uHatLeft`. -/
lemma uHatRight_eq_uHatLeft_reflect (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mR → ℂ)
    (r : Fin mR) (x : ℝ) :
    p.uHatRight z wPrev zFlux r x =
      p.reflect.uHatLeft z (fun i ↦ wPrev ⟨mL + mR - 1 - i.1, by omega⟩)
        (fun k ↦ zFlux (Fin.rev k)) (Fin.rev r) (-x) := by
  simp only [uHatRight, uHatLeft]
  have hj : (⟨mL + mR - (Fin.rev r).1, by omega⟩ : Fin (mL + 1 + mR)) =
      ⟨mL + 1 + r.1, by omega⟩ := by
    ext; dsimp; omega
  have hjNext : (⟨mL + mR - ((Fin.rev r).1 + 1), by omega⟩ : Fin (mL + 1 + mR)) =
      ⟨mL + r.1, by omega⟩ := by
    ext; dsimp; omega
  have hκ : p.reflect.κ ⟨(Fin.rev r).1, by omega⟩ = p.κ ⟨mL + 1 + r.1, by omega⟩ := by
    change p.κ _ = _; rw [hj]
  have hκNext : p.reflect.κ ⟨(Fin.rev r).1 + 1, by omega⟩ = p.κ ⟨mL + r.1, by omega⟩ := by
    change p.κ _ = _; rw [hjNext]
  have hγ : p.reflect.γ ⟨(Fin.rev r).1, by omega⟩ z = p.γ ⟨mL + 1 + r.1, by omega⟩ z := by
    rw [reflect_γ, hj]
  have hxL : (-x - p.reflect.leftX ⟨(Fin.rev r).1, by omega⟩) =
      p.rightX ⟨mL + 1 + r.1, by omega⟩ - x := by
    simp only [leftX, rightX, reflect]
    have : (⟨mL + mR + 1 - (Fin.rev r).1, by omega⟩ : Fin (mL + mR + 2)) =
        ⟨mL + 1 + r.1 + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [this]; ring
  have hxR : (p.reflect.rightX ⟨(Fin.rev r).1, by omega⟩ - -x) =
      x - p.leftX ⟨mL + 1 + r.1, by omega⟩ := by
    simp only [leftX, rightX, reflect]
    have : (⟨mL + mR + 1 - ((Fin.rev r).1 + 1), by omega⟩ : Fin (mL + mR + 2)) =
        ⟨mL + 1 + r.1, by omega⟩ := by
      ext; dsimp; omega
    rw [this]; ring
  have hw : (if hr : r.1 + 1 < mR then wPrev ⟨mL + r.1 + 1, by omega⟩ else 0) =
      if h0 : (Fin.rev r).1 = 0 then 0
      else wPrev ⟨mL + mR - 1 - ((Fin.rev r).1 - 1), by omega⟩ := by
    by_cases hr : r.1 + 1 < mR
    · have h0 : (Fin.rev r).1 ≠ 0 := by simp; omega
      simp only [hr, h0, ↓reduceDIte]
      congr 1; ext; simp; omega
    · have h0 : (Fin.rev r).1 = 0 := by simp; omega
      simp only [hr, h0, ↓reduceDIte]
  have hzrev : zFlux (Fin.rev (Fin.rev r)) = zFlux r := by simp
  rw [hκ, hκNext, hγ, hxL, hxR, hw, hzrev]
  ring

/-- First and second `HasDerivAt` for `uHatMid` on `ℝ`. -/
theorem hasDerivAt_uHatMid (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    let j := subMid mL mR
    let c := z / (Real.sqrt (p.κ j) : ℂ)
    let iL : Fin (mL + mR) := ⟨mL - 1, by have := p.hmL; omega⟩
    let iR : Fin (mL + mR) := ⟨mL, by have := p.hmR; omega⟩
    let u' : ℝ → ℂ := fun x ↦
      (p.σ j z)⁻¹ *
        (wPrev iR * (c * Complex.cosh (((x - p.leftX j : ℝ) : ℂ) * c)) +
          wPrev iL * (-c * Complex.cosh (((p.rightX j - x : ℝ) : ℂ) * c)))
    (∀ x, HasDerivAt (p.uHatMid z wPrev) (u' x) x) ∧
      (∀ x, HasDerivAt u' ((z ^ 2 / (p.κ j : ℂ)) * p.uHatMid z wPrev x) x) := by
  dsimp only
  set j := subMid mL mR
  set c := z / (Real.sqrt (p.κ j) : ℂ)
  have hc2 : c * c = z ^ 2 / (p.κ j : ℂ) := by
    dsimp [c]
    rw [div_mul_div_comm, ← sq, ← sq, p.sqrt_κ_sq j]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ((hasDerivAt_sinh_sub c (p.leftX j) x).const_mul _ |>.add
      ((hasDerivAt_sinh_const_sub c (p.rightX j) x).const_mul _)).const_mul _
  · have h2 := (((hasDerivAt_cosh_sub c (p.leftX j) x).const_mul c).const_mul
        (wPrev ⟨mL, by have := p.hmR; omega⟩) |>.add
      (((hasDerivAt_cosh_const_sub c (p.rightX j) x).const_mul (-c)).const_mul
        (wPrev ⟨mL - 1, by have := p.hmL; omega⟩))).const_mul (p.σ j z)⁻¹
    convert h2 using 1
    simp only [uHatMid, ← hc2]
    ring

/-- Middle-subdomain solution `uHatMid` satisfies `(κ_{mL+1} * d²/dx² - z²) uHatMid = 0`. -/
theorem uHatMid_ode (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (x : ℝ) :
    (p.κ (subMid mL mR) : ℂ) * deriv^[2] (p.uHatMid z wPrev) x -
      z ^ 2 * p.uHatMid z wPrev x = 0 := by
  have ⟨h1, h2⟩ := p.hasDerivAt_uHatMid z wPrev
  exact ode_from_second_deriv (p.κ_ne_zero (subMid mL mR)) h1 h2 x

/-- First and second `HasDerivAt` for `uHatLeft` on `ℝ`. -/
theorem hasDerivAt_uHatLeft (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mL → ℂ)
    (μ : Fin mL) :
    let j : Fin (mL + 1 + mR) := ⟨μ.1, by omega⟩
    let jNext : Fin (mL + 1 + mR) := ⟨μ.1 + 1, by omega⟩
    let c := z / (Real.sqrt (p.κ j) : ℂ)
    let wL := if h0 : μ.1 = 0 then 0 else wPrev ⟨μ.1 - 1, by omega⟩
    let u' : ℝ → ℂ := fun x ↦
      (p.γ j z)⁻¹ *
        (((p.κ jNext : ℂ) * zFlux μ / (z * (Real.sqrt (p.κ j) : ℂ))) *
            (c * Complex.cosh (((x - p.leftX j : ℝ) : ℂ) * c)) +
          wL * (-c * Complex.sinh (((p.rightX j - x : ℝ) : ℂ) * c)))
    (∀ x, HasDerivAt (p.uHatLeft z wPrev zFlux μ) (u' x) x) ∧
      (∀ x, HasDerivAt u' ((z ^ 2 / (p.κ j : ℂ)) * p.uHatLeft z wPrev zFlux μ x) x) := by
  dsimp only
  set j : Fin (mL + 1 + mR) := ⟨μ.1, by omega⟩
  set c := z / (Real.sqrt (p.κ j) : ℂ)
  have hc2 : c * c = z ^ 2 / (p.κ j : ℂ) := by
    dsimp [c]
    rw [div_mul_div_comm, ← sq, ← sq, p.sqrt_κ_sq j]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ((hasDerivAt_sinh_sub c (p.leftX j) x).const_mul _ |>.add
      ((hasDerivAt_cosh_const_sub c (p.rightX j) x).const_mul _)).const_mul _
  · set jNext : Fin (mL + 1 + mR) := ⟨μ.1 + 1, by omega⟩
    set wL := if h0 : μ.1 = 0 then 0 else wPrev ⟨μ.1 - 1, by omega⟩
    have h2 := (((hasDerivAt_cosh_sub c (p.leftX j) x).const_mul c).const_mul
        ((p.κ jNext : ℂ) * zFlux μ / (z * (Real.sqrt (p.κ j) : ℂ))) |>.add
      (((hasDerivAt_sinh_const_sub c (p.rightX j) x).const_mul (-c)).const_mul wL)).const_mul
      (p.γ j z)⁻¹
    convert h2 using 1
    simp only [uHatLeft, ← hc2]
    ring

/-- Left-subdomain solution `uHatLeft` satisfies `(κ_μ * d²/dx² - z²) uHatLeft = 0`. -/
theorem uHatLeft_ode (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mL → ℂ)
    (μ : Fin mL) (x : ℝ) :
    (p.κ ⟨μ.1, by omega⟩ : ℂ) * deriv^[2] (p.uHatLeft z wPrev zFlux μ) x -
      z ^ 2 * p.uHatLeft z wPrev zFlux μ x = 0 := by
  have ⟨h1, h2⟩ := p.hasDerivAt_uHatLeft z wPrev zFlux μ
  exact ode_from_second_deriv (p.κ_ne_zero ⟨μ.1, by omega⟩) h1 h2 x

/-- First and second `HasDerivAt` for `uHatRight` on `ℝ`. -/
theorem hasDerivAt_uHatRight (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mR → ℂ)
    (r : Fin mR) :
    let j : Fin (mL + 1 + mR) := ⟨mL + 1 + r.1, by omega⟩
    let jPrev : Fin (mL + 1 + mR) := ⟨mL + r.1, by omega⟩
    let c := z / (Real.sqrt (p.κ j) : ℂ)
    let wR := if hr : r.1 + 1 < mR then wPrev ⟨mL + r.1 + 1, by omega⟩ else 0
    let u' : ℝ → ℂ := fun x ↦
      (p.γ j z)⁻¹ *
        (wR * (c * Complex.sinh (((x - p.leftX j : ℝ) : ℂ) * c)) +
          ((p.κ jPrev : ℂ) * zFlux r / (z * (Real.sqrt (p.κ j) : ℂ))) *
            (-c * Complex.cosh (((p.rightX j - x : ℝ) : ℂ) * c)))
    (∀ x, HasDerivAt (p.uHatRight z wPrev zFlux r) (u' x) x) ∧
      (∀ x, HasDerivAt u' ((z ^ 2 / (p.κ j : ℂ)) * p.uHatRight z wPrev zFlux r x) x) := by
  dsimp only
  set j : Fin (mL + 1 + mR) := ⟨mL + 1 + r.1, by omega⟩
  set c := z / (Real.sqrt (p.κ j) : ℂ)
  have hc2 : c * c = z ^ 2 / (p.κ j : ℂ) := by
    dsimp [c]
    rw [div_mul_div_comm, ← sq, ← sq, p.sqrt_κ_sq j]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ((hasDerivAt_cosh_sub c (p.leftX j) x).const_mul _ |>.add
      ((hasDerivAt_sinh_const_sub c (p.rightX j) x).const_mul _)).const_mul _
  · set jPrev : Fin (mL + 1 + mR) := ⟨mL + r.1, by omega⟩
    set wR := if hr : r.1 + 1 < mR then wPrev ⟨mL + r.1 + 1, by omega⟩ else 0
    have h2 := (((hasDerivAt_sinh_sub c (p.leftX j) x).const_mul c).const_mul wR |>.add
      (((hasDerivAt_cosh_const_sub c (p.rightX j) x).const_mul (-c)).const_mul
        ((p.κ jPrev : ℂ) * zFlux r / (z * (Real.sqrt (p.κ j) : ℂ))))).const_mul (p.γ j z)⁻¹
    convert h2 using 1
    simp only [uHatRight, ← hc2]
    ring

/-- Right-subdomain solution `uHatRight` satisfies `(κ_ι * d²/dx² - z²) uHatRight = 0`. -/
theorem uHatRight_ode (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mR → ℂ)
    (r : Fin mR) (x : ℝ) :
    (p.κ ⟨mL + 1 + r.1, by omega⟩ : ℂ) * deriv^[2] (p.uHatRight z wPrev zFlux r) x -
      z ^ 2 * p.uHatRight z wPrev zFlux r x = 0 := by
  have ⟨h1, h2⟩ := p.hasDerivAt_uHatRight z wPrev zFlux r
  exact ode_from_second_deriv (p.κ_ne_zero ⟨mL + 1 + r.1, by omega⟩) h1 h2 x

/-- Left Dirichlet boundary value of `uHatMid` at `x_{mL}` (`\eqref{DNWR1}`). -/
theorem uHatMid_left_bc {z : ℂ} (hσ : p.σ (subMid mL mR) z ≠ 0)
    (wPrev : Fin (mL + mR) → ℂ) :
    p.uHatMid z wPrev (p.leftX (subMid mL mR)) = wPrev ⟨mL - 1, by have := p.hmL; omega⟩ := by
  simp only [uHatMid, sub_self, Complex.ofReal_zero, zero_mul, Complex.sinh_zero, mul_zero,
    zero_add, rightX_sub_leftX, p.arg_eq_hz, σ] at hσ ⊢
  field_simp [hσ]

/-- Right Dirichlet boundary value of `uHatMid` at `x_{mL+1}` (`\eqref{DNWR1}`). -/
theorem uHatMid_right_bc {z : ℂ} (hσ : p.σ (subMid mL mR) z ≠ 0)
    (wPrev : Fin (mL + mR) → ℂ) :
    p.uHatMid z wPrev (p.rightX (subMid mL mR)) = wPrev ⟨mL, by have := p.hmR; omega⟩ := by
  simp only [uHatMid, sub_self, Complex.ofReal_zero, zero_mul, Complex.sinh_zero, mul_zero,
    add_zero, rightX_sub_leftX, p.arg_eq_hz, σ] at hσ ⊢
  field_simp [hσ]

/-- Left Dirichlet boundary value of `uHatLeft` at `x_{μ}` (`\eqref{DNWR2}`). -/
theorem uHatLeft_left_bc {z : ℂ} {μ : Fin mL} (hγ : p.γ ⟨μ.1, by omega⟩ z ≠ 0)
    (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mL → ℂ) :
    p.uHatLeft z wPrev zFlux μ (p.leftX ⟨μ.1, by omega⟩) =
      if h0 : μ.1 = 0 then 0 else wPrev ⟨μ.1 - 1, by omega⟩ := by
  simp only [uHatLeft, sub_self, Complex.ofReal_zero, zero_mul, Complex.sinh_zero, mul_zero,
    zero_add, rightX_sub_leftX, p.arg_eq_hz, γ] at hγ ⊢
  field_simp [hγ]

/-- Right Dirichlet boundary value of `uHatRight` at `x_{mL + r + 2}` (`\eqref{DNWR2}`). -/
theorem uHatRight_right_bc {z : ℂ} {r : Fin mR} (hγ : p.γ ⟨mL + 1 + r.1, by omega⟩ z ≠ 0)
    (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mR → ℂ) :
    p.uHatRight z wPrev zFlux r (p.rightX ⟨mL + 1 + r.1, by omega⟩) =
      if hr : r.1 + 1 < mR then wPrev ⟨mL + r.1 + 1, by omega⟩ else 0 := by
  simp only [uHatRight, sub_self, Complex.ofReal_zero, zero_mul, Complex.sinh_zero, mul_zero,
    add_zero, rightX_sub_leftX, p.arg_eq_hz, γ] at hγ ⊢
  field_simp [hγ]

/-- Derivative of `uHatMid` at the middle-left interface `x_{mL}` equals `zHatL (mL - 1)`. -/
theorem deriv_uHatMid_left (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    deriv (p.uHatMid z wPrev) (p.leftX (subMid mL mR)) =
      p.zHatL z wPrev ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩ := by
  have ⟨h1, _⟩ := p.hasDerivAt_uHatMid z wPrev
  rw [(h1 (p.leftX (subMid mL mR))).deriv, p.zHatL_last]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cosh_zero, mul_one,
    rightX_sub_leftX, p.arg_eq_hz, γ]
  ring

/-- Negative derivative of `uHatMid` at the middle-right interface `x_{mL+1}` equals `zHatR 0`. -/
theorem neg_deriv_uHatMid_right (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    -deriv (p.uHatMid z wPrev) (p.rightX (subMid mL mR)) =
      p.zHatR z wPrev ⟨0, p.hmR⟩ := by
  have ⟨h1, _⟩ := p.hasDerivAt_uHatMid z wPrev
  rw [(h1 (p.rightX (subMid mL mR))).deriv, p.zHatR_zero]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cosh_zero, mul_one,
    rightX_sub_leftX, p.arg_eq_hz, γ]
  ring

/-- Right-endpoint derivative of `uHatLeft μ` gives flux `κ_{μ} u'_{μ} = κ_{μ+1} zFlux μ`. -/
theorem flux_uHatLeft_right {z : ℂ} (hz : z ≠ 0) {μ : Fin mL}
    (hγ : p.γ ⟨μ.1, by omega⟩ z ≠ 0) (wPrev : Fin (mL + mR) → ℂ) (zFlux : Fin mL → ℂ) :
    (p.κ ⟨μ.1, by omega⟩ : ℂ) *
        deriv (p.uHatLeft z wPrev zFlux μ) (p.rightX ⟨μ.1, by omega⟩) =
      (p.κ ⟨μ.1 + 1, by omega⟩ : ℂ) * zFlux μ := by
  have ⟨h1, _⟩ := p.hasDerivAt_uHatLeft z wPrev zFlux μ
  rw [(h1 (p.rightX ⟨μ.1, by omega⟩)).deriv]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.sinh_zero, mul_zero, add_zero,
    rightX_sub_leftX, p.arg_eq_hz, γ, mul_comm z] at hγ ⊢
  field_simp [hz, hγ, p.sqrt_κ_ne_zero _, p.κ_ne_zero _]
  rw [p.sqrt_κ_sq]
  ring

/-- Left-endpoint derivative of `uHatLeft (μ+1)` matches `zHatL μ` (`\eqref{DNWR10}`). -/
theorem deriv_uHatLeft_left {z : ℂ} (hz : z ≠ 0) {μ : Fin mL} (hμ : μ.1 + 1 < mL)
    (hγ : p.γ ⟨μ.1 + 1, by omega⟩ z ≠ 0) (wPrev : Fin (mL + mR) → ℂ) :
    deriv (p.uHatLeft z wPrev (p.zHatL z wPrev) ⟨μ.1 + 1, hμ⟩)
        (p.leftX ⟨μ.1 + 1, by omega⟩) =
      p.zHatL z wPrev μ := by
  have ⟨h1, _⟩ := p.hasDerivAt_uHatLeft z wPrev (p.zHatL z wPrev) ⟨μ.1 + 1, hμ⟩
  rw [(h1 (p.leftX ⟨μ.1 + 1, by omega⟩)).deriv, p.zHatL_step z wPrev hμ]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cosh_zero, mul_one,
    rightX_sub_leftX, p.arg_eq_hz, σ, γ, ifaceL, mul_comm z, Nat.succ_ne_zero, ↓reduceDIte,
    Nat.add_sub_cancel] at hγ ⊢
  field_simp [hz, hγ, p.sqrt_κ_ne_zero _, p.κ_ne_zero _]
  ring_nf
  rw [p.sqrt_κ_sq]

/-- Flux continuity `\eqref{DNWR2}` across every left interface `μ : Fin mL`. -/
theorem left_flux_matching {z : ℂ} (hz : z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (wPrev : Fin (mL + mR) → ℂ) (μ : Fin mL) :
    (p.κ ⟨μ.1, by omega⟩ : ℂ) *
        deriv (p.uHatLeft z wPrev (p.zHatL z wPrev) μ) (p.rightX ⟨μ.1, by omega⟩) =
      (p.κ ⟨μ.1 + 1, by omega⟩ : ℂ) *
        (if hμ : μ.1 + 1 < mL then
          deriv (p.uHatLeft z wPrev (p.zHatL z wPrev) ⟨μ.1 + 1, hμ⟩)
            (p.leftX ⟨μ.1 + 1, by omega⟩)
        else
          deriv (p.uHatMid z wPrev) (p.leftX (subMid mL mR))) := by
  rw [p.flux_uHatLeft_right hz (hγ _) wPrev (p.zHatL z wPrev)]
  by_cases hμ : μ.1 + 1 < mL
  · simp only [hμ, ↓reduceDIte]
    rw [p.deriv_uHatLeft_left hz hμ (hγ _)]
  · simp only [hμ, ↓reduceDIte]
    have hlast : μ = ⟨mL - 1, Nat.sub_lt p.hmL Nat.one_pos⟩ := by
      ext; dsimp; omega
    rw [hlast, p.deriv_uHatMid_left]

/-- Left-endpoint derivative of `uHatRight r` gives flux `κ_{mL+r+2} u' = -κ_{mL+r+1} zFlux r`. -/
theorem flux_uHatRight_left {z : ℂ} (hz : z ≠ 0) {r : Fin mR}
    (hγ : p.γ ⟨mL + 1 + r.1, by omega⟩ z ≠ 0) (wPrev : Fin (mL + mR) → ℂ)
    (zFlux : Fin mR → ℂ) :
    (p.κ ⟨mL + 1 + r.1, by omega⟩ : ℂ) *
        deriv (p.uHatRight z wPrev zFlux r) (p.leftX ⟨mL + 1 + r.1, by omega⟩) =
      -(p.κ ⟨mL + r.1, by omega⟩ : ℂ) * zFlux r := by
  have ⟨h1, _⟩ := p.hasDerivAt_uHatRight z wPrev zFlux r
  rw [(h1 (p.leftX ⟨mL + 1 + r.1, by omega⟩)).deriv]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.sinh_zero, mul_zero, zero_add,
    rightX_sub_leftX, p.arg_eq_hz, γ, mul_comm z] at hγ ⊢
  field_simp [hz, hγ, p.sqrt_κ_ne_zero _, p.κ_ne_zero _]
  rw [p.sqrt_κ_sq]
  ring

/-- Right-endpoint negative derivative of `uHatRight r` matches `zHatR (r+1)` (`\eqref{DNWR13}`). -/
theorem neg_deriv_uHatRight_right {z : ℂ} (hz : z ≠ 0) {r : ℕ} (hr : r + 1 < mR)
    (hγ : p.γ ⟨mL + 1 + r, by omega⟩ z ≠ 0) (wPrev : Fin (mL + mR) → ℂ) :
    -deriv (p.uHatRight z wPrev (p.zHatR z wPrev) ⟨r, Nat.lt_of_succ_lt hr⟩)
        (p.rightX ⟨mL + 1 + r, by omega⟩) =
      p.zHatR z wPrev ⟨r + 1, hr⟩ := by
  have ⟨h1, _⟩ := p.hasDerivAt_uHatRight z wPrev (p.zHatR z wPrev) ⟨r, Nat.lt_of_succ_lt hr⟩
  rw [(h1 (p.rightX ⟨mL + 1 + r, by omega⟩)).deriv, p.zHatR_succ z wPrev hr]
  have hidx : (⟨mL + 1 + r, by omega⟩ : Fin (mL + 1 + mR)) = ⟨mL + r + 1, by omega⟩ := by
    ext; dsimp; omega
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cosh_zero, mul_one,
    rightX_sub_leftX, p.arg_eq_hz, hidx, σ, γ, mul_comm z, hr, ↓reduceDIte] at hγ ⊢
  field_simp [hz, hγ, p.sqrt_κ_ne_zero _, p.κ_ne_zero _]
  ring_nf
  rw [p.sqrt_κ_sq]
  ring

/-- Flux continuity `\eqref{DNWR2}` across every right interface `r : Fin mR`. -/
theorem right_flux_matching {z : ℂ} (hz : z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (wPrev : Fin (mL + mR) → ℂ) (r : Fin mR) :
    (p.κ ⟨mL + 1 + r.1, by omega⟩ : ℂ) *
        deriv (p.uHatRight z wPrev (p.zHatR z wPrev) r)
          (p.leftX ⟨mL + 1 + r.1, by omega⟩) =
      (p.κ ⟨mL + r.1, by omega⟩ : ℂ) *
        (if r.1 = 0 then
          deriv (p.uHatMid z wPrev) (p.rightX (subMid mL mR))
        else
          deriv (p.uHatRight z wPrev (p.zHatR z wPrev) ⟨r.1 - 1, by omega⟩)
            (p.rightX ⟨mL + r.1, by omega⟩)) := by
  rw [p.flux_uHatRight_left hz (hγ _) wPrev (p.zHatR z wPrev)]
  rcases r with ⟨_ | r, hr_lt⟩
  · simp only [↓reduceIte]
    have hmid := p.neg_deriv_uHatMid_right z wPrev
    have hidx : (⟨mL + 0, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := rfl
    rw [hidx, ← hmid]
    ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hprev := p.neg_deriv_uHatRight_right hz hr_lt (hγ _) wPrev
    have hidx : (⟨mL + 1 + r, by omega⟩ : Fin (mL + 1 + mR)) = ⟨mL + (r + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [hidx] at hprev
    rw [← hprev]
    ring

end SubdomainBVP

/-! ### Rescaled vectors, Appendix A block matrices, and transfer matrix -/

section BlockSystem

/-- Index-reversal equivalence `i ↦ Fin.rev i` on `Fin n`. -/
def revEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private lemma submatrix_revEquiv_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ)
    (v : Fin b → ℂ) (i : Fin a) :
    ((M.submatrix (revEquiv a) (revEquiv b)).mulVec v) i =
      (M.mulVec (fun k ↦ v (Fin.rev k))) (Fin.rev i) := by
  simp only [Matrix.mulVec, Matrix.submatrix_apply, dotProduct]
  change ∑ j : Fin b, M (Fin.rev i) (Fin.rev j) * v j = _
  rw [← (revEquiv b).sum_comp (fun k ↦ M (Fin.rev i) k * v (Fin.rev k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change M (Fin.rev i) (Fin.rev j) * v j = M (Fin.rev i) (Fin.rev j) * v (Fin.rev (Fin.rev j))
  rw [Fin.rev_rev]

variable {mL mR : ℕ} (p : SplitParams mL mR)

private lemma sqrt_div_ofReal (a b : Fin (mL + 1 + mR)) :
    (Real.sqrt (p.κ a / p.κ b) : ℂ) =
      (Real.sqrt (p.κ a) : ℂ) / (Real.sqrt (p.κ b) : ℂ) := by
  rw [Real.sqrt_div (p.hκ_pos a).le, Complex.ofReal_div]

/-- Product `∏ k ∈ Ico a b, γ_k(z)` of hyperbolic cosine factors. -/
noncomputable def prodGamma (z : ℂ) (a b : ℕ) : ℂ :=
  ∏ k ∈ Finset.Ico a b, if hk : k < mL + 1 + mR then p.γ ⟨k, hk⟩ z else 1

private lemma prodGamma_self (z : ℂ) (a : ℕ) : p.prodGamma z a a = 1 := by
  simp [prodGamma]

private lemma prodGamma_succ_bot (z : ℂ) {a b : ℕ} (hab : a < b) (ha : a < mL + 1 + mR) :
    p.prodGamma z a b = p.γ ⟨a, ha⟩ z * p.prodGamma z (a + 1) b := by
  unfold prodGamma
  rw [Finset.prod_eq_prod_Ico_succ_bot hab]
  simp only [ha, ↓reduceDIte]

private lemma prodGamma_succ_top (z : ℂ) {a b : ℕ} (hab : a ≤ b) (hb : b < mL + 1 + mR) :
    p.prodGamma z a (b + 1) = p.prodGamma z a b * p.γ ⟨b, hb⟩ z := by
  unfold prodGamma
  rw [Finset.prod_Ico_succ_top hab]
  simp only [hb, ↓reduceDIte]

private lemma prodGamma_ne_zero {z : ℂ} (hγ : ∀ j, p.γ j z ≠ 0) (a b : ℕ) :
    p.prodGamma z a b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  split_ifs
  · exact hγ _
  · exact one_ne_zero

private lemma prodGamma_reflect (z : ℂ) {a b : ℕ} (hb : b ≤ mL + mR + 1) :
    p.reflect.prodGamma z a b = p.prodGamma z (mL + mR + 1 - b) (mL + mR + 1 - a) := by
  unfold prodGamma
  have hfun : ∀ k ∈ Finset.Ico a b,
      (if hk : k < mR + 1 + mL then p.reflect.γ ⟨k, hk⟩ z else 1) =
        (if hk : mL + mR - k < mL + 1 + mR then p.γ ⟨mL + mR - k, hk⟩ z else 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : k < mR + 1 + mL := by omega
    have h2 : mL + mR - k < mL + 1 + mR := by omega
    simp [h1, h2]
  rw [Finset.prod_congr rfl hfun]
  exact Finset.prod_Ico_reflect (fun k ↦ if hk : k < mL + 1 + mR then p.γ ⟨k, hk⟩ z else 1)
    a (by omega)

/-- Rescaled left interface vector `wBarL_μ = γ_μ * w_μ` (`Appendix.tex:36`). -/
noncomputable def wBarL (z : ℂ) (w : Fin (mL + mR) → ℂ) (μ : Fin mL) : ℂ :=
  p.γ ⟨μ.1, by omega⟩ z * w (ifaceL mL mR μ)

/-- Rescaled right interface vector `wBarR_r = γ_{mL+r+1} * w_{mL+r}` (`Appendix.tex:37`). -/
noncomputable def wBarR (z : ℂ) (w : Fin (mL + mR) → ℂ) (r : Fin mR) : ℂ :=
  p.γ ⟨mL + 1 + r.1, by omega⟩ z * w (ifaceR mL mR r)

/-- Rescaled left flux vector `zBarL_μ = (σ_μ √κ_μ / z) * zFlux_μ` (`Appendix.tex:36`). -/
noncomputable def zBarL (z : ℂ) (zFlux : Fin mL → ℂ) (μ : Fin mL) : ℂ :=
  (p.σ ⟨μ.1, by omega⟩ z * (Real.sqrt (p.κ ⟨μ.1, by omega⟩) : ℂ) / z) * zFlux μ

/-- Rescaled right flux vector `zBarR_r = (σ_{mL+r+1} √κ_{mL+r+1} / z) * zFlux_r`
(`Appendix.tex:37`). -/
noncomputable def zBarR (z : ℂ) (zFlux : Fin mR → ℂ) (r : Fin mR) : ℂ :=
  (p.σ ⟨mL + 1 + r.1, by omega⟩ z *
    (Real.sqrt (p.κ ⟨mL + 1 + r.1, by omega⟩) : ℂ) / z) * zFlux r

private lemma wBarR_eq_reflect (z : ℂ) (w : Fin (mL + mR) → ℂ) (r : Fin mR) :
    p.wBarR z w r = p.reflect.wBarL z (fun i ↦ w ⟨mL + mR - 1 - i.1, by omega⟩) (Fin.rev r) := by
  simp only [wBarR, wBarL, reflect_γ, ifaceR, ifaceL]
  have h1 : (⟨mL + mR - (Fin.rev r).1, by omega⟩ : Fin (mL + 1 + mR)) =
      ⟨mL + 1 + r.1, by omega⟩ := by
    ext; dsimp; omega
  have h2 : (⟨mL + mR - 1 - (Fin.rev r).1, by omega⟩ : Fin (mL + mR)) =
      ⟨mL + r.1, by omega⟩ := by
    ext; dsimp; omega
  rw [h1, h2]

private lemma zBarR_eq_reflect (z : ℂ) (zFlux : Fin mR → ℂ) (r : Fin mR) :
    p.zBarR z zFlux r = p.reflect.zBarL z (fun k ↦ zFlux (Fin.rev k)) (Fin.rev r) := by
  simp only [zBarR, zBarL, reflect_σ, Fin.rev_rev]
  have hidx : (⟨mL + mR - (Fin.rev r).1, by omega⟩ : Fin (mL + 1 + mR)) =
      ⟨mL + 1 + r.1, by omega⟩ := by
    ext; dsimp; omega
  have hκ : p.reflect.κ ⟨(Fin.rev r).1, by omega⟩ = p.κ ⟨mL + 1 + r.1, by omega⟩ := by
    change p.κ _ = _; rw [hidx]
  rw [hidx, hκ]

/-- Left lower-bidiagonal block `T_L` (`Appendix.tex:64-70`). -/
noncomputable def T_L (z : ℂ) (θ : Fin (mL + mR) → ℂ) : Matrix (Fin mL) (Fin mL) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 1 - θ (ifaceL mL mR i)
    else if i.1 = j.1 + 1 then θ (ifaceL mL mR i) / p.γ ⟨j.1, by omega⟩ z
    else 0

/-- Right upper-bidiagonal block `T_R` (`Appendix.tex:71-78`). -/
noncomputable def T_R (z : ℂ) (θ : Fin (mL + mR) → ℂ) : Matrix (Fin mR) (Fin mR) ℂ :=
  (p.reflect.T_L z (fun i ↦ θ ⟨mL + mR - 1 - i.1, by omega⟩)).submatrix
    (revEquiv mR) (revEquiv mR)

/-- Left upper-bidiagonal block `U_L` (`Appendix.tex:81-87`). -/
noncomputable def U_L (z : ℂ) : Matrix (Fin mL) (Fin mL) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then (Real.sqrt (p.κ ⟨i.1 + 1, by omega⟩ / p.κ ⟨i.1, by omega⟩) : ℂ)
    else if hji : j.1 = i.1 + 1 then
      -((p.κ ⟨i.1 + 2, by have := p.hmR; omega⟩ : ℂ) / (p.κ ⟨i.1 + 1, by omega⟩ : ℂ)) *
        (p.σ ⟨i.1, by omega⟩ z / (p.σ ⟨i.1 + 1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z))
    else 0

/-- Right lower-bidiagonal block `U_R` (`Appendix.tex:88-94`). -/
noncomputable def U_R (z : ℂ) : Matrix (Fin mR) (Fin mR) ℂ :=
  (p.reflect.U_L z).submatrix (revEquiv mR) (revEquiv mR)

/-- Left diagonal block `D_L` (`Appendix.tex:98`). -/
noncomputable def D_L (z : ℂ) : Matrix (Fin mL) (Fin mL) ℂ :=
  Matrix.diagonal fun i ↦
    if i.1 + 1 < mL then
      -(p.σ ⟨i.1, by omega⟩ z * p.σ ⟨i.1 + 1, by omega⟩ z) /
        (p.γ ⟨i.1, by omega⟩ z * p.γ ⟨i.1 + 1, by omega⟩ z)
    else
      -(p.σ ⟨i.1, by omega⟩ z * p.γ (subMid mL mR) z) /
        (p.γ ⟨i.1, by omega⟩ z * p.σ (subMid mL mR) z)

/-- Right diagonal block `D_R` (`Appendix.tex:99`). -/
noncomputable def D_R (z : ℂ) : Matrix (Fin mR) (Fin mR) ℂ :=
  (p.reflect.D_L z).submatrix (revEquiv mR) (revEquiv mR)

/-- Left diagonal scaling block `P_L` (`Appendix.tex:100`). -/
noncomputable def P_L (θ : Fin (mL + mR) → ℂ) : Matrix (Fin mL) (Fin mL) ℂ :=
  Matrix.diagonal fun i ↦
    θ (ifaceL mL mR i) * ((p.κ ⟨i.1 + 1, by omega⟩ : ℂ) / (p.κ ⟨i.1, by omega⟩ : ℂ))

/-- Right diagonal scaling block `P_R` (`Appendix.tex:101`). -/
noncomputable def P_R (θ : Fin (mL + mR) → ℂ) : Matrix (Fin mR) (Fin mR) ℂ :=
  (p.reflect.P_L (fun i ↦ θ ⟨mL + mR - 1 - i.1, by omega⟩)).submatrix
    (revEquiv mR) (revEquiv mR)

/-- Left-right coupling matrix `E_L` (`Appendix.tex:105`). -/
noncomputable def E_L (z : ℂ) : Matrix (Fin mL) (Fin mR) ℂ :=
  Matrix.of fun i r ↦
    if i.1 = mL - 1 ∧ r.1 = 0 then
      p.σ ⟨mL - 1, by have := p.hmL; omega⟩ z /
        (p.σ (subMid mL mR) z * p.γ ⟨mL + 1, by have := p.hmR; omega⟩ z)
    else 0

/-- Right-left coupling matrix `E_R` (`Appendix.tex:105`). -/
noncomputable def E_R (z : ℂ) : Matrix (Fin mR) (Fin mL) ℂ :=
  (p.reflect.E_L z).submatrix (revEquiv mR) (revEquiv mL)

/-- Explicit entries of `T_R` matching `Appendix.tex:71-78`. -/
theorem T_R_apply (z : ℂ) (θ : Fin (mL + mR) → ℂ) (r c : Fin mR) :
    p.T_R z θ r c =
      if r.1 = c.1 then 1 - θ (ifaceR mL mR r)
      else if c.1 = r.1 + 1 then θ (ifaceR mL mR r) / p.γ ⟨mL + 1 + c.1, by omega⟩ z
      else 0 := by
  rw [T_R, T_L]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, revEquiv, Equiv.coe_fn_mk,
    Fin.val_rev, reflect_γ, ifaceL, ifaceR]
  have hθidx : (⟨mL + mR - 1 - (mR - (r.1 + 1)), by omega⟩ : Fin (mL + mR)) =
      ⟨mL + r.1, by omega⟩ := by
    ext; dsimp; omega
  by_cases hrc : r = c
  · subst hrc
    rw [ite_eq_left rfl, ite_eq_left rfl, hθidx]
  · have hrc' : r.1 ≠ c.1 := Fin.val_ne_of_ne hrc
    have hrev : mR - (r.1 + 1) ≠ mR - (c.1 + 1) := by omega
    rw [ite_eq_right hrev, ite_eq_right hrc']
    by_cases hstep : c.1 = r.1 + 1
    · have hstep' : mR - (r.1 + 1) = mR - (c.1 + 1) + 1 := by omega
      have hγidx : (⟨mL + mR - (mR - (c.1 + 1)), by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨mL + 1 + c.1, by omega⟩ := by
        ext; dsimp; omega
      rw [ite_eq_left hstep', ite_eq_left hstep, hθidx, hγidx]
    · have hstep' : mR - (r.1 + 1) ≠ mR - (c.1 + 1) + 1 := by omega
      rw [ite_eq_right hstep', ite_eq_right hstep]

/-- Explicit entries of `U_R` matching `Appendix.tex:88-94`. -/
theorem U_R_apply (z : ℂ) (r c : Fin mR) :
    p.U_R z r c =
      if r.1 = c.1 then (Real.sqrt (p.κ ⟨mL + r.1, by omega⟩ / p.κ ⟨mL + 1 + r.1, by omega⟩) : ℂ)
      else if r.1 = c.1 + 1 then
        -((p.κ ⟨mL + c.1, by omega⟩ : ℂ) / (p.κ ⟨mL + 1 + c.1, by omega⟩ : ℂ)) *
          (p.σ ⟨mL + 1 + r.1, by omega⟩ z /
            (p.σ ⟨mL + 1 + c.1, by omega⟩ z * p.γ ⟨mL + 1 + c.1, by omega⟩ z))
      else 0 := by
  rw [U_R, U_L]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, revEquiv, Equiv.coe_fn_mk,
    Fin.val_rev, reflect_σ, reflect_γ]
  by_cases hrc : r.1 = c.1
  · have hrev : mR - (r.1 + 1) = mR - (c.1 + 1) := by omega
    rw [ite_eq_left hrev, ite_eq_left hrc]
    have h1 : p.reflect.κ ⟨mR - (r.1 + 1) + 1, by omega⟩ = p.κ ⟨mL + r.1, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; dsimp; omega
    have h2 : p.reflect.κ ⟨mR - (r.1 + 1), by omega⟩ = p.κ ⟨mL + 1 + r.1, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; dsimp; omega
    rw [h1, h2]
  · have hrev : mR - (r.1 + 1) ≠ mR - (c.1 + 1) := by omega
    rw [ite_eq_right hrev, ite_eq_right hrc]
    by_cases hstep : r.1 = c.1 + 1
    · have hstep' : mR - (c.1 + 1) = mR - (r.1 + 1) + 1 := by omega
      rw [dite_eq_left hstep', ite_eq_left hstep]
      have ha : p.reflect.κ ⟨mR - (r.1 + 1) + 2, by have := p.hmL; omega⟩ =
          p.κ ⟨mL + c.1, by omega⟩ := by
        change p.κ _ = _; congr 1; ext; dsimp; omega
      have hb : p.reflect.κ ⟨mR - (r.1 + 1) + 1, by omega⟩ = p.κ ⟨mL + 1 + c.1, by omega⟩ := by
        change p.κ _ = _; congr 1; ext; dsimp; omega
      have hb' : (⟨mL + mR - (mR - (r.1 + 1) + 1), by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨mL + 1 + c.1, by omega⟩ := by
        ext; dsimp; omega
      have hc : (⟨mL + mR - (mR - (r.1 + 1)), by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨mL + 1 + r.1, by omega⟩ := by
        ext; dsimp; omega
      rw [ha, hb, hb', hc]
    · have hstep' : mR - (c.1 + 1) ≠ mR - (r.1 + 1) + 1 := by omega
      rw [dite_eq_right hstep', ite_eq_right hstep]

/-- Explicit entries of `D_R` matching `Appendix.tex:99`. -/
theorem D_R_apply (z : ℂ) (r c : Fin mR) :
    p.D_R z r c =
      if r = c then
        if r.1 = 0 then
          -(p.γ (subMid mL mR) z * p.σ ⟨mL + 1, by have := p.hmR; omega⟩ z) /
            (p.σ (subMid mL mR) z * p.γ ⟨mL + 1, by have := p.hmR; omega⟩ z)
        else
          -(p.σ ⟨mL + r.1, by omega⟩ z * p.σ ⟨mL + 1 + r.1, by omega⟩ z) /
            (p.γ ⟨mL + r.1, by omega⟩ z * p.γ ⟨mL + 1 + r.1, by omega⟩ z)
      else 0 := by
  have := p.hmR
  rw [D_R, D_L]
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, revEquiv, Equiv.coe_fn_mk]
  by_cases hrc : r = c
  · subst hrc
    simp only [Fin.val_rev, reflect_σ, reflect_γ, ↓reduceIte]
    by_cases hr0 : r.1 = 0
    · have hlt : ¬(mR - (r.1 + 1) + 1 < mR) := by omega
      rw [ite_eq_left hr0, ite_eq_right hlt]
      rw [show (⟨mL + mR - (mR - (r.1 + 1)), by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨mL + 1, by omega⟩ by ext; dsimp; omega,
        show (⟨mL + mR - (subMid mR mL).1, by omega⟩ : Fin (mL + 1 + mR)) =
          subMid mL mR by ext; dsimp [subMid]; omega]
      ring
    · have hlt : mR - (r.1 + 1) + 1 < mR := by omega
      rw [ite_eq_right hr0, ite_eq_left hlt]
      rw [show (⟨mL + mR - (mR - (r.1 + 1)), by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨mL + 1 + r.1, by omega⟩ by ext; dsimp; omega,
        show (⟨mL + mR - (mR - (r.1 + 1) + 1), by omega⟩ : Fin (mL + 1 + mR)) =
          ⟨mL + r.1, by omega⟩ by ext; dsimp; omega]
      ring
  · have hrev : Fin.rev r ≠ Fin.rev c := fun h ↦ hrc (Fin.rev_injective h)
    simp [hrc, hrev]

/-- Explicit entries of `P_R` matching `Appendix.tex:101`. -/
theorem P_R_apply (θ : Fin (mL + mR) → ℂ) (r c : Fin mR) :
    p.P_R θ r c =
      if r = c then
        θ (ifaceR mL mR r) * ((p.κ ⟨mL + r.1, by omega⟩ : ℂ) / (p.κ ⟨mL + 1 + r.1, by omega⟩ : ℂ))
      else 0 := by
  rw [P_R, P_L]
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, revEquiv, Equiv.coe_fn_mk]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, ifaceR, ifaceL]
    have hθ : (⟨mL + mR - 1 - (Fin.rev r).1, by omega⟩ : Fin (mL + mR)) =
        ⟨mL + r.1, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have h1 : p.reflect.κ ⟨(Fin.rev r).1 + 1, by omega⟩ = p.κ ⟨mL + r.1, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; simp [Fin.val_rev]; omega
    have h2 : p.reflect.κ ⟨(Fin.rev r).1, by omega⟩ = p.κ ⟨mL + 1 + r.1, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; simp [Fin.val_rev]; omega
    rw [hθ, h1, h2]
  · have hrev : Fin.rev r ≠ Fin.rev c := fun h ↦ hrc (Fin.rev_injective h)
    simp [hrc, hrev]

/-- Explicit entries of `E_R` matching `Appendix.tex:105`. -/
theorem E_R_apply (z : ℂ) (r : Fin mR) (i : Fin mL) :
    p.E_R z r i =
      if r.1 = 0 ∧ i.1 = mL - 1 then
        p.σ ⟨mL + 1, by have := p.hmR; omega⟩ z /
          (p.γ ⟨mL - 1, by have := p.hmL; omega⟩ z * p.σ (subMid mL mR) z)
      else 0 := by
  have := p.hmL; have := p.hmR
  rw [E_R, E_L]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, revEquiv, Equiv.coe_fn_mk,
    Fin.val_rev, reflect_σ, reflect_γ]
  have hcond : (r.1 = 0 ∧ i.1 = mL - 1) ↔
      (mR - (r.1 + 1) = mR - 1 ∧ mL - (i.1 + 1) = 0) := by omega
  by_cases h : r.1 = 0 ∧ i.1 = mL - 1
  · have h' := hcond.mp h
    rw [ite_eq_left h', ite_eq_left h]
    rw [show (⟨mL + mR - (mR - 1), by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL + 1, by omega⟩ by ext; dsimp; omega,
      show (⟨mL + mR - (subMid mR mL).1, by omega⟩ : Fin (mL + 1 + mR)) =
        subMid mL mR by ext; dsimp [subMid]; omega,
      show (⟨mL + mR - (mR + 1), by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL - 1, by omega⟩ by ext; dsimp; omega]
    ring
  · have h' : ¬(mR - (r.1 + 1) = mR - 1 ∧ mL - (i.1 + 1) = 0) := fun x ↦ h (hcond.mpr x)
    rw [ite_eq_right h', ite_eq_right h]

/-- Next interface vector `\hat{w}_i^{(k)}` (`\eqref{DNWR3}`-`\eqref{DNWR4}`). -/
noncomputable def wHatNext (z : ℂ) (θ : Fin (mL + mR) → ℂ)
    (wPrev : Fin (mL + mR) → ℂ) (i : Fin (mL + mR)) : ℂ :=
  if hi : i.1 < mL then
    θ i * p.uHatLeft z wPrev (p.zHatL z wPrev) ⟨i.1, hi⟩ (p.rightX ⟨i.1, by omega⟩) +
      (1 - θ i) * wPrev i
  else
    θ i * p.uHatRight z wPrev (p.zHatR z wPrev) ⟨i.1 - mL, by omega⟩
        (p.leftX ⟨i.1 + 1, by omega⟩) +
      (1 - θ i) * wPrev i

private lemma reflect_zHatR_rev (z : ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    ∀ d : ℕ, ∀ hd : d < mL,
      p.reflect.zHatR z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩)
          (Fin.rev ⟨mL - 1 - d, by omega⟩) =
        p.zHatL z wPrev ⟨mL - 1 - d, by omega⟩
  | 0, hd => by
    have hmL_pos := p.hmL
    have hmR_pos := p.hmR
    have hrev : Fin.rev (⟨mL - 1 - 0, by omega⟩ : Fin mL) = ⟨0, hmL_pos⟩ := by
      ext; simp [Fin.val_rev]; omega
    have hsub : (⟨mL - 1 - 0, by omega⟩ : Fin mL) = ⟨mL - 1, Nat.sub_lt hmL_pos Nat.one_pos⟩ := by
      ext; dsimp
    rw [hrev, hsub, p.reflect.zHatR_zero, p.zHatL_last]
    have hm1 : (⟨mL + mR - (subMid mR mL).1, by omega⟩ : Fin (mL + 1 + mR)) = subMid mL mR := by
      ext; dsimp [subMid]; omega
    have hκ : p.reflect.κ (subMid mR mL) = p.κ (subMid mL mR) := by change p.κ _ = _; rw [hm1]
    have hiL : (⟨mL + mR - 1 - (⟨mR - 1, by omega⟩ : Fin (mR + mL)).1, by omega⟩ :
        Fin (mL + mR)) = ⟨mL, by omega⟩ := by
      ext; dsimp; omega
    have hiR : (⟨mL + mR - 1 - (⟨mR, by omega⟩ : Fin (mR + mL)).1, by omega⟩ :
        Fin (mL + mR)) = ⟨mL - 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hκ, reflect_γ, reflect_σ, hm1, hiL, hiR]
    ring
  | d + 1, hd => by
    have hd' : d < mL := by omega
    have hrev : Fin.rev (⟨mL - 1 - (d + 1), by omega⟩ : Fin mL) = ⟨d + 1, hd⟩ := by
      ext; simp [Fin.val_rev]; omega
    have hprev : Fin.rev (⟨mL - 1 - d, by omega⟩ : Fin mL) = ⟨d, hd'⟩ := by
      ext; simp [Fin.val_rev]; omega
    have ih := reflect_zHatR_rev z wPrev d hd'
    rw [hprev] at ih
    have hlt : (⟨mL - 1 - (d + 1), by omega⟩ : Fin mL).1 + 1 < mL := by dsimp; omega
    have hsucc : (⟨(⟨mL - 1 - (d + 1), by omega⟩ : Fin mL).1 + 1, hlt⟩ : Fin mL) =
        ⟨mL - 1 - d, by omega⟩ := by
      ext; dsimp; omega
    rw [hrev, p.reflect.zHatR_succ z _ hd, p.zHatL_step z wPrev hlt, hsucc, ih]
    have hκ1 : p.reflect.κ ⟨mR + d + 1, by omega⟩ = p.κ ⟨mL - 1 - d, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; dsimp; omega
    have hκ2 : p.reflect.κ ⟨mR + d, by omega⟩ = p.κ ⟨mL - 1 - d + 1, by omega⟩ := by
      change p.κ _ = _; congr 1; ext; dsimp; omega
    rw [hκ1, hκ2, reflect_γ, reflect_σ,
      show (⟨(⟨mL - 1 - (d + 1), by omega⟩ : Fin mL).1 + 1, by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL - 1 - d, by omega⟩ by ext; dsimp; omega,
      show (⟨(⟨mL - 1 - (d + 1), by omega⟩ : Fin mL).1 + 2, by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL - 1 - d + 1, by omega⟩ by ext; dsimp; omega,
      show (⟨mL + mR - (mR + d + 1), by omega⟩ : Fin (mL + 1 + mR)) =
        ⟨mL - 1 - d, by omega⟩ by ext; dsimp; omega,
      show (⟨mL + mR - 1 - (⟨mR + d + 1, by omega⟩ : Fin (mR + mL)).1, by omega⟩ : Fin (mL + mR)) =
        ifaceL mL mR ⟨mL - 1 - (d + 1), by omega⟩ by ext; dsimp [ifaceL]; omega]
    ring

private lemma uHatLeft_eq_uHatRight_reflect (z : ℂ) (wPrev : Fin (mL + mR) → ℂ)
    (zFlux : Fin mL → ℂ) (μ : Fin mL) (x : ℝ) :
    p.uHatLeft z wPrev zFlux μ x =
      p.reflect.uHatRight z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩)
        (fun r ↦ zFlux (Fin.rev r)) (Fin.rev μ) (-x) := by
  simp only [uHatLeft, uHatRight]
  have hj : p.reflect.κ ⟨mR + 1 + (Fin.rev μ).1, by omega⟩ = p.κ ⟨μ.1, by omega⟩ := by
    change p.κ _ = _; congr 1; ext; simp [Fin.val_rev]; omega
  have hjP : p.reflect.κ ⟨mR + (Fin.rev μ).1, by omega⟩ = p.κ ⟨μ.1 + 1, by omega⟩ := by
    change p.κ _ = _; congr 1; ext; simp [Fin.val_rev]; omega
  have hγ : p.reflect.γ ⟨mR + 1 + (Fin.rev μ).1, by omega⟩ z = p.γ ⟨μ.1, by omega⟩ z := by
    rw [reflect_γ]; congr 1; ext; simp [Fin.val_rev]; omega
  have hxL : (-x - p.reflect.leftX ⟨mR + 1 + (Fin.rev μ).1, by omega⟩) =
      p.rightX ⟨μ.1, by omega⟩ - x := by
    simp only [leftX, rightX, reflect]
    rw [show (⟨mL + mR + 1 - (⟨mR + 1 + (Fin.rev μ).1, by omega⟩ : Fin (mR + 1 + mL)).1,
        by omega⟩ : Fin (mL + mR + 2)) = ⟨μ.1 + 1, by omega⟩ by ext; simp [Fin.val_rev]; omega]
    ring
  have hxR : (p.reflect.rightX ⟨mR + 1 + (Fin.rev μ).1, by omega⟩ - -x) =
      x - p.leftX ⟨μ.1, by omega⟩ := by
    simp only [leftX, rightX, reflect]
    rw [show (⟨mL + mR + 1 - ((⟨mR + 1 + (Fin.rev μ).1, by omega⟩ : Fin (mR + 1 + mL)).1 + 1),
        by omega⟩ : Fin (mL + mR + 2)) = ⟨μ.1, by omega⟩ by ext; simp [Fin.val_rev]; omega]
    ring
  have hw : (if h0 : μ.1 = 0 then 0 else wPrev ⟨μ.1 - 1, by omega⟩) =
      if hr : (Fin.rev μ).1 + 1 < mL then
        wPrev ⟨mL + mR - 1 - (mR + (Fin.rev μ).1 + 1), by omega⟩
      else 0 := by
    by_cases h0 : μ.1 = 0
    · have hnot : ¬((Fin.rev μ).1 + 1 < mL) := by
        have := p.hmL; simp [Fin.val_rev, h0]; omega
      rw [dite_eq_left h0, dite_eq_right hnot]
    · have hlt : (Fin.rev μ).1 + 1 < mL := by simp [Fin.val_rev]; omega
      rw [dite_eq_right h0, dite_eq_left hlt]
      congr 1; ext; simp [Fin.val_rev]; omega
  rw [hj, hjP, hγ, hxL, hxR, hw, show zFlux (Fin.rev (Fin.rev μ)) = zFlux μ by simp]
  ring

private lemma wHatNext_eq_reflect (z : ℂ) (θ : Fin (mL + mR) → ℂ)
    (wPrev : Fin (mL + mR) → ℂ) (i : Fin (mL + mR)) :
    p.wHatNext z θ wPrev i =
      p.reflect.wHatNext z (fun k ↦ θ ⟨mL + mR - 1 - k.1, by omega⟩)
        (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) ⟨mL + mR - 1 - i.1, by omega⟩ := by
  have hθ : (⟨mL + mR - 1 - (mL + mR - 1 - i.1), by omega⟩ : Fin (mL + mR)) = i := by
    ext; dsimp; omega
  by_cases hi : i.1 < mL
  · have hi' : ¬(mL + mR - 1 - i.1 < mR) := by omega
    simp only [wHatNext, hi, hi', ↓reduceDIte]
    have hu := p.uHatLeft_eq_uHatRight_reflect z wPrev (p.zHatL z wPrev) ⟨i.1, hi⟩
      (p.rightX ⟨i.1, by omega⟩)
    have hr : (⟨mL + mR - 1 - i.1 - mR, by omega⟩ : Fin mL) = Fin.rev ⟨i.1, hi⟩ := by
      ext; simp [Fin.val_rev]; omega
    have hx : p.reflect.leftX ⟨mL + mR - 1 - i.1 + 1, by omega⟩ =
        -p.rightX ⟨i.1, by omega⟩ := by
      simp only [leftX, rightX, reflect]
      rw [show (⟨mL + mR + 1 - (⟨mL + mR - 1 - i.1 + 1, by omega⟩ : Fin (mR + 1 + mL)).1,
          by omega⟩ : Fin (mL + mR + 2)) = ⟨i.1 + 1, by omega⟩ by ext; dsimp; omega]
    have hz : (fun r : Fin mL ↦ p.zHatL z wPrev (Fin.rev r)) =
        p.reflect.zHatR z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) := by
      ext r
      have hd : mL - 1 - (Fin.rev r).1 < mL := by simp [Fin.val_rev]; omega
      have hres := p.reflect_zHatR_rev z wPrev (mL - 1 - (Fin.rev r).1) hd
      rw [show (⟨mL - 1 - (mL - 1 - (Fin.rev r).1), by omega⟩ : Fin mL) = Fin.rev r by
        ext; simp [Fin.val_rev]; omega, Fin.rev_rev] at hres
      exact hres.symm
    rw [hθ, hr, hx, hu, hz]
  · have hi' : mL + mR - 1 - i.1 < mR := by omega
    simp only [wHatNext, hi, hi', ↓reduceDIte]
    have hu := p.uHatRight_eq_uHatLeft_reflect z wPrev (p.zHatR z wPrev) ⟨i.1 - mL, by omega⟩
      (p.leftX ⟨i.1 + 1, by omega⟩)
    have hr : (⟨mL + mR - 1 - i.1, hi'⟩ : Fin mR) = Fin.rev ⟨i.1 - mL, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have hx : p.reflect.rightX ⟨mL + mR - 1 - i.1, by omega⟩ =
        -p.leftX ⟨i.1 + 1, by omega⟩ := by
      simp only [leftX, rightX, reflect]
      rw [show (⟨mL + mR + 1 - ((⟨mL + mR - 1 - i.1, by omega⟩ : Fin (mR + 1 + mL)).1 + 1),
          by omega⟩ : Fin (mL + mR + 2)) = ⟨i.1 + 1, by omega⟩ by ext; dsimp; omega]
    have hz : (fun k : Fin mR ↦ p.zHatR z wPrev (Fin.rev k)) =
        p.reflect.zHatL z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) := by
      ext k; rw [p.zHatR_eq_zHatL_reflect, Fin.rev_rev]
    rw [hθ, hr, hx, hu, hz]

private lemma flux_bar_eq (a b : Fin (mL + 1 + mR)) (z zF : ℂ) (hz : z ≠ 0) :
    ((p.κ b : ℂ) * zF / (z * (Real.sqrt (p.κ a) : ℂ))) * p.σ a z =
      ((p.κ b : ℂ) / (p.κ a : ℂ)) * ((p.σ a z * (Real.sqrt (p.κ a) : ℂ) / z) * zF) := by
  have h1 := p.sqrt_κ_ne_zero a
  have h2 := p.κ_ne_zero a
  have hsq := p.sqrt_κ_sq a
  field_simp [hz, h1, h2]
  rw [hsq]
  ring

/-- Block equation `\eqref{DNWR20}` for the left rescaled interface vector `wBarL`. -/
theorem dnwr20_left {z : ℂ} (hz : z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (θ : Fin (mL + mR) → ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    p.wBarL z (p.wHatNext z θ wPrev) =
      (p.T_L z θ).mulVec (p.wBarL z wPrev) +
        (p.P_L θ).mulVec (p.zBarL z (p.zHatL z wPrev)) := by
  ext μ
  have hγμ := hγ ⟨μ.1, by omega⟩
  simp only [Pi.add_apply, wBarL, wHatNext, ifaceL, μ.isLt, ↓reduceDIte]
  have hu : p.uHatLeft z wPrev (p.zHatL z wPrev) μ (p.rightX ⟨μ.1, by omega⟩) =
      (p.γ ⟨μ.1, by omega⟩ z)⁻¹ *
        (((p.κ ⟨μ.1 + 1, by omega⟩ : ℂ) * p.zHatL z wPrev μ /
            (z * (Real.sqrt (p.κ ⟨μ.1, by omega⟩) : ℂ))) * p.σ ⟨μ.1, by omega⟩ z +
          if h0 : μ.1 = 0 then 0 else wPrev ⟨μ.1 - 1, by omega⟩) := by
    simp only [uHatLeft, rightX_sub_leftX, p.arg_eq_hz, sub_self, Complex.ofReal_zero, zero_mul,
      Complex.cosh_zero, mul_one, σ]
  have hT : ((p.T_L z θ).mulVec (p.wBarL z wPrev)) μ =
      (1 - θ ⟨μ.1, by omega⟩) * (p.γ ⟨μ.1, by omega⟩ z * wPrev ⟨μ.1, by omega⟩) +
        (if μ.1 = 0 then 0 else θ ⟨μ.1, by omega⟩ * wPrev ⟨μ.1 - 1, by omega⟩) := by
    rw [Matrix.mulVec, dotProduct, T_L]
    simp only [Matrix.of_apply, wBarL, ifaceL]
    by_cases h0 : μ.1 = 0
    · rw [ite_eq_left h0, add_zero]
      rw [Finset.sum_eq_single μ]
      · rw [ite_eq_left rfl]
      · intro k _ hk
        have hne : μ.1 ≠ k.1 := Fin.val_ne_of_ne hk.symm
        have hns : μ.1 ≠ k.1 + 1 := by omega
        rw [ite_eq_right hne, ite_eq_right hns, zero_mul]
      · simp
    · rw [ite_eq_right h0]
      set μPrev : Fin mL := ⟨μ.1 - 1, by omega⟩
      have hne : μPrev ≠ μ := fun h ↦ by have := congrArg Fin.val h; dsimp [μPrev] at this; omega
      have hzero : ∀ k : Fin mL, k ∉ ({μ, μPrev} : Finset (Fin mL)) →
          (if μ.1 = k.1 then 1 - θ ⟨μ.1, by omega⟩
            else if μ.1 = k.1 + 1 then θ ⟨μ.1, by omega⟩ / p.γ ⟨k.1, by omega⟩ z else 0) *
            (p.γ ⟨k.1, by omega⟩ z * wPrev ⟨k.1, by omega⟩) = 0 := by
        intro k hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : μ.1 ≠ k.1 := fun heq ↦ hk.1 (Fin.ext heq.symm)
        have h2 : μ.1 ≠ k.1 + 1 := fun heq ↦ hk.2 (Fin.ext (show k.1 = μ.1 - 1 by omega))
        rw [ite_eq_right h1, ite_eq_right h2, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ {μ, μPrev}) (fun k _ hk ↦ hzero k hk),
        Finset.sum_pair hne.symm]
      have hneq1 : μ.1 ≠ μPrev.1 := by dsimp [μPrev]; omega
      have heq2 : μ.1 = μPrev.1 + 1 := by dsimp [μPrev]; omega
      rw [ite_eq_left rfl, ite_eq_right hneq1, ite_eq_left heq2]
      dsimp only [μPrev]
      have hγp := hγ ⟨μ.1 - 1, by omega⟩
      field_simp [hγp]
  have hP : ((p.P_L θ).mulVec (p.zBarL z (p.zHatL z wPrev))) μ =
      θ ⟨μ.1, by omega⟩ * ((p.κ ⟨μ.1 + 1, by omega⟩ : ℂ) / (p.κ ⟨μ.1, by omega⟩ : ℂ)) *
        ((p.σ ⟨μ.1, by omega⟩ z * (Real.sqrt (p.κ ⟨μ.1, by omega⟩) : ℂ) / z) *
          p.zHatL z wPrev μ) := by
    rw [P_L, Matrix.mulVec_diagonal]
    simp only [zBarL, ifaceL]
  rw [hu, hT, hP, p.flux_bar_eq ⟨μ.1, by omega⟩ ⟨μ.1 + 1, by omega⟩ z (p.zHatL z wPrev μ) hz]
  by_cases h0 : μ.1 = 0
  · rw [dite_eq_left h0, ite_eq_left h0, add_zero]
    field_simp [hγμ]; ring
  · rw [dite_eq_right h0, ite_eq_right h0]
    field_simp [hγμ]; ring

/-- Block equation `\eqref{DNWR20}` for the right rescaled interface vector `wBarR`. -/
theorem dnwr20_right {z : ℂ} (hz : z ≠ 0) (hγ : ∀ j, p.γ j z ≠ 0)
    (θ : Fin (mL + mR) → ℂ) (wPrev : Fin (mL + mR) → ℂ) :
    p.wBarR z (p.wHatNext z θ wPrev) =
      (p.T_R z θ).mulVec (p.wBarR z wPrev) +
        (p.P_R θ).mulVec (p.zBarR z (p.zHatR z wPrev)) := by
  ext r
  have hleft := congrFun (p.reflect.dnwr20_left hz
    (fun j ↦ by simp only [reflect_γ]; exact hγ _)
    (fun k ↦ θ ⟨mL + mR - 1 - k.1, by omega⟩)
    (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩)) (Fin.rev r)
  simp only [Pi.add_apply] at hleft ⊢
  rw [p.wBarR_eq_reflect, T_R, P_R, submatrix_revEquiv_mulVec, submatrix_revEquiv_mulVec]
  have hw_eq : (fun k : Fin mR ↦ p.wBarR z wPrev (Fin.rev k)) =
      p.reflect.wBarL z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) := by
    ext k; rw [p.wBarR_eq_reflect, Fin.rev_rev]
  have hz_eq : (fun k : Fin mR ↦ p.zBarR z (p.zHatR z wPrev) (Fin.rev k)) =
      p.reflect.zBarL z (p.reflect.zHatL z (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩)) := by
    ext k; rw [p.zBarR_eq_reflect, Fin.rev_rev]
    congr 1; ext j; rw [p.zHatR_eq_zHatL_reflect, Fin.rev_rev]
  have hwn_eq : (fun k : Fin (mR + mL) ↦ p.wHatNext z θ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) =
      p.reflect.wHatNext z (fun k ↦ θ ⟨mL + mR - 1 - k.1, by omega⟩)
        (fun k ↦ wPrev ⟨mL + mR - 1 - k.1, by omega⟩) := by
    ext k
    rw [p.wHatNext_eq_reflect]
    congr 1; ext; dsimp; omega
  rw [hw_eq, hz_eq, ← hleft]
  simp only [wBarL, reflect_γ, ifaceL]
  congr 1
  exact congrFun hwn_eq (ifaceL mR mL (Fin.rev r))

end BlockSystem

end SplitParams

end Papers.arxiv_2301_12909
