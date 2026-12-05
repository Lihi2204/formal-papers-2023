module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldad Bettelheim, "Whitham Approach to
   Certain Large Fluctuation Problems in Statistical Mechanics", arXiv:2307.09030 (v1),
   https://arxiv.org/abs/2307.09030. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2307_09030.InverseScatteringLax

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Riemann–Hilbert Lax Equation, Delta-Potential MFT Solution, and Half-Plane Analyticity

This module formalizes Eq. `(4.9)` (`\label{Gpmxderiv}`) and Subsection 4.1 (*The Riemann–Hilbert
Problem in Macroscopic Fluctuation Theory*, Eqs. `(4.10)`–`(4.17)`) of Eldad Bettelheim, *Whitham
Approach to Certain Large Fluctuation Problems in Statistical Mechanics* (`arXiv:2307.09030v1`),
building on `Papers.arxiv-2307.09030.InverseScatteringLax` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & conventions

* `WhithamArxiv2.tex` (`arXiv:2307.09030v1`, lines 230–302,
  cross-referencing Eq. `(1.3)` at line 96 and line 177):
  * Convention shift: Eq. `(1.3)` (`line 96`) writes `p(x, 1) = Λ δ(x)`, whereas §4.1 (`line 239`,
    Eq. `4.10`) rescales by `-8` so `p(x, 1) = -8 Λ δ(x)` and `U_{12} = -p/8 = Λ δ(x)`.
  * Eq. `(4.9)` (`\label{Gpmxderiv}`, lines `232–234`): `hasEntryDerivAt_rhFactorGPlus`/`Minus`,
    `rhFactorGPlus_xderiv`/`Minus`, `rhFactorGPlus_xderiv_laxU`/`Minus`,
    `printed_eq4_9_xderiv_counterexample`.
  * Eqs. `(4.10)`–`(4.17)` (`lines 239–301`): `MFTIntervalIntegrals`, `mftPMinus`/`Plus`,
    `mftAPlus`/`Minus`, `mftScatteringT1`/`T`, `mftJumpG1`/`G`, `mftGPlus1`/`Minus1`, Lax ODEs,
    two-sided delta jump (`mftPMinus_delta_jump`), `mftScatteringT_eq_evolveScatteringMatrix`,
    Jost matching, small-coupling non-vanishing, box witness, UHP/LHP holomorphy, and
    `1 + O(1/z)` decay.

## Formalization Notes

* Eq. `(4.9)` (`WhithamArxiv2.tex:232–234`, `\label{Gpmxderiv}`): printed `-p` and `q/8` disagree
  with `laxU` entries `-p/8` and `q` (`printed_eq4_9_xderiv_counterexample`).
* Line 177 (`WhithamArxiv2.tex:177`): `\det T(k) = a_+ a_- + b \tilde{b} = 1` sign typo for
  `a_+ a_- - b \tilde{b} = 1` (`printed_detT_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2307_09030

open MeasureTheory
open scoped Topology

/-! ### Non-Tautological Spatial Lax Equation for `G_+` and `G_-` (Eq. `4.9`) -/

section RhFactorXDeriv

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp
private lemma hasDerivAt_cexp_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (f y)) (f' * Complex.exp (f x)) x := by
  simpa [Function.comp_def, mul_comm] using
    (Complex.hasStrictFDerivAt_exp_real (f x)).hasFDerivAt.comp_hasDerivAt x hf
/-- Entrywise spatial Lax ODE for `rhFactorGPlus` (Eq. `4.9`): `∂_x G_+ = U G_+`. -/
theorem hasEntryDerivAt_rhFactorGPlus {P_plus P_minus : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {a_plus : ℂ} {x : ℝ}
    (hP_plus : Matrix.HasEntryDerivAt P_plus (U * P_plus x) x)
    (hP_minus : Matrix.HasEntryDerivAt P_minus (U * P_minus x) x) :
    Matrix.HasEntryDerivAt (fun y ↦ rhFactorGPlus (P_plus y) (P_minus y) a_plus)
      (U * rhFactorGPlus (P_plus x) (P_minus x) a_plus) x := by
  simp_rw [rhFactorGPlus_def]
  rw [← Matrix.eta_matrixTwo (U * _), Matrix.hasEntryDerivAt_matrixTwo_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first
    | simpa [Matrix.mul_apply, Fin.sum_univ_two] using hP_plus.apply _ 1
    | simpa [Matrix.mul_apply, Fin.sum_univ_two, add_div, mul_div_assoc] using
        (hP_minus.apply _ 0).div_const a_plus
/-- Entrywise spatial Lax ODE for `rhFactorGMinus` (Eq. `4.9`): `∂_x G_- = U G_-`. -/
theorem hasEntryDerivAt_rhFactorGMinus {P_plus P_minus : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {a_minus : ℂ} {x : ℝ}
    (hP_plus : Matrix.HasEntryDerivAt P_plus (U * P_plus x) x)
    (hP_minus : Matrix.HasEntryDerivAt P_minus (U * P_minus x) x) :
    Matrix.HasEntryDerivAt (fun y ↦ rhFactorGMinus (P_plus y) (P_minus y) a_minus)
      (U * rhFactorGMinus (P_plus x) (P_minus x) a_minus) x := by
  simp_rw [rhFactorGMinus_def]
  rw [← Matrix.eta_matrixTwo (U * _), Matrix.hasEntryDerivAt_matrixTwo_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first
    | simpa [Matrix.mul_apply, Fin.sum_univ_two] using hP_plus.apply _ 0
    | simpa [Matrix.mul_apply, Fin.sum_univ_two, add_div, mul_div_assoc] using
        (hP_minus.apply _ 1).div_const a_minus
/-- Non-tautological Eq. `(4.9)` for `G_+`: `(∂_x G_+) G_+⁻¹ = U`. -/
theorem rhFactorGPlus_xderiv {P_plus P_minus : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {a_plus a_minus b b_tilde : ℂ} {x : ℝ}
    (hdet : (P_plus x).det ≠ 0) (ha_plus : a_plus ≠ 0)
    (hjost : P_minus x = P_plus x * Matrix.matrixTwo a_plus b_tilde b a_minus)
    (hP_plus : Matrix.HasEntryDerivAt P_plus (U * P_plus x) x)
    (hP_minus : Matrix.HasEntryDerivAt P_minus (U * P_minus x) x) :
    Matrix.entrywiseDeriv (fun y ↦ rhFactorGPlus (P_plus y) (P_minus y) a_plus) x *
        inv2x2 (rhFactorGPlus (P_plus x) (P_minus x) a_plus) = U := by
  rw [(hasEntryDerivAt_rhFactorGPlus hP_plus hP_minus).entrywiseDeriv_eq, Matrix.mul_assoc,
    mul_inv2x2 (by rwa [det_rhFactorGPlus ha_plus hjost]), Matrix.mul_one]
/-- Non-tautological Eq. `(4.9)` for `G_-`: `(∂_x G_-) G_-⁻¹ = U`. -/
theorem rhFactorGMinus_xderiv {P_plus P_minus : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {a_plus a_minus b b_tilde : ℂ} {x : ℝ}
    (hdet : (P_plus x).det ≠ 0) (ha_minus : a_minus ≠ 0)
    (hjost : P_minus x = P_plus x * Matrix.matrixTwo a_plus b_tilde b a_minus)
    (hP_plus : Matrix.HasEntryDerivAt P_plus (U * P_plus x) x)
    (hP_minus : Matrix.HasEntryDerivAt P_minus (U * P_minus x) x) :
    Matrix.entrywiseDeriv (fun y ↦ rhFactorGMinus (P_plus y) (P_minus y) a_minus) x *
        inv2x2 (rhFactorGMinus (P_plus x) (P_minus x) a_minus) = U := by
  rw [(hasEntryDerivAt_rhFactorGMinus hP_plus hP_minus).entrywiseDeriv_eq, Matrix.mul_assoc,
    mul_inv2x2 (by rwa [det_rhFactorGMinus ha_minus hjost]), Matrix.mul_one]
/-- Lax-matrix specialization of `rhFactorGPlus_xderiv` to `U = laxU (q x) (p x) k`. -/
theorem rhFactorGPlus_xderiv_laxU {P_plus P_minus : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {q p : ℝ → ℂ} {k a_plus a_minus b b_tilde : ℂ} {x : ℝ}
    (hdet : (P_plus x).det ≠ 0) (ha_plus : a_plus ≠ 0)
    (hjost : P_minus x = P_plus x * Matrix.matrixTwo a_plus b_tilde b a_minus)
    (hP_plus : Matrix.HasEntryDerivAt P_plus (laxU (q x) (p x) k * P_plus x) x)
    (hP_minus : Matrix.HasEntryDerivAt P_minus (laxU (q x) (p x) k * P_minus x) x) :
    Matrix.entrywiseDeriv (fun y ↦ rhFactorGPlus (P_plus y) (P_minus y) a_plus) x *
        inv2x2 (rhFactorGPlus (P_plus x) (P_minus x) a_plus) = laxU (q x) (p x) k :=
  rhFactorGPlus_xderiv hdet ha_plus hjost hP_plus hP_minus
/-- Lax-matrix specialization of `rhFactorGMinus_xderiv` to `U = laxU (q x) (p x) k`. -/
theorem rhFactorGMinus_xderiv_laxU {P_plus P_minus : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {q p : ℝ → ℂ} {k a_plus a_minus b b_tilde : ℂ} {x : ℝ}
    (hdet : (P_plus x).det ≠ 0) (ha_minus : a_minus ≠ 0)
    (hjost : P_minus x = P_plus x * Matrix.matrixTwo a_plus b_tilde b a_minus)
    (hP_plus : Matrix.HasEntryDerivAt P_plus (laxU (q x) (p x) k * P_plus x) x)
    (hP_minus : Matrix.HasEntryDerivAt P_minus (laxU (q x) (p x) k * P_minus x) x) :
    Matrix.entrywiseDeriv (fun y ↦ rhFactorGMinus (P_plus y) (P_minus y) a_minus) x *
        inv2x2 (rhFactorGMinus (P_plus x) (P_minus x) a_minus) = laxU (q x) (p x) k :=
  rhFactorGMinus_xderiv hdet ha_minus hjost hP_plus hP_minus
/-- Counterexample: Eq. `(4.9)`'s printed `-p` and `q/8` disagree with `laxU` at `8, 8, 0`. -/
theorem printed_eq4_9_xderiv_counterexample :
    laxU 8 8 0 ≠ Matrix.matrixTwo 0 (-8) (8 / 8) 0 := by
  intro h; rw [laxU_def, Matrix.matrixTwo_inj] at h; norm_num at h

end RhFactorXDeriv

/-! ### Explicit Macroscopic Fluctuation Theory Delta-Potential Definitions (Section 4.1) -/

section MFTDeltaDefinitions

/-- Additive interval Fourier-integral data `I(a, b) = ∫_a^b exp(-i k y) q(y) dy` with
improper half-line integrals `negInfZero = I(-∞, 0)` and `zeroPosInf = I(0, ∞)` (Eq. `4.11`). -/
structure MFTIntervalIntegrals where
  /-- Finite-interval integral `I(a, b)`. -/
  seg : ℝ → ℝ → ℂ
  /-- Improper integral `I(-∞, 0)`. -/
  negInfZero : ℂ
  /-- Improper integral `I(0, ∞)`. -/
  zeroPosInf : ℂ
  /-- Additivity `I(a, b) + I(b, c) = I(a, c)`. -/
  add_seg : ∀ a b c : ℝ, seg a b + seg b c = seg a c
  /-- Zero-length interval `I(a, a) = 0`. -/
  seg_self : ∀ a : ℝ, seg a a = 0
/-- Half-line integral `I(-∞, x) = I(-∞, 0) + I(0, x)`. -/
def MFTIntervalIntegrals.negInfTo (I : MFTIntervalIntegrals) (x : ℝ) : ℂ :=
  I.negInfZero + I.seg 0 x
theorem MFTIntervalIntegrals.negInfTo_def (I : MFTIntervalIntegrals) (x : ℝ) :
    I.negInfTo x = I.negInfZero + I.seg 0 x := (rfl)
/-- Half-line integral `I(x, ∞) = I(0, ∞) - I(0, x)`. -/
def MFTIntervalIntegrals.toPosInf (I : MFTIntervalIntegrals) (x : ℝ) : ℂ :=
  I.zeroPosInf - I.seg 0 x
theorem MFTIntervalIntegrals.toPosInf_def (I : MFTIntervalIntegrals) (x : ℝ) :
    I.toPosInf x = I.zeroPosInf - I.seg 0 x := (rfl)
/-- Full-line integral `I(-∞, ∞) = I(-∞, 0) + I(0, ∞)`. -/
def MFTIntervalIntegrals.fullLine (I : MFTIntervalIntegrals) : ℂ := I.negInfZero + I.zeroPosInf
theorem MFTIntervalIntegrals.fullLine_def (I : MFTIntervalIntegrals) :
    I.fullLine = I.negInfZero + I.zeroPosInf := (rfl)
theorem MFTIntervalIntegrals.seg_antisymm (I : MFTIntervalIntegrals) (a b : ℝ) :
    I.seg b a = -I.seg a b := by
  have h := I.add_seg a b a; rw [I.seg_self] at h; linear_combination h
theorem MFTIntervalIntegrals.negInfTo_add_toPosInf (I : MFTIntervalIntegrals) (x : ℝ) :
    I.negInfTo x + I.toPosInf x = I.fullLine := by
  simp only [MFTIntervalIntegrals.negInfTo_def, MFTIntervalIntegrals.toPosInf_def,
    MFTIntervalIntegrals.fullLine_def]; ring
/-- Forward-scattering coefficient `a_+(k) = 1 + Λ I(-∞, 0)` from Eq. `(4.12)`. -/
def mftAPlus (Λ : ℂ) (I : MFTIntervalIntegrals) : ℂ := 1 + Λ * I.negInfZero
theorem mftAPlus_def (Λ : ℂ) (I : MFTIntervalIntegrals) :
    mftAPlus Λ I = 1 + Λ * I.negInfZero := (rfl)
/-- Backward-scattering coefficient `a_-(k) = 1 + Λ I(0, ∞)` from Eq. `(4.12)`. -/
def mftAMinus (Λ : ℂ) (I : MFTIntervalIntegrals) : ℂ := 1 + Λ * I.zeroPosInf
theorem mftAMinus_def (Λ : ℂ) (I : MFTIntervalIntegrals) :
    mftAMinus Λ I = 1 + Λ * I.zeroPosInf := (rfl)
/-- Explicit piecewise Jost matrix `P^-(x; k)` for `p(x, 1) = -8 Λ δ(x)` from Eq. `(4.11)`. -/
noncomputable def mftPMinus (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if x < 0 then Matrix.matrixTwo (Complex.exp (-Complex.I * k * (x : ℂ) / 2)) 0
    (Complex.exp (Complex.I * k * (x : ℂ) / 2) * I.negInfTo x)
    (Complex.exp (Complex.I * k * (x : ℂ) / 2))
  else Matrix.matrixTwo (Complex.exp (-Complex.I * k * (x : ℂ) / 2) * (1 + Λ * I.negInfZero))
    (Λ * Complex.exp (-Complex.I * k * (x : ℂ) / 2))
    (Complex.exp (Complex.I * k * (x : ℂ) / 2) * (I.negInfTo x + Λ * I.negInfZero * I.seg 0 x))
    (Complex.exp (Complex.I * k * (x : ℂ) / 2) * (1 + Λ * I.seg 0 x))
theorem mftPMinus_of_neg {Λ k : ℂ} {I : MFTIntervalIntegrals} {x : ℝ} (hx : x < 0) :
    mftPMinus Λ k I x = Matrix.matrixTwo (Complex.exp (-Complex.I * k * (x : ℂ) / 2)) 0
      (Complex.exp (Complex.I * k * (x : ℂ) / 2) * I.negInfTo x)
      (Complex.exp (Complex.I * k * (x : ℂ) / 2)) := ite_eq_left_iff.mpr fun h ↦ absurd hx h
theorem mftPMinus_of_nonneg {Λ k : ℂ} {I : MFTIntervalIntegrals} {x : ℝ} (hx : 0 ≤ x) :
    mftPMinus Λ k I x = Matrix.matrixTwo
      (Complex.exp (-Complex.I * k * (x : ℂ) / 2) * (1 + Λ * I.negInfZero))
      (Λ * Complex.exp (-Complex.I * k * (x : ℂ) / 2))
      (Complex.exp (Complex.I * k * (x : ℂ) / 2) * (I.negInfTo x + Λ * I.negInfZero * I.seg 0 x))
      (Complex.exp (Complex.I * k * (x : ℂ) / 2) * (1 + Λ * I.seg 0 x)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
/-- Explicit piecewise Jost matrix `P^+(x; k)` for `p(x, 1) = -8 Λ δ(x)` (`P^- = P^+ T`). -/
noncomputable def mftPPlus (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if x < 0 then Matrix.matrixTwo
    (Complex.exp (-Complex.I * k * (x : ℂ) / 2) * (1 + Λ * I.zeroPosInf))
    (-Λ * Complex.exp (-Complex.I * k * (x : ℂ) / 2))
    (Complex.exp (Complex.I * k * (x : ℂ) / 2) * (Λ * I.zeroPosInf * I.seg 0 x - I.toPosInf x))
    (Complex.exp (Complex.I * k * (x : ℂ) / 2) * (1 - Λ * I.seg 0 x))
  else Matrix.matrixTwo (Complex.exp (-Complex.I * k * (x : ℂ) / 2)) 0
    (-Complex.exp (Complex.I * k * (x : ℂ) / 2) * I.toPosInf x)
    (Complex.exp (Complex.I * k * (x : ℂ) / 2))
theorem mftPPlus_of_neg {Λ k : ℂ} {I : MFTIntervalIntegrals} {x : ℝ} (hx : x < 0) :
    mftPPlus Λ k I x = Matrix.matrixTwo
      (Complex.exp (-Complex.I * k * (x : ℂ) / 2) * (1 + Λ * I.zeroPosInf))
      (-Λ * Complex.exp (-Complex.I * k * (x : ℂ) / 2))
      (Complex.exp (Complex.I * k * (x : ℂ) / 2) * (Λ * I.zeroPosInf * I.seg 0 x - I.toPosInf x))
      (Complex.exp (Complex.I * k * (x : ℂ) / 2) * (1 - Λ * I.seg 0 x)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h
theorem mftPPlus_of_nonneg {Λ k : ℂ} {I : MFTIntervalIntegrals} {x : ℝ} (hx : 0 ≤ x) :
    mftPPlus Λ k I x = Matrix.matrixTwo (Complex.exp (-Complex.I * k * (x : ℂ) / 2)) 0
      (-Complex.exp (Complex.I * k * (x : ℂ) / 2) * I.toPosInf x)
      (Complex.exp (Complex.I * k * (x : ℂ) / 2)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
/-- Exact `t = 1` MFT scattering matrix `T(k, 1)` from Eq. `(4.12)`. -/
def mftScatteringT1 (Λ : ℂ) (I : MFTIntervalIntegrals) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (mftAPlus Λ I) Λ
    (I.fullLine + Λ * I.negInfZero * I.zeroPosInf) (mftAMinus Λ I)
theorem mftScatteringT1_def (Λ : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT1 Λ I = Matrix.matrixTwo (mftAPlus Λ I) Λ
      (I.fullLine + Λ * I.negInfZero * I.zeroPosInf) (mftAMinus Λ I) := (rfl)
@[simp, grind =] theorem mftScatteringT1_zero_zero (Λ : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT1 Λ I 0 0 = mftAPlus Λ I := by simp [mftScatteringT1_def]
@[simp, grind =] theorem mftScatteringT1_zero_one (Λ : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT1 Λ I 0 1 = Λ := by simp [mftScatteringT1_def]
@[simp, grind =] theorem mftScatteringT1_one_zero (Λ : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT1 Λ I 1 0 = I.fullLine + Λ * I.negInfZero * I.zeroPosInf := by
  simp [mftScatteringT1_def]
@[simp, grind =] theorem mftScatteringT1_one_one (Λ : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT1 Λ I 1 1 = mftAMinus Λ I := by simp [mftScatteringT1_def]
/-- Exact general-`t` MFT scattering matrix `T(k, t)` from Eq. `(4.14)`. -/
noncomputable def mftScatteringT (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo (mftAPlus Λ I) (Λ * Complex.exp (-Complex.I * k * x + k ^ 2 * (t - 1)))
    (Complex.exp (Complex.I * k * x - (t - 1) * k ^ 2) * (mftAPlus Λ I * mftAMinus Λ I - 1) / Λ)
    (mftAMinus Λ I)
theorem mftScatteringT_def (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT Λ k x t I = Matrix.matrixTwo (mftAPlus Λ I)
      (Λ * Complex.exp (-Complex.I * k * x + k ^ 2 * (t - 1)))
      (Complex.exp (Complex.I * k * x - (t - 1) * k ^ 2) * (mftAPlus Λ I * mftAMinus Λ I - 1) / Λ)
      (mftAMinus Λ I) := (rfl)
@[simp, grind =] theorem mftScatteringT_zero_zero (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT Λ k x t I 0 0 = mftAPlus Λ I := by simp [mftScatteringT_def]
@[simp, grind =] theorem mftScatteringT_zero_one (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT Λ k x t I 0 1 = Λ * Complex.exp (-Complex.I * k * x + k ^ 2 * (t - 1)) := by
  simp [mftScatteringT_def]
@[simp, grind =] theorem mftScatteringT_one_zero (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT Λ k x t I 1 0 = Complex.exp (Complex.I * k * x - (t - 1) * k ^ 2) *
      (mftAPlus Λ I * mftAMinus Λ I - 1) / Λ := by simp [mftScatteringT_def]
@[simp, grind =] theorem mftScatteringT_one_one (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftScatteringT Λ k x t I 1 1 = mftAMinus Λ I := by simp [mftScatteringT_def]
/-- Exact `t = 1` MFT Riemann–Hilbert jump matrix `G(x, 1; k)` from Eq. `(4.15)`. -/
noncomputable def mftJumpG1 (Λ k x : ℂ) (I : MFTIntervalIntegrals) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo 1 (Λ * Complex.exp (-Complex.I * k * x) / mftAMinus Λ I)
    (-(Complex.exp (Complex.I * k * x) * mftAMinus Λ I / Λ) *
      (1 - 1 / (mftAPlus Λ I * mftAMinus Λ I)))
    (1 / (mftAPlus Λ I * mftAMinus Λ I))
theorem mftJumpG1_def (Λ k x : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG1 Λ k x I = Matrix.matrixTwo 1 (Λ * Complex.exp (-Complex.I * k * x) / mftAMinus Λ I)
      (-(Complex.exp (Complex.I * k * x) * mftAMinus Λ I / Λ) *
        (1 - 1 / (mftAPlus Λ I * mftAMinus Λ I)))
      (1 / (mftAPlus Λ I * mftAMinus Λ I)) := (rfl)
@[simp, grind =] theorem mftJumpG1_zero_zero (Λ k x : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG1 Λ k x I 0 0 = 1 := by simp [mftJumpG1_def]
@[simp, grind =] theorem mftJumpG1_zero_one (Λ k x : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG1 Λ k x I 0 1 = Λ * Complex.exp (-Complex.I * k * x) / mftAMinus Λ I := by
  simp [mftJumpG1_def]
@[simp, grind =] theorem mftJumpG1_one_zero (Λ k x : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG1 Λ k x I 1 0 = -(Complex.exp (Complex.I * k * x) * mftAMinus Λ I / Λ) *
      (1 - 1 / (mftAPlus Λ I * mftAMinus Λ I)) := by simp [mftJumpG1_def]
@[simp, grind =] theorem mftJumpG1_one_one (Λ k x : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG1 Λ k x I 1 1 = 1 / (mftAPlus Λ I * mftAMinus Λ I) := by simp [mftJumpG1_def]
/-- General-`t` MFT Riemann–Hilbert jump matrix `G(x, t; k)` from Eq. `(4.15)`. -/
noncomputable def mftJumpG (Λ k x t : ℂ) (I : MFTIntervalIntegrals) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo 1
    (Λ * Complex.exp (-Complex.I * k * x + (t - 1) * k ^ 2 - Complex.log (mftAMinus Λ I)))
    (-(Complex.exp (Complex.I * k * x - (t - 1) * k ^ 2 + Complex.log (mftAMinus Λ I)) / Λ) *
      (1 - 1 / (mftAPlus Λ I * mftAMinus Λ I)))
    (1 / (mftAPlus Λ I * mftAMinus Λ I))
theorem mftJumpG_def (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG Λ k x t I = Matrix.matrixTwo 1
      (Λ * Complex.exp (-Complex.I * k * x + (t - 1) * k ^ 2 - Complex.log (mftAMinus Λ I)))
      (-(Complex.exp (Complex.I * k * x - (t - 1) * k ^ 2 + Complex.log (mftAMinus Λ I)) / Λ) *
        (1 - 1 / (mftAPlus Λ I * mftAMinus Λ I)))
      (1 / (mftAPlus Λ I * mftAMinus Λ I)) := (rfl)
@[simp, grind =] theorem mftJumpG_zero_zero (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG Λ k x t I 0 0 = 1 := by simp [mftJumpG_def]
@[simp, grind =] theorem mftJumpG_zero_one (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG Λ k x t I 0 1 =
      Λ * Complex.exp (-Complex.I * k * x + (t - 1) * k ^ 2 - Complex.log (mftAMinus Λ I)) := by
  simp [mftJumpG_def]
@[simp, grind =] theorem mftJumpG_one_zero (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG Λ k x t I 1 0 =
      -(Complex.exp (Complex.I * k * x - (t - 1) * k ^ 2 + Complex.log (mftAMinus Λ I)) / Λ) *
        (1 - 1 / (mftAPlus Λ I * mftAMinus Λ I)) := by simp [mftJumpG_def]
@[simp, grind =] theorem mftJumpG_one_one (Λ k x t : ℂ) (I : MFTIntervalIntegrals) :
    mftJumpG Λ k x t I 1 1 = 1 / (mftAPlus Λ I * mftAMinus Λ I) := by simp [mftJumpG_def]
/-- Explicit upper-half-plane factor `G_+(x; k)` at `t = 1` from Eq. `(4.16)`. -/
noncomputable def mftGPlus1 (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if x > 0 then Matrix.matrixTwo 1 0
    (Complex.exp (Complex.I * k * (x : ℂ)) / Λ * (1 + Λ * I.seg 0 x - (mftAPlus Λ I)⁻¹)) 1
  else Matrix.matrixTwo ((mftAPlus Λ I)⁻¹) (-Λ * Complex.exp (-Complex.I * k * (x : ℂ)))
    (Complex.exp (Complex.I * k * (x : ℂ)) * I.negInfTo x / mftAPlus Λ I) (1 - Λ * I.seg 0 x)
theorem mftGPlus1_def (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    mftGPlus1 Λ k I x = if x > 0 then Matrix.matrixTwo 1 0
      (Complex.exp (Complex.I * k * (x : ℂ)) / Λ * (1 + Λ * I.seg 0 x - (mftAPlus Λ I)⁻¹)) 1
    else Matrix.matrixTwo ((mftAPlus Λ I)⁻¹) (-Λ * Complex.exp (-Complex.I * k * (x : ℂ)))
      (Complex.exp (Complex.I * k * (x : ℂ)) * I.negInfTo x / mftAPlus Λ I)
      (1 - Λ * I.seg 0 x) := (rfl)
theorem mftGPlus1_of_pos {Λ k : ℂ} {I : MFTIntervalIntegrals} {x : ℝ} (hx : 0 < x) :
    mftGPlus1 Λ k I x = Matrix.matrixTwo 1 0
      (Complex.exp (Complex.I * k * (x : ℂ)) / Λ * (1 + Λ * I.seg 0 x - (mftAPlus Λ I)⁻¹)) 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h
theorem mftGPlus1_of_nonpos {Λ k : ℂ} {I : MFTIntervalIntegrals} {x : ℝ} (hx : x ≤ 0) :
    mftGPlus1 Λ k I x = Matrix.matrixTwo ((mftAPlus Λ I)⁻¹)
      (-Λ * Complex.exp (-Complex.I * k * (x : ℂ)))
      (Complex.exp (Complex.I * k * (x : ℂ)) * I.negInfTo x / mftAPlus Λ I)
      (1 - Λ * I.seg 0 x) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
/-- Explicit lower-half-plane factor `G_-(x; k)` at `t = 1` from Eq. `(4.17)`. -/
noncomputable def mftGMinus1 (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if x > 0 then Matrix.matrixTwo 1 (Λ * Complex.exp (-Complex.I * k * (x : ℂ)) / mftAMinus Λ I)
    (-Complex.exp (Complex.I * k * (x : ℂ)) * I.toPosInf x) ((1 + Λ * I.seg 0 x) / mftAMinus Λ I)
  else Matrix.matrixTwo (mftAMinus Λ I) 0
    (Complex.exp (Complex.I * k * (x : ℂ)) * (Λ * I.zeroPosInf * I.seg 0 x - I.toPosInf x))
    ((mftAMinus Λ I)⁻¹)
theorem mftGMinus1_def (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    mftGMinus1 Λ k I x = if x > 0 then Matrix.matrixTwo 1
      (Λ * Complex.exp (-Complex.I * k * (x : ℂ)) / mftAMinus Λ I)
      (-Complex.exp (Complex.I * k * (x : ℂ)) * I.toPosInf x)
      ((1 + Λ * I.seg 0 x) / mftAMinus Λ I)
    else Matrix.matrixTwo (mftAMinus Λ I) 0
      (Complex.exp (Complex.I * k * (x : ℂ)) * (Λ * I.zeroPosInf * I.seg 0 x - I.toPosInf x))
      ((mftAMinus Λ I)⁻¹) := (rfl)
theorem mftGMinus1_of_pos {Λ k : ℂ} {I : MFTIntervalIntegrals} {x : ℝ} (hx : 0 < x) :
    mftGMinus1 Λ k I x = Matrix.matrixTwo 1
      (Λ * Complex.exp (-Complex.I * k * (x : ℂ)) / mftAMinus Λ I)
      (-Complex.exp (Complex.I * k * (x : ℂ)) * I.toPosInf x)
      ((1 + Λ * I.seg 0 x) / mftAMinus Λ I) := ite_eq_left_iff.mpr fun h ↦ absurd hx h
theorem mftGMinus1_of_nonpos {Λ k : ℂ} {I : MFTIntervalIntegrals} {x : ℝ} (hx : x ≤ 0) :
    mftGMinus1 Λ k I x = Matrix.matrixTwo (mftAMinus Λ I) 0
      (Complex.exp (Complex.I * k * (x : ℂ)) * (Λ * I.zeroPosInf * I.seg 0 x - I.toPosInf x))
      ((mftAMinus Λ I)⁻¹) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
/-- Unimodularity of `T(k, 1)` (Eq. `4.12`): `det T(k, 1) = 1`. -/
@[simp] theorem det_mftScatteringT1 (Λ : ℂ) (I : MFTIntervalIntegrals) :
    (mftScatteringT1 Λ I).det = 1 := by
  rw [mftScatteringT1_def, Matrix.det_matrixTwo, mftAPlus_def, mftAMinus_def,
    MFTIntervalIntegrals.fullLine_def]; ring
/-- Unimodularity of `T(k, t)` (Eq. `4.14`): `det T(k, t) = 1` whenever `Λ ≠ 0`. -/
theorem det_mftScatteringT {Λ : ℂ} (hΛ : Λ ≠ 0) (k x t : ℂ) (I : MFTIntervalIntegrals) :
    (mftScatteringT Λ k x t I).det = 1 := by
  rw [mftScatteringT_def, Matrix.det_matrixTwo, show Complex.I * k * x - (t - 1) * k ^ 2 =
    -(-Complex.I * k * x + k ^ 2 * (t - 1)) by ring, Complex.exp_neg]
  field_simp [hΛ, Complex.exp_ne_zero]; ring
/-- Unimodularity of `mftPMinus` for every `x : ℝ`. -/
@[simp] theorem det_mftPMinus (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    (mftPMinus Λ k I x).det = 1 := by
  by_cases hx : x < 0 <;> [rw [mftPMinus_of_neg hx]; rw [mftPMinus_of_nonneg (not_lt.mp hx),
    MFTIntervalIntegrals.negInfTo_def]] <;>
  · rw [Matrix.det_matrixTwo, show -Complex.I * k * (x : ℂ) / 2 = -(Complex.I * k * (x : ℂ) / 2)
      by ring, Complex.exp_neg]; field_simp [Complex.exp_ne_zero]; ring
/-- Exact Jost relation `P^-(x; k) = P^+(x; k) T(k, 1)` for `x ∈ ℝ` (Eqs. `4.11`–`4.12`). -/
theorem mftPMinus_eq_mftPPlus_mul_T1 (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    mftPMinus Λ k I x = mftPPlus Λ k I x * mftScatteringT1 Λ I := by
  by_cases hx : x < 0 <;> [rw [mftPMinus_of_neg hx, mftPPlus_of_neg hx];
    rw [mftPMinus_of_nonneg (not_lt.mp hx), mftPPlus_of_nonneg (not_lt.mp hx)]] <;>
  · rw [mftScatteringT1_def, Matrix.matrixTwo_mul, Matrix.matrixTwo_inj, mftAPlus_def,
      mftAMinus_def, MFTIntervalIntegrals.negInfTo_def, MFTIntervalIntegrals.toPosInf_def,
      MFTIntervalIntegrals.fullLine_def]; exact ⟨by ring, by ring, by ring, by ring⟩
/-- Unimodularity of `mftPPlus` for every `x : ℝ`. -/
@[simp] theorem det_mftPPlus (Λ k : ℂ) (I : MFTIntervalIntegrals) (x : ℝ) :
    (mftPPlus Λ k I x).det = 1 := by
  have h := congrArg Matrix.det (mftPMinus_eq_mftPPlus_mul_T1 Λ k I x)
  rw [det_mftPMinus, Matrix.det_mul, det_mftScatteringT1, mul_one] at h; exact h.symm
/-- Exact MFT Riemann–Hilbert factorization `G_-(x; k) = G_+(x; k) G(x, 1; k)` for `x > 0`. -/
theorem mft_rh_factorization_pos {Λ : ℂ} (hΛ : Λ ≠ 0) (k : ℂ) (I : MFTIntervalIntegrals)
    (ha_plus : mftAPlus Λ I ≠ 0) (ha_minus : mftAMinus Λ I ≠ 0) {x : ℝ} (hx : 0 < x) :
    mftGMinus1 Λ k I x = mftGPlus1 Λ k I x * mftJumpG1 Λ k (x : ℂ) I := by
  rw [mftGMinus1_of_pos hx, mftGPlus1_of_pos hx, mftJumpG1_def, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_inj, show -Complex.I * k * (x : ℂ) = -(Complex.I * k * (x : ℂ)) by ring,
    Complex.exp_neg]
  refine ⟨by ring, by ring, ?_, ?_⟩ <;>
  · field_simp [hΛ, ha_plus, ha_minus, Complex.exp_ne_zero]
    simp only [mftAPlus_def, mftAMinus_def, MFTIntervalIntegrals.toPosInf_def]; ring
/-- Exact MFT Riemann–Hilbert factorization `G_-(x; k) = G_+(x; k) G(x, 1; k)` for `x < 0`. -/
theorem mft_rh_factorization_neg {Λ : ℂ} (hΛ : Λ ≠ 0) (k : ℂ) (I : MFTIntervalIntegrals)
    (ha_plus : mftAPlus Λ I ≠ 0) (ha_minus : mftAMinus Λ I ≠ 0) {x : ℝ} (hx : x < 0) :
    mftGMinus1 Λ k I x = mftGPlus1 Λ k I x * mftJumpG1 Λ k (x : ℂ) I := by
  rw [mftGMinus1_of_nonpos hx.le, mftGPlus1_of_nonpos hx.le, mftJumpG1_def, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_inj, show -Complex.I * k * (x : ℂ) = -(Complex.I * k * (x : ℂ)) by ring,
    Complex.exp_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hΛ, ha_plus, ha_minus, Complex.exp_ne_zero]
    simp only [mftAPlus_def, mftAMinus_def, MFTIntervalIntegrals.toPosInf_def,
      MFTIntervalIntegrals.negInfTo_def]; ring
/-- General-`t` MFT jump `mftJumpG` equals `rhJumpG` for `mftScatteringT` (Eqs. `4.8`–`4.15`). -/
theorem mftJumpG_eq_rhJumpG {Λ : ℂ} (hΛ : Λ ≠ 0) (k x t : ℂ) (I : MFTIntervalIntegrals)
    (ha_plus : mftAPlus Λ I ≠ 0) (ha_minus : mftAMinus Λ I ≠ 0) :
    mftJumpG Λ k x t I =
      rhJumpG (mftAPlus Λ I) (mftAMinus Λ I)
        (Complex.exp (Complex.I * k * x - (t - 1) * k ^ 2) *
          (mftAPlus Λ I * mftAMinus Λ I - 1) / Λ)
        (Λ * Complex.exp (-Complex.I * k * x + k ^ 2 * (t - 1))) := by
  rw [mftJumpG_def, rhJumpG_def, Matrix.matrixTwo_inj]
  simp only [Complex.exp_sub, Complex.exp_add, Complex.exp_log ha_minus]
  exact ⟨trivial, by rw [mul_comm (t - 1)]; ring, by field_simp [hΛ, ha_plus, ha_minus], trivial⟩
/-- `mftJumpG` specialized to `t = 1` equals `mftJumpG1` whenever `mftAMinus Λ I ≠ 0`. -/
theorem mftJumpG_one_eq_mftJumpG1 (Λ k x : ℂ) (I : MFTIntervalIntegrals)
    (ha_minus : mftAMinus Λ I ≠ 0) : mftJumpG Λ k x 1 I = mftJumpG1 Λ k x I := by
  rw [mftJumpG_def, mftJumpG1_def, Matrix.matrixTwo_inj]
  simp [Complex.exp_sub, Complex.exp_add, Complex.exp_log ha_minus, div_eq_mul_inv, mul_assoc]
/-- Instantiate `MFTIntervalIntegrals` from `q : ℝ → ℂ` with `exp(-i k y) * q y` integrable. -/
noncomputable def mftIntegralsOfIntegrable (q : ℝ → ℂ) (k : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y)) :
    MFTIntervalIntegrals where
  seg a b := ∫ y in a..b, Complex.exp (-Complex.I * k * (y : ℂ)) * q y
  negInfZero := ∫ y in Set.Iic (0 : ℝ), Complex.exp (-Complex.I * k * (y : ℂ)) * q y
  zeroPosInf := ∫ y in Set.Ici (0 : ℝ), Complex.exp (-Complex.I * k * (y : ℂ)) * q y
  add_seg a b c := intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable (a := a) (b := b)) (hq.intervalIntegrable (a := b) (b := c))
  seg_self _ := intervalIntegral.integral_same
/-- Non-zero domain instantiation of `MFTIntervalIntegrals` on the box `q(y) = 1_{[-1, 1]}`. -/
theorem exists_mftIntegralsOfBox_integrable (k : ℂ) :
    Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) *
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℂ)) y) :=
  (((Continuous.integrableOn_Icc (a := -1) (b := 1) (by fun_prop : Continuous fun y : ℝ ↦
    Complex.exp (-Complex.I * k * (y : ℂ))))).integrable_indicator measurableSet_Icc).congr
    (Filter.Eventually.of_forall fun y ↦ by by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hy])

end MFTDeltaDefinitions

/-! ### §4.1 Lax ODEs, Factor Bridges, Two-Sided Delta Jump, Evolution, and Jost Matching -/

section MFTDeltaAnalysis

private lemma hasEntryDerivAt_congr_of_eventuallyEq {f g : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {f' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hf : Matrix.HasEntryDerivAt f f' x) (hfg : g =ᶠ[nhds x] f) :
    Matrix.HasEntryDerivAt g f' x :=
  Matrix.hasEntryDerivAt_iff.mpr fun i j ↦
    (hf.apply i j).congr_of_eventuallyEq (hfg.mono fun _ hy ↦ congrFun (congrFun hy i) j)
private lemma hasDerivAt_half_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * (y : ℂ) / 2) (c / 2) x :=
  (((hasDerivAt_ofReal x).const_mul c).div_const 2).congr_deriv (by ring)
private lemma cexp_ikx_half_rules (k x : ℂ) :
    Complex.exp (-Complex.I * k * x / 2) = (Complex.exp (Complex.I * k * x / 2))⁻¹ ∧
      Complex.exp (-(Complex.I * k * x / 2)) = (Complex.exp (Complex.I * k * x / 2))⁻¹ ∧
      Complex.exp (Complex.I * k * x) =
        Complex.exp (Complex.I * k * x / 2) * Complex.exp (Complex.I * k * x / 2) ∧
      Complex.exp (-Complex.I * k * x) =
        (Complex.exp (Complex.I * k * x / 2) * Complex.exp (Complex.I * k * x / 2))⁻¹ :=
  ⟨by rw [← Complex.exp_neg]; congr 1; ring, Complex.exp_neg _,
    by rw [← Complex.exp_add, add_halves],
    by rw [← Complex.exp_add, add_halves, ← Complex.exp_neg]; congr 1; ring⟩
private lemma hasEntryDerivAt_laxU_zero {q : ℝ → ℂ} {k a₀ b₀ : ℂ} {x : ℝ} {cfun dfun : ℝ → ℂ}
    (hc : HasDerivAt cfun (a₀ * (Complex.exp (-Complex.I * k * (x : ℂ)) * q x)) x)
    (hd : HasDerivAt dfun (b₀ * (Complex.exp (-Complex.I * k * (x : ℂ)) * q x)) x) :
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ Matrix.matrixTwo
      (Complex.exp (-Complex.I * k * (y : ℂ) / 2) * a₀)
      (Complex.exp (-Complex.I * k * (y : ℂ) / 2) * b₀)
      (Complex.exp (Complex.I * k * (y : ℂ) / 2) * cfun y)
      (Complex.exp (Complex.I * k * (y : ℂ) / 2) * dfun y)
    Matrix.HasEntryDerivAt M (laxU (q x) 0 k * M x) x := by
  intro M
  have hp := hasDerivAt_cexp_real (hasDerivAt_half_mul (Complex.I * k) x)
  have hn := hasDerivAt_cexp_real (hasDerivAt_half_mul (-Complex.I * k) x)
  have hcancel : Complex.exp (Complex.I * k * (x : ℂ) / 2) * (Complex.exp (-Complex.I * k *
      (x : ℂ)) * q x) = q x * Complex.exp (-Complex.I * k * (x : ℂ) / 2) := by
    rw [← mul_assoc, ← Complex.exp_add, mul_comm (q x)]; congr 2; ring
  rw [laxU_def, Matrix.matrixTwo_mul, Matrix.hasEntryDerivAt_matrixTwo_iff]
  exact ⟨(hn.mul_const a₀).congr_deriv (by ring), (hn.mul_const b₀).congr_deriv (by ring),
    (hp.mul hc).congr_deriv (by linear_combination a₀ * hcancel),
    (hp.mul hd).congr_deriv (by linear_combination b₀ * hcancel)⟩
private lemma hasEntryDerivAt_of_nhds {f g : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ} (hf : Matrix.HasEntryDerivAt f (U * f x) x)
    (hfg : g =ᶠ[nhds x] f) : Matrix.HasEntryDerivAt g (U * g x) x := by
  simpa only [hfg.eq_of_nhds] using hasEntryDerivAt_congr_of_eventuallyEq hf hfg
/-- Away from `x = 0`, `mftPMinus` solves `∂_x P^- = U(q(x), 0; k) P^-` for continuous `q`. -/
theorem mftPMinus_solves_laxODE {q : ℝ → ℂ} (hq_cont : Continuous q) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    {x : ℝ} (hx : x ≠ 0) :
    Matrix.HasEntryDerivAt (mftPMinus Λ k (mftIntegralsOfIntegrable q k hq))
      (laxU (q x) 0 k * mftPMinus Λ k (mftIntegralsOfIntegrable q k hq) x) x := by
  set I := mftIntegralsOfIntegrable q k hq
  have hf_cont : Continuous fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y := by
    fun_prop
  have hf_deriv : HasDerivAt (fun y : ℝ ↦ I.seg 0 y)
      (Complex.exp (-Complex.I * k * (x : ℂ)) * q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable (a := 0) (b := x))
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  rcases lt_or_gt_of_ne hx with hx_lt | hx_gt
  · refine hasEntryDerivAt_of_nhds (hasEntryDerivAt_laxU_zero (a₀ := 1) (b₀ := 0) (q := q)
      (((hasDerivAt_const x I.negInfZero).add hf_deriv).congr_deriv (by simp))
      ((hasDerivAt_const x (1 : ℂ)).congr_deriv (by ring)))
      (Filter.eventually_of_mem (Iio_mem_nhds hx_lt) fun y hy ↦ by
        rw [mftPMinus_of_neg hy, MFTIntervalIntegrals.negInfTo_def]; simp)
  · refine hasEntryDerivAt_of_nhds (hasEntryDerivAt_laxU_zero (a₀ := 1 + Λ * I.negInfZero)
      (b₀ := Λ) (q := q) ((((hasDerivAt_const x I.negInfZero).add hf_deriv).add
        (hf_deriv.const_mul (Λ * I.negInfZero))).congr_deriv (by simp; ring))
      (((hasDerivAt_const x (1 : ℂ)).add (hf_deriv.const_mul Λ)).congr_deriv (by simp)))
      (Filter.eventually_of_mem (Ioi_mem_nhds hx_gt) fun y hy ↦ by
        rw [mftPMinus_of_nonneg hy.le, MFTIntervalIntegrals.negInfTo_def]
        simp [add_assoc, mul_comm Λ])
/-- Away from `x = 0`, `mftPPlus` solves `∂_x P^+ = U(q(x), 0; k) P^+` for continuous `q`. -/
theorem mftPPlus_solves_laxODE {q : ℝ → ℂ} (hq_cont : Continuous q) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    {x : ℝ} (hx : x ≠ 0) :
    Matrix.HasEntryDerivAt (mftPPlus Λ k (mftIntegralsOfIntegrable q k hq))
      (laxU (q x) 0 k * mftPPlus Λ k (mftIntegralsOfIntegrable q k hq) x) x := by
  set I := mftIntegralsOfIntegrable q k hq
  rw [show mftPPlus Λ k I = fun y ↦ mftPMinus Λ k I y * inv2x2 (mftScatteringT1 Λ I) from
    funext fun y ↦ by rw [mftPMinus_eq_mftPPlus_mul_T1, Matrix.mul_assoc,
      mul_inv2x2 (by simp), Matrix.mul_one]]
  simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc] using
    (mftPMinus_solves_laxODE hq_cont k Λ hq hx).mul
      (Matrix.HasEntryDerivAt.const (inv2x2 (mftScatteringT1 Λ I)) x)
/-- Away from `x = 0`, `mftGPlus1` coincides with `rhFactorGPlus * diagExpSigmaZ (i k x / 2)`. -/
theorem mftGPlus1_eq_rhFactorGPlus_mul_diagExp {Λ : ℂ} (hΛ : Λ ≠ 0) (k : ℂ)
    (I : MFTIntervalIntegrals) (ha_plus : mftAPlus Λ I ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    mftGPlus1 Λ k I x =
      rhFactorGPlus (mftPPlus Λ k I x) (mftPMinus Λ k I x) (mftAPlus Λ I) *
        diagExpSigmaZ (Complex.I * k * (x : ℂ) / 2) := by
  rcases cexp_ikx_half_rules k (x : ℂ) with ⟨h1, h2, h3, h4⟩
  have ha_p : 1 + Λ * I.negInfZero ≠ 0 := ha_plus
  rcases lt_or_gt_of_ne hx with h | h <;>
    [rw [mftGPlus1_of_nonpos h.le, mftPPlus_of_neg h, mftPMinus_of_neg h];
      rw [mftGPlus1_of_pos h, mftPPlus_of_nonneg h.le, mftPMinus_of_nonneg h.le]] <;>
  · rw [rhFactorGPlus_def, diagExpSigmaZ_def, Matrix.matrixTwo_mul, Matrix.matrixTwo_inj]
    simp only [Matrix.matrixTwo_zero_zero, Matrix.matrixTwo_zero_one, Matrix.matrixTwo_one_zero,
      Matrix.matrixTwo_one_one, h1, h2, h3, h4, mftAPlus_def, MFTIntervalIntegrals.negInfTo_def]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp [hΛ, ha_p, Complex.exp_ne_zero]; ring
/-- Away from `x = 0`, `mftGMinus1` equals `rhFactorGMinus * diagExpSigmaZ (i k x / 2)`. -/
theorem mftGMinus1_eq_rhFactorGMinus_mul_diagExp (Λ k : ℂ) (I : MFTIntervalIntegrals)
    {x : ℝ} (hx : x ≠ 0) :
    mftGMinus1 Λ k I x =
      rhFactorGMinus (mftPPlus Λ k I x) (mftPMinus Λ k I x) (mftAMinus Λ I) *
        diagExpSigmaZ (Complex.I * k * (x : ℂ) / 2) := by
  rcases cexp_ikx_half_rules k (x : ℂ) with ⟨h1, h2, h3, h4⟩
  rcases lt_or_gt_of_ne hx with h | h <;>
    [rw [mftGMinus1_of_nonpos h.le, mftPPlus_of_neg h, mftPMinus_of_neg h];
      rw [mftGMinus1_of_pos h, mftPPlus_of_nonneg h.le, mftPMinus_of_nonneg h.le]] <;>
  · rw [rhFactorGMinus_def, diagExpSigmaZ_def, Matrix.matrixTwo_mul, Matrix.matrixTwo_inj]
    simp only [Matrix.matrixTwo_zero_zero, Matrix.matrixTwo_zero_one, Matrix.matrixTwo_one_zero,
      Matrix.matrixTwo_one_one, h1, h2, h3, h4, mftAMinus_def, mul_zero, zero_mul, zero_div,
      add_zero, zero_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [div_eq_mul_inv, mul_inv] <;>
      field_simp [Complex.exp_ne_zero]
/-- Eq. `(4.9)` verified directly on the MFT `G_+` factor `rhFactorGPlus` away from `x = 0`. -/
theorem mft_rhFactorGPlus_xderiv_off_zero {q : ℝ → ℂ} (hq_cont : Continuous q) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    (ha_plus : mftAPlus Λ (mftIntegralsOfIntegrable q k hq) ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    let I := mftIntegralsOfIntegrable q k hq
    Matrix.entrywiseDeriv
        (fun y ↦ rhFactorGPlus (mftPPlus Λ k I y) (mftPMinus Λ k I y) (mftAPlus Λ I)) x *
        inv2x2 (rhFactorGPlus (mftPPlus Λ k I x) (mftPMinus Λ k I x) (mftAPlus Λ I)) =
      laxU (q x) 0 k :=
  rhFactorGPlus_xderiv (by simp) ha_plus (mftPMinus_eq_mftPPlus_mul_T1 Λ k _ x)
    (mftPPlus_solves_laxODE hq_cont k Λ hq hx) (mftPMinus_solves_laxODE hq_cont k Λ hq hx)
/-- Eq. `(4.9)` verified directly on the MFT `G_-` factor `rhFactorGMinus` away from `x = 0`. -/
theorem mft_rhFactorGMinus_xderiv_off_zero {q : ℝ → ℂ} (hq_cont : Continuous q) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    (ha_minus : mftAMinus Λ (mftIntegralsOfIntegrable q k hq) ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    let I := mftIntegralsOfIntegrable q k hq
    Matrix.entrywiseDeriv
        (fun y ↦ rhFactorGMinus (mftPPlus Λ k I y) (mftPMinus Λ k I y) (mftAMinus Λ I)) x *
        inv2x2 (rhFactorGMinus (mftPPlus Λ k I x) (mftPMinus Λ k I x) (mftAMinus Λ I)) =
      laxU (q x) 0 k :=
  rhFactorGMinus_xderiv (by simp) ha_minus (mftPMinus_eq_mftPPlus_mul_T1 Λ k _ x)
    (mftPPlus_solves_laxODE hq_cont k Λ hq hx) (mftPMinus_solves_laxODE hq_cont k Λ hq hx)
private lemma hasEntryDerivAt_mul_diagExp_of_lax {F G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {k : ℂ} {x : ℝ}
    (hF : F =ᶠ[nhds x] fun y ↦ G y * diagExpSigmaZ (Complex.I * k * (y : ℂ) / 2))
    (hFx : F x = G x * diagExpSigmaZ (Complex.I * k * (x : ℂ) / 2))
    (hG : Matrix.HasEntryDerivAt G (U * G x) x) :
    Matrix.HasEntryDerivAt F (U * F x + F x * ((Complex.I * k / 2) • pauliZ)) x :=
  hasEntryDerivAt_congr_of_eventuallyEq ((hG.mul (diagExpSigmaZ_hasEntryDerivAt
    (hasDerivAt_half_mul (Complex.I * k) x))).congr_deriv (by rw [hFx]; simp only [
      Matrix.mul_smul, Matrix.smul_mul, ← diagExpSigmaZ_comm_pauliZ, Matrix.mul_assoc])) hF
/-- Spatial Lax ODE for `mftGPlus1` away from `x = 0` (`∂_x G_+ = U G_+ + G_+ (i k / 2) σ_z`). -/
theorem mftGPlus1_hasEntryDerivAt_off_zero {q : ℝ → ℂ} (hq_cont : Continuous q) {k Λ : ℂ}
    (hΛ : Λ ≠ 0) (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    (ha_plus : mftAPlus Λ (mftIntegralsOfIntegrable q k hq) ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    let I := mftIntegralsOfIntegrable q k hq
    Matrix.HasEntryDerivAt (mftGPlus1 Λ k I)
      (laxU (q x) 0 k * mftGPlus1 Λ k I x + mftGPlus1 Λ k I x * ((Complex.I * k / 2) • pauliZ))
      x :=
  hasEntryDerivAt_mul_diagExp_of_lax (Filter.eventually_of_mem (isOpen_ne.mem_nhds hx)
      fun _ hy ↦ mftGPlus1_eq_rhFactorGPlus_mul_diagExp hΛ k _ ha_plus hy)
    (mftGPlus1_eq_rhFactorGPlus_mul_diagExp hΛ k _ ha_plus hx)
    (hasEntryDerivAt_rhFactorGPlus (a_plus := mftAPlus Λ (mftIntegralsOfIntegrable q k hq))
      (mftPPlus_solves_laxODE hq_cont k Λ hq hx) (mftPMinus_solves_laxODE hq_cont k Λ hq hx))
/-- Spatial Lax ODE for `mftGMinus1` away from `x = 0` (`∂_x G_- = U G_- + G_- (i k / 2) σ_z`). -/
theorem mftGMinus1_hasEntryDerivAt_off_zero {q : ℝ → ℂ} (hq_cont : Continuous q) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    {x : ℝ} (hx : x ≠ 0) :
    let I := mftIntegralsOfIntegrable q k hq
    Matrix.HasEntryDerivAt (mftGMinus1 Λ k I)
      (laxU (q x) 0 k * mftGMinus1 Λ k I x + mftGMinus1 Λ k I x * ((Complex.I * k / 2) • pauliZ))
      x :=
  hasEntryDerivAt_mul_diagExp_of_lax (Filter.eventually_of_mem (isOpen_ne.mem_nhds hx)
      fun _ hy ↦ mftGMinus1_eq_rhFactorGMinus_mul_diagExp Λ k _ hy)
    (mftGMinus1_eq_rhFactorGMinus_mul_diagExp Λ k _ hx)
    (hasEntryDerivAt_rhFactorGMinus (a_minus := mftAMinus Λ (mftIntegralsOfIntegrable q k hq))
      (mftPPlus_solves_laxODE hq_cont k Λ hq hx) (mftPMinus_solves_laxODE hq_cont k Λ hq hx))
private lemma tendsto_matrixTwo {a b c d : ℝ → ℂ} {l : Filter ℝ} {a₀ b₀ c₀ d₀ : ℂ}
    (ha : Filter.Tendsto a l (𝓝 a₀)) (hb : Filter.Tendsto b l (𝓝 b₀))
    (hc : Filter.Tendsto c l (𝓝 c₀)) (hd : Filter.Tendsto d l (𝓝 d₀)) :
    Filter.Tendsto (fun x ↦ Matrix.matrixTwo (a x) (b x) (c x) (d x)) l
      (𝓝 (Matrix.matrixTwo a₀ b₀ c₀ d₀)) := by
  refine tendsto_pi_nhds.mpr ?_; rw [Fin.forall_fin_two]
  simp [tendsto_pi_nhds, Fin.forall_fin_two, ha, hb, hc, hd]
/-- Two-sided delta jump of `mftPMinus` at `x = 0` (`WhithamArxiv2.tex:239`, Eq. `4.11`). -/
theorem mftPMinus_delta_jump (Λ k : ℂ) (I : MFTIntervalIntegrals)
    (hseg : ContinuousAt (I.seg 0) 0) :
    let P_left := Matrix.matrixTwo (1 : ℂ) 0 I.negInfZero 1
    let P_right := Matrix.matrixTwo 1 Λ 0 1 * P_left
    Filter.Tendsto (mftPMinus Λ k I) (𝓝[<] 0) (𝓝 P_left) ∧
      Filter.Tendsto (mftPMinus Λ k I) (𝓝[>] 0) (𝓝 P_right) := by
  intro P_left P_right
  have hseg0 : Filter.Tendsto (I.seg 0) (𝓝 0) (𝓝 0) := by simpa [I.seg_self 0] using hseg.tendsto
  have hexp (c : ℂ) :
      Filter.Tendsto (fun x : ℝ ↦ Complex.exp (c * (x : ℂ) / 2)) (𝓝 0) (𝓝 1) := by
    simpa using ((continuous_const.mul Complex.continuous_ofReal).div_const 2).cexp.tendsto 0
  have hn := hexp (-Complex.I * k); have hp := hexp (Complex.I * k)
  refine ⟨(tendsto_matrixTwo hn tendsto_const_nhds
      (by simpa [MFTIntervalIntegrals.negInfTo_def] using hp.mul (tendsto_const_nhds.add hseg0))
      hp).mono_left nhdsWithin_le_nhds |>.congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ (mftPMinus_of_neg hx).symm), ?_⟩
  rw [show P_right = Matrix.matrixTwo (1 + Λ * I.negInfZero) Λ I.negInfZero 1 by
    simp [P_right, P_left, Matrix.matrixTwo_mul]]
  refine ((tendsto_matrixTwo (by simpa only [one_mul] using hn.mul_const (1 + Λ * I.negInfZero))
    (by simpa only [mul_one] using hn.const_mul Λ)
    (by simpa using hp.mul ((tendsto_const_nhds.add hseg0).add
      (hseg0.const_mul (Λ * I.negInfZero)))) (by simpa using hp.mul (tendsto_const_nhds.add
      (hseg0.const_mul Λ)))).mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ by
      simp only [mftPMinus_of_nonneg hx.le, MFTIntervalIntegrals.negInfTo_def])
/-- Corollary of `mftPMinus_delta_jump` for any `q` integrable against `exp(-i k y)` on `ℝ`. -/
theorem mftPMinus_delta_jump_of_integrable (q : ℝ → ℂ) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y)) :
    let I := mftIntegralsOfIntegrable q k hq
    let P_left := Matrix.matrixTwo (1 : ℂ) 0 I.negInfZero 1
    let P_right := Matrix.matrixTwo 1 Λ 0 1 * P_left
    Filter.Tendsto (mftPMinus Λ k I) (𝓝[<] 0) (𝓝 P_left) ∧
      Filter.Tendsto (mftPMinus Λ k I) (𝓝[>] 0) (𝓝 P_right) :=
  mftPMinus_delta_jump Λ k (mftIntegralsOfIntegrable q k hq)
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hq.intervalIntegrable) 0).continuousAt
/-- Bridge between `mftScatteringT` (Eq. `4.14`) and `evolveScatteringMatrix` (Eq. `3.4`). -/
theorem mftScatteringT_eq_evolveScatteringMatrix {Λ : ℂ} (hΛ : Λ ≠ 0) (k x t : ℂ)
    (I : MFTIntervalIntegrals) :
    mftScatteringT Λ k x t I =
      evolveScatteringMatrix k (t - 1)
        (diagExpSigmaZ (-Complex.I * k * x / 2) * mftScatteringT1 Λ I *
          diagExpSigmaZ (Complex.I * k * x / 2)) := by
  rcases cexp_ikx_half_rules k x with ⟨h1, h2, h3, h4⟩
  have h10 : mftAPlus Λ I * mftAMinus Λ I - 1 =
      Λ * (I.fullLine + Λ * I.negInfZero * I.zeroPosInf) := by
    rw [mftAPlus_def, mftAMinus_def, MFTIntervalIntegrals.fullLine_def]; ring
  rw [diagExpSigmaZ_def, diagExpSigmaZ_def, mftScatteringT1_def, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_mul, evolveScatteringMatrix_entries, mftScatteringT_def,
    Matrix.matrixTwo_inj, h10]
  simp only [h1, h2, h3, h4, show -(-Complex.I * k * x / 2) = Complex.I * k * x / 2 by ring,
    show -k ^ 2 * (t - 1) = -((t - 1) * k ^ 2) by ring,
    show k ^ 2 * (t - 1) = (t - 1) * k ^ 2 by ring, Complex.exp_add, Complex.exp_sub,
    Complex.exp_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp [hΛ, Complex.exp_ne_zero]; ring
private lemma setIntegral_Iic_zero_sub_interval {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ}
    (hx : x ≤ 0) :
    (∫ y in Set.Iic (0 : ℝ), f y) + ∫ y in (0 : ℝ)..x, f y = ∫ y in Set.Iic x, f y := by
  rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_of_le hx,
    ← Set.Iic_union_Ioc_eq_Iic hx, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hf.integrableOn hf.integrableOn]; ring
private lemma setIntegral_Ici_zero_sub_interval {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ}
    (hx : 0 ≤ x) :
    (∫ y in Set.Ici (0 : ℝ), f y) - ∫ y in (0 : ℝ)..x, f y = ∫ y in Set.Ici x, f y := by
  rw [← setIntegral_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ))), ← setIntegral_congr_set
    (Ioi_ae_eq_Ici (a := x)), intervalIntegral.integral_of_le hx, ← Set.Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
      hf.integrableOn]; ring
/-- Left Jost normalization of `mftPMinus` for compactly supported `q` when `x ≤ -R, x < 0`. -/
theorem mftPMinus_eq_free_left_of_neg {q : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    {x : ℝ} (hx : x ≤ -R) (hx0 : x < 0) :
    mftPMinus Λ k (mftIntegralsOfIntegrable q k hq) x =
      diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) := by
  have hzero : (mftIntegralsOfIntegrable q k hq).negInfTo x = 0 := by
    dsimp [mftIntegralsOfIntegrable, MFTIntervalIntegrals.negInfTo]
    rw [setIntegral_Iic_zero_sub_interval hq hx0.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ≤ x) ↦ by
      simp [hq_supp y (by rw [abs_of_nonpos (hy.trans (hx.trans (neg_nonpos.mpr hR)))]; linarith)]
  rw [mftPMinus_of_neg hx0, hzero, mul_zero, diagExpSigmaZ_def,
    show -(-Complex.I * k * (x : ℂ) / 2) = Complex.I * k * (x : ℂ) / 2 by ring]
/-- Left Jost normalization of `mftPMinus` for compactly supported `q` (`0 < R`, Eq. `4.5`). -/
theorem mftPMinus_eq_free_left {q : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    {x : ℝ} (hx : x ≤ -R) :
    mftPMinus Λ k (mftIntegralsOfIntegrable q k hq) x =
      diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) :=
  mftPMinus_eq_free_left_of_neg hR.le hq_supp k Λ hq hx (by linarith)
/-- Right Jost normalization of `mftPPlus` for compactly supported `q` (`0 ≤ R`, Eq. `4.4`). -/
theorem mftPPlus_eq_free_right {q : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) (k Λ : ℂ)
    (hq : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * k * (y : ℂ)) * q y))
    {x : ℝ} (hx : R ≤ x) :
    mftPPlus Λ k (mftIntegralsOfIntegrable q k hq) x =
      diagExpSigmaZ (-Complex.I * k * (x : ℂ) / 2) := by
  have hx0 : 0 ≤ x := hR.trans hx
  have hzero : (mftIntegralsOfIntegrable q k hq).toPosInf x = 0 := by
    dsimp [mftIntegralsOfIntegrable, MFTIntervalIntegrals.toPosInf]
    rw [setIntegral_Ici_zero_sub_interval hq hx0]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y (hy : x ≤ y) ↦ by
      simp [hq_supp y (by rw [abs_of_nonneg (hx0.trans hy)]; exact hx.trans hy)]
  rw [mftPPlus_of_nonneg hx0, hzero, mul_zero, diagExpSigmaZ_def,
    show -(-Complex.I * k * (x : ℂ) / 2) = Complex.I * k * (x : ℂ) / 2 by ring]

end MFTDeltaAnalysis

/-! ### Half-Line Integrals, Non-Vanishing `a_± ≠ 0`, and Concrete MFT Box Witness -/

section NonVanishingAndWitness

/-- Left half-line Fourier integral `∫_{-∞}^0 exp(-i z y) q(y) dy` (valid on `0 ≤ z.im`). -/
noncomputable def mftHalfMinus (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ y in Set.Iic (0 : ℝ), Complex.exp (-Complex.I * z * (y : ℂ)) * q y
theorem mftHalfMinus_def (q : ℝ → ℂ) (z : ℂ) : mftHalfMinus q z =
    ∫ y in Set.Iic (0 : ℝ), Complex.exp (-Complex.I * z * (y : ℂ)) * q y := (rfl)
/-- Right half-line Fourier integral `∫_0^∞ exp(-i z y) q(y) dy` (valid on `z.im ≤ 0`). -/
noncomputable def mftHalfPlus (q : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ y in Set.Ici (0 : ℝ), Complex.exp (-Complex.I * z * (y : ℂ)) * q y
theorem mftHalfPlus_def (q : ℝ → ℂ) (z : ℂ) : mftHalfPlus q z =
    ∫ y in Set.Ici (0 : ℝ), Complex.exp (-Complex.I * z * (y : ℂ)) * q y := (rfl)
/-- Finite-interval Fourier integral `∫_a^b exp(-i z y) q(y) dy`. -/
noncomputable def mftSeg (q : ℝ → ℂ) (z : ℂ) (a b : ℝ) : ℂ :=
  ∫ y in a..b, Complex.exp (-Complex.I * z * (y : ℂ)) * q y
theorem mftSeg_def (q : ℝ → ℂ) (z : ℂ) (a b : ℝ) :
    mftSeg q z a b = ∫ y in a..b, Complex.exp (-Complex.I * z * (y : ℂ)) * q y := (rfl)
private lemma norm_setIntegral_cexp_neg_I_le {q : ℝ → ℂ} (hq : Integrable q) {S : Set ℝ}
    (hS : MeasurableSet S) {z : ℂ} (hz : ∀ y ∈ S, z.im * y ≤ 0) :
    ‖∫ y in S, Complex.exp (-Complex.I * z * (y : ℂ)) * q y‖ ≤ ∫ y : ℝ, ‖q y‖ := by
  have hle : ∀ y ∈ S, ‖Complex.exp (-Complex.I * z * (y : ℂ)) * q y‖ ≤ ‖q y‖ := fun y hy ↦ by
    rw [norm_mul, Complex.norm_exp, show (-Complex.I * z * (y : ℂ)).re = z.im * y by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (hz y hy))
  exact (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
    (hq.norm.integrableOn.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hq.integrableOn.aestronglyMeasurable) ((ae_restrict_mem hS).mono hle)).norm
    hq.norm.integrableOn hS hle).trans (setIntegral_le_integral hq.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _))
private lemma one_add_mul_ne_zero_of_bound {q : ℝ → ℂ} {Λ x : ℂ}
    (hx : ‖x‖ ≤ ∫ y : ℝ, ‖q y‖) (hsmall : ‖Λ‖ * (∫ y : ℝ, ‖q y‖) < 1) : 1 + Λ * x ≠ 0 :=
  fun hz ↦ lt_irrefl 1 (((norm_mul Λ x).le.trans_lt ((mul_le_mul_of_nonneg_left hx
    (norm_nonneg _)).trans_lt hsmall)).trans_eq' (by rw [eq_neg_of_add_eq_zero_right hz]; simp))
/-- Small-coupling non-vanishing of `a_+(z) = 1 + Λ * mftHalfMinus q z` for `0 ≤ z.im`. -/
theorem mftAPlus_ne_zero_of_norm_mul_integral_lt_one {q : ℝ → ℂ} (hq : Integrable q)
    {Λ z : ℂ} (hz : 0 ≤ z.im) (hsmall : ‖Λ‖ * (∫ y : ℝ, ‖q y‖) < 1) :
    1 + Λ * mftHalfMinus q z ≠ 0 :=
  one_add_mul_ne_zero_of_bound (norm_setIntegral_cexp_neg_I_le hq measurableSet_Iic fun _ hy ↦
    mul_nonpos_of_nonneg_of_nonpos hz hy) hsmall
/-- Small-coupling non-vanishing of `a_-(z) = 1 + Λ * mftHalfPlus q z` for `z.im ≤ 0`. -/
theorem mftAMinus_ne_zero_of_norm_mul_integral_lt_one {q : ℝ → ℂ} (hq : Integrable q)
    {Λ z : ℂ} (hz : z.im ≤ 0) (hsmall : ‖Λ‖ * (∫ y : ℝ, ‖q y‖) < 1) :
    1 + Λ * mftHalfPlus q z ≠ 0 :=
  one_add_mul_ne_zero_of_bound (norm_setIntegral_cexp_neg_I_le hq measurableSet_Ici fun _ hy ↦
    mul_nonpos_of_nonpos_of_nonneg hz hy) hsmall
/-- Small-coupling non-vanishing for `mftAPlus` on `mftIntegralsOfIntegrable` (`0 ≤ z.im`). -/
theorem mftAPlus_integrable_ne_zero {q : ℝ → ℂ} (hq : Integrable q) {Λ z : ℂ} (hz : 0 ≤ z.im)
    (hqz : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y))
    (hsmall : ‖Λ‖ * (∫ y : ℝ, ‖q y‖) < 1) :
    mftAPlus Λ (mftIntegralsOfIntegrable q z hqz) ≠ 0 :=
  mftAPlus_ne_zero_of_norm_mul_integral_lt_one hq hz hsmall
/-- Small-coupling non-vanishing for `mftAMinus` on `mftIntegralsOfIntegrable` (`z.im ≤ 0`). -/
theorem mftAMinus_integrable_ne_zero {q : ℝ → ℂ} (hq : Integrable q) {Λ z : ℂ} (hz : z.im ≤ 0)
    (hqz : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y))
    (hsmall : ‖Λ‖ * (∫ y : ℝ, ‖q y‖) < 1) :
    mftAMinus Λ (mftIntegralsOfIntegrable q z hqz) ≠ 0 :=
  mftAMinus_ne_zero_of_norm_mul_integral_lt_one hq hz hsmall
private lemma box_integrals_eval :
    let q : ℝ → ℂ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℂ))
    let I := mftIntegralsOfIntegrable q 0 (exists_mftIntegralsOfBox_integrable 0)
    I.negInfZero = 1 ∧ I.zeroPosInf = 1 := by
  intro q I
  have hfun : (fun y : ℝ ↦ Complex.exp (-Complex.I * 0 * (y : ℂ)) * q y) = q := by ext; simp
  have hL : Set.Iic (0 : ℝ) ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 := by ext; grind
  have hR : Set.Ici (0 : ℝ) ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by ext; grind
  refine ⟨?_, ?_⟩ <;>
  · dsimp [I, mftIntegralsOfIntegrable]
    rw [hfun, setIntegral_indicator measurableSet_Icc]; first | rw [hL] | rw [hR]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
/-- Concrete MFT box-potential counterexample to line 177's printed
`det T(k) = a_+ a_- + b b̃ = 1` using `q = 1_{[-1, 1]}` at `k = 0, Λ = 1`. -/
theorem printed_detT_sign_counterexample :
    let q : ℝ → ℂ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℂ))
    let I := mftIntegralsOfIntegrable q 0 (exists_mftIntegralsOfBox_integrable 0)
    let T := mftScatteringT1 1 I
    T.det = 1 ∧ T = Matrix.matrixTwo 2 1 3 2 ∧ T 0 0 * T 1 1 + T 1 0 * T 0 1 ≠ 1 := by
  intro q I T; rcases box_integrals_eval with ⟨hneg, hpos⟩
  have hT : T = Matrix.matrixTwo 2 1 3 2 := by dsimp [T]; rw [mftScatteringT1_def, mftAPlus_def,
    mftAMinus_def, MFTIntervalIntegrals.fullLine_def, hneg, hpos]; norm_num
  have huni := printed_detT_sign_counterexample_unimodular 0 0
  rw [← hT] at huni; exact ⟨det_mftScatteringT1 1 I, hT, huni.2.2⟩
/-- Concrete non-vacuity witness for `q = 1_{[-1, 1]}` at `k = 0, Λ = 1`:
`a_+ = 2 ≠ 0`, `a_- = 2 ≠ 0`, `T(0, 1) = [[2, 1], [3, 2]]`, and both `x = ±1` factorizations hold.
-/
theorem mft_box_witness_nonvanishing_and_factorization :
    let q : ℝ → ℂ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℂ))
    let I := mftIntegralsOfIntegrable q 0 (exists_mftIntegralsOfBox_integrable 0)
    mftAPlus 1 I = 2 ∧ mftAPlus 1 I ≠ 0 ∧ mftAMinus 1 I = 2 ∧ mftAMinus 1 I ≠ 0 ∧
      mftScatteringT1 1 I = Matrix.matrixTwo 2 1 3 2 ∧
      mftGMinus1 1 0 I 1 = mftGPlus1 1 0 I 1 * mftJumpG1 1 0 1 I ∧
      mftGMinus1 1 0 I (-1) = mftGPlus1 1 0 I (-1) * mftJumpG1 1 0 (-1) I := by
  intro q I; rcases box_integrals_eval with ⟨hneg, hpos⟩
  have ha_p : mftAPlus 1 I = 2 := by rw [mftAPlus_def, hneg]; norm_num
  have ha_m : mftAMinus 1 I = 2 := by rw [mftAMinus_def, hpos]; norm_num
  have hp : mftAPlus 1 I ≠ 0 := by simp [ha_p]
  have hm : mftAMinus 1 I ≠ 0 := by simp [ha_m]
  exact ⟨ha_p, hp, ha_m, hm, printed_detT_sign_counterexample.2.1,
    mft_rh_factorization_pos one_ne_zero 0 I hp hm zero_lt_one,
    by simpa using mft_rh_factorization_neg one_ne_zero 0 I hp hm neg_one_lt_zero⟩

end NonVanishingAndWitness

/-! ### UHP / LHP Holomorphy (`DifferentiableOn ℂ`) and `1 + O(1/z)` Asymptotics -/

section AnalyticityAndAsymptotics

open scoped Matrix.Norms.Elementwise

private lemma cexp_I_mul_mul (z x y c : ℂ) :
    Complex.exp (Complex.I * z * x) * (Complex.exp (-Complex.I * z * y) * c) =
      Complex.exp (Complex.I * z * (x - y)) * c := by
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
private lemma cexp_I_sub_re (z : ℂ) (x y : ℝ) : (Complex.I * z * ((x : ℂ) - y)).re =
    -z.im * (x - y) := by simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
private lemma cexp_neg_I_re (z : ℂ) (y : ℝ) : (-Complex.I * z * (y : ℂ)).re = z.im * y := by
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
private lemma cexp_neg_I_eq_sub_zero (z : ℂ) (y : ℝ) :
    Complex.exp (-Complex.I * z * (y : ℂ)) =
      Complex.exp (Complex.I * z * ((0 : ℂ) - (y : ℂ))) := by congr 1; ring
private lemma cexp_I_mul_seg_zero {q : ℝ → ℂ} (z : ℂ) (x : ℝ)
    (hqz : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y)) :
    Complex.exp (Complex.I * z * (x : ℂ)) * (mftIntegralsOfIntegrable q z hqz).seg 0 x =
      ∫ y in (0 : ℝ)..x, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y := by
  dsimp [mftIntegralsOfIntegrable]; rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; exact cexp_I_mul_mul z x y (q y)
private lemma mftGMinus1_neg_entry_eq {q : ℝ → ℂ} (Λ z : ℂ) (x : ℝ)
    (hqz : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y)) :
    let I := mftIntegralsOfIntegrable q z hqz
    Complex.exp (Complex.I * z * (x : ℂ)) * (Λ * I.zeroPosInf * I.seg 0 x - I.toPosInf x) =
      -(1 + Λ * mftHalfPlus q z) * (∫ y in x..0, Complex.exp (Complex.I * z * ((x : ℂ) -
        (y : ℂ))) * q y) - Complex.exp (Complex.I * z * (x : ℂ)) * mftHalfPlus q z := by
  dsimp [MFTIntervalIntegrals.toPosInf]; rw [show (mftIntegralsOfIntegrable q z hqz).zeroPosInf =
    mftHalfPlus q z from rfl, mul_sub, mul_sub, mul_left_comm _ (Λ * _), cexp_I_mul_seg_zero,
    intervalIntegral.integral_symm x 0]; ring
private lemma cexp_I_mul_negInfTo {q : ℝ → ℂ} (z : ℂ) {x : ℝ} (hx : x ≤ 0)
    (hqz : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y)) :
    Complex.exp (Complex.I * z * (x : ℂ)) * (mftIntegralsOfIntegrable q z hqz).negInfTo x =
      ∫ y in Set.Iic x, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y := by
  dsimp [mftIntegralsOfIntegrable, MFTIntervalIntegrals.negInfTo]
  rw [setIntegral_Iic_zero_sub_interval hqz hx, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Iic fun (y : ℝ) _ ↦ cexp_I_mul_mul z x y (q y)
private lemma cexp_I_mul_toPosInf {q : ℝ → ℂ} (z : ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hqz : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y)) :
    Complex.exp (Complex.I * z * (x : ℂ)) * (mftIntegralsOfIntegrable q z hqz).toPosInf x =
      ∫ y in Set.Ici x, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y := by
  dsimp [mftIntegralsOfIntegrable, MFTIntervalIntegrals.toPosInf]
  rw [setIntegral_Ici_zero_sub_interval hqz hx, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ici fun (y : ℝ) _ ↦ cexp_I_mul_mul z x y (q y)
/-- Analytic continuation of `G_+(x; z)` at `t = 1` on `{0 < z.im}` for any `Integrable q`. -/
noncomputable def mftGPlus1Fun (q : ℝ → ℂ) (Λ z : ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x > 0 then Matrix.matrixTwo 1 0
    (Complex.exp (Complex.I * z * (x : ℂ)) / Λ *
      (1 + Λ * mftSeg q z 0 x - (1 + Λ * mftHalfMinus q z)⁻¹)) 1
  else Matrix.matrixTwo ((1 + Λ * mftHalfMinus q z)⁻¹)
    (-Λ * Complex.exp (-Complex.I * z * (x : ℂ)))
    ((∫ y in Set.Iic x, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y) /
      (1 + Λ * mftHalfMinus q z)) (1 - Λ * mftSeg q z 0 x)
theorem mftGPlus1Fun_def (q : ℝ → ℂ) (Λ z : ℂ) (x : ℝ) :
    mftGPlus1Fun q Λ z x = if x > 0 then Matrix.matrixTwo 1 0
      (Complex.exp (Complex.I * z * (x : ℂ)) / Λ *
        (1 + Λ * mftSeg q z 0 x - (1 + Λ * mftHalfMinus q z)⁻¹)) 1
    else Matrix.matrixTwo ((1 + Λ * mftHalfMinus q z)⁻¹)
      (-Λ * Complex.exp (-Complex.I * z * (x : ℂ)))
      ((∫ y in Set.Iic x, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y) /
        (1 + Λ * mftHalfMinus q z)) (1 - Λ * mftSeg q z 0 x) := (rfl)
/-- Analytic continuation of `G_-(x; z)` at `t = 1` on `{z.im < 0}` for any `Integrable q`. -/
noncomputable def mftGMinus1Fun (q : ℝ → ℂ) (Λ z : ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x > 0 then Matrix.matrixTwo 1
    (Λ * Complex.exp (-Complex.I * z * (x : ℂ)) / (1 + Λ * mftHalfPlus q z))
    (-(∫ y in Set.Ici x, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y))
    ((1 + Λ * mftSeg q z 0 x) / (1 + Λ * mftHalfPlus q z))
  else Matrix.matrixTwo (1 + Λ * mftHalfPlus q z) 0
    (-(1 + Λ * mftHalfPlus q z) *
        (∫ y in x..0, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y) -
      Complex.exp (Complex.I * z * (x : ℂ)) * mftHalfPlus q z)
    ((1 + Λ * mftHalfPlus q z)⁻¹)
theorem mftGMinus1Fun_def (q : ℝ → ℂ) (Λ z : ℂ) (x : ℝ) :
    mftGMinus1Fun q Λ z x = if x > 0 then Matrix.matrixTwo 1
      (Λ * Complex.exp (-Complex.I * z * (x : ℂ)) / (1 + Λ * mftHalfPlus q z))
      (-(∫ y in Set.Ici x, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y))
      ((1 + Λ * mftSeg q z 0 x) / (1 + Λ * mftHalfPlus q z))
    else Matrix.matrixTwo (1 + Λ * mftHalfPlus q z) 0
      (-(1 + Λ * mftHalfPlus q z) *
          (∫ y in x..0, Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y) -
        Complex.exp (Complex.I * z * (x : ℂ)) * mftHalfPlus q z)
      ((1 + Λ * mftHalfPlus q z)⁻¹) := (rfl)
/-- When `exp(-i z y) * q y` is integrable on `ℝ`, `mftGPlus1Fun` agrees with `mftGPlus1`. -/
theorem mftGPlus1Fun_eq_mftGPlus1 {q : ℝ → ℂ} (Λ z : ℂ) (x : ℝ)
    (hqz : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y)) :
    mftGPlus1Fun q Λ z x = mftGPlus1 Λ z (mftIntegralsOfIntegrable q z hqz) x := by
  rw [mftGPlus1Fun_def]; split_ifs with hx; · rw [mftGPlus1_of_pos hx]; rfl
  rw [mftGPlus1_of_nonpos (not_lt.mp hx), Matrix.matrixTwo_inj]
  exact ⟨rfl, rfl, congrArg (· / (1 + Λ * mftHalfMinus q z))
    (cexp_I_mul_negInfTo z (not_lt.mp hx) hqz).symm, rfl⟩
/-- When `exp(-i z y) * q y` is integrable on `ℝ`, `mftGMinus1Fun` agrees with `mftGMinus1`. -/
theorem mftGMinus1Fun_eq_mftGMinus1 {q : ℝ → ℂ} (Λ z : ℂ) (x : ℝ)
    (hqz : Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y)) :
    mftGMinus1Fun q Λ z x = mftGMinus1 Λ z (mftIntegralsOfIntegrable q z hqz) x := by
  rw [mftGMinus1Fun_def]; split_ifs with hx
  · rw [mftGMinus1_of_pos hx, Matrix.matrixTwo_inj]
    exact ⟨rfl, rfl, (congrArg Neg.neg (cexp_I_mul_toPosInf z hx.le hqz).symm).trans
      (neg_mul _ _).symm, rfl⟩
  · rw [mftGMinus1_of_nonpos (not_lt.mp hx), Matrix.matrixTwo_inj]
    exact ⟨rfl, rfl, (mftGMinus1_neg_entry_eq Λ z x hqz).symm, rfl⟩
/-- Compactly supported integrable `q` makes `exp(-i z y) * q y` integrable for all `z : ℂ`. -/
theorem integrable_cexp_mul_of_compactSupport {q : ℝ → ℂ} (hq : Integrable q) {R : ℝ}
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) (z : ℂ) :
    Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y) := by
  refine (hq.norm.const_mul (Real.exp (|z.im| * max R 0))).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hq.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : R ≤ |y|; · simp [hq_supp y hy]
  rw [norm_mul, Complex.norm_exp, cexp_neg_I_re]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans <| (abs_mul z.im
    y).le.trans <| mul_le_mul_of_nonneg_left ((not_le.mp hy).le.trans (le_max_left R 0))
      (abs_nonneg _))) (norm_nonneg _)
private lemma integrable_cexp_sub_of_compactSupport {q : ℝ → ℂ} (hq : Integrable q) {R : ℝ}
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) (z : ℂ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ Complex.exp (Complex.I * z * ((x : ℂ) - (y : ℂ))) * q y) :=
  ((integrable_cexp_mul_of_compactSupport hq hq_supp z).const_mul _).congr
    (Filter.Eventually.of_forall fun y ↦ cexp_I_mul_mul z x y (q y))
private lemma mul_exp_neg_le_inv {c ε u : ℝ} (hε : 0 < ε) (hc : ε ≤ c) (hu : 0 ≤ u) :
    u * Real.exp (-(c * u)) ≤ ε⁻¹ :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -(c * u) ≤ -(ε * u) by nlinarith)) hu).trans <| by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact (inv_mul_cancel_left₀ hε.ne' u).symm.trans_le (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (ε * u)]) (inv_nonneg.mpr hε.le))
private lemma differentiableOn_halfPlane_integral_cexp_sub {q : ℝ → ℂ} {S : Set ℝ} {T : Set ℂ}
    (hS : MeasurableSet S) (hq : IntegrableOn q S) (x σ : ℝ) (hσ : σ ^ 2 = 1)
    (hx : ∀ y ∈ S, 0 ≤ σ * (x - y)) (hT : ∀ z ∈ T, 0 < σ * z.im) :
    DifferentiableOn ℂ (fun z : ℂ ↦
      ∫ y in S, Complex.exp (Complex.I * z * ((x : ℂ) - y)) * q y) T := fun z₀ hz₀ ↦ by
  set ε : ℝ := (σ * z₀.im) / 2; have hε : 0 < ε := half_pos (hT z₀ hz₀)
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  let f : ℂ → ℝ → ℂ := fun z y ↦ Complex.exp (Complex.I * z * ((x : ℂ) - y)) * q y
  let F' : ℂ → ℝ → ℂ := fun z y ↦ Complex.I * ((x - y : ℝ) : ℂ) * f z y
  have hm (z : ℂ) : AEStronglyMeasurable (f z) (volume.restrict S) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hq.aestronglyMeasurable
  have hre (z : ℂ) (y : ℝ) : (Complex.I * z * ((x : ℂ) - y)).re = -(σ * z.im) * (σ * (x - y)) :=
    by rw [cexp_I_sub_re, ← mul_one (-z.im * (x - y)), ← hσ]; ring
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
    (Metric.ball_mem_nhds z₀ hε) (Filter.Eventually.of_forall hm)
    ((hq.norm.const_mul 1).mono' (hm z₀) ((ae_restrict_mem hS).mono fun y hy ↦ by
      rw [show ‖f z₀ y‖ = Real.exp ((Complex.I * z₀ * ((x : ℂ) - y)).re) * ‖q y‖ by
        simp [f, Complex.norm_exp], hre]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
        (by nlinarith [hx y hy, hT z₀ hz₀])) (norm_nonneg _)))
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul (hm z₀))
    ((ae_restrict_mem hS).mono fun y hy z hz ↦ by
      have hlt : σ * (z₀.im - z.im) < ε := (le_abs_self _).trans_lt <| by
        rw [abs_mul, hσ_abs, one_mul]; exact (Complex.abs_im_le_norm _).trans_lt
          (by simpa [Complex.dist_eq, dist_comm] using Metric.mem_ball.mp hz)
      simp only [F', f, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp, hre z y]
      rw [← one_mul |x - y|, ← hσ_abs, ← abs_mul, abs_of_nonneg (hx y hy), ← mul_assoc, neg_mul]
      exact mul_le_mul_of_nonneg_right (mul_exp_neg_le_inv hε
        (by linarith [show σ * z₀.im = 2 * ε by dsimp [ε]; ring]) (hx y hy)) (norm_nonneg _))
    (hq.norm.const_mul ε⁻¹) (Filter.Eventually.of_forall fun y z _ ↦
      ((((hasDerivAt_id z).const_mul Complex.I).mul_const ((x : ℂ) - y)).cexp.mul_const
        (q y)).congr_deriv (by dsimp [F', f]; push_cast; ring))).2
  exact hD.differentiableAt.differentiableWithinAt
private lemma differentiable_mftSeg {q : ℝ → ℂ} (hq : Integrable q) (a b : ℝ) :
    Differentiable ℂ (fun z : ℂ ↦ mftSeg q z a b) := fun z₀ ↦ by
  set M : ℝ := max |a| |b|; set C : ℝ := Real.exp ((|z₀.im| + 1) * M)
  let g : ℂ → ℝ → ℂ := fun z y ↦ Complex.exp (-Complex.I * z * (y : ℂ)) * q y
  have hyM : ∀ y ∈ Set.uIoc a b, |y| ≤ M := fun y hy ↦ abs_le.mpr <| by
    rcases Set.mem_uIoc.mp hy with h | h <;> constructor <;> linarith [neg_abs_le a,
      neg_abs_le b, le_abs_self a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]
  have hm (z : ℂ) : AEStronglyMeasurable (g z) (volume.restrict (Set.uIoc a b)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hq.aestronglyMeasurable.restrict
  have hbd : ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → ∀ z ∈ Metric.ball z₀ 1,
      ‖g z y * (-Complex.I * (y : ℂ))‖ ≤ (M * C) * ‖q y‖ :=
    Filter.Eventually.of_forall fun y hy z hz ↦ by
      have hz_im : |z.im| ≤ |z₀.im| + 1 := by
        have him : |(z - z₀).im| < 1 := (Complex.abs_im_le_norm _).trans_lt
          (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz)
        rw [Complex.sub_im] at him; linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
      simp only [g, norm_mul, Complex.norm_exp, cexp_neg_I_re, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans <|
        (abs_mul z.im y).le.trans <| mul_le_mul hz_im (hyM y hy) (abs_nonneg _)
          (by positivity))) (norm_nonneg _)) (hyM y hy) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
  simp_rw [mftSeg_def]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ one_pos) (Filter.Eventually.of_forall hm)
    (hq.intervalIntegrable.continuousOn_mul (by fun_prop))
    ((hm z₀).mul (Continuous.aestronglyMeasurable (by fun_prop))) hbd
    (hq.norm.const_mul (M * C)).intervalIntegrable (Filter.Eventually.of_forall fun y _ z _ ↦
      ((((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (y : ℂ)).cexp.mul_const
        (q y)).congr_deriv (by dsimp [g]; ring))).2.differentiableAt
private lemma differentiableOn_mftHalfMinus {q : ℝ → ℂ} (hq : Integrable q) :
    DifferentiableOn ℂ (mftHalfMinus q) {z : ℂ | 0 < z.im} :=
  (differentiableOn_halfPlane_integral_cexp_sub measurableSet_Iic hq.integrableOn 0 1 (one_pow 2)
    (fun _ (hy : _ ≤ 0) ↦ by linarith) fun _ hz ↦ by simpa using hz).congr fun _ _ ↦ by
      rw [mftHalfMinus_def]; simp_rw [cexp_neg_I_eq_sub_zero]; rfl
private lemma differentiableOn_mftHalfPlus {q : ℝ → ℂ} (hq : Integrable q) :
    DifferentiableOn ℂ (mftHalfPlus q) {z : ℂ | z.im < 0} :=
  (differentiableOn_halfPlane_integral_cexp_sub measurableSet_Ici hq.integrableOn 0 (-1)
    (by norm_num) (fun _ (hy : 0 ≤ _) ↦ by linarith) fun _ hz ↦ by simpa using hz).congr
    fun _ _ ↦ by rw [mftHalfPlus_def]; simp_rw [cexp_neg_I_eq_sub_zero]; rfl
/-- Analyticity of `a_+(z) = 1 + Λ * mftHalfMinus q z` on `{z | 0 < z.im}` for `Integrable q`. -/
theorem mftAPlus_differentiableOn_uhp {q : ℝ → ℂ} (hq : Integrable q) (Λ : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 + Λ * mftHalfMinus q z) {z : ℂ | 0 < z.im} :=
  ((differentiableOn_mftHalfMinus hq).const_mul Λ).const_add 1
/-- Analyticity of `a_-(z) = 1 + Λ * mftHalfPlus q z` on `{z | z.im < 0}` for `Integrable q`. -/
theorem mftAMinus_differentiableOn_lhp {q : ℝ → ℂ} (hq : Integrable q) (Λ : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 + Λ * mftHalfPlus q z) {z : ℂ | z.im < 0} :=
  ((differentiableOn_mftHalfPlus hq).const_mul Λ).const_add 1
private lemma differentiableOn_cexp_x (c : ℂ) (x : ℝ) (S : Set ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (c * z * (x : ℂ))) S :=
  (((differentiable_const c).mul differentiable_id).mul_const (x : ℂ)).cexp.differentiableOn
private lemma matrixTwo_differentiableOn {s : Set ℂ} {a b c d : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a s) (hb : DifferentiableOn ℂ b s)
    (hc : DifferentiableOn ℂ c s) (hd : DifferentiableOn ℂ d s) :
    DifferentiableOn ℂ (fun z ↦ Matrix.matrixTwo (a z) (b z) (c z) (d z)) s :=
  ((((ha.smul_const (Matrix.matrixTwo 1 0 0 0)).add
    (hb.smul_const (Matrix.matrixTwo 0 1 0 0))).add
      (hc.smul_const (Matrix.matrixTwo 0 0 1 0))).add
        (hd.smul_const (Matrix.matrixTwo 0 0 0 1))).congr fun _ _ ↦ by
    ext i j; revert i j; simp [Fin.forall_fin_two]
/-- UHP holomorphy of `mftGPlus1Fun` on `{z : ℂ | 0 < z.im ∧ 1 + Λ * mftHalfMinus q z ≠ 0}` for
any `Integrable q` and any `x : ℝ`. -/
theorem mftGPlus1Fun_differentiableOn_uhp {q : ℝ → ℂ} (hq : Integrable q) (Λ : ℂ) (x : ℝ) :
    DifferentiableOn ℂ (fun z ↦ mftGPlus1Fun q Λ z x)
      {z : ℂ | 0 < z.im ∧ 1 + Λ * mftHalfMinus q z ≠ 0} := by
  set S := {z : ℂ | 0 < z.im ∧ 1 + Λ * mftHalfMinus q z ≠ 0}
  have ha := (mftAPlus_differentiableOn_uhp hq Λ).mono (s := S) fun _ hz ↦ hz.1
  have hseg := (differentiable_mftSeg hq 0 x).differentiableOn (s := S)
  by_cases hx : 0 < x
  · exact (matrixTwo_differentiableOn (differentiableOn_const 1) (differentiableOn_const 0)
      (((differentiableOn_cexp_x Complex.I x S).div_const Λ).mul
        (((hseg.const_mul Λ).const_add 1).sub (ha.inv fun _ hz ↦ hz.2)))
      (differentiableOn_const 1)).congr fun _ _ ↦ by
        rw [mftGPlus1Fun_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; rfl
  · have hIic := differentiableOn_halfPlane_integral_cexp_sub measurableSet_Iic hq.integrableOn
      x 1 (one_pow 2) (fun _ (hy : _ ≤ x) ↦ by linarith) fun _ (hz : _ ∈ S) ↦ by simpa using hz.1
    exact (matrixTwo_differentiableOn (ha.inv fun _ hz ↦ hz.2)
      ((differentiableOn_cexp_x (-Complex.I) x S).const_mul (-Λ))
      (hIic.div ha fun _ hz ↦ hz.2) ((hseg.const_mul Λ).const_sub 1)).congr fun _ _ ↦ by
        rw [mftGPlus1Fun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]; rfl
/-- LHP holomorphy of `mftGMinus1Fun` on `{z : ℂ | z.im < 0 ∧ 1 + Λ * mftHalfPlus q z ≠ 0}` for
any `Integrable q` and any `x : ℝ`. -/
theorem mftGMinus1Fun_differentiableOn_lhp {q : ℝ → ℂ} (hq : Integrable q) (Λ : ℂ) (x : ℝ) :
    DifferentiableOn ℂ (fun z ↦ mftGMinus1Fun q Λ z x)
      {z : ℂ | z.im < 0 ∧ 1 + Λ * mftHalfPlus q z ≠ 0} := by
  set S := {z : ℂ | z.im < 0 ∧ 1 + Λ * mftHalfPlus q z ≠ 0}
  have ha := (mftAMinus_differentiableOn_lhp hq Λ).mono (s := S) fun _ hz ↦ hz.1
  have hseg := (differentiable_mftSeg hq 0 x).differentiableOn (s := S)
  have hexp_pos := differentiableOn_cexp_x Complex.I x S
  by_cases hx : 0 < x
  · have hIci := differentiableOn_halfPlane_integral_cexp_sub measurableSet_Ici hq.integrableOn
      x (-1) (by norm_num) (fun _ (hy : x ≤ _) ↦ by linarith) fun _ (hz : _ ∈ S) ↦ by
        simpa using hz.1
    exact (matrixTwo_differentiableOn (differentiableOn_const 1)
      (((differentiableOn_cexp_x (-Complex.I) x S).const_mul Λ).div ha fun _ hz ↦ hz.2)
      hIci.neg (((hseg.const_mul Λ).const_add 1).div ha fun _ hz ↦ hz.2)).congr fun _ _ ↦ by
        rw [mftGMinus1Fun_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; rfl
  · have hseg_sub : DifferentiableOn ℂ
        (fun z ↦ ∫ y in x..0, Complex.exp (Complex.I * z * ((x : ℂ) - y)) * q y) S :=
      (hexp_pos.mul (differentiable_mftSeg hq x 0).differentiableOn).congr fun z _ ↦ by
        dsimp only [Pi.mul_apply]; rw [mftSeg_def, ← intervalIntegral.integral_const_mul]
        congr 1; ext y; exact (cexp_I_mul_mul z x y (q y)).symm
    exact (matrixTwo_differentiableOn ha (differentiableOn_const 0)
      ((ha.neg.mul hseg_sub).sub (hexp_pos.mul ((differentiableOn_mftHalfPlus hq).mono
        fun _ hz ↦ hz.1))) (ha.inv fun _ hz ↦ hz.2)).congr fun _ _ ↦ by
        rw [mftGMinus1Fun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]; rfl
/-- UHP holomorphy specialized directly to `mftGPlus1` for compactly supported `Integrable q`. -/
theorem mftGPlus1_differentiableOn_uhp_of_compactSupport {q : ℝ → ℂ} (hq : Integrable q) {R : ℝ}
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) (Λ : ℂ) (x : ℝ) :
    DifferentiableOn ℂ
      (fun z ↦ mftGPlus1 Λ z (mftIntegralsOfIntegrable q z
        (integrable_cexp_mul_of_compactSupport hq hq_supp z)) x)
      {z : ℂ | 0 < z.im ∧ 1 + Λ * mftHalfMinus q z ≠ 0} :=
  (mftGPlus1Fun_differentiableOn_uhp hq Λ x).congr fun z _ ↦
    (mftGPlus1Fun_eq_mftGPlus1 Λ z x (integrable_cexp_mul_of_compactSupport hq hq_supp z)).symm
/-- LHP holomorphy specialized directly to `mftGMinus1` for compactly supported `Integrable q`. -/
theorem mftGMinus1_differentiableOn_lhp_of_compactSupport {q : ℝ → ℂ} (hq : Integrable q) {R : ℝ}
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) (Λ : ℂ) (x : ℝ) :
    DifferentiableOn ℂ
      (fun z ↦ mftGMinus1 Λ z (mftIntegralsOfIntegrable q z
        (integrable_cexp_mul_of_compactSupport hq hq_supp z)) x)
      {z : ℂ | z.im < 0 ∧ 1 + Λ * mftHalfPlus q z ≠ 0} :=
  (mftGMinus1Fun_differentiableOn_lhp hq Λ x).congr fun z _ ↦
    (mftGMinus1Fun_eq_mftGMinus1 Λ z x (integrable_cexp_mul_of_compactSupport hq hq_supp z)).symm
private lemma norm_integral_cexp_sub_mul_le {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {a b x₀ : ℝ} (hab : a ≤ b) {z : ℂ} (hz : z ≠ 0)
    (hsign : (0 ≤ z.im ∧ b ≤ x₀) ∨ (z.im ≤ 0 ∧ x₀ ≤ a)) :
    ‖∫ y in a..b, Complex.exp (Complex.I * z * ((x₀ : ℂ) - y)) * q y‖ ≤
      (‖q b‖ + ‖q a‖ + ∫ y in a..b, ‖q' y‖) / ‖z‖ := by
  let v' : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * z * ((x₀ : ℂ) - y))
  let v : ℝ → ℂ := fun y ↦ -(Complex.I * z)⁻¹ * v' y
  have hv : ∀ y ∈ Set.uIcc a b, HasDerivAt v (v' y) y := fun y _ ↦
    ((hasDerivAt_cexp_real (((hasDerivAt_ofReal y).const_sub _).const_mul _)).const_mul
      _).congr_deriv (by dsimp [v']; field_simp [mul_ne_zero Complex.I_ne_zero hz])
  have hvc : Continuous v' := by dsimp [v']; fun_prop
  have hm (w : ℂ) {y : ℝ} (hy : y ∈ Set.uIcc a b) : ‖w * v y‖ ≤ ‖w‖ / ‖z‖ := by
    rw [Set.uIcc_of_le hab] at hy; simp only [v, v', norm_mul, norm_neg, norm_inv,
      Complex.norm_I, one_mul, Complex.norm_exp, cexp_I_sub_re, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg z))
      (Real.exp_le_one_iff.mpr (by
        rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [hy.1, hy.2]))) (norm_nonneg w)
  rw [show (∫ y in a..b, Complex.exp (Complex.I * z * ((x₀ : ℂ) - y)) * q y) =
      ∫ y in a..b, q y * v' y from by congr 1; ext y; dsimp [v']; ring,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ ↦ hq y) hv
      (hq'.intervalIntegrable a b) (hvc.intervalIntegrable a b)]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans <|
    (add_le_add (add_le_add (hm (q b) Set.right_mem_uIcc) (hm (q a) Set.left_mem_uIcc))
      ((intervalIntegral.norm_integral_le_integral_norm hab).trans
        (?_ : _ ≤ (∫ y in a..b, ‖q' y‖) / ‖z‖))).trans_eq (by ring)
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on hab ((hq'.mul (hvc.const_mul _)).norm.intervalIntegrable
    a b) ((hq'.norm.mul_const _).intervalIntegrable a b) fun y hy ↦ by
      simpa [div_eq_mul_inv] using hm (q' y) (Set.Icc_subset_uIcc hy)
/-- Every differentiable compactly supported potential `q : ℝ → ℂ` is integrable on `ℝ`. -/
theorem integrable_of_compactSupport_hasDerivAt {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0) : Integrable q := by
  refine (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -R ≤ R)).mp
    ((continuous_iff_continuousAt.mpr fun y ↦ (hq y).continuousAt).intervalIntegrable (-R)
      R)).integrable_indicator measurableSet_Icc).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Icc (-R) R; · simp [hy]
  rw [Set.indicator_of_notMem hy]; exact (hq_supp y (not_le.mp (mt abs_le.mp hy)).le).symm
private lemma norm_Iic_cexp_sub_le {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R a x x₀ : ℝ} (hR : 0 < R) (haR : a ≤ -R) (hax : a ≤ x) (hxx₀ : x ≤ x₀)
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) {z : ℂ} (hz : z ≠ 0) (hz_im : 0 ≤ z.im) :
    ‖∫ y in Set.Iic x, Complex.exp (Complex.I * z * ((x₀ : ℂ) - y)) * q y‖ ≤
      (‖q x‖ + ‖q a‖ + ∫ y in a..x, ‖q' y‖) / ‖z‖ := by
  have hf := integrable_cexp_sub_of_compactSupport
    (integrable_of_compactSupport_hasDerivAt hq hR hq_supp) hq_supp z x₀
  rw [← Set.Iic_union_Ioc_eq_Iic hax, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
    measurableSet_Ioc hf.integrableOn hf.integrableOn, setIntegral_eq_zero_of_forall_eq_zero
    fun y (hy : y ≤ a) ↦ by simp [hq_supp y (by rw [abs_of_nonpos (by linarith)]; linarith)],
    zero_add, ← intervalIntegral.integral_of_le hax]
  exact norm_integral_cexp_sub_mul_le hq hq' hax hz (Or.inl ⟨hz_im, hxx₀⟩)
private lemma norm_Ici_cexp_sub_le {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R x b x₀ : ℝ} (hR : 0 < R) (hRb : R ≤ b) (hxb : x ≤ b) (hx₀x : x₀ ≤ x)
    (hq_supp : ∀ y, R ≤ |y| → q y = 0) {z : ℂ} (hz : z ≠ 0) (hz_im : z.im ≤ 0) :
    ‖∫ y in Set.Ici x, Complex.exp (Complex.I * z * ((x₀ : ℂ) - y)) * q y‖ ≤
      (‖q b‖ + ‖q x‖ + ∫ y in x..b, ‖q' y‖) / ‖z‖ := by
  have hf := integrable_cexp_sub_of_compactSupport
    (integrable_of_compactSupport_hasDerivAt hq hR hq_supp) hq_supp z x₀
  rw [← setIntegral_congr_set (Ioi_ae_eq_Ici (a := x)), ← Set.Ioc_union_Ioi_eq_Ioi hxb,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
      hf.integrableOn, setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioi b)
    fun y (hy : b < y) ↦ by simp [hq_supp y (by rw [abs_of_nonneg (by linarith)]; linarith)],
    add_zero, ← intervalIntegral.integral_of_le hxb]
  exact norm_integral_cexp_sub_mul_le hq hq' hxb hz (Or.inr ⟨hz_im, hx₀x⟩)
private lemma norm_mftHalfMinus_le {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0)
    {z : ℂ} (hz : z ≠ 0) (hz_im : 0 ≤ z.im) :
    ‖mftHalfMinus q z‖ ≤ (‖q 0‖ + ‖q (-R)‖ + ∫ y in (-R)..0, ‖q' y‖) / ‖z‖ := by
  rw [mftHalfMinus_def]; simp_rw [cexp_neg_I_eq_sub_zero z]
  exact norm_Iic_cexp_sub_le hq hq' hR le_rfl (by linarith) le_rfl hq_supp hz hz_im
private lemma norm_mftHalfPlus_le {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0)
    {z : ℂ} (hz : z ≠ 0) (hz_im : z.im ≤ 0) :
    ‖mftHalfPlus q z‖ ≤ (‖q R‖ + ‖q 0‖ + ∫ y in (0 : ℝ)..R, ‖q' y‖) / ‖z‖ := by
  rw [mftHalfPlus_def]; simp_rw [cexp_neg_I_eq_sub_zero z]
  exact norm_Ici_cexp_sub_le hq hq' hR le_rfl hR.le le_rfl hq_supp hz hz_im
private lemma norm_cexp_I_mul_le_one {z : ℂ} {x : ℝ} (h : 0 ≤ z.im * x) :
    ‖Complex.exp (Complex.I * z * (x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using neg_nonpos.mpr h)
private lemma norm_Λ_cexp_neg_I_sector_le (Λ : ℂ) {z : ℂ} {x α : ℝ} (hz : z ≠ 0) (hα : 0 < α)
    (hb : α * ‖z‖ ≤ -(z.im * x)) :
    ‖Λ * Complex.exp (-Complex.I * z * (x : ℂ))‖ ≤ (‖Λ‖ * α⁻¹) / ‖z‖ := by
  rw [norm_mul, Complex.norm_exp, cexp_neg_I_re, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr
    (show z.im * x ≤ -(α * ‖z‖) by linarith)).trans <| (Real.exp_neg _).trans_le <|
    (inv_anti₀ (mul_pos hα (norm_pos_iff.mpr hz))
      (by linarith [Real.add_one_le_exp (α * ‖z‖)])).trans_eq (by rw [mul_inv, div_eq_mul_inv]))
    (norm_nonneg _)
private lemma matrixTwo_sub_one_norm_le_sum {a b c d : ℂ} (r₁ r₂ r₃ r₄ : ℝ) {z : ℂ}
    (hz : 0 < ‖z‖) (ha : ‖a - 1‖ ≤ r₁ / ‖z‖) (hb : ‖b‖ ≤ r₂ / ‖z‖)
    (hc : ‖c‖ ≤ r₃ / ‖z‖) (hd : ‖d - 1‖ ≤ r₄ / ‖z‖) :
    ‖Matrix.matrixTwo a b c d - 1‖ ≤ (r₁ + r₂ + r₃ + r₄) / ‖z‖ := by
  have hr {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r / ‖z‖) : 0 ≤ r := by
    have h := (norm_nonneg u).trans hu; rwa [le_div_iff₀ hz, zero_mul] at h
  have h1 := hr ha; have h2 := hr hb; have h3 := hr hc; have h4 := hr hd
  have hle {u s : ℝ} (hu : u ≤ s / ‖z‖) (hs : s ≤ r₁ + r₂ + r₃ + r₄) :=
    hu.trans (div_le_div_of_nonneg_right hs hz.le)
  rw [Matrix.norm_le_iff (div_nonneg (by linarith) hz.le)]
  simp only [Fin.forall_fin_two, Matrix.sub_apply, Matrix.one_apply, ite_true, ite_false,
    Fin.reduceEq, sub_zero, Matrix.matrixTwo_zero_zero, Matrix.matrixTwo_zero_one,
    Matrix.matrixTwo_one_zero, Matrix.matrixTwo_one_one]
  exact ⟨⟨hle ha (by linarith), hle hb (by linarith)⟩,
    ⟨hle hc (by linarith), hle hd (by linarith)⟩⟩
private lemma bigO_pair_of_bound {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {S : Set ℂ}
    (C R₀ : ℝ) (hR₀ : 0 < R₀) (hf : ∀ z ∈ S, R₀ ≤ ‖z‖ → ‖f z‖ ≤ C / ‖z‖) :
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z ∈ S, R₀ ≤ ‖z‖ → ‖f z‖ ≤ C / ‖z‖) ∧
      f =O[Filter.cocompact ℂ ⊓ Filter.principal S] (fun z : ℂ ↦ z⁻¹) :=
  ⟨⟨C, R₀, hR₀, hf⟩, Asymptotics.isBigO_iff.mpr ⟨max C 0, Filter.eventually_inf_principal.mpr <|
    Filter.Eventually.mono (isCompact_closedBall (0 : ℂ) R₀).compl_mem_cocompact fun z hz hzS ↦
      ((hf z hzS ((show R₀ < dist z 0 by simpa [Metric.mem_closedBall] using hz).le.trans_eq
        (dist_zero_right z))).trans (div_le_div_of_nonneg_right (le_max_left C 0)
        (norm_nonneg z))).trans_eq (by rw [div_eq_mul_inv, norm_inv])⟩⟩
private lemma tendsto_one_triple_of_half {H : ℂ → ℂ} {P : ℂ → Prop} {C : ℝ} (Λ : ℂ)
    (hH : ∀ z, z ≠ 0 → P z → ‖H z‖ ≤ C / ‖z‖) :
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, P z → R₀ ≤ ‖z‖ → ‖(1 + Λ * H z) - 1‖ ≤ C / ‖z‖) ∧
      (fun z : ℂ ↦ (1 + Λ * H z) - 1) =O[Filter.cocompact ℂ ⊓
        Filter.principal {z : ℂ | P z}] (fun z : ℂ ↦ z⁻¹) ∧
      Filter.Tendsto (fun z : ℂ ↦ 1 + Λ * H z)
        (Filter.cocompact ℂ ⊓ Filter.principal {z : ℂ | P z}) (𝓝 1) := by
  have ⟨hbd, hO⟩ := bigO_pair_of_bound (f := fun z : ℂ ↦ (1 + Λ * H z) - 1)
      (S := {z : ℂ | P z}) (‖Λ‖ * C) 1 one_pos fun z hzP hz1 ↦ by
    rw [add_sub_cancel_left, norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hH z (norm_pos_iff.mp (by linarith)) hzP) (norm_nonneg _)
  refine ⟨hbd, hO, ?_⟩
  simpa [add_comm] using (hO.trans_tendsto ((tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop).congr fun z ↦
      (norm_inv z).symm).mono_left inf_le_left)).add (tendsto_const_nhds (x := (1 : ℂ)))
/-- Asymptotic decay `a_+(z) = 1 + O(1/z)` on `{z | 0 ≤ z.im}` (`WhithamArxiv2.tex:227, 301`). -/
theorem mftAPlus_tendsto_one_uhp {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0) (Λ : ℂ) :
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ →
        ‖(1 + Λ * mftHalfMinus q z) - 1‖ ≤ C / ‖z‖) ∧
      (fun z : ℂ ↦ (1 + Λ * mftHalfMinus q z) - 1) =O[Filter.cocompact ℂ ⊓
        Filter.principal {z : ℂ | 0 ≤ z.im}] (fun z : ℂ ↦ z⁻¹) ∧
      Filter.Tendsto (fun z : ℂ ↦ 1 + Λ * mftHalfMinus q z)
        (Filter.cocompact ℂ ⊓ Filter.principal {z : ℂ | 0 ≤ z.im}) (𝓝 1) :=
  tendsto_one_triple_of_half Λ fun _ hz hz_im ↦ norm_mftHalfMinus_le hq hq' hR hq_supp hz hz_im
/-- Asymptotic decay `a_-(z) = 1 + O(1/z)` on `{z | z.im ≤ 0}` (`WhithamArxiv2.tex:227, 301`). -/
theorem mftAMinus_tendsto_one_lhp {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0) (Λ : ℂ) :
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, z.im ≤ 0 → R₀ ≤ ‖z‖ →
        ‖(1 + Λ * mftHalfPlus q z) - 1‖ ≤ C / ‖z‖) ∧
      (fun z : ℂ ↦ (1 + Λ * mftHalfPlus q z) - 1) =O[Filter.cocompact ℂ ⊓
        Filter.principal {z : ℂ | z.im ≤ 0}] (fun z : ℂ ↦ z⁻¹) ∧
      Filter.Tendsto (fun z : ℂ ↦ 1 + Λ * mftHalfPlus q z)
        (Filter.cocompact ℂ ⊓ Filter.principal {z : ℂ | z.im ≤ 0}) (𝓝 1) :=
  tendsto_one_triple_of_half Λ fun _ hz hz_im ↦ norm_mftHalfPlus_le hq hq' hR hq_supp hz hz_im
private lemma mul_div_norm_le {a b c : ℝ} {z : ℂ} (ha : 0 ≤ a) (hb : b ≤ c / ‖z‖) :
    a * b ≤ (a * c) / ‖z‖ := by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hb ha
private lemma norm_div_ha_le {u v : ℂ} (B : ℝ) (z : ℂ) (hu : ‖u‖ ≤ B / ‖z‖) (hv : ‖v⁻¹‖ ≤ 2) :
    ‖u / v‖ ≤ (2 * B) / ‖z‖ := by
  rw [div_eq_mul_inv, norm_mul]
  exact (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg u).trans hu)).trans_eq (by ring)
private lemma bigO_mft_matrix (S : Set ℂ) (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    {H : ℂ → ℂ} (Λ : ℂ) (C C_H : ℝ) (hH : ∀ z ∈ S, z ≠ 0 → ‖H z‖ ≤ C_H / ‖z‖)
    (hG : ∀ z ∈ S, z ≠ 0 → 0 < ‖z‖ → ‖H z‖ ≤ C_H / ‖z‖ → 1 + Λ * H z ≠ 0 →
      ‖(1 + Λ * H z)⁻¹‖ ≤ 2 → ‖1 + Λ * H z‖ ≤ 3 / 2 →
      ‖(1 + Λ * H z)⁻¹ - 1‖ ≤ (2 * ‖Λ‖ * C_H) / ‖z‖ → ‖G z - 1‖ ≤ C / ‖z‖) :
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z ∈ S, R₀ ≤ ‖z‖ → ‖G z - 1‖ ≤ C / ‖z‖) ∧
      (fun z : ℂ ↦ G z - 1) =O[Filter.cocompact ℂ ⊓ Filter.principal S] (fun z : ℂ ↦ z⁻¹) :=
  bigO_pair_of_bound C (max 1 (2 * ‖Λ‖ * C_H)) (lt_of_lt_of_le one_pos (le_max_left _ _))
    fun z hz hzR ↦ by
      have hzn : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hzR)
      have hz_ne := norm_pos_iff.mp hzn; have hhalf := hH z hz hz_ne
      have hw : ‖Λ * H z‖ ≤ 1 / 2 := (norm_mul _ _).le.trans <| (mul_le_mul_of_nonneg_left
        hhalf (norm_nonneg Λ)).trans <| by
          rw [← mul_div_assoc, div_le_iff₀ hzn]; nlinarith [(le_max_right (1 : ℝ) _).trans hzR]
      have ht := norm_add_le (1 + Λ * H z) (-(Λ * H z))
      rw [add_neg_cancel_right, norm_one, norm_neg] at ht
      have hne : 1 + Λ * H z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hinv : ‖(1 + Λ * H z)⁻¹‖ ≤ 2 := by
        rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hne)]; linarith
      refine hG z hz hz_ne hzn hhalf hne hinv
        (by linarith [norm_add_le (1 : ℂ) (Λ * H z), norm_one (α := ℂ)]) ?_
      rw [show (1 + Λ * H z)⁻¹ - 1 = -(Λ * H z) * (1 + Λ * H z)⁻¹ by field_simp [hne]; ring,
        norm_mul, norm_neg, norm_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hhalf (norm_nonneg _)) hinv (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hhalf))).trans_eq (by ring)
/-- Asymptotic decay `G_+(x; z) = 1 + O(1/z)` on `{z : ℂ | 0 ≤ z.im}` for `x > 0`
(`WhithamArxiv2.tex:227, 301`). -/
theorem mftGPlus1_asymptotics_pos_x {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0)
    (Λ : ℂ) {x : ℝ} (hx : 0 < x) :
    let hq_int := integrable_of_compactSupport_hasDerivAt hq hR hq_supp
    let G := fun z : ℂ ↦ mftGPlus1 Λ z (mftIntegralsOfIntegrable q z
      (integrable_cexp_mul_of_compactSupport hq_int hq_supp z)) x
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, 0 ≤ z.im → R₀ ≤ ‖z‖ → ‖G z - 1‖ ≤ C / ‖z‖) ∧
      (fun z : ℂ ↦ G z - 1) =O[Filter.cocompact ℂ ⊓
        Filter.principal {z : ℂ | 0 ≤ z.im}] (fun z : ℂ ↦ z⁻¹) := by
  intro hq_int G
  set C_H : ℝ := ‖q 0‖ + ‖q (-R)‖ + ∫ y in (-R)..0, ‖q' y‖
  set C_seg : ℝ := ‖q x‖ + ‖q 0‖ + ∫ y in (0 : ℝ)..x, ‖q' y‖
  refine bigO_mft_matrix {z : ℂ | 0 ≤ z.im} G Λ (0 + 0 + (C_seg + 2 * C_H) + 0) C_H
    (fun _ hz_im hz ↦ norm_mftHalfMinus_le hq hq' hR hq_supp hz hz_im)
    fun z hz_im hz_ne hzn hhalf ha_ne ha_inv _ _ ↦ ?_
  set hqz := integrable_cexp_mul_of_compactSupport hq_int hq_supp z
  dsimp [G]; rw [mftGPlus1_of_pos hx]
  refine matrixTwo_sub_one_norm_le_sum 0 0 (C_seg + 2 * C_H) 0 hzn (by simp) (by simp)
    ?_ (by simp)
  by_cases hΛ : Λ = 0
  · simpa [hΛ] using div_nonneg (add_nonneg (add_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hx.le fun _ _ ↦ norm_nonneg _)) (mul_nonneg zero_le_two
        (add_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
          norm_nonneg _)))) hzn.le
  rw [show mftAPlus Λ (mftIntegralsOfIntegrable q z hqz) = 1 + Λ * mftHalfMinus q z from rfl,
    show Complex.exp (Complex.I * z * (x : ℂ)) / Λ * (1 + Λ * (mftIntegralsOfIntegrable q z
      hqz).seg 0 x - (1 + Λ * mftHalfMinus q z)⁻¹) = (∫ y in (0 : ℝ)..x, Complex.exp
      (Complex.I * z * ((x : ℂ) - y)) * q y) + Complex.exp (Complex.I * z * (x : ℂ)) *
      mftHalfMinus q z / (1 + Λ * mftHalfMinus q z) by
      rw [← cexp_I_mul_seg_zero z x hqz]; field_simp [hΛ, ha_ne]; ring]
  exact (norm_add_le _ _).trans ((add_le_add (norm_integral_cexp_sub_mul_le hq hq' hx.le hz_ne
    (Or.inl ⟨hz_im, le_rfl⟩)) (norm_div_ha_le C_H z ((norm_mul
      (Complex.exp (Complex.I * z * (x : ℂ))) (mftHalfMinus q z)).le.trans ((mul_le_mul
        (norm_cexp_I_mul_le_one (mul_nonneg hz_im hx.le)) hhalf (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))) ha_inv)).trans_eq (by rw [← add_div]))
/-- Asymptotic decay `G_+(x; z) = 1 + O(1/z)` on every non-tangential UHP sector
`{z : ℂ | 0 < z.im ∧ c * ‖z‖ ≤ z.im}` (`0 < c`) for `x < 0` (`WhithamArxiv2.tex:227, 301`). -/
theorem mftGPlus1_asymptotics_neg_x_sector {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0)
    (Λ : ℂ) {x c : ℝ} (hx : x < 0) (hc : 0 < c) :
    let hq_int := integrable_of_compactSupport_hasDerivAt hq hR hq_supp
    let S : Set ℂ := {z : ℂ | 0 < z.im ∧ c * ‖z‖ ≤ z.im}
    let G := fun z : ℂ ↦ mftGPlus1 Λ z (mftIntegralsOfIntegrable q z
      (integrable_cexp_mul_of_compactSupport hq_int hq_supp z)) x
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z ∈ S, R₀ ≤ ‖z‖ → ‖G z - 1‖ ≤ C / ‖z‖) ∧
      (fun z : ℂ ↦ G z - 1) =O[Filter.cocompact ℂ ⊓ Filter.principal S] (fun z : ℂ ↦ z⁻¹) := by
  intro hq_int S G
  set aL : ℝ := min (-R) x; set C_H : ℝ := ‖q 0‖ + ‖q (-R)‖ + ∫ y in (-R)..0, ‖q' y‖
  set C_L : ℝ := ‖q x‖ + ‖q aL‖ + ∫ y in aL..x, ‖q' y‖
  set C_seg0 : ℝ := ‖q 0‖ + ‖q x‖ + ∫ y in x..0, ‖q' y‖
  refine bigO_mft_matrix S G Λ (2 * ‖Λ‖ * C_H + ‖Λ‖ * (c * (-x))⁻¹ + 2 * C_L + ‖Λ‖ * C_seg0) C_H
    (fun _ hz hne ↦ norm_mftHalfMinus_le hq hq' hR hq_supp hne hz.1.le)
    fun z ⟨hz_pos, hz_sec⟩ hz_ne hzn _ _ ha_inv _ ha_sub ↦ ?_
  set hqz := integrable_cexp_mul_of_compactSupport hq_int hq_supp z
  dsimp [G]; rw [mftGPlus1_of_nonpos hx.le,
    show mftAPlus Λ (mftIntegralsOfIntegrable q z hqz) = 1 + Λ * mftHalfMinus q z from rfl]
  refine matrixTwo_sub_one_norm_le_sum (2 * ‖Λ‖ * C_H) (‖Λ‖ * (c * (-x))⁻¹) (2 * C_L)
    (‖Λ‖ * C_seg0) hzn ha_sub ?_ ?_ ?_
  · rw [neg_mul, norm_neg]
    exact norm_Λ_cexp_neg_I_sector_le Λ hz_ne (mul_pos hc (neg_pos.mpr hx)) (by nlinarith)
  · rw [cexp_I_mul_negInfTo z hx.le hqz]
    exact norm_div_ha_le C_L z (norm_Iic_cexp_sub_le hq hq' hR (min_le_left _ _)
      (min_le_right _ _) le_rfl hq_supp hz_ne hz_pos.le) ha_inv
  · rw [show (1 - Λ * (mftIntegralsOfIntegrable q z hqz).seg 0 x) - 1 = Λ * ∫ y in x..0,
        Complex.exp (Complex.I * z * ((0 : ℂ) - y)) * q y by
      dsimp [mftIntegralsOfIntegrable]; rw [intervalIntegral.integral_symm x 0]
      simp_rw [cexp_neg_I_eq_sub_zero z]; ring, norm_mul]
    exact mul_div_norm_le (norm_nonneg _)
      (norm_integral_cexp_sub_mul_le hq hq' hx.le hz_ne (Or.inl ⟨hz_pos.le, le_rfl⟩))
/-- Asymptotic decay `G_-(x; z) = 1 + O(1/z)` on `{z : ℂ | z.im ≤ 0}` for `x < 0`
(`WhithamArxiv2.tex:227, 301`). -/
theorem mftGMinus1_asymptotics_neg_x {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0)
    (Λ : ℂ) {x : ℝ} (hx : x < 0) :
    let hq_int := integrable_of_compactSupport_hasDerivAt hq hR hq_supp
    let G := fun z : ℂ ↦ mftGMinus1 Λ z (mftIntegralsOfIntegrable q z
      (integrable_cexp_mul_of_compactSupport hq_int hq_supp z)) x
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, z.im ≤ 0 → R₀ ≤ ‖z‖ → ‖G z - 1‖ ≤ C / ‖z‖) ∧
      (fun z : ℂ ↦ G z - 1) =O[Filter.cocompact ℂ ⊓
        Filter.principal {z : ℂ | z.im ≤ 0}] (fun z : ℂ ↦ z⁻¹) := by
  intro hq_int G
  set C_H : ℝ := ‖q R‖ + ‖q 0‖ + ∫ y in (0 : ℝ)..R, ‖q' y‖
  set C_seg : ℝ := ‖q 0‖ + ‖q x‖ + ∫ y in x..0, ‖q' y‖
  refine bigO_mft_matrix {z : ℂ | z.im ≤ 0} G Λ
    (‖Λ‖ * C_H + 0 + ((3 / 2) * C_seg + C_H) + 2 * ‖Λ‖ * C_H) C_H
    (fun _ hz_im hz ↦ norm_mftHalfPlus_le hq hq' hR hq_supp hz hz_im)
    fun z hz_im hz_ne hzn hhalf _ _ ha_up ha_sub ↦ ?_
  set hqz := integrable_cexp_mul_of_compactSupport hq_int hq_supp z
  dsimp [G]; rw [mftGMinus1_of_nonpos hx.le,
    show mftAMinus Λ (mftIntegralsOfIntegrable q z hqz) = 1 + Λ * mftHalfPlus q z from rfl]
  refine matrixTwo_sub_one_norm_le_sum (‖Λ‖ * C_H) 0 ((3 / 2) * C_seg + C_H) (2 * ‖Λ‖ * C_H)
    hzn (by rw [add_sub_cancel_left, norm_mul]; exact mul_div_norm_le (norm_nonneg _) hhalf)
    (by simp) ?_ ha_sub
  rw [mftGMinus1_neg_entry_eq Λ z x hqz]
  refine ((norm_sub_le _ _).trans_eq (by simp only [norm_mul, norm_neg])).trans <|
    (add_le_add (mul_le_mul ha_up (norm_integral_cexp_sub_mul_le hq hq' hx.le hz_ne
      (Or.inr ⟨hz_im, le_rfl⟩)) (norm_nonneg _) (by positivity))
      (mul_le_mul (norm_cexp_I_mul_le_one (mul_nonneg_of_nonpos_of_nonpos hz_im hx.le))
        hhalf (norm_nonneg _) zero_le_one)).trans_eq (by ring)
/-- Asymptotic decay `G_-(x; z) = 1 + O(1/z)` on every non-tangential LHP sector
`{z : ℂ | z.im < 0 ∧ c * ‖z‖ ≤ -z.im}` (`0 < c`) for `x > 0` (`WhithamArxiv2.tex:227, 301`). -/
theorem mftGMinus1_asymptotics_pos_x_sector {q q' : ℝ → ℂ} (hq : ∀ y, HasDerivAt q (q' y) y)
    (hq' : Continuous q') {R : ℝ} (hR : 0 < R) (hq_supp : ∀ y, R ≤ |y| → q y = 0)
    (Λ : ℂ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    let hq_int := integrable_of_compactSupport_hasDerivAt hq hR hq_supp
    let S : Set ℂ := {z : ℂ | z.im < 0 ∧ c * ‖z‖ ≤ -z.im}
    let G := fun z : ℂ ↦ mftGMinus1 Λ z (mftIntegralsOfIntegrable q z
      (integrable_cexp_mul_of_compactSupport hq_int hq_supp z)) x
    (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ z ∈ S, R₀ ≤ ‖z‖ → ‖G z - 1‖ ≤ C / ‖z‖) ∧
      (fun z : ℂ ↦ G z - 1) =O[Filter.cocompact ℂ ⊓ Filter.principal S] (fun z : ℂ ↦ z⁻¹) := by
  intro hq_int S G
  set bR : ℝ := max R x; set C_H : ℝ := ‖q R‖ + ‖q 0‖ + ∫ y in (0 : ℝ)..R, ‖q' y‖
  set C_R : ℝ := ‖q bR‖ + ‖q x‖ + ∫ y in x..bR, ‖q' y‖
  refine bigO_mft_matrix S G Λ (0 + 2 * (‖Λ‖ * (c * x)⁻¹) + C_R + 2 * (‖Λ‖ * C_R)) C_H
    (fun _ hz hne ↦ norm_mftHalfPlus_le hq hq' hR hq_supp hne hz.1.le)
    fun z ⟨hz_neg, hz_sec⟩ hz_ne hzn _ ha_ne ha_inv _ _ ↦ ?_
  set hqz := integrable_cexp_mul_of_compactSupport hq_int hq_supp z
  set I := mftIntegralsOfIntegrable q z hqz
  dsimp [G]; rw [mftGMinus1_of_pos hx, show mftAMinus Λ I = 1 + Λ * mftHalfPlus q z from rfl]
  refine matrixTwo_sub_one_norm_le_sum 0 (2 * (‖Λ‖ * (c * x)⁻¹)) C_R (2 * (‖Λ‖ * C_R)) hzn
    (by simp) (norm_div_ha_le _ z (norm_Λ_cexp_neg_I_sector_le Λ hz_ne (mul_pos hc hx)
      (by nlinarith)) ha_inv) ?_ ?_
  · rw [neg_mul, norm_neg, cexp_I_mul_toPosInf z hx.le hqz]
    exact norm_Ici_cexp_sub_le hq hq' hR (le_max_left _ _) (le_max_right _ _) le_rfl hq_supp
      hz_ne hz_neg.le
  rw [show (1 + Λ * I.seg 0 x) / (1 + Λ * mftHalfPlus q z) - 1 = (-Λ * I.toPosInf x) /
      (1 + Λ * mftHalfPlus q z) by
    rw [MFTIntervalIntegrals.toPosInf_def, show I.zeroPosInf = mftHalfPlus q z from rfl]
    field_simp [ha_ne]; ring]
  refine norm_div_ha_le (‖Λ‖ * C_R) z ?_ ha_inv
  rw [norm_mul, norm_neg]; refine mul_div_norm_le (norm_nonneg _) ?_
  dsimp [I, mftIntegralsOfIntegrable, MFTIntervalIntegrals.toPosInf]
  rw [setIntegral_Ici_zero_sub_interval hqz hx.le]; simp_rw [cexp_neg_I_eq_sub_zero z]
  exact norm_Ici_cexp_sub_le hq hq' hR (le_max_left _ _) (le_max_right _ _) hx.le hq_supp
    hz_ne hz_neg.le

end AnalyticityAndAsymptotics

end Papers.arxiv_2307_09030
