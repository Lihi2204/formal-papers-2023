module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.PolynomialControl
public import Papers.arxiv_2307_02059.Wigner
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Squeezing Noise Decoupling, Log-Coordinate Fourier-Laplace, and Mellin Transform

Squeezing-noise decoupling protocols and log-coordinate / Mellin phase-space representations for
`arXiv:2307.02059v1` (Sec. 2.3 and Sec. 4.1), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Bogoliubov mode check** (`sec:frame`, `main.tex:158–161`, Eq. `(17)`): `bogoliubovMode`,
  `bogoliubov_commutator` (`[ĉ, ĉ†] = (t - r) · 1`), and `bogoliubov_sq_diff_eq` (cross term
  `2 i sin(2θ) √(tr) (â â† + â† â)`).
* **Quarter-turn squeezing protocol** (`sec:squeezing-noise-real`, `main.tex:472–507`,
  Eqs. `(64)–(69)`): `squeezeProtocolA`, `squeezeM`, `squeezeN`,
  `seqInterleaved_squeezeProtocolA_complex`, `seqInterleaved_squeezeProtocolA_real`, even constant
  cancellation, and Cesàro decoupling.
* **Log-coordinate / Mellin phase transforms** (`sec:squeezing-noise-real`, `main.tex:511–531`,
  Eqs. `(70)–(73)`): `logCoordMap`, `wignerOp_realSqueezeChannel_logCoord`, guarded Mellin dilation
  identities (`mellin_dilate`, `mellin_dilate_pure_imag`, `mellin_realSqueeze_phase_general`,
  `mellin_realSqueeze_phase`), and guarded 2D log-coordinate Fourier–Laplace covariance
  (`logCoordFourier`, `logCoordFourier_realSqueezeChannel`,
  `logCoordFourier_realSqueezeChannel_unit_weight`).

## Formalization Notes

* Sec. 2.3 (`main.tex:158–161`, Eq. `(17)`) assumes `t + r = 1` for
  `ĉ(z) = (√t â + √r â†) e^{iθ}`, whereas `[ĉ, ĉ†] = 1` requires `t - r = 1`
  (`bogoliubov_commutator_eq_id_iff`), and `ĉ² - (ĉ†)²` carries an extra
  `2 i sin(2θ) √(tr) (â â† + â† â)` term (`bogoliubov_sq_diff_eq`).
* Sec. 4.1 (`main.tex:480–496`, Eqs. `(66)–(67)`) indexes parity on `n` instead of `k` and writes
  `2 ≤ k ≤ n - 1`; `squeezeProtocolA`, `squeezeM`, and `squeezeN` use `k.val` parity across
  `Fin (n + 1)`.
* Sec. 4.1 (`main.tex:511–513`, Eq. `(70)`) repeats the reversed `(e^{-Γ} x, e^Γ p)` convention
  of Sec. 2.3 (`main.tex:153`, Eq. `(16)`), and `main.tex:515–517` Eq. `(71)` claims an additive
  convolution `(2π)⁻¹ [f_n ∗ W_ρ]` that cannot exist for `Γ ≠ 0`
  (`erratum_eq516_no_additive_conv_kernel`). Faithfully, `(e^Γ x, e^{-Γ} p)` translates log
  coordinates `(u, v)` to `(u + Γ, v - Γ)`, multiplies `mellin_realSqueeze_phase` by
  `e^{i (t - r) Γ}` under `MellinConvergent` guards, and multiplies `logCoordFourier` by
  `e^{(w₂ - w₁) Γ}` (`e^{i (t - r) Γ}` at `w₁ = 1 + i r, w₂ = 1 + i t`) under `Integrable`
  guards.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap SchwartzMap TauCeti
open Compat
open scoped ENNReal InnerProductSpace Real

/-! ### Section 1: Bogoliubov mode check (`main.tex:158–161`, Eq. `(17)`) -/

section BogoliubovCheck

/-- Bogoliubov-transformed mode `ĉ(t, r, θ) = e^{iθ} (√t â + √r â†)` on `𝓢(ℝ, ℂ)`
(Sec. 2.3, `main.tex:161`, Eq. `(17)`). -/
def bogoliubovMode (t r θ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  Complex.exp (Complex.I * (θ : ℂ)) •
    ((Real.sqrt t : ℂ) • annihilateOp + (Real.sqrt r : ℂ) • createOp)

theorem bogoliubovMode_def (t r θ : ℝ) :
    bogoliubovMode t r θ = Complex.exp (Complex.I * (θ : ℂ)) •
      ((Real.sqrt t : ℂ) • annihilateOp + (Real.sqrt r : ℂ) • createOp) :=
  bogoliubovMode.eq_1 t r θ

@[simp]
theorem bogoliubovMode_apply (t r θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    bogoliubovMode t r θ ψ = Complex.exp (Complex.I * (θ : ℂ)) •
      ((Real.sqrt t : ℂ) • annihilateOp ψ + (Real.sqrt r : ℂ) • createOp ψ) := by
  rw [bogoliubovMode_def]; simp

/-- Formal adjoint Bogoliubov mode `ĉ†(t, r, θ) = e^{-iθ} (√t â† + √r â)` on `𝓢(ℝ, ℂ)`
(Sec. 2.3, `main.tex:161`, Eq. `(17)`). -/
def bogoliubovAdjointMode (t r θ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  Complex.exp (-Complex.I * (θ : ℂ)) •
    ((Real.sqrt t : ℂ) • createOp + (Real.sqrt r : ℂ) • annihilateOp)

theorem bogoliubovAdjointMode_def (t r θ : ℝ) :
    bogoliubovAdjointMode t r θ = Complex.exp (-Complex.I * (θ : ℂ)) •
      ((Real.sqrt t : ℂ) • createOp + (Real.sqrt r : ℂ) • annihilateOp) :=
  bogoliubovAdjointMode.eq_1 t r θ

@[simp]
theorem bogoliubovAdjointMode_apply (t r θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    bogoliubovAdjointMode t r θ ψ = Complex.exp (-Complex.I * (θ : ℂ)) •
      ((Real.sqrt t : ℂ) • createOp ψ + (Real.sqrt r : ℂ) • annihilateOp ψ) := by
  rw [bogoliubovAdjointMode_def]; simp

private lemma hermiteFunction_zero_zero_ne_zero : TauCeti.hermiteFunction 0 0 ≠ 0 := by
  rw [TauCeti.hermiteFunction_zero 0]; positivity

private lemma bogoliubov_comm_alg {e₁ e₂ st sr t r u₁ u₂ u₃ u₄ : ℂ}
    (he : e₁ * e₂ = 1) (ht : st * st = t) (hr : sr * sr = r) :
    e₂ * (st * (e₁ * (st * u₁ + sr * u₃)) + sr * (e₁ * (st * u₂ + sr * u₄))) -
      e₁ * (st * (e₂ * (st * u₄ + sr * u₂)) + sr * (e₂ * (st * u₃ + sr * u₁))) =
      (t - r) * (u₁ - u₄) := by
  calc _ = (e₁ * e₂) * ((st * st) * u₁ - (st * st) * u₄ + (sr * sr) * u₄ - (sr * sr) * u₁) := by
        ring
    _ = (t - r) * (u₁ - u₄) := by rw [he, ht, hr]; ring

/-- Bogoliubov commutator identity `[ĉ, ĉ†] = (t - r) · 1` on `𝓢(ℝ, ℂ)` for `0 ≤ t`, `0 ≤ r`. -/
theorem bogoliubov_commutator {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (θ : ℝ) :
    (bogoliubovMode t r θ).comp (bogoliubovAdjointMode t r θ) -
      (bogoliubovAdjointMode t r θ).comp (bogoliubovMode t r θ) =
      ((t - r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  have hsqt : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  have hsqr : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
      Complex.exp_zero]
  ext ψ x
  have hccr := DFunLike.congr_fun (DFunLike.congr_fun annihilateOp_createOp_commutator ψ) x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    smul_eq_mul, bogoliubovMode_apply, bogoliubovAdjointMode_apply, map_smul, map_add,
    add_apply] at hccr ⊢
  rw [bogoliubov_comm_alg hexp hsqt hsqr, hccr, Complex.ofReal_sub]

/-- Canonical commutation `[ĉ, ĉ†] = 1` holds if and only if `t - r = 1` (not `t + r = 1`). -/
theorem bogoliubov_commutator_eq_id_iff {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (θ : ℝ) :
    ((bogoliubovMode t r θ).comp (bogoliubovAdjointMode t r θ) -
      (bogoliubovAdjointMode t r θ).comp (bogoliubovMode t r θ) =
        ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ↔ t - r = 1 := by
  rw [bogoliubov_commutator ht hr θ]
  constructor
  · intro h
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun h (hermiteSchwartzℂ 0)) 0
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      hermiteSchwartzℂ_apply] at h0
    have h1 : (((t - r : ℝ) : ℂ) - 1) * (TauCeti.hermiteFunction 0 0 : ℂ) = 0 := by
      linear_combination h0
    exact Complex.ofReal_eq_one.mp (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
      (Complex.ofReal_ne_zero.mpr hermiteFunction_zero_zero_ne_zero)))
  · intro h; rw [h, Complex.ofReal_one, one_smul]

/-- Normalization `t + r = 1` with `r > 0` violates `[ĉ, ĉ†] = 1`. -/
theorem bogoliubov_commutator_ne_id_of_add_eq_one {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hsum : t + r = 1) (θ : ℝ) :
    (bogoliubovMode t r θ).comp (bogoliubovAdjointMode t r θ) -
      (bogoliubovAdjointMode t r θ).comp (bogoliubovMode t r θ) ≠
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rw [ne_eq, bogoliubov_commutator_eq_id_iff ht hr.le θ]; linarith

private lemma bogoliubov_sq_alg {e₁ e₂ e₁₂ e₂₂ st sr t r str u₁ u₂ u₃ u₄ : ℂ}
    (he1 : e₁ * e₁ = e₁₂) (he2 : e₂ * e₂ = e₂₂)
    (ht : st * st = t) (hr : sr * sr = r) (htr : st * sr = str) :
    e₁ * (st * (e₁ * (st * u₁ + sr * u₂)) + sr * (e₁ * (st * u₄ + sr * u₃))) -
      e₂ * (st * (e₂ * (st * u₃ + sr * u₄)) + sr * (e₂ * (st * u₂ + sr * u₁))) =
      (t * e₁₂ - r * e₂₂) * u₁ + (r * e₁₂ - t * e₂₂) * u₃ +
        ((e₁₂ - e₂₂) * str) * (u₂ + u₄) := by
  calc _ = (e₁ * e₁) * ((st * st) * u₁ + (sr * sr) * u₃ + (st * sr) * (u₂ + u₄)) -
        (e₂ * e₂) * ((st * st) * u₃ + (sr * sr) * u₁ + (st * sr) * (u₂ + u₄)) := by ring
    _ = _ := by rw [he1, he2, ht, hr, htr]; ring

/-- Explicit algebraic expansion of `ĉ² - (ĉ†)²`, exhibiting the `(â â† + â† â)` cross term
with coefficient `2i sin(2θ) √(tr)`. -/
theorem bogoliubov_sq_diff_eq {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (θ : ℝ) :
    (bogoliubovMode t r θ).comp (bogoliubovMode t r θ) -
      (bogoliubovAdjointMode t r θ).comp (bogoliubovAdjointMode t r θ) =
      ((t : ℂ) * Complex.exp (2 * Complex.I * (θ : ℂ)) -
          (r : ℂ) * Complex.exp (-2 * Complex.I * (θ : ℂ))) •
        annihilateOp.comp annihilateOp +
      ((r : ℂ) * Complex.exp (2 * Complex.I * (θ : ℂ)) -
          (t : ℂ) * Complex.exp (-2 * Complex.I * (θ : ℂ))) •
        createOp.comp createOp +
      (2 * Complex.I * (Real.sin (2 * θ) : ℂ) * (Real.sqrt (t * r) : ℂ)) •
        (annihilateOp.comp createOp + createOp.comp annihilateOp) := by
  have hsqt : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  have hsqr : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  have hsqrt_tr : (Real.sqrt t : ℂ) * (Real.sqrt r : ℂ) = (Real.sqrt (t * r) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul ht]
  have hexp2 : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  have hexp2n : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) =
      Complex.exp (-2 * Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  have hsin : Complex.exp (2 * Complex.I * (θ : ℂ)) - Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      2 * Complex.I * (Real.sin (2 * θ) : ℂ) := by
    rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -2 * Complex.I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, show (-2 * θ : ℝ) = -(2 * θ) by ring,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  ext ψ x
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    bogoliubovMode_apply, bogoliubovAdjointMode_apply, map_smul, map_add]
  rw [bogoliubov_sq_alg hexp2 hexp2n hsqt hsqr hsqrt_tr, hsin]; ring

/-- Non-vanishing witness for the cross-term `(â â† + â† â)` on the vacuum state `|0⟩`. -/
theorem bogoliubov_cross_term_vacuum_ne_zero {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    {θ : ℝ} (hsin : Real.sin (2 * θ) ≠ 0) :
    (2 * Complex.I * (Real.sin (2 * θ) : ℂ) * (Real.sqrt (t * r) : ℂ)) •
      (annihilateOp.comp createOp + createOp.comp annihilateOp) (hermiteSchwartzℂ 0) ≠ 0 := by
  have h0 : (annihilateOp.comp createOp + createOp.comp annihilateOp) (hermiteSchwartzℂ 0) =
      hermiteSchwartzℂ 0 := by simp [ContinuousLinearMap.comp_apply]
  rw [h0]
  intro hzero
  have h0_val := DFunLike.congr_fun hzero 0
  simp only [smul_apply, smul_eq_mul, zero_apply, hermiteSchwartzℂ_apply] at h0_val
  have hcoeff : (2 * Complex.I * (Real.sin (2 * θ) : ℂ) * (Real.sqrt (t * r) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsin))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos ht hr)).ne')
  exact hermiteFunction_zero_zero_ne_zero
    (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0_val).resolve_left hcoeff))

end BogoliubovCheck

/-! ### Section 2: Squeezing decoupling (`main.tex:472–507`, Eqs. `(64)–(69)`) -/

section SqueezeProtocol

/-- Alternating `±π/2` phase-rotation intervention protocol `𝒜_k` for squeezing noise
(repaired Sec. 4.1, `main.tex:480–485`, Eq. `(66)`): `rotChannel (π/2)` at `k = 0` (`n > 0`),
`rotChannel (-π/2)` at odd intermediate `k`, `rotChannel (π/2)` at even intermediate `k`, and
`rotChannel (-π/2)` (odd `n`) or `id` (even `n`) at `k = n`. -/
def squeezeProtocolA (n : ℕ) (k : Fin (n + 1)) :
    TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  if k.val = 0 then
    if n = 0 then ContinuousLinearMap.id ℂ _ else rotChannel (Real.pi / 2)
  else if k.val = n then
    if Odd n then rotChannel (-(Real.pi / 2)) else ContinuousLinearMap.id ℂ _
  else if Odd k.val then rotChannel (-(Real.pi / 2)) else rotChannel (Real.pi / 2)

theorem squeezeProtocolA_def (n : ℕ) (k : Fin (n + 1)) :
    squeezeProtocolA n k =
      if k.val = 0 then
        if n = 0 then ContinuousLinearMap.id ℂ _ else rotChannel (Real.pi / 2)
      else if k.val = n then
        if Odd n then rotChannel (-(Real.pi / 2)) else ContinuousLinearMap.id ℂ _
      else if Odd k.val then rotChannel (-(Real.pi / 2)) else rotChannel (Real.pi / 2) :=
  squeezeProtocolA.eq_1 n k

/-- Left splitting factor `ℳ_k` for `squeezeProtocolA` (`main.tex:487–495`, Eq. `(67)`). -/
def squeezeM (n : ℕ) (k : Fin (n + 1)) :
    TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  if k.val < n then
    if Even k.val then rotChannel (Real.pi / 2) else ContinuousLinearMap.id ℂ _
  else ContinuousLinearMap.id ℂ _

theorem squeezeM_def (n : ℕ) (k : Fin (n + 1)) :
    squeezeM n k =
      if k.val < n then
        if Even k.val then rotChannel (Real.pi / 2) else ContinuousLinearMap.id ℂ _
      else ContinuousLinearMap.id ℂ _ :=
  squeezeM.eq_1 n k

/-- Right splitting factor `𝒩_k` for `squeezeProtocolA` (`main.tex:487–495`, Eq. `(67)`). -/
def squeezeN (n : ℕ) (k : Fin (n + 1)) :
    TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  if k.val = 0 then ContinuousLinearMap.id ℂ _
  else if Odd k.val then rotChannel (-(Real.pi / 2)) else ContinuousLinearMap.id ℂ _

theorem squeezeN_def (n : ℕ) (k : Fin (n + 1)) :
    squeezeN n k =
      if k.val = 0 then ContinuousLinearMap.id ℂ _
      else if Odd k.val then rotChannel (-(Real.pi / 2)) else ContinuousLinearMap.id ℂ _ :=
  squeezeN.eq_1 n k

theorem squeezeN_zero (n : ℕ) :
    squeezeN n 0 = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  simp [squeezeN_def]

theorem squeezeM_last (n : ℕ) :
    squeezeM n (Fin.last n) = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  simp [squeezeM_def]

theorem squeezeM_comp_squeezeN (n : ℕ) (k : Fin (n + 1)) :
    (squeezeM n k).comp (squeezeN n k) = squeezeProtocolA n k := by
  rw [squeezeM_def, squeezeN_def, squeezeProtocolA_def]
  by_cases hk0 : k.val = 0
  · by_cases hn0 : n = 0
    · simp [hk0, hn0]
    · simp [hk0, hn0, Nat.pos_of_ne_zero hn0]
  · by_cases hkn : k.val = n
    · have hlt : ¬ k.val < n := by omega
      have hn0 : n ≠ 0 := by omega
      rcases Nat.even_or_odd n with hev | hodd
      · simp [hkn, hn0, Nat.not_odd_iff_even.mpr hev]
      · simp [hkn, hn0, hodd]
    · have hlt : k.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkn
      rcases Nat.even_or_odd k.val with hev | hodd
      · simp [hk0, hkn, hlt, hev, Nat.not_odd_iff_even.mpr hev]
      · simp [hk0, hkn, hlt, hodd, Nat.not_even_iff_odd.mpr hodd]

theorem isTraceClassCPTP_squeezeProtocolA (n : ℕ) (k : Fin (n + 1)) :
    IsTraceClassCPTP (squeezeProtocolA n k) := by
  rw [squeezeProtocolA_def]
  split_ifs
  · exact TauCeti.isTraceClassCPTP_id
  · exact isTraceClassCPTP_rotChannel _
  · exact isTraceClassCPTP_rotChannel _
  · exact TauCeti.isTraceClassCPTP_id
  · exact isTraceClassCPTP_rotChannel _
  · exact isTraceClassCPTP_rotChannel _

/-- Exact complex squeezing alternating reduction (Sec. 4.1, `main.tex:500`, Eq. `(68)`):
interleaving `complexSqueezeChannel (z k)` with `squeezeProtocolA n` yields sequential composition
of `complexSqueezeChannel (((-1 : ℝ) ^ (k.val + 1) : ℂ) * z k)`. -/
theorem seqInterleaved_squeezeProtocolA_complex (n : ℕ) (z : Fin n → ℂ) :
    seqInterleaved (squeezeProtocolA n) (fun k ↦ complexSqueezeChannel (z k)) =
      seqCompose (fun k ↦ complexSqueezeChannel ((((-1 : ℝ) ^ (k.val + 1) : ℝ) : ℂ) * z k)) := by
  have h := seqInterleaved_split (squeezeProtocolA n) (squeezeM n) (squeezeN n)
    (fun k ↦ complexSqueezeChannel (z k)) (fun k ↦ (squeezeM_comp_squeezeN n k).symm)
    (squeezeN_zero n) (squeezeM_last n)
  rw [h]; congr 1; funext k
  rw [squeezeM_def, squeezeN_def]
  simp only [Fin.val_castSucc, Fin.val_succ, k.isLt, ↓reduceIte, Nat.succ_ne_zero]
  rcases Nat.even_or_odd k.val with hev | hodd
  · have hodd_s : Odd (k.val + 1) := hev.add_one
    simp only [hev, ↓reduceIte, hodd_s, hodd_s.neg_one_pow, Complex.ofReal_neg,
      Complex.ofReal_one, neg_mul, one_mul]
    exact rotHalf_complexSqueezeChannel_conj (z k)
  · have hev_s : Even (k.val + 1) := hodd.add_one
    simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, Nat.not_odd_iff_even.mpr hev_s,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hev_s.neg_one_pow,
      Complex.ofReal_one, one_mul]

theorem seqCompose_realSqueezeChannel (n : ℕ) (γ : Fin n → ℝ) :
    seqCompose (fun k ↦ realSqueezeChannel (γ k)) = realSqueezeChannel (∑ k : Fin n, γ k) := by
  induction n with
  | zero => simp
  | succ m ih => rw [seqCompose_succ, ih, realSqueezeChannel_add, Fin.sum_univ_castSucc, add_comm]

/-- Real squeezing alternating sum identity (Sec. 4.1, `main.tex:506`, Eq. `(69)`). -/
theorem seqInterleaved_squeezeProtocolA_real (n : ℕ) (γ : Fin n → ℝ) :
    seqInterleaved (squeezeProtocolA n) (fun k ↦ realSqueezeChannel (γ k)) =
      realSqueezeChannel (∑ k : Fin n, (-1 : ℝ) ^ (k.val + 1) * γ k) := by
  have heq : (fun k : Fin n ↦ realSqueezeChannel (γ k)) =
      fun k ↦ complexSqueezeChannel (γ k : ℂ) := by
    funext k; exact (complexSqueezeChannel_ofReal (γ k)).symm
  rw [heq, seqInterleaved_squeezeProtocolA_complex]
  have heq2 : (fun k : Fin n ↦ complexSqueezeChannel ((((-1 : ℝ) ^ (k.val + 1) : ℝ) : ℂ) * γ k)) =
      fun k ↦ realSqueezeChannel ((-1 : ℝ) ^ (k.val + 1) * γ k) := by
    funext k; rw [← Complex.ofReal_mul, complexSqueezeChannel_ofReal]
  rw [heq2, seqCompose_realSqueezeChannel]

private lemma sum_range_two_mul_alt_sign (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ (k + 1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, zero_add, Odd.neg_one_pow ⟨m, by ring⟩, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      Even.neg_one_pow ⟨m + 1, by ring⟩]
    ring

/-- For constant real squeezing `γ₀` and even `n`, the interleaved protocol cancels to `id`. -/
theorem seqInterleaved_squeezeProtocolA_const_even {n : ℕ} (hn : Even n) (γ₀ : ℝ) :
    seqInterleaved (squeezeProtocolA n) (fun _ : Fin n ↦ realSqueezeChannel γ₀) =
      ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  obtain ⟨m, rfl⟩ := hn.exists_two_nsmul n
  rw [seqInterleaved_squeezeProtocolA_real, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1)), smul_eq_mul,
    sum_range_two_mul_alt_sign, zero_mul, realSqueezeChannel_zero]

/-- Even for constant complex squeezing `z₀`, every even-length protocol cancels identically to
`id` via `Ŝ(-z₀) = Ŝ(z₀)†`. -/
theorem seqInterleaved_squeezeProtocolA_complex_const_even {n : ℕ} (hn : Even n) (z₀ : ℂ) :
    seqInterleaved (squeezeProtocolA n) (fun _ : Fin n ↦ complexSqueezeChannel z₀) =
      ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  obtain ⟨m, rfl⟩ := hn.exists_two_nsmul n
  rw [seqInterleaved_squeezeProtocolA_complex]; clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [two_smul] at ih ⊢
    rw [show m + 1 + (m + 1) = (m + m) + 2 by ring, seqCompose_succ, seqCompose_succ]
    have ih' : seqCompose (fun k : Fin (m + m) ↦
        complexSqueezeChannel ((((-1 : ℝ) ^ (k.val + 1) : ℝ) : ℂ) * z₀)) =
        ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by simpa using ih
    let c1 : ℂ := ((((-1 : ℝ) ^ ((Fin.last (m + m)).castSucc.val + 1) : ℝ) : ℂ) * z₀)
    let c2 : ℂ := ((((-1 : ℝ) ^ ((Fin.last (m + m + 1)).val + 1) : ℝ) : ℂ) * z₀)
    change ((complexSqueezeChannel c2).comp (complexSqueezeChannel c1)).comp
      (seqCompose (fun k : Fin (m + m) ↦
        complexSqueezeChannel ((((-1 : ℝ) ^ (k.val + 1) : ℝ) : ℂ) * z₀))) = _
    have hc1 : c1 = -z₀ := by dsimp [c1]; rw [Odd.neg_one_pow ⟨m, by ring⟩]; simp
    have hc2 : c2 = z₀ := by dsimp [c2]; rw [Even.neg_one_pow ⟨m + 1, by ring⟩]; simp
    rw [hc1, hc2, ih', ContinuousLinearMap.comp_id, complexSqueezeChannel_def,
      complexSqueezeChannel_def, ← complexSqueezeOp_symm z₀, unitaryConjOfEquiv_comp_symm]

/-- Trace-norm convergence of `realSqueezeChannel (s N) ρ` to `ρ` whenever `s N → 0`. -/
theorem tendsto_realSqueezeChannel_of_tendsto_zero {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (ρ : TraceClassEnd CVHilbert) :
    Tendsto (fun N : ℕ ↦ realSqueezeChannel (s N) ρ) atTop (𝓝 ρ) := by
  have hlim := ((continuous_realSqueezeChannel_apply ρ).continuousAt (x := 0)).tendsto.comp hs
  simpa [Function.comp_def, realSqueezeChannel_zero] using hlim

/-- Trace-norm decoupling of `squeezeProtocolA` under real squeezing noise whenever the
alternating Cesàro mean vanishes. -/
theorem tendsto_squeezeProtocolA_real_of_altCesaro_zero (γ : ℕ → ℝ)
    (hces : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * γ k)
      atTop (𝓝 0)) (τ : ℝ) (ρ : TraceClassEnd CVHilbert) :
    Tendsto (fun N : ℕ ↦
        seqInterleaved (squeezeProtocolA N)
          (fun k : Fin N ↦ realSqueezeChannel (τ / (N : ℝ) * γ k.val)) ρ)
      atTop (𝓝 ρ) := by
  have heq : ∀ N : ℕ,
      seqInterleaved (squeezeProtocolA N)
          (fun k : Fin N ↦ realSqueezeChannel (τ / (N : ℝ) * γ k.val)) ρ =
        realSqueezeChannel
          (τ * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * γ k)) ρ := fun N ↦ by
    rw [seqInterleaved_squeezeProtocolA_real,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * (τ / (N : ℝ) * γ k))]
    congr 2; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [heq]
  exact tendsto_realSqueezeChannel_of_tendsto_zero (by simpa using hces.const_mul τ) ρ

/-- Equal Cesàro means on even and odd steps yield vanishing alternating Cesàro mean on `2 * Q`.
-/
theorem tendsto_altCesaro_zero_of_even_odd {γ : ℕ → ℝ} {L : ℝ}
    (heven : Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹ * ∑ q ∈ Finset.range Q, γ (2 * q)) atTop (𝓝 L))
    (hodd : Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹ * ∑ q ∈ Finset.range Q, γ (2 * q + 1)) atTop (𝓝 L)) :
    Tendsto (fun Q : ℕ ↦
        ((2 * Q : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 * Q), (-1 : ℝ) ^ (k + 1) * γ k)
      atTop (𝓝 0) := by
  have hsplit : ∀ Q : ℕ,
      ∑ k ∈ Finset.range (2 * Q), (-1 : ℝ) ^ (k + 1) * γ k =
        (∑ q ∈ Finset.range Q, γ (2 * q + 1)) - ∑ q ∈ Finset.range Q, γ (2 * q) := fun Q ↦ by
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [show 2 * (Q + 1) = 2 * Q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Odd.neg_one_pow ⟨Q, by ring⟩,
        Even.neg_one_pow ⟨Q + 1, by ring⟩]
      ring
  have heq : (fun Q : ℕ ↦
      ((2 * Q : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (2 * Q), (-1 : ℝ) ^ (k + 1) * γ k) =
      fun Q : ℕ ↦ (2 : ℝ)⁻¹ * ((Q : ℝ)⁻¹ * ∑ q ∈ Finset.range Q, γ (2 * q + 1) -
        (Q : ℝ)⁻¹ * ∑ q ∈ Finset.range Q, γ (2 * q)) := by
    funext Q; rw [hsplit Q, Nat.cast_mul, Nat.cast_ofNat, mul_inv]; ring
  rw [heq]; simpa [sub_self, mul_zero] using (hodd.sub heven).const_mul (2 : ℝ)⁻¹

end SqueezeProtocol

/-! ### Section 3: Log-coordinate Fourier & Mellin (`main.tex:511–531`, Eqs. `(70)–(73)`) -/

section LogCoordMellin

/-- Log-coordinate chart `(u, v) ↦ (s₁ e^u, s₂ e^v)` on quadrant `(s₁, s₂)`
(Sec. 4.1, `main.tex:518–531`, Eqs. `(72)–(73)`). -/
def logCoordMap (s₁ s₂ : ℝ) (uv : ℝ × ℝ) : ℝ × ℝ :=
  (s₁ * Real.exp uv.1, s₂ * Real.exp uv.2)

theorem logCoordMap_def (s₁ s₂ : ℝ) (uv : ℝ × ℝ) :
    logCoordMap s₁ s₂ uv = (s₁ * Real.exp uv.1, s₂ * Real.exp uv.2) :=
  logCoordMap.eq_1 s₁ s₂ uv

@[simp]
theorem logCoordMap_apply (s₁ s₂ u v : ℝ) :
    logCoordMap s₁ s₂ (u, v) = (s₁ * Real.exp u, s₂ * Real.exp v) := by
  rw [logCoordMap_def]

theorem logCoordMap_sign_log_abs {x p : ℝ} (hx : x ≠ 0) (hp : p ≠ 0) :
    logCoordMap (if 0 ≤ x then 1 else -1) (if 0 ≤ p then 1 else -1)
      (Real.log |x|, Real.log |p|) = (x, p) := by
  have hsgn : ∀ y : ℝ, (if 0 ≤ y then (1 : ℝ) else -1) * |y| = y := fun y ↦ by
    split_ifs with hy
    · rw [one_mul, abs_of_nonneg hy]
    · rw [abs_of_neg (lt_of_not_ge hy)]; ring
  rw [logCoordMap_apply, Real.exp_log (abs_pos.mpr hx), Real.exp_log (abs_pos.mpr hp),
    hsgn x, hsgn p]

/-- Real squeezing acts as translation `(u, v) ↦ (u + Γ, v - Γ)` in log coordinates
(Sec. 4.1, `main.tex:511–531`, Eqs. `(70)–(73)`). -/
theorem wignerOp_realSqueezeChannel_logCoord (Γ s₁ s₂ u v : ℝ) (ρ : TraceClassEnd CVHilbert) :
    wignerOp (realSqueezeChannel Γ ρ) (s₁ * Real.exp u) (s₂ * Real.exp v) =
      wignerOp ρ (s₁ * Real.exp (u + Γ)) (s₂ * Real.exp (v - Γ)) := by
  rw [wignerOp_realSqueezeChannel, Real.exp_add, Real.exp_sub, Real.exp_neg]
  congr 1 <;> ring

/-- Guarded Mellin dilation covariance for arbitrary `s : ℂ` under `MellinConvergent f s`:
preserves Mellin convergence and multiplies by `exp(-s * Γ)`. -/
theorem mellin_dilate {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s) (Γ : ℝ) :
    MellinConvergent (fun x : ℝ ↦ f (Real.exp Γ * x)) s ∧
      mellin (fun x : ℝ ↦ f (Real.exp Γ * x)) s =
        Complex.exp (-s * (Γ : ℂ)) * mellin f s := by
  refine ⟨(MellinConvergent.comp_mul_left (Real.exp_pos Γ)).mpr hf, ?_⟩
  have h := mellin_comp_mul_left f s (Real.exp_pos Γ)
  rw [smul_eq_mul] at h
  rw [h]
  congr 1
  have hne : ((Real.exp Γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos Γ).ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos Γ).le, Real.log_exp]
  congr 1
  ring

/-- Guarded pure-imaginary Mellin dilation identity connecting multiplicative phase-space scaling
`x ↦ e^Γ x` to the Fourier phase `e^{-i r Γ}` (`main.tex:519–522`, Eq. `(72)`), requiring
`MellinConvergent f (Complex.I * r)`. -/
theorem mellin_dilate_pure_imag {f : ℝ → ℂ} {r : ℝ}
    (hf : MellinConvergent f (Complex.I * (r : ℂ))) (Γ : ℝ) :
    MellinConvergent (fun x : ℝ ↦ f (Real.exp Γ * x)) (Complex.I * (r : ℂ)) ∧
      mellin (fun x : ℝ ↦ f (Real.exp Γ * x)) (Complex.I * (r : ℂ)) =
        Complex.exp (-Complex.I * (r : ℂ) * (Γ : ℂ)) * mellin f (Complex.I * (r : ℂ)) := by
  simpa [neg_mul] using mellin_dilate hf Γ

/-- Guarded two-variable Mellin phase identity for `realSqueezeChannel Γ` at general parameters
`s₁, s₂ : ℂ`: propagates both inner and outer `MellinConvergent` and scales the iterated
Mellin transform by `exp((s₂ - s₁) * Γ)` (`main.tex:511–522`, Eqs. `(70)`, `(72)`). -/
theorem mellin_realSqueeze_phase_general (Γ : ℝ) (s₁ s₂ : ℂ) (ρ : TraceClassEnd CVHilbert)
    (hinner : ∀ x : ℝ, MellinConvergent (fun p : ℝ ↦ wignerOp ρ x p) s₂)
    (houter : MellinConvergent (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp ρ x p) s₂) s₁) :
    (∀ x : ℝ, MellinConvergent (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p) s₂) ∧
      MellinConvergent
        (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p) s₂) s₁ ∧
      mellin (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p) s₂) s₁ =
        Complex.exp ((s₂ - s₁) * (Γ : ℂ)) *
          mellin (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp ρ x p) s₂) s₁ := by
  have hconv_in : ∀ x : ℝ,
      MellinConvergent (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p) s₂ := fun x ↦ by
    have hw : (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p) =
        fun p : ℝ ↦ wignerOp ρ (Real.exp Γ * x) (Real.exp (-Γ) * p) :=
      funext fun p ↦ wignerOp_realSqueezeChannel Γ ρ x p
    rw [hw]
    exact (MellinConvergent.comp_mul_left (Real.exp_pos (-Γ))).mpr (hinner (Real.exp Γ * x))
  have hinner_eq : (fun x : ℝ ↦
        mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p) s₂) =
      fun x : ℝ ↦ Complex.exp (s₂ * (Γ : ℂ)) •
        mellin (fun p : ℝ ↦ wignerOp ρ (Real.exp Γ * x) p) s₂ := funext fun x ↦ by
    have hw : (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p) =
        fun p : ℝ ↦ wignerOp ρ (Real.exp Γ * x) (Real.exp (-Γ) * p) :=
      funext fun p ↦ wignerOp_realSqueezeChannel Γ ρ x p
    rw [hw, smul_eq_mul]
    simpa [neg_mul, mul_neg, neg_neg, Complex.ofReal_neg] using
      (mellin_dilate (hinner (Real.exp Γ * x)) (-Γ)).2
  have houter_dil := mellin_dilate houter Γ
  have hconv_out : MellinConvergent
      (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p) s₂) s₁ := by
    rw [hinner_eq]
    exact houter_dil.1.const_smul (Complex.exp (s₂ * (Γ : ℂ)))
  refine ⟨hconv_in, hconv_out, ?_⟩
  rw [hinner_eq, mellin_const_smul, smul_eq_mul, houter_dil.2, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Guarded pure-imaginary two-variable Mellin phase identity for `realSqueezeChannel Γ`
(`main.tex:519–522`, Eq. `(72)`), requiring explicit inner and outer `MellinConvergent`
hypotheses on the imaginary axis. -/
theorem mellin_realSqueeze_phase (Γ r t : ℝ) (ρ : TraceClassEnd CVHilbert)
    (hinner : ∀ x : ℝ, MellinConvergent (fun p : ℝ ↦ wignerOp ρ x p) (Complex.I * (t : ℂ)))
    (houter : MellinConvergent
      (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp ρ x p) (Complex.I * (t : ℂ)))
      (Complex.I * (r : ℂ))) :
    MellinConvergent
        (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p)
          (Complex.I * (t : ℂ))) (Complex.I * (r : ℂ)) ∧
      mellin (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp (realSqueezeChannel Γ ρ) x p)
          (Complex.I * (t : ℂ))) (Complex.I * (r : ℂ)) =
        Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (Γ : ℂ)) *
          mellin (fun x : ℝ ↦ mellin (fun p : ℝ ↦ wignerOp ρ x p)
            (Complex.I * (t : ℂ))) (Complex.I * (r : ℂ)) := by
  obtain ⟨_, hconv, heq⟩ :=
    mellin_realSqueeze_phase_general Γ (Complex.I * (r : ℂ)) (Complex.I * (t : ℂ)) ρ hinner houter
  refine ⟨hconv, ?_⟩
  simpa only [show (Complex.I * (t : ℂ) - Complex.I * (r : ℂ)) * (Γ : ℂ) =
      Complex.I * ((t - r : ℝ) : ℂ) * (Γ : ℂ) by push_cast; ring] using heq

/-- Two-dimensional Fourier–Laplace transform of `W_ρ` on quadrant `(s₁, s₂)` in log coordinates
`(u, v) ↦ (s₁ e^u, s₂ e^v)` (`main.tex:518–531`, Eqs. `(72)–(73)`). Choosing `w₁ = 1 + i r` and
`w₂ = 1 + i t` corresponds to the unweighted Jacobian `e^{u+v} du dv = dx dp` on each quadrant. -/
def logCoordFourier (s₁ s₂ : ℝ) (w₁ w₂ : ℂ) (ρ : TraceClassEnd CVHilbert) : ℂ :=
  ∫ uv : ℝ × ℝ, Complex.exp (w₁ * (uv.1 : ℂ) + w₂ * (uv.2 : ℂ)) *
    wignerOp ρ (s₁ * Real.exp uv.1) (s₂ * Real.exp uv.2)

theorem logCoordFourier_def (s₁ s₂ : ℝ) (w₁ w₂ : ℂ) (ρ : TraceClassEnd CVHilbert) :
    logCoordFourier s₁ s₂ w₁ w₂ ρ =
      ∫ uv : ℝ × ℝ, Complex.exp (w₁ * (uv.1 : ℂ) + w₂ * (uv.2 : ℂ)) *
        wignerOp ρ (s₁ * Real.exp uv.1) (s₂ * Real.exp uv.2) :=
  logCoordFourier.eq_1 s₁ s₂ w₁ w₂ ρ

/-- Guarded 2D log-coordinate Fourier–Laplace transformation law for `realSqueezeChannel Γ` on
any quadrant `(s₁, s₂)`: preserves `Integrable` and multiplies `logCoordFourier` by
`exp((w₂ - w₁) * Γ)` (`main.tex:518–531`, Eqs. `(72)–(73)`). -/
theorem logCoordFourier_realSqueezeChannel (Γ s₁ s₂ : ℝ) (w₁ w₂ : ℂ)
    (ρ : TraceClassEnd CVHilbert)
    (hint : Integrable (fun uv : ℝ × ℝ ↦
        Complex.exp (w₁ * (uv.1 : ℂ) + w₂ * (uv.2 : ℂ)) *
          wignerOp ρ (s₁ * Real.exp uv.1) (s₂ * Real.exp uv.2))
      (volume : Measure (ℝ × ℝ))) :
    Integrable (fun uv : ℝ × ℝ ↦
        Complex.exp (w₁ * (uv.1 : ℂ) + w₂ * (uv.2 : ℂ)) *
          wignerOp (realSqueezeChannel Γ ρ) (s₁ * Real.exp uv.1) (s₂ * Real.exp uv.2))
        (volume : Measure (ℝ × ℝ)) ∧
      logCoordFourier s₁ s₂ w₁ w₂ (realSqueezeChannel Γ ρ) =
        Complex.exp ((w₂ - w₁) * (Γ : ℂ)) * logCoordFourier s₁ s₂ w₁ w₂ ρ := by
  let g : ℝ × ℝ → ℂ := fun uv ↦
    Complex.exp (w₁ * (uv.1 : ℂ) + w₂ * (uv.2 : ℂ)) *
      wignerOp ρ (s₁ * Real.exp uv.1) (s₂ * Real.exp uv.2)
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.addRight Γ).prodCongr (MeasurableEquiv.addRight (-Γ))
  have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (measurePreserving_add_right (volume : Measure ℝ) Γ).prod
      (measurePreserving_add_right (volume : Measure ℝ) (-Γ))
  have hint_shift : Integrable (fun uv : ℝ × ℝ ↦ g (e uv)) (volume : Measure (ℝ × ℝ)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  have hfun : (fun uv : ℝ × ℝ ↦
        Complex.exp (w₁ * (uv.1 : ℂ) + w₂ * (uv.2 : ℂ)) *
          wignerOp (realSqueezeChannel Γ ρ) (s₁ * Real.exp uv.1) (s₂ * Real.exp uv.2)) =
      fun uv : ℝ × ℝ ↦ Complex.exp ((w₂ - w₁) * (Γ : ℂ)) * g (e uv) := by
    funext uv
    have hw := wignerOp_realSqueezeChannel_logCoord Γ s₁ s₂ uv.1 uv.2 ρ
    have he1 : (e uv).1 = uv.1 + Γ := rfl
    have he2 : (e uv).2 = uv.2 - Γ := sub_eq_add_neg uv.2 Γ |>.symm
    dsimp only [g]
    rw [hw, he1, he2, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfun]
  refine ⟨hint_shift.const_mul _, ?_⟩
  rw [logCoordFourier_def, hfun, integral_const_mul, hmp.integral_comp' g, ← logCoordFourier_def]

/-- Unweighted-Jacobian 2D log-coordinate Fourier transform (`w₁ = 1 + i r`, `w₂ = 1 + i t`,
where `e^{u+v} du dv = dx dp` is `L¹`-integrable whenever `W_ρ` is integrable on the quadrant):
real squeezing acts by the exact phase factor `exp(i (t - r) Γ)` of `main.tex:520` Eq. `(72)`. -/
theorem logCoordFourier_realSqueezeChannel_unit_weight (Γ s₁ s₂ r t : ℝ)
    (ρ : TraceClassEnd CVHilbert)
    (hint : Integrable (fun uv : ℝ × ℝ ↦
        Complex.exp ((1 + Complex.I * (r : ℂ)) * (uv.1 : ℂ) +
          (1 + Complex.I * (t : ℂ)) * (uv.2 : ℂ)) *
          wignerOp ρ (s₁ * Real.exp uv.1) (s₂ * Real.exp uv.2))
      (volume : Measure (ℝ × ℝ))) :
    Integrable (fun uv : ℝ × ℝ ↦
        Complex.exp ((1 + Complex.I * (r : ℂ)) * (uv.1 : ℂ) +
          (1 + Complex.I * (t : ℂ)) * (uv.2 : ℂ)) *
          wignerOp (realSqueezeChannel Γ ρ) (s₁ * Real.exp uv.1) (s₂ * Real.exp uv.2))
        (volume : Measure (ℝ × ℝ)) ∧
      logCoordFourier s₁ s₂ (1 + Complex.I * (r : ℂ)) (1 + Complex.I * (t : ℂ))
          (realSqueezeChannel Γ ρ) =
        Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (Γ : ℂ)) *
          logCoordFourier s₁ s₂ (1 + Complex.I * (r : ℂ)) (1 + Complex.I * (t : ℂ)) ρ := by
  have h := logCoordFourier_realSqueezeChannel Γ s₁ s₂ (1 + Complex.I * (r : ℂ))
    (1 + Complex.I * (t : ℂ)) ρ hint
  simpa only [show ((1 + Complex.I * (t : ℂ)) - (1 + Complex.I * (r : ℂ))) * (Γ : ℂ) =
      Complex.I * ((t - r : ℝ) : ℂ) * (Γ : ℂ) by push_cast; ring] using h

end LogCoordMellin

end Papers.arxiv_2307_02059
