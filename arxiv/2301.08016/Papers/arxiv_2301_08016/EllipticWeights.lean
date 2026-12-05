module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhatnagar, Archna Kumari, Michael J.
   Schlosser, "A weighted extension of Fibonacci numbers", arXiv:2301.08016 (v1),
   https://arxiv.org/abs/2301.08016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08016.Defs
public import Papers.arxiv_2301_08016.ThetaIdentities
public import PaperLib.Analysis.SpecialFunctions.EllipticHypergeometric.EllipticNumber
public import PaperLib.NumberTheory.QSeries.ThetaIdentities
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Elliptic Fibonacci Weights, Double Periodicity, and $q$-Degenerations

Formalization of Sections 2.3--2.5 (`main.tex`, lines 234--316) of
Bhatnagar--Kumari--Schlosser, *A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08016

open Complex Filter Topology PaperLib
open scoped Real

/-! ### Elliptic Fibonacci Weights and Elliptic Fibonacci Numbers -/

section EllipticWeights

/-- Elliptic Fibonacci weight $w_n^f(a, b; q, p)$ (`\eqref{elliptic-fib-weight}`). -/
@[expose] noncomputable def ellipticFibWeight (a b q p : ℂ) (n : ℤ) : ℂ :=
  (TauCeti.qTheta p (a * q) * TauCeti.qTheta p (a * q ^ 2) *
    TauCeti.qTheta p (b * q ^ (1 - 2 * n)) *
    TauCeti.qTheta p (a * q / b) * TauCeti.qTheta p (a / b)) /
    (TauCeti.qTheta p (a * q ^ (1 - n)) * TauCeti.qTheta p (a * q ^ (2 - n)) *
      TauCeti.qTheta p (b * q) *
      TauCeti.qTheta p (a * q ^ (1 + n) / b) * TauCeti.qTheta p (a * q ^ n / b)) * q ^ n

/-- Defining formula for `ellipticFibWeight`. -/
theorem ellipticFibWeight_def (a b q p : ℂ) (n : ℤ) :
    ellipticFibWeight a b q p n =
      (TauCeti.qTheta p (a * q) * TauCeti.qTheta p (a * q ^ 2) *
        TauCeti.qTheta p (b * q ^ (1 - 2 * n)) *
        TauCeti.qTheta p (a * q / b) * TauCeti.qTheta p (a / b)) /
        (TauCeti.qTheta p (a * q ^ (1 - n)) * TauCeti.qTheta p (a * q ^ (2 - n)) *
          TauCeti.qTheta p (b * q) *
          TauCeti.qTheta p (a * q ^ (1 + n) / b) * TauCeti.qTheta p (a * q ^ n / b)) * q ^ n :=
  rfl

/-- Elliptic Fibonacci numbers $f_n(a, b; q, p)$ defined via `weightedFib`. -/
@[expose] noncomputable def ellipticFib (a b q p : ℂ) (n : ℕ) : ℂ :=
  weightedFib (fun k : ℕ ↦ ellipticFibWeight a b q p k) n

/-- Defining formula for `ellipticFib`. -/
theorem ellipticFib_def (a b q p : ℂ) (n : ℕ) :
    ellipticFib a b q p n = weightedFib (fun k : ℕ ↦ ellipticFibWeight a b q p k) n := rfl

/-- Base value $f_0(a, b; q, p) = 0$. -/
@[simp, grind =]
theorem ellipticFib_zero (a b q p : ℂ) : ellipticFib a b q p 0 = 0 := by simp [ellipticFib_def]

/-- Base value $f_1(a, b; q, p) = 1$. -/
@[simp, grind =]
theorem ellipticFib_one (a b q p : ℂ) : ellipticFib a b q p 1 = 1 := by simp [ellipticFib_def]

/-- Recurrence $f_{n+2}(a, b; q, p) = f_{n+1}(a, b; q, p) + w_n^f(a, b; q, p) f_n(a, b; q, p)$. -/
theorem ellipticFib_add_two (a b q p : ℂ) (n : ℕ) :
    ellipticFib a b q p (n + 2) =
      ellipticFib a b q p (n + 1) + ellipticFibWeight a b q p n * ellipticFib a b q p n :=
  weightedFib_add_two _ n

/-- Explicit value $f_2(a, b; q, p) = 1$. -/
@[simp]
theorem ellipticFib_two (a b q p : ℂ) : ellipticFib a b q p 2 = 1 := by simp [ellipticFib_def]

/-- Explicit value $f_3(a, b; q, p) = 1 + w_1^f(a, b; q, p)$. -/
theorem ellipticFib_three (a b q p : ℂ) :
    ellipticFib a b q p 3 = 1 + ellipticFibWeight a b q p 1 := by
  simp [ellipticFib_def, weightedFib_three]

/-- $m$-shifted elliptic Fibonacci numbers $f_n^{(m)}(a, b; q, p)$. -/
@[expose] noncomputable def shiftedEllipticFib (a b q p : ℂ) (m n : ℕ) : ℂ :=
  shiftedWeightedFib (fun k : ℕ ↦ ellipticFibWeight a b q p k) m n

/-- Defining formula for `shiftedEllipticFib`. -/
theorem shiftedEllipticFib_def (a b q p : ℂ) (m n : ℕ) :
    shiftedEllipticFib a b q p m n =
      shiftedWeightedFib (fun k : ℕ ↦ ellipticFibWeight a b q p k) m n := rfl

/-- Base value $f_0^{(m)}(a, b; q, p) = 0$. -/
@[simp, grind =]
theorem shiftedEllipticFib_zero (a b q p : ℂ) (m : ℕ) :
    shiftedEllipticFib a b q p m 0 = 0 := by simp [shiftedEllipticFib_def]

/-- Base value $f_1^{(m)}(a, b; q, p) = 1$. -/
@[simp, grind =]
theorem shiftedEllipticFib_one (a b q p : ℂ) (m : ℕ) :
    shiftedEllipticFib a b q p m 1 = 1 := by simp [shiftedEllipticFib_def]

/-- Recurrence relation for $m$-shifted elliptic Fibonacci numbers (`\eqref{EFibdef2}`). -/
theorem shiftedEllipticFib_add_two (a b q p : ℂ) (m n : ℕ) :
    shiftedEllipticFib a b q p m (n + 2) =
      shiftedEllipticFib a b q p m (n + 1) +
        ellipticFibWeight a b q p ((n + m : ℕ) : ℤ) * shiftedEllipticFib a b q p m n :=
  shiftedWeightedFib_add_two _ m n

/-- The $0$-shifted elliptic Fibonacci numbers coincide with `ellipticFib`. -/
@[simp]
theorem shiftedEllipticFib_zero_shift (a b q p : ℂ) (n : ℕ) :
    shiftedEllipticFib a b q p 0 n = ellipticFib a b q p n := by
  simp [shiftedEllipticFib_def, ellipticFib_def]

end EllipticWeights

/-! ### Exponential Parameterization, Double Periodicity, and Meromorphy -/

section Ellipticity

/-- Multiplicative form of the elliptic Fibonacci weight with $q^n$ replaced by $z \in \mathbb{C}$.
-/
@[expose] noncomputable def ellipticFibWeightRatio (a b q p z : ℂ) : ℂ :=
  (TauCeti.qTheta p (a * q) * TauCeti.qTheta p (a * q ^ 2) *
    TauCeti.qTheta p (b * q * (z ^ 2)⁻¹) *
    TauCeti.qTheta p (a * q / b) * TauCeti.qTheta p (a / b)) /
    (TauCeti.qTheta p (a * q * z⁻¹) * TauCeti.qTheta p (a * q ^ 2 * z⁻¹) *
      TauCeti.qTheta p (b * q) *
      TauCeti.qTheta p (a * q * z / b) * TauCeti.qTheta p (a * z / b)) * z

/-- Defining formula for `ellipticFibWeightRatio`. -/
theorem ellipticFibWeightRatio_def (a b q p z : ℂ) :
    ellipticFibWeightRatio a b q p z =
      (TauCeti.qTheta p (a * q) * TauCeti.qTheta p (a * q ^ 2) *
        TauCeti.qTheta p (b * q * (z ^ 2)⁻¹) *
        TauCeti.qTheta p (a * q / b) * TauCeti.qTheta p (a / b)) /
        (TauCeti.qTheta p (a * q * z⁻¹) * TauCeti.qTheta p (a * q ^ 2 * z⁻¹) *
          TauCeti.qTheta p (b * q) *
          TauCeti.qTheta p (a * q * z / b) * TauCeti.qTheta p (a * z / b)) * z := rfl

/-- Evaluating `ellipticFibWeightRatio` at $z = q^n$ recovers `ellipticFibWeight` for $q \ne 0$.
-/
theorem ellipticFibWeightRatio_zpow (a b : ℂ) {q : ℂ} (hq : q ≠ 0) (p : ℂ) (n : ℤ) :
    ellipticFibWeightRatio a b q p (q ^ n) = ellipticFibWeight a b q p n := by
  rw [ellipticFibWeightRatio_def, ellipticFibWeight_def, mul_assoc b q _,
    show q * ((q ^ n) ^ 2)⁻¹ = q ^ (1 - 2 * n) by
      rw [← zpow_natCast (q ^ n) 2, ← zpow_mul, ← zpow_neg, ← zpow_one_add₀ hq]
      congr 1; push_cast; ring,
    show a * q * (q ^ n)⁻¹ = a * q ^ (1 - n) by
      rw [mul_assoc, ← zpow_neg, ← zpow_one_add₀ hq, sub_eq_add_neg],
    show a * q ^ 2 * (q ^ n)⁻¹ = a * q ^ (2 - n) by
      rw [mul_assoc, ← zpow_ofNat q 2, ← zpow_neg, ← zpow_add₀ hq, sub_eq_add_neg],
    show a * q * q ^ n / b = a * q ^ (1 + n) / b by rw [mul_assoc a q (q ^ n), ← zpow_one_add₀ hq]]

private lemma qTheta_p_inv {p w : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hw : w ≠ 0) :
    TauCeti.qTheta p (p⁻¹ * w) = -p⁻¹ * w * TauCeti.qTheta p w := by
  have h := TauCeti.qTheta_zpow_mul hp hp₀ hw (-1); norm_num at h; linear_combination h

private lemma ratio_mul_cancel
    {n1 n2 n3 n4 n5 d1 d2 d3 d4 d5 c1 c2 c3 c4 c5 e1 e2 e3 e4 e5 z1 z2 : ℂ}
    (hc : c1 * c2 * c3 * c4 * c5 * z1 = e1 * e2 * e3 * e4 * e5 * z2)
    (hE : e1 * e2 * e3 * e4 * e5 ≠ 0) :
    ((c1 * n1) * (c2 * n2) * (c3 * n3) * (c4 * n4) * (c5 * n5)) /
      ((e1 * d1) * (e2 * d2) * (e3 * d3) * (e4 * d4) * (e5 * d5)) * z1 =
    (n1 * n2 * n3 * n4 * n5) / (d1 * d2 * d3 * d4 * d5) * z2 := by
  have hnum : ((c1 * n1) * (c2 * n2) * (c3 * n3) * (c4 * n4) * (c5 * n5)) * z1 =
      (e1 * e2 * e3 * e4 * e5) * ((n1 * n2 * n3 * n4 * n5) * z2) := by
    linear_combination (n1 * n2 * n3 * n4 * n5) * hc
  have hden : (e1 * d1) * (e2 * d2) * (e3 * d3) * (e4 * d4) * (e5 * d5) =
      (e1 * e2 * e3 * e4 * e5) * (d1 * d2 * d3 * d4 * d5) := by ring
  rw [div_mul_eq_mul_div, hnum, hden, mul_div_mul_left _ _ hE, ← div_mul_eq_mul_div]

private theorem ellipticFibWeightRatio_mul_first {a b q p z : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) :
    ellipticFibWeightRatio (p * a) b q p z = ellipticFibWeightRatio a b q p z := by
  rw [ellipticFibWeightRatio_def, ellipticFibWeightRatio_def,
    show p * a * q / b = p * (a * q / b) by ring, show p * a * q * z⁻¹ = p * (a * q * z⁻¹) by ring,
    show p * a * q * z / b = p * (a * q * z / b) by ring,
    show p * a * q ^ 2 * z⁻¹ = p * (a * q ^ 2 * z⁻¹) by ring,
    show p * a * q = p * (a * q) by ring, show p * a * q ^ 2 = p * (a * q ^ 2) by ring,
    show p * a / b = p * (a / b) by ring, show p * a * z / b = p * (a * z / b) by ring,
    TauCeti.qTheta_mul_left hp hp₀ (by positivity), TauCeti.qTheta_mul_left hp hp₀ (by positivity),
    TauCeti.qTheta_mul_left hp hp₀ (by positivity), TauCeti.qTheta_mul_left hp hp₀ (by positivity),
    TauCeti.qTheta_mul_left hp hp₀ (by positivity), TauCeti.qTheta_mul_left hp hp₀ (by positivity),
    TauCeti.qTheta_mul_left hp hp₀ (by positivity), TauCeti.qTheta_mul_left hp hp₀ (by positivity)]
  simpa only [one_mul] using ratio_mul_cancel (c3 := 1) (e3 := 1)
    (by field_simp [ha, hb, hq, hz]) (by simp [ha, hb, hq, hz])

private theorem ellipticFibWeightRatio_mul_second {a b q p z : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) :
    ellipticFibWeightRatio a (p * b) q p z = ellipticFibWeightRatio a b q p z := by
  rw [ellipticFibWeightRatio_def, ellipticFibWeightRatio_def,
    show p * b * q * (z ^ 2)⁻¹ = p * (b * q * (z ^ 2)⁻¹) by ring,
    show a * q / (p * b) = p⁻¹ * (a * q / b) by ring, show a / (p * b) = p⁻¹ * (a / b) by ring,
    show p * b * q = p * (b * q) by ring,
    show a * q * z / (p * b) = p⁻¹ * (a * q * z / b) by ring,
    show a * z / (p * b) = p⁻¹ * (a * z / b) by ring,
    TauCeti.qTheta_mul_left hp hp₀ (by positivity), qTheta_p_inv hp hp₀ (by positivity),
    qTheta_p_inv hp hp₀ (by positivity), TauCeti.qTheta_mul_left hp hp₀ (by positivity),
    qTheta_p_inv hp hp₀ (by positivity), qTheta_p_inv hp hp₀ (by positivity)]
  simpa only [one_mul] using ratio_mul_cancel (c1 := 1) (c2 := 1) (e1 := 1) (e2 := 1)
    (by field_simp [hp₀, ha, hb, hq, hz]) (by simp [hp₀, ha, hb, hq, hz])

private theorem ellipticFibWeightRatio_mul_last {a b q p z : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) :
    ellipticFibWeightRatio a b q p (p * z) = ellipticFibWeightRatio a b q p z := by
  have h2 := TauCeti.qTheta_zpow_mul hp hp₀
    (mul_ne_zero (mul_ne_zero hb hq) (inv_ne_zero (pow_ne_zero 2 hz))) (-2)
  norm_num at h2
  rw [ellipticFibWeightRatio_def, ellipticFibWeightRatio_def,
    show b * q * ((p * z) ^ 2)⁻¹ = (p ^ 2)⁻¹ * (b * q * (z ^ 2)⁻¹) by ring, h2,
    show a * q * (p * z)⁻¹ = p⁻¹ * (a * q * z⁻¹) by ring,
    show a * q ^ 2 * (p * z)⁻¹ = p⁻¹ * (a * q ^ 2 * z⁻¹) by ring,
    show a * q * (p * z) / b = p * (a * q * z / b) by ring,
    show a * (p * z) / b = p * (a * z / b) by ring,
    qTheta_p_inv hp hp₀ (by positivity), qTheta_p_inv hp hp₀ (by positivity),
    TauCeti.qTheta_mul_left hp hp₀ (by positivity), TauCeti.qTheta_mul_left hp hp₀ (by positivity)]
  simpa only [one_mul] using ratio_mul_cancel (c1 := 1) (c2 := 1) (c4 := 1) (c5 := 1) (e3 := 1)
    (by field_simp [hp₀, ha, hb, hq, hz]) (by simp [hp₀, ha, hb, hq, hz])

/-- Exponentially parameterized elliptic Fibonacci weight $w_x^f(q^\alpha, q^\beta; q, p)$
with $a = e^{2\pi i \sigma \alpha}$, $b = e^{2\pi i \sigma \beta}$,
$q = e^{2\pi i \sigma}$, and $p = e^{2\pi i \tau}$ (Remark 1). -/
@[expose] noncomputable def ellipticFibWeightExp (σ τ α β x : ℂ) : ℂ :=
  ellipticFibWeightRatio (cexp (2 * π * I * σ * α)) (cexp (2 * π * I * σ * β))
    (cexp (2 * π * I * σ)) (cexp (2 * π * I * τ)) (cexp (2 * π * I * σ * x))

/-- Defining formula for `ellipticFibWeightExp`. -/
theorem ellipticFibWeightExp_def (σ τ α β x : ℂ) :
    ellipticFibWeightExp σ τ α β x =
      ellipticFibWeightRatio (cexp (2 * π * I * σ * α)) (cexp (2 * π * I * σ * β))
        (cexp (2 * π * I * σ)) (cexp (2 * π * I * τ)) (cexp (2 * π * I * σ * x)) := rfl

/-- At integer $x = n \in \mathbb{Z}$, `ellipticFibWeightExp` specializes to `ellipticFibWeight`. -/
theorem ellipticFibWeightExp_intCast (σ τ α β : ℂ) (n : ℤ) :
    ellipticFibWeightExp σ τ α β n =
      ellipticFibWeight (cexp (2 * π * I * σ * α)) (cexp (2 * π * I * σ * β))
        (cexp (2 * π * I * σ)) (cexp (2 * π * I * τ)) n := by
  rw [ellipticFibWeightExp_def, show cexp (2 * π * I * σ * (n : ℂ)) = (cexp (2 * π * I * σ)) ^ n
    by rw [mul_comm _ (n : ℂ), Complex.exp_int_mul]]
  exact ellipticFibWeightRatio_zpow _ _ (exp_ne_zero _) _ n

private theorem norm_cexp_two_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, show (2 * π * I * τ).re = -2 * π * τ.im by
    rw [show 2 * π * I * τ = ↑(2 * π) * (I * τ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.I_mul_re]; ring, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private theorem cexp_two_pi_I_mul_add_inv {σ : ℂ} (hσ : σ ≠ 0) (u : ℂ) :
    cexp (2 * π * I * σ * (u + σ⁻¹)) = cexp (2 * π * I * σ * u) := by
  rw [show 2 * π * I * σ * (u + σ⁻¹) = 2 * π * I * σ * u + 2 * π * I by field_simp [hσ],
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem cexp_two_pi_I_mul_add_div {σ : ℂ} (hσ : σ ≠ 0) (τ u : ℂ) :
    cexp (2 * π * I * σ * (u + τ / σ)) = cexp (2 * π * I * τ) * cexp (2 * π * I * σ * u) := by
  rw [show 2 * π * I * σ * (u + τ / σ) = 2 * π * I * τ + 2 * π * I * σ * u by field_simp [hσ]; ring,
    Complex.exp_add]

/-- Period $\sigma^{-1}$ invariance of `ellipticFibWeightExp` in $\alpha$. -/
theorem ellipticFibWeightExp_add_inv_first {σ : ℂ} (hσ : σ ≠ 0) (τ α β x : ℂ) :
    ellipticFibWeightExp σ τ (α + σ⁻¹) β x = ellipticFibWeightExp σ τ α β x := by
  rw [ellipticFibWeightExp_def, ellipticFibWeightExp_def, cexp_two_pi_I_mul_add_inv hσ α]

/-- Period $\tau / \sigma$ invariance of `ellipticFibWeightExp` in $\alpha$. -/
theorem ellipticFibWeightExp_add_div_first {σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im) (α β x : ℂ) :
    ellipticFibWeightExp σ τ (α + τ / σ) β x = ellipticFibWeightExp σ τ α β x := by
  rw [ellipticFibWeightExp_def, ellipticFibWeightExp_def, cexp_two_pi_I_mul_add_div hσ τ α]
  exact ellipticFibWeightRatio_mul_first (norm_cexp_two_pi_I_lt_one hτ)
    (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _)

/-- Double periodicity of `ellipticFibWeightExp` in $\alpha$ with periods $\sigma^{-1}$,
$\tau / \sigma$. -/
theorem ellipticFibWeightExp_periodic_first {σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im) (β x : ℂ) :
    Function.Periodic (fun α ↦ ellipticFibWeightExp σ τ α β x) σ⁻¹ ∧
      Function.Periodic (fun α ↦ ellipticFibWeightExp σ τ α β x) (τ / σ) :=
  ⟨fun α ↦ ellipticFibWeightExp_add_inv_first hσ τ α β x,
    fun α ↦ ellipticFibWeightExp_add_div_first hσ hτ α β x⟩

/-- Period $\sigma^{-1}$ invariance of `ellipticFibWeightExp` in $\beta$. -/
theorem ellipticFibWeightExp_add_inv_second {σ : ℂ} (hσ : σ ≠ 0) (τ α β x : ℂ) :
    ellipticFibWeightExp σ τ α (β + σ⁻¹) x = ellipticFibWeightExp σ τ α β x := by
  rw [ellipticFibWeightExp_def, ellipticFibWeightExp_def, cexp_two_pi_I_mul_add_inv hσ β]

/-- Period $\tau / \sigma$ invariance of `ellipticFibWeightExp` in $\beta$. -/
theorem ellipticFibWeightExp_add_div_second {σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im) (α β x : ℂ) :
    ellipticFibWeightExp σ τ α (β + τ / σ) x = ellipticFibWeightExp σ τ α β x := by
  rw [ellipticFibWeightExp_def, ellipticFibWeightExp_def, cexp_two_pi_I_mul_add_div hσ τ β]
  exact ellipticFibWeightRatio_mul_second (norm_cexp_two_pi_I_lt_one hτ)
    (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _)

/-- Double periodicity of `ellipticFibWeightExp` in $\beta$ with periods $\sigma^{-1}$,
$\tau / \sigma$. -/
theorem ellipticFibWeightExp_periodic_second {σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im) (α x : ℂ) :
    Function.Periodic (fun β ↦ ellipticFibWeightExp σ τ α β x) σ⁻¹ ∧
      Function.Periodic (fun β ↦ ellipticFibWeightExp σ τ α β x) (τ / σ) :=
  ⟨fun β ↦ ellipticFibWeightExp_add_inv_second hσ τ α β x,
    fun β ↦ ellipticFibWeightExp_add_div_second hσ hτ α β x⟩

/-- Period $\sigma^{-1}$ invariance of `ellipticFibWeightExp` in $x$. -/
theorem ellipticFibWeightExp_add_inv_third {σ : ℂ} (hσ : σ ≠ 0) (τ α β x : ℂ) :
    ellipticFibWeightExp σ τ α β (x + σ⁻¹) = ellipticFibWeightExp σ τ α β x := by
  rw [ellipticFibWeightExp_def, ellipticFibWeightExp_def, cexp_two_pi_I_mul_add_inv hσ x]

/-- Period $\tau / \sigma$ invariance of `ellipticFibWeightExp` in $x$. -/
theorem ellipticFibWeightExp_add_div_third {σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im) (α β x : ℂ) :
    ellipticFibWeightExp σ τ α β (x + τ / σ) = ellipticFibWeightExp σ τ α β x := by
  rw [ellipticFibWeightExp_def, ellipticFibWeightExp_def, cexp_two_pi_I_mul_add_div hσ τ x]
  exact ellipticFibWeightRatio_mul_last (norm_cexp_two_pi_I_lt_one hτ)
    (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _) (exp_ne_zero _)

/-- Double periodicity of `ellipticFibWeightExp` in $x$ with periods $\sigma^{-1}$,
$\tau / \sigma$. -/
theorem ellipticFibWeightExp_periodic_third {σ τ : ℂ} (hσ : σ ≠ 0) (hτ : 0 < τ.im) (α β : ℂ) :
    Function.Periodic (fun x ↦ ellipticFibWeightExp σ τ α β x) σ⁻¹ ∧
      Function.Periodic (fun x ↦ ellipticFibWeightExp σ τ α β x) (τ / σ) :=
  ⟨fun x ↦ ellipticFibWeightExp_add_inv_third hσ τ α β x,
    fun x ↦ ellipticFibWeightExp_add_div_third hσ hτ α β x⟩

private theorem meromorphicAt_ellipticFibWeightRatio {τ : ℂ} (hτ : 0 < τ.im)
    {A B Q Z : ℂ → ℂ} (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hQ : Differentiable ℂ Q) (hZ : Differentiable ℂ Z)
    (hA0 : ∀ w, A w ≠ 0) (hB0 : ∀ w, B w ≠ 0) (hQ0 : ∀ w, Q w ≠ 0) (hZ0 : ∀ w, Z w ≠ 0)
    (w : ℂ) :
    MeromorphicAt (fun u ↦ ellipticFibWeightRatio (A u) (B u) (Q u)
      (cexp (2 * π * I * τ)) (Z u)) w := by
  have qth {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : ∀ u, f u ≠ 0) :
      Differentiable ℂ fun u ↦ TauCeti.qTheta (cexp (2 * π * I * τ)) (f u) := fun u ↦
    ((TauCeti.differentiableOn_qTheta (norm_cexp_two_pi_I_lt_one hτ)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (hf0 u))).comp u (hf u)
  have hZ2 : ∀ u, Z u ^ 2 ≠ 0 := fun u ↦ pow_ne_zero 2 (hZ0 u)
  have hQ2 : ∀ u, Q u ^ 2 ≠ 0 := fun u ↦ pow_ne_zero 2 (hQ0 u)
  have hnum := ((((qth (hA.mul hQ) fun u ↦ mul_ne_zero (hA0 u) (hQ0 u)).mul
    (qth (hA.mul (hQ.pow 2)) fun u ↦ mul_ne_zero (hA0 u) (hQ2 u))).mul
    (qth ((hB.mul hQ).mul ((hZ.pow 2).inv hZ2)) fun u ↦
      mul_ne_zero (mul_ne_zero (hB0 u) (hQ0 u)) (inv_ne_zero (hZ2 u)))).mul
    (qth ((hA.mul hQ).div hB hB0) fun u ↦
      div_ne_zero (mul_ne_zero (hA0 u) (hQ0 u)) (hB0 u))).mul
    (qth (hA.div hB hB0) fun u ↦ div_ne_zero (hA0 u) (hB0 u))
  have hden := ((((qth ((hA.mul hQ).mul (hZ.inv hZ0)) fun u ↦
      mul_ne_zero (mul_ne_zero (hA0 u) (hQ0 u)) (inv_ne_zero (hZ0 u))).mul
    (qth ((hA.mul (hQ.pow 2)).mul (hZ.inv hZ0)) fun u ↦
      mul_ne_zero (mul_ne_zero (hA0 u) (hQ2 u)) (inv_ne_zero (hZ0 u)))).mul
    (qth (hB.mul hQ) fun u ↦ mul_ne_zero (hB0 u) (hQ0 u))).mul
    (qth (((hA.mul hQ).mul hZ).div hB hB0) fun u ↦
      div_ne_zero (mul_ne_zero (mul_ne_zero (hA0 u) (hQ0 u)) (hZ0 u)) (hB0 u))).mul
    (qth ((hA.mul hZ).div hB hB0) fun u ↦
      div_ne_zero (mul_ne_zero (hA0 u) (hZ0 u)) (hB0 u))
  simp_rw [ellipticFibWeightRatio_def]
  exact ((hnum.analyticAt w).meromorphicAt.div (hden.analyticAt w).meromorphicAt).mul
    (hZ.analyticAt w).meromorphicAt

/-- Meromorphy of `ellipticFibWeightExp` in $\alpha$ everywhere on `ℂ` for
$\mathrm{Im}\,\tau > 0$. -/
theorem ellipticFibWeightExp_meromorphicAt_first (σ : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (β x α : ℂ) :
    MeromorphicAt (fun α' ↦ ellipticFibWeightExp σ τ α' β x) α :=
  meromorphicAt_ellipticFibWeightRatio hτ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ ↦ exp_ne_zero _) (fun _ ↦ exp_ne_zero _) (fun _ ↦ exp_ne_zero _)
    (fun _ ↦ exp_ne_zero _) α

/-- Meromorphy of `ellipticFibWeightExp` in $\beta$ everywhere on `ℂ` for
$\mathrm{Im}\,\tau > 0$. -/
theorem ellipticFibWeightExp_meromorphicAt_second (σ : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (α x β : ℂ) :
    MeromorphicAt (fun β' ↦ ellipticFibWeightExp σ τ α β' x) β :=
  meromorphicAt_ellipticFibWeightRatio hτ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ ↦ exp_ne_zero _) (fun _ ↦ exp_ne_zero _) (fun _ ↦ exp_ne_zero _)
    (fun _ ↦ exp_ne_zero _) β

/-- Meromorphy of `ellipticFibWeightExp` in $x$ everywhere on `ℂ` for $\mathrm{Im}\,\tau > 0$. -/
theorem ellipticFibWeightExp_meromorphicAt_third (σ : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (α β x : ℂ) :
    MeromorphicAt (ellipticFibWeightExp σ τ α β) x :=
  meromorphicAt_ellipticFibWeightRatio hτ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ ↦ exp_ne_zero _) (fun _ ↦ exp_ne_zero _) (fun _ ↦ exp_ne_zero _)
    (fun _ ↦ exp_ne_zero _) x

end Ellipticity

/-! ### Schlosser--Yoo Elliptic Weights and Elliptic Numbers -/

section EllipticNumbers

/-- Schlosser--Yoo elliptic weight function $W_{a, b; q, p}(k)$ (`\eqref{elliptic-weights}`),
defined via `EllipticHypergeometric.ellipticWeight`. -/
public noncomputable abbrev ellipticSYWeight : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ :=
  EllipticHypergeometric.ellipticWeight

/-- Defining formula for `ellipticSYWeight`. -/
theorem ellipticSYWeight_def (a b q p k : ℂ) :
    ellipticSYWeight a b q p k =
      ((TauCeti.qTheta p (a * q ^ (2 * k + 1)) * TauCeti.qTheta p (b * q) *
          TauCeti.qTheta p (b * q ^ 2) *
          TauCeti.qTheta p (a * q⁻¹ / b) * TauCeti.qTheta p (a / b)) /
        (TauCeti.qTheta p (a * q) * TauCeti.qTheta p (b * q ^ (k + 1)) *
          TauCeti.qTheta p (b * q ^ (k + 2)) *
          TauCeti.qTheta p (a * q ^ (k - 1) / b) * TauCeti.qTheta p (a * q ^ k / b))) * q ^ k :=
  EllipticHypergeometric.ellipticWeight_def a b q p k

/-- Evaluation $W_{a, b; q, p}(0) = 1$ under nonvanishing denominator. -/
theorem ellipticSYWeight_zero {a b q p : ℂ}
    (hden : TauCeti.qTheta p (a * q) * TauCeti.qTheta p (b * q) *
        TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a * q⁻¹ / b) *
        TauCeti.qTheta p (a / b) ≠ 0) :
    ellipticSYWeight a b q p 0 = 1 :=
  EllipticHypergeometric.ellipticWeight_zero hden

/-- Elliptic number $[z]_{a, b; q, p}$ (Remark 3), defined via
`EllipticHypergeometric.ellipticNumber`. -/
public noncomputable abbrev ellipticNumber : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ :=
  EllipticHypergeometric.ellipticNumber

/-- Defining formula for `ellipticNumber`. -/
theorem ellipticNumber_def (a b q p z : ℂ) :
    ellipticNumber a b q p z =
      (TauCeti.qTheta p (q ^ z) * TauCeti.qTheta p (a * q ^ z) *
          TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b)) /
        (TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
          TauCeti.qTheta p (b * q ^ (z + 1)) * TauCeti.qTheta p (a * q ^ (z - 1) / b)) :=
  EllipticHypergeometric.ellipticNumber_def a b q p z

/-- Vanishing of the elliptic number at $z = 0$: $[0]_{a, b; q, p} = 0$. -/
@[grind =]
theorem ellipticNumber_zero (a b q p : ℂ) : ellipticNumber a b q p 0 = 0 :=
  EllipticHypergeometric.ellipticNumber_zero a b q p

/-- Unit normalization $[1]_{a, b; q, p} = 1$ under nonvanishing denominator. -/
theorem ellipticNumber_one {a b q p : ℂ}
    (hden : TauCeti.qTheta p q * TauCeti.qTheta p (a * q) *
        TauCeti.qTheta p (b * q ^ 2) * TauCeti.qTheta p (a / b) ≠ 0) :
    ellipticNumber a b q p 1 = 1 :=
  EllipticHypergeometric.ellipticNumber_one hden

private lemma cpow_neg_add_one (q : ℂ) (n : ℤ) : q ^ (-(n : ℂ) + 1) = q ^ (1 - n) := by
  rw [show -(n : ℂ) + 1 = ((1 - n : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]

private lemma cpow_neg_add_two (q : ℂ) (n : ℤ) : q ^ (-(n : ℂ) + 2) = q ^ (2 - n) := by
  rw [show -(n : ℂ) + 2 = ((2 - n : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]

/-- Weight reversal identity $w_n^f(a, b; q, p) = W_{b, a; q, p}(-n)$ for $a, b, q \ne 0$. -/
theorem ellipticFibWeight_eq_ellipticSYWeight_neg {a b q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (p : ℂ) (n : ℤ) :
    ellipticFibWeight a b q p n = ellipticSYWeight b a q p (-n) := by
  have haqb : a * q / b ≠ 0 := div_ne_zero (mul_ne_zero ha hq) hb
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  have haq1n : a * q ^ (1 + n) / b ≠ 0 := div_ne_zero (mul_ne_zero ha (zpow_ne_zero _ hq)) hb
  have haqn : a * q ^ n / b ≠ 0 := div_ne_zero (mul_ne_zero ha (zpow_ne_zero _ hq)) hb
  rw [ellipticSYWeight_def,
    show q ^ (2 * -(n : ℂ) + 1) = q ^ (1 - 2 * n) by
      rw [show (2 * -(n : ℂ) + 1 : ℂ) = ((1 - 2 * n : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast],
    show b * q⁻¹ / a = 1 / (a * q / b) by field_simp [ha, hb, hq],
    show b / a = 1 / (a / b) by field_simp [ha, hb], cpow_neg_add_one, cpow_neg_add_two,
    show b * q ^ (-(n : ℂ) - 1) / a = 1 / (a * q ^ (1 + n) / b) by
      rw [show (-(n : ℂ) - 1 : ℂ) = ((-(1 + n) : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast, zpow_neg]; field_simp [ha, hb, zpow_ne_zero (1 + n) hq],
    show b * q ^ (-(n : ℂ)) / a = 1 / (a * q ^ n / b) by
      rw [← Int.cast_neg, Complex.cpow_intCast, zpow_neg]; field_simp [ha, hb, zpow_ne_zero n hq],
    ← Int.cast_neg, Complex.cpow_intCast,
    TauCeti.qTheta_one_div p haqb, TauCeti.qTheta_one_div p hab,
    TauCeti.qTheta_one_div p haq1n, TauCeti.qTheta_one_div p haqn, ellipticFibWeight_def]
  set θ := TauCeti.qTheta p
  rw [show θ (b * q ^ (1 - 2 * n)) * θ (a * q) * θ (a * q ^ 2) *
      (-(a * q / b)⁻¹ * θ (a * q / b)) * (-(a / b)⁻¹ * θ (a / b)) =
      (1 * θ (a * q)) * (1 * θ (a * q ^ 2)) * (1 * θ (b * q ^ (1 - 2 * n))) *
      (-(a * q / b)⁻¹ * θ (a * q / b)) * (-(a / b)⁻¹ * θ (a / b)) by ring,
    show θ (b * q) * θ (a * q ^ (1 - n)) * θ (a * q ^ (2 - n)) *
      (-(a * q ^ (1 + n) / b)⁻¹ * θ (a * q ^ (1 + n) / b)) *
      (-(a * q ^ n / b)⁻¹ * θ (a * q ^ n / b)) =
      (1 * θ (a * q ^ (1 - n))) * (1 * θ (a * q ^ (2 - n))) * (1 * θ (b * q)) *
      (-(a * q ^ (1 + n) / b)⁻¹ * θ (a * q ^ (1 + n) / b)) *
      (-(a * q ^ n / b)⁻¹ * θ (a * q ^ n / b)) by ring]
  exact (ratio_mul_cancel
    (by rw [zpow_neg, zpow_one_add₀ hq]; field_simp [ha, hb, hq, zpow_ne_zero n hq])
    (by simp [ha, hb, zpow_ne_zero n hq, zpow_ne_zero (1 + n) hq])).symm

/-- Addition recurrence for the Schlosser--Yoo elliptic numbers (`\eqref{elliptic-analogue}`)
for complex $n, m \in \mathbb{C}$. -/
theorem ellipticNumber_add_mul_ellipticSYWeight {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (hq : q ≠ 0) (n m : ℂ)
    (h1 : TauCeti.qTheta p (b * q ^ (n + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (a * q ^ (n - 1) / b) ≠ 0)
    (h3 : TauCeti.qTheta p (b * q ^ (m + 1)) ≠ 0)
    (h4 : TauCeti.qTheta p (a * q ^ (m - 1) / b) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ (2 * n + 1)) ≠ 0)
    (h6 : TauCeti.qTheta p (b * q ^ (n + 2)) ≠ 0)
    (h7 : TauCeti.qTheta p (a * q ^ n / b) ≠ 0) :
    ellipticNumber a b q p n +
        ellipticSYWeight a b q p n * ellipticNumber (a * q ^ (2 * n)) (b * q ^ n) q p (m - n) =
      ellipticNumber a b q p m := by
  have hadd := EllipticHypergeometric.ellipticNumber_add hp ha hb hq n (m - n) h1 h2
    (by simpa [add_sub_cancel] using h3) (by simpa [add_sub_cancel] using h4) h5 h6 h7
  simpa [add_sub_cancel] using hadd.symm

/-- Integer addition recurrence for the Schlosser--Yoo elliptic numbers
(`\eqref{elliptic-analogue}`) for $n, m \in \mathbb{Z}$. -/
theorem ellipticNumber_add_mul_ellipticSYWeight_int {a b q p : ℂ} (hp : ‖p‖ < 1) (ha : a ≠ 0)
    (hb : b ≠ 0) (hq : q ≠ 0) (n m : ℤ)
    (h1 : TauCeti.qTheta p (b * q ^ ((n : ℂ) + 1)) ≠ 0)
    (h2 : TauCeti.qTheta p (a * q ^ ((n : ℂ) - 1) / b) ≠ 0)
    (h3 : TauCeti.qTheta p (b * q ^ ((m : ℂ) + 1)) ≠ 0)
    (h4 : TauCeti.qTheta p (a * q ^ ((m : ℂ) - 1) / b) ≠ 0)
    (h5 : TauCeti.qTheta p (a * q ^ (2 * (n : ℂ) + 1)) ≠ 0)
    (h6 : TauCeti.qTheta p (b * q ^ ((n : ℂ) + 2)) ≠ 0)
    (h7 : TauCeti.qTheta p (a * q ^ (n : ℂ) / b) ≠ 0) :
    ellipticNumber a b q p n +
        ellipticSYWeight a b q p n *
          ellipticNumber (a * q ^ (2 * n)) (b * q ^ n) q p (m - n : ℤ) =
      ellipticNumber a b q p m := by
  have hadd := ellipticNumber_add_mul_ellipticSYWeight hp ha hb hq (n : ℂ) (m : ℂ)
    h1 h2 h3 h4 h5 h6 h7
  rwa [show (2 * (n : ℂ) : ℂ) = ((2 * n : ℤ) : ℂ) by push_cast; rfl,
    show ((m : ℂ) - (n : ℂ) : ℂ) = ((m - n : ℤ) : ℂ) by push_cast; rfl,
    Complex.cpow_intCast, Complex.cpow_intCast] at hadd

end EllipticNumbers

/-! ### Special Cases and Limiting $q$-Weights -/

section SpecialCases

/-- The $p = 0$ specialization $w_n^f(a, b; q)$ of the elliptic Fibonacci weight (Special case 1).
-/
@[expose] noncomputable def qWeight (a b q : ℂ) (n : ℤ) : ℂ :=
  ((1 - a * q) * (1 - a * q ^ 2) * (1 - b * q ^ (1 - 2 * n)) *
    (1 - a * q / b) * (1 - a / b)) /
    ((1 - a * q ^ (1 - n)) * (1 - a * q ^ (2 - n)) * (1 - b * q) *
      (1 - a * q ^ (1 + n) / b) * (1 - a * q ^ n / b)) * q ^ n

/-- Defining formula for `qWeight`. -/
theorem qWeight_def (a b q : ℂ) (n : ℤ) :
    qWeight a b q n =
      ((1 - a * q) * (1 - a * q ^ 2) * (1 - b * q ^ (1 - 2 * n)) *
        (1 - a * q / b) * (1 - a / b)) /
        ((1 - a * q ^ (1 - n)) * (1 - a * q ^ (2 - n)) * (1 - b * q) *
          (1 - a * q ^ (1 + n) / b) * (1 - a * q ^ n / b)) * q ^ n := rfl

/-- The $(a; q)$-Fibonacci weight function $w_n^f(a; q)$ (`\eqref{aqweight}`, Special case 2). -/
@[expose] noncomputable def aqWeight (a q : ℂ) (n : ℤ) : ℂ :=
  ((1 - a * q) * (1 - a * q ^ 2)) / ((1 - a * q ^ (1 - n)) * (1 - a * q ^ (2 - n))) * q ^ (-n)

/-- Defining formula for `aqWeight`. -/
theorem aqWeight_def (a q : ℂ) (n : ℤ) :
    aqWeight a q n =
      ((1 - a * q) * (1 - a * q ^ 2)) / ((1 - a * q ^ (1 - n)) * (1 - a * q ^ (2 - n))) *
        q ^ (-n) := rfl

/-- The $(b; q)$-Fibonacci weight function $w_n^f(b; q) = \frac{1 - bq^{1-2n}}{1 - bq} q^n$
(Special case 3). -/
@[expose] noncomputable def bqWeight (b q : ℂ) (n : ℤ) : ℂ :=
  (1 - b * q ^ (1 - 2 * n)) / (1 - b * q) * q ^ n

/-- Defining formula for `bqWeight`. -/
theorem bqWeight_def (b q : ℂ) (n : ℤ) :
    bqWeight b q n = (1 - b * q ^ (1 - 2 * n)) / (1 - b * q) * q ^ n := rfl

/-- The $q$-Fibonacci weight function $w_n(q) = q^n$ (Special case 4). -/
@[expose] noncomputable def qFibWeight (q : ℂ) (n : ℤ) : ℂ := q ^ n

/-- Defining formula for `qFibWeight`. -/
theorem qFibWeight_def (q : ℂ) (n : ℤ) : qFibWeight q n = q ^ n := rfl

/-- Setting the nome $p = 0$ reduces `ellipticFibWeight` to `qWeight`. -/
theorem ellipticFibWeight_zero_nome (a b q : ℂ) (n : ℤ) :
    ellipticFibWeight a b q 0 n = qWeight a b q n := by
  simp only [ellipticFibWeight_def, qWeight_def, qTheta_zero_nome]

/-- Bridge between `qWeight` and `EllipticHypergeometric.abqWeight`:
$w_n^f(a, b; q) = W_{b, a; q}(-n)$. -/
theorem qWeight_eq_abqWeight {a b q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (n : ℤ) :
    qWeight a b q n = EllipticHypergeometric.abqWeight b a q (-n) := by
  rw [← ellipticFibWeight_zero_nome, ellipticFibWeight_eq_ellipticSYWeight_neg ha hb hq 0 n]
  exact EllipticHypergeometric.ellipticWeight_zero_nome b a q (-n)

/-- Bridge between `aqWeight` and `EllipticHypergeometric.bqWeight`:
$w_n^f(a; q) = W_{(a; q)}(-n)$. -/
theorem aqWeight_eq_bqWeight (a q : ℂ) (n : ℤ) :
    aqWeight a q n = EllipticHypergeometric.bqWeight a q (-n) := by
  rw [aqWeight_def, EllipticHypergeometric.bqWeight_def, cpow_neg_add_one, cpow_neg_add_two,
    ← Int.cast_neg, Complex.cpow_intCast]

/-- Bridge between `bqWeight` and `EllipticHypergeometric.aqWeight`:
$w_n^f(b; q) = W_{b; q}(-n)$. -/
theorem bqWeight_eq_aqWeight (b q : ℂ) (n : ℤ) :
    bqWeight b q n = EllipticHypergeometric.aqWeight b q (-n) := by
  rw [bqWeight_def, EllipticHypergeometric.aqWeight_def,
    show q ^ (2 * -(n : ℂ) + 1) = q ^ (1 - 2 * n) by
      rw [show (2 * -(n : ℂ) + 1 : ℂ) = ((1 - 2 * n : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast],
    neg_neg, Complex.cpow_intCast]

private theorem cocompact_eq_comap_norm_complex : Filter.cocompact ℂ = comap norm atTop :=
  (comap_norm_atTop (E := ℂ)).trans (Metric.cobounded_eq_cocompact (α := ℂ)) |>.symm

/-- As $b \to 0$ ($b \ne 0$), $w_n^f(a, b; q) \to w_n^f(a; q)$ for $a, q \ne 0$. -/
theorem tendsto_qWeight_zero_right {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℤ)
    (h1 : 1 - a * q ^ (1 - n) ≠ 0) (h2 : 1 - a * q ^ (2 - n) ≠ 0) :
    Tendsto (fun b : ℂ ↦ qWeight a b q n) (𝓝[≠] 0) (𝓝 (aqWeight a q n)) := by
  rw [aqWeight_eq_bqWeight a q n]
  have hb1 : 1 - a * q ^ (-(n : ℂ) + 1) ≠ 0 := by rwa [cpow_neg_add_one]
  have hb2 : 1 - a * q ^ (-(n : ℂ) + 2) ≠ 0 := by rwa [cpow_neg_add_two]
  exact ((EllipticHypergeometric.tendsto_abqWeight_zero_left (-n) hb1 hb2).mono_left
    nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono
      fun b hb ↦ (qWeight_eq_abqWeight ha hb hq n).symm)

/-- As $\lVert b \rVert \to \infty$, $w_n^f(a, b; q) \to w_n^f(a; q)$ for $q \ne 0$. -/
theorem tendsto_qWeight_atTop_right (a : ℂ) {q : ℂ} (hq : q ≠ 0) (n : ℤ)
    (h1 : 1 - a * q ^ (1 - n) ≠ 0) (h2 : 1 - a * q ^ (2 - n) ≠ 0) :
    Tendsto (fun b : ℂ ↦ qWeight a b q n) (comap norm atTop) (𝓝 (aqWeight a q n)) := by
  rw [← cocompact_eq_comap_norm_complex]
  by_cases ha : a = 0
  · subst ha
    have haq0 : aqWeight 0 q n = q ^ (-n) := by simp [aqWeight_def]
    rw [haq0, ← Complex.cpow_intCast, Int.cast_neg]
    exact (EllipticHypergeometric.tendsto_aqWeight_cobounded_left hq (-n)).congr fun b ↦
      (bqWeight_eq_aqWeight b q n).symm.trans (by simp [qWeight_def, bqWeight_def])
  · rw [aqWeight_eq_bqWeight a q n]
    have hb1 : 1 - a * q ^ (-(n : ℂ) + 1) ≠ 0 := by rwa [cpow_neg_add_one]
    have hb2 : 1 - a * q ^ (-(n : ℂ) + 2) ≠ 0 := by rwa [cpow_neg_add_two]
    exact (EllipticHypergeometric.tendsto_abqWeight_cobounded_left ha hq (-n) hb1 hb2).congr'
      (Filter.Eventually.mono (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
        fun b hb ↦ (qWeight_eq_abqWeight ha hb hq n).symm)

/-- As $a \to 0$, $w_n^f(a, b; q) \to w_n^f(b; q)$ for $b, q \ne 0$ when $1 - b q \ne 0$. -/
theorem tendsto_qWeight_zero_left {b q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (hbq : 1 - b * q ≠ 0)
    (n : ℤ) :
    Tendsto (fun a : ℂ ↦ qWeight a b q n) (𝓝 0) (𝓝 (bqWeight b q n)) := by
  have hne : Tendsto (fun a : ℂ ↦ qWeight a b q n) (𝓝[≠] 0) (𝓝 (bqWeight b q n)) := by
    rw [bqWeight_eq_aqWeight b q n]
    exact (EllipticHypergeometric.tendsto_abqWeight_zero_right hb hq hbq (-n)).congr'
      (eventually_mem_nhdsWithin.mono fun a ha ↦ (qWeight_eq_abqWeight ha hb hq n).symm)
  rw [show bqWeight b q n = qWeight 0 b q n by simp [qWeight_def, bqWeight_def]] at hne ⊢
  exact (continuousWithinAt_compl_self.mp hne).tendsto

/-- As $\lVert a \rVert \to \infty$, $w_n^f(a, b; q) \to w_n^f(b; q)$ for $b, q \ne 0$ when
$1 - b q \ne 0$. -/
theorem tendsto_qWeight_atTop_left {b q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (hbq : 1 - b * q ≠ 0)
    (n : ℤ) :
    Tendsto (fun a : ℂ ↦ qWeight a b q n) (comap norm atTop) (𝓝 (bqWeight b q n)) := by
  rw [← cocompact_eq_comap_norm_complex, bqWeight_eq_aqWeight b q n]
  exact (EllipticHypergeometric.tendsto_abqWeight_cobounded_right hq hbq (-n)).congr'
    (Filter.Eventually.mono (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
      fun a ha ↦ (qWeight_eq_abqWeight ha hb hq n).symm)

/-- As $b \to 0$, $w_n^f(b; q) \to q^n$ for $q \ne 0$. -/
theorem tendsto_bqWeight_zero {q : ℂ} (hq : q ≠ 0) (n : ℤ) :
    Tendsto (fun b : ℂ ↦ bqWeight b q n) (𝓝 0) (𝓝 (q ^ n)) := by
  have hq2n : q ^ (1 - 2 * n) = q / q ^ (2 * n) := by
    rw [sub_eq_add_neg, zpow_add₀ hq, zpow_one, zpow_neg, div_eq_mul_inv]
  have hc : ContinuousAt (fun b : ℂ ↦ (1 - b * (q / q ^ (2 * n))) / (1 - b * q) * q ^ n) 0 := by
    fun_prop (disch := norm_num)
  simpa [bqWeight_def, hq2n] using hc.tendsto

/-- As $\lVert a \rVert \to \infty$, $w_n^f(a; q) \to q^n$ for $q \ne 0$. -/
theorem tendsto_aqWeight_atTop {q : ℂ} (hq : q ≠ 0) (n : ℤ) :
    Tendsto (fun a : ℂ ↦ aqWeight a q n) (comap norm atTop) (𝓝 (q ^ n)) := by
  rw [← cocompact_eq_comap_norm_complex,
    show q ^ n = q ^ (-(-(n : ℂ))) by rw [neg_neg, Complex.cpow_intCast]]
  exact (EllipticHypergeometric.tendsto_bqWeight_cobounded_left hq (-n)).congr
    fun a ↦ (aqWeight_eq_bqWeight a q n).symm

/-- Simultaneous $(a, b) = (t^2, t) \to (0, 0)$ ($t \ne 0$) limit of `qWeight` (Special case 4):
$w_n^f(t^2, t; q) \to q^n$. -/
theorem tendsto_qWeight_joint_zero (q : ℂ) (n : ℤ) :
    Tendsto (fun t : ℂ ↦ qWeight (t ^ 2) t q n) (𝓝[≠] 0) (𝓝 (q ^ n)) := by
  let g : ℂ → ℂ := fun t ↦
    ((1 - t ^ 2 * q) * (1 - t ^ 2 * q ^ 2) * (1 - t * q ^ (1 - 2 * n)) * (1 - t * q) * (1 - t)) /
      ((1 - t ^ 2 * q ^ (1 - n)) * (1 - t ^ 2 * q ^ (2 - n)) * (1 - t * q) *
        (1 - t * q ^ (1 + n)) * (1 - t * q ^ n)) * q ^ n
  have hg : ContinuousAt g 0 := by dsimp only [g]; fun_prop (disch := norm_num)
  refine (show g 0 = q ^ n by simp [g]) ▸ (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [g]; rw [qWeight_def, show t ^ 2 * q / t = t * q by field_simp [ht],
    show t ^ 2 / t = t by field_simp [ht],
    show t ^ 2 * q ^ (1 + n) / t = t * q ^ (1 + n) by field_simp [ht],
    show t ^ 2 * q ^ n / t = t * q ^ n by field_simp [ht]]

end SpecialCases

/-! ### Joint Non-Vacuity Witness on `ℂ` -/

section NonVacuity

/-- Joint non-vacuity witness on `ℂ` at $(a, b, q, p) = (1/5, 1/3, 1/2, 1/101)$ verifying
nonvanishing weights, $f_3 \notin \{0, 1\}$, and all denominator hypotheses of
`ellipticNumber_add_mul_ellipticSYWeight` and `ellipticNumber_add_mul_ellipticSYWeight_int`. -/
theorem exists_nondegenerate_elliptic_witness :
    let a : ℂ := 1 / 5
    let b : ℂ := 1 / 3
    let q : ℂ := 1 / 2
    let p : ℂ := 1 / 101
    ‖p‖ < 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ q ≠ 0 ∧
      ellipticFibWeight a b q p 1 ≠ 0 ∧
      ellipticFib a b q p 3 ≠ 0 ∧ ellipticFib a b q p 3 ≠ 1 ∧
      ellipticSYWeight a b q p 1 ≠ 0 ∧
      ellipticNumber a b q p 1 = 1 ∧ ellipticNumber a b q p 2 ≠ 0 ∧
      (TauCeti.qTheta p q ≠ 0 ∧ TauCeti.qTheta p (a * q) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((1 : ℤ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((1 : ℤ) - 1) / b) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((1 : ℤ) + 2)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (1 : ℤ) / b) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ (2 * (1 : ℤ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (b * q ^ ((2 : ℤ) + 1)) ≠ 0 ∧
        TauCeti.qTheta p (a * q ^ ((2 : ℤ) - 1) / b) ≠ 0) := by
  dsimp only
  have hq : TauCeti.qTheta (1 / 101 : ℂ) (1 / 2) ≠ 0 := qTheta_101_mem_ne 1 1 1
  have ha1 : TauCeti.qTheta (1 / 101 : ℂ) ((1 / 5) * (1 / 2)) ≠ 0 := qTheta_101_mem_ne 1 5 1
  have ha3 : TauCeti.qTheta (1 / 101 : ℂ) ((1 / 5) * (1 / 2) ^ (2 * (1 : ℤ) + 1)) ≠ 0 :=
    qTheta_101_mem_ne 1 5 3
  have hb2 : TauCeti.qTheta (1 / 101 : ℂ) ((1 / 3) * (1 / 2) ^ 2) ≠ 0 := qTheta_101_mem_ne 1 3 2
  have hb3 : TauCeti.qTheta (1 / 101 : ℂ) ((1 / 3) * (1 / 2) ^ ((1 : ℤ) + 2)) ≠ 0 :=
    qTheta_101_mem_ne 1 3 3
  have hab0 : TauCeti.qTheta (1 / 101 : ℂ) ((1 / 5 : ℂ) / (1 / 3)) ≠ 0 := qTheta_101_mem_ne 3 5 0
  have hab1 : TauCeti.qTheta (1 / 101 : ℂ) ((1 / 5) * (1 / 2) / (1 / 3)) ≠ 0 :=
    qTheta_101_mem_ne 3 5 1
  have hw1_pos : ∃ r : ℝ, 0 < r ∧
      ellipticFibWeight (1 / 5) (1 / 3) (1 / 2) (1 / 101) 1 = r := by
    let t (w : ℝ) := TauCeti.qTheta (1 / 101 : ℝ) w
    let numR := t (1 / 10) * t (1 / 20) * t (2 / 3) * t (3 / 10) * t (3 / 5)
    let denR := t (1 / 5) * t (1 / 10) * t (1 / 6) * t (3 / 20) * t (3 / 10)
    have hnum : 0 < numR := mul_pos (mul_pos (mul_pos (mul_pos (qTheta_101_real_pos 1 5 1)
      (qTheta_101_real_pos 1 5 2)) (qTheta_101_real_pos 1 3 (-1)))
      (qTheta_101_real_pos 3 5 1)) (qTheta_101_real_pos 3 5 0)
    have hden : 0 < denR := mul_pos (mul_pos (mul_pos (mul_pos (qTheta_101_real_pos 1 5 0)
      (qTheta_101_real_pos 1 5 1)) (qTheta_101_real_pos 1 3 1))
      (qTheta_101_real_pos 3 5 2)) (qTheta_101_real_pos 3 5 1)
    have hofR (w : ℝ) : TauCeti.qTheta (1 / 101 : ℂ) (w : ℂ) = ((t w : ℝ) : ℂ) := by
      simpa [t] using ofReal_qTheta (p := (1 / 101 : ℝ)) (w := w) (by norm_num)
    refine ⟨numR / denR * (1 / 2), mul_pos (div_pos hnum hden) (by norm_num), ?_⟩
    dsimp only [numR, denR]; push_cast; simp_rw [← hofR]; rw [ellipticFibWeight_def]; push_cast
    norm_num
  obtain ⟨r, hrpos, hr_eq⟩ := hw1_pos
  have hw1_ne : ellipticFibWeight (1 / 5) (1 / 3) (1 / 2) (1 / 101) 1 ≠ 0 := by
    rw [hr_eq]; exact_mod_cast hrpos.ne'
  have hfib3_ne0 : ellipticFib (1 / 5) (1 / 3) (1 / 2) (1 / 101) 3 ≠ 0 := by
    rw [ellipticFib_three, hr_eq]; exact_mod_cast (by linarith : (1 : ℝ) + r ≠ 0)
  have hfib3_ne1 : ellipticFib (1 / 5) (1 / 3) (1 / 2) (1 / 101) 3 ≠ 1 := by
    rw [ellipticFib_three]; exact fun h ↦ hw1_ne (add_eq_left.mp h)
  have hSY1_ne : ellipticSYWeight (1 / 5) (1 / 3) (1 / 2) (1 / 101) 1 ≠ 0 := by
    rw [ellipticSYWeight_def,
      show (2 * (1 : ℂ) + 1 : ℂ) = (3 : ℤ) by norm_num, Complex.cpow_intCast,
      show ((1 : ℂ) + 1 : ℂ) = (2 : ℕ) by norm_num, Complex.cpow_natCast,
      show ((1 : ℂ) + 2 : ℂ) = (3 : ℤ) by norm_num, Complex.cpow_intCast,
      show ((1 : ℂ) - 1 : ℂ) = 0 by norm_num, Complex.cpow_zero, mul_one, Complex.cpow_one]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero ha3 (qTheta_101_mem_ne 1 3 1)) hb2) (qTheta_101_mem_ne 3 5 (-1))) hab0)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hb2) hb3) hab0) hab1)) (by norm_num)
  have henum1 : ellipticNumber (1 / 5) (1 / 3) (1 / 2) (1 / 101) 1 = 1 :=
    ellipticNumber_one (mul_ne_zero (mul_ne_zero (mul_ne_zero hq ha1) hb2) hab0)
  have henum2 : ellipticNumber (1 / 5) (1 / 3) (1 / 2) (1 / 101) 2 ≠ 0 := by
    rw [ellipticNumber_def, show ((2 : ℂ) + 1 : ℂ) = (3 : ℤ) by norm_num, Complex.cpow_intCast,
      show ((2 : ℂ) - 1 : ℂ) = 1 by norm_num, Complex.cpow_one]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (qTheta_101_mem_ne 1 1 2)
      (qTheta_101_mem_ne 1 5 2)) hb2) hab0)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hq ha1) hb3) hab1)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    hw1_ne, hfib3_ne0, hfib3_ne1, hSY1_ne, henum1, henum2,
    hq, ha1, by simpa using hb2, by simpa using hab0, hb3, by simpa using hab1, ha3,
    by simpa using hb3, by simpa using hab1⟩

end NonVacuity

end Papers.arxiv_2301_08016
