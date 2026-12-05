module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2304_06316.Defs

import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Modular Transformations of Dedekind $\eta$ and Jacobi $\vartheta$ at Farey Cusps

This module establishes the cusp-coordinate modular transformation formulas for the Dedekind
$\eta$-function and Jacobi odd $\vartheta$-function in Section 2 of
`main.tex` (`arXiv:2304.06316v1`) under standard Lean axioms:

1. **Cusp Coordinates and Dedekind Multiplier**: `tauOne`, `tauTwo`, `chiFactor`, `cpow_I_neg_half`.
2. **Dedekind $\eta$ Product and General Modular Transformation**: `eta_eq_qPochhammerInf`,
   `eta_neg_one_div`, `eta_tauOne_eq`, `qPochhammerInf_tauOne_eq`,
   `inv_pow_qPochhammerInf_tauOne_eq`.
3. **Jacobi Odd $\vartheta$ Product, Modular Transformation, and Elliptic Shifts**:
   `jacobiOddTheta`, `jacobiOddTheta_eq_jacobiTheta₂`, `jacobiOddTheta_eq_qTheta`,
   `jacobiOddTheta_eq_prod`, `jacobiOddTheta_tauOne_eq`, `jacobiOddTheta_rolon_dvd`,
   `jacobiOddTheta_rolon_not_dvd`.
-/

public section

namespace Papers.arxiv_2304_06316

open Complex Filter
open scoped BigOperators ModularForm Real Topology

/-! ### 1. Cusp Coordinates and Multiplier -/

/-- Pre-transformation Farey-arc coordinate $\tau_1 := \frac{h + i z}{p} \in \mathbb{C}$. -/
noncomputable def tauOne (h : ℤ) (p : ℕ) (z : ℂ) : ℂ :=
  ((h : ℂ) + Complex.I * z) / (p : ℂ)

/-- Definitional unfolding of `tauOne`. -/
theorem tauOne_def (h : ℤ) (p : ℕ) (z : ℂ) :
    tauOne h p z = ((h : ℂ) + Complex.I * z) / (p : ℂ) := by rfl

/-- Post-transformation Farey-arc coordinate $\tau_2 := \frac{h' + i / z}{p} \in \mathbb{C}$. -/
noncomputable def tauTwo (h' : ℤ) (p : ℕ) (z : ℂ) : ℂ :=
  ((h' : ℂ) + Complex.I / z) / (p : ℂ)

/-- Definitional unfolding of `tauTwo`. -/
theorem tauTwo_def (h' : ℤ) (p : ℕ) (z : ℂ) :
    tauTwo h' p z = ((h' : ℂ) + Complex.I / z) / (p : ℂ) := by rfl

/-- Imaginary part of `tauOne h p z`. -/
@[simp]
theorem im_tauOne (h : ℤ) (p : ℕ) (z : ℂ) :
    (tauOne h p z).im = z.re / (p : ℝ) := by
  rw [tauOne_def, div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, mul_comm,
    Complex.im_ofReal_mul]
  simp [div_eq_mul_inv, mul_comm]

/-- Imaginary part of `tauTwo h' p z`. -/
@[simp]
theorem im_tauTwo (h' : ℤ) (p : ℕ) (z : ℂ) :
    (tauTwo h' p z).im = (z.re / Complex.normSq z) / (p : ℝ) := by
  rw [tauTwo_def, div_eq_mul_inv _ (p : ℂ), ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    mul_comm _ (((p : ℝ)⁻¹ : ℝ) : ℂ), Complex.im_ofReal_mul]
  simp [div_eq_mul_inv, Complex.inv_re, mul_comm]

/-- Upper half-plane membership `0 < (tauOne h p z).im` for `0 < z.re` and `0 < p`. -/
theorem im_tauOne_pos {h : ℤ} {p : ℕ} {z : ℂ} (hz : 0 < z.re) (hp : 0 < p) :
    0 < (tauOne h p z).im := by
  rw [im_tauOne]; exact div_pos hz (Nat.cast_pos.mpr hp)

/-- Upper half-plane membership `0 < (tauTwo h' p z).im` for `0 < z.re` and `0 < p`. -/
theorem im_tauTwo_pos {h' : ℤ} {p : ℕ} {z : ℂ} (hz : 0 < z.re) (hp : 0 < p) :
    0 < (tauTwo h' p z).im := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  rw [im_tauTwo]
  exact div_pos (div_pos hz (Complex.normSq_pos.mpr hz0)) (Nat.cast_pos.mpr hp)

private lemma norm_exp_two_pi_I_lt_one_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

/-- Open unit-disk bound `‖exp(2πi τ₁)‖ < 1` for `0 < z.re` and `0 < p`. -/
theorem norm_exp_two_pi_I_tauOne_lt_one {h : ℤ} {p : ℕ} {z : ℂ} (hz : 0 < z.re) (hp : 0 < p) :
    ‖Complex.exp (2 * Real.pi * Complex.I * tauOne h p z)‖ < 1 :=
  norm_exp_two_pi_I_lt_one_of_im_pos (im_tauOne_pos hz hp)

/-- Open unit-disk bound `‖exp(2πi τ₂)‖ < 1` for `0 < z.re` and `0 < p`. -/
theorem norm_exp_two_pi_I_tauTwo_lt_one {h' : ℤ} {p : ℕ} {z : ℂ} (hz : 0 < z.re) (hp : 0 < p) :
    ‖Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z)‖ < 1 :=
  norm_exp_two_pi_I_lt_one_of_im_pos (im_tauTwo_pos hz hp)

/-- Principal-branch identity $i^{-1/2} = e^{-\pi i / 4}$. -/
theorem cpow_I_neg_half :
    (Complex.I : ℂ) ^ (-(1 / 2 : ℂ)) = Complex.exp (-Real.pi * Complex.I / 4) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]; congr 1; ring

/-- Dedekind multiplier
$\chi(h, h', p) := e^{-\pi i / 4} \omega_{h, p}^{-1} e^{-\pi i (h' - h) / (12 p)}$. -/
noncomputable def chiFactor (h h' : ℤ) (p : ℕ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I / 4) * (dedekindOmega h p)⁻¹ *
    Complex.exp (-Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ)))

/-- Definitional unfolding of `chiFactor`. -/
theorem chiFactor_def (h h' : ℤ) (p : ℕ) :
    chiFactor h h' p =
      Complex.exp (-Real.pi * Complex.I / 4) * (dedekindOmega h p)⁻¹ *
        Complex.exp (-Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ))) := by rfl

/-- Nonvanishing of `chiFactor h h' p`. -/
theorem chiFactor_ne_zero (h h' : ℤ) (p : ℕ) : chiFactor h h' p ≠ 0 := by
  rw [chiFactor_def, dedekindOmega_def]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (Complex.exp_ne_zero _)))
    (Complex.exp_ne_zero _)

/-- Unit-modulus property `‖chiFactor h h' p‖ = 1`. -/
@[simp]
theorem norm_chiFactor (h h' : ℤ) (p : ℕ) : ‖chiFactor h h' p‖ = 1 := by
  rw [chiFactor_def, norm_mul, norm_mul, norm_inv, norm_dedekindOmega, inv_one, mul_one]
  have h1 : (-Real.pi * Complex.I / 4).re = 0 := by simp [div_eq_mul_inv]
  let r : ℝ := -Real.pi * ((h' : ℝ) - (h : ℝ)) / (12 * (p : ℝ))
  have h2 : (-Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ))).re = 0 := by
    have hr : -Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ)) =
        (r : ℂ) * Complex.I := by dsimp [r]; push_cast; ring
    rw [hr, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, h1, Real.exp_zero, one_mul, Complex.norm_exp, h2, Real.exp_zero]

/-! ### 2. Dedekind $\eta$ Product and General Modular Transformation -/

/-- Product representation $\eta(\tau) = e^{2\pi i \tau / 24} (q; q)_\infty$ for
$0 < \mathrm{Im}\,\tau$ with $q = e^{2\pi i \tau}$. -/
theorem eta_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ =
      Complex.exp (2 * Real.pi * Complex.I * τ / 24) *
        TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    ← QSeries.qPochhammerInf_self_eq_tprod (norm_exp_two_pi_I_lt_one_of_im_pos hτ)]

/-- Translation law $\eta(\tau + m) = e^{\pi i m / 12} \eta(\tau)$ for $m \in \mathbb{Z}$. -/
theorem eta_add_intCast (τ : ℂ) (m : ℤ) :
    ModularForm.eta (τ + (m : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (m : ℂ) / 12) * ModularForm.eta τ := by
  have hq : Complex.exp (2 * Real.pi * Complex.I * (τ + (m : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * τ) := by
    rw [show 2 * Real.pi * Complex.I * (τ + (m : ℂ)) =
      2 * Real.pi * Complex.I * τ + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod, hq,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Principal-branch $S$-transformation $\eta(-1/\tau) = (-i\tau)^{1/2} \eta(\tau)$ on the upper
half-plane $0 < \mathrm{Im}\,\tau$. -/
theorem eta_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) = (-Complex.I * τ) ^ ((1 : ℂ) / 2) * ModularForm.eta τ := by
  have hτ0 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let z : ℂ := -2 * Real.pi * Complex.I * τ
  have hz : 0 < z.re := by
    have hre : z.re = 2 * Real.pi * τ.im := by
      dsimp [z]
      rw [show -2 * (Real.pi : ℂ) * Complex.I * τ =
        ((2 * Real.pi : ℝ) : ℂ) * (-Complex.I * τ) by push_cast; ring,
        Complex.re_ofReal_mul]
      simp
    rw [hre]; exact mul_pos (mul_pos two_pos Real.pi_pos) hτ
  have hinv := QSeries.inv_qPochhammerInf_cexp_neg_eq hz
  have hnegz : -z = 2 * Real.pi * Complex.I * τ := by dsimp [z]; ring
  have hinvz : -4 * (Real.pi : ℂ) ^ 2 / z = 2 * Real.pi * Complex.I * (-1 / τ) := by
    dsimp [z]; field_simp [hpi, Complex.I_ne_zero, hτ0]; rw [Complex.I_sq]; ring
  have hzdiv : z / (2 * Real.pi) = -Complex.I * τ := by dsimp [z]; field_simp [hpi]
  have hτ' : 0 < (-1 / τ).im := by
    simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩
  have hexp : (Real.pi : ℂ) ^ 2 / (6 * z) - z / 24 =
      -(2 * Real.pi * Complex.I * (-1 / τ) / 24) + (2 * Real.pi * Complex.I * τ / 24) := by
    dsimp [z]; field_simp [hpi, Complex.I_ne_zero, hτ0]; rw [Complex.I_sq]; ring
  rw [hnegz, hinvz, hzdiv, hexp, Complex.exp_add, Complex.exp_neg] at hinv
  set Q₁ := TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
    (Complex.exp (2 * Real.pi * Complex.I * τ))
  set Q₂ := TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ)))
    (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ)))
  set E₁ := Complex.exp (2 * Real.pi * Complex.I * τ / 24)
  set E₂ := Complex.exp (2 * Real.pi * Complex.I * (-1 / τ) / 24)
  have hq1 : Q₁ ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_exp_two_pi_I_lt_one_of_im_pos hτ) (norm_exp_two_pi_I_lt_one_of_im_pos hτ)
  have hq2 : Q₂ ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
    (norm_exp_two_pi_I_lt_one_of_im_pos hτ') (norm_exp_two_pi_I_lt_one_of_im_pos hτ')
  have h1 : E₂ ≠ 0 := Complex.exp_ne_zero _
  rw [eta_eq_qPochhammerInf hτ', eta_eq_qPochhammerInf hτ]
  change E₂ * Q₂ = (-Complex.I * τ) ^ ((1 : ℂ) / 2) * (E₁ * Q₁)
  change Q₁⁻¹ = (-Complex.I * τ) ^ ((1 : ℂ) / 2) * (E₂⁻¹ * E₁) * Q₂⁻¹ at hinv
  have hkey := congrArg (fun u ↦ u * E₂ * Q₁ * Q₂) hinv
  calc E₂ * Q₂ = Q₁⁻¹ * E₂ * Q₁ * Q₂ := by field_simp [hq1]
    _ = (-Complex.I * τ) ^ ((1 : ℂ) / 2) * (E₁ * Q₁) := by rw [hkey]; field_simp [h1, hq2]

private lemma cpow_I_half :
    (Complex.I : ℂ) ^ ((1 : ℂ) / 2) = Complex.exp (Real.pi * Complex.I / 4) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]; congr 1; ring

private lemma cpow_I_mul_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    (Complex.I * w) ^ ((1 : ℂ) / 2) =
      Complex.exp (Real.pi * Complex.I / 4) * w ^ ((1 : ℂ) / 2) := by
  have harg : Complex.I.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
    rw [Complex.arg_I]; exact ⟨by linarith, by linarith⟩
  rw [TauCeti.mul_cpow_of_arg_add_mem harg, cpow_I_half]

/-- Principal-branch factorization $(i / z)^{1/2} = e^{\pi i / 4} (z^{1/2})^{-1}$ on
$\mathrm{Re}\,z > 0$. -/
theorem cpow_I_div_eq {z : ℂ} (hz : 0 < z.re) :
    (Complex.I / z) ^ ((1 : ℂ) / 2) =
      Complex.exp (Real.pi * Complex.I / 4) * (z ^ ((1 : ℂ) / 2))⁻¹ := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hre_inv : 0 < z⁻¹.re := by
    rw [Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.mpr hz0)
  have harg_ne : z.arg ≠ Real.pi := by
    have ha := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))).2
    linarith [Real.pi_pos]
  rw [div_eq_mul_inv, cpow_I_mul_of_re_pos hre_inv, Complex.inv_cpow _ _ harg_ne]

private lemma euclidean_cusp_w_re_pos {q p : ℕ} (hq : 0 < q) (hp : 0 < p) {z : ℂ}
    (hz : 0 < z.re) :
    0 < ((p : ℂ) * z / ((q : ℂ) + Complex.I * z)).re := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hden : (q : ℂ) + Complex.I * z ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  set w : ℂ := (p : ℂ) * z / ((q : ℂ) + Complex.I * z)
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero hp0 hz0) hden
  have hinv : w⁻¹ = ((q : ℝ) / (p : ℝ) : ℝ) * z⁻¹ + Complex.I * ((p : ℝ)⁻¹ : ℝ) := by
    dsimp [w]; push_cast; field_simp [hp0, hz0, hden]
  have hre_winv : 0 < w⁻¹.re := by
    rw [hinv, add_re, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re]
    have hqp : 0 < (q : ℝ) / (p : ℝ) := div_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hp)
    have hzr : 0 < z.re / Complex.normSq z := div_pos hz (Complex.normSq_pos.mpr hz0)
    linarith [mul_pos hqp hzr]
  have hw_re : w.re = w⁻¹.re * Complex.normSq w := by
    rw [Complex.inv_re, div_mul_cancel₀ _ (Complex.normSq_pos.mpr hw0).ne']
  rw [hw_re]; exact mul_pos hre_winv (Complex.normSq_pos.mpr hw0)

private lemma euclidean_cpow_step {q p : ℕ} (hq : 0 < q) (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    ((-Complex.I * tauOne (q : ℤ) p z) ^ ((1 : ℂ) / 2))⁻¹ *
        (Complex.I / ((p : ℂ) * z / ((q : ℂ) + Complex.I * z))) ^ ((1 : ℂ) / 2) =
      Complex.exp (Real.pi * Complex.I / 4) * (Complex.I / z) ^ ((1 : ℂ) / 2) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  set w : ℂ := (p : ℂ) * z / ((q : ℂ) + Complex.I * z)
  have hw_re : 0 < w.re := euclidean_cusp_w_re_pos hq hp hz
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
  set A : ℂ := Complex.I / z
  set B : ℂ := -Complex.I * tauOne (q : ℤ) p z
  have hA_im : 0 < A.im := by
    dsimp [A]; rw [div_eq_mul_inv, Complex.I_mul_im, Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr hz0)
  have hB_re : 0 < B.re := by
    have hBeq : B = (z - Complex.I * (q : ℂ)) * (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
      dsimp [B]; rw [tauOne_def]; push_cast; field_simp [hp0]; ring_nf; rw [Complex.I_sq]; ring
    rw [hBeq, mul_comm, Complex.re_ofReal_mul]
    simp only [sub_re, mul_re, I_re, natCast_re, zero_mul, I_im, natCast_im, mul_zero, sub_self,
      sub_zero]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hp)) hz
  have hA0 : A ≠ 0 := fun h0 ↦ by simp [h0] at hA_im
  have hB0 : B ≠ 0 := fun h0 ↦ by simp [h0] at hB_re
  have hden : (q : ℂ) + Complex.I * z ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hAB : A * B = w⁻¹ := by
    dsimp [A, B, w]; rw [tauOne_def]; push_cast; field_simp [hz0, hp0, hden]
    rw [Complex.I_sq]; ring
  have hAB_re : 0 < (A * B).re := by
    rw [hAB, Complex.inv_re]; exact div_pos hw_re (Complex.normSq_pos.mpr hw0)
  have hargAB : A.arg + B.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hA1 : 0 ≤ A.arg := Complex.arg_nonneg_iff.mpr hA_im.le
    have hA2 : A.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hA_im.ne')
    have hB12 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hB_re))
    refine ⟨by linarith, ?_⟩
    by_contra! hgt
    have hcos_nonpos : Real.cos (A.arg + B.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
    have hpolar : A * B = ((‖A‖ * ‖B‖ : ℝ) : ℂ) *
        Complex.exp (((A.arg + B.arg : ℝ) : ℂ) * Complex.I) := by
      calc A * B
          = (↑‖A‖ * Complex.exp (↑A.arg * Complex.I)) *
              (↑‖B‖ * Complex.exp (↑B.arg * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
        _ = ((‖A‖ * ‖B‖ : ℝ) : ℂ) *
              Complex.exp (((A.arg + B.arg : ℝ) : ℂ) * Complex.I) := by
            push_cast; rw [add_mul, Complex.exp_add]; ring
    have hre_eq : (A * B).re = (‖A‖ * ‖B‖) * Real.cos (A.arg + B.arg) := by
      rw [hpolar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hpos_norm : 0 < ‖A‖ * ‖B‖ := mul_pos (norm_pos_iff.mpr hA0) (norm_pos_iff.mpr hB0)
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos_norm.le hcos_nonpos]
  have hcpowAB : w⁻¹ ^ ((1 : ℂ) / 2) = A ^ ((1 : ℂ) / 2) * B ^ ((1 : ℂ) / 2) := by
    rw [← hAB, TauCeti.mul_cpow_of_arg_add_mem hargAB]
  have hcpowIw : (Complex.I / w) ^ ((1 : ℂ) / 2) =
      Complex.exp (Real.pi * Complex.I / 4) * w⁻¹ ^ ((1 : ℂ) / 2) := by
    rw [div_eq_mul_inv, cpow_I_mul_of_re_pos (by rwa [← hAB])]
  have hBpow0 : B ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hB0]; exact Complex.exp_ne_zero _
  rw [hcpowIw, hcpowAB]; field_simp [hBpow0]

private lemma euclidean_chiFactor_step {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (hcop : Nat.Coprime q p) {h' k : ℤ} (hk : k * (p : ℤ) = (q : ℤ) * h' + 1) :
    Complex.exp (Real.pi * Complex.I / 4) * chiFactor (-(p : ℤ)) k q =
      chiFactor (q : ℤ) h' p := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hrec := GaussSum.dedekindSum_reciprocity hq hp hcop
  have hneg := GaussSum.dedekindSum_neg_left (p : ℤ) (q : ℤ)
  have hkQ : (k : ℚ) = ((q : ℚ) * (h' : ℚ) + 1) / (p : ℚ) := by
    rw [eq_div_iff hpQ]; exact_mod_cast hk
  have hrat : -(GaussSum.dedekindSum (-(p : ℤ)) (q : ℤ) : ℚ) -
        ((k : ℚ) - (-(p : ℤ) : ℚ)) / (12 * (q : ℚ)) =
      -1 / 4 - (GaussSum.dedekindSum (q : ℤ) (p : ℤ) : ℚ) -
        ((h' : ℚ) - (q : ℚ)) / (12 * (p : ℚ)) := by
    rw [hneg, neg_neg]
    have hs : (GaussSum.dedekindSum (p : ℤ) (q : ℤ) : ℚ) =
        -1 / 4 - (GaussSum.dedekindSum (q : ℤ) (p : ℤ) : ℚ) +
          ((q : ℚ) ^ 2 + (p : ℚ) ^ 2 + 1) / (12 * (q : ℚ) * (p : ℚ)) := by linarith
    rw [hs, hkQ]; push_cast; field_simp [hqQ, hpQ]; ring
  have hC : -((GaussSum.dedekindSum (-(p : ℤ)) (q : ℤ) : ℚ) : ℂ) -
        ((k : ℂ) - (-(p : ℤ) : ℂ)) / (12 * (q : ℂ)) =
      -1 / 4 - ((GaussSum.dedekindSum (q : ℤ) (p : ℤ) : ℚ) : ℂ) -
        ((h' : ℂ) - (q : ℂ)) / (12 * (p : ℂ)) := by exact_mod_cast hrat
  rw [chiFactor_def, chiFactor_def, dedekindOmega_def, dedekindOmega_def, ← Complex.exp_neg,
    ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast at hC ⊢
  linear_combination (Real.pi : ℂ) * Complex.I * hC

private lemma chiFactor_add_mul_left (h h' m : ℤ) (p : ℕ) (hp : 0 < p) :
    chiFactor (h + m * (p : ℤ)) h' p =
      Complex.exp (Real.pi * Complex.I * (m : ℂ) / 12) * chiFactor h h' p := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hd : dedekindOmega (h + m * (p : ℤ)) p = dedekindOmega h p := by
    rw [dedekindOmega_def, dedekindOmega_def, GaussSum.dedekindSum_add_mul]
  have he : Complex.exp (-Real.pi * Complex.I * ((h' : ℂ) - ((h + m * (p : ℤ) : ℤ) : ℂ)) /
        (12 * (p : ℂ))) =
      Complex.exp (Real.pi * Complex.I * (m : ℂ) / 12) *
        Complex.exp (-Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hp0]; ring
  rw [chiFactor_def, chiFactor_def, hd, he]; ring

private lemma chiFactor_add_mul_right (h h' m : ℤ) (p : ℕ) (hp : 0 < p) :
    chiFactor h (h' + m * (p : ℤ)) p =
      Complex.exp (-Real.pi * Complex.I * (m : ℂ) / 12) * chiFactor h h' p := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he : Complex.exp (-Real.pi * Complex.I * (((h' + m * (p : ℤ) : ℤ) : ℂ) - (h : ℂ)) /
        (12 * (p : ℂ))) =
      Complex.exp (-Real.pi * Complex.I * (m : ℂ) / 12) *
        Complex.exp (-Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hp0]; ring
  rw [chiFactor_def, chiFactor_def, he]; ring

private lemma tauOne_add_mul (h m : ℤ) {p : ℕ} (hp : 0 < p) (z : ℂ) :
    tauOne (h + m * (p : ℤ)) p z = tauOne h p z + (m : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [tauOne_def, tauOne_def]; push_cast; field_simp [hp0]; ring

private lemma tauTwo_add_mul (h' m : ℤ) {p : ℕ} (hp : 0 < p) (z : ℂ) :
    tauTwo (h' + m * (p : ℤ)) p z = tauTwo h' p z + (m : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [tauTwo_def, tauTwo_def]; push_cast; field_simp [hp0]; ring

private lemma euclidean_cusp_reduction {p : ℕ} (hp1 : 1 < p) {h h' : ℤ}
    (hh' : h * h' ≡ -1 [ZMOD (p : ℤ)]) {z : ℂ} (hz : 0 < z.re) :
    ∃ (q : ℕ) (m k : ℤ) (w : ℂ),
      w = (p : ℂ) * z / ((q : ℂ) + Complex.I * z) ∧
        h = (q : ℤ) + m * (p : ℤ) ∧ 0 < q ∧ q < p ∧ Nat.Coprime q p ∧
        k * (p : ℤ) = (q : ℤ) * h' + 1 ∧ (-(p : ℤ)) * k ≡ -1 [ZMOD (q : ℤ)] ∧
        0 < w.re ∧ -1 / tauOne (q : ℤ) p z = tauOne (-(p : ℤ)) q w ∧
        tauTwo k q w = tauTwo h' p z ∧ tauOne (q : ℤ) p z * w = z := by
  have hp : 0 < p := by omega
  set h₀ : ℤ := h % (p : ℤ)
  set m : ℤ := h / (p : ℤ)
  have hh_decomp : h = h₀ + m * (p : ℤ) := by
    dsimp [h₀, m]; linarith [Int.emod_add_mul_ediv h (p : ℤ)]
  have hh0_mod : h₀ * h' ≡ -1 [ZMOD (p : ℤ)] :=
    ((Int.mod_modEq h (p : ℤ)).mul_right h').trans hh'
  have hh0_nonneg : 0 ≤ h₀ := Int.emod_nonneg h (by omega)
  have hh0_lt : h₀ < (p : ℤ) := Int.emod_lt_of_pos h (by omega)
  have hh0_ne0 : h₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hh0_mod
    have hdvd : (p : ℤ) ∣ 1 := by simpa using hh0_mod.symm.dvd
    have hle : p ≤ 1 := Int.le_of_ofNat_le_ofNat (Int.le_of_dvd zero_lt_one hdvd)
    omega
  set q : ℕ := h₀.toNat
  have hq_cast : (q : ℤ) = h₀ := Int.toNat_of_nonneg hh0_nonneg
  have hq_pos : 0 < q := by omega
  have hq_lt : q < p := by omega
  obtain ⟨k, hk_sub⟩ := Int.modEq_iff_dvd.mp hh0_mod.symm
  have hk : k * (p : ℤ) = (q : ℤ) * h' + 1 := by rw [hq_cast]; linarith
  have hcop : Nat.Coprime q p := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rw [← Int.gcd_natCast_natCast]
    have hdvd1 : (Int.gcd (q : ℤ) (p : ℤ) : ℤ) ∣ 1 := by
      have h1 : (Int.gcd (q : ℤ) (p : ℤ) : ℤ) ∣ (q : ℤ) * h' :=
        dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _
      have h2 : (Int.gcd (q : ℤ) (p : ℤ) : ℤ) ∣ k * (p : ℤ) :=
        dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _
      have hsub := dvd_sub h2 h1
      rwa [hk, add_sub_cancel_left] at hsub
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd1)
  have hk_mod : (-(p : ℤ)) * k ≡ -1 [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨h', by linarith⟩
  let w : ℂ := (p : ℂ) * z / ((q : ℂ) + Complex.I * z)
  have hw_re : 0 < w.re := euclidean_cusp_w_re_pos hq_pos hp hz
  have hden : (q : ℂ) + Complex.I * z ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  refine ⟨q, m, k, w, rfl, by rwa [hq_cast], hq_pos, hq_lt, hcop, hk, hk_mod, hw_re, ?_, ?_, ?_⟩
  · rw [tauOne_def, tauOne_def]; dsimp [w]; push_cast; field_simp [hp0, hq0, hden]; ring
  · have hkC : (k : ℂ) * (p : ℂ) = (q : ℂ) * (h' : ℂ) + 1 := by exact_mod_cast hk
    rw [tauTwo_def, tauTwo_def]; dsimp [w]; field_simp [hp0, hq0, hz0, hden]
    linear_combination z * hkC + z * Complex.I_sq
  · rw [tauOne_def]; dsimp [w]; push_cast; field_simp [hp0, hden]

/-- General Farey-cusp modular transformation of Dedekind's $\eta$-function: for $p > 0$,
$h h' \equiv -1 \pmod p$, and $\mathrm{Re}\,z > 0$,
$\eta(\tau_1) = (i / z)^{1/2} \chi(h, h', p) \eta(\tau_2)$. -/
theorem eta_tauOne_eq {p : ℕ} (hp : 0 < p) {h h' : ℤ} (hh' : h * h' ≡ -1 [ZMOD (p : ℤ)])
    {z : ℂ} (hz : 0 < z.re) :
    ModularForm.eta (tauOne h p z) =
      (Complex.I / z) ^ ((1 : ℂ) / 2) * chiFactor h h' p * ModularForm.eta (tauTwo h' p z) := by
  induction p using Nat.strongRecOn generalizing h h' z with
  | ind p ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with rfl | hp1
    · change ModularForm.eta (tauOne h 1 z) = _
      have h1 : tauOne h 1 z = tauOne 0 1 z + (h : ℂ) := by
        simpa using tauOne_add_mul 0 h zero_lt_one z
      have h2 : tauTwo h' 1 z = tauTwo 0 1 z + (h' : ℂ) := by
        simpa using tauTwo_add_mul 0 h' zero_lt_one z
      have hc1 : chiFactor h h' 1 =
          Complex.exp (Real.pi * Complex.I * (h : ℂ) / 12) *
            Complex.exp (-Real.pi * Complex.I * (h' : ℂ) / 12) * chiFactor 0 0 1 := by
        calc chiFactor h h' 1
            = chiFactor (0 + h * ((1 : ℕ) : ℤ)) (0 + h' * ((1 : ℕ) : ℤ)) 1 := by simp
          _ = Complex.exp (Real.pi * Complex.I * (h : ℂ) / 12) *
                (Complex.exp (-Real.pi * Complex.I * (h' : ℂ) / 12) * chiFactor 0 0 1) := by
              rw [chiFactor_add_mul_left _ _ _ 1 zero_lt_one,
                chiFactor_add_mul_right _ _ _ 1 zero_lt_one]
          _ = _ := by ring
      have hbase : ModularForm.eta (tauOne 0 1 z) =
          (Complex.I / z) ^ ((1 : ℂ) / 2) * chiFactor 0 0 1 * ModularForm.eta (tauTwo 0 1 z) := by
        have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
        have hinv_tau : -1 / tauTwo 0 1 z = tauOne 0 1 z := by
          rw [tauOne_def, tauTwo_def]; simp only [Int.cast_zero, zero_add, Nat.cast_one, div_one]
          field_simp [Complex.I_ne_zero, hz0]; rw [Complex.I_sq]
        have hS := eta_neg_one_div (im_tauTwo_pos hz zero_lt_one (h' := 0))
        rw [hinv_tau] at hS
        have hmt : -Complex.I * tauTwo 0 1 z = z⁻¹ := by
          rw [tauTwo_def]; simp only [Int.cast_zero, zero_add, Nat.cast_one, div_one]
          field_simp [hz0]; rw [Complex.I_sq]; ring
        have harg_ne : z.arg ≠ Real.pi := by
          have ha := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))).2
          linarith [Real.pi_pos]
        have hchi0 : chiFactor 0 0 1 = Complex.exp (-Real.pi * Complex.I / 4) := by
          simp [chiFactor_def]
        rw [hS, hmt, Complex.inv_cpow _ _ harg_ne, cpow_I_div_eq hz, hchi0]
        have hexp1 : Complex.exp (Real.pi * Complex.I / 4) *
            Complex.exp (-Real.pi * Complex.I / 4) = 1 := by
          rw [← Complex.exp_add, show Real.pi * Complex.I / 4 + (-Real.pi * Complex.I / 4) = 0 by
            ring, Complex.exp_zero]
        linear_combination (z ^ ((1 : ℂ) / 2))⁻¹ * ModularForm.eta (tauTwo 0 1 z) * hexp1.symm
      rw [h1, eta_add_intCast, h2, eta_add_intCast, hc1, hbase]
      have hexph' : Complex.exp (-Real.pi * Complex.I * (h' : ℂ) / 12) *
          Complex.exp (Real.pi * Complex.I * (h' : ℂ) / 12) = 1 := by
        rw [← Complex.exp_add, show -Real.pi * Complex.I * (h' : ℂ) / 12 +
          Real.pi * Complex.I * (h' : ℂ) / 12 = 0 by ring, Complex.exp_zero]
      linear_combination -Complex.exp (Real.pi * Complex.I * (h : ℂ) / 12) *
        (Complex.I / z) ^ ((1 : ℂ) / 2) * chiFactor 0 0 1 *
        ModularForm.eta (tauTwo 0 1 z) * hexph'
    · obtain ⟨q, m, k, w, hw_def, hh_decomp, hq_pos, hq_lt, hcop, hk, hk_mod, hw_re, htau1_inv,
        htau2_eq, -⟩ := euclidean_cusp_reduction hp1 hh' hz
      have hS := eta_neg_one_div (im_tauOne_pos hz hp (h := (q : ℤ)))
      rw [htau1_inv] at hS
      have hB0 : (-Complex.I * tauOne (q : ℤ) p z) ^ ((1 : ℂ) / 2) ≠ 0 := by
        have hne : -Complex.I * tauOne (q : ℤ) p z ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
            (fun h0 ↦ by have := im_tauOne_pos hz hp (h := (q : ℤ)); simp [h0] at this)
        rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
      have heta_q : ModularForm.eta (tauOne (q : ℤ) p z) =
          ((-Complex.I * tauOne (q : ℤ) p z) ^ ((1 : ℂ) / 2))⁻¹ *
            ModularForm.eta (tauOne (-(p : ℤ)) q w) := by
        rw [hS, inv_mul_cancel_left₀ hB0]
      have hih := ih q hq_lt hq_pos hk_mod hw_re
      rw [htau2_eq] at hih
      have hstep : ModularForm.eta (tauOne (q : ℤ) p z) =
          (Complex.I / z) ^ ((1 : ℂ) / 2) * chiFactor (q : ℤ) h' p *
            ModularForm.eta (tauTwo h' p z) := by
        rw [heta_q, hih]
        calc ((-Complex.I * tauOne (q : ℤ) p z) ^ ((1 : ℂ) / 2))⁻¹ *
              ((Complex.I / w) ^ ((1 : ℂ) / 2) * chiFactor (-(p : ℤ)) k q *
                ModularForm.eta (tauTwo h' p z))
            = (((-Complex.I * tauOne (q : ℤ) p z) ^ ((1 : ℂ) / 2))⁻¹ *
                (Complex.I / w) ^ ((1 : ℂ) / 2)) *
              chiFactor (-(p : ℤ)) k q * ModularForm.eta (tauTwo h' p z) := by ring
          _ = (Complex.I / z) ^ ((1 : ℂ) / 2) *
                (Complex.exp (Real.pi * Complex.I / 4) * chiFactor (-(p : ℤ)) k q) *
                ModularForm.eta (tauTwo h' p z) := by
              rw [hw_def, euclidean_cpow_step hq_pos hp hz]; ring
          _ = _ := by rw [euclidean_chiFactor_step hq_pos hp hcop hk]
      rw [hh_decomp, tauOne_add_mul _ _ hp, eta_add_intCast,
        chiFactor_add_mul_left _ _ _ _ hp, hstep]
      ring

/-- Euler-product $(q; q)_\infty$ form of the Dedekind $\eta$ transformation at a Farey cusp:
for $p > 0$, $h h' \equiv -1 \pmod p$, and $\mathrm{Re}\,z > 0$,
$(e^{2\pi i \tau_1}; e^{2\pi i \tau_1})_\infty = (z^{1/2})^{-1} \omega_{h, p}^{-1}
e^{-\frac{\pi}{12 p}(z^{-1} - z)} (e^{2\pi i \tau_2}; e^{2\pi i \tau_2})_\infty$. -/
theorem qPochhammerInf_tauOne_eq {p : ℕ} (hp : 0 < p) {h h' : ℤ}
    (hh' : h * h' ≡ -1 [ZMOD (p : ℤ)]) {z : ℂ} (hz : 0 < z.re) :
    TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z))
        (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z)) =
      (z ^ ((1 : ℂ) / 2))⁻¹ * (dedekindOmega h p)⁻¹ *
        Complex.exp (-Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z)) *
        TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z))
          (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hη := eta_tauOne_eq hp hh' hz
  rw [eta_eq_qPochhammerInf (im_tauOne_pos hz hp),
    eta_eq_qPochhammerInf (im_tauTwo_pos hz hp), cpow_I_div_eq hz, chiFactor_def] at hη
  set E₁ := Complex.exp (2 * Real.pi * Complex.I * tauOne h p z / 24)
  set Q₁ := TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z))
    (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z))
  set Q₂ := TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z))
    (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z))
  have he1 : E₁ ≠ 0 := Complex.exp_ne_zero _
  have hexp : E₁⁻¹ * Complex.exp (Real.pi * Complex.I / 4) *
        Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (-Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z / 24) =
      Complex.exp (-Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z)) := by
    dsimp [E₁]
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, tauOne_def, tauTwo_def]
    congr 1; field_simp [hp0, hz0]; ring_nf; rw [Complex.I_sq]; ring
  calc Q₁ = E₁⁻¹ * (E₁ * Q₁) := by rw [inv_mul_cancel_left₀ he1]
    _ = (z ^ ((1 : ℂ) / 2))⁻¹ * (dedekindOmega h p)⁻¹ *
          (E₁⁻¹ * Complex.exp (Real.pi * Complex.I / 4) * Complex.exp (-Real.pi * Complex.I / 4) *
            Complex.exp (-Real.pi * Complex.I * ((h' : ℂ) - (h : ℂ)) / (12 * (p : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z / 24)) * Q₂ := by
        rw [hη]; ring
    _ = _ := by rw [hexp]

/-- $k$-colored partition generating-series transformation at a Farey cusp: for $k \in \mathbb{N}$,
$p > 0$, $h h' \equiv -1 \pmod p$, and $\mathrm{Re}\,z > 0$,
$(e^{2\pi i \tau_1}; e^{2\pi i \tau_1})_\infty^{-k} = z^{k / 2} \omega_{h, p}^k
e^{\frac{k\pi}{12 p}(z^{-1} - z)} (e^{2\pi i \tau_2}; e^{2\pi i \tau_2})_\infty^{-k}$. -/
theorem inv_pow_qPochhammerInf_tauOne_eq (k : ℕ) {p : ℕ} (hp : 0 < p) {h h' : ℤ}
    (hh' : h * h' ≡ -1 [ZMOD (p : ℤ)]) {z : ℂ} (hz : 0 < z.re) :
    (TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z))
        (Complex.exp (2 * Real.pi * Complex.I * tauOne h p z)) ^ k)⁻¹ =
      z ^ ((k : ℂ) / 2) * dedekindOmega h p ^ k *
        Complex.exp ((k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z)) *
        (TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z))
          (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z)) ^ k)⁻¹ := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  rw [qPochhammerInf_tauOne_eq hp hh' hz, mul_pow, mul_pow, mul_pow, mul_inv_rev, mul_inv_rev,
    mul_inv_rev, inv_pow, inv_inv, inv_pow, inv_inv, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  have hzpow : (z ^ ((1 : ℂ) / 2)) ^ k = z ^ ((k : ℂ) / 2) := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_nat_mul]
    congr 1; ring
  have hexpk : -((k : ℂ) * (-Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z))) =
      (k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z) := by ring
  rw [hzpow, hexpk]; ring

/-! ### 3. Jacobi Odd $\vartheta$ Series, Product, and Modular Transformation -/

/-- Jacobi odd theta series
$\vartheta(\omega; \tau) := \sum_{n \in \mathbb{Z}}
\exp(\pi i (n + \frac{1}{2})^2 \tau + 2\pi i (n + \frac{1}{2})(\omega + \frac{1}{2}))$. -/
noncomputable def jacobiOddTheta (ω τ : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
    2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 / 2))

/-- Definitional unfolding of `jacobiOddTheta`. -/
theorem jacobiOddTheta_def (ω τ : ℂ) :
    jacobiOddTheta ω τ =
      ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 / 2)) := by rfl

private lemma exp_pi_mul_I_div_two : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
  rw [show Real.pi * Complex.I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma jacobiOddTheta_term_eq (n : ℤ) (ω τ : ℂ) :
    Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 / 2)) =
      Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * ω) *
        jacobiTheta₂_term n (ω + 1 / 2 + τ / 2) τ := by
  calc Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 / 2))
      = Complex.exp (Real.pi * Complex.I / 2) *
          Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * ω) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ω + 1 / 2 + τ / 2) +
            Real.pi * Complex.I * (n : ℂ) ^ 2 * τ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    _ = _ := by rw [exp_pi_mul_I_div_two, jacobiTheta₂_term]

/-- Bridge identifying `jacobiOddTheta ω τ` with Mathlib's `jacobiTheta₂` on the upper half-plane
$0 < \mathrm{Im}\,\tau$. -/
theorem jacobiOddTheta_eq_jacobiTheta₂ (ω : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiOddTheta ω τ =
      Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * ω) *
        jacobiTheta₂ (ω + 1 / 2 + τ / 2) τ := by
  rw [jacobiOddTheta_def]
  have hsum := (hasSum_jacobiTheta₂_term (ω + 1 / 2 + τ / 2) hτ).mul_left
    (Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * ω))
  simpa only [← jacobiOddTheta_term_eq] using hsum.tsum_eq

/-- Entirety of $\omega \mapsto \vartheta(\omega; \tau)$ for $0 < \mathrm{Im}\,\tau$. -/
theorem differentiable_jacobiOddTheta_left {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun ω ↦ jacobiOddTheta ω τ) := by
  intro ω
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦
      Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * z)) ω := by
    fun_prop
  have hsh : DifferentiableAt ℂ (fun z : ℂ ↦ z + 1 / 2 + τ / 2) ω := by
    simp_rw [add_assoc]; exact differentiableAt_id.add_const (1 / 2 + τ / 2)
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ jacobiTheta₂ (z + 1 / 2 + τ / 2) τ) ω :=
    DifferentiableAt.comp (g := fun w ↦ jacobiTheta₂ w τ) ω
      (differentiableAt_jacobiTheta₂_fst (ω + 1 / 2 + τ / 2) hτ) hsh
  refine (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp; exact jacobiOddTheta_eq_jacobiTheta₂ z hτ

/-- Oddness $\vartheta(-\omega; \tau) = -\vartheta(\omega; \tau)$. -/
theorem jacobiOddTheta_neg_left (ω τ : ℂ) :
    jacobiOddTheta (-ω) τ = -jacobiOddTheta ω τ := by
  rw [jacobiOddTheta_def, jacobiOddTheta_def, ← tsum_neg]
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-1))
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hn : ((e n : ℤ) : ℂ) + 1 / 2 = -((n : ℂ) + 1 / 2) := by simp [e]; ring
  rw [hn]
  have hexp : Real.pi * Complex.I * (-((n : ℂ) + 1 / 2)) ^ 2 * τ +
        2 * Real.pi * Complex.I * (-((n : ℂ) + 1 / 2)) * (-ω + 1 / 2) =
      (((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I)) +
        (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 / 2)) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    Complex.exp_neg_pi_mul_I, neg_one_mul]

/-- Vanishing $\vartheta(0; \tau) = 0$ at the origin. -/
@[simp]
theorem jacobiOddTheta_zero_left (τ : ℂ) : jacobiOddTheta 0 τ = 0 := by
  have h := jacobiOddTheta_neg_left 0 τ
  rw [neg_zero] at h; linear_combination h / 2

/-- Horizontal anti-periodicity $\vartheta(\omega + 1; \tau) = -\vartheta(\omega; \tau)$. -/
theorem jacobiOddTheta_add_one_left (ω τ : ℂ) :
    jacobiOddTheta (ω + 1) τ = -jacobiOddTheta ω τ := by
  rw [jacobiOddTheta_def, jacobiOddTheta_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hexp : Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 + 1 / 2) =
      ((n : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) +
        (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 / 2)) := by ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    Complex.exp_pi_mul_I, neg_one_mul]

/-- Integer horizontal shift $\vartheta(\omega + m; \tau) = (-1)^m \vartheta(\omega; \tau)$. -/
theorem jacobiOddTheta_add_intCast_left (ω τ : ℂ) (m : ℤ) :
    jacobiOddTheta (ω + (m : ℂ)) τ = (-1 : ℂ) ^ m * jacobiOddTheta ω τ := by
  refine Int.induction_on m (by simp) (fun k ih ↦ ?_) (fun k ih ↦ ?_)
  · rw [Int.cast_add, Int.cast_one, ← add_assoc, jacobiOddTheta_add_one_left, ih,
      zpow_add_one₀ (by norm_num)]
    ring
  · have hstep := jacobiOddTheta_add_one_left (ω + ((-(k : ℤ) - 1 : ℤ) : ℂ)) τ
    have harg : ω + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = ω + ((-(k : ℤ) : ℤ) : ℂ) := by
      push_cast; ring
    rw [harg, ih] at hstep
    rw [zpow_sub_one₀ (by norm_num), inv_neg_one]; linear_combination hstep

/-- Quasi-periodicity $\vartheta(\omega + \tau; \tau) = -e^{-\pi i \tau - 2\pi i \omega}
\vartheta(\omega; \tau)$ for $0 < \mathrm{Im}\,\tau$. -/
theorem jacobiOddTheta_add_tau_left (ω : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiOddTheta (ω + τ) τ =
      -Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * ω) *
        jacobiOddTheta ω τ := by
  rw [jacobiOddTheta_eq_jacobiTheta₂ _ hτ, jacobiOddTheta_eq_jacobiTheta₂ _ hτ,
    show ω + τ + 1 / 2 + τ / 2 = (ω + 1 / 2 + τ / 2) + τ by ring, jacobiTheta₂_add_left']
  have hexp : Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * (ω + τ)) *
        Complex.exp (-Real.pi * Complex.I * (τ + 2 * (ω + 1 / 2 + τ / 2))) =
      -Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * ω) *
        Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * ω) := by
    calc Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * (ω + τ)) *
          Complex.exp (-Real.pi * Complex.I * (τ + 2 * (ω + 1 / 2 + τ / 2)))
        = Complex.exp (-(Real.pi * Complex.I)) *
            Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * ω) *
            Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * ω) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      _ = _ := by rw [Complex.exp_neg_pi_mul_I, neg_one_mul]
  linear_combination Complex.I * jacobiTheta₂ (ω + 1 / 2 + τ / 2) τ * hexp

/-- Lattice quasi-periodicity $\vartheta(\omega + m + n\tau; \tau) = (-1)^{m+n}
e^{-\pi i n^2 \tau - 2\pi i n \omega} \vartheta(\omega; \tau)$ for $0 < \mathrm{Im}\,\tau$ and
$m, n \in \mathbb{Z}$. -/
theorem jacobiOddTheta_add_lattice_left (ω : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (m n : ℤ) :
    jacobiOddTheta (ω + (m : ℂ) + (n : ℂ) * τ) τ =
      (-1 : ℂ) ^ (m + n) *
        Complex.exp (-Real.pi * Complex.I * (n : ℂ) ^ 2 * τ -
          2 * Real.pi * Complex.I * (n : ℂ) * ω) *
        jacobiOddTheta ω τ := by
  have hntau (u : ℂ) (k : ℤ) :
      jacobiOddTheta (u + (k : ℂ) * τ) τ =
        (-1 : ℂ) ^ k *
          Complex.exp (-Real.pi * Complex.I * (k : ℂ) ^ 2 * τ -
            2 * Real.pi * Complex.I * (k : ℂ) * u) *
          jacobiOddTheta u τ := by
    refine Int.induction_on k (by simp) (fun j ih ↦ ?_) (fun j ih ↦ ?_)
    · rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
        jacobiOddTheta_add_tau_left _ hτ, ih, zpow_add_one₀ (by norm_num)]
      have he : Complex.exp (-Real.pi * Complex.I * τ -
            2 * Real.pi * Complex.I * (u + (j : ℂ) * τ)) *
          Complex.exp (-Real.pi * Complex.I * (j : ℂ) ^ 2 * τ -
            2 * Real.pi * Complex.I * (j : ℂ) * u) =
          Complex.exp (-Real.pi * Complex.I * ((j : ℂ) + 1) ^ 2 * τ -
            2 * Real.pi * Complex.I * ((j : ℂ) + 1) * u) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination -((-1 : ℂ) ^ (j : ℤ)) * jacobiOddTheta u τ * he
    · set j' : ℤ := -(j : ℤ)
      set S : ℂ := u + ((j' - 1 : ℤ) : ℂ) * τ
      have hstep := jacobiOddTheta_add_tau_left S hτ
      have harg : S + τ = u + (j' : ℂ) * τ := by dsimp [S]; push_cast; ring
      rw [harg, ih] at hstep
      have he : Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * S) *
          Complex.exp (-Real.pi * Complex.I * (j' : ℂ) ^ 2 * τ -
            2 * Real.pi * Complex.I * (j' : ℂ) * u) =
          Complex.exp (-Real.pi * Complex.I * ((j' - 1 : ℤ) : ℂ) ^ 2 * τ -
            2 * Real.pi * Complex.I * ((j' - 1 : ℤ) : ℂ) * u) := by
        dsimp [S]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he0 : Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * S) *
          Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * S) = 1 := by
        rw [← Complex.exp_add, show -Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * S +
          (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * S) = 0 by ring, Complex.exp_zero]
      rw [zpow_sub_one₀ (by norm_num), inv_neg_one]
      calc jacobiOddTheta S τ
          = -Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * S) *
              (-Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * S) *
                jacobiOddTheta S τ) := by linear_combination -jacobiOddTheta S τ * he0
        _ = (-1 : ℂ) ^ j' * (-1) *
              (Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * S) *
                Complex.exp (-Real.pi * Complex.I * (j' : ℂ) ^ 2 * τ -
                  2 * Real.pi * Complex.I * (j' : ℂ) * u)) * jacobiOddTheta u τ := by
            rw [← hstep]; ring
        _ = _ := by rw [he]
  rw [hntau (ω + (m : ℂ)) n, jacobiOddTheta_add_intCast_left, zpow_add₀ (by norm_num)]
  have hexpm : Complex.exp (-Real.pi * Complex.I * (n : ℂ) ^ 2 * τ -
        2 * Real.pi * Complex.I * (n : ℂ) * (ω + (m : ℂ))) =
      Complex.exp (-Real.pi * Complex.I * (n : ℂ) ^ 2 * τ -
        2 * Real.pi * Complex.I * (n : ℂ) * ω) := by
    rw [show -Real.pi * Complex.I * (n : ℂ) ^ 2 * τ -
          2 * Real.pi * Complex.I * (n : ℂ) * (ω + (m : ℂ)) =
        (-Real.pi * Complex.I * (n : ℂ) ^ 2 * τ -
          2 * Real.pi * Complex.I * (n : ℂ) * ω) +
          ((-(n * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexpm]; ring

/-- Modular $T$-shift $\vartheta(\omega; \tau + 1) = e^{\pi i / 4} \vartheta(\omega; \tau)$. -/
theorem jacobiOddTheta_add_one_right (ω τ : ℂ) :
    jacobiOddTheta ω (τ + 1) = Complex.exp (Real.pi * Complex.I / 4) * jacobiOddTheta ω τ := by
  rw [jacobiOddTheta_def, jacobiOddTheta_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ n * (n + 1) := by
    rcases Int.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (j + j + 1), by ring⟩
    · exact ⟨(2 * j + 1) * (j + 1), by ring⟩
  have hkC : (n : ℂ) * ((n : ℂ) + 1) = 2 * (k : ℂ) := by exact_mod_cast hk
  have hexp : Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) +
        2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 / 2) =
      Real.pi * Complex.I / 4 +
        (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
          2 * Real.pi * Complex.I * ((n : ℂ) + 1 / 2) * (ω + 1 / 2)) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination Real.pi * Complex.I * hkC
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

/-- Integer modular shift $\vartheta(\omega; \tau + m) = e^{\pi i m / 4} \vartheta(\omega; \tau)$
for $m \in \mathbb{Z}$. -/
theorem jacobiOddTheta_add_intCast_right (ω τ : ℂ) (m : ℤ) :
    jacobiOddTheta ω (τ + (m : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (m : ℂ) / 4) * jacobiOddTheta ω τ := by
  refine Int.induction_on m (by simp) (fun k ih ↦ ?_) (fun k ih ↦ ?_)
  · rw [Int.cast_add, Int.cast_one, ← add_assoc, jacobiOddTheta_add_one_right, ih, ← mul_assoc,
      ← Complex.exp_add]
    congr 2; ring
  · set k' : ℤ := -(k : ℤ)
    have hstep := jacobiOddTheta_add_one_right ω (τ + ((k' - 1 : ℤ) : ℂ))
    have harg : τ + ((k' - 1 : ℤ) : ℂ) + 1 = τ + (k' : ℂ) := by push_cast; ring
    rw [harg, ih] at hstep
    have he0 : Complex.exp (-Real.pi * Complex.I / 4) *
        Complex.exp (Real.pi * Complex.I / 4) = 1 := by
      rw [← Complex.exp_add, show -Real.pi * Complex.I / 4 + Real.pi * Complex.I / 4 = 0 by ring,
        Complex.exp_zero]
    calc jacobiOddTheta ω (τ + ((k' - 1 : ℤ) : ℂ))
        = Complex.exp (-Real.pi * Complex.I / 4) *
            (Complex.exp (Real.pi * Complex.I / 4) *
              jacobiOddTheta ω (τ + ((k' - 1 : ℤ) : ℂ))) := by
          linear_combination -jacobiOddTheta ω (τ + ((k' - 1 : ℤ) : ℂ)) * he0
      _ = Complex.exp (-Real.pi * Complex.I / 4) *
            (Complex.exp (Real.pi * Complex.I * (k' : ℂ) / 4) * jacobiOddTheta ω τ) := by
          rw [hstep]
      _ = _ := by rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma hasDerivAt_jacobiOddTheta_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun ω ↦ jacobiOddTheta ω τ)
      (-2 * Real.pi * Complex.exp (Real.pi * Complex.I * τ / 4) *
        TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) ^ 3) 0 := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos hτ
  have hθ0 : jacobiTheta₂ (1 / 2 + τ / 2) τ = 0 := by
    have h0 := jacobiOddTheta_zero_left τ
    rw [jacobiOddTheta_eq_jacobiTheta₂ 0 hτ, zero_add] at h0
    have hne : Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * 0) ≠
        0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hd1 : HasDerivAt (fun ω : ℂ ↦
      Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * ω))
      (Complex.I * (Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * 0) *
        (Real.pi * Complex.I))) 0 := by
    have hlin : HasDerivAt (fun ω : ℂ ↦ Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * ω)
        (Real.pi * Complex.I) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi * Complex.I)).const_add
        (Real.pi * Complex.I * τ / 4)
    exact hlin.cexp.const_mul Complex.I
  have hd2 : HasDerivAt (fun ω : ℂ ↦ jacobiTheta₂ (ω + 1 / 2 + τ / 2) τ)
      (jacobiTheta₂' (1 / 2 + τ / 2) τ) 0 := by
    have h0' : (0 : ℂ) + (1 / 2 + τ / 2) = 1 / 2 + τ / 2 := zero_add _
    have hd_th : HasDerivAt (fun x ↦ jacobiTheta₂ x τ)
        (jacobiTheta₂' ((0 : ℂ) + (1 / 2 + τ / 2)) τ) ((0 : ℂ) + (1 / 2 + τ / 2)) := by
      rw [h0']; exact hasDerivAt_jacobiTheta₂_fst (1 / 2 + τ / 2) hτ
    have hcomp := hd_th.comp 0 ((hasDerivAt_id (0 : ℂ)).add_const (1 / 2 + τ / 2))
    simpa only [Function.comp_def, id_eq, zero_add, mul_one, ← add_assoc] using hcomp
  have hd_prod : HasDerivAt (fun ω ↦ jacobiOddTheta ω τ) _ 0 :=
    (hd1.mul hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ by
      dsimp; exact jacobiOddTheta_eq_jacobiTheta₂ ω hτ)
  simp only [hθ0, mul_zero, zero_add, add_zero] at hd_prod
  have hsum' := hasSum_jacobiTheta₂'_term (1 / 2 + τ / 2) hτ
  have hsumm := hsum'.summable
  have hpair : jacobiTheta₂' (1 / 2 + τ / 2) τ =
      2 * Real.pi * Complex.I *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * q ^ (n * (n + 1) / 2) := by
    have hs1 : Summable (fun n : ℕ ↦ jacobiTheta₂'_term n (1 / 2 + τ / 2) τ) :=
      hsumm.comp_injective Nat.cast_injective
    have hs2 : Summable (fun n : ℕ ↦ jacobiTheta₂'_term (-(n + 1 : ℤ)) (1 / 2 + τ / 2) τ) :=
      hsumm.comp_injective (fun a b hab ↦ by omega)
    rw [← hsum'.tsum_eq, tsum_of_nat_of_neg_add_one hs1 hs2, ← hs1.tsum_add hs2]
    have hterm (n : ℕ) :
        jacobiTheta₂'_term (n : ℤ) (1 / 2 + τ / 2) τ +
          jacobiTheta₂'_term (-(n + 1 : ℤ)) (1 / 2 + τ / 2) τ =
        2 * Real.pi * Complex.I * ((-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
          q ^ (n * (n + 1) / 2)) := by
      have htri : (2 : ℕ) * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have htriC : ((n * (n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) / 2 := by
        have hC : (2 : ℂ) * ((n * (n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
          exact_mod_cast htri
        linear_combination hC / 2
      have hqn : q ^ (n * (n + 1) / 2) =
          Complex.exp (Real.pi * Complex.I * (n : ℂ) * ((n : ℂ) + 1) * τ) := by
        dsimp [q]; rw [← Complex.exp_nat_mul, htriC]; congr 1; ring
      have hneg1 : (-1 : ℂ) ^ n = Complex.exp ((n : ℂ) * (Real.pi * Complex.I)) := by
        rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      have hneg1' : (-1 : ℂ) ^ n = Complex.exp (-((n : ℂ) * (Real.pi * Complex.I))) := by
        rw [Complex.exp_neg, ← hneg1, ← inv_pow, inv_neg_one]
      have ht1 : jacobiTheta₂'_term (n : ℤ) (1 / 2 + τ / 2) τ =
          2 * Real.pi * Complex.I * (n : ℂ) * ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) := by
        rw [jacobiTheta₂'_term, jacobiTheta₂_term, Int.cast_natCast, hneg1, hqn, ← Complex.exp_add]
        congr 2; ring
      set m' : ℤ := -(n + 1 : ℤ)
      have ht2 : jacobiTheta₂'_term m' (1 / 2 + τ / 2) τ =
          2 * Real.pi * Complex.I * (m' : ℂ) * (-((-1 : ℂ) ^ n) * q ^ (n * (n + 1) / 2)) := by
        rw [jacobiTheta₂'_term, jacobiTheta₂_term]
        congr 1
        calc Complex.exp (2 * Real.pi * Complex.I * (m' : ℂ) * (1 / 2 + τ / 2) +
              Real.pi * Complex.I * (m' : ℂ) ^ 2 * τ)
            = Complex.exp (-(Real.pi * Complex.I)) *
                Complex.exp (-((n : ℂ) * (Real.pi * Complex.I))) *
                Complex.exp (Real.pi * Complex.I * (n : ℂ) * ((n : ℂ) + 1) * τ) := by
              dsimp [m']; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          _ = _ := by rw [Complex.exp_neg_pi_mul_I, ← hneg1', ← hqn]; ring
      rw [ht1, ht2]; dsimp [m']; push_cast; ring
    simp_rw [hterm, tsum_mul_left]
  rw [hpair, QSeries.tsum_neg_one_pow_mul_odd_pow_tri_eq_qPochhammerInf_cube hq] at hd_prod
  convert hd_prod using 1
  rw [show Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) *
      (2 * Real.pi * Complex.I * TauCeti.qPochhammerInf q q ^ 3) =
      2 * Real.pi * Complex.I ^ 2 * Complex.exp (Real.pi * Complex.I * τ / 4) *
      TauCeti.qPochhammerInf q q ^ 3 by ring, Complex.I_sq]
  ring

/-- Expression of `jacobiOddTheta ω τ` via `TauCeti.qTheta` on the upper half-plane
$0 < \mathrm{Im}\,\tau$. -/
theorem jacobiOddTheta_eq_qTheta (ω : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiOddTheta ω τ =
      -Complex.I * Complex.exp (-Real.pi * Complex.I * ω + Real.pi * Complex.I * τ / 4) *
        TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) *
        TauCeti.qTheta (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * ω)) := by
  classical
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos hτ
  let A : ℂ → ℂ := fun z ↦ jacobiOddTheta z τ
  let B : ℂ → ℂ := fun z ↦
    -Complex.I * Complex.exp (-Real.pi * Complex.I * z + Real.pi * Complex.I * τ / 4) *
      TauCeti.qPochhammerInf q q * TauCeti.qTheta q (Complex.exp (2 * Real.pi * Complex.I * z))
  let L := UpperHalfPlane.periodPair ⟨τ, hτ⟩
  have hω₁ : L.ω₁ = τ := by simp [L]
  have hω₂ : L.ω₂ = 1 := by simp [L]
  have hB_ne {y : ℂ} (hy : y ∉ L.lattice) : B y ≠ 0 := by
    dsimp [B]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.exp_ne_zero _)) (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)) ?_
    refine TauCeti.qTheta_ne_zero hq fun k hk ↦ hy ?_
    dsimp [q] at hk
    rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (k : ℂ), mul_assoc] at hk
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hk
    refine PeriodPair.mem_lattice.mpr ⟨k, n, ?_⟩
    have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2
    simp only [hω₁, hω₂, mul_one]; linear_combination -hn
  have hB_add_one (z : ℂ) : B (z + 1) = -B z := by
    dsimp [B]
    have hx : Complex.exp (2 * Real.pi * Complex.I * (z + 1)) =
        Complex.exp (2 * Real.pi * Complex.I * z) := by
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have he : Complex.exp (-Real.pi * Complex.I * (z + 1) + Real.pi * Complex.I * τ / 4) =
        -Complex.exp (-Real.pi * Complex.I * z + Real.pi * Complex.I * τ / 4) := by
      rw [show -Real.pi * Complex.I * (z + 1) + Real.pi * Complex.I * τ / 4 =
        (-Real.pi * Complex.I * z + Real.pi * Complex.I * τ / 4) - Real.pi * Complex.I by ring,
        sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
    rw [hx, he]; ring
  have hB_add_tau (z : ℂ) :
      B (z + τ) = -Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * z) * B z := by
    dsimp [B]
    have hsh := TauCeti.qTheta_mul_left hq (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero (2 * Real.pi * Complex.I * z))
    have hqx : q * Complex.exp (2 * Real.pi * Complex.I * z) =
        Complex.exp (2 * Real.pi * Complex.I * (z + τ)) := by
      dsimp [q]; rw [← Complex.exp_add]; congr 1; ring
    rw [hqx] at hsh
    rw [hsh, ← Complex.exp_neg]
    have he : Complex.exp (-Real.pi * Complex.I * (z + τ) + Real.pi * Complex.I * τ / 4) *
          Complex.exp (-(2 * Real.pi * Complex.I * z)) =
        Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * z) *
          Complex.exp (-Real.pi * Complex.I * z + Real.pi * Complex.I * τ / 4) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination Complex.I * TauCeti.qPochhammerInf q q *
      TauCeti.qTheta q (Complex.exp (2 * Real.pi * Complex.I * z)) * he
  set b : ℂ := -2 * Real.pi * Complex.exp (Real.pi * Complex.I * τ / 4) *
    TauCeti.qPochhammerInf q q ^ 3
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero (by simp [Real.pi_ne_zero]) (Complex.exp_ne_zero _))
    (pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
  have hdA : HasDerivAt A (1 * b) 0 := by rw [one_mul]; exact hasDerivAt_jacobiOddTheta_zero hτ
  have hdB : HasDerivAt B b 0 := by
    have hd_qth := TauCeti.hasDerivAt_qTheta_exp_zero hq
    rw [← QSeries.qPochhammerInf_self_eq_tprod hq] at hd_qth
    have hd_pre : DifferentiableAt ℂ (fun z : ℂ ↦
        -Complex.I * Complex.exp (-Real.pi * Complex.I * z + Real.pi * Complex.I * τ / 4) *
          TauCeti.qPochhammerInf q q) 0 := by fun_prop
    have hd := hd_pre.hasDerivAt.mul hd_qth
    convert hd using 1
    simp only [mul_zero, zero_add, Complex.exp_zero, TauCeti.qTheta_one]
    dsimp [b]
    rw [show -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4) * TauCeti.qPochhammerInf q q *
        (-(2 * Real.pi * Complex.I) * TauCeti.qPochhammerInf q q ^ 2) =
      2 * Real.pi * Complex.I ^ 2 * Complex.exp (Real.pi * Complex.I * τ / 4) *
        TauCeti.qPochhammerInf q q ^ 3 by ring, Complex.I_sq]
    ring
  have hA : Differentiable ℂ A := differentiable_jacobiOddTheta_left hτ
  have hB : Differentiable ℂ B :=
    Differentiable.mul (by fun_prop) (TauCeti.differentiable_qTheta_exp hq)
  let H : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then 1 else A z / B z
  have hper (w : ℂ) (hw : w ∈ L.lattice) (hmul : ∀ z, ∃ m ≠ 0,
      A (z + w) = m * A z ∧ B (z + w) = m * B z) :
      Function.Periodic H w := fun z ↦ by
    obtain ⟨m, hm, hA', hB'⟩ := hmul z
    simp only [H, L.lattice.add_mem_iff_left hw, hA', hB', mul_div_mul_left _ _ hm]
  have hper₁ : Function.Periodic H 1 := hper 1 (hω₂ ▸ L.ω₂_mem_lattice) fun z ↦
    ⟨-1, by norm_num, by simpa [A] using jacobiOddTheta_add_one_left z τ,
      by rw [neg_one_mul, hB_add_one]⟩
  have hperτ : Function.Periodic H τ := hper τ (hω₁ ▸ L.ω₁_mem_lattice) fun z ↦
    ⟨-Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * z),
      neg_ne_zero.mpr (Complex.exp_ne_zero _),
      jacobiOddTheta_add_tau_left z hτ, hB_add_tau z⟩
  have hperL (w : ℂ) (hw : w ∈ L.lattice) : Function.Periodic H w := by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    rw [hω₁, hω₂]; exact hperτ.int_mul_add_int_mul hper₁ m n
  have hH₀ : DifferentiableAt ℂ H 0 :=
    TauCeti.differentiableAt_of_eventuallyEq_div (hA.analyticAt 0) (hB.analyticAt 0)
      (jacobiOddTheta_zero_left τ) (by simp [B, TauCeti.qTheta_one]) hdA hdB hb
      (by simp [H, L.lattice.zero_mem])
      ((L.eventually_notMem_lattice 0).mono fun x hx ↦ by simp [H, hx])
  have hH : Differentiable ℂ H := L.differentiable_of_periodic hperL hH₀ fun x hx ↦
    ((hA x).div (hB x) (hB_ne hx)).congr_of_eventuallyEq <| by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with y hy
      simp [H, show y ∉ L.lattice from hy]
  have hconst (y : ℂ) : H y = 1 := by
    have := hH.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice H
      hH.continuous fun z w hw ↦ hperL w hw z).isBounded y 0
    simpa [H, L.lattice.zero_mem] using this
  have hoff (y : ℂ) (hy : y ∉ L.lattice) : A y = B y := by
    have := hconst y; simp only [H, hy, ↓reduceIte] at this
    rw [← one_mul (B y), ← this, div_mul_cancel₀ _ (hB_ne hy)]
  exact congrFun (hA.continuous.ext_on (L.countable_lattice.dense_compl ℂ) hB.continuous hoff) ω

/-- Jacobi triple-product formula for $\vartheta(\omega; \tau)$ on the upper half-plane
$0 < \mathrm{Im}\,\tau$: with $q = e^{2\pi i \tau}$ and $x = e^{2\pi i \omega}$,
$\vartheta(\omega; \tau) = -2\sin(\pi\omega) e^{\pi i \tau / 4} (q; q)_\infty (x q; q)_\infty
(x^{-1} q; q)_\infty$. -/
theorem jacobiOddTheta_eq_prod (ω : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiOddTheta ω τ =
      -2 * Complex.sin (Real.pi * ω) * Complex.exp (Real.pi * Complex.I * τ / 4) *
        TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) *
        TauCeti.qPochhammerInf
          (Complex.exp (2 * Real.pi * Complex.I * ω) *
            Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) *
        TauCeti.qPochhammerInf
          ((Complex.exp (2 * Real.pi * Complex.I * ω))⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * ω)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos hτ
  rw [jacobiOddTheta_eq_qTheta ω hτ, TauCeti.qTheta_eq_qPochhammerInf_mul hq x,
    TauCeti.qPochhammerInf_eq_mul_shift hq x, mul_comm q x⁻¹]
  have hsin : -Complex.I * Complex.exp (-Real.pi * Complex.I * ω) * (1 - x) =
      -2 * Complex.sin (Real.pi * ω) := by
    dsimp [x]
    rw [Complex.sin, mul_sub, mul_one, mul_assoc (-Complex.I), ← Complex.exp_add,
      show -Real.pi * Complex.I * ω + 2 * Real.pi * Complex.I * ω = Real.pi * ω * Complex.I by
        ring,
      show -Real.pi * Complex.I * ω = -(Real.pi * ω * Complex.I) by ring]
    field_simp [Complex.I_ne_zero]; ring
  rw [Complex.exp_add (-Real.pi * Complex.I * ω) (Real.pi * Complex.I * τ / 4)]
  linear_combination Complex.exp (Real.pi * Complex.I * τ / 4) *
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (x * q) q *
    TauCeti.qPochhammerInf (x⁻¹ * q) q * hsin

/-- Nonvanishing of $\vartheta(\omega; \tau)$ off the lattice $\mathbb{Z} + \mathbb{Z}\tau$ when
$0 < \mathrm{Im}\,\tau$. -/
theorem jacobiOddTheta_ne_zero {ω τ : ℂ} (hτ : 0 < τ.im)
    (hω : ∀ m n : ℤ, ω ≠ (m : ℂ) + (n : ℂ) * τ) :
    jacobiOddTheta ω τ ≠ 0 := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one_of_im_pos hτ
  rw [jacobiOddTheta_eq_qTheta ω hτ]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.exp_ne_zero _)) (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)) ?_
  refine TauCeti.qTheta_ne_zero hq fun n hn ↦ ?_
  dsimp [q] at hn
  rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (n : ℂ), mul_assoc] at hn
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hn
  have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine hω m n (mul_left_cancel₀ h2 ?_); linear_combination hm

/-- Modular $S$-transformation $\vartheta(\omega / \tau; -1/\tau) = -i (-i\tau)^{1/2}
e^{\pi i \omega^2 / \tau} \vartheta(\omega; \tau)$ on the upper half-plane
$0 < \mathrm{Im}\,\tau$. -/
theorem jacobiOddTheta_div_tau_neg_one_div (ω : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiOddTheta (ω / τ) (-1 / τ) =
      -Complex.I * (-Complex.I * τ) ^ ((1 : ℂ) / 2) *
        Complex.exp (Real.pi * Complex.I * ω ^ 2 / τ) * jacobiOddTheta ω τ := by
  have hτ0 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hτ' : 0 < (-1 / τ).im := by
    simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩
  have hη := eta_neg_one_div hτ
  rw [eta_eq_qPochhammerInf hτ', eta_eq_qPochhammerInf hτ] at hη
  have he1 : Complex.exp (2 * Real.pi * Complex.I * (-1 / τ) / 24) ≠ 0 := Complex.exp_ne_zero _
  have hqp : TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ)))
        (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ))) =
      (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ) / 24))⁻¹ *
        (-Complex.I * τ) ^ ((1 : ℂ) / 2) *
        Complex.exp (2 * Real.pi * Complex.I * τ / 24) *
        TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
    calc TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ)))
          (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ)))
        = (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ) / 24))⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ) / 24) *
              TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ)))
                (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ)))) := by
          rw [inv_mul_cancel_left₀ he1]
      _ = _ := by rw [hη]; ring
  rw [jacobiOddTheta_eq_qTheta _ hτ', jacobiOddTheta_eq_qTheta _ hτ,
    TauCeti.qTheta_exp_neg_one_div hτ ω, hqp]
  have hexp : Complex.exp (-Real.pi * Complex.I * (ω / τ) +
          Real.pi * Complex.I * (-1 / τ) / 4) *
        (Complex.exp (2 * Real.pi * Complex.I * (-1 / τ) / 24))⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * τ / 24) *
        Complex.exp (Real.pi * Complex.I * ((ω ^ 2 + ω + 1 / 6) / τ + τ / 6 - ω)) =
      Complex.exp (Real.pi * Complex.I * ω ^ 2 / τ) *
        Complex.exp (-Real.pi * Complex.I * ω + Real.pi * Complex.I * τ / 4) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; field_simp [hτ0]; ring
  linear_combination -Complex.I * (-Complex.I) * (-Complex.I * τ) ^ ((1 : ℂ) / 2) *
    TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
      (Complex.exp (2 * Real.pi * Complex.I * τ)) *
    TauCeti.qTheta (Complex.exp (2 * Real.pi * Complex.I * τ))
      (Complex.exp (2 * Real.pi * Complex.I * ω)) * hexp

/-- General Farey-cusp modular transformation of Jacobi's odd $\vartheta$-function: for $p > 0$,
$h h' \equiv -1 \pmod p$, $\mathrm{Re}\,z > 0$, and $\omega \in \mathbb{C}$,
$\vartheta(\omega; \tau_1) = \chi(h, h', p)^3 (i / z)^{1/2} e^{-\pi p \omega^2 / z}
\vartheta(i\omega / z; \tau_2)$. -/
theorem jacobiOddTheta_tauOne_eq {p : ℕ} (hp : 0 < p) {h h' : ℤ}
    (hh' : h * h' ≡ -1 [ZMOD (p : ℤ)]) {z : ℂ} (hz : 0 < z.re) (ω : ℂ) :
    jacobiOddTheta ω (tauOne h p z) =
      chiFactor h h' p ^ 3 * (Complex.I / z) ^ ((1 : ℂ) / 2) *
        Complex.exp (-Real.pi * (p : ℂ) * ω ^ 2 / z) *
        jacobiOddTheta (Complex.I * ω / z) (tauTwo h' p z) := by
  induction p using Nat.strongRecOn generalizing h h' z ω with
  | ind p ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with rfl | hp1
    · change jacobiOddTheta ω (tauOne h 1 z) =
        chiFactor h h' 1 ^ 3 * (Complex.I / z) ^ ((1 : ℂ) / 2) *
          Complex.exp (-Real.pi * ((1 : ℕ) : ℂ) * ω ^ 2 / z) *
          jacobiOddTheta (Complex.I * ω / z) (tauTwo h' 1 z)
      have h1 : tauOne h 1 z = tauOne 0 1 z + (h : ℂ) := by
        simpa using tauOne_add_mul 0 h zero_lt_one z
      have h2 : tauTwo h' 1 z = tauTwo 0 1 z + (h' : ℂ) := by
        simpa using tauTwo_add_mul 0 h' zero_lt_one z
      have hc1 : chiFactor h h' 1 ^ 3 =
          Complex.exp (Real.pi * Complex.I * (h : ℂ) / 4) *
            Complex.exp (-Real.pi * Complex.I * (h' : ℂ) / 4) * chiFactor 0 0 1 ^ 3 := by
        have hc : chiFactor h h' 1 =
            Complex.exp (Real.pi * Complex.I * (h : ℂ) / 12) *
              Complex.exp (-Real.pi * Complex.I * (h' : ℂ) / 12) * chiFactor 0 0 1 := by
          calc chiFactor h h' 1
              = chiFactor (0 + h * ((1 : ℕ) : ℤ)) (0 + h' * ((1 : ℕ) : ℤ)) 1 := by simp
            _ = Complex.exp (Real.pi * Complex.I * (h : ℂ) / 12) *
                  (Complex.exp (-Real.pi * Complex.I * (h' : ℂ) / 12) * chiFactor 0 0 1) := by
                rw [chiFactor_add_mul_left _ _ _ 1 zero_lt_one,
                  chiFactor_add_mul_right _ _ _ 1 zero_lt_one]
            _ = _ := by ring
        rw [hc, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 2 <;> [congr 1; congr 1] <;> (push_cast; ring)
      have hbase : jacobiOddTheta ω (tauOne 0 1 z) =
          chiFactor 0 0 1 ^ 3 * (Complex.I / z) ^ ((1 : ℂ) / 2) *
            Complex.exp (-Real.pi * ((1 : ℕ) : ℂ) * ω ^ 2 / z) *
            jacobiOddTheta (Complex.I * ω / z) (tauTwo 0 1 z) := by
        have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
        have hinv_tau : -1 / tauTwo 0 1 z = tauOne 0 1 z := by
          rw [tauOne_def, tauTwo_def]; simp only [Int.cast_zero, zero_add, Nat.cast_one, div_one]
          field_simp [Complex.I_ne_zero, hz0]; rw [Complex.I_sq]
        have harg_ω : (Complex.I * ω / z) / tauTwo 0 1 z = ω := by
          rw [tauTwo_def]; simp only [Int.cast_zero, zero_add, Nat.cast_one, div_one]
          field_simp [Complex.I_ne_zero, hz0]
        have hS := jacobiOddTheta_div_tau_neg_one_div (Complex.I * ω / z)
          (im_tauTwo_pos hz zero_lt_one (h' := 0))
        rw [hinv_tau, harg_ω] at hS
        have hmt : -Complex.I * tauTwo 0 1 z = z⁻¹ := by
          rw [tauTwo_def]; simp only [Int.cast_zero, zero_add, Nat.cast_one, div_one]
          field_simp [hz0]; rw [Complex.I_sq]; ring
        have harg_ne : z.arg ≠ Real.pi := by
          have ha := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))).2
          linarith [Real.pi_pos]
        have hexp_sq : Real.pi * Complex.I * (Complex.I * ω / z) ^ 2 / tauTwo 0 1 z =
            -Real.pi * ((1 : ℕ) : ℂ) * ω ^ 2 / z := by
          rw [tauTwo_def]; simp only [Int.cast_zero, zero_add, Nat.cast_one, div_one]
          field_simp [Complex.I_ne_zero, hz0]; rw [Complex.I_sq]; ring
        have hchi0 : chiFactor 0 0 1 ^ 3 * Complex.exp (Real.pi * Complex.I / 4) = -Complex.I := by
          have hI : Complex.exp (-Real.pi * Complex.I / 2) = -Complex.I := by
            rw [show -Real.pi * Complex.I / 2 = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
              Real.cos_pi_div_two, Real.sin_pi_div_two]
            simp
          simp only [chiFactor_def, Int.cast_zero, sub_self, mul_zero, zero_div, Complex.exp_zero,
            mul_one, dedekindOmega_one_right, inv_one]
          rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← hI]
          congr 1; push_cast; ring
        rw [hS, hmt, Complex.inv_cpow _ _ harg_ne, hexp_sq, cpow_I_div_eq hz]
        linear_combination -(z ^ ((1 : ℂ) / 2))⁻¹ *
          Complex.exp (-Real.pi * ((1 : ℕ) : ℂ) * ω ^ 2 / z) *
          jacobiOddTheta (Complex.I * ω / z) (tauTwo 0 1 z) * hchi0
      rw [h1, jacobiOddTheta_add_intCast_right, h2, jacobiOddTheta_add_intCast_right, hc1, hbase]
      have hexph' : Complex.exp (-Real.pi * Complex.I * (h' : ℂ) / 4) *
          Complex.exp (Real.pi * Complex.I * (h' : ℂ) / 4) = 1 := by
        rw [← Complex.exp_add, show -Real.pi * Complex.I * (h' : ℂ) / 4 +
          Real.pi * Complex.I * (h' : ℂ) / 4 = 0 by ring, Complex.exp_zero]
      linear_combination -Complex.exp (Real.pi * Complex.I * (h : ℂ) / 4) *
        chiFactor 0 0 1 ^ 3 * (Complex.I / z) ^ ((1 : ℂ) / 2) *
        Complex.exp (-Real.pi * ((1 : ℕ) : ℂ) * ω ^ 2 / z) *
        jacobiOddTheta (Complex.I * ω / z) (tauTwo 0 1 z) * hexph'
    · obtain ⟨q, m, k, w, hw_def, hh_decomp, hq_pos, hq_lt, hcop, hk, hk_mod, hw_re, htau1_inv,
        htau2_eq, hτw⟩ := euclidean_cusp_reduction hp1 hh' hz
      set τ₁ : ℂ := tauOne (q : ℤ) p z
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
      have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
      have hτ₁_im : 0 < τ₁.im := im_tauOne_pos hz hp
      have hτ₁0 : τ₁ ≠ 0 := fun h0 ↦ by simp [h0] at hτ₁_im
      have hS := jacobiOddTheta_div_tau_neg_one_div ω hτ₁_im
      rw [htau1_inv] at hS
      have hB0 : (-Complex.I * τ₁) ^ ((1 : ℂ) / 2) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ₁0)]
        exact Complex.exp_ne_zero _
      have htheta_q : jacobiOddTheta ω τ₁ =
          Complex.I * ((-Complex.I * τ₁) ^ ((1 : ℂ) / 2))⁻¹ *
            Complex.exp (-Real.pi * Complex.I * ω ^ 2 / τ₁) *
            jacobiOddTheta (ω / τ₁) (tauOne (-(p : ℤ)) q w) := by
        have hpre : (-Complex.I * (-Complex.I * τ₁) ^ ((1 : ℂ) / 2) *
              Complex.exp (Real.pi * Complex.I * ω ^ 2 / τ₁)) *
            (Complex.I * ((-Complex.I * τ₁) ^ ((1 : ℂ) / 2))⁻¹ *
              Complex.exp (-Real.pi * Complex.I * ω ^ 2 / τ₁)) = 1 := by
          have he : Complex.exp (Real.pi * Complex.I * ω ^ 2 / τ₁) *
              Complex.exp (-Real.pi * Complex.I * ω ^ 2 / τ₁) = 1 := by
            rw [← Complex.exp_add, show Real.pi * Complex.I * ω ^ 2 / τ₁ +
              (-Real.pi * Complex.I * ω ^ 2 / τ₁) = 0 by ring, Complex.exp_zero]
          calc (-Complex.I * (-Complex.I * τ₁) ^ ((1 : ℂ) / 2) *
                Complex.exp (Real.pi * Complex.I * ω ^ 2 / τ₁)) *
              (Complex.I * ((-Complex.I * τ₁) ^ ((1 : ℂ) / 2))⁻¹ *
                Complex.exp (-Real.pi * Complex.I * ω ^ 2 / τ₁))
              = (-Complex.I * Complex.I) *
                  ((-Complex.I * τ₁) ^ ((1 : ℂ) / 2) *
                    ((-Complex.I * τ₁) ^ ((1 : ℂ) / 2))⁻¹) *
                  (Complex.exp (Real.pi * Complex.I * ω ^ 2 / τ₁) *
                    Complex.exp (-Real.pi * Complex.I * ω ^ 2 / τ₁)) := by ring
            _ = 1 := by
                rw [mul_inv_cancel₀ hB0, he, show -Complex.I * Complex.I = -Complex.I ^ 2 by ring,
                  Complex.I_sq]; norm_num
        rw [hS]; linear_combination -jacobiOddTheta ω τ₁ * hpre
      have hih := ih q hq_lt hq_pos hk_mod hw_re (ω / τ₁)
      have harg_eq : Complex.I * (ω / τ₁) / w = Complex.I * ω / z := by
        rw [← mul_div_assoc, div_div, hτw]
      rw [htau2_eq, harg_eq] at hih
      have hexp_comb : Complex.exp (-Real.pi * Complex.I * ω ^ 2 / τ₁) *
          Complex.exp (-Real.pi * (q : ℂ) * (ω / τ₁) ^ 2 / w) =
          Complex.exp (-Real.pi * (p : ℂ) * ω ^ 2 / z) := by
        rw [← Complex.exp_add]; congr 1
        have hτ1_eq : (q : ℂ) + Complex.I * z = (p : ℂ) * τ₁ := by
          dsimp [τ₁]; rw [tauOne_def]; push_cast; field_simp [hp0]
        have hzw : w = z / τ₁ := (eq_div_iff hτ₁0).mpr (mul_comm w τ₁ ▸ hτw)
        have hrat : -Complex.I * ω ^ 2 / τ₁ - (q : ℂ) * (ω / τ₁) ^ 2 / w =
            -(p : ℂ) * ω ^ 2 / z := by
          rw [hzw]; field_simp [hτ₁0, hz0]; linear_combination -ω ^ 2 * hτ1_eq
        linear_combination (Real.pi : ℂ) * hrat
      have hI_exp : Complex.I * Complex.exp (Real.pi * Complex.I / 4) =
          Complex.exp (Real.pi * Complex.I / 4) ^ 3 := by
        calc Complex.I * Complex.exp (Real.pi * Complex.I / 4)
            = Complex.exp (Real.pi * Complex.I / 2) * Complex.exp (Real.pi * Complex.I / 4) := by
              rw [exp_pi_mul_I_div_two]
          _ = _ := by rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hchi3 : Complex.exp (Real.pi * Complex.I / 4) ^ 3 *
          chiFactor (-(p : ℤ)) k q ^ 3 = chiFactor (q : ℤ) h' p ^ 3 := by
        rw [← mul_pow, euclidean_chiFactor_step hq_pos hp hcop hk]
      have hcpow_w : ((-Complex.I * τ₁) ^ ((1 : ℂ) / 2))⁻¹ *
          (Complex.I / w) ^ ((1 : ℂ) / 2) =
          Complex.exp (Real.pi * Complex.I / 4) * (Complex.I / z) ^ ((1 : ℂ) / 2) := by
        rw [hw_def]; exact euclidean_cpow_step hq_pos hp hz
      have hstep : jacobiOddTheta ω (tauOne (q : ℤ) p z) =
          chiFactor (q : ℤ) h' p ^ 3 * (Complex.I / z) ^ ((1 : ℂ) / 2) *
            Complex.exp (-Real.pi * (p : ℂ) * ω ^ 2 / z) *
            jacobiOddTheta (Complex.I * ω / z) (tauTwo h' p z) := by
        change jacobiOddTheta ω τ₁ = _
        rw [htheta_q, hih]
        calc Complex.I * ((-Complex.I * τ₁) ^ ((1 : ℂ) / 2))⁻¹ *
              Complex.exp (-Real.pi * Complex.I * ω ^ 2 / τ₁) *
              (chiFactor (-(p : ℤ)) k q ^ 3 * (Complex.I / w) ^ ((1 : ℂ) / 2) *
                Complex.exp (-Real.pi * (q : ℂ) * (ω / τ₁) ^ 2 / w) *
                jacobiOddTheta (Complex.I * ω / z) (tauTwo h' p z))
            = Complex.I * (((-Complex.I * τ₁) ^ ((1 : ℂ) / 2))⁻¹ *
                (Complex.I / w) ^ ((1 : ℂ) / 2)) *
              chiFactor (-(p : ℤ)) k q ^ 3 *
              (Complex.exp (-Real.pi * Complex.I * ω ^ 2 / τ₁) *
                Complex.exp (-Real.pi * (q : ℂ) * (ω / τ₁) ^ 2 / w)) *
              jacobiOddTheta (Complex.I * ω / z) (tauTwo h' p z) := by ring
          _ = (Complex.I * Complex.exp (Real.pi * Complex.I / 4)) *
                chiFactor (-(p : ℤ)) k q ^ 3 * (Complex.I / z) ^ ((1 : ℂ) / 2) *
                Complex.exp (-Real.pi * (p : ℂ) * ω ^ 2 / z) *
                jacobiOddTheta (Complex.I * ω / z) (tauTwo h' p z) := by
              rw [hcpow_w, hexp_comb]; ring
          _ = _ := by rw [hI_exp, mul_assoc (Complex.exp _ ^ 3), ← mul_assoc, hchi3]
      have hc_shift : chiFactor ((q : ℤ) + m * (p : ℤ)) h' p ^ 3 =
          Complex.exp (Real.pi * Complex.I * (m : ℂ) / 4) * chiFactor (q : ℤ) h' p ^ 3 := by
        rw [chiFactor_add_mul_left _ _ _ _ hp, mul_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hh_decomp, tauOne_add_mul _ _ hp, jacobiOddTheta_add_intCast_right, hc_shift, hstep]
      ring

/-! ### 4. Rolon's Elliptic Shift Identities -/

/-- Rolon's elliptic shift identity for $c \mid p$ and odd $c$:
$\vartheta(a h' / c; \tau_2) = (-1)^{a p + 1} e^{-\frac{\pi i a^2 p h'}{c^2}}
e^{-\frac{\pi a^2 p}{z c^2}} \vartheta(\frac{i a}{c z}; \tau_2)$. -/
theorem jacobiOddTheta_rolon_dvd (a h' : ℤ) {c p : ℕ} (hc : 0 < c) (hp : 0 < p)
    (hc_odd : Odd c) (hdvd : c ∣ p) {z : ℂ} (hz : 0 < z.re) :
    jacobiOddTheta ((a : ℂ) * (h' : ℂ) / (c : ℂ)) (tauTwo h' p z) =
      (-1 : ℂ) ^ (a * (p : ℤ) + 1) *
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (p : ℂ) * (h' : ℂ) / (c : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (a : ℂ) ^ 2 * (p : ℂ) / (z * (c : ℂ) ^ 2)) *
        jacobiOddTheta (Complex.I * ((a : ℂ) / (c : ℂ)) / z) (tauTwo h' p z) := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  obtain ⟨q, rfl⟩ := hdvd
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hp
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let A : ℤ := a * (q : ℤ)
  have harg : (a : ℂ) * (h' : ℂ) / (c : ℂ) =
      -(Complex.I * ((a : ℂ) / (c : ℂ)) / z) + (0 : ℤ) + (A : ℂ) * tauTwo h' (c * q) z := by
    rw [tauTwo_def]; dsimp [A]; push_cast; field_simp [hc0, hq0, hz0]; ring
  rw [harg, jacobiOddTheta_add_lattice_left _ (im_tauTwo_pos hz hp (h' := h')) 0 A,
    jacobiOddTheta_neg_left, zero_add]
  have hsign : (-1 : ℂ) ^ A * (-1 : ℂ) = (-1 : ℂ) ^ (a * ((c * q : ℕ) : ℤ) + 1) := by
    obtain ⟨m, rfl⟩ := hc_odd
    have hdiff : a * (((2 * m + 1) * q : ℕ) : ℤ) + 1 = (A + 1) + 2 * (a * (m : ℤ) * (q : ℤ)) := by
      dsimp [A]; ring
    rw [← zpow_add_one₀ (by norm_num), hdiff, zpow_add₀ (by norm_num) (A + 1),
      zpow_mul (-1 : ℂ) 2 (a * (m : ℤ) * (q : ℤ)), show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, mul_one]
  have hexp : Complex.exp (-Real.pi * Complex.I * (A : ℂ) ^ 2 * tauTwo h' (c * q) z -
        2 * Real.pi * Complex.I * (A : ℂ) * (-(Complex.I * ((a : ℂ) / (c : ℂ)) / z))) =
      Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * ((c * q : ℕ) : ℂ) * (h' : ℂ) /
          (c : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (a : ℂ) ^ 2 * ((c * q : ℕ) : ℂ) / (z * (c : ℂ) ^ 2)) := by
    rw [← Complex.exp_add, tauTwo_def]
    congr 1; dsimp [A]; push_cast; field_simp [hc0, hq0, hz0]; ring_nf; rw [Complex.I_sq]; ring
  rw [hexp]
  linear_combination
    Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * ((c * q : ℕ) : ℂ) * (h' : ℂ) / (c : ℂ) ^ 2) *
    Complex.exp (-Real.pi * (a : ℂ) ^ 2 * ((c * q : ℕ) : ℂ) / (z * (c : ℂ) ^ 2)) *
    jacobiOddTheta (Complex.I * ((a : ℂ) / (c : ℂ)) / z) (tauTwo h' (c * q) z) * hsign

/-- Rolon's elliptic shift identity for odd $c$ (used when $c \nmid p$): with
$p_1 = \mathrm{reducedP1}(p, c)$, $c_1 = \mathrm{reducedC1}(p, c)$, $l = \mathrm{paramL}(a, p, c)$,
and $\omega_3 = -a h' / c + (l / c_1) \tau_2$,
$\vartheta(\frac{i a}{c z}; \tau_2) = (-1)^{a p + l}
e^{\frac{\pi i (l - a p_1)^2}{c_1^2} \tau_2}
e^{\frac{2\pi i (l - a p_1)}{c_1} \cdot \frac{i a}{c z}} \vartheta(\omega_3; \tau_2)$. -/
theorem jacobiOddTheta_rolon_not_dvd (a h' : ℤ) {c p : ℕ} (hc : 0 < c) (hp : 0 < p)
    (hc_odd : Odd c) {z : ℂ} (hz : 0 < z.re) :
    jacobiOddTheta (Complex.I * ((a : ℂ) / (c : ℂ)) / z) (tauTwo h' p z) =
      (-1 : ℂ) ^ (a * (p : ℤ) + paramL a p c) *
        Complex.exp (Real.pi * Complex.I *
          ((paramL a p c : ℂ) - (a : ℂ) * (reducedP1 p c : ℂ)) ^ 2 /
            (reducedC1 p c : ℂ) ^ 2 * tauTwo h' p z) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((paramL a p c : ℂ) - (a : ℂ) * (reducedP1 p c : ℂ)) / (reducedC1 p c : ℂ) *
          (Complex.I * ((a : ℂ) / (c : ℂ)) / z)) *
        jacobiOddTheta (-(h' : ℂ) * ((a : ℂ) / (c : ℂ)) +
          ((paramL a p c : ℂ) / (reducedC1 p c : ℂ)) * tauTwo h' p z) (tauTwo h' p z) := by
  set g : ℕ := Nat.gcd p c
  set p₁ : ℕ := reducedP1 p c
  set c₁ : ℕ := reducedC1 p c
  set l : ℤ := paramL a p c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p hc
  have hc1_pos : 0 < c₁ := by
    dsimp [c₁]; rw [reducedC1_def]
    exact Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_right p c)) hg_pos
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hc10 : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc1_pos.ne'
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hp_eq : p = p₁ * g := by
    dsimp [p₁, g]; rw [reducedP1_def]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left p c)).symm
  have hc_eq : c = c₁ * g := by
    dsimp [c₁, g]; rw [reducedC1_def]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right p c)).symm
  have hratio : (p : ℂ) * (c₁ : ℂ) = (c : ℂ) * (p₁ : ℂ) := by
    have hnat : p * c₁ = c * p₁ := by rw [hp_eq, hc_eq]; ring
    exact_mod_cast hnat
  let B : ℤ := -((a * (p₁ : ℤ)) / (c₁ : ℤ))
  have hB_eq : B * (c₁ : ℤ) = l - a * (p₁ : ℤ) := by
    dsimp [B, l, p₁, c₁]; rw [paramL_def]
    linarith [Int.emod_add_mul_ediv (a * (reducedP1 p c : ℤ)) (reducedC1 p c : ℤ)]
  have hBC : (B : ℂ) = ((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) / (c₁ : ℂ) :=
    (eq_div_iff hc10).mpr (by exact_mod_cast hB_eq)
  set ω₃ : ℂ := -(h' : ℂ) * ((a : ℂ) / (c : ℂ)) + ((l : ℂ) / (c₁ : ℂ)) * tauTwo h' p z
  have hω3_shift : ω₃ = Complex.I * ((a : ℂ) / (c : ℂ)) / z + (0 : ℤ) +
      (B : ℂ) * tauTwo h' p z := by
    dsimp [ω₃]; rw [hBC, tauTwo_def]; push_cast; field_simp [hc0, hp0, hc10, hz0]
    linear_combination -(a : ℂ) * ((h' : ℂ) * z + Complex.I) * hratio
  have hlat := jacobiOddTheta_add_lattice_left (Complex.I * ((a : ℂ) / (c : ℂ)) / z)
    (im_tauTwo_pos hz hp (h' := h')) 0 B
  rw [← hω3_shift, zero_add] at hlat
  have hc1_odd : Odd c₁ := by rw [hc_eq] at hc_odd; exact (Nat.odd_mul.mp hc_odd).1
  have hg_odd : Odd g := by rw [hc_eq] at hc_odd; exact (Nat.odd_mul.mp hc_odd).2
  have hsign : (-1 : ℂ) ^ B = (-1 : ℂ) ^ (a * (p : ℤ) + l) := by
    obtain ⟨u, hu⟩ := hc1_odd
    obtain ⟨v, hv⟩ := hg_odd
    have hpar : a * (p : ℤ) + l = B + 2 * (B * (u : ℤ) + a * (p₁ : ℤ) * ((v : ℤ) + 1)) := by
      have hpZ : (p : ℤ) = (p₁ : ℤ) * (2 * (v : ℤ) + 1) := by rw [hp_eq, hv]; push_cast; ring
      have hc1Z : (c₁ : ℤ) = 2 * (u : ℤ) + 1 := by rw [hu]; push_cast; ring
      linear_combination -hB_eq + a * hpZ + B * hc1Z
    rw [hpar, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, mul_one]
  set E_neg := Complex.exp (-Real.pi * Complex.I * (B : ℂ) ^ 2 * tauTwo h' p z -
    2 * Real.pi * Complex.I * (B : ℂ) * (Complex.I * ((a : ℂ) / (c : ℂ)) / z))
  set E_pos := Complex.exp (Real.pi * Complex.I *
      ((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) ^ 2 / (c₁ : ℂ) ^ 2 * tauTwo h' p z) *
    Complex.exp (2 * Real.pi * Complex.I *
      ((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) / (c₁ : ℂ) * (Complex.I * ((a : ℂ) / (c : ℂ)) / z))
  have hexp0 : E_neg * E_pos = 1 := by
    dsimp [E_neg, E_pos]; rw [hBC, ← Complex.exp_add, ← Complex.exp_add]
    have hz_arg : -Real.pi * Complex.I * (((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) / (c₁ : ℂ)) ^ 2 *
          tauTwo h' p z -
        2 * Real.pi * Complex.I * (((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) / (c₁ : ℂ)) *
          (Complex.I * ((a : ℂ) / (c : ℂ)) / z) +
        (Real.pi * Complex.I * ((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) ^ 2 / (c₁ : ℂ) ^ 2 *
          tauTwo h' p z +
          2 * Real.pi * Complex.I * ((l : ℂ) - (a : ℂ) * (p₁ : ℂ)) / (c₁ : ℂ) *
            (Complex.I * ((a : ℂ) / (c : ℂ)) / z)) = 0 := by ring
    rw [hz_arg, Complex.exp_zero]
  have hsign2 : (-1 : ℂ) ^ B * (-1 : ℂ) ^ (a * (p : ℤ) + l) = 1 := by
    rw [hsign, ← zpow_add₀ (by norm_num),
      show a * (p : ℤ) + l + (a * (p : ℤ) + l) = 2 * (a * (p : ℤ) + l) by ring,
      zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  set θ_arg := jacobiOddTheta (Complex.I * ((a : ℂ) / (c : ℂ)) / z) (tauTwo h' p z)
  calc θ_arg = ((-1 : ℂ) ^ (a * (p : ℤ) + l) * E_pos) * ((-1 : ℂ) ^ B * E_neg * θ_arg) := by
        symm
        calc _ = ((-1 : ℂ) ^ B * (-1 : ℂ) ^ (a * (p : ℤ) + l)) * (E_neg * E_pos) * θ_arg := by
              ring
          _ = θ_arg := by rw [hsign2, hexp0, one_mul, one_mul]
    _ = _ := by rw [← hlat]; dsimp [E_pos]; ring

end Papers.arxiv_2304_06316
