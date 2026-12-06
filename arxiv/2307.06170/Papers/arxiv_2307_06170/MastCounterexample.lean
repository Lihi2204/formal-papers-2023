module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Baysal, Alemdar Hasanov, Alexandre
   Kawano, "Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs
   and dampers", arXiv:2307.06170 (v1), https://arxiv.org/abs/2307.06170v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.128031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06170.MastBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Counterexample to Squared Boundary Damper Weights in Section 4.3 (`Theorem 2`, `eq. 20bb`)

This module proves that the third line of eq. `(20bb)` in Theorem 2 of `arXiv:2307.06170v1`, as
printed with squared damper coefficients `k_a^2, k_v^2` in the numerator
`inf_{[0,T]} [k_a^2 u_{xt}(ℓ,t)^2 + k_v^2 u_t(ℓ,t)^2] / (2 m ‖u_t‖_{L^∞(0,T;L^2)}^2)`, fails to
imply the claimed exponential decay estimate `(22b)`. Scaling an exact complex cantilever eigenmode
at wave number `q = 47 / 25 + (1 / 10) i` (`z = i q^2 = -47 / 125 + (8811 / 2500) i`) by
`S = 10^12` yields a smooth real regular weak solution of `(1bb)` satisfying `(ad-1b)` and all
hypotheses `(2)`, whose penalty `lam = 1` lies strictly below the printed squared-damper threshold
yet violates `(22b)` at `T = 6 π / (8811 / 2500)`.

## Main declarations

* `beamMastTypoInfBound`: printed squared-damper infimum
  `inf_{[0, T]} [k_a^2 (v₂(s)'(ℓ))^2 + k_v^2 (v₂(s)(ℓ))^2]` from eq. `(20bb)`.
* `exists_undampedMast_violating_squaredDamperBound`: counterexample constructing `k_a, k_v`,
  `lam`, `T`, and a regular weak solution of `(1bb)` satisfying `(ad-1b)` and the printed `(20bb)`
  inequality while strictly exceeding the `(22b)` decay bound at `t = T`.

## Source correspondence

* `Bound-control_paper_F_2_.tex`:
  * Section 4.3, `Theorem 2`, Eq. `(63)` / source label `(20bb)` (`ll. 450-470`):
    `beamMastTypoInfBound`, `exists_undampedMast_violating_squaredDamperBound`.

## Formalization Notes

* Section 4.3, Theorem 2, eq. `(20bb)` (`p. 10`, l. `467`): the printed coefficients `k_a^2, k_v^2`
  inside `inf_{[0,T]} [k_a^2 u_{xt}(ℓ,t)^2 + k_v^2 u_t(ℓ,t)^2]` must be linear `k_a, k_v` (proved in
  `SpecialCases.lean`); with `k_a^2, k_v^2`, `exists_undampedMast_violating_squaredDamperBound`
  falsifies `(22b)`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2307_06170

private lemma intervalIntegral_congr_ae_Ioo' {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_congr_ae h,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab]

/-! ### Section 1: Printed squared-damper infimum functional -/

/-- Infimum of the squared-damper boundary quadratic form
`k_a^2 * (v₂(s)'(ℓ))^2 + k_v^2 * (v₂(s)(ℓ))^2` over `s ∈ [0, T]` as printed in eq. `(20bb)`. -/
def beamMastTypoInfBound {ℓ T : ℝ} (hℓ : 0 < ℓ)
    (v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)) (k_a k_v : ℝ) : ℝ :=
  sInf ((fun s : Icc 0 T ↦
    k_a ^ 2 * (beamRightDerivL hℓ (v₂ s)) ^ 2 + k_v ^ 2 * (beamRightValueL hℓ (v₂ s)) ^ 2) '' univ)

theorem beamMastTypoInfBound_def {ℓ T : ℝ} (hℓ : 0 < ℓ)
    (v₂ : C(Icc 0 T, Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)) (k_a k_v : ℝ) :
    beamMastTypoInfBound hℓ v₂ k_a k_v = sInf ((fun s : Icc 0 T ↦
      k_a ^ 2 * (beamRightDerivL hℓ (v₂ s)) ^ 2 +
        k_v ^ 2 * (beamRightValueL hℓ (v₂ s)) ^ 2) '' univ) :=
  (rfl)

/-! ### Section 2: Complex cantilever eigenmode and two-mode real trajectory -/

section EigenmodeConstruction

private lemma exists_eigenmode_params :
    ∃ ka0 kv0 : ℝ, InBox ka0 (1 / 20) (17 / 200) ∧ InBox kv0 (1 / 50) (1 / 10) ∧
      W3C ka0 = (kv0 : ℂ) * (zC * W1C ka0) := by
  let f : ℝ → ℝ := fun ka ↦ (W3C ka * star (zC * W1C ka)).im
  have hW3_cont : Continuous W3C := by
    rw [show W3C = fun ka : ℝ ↦ R0C + (ka : ℂ) * R1C from funext W3C_def]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hW1_cont : Continuous W1C := by
    rw [show W1C = fun ka : ℝ ↦ P0C + (ka : ℂ) * P1C from funext W1C_def]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hf_cont : Continuous f :=
    Complex.continuous_im.comp (hW3_cont.mul (continuous_star.comp (continuous_const.mul hW1_cont)))
  have hlo_le : f (1 / 20) ≤ 0 := by
    have hb := (inCBox_def _ _ _ _ _).1 bnd_prod_lo |>.2
    exact le_trans ((inBox_def _ _ _).1 hb).2 (by norm_num)
  have h0_le : 0 ≤ f (17 / 200) := by
    have hb := (inCBox_def _ _ _ _ _).1 bnd_prod_hi |>.2
    exact le_trans (by norm_num) ((inBox_def _ _ _).1 hb).1
  have hzero : (0 : ℝ) ∈ Icc (f (1 / 20)) (f (17 / 200)) := ⟨hlo_le, h0_le⟩
  obtain ⟨ka0, hka0, hfa⟩ := intermediate_value_Icc (by norm_num : (1 / 20 : ℝ) ≤ 17 / 200)
    hf_cont.continuousOn hzero
  have hka_box : InBox ka0 (1 / 20) (17 / 200) := (inBox_def _ _ _).2 hka0
  let w : ℂ := zC * W1C ka0
  let kv0 : ℝ := (W3C ka0 * star w).re * (w.re ^ 2 + w.im ^ 2)⁻¹
  have hn2 := (inBox_def _ _ _).1 (bnd_zW1_n2 hka_box)
  have hn2_pos : 0 < w.re ^ 2 + w.im ^ 2 := by linarith [hn2.1]
  have hw_ne : w ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re, Complex.zero_im] at hn2_pos
    norm_num at hn2_pos
  have hkv_box := (inBox_def _ _ _).1 (bnd_kv0 hka_box)
  have hkv_tight : InBox kv0 (1 / 50) (1 / 10) :=
    (inBox_def _ _ _).2 ⟨by linarith [hkv_box.1], by linarith [hkv_box.2]⟩
  have hprod_re : W3C ka0 * star w = ((W3C ka0 * star w).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact hfa
  have hw_star : w * star w = ((w.re ^ 2 + w.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re]
      ring
    · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]
      ring
  have hmul : W3C ka0 * star w = ((kv0 : ℂ) * w) * star w := by
    rw [mul_assoc, hw_star, hprod_re]
    have hinv : (w.re ^ 2 + w.im ^ 2 : ℝ) ≠ 0 := hn2_pos.ne'
    dsimp [kv0]
    rw [← Complex.ofReal_mul, mul_assoc, inv_mul_cancel₀ hinv, mul_one]
  exact ⟨ka0, kv0, hka_box, hkv_tight, mul_right_cancel₀ (star_ne_zero.2 hw_ne) hmul⟩

private def Wmode0 (D N : ℂ) (x : ℂ) : ℂ :=
  D * (Complex.cosh (qC * x) - Complex.cos (qC * x)) -
    N * (Complex.sinh (qC * x) - Complex.sin (qC * x))

private def Wmode1 (D N : ℂ) (x : ℂ) : ℂ :=
  qC * (D * (Complex.sinh (qC * x) + Complex.sin (qC * x)) -
    N * (Complex.cosh (qC * x) - Complex.cos (qC * x)))

private def Wmode2 (D N : ℂ) (x : ℂ) : ℂ :=
  qC ^ 2 * (D * (Complex.cosh (qC * x) + Complex.cos (qC * x)) -
    N * (Complex.sinh (qC * x) + Complex.sin (qC * x)))

private def Wmode3 (D N : ℂ) (x : ℂ) : ℂ :=
  qC ^ 3 * (D * (Complex.sinh (qC * x) - Complex.sin (qC * x)) -
    N * (Complex.cosh (qC * x) + Complex.cos (qC * x)))

private def Wmode4 (D N : ℂ) (x : ℂ) : ℂ :=
  qC ^ 4 * Wmode0 D N x

private lemma hasDerivAt_Wmode_basis (x : ℂ) :
    HasDerivAt (fun y ↦ Complex.cosh (qC * y)) (Complex.sinh (qC * x) * qC) x ∧
    HasDerivAt (fun y ↦ Complex.sinh (qC * y)) (Complex.cosh (qC * x) * qC) x ∧
    HasDerivAt (fun y ↦ Complex.cos (qC * y)) (-Complex.sin (qC * x) * qC) x ∧
    HasDerivAt (fun y ↦ Complex.sin (qC * y)) (Complex.cos (qC * x) * qC) x := by
  have hq : HasDerivAt (fun y : ℂ ↦ qC * y) qC x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul qC
  exact ⟨(Complex.hasDerivAt_cosh _).comp x hq, (Complex.hasDerivAt_sinh _).comp x hq,
    (Complex.hasDerivAt_cos _).comp x hq, (Complex.hasDerivAt_sin _).comp x hq⟩

private lemma hasDerivAt_Wmode0 (D N x : ℂ) :
    HasDerivAt (Wmode0 D N) (Wmode1 D N x) x := by
  obtain ⟨hch, hsh, hcs, hsn⟩ := hasDerivAt_Wmode_basis x
  have hd : HasDerivAt (Wmode0 D N)
      (D * (Complex.sinh (qC * x) * qC - -Complex.sin (qC * x) * qC) -
        N * (Complex.cosh (qC * x) * qC - Complex.cos (qC * x) * qC)) x :=
    ((hch.sub hcs).const_mul D).sub ((hsh.sub hsn).const_mul N)
  convert hd using 1; rw [Wmode1]; ring

private lemma hasDerivAt_Wmode1 (D N x : ℂ) :
    HasDerivAt (Wmode1 D N) (Wmode2 D N x) x := by
  obtain ⟨hch, hsh, hcs, hsn⟩ := hasDerivAt_Wmode_basis x
  have hd : HasDerivAt (Wmode1 D N)
      (qC * (D * (Complex.cosh (qC * x) * qC + Complex.cos (qC * x) * qC) -
        N * (Complex.sinh (qC * x) * qC - -Complex.sin (qC * x) * qC))) x :=
    (((hsh.add hsn).const_mul D).sub ((hch.sub hcs).const_mul N)).const_mul qC
  convert hd using 1; rw [Wmode2]; ring

private lemma hasDerivAt_Wmode2 (D N x : ℂ) :
    HasDerivAt (Wmode2 D N) (Wmode3 D N x) x := by
  obtain ⟨hch, hsh, hcs, hsn⟩ := hasDerivAt_Wmode_basis x
  have hd : HasDerivAt (Wmode2 D N)
      (qC ^ 2 * (D * (Complex.sinh (qC * x) * qC + -Complex.sin (qC * x) * qC) -
        N * (Complex.cosh (qC * x) * qC + Complex.cos (qC * x) * qC))) x :=
    (((hch.add hcs).const_mul D).sub ((hsh.add hsn).const_mul N)).const_mul (qC ^ 2)
  convert hd using 1; rw [Wmode3]; ring

private lemma hasDerivAt_Wmode3 (D N x : ℂ) :
    HasDerivAt (Wmode3 D N) (Wmode4 D N x) x := by
  obtain ⟨hch, hsh, hcs, hsn⟩ := hasDerivAt_Wmode_basis x
  have hd : HasDerivAt (Wmode3 D N)
      (qC ^ 3 * (D * (Complex.cosh (qC * x) * qC - Complex.cos (qC * x) * qC) -
        N * (Complex.sinh (qC * x) * qC + -Complex.sin (qC * x) * qC))) x :=
    (((hsh.sub hsn).const_mul D).sub ((hch.add hcs).const_mul N)).const_mul (qC ^ 3)
  convert hd using 1; rw [Wmode4, Wmode0]; ring

private lemma contDiff_re_mul_Wmode0 (c D N : ℂ) :
    ContDiff ℝ 4 (fun x : ℝ ↦ (c * Wmode0 D N x).re) := by
  have hC : ContDiff ℂ 4 (fun x : ℂ ↦ c * Wmode0 D N x) := by
    refine contDiff_const.mul ?_
    have hq : ContDiff ℂ 4 (fun x : ℂ ↦ qC * x) := contDiff_const.mul contDiff_id
    exact ((Complex.contDiff_cosh.comp hq).sub (Complex.contDiff_cos.comp hq)).const_smul D
      |>.sub (((Complex.contDiff_sinh.comp hq).sub (Complex.contDiff_sin.comp hq)).const_smul N)
  exact hC.real_of_complex

private lemma deriv_re_mul_Wmode0 (c D N : ℂ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (c * Wmode0 D N y).re) x = (c * Wmode1 D N x).re :=
  ((hasDerivAt_Wmode0 D N x).const_mul c).real_of_complex.deriv

private lemma iteratedDeriv2_re_mul_Wmode0 (c D N : ℂ) (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ (c * Wmode0 D N y).re) x = (c * Wmode2 D N x).re := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun y : ℝ ↦ (c * Wmode0 D N y).re) = fun y : ℝ ↦ (c * Wmode1 D N y).re :=
    funext (deriv_re_mul_Wmode0 c D N)
  rw [hfun]
  exact ((hasDerivAt_Wmode1 D N x).const_mul c).real_of_complex.deriv

private lemma iteratedDeriv3_re_mul_Wmode0 (c D N : ℂ) (x : ℝ) :
    iteratedDeriv 3 (fun y : ℝ ↦ (c * Wmode0 D N y).re) x = (c * Wmode3 D N x).re := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 (fun y : ℝ ↦ (c * Wmode0 D N y).re) =
      fun y : ℝ ↦ (c * Wmode2 D N y).re :=
    funext (iteratedDeriv2_re_mul_Wmode0 c D N)
  rw [hfun]
  exact ((hasDerivAt_Wmode2 D N x).const_mul c).real_of_complex.deriv

private lemma iteratedDeriv4_re_mul_Wmode0 (c D N : ℂ) (x : ℝ) :
    iteratedDeriv 4 (fun y : ℝ ↦ (c * Wmode0 D N y).re) x = (c * Wmode4 D N x).re := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 3 (fun y : ℝ ↦ (c * Wmode0 D N y).re) =
      fun y : ℝ ↦ (c * Wmode3 D N y).re :=
    funext (iteratedDeriv3_re_mul_Wmode0 c D N)
  rw [hfun]
  exact ((hasDerivAt_Wmode3 D N x).const_mul c).real_of_complex.deriv

private lemma Wmode0_zero (D N : ℂ) : Wmode0 D N 0 = 0 := by simp [Wmode0]

private lemma Wmode1_zero (D N : ℂ) : Wmode1 D N 0 = 0 := by simp [Wmode1]

private lemma Wmode0_one (ka : ℝ) : Wmode0 (DC ka) (NC ka) 1 = W1C ka := by
  rw [Wmode0, mul_one, W1C_expand]

private lemma Wmode1_one (ka : ℝ) : Wmode1 (DC ka) (NC ka) 1 = Q0C := by
  rw [Wmode1, mul_one, ← Q0C_expand ka]

private lemma Wmode2_one (ka : ℝ) : Wmode2 (DC ka) (NC ka) 1 = -(ka : ℂ) * zC * Q0C := by
  rw [Wmode2, mul_one, ← neg_ka_zC_Q0C_expand ka]

private lemma Wmode3_one (ka : ℝ) : Wmode3 (DC ka) (NC ka) 1 = W3C ka := by
  rw [Wmode3, mul_one, ← W3C_expand ka]

private lemma qC_pow_four_add_zC_sq : qC ^ 4 + zC ^ 2 = 0 := by
  rw [zC_def]; ring_nf; simp [Complex.I_sq]

private lemma contDiff_re_mul_exp (c : ℂ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ (c * Complex.exp (zC * t)).re) :=
  (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))).real_of_complex

private lemma hasDerivAt_re_mul_exp (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c * Complex.exp (zC * s)).re)
      ((c * zC * Complex.exp (zC * t)).re) t := by
  have hd : HasDerivAt (fun s : ℂ ↦ c * Complex.exp (zC * s))
      (c * zC * Complex.exp (zC * t)) t := by
    have hz : HasDerivAt (fun s : ℂ ↦ zC * s) zC t := by
      simpa only [mul_one] using (hasDerivAt_id' (t : ℂ)).const_mul zC
    convert (hz.cexp).const_mul c using 1; ring
  exact hd.real_of_complex

private lemma derivWithin_re_mul_exp {T : ℝ} (hT : 0 < T) (c : ℂ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (fun s : ℝ ↦ (c * Complex.exp (zC * s)).re) (Icc 0 T) t =
      (c * zC * Complex.exp (zC * t)).re :=
  (hasDerivAt_re_mul_exp c t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma iteratedDerivWithin2_re_mul_exp {T : ℝ} (hT : 0 < T) (c : ℂ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin 2 (fun s : ℝ ↦ (c * Complex.exp (zC * s)).re) (Icc 0 T) t =
      (c * zC ^ 2 * Complex.exp (zC * t)).re := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (fun _ hs ↦ derivWithin_re_mul_exp hT c hs)
      (derivWithin_re_mul_exp hT c ht)]
  convert (hasDerivAt_re_mul_exp (c * zC) t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hT t ht) using 1
  ring_nf

private lemma re_complex_mul_decomp (a b : ℂ) :
    (a * b).re = a.re * b.re + (Complex.I * a).re * ((-Complex.I) * b).re := by
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.neg_re, Complex.neg_im, neg_zero]
  ring

private lemma beamStateEnergy_smul_scale {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (k_r k_d c : ℝ) (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamStateEnergy hℓ ρ r k_r k_d (c • w) (c • v) =
      c ^ 2 * beamStateEnergy hℓ ρ r k_r k_d w v := by
  rw [beamStateEnergy_def, beamStateEnergy_def]
  have hgr : W1p.gradient (Wkp.derivW1pL 0 ℓ 2 (c • w)) =
      c • W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) := by
    rw [map_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  rw [hgr]
  simp only [map_smul, smul_eq_mul]
  have hL : (fun x ↦ ρ x * ((c • v) x) ^ 2 + Wkp.value 2 r x *
      ((c • W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w)) x) ^ 2) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun x ↦ c ^ 2 * (ρ x * (v x) ^ 2 + Wkp.value 2 r x *
        (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) := by
    filter_upwards [Lp.coeFn_smul c v,
      Lp.coeFn_smul c (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w))] with x h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  rw [intervalIntegral_congr_ae_Ioo' hℓ.le hL, intervalIntegral.integral_const_mul]
  ring

private lemma norm_Wmode0_le_216 {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖Wmode0 (DC ka) (NC ka) x‖ ≤ 216 := by
  have he188 : Real.exp (47 / 25) ≤ 7 := by
    linarith [((inBox_def _ _ _).1 bnd_e_188).2]
  have he01 : Real.exp (1 / 10) ≤ 2 := by
    linarith [((inBox_def _ _ _).1 bnd_e_01).2]
  have hre_le : Real.exp (47 / 25 * x) ≤ 7 :=
    (Real.exp_le_exp.2 (by nlinarith [hx.1, hx.2])).trans he188
  have hre_neg : Real.exp (-(47 / 25 * x)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hx.1])
  have him_le : Real.exp (1 / 10 * x) ≤ 2 :=
    (Real.exp_le_exp.2 (by nlinarith [hx.1, hx.2])).trans he01
  have him_neg : Real.exp (-(1 / 10 * x)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hx.1])
  have hqx_re : (qC * (x : ℂ)).re = 47 / 25 * x := by
    simp [qC_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hqx_im : (qC * (x : ℂ)).im = 1 / 10 * x := by
    simp [qC_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hch : ‖Complex.cosh (qC * (x : ℂ))‖ ≤ 4 := by
    rw [Complex.cosh, norm_div, Complex.norm_ofNat]
    have h2 : ‖Complex.exp (qC * (x : ℂ)) + Complex.exp (-(qC * (x : ℂ)))‖ ≤
        ‖Complex.exp (qC * (x : ℂ))‖ + ‖Complex.exp (-(qC * (x : ℂ)))‖ := norm_add_le _ _
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, hqx_re] at h2
    linarith
  have hsh : ‖Complex.sinh (qC * (x : ℂ))‖ ≤ 4 := by
    rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    have h2 : ‖Complex.exp (qC * (x : ℂ)) - Complex.exp (-(qC * (x : ℂ)))‖ ≤
        ‖Complex.exp (qC * (x : ℂ))‖ + ‖Complex.exp (-(qC * (x : ℂ)))‖ := norm_sub_le _ _
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, hqx_re] at h2
    linarith
  have hcs : ‖Complex.cos (qC * (x : ℂ))‖ ≤ 3 / 2 := by
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    have h2 : ‖Complex.exp (qC * (x : ℂ) * Complex.I) +
          Complex.exp (-(qC * (x : ℂ)) * Complex.I)‖ ≤
        ‖Complex.exp (qC * (x : ℂ) * Complex.I)‖ +
          ‖Complex.exp (-(qC * (x : ℂ)) * Complex.I)‖ := norm_add_le _ _
    rw [Complex.norm_exp, Complex.norm_exp] at h2
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      mul_zero, mul_one, zero_sub, neg_neg, hqx_im] at h2
    linarith
  have hsn : ‖Complex.sin (qC * (x : ℂ))‖ ≤ 3 / 2 := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have h2 : ‖Complex.exp (-(qC * (x : ℂ)) * Complex.I) -
          Complex.exp (qC * (x : ℂ) * Complex.I)‖ ≤
        ‖Complex.exp (-(qC * (x : ℂ)) * Complex.I)‖ +
          ‖Complex.exp (qC * (x : ℂ) * Complex.I)‖ := norm_sub_le _ _
    rw [Complex.norm_exp, Complex.norm_exp] at h2
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      mul_zero, mul_one, zero_sub, neg_neg, hqx_im] at h2
    linarith
  have hB : ‖Complex.cosh (qC * (x : ℂ)) - Complex.cos (qC * (x : ℂ))‖ ≤ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have hA : ‖Complex.sinh (qC * (x : ℂ)) - Complex.sin (qC * (x : ℂ))‖ ≤ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have hD_box := (inCBox_def _ _ _ _ _).1 (bnd_DC hka)
  have hN_box := (inCBox_def _ _ _ _ _).1 (bnd_NC hka)
  have hD_re := (inBox_def _ _ _).1 hD_box.1
  have hD_im := (inBox_def _ _ _).1 hD_box.2
  have hN_re := (inBox_def _ _ _).1 hN_box.1
  have hN_im := (inBox_def _ _ _).1 hN_box.2
  have hD : ‖DC ka‖ ≤ 20 := by
    refine (Complex.norm_le_abs_re_add_abs_im (DC ka)).trans ?_
    rw [abs_of_nonneg (by linarith [hD_re.1]), abs_of_nonneg (by linarith [hD_im.1])]
    linarith [hD_re.2, hD_im.2]
  have hN : ‖NC ka‖ ≤ 16 := by
    refine (Complex.norm_le_abs_re_add_abs_im (NC ka)).trans ?_
    rw [abs_of_nonneg (by linarith [hN_re.1]), abs_of_nonneg (by linarith [hN_im.1])]
    linarith [hN_re.2, hN_im.2]
  rw [Wmode0]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 : ‖DC ka‖ * ‖Complex.cosh (qC * (x : ℂ)) - Complex.cos (qC * (x : ℂ))‖ ≤ 20 * 6 :=
    mul_le_mul hD hB (norm_nonneg _) (by norm_num)
  have h2 : ‖NC ka‖ * ‖Complex.sinh (qC * (x : ℂ)) - Complex.sin (qC * (x : ℂ))‖ ≤ 16 * 6 :=
    mul_le_mul hN hA (norm_nonneg _) (by norm_num)
  linarith

private def ω0 : ℝ := 8811 / 2500

private def mastT : ℝ := 6 * Real.pi / ω0

private lemma ω0_pos : 0 < ω0 := by norm_num [ω0]

private lemma mastT_gt : (5348 / 1000 : ℝ) < mastT := by
  have hpi := Real.pi_gt_d4
  dsimp [mastT, ω0]
  linarith

private lemma mastT_lt : mastT < 5349 / 1000 := by
  have hpi := Real.pi_lt_d4
  dsimp [mastT, ω0]
  linarith

private lemma mastT_pos : 0 < mastT := lt_trans (by norm_num) mastT_gt

private lemma zC_re_eq : zC.re = -47 / 125 := by
  simp [zC_def, qC_def, sq]; norm_num

private lemma zC_im_eq : zC.im = ω0 := by
  simp [zC_def, qC_def, sq, ω0]; norm_num

private def φ₁ (t : ℝ) : ℝ := (Complex.exp (zC * t)).re

private def φ₂ (t : ℝ) : ℝ := (Complex.I * Complex.exp (zC * t)).re

private lemma φ₁_zero : φ₁ 0 = 1 := by simp [φ₁]

private lemma φ₂_zero : φ₂ 0 = 0 := by simp [φ₂]

private lemma contDiff_φ₁ : ContDiff ℝ 2 φ₁ := by
  have h : φ₁ = fun t : ℝ ↦ ((1 : ℂ) * Complex.exp (zC * (t : ℂ))).re := by
    ext t; simp [φ₁]
  rw [h]; exact contDiff_re_mul_exp 1

private lemma contDiff_φ₂ : ContDiff ℝ 2 φ₂ := contDiff_re_mul_exp Complex.I

private lemma derivWithin_φ₁ {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin φ₁ (Icc 0 T) t = (zC * Complex.exp (zC * t)).re := by
  have h : φ₁ = fun s : ℝ ↦ ((1 : ℂ) * Complex.exp (zC * (s : ℂ))).re := by
    ext s; simp [φ₁]
  rw [h]; simpa only [one_mul] using derivWithin_re_mul_exp hT 1 ht

private lemma derivWithin_φ₂ {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin φ₂ (Icc 0 T) t = (Complex.I * (zC * Complex.exp (zC * t))).re := by
  have h : φ₂ = fun s : ℝ ↦ (Complex.I * Complex.exp (zC * (s : ℂ))).re := rfl
  rw [h, derivWithin_re_mul_exp hT Complex.I ht, mul_assoc]

private lemma iteratedDerivWithin2_φ₁ {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin 2 φ₁ (Icc 0 T) t = (zC ^ 2 * Complex.exp (zC * t)).re := by
  have h : φ₁ = fun s : ℝ ↦ ((1 : ℂ) * Complex.exp (zC * (s : ℂ))).re := by
    ext s; simp [φ₁]
  rw [h]; simpa only [one_mul] using iteratedDerivWithin2_re_mul_exp hT 1 ht

private lemma iteratedDerivWithin2_φ₂ {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin 2 φ₂ (Icc 0 T) t =
      (Complex.I * (zC ^ 2 * Complex.exp (zC * t))).re := by
  have h : φ₂ = fun s : ℝ ↦ (Complex.I * Complex.exp (zC * (s : ℂ))).re := rfl
  rw [h, iteratedDerivWithin2_re_mul_exp hT Complex.I ht, mul_assoc]

private lemma exists_spatial_modes (ka0 kv0 : ℝ)
    (hbc_kv : W3C ka0 = (kv0 : ℂ) * (zC * W1C ka0)) :
    ∃ w₁₄ w₂₄ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4,
      let w₁₂ := Wkp.toW2pL 0 1 2 w₁₄
      let w₂₂ := Wkp.toW2pL 0 1 2 w₂₄
      let d₁₂ := Wkp.secondDerivW2pL 0 1 2 w₁₄
      let d₂₂ := Wkp.secondDerivW2pL 0 1 2 w₂₄
      ((Wkp.value 2 w₁₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ (Wmode0 (DC ka0) (NC ka0) x).re) ∧
      ((Wkp.value 2 w₂₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ((-Complex.I) * Wmode0 (DC ka0) (NC ka0) x).re) ∧
      w₁₂ ∈ Wkp.clampedSubmodule zero_lt_one 2 ∧
      w₂₂ ∈ Wkp.clampedSubmodule zero_lt_one 2 ∧
      beamRightValueL zero_lt_one w₁₂ = (W1C ka0).re ∧
      beamRightValueL zero_lt_one w₂₂ = ((-Complex.I) * W1C ka0).re ∧
      beamRightDerivL zero_lt_one w₁₂ = Q0C.re ∧
      beamRightDerivL zero_lt_one w₂₂ = ((-Complex.I) * Q0C).re ∧
      beamRightValueL zero_lt_one d₁₂ = (-(ka0 : ℂ) * zC * Q0C).re ∧
      beamRightValueL zero_lt_one d₂₂ = ((-Complex.I) * (-(ka0 : ℂ) * zC * Q0C)).re ∧
      beamRightDerivL zero_lt_one d₁₂ = ((kv0 : ℂ) * (zC * W1C ka0)).re ∧
      beamRightDerivL zero_lt_one d₂₂ = ((-Complex.I) * ((kv0 : ℂ) * (zC * W1C ka0))).re ∧
      ((W1p.gradient (Wkp.derivW1pL 0 1 2 d₁₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ (Wmode4 (DC ka0) (NC ka0) x).re) ∧
      ((W1p.gradient (Wkp.derivW1pL 0 1 2 d₂₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ((-Complex.I) * Wmode4 (DC ka0) (NC ka0) x).re) := by
  let D : ℂ := DC ka0
  let N : ℂ := NC ka0
  let f₁ : ℝ → ℝ := fun x ↦ (Wmode0 D N x).re
  let f₂ : ℝ → ℝ := fun x ↦ ((-Complex.I) * Wmode0 D N x).re
  have hf₁_cd : ContDiff ℝ 4 f₁ := by
    simpa only [f₁, one_mul] using contDiff_re_mul_Wmode0 1 D N
  have hf₂_cd : ContDiff ℝ 4 f₂ := contDiff_re_mul_Wmode0 (-Complex.I) D N
  obtain ⟨w₁₄, hw₁0, _, _, _, hw₁4, hc₁0, hc₁1, hc₁2, hc₁3⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) zero_lt_one hf₁_cd.contDiffOn
  obtain ⟨w₂₄, hw₂0, _, _, _, hw₂4, hc₂0, hc₂1, hc₂2, hc₂3⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) zero_lt_one hf₂_cd.contDiffOn
  let w₁₂ := Wkp.toW2pL 0 1 2 w₁₄
  let w₂₂ := Wkp.toW2pL 0 1 2 w₂₄
  let d₁₂ := Wkp.secondDerivW2pL 0 1 2 w₁₄
  let d₂₂ := Wkp.secondDerivW2pL 0 1 2 w₂₄
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc₁1_eq : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one w₁₂ x =
      (Wmode1 D N x.1).re := fun x ↦ by
    rw [hc₁1 x, ← iteratedDerivWithin_one,
      iteratedDerivWithin_eq_iteratedDeriv hud (hf₁_cd.contDiffAt.of_le (by norm_num)) x.2,
      iteratedDeriv_one]
    simpa only [f₁, one_mul] using deriv_re_mul_Wmode0 1 D N x.1
  have hc₂1_eq : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one w₂₂ x =
      ((-Complex.I) * Wmode1 D N x.1).re := fun x ↦ by
    rw [hc₂1 x, ← iteratedDerivWithin_one,
      iteratedDerivWithin_eq_iteratedDeriv hud (hf₂_cd.contDiffAt.of_le (by norm_num)) x.2,
      iteratedDeriv_one]
    exact deriv_re_mul_Wmode0 (-Complex.I) D N x.1
  have hc₁2_eq : ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 d₁₂) x =
        (Wmode2 D N x.1).re := fun x ↦ by
    rw [hc₁2 x, iteratedDerivWithin_eq_iteratedDeriv hud
      (hf₁_cd.contDiffAt.of_le (by norm_num)) x.2]
    simpa only [f₁, one_mul] using iteratedDeriv2_re_mul_Wmode0 1 D N x.1
  have hc₂2_eq : ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 d₂₂) x =
        ((-Complex.I) * Wmode2 D N x.1).re := fun x ↦ by
    rw [hc₂2 x, iteratedDerivWithin_eq_iteratedDeriv hud
      (hf₂_cd.contDiffAt.of_le (by norm_num)) x.2]
    exact iteratedDeriv2_re_mul_Wmode0 (-Complex.I) D N x.1
  have hc₁3_eq : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one d₁₂ x =
      (Wmode3 D N x.1).re := fun x ↦ by
    rw [hc₁3 x, iteratedDerivWithin_eq_iteratedDeriv hud
      (hf₁_cd.contDiffAt.of_le (by norm_num)) x.2]
    simpa only [f₁, one_mul] using iteratedDeriv3_re_mul_Wmode0 1 D N x.1
  have hc₂3_eq : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one d₂₂ x =
      ((-Complex.I) * Wmode3 D N x.1).re := fun x ↦ by
    rw [hc₂3 x, iteratedDerivWithin_eq_iteratedDeriv hud
      (hf₂_cd.contDiffAt.of_le (by norm_num)) x.2]
    exact iteratedDeriv3_re_mul_Wmode0 (-Complex.I) D N x.1
  refine ⟨w₁₄, w₂₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Wkp.value_toW2pL]; exact hw₁0
  · rw [Wkp.value_toW2pL]; exact hw₂0
  · rw [Wkp.mem_clampedSubmodule_iff, hc₁0 ⟨0, left_mem_Icc.2 zero_le_one⟩,
      hc₁1_eq ⟨0, left_mem_Icc.2 zero_le_one⟩]
    exact ⟨by simp [f₁, Wmode0_zero], by simp [Wmode1_zero]⟩
  · rw [Wkp.mem_clampedSubmodule_iff, hc₂0 ⟨0, left_mem_Icc.2 zero_le_one⟩,
      hc₂1_eq ⟨0, left_mem_Icc.2 zero_le_one⟩]
    exact ⟨by simp [f₂, Wmode0_zero], by simp [Wmode1_zero]⟩
  · rw [beamRightValueL_apply, hc₁0 ⟨1, right_mem_Icc.2 zero_le_one⟩]
    dsimp [f₁, D, N]; simp only [Wmode0_one]
  · rw [beamRightValueL_apply, hc₂0 ⟨1, right_mem_Icc.2 zero_le_one⟩]
    dsimp [f₂, D, N]; simp only [Wmode0_one]
  · rw [beamRightDerivL_apply, hc₁1_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
    dsimp [D, N]; simp only [Wmode1_one]
  · rw [beamRightDerivL_apply, hc₂1_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
    dsimp [D, N]; simp only [Wmode1_one]
  · rw [beamRightValueL_apply, hc₁2_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
    dsimp [D, N]; simp only [Wmode2_one]
  · rw [beamRightValueL_apply, hc₂2_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
    dsimp [D, N]; simp only [Wmode2_one]
  · rw [beamRightDerivL_apply, hc₁3_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
    dsimp [D, N]; simp only [Wmode3_one, hbc_kv]
  · rw [beamRightDerivL_apply, hc₂3_eq ⟨1, right_mem_Icc.2 zero_le_one⟩]
    dsimp [D, N]; simp only [Wmode3_one, hbc_kv]
  · filter_upwards [hw₁4] with x hx4
    rw [hx4]
    simpa only [f₁, one_mul] using iteratedDeriv4_re_mul_Wmode0 1 D N x
  · filter_upwards [hw₂4] with x hx4
    rw [hx4, iteratedDeriv4_re_mul_Wmode0 (-Complex.I) D N x]

private lemma two_mode_isRegularWeakSolution {T ka0 kv0 S : ℝ} (hT : 0 < T)
    (w₁₄ w₂₄ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4)
    (hw₁_val : (Wkp.value 2 (Wkp.toW2pL 0 1 2 w₁₄) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (Wmode0 (DC ka0) (NC ka0) x).re)
    (hw₂_val : (Wkp.value 2 (Wkp.toW2pL 0 1 2 w₂₄) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ((-Complex.I) * Wmode0 (DC ka0) (NC ka0) x).re)
    (hw₁_clamp : Wkp.toW2pL 0 1 2 w₁₄ ∈ Wkp.clampedSubmodule zero_lt_one 2)
    (hw₂_clamp : Wkp.toW2pL 0 1 2 w₂₄ ∈ Wkp.clampedSubmodule zero_lt_one 2)
    (hw₁_rv : beamRightValueL zero_lt_one (Wkp.toW2pL 0 1 2 w₁₄) = (W1C ka0).re)
    (hw₂_rv : beamRightValueL zero_lt_one (Wkp.toW2pL 0 1 2 w₂₄) = ((-Complex.I) * W1C ka0).re)
    (hw₁_rd : beamRightDerivL zero_lt_one (Wkp.toW2pL 0 1 2 w₁₄) = Q0C.re)
    (hw₂_rd : beamRightDerivL zero_lt_one (Wkp.toW2pL 0 1 2 w₂₄) = ((-Complex.I) * Q0C).re)
    (hd₁_rv : beamRightValueL zero_lt_one (Wkp.secondDerivW2pL 0 1 2 w₁₄) =
      (-(ka0 : ℂ) * zC * Q0C).re)
    (hd₂_rv : beamRightValueL zero_lt_one (Wkp.secondDerivW2pL 0 1 2 w₂₄) =
      ((-Complex.I) * (-(ka0 : ℂ) * zC * Q0C)).re)
    (hd₁_rd : beamRightDerivL zero_lt_one (Wkp.secondDerivW2pL 0 1 2 w₁₄) =
      ((kv0 : ℂ) * (zC * W1C ka0)).re)
    (hd₂_rd : beamRightDerivL zero_lt_one (Wkp.secondDerivW2pL 0 1 2 w₂₄) =
      ((-Complex.I) * ((kv0 : ℂ) * (zC * W1C ka0))).re)
    (hfourth₁ : (W1p.gradient (Wkp.derivW1pL 0 1 2 (Wkp.secondDerivW2pL 0 1 2 w₁₄)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ (Wmode4 (DC ka0) (NC ka0) x).re)
    (hfourth₂ : (W1p.gradient (Wkp.derivW1pL 0 1 2 (Wkp.secondDerivW2pL 0 1 2 w₂₄)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ((-Complex.I) * Wmode4 (DC ka0) (NC ka0) x).re) :
    let w₁₂ := Wkp.toW2pL 0 1 2 w₁₄
    let w₂₂ := Wkp.toW2pL 0 1 2 w₂₄
    let hφ₁_cd : ContDiffOn ℝ 2 φ₁ (Icc 0 T) := contDiff_φ₁.contDiffOn
    let hφ₂_cd : ContDiffOn ℝ 2 φ₂ (Icc 0 T) := contDiff_φ₂.contDiffOn
    let u := separableBeamU w₁₄ φ₁ hφ₁_cd + separableBeamU w₂₄ φ₂ hφ₂_cd
    let u_t := separableBeamUt hT w₁₄ φ₁ hφ₁_cd + separableBeamUt hT w₂₄ φ₂ hφ₂_cd
    let u_tt := separableBeamUtt hT w₁₄ φ₁ hφ₁_cd + separableBeamUtt hT w₂₄ φ₂ hφ₂_cd
    let u₀ := w₁₂
    let u₁ := (zC.re) • Wkp.value 2 w₁₂ + (Complex.I * zC).re • Wkp.value 2 w₂₂
    IsRegularWeakSolution zero_lt_one hT (constLpTop 1 S) (constLpTop 1 0)
      (constWkpTwo zero_lt_one S) 0 0 (S * ka0) (S * kv0) u₀ u₁ u u_t u_tt := by
  intro w₁₂ w₂₂ hφ₁_cd hφ₂_cd u u_t u_tt u₀ u₁
  have h_ut_weak :
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 1 2).compLp u) u_t 1 := by
    have hcomp : ((Wkp.toW2pL 0 1 2).compLp u) =
        (Wkp.toW2pL 0 1 2).compLp (separableBeamU w₁₄ φ₁ hφ₁_cd) +
          (Wkp.toW2pL 0 1 2).compLp (separableBeamU w₂₄ φ₂ hφ₂_cd) :=
      map_add ((Wkp.toW2pL 0 1 2).compLpL 2 (volume.restrict (Ioo 0 T))) _ _
    rw [hcomp]
    exact hasWeakLineDerivOn_add_lp
      (hasWeakLineDerivOn_separableBeamU hT w₁₄ φ₁ hφ₁_cd)
      (hasWeakLineDerivOn_separableBeamU hT w₂₄ φ₂ hφ₂_cd)
  have h_utt_weak :
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1 := by
    have hcomp : ((Wkp.valueL 2).compLp u_t) =
        (Wkp.valueL 2).compLp (separableBeamUt hT w₁₄ φ₁ hφ₁_cd) +
          (Wkp.valueL 2).compLp (separableBeamUt hT w₂₄ φ₂ hφ₂_cd) :=
      map_add ((Wkp.valueL 2).compLpL 2 (volume.restrict (Ioo 0 T))) _ _
    rw [hcomp]
    exact hasWeakLineDerivOn_add_lp
      (hasWeakLineDerivOn_separableBeamUt hT w₁₄ φ₁ hφ₁_cd)
      (hasWeakLineDerivOn_separableBeamUt hT w₂₄ φ₂ hφ₂_cd)
  have hdisp : ∀ s : Icc 0 T,
      beamDispTrace hT u u_t s = φ₁ s.1 • w₁₂ + φ₂ s.1 • w₂₂ := fun s ↦ by
    have hcomp : ((Wkp.toW2pL 0 1 2).compLp u) =
        (Wkp.toW2pL 0 1 2).compLp (separableBeamU w₁₄ φ₁ hφ₁_cd) +
          (Wkp.toW2pL 0 1 2).compLp (separableBeamU w₂₄ φ₂ hφ₂_cd) :=
      map_add ((Wkp.toW2pL 0 1 2).compLpL 2 (volume.restrict (Ioo 0 T))) _ _
    rw [beamDispTrace_def, hcomp, bochnerIntervalTrace_add hT
      (hasWeakLineDerivOn_separableBeamU hT w₁₄ φ₁ hφ₁_cd)
      (hasWeakLineDerivOn_separableBeamU hT w₂₄ φ₂ hφ₂_cd),
      ContinuousMap.add_apply, ← beamDispTrace_def, ← beamDispTrace_def,
      beamDispTrace_separableBeamU, beamDispTrace_separableBeamU]
  have hvel : ∀ s : Icc 0 T,
      beamVelTrace hT u_t u_tt s =
        derivWithin φ₁ (Icc 0 T) s.1 • Wkp.value 2 w₁₂ +
          derivWithin φ₂ (Icc 0 T) s.1 • Wkp.value 2 w₂₂ := fun s ↦ by
    have hcomp : ((Wkp.valueL 2).compLp u_t) =
        (Wkp.valueL 2).compLp (separableBeamUt hT w₁₄ φ₁ hφ₁_cd) +
          (Wkp.valueL 2).compLp (separableBeamUt hT w₂₄ φ₂ hφ₂_cd) :=
      map_add ((Wkp.valueL 2).compLpL 2 (volume.restrict (Ioo 0 T))) _ _
    rw [beamVelTrace_def, hcomp, bochnerIntervalTrace_add hT
      (hasWeakLineDerivOn_separableBeamUt hT w₁₄ φ₁ hφ₁_cd)
      (hasWeakLineDerivOn_separableBeamUt hT w₂₄ φ₂ hφ₂_cd),
      ContinuousMap.add_apply, ← beamVelTrace_def, ← beamVelTrace_def,
      beamVelTrace_separableBeamUt, beamVelTrace_separableBeamUt]
  have hbm_fourth₁ :
      (W1p.gradient (Wkp.derivW1pL 0 1 2
        (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one S) w₁₄)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ S * (Wmode4 (DC ka0) (NC ka0) x).re := by
    filter_upwards [gradient_derivW1pL_beamBendingMoment_const zero_lt_one S w₁₄, hfourth₁]
      with x h1 hx4
    rw [h1, hx4]
  have hbm_fourth₂ :
      (W1p.gradient (Wkp.derivW1pL 0 1 2
        (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one S) w₂₄)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ S * ((-Complex.I) * Wmode4 (DC ka0) (NC ka0) x).re := by
    filter_upwards [gradient_derivW1pL_beamBendingMoment_const zero_lt_one S w₂₄, hfourth₂]
      with x h1 hx4
    rw [h1, hx4]
  rw [isRegularWeakSolution_iff]
  refine ⟨h_ut_weak, h_utt_weak, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (separableBeamUt hT w₁₄ φ₁ hφ₁_cd)
        (separableBeamUt hT w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamUt hT w₁₄ φ₁ hφ₁_cd,
      coeFn_separableBeamUt hT w₂₄ φ₂ hφ₂_cd] with t hadd ht₁ ht₂
    rw [hadd, Pi.add_apply, ht₁, ht₂]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw₁_clamp)
      (Submodule.smul_mem _ _ hw₂_clamp)
  · intro s; rw [hdisp s]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw₁_clamp)
      (Submodule.smul_mem _ _ hw₂_clamp)
  · rw [hdisp ⟨0, left_mem_Icc.2 hT.le⟩, φ₁_zero, φ₂_zero, one_smul, zero_smul, add_zero]
  · rw [hvel ⟨0, left_mem_Icc.2 hT.le⟩, derivWithin_φ₁ hT (left_mem_Icc.2 hT.le),
      derivWithin_φ₂ hT (left_mem_Icc.2 hT.le)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_add (separableBeamU w₁₄ φ₁ hφ₁_cd) (separableBeamU w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamU w₁₄ φ₁ hφ₁_cd, coeFn_separableBeamU w₂₄ φ₂ hφ₂_cd,
      Lp.coeFn_add (separableBeamUt hT w₁₄ φ₁ hφ₁_cd) (separableBeamUt hT w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamUt hT w₁₄ φ₁ hφ₁_cd, coeFn_separableBeamUt hT w₂₄ φ₂ hφ₂_cd,
      Lp.coeFn_add (separableBeamUtt hT w₁₄ φ₁ hφ₁_cd) (separableBeamUtt hT w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamUtt hT w₁₄ φ₁ hφ₁_cd, coeFn_separableBeamUtt hT w₂₄ φ₂ hφ₂_cd]
      with t htI hu_add hu₁ hu₂ hut_add hut₁ hut₂ hutt_add hutt₁ hutt₂
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
    have hfourth_t :
        (W1p.gradient (Wkp.derivW1pL 0 1 2
          (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one S) (u t))) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo 0 1)]
          fun x ↦ S * (φ₁ t * (Wmode4 (DC ka0) (NC ka0) x).re +
            φ₂ t * ((-Complex.I) * Wmode4 (DC ka0) (NC ka0) x).re) := by
      have hu_t_eq : u t = φ₁ t • w₁₄ + φ₂ t • w₂₄ := by
        rw [hu_add, Pi.add_apply, hu₁, hu₂]
      rw [hu_t_eq, map_add, map_add, ← W1p.gradientL_apply, map_add, map_smul, map_smul,
        map_smul, map_smul, map_smul, map_smul, W1p.gradientL_apply, W1p.gradientL_apply]
      filter_upwards [Lp.coeFn_add
          (φ₁ t • W1p.gradient (Wkp.derivW1pL 0 1 2
            (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one S) w₁₄)))
          (φ₂ t • W1p.gradient (Wkp.derivW1pL 0 1 2
            (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one S) w₂₄))),
        Lp.coeFn_smul (φ₁ t) (W1p.gradient (Wkp.derivW1pL 0 1 2
          (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one S) w₁₄))),
        Lp.coeFn_smul (φ₂ t) (W1p.gradient (Wkp.derivW1pL 0 1 2
          (beamBendingMoment zero_lt_one (constWkpTwo zero_lt_one S) w₂₄))),
        hbm_fourth₁, hbm_fourth₂] with x hadd hsm₁ hsm₂ h4₁ h4₂
      rw [hadd, Pi.add_apply, hsm₁, hsm₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, h4₁, h4₂]
      ring
    have hutt_t_eq : u_tt t =
        iteratedDerivWithin 2 φ₁ (Icc 0 T) t • Wkp.value 2 w₁₂ +
          iteratedDerivWithin 2 φ₂ (Icc 0 T) t • Wkp.value 2 w₂₂ := by
      rw [hutt_add, Pi.add_apply, hutt₁, hutt₂]
    have hut_t_eq : u_t t =
        derivWithin φ₁ (Icc 0 T) t • w₁₂ + derivWithin φ₂ (Icc 0 T) t • w₂₂ := by
      rw [hut_add, Pi.add_apply, hut₁, hut₂]
    rw [hutt_t_eq, hut_t_eq, Wkp.value_add, Wkp.value_smul, Wkp.value_smul]
    filter_upwards [coeFn_constLpTop 1 S, coeFn_constLpTop 1 0, hfourth_t,
      Lp.coeFn_add (iteratedDerivWithin 2 φ₁ (Icc 0 T) t • Wkp.value 2 w₁₂)
        (iteratedDerivWithin 2 φ₂ (Icc 0 T) t • Wkp.value 2 w₂₂),
      Lp.coeFn_smul (iteratedDerivWithin 2 φ₁ (Icc 0 T) t) (Wkp.value 2 w₁₂),
      Lp.coeFn_smul (iteratedDerivWithin 2 φ₂ (Icc 0 T) t) (Wkp.value 2 w₂₂),
      hw₁_val, hw₂_val] with x hm_x h0_x h4_x hadd_tt hsm_tt₁ hsm_tt₂ hval₁ hval₂
    have hm' : constLpTop 1 S x = S := hm_x
    have h0' : constLpTop 1 0 x = 0 := h0_x
    rw [hm', h0', zero_mul, add_zero, hadd_tt, Pi.add_apply, hsm_tt₁, hsm_tt₂, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, hval₁, hval₂, h4_x,
      iteratedDerivWithin2_φ₁ hT ht_Icc, iteratedDerivWithin2_φ₂ hT ht_Icc]
    have h_eq1 : (zC ^ 2 * Complex.exp (zC * t)).re * (Wmode0 (DC ka0) (NC ka0) x).re +
        (Complex.I * (zC ^ 2 * Complex.exp (zC * t))).re *
          ((-Complex.I) * Wmode0 (DC ka0) (NC ka0) x).re =
        (zC ^ 2 * Complex.exp (zC * t) * Wmode0 (DC ka0) (NC ka0) x).re :=
      (re_complex_mul_decomp (zC ^ 2 * Complex.exp (zC * t)) (Wmode0 (DC ka0) (NC ka0) x)).symm
    have h_eq2 : φ₁ t * (Wmode4 (DC ka0) (NC ka0) x).re +
        φ₂ t * ((-Complex.I) * Wmode4 (DC ka0) (NC ka0) x).re =
        (Complex.exp (zC * t) * Wmode4 (DC ka0) (NC ka0) x).re :=
      (re_complex_mul_decomp (Complex.exp (zC * t)) (Wmode4 (DC ka0) (NC ka0) x)).symm
    rw [h_eq1, h_eq2, ← mul_add, ← Complex.add_re, Wmode4]
    have hcancel : zC ^ 2 * Complex.exp (zC * t) * Wmode0 (DC ka0) (NC ka0) x +
        Complex.exp (zC * t) * (qC ^ 4 * Wmode0 (DC ka0) (NC ka0) x) =
        (qC ^ 4 + zC ^ 2) * (Complex.exp (zC * t) * Wmode0 (DC ka0) (NC ka0) x) := by ring
    rw [hcancel, qC_pow_four_add_zC_sq, zero_mul, Complex.zero_re, mul_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_add (separableBeamU w₁₄ φ₁ hφ₁_cd) (separableBeamU w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamU w₁₄ φ₁ hφ₁_cd, coeFn_separableBeamU w₂₄ φ₂ hφ₂_cd,
      Lp.coeFn_add (separableBeamUt hT w₁₄ φ₁ hφ₁_cd) (separableBeamUt hT w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamUt hT w₁₄ φ₁ hφ₁_cd, coeFn_separableBeamUt hT w₂₄ φ₂ hφ₂_cd]
      with t htI hu_add hu₁ hu₂ hut_add hut₁ hut₂
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
    have hu_t_eq : u t = φ₁ t • w₁₄ + φ₂ t • w₂₄ := by
      rw [hu_add, Pi.add_apply, hu₁, hu₂]
    have hut_t_eq : u_t t =
        derivWithin φ₁ (Icc 0 T) t • w₁₂ + derivWithin φ₂ (Icc 0 T) t • w₂₂ := by
      rw [hut_add, Pi.add_apply, hut₁, hut₂]
    rw [hu_t_eq, hut_t_eq, zero_mul, zero_add]
    dsimp only [w₁₂, w₂₂]
    rw [map_add (beamBendingMoment _ _), map_smul (beamBendingMoment _ _),
      map_smul (beamBendingMoment _ _), map_add (beamRightValueL zero_lt_one),
      map_smul (beamRightValueL zero_lt_one), map_smul (beamRightValueL zero_lt_one),
      beamRightValueL_beamBendingMoment_const, beamRightValueL_beamBendingMoment_const,
      hd₁_rv, hd₂_rv, map_add (beamRightDerivL zero_lt_one),
      map_smul (beamRightDerivL zero_lt_one), map_smul (beamRightDerivL zero_lt_one),
      hw₁_rd, hw₂_rd, derivWithin_φ₁ hT ht_Icc, derivWithin_φ₂ hT ht_Icc]
    simp only [smul_eq_mul]
    have h_lhs : φ₁ t * (S * (-(ka0 : ℂ) * zC * Q0C).re) +
        φ₂ t * (S * ((-Complex.I) * (-(ka0 : ℂ) * zC * Q0C)).re) =
        S * (Complex.exp (zC * t) * (-(ka0 : ℂ) * zC * Q0C)).re := by
      rw [re_complex_mul_decomp (Complex.exp (zC * t)) (-(ka0 : ℂ) * zC * Q0C)]
      dsimp [φ₁, φ₂]; ring
    have h_rhs : (zC * Complex.exp (zC * t)).re * Q0C.re +
        (Complex.I * (zC * Complex.exp (zC * t))).re * ((-Complex.I) * Q0C).re =
        (zC * Complex.exp (zC * t) * Q0C).re :=
      (re_complex_mul_decomp (zC * Complex.exp (zC * t)) Q0C).symm
    rw [h_lhs, h_rhs]
    have hid : Complex.exp (zC * t) * (-(ka0 : ℂ) * zC * Q0C) =
        -((ka0 : ℂ) * (zC * Complex.exp (zC * t) * Q0C)) := by ring
    rw [hid, Complex.neg_re, Complex.re_ofReal_mul]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_add (separableBeamU w₁₄ φ₁ hφ₁_cd) (separableBeamU w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamU w₁₄ φ₁ hφ₁_cd, coeFn_separableBeamU w₂₄ φ₂ hφ₂_cd,
      Lp.coeFn_add (separableBeamUt hT w₁₄ φ₁ hφ₁_cd) (separableBeamUt hT w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamUt hT w₁₄ φ₁ hφ₁_cd, coeFn_separableBeamUt hT w₂₄ φ₂ hφ₂_cd]
      with t htI hu_add hu₁ hu₂ hut_add hut₁ hut₂
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
    have hu_t_eq : u t = φ₁ t • w₁₄ + φ₂ t • w₂₄ := by
      rw [hu_add, Pi.add_apply, hu₁, hu₂]
    have hut_t_eq : u_t t =
        derivWithin φ₁ (Icc 0 T) t • w₁₂ + derivWithin φ₂ (Icc 0 T) t • w₂₂ := by
      rw [hut_add, Pi.add_apply, hut₁, hut₂]
    rw [hu_t_eq, hut_t_eq, neg_zero, zero_mul, zero_sub]
    dsimp only [w₁₂, w₂₂]
    rw [map_add (beamBendingMoment _ _), map_smul (beamBendingMoment _ _),
      map_smul (beamBendingMoment _ _), map_add (beamRightDerivL zero_lt_one),
      map_smul (beamRightDerivL zero_lt_one), map_smul (beamRightDerivL zero_lt_one),
      beamRightDerivL_beamBendingMoment_const, beamRightDerivL_beamBendingMoment_const,
      hd₁_rd, hd₂_rd, map_add (beamRightValueL zero_lt_one),
      map_smul (beamRightValueL zero_lt_one), map_smul (beamRightValueL zero_lt_one),
      hw₁_rv, hw₂_rv, derivWithin_φ₁ hT ht_Icc, derivWithin_φ₂ hT ht_Icc]
    simp only [smul_eq_mul]
    have h_lhs : φ₁ t * (S * ((kv0 : ℂ) * (zC * W1C ka0)).re) +
        φ₂ t * (S * ((-Complex.I) * ((kv0 : ℂ) * (zC * W1C ka0))).re) =
        S * (Complex.exp (zC * t) * ((kv0 : ℂ) * (zC * W1C ka0))).re := by
      rw [re_complex_mul_decomp (Complex.exp (zC * t)) ((kv0 : ℂ) * (zC * W1C ka0))]
      dsimp [φ₁, φ₂]; ring
    have h_rhs : (zC * Complex.exp (zC * t)).re * (W1C ka0).re +
        (Complex.I * (zC * Complex.exp (zC * t))).re * ((-Complex.I) * W1C ka0).re =
        (zC * Complex.exp (zC * t) * W1C ka0).re :=
      (re_complex_mul_decomp (zC * Complex.exp (zC * t)) (W1C ka0)).symm
    rw [h_lhs, h_rhs]
    have hid : Complex.exp (zC * t) * ((kv0 : ℂ) * (zC * W1C ka0)) =
        (kv0 : ℂ) * (zC * Complex.exp (zC * t) * W1C ka0) := by ring
    rw [hid, Complex.re_ofReal_mul]; ring

private lemma re_exp_mul_complex (z w : ℂ) (t : ℝ) :
    (Complex.exp (z * t) * w).re =
      Real.exp (z.re * t) * (w.re * Real.cos (z.im * t) - w.im * Real.sin (z.im * t)) := by
  have hz : z * (t : ℂ) = ((z.re * t : ℝ) : ℂ) + ((z.im * t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hz, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero]
  ring

private lemma exp_two_zC_re_lb (s : Icc 0 mastT) :
    (1 / 243 : ℝ) ≤ Real.exp (2 * zC.re * s.1) := by
  have hpow : 2 * (-zC.re) * s.1 ≤ 5 := by
    rw [zC_re_eq]; nlinarith [s.2.1, s.2.2, mastT_lt]
  have hexp5 : Real.exp 5 < 243 := by
    have h1 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h3 : (Real.exp 1) ^ 5 < (3 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 5 = 243 by norm_num]
  have hle : Real.exp (-(2 * zC.re * s.1)) ≤ 243 :=
    (Real.exp_le_exp.2 (by linarith)).trans hexp5.le
  have hinv := inv_anti₀ (Real.exp_pos (-(2 * zC.re * s.1))) hle
  rwa [Real.exp_neg, inv_inv, ← one_div] at hinv

private lemma two_mode_quadratic_lower_bound (a0 b0 a1 b1 c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (htr_pos : 0 < a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + b1 ^ 2)) :
    (a1 * b0 - b1 * a0) ^ 2 / (a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + b1 ^ 2)) ≤
      (a1 * c - b1 * s) ^ 2 + (a0 * c - b0 * s) ^ 2 := by
  let X : ℝ := (a1 * c - b1 * s) ^ 2 + (a0 * c - b0 * s) ^ 2
  let Y : ℝ := (-a1 * s - b1 * c) ^ 2 + (-a0 * s - b0 * c) ^ 2
  have hsum : X + Y = a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + b1 ^ 2) := by
    dsimp [X, Y]
    calc
      (a1 * c - b1 * s) ^ 2 + (a0 * c - b0 * s) ^ 2 +
          ((-a1 * s - b1 * c) ^ 2 + (-a0 * s - b0 * c) ^ 2)
          = (a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + b1 ^ 2)) * (c ^ 2 + s ^ 2) := by ring
      _ = a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + b1 ^ 2) := by rw [hcs, mul_one]
  have hprod : (a1 * b0 - b1 * a0) ^ 2 ≤ X * Y := by
    have hid : X * Y - (a1 * b0 - b1 * a0) ^ 2 * (c ^ 2 + s ^ 2) ^ 2 =
        ((a1 * c - b1 * s) * (-a1 * s - b1 * c) +
          (a0 * c - b0 * s) * (-a0 * s - b0 * c)) ^ 2 := by
      dsimp [X, Y]; ring
    rw [hcs, one_pow, mul_one] at hid
    linarith [sq_nonneg ((a1 * c - b1 * s) * (-a1 * s - b1 * c) +
      (a0 * c - b0 * s) * (-a0 * s - b0 * c))]
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  have hX_prod : (a1 * b0 - b1 * a0) ^ 2 ≤ X * (X + Y) := by
    nlinarith [sq_nonneg X]
  rw [hsum] at hX_prod
  exact (div_le_iff₀ htr_pos).2 hX_prod

private lemma boundary_quadratic_lb {ka0 : ℝ} (hka0 : InBox ka0 (1 / 20) (17 / 200))
    {w₁₂ w₂₂ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2}
    (hw₁_rv : beamRightValueL zero_lt_one w₁₂ = (W1C ka0).re)
    (hw₂_rv : beamRightValueL zero_lt_one w₂₂ = ((-Complex.I) * W1C ka0).re)
    (hw₁_rd : beamRightDerivL zero_lt_one w₁₂ = Q0C.re)
    (hw₂_rd : beamRightDerivL zero_lt_one w₂₂ = ((-Complex.I) * Q0C).re)
    (s : Icc 0 mastT) :
    let v := (zC * Complex.exp (zC * s.1)).re • w₁₂ +
      (Complex.I * (zC * Complex.exp (zC * s.1))).re • w₂₂
    Real.exp (2 * zC.re * s.1) * ((474623 / 500 : ℝ) ^ 2 / 32386) ≤
      (beamRightDerivL zero_lt_one v) ^ 2 + (beamRightValueL zero_lt_one v) ^ 2 := by
  intro v
  have hv_d : beamRightDerivL zero_lt_one v = (Complex.exp (zC * s.1) * (zC * Q0C)).re := by
    dsimp [v]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hw₁_rd, hw₂_rd,
      show Complex.exp (zC * s.1) * (zC * Q0C) = zC * Complex.exp (zC * s.1) * Q0C by ring]
    exact (re_complex_mul_decomp (zC * Complex.exp (zC * s.1)) Q0C).symm
  have hv_v : beamRightValueL zero_lt_one v =
      (Complex.exp (zC * s.1) * (zC * W1C ka0)).re := by
    dsimp [v]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hw₁_rv, hw₂_rv,
      show Complex.exp (zC * s.1) * (zC * W1C ka0) =
        zC * Complex.exp (zC * s.1) * W1C ka0 by ring]
    exact (re_complex_mul_decomp (zC * Complex.exp (zC * s.1)) (W1C ka0)).symm
  rw [hv_d, hv_v, re_exp_mul_complex zC (zC * Q0C) s.1,
    re_exp_mul_complex zC (zC * W1C ka0) s.1, mul_pow, mul_pow, ← mul_add, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (zC.re * s.1) = 2 * zC.re * s.1 by push_cast; ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have htr := (inBox_def _ _ _).1 (bnd_trC hka0)
  have hcr := (inBox_def _ _ _).1 (bnd_crossC hka0)
  have htr_pos : 0 < (zC * W1C ka0).re ^ 2 + (zC * W1C ka0).im ^ 2 +
      ((zC * Q0C).re ^ 2 + (zC * Q0C).im ^ 2) := by
    linarith [htr.1]
  have hq_lb := two_mode_quadratic_lower_bound (zC * W1C ka0).re (zC * W1C ka0).im
    (zC * Q0C).re (zC * Q0C).im (Real.cos (zC.im * s.1)) (Real.sin (zC.im * s.1))
    (Real.cos_sq_add_sin_sq _) htr_pos
  have hnum_le : (474623 / 500 : ℝ) ^ 2 ≤
      ((zC * Q0C).re * (zC * W1C ka0).im - (zC * Q0C).im * (zC * W1C ka0).re) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hcr.1 2
  have hden_le : (zC * W1C ka0).re ^ 2 + (zC * W1C ka0).im ^ 2 +
      ((zC * Q0C).re ^ 2 + (zC * Q0C).im ^ 2) ≤ 32386 := by
    linarith [htr.2]
  have hfrac : (474623 / 500 : ℝ) ^ 2 / 32386 ≤
      ((zC * Q0C).re * (zC * W1C ka0).im - (zC * Q0C).im * (zC * W1C ka0).re) ^ 2 /
        ((zC * W1C ka0).re ^ 2 + (zC * W1C ka0).im ^ 2 +
          ((zC * Q0C).re ^ 2 + (zC * Q0C).im ^ 2)) :=
    div_le_div₀ (by positivity) hnum_le htr_pos hden_le
  linarith

private lemma mast_energy_zero_pos {T ka0 S : ℝ} (hT : 0 < T) (hS_pos : 0 < S)
    (hka0 : InBox ka0 (1 / 20) (17 / 200))
    (w₁₄ w₂₄ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4)
    (hw₁_clamp : Wkp.toW2pL 0 1 2 w₁₄ ∈ Wkp.clampedSubmodule zero_lt_one 2)
    (hw₁_rv : beamRightValueL zero_lt_one (Wkp.toW2pL 0 1 2 w₁₄) = (W1C ka0).re) :
    let hφ₁_cd : ContDiffOn ℝ 2 φ₁ (Icc 0 T) := contDiff_φ₁.contDiffOn
    let hφ₂_cd : ContDiffOn ℝ 2 φ₂ (Icc 0 T) := contDiff_φ₂.contDiffOn
    let u := separableBeamU w₁₄ φ₁ hφ₁_cd + separableBeamU w₂₄ φ₂ hφ₂_cd
    let u_t := separableBeamUt hT w₁₄ φ₁ hφ₁_cd + separableBeamUt hT w₂₄ φ₂ hφ₂_cd
    let u_tt := separableBeamUtt hT w₁₄ φ₁ hφ₁_cd + separableBeamUtt hT w₂₄ φ₂ hφ₂_cd
    0 < beamTotalEnergy zero_lt_one hT (constLpTop 1 S) (constWkpTwo zero_lt_one S)
      0 0 u u_t u_tt 0 := by
  intro hφ₁_cd hφ₂_cd u u_t u_tt
  let w₁₂ := Wkp.toW2pL 0 1 2 w₁₄
  have hcomp : ((Wkp.toW2pL 0 1 2).compLp u) =
      (Wkp.toW2pL 0 1 2).compLp (separableBeamU w₁₄ φ₁ hφ₁_cd) +
        (Wkp.toW2pL 0 1 2).compLp (separableBeamU w₂₄ φ₂ hφ₂_cd) :=
    map_add ((Wkp.toW2pL 0 1 2).compLpL 2 (volume.restrict (Ioo 0 T))) _ _
  have hdisp0 : beamDispTrace hT u u_t ⟨0, left_mem_Icc.2 hT.le⟩ = w₁₂ := by
    rw [beamDispTrace_def, hcomp, bochnerIntervalTrace_add hT
      (hasWeakLineDerivOn_separableBeamU hT w₁₄ φ₁ hφ₁_cd)
      (hasWeakLineDerivOn_separableBeamU hT w₂₄ φ₂ hφ₂_cd),
      ContinuousMap.add_apply, ← beamDispTrace_def, ← beamDispTrace_def,
      beamDispTrace_separableBeamU, beamDispTrace_separableBeamU, φ₁_zero, φ₂_zero,
      one_smul, zero_smul, add_zero]
  rw [beamTotalEnergy_zero, hdisp0, beamStateEnergy_def]
  simp only [mul_zero, zero_mul, add_zero]
  have hw_clamp_ineq : (beamRightValueL zero_lt_one w₁₂) ^ 2 ≤
      (1 - 0) ^ 3 / 3 * ∫ s in (0 : ℝ)..1, (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂) s) ^ 2 := by
    rw [beamRightValueL_apply]
    exact Wkp.sq_intervalRepresentativeL_right_le_of_mem_clampedSubmodule zero_lt_one hw₁_clamp
  have hrv_pos : 0 < (beamRightValueL zero_lt_one w₁₂) ^ 2 := by
    have hw1_re := (inBox_def _ _ _).1 ((inCBox_def _ _ _ _ _).1 (bnd_W1C hka0)).1
    rw [hw₁_rv]; exact sq_pos_of_ne_zero (by linarith [hw1_re.1])
  have hsec_pos : 0 < ∫ s in (0 : ℝ)..1, (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂) s) ^ 2 := by
    linarith
  have hkin_nn : 0 ≤ ∫ x in (0 : ℝ)..1, constLpTop 1 S x *
      (beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩ x) ^ 2 := by
    rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [coeFn_constLpTop 1 S] with x hx
    rw [hx]; exact mul_nonneg hS_pos.le (sq_nonneg _)
  have hpot_pos : 0 < ∫ x in (0 : ℝ)..1, Wkp.value 2 (constWkpTwo zero_lt_one S) x *
      (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂) x) ^ 2 := by
    have hae : (fun x ↦ Wkp.value 2 (constWkpTwo zero_lt_one S) x *
        (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂) x) ^ 2) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ S * (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂) x) ^ 2 := by
      filter_upwards [value_constWkpTwo_ae zero_lt_one S] with x hx; rw [hx]
    rw [intervalIntegral_congr_ae_Ioo' zero_le_one hae, intervalIntegral.integral_const_mul]
    exact mul_pos hS_pos hsec_pos
  have hsum_int :
      ∫ x in (0 : ℝ)..1, (constLpTop 1 S x *
        (beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩ x) ^ 2 +
        Wkp.value 2 (constWkpTwo zero_lt_one S) x *
          (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂) x) ^ 2) =
      (∫ x in (0 : ℝ)..1, constLpTop 1 S x *
        (beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩ x) ^ 2) +
      ∫ x in (0 : ℝ)..1, Wkp.value 2 (constWkpTwo zero_lt_one S) x *
        (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂) x) ^ 2 := by
    refine intervalIntegral.integral_add ?_ ?_
    · refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ?_
      have hk : Integrable (fun x ↦ S *
          (beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩ x) ^ 2)
          (volume.restrict (Ioo 0 1)) :=
        (Lp.memLp (beamVelTrace hT u_t u_tt ⟨0, left_mem_Icc.2 hT.le⟩)).integrable_sq.const_mul S
      refine hk.congr ?_
      filter_upwards [coeFn_constLpTop 1 S] with x hx; rw [hx]
    · refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ?_
      have hp : Integrable (fun x ↦ S * (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂) x) ^ 2)
          (volume.restrict (Ioo 0 1)) :=
        (Lp.memLp (W1p.gradient (Wkp.derivW1pL 0 1 2 w₁₂))).integrable_sq.const_mul S
      refine hp.congr ?_
      filter_upwards [value_constWkpTwo_ae zero_lt_one S] with x hx; rw [hx]
  rw [hsum_int]; positivity

private lemma mast_velLinfNorm_le {T ka0 : ℝ} (hT : 0 < T)
    (hka0 : InBox ka0 (1 / 20) (17 / 200))
    {w₁₂ w₂₂ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2}
    (hw₁_val : (Wkp.value 2 w₁₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (Wmode0 (DC ka0) (NC ka0) x).re)
    (hw₂_val : (Wkp.value 2 w₂₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ((-Complex.I) * Wmode0 (DC ka0) (NC ka0) x).re)
    {u_t : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) 2 (volume.restrict (Ioo 0 T))}
    (h_utt_weak :
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1)
    {v₂ : C(Icc 0 T, Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)}
    (hv₂_eq : ∀ s : Icc 0 T, v₂ s =
      (zC * Complex.exp (zC * s.1)).re • w₁₂ +
        (Complex.I * (zC * Complex.exp (zC * s.1))).re • w₂₂)
    (hv₂ : (u_t : ℝ → Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun s ↦ v₂ (projIcc 0 T hT.le s)) :
    beamVelLinfNorm hT h_utt_weak ≤ 2200 := by
  rw [beamVelLinfNorm_def, norm_toLp_memLp_top_of_hasWeakLineDerivOn hT h_utt_weak]
  let vL2 : C(Icc 0 T, Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
    ⟨fun s ↦ Wkp.valueL 2 (v₂ s), (Wkp.valueL 2).continuous.comp v₂.continuous⟩
  have htr_eq : bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt = vL2 := by
    refine (bochnerIntervalTrace_eq_iff hT h_utt_weak vL2).2 ?_
    filter_upwards [(Wkp.valueL 2).coeFn_compLp' u_t, hv₂,
      ae_restrict_mem measurableSet_Ioo] with s hcomp hv2s hsI
    rw [hcomp, hv2s, projIcc_of_mem hT.le (Ioo_subset_Icc_self hsI)]; rfl
  rw [htr_eq]
  refine (ContinuousMap.norm_le _ (by norm_num)).2 fun s ↦ ?_
  dsimp only [vL2, ContinuousMap.coe_mk]
  rw [Wkp.valueL_apply]
  have hnorm := Lp.norm_le_of_ae_bound (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := Wkp.value 2 (v₂ s)) (by norm_num : (0 : ℝ) ≤ 2200) ?_
  · have hmu : measureUnivNNReal (volume.restrict (Ioo (0 : ℝ) 1)) = 1 := by
      rw [← ENNReal.coe_inj, coe_measureUnivNNReal]; simp
    rw [hmu, NNReal.coe_one, Real.one_rpow, one_mul] at hnorm
    exact hnorm
  · rw [hv₂_eq s, Wkp.value_add, Wkp.value_smul, Wkp.value_smul]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_add ((zC * Complex.exp (zC * s.1)).re • Wkp.value 2 w₁₂)
        ((Complex.I * (zC * Complex.exp (zC * s.1))).re • Wkp.value 2 w₂₂),
      Lp.coeFn_smul (zC * Complex.exp (zC * s.1)).re (Wkp.value 2 w₁₂),
      Lp.coeFn_smul (Complex.I * (zC * Complex.exp (zC * s.1))).re (Wkp.value 2 w₂₂),
      hw₁_val, hw₂_val] with x hxI hadd hsm₁ hsm₂ hx₁ hx₂
    have hx_Icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxI
    rw [hadd, Pi.add_apply, hsm₁, hsm₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hx₁, hx₂,
      ← re_complex_mul_decomp (zC * Complex.exp (zC * s.1)) (Wmode0 (DC ka0) (NC ka0) x),
      Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul]
    have hz_norm : ‖zC‖ ≤ 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im zC).trans ?_
      have hzb := (inCBox_def _ _ _ _ _).1 bnd_zC
      have hz_re := (inBox_def _ _ _).1 hzb.1
      have hz_im := (inBox_def _ _ _).1 hzb.2
      rw [abs_of_nonpos (by linarith [hz_re.2]), abs_of_nonneg (by linarith [hz_im.1])]
      linarith [hz_re.1, hz_im.2]
    have he_norm : ‖Complex.exp (zC * s.1)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre_mul : (zC * (s.1 : ℂ)).re = zC.re * s.1 := by simp [Complex.mul_re]
      rw [hre_mul, zC_re_eq]
      exact Real.exp_le_one_iff.2 (by nlinarith [s.2.1])
    have hW_norm : ‖Wmode0 (DC ka0) (NC ka0) x‖ ≤ 216 := norm_Wmode0_le_216 hka0 hx_Icc
    have hprod1 : ‖zC‖ * ‖Complex.exp (zC * s.1)‖ ≤ 4 :=
      (mul_le_mul hz_norm he_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
    exact (mul_le_mul hprod1 hW_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)

private lemma mast_energy_T_eq {S : ℝ}
    (w₁₄ w₂₄ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4) :
    let hφ₁_cd : ContDiffOn ℝ 2 φ₁ (Icc 0 mastT) := contDiff_φ₁.contDiffOn
    let hφ₂_cd : ContDiffOn ℝ 2 φ₂ (Icc 0 mastT) := contDiff_φ₂.contDiffOn
    let u := separableBeamU w₁₄ φ₁ hφ₁_cd + separableBeamU w₂₄ φ₂ hφ₂_cd
    let u_t := separableBeamUt mastT_pos w₁₄ φ₁ hφ₁_cd +
      separableBeamUt mastT_pos w₂₄ φ₂ hφ₂_cd
    let u_tt := separableBeamUtt mastT_pos w₁₄ φ₁ hφ₁_cd +
      separableBeamUtt mastT_pos w₂₄ φ₂ hφ₂_cd
    beamTotalEnergy zero_lt_one mastT_pos (constLpTop 1 S) (constWkpTwo zero_lt_one S)
      0 0 u u_t u_tt mastT =
    Real.exp (2 * zC.re * mastT) *
      beamTotalEnergy zero_lt_one mastT_pos (constLpTop 1 S) (constWkpTwo zero_lt_one S)
        0 0 u u_t u_tt 0 := by
  intro hφ₁_cd hφ₂_cd u u_t u_tt
  let w₁₂ := Wkp.toW2pL 0 1 2 w₁₄
  let w₂₂ := Wkp.toW2pL 0 1 2 w₂₄
  have hdisp : ∀ s : Icc 0 mastT,
      beamDispTrace mastT_pos u u_t s = φ₁ s.1 • w₁₂ + φ₂ s.1 • w₂₂ := fun s ↦ by
    have hcomp : ((Wkp.toW2pL 0 1 2).compLp u) =
        (Wkp.toW2pL 0 1 2).compLp (separableBeamU w₁₄ φ₁ hφ₁_cd) +
          (Wkp.toW2pL 0 1 2).compLp (separableBeamU w₂₄ φ₂ hφ₂_cd) :=
      map_add ((Wkp.toW2pL 0 1 2).compLpL 2 (volume.restrict (Ioo 0 mastT))) _ _
    rw [beamDispTrace_def, hcomp, bochnerIntervalTrace_add mastT_pos
      (hasWeakLineDerivOn_separableBeamU mastT_pos w₁₄ φ₁ hφ₁_cd)
      (hasWeakLineDerivOn_separableBeamU mastT_pos w₂₄ φ₂ hφ₂_cd),
      ContinuousMap.add_apply, ← beamDispTrace_def, ← beamDispTrace_def,
      beamDispTrace_separableBeamU, beamDispTrace_separableBeamU]
  have hvel : ∀ s : Icc 0 mastT,
      beamVelTrace mastT_pos u_t u_tt s =
        derivWithin φ₁ (Icc 0 mastT) s.1 • Wkp.value 2 w₁₂ +
          derivWithin φ₂ (Icc 0 mastT) s.1 • Wkp.value 2 w₂₂ := fun s ↦ by
    have hcomp : ((Wkp.valueL 2).compLp u_t) =
        (Wkp.valueL 2).compLp (separableBeamUt mastT_pos w₁₄ φ₁ hφ₁_cd) +
          (Wkp.valueL 2).compLp (separableBeamUt mastT_pos w₂₄ φ₂ hφ₂_cd) :=
      map_add ((Wkp.valueL 2).compLpL 2 (volume.restrict (Ioo 0 mastT))) _ _
    rw [beamVelTrace_def, hcomp, bochnerIntervalTrace_add mastT_pos
      (hasWeakLineDerivOn_separableBeamUt mastT_pos w₁₄ φ₁ hφ₁_cd)
      (hasWeakLineDerivOn_separableBeamUt mastT_pos w₂₄ φ₂ hφ₂_cd),
      ContinuousMap.add_apply, ← beamVelTrace_def, ← beamVelTrace_def,
      beamVelTrace_separableBeamUt, beamVelTrace_separableBeamUt]
  have hexpT : Complex.exp (zC * mastT) = ((Real.exp (zC.re * mastT) : ℝ) : ℂ) := by
    have hzT : zC * (mastT : ℂ) =
        ((zC.re * mastT : ℝ) : ℂ) + (((6 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
          Complex.add_im, Complex.I_re, Complex.I_im, mul_one, zero_add]
        rw [zC_im_eq]; dsimp [mastT]; field_simp [ω0_pos.ne']
    rw [hzT, Complex.exp_add,
      show (((6 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = (3 : ℕ) * (2 * Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_exp]
  have hdispT : beamDispTrace mastT_pos u u_t ⟨mastT, right_mem_Icc.2 mastT_pos.le⟩ =
      Real.exp (zC.re * mastT) •
        beamDispTrace mastT_pos u u_t ⟨0, left_mem_Icc.2 mastT_pos.le⟩ := by
    rw [hdisp ⟨mastT, right_mem_Icc.2 mastT_pos.le⟩,
      hdisp ⟨0, left_mem_Icc.2 mastT_pos.le⟩, φ₁_zero, φ₂_zero]
    have h1T : φ₁ mastT = Real.exp (zC.re * mastT) := by
      dsimp [φ₁]; rw [hexpT, Complex.ofReal_re]
    have h2T : φ₂ mastT = 0 := by
      dsimp [φ₂]; rw [hexpT, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    simp only [h1T, h2T, one_smul, zero_smul, add_zero]
  have hvelT : beamVelTrace mastT_pos u_t u_tt ⟨mastT, right_mem_Icc.2 mastT_pos.le⟩ =
      Real.exp (zC.re * mastT) •
        beamVelTrace mastT_pos u_t u_tt ⟨0, left_mem_Icc.2 mastT_pos.le⟩ := by
    rw [hvel ⟨mastT, right_mem_Icc.2 mastT_pos.le⟩,
      hvel ⟨0, left_mem_Icc.2 mastT_pos.le⟩,
      derivWithin_φ₁ mastT_pos (right_mem_Icc.2 mastT_pos.le),
      derivWithin_φ₂ mastT_pos (right_mem_Icc.2 mastT_pos.le),
      derivWithin_φ₁ mastT_pos (left_mem_Icc.2 mastT_pos.le),
      derivWithin_φ₂ mastT_pos (left_mem_Icc.2 mastT_pos.le),
      hexpT]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hc1 : (zC * (Real.exp (zC.re * mastT) : ℂ)).re =
        Real.exp (zC.re * mastT) * zC.re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hc2 : (Complex.I * (zC * (Real.exp (zC.re * mastT) : ℂ))).re =
        Real.exp (zC.re * mastT) * (Complex.I * zC).re := by
      rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hc1, hc2, smul_add, smul_smul, smul_smul]
  rw [beamTotalEnergy_def, beamTotalEnergy_zero,
    projIcc_of_mem mastT_pos.le (right_mem_Icc.2 mastT_pos.le),
    hdispT, hvelT, beamStateEnergy_smul_scale, ← Real.exp_nat_mul]
  congr 2; ring_nf

private lemma mast_decay_factor_violation {ka0 kv0 S : ℝ} (hS_pos : 0 < S)
    (hka0 : InBox ka0 (1 / 20) (17 / 200)) (hkv0 : InBox kv0 (1 / 50) (1 / 10)) :
    beamDecayFactor (beamBetaZero 1 S S) (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 *
      Real.exp (-beamDecayRate (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 * mastT) <
      Real.exp (2 * zC.re * mastT) := by
  have hka0' := (inBox_def _ _ _).1 hka0
  have hkv0' := (inBox_def _ _ _).1 hkv0
  have hb0 : beamBetaZero 1 S S = 1 / 2 := by
    rw [beamBetaZero_def, div_self hS_pos.ne', Real.sqrt_one]; norm_num
  have hb1_bds : 0 ≤ beamBetaOne 1 S S 0 (S * ka0) (S * kv0) ∧
      beamBetaOne 1 S S 0 (S * ka0) (S * kv0) ≤ 16 / 25 := by
    rw [beamBetaOne_def, hb0]
    have hmul : Real.sqrt (S * S) = S := by rw [← sq, Real.sqrt_sq hS_pos.le]
    rw [hmul]
    have hcomb : 1 / S * (1 ^ 2 / 2 * 0 + 2 / 1 * (S * ka0) + 1 * (S * kv0)) =
        2 * ka0 + kv0 := by
      field_simp [hS_pos.ne']; ring
    rw [hcomb]
    exact ⟨by nlinarith [hka0'.1, hkv0'.1], by nlinarith [hka0'.2, hkv0'.2]⟩
  have hMd_le :
      beamDecayFactor (beamBetaZero 1 S S) (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 ≤
        82 / 25 := by
    rw [beamDecayFactor_def, hb0]
    norm_num; linarith [hb1_bds.2]
  have hsig_ge : 50 / 41 ≤ beamDecayRate (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 := by
    rw [beamDecayRate_def, le_div_iff₀ (by linarith [hb1_bds.1])]
    nlinarith [hb1_bds.2]
  have hsigT : 6 ≤ beamDecayRate (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 * mastT := by
    nlinarith [mastT_gt]
  have hexp_sig :
      Real.exp (-beamDecayRate (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 * mastT) <
        1 / 387 := by
    have h1 : Real.exp (-beamDecayRate (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 * mastT) ≤
        Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (387 : ℝ) < (Real.exp 1) ^ 6 := by
      have hgt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h6' : (27 / 10 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith [show (387 : ℝ) < (27 / 10 : ℝ) ^ 6 by norm_num]
    rw [Real.exp_neg, h6] at h1
    have hinv : ((Real.exp 1) ^ 6)⁻¹ < (387 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hpow
    linarith
  have hexp_T : (1 / 57 : ℝ) < Real.exp (2 * zC.re * mastT) := by
    have hub : 2 * (-zC.re) * mastT ≤ 4 + 3 / 125 := by
      rw [zC_re_eq]; nlinarith [mastT_lt]
    have hexp4 : (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num))
        (Real.exp_pos 1).le (by norm_num)
    have hexp_small : Real.exp (3 / 125) ≤ 125 / 122 := by
      refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq ?_
      norm_num
    have hcomb : Real.exp (4 + 3 / 125) = (Real.exp 1) ^ 4 * Real.exp (3 / 125) := by
      rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
    have hupper : Real.exp (-(2 * zC.re * mastT)) < 57 := by
      calc Real.exp (-(2 * zC.re * mastT)) ≤ Real.exp (4 + 3 / 125) :=
            Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp 1) ^ 4 * Real.exp (3 / 125) := hcomb
        _ ≤ (Real.exp 1) ^ 4 * (125 / 122) :=
            mul_le_mul_of_nonneg_left hexp_small (pow_nonneg (Real.exp_pos 1).le 4)
        _ < (272 / 100 : ℝ) ^ 4 * (125 / 122) :=
            mul_lt_mul_of_pos_right hexp4 (by norm_num)
        _ < 57 := by norm_num
    have hinv := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 57) (Real.exp_pos _)).2 hupper
    rwa [Real.exp_neg, inv_inv, ← one_div] at hinv
  have hprod_lt :
      beamDecayFactor (beamBetaZero 1 S S) (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 *
        Real.exp (-beamDecayRate (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 * mastT) <
        (82 / 25) * (1 / 387) :=
    mul_lt_mul' hMd_le hexp_sig (Real.exp_pos _).le (by norm_num)
  linarith [show (82 / 25 : ℝ) * (1 / 387) < 1 / 57 by norm_num]

end EigenmodeConstruction

/-! ### Section 3: Counterexample to Theorem 2 under printed squared damper weights -/

section CounterexampleTheorem

private lemma mast_velLinfNorm_pos {T : ℝ} (hT : 0 < T)
    {u_t : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) 2 (volume.restrict (Ioo 0 T))}
    (hut : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1)
    {v₂ : C(Icc 0 T, Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)}
    (hv₂ : (u_t : ℝ → Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun s ↦ v₂ (projIcc 0 T hT.le s))
    (had : ∀ s : Icc 0 T,
      0 < (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 + (beamRightValueL zero_lt_one (v₂ s)) ^ 2) :
    0 < beamVelLinfNorm hT hut := by
  by_contra hle
  have h0 : 0 ≤ beamVelLinfNorm hT hut := by rw [beamVelLinfNorm_def]; exact norm_nonneg _
  have hz : beamVelLinfNorm hT hut = 0 := le_antisymm (not_lt.1 hle) h0
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ∫ x in (0 : ℝ)..1, (Wkp.value 2 (u_t s) x) ^ 2 ≤ 0 := by
    rw [beamVelLinfNorm_def, norm_toLp_memLp_top_of_hasWeakLineDerivOn hT hut] at hz
    filter_upwards [bochnerIntervalTrace_ae_eq hT hut, (Wkp.valueL 2).coeFn_compLp' u_t,
      ae_restrict_mem measurableSet_Ioo] with s htr hval _
    have hL2 : Wkp.value 2 (u_t s) =
        bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt (projIcc 0 T hT.le s) := by
      rw [← htr, hval, Wkp.valueL_apply]
    have hint : ∫ x in (0 : ℝ)..1, (Wkp.value 2 (u_t s) x) ^ 2 = ‖Wkp.value 2 (u_t s)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.value 2 (u_t s)), integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      congr 1; ext x; rw [Real.norm_eq_abs, sq_abs]
    rw [hint, hL2]
    have hnb := (bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt).norm_coe_le_norm
      (projIcc 0 T hT.le s)
    rw [hz] at hnb
    have h0' : ‖bochnerIntervalTrace hT ((Wkp.valueL 2).compLp u_t) u_tt
        (projIcc 0 T hT.le s)‖ = 0 := le_antisymm hnb (norm_nonneg _)
    rw [h0', zero_pow two_ne_zero]
  have hne : (ae (volume.restrict (Ioo 0 T))).NeBot :=
    ae_neBot.2 <| mt Measure.restrict_eq_zero.mp <|
      isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.2 hT)
  obtain ⟨s, -, hs_eq, hs_le⟩ := hne.nonempty_of_mem
    ((ae_restrict_mem measurableSet_Ioo).and (hv₂.and hae))
  set w := v₂ (projIcc 0 T hT.le s)
  have hs_le' : ∫ x in (0 : ℝ)..1, (Wkp.value 2 w x) ^ 2 ≤ 0 := by
    have hs_eq' : u_t s = w := hs_eq
    simpa only [hs_eq'] using hs_le
  have hw_int : ∫ x in (0 : ℝ)..1, (Wkp.value 2 w x) ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (Wkp.value 2 w x) ^ 2 := by
      rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact le_antisymm hs_le' hnonneg
  have hval_zero : (Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
    rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hw_int
    have hint : Integrable (fun x ↦ (Wkp.value 2 w x) ^ 2) (volume.restrict (Ioo 0 1)) :=
      (Lp.memLp (Wkp.value 2 w)).integrable_sq
    have hsq0 : (fun x ↦ (Wkp.value 2 w x) ^ 2) =ᵐ[volume.restrict (Ioo 0 1)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint).mp hw_int
    exact hsq0.mono fun _ hx ↦ sq_eq_zero_iff.mp hx
  have hrep_zero : W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 w) = 0 := by
    refine (W1p.intervalRepresentativeL_eq_iff zero_lt_one (Wkp.lowerOrder 1 w) 0).2 ?_
    rw [Wkp.value_lowerOrder_one]; exact hval_zero
  have hd_zero : Wkp.derivIntervalRepresentativeL zero_lt_one w = 0 := by
    have hcont : ContinuousOn
        (fun x ↦ Wkp.derivIntervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one x))
        (Icc 0 1) :=
      ((Wkp.derivIntervalRepresentativeL zero_lt_one w).continuous.comp
        continuous_projIcc).continuousOn
    have hzero_on : EqOn
        (fun x ↦ Wkp.derivIntervalRepresentativeL zero_lt_one w (projIcc 0 1 zero_le_one x)) 0
        (Ioo 0 1) := fun x hx ↦ by
      have hid := (Wkp.hasDerivAt_intervalRepresentativeL zero_lt_one w hx).deriv
      have h0' : deriv (fun y ↦ W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 w)
          (projIcc 0 1 zero_le_one y)) x = 0 := by
        have hconst : (fun y ↦ W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 w)
            (projIcc 0 1 zero_le_one y)) = fun _ ↦ (0 : ℝ) := by
          ext y; rw [hrep_zero, ContinuousMap.zero_apply]
        rw [hconst, deriv_const]
      rw [h0'] at hid
      simpa only [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx), Pi.zero_apply] using
        hid.symm
    have hcl := hzero_on.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo zero_lt_one.ne).ge
    ext x
    rw [ContinuousMap.zero_apply]
    simpa only [projIcc_of_mem zero_le_one x.2, Pi.zero_apply, Subtype.coe_eta] using hcl x.2
  have hrv : beamRightValueL zero_lt_one w = 0 := by rw [beamRightValueL_apply, hrep_zero]; rfl
  have hrd : beamRightDerivL zero_lt_one w = 0 := by rw [beamRightDerivL_apply, hd_zero]; rfl
  have hpos := had (projIcc 0 T hT.le s)
  rw [hrd, hrv] at hpos; linarith

/-- **Counterexample to the printed `k_a^2, k_v^2` numerator in Theorem 2 (`eq. 20bb`):**
on `(0, 1) × (0, T)` (`T = 6 π / (8811 / 2500)`), scaling an exact cantilever eigenmode at wave
number `q = 47 / 25 + (1 / 10) i` by `S = 10^12` yields `m = EI = 10^12 > 0`, `μ = 0`,
`k_r = k_d = 0`, positive boundary dampers `k_a, k_v > 0`, and a smooth regular weak solution
`(u, u_t, u_tt)` of `(1bb)` satisfying `(ad-1b)` along `v₂ ∈ C([0, T], W^{2,2}(0, 1))`, with
`0 < E(0)` and `lam = 1` strictly inside the printed `(20bb)` range (`beamMastTypoInfBound`), yet
strictly violating the claimed exponential energy decay `(22b)` at `t = T`:
`M_d * exp(-σ * T) * E(0) < E(T)`. -/
theorem exists_undampedMast_violating_squaredDamperBound :
    ∃ (T : ℝ) (hT : 0 < T) (m EI k_a k_v lam : ℝ)
      (u₀ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
      (u₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (u : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
      (u_t : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
      (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) 2 (volume.restrict (Ioo 0 T)))
      (v₂ : C(Icc 0 T, Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)),
      0 < m ∧ 0 < EI ∧ 0 < k_a ∧ 0 < k_v ∧ 0 < lam ∧
      ∃ (hsol : IsRegularWeakSolution zero_lt_one hT (constLpTop 1 m) (constLpTop 1 0)
        (constWkpTwo zero_lt_one EI) 0 0 k_a k_v u₀ u₁ u u_t u_tt),
        ((u_t : ℝ → Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 T)]
          fun s ↦ v₂ (projIcc 0 T hT.le s)) ∧
        (∀ s : Icc 0 T,
          0 < (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 +
            (beamRightValueL zero_lt_one (v₂ s)) ^ 2) ∧
        0 < beamTotalEnergy zero_lt_one hT (constLpTop 1 m) (constWkpTwo zero_lt_one EI)
          0 0 u u_t u_tt 0 ∧
        lam < min (1 / beamBetaZero 1 m EI)
          (beamMastTypoInfBound zero_lt_one v₂ k_a k_v /
            (2 * m * (beamVelLinfNorm hT ((isRegularWeakSolution_iff zero_lt_one hT
              (constLpTop 1 m) (constLpTop 1 0) (constWkpTwo zero_lt_one EI) 0 0 k_a k_v
              u₀ u₁ u u_t u_tt).mp hsol).2.1) ^ 2)) ∧
        beamDecayFactor (beamBetaZero 1 m EI) (beamBetaOne 1 m EI 0 k_a k_v) lam *
          Real.exp (-beamDecayRate (beamBetaOne 1 m EI 0 k_a k_v) lam * T) *
          beamTotalEnergy zero_lt_one hT (constLpTop 1 m) (constWkpTwo zero_lt_one EI)
            0 0 u u_t u_tt 0 <
          beamTotalEnergy zero_lt_one hT (constLpTop 1 m) (constWkpTwo zero_lt_one EI)
            0 0 u u_t u_tt T := by
  obtain ⟨ka0, kv0, hka0, hkv0, hbc_kv⟩ := exists_eigenmode_params
  have hka0' := (inBox_def _ _ _).1 hka0
  have hkv0' := (inBox_def _ _ _).1 hkv0
  let S : ℝ := 10 ^ 12
  have hS_pos : 0 < S := by norm_num [S]
  have hka_pos : 0 < S * ka0 := mul_pos hS_pos (by linarith [hka0'.1])
  have hkv_pos : 0 < S * kv0 := mul_pos hS_pos (by linarith [hkv0'.1])
  obtain ⟨w₁₄, w₂₄, hw₁_val, hw₂_val, hw₁_clamp, hw₂_clamp, hw₁_rv, hw₂_rv,
    hw₁_rd, hw₂_rd, hd₁_rv, hd₂_rv, hd₁_rd, hd₂_rd, hfourth₁, hfourth₂⟩ :=
    exists_spatial_modes ka0 kv0 hbc_kv
  let w₁₂ := Wkp.toW2pL 0 1 2 w₁₄
  let w₂₂ := Wkp.toW2pL 0 1 2 w₂₄
  let hφ₁_cd : ContDiffOn ℝ 2 φ₁ (Icc 0 mastT) := contDiff_φ₁.contDiffOn
  let hφ₂_cd : ContDiffOn ℝ 2 φ₂ (Icc 0 mastT) := contDiff_φ₂.contDiffOn
  let u := separableBeamU w₁₄ φ₁ hφ₁_cd + separableBeamU w₂₄ φ₂ hφ₂_cd
  let u_t := separableBeamUt mastT_pos w₁₄ φ₁ hφ₁_cd + separableBeamUt mastT_pos w₂₄ φ₂ hφ₂_cd
  let u_tt := separableBeamUtt mastT_pos w₁₄ φ₁ hφ₁_cd +
    separableBeamUtt mastT_pos w₂₄ φ₂ hφ₂_cd
  let u₀ := w₁₂
  let u₁ := (zC.re) • Wkp.value 2 w₁₂ + (Complex.I * zC).re • Wkp.value 2 w₂₂
  have hsol : IsRegularWeakSolution zero_lt_one mastT_pos (constLpTop 1 S) (constLpTop 1 0)
      (constWkpTwo zero_lt_one S) 0 0 (S * ka0) (S * kv0) u₀ u₁ u u_t u_tt :=
    two_mode_isRegularWeakSolution mastT_pos w₁₄ w₂₄ hw₁_val hw₂_val hw₁_clamp hw₂_clamp
      hw₁_rv hw₂_rv hw₁_rd hw₂_rd hd₁_rv hd₂_rv hd₁_rd hd₂_rd hfourth₁ hfourth₂
  have h_utt_weak := ((isRegularWeakSolution_iff zero_lt_one mastT_pos (constLpTop 1 S)
    (constLpTop 1 0) (constWkpTwo zero_lt_one S) 0 0 (S * ka0) (S * kv0)
    u₀ u₁ u u_t u_tt).mp hsol).2.1
  have hcont_c2 : Continuous (fun s : Icc 0 mastT ↦
      (Complex.I * (zC * Complex.exp (zC * s.1))).re) := by
    have heq : (fun s : Icc 0 mastT ↦ (Complex.I * (zC * Complex.exp (zC * s.1))).re) =
        (fun t : ℝ ↦ ((Complex.I * zC) * Complex.exp (zC * t)).re) ∘ Subtype.val := by
      ext s; simp [mul_assoc]
    rw [heq]
    exact (contDiff_re_mul_exp (Complex.I * zC)).continuous.comp continuous_subtype_val
  let v₂ : C(Icc 0 mastT, Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) :=
    ⟨fun s ↦ (zC * Complex.exp (zC * s.1)).re • w₁₂ +
        (Complex.I * (zC * Complex.exp (zC * s.1))).re • w₂₂,
      ((contDiff_re_mul_exp zC).continuous.comp continuous_subtype_val).smul continuous_const
        |>.add (hcont_c2.smul continuous_const)⟩
  have hv₂_eq : ∀ s : Icc 0 mastT, v₂ s =
      (zC * Complex.exp (zC * s.1)).re • w₁₂ +
        (Complex.I * (zC * Complex.exp (zC * s.1))).re • w₂₂ := fun _ ↦ rfl
  have hv₂ :
      (u_t : ℝ → Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) =ᵐ[volume.restrict (Ioo 0 mastT)]
        fun s ↦ v₂ (projIcc 0 mastT mastT_pos.le s) := by
    filter_upwards [Lp.coeFn_add (separableBeamUt mastT_pos w₁₄ φ₁ hφ₁_cd)
        (separableBeamUt mastT_pos w₂₄ φ₂ hφ₂_cd),
      coeFn_separableBeamUt mastT_pos w₁₄ φ₁ hφ₁_cd,
      coeFn_separableBeamUt mastT_pos w₂₄ φ₂ hφ₂_cd,
      ae_restrict_mem measurableSet_Ioo] with s hadd hs₁ hs₂ hsI
    have hs_Icc : s ∈ Icc 0 mastT := Ioo_subset_Icc_self hsI
    rw [hadd, Pi.add_apply, hs₁, hs₂, projIcc_of_mem mastT_pos.le hs_Icc, hv₂_eq,
      derivWithin_φ₁ mastT_pos hs_Icc, derivWithin_φ₂ mastT_pos hs_Icc]
  have hbd_lb : ∀ s : Icc 0 mastT,
      Real.exp (2 * zC.re * s.1) * ((474623 / 500 : ℝ) ^ 2 / 32386) ≤
        (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 +
          (beamRightValueL zero_lt_one (v₂ s)) ^ 2 := fun s ↦ by
    rw [hv₂_eq s]
    exact boundary_quadratic_lb hka0 hw₁_rv hw₂_rv hw₁_rd hw₂_rd s
  have had : ∀ s : Icc 0 mastT,
      0 < (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 + (beamRightValueL zero_lt_one (v₂ s)) ^ 2 :=
    fun s ↦ lt_of_lt_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right (exp_two_zC_re_lb s) (by positivity)).trans (hbd_lb s))
  have hE0_pos : 0 < beamTotalEnergy zero_lt_one mastT_pos (constLpTop 1 S)
      (constWkpTwo zero_lt_one S) 0 0 u u_t u_tt 0 :=
    mast_energy_zero_pos mastT_pos hS_pos hka0 w₁₄ w₂₄ hw₁_clamp hw₁_rv
  have hV_le : beamVelLinfNorm mastT_pos h_utt_weak ≤ 2200 :=
    mast_velLinfNorm_le mastT_pos hka0 hw₁_val hw₂_val h_utt_weak hv₂_eq hv₂
  have hinf_lb : S ^ 2 * (1 / 2500) * (1 / 243) * ((474623 / 500 : ℝ) ^ 2 / 32386) ≤
      beamMastTypoInfBound zero_lt_one v₂ (S * ka0) (S * kv0) := by
    rw [beamMastTypoInfBound_def]
    have hne : ((fun s : Icc 0 mastT ↦
        (S * ka0) ^ 2 * (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 +
          (S * kv0) ^ 2 * (beamRightValueL zero_lt_one (v₂ s)) ^ 2) '' univ).Nonempty :=
      ⟨_, mem_image_of_mem _ (mem_univ ⟨0, left_mem_Icc.2 mastT_pos.le⟩)⟩
    refine le_csInf hne ?_
    rintro _ ⟨s, -, rfl⟩
    have hka_sq : S ^ 2 * (1 / 2500 : ℝ) ≤ (S * ka0) ^ 2 := by
      have h1 : (1 / 2500 : ℝ) ≤ ka0 ^ 2 := by nlinarith [hka0'.1]
      nlinarith [sq_nonneg S]
    have hkv_sq : S ^ 2 * (1 / 2500 : ℝ) ≤ (S * kv0) ^ 2 := by
      have h1 : (1 / 2500 : ℝ) ≤ kv0 ^ 2 := by nlinarith [hkv0'.1]
      nlinarith [sq_nonneg S]
    have hmin : S ^ 2 * (1 / 2500 : ℝ) *
        ((beamRightDerivL zero_lt_one (v₂ s)) ^ 2 + (beamRightValueL zero_lt_one (v₂ s)) ^ 2) ≤
        (S * ka0) ^ 2 * (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 +
          (S * kv0) ^ 2 * (beamRightValueL zero_lt_one (v₂ s)) ^ 2 := by
      have hd := mul_le_mul_of_nonneg_right hka_sq
        (sq_nonneg (beamRightDerivL zero_lt_one (v₂ s)))
      have hv := mul_le_mul_of_nonneg_right hkv_sq
        (sq_nonneg (beamRightValueL zero_lt_one (v₂ s)))
      linarith
    have hlb : (1 / 243 : ℝ) * ((474623 / 500 : ℝ) ^ 2 / 32386) ≤
        (beamRightDerivL zero_lt_one (v₂ s)) ^ 2 + (beamRightValueL zero_lt_one (v₂ s)) ^ 2 :=
      (mul_le_mul_of_nonneg_right (exp_two_zC_re_lb s) (by positivity)).trans (hbd_lb s)
    nlinarith [mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ S ^ 2 * (1 / 2500 : ℝ))]
  have hV_pos : 0 < beamVelLinfNorm mastT_pos h_utt_weak :=
    mast_velLinfNorm_pos mastT_pos h_utt_weak hv₂ had
  have hlam_lt : (1 : ℝ) < min (1 / beamBetaZero 1 S S)
      (beamMastTypoInfBound zero_lt_one v₂ (S * ka0) (S * kv0) /
        (2 * S * (beamVelLinfNorm mastT_pos h_utt_weak) ^ 2)) := by
    refine lt_min ?_ ?_
    · have hb0 : beamBetaZero 1 S S = 1 / 2 := by
        rw [beamBetaZero_def, div_self hS_pos.ne', Real.sqrt_one]; norm_num
      rw [hb0]; norm_num
    · have hden_pos : 0 < 2 * S * (beamVelLinfNorm mastT_pos h_utt_weak) ^ 2 :=
        mul_pos (mul_pos zero_lt_two hS_pos) (sq_pos_of_pos hV_pos)
      rw [lt_div_iff₀ hden_pos, one_mul]
      have hden_le : 2 * S * (beamVelLinfNorm mastT_pos h_utt_weak) ^ 2 ≤ 2 * S * 2200 ^ 2 := by
        have hsq := pow_le_pow_left₀ hV_pos.le hV_le 2
        nlinarith
      have hnum_lt : 2 * S * (2200 : ℝ) ^ 2 <
          S ^ 2 * (1 / 2500 : ℝ) * (1 / 243) * ((474623 / 500 : ℝ) ^ 2 / 32386) := by
        dsimp [S]; norm_num
      exact hden_le.trans_lt (hnum_lt.trans_le hinf_lb)
  have hdecay_viol :
      beamDecayFactor (beamBetaZero 1 S S) (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 *
        Real.exp (-beamDecayRate (beamBetaOne 1 S S 0 (S * ka0) (S * kv0)) 1 * mastT) *
        beamTotalEnergy zero_lt_one mastT_pos (constLpTop 1 S) (constWkpTwo zero_lt_one S)
          0 0 u u_t u_tt 0 <
        beamTotalEnergy zero_lt_one mastT_pos (constLpTop 1 S) (constWkpTwo zero_lt_one S)
          0 0 u u_t u_tt mastT := by
    rw [mast_energy_T_eq w₁₄ w₂₄]
    exact mul_lt_mul_of_pos_right (mast_decay_factor_violation hS_pos hka0 hkv0) hE0_pos
  exact ⟨mastT, mastT_pos, S, S, S * ka0, S * kv0, 1, u₀, u₁, u, u_t, u_tt, v₂,
    hS_pos, hS_pos, hka_pos, hkv_pos, zero_lt_one, hsol, hv₂, had, hE0_pos, hlam_lt, hdecay_viol⟩

end CounterexampleTheorem

end Papers.arxiv_2307_06170
end
