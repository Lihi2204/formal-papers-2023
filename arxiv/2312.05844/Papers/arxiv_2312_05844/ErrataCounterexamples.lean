module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Subhash Kendre, Hemant Bhate,
   "Theta function identities and q series", arXiv:2312.05844, https://arxiv.org/abs/2312.05844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2312_05844.ThetaDefs

import Papers.arxiv_2312_05844.ClassicalLanden

/-!
# Source Statement Discrepancy Counterexamples

This module establishes explicit counterexamples on $\mathbb{C}$ and the upper half-plane
$\mathrm{Im}\,\tau > 0$ demonstrating the four source statement discrepancies in
`JRMS.tex`, with all standing and local hypotheses of the paper
satisfied.

## Main declarations

- `erratum_classical_fourth_order_two_counterexample`: counterexample at $x = 0$, $\tau = i$ to
  the unadjusted second fourth-order theta identity ending with $\theta_{0, 1/2}^2(0, \tau)$.
- `erratum_landen_classical_odd_counterexample`: counterexample at $x = 1/4$, $\tau = i$ (with
  nonzero denominator $\theta_{0, 1/2}(0, 2i) \ne 0$) to the unadjusted first classical Landen
  identity carrying $\theta_{1/2, 1/2}(0, \tau)$ in its numerator.
- `erratum_landen_even_remark_counterexample`: counterexample at $n = 6$, $x = 1/2$, $\tau = i$
  to the unadjusted even-$n$ Landen transformation remark carrying
  $\theta_{1/2, 0}(x, \tau)\theta_{1/2, 0}(0, \tau)$ on the right-hand side.
- `erratum_theta_neg_half_half_product_counterexample`: counterexample at $x = 1/2$, $\tau = i$
  (where $q = e^{-\pi} \in (0, 1)$) to the unadjusted product formula for
  $\theta_{-1/2, 1/2}(x, \tau)$ lacking the overall minus sign.

## Source correspondence

- `JRMS.tex`:
  - Section 4 (lines 296, 351, 365, 373): `erratum_classical_fourth_order_two_counterexample`.
  - Section 4 (line 383): `erratum_landen_classical_odd_counterexample`.
  - Section 4 (lines 458–464): `erratum_landen_even_remark_counterexample`.
  - Section 5 (line 482): `erratum_theta_neg_half_half_product_counterexample`.

All four results in this module are counterexamples proved under standard Lean axioms showing
that the literal formulas at the cited locations in `JRMS.tex` do not hold under the paper's
standing hypotheses ($\mathrm{Im}\,\tau > 0$, even $n \ge 6$, $\lVert q \rVert < 1$). The repaired
Section 4 identities are formalized in `ClassicalLanden.lean` (`classical_fourth_order_two`,
`landen_classical_odd`, and `landen_even`), while the Section 5 infinite-product expansion for
$\theta_{-1/2, 1/2}(x, \tau)$ requires an overall minus sign $-2 q^{1/4} \sin(\pi x) \cdots$ under
the paper's characteristic convention.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_05844

open Complex Filter

/-! ### Real Infinite q-Pochhammer Helpers -/

private lemma ofReal_qPochhammerInf {a q : ℝ} (hq : |q| < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hq_real : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hq_complex : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have h1 :
      Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
        (nhds ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq_real a)
  have h2 :
      Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
        (nhds (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) := by
    refine (TauCeti.tendsto_qPochhammer hq_complex (a : ℂ)).congr fun m ↦ ?_
    simpa [Complex.coe_algebraMap] using (TauCeti.map_qPochhammer (algebraMap ℝ ℂ) a q m).symm
  exact tendsto_nhds_unique h1 h2

private lemma qPochhammerInf_real_pos {a q : ℝ} (ha : |a| < 1) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq₀]
    exact hq₁
  have ha_norm : ‖a‖ < 1 := by simpa [Real.norm_eq_abs] using ha
  have ha_lt : a < 1 := (abs_lt.mp ha).2
  have hle : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq_norm a)
      (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha_lt hq₀ hq₁.le m).le)
  have hne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm ha_norm
  exact lt_of_le_of_ne hle hne.symm

/-! ### Section 4 Discrepancy Counterexamples -/

/-- Counterexample at `x = 0`, `τ = Complex.I` refuting the unadjusted second fourth-order theta
identity whose final factor is `thetaChar 0 (1/2) 0 τ ^ 2` rather than `theta 0 τ ^ 2`. -/
theorem erratum_classical_fourth_order_two_counterexample :
    0 < Complex.I.im ∧
      theta 0 Complex.I ^ 2 * thetaChar (1 / 2) 0 0 Complex.I ^ 2 ≠
        thetaChar (1 / 2) (1 / 2) 0 Complex.I ^ 2 * thetaChar 0 (1 / 2) 0 Complex.I ^ 2 +
          thetaChar (1 / 2) 0 0 Complex.I ^ 2 * thetaChar 0 (1 / 2) 0 Complex.I ^ 2 := by
  have hτ : 0 < Complex.I.im := by simp
  refine ⟨hτ, ?_⟩
  rw [thetaChar_half_half_zero, zero_pow two_ne_zero, zero_mul, zero_add]
  have hhalf : thetaChar (1 / 2) 0 0 Complex.I ^ 2 ≠ 0 :=
    pow_ne_zero 2 (thetaChar_half_zero_zero_ne_zero hτ)
  have hne : theta 0 Complex.I ^ 2 ≠ thetaChar 0 (1 / 2) 0 Complex.I ^ 2 := by
    simpa using theta_zero_sq_ne_thetaChar_zero_half_zero_sq one_pos
  intro heq
  exact hne (mul_right_cancel₀ hhalf (heq.trans (mul_comm _ _)))

/-- Counterexample at `x = 1/4`, `τ = Complex.I` (with nonzero denominator) refuting the
unadjusted first classical Landen identity carrying `thetaChar (1/2) (1/2) 0 τ` in the numerator
rather than `thetaChar (1/2) (1/2) x τ`. -/
theorem erratum_landen_classical_odd_counterexample :
    0 < Complex.I.im ∧
      thetaChar 0 (1 / 2) 0 (2 * Complex.I) ≠ 0 ∧
      thetaChar (1 / 2) (1 / 2) (2 * (1 / 4)) (2 * Complex.I) ≠
        thetaChar (1 / 2) (1 / 2) 0 Complex.I * thetaChar (1 / 2) 0 (1 / 4) Complex.I /
          thetaChar 0 (1 / 2) 0 (2 * Complex.I) := by
  have hτ : 0 < Complex.I.im := by simp
  have hτ2 : 0 < (2 * Complex.I).im := by simp [Complex.mul_im]
  have hden : thetaChar 0 (1 / 2) 0 (2 * Complex.I) ≠ 0 :=
    thetaChar_zero_half_zero_ne_zero hτ2
  refine ⟨hτ, hden, ?_⟩
  rw [thetaChar_half_half_zero, zero_mul, zero_div,
    show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num]
  exact thetaChar_half_half_half_ne_zero hτ2

/-- Counterexample at `n = 6`, `x = 1/2`, `τ = Complex.I` refuting the unadjusted even-`n` Landen
transformation remark carrying `thetaChar (1/2) 0 x τ * thetaChar (1/2) 0 0 τ` on the right-hand
side rather than `thetaChar 0 (1/2) x τ * thetaChar 0 (1/2) 0 τ`. -/
theorem erratum_landen_even_remark_counterexample :
    (6 : ℕ) ≥ 6 ∧ Even (6 : ℕ) ∧ 0 < Complex.I.im ∧
      (∑ k ∈ Finset.range (6 / 2),
          thetaChar (2 * (k : ℂ) / 6) 0 (6 * (1 / 2 : ℂ) / 2)
            ((6 : ℂ) ^ 2 * Complex.I / 2)) ^ 2 -
        (∑ k ∈ Finset.range (6 / 2),
          thetaChar ((2 * (k : ℂ) + 1) / 6) 0 (6 * (1 / 2 : ℂ) / 2)
            ((6 : ℂ) ^ 2 * Complex.I / 2)) ^ 2 ≠
        thetaChar (1 / 2) 0 (1 / 2) Complex.I * thetaChar (1 / 2) 0 0 Complex.I := by
  have hτ : 0 < Complex.I.im := by simp
  refine ⟨le_rfl, ⟨3, rfl⟩, hτ, ?_⟩
  have hlhs := landen_even (n := 6) (by decide) ⟨3, rfl⟩ (1 / 2) hτ
  simp only [Nat.cast_ofNat] at hlhs
  rw [hlhs, thetaChar_half_zero_half_eq_zero, zero_mul]
  exact mul_ne_zero (thetaChar_zero_half_half_ne_zero hτ) (thetaChar_zero_half_zero_ne_zero hτ)

/-! ### Section 5 Discrepancy Counterexample -/

/-- Counterexample at `x = 1/2`, `τ = Complex.I` (where `q = exp (-π) ∈ (0, 1)`) refuting the
unadjusted infinite-product formula for `thetaChar (-1/2) (1/2) x τ` lacking an overall minus sign.
-/
theorem erratum_theta_neg_half_half_product_counterexample :
    let τ : ℂ := Complex.I
    let x : ℂ := 1 / 2
    let q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
    let q14 : ℂ := Complex.exp (Real.pi * Complex.I * τ / 4)
    0 < τ.im ∧ ‖q‖ < 1 ∧
      thetaChar (-1 / 2) (1 / 2) x τ ≠
        2 * q14 * Complex.sin (Real.pi * x) *
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ 2 * Complex.exp (2 * Real.pi * Complex.I * x)) (q ^ 2) *
            TauCeti.qPochhammerInf
              (q ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * x)) (q ^ 2)) := by
  dsimp only
  set t : ℝ := Real.exp (-Real.pi)
  have ht_pos : 0 < t := Real.exp_pos (-Real.pi)
  have ht_lt : t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have hq_eq : Complex.exp (Real.pi * Complex.I * Complex.I) = (t : ℂ) := by
    rw [show (Real.pi : ℂ) * Complex.I * Complex.I = ((-Real.pi : ℝ) : ℂ) by
        push_cast
        linear_combination (Real.pi : ℂ) * Complex.I_sq,
      ← Complex.ofReal_exp]
  have hq_norm : ‖Complex.exp (Real.pi * Complex.I * Complex.I)‖ < 1 := by
    rw [hq_eq, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact ht_lt
  refine ⟨by simp, hq_norm, ?_⟩
  have hlhs_re : (thetaChar (-1 / 2) (1 / 2) (1 / 2) Complex.I).re < 0 := by
    rw [thetaChar_neg_half_half_half_eq_neg, Complex.neg_re, neg_lt_zero]
    simpa using (thetaChar_half_zero_zero_imag_pos one_pos).1
  have hq14_eq : Complex.exp (Real.pi * Complex.I * Complex.I / 4) =
      ((Real.exp (-Real.pi / 4) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * Complex.I * Complex.I / 4 = ((-Real.pi / 4 : ℝ) : ℂ) by
        push_cast
        linear_combination (Real.pi / 4 : ℂ) * Complex.I_sq,
      ← Complex.ofReal_exp]
  have hsin_eq : Complex.sin (Real.pi * (1 / 2 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hexp_pos : Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hexp_neg : Complex.exp (-2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have ht2_lt : t ^ 2 < 1 := by nlinarith
  have hP_pos : 0 < TauCeti.qPochhammerInf (t ^ 2) (t ^ 2) :=
    qPochhammerInf_real_pos (by rw [abs_of_pos ht2_pos]; exact ht2_lt) ht2_pos.le ht2_lt
  have hN_pos : 0 < TauCeti.qPochhammerInf (-(t ^ 2)) (t ^ 2) :=
    qPochhammerInf_real_pos (by rw [abs_neg, abs_of_pos ht2_pos]; exact ht2_lt) ht2_pos.le ht2_lt
  have hP_cast : TauCeti.qPochhammerInf ((t : ℂ) ^ 2) ((t : ℂ) ^ 2) =
      ((TauCeti.qPochhammerInf (t ^ 2) (t ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    exact (ofReal_qPochhammerInf (a := t ^ 2) (q := t ^ 2)
      (by rw [abs_of_pos ht2_pos]; exact ht2_lt)).symm
  have hN_cast : TauCeti.qPochhammerInf ((t : ℂ) ^ 2 * (-1)) ((t : ℂ) ^ 2) =
      ((TauCeti.qPochhammerInf (-(t ^ 2)) (t ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, mul_neg_one, ← Complex.ofReal_neg]
    exact (ofReal_qPochhammerInf (a := -(t ^ 2)) (q := t ^ 2)
      (by rw [abs_of_pos ht2_pos]; exact ht2_lt)).symm
  have hrhs_eq :
      2 * Complex.exp (Real.pi * Complex.I * Complex.I / 4) * Complex.sin (Real.pi * (1 / 2)) *
        (TauCeti.qPochhammerInf (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2)
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2) *
          TauCeti.qPochhammerInf
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2 *
              Complex.exp (2 * Real.pi * Complex.I * (1 / 2)))
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2) *
          TauCeti.qPochhammerInf
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2 *
              Complex.exp (-2 * Real.pi * Complex.I * (1 / 2)))
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2)) =
        ((2 * Real.exp (-Real.pi / 4) *
          (TauCeti.qPochhammerInf (t ^ 2) (t ^ 2) *
            TauCeti.qPochhammerInf (-(t ^ 2)) (t ^ 2) *
            TauCeti.qPochhammerInf (-(t ^ 2)) (t ^ 2)) : ℝ) : ℂ) := by
    rw [hq14_eq, hsin_eq, hq_eq, hexp_pos, hexp_neg, hP_cast, hN_cast]
    push_cast
    ring
  have hrhs_re :
      0 < (2 * Complex.exp (Real.pi * Complex.I * Complex.I / 4) * Complex.sin (Real.pi * (1 / 2)) *
        (TauCeti.qPochhammerInf (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2)
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2) *
          TauCeti.qPochhammerInf
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2 *
              Complex.exp (2 * Real.pi * Complex.I * (1 / 2)))
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2) *
          TauCeti.qPochhammerInf
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2 *
              Complex.exp (-2 * Real.pi * Complex.I * (1 / 2)))
            (Complex.exp (Real.pi * Complex.I * Complex.I) ^ 2))).re := by
    rw [hrhs_eq, Complex.ofReal_re]
    positivity
  intro heq
  have hre := congrArg Complex.re heq
  linarith

end Papers.arxiv_2312_05844

end
