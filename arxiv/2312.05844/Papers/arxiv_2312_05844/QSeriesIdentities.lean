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

public import Papers.arxiv_2312_05844.ThetaDefs
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2312_05844.ClassicalLanden
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Infinite Products and $q$-Series Identities

This module establishes the Section 5 infinite-product representations for classical theta
functions, Bailey's Rogers--Ramanujan identity via parity splitting and the degree-$4$ theta
splitting, and the resulting $q$-series identities for squares, odd squares, and triangular
numbers (via the $n = 4$ Landen transformation).

## Main declarations

- `theta_eq_qPochhammerInf`, `thetaChar_neg_half_half_eq_qPochhammerInf`,
  `thetaChar_half_half_eq_qPochhammerInf`, `thetaChar_half_zero_eq_qPochhammerInf`,
  `thetaChar_zero_half_eq_qPochhammerInf`: infinite $q$-Pochhammer product formulas for the
  classical theta functions on $\mathrm{Im}\,\tau > 0$.
- `theta_add_thetaChar_zero_half_eq`, `rogers_ramanujan_bailey_qPochhammerInf`,
  `rogers_ramanujan_bailey`: theta parity-splitting identity and Bailey's Rogers--Ramanujan
  identity in infinite $q$-Pochhammer and explicit product forms for $\lVert q \rVert < 1$ and
  $z \ne 0$.
- `qSeries_squares_qPochhammerInf`, `qSeries_squares`: $q$-series representation for square
  numbers in powers advancing by $8$.
- `qSeries_odd_squares_qPochhammerInf`, `qSeries_odd_squares`: $q$-series representation for odd
  square numbers in powers advancing by $32$.
- `qSeries_triangular_denom_ne_zero_theta`, `qSeries_triangular_mul_denom_theta`,
  `qSeries_triangular_theta`, `qSeries_triangular_denom_ne_zero`,
  `qSeries_triangular_of_pow_eight`: $q$-series identity for triangular numbers $m(2m + 1)$
  derived from `landen_n4` at $x = 0$, both on the upper half-plane $\mathrm{Im}\,\tau > 0$ and
  for any eighth root $r$ with $r \ne 0$ and $\lVert r \rVert < 1$ ($q = r^8$).

## Source correspondence

- `JRMS.tex`:
  - Section 5 (lines 479--487): infinite product formulas for theta functions.
  - Section 5 (lines 491--565, using Section 3, line 234): Bailey's Rogers--Ramanujan identity.
  - Section 5 (lines 566--580): $q$-series identities for squares and odd squares.
  - Section 5 (lines 581--588): triangular-number $q$-identity from the $n = 4$ Landen
    transformation.

One sign discrepancy in Section 5 of `JRMS.tex` is repaired here: in line 482, the
infinite-product formula for $\theta_{-1/2, 1/2}(x, \tau)$ omits the leading minus sign and writes
$+2 q^{1/4} \sin \pi x (\dots)$, whereas `thetaChar_neg_half_half_eq_qPochhammerInf` proves the
corrected identity with prefactor $-2 q^{1/4} \sin \pi x$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_05844

open Complex
open scoped Real

/-! ### Private Exponential, Multipliability, and Lattice-Splitting Helpers -/

private lemma norm_exp_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (Real.pi * Complex.I * τ).re = -Real.pi * τ.im := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma im_mul_pos {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((c : ℂ) * τ).im := by
  simpa [Complex.mul_im] using mul_pos hc hτ

private lemma im_div_pos {τ : ℂ} (hτ : 0 < τ.im) {c : ℝ} (hc : 0 < c) :
    0 < (τ / (c : ℂ)).im := by
  simpa [Complex.div_ofReal_im] using div_pos hτ hc

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn.ne'

private lemma exists_tau_of_norm_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    {k : ℕ} (hk : 0 < k) :
    ∃ τ : ℂ, 0 < τ.im ∧ Complex.exp ((k : ℂ) * Real.pi * Complex.I * τ) = q := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden0 : (k : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk0 hpi0) Complex.I_ne_zero
  let τ : ℂ := Complex.log q / ((k : ℂ) * Real.pi * Complex.I)
  refine ⟨τ, ?_, ?_⟩
  · have hτ_eq : τ = (-Complex.I * Complex.log q) / (((k : ℝ) * Real.pi : ℝ) : ℂ) := by
      dsimp only [τ]
      push_cast
      field_simp [hden0]
      rw [Complex.I_sq]
      ring
    rw [hτ_eq, Complex.div_ofReal_im]
    have him : (-Complex.I * Complex.log q).im = -Real.log ‖q‖ := by
      simp [Complex.log_re]
    rw [him]
    have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq
    exact div_pos (neg_pos.mpr hlog_neg) (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos)
  · dsimp only [τ]
    rw [mul_div_cancel₀ _ hden0, Complex.exp_log hq0]

private lemma multipliable_one_sub_mul_pow {α β : ℂ} (hβ : ‖β‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - α * β ^ n := by
  refine multipliable_one_sub_of_summable ?_
  simpa only [norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg β) hβ).mul_left ‖α‖

private lemma qPochhammerInf_mul_two_eq_tprod {α γ β : ℂ} (hβ : ‖β‖ < 1) :
    TauCeti.qPochhammerInf α β * TauCeti.qPochhammerInf γ β =
      ∏' n : ℕ, (1 - α * β ^ n) * (1 - γ * β ^ n) := by
  have h1 := multipliable_one_sub_mul_pow (α := α) hβ
  have h2 := multipliable_one_sub_mul_pow (α := γ) hβ
  rw [QSeries.qPochhammerInf_eq_tprod α hβ, QSeries.qPochhammerInf_eq_tprod γ hβ,
    ← h1.tprod_mul h2]

private lemma qPochhammerInf_mul_three_eq_tprod {α γ δ β : ℂ} (hβ : ‖β‖ < 1) :
    TauCeti.qPochhammerInf α β * TauCeti.qPochhammerInf γ β * TauCeti.qPochhammerInf δ β =
      ∏' n : ℕ, (1 - α * β ^ n) * (1 - γ * β ^ n) * (1 - δ * β ^ n) := by
  have h1 := multipliable_one_sub_mul_pow (α := α) hβ
  have h2 := multipliable_one_sub_mul_pow (α := γ) hβ
  have h3 := multipliable_one_sub_mul_pow (α := δ) hβ
  rw [QSeries.qPochhammerInf_eq_tprod α hβ, QSeries.qPochhammerInf_eq_tprod γ hβ,
    QSeries.qPochhammerInf_eq_tprod δ hβ, ← h1.tprod_mul h2, ← (h1.mul h2).tprod_mul h3]

private lemma two_mul_tri_pred_add (m : ℤ) : 2 * (m * (m - 1) / 2) + m = m ^ 2 := by
  obtain ⟨k, hk⟩ := (Int.even_mul_pred_self m).two_dvd
  rw [show m * (m - 1) / 2 = k by omega]
  linear_combination -hk

private def evenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | .inl k => 2 * k
    | .inr k => 2 * k + 1
  invFun m := if m % 2 = 0 then .inl (m / 2) else .inr (m / 2)
  left_inv s := by
    rcases s with k | k <;> dsimp only
    · simp
    · split_ifs with h
      · exfalso
        omega
      · congr 1
        omega
  right_inv m := by
    dsimp only
    split_ifs with h <;> dsimp only <;> omega

private lemma theta_eq_theta_four_add_half_zero (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ = theta (2 * x) (4 * τ) + thetaChar (1 / 2) 0 (2 * x) (4 * τ) := by
  have hsum : Summable fun m : ℤ ↦ genThetaCharTerm 0 0 x τ 1 m :=
    summable_thetaCharTerm 0 0 x hτ
  have hev : Summable fun s : ℤ ⊕ ℤ ↦ genThetaCharTerm 0 0 x τ 1 (evenOddEquiv s) :=
    evenOddEquiv.summable_iff.mpr hsum
  rw [theta_def, thetaChar_eq_tsum, ← evenOddEquiv.tsum_eq,
    (hev.comp_injective Sum.inl_injective).tsum_sum (hev.comp_injective Sum.inr_injective)]
  congr 1
  · rw [theta_def, thetaChar_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [evenOddEquiv, Equiv.coe_fn_mk, genThetaCharTerm_def, add_zero, mul_one]
    congr 1
    push_cast
    ring
  · rw [thetaChar_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [evenOddEquiv, Equiv.coe_fn_mk, genThetaCharTerm_def, add_zero, mul_one]
    congr 1
    push_cast
    ring

/-- Theta parity-splitting identity $\theta(x, \tau) + \theta_{0, 1/2}(x, \tau) =
2 \theta(2x, 4\tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem theta_add_thetaChar_zero_half_eq (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ + thetaChar 0 (1 / 2) x τ = 2 * theta (2 * x) (4 * τ) := by
  have h1 : Summable fun m : ℤ ↦ genThetaCharTerm 0 0 x τ 1 m :=
    summable_thetaCharTerm 0 0 x hτ
  have h2 : Summable fun m : ℤ ↦ genThetaCharTerm 0 (1 / 2) x τ 1 m :=
    summable_thetaCharTerm 0 (1 / 2) x hτ
  have hsum : Summable fun m : ℤ ↦
      genThetaCharTerm 0 0 x τ 1 m + genThetaCharTerm 0 (1 / 2) x τ 1 m := h1.add h2
  have hev : Summable fun s : ℤ ⊕ ℤ ↦
      genThetaCharTerm 0 0 x τ 1 (evenOddEquiv s) +
        genThetaCharTerm 0 (1 / 2) x τ 1 (evenOddEquiv s) :=
    evenOddEquiv.summable_iff.mpr hsum
  rw [theta_def, thetaChar_eq_tsum, thetaChar_eq_tsum, ← h1.tsum_add h2,
    ← evenOddEquiv.tsum_eq,
    (hev.comp_injective Sum.inl_injective).tsum_sum (hev.comp_injective Sum.inr_injective)]
  have hterm : ∀ m : ℤ,
      genThetaCharTerm 0 0 x τ 1 m + genThetaCharTerm 0 (1 / 2) x τ 1 m =
        (1 + (-1 : ℂ) ^ m) * genThetaCharTerm 0 0 x τ 1 m := fun m ↦ by
    simp only [genThetaCharTerm_def, add_zero, mul_one]
    have hneg :
        Complex.exp (Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * 1) +
            2 * Real.pi * Complex.I * (m : ℂ) * (x + 1 / 2)) =
          (-1 : ℂ) ^ m *
            Complex.exp (Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * 1) +
              2 * Real.pi * Complex.I * (m : ℂ) * x) := by
      rw [show Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * 1) +
            2 * Real.pi * Complex.I * (m : ℂ) * (x + 1 / 2) =
          (m : ℂ) * (Real.pi * Complex.I) +
            (Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * 1) +
              2 * Real.pi * Complex.I * (m : ℂ) * x) by ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hneg]
    ring
  have hEven :
      (∑' k : ℤ, (genThetaCharTerm 0 0 x τ 1 (evenOddEquiv (.inl k)) +
        genThetaCharTerm 0 (1 / 2) x τ 1 (evenOddEquiv (.inl k)))) =
        2 * theta (2 * x) (4 * τ) := by
    rw [theta_def, thetaChar_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [evenOddEquiv, Equiv.coe_fn_mk]
    rw [hterm, (even_two_mul k).neg_one_zpow]
    norm_num
    simp only [genThetaCharTerm_def, add_zero, mul_one]
    exact congrArg Complex.exp (by push_cast; ring)
  have hOdd :
      (∑' k : ℤ, (genThetaCharTerm 0 0 x τ 1 (evenOddEquiv (.inr k)) +
        genThetaCharTerm 0 (1 / 2) x τ 1 (evenOddEquiv (.inr k)))) = 0 := by
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    dsimp only [evenOddEquiv, Equiv.coe_fn_mk]
    rw [hterm, (odd_two_mul_add_one k).neg_one_zpow]
    ring
  rw [hEven, hOdd, add_zero]

private lemma theta_four_mul_add_thetaChar_half_zero (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta (4 * x) (16 * τ) + thetaChar (1 / 2) 0 (4 * x) (16 * τ) = theta (2 * x) (4 * τ) := by
  have h4τ : 0 < (4 * τ).im := by simpa using im_mul_pos (by norm_num : (0 : ℝ) < 4) hτ
  have h := theta_eq_theta_four_add_half_zero (2 * x) h4τ
  rw [show 2 * (2 * x) = 4 * x by ring, show 4 * (4 * τ) = 16 * τ by ring] at h
  exact h.symm

private def parityGridEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl (p, q) => (p + q, p - q)
    | .inr (p, q) => (p + q + 1, p - q)
  invFun mn :=
    let p := (mn.1 + mn.2) / 2
    let q := p - mn.2
    if (mn.1 + mn.2) % 2 = 0 then .inl (p, q) else .inr (p, q)
  left_inv s := by
    rcases s with ⟨p, q⟩ | ⟨p, q⟩
    · dsimp only
      split_ifs with h
      · congr 1
        ext <;> dsimp <;> omega
      · exfalso
        omega
    · dsimp only
      split_ifs with h
      · exfalso
        omega
      · congr 1
        ext <;> dsimp <;> omega
  right_inv mn := by
    rcases mn with ⟨m, n⟩
    dsimp only
    split_ifs with h
    · ext <;> dsimp <;> omega
    · ext <;> dsimp <;> omega

private lemma thetaChar_three_quarter_zero_eq (x τ : ℂ) :
    thetaChar (3 / 4) 0 x τ = thetaChar (-1 / 4) 0 x τ := by
  have h := thetaChar_int_add_left 1 (-1 / 4) 0 x τ
  rw [show (-1 / 4 : ℂ) + ((1 : ℤ) : ℂ) = 3 / 4 by norm_num] at h
  exact h

private lemma thetaChar_quarter_zero_zero_eq_three_quarter (τ : ℂ) :
    thetaChar (3 / 4) 0 0 τ = thetaChar (1 / 4) 0 0 τ := by
  rw [thetaChar_three_quarter_zero_eq]
  have h := thetaChar_neg_params (1 / 4) 0 0 τ
  rw [neg_zero, show -(1 / 4 : ℂ) = -1 / 4 by ring] at h
  exact h

private lemma thetaChar_quarter_zero_sq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar (1 / 4) 0 0 τ ^ 2 = theta 0 (τ / 2) * thetaChar (1 / 4) 0 0 (2 * τ) := by
  have hτ2 : 0 < (2 * τ).im := im_mul_pos two_pos hτ
  have hτh : 0 < (τ / 2).im := im_div_pos hτ two_pos
  have h1 : Summable fun m : ℤ ↦ ‖genThetaCharTerm (1 / 4) 0 0 τ 1 m‖ :=
    summable_norm_genThetaCharTerm (1 / 4) 0 0 hτ le_rfl
  let F : ℤ × ℤ → ℂ := fun mn ↦
    genThetaCharTerm (1 / 4) 0 0 τ 1 mn.1 * genThetaCharTerm (1 / 4) 0 0 τ 1 mn.2
  have hF : Summable F := summable_mul_of_summable_norm h1 h1
  have hFp : Summable (F ∘ parityGridEquiv) := parityGridEquiv.summable_iff.mpr hF
  have hFinl : Summable (F ∘ parityGridEquiv ∘ Sum.inl) :=
    hFp.comp_injective Sum.inl_injective
  have hFinr : Summable (F ∘ parityGridEquiv ∘ Sum.inr) :=
    hFp.comp_injective Sum.inr_injective
  have hsq : thetaChar (1 / 4) 0 0 τ ^ 2 = ∑' mn : ℤ × ℤ, F mn := by
    rw [sq, thetaChar_eq_tsum]
    exact tsum_mul_tsum_of_summable_norm h1 h1
  rw [hsq, ← parityGridEquiv.tsum_eq F, hFinl.tsum_sum hFinr]
  have hE :
      (∑' pq : ℤ × ℤ, F (parityGridEquiv (.inl pq))) =
        thetaChar (1 / 4) 0 0 (2 * τ) * theta 0 (2 * τ) := by
    have hcongr :
        (∑' pq : ℤ × ℤ, F (parityGridEquiv (.inl pq))) =
          ∑' pq : ℤ × ℤ,
            genThetaCharTerm (1 / 4) 0 0 (2 * τ) 1 pq.1 *
              genThetaCharTerm 0 0 0 (2 * τ) 1 pq.2 := by
      refine tsum_congr fun ⟨p, q⟩ ↦ ?_
      simp only [F, parityGridEquiv, Equiv.coe_fn_mk, genThetaCharTerm_def, mul_one, add_zero,
        mul_zero, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hcongr, thetaChar_eq_tsum, theta_def, thetaChar_eq_tsum]
    exact (tsum_mul_tsum_of_summable_norm
      (summable_norm_genThetaCharTerm (1 / 4) 0 0 hτ2 le_rfl)
      (summable_norm_genThetaCharTerm 0 0 0 hτ2 le_rfl)).symm
  have hO :
      (∑' pq : ℤ × ℤ, F (parityGridEquiv (.inr pq))) =
        thetaChar (3 / 4) 0 0 (2 * τ) * thetaChar (1 / 2) 0 0 (2 * τ) := by
    have hcongr :
        (∑' pq : ℤ × ℤ, F (parityGridEquiv (.inr pq))) =
          ∑' pq : ℤ × ℤ,
            genThetaCharTerm (3 / 4) 0 0 (2 * τ) 1 pq.1 *
              genThetaCharTerm (1 / 2) 0 0 (2 * τ) 1 pq.2 := by
      refine tsum_congr fun ⟨p, q⟩ ↦ ?_
      simp only [F, parityGridEquiv, Equiv.coe_fn_mk, genThetaCharTerm_def, mul_one, add_zero,
        mul_zero, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hcongr, thetaChar_eq_tsum, thetaChar_eq_tsum]
    exact (tsum_mul_tsum_of_summable_norm
      (summable_norm_genThetaCharTerm (3 / 4) 0 0 hτ2 le_rfl)
      (summable_norm_genThetaCharTerm (1 / 2) 0 0 hτ2 le_rfl)).symm
  have hhalf := theta_eq_theta_four_add_half_zero 0 hτh
  rw [mul_zero, show 4 * (τ / 2) = 2 * τ by ring] at hhalf
  rw [hE, hO, thetaChar_quarter_zero_zero_eq_three_quarter, ← mul_add, ← hhalf, mul_comm]

private lemma thetaChar_quarter_zero_double_tau (τ : ℂ) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q18 := Complex.exp (Real.pi * Complex.I * τ / 8)
    thetaChar (1 / 4) 0 0 (2 * τ) = q18 * ∑' m : ℤ, q ^ (m * (2 * m + 1)) := by
  dsimp only
  rw [thetaChar_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, add_zero, mul_zero, mul_one, pow_two]
  rw [← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma jtp_theta_setup (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let z := Complex.exp (2 * Real.pi * Complex.I * x)
    ‖q ^ 2‖ < 1 ∧ q ^ 2 = Complex.exp (2 * Real.pi * Complex.I * τ) ∧
      z⁻¹ = Complex.exp (-2 * Real.pi * Complex.I * x) := by
  refine ⟨norm_pow_lt_one_of_pos (norm_exp_pi_I_mul_lt_one hτ) two_pos, ?_, ?_⟩
  · rw [sq, ← Complex.exp_add]
    congr 1
    ring
  · rw [← Complex.exp_neg]
    congr 1
    ring

/-! ### Infinite Product Formulas for Theta Functions -/

/-- Infinite $q$-Pochhammer product formula for $\theta(x, \tau)$ on the upper half-plane
$\mathrm{Im}\,\tau > 0$ with $q = e^{\pi i \tau}$. -/
theorem theta_eq_qPochhammerInf (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    theta x τ =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (-q * Complex.exp (2 * Real.pi * Complex.I * x)) (q ^ 2) *
        TauCeti.qPochhammerInf (-q * Complex.exp (-2 * Real.pi * Complex.I * x)) (q ^ 2) := by
  dsimp only
  let q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  obtain ⟨hq2, hq2_exp, hz_inv⟩ := jtp_theta_setup x hτ
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2 (mul_ne_zero hq0 hz0)
  rw [show -(q * z) = -q * z by ring,
    show -(q ^ 2) / (q * z) = -q * Complex.exp (-2 * Real.pi * Complex.I * x) by
      dsimp only [z]; rw [← hz_inv]; field_simp [hq0, hz0]] at hjtp
  rw [← hjtp, theta_def, thetaChar_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [genThetaCharTerm_def, add_zero, mul_one]
  rw [hq2_exp, show q * z = Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * x)
    by rw [← Complex.exp_add], ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  have hmC : ((2 * (m * (m - 1) / 2) + m : ℤ) : ℂ) = (m : ℂ) ^ 2 := by
    exact_mod_cast two_mul_tri_pred_add m
  calc
    Real.pi * Complex.I * τ * (m : ℂ) ^ (2 * 1) + 2 * Real.pi * Complex.I * (m : ℂ) * x
        = ((m : ℂ) ^ 2) * (Real.pi * Complex.I * τ) + (m : ℂ) * (2 * Real.pi * Complex.I * x) := by
          ring
    _ = ((m * (m - 1) / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * τ) +
          (m : ℂ) * (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * x) := by
          rw [← hmC]; push_cast; ring

/-- Infinite $q$-Pochhammer product formula for $\theta_{-1/2, 1/2}(x, \tau)$ on the upper
half-plane $\mathrm{Im}\,\tau > 0$ with $q = e^{\pi i \tau}$ and $q^{1/4} = e^{\pi i \tau / 4}$
(using the corrected prefactor $-2 q^{1/4} \sin(\pi x)$). -/
theorem thetaChar_neg_half_half_eq_qPochhammerInf (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q14 := Complex.exp (Real.pi * Complex.I * τ / 4)
    thetaChar (-1 / 2) (1 / 2) x τ =
      -2 * q14 * Complex.sin (Real.pi * x) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2 * Complex.exp (2 * Real.pi * Complex.I * x)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * x)) (q ^ 2)) := by
  dsimp only
  let q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  let q14 : ℂ := Complex.exp (Real.pi * Complex.I * τ / 4)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  obtain ⟨hq2, hq2_exp, hz_inv⟩ := jtp_theta_setup x hτ
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hjtp := QCalculus.tsum_jacobi_triple_product hq2 (mul_ne_zero (pow_ne_zero 2 hq0) hz0)
  rw [show q ^ 2 / (q ^ 2 * z) = z⁻¹ by field_simp [hq0, hz0]] at hjtp
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq2 z⁻¹
  have hsum_eq :
      thetaChar (-1 / 2) (1 / 2) x τ =
        (Complex.I * q14 * Complex.exp (Real.pi * Complex.I * x)) *
          (∑' m : ℤ, (-1 : ℂ) ^ m * (q ^ 2) ^ (m * (m - 1) / 2) * (q ^ 2 * z) ^ m) := by
    rw [thetaChar_neg_half_half_eq, thetaChar_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [genThetaCharTerm_def]
    have hq2z_exp :
        q ^ 2 * z = Complex.exp (2 * Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * x) := by
      rw [hq2_exp, ← Complex.exp_add]
    have hm1_exp : (-1 : ℂ) ^ m = Complex.exp ((m : ℂ) * (Real.pi * Complex.I)) := by
      rw [← Complex.exp_pi_mul_I, Complex.exp_int_mul]
    have hmC : ((2 * (m * (m - 1) / 2) + m : ℤ) : ℂ) = (m : ℂ) ^ 2 := by
      exact_mod_cast two_mul_tri_pred_add m
    have hI_exp : Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
      rw [show Real.pi * Complex.I / 2 = (Real.pi / 2 : ℂ) * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
    have hexp_rhs :
        (Complex.I * q14 * Complex.exp (Real.pi * Complex.I * x)) *
            ((-1 : ℂ) ^ m * (q ^ 2) ^ (m * (m - 1) / 2) * (q ^ 2 * z) ^ m) =
          Complex.exp ((Real.pi * Complex.I / 2 + Real.pi * Complex.I * τ / 4 +
            Real.pi * Complex.I * x) + ((m : ℂ) * (Real.pi * Complex.I) +
            ((m * (m - 1) / 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * τ) +
            (m : ℂ) * (2 * Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * x))) := by
      dsimp only [q14]
      rw [hq2z_exp, hq2_exp, ← Complex.exp_int_mul, ← Complex.exp_int_mul, hm1_exp]
      conv_lhs =>
        lhs
        lhs
        lhs
        rw [hI_exp]
      simp only [← Complex.exp_add]
    rw [hexp_rhs]
    congr 1
    rw [show ((m : ℂ) + 1 / 2) ^ (2 * 1) = (m : ℂ) ^ 2 + (m : ℂ) + 1 / 4 by ring, ← hmC]
    push_cast
    ring
  rw [hsum_eq, hjtp, hshift]
  have hdiff : Complex.exp (Real.pi * Complex.I * x) *
      (1 - Complex.exp (-2 * Real.pi * Complex.I * x)) =
      Complex.exp (Real.pi * Complex.I * x) - Complex.exp (-Real.pi * Complex.I * x) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  have hpref :
      Complex.I * q14 * Complex.exp (Real.pi * Complex.I * x) * (1 - z⁻¹) =
        -2 * q14 * Complex.sin (Real.pi * x) := by
    rw [hz_inv, mul_assoc (Complex.I * q14), hdiff, Complex.sin,
      show -(Real.pi * x) * Complex.I = -Real.pi * Complex.I * x by ring,
      show Real.pi * x * Complex.I = Real.pi * Complex.I * x by ring]
    ring
  rw [show z⁻¹ * q ^ 2 = q ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * x) by
    rw [hz_inv, mul_comm]]
  linear_combination
    (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2 * z) (q ^ 2) *
      TauCeti.qPochhammerInf (q ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * x)) (q ^ 2)) *
      hpref

/-- Infinite $q$-Pochhammer product formula for $\theta_{1/2, 1/2}(x, \tau)$ on the upper
half-plane $\mathrm{Im}\,\tau > 0$. -/
theorem thetaChar_half_half_eq_qPochhammerInf (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q14 := Complex.exp (Real.pi * Complex.I * τ / 4)
    thetaChar (1 / 2) (1 / 2) x τ =
      -2 * q14 * Complex.sin (Real.pi * x) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2 * Complex.exp (2 * Real.pi * Complex.I * x)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * x)) (q ^ 2)) := by
  rw [← thetaChar_neg_half_half_eq]
  exact thetaChar_neg_half_half_eq_qPochhammerInf x hτ

/-- Infinite $q$-Pochhammer product formula for $\theta_{1/2, 0}(x, \tau)$ on the upper
half-plane $\mathrm{Im}\,\tau > 0$ with $q = e^{\pi i \tau}$ and $q^{1/4} = e^{\pi i \tau / 4}$. -/
theorem thetaChar_half_zero_eq_qPochhammerInf (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q14 := Complex.exp (Real.pi * Complex.I * τ / 4)
    thetaChar (1 / 2) 0 x τ =
      2 * q14 * Complex.cos (Real.pi * x) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ 2 * Complex.exp (2 * Real.pi * Complex.I * x)) (q ^ 2) *
          TauCeti.qPochhammerInf
            (-q ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * x)) (q ^ 2)) := by
  dsimp only
  let q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  let q14 : ℂ := Complex.exp (Real.pi * Complex.I * τ / 4)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  obtain ⟨hq2, hq2_exp, hz_inv⟩ := jtp_theta_setup x hτ
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2 (mul_ne_zero (pow_ne_zero 2 hq0) hz0)
  rw [show -(q ^ 2 * z) = -q ^ 2 * z by ring,
    show -(q ^ 2) / (q ^ 2 * z) = -z⁻¹ by field_simp [hq0, hz0]] at hjtp
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-z⁻¹)
  have hsum_eq :
      thetaChar (1 / 2) 0 x τ =
        (q14 * Complex.exp (Real.pi * Complex.I * x)) *
          (∑' m : ℤ, (q ^ 2) ^ (m * (m - 1) / 2) * (q ^ 2 * z) ^ m) := by
    rw [thetaChar_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [genThetaCharTerm_def, add_zero, mul_one]
    have hq2z_exp :
        q ^ 2 * z = Complex.exp (2 * Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * x) := by
      rw [hq2_exp, ← Complex.exp_add]
    have hmC : ((2 * (m * (m - 1) / 2) + m : ℤ) : ℂ) = (m : ℂ) ^ 2 := by
      exact_mod_cast two_mul_tri_pred_add m
    rw [hq2z_exp, hq2_exp, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    dsimp only [q14]
    simp only [← Complex.exp_add]
    congr 1
    rw [show ((m : ℂ) + 1 / 2) ^ 2 = (m : ℂ) ^ 2 + (m : ℂ) + 1 / 4 by ring, ← hmC]
    push_cast
    ring
  rw [hsum_eq, hjtp, hshift]
  have hsum : Complex.exp (Real.pi * Complex.I * x) *
      (1 + Complex.exp (-2 * Real.pi * Complex.I * x)) =
      Complex.exp (Real.pi * Complex.I * x) + Complex.exp (-Real.pi * Complex.I * x) := by
    rw [mul_add, mul_one, ← Complex.exp_add]
    congr 2
    ring
  have hpref :
      q14 * Complex.exp (Real.pi * Complex.I * x) * (1 - -z⁻¹) =
        2 * q14 * Complex.cos (Real.pi * x) := by
    rw [sub_neg_eq_add, hz_inv, mul_assoc q14, hsum, Complex.cos,
      show Real.pi * x * Complex.I = Real.pi * Complex.I * x by ring,
      show -(Real.pi * x) * Complex.I = -Real.pi * Complex.I * x by ring]
    ring
  rw [show -z⁻¹ * q ^ 2 = -q ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * x) by
    rw [hz_inv]; ring]
  linear_combination
    (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2 * z) (q ^ 2) *
      TauCeti.qPochhammerInf (-q ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * x)) (q ^ 2)) *
      hpref

/-- Infinite $q$-Pochhammer product formula for $\theta_{0, 1/2}(x, \tau)$ on the upper
half-plane $\mathrm{Im}\,\tau > 0$ with $q = e^{\pi i \tau}$. -/
theorem thetaChar_zero_half_eq_qPochhammerInf (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    thetaChar 0 (1 / 2) x τ =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q * Complex.exp (2 * Real.pi * Complex.I * x)) (q ^ 2) *
        TauCeti.qPochhammerInf (q * Complex.exp (-2 * Real.pi * Complex.I * x)) (q ^ 2) := by
  dsimp only
  rw [thetaChar_zero_left, theta_eq_qPochhammerInf (x + 1 / 2) hτ]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (x + 1 / 2)) =
      -Complex.exp (2 * Real.pi * Complex.I * x) := by
    rw [show 2 * Real.pi * Complex.I * (x + 1 / 2) =
        2 * Real.pi * Complex.I * x + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h2 : Complex.exp (-2 * Real.pi * Complex.I * (x + 1 / 2)) =
      -Complex.exp (-2 * Real.pi * Complex.I * x) := by
    rw [show -2 * Real.pi * Complex.I * (x + 1 / 2) =
        -2 * Real.pi * Complex.I * x + -(Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  rw [h1, h2]
  simp only [mul_neg, neg_mul, neg_neg]

/-! ### Bailey's Rogers--Ramanujan Identity -/

/-- Bailey's Rogers--Ramanujan identity in `TauCeti.qPochhammerInf` form for $\lVert q \rVert < 1$
and $z \ne 0$, derived from the degree-$4$ theta identity and infinite-product formulas. -/
theorem rogers_ramanujan_bailey_qPochhammerInf {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * TauCeti.qPochhammerInf (-q * z ^ 2) (q ^ 4) *
        TauCeti.qPochhammerInf (-q ^ 3 * z⁻¹ ^ 2) (q ^ 4) +
      z * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        TauCeti.qPochhammerInf (-q ^ 3 * z ^ 2) (q ^ 4) *
        TauCeti.qPochhammerInf (-q * z⁻¹ ^ 2) (q ^ 4)) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-z) q *
        TauCeti.qPochhammerInf (-q * z⁻¹) q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  obtain ⟨τ, hτ, hτ_exp⟩ := exists_tau_of_norm_lt_one hq0 hq (k := 8) (by decide)
  simp only [Nat.cast_ofNat] at hτ_exp
  set Q4 : ℂ := Complex.exp (4 * Real.pi * Complex.I * τ)
  have hQ4_sq : Q4 ^ 2 = q := by
    dsimp only [Q4]
    rw [sq, ← Complex.exp_add, ← hτ_exp]
    congr 1
    ring
  have hQ4_ne : Q4 ≠ 0 := Complex.exp_ne_zero _
  have hw_ne : z / Q4 ≠ 0 := div_ne_zero hz hQ4_ne
  set x : ℂ := Complex.log (z / Q4) / (4 * Real.pi * Complex.I)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4piI : 4 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi0) Complex.I_ne_zero
  have hx_exp : Complex.exp (4 * Real.pi * Complex.I * x) = z / Q4 := by
    dsimp only [x]
    rw [mul_div_cancel₀ _ h4piI, Complex.exp_log hw_ne]
  have hsplit := theta_four_mul_add_thetaChar_half_zero x hτ
  have hτ16 : 0 < (16 * τ).im := im_mul_pos (by norm_num : (0 : ℝ) < 16) hτ
  have hτ4 : 0 < (4 * τ).im := im_mul_pos (by norm_num : (0 : ℝ) < 4) hτ
  have ht1 := theta_eq_qPochhammerInf (4 * x) hτ16
  have ht2 := thetaChar_half_zero_eq_qPochhammerInf (4 * x) hτ16
  have ht3 := theta_eq_qPochhammerInf (2 * x) hτ4
  have hq16 : Complex.exp (Real.pi * Complex.I * (16 * τ)) = q ^ 2 := by
    rw [← hτ_exp, show Real.pi * Complex.I * (16 * τ) =
      ((2 : ℕ) : ℂ) * (8 * Real.pi * Complex.I * τ) by push_cast; ring, Complex.exp_nat_mul]
  have hq16_14 : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = Q4 := by
    dsimp only [Q4]
    congr 1
    ring
  have hq4 : Complex.exp (Real.pi * Complex.I * (4 * τ)) = Q4 := by
    dsimp only [Q4]
    congr 1
    ring
  have hcos : 2 * Q4 * Complex.cos (Real.pi * (4 * x)) = z * (1 + q * z⁻¹ ^ 2) := by
    rw [Complex.cos]
    have he1 : Complex.exp (Real.pi * (4 * x) * Complex.I) = z / Q4 := by
      rw [← hx_exp]
      congr 1
      ring
    have he2 : Complex.exp (-(Real.pi * (4 * x)) * Complex.I) = (z / Q4)⁻¹ := by
      rw [show -(Real.pi * (4 * x)) * Complex.I = -(4 * Real.pi * Complex.I * x) by ring,
        Complex.exp_neg, hx_exp]
    rw [he1, he2, ← hQ4_sq]
    field_simp [hQ4_ne, hz]
  have hexp8p : Complex.exp (2 * Real.pi * Complex.I * (4 * x)) = (z / Q4) ^ 2 := by
    rw [← hx_exp, sq, ← Complex.exp_add]
    congr 1
    ring
  have hexp8m : Complex.exp (-2 * Real.pi * Complex.I * (4 * x)) = (z / Q4)⁻¹ ^ 2 := by
    rw [inv_pow, ← hexp8p, ← Complex.exp_neg]
    congr 1
    ring
  have hexp4p : Complex.exp (2 * Real.pi * Complex.I * (2 * x)) = z / Q4 := by
    rw [← hx_exp]
    congr 1
    ring
  have hexp4m : Complex.exp (-2 * Real.pi * Complex.I * (2 * x)) = (z / Q4)⁻¹ := by
    rw [← hx_exp, ← Complex.exp_neg]
    congr 1
    ring
  have hq4_norm : ‖q ^ 4‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq4_norm (-q * z⁻¹ ^ 2)
  rw [show (-q * z⁻¹ ^ 2) * q ^ 4 = -q ^ 5 * z⁻¹ ^ 2 by ring] at hshift
  have hpow4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have ha1 : -(q ^ 2) * (z / Q4) ^ 2 = -q * z ^ 2 := by
    rw [div_pow, hQ4_sq]
    field_simp [hq0]
  have ha2 : -(q ^ 2) * (z / Q4)⁻¹ ^ 2 = -q ^ 3 * z⁻¹ ^ 2 := by
    rw [inv_div, div_pow, hQ4_sq]
    ring
  have hb1 : -q ^ 4 * (z / Q4) ^ 2 = -q ^ 3 * z ^ 2 := by
    rw [div_pow, hQ4_sq]
    field_simp [hq0]
  have hb2 : -q ^ 4 * (z / Q4)⁻¹ ^ 2 = -q ^ 5 * z⁻¹ ^ 2 := by
    rw [inv_div, div_pow, hQ4_sq]
    ring
  have hc1 : -Q4 * (z / Q4) = -z := by
    field_simp [hQ4_ne]
  have hc2 : -Q4 * (z / Q4)⁻¹ = -q * z⁻¹ := by
    rw [inv_div, ← hQ4_sq]
    field_simp [hQ4_ne, hz]
  dsimp only at ht1 ht2 ht3
  rw [hq16, hpow4, hexp8p, hexp8m, ha1, ha2] at ht1
  rw [hq16, hq16_14, hpow4, hexp8p, hexp8m, hcos, hb1, hb2] at ht2
  rw [hq4, hQ4_sq, hexp4p, hexp4m, hc1, hc2] at ht3
  rw [ht1, ht2, ht3] at hsplit
  have ht2' :
      z * (1 + q * z⁻¹ ^ 2) *
          (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
            TauCeti.qPochhammerInf (-q ^ 3 * z ^ 2) (q ^ 4) *
            TauCeti.qPochhammerInf (-q ^ 5 * z⁻¹ ^ 2) (q ^ 4)) =
        z * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
          TauCeti.qPochhammerInf (-q ^ 3 * z ^ 2) (q ^ 4) *
          TauCeti.qPochhammerInf (-q * z⁻¹ ^ 2) (q ^ 4)) := by
    rw [hshift]
    ring
  rw [ht2'] at hsplit
  exact hsplit

/-- Bailey's Rogers--Ramanujan identity in explicit infinite-product form for $\lVert q \rVert < 1$
and $z \ne 0$. -/
theorem rogers_ramanujan_bailey {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∏' n : ℕ, (1 - q ^ (4 * (n + 1))) * (1 + q ^ (4 * (n + 1) - 3) * z ^ 2) *
        (1 + q ^ (4 * (n + 1) - 1) * z⁻¹ ^ 2)) +
      z * (∏' n : ℕ, (1 - q ^ (4 * (n + 1))) * (1 + q ^ (4 * (n + 1) - 1) * z ^ 2) *
        (1 + q ^ (4 * (n + 1) - 3) * z⁻¹ ^ 2)) =
      ∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + q ^ n * z) * (1 + q ^ (n + 1) * z⁻¹) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have h := rogers_ramanujan_bailey_qPochhammerInf hq hz
  rw [qPochhammerInf_mul_three_eq_tprod hq4, qPochhammerInf_mul_three_eq_tprod hq4,
    qPochhammerInf_mul_three_eq_tprod hq] at h
  have h1 :
      (∏' n : ℕ, (1 - q ^ 4 * (q ^ 4) ^ n) * (1 - -q * z ^ 2 * (q ^ 4) ^ n) *
          (1 - -q ^ 3 * z⁻¹ ^ 2 * (q ^ 4) ^ n)) =
        ∏' n : ℕ, (1 - q ^ (4 * (n + 1))) * (1 + q ^ (4 * (n + 1) - 3) * z ^ 2) *
          (1 + q ^ (4 * (n + 1) - 1) * z⁻¹ ^ 2) := by
    refine tprod_congr fun n ↦ ?_
    rw [show 4 * (n + 1) - 3 = 4 * n + 1 by omega, show 4 * (n + 1) - 1 = 4 * n + 3 by omega]
    ring
  have h2 :
      (∏' n : ℕ, (1 - q ^ 4 * (q ^ 4) ^ n) * (1 - -q ^ 3 * z ^ 2 * (q ^ 4) ^ n) *
          (1 - -q * z⁻¹ ^ 2 * (q ^ 4) ^ n)) =
        ∏' n : ℕ, (1 - q ^ (4 * (n + 1))) * (1 + q ^ (4 * (n + 1) - 1) * z ^ 2) *
          (1 + q ^ (4 * (n + 1) - 3) * z⁻¹ ^ 2) := by
    refine tprod_congr fun n ↦ ?_
    rw [show 4 * (n + 1) - 3 = 4 * n + 1 by omega, show 4 * (n + 1) - 1 = 4 * n + 3 by omega]
    ring
  have h3 :
      (∏' n : ℕ, (1 - q * q ^ n) * (1 - -z * q ^ n) * (1 - -q * z⁻¹ * q ^ n)) =
        ∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + q ^ n * z) * (1 + q ^ (n + 1) * z⁻¹) := by
    refine tprod_congr fun n ↦ ?_
    ring
  rw [← h1, ← h2, ← h3]
  exact h

/-! ### $q$-Series Identities for Squares, Odd Squares, and Triangular Numbers -/

/-- $q$-series representation for square numbers in `TauCeti.qPochhammerInf` form for
$\lVert q \rVert < 1$, obtained by evaluating the degree-$4$ theta identity at $x = 0$. -/
theorem qSeries_squares_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, q ^ (m ^ 2)) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) *
        (TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 +
          2 * q * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro m hm
      exact zero_zpow _ (pow_ne_zero 2 hm)
  obtain ⟨τ, hτ, hτ_exp⟩ := exists_tau_of_norm_lt_one hq0 hq (k := 4) (by decide)
  simp only [Nat.cast_ofNat] at hτ_exp
  have hsplit := theta_four_mul_add_thetaChar_half_zero 0 hτ
  simp only [mul_zero] at hsplit
  have hτ16 : 0 < (16 * τ).im := im_mul_pos (by norm_num : (0 : ℝ) < 16) hτ
  have ht1 := theta_eq_qPochhammerInf 0 hτ16
  have ht2 := thetaChar_half_zero_eq_qPochhammerInf 0 hτ16
  have hq16 : Complex.exp (Real.pi * Complex.I * (16 * τ)) = q ^ 4 := by
    rw [← hτ_exp, show Real.pi * Complex.I * (16 * τ) =
      ((4 : ℕ) : ℂ) * (4 * Real.pi * Complex.I * τ) by push_cast; ring, Complex.exp_nat_mul]
  have hq16_14 : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q := by
    rw [← hτ_exp]
    congr 1
    ring
  have ht3 : theta 0 (4 * τ) = ∑' m : ℤ, q ^ (m ^ 2) := by
    rw [theta_def, thetaChar_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [genThetaCharTerm_def, add_zero, mul_zero, pow_two]
    rw [← hτ_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hneg0 : -2 * Real.pi * Complex.I * (0 : ℂ) = 0 := by ring
  dsimp only at ht1 ht2
  simp only [hq16, hq16_14, mul_zero, hneg0, Complex.cos_zero, Complex.exp_zero, mul_one] at ht1 ht2
  rw [ht1, ht2, ht3] at hsplit
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring] at hsplit
  linear_combination hsplit.symm

/-- $q$-series representation for square numbers in powers advancing by $8$ for
$\lVert q \rVert < 1$. -/
theorem qSeries_squares {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, q ^ (m ^ 2)) =
      (∏' m : ℕ, (1 - q ^ (8 * m + 8))) *
        ((∏' m : ℕ, (1 + q ^ (8 * m + 4))) ^ 2 +
          2 * q * (∏' m : ℕ, (1 + q ^ (8 * m + 8))) ^ 2) := by
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  rw [qSeries_squares_qPochhammerInf hq,
    QSeries.qPochhammerInf_eq_tprod (q ^ 8) hq8,
    QSeries.qPochhammerInf_eq_tprod (-q ^ 4) hq8,
    QSeries.qPochhammerInf_eq_tprod (-q ^ 8) hq8]
  congr 1
  · refine tprod_congr fun m ↦ ?_
    ring
  · congr 1
    · congr 1
      refine tprod_congr fun m ↦ ?_
      ring
    · congr 2
      refine tprod_congr fun m ↦ ?_
      ring

/-- $q$-series representation for odd square numbers in `TauCeti.qPochhammerInf` form for
$\lVert q \rVert < 1$, obtained by evaluating the degree-$4$ theta identity at $x = \tau$. -/
theorem qSeries_odd_squares_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, q ^ ((2 * k + 1) ^ 2)) =
      q * (TauCeti.qPochhammerInf (q ^ 32) (q ^ 32) *
          TauCeti.qPochhammerInf (-q ^ 24) (q ^ 32)) *
        (TauCeti.qPochhammerInf (-q ^ 8) (q ^ 32) +
          (1 + q ^ 8) * TauCeti.qPochhammerInf (-q ^ 40) (q ^ 32)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hzero : (∑' k : ℤ, (0 : ℂ) ^ ((2 * k + 1) ^ 2)) = 0 :=
      (tsum_congr fun k ↦ zero_zpow _ (pow_ne_zero 2 (by omega))).trans tsum_zero
    rw [hzero, zero_mul, zero_mul]
  obtain ⟨τ, hτ, hτ_exp⟩ := exists_tau_of_norm_lt_one hq0 hq (k := 1) one_pos
  have hτ_eq : Complex.exp (Real.pi * Complex.I * τ) = q := by simpa using hτ_exp
  have hsplit := theta_four_mul_add_thetaChar_half_zero τ hτ
  have hτ16 : 0 < (16 * τ).im := im_mul_pos (by norm_num : (0 : ℝ) < 16) hτ
  have ht1 := theta_eq_qPochhammerInf (4 * τ) hτ16
  have ht2 := thetaChar_half_zero_eq_qPochhammerInf (4 * τ) hτ16
  have hq16 : Complex.exp (Real.pi * Complex.I * (16 * τ)) = q ^ 16 := by
    rw [← hτ_eq, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hq16_14 : Complex.exp (Real.pi * Complex.I * (16 * τ) / 4) = q ^ 4 := by
    rw [← hτ_eq, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hexp8p : Complex.exp (2 * Real.pi * Complex.I * (4 * τ)) = q ^ 8 := by
    rw [← hτ_eq, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hexp8m : Complex.exp (-2 * Real.pi * Complex.I * (4 * τ)) = (q ^ 8)⁻¹ := by
    rw [← hexp8p, ← Complex.exp_neg]
    congr 1
    ring
  have hcos : 2 * q ^ 4 * Complex.cos (Real.pi * (4 * τ)) = 1 + q ^ 8 := by
    rw [Complex.cos]
    have he1 : Complex.exp (Real.pi * (4 * τ) * Complex.I) = q ^ 4 := by
      rw [← hτ_eq, ← Complex.exp_nat_mul]
      congr 1
      ring
    have he2 : Complex.exp (-(Real.pi * (4 * τ)) * Complex.I) = (q ^ 4)⁻¹ := by
      rw [← he1, ← Complex.exp_neg]
      congr 1
      ring
    rw [he1, he2]
    field_simp [hq0]
    ring
  have ht3 : q * theta (2 * τ) (4 * τ) = ∑' k : ℤ, q ^ ((2 * k + 1) ^ 2) := by
    rw [theta_def, thetaChar_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [genThetaCharTerm_def, add_zero, mul_one, pow_two]
    rw [← hτ_eq, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only at ht1 ht2
  rw [hq16, hexp8p, hexp8m,
    show (q ^ 16) ^ 2 = q ^ 32 by ring,
    show -(q ^ 16) * q ^ 8 = -q ^ 24 by ring,
    show -(q ^ 16) * (q ^ 8)⁻¹ = -q ^ 8 by field_simp [hq0]] at ht1
  rw [hq16, hq16_14, hexp8p, hexp8m, hcos,
    show (q ^ 16) ^ 2 = q ^ 32 by ring,
    show -(q ^ 32) * q ^ 8 = -q ^ 40 by ring,
    show -(q ^ 32) * (q ^ 8)⁻¹ = -q ^ 24 by field_simp [hq0]] at ht2
  rw [ht1, ht2] at hsplit
  rw [← ht3, ← hsplit]
  ring

/-- $q$-series representation for odd square numbers in powers advancing by $32$ for
$\lVert q \rVert < 1$. -/
theorem qSeries_odd_squares {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, q ^ ((2 * k + 1) ^ 2)) =
      q * (∏' k : ℕ, (1 - q ^ (32 * k + 32)) * (1 + q ^ (32 * k + 24))) *
        ((∏' k : ℕ, (1 + q ^ (32 * k + 8))) +
          (1 + q ^ 8) * (∏' k : ℕ, (1 + q ^ (32 * k + 40)))) := by
  have hq32 : ‖q ^ 32‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  rw [qSeries_odd_squares_qPochhammerInf hq,
    qPochhammerInf_mul_two_eq_tprod hq32,
    QSeries.qPochhammerInf_eq_tprod (-q ^ 8) hq32,
    QSeries.qPochhammerInf_eq_tprod (-q ^ 40) hq32]
  congr 1
  · congr 1
    refine tprod_congr fun k ↦ ?_
    ring
  · congr 1
    · refine tprod_congr fun k ↦ ?_
      ring
    · congr 1
      refine tprod_congr fun k ↦ ?_
      ring

private lemma theta_zero_half_tau_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q12 := Complex.exp (Real.pi * Complex.I * τ / 2)
    theta 0 (τ / 2) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) ^ 2 +
          2 * q12 * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 4) ^ 2) := by
  dsimp only
  set q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  set q12 : ℂ := Complex.exp (Real.pi * Complex.I * τ / 2)
  have hτh : 0 < (τ / 2).im := by simpa using im_div_pos hτ two_pos
  have hq12 : ‖q12‖ < 1 := by
    simpa [q12, mul_div_assoc] using norm_exp_pi_I_mul_lt_one hτh
  have hsq : q12 ^ 2 = q := by
    dsimp only [q12, q]
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have ht : theta 0 (τ / 2) = ∑' m : ℤ, q12 ^ (m ^ 2) := by
    rw [theta_def, thetaChar_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [genThetaCharTerm_def, add_zero, mul_zero, pow_two]
    dsimp only [q12]
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [ht, qSeries_squares_qPochhammerInf hq12,
    show q12 ^ 8 = q ^ 4 by rw [show q12 ^ 8 = (q12 ^ 2) ^ 4 by ring, hsq],
    show q12 ^ 4 = q ^ 2 by rw [show q12 ^ 4 = (q12 ^ 2) ^ 2 by ring, hsq]]

private lemma theta_zero_quarter_tau_eq_qPochhammerInf {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q14 := Complex.exp (Real.pi * Complex.I * τ / 4)
    theta 0 (τ / 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 +
          2 * q14 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2) := by
  dsimp only
  set q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  set q14 : ℂ := Complex.exp (Real.pi * Complex.I * τ / 4)
  have hτq : 0 < (τ / 4).im := by simpa using im_div_pos hτ (by norm_num : (0 : ℝ) < 4)
  have hq14 : ‖q14‖ < 1 := by
    simpa [q14, mul_div_assoc] using norm_exp_pi_I_mul_lt_one hτq
  have h4 : q14 ^ 4 = q := by
    dsimp only [q14, q]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ht : theta 0 (τ / 4) = ∑' m : ℤ, q14 ^ (m ^ 2) := by
    rw [theta_def, thetaChar_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [genThetaCharTerm_def, add_zero, mul_zero, pow_two]
    dsimp only [q14]
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [ht, qSeries_squares_qPochhammerInf hq14,
    show q14 ^ 8 = q ^ 2 by rw [show q14 ^ 8 = (q14 ^ 4) ^ 2 by ring, h4], h4]

private lemma exists_tau_of_pow_eight {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    ∃ τ : ℂ, 0 < τ.im ∧
      Complex.exp (Real.pi * Complex.I * τ / 8) = r ∧
      Complex.exp (Real.pi * Complex.I * τ / 4) = r ^ 2 ∧
      Complex.exp (Real.pi * Complex.I * τ / 2) = r ^ 4 ∧
      Complex.exp (Real.pi * Complex.I * τ) = r ^ 8 := by
  obtain ⟨τ', hτ', hτ'_exp⟩ := exists_tau_of_norm_lt_one hr0 hr (k := 1) one_pos
  simp only [Nat.cast_one, one_mul] at hτ'_exp
  refine ⟨8 * τ', im_mul_pos (by norm_num : (0 : ℝ) < 8) hτ', ?_, ?_, ?_, ?_⟩
  · simpa [show Real.pi * Complex.I * (8 * τ') / 8 = Real.pi * Complex.I * τ' by ring]
      using hτ'_exp
  · rw [show Real.pi * Complex.I * (8 * τ') / 4 = ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * τ')
      by push_cast; ring, Complex.exp_nat_mul, hτ'_exp]
  · rw [show Real.pi * Complex.I * (8 * τ') / 2 = ((4 : ℕ) : ℂ) * (Real.pi * Complex.I * τ')
      by push_cast; ring, Complex.exp_nat_mul, hτ'_exp]
  · rw [show Real.pi * Complex.I * (8 * τ') = ((8 : ℕ) : ℂ) * (Real.pi * Complex.I * τ')
      by push_cast; ring, Complex.exp_nat_mul, hτ'_exp]

/-- Nonvanishing of the denominator appearing in the triangular-number $q$-identity on the upper
half-plane $\mathrm{Im}\,\tau > 0$. -/
theorem qSeries_triangular_denom_ne_zero_theta {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q18 := Complex.exp (Real.pi * Complex.I * τ / 8)
    let q12 := Complex.exp (Real.pi * Complex.I * τ / 2)
    4 * q18 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) ^ 2 +
        2 * q12 * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 4) ^ 2) ≠ 0 := by
  dsimp only
  have hθ := theta_zero_ne_zero (by simpa using im_div_pos hτ two_pos : 0 < (τ / 2).im)
  rw [theta_zero_half_tau_eq_qPochhammerInf hτ] at hθ
  have hq18 : Complex.exp (Real.pi * Complex.I * τ / 8) ≠ 0 := Complex.exp_ne_zero _
  rw [mul_assoc (4 * Complex.exp (Real.pi * Complex.I * τ / 8))]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hq18) hθ

/-- Denominator-cleared triangular-number $q$-identity on the upper half-plane
$\mathrm{Im}\,\tau > 0$, derived from `landen_n4` at $x = 0$. -/
theorem qSeries_triangular_mul_denom_theta {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q18 := Complex.exp (Real.pi * Complex.I * τ / 8)
    let q14 := Complex.exp (Real.pi * Complex.I * τ / 4)
    let q12 := Complex.exp (Real.pi * Complex.I * τ / 2)
    4 * q18 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) ^ 2 +
          2 * q12 * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 4) ^ 2) *
        (∑' m : ℤ, q ^ (m * (2 * m + 1))) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
          (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 +
            2 * q14 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2) ^ 2 -
        TauCeti.qPochhammerInf q14 q14 ^ 2 * TauCeti.qPochhammerInf q18 q14 ^ 4 := by
  dsimp only
  have hτ8 : 0 < (τ / 8).im := by simpa using im_div_pos hτ (by norm_num : (0 : ℝ) < 8)
  have hτ4 : 0 < (τ / 4).im := by simpa using im_div_pos hτ (by norm_num : (0 : ℝ) < 4)
  have hldn := landen_n4 0 hτ8
  rw [mul_zero, show 8 * (τ / 8) = τ by ring] at hldn
  have hsum := theta_eq_theta_four_add_half_zero 0 hτ4
  rw [mul_zero, show 4 * (τ / 4) = τ by ring] at hsum
  have hodd : thetaChar (1 / 4) 0 0 τ + thetaChar (3 / 4) 0 0 τ =
      2 * thetaChar (1 / 4) 0 0 τ := by
    rw [thetaChar_quarter_zero_zero_eq_three_quarter]
    ring
  rw [← hsum, hodd, show (2 * thetaChar (1 / 4) 0 0 τ) ^ 2 = 4 * thetaChar (1 / 4) 0 0 τ ^ 2
    by ring, thetaChar_quarter_zero_sq hτ, thetaChar_quarter_zero_double_tau τ] at hldn
  have hcz := thetaChar_zero_half_eq_qPochhammerInf 0 hτ8
  dsimp only at hcz
  have hq18_sq :
      Complex.exp (Real.pi * Complex.I * (τ / 8)) ^ 2 =
        Complex.exp (Real.pi * Complex.I * τ / 4) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have hq18_eq :
      Complex.exp (Real.pi * Complex.I * (τ / 8)) =
        Complex.exp (Real.pi * Complex.I * τ / 8) := by
    congr 1
    ring
  have hneg0 : -2 * Real.pi * Complex.I * (0 : ℂ) = 0 := by ring
  rw [mul_zero, hneg0, Complex.exp_zero, mul_one, hq18_sq, hq18_eq] at hcz
  rw [theta_zero_quarter_tau_eq_qPochhammerInf hτ, theta_zero_half_tau_eq_qPochhammerInf hτ,
    hcz] at hldn
  linear_combination -hldn

/-- Triangular-number $q$-identity on the upper half-plane $\mathrm{Im}\,\tau > 0$ with
$q = e^{\pi i \tau}$, $q^{1/8} = e^{\pi i \tau / 8}$, $q^{1/4} = e^{\pi i \tau / 4}$, and
$q^{1/2} = e^{\pi i \tau / 2}$. -/
theorem qSeries_triangular_theta {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ)
    let q18 := Complex.exp (Real.pi * Complex.I * τ / 8)
    let q14 := Complex.exp (Real.pi * Complex.I * τ / 4)
    let q12 := Complex.exp (Real.pi * Complex.I * τ / 2)
    (∑' m : ℤ, q ^ (m * (2 * m + 1))) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
          (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 +
            2 * q14 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2) ^ 2 -
        TauCeti.qPochhammerInf q14 q14 ^ 2 * TauCeti.qPochhammerInf q18 q14 ^ 4) /
        (4 * q18 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
          (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) ^ 2 +
            2 * q12 * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 4) ^ 2)) := by
  exact eq_div_of_mul_eq (qSeries_triangular_denom_ne_zero_theta hτ)
    (by rw [mul_comm]; exact qSeries_triangular_mul_denom_theta hτ)

/-- Nonvanishing of the denominator in the triangular-number $q$-identity for $q = r^8$ with
$r \ne 0$ and $\lVert r \rVert < 1$. -/
theorem qSeries_triangular_denom_ne_zero {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    let q := r ^ 8
    4 * r * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) ^ 2 +
        2 * r ^ 4 * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 4) ^ 2) ≠ 0 := by
  dsimp only
  obtain ⟨τ, hτ, hr18, _, hr12, hq⟩ := exists_tau_of_pow_eight hr0 hr
  have h := qSeries_triangular_denom_ne_zero_theta hτ
  dsimp only at h
  rwa [hr18, hr12, hq] at h

/-- Triangular-number $q$-identity for $q = r^8$ with $r \ne 0$ and $\lVert r \rVert < 1$
(where $r$, $r^2$, $r^4$ represent $q^{1/8}$, $q^{1/4}$, $q^{1/2}$ without branch-cut
ambiguity). -/
theorem qSeries_triangular_of_pow_eight {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    let q := r ^ 8
    (∑' m : ℤ, q ^ (m * (2 * m + 1))) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
          (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 +
            2 * r ^ 2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2) ^ 2 -
        TauCeti.qPochhammerInf (r ^ 2) (r ^ 2) ^ 2 *
          TauCeti.qPochhammerInf r (r ^ 2) ^ 4) /
        (4 * r * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
          (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) ^ 2 +
            2 * r ^ 4 * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 4) ^ 2)) := by
  dsimp only
  obtain ⟨τ, hτ, hr18, hr14, hr12, hq⟩ := exists_tau_of_pow_eight hr0 hr
  have h := qSeries_triangular_theta hτ
  dsimp only at h
  rwa [hr18, hr14, hr12, hq] at h

end Papers.arxiv_2312_05844

end
