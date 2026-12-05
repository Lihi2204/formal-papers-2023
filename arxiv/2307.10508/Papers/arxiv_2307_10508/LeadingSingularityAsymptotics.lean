module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10508.TransasymptoticInversion

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Leading $\pm\sqrt{8\mu\mathrm{i}M\pi}$ Asymptotics and Erratum (`arXiv:2307.10508`)

Formalizes the leading-order anti-Stokes asymptotics (`\eqref{eq.poleleading}`,
`\eqref{eq.zeroleading}`) and the counterexample for the literal printed formula `\eqref{e:zeroloc}`
in Sections 5.2 and 6.2 (`main.tex` lines 621–678) of Lustri, Aniceto, VandenHeuvel, and McCue
(`arXiv:2307.10508`) under standard Lean axioms.

## Formalization Notes

1. Eq. `(90)` (, `main.tex` line 676): the literal formula prints extra constant
   terms $-6\mu\pi\mathrm{i} + 4\mu\log 2$, which produce a nonzero limiting logarithmic residual
   $\frac{3}{2}\pi\mathrm{i} - \log 2$ in `\eqref{e.logrelbb}`
   (`Papers.arxiv_2307_10508.tendsto_zeroLogResidual_zeroXiSqLiteral`,
   `Papers.arxiv_2307_10508.not_tendsto_zeroLogResidual_zeroXiSqLiteral_zero`). Repaired in
   `Papers.arxiv_2307_10508.zeroXiSqAsymp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Asymptotics Filter Set Topology
open scoped Real

section LeadingSingularityAsymptotics

private lemma norm_one_add_ge {z : ℂ} {c : ℝ} (hz : ‖z‖ ≤ c) : 1 - c ≤ ‖1 + z‖ := by
  have htri := norm_add_le (1 + z) (-z)
  rw [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith

private lemma abs_arg_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    |(1 + z).arg| ≤ (3 / 2 : ℝ) * ‖z‖ := by
  rw [← Complex.log_im]
  exact (Complex.abs_im_le_norm _).trans
    (Complex.norm_log_one_add_half_le_self (hz.trans (by norm_num)))

private lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private lemma real_log_div_le_two_div_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [div_le_div_iff₀ hx hs_pos]; nlinarith [real_log_le_two_sqrt hx, Real.sq_sqrt hx.le]

private lemma norm_log_four_mul_le {μ : ℝ} (hμ : 0 < μ) {r : ℂ} (hr : 2 ≤ ‖r‖) :
    ‖Complex.log (4 * (μ : ℂ) * r)‖ ≤
      (1 + (|Real.log (4 * μ)| + Real.pi) / Real.log 2) * Real.log ‖r‖ := by
  have hr_pos : 0 < ‖r‖ := lt_of_lt_of_le zero_lt_two hr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log ‖r‖ := Real.log_le_log zero_lt_two hr
  have hnorm_eq : ‖4 * (μ : ℂ) * r‖ = 4 * μ * ‖r‖ := by
    rw [norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hμ.le]
  have hre : ‖(Real.log ‖4 * (μ : ℂ) * r‖ : ℂ)‖ ≤ |Real.log (4 * μ)| + Real.log ‖r‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, hnorm_eq, Real.log_mul (by positivity) hr_pos.ne']
    exact (abs_add_le _ _).trans
      (add_le_add le_rfl (abs_of_pos (lt_of_lt_of_le hlog2_pos hlog_ge)).le)
  have him : ‖((4 * (μ : ℂ) * r).arg : ℂ) * Complex.I‖ ≤ Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact Complex.abs_arg_le_pi _
  have hconst : |Real.log (4 * μ)| + Real.pi ≤
      ((|Real.log (4 * μ)| + Real.pi) / Real.log 2) * Real.log ‖r‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have htri := norm_add_le (Real.log ‖4 * (μ : ℂ) * r‖ : ℂ)
    (((4 * (μ : ℂ) * r).arg : ℂ) * Complex.I)
  rw [Complex.log]; linarith

private lemma abs_arg_le_three_pi_div_four_pos {z : ℂ} (him : 0 < z.im) (hre : -z.re ≤ z.im) :
    |z.arg| ≤ 3 * Real.pi / 4 := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at him
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hsin_pos : 0 < Real.sin z.arg := by rw [Complex.sin_arg]; exact div_pos him hnorm
  have harg_pos : 0 < z.arg := by
    by_contra hle; push Not at hle
    have hnn : 0 ≤ Real.sin (-z.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Complex.neg_pi_lt_arg z])
    rw [Real.sin_neg] at hnn; linarith
  rw [abs_of_pos harg_pos]
  by_contra hgt; push Not at hgt
  set θ : ℝ := Real.pi - z.arg
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith [Complex.arg_le_pi z]
  have hθ4 : θ < Real.pi / 4 := by dsimp only [θ]; linarith
  have hcos_pos : 0 < Real.cos (θ + Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at hcos_pos
  have hdiff : 0 < Real.cos θ - Real.sin θ := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos; nlinarith
  have hsin_θ : Real.sin θ = z.im / ‖z‖ := by
    dsimp only [θ]; rw [Real.sin_pi_sub, Complex.sin_arg]
  have hcos_θ : Real.cos θ = -z.re / ‖z‖ := by
    dsimp only [θ]; rw [Real.cos_pi_sub, Complex.cos_arg hz_ne, neg_div]
  rw [hsin_θ, hcos_θ, ← sub_div, div_pos_iff_of_pos_right hnorm] at hdiff
  linarith

private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [sq, ← Complex.cpow_add _ _ hz, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, Complex.cpow_one]

private lemma norm_cpow_half {z : ℂ} (hz : z ≠ 0) : ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  have hsq : ‖(z ^ (1 / 2 : ℂ)) ^ 2‖ = ‖z‖ := congrArg norm (cpow_half_sq hz)
  rw [← hsq, norm_pow, Real.sqrt_sq (norm_nonneg _)]

private lemma cpow_half_re_im_signs {z : ℂ} (hz : z ≠ 0) :
    0 ≤ (z ^ (1 / 2 : ℂ)).re ∧
      ((0 < z.im → 0 ≤ (z ^ (1 / 2 : ℂ)).im) ∧ (z.im < 0 → (z ^ (1 / 2 : ℂ)).im ≤ 0)) := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hform : z ^ (1 / 2 : ℂ) = (Real.exp (Real.log ‖z‖ / 2) : ℂ) *
      ((Real.cos (z.arg / 2) : ℂ) + (Real.sin (z.arg / 2) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hz, Complex.log,
      show ((Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((z.arg / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos (z.arg / 2), ← Complex.ofReal_sin (z.arg / 2)]
  have hexp : 0 < Real.exp (Real.log ‖z‖ / 2) := Real.exp_pos _
  have hre_eq : (z ^ (1 / 2 : ℂ)).re = Real.exp (Real.log ‖z‖ / 2) * Real.cos (z.arg / 2) := by
    rw [hform]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him_eq : (z ^ (1 / 2 : ℂ)).im = Real.exp (Real.log ‖z‖ / 2) * Real.sin (z.arg / 2) := by
    rw [hform]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  refine ⟨by
    rw [hre_eq]
    exact mul_nonneg hexp.le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩), ?_, ?_⟩
  · intro him_pos
    have harg_nn : 0 ≤ z.arg := by
      by_contra hlt; push Not at hlt
      have hnn : 0 ≤ Real.sin (-z.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Complex.neg_pi_lt_arg z])
      rw [Real.sin_neg, Complex.sin_arg] at hnn; linarith [div_pos him_pos hnorm]
    rw [him_eq]
    exact mul_nonneg hexp.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Complex.arg_le_pi z]))
  · intro him_neg
    have harg_np : z.arg ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hnn : 0 ≤ Real.sin z.arg := Real.sin_nonneg_of_nonneg_of_le_pi hgt.le
        (Complex.arg_le_pi z)
      rw [Complex.sin_arg] at hnn; linarith [div_neg_of_neg_of_pos him_neg hnorm]
    rw [him_eq]
    have hsn : 0 ≤ Real.sin (-(z.arg / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Complex.neg_pi_lt_arg z])
    rw [Real.sin_neg] at hsn; exact mul_nonpos_of_nonneg_of_nonpos hexp.le (by linarith)

private lemma norm_cpow_half_sub_mul_I_le {w : ℂ} {y : ℝ} (hy : y ≠ 0)
    (hdiff : ‖w - (y : ℂ) * Complex.I‖ < |y|) :
    ‖w ^ (1 / 2 : ℂ) - ((y : ℂ) * Complex.I) ^ (1 / 2 : ℂ)‖ ≤
      ‖w - (y : ℂ) * Complex.I‖ / Real.sqrt |y| := by
  set w₀ : ℂ := (y : ℂ) * Complex.I
  have hw₀_im : w₀.im = y := by dsimp only [w₀]; simp
  have hw₀_norm : ‖w₀‖ = |y| := by
    dsimp only [w₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hy_abs : 0 < |y| := abs_pos.mpr hy
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (hw₀_norm.symm ▸ hy_abs)
  have him_diff : |w.im - y| < |y| := lt_of_le_of_lt
    (by rw [← hw₀_im, ← Complex.sub_im]; exact Complex.abs_im_le_norm _) hdiff
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_im, zero_sub, abs_neg] at him_diff; exact lt_irrefl _ him_diff
  set s : ℂ := w ^ (1 / 2 : ℂ)
  set s₀ : ℂ := w₀ ^ (1 / 2 : ℂ)
  obtain ⟨hs_re, hs_im_pos, hs_im_neg⟩ := cpow_half_re_im_signs hw_ne
  obtain ⟨hs₀_re, hs₀_im_pos, hs₀_im_neg⟩ := cpow_half_re_im_signs hw₀_ne
  have him_prod : 0 ≤ s.im * s₀.im := by
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hw_neg : w.im < 0 := by
        rw [abs_of_neg hneg] at him_diff; linarith [(abs_lt.mp him_diff).2]
      exact mul_nonneg_of_nonpos_of_nonpos (hs_im_neg hw_neg) (hs₀_im_neg (hw₀_im ▸ hneg))
    · have hw_pos : 0 < w.im := by
        rw [abs_of_pos hpos] at him_diff; linarith [(abs_lt.mp him_diff).1]
      exact mul_nonneg (hs_im_pos hw_pos) (hs₀_im_pos (hw₀_im ▸ hpos))
  have hre_prod : 0 ≤ s.re * s₀.re := mul_nonneg hs_re hs₀_re
  have hsum_sq : ‖s₀‖ ^ 2 ≤ ‖s + s₀‖ ^ 2 := by
    have h1 : ‖s₀‖ ^ 2 = s₀.re ^ 2 + s₀.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖s + s₀‖ ^ 2 = (s.re + s₀.re) ^ 2 + (s.im + s₀.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]; ring
    rw [h1, h2]; nlinarith [sq_nonneg s.re, sq_nonneg s.im]
  have hs₀_le : ‖s₀‖ ≤ ‖s + s₀‖ := by nlinarith [norm_nonneg s₀, norm_nonneg (s + s₀)]
  have hs₀_norm : ‖s₀‖ = Real.sqrt |y| := by dsimp only [s₀]; rw [norm_cpow_half hw₀_ne, hw₀_norm]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hy_abs), ← hs₀_norm]
  calc ‖s - s₀‖ * ‖s₀‖ ≤ ‖s - s₀‖ * ‖s + s₀‖ :=
        mul_le_mul_of_nonneg_left hs₀_le (norm_nonneg _)
    _ = ‖(s - s₀) * (s + s₀)‖ := (norm_mul _ _).symm
    _ = ‖w - w₀‖ := by
        congr 1; rw [show (s - s₀) * (s + s₀) = s ^ 2 - s₀ ^ 2 by ring]
        dsimp only [s, s₀]; rw [cpow_half_sq hw_ne, cpow_half_sq hw₀_ne]

private lemma lineSeq_bounds (c : ℂ) {M : ℤ} (hM : max 1 ((‖c‖ + 2) / Real.pi) ≤ |(M : ℝ)|) :
    let r : ℂ := c + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
    2 ≤ ‖r‖ ∧ Real.pi * |(M : ℝ)| ≤ ‖r‖ ∧ ‖r‖ ≤ 3 * Real.pi * |(M : ℝ)| := by
  intro r
  have hM1 : 1 ≤ |(M : ℝ)| := (le_max_left _ _).trans hM
  have hMc : ‖c‖ + 2 ≤ |(M : ℝ)| * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans hM)
  have hterm : ‖2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi * |(M : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]; ring
  have hup : ‖r‖ ≤ ‖c‖ + 2 * Real.pi * |(M : ℝ)| :=
    (norm_add_le c _).trans_eq (by rw [hterm])
  have hlow : 2 * Real.pi * |(M : ℝ)| - ‖c‖ ≤ ‖r‖ := by
    have htri := norm_add_le r (-c)
    rw [show r + -c = 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I by dsimp only [r]; ring,
      hterm, norm_neg] at htri; linarith
  have hpiM : 0 ≤ Real.pi * |(M : ℝ)| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  exact ⟨by linarith, by linarith [mul_comm |(M : ℝ)| Real.pi], by linarith⟩

private lemma norm_asympMap_sub_leading_le {μ : ℝ} (hμ : 0 < μ) (c a₁ a₂ a₃ : ℂ) {M : ℤ}
    (hM : max 1 ((‖c‖ + 2) / Real.pi) ≤ |(M : ℝ)|) :
    let r : ℂ := c + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
    let g : ℂ := 4 * (μ : ℂ) * r + a₁ * Complex.log (4 * (μ : ℂ) * r) +
      (a₂ * Complex.log (4 * (μ : ℂ) * r) + a₃) / r
    ‖g - ((8 * μ * (M : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I‖ ≤
      ((‖a₁‖ + ‖a₂‖ / 2) * (1 + (|Real.log (4 * μ)| + Real.pi) / Real.log 2)) * Real.log ‖r‖ +
        (4 * μ * ‖c‖ + ‖a₃‖ / 2) := by
  intro r g
  obtain ⟨hr2, _, _⟩ := lineSeq_bounds c hM
  set Lc : ℝ := 1 + (|Real.log (4 * μ)| + Real.pi) / Real.log 2
  have hL : ‖Complex.log (4 * (μ : ℂ) * r)‖ ≤ Lc * Real.log ‖r‖ := norm_log_four_mul_le hμ hr2
  have hdecomp : g - ((8 * μ * (M : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
      4 * (μ : ℂ) * c + a₁ * Complex.log (4 * (μ : ℂ) * r) +
        (a₂ * Complex.log (4 * (μ : ℂ) * r) + a₃) / r := by dsimp only [g, r]; push_cast; ring
  rw [hdecomp]
  have ht1 : ‖4 * (μ : ℂ) * c‖ = 4 * μ * ‖c‖ := by
    rw [norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hμ.le]
  have ht2 : ‖a₁ * Complex.log (4 * (μ : ℂ) * r)‖ ≤ ‖a₁‖ * (Lc * Real.log ‖r‖) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)
  have ha2 : ‖a₂ * Complex.log (4 * (μ : ℂ) * r)‖ ≤ ‖a₂‖ * (Lc * Real.log ‖r‖) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)
  have ht3 : ‖(a₂ * Complex.log (4 * (μ : ℂ) * r) + a₃) / r‖ ≤
      (‖a₂‖ / 2) * (Lc * Real.log ‖r‖) + ‖a₃‖ / 2 := by
    rw [norm_div]
    have hdiv := div_le_div_of_nonneg_left (norm_nonneg (a₂ * Complex.log (4 * (μ : ℂ) * r) + a₃))
      zero_lt_two hr2
    have hsum := (norm_add_le (a₂ * Complex.log (4 * (μ : ℂ) * r)) a₃).trans (add_le_add ha2 le_rfl)
    linarith [show (‖a₂‖ * (Lc * Real.log ‖r‖) + ‖a₃‖) / 2 =
      (‖a₂‖ / 2) * (Lc * Real.log ‖r‖) + ‖a₃‖ / 2 by ring]
  have htri := (norm_add_le (4 * (μ : ℂ) * c + a₁ * Complex.log (4 * (μ : ℂ) * r))
    ((a₂ * Complex.log (4 * (μ : ℂ) * r) + a₃) / r)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  linarith [show (‖a₁‖ + ‖a₂‖ / 2) * Lc * Real.log ‖r‖ =
    ‖a₁‖ * (Lc * Real.log ‖r‖) + (‖a₂‖ / 2) * (Lc * Real.log ‖r‖) by ring]

private lemma tendsto_log_lineSeq_div_sqrt {μ : ℝ} (hμ : 0 < μ) (c : ℂ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) :
    let r : ℤ → ℂ := fun M ↦ c + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
    Tendsto (fun M : ℤ ↦ Real.log ‖r M‖ / Real.sqrt |8 * μ * (M : ℝ) * Real.pi|) F (𝓝 0) := by
  intro r
  set a : ℝ := 8 * μ * Real.pi
  have ha : 0 < a := by dsimp only [a]; positivity
  set K : ℝ := 4 * Real.sqrt (Real.sqrt (3 * Real.pi)) / Real.sqrt a
  have hub : Tendsto (fun M : ℤ ↦ K / Real.sqrt (Real.sqrt |(M : ℝ)|)) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp habs))
  refine squeeze_zero' ?_ ?_ hub
  · filter_upwards [habs.eventually_ge_atTop (max 1 ((‖c‖ + 2) / Real.pi))] with M hM
    obtain ⟨hr2, _, _⟩ := lineSeq_bounds c hM
    exact div_nonneg (Real.log_pos (lt_of_lt_of_le one_lt_two hr2)).le (Real.sqrt_nonneg _)
  · filter_upwards [habs.eventually_ge_atTop (max 1 ((‖c‖ + 2) / Real.pi))] with M hM
    obtain ⟨hr2, _, hrup⟩ := lineSeq_bounds c hM
    have hM_pos : 0 < |(M : ℝ)| := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hM)
    have hr_pos : 0 < ‖r M‖ := lt_of_lt_of_le zero_lt_two hr2
    have hlog4 : Real.log ‖r M‖ ≤ 4 * Real.sqrt (Real.sqrt ‖r M‖) := by
      have hlog2 : Real.log ‖r M‖ = 2 * Real.log (Real.sqrt ‖r M‖) := by
        conv_lhs => rw [← Real.sq_sqrt hr_pos.le, Real.log_pow, Nat.cast_ofNat]
      linarith [real_log_le_two_sqrt (Real.sqrt_pos.mpr hr_pos)]
    have h4_le : Real.sqrt (Real.sqrt ‖r M‖) ≤
        Real.sqrt (Real.sqrt (3 * Real.pi)) * Real.sqrt (Real.sqrt |(M : ℝ)|) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hrup)
    have hden_eq : Real.sqrt |8 * μ * (M : ℝ) * Real.pi| =
        Real.sqrt a * Real.sqrt |(M : ℝ)| := by
      rw [show 8 * μ * (M : ℝ) * Real.pi = a * (M : ℝ) by dsimp only [a]; ring,
        abs_mul, abs_of_pos ha, Real.sqrt_mul ha.le]
    have hnum_le : Real.log ‖r M‖ ≤
        4 * Real.sqrt (Real.sqrt (3 * Real.pi)) * Real.sqrt (Real.sqrt |(M : ℝ)|) := by
      linarith [mul_le_mul_of_nonneg_left h4_le (by norm_num : (0 : ℝ) ≤ 4)]
    rw [hden_eq]
    refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_
    set q : ℝ := Real.sqrt (Real.sqrt |(M : ℝ)|)
    have hq_sq : Real.sqrt |(M : ℝ)| = q ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    have hq_ne : q ≠ 0 := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM_pos)).ne'
    dsimp only [K]; rw [hq_sq]; field_simp [hq_ne, (Real.sqrt_pos.mpr ha).ne']

private lemma tendsto_asympMap_maj_zero {μ : ℝ} (hμ : 0 < μ) (c : ℂ) (C₁ C₂ : ℝ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) :
    let r : ℤ → ℂ := fun M ↦ c + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
    Tendsto (fun M : ℤ ↦ (C₁ * Real.log ‖r M‖ + C₂) / Real.sqrt |8 * μ * (M : ℝ) * Real.pi|)
      F (𝓝 0) := by
  intro r
  have h8 : 0 < 8 * μ * Real.pi := by positivity
  have hy_top : Tendsto (fun M : ℤ ↦ |8 * μ * (M : ℝ) * Real.pi|) F atTop :=
    (habs.const_mul_atTop h8).congr fun M ↦ by
      rw [show 8 * μ * (M : ℝ) * Real.pi = (8 * μ * Real.pi) * (M : ℝ) by ring, abs_mul,
        abs_of_pos h8]
  have h1 := (tendsto_const_nhds (x := C₁)).mul (tendsto_log_lineSeq_div_sqrt hμ c habs)
  have h2 : Tendsto (fun M : ℤ ↦ C₂ / Real.sqrt |8 * μ * (M : ℝ) * Real.pi|) F (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hy_top)
  simpa only [mul_zero, add_zero] using (h1.add h2).congr fun M ↦ by ring

private lemma tendsto_asympMap_sub_leading_aux {μ : ℝ} (hμ : 0 < μ) (c a₁ a₂ a₃ : ℂ)
    {F : Filter ℤ} (sgn : ℂ) (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop)
    (hsgn_norm : ‖sgn‖ = 1)
    (hlead : ∀ᶠ M : ℤ in F, leadingSingularityLoc μ M =
      sgn * (((8 * μ * (M : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ)) :
    let r : ℤ → ℂ := fun M ↦ c + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
    let g : ℤ → ℂ := fun M ↦ 4 * (μ : ℂ) * r M + a₁ * Complex.log (4 * (μ : ℂ) * r M) +
      (a₂ * Complex.log (4 * (μ : ℂ) * r M) + a₃) / r M
    Tendsto (fun M : ℤ ↦ sgn * (g M) ^ (1 / 2 : ℂ) - leadingSingularityLoc μ M) F (𝓝 0) := by
  intro r g
  set C₁ : ℝ := (‖a₁‖ + ‖a₂‖ / 2) * (1 + (|Real.log (4 * μ)| + Real.pi) / Real.log 2)
  set C₂ : ℝ := 4 * μ * ‖c‖ + ‖a₃‖ / 2
  set y : ℤ → ℝ := fun M ↦ 8 * μ * (M : ℝ) * Real.pi
  have h8 : 0 < 8 * μ * Real.pi := by positivity
  have hy_top : Tendsto (fun M : ℤ ↦ |y M|) F atTop :=
    (habs.const_mul_atTop h8).congr fun M ↦ by
      dsimp only [y]; rw [show 8 * μ * (M : ℝ) * Real.pi = (8 * μ * Real.pi) * (M : ℝ) by ring,
        abs_mul, abs_of_pos h8]
  have hmaj := tendsto_asympMap_maj_zero hμ c C₁ C₂ habs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [hlead, habs.eventually_ge_atTop (max 1 ((‖c‖ + 2) / Real.pi)),
    hy_top.eventually_ge_atTop (1 : ℝ), hmaj.eventually (gt_mem_nhds zero_lt_one)] with
    M hMl hMb hy1 hmaj1
  have hy_ne : y M ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hy1)
  have hbd := norm_asympMap_sub_leading_le hμ c a₁ a₂ a₃ hMb
  have hsqrt_le : Real.sqrt |y M| ≤ |y M| := by
    nlinarith [Real.sq_sqrt (abs_nonneg (y M)), Real.sqrt_nonneg |y M|]
  have hlt_y : ‖g M - (y M : ℂ) * Complex.I‖ < |y M| :=
    lt_of_le_of_lt hbd (lt_of_lt_of_le
      ((div_lt_one (Real.sqrt_pos.mpr (abs_pos.mpr hy_ne))).mp hmaj1) hsqrt_le)
  rw [hMl, ← mul_sub, norm_mul, hsgn_norm, one_mul]
  exact (norm_cpow_half_sub_mul_I_le hy_ne hlt_y).trans
    (div_le_div_of_nonneg_right hbd (Real.sqrt_nonneg _))

/-- Negative witness for the un-repaired zero-location formula: substituting `zeroXiSqLiteral`
(with extra offset $-6\mu\pi\mathrm{i} + 4\mu\log 2$) into `zeroLogResidual` along
`zeroParam (exactSigma μ) M` tends to $\frac{3}{2}\pi\mathrm{i} - \log 2$ as $M \to +\infty$. -/
theorem tendsto_zeroLogResidual_zeroXiSqLiteral {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ zeroLogResidual (μ : ℂ) (zeroParam (exactSigma μ) M)
        (zeroXiSqLiteral (μ : ℂ) (zeroParam (exactSigma μ) M)))
      atTop (𝓝 ((3 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I - (Real.log 2 : ℂ))) := by
  set μc : ℂ := (μ : ℂ)
  have hμc : μc ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  set c₀ : ℂ := Complex.log (2 * exactSigma μ) - (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I
  set c_err : ℂ := -6 * μc * (Real.pi : ℂ) * Complex.I + 4 * μc * (Real.log 2 : ℂ)
  set r : ℤ → ℂ := zeroParam (exactSigma μ)
  have hr_eq : ∀ M : ℤ, r M = c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I := fun M ↦ by
    dsimp only [r, c₀]; rw [zeroParam_apply]; ring
  set w : ℤ → ℂ := fun M ↦ zeroXiSqAsymp μc (r M)
  obtain ⟨Cz, Rz, hRz2, hCz0, hres_bd⟩ := exists_norm_zeroLogResidual_le hμ
  have habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop
  have hr_norm_top : Tendsto (fun M : ℤ ↦ ‖r M‖) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro B
    filter_upwards [habs.eventually_ge_atTop
      (max (max 1 ((‖c₀‖ + 2) / Real.pi)) (max B 0 / Real.pi))] with M hM
    obtain ⟨_, hlow, _⟩ := lineSeq_bounds c₀ ((le_max_left _ _).trans hM)
    rw [← hr_eq M] at hlow
    have hB := (div_le_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans hM)
    linarith [le_max_left B 0]
  have hres_zero : Tendsto (fun M : ℤ ↦ zeroLogResidual μc (r M) (w M)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : Tendsto (fun M : ℤ ↦ 2 * Cz / Real.sqrt ‖r M‖) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := 2 * Cz)).div_atTop
        (Real.tendsto_sqrt_atTop.comp hr_norm_top)).congr fun _ ↦ rfl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
    filter_upwards [hr_norm_top.eventually_ge_atTop Rz,
      tendsto_intCast_atTop_atTop.eventually_gt_atTop ((|c₀.re| + |c₀.im| + 1) / Real.pi)] with
      M hMR hMim
    have hr_split : r M = c₀ + ((2 * (M : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      rw [hr_eq M]; push_cast; ring
    have hre_r : (r M).re = c₀.re := by rw [hr_split]; simp
    have him_r : (r M).im = c₀.im + 2 * (M : ℝ) * Real.pi := by rw [hr_split]; simp
    have hMpi : |c₀.re| + |c₀.im| + 1 < (M : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hMim
    have h2Mpi : 2 * (|c₀.re| + |c₀.im| + 1) < 2 * (M : ℝ) * Real.pi := by linarith
    have him_pos : 0 < (r M).im := by
      rw [him_r]; linarith [neg_abs_le c₀.im, abs_nonneg c₀.re, abs_nonneg c₀.im]
    have hre_le : -(r M).re ≤ (r M).im := by
      rw [hre_r, him_r]; linarith [neg_abs_le c₀.re, neg_abs_le c₀.im, abs_nonneg c₀.re,
        abs_nonneg c₀.im]
    have hr_pos : 0 < ‖r M‖ := lt_of_lt_of_le zero_lt_two (hRz2.trans hMR)
    refine (hres_bd (r M) hMR (abs_arg_le_three_pi_div_four_pos him_pos hre_le)).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (real_log_div_le_two_div_sqrt hr_pos) hCz0).trans_eq (by ring)
  set y : ℤ → ℝ := fun M ↦ 8 * μ * (M : ℝ) * Real.pi
  set a₁ : ℂ := -2 * (alphaExp μc - 2) * μc
  set C₁ : ℝ := (‖a₁‖ + ‖(0 : ℂ)‖ / 2) * (1 + (|Real.log (4 * μ)| + Real.pi) / Real.log 2)
  set C₂ : ℝ := 4 * μ * ‖c₀‖ + ‖(0 : ℂ)‖ / 2
  have hy_top : Tendsto (fun M : ℤ ↦ y M) atTop atTop :=
    (tendsto_intCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 8 * μ * Real.pi)).congr
      fun M ↦ by dsimp only [y]; ring
  have hmaj : Tendsto (fun M : ℤ ↦ (C₁ * Real.log ‖r M‖ + C₂) / Real.sqrt |y M|) atTop (𝓝 0) :=
    (tendsto_asympMap_maj_zero hμ c₀ C₁ C₂ habs).congr fun M ↦ by dsimp only; rw [← hr_eq M]
  have hw_quarter : ∀ᶠ M : ℤ in atTop, 0 < y M ∧ ‖w M - (y M : ℂ) * Complex.I‖ ≤ y M / 4 := by
    filter_upwards [eventually_gt_atTop (0 : ℤ),
      habs.eventually_ge_atTop (max 1 ((‖c₀‖ + 2) / Real.pi)),
      hy_top.eventually_ge_atTop (16 : ℝ),
      hmaj.eventually (gt_mem_nhds zero_lt_one)] with M hM_pos hMb hy16 hmaj1
    have hy_pos : 0 < y M := by
      dsimp only [y]; have : (0 : ℝ) < (M : ℝ) := Int.cast_pos.mpr hM_pos; positivity
    have hbd : ‖w M - (y M : ℂ) * Complex.I‖ ≤ C₁ * Real.log ‖r M‖ + C₂ := by
      have hb := norm_asympMap_sub_leading_le hμ c₀ a₁ 0 0 hMb; dsimp only at hb
      rwa [← hr_eq M, show 4 * (μ : ℂ) * r M + a₁ * Complex.log (4 * (μ : ℂ) * r M) +
          ((0 : ℂ) * Complex.log (4 * (μ : ℂ) * r M) + 0) / r M = w M by
        dsimp only [w, a₁, μc]; rw [zeroXiSqAsymp_apply]; ring] at hb
    have h1 := (div_lt_one (Real.sqrt_pos.mpr (abs_pos.mpr hy_pos.ne'))).mp hmaj1
    have hsq4 : Real.sqrt (y M) ≤ y M / 4 := by
      have hs4 : 4 ≤ Real.sqrt (y M) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sq_sqrt hy_pos.le]
    rw [abs_of_pos hy_pos] at h1; exact ⟨hy_pos, hbd.trans (h1.le.trans hsq4)⟩
  have hcerr_norm : Tendsto (fun M : ℤ ↦ ‖c_err / w M‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hw_quarter.mono fun M ⟨hy_pos, hq⟩ ↦ ?_)
      ((tendsto_const_nhds (x := 4 * ‖c_err‖ / 3)).div_atTop hy_top)
    have htri := norm_add_le (w M) (-(w M - (y M : ℂ) * Complex.I))
    rw [show w M + -(w M - (y M : ℂ) * Complex.I) = (y M : ℂ) * Complex.I by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le, Complex.norm_I, mul_one,
      norm_neg] at htri
    have hw_ge : (3 / 4 : ℝ) * y M ≤ ‖w M‖ := by linarith
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hw_ge).trans_eq (by ring)
  have hlog_diff_zero : Tendsto (fun M : ℤ ↦ Complex.log (w M + c_err) - Complex.log (w M))
      atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun M : ℤ ↦ Complex.log (1 + c_err / w M)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hcerr_norm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun M hlt ↦
          Complex.norm_log_one_add_half_le_self hlt.le)
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul hcerr_norm)
    refine hlog1.congr' ?_
    filter_upwards [hw_quarter,
      hcerr_norm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
      M ⟨hy_pos, hq⟩ hcz
    have hcz_le : ‖c_err / w M‖ ≤ 1 / 4 := hcz.le
    have him_w : (3 / 4 : ℝ) * y M ≤ (w M).im := by
      have h1 : |(w M).im - y M| ≤ ‖w M - (y M : ℂ) * Complex.I‖ := by
        simpa only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re] using
          Complex.abs_im_le_norm (w M - (y M : ℂ) * Complex.I)
      linarith [(abs_le.mp (h1.trans hq)).1]
    have hre_w : |(w M).re| ≤ y M / 4 := by
      have h1 : |(w M).re| ≤ ‖w M - (y M : ℂ) * Complex.I‖ := by
        simpa only [Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero] using
          Complex.abs_re_le_norm (w M - (y M : ℂ) * Complex.I)
      exact h1.trans hq
    have hw_im_pos : 0 < (w M).im := lt_of_lt_of_le (by positivity) him_w
    have hw_ne : w M ≠ 0 := fun h0 ↦ by simp [h0] at hw_im_pos
    have hw_arg : |(w M).arg| ≤ 3 * Real.pi / 4 :=
      abs_arg_le_three_pi_div_four_pos hw_im_pos (by linarith [(abs_le.mp hre_w).1])
    have h1z_ne : 1 + c_err / w M ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_one_add_ge hcz_le))
    have h1z_arg : |(1 + c_err / w M).arg| ≤ 3 / 8 :=
      (abs_arg_one_add_le hcz_le).trans (by linarith)
    have hfac : w M + c_err = w M * (1 + c_err / w M) := by field_simp [hw_ne]
    have hlog_mul : Complex.log (w M * (1 + c_err / w M)) =
        Complex.log (w M) + Complex.log (1 + c_err / w M) := by
      rw [Complex.log_mul_eq_add_log_iff hw_ne h1z_ne]; rw [abs_le] at hw_arg h1z_arg
      exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    change Complex.log (1 + c_err / w M) = Complex.log (w M + c_err) - Complex.log (w M)
    rw [hfac, hlog_mul]; ring
  have hid : ∀ M : ℤ, zeroLogResidual μc (r M) (zeroXiSqLiteral μc (r M)) =
      zeroLogResidual μc (r M) (w M) -
        (alphaExp μc - 2) / 2 * (Complex.log (w M + c_err) - Complex.log (w M)) +
        ((3 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I - (Real.log 2 : ℂ)) := fun M ↦ by
    have hlit : zeroXiSqLiteral μc (r M) = w M + c_err := by
      dsimp only [w, c_err]; rw [zeroXiSqLiteral_apply, zeroXiSqAsymp_apply]; ring
    rw [hlit, zeroLogResidual_apply, zeroLogResidual_apply]; dsimp only [c_err]; field_simp [hμc]
    ring
  simp_rw [hid]
  simpa only [mul_zero, sub_zero, zero_add] using
    (hres_zero.sub ((tendsto_const_nhds (x := (alphaExp μc - 2) / 2)).mul hlog_diff_zero)).add
      tendsto_const_nhds

/-- The literal zero-inversion formula `zeroXiSqLiteral` fails to drive `zeroLogResidual` to $0$
as $M \to +\infty$ for any $\mu > 0$. -/
theorem not_tendsto_zeroLogResidual_zeroXiSqLiteral_zero {μ : ℝ} (hμ : 0 < μ) :
    ¬ Tendsto (fun M : ℤ ↦ zeroLogResidual (μ : ℂ) (zeroParam (exactSigma μ) M)
        (zeroXiSqLiteral (μ : ℂ) (zeroParam (exactSigma μ) M))) atTop (𝓝 0) := by
  intro h0
  have him := congrArg Complex.im
    (tendsto_nhds_unique (tendsto_zeroLogResidual_zeroXiSqLiteral hμ) h0)
  rw [Complex.zero_im, Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  simp at him

private lemma tendsto_abs_intCast_atBot : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) atBot atTop :=
  ((tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop).comp
    Filter.tendsto_neg_atBot_atTop).congr fun M ↦ by simp

private lemma eventually_leading_atTop (μ : ℝ) :
    ∀ᶠ M : ℤ in atTop, leadingSingularityLoc μ M =
      (1 : ℂ) * (((8 * μ * (M : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ) := by
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with M hM0
  rw [leadingSingularityLoc_apply]; simp only [hM0, ↓reduceIte]; push_cast; ring_nf

private lemma eventually_leading_atBot (μ : ℝ) :
    ∀ᶠ M : ℤ in atBot, leadingSingularityLoc μ M =
      (-1 : ℂ) * (((8 * μ * (M : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ) := by
  filter_upwards [eventually_lt_atBot (0 : ℤ)] with M hM
  rw [leadingSingularityLoc_apply]; simp only [not_le.mpr hM, ↓reduceIte]; push_cast; ring_nf

/-- **Leading Quadrant-1 pole asymptotic**: `poleXiAsympQ1 μ M - leadingSingularityLoc μ M → 0`
as $M \to +\infty$. -/
theorem tendsto_poleXiAsympQ1_sub_leading {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ poleXiAsympQ1 μ M - leadingSingularityLoc μ M) atTop (𝓝 0) := by
  have h := tendsto_asympMap_sub_leading_aux hμ
    (Complex.log (exactSigma μ) + (Real.pi : ℂ) * Complex.I)
    (-2 * (μ : ℂ) * alphaExp (μ : ℂ)) (alphaExp (μ : ℂ) ^ 2 * (μ : ℂ)) (poleTau1 (μ : ℂ)) 1
    (tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop) norm_one
    (eventually_leading_atTop μ)
  refine h.congr fun M ↦ ?_
  rw [one_mul, poleXiAsympQ1_apply, poleXiSqAsymp_apply, poleParam_apply]; congr 2; ring_nf

/-- **Leading Quadrant-2 pole asymptotic**: `poleXiAsympQ2 μ M - leadingSingularityLoc μ M → 0`
as $M \to -\infty$. -/
theorem tendsto_poleXiAsympQ2_sub_leading {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ poleXiAsympQ2 μ M - leadingSingularityLoc μ M) atBot (𝓝 0) := by
  have h := tendsto_asympMap_sub_leading_aux hμ (Complex.log (exactSigma μ))
    (-2 * (μ : ℂ) * alphaExp (μ : ℂ)) (alphaExp (μ : ℂ) ^ 2 * (μ : ℂ)) (poleTau1 (μ : ℂ)) (-1)
    tendsto_abs_intCast_atBot (by simp) (eventually_leading_atBot μ)
  refine h.congr fun M ↦ ?_
  rw [neg_one_mul, poleXiAsympQ2_apply, poleXiSqAsymp_apply, poleParamQ2_apply]
  congr 3; ring_nf

/-- **Leading Quadrant-1 zero asymptotic**: `zeroXiAsympQ1 μ M - leadingSingularityLoc μ M → 0`
as $M \to +\infty$. -/
theorem tendsto_zeroXiAsympQ1_sub_leading {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ zeroXiAsympQ1 μ M - leadingSingularityLoc μ M) atTop (𝓝 0) := by
  have h := tendsto_asympMap_sub_leading_aux hμ
    (Complex.log (2 * exactSigma μ) - (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I)
    (-2 * (alphaExp (μ : ℂ) - 2) * (μ : ℂ)) 0 0 1
    (tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop) norm_one
    (eventually_leading_atTop μ)
  refine h.congr fun M ↦ ?_
  rw [one_mul, zeroXiAsympQ1_apply, zeroXiSqAsymp_apply, zeroParam_apply]; congr 2; ring_nf

/-- **Leading Quadrant-2 zero asymptotic**: `zeroXiAsympQ2 μ M - leadingSingularityLoc μ M → 0`
as $M \to -\infty$. -/
theorem tendsto_zeroXiAsympQ2_sub_leading {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ zeroXiAsympQ2 μ M - leadingSingularityLoc μ M) atBot (𝓝 0) := by
  have h := tendsto_asympMap_sub_leading_aux hμ
    (Complex.log (2 * exactSigma μ) + (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I)
    (-2 * (alphaExp (μ : ℂ) - 2) * (μ : ℂ)) 0 0 (-1)
    tendsto_abs_intCast_atBot (by simp) (eventually_leading_atBot μ)
  refine h.congr fun M ↦ ?_
  rw [neg_one_mul, zeroXiAsympQ2_apply, zeroXiSqAsymp_apply, zeroParamQ2_apply]
  congr 3; ring_nf

end LeadingSingularityAsymptotics

end Papers.arxiv_2307_10508

end
