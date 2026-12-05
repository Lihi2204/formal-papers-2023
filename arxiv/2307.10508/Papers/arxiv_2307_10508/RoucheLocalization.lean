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

public import Papers.arxiv_2307_10508.LeadingSingularityAsymptotics

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Rouché Pole and Zero Localization (`arXiv:2307.10508`, Sections 5–6)

Formalizes the rigorous Rouché existence, uniqueness, and asymptotic localization of Quadrant-1
($M \to +\infty$) and Quadrant-2 ($M \to -\infty$) simple poles (`exactPoleQ1`, `exactPoleQ2`) and
simple zeros (`exactZeroQ1`, `exactZeroQ2`) of `exactInnerSol μ` within balls of radius
$|M|^{-1}$ around the transasymptotic locations `poleXiAsympQ1`, `poleXiAsympQ2`,
`zeroXiAsympQ1`, and `zeroXiAsympQ2`, together with their limiting behavior relative to
`leadingSingularityLoc` and interlacing difference limits.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Asymptotics Filter Set Topology
open scoped Real

section RoucheLocalization

/-! ### 1. Rouché unique-zero transfer and elementary complex/log/geometry helpers -/

private lemma deriv_mul_sub_self {H : ℂ → ℂ} {c : ℂ} (hH : DifferentiableAt ℂ H c) :
    deriv (fun ξ : ℂ ↦ H ξ * (ξ - c)) c = H c := by
  have hd : HasDerivAt (fun ξ : ℂ ↦ H ξ * (ξ - c)) (deriv H c * (c - c) + H c * 1) c :=
    hH.hasDerivAt.mul ((hasDerivAt_id c).sub_const c)
  simpa only [sub_self, mul_zero, zero_add, mul_one] using hd.deriv

private lemma existsUnique_zero_of_rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hg : AnalyticOnNhd ℂ g Set.univ)
    (hf_zero : ∀ z ∈ Metric.closedBall c R, f z = 0 ↔ z = c)
    (hf_deriv : deriv f c ≠ 0)
    (hg_simple : ∀ z : ℂ, g z = 0 → analyticOrderAt g z = 1)
    (hrouche : ∀ z ∈ Metric.sphere c R, ‖f z - g z‖ < ‖f z‖) :
    ∃! z ∈ Metric.ball c R, g z = 0 := by
  set a : ℂ := c + (R : ℂ)
  have ha_sph : a ∈ Metric.sphere c R := by
    rw [Metric.mem_sphere, dist_eq_norm]
    simp [a, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have ha_cb : a ∈ Metric.closedBall c R := Metric.sphere_subset_closedBall ha_sph
  have ha_ne : a ≠ c := fun h ↦ hR.ne' (Complex.ofReal_eq_zero.mp (add_eq_left.mp h))
  have hfa : f a ≠ 0 := fun h0 ↦ ha_ne ((hf_zero a ha_cb).mp h0)
  have hga : g a ≠ 0 := fun h0 ↦ by
    have hr := hrouche a ha_sph; rw [h0, sub_zero] at hr; exact lt_irrefl _ hr
  obtain ⟨Sf, hSf_mem, hSf_sum⟩ :=
    hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_cb hfa
  have hc_ball : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hc_cb : c ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hc_ball
  have hSf_eq : Sf = {c} := by
    ext z; rw [hSf_mem, Finset.mem_singleton]
    exact ⟨fun ⟨hzb, hfz⟩ ↦ (hf_zero z (Metric.ball_subset_closedBall hzb)).mp hfz,
      fun hz ↦ by rw [hz]; exact ⟨hc_ball, (hf_zero c hc_cb).mpr rfl⟩⟩
  have hord_f : analyticOrderAt f c = 1 := by
    rw [← Nat.cast_one, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hf c hc_cb)]
    refine ⟨fun k hk ↦ ?_, by simpa using hf_deriv⟩
    obtain rfl := Nat.lt_one_iff.mp hk
    simpa using (hf_zero c hc_cb).mpr rfl
  have hcnt_f : (∑ᶠ z ∈ Metric.ball c R, analyticOrderNatAt f z) = 1 := by
    rw [hSf_sum, hSf_eq, Finset.sum_singleton, analyticOrderNatAt, hord_f]; rfl
  have hcnt_g : (∑ᶠ z ∈ Metric.ball c R, analyticOrderNatAt g z) = 1 :=
    (TauCeti.rouche hf (hg.mono (Set.subset_univ _)) hrouche).symm.trans hcnt_f
  obtain ⟨Sg, hSg_mem, hSg_sum⟩ :=
    (hg.mono (Set.subset_univ _)).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_cb hga
  have hcard : Sg.card = 1 := by
    have hsum1 : (∑ z ∈ Sg, analyticOrderNatAt g z) = Sg.card := by
      calc ∑ z ∈ Sg, analyticOrderNatAt g z
          = ∑ z ∈ Sg, 1 := Finset.sum_congr rfl fun z hz ↦ by
            rw [analyticOrderNatAt, hg_simple z ((hSg_mem z).mp hz).2]; rfl
        _ = Sg.card := by simp
    linarith [hcnt_g, hSg_sum]
  obtain ⟨z₀, hSg_eq⟩ := Finset.card_eq_one.mp hcard
  exact ⟨z₀, (hSg_mem z₀).mp (by simp [hSg_eq]),
    fun y hy ↦ by simpa [hSg_eq] using (hSg_mem y).mpr hy⟩

private lemma norm_one_add_ge {z : ℂ} {c : ℝ} (hz : ‖z‖ ≤ c) : 1 - c ≤ ‖1 + z‖ := by
  have htri := norm_add_le (1 + z) (-z)
  rw [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith

private lemma abs_arg_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    |(1 + z).arg| ≤ (3 / 2 : ℝ) * ‖z‖ := by
  rw [← Complex.log_im]
  exact (Complex.abs_im_le_norm _).trans
    (Complex.norm_log_one_add_half_le_self (hz.trans (by norm_num)))

private lemma real_log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow, Nat.cast_ofNat]
  have h2 : Real.log (Real.sqrt x) = 2 * Real.log (Real.sqrt (Real.sqrt x)) := by
    conv_lhs => rw [← Real.sq_sqrt hs_pos.le, Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs_pos)]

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
  rw [hsin_θ, hcos_θ, ← sub_div, div_pos_iff_of_pos_right hnorm] at hdiff; linarith

private lemma lineSeq_bounds_and_arg (c : ℂ) {M : ℤ}
    (hM : max 1 ((‖c‖ + |c.re| + |c.im| + 2) / Real.pi) ≤ |(M : ℝ)|) :
    let r : ℂ := c + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
    2 ≤ ‖r‖ ∧ Real.pi * |(M : ℝ)| ≤ ‖r‖ ∧ ‖r‖ ≤ 3 * Real.pi * |(M : ℝ)| ∧
      |r.arg| ≤ 3 * Real.pi / 4 := by
  intro r
  have hMc : ‖c‖ + |c.re| + |c.im| + 2 ≤ |(M : ℝ)| * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans hM)
  have hterm : ‖2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi * |(M : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]; ring
  have hup : ‖r‖ ≤ ‖c‖ + 2 * Real.pi * |(M : ℝ)| := (norm_add_le c _).trans_eq (by rw [hterm])
  have hlow : 2 * Real.pi * |(M : ℝ)| - ‖c‖ ≤ ‖r‖ := by
    have htri := norm_add_le r (-c)
    rw [show r + -c = 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I by dsimp only [r]; ring,
      hterm, norm_neg] at htri; linarith
  have hr_split : r = c + ((2 * (M : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    dsimp only [r]; push_cast; ring
  have hr_re : r.re = c.re := by rw [hr_split]; simp
  have hr_im : r.im = c.im + 2 * (M : ℝ) * Real.pi := by rw [hr_split]; simp
  have him_gt : |r.re| + 1 < |r.im| := by
    have h1 : 2 * |(M : ℝ)| * Real.pi - |c.im| ≤ |r.im| := by
      rw [hr_im]
      have htri := abs_add_le (c.im + 2 * (M : ℝ) * Real.pi) (-c.im)
      rw [show c.im + 2 * (M : ℝ) * Real.pi + -c.im = 2 * (M : ℝ) * Real.pi by ring,
        abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos] at htri; linarith
    rw [hr_re]; linarith [norm_nonneg c, abs_nonneg c.re, abs_nonneg c.im]
  have harg : |r.arg| ≤ 3 * Real.pi / 4 := by
    rcases lt_trichotomy r.im 0 with him_neg | him_zero | him_pos
    · have him_gt' : |r.re| + 1 < -r.im := by rw [abs_of_neg him_neg] at him_gt; exact him_gt
      have hc_arg := abs_arg_le_three_pi_div_four_pos
        (show 0 < (starRingEnd ℂ r).im by simp [him_neg])
        (by simp only [Complex.conj_re, Complex.conj_im]; linarith [neg_le_abs r.re])
      have hpi : r.arg ≠ Real.pi := fun h ↦ by
        have := (Complex.arg_eq_pi_iff.mp h).2; linarith
      rw [Complex.arg_conj, ite_eq_right_iff.mpr (fun h ↦ absurd h hpi), abs_neg] at hc_arg
      exact hc_arg
    · exfalso; rw [him_zero, abs_zero] at him_gt; linarith [abs_nonneg r.re]
    · exact abs_arg_le_three_pi_div_four_pos him_pos
        (by rw [abs_of_pos him_pos] at him_gt; linarith [neg_le_abs r.re])
  refine ⟨?_, ?_, ?_, harg⟩ <;> linarith [abs_nonneg c.re, abs_nonneg c.im]

private lemma norm_leadingSingularityLoc {μ : ℝ} (hμ : 0 < μ) {M : ℤ} (hM : M ≠ 0) :
    ‖leadingSingularityLoc μ M‖ = Real.sqrt (8 * μ * |(M : ℝ)| * Real.pi) := by
  set w : ℂ := 8 * (μ : ℂ) * Complex.I * (M : ℂ) * (Real.pi : ℂ)
  have hw_norm : ‖w‖ = 8 * μ * |(M : ℝ)| * Real.pi := by
    dsimp only [w]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hμ.le, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hw_ne : w ≠ 0 := by
    rw [← norm_pos_iff, hw_norm]
    have hM_pos : 0 < |(M : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hM)
    positivity
  have hsq : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
    have hpow : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
      rw [sq, ← Complex.cpow_add _ _ hw_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, Complex.cpow_one]
    have h1 := congrArg norm hpow; rw [norm_pow] at h1; rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hsgn : ‖if 0 ≤ M then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
  rw [leadingSingularityLoc_apply, norm_mul, hsgn, one_mul]; exact hsq.trans (by rw [hw_norm])

private lemma re_im_leadingSingularityLoc {μ : ℝ} (hμ : 0 < μ) {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) {M : ℤ} (hMsgn : 0 < sgn * (M : ℝ)) :
    let s : ℝ := Real.sqrt (8 * μ * |(M : ℝ)| * Real.pi)
    (leadingSingularityLoc μ M).re = sgn * (s * (Real.sqrt 2 / 2)) ∧
      (leadingSingularityLoc μ M).im = s * (Real.sqrt 2 / 2) := by
  intro s
  have hM_ne : M ≠ 0 := fun h0 ↦ by simp [h0] at hMsgn
  have hnorm : ‖leadingSingularityLoc μ M‖ = s := norm_leadingSingularityLoc hμ hM_ne
  have hpol := Complex.norm_mul_exp_arg_mul_I (leadingSingularityLoc μ M)
  rcases hsgn with rfl | rfl
  · rw [one_mul] at hMsgn
    rw [hnorm, arg_leadingSingularityLoc_pos hμ (Int.cast_pos.mp hMsgn),
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four] at hpol
    refine ⟨?_, ?_⟩
    · simpa [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] using (congrArg Complex.re hpol).symm
    · simpa [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] using (congrArg Complex.im hpol).symm
  · rw [neg_one_mul, neg_pos] at hMsgn
    rw [hnorm, arg_leadingSingularityLoc_neg hμ (Int.cast_lt_zero.mp hMsgn), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four] at hpol
    refine ⟨?_, ?_⟩
    · simpa [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] using (congrArg Complex.re hpol).symm
    · simpa [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] using (congrArg Complex.im hpol).symm

/-! ### 2. Disk containment and branch-cut-free logarithmic differences -/

private lemma arg_mem_Q1_of_re_im_pos {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi / 2 := by
  have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him.le
  have hne0 : z.arg ≠ 0 := fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0).2
  have habs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  exact ⟨lt_of_le_of_ne hnn hne0.symm, (abs_lt.mp habs).2⟩

private lemma arg_mem_Q2_of_re_neg_im_pos {z : ℂ} (hre : z.re < 0) (him : 0 < z.im) :
    Real.pi / 2 < z.arg ∧ z.arg < Real.pi := by
  have hle : ¬ (z.arg ≤ Real.pi / 2) := by
    rw [Complex.arg_le_pi_div_two_iff]; push Not; exact ⟨hre, him.le⟩
  exact ⟨lt_of_not_ge hle, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

private lemma log_sq_eq_of_Q1 {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    Complex.log (z ^ 2) = 2 * Complex.log z := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at him
  obtain ⟨h0, hpi2⟩ := arg_mem_Q1_of_re_im_pos hre him
  rw [sq, (Complex.log_mul_eq_add_log_iff hz_ne hz_ne).mpr ⟨by linarith [Real.pi_pos],
    by linarith⟩, two_mul]

private lemma log_sq_eq_of_Q2 {z : ℂ} (hre : z.re < 0) (him : 0 < z.im) :
    Complex.log (z ^ 2) = 2 * Complex.log z - 2 * (Real.pi : ℂ) * Complex.I := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at him
  obtain ⟨hpi2, hpi⟩ := arg_mem_Q2_of_re_neg_im_pos hre him
  have hneg_arg : (-z).arg = z.arg - Real.pi := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
  have hlog_neg : Complex.log (-z) = Complex.log z - (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hneg_arg]
  have hsq : Complex.log ((-z) * (-z)) = Complex.log (-z) + Complex.log (-z) := by
    rw [Complex.log_mul_eq_add_log_iff (neg_ne_zero.mpr hz_ne) (neg_ne_zero.mpr hz_ne), hneg_arg]
    exact ⟨by linarith, by linarith⟩
  rw [show z ^ 2 = (-z) * (-z) by ring, hsq, hlog_neg]; ring

private lemma log_sq_sub_log_sq_eq {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {ξ ξ₀ : ℂ}
    (him : 0 < ξ.im) (hre : 0 < sgn * ξ.re) (him₀ : 0 < ξ₀.im) (hre₀ : 0 < sgn * ξ₀.re)
    (hcone₀ : ‖ξ₀‖ / 2 ≤ ξ₀.im) (hclose : ‖ξ - ξ₀‖ ≤ ‖ξ₀‖ / 8) :
    Complex.log (ξ ^ 2) - Complex.log (ξ₀ ^ 2) = 2 * Complex.log (1 + (ξ - ξ₀) / ξ₀) ∧
      ‖Complex.log (ξ ^ 2) - Complex.log (ξ₀ ^ 2)‖ ≤ 3 * ‖ξ - ξ₀‖ / ‖ξ₀‖ := by
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by simp [h0] at him₀
  have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀_ne
  set δ : ℂ := (ξ - ξ₀) / ξ₀
  have hδ_le : ‖δ‖ ≤ 1 / 8 := by dsimp only [δ]; rw [norm_div, div_le_iff₀ hξ₀_pos]; linarith
  have h1δ_ne : 1 + δ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_one_add_ge hδ_le))
  have h1δ_arg : |(1 + δ).arg| ≤ 3 / 16 :=
    (abs_arg_one_add_le (hδ_le.trans (by norm_num))).trans (by linarith)
  have harg_sum : ξ₀.arg + (1 + δ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [abs_le] at h1δ_arg
    rcases hsgn with rfl | rfl
    · rw [one_mul] at hre₀
      obtain ⟨h0, hpi2⟩ := arg_mem_Q1_of_re_im_pos hre₀ him₀
      exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    · obtain ⟨hpi2, _⟩ := arg_mem_Q2_of_re_neg_im_pos (by linarith) him₀
      set θ : ℝ := Real.pi - ξ₀.arg
      have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith [Complex.arg_le_pi ξ₀]
      have hsin_ge : 1 / 2 ≤ Real.sin θ := by
        dsimp only [θ]; rw [Real.sin_pi_sub, Complex.sin_arg, le_div_iff₀ hξ₀_pos]; linarith
      have hθ_ge : 1 / 2 ≤ θ := hsin_ge.trans (Real.sin_le hθ0)
      exact ⟨by linarith [Real.two_le_pi], by dsimp only [θ] at hθ_ge; linarith⟩
  have hfac : ξ = ξ₀ * (1 + δ) := by dsimp only [δ]; field_simp [hξ₀_ne]; ring
  have hlog_mul : Complex.log ξ = Complex.log ξ₀ + Complex.log (1 + δ) := by
    conv_lhs => rw [hfac]; exact (Complex.log_mul_eq_add_log_iff hξ₀_ne h1δ_ne).mpr harg_sum
  have hdiff : Complex.log (ξ ^ 2) - Complex.log (ξ₀ ^ 2) = 2 * Complex.log (1 + δ) := by
    rcases hsgn with rfl | rfl
    · rw [one_mul] at hre hre₀
      rw [log_sq_eq_of_Q1 hre him, log_sq_eq_of_Q1 hre₀ him₀, hlog_mul]; ring
    · rw [log_sq_eq_of_Q2 (by linarith) him, log_sq_eq_of_Q2 (by linarith) him₀, hlog_mul]; ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff, norm_mul, RCLike.norm_ofNat]
  have hb := Complex.norm_log_one_add_half_le_self (hδ_le.trans (by norm_num))
  dsimp only [δ] at hb; rw [norm_div] at hb
  linarith [show 2 * (3 / 2 * (‖ξ - ξ₀‖ / ‖ξ₀‖)) = 3 * ‖ξ - ξ₀‖ / ‖ξ₀‖ by ring]

private lemma eventually_ball_geometry {μ : ℝ} (hμ : 0 < μ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (hM_sgn : ∀ᶠ M : ℤ in F, 0 < sgn * (M : ℝ))
    (ξ₀ : ℤ → ℂ) (hlead : Tendsto (fun M : ℤ ↦ ξ₀ M - leadingSingularityLoc μ M) F (𝓝 0))
    (B : ℝ) :
    ∀ᶠ M : ℤ in F,
      let R : ℝ := 1 / |(M : ℝ)|
      let s : ℝ := Real.sqrt (8 * μ * |(M : ℝ)| * Real.pi)
      0 < R ∧ R ≤ 1 ∧ 1 ≤ |(M : ℝ)| ∧
        ∀ ξ ∈ Metric.closedBall (ξ₀ M) R,
          0 < ξ.im ∧ 0 < sgn * ξ.re ∧ ‖ξ‖ / 2 ≤ ξ.im ∧ Real.sqrt (2 * μ) ≤ ‖ξ‖ ∧
            B ≤ ‖ξ‖ ∧ s / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * s ∧ ξ ∈ Complex.slitPlane ∧
            ‖Complex.log (ξ ^ 2) - Complex.log (ξ₀ M ^ 2)‖ ≤ 3 * R / ‖ξ₀ M‖ := by
  have hs_top : Tendsto (fun M : ℤ ↦ Real.sqrt (8 * μ * |(M : ℝ)| * Real.pi)) F atTop :=
    Real.tendsto_sqrt_atTop.comp
      (((habs.const_mul_atTop (by positivity : 0 < 8 * μ)).atTop_mul_const Real.pi_pos).congr
        fun M ↦ by ring)
  filter_upwards [hM_sgn, habs.eventually_ge_atTop (1 : ℝ),
    (tendsto_zero_iff_norm_tendsto_zero.mp hlead).eventually (gt_mem_nhds one_pos),
    hs_top.eventually_ge_atTop (max 32 (max (2 * B) (2 * Real.sqrt (2 * μ))))] with
    M hMsgn hM1 hξ₀_lead hs_ge
  intro R s
  have hM_ne : M ≠ 0 := fun h0 ↦ by simp [h0] at hMsgn
  have hR_pos : 0 < R := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hM1)
  have hR_le : R ≤ 1 := div_le_one_of_le₀ hM1 (by positivity)
  have hs32 : 32 ≤ s := (le_max_left _ _).trans hs_ge
  have hs2B : 2 * B ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs_ge)
  have hs2μ : 2 * Real.sqrt (2 * μ) ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hs_ge)
  have h710 : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
    have h14 : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlead_re_im := re_im_leadingSingularityLoc hμ hsgn hMsgn
  have hball_props : ∀ ξ ∈ Metric.closedBall (ξ₀ M) R,
      0 < ξ.im ∧ 0 < sgn * ξ.re ∧ ‖ξ‖ / 2 ≤ ξ.im ∧ Real.sqrt (2 * μ) ≤ ‖ξ‖ ∧
        B ≤ ‖ξ‖ ∧ s / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * s := by
    intro ξ hξ
    have hξ_diff : ‖ξ - ξ₀ M‖ ≤ R := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hξ
    have hξ_lead : ‖ξ - leadingSingularityLoc μ M‖ ≤ 2 := by
      have htri := norm_add_le (ξ - ξ₀ M) (ξ₀ M - leadingSingularityLoc μ M)
      rw [sub_add_sub_cancel] at htri; linarith
    have hlead_norm : ‖leadingSingularityLoc μ M‖ = s := norm_leadingSingularityLoc hμ hM_ne
    have hξ_low : s - 2 ≤ ‖ξ‖ := by
      have htri := norm_add_le ξ (-(ξ - leadingSingularityLoc μ M))
      rw [show ξ + -(ξ - leadingSingularityLoc μ M) = leadingSingularityLoc μ M by ring,
        hlead_norm, norm_neg] at htri; linarith
    have hξ_up : ‖ξ‖ ≤ s + 2 := by
      have htri := norm_add_le (leadingSingularityLoc μ M) (ξ - leadingSingularityLoc μ M)
      rw [add_sub_cancel, hlead_norm] at htri; linarith
    have him_abs : |ξ.im - (leadingSingularityLoc μ M).im| ≤ 2 := by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hξ_lead
    have him_ge : (7 / 10 : ℝ) * s - 2 ≤ ξ.im := by
      have h1 : (7 / 10 : ℝ) * s < (leadingSingularityLoc μ M).im := by
        rw [hlead_re_im.2]; nlinarith
      linarith [(abs_le.mp him_abs).1]
    have hre_abs : |ξ.re - (leadingSingularityLoc μ M).re| ≤ 2 := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hξ_lead
    have hsgn_re : 0 < sgn * ξ.re := by
      have h1 : |sgn * ξ.re - s * (Real.sqrt 2 / 2)| ≤ 2 := by
        rcases hsgn with rfl | rfl
        · simpa only [one_mul, hlead_re_im.1] using hre_abs
        · rw [hlead_re_im.1] at hre_abs
          simpa only [neg_mul, one_mul, show -ξ.re - s * (Real.sqrt 2 / 2) =
            -(ξ.re - -(s * (Real.sqrt 2 / 2))) by ring, abs_neg] using hre_abs
      have h2 : (7 / 10 : ℝ) * s < s * (Real.sqrt 2 / 2) := by nlinarith
      linarith [(abs_le.mp h1).1]
    exact ⟨by linarith, hsgn_re, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hξ₀_mem : ξ₀ M ∈ Metric.closedBall (ξ₀ M) R := Metric.mem_closedBall_self hR_pos.le
  obtain ⟨him₀, hre₀, hcone₀, _, _, hs₀, _⟩ := hball_props (ξ₀ M) hξ₀_mem
  refine ⟨hR_pos, hR_le, hM1, fun ξ hξ ↦ ?_⟩
  obtain ⟨him, hre, hcone, h2μ, hB, hs_low, hs_up⟩ := hball_props ξ hξ
  have hdiff : ‖ξ - ξ₀ M‖ ≤ R := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hξ
  have hclose : ‖ξ - ξ₀ M‖ ≤ ‖ξ₀ M‖ / 8 := hdiff.trans (by linarith)
  obtain ⟨_, hlog_bd⟩ := log_sq_sub_log_sq_eq hsgn him hre him₀ hre₀ hcone₀ hclose
  exact ⟨him, hre, hcone, h2μ, hB, hs_low, hs_up,
    Complex.mem_slitPlane_iff.mpr (Or.inr him.ne'),
    hlog_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by norm_num))
      (norm_nonneg _))⟩

/-! ### 3. Shared sphere estimates and Rouché uniqueness proofs for poles and zeros -/

private lemma abs_int_eq_q4 {M : ℤ} (hM1 : 1 ≤ |(M : ℝ)|) :
    let q : ℝ := Real.sqrt (Real.sqrt |(M : ℝ)|)
    1 ≤ q ∧ 0 < q ∧ |(M : ℝ)| = q ^ 4 ∧ 1 / |(M : ℝ)| ≤ 1 / q ^ 3 := by
  intro q
  have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hM1)
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq4 : |(M : ℝ)| = q ^ 4 := by
    have hs : Real.sqrt |(M : ℝ)| = q ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    calc |(M : ℝ)| = (Real.sqrt |(M : ℝ)|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ = (q ^ 2) ^ 2 := by rw [hs]
      _ = q ^ 4 := by ring
  refine ⟨hq1, hq_pos, hq4, ?_⟩
  rw [hq4]; exact div_le_div_of_nonneg_left zero_le_one (pow_pos hq_pos 3)
    (pow_le_pow_right₀ hq1 (by norm_num))

private lemma sqrt_eight_mul_pi_eq {μ : ℝ} (hμ : 0 < μ) (q : ℝ) :
    Real.sqrt (8 * μ * q ^ 4 * Real.pi) = Real.sqrt (8 * μ * Real.pi) * q ^ 2 := by
  rw [show 8 * μ * q ^ 4 * Real.pi = (Real.sqrt (8 * μ * Real.pi) * q ^ 2) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring, Real.sqrt_sq (by positivity)]

private lemma norm_xi_sq_ge {μ a8 q norm_ξ : ℝ} (hμ : 0 < μ)
    (ha8 : a8 = Real.sqrt (8 * μ * Real.pi)) (hlow : a8 * q ^ 2 / 2 ≤ norm_ξ) :
    2 * μ * Real.pi * q ^ 4 ≤ norm_ξ ^ 2 := by
  have ha8_nn : 0 ≤ a8 := ha8 ▸ Real.sqrt_nonneg _
  have ha8_sq : a8 ^ 2 = 8 * μ * Real.pi := by rw [ha8, Real.sq_sqrt (by positivity)]
  calc 2 * μ * Real.pi * q ^ 4 = a8 ^ 2 / 4 * q ^ 4 := by rw [ha8_sq]; ring
    _ = (a8 * q ^ 2 / 2) ^ 2 := by ring
    _ ≤ norm_ξ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2

private lemma rpow_neg_two_le_div_q3 {μ C a8 q r : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C) (hq1 : 1 ≤ q)
    (ha8 : a8 = Real.sqrt (8 * μ * Real.pi)) (hlow : a8 * q ^ 2 / 2 ≤ r) (hr0 : 0 ≤ r) :
    C * r ^ (-2 : ℝ) ≤ (C / (2 * μ * Real.pi)) / q ^ 3 := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  rw [Real.rpow_neg hr0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv]
  have hsq : 2 * μ * Real.pi * q ^ 4 ≤ r ^ 2 := norm_xi_sq_ge hμ ha8 hlow
  have h1 : C / r ^ 2 ≤ (C / (2 * μ * Real.pi)) / q ^ 4 := by
    rw [show (C / (2 * μ * Real.pi)) / q ^ 4 = C / (2 * μ * Real.pi * q ^ 4) by ring]
    exact div_le_div_of_nonneg_left hC (by positivity) hsq
  exact h1.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hq_pos 3)
    (pow_le_pow_right₀ hq1 (by norm_num)))

private lemma norm_lin_term_bounds {μ a8 q : ℝ} {ξ ξ₀ : ℂ} (hμ : 0 < μ) (hq1 : 1 ≤ q)
    (hlow₀ : a8 * q ^ 2 / 2 ≤ ‖ξ₀‖) (hup₀ : ‖ξ₀‖ ≤ 2 * (a8 * q ^ 2))
    (hsph : ‖ξ - ξ₀‖ = 1 / q ^ 4) :
    (a8 / (4 * μ)) / q ^ 2 ≤ ‖(ξ₀ / (2 * (μ : ℂ))) * (ξ - ξ₀)‖ ∧
      ‖(ξ₀ / (2 * (μ : ℂ))) * (ξ - ξ₀)‖ ≤ (a8 / μ) / q ^ 2 := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  rw [norm_mul, norm_div, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hμ.le, hsph]
  refine ⟨?_, ?_⟩
  · calc (a8 / (4 * μ)) / q ^ 2 = (a8 * q ^ 2 / 2) / (2 * μ) * (1 / q ^ 4) := by
          field_simp [hq_pos.ne', hμ.ne']; ring
      _ ≤ ‖ξ₀‖ / (2 * μ) * (1 / q ^ 4) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlow₀ (by positivity))
            (by positivity)
  · calc ‖ξ₀‖ / (2 * μ) * (1 / q ^ 4) ≤ (2 * (a8 * q ^ 2)) / (2 * μ) * (1 / q ^ 4) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hup₀ (by positivity))
            (by positivity)
      _ = (a8 / μ) / q ^ 2 := by field_simp [hq_pos.ne', hμ.ne']

private lemma norm_exp_sub_one_sub_id_le_q3 {L w : ℂ} {K_rem a8 μ q : ℝ} (hμ : 0 < μ)
    (ha8 : 0 < a8) (hKrem : 0 ≤ K_rem) (hq1 : 1 ≤ q) (hKq : a8 / μ + K_rem < q)
    (hLrem : ‖L + w‖ ≤ K_rem / q ^ 3) (hw : ‖w‖ ≤ (a8 / μ) / q ^ 2) :
    ‖Complex.exp L - 1 - L‖ ≤ (a8 / μ + K_rem) ^ 2 / q ^ 3 ∧ ‖Complex.exp L‖ ≤ 3 := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  set K_L : ℝ := a8 / μ + K_rem
  have hK_L0 : 0 ≤ K_L := by dsimp only [K_L]; positivity
  have hL_bd : ‖L‖ ≤ K_L / q ^ 2 := by
    have htri := norm_add_le (L + w) (-w)
    rw [add_neg_cancel_right, norm_neg] at htri
    have hrem_q2 : K_rem / q ^ 3 ≤ K_rem / q ^ 2 :=
      div_le_div_of_nonneg_left hKrem (pow_pos hq_pos 2) (pow_le_pow_right₀ hq1 (by norm_num))
    exact htri.trans ((add_le_add (hLrem.trans hrem_q2) hw).trans_eq (by dsimp only [K_L]; ring))
  have hL_one : ‖L‖ ≤ 1 := hL_bd.trans (by rw [div_le_one (pow_pos hq_pos 2)]; nlinarith)
  have hexp_sub : ‖Complex.exp L - 1 - L‖ ≤ K_L ^ 2 / q ^ 3 := by
    refine (Complex.norm_exp_sub_one_sub_id_le hL_one).trans ?_
    have hsq : ‖L‖ ^ 2 ≤ K_L ^ 2 / q ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hL_bd 2).trans_eq (by ring)
    exact hsq.trans (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hq_pos 3)
      (pow_le_pow_right₀ hq1 (by norm_num)))
  have hexp_le : ‖Complex.exp L‖ ≤ 3 := by
    have h1 := norm_add_le (Complex.exp L - 1 - L) (1 + L)
    rw [show Complex.exp L - 1 - L + (1 + L) = Complex.exp L by ring] at h1
    have hsq1 : K_L ^ 2 / q ^ 3 ≤ 1 := by
      rw [div_le_one (pow_pos hq_pos 3)]
      have hq23 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ hq1 (by norm_num)
      have hK2 : K_L ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hK_L0 hKq.le 2
      linarith
    linarith [norm_add_le (1 : ℂ) L, (norm_one : ‖(1 : ℂ)‖ = 1)]
  exact ⟨hexp_sub, hexp_le⟩

private lemma div_q3_lt_div_q2 {K c q : ℝ} (hc : 0 < c) (hq : 0 < q) (hKq : K / c < q) :
    K / q ^ 3 < c / q ^ 2 := by
  rw [div_lt_div_iff₀ (pow_pos hq 3) (pow_pos hq 2)]
  have h1 : K < q * c := (div_lt_iff₀ hc).mp hKq
  exact (mul_lt_mul_of_pos_right h1 (pow_pos hq 2)).trans_eq (by ring)

private lemma ball_log_and_quad_rem_le {c ξ ξ₀ : ℂ} {μ q : ℝ} (hμ : 0 < μ) (hq1 : 1 ≤ q)
    (hξ₀ : 1 ≤ ‖ξ₀‖) (hdist : ‖ξ - ξ₀‖ ≤ 1 / q ^ 4)
    (hlog : ‖Complex.log (ξ ^ 2) - Complex.log (ξ₀ ^ 2)‖ ≤ 3 * (1 / q ^ 4) / ‖ξ₀‖) :
    ‖c * (Complex.log (ξ ^ 2) - Complex.log (ξ₀ ^ 2))‖ ≤ (3 * ‖c‖) / q ^ 3 ∧
      ‖(ξ - ξ₀) ^ 2 / (4 * (μ : ℂ))‖ ≤ (1 / (4 * μ)) / q ^ 3 := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq4_q3 : 1 / q ^ 4 ≤ 1 / q ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hq_pos 3) (pow_le_pow_right₀ hq1 (by norm_num))
  refine ⟨?_, ?_⟩
  · rw [norm_mul]
    have h3R : 3 * (1 / q ^ 4) / ‖ξ₀‖ ≤ 3 / q ^ 3 :=
      (div_le_self (by positivity) hξ₀).trans
        ((mul_le_mul_of_nonneg_left hq4_q3 (by norm_num)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left (hlog.trans h3R) (norm_nonneg _)).trans_eq (by ring)
  · rw [norm_div, norm_pow, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hμ.le]
    have hsq : ‖ξ - ξ₀‖ ^ 2 ≤ 1 / q ^ 4 := by
      calc ‖ξ - ξ₀‖ ^ 2 ≤ (1 / q ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
        _ = (1 / q ^ 4) * (1 / q ^ 4) := sq _
        _ ≤ (1 / q ^ 4) * 1 := mul_le_mul_of_nonneg_left
            (div_le_one_of_le₀ (one_le_pow₀ hq1) (by positivity)) (by positivity)
        _ = 1 / q ^ 4 := mul_one _
    exact (div_le_div_of_nonneg_right (hsq.trans hq4_q3) (by positivity)).trans_eq (by ring)

private lemma existsUnique_exactInnerDenom_eq_zero_aux {μ : ℝ} (hμ : 0 < μ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (hM_sgn : ∀ᶠ M : ℤ in F, 0 < sgn * (M : ℝ))
    (c₀ : ℂ) (ξ₀ : ℤ → ℂ)
    (hξ₀_sq : ∀ M : ℤ, ξ₀ M ≠ 0 →
      ξ₀ M ^ 2 = poleXiSqAsymp (μ : ℂ) (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I))
    (hlead : Tendsto (fun M : ℤ ↦ ξ₀ M - leadingSingularityLoc μ M) F (𝓝 0))
    (ψ : ℝ) (τeff : ℂ → ℂ)
    (hstokes : ∃ C ≥ 0, ∀ r : ℝ, Real.sqrt (2 * μ) ≤ r → ∀ ξ : ℂ, ‖ξ‖ = r →
      (0 < ξ.im ∧ 0 < sgn * ξ.re) →
      ExactInnerStokesAt μ 1 C r ξ (exactInnerBaseHol μ ψ ξ) (τeff ξ))
    (hphase : ∀ ξ : ℂ, (0 < ξ.im ∧ 0 < sgn * ξ.re) → ξ ≠ 0 →
      1 - poleTau1 (μ : ℂ) / ξ ^ 2 ≠ 0 → ∀ M : ℤ,
      τeff ξ = -(1 - poleTau1 (μ : ℂ) / ξ ^ 2) *
        Complex.exp (poleLogResidual (μ : ℂ) (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I)
          (ξ ^ 2))) :
    ∀ᶠ M : ℤ in F, ∃! ξ ∈ Metric.ball (ξ₀ M) (1 / |(M : ℝ)|), exactInnerDenom μ ξ = 0 := by
  set μc : ℂ := (μ : ℂ); set α : ℂ := alphaExp μc; set τ₁ : ℂ := poleTau1 μc
  have hμc : μc ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  obtain ⟨Cp, Rp, hRp2, hCp0, hres_bd⟩ := exists_norm_poleLogResidual_le hμ
  obtain ⟨Cst, hCst0, hstokes⟩ := hstokes
  set a8 : ℝ := Real.sqrt (8 * μ * Real.pi)
  have ha8_pos : 0 < a8 := by dsimp only [a8]; positivity
  set B : ℝ := max 1 (Real.sqrt (2 * ‖τ₁‖ + 1))
  have hgeom := eventually_ball_geometry hμ habs sgn hsgn hM_sgn ξ₀ hlead B
  set r : ℤ → ℂ := fun M ↦ c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
  set K_rem : ℝ := 4 * Cp / Real.pi + 3 * ‖α / 2‖ + 1 / (4 * μ) + 3 * ‖τ₁‖ / (2 * μ * Real.pi)
  set K_L : ℝ := a8 / μ + K_rem
  set K_tot : ℝ := K_L ^ 2 + K_rem + 3 * ‖τ₁‖ / (2 * μ * Real.pi) +
    Cst / (2 * μ * Real.pi) + (9 / 2 : ℝ) * (Cst / (2 * μ * Real.pi))
  set c_main : ℝ := a8 / (4 * μ)
  have hc_main_pos : 0 < c_main := by dsimp only [c_main]; positivity
  have hq_top : Tendsto (fun M : ℤ ↦ Real.sqrt (Real.sqrt |(M : ℝ)|)) F atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp habs)
  have hM_r_thr := habs.eventually_ge_atTop
    (max (max 1 ((‖c₀‖ + |c₀.re| + |c₀.im| + 2) / Real.pi)) (Rp / Real.pi))
  filter_upwards [hgeom, hM_r_thr, hq_top.eventually_gt_atTop (max K_L (K_tot / c_main))] with
    M ⟨hR_pos, _, hM1, hball⟩ hMr_ge hq_gt
  set R : ℝ := 1 / |(M : ℝ)|; set q : ℝ := Real.sqrt (Real.sqrt |(M : ℝ)|)
  obtain ⟨hq1, hq_pos, hM_eq_q4, hq4_q3⟩ := abs_int_eq_q4 hM1
  have hR_eq : R = 1 / q ^ 4 := by dsimp only [R]; rw [hM_eq_q4]
  have hs_eq : Real.sqrt (8 * μ * |(M : ℝ)| * Real.pi) = a8 * q ^ 2 := by
    rw [hM_eq_q4]; exact sqrt_eight_mul_pi_eq hμ q
  obtain ⟨hr2, hr_low, _, hr_arg⟩ := lineSeq_bounds_and_arg c₀ ((le_max_left _ _).trans hMr_ge)
  have hr_Rp : Rp ≤ ‖r M‖ :=
    ((div_le_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans hMr_ge)).trans (by linarith)
  have hξ₀_mem : ξ₀ M ∈ Metric.closedBall (ξ₀ M) R := Metric.mem_closedBall_self hR_pos.le
  obtain ⟨_, _, _, _, hB₀, hs_low₀, hs_up₀, hslit₀, _⟩ := hball (ξ₀ M) hξ₀_mem
  have hξ₀_1 : 1 ≤ ‖ξ₀ M‖ := (le_max_left _ _).trans hB₀
  have hξ₀_ne : ξ₀ M ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hξ₀_1)
  have hw₀_eq : ξ₀ M ^ 2 = poleXiSqAsymp μc (r M) := hξ₀_sq M hξ₀_ne
  set L₀ : ℂ := poleLogResidual μc (r M) (ξ₀ M ^ 2)
  have hL₀_bd : ‖L₀‖ ≤ (4 * Cp / Real.pi) / q ^ 3 := by
    have hb := hres_bd (r M) hr_Rp hr_arg; rw [← hw₀_eq] at hb
    have hr_pos : 0 < ‖r M‖ := lt_of_lt_of_le zero_lt_two hr2
    have hlog_sq : (Real.log ‖r M‖) ^ 2 ≤ 4 * ‖r M‖ := by
      have hlog1 : Real.log ‖r M‖ ≤ 2 * Real.sqrt ‖r M‖ := by
        have h1 : Real.log ‖r M‖ = 2 * Real.log (Real.sqrt ‖r M‖) := by
          conv_lhs => rw [← Real.sq_sqrt hr_pos.le, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr_pos)]
      have hlog0 : 0 ≤ Real.log ‖r M‖ := (Real.log_pos (lt_of_lt_of_le one_lt_two hr2)).le
      have hsq_eq : (2 * Real.sqrt ‖r M‖) ^ 2 = 4 * ‖r M‖ := by
        rw [mul_pow, Real.sq_sqrt hr_pos.le]; ring
      exact (pow_le_pow_left₀ hlog0 hlog1 2).trans_eq hsq_eq
    have hstep1 : Cp * (Real.log ‖r M‖) ^ 2 / ‖r M‖ ^ 2 ≤ 4 * Cp / ‖r M‖ := by
      rw [div_le_div_iff₀ (pow_pos hr_pos 2) hr_pos]
      nlinarith [mul_le_mul_of_nonneg_left hlog_sq hCp0]
    have hstep2 : 4 * Cp / ‖r M‖ ≤ (4 * Cp / Real.pi) / q ^ 4 := by
      rw [← hM_eq_q4, show (4 * Cp / Real.pi) / |(M : ℝ)| = 4 * Cp / (Real.pi * |(M : ℝ)|) by
        ring]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos Real.pi_pos (by linarith)) hr_low
    exact hb.trans (hstep1.trans (hstep2.trans (div_le_div_of_nonneg_left (by positivity)
      (pow_pos hq_pos 3) (pow_le_pow_right₀ hq1 (by norm_num)))))
  have hτ_inv_le : ∀ {ξ : ℂ}, ξ ∈ Metric.closedBall (ξ₀ M) R →
      ‖1 - τ₁ / ξ ^ 2‖ ≤ 3 / 2 ∧ 1 - τ₁ / ξ ^ 2 ≠ 0 ∧
      ‖τ₁ / ξ ^ 2‖ ≤ ‖τ₁‖ / (2 * μ * Real.pi) / q ^ 3 ∧
      ‖Complex.log (1 - τ₁ / ξ ^ 2)‖ ≤ (3 * ‖τ₁‖ / (4 * μ * Real.pi)) / q ^ 3 := by
    intro ξ hξ
    obtain ⟨_, _, _, _, hBξ, hs_lowξ, _, _, _⟩ := hball ξ hξ
    have hsq_B : Real.sqrt (2 * ‖τ₁‖ + 1) ≤ ‖ξ‖ := (le_max_right _ _).trans hBξ
    have hξB2 : 2 * ‖τ₁‖ + 1 ≤ ‖ξ‖ ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_B 2)
    have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hBξ)
    have hnorm_τ_half : ‖τ₁ / ξ ^ 2‖ ≤ 1 / 2 := by
      rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hξ_pos 2)]; linarith
    have h1τ_le : ‖1 - τ₁ / ξ ^ 2‖ ≤ 3 / 2 := by
      rw [sub_eq_add_neg]; exact (norm_add_le 1 _).trans (by rw [norm_one, norm_neg]; linarith)
    have h1τ_ne : 1 - τ₁ / ξ ^ 2 ≠ 0 := by
      rw [sub_eq_add_neg]
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 - 1 / 2)
        (norm_one_add_ge (by rw [norm_neg]; exact hnorm_τ_half)))
    have hsq_ge : 2 * μ * Real.pi * q ^ 4 ≤ ‖ξ‖ ^ 2 :=
      norm_xi_sq_ge hμ rfl (hs_eq ▸ hs_lowξ)
    have hτ_q3 : ‖τ₁ / ξ ^ 2‖ ≤ (‖τ₁‖ / (2 * μ * Real.pi)) / q ^ 3 := by
      rw [norm_div, norm_pow]
      have h2 : ‖τ₁‖ / ‖ξ‖ ^ 2 ≤ (‖τ₁‖ / (2 * μ * Real.pi)) / q ^ 4 := by
        rw [show (‖τ₁‖ / (2 * μ * Real.pi)) / q ^ 4 = ‖τ₁‖ / (2 * μ * Real.pi * q ^ 4) by ring]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsq_ge
      exact h2.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hq_pos 3)
        (pow_le_pow_right₀ hq1 (by norm_num)))
    have hlogτ : ‖Complex.log (1 - τ₁ / ξ ^ 2)‖ ≤ (3 * ‖τ₁‖ / (4 * μ * Real.pi)) / q ^ 3 := by
      rw [sub_eq_add_neg]
      have h1 := Complex.norm_log_one_add_half_le_self (by rw [norm_neg]; exact hnorm_τ_half)
      rw [norm_neg] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hτ_q3 (by norm_num)).trans_eq (by ring))
    exact ⟨h1τ_le, h1τ_ne, hτ_q3, hlogτ⟩
  obtain ⟨_, h1τ₀_ne, _, hlogτ₀⟩ := hτ_inv_le hξ₀_mem
  set H_pole : ℂ → ℂ := fun ξ ↦ exactInnerBaseHol μ ψ ξ * (ξ₀ M / (2 * μc))
  set f_pole : ℂ → ℂ := fun ξ ↦ H_pole ξ * (ξ - ξ₀ M)
  have hf_ana : AnalyticOnNhd ℂ f_pole (Metric.closedBall (ξ₀ M) R) := fun ξ hξ ↦
    (((analyticOnNhd_exactInnerBaseHol μ ψ ξ (hball ξ hξ).2.2.2.2.2.2.2.1).mul
      analyticAt_const).mul (analyticAt_id.sub analyticAt_const))
  have hf_zero : ∀ ξ ∈ Metric.closedBall (ξ₀ M) R, f_pole ξ = 0 ↔ ξ = ξ₀ M := fun ξ hξ ↦ by
    have hξ_ne := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
      ((le_max_left _ _).trans (hball ξ hξ).2.2.2.2.1))
    have hH_ne : H_pole ξ ≠ 0 := mul_ne_zero (exactInnerBaseHol_ne_zero hμ ψ hξ_ne)
      (div_ne_zero hξ₀_ne (mul_ne_zero two_ne_zero hμc))
    simp [f_pole, hH_ne, sub_eq_zero]
  have hf_deriv : deriv f_pole (ξ₀ M) ≠ 0 := by
    have hH_diff : DifferentiableAt ℂ H_pole (ξ₀ M) :=
      ((analyticOnNhd_exactInnerBaseHol μ ψ (ξ₀ M) hslit₀).mul analyticAt_const).differentiableAt
    rw [show f_pole = fun ξ ↦ H_pole ξ * (ξ - ξ₀ M) from rfl, deriv_mul_sub_self hH_diff]
    exact mul_ne_zero (exactInnerBaseHol_ne_zero hμ ψ hξ₀_ne)
      (div_ne_zero hξ₀_ne (mul_ne_zero two_ne_zero hμc))
  refine existsUnique_zero_of_rouche hR_pos hf_ana (analyticOnNhd_exactInnerDenom μ)
    hf_zero hf_deriv (fun z hz ↦ analyticOrderAt_exactInnerDenom_eq_one_of_eq_zero hμ hz)
    fun ξ hξ_sph ↦ ?_
  have hξ_cb : ξ ∈ Metric.closedBall (ξ₀ M) R := Metric.sphere_subset_closedBall hξ_sph
  obtain ⟨him, hre, _, h2μ, hBξ, hs_lowξ, _, _, hlog_bd⟩ := hball ξ hξ_cb
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hBξ))
  obtain ⟨h1τ_le, h1τ_ne, hτ_q3, hlogτ⟩ := hτ_inv_le hξ_cb
  obtain ⟨E_d1, E_d2, _, _, hEd1, hEd2, _, _, hst_den, _⟩ :=
    (exactInnerStokesAt_iff _ _ _ _ _ _ _).mp (hstokes ‖ξ‖ h2μ ξ rfl ⟨him, hre⟩)
  have hphase_ξ := hphase ξ ⟨him, hre⟩ hξ_ne h1τ_ne M
  set L : ℂ := poleLogResidual μc (r M) (ξ ^ 2)
  have hdist : ‖ξ - ξ₀ M‖ ≤ 1 / q ^ 4 := by
    rw [← hR_eq, ← dist_eq_norm]; exact Metric.mem_closedBall.mp hξ_cb
  obtain ⟨hlog_c, hquad⟩ := ball_log_and_quad_rem_le (c := α / 2) hμ hq1 hξ₀_1 hdist
    (hR_eq ▸ hlog_bd)
  have hL_rem : ‖L + (ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)‖ ≤ K_rem / q ^ 3 := by
    have hL_id : L + (ξ₀ M / (2 * μc)) * (ξ - ξ₀ M) =
        L₀ - (α / 2) * (Complex.log (ξ ^ 2) - Complex.log (ξ₀ M ^ 2)) -
          (ξ - ξ₀ M) ^ 2 / (4 * μc) - Complex.log (1 - τ₁ / ξ ^ 2) +
          Complex.log (1 - τ₁ / ξ₀ M ^ 2) := by
      dsimp only [L, L₀]; rw [poleLogResidual_apply, poleLogResidual_apply]
      have hsq_diff : ξ ^ 2 - ξ₀ M ^ 2 = 2 * ξ₀ M * (ξ - ξ₀ M) + (ξ - ξ₀ M) ^ 2 := by ring
      linear_combination -hsq_diff / (4 * μc)
    rw [hL_id]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) hlogτ₀).trans ?_
    refine (add_le_add (add_le_add (norm_sub_le _ _) hlogτ) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_sub_le _ _) hquad) le_rfl) le_rfl).trans ?_
    exact (add_le_add (add_le_add (add_le_add (add_le_add hL₀_bd hlog_c) le_rfl) le_rfl)
      le_rfl).trans_eq (by dsimp only [K_rem, q]; ring)
  have hsph : ‖ξ - ξ₀ M‖ = 1 / q ^ 4 := by
    rw [← hR_eq, ← dist_eq_norm, Metric.mem_sphere.mp hξ_sph]
  obtain ⟨hmain_ge, hlin_bd⟩ := norm_lin_term_bounds hμ hq1 (hs_eq ▸ hs_low₀) (hs_eq ▸ hs_up₀) hsph
  obtain ⟨hexp_sub, hexp_le⟩ := norm_exp_sub_one_sub_id_le_q3 hμ ha8_pos
    (by dsimp only [K_rem]; positivity) hq1 (lt_of_le_of_lt (le_max_left _ _) hq_gt) hL_rem hlin_bd
  have hEd1' := rpow_neg_two_le_div_q3 hμ hCst0 hq1 rfl (hs_eq ▸ hs_lowξ) (norm_nonneg _) |>.trans'
    (by simpa only [Nat.cast_one, mul_one] using hEd1)
  have hEd2' := rpow_neg_two_le_div_q3 hμ hCst0 hq1 rfl (hs_eq ▸ hs_lowξ) (norm_nonneg _) |>.trans'
    (by simpa only [Nat.cast_one, mul_one] using hEd2)
  set err_pole : ℂ := (Complex.exp L - 1 - L) + (L + (ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)) -
    (τ₁ / ξ ^ 2) * Complex.exp L - E_d1 + (1 - τ₁ / ξ ^ 2) * Complex.exp L * E_d2
  have herr_eq : f_pole ξ - exactInnerDenom μ ξ = exactInnerBaseHol μ ψ ξ * err_pole := by
    dsimp only [f_pole, H_pole, err_pole]
    rw [hst_den, Finset.sum_range_one, Finset.sum_range_one, mul_zero, pow_zero, div_one,
      div_one, denomAlgCoeff_zero, denomExpCoeff_zero, hphase_ξ]
    dsimp only [L, τ₁, μc]; ring
  have herr_bd : ‖err_pole‖ ≤ K_tot / q ^ 3 := by
    have hτe : ‖(τ₁ / ξ ^ 2) * Complex.exp L‖ ≤ (3 * ‖τ₁‖ / (2 * μ * Real.pi)) / q ^ 3 := by
      rw [norm_mul]
      exact (mul_le_mul hτ_q3 hexp_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hE2e : ‖(1 - τ₁ / ξ ^ 2) * Complex.exp L * E_d2‖ ≤
        ((9 / 2 : ℝ) * (Cst / (2 * μ * Real.pi))) / q ^ 3 := by
      rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul h1τ_le hexp_le (norm_nonneg _) (by positivity)) hEd2'
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    dsimp only [err_pole]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) hE2e).trans ?_
    refine (add_le_add (add_le_add (norm_sub_le _ _) hEd1') le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) hτe) le_rfl) le_rfl).trans ?_
    exact (add_le_add (add_le_add (add_le_add (add_le_add hexp_sub hL_rem) le_rfl) le_rfl)
      le_rfl).trans_eq (by dsimp only [K_tot, K_L, q]; ring)
  have herr_lt : ‖err_pole‖ < ‖(ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)‖ :=
    lt_of_le_of_lt herr_bd (lt_of_lt_of_le (div_q3_lt_div_q2 hc_main_pos hq_pos
      (lt_of_le_of_lt (le_max_right _ _) hq_gt)) hmain_ge)
  have hf_eq : f_pole ξ = exactInnerBaseHol μ ψ ξ * ((ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)) := by
    dsimp only [f_pole, H_pole]; ring
  rw [herr_eq, norm_mul, hf_eq, norm_mul]
  exact mul_lt_mul_of_pos_left herr_lt (norm_pos_iff.mpr (exactInnerBaseHol_ne_zero hμ ψ hξ_ne))

private lemma existsUnique_exactInnerNum_eq_zero_aux {μ : ℝ} (hμ : 0 < μ) {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (hM_sgn : ∀ᶠ M : ℤ in F, 0 < sgn * (M : ℝ))
    (c₀ : ℂ) (ξ₀ : ℤ → ℂ)
    (hξ₀_sq : ∀ M : ℤ, ξ₀ M ≠ 0 →
      ξ₀ M ^ 2 = zeroXiSqAsymp (μ : ℂ) (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I))
    (hlead : Tendsto (fun M : ℤ ↦ ξ₀ M - leadingSingularityLoc μ M) F (𝓝 0))
    (ψ : ℝ) (τeff : ℂ → ℂ)
    (hstokes : ∃ C ≥ 0, ∀ r : ℝ, Real.sqrt (2 * μ) ≤ r → ∀ ξ : ℂ, ‖ξ‖ = r →
      (0 < ξ.im ∧ 0 < sgn * ξ.re) →
      ExactInnerStokesAt μ 1 C r ξ (exactInnerBaseHol μ ψ ξ) (τeff ξ))
    (hphase : ∀ ξ : ℂ, (0 < ξ.im ∧ 0 < sgn * ξ.re) → ξ ≠ 0 → ∀ M : ℤ,
      ξ ^ 2 * τeff ξ = zeroTau1 *
        Complex.exp (zeroLogResidual (μ : ℂ) (c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I)
          (ξ ^ 2))) :
    ∀ᶠ M : ℤ in F, ∃! ξ ∈ Metric.ball (ξ₀ M) (1 / |(M : ℝ)|), exactInnerNum μ ξ = 0 := by
  set μc : ℂ := (μ : ℂ); set α : ℂ := alphaExp μc
  have hμc : μc ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  obtain ⟨Cz, Rz, hRz2, hCz0, hres_bd⟩ := exists_norm_zeroLogResidual_le hμ
  obtain ⟨Cst, hCst0, hstokes⟩ := hstokes
  set a8 : ℝ := Real.sqrt (8 * μ * Real.pi)
  have ha8_pos : 0 < a8 := by dsimp only [a8]; positivity
  have hgeom := eventually_ball_geometry hμ habs sgn hsgn hM_sgn ξ₀ hlead 1
  set r : ℤ → ℂ := fun M ↦ c₀ + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I
  set C₀ : ℝ := 4 * Cz * Real.sqrt (Real.sqrt (3 * Real.pi)) / Real.pi
  set K_rem : ℝ := C₀ + 3 * ‖(α - 2) / 2‖ + 1 / (4 * μ)
  set K_L : ℝ := a8 / μ + K_rem
  set K_tot : ℝ := K_L ^ 2 + K_rem + Cst / (2 * μ * Real.pi) + 3 * (Cst / (2 * μ * Real.pi))
  set c_main : ℝ := a8 / (4 * μ)
  have hc_main_pos : 0 < c_main := by dsimp only [c_main]; positivity
  have hq_top : Tendsto (fun M : ℤ ↦ Real.sqrt (Real.sqrt |(M : ℝ)|)) F atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp habs)
  have hM_r_thr := habs.eventually_ge_atTop
    (max (max 1 ((‖c₀‖ + |c₀.re| + |c₀.im| + 2) / Real.pi)) (Rz / Real.pi))
  filter_upwards [hgeom, hM_r_thr, hq_top.eventually_gt_atTop (max K_L (K_tot / c_main))] with
    M ⟨hR_pos, _, hM1, hball⟩ hMr_ge hq_gt
  set R : ℝ := 1 / |(M : ℝ)|; set q : ℝ := Real.sqrt (Real.sqrt |(M : ℝ)|)
  obtain ⟨hq1, hq_pos, hM_eq_q4, _⟩ := abs_int_eq_q4 hM1
  have hR_eq : R = 1 / q ^ 4 := by dsimp only [R]; rw [hM_eq_q4]
  have hs_eq : Real.sqrt (8 * μ * |(M : ℝ)| * Real.pi) = a8 * q ^ 2 := by
    rw [hM_eq_q4]; exact sqrt_eight_mul_pi_eq hμ q
  obtain ⟨hr2, hr_low, hr_up, hr_arg⟩ :=
    lineSeq_bounds_and_arg c₀ ((le_max_left _ _).trans hMr_ge)
  have hr_Rz : Rz ≤ ‖r M‖ :=
    ((div_le_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans hMr_ge)).trans (by linarith)
  have hξ₀_mem : ξ₀ M ∈ Metric.closedBall (ξ₀ M) R := Metric.mem_closedBall_self hR_pos.le
  obtain ⟨_, _, _, _, hB₀, hs_low₀, hs_up₀, hslit₀, _⟩ := hball (ξ₀ M) hξ₀_mem
  have hξ₀_ne : ξ₀ M ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hB₀)
  have hw₀_eq : ξ₀ M ^ 2 = zeroXiSqAsymp μc (r M) := hξ₀_sq M hξ₀_ne
  set L₀ : ℂ := zeroLogResidual μc (r M) (ξ₀ M ^ 2)
  have hL₀_bd : ‖L₀‖ ≤ C₀ / q ^ 3 := by
    have hb := hres_bd (r M) hr_Rz hr_arg; rw [← hw₀_eq] at hb
    have hr_pos : 0 < ‖r M‖ := lt_of_lt_of_le zero_lt_two hr2
    have h4_le : Real.sqrt (Real.sqrt ‖r M‖) ≤ Real.sqrt (Real.sqrt (3 * Real.pi)) * q := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hr_up)
    have hlog4 : Real.log ‖r M‖ ≤ 4 * Real.sqrt (Real.sqrt (3 * Real.pi)) * q := by
      linarith [real_log_le_four_sqrt_sqrt hr_pos]
    have hden : Real.pi * q ^ 4 ≤ ‖r M‖ := hr_low.trans_eq' (by rw [hM_eq_q4])
    refine hb.trans ((div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hlog4 hCz0) (by positivity) hden).trans_eq ?_)
    dsimp only [C₀]; field_simp [hq_pos.ne', Real.pi_ne_zero]
  set s2μc : ℂ := (Real.sqrt (2 * μ) : ℂ)
  have hs2μ_pos : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by linarith)
  have hs2μ_ne : s2μc ≠ 0 := Complex.ofReal_ne_zero.mpr hs2μ_pos.ne'
  set H_zero : ℂ → ℂ := fun ξ ↦
    exactInnerBaseHol μ ψ ξ * (2 * s2μc) * (zeroTau1 / ξ) * (-(ξ₀ M / (2 * μc)))
  set f_zero : ℂ → ℂ := fun ξ ↦ H_zero ξ * (ξ - ξ₀ M)
  have hf_ana : AnalyticOnNhd ℂ f_zero (Metric.closedBall (ξ₀ M) R) := fun ξ hξ ↦ by
    have hslit := (hball ξ hξ).2.2.2.2.2.2.2.1
    exact (((((analyticOnNhd_exactInnerBaseHol μ ψ ξ hslit).mul analyticAt_const).mul
      (analyticAt_const.div analyticAt_id (Complex.slitPlane_ne_zero hslit))).mul
      analyticAt_const).mul (analyticAt_id.sub analyticAt_const))
  have hf_zero : ∀ ξ ∈ Metric.closedBall (ξ₀ M) R, f_zero ξ = 0 ↔ ξ = ξ₀ M := fun ξ hξ ↦ by
    have hξ_ne := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hball ξ hξ).2.2.2.2.1)
    have hH_ne : H_zero ξ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (exactInnerBaseHol_ne_zero hμ ψ hξ_ne) (mul_ne_zero two_ne_zero hs2μ_ne))
      (div_ne_zero zeroTau1_ne_zero hξ_ne))
      (neg_ne_zero.mpr (div_ne_zero hξ₀_ne (mul_ne_zero two_ne_zero hμc)))
    simp [f_zero, hH_ne, sub_eq_zero]
  have hf_deriv : deriv f_zero (ξ₀ M) ≠ 0 := by
    have hH_diff : DifferentiableAt ℂ H_zero (ξ₀ M) :=
      ((((analyticOnNhd_exactInnerBaseHol μ ψ (ξ₀ M) hslit₀).mul analyticAt_const).mul
        (analyticAt_const.div analyticAt_id hξ₀_ne)).mul analyticAt_const).differentiableAt
    rw [show f_zero = fun ξ ↦ H_zero ξ * (ξ - ξ₀ M) from rfl, deriv_mul_sub_self hH_diff]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (exactInnerBaseHol_ne_zero hμ ψ hξ₀_ne)
      (mul_ne_zero two_ne_zero hs2μ_ne)) (div_ne_zero zeroTau1_ne_zero hξ₀_ne))
      (neg_ne_zero.mpr (div_ne_zero hξ₀_ne (mul_ne_zero two_ne_zero hμc)))
  refine existsUnique_zero_of_rouche hR_pos hf_ana (analyticOnNhd_exactInnerNum μ)
    hf_zero hf_deriv (fun z hz ↦ analyticOrderAt_exactInnerNum_eq_one_of_eq_zero hμ hz)
    fun ξ hξ_sph ↦ ?_
  have hξ_cb : ξ ∈ Metric.closedBall (ξ₀ M) R := Metric.sphere_subset_closedBall hξ_sph
  obtain ⟨him, hre, _, h2μ, hBξ, hs_lowξ, _, _, hlog_bd⟩ := hball ξ hξ_cb
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hBξ)
  obtain ⟨_, _, E_n1, E_n2, _, _, hEn1, hEn2, _, hst_num⟩ :=
    (exactInnerStokesAt_iff _ _ _ _ _ _ _).mp (hstokes ‖ξ‖ h2μ ξ rfl ⟨him, hre⟩)
  have hphase_ξ := hphase ξ ⟨him, hre⟩ hξ_ne M
  set L : ℂ := zeroLogResidual μc (r M) (ξ ^ 2)
  have hdist : ‖ξ - ξ₀ M‖ ≤ 1 / q ^ 4 := by
    rw [← hR_eq, ← dist_eq_norm]; exact Metric.mem_closedBall.mp hξ_cb
  obtain ⟨hlog_c, hquad⟩ := ball_log_and_quad_rem_le (c := (α - 2) / 2) hμ hq1 hB₀ hdist
    (hR_eq ▸ hlog_bd)
  have hL_rem : ‖L + (ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)‖ ≤ K_rem / q ^ 3 := by
    have hL_id : L + (ξ₀ M / (2 * μc)) * (ξ - ξ₀ M) =
        L₀ - ((α - 2) / 2) * (Complex.log (ξ ^ 2) - Complex.log (ξ₀ M ^ 2)) -
          (ξ - ξ₀ M) ^ 2 / (4 * μc) := by
      dsimp only [L, L₀]; rw [zeroLogResidual_apply, zeroLogResidual_apply]
      have hsq_diff : ξ ^ 2 - ξ₀ M ^ 2 = 2 * ξ₀ M * (ξ - ξ₀ M) + (ξ - ξ₀ M) ^ 2 := by ring
      linear_combination -hsq_diff / (4 * μc)
    rw [hL_id]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hquad)).trans
      ((add_le_add (add_le_add hL₀_bd hlog_c) le_rfl).trans_eq (by dsimp only [K_rem]; ring))
  have hsph : ‖ξ - ξ₀ M‖ = 1 / q ^ 4 := by
    rw [← hR_eq, ← dist_eq_norm, Metric.mem_sphere.mp hξ_sph]
  obtain ⟨hmain_ge, hlin_bd⟩ := norm_lin_term_bounds hμ hq1 (hs_eq ▸ hs_low₀) (hs_eq ▸ hs_up₀) hsph
  obtain ⟨hexp_sub, hexp_le⟩ := norm_exp_sub_one_sub_id_le_q3 hμ ha8_pos
    (by dsimp only [K_rem, C₀]; positivity) hq1 (lt_of_le_of_lt (le_max_left _ _) hq_gt) hL_rem
    hlin_bd
  have hEn1' := rpow_neg_two_le_div_q3 hμ hCst0 hq1 rfl (hs_eq ▸ hs_lowξ) (norm_nonneg _) |>.trans'
    (by simpa only [Nat.cast_one, mul_one] using hEn1)
  have hEn2' := rpow_neg_two_le_div_q3 hμ hCst0 hq1 rfl (hs_eq ▸ hs_lowξ) (norm_nonneg _) |>.trans'
    (by simpa only [Nat.cast_one, mul_one] using hEn2)
  set err_zero : ℂ := -(Complex.exp L - 1 - L) - (L + (ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)) + E_n1 -
    Complex.exp L * E_n2
  have herr_eq : f_zero ξ - exactInnerNum μ ξ =
      exactInnerBaseHol μ ψ ξ * (2 * s2μc) * (zeroTau1 / ξ) * err_zero := by
    have hne2 : 2 * (Real.sqrt (2 * μ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hs2μ_ne
    have hnum_eq : exactInnerNum μ ξ = (2 * s2μc) *
        (exactInnerBaseHol μ ψ ξ * ((-Complex.I / (2 * ξ)) * (1 + E_n1) +
          ξ * τeff ξ * (1 + E_n2))) := by
      rw [Finset.sum_range_one, Finset.sum_range_one, mul_zero, pow_zero, div_one, div_one,
        numAlgCoeff_zero, numExpCoeff_zero] at hst_num
      dsimp only [s2μc]; rw [← hst_num, mul_div_cancel₀ _ hne2]
    have hξτ : ξ * τeff ξ = (zeroTau1 / ξ) * Complex.exp L := by
      rw [div_mul_eq_mul_div, ← hphase_ξ, sq, mul_assoc, mul_div_cancel_left₀ _ hξ_ne]
    have hIτ : -Complex.I / (2 * ξ) = -(zeroTau1 / ξ) := by rw [zeroTau1_def]; ring
    dsimp only [f_zero, H_zero, err_zero]; rw [hnum_eq, hξτ, hIτ]; ring
  have herr_bd : ‖err_zero‖ ≤ K_tot / q ^ 3 := by
    have hE2e : ‖Complex.exp L * E_n2‖ ≤ (3 * (Cst / (2 * μ * Real.pi))) / q ^ 3 := by
      rw [norm_mul]
      exact (mul_le_mul hexp_le hEn2' (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hneg : ‖-(Complex.exp L - 1 - L)‖ ≤ (a8 / μ + K_rem) ^ 2 / q ^ 3 := by
      rw [norm_neg]; exact hexp_sub
    dsimp only [err_zero]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) hE2e).trans ?_
    refine (add_le_add (add_le_add (norm_sub_le _ _) hEn1') le_rfl).trans ?_
    exact (add_le_add (add_le_add (add_le_add hneg hL_rem) le_rfl) le_rfl).trans_eq
      (by dsimp only [K_tot, K_L, q]; ring)
  have herr_lt : ‖err_zero‖ < ‖-(ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)‖ := by
    rw [show -(ξ₀ M / (2 * μc)) * (ξ - ξ₀ M) = -((ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)) by ring, norm_neg]
    exact lt_of_le_of_lt herr_bd (lt_of_lt_of_le (div_q3_lt_div_q2 hc_main_pos hq_pos
      (lt_of_le_of_lt (le_max_right _ _) hq_gt)) hmain_ge)
  have hf_eq : f_zero ξ = exactInnerBaseHol μ ψ ξ * (2 * s2μc) * (zeroTau1 / ξ) *
      (-(ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)) := by
    dsimp only [f_zero, H_zero]; ring
  have hlhs : ‖f_zero ξ - exactInnerNum μ ξ‖ =
      ‖exactInnerBaseHol μ ψ ξ * (2 * s2μc) * (zeroTau1 / ξ)‖ * ‖err_zero‖ := by
    rw [herr_eq, norm_mul]
  have hrhs : ‖f_zero ξ‖ =
      ‖exactInnerBaseHol μ ψ ξ * (2 * s2μc) * (zeroTau1 / ξ)‖ *
        ‖-(ξ₀ M / (2 * μc)) * (ξ - ξ₀ M)‖ := by
    rw [hf_eq, norm_mul]
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_left herr_lt (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero
    (exactInnerBaseHol_ne_zero hμ ψ hξ_ne) (mul_ne_zero two_ne_zero hs2μ_ne))
    (div_ne_zero zeroTau1_ne_zero hξ_ne)))

private lemma tendsto_abs_intCast_atTop : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) atTop atTop :=
  tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop

private lemma tendsto_abs_intCast_atBot : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) atBot atTop :=
  (tendsto_abs_intCast_atTop.comp Filter.tendsto_neg_atBot_atTop).congr fun M ↦ by simp

private lemma stokes_Q1_sector {μ : ℝ} (hμ : 0 < μ) :
    ∃ C ≥ 0, ∀ r : ℝ, Real.sqrt (2 * μ) ≤ r → ∀ ξ : ℂ, ‖ξ‖ = r →
      (0 < ξ.im ∧ 0 < (1 : ℝ) * ξ.re) →
      ExactInnerStokesAt μ 1 C r ξ (exactInnerBaseHol μ (Real.pi / 2) ξ) (exactTau μ ξ) := by
  obtain ⟨C, hC, hst⟩ := exists_exactInner_stokes_upper hμ 1 (by positivity : 0 < Real.pi / 8)
    (by linarith [Real.pi_pos])
  refine ⟨C, hC, fun r hr ξ hξ ⟨him, hre⟩ ↦ ?_⟩
  rw [one_mul] at hre
  obtain ⟨_, _⟩ := arg_mem_Q1_of_re_im_pos hre him
  have hpol : (r : ℂ) * Complex.exp (Complex.I * (ξ.arg : ℂ)) = ξ := by
    rw [← hξ, mul_comm Complex.I (ξ.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]
  simpa only [hpol] using hst r hr ξ.arg ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma stokes_Q2_sector {μ : ℝ} (hμ : 0 < μ) :
    ∃ C ≥ 0, ∀ r : ℝ, Real.sqrt (2 * μ) ≤ r → ∀ ξ : ℂ, ‖ξ‖ = r →
      (0 < ξ.im ∧ 0 < (-1 : ℝ) * ξ.re) →
      ExactInnerStokesAt μ 1 C r ξ (exactInnerBaseHol μ (-(3 * Real.pi / 2)) ξ)
        ((Real.exp (-Real.pi / (2 * μ)) : ℂ) * exactTau μ ξ) := by
  obtain ⟨C, hC, hst⟩ := exists_exactInner_stokes_lower_Q2 hμ 1 (by positivity : 0 < Real.pi / 8)
    (by linarith [Real.pi_pos])
  refine ⟨C, hC, fun r hr ξ hξ ⟨him, hre⟩ ↦ ?_⟩
  obtain ⟨_, hpi⟩ := arg_mem_Q2_of_re_neg_im_pos (by linarith) him
  have hpol : (r : ℂ) * Complex.exp (Complex.I * (ξ.arg : ℂ)) = ξ := by
    rw [← hξ, mul_comm Complex.I (ξ.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]
  simpa only [hpol] using hst r hr ξ.arg ⟨by linarith [Real.pi_pos], hpi.le⟩

/-! ### 4. Public Rouché existence and uniqueness theorems -/

/-- **Quadrant-1 pole localization**: for every $\mu > 0$ and all sufficiently large
$M \to +\infty$, `exactInnerDenom μ` has a unique zero inside
`Metric.ball (poleXiAsympQ1 μ M) (1 / |M|)`. -/
theorem existsUnique_exactInnerDenom_eq_zero_Q1 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      ∃! ξ ∈ Metric.ball (poleXiAsympQ1 μ M) (1 / |(M : ℝ)|), exactInnerDenom μ ξ = 0 := by
  refine existsUnique_exactInnerDenom_eq_zero_aux hμ tendsto_abs_intCast_atTop 1 (Or.inl rfl)
    ((eventually_gt_atTop (0 : ℤ)).mono fun M hM ↦ by rw [one_mul]; exact Int.cast_pos.mpr hM)
    (Complex.log (exactSigma μ) + (Real.pi : ℂ) * Complex.I) (poleXiAsympQ1 μ) ?_
    (tendsto_poleXiAsympQ1_sub_leading hμ) (Real.pi / 2) (exactTau μ) (stokes_Q1_sector hμ) ?_
  · intro M hM
    rw [poleXiAsympQ1_apply, poleParam_apply,
      show Complex.log (exactSigma μ) + (2 * (M : ℂ) + 1) * (Real.pi : ℂ) * Complex.I =
        Complex.log (exactSigma μ) + (Real.pi : ℂ) * Complex.I +
          2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I by ring] at hM ⊢
    set w := poleXiSqAsymp (μ : ℂ) _
    have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hM
    rw [sq, ← Complex.cpow_add _ _ hw, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, Complex.cpow_one]
  · intro ξ ⟨him, hre⟩ hξ_ne h1τ M
    rw [one_mul] at hre
    obtain ⟨_, hpi2⟩ := arg_mem_Q1_of_re_im_pos hre him
    have hpol : (‖ξ‖ : ℂ) * Complex.exp (Complex.I * (ξ.arg : ℂ)) = ξ := by
      rw [mul_comm Complex.I (ξ.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]
    have hphase := exactTau_upper_phase_eq hμ (norm_pos_iff.mpr hξ_ne)
      (by linarith [Real.pi_pos]) hpi2.le
    dsimp only at hphase; rw [hpol] at hphase
    rw [hphase, ← exp_poleLogResidual_Q1 (exactSigma_ne_zero hμ) h1τ M, poleParam_apply]
    congr 3; ring

/-- **Quadrant-2 pole localization**: for every $\mu > 0$ and all sufficiently large
$M \to -\infty$, `exactInnerDenom μ` has a unique zero inside
`Metric.ball (poleXiAsympQ2 μ M) (1 / |M|)`. -/
theorem existsUnique_exactInnerDenom_eq_zero_Q2 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot,
      ∃! ξ ∈ Metric.ball (poleXiAsympQ2 μ M) (1 / |(M : ℝ)|), exactInnerDenom μ ξ = 0 := by
  refine existsUnique_exactInnerDenom_eq_zero_aux hμ tendsto_abs_intCast_atBot (-1) (Or.inr rfl)
    ((eventually_lt_atBot (0 : ℤ)).mono fun M hM ↦ by
      have : (M : ℝ) < 0 := Int.cast_lt_zero.mpr hM; linarith)
    (Complex.log (exactSigma μ)) (poleXiAsympQ2 μ) ?_
    (tendsto_poleXiAsympQ2_sub_leading hμ) (-(3 * Real.pi / 2))
    (fun ξ ↦ (Real.exp (-Real.pi / (2 * μ)) : ℂ) * exactTau μ ξ) (stokes_Q2_sector hμ) ?_
  · intro M hM
    rw [poleXiAsympQ2_apply, poleParamQ2_apply] at hM ⊢
    set w := poleXiSqAsymp (μ : ℂ)
      (Complex.log (exactSigma μ) + 2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I)
    have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hM
    rw [neg_sq, sq, ← Complex.cpow_add _ _ hw, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring,
      Complex.cpow_one]
  · intro ξ ⟨him, hre⟩ hξ_ne h1τ M
    obtain ⟨hpi2, hpi⟩ := arg_mem_Q2_of_re_neg_im_pos (by linarith) him
    have hpol : (‖ξ‖ : ℂ) * Complex.exp (Complex.I * (ξ.arg : ℂ)) = ξ := by
      rw [mul_comm Complex.I (ξ.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]
    have hphase := exactTau_lower_phase_eq hμ (norm_pos_iff.mpr hξ_ne) hpi2 hpi.le
    dsimp only at hphase; rw [hpol] at hphase
    rw [hphase, ← exp_poleLogResidual_Q2 (exactSigma_ne_zero hμ) h1τ M, poleParamQ2_apply]

/-- **Quadrant-1 zero localization**: for every $\mu > 0$ and all sufficiently large
$M \to +\infty$, `exactInnerNum μ` has a unique zero inside
`Metric.ball (zeroXiAsympQ1 μ M) (1 / |M|)`. -/
theorem existsUnique_exactInnerNum_eq_zero_Q1 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      ∃! ξ ∈ Metric.ball (zeroXiAsympQ1 μ M) (1 / |(M : ℝ)|), exactInnerNum μ ξ = 0 := by
  refine existsUnique_exactInnerNum_eq_zero_aux hμ tendsto_abs_intCast_atTop 1 (Or.inl rfl)
    ((eventually_gt_atTop (0 : ℤ)).mono fun M hM ↦ by rw [one_mul]; exact Int.cast_pos.mpr hM)
    (Complex.log (2 * exactSigma μ) - (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I)
    (zeroXiAsympQ1 μ) ?_ (tendsto_zeroXiAsympQ1_sub_leading hμ) (Real.pi / 2) (exactTau μ)
    (stokes_Q1_sector hμ) ?_
  · intro M hM
    rw [zeroXiAsympQ1_apply, zeroParam_apply,
      show Complex.log (2 * exactSigma μ) + (2 * (M : ℂ) - 1 / 2) * (Real.pi : ℂ) * Complex.I =
        Complex.log (2 * exactSigma μ) - (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I +
          2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I by ring] at hM ⊢
    set w := zeroXiSqAsymp (μ : ℂ) _
    have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hM
    rw [sq, ← Complex.cpow_add _ _ hw, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, Complex.cpow_one]
  · intro ξ ⟨him, hre⟩ hξ_ne M
    rw [one_mul] at hre
    obtain ⟨_, hpi2⟩ := arg_mem_Q1_of_re_im_pos hre him
    have hpol : (‖ξ‖ : ℂ) * Complex.exp (Complex.I * (ξ.arg : ℂ)) = ξ := by
      rw [mul_comm Complex.I (ξ.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]
    have hphase := exactTau_upper_phase_eq hμ (norm_pos_iff.mpr hξ_ne)
      (by linarith [Real.pi_pos]) hpi2.le
    dsimp only at hphase; rw [hpol] at hphase
    rw [hphase, ← exp_zeroLogResidual_Q1 (exactSigma_ne_zero hμ) (pow_ne_zero 2 hξ_ne) M,
      zeroParam_apply]
    congr 3; ring

/-- **Quadrant-2 zero localization**: for every $\mu > 0$ and all sufficiently large
$M \to -\infty$, `exactInnerNum μ` has a unique zero inside
`Metric.ball (zeroXiAsympQ2 μ M) (1 / |M|)`. -/
theorem existsUnique_exactInnerNum_eq_zero_Q2 {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot,
      ∃! ξ ∈ Metric.ball (zeroXiAsympQ2 μ M) (1 / |(M : ℝ)|), exactInnerNum μ ξ = 0 := by
  refine existsUnique_exactInnerNum_eq_zero_aux hμ tendsto_abs_intCast_atBot (-1) (Or.inr rfl)
    ((eventually_lt_atBot (0 : ℤ)).mono fun M hM ↦ by
      have : (M : ℝ) < 0 := Int.cast_lt_zero.mpr hM; linarith)
    (Complex.log (2 * exactSigma μ) + (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I)
    (zeroXiAsympQ2 μ) ?_ (tendsto_zeroXiAsympQ2_sub_leading hμ) (-(3 * Real.pi / 2))
    (fun ξ ↦ (Real.exp (-Real.pi / (2 * μ)) : ℂ) * exactTau μ ξ) (stokes_Q2_sector hμ) ?_
  · intro M hM
    rw [zeroXiAsympQ2_apply, zeroParamQ2_apply,
      show Complex.log (2 * exactSigma μ) + (2 * (M : ℂ) + 1 / 2) * (Real.pi : ℂ) * Complex.I =
        Complex.log (2 * exactSigma μ) + (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.I +
          2 * (M : ℂ) * (Real.pi : ℂ) * Complex.I by ring] at hM ⊢
    set w := zeroXiSqAsymp (μ : ℂ) _
    have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hM
    rw [neg_sq, sq, ← Complex.cpow_add _ _ hw, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring,
      Complex.cpow_one]
  · intro ξ ⟨him, hre⟩ hξ_ne M
    obtain ⟨hpi2, hpi⟩ := arg_mem_Q2_of_re_neg_im_pos (by linarith) him
    have hpol : (‖ξ‖ : ℂ) * Complex.exp (Complex.I * (ξ.arg : ℂ)) = ξ := by
      rw [mul_comm Complex.I (ξ.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]
    have hphase := exactTau_lower_phase_eq hμ (norm_pos_iff.mpr hξ_ne) hpi2 hpi.le
    dsimp only at hphase; rw [hpol] at hphase
    rw [hphase, ← exp_zeroLogResidual_Q2 (exactSigma_ne_zero hμ) (pow_ne_zero 2 hξ_ne) M,
      zeroParamQ2_apply]
    congr 3; ring

/-! ### 5. Canonical pole and zero selectors, uniqueness, and asymptotic limits -/

/-- Canonical Quadrant-1 exact pole $\xi_{\mathrm{p},1}^{\mathrm{ex}}(M)$ of `exactInnerSol μ`
inside `Metric.ball (poleXiAsympQ1 μ M) (1 / |M|)`. -/
def exactPoleQ1 (μ : ℝ) (M : ℤ) : ℂ :=
  @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ1 μ M) (1 / |(M : ℝ)|),
      exactInnerDenom μ ξ = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ poleXiAsympQ1 μ M)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactPoleQ1`. -/
theorem exactPoleQ1_def (μ : ℝ) : exactPoleQ1 μ = fun M : ℤ ↦
    @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ1 μ M) (1 / |(M : ℝ)|),
        exactInnerDenom μ ξ = 0)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ poleXiAsympQ1 μ M) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactPoleQ1`. -/
@[simp, grind =] theorem exactPoleQ1_apply (μ : ℝ) (M : ℤ) : exactPoleQ1 μ M =
    @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ1 μ M) (1 / |(M : ℝ)|),
        exactInnerDenom μ ξ = 0)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ poleXiAsympQ1 μ M) := by
  rfl

/-- Canonical Quadrant-2 exact pole $\xi_{\mathrm{p},2}^{\mathrm{ex}}(M)$ of `exactInnerSol μ`
inside `Metric.ball (poleXiAsympQ2 μ M) (1 / |M|)`. -/
def exactPoleQ2 (μ : ℝ) (M : ℤ) : ℂ :=
  @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ2 μ M) (1 / |(M : ℝ)|),
      exactInnerDenom μ ξ = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ poleXiAsympQ2 μ M)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactPoleQ2`. -/
theorem exactPoleQ2_def (μ : ℝ) : exactPoleQ2 μ = fun M : ℤ ↦
    @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ2 μ M) (1 / |(M : ℝ)|),
        exactInnerDenom μ ξ = 0)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ poleXiAsympQ2 μ M) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactPoleQ2`. -/
@[simp, grind =] theorem exactPoleQ2_apply (μ : ℝ) (M : ℤ) : exactPoleQ2 μ M =
    @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ2 μ M) (1 / |(M : ℝ)|),
        exactInnerDenom μ ξ = 0)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ poleXiAsympQ2 μ M) := by
  rfl

/-- Canonical Quadrant-1 exact zero $\xi_{\mathrm{z},1}^{\mathrm{ex}}(M)$ of `exactInnerSol μ`
inside `Metric.ball (zeroXiAsympQ1 μ M) (1 / |M|)`. -/
def exactZeroQ1 (μ : ℝ) (M : ℤ) : ℂ :=
  @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ1 μ M) (1 / |(M : ℝ)|),
      exactInnerNum μ ξ = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ zeroXiAsympQ1 μ M)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactZeroQ1`. -/
theorem exactZeroQ1_def (μ : ℝ) : exactZeroQ1 μ = fun M : ℤ ↦
    @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ1 μ M) (1 / |(M : ℝ)|),
        exactInnerNum μ ξ = 0)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ zeroXiAsympQ1 μ M) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactZeroQ1`. -/
@[simp, grind =] theorem exactZeroQ1_apply (μ : ℝ) (M : ℤ) : exactZeroQ1 μ M =
    @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ1 μ M) (1 / |(M : ℝ)|),
        exactInnerNum μ ξ = 0)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ zeroXiAsympQ1 μ M) := by
  rfl

/-- Canonical Quadrant-2 exact zero $\xi_{\mathrm{z},2}^{\mathrm{ex}}(M)$ of `exactInnerSol μ`
inside `Metric.ball (zeroXiAsympQ2 μ M) (1 / |M|)`. -/
def exactZeroQ2 (μ : ℝ) (M : ℤ) : ℂ :=
  @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ2 μ M) (1 / |(M : ℝ)|),
      exactInnerNum μ ξ = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ zeroXiAsympQ2 μ M)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.exactZeroQ2`. -/
theorem exactZeroQ2_def (μ : ℝ) : exactZeroQ2 μ = fun M : ℤ ↦
    @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ2 μ M) (1 / |(M : ℝ)|),
        exactInnerNum μ ξ = 0)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ zeroXiAsympQ2 μ M) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.exactZeroQ2`. -/
@[simp, grind =] theorem exactZeroQ2_apply (μ : ℝ) (M : ℤ) : exactZeroQ2 μ M =
    @dite ℂ (0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ2 μ M) (1 / |(M : ℝ)|),
        exactInnerNum μ ξ = 0)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h.2) (fun _ ↦ zeroXiAsympQ2 μ M) := by
  rfl

/-- Specification of `exactPoleQ1 μ M` for $M \to +\infty$: disk membership, denominator zero,
numerator nonvanishing, and simple order. -/
theorem exactPoleQ1_spec {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      exactPoleQ1 μ M ∈ Metric.ball (poleXiAsympQ1 μ M) (1 / |(M : ℝ)|) ∧
        exactInnerDenom μ (exactPoleQ1 μ M) = 0 ∧
        exactInnerNum μ (exactPoleQ1 μ M) ≠ 0 ∧
        analyticOrderAt (exactInnerDenom μ) (exactPoleQ1 μ M) = 1 := by
  filter_upwards [existsUnique_exactInnerDenom_eq_zero_Q1 hμ] with M huniq
  have h : 0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ1 μ M) (1 / |(M : ℝ)|),
      exactInnerDenom μ ξ = 0 := ⟨hμ, huniq⟩
  obtain ⟨⟨hmem, hden⟩, _⟩ := Classical.choose_spec h.2
  have hEq : exactPoleQ1 μ M = Classical.choose h.2 := by
    rw [exactPoleQ1_apply]; split_ifs; rfl
  rw [hEq]
  exact ⟨hmem, hden, exactInnerNum_ne_zero_of_denom_eq_zero hμ hden,
    analyticOrderAt_exactInnerDenom_eq_one_of_eq_zero hμ hden⟩

/-- Uniqueness characterization of `exactPoleQ1 μ M` inside `Metric.ball (poleXiAsympQ1 μ M)
(1 / |M|)`. -/
theorem eq_exactPoleQ1_of_mem_ball {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      ∀ ξ ∈ Metric.ball (poleXiAsympQ1 μ M) (1 / |(M : ℝ)|),
        exactInnerDenom μ ξ = 0 → ξ = exactPoleQ1 μ M := by
  filter_upwards [existsUnique_exactInnerDenom_eq_zero_Q1 hμ] with M huniq
  have h : 0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ1 μ M) (1 / |(M : ℝ)|),
      exactInnerDenom μ ξ = 0 := ⟨hμ, huniq⟩
  have hEq : exactPoleQ1 μ M = Classical.choose h.2 := by
    rw [exactPoleQ1_apply]; split_ifs; rfl
  rw [hEq]; exact fun ξ hξ hden ↦ (Classical.choose_spec h.2).2 ξ ⟨hξ, hden⟩

/-- Specification of `exactPoleQ2 μ M` for $M \to -\infty$: disk membership, denominator zero,
numerator nonvanishing, and simple order. -/
theorem exactPoleQ2_spec {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot,
      exactPoleQ2 μ M ∈ Metric.ball (poleXiAsympQ2 μ M) (1 / |(M : ℝ)|) ∧
        exactInnerDenom μ (exactPoleQ2 μ M) = 0 ∧
        exactInnerNum μ (exactPoleQ2 μ M) ≠ 0 ∧
        analyticOrderAt (exactInnerDenom μ) (exactPoleQ2 μ M) = 1 := by
  filter_upwards [existsUnique_exactInnerDenom_eq_zero_Q2 hμ] with M huniq
  have h : 0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ2 μ M) (1 / |(M : ℝ)|),
      exactInnerDenom μ ξ = 0 := ⟨hμ, huniq⟩
  obtain ⟨⟨hmem, hden⟩, _⟩ := Classical.choose_spec h.2
  have hEq : exactPoleQ2 μ M = Classical.choose h.2 := by
    rw [exactPoleQ2_apply]; split_ifs; rfl
  rw [hEq]
  exact ⟨hmem, hden, exactInnerNum_ne_zero_of_denom_eq_zero hμ hden,
    analyticOrderAt_exactInnerDenom_eq_one_of_eq_zero hμ hden⟩

/-- Uniqueness characterization of `exactPoleQ2 μ M` inside `Metric.ball (poleXiAsympQ2 μ M)
(1 / |M|)`. -/
theorem eq_exactPoleQ2_of_mem_ball {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot,
      ∀ ξ ∈ Metric.ball (poleXiAsympQ2 μ M) (1 / |(M : ℝ)|),
        exactInnerDenom μ ξ = 0 → ξ = exactPoleQ2 μ M := by
  filter_upwards [existsUnique_exactInnerDenom_eq_zero_Q2 hμ] with M huniq
  have h : 0 < μ ∧ ∃! ξ ∈ Metric.ball (poleXiAsympQ2 μ M) (1 / |(M : ℝ)|),
      exactInnerDenom μ ξ = 0 := ⟨hμ, huniq⟩
  have hEq : exactPoleQ2 μ M = Classical.choose h.2 := by
    rw [exactPoleQ2_apply]; split_ifs; rfl
  rw [hEq]; exact fun ξ hξ hden ↦ (Classical.choose_spec h.2).2 ξ ⟨hξ, hden⟩

/-- Specification of `exactZeroQ1 μ M` for $M \to +\infty$: disk membership, numerator zero,
denominator nonvanishing, simple order, and vanishing of `exactInnerSol μ`. -/
theorem exactZeroQ1_spec {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      exactZeroQ1 μ M ∈ Metric.ball (zeroXiAsympQ1 μ M) (1 / |(M : ℝ)|) ∧
        exactInnerNum μ (exactZeroQ1 μ M) = 0 ∧
        exactInnerDenom μ (exactZeroQ1 μ M) ≠ 0 ∧
        analyticOrderAt (exactInnerNum μ) (exactZeroQ1 μ M) = 1 ∧
        exactInnerSol μ (exactZeroQ1 μ M) = 0 := by
  filter_upwards [existsUnique_exactInnerNum_eq_zero_Q1 hμ] with M huniq
  have h : 0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ1 μ M) (1 / |(M : ℝ)|),
      exactInnerNum μ ξ = 0 := ⟨hμ, huniq⟩
  obtain ⟨⟨hmem, hnum⟩, _⟩ := Classical.choose_spec h.2
  have hEq : exactZeroQ1 μ M = Classical.choose h.2 := by
    rw [exactZeroQ1_apply]; split_ifs; rfl
  rw [hEq]
  have hden : exactInnerDenom μ (Classical.choose h.2) ≠ 0 :=
    fun h0 ↦ exactInnerNum_ne_zero_of_denom_eq_zero hμ h0 hnum
  have hsol : exactInnerSol μ (Classical.choose h.2) = 0 := by
    rw [exactInnerSol_apply, hnum, mul_zero, zero_div]
  exact ⟨hmem, hnum, hden, analyticOrderAt_exactInnerNum_eq_one_of_eq_zero hμ hnum, hsol⟩

/-- Uniqueness characterization of `exactZeroQ1 μ M` inside `Metric.ball (zeroXiAsympQ1 μ M)
(1 / |M|)`. -/
theorem eq_exactZeroQ1_of_mem_ball {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atTop,
      ∀ ξ ∈ Metric.ball (zeroXiAsympQ1 μ M) (1 / |(M : ℝ)|),
        exactInnerNum μ ξ = 0 → ξ = exactZeroQ1 μ M := by
  filter_upwards [existsUnique_exactInnerNum_eq_zero_Q1 hμ] with M huniq
  have h : 0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ1 μ M) (1 / |(M : ℝ)|),
      exactInnerNum μ ξ = 0 := ⟨hμ, huniq⟩
  have hEq : exactZeroQ1 μ M = Classical.choose h.2 := by
    rw [exactZeroQ1_apply]; split_ifs; rfl
  rw [hEq]; exact fun ξ hξ hnum ↦ (Classical.choose_spec h.2).2 ξ ⟨hξ, hnum⟩

/-- Specification of `exactZeroQ2 μ M` for $M \to -\infty$: disk membership, numerator zero,
denominator nonvanishing, simple order, and vanishing of `exactInnerSol μ`. -/
theorem exactZeroQ2_spec {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot,
      exactZeroQ2 μ M ∈ Metric.ball (zeroXiAsympQ2 μ M) (1 / |(M : ℝ)|) ∧
        exactInnerNum μ (exactZeroQ2 μ M) = 0 ∧
        exactInnerDenom μ (exactZeroQ2 μ M) ≠ 0 ∧
        analyticOrderAt (exactInnerNum μ) (exactZeroQ2 μ M) = 1 ∧
        exactInnerSol μ (exactZeroQ2 μ M) = 0 := by
  filter_upwards [existsUnique_exactInnerNum_eq_zero_Q2 hμ] with M huniq
  have h : 0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ2 μ M) (1 / |(M : ℝ)|),
      exactInnerNum μ ξ = 0 := ⟨hμ, huniq⟩
  obtain ⟨⟨hmem, hnum⟩, _⟩ := Classical.choose_spec h.2
  have hEq : exactZeroQ2 μ M = Classical.choose h.2 := by
    rw [exactZeroQ2_apply]; split_ifs; rfl
  rw [hEq]
  have hden : exactInnerDenom μ (Classical.choose h.2) ≠ 0 :=
    fun h0 ↦ exactInnerNum_ne_zero_of_denom_eq_zero hμ h0 hnum
  have hsol : exactInnerSol μ (Classical.choose h.2) = 0 := by
    rw [exactInnerSol_apply, hnum, mul_zero, zero_div]
  exact ⟨hmem, hnum, hden, analyticOrderAt_exactInnerNum_eq_one_of_eq_zero hμ hnum, hsol⟩

/-- Uniqueness characterization of `exactZeroQ2 μ M` inside `Metric.ball (zeroXiAsympQ2 μ M)
(1 / |M|)`. -/
theorem eq_exactZeroQ2_of_mem_ball {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ M : ℤ in atBot,
      ∀ ξ ∈ Metric.ball (zeroXiAsympQ2 μ M) (1 / |(M : ℝ)|),
        exactInnerNum μ ξ = 0 → ξ = exactZeroQ2 μ M := by
  filter_upwards [existsUnique_exactInnerNum_eq_zero_Q2 hμ] with M huniq
  have h : 0 < μ ∧ ∃! ξ ∈ Metric.ball (zeroXiAsympQ2 μ M) (1 / |(M : ℝ)|),
      exactInnerNum μ ξ = 0 := ⟨hμ, huniq⟩
  have hEq : exactZeroQ2 μ M = Classical.choose h.2 := by
    rw [exactZeroQ2_apply]; split_ifs; rfl
  rw [hEq]; exact fun ξ hξ hnum ↦ (Classical.choose_spec h.2).2 ξ ⟨hξ, hnum⟩

private lemma tendsto_sub_asymp_of_mem_ball {F : Filter ℤ}
    (habs : Tendsto (fun M : ℤ ↦ |(M : ℝ)|) F atTop) {f g : ℤ → ℂ}
    (hmem : ∀ᶠ M : ℤ in F, f M ∈ Metric.ball (g M) (1 / |(M : ℝ)|)) :
    Tendsto (fun M : ℤ ↦ f M - g M) F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop habs)
  filter_upwards [hmem] with M hM
  rw [Metric.mem_ball, dist_eq_norm] at hM; exact hM.le

/-- `exactPoleQ1 μ M - poleXiAsympQ1 μ M → 0` as $M \to +\infty$. -/
theorem tendsto_exactPoleQ1_sub_asymp {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactPoleQ1 μ M - poleXiAsympQ1 μ M) atTop (𝓝 0) :=
  tendsto_sub_asymp_of_mem_ball tendsto_abs_intCast_atTop
    ((exactPoleQ1_spec hμ).mono fun _ h ↦ h.1)

/-- `exactPoleQ1 μ M - leadingSingularityLoc μ M → 0` as $M \to +\infty$. -/
theorem tendsto_exactPoleQ1_sub_leading {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactPoleQ1 μ M - leadingSingularityLoc μ M) atTop (𝓝 0) := by
  simpa only [add_zero] using
    ((tendsto_exactPoleQ1_sub_asymp hμ).add (tendsto_poleXiAsympQ1_sub_leading hμ)).congr
      fun M ↦ by ring

/-- `exactPoleQ2 μ M - poleXiAsympQ2 μ M → 0` as $M \to -\infty$. -/
theorem tendsto_exactPoleQ2_sub_asymp {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactPoleQ2 μ M - poleXiAsympQ2 μ M) atBot (𝓝 0) :=
  tendsto_sub_asymp_of_mem_ball tendsto_abs_intCast_atBot
    ((exactPoleQ2_spec hμ).mono fun _ h ↦ h.1)

/-- `exactPoleQ2 μ M - leadingSingularityLoc μ M → 0` as $M \to -\infty$. -/
theorem tendsto_exactPoleQ2_sub_leading {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactPoleQ2 μ M - leadingSingularityLoc μ M) atBot (𝓝 0) := by
  simpa only [add_zero] using
    ((tendsto_exactPoleQ2_sub_asymp hμ).add (tendsto_poleXiAsympQ2_sub_leading hμ)).congr
      fun M ↦ by ring

/-- `exactZeroQ1 μ M - zeroXiAsympQ1 μ M → 0` as $M \to +\infty$. -/
theorem tendsto_exactZeroQ1_sub_asymp {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactZeroQ1 μ M - zeroXiAsympQ1 μ M) atTop (𝓝 0) :=
  tendsto_sub_asymp_of_mem_ball tendsto_abs_intCast_atTop
    ((exactZeroQ1_spec hμ).mono fun _ h ↦ h.1)

/-- `exactZeroQ1 μ M - leadingSingularityLoc μ M → 0` as $M \to +\infty$. -/
theorem tendsto_exactZeroQ1_sub_leading {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactZeroQ1 μ M - leadingSingularityLoc μ M) atTop (𝓝 0) := by
  simpa only [add_zero] using
    ((tendsto_exactZeroQ1_sub_asymp hμ).add (tendsto_zeroXiAsympQ1_sub_leading hμ)).congr
      fun M ↦ by ring

/-- `exactZeroQ2 μ M - zeroXiAsympQ2 μ M → 0` as $M \to -\infty$. -/
theorem tendsto_exactZeroQ2_sub_asymp {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactZeroQ2 μ M - zeroXiAsympQ2 μ M) atBot (𝓝 0) :=
  tendsto_sub_asymp_of_mem_ball tendsto_abs_intCast_atBot
    ((exactZeroQ2_spec hμ).mono fun _ h ↦ h.1)

/-- `exactZeroQ2 μ M - leadingSingularityLoc μ M → 0` as $M \to -\infty$. -/
theorem tendsto_exactZeroQ2_sub_leading {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactZeroQ2 μ M - leadingSingularityLoc μ M) atBot (𝓝 0) := by
  simpa only [add_zero] using
    ((tendsto_exactZeroQ2_sub_asymp hμ).add (tendsto_zeroXiAsympQ2_sub_leading hμ)).congr
      fun M ↦ by ring

/-- `exactZeroQ1 μ M - exactPoleQ1 μ M → 0` as $M \to +\infty$. -/
theorem tendsto_exactZeroQ1_sub_exactPoleQ1 {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactZeroQ1 μ M - exactPoleQ1 μ M) atTop (𝓝 0) := by
  simpa only [sub_zero] using
    ((tendsto_exactZeroQ1_sub_leading hμ).sub (tendsto_exactPoleQ1_sub_leading hμ)).congr
      fun M ↦ by ring

/-- `exactZeroQ2 μ M - exactPoleQ2 μ M → 0` as $M \to -\infty$. -/
theorem tendsto_exactZeroQ2_sub_exactPoleQ2 {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℤ ↦ exactZeroQ2 μ M - exactPoleQ2 μ M) atBot (𝓝 0) := by
  simpa only [sub_zero] using
    ((tendsto_exactZeroQ2_sub_leading hμ).sub (tendsto_exactPoleQ2_sub_leading hμ)).congr
      fun M ↦ by ring

end RoucheLocalization

end Papers.arxiv_2307_10508

end
