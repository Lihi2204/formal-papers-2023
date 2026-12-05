module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.CriticalAsymptoticsInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Critical-Temperature Pointwise & Laplace Asymptotics (`arXiv:2305.18155v1`, Eq. (A.12))

Formalization of the sub-upper-critical ($2 < d < 4$, $-1 < \alpha < 0$) critical-temperature
($T = T_c(d)$) Laplace and pointwise long-time asymptotics from Appendix Part 6 (`eq. (A.12)`)
of Henkel and Stoimenov, *Dynamical symmetries in the non-equilibrium dynamics of the directed
spherical model* (`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):

- `tendsto_laplace_volterra_tc_low`, `tendsto_laplace_volterra_tc_mid`: small-`p` real Laplace
  asymptotics of `IsVolterraSol d α (criticalTemp d) g`.
- `criticalAmpLow_pos`, `criticalAmpMid_pos`: strict positivity of the critical amplitudes.
- `tendsto_volterra_tc_low_dim`, `tendsto_volterra_tc_mid_dim`: pointwise long-time power-law
  asymptotics $t^{1 + \alpha/2} g(t) \to -a_\alpha / (2 T_c f_d \Gamma(-\alpha/2))$ and
  $t^{2 - d/2} g(t) \to -\mathscr{A}_0 / (2 T_c f_d \Gamma(d/2 - 1))$ (with sharp repaired
  Gamma denominators).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma rpow_mul_self_eq {x a b : ℝ} (hx : 0 < x) (h : a + 1 = b) :
    x ^ a * x = x ^ b := by
  conv_lhs => rhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx, h]

private lemma mul_rpow_sq {a x q : ℝ} (hx : 0 < x) :
    (a * x ^ q) ^ 2 = a ^ 2 * x ^ (2 * q) := by
  rw [mul_pow, ← Real.rpow_two (x ^ q), ← Real.rpow_mul hx.le, mul_comm q 2]

private lemma norm_add4_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

private lemma abs_im_ge_of_norm_ge_of_re_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hzr : 2 * r ≤ ‖z‖) (hre0 : 0 ≤ z.re) (hre : z.re ≤ r) : r ≤ |z.im| := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : (2 * r) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
  have him2 : r ^ 2 ≤ |z.im| ^ 2 := by rw [sq_abs]; nlinarith
  exact (abs_le_of_sq_le_sq' him2 (abs_nonneg _)).2

private lemma quotient_lead_eq {A B c s e qF : ℝ}
    (he : e = 2 * qF - (s + 1)) (hcoef : A / B ^ 2 = -(c * s)) {z : ℂ} (hz : 0 < z.re) :
    ((A : ℝ) : ℂ) * z ^ (e : ℂ) / (((B : ℝ) : ℂ) * z ^ (qF : ℂ)) ^ 2 =
      -((c : ℂ) * (s : ℂ) * z ^ (-(s + 1) : ℂ)) := by
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hD₀_sq : (((B : ℝ) : ℂ) * z ^ (qF : ℂ)) ^ 2 =
      ((B ^ 2 : ℝ) : ℂ) * z ^ ((2 * qF : ℝ) : ℂ) := by
    rw [mul_pow, ← Complex.ofReal_pow, sq (z ^ (qF : ℂ)), ← Complex.cpow_add _ _ hz0,
      show (qF : ℂ) + (qF : ℂ) = ((2 * qF : ℝ) : ℂ) by push_cast; ring]
  rw [hD₀_sq, ← div_mul_div_comm, ← Complex.cpow_sub _ _ hz0, he,
    show ((2 * qF - (s + 1) : ℝ) : ℂ) - ((2 * qF : ℝ) : ℂ) = -(s + 1 : ℂ) by
      push_cast; ring,
    ← Complex.ofReal_div, hcoef, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

private lemma norm_const_mul_cpow_le {A C e₁ e₂ : ℝ} (hA : |A| ≤ C) (he : e₁ = e₂)
    (z : ℂ) : ‖(A : ℂ) * z ^ (e₁ : ℂ)‖ ≤ C * ‖z‖ ^ e₂ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_real, he]
  exact mul_le_mul_of_nonneg_right hA (by positivity)

private lemma norm_sub_cpow_upper {v z : ℂ} {a q B : ℝ} (hz0 : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (hq : q ≤ 1) (hB : 0 ≤ B) (hv : ‖v - (a : ℂ) * z ^ ((q - 1 : ℝ) : ℂ)‖ ≤ B) :
    ‖v‖ ≤ (|a| + B) * ‖z‖ ^ (q - 1) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 : (1 : ℝ) ≤ ‖z‖ ^ (q - 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hz_pos hz1 (show q - 1 ≤ 0 by linarith)
  rw [show v = (a : ℂ) * z ^ ((q - 1 : ℝ) : ℂ) + (v - (a : ℂ) * z ^ ((q - 1 : ℝ) : ℂ)) by ring]
  calc ‖(a : ℂ) * z ^ ((q - 1 : ℝ) : ℂ) + (v - (a : ℂ) * z ^ ((q - 1 : ℝ) : ℂ))‖
      ≤ |a| * ‖z‖ ^ (q - 1) + B :=
        (norm_add_le _ _).trans (add_le_add (norm_const_mul_cpow_le le_rfl rfl z) hv)
    _ ≤ |a| * ‖z‖ ^ (q - 1) + B * ‖z‖ ^ (q - 1) :=
        add_le_add le_rfl (le_mul_of_one_le_right hB h1)
    _ = (|a| + B) * ‖z‖ ^ (q - 1) := by ring

private lemma norm_sub_cpow_mul_norm_upper {v z : ℂ} {a q B : ℝ} (hz0 : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (hq : q ≤ 1) (hB : 0 ≤ B) (hv : ‖v - (a : ℂ) * z ^ (q : ℂ)‖ ≤ B * ‖z‖) :
    ‖v‖ ≤ (|a| + B) * ‖z‖ ^ q := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_pow : ‖z‖ ≤ ‖z‖ ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hz_pos hz1 (show q ≤ 1 by linarith)
  rw [show v = (a : ℂ) * z ^ (q : ℂ) + (v - (a : ℂ) * z ^ (q : ℂ)) by ring]
  calc ‖(a : ℂ) * z ^ (q : ℂ) + (v - (a : ℂ) * z ^ (q : ℂ))‖
      ≤ |a| * ‖z‖ ^ q + B * ‖z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_const_mul_cpow_le le_rfl rfl z) hv)
    _ ≤ |a| * ‖z‖ ^ q + B * ‖z‖ ^ q :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_pow hB)
    _ = (|a| + B) * ‖z‖ ^ q := by ring

private lemma two_tc_mul_momentF_eq_one {d : ℝ} (hd2 : 2 < d) :
    2 * criticalTemp d * momentF d 0 = 1 := by
  rw [criticalTemp_def]
  field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']

private lemma algebraicAmpA_pos {d α : ℝ} (hd_hi : d < 2 - α) (hα1 : -1 < α) :
    0 < algebraicAmpA d α := by
  rw [algebraicAmpA_def]
  exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

private lemma tendsto_one_sub_two_tc_laplace_auxF_div {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4) :
    Tendsto (fun p : ℝ =>
        (1 - 2 * criticalTemp d * LaplaceTransform.realLaplaceTransform (auxF d) p) /
          p ^ (d / 2 - 1))
      (𝓝[>] 0) (𝓝 (-2 * criticalTemp d * algebraicAmpF d)) := by
  refine ((tendsto_laplace_auxF_sub_momentF_mid hd2 hd4).const_mul
    (-2 * criticalTemp d)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p _
  have h1 : (1 : ℝ) = 2 * criticalTemp d * momentF d 0 := (two_tc_mul_momentF_eq_one hd2).symm
  rw [h1]; ring

private lemma norm_sub_two_tc_laplace_auxF_le {d : ℝ} (hd2 : 2 < d) {CF : ℝ}
    (hF_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxF d) z -
        ((momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))‖ ≤
        CF * ‖z‖)
    {z : ℂ} (hz : 0 < z.re) :
    ‖(1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) -
      ((-2 * criticalTemp d * algebraicAmpF d : ℝ) : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ)‖ ≤
      (2 * criticalTemp d * CF) * ‖z‖ := by
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  have heq : (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) -
      ((-2 * criticalTemp d * algebraicAmpF d : ℝ) : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ) =
      -2 * (criticalTemp d : ℂ) * (LaplaceTransform.laplaceTransform (auxF d) z -
        ((momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))) := by
    have h1 : (2 * criticalTemp d * momentF d 0 : ℂ) = 1 :=
      by exact_mod_cast two_tc_mul_momentF_eq_one hd2
    push_cast; linear_combination -h1
  rw [heq, norm_mul, norm_mul, norm_neg, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg hTc.le, mul_assoc (2 * criticalTemp d)]
  exact mul_le_mul_of_nonneg_left (hF_as z hz) (mul_nonneg two_pos.le hTc.le)

private lemma norm_one_sub_two_tc_laplace_auxF_upper {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4)
    {CF : ℝ} (hCF : 0 < CF)
    (hF_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxF d) z -
        ((momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))‖ ≤
        CF * ‖z‖)
    {z : ℂ} (hz : 0 < z.re) (hz1 : ‖z‖ ≤ 1) :
    ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ ≤
      (2 * criticalTemp d * (-algebraicAmpF d) + 2 * criticalTemp d * CF) *
        ‖z‖ ^ (d / 2 - 1) := by
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  exact (norm_sub_cpow_mul_norm_upper hz0 hz1 (by linarith) (by positivity)
    (norm_sub_two_tc_laplace_auxF_le hd2 hF_as hz)).trans_eq (by
    rw [abs_of_pos (by nlinarith [algebraicAmpF_neg hd2 hd4])]; ring)

private lemma deriv_laplaceTransform_volterra_tc {d α : ℝ} {g : ℝ → ℝ} (hd2 : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hg : IsVolterraSol d α (criticalTemp d) g) {z : ℂ}
    (hz : 0 < z.re) :
    deriv (LaplaceTransform.laplaceTransform g) z =
      (deriv (LaplaceTransform.laplaceTransform (auxA d α)) z *
          (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) +
        2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxA d α) z *
          deriv (LaplaceTransform.laplaceTransform (auxF d)) z) /
        (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) ^ 2 := by
  have hdA : HasDerivAt (LaplaceTransform.laplaceTransform (auxA d α))
      (deriv (LaplaceTransform.laplaceTransform (auxA d α)) z) z :=
    ((differentiableOn_laplaceTransform_auxA (by linarith) hα1 hα0 z hz).differentiableAt
      (isOpen_rightHalfPlane.mem_nhds hz)).hasDerivAt
  have hdF : HasDerivAt (LaplaceTransform.laplaceTransform (auxF d))
      (deriv (LaplaceTransform.laplaceTransform (auxF d)) z) z :=
    ((differentiableOn_laplaceTransform_auxF (by linarith) z hz).differentiableAt
      (isOpen_rightHalfPlane.mem_nhds hz)).hasDerivAt
  have hdD : HasDerivAt
      (fun w : ℂ => 1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) w)
      (-2 * (criticalTemp d : ℂ) * deriv (LaplaceTransform.laplaceTransform (auxF d)) z) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub (hdF.const_mul (2 * (criticalTemp d : ℂ))) using 1
    ring
  have hd_quo := hdA.div hdD (one_sub_two_tc_laplace_auxF_ne_zero hd2 hz)
  have heq : LaplaceTransform.laplaceTransform g =ᶠ[𝓝 z] fun w : ℂ =>
      LaplaceTransform.laplaceTransform (auxA d α) w /
        (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) w) :=
    (isOpen_rightHalfPlane.eventually_mem hz).mono fun w hw =>
      (laplaceTransform_volterra_of_le_criticalTemp hd2 hα1 hα0 (criticalTemp_pos hd2).le
        le_rfl hg hw).2
  rw [(hd_quo.congr_of_eventuallyEq heq).deriv]
  ring

private lemma deriv_volterra_tc_norm_bound {d α : ℝ} {g : ℝ → ℝ} (hd2 : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hg : IsVolterraSol d α (criticalTemp d) g)
    {z : ℂ} (hz : 0 < z.re) {c_lo A_bd A'_bd F_bd F'_bd : ℝ} (hc_lo : 0 < c_lo)
    (hA_bd : 0 ≤ A_bd) (hF_bd : 0 ≤ F_bd)
    (hD_lo : c_lo ≤
      ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖)
    (hLA : ‖LaplaceTransform.laplaceTransform (auxA d α) z‖ ≤ A_bd)
    (hLA' : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ ≤ A'_bd)
    (hLF : ‖LaplaceTransform.laplaceTransform (auxF d) z‖ ≤ F_bd)
    (hLF' : ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖ ≤ F'_bd) :
    ‖deriv (LaplaceTransform.laplaceTransform g) z‖ ≤
      (A'_bd * (1 + 2 * criticalTemp d * F_bd) +
        2 * criticalTemp d * A_bd * F'_bd) / c_lo ^ 2 := by
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  have hA' : 0 ≤ A'_bd := (norm_nonneg _).trans hLA'
  have hF' : 0 ≤ F'_bd := (norm_nonneg _).trans hLF'
  have hD_up : ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ ≤
      1 + 2 * criticalTemp d * F_bd := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg hTc.le]
    gcongr
  have hnum : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z *
        (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) +
      2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxA d α) z *
        deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖ ≤
      A'_bd * (1 + 2 * criticalTemp d * F_bd) + 2 * criticalTemp d * A_bd * F'_bd := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg hTc.le]
    exact add_le_add (mul_le_mul hLA' hD_up (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hLA (mul_nonneg two_pos.le hTc.le))
        hLF' (norm_nonneg _) (by positivity))
  rw [deriv_laplaceTransform_volterra_tc hd2 hα1 hα0 hg hz, norm_div, norm_pow]
  exact div_le_div₀ (by positivity) hnum (by positivity)
    (sq_le_sq.mpr (by rw [abs_of_pos hc_lo, abs_of_nonneg (norm_nonneg _)]; exact hD_lo))

private lemma deriv_laplaceTransform_volterra_tc_ge_one_bound {d α : ℝ} {g : ℝ → ℝ}
    (hd2 : 2 < d) (hα1 : -1 < α) (hα0 : α < 0)
    (hg : IsVolterraSol d α (criticalTemp d) g) :
    ∃ C₁ > 0, ∃ δ₁ > 0, ∀ z : ℂ, 0 < z.re → z.re ≤ δ₁ → 1 ≤ ‖z‖ →
      ‖deriv (LaplaceTransform.laplaceTransform g) z‖ ≤ C₁ / ‖z‖ ^ 2 := by
  obtain ⟨CF, hCF, hF_bd⟩ := laplaceTransform_auxF_large_z_bounds hd2
  obtain ⟨CA, hCA, hA_bd⟩ := laplaceTransform_auxA_large_z_asymp hd2 hα1 hα0
  obtain ⟨c_band, hc_band, δ_band, hδ_band, hband⟩ :=
    one_sub_two_tc_laplace_auxF_band_lower hd2 (r₀ := 1 / 2) (M := 2) (by norm_num) (by norm_num)
  obtain ⟨c_hi, hc_hi, δ_hi, hδ_hi, hlarge⟩ := one_sub_two_tc_laplace_auxF_strip_large_lower hd2
  let δ₁ : ℝ := min (min δ_band δ_hi) (1 / 2)
  let c_den : ℝ := min c_band c_hi
  have hc_den : 0 < c_den := lt_min hc_band hc_hi
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  let C_num : ℝ := (1 + CA) * (1 + 2 * criticalTemp d * CF) + 2 * criticalTemp d * (1 + CA) * CF
  have hC_num : 0 < C_num := by positivity
  refine ⟨C_num / c_den ^ 2, by positivity, δ₁,
    lt_min (lt_min hδ_band hδ_hi) (by norm_num), fun z hz hzδ hz1 => ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have hre_le : z.re ≤ 1 / 2 := hzδ.trans (min_le_right (min δ_band δ_hi) (1 / 2))
  have hD_lo : c_den ≤
      ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ := by
    rw [show z = (z.re : ℂ) + Complex.I * (z.im : ℂ) by
      rw [mul_comm Complex.I, Complex.re_add_im]]
    by_cases hz2 : ‖z‖ ≤ 2
    · exact (min_le_left c_band c_hi).trans (hband z.re ⟨hz, hzδ.trans
        (le_trans (min_le_left (min δ_band δ_hi) (1 / 2)) (min_le_left δ_band δ_hi))⟩
        z.im (abs_im_ge_of_norm_ge_of_re_le (by norm_num) (by linarith) hz.le hre_le)
        ((Complex.abs_im_le_norm z).trans hz2))
    · push Not at hz2
      exact (min_le_right c_band c_hi).trans (hlarge z.re ⟨hz, hzδ.trans
        (le_trans (min_le_left (min δ_band δ_hi) (1 / 2)) (min_le_right δ_band δ_hi))⟩
        z.im (abs_im_ge_of_norm_ge_of_re_le zero_le_one (by linarith) hz.le (by linarith)))
  have hLA : ‖LaplaceTransform.laplaceTransform (auxA d α) z‖ ≤ (1 + CA) / ‖z‖ := by
    rw [show LaplaceTransform.laplaceTransform (auxA d α) z =
      (LaplaceTransform.laplaceTransform (auxA d α) z - z⁻¹) + z⁻¹ by ring]
    calc ‖(LaplaceTransform.laplaceTransform (auxA d α) z - z⁻¹) + z⁻¹‖
        ≤ CA / ‖z‖ ^ 2 + 1 / ‖z‖ := by
          refine (norm_add_le _ _).trans (add_le_add (hA_bd z hz hz1).1 ?_)
          rw [norm_inv, one_div]
      _ ≤ CA / ‖z‖ + 1 / ‖z‖ := by
          gcongr; rw [sq ‖z‖]; exact le_mul_of_one_le_right hz_pos.le hz1
      _ = (1 + CA) / ‖z‖ := by ring
  have hLA' : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ ≤ (1 + CA) / ‖z‖ ^ 2 := by
    rw [show deriv (LaplaceTransform.laplaceTransform (auxA d α)) z =
      (deriv (LaplaceTransform.laplaceTransform (auxA d α)) z + z ^ (-2 : ℤ)) - z ^ (-2 : ℤ) by
      ring]
    calc ‖(deriv (LaplaceTransform.laplaceTransform (auxA d α)) z + z ^ (-2 : ℤ)) -
            z ^ (-2 : ℤ)‖
        ≤ CA / ‖z‖ ^ 2 + 1 / ‖z‖ ^ 2 := by
          refine (norm_sub_le _ _).trans (add_le_add (hA_bd z hz hz1).2 ?_)
          rw [norm_zpow, zpow_neg, one_div]; norm_cast
      _ = (1 + CA) / ‖z‖ ^ 2 := by ring
  exact (deriv_volterra_tc_norm_bound hd2 hα1 hα0 hg hz hc_den (by positivity) hCF.le hD_lo hLA
    hLA' ((hF_bd z hz).1.trans (div_le_self hCF.le hz1)) (hF_bd z hz).2).trans_eq
    (by dsimp [C_num]; ring)

private lemma deriv_laplaceTransform_volterra_tc_strip_large {d α : ℝ} {g : ℝ → ℝ}
    (hd2 : 2 < d) (hα1 : -1 < α) (hα0 : α < 0)
    (hg : IsVolterraSol d α (criticalTemp d) g) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hA_ann : ∃ MA > 0, ∀ z : ℂ, 0 < z.re → r₀ ≤ ‖z‖ → ‖z‖ ≤ 1 →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z‖ ≤ MA ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ ≤ MA) :
    ∃ C_hi > 0, ∃ δ₀ > 0, ∀ z : ℂ, 0 < z.re → z.re ≤ δ₀ → r₀ ≤ ‖z‖ →
      ‖deriv (LaplaceTransform.laplaceTransform g) z‖ ≤ C_hi / ‖z‖ ^ 2 := by
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hge1⟩ :=
    deriv_laplaceTransform_volterra_tc_ge_one_bound hd2 hα1 hα0 hg
  obtain ⟨CF, hCF, hF_bd⟩ := laplaceTransform_auxF_large_z_bounds hd2
  obtain ⟨c_band, hc_band, δ_band, hδ_band, hband⟩ :=
    one_sub_two_tc_laplace_auxF_band_lower hd2 (r₀ := r₀ / 2) (M := 1) (by positivity)
      (by linarith)
  obtain ⟨MA, hMA, hA_bd⟩ := hA_ann
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  let C_mid : ℝ := (MA * (1 + 2 * criticalTemp d * (CF / r₀)) +
    2 * criticalTemp d * MA * (CF / r₀)) / c_band ^ 2
  have hC_mid : 0 < C_mid := by positivity
  refine ⟨max C₁ C_mid, lt_of_lt_of_le hC₁ (le_max_left C₁ C_mid),
    min δ₁ (min δ_band (r₀ / 2)), lt_min hδ₁ (lt_min hδ_band (by positivity)),
      fun z hz hzδ hzr => ?_⟩
  by_cases hz1 : 1 ≤ ‖z‖
  · exact (hge1 z hz (hzδ.trans (min_le_left δ₁ (min δ_band (r₀ / 2)))) hz1).trans
      (div_le_div_of_nonneg_right (le_max_left C₁ C_mid) (by positivity))
  · push Not at hz1
    have hz_pos : 0 < ‖z‖ := hr₀.trans_le hzr
    have hre_le : z.re ≤ r₀ / 2 :=
      hzδ.trans (le_trans (min_le_right δ₁ (min δ_band (r₀ / 2))) (min_le_right δ_band (r₀ / 2)))
    have hD_lo : c_band ≤
        ‖1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z‖ := by
      rw [show z = (z.re : ℂ) + Complex.I * (z.im : ℂ) by
        rw [mul_comm Complex.I, Complex.re_add_im]]
      exact hband z.re ⟨hz, hzδ.trans (le_trans (min_le_right δ₁ (min δ_band (r₀ / 2)))
        (min_le_left δ_band (r₀ / 2)))⟩ z.im
        (abs_im_ge_of_norm_ge_of_re_le (by positivity) (by linarith) hz.le hre_le)
        ((Complex.abs_im_le_norm z).trans hz1.le)
    have hbd := deriv_volterra_tc_norm_bound hd2 hα1 hα0 hg hz hc_band hMA.le (by positivity)
      hD_lo (hA_bd z hz hzr hz1.le).1 (hA_bd z hz hzr hz1.le).2
      ((hF_bd z hz).1.trans (div_le_div_of_nonneg_left hCF.le hr₀ hzr))
      ((hF_bd z hz).2.trans (div_le_div_of_nonneg_left hCF.le hr₀ hzr))
    have hz_sq1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    exact hbd.trans (by
      calc C_mid ≤ C_mid / ‖z‖ ^ 2 := le_div_self hC_mid.le (by positivity) hz_sq1
        _ ≤ max C₁ C_mid / ‖z‖ ^ 2 :=
            div_le_div_of_nonneg_right (le_max_right C₁ C_mid) (by positivity))

private lemma quotient_deriv_small_z_error {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4)
    {s c ε C_num C_N0 r₀ c₀ CF : ℝ} (hC_num : 0 < C_num) (hC_N0 : 0 < C_N0)
    (hr₀1 : r₀ ≤ 1) (hc₀ : 0 < c₀) (hCF : 0 < CF) (N D N₀ D₀ : ℂ → ℂ)
    (hD_eq : ∀ z : ℂ, D z =
      1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z)
    (hD₀_eq : ∀ z : ℂ, D₀ z =
      ((-2 * criticalTemp d * algebraicAmpF d : ℝ) : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))
    (hF_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxF d) z -
        ((momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))‖ ≤
        CF * ‖z‖)
    (hD_lo : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₀ → c₀ * ‖z‖ ^ (d / 2 - 1) ≤ ‖D z‖)
    (h_lead : ∀ z : ℂ, 0 < z.re →
      N₀ z / (D₀ z) ^ 2 = -((c * s : ℂ) * z ^ (-(s + 1) : ℂ)))
    (hN_diff : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₀ →
      ‖N z - N₀ z‖ ≤ C_num * ‖z‖ ^ (2 * (d / 2 - 1) - (s + 1) + ε))
    (hN₀_bd : ∀ z : ℂ, 0 < z.re →
      ‖N₀ z‖ ≤ C_N0 * ‖z‖ ^ (2 * (d / 2 - 1) - s - 1)) :
    ∃ C_err > 0, ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₀ →
      ‖N z / (D z) ^ 2 + (c * s : ℂ) * z ^ (-(s + 1) : ℂ)‖ ≤
        C_err * ‖z‖ ^ (min ε (1 - (d / 2 - 1)) - (s + 1)) := by
  let Tc : ℝ := criticalTemp d
  have hTc : 0 < Tc := criticalTemp_pos hd2
  let qF : ℝ := d / 2 - 1
  let c₁ : ℝ := 2 * Tc * (-algebraicAmpF d)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; nlinarith [algebraicAmpF_neg hd2 hd4]
  let K_D : ℝ := c₁ + 2 * Tc * CF
  let K_den : ℝ := (2 * Tc * CF * (c₁ + K_D)) / (c₀ ^ 2 * c₁ ^ 2)
  let ε' : ℝ := min ε (1 - qF)
  let C_err : ℝ := C_num / c₀ ^ 2 + C_N0 * K_den
  have hC_err : 0 < C_err := by positivity
  refine ⟨C_err, hC_err, fun z hz hzr => ?_⟩
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz1 : ‖z‖ ≤ 1 := hzr.trans hr₀1
  have hDz_ne : D z ≠ 0 := by rw [hD_eq z]; exact one_sub_two_tc_laplace_auxF_ne_zero hd2 hz
  have hD₀_norm : ‖D₀ z‖ = c₁ * ‖z‖ ^ qF := by
    rw [hD₀_eq z, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_real]
    congr 1; dsimp [Tc, c₁]; rw [abs_of_pos (by nlinarith [algebraicAmpF_neg hd2 hd4])]; ring
  have hD₀_ne : D₀ z ≠ 0 := norm_pos_iff.mp (by rw [hD₀_norm]; positivity)
  have hD_diff : ‖D₀ z - D z‖ ≤ 2 * Tc * CF * ‖z‖ := by
    rw [← neg_sub (D z) (D₀ z), norm_neg, hD₀_eq z, hD_eq z]
    exact norm_sub_two_tc_laplace_auxF_le hd2 hF_as hz
  have hD_up : ‖D z‖ ≤ K_D * ‖z‖ ^ qF := by
    rw [hD_eq z]; exact norm_one_sub_two_tc_laplace_auxF_upper hd2 hd4 hCF hF_as hz hz1
  have hD2 : c₀ ^ 2 * ‖z‖ ^ (2 * qF) ≤ ‖D z‖ ^ 2 := by
    rw [← mul_rpow_sq hz_pos]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]; exact hD_lo z hz hzr)
  have hsplit : N z / (D z) ^ 2 + (c * s : ℂ) * z ^ (-(s + 1) : ℂ) =
      (N z - N₀ z) / (D z) ^ 2 +
        N₀ z * ((D₀ z - D z) * (D₀ z + D z) / ((D z) ^ 2 * (D₀ z) ^ 2)) := by
    rw [← neg_neg ((c * s : ℂ) * z ^ (-(s + 1) : ℂ)), ← h_lead z hz]
    field_simp [hDz_ne, hD₀_ne]; ring
  have hterm1 : ‖(N z - N₀ z) / (D z) ^ 2‖ ≤ (C_num / c₀ ^ 2) * ‖z‖ ^ (ε' - (s + 1)) := by
    rw [norm_div, norm_pow]
    have hpow2 : ‖z‖ ^ (ε - (s + 1)) ≤ ‖z‖ ^ (ε' - (s + 1)) := by
      rw [show ε - (s + 1) = (ε - ε') + (ε' - (s + 1)) by ring, Real.rpow_add hz_pos]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one hz_pos.le hz1 (by linarith [min_le_left ε (1 - qF)]))
    calc ‖N z - N₀ z‖ / ‖D z‖ ^ 2
        ≤ (C_num * ‖z‖ ^ (2 * qF - (s + 1) + ε)) / (c₀ ^ 2 * ‖z‖ ^ (2 * qF)) :=
          div_le_div₀ (by positivity) (hN_diff z hz hzr) (by positivity) hD2
      _ = (C_num / c₀ ^ 2) * ‖z‖ ^ (ε - (s + 1)) := by
          rw [mul_div_mul_comm, ← Real.rpow_sub hz_pos]; congr 2; ring
      _ ≤ (C_num / c₀ ^ 2) * ‖z‖ ^ (ε' - (s + 1)) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
  have hterm2 : ‖N₀ z * ((D₀ z - D z) * (D₀ z + D z) / ((D z) ^ 2 * (D₀ z) ^ 2))‖ ≤
      (C_N0 * K_den) * ‖z‖ ^ (ε' - (s + 1)) := by
    simp only [norm_mul, norm_div, norm_pow]
    have hsum : ‖D₀ z + D z‖ ≤ (c₁ + K_D) * ‖z‖ ^ qF :=
      (norm_add_le _ _).trans ((add_le_add hD₀_norm.le hD_up).trans_eq (by ring))
    have hpow_eq : (‖z‖ ^ (2 * qF - s - 1) * (‖z‖ * ‖z‖ ^ qF)) /
        (‖z‖ ^ (2 * qF) * ‖z‖ ^ (2 * qF)) = ‖z‖ ^ ((1 - qF) - (s + 1)) := by
      rw [mul_comm ‖z‖ (‖z‖ ^ qF), rpow_mul_self_eq hz_pos (rfl : qF + 1 = qF + 1),
        rpow_mul_rpow_eq hz_pos (by ring : 2 * qF - s - 1 + (qF + 1) = 3 * qF - s),
        rpow_mul_rpow_eq hz_pos (by ring : 2 * qF + 2 * qF = 4 * qF),
        ← Real.rpow_sub hz_pos]
      congr 1; ring
    have hpow2 : ‖z‖ ^ ((1 - qF) - (s + 1)) ≤ ‖z‖ ^ (ε' - (s + 1)) := by
      rw [show (1 - qF) - (s + 1) = ((1 - qF) - ε') + (ε' - (s + 1)) by ring,
        Real.rpow_add hz_pos]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one hz_pos.le hz1 (by linarith [min_le_right ε (1 - qF)]))
    calc ‖N₀ z‖ * (‖D₀ z - D z‖ * ‖D₀ z + D z‖ / (‖D z‖ ^ 2 * ‖D₀ z‖ ^ 2))
        ≤ (C_N0 * ‖z‖ ^ (2 * qF - s - 1)) *
            ((2 * Tc * CF * ‖z‖) * ((c₁ + K_D) * ‖z‖ ^ qF) /
              ((c₀ ^ 2 * ‖z‖ ^ (2 * qF)) * (c₁ ^ 2 * ‖z‖ ^ (2 * qF)))) := by
          refine mul_le_mul (hN₀_bd z hz) ?_ (by positivity) (by positivity)
          refine div_le_div₀ (by positivity)
            (mul_le_mul hD_diff hsum (norm_nonneg _) (by positivity)) (by positivity) ?_
          rw [hD₀_norm, mul_rpow_sq hz_pos]
          exact mul_le_mul_of_nonneg_right hD2 (by positivity)
      _ = (C_N0 * K_den) * ‖z‖ ^ ((1 - qF) - (s + 1)) := by
          rw [← hpow_eq]; dsimp [K_den]; ring
      _ ≤ (C_N0 * K_den) * ‖z‖ ^ (ε' - (s + 1)) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

private lemma volterra_tc_basic_props {d α : ℝ} {g : ℝ → ℝ} (hd2 : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hg : IsVolterraSol d α (criticalTemp d) g) :
    ContinuousOn g (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ g t) ∧
      (∀ p : ℝ, 0 < p → IntegrableOn (fun t : ℝ => Real.exp (-p * t) * g t) (Set.Ioi 0)) := by
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  refine ⟨((isVolterraSol_def d α (criticalTemp d) g).mp hg).1, fun t ht =>
    (auxA_pos d hα1 hα0 t).le.trans (volterraSol_bounds (by linarith) hα1 hα0 hTc.le hg ht).1,
    fun p hp => ?_⟩
  have hθ : 2 * criticalTemp d * LaplaceTransform.realLaplaceTransform (auxF d) p < 1 :=
    (mul_lt_mul_of_pos_left (realLaplaceTransform_auxF_lt_momentF hd2 hp)
      (by positivity)).trans_eq (two_tc_mul_momentF_eq_one hd2)
  exact integrableOn_exp_neg_mul_of_volterraSol (by linarith) hα1 hα0 hTc.le hg hp hθ

private lemma volterra_tc_low_num_diff {d α CF CA : ℝ} (hd2 : 2 < d) (hd4 : d < 4)
    (hα1 : -1 < α) (hCF : 0 < CF) (hCA : 0 < CA)
    (hF_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxF d) z -
        ((momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))‖ ≤
        CF * ‖z‖ ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z -
        ((algebraicAmpF d * (d / 2 - 1) : ℝ) : ℂ) * z ^ ((d / 2 - 2 : ℝ) : ℂ)‖ ≤ CF)
    (hA_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z -
        (algebraicAmpA d α : ℂ) * z ^ (((d + α) / 2 - 1 : ℝ) : ℂ)‖ ≤ CA ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
        ((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
          z ^ (((d + α) / 2 - 2 : ℝ) : ℂ)‖ ≤ CA / ‖z‖)
    {z : ℂ} (hz : 0 < z.re) (hz1 : ‖z‖ ≤ 1) :
    ‖(deriv (LaplaceTransform.laplaceTransform (auxA d α)) z *
        (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) +
      2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxA d α) z *
        deriv (LaplaceTransform.laplaceTransform (auxF d)) z) -
      ((-2 * criticalTemp d * algebraicAmpA d α * algebraicAmpF d *
          (((d + α) / 2 - 1) - (d / 2 - 1)) : ℝ) : ℂ) *
        z ^ ((((d + α) / 2 - 1) + (d / 2 - 1) - 1 : ℝ) : ℂ)‖ ≤
      (2 * criticalTemp d * CF * |algebraicAmpA d α * ((d + α) / 2 - 1)| +
        CA * (2 * criticalTemp d * (-algebraicAmpF d) + 2 * criticalTemp d * CF) +
        2 * criticalTemp d * |algebraicAmpA d α| * CF +
        2 * criticalTemp d * CA * (|algebraicAmpF d * (d / 2 - 1)| + CF) + 1) *
        ‖z‖ ^ (2 * (d / 2 - 1) - (-α / 2 + 1) + (-α / 2 - (d / 2 - 1))) := by
  set Tc : ℝ := criticalTemp d
  have hTc : 0 < Tc := criticalTemp_pos hd2
  have hf_pos : 0 < -algebraicAmpF d := neg_pos.mpr (algebraicAmpF_neg hd2 hd4)
  set qF : ℝ := d / 2 - 1
  set qA : ℝ := (d + α) / 2 - 1
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hF_deriv : ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z -
      ((algebraicAmpF d * qF : ℝ) : ℂ) * z ^ ((qF - 1 : ℝ) : ℂ)‖ ≤ CF := by
    rw [show qF - 1 = d / 2 - 2 by ring]; exact (hF_as z hz).2
  have hA_deriv : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
      ((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)‖ ≤ CA / ‖z‖ := by
    rw [show qA - 1 = (d + α) / 2 - 2 by ring]; exact (hA_as z hz).2
  set EA := LaplaceTransform.laplaceTransform (auxA d α) z -
    (algebraicAmpA d α : ℂ) * z ^ (qA : ℂ)
  set EA' := deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
    ((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)
  set D := 1 - 2 * (Tc : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z
  set D₀ := ((-2 * Tc * algebraicAmpF d : ℝ) : ℂ) * z ^ (qF : ℂ)
  set ED := D - D₀
  set EF' := deriv (LaplaceTransform.laplaceTransform (auxF d)) z -
    ((algebraicAmpF d * qF : ℝ) : ℂ) * z ^ ((qF - 1 : ℝ) : ℂ)
  have hED : ‖ED‖ ≤ 2 * Tc * CF * ‖z‖ :=
    norm_sub_two_tc_laplace_auxF_le hd2 (fun w hw => (hF_as w hw).1) hz
  have hD_up : ‖D‖ ≤ (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) * ‖z‖ ^ qF :=
    norm_one_sub_two_tc_laplace_auxF_upper hd2 hd4 hCF (fun w hw => (hF_as w hw).1) hz hz1
  have hLF'_up : ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖ ≤
      (|algebraicAmpF d * qF| + CF) * ‖z‖ ^ (qF - 1) :=
    norm_sub_cpow_upper hz0 hz1 (by dsimp [qF]; linarith) hCF.le hF_deriv
  have hN₀_eq : (((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)) * D₀ +
      2 * (Tc : ℂ) * ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ)) *
        (((algebraicAmpF d * qF : ℝ) : ℂ) * z ^ ((qF - 1 : ℝ) : ℂ)) =
      ((-2 * Tc * algebraicAmpA d α * algebraicAmpF d * (qA - qF) : ℝ) : ℂ) *
        z ^ ((qA + qF - 1 : ℝ) : ℂ) := by
    have hpow1 : z ^ ((qA - 1 : ℝ) : ℂ) * z ^ (qF : ℂ) = z ^ ((qA + qF - 1 : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hz0]; congr 1; push_cast; ring
    have hpow2 : z ^ (qA : ℂ) * z ^ ((qF - 1 : ℝ) : ℂ) = z ^ ((qA + qF - 1 : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hz0]; congr 1; push_cast; ring
    dsimp only [D₀]
    calc (((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)) *
            (((-2 * Tc * algebraicAmpF d : ℝ) : ℂ) * z ^ (qF : ℂ)) +
          2 * (Tc : ℂ) * ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ)) *
            (((algebraicAmpF d * qF : ℝ) : ℂ) * z ^ ((qF - 1 : ℝ) : ℂ))
        = (((algebraicAmpA d α * qA : ℝ) : ℂ) * ((-2 * Tc * algebraicAmpF d : ℝ) : ℂ)) *
            (z ^ ((qA - 1 : ℝ) : ℂ) * z ^ (qF : ℂ)) +
          (2 * (Tc : ℂ) * (algebraicAmpA d α : ℂ) * ((algebraicAmpF d * qF : ℝ) : ℂ)) *
            (z ^ (qA : ℂ) * z ^ ((qF - 1 : ℝ) : ℂ)) := by ring
      _ = ((-2 * Tc * algebraicAmpA d α * algebraicAmpF d * (qA - qF) : ℝ) : ℂ) *
            z ^ ((qA + qF - 1 : ℝ) : ℂ) := by rw [hpow1, hpow2]; push_cast; ring
  have hN_split : (deriv (LaplaceTransform.laplaceTransform (auxA d α)) z * D +
        2 * (Tc : ℂ) * LaplaceTransform.laplaceTransform (auxA d α) z *
          deriv (LaplaceTransform.laplaceTransform (auxF d)) z) -
      ((-2 * Tc * algebraicAmpA d α * algebraicAmpF d * (qA - qF) : ℝ) : ℂ) *
        z ^ ((qA + qF - 1 : ℝ) : ℂ) =
      (((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)) * ED + EA' * D +
      2 * (Tc : ℂ) * ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ)) * EF' +
      2 * (Tc : ℂ) * EA * deriv (LaplaceTransform.laplaceTransform (auxF d)) z := by
    rw [← hN₀_eq, show LaplaceTransform.laplaceTransform (auxA d α) z =
        (algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) + EA by dsimp [EA]; ring,
      show deriv (LaplaceTransform.laplaceTransform (auxA d α)) z =
        ((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ) + EA' by
        dsimp [EA']; ring,
      show D = D₀ + ED by dsimp [ED]; ring,
      show deriv (LaplaceTransform.laplaceTransform (auxF d)) z =
        ((algebraicAmpF d * qF : ℝ) : ℂ) * z ^ ((qF - 1 : ℝ) : ℂ) + EF' by
        dsimp [EF']; ring]
    ring
  have hz_qA : ‖z‖ ^ qA ≤ ‖z‖ ^ (qF - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hz_pos hz1 (by dsimp [qA, qF]; linarith)
  have ht1 : ‖(((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)) * ED‖ ≤
      (2 * Tc * CF * |algebraicAmpA d α * qA|) * ‖z‖ ^ (qF - 1) := by
    rw [norm_mul]
    calc ‖((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)‖ * ‖ED‖
        ≤ (|algebraicAmpA d α * qA| * ‖z‖ ^ (qA - 1)) * (2 * Tc * CF * ‖z‖) :=
          mul_le_mul (norm_const_mul_cpow_le le_rfl rfl z) hED (norm_nonneg _) (by positivity)
      _ = (2 * Tc * CF * |algebraicAmpA d α * qA|) * (‖z‖ ^ (qA - 1) * ‖z‖) := by ring
      _ = (2 * Tc * CF * |algebraicAmpA d α * qA|) * ‖z‖ ^ qA := by
          rw [rpow_mul_self_eq hz_pos (sub_add_cancel qA 1)]
      _ ≤ _ := by gcongr
  have ht2 : ‖EA' * D‖ ≤ (CA * (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF)) * ‖z‖ ^ (qF - 1) := by
    rw [norm_mul]
    calc ‖EA'‖ * ‖D‖
        ≤ (CA / ‖z‖) * ((2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) * ‖z‖ ^ qF) :=
          mul_le_mul hA_deriv hD_up (norm_nonneg _) (by positivity)
      _ = (CA * (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF)) * (‖z‖ ^ qF * ‖z‖⁻¹) := by ring
      _ = (CA * (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF)) * ‖z‖ ^ (qF - 1) := by
          rw [← Real.rpow_neg_one, rpow_mul_rpow_eq hz_pos (sub_eq_add_neg qF 1).symm]
  have ht3 : ‖2 * (Tc : ℂ) * ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ)) * EF'‖ ≤
      (2 * Tc * |algebraicAmpA d α| * CF) * ‖z‖ ^ (qF - 1) := by
    simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_real, abs_of_pos hTc]
    calc 2 * Tc * (|algebraicAmpA d α| * ‖z‖ ^ qA) * ‖EF'‖
        ≤ 2 * Tc * (|algebraicAmpA d α| * ‖z‖ ^ qA) * CF :=
          mul_le_mul_of_nonneg_left hF_deriv (by positivity)
      _ = (2 * Tc * |algebraicAmpA d α| * CF) * ‖z‖ ^ qA := by ring
      _ ≤ _ := by gcongr
  have ht4 : ‖2 * (Tc : ℂ) * EA * deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖ ≤
      (2 * Tc * CA * (|algebraicAmpF d * qF| + CF)) * ‖z‖ ^ (qF - 1) := by
    simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTc]
    calc 2 * Tc * ‖EA‖ * ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖
        ≤ 2 * Tc * CA * ((|algebraicAmpF d * qF| + CF) * ‖z‖ ^ (qF - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hA_as z hz).1 (mul_nonneg two_pos.le hTc.le))
            hLF'_up (norm_nonneg _) (by positivity)
      _ = (2 * Tc * CA * (|algebraicAmpF d * qF| + CF)) * ‖z‖ ^ (qF - 1) := by ring
  rw [hN_split, show 2 * qF - (-α / 2 + 1) + (-α / 2 - qF) = qF - 1 by ring]
  refine (norm_add4_le _ _ _ _).trans ?_
  calc ‖(((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)) * ED‖ + ‖EA' * D‖ +
        ‖2 * (Tc : ℂ) * ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ)) * EF'‖ +
        ‖2 * (Tc : ℂ) * EA * deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖
      ≤ (2 * Tc * CF * |algebraicAmpA d α * qA| +
          CA * (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) +
          2 * Tc * |algebraicAmpA d α| * CF +
          2 * Tc * CA * (|algebraicAmpF d * qF| + CF)) * ‖z‖ ^ (qF - 1) := by
          rw [add_mul, add_mul, add_mul]; exact add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma volterra_tc_mid_num_diff {d α CF CA : ℝ} (hd_lo : 2 - α < d) (hd4 : d < 4)
    (hα1 : -1 < α) (hα0 : α < 0) (hCF : 0 < CF) (hCA : 0 < CA)
    (hF_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxF d) z -
        ((momentF d 0 : ℂ) + (algebraicAmpF d : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))‖ ≤
        CF * ‖z‖ ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z -
        ((algebraicAmpF d * (d / 2 - 1) : ℝ) : ℂ) * z ^ ((d / 2 - 2 : ℝ) : ℂ)‖ ≤ CF)
    (hA_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z -
        ((momentA d α 0 : ℂ) + (algebraicAmpA d α : ℂ) * z ^ (((d + α) / 2 - 1 : ℝ) : ℂ))‖ ≤
        CA * ‖z‖ ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
        ((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
          z ^ (((d + α) / 2 - 2 : ℝ) : ℂ)‖ ≤ CA)
    {z : ℂ} (hz : 0 < z.re) (hz1 : ‖z‖ ≤ 1) :
    ‖(deriv (LaplaceTransform.laplaceTransform (auxA d α)) z *
        (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) +
      2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxA d α) z *
        deriv (LaplaceTransform.laplaceTransform (auxF d)) z) -
      ((2 * criticalTemp d * momentA d α 0 * algebraicAmpF d * (d / 2 - 1) : ℝ) : ℂ) *
        z ^ (((d / 2 - 1) - 1 : ℝ) : ℂ)‖ ≤
      ((|algebraicAmpA d α * ((d + α) / 2 - 1)| + CA) *
          (2 * criticalTemp d * (-algebraicAmpF d) + 2 * criticalTemp d * CF) +
        2 * criticalTemp d * |momentA d α 0| * CF +
        2 * criticalTemp d * (|algebraicAmpA d α| + CA) *
          (|algebraicAmpF d * (d / 2 - 1)| + CF) + 1) *
        ‖z‖ ^ (2 * (d / 2 - 1) - ((d / 2 - 1) + 1) + min ((d + α) / 2 - 1) (1 - (d / 2 - 1))) := by
  have hd2 : 2 < d := by linarith
  set Tc : ℝ := criticalTemp d
  have hTc : 0 < Tc := criticalTemp_pos hd2
  have hf_pos : 0 < -algebraicAmpF d := neg_pos.mpr (algebraicAmpF_neg hd2 hd4)
  set s : ℝ := d / 2 - 1
  set qA : ℝ := (d + α) / 2 - 1
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hF_deriv : ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z -
      ((algebraicAmpF d * s : ℝ) : ℂ) * z ^ ((s - 1 : ℝ) : ℂ)‖ ≤ CF := by
    rw [show s - 1 = d / 2 - 2 by ring]; exact (hF_as z hz).2
  have hA_deriv : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
      ((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)‖ ≤ CA := by
    rw [show qA - 1 = (d + α) / 2 - 2 by ring]; exact (hA_as z hz).2
  set EA := LaplaceTransform.laplaceTransform (auxA d α) z -
    ((momentA d α 0 : ℂ) + (algebraicAmpA d α : ℂ) * z ^ (qA : ℂ))
  set D := 1 - 2 * (Tc : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z
  set EF' := deriv (LaplaceTransform.laplaceTransform (auxF d)) z -
    ((algebraicAmpF d * s : ℝ) : ℂ) * z ^ ((s - 1 : ℝ) : ℂ)
  have hLA'_up : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ ≤
      (|algebraicAmpA d α * qA| + CA) * ‖z‖ ^ (qA - 1) :=
    norm_sub_cpow_upper hz0 hz1 (by dsimp [qA]; linarith) hCA.le hA_deriv
  have hLF'_up : ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖ ≤
      (|algebraicAmpF d * s| + CF) * ‖z‖ ^ (s - 1) :=
    norm_sub_cpow_upper hz0 hz1 (by dsimp [s]; linarith) hCF.le hF_deriv
  have hD_up : ‖D‖ ≤ (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) * ‖z‖ ^ s :=
    norm_one_sub_two_tc_laplace_auxF_upper hd2 hd4 hCF (fun w hw => (hF_as w hw).1) hz hz1
  have hLA_rem : ‖(algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) + EA‖ ≤
      (|algebraicAmpA d α| + CA) * ‖z‖ ^ qA := by
    have hA1 := (hA_as z hz).1
    rw [sub_add_eq_sub_sub] at hA1
    rw [show (algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) + EA =
      LaplaceTransform.laplaceTransform (auxA d α) z - (momentA d α 0 : ℂ) by dsimp [EA]; ring]
    exact norm_sub_cpow_mul_norm_upper hz0 hz1 (by dsimp [qA]; linarith) hCA.le hA1
  have hN_split : (deriv (LaplaceTransform.laplaceTransform (auxA d α)) z * D +
        2 * (Tc : ℂ) * LaplaceTransform.laplaceTransform (auxA d α) z *
          deriv (LaplaceTransform.laplaceTransform (auxF d)) z) -
      ((2 * Tc * momentA d α 0 * algebraicAmpF d * s : ℝ) : ℂ) * z ^ ((s - 1 : ℝ) : ℂ) =
      deriv (LaplaceTransform.laplaceTransform (auxA d α)) z * D +
      2 * (Tc : ℂ) * (momentA d α 0 : ℂ) * EF' +
      2 * (Tc : ℂ) * ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) + EA) *
        deriv (LaplaceTransform.laplaceTransform (auxF d)) z := by
    rw [show LaplaceTransform.laplaceTransform (auxA d α) z =
        (momentA d α 0 : ℂ) + ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) + EA) by
        dsimp [EA]; ring,
      show deriv (LaplaceTransform.laplaceTransform (auxF d)) z =
        ((algebraicAmpF d * s : ℝ) : ℂ) * z ^ ((s - 1 : ℝ) : ℂ) + EF' by
        dsimp [EF']; ring,
      show ((s - 1 : ℝ) : ℂ) = (s : ℂ) - 1 by push_cast; ring]
    dsimp only [D]; push_cast; ring
  set ε₁ : ℝ := min qA (1 - s)
  have hz_qs : ‖z‖ ^ (qA + s - 1) ≤ ‖z‖ ^ (s - 1 + ε₁) :=
    Real.rpow_le_rpow_of_exponent_ge hz_pos hz1 (by linarith [min_le_left qA (1 - s)])
  have hz_0 : (1 : ℝ) ≤ ‖z‖ ^ (s - 1 + ε₁) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hz_pos hz1
      (show s - 1 + ε₁ ≤ 0 by linarith [min_le_right qA (1 - s)])
  have ht1 : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z * D‖ ≤
      (|algebraicAmpA d α * qA| + CA) * (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) *
        ‖z‖ ^ (s - 1 + ε₁) := by
    rw [norm_mul]
    calc ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ * ‖D‖
        ≤ ((|algebraicAmpA d α * qA| + CA) * ‖z‖ ^ (qA - 1)) *
            ((2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) * ‖z‖ ^ s) :=
          mul_le_mul hLA'_up hD_up (norm_nonneg _) (by positivity)
      _ = (|algebraicAmpA d α * qA| + CA) * (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) *
            (‖z‖ ^ (qA - 1) * ‖z‖ ^ s) := by ring
      _ = (|algebraicAmpA d α * qA| + CA) * (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) *
            ‖z‖ ^ (qA + s - 1) := by
          rw [rpow_mul_rpow_eq hz_pos (by ring : (qA - 1) + s = qA + s - 1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz_qs (by positivity)
  have ht2 : ‖2 * (Tc : ℂ) * (momentA d α 0 : ℂ) * EF'‖ ≤
      (2 * Tc * |momentA d α 0| * CF) * ‖z‖ ^ (s - 1 + ε₁) := by
    simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTc]
    calc 2 * Tc * |momentA d α 0| * ‖EF'‖
        ≤ 2 * Tc * |momentA d α 0| * CF := mul_le_mul_of_nonneg_left hF_deriv (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hz_0
  have ht3 : ‖2 * (Tc : ℂ) * ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) + EA) *
        deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖ ≤
      (2 * Tc * (|algebraicAmpA d α| + CA) * (|algebraicAmpF d * s| + CF)) *
        ‖z‖ ^ (s - 1 + ε₁) := by
    simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTc]
    calc 2 * Tc * ‖(algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) + EA‖ *
          ‖deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖
        ≤ 2 * Tc * ((|algebraicAmpA d α| + CA) * ‖z‖ ^ qA) *
            ((|algebraicAmpF d * s| + CF) * ‖z‖ ^ (s - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLA_rem (mul_nonneg two_pos.le hTc.le))
            hLF'_up (norm_nonneg _) (by positivity)
      _ = (2 * Tc * (|algebraicAmpA d α| + CA) * (|algebraicAmpF d * s| + CF)) *
            (‖z‖ ^ qA * ‖z‖ ^ (s - 1)) := by ring
      _ = (2 * Tc * (|algebraicAmpA d α| + CA) * (|algebraicAmpF d * s| + CF)) *
            ‖z‖ ^ (qA + s - 1) := by
          rw [rpow_mul_rpow_eq hz_pos (by ring : qA + (s - 1) = qA + s - 1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz_qs (by positivity)
  rw [hN_split, show 2 * s - (s + 1) + ε₁ = s - 1 + ε₁ by ring]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  calc ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z * D‖ +
        ‖2 * (Tc : ℂ) * (momentA d α 0 : ℂ) * EF'‖ +
        ‖2 * (Tc : ℂ) * ((algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) + EA) *
          deriv (LaplaceTransform.laplaceTransform (auxF d)) z‖
      ≤ ((|algebraicAmpA d α * qA| + CA) * (2 * Tc * (-algebraicAmpF d) + 2 * Tc * CF) +
          2 * Tc * |momentA d α 0| * CF +
          2 * Tc * (|algebraicAmpA d α| + CA) * (|algebraicAmpF d * s| + CF)) *
          ‖z‖ ^ (s - 1 + ε₁) := by
          rw [add_mul, add_mul]; exact add_le_add (add_le_add ht1 ht2) ht3
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma auxA_annulus_bound_low {d α r₀ CA : ℝ} (hd_hi : d < 2 - α)
    (hr₀ : 0 < r₀) (hCA : 0 ≤ CA)
    (hA_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z -
        (algebraicAmpA d α : ℂ) * z ^ (((d + α) / 2 - 1 : ℝ) : ℂ)‖ ≤ CA ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
        ((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
          z ^ (((d + α) / 2 - 2 : ℝ) : ℂ)‖ ≤ CA / ‖z‖) :
    ∃ MA > 0, ∀ z : ℂ, 0 < z.re → r₀ ≤ ‖z‖ → ‖z‖ ≤ 1 →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z‖ ≤ MA ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ ≤ MA := by
  let qA : ℝ := (d + α) / 2 - 1
  let B₁ : ℝ := CA + |algebraicAmpA d α| * r₀ ^ qA
  let B₂ : ℝ := CA / r₀ + |algebraicAmpA d α * qA| * r₀ ^ (qA - 1)
  refine ⟨max B₁ B₂ + 1, by positivity, fun z hz hzr _ => ⟨?_, ?_⟩⟩
  · have hpow : ‖z‖ ^ qA ≤ r₀ ^ qA :=
      Real.rpow_le_rpow_of_nonpos hr₀ hzr (by dsimp [qA]; linarith)
    have h1 : ‖LaplaceTransform.laplaceTransform (auxA d α) z‖ ≤ B₁ := by
      rw [show LaplaceTransform.laplaceTransform (auxA d α) z =
        (LaplaceTransform.laplaceTransform (auxA d α) z - (algebraicAmpA d α : ℂ) * z ^ (qA : ℂ)) +
          (algebraicAmpA d α : ℂ) * z ^ (qA : ℂ) by ring]
      exact ((norm_add_le _ _).trans (add_le_add (hA_as z hz).1
        (norm_const_mul_cpow_le le_rfl rfl z))).trans (by dsimp [B₁]; gcongr)
    exact h1.trans (by linarith [le_max_left B₁ B₂])
  · have hpow : ‖z‖ ^ (qA - 1) ≤ r₀ ^ (qA - 1) :=
      Real.rpow_le_rpow_of_nonpos hr₀ hzr (by dsimp [qA]; linarith)
    have h2 : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ ≤ B₂ := by
      rw [show deriv (LaplaceTransform.laplaceTransform (auxA d α)) z =
        (deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
          ((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ)) +
          ((algebraicAmpA d α * qA : ℝ) : ℂ) * z ^ ((qA - 1 : ℝ) : ℂ) by ring]
      have hAd := (hA_as z hz).2
      rw [show (d + α) / 2 - 2 = qA - 1 by dsimp [qA]; ring] at hAd
      exact ((norm_add_le _ _).trans (add_le_add hAd
        (norm_const_mul_cpow_le le_rfl rfl z))).trans (by dsimp [B₂, qA]; gcongr)
    exact h2.trans (by linarith [le_max_right B₁ B₂])

private lemma auxA_annulus_bound_mid {d α r₀ CA : ℝ} (hd_lo : 2 - α < d) (hd4 : d < 4)
    (hα0 : α < 0) (hr₀ : 0 < r₀) (hCA : 0 ≤ CA)
    (hA_as : ∀ z : ℂ, 0 < z.re →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z -
        ((momentA d α 0 : ℂ) + (algebraicAmpA d α : ℂ) * z ^ (((d + α) / 2 - 1 : ℝ) : ℂ))‖ ≤
        CA * ‖z‖ ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z -
        ((algebraicAmpA d α * ((d + α) / 2 - 1) : ℝ) : ℂ) *
          z ^ (((d + α) / 2 - 2 : ℝ) : ℂ)‖ ≤ CA) :
    ∃ MA > 0, ∀ z : ℂ, 0 < z.re → r₀ ≤ ‖z‖ → ‖z‖ ≤ 1 →
      ‖LaplaceTransform.laplaceTransform (auxA d α) z‖ ≤ MA ∧
      ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ ≤ MA := by
  set qA : ℝ := (d + α) / 2 - 1 with hqA
  let B₁ : ℝ := CA + (|momentA d α 0| + |algebraicAmpA d α|)
  let B₂ : ℝ := (|algebraicAmpA d α * qA| + CA) * r₀ ^ (qA - 1)
  refine ⟨max B₁ B₂ + 1, by positivity, fun z hz hzr hz1 => ⟨?_, ?_⟩⟩
  · have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    have hA1 := (hA_as z hz).1
    rw [sub_add_eq_sub_sub] at hA1
    have hrem := norm_sub_cpow_mul_norm_upper hz0 hz1 (by linarith) hCA hA1
    have hpow : ‖z‖ ^ qA ≤ 1 := Real.rpow_le_one (norm_nonneg _) hz1 (by linarith)
    have h1 : ‖LaplaceTransform.laplaceTransform (auxA d α) z‖ ≤ B₁ := by
      rw [show LaplaceTransform.laplaceTransform (auxA d α) z =
        (momentA d α 0 : ℂ) + (LaplaceTransform.laplaceTransform (auxA d α) z -
          (momentA d α 0 : ℂ)) by ring]
      refine ((norm_add_le _ _).trans (add_le_add
        ((Complex.norm_real (momentA d α 0)).trans (Real.norm_eq_abs _)).le hrem)).trans ?_
      calc |momentA d α 0| + (|algebraicAmpA d α| + CA) * ‖z‖ ^ qA
          ≤ |momentA d α 0| + (|algebraicAmpA d α| + CA) * 1 := by gcongr
        _ = B₁ := by dsimp [B₁]; ring
    exact h1.trans (by linarith [le_max_left B₁ B₂])
  · have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    have hAd := (hA_as z hz).2
    rw [show (d + α) / 2 - 2 = qA - 1 by ring] at hAd
    have hup := norm_sub_cpow_upper hz0 hz1 (by linarith) hCA hAd
    have hpow : ‖z‖ ^ (qA - 1) ≤ r₀ ^ (qA - 1) :=
      Real.rpow_le_rpow_of_nonpos hr₀ hzr (by linarith)
    have h2 : ‖deriv (LaplaceTransform.laplaceTransform (auxA d α)) z‖ ≤ B₂ :=
      hup.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    exact h2.trans (by linarith [le_max_right B₁ B₂])

section CriticalAsymptoticsMain

/-- Small-$p$ real Laplace asymptotic of the critical Volterra solution $g$ at $T = T_c(d)$
in the low-dimensional regime $2 < d < 2 - \alpha$, $-1 < \alpha < 0$ (eq. (A.12), LHS). -/
theorem tendsto_laplace_volterra_tc_low {d α : ℝ} {g : ℝ → ℝ} (hd2 : 2 < d)
    (hd_hi : d < 2 - α) (hα1 : -1 < α) (hα0 : α < 0)
    (hg : IsVolterraSol d α (criticalTemp d) g) :
    Tendsto (fun p : ℝ => p ^ (-α / 2) * LaplaceTransform.realLaplaceTransform g p)
      (𝓝[>] 0) (𝓝 (-algebraicAmpA d α / (2 * criticalTemp d * algebraicAmpF d))) := by
  have hd4 : d < 4 := by linarith
  have hden_ne : -2 * criticalTemp d * algebraicAmpF d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (criticalTemp_pos hd2).ne')
      (algebraicAmpF_neg hd2 hd4).ne
  have hdiv := (tendsto_laplace_auxA_low hd2 hd_hi hα1 hα0).div
    (tendsto_one_sub_two_tc_laplace_auxF_div hd2 hd4) hden_ne
  rw [show algebraicAmpA d α / (-2 * criticalTemp d * algebraicAmpF d) =
      -algebraicAmpA d α / (2 * criticalTemp d * algebraicAmpF d) by ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [realLaplaceTransform_volterra_of_le_criticalTemp hd2 hα1 hα0
    (criticalTemp_pos hd2).le le_rfl hg hp]
  have hp_eq : p ^ (-α / 2) = p ^ (d / 2 - 1) / p ^ ((d + α) / 2 - 1) := by
    rw [← Real.rpow_sub hp]; congr 1; ring
  have hpF : p ^ (d / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  rw [hp_eq]; simp only [Pi.div_apply]; field_simp [hpF]

/-- Small-$p$ real Laplace asymptotic of the critical Volterra solution $g$ at $T = T_c(d)$
in the intermediate-dimensional regime $2 - \alpha < d < 4$, $-1 < \alpha < 0$
(eq. (A.12), LHS). -/
theorem tendsto_laplace_volterra_tc_mid {d α : ℝ} {g : ℝ → ℝ} (hd_lo : 2 - α < d)
    (hd4 : d < 4) (hα1 : -1 < α) (hα0 : α < 0)
    (hg : IsVolterraSol d α (criticalTemp d) g) :
    Tendsto (fun p : ℝ => p ^ (d / 2 - 1) * LaplaceTransform.realLaplaceTransform g p)
      (𝓝[>] 0) (𝓝 (-momentA d α 0 / (2 * criticalTemp d * algebraicAmpF d))) := by
  have hd2 : 2 < d := by linarith
  have hden_ne : -2 * criticalTemp d * algebraicAmpF d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (criticalTemp_pos hd2).ne')
      (algebraicAmpF_neg hd2 hd4).ne
  have hA_sub := (tendsto_laplace_auxA_sub_momentA_mid hd_lo (by linarith : d < 4 - α)
    hα1 hα0).mul (((Continuous.rpow_const continuous_id fun _ =>
      Or.inr (by linarith : 0 ≤ (d + α) / 2 - 1)).tendsto' 0 0
      (Real.zero_rpow (by linarith))).mono_left nhdsWithin_le_nhds)
  have hA_lim : Tendsto (fun p : ℝ => LaplaceTransform.realLaplaceTransform (auxA d α) p)
      (𝓝[>] 0) (𝓝 (momentA d α 0)) := by
    have h1 := hA_sub.add_const (momentA d α 0)
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    have hp_ne : p ^ ((d + α) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    simp only [id_eq]; field_simp [hp_ne]; ring
  have hdiv := hA_lim.div (tendsto_one_sub_two_tc_laplace_auxF_div hd2 hd4) hden_ne
  rw [show momentA d α 0 / (-2 * criticalTemp d * algebraicAmpF d) =
      -momentA d α 0 / (2 * criticalTemp d * algebraicAmpF d) by ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [realLaplaceTransform_volterra_of_le_criticalTemp hd2 hα1 hα0
    (criticalTemp_pos hd2).le le_rfl hg hp]
  have hpF : p ^ (d / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  simp only [Pi.div_apply]; field_simp [hpF]

/-- Strict positivity of the critical amplitude in the low-dimensional regime
$2 < d < 2 - \alpha$, $-1 < \alpha < 0$. -/
theorem criticalAmpLow_pos {d α : ℝ} (hd2 : 2 < d) (hd_hi : d < 2 - α)
    (hα1 : -1 < α) (hα0 : α < 0) :
    0 < -algebraicAmpA d α /
      (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (-α / 2)) := by
  have hd4 : d < 4 := by linarith
  have hA : 0 < algebraicAmpA d α := algebraicAmpA_pos hd_hi hα1
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  have hF : algebraicAmpF d < 0 := algebraicAmpF_neg hd2 hd4
  have hG : 0 < Real.Gamma (-α / 2) := Real.Gamma_pos_of_pos (div_pos (neg_pos.mpr hα0) two_pos)
  rw [show -algebraicAmpA d α / (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (-α / 2)) =
      algebraicAmpA d α / (2 * criticalTemp d * (-algebraicAmpF d) * Real.Gamma (-α / 2)) by ring]
  exact div_pos hA (mul_pos (mul_pos (mul_pos two_pos hTc) (neg_pos.mpr hF)) hG)

/-- Strict positivity of the critical amplitude in the intermediate-dimensional regime
$2 - \alpha < d < 4$, $-1 < \alpha < 0$. -/
theorem criticalAmpMid_pos {d α : ℝ} (hd_lo : 2 - α < d) (hd4 : d < 4)
    (hα1 : -1 < α) (hα0 : α < 0) :
    0 < -momentA d α 0 /
      (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (d / 2 - 1)) := by
  have hd2 : 2 < d := by linarith
  have hA : 0 < momentA d α 0 := momentA_pos (i := 0) hα1 hα0 (by norm_num; linarith)
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  have hF : algebraicAmpF d < 0 := algebraicAmpF_neg hd2 hd4
  have hG : 0 < Real.Gamma (d / 2 - 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [show -momentA d α 0 / (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (d / 2 - 1)) =
      momentA d α 0 / (2 * criticalTemp d * (-algebraicAmpF d) * Real.Gamma (d / 2 - 1)) by ring]
  exact div_pos hA (mul_pos (mul_pos (mul_pos two_pos hTc) (neg_pos.mpr hF)) hG)

/-- Pointwise long-time asymptotic $t^{1 + \alpha/2} g(t) \to
-a_\alpha / (2 T_c(d) f_d \Gamma(-\alpha/2))$ of the critical Volterra solution at $T = T_c(d)$
for $2 < d < 2 - \alpha$ and $-1 < \alpha < 0$ (eq. (A.12), RHS, with repaired Gamma argument
$-\alpha/2$). -/
theorem tendsto_volterra_tc_low_dim {d α : ℝ} {g : ℝ → ℝ} (hd2 : 2 < d)
    (hd_hi : d < 2 - α) (hα1 : -1 < α) (hα0 : α < 0)
    (hg : IsVolterraSol d α (criticalTemp d) g) :
    Tendsto (fun t : ℝ => t ^ (1 + α / 2) * g t) atTop
      (𝓝 (-algebraicAmpA d α /
        (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (-α / 2)))) := by
  have hd4 : d < 4 := by linarith
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  have hf_neg : algebraicAmpF d < 0 := algebraicAmpF_neg hd2 hd4
  have hf_pos : 0 < -algebraicAmpF d := neg_pos.mpr hf_neg
  have hA_pos : 0 < algebraicAmpA d α := algebraicAmpA_pos hd_hi hα1
  obtain ⟨c₀, hc₀, r₀, ⟨hr₀_pos, hr₀_lt1⟩, hD_lo⟩ :=
    one_sub_two_tc_laplace_auxF_small_z_lower hd2 hd4
  obtain ⟨CF, hCF, hF_as⟩ := laplaceTransform_auxF_small_z_asymp hd2 hd4
  obtain ⟨CA, hCA, hA_as⟩ := laplaceTransform_auxA_small_z_asymp_low hd2 hd_hi hα1 hα0
  obtain ⟨C_hi, hC_hi, δ₀, hδ₀, h_large⟩ :=
    deriv_laplaceTransform_volterra_tc_strip_large hd2 hα1 hα0 hg hr₀_pos hr₀_lt1.le
      (auxA_annulus_bound_low hd_hi hr₀_pos hCA.le hA_as)
  have hq_pos : 0 < (d / 2 - 1) - ((d + α) / 2 - 1) := by linarith
  have hN₀_bd : ∀ z : ℂ, 0 < z.re →
      ‖((-2 * criticalTemp d * algebraicAmpA d α * algebraicAmpF d *
          (((d + α) / 2 - 1) - (d / 2 - 1)) : ℝ) : ℂ) *
        z ^ ((((d + α) / 2 - 1) + (d / 2 - 1) - 1 : ℝ) : ℂ)‖ ≤
      (2 * criticalTemp d * algebraicAmpA d α * (-algebraicAmpF d) *
          ((d / 2 - 1) - ((d + α) / 2 - 1)) + 1) *
        ‖z‖ ^ (2 * (d / 2 - 1) - (-α / 2) - 1) := by
    intro z _
    refine norm_const_mul_cpow_le (le_trans (le_of_eq ?_) (lt_add_one _).le) (by ring) z
    rw [show -2 * criticalTemp d * algebraicAmpA d α * algebraicAmpF d *
        (((d + α) / 2 - 1) - (d / 2 - 1)) =
        -(2 * criticalTemp d * algebraicAmpA d α * (-algebraicAmpF d) *
          ((d / 2 - 1) - ((d + α) / 2 - 1))) by ring,
      abs_neg, abs_of_pos (by positivity)]
  obtain ⟨C_err, hC_err, herr⟩ := quotient_deriv_small_z_error hd2 hd4
    (c := -algebraicAmpA d α / (2 * criticalTemp d * algebraicAmpF d))
    (by positivity) (by positivity) hr₀_lt1.le hc₀ hCF
    (fun z => deriv (LaplaceTransform.laplaceTransform (auxA d α)) z *
        (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) +
      2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxA d α) z *
        deriv (LaplaceTransform.laplaceTransform (auxF d)) z)
    (fun z => 1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z)
    (fun z => ((-2 * criticalTemp d * algebraicAmpA d α * algebraicAmpF d *
        (((d + α) / 2 - 1) - (d / 2 - 1)) : ℝ) : ℂ) *
      z ^ ((((d + α) / 2 - 1) + (d / 2 - 1) - 1 : ℝ) : ℂ))
    (fun z => ((-2 * criticalTemp d * algebraicAmpF d : ℝ) : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))
    (fun _ => rfl) (fun _ => rfl) (fun z hz => (hF_as z hz).1) hD_lo
    (fun z hz => quotient_lead_eq (by ring) (by field_simp [hTc.ne', hf_neg.ne]; ring) hz)
    (fun z hz hzr =>
      volterra_tc_low_num_diff hd2 hd4 hα1 hCF hCA hF_as hA_as hz (hzr.trans hr₀_lt1.le))
    hN₀_bd
  obtain ⟨hg_cont, hg_nn, hg_int⟩ := volterra_tc_basic_props hd2 hα1 hα0 hg
  have hmain := tendsto_rpow_mul_of_deriv_laplaceTransform_asymp hg_cont hg_nn hg_int
    (by linarith : 0 < -α / 2) (by linarith : -α / 2 < 1)
    (-algebraicAmpA d α / (2 * criticalTemp d * algebraicAmpF d))
    hδ₀ hr₀_pos hr₀_lt1.le (ε := min (-α / 2 - (d / 2 - 1)) (1 - (d / 2 - 1)))
    (lt_min (by linarith) (by linarith)) hC_err hC_hi
    (fun z hz hzr => by
      rw [deriv_laplaceTransform_volterra_tc hd2 hα1 hα0 hg hz]
      exact herr z hz hzr)
    h_large
  rw [show (-algebraicAmpA d α / (2 * criticalTemp d * algebraicAmpF d)) / Real.Gamma (-α / 2) =
      -algebraicAmpA d α / (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (-α / 2)) by ring]
    at hmain
  refine hmain.congr fun t => ?_
  rw [show 1 - (-α / 2) = 1 + α / 2 by ring]

/-- Pointwise long-time asymptotic $t^{2 - d/2} g(t) \to
-\mathscr{A}_0 / (2 T_c(d) f_d \Gamma(d/2 - 1))$ of the critical Volterra solution at $T = T_c(d)$
for $2 - \alpha < d < 4$ and $-1 < \alpha < 0$ (eq. (A.12), RHS, with repaired Gamma argument
$d/2 - 1$). -/
theorem tendsto_volterra_tc_mid_dim {d α : ℝ} {g : ℝ → ℝ} (hd_lo : 2 - α < d)
    (hd4 : d < 4) (hα1 : -1 < α) (hα0 : α < 0)
    (hg : IsVolterraSol d α (criticalTemp d) g) :
    Tendsto (fun t : ℝ => t ^ (2 - d / 2) * g t) atTop
      (𝓝 (-momentA d α 0 /
        (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (d / 2 - 1)))) := by
  have hd2 : 2 < d := by linarith
  have hTc : 0 < criticalTemp d := criticalTemp_pos hd2
  have hf_neg : algebraicAmpF d < 0 := algebraicAmpF_neg hd2 hd4
  have hf_pos : 0 < -algebraicAmpF d := neg_pos.mpr hf_neg
  have hmom : 0 < momentA d α 0 := momentA_pos (i := 0) hα1 hα0 (by norm_num; linarith)
  have hs_pos : 0 < d / 2 - 1 := by linarith
  obtain ⟨c₀, hc₀, r₀, ⟨hr₀_pos, hr₀_lt1⟩, hD_lo⟩ :=
    one_sub_two_tc_laplace_auxF_small_z_lower hd2 hd4
  obtain ⟨CF, hCF, hF_as⟩ := laplaceTransform_auxF_small_z_asymp hd2 hd4
  obtain ⟨CA, hCA, hA_as⟩ := laplaceTransform_auxA_small_z_asymp_mid hd_lo hd4 hα1 hα0
  obtain ⟨C_hi, hC_hi, δ₀, hδ₀, h_large⟩ :=
    deriv_laplaceTransform_volterra_tc_strip_large hd2 hα1 hα0 hg hr₀_pos hr₀_lt1.le
      (auxA_annulus_bound_mid hd_lo hd4 hα0 hr₀_pos hCA.le hA_as)
  have hN₀_bd : ∀ z : ℂ, 0 < z.re →
      ‖((2 * criticalTemp d * momentA d α 0 * algebraicAmpF d * (d / 2 - 1) : ℝ) : ℂ) *
        z ^ (((d / 2 - 1) - 1 : ℝ) : ℂ)‖ ≤
      (2 * criticalTemp d * momentA d α 0 * (-algebraicAmpF d) * (d / 2 - 1) + 1) *
        ‖z‖ ^ (2 * (d / 2 - 1) - (d / 2 - 1) - 1) := by
    intro z _
    refine norm_const_mul_cpow_le (le_trans (le_of_eq ?_) (lt_add_one _).le) (by ring) z
    rw [show 2 * criticalTemp d * momentA d α 0 * algebraicAmpF d * (d / 2 - 1) =
        -(2 * criticalTemp d * momentA d α 0 * (-algebraicAmpF d) * (d / 2 - 1)) by ring,
      abs_neg, abs_of_pos (by positivity)]
  obtain ⟨C_err, hC_err, herr⟩ := quotient_deriv_small_z_error hd2 hd4
    (c := -momentA d α 0 / (2 * criticalTemp d * algebraicAmpF d))
    (by positivity) (by positivity) hr₀_lt1.le hc₀ hCF
    (fun z => deriv (LaplaceTransform.laplaceTransform (auxA d α)) z *
        (1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z) +
      2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxA d α) z *
        deriv (LaplaceTransform.laplaceTransform (auxF d)) z)
    (fun z => 1 - 2 * (criticalTemp d : ℂ) * LaplaceTransform.laplaceTransform (auxF d) z)
    (fun z => ((2 * criticalTemp d * momentA d α 0 * algebraicAmpF d * (d / 2 - 1) : ℝ) : ℂ) *
      z ^ (((d / 2 - 1) - 1 : ℝ) : ℂ))
    (fun z => ((-2 * criticalTemp d * algebraicAmpF d : ℝ) : ℂ) * z ^ ((d / 2 - 1 : ℝ) : ℂ))
    (fun _ => rfl) (fun _ => rfl) (fun z hz => (hF_as z hz).1) hD_lo
    (fun z hz => quotient_lead_eq (by ring) (by field_simp [hTc.ne', hf_neg.ne]) hz)
    (fun z hz hzr =>
      volterra_tc_mid_num_diff hd_lo hd4 hα1 hα0 hCF hCA hF_as hA_as hz (hzr.trans hr₀_lt1.le))
    hN₀_bd
  obtain ⟨hg_cont, hg_nn, hg_int⟩ := volterra_tc_basic_props hd2 hα1 hα0 hg
  have hmain := tendsto_rpow_mul_of_deriv_laplaceTransform_asymp hg_cont hg_nn hg_int
    (by linarith : 0 < d / 2 - 1) (by linarith : d / 2 - 1 < 1)
    (-momentA d α 0 / (2 * criticalTemp d * algebraicAmpF d))
    hδ₀ hr₀_pos hr₀_lt1.le
    (ε := min (min ((d + α) / 2 - 1) (1 - (d / 2 - 1))) (1 - (d / 2 - 1)))
    (lt_min (lt_min (by linarith) (by linarith)) (by linarith)) hC_err hC_hi
    (fun z hz hzr => by
      rw [deriv_laplaceTransform_volterra_tc hd2 hα1 hα0 hg hz]
      exact herr z hz hzr)
    h_large
  rw [show (-momentA d α 0 / (2 * criticalTemp d * algebraicAmpF d)) / Real.Gamma (d / 2 - 1) =
      -momentA d α 0 / (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (d / 2 - 1)) by ring]
    at hmain
  refine hmain.congr fun t => ?_
  rw [show 1 - (d / 2 - 1) = 2 - d / 2 by ring]

end CriticalAsymptoticsMain

end Papers.arxiv_2305_18155

end
