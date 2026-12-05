module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Cauchy Integral, Decay at Infinity, and Jump Equivalence (Section 2.3)

This module formalizes the general Cauchy-integral framework of Section 2.3 (,
Eq. `\eqref{E:jump}`) in Martin Costabel's *Convergence of a simple discretization of the finite
Hilbert transformation* (`arXiv:2303.13693v2`):

1. **Cauchy integral** `cauchyIntegral`: $w(z) = \frac{1}{2\pi i}\int_a^b \frac{u(y)}{y - z}\,dy$,
   its unfolding lemma `cauchyIntegral_def`, and holomorphicity on $\mathbb{C} \setminus [a, b]$
   (`differentiableOn_cauchyIntegral`).
2. **Distance bound and $O(|z|^{-1})$ decay at infinity**:
   - `norm_cauchyIntegral_le`: explicit bound in terms of $\mathrm{dist}(z, [a, b])$.
   - `norm_cauchyIntegral_le_inv`: explicit $O(|z|^{-1})$ bound for $|z| \ge 2 \max(|a|, |b|) + 1$.
   - `isBigO_cauchyIntegral_inv`: asymptotic bound $w(z) = O(|z|^{-1})$ along `cobounded ℂ`.
3. **Sokhotski–Plemelj jump equivalence and Möbius branch-cut limits**:
   - `jump_relation_iff_sie`: algebraic equivalence between $(\lambda - 1) w_+ - (\lambda + 1) w_-
     = f$ and $\lambda u - A_\Omega u = f$.
   - `mobius_mem_slitPlane`: for $a \le b$ and $z \notin [a, b]$, $(z - a)/(z - b)$ lies in
     `Complex.slitPlane`.
   - `tendsto_mobius_log_plus` and `tendsto_mobius_log_minus`: upper and lower boundary limits of
     $\log\frac{(x \pm i\varepsilon) - a}{(x \pm i\varepsilon) - b}$ as $\varepsilon \to 0^+$
     for $x \in (a, b)$.

## Main declarations

- `Papers.arxiv_2303_13693.cauchyIntegral`,
  `Papers.arxiv_2303_13693.cauchyIntegral_def`,
  `Papers.arxiv_2303_13693.differentiableOn_cauchyIntegral`,
  `Papers.arxiv_2303_13693.norm_cauchyIntegral_le`,
  `Papers.arxiv_2303_13693.norm_cauchyIntegral_le_inv`,
  `Papers.arxiv_2303_13693.isBigO_cauchyIntegral_inv`,
  `Papers.arxiv_2303_13693.jump_relation_iff_sie`,
  `Papers.arxiv_2303_13693.mobius_mem_slitPlane`,
  `Papers.arxiv_2303_13693.tendsto_mobius_log_plus`,
  `Papers.arxiv_2303_13693.tendsto_mobius_log_minus`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.3
  (, Eq. `\eqref{E:jump}`): all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real Interval
open Complex MeasureTheory Set Filter Topology Bornology

namespace Papers.arxiv_2303_13693

/-! ### 1. Cauchy Integral and Holomorphicity -/

/-- The Cauchy integral $w(z) = \frac{1}{2\pi i}\int_a^b \frac{u(y)}{y - z}\,dy$ for
$z \in \mathbb{C} \setminus [a, b]$. -/
def cauchyIntegral (a b : ℝ) (u : ℝ → ℂ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * ∫ y in a..b, u y / ((y : ℂ) - z)

/-- Unfolding lemma for `cauchyIntegral`. -/
theorem cauchyIntegral_def (a b : ℝ) (u : ℝ → ℂ) (z : ℂ) :
    cauchyIntegral a b u z =
      (1 / (2 * Real.pi * Complex.I)) * ∫ y in a..b, u y / ((y : ℂ) - z) :=
  rfl

/-- Holomorphicity of $w(z)$ on $\mathbb{C} \setminus [a, b]$ for any $u \in L^1(a, b)$ when
$a \le b$. -/
theorem differentiableOn_cauchyIntegral {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℂ}
    (hu : IntervalIntegrable u volume a b) :
    DifferentiableOn ℂ (cauchyIntegral a b u) (Complex.ofReal '' Icc a b)ᶜ := by
  intro z₀ hz₀
  have hcomp : IsCompact (Complex.ofReal '' Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hne : (Complex.ofReal '' Icc a b).Nonempty := ⟨a, mem_image_of_mem _ (left_mem_Icc.mpr hab)⟩
  set d : ℝ := Metric.infDist z₀ (Complex.ofReal '' Icc a b)
  have hd_pos : 0 < d := (hcomp.isClosed.notMem_iff_infDist_pos hne).mp hz₀
  set ε : ℝ := d / 2
  have hε_pos : 0 < ε := half_pos hd_pos
  have hball : Metric.ball z₀ ε ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hε_pos
  have hbound : ∀ y ∈ uIoc a b, ∀ z ∈ Metric.ball z₀ ε, ε ≤ ‖(y : ℂ) - z‖ := by
    intro y hy z hz
    rw [uIoc_of_le hab] at hy
    have hy_mem : (y : ℂ) ∈ Complex.ofReal '' Icc a b :=
      mem_image_of_mem _ (Ioc_subset_Icc_self hy)
    have hdist0 : d ≤ dist z₀ (y : ℂ) := Metric.infDist_le_dist_of_mem hy_mem
    have htri : dist z₀ (y : ℂ) ≤ dist z₀ z + dist z (y : ℂ) := dist_triangle z₀ z (y : ℂ)
    rw [Metric.mem_ball, dist_comm] at hz
    have hdist_eq : dist z (y : ℂ) = ‖(y : ℂ) - z‖ := by rw [dist_comm, dist_eq_norm]
    linarith [show d = 2 * ε by simp only [ε]; ring]
  have hdiff_at : ∀ z ∈ Metric.ball z₀ ε, ∀ y ∈ uIoc a b,
      HasDerivAt (fun w : ℂ ↦ u y / ((y : ℂ) - w)) (u y / ((y : ℂ) - z) ^ 2) z := by
    intro z hz y hy
    have hne0 : (y : ℂ) - z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hbound y hy z hz])
    have hd1 : HasDerivAt (fun w : ℂ ↦ (y : ℂ) - w) (-1) z :=
      (hasDerivAt_id' z).const_sub (y : ℂ)
    have hd2 : HasDerivAt (fun w : ℂ ↦ ((y : ℂ) - w)⁻¹) (-(-1) / ((y : ℂ) - z) ^ 2) z :=
      hd1.inv hne0
    convert hd2.const_mul (u y) using 1
    · rfl
    · field_simp [hne0]
  have hF_meas_of : ∀ z : ℂ,
      AEStronglyMeasurable (fun y : ℝ ↦ u y / ((y : ℂ) - z)) (volume.restrict (uIoc a b)) := by
    intro z
    convert hu.1.aestronglyMeasurable.div₀
      (Complex.continuous_ofReal.sub (continuous_const (y := z))).aestronglyMeasurable using 2
    exact uIoc_of_le hab
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun y : ℝ ↦ u y / ((y : ℂ) - z)) (volume.restrict (uIoc a b)) :=
    Eventually.of_forall hF_meas_of
  have hF'_meas :
      AEStronglyMeasurable (fun y : ℝ ↦ u y / ((y : ℂ) - z₀) ^ 2) (volume.restrict (uIoc a b)) := by
    convert hu.1.aestronglyMeasurable.div₀
      ((Complex.continuous_ofReal.sub (continuous_const (y := z₀))).pow 2).aestronglyMeasurable
      using 2
    exact uIoc_of_le hab
  have h_bound : ∀ᵐ y ∂volume, y ∈ uIoc a b → ∀ z ∈ Metric.ball z₀ ε,
      ‖u y / ((y : ℂ) - z) ^ 2‖ ≤ (ε⁻¹) ^ 2 * ‖u y‖ := by
    refine Eventually.of_forall fun y hy z hz ↦ ?_
    have hb : ε ≤ ‖(y : ℂ) - z‖ := hbound y hy z hz
    have hlow : ε ^ 2 ≤ ‖(y : ℂ) - z‖ ^ 2 := by nlinarith
    have hpos_den : 0 < ‖(y : ℂ) - z‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hε_pos hb)
    rw [norm_div, norm_pow, div_le_iff₀ hpos_den]
    calc ‖u y‖ = (ε⁻¹) ^ 2 * ‖u y‖ * ε ^ 2 := by field_simp [hε_pos.ne']
      _ ≤ (ε⁻¹) ^ 2 * ‖u y‖ * ‖(y : ℂ) - z‖ ^ 2 := by gcongr
  have h_diff : ∀ᵐ y ∂volume, y ∈ uIoc a b → ∀ z ∈ Metric.ball z₀ ε,
      HasDerivAt (fun w : ℂ ↦ u y / ((y : ℂ) - w)) (u y / ((y : ℂ) - z) ^ 2) z :=
    Eventually.of_forall fun y hy z hz ↦ hdiff_at z hz y hy
  have hF_int : IntervalIntegrable (fun y : ℝ ↦ u y / ((y : ℂ) - z₀)) volume a b := by
    rw [intervalIntegrable_iff, uIoc_of_le hab]
    refine (hu.norm.const_mul ε⁻¹).1.mono' (uIoc_of_le hab ▸ hF_meas_of z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy' : y ∈ uIoc a b := by rwa [uIoc_of_le hab]
    have hb : ε ≤ ‖(y : ℂ) - z₀‖ := hbound y hy' z₀ (Metric.mem_ball_self hε_pos)
    have hpos_den : 0 < ‖(y : ℂ) - z₀‖ := lt_of_lt_of_le hε_pos hb
    rw [norm_div, div_le_iff₀ hpos_den]
    calc ‖u y‖ = ε⁻¹ * ‖u y‖ * ε := by field_simp [hε_pos.ne']
      _ ≤ ε⁻¹ * ‖u y‖ * ‖(y : ℂ) - z₀‖ := by gcongr
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y ↦ u y / ((y : ℂ) - z)) (F' := fun z y ↦ u y / ((y : ℂ) - z) ^ 2)
    hball hF_meas hF_int hF'_meas h_bound (hu.norm.const_mul ((ε⁻¹) ^ 2)) h_diff
  exact ((hmain.2.const_mul
    (1 / (2 * Real.pi * Complex.I))).differentiableAt).differentiableWithinAt

/-! ### 2. Distance Bound and Asymptotic Decay at Infinity -/

/-- Distance bound for the Cauchy integral: for $a \le b$ and $z \notin [a, b]$,
$\|w(z)\| \le \frac{\int_a^b \|u(y)\|\,dy}{2\pi\,\mathrm{dist}(z, [a, b])}$. -/
theorem norm_cauchyIntegral_le {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℂ}
    (hu : IntervalIntegrable u volume a b) {z : ℂ} (hz : z ∉ Complex.ofReal '' Icc a b) :
    ‖cauchyIntegral a b u z‖ ≤
      (∫ y in a..b, ‖u y‖) / (2 * Real.pi * Metric.infDist z (Complex.ofReal '' Icc a b)) := by
  have hcomp : IsCompact (Complex.ofReal '' Icc a b) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hne : (Complex.ofReal '' Icc a b).Nonempty := ⟨a, mem_image_of_mem _ (left_mem_Icc.mpr hab)⟩
  set d : ℝ := Metric.infDist z (Complex.ofReal '' Icc a b)
  have hd_pos : 0 < d := (hcomp.isClosed.notMem_iff_infDist_pos hne).mp hz
  rw [cauchyIntegral_def, norm_mul, norm_div, norm_one, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one]
  have hint : ‖∫ y in a..b, u y / ((y : ℂ) - z)‖ ≤ ∫ y in a..b, ‖u y‖ / d := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun y hy ↦ ?_) (hu.norm.div_const d)
    have hy_mem : (y : ℂ) ∈ Complex.ofReal '' Icc a b :=
      mem_image_of_mem _ (Ioc_subset_Icc_self hy)
    have hdist : d ≤ ‖(y : ℂ) - z‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.infDist_le_dist_of_mem hy_mem
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd_pos hdist
  rw [intervalIntegral.integral_div] at hint
  calc (1 / (2 * Real.pi)) * ‖∫ y in a..b, u y / ((y : ℂ) - z)‖
      ≤ (1 / (2 * Real.pi)) * ((∫ y in a..b, ‖u y‖) / d) := by gcongr
    _ = (∫ y in a..b, ‖u y‖) / (2 * Real.pi * d) := by ring

/-- Explicit $O(|z|^{-1})$ bound for the Cauchy integral: when $a \le b$ and
$\|z\| \ge 2 \max(|a|, |b|) + 1$,
$\|w(z)\| \le \frac{\int_a^b \|u(y)\|\,dy}{\pi \|z\|}$. -/
theorem norm_cauchyIntegral_le_inv {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℂ}
    (hu : IntervalIntegrable u volume a b) {z : ℂ} (hz : 2 * max |a| |b| + 1 ≤ ‖z‖) :
    ‖cauchyIntegral a b u z‖ ≤ (∫ y in a..b, ‖u y‖) / (Real.pi * ‖z‖) := by
  set R : ℝ := max |a| |b|
  have hR_nn : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  have hz_pos : 0 < ‖z‖ := by linarith
  have hy_bound : ∀ y ∈ Icc a b, ‖(y : ℂ)‖ ≤ R := by
    intro y hy
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have ha : -R ≤ a := by
      have h1 : -|a| ≤ a := neg_abs_le a
      have h2 : |a| ≤ R := le_max_left _ _
      linarith
    have hb : b ≤ R := (le_abs_self b).trans (le_max_right _ _)
    exact ⟨ha.trans hy.1, hy.2.trans hb⟩
  have hz_not : z ∉ Complex.ofReal '' Icc a b := by
    rintro ⟨y, hy, rfl⟩
    have := hy_bound y hy
    linarith
  have hne : (Complex.ofReal '' Icc a b).Nonempty := ⟨a, mem_image_of_mem _ (left_mem_Icc.mpr hab)⟩
  have hinf : ‖z‖ / 2 ≤ Metric.infDist z (Complex.ofReal '' Icc a b) := by
    refine (Metric.le_infDist hne).2 fun w hw ↦ ?_
    rcases hw with ⟨y, hy, rfl⟩
    have htri : ‖z‖ - ‖(y : ℂ)‖ ≤ dist z (y : ℂ) := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le z (y : ℂ)
    have hyR := hy_bound y hy
    linarith
  have hint_nn : 0 ≤ ∫ y in a..b, ‖u y‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  have hbase := norm_cauchyIntegral_le hab hu hz_not
  have hden_pos : 0 < 2 * Real.pi * (‖z‖ / 2) := by positivity
  calc ‖cauchyIntegral a b u z‖
      ≤ (∫ y in a..b, ‖u y‖) /
          (2 * Real.pi * Metric.infDist z (Complex.ofReal '' Icc a b)) := hbase
    _ ≤ (∫ y in a..b, ‖u y‖) / (2 * Real.pi * (‖z‖ / 2)) := by
          refine div_le_div_of_nonneg_left hint_nn hden_pos ?_
          exact mul_le_mul_of_nonneg_left hinf (by positivity)
    _ = (∫ y in a..b, ‖u y‖) / (Real.pi * ‖z‖) := by ring

private lemma isBigO_cauchyIntegral_inv_of_le {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℂ}
    (hu : IntervalIntegrable u volume a b) :
    cauchyIntegral a b u =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖⁻¹ := by
  refine Asymptotics.IsBigO.of_bound ((∫ y in a..b, ‖u y‖) / Real.pi) ?_
  filter_upwards [eventually_cobounded_le_norm (2 * max |a| |b| + 1)] with z hz
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  calc ‖cauchyIntegral a b u z‖
      ≤ (∫ y in a..b, ‖u y‖) / (Real.pi * ‖z‖) := norm_cauchyIntegral_le_inv hab hu hz
    _ = ((∫ y in a..b, ‖u y‖) / Real.pi) * ‖z‖⁻¹ := by ring

/-- Asymptotic decay $w(z) = O(|z|^{-1})$ as $|z| \to \infty$ for the Cauchy integral of any
interval-integrable function $u$. -/
theorem isBigO_cauchyIntegral_inv {a b : ℝ} {u : ℝ → ℂ}
    (hu : IntervalIntegrable u volume a b) :
    cauchyIntegral a b u =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖⁻¹ := by
  rcases le_total a b with hab | hba
  · exact isBigO_cauchyIntegral_inv_of_le hab hu
  · have heq : cauchyIntegral a b u = fun z : ℂ ↦ -cauchyIntegral b a u z := by
      ext z
      simp only [cauchyIntegral_def, intervalIntegral.integral_symm a b, mul_neg, neg_neg]
    rw [heq]
    exact (isBigO_cauchyIntegral_inv_of_le hba hu.symm).neg_left

/-! ### 3. Jump Equivalence and Möbius Slit-Plane Lemma -/

/-- Equivalence between the Sokhotski–Plemelj jump condition
$(\lambda - 1) w_+ - (\lambda + 1) w_- = f$ and the singular integral equation
$(\lambda I - A_\Omega) u = f$ when $w_+ - w_- = u$ and $w_+ + w_- = A_\Omega u$. -/
theorem jump_relation_iff_sie {lam wPlus wMinus u Au f : ℂ}
    (hsub : wPlus - wMinus = u) (hadd : wPlus + wMinus = Au) :
    (lam - 1) * wPlus - (lam + 1) * wMinus = f ↔ lam * u - Au = f := by
  have hid : (lam - 1) * wPlus - (lam + 1) * wMinus =
      lam * (wPlus - wMinus) - (wPlus + wMinus) := by ring
  rw [hid, hsub, hadd]

/-- For $a \le b$ and $z \in \mathbb{C} \setminus [a, b]$, the Möbius quotient
$\frac{z - a}{z - b}$ lies in the slit plane $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem mobius_mem_slitPlane {a b : ℝ} (hab : a ≤ b) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Icc a b) :
    (z - a) / (z - b) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨hre, him⟩ := hnot
  have hzb : z - b ≠ 0 := by
    intro h0
    apply hz
    refine ⟨b, right_mem_Icc.mpr hab, ?_⟩
    exact (sub_eq_zero.mp h0).symm
  set w : ℂ := (z - a) / (z - b)
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
  have hw_eq' : (z - a) / (z - b) = (w.re : ℂ) := hw_eq
  have hza : z - a = (w.re : ℂ) * (z - b) := (div_eq_iff hzb).mp hw_eq'
  have h1r : 0 < 1 - w.re := by linarith
  have hz_re : z = (((a - w.re * b) / (1 - w.re) : ℝ) : ℂ) := by
    have h1rC : (1 : ℂ) - (w.re : ℂ) ≠ 0 := by exact_mod_cast h1r.ne'
    apply mul_left_cancel₀ h1rC
    push_cast
    field_simp [h1rC]
    linear_combination hza
  apply hz
  refine ⟨(a - w.re * b) / (1 - w.re), ⟨?_, ?_⟩, hz_re.symm⟩
  · rw [le_div_iff₀ h1r]
    nlinarith
  · rw [div_le_iff₀ h1r]
    nlinarith

private lemma mobius_im_sign {a b x ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    (((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)).im < 0 ∧
      0 < (((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)).im := by
  have hden_pos : 0 < (x - b) ^ 2 + ε ^ 2 := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hPlus : (((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)).im =
      -(ε * (b - a)) / ((x - b) ^ 2 + ε ^ 2) := by
    rw [Complex.div_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im]
    ring_nf
  have hMinus : (((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)).im =
      ε * (b - a) / ((x - b) ^ 2 + ε ^ 2) := by
    rw [Complex.div_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
    ring_nf
  exact ⟨hPlus ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hε hba)) hden_pos,
    hMinus ▸ div_pos (mul_pos hε hba) hden_pos⟩

/-- Upper boundary limit of $\log\frac{z - a}{z - b}$ as $z = x + i\varepsilon \to x^+$ for
$x \in (a, b)$: $\lim_{\varepsilon \to 0^+} \log\frac{(x + i\varepsilon) - a}{(x + i\varepsilon)
- b} = \log\frac{x - a}{b - x} - i\pi$. -/
theorem tendsto_mobius_log_plus {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦
        Complex.log (((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi)) := by
  have hab : a < b := hx.1.trans hx.2
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  set r : ℝ := -((x - a) / (b - x))
  have hr_neg : r < 0 := neg_lt_zero.mpr (div_pos hxa hbx)
  have hden0 : ((x : ℂ) + Complex.I * (0 : ℝ) - b) ≠ 0 := by
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    exact_mod_cast (show x - b ≠ 0 by linarith)
  have hq_cont : ContinuousAt
      (fun ε : ℝ ↦ ((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)) 0 :=
    ((continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).sub
      continuousAt_const).div
      ((continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).sub
        continuousAt_const) hden0
  have hq_val0 : ((x : ℂ) + Complex.I * (0 : ℝ) - a) / ((x : ℂ) + Complex.I * (0 : ℝ) - b) =
      (r : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, add_zero, r]
    push_cast
    have hbxC : (b : ℂ) - x ≠ 0 := by exact_mod_cast hbx.ne'
    have hxbC : (x : ℂ) - b ≠ 0 := by exact_mod_cast (show x - b ≠ 0 by linarith)
    field_simp [hbxC, hxbC]
    ring
  have hq_lim : Tendsto
      (fun ε : ℝ ↦ ((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (r : ℂ)) :=
    hq_val0 ▸ hq_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hq_within : Tendsto
      (fun ε : ℝ ↦ ((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin (r : ℂ) {z : ℂ | z.im < 0}) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_lim,
      Eventually.mono self_mem_nhdsWithin fun ε hε ↦ (mobius_im_sign hab hε).1⟩
  have harg : Tendsto (fun ε : ℝ ↦
        (((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)).arg)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-Real.pi)) :=
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (by simpa using hr_neg) (by simp)).comp hq_within
  have hnorm_eq : ‖(r : ℂ)‖ = (x - a) / (b - x) := by
    rw [Complex.norm_real, Real.norm_of_nonpos hr_neg.le]
    simp [r]
  have hnorm_lim : Tendsto (fun ε : ℝ ↦
        Real.log ‖((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)‖)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log ((x - a) / (b - x)))) := by
    have hnorm_ne : ‖(r : ℂ)‖ ≠ 0 := by rw [hnorm_eq]; exact (div_pos hxa hbx).ne'
    have hlog := ((Real.continuousAt_log hnorm_ne).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hq_lim))
    rwa [hnorm_eq] at hlog
  have hcomb : Tendsto (fun ε : ℝ ↦
        (Real.log ‖((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)‖ : ℂ) +
          ((((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)).arg : ℂ) * Complex.I)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((Real.log ((x - a) / (b - x)) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_lim).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg).mul tendsto_const_nhds)
  have htarget : (Real.log ((x - a) / (b - x)) : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I =
      (Real.log ((x - a) / (b - x)) : ℂ) - Complex.I * Real.pi := by
    push_cast; ring
  rw [htarget] at hcomb
  refine hcomb.congr (fun ε ↦ ?_)
  set q : ℂ := ((x : ℂ) + Complex.I * ε - a) / ((x : ℂ) + Complex.I * ε - b)
  calc (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I
      = ((Complex.log q).re : ℂ) + ((Complex.log q).im : ℂ) * Complex.I := by
        rw [Complex.log_re, Complex.log_im]
    _ = Complex.log q := Complex.re_add_im (Complex.log q)

/-- Lower boundary limit of $\log\frac{z - a}{z - b}$ as $z = x - i\varepsilon \to x^-$ for
$x \in (a, b)$: $\lim_{\varepsilon \to 0^+} \log\frac{(x - i\varepsilon) - a}{(x - i\varepsilon)
- b} = \log\frac{x - a}{b - x} + i\pi$. -/
theorem tendsto_mobius_log_minus {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦
        Complex.log (((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi)) := by
  have hab : a < b := hx.1.trans hx.2
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  set r : ℝ := -((x - a) / (b - x))
  have hr_neg : r < 0 := neg_lt_zero.mpr (div_pos hxa hbx)
  have hden0 : ((x : ℂ) - Complex.I * (0 : ℝ) - b) ≠ 0 := by
    simp only [Complex.ofReal_zero, mul_zero, sub_zero]
    exact_mod_cast (show x - b ≠ 0 by linarith)
  have hq_cont : ContinuousAt
      (fun ε : ℝ ↦ ((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)) 0 :=
    ((continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).sub
      continuousAt_const).div
      ((continuousAt_const.sub (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).sub
        continuousAt_const) hden0
  have hq_val0 : ((x : ℂ) - Complex.I * (0 : ℝ) - a) / ((x : ℂ) - Complex.I * (0 : ℝ) - b) =
      (r : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, r]
    push_cast
    have hbxC : (b : ℂ) - x ≠ 0 := by exact_mod_cast hbx.ne'
    have hxbC : (x : ℂ) - b ≠ 0 := by exact_mod_cast (show x - b ≠ 0 by linarith)
    field_simp [hbxC, hxbC]
    ring
  have hq_lim : Tendsto
      (fun ε : ℝ ↦ ((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (r : ℂ)) :=
    hq_val0 ▸ hq_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hq_within : Tendsto
      (fun ε : ℝ ↦ ((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b))
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin (r : ℂ) {z : ℂ | 0 ≤ z.im}) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_lim,
      Eventually.mono self_mem_nhdsWithin fun ε hε ↦ (mobius_im_sign hab hε).2.le⟩
  have harg : Tendsto (fun ε : ℝ ↦
        (((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)).arg)
      (nhdsWithin 0 (Ioi 0)) (𝓝 Real.pi) :=
    (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      (by simpa using hr_neg) (by simp)).comp hq_within
  have hnorm_eq : ‖(r : ℂ)‖ = (x - a) / (b - x) := by
    rw [Complex.norm_real, Real.norm_of_nonpos hr_neg.le]
    simp [r]
  have hnorm_lim : Tendsto (fun ε : ℝ ↦
        Real.log ‖((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)‖)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log ((x - a) / (b - x)))) := by
    have hnorm_ne : ‖(r : ℂ)‖ ≠ 0 := by rw [hnorm_eq]; exact (div_pos hxa hbx).ne'
    have hlog := ((Real.continuousAt_log hnorm_ne).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hq_lim))
    rwa [hnorm_eq] at hlog
  have hcomb : Tendsto (fun ε : ℝ ↦
        (Real.log ‖((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)‖ : ℂ) +
          ((((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)).arg : ℂ) * Complex.I)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((Real.log ((x - a) / (b - x)) : ℂ) + (Real.pi : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_lim).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp harg).mul tendsto_const_nhds)
  have htarget : (Real.log ((x - a) / (b - x)) : ℂ) + (Real.pi : ℂ) * Complex.I =
      (Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi := by ring
  rw [htarget] at hcomb
  refine hcomb.congr (fun ε ↦ ?_)
  set q : ℂ := ((x : ℂ) - Complex.I * ε - a) / ((x : ℂ) - Complex.I * ε - b)
  calc (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I
      = ((Complex.log q).re : ℂ) + ((Complex.log q).im : ℂ) * Complex.I := by
        rw [Complex.log_re, Complex.log_im]
    _ = Complex.log q := Complex.re_add_im (Complex.log q)

end Papers.arxiv_2303_13693
