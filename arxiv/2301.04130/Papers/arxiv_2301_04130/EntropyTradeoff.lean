module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevhen Zolotavkin, Yurii Baryshev, Vitalii
   Lukichov, Jannik Mähn, Stefan Köpsell, "Improving unlinkability in C-ITS: a methodology for
   optimal obfuscation", arXiv:2301.04130 (v1), https://arxiv.org/abs/2301.04130, DOI:
   https://doi.org/10.6084/m9.figshare.21830418. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04130.ObservableStates

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Entropy-Distortion Tradeoff Curve and Two-Point Optimal Obfuscation

Formalizes the second half of Section 4.3 (Corollary 3,
Eqs. (19)–(25)) of Zolotavkin, Baryshev, Lukichov, Mähn,
and Köpsell (`arXiv:2301.04130v1`), establishing:
- optimal minor posterior probability $p_\Delta(x)$ and concave entropy-distortion tradeoff
  curve $F_\Delta(x) = \mathrm{binEntropy}(p_\Delta(x))$ (`optimalMinorPosterior`,
  `entropyDistortionCurve`, `entropyDistortionCurveBits`, `optimalMinorPosterior_sqError`,
  `binEntropy_le_entropyDistortionCurve_of_distortion`);
- first and second derivatives and strict concavity of $F_\Delta(x)$
  (`hasDerivAt_entropyDistortionCurve`, `deriv2_entropyDistortionCurve_eq_and_neg`,
  `strictConcaveOn_entropyDistortionCurve`, `concaveOn_entropyDistortionCurve_Ici`,
  `entropyDistortionCurve_twoPoint_concavity`);
- Corollary 3: universal upper bound `stepUnlinkabilityEntropy_le_maxmin`
  under expected squared-error distortion $\mathbb{E}[D_i] \le \tilde{D}_i$, exact
  achievability via the two-point symmetric obfuscation mechanism (`optMixingAlpha`,
  `optTransRose`, `optTransBlue`, `optTwoPointEmit`, `optTwoPointEmbed`,
  `optTwoPoint_expectedDistortion`, `optTwoPoint_stepUnlinkabilityEntropy`), and the combined
  converse-achievability theorem in bits (`cor_lmbd_02_maxmin_bits`).

## Main declarations

- `optimalMinorPosterior`, `entropyDistortionCurve`, `entropyDistortionCurveBits`,
  `optimalMinorPosterior_sqError`, `binEntropy_le_entropyDistortionCurve_of_distortion`
- `hasDerivAt_entropyDistortionCurve`, `deriv2_entropyDistortionCurve_eq_and_neg`,
  `strictConcaveOn_entropyDistortionCurve`, `concaveOn_entropyDistortionCurve_Ici`,
  `entropyDistortionCurve_twoPoint_concavity`
- `stepUnlinkabilityEntropy_le_maxmin`, `optMixingAlpha`, `optTransRose`, `optTransBlue`,
  `optTwoPointEmit`, `optTwoPointEmbed`, `optTwoPoint_expectedDistortion`,
  `optTwoPoint_stepUnlinkabilityEntropy`, `cor_lmbd_02_maxmin_bits`

## Source correspondence

In `Main.tex` (`arXiv:2301.04130v1`, Section 4.3):
- Eq. (19): `optimalMinorPosterior`, `entropyDistortionCurve`,
  `entropyDistortionCurveBits`, `cor_lmbd_02_maxmin_bits`.
- `Main.tex` first & second derivative equations and Eq. (23):
  `hasDerivAt_entropyDistortionCurve`, `deriv2_entropyDistortionCurve_eq_and_neg`,
  `strictConcaveOn_entropyDistortionCurve`, `entropyDistortionCurve_twoPoint_concavity`.
- Corollary 3, Eq. (25):
  `stepUnlinkabilityEntropy_le_maxmin`, `optMixingAlpha`, `optTransRose`, `optTransBlue`,
  `optTwoPointEmit`, `optTwoPointEmbed`, `optTwoPoint_expectedDistortion`,
  `optTwoPoint_stepUnlinkabilityEntropy`, `cor_lmbd_02_maxmin_bits`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_04130

/-! ### 1. Entropy-Distortion Curve $F_\Delta(x)$ -/

section EntropyDistortion

/-- Optimal minor posterior probability
$$p_\Delta(x) = \frac{\Delta - \sqrt{\Delta^2 - 4 \min\{\max\{0, x\}, \Delta^2 / 4\}}}{2\Delta}
\in [0, 1/2]$$
for $\Delta > 0$ (and $1/2$ for $\Delta \le 0$), matching Eq. `(eqn:maxmin_entr)` and
Section 4.3 (`p_1(x)`). -/
def optimalMinorPosterior (Δ x : ℝ) : ℝ :=
  if Δ ≤ 0 then 1 / 2
  else (Δ - Real.sqrt (Δ ^ 2 - 4 * max 0 (min x (Δ ^ 2 / 4)))) / (2 * Δ)

/-- Concave entropy-distortion tradeoff curve $F_\Delta(x) = \mathrm{binEntropy}(p_\Delta(x))$
in nats. -/
def entropyDistortionCurve (Δ x : ℝ) : ℝ :=
  Real.binEntropy (optimalMinorPosterior Δ x)

/-- Concave entropy-distortion tradeoff curve $F_{\Delta,2}(x) =
\mathrm{binEntropyBits}(p_\Delta(x))$ in bits, matching Eq. `(eqn:maxmin_entr)`. -/
def entropyDistortionCurveBits (Δ x : ℝ) : ℝ :=
  binEntropyBits (optimalMinorPosterior Δ x)

lemma entropyDistortionCurve_def (Δ x : ℝ) :
    entropyDistortionCurve Δ x = Real.binEntropy (optimalMinorPosterior Δ x) := by
  unfold entropyDistortionCurve; rfl

lemma optimalMinorPosterior_of_pos {Δ x : ℝ} (hΔ : 0 < Δ) (hx0 : 0 ≤ x) (hx1 : x ≤ Δ ^ 2 / 4) :
    optimalMinorPosterior Δ x = (Δ - Real.sqrt (Δ ^ 2 - 4 * x)) / (2 * Δ) := by
  simp [optimalMinorPosterior, not_le.mpr hΔ, min_eq_left hx1, max_eq_right hx0]

lemma optimalMinorPosterior_of_nonpos {Δ x : ℝ} (hΔ : Δ ≤ 0) :
    optimalMinorPosterior Δ x = 1 / 2 := by
  simp [optimalMinorPosterior, hΔ]

lemma optimalMinorPosterior_of_ge_quarter {Δ x : ℝ} (hΔ : 0 < Δ) (hx : Δ ^ 2 / 4 ≤ x) :
    optimalMinorPosterior Δ x = 1 / 2 := by
  have hq0 : 0 ≤ Δ ^ 2 / 4 := by positivity
  simp only [optimalMinorPosterior, not_le.mpr hΔ, ↓reduceIte, min_eq_right hx, max_eq_right hq0]
  have hzero : Δ ^ 2 - 4 * (Δ ^ 2 / 4) = 0 := by ring
  rw [hzero, Real.sqrt_zero, sub_zero]
  field_simp [hΔ.ne']

lemma optimalMinorPosterior_nonneg (Δ x : ℝ) :
    0 ≤ optimalMinorPosterior Δ x := by
  by_cases hΔ : Δ ≤ 0
  · simp [optimalMinorPosterior, hΔ]
  · have hΔpos : 0 < Δ := lt_of_not_ge hΔ
    simp only [optimalMinorPosterior, not_le.mpr hΔpos, ↓reduceIte]
    have hm0 : 0 ≤ max 0 (min x (Δ ^ 2 / 4)) := le_max_left 0 _
    have hrad : Δ ^ 2 - 4 * max 0 (min x (Δ ^ 2 / 4)) ≤ Δ ^ 2 := by linarith
    have hsq : Real.sqrt (Δ ^ 2 - 4 * max 0 (min x (Δ ^ 2 / 4))) ≤ Δ :=
      (Real.sqrt_le_iff).mpr ⟨hΔpos.le, hrad⟩
    exact div_nonneg (sub_nonneg.mpr hsq) (by positivity)

lemma optimalMinorPosterior_le_half (Δ x : ℝ) :
    optimalMinorPosterior Δ x ≤ 1 / 2 := by
  by_cases hΔ : Δ ≤ 0
  · simp [optimalMinorPosterior, hΔ]
  · have hΔpos : 0 < Δ := lt_of_not_ge hΔ
    simp only [optimalMinorPosterior, not_le.mpr hΔpos, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.sqrt_nonneg (Δ ^ 2 - 4 * max 0 (min x (Δ ^ 2 / 4)))]

lemma optimalMinorPosterior_mono {Δ x₁ x₂ : ℝ} (hΔ : 0 < Δ) (hx : x₁ ≤ x₂) :
    optimalMinorPosterior Δ x₁ ≤ optimalMinorPosterior Δ x₂ := by
  simp only [optimalMinorPosterior, not_le.mpr hΔ, ↓reduceIte]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hmin : max 0 (min x₁ (Δ ^ 2 / 4)) ≤ max 0 (min x₂ (Δ ^ 2 / 4)) :=
    max_le_max_left 0 (min_le_min_right _ hx)
  have hsq : Real.sqrt (Δ ^ 2 - 4 * max 0 (min x₂ (Δ ^ 2 / 4))) ≤
      Real.sqrt (Δ ^ 2 - 4 * max 0 (min x₁ (Δ ^ 2 / 4))) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Inverse relation between minimal distortion $\Delta^2 p(1 - p)$ and posterior $p \in [0, 1]$:
$$p_\Delta\bigl(\Delta^2 p(1 - p)\bigr) = \min\{p, 1 - p\}.$$ -/
theorem optimalMinorPosterior_sqError {Δ p : ℝ} (hΔ : 0 < Δ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    optimalMinorPosterior Δ (Δ ^ 2 * (p * (1 - p))) = min p (1 - p) := by
  have h0 : 0 ≤ Δ ^ 2 * (p * (1 - p)) :=
    mul_nonneg (sq_nonneg Δ) (mul_nonneg hp0 (sub_nonneg.mpr hp1))
  have hle : Δ ^ 2 * (p * (1 - p)) ≤ Δ ^ 2 / 4 :=
    minCondDistortion_le_quarter (sq_nonneg Δ) p
  rw [optimalMinorPosterior_of_pos hΔ h0 hle]
  rcases le_total p (1 / 2) with hp | hp
  · have hrad : Δ ^ 2 - 4 * (Δ ^ 2 * (p * (1 - p))) = (Δ * (1 - 2 * p)) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (mul_nonneg hΔ.le (by linarith)), min_eq_left (by linarith)]
    field_simp [hΔ.ne']
    ring
  · have hrad : Δ ^ 2 - 4 * (Δ ^ 2 * (p * (1 - p))) = (Δ * (2 * p - 1)) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (mul_nonneg hΔ.le (by linarith)), min_eq_right (by linarith)]
    field_simp [hΔ.ne']
    ring

/-- Any posterior $p \in [0, 1]$ whose distortion budget $d$ satisfies $\Delta^2 p(1 - p) \le d$
has binary entropy bounded above by $F_\Delta(d)$. -/
theorem binEntropy_le_entropyDistortionCurve_of_distortion {Δ p d : ℝ} (hΔ : 0 ≤ Δ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : Δ ^ 2 * (p * (1 - p)) ≤ d) :
    Real.binEntropy p ≤ entropyDistortionCurve Δ d := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · rw [← hΔ0]
    simp only [entropyDistortionCurve, optimalMinorPosterior, le_rfl, ↓reduceIte]
    simpa using Real.binEntropy_le_log_two.trans_eq Real.binEntropy_two_inv.symm
  · have hmin_eq : Real.binEntropy p = Real.binEntropy (min p (1 - p)) := by
      rcases le_total p (1 - p) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, Real.binEntropy_one_sub]
    rw [hmin_eq, entropyDistortionCurve]
    refine Real.binEntropy_strictMonoOn.monotoneOn
      ⟨le_min hp0 (sub_nonneg.mpr hp1), by linarith [min_le_left p (1 - p), min_le_right p (1 - p)]⟩
      ⟨optimalMinorPosterior_nonneg Δ d, by linarith [optimalMinorPosterior_le_half Δ d]⟩ ?_
    rw [← optimalMinorPosterior_sqError hΔpos hp0 hp1]
    exact optimalMinorPosterior_mono hΔpos hd

lemma entropyDistortionCurve_continuous (Δ : ℝ) :
    Continuous (entropyDistortionCurve Δ) := by
  unfold entropyDistortionCurve optimalMinorPosterior
  split_ifs
  · exact continuous_const
  · refine Real.binEntropy_continuous.comp (Continuous.div_const ?_ _)
    exact continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_const.mul (continuous_const.max (continuous_id.min continuous_const)))))

/-- **First derivative of $F_\Delta(x)$ (`Main.tex:541`)**: for $0 < \Delta$ and
$x \in (0, \Delta^2 / 4)$, letting $\theta = \sqrt{\Delta^2 - 4x}$,
$$F_\Delta'(x) = \frac{1}{\Delta \theta} \log\frac{\Delta + \theta}{\Delta - \theta}.$$ -/
theorem hasDerivAt_entropyDistortionCurve {Δ x : ℝ} (hΔ : 0 < Δ) (hx0 : 0 < x)
    (hx1 : x < Δ ^ 2 / 4) :
    HasDerivAt (entropyDistortionCurve Δ)
      (1 / (Δ * Real.sqrt (Δ ^ 2 - 4 * x)) *
        Real.log ((Δ + Real.sqrt (Δ ^ 2 - 4 * x)) / (Δ - Real.sqrt (Δ ^ 2 - 4 * x)))) x := by
  set θ := Real.sqrt (Δ ^ 2 - 4 * x)
  have hrad_pos : 0 < Δ ^ 2 - 4 * x := by linarith
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hrad_pos
  have hθ_sq : θ ^ 2 = Δ ^ 2 - 4 * x := Real.sq_sqrt hrad_pos.le
  have hθ_lt_Δ : θ < Δ := by nlinarith [sq_nonneg (Δ - θ)]
  have hΔ_sub_θ_pos : 0 < Δ - θ := sub_pos.mpr hθ_lt_Δ
  have hΔ_add_θ_pos : 0 < Δ + θ := add_pos hΔ hθ_pos
  let p : ℝ → ℝ := fun t ↦ (Δ - Real.sqrt (Δ ^ 2 - 4 * t)) / (2 * Δ)
  have hp_deriv : HasDerivAt p (1 / (Δ * θ)) x := by
    have h1 : HasDerivAt (fun t ↦ Δ ^ 2 - 4 * t) (-4) x := by
      simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).const_sub (Δ ^ 2)
    have h2 : HasDerivAt (fun t ↦ Real.sqrt (Δ ^ 2 - 4 * t)) (-4 / (2 * θ)) x :=
      HasDerivAt.sqrt h1 hrad_pos.ne'
    have h3 : HasDerivAt p (-(-4 / (2 * θ)) / (2 * Δ)) x :=
      (h2.const_sub Δ).div_const (2 * Δ)
    refine h3.congr_deriv ?_
    field_simp [hΔ.ne', hθ_pos.ne']
    ring
  have hpx_pos : 0 < p x := by
    dsimp [p]; exact div_pos hΔ_sub_θ_pos (by positivity)
  have hpx_lt_one : p x < 1 := by
    dsimp [p]; rw [div_lt_one (by positivity)]; linarith
  have hbin : HasDerivAt Real.binEntropy (Real.log (1 - p x) - Real.log (p x)) (p x) :=
    Real.hasDerivAt_binEntropy hpx_pos.ne' hpx_lt_one.ne
  have hcomp : HasDerivAt (fun t ↦ Real.binEntropy (p t))
      ((Real.log (1 - p x) - Real.log (p x)) * (1 / (Δ * θ))) x :=
    hbin.comp x hp_deriv
  have hev : (fun t ↦ Real.binEntropy (p t)) =ᶠ[nhds x] entropyDistortionCurve Δ := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    simp [entropyDistortionCurve, optimalMinorPosterior_of_pos hΔ ht.1.le ht.2.le, p]
  have hlog_eq : Real.log (1 - p x) - Real.log (p x) =
      Real.log ((Δ + θ) / (Δ - θ)) := by
    have h1p : 1 - p x = (Δ + θ) / (2 * Δ) := by
      dsimp [p]; field_simp [hΔ.ne']; ring
    have hp_eq : p x = (Δ - θ) / (2 * Δ) := rfl
    rw [h1p, hp_eq, ← Real.log_div (div_pos hΔ_add_θ_pos (by positivity)).ne'
      (div_pos hΔ_sub_θ_pos (by positivity)).ne']
    congr 1
    field_simp [hΔ.ne', hΔ_sub_θ_pos.ne']
  rw [hlog_eq, mul_comm] at hcomp
  exact hcomp.congr_of_eventuallyEq hev.symm

private lemma log_ratio_lt_harmonic {Δ θ : ℝ} (hΔ : 0 < Δ) (hθ0 : 0 < θ) (hθΔ : θ < Δ) :
    Real.log ((Δ + θ) / (Δ - θ)) < θ * (1 / (Δ + θ) + 1 / (Δ - θ)) := by
  let g : ℝ → ℝ := fun u ↦ u * (1 / (Δ + u) + 1 / (Δ - u)) - Real.log ((Δ + u) / (Δ - u))
  have hg_mono : StrictMonoOn g (Ico 0 Δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 Δ) ?_ ?_
    · intro u hu
      have hu1 : 0 < Δ + u := by linarith [hu.1]
      have hu2 : 0 < Δ - u := sub_pos.mpr hu.2
      refine ((continuousAt_id.mul ((continuousAt_const.div (continuousAt_const.add continuousAt_id)
        hu1.ne').add (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        hu2.ne'))).sub ?_).continuousWithinAt
      exact ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hu2.ne').log (div_pos hu1 hu2).ne'
    · intro u hu
      rw [interior_Ico] at hu
      have hu0 : 0 < u := hu.1
      have huΔ : u < Δ := hu.2
      have hu1 : 0 < Δ + u := add_pos hΔ hu0
      have hu2 : 0 < Δ - u := sub_pos.mpr huΔ
      have hd1 : HasDerivAt (fun t ↦ 1 / (Δ + t)) (-1 / (Δ + u) ^ 2) u := by
        have hq := (hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id u).const_add Δ) hu1.ne'
        refine hq.congr_deriv ?_
        simp only [id_eq]
        field_simp [hu1.ne']
        ring
      have hd2 : HasDerivAt (fun t ↦ 1 / (Δ - t)) (1 / (Δ - u) ^ 2) u := by
        have hsub : HasDerivAt (fun t ↦ Δ - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub Δ
        have hq := (hasDerivAt_const u (1 : ℝ)).div hsub hu2.ne'
        refine hq.congr_deriv ?_
        field_simp [hu2.ne']
        ring
      have hd_ratio : HasDerivAt (fun t ↦ (Δ + t) / (Δ - t))
          (2 * Δ / (Δ - u) ^ 2) u := by
        have hsub : HasDerivAt (fun t ↦ Δ - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub Δ
        have hq := ((hasDerivAt_id u).const_add Δ).div hsub hu2.ne'
        refine hq.congr_deriv ?_
        dsimp only [id_eq]
        ring
      have hd_log : HasDerivAt (fun t ↦ Real.log ((Δ + t) / (Δ - t)))
          (1 / (Δ + u) + 1 / (Δ - u)) u := by
        have hl := hd_ratio.log (div_pos hu1 hu2).ne'
        refine hl.congr_deriv ?_
        field_simp [hu1.ne', hu2.ne']
        ring
      have hd_g : HasDerivAt g (4 * Δ * u ^ 2 / ((Δ + u) ^ 2 * (Δ - u) ^ 2)) u := by
        have hm := ((hasDerivAt_id u).mul (hd1.add hd2)).sub hd_log
        refine hm.congr_deriv ?_
        dsimp only [id_eq, Pi.add_apply]
        field_simp [hu1.ne', hu2.ne']
        ring
      rw [hd_g.deriv]
      positivity
  have h0 : g 0 = 0 := by simp [g, div_self hΔ.ne']
  have hlt := hg_mono ⟨le_rfl, hΔ⟩ ⟨hθ0.le, hθΔ⟩ hθ0
  rw [h0] at hlt
  dsimp [g] at hlt
  linarith

/-- **Second derivative of $F_\Delta(x)$ (`Main.tex:542`)**: for $0 < \Delta$ and
$x \in (0, \Delta^2 / 4)$, letting $\theta = \sqrt{\Delta^2 - 4x}$,
$$F_\Delta''(x) = -\frac{2}{\Delta \theta^2}\left(\frac{1}{\Delta + \theta} +
\frac{1}{\Delta - \theta} - \frac{1}{\theta}\log\left(\frac{\Delta + \theta}{\Delta - \theta}\right)
\right) < 0.$$ -/
theorem deriv2_entropyDistortionCurve_eq_and_neg {Δ x : ℝ} (hΔ : 0 < Δ) (hx0 : 0 < x)
    (hx1 : x < Δ ^ 2 / 4) :
    let θ := Real.sqrt (Δ ^ 2 - 4 * x)
    deriv^[2] (entropyDistortionCurve Δ) x =
      -2 / (Δ * θ ^ 2) * (1 / (Δ + θ) + 1 / (Δ - θ) - 1 / θ * Real.log ((Δ + θ) / (Δ - θ))) ∧
    deriv^[2] (entropyDistortionCurve Δ) x < 0 := by
  intro θ
  have hrad_pos : 0 < Δ ^ 2 - 4 * x := by linarith
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hrad_pos
  have hθ_sq : θ ^ 2 = Δ ^ 2 - 4 * x := Real.sq_sqrt hrad_pos.le
  have hθ_lt_Δ : θ < Δ := by nlinarith [sq_nonneg (Δ - θ)]
  have hΔ_sub_θ_pos : 0 < Δ - θ := sub_pos.mpr hθ_lt_Δ
  have hΔ_add_θ_pos : 0 < Δ + θ := add_pos hΔ hθ_pos
  let f₁ : ℝ → ℝ := fun t ↦
    1 / (Δ * Real.sqrt (Δ ^ 2 - 4 * t)) *
      Real.log ((Δ + Real.sqrt (Δ ^ 2 - 4 * t)) / (Δ - Real.sqrt (Δ ^ 2 - 4 * t)))
  have hev : deriv (entropyDistortionCurve Δ) =ᶠ[nhds x] f₁ := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact (hasDerivAt_entropyDistortionCurve hΔ ht.1 ht.2).deriv
  have hθ_deriv : HasDerivAt (fun t ↦ Real.sqrt (Δ ^ 2 - 4 * t)) (-2 / θ) x := by
    have h1 : HasDerivAt (fun t ↦ Δ ^ 2 - 4 * t) (-4) x := by
      simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).const_sub (Δ ^ 2)
    have h2 := HasDerivAt.sqrt h1 hrad_pos.ne'
    refine h2.congr_deriv ?_
    dsimp only [θ]
    field_simp [hθ_pos.ne']
    ring
  have hd_pref : HasDerivAt (fun t ↦ 1 / (Δ * Real.sqrt (Δ ^ 2 - 4 * t)))
      (2 / (Δ * θ ^ 3)) x := by
    have hq := (hasDerivAt_const x (1 : ℝ)).div (hθ_deriv.const_mul Δ) (mul_pos hΔ hθ_pos).ne'
    refine hq.congr_deriv ?_
    dsimp only [θ]
    field_simp [hΔ.ne', hθ_pos.ne']
    ring
  have hd_ratio : HasDerivAt
      (fun t ↦ (Δ + Real.sqrt (Δ ^ 2 - 4 * t)) / (Δ - Real.sqrt (Δ ^ 2 - 4 * t)))
      (-4 * Δ / (θ * (Δ - θ) ^ 2)) x := by
    have hq := (hθ_deriv.const_add Δ).div (hθ_deriv.const_sub Δ) hΔ_sub_θ_pos.ne'
    refine hq.congr_deriv ?_
    dsimp only [θ]
    field_simp [hθ_pos.ne', hΔ_sub_θ_pos.ne']
    ring
  have hd_log : HasDerivAt
      (fun t ↦ Real.log ((Δ + Real.sqrt (Δ ^ 2 - 4 * t)) / (Δ - Real.sqrt (Δ ^ 2 - 4 * t))))
      (-4 * Δ / (θ * (Δ + θ) * (Δ - θ))) x := by
    have hl := hd_ratio.log (div_pos hΔ_add_θ_pos hΔ_sub_θ_pos).ne'
    refine hl.congr_deriv ?_
    change -4 * Δ / (θ * (Δ - θ) ^ 2) / ((Δ + θ) / (Δ - θ)) =
      -4 * Δ / (θ * (Δ + θ) * (Δ - θ))
    field_simp [hθ_pos.ne', hΔ_add_θ_pos.ne', hΔ_sub_θ_pos.ne']
  have hd_f₁ : HasDerivAt f₁
      (-2 / (Δ * θ ^ 2) *
        (1 / (Δ + θ) + 1 / (Δ - θ) - 1 / θ * Real.log ((Δ + θ) / (Δ - θ)))) x := by
    have hm := hd_pref.mul hd_log
    refine hm.congr_deriv ?_
    change 2 / (Δ * θ ^ 3) * Real.log ((Δ + θ) / (Δ - θ)) +
        1 / (Δ * θ) * (-4 * Δ / (θ * (Δ + θ) * (Δ - θ))) =
      -2 / (Δ * θ ^ 2) *
        (1 / (Δ + θ) + 1 / (Δ - θ) - 1 / θ * Real.log ((Δ + θ) / (Δ - θ)))
    field_simp [hΔ.ne', hθ_pos.ne', hΔ_add_θ_pos.ne', hΔ_sub_θ_pos.ne']
    ring
  have hderiv2 : deriv^[2] (entropyDistortionCurve Δ) x =
      -2 / (Δ * θ ^ 2) *
        (1 / (Δ + θ) + 1 / (Δ - θ) - 1 / θ * Real.log ((Δ + θ) / (Δ - θ))) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hev.deriv_eq, hd_f₁.deriv]
  refine ⟨hderiv2, ?_⟩
  rw [hderiv2]
  have hlog := log_ratio_lt_harmonic hΔ hθ_pos hθ_lt_Δ
  have hbracket : 0 < 1 / (Δ + θ) + 1 / (Δ - θ) - 1 / θ * Real.log ((Δ + θ) / (Δ - θ)) := by
    have : 1 / θ * Real.log ((Δ + θ) / (Δ - θ)) < 1 / (Δ + θ) + 1 / (Δ - θ) := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hθ_pos]
      linarith
    linarith
  have hneg : -2 / (Δ * θ ^ 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact mul_neg_of_neg_of_pos hneg hbracket

/-- Strict concavity of $F_\Delta(x)$ on $[0, \Delta^2 / 4]$ for $\Delta > 0$. -/
theorem strictConcaveOn_entropyDistortionCurve {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) (Δ ^ 2 / 4)) (entropyDistortionCurve Δ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (Δ ^ 2 / 4))
    (entropyDistortionCurve_continuous Δ).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact (deriv2_entropyDistortionCurve_eq_and_neg hΔ hx.1 hx.2).2

/-- Global concavity of $F_\Delta(x)$ on $[0, \infty)$ for all $\Delta \ge 0$. -/
theorem concaveOn_entropyDistortionCurve_Ici {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (entropyDistortionCurve Δ) := by
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · rw [← hΔ0]
    have hconst : entropyDistortionCurve 0 = fun _ ↦ Real.log 2 := by
      ext x
      simp [entropyDistortionCurve, optimalMinorPosterior, Real.binEntropy_two_inv]
    rw [hconst]
    exact concaveOn_const _ (convex_Ici 0)
  · have hmono : MonotoneOn (entropyDistortionCurve Δ) (Ici 0) := by
      intro x₁ _ x₂ _ hle
      exact Real.binEntropy_strictMonoOn.monotoneOn
        ⟨optimalMinorPosterior_nonneg Δ x₁, by linarith [optimalMinorPosterior_le_half Δ x₁]⟩
        ⟨optimalMinorPosterior_nonneg Δ x₂, by linarith [optimalMinorPosterior_le_half Δ x₂]⟩
        (optimalMinorPosterior_mono hΔpos hle)
    have hsat : ∀ x ≥ Δ ^ 2 / 4,
        entropyDistortionCurve Δ x = entropyDistortionCurve Δ (Δ ^ 2 / 4) := by
      intro x hx
      simp [entropyDistortionCurve, optimalMinorPosterior_of_ge_quarter hΔpos hx,
        optimalMinorPosterior_of_ge_quarter hΔpos le_rfl]
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set M := Δ ^ 2 / 4
    have hM0 : 0 ≤ M := by positivity
    set x' := min x M
    set y' := min y M
    have hx' : x' ∈ Icc (0 : ℝ) M := ⟨le_min hx hM0, min_le_right _ _⟩
    have hy' : y' ∈ Icc (0 : ℝ) M := ⟨le_min hy hM0, min_le_right _ _⟩
    have hfx : entropyDistortionCurve Δ x = entropyDistortionCurve Δ x' := by
      rcases le_total x M with h | h
      · simp [x', min_eq_left h]
      · simp [x', min_eq_right h, hsat x h]
    have hfy : entropyDistortionCurve Δ y = entropyDistortionCurve Δ y' := by
      rcases le_total y M with h | h
      · simp [y', min_eq_left h]
      · simp [y', min_eq_right h, hsat y h]
    have hcomb_le : a * x' + b * y' ≤ a * x + b * y :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    have hcomb_nonneg : 0 ≤ a * x' + b * y' :=
      add_nonneg (mul_nonneg ha hx'.1) (mul_nonneg hb hy'.1)
    rw [hfx, hfy]
    have hcc := (strictConcaveOn_entropyDistortionCurve hΔpos).concaveOn.2 hx' hy' ha hb hab
    simp only [smul_eq_mul] at hcc
    exact hcc.trans
      (hmono hcomb_nonneg (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) hcomb_le)

/-- **Two-point concavity inequality (`eqn:cond_04`)**:
$$\alpha F_\Delta(x) + (1 - \alpha) F_\Delta\!\left(\frac{\tilde{D}_i - \alpha x}{1 - \alpha}\right)
\le F_\Delta(\tilde{D}_i).$$ -/
theorem entropyDistortionCurve_twoPoint_concavity {Δ α x D_tilde : ℝ} (hΔ : 0 ≤ Δ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hx : 0 ≤ x) (hrem : 0 ≤ D_tilde - α * x) :
    α * entropyDistortionCurve Δ x +
      (1 - α) * entropyDistortionCurve Δ ((D_tilde - α * x) / (1 - α)) ≤
    entropyDistortionCurve Δ D_tilde := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hy : 0 ≤ (D_tilde - α * x) / (1 - α) := div_nonneg hrem h1α.le
  have hcomb : α * x + (1 - α) * ((D_tilde - α * x) / (1 - α)) = D_tilde := by
    field_simp [h1α.ne']; ring
  have hcc := (concaveOn_entropyDistortionCurve_Ici hΔ).2 hx hy hα0 h1α.le (add_sub_cancel α 1)
  simp only [smul_eq_mul, hcomb] at hcc
  exact hcc

/-- **Corollary `cor:lmbd_02` (upper bound / converse, Eq. `(eqn:maxmin_entr)`)**:
For any pure hidden state $x = (x^A, x^B)$ in an inner product space $E$, any order-mixing
probability $\varphi \in (0, 1/2]$, and any finite emission channel `emit : E × E → PMF Y`
with observable coordinates `obsPos : Y → E × E` satisfying expected squared-error distortion
$\mathbb{E}[D_i] \le \tilde{D}_i$, the single-step unlinkability entropy satisfies
$$H(\ell_i \mid \mathbf{Y}_i, \delta_x) \le \mathrm{binEntropy}(\nu_i), \qquad
\nu_i = \min\left\{\varphi, \frac{\Delta_i -
\sqrt{\Delta_i^2 - 4\min\{\tilde{D}_i, \Delta_i^2/4\}}}{2\Delta_i}\right\}.$$ -/
theorem stepUnlinkabilityEntropy_le_maxmin {Y E : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ_half : φ ≤ 1 / 2)
    (emit : E × E → PMF Y) (obsPos : Y → E × E) {D_tilde : ℝ} (hD0 : 0 ≤ D_tilde)
    (hdist : expectedStepDistortion (fun u y ↦ sqErrorDist u (obsPos y)) x φ emit ≤ D_tilde) :
    let Δ := Real.sqrt (sqErrorDist (labelledState .rose x) (labelledState .blue x))
    let ν := min φ (optimalMinorPosterior Δ D_tilde)
    stepUnlinkabilityEntropy (fun _ : Unit ↦ x) hφ0 (hφ_half.trans (by norm_num))
      (PMF.pure ()) emit ≤ Real.binEntropy ν := by
  intro Δ ν
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  have hΔsq_nonneg : 0 ≤ sqErrorDist (labelledState .rose x) (labelledState .blue x) :=
    sqErrorDist_nonneg _ _
  have hΔ_nonneg : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔ_sq : Δ ^ 2 = sqErrorDist (labelledState .rose x) (labelledState .blue x) :=
    Real.sq_sqrt hΔsq_nonneg
  have hstep : stepUnlinkabilityEntropy (fun _ : Unit ↦ x) hφ0 hφ1 (PMF.pure ()) emit =
      ∑ y : Y, pureObsMarginalReal x φ emit y *
        Real.binEntropy (purePosteriorRoseReal x φ emit y) := by
    rw [stepUnlinkabilityEntropy_eq_sum_binEntropy]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pureObsMarginalReal_eq, purePosteriorRoseReal_eq]
  rw [hstep]
  have hw_nonneg : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ pureObsMarginalReal x φ emit y :=
    fun y _ ↦ pureObsMarginalReal_nonneg x hφ0 hφ1 emit y
  have hw_sum : ∑ y ∈ (Finset.univ : Finset Y), pureObsMarginalReal x φ emit y = 1 :=
    sum_pureObsMarginalReal x φ emit
  have hle_φ : ∑ y : Y, pureObsMarginalReal x φ emit y *
      Real.binEntropy (purePosteriorRoseReal x φ emit y) ≤ Real.binEntropy φ := by
    have hp_mem : ∀ y ∈ (Finset.univ : Finset Y),
        purePosteriorRoseReal x φ emit y ∈ Icc (0 : ℝ) 1 := by
      intro y _
      rw [purePosteriorRoseReal_eq]
      exact ⟨posteriorRoseReal_nonneg _ hφ0 hφ1 _ _ y, posteriorRoseReal_le_one _ hφ0 hφ1 _ _ y⟩
    have hjen := Real.strictConcave_binEntropy.concaveOn.le_map_sum hw_nonneg hw_sum hp_mem
    simp only [smul_eq_mul, sum_pureObsMarginalReal_mul_posteriorRose x hφ0 hφ1 emit] at hjen
    exact hjen
  have hle_curve : ∑ y : Y, pureObsMarginalReal x φ emit y *
      Real.binEntropy (purePosteriorRoseReal x φ emit y) ≤ entropyDistortionCurve Δ D_tilde := by
    let d_min : Y → ℝ := fun y ↦ Δ ^ 2 *
      (purePosteriorRoseReal x φ emit y * (1 - purePosteriorRoseReal x φ emit y))
    have hd_nonneg : ∀ y ∈ (Finset.univ : Finset Y), d_min y ∈ Ici (0 : ℝ) := by
      intro y _
      dsimp [d_min]
      have hp0 : 0 ≤ purePosteriorRoseReal x φ emit y := by
        rw [purePosteriorRoseReal_eq]; exact posteriorRoseReal_nonneg _ hφ0 hφ1 _ _ y
      have hp1 : purePosteriorRoseReal x φ emit y ≤ 1 := by
        rw [purePosteriorRoseReal_eq]; exact posteriorRoseReal_le_one _ hφ0 hφ1 _ _ y
      exact mul_nonneg (sq_nonneg Δ) (mul_nonneg hp0 (sub_nonneg.mpr hp1))
    have hterm_le : ∀ y : Y,
        pureObsMarginalReal x φ emit y * Real.binEntropy (purePosteriorRoseReal x φ emit y) ≤
          pureObsMarginalReal x φ emit y * entropyDistortionCurve Δ (d_min y) := by
      intro y
      have hp0 : 0 ≤ purePosteriorRoseReal x φ emit y := by
        rw [purePosteriorRoseReal_eq]; exact posteriorRoseReal_nonneg _ hφ0 hφ1 _ _ y
      have hp1 : purePosteriorRoseReal x φ emit y ≤ 1 := by
        rw [purePosteriorRoseReal_eq]; exact posteriorRoseReal_le_one _ hφ0 hφ1 _ _ y
      exact mul_le_mul_of_nonneg_left
        (binEntropy_le_entropyDistortionCurve_of_distortion hΔ_nonneg hp0 hp1 le_rfl)
        (pureObsMarginalReal_nonneg x hφ0 hφ1 emit y)
    have hjen := (concaveOn_entropyDistortionCurve_Ici hΔ_nonneg).le_map_sum
      hw_nonneg hw_sum hd_nonneg
    simp only [smul_eq_mul] at hjen
    have hsum_d : ∑ y : Y, pureObsMarginalReal x φ emit y * d_min y ≤ D_tilde := by
      refine le_trans ?_ hdist
      rw [expectedStepDistortion_def]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hs : pureObsMarginalReal x φ emit y = 0
      · simp [hs]
      · have hp0 : 0 ≤ purePosteriorRoseReal x φ emit y := by
          rw [purePosteriorRoseReal_eq]; exact posteriorRoseReal_nonneg _ hφ0 hφ1 _ _ y
        have hp1 : purePosteriorRoseReal x φ emit y ≤ 1 := by
          rw [purePosteriorRoseReal_eq]; exact posteriorRoseReal_le_one _ hφ0 hφ1 _ _ y
        have h1p : 1 - purePosteriorRoseReal x φ emit y = purePosteriorBlueReal x φ emit y := by
          rw [purePosteriorRoseReal_def, purePosteriorBlueReal_def, one_sub_div hs,
            pureObsMarginalReal_def]
          ring
        refine mul_le_mul_of_nonneg_left ?_ (pureObsMarginalReal_nonneg x hφ0 hφ1 emit y)
        dsimp [d_min]
        rw [hΔ_sq, condStateDistortion_def, ← h1p]
        exact generalCondDistortion_ge x (obsPos y) hp0 hp1
    have hmono : MonotoneOn (entropyDistortionCurve Δ) (Ici 0) := by
      intro a _ b _ hab
      rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔpos
      · rw [← hΔ0]
        simp [entropyDistortionCurve, optimalMinorPosterior]
      · exact Real.binEntropy_strictMonoOn.monotoneOn
          ⟨optimalMinorPosterior_nonneg Δ a, by linarith [optimalMinorPosterior_le_half Δ a]⟩
          ⟨optimalMinorPosterior_nonneg Δ b, by linarith [optimalMinorPosterior_le_half Δ b]⟩
          (optimalMinorPosterior_mono hΔpos hab)
    have hsum_d_nonneg : 0 ≤ ∑ y : Y, pureObsMarginalReal x φ emit y * d_min y :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (pureObsMarginalReal_nonneg x hφ0 hφ1 emit y)
        (hd_nonneg y (Finset.mem_univ y))
    exact (Finset.sum_le_sum fun y _ ↦ hterm_le y).trans
      (hjen.trans (hmono hsum_d_nonneg hD0 hsum_d))
  rcases le_total φ (optimalMinorPosterior Δ D_tilde) with hle | hle
  · have hν : ν = φ := min_eq_left hle
    rw [hν]; exact hle_φ
  · have hν : ν = optimalMinorPosterior Δ D_tilde := min_eq_right hle
    rw [hν]; exact hle_curve

/-! ### 2. Two-Point Optimal Mechanism (`eqn:cond_03`, `eqn:cond_alpha`, `eqn:cor_concl`) -/

/-- Optimal mixing weight $\alpha = \frac{\varphi + \nu_i - 1}{2\nu_i - 1} \in [0, 1]$ from
Eq. `(eqn:cond_alpha)` (with $\alpha = 1/2$ at the removable boundary $\nu_i = 1/2$). -/
def optMixingAlpha (φ ν : ℝ) : ℝ :=
  if ν = 1 / 2 then 1 / 2 else (φ + ν - 1) / (2 * ν - 1)

/-- Conditional transition probability
$\Pr(\mathbf{Y}_i = \mathbf{y}_1^{(i)} \mid \ell_i = \mathcal{R}) =
\frac{\nu_i}{\varphi} \alpha$ from Eq. `(eqn:cor_concl)`. -/
def optTransRose (φ ν : ℝ) : ℝ :=
  ν * optMixingAlpha φ ν / φ

/-- Conditional transition probability
$\Pr(\mathbf{Y}_i = \mathbf{y}_1^{(i)} \mid \ell_i = \mathcal{B}) =
\frac{1 - \nu_i}{1 - \varphi} \alpha$ from Eq. `(eqn:cor_concl)`. -/
def optTransBlue (φ ν : ℝ) : ℝ :=
  (1 - ν) * optMixingAlpha φ ν / (1 - φ)

lemma optMixingAlpha_def (φ ν : ℝ) :
    optMixingAlpha φ ν = if ν = 1 / 2 then 1 / 2 else (φ + ν - 1) / (2 * ν - 1) := by
  unfold optMixingAlpha; rfl

lemma optTransRose_def (φ ν : ℝ) :
    optTransRose φ ν = ν * optMixingAlpha φ ν / φ := by
  unfold optTransRose; rfl

lemma optTransBlue_def (φ ν : ℝ) :
    optTransBlue φ ν = (1 - ν) * optMixingAlpha φ ν / (1 - φ) := by
  unfold optTransBlue; rfl

lemma optMixingAlpha_nonneg {φ ν : ℝ} (hφ_half : φ ≤ 1 / 2) (hνφ : ν ≤ φ) :
    0 ≤ optMixingAlpha φ ν := by
  unfold optMixingAlpha
  split_ifs with hhalf
  · norm_num
  · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne (hνφ.trans hφ_half) hhalf
    have hnum : φ + ν - 1 ≤ 0 := by linarith
    have hden : 2 * ν - 1 < 0 := by linarith
    exact div_nonneg_of_nonpos hnum hden.le

lemma optMixingAlpha_le_one {φ ν : ℝ} (hφ_half : φ ≤ 1 / 2) (hνφ : ν ≤ φ) :
    optMixingAlpha φ ν ≤ 1 := by
  unfold optMixingAlpha
  split_ifs with hhalf
  · norm_num
  · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne (hνφ.trans hφ_half) hhalf
    have hden : 2 * ν - 1 < 0 := by linarith
    rw [div_le_iff_of_neg hden]
    linarith

lemma optTransRose_nonneg {φ ν : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν)
    (hνφ : ν ≤ φ) :
    0 ≤ optTransRose φ ν :=
  div_nonneg (mul_nonneg hν0 (optMixingAlpha_nonneg hφ_half hνφ)) hφ0.le

lemma optTransRose_le_one {φ ν : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν)
    (hνφ : ν ≤ φ) :
    optTransRose φ ν ≤ 1 := by
  rw [optTransRose, div_le_one hφ0]
  nlinarith [optMixingAlpha_nonneg hφ_half hνφ, optMixingAlpha_le_one hφ_half hνφ]

lemma optTransBlue_nonneg {φ ν : ℝ} (hφ_half : φ ≤ 1 / 2) (hνφ : ν ≤ φ) :
    0 ≤ optTransBlue φ ν := by
  have h1φ : 0 < 1 - φ := by linarith
  have h1ν : 0 ≤ 1 - ν := by linarith
  exact div_nonneg (mul_nonneg h1ν (optMixingAlpha_nonneg hφ_half hνφ)) h1φ.le

lemma optTransBlue_le_one {φ ν : ℝ} (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    optTransBlue φ ν ≤ 1 := by
  have h1φ : 0 < 1 - φ := by linarith
  rw [optTransBlue, div_le_one h1φ]
  unfold optMixingAlpha
  split_ifs with hhalf
  · subst hhalf
    have hφ_eq : φ = 1 / 2 := le_antisymm hφ_half hνφ
    subst hφ_eq
    norm_num
  · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne (hνφ.trans hφ_half) hhalf
    have hden : 2 * ν - 1 < 0 := by linarith
    have hnum_le : (1 - ν) * ((φ + ν - 1) / (2 * ν - 1)) ≤ 1 - φ := by
      rw [← mul_div_assoc, div_le_iff_of_neg hden]
      have hdiff : (1 - ν) * (φ + ν - 1) - (1 - φ) * (2 * ν - 1) = ν * (φ - ν) := by ring
      have hnonneg : 0 ≤ ν * (φ - ν) := mul_nonneg hν0 (sub_nonneg.mpr hνφ)
      linarith
    exact hnum_le

lemma optMixingAlpha_identity {φ ν : ℝ} (hφ_half : φ ≤ 1 / 2) (hνφ : ν ≤ φ) :
    optMixingAlpha φ ν * ν + (1 - optMixingAlpha φ ν) * (1 - ν) = φ := by
  unfold optMixingAlpha
  split_ifs with hhalf
  · subst hhalf
    have hφ_eq : φ = 1 / 2 := le_antisymm hφ_half hνφ
    linarith
  · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne (hνφ.trans hφ_half) hhalf
    have hden : 2 * ν - 1 ≠ 0 := by linarith
    have hden' : ν * 2 - 1 ≠ 0 := by linarith
    field_simp [hden, hden']
    ring

private def bernoulliFin2 (p : ℝ) : PMF (Fin 2) :=
  let q := max 0 (min 1 p)
  PMF.ofFintype (fun j : Fin 2 ↦ if j = 0 then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    have hq0 : 0 ≤ q := le_max_left 0 _
    have hq1 : q ≤ 1 := max_le zero_le_one (min_le_left 1 p)
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

private lemma bernoulliFin2_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliFin2 p 0).toReal = p := by
  have hq : max 0 (min 1 p) = p := (max_eq_right (le_min zero_le_one hp0)).trans (min_eq_right hp1)
  simp [bernoulliFin2, hq, ENNReal.toReal_ofReal hp0]

private lemma bernoulliFin2_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliFin2 p 1).toReal = 1 - p := by
  have hq : max 0 (min 1 p) = p := (max_eq_right (le_min zero_le_one hp0)).trans (min_eq_right hp1)
  simp [bernoulliFin2, hq, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Binary emission kernel `optTwoPointEmit x φ ν : E × E → PMF (Fin 2)` realizing
Eq. `(eqn:cor_concl)` on the two canonical observable states (`0 ↦ y_1^{(i)}`, `1 ↦ y_2^{(i)}`). -/
def optTwoPointEmit {E : Type*} [DecidableEq E] (x : E × E) (φ ν : ℝ) : E × E → PMF (Fin 2) :=
  fun u ↦
    if u = labelledState .rose x then bernoulliFin2 (optTransRose φ ν)
    else if u = labelledState .blue x then bernoulliFin2 (optTransBlue φ ν)
    else bernoulliFin2 (1 / 2)

/-- Embedding of the two canonical observable states (`0 ↦ y_1^{(i)}`, `1 ↦ y_2^{(i)}`) into
$E \times E$, matching Figure 3. -/
def optTwoPointEmbed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E × E) (ν : ℝ) :
    Fin 2 → E × E
  | 0 => optObsPoint1 x ν
  | 1 => optObsPoint2 x ν

@[simp] lemma optTwoPointEmbed_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E × E) (ν : ℝ) :
    optTwoPointEmbed x ν 0 = optObsPoint1 x ν := by
  unfold optTwoPointEmbed; rfl

@[simp] lemma optTwoPointEmbed_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E × E) (ν : ℝ) :
    optTwoPointEmbed x ν 1 = optObsPoint2 x ν := by
  unfold optTwoPointEmbed; rfl

lemma optTwoPointEmit_rose_zero {E : Type*} [DecidableEq E] (x : E × E) {φ ν : ℝ}
    (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    (optTwoPointEmit x φ ν (labelledState .rose x) 0).toReal = optTransRose φ ν := by
  simp only [optTwoPointEmit, ↓reduceIte]
  exact bernoulliFin2_zero (optTransRose_nonneg hφ0 hφ_half hν0 hνφ)
    (optTransRose_le_one hφ0 hφ_half hν0 hνφ)

lemma optTwoPointEmit_rose_one {E : Type*} [DecidableEq E] (x : E × E) {φ ν : ℝ}
    (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    (optTwoPointEmit x φ ν (labelledState .rose x) 1).toReal = 1 - optTransRose φ ν := by
  simp only [optTwoPointEmit, ↓reduceIte]
  exact bernoulliFin2_one (optTransRose_nonneg hφ0 hφ_half hν0 hνφ)
    (optTransRose_le_one hφ0 hφ_half hν0 hνφ)

lemma optTwoPointEmit_blue_zero {E : Type*} [DecidableEq E] {x : E × E} (hne : x.1 ≠ x.2)
    {φ ν : ℝ} (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    (optTwoPointEmit x φ ν (labelledState .blue x) 0).toReal = optTransBlue φ ν := by
  have hne_state : labelledState .blue x ≠ labelledState .rose x := by
    intro h
    have hfst := congrArg Prod.fst h
    rw [labelledState_blue, labelledState_rose] at hfst
    exact hne hfst.symm
  simp only [optTwoPointEmit, hne_state, ↓reduceIte]
  exact bernoulliFin2_zero (optTransBlue_nonneg hφ_half hνφ)
    (optTransBlue_le_one hφ_half hν0 hνφ)

lemma optTwoPointEmit_blue_one {E : Type*} [DecidableEq E] {x : E × E} (hne : x.1 ≠ x.2)
    {φ ν : ℝ} (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    (optTwoPointEmit x φ ν (labelledState .blue x) 1).toReal = 1 - optTransBlue φ ν := by
  have hne_state : labelledState .blue x ≠ labelledState .rose x := by
    intro h
    have hfst := congrArg Prod.fst h
    rw [labelledState_blue, labelledState_rose] at hfst
    exact hne hfst.symm
  simp only [optTwoPointEmit, hne_state, ↓reduceIte]
  exact bernoulliFin2_one (optTransBlue_nonneg hφ_half hνφ)
    (optTransBlue_le_one hφ_half hν0 hνφ)

lemma optTwoPoint_marginal_zero {E : Type*} [DecidableEq E] {x : E × E} (hne : x.1 ≠ x.2)
    {φ ν : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    pureObsMarginalReal x φ (optTwoPointEmit x φ ν) 0 = optMixingAlpha φ ν := by
  have h1φ : 1 - φ ≠ 0 := by linarith
  rw [pureObsMarginalReal_def, pureObsRoseReal_def, pureObsBlueReal_def,
    optTwoPointEmit_rose_zero x hφ0 hφ_half hν0 hνφ,
    optTwoPointEmit_blue_zero hne hφ_half hν0 hνφ, optTransRose, optTransBlue]
  field_simp [hφ0.ne', h1φ]
  ring

lemma optTwoPoint_marginal_one {E : Type*} [DecidableEq E] {x : E × E} (hne : x.1 ≠ x.2)
    {φ ν : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    pureObsMarginalReal x φ (optTwoPointEmit x φ ν) 1 = 1 - optMixingAlpha φ ν := by
  have h1φ : 1 - φ ≠ 0 := by linarith
  rw [pureObsMarginalReal_def, pureObsRoseReal_def, pureObsBlueReal_def,
    optTwoPointEmit_rose_one x hφ0 hφ_half hν0 hνφ,
    optTwoPointEmit_blue_one hne hφ_half hν0 hνφ, optTransRose, optTransBlue]
  field_simp [hφ0.ne', h1φ]
  ring

/-- **Exact expected distortion of the two-point optimal mechanism (`cor:lmbd_02`)**:
for $x^A \neq x^B$, $\varphi \in (0, 1/2]$, and $\nu \in [0, \varphi]$, the two-point mechanism
`optTwoPointEmit x φ ν` with points `optTwoPointEmbed x ν` incurs expected squared-error
distortion $\Delta^2 \nu(1 - \nu)$. -/
theorem optTwoPoint_expectedDistortion {E : Type*} [DecidableEq E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E × E} (hne : x.1 ≠ x.2) {φ ν : ℝ} (hφ0 : 0 < φ)
    (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hνφ : ν ≤ φ) :
    expectedStepDistortion (fun u j ↦ sqErrorDist u (optTwoPointEmbed x ν j)) x φ
      (optTwoPointEmit x φ ν) =
      sqErrorDist (labelledState .rose x) (labelledState .blue x) * (ν * (1 - ν)) := by
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  have h1φ : 1 - φ ≠ 0 := by linarith
  rw [expectedStepDistortion_eq_joint _ x hφ0.le hφ1, Fin.sum_univ_two]
  simp only [pureObsRoseReal_def, pureObsBlueReal_def,
    optTwoPointEmit_rose_zero x hφ0 hφ_half hν0 hνφ,
    optTwoPointEmit_rose_one x hφ0 hφ_half hν0 hνφ,
    optTwoPointEmit_blue_zero hne hφ_half hν0 hνφ,
    optTwoPointEmit_blue_one hne hφ_half hν0 hνφ,
    optTwoPointEmbed, optObsPoint1_def, optObsPoint2_def,
    sqErrorDist_labelledState_rose_segmentObsState,
    sqErrorDist_labelledState_blue_segmentObsState, optTransRose, optTransBlue]
  have hα : optMixingAlpha φ ν * (1 - 2 * ν) = 1 - φ - ν := by
    linarith [optMixingAlpha_identity hφ_half hνφ]
  set α := optMixingAlpha φ ν
  set Δsq := sqErrorDist (labelledState .rose x) (labelledState .blue x)
  have hsimp : ν * α / φ * φ * ((1 - ν) ^ 2 * Δsq) +
        (1 - ν) * α / (1 - φ) * (1 - φ) * ((1 - (1 - ν)) ^ 2 * Δsq) +
      ((1 - ν * α / φ) * φ * (ν ^ 2 * Δsq) +
        (1 - (1 - ν) * α / (1 - φ)) * (1 - φ) * ((1 - ν) ^ 2 * Δsq)) =
      Δsq * (-(α * (1 - 2 * ν)) * (1 - 2 * ν) + φ * ν ^ 2 + (1 - φ) * (1 - ν) ^ 2) := by
    field_simp [hφ0.ne', h1φ]
    ring
  rw [hsimp, hα]
  ring

/-- **Exact unlinkability entropy of the two-point optimal mechanism (`cor:lmbd_02`)**:
for $x^A \neq x^B$, $\varphi \in (0, 1/2]$, and $\nu \in [0, \varphi]$, the single-step
conditional entropy of `optTwoPointEmit x φ ν` equals $\mathrm{binEntropy}(\nu)$ nats. -/
theorem optTwoPoint_stepUnlinkabilityEntropy {E : Type*} [DecidableEq E] {x : E × E}
    (hne : x.1 ≠ x.2) {φ ν : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2) (hν0 : 0 ≤ ν)
    (hνφ : ν ≤ φ) :
    stepUnlinkabilityEntropy (fun _ : Unit ↦ x) hφ0.le (hφ_half.trans (by norm_num))
      (PMF.pure ()) (optTwoPointEmit x φ ν) = Real.binEntropy ν := by
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  rw [stepUnlinkabilityEntropy_eq_sum_binEntropy, Fin.sum_univ_two]
  simp only [← pureObsMarginalReal_eq, ← purePosteriorRoseReal_eq,
    optTwoPoint_marginal_zero hne hφ0 hφ_half hν0 hνφ,
    optTwoPoint_marginal_one hne hφ0 hφ_half hν0 hνφ]
  have hp0 : purePosteriorRoseReal x φ (optTwoPointEmit x φ ν) 0 = ν := by
    rw [purePosteriorRoseReal_def, optTwoPoint_marginal_zero hne hφ0 hφ_half hν0 hνφ,
      pureObsRoseReal_def, optTwoPointEmit_rose_zero x hφ0 hφ_half hν0 hνφ, optTransRose]
    by_cases hα0 : optMixingAlpha φ ν = 0
    · unfold optMixingAlpha at hα0
      split_ifs at hα0 with hhalf
      · norm_num at hα0
      · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne (hνφ.trans hφ_half) hhalf
        have hden : 2 * ν - 1 ≠ 0 := by linarith
        have hnum : φ + ν - 1 = 0 := (div_eq_zero_iff.mp hα0).resolve_right hden
        linarith
    · field_simp [hφ0.ne', hα0]
  have hp1 : (1 - optMixingAlpha φ ν) *
      Real.binEntropy (purePosteriorRoseReal x φ (optTwoPointEmit x φ ν) 1) =
      (1 - optMixingAlpha φ ν) * Real.binEntropy (1 - ν) := by
    by_cases hα1 : optMixingAlpha φ ν = 1
    · simp [hα1]
    · have h1α : 1 - optMixingAlpha φ ν ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
      have hpost1 : purePosteriorRoseReal x φ (optTwoPointEmit x φ ν) 1 = 1 - ν := by
        rw [purePosteriorRoseReal_def, optTwoPoint_marginal_one hne hφ0 hφ_half hν0 hνφ,
          pureObsRoseReal_def, optTwoPointEmit_rose_one x hφ0 hφ_half hν0 hνφ, optTransRose]
        have hα := optMixingAlpha_identity hφ_half hνφ
        field_simp [hφ0.ne', h1α]
        linarith
      rw [hpost1]
  rw [hp0, hp1, Real.binEntropy_one_sub]
  ring

/-- **Combined converse and achievability in bits (`cor:lmbd_02`, `eqn:maxmin_entr`)**:
for any pure hidden state $x = (x^A, x^B)$ in an inner product space $E$, any order-mixing
probability $\varphi \in (0, 1/2]$, and any distortion budget $\tilde{D}_i \ge 0$, letting
$\Delta_i = \sqrt{d(\tilde{\mathbf{X}}_{i,\mathcal{R}}, \tilde{\mathbf{X}}_{i,\mathcal{B}})}$ and
$\nu_i = \min\{\varphi, p_{\Delta_i}(\tilde{D}_i)\}$:
1. *(Converse)* Every finite emission channel `emit : E × E → PMF Y` with observable
   coordinates `obsPos : Y → E × E` and expected squared-error distortion $\le \tilde{D}_i$ has
   single-step unlinkability entropy at most $H_2(\nu_i)$ bits.
2. *(Achievability)* Whenever $x^A \neq x^B$, the two-point mechanism `optTwoPointEmit x φ ν`
   with points `optTwoPointEmbed x ν` satisfies expected squared-error distortion $\le \tilde{D}_i$
   (with equality whenever $\tilde{D}_i \le \Delta_i^2 \varphi(1 - \varphi)$) and achieves
   single-step unlinkability entropy equal to $H_2(\nu_i)$ bits.
3. *(Base-2 formula)* $H_2(\nu_i) = -\nu_i \log_2 \nu_i - (1 - \nu_i) \log_2 (1 - \nu_i)$. -/
theorem cor_lmbd_02_maxmin_bits {E : Type*} [DecidableEq E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E × E) {φ : ℝ} (hφ0 : 0 < φ) (hφ_half : φ ≤ 1 / 2)
    {D_tilde : ℝ} (hD0 : 0 ≤ D_tilde) :
    let Δ := Real.sqrt (sqErrorDist (labelledState .rose x) (labelledState .blue x))
    let ν := min φ (optimalMinorPosterior Δ D_tilde)
    (∀ {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
      (emit : E × E → PMF Y) (obsPos : Y → E × E),
      expectedStepDistortion (fun u y ↦ sqErrorDist u (obsPos y)) x φ emit ≤ D_tilde →
      natToBits (stepUnlinkabilityEntropy (fun _ : Unit ↦ x) hφ0.le (hφ_half.trans (by norm_num))
        (PMF.pure ()) emit) ≤ binEntropyBits ν) ∧
    (x.1 ≠ x.2 →
      expectedStepDistortion (fun u j ↦ sqErrorDist u (optTwoPointEmbed x ν j)) x φ
        (optTwoPointEmit x φ ν) ≤ D_tilde ∧
      (D_tilde ≤ sqErrorDist (labelledState .rose x) (labelledState .blue x) * (φ * (1 - φ)) →
        expectedStepDistortion (fun u j ↦ sqErrorDist u (optTwoPointEmbed x ν j)) x φ
          (optTwoPointEmit x φ ν) = D_tilde) ∧
      natToBits (stepUnlinkabilityEntropy (fun _ : Unit ↦ x) hφ0.le (hφ_half.trans (by norm_num))
        (PMF.pure ()) (optTwoPointEmit x φ ν)) = binEntropyBits ν) ∧
    binEntropyBits ν = -ν * Real.logb 2 ν - (1 - ν) * Real.logb 2 (1 - ν) := by
  intro Δ ν
  have hφ1 : φ ≤ 1 := hφ_half.trans (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, binEntropyBits_eq_logb ν⟩
  · intro Y _ _ _ emit obsPos hdist
    rw [natToBits_def, binEntropyBits_def]
    exact div_le_div_of_nonneg_right
      (stepUnlinkabilityEntropy_le_maxmin x hφ0.le hφ_half emit obsPos hD0 hdist) hlog2.le
  · intro hne
    have hν0 : 0 ≤ ν := le_min hφ0.le (optimalMinorPosterior_nonneg Δ D_tilde)
    have hνφ : ν ≤ φ := min_le_left φ (optimalMinorPosterior Δ D_tilde)
    have hΔsq_pos : 0 < sqErrorDist (labelledState .rose x) (labelledState .blue x) := by
      rw [sqErrorDist_labelledState]
      have hnorm : 0 < ‖x.1 - x.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hΔsq_pos
    have hΔ_sq : Δ ^ 2 = sqErrorDist (labelledState .rose x) (labelledState .blue x) :=
      Real.sq_sqrt hΔsq_pos.le
    set p_opt := optimalMinorPosterior Δ D_tilde
    have hp_opt0 : 0 ≤ p_opt := optimalMinorPosterior_nonneg Δ D_tilde
    have hp_opt_half : p_opt ≤ 1 / 2 := optimalMinorPosterior_le_half Δ D_tilde
    have hp_opt_dist :
        sqErrorDist (labelledState .rose x) (labelledState .blue x) * (p_opt * (1 - p_opt)) =
        min D_tilde (Δ ^ 2 / 4) := by
      set m := min D_tilde (Δ ^ 2 / 4)
      have hm0 : 0 ≤ m := le_min hD0 (by positivity)
      have hm1 : m ≤ Δ ^ 2 / 4 := min_le_right _ _
      have hp_eq : p_opt = (Δ - Real.sqrt (Δ ^ 2 - 4 * m)) / (2 * Δ) := by
        dsimp [p_opt]
        simp only [optimalMinorPosterior, not_le.mpr hΔ_pos, ↓reduceIte, m, max_eq_right hm0]
      set θ := Real.sqrt (Δ ^ 2 - 4 * m)
      have hθ_sq : θ ^ 2 = Δ ^ 2 - 4 * m := Real.sq_sqrt (by linarith)
      rw [← hΔ_sq, hp_eq]
      have hprod :
          ((Δ - θ) / (2 * Δ)) * (1 - (Δ - θ) / (2 * Δ)) = (Δ ^ 2 - θ ^ 2) / (4 * Δ ^ 2) := by
        field_simp [hΔ_pos.ne']
        ring
      rw [hprod, hθ_sq]
      field_simp [hΔ_pos.ne']
      ring
    have hdist_eq := optTwoPoint_expectedDistortion hne hφ0 hφ_half hν0 hνφ
    refine ⟨?_, ?_, ?_⟩
    · rw [hdist_eq]
      have hmono : ν * (1 - ν) ≤ p_opt * (1 - p_opt) := by
        have hνp : ν ≤ p_opt := min_le_right φ p_opt
        nlinarith [hνφ.trans hφ_half]
      exact (mul_le_mul_of_nonneg_left hmono hΔsq_pos.le).trans
        (hp_opt_dist.le.trans (min_le_left _ _))
    · intro hD_le
      have hD_le' : D_tilde ≤ Δ ^ 2 * (φ * (1 - φ)) := by rwa [hΔ_sq]
      have hp_le_φ : p_opt ≤ φ := by
        have h1 := optimalMinorPosterior_mono hΔ_pos hD_le'
        rw [optimalMinorPosterior_sqError hΔ_pos hφ0.le hφ1, min_eq_left (by linarith)] at h1
        exact h1
      have hν_eq : ν = p_opt := min_eq_right hp_le_φ
      have hD_quarter : D_tilde ≤ Δ ^ 2 / 4 :=
        hD_le'.trans (minCondDistortion_le_quarter (sq_nonneg Δ) φ)
      rw [hdist_eq, hν_eq, hp_opt_dist, min_eq_left hD_quarter]
    · rw [natToBits_def, binEntropyBits_def,
        optTwoPoint_stepUnlinkabilityEntropy hne hφ0 hφ_half hν0 hνφ]

end EntropyDistortion

end Papers.arxiv_2301_04130
