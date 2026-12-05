module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09207.ScoreDensityBounds

import PaperLib.Data.Nat.DoubleFactorial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sub-Gaussianity of Univariate and Conditional Scores (`thm:scoresubg`)

Formalization of Theorem 4 and Appendix C.1 from Harvey Klyne and
Rajen D. Shah, *Average partial effect estimation using double machine learning*
(`main_aos.tex`): zero score mean, double-factorial even score
moment bounds, general (`2 * C`, parameter `√(2 * C)`) and symmetric (`C`, parameter `√C`)
sub-Gaussian MGF bounds, and conditional `(X, Z)` joint-density generalizations.

## Main declarations

- `integrable_univariateScore_pow_two_mul_mul`,
  `integral_univariateScore_pow_two_mul_mul_le`, `integrable_univariateScore_mul`,
  `integral_univariateScore_mul_eq_zero`, `hasSubgaussianMGF_univariateScore_withDensity`,
  `hasSubgaussianMGF_univariateScore_withDensity_of_even`,
  `hasSubgaussianMGF_univariateScore_comp`, `integrable_univariateScore_comp`,
  `integral_univariateScore_comp_eq_zero`, `integrable_univariateScore_comp_pow_two_mul`,
  `integral_univariateScore_comp_pow_two_mul_le`,
  `hasSubgaussianMGF_univariateScore_comp_of_even`,
  `hasSubgaussianMGF_univariateScore_comp_of_identDistrib_neg`,
  `ae_cond_univariateScore_moments_and_mgf_le`,
  `hasSubgaussianMGF_cond_univariateScore_comp`,
  `integral_cond_univariateScore_comp_pow_two_mul_le`.

## Source correspondence

- `main_aos.tex`:
  - Section 4.1 & Appendix C.1:
    all declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

private lemma integrable_of_integral_eq_one {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint


private lemma integrable_withDensity_ofReal_iff {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) {g : ℝ → ℝ} :
    Integrable g (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) ↔
      Integrable (fun x ↦ g x * p x) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]

private lemma integral_withDensity_ofReal_eq {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) = ∫ x, g x * p x := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]


/-! ### 3. Score Sub-Gaussianity, Density Ratios, Tilting, and Cramér–Rao Bound -/

section ScoreSubgaussian

private lemma doubleFactorial_two_mul_succ_sub_one_eq (k : ℕ) :
    ((2 * (k + 1) - 1).doubleFactorial : ℝ) =
      (2 * (k : ℝ) + 1) * ((2 * k - 1).doubleFactorial : ℝ) := by
  rcases k with _ | m
  · norm_num
  · have h1 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two, Nat.cast_mul]
    push_cast; ring

private lemma integrable_and_integral_univariateScore_pow_two_mul_mul {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (k : ℕ) :
    Integrable (fun x ↦ (univariateScore p x) ^ (2 * k) * p x) volume ∧
      ∫ x, (univariateScore p x) ^ (2 * k) * p x ≤
        C ^ k * ((2 * k - 1).doubleFactorial : ℝ) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, Nat.zero_sub, Nat.doubleFactorial, Nat.cast_one]
    exact ⟨integrable_of_integral_eq_one hint, hint.le⟩
  | succ k ih =>
    rcases ih with ⟨hk_int, hk_le⟩
    obtain ⟨a, b, ha_bot, hb_top, hGa, hGb⟩ :=
      exists_tendsto_univariateScore_pow_odd_mul_nhds_zero hp hp' hpos hint hC k hk_int
    set G : ℝ → ℝ := fun x ↦ (univariateScore p x) ^ (2 * k + 1) * p x
    set f : ℝ → ℝ := fun x ↦ (univariateScore p x) ^ (2 * (k + 1)) * p x
    set h : ℝ → ℝ := fun x ↦
      (2 * (k : ℝ) + 1) * deriv (univariateScore p) x * (univariateScore p x) ^ (2 * k) * p x
    have hf_cont : Continuous f :=
      ((continuous_univariateScore hp hp' hpos).pow _).mul hp.continuous
    have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦
      mul_nonneg ((even_two_mul (k + 1)).pow_nonneg _) (hpos x).le
    have hh_int : Integrable h volume := by
      have hmeas : AEStronglyMeasurable h volume :=
        (((aestronglyMeasurable_deriv (univariateScore p) volume).const_mul
          (2 * (k : ℝ) + 1)).mul
          (((continuous_univariateScore hp hp' hpos).pow _).aestronglyMeasurable)).mul
          hp.continuous.aestronglyMeasurable
      refine Integrable.mono' (hk_int.const_mul ((2 * (k : ℝ) + 1) * C)) hmeas
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [h]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k + 1),
        abs_pow, (even_two_mul k).pow_abs, abs_of_pos (hpos x)]
      calc (2 * (k : ℝ) + 1) * |deriv (univariateScore p) x| *
            (univariateScore p x) ^ (2 * k) * p x
          ≤ (2 * (k : ℝ) + 1) * C * (univariateScore p x) ^ (2 * k) * p x := by
            have hpx : 0 ≤ p x := (hpos x).le
            have hr2k : 0 ≤ (univariateScore p x) ^ (2 * k) := (even_two_mul k).pow_nonneg _
            gcongr; exact hC x
        _ = (2 * (k : ℝ) + 1) * C * ((univariateScore p x) ^ (2 * k) * p x) := by ring
    have hh_norm_le : ∫ x, ‖h x‖ ≤ C ^ (k + 1) * ((2 * (k + 1) - 1).doubleFactorial : ℝ) := by
      have hpt : ∀ x, ‖h x‖ ≤
          (2 * (k : ℝ) + 1) * C * ((univariateScore p x) ^ (2 * k) * p x) := fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp only [h]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k + 1),
          abs_pow, (even_two_mul k).pow_abs, abs_of_pos (hpos x)]
        have hpx : 0 ≤ p x := (hpos x).le
        have hr2k : 0 ≤ (univariateScore p x) ^ (2 * k) := (even_two_mul k).pow_nonneg _
        calc (2 * (k : ℝ) + 1) * |deriv (univariateScore p) x| *
              (univariateScore p x) ^ (2 * k) * p x
            ≤ (2 * (k : ℝ) + 1) * C * (univariateScore p x) ^ (2 * k) * p x := by
              gcongr; exact hC x
          _ = (2 * (k : ℝ) + 1) * C * ((univariateScore p x) ^ (2 * k) * p x) := by ring
      calc ∫ x, ‖h x‖
          ≤ ∫ x, (2 * (k : ℝ) + 1) * C * ((univariateScore p x) ^ (2 * k) * p x) :=
            integral_mono hh_int.norm (hk_int.const_mul _) hpt
        _ = (2 * (k : ℝ) + 1) * C * ∫ x, (univariateScore p x) ^ (2 * k) * p x :=
            integral_const_mul _ _
        _ ≤ (2 * (k : ℝ) + 1) * C * (C ^ k * ((2 * k - 1).doubleFactorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ = C ^ (k + 1) * ((2 * (k + 1) - 1).doubleFactorial : ℝ) := by
            rw [doubleFactorial_two_mul_succ_sub_one_eq k, pow_succ]; ring
    have hG_deriv : ∀ x, HasDerivAt G (f x + h x) x := fun x ↦ by
      have hd_pow := ((differentiable_univariateScore hp hp' hpos x).hasDerivAt).pow (2 * k + 1)
      refine (hd_pow.fun_mul (hp x).hasDerivAt).congr_deriv ?_
      dsimp only [f, h]
      have hdp : deriv p x = univariateScore p x * p x := by
        rw [univariateScore_apply, div_mul_cancel₀ _ (hpos x).ne']
      simp only [Pi.pow_apply, hdp, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      push_cast; ring
    have hftc : ∀ n, ∫ x in a n..b n, f x = G (b n) - G (a n) - ∫ x in a n..b n, h x := fun n ↦ by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a n) (b := b n)
        (fun x _ ↦ hG_deriv x) ((hf_cont.intervalIntegrable _ _).add hh_int.intervalIntegrable)
      rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _)
        hh_int.intervalIntegrable] at h1
      linarith
    have hG_lim : Tendsto (fun n ↦ G (b n) - G (a n)) atTop (𝓝 0) := by
      have hsub := hGb.sub hGa
      simpa only [sub_zero, G] using hsub
    have hh_lim : Tendsto (fun n ↦ ∫ x in a n..b n, h x) atTop (𝓝 (∫ x, h x)) :=
      intervalIntegral_tendsto_integral hh_int ha_bot hb_top
    have hf_lim : Tendsto (fun n ↦ ∫ x in a n..b n, f x) atTop (𝓝 (-(∫ x, h x))) := by
      have hsub := hG_lim.sub hh_lim
      rw [zero_sub] at hsub
      exact hsub.congr fun n ↦ (hftc n).symm
    have hnorm_ev : ∀ᶠ n in atTop, ∫ x in a n..b n, ‖f x‖ = ∫ x in a n..b n, f x := by
      filter_upwards [ha_bot.eventually_le_atBot 0, hb_top.eventually_ge_atTop 0] with n han hbn
      rw [intervalIntegral.integral_of_le (han.trans hbn),
        intervalIntegral.integral_of_le (han.trans hbn)]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ Real.norm_of_nonneg (hf_nonneg x)
    have hf_int : Integrable f volume :=
      integrable_of_intervalIntegral_norm_tendsto (-(∫ x, h x))
        (fun n ↦ hf_cont.integrableOn_Ioc) ha_bot hb_top
        (hf_lim.congr' (hnorm_ev.mono fun _ h ↦ h.symm))
    have hf_eq : ∫ x, f x = -(∫ x, h x) :=
      tendsto_nhds_unique (intervalIntegral_tendsto_integral hf_int ha_bot hb_top) hf_lim
    refine ⟨hf_int, ?_⟩
    calc ∫ x, f x = -(∫ x, h x) := hf_eq
      _ ≤ |∫ x, h x| := neg_le_abs _
      _ = ‖∫ x, h x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖h x‖ := norm_integral_le_integral_norm _
      _ ≤ C ^ (k + 1) * ((2 * (k + 1) - 1).doubleFactorial : ℝ) := hh_norm_le

/-- Integrability of all even score moments `(univariateScore p x) ^ (2 * k) * p x` on `ℝ`. -/
theorem integrable_univariateScore_pow_two_mul_mul {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (k : ℕ) :
    Integrable (fun x ↦ (univariateScore p x) ^ (2 * k) * p x) volume :=
  (integrable_and_integral_univariateScore_pow_two_mul_mul hp hp' hpos hint hC k).1

/-- Double-factorial bound on all even score moments:
`∫ x, (univariateScore p x) ^ (2 * k) * p x ≤ C ^ k * (2 * k - 1)‼`. -/
theorem integral_univariateScore_pow_two_mul_mul_le {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (k : ℕ) :
    ∫ x, (univariateScore p x) ^ (2 * k) * p x ≤
      C ^ k * ((2 * k - 1).doubleFactorial : ℝ) :=
  (integrable_and_integral_univariateScore_pow_two_mul_mul hp hp' hpos hint hC k).2

/-- Lebesgue integrability of `x ↦ univariateScore p x * p x` (`= deriv p`) under a `C`-Lipschitz
score bound. -/
theorem integrable_univariateScore_mul {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) :
    Integrable (fun x ↦ univariateScore p x * p x) volume := by
  have hint_p := integrable_of_integral_eq_one hint
  have hint_2 := integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hC 1
  refine Integrable.mono' (hint_p.add hint_2)
    (((continuous_univariateScore hp hp' hpos).mul hp.continuous).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x)]
  have h1 : |univariateScore p x| ≤ 1 + (univariateScore p x) ^ 2 := by
    nlinarith [sq_nonneg (|univariateScore p x| - 1), sq_abs (univariateScore p x)]
  calc |univariateScore p x| * p x
      ≤ (1 + (univariateScore p x) ^ 2) * p x := mul_le_mul_of_nonneg_right h1 (hpos x).le
    _ = p x + (univariateScore p x) ^ (2 * 1) * p x := by ring

/-- Zero-mean identity for the univariate score: `∫ x, univariateScore p x * p x = 0`. -/
theorem integral_univariateScore_mul_eq_zero {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) :
    ∫ x, univariateScore p x * p x = 0 := by
  have hint_score := integrable_univariateScore_mul hp hp' hpos hint hC
  have heq : (fun x ↦ univariateScore p x * p x) = deriv p := funext fun x ↦ by
    rw [univariateScore_apply, div_mul_cancel₀ _ (hpos x).ne']
  obtain ⟨htop, hbot⟩ :=
    tendsto_atTop_and_atBot_nhds_zero_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  rw [heq, integral_of_hasDerivAt_of_tendsto (fun x ↦ (hp x).hasDerivAt)
    (heq ▸ hint_score) hbot htop, sub_zero]

private lemma exp_le_add_cosh_sqrt_two_mul (u : ℝ) :
    Real.exp u ≤ u + Real.cosh (Real.sqrt 2 * u) := by
  set ψ : ℝ → ℝ := fun z ↦ z + Real.cosh (Real.sqrt 2 * z) - Real.exp z
  have hψ_deriv : ∀ z, HasDerivAt ψ
      (1 + Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z) - Real.exp z) z := fun z ↦ by
    have hc : HasDerivAt (fun w ↦ Real.cosh (Real.sqrt 2 * w))
        (Real.sinh (Real.sqrt 2 * z) * Real.sqrt 2) z :=
      (Real.hasDerivAt_cosh (Real.sqrt 2 * z)).comp z
        (((hasDerivAt_id z).const_mul (Real.sqrt 2)).congr_deriv (mul_one _))
    exact (((hasDerivAt_id z).add hc).sub (Real.hasDerivAt_exp z)).congr_deriv (by ring)
  have hψ'_eq : deriv ψ = fun z ↦ 1 + Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z) - Real.exp z :=
    funext fun z ↦ (hψ_deriv z).deriv
  have hψ''_deriv : ∀ z, HasDerivAt (deriv ψ)
      (2 * Real.cosh (Real.sqrt 2 * z) - Real.exp z) z := fun z ↦ by
    rw [hψ'_eq]
    have hs : HasDerivAt (fun w ↦ Real.sqrt 2 * Real.sinh (Real.sqrt 2 * w))
        (Real.sqrt 2 * (Real.cosh (Real.sqrt 2 * z) * Real.sqrt 2)) z :=
      ((Real.hasDerivAt_sinh (Real.sqrt 2 * z)).comp z
        (((hasDerivAt_id z).const_mul (Real.sqrt 2)).congr_deriv (mul_one _))).const_mul _
    refine (((hasDerivAt_const z (1 : ℝ)).add hs).sub (Real.hasDerivAt_exp z)).congr_deriv ?_
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc 0 + Real.sqrt 2 * (Real.cosh (Real.sqrt 2 * z) * Real.sqrt 2) - Real.exp z
        = Real.sqrt 2 * Real.sqrt 2 * Real.cosh (Real.sqrt 2 * z) - Real.exp z := by ring
      _ = 2 * Real.cosh (Real.sqrt 2 * z) - Real.exp z := by rw [hsq]
  have hψ'_mono : Monotone (deriv ψ) := by
    refine monotone_of_deriv_nonneg (fun z ↦ (hψ''_deriv z).differentiableAt) fun z ↦ ?_
    rw [(hψ''_deriv z).deriv]
    rcases le_or_gt 0 z with hz | hz
    · rw [Real.cosh_eq]
      have h1le : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num)
      have hexp_le : Real.exp z ≤ Real.exp (Real.sqrt 2 * z) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.exp_pos (-(Real.sqrt 2 * z))]
    · have hc1 : 1 ≤ Real.cosh (Real.sqrt 2 * z) :=
        (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (Real.sqrt 2 * z) ^ 2 / 2)).trans
          (one_add_sq_div_two_le_cosh _)
      have hexp_lt : Real.exp z < 1 := Real.exp_lt_one_iff.mpr hz
      linarith
  have hψ'0 : deriv ψ 0 = 0 := by rw [hψ'_eq]; simp
  have hψ_diff : Differentiable ℝ ψ := fun z ↦ (hψ_deriv z).differentiableAt
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_nonneg : 0 ≤ ψ u := by
    rcases le_total 0 u with hu | hu
    · have hm : MonotoneOn ψ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hψ_diff.continuous.continuousOn hψ_diff.differentiableOn fun z hz ↦ by
          rw [interior_Ici] at hz; exact hψ'0 ▸ hψ'_mono hz.le
      exact hψ0 ▸ hm self_mem_Ici hu hu
    · have ha : AntitoneOn ψ (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        hψ_diff.continuous.continuousOn hψ_diff.differentiableOn fun z hz ↦ by
          rw [interior_Iic] at hz; exact hψ'0 ▸ hψ'_mono hz.le
      exact hψ0 ▸ ha hu self_mem_Iic hu
  dsimp [ψ] at hψ_nonneg; linarith

private lemma hasSum_cosh_even (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cosh z) := by
  have h1 : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z
  have h2 : HasSum (fun n : ℕ ↦ (-z) ^ n / (n.factorial : ℝ)) (Real.exp (-z)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-z)
  have hsum : HasSum (fun n : ℕ ↦ (z ^ n / (n.factorial : ℝ) + (-z) ^ n / (n.factorial : ℝ)) / 2)
      (Real.cosh z) := by
    rw [Real.cosh_eq]; exact (h1.add h2).div_const 2
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ (by norm_num)
  have hzero : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k),
      (z ^ n / (n.factorial : ℝ) + (-z) ^ n / (n.factorial : ℝ)) / 2 = 0 := by
    intro n hn
    have hodd : Odd n := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hn ⟨k, by dsimp; omega⟩
    rw [hodd.neg_pow]; ring
  refine (hinj.hasSum_iff hzero).mpr hsum |>.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [(even_two_mul k).neg_pow]; ring

private lemma integrable_and_integral_cosh_univariateScore_mul_le {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (t : ℝ) :
    Integrable (fun x ↦ Real.cosh (t * univariateScore p x) * p x) volume ∧
      ∫ x, Real.cosh (t * univariateScore p x) * p x ≤ Real.exp (C * t ^ 2 / 2) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have htsum_eq : ∀ x, ENNReal.ofReal (Real.cosh (t * univariateScore p x) * p x) =
      ∑' k : ℕ, ENNReal.ofReal
        ((t ^ (2 * k) / ((2 * k).factorial : ℝ)) * ((univariateScore p x) ^ (2 * k) * p x)) := by
    intro x
    have hs := (hasSum_cosh_even (t * univariateScore p x)).mul_right (p x)
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg]
    · congr 1; ext k; congr 1; rw [mul_pow]; ring
    · intro k
      have h1 : 0 ≤ (t * univariateScore p x) ^ (2 * k) := (even_two_mul k).pow_nonneg _
      have h2 : 0 ≤ p x := (hpos x).le
      positivity
    · exact hs.summable
  have hlin : ∫⁻ x, ENNReal.ofReal (Real.cosh (t * univariateScore p x) * p x) =
      ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal
        ((t ^ (2 * k) / ((2 * k).factorial : ℝ)) * ((univariateScore p x) ^ (2 * k) * p x)) := by
    rw [lintegral_congr htsum_eq, lintegral_tsum]
    intro k
    exact (((((continuous_univariateScore hp hp' hpos).pow (2 * k)).mul hp.continuous).const_mul
      _).measurable.ennreal_ofReal).aemeasurable
  have hterm_le : ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal
        ((t ^ (2 * k) / ((2 * k).factorial : ℝ)) * ((univariateScore p x) ^ (2 * k) * p x)) ≤
      ENNReal.ofReal ((C * t ^ 2 / 2) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    obtain ⟨hk_int, hk_le⟩ :=
      integrable_and_integral_univariateScore_pow_two_mul_mul hp hp' hpos hint hC k
    have hc_nonneg : 0 ≤ t ^ (2 * k) / ((2 * k).factorial : ℝ) :=
      div_nonneg ((even_two_mul k).pow_nonneg t) (Nat.cast_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hk_int.const_mul _)
      (.of_forall fun x ↦ mul_nonneg hc_nonneg
        (mul_nonneg ((even_two_mul k).pow_nonneg _) (hpos x).le)),
      integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (t ^ (2 * k) / ((2 * k).factorial : ℝ)) * ∫ x, (univariateScore p x) ^ (2 * k) * p x
        ≤ (t ^ (2 * k) / ((2 * k).factorial : ℝ)) * (C ^ k * ((2 * k - 1).doubleFactorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_le hc_nonneg
      _ = (C * t ^ 2 / 2) ^ k / (k.factorial : ℝ) := by
          rw [Nat.cast_factorial_two_mul k, pow_mul t 2 k]
          have hdf_ne : ((2 * k - 1).doubleFactorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
          have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have h2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
          field_simp [hdf_ne, hfac_ne, h2_ne]
          have hpow_l : (t ^ 2) ^ k * C ^ k = (t ^ 2 * C) ^ k := (mul_pow (t ^ 2) C k).symm
          have hpow_r : (t ^ 2 * C / 2) ^ k = (t ^ 2 * C) ^ k / 2 ^ k := div_pow (t ^ 2 * C) 2 k
          rw [hpow_l, hpow_r]
          field_simp [h2_ne]
  have hexp_sum : ∑' k : ℕ, ENNReal.ofReal ((C * t ^ 2 / 2) ^ k / (k.factorial : ℝ)) =
      ENNReal.ofReal (Real.exp (C * t ^ 2 / 2)) := by
    have hs : HasSum (fun k : ℕ ↦ (C * t ^ 2 / 2) ^ k / (k.factorial : ℝ))
        (Real.exp (C * t ^ 2 / 2)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (C * t ^ 2 / 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ div_nonneg (pow_nonneg (by positivity) k) (Nat.cast_nonneg _)) hs.summable,
      hs.tsum_eq]
  have hle_top : ∫⁻ x, ENNReal.ofReal (Real.cosh (t * univariateScore p x) * p x) ≤
      ENNReal.ofReal (Real.exp (C * t ^ 2 / 2)) :=
    hlin.trans_le
      ((CompleteLattice.summable.tsum_mono CompleteLattice.summable hterm_le).trans_eq hexp_sum)
  have h_nonneg : ∀ x, 0 ≤ Real.cosh (t * univariateScore p x) * p x := fun x ↦
    mul_nonneg (Real.cosh_pos _).le (hpos x).le
  have hint_cosh : Integrable (fun x ↦ Real.cosh (t * univariateScore p x) * p x) volume := by
    refine ⟨(((Real.continuous_cosh.comp
      (continuous_const.mul (continuous_univariateScore hp hp' hpos))).mul
      hp.continuous)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h_nonneg)]
    exact hle_top.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_cosh, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cosh (.of_forall h_nonneg)] at hle_top
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle_top

/-- **Score Sub-Gaussianity** on `volume.withDensity`: if `p` is a twice-differentiable positive
unit-integral density on `ℝ` with `|deriv (univariateScore p) x| ≤ C`, then `univariateScore p` has
`2 * C`-sub-Gaussian MGF (scale parameter `√(2 * C)`) under
`volume.withDensity (fun x ↦ ENNReal.ofReal (p x))`. -/
theorem hasSubgaussianMGF_univariateScore_withDensity {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) :
    HasSubgaussianMGF (univariateScore p)
      ⟨2 * C, mul_nonneg zero_le_two (pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC).le⟩
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  have hp_meas : Measurable p := hp.continuous.measurable
  have hint_lin := integrable_univariateScore_mul hp hp' hpos hint hC
  have hzero_lin := integral_univariateScore_mul_eq_zero hp hp' hpos hint hC
  have hmain : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * univariateScore p x) * p x) volume ∧
      ∫ x, Real.exp (t * univariateScore p x) * p x ≤ Real.exp (2 * C * t ^ 2 / 2) := fun t ↦ by
    obtain ⟨hcosh_int, hcosh_le⟩ := integrable_and_integral_cosh_univariateScore_mul_le
      hp hp' hpos hint hC (Real.sqrt 2 * t)
    have hmaj_int : Integrable (fun x ↦
        (t * (univariateScore p x * p x)) +
          Real.cosh ((Real.sqrt 2 * t) * univariateScore p x) * p x) volume :=
      (hint_lin.const_mul t).add hcosh_int
    have hpt : ∀ x, Real.exp (t * univariateScore p x) * p x ≤
        t * (univariateScore p x * p x) +
          Real.cosh ((Real.sqrt 2 * t) * univariateScore p x) * p x := fun x ↦ by
      have h1 := exp_le_add_cosh_sqrt_two_mul (t * univariateScore p x)
      have h2 := mul_le_mul_of_nonneg_right h1 (hpos x).le
      simpa only [add_mul, mul_assoc] using h2
    have hexp_int : Integrable (fun x ↦ Real.exp (t * univariateScore p x) * p x) volume := by
      refine Integrable.mono' hmaj_int
        ((((continuous_const.mul (continuous_univariateScore hp hp' hpos)).rexp).mul
          hp.continuous).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      have hexp_pos : 0 < Real.exp (t * univariateScore p x) * p x :=
        mul_pos (Real.exp_pos _) (hpos x)
      rw [Real.norm_eq_abs, abs_of_pos hexp_pos]
      exact hpt x
    refine ⟨hexp_int, ?_⟩
    calc ∫ x, Real.exp (t * univariateScore p x) * p x
        ≤ ∫ x, (t * (univariateScore p x * p x) +
            Real.cosh ((Real.sqrt 2 * t) * univariateScore p x) * p x) :=
          integral_mono hexp_int hmaj_int hpt
      _ = t * (∫ x, univariateScore p x * p x) +
            ∫ x, Real.cosh ((Real.sqrt 2 * t) * univariateScore p x) * p x := by
          rw [integral_add (hint_lin.const_mul t) hcosh_int, integral_const_mul]
      _ ≤ Real.exp (C * (Real.sqrt 2 * t) ^ 2 / 2) := by
          rw [hzero_lin, mul_zero, zero_add]; exact hcosh_le
      _ = Real.exp (2 * C * t ^ 2 / 2) := by
          congr 1; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  refine ⟨fun t ↦ (integrable_withDensity_ofReal_iff hp_meas hpos).mpr (hmain t).1, fun t ↦ ?_⟩
  rw [mgf, integral_withDensity_ofReal_eq hp_meas hpos]
  exact (hmain t).2

/-- **Symmetric Score Sub-Gaussianity** on `volume.withDensity`: if additionally `p` is even
(`∀ x, p (-x) = p x`), the sub-Gaussian variance proxy improves from `2 * C` to `C` (scale
parameter `√C`). -/
theorem hasSubgaussianMGF_univariateScore_withDensity_of_even {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (heven : ∀ x, p (-x) = p x) :
    HasSubgaussianMGF (univariateScore p)
      ⟨C, (pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC).le⟩
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  have hp_meas : Measurable p := hp.continuous.measurable
  have hbase := hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hC
  have hodd_score : ∀ x, univariateScore p (-x) = -univariateScore p x := fun x ↦ by
    have h1 := univariateScore_comp_neg hp x
    rw [show (fun y ↦ p (-y)) = p from funext heven] at h1
    linarith
  refine ⟨hbase.integrable_exp_mul, fun t ↦ ?_⟩
  rw [mgf, integral_withDensity_ofReal_eq hp_meas hpos]
  have hexp_pos :=
    (integrable_withDensity_ofReal_iff hp_meas hpos).mp (hbase.integrable_exp_mul t)
  have hexp_neg :=
    (integrable_withDensity_ofReal_iff hp_meas hpos).mp (hbase.integrable_exp_mul (-t))
  have hsymm : ∫ x, Real.exp (t * univariateScore p x) * p x =
      ∫ x, Real.exp ((-t) * univariateScore p x) * p x := by
    rw [← integral_neg_eq_self (fun x ↦ Real.exp (t * univariateScore p x) * p x) volume]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hodd_score x, heven x]; ring_nf
  have hcosh_eq : ∫ x, Real.exp (t * univariateScore p x) * p x =
      ∫ x, Real.cosh (t * univariateScore p x) * p x := by
    have h1 : (fun x ↦ Real.cosh (t * univariateScore p x) * p x) =
        fun x ↦ (Real.exp (t * univariateScore p x) * p x +
          Real.exp ((-t) * univariateScore p x) * p x) / 2 := funext fun x ↦ by
      simp only [Real.cosh_eq, neg_mul]; ring
    have hsum : ∫ x, Real.cosh (t * univariateScore p x) * p x =
        ((∫ x, Real.exp (t * univariateScore p x) * p x) +
          ∫ x, Real.exp ((-t) * univariateScore p x) * p x) / 2 := by
      rw [h1, integral_div, integral_add hexp_pos hexp_neg]
    linarith
  rw [hcosh_eq]
  exact (integrable_and_integral_cosh_univariateScore_mul_le hp hp' hpos hint hC t).2

/-- **Score Sub-Gaussianity** for a random variable `X` with density `p`:
`ω ↦ univariateScore p (X ω)` has `2 * C`-sub-Gaussian MGF (scale parameter `√(2 * C)`). -/
theorem hasSubgaussianMGF_univariateScore_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ) :
    HasSubgaussianMGF (fun ω ↦ univariateScore p (X ω))
      ⟨2 * C, mul_nonneg zero_le_two (pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC).le⟩
      μ := by
  change HasSubgaussianMGF (univariateScore p ∘ X) _ μ
  refine HasSubgaussianMGF.of_map hX.aemeasurable ?_
  rw [hX.map_eq]
  exact hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hC

/-- Integrability of `ω ↦ univariateScore p (X ω)` for a random variable `X` with density `p`. -/
theorem integrable_univariateScore_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ) :
    Integrable (fun ω ↦ univariateScore p (X ω)) μ :=
  (hasSubgaussianMGF_univariateScore_comp hp hp' hpos hint hC hX).integrable

/-- Zero expectation `∫ ω, univariateScore p (X ω) ∂μ = 0` for `X` with density `p`. -/
theorem integral_univariateScore_comp_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ) :
    ∫ ω, univariateScore p (X ω) ∂μ = 0 := by
  rw [← integral_map hX.aemeasurable
    (continuous_univariateScore hp hp' hpos).aestronglyMeasurable, hX.map_eq,
    integral_withDensity_ofReal_eq hp.continuous.measurable hpos]
  exact integral_univariateScore_mul_eq_zero hp hp' hpos hint hC

/-- Integrability of `(univariateScore p (X ω)) ^ (2 * k)` for `X` with density `p`. -/
theorem integrable_univariateScore_comp_pow_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ) (k : ℕ) :
    Integrable (fun ω ↦ (univariateScore p (X ω)) ^ (2 * k)) μ := by
  have hint_wd : Integrable (fun x ↦ (univariateScore p x) ^ (2 * k))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) :=
    (integrable_withDensity_ofReal_iff hp.continuous.measurable hpos).mpr
      (integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hC k)
  rw [← hX.map_eq] at hint_wd
  exact (integrable_map_measure hint_wd.aestronglyMeasurable hX.aemeasurable).mp hint_wd

/-- Even-moment double-factorial bound
`∫ ω, (univariateScore p (X ω)) ^ (2 * k) ∂μ ≤ C ^ k * (2k - 1)‼`
for `X` with density `p`. -/
theorem integral_univariateScore_comp_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ) (k : ℕ) :
    ∫ ω, (univariateScore p (X ω)) ^ (2 * k) ∂μ ≤
      C ^ k * ((2 * k - 1).doubleFactorial : ℝ) := by
  have heq_map : ∫ ω, (univariateScore p (X ω)) ^ (2 * k) ∂μ =
      ∫ x, (univariateScore p x) ^ (2 * k) ∂
        (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
    rw [← hX.map_eq, integral_map (f := fun x ↦ (univariateScore p x) ^ (2 * k)) hX.aemeasurable
      (((continuous_univariateScore hp hp' hpos).pow (2 * k)).aestronglyMeasurable)]
  rw [heq_map, integral_withDensity_ofReal_eq hp.continuous.measurable hpos]
  exact integral_univariateScore_pow_two_mul_mul_le hp hp' hpos hint hC k

/-- **Symmetric Score Sub-Gaussianity** for `X` with even density `p`:
`ω ↦ univariateScore p (X ω)` has `C`-sub-Gaussian MGF (scale parameter `√C`). -/
theorem hasSubgaussianMGF_univariateScore_comp_of_even {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (heven : ∀ x, p (-x) = p x)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ) :
    HasSubgaussianMGF (fun ω ↦ univariateScore p (X ω))
      ⟨C, (pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC).le⟩ μ := by
  change HasSubgaussianMGF (univariateScore p ∘ X) _ μ
  refine HasSubgaussianMGF.of_map hX.aemeasurable ?_
  rw [hX.map_eq]
  exact hasSubgaussianMGF_univariateScore_withDensity_of_even hp hp' hpos hint hC heven

/-- **Symmetric Score Sub-Gaussianity** when `X` is symmetrically distributed
(`IdentDistrib X (-X) μ μ`): `ω ↦ univariateScore p (X ω)` has `C`-sub-Gaussian MGF
(scale parameter `√C`). -/
theorem hasSubgaussianMGF_univariateScore_comp_of_identDistrib_neg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {p : ℝ → ℝ} {C : ℝ} (hp : Differentiable ℝ p)
    (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (hsymm : IdentDistrib X (-X) μ μ)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ) :
    HasSubgaussianMGF (fun ω ↦ univariateScore p (X ω))
      ⟨C, (pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC).le⟩ μ := by
  set μ_p := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hmap_neg : μ_p.map Neg.neg = μ_p := by
    calc μ_p.map Neg.neg = (μ.map X).map Neg.neg := by rw [hX.map_eq]
      _ = μ.map (Neg.neg ∘ X) :=
          AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX.aemeasurable
      _ = μ.map (-X) := rfl
      _ = μ.map X := hsymm.map_eq.symm
      _ = μ_p := hX.map_eq
  have hae_eq : (fun x ↦ ENNReal.ofReal (p (-x))) =ᵐ[volume] fun x ↦ ENNReal.ofReal (p x) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (hp.continuous.comp continuous_neg).measurable.ennreal_ofReal
      hp.continuous.measurable.ennreal_ofReal fun s hs _ ↦ ?_
    have h1 : μ_p s = ∫⁻ x in s, ENNReal.ofReal (p x) := withDensity_apply _ hs
    have h2 : (μ_p.map Neg.neg) s = ∫⁻ x in s, ENNReal.ofReal (p (-x)) := by
      rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (hs.preimage measurable_neg),
        ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding]
      open scoped Pointwise in simp
    rw [← h1, ← h2, hmap_neg]
  have hae_real : (fun x ↦ p (-x)) =ᵐ[volume] p :=
    hae_eq.mono fun x hx ↦ by
      simpa only [ENNReal.toReal_ofReal (hpos (-x)).le, ENNReal.toReal_ofReal (hpos x).le] using
        congrArg ENNReal.toReal hx
  have heven : ∀ x, p (-x) = p x :=
    congrFun ((hp.continuous.comp continuous_neg).ae_eq_iff_eq volume hp.continuous |>.mp hae_real)
  exact hasSubgaussianMGF_univariateScore_comp_of_even hp hp' hpos hint hC heven hX

/-- Conditional fiberwise score moment and MGF bounds: if for `P_Z`-almost every `z`, `x ↦ p x z`
is a twice-differentiable positive unit-integral density with `C`-Lipschitz score, then `P_Z`-a.e.
`z` satisfies zero conditional score mean, double-factorial conditional even score moment bounds,
and `∫ x, exp (t * univariateScore (p · z) x) * p x z ≤ exp (C * t ^ 2)`. -/
theorem ae_cond_univariateScore_moments_and_mgf_le {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} {p : ℝ → 𝒵 → ℝ} {C : ℝ}
    (hcond : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z) ∧
      Differentiable ℝ (deriv (fun x ↦ p x z)) ∧ (∀ x, 0 < p x z) ∧
      (∫ x, p x z = 1) ∧ ∀ x, |deriv (univariateScore (fun y ↦ p y z)) x| ≤ C) :
    ∀ᵐ z ∂P_Z, (∫ x, univariateScore (fun y ↦ p y z) x * p x z = 0) ∧
      (∀ k : ℕ, Integrable (fun x ↦ (univariateScore (fun y ↦ p y z) x) ^ (2 * k) * p x z) volume ∧
        ∫ x, (univariateScore (fun y ↦ p y z) x) ^ (2 * k) * p x z ≤
          C ^ k * ((2 * k - 1).doubleFactorial : ℝ)) ∧
      ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * univariateScore (fun y ↦ p y z) x) * p x z)
          volume ∧
        ∫ x, Real.exp (t * univariateScore (fun y ↦ p y z) x) * p x z ≤ Real.exp (C * t ^ 2) := by
  filter_upwards [hcond] with z ⟨hp, hp', hpos, hint, hC⟩
  refine ⟨integral_univariateScore_mul_eq_zero hp hp' hpos hint hC,
    fun k ↦ integrable_and_integral_univariateScore_pow_two_mul_mul hp hp' hpos hint hC k,
    fun t ↦ ?_⟩
  have hsub := hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hC
  have hp_meas : Measurable (fun x ↦ p x z) := hp.continuous.measurable
  refine ⟨(integrable_withDensity_ofReal_iff hp_meas hpos).mp (hsub.integrable_exp_mul t), ?_⟩
  have hle := hsub.mgf_le t
  rw [mgf, integral_withDensity_ofReal_eq hp_meas hpos] at hle
  refine hle.trans_eq ?_
  change Real.exp (2 * C * t ^ 2 / 2) = Real.exp (C * t ^ 2)
  congr 1; ring

private lemma aemeasurable_uncurry_univariateScore {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} {p : ℝ → 𝒵 → ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (hdiff : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z)) :
    AEMeasurable (fun xz : ℝ × 𝒵 ↦ univariateScore (fun y ↦ p y xz.2) xz.1)
      (volume.prod P_Z) := by
  have hfst : QuasiMeasurePreserving Prod.snd (volume.prod P_Z) P_Z :=
    Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P_Z)
  have hae_prod : ∀ᵐ xz : ℝ × 𝒵 ∂(volume.prod P_Z), Differentiable ℝ (fun y ↦ p y xz.2) :=
    hfst.ae hdiff
  set dq : ℕ → ℝ × 𝒵 → ℝ := fun n xz ↦
    ((n : ℝ) + 1) * (p (xz.1 + 1 / ((n : ℝ) + 1)) xz.2 - p xz.1 xz.2)
  have h_uncurr : AEMeasurable (Function.uncurry p) (volume.prod P_Z) :=
    hp_meas.aemeasurable
  have hdq_meas : ∀ n, AEMeasurable (dq n) (volume.prod P_Z) := fun n ↦ by
    have hshift : Measurable (fun xz : ℝ × 𝒵 ↦ (xz.1 + 1 / ((n : ℝ) + 1), xz.2)) :=
      (measurable_fst.add_const (1 / ((n : ℝ) + 1))).prodMk measurable_snd
    exact (measurable_const.mul ((hp_meas.comp hshift).sub hp_meas)).aemeasurable
  have hd_tendsto : ∀ᵐ xz : ℝ × 𝒵 ∂(volume.prod P_Z),
      Tendsto (fun n ↦ dq n xz) atTop (𝓝 (deriv (fun y ↦ p y xz.2) xz.1)) := by
    filter_upwards [hae_prod] with xz hxz
    have hstep : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ ?_⟩
      exact one_div_ne_zero (by positivity)
    have hsl := ((hxz xz.1).hasDerivAt.tendsto_slope_zero).comp hstep
    refine hsl.congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv, dq]
  have h_deriv_aem :
      AEMeasurable (fun xz : ℝ × 𝒵 ↦ deriv (fun y ↦ p y xz.2) xz.1) (volume.prod P_Z) :=
    aemeasurable_of_tendsto_metrizable_ae' (β := ℝ) hdq_meas hd_tendsto
  simp only [univariateScore_apply]
  exact h_deriv_aem.div h_uncurr

/-- Conditional score sub-Gaussianity on `(X, Z)`: if `(X, Z)` has joint law
`(volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2))` where `x ↦ p x z` satisfies
the `C`-Lipschitz score hypotheses for `P_Z`-almost every `z`, then
`ω ↦ univariateScore (p · (Z ω)) (X ω)` has `2 * C`-sub-Gaussian MGF under `μ`. -/
theorem hasSubgaussianMGF_cond_univariateScore_comp {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] {μ : Measure Ω} {P_Z : Measure 𝒵} [IsProbabilityMeasure P_Z]
    {X : Ω → ℝ} {Z : Ω → 𝒵} {p : ℝ → 𝒵 → ℝ} {C : ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (hcond : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z) ∧
      Differentiable ℝ (deriv (fun x ↦ p x z)) ∧ (∀ x, 0 < p x z) ∧
      (∫ x, p x z = 1) ∧ ∀ x, |deriv (univariateScore (fun y ↦ p y z)) x| ≤ C)
    (hXZ : HasLaw (fun ω ↦ (X ω, Z ω))
      ((volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2))) μ) :
    HasSubgaussianMGF (fun ω ↦ univariateScore (fun y ↦ p y (Z ω)) (X ω))
      ⟨2 * C, by
        obtain ⟨z, hp, hp', hpos, hint, hC⟩ := hcond.exists
        exact mul_nonneg zero_le_two (pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC).le⟩
      μ := by
  obtain ⟨z₀, hp₀, hp₀', hpos₀, hint₀, hC₀⟩ := hcond.exists
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp₀ hp₀' hpos₀ hint₀ hC₀
  set ν := (volume.prod P_Z).withDensity (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal (p xz.1 xz.2))
  set ρ : ℝ × 𝒵 → ℝ := fun xz ↦ univariateScore (fun y ↦ p y xz.2) xz.1
  have hρ_aem : AEMeasurable ρ (volume.prod P_Z) :=
    aemeasurable_uncurry_univariateScore hp_meas (hcond.mono fun _ h ↦ h.1)
  have hρ_ν : AEMeasurable ρ ν := hρ_aem.mono_ac (withDensity_absolutelyContinuous _ _)
  suffices hν : HasSubgaussianMGF ρ ⟨2 * C, by positivity⟩ ν by
    change HasSubgaussianMGF (ρ ∘ fun ω ↦ (X ω, Z ω)) _ μ
    exact HasSubgaussianMGF.of_map hXZ.aemeasurable (by rwa [hXZ.map_eq])
  have hae_fib := ae_cond_univariateScore_moments_and_mgf_le hcond
  have hlin_le : ∀ t : ℝ, ∫⁻ xz, ENNReal.ofReal (Real.exp (t * ρ xz)) ∂ν ≤
      ENNReal.ofReal (Real.exp (2 * C * t ^ 2 / 2)) := fun t ↦ by
    have hwd : ∫⁻ xz, ENNReal.ofReal (Real.exp (t * ρ xz)) ∂ν =
        ∫⁻ xz, ENNReal.ofReal (p xz.1 xz.2) * ENNReal.ofReal (Real.exp (t * ρ xz))
          ∂(volume.prod P_Z) :=
      lintegral_withDensity_eq_lintegral_mul₀ hp_meas.ennreal_ofReal.aemeasurable
        ((hρ_aem.const_mul t).exp.ennreal_ofReal)
    have hmul_eq : (fun xz : ℝ × 𝒵 ↦
        ENNReal.ofReal (p xz.1 xz.2) * ENNReal.ofReal (Real.exp (t * ρ xz))) =
        fun xz ↦ ENNReal.ofReal (Real.exp (t * ρ xz) * p xz.1 xz.2) := funext fun xz ↦ by
      rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hswap : ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal (Real.exp (t * ρ xz) * p xz.1 xz.2)
          ∂(volume.prod P_Z) =
        ∫⁻ z : 𝒵, (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * ρ (x, z)) * p x z) ∂volume) ∂P_Z :=
      lintegral_prod_symm _
        (((hρ_aem.const_mul t).exp.mul hp_meas.aemeasurable).ennreal_ofReal)
    rw [hwd, lintegral_congr (fun xz ↦ congrFun hmul_eq xz), hswap]
    have hinner : (fun z ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (t * ρ (x, z)) * p x z)) ≤ᵐ[P_Z]
        fun _ ↦ ENNReal.ofReal (Real.exp (2 * C * t ^ 2 / 2)) := by
      filter_upwards [hcond, hae_fib] with z hz hfib
      obtain ⟨hint_t, hle_t⟩ := hfib.2.2 t
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (hz.2.2.1 x).le)]
      exact ENNReal.ofReal_le_ofReal (hle_t.trans_eq (by congr 1; ring))
    calc ∫⁻ z, (∫⁻ x, ENNReal.ofReal (Real.exp (t * ρ (x, z)) * p x z)) ∂P_Z
        ≤ ∫⁻ _z, ENNReal.ofReal (Real.exp (2 * C * t ^ 2 / 2)) ∂P_Z := lintegral_mono_ae hinner
      _ = ENNReal.ofReal (Real.exp (2 * C * t ^ 2 / 2)) := by simp
  have hint_exp : ∀ t : ℝ, Integrable (fun xz ↦ Real.exp (t * ρ xz)) ν := fun t ↦ by
    refine ⟨((hρ_ν.const_mul t).exp).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact (hlin_le t).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_exp, fun t ↦ ?_⟩
  have hle := hlin_le t
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_exp t)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)] at hle
  change mgf ρ ν t ≤ Real.exp (2 * C * t ^ 2 / 2)
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle

/-- Conditional score even-moment bound
`∫ ω, (univariateScore (p · (Z ω)) (X ω)) ^ (2 * k) ∂μ ≤ C ^ k * (2 * k - 1)‼`
under the assumptions of `hasSubgaussianMGF_cond_univariateScore_comp`. -/
theorem integral_cond_univariateScore_comp_pow_two_mul_le {Ω 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] {μ : Measure Ω} {P_Z : Measure 𝒵} [IsProbabilityMeasure P_Z]
    {X : Ω → ℝ} {Z : Ω → 𝒵} {p : ℝ → 𝒵 → ℝ} {C : ℝ}
    (hp_meas : Measurable (Function.uncurry p))
    (hcond : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z) ∧
      Differentiable ℝ (deriv (fun x ↦ p x z)) ∧ (∀ x, 0 < p x z) ∧
      (∫ x, p x z = 1) ∧ ∀ x, |deriv (univariateScore (fun y ↦ p y z)) x| ≤ C)
    (hXZ : HasLaw (fun ω ↦ (X ω, Z ω))
      ((volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2))) μ) (k : ℕ) :
    ∫ ω, (univariateScore (fun y ↦ p y (Z ω)) (X ω)) ^ (2 * k) ∂μ ≤
      C ^ k * ((2 * k - 1).doubleFactorial : ℝ) := by
  obtain ⟨z₀, hp₀, hp₀', hpos₀, hint₀, hC₀⟩ := hcond.exists
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp₀ hp₀' hpos₀ hint₀ hC₀
  set ν := (volume.prod P_Z).withDensity (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal (p xz.1 xz.2))
  set ρ : ℝ × 𝒵 → ℝ := fun xz ↦ univariateScore (fun y ↦ p y xz.2) xz.1
  have hρ_aem : AEMeasurable ρ (volume.prod P_Z) :=
    aemeasurable_uncurry_univariateScore hp_meas (hcond.mono fun _ h ↦ h.1)
  have hρ_ν : AEMeasurable ρ ν := hρ_aem.mono_ac (withDensity_absolutelyContinuous _ _)
  have hae_fib := ae_cond_univariateScore_moments_and_mgf_le hcond
  set B : ℝ := C ^ k * ((2 * k - 1).doubleFactorial : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hlin_le : ∫⁻ xz, ENNReal.ofReal ((ρ xz) ^ (2 * k)) ∂ν ≤ ENNReal.ofReal B := by
    have hwd : ∫⁻ xz, ENNReal.ofReal ((ρ xz) ^ (2 * k)) ∂ν =
        ∫⁻ xz, ENNReal.ofReal (p xz.1 xz.2) * ENNReal.ofReal ((ρ xz) ^ (2 * k))
          ∂(volume.prod P_Z) :=
      lintegral_withDensity_eq_lintegral_mul₀ hp_meas.ennreal_ofReal.aemeasurable
        ((hρ_aem.pow_const (2 * k)).ennreal_ofReal)
    have hmul_eq : (fun xz : ℝ × 𝒵 ↦
        ENNReal.ofReal (p xz.1 xz.2) * ENNReal.ofReal ((ρ xz) ^ (2 * k))) =
        fun xz ↦ ENNReal.ofReal ((ρ xz) ^ (2 * k) * p xz.1 xz.2) := funext fun xz ↦ by
      rw [mul_comm, ENNReal.ofReal_mul ((even_two_mul k).pow_nonneg _)]
    have hswap : ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal ((ρ xz) ^ (2 * k) * p xz.1 xz.2)
          ∂(volume.prod P_Z) =
        ∫⁻ z : 𝒵, (∫⁻ x : ℝ, ENNReal.ofReal ((ρ (x, z)) ^ (2 * k) * p x z) ∂volume) ∂P_Z :=
      lintegral_prod_symm _
        (((hρ_aem.pow_const (2 * k)).mul hp_meas.aemeasurable).ennreal_ofReal)
    rw [hwd, lintegral_congr (fun xz ↦ congrFun hmul_eq xz), hswap]
    have hinner : (fun z ↦ ∫⁻ x, ENNReal.ofReal ((ρ (x, z)) ^ (2 * k) * p x z)) ≤ᵐ[P_Z]
        fun _ ↦ ENNReal.ofReal B := by
      filter_upwards [hcond, hae_fib] with z hz hfib
      obtain ⟨hint_k, hle_k⟩ := hfib.2.1 k
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k
        (.of_forall fun x ↦ mul_nonneg ((even_two_mul k).pow_nonneg _) (hz.2.2.1 x).le)]
      exact ENNReal.ofReal_le_ofReal hle_k
    calc ∫⁻ z, (∫⁻ x, ENNReal.ofReal ((ρ (x, z)) ^ (2 * k) * p x z)) ∂P_Z
        ≤ ∫⁻ _z, ENNReal.ofReal B ∂P_Z := lintegral_mono_ae hinner
      _ = ENNReal.ofReal B := by simp
  have hint_ν : Integrable (fun xz ↦ (ρ xz) ^ (2 * k)) ν := by
    refine ⟨(hρ_ν.pow_const (2 * k)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (even_two_mul k).pow_nonneg _)]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ν
    (.of_forall fun _ ↦ (even_two_mul k).pow_nonneg _)] at hlin_le
  have hle_ν : ∫ xz, (ρ xz) ^ (2 * k) ∂ν ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB_nonneg).mp hlin_le
  have heq_map : ∫ ω, (univariateScore (fun y ↦ p y (Z ω)) (X ω)) ^ (2 * k) ∂μ =
      ∫ xz, (ρ xz) ^ (2 * k) ∂ν := by
    rw [← hXZ.map_eq, integral_map hXZ.aemeasurable (hXZ.map_eq.symm ▸ hint_ν.aestronglyMeasurable)]
  exact heq_map.trans_le hle_ν


end ScoreSubgaussian

end Papers.arxiv_2308_09207
