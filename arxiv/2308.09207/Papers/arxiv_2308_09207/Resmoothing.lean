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

public import Papers.arxiv_2308_09207.ResmoothingUnivariate

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Kernel Resmoothing Rate Theorem (Theorem 3)

Complete formalization of Section 3.1 and Appendix B of Harvey Klyne and Rajen D. Shah,
*Average partial effect estimation using double machine learning*
(`main_aos.tex`), building on the deterministic univariate
resmoothing bounds in `ResmoothingUnivariate`.

## Main declarations

- **Main theorem**:
  - `resmooth_hrate_theorem`: proves `A_f^{(n)} = O_𝒫(n^{-α})` and
    `E_f^{(n)} = O_𝒫(n^{2γ - α}) = o_𝒫(1)` for `h_n = c n^{-γ}` with `γ ∈ [α/4, α/2)`.
- **Non-vacuity witness**:
  - `exists_resmooth_hrate_witness`: joint witness for `resmooth_hrate_theorem` with a
    discontinuous (jump-perturbed) regression estimator on a two-parameter quadratic Gaussian
    model.

## Source correspondence

- `main_aos.tex`:
  - Section 3.1 (`\label{thm:hrate}`, lines 486–519) and Appendix B (lines 1388–1567):
    `resmooth_hrate_theorem`.

## Formalization Notes

- Appendix B (line 1463): the source proof bounds the cross term
  `∫ ρ (Δ * K_h) (Δ * K_h)' p` by pulling out `sup |Δ|`, which only gives `O_𝒫(n^{γ - α/2})`
  rather than the claimed `O_𝒫(n^{2γ - α})`. In `resmooth_univariate_score_sq_le` we apply
  pointwise Young's inequality `-2 (ρ u) u' ≤ (1/2) (ρ u)^2 + 2 (u')^2` inside the IBP identity,
  recovering the sharp bound and proving the exact stated rate
  `E_f^{(n)} = O_𝒫(n^{2γ - α}) = o_𝒫(1)`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

private lemma integrable_of_integral_eq_one_rs {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint

private lemma abs_taylor_rem_le_rs {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hC : ∀ t, |deriv (deriv f) t| ≤ C) (x u : ℝ) :
    |f (x + u) - (f x + u * deriv f x)| ≤ C * u ^ 2 / 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hbound : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 ≤ C * u ^ 2 / 2 + s * (f (x + u) - (f x + u * deriv f x)) := by
    intro s hs
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    set g : ℝ → ℝ := fun t ↦ C * t ^ 2 / 2 + s * (f (x + t) - (f x + t * deriv f x))
    have hg_d : ∀ t, HasDerivAt g (C * t + s * (deriv f (x + t) - deriv f x)) t := fun t ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ C * w ^ 2 / 2) (C * t) t := by
        have h0 := ((hasDerivAt_pow 2 t).const_mul C).div_const 2
        exact h0.congr_deriv (by ring)
      have h2 : HasDerivAt (fun w : ℝ ↦ f (x + w)) (deriv f (x + t)) t := by
        simpa [Function.comp_def] using
          (hf (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
      have h3 : HasDerivAt (fun w : ℝ ↦ f x + w * deriv f x) (deriv f x) t := by
        simpa using ((hasDerivAt_id t).mul_const (deriv f x)).const_add (f x)
      exact h1.add ((h2.sub h3).const_mul s)
    have hg_diff : Differentiable ℝ g := fun t ↦ (hg_d t).differentiableAt
    have hlip : ∀ t, |deriv f (x + t) - deriv f x| ≤ C * |t| := fun t ↦ by
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · rcases lt_or_gt_of_ne ht with hlt | hgt
        · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (deriv f) (show x + t < x by linarith)
            hf'.continuous.continuousOn hf'.differentiableOn
          have h1 : deriv f x - deriv f (x + t) = deriv (deriv f) c * (-t) := by
            have hne : x - (x + t) ≠ 0 := by linarith
            have hmul := (eq_div_iff hne).mp hc
            linarith
          calc |deriv f (x + t) - deriv f x| = |deriv f x - deriv f (x + t)| := abs_sub_comm _ _
            _ = |deriv (deriv f) c| * |t| := by rw [h1, abs_mul, abs_neg]
            _ ≤ C * |t| := mul_le_mul_of_nonneg_right (hC c) (abs_nonneg _)
        · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (deriv f) (show x < x + t by linarith)
            hf'.continuous.continuousOn hf'.differentiableOn
          have h1 : deriv f (x + t) - deriv f x = deriv (deriv f) c * t := by
            have hne : x + t - x ≠ 0 := by linarith
            have hmul := (eq_div_iff hne).mp hc
            linarith
          calc |deriv f (x + t) - deriv f x| = |deriv (deriv f) c| * |t| := by rw [h1, abs_mul]
            _ ≤ C * |t| := mul_le_mul_of_nonneg_right (hC c) (abs_nonneg _)
    have hg0 : g 0 = 0 := by simp [g]
    rcases le_total 0 u with hu | hu
    · have hm : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hg_diff.continuous.continuousOn hg_diff.differentiableOn fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hg_d t).deriv]
          have h1 : |s * (deriv f (x + t) - deriv f x)| ≤ C * t := by
            rw [abs_mul, hs_abs, one_mul]
            exact (hlip t).trans_eq (by rw [abs_of_pos ht])
          linarith [neg_le_of_abs_le h1]
      exact hg0 ▸ hm self_mem_Ici hu hu
    · have ha : AntitoneOn g (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        hg_diff.continuous.continuousOn hg_diff.differentiableOn fun t ht ↦ by
          rw [interior_Iic] at ht; rw [(hg_d t).deriv]
          have h1 : |s * (deriv f (x + t) - deriv f x)| ≤ C * (-t) := by
            rw [abs_mul, hs_abs, one_mul]
            exact (hlip t).trans_eq (by rw [abs_of_neg ht])
          linarith [le_of_abs_le h1]
      exact hg0 ▸ ha hu self_mem_Iic hu
  rw [abs_le]
  constructor
  · linarith [hbound 1 (Or.inl rfl)]
  · linarith [hbound (-1) (Or.inr rfl)]

private lemma aemeasurable_uncurry_deriv_rs {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} [SFinite P_Z] {h : ℝ → 𝒵 → ℝ}
    (hh_aem : AEMeasurable (Function.uncurry h) (volume.prod P_Z))
    (hh_diff : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ h x z)) :
    AEMeasurable (fun xz : ℝ × 𝒵 ↦ deriv (fun u ↦ h u xz.2) xz.1) (volume.prod P_Z) := by
  have hae :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P_Z)).ae hh_diff
  set dq : ℕ → ℝ × 𝒵 → ℝ := fun n xz ↦
    ((n : ℝ) + 1) * (h (xz.1 + 1 / ((n : ℝ) + 1)) xz.2 - h xz.1 xz.2)
  have hdq_aem : ∀ n, AEMeasurable (dq n) (volume.prod P_Z) := fun n ↦ by
    have hshift : MeasurePreserving (fun xz : ℝ × 𝒵 ↦ (xz.1 + 1 / ((n : ℝ) + 1), xz.2))
        (volume.prod P_Z) (volume.prod P_Z) :=
      (measurePreserving_add_right volume (1 / ((n : ℝ) + 1))).prod (MeasurePreserving.id P_Z)
    exact ((hh_aem.comp_quasiMeasurePreserving hshift.quasiMeasurePreserving).sub
      hh_aem).const_mul _
  have hd_tendsto : ∀ᵐ xz : ℝ × 𝒵 ∂(volume.prod P_Z),
      Tendsto (fun n ↦ dq n xz) atTop (𝓝 (deriv (fun u ↦ h u xz.2) xz.1)) := by
    filter_upwards [hae] with xz hxz
    have hstep : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
    refine (((hxz xz.1).hasDerivAt.tendsto_slope_zero).comp hstep).congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv, dq]
  exact aemeasurable_of_tendsto_metrizable_ae' (β := ℝ) hdq_aem hd_tendsto

/-! ### 3. Conditional Product-Space Resmoothing Bounds and Theorem 3 -/

section Theorem3

private lemma resmooth_univariate_fHat_sq_le {p f fTilde : ℝ → ℝ} {C Cf M h : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hCf : ∀ x, |deriv (deriv f) x| ≤ Cf)
    (hΔ_meas : Measurable (fun x ↦ f x - fTilde x))
    (hM : 0 ≤ M) (hΔ_bdd : ∀ x, |f x - fTilde x| ≤ M)
    (hh : 0 < h) (hh_small : (9 * C / 2) * h ^ 2 ≤ 1 / 4)
    (hfz : ∀ x, Integrable (fun w ↦ f (x + h * w)) (gaussianReal 0 1))
    (hftz : ∀ x, Integrable (fun w ↦ fTilde (x + h * w)) (gaussianReal 0 1)) :
    let Δ : ℝ → ℝ := fun x ↦ f x - fTilde x
    let C_A : ℝ := (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (1 + 6 / (18 * C))
    ∫⁻ x, ENNReal.ofReal ((f x - resmoothEst h fTilde x) ^ 2 * p x) ≤
      ENNReal.ofReal ((1 / 2) * Cf ^ 2 * h ^ 4 +
        2 * (∫ x, Δ x ^ 2 * p x) +
        2 * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x ^ 4 * p x)) := by
  intro Δ C_A
  have hint_p := integrable_of_integral_eq_one_rs hint
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf 0)
  have hresΔ_meas : Measurable (resmoothEst h Δ) := by
    have heq : resmoothEst h Δ = fun x ↦ ∫ w, Δ (x + h * w) ∂gaussianReal 0 1 :=
      funext fun x ↦ resmoothEst_def h Δ x
    rw [heq]
    have hm : Measurable (fun xw : ℝ × ℝ ↦ Δ (xw.1 + h * xw.2)) :=
      hΔ_meas.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hsplit (x : ℝ) : (f x - resmoothEst h fTilde x) ^ 2 ≤
      2 * (Cf * h ^ 2 / 2) ^ 2 + 2 * resmoothEst h Δ x ^ 2 := by
    have heq : f x - resmoothEst h fTilde x =
        (f x - resmoothEst h f x) + resmoothEst h Δ x := by
      dsimp only [Δ]; rw [resmoothEst_sub (hfz x) (hftz x)]; ring
    rw [heq]
    have hbias := abs_resmoothEst_sub_le_of_abs_deriv_deriv_le hf hf' hCf h x
    have hbias_sq : (f x - resmoothEst h f x) ^ 2 ≤ (Cf * h ^ 2 / 2) ^ 2 := by
      rw [show (f x - resmoothEst h f x) ^ 2 = |resmoothEst h f x - f x| ^ 2 by rw [sq_abs]; ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hbias 2
    nlinarith [sq_nonneg ((f x - resmoothEst h f x) - resmoothEst h Δ x)]
  have hres_int : Integrable (fun x ↦ resmoothEst h Δ x ^ 2 * p x) volume := by
    refine (hint_p.const_mul (M ^ 2)).mono'
      ((hresΔ_meas.pow_const 2).mul hp.continuous.measurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le), ← sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_resmoothEst_le_of_abs_le hM hΔ_bdd x) 2) (hpos x).le
  have huni := (resmooth_univariate_sq_and_deriv_le hp hp' hpos hint hC
    hΔ_meas hM hΔ_bdd hh hh_small).1
  have hrhs_eq : (fun x ↦ (2 * (Cf * h ^ 2 / 2) ^ 2 + 2 * resmoothEst h Δ x ^ 2) * p x) =
      fun x ↦ (2 * (Cf * h ^ 2 / 2) ^ 2) * p x + 2 * (resmoothEst h Δ x ^ 2 * p x) :=
    funext fun x ↦ by ring
  have hrhs_int : Integrable
      (fun x ↦ (2 * (Cf * h ^ 2 / 2) ^ 2 + 2 * resmoothEst h Δ x ^ 2) * p x) volume := by
    rw [hrhs_eq]; exact (hint_p.const_mul _).add (hres_int.const_mul 2)
  have hmono : ∫⁻ x, ENNReal.ofReal ((f x - resmoothEst h fTilde x) ^ 2 * p x) ≤
      ∫⁻ x, ENNReal.ofReal ((2 * (Cf * h ^ 2 / 2) ^ 2 + 2 * resmoothEst h Δ x ^ 2) * p x) :=
    lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hsplit x) (hpos x).le)
  refine hmono.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int
    (.of_forall fun x ↦ mul_nonneg (by positivity) (hpos x).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hrhs_eq, integral_add (hint_p.const_mul _) (hres_int.const_mul 2),
    integral_const_mul, integral_const_mul, hint, mul_one]
  have hcoef : 2 * (Cf * h ^ 2 / 2) ^ 2 = (1 / 2) * Cf ^ 2 * h ^ 4 := by ring
  have hC_A_eq : C_A = (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (1 + 6 / (18 * C)) := rfl
  rw [← hC_A_eq] at huni
  have hswap : 2 * (h ^ 2 * C_A * Real.sqrt (∫ x, Δ x ^ 4 * p x)) =
      2 * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x ^ 4 * p x) := by ring
  linarith

private lemma resmooth_univariate_fHat_deriv_score_sq_le {p f fTilde : ℝ → ℝ} {C Cf M h : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p))
    (hpos : ∀ x, 0 < p x) (hint : ∫ x, p x = 1)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hCf : ∀ x, |deriv (deriv f) x| ≤ Cf)
    (hΔ_meas : Measurable (fun x ↦ f x - fTilde x))
    (hM : 0 ≤ M) (hΔ_bdd : ∀ x, |f x - fTilde x| ≤ M)
    (hh : 0 < h) (hh_small : (9 * C / 2) * h ^ 2 ≤ 1 / 4)
    (hfz : ∀ x, Integrable (fun w ↦ f (x + h * w)) (gaussianReal 0 1))
    (hftz : ∀ x, Integrable (fun w ↦ fTilde (x + h * w)) (gaussianReal 0 1)) :
    let Δ : ℝ → ℝ := fun x ↦ f x - fTilde x
    let C_A : ℝ := (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (1 + 6 / (18 * C))
    let C_D : ℝ := (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (6 + 60 / (18 * C))
    ∫⁻ x, ENNReal.ofReal ((deriv f x - deriv (resmoothEst h fTilde) x +
        univariateScore p x * (f x - resmoothEst h fTilde x)) ^ 2 * p x) ≤
      ENNReal.ofReal ((8 / Real.pi) * Cf ^ 2 * h ^ 2 + C * Cf ^ 2 * h ^ 4 +
        8 * C * (∫ x, Δ x ^ 2 * p x) +
        8 * C * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x ^ 4 * p x) +
        20 * h⁻¹ ^ 2 * (∫ x, Δ x ^ 2 * p x) +
        20 * C_D * Real.sqrt (∫ x, Δ x ^ 4 * p x)) := by
  intro Δ C_A C_D
  have hint_p := integrable_of_integral_eq_one_rs hint
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf 0)
  have hresΔ_meas : Measurable (resmoothEst h Δ) := by
    have heq : resmoothEst h Δ = fun x ↦ ∫ w, Δ (x + h * w) ∂gaussianReal 0 1 :=
      funext fun x ↦ resmoothEst_def h Δ x
    rw [heq]
    have hm : Measurable (fun xw : ℝ × ℝ ↦ Δ (xw.1 + h * xw.2)) :=
      hΔ_meas.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hresDeriv_meas : Measurable (resmoothDeriv h Δ) := by
    have heq : resmoothDeriv h Δ = fun x ↦ h⁻¹ * ∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1 :=
      funext fun x ↦ resmoothDeriv_def h Δ x
    rw [heq]
    have hm : Measurable (fun xw : ℝ × ℝ ↦ xw.2 * Δ (xw.1 + h * xw.2)) :=
      measurable_snd.mul (hΔ_meas.comp (measurable_fst.add (measurable_const.mul measurable_snd)))
    exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable
  have hρ2_int : Integrable (fun x ↦ univariateScore p x ^ 2 * p x) volume := by
    simpa using integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hC 1
  have hρ2_le : ∫ x, univariateScore p x ^ 2 * p x ≤ C := by
    have h1 := integral_univariateScore_pow_two_mul_mul_le hp hp' hpos hint hC 1
    simpa [Nat.doubleFactorial] using h1
  have hsplit (x : ℝ) : (deriv f x - deriv (resmoothEst h fTilde) x +
        univariateScore p x * (f x - resmoothEst h fTilde x)) ^ 2 ≤
      4 * (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2 +
      4 * (univariateScore p x ^ 2 * (Cf * h ^ 2 / 2) ^ 2) +
      4 * deriv (resmoothEst h Δ) x ^ 2 +
      4 * (univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2) := by
    have hres_sub_eq : resmoothEst h Δ = fun y ↦ resmoothEst h f y - resmoothEst h fTilde y :=
      funext fun y ↦ resmoothEst_sub (hfz y) (hftz y)
    have hd_fP := hasDerivAt_resmoothEst_gaussian (g := f) hh hfz x
    have hd_fT := hasDerivAt_resmoothEst_gaussian (g := fTilde) hh hftz x
    have hd_Δ : deriv (resmoothEst h Δ) x =
        deriv (resmoothEst h f) x - deriv (resmoothEst h fTilde) x := by
      have hd_sub : HasDerivAt (fun y ↦ resmoothEst h f y - resmoothEst h fTilde y)
          (resmoothDeriv h f x - resmoothDeriv h fTilde x) x := hd_fP.sub hd_fT
      rw [hres_sub_eq, hd_sub.deriv, hd_fP.deriv, hd_fT.deriv]
    have hval_split : deriv f x - deriv (resmoothEst h fTilde) x +
          univariateScore p x * (f x - resmoothEst h fTilde x) =
        (deriv f x - deriv (resmoothEst h f) x) +
        univariateScore p x * (f x - resmoothEst h f x) +
        deriv (resmoothEst h Δ) x +
        univariateScore p x * resmoothEst h Δ x := by
      rw [hd_Δ, show f x - resmoothEst h fTilde x =
        (f x - resmoothEst h f x) + resmoothEst h Δ x by rw [hres_sub_eq]; ring]
      ring
    rw [hval_split]
    have h4sq (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤
        4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg ((a + b) - (c + d))]
    have hdb := abs_deriv_resmoothEst_sub_le_of_abs_deriv_deriv_le hh hf hf' hCf x
    have hdb_sq : (deriv f x - deriv (resmoothEst h f) x) ^ 2 ≤
        (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2 := by
      rw [show (deriv f x - deriv (resmoothEst h f) x) ^ 2 =
          |deriv (resmoothEst h f) x - deriv f x| ^ 2 by rw [sq_abs]; ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hdb 2
    have hvb := abs_resmoothEst_sub_le_of_abs_deriv_deriv_le hf hf' hCf h x
    have hvb_sq : (f x - resmoothEst h f x) ^ 2 ≤ (Cf * h ^ 2 / 2) ^ 2 := by
      rw [show (f x - resmoothEst h f x) ^ 2 =
          |resmoothEst h f x - f x| ^ 2 by rw [sq_abs]; ring]
      exact pow_le_pow_left₀ (abs_nonneg _) hvb 2
    have hstep := h4sq (deriv f x - deriv (resmoothEst h f) x)
      (univariateScore p x * (f x - resmoothEst h f x))
      (deriv (resmoothEst h Δ) x)
      (univariateScore p x * resmoothEst h Δ x)
    rw [mul_pow, mul_pow] at hstep
    have hmul_vb : univariateScore p x ^ 2 * (f x - resmoothEst h f x) ^ 2 ≤
        univariateScore p x ^ 2 * (Cf * h ^ 2 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hvb_sq (sq_nonneg _)
    linarith
  have huni := resmooth_univariate_sq_and_deriv_le hp hp' hpos hint hC
    hΔ_meas hM hΔ_bdd hh hh_small
  have hscore_ibp := resmooth_univariate_score_sq_le hp hp' hpos hint hC
    hΔ_meas hM hΔ_bdd hh
  have hres'_int : Integrable (fun x ↦ deriv (resmoothEst h Δ) x ^ 2 * p x) volume := by
    have hderiv_eq (x : ℝ) : deriv (resmoothEst h Δ) x = resmoothDeriv h Δ x :=
      deriv_resmoothEst_gaussian hh (fun y ↦ Integrable.of_bound
        (hΔ_meas.comp (measurable_const.add (measurable_const.mul measurable_id))
          ).aestronglyMeasurable M (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hΔ_bdd _)) x
    simp_rw [hderiv_eq]
    have hbdd (x : ℝ) : |resmoothDeriv h Δ x| ≤ h⁻¹ * M := by
      rw [resmoothDeriv_def, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
      have hwabs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
      have hwΔ : Integrable (fun w : ℝ ↦ |w * Δ (x + h * w)|) (gaussianReal 0 1) := by
        refine (hwabs.const_mul M).mono'
          (continuous_abs.measurable.comp (measurable_id.mul (hΔ_meas.comp
            (measurable_const.add (measurable_const.mul measurable_id))))).aestronglyMeasurable
          (.of_forall fun w ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_left (hΔ_bdd _) (abs_nonneg w))
      have hwabs_le : ∫ w : ℝ, |w| ∂gaussianReal 0 1 ≤ 1 := by
        rw [TauCeti.Probability.integral_abs_gaussianReal]
        have h1 : 2 * (1 : ℝ≥0) / Real.pi ≤ 1 := by
          rw [NNReal.coe_one, mul_one, div_le_one Real.pi_pos]; exact Real.two_le_pi
        exact (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
      calc |∫ w, w * Δ (x + h * w) ∂gaussianReal 0 1|
          ≤ ∫ w, |w * Δ (x + h * w)| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
        _ ≤ ∫ w, M * |w| ∂gaussianReal 0 1 := integral_mono hwΔ (hwabs.const_mul M) fun w ↦ by
            rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hΔ_bdd _) (abs_nonneg w)
        _ = M * ∫ w, |w| ∂gaussianReal 0 1 := integral_const_mul _ _
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hwabs_le hM
        _ = M := mul_one M
    refine (hint_p.const_mul ((h⁻¹ * M) ^ 2)).mono'
      ((hresDeriv_meas.pow_const 2).mul hp.continuous.measurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le), ← sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbdd x) 2) (hpos x).le
  have hρ2res_int : Integrable (fun x ↦
      univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2 * p x) volume := by
    refine (hρ2_int.const_mul (M ^ 2)).mono'
      ((((continuous_univariateScore hp hp' hpos).measurable.pow_const 2).mul
        (hresΔ_meas.pow_const 2)).mul hp.continuous.measurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hpos x).le)]
    have h1 : resmoothEst h Δ x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_resmoothEst_le_of_abs_le hM hΔ_bdd x) 2
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg (univariateScore p x))) (hpos x).le
    linarith
  have hAi : Integrable (fun x ↦ (4 * (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2) * p x) volume :=
    hint_p.const_mul _
  have hBi : Integrable (fun x ↦
      (4 * (Cf * h ^ 2 / 2) ^ 2) * (univariateScore p x ^ 2 * p x)) volume :=
    hρ2_int.const_mul _
  have hCi : Integrable (fun x ↦ 4 * (deriv (resmoothEst h Δ) x ^ 2 * p x)) volume :=
    hres'_int.const_mul 4
  have hDi : Integrable (fun x ↦
      4 * (univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2 * p x)) volume :=
    hρ2res_int.const_mul 4
  have hABi : Integrable (fun x ↦ (4 * (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2) * p x +
      (4 * (Cf * h ^ 2 / 2) ^ 2) * (univariateScore p x ^ 2 * p x)) volume := hAi.add hBi
  have hCDi : Integrable (fun x ↦ 4 * (deriv (resmoothEst h Δ) x ^ 2 * p x) +
      4 * (univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2 * p x)) volume := hCi.add hDi
  have hrhs_eq : (fun x ↦ (4 * (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2 +
      4 * (univariateScore p x ^ 2 * (Cf * h ^ 2 / 2) ^ 2) +
      4 * deriv (resmoothEst h Δ) x ^ 2 +
      4 * (univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2)) * p x) =
      fun x ↦ ((4 * (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2) * p x +
        (4 * (Cf * h ^ 2 / 2) ^ 2) * (univariateScore p x ^ 2 * p x)) +
        (4 * (deriv (resmoothEst h Δ) x ^ 2 * p x) +
        4 * (univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2 * p x)) :=
    funext fun x ↦ by ring
  have hrhs_int : Integrable (fun x ↦
      (4 * (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2 +
        4 * (univariateScore p x ^ 2 * (Cf * h ^ 2 / 2) ^ 2) +
        4 * deriv (resmoothEst h Δ) x ^ 2 +
        4 * (univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2)) * p x) volume := by
    rw [hrhs_eq]; exact hABi.add hCDi
  have hmono : ∫⁻ x, ENNReal.ofReal ((deriv f x - deriv (resmoothEst h fTilde) x +
        univariateScore p x * (f x - resmoothEst h fTilde x)) ^ 2 * p x) ≤
      ∫⁻ x, ENNReal.ofReal ((4 * (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2 +
        4 * (univariateScore p x ^ 2 * (Cf * h ^ 2 / 2) ^ 2) +
        4 * deriv (resmoothEst h Δ) x ^ 2 +
        4 * (univariateScore p x ^ 2 * resmoothEst h Δ x ^ 2)) * p x) :=
    lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hsplit x) (hpos x).le)
  refine hmono.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int
    (.of_forall fun x ↦ mul_nonneg (by positivity) (hpos x).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hrhs_eq, integral_add hABi hCDi, integral_add hAi hBi, integral_add hCi hDi,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hint, mul_one]
  have hsq_pi : 4 * (Real.sqrt (2 / Real.pi) * Cf * h) ^ 2 = (8 / Real.pi) * Cf ^ 2 * h ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hterm_rho : 4 * (Cf * h ^ 2 / 2) ^ 2 * ∫ x, univariateScore p x ^ 2 * p x ≤
      C * Cf ^ 2 * h ^ 4 := by
    calc 4 * (Cf * h ^ 2 / 2) ^ 2 * ∫ x, univariateScore p x ^ 2 * p x
        ≤ 4 * (Cf * h ^ 2 / 2) ^ 2 * C := mul_le_mul_of_nonneg_left hρ2_le (by positivity)
      _ = C * Cf ^ 2 * h ^ 4 := by ring
  have hC_A_eq : C_A = (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (1 + 6 / (18 * C)) := rfl
  have hC_D_eq : C_D = (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (6 + 60 / (18 * C)) := rfl
  rw [← hC_A_eq, ← hC_D_eq] at huni
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hswap : 8 * C * (h ^ 2 * C_A * Real.sqrt (∫ x, Δ x ^ 4 * p x)) =
      8 * C * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x ^ 4 * p x) := by ring
  nlinarith [huni.1, huni.2, hscore_ibp, hsq_pi, hterm_rho, hC_pos]

private lemma resmooth_cond_bounds {𝒵 : Type*} [MeasurableSpace 𝒵] {P_Z : Measure 𝒵}
    [IsProbabilityMeasure P_Z] {p_P f_P fTilde : ℝ → 𝒵 → ℝ} {C_f : 𝒵 → ℝ} {C M M_f h : ℝ}
    (hp_aem : Measurable (Function.uncurry p_P))
    (hfP_aem : Measurable (Function.uncurry f_P))
    (hfTilde_aem : Measurable (Function.uncurry fTilde))
    (hC_pos : 0 < C)
    (hp_cond : ∀ᵐ z ∂P_Z, Differentiable ℝ (p_P · z) ∧ Differentiable ℝ (deriv (p_P · z)) ∧
      (∀ x, 0 < p_P x z) ∧ (∫ x, p_P x z = 1) ∧
      (∀ x, |deriv (univariateScore (p_P · z)) x| ≤ C))
    (hfP_cond : ∀ᵐ z ∂P_Z, Differentiable ℝ (f_P · z) ∧ Differentiable ℝ (deriv (f_P · z)) ∧
      ∀ x, |deriv (deriv (f_P · z)) x| ≤ C_f z)
    (hCf_int : Integrable (fun z ↦ C_f z ^ 2) P_Z)
    (hCf_le : ∫ z, C_f z ^ 2 ∂P_Z ≤ M_f)
    (hM : 0 ≤ M) (hΔ_bdd : ∀ x z, |f_P x z - fTilde x z| ≤ M)
    (hh : 0 < h) (hh_small : (9 * C / 2) * h ^ 2 ≤ 1 / 4) :
    let P_XZ : Measure (ℝ × 𝒵) :=
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p_P xz.1 xz.2))
    let fHat : ℝ → 𝒵 → ℝ := fun x z ↦ resmoothEst h (fTilde · z) x
    let A_tilde : ℝ := ∫ xz : ℝ × 𝒵, (f_P xz.1 xz.2 - fTilde xz.1 xz.2) ^ 2 ∂P_XZ
    let B_tilde : ℝ := Real.sqrt (∫ xz : ℝ × 𝒵, (f_P xz.1 xz.2 - fTilde xz.1 xz.2) ^ 4 ∂P_XZ)
    let C_A : ℝ := (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (1 + 6 / (18 * C))
    let C_D : ℝ := (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (6 + 60 / (18 * C))
    ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal ((f_P xz.1 xz.2 - fHat xz.1 xz.2) ^ 2) ∂P_XZ ≤
      ENNReal.ofReal ((1 / 2) * M_f * h ^ 4 + 2 * A_tilde + 2 * C_A * h ^ 2 * B_tilde) ∧
    ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal ((deriv (f_P · xz.2) xz.1 - deriv (fHat · xz.2) xz.1 +
        condScore1D p_P xz.1 xz.2 * (f_P xz.1 xz.2 - fHat xz.1 xz.2)) ^ 2) ∂P_XZ ≤
      ENNReal.ofReal ((8 / Real.pi) * M_f * h ^ 2 + C * M_f * h ^ 4 +
        8 * C * A_tilde + 8 * C * C_A * h ^ 2 * B_tilde +
        20 * h⁻¹ ^ 2 * A_tilde + 20 * C_D * B_tilde) := by
  intro P_XZ fHat A_tilde B_tilde C_A C_D
  set Δ : ℝ → 𝒵 → ℝ := fun x z ↦ f_P x z - fTilde x z
  have hΔ_meas : Measurable (Function.uncurry Δ) := hfP_aem.sub hfTilde_aem
  have hp_aem' : AEMeasurable (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal (p_P xz.1 xz.2))
      (volume.prod P_Z) := hp_aem.ennreal_ofReal.aemeasurable
  have hp_nn : ∀ᵐ xz ∂(volume.prod P_Z), 0 ≤ p_P xz.1 xz.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hp_cond).mono fun xz hxz ↦ (hxz.2.2.1 xz.1).le
  have hPXZ_prob : IsProbabilityMeasure P_XZ := by
    refine ⟨?_⟩
    dsimp only [P_XZ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod_symm _ hp_aem']
    have hae : (fun z ↦ ∫⁻ x, ENNReal.ofReal (p_P x z)) =ᵐ[P_Z] fun _ ↦ 1 := by
      filter_upwards [hp_cond] with z ⟨_, _, hpos, hint, _⟩
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one_rs hint)
        (.of_forall fun x ↦ (hpos x).le), hint, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]
  have hlint_eq_z (g : ℝ → 𝒵 → ℝ) (hg_meas : Measurable (Function.uncurry g))
      (hg_nn : ∀ x z, 0 ≤ g x z) :
      ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal (g xz.1 xz.2) ∂P_XZ =
        ∫⁻ z, (∫⁻ x, ENNReal.ofReal (g x z * p_P x z)) ∂P_Z := by
    dsimp only [P_XZ]
    have hg_aem' : AEMeasurable (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal (g xz.1 xz.2))
        (volume.prod P_Z) := hg_meas.ennreal_ofReal.aemeasurable
    have hgp_aem' : AEMeasurable (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal (g xz.1 xz.2 * p_P xz.1 xz.2))
        (volume.prod P_Z) := (hg_meas.mul hp_aem).ennreal_ofReal.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hp_aem' hg_aem']
    simp only [Pi.mul_apply]
    have hcongr : (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal (p_P xz.1 xz.2) * ENNReal.ofReal (g xz.1 xz.2))
        =ᵐ[volume.prod P_Z] fun xz ↦ ENNReal.ofReal (g xz.1 xz.2 * p_P xz.1 xz.2) := by
      filter_upwards [hp_nn] with xz hxz
      rw [mul_comm, ← ENNReal.ofReal_mul (hg_nn xz.1 xz.2)]
    rw [lintegral_congr_ae hcongr, lintegral_prod_symm _ hgp_aem']
  have hΔ2_int_PXZ : Integrable (fun xz : ℝ × 𝒵 ↦ Δ xz.1 xz.2 ^ 2) P_XZ :=
    Integrable.of_bound (hΔ_meas.pow_const 2).aestronglyMeasurable (M ^ 2) (.of_forall fun xz ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd xz.1 xz.2) 2)
  have hΔ4_int_PXZ : Integrable (fun xz : ℝ × 𝒵 ↦ Δ xz.1 xz.2 ^ 4) P_XZ :=
    Integrable.of_bound (hΔ_meas.pow_const 4).aestronglyMeasurable (M ^ 4) (.of_forall fun xz ↦ by
      rw [Real.norm_of_nonneg (by positivity), show Δ xz.1 xz.2 ^ 4 = |Δ xz.1 xz.2| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd xz.1 xz.2) 4)
  have hΔ2_prod : Integrable (fun xz : ℝ × 𝒵 ↦ Δ xz.1 xz.2 ^ 2 * p_P xz.1 xz.2)
      (volume.prod P_Z) := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀' hp_aem'
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hΔ2_int_PXZ
    refine h1.congr ?_
    filter_upwards [hp_nn] with xz hxz
    rw [ENNReal.toReal_ofReal hxz, smul_eq_mul, mul_comm]
  have hΔ4_prod : Integrable (fun xz : ℝ × 𝒵 ↦ Δ xz.1 xz.2 ^ 4 * p_P xz.1 xz.2)
      (volume.prod P_Z) := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀' hp_aem'
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hΔ4_int_PXZ
    refine h1.congr ?_
    filter_upwards [hp_nn] with xz hxz
    rw [ENNReal.toReal_ofReal hxz, smul_eq_mul, mul_comm]
  have hA_eq : A_tilde = ∫ z, (∫ x, Δ x z ^ 2 * p_P x z) ∂P_Z := by
    dsimp only [A_tilde, P_XZ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp_aem'
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h1 : ∫ xz : ℝ × 𝒵, (ENNReal.ofReal (p_P xz.1 xz.2)).toReal • Δ xz.1 xz.2 ^ 2
        ∂(volume.prod P_Z) =
        ∫ xz : ℝ × 𝒵, Δ xz.1 xz.2 ^ 2 * p_P xz.1 xz.2 ∂(volume.prod P_Z) :=
      integral_congr_ae (hp_nn.mono fun xz hxz ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal hxz, smul_eq_mul, mul_comm])
    rw [h1, integral_prod_symm _ hΔ2_prod]
  have hB_sq_eq : ∫ z, (∫ x, Δ x z ^ 4 * p_P x z) ∂P_Z =
      ∫ xz : ℝ × 𝒵, Δ xz.1 xz.2 ^ 4 ∂P_XZ := by
    dsimp only [P_XZ]
    rw [← integral_prod_symm _ hΔ4_prod,
      integral_withDensity_eq_integral_toReal_smul₀ hp_aem'
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hp_nn.mono fun xz hxz ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hxz, smul_eq_mul, mul_comm])
  have hBz_int : Integrable (fun z ↦ Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) P_Z := by
    have hmeas : AEStronglyMeasurable (fun z ↦ Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) P_Z :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        hΔ4_prod.integral_prod_right.aestronglyMeasurable
    refine Integrable.of_bound hmeas (M ^ 2) ?_
    filter_upwards [hp_cond] with z ⟨_, _, hpos, hint, _⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h4le : ∫ x, Δ x z ^ 4 * p_P x z ≤ M ^ 4 := by
      have hint_p := integrable_of_integral_eq_one_rs hint
      calc ∫ x, Δ x z ^ 4 * p_P x z
          ≤ ∫ x, M ^ 4 * p_P x z := by
            refine integral_mono ?_ (hint_p.const_mul (M ^ 4)) fun x ↦ ?_
            · refine (hint_p.const_mul (M ^ 4)).mono'
                (((hΔ_meas.comp measurable_prodMk_right).pow_const 4).mul
                  (hp_aem.comp measurable_prodMk_right)).aestronglyMeasurable
                  (.of_forall fun x ↦ ?_)
              rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hpos x).le)]
              have h4 : Δ x z ^ 4 ≤ M ^ 4 := by
                rw [show Δ x z ^ 4 = |Δ x z| ^ 4 by
                  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
                exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd x z) 4
              exact mul_le_mul_of_nonneg_right h4 (hpos x).le
            · have h4 : Δ x z ^ 4 ≤ M ^ 4 := by
                rw [show Δ x z ^ 4 = |Δ x z| ^ 4 by
                  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
                exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd x z) 4
              exact mul_le_mul_of_nonneg_right h4 (hpos x).le
        _ = M ^ 4 := by rw [integral_const_mul, hint, mul_one]
    calc Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)
        ≤ Real.sqrt ((M ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [show (M ^ 2) ^ 2 = M ^ 4 by ring])
      _ = M ^ 2 := Real.sqrt_sq (sq_nonneg M)
  have hBz_le : ∫ z, Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) ∂P_Z ≤ B_tilde := by
    have hlp : MemLp (fun z ↦ Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) (ENNReal.ofReal 2) P_Z := by
      rw [ENNReal.ofReal_ofNat]
      refine (memLp_two_iff_integrable_sq hBz_int.aestronglyMeasurable).mpr ?_
      refine hΔ4_prod.integral_prod_right.congr ?_
      filter_upwards [hp_cond] with z ⟨_, _, hpos, _, _⟩
      exact (Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (by positivity) (hpos x).le)).symm
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hlp
      (memLp_const (1 : ℝ))
    have h1 : ∫ z, Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) ∂P_Z ≤
        ∫ z, ‖Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)‖ * ‖(1 : ℝ)‖ ∂P_Z :=
      le_of_eq (integral_congr_ae (.of_forall fun z ↦ by
        dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one, mul_one]))
    refine (h1.trans hcs).trans_eq ?_
    simp only [norm_one, Real.one_rpow, integral_const, probReal_univ, one_smul, mul_one]
    rw [← Real.sqrt_eq_rpow]
    dsimp only [B_tilde]
    rw [← hB_sq_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hp_cond] with z ⟨_, _, hpos, _, _⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
      Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (by positivity) (hpos x).le)]
  have hfHat_meas : Measurable (Function.uncurry fHat) := by
    have heq : Function.uncurry fHat = fun xz : ℝ × 𝒵 ↦
        ∫ w, fTilde (xz.1 + h * w) xz.2 ∂gaussianReal 0 1 :=
      funext fun xz ↦ resmoothEst_def h (fTilde · xz.2) xz.1
    rw [heq]
    have hm : Measurable (fun xzw : (ℝ × 𝒵) × ℝ ↦ fTilde (xzw.1.1 + h * xzw.2) xzw.1.2) :=
      hfTilde_aem.comp (((measurable_fst.comp measurable_fst).add
        (measurable_const.mul measurable_snd)).prodMk (measurable_snd.comp measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hfP_gauss_int : ∀ᵐ z ∂P_Z, ∀ x,
      Integrable (fun w ↦ f_P (x + h * w) z) (gaussianReal 0 1) := by
    filter_upwards [hfP_cond] with z ⟨hf, hf', hCf⟩ x
    have hCf0 : 0 ≤ C_f z := (abs_nonneg _).trans (hCf 0)
    have htaylor (w : ℝ) : |f_P (x + h * w) z| ≤
        |f_P x z| + (h * |deriv (f_P · z) x|) * |w| + ((C_f z * h ^ 2) / 2) * w ^ 2 := by
      have hsub := abs_taylor_rem_le_rs hf hf' hCf x (h * w)
      have htri : |f_P (x + h * w) z| ≤
          |f_P (x + h * w) z - (f_P x z + h * w * deriv (f_P · z) x)| +
            |f_P x z + h * w * deriv (f_P · z) x| := by
        have h1 := abs_add_le (f_P (x + h * w) z - (f_P x z + h * w * deriv (f_P · z) x))
          (f_P x z + h * w * deriv (f_P · z) x)
        simpa [sub_add_cancel] using h1
      have hlin : |f_P x z + h * w * deriv (f_P · z) x| ≤
          |f_P x z| + (h * |deriv (f_P · z) x|) * |w| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hh]; linarith
      have hquad : C_f z * (h * w) ^ 2 / 2 = ((C_f z * h ^ 2) / 2) * w ^ 2 := by ring
      linarith
    have hw1 : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 1) :=
      TauCeti.Probability.integrable_abs_gaussianReal 0 1
    have hw2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
    refine (((integrable_const |f_P x z|).add (hw1.const_mul _)).add (hw2.const_mul _)).mono'
      (hf.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact htaylor w)
  have hfTilde_gauss_int : ∀ᵐ z ∂P_Z, ∀ x,
      Integrable (fun w ↦ fTilde (x + h * w) z) (gaussianReal 0 1) := by
    filter_upwards [hfP_gauss_int] with z hfz x
    have hΔ_int : Integrable (fun w ↦ Δ (x + h * w) z) (gaussianReal 0 1) :=
      Integrable.of_bound
        ((hΔ_meas.comp ((measurable_const.add (measurable_const.mul measurable_id)).prodMk
          measurable_const)).aestronglyMeasurable) M (.of_forall fun w ↦ by
            rw [Real.norm_eq_abs]; exact hΔ_bdd _ z)
    exact ((hfz x).sub hΔ_int).congr (.of_forall fun w ↦ by dsimp [Δ]; ring)
  have hz_bound1 : ∀ᵐ z ∂P_Z,
      ∫⁻ x, ENNReal.ofReal ((f_P x z - fHat x z) ^ 2 * p_P x z) ≤
        ENNReal.ofReal ((1 / 2) * C_f z ^ 2 * h ^ 4 +
          2 * (∫ x, Δ x z ^ 2 * p_P x z) +
          2 * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) := by
    filter_upwards [hp_cond, hfP_cond, hfP_gauss_int, hfTilde_gauss_int] with
      z ⟨hp, hp', hpos, hint, hC⟩ ⟨hf, hf', hCf⟩ hfz hftz
    exact resmooth_univariate_fHat_sq_le hp hp' hpos hint hC hf hf' hCf
      (hΔ_meas.comp measurable_prodMk_right) hM (fun u ↦ hΔ_bdd u z) hh hh_small hfz hftz
  have hz_bound2 : ∀ᵐ z ∂P_Z,
      ∫⁻ x, ENNReal.ofReal ((deriv (f_P · z) x - deriv (fHat · z) x +
          condScore1D p_P x z * (f_P x z - fHat x z)) ^ 2 * p_P x z) ≤
        ENNReal.ofReal ((8 / Real.pi) * C_f z ^ 2 * h ^ 2 + C * C_f z ^ 2 * h ^ 4 +
          8 * C * (∫ x, Δ x z ^ 2 * p_P x z) +
          8 * C * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) +
          20 * h⁻¹ ^ 2 * (∫ x, Δ x z ^ 2 * p_P x z) +
          20 * C_D * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) := by
    filter_upwards [hp_cond, hfP_cond, hfP_gauss_int, hfTilde_gauss_int] with
      z ⟨hp, hp', hpos, hint, hC⟩ ⟨hf, hf', hCf⟩ hfz hftz
    simpa only [condScore1D_apply] using
      resmooth_univariate_fHat_deriv_score_sq_le hp hp' hpos hint hC hf hf' hCf
        (hΔ_meas.comp measurable_prodMk_right) hM (fun u ↦ hΔ_bdd u z) hh hh_small hfz hftz
  have hAf_meas : Measurable (Function.uncurry fun x z ↦ (f_P x z - fHat x z) ^ 2) :=
    (hfP_aem.sub hfHat_meas).pow_const 2
  have hEf_aem : AEMeasurable (fun xz : ℝ × 𝒵 ↦
      (deriv (f_P · xz.2) xz.1 - deriv (fHat · xz.2) xz.1 +
        condScore1D p_P xz.1 xz.2 * (f_P xz.1 xz.2 - fHat xz.1 xz.2)) ^ 2) (volume.prod P_Z) := by
    have hdp := aemeasurable_uncurry_deriv_rs hp_aem.aemeasurable (hp_cond.mono fun _ h ↦ h.1)
    have hdfP := aemeasurable_uncurry_deriv_rs hfP_aem.aemeasurable (hfP_cond.mono fun _ h ↦ h.1)
    have hfHat_diff : ∀ᵐ z ∂P_Z, Differentiable ℝ (fHat · z) :=
      hfTilde_gauss_int.mono fun z hftz x ↦
        (hasDerivAt_resmoothEst_gaussian hh hftz x).differentiableAt
    have hdfHat := aemeasurable_uncurry_deriv_rs hfHat_meas.aemeasurable hfHat_diff
    have hscore_eq : (fun xz : ℝ × 𝒵 ↦ condScore1D p_P xz.1 xz.2) =
        (fun xz : ℝ × 𝒵 ↦ deriv (fun u ↦ p_P u xz.2) xz.1) / fun xz ↦ p_P xz.1 xz.2 :=
      funext fun xz ↦ by simp [condScore1D_apply, univariateScore_apply]
    have hscore : AEMeasurable (fun xz : ℝ × 𝒵 ↦ condScore1D p_P xz.1 xz.2) (volume.prod P_Z) :=
      hscore_eq ▸ hdp.div hp_aem.aemeasurable
    exact ((hdfP.sub hdfHat).add (hscore.mul (hfP_aem.sub hfHat_meas).aemeasurable)).pow_const 2
  have hCA0 : 0 ≤ C_A := by dsimp [C_A]; positivity
  have hCD0 : 0 ≤ C_D := by dsimp [C_D]; positivity
  constructor
  · rw [hlint_eq_z _ hAf_meas (fun _ _ ↦ sq_nonneg _)]
    refine (lintegral_mono_ae hz_bound1).trans ?_
    have h1_int : Integrable (fun z ↦ (1 / 2) * C_f z ^ 2 * h ^ 4) P_Z :=
      (hCf_int.const_mul (1 / 2)).mul_const (h ^ 4)
    have h2_int : Integrable (fun z ↦ 2 * ∫ x, Δ x z ^ 2 * p_P x z) P_Z :=
      hΔ2_prod.integral_prod_right.const_mul 2
    have h3_int : Integrable
        (fun z ↦ 2 * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) P_Z :=
      hBz_int.const_mul _
    have h12_int : Integrable (fun z ↦ (1 / 2) * C_f z ^ 2 * h ^ 4 +
        2 * ∫ x, Δ x z ^ 2 * p_P x z) P_Z := h1_int.add h2_int
    have hint_rhs : Integrable (fun z ↦ (1 / 2) * C_f z ^ 2 * h ^ 4 +
        2 * (∫ x, Δ x z ^ 2 * p_P x z) +
        2 * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) P_Z := h12_int.add h3_int
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs ?_]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
        integral_mul_const, integral_const_mul, integral_const_mul, integral_const_mul, ← hA_eq]
      have h1le : (1 / 2) * (∫ z, C_f z ^ 2 ∂P_Z) * h ^ 4 ≤ (1 / 2) * M_f * h ^ 4 := by gcongr
      have h2le : 2 * C_A * h ^ 2 * ∫ z, Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) ∂P_Z ≤
          2 * C_A * h ^ 2 * B_tilde :=
        mul_le_mul_of_nonneg_left hBz_le (by positivity)
      linarith
    · filter_upwards [hp_cond] with z ⟨_, _, hpos, _, _⟩
      have hA0 : 0 ≤ ∫ x, Δ x z ^ 2 * p_P x z :=
        integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hpos x).le
      exact add_nonneg (add_nonneg (by positivity) (by linarith))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCA0) (sq_nonneg h)) (Real.sqrt_nonneg _))
  · have hEf_lint : ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal ((deriv (f_P · xz.2) xz.1 -
          deriv (fHat · xz.2) xz.1 +
          condScore1D p_P xz.1 xz.2 * (f_P xz.1 xz.2 - fHat xz.1 xz.2)) ^ 2) ∂P_XZ =
        ∫⁻ z, (∫⁻ x, ENNReal.ofReal ((deriv (f_P · z) x - deriv (fHat · z) x +
          condScore1D p_P x z * (f_P x z - fHat x z)) ^ 2 * p_P x z)) ∂P_Z := by
      dsimp only [P_XZ]
      rw [lintegral_withDensity_eq_lintegral_mul₀ hp_aem' hEf_aem.ennreal_ofReal]
      simp only [Pi.mul_apply]
      have hcongr : (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal (p_P xz.1 xz.2) *
          ENNReal.ofReal ((deriv (f_P · xz.2) xz.1 - deriv (fHat · xz.2) xz.1 +
            condScore1D p_P xz.1 xz.2 * (f_P xz.1 xz.2 - fHat xz.1 xz.2)) ^ 2))
          =ᵐ[volume.prod P_Z]
          fun xz ↦ ENNReal.ofReal ((deriv (f_P · xz.2) xz.1 - deriv (fHat · xz.2) xz.1 +
            condScore1D p_P xz.1 xz.2 * (f_P xz.1 xz.2 - fHat xz.1 xz.2)) ^ 2 * p_P xz.1 xz.2) := by
        filter_upwards [hp_nn] with xz hxz
        rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      have hEf_prod_aem : AEMeasurable (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal
          ((deriv (f_P · xz.2) xz.1 - deriv (fHat · xz.2) xz.1 +
            condScore1D p_P xz.1 xz.2 * (f_P xz.1 xz.2 - fHat xz.1 xz.2)) ^ 2 *
              p_P xz.1 xz.2)) (volume.prod P_Z) :=
        (hEf_aem.mul hp_aem.aemeasurable).ennreal_ofReal
      rw [lintegral_congr_ae hcongr, lintegral_prod_symm _ hEf_prod_aem]
    rw [hEf_lint]
    refine (lintegral_mono_ae hz_bound2).trans ?_
    have h1i : Integrable (fun z ↦ (8 / Real.pi) * C_f z ^ 2 * h ^ 2) P_Z :=
      (hCf_int.const_mul _).mul_const _
    have h2i : Integrable (fun z ↦ C * C_f z ^ 2 * h ^ 4) P_Z :=
      (hCf_int.const_mul _).mul_const _
    have h3i : Integrable (fun z ↦ 8 * C * ∫ x, Δ x z ^ 2 * p_P x z) P_Z :=
      hΔ2_prod.integral_prod_right.const_mul _
    have h4i : Integrable (fun z ↦ 8 * C * C_A * h ^ 2 *
        Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) P_Z := hBz_int.const_mul _
    have h5i : Integrable (fun z ↦ 20 * h⁻¹ ^ 2 * ∫ x, Δ x z ^ 2 * p_P x z) P_Z :=
      hΔ2_prod.integral_prod_right.const_mul _
    have h6i : Integrable (fun z ↦ 20 * C_D * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) P_Z :=
      hBz_int.const_mul _
    have h12i : Integrable
        (fun z ↦ (8 / Real.pi) * C_f z ^ 2 * h ^ 2 + C * C_f z ^ 2 * h ^ 4) P_Z := h1i.add h2i
    have h13i : Integrable (fun z ↦ (8 / Real.pi) * C_f z ^ 2 * h ^ 2 + C * C_f z ^ 2 * h ^ 4 +
        8 * C * ∫ x, Δ x z ^ 2 * p_P x z) P_Z := h12i.add h3i
    have h14i : Integrable (fun z ↦ (8 / Real.pi) * C_f z ^ 2 * h ^ 2 + C * C_f z ^ 2 * h ^ 4 +
        8 * C * (∫ x, Δ x z ^ 2 * p_P x z) +
        8 * C * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) P_Z := h13i.add h4i
    have h15i : Integrable (fun z ↦ (8 / Real.pi) * C_f z ^ 2 * h ^ 2 + C * C_f z ^ 2 * h ^ 4 +
        8 * C * (∫ x, Δ x z ^ 2 * p_P x z) +
        8 * C * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) +
        20 * h⁻¹ ^ 2 * (∫ x, Δ x z ^ 2 * p_P x z)) P_Z := h14i.add h5i
    have hint_rhs : Integrable (fun z ↦
        (8 / Real.pi) * C_f z ^ 2 * h ^ 2 + C * C_f z ^ 2 * h ^ 4 +
        8 * C * (∫ x, Δ x z ^ 2 * p_P x z) +
        8 * C * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) +
        20 * h⁻¹ ^ 2 * (∫ x, Δ x z ^ 2 * p_P x z) +
        20 * C_D * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z)) P_Z := h15i.add h6i
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs ?_]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_add h15i h6i, integral_add h14i h5i, integral_add h13i h4i,
        integral_add h12i h3i, integral_add h1i h2i]
      simp_rw [integral_mul_const, integral_const_mul, ← hA_eq]
      have hl1 : (8 / Real.pi) * (∫ z, C_f z ^ 2 ∂P_Z) * h ^ 2 ≤ (8 / Real.pi) * M_f * h ^ 2 := by
        gcongr
      have hl2 : C * (∫ z, C_f z ^ 2 ∂P_Z) * h ^ 4 ≤ C * M_f * h ^ 4 := by gcongr
      have hl4 : 8 * C * C_A * h ^ 2 * ∫ z, Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) ∂P_Z ≤
          8 * C * C_A * h ^ 2 * B_tilde :=
        mul_le_mul_of_nonneg_left hBz_le (by positivity)
      have hl6 : 20 * C_D * ∫ z, Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) ∂P_Z ≤ 20 * C_D * B_tilde :=
        mul_le_mul_of_nonneg_left hBz_le (by positivity)
      linarith
    · filter_upwards [hp_cond] with z ⟨_, _, hpos, _, _⟩
      have hA0 : 0 ≤ ∫ x, Δ x z ^ 2 * p_P x z :=
        integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hpos x).le
      have ht1 : 0 ≤ (8 / Real.pi) * C_f z ^ 2 * h ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _))
          (sq_nonneg _)
      have ht2 : 0 ≤ C * C_f z ^ 2 * h ^ 4 :=
        mul_nonneg (mul_nonneg hC_pos.le (sq_nonneg _)) (pow_nonneg hh.le 4)
      have ht3 : 0 ≤ 8 * C * ∫ x, Δ x z ^ 2 * p_P x z :=
        mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) hA0
      have ht4 : 0 ≤ 8 * C * C_A * h ^ 2 * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) hCA0) (sq_nonneg _))
          (Real.sqrt_nonneg _)
      have ht5 : 0 ≤ 20 * h⁻¹ ^ 2 * ∫ x, Δ x z ^ 2 * p_P x z :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hA0
      have ht6 : 0 ≤ 20 * C_D * Real.sqrt (∫ x, Δ x z ^ 4 * p_P x z) :=
        mul_nonneg (mul_nonneg (by norm_num) hCD0) (Real.sqrt_nonneg _)
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ht1 ht2) ht3) ht4) ht5) ht6

/-- **Theorem 3**: Gaussian kernel resmoothing with bandwidth
`h_n = c * (max n 1)^{-γ}` (`c > 0`, `γ ∈ [α/4, α/2)`, equal to `c n^{-γ}` for every sample size
`n ≥ 1`) preserves the mean-squared regression error rate `A_f^{(n)} = O_𝒫(n^{-α})` of an
arbitrary (not necessarily smooth) initial regression estimator `fTilde` whose error is uniformly
bounded in probability (`sup |f_P - fTilde| = O_𝒫(1)`) and satisfies
`\tilde A_f^{(n)} = O_𝒫(n^{-α})`, while ensuring the derivative-score error rate
`E_f^{(n)} = O_𝒫(n^{2γ - α}) = o_𝒫(1)`. -/
theorem resmooth_hrate_theorem {κ Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, IsProbabilityMeasure (P_Z p)]
    {p_P f_P : κ → ℝ → 𝒵 → ℝ} {fTilde : κ → ℕ → Ω → ℝ → 𝒵 → ℝ}
    {C M_f α c γ : ℝ} (hC_pos : 0 < C) (hα : 0 < α) (hc : 0 < c)
    (hγ_lo : α / 4 ≤ γ) (hγ_hi : γ < α / 2)
    (hp_meas : ∀ p, Measurable (Function.uncurry (p_P p)))
    (hfP_meas : ∀ p, Measurable (Function.uncurry (f_P p)))
    (hfTilde_meas : ∀ p n ω, Measurable (Function.uncurry (fTilde p n ω)))
    (hsup : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ xz : ℝ × 𝒵, ENNReal.ofReal |f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2|))
    (hp_cond : ∀ p, ∀ᵐ z ∂(P_Z p),
      Differentiable ℝ (p_P p · z) ∧ Differentiable ℝ (deriv (p_P p · z)) ∧
      (∀ x, 0 < p_P p x z) ∧ (∫ x, p_P p x z = 1) ∧
      (∀ x, |deriv (univariateScore (p_P p · z)) x| ≤ C))
    (hfP_cond : ∃ C_f : κ → 𝒵 → ℝ,
      (∀ p, Integrable (fun z ↦ C_f p z ^ 2) (P_Z p)) ∧
      (∀ p, ∫ z, C_f p z ^ 2 ∂(P_Z p) ≤ M_f) ∧
      (∀ p, ∀ᵐ z ∂(P_Z p), Differentiable ℝ (f_P p · z) ∧
        Differentiable ℝ (deriv (f_P p · z)) ∧
        ∀ x, |deriv (deriv (f_P p · z)) x| ≤ C_f p z))
    (hAtilde : IsBigORateUniformENNReal P
      (fun p n ω ↦ ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal ((f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2)
        ∂((volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2))))
      (fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (-α)))) :
    let P_XZ : κ → Measure (ℝ × 𝒵) := fun p ↦
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2))
    let h : ℕ → ℝ := fun n ↦ c * (max (n : ℝ) 1) ^ (-γ)
    let fHat : κ → ℕ → Ω → ℝ → 𝒵 → ℝ := fun p n ω x z ↦ resmoothEst (h n) (fTilde p n ω · z) x
    let A_f : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal ((f_P p xz.1 xz.2 - fHat p n ω xz.1 xz.2) ^ 2) ∂(P_XZ p)
    let E_f : κ → ℕ → Ω → ℝ≥0∞ := fun p n ω ↦
      ∫⁻ xz : ℝ × 𝒵, ENNReal.ofReal ((deriv (f_P p · xz.2) xz.1 - deriv (fHat p n ω · xz.2) xz.1 +
        condScore1D (p_P p) xz.1 xz.2 * (f_P p xz.1 xz.2 - fHat p n ω xz.1 xz.2)) ^ 2) ∂(P_XZ p)
    IsBigORateUniformENNReal P A_f (fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (-α))) ∧
    IsBigORateUniformENNReal P E_f (fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (2 * γ - α))) ∧
    IsLittleOUniformENNReal P E_f := by
  rcases hfP_cond with ⟨C_f, hCf_int, hCf_le, hCf_bound⟩
  intro P_XZ h fHat A_f E_f
  have hγ_pos : 0 < γ := by linarith only [hα, hγ_lo]
  have hsup' := (isBigOUniformENNReal_iff P _).mp hsup
  obtain ⟨R_A, hRA_eq, hRA_O⟩ := (isBigORateUniformENNReal_iff P _ _).mp hAtilde
  have hRA_O' := (isBigOUniformENNReal_iff P _).mp hRA_O
  have h_small_exists : ∃ N_h : ℕ, 1 ≤ N_h ∧ ∀ n ≥ N_h, (9 * C / 2) * (h n) ^ 2 ≤ 1 / 4 := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((18 * C * c ^ 2) ^ (1 / (2 * γ)))
    refine ⟨max N₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    have hn_pos : (0 : ℝ) < n := by linarith
    have hgt : (18 * C * c ^ 2) ^ (1 / (2 * γ)) < (n : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hn)
    have hpow : 18 * C * c ^ 2 ≤ (n : ℝ) ^ (2 * γ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hgt.le (by positivity : (0 : ℝ) ≤ 2 * γ)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * γ ≠ 0),
        Real.rpow_one] at h1
      exact h1
    have hh_sq : (h n) ^ 2 = c ^ 2 / (n : ℝ) ^ (2 * γ) := by
      dsimp only [h]
      rw [max_eq_left hn1, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-γ)) 2,
        ← Real.rpow_mul hn_pos.le, show -γ * (2 : ℕ) = -(2 * γ) by push_cast; ring,
        Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    rw [hh_sq, show (9 * C / 2) * (c ^ 2 / (n : ℝ) ^ (2 * γ)) =
      (18 * C * c ^ 2 / (n : ℝ) ^ (2 * γ)) / 4 by ring]
    have hdiv : 18 * C * c ^ 2 / (n : ℝ) ^ (2 * γ) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr hpow
    linarith
  obtain ⟨N_h, hNh_ge1, hNh⟩ := h_small_exists
  set C_A : ℝ := (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (1 + 6 / (18 * C))
  set C_D : ℝ := (9 * C + 2 * C ^ 2) * Real.sqrt 2 * (6 + 60 / (18 * C))
  have hCA_pos : 0 < C_A := by dsimp [C_A]; positivity
  have hCD_pos : 0 < C_D := by dsimp [C_D]; positivity
  -- Good-event deterministic bound for n ≥ N_h
  have hgood (p : κ) {n : ℕ} (hn : N_h ≤ n) (ω : Ω) {M M_A : ℝ} (hM : 0 < M) (hMA : 0 < M_A)
      (h1 : ⨆ xz : ℝ × 𝒵, ENNReal.ofReal |f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2| ≤
        ENNReal.ofReal M)
      (h2 : R_A p n ω ≤ ENNReal.ofReal M_A) :
      let M_B : ℝ := M * Real.sqrt M_A
      A_f p n ω ≤ ENNReal.ofReal (((1 / 2) * max M_f 0 * c ^ 4 + 2 * M_A + 2 * C_A * c ^ 2 * M_B) *
        (n : ℝ) ^ (-α)) ∧
      E_f p n ω ≤ ENNReal.ofReal (((8 / Real.pi) * max M_f 0 * c ^ 2 + C * max M_f 0 * c ^ 4 +
        8 * C * M_A + 8 * C * C_A * c ^ 2 * M_B + 20 * c⁻¹ ^ 2 * M_A + 20 * C_D * M_B) *
        (n : ℝ) ^ (2 * γ - α)) := by
    intro M_B
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hNh_ge1.trans hn)
    have hn_pos : (0 : ℝ) < n := by linarith
    have hmax_n : max (n : ℝ) 1 = (n : ℝ) := max_eq_left hn1
    have hh_pos : 0 < h n := by dsimp only [h]; rw [hmax_n]; positivity
    have hΔ_bdd (x : ℝ) (z : 𝒵) : |f_P p x z - fTilde p n ω x z| ≤ M := by
      have hle := (le_iSup (fun xz : ℝ × 𝒵 ↦
        ENNReal.ofReal |f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2|) (x, z)).trans h1
      exact (ENNReal.ofReal_le_ofReal_iff hM.le).mp hle
    have hPXZ_prob : IsProbabilityMeasure (P_XZ p) := by
      refine ⟨?_⟩
      dsimp only [P_XZ]
      have hp_aem' : AEMeasurable (fun xz : ℝ × 𝒵 ↦ ENNReal.ofReal (p_P p xz.1 xz.2))
          (volume.prod (P_Z p)) := (hp_meas p).ennreal_ofReal.aemeasurable
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_prod_symm _ hp_aem']
      have hae : (fun z ↦ ∫⁻ x, ENNReal.ofReal (p_P p x z)) =ᵐ[P_Z p] fun _ ↦ 1 := by
        filter_upwards [hp_cond p] with z ⟨_, _, hpos, hint, _⟩
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one_rs hint)
          (.of_forall fun x ↦ (hpos x).le), hint, ENNReal.ofReal_one]
      rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]
    have hcond := resmooth_cond_bounds (hp_meas p) (hfP_meas p) (hfTilde_meas p n ω)
      hC_pos (hp_cond p) (hCf_bound p) (hCf_int p)
      ((hCf_le p).trans (le_max_left M_f 0)) hM.le hΔ_bdd hh_pos (hNh n hn)
    have hint2 : Integrable (fun xz : ℝ × 𝒵 ↦ (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2)
        (P_XZ p) :=
      Integrable.of_bound (((hfP_meas p).sub (hfTilde_meas p n ω)).pow_const 2).aestronglyMeasurable
        (M ^ 2) (.of_forall fun xz ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd xz.1 xz.2) 2)
    have hint4 : Integrable (fun xz : ℝ × 𝒵 ↦ (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4)
        (P_XZ p) :=
      Integrable.of_bound (((hfP_meas p).sub (hfTilde_meas p n ω)).pow_const 4).aestronglyMeasurable
        (M ^ 4) (.of_forall fun xz ↦ by
          rw [Real.norm_of_nonneg (by positivity),
            show (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 =
              |f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2| ^ 4 by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
          exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd xz.1 xz.2) 4)
    have hA_le : ∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ∂(P_XZ p) ≤
        M_A * (n : ℝ) ^ (-α) := by
      have hlin : ENNReal.ofReal (∫ xz : ℝ × 𝒵,
            (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ∂(P_XZ p)) ≤
          ENNReal.ofReal (M_A * (n : ℝ) ^ (-α)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint2 (.of_forall fun _ ↦ sq_nonneg _),
          hRA_eq p n ω, hmax_n, mul_comm M_A, ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
        exact mul_le_mul_right h2 _
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin
    have hB_le :
        Real.sqrt (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p)) ≤
        M_B * (n : ℝ) ^ (-(α / 2)) := by
      have h4_le : ∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p) ≤
          M ^ 2 * (M_A * (n : ℝ) ^ (-α)) := by
        have hstep : ∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p) ≤
            ∫ xz : ℝ × 𝒵, M ^ 2 * (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ∂(P_XZ p) := by
          refine integral_mono hint4 (hint2.const_mul (M ^ 2)) fun xz ↦ ?_
          have hsq : (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bdd xz.1 xz.2) 2
          calc (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4
              = (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 *
                  (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 := by ring
            _ ≤ M ^ 2 * (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        rw [integral_const_mul] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left hA_le (sq_nonneg M))
      calc Real.sqrt (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p))
          ≤ Real.sqrt (M ^ 2 * (M_A * (n : ℝ) ^ (-α))) := Real.sqrt_le_sqrt h4_le
        _ = Real.sqrt (M ^ 2) * (Real.sqrt M_A * Real.sqrt ((n : ℝ) ^ (-α))) := by
            rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_mul hMA.le]
        _ = M_B * (n : ℝ) ^ (-(α / 2)) := by
            rw [Real.sqrt_sq hM.le, Real.sqrt_eq_rpow ((n : ℝ) ^ (-α)),
              ← Real.rpow_mul hn_pos.le, ← mul_assoc]
            dsimp only [M_B]; congr 2; ring
    have hpow_le (a b : ℝ) (hab : a ≤ b) : (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
      Real.rpow_le_rpow_of_exponent_le hn1 hab
    have hh2_eq : (h n) ^ 2 = c ^ 2 * (n : ℝ) ^ (-(2 * γ)) := by
      dsimp only [h]; rw [hmax_n, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-γ)) 2,
        ← Real.rpow_mul hn_pos.le]; congr 2; push_cast; ring
    have hh4_eq : (h n) ^ 4 = c ^ 4 * (n : ℝ) ^ (-(4 * γ)) := by
      dsimp only [h]; rw [hmax_n, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-γ)) 4,
        ← Real.rpow_mul hn_pos.le]; congr 2; push_cast; ring
    have hhinv2_eq : (h n)⁻¹ ^ 2 = c⁻¹ ^ 2 * (n : ℝ) ^ (2 * γ) := by
      dsimp only [h]
      rw [hmax_n, mul_inv, mul_pow, ← Real.rpow_neg hn_pos.le, neg_neg,
        ← Real.rpow_natCast ((n : ℝ) ^ γ) 2, ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    have hpow_add_2γ : (n : ℝ) ^ (-(2 * γ)) * (n : ℝ) ^ (-(α / 2)) =
        (n : ℝ) ^ (-(2 * γ) - α / 2) := by
      rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
    have hpow_add_pos : (n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (-α) = (n : ℝ) ^ (2 * γ - α) := by
      rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
    have hMf0 : 0 ≤ max M_f 0 := le_max_right M_f 0
    have hMB0 : 0 ≤ M_B := by dsimp [M_B]; positivity
    constructor
    · refine hcond.1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1_le : (1 / 2) * max M_f 0 * (h n) ^ 4 ≤
          (1 / 2) * max M_f 0 * c ^ 4 * (n : ℝ) ^ (-α) := by
        rw [hh4_eq]
        calc (1 / 2) * max M_f 0 * (c ^ 4 * (n : ℝ) ^ (-(4 * γ)))
            = ((1 / 2) * max M_f 0 * c ^ 4) * (n : ℝ) ^ (-(4 * γ)) := by ring
          _ ≤ ((1 / 2) * max M_f 0 * c ^ 4) * (n : ℝ) ^ (-α) :=
              mul_le_mul_of_nonneg_left (hpow_le _ _ (by linarith)) (by positivity)
      have h2_le : 2 * (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ∂(P_XZ p)) ≤
          2 * M_A * (n : ℝ) ^ (-α) := by linarith
      have h3_le : 2 * C_A * (h n) ^ 2 *
            Real.sqrt (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p)) ≤
          2 * C_A * c ^ 2 * M_B * (n : ℝ) ^ (-α) := by
        calc 2 * C_A * (h n) ^ 2 *
              Real.sqrt (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p))
            ≤ 2 * C_A * (h n) ^ 2 * (M_B * (n : ℝ) ^ (-(α / 2))) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = (2 * C_A * c ^ 2 * M_B) * ((n : ℝ) ^ (-(2 * γ)) * (n : ℝ) ^ (-(α / 2))) := by
              rw [hh2_eq]; ring
          _ = (2 * C_A * c ^ 2 * M_B) * (n : ℝ) ^ (-(2 * γ) - α / 2) := by rw [hpow_add_2γ]
          _ ≤ (2 * C_A * c ^ 2 * M_B) * (n : ℝ) ^ (-α) :=
              mul_le_mul_of_nonneg_left (hpow_le _ _ (by linarith)) (by positivity)
      linarith
    · refine hcond.2.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1_le : (8 / Real.pi) * max M_f 0 * (h n) ^ 2 ≤
          (8 / Real.pi) * max M_f 0 * c ^ 2 * (n : ℝ) ^ (2 * γ - α) := by
        rw [hh2_eq]
        calc (8 / Real.pi) * max M_f 0 * (c ^ 2 * (n : ℝ) ^ (-(2 * γ)))
            = ((8 / Real.pi) * max M_f 0 * c ^ 2) * (n : ℝ) ^ (-(2 * γ)) := by ring
          _ ≤ ((8 / Real.pi) * max M_f 0 * c ^ 2) * (n : ℝ) ^ (2 * γ - α) :=
              mul_le_mul_of_nonneg_left (hpow_le _ _ (by linarith)) (by positivity)
      have h2_le : C * max M_f 0 * (h n) ^ 4 ≤ C * max M_f 0 * c ^ 4 * (n : ℝ) ^ (2 * γ - α) := by
        rw [hh4_eq]
        calc C * max M_f 0 * (c ^ 4 * (n : ℝ) ^ (-(4 * γ)))
            = (C * max M_f 0 * c ^ 4) * (n : ℝ) ^ (-(4 * γ)) := by ring
          _ ≤ (C * max M_f 0 * c ^ 4) * (n : ℝ) ^ (2 * γ - α) :=
              mul_le_mul_of_nonneg_left (hpow_le _ _ (by linarith)) (by positivity)
      have h3_le :
          8 * C * (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ∂(P_XZ p)) ≤
          8 * C * M_A * (n : ℝ) ^ (2 * γ - α) := by
        calc 8 * C * (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ∂(P_XZ p))
            ≤ 8 * C * (M_A * (n : ℝ) ^ (-α)) := mul_le_mul_of_nonneg_left hA_le (by positivity)
          _ = (8 * C * M_A) * (n : ℝ) ^ (-α) := by ring
          _ ≤ (8 * C * M_A) * (n : ℝ) ^ (2 * γ - α) :=
              mul_le_mul_of_nonneg_left (hpow_le _ _ (by linarith)) (by positivity)
      have h4_le : 8 * C * C_A * (h n) ^ 2 *
            Real.sqrt (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p)) ≤
          8 * C * C_A * c ^ 2 * M_B * (n : ℝ) ^ (2 * γ - α) := by
        calc 8 * C * C_A * (h n) ^ 2 *
              Real.sqrt (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p))
            ≤ 8 * C * C_A * (h n) ^ 2 * (M_B * (n : ℝ) ^ (-(α / 2))) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = (8 * C * C_A * c ^ 2 * M_B) * ((n : ℝ) ^ (-(2 * γ)) * (n : ℝ) ^ (-(α / 2))) := by
              rw [hh2_eq]; ring
          _ = (8 * C * C_A * c ^ 2 * M_B) * (n : ℝ) ^ (-(2 * γ) - α / 2) := by rw [hpow_add_2γ]
          _ ≤ (8 * C * C_A * c ^ 2 * M_B) * (n : ℝ) ^ (2 * γ - α) :=
              mul_le_mul_of_nonneg_left (hpow_le _ _ (by linarith)) (by positivity)
      have h5_le : 20 * (h n)⁻¹ ^ 2 *
            (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ∂(P_XZ p)) ≤
          20 * c⁻¹ ^ 2 * M_A * (n : ℝ) ^ (2 * γ - α) := by
        calc 20 * (h n)⁻¹ ^ 2 *
              (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 ∂(P_XZ p))
            ≤ 20 * (h n)⁻¹ ^ 2 * (M_A * (n : ℝ) ^ (-α)) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
          _ = (20 * c⁻¹ ^ 2 * M_A) * ((n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (-α)) := by
              rw [hhinv2_eq]; ring
          _ = (20 * c⁻¹ ^ 2 * M_A) * (n : ℝ) ^ (2 * γ - α) := by rw [hpow_add_pos]
      have h6_le : 20 * C_D *
            Real.sqrt (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p)) ≤
          20 * C_D * M_B * (n : ℝ) ^ (2 * γ - α) := by
        calc 20 * C_D *
              Real.sqrt (∫ xz : ℝ × 𝒵, (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 4 ∂(P_XZ p))
            ≤ 20 * C_D * (M_B * (n : ℝ) ^ (-(α / 2))) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = (20 * C_D * M_B) * (n : ℝ) ^ (-(α / 2)) := by ring
          _ ≤ (20 * C_D * M_B) * (n : ℝ) ^ (2 * γ - α) :=
              mul_le_mul_of_nonneg_left (hpow_le _ _ (by linarith)) (by positivity)
      linarith
  -- Assemble the three uniform rate conclusions
  have hAf_rate : IsBigORateUniformENNReal P A_f
      (fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (-α))) := by
    rw [isBigORateUniformENNReal_iff]
    let V : κ → ℕ → Ω → ℝ≥0∞ := fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (-α))
    refine ⟨fun p n ω ↦ A_f p n ω / V p n ω, fun p n ω ↦ ?_, ?_⟩
    · have hV_pos : 0 < (max (n : ℝ) 1) ^ (-α) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
      rw [mul_comm]
      exact (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hV_pos).ne'
        ENNReal.ofReal_ne_top).symm
    · rw [isBigOUniformENNReal_iff]
      intro ε hε
      obtain ⟨M, hM, N₁, hN₁⟩ := hsup' (ε / 2) (half_pos hε)
      obtain ⟨M_A, hMA, N₂, hN₂⟩ := hRA_O' (ε / 2) (half_pos hε)
      let M_B : ℝ := M * Real.sqrt M_A
      let K_A : ℝ := (1 / 2) * max M_f 0 * c ^ 4 + 2 * M_A + 2 * C_A * c ^ 2 * M_B + 1
      have hMf0 : 0 ≤ max M_f 0 := le_max_right M_f 0
      have hMB0 : 0 ≤ M_B := by dsimp [M_B]; positivity
      have hKA_pos : 0 < K_A := by dsimp [K_A]; positivity
      refine ⟨K_A, hKA_pos, max N_h (max N₁ N₂), fun n hn p ↦ ?_⟩
      have hn_h : N_h ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hNh_ge1.trans hn_h)
      have hn_pos : (0 : ℝ) < n := by linarith
      have hsub : {ω | ENNReal.ofReal K_A < A_f p n ω / V p n ω} ⊆
          {ω | ENNReal.ofReal M <
            ⨆ xz : ℝ × 𝒵, ENNReal.ofReal |f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2|} ∪
          {ω | ENNReal.ofReal M_A < R_A p n ω} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
        have hbd := (hgood p hn_h ω hM hMA hnot.1 hnot.2).1
        have hV_eq : V p n ω = ENNReal.ofReal ((n : ℝ) ^ (-α)) := by
          dsimp only [V]; rw [max_eq_left hn1]
        have hle_div : A_f p n ω / V p n ω ≤ ENNReal.ofReal K_A := by
          rw [hV_eq, ENNReal.div_le_iff_le_mul
            (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne')
            (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hKA_pos.le]
          refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
          have hpow_nn : 0 ≤ (n : ℝ) ^ (-α) := Real.rpow_nonneg hn_pos.le _
          dsimp only [K_A, M_B]
          nlinarith
        exact not_lt_of_ge hle_div hω
      exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by
        linarith [hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) p,
          hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) p])
  have hEf_rate : IsBigORateUniformENNReal P E_f
      (fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (2 * γ - α))) := by
    rw [isBigORateUniformENNReal_iff]
    let V : κ → ℕ → Ω → ℝ≥0∞ := fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (2 * γ - α))
    refine ⟨fun p n ω ↦ E_f p n ω / V p n ω, fun p n ω ↦ ?_, ?_⟩
    · have hV_pos : 0 < (max (n : ℝ) 1) ^ (2 * γ - α) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
      rw [mul_comm]
      exact (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hV_pos).ne'
        ENNReal.ofReal_ne_top).symm
    · rw [isBigOUniformENNReal_iff]
      intro ε hε
      obtain ⟨M, hM, N₁, hN₁⟩ := hsup' (ε / 2) (half_pos hε)
      obtain ⟨M_A, hMA, N₂, hN₂⟩ := hRA_O' (ε / 2) (half_pos hε)
      let M_B : ℝ := M * Real.sqrt M_A
      let K_E : ℝ := (8 / Real.pi) * max M_f 0 * c ^ 2 + C * max M_f 0 * c ^ 4 +
        8 * C * M_A + 8 * C * C_A * c ^ 2 * M_B + 20 * c⁻¹ ^ 2 * M_A + 20 * C_D * M_B + 1
      have hMf0 : 0 ≤ max M_f 0 := le_max_right M_f 0
      have hMB0 : 0 ≤ M_B := by dsimp [M_B]; positivity
      have hKE_pos : 0 < K_E := by dsimp [K_E]; positivity
      refine ⟨K_E, hKE_pos, max N_h (max N₁ N₂), fun n hn p ↦ ?_⟩
      have hn_h : N_h ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hNh_ge1.trans hn_h)
      have hn_pos : (0 : ℝ) < n := by linarith
      have hsub : {ω | ENNReal.ofReal K_E < E_f p n ω / V p n ω} ⊆
          {ω | ENNReal.ofReal M <
            ⨆ xz : ℝ × 𝒵, ENNReal.ofReal |f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2|} ∪
          {ω | ENNReal.ofReal M_A < R_A p n ω} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
        have hbd := (hgood p hn_h ω hM hMA hnot.1 hnot.2).2
        have hV_eq : V p n ω = ENNReal.ofReal ((n : ℝ) ^ (2 * γ - α)) := by
          dsimp only [V]; rw [max_eq_left hn1]
        have hle_div : E_f p n ω / V p n ω ≤ ENNReal.ofReal K_E := by
          rw [hV_eq, ENNReal.div_le_iff_le_mul
            (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne')
            (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hKE_pos.le]
          refine hbd.trans (ENNReal.ofReal_le_ofReal ?_)
          have hpow_nn : 0 ≤ (n : ℝ) ^ (2 * γ - α) := Real.rpow_nonneg hn_pos.le _
          dsimp only [K_E, M_B]
          nlinarith
        exact not_lt_of_ge hle_div hω
      exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by
        linarith [hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) p,
          hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) p])
  have hEf_o : IsLittleOUniformENNReal P E_f := by
    obtain ⟨R_E, hRE_eq, hRE_O⟩ := (isBigORateUniformENNReal_iff P _ _).mp hEf_rate
    have hRE_O' := (isBigOUniformENNReal_iff P _).mp hRE_O
    rw [isLittleOUniformENNReal_iff]
    intro ε hε δ hδ
    obtain ⟨M, hM, N₁, hN₁⟩ := hRE_O' δ hδ
    have hexp_pos : 0 < α - 2 * γ := by linarith
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((M / ε) ^ (1 / (α - 2 * γ)))
    refine ⟨max 1 (max N₁ N₂), fun n hn p ↦
      (measureReal_mono ?_).trans_lt
        (hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) p)⟩
    intro ω hω
    change ENNReal.ofReal M < R_E p n ω
    by_contra! hleM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left _ _) hn)
    have hn_pos : (0 : ℝ) < n := by linarith
    have hgt : (M / ε) ^ (1 / (α - 2 * γ)) < (n : ℝ) :=
      hN₂.trans_le (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn)
    have hpow : M / ε ≤ (n : ℝ) ^ (α - 2 * γ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hgt.le hexp_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
      exact h1
    have hrate_le : (n : ℝ) ^ (2 * γ - α) * M ≤ ε := by
      rw [show 2 * γ - α = -(α - 2 * γ) by ring, Real.rpow_neg hn_pos.le]
      rw [div_le_iff₀ hε] at hpow
      have hinv := (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn_pos (α - 2 * γ))).mpr
        (by linarith : M ≤ (n : ℝ) ^ (α - 2 * γ) * ε)
      simpa [mul_comm] using hinv
    have hE_le : E_f p n ω ≤ ENNReal.ofReal ε := by
      rw [hRE_eq p n ω, max_eq_left hn1]
      calc ENNReal.ofReal ((n : ℝ) ^ (2 * γ - α)) * R_E p n ω
          ≤ ENNReal.ofReal ((n : ℝ) ^ (2 * γ - α)) * ENNReal.ofReal M := mul_le_mul_right hleM _
        _ = ENNReal.ofReal ((n : ℝ) ^ (2 * γ - α) * M) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hrate_le
    exact not_lt_of_ge hE_le hω
  exact ⟨hAf_rate, hEf_rate, hEf_o⟩

/-- **Joint Non-Vacuity Witness for Theorem 3 (`resmooth_hrate_theorem`)**:
on the nontrivial two-parameter quadratic Gaussian family `κ = Bool` (`p_P = N(0, 1)`,
`f_P p x = (if p then 2 else 1) * x^2 / 2`) with a genuinely discontinuous jump-perturbed
initial regression estimator `fTilde p n x = f_P p x + sgn(x) * (max n 1)^{-1/2}`, all
hypotheses of `resmooth_hrate_theorem` (`α = 1`, `γ = 1/3`, `c = 1`) hold jointly and the
resmoothed estimator achieves `A_f = O_𝒫(n^{-1})` and `E_f = O_𝒫(n^{-1/3}) = o_𝒫(1)`. -/
theorem exists_resmooth_hrate_witness :
    ∃ (P : Bool → Measure Unit) (_ : ∀ p, IsProbabilityMeasure (P p))
      (P_Z : Bool → Measure Unit) (_ : ∀ p, IsProbabilityMeasure (P_Z p))
      (p_P f_P : Bool → ℝ → Unit → ℝ) (fTilde : Bool → ℕ → Unit → ℝ → Unit → ℝ),
      let P_XZ : Bool → Measure (ℝ × Unit) := fun p ↦
        (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2))
      let h : ℕ → ℝ := fun n ↦ (max (n : ℝ) 1) ^ (-(1 / 3 : ℝ))
      let fHat : Bool → ℕ → Unit → ℝ → Unit → ℝ :=
        fun p n ω x z ↦ resmoothEst (h n) (fTilde p n ω · z) x
      let A_f : Bool → ℕ → Unit → ℝ≥0∞ := fun p n ω ↦
        ∫⁻ xz : ℝ × Unit, ENNReal.ofReal ((f_P p xz.1 xz.2 - fHat p n ω xz.1 xz.2) ^ 2) ∂(P_XZ p)
      let E_f : Bool → ℕ → Unit → ℝ≥0∞ := fun p n ω ↦
        ∫⁻ xz : ℝ × Unit, ENNReal.ofReal ((deriv (f_P p · xz.2) xz.1 -
          deriv (fHat p n ω · xz.2) xz.1 +
          condScore1D (p_P p) xz.1 xz.2 * (f_P p xz.1 xz.2 - fHat p n ω xz.1 xz.2)) ^ 2) ∂(P_XZ p)
      f_P false 1 () ≠ f_P true 1 () ∧
      (¬ Continuous (fun x ↦ fTilde false 1 () x ())) ∧
      IsBigORateUniformENNReal P A_f
        (fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (-(1 : ℝ)))) ∧
      IsBigORateUniformENNReal P E_f
        (fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (-(1 / 3 : ℝ)))) ∧
      IsLittleOUniformENNReal P E_f := by
  let P : Bool → Measure Unit := fun _ ↦ Measure.dirac ()
  let P_Z : Bool → Measure Unit := fun _ ↦ Measure.dirac ()
  let p_P : Bool → ℝ → Unit → ℝ := fun _ x _ ↦ gaussianPDFReal 0 1 x
  let slope : Bool → ℝ := fun p ↦ if p then 2 else 1
  let f_P : Bool → ℝ → Unit → ℝ := fun p x _ ↦ slope p * (x ^ 2 / 2)
  let δ : ℕ → ℝ := fun n ↦ (max (n : ℝ) 1) ^ (-(1 / 2 : ℝ))
  let fTilde : Bool → ℕ → Unit → ℝ → Unit → ℝ :=
    fun p n _ x _ ↦ f_P p x () + if 0 ≤ x then δ n else -δ n
  refine ⟨P, fun _ ↦ inferInstance, P_Z, fun _ ↦ inferInstance, p_P, f_P, fTilde, ?_⟩
  have hδ_pos (n : ℕ) : 0 < δ n :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  have hδ_le1 (n : ℕ) : δ n ≤ 1 := by
    have h1 : (1 : ℝ) ≤ max (n : ℝ) 1 := le_max_right _ _
    exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq
      (Real.rpow_zero _)
  have hdiff_abs (p : Bool) (n : ℕ) (ω : Unit) (x : ℝ) (z : Unit) :
      |f_P p x z - fTilde p n ω x z| = δ n := by
    dsimp only [fTilde]
    split_ifs <;> simp [abs_of_pos (hδ_pos n)]
  have hhp := exists_nontrivial_lipschitz_univariateScore_witness
  have hp_meas (p : Bool) : Measurable (Function.uncurry (p_P p)) :=
    (measurable_gaussianPDFReal 0 1).comp measurable_fst
  have hfP_meas (p : Bool) : Measurable (Function.uncurry (f_P p)) := by
    dsimp only [Function.uncurry, f_P]; fun_prop
  have hfTilde_meas (p : Bool) (n : ℕ) (ω : Unit) :
      Measurable (Function.uncurry (fTilde p n ω)) := by
    dsimp only [Function.uncurry, fTilde, f_P]
    refine (measurable_const.mul ((measurable_fst.pow_const 2).div_const 2)).add ?_
    exact Measurable.ite (measurableSet_Ici.preimage measurable_fst)
      measurable_const measurable_const
  have hsup : IsBigOUniformENNReal P (fun p n ω ↦
      ⨆ xz : ℝ × Unit, ENNReal.ofReal |f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2|) := by
    rw [isBigOUniformENNReal_iff]
    intro ε hε
    refine ⟨2, by norm_num, 0, fun n _ p ↦ ?_⟩
    have hempty : {ω : Unit | ENNReal.ofReal 2 <
        ⨆ xz : ℝ × Unit, ENNReal.ofReal |f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup_le fun xz ↦ ?_
      rw [hdiff_abs p n ω xz.1 xz.2]
      exact ENNReal.ofReal_le_ofReal ((hδ_le1 n).trans (by norm_num))
    rw [hempty, measureReal_empty]; exact hε
  have hp_cond (p : Bool) : ∀ᵐ z ∂(P_Z p),
      Differentiable ℝ (p_P p · z) ∧ Differentiable ℝ (deriv (p_P p · z)) ∧
      (∀ x, 0 < p_P p x z) ∧ (∫ x, p_P p x z = 1) ∧
      (∀ x, |deriv (univariateScore (p_P p · z)) x| ≤ 1) :=
    .of_forall fun _ ↦ ⟨hhp.1, hhp.2.1, hhp.2.2.1, hhp.2.2.2.1, hhp.2.2.2.2.2.1⟩
  have hfP_cond : ∃ C_f : Bool → Unit → ℝ,
      (∀ p, Integrable (fun z ↦ C_f p z ^ 2) (P_Z p)) ∧
      (∀ p, ∫ z, C_f p z ^ 2 ∂(P_Z p) ≤ 4) ∧
      (∀ p, ∀ᵐ z ∂(P_Z p), Differentiable ℝ (f_P p · z) ∧
        Differentiable ℝ (deriv (f_P p · z)) ∧
        ∀ x, |deriv (deriv (f_P p · z)) x| ≤ C_f p z) := by
    refine ⟨fun p _ ↦ slope p, fun _ ↦ integrable_const _, fun p ↦ ?_,
      fun p ↦ .of_forall fun _ ↦ ?_⟩
    · simp only [P_Z, integral_dirac]; cases p <;> norm_num [slope]
    · have hd1 (x : ℝ) : HasDerivAt (f_P p · ()) (slope p * x) x := by
        have h1 := ((hasDerivAt_pow 2 x).div_const 2).const_mul (slope p)
        exact h1.congr_deriv (by ring)
      have hderiv_eq : deriv (f_P p · ()) = fun x ↦ slope p * x :=
        funext fun x ↦ (hd1 x).deriv
      have hd2 (x : ℝ) : HasDerivAt (deriv (f_P p · ())) (slope p) x := by
        rw [hderiv_eq]; simpa using (hasDerivAt_id x).const_mul (slope p)
      refine ⟨fun x ↦ (hd1 x).differentiableAt, fun x ↦ (hd2 x).differentiableAt, fun x ↦ ?_⟩
      rw [(hd2 x).deriv, abs_of_pos (by cases p <;> norm_num [slope])]
  have hAtilde : IsBigORateUniformENNReal P
      (fun p n ω ↦ ∫⁻ xz : ℝ × Unit,
        ENNReal.ofReal ((f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2)
        ∂((volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2))))
      (fun _ n _ ↦ ENNReal.ofReal ((max (n : ℝ) 1) ^ (-(1 : ℝ)))) := by
    rw [isBigORateUniformENNReal_iff]
    refine ⟨fun _ _ _ ↦ 1, fun p n ω ↦ ?_, by
      rw [isBigOUniformENNReal_iff]
      intro ε hε
      refine ⟨2, by norm_num, 0, fun n _ p ↦ ?_⟩
      have hempty : {ω : Unit | ENNReal.ofReal 2 < (1 : ℝ≥0∞)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      rw [hempty, measureReal_empty]; exact hε⟩
    have hsq_eq (xz : ℝ × Unit) : (f_P p xz.1 xz.2 - fTilde p n ω xz.1 xz.2) ^ 2 =
        (max (n : ℝ) 1) ^ (-(1 : ℝ)) := by
      rw [← sq_abs, hdiff_abs p n ω xz.1 xz.2]
      dsimp only [δ]
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le]
      norm_num
    simp_rw [hsq_eq, lintegral_const, mul_one]
    have hprob : ((volume.prod (P_Z p)).withDensity
        (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2))) univ = 1 := by
      have hp_aem' : AEMeasurable (fun xz : ℝ × Unit ↦ ENNReal.ofReal (p_P p xz.1 xz.2))
          (volume.prod (P_Z p)) := (hp_meas p).ennreal_ofReal.aemeasurable
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_prod_symm _ hp_aem']
      simp only [P_Z, lintegral_dirac]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one_rs hhp.2.2.2.1)
        (.of_forall fun x ↦ (hhp.2.2.1 x).le), hhp.2.2.2.1, ENNReal.ofReal_one]
    rw [hprob, mul_one]
  have hthm := resmooth_hrate_theorem (C := 1) (M_f := 4) (α := 1) (c := 1) (γ := 1 / 3)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    hp_meas hfP_meas hfTilde_meas hsup hp_cond hfP_cond hAtilde
  refine ⟨by norm_num [f_P, slope], ?_, ?_⟩
  · intro hcont
    have hlim0 := hcont.tendsto 0
    have harg : Tendsto (fun m : ℕ ↦ -((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [one_div] using h0.neg
    have hneg : Tendsto (fun m : ℕ ↦ fTilde false 1 () (-((m : ℝ) + 1)⁻¹) ())
        atTop (𝓝 (-1)) := by
      have hfn (m : ℕ) : fTilde false 1 () (-((m : ℝ) + 1)⁻¹) () =
          ((-((m : ℝ) + 1)⁻¹) ^ 2 / 2) - 1 := by
        have hlt : ¬ (0 : ℝ) ≤ -((m : ℝ) + 1)⁻¹ := by
          have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
          linarith
        simp [fTilde, f_P, slope, δ, hlt, sub_eq_add_neg]
      simp_rw [hfn]
      have h0 : Tendsto (fun m : ℕ ↦ (-((m : ℝ) + 1)⁻¹) ^ 2 / 2 - 1)
          atTop (𝓝 (0 ^ 2 / 2 - 1)) :=
        ((harg.pow 2).div_const 2).sub_const 1
      simpa using h0
    have hcomp := hlim0.comp harg
    have hval0 : fTilde false 1 () 0 () = 1 := by simp [fTilde, f_P, slope, δ]
    rw [hval0] at hcomp
    have hcontra : (-1 : ℝ) = 1 := tendsto_nhds_unique hneg hcomp
    norm_num at hcontra
  · simpa only [one_mul, show 2 * (1 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num] using hthm

end Theorem3

end Papers.arxiv_2308_09207
