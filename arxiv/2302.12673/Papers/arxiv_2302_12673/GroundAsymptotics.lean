module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Nagiyev, A. M. Jafarova, E. I.
   Jafarov, "The Wigner function of a semiconfined harmonic oscillator model with a
   position-dependent effective mass", arXiv:2302.12673, https://arxiv.org/abs/2302.12673v2, DOI:
   https://doi.org/10.1063/5.0160514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselDebyeAsymptotics
public import PaperLib.Analysis.SpecialFunctions.StirlingGamma
public import Papers.arxiv_2302_12673.CanonicalOscillator
public import Papers.arxiv_2302_12673.SemiconfinedGroundWigner

import PaperLib.Analysis.ODE.PolynomialDiffOp

/-! # Ground-State Asymptotics and Continuum Limit of the Semiconfined Harmonic Oscillator
Zero-field isospectrality (`g = 0`), large-semiconfinement (`a → ∞`) Stirling, Debye–Bessel,
and elementary expansions, momentum smoothness, and continuum recovery of the canonical
ground-state Wigner distribution with all momentum derivatives from Sections 3–4 of Nagiyev–
Jafarova–Jafarov (*J. Math. Phys.* **65** (2024), `arXiv:2302.12673v2`) under standard Lean
axioms.

## Main declarations
* `semiconfinedEnergy_zero_eq_canonicalEnergy`;
* `tendsto_semiconfinedFieldFactor_pow_asymp`, `tendsto_semiconfined_exp_asymp`,
  `tendsto_semiconfined_pos_rpow_asymp`, `tendsto_semiconfined_gamma_stirling`,
  `tendsto_semiconfined_bessel_asymp`, `not_tendsto_semiconfined_bessel_asymp_neg_nu`;
* `tendsto_semiconfinedWigner_zero_of_p_ne_zero`, `contDiff_semiconfinedWigner_zero_p`,
  `tendsto_iteratedDeriv_semiconfinedWigner_zero_p`, `tendsto_semiconfinedWigner_zero`.

## Source correspondence
* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v2`): line 154 —
  `semiconfinedEnergy_zero_eq_canonicalEnergy`; line 436 —
  `tendsto_semiconfinedFieldFactor_pow_asymp`; line 437 — `tendsto_semiconfined_exp_asymp`; line
  438 — `tendsto_semiconfined_pos_rpow_asymp`; line 443 — `tendsto_semiconfined_gamma_stirling`;
  line 444 — `tendsto_semiconfined_bessel_asymp`, `not_tendsto_semiconfined_bessel_asymp_neg_nu`;
  `\label{wf0-lim}` (line 451) — `tendsto_semiconfinedWigner_zero_of_p_ne_zero`,
  `contDiff_semiconfinedWigner_zero_p`, `tendsto_iteratedDeriv_semiconfinedWigner_zero_p`,
  `tendsto_semiconfinedWigner_zero`.

## Formalization Notes
* Line 421 prints `\pi\sqrt{2}` rather than `\sqrt{2\pi}`
  (`Real.not_tendsto_besselJ_div_pi_sqrt_two_debye`).
* Line 444 prints `-\lambda_0^2 a^2` rather than `+\lambda_0^2 a^2` in the Debye exponential of
  `J_{\lambda_0^2 a^2 + 1/2}(2(p/\hbar)(x+a))` (`tendsto_semiconfined_bessel_asymp` vs.
  `not_tendsto_semiconfined_bessel_asymp_neg_nu`). -/

public section
noncomputable section
namespace Papers.arxiv_2302_12673
open MeasureTheory Complex Real Set Filter PaperLib.Polynomial Polynomial
open scoped Nat Topology ENNReal SchwartzMap

/-- Zero-field (`g = 0`) stationary energy isospectrality with the canonical oscillator. -/
theorem semiconfinedEnergy_zero_eq_canonicalEnergy {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : ħ ≠ 0) (n : ℕ) : semiconfinedEnergy m₀ ω ħ a 0 n = canonicalEnergy m₀ ω ħ 0 n := by
  rw [semiconfinedEnergy_zero_field hħ, canonicalEnergy_def]; field_simp [hm₀.ne', hω.ne']; ring
private lemma tendsto_one_add_div_atTop (c : ℝ) :
    Tendsto (fun a : ℝ ↦ 1 + c / a) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := c)).div_atTop
    tendsto_id)
private def logQuadRem (u : ℝ) : ℝ :=
  if u = 0 then 0 else (Real.log (1 + u) - u + u ^ 2 / 2) / u ^ 2
private lemma log_one_add_eq_quad (u : ℝ) :
    Real.log (1 + u) = u - u ^ 2 / 2 + u ^ 2 * logQuadRem u := by
  by_cases hu : u = 0; · simp [hu, logQuadRem]
  simp only [logQuadRem, hu, ↓reduceIte]; field_simp [hu]; ring
private lemma tendsto_logQuadRem_zero : Tendsto logQuadRem (𝓝 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using (continuous_norm.tendsto (0 : ℝ)).const_mul 2)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
  rw [Real.norm_eq_abs]; by_cases hu0 : u = 0; · simp [hu0, logQuadRem]
  have hb := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, abs_neg, show (2 : ℕ) + 1 = 3 from rfl,
    show ((-u) ^ 1 / ((0 : ℕ) + 1 : ℝ) + (-u) ^ 2 / ((1 : ℕ) + 1 : ℝ)) + Real.log (1 - -u) =
      Real.log (1 + u) - u + u ^ 2 / 2 by push_cast; ring_nf] at hb
  have hc : |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 :=
    hb.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith [pow_nonneg (abs_nonneg u) 3]))
  simp only [logQuadRem, hu0, ↓reduceIte, abs_div, abs_sq]
  exact (div_le_div_of_nonneg_right hc (sq_nonneg u)).trans_eq
    (by rw [← sq_abs]; have hau := abs_ne_zero.mpr hu0; field_simp [hau])
private lemma tendsto_mul_log_one_add {ι : Type*} {F : Filter ι} {m u : ι → ℝ} {L : ℝ}
    (hm : Tendsto (fun i ↦ m i * u i) F (𝓝 L)) (hu : Tendsto u F (𝓝 0)) :
    Tendsto (fun i ↦ m i * Real.log (1 + u i)) F (𝓝 L) := by
  have h1 : Tendsto (fun i ↦ 1 - u i / 2 + u i * logQuadRem (u i)) F (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hu.div_const 2)).add
      (hu.mul (tendsto_logQuadRem_zero.comp hu))
  have hm1 := hm.mul h1; rw [mul_one] at hm1
  exact hm1.congr fun i ↦ by rw [log_one_add_eq_quad (u i)]; ring
private lemma tendsto_quadratic_log_one_add (A B c : ℝ) : Tendsto (fun a : ℝ ↦
    (A * a ^ 2 + B) * Real.log (1 + c / a) - (A * c * a - A * c ^ 2 / 2)) atTop (𝓝 0) := by
  have hca := (tendsto_const_nhds (x := c)).div_atTop tendsto_id
  have hsub : Tendsto (fun a ↦ Real.log (1 + c / a)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_one_add_div_atTop c)
  have hlin := ((tendsto_logQuadRem_zero.comp hca).const_mul (A * c ^ 2)).add (hsub.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at hlin
  refine hlin.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; rw [log_one_add_eq_quad (c / a)]
  field_simp [ha.ne']; ring
private lemma tendsto_gamma_div_stirling {ι : Type*} {F : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t F atTop) : Tendsto (fun i ↦ Real.Gamma (t i) /
      (Real.sqrt (2 * Real.pi) * (t i) ^ (t i - 1 / 2) * Real.exp (-t i))) F (𝓝 1) := by
  have ht_pos : ∀ᶠ i in F, 0 < t i := ht.eventually (eventually_gt_atTop 0)
  have hexp : Tendsto (fun i ↦ Real.exp (1 / (12 * t i))) F (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp ((tendsto_const_nhds
      (x := (1 : ℝ))).div_atTop (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 12)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (ht_pos.mono fun i hi ↦ (one_le_div (by positivity)).mpr
      (Real.sqrt_two_pi_mul_rpow_lt_Gamma hi).le)
    (ht_pos.mono fun i hi ↦ (div_le_iff₀' (by positivity)).mpr
      (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hi).le)
section Asymptotics
variable {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
include hm₀ hω hħ
private lemma tendsto_semiconfinedNu_atTop :
    Tendsto (fun a : ℝ ↦ semiconfinedNu m₀ ω ħ a) atTop atTop := by
  simp only [semiconfinedNu_def, ← sq_oscillatorScale hm₀ hω hħ]
  exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
    (sq_pos_of_pos (oscillatorScale_pos hm₀ hω hħ))
private lemma tendsto_nu_add_half_mul_log (c : ℝ) :
    Tendsto (fun a : ℝ ↦ (semiconfinedNu m₀ ω ħ a + 1 / 2) * Real.log (1 + c / a) -
      (oscillatorScale m₀ ω ħ ^ 2 * c * a - oscillatorScale m₀ ω ħ ^ 2 * c ^ 2 / 2))
      atTop (𝓝 0) :=
  (tendsto_quadratic_log_one_add (oscillatorScale m₀ ω ħ ^ 2) (1 / 2) c).congr fun a ↦ by
    rw [semiconfinedNu_def, ← sq_oscillatorScale hm₀ hω hħ]
/-- Large-`a` asymptotic limit of `(g₀)^{2 ν + 1}` relative to `exp(-2 λ₀² x₀ (x₀ - a))`. -/
theorem tendsto_semiconfinedFieldFactor_pow_asymp (g : ℝ) : Tendsto (fun a : ℝ ↦
    (semiconfinedFieldFactor m₀ ω a g) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) /
      Real.exp (-2 * oscillatorScale m₀ ω ħ ^ 2 * fieldShift m₀ ω g * (fieldShift m₀ ω g - a)))
      atTop (𝓝 1) := by
  set lam := oscillatorScale m₀ ω ħ; set x₀ := fieldShift m₀ ω g
  have hexp :=
    (Real.continuous_exp.tendsto 0).comp (tendsto_nu_add_half_mul_log hm₀ hω hħ (2 * x₀))
  rw [Real.exp_zero] at hexp
  refine hexp.congr' <| (eventually_gt_atTop (max 0 (2 * |x₀| + 1))).mono fun a ha ↦ ?_
  dsimp only [Function.comp_apply]; have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have hrad : 0 < 1 + 2 * x₀ / a := by
    have := (lt_div_iff₀ ha0).mpr
      (by linarith [neg_abs_le x₀, lt_of_le_of_lt (le_max_right _ _) ha] : -1 * a < 2 * x₀)
    linarith
  rw [semiconfinedFieldFactor_def, ← fieldShift_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hrad.le,
    Real.rpow_def_of_pos hrad, ← Real.exp_sub]; congr 1
  rw [show oscillatorScale m₀ ω ħ = lam from rfl]; ring
/-- Large-`a` asymptotic limit of `exp(-2 g₀ (λ₀² a) (x + a))` relative to its shifted Gaussian. -/
theorem tendsto_semiconfined_exp_asymp (g x : ℝ) : Tendsto (fun a : ℝ ↦
    Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a * (x + a)) /
      Real.exp (-2 * oscillatorScale m₀ ω ħ ^ 2 * a * (x + fieldShift m₀ ω g + a) +
        oscillatorScale m₀ ω ħ ^ 2 * fieldShift m₀ ω g * (fieldShift m₀ ω g - 2 * x)))
      atTop (𝓝 1) := by
  set lam := oscillatorScale m₀ ω ħ; set x₀ := fieldShift m₀ ω g
  let S : ℝ → ℝ := fun a ↦ Real.sqrt (1 + 2 * x₀ / a) + (1 + x₀ / a)
  have h1 : Tendsto (fun a : ℝ ↦ Real.sqrt (1 + 2 * x₀ / a)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 1).comp (tendsto_one_add_div_atTop (2 * x₀))
  have hS : Tendsto S atTop (𝓝 2) := by
    simpa [S, one_add_one_eq_two] using h1.add (tendsto_one_add_div_atTop x₀)
  have hx_a : Tendsto (fun a : ℝ ↦ 2 * (1 + x / a)) atTop (𝓝 2) := by
    simpa [show (2 : ℝ) * 1 = 2 by norm_num] using (tendsto_one_add_div_atTop x).const_mul 2
  have hq := (hx_a.div hS two_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [div_self two_ne_zero, sub_self] at hq
  have hdiff := hq.const_mul (lam ^ 2 * x₀ ^ 2); rw [mul_zero] at hdiff
  have hexp : Tendsto (fun a : ℝ ↦ Real.exp (lam ^ 2 * x₀ ^ 2 * (2 * (1 + x / a) / S a - 1)))
      atTop (𝓝 1) := by simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiff
  refine hexp.congr' <| (eventually_gt_atTop (max 0 (2 * |x₀| + 1))).mono fun a ha ↦ ?_
  dsimp only; have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have hx0a : -1 / 2 < x₀ / a := (lt_div_iff₀ ha0).mpr
    (by linarith [neg_abs_le x₀, lt_of_le_of_lt (le_max_right _ _) ha])
  have hdiv : -1 < 2 * x₀ / a := by rw [mul_div_assoc]; linarith
  have hS_pos : 0 < S a := by dsimp only [S]; linarith [Real.sqrt_nonneg (1 + 2 * x₀ / a)]
  have hsub : Real.sqrt (1 + 2 * x₀ / a) = 1 + x₀ / a - x₀ ^ 2 / (a ^ 2 * S a) := by
    suffices Real.sqrt (1 + 2 * x₀ / a) - (1 + x₀ / a) = -(x₀ ^ 2) / (a ^ 2 * S a) by
      linarith [this, show -(x₀ ^ 2) / (a ^ 2 * S a) = -(x₀ ^ 2 / (a ^ 2 * S a)) by ring]
    rw [eq_div_iff (mul_ne_zero (sq_pos_of_pos ha0).ne' hS_pos.ne'),
      show (Real.sqrt (1 + 2 * x₀ / a) - (1 + x₀ / a)) * (a ^ 2 * S a) =
        (Real.sqrt (1 + 2 * x₀ / a) ^ 2 - (1 + x₀ / a) ^ 2) * a ^ 2 by dsimp only [S]; ring,
      Real.sq_sqrt (by linarith)]; field_simp [ha0.ne']; ring
  rw [← Real.exp_sub, semiconfinedFieldFactor_def, ← fieldShift_def, semiconfinedScale_def,
    ← sq_oscillatorScale hm₀ hω hħ]; congr 1
  change lam ^ 2 * x₀ ^ 2 * (2 * (1 + x / a) / S a - 1) = -2 * Real.sqrt (1 + 2 * x₀ / a) *
    (lam ^ 2 * a) * (x + a) - (-2 * lam ^ 2 * a * (x + x₀ + a) + lam ^ 2 * x₀ * (x₀ - 2 * x))
  rw [hsub]; set Sa := S a; have hSa := hS_pos.ne'; field_simp [ha0.ne', hSa]; ring
/-- Large-`a` asymptotic limit of `((x + a) / |p|)^{ν + 1/2}` for `p ≠ 0`. -/
theorem tendsto_semiconfined_pos_rpow_asymp (x : ℝ) {p : ℝ} (hp : p ≠ 0) :
    Tendsto (fun a : ℝ ↦ ((x + a) / |p|) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) /
      ((a / |p|) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
        Real.exp (-(1 / 2) * oscillatorScale m₀ ω ħ ^ 2 * x * (x - 2 * a)))) atTop (𝓝 1) := by
  have hp_pos : 0 < |p| := abs_pos.mpr hp
  have hexp := (Real.continuous_exp.tendsto 0).comp (tendsto_nu_add_half_mul_log hm₀ hω hħ x)
  rw [Real.exp_zero] at hexp
  refine hexp.congr' <| (eventually_gt_atTop (max 0 (-x))).mono fun a ha ↦ ?_
  dsimp only [Function.comp_apply]; have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have hxa : 0 < x + a := by linarith [lt_of_le_of_lt (le_max_right _ _) ha]
  have h1xa : 0 < 1 + x / a := by
    rw [show 1 + x / a = (x + a) / a by field_simp [ha0.ne']; ring]; exact div_pos hxa ha0
  rw [div_mul_eq_div_div,
    ← Real.div_rpow (div_nonneg hxa.le hp_pos.le) (div_nonneg ha0.le hp_pos.le),
    show (x + a) / |p| / (a / |p|) = 1 + x / a by field_simp [hp_pos.ne', ha0.ne']; ring,
    Real.rpow_def_of_pos h1xa, ← Real.exp_sub]; congr 1; ring
/-- Large-`a` Stirling asymptotic limit for `Γ(ν + 1/2)`. -/
theorem tendsto_semiconfined_gamma_stirling : Tendsto (fun a : ℝ ↦
    Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2) / (Real.sqrt (2 * Real.pi) *
      (oscillatorScale m₀ ω ħ * a) ^ (2 * semiconfinedNu m₀ ω ħ a) *
      Real.exp (-semiconfinedNu m₀ ω ħ a))) atTop (𝓝 1) := by
  set lam := oscillatorScale m₀ ω ħ; have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  have hν_top := tendsto_semiconfinedNu_atTop hm₀ hω hħ
  have hst := tendsto_gamma_div_stirling
    (hν_top.atTop_add tendsto_const_nhds : Tendsto (fun a ↦ semiconfinedNu m₀ ω ħ a + 1 / 2) _ _)
  have hrp := (Real.tendsto_one_add_rpow_exp_of_tendsto (g := fun ν : ℝ ↦ (1 / 2) / ν)
    (t := 1 / 2) (tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun ν hν ↦
      (mul_div_cancel₀ _ hν.ne').symm)).comp hν_top
  have hprod := hst.mul (hrp.mul_const (Real.exp (-(1 / 2 : ℝ))))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hprod
  refine hprod.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ ?_
  dsimp only [Function.comp_apply, Pi.mul_apply]; set ν := semiconfinedNu m₀ ω ħ a
  have hν : 0 < ν := semiconfinedNu_pos hm₀ hω hħ ha
  have hν_eq : (lam * a) ^ (2 * ν) = ν ^ ν := by
    rw [show 2 * ν = (2 : ℝ) * ν from rfl, Real.rpow_mul (by positivity), Real.rpow_two, mul_pow,
      sq_oscillatorScale hm₀ hω hħ, ← semiconfinedNu_def]
  rw [show ν + 1 / 2 - 1 / 2 = ν by ring, hν_eq, show 1 + (1 / 2) / ν = (ν + 1 / 2) / ν by
    field_simp [hν.ne'], Real.div_rpow (by positivity) hν.le,
    show Real.exp (-(ν + 1 / 2)) = Real.exp (-ν) * Real.exp (-(1 / 2 : ℝ)) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne', (Real.rpow_pos_of_pos hν ν).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < ν + 1 / 2) ν).ne', (Real.exp_pos (-ν)).ne',
    (Real.exp_pos (-(1 / 2 : ℝ))).ne']
/-- Large-`a` Debye asymptotic limit for `J_{ν + 1/2}(2 (|p| / ħ) (x + a))` when `p ≠ 0`, with
the positive leading exponent `+ν = +λ₀² a²`. -/
theorem tendsto_semiconfined_bessel_asymp (x : ℝ) {p : ℝ} (hp : p ≠ 0) : Tendsto (fun a : ℝ ↦
    Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a)) /
      ((Real.sqrt (2 * Real.pi) * oscillatorScale m₀ ω ħ * a)⁻¹ *
        Real.exp (semiconfinedNu m₀ ω ħ a - p ^ 2 / (m₀ * ω * ħ) -
          (1 / 2) * oscillatorScale m₀ ω ħ ^ 2 * x * (x - 2 * a) -
          (semiconfinedNu m₀ ω ħ a + 1 / 2) * Real.log (2 * semiconfinedNu m₀ ω ħ a) +
          (semiconfinedNu m₀ ω ħ a + 1 / 2) * Real.log (2 * (a / ħ) * |p|)))) atTop (𝓝 1) := by
  set lam := oscillatorScale m₀ ω ħ; have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  have hp_pos : 0 < |p| := abs_pos.mpr hp; let c : ℝ := p ^ 2 / (m₀ * ω * ħ)
  let α : ℝ → ℝ := fun a ↦ semiconfinedNu m₀ ω ħ a + 1 / 2
  let z : ℝ → ℝ := fun a ↦ 2 * (|p| / ħ) * (x + a)
  have hν_top := tendsto_semiconfinedNu_atTop hm₀ hω hħ
  have hα_top : Tendsto α atTop atTop := hν_top.atTop_add tendsto_const_nhds
  have hz_pos : ∀ᶠ a in atTop, 0 < z a := (eventually_gt_atTop (max 0 (-x))).mono fun a ha ↦
    mul_pos (mul_pos two_pos (div_pos hp_pos hħ))
      (by linarith [lt_of_le_of_lt (le_max_right _ _) ha])
  have hz2_α : Tendsto (fun a : ℝ ↦ (z a) ^ 2 / α a) atTop (𝓝 (4 * c)) := by
    have hq := ((tendsto_const_nhds (x := 4 * (p ^ 2 / ħ ^ 2))).mul
      ((tendsto_one_add_div_atTop x).pow 2)).div
        (by simpa using (tendsto_const_nhds (x := m₀ * ω / ħ)).add ((tendsto_const_nhds
          (x := (1 : ℝ))).div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop
            two_pos)) : Tendsto (fun a ↦ m₀ * ω / ħ + 1 / (2 * a ^ 2)) _ _)
        (div_pos (mul_pos hm₀ hω) hħ).ne'
    rw [show 4 * (p ^ 2 / ħ ^ 2) * 1 ^ 2 / (m₀ * ω / ħ) = 4 * c by
      dsimp only [c]; field_simp [hm₀.ne', hω.ne', hħ.ne']] at hq
    refine hq.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ ?_
    dsimp only [z, α, Pi.div_apply]; rw [semiconfinedNu_def, mul_pow, mul_pow, div_pow, sq_abs]
    field_simp [ha.ne', hħ.ne']; ring
  have hdeb := Real.tendsto_besselJ_div_debyeApprox c hα_top hz_pos hz2_α
  have hr_sq : Tendsto (fun a : ℝ ↦ (z a / α a) ^ 2) atTop (𝓝 0) := by
    have hm := hz2_α.mul (tendsto_inv_atTop_zero.comp hα_top); rw [mul_zero] at hm
    exact hm.congr' <| (hα_top.eventually (eventually_gt_atTop 0)).mono fun a ha ↦ by
      dsimp only [Function.comp_apply]; field_simp [ha.ne']
  have hsqrt_rad : Tendsto (fun a : ℝ ↦ Real.sqrt (1 - (z a / α a) ^ 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_sq)
  let q : ℝ → ℝ := fun a ↦ (α a / (lam ^ 2 * a ^ 2)) ^ 2 * (1 - (z a / α a) ^ 2)
  have h_pref : Tendsto (fun a : ℝ ↦ (lam * a) / (α a ^ 2 - z a ^ 2) ^ (1 / 4 : ℝ))
      atTop (𝓝 1) := by
    have hα_ratio : Tendsto (fun a : ℝ ↦ α a / (lam ^ 2 * a ^ 2)) atTop (𝓝 1) :=
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds
        (x := (1 / 2 : ℝ))).div_atTop hν_top) :
          Tendsto (fun a ↦ 1 + (1 / 2 : ℝ) / semiconfinedNu m₀ ω ħ a) _ _).congr' <|
        (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ by
          have hosc0 := (oscillatorScale_pos hm₀ hω hħ).ne'; dsimp only [α, lam]
          rw [semiconfinedNu_def, ← sq_oscillatorScale hm₀ hω hħ]; field_simp [hosc0, ha.ne']
    have hb : Tendsto q atTop (𝓝 1) := by
      simpa [q] using (hα_ratio.pow 2).mul
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_sq)
    have hq_rp : Tendsto (fun a ↦ q a ^ (-(1 / 4 : ℝ))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const 1 (-(1 / 4 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hb
    refine hq_rp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hz_pos,
      hr_sq.eventually (Iio_mem_nhds zero_lt_one)] with a ha _ hr1
    have hαa : 0 < α a := by dsimp only [α]; linarith [semiconfinedNu_pos hm₀ hω hħ ha]
    have h1r : 0 < 1 - (z a / α a) ^ 2 := by linarith
    have hq_pos : 0 < q a := by dsimp only [q]; positivity
    conv_rhs => rw [show α a ^ 2 - z a ^ 2 = (lam * a) ^ 4 * q a by
        dsimp only [q]; field_simp [hlam.ne', ha.ne', hαa.ne'],
      Real.mul_rpow (by positivity) hq_pos.le, show ((lam * a) ^ 4) ^ (1 / 4 : ℝ) = lam * a by
        rw [← Real.rpow_natCast (lam * a) 4, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one],
      div_mul_eq_div_div, div_self (mul_pos hlam ha).ne', one_div, ← Real.rpow_neg hq_pos.le]
  let mu : ℝ → ℝ := fun a ↦ (Real.sqrt (1 - (z a / α a) ^ 2) - 1) / 2
  have hαmu : Tendsto (fun a : ℝ ↦ α a * mu a) atTop (𝓝 (-c)) := by
    have hq := (hz2_α.neg).div (by simpa [show (2 : ℝ) * (1 + 1) = 4 by norm_num] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt_rad).const_mul 2 :
        Tendsto (fun a ↦ 2 * (1 + Real.sqrt (1 - (z a / α a) ^ 2))) _ (𝓝 4)) (by norm_num)
    rw [show -(4 * c) / 4 = -c by ring] at hq
    refine hq.congr' ?_; filter_upwards [hα_top.eventually (eventually_gt_atTop 0),
      hr_sq.eventually (Iio_mem_nhds zero_lt_one)] with a hαa hr1
    dsimp only [Pi.div_apply, mu]; rw [div_eq_iff (by positivity), eq_comm]
    calc α a * ((Real.sqrt (1 - (z a / α a) ^ 2) - 1) / 2) *
          (2 * (1 + Real.sqrt (1 - (z a / α a) ^ 2)))
        = α a * (Real.sqrt (1 - (z a / α a) ^ 2) ^ 2 - 1) := by ring
      _ = -(z a ^ 2 / α a) := by rw [Real.sq_sqrt (by linarith)]; field_simp [hαa.ne']; ring
  have h_e12 : Tendsto (fun a : ℝ ↦ Real.sqrt (α a ^ 2 - z a ^ 2) - α a -
      α a * Real.log ((1 + Real.sqrt (1 - (z a / α a) ^ 2)) / 2) + c) atTop (𝓝 0) := by
    have hlin_u := ((hαmu.const_mul 2).sub (tendsto_mul_log_one_add hαmu (by
      simpa [mu] using ((hsqrt_rad.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2)))).add
      (tendsto_const_nhds (x := c))
    rw [show 2 * -c - -c + c = 0 by ring] at hlin_u
    refine hlin_u.congr' <| (hα_top.eventually (eventually_gt_atTop 0)).mono fun a hαa ↦ ?_
    dsimp only; rw [show α a ^ 2 - z a ^ 2 = α a ^ 2 * (1 - (z a / α a) ^ 2) by
        field_simp [hαa.ne'], Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hαa.le,
      show (1 + Real.sqrt (1 - (z a / α a) ^ 2)) / 2 = 1 + mu a by dsimp only [mu]; ring,
      show Real.sqrt (1 - (z a / α a) ^ 2) = 1 + 2 * mu a by dsimp only [mu]; ring]; ring
  have h_e3 : Tendsto (fun a : ℝ ↦
      1 / 2 - α a * Real.log (1 + 1 / (2 * semiconfinedNu m₀ ω ħ a))) atTop (𝓝 0) := by
    have hα_over : Tendsto (fun a ↦ α a * (1 / (2 * semiconfinedNu m₀ ω ħ a))) atTop
        (𝓝 (1 / 2)) :=
      (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add ((tendsto_const_nhds
        (x := (1 : ℝ))).div_atTop (hν_top.const_mul_atTop (by norm_num : (0 : ℝ) < 4))) :
          Tendsto (fun a ↦ 1 / 2 + (1 : ℝ) / (4 * semiconfinedNu m₀ ω ħ a)) _ _).congr' <|
        (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦ by
          have hν := (semiconfinedNu_pos hm₀ hω hħ ha).ne'; dsimp only [α]; field_simp [hν]; ring
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (tendsto_mul_log_one_add hα_over
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hν_top.const_mul_atTop two_pos)))
  have h_e4 : Tendsto (fun a : ℝ ↦ α a * Real.log (1 + x / a) -
      (-(1 / 2) * lam ^ 2 * x * (x - 2 * a))) atTop (𝓝 0) :=
    (tendsto_nu_add_half_mul_log hm₀ hω hħ x).congr fun a ↦ by dsimp only [α, lam]; ring
  let Δ : ℝ → ℝ := fun a ↦ (Real.sqrt (α a ^ 2 - z a ^ 2) - α a -
    α a * Real.log ((1 + Real.sqrt (1 - (z a / α a) ^ 2)) / 2) + c) +
    (1 / 2 - α a * Real.log (1 + 1 / (2 * semiconfinedNu m₀ ω ħ a))) +
    (α a * Real.log (1 + x / a) - (-(1 / 2) * lam ^ 2 * x * (x - 2 * a)))
  have h_exp : Tendsto (fun a : ℝ ↦ Real.exp (Δ a)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (by simpa [Δ] using (h_e12.add h_e3).add h_e4)
  have h_all := (hdeb.mul h_pref).mul h_exp; rw [mul_one, mul_one] at h_all; refine h_all.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-x)), hz_pos,
    hr_sq.eventually (Iio_mem_nhds zero_lt_one)] with a ha hza hr1
  have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  have hxa : 0 < x + a := by linarith [lt_of_le_of_lt (le_max_right _ _) ha]
  set ν := semiconfinedNu m₀ ω ħ a; have hν : 0 < ν := semiconfinedNu_pos hm₀ hω hħ ha0
  have hαa : 0 < α a := by dsimp only [α]; linarith
  have hza_lt : z a < α a := (div_lt_one hαa).mp (by nlinarith [div_pos hza hαa])
  have hdiff_pos : 0 < α a ^ 2 - z a ^ 2 := by nlinarith
  have harcosh : Real.arcosh (α a / z a) = Real.log (2 * ν) + Real.log (1 + 1 / (2 * ν)) -
      Real.log (2 * (a / ħ) * |p|) - Real.log (1 + x / a) +
      Real.log ((1 + Real.sqrt (1 - (z a / α a) ^ 2)) / 2) := by
    have hexp_ac := congrArg Real.log (Real.exp_arcosh ((one_le_div hza).mpr hza_lt.le))
    have hprod : α a / z a + Real.sqrt ((α a / z a) ^ 2 - 1) =
        (2 * α a / z a) * ((1 + Real.sqrt (1 - (z a / α a) ^ 2)) / 2) := by
      rw [show (α a / z a) ^ 2 - 1 = (α a ^ 2 - z a ^ 2) / z a ^ 2 by field_simp [hza.ne'],
        Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hza.le,
        show α a ^ 2 - z a ^ 2 = α a ^ 2 * (1 - (z a / α a) ^ 2) by field_simp [hαa.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hαa.le]; field_simp [hza.ne']
    have h1x_pos : 0 < 1 + x / a := by
      rw [show 1 + x / a = (x + a) / a by field_simp [ha0.ne']; ring]; exact div_pos hxa ha0
    rw [Real.log_exp] at hexp_ac
    rw [hexp_ac, hprod, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) hza.ne', show 2 * α a = (2 * ν) * (1 + 1 / (2 * ν)) by
        dsimp only [α]; rw [show semiconfinedNu m₀ ω ħ a = ν from rfl]; field_simp [hν.ne'],
      Real.log_mul (by positivity) (by positivity),
      show z a = (2 * (a / ħ) * |p|) * (1 + x / a) by
        dsimp only [z]; field_simp [ha0.ne', hħ.ne']; ring,
      Real.log_mul (by positivity) h1x_pos.ne']; ring
  set E_tgt := ν - p ^ 2 / (m₀ * ω * ħ) - (1 / 2) * lam ^ 2 * x * (x - 2 * a) -
    (ν + 1 / 2) * Real.log (2 * ν) + (ν + 1 / 2) * Real.log (2 * (a / ħ) * |p|)
  have hexp_Δ : Real.exp (Δ a) = Real.exp (Real.sqrt (α a ^ 2 - z a ^ 2) -
      α a * Real.arcosh (α a / z a)) / Real.exp E_tgt := by
    rw [← Real.exp_sub]; congr 1; dsimp only [Δ]; rw [harcosh]; dsimp only [α, c, E_tgt]
    rw [show semiconfinedNu m₀ ω ħ a = ν from rfl]; ring
  set αa := α a; set za := z a
  change Real.besselJ αa za / Real.debyeBesselApprox αa za * (lam * a /
    (αa ^ 2 - za ^ 2) ^ (1 / 4 : ℝ)) * Real.exp (Δ a) = Real.besselJ αa za /
    ((Real.sqrt (2 * Real.pi) * lam * a)⁻¹ * Real.exp E_tgt)
  rw [hexp_Δ, Real.debyeBesselApprox_def]
  have hEdeb := (Real.exp_pos (Real.sqrt (αa ^ 2 - za ^ 2) - αa * Real.arcosh (αa / za))).ne'
  field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne', (Real.rpow_pos_of_pos hdiff_pos _).ne',
    hlam.ne', ha0.ne', hEdeb, (Real.exp_pos E_tgt).ne']
/-- Sign-sharpness counterexample: replacing `+semiconfinedNu` by `-semiconfinedNu` in
`tendsto_semiconfined_bessel_asymp` destroys convergence to `1` whenever `p ≠ 0`. -/
theorem not_tendsto_semiconfined_bessel_asymp_neg_nu (x : ℝ) {p : ℝ} (hp : p ≠ 0) : ¬ Tendsto
    (fun a : ℝ ↦ Real.besselJ (semiconfinedNu m₀ ω ħ a + 1 / 2) (2 * (|p| / ħ) * (x + a)) /
      ((Real.sqrt (2 * Real.pi) * oscillatorScale m₀ ω ħ * a)⁻¹ *
        Real.exp (-semiconfinedNu m₀ ω ħ a - p ^ 2 / (m₀ * ω * ħ) -
          (1 / 2) * oscillatorScale m₀ ω ħ ^ 2 * x * (x - 2 * a) -
          (semiconfinedNu m₀ ω ħ a + 1 / 2) * Real.log (2 * semiconfinedNu m₀ ω ħ a) +
          (semiconfinedNu m₀ ω ħ a + 1 / 2) * Real.log (2 * (a / ħ) * |p|)))) atTop (𝓝 1) := by
  intro hneg; have hν_top := (tendsto_semiconfinedNu_atTop hm₀ hω hħ).const_mul_atTop two_pos
  have hmul := hneg.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hν_top); rw [mul_zero] at hmul
  refine one_ne_zero (tendsto_nhds_unique (tendsto_semiconfined_bessel_asymp hm₀ hω hħ x hp)
    (hmul.congr' <| .of_forall fun a ↦ ?_))
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div, mul_assoc (_⁻¹), ← Real.exp_add]; congr 3; ring
/-- Stirling–Debye proof of the ground-state continuum limit (`a → ∞`) for `p ≠ 0`. -/
theorem tendsto_semiconfinedWigner_zero_of_p_ne_zero (g : ℝ) {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    Tendsto (fun a : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 p x) atTop
      (𝓝 (wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) p x)) := by
  rw [wignerFunction_canonicalGroundState hm₀ hω hħ g p x]
  set lam := oscillatorScale m₀ ω ħ; set x₀ := fieldShift m₀ ω g
  have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ; have hp_pos : 0 < |p| := abs_pos.mpr hp
  have hq := ((((tendsto_semiconfinedFieldFactor_pow_asymp hm₀ hω hħ g).div
    (tendsto_semiconfined_gamma_stirling hm₀ hω hħ) one_ne_zero).mul
    (tendsto_semiconfined_exp_asymp hm₀ hω hħ g x)).mul
    (tendsto_semiconfined_pos_rpow_asymp hm₀ hω hħ x hp)).mul
    (tendsto_semiconfined_bessel_asymp hm₀ hω hħ x hp)
  rw [div_one, mul_one, mul_one, mul_one] at hq
  have hreal := hq.mul_const
    (1 / (Real.pi * ħ) * Real.exp (-(2 / (ħ * ω)) * canonicalPhaseEnergy m₀ ω g p x))
  rw [one_mul] at hreal; refine ((Complex.continuous_ofReal.tendsto _).comp hreal).congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-x))] with a ha
  have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
  rw [semiconfinedWigner_zero_eq_besselJ_abs hm₀ hω hħ ha0 g hp
    (by linarith [lt_of_le_of_lt (le_max_right _ _) ha] : -a < x)]
  dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]; congr 1
  rw [show oscillatorScale m₀ ω ħ = lam from rfl, show fieldShift m₀ ω g = x₀ from rfl]
  set ν := semiconfinedNu m₀ ω ħ a; set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g; have hν : 0 < ν := semiconfinedNu_pos hm₀ hω hħ ha0
  have hs : 0 < s := semiconfinedScale_pos hm₀ hω hħ ha0
  have hg₀_nn : 0 ≤ g₀ := by dsimp only [g₀]; rw [semiconfinedFieldFactor_def]; positivity
  have hs_eq : s = lam ^ 2 * a := by
    dsimp only [s, lam]; rw [semiconfinedScale_def, sq_oscillatorScale hm₀ hω hħ]
  have hν_eq : ν = lam ^ 2 * a ^ 2 := by
    dsimp only [ν, lam]; rw [semiconfinedNu_def, sq_oscillatorScale hm₀ hω hħ]
  set EL :=
    Real.exp (-(ν + 1 / 2) * Real.log (2 * ν) + (ν + 1 / 2) * Real.log (2 * (a / ħ) * |p|))
  have hpow_id : ħ ^ (ν - 1 / 2) * s ^ (2 * ν + 1) * (a / |p|) ^ (ν + 1 / 2) * EL /
      ((lam * a) ^ (2 * ν) * (lam * a)) = ħ⁻¹ := by
    have hEL : EL = ((2 * (a / ħ) * |p|) / (2 * ν)) ^ (ν + 1 / 2) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) (by positivity)]
      dsimp only [EL]; congr 1; ring
    have hs_div : s ^ (2 * ν + 1) / ((lam * a) ^ (2 * ν) * (lam * a)) =
        (lam ^ 2) ^ (ν + 1 / 2) := by
      rw [← Real.rpow_add_one (by positivity), ← Real.div_rpow hs.le (by positivity),
        show s / (lam * a) = lam by rw [hs_eq]; field_simp [hlam.ne', ha0.ne'],
        show 2 * ν + 1 = (2 : ℝ) * (ν + 1 / 2) by ring, Real.rpow_mul hlam.le, Real.rpow_two]
    calc ħ ^ (ν - 1 / 2) * s ^ (2 * ν + 1) * (a / |p|) ^ (ν + 1 / 2) * EL /
          ((lam * a) ^ (2 * ν) * (lam * a))
        = ħ⁻¹ * (ħ ^ (ν + 1 / 2) * (s ^ (2 * ν + 1) / ((lam * a) ^ (2 * ν) * (lam * a))) *
            (a / |p|) ^ (ν + 1 / 2) * EL) := by
          rw [show ν - 1 / 2 = (ν + 1 / 2) - 1 by ring, Real.rpow_sub_one hħ.ne']; ring
      _ = ħ⁻¹ := by
          rw [hEL, hs_div, ← Real.mul_rpow hħ.le (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            show ħ * lam ^ 2 * (a / |p|) * (2 * (a / ħ) * |p| / (2 * ν)) = 1 by
              rw [hν_eq]; field_simp [hħ.ne', hlam.ne', ha0.ne', hp_pos.ne'],
            Real.one_rpow, mul_one]
  set E1 := Real.exp (-2 * lam ^ 2 * x₀ * (x₀ - a)); set E2 := Real.exp (-ν)
  set E3 := Real.exp (-2 * lam ^ 2 * a * (x + x₀ + a) + lam ^ 2 * x₀ * (x₀ - 2 * x))
  set E4 := Real.exp (-(1 / 2) * lam ^ 2 * x * (x - 2 * a))
  set E5 := Real.exp (ν - p ^ 2 / (m₀ * ω * ħ) - (1 / 2) * lam ^ 2 * x * (x - 2 * a))
  have hexp_all : E1 / E2 * E3 * E4 * E5 =
      Real.exp (-(2 / (ħ * ω)) * canonicalPhaseEnergy m₀ ω g p x) := by
    rw [show -(2 / (ħ * ω)) * canonicalPhaseEnergy m₀ ω g p x = -p ^ 2 / (m₀ * ω * ħ) -
        lam ^ 2 * (x + x₀) ^ 2 by
      rw [canonicalPhaseEnergy_eq_shifted hm₀.ne' hω.ne']; dsimp [lam, x₀]
      rw [sq_oscillatorScale hm₀ hω hħ]; field_simp [hm₀.ne', hω.ne', hħ.ne']; ring,
      ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hν_eq]; ring
  rw [show Real.exp (ν - p ^ 2 / (m₀ * ω * ħ) - (1 / 2) * lam ^ 2 * x * (x - 2 * a) -
        (ν + 1 / 2) * Real.log (2 * ν) + (ν + 1 / 2) * Real.log (2 * (a / ħ) * |p|)) = E5 * EL by
        rw [← Real.exp_add]; congr 1; ring, ← hexp_all,
    show 1 / (Real.pi * ħ) = Real.pi⁻¹ * ħ⁻¹ by ring, ← hpow_id, Real.mul_rpow hg₀_nn hs.le]
  have hE1 : E1 ≠ 0 := (Real.exp_pos _).ne'; have hE2 : E2 ≠ 0 := (Real.exp_pos _).ne'
  have hE3 : E3 ≠ 0 := (Real.exp_pos _).ne'; have hE4 : E4 ≠ 0 := (Real.exp_pos _).ne'
  have hE5 : E5 ≠ 0 := (Real.exp_pos _).ne'; have hEL' : EL ≠ 0 := (Real.exp_pos _).ne'
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < ν + 1 / 2)).ne',
    (Real.sqrt_pos.mpr Real.two_pi_pos).ne', (Real.rpow_pos_of_pos (mul_pos hlam ha0) (2 * ν)).ne',
    (Real.rpow_pos_of_pos (div_pos ha0 hp_pos) (ν + 1 / 2)).ne', (Real.exp_pos _).ne',
    hE1, hE2, hE3, hE4, hE5, hEL', Real.pi_ne_zero, hħ.ne', hlam.ne', ha0.ne']
  rw [Real.sq_sqrt Real.two_pi_pos.le]; ring
end Asymptotics
/-! ### 4. Momentum Smoothness and Unconditional All-Derivative Continuum Limit -/
/-- Smoothness (`ContDiff ℝ ⊤`) of the semiconfined ground-state Wigner distribution in `p`. -/
theorem contDiff_semiconfinedWigner_zero_p {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (ha : 0 < a) (g x : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x) := by
  by_cases hx : x ≤ -a
  · rw [show (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x) = fun _ ↦ 0 from
      funext fun t ↦ semiconfinedWigner_of_le m₀ ω ħ a g 0 t hx]; exact contDiff_const
  · rw [show (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x) = fun t : ℝ ↦
        ((2 / ħ * ((semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a) ^
          (2 * semiconfinedNu m₀ ω ħ a + 1) / Real.Gamma (semiconfinedNu m₀ ω ħ a + 1 / 2)) *
          (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) * Real.exp (-2 *
            semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a * (x + a)) : ℝ) : ℂ) *
          Complex.regularizedHGFun 0 {(semiconfinedNu m₀ ω ħ a + 3 / 2 : ℂ)}
            (-((t : ℂ) * (x + a) / ħ) ^ 2) from funext fun t ↦
      semiconfinedWigner_zero_eq_regularizedHGFun hm₀ hω hħ ha g t (not_le.mp hx)]
    exact contDiff_const.mul
      ((Complex.analyticOnNhd_regularizedHGFun_zero.contDiff.restrict_scalars ℝ).comp
        ((((Complex.ofRealCLM.contDiff.mul contDiff_const).div_const _).pow 2).neg))

private lemma evalDiffOp_X_pow (j : ℕ) (f : ℝ → ℂ) (p : ℝ) :
    evalDiffOp (X ^ j) f p = iteratedDeriv j f p := by
  rw [evalDiffOp_def, natDegree_X_pow]; simp [coeff_X_pow]
private lemma neg_I_div_hbar_re (ħ : ℝ) : (-Complex.I / (ħ : ℂ)).re = 0 := by
  rw [show -Complex.I / (ħ : ℂ) = ((-ħ⁻¹ : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
private lemma integrable_pow_mul_exp_neg_sq {A : ℝ} (hA : 0 < A) (k : ℕ) :
    Integrable (fun x' : ℝ ↦ ‖x'‖ ^ k * Real.exp (-(A * x' ^ 2))) volume := by
  let g_b : 𝓢(ℝ, ℂ) :=
    SchwartzMap.gaussian (by rw [Complex.ofReal_re]; exact hA : 0 < (A : ℂ).re)
  refine (g_b.integrable_pow_mul volume k).congr (.of_forall fun x' ↦ ?_)
  dsimp only [g_b]; simp only [SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow,
    sq_abs]; rw [show -(A : ℂ) * ((x' ^ 2 : ℝ) : ℂ) = ((-(A * x' ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
private def semiconfinedGroundPref (m₀ ω ħ a g x : ℝ) : ℝ :=
  (semiconfinedFieldNorm m₀ ω ħ a g 0) ^ 2 / (2 * Real.pi * ħ) *
    Real.exp (-2 * semiconfinedFieldFactor m₀ ω a g * semiconfinedScale m₀ ω ħ a * (x + a)) *
    (x + a) ^ (2 * semiconfinedNu m₀ ω ħ a)
private def semiconfinedGroundKer (m₀ ω ħ a x : ℝ) (j : ℕ) (p x' : ℝ) : ℂ :=
  indicator (Ioo (-2 * (x + a)) (2 * (x + a))) (fun y ↦ ((-Complex.I / (ħ : ℂ)) * (y : ℂ)) ^ j *
    Complex.exp ((-Complex.I / (ħ : ℂ)) * (y : ℂ) * (p : ℂ)) *
    (((1 - y ^ 2 / (4 * (x + a) ^ 2)) ^ semiconfinedNu m₀ ω ħ a : ℝ) : ℂ)) x'
private def canonicalGroundPref (m₀ ω ħ g x : ℝ) : ℂ :=
  (((canonicalGroundNorm m₀ ω ħ) ^ 2 / (2 * Real.pi * ħ) *
    Real.exp (-oscillatorScale m₀ ω ħ ^ 2 * (x + fieldShift m₀ ω g) ^ 2) : ℝ) : ℂ)
private def canonicalGroundMom (m₀ ω ħ : ℝ) (j : ℕ) (p : ℝ) : ℂ :=
  ∫ x' : ℝ, ((-Complex.I / (ħ : ℂ)) * (x' : ℂ)) ^ j *
    Complex.exp ((-Complex.I / (ħ : ℂ)) * (x' : ℂ) * (p : ℂ)) *
    ((Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 4 * x' ^ 2)) : ℝ) : ℂ)
section DerivativeLimit
variable {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
include hm₀ hω hħ
private lemma iteratedDeriv_semiconfinedWigner_zero_eq {a : ℝ} (ha : 0 < a) (g : ℝ) (j : ℕ)
    (p : ℝ) {x : ℝ} (hx : -a < x) :
    iteratedDeriv j (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x) p =
      ((semiconfinedGroundPref m₀ ω ħ a g x : ℝ) : ℂ) *
        ∫ x' : ℝ, semiconfinedGroundKer m₀ ω ħ a x j p x' := by
  have hxa : 0 < x + a := by linarith
  set ν := semiconfinedNu m₀ ω ħ a; have hν : 0 < ν := semiconfinedNu_pos hm₀ hω hħ ha
  let c : ℂ := -Complex.I / (ħ : ℂ)
  have hfun_eq : (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x) = fun t : ℝ ↦
      ((semiconfinedGroundPref m₀ ω ħ a g x : ℝ) : ℂ) * ∫ y in (-2 * (x + a))..(2 * (x + a)),
        Complex.exp (c * (y : ℂ) * (t : ℂ)) *
          (((1 - y ^ 2 / (4 * (x + a) ^ 2)) ^ ν : ℝ) : ℂ) := by
    ext t; rw [semiconfinedWigner_eq_integral_x' hm₀ hω hħ ha g 0 t hx]
    simp only [genLaguerre_zero, eval_one, mul_one]; dsimp only [semiconfinedGroundPref, c]
    rw [show semiconfinedNu m₀ ω ħ a = ν from rfl]; conv_rhs => rw [Complex.ofReal_mul, mul_assoc,
      ← intervalIntegral.integral_const_mul (((x + a) ^ (2 * ν) : ℝ) : ℂ)]
    congr 1; refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith : -2 * (x + a) ≤ 2 * (x + a))] at hy
    have h1y : 0 ≤ 1 - y ^ 2 / (4 * (x + a) ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith [hy.1, hy.2]
    rw [show ((x + a) ^ 2 - y ^ 2 / 4) ^ ν =
        (x + a) ^ (2 * ν) * (1 - y ^ 2 / (4 * (x + a) ^ 2)) ^ ν by
      rw [show (x + a) ^ 2 - y ^ 2 / 4 = (x + a) ^ 2 * (1 - y ^ 2 / (4 * (x + a) ^ 2)) by
          field_simp [hxa.ne'], Real.mul_rpow (sq_nonneg _) h1y, ← Real.rpow_two (x + a),
        ← Real.rpow_mul hxa.le], show -Complex.I * ((t : ℂ) / (ħ : ℂ)) * (y : ℂ) =
      -Complex.I / (ħ : ℂ) * (y : ℂ) * (t : ℂ) by ring]; push_cast; ring
  have hg_int : IntervalIntegrable (fun y : ℝ ↦ (((1 - y ^ 2 / (4 * (x + a) ^ 2)) ^ ν : ℝ) : ℂ))
      volume (-2 * (x + a)) (2 * (x + a)) := ContinuousOn.intervalIntegrable <| by
    rw [uIcc_of_le (by linarith : -2 * (x + a) ≤ 2 * (x + a))]
    exact Complex.continuous_ofReal.continuousOn.comp ((continuousOn_const.sub ((continuous_pow
      2).continuousOn.div_const _)).rpow_const fun _ _ ↦ Or.inr hν.le) (mapsTo_univ _ _)
  rw [← evalDiffOp_X_pow j _ p, hfun_eq, evalDiffOp_const_mul,
    evalDiffOp_intervalIntegral_cexp (X ^ j) c hg_int p]; simp only [eval_pow, eval_X]; congr 1
  rw [intervalIntegral.integral_of_le (by linarith : -2 * (x + a) ≤ 2 * (x + a)),
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]; rfl
private lemma iteratedDeriv_wignerFunction_canonicalGround_eq (g : ℝ) (j : ℕ) (p x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ wignerFunction ħ
        (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) t x) p =
      canonicalGroundPref m₀ ω ħ g x * canonicalGroundMom m₀ ω ħ j p := by
  set lam := oscillatorScale m₀ ω ħ; set x₀ := fieldShift m₀ ω g
  have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ; let c : ℂ := -Complex.I / (ħ : ℂ)
  let g_can : ℝ → ℂ := fun x' ↦ ((Real.exp (-(lam ^ 2 / 4 * x' ^ 2)) : ℝ) : ℂ)
  have hg_can_cont : Continuous g_can := by dsimp only [g_can]; fun_prop
  have hg_can_mom (k : ℕ) : Integrable (fun x' : ℝ ↦ ‖x'‖ ^ k * ‖g_can x'‖) :=
    (integrable_pow_mul_exp_neg_sq (by positivity : 0 < lam ^ 2 / 4) k).congr (.of_forall fun x' ↦
      by dsimp only [g_can]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
  have hw0 (y : ℝ) : canonicalWavefun m₀ ω ħ g 0 y =
      canonicalGroundNorm m₀ ω ħ * Real.exp (-(lam ^ 2 / 2) * (y + x₀) ^ 2) := by
    rw [canonicalWavefun_def, canonicalNorm_def]; simp [physicistsHermite_zero, lam, x₀]
  rw [← evalDiffOp_X_pow j _ p, show (fun t : ℝ ↦ wignerFunction ħ
      (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) t x) = fun t : ℝ ↦
      canonicalGroundPref m₀ ω ħ g x * ∫ x' : ℝ, Complex.exp (c * (x' : ℂ) * (t : ℂ)) * g_can x'
    from funext fun t ↦ by
      rw [wignerFunction_def]
      have hpair (x' : ℝ) :
          starRingEnd ℂ ((canonicalWavefun m₀ ω ħ g 0 (x - x' / 2) : ℝ) : ℂ) *
          ((canonicalWavefun m₀ ω ħ g 0 (x + x' / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((t : ℂ) * (x' : ℂ) / (ħ : ℂ))) =
          (((canonicalGroundNorm m₀ ω ħ) ^ 2 * Real.exp (-lam ^ 2 * (x + x₀) ^ 2) : ℝ) : ℂ) *
            (Complex.exp (c * (x' : ℂ) * (t : ℂ)) * g_can x') := by
        dsimp only [g_can, c]; rw [hw0, hw0, Complex.conj_ofReal, ← Complex.ofReal_mul,
          mul_mul_mul_comm, ← sq, ← Real.exp_add,
          show -(lam ^ 2 / 2) * (x - x' / 2 + x₀) ^ 2 + -(lam ^ 2 / 2) * (x + x' / 2 + x₀) ^ 2 =
            -lam ^ 2 * (x + x₀) ^ 2 + -(lam ^ 2 / 4 * x' ^ 2) by ring, Real.exp_add,
          show -Complex.I * ((t : ℂ) * (x' : ℂ) / (ħ : ℂ)) = -Complex.I / (ħ : ℂ) * (x' : ℂ) *
            (t : ℂ) by ring]; push_cast; ring
      simp_rw [hpair]; rw [integral_const_mul, ← mul_assoc]; congr 1
      dsimp only [canonicalGroundPref, lam, x₀]; push_cast; ring, evalDiffOp_const_mul,
    evalDiffOp_integral_cexp (X ^ j) (neg_I_div_hbar_re ħ)
      hg_can_cont.aestronglyMeasurable hg_can_mom p]; simp only [eval_pow, eval_X]; rfl
private lemma tendsto_integral_semiconfinedGroundKer (j : ℕ) (p x : ℝ) :
    Tendsto (fun a : ℝ ↦ ∫ x' : ℝ, semiconfinedGroundKer m₀ ω ħ a x j p x') atTop
      (𝓝 (canonicalGroundMom m₀ ω ħ j p)) := by
  set lam := oscillatorScale m₀ ω ħ; have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  let c : ℂ := -Complex.I / (ħ : ℂ)
  let bound : ℝ → ℝ := fun x' ↦ ‖c‖ ^ j * (‖x'‖ ^ j * Real.exp (-(lam ^ 2 / 16 * x' ^ 2)))
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
    ((integrable_pow_mul_exp_neg_sq (by positivity : 0 < lam ^ 2 / 16) j).const_mul (‖c‖ ^ j)) ?_
  · filter_upwards [eventually_gt_atTop (max 0 (-x))] with a ha
    have hν := semiconfinedNu_pos hm₀ hω hħ (lt_of_le_of_lt (le_max_left _ _) ha)
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo)
    exact (by fun_prop : Continuous fun y : ℝ ↦ ((-Complex.I / (ħ : ℂ)) * (y : ℂ)) ^ j *
      Complex.exp ((-Complex.I / (ħ : ℂ)) * (y : ℂ) * (p : ℂ))).continuousOn.mul
      (Complex.continuous_ofReal.continuousOn.comp ((continuousOn_const.sub ((continuous_pow
        2).continuousOn.div_const _)).rpow_const fun _ _ ↦ Or.inr hν.le) (mapsTo_univ _ _))
  · filter_upwards [eventually_gt_atTop (max 1 (|x| + 1))] with a ha
    have ha1 : 1 < a := lt_of_le_of_lt (le_max_left _ _) ha
    have habs_x : |x| + 1 < a := lt_of_le_of_lt (le_max_right _ _) ha
    have hxa : 0 < x + a := by linarith [(abs_lt.mp (by linarith : |x| < a)).1]
    have hxa_le : x + a ≤ 2 * a := by linarith [le_abs_self x]
    set ν := semiconfinedNu m₀ ω ħ a; have hν : 0 < ν := semiconfinedNu_pos hm₀ hω hħ (by linarith)
    refine ae_of_all _ fun x' ↦ ?_; dsimp only [semiconfinedGroundKer, bound]
    by_cases hx' : x' ∈ Ioo (-2 * (x + a)) (2 * (x + a))
    · rw [indicator_of_mem hx', norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real]
      have hexp1 : ‖Complex.exp (c * (x' : ℂ) * (p : ℂ))‖ = 1 := by
        rw [Complex.norm_exp, show (c * (x' : ℂ) * (p : ℂ)).re = 0 by
          simp [Complex.mul_re, neg_I_div_hbar_re ħ, c], Real.exp_zero]
      have h1_nn : 0 ≤ 1 - x' ^ 2 / (4 * (x + a) ^ 2) := by
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith [hx'.1, hx'.2]
      have hcoef : lam ^ 2 / 16 ≤ ν / (4 * (x + a) ^ 2) := by
        dsimp only [ν]; rw [semiconfinedNu_def, ← sq_oscillatorScale hm₀ hω hħ,
          div_le_div_iff₀ (by norm_num) (by positivity)]
        have hsq_le : (x + a) ^ 2 ≤ 4 * a ^ 2 := by nlinarith
        dsimp only [lam] at hsq_le ⊢; nlinarith [sq_nonneg (oscillatorScale m₀ ω ħ)]
      have hrpow_le : (1 - x' ^ 2 / (4 * (x + a) ^ 2)) ^ ν ≤
          Real.exp (-(lam ^ 2 / 16 * x' ^ 2)) :=
        calc (1 - x' ^ 2 / (4 * (x + a) ^ 2)) ^ ν
            ≤ (Real.exp (-(x' ^ 2 / (4 * (x + a) ^ 2)))) ^ ν := Real.rpow_le_rpow h1_nn
                (by linarith [Real.add_one_le_exp (-(x' ^ 2 / (4 * (x + a) ^ 2)))]) hν.le
          _ = Real.exp (-(x' ^ 2 / (4 * (x + a) ^ 2)) * ν) := (Real.exp_mul _ _).symm
          _ ≤ Real.exp (-(lam ^ 2 / 16 * x' ^ 2)) := Real.exp_le_exp.mpr
              (by have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg x')
                  linarith [show ν / (4 * (x + a) ^ 2) * x' ^ 2 =
                    x' ^ 2 / (4 * (x + a) ^ 2) * ν by ring])
      dsimp only [c] at hexp1 ⊢; rw [hexp1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg h1_nn _), mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
        (by positivity)
    · rw [indicator_of_notMem hx', norm_zero]; positivity
  · refine ae_of_all _ fun x' ↦ ?_; let u : ℝ → ℝ := fun a ↦ -(x' ^ 2 / (4 * (x + a) ^ 2))
    have hνu : Tendsto (fun a : ℝ ↦ semiconfinedNu m₀ ω ħ a * u a)
        atTop (𝓝 (-(lam ^ 2 / 4 * x' ^ 2))) := by
      have hd := (tendsto_const_nhds (x := -(lam ^ 2 / 4 * x' ^ 2))).div
        ((tendsto_one_add_div_atTop x).pow 2) (by norm_num); rw [one_pow, div_one] at hd
      exact hd.congr' <| (eventually_gt_atTop (max 0 (-x))).mono fun a ha ↦ by
        dsimp only [u, lam, Pi.div_apply, Pi.pow_apply]
        have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
        have hxa : 0 < x + a := by linarith [lt_of_le_of_lt (le_max_right _ _) ha]
        rw [show 1 + x / a = (x + a) / a by field_simp [ha0.ne']; ring, semiconfinedNu_def,
          ← sq_oscillatorScale hm₀ hω hħ]; field_simp [ha0.ne', hxa.ne']
    have hreal : Tendsto (fun a : ℝ ↦ (1 - x' ^ 2 / (4 * (x + a) ^ 2)) ^ semiconfinedNu m₀ ω ħ a)
        atTop (𝓝 (Real.exp (-(lam ^ 2 / 4 * x' ^ 2)))) := by
      have hu0 : Tendsto u atTop (𝓝 0) :=
        (hνu.div_atTop (tendsto_semiconfinedNu_atTop hm₀ hω hħ)).congr' <|
          (eventually_gt_atTop (0 : ℝ)).mono fun a ha ↦
            mul_div_cancel_left₀ _ (semiconfinedNu_pos hm₀ hω hħ ha).ne'
      refine ((Real.continuous_exp.tendsto _).comp (tendsto_mul_log_one_add hνu hu0)).congr' <|
        (eventually_gt_atTop (max 0 (|x'| / 2 - x + 1))).mono fun a ha ↦ ?_
      have hxa_gt : |x'| / 2 < x + a := by linarith [lt_of_le_of_lt (le_max_right _ _) ha]
      have h1u : 0 < 1 - x' ^ 2 / (4 * (x + a) ^ 2) := by
        have : 0 < x + a := by linarith [abs_nonneg x']
        rw [sub_pos, div_lt_one (by positivity)]; nlinarith [sq_abs x', abs_nonneg x']
      dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos h1u,
        show 1 - x' ^ 2 / (4 * (x + a) ^ 2) = 1 + u a by dsimp only [u]; ring, mul_comm]
    refine (((Complex.continuous_ofReal.tendsto _).comp hreal).const_mul
      ((c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (p : ℂ)))).congr' <|
      (eventually_gt_atTop (|x'| / 2 - x + 1)).mono fun a ha ↦ ?_
    have habs : |x'| < 2 * (x + a) := by linarith
    dsimp only [semiconfinedGroundKer, c, Function.comp_apply]
    rw [indicator_of_mem (by exact ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩ :
      x' ∈ Ioo (-2 * (x + a)) (2 * (x + a)))]
/-- Unconditional continuum limit of all momentum derivatives (`j ∈ ℕ`) of the semiconfined
ground-state Wigner distribution across all `(p, x) ∈ ℝ²`. -/
theorem tendsto_iteratedDeriv_semiconfinedWigner_zero_p (g : ℝ) (j : ℕ) (p x : ℝ) :
    Tendsto (fun a : ℝ ↦ iteratedDeriv j (fun t : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 t x) p)
      atTop (𝓝 (iteratedDeriv j (fun t : ℝ ↦ wignerFunction ħ
        (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) t x) p)) := by
  rw [iteratedDeriv_wignerFunction_canonicalGround_eq hm₀ hω hħ g j p x]
  have hW1_eq : wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) 1 x =
      canonicalGroundPref m₀ ω ħ g x * canonicalGroundMom m₀ ω ħ 0 1 := by
    simpa using iteratedDeriv_wignerFunction_canonicalGround_eq hm₀ hω hħ g 0 1 x
  have hI₁_ne : canonicalGroundMom m₀ ω ħ 0 1 ≠ 0 := right_ne_zero_of_mul <| by
    rw [← hW1_eq, wignerFunction_canonicalGroundState hm₀ hω hħ g 1 x]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hW1_lim := tendsto_semiconfinedWigner_zero_of_p_ne_zero hm₀ hω hħ g one_ne_zero x
  rw [hW1_eq] at hW1_lim; have hK1_lim := tendsto_integral_semiconfinedGroundKer hm₀ hω hħ 0 1 x
  have hPref : Tendsto (fun a : ℝ ↦ ((semiconfinedGroundPref m₀ ω ħ a g x : ℝ) : ℂ))
      atTop (𝓝 (canonicalGroundPref m₀ ω ħ g x)) := by
    have hq := hW1_lim.div hK1_lim hI₁_ne; rw [mul_div_cancel_right₀ _ hI₁_ne] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-x)), hK1_lim.eventually_ne hI₁_ne] with a ha hne
    have h0 := iteratedDeriv_semiconfinedWigner_zero_eq hm₀ hω hħ
      (lt_of_le_of_lt (le_max_left _ _) ha) g 0 1
      (by linarith [lt_of_le_of_lt (le_max_right _ _) ha] : -a < x)
    rw [iteratedDeriv_zero] at h0; dsimp only [Pi.div_apply]; rw [h0, mul_div_cancel_right₀ _ hne]
  exact (hPref.mul (tendsto_integral_semiconfinedGroundKer hm₀ hω hħ j p x)).congr' <|
    (eventually_gt_atTop (max 0 (-x))).mono fun a ha ↦
      (iteratedDeriv_semiconfinedWigner_zero_eq hm₀ hω hħ (lt_of_le_of_lt (le_max_left _ _) ha)
        g j p (by linarith [lt_of_le_of_lt (le_max_right _ _) ha] : -a < x)).symm
/-- Unconditional continuum limit (`a → ∞`) of the semiconfined ground-state Wigner distribution
across the entire phase space `(p, x) ∈ ℝ²`. -/
theorem tendsto_semiconfinedWigner_zero (g p x : ℝ) :
    Tendsto (fun a : ℝ ↦ semiconfinedWigner m₀ ω ħ a g 0 p x) atTop
      (𝓝 (wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) p x)) := by
  simpa using tendsto_iteratedDeriv_semiconfinedWigner_zero_p hm₀ hω hħ g 0 p x
end DerivativeLimit
end Papers.arxiv_2302_12673
end
