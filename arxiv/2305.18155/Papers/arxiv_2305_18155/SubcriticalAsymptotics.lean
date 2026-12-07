module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.RenewalTheory
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Subcritical Pointwise Asymptotics (`arXiv:2305.18155v2`)

Formalization of the subcritical ($T < T_c(d)$) magnetisation positivity and uniform pointwise
power-law asymptotic of Appendix Part 6 of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Positivity of equilibrium magnetisation squared `magnetisationSq_pos` (`eq. (A.11)`).
2. Uniform subcritical power-law asymptotic `tendsto_volterra_below_tc` for all `d > 2`,
   `-1 < \alpha < 0`, and `0 \le T < T_c(d)`.
3. Exact subcritical amplitude identity `subcriticalAmp_eq_algebraicAmpA_div_gamma` relating the
   pointwise limit prefactor to `algebraicAmpA / (M^2 * \Gamma(1 - (d+\alpha)/2))` (correcting
   the printed Gamma argument in `eq. (A.14)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section SubcriticalPointwiseAsymptotics

/-- Positivity of equilibrium magnetisation squared $M^2 = 1 - T / T_c(d) > 0$ for $d > 2$ and
$T < T_c(d)$ (eq. (A.11)). -/
theorem magnetisationSq_pos {d T : ℝ} (hd : 2 < d) (hT : T < criticalTemp d) :
    0 < magnetisationSq d T := by
  rw [magnetisationSq_def, sub_pos, div_lt_one (criticalTemp_pos hd)]
  exact hT

private lemma integral_one_add_rpow_eq {q a : ℝ} (hq : q ≠ 1) (ha : 0 ≤ a) :
    ∫ τ in (0 : ℝ)..a, (1 + τ) ^ (-q) = ((1 + a) ^ (1 - q) - 1) / (1 - q) := by
  have hcont : ContinuousOn (fun τ : ℝ => (1 + τ) ^ (-q)) (Set.uIcc 0 a) :=
    (by fun_prop : ContinuousOn (fun τ : ℝ => 1 + τ) (Set.uIcc 0 a)).rpow_const fun τ hτ => by
      rw [Set.uIcc_of_le ha] at hτ; exact Or.inl (by linarith [hτ.1])
  have hderiv : ∀ τ ∈ Set.uIcc 0 a,
      HasDerivAt (fun x : ℝ => (1 + x) ^ (1 - q) / (1 - q)) ((1 + τ) ^ (-q)) τ := fun τ hτ => by
    rw [Set.uIcc_of_le ha] at hτ
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 τ := (hasDerivAt_id τ).const_add 1
    have h2 := (h1.rpow_const (Or.inl (by linarith [hτ.1])) (p := 1 - q)).div_const (1 - q)
    refine h2.congr_deriv ?_
    rw [show (1 - q) - 1 = -q by ring]; field_simp [sub_ne_zero.mpr hq.symm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [add_zero, Real.one_rpow, div_sub_div_same]

private lemma tendsto_subcritical_head_tail {d ρ : ℝ} (hd : 2 < d) (hρd : ρ < d / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun t : ℝ => (1 + t) ^ ρ *
        ∫ τ in (0 : ℝ)..(δ * t), auxF d (t - τ) * (1 + τ) ^ (-ρ)) atTop (𝓝 0) := by
  obtain ⟨CF, hCF_pos, hF_bd⟩ := auxF_bound (by linarith : 0 ≤ d)
  have hker_le : ∀ {t τ : ℝ}, 0 ≤ t → τ ∈ Set.Icc 0 (δ * t) →
      auxF d (t - τ) ≤ CF * (1 - δ) ^ (-d / 2) * (1 + t) ^ (-d / 2) := fun {t τ} ht hτ => by
    have ht_diff : 0 ≤ t - τ := by nlinarith [hτ.2]
    have h1 : (1 - δ) * (1 + t) ≤ 1 + (t - τ) := by nlinarith [hτ.2]
    have hpow : (1 + (t - τ)) ^ (-d / 2) ≤ ((1 - δ) * (1 + t)) ^ (-d / 2) :=
      Real.rpow_le_rpow_of_nonpos (by nlinarith) h1 (by linarith)
    rw [Real.mul_rpow (by linarith) (by linarith)] at hpow
    exact (hF_bd _ ht_diff).trans ((mul_le_mul_of_nonneg_left hpow hCF_pos.le).trans_eq (by ring))
  have hadd : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  by_cases hρ1 : 1 < ρ
  · have hlim : Tendsto (fun t : ℝ =>
        (CF * (1 - δ) ^ (-d / 2) / (ρ - 1)) * (1 + t) ^ (-(d / 2 - ρ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < d / 2 - ρ)).comp hadd).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    · exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (intervalIntegral.integral_nonneg (by positivity) fun τ hτ =>
          mul_nonneg (auxF_pos d _).le (Real.rpow_nonneg (by linarith [hτ.1]) _))
    · have hi1 : IntervalIntegrable (fun τ => auxF d (t - τ) * (1 + τ) ^ (-ρ)) volume 0 (δ * t) :=
        (((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
          ((by fun_prop : ContinuousOn (fun τ : ℝ => 1 + τ) _).rpow_const fun τ hτ =>
            Or.inl (by linarith [hτ.1])))
          |>.intervalIntegrable_of_Icc (by positivity)
      have hi2 : IntervalIntegrable (fun τ => (CF * (1 - δ) ^ (-d / 2) * (1 + t) ^ (-d / 2)) *
          (1 + τ) ^ (-ρ)) volume 0 (δ * t) :=
        (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun τ : ℝ => 1 + τ) _).rpow_const
          fun τ hτ => Or.inl (by linarith [hτ.1])))
          |>.intervalIntegrable_of_Icc (by positivity)
      have hmono := intervalIntegral.integral_mono_on (by positivity) hi1 hi2 fun τ hτ =>
        mul_le_mul_of_nonneg_right (hker_le ht hτ) (Real.rpow_nonneg (by linarith [hτ.1]) _)
      rw [intervalIntegral.integral_const_mul, integral_one_add_rpow_eq hρ1.ne' (by positivity)]
        at hmono
      have hint_le : ((1 + δ * t) ^ (1 - ρ) - 1) / (1 - ρ) ≤ 1 / (ρ - 1) := by
        rw [show ((1 + δ * t) ^ (1 - ρ) - 1) / (1 - ρ) =
            (1 - (1 + δ * t) ^ (1 - ρ)) / (ρ - 1) by
          rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.rpow_nonneg (by nlinarith : 0 ≤ 1 + δ * t) (1 - ρ)]) (by linarith)
      have h1t : (1 + t) ^ ρ * (1 + t) ^ (-d / 2) = (1 + t) ^ (-(d / 2 - ρ)) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      calc (1 + t) ^ ρ * ∫ τ in (0 : ℝ)..(δ * t), auxF d (t - τ) * (1 + τ) ^ (-ρ)
          ≤ (1 + t) ^ ρ * ((CF * (1 - δ) ^ (-d / 2) * (1 + t) ^ (-d / 2)) * (1 / (ρ - 1))) :=
            mul_le_mul_of_nonneg_left
              (hmono.trans (mul_le_mul_of_nonneg_left hint_le (by positivity)))
              (Real.rpow_nonneg (by linarith) _)
        _ = (CF * (1 - δ) ^ (-d / 2) / (ρ - 1)) * ((1 + t) ^ ρ * (1 + t) ^ (-d / 2)) := by ring
        _ = (CF * (1 - δ) ^ (-d / 2) / (ρ - 1)) * (1 + t) ^ (-(d / 2 - ρ)) := by rw [h1t]
  · have hρle : ρ ≤ 1 := not_lt.mp hρ1
    let q : ℝ := min ρ (1 - (d / 2 - 1) / 2)
    have hq_le : q ≤ ρ := min_le_left _ _
    have hq1 : q < 1 := (min_le_right _ _).trans_lt (by linarith)
    have hq_exp : 0 < d / 2 - ρ - 1 + q := by
      rcases le_total ρ (1 - (d / 2 - 1) / 2) with h | h
      · have : q = ρ := min_eq_left h; linarith
      · have : q = 1 - (d / 2 - 1) / 2 := min_eq_right h; linarith
    have hlim : Tendsto (fun t : ℝ =>
        (CF * (1 - δ) ^ (-d / 2) / (1 - q)) * (1 + t) ^ (-(d / 2 - ρ - 1 + q)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hq_exp).comp hadd).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    · exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (intervalIntegral.integral_nonneg (by positivity) fun τ hτ =>
          mul_nonneg (auxF_pos d _).le (Real.rpow_nonneg (by linarith [hτ.1]) _))
    · have hi1 : IntervalIntegrable (fun τ => auxF d (t - τ) * (1 + τ) ^ (-ρ)) volume 0 (δ * t) :=
        (((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
          ((by fun_prop : ContinuousOn (fun τ : ℝ => 1 + τ) _).rpow_const fun τ hτ =>
            Or.inl (by linarith [hτ.1])))
          |>.intervalIntegrable_of_Icc (by positivity)
      have hi2 : IntervalIntegrable (fun τ => (CF * (1 - δ) ^ (-d / 2) * (1 + t) ^ (-d / 2)) *
          (1 + τ) ^ (-q)) volume 0 (δ * t) :=
        (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun τ : ℝ => 1 + τ) _).rpow_const
          fun τ hτ => Or.inl (by linarith [hτ.1])))
          |>.intervalIntegrable_of_Icc (by positivity)
      have hmono := intervalIntegral.integral_mono_on (by positivity) hi1 hi2 fun τ hτ =>
        mul_le_mul (hker_le ht hτ)
          (Real.rpow_le_rpow_of_exponent_le (by linarith [hτ.1]) (by linarith))
          (Real.rpow_nonneg (by linarith [hτ.1]) _) (by positivity)
      rw [intervalIntegral.integral_const_mul, integral_one_add_rpow_eq hq1.ne (by positivity)]
        at hmono
      have hrw : (1 + δ * t) ^ (1 - q) ≤ (1 + t) ^ (1 - q) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
      have hint_le : ((1 + δ * t) ^ (1 - q) - 1) / (1 - q) ≤ (1 + t) ^ (1 - q) / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h1t : (1 + t) ^ ρ * (1 + t) ^ (-d / 2) * (1 + t) ^ (1 - q) =
          (1 + t) ^ (-(d / 2 - ρ - 1 + q)) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
      calc (1 + t) ^ ρ * ∫ τ in (0 : ℝ)..(δ * t), auxF d (t - τ) * (1 + τ) ^ (-ρ)
          ≤ (1 + t) ^ ρ * ((CF * (1 - δ) ^ (-d / 2) * (1 + t) ^ (-d / 2)) *
              ((1 + t) ^ (1 - q) / (1 - q))) :=
            mul_le_mul_of_nonneg_left
              (hmono.trans (mul_le_mul_of_nonneg_left hint_le (by positivity)))
              (Real.rpow_nonneg (by linarith) _)
        _ = (CF * (1 - δ) ^ (-d / 2) / (1 - q)) *
              ((1 + t) ^ ρ * (1 + t) ^ (-d / 2) * (1 + t) ^ (1 - q)) := by ring
        _ = (CF * (1 - δ) ^ (-d / 2) / (1 - q)) * (1 + t) ^ (-(d / 2 - ρ - 1 + q)) := by rw [h1t]

private lemma subcritical_volterra_weighted_bound {d α T : ℝ} {g : ℝ → ℝ} (hd : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hT0 : 0 ≤ T) (hTc : T < criticalTemp d)
    (hg : IsVolterraSol d α T g) :
    ∃ H > 0, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ ((d + α) / 2) * g t ≤ H := by
  have hg' := (isVolterraSol_def d α T g).mp hg
  have hf0 : IntegrableOn (auxF d) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)
  have hm0 : momentF d 0 = ∫ u in Set.Ioi (0 : ℝ), auxF d u := by rw [momentF_def]; simp
  obtain ⟨CA, hCA_pos, hA_bd⟩ := auxA_bound (by linarith : 1 ≤ d) hα1 hα0
  let ρ : ℝ := (d + α) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρd : ρ < d / 2 := by dsimp [ρ]; linarith
  let θ : ℝ := 2 * T * momentF d 0
  have hTc_eq : 2 * criticalTemp d * momentF d 0 = 1 := by
    rw [criticalTemp_def]
    field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
  have hθ0 : 0 ≤ θ := mul_nonneg (by positivity) (momentF_pos (i := 0) (by simpa using hd)).le
  have hθ1 : θ < 1 := by nlinarith [momentF_pos (d := d) (i := 0) (by norm_num; linarith)]
  let δ : ℝ := if θ = 0 then 1 / 2 else θ ^ (1 / (2 * ρ))
  have hδ0 : 0 < δ := by
    dsimp only [δ]; split_ifs
    · norm_num
    · exact Real.rpow_pos_of_pos (lt_of_le_of_ne hθ0 (Ne.symm ‹_›)) _
  have hδ1 : δ < 1 := by
    dsimp only [δ]; split_ifs with hθz
    · norm_num
    · exact Real.rpow_lt_one hθ0 hθ1 (by positivity)
  have hη₀ : θ / δ ^ ρ < 1 := by
    dsimp only [δ]; split_ifs with hθz
    · simp [hθz]
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
      have hpow : (θ ^ (1 / (2 * ρ))) ^ ρ = θ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hθ_pos.le]; congr 1; field_simp [hρ0.ne']
      have hsq : θ = θ ^ (1 / 2 : ℝ) * θ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hθ_pos]; norm_num
      rw [hpow]; conv_lhs => lhs; rw [hsq]
      rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hθ_pos _).ne']
      exact Real.rpow_lt_one hθ0 hθ1 (by norm_num)
  let η₀ : ℝ := θ / δ ^ ρ
  let ε₀ : ℝ := (1 - η₀) / 2
  let η : ℝ := η₀ + ε₀
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hη1 : η < 1 := by dsimp [η, ε₀]; linarith
  obtain ⟨R', hR'⟩ := eventually_atTop.mp
    ((by simpa only [mul_zero] using
      (tendsto_subcritical_head_tail hd hρd hδ0 hδ1).const_mul (2 * T) :
      Tendsto (fun t => 2 * T * ((1 + t) ^ ρ * ∫ τ in (0 : ℝ)..(δ * t),
        auxF d (t - τ) * (1 + τ) ^ (-ρ))) atTop (𝓝 0)).eventually (Iic_mem_nhds hε₀_pos))
  let R : ℝ := max 0 R'
  have hR_nn : 0 ≤ R := le_max_left 0 R'
  have hR : ∀ t, R ≤ t → 2 * T * ((1 + t) ^ ρ * ∫ τ in (0 : ℝ)..(δ * t),
      auxF d (t - τ) * (1 + τ) ^ (-ρ)) ≤ ε₀ :=
    fun t ht => hR' t ((le_max_right 0 R').trans ht)
  obtain ⟨R₀, _, hR₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hR_nn⟩
    ((((by fun_prop : ContinuousOn (fun x : ℝ => 1 + x) _).rpow_const fun _ ht =>
      Or.inl (by linarith [ht.1])).mul (hg'.1.mono Set.Icc_subset_Ici_self)) :
      ContinuousOn (fun t : ℝ => (1 + t) ^ ρ * g t) (Set.Icc 0 R))
  let B₀ : ℝ := max 1 ((1 + R₀) ^ ρ * g R₀)
  let H : ℝ := max B₀ (CA / (1 - η))
  refine ⟨H, by positivity, fun t ht => ?_⟩
  let M : ℝ := max t R
  have hM_nn : 0 ≤ M := hR_nn.trans (le_max_right t R)
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hM_nn⟩
    ((((by fun_prop : ContinuousOn (fun x : ℝ => 1 + x) _).rpow_const fun _ hx =>
      Or.inl (by linarith [hx.1])).mul (hg'.1.mono Set.Icc_subset_Ici_self)) :
      ContinuousOn (fun x : ℝ => (1 + x) ^ ρ * g x) (Set.Icc 0 M))
  have hs_le : (1 + s) ^ ρ * g s ≤ H := by
    by_cases hsR : s ≤ R
    · exact (hR₀ ⟨hs.1, hsR⟩).trans ((le_max_right 1 _).trans (le_max_left _ _))
    · have hsR' : R ≤ s := le_of_not_ge hsR
      let S : ℝ := (1 + s) ^ ρ * g s
      have hS_nn : 0 ≤ S := mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _)
        ((auxA_pos d hα1 hα0 s).le.trans (volterraSol_bounds (by linarith) hα1 hα0 hT0 hg hs.1).1)
      have hg_bd : ∀ τ ∈ Set.Icc 0 s, g τ ≤ S * (1 + τ) ^ (-ρ) := fun τ hτ => by
        have h1τ : 0 < (1 + τ) ^ ρ := Real.rpow_pos_of_pos (by linarith [hτ.1]) ρ
        have hmax := hsmax ⟨hτ.1, hτ.2.trans hs.2⟩
        rw [Real.rpow_neg (by linarith [hτ.1]), ← div_eq_mul_inv, le_div_iff₀' h1τ]
        exact hmax
      have hi1 : IntervalIntegrable (fun τ => auxF d (s - τ) * g τ) volume 0 (δ * s) :=
        (((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hg'.1.mono Set.Icc_subset_Ici_self))
          |>.intervalIntegrable_of_Icc (by nlinarith [hs.1])
      have hi2 : IntervalIntegrable (fun τ => auxF d (s - τ) * g τ) volume (δ * s) s :=
        (((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
          (hg'.1.mono fun _ (hτ : _ ∈ Set.Icc (δ * s) s) =>
            Set.mem_Ici.mpr (by nlinarith [hs.1, hτ.1])))
          |>.intervalIntegrable_of_Icc (by nlinarith [hs.1])
      have hhead : 2 * T * ((1 + s) ^ ρ * ∫ τ in (0 : ℝ)..(δ * s), auxF d (s - τ) * g τ) ≤
          S * ε₀ := by
        have hi_rhs : IntervalIntegrable (fun τ => S * (auxF d (s - τ) * (1 + τ) ^ (-ρ)))
            volume 0 (δ * s) :=
          ((((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
            ((by fun_prop : ContinuousOn (fun τ : ℝ => 1 + τ) _).rpow_const fun τ hτ =>
              Or.inl (by linarith [hτ.1])))
            |>.intervalIntegrable_of_Icc (by nlinarith [hs.1])).const_mul S
        have hmono := intervalIntegral.integral_mono_on (by nlinarith [hs.1]) hi1 hi_rhs
          fun τ hτ => (mul_le_mul_of_nonneg_left (hg_bd τ ⟨hτ.1, by nlinarith [hs.1, hτ.2]⟩)
            (auxF_pos d _).le).trans_eq (by ring)
        rw [intervalIntegral.integral_const_mul] at hmono
        have hRs := hR s hsR'
        calc 2 * T * ((1 + s) ^ ρ * ∫ τ in (0 : ℝ)..(δ * s), auxF d (s - τ) * g τ)
            ≤ 2 * T * ((1 + s) ^ ρ * (S * ∫ τ in (0 : ℝ)..(δ * s),
                auxF d (s - τ) * (1 + τ) ^ (-ρ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono
                (Real.rpow_nonneg (by linarith [hs.1]) _)) (by positivity)
          _ = S * (2 * T * ((1 + s) ^ ρ * ∫ τ in (0 : ℝ)..(δ * s),
                auxF d (s - τ) * (1 + τ) ^ (-ρ))) := by ring
          _ ≤ S * ε₀ := mul_le_mul_of_nonneg_left hRs hS_nn
      have htail : 2 * T * ((1 + s) ^ ρ * ∫ τ in (δ * s)..s, auxF d (s - τ) * g τ) ≤ S * η₀ := by
        have hbd_tau : ∀ τ ∈ Set.Icc (δ * s) s,
            (1 + s) ^ ρ * (auxF d (s - τ) * g τ) ≤ (S / δ ^ ρ) * auxF d (s - τ) :=
          fun τ hτ => by
            have hτ0 : 0 ≤ τ := (by nlinarith [hs.1] : 0 ≤ δ * s).trans hτ.1
            have hratio : 1 + s ≤ (1 + τ) / δ := (le_div_iff₀ hδ0).mpr (by nlinarith [hτ.1])
            have hpow_le : (1 + s) ^ ρ * (1 + τ) ^ (-ρ) ≤ (δ ^ ρ)⁻¹ := by
              have h1 := Real.rpow_le_rpow (by linarith [hs.1]) hratio hρ0.le
              rw [Real.div_rpow (by linarith) hδ0.le] at h1
              rw [Real.rpow_neg (by linarith)]
              exact (mul_le_mul_of_nonneg_right h1
                (inv_nonneg.mpr (Real.rpow_nonneg (by linarith : 0 ≤ 1 + τ) ρ))).trans_eq
                (by field_simp [(Real.rpow_pos_of_pos (by linarith : 0 < 1 + τ) ρ).ne'])
            calc (1 + s) ^ ρ * (auxF d (s - τ) * g τ)
                ≤ (1 + s) ^ ρ * (auxF d (s - τ) * (S * (1 + τ) ^ (-ρ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_bd τ ⟨hτ0, hτ.2⟩)
                    (auxF_pos d _).le) (Real.rpow_nonneg (by linarith [hs.1]) _)
              _ = S * ((1 + s) ^ ρ * (1 + τ) ^ (-ρ)) * auxF d (s - τ) := by ring
              _ ≤ (S / δ ^ ρ) * auxF d (s - τ) := by
                  rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_le hS_nn) (auxF_pos d _).le
        have hmono : (1 + s) ^ ρ * ∫ τ in (δ * s)..s, auxF d (s - τ) * g τ ≤
            (S / δ ^ ρ) * ∫ τ in (δ * s)..s, auxF d (s - τ) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on (by nlinarith [hs.1]) (hi2.const_mul _)
            ((((continuous_auxF d).comp (continuous_const.sub continuous_id)).intervalIntegrable
              _ _).const_mul _) hbd_tau
        have hint_le : ∫ τ in (δ * s)..s, auxF d (s - τ) ≤ momentF d 0 := by
          rw [intervalIntegral.integral_comp_sub_left (auxF d) s, sub_self,
            intervalIntegral.integral_of_le (by nlinarith [hs.1]), hm0]
          exact setIntegral_mono_set hf0 (ae_of_all _ fun _ => (auxF_pos d _).le)
            (ae_of_all _ fun _ hx => hx.1)
        calc 2 * T * ((1 + s) ^ ρ * ∫ τ in (δ * s)..s, auxF d (s - τ) * g τ)
            ≤ 2 * T * ((S / δ ^ ρ) * momentF d 0) :=
              mul_le_mul_of_nonneg_left
                (hmono.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))) (by positivity)
          _ = S * η₀ := by dsimp [η₀, θ]; ring
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have heq : S = (1 + s) ^ ρ * auxA d α s +
          2 * T * ((1 + s) ^ ρ * ∫ τ in (0 : ℝ)..(δ * s), auxF d (s - τ) * g τ) +
          2 * T * ((1 + s) ^ ρ * ∫ τ in (δ * s)..s, auxF d (s - τ) * g τ) := by
        dsimp only [S]; rw [hg'.2 s hs.1, ← hsplit]; ring
      have hA_le : (1 + s) ^ ρ * auxA d α s ≤ CA := by
        have h1 : auxA d α s ≤ CA * (1 + s) ^ (-ρ) := by
          rw [show -ρ = -(d + α) / 2 by dsimp [ρ]; ring]; exact hA_bd s hs.1
        calc (1 + s) ^ ρ * auxA d α s
            ≤ (1 + s) ^ ρ * (CA * (1 + s) ^ (-ρ)) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith [hs.1]) _)
          _ = CA := by
              rw [mul_left_comm, ← Real.rpow_add (by linarith [hs.1]), add_neg_cancel,
                Real.rpow_zero, mul_one]
      have hS_le : S ≤ CA / (1 - η) := (le_div_iff₀ (by linarith)).mpr (by dsimp [η]; linarith)
      exact hS_le.trans (le_max_right _ _)
  exact (hsmax ⟨ht, le_max_left t R⟩).trans hs_le

/-- Uniform subcritical pointwise power-law asymptotic
$t^{(d+\alpha)/2} g(t) \to \bigl((8\pi)^{-(d+\alpha)/2} \pi^{\alpha/2}
\Gamma((2+\alpha)/2)\bigr) / M^2$ as $t \to +\infty$ for all $d > 2$, $-1 < \alpha < 0$, and
$0 \le T < T_c(d)$. -/
theorem tendsto_volterra_below_tc {d α T : ℝ} {g : ℝ → ℝ} (hd : 2 < d) (hα1 : -1 < α)
    (hα0 : α < 0) (hT0 : 0 ≤ T) (hTc : T < criticalTemp d) (hg : IsVolterraSol d α T g) :
    Tendsto (fun t : ℝ => t ^ ((d + α) / 2) * g t) atTop
      (𝓝 (((8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) * Real.Gamma ((2 + α) / 2)) /
        magnetisationSq d T)) := by
  have hg' := (isVolterraSol_def d α T g).mp hg
  let ρ : ℝ := (d + α) / 2
  let LA : ℝ := (8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) * Real.Gamma ((2 + α) / 2)
  by_cases hTz : T = 0
  · subst hTz
    have hM1 : magnetisationSq d 0 = 1 := by rw [magnetisationSq_def, zero_div, sub_zero]
    rw [hM1, div_one]
    exact (tendsto_auxA_rpow d hα1 hα0).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [hg'.2 t ht])
  have hT_pos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hTz)
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρd : ρ < d / 2 := by dsimp [ρ]; linarith
  have hf0 : IntegrableOn (auxF d) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)
  have hm0 : momentF d 0 = ∫ u in Set.Ioi (0 : ℝ), auxF d u := by rw [momentF_def]; simp
  let θ : ℝ := 2 * T * momentF d 0
  have hTc_eq : 2 * criticalTemp d * momentF d 0 = 1 := by
    rw [criticalTemp_def]
    field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
  have hθ_pos : 0 < θ := mul_pos (by positivity) (momentF_pos (i := 0) (by simpa using hd))
  have hθ1 : θ < 1 := by nlinarith [momentF_pos (d := d) (i := 0) (by norm_num; linarith)]
  have hM_eq : magnetisationSq d T = 1 - θ := by
    rw [magnetisationSq_def]; dsimp only [θ]; rw [criticalTemp_def]; field_simp
  rw [hM_eq]
  obtain ⟨H, hH_pos, hH_bd⟩ := subcritical_volterra_weighted_bound hd hα1 hα0 hT0 hTc hg
  let w : ℝ → ℝ := fun t => t ^ ρ * g t
  have hw_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ w t := fun t ht => mul_nonneg (Real.rpow_nonneg ht _)
    ((auxA_pos d hα1 hα0 t).le.trans (volterraSol_bounds (by linarith) hα1 hα0 hT0 hg ht).1)
  have hw_bd : ∀ t : ℝ, 0 ≤ t → w t ≤ H := fun t ht =>
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht (by linarith) hρ0.le)
      ((auxA_pos d hα1 hα0 t).le.trans
        (volterraSol_bounds (by linarith) hα1 hα0 hT0 hg ht).1)).trans (hH_bd t ht)
  have hg_bd : ∀ t : ℝ, 0 ≤ t → g t ≤ H * (1 + t) ^ (-ρ) := fun t ht => by
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
      le_div_iff₀' (Real.rpow_pos_of_pos (by linarith) ρ)]
    exact hH_bd t ht
  have hb_above : IsBoundedUnder (· ≤ ·) atTop w :=
    ⟨H, eventually_map.mpr ((eventually_ge_atTop 0).mono fun t ht => hw_bd t ht)⟩
  have hb_below : IsBoundedUnder (· ≥ ·) atTop w :=
    ⟨0, eventually_map.mpr ((eventually_ge_atTop 0).mono fun t ht => hw_nn t ht)⟩
  let S : ℝ := limsup w atTop
  let I : ℝ := liminf w atTop
  have hI_nn : 0 ≤ I := le_liminf_of_le hb_above.isCoboundedUnder_ge
    ((eventually_ge_atTop 0).mono fun t ht => hw_nn t ht)
  have hIS : I ≤ S := liminf_le_limsup hb_above hb_below
  have hS_nn : 0 ≤ S := hI_nn.trans hIS
  have hbounds : ∀ ε : ℝ, 0 < ε → ε < θ → ∀ ε' : ℝ, 0 < ε' →
      S ≤ LA + 3 * ε + (1 + ε) * (S + ε') * θ ∧
        (LA - ε) + max 0 (I - ε') * (θ - ε) ≤ I := fun ε hε0 hεθ ε' hε'0 => by
    have htail_auxF : Tendsto (fun R : ℝ => ∫ u in Set.Ioi R, auxF d u) atTop (𝓝 0) := by
      have hi := intervalIntegral_tendsto_integral_Ioi 0 hf0 tendsto_id
      refine (by simpa using (tendsto_const_nhds (x := ∫ u in Set.Ioi (0 : ℝ), auxF d u)).sub hi :
          Tendsto (fun R : ℝ => (∫ u in Set.Ioi (0 : ℝ), auxF d u) - ∫ u in (0 : ℝ)..R, auxF d u)
            atTop (𝓝 0)).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => ?_)
      rw [← Set.Ioc_union_Ioi_eq_Ioi hR]
      have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf0.mono_set Ioc_subset_Ioi_self) (hf0.mono_set (Ioi_subset_Ioi hR))
      rw [← intervalIntegral.integral_of_le hR] at hsplit; linarith
    have hc_pos : 0 < 2 * T * (2 ^ ρ * H + 1) := by positivity
    obtain ⟨R₁', hR₁'⟩ := eventually_atTop.mp
      ((by simpa only [mul_zero] using htail_auxF.const_mul (2 * T * (2 ^ ρ * H + 1)) :
        Tendsto (fun R : ℝ => 2 * T * (2 ^ ρ * H + 1) * ∫ u in Set.Ioi R, auxF d u)
          atTop (𝓝 0)).eventually (Iic_mem_nhds hε0))
    let R₁ : ℝ := max 1 R₁'
    have hR₁_1 : 1 ≤ R₁ := le_max_left 1 R₁'
    have hR₁ : ∀ R : ℝ, R₁ ≤ R →
        2 * T * (2 ^ ρ * H + 1) * ∫ u in Set.Ioi R, auxF d u ≤ ε :=
      fun R hR => hR₁' R ((le_max_right 1 R₁').trans hR)
    have hR₁_pos : 0 < R₁ := by linarith
    have hR₁_tail : 2 * T * 2 ^ ρ * H * ∫ u in Set.Ioi R₁, auxF d u ≤ ε := by
      have h1 := hR₁ R₁ le_rfl
      have hnn : 0 ≤ ∫ u in Set.Ioi R₁, auxF d u :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ => (auxF_pos d _).le
      nlinarith
    have hR₁_tail2 : 2 * T * ∫ u in Set.Ioi R₁, auxF d u ≤ ε := by
      have h1 := hR₁ R₁ le_rfl
      have hnn : 0 ≤ ∫ u in Set.Ioi R₁, auxF d u :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ => (auxF_pos d _).le
      nlinarith [show 0 ≤ 2 ^ ρ * H by positivity]
    have hrat : Tendsto (fun t : ℝ => (t / (t - R₁)) ^ ρ) atTop (𝓝 1) := by
      have hsub : Tendsto (fun t : ℝ => 1 - R₁ / t) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      have hdiv : Tendsto (fun t : ℝ => (1 - R₁ / t)⁻¹) atTop (𝓝 1) := by
        simpa using hsub.inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
      have hcomp : Tendsto (fun t : ℝ => ((1 - R₁ / t)⁻¹) ^ ρ) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.comp hdiv
      refine hcomp.congr' ((eventually_gt_atTop R₁).mono fun t ht => ?_)
      congr 1; field_simp [(by linarith : t ≠ 0), (by linarith : t - R₁ ≠ 0)]
    obtain ⟨T_rat, hT_rat⟩ := eventually_atTop.mp
      (hrat.eventually (Iic_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
    obtain ⟨T_A, hT_A⟩ := eventually_atTop.mp
      ((tendsto_auxA_rpow d hα1 hα0).eventually (Metric.closedBall_mem_nhds LA hε0))
    obtain ⟨T_tail, hT_tail⟩ := eventually_atTop.mp
      ((by simpa only [mul_zero] using
        (tendsto_subcritical_head_tail hd hρd (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * T * H) :
        Tendsto (fun t : ℝ => 2 * T * H * ((1 + t) ^ ρ * ∫ τ in (0 : ℝ)..((1 / 2 : ℝ) * t),
          auxF d (t - τ) * (1 + τ) ^ (-ρ))) atTop (𝓝 0)).eventually (Iic_mem_nhds hε0))
    obtain ⟨T_S, hT_S⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (by linarith : S < S + ε') hb_above)
    obtain ⟨T_I, hT_I⟩ := eventually_atTop.mp
      (eventually_lt_of_lt_liminf (by linarith : I - ε' < I) hb_below)
    let T₀ : ℝ := max (max (2 * R₁) T_rat) (max T_A (max T_tail (max T_S T_I + R₁)))
    have h_ev : ∀ᶠ t : ℝ in atTop,
        w t ≤ LA + 3 * ε + (1 + ε) * (S + ε') * θ ∧
          (LA - ε) + max 0 (I - ε') * (θ - ε) ≤ w t :=
      (eventually_ge_atTop T₀).mono fun t ht => by
        have ht_r : max T_A (max T_tail (max T_S T_I + R₁)) ≤ t := (le_max_right _ _).trans ht
        have ht_r2 : max T_tail (max T_S T_I + R₁) ≤ t := (le_max_right _ _).trans ht_r
        have h_si : max T_S T_I + R₁ ≤ t := (le_max_right _ _).trans ht_r2
        have ht2R : 2 * R₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
        have ht0 : 0 < t := by linarith
        have ht_rat : (t / (t - R₁)) ^ ρ ≤ 1 + ε :=
          hT_rat t (((le_max_right _ _).trans (le_max_left _ _)).trans ht)
        have ht_A : |t ^ ρ * auxA d α t - LA| ≤ ε := by
          simpa [Real.dist_eq, Metric.mem_closedBall] using hT_A t ((le_max_left _ _).trans ht_r)
        have ht_tail_raw := hT_tail t ((le_max_left _ _).trans ht_r2)
        have ht_S : ∀ u ∈ Set.Icc 0 R₁, w (t - u) ≤ S + ε' := fun u hu =>
          (hT_S (t - u) (by linarith [hu.2, le_max_left T_S T_I, h_si])).le
        have ht_I : ∀ u ∈ Set.Icc 0 R₁, I - ε' ≤ w (t - u) := fun u hu =>
          (hT_I (t - u) (by linarith [hu.2, le_max_right T_S T_I, h_si])).le
        have hi1 : IntervalIntegrable (fun τ => auxF d (t - τ) * g τ) volume 0 (t / 2) :=
          (((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
            (hg'.1.mono Set.Icc_subset_Ici_self))
            |>.intervalIntegrable_of_Icc (by linarith)
        have hi2 : IntervalIntegrable (fun τ => auxF d (t - τ) * g τ) volume (t / 2) t :=
          (((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
            (hg'.1.mono fun _ (hτ : _ ∈ Set.Icc (t / 2) t) =>
              Set.mem_Ici.mpr (by linarith [hτ.1])))
            |>.intervalIntegrable_of_Icc (by linarith)
        have hhead_le : 2 * T * (t ^ ρ * ∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * g τ) ≤ ε := by
          have hi_rhs : IntervalIntegrable (fun τ => H * (auxF d (t - τ) * (1 + τ) ^ (-ρ)))
              volume 0 (t / 2) :=
            ((((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
              ((by fun_prop : ContinuousOn (fun τ : ℝ => 1 + τ) _).rpow_const fun τ hτ =>
                Or.inl (by linarith [hτ.1])))
              |>.intervalIntegrable_of_Icc (by linarith)).const_mul H
          have hmono := intervalIntegral.integral_mono_on (by linarith) hi1 hi_rhs
            fun τ hτ => (mul_le_mul_of_nonneg_left (hg_bd τ hτ.1) (auxF_pos d _).le).trans_eq
              (by ring)
          rw [intervalIntegral.integral_const_mul] at hmono
          have hpow_le : t ^ ρ ≤ (1 + t) ^ ρ := Real.rpow_le_rpow ht0.le (by linarith) hρ0.le
          have hconv : t / 2 = (1 / 2 : ℝ) * t := by ring
          have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * (1 + τ) ^ (-ρ) :=
            intervalIntegral.integral_nonneg (by linarith : 0 ≤ t / 2) fun τ hτ =>
              mul_nonneg (auxF_pos d _).le (Real.rpow_nonneg (by linarith [hτ.1]) _)
          calc 2 * T * (t ^ ρ * ∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * g τ)
              ≤ 2 * T * (t ^ ρ * (H * ∫ τ in (0 : ℝ)..(t / 2),
                  auxF d (t - τ) * (1 + τ) ^ (-ρ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono
                  (Real.rpow_nonneg ht0.le _)) (by positivity)
            _ = 2 * T * H * (t ^ ρ * ∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * (1 + τ) ^ (-ρ)) :=
                by ring
            _ ≤ 2 * T * H * ((1 + t) ^ ρ * ∫ τ in (0 : ℝ)..((1 / 2 : ℝ) * t),
                  auxF d (t - τ) * (1 + τ) ^ (-ρ)) := by
                rw [← hconv]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hint_nn)
                  (by positivity)
            _ ≤ ε := ht_tail_raw
        have hhead_nn : 0 ≤ 2 * T * (t ^ ρ * ∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * g τ) :=
          mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht0.le _)
            (intervalIntegral.integral_nonneg (by linarith) fun τ hτ =>
              mul_nonneg (auxF_pos d _).le
                ((auxA_pos d hα1 hα0 τ).le.trans
                  (volterraSol_bounds (by linarith) hα1 hα0 hT0 hg hτ.1).1)))
        have hswap : t ^ ρ * ∫ τ in (t / 2)..t, auxF d (t - τ) * g τ =
            ∫ u in (0 : ℝ)..(t / 2), auxF d u * (t ^ ρ * g (t - u)) := by
          rw [← intervalIntegral.integral_const_mul]
          have hsub := intervalIntegral.integral_comp_sub_left
            (fun u => auxF d u * (t ^ ρ * g (t - u))) t (a := t / 2) (b := t)
          simp only [sub_self, sub_sub_cancel] at hsub
          rw [show t - t / 2 = t / 2 by ring] at hsub
          refine (intervalIntegral.integral_congr fun _ _ => by ring).trans hsub
        have hj1 : IntervalIntegrable (fun u => auxF d u * (t ^ ρ * g (t - u))) volume 0 R₁ :=
          ((continuous_auxF d).continuousOn.mul (continuousOn_const.mul (hg'.1.comp
            (by fun_prop : ContinuousOn (fun u : ℝ => t - u) _) fun u hu =>
              Set.mem_Ici.mpr (by linarith [hu.2]))))
            |>.intervalIntegrable_of_Icc hR₁_pos.le
        have hj2 :
            IntervalIntegrable (fun u => auxF d u * (t ^ ρ * g (t - u))) volume R₁ (t / 2) :=
          ((continuous_auxF d).continuousOn.mul (continuousOn_const.mul (hg'.1.comp
            (by fun_prop : ContinuousOn (fun u : ℝ => t - u) _) fun u hu =>
              Set.mem_Ici.mpr (by linarith [hu.2]))))
            |>.intervalIntegrable_of_Icc (by linarith)
        have hj_split := intervalIntegral.integral_add_adjacent_intervals hj1 hj2
        have hfactor : ∀ u ∈ Set.Icc 0 (t / 2),
            t ^ ρ * g (t - u) = (t / (t - u)) ^ ρ * w (t - u) := fun u hu => by
          have htu : 0 < t - u := by linarith [hu.2]
          dsimp only [w]; rw [Real.div_rpow ht0.le htu.le]
          field_simp [(Real.rpow_pos_of_pos htu ρ).ne']
        have hj2_le : 2 * T * ∫ u in R₁..(t / 2), auxF d u * (t ^ ρ * g (t - u)) ≤ ε := by
          have hmono := intervalIntegral.integral_mono_on (by linarith) hj2
            ((continuous_auxF d).intervalIntegrable R₁ (t / 2) |>.mul_const (2 ^ ρ * H))
            fun u hu => by
              rw [hfactor u ⟨hR₁_pos.le.trans hu.1, hu.2⟩]
              have htu : 0 < t - u := by linarith [hu.2]
              have hrat_le : (t / (t - u)) ^ ρ ≤ 2 ^ ρ :=
                Real.rpow_le_rpow (by positivity)
                  ((div_le_iff₀ htu).mpr (by linarith [hu.2])) hρ0.le
              have hw_le : w (t - u) ≤ H := hw_bd (t - u) htu.le
              exact mul_le_mul_of_nonneg_left (mul_le_mul hrat_le hw_le
                (hw_nn _ htu.le) (by positivity)) (auxF_pos d u).le
          rw [intervalIntegral.integral_mul_const] at hmono
          have hint_le : ∫ u in R₁..(t / 2), auxF d u ≤ ∫ u in Set.Ioi R₁, auxF d u := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_mono_set (hf0.mono_set (Ioi_subset_Ioi hR₁_pos.le))
              (ae_of_all _ fun _ => (auxF_pos d _).le) (ae_of_all _ fun _ hx => hx.1)
          exact (mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_right hint_le
            (by positivity))) (by positivity)).trans (by linarith)
        have hj2_nn : 0 ≤ 2 * T * ∫ u in R₁..(t / 2), auxF d u * (t ^ ρ * g (t - u)) :=
          mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun u hu =>
            mul_nonneg (auxF_pos d u).le (mul_nonneg (Real.rpow_nonneg ht0.le _)
              ((auxA_pos d hα1 hα0 _).le.trans
                (volterraSol_bounds (by linarith) hα1 hα0 hT0 hg (by linarith [hu.2])).1)))
        have hj1_le : 2 * T * ∫ u in (0 : ℝ)..R₁, auxF d u * (t ^ ρ * g (t - u)) ≤
            (1 + ε) * (S + ε') * θ := by
          have hmono := intervalIntegral.integral_mono_on hR₁_pos.le hj1
            ((continuous_auxF d).intervalIntegrable 0 R₁ |>.mul_const ((1 + ε) * (S + ε')))
            fun u hu => by
              rw [hfactor u ⟨hu.1, hu.2.trans (by linarith)⟩]
              have htu : 0 < t - u := by linarith [hu.2]
              have hrat_le : (t / (t - u)) ^ ρ ≤ (t / (t - R₁)) ^ ρ :=
                Real.rpow_le_rpow (by positivity)
                  (div_le_div_of_nonneg_left ht0.le (by linarith) (by linarith [hu.2])) hρ0.le
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hrat_le.trans ht_rat)
                (ht_S u hu) (hw_nn _ htu.le) (by positivity)) (auxF_pos d u).le
          rw [intervalIntegral.integral_mul_const] at hmono
          have hint_le : ∫ u in (0 : ℝ)..R₁, auxF d u ≤ momentF d 0 := by
            rw [intervalIntegral.integral_of_le hR₁_pos.le, hm0]
            exact setIntegral_mono_set hf0 (ae_of_all _ fun _ => (auxF_pos d _).le)
              (ae_of_all _ fun _ hx => hx.1)
          exact (mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_right hint_le
            (by positivity))) (by positivity)).trans_eq (by dsimp [θ]; ring)
        have hj1_ge : max 0 (I - ε') * (θ - ε) ≤
            2 * T * ∫ u in (0 : ℝ)..R₁, auxF d u * (t ^ ρ * g (t - u)) := by
          have hmono := intervalIntegral.integral_mono_on hR₁_pos.le
            ((continuous_auxF d).intervalIntegrable 0 R₁ |>.mul_const (max 0 (I - ε'))) hj1
            fun u hu => by
              rw [hfactor u ⟨hu.1, hu.2.trans (by linarith)⟩]
              have htu : 0 < t - u := by linarith [hu.2]
              have hrat_ge : 1 ≤ (t / (t - u)) ^ ρ :=
                Real.one_le_rpow ((one_le_div htu).mpr (by linarith [hu.1])) hρ0.le
              have hw_ge : max 0 (I - ε') ≤ w (t - u) :=
                max_le (hw_nn _ htu.le) (ht_I u hu)
              exact mul_le_mul_of_nonneg_left ((mul_le_mul hrat_ge hw_ge
                (le_max_left 0 _) (by positivity)).trans_eq' (one_mul _)) (auxF_pos d u).le
          rw [intervalIntegral.integral_mul_const] at hmono
          have hint_ge : θ - ε ≤ 2 * T * ∫ u in (0 : ℝ)..R₁, auxF d u := by
            have hsplit0 := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hf0.mono_set Ioc_subset_Ioi_self) (hf0.mono_set (Ioi_subset_Ioi hR₁_pos.le))
            rw [Set.Ioc_union_Ioi_eq_Ioi hR₁_pos.le, ← intervalIntegral.integral_of_le hR₁_pos.le,
              ← hm0] at hsplit0
            dsimp only [θ]; rw [hsplit0, mul_add]; linarith
          calc max 0 (I - ε') * (θ - ε)
              ≤ max 0 (I - ε') * (2 * T * ∫ u in (0 : ℝ)..R₁, auxF d u) :=
                mul_le_mul_of_nonneg_left hint_ge (le_max_left 0 _)
            _ = 2 * T * ((∫ u in (0 : ℝ)..R₁, auxF d u) * max 0 (I - ε')) := by ring
            _ ≤ 2 * T * ∫ u in (0 : ℝ)..R₁, auxF d u * (t ^ ρ * g (t - u)) :=
                mul_le_mul_of_nonneg_left hmono (by positivity)
        have hvol_w : w t = t ^ ρ * auxA d α t +
            2 * T * (t ^ ρ * ∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * g τ) +
            2 * T * (∫ u in (0 : ℝ)..R₁, auxF d u * (t ^ ρ * g (t - u))) +
            2 * T * (∫ u in R₁..(t / 2), auxF d u * (t ^ ρ * g (t - u))) := by
          dsimp only [w]
          rw [hg'.2 t ht0.le, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          calc t ^ ρ * (auxA d α t + 2 * T * ((∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * g τ) +
                  ∫ τ in (t / 2)..t, auxF d (t - τ) * g τ))
              = t ^ ρ * auxA d α t +
                  2 * T * (t ^ ρ * ∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * g τ) +
                  2 * T * (t ^ ρ * ∫ τ in (t / 2)..t, auxF d (t - τ) * g τ) := by ring
            _ = t ^ ρ * auxA d α t +
                  2 * T * (t ^ ρ * ∫ τ in (0 : ℝ)..(t / 2), auxF d (t - τ) * g τ) +
                  2 * T * (∫ u in (0 : ℝ)..R₁, auxF d u * (t ^ ρ * g (t - u))) +
                  2 * T * (∫ u in R₁..(t / 2), auxF d u * (t ^ ρ * g (t - u))) := by
                rw [hswap, ← hj_split]; ring
        rw [abs_le] at ht_A
        refine ⟨?_, ?_⟩
        · linarith only [hvol_w, ht_A.2, hhead_le, hj1_le, hj2_le]
        · linarith only [hvol_w, ht_A.1, hhead_nn, hj1_ge, hj2_nn]
    exact ⟨limsup_le_of_le hb_below.isCoboundedUnder_le (h_ev.mono fun _ h => h.1),
      le_liminf_of_le hb_above.isCoboundedUnder_ge (h_ev.mono fun _ h => h.2)⟩
  have hS_le : S ≤ LA + θ * S := by
    by_contra! hlt
    let Δ : ℝ := S - (LA + θ * S)
    let ε' : ℝ := Δ / (4 * θ)
    let ε : ℝ := min (θ / 2) (Δ / (4 * (3 + (S + ε') * θ)))
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hεθ : ε < θ := (min_le_left _ _).trans_lt (by linarith)
    have h1 := (hbounds ε hε0 hεθ ε' (by positivity)).1
    have h2 : ε * (3 + (S + ε') * θ) ≤ Δ / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring)
    have h3 : ε' * θ = Δ / 4 := by dsimp [ε']; field_simp [hθ_pos.ne']
    linarith
  have hI_ge : LA + θ * I ≤ I := by
    by_contra! hlt
    let Δ : ℝ := LA + θ * I - I
    let ε' : ℝ := Δ / (4 * θ)
    let ε : ℝ := min (θ / 2) (Δ / (4 * (1 + I)))
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hεθ : ε < θ := (min_le_left _ _).trans_lt (by linarith)
    have h1 := (hbounds ε hε0 hεθ ε' (by positivity)).2
    have hmax : (I - ε') * (θ - ε) ≤ max 0 (I - ε') * (θ - ε) :=
      mul_le_mul_of_nonneg_right (le_max_right 0 _) (by linarith)
    have h2 : ε * (1 + I) ≤ Δ / 4 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring)
    have h3 : ε' * θ = Δ / 4 := by dsimp [ε']; field_simp [hθ_pos.ne']
    nlinarith
  have hS_lim : S ≤ LA / (1 - θ) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hI_lim : LA / (1 - θ) ≤ I := (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact tendsto_of_le_liminf_of_limsup_le hI_lim hS_lim hb_above hb_below

/-- Exact relation between the subcritical power-law amplitude and the algebraic amplitude
$a_\alpha / (M^2 \Gamma(1 - (d+\alpha)/2))$ whenever $1 - (d+\alpha)/2 \notin \mathbb{Z}_{\le 0}$
(correcting eq. (A.14)'s printed $\Gamma(1 + (d+\alpha)/2)$). -/
theorem subcriticalAmp_eq_algebraicAmpA_div_gamma {d α T : ℝ}
    (hgam : ∀ m : ℕ, 1 - (d + α) / 2 ≠ -(m : ℝ)) :
    ((8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) * Real.Gamma ((2 + α) / 2)) /
        magnetisationSq d T =
      algebraicAmpA d α / (magnetisationSq d T * Real.Gamma (1 - (d + α) / 2)) := by
  by_cases hM : magnetisationSq d T = 0
  · simp [hM]
  · have hG : Real.Gamma (1 - (d + α) / 2) ≠ 0 :=
      mt (Real.Gamma_eq_zero_iff (1 - (d + α) / 2)).mp (not_exists.mpr hgam)
    rw [algebraicAmpA_def]
    rw [show 1 - (d + α) / 2 = (2 - (d + α)) / 2 by ring] at hG
    field_simp [hM, hG]

end SubcriticalPointwiseAsymptotics

end Papers.arxiv_2305_18155

end
