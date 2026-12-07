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

public import Papers.arxiv_2305_18155.SubcriticalAsymptotics
import Mathlib.Analysis.PSeries

/-!
# Renewal Applications, Table A2 & Subcritical Laplace (`arXiv:2305.18155v2`)

Formalization of Appendix Parts 5–6 exponent properties, renewal limits, and subcritical small-`p`
Laplace asymptotics of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Table A2 properties of `digammaExp` (`digammaExp_le_criticalTemp_nonpos`,
   `digammaExp_tc_transition_low_mid`, `digammaExp_tc_transition_mid_high`,
   `continuous_digammaExp_criticalTemp`, `one_add_digammaExp_tc_pos`).
2. Pointwise supercritical exponential growth `tendsto_exp_neg_mul_volterra_atTop` (`eq. (A.9)`)
   and critical high-dimensional constant limit `tendsto_volterra_tc_high_dim` (`eq. (A.12)`)
   via `renewal_limit_of_volterra`.
3. Subcritical small-`p` Laplace asymptotics `tendsto_laplace_volterra_below_tc_low`,
   `tendsto_laplace_volterra_below_tc_mid`, and `tendsto_laplace_volterra_below_tc_high`
   (`eq. (A.13)`), together with `tendsto_volterra_below_tc` and
   `subcriticalAmp_eq_algebraicAmpA_div_gamma` imported from `SubcriticalAsymptotics`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section TableA2Exponents

/-- Non-positivity of the Table A2 exponent $\digamma(d, \alpha, T) \le 0$ for $T \le T_c(d)$,
$d > 2$, and $-1 < \alpha < 0$. -/
theorem digammaExp_le_criticalTemp_nonpos {d α T : ℝ} (hd : 2 < d) (hα1 : -1 < α)
    (hα0 : α < 0) (hT : T ≤ criticalTemp d) : digammaExp d α T ≤ 0 := by
  rcases lt_or_eq_of_le hT with hlt | rfl
  · rw [digammaExp_below_tc hlt]; linarith [hd, hα1]
  · by_cases h1 : d < 2 - α
    · rw [digammaExp_tc_low_dim h1]; linarith [hα1]
    · by_cases h2 : d < 4
      · rw [digammaExp_tc_mid_dim (not_lt.mp h1) h2]; linarith [h2]
      · rw [digammaExp_tc_high_dim hα1 (not_lt.mp h2)]

/-- Matching of the critical Table A2 exponent across the boundary $d = 2 - \alpha$. -/
theorem digammaExp_tc_transition_low_mid {α : ℝ} (hα : -1 < α) :
    digammaExp (2 - α) α (criticalTemp (2 - α)) = -1 - α / 2 ∧
      digammaExp (2 - α) α (criticalTemp (2 - α)) = (2 - α) / 2 - 2 := by
  have hlt : 2 - α < 4 := by linarith
  rw [digammaExp_tc_mid_dim le_rfl hlt]
  exact ⟨by ring, rfl⟩

/-- Matching of the critical Table A2 exponent across the upper critical dimension $d = 4$. -/
theorem digammaExp_tc_transition_mid_high {α : ℝ} (hα : -1 < α) :
    digammaExp 4 α (criticalTemp 4) = 4 / 2 - 2 ∧ digammaExp 4 α (criticalTemp 4) = 0 := by
  rw [digammaExp_tc_high_dim hα le_rfl]
  exact ⟨by norm_num, rfl⟩

/-- Continuity of the critical exponent $d \mapsto \digamma(d, \alpha, T_c(d))$ across all
dimensional regimes for $\alpha > -1$ (Table A2). -/
theorem continuous_digammaExp_criticalTemp {α : ℝ} (hα : -1 < α) :
    Continuous (fun d : ℝ => digammaExp d α (criticalTemp d)) := by
  have heq : (fun d : ℝ => digammaExp d α (criticalTemp d)) =
      fun d : ℝ => max (-1 - α / 2) (min (d / 2 - 2) 0) := by
    ext d
    by_cases h1 : d < 2 - α
    · rw [digammaExp_tc_low_dim h1]
      have hmin : min (d / 2 - 2) 0 ≤ -1 - α / 2 := (min_le_left _ _).trans (by linarith)
      exact (max_eq_left hmin).symm
    · by_cases h2 : d < 4
      · rw [digammaExp_tc_mid_dim (not_lt.mp h1) h2]
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rw [digammaExp_tc_high_dim hα (not_lt.mp h2)]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [heq]
  exact continuous_const.max (((continuous_id.div_const 2).sub continuous_const).min
    continuous_const)

/-- Strict positivity $1 + \digamma(d, \alpha, T_c(d)) > 0$ for $d > 2$ and $-1 < \alpha < 0$. -/
theorem one_add_digammaExp_tc_pos {d α : ℝ} (hd : 2 < d) (hα1 : -1 < α) (hα0 : α < 0) :
    0 < 1 + digammaExp d α (criticalTemp d) := by
  by_cases h1 : d < 2 - α
  · rw [digammaExp_tc_low_dim h1]; linarith only [hα0]
  · by_cases h2 : d < 4
    · rw [digammaExp_tc_mid_dim (not_lt.mp h1) h2]; linarith [hd]
    · rw [digammaExp_tc_high_dim hα1 (not_lt.mp h2)]; norm_num

end TableA2Exponents

section RenewalApplications

private lemma integrableOn_mul_exp_neg_mul_Ioi' {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-r * t)) (Set.Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 (half_pos hr)).const_mul (2 / r)).mono'
    ((by fun_prop : Continuous fun t : ℝ => t * Real.exp (-r * t)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
  have hexp : r / 2 * t ≤ Real.exp (r / 2 * t) := by linarith [Real.add_one_le_exp (r / 2 * t)]
  have hle : t ≤ (2 / r) * Real.exp (r / 2 * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]; nlinarith
  calc t * Real.exp (-r * t)
      ≤ ((2 / r) * Real.exp (r / 2 * t)) * Real.exp (-r * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = (2 / r) * Real.exp (-(r / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Pointwise exponential growth asymptotic $e^{-p_0 t} g(t) \to
-\bar{A}(p_0) / (2 T \bar{f}'(p_0))$ as $t \to +\infty$ for $d > 2$ and $T > T_c(d)$
(eq. (A.9)). -/
theorem tendsto_exp_neg_mul_volterra_atTop {d α T p₀ : ℝ} {g : ℝ → ℝ} (hd : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hT : criticalTemp d < T) (hg : IsVolterraSol d α T g)
    (hp₀ : 0 < p₀)
    (hp₀_pole : 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p₀ = 0) :
    Tendsto (fun t : ℝ => Real.exp (-p₀ * t) * g t) atTop
      (𝓝 (-LaplaceTransform.realLaplaceTransform (auxA d α) p₀ /
        (2 * T * deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p₀))) := by
  have hT_pos : 0 < T := (criticalTemp_pos hd).trans hT
  have hg' := (isVolterraSol_def d α T g).mp hg
  let h : ℝ → ℝ := fun t => Real.exp (-p₀ * t) * g t
  let a : ℝ → ℝ := fun t => Real.exp (-p₀ * t) * auxA d α t
  let k : ℝ → ℝ := fun u => 2 * T * Real.exp (-p₀ * u) * auxF d u
  let M : ℕ → ℝ := fun m => 2 * T * Real.exp (-p₀ * (m : ℝ))
  have h_cont : ContinuousOn h (Set.Ici 0) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-p₀ * t)).continuousOn.mul hg'.1
  have ha_cont : Continuous a :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-p₀ * t)).mul (continuous_auxA d hα1)
  have hk_cont : Continuous k :=
    (continuous_const.mul (by fun_prop : Continuous fun u : ℝ => Real.exp (-p₀ * u))).mul
      (continuous_auxF d)
  have hh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := fun t ht => mul_nonneg (Real.exp_pos _).le
    ((auxA_pos d hα1 hα0 t).le.trans (volterraSol_bounds (by linarith) hα1 hα0 hT_pos.le hg ht).1)
  have ha_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ a t :=
    fun t _ => mul_nonneg (Real.exp_pos _).le (auxA_pos d hα1 hα0 t).le
  have hk_pos : ∀ u : ℝ, 0 ≤ u → 0 < k u :=
    fun u _ => mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (auxF_pos d u)
  have hvol : ∀ t : ℝ, 0 ≤ t → h t = a t + ∫ τ in (0 : ℝ)..t, k (t - τ) * h τ := fun t ht => by
    dsimp only [h, a, k]
    rw [hg'.2 t ht, mul_add, ← intervalIntegral.integral_const_mul]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ => by
      have hexp : Real.exp (-p₀ * t) = Real.exp (-p₀ * (t - τ)) * Real.exp (-p₀ * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (2 * T * auxF d (t - τ) * g τ) * hexp
  have hk_int : IntegrableOn k (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_auxF (d := d) (by linarith) hp₀).const_mul (2 * T))
      (fun u _ => by dsimp only [k]; ring) measurableSet_Ioi
  have hk_one : ∫ u in Set.Ioi (0 : ℝ), k u = 1 := by
    have heq : ∫ u in Set.Ioi (0 : ℝ), k u =
        2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p₀ := by
      rw [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by dsimp only [k]; ring
    linarith
  have ha_int : IntegrableOn a (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_auxA (by linarith) hα1 hα0 hp₀
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -p₀ < 0)))
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ha_nn t ht)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
    exact mul_le_of_le_one_right (Real.exp_pos _).le (auxA_le_one (by linarith) hα1 hα0 ht)
  have hk1_int : IntegrableOn (fun u : ℝ => u * k u) (Set.Ioi 0) := by
    refine ((integrableOn_mul_exp_neg_mul_Ioi' hp₀).const_mul (2 * T)).mono'
      ((continuous_id.mul hk_cont).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_)
    dsimp only [k]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hu (mul_pos (mul_pos (by positivity)
      (Real.exp_pos _)) (auxF_pos d u)))]
    calc u * (2 * T * Real.exp (-p₀ * u) * auxF d u)
        = 2 * T * (u * Real.exp (-p₀ * u) * auxF d u) := by ring
      _ ≤ 2 * T * (u * Real.exp (-p₀ * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
            (mul_nonneg hu.le (Real.exp_pos _).le) (auxF_le_one (by linarith) hu.le))
            (by positivity)
  have hM_bd : ∀ m : ℕ, ∀ u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), k u ≤ M m := fun m u hu => by
    dsimp only [k, M]
    have hu0 : 0 ≤ u := (Nat.cast_nonneg m).trans hu.1
    calc 2 * T * Real.exp (-p₀ * u) * auxF d u
        ≤ 2 * T * Real.exp (-p₀ * u) :=
          mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.exp_pos _).le)
            (auxF_le_one (by linarith) hu0)
      _ ≤ 2 * T * Real.exp (-p₀ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.1])) (by positivity)
  have hM_sum : Summable M := by
    have hs : Summable (fun m : ℕ => 2 * T * (Real.exp (-p₀)) ^ m) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (2 * T)
    exact hs.congr fun m => by dsimp only [M]; rw [← Real.exp_nat_mul]; ring_nf
  have hren := renewal_limit_of_volterra h_cont ha_cont hk_cont hh_nn ha_nn hk_pos hvol hk_one
    hk_int ha_int ha_lim hk1_int hM_bd hM_sum
  have ha_eq :
      ∫ τ in Set.Ioi (0 : ℝ), a τ = LaplaceTransform.realLaplaceTransform (auxA d α) p₀ :=
    (LaplaceTransform.realLaplaceTransform_def (auxA d α) p₀).symm
  have hk1_eq : ∫ u in Set.Ioi (0 : ℝ), u * k u =
      -(2 * T * deriv (LaplaceTransform.realLaplaceTransform (auxF d)) p₀) := by
    rw [(hasDerivAt_realLaplaceTransform_auxF hd hp₀).deriv, mul_neg, neg_neg,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by dsimp only [k]; ring
  rw [ha_eq, hk1_eq, div_neg, ← neg_div] at hren
  exact hren

/-- Pointwise constant asymptotic $g(t) \to \mathscr{A}_0 / (2 T_c(d) A_1)$ as $t \to +\infty$
at the critical point $T = T_c(d)$ for $d > 4$ (eq. (A.12)). -/
theorem tendsto_volterra_tc_high_dim {d α : ℝ} {g : ℝ → ℝ} (hd : 4 < d) (hα1 : -1 < α)
    (hα0 : α < 0) (hg : IsVolterraSol d α (criticalTemp d) g) :
    Tendsto g atTop (𝓝 (momentA d α 0 / (2 * criticalTemp d * momentF d 1))) := by
  have hTc_pos := criticalTemp_pos (by linarith : 2 < d)
  have hg' := (isVolterraSol_def d α (criticalTemp d) g).mp hg
  obtain ⟨C, hC_pos, hF_bd⟩ := auxF_bound (by linarith : 0 ≤ d)
  obtain ⟨CA, _, hA_bd⟩ := auxA_bound (by linarith : 1 ≤ d) hα1 hα0
  let k : ℝ → ℝ := fun u => 2 * criticalTemp d * auxF d u
  let M : ℕ → ℝ := fun m => 2 * criticalTemp d * C * ((m : ℝ) + 1) ^ (-d / 2)
  have hh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht =>
    (auxA_pos d hα1 hα0 t).le.trans (volterraSol_bounds (by linarith) hα1 hα0 hTc_pos.le hg ht).1
  have hf0_int : IntegrableOn (auxF d) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)
  have hk_int : IntegrableOn k (Set.Ioi 0) :=
    hf0_int.const_mul (2 * criticalTemp d)
  have hk_one : ∫ u in Set.Ioi (0 : ℝ), k u = 1 := by
    have hf0 : momentF d 0 = ∫ u in Set.Ioi (0 : ℝ), auxF d u := by rw [momentF_def]; simp
    dsimp only [k]; rw [integral_const_mul, ← hf0, criticalTemp_def]
    field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
  have ha_int : IntegrableOn (auxA d α) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxA (d := d) (i := 0) hα1 hα0 (by norm_num; linarith)
  have ha_lim : Tendsto (auxA d α) atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < (d + α) / 2)).comp hadd).const_mul CA)
      ((eventually_ge_atTop 0).mono fun t _ => (auxA_pos d hα1 hα0 t).le)
      ((eventually_ge_atTop 0).mono fun t ht => by
        rw [show -((d + α) / 2) = -(d + α) / 2 by ring]; exact hA_bd t ht)
  have hf1_int : IntegrableOn (fun u : ℝ => u * auxF d u) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxF (d := d) (i := 1) (by norm_num; linarith)
  have hk1_int : IntegrableOn (fun u : ℝ => u * k u) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hf1_int.const_mul (2 * criticalTemp d))
      (fun u _ => by dsimp only [k]; ring) measurableSet_Ioi
  have hM_bd : ∀ m : ℕ, ∀ u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), k u ≤ M m := fun m u hu => by
    dsimp only [k, M]
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (1 + u) ^ (-d / 2) ≤ ((m : ℝ) + 1) ^ (-d / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.1]) (by linarith)
    calc 2 * criticalTemp d * auxF d u
        ≤ 2 * criticalTemp d * (C * (1 + u) ^ (-d / 2)) :=
          mul_le_mul_of_nonneg_left (hF_bd u (hm0.trans hu.1)) (by positivity)
      _ ≤ 2 * criticalTemp d * (C * ((m : ℝ) + 1) ^ (-d / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC_pos.le) (by positivity)
      _ = 2 * criticalTemp d * C * ((m : ℝ) + 1) ^ (-d / 2) := by ring
  have hM_sum : Summable M := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-d / 2)) :=
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < d / 2)).congr fun n => by
        rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg n), neg_div]
    have hshift : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-d / 2)) :=
      ((summable_nat_add_iff 1).mpr hp).congr fun m => by push_cast; rfl
    exact hshift.mul_left (2 * criticalTemp d * C)
  have hk_cont : Continuous k := continuous_const.mul (continuous_auxF d)
  have hren := renewal_limit_of_volterra hg'.1 (continuous_auxA d hα1)
    hk_cont hh_nn (fun t _ => (auxA_pos d hα1 hα0 t).le)
    (fun u _ => mul_pos (by positivity) (auxF_pos d u))
    (fun t ht => by
      dsimp only [k]
      rw [hg'.2 t ht, ← intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring)
    hk_one hk_int ha_int ha_lim hk1_int hM_bd hM_sum
  have ha_eq : ∫ τ in Set.Ioi (0 : ℝ), auxA d α τ = momentA d α 0 := by
    rw [momentA_def]; simp
  have hk1_eq : ∫ u in Set.Ioi (0 : ℝ), u * k u = 2 * criticalTemp d * momentF d 1 := by
    rw [momentF_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by
      dsimp only [k]; rw [pow_one]; ring
  change Tendsto g atTop (𝓝 ((∫ τ in Set.Ioi (0 : ℝ), auxA d α τ) /
    ∫ u in Set.Ioi (0 : ℝ), u * k u)) at hren
  rwa [ha_eq, hk1_eq] at hren

end RenewalApplications

section SubcriticalLaplaceAsymptotics

private lemma tendsto_subcritical_denom {d T : ℝ} (hd : 2 < d) :
    Tendsto (fun p : ℝ => 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p)
      (𝓝[>] 0) (𝓝 (magnetisationSq d T)) := by
  have hTc_pos := criticalTemp_pos hd
  have hm0 : 2 * T * momentF d 0 = T / criticalTemp d := by
    rw [criticalTemp_def]
    field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
  rw [magnetisationSq_def, ← hm0]
  exact tendsto_const_nhds.sub
    ((tendsto_realLaplaceTransform_auxF_nhdsGT_zero hd).const_mul (2 * T))

private lemma momentF_zero_sub_laplace_le {d₁ d₂ p : ℝ} (hd₁ : 2 < d₁) (hdd : d₁ ≤ d₂)
    (hp : 0 < p) :
    momentF d₂ 0 - LaplaceTransform.realLaplaceTransform (auxF d₂) p ≤
      momentF d₁ 0 - LaplaceTransform.realLaplaceTransform (auxF d₁) p := by
  have hf0 (d : ℝ) (hd : 2 < d) : IntegrableOn (auxF d) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)
  have hi (d : ℝ) (hd : 2 < d) :
      IntegrableOn (fun t => (1 - Real.exp (-p * t)) * auxF d t) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((hf0 d hd).sub (integrableOn_exp_neg_mul_auxF (by linarith) hp))
      (fun _ _ => by dsimp; ring) measurableSet_Ioi
  have heq (d : ℝ) (hd : 2 < d) :
      momentF d 0 - LaplaceTransform.realLaplaceTransform (auxF d) p =
        ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-p * t)) * auxF d t := by
    rw [momentF_def, LaplaceTransform.realLaplaceTransform_def,
      show (∫ t in Set.Ioi (0 : ℝ), (t : ℝ) ^ 0 * auxF d t) = ∫ t in Set.Ioi 0, auxF d t by simp,
      ← integral_sub (hf0 d hd) (integrableOn_exp_neg_mul_auxF (by linarith) hp)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  rw [heq d₂ (hd₁.trans_le hdd), heq d₁ hd₁]
  refine setIntegral_mono_on (hi d₂ (hd₁.trans_le hdd)) (hi d₁ hd₁) measurableSet_Ioi
    fun t (ht : 0 < t) => ?_
  have hexp : 0 ≤ 1 - Real.exp (-p * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hf_le : auxF d₂ t ≤ auxF d₁ t := by
    have h0 : 0 < Real.exp (-4 * t) * Real.besselI 0 (4 * t) :=
      mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)
    have h1 : Real.exp (-4 * t) * Real.besselI 0 (4 * t) ≤ 1 := by
      simpa [auxF_def] using auxF_le_one zero_le_one ht.le
    rw [auxF_def, auxF_def]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1 hdd
  exact mul_le_mul_of_nonneg_left hf_le hexp

private lemma tendsto_momentF_sub_laplace_div_rpow {d s : ℝ} (hd : 2 < d) (hs0 : 0 < s)
    (hsd : s < d / 2 - 1) (hs1 : s < 1) :
    Tendsto (fun p : ℝ =>
        (momentF d 0 - LaplaceTransform.realLaplaceTransform (auxF d) p) / p ^ s)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hd4 : d < 4
  · have hlim : Tendsto (fun p : ℝ =>
        -((LaplaceTransform.realLaplaceTransform (auxF d) p - momentF d 0) / p ^ (d / 2 - 1)) *
          p ^ (d / 2 - 1 - s)) (𝓝[>] 0) (𝓝 (-algebraicAmpF d * 0)) := by
      refine (tendsto_laplace_auxF_sub_momentF_mid hd hd4).neg.mul ?_
      exact ((Continuous.rpow_const continuous_id fun _ =>
        Or.inr (by linarith : 0 ≤ d / 2 - 1 - s)).tendsto' 0 0
        (Real.zero_rpow (by linarith))).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    have hpow : p ^ (d / 2 - 1 - s) / p ^ (d / 2 - 1) = (p ^ s)⁻¹ := by
      rw [← Real.rpow_sub hp, ← Real.rpow_neg hp.le]; congr 1; ring
    rw [neg_mul, div_mul_eq_mul_div, mul_div_assoc, hpow, ← neg_mul, neg_sub, ← div_eq_mul_inv]
  · have hd4' : 4 ≤ d := not_lt.mp hd4
    let d' : ℝ := s + 3
    have hd'2 : 2 < d' := by dsimp [d']; linarith
    have hd'4 : d' < 4 := by dsimp [d']; linarith
    have hd'd : d' ≤ d := by dsimp [d']; linarith
    have hpow_pos : 0 < d' / 2 - 1 - s := by dsimp [d']; linarith
    have hup : Tendsto (fun p : ℝ =>
        (momentF d' 0 - LaplaceTransform.realLaplaceTransform (auxF d') p) / p ^ s)
        (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun p : ℝ =>
          -((LaplaceTransform.realLaplaceTransform (auxF d') p - momentF d' 0) /
            p ^ (d' / 2 - 1)) * p ^ (d' / 2 - 1 - s))
          (𝓝[>] 0) (𝓝 (-algebraicAmpF d' * 0)) := by
        refine (tendsto_laplace_auxF_sub_momentF_mid hd'2 hd'4).neg.mul ?_
        exact ((Continuous.rpow_const continuous_id fun _ =>
          Or.inr hpow_pos.le).tendsto' 0 0 (Real.zero_rpow hpow_pos.ne')).mono_left
          nhdsWithin_le_nhds
      rw [mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      have hpow : p ^ (d' / 2 - 1 - s) / p ^ (d' / 2 - 1) = (p ^ s)⁻¹ := by
        rw [← Real.rpow_sub hp, ← Real.rpow_neg hp.le]; congr 1; ring
      rw [neg_mul, div_mul_eq_mul_div, mul_div_assoc, hpow, ← neg_mul, neg_sub, ← div_eq_mul_inv]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    · exact div_nonneg (sub_nonneg.mpr (realLaplaceTransform_auxF_lt_momentF hd hp).le)
        (Real.rpow_nonneg hp.le _)
    · exact div_le_div_of_nonneg_right (momentF_zero_sub_laplace_le hd'2 hd'd hp)
        (Real.rpow_nonneg hp.le _)

/-- Subcritical small-$p$ Laplace asymptotic for $2 < d < 2 - \alpha$ (eq. (A.13)). -/
theorem tendsto_laplace_volterra_below_tc_low {d α T : ℝ} {g : ℝ → ℝ} (hd2 : 2 < d)
    (hd_hi : d < 2 - α) (hα1 : -1 < α) (hα0 : α < 0) (hT0 : 0 ≤ T) (hTc : T < criticalTemp d)
    (hg : IsVolterraSol d α T g) :
    Tendsto (fun p : ℝ => LaplaceTransform.realLaplaceTransform g p / p ^ ((d + α) / 2 - 1))
      (𝓝[>] 0) (𝓝 (algebraicAmpA d α / magnetisationSq d T)) := by
  have hM_pos := magnetisationSq_pos hd2 hTc
  refine ((tendsto_laplace_auxA_low hd2 hd_hi hα1 hα0).div (tendsto_subcritical_denom hd2)
    hM_pos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  dsimp only [Pi.div_apply]
  rw [realLaplaceTransform_volterra_of_le_criticalTemp hd2 hα1 hα0 hT0 hTc.le hg hp]
  ring

/-- Subcritical small-$p$ Laplace asymptotic for $2 - \alpha < d < 4 - \alpha$ (eq. (A.13)). -/
theorem tendsto_laplace_volterra_below_tc_mid {d α T : ℝ} {g : ℝ → ℝ} (hd_lo : 2 - α < d)
    (hd_hi : d < 4 - α) (hα1 : -1 < α) (hα0 : α < 0) (hT0 : 0 ≤ T) (hTc : T < criticalTemp d)
    (hg : IsVolterraSol d α T g) :
    Tendsto (fun p : ℝ =>
        (LaplaceTransform.realLaplaceTransform g p - momentA d α 0 / magnetisationSq d T) /
          p ^ ((d + α) / 2 - 1))
      (𝓝[>] 0) (𝓝 (algebraicAmpA d α / magnetisationSq d T)) := by
  have hd2 : 2 < d := by linarith
  have hM_pos := magnetisationSq_pos hd2 hTc
  have hTc_pos := criticalTemp_pos hd2
  let M2 : ℝ := magnetisationSq d T
  have hM2_ne : M2 ≠ 0 := hM_pos.ne'
  have hm0 : 2 * T * momentF d 0 = 1 - M2 := by
    dsimp only [M2]; rw [magnetisationSq_def, criticalTemp_def]
    field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']; ring
  have hnum : Tendsto (fun p : ℝ =>
      ((LaplaceTransform.realLaplaceTransform (auxA d α) p - momentA d α 0) /
          p ^ ((d + α) / 2 - 1)) * M2 -
        2 * T * momentA d α 0 *
          ((momentF d 0 - LaplaceTransform.realLaplaceTransform (auxF d) p) /
            p ^ ((d + α) / 2 - 1)))
      (𝓝[>] 0) (𝓝 (algebraicAmpA d α * M2 - 2 * T * momentA d α 0 * 0)) :=
    ((tendsto_laplace_auxA_sub_momentA_mid hd_lo hd_hi hα1 hα0).mul_const M2).sub
      ((tendsto_momentF_sub_laplace_div_rpow hd2 (by linarith) (by linarith)
        (by linarith)).const_mul (2 * T * momentA d α 0))
  rw [mul_zero, sub_zero] at hnum
  have hdiv : Tendsto (fun p : ℝ =>
      (((LaplaceTransform.realLaplaceTransform (auxA d α) p - momentA d α 0) /
          p ^ ((d + α) / 2 - 1)) * M2 -
        2 * T * momentA d α 0 *
          ((momentF d 0 - LaplaceTransform.realLaplaceTransform (auxF d) p) /
            p ^ ((d + α) / 2 - 1))) /
        ((1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p) * M2))
      (𝓝[>] 0) (𝓝 ((algebraicAmpA d α * M2) / (M2 * M2))) :=
    hnum.div ((tendsto_subcritical_denom hd2).mul_const M2) (mul_ne_zero hM2_ne hM2_ne)
  rw [show (algebraicAmpA d α * M2) / (M2 * M2) = algebraicAmpA d α / M2 by
    field_simp [hM2_ne]] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [realLaplaceTransform_volterra_of_le_criticalTemp hd2 hα1 hα0 hT0 hTc.le hg hp]
  have hp_ne : p ^ ((d + α) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hden : 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p ≠ 0 := by
    have := mul_lt_mul_of_pos_left (realLaplaceTransform_auxF_lt_momentF hd2 hp)
      (mul_pos two_pos hTc_pos)
    have h1 : 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p < 1 := by
      have : 2 * criticalTemp d * momentF d 0 = 1 := by
        rw [criticalTemp_def]
        field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
      nlinarith [(setIntegral_nonneg measurableSet_Ioi fun t _ =>
        mul_nonneg (Real.exp_pos _).le (auxF_pos d t).le :
        0 ≤ LaplaceTransform.realLaplaceTransform (auxF d) p)]
    linarith
  change _ = (_ - momentA d α 0 / M2) / _
  field_simp [hden, hM2_ne, hp_ne]
  linear_combination -momentA d α 0 * hm0

/-- Subcritical small-$p$ Laplace asymptotic for $d > 4 - \alpha$ (eq. (A.13)). -/
theorem tendsto_laplace_volterra_below_tc_high {d α T : ℝ} {g : ℝ → ℝ} (hd : 4 - α < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hT0 : 0 ≤ T) (hTc : T < criticalTemp d)
    (hg : IsVolterraSol d α T g) :
    Tendsto (fun p : ℝ =>
        (LaplaceTransform.realLaplaceTransform g p - momentA d α 0 / magnetisationSq d T) / p)
      (𝓝[>] 0)
      (𝓝 (-(momentA d α 1 + 2 * T * momentA d α 0 * momentF d 1 / magnetisationSq d T) /
        magnetisationSq d T)) := by
  have hd2 : 2 < d := by linarith
  have hd4 : 4 < d := by linarith
  have hM_pos := magnetisationSq_pos hd2 hTc
  have hTc_pos := criticalTemp_pos hd2
  let M2 : ℝ := magnetisationSq d T
  have hM2_ne : M2 ≠ 0 := hM_pos.ne'
  have hm0 : 2 * T * momentF d 0 = 1 - M2 := by
    dsimp only [M2]; rw [magnetisationSq_def, criticalTemp_def]
    field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']; ring
  have hnum : Tendsto (fun p : ℝ =>
      -((momentA d α 0 - LaplaceTransform.realLaplaceTransform (auxA d α) p) / p) * M2 -
        2 * T * momentA d α 0 *
          ((momentF d 0 - LaplaceTransform.realLaplaceTransform (auxF d) p) / p))
      (𝓝[>] 0) (𝓝 (-momentA d α 1 * M2 - 2 * T * momentA d α 0 * momentF d 1)) :=
    ((tendsto_momentA_sub_laplace_auxA_high hd hα1 hα0).neg.mul_const M2).sub
      ((tendsto_momentF_sub_laplace_auxF_high hd4).const_mul (2 * T * momentA d α 0))
  have hdiv : Tendsto (fun p : ℝ =>
      (-((momentA d α 0 - LaplaceTransform.realLaplaceTransform (auxA d α) p) / p) * M2 -
        2 * T * momentA d α 0 *
          ((momentF d 0 - LaplaceTransform.realLaplaceTransform (auxF d) p) / p)) /
        ((1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p) * M2))
      (𝓝[>] 0) (𝓝 ((-momentA d α 1 * M2 - 2 * T * momentA d α 0 * momentF d 1) / (M2 * M2))) :=
    hnum.div ((tendsto_subcritical_denom hd2).mul_const M2) (mul_ne_zero hM2_ne hM2_ne)
  rw [show (-momentA d α 1 * M2 - 2 * T * momentA d α 0 * momentF d 1) / (M2 * M2) =
      -(momentA d α 1 + 2 * T * momentA d α 0 * momentF d 1 / M2) / M2 by
    field_simp [hM2_ne]; ring] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [realLaplaceTransform_volterra_of_le_criticalTemp hd2 hα1 hα0 hT0 hTc.le hg hp]
  have hden : 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p ≠ 0 := by
    have := mul_lt_mul_of_pos_left (realLaplaceTransform_auxF_lt_momentF hd2 hp)
      (mul_pos two_pos hTc_pos)
    have h1 : 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p < 1 := by
      have : 2 * criticalTemp d * momentF d 0 = 1 := by
        rw [criticalTemp_def]
        field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
      nlinarith [(setIntegral_nonneg measurableSet_Ioi fun t _ =>
        mul_nonneg (Real.exp_pos _).le (auxF_pos d t).le :
        0 ≤ LaplaceTransform.realLaplaceTransform (auxF d) p)]
    linarith
  change _ = (_ - momentA d α 0 / M2) / p
  field_simp [hden, hM2_ne, hp.ne']
  linear_combination -momentA d α 0 * hm0

end SubcriticalLaplaceAsymptotics

end Papers.arxiv_2305_18155

end
