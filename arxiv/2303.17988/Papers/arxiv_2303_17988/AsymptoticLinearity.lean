module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v5), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.RemainderBounds

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral

/-!
# Asymptotic Linearity, Second-Derivative Consistency, and Residual Variance Consistency

This module completes the asymptotic linearity and nuisance-parameter consistency pillars for
Groeneboom and Jongbloed (`arXiv:2303.17988v5`, `SLSE.tex`):

1. **Combined SLSE asymptotic linearity** (`tendsto_rpow_two_fifths_mul_emp_barPsi_sub_sq_ae`
   and `tendsto_rpow_two_fifths_mul_slse_remainder_ae`):
   $$n^{2/5} \int_0^1 \psi_{t,h_n}(u)\bigl(\hat f_n(u) - f_0(u)\bigr) g(u)\,\mathrm{d}u
     - n^{-3/5} \sum_{i=1}^n \psi_{t,h_n}(X_i) \varepsilon_i \xrightarrow{\text{a.s.}} 0.$$
2. **Lemma 1** (`tendsto_uniform_slseDeriv2_ae` and `tendsto_prob_slseDeriv2`,
   Section 4 of `SLSE.tex`): for $h_0(n) \sim c_0 n^{-1/9}$,
   $\tilde f_{n,h_0(n)}''(t) \to_p f_0''(t)$.
3. **Residual variance consistency** (`tendsto_slseResidualVar_ae`, `SLSE.tex` eq. (3.10)):
   almost surely $\hat\sigma_{n,0}^2 = n^{-1} \sum_{i=1}^n (Y_i - \tilde f_{n,h_0(n)}(X_i))^2
   \to \mathrm{Var}(\varepsilon_0)$.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v5`), Section 3 (eq. (3.10)),
Section 4 (Lemma 1, lines 539--545), and Section 7 (Appendix, Proof of Theorem 1,
lines 686--738).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

/-! ### 1. Remainder 3 and Combined SLSE Asymptotic Linearity -/

section AsymptoticLinearity

/-- **Remainder 3** (`SLSE.tex` Appendix, Proof of Theorem 1): under the model assumptions of
Theorem 1 and $h_n \sim c n^{-1/5}$ ($c > 0$), almost surely
$$n^{2/5} \cdot n^{-1} \sum_{i = 1}^n \bigl(\bar\psi_{t,h_n}(X_i) - \psi_{t,h_n}(X_i)\bigr)
\bigl(f_0(X_i) - \hat f_n(X_i)\bigr) \to 0.$$ -/
theorem tendsto_rpow_two_fifths_mul_emp_barPsi_sub_sq_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g f₀ : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    {M_g' : ℝ} (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {a' b' m_slope L_f : ℝ} (ha'0 : 0 ≤ a') (ha't : a' < t) (htb' : t < b') (hb'1 : b' ≤ 1)
    (hm_slope : 0 < m_slope) (hLf : 0 ≤ L_f)
    (hf₀_cont : ContinuousOn f₀ (Set.Icc a' b'))
    (hf₀_strict : ∀ v₁ v₂, a' ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b' →
      m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    {h : ℕ → ℝ}
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (barPsi (fun j : Fin n ↦ X j.val ω) (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) f₀
            (fun u ↦ scaledKernel K (h n) (t - u) / g u) (X i.val ω) -
          scaledKernel K (h n) (t - X i.val ω) / g (X i.val ω)) *
          (f₀ (X i.val ω) - isotonicStepFun (fun j : Fin n ↦ X j.val ω)
            (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) (X i.val ω))))
      atTop (𝓝 0) := by
  have hM_g'_nn : 0 ≤ M_g' :=
    le_trans (abs_nonneg _) (hg_deriv_bdd (1 / 2) ⟨by norm_num, by norm_num⟩)
  obtain ⟨B_ψ, L_ψ_coef, g_min, hB_pos, hL_nn, hg_min_pos, _, hψ_bd, hψ_lip⟩ :=
    psi_props_of_density hK hg_cont hg_pos hg_deriv hM_g'_nn hg_deriv_bdd
  obtain ⟨_, g_max, _, hg_max, _, _, hG_slope, _⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  have hμX_eq : ∀ i, P.map (X i) = P.map (X 0) := fun i ↦ (hX_map i).trans (hX_map 0).symm
  set μX : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [hh_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [le_div_iff₀ hden, div_le_iff₀ hden] at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh_pos.mono fun _ h ↦ h.le) (hh_bounds.mono fun _ h ↦ h.2)
  have hKS_ae := eventually_kolmogorovSmirnov_le_ae hX_meas hX_indep hμX_eq
    (α := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨C_est, hC_est, hrate_ae⟩ := eventually_shrinking_window_rate_ae hcσ hX_meas hε_meas
    hX_indep hε_indep hXε_indep hg_cont hg_pos hX_map hε_sub ht ha'0 ha't htb' hb'1 hLf
    hf₀_mono hf₀_lip hh_pos hh_zero
  let En : ℕ → ℝ := fun n ↦ C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)
  let Ln : ℕ → ℝ := fun n ↦ L_ψ_coef / (h n) ^ 2 + L_ψ_coef / h n
  have hrate_bound : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) * ((5 * g_max * h n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) *
        ((Ln n / m_slope) * En n ^ 2))) atTop (𝓝 0) := by
    let C_L : ℝ := 4 * L_ψ_coef / c ^ 2 + 2 * L_ψ_coef / c
    let C_F : ℝ := 10 * g_max * c + 2
    let C_tot : ℝ := C_F * (C_L / m_slope) * C_est ^ 2
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 15 : ℝ)) (b := (2 / 3 : ℝ))
      (by norm_num) (by norm_num)).const_mul C_tot
    rw [mul_zero] at hrate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate ?_ ?_
    · filter_upwards [hh_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      dsimp only [En, Ln]; positivity
    · filter_upwards [hh_pos, hh_bounds, eventually_ge_atTop (1 : ℕ)] with n hn hhb h1n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hinv_h : (h n)⁻¹ ≤ (2 / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
        calc (h n)⁻¹ ≤ ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ :=
              inv_anti₀ (by positivity) hhb.1
          _ = (2 / c) * ((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ := by ring
          _ = (2 / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_neg hn_pos.le, neg_neg]
      have hLn_ub : Ln n ≤ C_L * (n : ℝ) ^ (2 / 5 : ℝ) := by
        have h1_le_2 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have hsq_inv : ((h n) ^ 2)⁻¹ ≤ (4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
          calc ((h n) ^ 2)⁻¹ = (h n)⁻¹ ^ 2 := (inv_pow _ 2).symm
            _ ≤ ((2 / c) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hn.le) hinv_h 2
            _ = (4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
                rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 2,
                  ← Real.rpow_mul hn_pos.le]
                congr 1
                · ring
                · congr 1; norm_num
        dsimp only [Ln, C_L]; rw [div_eq_mul_inv, div_eq_mul_inv]
        calc L_ψ_coef * ((h n) ^ 2)⁻¹ + L_ψ_coef * (h n)⁻¹
            ≤ L_ψ_coef * ((4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ)) +
                L_ψ_coef * ((2 / c) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
              gcongr; exact hinv_h.trans (by gcongr)
          _ = (4 * L_ψ_coef / c ^ 2 + 2 * L_ψ_coef / c) * (n : ℝ) ^ (2 / 5 : ℝ) := by ring
      have hF_ub : 5 * g_max * h n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤
          C_F * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have h25_le_15 : (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        dsimp only [C_F]; nlinarith [hhb.2]
      have hEn_sq : En n ^ 2 =
          C_est ^ 2 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log n) ^ (2 / 3 : ℝ) := by
        dsimp only [En]; rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast ((Real.log n) ^ _),
          ← Real.rpow_mul hlog]
        norm_num
      have hpow_comb : (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) ^ (-(1 / 5 : ℝ)) *
          ((n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))) = (n : ℝ) ^ (-(1 / 15 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc (n : ℝ) ^ (2 / 5 : ℝ) * ((5 * g_max * h n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) *
            ((Ln n / m_slope) * En n ^ 2))
          ≤ (n : ℝ) ^ (2 / 5 : ℝ) * ((C_F * (n : ℝ) ^ (-(1 / 5 : ℝ))) *
              (((C_L * (n : ℝ) ^ (2 / 5 : ℝ)) / m_slope) * En n ^ 2)) := by
            gcongr
        _ = C_tot * ((n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) ^ (-(1 / 5 : ℝ)) *
              ((n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))))) *
              (Real.log n) ^ (2 / 3 : ℝ) := by
            rw [hEn_sq]; dsimp only [C_tot]; ring
        _ = C_tot * ((n : ℝ) ^ (-(1 / 15 : ℝ)) * (Real.log n) ^ (2 / 3 : ℝ)) := by
            rw [hpow_comb]; ring
  have hwin_rad : 0 < min (t - max 0 a') (min 1 b' - t) / 3 := by
    have ha_lt : max 0 a' < t := max_lt ht.1 ha't
    have hb_gt : t < min 1 b' := lt_min ht.2 htb'
    positivity
  have hratio_zero : Tendsto (fun n : ℕ ↦ En n / h n) atTop (𝓝 0) := by
    have hr := (tendsto_rpow_mul_log_rpow_zero (a := -(2 / 15 : ℝ)) (b := (1 / 3 : ℝ))
      (by norm_num) (by norm_num)).const_mul (C_est / ((1 / 2 : ℝ) * c))
    rw [mul_zero] at hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
    · filter_upwards [hh_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      dsimp only [En]; positivity
    · filter_upwards [hh_pos, hh_bounds, eventually_ge_atTop (1 : ℕ)] with n hn hhb h1n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      have h1 : (n : ℝ) ^ (-(1 / 3 : ℝ)) / (n : ℝ) ^ (-(1 / 5 : ℝ)) =
          (n : ℝ) ^ (-(2 / 15 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
      calc En n / h n
          ≤ En n / ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by gcongr; exact hhb.1
        _ = (C_est / ((1 / 2 : ℝ) * c)) *
              ((n : ℝ) ^ (-(2 / 15 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
            dsimp only [En]; rw [← h1]; ring
  have hwin_ev : ∀ᶠ n : ℕ in atTop,
      0 < h n ∧ 0 < t - 3 * h n ∧ t + 2 * h n < 1 ∧
      t - 2 * h n ∈ Set.Icc a' b' ∧ t + 2 * h n ∈ Set.Icc a' b' ∧
      2 * En n < m_slope * h n := by
    filter_upwards [hh_pos, Metric.tendsto_nhds.mp hh_zero _ hwin_rad,
      hratio_zero.eventually (gt_mem_nhds (div_pos hm_slope (by norm_num : (0 : ℝ) < 4)))] with
      n hn_pos hsmall hr_lt
    have hrad : h n < min (t - max 0 a') (min 1 b' - t) / 3 := by
      simpa [Real.dist_eq, abs_of_pos hn_pos] using hsmall
    have ha_gt : max 0 a' < t - 3 * h n := by
      linarith [lt_of_lt_of_le hrad (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))]
    have hb_lt : t + 2 * h n < min 1 b' := by
      linarith [lt_of_lt_of_le hrad (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))]
    have ha_ge_a' : a' ≤ t - 2 * h n :=
      ((le_max_right _ _).trans_lt (ha_gt.trans (by linarith))).le
    have hb_le_b' : t + 2 * h n ≤ b' := (hb_lt.trans_le (min_le_right _ _)).le
    refine ⟨hn_pos, (le_max_left _ _).trans_lt ha_gt, hb_lt.trans_le (min_le_left _ _),
      ⟨ha_ge_a', by linarith⟩, ⟨by linarith, hb_le_b'⟩, ?_⟩
    rw [div_lt_iff₀ hn_pos] at hr_lt
    have h4 : 4 * En n < m_slope * h n := by
      linarith [show 4 * (m_slope / 4 * h n) = m_slope * h n by ring]
    linarith [show 0 ≤ En n by dsimp [En]; positivity]
  filter_upwards [hKS_ae, hrate_ae] with ω hKSω hrateω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate_bound
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hKSω, hrateω, hwin_ev, eventually_ge_atTop (1 : ℕ)] with
    n hKSn hraten ⟨hn_pos, ha3_gt, hb1_lt, ha_ab', hb_ab', hEn_small⟩ hn1
  let an : ℝ := t - 2 * h n
  let bn : ℝ := t + 2 * h n
  let tlo : ℝ := t - h n
  let thi : ℝ := t + h n
  let ψn : ℝ → ℝ := fun u ↦ scaledKernel K (h n) (t - u) / g u
  let fhat : ℝ → ℝ := isotonicStepFun (fun j : Fin n ↦ X j.val ω)
    (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω)
  have ha0 : 0 ≤ an := by dsimp [an]; linarith
  have hb1 : bn ≤ 1 := hb1_lt.le
  have hab_sub_ab' : Set.Icc an bn ⊆ Set.Icc a' b' := fun u hu ↦
    ⟨ha_ab'.1.trans hu.1, hu.2.trans hb_ab'.2⟩
  have hψn_lip : ∀ v₁ ∈ Set.Icc an bn, ∀ v₂ ∈ Set.Icc an bn, |ψn v₁ - ψn v₂| ≤ Ln n * |v₁ - v₂| :=
    fun v₁ hv₁ v₂ hv₂ ↦
      hψ_lip t (h n) hn_pos v₁ v₂
        ⟨lt_of_lt_of_le (by dsimp [an]; linarith : 0 < an) hv₁.1, hv₁.2.trans_lt hb1_lt⟩
        ⟨lt_of_lt_of_le (by dsimp [an]; linarith : 0 < an) hv₂.1, hv₂.2.trans_lt hb1_lt⟩
  have hψn_supp : ∀ w, w ∉ Set.Icc tlo thi → ψn w = 0 := fun w hw ↦ by
    dsimp only [ψn]; rw [scaledKernel_eq_zero_of_not_mem_window hK hn_pos hw, zero_div]
  have hLn_nn : 0 ≤ Ln n := by dsimp [Ln]; positivity
  have hclose_strict : ∀ w ∈ Set.Icc an bn,
      |fhat w - f₀ w| < (m_slope / 2) * min (tlo - an) (bn - thi) := fun w hw ↦ by
    have h1 : tlo - an = h n := by dsimp [tlo, an]; ring
    have h2 : bn - thi = h n := by dsimp [bn, thi]; ring
    rw [h1, h2, min_self]
    exact (hraten.2.2 w hw).trans_lt (by linarith)
  have hf_strict_ab : ∀ v₁ v₂, an ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ bn →
      m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁ := fun v₁ v₂ h1 h12 h2 ↦
    hf₀_strict v₁ v₂ (ha_ab'.1.trans h1) h12 (h2.trans hb_ab'.2)
  have hterm_le : ∀ i : Fin n,
      |(barPsi (fun j : Fin n ↦ X j.val ω) (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) f₀ ψn
          (X i.val ω) - ψn (X i.val ω)) * (f₀ (X i.val ω) - fhat (X i.val ω))| ≤
        if (an - h n < X i.val ω ∧ X i.val ω ≤ bn) then (Ln n / m_slope) * En n ^ 2 else 0 := by
    intro i
    by_cases hi : X i.val ω ∈ Set.Icc an bn
    · have hmem_ioc : an - h n < X i.val ω ∧ X i.val ω ≤ bn := ⟨by linarith [hi.1], hi.2⟩
      rw [ite_eq_left hmem_ioc]
      have hbar := abs_barPsi_sub_le (fun j : Fin n ↦ X j.val ω)
        (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) ha0 (by dsimp [an, tlo]; linarith)
        (by dsimp [tlo, thi]; linarith) (by dsimp [thi, bn]; linarith) hb1
        (hf₀_cont.mono hab_sub_ab') hm_slope hf_strict_ab hLn_nn hψn_lip hψn_supp hclose_strict hi
      have hf_diff : |f₀ (X i.val ω) - fhat (X i.val ω)| ≤ En n := by
        rw [abs_sub_comm]; exact hraten.2.2 (X i.val ω) hi
      rw [abs_mul]
      calc _ ≤ ((Ln n / m_slope) * |fhat (X i.val ω) - f₀ (X i.val ω)|) * En n :=
            mul_le_mul hbar hf_diff (abs_nonneg _) (by positivity)
        _ ≤ ((Ln n / m_slope) * En n) * En n := by gcongr; exact hraten.2.2 _ hi
        _ = (Ln n / m_slope) * En n ^ 2 := by ring
    · have hbar0 : barPsi (fun j : Fin n ↦ X j.val ω)
          (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) f₀ ψn (X i.val ω) = 0 :=
        barPsi_eq_zero_of_not_mem_Icc_of_close (fun j : Fin n ↦ X j.val ω)
          (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) (by dsimp [an, tlo]; linarith)
          (by dsimp [tlo, thi]; linarith) (by dsimp [thi, bn]; linarith) hf_strict_ab hLn_nn
          hψn_lip hψn_supp hclose_strict hi
      have hψ0 : ψn (X i.val ω) = 0 := hψn_supp _ fun hmem ↦
        hi ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [hbar0, hψ0, sub_self, zero_mul, abs_zero]
      split_ifs <;> positivity
  have hcard :
      ((Finset.univ.filter (fun i : Fin n ↦ an - h n < X i.val ω ∧ X i.val ω ≤ bn)).card : ℝ) ≤
      (n : ℝ) * (5 * g_max * h n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) := by
    have han_h : 0 ≤ an - h n := by dsimp [an]; linarith
    have han_bn : an - h n ≤ bn := by dsimp [an, bn]; linarith
    have hKS1 := hKSn (an - h n)
    have hKS2 := hKSn bn
    have hc := card_mem_Ioc_le_of_cdf_dist (X := fun i : Fin n ↦ X i.val ω)
      (G := fun u ↦ μX.real (Set.Iic u)) (by omega : 0 < n) han_bn hKS1 hKS2
    have hG : μX.real (Set.Iic bn) - μX.real (Set.Iic (an - h n)) ≤ g_max * (bn - (an - h n)) :=
      (hG_slope (an - h n) bn han_h han_bn hb1).2
    have hdiff_eq : bn - (an - h n) = 5 * h n := by dsimp [an, bn]; ring
    rw [hdiff_eq] at hG
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum_bd : |(n : ℝ)⁻¹ * ∑ i : Fin n,
        (barPsi (fun j : Fin n ↦ X j.val ω) (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) f₀ ψn
          (X i.val ω) - ψn (X i.val ω)) * (f₀ (X i.val ω) - fhat (X i.val ω))| ≤
      (5 * g_max * h n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) * ((Ln n / m_slope) * En n ^ 2) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos_r)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos_r.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (if an - h n < X i.val ω ∧ X i.val ω ≤ bn then (Ln n / m_slope) * En n ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i)
            (inv_nonneg.mpr hn_pos_r.le)
      _ = (n : ℝ)⁻¹ * (((Finset.univ.filter (fun i : Fin n ↦
              an - h n < X i.val ω ∧ X i.val ω ≤ bn)).card : ℝ) *
            ((Ln n / m_slope) * En n ^ 2)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ)⁻¹ * (((n : ℝ) * (5 * g_max * h n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)))) *
            ((Ln n / m_slope) * En n ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard (by dsimp [Ln]; positivity))
            (inv_nonneg.mpr hn_pos_r.le)
      _ = (5 * g_max * h n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) * ((Ln n / m_slope) * En n ^ 2) := by
          field_simp [hn_pos_r.ne']
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos_r.le _)]
  exact mul_le_mul_of_nonneg_left hsum_bd (Real.rpow_nonneg hn_pos_r.le _)

/-- **Combined SLSE asymptotic linearity** (`SLSE.tex` Appendix, Proof of Theorem 1): under the
model assumptions of Theorem 1 and $h_n \sim c n^{-1/5}$ ($c > 0$), almost surely
$$n^{2/5} \left(\int_0^1 \psi_{t,h_n}(u)\bigl(\hat f_n(u) - f_0(u)\bigr) g(u)\,\mathrm{d}u
  - \frac{1}{n} \sum_{i=1}^n \psi_{t,h_n}(X_i) \varepsilon_i\right) \to 0.$$ -/
theorem tendsto_rpow_two_fifths_mul_slse_remainder_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g f₀ : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    {M_g' : ℝ} (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {a' b' m_slope L_f : ℝ} (ha'0 : 0 ≤ a') (ha't : a' < t) (htb' : t < b') (hb'1 : b' ≤ 1)
    (hm_slope : 0 < m_slope) (hLf : 0 ≤ L_f)
    (hf₀_cont : ContinuousOn f₀ (Set.Icc a' b'))
    (hf₀_strict : ∀ v₁ v₂, a' ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ b' →
      m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    {h : ℕ → ℝ}
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) *
        ((∫ u in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - u) / g u) *
            (isotonicStepFun (fun j : Fin n ↦ X j.val ω)
              (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u - f₀ u) * g u) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, (scaledKernel K (h n) (t - X i.val ω) / g (X i.val ω)) *
            ε i.val ω))
      atTop (𝓝 0) := by
  have hatom : ∀ i, NullSingletonClass (P.map (X i)) := fun i ↦ by
    rw [hX_map i]; infer_instance
  have hinj :=
    ae_injective_of_nullSingletonClass hX_meas (fun i j hij ↦ hX_indep.indepFun hij) hatom
  have hr1 := tendsto_rpow_two_fifths_mul_emp_barPsi_sub_eps_ae hK hcσ hX_meas hε_meas hX_indep
    hε_indep hXε_indep hg_cont hg_pos hg_deriv hg_deriv_bdd hX_map hε_sub hf₀_mono ht hc ha'0 ha't
    htb' hb'1 hm_slope hLf hf₀_cont hf₀_strict hf₀_lip hh_asymp
  have hr2 := tendsto_rpow_two_fifths_mul_emp_psi_sub_integral_ae hK hcσ hX_meas hε_meas hX_indep
    hε_indep hXε_indep hg_cont hg_pos hg_deriv hg_deriv_bdd hX_map hε_sub hf₀_mono ht hc ha'0 ha't
    htb' hb'1 hLf hf₀_lip hh_asymp
  have hr3 := tendsto_rpow_two_fifths_mul_emp_barPsi_sub_sq_ae hK hcσ hX_meas hε_meas hX_indep
    hε_indep hXε_indep hg_cont hg_pos hg_deriv hg_deriv_bdd hX_map hε_sub hf₀_mono ht hc ha'0 ha't
    htb' hb'1 hm_slope hLf hf₀_cont hf₀_strict hf₀_lip hh_asymp
  filter_upwards [hinj, hr1, hr2, hr3] with ω hinjω h1 h2 h3
  have hsum := ((h1.add h2).add h3)
  rw [add_zero, add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  have hid := slse_decomposition_identity (hinjω n) f₀
    (fun u ↦ scaledKernel K (h n) (t - u) / g u) g (fun j : Fin n ↦ ε j.val ω)
  dsimp only [] at hid
  rw [hid]
  ring

end AsymptoticLinearity

/-! ### 2. Uniform Second-Derivative Convergence and Lemma 1 -/

section SecondDerivConsistency

/-- **Uniform almost-sure convergence of `slseDeriv2 K (h₀ n) X Y`** around $t \in (0, 1)$:
under the model assumptions of Theorem 1 with $h_0(n) \sim c_0 n^{-1/9}$ ($c_0 > 0$) and any
sequence $h_n \to 0$ ($h_n > 0$), almost surely
$$\sup_{|u| \le 1} |\tilde{f}_{n, h_0(n)}''(t - h_n u) - f_0''(t)| \to 0.$$ -/
theorem tendsto_uniform_slseDeriv2_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c₀ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc₀ : 0 < c₀)
    {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousOn f₀'' U)
    {h h₀ : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ u, |u| ≤ 1 →
      |slseDeriv2 K (h₀ n) (fun j : Fin n ↦ X j.val ω)
          (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) (t - h n * u) - f₀'' t| ≤ δ := by
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hU
  let δ₀ : ℝ := min (min t (1 - t)) r / 2
  have hδ₀_pos : 0 < δ₀ := by
    have : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    positivity
  let a' : ℝ := t - δ₀
  let b' : ℝ := t + δ₀
  let a : ℝ := t - δ₀ / 2
  let b : ℝ := t + δ₀ / 2
  have hδ₀_le_t : δ₀ ≤ t := by
    have h1 : min (min t (1 - t)) r ≤ t := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [δ₀]; linarith [h1, ht.1]
  have hδ₀_le_1t : δ₀ ≤ 1 - t := by
    have h1 : min (min t (1 - t)) r ≤ 1 - t := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [δ₀]; linarith [h1, sub_pos.mpr ht.2]
  have ha'0 : 0 ≤ a' := by dsimp [a']; linarith
  have hb'1 : b' ≤ 1 := by dsimp [b']; linarith
  have hab_sub_U : Set.Icc a' b' ⊆ U := fun x hx ↦
    hr_ball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : δ₀ < r := by dsimp [δ₀]; linarith [min_le_right (min t (1 - t)) r]
      constructor <;> linarith [hx.1, hx.2])
  have hf₀_cont_ab' : ContinuousOn f₀ (Set.Icc a' b') := fun x hx ↦
    (hf₀ x (hab_sub_U hx)).continuousAt.continuousWithinAt
  obtain ⟨u₀, hu₀, hmax_f'⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ⟨by linarith, by linarith⟩⟩
    (continuous_abs.comp_continuousOn fun x hx ↦
      (hf₀' x (hab_sub_U hx)).continuousAt.continuousWithinAt)
  let L_f : ℝ := |f₀' u₀|
  have hLf_nn : 0 ≤ L_f := abs_nonneg _
  have hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v| := by
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · calc |f₀ u - f₀ v| = |f₀ v - f₀ u| := abs_sub_comm (f₀ u) (f₀ v)
        _ ≤ L_f * |v - u| := this v hv u hu (le_of_not_ge huv)
        _ = L_f * |u - v| := by rw [abs_sub_comm v u]
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hsub : Set.Icc u v ⊆ Set.Icc a' b' := fun z hz ↦ ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f₀ f₀' hlt
        (fun z hz ↦ (hf₀ z (hab_sub_U (hsub hz))).continuousAt.continuousWithinAt)
        (fun z hz ↦ hf₀ z (hab_sub_U (hsub (Set.Ioo_subset_Icc_self hz))))
      have heq : f₀ u - f₀ v = -(f₀' ξ * (v - u)) := by
        linarith [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope]
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv),
        show |u - v| = v - u by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]]
      exact mul_le_mul_of_nonneg_right (hmax_f' (hsub (Set.Ioo_subset_Icc_self hξ)))
        (sub_nonneg.mpr huv)
  have ha'a : a' < a := by dsimp [a', a, δ₀] at hδ₀_pos ⊢; linarith
  have hab : a < b := by dsimp [a, b, δ₀] at hδ₀_pos ⊢; linarith
  have hbb' : b < b' := by dsimp [b, b', δ₀] at hδ₀_pos ⊢; linarith
  obtain ⟨C_est, hC_est, hrate_ae⟩ := eventually_sup_isotonicStepFun_sub_le_ae
    ha'0 ha'a hab hbb' hb'1 hLf_nn hcσ
    hX_meas hε_meas hX_indep hε_indep hXε_indep hg_cont hg_pos hX_map hε_sub hf₀_mono hf₀_lip
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_deriv_deriv
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg (deriv (deriv K) 0)) (hM₂ 0)
  have hh₀_pos : ∀ᶠ n in atTop, 0 < h₀ n := by
    filter_upwards [hh₀_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh₀_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) ≤ h₀ n ∧
      h₀ n ≤ 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
    filter_upwards [hh₀_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by positivity
    rw [le_div_iff₀ hden, div_le_iff₀ hden] at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hh₀_zero : Tendsto h₀ atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh₀_pos.mono fun _ h ↦ h.le) (hh₀_bounds.mono fun _ h ↦ h.2)
  have herr_zero : Tendsto (fun n : ℕ ↦
      2 * M₂ * (h₀ n)⁻¹ ^ 2 * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    let C_tot : ℝ := 2 * M₂ * (4 / c₀ ^ 2) * C_est
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 9 : ℝ)) (b := (1 / 3 : ℝ))
      (by norm_num) (by norm_num)).const_mul C_tot
    rw [mul_zero] at hrate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate ?_ ?_
    · filter_upwards [hh₀_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      positivity
    · filter_upwards [hh₀_pos, hh₀_bounds, eventually_ge_atTop (1 : ℕ)] with n hn hhb h1n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      have hinv : (h₀ n)⁻¹ ^ 2 ≤ (4 / c₀ ^ 2) * (n : ℝ) ^ (2 / 9 : ℝ) := by
        have h1 : (h₀ n)⁻¹ ≤ (2 / c₀) * (n : ℝ) ^ (1 / 9 : ℝ) := by
          calc (h₀ n)⁻¹ ≤ ((1 / 2 : ℝ) * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))⁻¹ :=
                inv_anti₀ (by positivity) hhb.1
            _ = (2 / c₀) * ((n : ℝ) ^ (-(1 / 9 : ℝ)))⁻¹ := by ring
            _ = (2 / c₀) * (n : ℝ) ^ (1 / 9 : ℝ) := by
                rw [← Real.rpow_neg hn_pos.le, neg_neg]
        calc (h₀ n)⁻¹ ^ 2 ≤ ((2 / c₀) * (n : ℝ) ^ (1 / 9 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr hn.le) h1 2
          _ = (4 / c₀ ^ 2) * (n : ℝ) ^ (2 / 9 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 9 : ℝ)) 2,
                ← Real.rpow_mul hn_pos.le]
              congr 1
              · ring
              · congr 1; norm_num
      have hpow : (n : ℝ) ^ (2 / 9 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc 2 * M₂ * (h₀ n)⁻¹ ^ 2 * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ))
          ≤ 2 * M₂ * ((4 / c₀ ^ 2) * (n : ℝ) ^ (2 / 9 : ℝ)) *
              (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
            gcongr
        _ = C_tot * ((n : ℝ) ^ (2 / 9 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) *
              (Real.log n) ^ (1 / 3 : ℝ) := by dsimp only [C_tot]; ring
        _ = C_tot * ((n : ℝ) ^ (-(1 / 9 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
            rw [hpow]; ring
  filter_upwards [hrate_ae] with ω hrateω
  intro δ hδ
  have hcont_t : ContinuousAt f₀'' t := hf₀''.continuousAt hU
  obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.mp hcont_t (δ / 2) (half_pos hδ)
  have hsmall_h : ∀ᶠ n : ℕ in atTop, h n + h₀ n < min (δ₀ / 2) η := by
    have hsum_zero : Tendsto (fun n : ℕ ↦ h n + h₀ n) atTop (𝓝 0) := by
      simpa only [add_zero] using hh_zero.add hh₀_zero
    filter_upwards [Metric.tendsto_nhds.mp hsum_zero (min (δ₀ / 2) η) (lt_min (by positivity) hη),
      hh_pos, hh₀_pos] with n hn h1 h2
    simpa [Real.dist_eq, abs_of_pos (add_pos h1 h2)] using hn
  filter_upwards [hrateω, hh_pos, hh₀_pos, hsmall_h,
    herr_zero.eventually (gt_mem_nhds (half_pos hδ)), eventually_ge_atTop (1 : ℕ)] with
    n hraten hn_pos hn₀_pos hsmall herr _ u hu
  let x_vec : Fin n → ℝ := fun j ↦ X j.val ω
  let y_vec : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
  let z : ℝ := t - h n * u
  have hzu : |z - t| ≤ h n := by
    dsimp only [z]; rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hn_pos]
    exact mul_le_of_le_one_right hn_pos.le hu
  have hsub_ab : Set.Icc (z - h₀ n) (z + h₀ n) ⊆ Set.Icc a b := fun w hw ↦ by
    have hdist : |w - t| ≤ h₀ n + h n :=
      (abs_sub_le w z t).trans
        (add_le_add (abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩) hzu)
    have hlt : h₀ n + h n < δ₀ / 2 := by linarith [lt_of_lt_of_le hsmall (min_le_left _ _)]
    have hle := abs_le.mp (hdist.trans hlt.le)
    exact ⟨by dsimp [a]; linarith [hle.1], by dsimp [b]; linarith [hle.2]⟩
  have hsub_ab' : Set.Icc (z - h₀ n) (z + h₀ n) ⊆ Set.Icc a' b' := fun w hw ↦
    ⟨(by dsimp [a, a']; linarith : a' ≤ a).trans (hsub_ab hw).1,
      (hsub_ab hw).2.trans (by dsimp [b, b']; linarith : b ≤ b')⟩
  have hsub_U : Set.Icc (z - h₀ n) (z + h₀ n) ⊆ U := fun w hw ↦ hab_sub_U (hsub_ab' hw)
  have hderiv2_eq : slseDeriv2 K (h₀ n) x_vec y_vec z =
      (h₀ n)⁻¹ ^ 3 * ∫ v, deriv (deriv K) ((z - v) / h₀ n) * isotonicStepFun x_vec y_vec v :=
    slseDeriv2_eq_integral hK hn₀_pos x_vec y_vec z
  have hf_eq : (h₀ n)⁻¹ ^ 3 * ∫ v, deriv (deriv K) ((z - v) / h₀ n) * f₀ v =
      ∫ w, K w * f₀'' (z - h₀ n * w) :=
    integral_deriv_deriv_scaledKernel_mul_eq hK hn₀_pos
      (fun w hw ↦ hf₀ w (hsub_U hw)) (fun w hw ↦ hf₀' w (hsub_U hw)) (hf₀''.mono hsub_U)
  have hsupp_Icc : ∀ (G : ℝ → ℝ) (v : ℝ), v ∉ Set.Icc (z - h₀ n) (z + h₀ n) →
      deriv (deriv K) ((z - v) / h₀ n) * G v = 0 := fun G v hv ↦ by
    have hgt : 1 < |(z - v) / h₀ n| := by
      rw [abs_div, abs_of_pos hn₀_pos, one_lt_div hn₀_pos]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
      rcases hv with h1 | h2
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    rw [hK.deriv_deriv_eq_zero_of_one_le_abs hgt.le, zero_mul]
  have hfhat_int : Integrable (fun v ↦ deriv (deriv K) ((z - v) / h₀ n) *
      isotonicStepFun x_vec y_vec v) volume := by
    have h_ind : (fun v ↦ deriv (deriv K) ((z - v) / h₀ n) * isotonicStepFun x_vec y_vec v) =
        (Set.Icc (z - h₀ n) (z + h₀ n)).indicator
          (fun v ↦ deriv (deriv K) ((z - v) / h₀ n) * isotonicStepFun x_vec y_vec v) := by
      ext v; by_cases hv : v ∈ Set.Icc (z - h₀ n) (z + h₀ n)
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, hsupp_Icc (isotonicStepFun x_vec y_vec) v hv]
    rw [h_ind]
    have hbd : ContinuousOn (fun v ↦ deriv (deriv K) ((z - v) / h₀ n))
        (Set.Icc (z - h₀ n) (z + h₀ n)) :=
      (hK.continuous_deriv_deriv.comp
        ((continuous_const.sub continuous_id).div_const _)).continuousOn
    let M_iso : ℝ :=
      max |isotonicStepFun x_vec y_vec (z - h₀ n)| |isotonicStepFun x_vec y_vec (z + h₀ n)|
    have hiso_int : IntegrableOn (isotonicStepFun x_vec y_vec) (Set.Icc (z - h₀ n) (z + h₀ n)) := by
      refine Measure.integrableOn_of_bounded (M := M_iso) measure_Icc_lt_top.ne
        (monotone_isotonicStepFun x_vec y_vec).measurable.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun v hv ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have h1 : -M_iso ≤ isotonicStepFun x_vec y_vec (z - h₀ n) := by
        have := neg_abs_le (isotonicStepFun x_vec y_vec (z - h₀ n))
        linarith [le_max_left |isotonicStepFun x_vec y_vec (z - h₀ n)|
          |isotonicStepFun x_vec y_vec (z + h₀ n)|]
      have h2 : isotonicStepFun x_vec y_vec (z + h₀ n) ≤ M_iso :=
        (le_abs_self _).trans (le_max_right |isotonicStepFun x_vec y_vec (z - h₀ n)|
          |isotonicStepFun x_vec y_vec (z + h₀ n)|)
      exact ⟨h1.trans ((monotone_isotonicStepFun x_vec y_vec) hv.1),
        ((monotone_isotonicStepFun x_vec y_vec) hv.2).trans h2⟩
    exact (hiso_int.mul_continuousOn hbd isCompact_Icc |>.congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc).integrable_indicator measurableSet_Icc
  have hf0_int : Integrable (fun v ↦ deriv (deriv K) ((z - v) / h₀ n) * f₀ v) volume := by
    have h_ind : (fun v ↦ deriv (deriv K) ((z - v) / h₀ n) * f₀ v) =
        (Set.Icc (z - h₀ n) (z + h₀ n)).indicator
          (fun v ↦ deriv (deriv K) ((z - v) / h₀ n) * f₀ v) := by
      ext v; by_cases hv : v ∈ Set.Icc (z - h₀ n) (z + h₀ n)
      · rw [Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, hsupp_Icc f₀ v hv]
    rw [h_ind]
    have hcont : ContinuousOn (fun v ↦ deriv (deriv K) ((z - v) / h₀ n) * f₀ v)
        (Set.Icc (z - h₀ n) (z + h₀ n)) :=
      (hK.continuous_deriv_deriv.comp
        ((continuous_const.sub continuous_id).div_const _)).continuousOn.mul
        (hf₀_cont_ab'.mono hsub_ab')
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hterm1 : |slseDeriv2 K (h₀ n) x_vec y_vec z - ∫ w, K w * f₀'' (z - h₀ n * w)| ≤
      2 * M₂ * (h₀ n)⁻¹ ^ 2 * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
    rw [hderiv2_eq, ← hf_eq, ← mul_sub, ← integral_sub hfhat_int hf0_int]
    have hpt : ∀ v, ‖deriv (deriv K) ((z - v) / h₀ n) *
        (isotonicStepFun x_vec y_vec v - f₀ v)‖ ≤
        (Set.Icc (z - h₀ n) (z + h₀ n)).indicator
          (fun _ ↦ M₂ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ))) v := by
      intro v
      by_cases hv : v ∈ Set.Icc (z - h₀ n) (z + h₀ n)
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM₂ _) (hraten v (hsub_ab hv)) (abs_nonneg _) hM₂_nn
      · rw [Set.indicator_of_notMem hv]
        have heq0 : deriv (deriv K) ((z - v) / h₀ n) * (isotonicStepFun x_vec y_vec v - f₀ v) = 0 :=
          hsupp_Icc (fun u ↦ isotonicStepFun x_vec y_vec u - f₀ u) v hv
        rw [heq0, norm_zero]
    have hind_int : Integrable ((Set.Icc (z - h₀ n) (z + h₀ n)).indicator
        (fun _ ↦ M₂ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)))) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hsub_int : Integrable (fun v ↦ deriv (deriv K) ((z - v) / h₀ n) *
        (isotonicStepFun x_vec y_vec v - f₀ v)) volume :=
      (hfhat_int.sub hf0_int).congr (.of_forall fun v ↦ by simp [Pi.sub_apply, mul_sub])
    have hint_norm : ‖∫ v, deriv (deriv K) ((z - v) / h₀ n) *
          (isotonicStepFun x_vec y_vec v - f₀ v)‖ ≤
        2 * h₀ n * (M₂ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ))) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono hsub_int.norm hind_int hpt).trans_eq ?_
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hint_eq : (∫ v, (deriv (deriv K) ((z - v) / h₀ n) * isotonicStepFun x_vec y_vec v -
          deriv (deriv K) ((z - v) / h₀ n) * f₀ v)) =
        ∫ v, deriv (deriv K) ((z - v) / h₀ n) * (isotonicStepFun x_vec y_vec v - f₀ v) :=
      integral_congr_ae (.of_forall fun v ↦ by ring)
    rw [hint_eq]
    rw [Real.norm_eq_abs] at hint_norm
    rw [abs_mul, abs_of_pos (by positivity : 0 < (h₀ n)⁻¹ ^ 3)]
    calc (h₀ n)⁻¹ ^ 3 * |∫ v, deriv (deriv K) ((z - v) / h₀ n) *
            (isotonicStepFun x_vec y_vec v - f₀ v)|
        ≤ (h₀ n)⁻¹ ^ 3 * (2 * h₀ n *
            (M₂ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = 2 * M₂ * (h₀ n)⁻¹ ^ 2 *
            (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
          field_simp [hn₀_pos.ne']
  have hterm2 : |(∫ w, K w * f₀'' (z - h₀ n * w)) - f₀'' t| ≤ δ / 2 := by
    have hK_w_int : Integrable (fun w ↦ K w * f₀'' (z - h₀ n * w)) volume := by
      have h_ind : (fun w ↦ K w * f₀'' (z - h₀ n * w)) =
          (Set.Icc (-1 : ℝ) 1).indicator (fun w ↦ K w * f₀'' (z - h₀ n * w)) := by
        ext w; by_cases hw : w ∈ Set.Icc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hw]
        · rw [Set.indicator_of_notMem hw, hK.support_subset w
            (lt_of_not_ge fun hle ↦ hw (abs_le.mp hle)), zero_mul]
      rw [h_ind]
      have hsub_w : ∀ w ∈ Set.Icc (-1 : ℝ) 1, z - h₀ n * w ∈ Set.Icc (z - h₀ n) (z + h₀ n) :=
        fun w hw ↦ ⟨by nlinarith [hw.2], by nlinarith [hw.1]⟩
      have hlin : Continuous (fun w : ℝ ↦ z - h₀ n * w) := by fun_prop
      have hcont : ContinuousOn (fun w ↦ K w * f₀'' (z - h₀ n * w)) (Set.Icc (-1 : ℝ) 1) :=
        hK.continuous.continuousOn.mul
          ((hf₀''.mono hsub_U).comp hlin.continuousOn hsub_w)
      exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hrew : (∫ w, K w * f₀'' (z - h₀ n * w)) - f₀'' t =
        ∫ w, K w * (f₀'' (z - h₀ n * w) - f₀'' t) := by
      have hf_eq' : (∫ w, K w * f₀'' (z - h₀ n * w)) - f₀'' t =
          (∫ w, K w * f₀'' (z - h₀ n * w)) - ∫ w, K w * f₀'' t := by
        rw [integral_mul_const, hK.integral_eq_one, one_mul]
      rw [hf_eq', ← integral_sub hK_w_int (hK.integrable.mul_const (f₀'' t))]
      exact integral_congr_ae (.of_forall fun w ↦ by ring)
    have hdiff_w_int : Integrable (fun w ↦ K w * (f₀'' (z - h₀ n * w) - f₀'' t)) volume :=
      (hK_w_int.sub (hK.integrable.mul_const (f₀'' t))).congr
        (.of_forall fun w ↦ by simp [Pi.sub_apply, mul_sub])
    rw [hrew, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ w, ‖K w * (f₀'' (z - h₀ n * w) - f₀'' t)‖ ≤ (δ / 2) * K w := fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg w)]
      by_cases hw : |w| ≤ 1
      · have hdist : dist (z - h₀ n * w) t < η := by
          rw [Real.dist_eq]
          have h1 : |z - h₀ n * w - t| ≤ |z - t| + |h₀ n * w| := by
            rw [show z - h₀ n * w - t = (z - t) + -(h₀ n * w) by ring]
            exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
          have h2 : |h₀ n * w| ≤ h₀ n := by
            rw [abs_mul, abs_of_pos hn₀_pos]; exact mul_le_of_le_one_right hn₀_pos.le hw
          have hlt : h n + h₀ n < η := lt_of_lt_of_le hsmall (min_le_right _ _)
          linarith [hzu]
        have hb := le_of_lt (by simpa [Real.dist_eq] using hη_bound hdist)
        rw [mul_comm (δ / 2)]; exact mul_le_mul_of_nonneg_left hb (hK.nonneg w)
      · rw [hK.support_subset w (lt_of_not_ge hw), zero_mul, mul_zero]
    exact (integral_mono hdiff_w_int.norm (hK.integrable.const_mul _) hpt).trans_eq
      (by rw [integral_const_mul, hK.integral_eq_one, mul_one])
  have htri : |slseDeriv2 K (h₀ n) x_vec y_vec z - f₀'' t| ≤
      |slseDeriv2 K (h₀ n) x_vec y_vec z - ∫ w, K w * f₀'' (z - h₀ n * w)| +
        |(∫ w, K w * f₀'' (z - h₀ n * w)) - f₀'' t| := by
    have hdecomp : slseDeriv2 K (h₀ n) x_vec y_vec z - f₀'' t =
        (slseDeriv2 K (h₀ n) x_vec y_vec z - ∫ w, K w * f₀'' (z - h₀ n * w)) +
          ((∫ w, K w * f₀'' (z - h₀ n * w)) - f₀'' t) := by ring
    rw [hdecomp]
    exact abs_add_le _ _
  linarith

private lemma measurable_f₀ext {f₀ : ℝ → ℝ} (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1)) :
    Measurable (fun u : ℝ ↦ if u < 0 then f₀ 0 else if u ≤ 1 then f₀ u else f₀ 1) := by
  have hmono : Monotone (fun u : ℝ ↦ if u < 0 then f₀ 0 else if u ≤ 1 then f₀ u else f₀ 1) := by
    intro u v huv
    dsimp only []
    split_ifs <;> first | exact le_rfl | linarith |
      exact hf₀_mono (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
  exact hmono.measurable

private lemma measurable_slseDeriv2_of_meas {Ω : Type*} [MeasurableSpace Ω]
    {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K) (hg : Measurable g)
    {X ε : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (h_val t : ℝ) (n : ℕ) :
    Measurable (fun ω ↦ slseDeriv2 K h_val
      (fun j : Fin n ↦ X j.val ω) (fun j : Fin n ↦ g (X j.val ω) + ε j.val ω) t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [slseDeriv2_zero]; exact measurable_const
  · let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω) + ε i ω
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hg.comp (hX_meas i)).add (hε_meas i)
    have hS_meas : ∀ σ : Equiv.Perm (Fin n),
        MeasurableSet {ω | Tuple.sort (fun r : Fin n ↦ X r.val ω) = σ} := fun σ ↦ by
      have heq : {ω | Tuple.sort (fun r : Fin n ↦ X r.val ω) = σ} =
          (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j),
            {ω | X (σ i).val ω ≤ X (σ j).val ω}) ∩
          (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), ⋂ (_ : σ j < σ i),
            {ω | X (σ i).val ω < X (σ j).val ω}) := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        rw [eq_comm, Tuple.eq_sort_iff]
        refine ⟨fun ⟨hmono, hstab⟩ ↦ ⟨fun i j hij ↦ hmono hij, fun i j hij hji ↦
          (hmono hij).lt_of_ne fun hEq ↦ not_le_of_gt hji (hstab hij hEq)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 i j hij, fun i j hij hEq ↦ by
            by_contra hnot; push Not at hnot; linarith [h2 i j hij hnot]⟩⟩
      rw [heq]
      exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (hX_meas (σ i).val) (hX_meas (σ j).val)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun _ ↦
            measurableSet_lt (hX_meas (σ i).val) (hX_meas (σ j).val))
    have hmeas_sup' : ∀ (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → Ω → ℝ),
        (∀ i ∈ s, Measurable (f i)) → Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp at hs
      | insert i s hi ih =>
        intro f hf
        by_cases hs' : s.Nonempty
        · have h1 : (fun ω ↦ (insert i s).sup' hs (fun j ↦ f j ω)) =
              fun ω ↦ f i ω ⊔ s.sup' hs' (fun j ↦ f j ω) :=
            funext fun ω ↦ Finset.sup'_insert hs' (fun j ↦ f j ω)
          rw [h1]
          exact (hf i (Finset.mem_insert_self i s)).sup
            (ih hs' f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        · rw [Finset.not_nonempty_iff_eq_empty] at hs'; subst hs'
          simpa using hf i (Finset.mem_insert_self i ∅)
    have hmeas_inf' : ∀ (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → Ω → ℝ),
        (∀ i ∈ s, Measurable (f i)) → Measurable (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp at hs
      | insert i s hi ih =>
        intro f hf
        by_cases hs' : s.Nonempty
        · have h1 : (fun ω ↦ (insert i s).inf' hs (fun j ↦ f j ω)) =
              fun ω ↦ f i ω ⊓ s.inf' hs' (fun j ↦ f j ω) :=
            funext fun ω ↦ Finset.inf'_insert hs' (fun j ↦ f j ω)
          rw [h1]
          exact (hf i (Finset.mem_insert_self i s)).inf
            (ih hs' f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        · rw [Finset.not_nonempty_iff_eq_empty] at hs'; subst hs'
          simpa using hf i (Finset.mem_insert_self i ∅)
    have hiso_meas : ∀ (σ : Equiv.Perm (Fin n)) (m : Fin n),
        Measurable (fun ω ↦ isotonicOrdered (fun j : Fin n ↦ Y (σ j).val ω) m) := fun σ m ↦ by
      simp only [isotonicOrdered_def]
      refine hmeas_inf' _ _ _ fun b _ ↦ hmeas_sup' _ _ _ fun a _ ↦ ?_
      simp only [blockAvg_def]
      exact (Finset.measurable_sum _ fun j _ ↦ hY_meas (σ j).val).div_const _
    let F : Equiv.Perm (Fin n) → Ω → ℝ := fun σ ω ↦
      ∑ k : Fin (n - 1),
        (isotonicOrdered (fun j : Fin n ↦ Y (σ j).val ω) ⟨k.val + 1, by omega⟩ -
          isotonicOrdered (fun j : Fin n ↦ Y (σ j).val ω) ⟨k.val, by omega⟩) *
          (h_val⁻¹ ^ 2 * deriv K ((t - X (σ ⟨k.val + 1, by omega⟩).val ω) / h_val))
    have hF_meas : ∀ σ, Measurable (F σ) := fun σ ↦
      Finset.measurable_sum _ fun k _ ↦
        ((hiso_meas σ ⟨k.val + 1, by omega⟩).sub (hiso_meas σ ⟨k.val, by omega⟩)).mul
          (measurable_const.mul (hK.continuous_deriv.measurable.comp
            ((measurable_const.sub (hX_meas (σ ⟨k.val + 1, by omega⟩).val)).div_const h_val)))
    have hfun : (fun ω ↦ slseDeriv2 K h_val
          (fun j : Fin n ↦ X j.val ω) (fun j : Fin n ↦ Y j.val ω) t) =
        fun ω ↦ ∑ σ : Equiv.Perm (Fin n),
          Set.indicator {ω' | Tuple.sort (fun r : Fin n ↦ X r.val ω') = σ} (F σ) ω := by
      funext ω
      rw [Finset.sum_eq_single (Tuple.sort (fun r : Fin n ↦ X r.val ω))]
      · rw [Set.indicator_of_mem (by simp), slseDeriv2_apply]; rfl
      · intro σ _ hne
        rw [Set.indicator_of_notMem (by simp [Ne.symm hne])]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hfun]
    exact Finset.measurable_sum _ fun σ _ ↦ (hF_meas σ).indicator (hS_meas σ)

private lemma aestronglyMeasurable_slseDeriv2_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {K f₀ : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hae_Icc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (h_val t : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun ω ↦ slseDeriv2 K h_val
      (fun j : Fin n ↦ X j.val ω) (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) t) P := by
  have hae_Icc_all : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  refine (measurable_slseDeriv2_of_meas hK (measurable_f₀ext hf₀_mono) hX_meas hε_meas
    h_val t n).aestronglyMeasurable.congr ?_
  filter_upwards [hae_Icc_all] with ω hω
  exact congrArg (fun y ↦ slseDeriv2 K h_val (fun j : Fin n ↦ X j.val ω) y t)
    (funext fun j ↦ by
      have hj := hω j.val
      simp [ite_eq_right (not_lt.mpr hj.1), ite_eq_left hj.2])

/-- **Lemma 1** (`SLSE.tex`, Section 4, lines 539--545): under the assumptions of
Theorem 1 and $h_0(n) \sim c_0 n^{-1/9}$ ($c_0 > 0$), $\tilde{f}_{n, h_0(n)}''(t) \to_p f_0''(t)$
as $n \to \infty$. -/
theorem tendsto_prob_slseDeriv2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g f₀ f₀' f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    {t c₀ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc₀ : 0 < c₀)
    {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hf₀ : ∀ x ∈ U, HasDerivAt f₀ (f₀' x) x)
    (hf₀' : ∀ x ∈ U, HasDerivAt f₀' (f₀'' x) x)
    (hf₀'' : ContinuousOn f₀'' U)
    {h₀ : ℕ → ℝ}
    (hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1)) :
    ∀ δ > 0, Tendsto (fun n : ℕ ↦ P {ω | δ <
      |slseDeriv2 K (h₀ n) (fun j : Fin n ↦ X j.val ω)
          (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) t - f₀'' t|}) atTop (𝓝 0) := by
  have hunif := tendsto_uniform_slseDeriv2_ae hK hcσ hX_meas hε_meas hX_indep hε_indep hXε_indep
    hg_cont hg_pos hX_map hε_sub hf₀_mono ht hc₀ hU hf₀ hf₀' hf₀''
    (h := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (Eventually.of_forall fun _ ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat hh₀_asymp
  have hae_conv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ slseDeriv2 K (h₀ n)
      (fun j : Fin n ↦ X j.val ω) (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) t)
      atTop (𝓝 (f₀'' t)) := by
    filter_upwards [hunif] with ω hω
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hω (δ / 2) (half_pos hδ)] with n hn
    have h0 := hn 0 (by norm_num)
    rw [mul_zero, sub_zero] at h0
    rw [Real.dist_eq]; linarith
  obtain ⟨_, _, _, _, _, _, _, hae_Icc⟩ := density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  have htend_meas := tendstoInMeasure_of_tendsto_ae
    (fun n ↦ aestronglyMeasurable_slseDeriv2_eval hK hX_meas hε_meas hf₀_mono hae_Icc (h₀ n) t n)
    hae_conv
  rw [tendstoInMeasure_iff_dist] at htend_meas
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htend_meas δ hδ)
    (fun _ ↦ by positivity) fun n ↦ measure_mono fun ω (hω : δ < |_|) ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq]
  exact hω.le

end SecondDerivConsistency

end Papers.arxiv_2303_17988
