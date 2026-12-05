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

public import Papers.arxiv_2305_18155.VolterraEquation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Small-`p` Laplace Asymptotics (`arXiv:2305.18155v1`, Table A1)

Formalization of Appendix Part 4 (Table A1) of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Analytic continuation of the Gamma integral for `-1 < r < 0`.
2. Small-`p` asymptotics of `\bar{f}(p)` (`2 < d < 4` and `4 < d`, eq. `(A.3)`).
3. Small-`p` asymptotics of `\bar{A}(p)` (`2 < d < 2 - \alpha`, `2 - \alpha < d < 4 - \alpha`,
   and `d > 4 - \alpha`, eq. `(A.7)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section SmallPLaplaceAsymptotics

private lemma integrableOn_exp_sub_one_mul_rpow {r : ℝ} (hr1 : -1 < r) (hr0 : r < 0) :
    IntegrableOn (fun u : ℝ => (Real.exp (-u) - 1) * u ^ (r - 1)) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun u : ℝ => (Real.exp (-u) - 1) * u ^ (r - 1))
      (volume.restrict (Set.Ioi 0)) := (((Real.continuous_exp.comp continuous_neg).sub
      continuous_const).continuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun _ hu =>
      Or.inl (Set.mem_Ioi.mp hu).ne')).aestronglyMeasurable measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ((intervalIntegral.intervalIntegrable_rpow' hr1).1.mono'
      (hm.mono_set Set.Ioc_subset_Ioi_self) (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
            abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith [hu.1])))]
           exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)] :
               -(Real.exp (-u) - 1) ≤ u) (Real.rpow_nonneg hu.1.le _)).trans_eq
             (by rw [← Real.rpow_one_add' hu.1.le (by linarith), add_sub_cancel])))
    ((integrableOn_Ioi_rpow_of_lt (a := r - 1) (c := 1) (by linarith) one_pos).mono'
      (hm.mono_set (Set.Ioi_subset_Ioi zero_le_one)) (ae_restrict_of_forall_mem measurableSet_Ioi
        fun u hu => by
          have h0 : 0 < u := zero_lt_one.trans hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h0 _),
            abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
          exact mul_le_of_le_one_left (Real.rpow_nonneg h0.le _) (by linarith [Real.exp_pos (-u)])))

/-- Analytically continued Gamma integral for $-1 < r < 0$:
$\int_0^\infty (e^{-u} - 1) u^{r - 1}\,du = \Gamma(r)$. -/
theorem integral_exp_sub_one_mul_rpow_eq_gamma {r : ℝ} (hr1 : -1 < r) (hr0 : r < 0) :
    ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (r - 1) = Real.Gamma r := by
  let F : ℝ → ℝ := fun u => (Real.exp (-u) - 1) * (u ^ r / r)
  let F' : ℝ → ℝ := fun u => -Real.exp (-u) * (u ^ r / r) + (Real.exp (-u) - 1) * u ^ (r - 1)
  have hslp : Tendsto (fun u : ℝ => (Real.exp (-u) - 1) / u) (𝓝[>] 0) (𝓝 (-1)) :=
    (((hasDerivAt_iff_tendsto_slope.mp ((hasDerivAt_neg (0 : ℝ)).exp.congr_deriv
      (by simp))).mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with u _; simp [slope_def_field]))
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show F 0 = 0 by simp [F], ← Set.insert_Ioi, nhdsWithin_insert,
      tendsto_sup]
    refine ⟨by simpa [F] using tendsto_pure_nhds F 0, ?_⟩
    refine (by simpa using hslp.mul ((((Continuous.rpow_const continuous_id fun _ =>
      Or.inr (by linarith : 0 ≤ r + 1)).tendsto' 0 0 (Real.zero_rpow (by linarith))).div_const r)
      |>.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun u : ℝ => (Real.exp (-u) - 1) / u * (u ^ (r + 1) / r)) (𝓝[>] 0) (𝓝 0)).congr'
      ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu0 : 0 < u)
    dsimp only [F]; rw [Real.rpow_add hu0, Real.rpow_one]; field_simp [hu0.ne', hr0.ne]
  have hgam_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * (u ^ r / r)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((Real.GammaIntegral_convergent (by linarith : 0 < r + 1)).div_const r)
      (fun _ _ => by rw [add_sub_cancel_right]; ring) measurableSet_Ioi
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < -r)).congr
        fun u : ℝ => (by rw [neg_neg] : u ^ (-(-r)) = u ^ r)).div_const (-r))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu r),
      abs_of_neg hr0]
    exact mul_le_of_le_one_left (div_nonneg (Real.rpow_nonneg hu.le _) (by linarith))
      (abs_le.mpr ⟨by linarith [Real.exp_pos (-u)],
        by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]⟩)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f' := F') hcont (fun u hu =>
    (((hasDerivAt_neg u).exp.sub_const 1).mul ((Real.hasDerivAt_rpow_const (p := r)
      (Or.inl hu.ne')).div_const r)).congr_deriv (by dsimp only [F']; field_simp [hr0.ne]))
    ((hgam_int.neg.add (integrableOn_exp_sub_one_mul_rpow hr1 hr0)).congr_fun
      (fun _ _ => by simp only [F', Pi.add_apply, Pi.neg_apply, neg_mul]) measurableSet_Ioi)
    htend
  have hgam_val : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (u ^ r / r) = Real.Gamma r := by
    rw [show (fun u : ℝ => Real.exp (-u) * (u ^ r / r)) = fun u => r⁻¹ *
      (Real.exp (-u) * u ^ ((r + 1) - 1)) by ext u; rw [add_sub_cancel_right]; ring,
      integral_const_mul, ← Real.Gamma_eq_integral (by linarith : 0 < r + 1),
      Real.Gamma_add_one hr0.ne]; field_simp [hr0.ne]
  have hadd : ∫ u in Set.Ioi (0 : ℝ), F' u = -Real.Gamma r +
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) - 1) * u ^ (r - 1) := by
    simpa [F', neg_mul, integral_neg, hgam_val] using
      integral_add hgam_int.neg (integrableOn_exp_sub_one_mul_rpow hr1 hr0)
  rw [show F 0 = 0 by simp [F], sub_zero] at hftc; linarith

private lemma tendsto_laplace_sub_c_rpow {φ : ℝ → ℝ} {γ L C c : ℝ} (hφ_cont : Continuous φ)
    (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) (hφ_bd : ∀ t : ℝ, 0 ≤ t → φ t ≤ C * (1 + t) ^ (-γ / 2))
    (hφ_lim : Tendsto (fun t : ℝ => t ^ (γ / 2) * φ t) atTop (𝓝 L))
    (hφ_lap : ∀ p : ℝ, 0 < p → IntegrableOn (fun t => Real.exp (-p * t) * φ t) (Set.Ioi 0))
    (hc : (c = 0 ∧ 0 < γ ∧ γ < 2) ∨ (c = 1 ∧ 2 < γ ∧ γ < 4 ∧ IntegrableOn φ (Set.Ioi 0))) :
    Tendsto (fun p : ℝ => (LaplaceTransform.realLaplaceTransform φ p -
        c * ∫ t in Set.Ioi 0, φ t) / p ^ (γ / 2 - 1))
      (𝓝[>] 0) (𝓝 (L * Real.Gamma (1 - γ / 2))) := by
  let F : ℝ → ℝ → ℝ := fun p u =>
    (Real.exp (-u) - c) * u ^ (-γ / 2) * ((u / p) ^ (γ / 2) * φ (u / p))
  let bound : ℝ → ℝ := fun u => C * |(Real.exp (-u) - c) * u ^ ((1 - γ / 2) - 1)|
  have hF_eq : ∀ᶠ p : ℝ in 𝓝[>] 0, (LaplaceTransform.realLaplaceTransform φ p -
      c * ∫ t in Set.Ioi 0, φ t) / p ^ (γ / 2 - 1) = ∫ u in Set.Ioi (0 : ℝ), F p u := by
    filter_upwards [self_mem_nhdsWithin] with p (hp0 : 0 < p)
    have hdiff : LaplaceTransform.realLaplaceTransform φ p - c * ∫ t in Set.Ioi 0, φ t =
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-p * t) - c) * φ t := by
      rcases hc with ⟨rfl, _, _⟩ | ⟨rfl, _, _, hφ_int⟩
      · simp [LaplaceTransform.realLaplaceTransform_def]
      · simpa [LaplaceTransform.realLaplaceTransform_def, sub_mul] using
          (integral_sub (hφ_lap p hp0) hφ_int).symm
    have hcomp := integral_comp_mul_left_Ioi (fun u => (Real.exp (-u) - c) * φ (u / p)) 0 hp0
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [hdiff, (setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        rw [mul_div_cancel_left₀ t hp0.ne', neg_mul]).symm.trans hcomp, div_eq_mul_inv,
      mul_comm _ (p ^ (γ / 2 - 1))⁻¹, ← mul_assoc, show (p ^ (γ / 2 - 1))⁻¹ * p⁻¹ =
        (p ^ (γ / 2))⁻¹ by rw [← Real.rpow_neg_one p, ← Real.rpow_neg hp0.le,
        ← Real.rpow_add hp0, show -(γ / 2 - 1) + -1 = -(γ / 2) by ring, Real.rpow_neg hp0.le],
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu0 => ?_
    have hu1 : u ^ (-γ / 2) * u ^ (γ / 2) = 1 := by
      rw [← Real.rpow_add hu0, show -γ / 2 + γ / 2 = 0 by ring, Real.rpow_zero]
    dsimp only [F]; rw [Real.div_rpow hu0.le hp0.le]
    linear_combination ((Real.exp (-u) - c) * φ (u / p) * (p ^ (γ / 2))⁻¹) * hu1.symm
  have hlim_val : ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) - c) * u ^ (-γ / 2) * L =
      L * Real.Gamma (1 - γ / 2) := by
    rw [integral_mul_const, mul_comm]; congr 1
    rcases hc with ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [Real.Gamma_eq_integral (by linarith : 0 < 1 - γ / 2)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by rw [sub_zero]; ring_nf
    · rw [← integral_exp_sub_one_mul_rpow_eq_gamma (r := 1 - γ / 2) (by linarith) (by linarith)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring_nf
  rw [← hlim_val]
  refine (tendsto_integral_filter_of_dominated_convergence (F := F) bound
    (Eventually.mono self_mem_nhdsWithin fun p hp =>
      ((((Real.continuous_exp.comp continuous_neg).sub continuous_const).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id fun _ hu => Or.inl (Set.mem_Ioi.mp hu).ne')).mul
        ((ContinuousOn.rpow_const (continuousOn_id.div_const p) fun _ hu =>
          Or.inl (div_pos hu hp).ne').mul (hφ_cont.comp
          (continuous_id.div_const p)).continuousOn)).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [self_mem_nhdsWithin] with p hp
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
        have hup0 : 0 < u / p := div_pos hu hp; have hφ0 := hφ_nn (u / p) hup0.le
        have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left (hφ0.trans (hφ_bd (u / p) hup0.le))
          (Real.rpow_pos_of_pos (by linarith) _)
        have hmul_le : (u / p) ^ (γ / 2) * φ (u / p) ≤ C := (mul_le_mul_of_nonneg_left
          ((hφ_bd (u / p) hup0.le).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            hup0 (by linarith) (by rcases hc with h | h <;> linarith)) hC0))
          (Real.rpow_nonneg hup0.le _)).trans_eq (by rw [mul_left_comm, ← Real.rpow_add hup0,
            show γ / 2 + -γ / 2 = 0 by ring, Real.rpow_zero, mul_one])
        dsimp only [F, bound]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
          (Real.rpow_nonneg hup0.le _) hφ0), show (1 - γ / 2 : ℝ) - 1 = -γ / 2 by ring, mul_comm C]
        exact mul_le_mul_of_nonneg_left hmul_le (abs_nonneg _))
    (by rcases hc with ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩
        · exact IntegrableOn.congr_fun ((Real.GammaIntegral_convergent
              (by linarith : 0 < 1 - γ / 2)).const_mul C)
            (fun u hu => by dsimp only [bound]; rw [sub_zero, abs_of_pos (mul_pos (Real.exp_pos _)
              (Real.rpow_pos_of_pos hu _))]) measurableSet_Ioi
        · exact (integrableOn_exp_sub_one_mul_rpow (r := 1 - γ / 2) (by linarith)
            (by linarith)).abs.const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hφ_lim.comp
      ((tendsto_inv_nhdsGT_zero.const_mul_atTop hu).congr fun p => (div_eq_mul_inv u p).symm))
      |>.const_mul _)).congr' (hF_eq.mono fun _ h => h.symm)

private lemma tendsto_moment_sub_laplace_rpow_high {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) (hφ_int0 : IntegrableOn φ (Set.Ioi 0))
    (hφ_int1 : IntegrableOn (fun t => t * φ t) (Set.Ioi 0))
    (hφ_lap : ∀ p : ℝ, 0 < p → IntegrableOn (fun t => Real.exp (-p * t) * φ t) (Set.Ioi 0)) :
    Tendsto (fun p : ℝ => ((∫ t in Set.Ioi 0, φ t) - LaplaceTransform.realLaplaceTransform φ p) / p)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi 0, t * φ t)) := by
  let F : ℝ → ℝ → ℝ := fun p t => ((1 - Real.exp (-p * t)) / p) * φ t
  refine (tendsto_integral_filter_of_dominated_convergence (F := F) (fun t => t * φ t) (l := 𝓝[>] 0)
    (Eventually.mono self_mem_nhdsWithin fun p _ => ((((continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const p).mul
      hφ_cont).continuousOn).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [self_mem_nhdsWithin] with p (hp0 : 0 < p)
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) => ?_
        dsimp only [F]; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by
          linarith [Real.exp_le_one_iff.mpr (by nlinarith : -p * t ≤ 0)]) hp0.le) (hφ_nn t ht0.le))]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp0).mpr (by
          linarith [Real.add_one_le_exp (-p * t)])) (hφ_nn t ht0.le))
    hφ_int1 (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
      have hd : HasDerivAt (fun x : ℝ => -Real.exp (-(t * x))) t 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul t).fun_neg.exp.fun_neg).congr_deriv (by simp)
      refine (((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono 0 fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))).congr' ?_).mul_const (φ t)
      filter_upwards [self_mem_nhdsWithin] with p _
      simp [slope_def_field, Real.exp_zero, mul_comm p t]; ring)).congr'
    (by filter_upwards [self_mem_nhdsWithin] with p hp
        rw [LaplaceTransform.realLaplaceTransform_def, ← integral_sub hφ_int0 (hφ_lap p hp),
          div_eq_inv_mul, ← integral_const_mul]
        exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ => by dsimp only [F]; ring).symm)

private lemma tendsto_laplace_auxA_core {d α c : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α) (hα0 : α < 0)
    (hc : (c = 0 ∧ 0 < d + α ∧ d + α < 2) ∨
      (c = 1 ∧ 2 < d + α ∧ d + α < 4 ∧ IntegrableOn (auxA d α) (Set.Ioi 0))) :
    Tendsto (fun p : ℝ => (LaplaceTransform.realLaplaceTransform (auxA d α) p -
        c * momentA d α 0) / p ^ ((d + α) / 2 - 1)) (𝓝[>] 0) (𝓝 (algebraicAmpA d α)) := by
  obtain ⟨C, _, hbd⟩ := auxA_bound hd hα1 hα0; rw [momentA_def, algebraicAmpA_def]
  simpa [mul_assoc] using tendsto_laplace_sub_c_rpow (continuous_auxA d hα1)
    (fun t _ => (auxA_pos d hα1 hα0 t).le)
    (fun t ht => by simpa [show -((d + α) / 2) = -(d + α) / 2 by ring] using hbd t ht)
    (tendsto_auxA_rpow d hα1 hα0) (fun p hp => integrableOn_exp_neg_mul_auxA hd hα1 hα0 hp) hc

/-- Small-$p$ asymptotic of $\bar{f}(p) - A_0$ for $2 < d < 4$ (Table A1, eq. (A.3)). -/
theorem tendsto_laplace_auxF_sub_momentF_mid {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4) :
    Tendsto (fun p : ℝ =>
        (LaplaceTransform.realLaplaceTransform (auxF d) p - momentF d 0) / p ^ (d / 2 - 1))
      (𝓝[>] 0) (𝓝 (algebraicAmpF d)) := by
  obtain ⟨C, _, hbd⟩ := auxF_bound (by linarith); rw [momentF_def, algebraicAmpF_def]
  simpa using tendsto_laplace_sub_c_rpow (continuous_auxF d) (fun t _ => (auxF_pos d t).le) hbd
    (tendsto_auxF_rpow d) (fun p hp => integrableOn_exp_neg_mul_auxF (d := d) (by linarith) hp)
    (Or.inr ⟨rfl, hd2, hd4,
      by simpa using integrableOn_pow_mul_auxF (i := 0) (by norm_num; linarith)⟩)

/-- Small-$p$ asymptotic of $A_0 - \bar{f}(p)$ for $d > 4$ (Table A1, eq. (A.3)). -/
theorem tendsto_momentF_sub_laplace_auxF_high {d : ℝ} (hd : 4 < d) :
    Tendsto (fun p : ℝ => (momentF d 0 - LaplaceTransform.realLaplaceTransform (auxF d) p) / p)
      (𝓝[>] 0) (𝓝 (momentF d 1)) := by
  rw [momentF_def, momentF_def]
  simpa using tendsto_moment_sub_laplace_rpow_high (continuous_auxF d)
    (fun t _ => (auxF_pos d t).le)
    (by simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith))
    (by simpa using integrableOn_pow_mul_auxF (d := d) (i := 1) (by norm_num; linarith))
    (fun p hp => integrableOn_exp_neg_mul_auxF (d := d) (by linarith) hp)

/-- Small-$p$ asymptotic of $\bar{A}(p)$ for $2 < d < 2 - \alpha$ (Table A1, eq. (A.7)). -/
theorem tendsto_laplace_auxA_low {d α : ℝ} (hd2 : 2 < d) (hd_hi : d < 2 - α) (hα1 : -1 < α)
    (hα0 : α < 0) :
    Tendsto (fun p : ℝ =>
        LaplaceTransform.realLaplaceTransform (auxA d α) p / p ^ ((d + α) / 2 - 1))
      (𝓝[>] 0) (𝓝 (algebraicAmpA d α)) := by
  simpa using tendsto_laplace_auxA_core (d := d) (c := 0) (by linarith) hα1 hα0
    (Or.inl ⟨rfl, by linarith, by linarith⟩)

/-- Small-$p$ asymptotic of $\bar{A}(p) - \mathscr{A}_0$ for $2 - \alpha < d < 4 - \alpha$
(Table A1, eq. (A.7)). -/
theorem tendsto_laplace_auxA_sub_momentA_mid {d α : ℝ} (hd_lo : 2 - α < d) (hd_hi : d < 4 - α)
    (hα1 : -1 < α) (hα0 : α < 0) :
    Tendsto (fun p : ℝ =>
        (LaplaceTransform.realLaplaceTransform (auxA d α) p - momentA d α 0) /
          p ^ ((d + α) / 2 - 1))
      (𝓝[>] 0) (𝓝 (algebraicAmpA d α)) := by
  simpa using tendsto_laplace_auxA_core (d := d) (c := 1) (by linarith) hα1 hα0
    (Or.inr ⟨rfl, by linarith, by linarith,
      by simpa using integrableOn_pow_mul_auxA (d := d) (i := 0) hα1 hα0 (by norm_num; linarith)⟩)

/-- Small-$p$ asymptotic of $\mathscr{A}_0 - \bar{A}(p)$ for $d > 4 - \alpha$ (Table A1,
eq. (A.7)). -/
theorem tendsto_momentA_sub_laplace_auxA_high {d α : ℝ} (hd : 4 - α < d) (hα1 : -1 < α)
    (hα0 : α < 0) :
    Tendsto (fun p : ℝ =>
        (momentA d α 0 - LaplaceTransform.realLaplaceTransform (auxA d α) p) / p)
      (𝓝[>] 0) (𝓝 (momentA d α 1)) := by
  rw [momentA_def, momentA_def]
  simpa using tendsto_moment_sub_laplace_rpow_high (continuous_auxA d hα1)
    (fun t _ => (auxA_pos d hα1 hα0 t).le)
    (by simpa using integrableOn_pow_mul_auxA (d := d) (i := 0) hα1 hα0 (by norm_num; linarith))
    (by simpa using integrableOn_pow_mul_auxA (d := d) (i := 1) hα1 hα0 (by norm_num; linarith))
    (fun p hp => integrableOn_exp_neg_mul_auxA (d := d) (by linarith) hα1 hα0 hp)

end SmallPLaplaceAsymptotics

end Papers.arxiv_2305_18155

end
