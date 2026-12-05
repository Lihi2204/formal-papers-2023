module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.LRDCovarianceLog

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.LogAndDirichletLimits
import Papers.arxiv_2301_02015.OscillatoryIntegrals
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Logarithmic-Boundary and Unified Supercritical LRD Covariance Limits

Formalizes the supercritical partial-sum covariance limit `\eqref{Rlim}` at the logarithmic
boundary $\upsilon_1 = 1$, $\gamma > \gamma_0 = 1 / \upsilon_2$ (with the sharp repaired limit
constant $4\pi L(1, 0)(\gamma \upsilon_2 - 1)$) and combines all three $\upsilon_1$ cases into
`tendsto_scaledCov_lrd_gt` for Donatas Surgailis, *Scaling transition for singular linear random
fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `tendsto_scaledCov_lrd_gt_of_eq_one`: logarithmic supercritical limit at $\upsilon_1 = 1$.
- `tendsto_scaledCov_lrd_gt`: unified supercritical covariance limit for $\gamma > \gamma_0$.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{Rlim}`,
  `\eqref{R2prime}`–`\eqref{kappa1}`, Theorem 1.

## Formalization notes
- In Eq. (3.13), the preprint states $\kappa_+^2 = 4\pi L(1,0)\gamma\upsilon_2$
  for $\upsilon_1 = 1$, $\gamma > 1/\upsilon_2$; the sharp asymptotic value is
  $4\pi L(1,0)(\gamma \upsilon_2 - 1)$.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

section LogarithmicBoundaryLimit

/-- Supercritical covariance limit for $\upsilon_1 = 1$ and $\gamma > \gamma_0 = 1 / \upsilon_2$
in Theorem 1, with the sharp repaired constant $4\pi L(1, 0)(\gamma \upsilon_2 - 1)$
(`\eqref{kappa1}`). -/
theorem tendsto_scaledCov_lrd_gt_of_eq_one {v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD 1 v₂ L f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hgamma : 1 / v₂ < gamma) (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov f (fun l _ ↦ lrdNorm 1 v₂ gamma l) lam gamma x y) atTop
      (𝓝 (lrdKappaPlusSq 1 v₂ gamma L * fbsKernel2D 1 (1 / 2) x y)) := by
  have hx1p : 0 < x.1.1 := x.2.1
  have hx2p : 0 < x.1.2 := x.2.2
  have hy1p : 0 < y.1.1 := y.2.1
  have hy2p : 0 < y.1.2 := y.2.2
  have hgp : 0 < gamma := lt_trans (div_pos zero_lt_one hF.v₂_pos) hgamma
  have hbeta : 0 < gamma * v₂ - 1 := sub_pos.mpr ((div_lt_iff₀ hF.v₂_pos).mp hgamma)
  have hgv_pos : 0 < gamma * v₂ := mul_pos hgp hF.v₂_pos
  obtain ⟨M_L, hM_L_pos, hM_L⟩ :=
    abs_le_of_isGeneralizedInvariant zero_lt_one hF.v₂_pos hF.cont_L hF.inv_L
  obtain ⟨Cf, hCf_pos, hf_bd⟩ := exists_bound_f_div_anisoRadial hF hf_nn
  obtain ⟨Cy, hCy_pos, hby⟩ := norm_dirichlet_pair_prod_le x.2.2 y.2.2
  obtain ⟨C_proj, hC_proj_pos, hproj⟩ := abs_log_inv_mul_integral_proj_le hgv_pos hF.v₂_pos
    (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) _) (fun _ _ _ _ ↦ rfl)
  let My : ℝ := max 1 (max (2 / x.1.2) (2 / y.1.2))
  let S : ℝ → Set (ℝ × ℝ) := fun lam ↦
    Set.Icc (-lam ^ (gamma * v₂) * Real.pi) (lam ^ (gamma * v₂) * Real.pi) ×ˢ
      Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
  let K₁ : ℝ → ℝ → ℂ := fun lam u₁ ↦
    (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂)) *
      starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u₁ / lam ^ (gamma * v₂)))
  let K₂ : ℝ → ℝ → ℂ := fun lam u₂ ↦
    ((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u₂ / lam ^ gamma) *
      starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u₂ / lam ^ gamma))
  let f₀ : ℝ × ℝ → ℝ := fun u ↦ L u / anisoRadial 1 v₂ u
  let G : ℝ → ℝ × ℝ → ℝ := fun lam ↦
    rescaledCovIntegrand f lam gamma (lam ^ (gamma * v₂)) (lam ^ gamma) (lam ^ (-(gamma * v₂))) x y
  let G₁ : ℝ → ℝ × ℝ → ℝ := fun lam u ↦
    (S lam).indicator (fun u ↦ (K₁ lam u.1 * K₂ lam u.2).re * f₀ u) u
  let G₂ : ℝ → ℝ × ℝ → ℝ := fun lam u ↦
    (S lam).indicator (fun u ↦ (K₁ lam u.1 * K₂ lam u.2).re *
      (lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) - f₀ u)) u
  have hw_eq : ∀ {lam : ℝ}, Real.exp 1 ≤ lam →
      (lrdNorm 1 v₂ gamma lam) ^ (-2 : ℤ) * lam ^ 2 * (lam ^ gamma) ^ 2 *
        (lam ^ (gamma * v₂) * lam ^ gamma)⁻¹ =
      (Real.log lam)⁻¹ * lam ^ (-(gamma * v₂)) := fun {lam} hlamE ↦ by
    have hlam : 0 < lam := lt_of_lt_of_le (Real.exp_pos 1) hlamE
    have hlog : 1 ≤ Real.log lam := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlamE
    rw [lrdNorm_def, lrdH_of_le hgamma.le, lrdHp1_of_one_le le_rfl, lrdHp2_of_one_le le_rfl]
    simp only [hgamma, true_and, true_or, ↓reduceIte, max_eq_left hlog]
    have hlog_pos : 0 < Real.log lam := by linarith
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam _
    have hlgv : 0 < lam ^ (gamma * v₂) := Real.rpow_pos_of_pos hlam _
    rw [mul_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_intCast (Real.log lam ^ _),
      ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlog_pos.le,
      show ((1 / 2 : ℝ) * ((-2 : ℤ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      mul_inv, ← Real.rpow_two lam, ← Real.rpow_two (lam ^ gamma), ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg_one (lam ^ (gamma * v₂)), ← Real.rpow_neg_one (lam ^ gamma),
      ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le]
    have hfac : lam ^ ((1 + gamma * ((1 + v₂ - v₂ / 1) / 2)) * (-2 : ℤ)) *
          lam ^ (2 : ℝ) * lam ^ (gamma * 2) *
          (lam ^ (gamma * v₂ * -1) * lam ^ (gamma * -1)) =
        lam ^ (-(gamma * v₂)) := by
      simp only [← Real.rpow_add hlam]
      congr 1; push_cast; ring
    calc lam ^ ((1 + gamma * ((1 + v₂ - v₂ / 1) / 2)) * (-2 : ℤ)) * (Real.log lam)⁻¹ *
          lam ^ (2 : ℝ) * lam ^ (gamma * 2) * (lam ^ (gamma * v₂ * -1) * lam ^ (gamma * -1))
        = (Real.log lam)⁻¹ * (lam ^ ((1 + gamma * ((1 + v₂ - v₂ / 1) / 2)) * (-2 : ℤ)) *
            lam ^ (2 : ℝ) * lam ^ (gamma * 2) *
            (lam ^ (gamma * v₂ * -1) * lam ^ (gamma * -1))) := by
          ring
      _ = (Real.log lam)⁻¹ * lam ^ (-(gamma * v₂)) := by rw [hfac]
  have hKer_bd : ∀ {lam : ℝ}, 0 < lam → My ≤ lam ^ gamma → ∀ u ∈ S lam,
      |(K₁ lam u.1 * K₂ lam u.2).re| ≤ x.1.1 * y.1.1 * Cy * (1 + u.2 ^ 2)⁻¹ :=
    fun {lam} hlam hlam2 u hu ↦ by
      have h1x := norm_dirichlet_super_le (beta := 1) (alpha := 1) hlam x.2.1
        (u.1 / lam ^ (gamma * v₂) * lam)
      have h1y := norm_dirichlet_super_le (beta := 1) (alpha := 1) hlam y.2.1
        (u.1 / lam ^ (gamma * v₂) * lam)
      simp only [Real.rpow_one, mul_div_cancel_right₀ _ hlam.ne'] at h1x h1y
      have h1 : ‖K₁ lam u.1‖ ≤ x.1.1 * y.1.1 := by
        dsimp only [K₁]
        rw [norm_mul _ (starRingEnd ℂ _), RCLike.norm_conj]
        exact mul_le_mul h1x h1y (norm_nonneg _) x.2.1.le
      have hu2 : |u.2| ≤ lam ^ gamma * Real.pi := abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩
      have h2 := hby hgp hlam2 hu2
      exact (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le
        ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)))
  have hG₁_int : ∀ {lam : ℝ}, 0 < lam → My ≤ lam ^ gamma → Integrable (G₁ lam) volume :=
    fun {lam} hlam hlam2 ↦ by
      let B₁ : ℝ := lam ^ (gamma * v₂) * Real.pi
      have hB₁_nn : 0 ≤ B₁ := mul_nonneg (Real.rpow_nonneg hlam.le _) Real.pi_pos.le
      let W₁ : Set (ℝ × ℝ) := Set.Icc (-B₁) B₁ ×ˢ (Set.univ : Set ℝ)
      have hS_sub : S lam ⊆ W₁ := fun u hu ↦ ⟨by simpa [B₁] using hu.1, Set.mem_univ _⟩
      have hdom_int := (integrable_indicator_one_add_sq_inv_div_anisoRadial hF.v₂_pos
        hB₁_nn).const_mul (x.1.1 * y.1.1 * Cy * M_L)
      have hm_K12 : Measurable fun u : ℝ × ℝ ↦ (K₁ lam u.1 * K₂ lam u.2).re := by
        have hd : ∀ (k : ℕ) (s : ℝ), Measurable fun t : ℝ ↦ dirichletSum k (t / s) := fun k s ↦ by
          have hfun : (fun t : ℝ ↦ dirichletSum k (t / s)) =
              fun t : ℝ ↦ ∑ j ∈ Finset.Icc (1 : ℤ) k,
                Complex.exp (Complex.I * (j : ℂ) * ((t / s : ℝ) : ℂ)) :=
            funext fun t ↦ dirichletSum_def k (t / s)
          rw [hfun]
          exact Finset.measurable_sum _ fun _ _ ↦ Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (continuous_id.div_const s).measurable))
        have hm1 : Measurable fun u : ℝ × ℝ ↦ K₁ lam u.1 :=
          (measurable_const.mul ((hd _ _).comp measurable_fst)).mul
            (Complex.continuous_conj.measurable.comp
              (measurable_const.mul ((hd _ _).comp measurable_fst)))
        have hm2 : Measurable fun u : ℝ × ℝ ↦ K₂ lam u.2 :=
          (measurable_const.mul ((hd _ _).comp measurable_snd)).mul
            (Complex.continuous_conj.measurable.comp
              (measurable_const.mul ((hd _ _).comp measurable_snd)))
        exact Complex.continuous_re.measurable.comp (hm1.mul hm2)
      have hm_f0 : AEStronglyMeasurable f₀ volume := by
        have hm_rho : Measurable fun u : ℝ × ℝ ↦ (anisoRadial 1 v₂ u)⁻¹ :=
          ((((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr zero_le_one).add
            ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦
              Or.inr hF.v₂_pos.le)).measurable).inv
        exact ((aesm_of_continuousOn_compl_zero hF.cont_L).mul hm_rho.aestronglyMeasurable).congr
          (.of_forall fun u ↦ by simp [f₀, div_eq_mul_inv])
      have hG₁_meas : AEStronglyMeasurable (G₁ lam) volume :=
        ((hm_K12.aestronglyMeasurable.mul hm_f0).indicator
          (measurableSet_Icc.prod measurableSet_Icc))
      refine hdom_int.mono' hG₁_meas ?_
      filter_upwards [compl_mem_ae_iff.mpr volume_singleton_zero_prod] with u hu
      by_cases hmem : u ∈ S lam
      · have hden : 0 < anisoRadial 1 v₂ u := anisoRadial_pos_of_ne_zero zero_lt_one hF.v₂_pos hu
        have hf0_bd : |f₀ u| ≤ M_L * (anisoRadial 1 v₂ u)⁻¹ := by
          rw [show f₀ u = L u / anisoRadial 1 v₂ u from rfl, abs_div, abs_of_pos hden,
            div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hM_L u hu) (inv_nonneg.mpr hden.le)
        dsimp only [G₁]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hS_sub hmem), Real.norm_eq_abs,
          abs_mul]
        calc |(K₁ lam u.1 * K₂ lam u.2).re| * |f₀ u|
            ≤ (x.1.1 * y.1.1 * Cy * (1 + u.2 ^ 2)⁻¹) * (M_L * (anisoRadial 1 v₂ u)⁻¹) :=
              mul_le_mul (hKer_bd hlam hlam2 u hmem) hf0_bd (abs_nonneg _) (by positivity)
          _ = (x.1.1 * y.1.1 * Cy * M_L) * ((1 + u.2 ^ 2)⁻¹ * (anisoRadial 1 v₂ u)⁻¹) := by ring
      · dsimp only [G₁]
        rw [Set.indicator_of_notMem hmem, norm_zero]
        have hnn : 0 ≤ (1 + u.2 ^ 2)⁻¹ * (anisoRadial 1 v₂ u)⁻¹ := by
          have : 0 ≤ anisoRadial 1 v₂ u := anisoRadial_nonneg 1 v₂ u
          positivity
        exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ hnn) u)
  have hG₁_lim : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, G₁ lam u) atTop
      (𝓝 (lrdKappaPlusSq 1 v₂ gamma L * fbsKernel2D 1 (1 / 2) x y)) := by
    let H : ℝ → ℝ → ℝ := fun lam u₂ ↦ (Real.log lam)⁻¹ * ∫ u₁ : ℝ, G₁ lam (u₁, u₂)
    have hI_log_int : Integrable (fun u₂ : ℝ ↦ (1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹)
        volume :=
      integrable_one_add_abs_log_mul_one_add_sq_inv
    let bound : ℝ → ℝ := fun u₂ ↦
      (x.1.1 * y.1.1 * Cy * M_L * C_proj) * ((1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹)
    have hbound_int : Integrable bound volume := hI_log_int.const_mul _
    have hH_meas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable (H lam) volume := by
      filter_upwards [eventually_ge_atTop (Real.exp 1),
        (tendsto_rpow_atTop hgp).eventually (eventually_ge_atTop My)] with lam hlamE hlam2
      have hlam : 0 < lam := lt_of_lt_of_le (Real.exp_pos 1) hlamE
      have hint := hG₁_int hlam hlam2
      rw [Measure.volume_eq_prod] at hint
      exact hint.integral_prod_right.aestronglyMeasurable.const_mul _
    have hH_bd : ∀ᶠ lam : ℝ in atTop, ∀ᵐ u₂ : ℝ ∂volume, ‖H lam u₂‖ ≤ bound u₂ := by
      filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1)),
        (tendsto_rpow_atTop hgp).eventually (eventually_ge_atTop My)] with lam hlam hlam2
      have hlam2' : 2 ≤ lam := (le_max_left _ _).trans hlam
      have hlamE : Real.exp 1 ≤ lam := (le_max_right _ _).trans hlam
      have hlam_pos : 0 < lam := by linarith
      have hlog_pos : 0 < Real.log lam := Real.log_pos (by linarith)
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
      have ha : 0 < |u₂| ^ v₂ := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
      by_cases hu₂_mem : u₂ ∈ Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
      · set B₁ : ℝ := lam ^ (gamma * v₂) * Real.pi
        have hB₁_neg : -B₁ = -lam ^ (gamma * v₂) * Real.pi := by dsimp only [B₁]; ring
        have hslice_eq : (fun u₁ : ℝ ↦ G₁ lam (u₁, u₂)) =
            (Set.Icc (-B₁) B₁).indicator
              fun u₁ : ℝ ↦ (K₁ lam u₁ * K₂ lam u₂).re * f₀ (u₁, u₂) := by
          ext u₁
          have hm : (u₁, u₂) ∈ S lam ↔ u₁ ∈ Set.Icc (-B₁) B₁ := by
            simp only [S, B₁, Set.mem_prod, neg_mul]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa [neg_mul] using hu₂_mem⟩⟩
          by_cases h1 : u₁ ∈ Set.Icc (-B₁) B₁
          · dsimp only [G₁]
            rw [Set.indicator_of_mem (hm.mpr h1), Set.indicator_of_mem h1]
          · dsimp only [G₁]
            rw [Set.indicator_of_notMem (mt hm.mp h1), Set.indicator_of_notMem h1]
        have hint_slice : IntegrableOn (fun u₁ : ℝ ↦ (K₁ lam u₁ * K₂ lam u₂).re * f₀ (u₁, u₂))
            (Set.Icc (-B₁) B₁) volume := by
          have hint1 := hG₁_int hlam_pos hlam2
          have h1d : Integrable (fun u₁ : ℝ ↦ G₁ lam (u₁, u₂)) volume := by
            have hdom1 : Integrable (fun u₁ : ℝ ↦ (x.1.1 * y.1.1 * Cy * M_L) *
                (Set.Icc (-B₁) B₁).indicator
                  (fun u₁ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹) u₁) volume := by
              have hcont : Continuous fun u₁ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹ :=
                continuous_const.mul ((continuous_abs.add continuous_const).inv₀
                  fun u₁ ↦ (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha).ne')
              exact (hcont.continuousOn.integrableOn_Icc.integrable_indicator
                measurableSet_Icc).const_mul _
            have hmeas1 : AEStronglyMeasurable (fun u₁ : ℝ ↦ G₁ lam (u₁, u₂)) volume := by
              rw [hslice_eq]
              have hc : Continuous fun u₁ : ℝ ↦ (K₁ lam u₁ * K₂ lam u₂).re * f₀ (u₁, u₂) := by
                have hc1 : Continuous fun u₁ : ℝ ↦ dirichletSum ⌊lam * x.1.1⌋.toNat
                    (u₁ / lam ^ (gamma * v₂)) := by
                  simp only [dirichletSum_def]; fun_prop
                have hc2 : Continuous fun u₁ : ℝ ↦ dirichletSum ⌊lam * y.1.1⌋.toNat
                    (u₁ / lam ^ (gamma * v₂)) := by
                  simp only [dirichletSum_def]; fun_prop
                have hcK : Continuous fun u₁ : ℝ ↦ K₁ lam u₁ :=
                  (continuous_const.mul hc1).mul
                    (Complex.continuous_conj.comp (continuous_const.mul hc2))
                have hcL : Continuous fun u₁ : ℝ ↦ L (u₁, u₂) :=
                  continuous_iff_continuousAt.mpr fun u₁ ↦
                    (hF.cont_L.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
                      (fun h0 ↦ hu₂ (congrArg Prod.snd h0)))).comp
                      (continuous_id.prodMk continuous_const).continuousAt
                have hcr : Continuous fun u₁ : ℝ ↦ anisoRadial 1 v₂ (u₁, u₂) := by
                  simp_rw [anisoRadial_apply, Real.rpow_one]
                  exact continuous_abs.add continuous_const
                exact (Complex.continuous_re.comp (hcK.mul continuous_const)).mul
                  (hcL.div hcr fun u₁ ↦ by
                    rw [anisoRadial_apply, Real.rpow_one]
                    exact (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha).ne')
              exact (hc.aestronglyMeasurable.indicator measurableSet_Icc)
            refine hdom1.mono' hmeas1 (.of_forall fun u₁ ↦ ?_)
            rw [congrFun hslice_eq u₁]
            by_cases h1 : u₁ ∈ Set.Icc (-B₁) B₁
            · have hmS : (u₁, u₂) ∈ S lam := ⟨by simpa [B₁, neg_mul] using h1, hu₂_mem⟩
              have hden : 0 < anisoRadial 1 v₂ (u₁, u₂) :=
                anisoRadial_pos_of_ne_zero zero_lt_one hF.v₂_pos
                  (fun h0 ↦ hu₂ (congrArg Prod.snd h0))
              have hf0 : |f₀ (u₁, u₂)| ≤ M_L * (|u₁| + |u₂| ^ v₂)⁻¹ := by
                rw [show f₀ (u₁, u₂) = L (u₁, u₂) / (|u₁| + |u₂| ^ v₂) by
                    simp only [f₀, anisoRadial_apply, Real.rpow_one],
                  abs_div, abs_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha),
                  div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right
                  (hM_L (u₁, u₂) (fun h0 ↦ hu₂ (congrArg Prod.snd h0))) (by positivity)
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, Real.norm_eq_abs, abs_mul]
              calc |(K₁ lam u₁ * K₂ lam u₂).re| * |f₀ (u₁, u₂)|
                  ≤ (x.1.1 * y.1.1 * Cy * (1 + u₂ ^ 2)⁻¹) * (M_L * (|u₁| + |u₂| ^ v₂)⁻¹) :=
                    mul_le_mul (hKer_bd hlam_pos hlam2 (u₁, u₂) hmS) hf0 (abs_nonneg _)
                      (by positivity)
                _ = (x.1.1 * y.1.1 * Cy * M_L) * ((1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹) := by
                    ring
            · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, norm_zero, mul_zero]
          rw [hslice_eq] at h1d
          exact (integrable_indicator_iff measurableSet_Icc).mp h1d
        have hdom_slice : ∀ u₁ ∈ Set.Icc (-B₁) B₁,
            ‖(K₁ lam u₁ * K₂ lam u₂).re * f₀ (u₁, u₂)‖ ≤
              (x.1.1 * y.1.1 * Cy * (1 + u₂ ^ 2)⁻¹ * M_L) * (|u₁| + |u₂| ^ v₂)⁻¹ :=
          fun u₁ hu₁ ↦ by
            have hmS : (u₁, u₂) ∈ S lam := ⟨by simpa [B₁, neg_mul] using hu₁, hu₂_mem⟩
            have hf0 : |f₀ (u₁, u₂)| ≤ M_L * (|u₁| + |u₂| ^ v₂)⁻¹ := by
              rw [show f₀ (u₁, u₂) = L (u₁, u₂) / (|u₁| + |u₂| ^ v₂) by
                  simp only [f₀, anisoRadial_apply, Real.rpow_one],
                abs_div, abs_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha),
                div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right
                (hM_L (u₁, u₂) (fun h0 ↦ hu₂ (congrArg Prod.snd h0))) (by positivity)
            rw [Real.norm_eq_abs, abs_mul]
            calc |(K₁ lam u₁ * K₂ lam u₂).re| * |f₀ (u₁, u₂)|
                ≤ (x.1.1 * y.1.1 * Cy * (1 + u₂ ^ 2)⁻¹) * (M_L * (|u₁| + |u₂| ^ v₂)⁻¹) :=
                  mul_le_mul (hKer_bd hlam_pos hlam2 (u₁, u₂) hmS) hf0 (abs_nonneg _)
                    (by positivity)
              _ = (x.1.1 * y.1.1 * Cy * (1 + u₂ ^ 2)⁻¹ * M_L) * (|u₁| + |u₂| ^ v₂)⁻¹ := by ring
        have hint_den : IntegrableOn (fun u₁ : ℝ ↦ (|u₁| + |u₂| ^ v₂)⁻¹)
            (Set.Icc (-B₁) B₁) volume :=
          ((continuous_abs.add continuous_const).inv₀ fun u₁ ↦
            (add_pos_of_nonneg_of_pos (abs_nonneg u₁) ha).ne').continuousOn.integrableOn_Icc
        have hproj_u := hproj hlam2' hu₂
        simp only [one_div] at hproj_u
        have hproj_nn : (Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹ ≤
            C_proj * (1 + |Real.log (|u₂|)|) := by
          rw [hB₁_neg]
          exact (le_abs_self _).trans hproj_u
        dsimp only [H]
        rw [hslice_eq, integral_indicator measurableSet_Icc, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hlog_pos)]
        calc (Real.log lam)⁻¹ * |∫ u₁ in Set.Icc (-B₁) B₁, (K₁ lam u₁ * K₂ lam u₂).re * f₀ (u₁, u₂)|
            ≤ (Real.log lam)⁻¹ * ((x.1.1 * y.1.1 * Cy * (1 + u₂ ^ 2)⁻¹ * M_L) *
                ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog_pos.le)
              rw [← integral_const_mul]
              exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_slice.norm
                (hint_den.const_mul _) measurableSet_Icc hdom_slice)
          _ = (x.1.1 * y.1.1 * Cy * (1 + u₂ ^ 2)⁻¹ * M_L) *
                ((Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹) := by ring
          _ ≤ (x.1.1 * y.1.1 * Cy * (1 + u₂ ^ 2)⁻¹ * M_L) *
                (C_proj * (1 + |Real.log (|u₂|)|)) :=
              mul_le_mul_of_nonneg_left hproj_nn (by positivity)
          _ = bound u₂ := by dsimp only [bound]; ring
      · have h0_eq : ∀ u₁ : ℝ, G₁ lam (u₁, u₂) = 0 := fun u₁ ↦ by
          have hm : (u₁, u₂) ∉ S lam := fun h ↦ hu₂_mem h.2
          simp [G₁, Set.indicator_of_notMem hm]
        dsimp only [H, bound]
        simp_rw [h0_eq]
        rw [integral_zero, mul_zero, norm_zero]
        have hnn_log : 0 ≤ 1 + |Real.log (|u₂|)| := by positivity
        have hnn_sq : 0 ≤ (1 + u₂ ^ 2)⁻¹ := by positivity
        positivity
    have hH_lim : ∀ᵐ u₂ : ℝ ∂volume, Tendsto (fun lam : ℝ ↦ H lam u₂) atTop
        (𝓝 (2 * (gamma * v₂ - 1) * L (1, 0) * (x.1.1 * y.1.1) *
          (pairKernel1D x.1.2 y.1.2 u₂).re)) := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
      have hin := tendsto_log_inv_mul_integral_G1_inner hF.v₂_pos hgamma hF.cont_L hF.even_L
        hF.inv_L x y hu₂
      refine hin.congr' ?_
      filter_upwards [(tendsto_rpow_atTop hgp).eventually
        (eventually_ge_atTop (|u₂| / Real.pi))] with lam hlam_pi
      have hu₂_mem : u₂ ∈ Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi) := by
        have ha := abs_le.mp ((div_le_iff₀ Real.pi_pos).mp hlam_pi)
        exact ⟨by linarith [ha.1], ha.2⟩
      set B₁ : ℝ := lam ^ (gamma * v₂) * Real.pi
      have hB₁_neg : -B₁ = -lam ^ (gamma * v₂) * Real.pi := by dsimp only [B₁]; ring
      have hslice_eq : (fun u₁ : ℝ ↦ G₁ lam (u₁, u₂)) =
          (Set.Icc (-B₁) B₁).indicator
            fun u₁ : ℝ ↦ (K₁ lam u₁ * K₂ lam u₂).re * f₀ (u₁, u₂) := by
        ext u₁
        have hm : (u₁, u₂) ∈ S lam ↔ u₁ ∈ Set.Icc (-B₁) B₁ := by
          simp only [S, B₁, Set.mem_prod, neg_mul]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa [neg_mul] using hu₂_mem⟩⟩
        by_cases h1 : u₁ ∈ Set.Icc (-B₁) B₁
        · dsimp only [G₁]; rw [Set.indicator_of_mem (hm.mpr h1), Set.indicator_of_mem h1]
        · dsimp only [G₁]; rw [Set.indicator_of_notMem (mt hm.mp h1), Set.indicator_of_notMem h1]
      dsimp only [H]
      rw [hslice_eq, integral_indicator measurableSet_Icc, hB₁_neg]
    have hdct := tendsto_integral_filter_of_dominated_convergence bound hH_meas hH_bd hbound_int
      hH_lim
    have hlim_eq : (∫ u₂ : ℝ, 2 * (gamma * v₂ - 1) * L (1, 0) * (x.1.1 * y.1.1) *
          (pairKernel1D x.1.2 y.1.2 u₂).re) =
        lrdKappaPlusSq 1 v₂ gamma L * fbsKernel2D 1 (1 / 2) x y := by
      have hp : ∫ u₂ : ℝ, (pairKernel1D x.1.2 y.1.2 u₂).re =
          2 * Real.pi * min x.1.2 y.1.2 := by
        simpa only [pairKernel1D_def] using integral_one_sub_exp_pair x.2.2 y.2.2
      have hfbs1 : fbsKernel1D 1 x.1.1 y.1.1 = x.1.1 * y.1.1 := by
        rw [fbsKernel1D_of_ne_zero one_ne_zero, mul_one, Real.rpow_two, Real.rpow_two,
          Real.rpow_two, sq_abs, sq_abs, sq_abs]
        ring
      have hfbs2 : fbsKernel1D (1 / 2) x.1.2 y.1.2 = min x.1.2 y.1.2 := by
        rw [fbsKernel1D_of_ne_zero (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Real.rpow_one, Real.rpow_one, Real.rpow_one, abs_of_pos x.2.2, abs_of_pos y.2.2]
        rcases le_total x.1.2 y.1.2 with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
      rw [integral_const_mul, hp, lrdKappaPlusSq_def, fbsKernel2D_def, hfbs1, hfbs2]
      simp only [lt_irrefl, ↓reduceIte]
      ring
    rw [hlim_eq] at hdct
    refine hdct.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_atTop hgp).eventually (eventually_ge_atTop My)] with lam hlam hlam2
    have hint := hG₁_int hlam hlam2
    rw [Measure.volume_eq_prod] at hint ⊢
    rw [integral_prod_symm _ hint, ← integral_const_mul]
  have hG₂_lim : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, G₂ lam u) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let I_log : ℝ := ∫ u₂ : ℝ, (1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹
    let C_good : ℝ := x.1.1 * y.1.1 * Cy * M_L * C_proj * (I_log + 1)
    have hI_log_nn : 0 ≤ I_log := integral_nonneg fun _ ↦ by positivity
    have hC_good : 0 < C_good := by dsimp only [C_good]; positivity
    let ε₀ : ℝ := ε / (3 * C_good)
    have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
    obtain ⟨δ₁, hδ₁, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF.asymp_f ε₀ hε₀
    let δ : ℝ := min (δ₁ / 2) (Real.pi / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_lt : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hT1_dct : Tendsto (fun lam : ℝ ↦
        ((Cf + M_L) * x.1.1 * y.1.1 * Cy * C_proj) * ∫ u₂ : ℝ,
          {u₂ : ℝ | δ * lam ^ gamma ≤ |u₂|}.indicator
            (fun u₂ ↦ (1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹) u₂) atTop (𝓝 0) := by
      let bd2 : ℝ → ℝ := fun u₂ ↦ (1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹
      have hbd2_int : Integrable bd2 volume := integrable_one_add_abs_log_mul_one_add_sq_inv
      have hI_dct : Tendsto (fun lam : ℝ ↦ ∫ u₂ : ℝ,
          {u₂ : ℝ | δ * lam ^ gamma ≤ |u₂|}.indicator bd2 u₂) atTop (𝓝 0) := by
        have hmeas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable
            (fun u₂ : ℝ ↦ {u₂ : ℝ | δ * lam ^ gamma ≤ |u₂|}.indicator bd2 u₂) volume :=
          .of_forall fun lam ↦ hbd2_int.aestronglyMeasurable.indicator
            (measurableSet_le measurable_const continuous_abs.measurable)
        have hbd : ∀ᶠ lam : ℝ in atTop, ∀ᵐ u₂ : ℝ ∂volume,
            ‖{u₂ : ℝ | δ * lam ^ gamma ≤ |u₂|}.indicator bd2 u₂‖ ≤ bd2 u₂ :=
          .of_forall fun lam ↦ .of_forall fun u₂ ↦ by
            by_cases h : δ * lam ^ gamma ≤ |u₂|
            · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (by dsimp only [bd2]; positivity)]
            · rw [Set.indicator_of_notMem h, norm_zero]; dsimp only [bd2]; positivity
        have hpt : ∀ᵐ u₂ : ℝ ∂volume,
            Tendsto (fun lam : ℝ ↦ {u₂ : ℝ | δ * lam ^ gamma ≤ |u₂|}.indicator bd2 u₂)
              atTop (𝓝 0) := by
          filter_upwards with u₂
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_rpow_atTop hgp).eventually
            (eventually_gt_atTop (|u₂| / δ))] with lam hlam
          have hnot : ¬ (δ * lam ^ gamma ≤ |u₂|) :=
            not_le.mpr (by rw [div_lt_iff₀ hδ] at hlam; linarith)
          rw [Set.indicator_of_notMem hnot]
        simpa using tendsto_integral_filter_of_dominated_convergence bd2 hmeas hbd hbd2_int hpt
      simpa [bd2] using hI_dct.const_mul ((Cf + M_L) * x.1.1 * y.1.1 * Cy * C_proj)
    have hT2_lim : Tendsto (fun lam : ℝ ↦
        (Real.log lam)⁻¹ * ((Cf + M_L) * x.1.1 * y.1.1 * Cy *
          (2 * Real.log (Real.pi / δ)) * ∫ u₂ : ℝ, (1 + u₂ ^ 2)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const _
    obtain ⟨lam₀, hlam₀⟩ := ((eventually_ge_atTop (max 2 (Real.exp 1))).and
      (((tendsto_rpow_atTop hgp).eventually (eventually_ge_atTop My)).and
        ((hT1_dct.eventually (eventually_lt_nhds (by positivity : 0 < ε / 3))).and
          (hT2_lim.eventually
            (eventually_lt_nhds (by positivity : 0 < ε / 3)))))).exists_forall_of_atTop
    refine ⟨lam₀, fun lam hlam ↦ ?_⟩
    obtain ⟨hlam_ge, hlam2, hT1_lt, hT2_lt⟩ := hlam₀ lam hlam
    have hlam_2 : 2 ≤ lam := (le_max_left _ _).trans hlam_ge
    have hlamE : Real.exp 1 ≤ lam := (le_max_right _ _).trans hlam_ge
    have hlam_pos : 0 < lam := by linarith
    have hlog_pos : 0 < Real.log lam := Real.log_pos (by linarith)
    set B₁ : ℝ := lam ^ (gamma * v₂) * Real.pi
    set B₂ : ℝ := lam ^ gamma * Real.pi
    set D_cut : ℝ := δ * lam ^ (gamma * v₂)
    have hB₁_nn : 0 ≤ B₁ := mul_nonneg (Real.rpow_nonneg hlam_pos.le _) Real.pi_pos.le
    have hD_pos : 0 < D_cut := mul_pos hδ (Real.rpow_pos_of_pos hlam_pos _)
    have hDB₁ : D_cut ≤ B₁ := by
      dsimp only [D_cut, B₁]
      rw [mul_comm (lam ^ (gamma * v₂)) Real.pi]
      exact mul_le_mul_of_nonneg_right hδ_lt.le (Real.rpow_nonneg hlam_pos.le (gamma * v₂))
    let W₁ : Set (ℝ × ℝ) := Set.Icc (-B₁) B₁ ×ˢ (Set.univ : Set ℝ)
    let W₂ : Set (ℝ × ℝ) := Set.Icc (-B₁) B₁ ×ˢ {u₂ : ℝ | δ * lam ^ gamma ≤ |u₂|}
    let W₃ : Set (ℝ × ℝ) := (Set.Icc (-B₁) B₁ \ Set.Icc (-D_cut) D_cut) ×ˢ (Set.univ : Set ℝ)
    let J_proj : ℝ × ℝ → ℝ := fun u ↦ (1 + u.2 ^ 2)⁻¹ * (anisoRadial 1 v₂ u)⁻¹
    let D₁ : ℝ × ℝ → ℝ := fun u ↦ (ε₀ * x.1.1 * y.1.1 * Cy * M_L) * W₁.indicator J_proj u
    let D₂ : ℝ × ℝ → ℝ := fun u ↦ ((Cf + M_L) * x.1.1 * y.1.1 * Cy) * W₂.indicator J_proj u
    let D₃ : ℝ × ℝ → ℝ := fun u ↦
      ((Cf + M_L) * x.1.1 * y.1.1 * Cy) * W₃.indicator (fun u ↦ |u.1|⁻¹ * (1 + u.2 ^ 2)⁻¹) u
    have hW1_int : Integrable (fun u : ℝ × ℝ ↦ W₁.indicator J_proj u) volume :=
      integrable_indicator_one_add_sq_inv_div_anisoRadial hF.v₂_pos hB₁_nn
    have hD1_int : Integrable D₁ volume := hW1_int.const_mul _
    have hW2_int : Integrable (fun u : ℝ × ℝ ↦ W₂.indicator J_proj u) volume := by
      have hmeas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ W₂.indicator J_proj u) volume :=
        (hW1_int.aestronglyMeasurable.indicator (s := W₂) (measurableSet_Icc.prod
          (measurableSet_le measurable_const continuous_abs.measurable))).congr
          (.of_forall fun u ↦ by
            by_cases h2 : u ∈ W₂
            · have h1 : u ∈ W₁ := ⟨h2.1, Set.mem_univ _⟩
              simp only [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
            · simp only [Set.indicator_of_notMem h2])
      refine hW1_int.mono' hmeas (.of_forall fun u ↦ ?_)
      by_cases h2 : u ∈ W₂
      · have h1 : u ∈ W₁ := ⟨h2.1, Set.mem_univ _⟩
        have hnn : 0 ≤ J_proj u := by
          have : 0 ≤ anisoRadial 1 v₂ u := anisoRadial_nonneg 1 v₂ u
          dsimp only [J_proj]; positivity
        rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1, Real.norm_of_nonneg hnn]
      · rw [Set.indicator_of_notMem h2, norm_zero]
        have hnn : 0 ≤ J_proj u := by
          have : 0 ≤ anisoRadial 1 v₂ u := anisoRadial_nonneg 1 v₂ u
          dsimp only [J_proj]; positivity
        exact Set.indicator_nonneg (fun _ _ ↦ hnn) u
    have hD2_int : Integrable D₂ volume := hW2_int.const_mul _
    have hD3_int : Integrable D₃ volume := by
      obtain ⟨hinv1, _⟩ := setIntegral_sdiff_Icc_inv_abs_eq hD_pos hDB₁
      have h1d : Integrable
          ((Set.Icc (-B₁) B₁ \ Set.Icc (-D_cut) D_cut).indicator (fun u₁ : ℝ ↦ |u₁|⁻¹)) volume :=
        hinv1.integrable_indicator (measurableSet_Icc.diff measurableSet_Icc)
      have hprod := h1d.mul_prod integrable_inv_one_add_sq
      rw [← Measure.volume_eq_prod] at hprod
      refine (hprod.const_mul ((Cf + M_L) * x.1.1 * y.1.1 * Cy)).congr
        (.of_forall fun u ↦ ?_)
      by_cases h3 : u.1 ∈ Set.Icc (-B₁) B₁ \ Set.Icc (-D_cut) D_cut
      · have hw3 : u ∈ W₃ := ⟨h3, Set.mem_univ _⟩
        dsimp only [D₃]
        rw [Set.indicator_of_mem hw3, Set.indicator_of_mem h3]
      · have hw3 : u ∉ W₃ := fun h ↦ h3 h.1
        dsimp only [D₃]
        rw [Set.indicator_of_notMem hw3, Set.indicator_of_notMem h3, zero_mul, mul_zero]
    have hG_int := (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm 1 v₂ gamma l) lam gamma
      (lam ^ (gamma * v₂)) (lam ^ gamma) (Real.log lam)⁻¹ (lam ^ (-(gamma * v₂)))
      hlam_pos (Real.rpow_pos_of_pos hlam_pos _) (Real.rpow_pos_of_pos hlam_pos _)
      (hw_eq hlamE) x y).2
    have hG2_eq : G₂ lam = G lam - G₁ lam := by
      ext u
      simp only [G₂, G, G₁, rescaledCovIntegrand_def, Pi.sub_apply]
      by_cases hu : u ∈ S lam
      · simp only [S] at hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.indicator_of_mem hu]; ring
      · simp only [S] at hu
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu,
          sub_zero]
    have hG2_int : Integrable (G₂ lam) volume := hG2_eq ▸ hG_int.sub (hG₁_int hlam_pos hlam2)
    have hD1_nn : ∀ u, 0 ≤ D₁ u := fun u ↦ by
      have hnn : 0 ≤ J_proj u := by
        have : 0 ≤ anisoRadial 1 v₂ u := anisoRadial_nonneg 1 v₂ u
        dsimp only [J_proj]; positivity
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ hnn) u)
    have hD2_nn : ∀ u, 0 ≤ D₂ u := fun u ↦ by
      have hnn : 0 ≤ J_proj u := by
        have : 0 ≤ anisoRadial 1 v₂ u := anisoRadial_nonneg 1 v₂ u
        dsimp only [J_proj]; positivity
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ hnn) u)
    have hD3_nn : ∀ u, 0 ≤ D₃ u := fun u ↦
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ by positivity) u)
    have hdom_G2 : ∀ᵐ u : ℝ × ℝ ∂volume, ‖G₂ lam u‖ ≤ D₁ u + D₂ u + D₃ u := by
      filter_upwards [compl_mem_ae_iff.mpr volume_singleton_zero_prod] with u hu
      by_cases hmem : u ∈ S lam
      · have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam_pos _
        have hlgv : 0 < lam ^ (gamma * v₂) := Real.rpow_pos_of_pos hlam_pos _
        have hv_mem := div_mem_piBox_of_mem_rescaled hlgv hlg hmem
        have hv_ne : (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) ≠ (0, 0) := fun h0 ↦ hu
          (Prod.ext ((div_eq_zero_iff.mp (congrArg Prod.fst h0)).resolve_right hlgv.ne')
            ((div_eq_zero_iff.mp (congrArg Prod.snd h0)).resolve_right hlg.ne'))
        have hL_eq : L (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) = L u := by
          have hi := hF.inv_L (lam ^ (-(gamma * v₂))) (Real.rpow_pos_of_pos hlam_pos _) u hu
          have h1' : (lam ^ (-(gamma * v₂))) ^ (1 / (1 : ℝ)) * u.1 =
              u.1 / lam ^ (gamma * v₂) := by
            rw [div_one, Real.rpow_one, Real.rpow_neg hlam_pos.le, inv_mul_eq_div]
          have h2' : (lam ^ (-(gamma * v₂))) ^ (1 / v₂) * u.2 = u.2 / lam ^ gamma := by
            rw [← Real.rpow_mul hlam_pos.le, neg_mul, mul_one_div,
              mul_div_cancel_right₀ _ hF.v₂_pos.ne', Real.rpow_neg hlam_pos.le, inv_mul_eq_div]
          rwa [h1', h2'] at hi
        have hrho : anisoRadial 1 v₂ (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) =
            lam ^ (-(gamma * v₂)) * anisoRadial 1 v₂ u := by
          rw [anisoRadial_apply, anisoRadial_def, abs_div, abs_div, abs_of_pos hlgv, abs_of_pos hlg,
            Real.rpow_one, Real.rpow_one, Real.div_rpow (abs_nonneg _) hlg.le,
            ← Real.rpow_mul hlam_pos.le, Real.rpow_neg hlam_pos.le]
          ring
        have hker := hKer_bd hlam_pos hlam2 u hmem
        have hden : 0 < anisoRadial 1 v₂ u := anisoRadial_pos_of_ne_zero zero_lt_one hF.v₂_pos hu
        have hdiff_bd : |lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) -
            f₀ u| ≤ (Cf + M_L) * (anisoRadial 1 v₂ u)⁻¹ := by
          have hf_le : lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) ≤
              Cf * (anisoRadial 1 v₂ u)⁻¹ := by
            have hfv := hf_bd _ hv_mem hv_ne
            rw [hrho] at hfv
            have hpl : 0 < lam ^ (-(gamma * v₂)) := Real.rpow_pos_of_pos hlam_pos _
            calc lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma)
                ≤ lam ^ (-(gamma * v₂)) * (Cf / (lam ^ (-(gamma * v₂)) * anisoRadial 1 v₂ u)) :=
                  mul_le_mul_of_nonneg_left hfv hpl.le
              _ = Cf * (anisoRadial 1 v₂ u)⁻¹ := by field_simp [hpl.ne', hden.ne']
          have hf_nn' : 0 ≤ lam ^ (-(gamma * v₂)) *
              f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) :=
            mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (hf_nn _)
          have hf0_bd : |f₀ u| ≤ M_L * (anisoRadial 1 v₂ u)⁻¹ := by
            rw [show f₀ u = L u / anisoRadial 1 v₂ u from rfl, abs_div, abs_of_pos hden,
              div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hM_L u hu) (inv_nonneg.mpr hden.le)
          calc |lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) - f₀ u|
              ≤ |lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma)| +
                  |f₀ u| := abs_sub _ _
            _ ≤ Cf * (anisoRadial 1 v₂ u)⁻¹ + M_L * (anisoRadial 1 v₂ u)⁻¹ :=
                add_le_add (by rwa [abs_of_nonneg hf_nn']) hf0_bd
            _ = (Cf + M_L) * (anisoRadial 1 v₂ u)⁻¹ := by ring
        by_cases hu2_big : δ * lam ^ gamma ≤ |u.2|
        · have hw2 : u ∈ W₂ := ⟨by simpa [B₁] using hmem.1, hu2_big⟩
          refine le_trans ?_
            (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (hD1_nn u) le_rfl) (hD3_nn u))
          dsimp only [G₂, D₂, J_proj]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw2, Real.norm_eq_abs, abs_mul]
          calc |(K₁ lam u.1 * K₂ lam u.2).re| *
                |lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) - f₀ u|
              ≤ (x.1.1 * y.1.1 * Cy * (1 + u.2 ^ 2)⁻¹) *
                  ((Cf + M_L) * (anisoRadial 1 v₂ u)⁻¹) :=
                mul_le_mul hker hdiff_bd (abs_nonneg _) (by positivity)
            _ = ((Cf + M_L) * x.1.1 * y.1.1 * Cy) * ((1 + u.2 ^ 2)⁻¹ * (anisoRadial 1 v₂ u)⁻¹) :=
                by ring
        · by_cases hu1_big : D_cut < |u.1|
          · have hnot_D : u.1 ∉ Set.Icc (-D_cut) D_cut := fun hc ↦
              not_le.mpr hu1_big (abs_le.mpr hc)
            have hw3 : u ∈ W₃ := ⟨⟨by simpa [B₁] using hmem.1, hnot_D⟩, Set.mem_univ _⟩
            have hu1_pos : 0 < |u.1| := lt_trans hD_pos hu1_big
            have hrho_ge : |u.1| ≤ anisoRadial 1 v₂ u := by
              rw [anisoRadial_def, Real.rpow_one]
              exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
            have hinv_le : (anisoRadial 1 v₂ u)⁻¹ ≤ |u.1|⁻¹ := inv_anti₀ hu1_pos hrho_ge
            refine le_trans ?_
              (le_add_of_nonneg_of_le (add_nonneg (hD1_nn u) (hD2_nn u)) le_rfl)
            dsimp only [G₂, D₃]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw3, Real.norm_eq_abs, abs_mul]
            calc |(K₁ lam u.1 * K₂ lam u.2).re| *
                  |lam ^ (-(gamma * v₂)) *
                    f (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma) - f₀ u|
                ≤ (x.1.1 * y.1.1 * Cy * (1 + u.2 ^ 2)⁻¹) *
                    ((Cf + M_L) * (anisoRadial 1 v₂ u)⁻¹) :=
                  mul_le_mul hker hdiff_bd (abs_nonneg _) (by positivity)
              _ ≤ (x.1.1 * y.1.1 * Cy * (1 + u.2 ^ 2)⁻¹) * ((Cf + M_L) * |u.1|⁻¹) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)
              _ = ((Cf + M_L) * x.1.1 * y.1.1 * Cy) * (|u.1|⁻¹ * (1 + u.2 ^ 2)⁻¹) := by ring
          · have hu1_le : |u.1| ≤ D_cut := not_lt.mp hu1_big
            have hu2_lt : |u.2| < δ * lam ^ gamma := not_le.mp hu2_big
            let v : ℝ × ℝ := (u.1 / lam ^ (gamma * v₂), u.2 / lam ^ gamma)
            have hdist : dist v (0, 0) < δ₁ := by
              rw [Prod.dist_eq, max_lt_iff]
              simp only [v, Real.dist_eq, sub_zero, abs_div, abs_of_pos hlgv, abs_of_pos hlg]
              refine ⟨?_, ?_⟩
              · calc |u.1| / lam ^ (gamma * v₂) ≤ D_cut / lam ^ (gamma * v₂) :=
                      div_le_div_of_nonneg_right hu1_le hlgv.le
                  _ = δ := mul_div_cancel_right₀ _ hlgv.ne'
                  _ ≤ δ₁ / 2 := min_le_left _ _
                  _ < δ₁ := by linarith
              · calc |u.2| / lam ^ gamma < (δ * lam ^ gamma) / lam ^ gamma :=
                      div_lt_div_of_pos_right hu2_lt hlg
                  _ = δ := mul_div_cancel_right₀ _ hlg.ne'
                  _ ≤ δ₁ / 2 := min_le_left _ _
                  _ < δ₁ := by linarith
            have has := hδ_prop hv_ne hdist
            rw [Real.dist_eq] at has
            have hL_pos : 0 < L u := hF.pos_L u hu
            have hdiff_small : |lam ^ (-(gamma * v₂)) * f v - f₀ u| ≤
                ε₀ * M_L * (anisoRadial 1 v₂ u)⁻¹ := by
              have hfac_eq : lam ^ (-(gamma * v₂)) * f v - f₀ u =
                  f₀ u * (f v * anisoRadial 1 v₂ v / L v - 1) := by
                dsimp only [f₀]
                rw [hL_eq, hrho]
                field_simp [hL_pos.ne', hden.ne']
              have hf0_bd : |f₀ u| ≤ M_L * (anisoRadial 1 v₂ u)⁻¹ := by
                rw [show f₀ u = L u / anisoRadial 1 v₂ u from rfl, abs_div, abs_of_pos hden,
                  div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right (hM_L u hu) (inv_nonneg.mpr hden.le)
              rw [hfac_eq, abs_mul]
              calc |f₀ u| * |f v * anisoRadial 1 v₂ v / L v - 1|
                  ≤ (M_L * (anisoRadial 1 v₂ u)⁻¹) * ε₀ :=
                    mul_le_mul hf0_bd has.le (abs_nonneg _) (by positivity)
                _ = ε₀ * M_L * (anisoRadial 1 v₂ u)⁻¹ := by ring
            have hw1 : u ∈ W₁ := ⟨by simpa [B₁] using hmem.1, Set.mem_univ _⟩
            refine le_trans ?_ (le_add_of_le_of_nonneg
              (le_add_of_le_of_nonneg le_rfl (hD2_nn u)) (hD3_nn u))
            dsimp only [G₂, D₁, J_proj]
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hw1, Real.norm_eq_abs, abs_mul]
            calc |(K₁ lam u.1 * K₂ lam u.2).re| * |lam ^ (-(gamma * v₂)) * f v - f₀ u|
                ≤ (x.1.1 * y.1.1 * Cy * (1 + u.2 ^ 2)⁻¹) *
                    (ε₀ * M_L * (anisoRadial 1 v₂ u)⁻¹) :=
                  mul_le_mul hker hdiff_small (abs_nonneg _) (by positivity)
              _ = (ε₀ * x.1.1 * y.1.1 * Cy * M_L) *
                    ((1 + u.2 ^ 2)⁻¹ * (anisoRadial 1 v₂ u)⁻¹) := by ring
      · dsimp only [G₂]
        rw [Set.indicator_of_notMem hmem, norm_zero]
        exact add_nonneg (add_nonneg (hD1_nn u) (hD2_nn u)) (hD3_nn u)
    have hD1_bound : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, D₁ u < ε / 3 := by
      have hJ1_prod : Integrable (fun u : ℝ × ℝ ↦ W₁.indicator J_proj u)
          (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod]
      have hJ1_eq : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, W₁.indicator J_proj u =
          ∫ u₂ : ℝ, (Real.log lam)⁻¹ * ∫ u₁ : ℝ, W₁.indicator J_proj (u₁, u₂) := by
        rw [Measure.volume_eq_prod, integral_prod_symm _ hJ1_prod, ← integral_const_mul]
      have hI_int : Integrable (fun u₂ : ℝ ↦ (1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹) volume :=
        integrable_one_add_abs_log_mul_one_add_sq_inv
      have hJ1_le : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, W₁.indicator J_proj u ≤ C_proj * I_log := by
        rw [hJ1_eq, show C_proj * I_log =
            ∫ u₂ : ℝ, C_proj * ((1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹) from
          (integral_const_mul C_proj _).symm]
        refine integral_mono_ae ((hJ1_prod.integral_prod_right).const_mul _)
          (hI_int.const_mul C_proj) ?_
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
        have ha : 0 < |u₂| ^ v₂ := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
        have heq1 : (fun u₁ : ℝ ↦ W₁.indicator J_proj (u₁, u₂)) =
            (Set.Icc (-B₁) B₁).indicator
              (fun u₁ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹) := by
          ext u₁
          by_cases h1 : u₁ ∈ Set.Icc (-B₁) B₁
          · have hw : (u₁, u₂) ∈ W₁ := ⟨h1, Set.mem_univ _⟩
            rw [Set.indicator_of_mem hw, Set.indicator_of_mem h1]
            simp only [J_proj, anisoRadial_apply, Real.rpow_one]
          · have hw : (u₁, u₂) ∉ W₁ := fun h ↦ h1 h.1
            rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem h1]
        rw [heq1, integral_indicator measurableSet_Icc, integral_const_mul]
        have hproj_u := hproj hlam_2 hu₂
        simp only [one_div] at hproj_u
        have hproj_nn : (Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹ ≤
            C_proj * (1 + |Real.log (|u₂|)|) := by
          have heqB : -B₁ = -lam ^ (gamma * v₂) * Real.pi := by dsimp only [B₁]; ring
          rw [heqB]
          exact (le_abs_self _).trans hproj_u
        calc (Real.log lam)⁻¹ *
              ((1 + u₂ ^ 2)⁻¹ * ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹)
            = ((Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹) *
                (1 + u₂ ^ 2)⁻¹ := by ring
          _ ≤ (C_proj * (1 + |Real.log (|u₂|)|)) * (1 + u₂ ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hproj_nn (by positivity)
          _ = C_proj * ((1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹) := by ring
      have hD1_eq : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, D₁ u =
          (ε₀ * x.1.1 * y.1.1 * Cy * M_L) *
            ((Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, W₁.indicator J_proj u) := by
        dsimp only [D₁]
        rw [integral_const_mul]; ring
      rw [hD1_eq]
      calc (ε₀ * x.1.1 * y.1.1 * Cy * M_L) *
            ((Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, W₁.indicator J_proj u)
          ≤ (ε₀ * x.1.1 * y.1.1 * Cy * M_L) * (C_proj * I_log) :=
            mul_le_mul_of_nonneg_left hJ1_le (by positivity)
        _ < (ε₀ * x.1.1 * y.1.1 * Cy * M_L) * (C_proj * (I_log + 1)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) hC_proj_pos)
              (mul_pos (mul_pos (mul_pos (mul_pos hε₀ x.2.1) y.2.1) hCy_pos) hM_L_pos)
        _ = ε / 3 := by
            dsimp only [ε₀, C_good]
            field_simp [hC_good.ne']
    have hD2_bound : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, D₂ u < ε / 3 := by
      have hJ2_prod : Integrable (fun u : ℝ × ℝ ↦ W₂.indicator J_proj u)
          (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod]
      have hJ2_eq : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, W₂.indicator J_proj u =
          ∫ u₂ : ℝ, (Real.log lam)⁻¹ * ∫ u₁ : ℝ, W₂.indicator J_proj (u₁, u₂) := by
        rw [Measure.volume_eq_prod, integral_prod_symm _ hJ2_prod, ← integral_const_mul]
      let ind2 : ℝ → ℝ := {u₂ : ℝ | δ * lam ^ gamma ≤ |u₂|}.indicator
        fun u₂ ↦ (1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹
      have hind2_int : Integrable ind2 volume :=
        integrable_one_add_abs_log_mul_one_add_sq_inv.indicator
          (measurableSet_le measurable_const continuous_abs.measurable)
      have hJ2_le : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, W₂.indicator J_proj u ≤
          C_proj * ∫ u₂ : ℝ, ind2 u₂ := by
        rw [hJ2_eq, show C_proj * ∫ u₂ : ℝ, ind2 u₂ = ∫ u₂ : ℝ, C_proj * ind2 u₂ from
          (integral_const_mul C_proj _).symm]
        refine integral_mono_ae ((hJ2_prod.integral_prod_right).const_mul _)
          (hind2_int.const_mul C_proj) ?_
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
        by_cases hu2_mem : δ * lam ^ gamma ≤ |u₂|
        · have ha : 0 < |u₂| ^ v₂ := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
          have heq2 : (fun u₁ : ℝ ↦ W₂.indicator J_proj (u₁, u₂)) =
              (Set.Icc (-B₁) B₁).indicator
                (fun u₁ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ * (|u₁| + |u₂| ^ v₂)⁻¹) := by
            ext u₁
            by_cases h1 : u₁ ∈ Set.Icc (-B₁) B₁
            · have hw : (u₁, u₂) ∈ W₂ := ⟨h1, hu2_mem⟩
              rw [Set.indicator_of_mem hw, Set.indicator_of_mem h1]
              simp only [J_proj, anisoRadial_apply, Real.rpow_one]
            · have hw : (u₁, u₂) ∉ W₂ := fun h ↦ h1 h.1
              rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem h1]
          rw [heq2, integral_indicator measurableSet_Icc, integral_const_mul]
          have hproj_u := hproj hlam_2 hu₂
          simp only [one_div] at hproj_u
          have hproj_nn : (Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹ ≤
              C_proj * (1 + |Real.log (|u₂|)|) := by
            have heqB : -B₁ = -lam ^ (gamma * v₂) * Real.pi := by dsimp only [B₁]; ring
            rw [heqB]
            exact (le_abs_self _).trans hproj_u
          dsimp only [ind2]
          rw [Set.indicator_of_mem hu2_mem]
          calc (Real.log lam)⁻¹ *
                ((1 + u₂ ^ 2)⁻¹ * ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹)
              = ((Real.log lam)⁻¹ * ∫ u₁ in Set.Icc (-B₁) B₁, (|u₁| + |u₂| ^ v₂)⁻¹) *
                  (1 + u₂ ^ 2)⁻¹ := by ring
            _ ≤ (C_proj * (1 + |Real.log (|u₂|)|)) * (1 + u₂ ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right hproj_nn (by positivity)
            _ = C_proj * ((1 + |Real.log (|u₂|)|) * (1 + u₂ ^ 2)⁻¹) := by ring
        · have h0 : ∀ u₁ : ℝ, W₂.indicator J_proj (u₁, u₂) = 0 := fun u₁ ↦
            Set.indicator_of_notMem (f := J_proj) (fun (h : (u₁, u₂) ∈ W₂) ↦ hu2_mem h.2)
          have hu2_not : u₂ ∉ ({u₂ : ℝ | δ * lam ^ gamma ≤ |u₂|} : Set ℝ) := hu2_mem
          dsimp only [ind2]
          simp_rw [h0]
          rw [integral_zero, mul_zero, Set.indicator_of_notMem hu2_not, mul_zero]
      have hD2_eq : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, D₂ u =
          ((Cf + M_L) * x.1.1 * y.1.1 * Cy) *
            ((Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, W₂.indicator J_proj u) := by
        dsimp only [D₂]
        rw [integral_const_mul]; ring
      rw [hD2_eq]
      calc ((Cf + M_L) * x.1.1 * y.1.1 * Cy) *
            ((Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, W₂.indicator J_proj u)
          ≤ ((Cf + M_L) * x.1.1 * y.1.1 * Cy) * (C_proj * ∫ u₂ : ℝ, ind2 u₂) :=
            mul_le_mul_of_nonneg_left hJ2_le (by positivity)
        _ = ((Cf + M_L) * x.1.1 * y.1.1 * Cy * C_proj) * ∫ u₂ : ℝ, ind2 u₂ := by ring
        _ < ε / 3 := hT1_lt
    have hD3_bound : (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, D₃ u < ε / 3 := by
      obtain ⟨_, hinv_eq⟩ := setIntegral_sdiff_Icc_inv_abs_eq hD_pos hDB₁
      let g₁ : ℝ → ℝ :=
        (Set.Icc (-B₁) B₁ \ Set.Icc (-D_cut) D_cut).indicator (fun u₁ ↦ |u₁|⁻¹)
      let g₂ : ℝ → ℝ := fun u₂ ↦ (1 + u₂ ^ 2)⁻¹
      have hD3_fac : (fun u : ℝ × ℝ ↦ D₃ u) =
          fun u ↦ ((Cf + M_L) * x.1.1 * y.1.1 * Cy) * (g₁ u.1 * g₂ u.2) := by
        ext u
        by_cases h3 : u.1 ∈ Set.Icc (-B₁) B₁ \ Set.Icc (-D_cut) D_cut
        · have hw3 : u ∈ W₃ := ⟨h3, Set.mem_univ _⟩
          dsimp only [D₃, g₁, g₂]
          rw [Set.indicator_of_mem hw3, Set.indicator_of_mem h3]
        · have hw3 : u ∉ W₃ := fun h ↦ h3 h.1
          dsimp only [D₃, g₁, g₂]
          rw [Set.indicator_of_notMem hw3, Set.indicator_of_notMem h3, zero_mul, mul_zero]
      have hprod_int : ∫ u : ℝ × ℝ, g₁ u.1 * g₂ u.2 =
          (∫ u₁ : ℝ, g₁ u₁) * ∫ u₂ : ℝ, g₂ u₂ := by
        rw [Measure.volume_eq_prod]
        exact integral_prod_mul g₁ g₂
      have hg₁_int : ∫ u₁ : ℝ, g₁ u₁ = 2 * Real.log (Real.pi / δ) := by
        dsimp only [g₁]
        rw [integral_indicator (measurableSet_Icc.diff measurableSet_Icc), hinv_eq]
        have hrat : B₁ / D_cut = Real.pi / δ := by
          dsimp only [B₁, D_cut]
          have hpow : lam ^ (gamma * v₂) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
          field_simp [hpow, hδ.ne']
        rw [hrat]
      rw [hD3_fac, integral_const_mul, hprod_int, hg₁_int]
      have hrewrite : (Real.log lam)⁻¹ * (((Cf + M_L) * x.1.1 * y.1.1 * Cy) *
            (2 * Real.log (Real.pi / δ) * ∫ u₂ : ℝ, g₂ u₂)) =
          (Real.log lam)⁻¹ * ((Cf + M_L) * x.1.1 * y.1.1 * Cy *
            (2 * Real.log (Real.pi / δ)) * ∫ u₂ : ℝ, (1 + u₂ ^ 2)⁻¹) := by
        dsimp only [g₂]; ring
      rw [hrewrite]
      exact hT2_lt
    have hle_sum : (Real.log lam)⁻¹ * |∫ u : ℝ × ℝ, G₂ lam u| ≤
        (Real.log lam)⁻¹ * (∫ u : ℝ × ℝ, D₁ u) +
        (Real.log lam)⁻¹ * (∫ u : ℝ × ℝ, D₂ u) +
        (Real.log lam)⁻¹ * (∫ u : ℝ × ℝ, D₃ u) := by
      have hint12 : Integrable (fun u : ℝ × ℝ ↦ D₁ u + D₂ u) volume := hD1_int.add hD2_int
      have hint123 : Integrable (fun u : ℝ × ℝ ↦ D₁ u + D₂ u + D₃ u) volume := hint12.add hD3_int
      have hmono := integral_mono_ae hG2_int.norm hint123 hdom_G2
      have hnorm := (norm_integral_le_integral_norm (G₂ lam)).trans hmono
      rw [integral_add hint12 hD3_int, integral_add hD1_int hD2_int] at hnorm
      rw [← Real.norm_eq_abs]
      calc (Real.log lam)⁻¹ * ‖∫ u : ℝ × ℝ, G₂ lam u‖
          ≤ (Real.log lam)⁻¹ * (((∫ u, D₁ u) + ∫ u, D₂ u) + ∫ u, D₃ u) :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hlog_pos.le)
        _ = _ := by ring
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hlog_pos)]
    linarith
  have hG_lim : Tendsto (fun lam : ℝ ↦ (Real.log lam)⁻¹ * ∫ u : ℝ × ℝ, G lam u) atTop
      (𝓝 (lrdKappaPlusSq 1 v₂ gamma L * fbsKernel2D 1 (1 / 2) x y)) := by
    simpa only [add_zero] using (hG₁_lim.add hG₂_lim).congr' (by
      filter_upwards [eventually_ge_atTop (Real.exp 1),
        (tendsto_rpow_atTop hgp).eventually (eventually_ge_atTop My)] with lam hlamE hlam2
      have hlam : 0 < lam := lt_of_lt_of_le (Real.exp_pos 1) hlamE
      have hG_int := (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm 1 v₂ gamma l) lam gamma
        (lam ^ (gamma * v₂)) (lam ^ gamma) (Real.log lam)⁻¹ (lam ^ (-(gamma * v₂)))
        hlam (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos hlam _)
        (hw_eq hlamE) x y).2
      have hG1_int := hG₁_int hlam hlam2
      have hG2_eq : G₂ lam = G lam - G₁ lam := by
        ext u
        simp only [G₂, G, G₁, rescaledCovIntegrand_def, Pi.sub_apply]
        by_cases hu : u ∈ S lam
        · simp only [S] at hu
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Set.indicator_of_mem hu]; ring
        · simp only [S] at hu
          rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, Set.indicator_of_notMem hu,
            sub_zero]
      have hG2_int : Integrable (G₂ lam) volume := hG2_eq ▸ hG_int.sub hG1_int
      have hadd := integral_add hG1_int hG2_int
      have hsum_eq : (fun u ↦ G₁ lam u + G₂ lam u) = G lam := by
        ext u; rw [hG2_eq, Pi.sub_apply, add_sub_cancel]
      rw [hsum_eq] at hadd
      rw [hadd, mul_add])
  refine hG_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with lam hlamE
  have hlam : 0 < lam := lt_of_lt_of_le (Real.exp_pos 1) hlamE
  have hsc := (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm 1 v₂ gamma l) lam gamma
    (lam ^ (gamma * v₂)) (lam ^ gamma) (Real.log lam)⁻¹ (lam ^ (-(gamma * v₂)))
    hlam (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos hlam _) (hw_eq hlamE) x y).1
  simpa [G] using hsc.symm

/-- Unified supercritical covariance limit (`\eqref{Rlim}`) for $\gamma > \gamma_0 =
\upsilon_1 / \upsilon_2$. -/
theorem tendsto_scaledCov_lrd_gt {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hgamma : v₁ / v₂ < gamma) (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov f (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma x y) atTop
      (𝓝 (lrdKappaPlusSq v₁ v₂ gamma L * fbsKernel2D (lrdHp1 v₁) (lrdHp2 v₁ v₂) x y)) := by
  rcases lt_trichotomy v₁ 1 with hv₁ | rfl | hv₁
  · rw [lrdHp2_of_le_one hv₁.le]
    exact tendsto_scaledCov_lrd_gt_of_lt_one hF hf_nn hf_int hv₁ hgamma x y
  · rw [lrdHp1_of_one_le le_rfl, lrdHp2_of_le_one le_rfl]
    exact tendsto_scaledCov_lrd_gt_of_eq_one hF hf_nn hf_int hgamma x y
  · rw [lrdHp1_of_one_le hv₁.le]
    exact tendsto_scaledCov_lrd_gt_of_gt_one hF hf_nn hf_int hv₁ hgamma x y

end LogarithmicBoundaryLimit

end Papers.arxiv_2301_02015
