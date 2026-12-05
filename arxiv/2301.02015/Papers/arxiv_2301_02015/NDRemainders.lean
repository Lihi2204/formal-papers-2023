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

public import Papers.arxiv_2301_02015.NDDirichlet

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.OscillatoryIntegrals
import Papers.arxiv_2301_02015.RadialIntegrability
import Papers.arxiv_2301_02015.SpectralBridge

/-!
# Negative Dependence Axis Main Terms and Remainder Decay Lemmas

Provides shared rescaling identities, `ndEffNorm` swap invariance, $\Pi^2$ remainder domination
wrappers, 1D axis limit terms, and remainder decay bounds reused across `NDPartI` and `NDPartII`
for Donatas Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$:
spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `ndNorm_eq_rpow_of_ne_one`, `ndEffNorm_swap`, `ae_axes_ne_zero`, `fbsKernel2D_swap`,
  `nat_floor_toNat_le`, `integrableOn_abs_rpow_Icc_pi_of_gt`.
- `integrableOn_piBox_abs_pow_fst`, `integrableOn_piBox_abs_pow_snd`,
  `integrableOn_piBox_rpow_fst_mul_ndWeight_sub_fst`,
  `integrableOn_piBox_rpow_snd_mul_ndWeight_sub_snd`,
  `tendsto_scaledCov_zero_of_add_bound`,
  `integral_piBox_dirichlet_sq_mul_rpow_snd_le`, `integral_piBox_dirichlet_sq_mul_abs_fst_le`,
  `integral_piBox_dirichlet_sq_mul_abs_snd_le`.
- `tendsto_scaledCov_f_fst_rpow`, `tendsto_scaledCov_f_snd_gt_one`,
  `tendsto_scaledCov_f_fst_gt_one`, `tendsto_nd_remainder_sub_snd_fixed`,
  `tendsto_nd_remainder_sub_fst_rpow`, `tendsto_nd_remainder_sub_fst_fixed`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Section 4, Theorem 2 (Parts I–II).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ### 1. Normalization Swap, Measure Null Sets, and $\Pi^2$ Remainder Helpers -/

theorem ndNorm_eq_rpow_of_ne_one {v₁ v₂ : ℝ} (hv₁ : v₁ ≠ 1) (hv₂ : v₂ ≠ 1)
    (gamma lam : ℝ) : ndNorm v₁ v₂ gamma lam = lam ^ ndH v₁ v₂ gamma := by
  rw [ndNorm_def,
    ite_eq_right_iff.mpr fun h ↦
      False.elim (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hv₁ h; exact hv₂ h]),
    mul_one]

theorem ndEffNorm_swap {v₁ v₂ gamma : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hgamma : 0 < gamma) :
    ∀ᶠ lam : ℝ in atTop,
      ndEffNorm v₂ v₁ gamma⁻¹ (lam ^ gamma) = ndEffNorm v₁ v₂ gamma lam := by
  filter_upwards [eventually_gt_atTop (Real.exp (max 1 gamma⁻¹))] with lam hlam
  have hlam1 : 1 < lam := lt_of_le_of_lt (Real.one_le_exp (by positivity)) hlam
  have hlam_pos : 0 < lam := by linarith
  have hlog : max 1 gamma⁻¹ < Real.log lam := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlam
  have hlog_ge1 : 1 ≤ Real.log lam := (le_max_left 1 gamma⁻¹).trans hlog.le
  have hglog_ge1 : 1 ≤ gamma * Real.log lam := by
    have hg : gamma⁻¹ ≤ Real.log lam := (le_max_right 1 gamma⁻¹).trans hlog.le
    calc 1 = gamma * gamma⁻¹ := (mul_inv_cancel₀ hgamma.ne').symm
      _ ≤ gamma * Real.log lam := mul_le_mul_of_nonneg_left hg hgamma.le
  have hgam_eq₁ : (ndGamma0 v₂ v₁ ≤ gamma⁻¹) ↔ (gamma ≤ ndGamma0 v₁ v₂) := by
    rw [ndGamma0_swap]; exact inv_le_inv₀ (ndGamma0_pos hv₁ hv₂) hgamma
  have hgam_eq₂ : (gamma⁻¹ ≤ ndGamma0 v₂ v₁) ↔ (ndGamma0 v₁ v₂ ≤ gamma) := by
    rw [ndGamma0_swap]; exact inv_le_inv₀ hgamma (ndGamma0_pos hv₁ hv₂)
  have hpow : (lam ^ gamma) ^ ndH v₂ v₁ gamma⁻¹ = lam ^ ndH v₁ v₂ gamma := by
    rw [← Real.rpow_mul hlam_pos.le, ndH_swap hv₁ hv₂ hgamma]
  rw [ndEffNorm_def, ndEffNorm_def, ndNorm_def, ndNorm_def, hpow, Real.log_rpow hlam_pos,
    max_eq_left hglog_ge1, max_eq_left hlog_ge1]
  by_cases hA : v₂ = 1 ∧ gamma ≤ ndGamma0 v₁ v₂
  · by_cases hB : v₁ = 1 ∧ gamma⁻¹ ≤ ndGamma0 v₂ v₁
    · have hv2 : v₂ = 1 := hA.1
      have hv1 : v₁ = 1 := hB.1
      have hgam1 : gamma = 1 := by
        have h1 : gamma ≤ 1 := by simpa [ndGamma0_def, hv1, hv2] using hA.2
        have h2 : 1 ≤ gamma := by simpa [ndGamma0_def, hv1, hv2] using hgam_eq₂.mp hB.2
        linarith
      subst hv1; subst hv2; subst hgam1
      simp
    · have hcond' : (ndGamma0 v₂ v₁ ≤ gamma⁻¹ ∧ v₂ = 1) ∨
          (gamma⁻¹ ≤ ndGamma0 v₂ v₁ ∧ v₁ = 1) := Or.inl ⟨hgam_eq₁.mpr hA.2, hA.1⟩
      have hcond : (ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨
          (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1) := Or.inr ⟨hA.2, hA.1⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hB),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hA h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), one_mul]
      rw [mul_left_comm, ← Real.sqrt_mul hgamma.le]
  · by_cases hB : v₁ = 1 ∧ gamma⁻¹ ≤ ndGamma0 v₂ v₁
    · have hcond' : (ndGamma0 v₂ v₁ ≤ gamma⁻¹ ∧ v₂ = 1) ∨
          (gamma⁻¹ ≤ ndGamma0 v₂ v₁ ∧ v₁ = 1) := Or.inr ⟨hB.2, hB.1⟩
      have hcond : (ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨
          (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1) := Or.inl ⟨hgam_eq₂.mp hB.2, hB.1⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hB h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond' h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), one_mul]
      rw [← mul_assoc, mul_right_comm (Real.sqrt gamma⁻¹) (lam ^ ndH v₁ v₂ gamma),
        ← Real.sqrt_mul (inv_nonneg.mpr hgamma.le),
        inv_mul_cancel_left₀ hgamma.ne', mul_comm]
    · have hcond' : ¬ ((ndGamma0 v₂ v₁ ≤ gamma⁻¹ ∧ v₂ = 1) ∨
          (gamma⁻¹ ≤ ndGamma0 v₂ v₁ ∧ v₁ = 1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hA ⟨h2, hgam_eq₁.mp h1⟩
        · exact hB ⟨h2, h1⟩
      have hcond : ¬ ((ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨
          (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hB ⟨h2, hgam_eq₂.mpr h1⟩
        · exact hA ⟨h2, h1⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hB),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcond'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), one_mul, mul_one]

theorem ae_axes_ne_zero : ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ 0 ∧ u.2 ≠ 0 := by
  have h1 : volume {u : ℝ × ℝ | u.1 = 0} = 0 := by
    rw [show {u : ℝ × ℝ | u.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ by ext; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : volume {u : ℝ × ℝ | u.2 = 0} = 0 := by
    rw [show {u : ℝ × ℝ | u.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) by ext; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr h1, compl_mem_ae_iff.mpr h2] with u hu1 hu2
  exact ⟨hu1, hu2⟩

theorem fbsKernel2D_swap (H₁ H₂ : ℝ) (x y : PosQuad) :
    fbsKernel2D H₁ H₂ (mkPosQuad x.1.2 x.1.1 x.2.2 x.2.1)
        (mkPosQuad y.1.2 y.1.1 y.2.2 y.2.1) =
      fbsKernel2D H₂ H₁ x y := by
  simp [fbsKernel2D_def, mul_comm]

theorem nat_floor_toNat_le {a : ℝ} (ha : 0 ≤ a) : (⌊a⌋.toNat : ℝ) ≤ a := by
  exact_mod_cast (Int.toNat_of_nonneg (Int.floor_nonneg.mpr ha)).symm ▸ Int.floor_le a

theorem integrableOn_abs_rpow_Icc_pi_of_gt {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Icc (-Real.pi) Real.pi) volume := by
  have hpos : IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Ioc 0 Real.pi) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := Real.pi)).1).congr_fun
      (fun v hv ↦ by simp [abs_of_pos hv.1]) measurableSet_Ioc
  have hneg : IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Ioc (-Real.pi) 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ico 0 Real.pi = Set.Ioc (-Real.pi) 0 := by
      ext v; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun v : ℝ ↦ |v| ^ r)
      (s := Set.Ico 0 Real.pi)
    rw [hpre] at hm
    exact (hm.mpr (hpos.congr_set_ae Ico_ae_eq_Ioc)).congr_fun
      (fun v _ ↦ by simp [abs_neg]) measurableSet_Ioc
  have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi := by
    ext x; simp only [Set.mem_Ioc, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ by
        rcases le_or_gt x 0 with hx | hx <;> [left; right] <;> exact ⟨‹_›, ‹_›⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans Real.pi_pos.le⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨by linarith [Real.pi_pos, h1], h2⟩)⟩
  exact (hsplit ▸ hneg.union hpos).congr_set_ae Ioc_ae_eq_Icc.symm

theorem integrableOn_piBox_abs_pow_fst {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (fun u : ℝ × ℝ ↦ |u.1| ^ v) piBox volume :=
  ((continuous_abs.comp continuous_fst).rpow_const
    fun _ ↦ Or.inr hv).continuousOn.integrableOn_compact
    (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)

theorem integrableOn_piBox_abs_pow_snd {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (fun u : ℝ × ℝ ↦ |u.2| ^ v) piBox volume :=
  ((continuous_abs.comp continuous_snd).rpow_const
    fun _ ↦ Or.inr hv).continuousOn.integrableOn_compact
    (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)

theorem integrableOn_piBox_rpow_fst_mul_ndWeight_sub_fst {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) :
    IntegrableOn
      (fun u : ℝ × ℝ ↦ |u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|)
      piBox volume := by
  obtain ⟨M_W, _, hW_bd⟩ := ndWeight_bdd hF
  have hw1 : AEStronglyMeasurable (ndWeight v₁ v₂ L f) (volume.restrict piBox) :=
    aestronglyMeasurable_ndWeight_piBox hF
  have hw2 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (u.1, 0))
      (volume.restrict piBox) := by
    have hm := aestronglyMeasurable_ndWeight_fst_rescaled hF (s₁ := 1) (s₂ := 1) zero_lt_one
    simp only [div_one, neg_mul, one_mul, ← piBox_def] at hm
    exact hm
  have hm1 : Measurable (fun u : ℝ × ℝ ↦ |u.1| ^ v₁) :=
    ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).measurable
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ × ℝ ↦ |u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|)
      (volume.restrict piBox) :=
    hm1.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable (hw1.sub hw2))
  have hfin : volume piBox ≠ ⊤ := by
    rw [piBox_def]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine (integrableOn_const hfin (C := Real.pi ^ v₁ * (2 * M_W))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : |u.1| ^ v₁ ≤ Real.pi ^ v₁ :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr (mem_piBox_iff.mp hu).1) hF.v₁_pos.le
  have hu1 : (u.1, 0) ∈ piBox := mem_piBox_iff.mpr
    ⟨(mem_piBox_iff.mp hu).1, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have h2 : |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)| ≤ 2 * M_W := by
    have := hW_bd _ hu; have := hW_bd _ hu1
    linarith [abs_sub (ndWeight v₁ v₂ L f u) (ndWeight v₁ v₂ L f (u.1, 0))]
  exact mul_le_mul h1 h2 (abs_nonneg _) (Real.rpow_nonneg Real.pi_pos.le _)

theorem integrableOn_piBox_rpow_snd_mul_ndWeight_sub_snd {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) :
    IntegrableOn
      (fun u : ℝ × ℝ ↦ |u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|)
      piBox volume := by
  obtain ⟨M_W, _, hW_bd⟩ := ndWeight_bdd hF
  have hw1 : AEStronglyMeasurable (ndWeight v₁ v₂ L f) (volume.restrict piBox) :=
    aestronglyMeasurable_ndWeight_piBox hF
  have hw2 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (0, u.2))
      (volume.restrict piBox) := by
    have hm := aestronglyMeasurable_ndWeight_snd_rescaled hF (s₁ := 1) (s₂ := 1) zero_lt_one
    simp only [div_one, neg_mul, one_mul, ← piBox_def] at hm
    exact hm
  have hm1 : Measurable (fun u : ℝ × ℝ ↦ |u.2| ^ v₂) :=
    ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hF.v₂_pos.le).measurable
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ × ℝ ↦ |u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|)
      (volume.restrict piBox) :=
    hm1.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable (hw1.sub hw2))
  have hfin : volume piBox ≠ ⊤ := by
    rw [piBox_def]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine (integrableOn_const hfin (C := Real.pi ^ v₂ * (2 * M_W))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : |u.2| ^ v₂ ≤ Real.pi ^ v₂ :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr (mem_piBox_iff.mp hu).2) hF.v₂_pos.le
  have hu2 : (0, u.2) ∈ piBox := mem_piBox_iff.mpr
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, (mem_piBox_iff.mp hu).2⟩
  have h2 : |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)| ≤ 2 * M_W := by
    have := hW_bd _ hu; have := hW_bd _ hu2
    linarith [abs_sub (ndWeight v₁ v₂ L f u) (ndWeight v₁ v₂ L f (0, u.2))]
  exact mul_le_mul h1 h2 (abs_nonneg _) (Real.rpow_nonneg Real.pi_pos.le _)

private lemma integrableOn_dirichlet_sq_mul {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h piBox volume)
    (n₁ n₂ : ℕ) :
    IntegrableOn (fun u : ℝ × ℝ ↦
      ‖dirichletSum n₁ u.1‖ ^ 2 * ‖dirichletSum n₂ u.2‖ ^ 2 * h u) piBox volume := by
  have hcont : Continuous (fun u : ℝ × ℝ ↦
      ‖dirichletSum n₁ u.1‖ ^ 2 * ‖dirichletSum n₂ u.2‖ ^ 2) :=
    (((continuous_norm_dirichletSum _).comp continuous_fst).pow 2).mul
      (((continuous_norm_dirichletSum _).comp continuous_snd).pow 2)
  have hm := hh.bdd_mul hcont.aestronglyMeasurable
    (c := (n₁ : ℝ) ^ 2 * (n₂ : ℝ) ^ 2) (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletSum_le_nat _ _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletSum_le_nat _ _) 2)
        (by positivity) (by positivity))
  exact hm.congr (.of_forall fun _ ↦ by ring)

/-- Reduces remainder covariance decay `scaledCov g d lam gamma x y → 0` to diagonal majorization
by a sum `|g u| ≤ A u + B u` on $\Pi^2$. -/
theorem tendsto_scaledCov_zero_of_add_bound {g A B : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g piBox volume) (hA : IntegrableOn A piBox volume)
    (hB : IntegrableOn B piBox volume) (hle : ∀ u ∈ piBox, |g u| ≤ A u + B u)
    {d : ℝ → ℝ → ℝ} {gamma : ℝ}
    (htA : ∀ z : PosQuad, Tendsto (fun lam : ℝ ↦ (d lam gamma) ^ (-2 : ℤ) * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * A u) atTop (𝓝 0))
    (htB : ∀ z : PosQuad, Tendsto (fun lam : ℝ ↦ (d lam gamma) ^ (-2 : ℤ) * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * B u) atTop (𝓝 0))
    (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦ scaledCov g d lam gamma x y) atTop (𝓝 0) := by
  have hdiag : ∀ z : PosQuad, Tendsto (fun lam : ℝ ↦ (d lam gamma) ^ (-2 : ℤ) * ∫ u in piBox,
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |g u|) atTop (𝓝 0) := fun z ↦ by
    have hsum := (htA z).add (htB z)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun lam ↦ mul_nonneg (by positivity) (setIntegral_nonneg
        (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity))
      (fun lam ↦ ?_)
    have hi_g :=
      integrableOn_dirichlet_sq_mul hg.abs ⌊lam * z.1.1⌋.toNat ⌊lam ^ gamma * z.1.2⌋.toNat
    have hi_A :=
      integrableOn_dirichlet_sq_mul hA ⌊lam * z.1.1⌋.toNat ⌊lam ^ gamma * z.1.2⌋.toNat
    have hi_B :=
      integrableOn_dirichlet_sq_mul hB ⌊lam * z.1.1⌋.toNat ⌊lam ^ gamma * z.1.2⌋.toNat
    have hmono : ∫ u in piBox,
          ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |g u| ≤
        (∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * A u) +
          (∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * B u) := by
      rw [← integral_add hi_A hi_B]
      refine setIntegral_mono_on hi_g (hi_A.add hi_B) (measurableSet_Icc.prod measurableSet_Icc)
        fun u hu ↦ ?_
      calc ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |g u|
          ≤ ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
              ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * (A u + B u) :=
            mul_le_mul_of_nonneg_left (hle u hu) (by positivity)
        _ = _ := by ring
    calc (d lam gamma) ^ (-2 : ℤ) * ∫ u in piBox,
          ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |g u|
        ≤ (d lam gamma) ^ (-2 : ℤ) * ((∫ u in piBox,
              ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
                ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * A u) +
            (∫ u in piBox, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
              ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * B u)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring
  have hmaj := ((hdiag x).add (hdiag y)).div_const 2
  norm_num at hmaj
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hmaj (fun _ ↦ norm_nonneg _) fun lam ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_scaledCov_le_half_add hg d lam gamma x y

theorem integral_piBox_dirichlet_sq_mul_rpow_snd_le {v₂ : ℝ} (hv₂ : 1 < v₂) (z : PosQuad) :
    ∃ C > 0, ∀ {lam gamma : ℝ}, 0 < lam → 0 < gamma →
      ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂ ≤
        C * lam := by
  obtain ⟨C₁, hC₁, hb₁⟩ := integral_norm_dirichletSum_sq_le
  obtain ⟨C₂, hC₂, hb₂⟩ := integral_norm_dirichletSum_sq_mul_rpow_le hv₂
  refine ⟨C₁ * z.1.1 * C₂, mul_pos (mul_pos hC₁ z.2.1) hC₂, fun {lam gamma} hlam _ ↦ ?_⟩
  have hprod : ∫ u in piBox,
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂ =
      (∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2) *
      (∫ u₂ in Set.Icc (-Real.pi) Real.pi,
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 * |u₂| ^ v₂) := by
    rw [piBox_def, Measure.volume_eq_prod, ← setIntegral_prod_mul]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
    ring
  rw [hprod]
  have h1 : ∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 ≤
      C₁ * (lam * z.1.1) :=
    (hb₁ _).trans (mul_le_mul_of_nonneg_left
      (nat_floor_toNat_le (mul_pos hlam z.2.1).le) hC₁.le)
  have h2 := hb₂ ⌊lam ^ gamma * z.1.2⌋.toNat
  have hnn2 : 0 ≤ ∫ u₂ in Set.Icc (-Real.pi) Real.pi,
      ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 * |u₂| ^ v₂ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
  calc (∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2) *
        (∫ u₂ in Set.Icc (-Real.pi) Real.pi,
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 * |u₂| ^ v₂)
      ≤ (C₁ * (lam * z.1.1)) * C₂ :=
        mul_le_mul h1 h2 hnn2 (mul_nonneg hC₁.le (mul_pos hlam z.2.1).le)
    _ = C₁ * z.1.1 * C₂ * lam := by ring

theorem integral_piBox_dirichlet_sq_mul_abs_fst_le (z : PosQuad) :
    ∃ C > 0, ∀ {lam gamma : ℝ}, 0 < lam → 0 < gamma →
      ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.1| ≤
        C * (Real.log (lam * z.1.1 + 2) * lam ^ gamma) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := integral_norm_dirichletSum_sq_mul_abs_le
  obtain ⟨C₂, hC₂, hb₂⟩ := integral_norm_dirichletSum_sq_le
  refine ⟨C₁ * (C₂ * z.1.2), mul_pos hC₁ (mul_pos hC₂ z.2.2), fun {lam gamma} hlam hgamma ↦ ?_⟩
  have hprod : ∫ u in piBox,
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.1| =
      (∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 * |u₁|) *
      (∫ u₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2) := by
    rw [piBox_def, Measure.volume_eq_prod, ← setIntegral_prod_mul]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
    ring
  rw [hprod]
  have h1 : ∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 * |u₁| ≤
      C₁ * Real.log (lam * z.1.1 + 2) :=
    (hb₁ _).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by linarith [nat_floor_toNat_le (mul_pos hlam z.2.1).le])) hC₁.le)
  have h2 : ∫ u₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 ≤
      C₂ * (lam ^ gamma * z.1.2) :=
    (hb₂ _).trans (mul_le_mul_of_nonneg_left
      (nat_floor_toNat_le (mul_pos (Real.rpow_pos_of_pos hlam gamma) z.2.2).le) hC₂.le)
  have hnn2 : 0 ≤ ∫ u₂ in Set.Icc (-Real.pi) Real.pi,
      ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
  calc (∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 * |u₁|) *
        (∫ u₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2)
      ≤ (C₁ * Real.log (lam * z.1.1 + 2)) * (C₂ * (lam ^ gamma * z.1.2)) :=
        mul_le_mul h1 h2 hnn2
          (mul_nonneg hC₁.le (Real.log_nonneg (by linarith [mul_pos hlam z.2.1])))
    _ = C₁ * (C₂ * z.1.2) * (Real.log (lam * z.1.1 + 2) * lam ^ gamma) := by ring

theorem integral_piBox_dirichlet_sq_mul_abs_snd_le (z : PosQuad) :
    ∃ C > 0, ∀ {lam gamma : ℝ}, 0 < lam → 0 < gamma →
      ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ≤
        C * (lam * Real.log (lam ^ gamma * z.1.2 + 2)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := integral_norm_dirichletSum_sq_le
  obtain ⟨C₂, hC₂, hb₂⟩ := integral_norm_dirichletSum_sq_mul_abs_le
  refine ⟨C₁ * z.1.1 * C₂, mul_pos (mul_pos hC₁ z.2.1) hC₂, fun {lam gamma} hlam hgamma ↦ ?_⟩
  have hprod : ∫ u in piBox,
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| =
      (∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2) *
      (∫ u₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 *
        |u₂|) := by
    rw [piBox_def, Measure.volume_eq_prod, ← setIntegral_prod_mul]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
    ring
  rw [hprod]
  have h1 : ∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2 ≤
      C₁ * (lam * z.1.1) :=
    (hb₁ _).trans (mul_le_mul_of_nonneg_left
      (nat_floor_toNat_le (mul_pos hlam z.2.1).le) hC₁.le)
  have h2 : ∫ u₂ in Set.Icc (-Real.pi) Real.pi,
      ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 * |u₂| ≤
      C₂ * Real.log (lam ^ gamma * z.1.2 + 2) :=
    (hb₂ _).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by linarith [nat_floor_toNat_le (mul_pos (Real.rpow_pos_of_pos hlam gamma) z.2.2).le]))
      hC₂.le)
  have hnn2 : 0 ≤ ∫ u₂ in Set.Icc (-Real.pi) Real.pi,
      ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 * |u₂| :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
  calc (∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum ⌊lam * z.1.1⌋.toNat u₁‖ ^ 2) *
        (∫ u₂ in Set.Icc (-Real.pi) Real.pi,
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u₂‖ ^ 2 * |u₂|)
      ≤ (C₁ * (lam * z.1.1)) * (C₂ * Real.log (lam ^ gamma * z.1.2 + 2)) :=
        mul_le_mul h1 h2 hnn2 (mul_nonneg hC₁.le (mul_pos hlam z.2.1).le)
    _ = C₁ * z.1.1 * C₂ * (lam * Real.log (lam ^ gamma * z.1.2 + 2)) := by ring

/-! ### 2. Reusable 1D Axis Main Terms and Remainder Decay Lemmas -/

/-- Horizontal-axis power-weighted main term for $\upsilon_1 < 1$. -/
theorem tendsto_scaledCov_f_fst_rpow {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : v₁ < 1) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦
        scaledCov (fun u ↦ f (u.1, 0)) (fun l g ↦ l ^ ((1 - v₁ + g) / 2)) lam gamma x y)
      atTop (𝓝 (ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y)) := by
  have h1 := tendsto_dirichlet_rpow_axis hF hv₁ zero_lt_one x.2.1 y.2.1
  simp only [Real.rpow_one] at h1
  have h2 := tendsto_dirichlet_one_scaled hgamma x.2.2 y.2.2
  have hprod := h1.mul h2
  have hlim_eq :
      (L (1, 0) * fbmSpectralConst ((1 - v₁) / 2) * fbsKernel1D ((1 - v₁) / 2) x.1.1 y.1.1) *
        (2 * Real.pi * fbsKernel1D (1 / 2) x.1.2 y.1.2) =
      ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y := by
    rw [ndKappaPlusSq_lt_one hv₁, ndHp1_def, min_eq_left hv₁.le, fbsKernel2D_def]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [scaledCov_prod_one_left (integrableOn_f_fst_Icc hF)]
  have hpow : (lam ^ ((1 - v₁ + gamma) / 2)) ^ (-2 : ℤ) = lam ^ (v₁ - 1) * (lam ^ gamma)⁻¹ := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat,
      show (1 - v₁ + gamma) / 2 * (-2 : ℝ) = (v₁ - 1) + (-gamma) by ring,
      Real.rpow_add hlam, Real.rpow_neg hlam.le]
  rw [hpow]
  ring

/-- Vertical-axis Riemann–Lebesgue main term for $\upsilon_2 > 1$ under $\lambda^{1/2}$ scaling
(reused in Parts I and II). -/
theorem tendsto_scaledCov_f_snd_gt_one {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₂ : 1 < v₂) (hgamma : 0 < gamma) (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦
        scaledCov (fun u ↦ f (0, u.2)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y)
      atTop (𝓝 (ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) 0 x y)) := by
  have h1 := tendsto_dirichlet_one_scaled zero_lt_one x.2.1 y.2.1
  simp only [Real.rpow_one] at h1
  have h2 := tendsto_dirichlet_gt_one_axis hF.swap hv₂ hgamma x.2.2 y.2.2
  simp only [Prod.swap_prod_mk] at h2
  have hprod := h1.mul h2
  have hlim_eq :
      (2 * Real.pi * fbsKernel1D (1 / 2) x.1.1 y.1.1) *
        (2 * fbsKernel1D 0 x.1.2 y.1.2 * ∫ v in Set.Icc (-Real.pi) Real.pi,
          f (0, v) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))) =
      ndKappaMinusSq v₂ L f * fbsKernel2D (1 / 2) 0 x y := by
    rw [ndKappaMinusSq_gt_one hv₂, fbsKernel2D_def]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [scaledCov_prod_one_right (integrableOn_f_snd_Icc hF)]
  have hpow : (lam ^ (1 / 2 : ℝ)) ^ (-2 : ℤ) = lam⁻¹ := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat,
      show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow]
  ring

/-- Horizontal-axis Riemann–Lebesgue main term for $\upsilon_1 > 1$ and $\gamma \le 1$. -/
theorem tendsto_scaledCov_f_fst_gt_one {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : 1 < v₁) (hgamma : 0 < gamma) (hgam1 : gamma ≤ 1)
    (x y : PosQuad) :
    Tendsto (fun lam : ℝ ↦
        scaledCov (fun u ↦ f (u.1, 0)) (fun l _ ↦ l ^ (1 / 2 : ℝ)) lam gamma x y)
      atTop (𝓝 (if gamma = 1 then ndKappaPlusSq v₁ L f * fbsKernel2D 0 (1 / 2) x y else 0)) := by
  have h1 := tendsto_dirichlet_gt_one_axis hF hv₁ zero_lt_one x.2.1 y.2.1
  simp only [Real.rpow_one] at h1
  have h2 := tendsto_dirichlet_one_scaled hgamma x.2.2 y.2.2
  have hpow_lim : Tendsto (fun lam : ℝ ↦ lam ^ (gamma - 1)) atTop
      (𝓝 (if gamma = 1 then 1 else 0)) := by
    rcases eq_or_lt_of_le hgam1 with rfl | hlt
    · simp only [↓reduceIte, sub_self, Real.rpow_zero]
      exact tendsto_const_nhds
    · simp only [hlt.ne, ↓reduceIte]
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hlt)
  have hprod := (hpow_lim.mul h1).mul h2
  have hlim_eq :
      (if gamma = 1 then 1 else 0) * (2 * fbsKernel1D 0 x.1.1 y.1.1 *
        ∫ v in Set.Icc (-Real.pi) Real.pi,
          f (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))) *
        (2 * Real.pi * fbsKernel1D (1 / 2) x.1.2 y.1.2) =
      if gamma = 1 then ndKappaPlusSq v₁ L f * fbsKernel2D 0 (1 / 2) x y else 0 := by
    split_ifs
    · rw [ndKappaPlusSq_gt_one hv₁, fbsKernel2D_def]; ring
    · ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [scaledCov_prod_one_left (integrableOn_f_fst_Icc hF)]
  have hpow : (lam ^ (1 / 2 : ℝ)) ^ (-2 : ℤ) = lam ^ (gamma - 1) * (lam ^ gamma)⁻¹ := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, Int.cast_neg, Int.cast_ofNat,
      show (1 / 2 : ℝ) * (-2 : ℝ) = (gamma - 1) + (-gamma) by ring,
      Real.rpow_add hlam, Real.rpow_neg hlam.le]
  rw [hpow]
  ring

/-- Remainder decay along the vertical axis when $\upsilon_2 > 1$ (reused in Parts I and II). -/
theorem tendsto_nd_remainder_sub_snd_fixed {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₂ : 1 < v₂) (_hgamma : 0 < gamma) (z : PosQuad) :
    Tendsto (fun lam : ℝ ↦ lam⁻¹ * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
          (|u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|))
      atTop (𝓝 0) := by
  obtain ⟨M_W, hMW, hW_bd⟩ := ndWeight_bdd hF
  obtain ⟨C₁, hC₁, hb₁⟩ := norm_pair_dirichlet_le z.2.1 z.2.1
  let U : ℝ → ℝ × ℝ → ℝ := fun lam u ↦
    (Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ Set.Icc (-Real.pi) Real.pi).indicator
      (fun u ↦ C₁ * Real.pi ^ 2 * ((1 + u.1 ^ 2)⁻¹ * |u.2| ^ (v₂ - 2)) *
        |ndWeight v₁ v₂ L f (u.1 / lam, u.2) - ndWeight v₁ v₂ L f (0, u.2)|) u
  have hmeas_U_of : ∀ {lam : ℝ}, 0 < lam → AEStronglyMeasurable (U lam) volume :=
      fun {lam} hlam ↦ by
    refine (aestronglyMeasurable_indicator_iff
      (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
    have hm1 : Measurable (fun u : ℝ × ℝ ↦ C₁ * Real.pi ^ 2 *
        ((1 + u.1 ^ 2)⁻¹ * |u.2| ^ (v₂ - 2))) := by fun_prop
    have hw1 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (u.1 / lam, u.2))
        (volume.restrict (Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
          Set.Icc (-Real.pi) Real.pi)) := by
      have hm := aestronglyMeasurable_ndWeight_rescaled hF hlam zero_lt_one
      simpa [div_one, neg_mul, one_mul] using hm
    have hw2 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (0, u.2))
        (volume.restrict (Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
          Set.Icc (-Real.pi) Real.pi)) := by
      have hm := aestronglyMeasurable_ndWeight_snd_rescaled hF (s₁ := lam) zero_lt_one
      simpa [div_one, neg_mul, one_mul] using hm
    exact hm1.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable (hw1.sub hw2))
  let bound : ℝ × ℝ → ℝ := fun u ↦
    (Set.univ ×ˢ Set.Icc (-Real.pi) Real.pi).indicator
      (fun u ↦ (C₁ * Real.pi ^ 2 * (2 * M_W)) * ((1 + u.1 ^ 2)⁻¹ * |u.2| ^ (v₂ - 2))) u
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun u₁ : ℝ ↦ (C₁ * Real.pi ^ 2 * (2 * M_W)) * (1 + u₁ ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    have h2 : Integrable (fun u₂ : ℝ ↦
        (Set.Icc (-Real.pi) Real.pi).indicator (fun t : ℝ ↦ |t| ^ (v₂ - 2)) u₂) volume :=
      (integrableOn_abs_rpow_Icc_pi_of_gt (by linarith)).integrable_indicator measurableSet_Icc
    have heq : bound = fun u : ℝ × ℝ ↦
        ((C₁ * Real.pi ^ 2 * (2 * M_W)) * (1 + u.1 ^ 2)⁻¹) *
        ((Set.Icc (-Real.pi) Real.pi).indicator (fun t : ℝ ↦ |t| ^ (v₂ - 2)) u.2) := by
      ext u
      dsimp only [bound]
      by_cases hu2 : u.2 ∈ Set.Icc (-Real.pi) Real.pi
      · have hu : u ∈ Set.univ ×ˢ Set.Icc (-Real.pi) Real.pi := ⟨Set.mem_univ _, hu2⟩
        simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu2]
        ring
      · have hu : u ∉ Set.univ ×ˢ Set.Icc (-Real.pi) Real.pi := fun h ↦ hu2 h.2
        simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu2, mul_zero]
    rw [heq, Measure.volume_eq_prod]
    exact h1.mul_prod h2
  have hbound_U_of : ∀ {lam : ℝ}, 0 < lam → ∀ᵐ u ∂volume, ‖U lam u‖ ≤ bound u :=
      fun {lam} hlam ↦ .of_forall fun u ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [U, bound]
    by_cases hu : u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ Set.Icc (-Real.pi) Real.pi
    · have hu_univ : u ∈ Set.univ ×ˢ Set.Icc (-Real.pi) Real.pi := ⟨Set.mem_univ _, hu.2⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu_univ, abs_mul, abs_abs,
        abs_of_nonneg (by positivity :
          0 ≤ C₁ * Real.pi ^ 2 * ((1 + u.1 ^ 2)⁻¹ * |u.2| ^ (v₂ - 2)))]
      have hu_pi1 : (u.1 / lam, u.2) ∈ piBox := mem_piBox_iff.mpr
        ⟨abs_le.mp (by
          rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
          exact (abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩).trans_eq (mul_comm _ _)), hu.2⟩
      have hu_pi2 : (0, u.2) ∈ piBox := mem_piBox_iff.mpr
        ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, hu.2⟩
      have hdiff : |ndWeight v₁ v₂ L f (u.1 / lam, u.2) - ndWeight v₁ v₂ L f (0, u.2)| ≤
          2 * M_W := by
        have := hW_bd _ hu_pi1
        have := hW_bd _ hu_pi2
        linarith [abs_sub (ndWeight v₁ v₂ L f (u.1 / lam, u.2)) (ndWeight v₁ v₂ L f (0, u.2))]
      calc C₁ * Real.pi ^ 2 * ((1 + u.1 ^ 2)⁻¹ * |u.2| ^ (v₂ - 2)) *
            |ndWeight v₁ v₂ L f (u.1 / lam, u.2) - ndWeight v₁ v₂ L f (0, u.2)|
          ≤ C₁ * Real.pi ^ 2 * ((1 + u.1 ^ 2)⁻¹ * |u.2| ^ (v₂ - 2)) * (2 * M_W) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = (C₁ * Real.pi ^ 2 * (2 * M_W)) * ((1 + u.1 ^ 2)⁻¹ * |u.2| ^ (v₂ - 2)) := by ring
    · rw [Set.indicator_of_notMem hu, abs_zero]
      by_cases hu_univ : u ∈ Set.univ ×ˢ Set.Icc (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hu_univ]; positivity
      · rw [Set.indicator_of_notMem hu_univ]
  have hlim_U : ∀ᵐ u ∂volume, Tendsto (fun lam : ℝ ↦ U lam u) atTop (𝓝 0) := by
    filter_upwards [ae_axes_ne_zero] with u ⟨_, hu2⟩
    by_cases hu2_mem : u.2 ∈ Set.Icc (-Real.pi) Real.pi
    · have hev : ∀ᶠ lam : ℝ in atTop,
          u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ Set.Icc (-Real.pi) Real.pi := by
        filter_upwards [eventually_gt_atTop (|u.1| / Real.pi)] with lam hlam
        have hle : |u.1| ≤ lam * Real.pi := ((div_lt_iff₀ Real.pi_pos).mp hlam).le
        exact ⟨⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩, hu2_mem⟩
      have hW := (tendsto_ndWeight_snd_fixed hF (u₁ := u.1) hu2_mem hu2).abs
      rw [abs_zero] at hW
      have hlim0 := hW.const_mul (C₁ * Real.pi ^ 2 * ((1 + u.1 ^ 2)⁻¹ * |u.2| ^ (v₂ - 2)))
      rw [mul_zero] at hlim0
      refine hlim0.congr' ?_
      filter_upwards [hev] with lam hmem
      simp only [U, Set.indicator_of_mem hmem]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards with lam
      have hnot : u ∉ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ Set.Icc (-Real.pi) Real.pi :=
        fun h ↦ hu2_mem h.2
      simp only [U, Set.indicator_of_notMem hnot]
  have hU_tend := tendsto_integral_filter_of_dominated_convergence bound
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hlam ↦ hmeas_U_of hlam)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hlam ↦ hbound_U_of hlam) hbound_int hlim_U
  rw [integral_zero] at hU_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tend ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg (inv_nonneg.mpr hlam.le)
      (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity)
  · filter_upwards [eventually_ge_atTop (max 1 (2 / z.1.1))] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
    have hlam1 : max 1 (max (2 / z.1.1) (2 / z.1.1)) ≤ lam ^ (1 : ℝ) := by
      simpa only [Real.rpow_one, max_self] using hlam
    let S : Set (ℝ × ℝ) :=
      Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ Set.Icc (-Real.pi) Real.pi
    have hresc := integral_piBox_dirichlet_rescale_fst (gamma := gamma)
      (g := fun u : ℝ × ℝ ↦
        |u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|) hlam_pos z z
    let Lhs : ℝ × ℝ → ℝ := S.indicator fun u ↦
      ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
        (|u.2| ^ v₂ * |ndWeight v₁ v₂ L f (u.1 / lam, u.2) - ndWeight v₁ v₂ L f (0, u.2)|)
    have hlhs_eq : lam⁻¹ * ∫ u in piBox,
          ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
            (|u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|) =
        ∫ u : ℝ × ℝ, Lhs u := by
      rw [show (∫ u in piBox,
          ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
            (|u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|)) =
          lam * ∫ u in S,
            ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 *
              ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
              (|u.2| ^ v₂ * |ndWeight v₁ v₂ L f (u.1 / lam, u.2) -
                ndWeight v₁ v₂ L f (0, u.2)|) from by
          calc _ = ∫ u in piBox,
                ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ *
                  ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ *
                  ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ *
                  ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ *
                  |(|u.2| ^ v₂ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)|)| := by
                refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
                rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                  (abs_nonneg _))]
                ring
            _ = _ := by
                rw [hresc]
                congr 1
                refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
                rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                  (abs_nonneg _))]
                ring,
        inv_mul_cancel_left₀ hlam_pos.ne',
        ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    have hU_int : Integrable (U lam) volume :=
      hbound_int.mono' (hmeas_U_of hlam_pos) (hbound_U_of hlam_pos)
    have hLhs_meas : AEStronglyMeasurable Lhs volume := by
      refine (aestronglyMeasurable_indicator_iff
        (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
      have hc : Continuous fun u : ℝ × ℝ ↦
          ‖((lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam))‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 := by
        have hc1 : Continuous fun u : ℝ × ℝ ↦
            ‖((lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam))‖ ^ 2 := by
          simp only [dirichletSum_def]; fun_prop
        have hc2 : Continuous fun u : ℝ × ℝ ↦ ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 :=
          ((continuous_norm_dirichletSum _).comp continuous_snd).pow 2
        exact hc1.mul hc2
      have hc3 : Continuous fun u : ℝ × ℝ ↦ |u.2| ^ v₂ :=
        (continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hF.v₂_pos.le
      have hw1 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (u.1 / lam, u.2))
          (volume.restrict S) := by
        have hm := aestronglyMeasurable_ndWeight_rescaled hF hlam_pos zero_lt_one
        simpa [S, div_one, neg_mul, one_mul] using hm
      have hw2 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (0, u.2))
          (volume.restrict S) := by
        have hm := aestronglyMeasurable_ndWeight_snd_rescaled hF (s₁ := lam) zero_lt_one
        simpa [S, div_one, neg_mul, one_mul] using hm
      exact hc.aestronglyMeasurable.mul
        (hc3.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable (hw1.sub hw2)))
    have hle_ae : ∀ᵐ u ∂volume, Lhs u ≤ U lam u := by
      filter_upwards [ae_axes_ne_zero] with u ⟨_, hu2⟩
      by_cases hu : u ∈ S
      · dsimp only [Lhs, U, S] at hu ⊢
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
        have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
          rw [Real.rpow_one, abs_le]; exact ⟨by linarith [hu.1.1], hu.1.2⟩
        have hD1 : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 ≤
            C₁ * (1 + u.1 ^ 2)⁻¹ := by
          have h := hb₁ zero_lt_one hlam1 hu1_bd
          simpa [Real.rpow_one, sq] using h
        have hD2 : ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂ ≤
            Real.pi ^ 2 * |u.2| ^ (v₂ - 2) := by
          have hpi := norm_dirichletSum_le_pi_div ⌊lam ^ gamma * z.1.2⌋.toNat hu.2 hu2
          have hsq : ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 ≤
              Real.pi ^ 2 / |u.2| ^ 2 := by
            simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hpi 2
          calc ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |u.2| ^ v₂
              ≤ (Real.pi ^ 2 / |u.2| ^ 2) * |u.2| ^ v₂ :=
                mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (abs_nonneg _) _)
            _ = Real.pi ^ 2 * |u.2| ^ (v₂ - 2) := by
                rw [Real.rpow_sub (abs_pos.mpr hu2), Real.rpow_two]; ring
        have hprod_le := mul_le_mul hD1 hD2 (by positivity) (by positivity)
        have hfinal := mul_le_mul_of_nonneg_right hprod_le
          (abs_nonneg (ndWeight v₁ v₂ L f (u.1 / lam, u.2) - ndWeight v₁ v₂ L f (0, u.2)))
        simpa [mul_assoc, mul_left_comm, mul_comm] using hfinal
      · dsimp only [Lhs, U, S] at hu ⊢
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
    have hLhs_int : Integrable Lhs volume :=
      hU_int.mono' hLhs_meas (hle_ae.mono fun u hu ↦ by
        have hnn : 0 ≤ Lhs u := Set.indicator_nonneg (fun _ _ ↦ by positivity) _
        rw [Real.norm_of_nonneg hnn]
        exact hu.trans (by
          have hunn : 0 ≤ U lam u := Set.indicator_nonneg (fun _ _ ↦ by positivity) _
          linarith [le_abs_self (U lam u)]))
    rw [hlhs_eq]
    exact integral_mono_ae hLhs_int hU_int hle_ae

/-- Remainder decay along the horizontal axis when $\upsilon_1 < 1$ and
$\upsilon_1 / \upsilon_2 < \gamma$. -/
theorem tendsto_nd_remainder_sub_fst_rpow {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : v₁ < 1) (hgamma : v₁ / v₂ < gamma) (z : PosQuad) :
    Tendsto (fun lam : ℝ ↦ lam ^ (-(1 - v₁ + gamma)) * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
          (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|))
      atTop (𝓝 0) := by
  have hgp : 0 < gamma := lt_trans (div_pos hF.v₁_pos hF.v₂_pos) hgamma
  obtain ⟨M_W, hMW, hW_bd⟩ := ndWeight_bdd hF
  obtain ⟨C₁, hC₁, hb₁⟩ := norm_pair_dirichlet_le z.2.1 z.2.1
  obtain ⟨C₂, hC₂, hb₂⟩ := norm_pair_dirichlet_le z.2.2 z.2.2
  let G : ℝ → ℝ × ℝ → ℝ := fun lam u ↦
    (Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
      Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)).indicator
      (fun u ↦
        ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 *
        ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 *
        (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
          ndWeight v₁ v₂ L f (u.1 / lam, 0)|)) u
  have hmeas : ∀ᶠ lam : ℝ in atTop, AEStronglyMeasurable (G lam) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
    refine (aestronglyMeasurable_indicator_iff
      (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
    have hc1 : Continuous fun u : ℝ × ℝ ↦
        ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 := by
      simp only [dirichletSum_def]; fun_prop
    have hc2 : Continuous fun u : ℝ × ℝ ↦
        ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 := by
      simp only [dirichletSum_def]; fun_prop
    have hc3 : Continuous fun u : ℝ × ℝ ↦ |u.1| ^ v₁ :=
      (continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le
    have hw1 := aestronglyMeasurable_ndWeight_rescaled hF hlam hlg
    have hw2 := aestronglyMeasurable_ndWeight_fst_rescaled hF (s₂ := lam ^ gamma) hlam
    exact (hc1.mul hc2).aestronglyMeasurable.mul
      (hc3.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable (hw1.sub hw2)))
  let bound : ℝ × ℝ → ℝ := fun u ↦
    (C₁ * C₂ * (2 * M_W)) * ((|u.1| ^ v₁ * (1 + u.1 ^ 2)⁻¹) * (1 + u.2 ^ 2)⁻¹)
  have hbound_int : Integrable bound volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_rpow_mul_one_add_sq_inv (lt_trans (by norm_num) hF.v₁_pos) hv₁).mul_prod
      integrable_inv_one_add_sq).const_mul _
  let L₁ : ℝ := max 1 (max (2 / z.1.1) (2 / z.1.1))
  let L₂ : ℝ := (max 1 (max (2 / z.1.2) (2 / z.1.2))) ^ gamma⁻¹
  have hbound : ∀ᶠ lam : ℝ in atTop, ∀ᵐ u ∂volume, ‖G lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 (max L₁ L₂))] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam_pos gamma
    have hL1 : max 1 (max (2 / z.1.1) (2 / z.1.1)) ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact (le_max_left L₁ L₂).trans (le_max_right 1 (max L₁ L₂)) |>.trans hlam
    have hL2 : max 1 (max (2 / z.1.2) (2 / z.1.2)) ≤ lam ^ gamma := by
      have hle : L₂ ≤ lam := (le_max_right L₁ L₂).trans (le_max_right 1 (max L₁ L₂)) |>.trans hlam
      calc max 1 (max (2 / z.1.2) (2 / z.1.2)) = L₂ ^ gamma := by
            dsimp only [L₂]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgp.ne', Real.rpow_one]
        _ ≤ lam ^ gamma := Real.rpow_le_rpow (by positivity) hle hgp.le
    refine .of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [G, bound]
    by_cases hu : u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
        Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
    · rw [Set.indicator_of_mem hu, abs_of_nonneg (by positivity)]
      have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one, abs_le]; exact ⟨by linarith [hu.1.1], hu.1.2⟩
      have hu2_bd : |u.2| ≤ lam ^ gamma * Real.pi :=
        abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩
      have hD1 : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 ≤
          C₁ * (1 + u.1 ^ 2)⁻¹ := by
        simpa [Real.rpow_one, sq] using hb₁ zero_lt_one hL1 hu1_bd
      have hD2 : ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 ≤
          C₂ * (1 + u.2 ^ 2)⁻¹ := by
        simpa [sq] using hb₂ hgp hL2 hu2_bd
      have hu_pi1 : (u.1 / lam, u.2 / lam ^ gamma) ∈ piBox := mem_piBox_iff.mpr
        ⟨abs_le.mp (by
          rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
          exact (abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩).trans_eq (mul_comm _ _)),
         abs_le.mp (by
          rw [abs_div, abs_of_pos hlg, div_le_iff₀ hlg]
          exact (abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩).trans_eq (mul_comm _ _))⟩
      have hu_pi2 : (u.1 / lam, 0) ∈ piBox := mem_piBox_iff.mpr
        ⟨(mem_piBox_iff.mp hu_pi1).1, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
      have hdiff : |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
          ndWeight v₁ v₂ L f (u.1 / lam, 0)| ≤ 2 * M_W := by
        have := hW_bd _ hu_pi1
        have := hW_bd _ hu_pi2
        linarith [abs_sub (ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma))
          (ndWeight v₁ v₂ L f (u.1 / lam, 0))]
      calc _ ≤ (C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹) * (|u.1| ^ v₁ * (2 * M_W)) :=
            mul_le_mul (mul_le_mul hD1 hD2 (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_left hdiff (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hu, abs_zero]; positivity
  have hlim : ∀ᵐ u ∂volume, Tendsto (fun lam : ℝ ↦ G lam u) atTop (𝓝 0) := by
    filter_upwards [ae_axes_ne_zero] with u ⟨hu1, _⟩
    have hW := (tendsto_ndWeight_sub_fst_axis hF hgamma (u₂ := u.2) hu1).abs
    rw [abs_zero] at hW
    have hzero : Tendsto (fun lam : ℝ ↦
        C₁ * C₂ * |u.1| ^ v₁ *
          |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
            ndWeight v₁ v₂ L f (u.1 / lam, 0)|) atTop (𝓝 0) := by
      simpa using hW.const_mul (C₁ * C₂ * |u.1| ^ v₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (.of_forall fun lam ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _) ?_
    filter_upwards [eventually_ge_atTop (max 1 (max L₁ L₂))] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam)
    have hL1 : max 1 (max (2 / z.1.1) (2 / z.1.1)) ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact (le_max_left L₁ L₂).trans (le_max_right 1 (max L₁ L₂)) |>.trans hlam
    have hL2 : max 1 (max (2 / z.1.2) (2 / z.1.2)) ≤ lam ^ gamma := by
      have hle : L₂ ≤ lam := (le_max_right L₁ L₂).trans (le_max_right 1 (max L₁ L₂)) |>.trans hlam
      calc max 1 (max (2 / z.1.2) (2 / z.1.2)) = L₂ ^ gamma := by
            dsimp only [L₂]
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hgp.ne', Real.rpow_one]
        _ ≤ lam ^ gamma := Real.rpow_le_rpow (by positivity) hle hgp.le
    dsimp only [G]
    by_cases hu : u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
        Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
    · rw [Set.indicator_of_mem hu]
      have hu1_bd : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one, abs_le]; exact ⟨by linarith [hu.1.1], hu.1.2⟩
      have hu2_bd : |u.2| ≤ lam ^ gamma * Real.pi :=
        abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩
      have hD1 : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 ≤ C₁ := by
        have h := hb₁ zero_lt_one hL1 hu1_bd
        simp only [Real.rpow_one, ← sq] at h
        exact h.trans (mul_le_of_le_one_right hC₁.le
          (inv_le_one_of_one_le₀ (by linarith [sq_nonneg u.1])))
      have hD2 : ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 ≤ C₂ := by
        have h := hb₂ hgp hL2 hu2_bd
        simp only [← sq] at h
        exact h.trans (mul_le_of_le_one_right hC₂.le
          (inv_le_one_of_one_le₀ (by linarith [sq_nonneg u.2])))
      have h12 := mul_le_mul hD1 hD2 (by positivity) hC₁.le
      have h3 := mul_le_mul_of_nonneg_right h12 (by positivity :
        0 ≤ |u.1| ^ v₁ * |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
          ndWeight v₁ v₂ L f (u.1 / lam, 0)|)
      linarith [show C₁ * C₂ * (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
        ndWeight v₁ v₂ L f (u.1 / lam, 0)|) = C₁ * C₂ * |u.1| ^ v₁ *
        |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
          ndWeight v₁ v₂ L f (u.1 / lam, 0)| by ring]
    · rw [Set.indicator_of_notMem hu]; positivity
  have hdct := tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound hbound_int hlim
  rw [integral_zero] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hresc := integral_piBox_dirichlet_rescale (gamma := gamma) (g := fun u : ℝ × ℝ ↦
      |u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|) hlam z z
  have hfac : ∀ u : ℝ × ℝ,
      |u.1 / lam| ^ v₁ * |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
          ndWeight v₁ v₂ L f (u.1 / lam, 0)| =
        lam ^ (-v₁) * (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
          ndWeight v₁ v₂ L f (u.1 / lam, 0)|) := fun u ↦ by
    rw [abs_div, abs_of_pos hlam, Real.div_rpow (abs_nonneg _) hlam.le, div_eq_mul_inv,
      ← Real.rpow_neg hlam.le]; ring
  have hint_eq : ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
          (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|) =
      (lam * lam ^ gamma * lam ^ (-v₁)) * ∫ u : ℝ × ℝ, G lam u := by
    calc _ = ∫ u in piBox,
          ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ *
            ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ *
            ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ *
            |(|u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|)| := by
          refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))]
          ring
      _ = (lam * lam ^ gamma) * ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
            Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi),
            lam ^ (-v₁) * (‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * z.1.1⌋.toNat (u.1 / lam)‖ ^ 2 *
              ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
                dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat (u.2 / lam ^ gamma)‖ ^ 2 *
              (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f (u.1 / lam, u.2 / lam ^ gamma) -
                ndWeight v₁ v₂ L f (u.1 / lam, 0)|)) := by
          rw [hresc]
          congr 1
          refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)),
            hfac]
          ring
      _ = _ := by
          rw [integral_const_mul, ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
          ring
  have hpow_one : lam ^ (-(1 - v₁ + gamma)) * (lam * lam ^ gamma * lam ^ (-v₁)) = 1 := by
    conv_lhs => rhs; lhs; lhs; rw [← Real.rpow_one lam]
    rw [← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam,
      show -(1 - v₁ + gamma) + (1 + gamma + -v₁) = 0 by ring, Real.rpow_zero]
  rw [hint_eq, ← mul_assoc, hpow_one, one_mul]

/-- Remainder decay along the horizontal axis when $\upsilon_1 > 1$ and $\gamma \le 1$. -/
theorem tendsto_nd_remainder_sub_fst_fixed {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : 1 < v₁) (hgamma : 0 < gamma) (hgam1 : gamma ≤ 1)
    (z : PosQuad) :
    Tendsto (fun lam : ℝ ↦ lam⁻¹ * ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
          (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|))
      atTop (𝓝 0) := by
  have hsw := tendsto_nd_remainder_sub_snd_fixed hF.swap hv₁ (inv_pos.mpr hgamma)
    (mkPosQuad z.1.2 z.1.1 z.2.2 z.2.1)
  have hsw_pow : Tendsto (fun lam : ℝ ↦ (lam ^ gamma)⁻¹ * ∫ u in piBox,
      ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊(lam ^ gamma) ^ gamma⁻¹ * z.1.1⌋.toNat u.2‖ ^ 2 *
        (|u.2| ^ v₁ * |ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) u -
          ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) (0, u.2)|))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mkPosQuad_fst, mkPosQuad_snd] using
      hsw.comp (tendsto_rpow_atTop hgamma)
  have hlim : Tendsto (fun lam : ℝ ↦ (lam ^ gamma)⁻¹ * ∫ u in piBox,
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
        (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|))
      atTop (𝓝 0) := by
    refine hsw_pow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    congr 1
    have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      simpa [Measure.volume_eq_prod] using
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
    have hpre : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' piBox = piBox := by
      ext u; simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_swap, Prod.snd_swap, and_comm]
    have hint := hmp.setIntegral_preimage_emb hemb (fun u : ℝ × ℝ ↦
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊(lam ^ gamma) ^ gamma⁻¹ * z.1.1⌋.toNat u.2‖ ^ 2 *
          (|u.2| ^ v₁ * |ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) u -
            ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) (0, u.2)|)) piBox
    rw [hpre] at hint
    rw [← hint]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
    have hrp : (lam ^ gamma) ^ gamma⁻¹ = lam := by
      rw [← Real.rpow_mul hlam.le, mul_inv_cancel₀ hgamma.ne', Real.rpow_one]
    have hw_eq : ∀ a b : ℝ, ndWeight v₂ v₁ (fun x ↦ L x.swap) (fun x ↦ f x.swap) (a, b) =
        ndWeight v₁ v₂ L f (b, a) := fun a b ↦ by
      by_cases h0 : (a, b) = (0, 0)
      · have h0' : (b, a) = (0, 0) := Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)
        simp [ndWeight_def, h0, h0']
      · have h0' : (b, a) ≠ (0, 0) := fun h ↦
          h0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        simp [ndWeight_def, ndQuot_def, h0, h0', anisoRadial_apply, add_comm]
    simp only [Prod.fst_swap, Prod.snd_swap, hrp]
    rw [show u.swap = (u.2, u.1) from rfl, hw_eq u.2 u.1, hw_eq 0 u.1,
      show (u.1, u.2) = u from rfl]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_nonneg (inv_nonneg.mpr hlam.le)
      (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
    have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    have hpow_le : lam⁻¹ ≤ (lam ^ gamma)⁻¹ := by
      rw [inv_le_inv₀ hlam (Real.rpow_pos_of_pos hlam gamma)]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 hgam1
    have hnn : 0 ≤ ∫ u in piBox,
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 *
          (|u.1| ^ v₁ * |ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)|) :=
      setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity
    exact mul_le_mul_of_nonneg_right hpow_le hnn

end Papers.arxiv_2301_02015
