module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04410.EnergyConservationBesov
public import Papers.arxiv_2307_04410.LerayHopfIdentity

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Viscous Dissipation Decay Rates and Balanced Energy Discrepancy Bounds

Formalizes the quantitative Section 4 viscous-dissipation bounds
($\nu \int_0^T \|\nabla v_\varepsilon(s)\|_2^2\,\mathrm{d}s$) and balanced energy-discrepancy
rates $O(\nu^{(\beta-\alpha)/(\alpha - 2\alpha\beta + \beta)})$ and $O(\nu^{(\beta-\alpha)/\beta})$
for Leray–Hopf weak solutions on $\mathbb{T}^3$.

## Source correspondence

* Section 4 (`main.tex`, lines 805–889):
  `mollified_dissipation_le_of_besov_le_half`, `mollified_dissipation_le_of_besov_half_lt`,
  `lerayHopf_mollified_energy_discrepancy_rate_low`,
  `lerayHopf_mollified_energy_discrepancy_rate_high`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Measurability and Space-Time Besov Norm Helpers -/

private lemma eLpNorm_two_sq_eq_int {F : Type*} [NormedAddCommGroup F] {u : Torus3 → F}
    (hu : MemLp u 2 μT) :
    (eLpNorm u 2 μT).toReal ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂μT := by
  rw [← hu.norm_toLp_sq, Lp.norm_def, eLpNorm_congr_ae hu.coeFn_toLp]

private lemma aestronglyMeasurable_grad_mollify_norm_sq {T : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {u : ℝ → Torus3 → Vec3}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hu1 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (u s) 1 μT) :
    AEStronglyMeasurable
      (fun s ↦ ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT)
      (volume.restrict (Set.Ioo 0 T)) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let G_coord (p : Fin 3 × Fin 3) (q : ℝ × Torus3) : ℝ :=
    ∫ w : Torus3, torusPartialDeriv p.2 (periodizedKernel ρ ε) (q.2 - w) * u q.1 w p.1 ∂μT
  have hK_cont (j : Fin 3) : Continuous (torusPartialDeriv j (periodizedKernel ρ ε)) :=
    ((isSmoothTorus_periodizedKernel hρ hε0 hε1).partialDeriv j).continuous
  have hG_coord (p : Fin 3 × Fin 3) : AEStronglyMeasurable (G_coord p) (μI.prod μT) := by
    let F (q : ℝ × Torus3) (w : Torus3) : ℝ :=
      torusPartialDeriv p.2 (periodizedKernel ρ ε) (q.2 - w) * u q.1 w p.1
    have hqmp : QuasiMeasurePreserving (fun r : (ℝ × Torus3) × Torus3 ↦ (r.1.1, r.2))
        ((μI.prod μT).prod μT) (μI.prod μT) := by
      have hm : Measurable (fun r : (ℝ × Torus3) × Torus3 ↦ (r.1.1, r.2)) :=
        measurable_fst.fst.prodMk measurable_snd
      refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
      rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm)]
      have hpre (r : ℝ × Torus3) :
          μT (Prod.mk r ⁻¹' ((fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.2)) ⁻¹' s)) =
            μT (Prod.mk r.1 ⁻¹' s) := rfl
      simp_rw [hpre]
      rw [Measure.prod_apply hs] at hμs
      have hae1 : (fun t : ℝ ↦ μT (Prod.mk t ⁻¹' s)) =ᵐ[μI] 0 :=
        (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hs).aemeasurable).1 hμs
      exact (lintegral_congr_ae
        ((Measure.quasiMeasurePreserving_fst (μ := μI) (ν := μT)).ae hae1)).trans
        lintegral_zero
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) ((μI.prod μT).prod μT) :=
      ((hK_cont p.2).comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp_aestronglyMeasurable
          hu_meas).comp_quasiMeasurePreserving hqmp)
    exact hF_meas.integral_prod_right'
  let G_mol (q : ℝ × Torus3) : Mat3 :=
    ∑ p : Fin 3 × Fin 3, G_coord p q • EuclideanSpace.single p (1 : ℝ)
  have hG_meas : AEStronglyMeasurable G_mol (μI.prod μT) :=
    Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦ (hG_coord p).smul_const _
  refine (hG_meas.norm.pow 2).integral_prod_right'.congr ?_
  filter_upwards [hu1] with s hs1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hG_eq : G_mol (s, z) = torusSpatialGrad (periodicMollify ρ ε (u s)) z := by
    ext ⟨i, j⟩
    have hsi : MemLp (fun w ↦ u s w i) 1 μT := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hs1
    rw [show G_mol (s, z) (i, j) = G_coord (i, j) (s, z) by simp [G_mol, Pi.single_apply],
      torusSpatialGrad_apply,
      show (fun w ↦ periodicMollify ρ ε (u s) w i) = periodicMollify ρ ε (fun w ↦ u s w i) from
        funext fun w ↦ periodicMollify_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i) hρ hε0 hs1 w,
      torusPartialDeriv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hsi j z]
    simpa [G_coord, smul_eq_mul, sub_sub_cancel] using integral_sub_left_eq_self
      (fun w : Torus3 ↦ torusPartialDeriv j (periodizedKernel ρ ε) w * u s (z - w) i) μT z
  dsimp only [Pi.pow_apply]
  rw [hG_eq]

private lemma integral_rpow_besovNorm_le {T α β p_exp : ℝ} (hT : 0 < T) (hp_pos : 0 < p_exp)
    (hp_le : p_exp ≤ 1 / α)
    {u : ℝ → Torus3 → Vec3}
    (hu_besov : MemSpaceTimeBesov T (ENNReal.ofReal (1 / α))
      (ENNReal.ofReal (2 / (1 - α))) β u) :
    let q : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - α))
    IntegrableOn (fun s ↦ torusBesovNorm q β (u s) ^ p_exp) (Set.Ioo 0 T) volume ∧
      ∫ s in Set.Ioo 0 T, torusBesovNorm q β (u s) ^ p_exp ≤
        T ^ (1 - p_exp * α) *
          spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β u ^ p_exp := by
  let q : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - α))
  let μS : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μS := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨_, _, hu_lp⟩ := memSpaceTimeBesov_iff.1 hu_besov
  have hα_pos : 0 < α := by
    by_contra h
    push Not at h
    have h1a : 1 / α ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one h
    linarith [hp_pos.trans_le (hp_le.trans h1a)]
  have h1a_pos : 0 < 1 / α := div_pos zero_lt_one hα_pos
  let g : ℝ → ℝ := fun s ↦ torusBesovNorm q β (u s)
  have hg_nn (s : ℝ) : 0 ≤ g s := torusBesovNorm_nonneg q β (u s)
  have hg_sub : MemLp g (ENNReal.ofReal p_exp) μS :=
    hu_lp.mono_exponent (ENNReal.ofReal_le_ofReal hp_le)
  have hp_ne0 : ENNReal.ofReal p_exp ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hint : Integrable (fun s ↦ g s ^ p_exp) μS := by
    have h := hg_sub.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at h
    exact h.congr (Eventually.of_forall fun s ↦ by dsimp only; rw [Real.norm_of_nonneg (hg_nn s)])
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hp_le) hg_sub.aestronglyMeasurable
  rw [show μS Set.univ = ENNReal.ofReal T by simp [μS, Real.volume_Ioo],
    ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal h1a_pos.le,
    ENNReal.ofReal_rpow_of_pos hT, ← ENNReal.ofReal_toReal hu_lp.eLpNorm_lt_top.ne,
    ← spaceTimeBesovNorm_def] at hle
  let Mv := spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β u
  have hMv_nn : 0 ≤ Mv := by
    dsimp only [Mv]; rw [spaceTimeBesovNorm_def]; exact ENNReal.toReal_nonneg
  have hbd_enn : ENNReal.ofReal (∫ s in Set.Ioo 0 T, g s ^ p_exp) ≤
      ENNReal.ofReal (T ^ (1 - p_exp * α) * Mv ^ p_exp) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun s ↦ Real.rpow_nonneg (hg_nn s) _)]
    calc ∫⁻ s, ENNReal.ofReal (g s ^ p_exp) ∂μS
        = eLpNorm g (ENNReal.ofReal p_exp) μS ^ p_exp := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
              hg_sub.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
          exact lintegral_congr fun s ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn s),
              ENNReal.ofReal_rpow_of_nonneg (hg_nn s) hp_pos.le]
      _ ≤ (ENNReal.ofReal Mv * ENNReal.ofReal (T ^ (1 / p_exp - 1 / (1 / α)))) ^ p_exp :=
          ENNReal.rpow_le_rpow hle hp_pos.le
      _ = ENNReal.ofReal (T ^ (1 - p_exp * α) * Mv ^ p_exp) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hMv_nn hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hT.le _) hp_pos.le,
            ← Real.rpow_mul hT.le,
            show (1 / p_exp - 1 / (1 / α)) * p_exp = 1 - p_exp * α by
              field_simp [hp_pos.ne', hα_pos.ne'],
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hMv_nn _), mul_comm]
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hT.le _)
    (Real.rpow_nonneg hMv_nn _))] at hbd_enn
  exact ⟨hint, hbd_enn⟩

/-! ### 2. Quantitative Viscous Dissipation Bounds (Section 4) -/

/-- Quantitative viscous dissipation bound in the low-regularity regime `1 / 3 < α ≤ 1 / 2`:
$\nu \int_0^T \|\nabla v_\varepsilon(s)\|_2^2\,\mathrm{d}s \le
  C \nu \varepsilon^{2(\beta-1)} \|v\|_{L^{1/\alpha}(0,T; B^\beta_{2/(1-\alpha),\infty})}^2$. -/
theorem mollified_dissipation_le_of_besov_le_half {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {α β : ℝ} (hα13 : 1 / 3 < α) (hα_half : α ≤ 1 / 2)
    (hαβ : α < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ {ν ε : ℝ}, 0 < ν → 0 < ε → ε ≤ 1 → ∀ {u : ℝ → Torus3 → Vec3},
      MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β u →
        ν * ∫ s in Set.Ioo 0 T,
            ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT ≤
          C * ν * ε ^ (2 * (β - 1)) *
            spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
              (ENNReal.ofReal (2 / (1 - α))) β u ^ 2 := by
  let qR : ℝ := 2 / (1 - α)
  let q : ℝ≥0∞ := ENNReal.ofReal qR
  have hqR_gt3 : 3 < qR := by
    dsimp only [qR]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hq1 : 1 ≤ q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2_le_q : (2 : ℝ≥0∞) ≤ q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨Cg, hCg0, hCg⟩ := exists_const_torusSpatialGrad_periodicMollify_le_of_besov hρ
  have hvol_pos : 0 < μT.real Set.univ := by rw [μT_real_univ]; positivity
  let Cembed : ℝ := μT.real Set.univ ^ (1 / 2 - 1 / qR)
  have hCembed0 : 0 < Cembed := Real.rpow_pos_of_pos hvol_pos _
  let C_sp : ℝ := (Cg * Cembed) ^ 2
  have hC_sp0 : 0 < C_sp := sq_pos_of_pos (mul_pos hCg0 hCembed0)
  let C_time : ℝ := T ^ (1 - 2 * α)
  have hC_time0 : 0 < C_time := Real.rpow_pos_of_pos hT _
  refine ⟨C_sp * C_time, mul_pos hC_sp0 hC_time0, fun {ν ε} hν hε0 hε1 {u} hu_besov ↦ ?_⟩
  obtain ⟨hu_meas, hu_slice, _⟩ := memSpaceTimeBesov_iff.1 hu_besov
  have hu1 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (u s) 1 μT :=
    hu_slice.mono fun _ h ↦ (memTorusBesov_iff.1 h).1.mono_exponent hq1
  have hdiss_meas := aestronglyMeasurable_grad_mollify_norm_sq hρ hε0 hε1 hu_meas hu1
  obtain ⟨hbn_int, hbn_bd⟩ := integral_rpow_besovNorm_le hT (by norm_num : (0 : ℝ) < 2)
    (by rw [le_div_iff₀ (by linarith)]; linarith) hu_besov
  simp only [Real.rpow_two] at hbn_int hbn_bd
  have hdiss_pw : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT ≤
        C_sp * ε ^ (2 * (β - 1)) * torusBesovNorm q β (u s) ^ 2 := by
    filter_upwards [hu_slice] with s hs_besov
    have hu1s : MemLp (u s) 1 μT := (memTorusBesov_iff.1 hs_besov).1.mono_exponent hq1
    have hgrad_sm : IsSmoothTorus (torusSpatialGrad (periodicMollify ρ ε (u s))) :=
      (isSmoothTorus_periodicMollify hρ hε0 hu1s).spatialGrad
    have hgrad_2 := hgrad_sm.memLp 2
    have hle_2q := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2_le_q hgrad_2.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by linarith), μT_univ,
      ENNReal.ofReal_rpow_of_pos (pow_pos Real.two_pi_pos 3)] at hle_2q
    have hbd_q := hCg hε0 hq1 (by linarith : 0 ≤ β) hs_besov
    have hbd_enn : eLpNorm (torusSpatialGrad (periodicMollify ρ ε (u s))) 2 μT ≤
        ENNReal.ofReal (Cg * ε ^ (β - 1) * torusBesovNorm q β (u s) * Cembed) := by
      refine hle_2q.trans ?_
      have hsem_le : besovSeminorm q β (u s) ≤ torusBesovNorm q β (u s) := by
        rw [torusBesovNorm_def]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (u s) q μT)]
      have h1 : Cg * besovSeminorm q β (u s) * ε ^ (β - 1) ≤
          Cg * ε ^ (β - 1) * torusBesovNorm q β (u s) := by
        calc Cg * besovSeminorm q β (u s) * ε ^ (β - 1)
            = Cg * ε ^ (β - 1) * besovSeminorm q β (u s) := by ring
          _ ≤ Cg * ε ^ (β - 1) * torusBesovNorm q β (u s) :=
            mul_le_mul_of_nonneg_left hsem_le (mul_nonneg hCg0.le (Real.rpow_nonneg hε0.le _))
      have hCembed_eq : μT.real Set.univ ^ (1 / 2 - 1 / qR) =
          ((2 * Real.pi) ^ 3) ^ (1 / 2 - 1 / qR) := by rw [μT_real_univ]
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCg0.le (Real.rpow_nonneg hε0.le _))
        (torusBesovNorm_nonneg q β (u s)))]
      refine mul_le_mul ?_ (ENNReal.ofReal_le_ofReal (le_of_eq hCembed_eq.symm)) bot_le bot_le
      exact hbd_q.trans (ENNReal.ofReal_le_ofReal h1)
    have hbd_real : (eLpNorm (torusSpatialGrad (periodicMollify ρ ε (u s))) 2 μT).toReal ≤
        Cg * Cembed * ε ^ (β - 1) * torusBesovNorm q β (u s) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd_enn
      rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg hCg0.le
        (Real.rpow_nonneg hε0.le _)) (torusBesovNorm_nonneg q β (u s))) hCembed0.le)] at h1
      exact h1.trans_eq (by ring)
    rw [← eLpNorm_two_sq_eq_int hgrad_2]
    calc (eLpNorm (torusSpatialGrad (periodicMollify ρ ε (u s))) 2 μT).toReal ^ 2
        ≤ (Cg * Cembed * ε ^ (β - 1) * torusBesovNorm q β (u s)) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hbd_real 2
      _ = C_sp * ε ^ (2 * (β - 1)) * torusBesovNorm q β (u s) ^ 2 := by
          dsimp only [C_sp]; rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (ε ^ (β - 1)) 2,
            ← Real.rpow_mul hε0.le, show (β - 1) * (2 : ℕ) = 2 * (β - 1) by ring]
  have hdiss_int : IntegrableOn
      (fun s ↦ ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT)
      (Set.Ioo 0 T) volume := by
    refine (hbn_int.const_mul (C_sp * ε ^ (2 * (β - 1)))).mono' hdiss_meas ?_
    filter_upwards [hdiss_pw] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hs
  have hint_le : ∫ s in Set.Ioo 0 T,
      ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT ≤
      C_sp * C_time * ε ^ (2 * (β - 1)) *
        spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β u ^ 2 := by
    calc ∫ s in Set.Ioo 0 T, ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT
        ≤ ∫ s in Set.Ioo 0 T, C_sp * ε ^ (2 * (β - 1)) * torusBesovNorm q β (u s) ^ 2 :=
          setIntegral_mono_ae_restrict hdiss_int
            (hbn_int.const_mul (C_sp * ε ^ (2 * (β - 1)))) hdiss_pw
      _ = C_sp * ε ^ (2 * (β - 1)) * ∫ s in Set.Ioo 0 T, torusBesovNorm q β (u s) ^ 2 :=
          integral_const_mul _ _
      _ ≤ C_sp * ε ^ (2 * (β - 1)) *
            (C_time * spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β u ^ 2) :=
          mul_le_mul_of_nonneg_left hbn_bd
            (mul_nonneg hC_sp0.le (Real.rpow_nonneg hε0.le _))
      _ = C_sp * C_time * ε ^ (2 * (β - 1)) *
            spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β u ^ 2 := by ring
  exact (mul_le_mul_of_nonneg_left hint_le hν.le).trans_eq (by ring)

/-- Quantitative viscous dissipation bound in the higher-regularity regime `1 / 2 ≤ β < 1`
(covering `1 / 2 < α < β < 1`):
$\nu \int_0^T \|\nabla v_\varepsilon(s)\|_2^2\,\mathrm{d}s \le
  C \nu \varepsilon^{-1} (\sqrt{C_2})^{2 - 1/\beta}
    \|v\|_{L^{1/\alpha}(0,T; B^\beta_{2/(1-\alpha),\infty})}^{1/\beta}$. -/
theorem mollified_dissipation_le_of_besov_half_lt {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {α β : ℝ} (hα13 : 1 / 3 < α) (hαβ : α < β)
    (hβ_half : 1 / 2 ≤ β) (hβ1 : β < 1) (C2 : ℝ) (_hC2 : 0 ≤ C2) :
    ∃ C > 0, ∀ {ν ε : ℝ}, 0 < ν → 0 < ε → ε ≤ 1 → ∀ {u : ℝ → Torus3 → Vec3},
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
        MemDivFreeH (u s) ∧ ∫ z, ‖u s z‖ ^ 2 ∂μT ≤ C2) →
      MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β u →
        ν * ∫ s in Set.Ioo 0 T,
            ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT ≤
          C * ν * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ (2 - 1 / β) *
            spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
              (ENNReal.ofReal (2 / (1 - α))) β u ^ (1 / β) := by
  let qR : ℝ := 2 / (1 - α)
  let q : ℝ≥0∞ := ENNReal.ofReal qR
  have hqR_gt3 : 3 < qR := by dsimp only [qR]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hq1 : 1 ≤ q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2_le_q : (2 : ℝ≥0∞) ≤ q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨C2_grad, hC2_grad0, hC2_grad⟩ := exists_const_torusSpatialGrad_periodicMollify_le hρ
  obtain ⟨Cq_grad, hCq_grad0, hCq_grad⟩ :=
    exists_const_torusSpatialGrad_periodicMollify_le_of_besov hρ
  have hvol_pos : 0 < μT.real Set.univ := by rw [μT_real_univ]; positivity
  let Cembed : ℝ := μT.real Set.univ ^ (1 / 2 - 1 / qR)
  have hCembed0 : 0 < Cembed := Real.rpow_pos_of_pos hvol_pos _
  have hβ0 : 0 < β := by linarith
  let e₁ : ℝ := 2 - 1 / β
  let e₂ : ℝ := 1 / β
  have he1_nn : 0 ≤ e₁ := by
    dsimp only [e₁]; rw [sub_nonneg, div_le_iff₀ hβ0]; linarith
  have he2_pos : 0 < e₂ := div_pos zero_lt_one hβ0
  let C_sp : ℝ := C2_grad ^ e₁ * (Cq_grad * Cembed) ^ e₂
  let C_time : ℝ := T ^ (1 - (1 / β) * α)
  have hC_sp0 : 0 < C_sp := mul_pos
    (Real.rpow_pos_of_pos hC2_grad0 _) (Real.rpow_pos_of_pos (mul_pos hCq_grad0 hCembed0) _)
  have hC_time0 : 0 < C_time := Real.rpow_pos_of_pos hT _
  refine ⟨C_sp * C_time, mul_pos hC_sp0 hC_time0, fun {ν ε} hν hε0 hε1 {u} hu_bd hu_besov ↦ ?_⟩
  obtain ⟨hu_meas, hu_slice, _⟩ := memSpaceTimeBesov_iff.1 hu_besov
  have hu1 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (u s) 1 μT :=
    hu_slice.mono fun _ h ↦ (memTorusBesov_iff.1 h).1.mono_exponent hq1
  have hdiss_meas := aestronglyMeasurable_grad_mollify_norm_sq hρ hε0 hε1 hu_meas hu1
  obtain ⟨hbn_int, hbn_bd⟩ := integral_rpow_besovNorm_le hT he2_pos
    (one_div_le_one_div_of_le (by linarith) hαβ.le) hu_besov
  have hdiss_pw : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT ≤
        C_sp * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁ * torusBesovNorm q β (u s) ^ e₂ := by
    filter_upwards [hu_bd, hu_slice] with s ⟨hs_df, hs_C2⟩ hs_besov
    have hu1s : MemLp (u s) 1 μT := (memTorusBesov_iff.1 hs_besov).1.mono_exponent hq1
    have hgrad_sm : IsSmoothTorus (torusSpatialGrad (periodicMollify ρ ε (u s))) :=
      (isSmoothTorus_periodicMollify hρ hε0 hu1s).spatialGrad
    have hgrad_2 := hgrad_sm.memLp 2
    let gn : ℝ := (eLpNorm (torusSpatialGrad (periodicMollify ρ ε (u s))) 2 μT).toReal
    have hgn_nn : 0 ≤ gn := ENNReal.toReal_nonneg
    have hsplit : gn ^ 2 = gn ^ e₁ * gn ^ e₂ := by
      rw [← Real.rpow_natCast gn 2,
        ← Real.rpow_add' hgn_nn (by dsimp only [e₁, e₂]; norm_num)]
      congr 1; dsimp only [e₁, e₂]; ring
    have h_l2_bd : gn ≤ C2_grad * ε ^ (-1 : ℝ) * Real.sqrt C2 := by
      have h_raw := hC2_grad hε0 one_le_two hs_df.memLp
      rw [← Real.rpow_neg_one ε] at h_raw
      have hle_u : (eLpNorm (u s) 2 μT).toReal ≤ Real.sqrt C2 := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [eLpNorm_two_sq_eq_int hs_df.memLp]; exact hs_C2
      have hm_top : (ENNReal.ofReal (C2_grad * ε ^ (-1 : ℝ)) * eLpNorm (u s) 2 μT) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs_df.memLp.eLpNorm_lt_top.ne
      have h1 := ENNReal.toReal_mono hm_top h_raw
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC2_grad0.le
        (Real.rpow_nonneg hε0.le _))] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hle_u
        (mul_nonneg hC2_grad0.le (Real.rpow_nonneg hε0.le _)))
    have h_bes_bd : gn ≤ Cq_grad * Cembed * ε ^ (β - 1) * torusBesovNorm q β (u s) := by
      have hle_2q := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2_le_q hgrad_2.aestronglyMeasurable
      rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by linarith), μT_univ,
        ENNReal.ofReal_rpow_of_pos (pow_pos Real.two_pi_pos 3)] at hle_2q
      have hbd_q := hCq_grad hε0 hq1 (by linarith : 0 ≤ β) hs_besov
      have hsem_le : besovSeminorm q β (u s) ≤ torusBesovNorm q β (u s) := by
        rw [torusBesovNorm_def]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (u s) q μT)]
      have hbd_enn : eLpNorm (torusSpatialGrad (periodicMollify ρ ε (u s))) 2 μT ≤
          ENNReal.ofReal (Cq_grad * Cembed * ε ^ (β - 1) * torusBesovNorm q β (u s)) := by
        refine hle_2q.trans ?_
        have h1 : Cq_grad * besovSeminorm q β (u s) * ε ^ (β - 1) ≤
            Cq_grad * ε ^ (β - 1) * torusBesovNorm q β (u s) := by
          calc Cq_grad * besovSeminorm q β (u s) * ε ^ (β - 1)
              = Cq_grad * ε ^ (β - 1) * besovSeminorm q β (u s) := by ring
            _ ≤ Cq_grad * ε ^ (β - 1) * torusBesovNorm q β (u s) :=
              mul_le_mul_of_nonneg_left hsem_le
                (mul_nonneg hCq_grad0.le (Real.rpow_nonneg hε0.le _))
        have hCembed_eq : μT.real Set.univ ^ (1 / 2 - 1 / qR) =
            ((2 * Real.pi) ^ 3) ^ (1 / 2 - 1 / qR) := by rw [μT_real_univ]
        rw [show Cq_grad * Cembed * ε ^ (β - 1) * torusBesovNorm q β (u s) =
            (Cq_grad * ε ^ (β - 1) * torusBesovNorm q β (u s)) * Cembed by ring,
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCq_grad0.le (Real.rpow_nonneg hε0.le _))
            (torusBesovNorm_nonneg q β (u s)))]
        refine mul_le_mul ?_ (ENNReal.ofReal_le_ofReal (le_of_eq hCembed_eq.symm)) bot_le bot_le
        exact hbd_q.trans (ENNReal.ofReal_le_ofReal h1)
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd_enn
      rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg hCq_grad0.le hCembed0.le)
        (Real.rpow_nonneg hε0.le _)) (torusBesovNorm_nonneg q β (u s)))] at h1
    have hf1 : gn ^ e₁ ≤ (C2_grad * ε ^ (-1 : ℝ) * Real.sqrt C2) ^ e₁ :=
      Real.rpow_le_rpow hgn_nn h_l2_bd he1_nn
    have hf2 : gn ^ e₂ ≤ (Cq_grad * Cembed * ε ^ (β - 1) * torusBesovNorm q β (u s)) ^ e₂ :=
      Real.rpow_le_rpow hgn_nn h_bes_bd he2_pos.le
    rw [← eLpNorm_two_sq_eq_int hgrad_2]
    calc gn ^ 2 = gn ^ e₁ * gn ^ e₂ := hsplit
      _ ≤ (C2_grad * ε ^ (-1 : ℝ) * Real.sqrt C2) ^ e₁ *
            (Cq_grad * Cembed * ε ^ (β - 1) * torusBesovNorm q β (u s)) ^ e₂ :=
          mul_le_mul hf1 hf2 (Real.rpow_nonneg hgn_nn _) (Real.rpow_nonneg (by positivity) _)
      _ = C_sp * ((ε ^ (-1 : ℝ)) ^ e₁ * (ε ^ (β - 1)) ^ e₂) * (Real.sqrt C2) ^ e₁ *
            torusBesovNorm q β (u s) ^ e₂ := by
          dsimp only [C_sp]
          rw [Real.mul_rpow (mul_nonneg hC2_grad0.le (Real.rpow_nonneg hε0.le _))
              (Real.sqrt_nonneg C2),
            Real.mul_rpow hC2_grad0.le (Real.rpow_nonneg hε0.le _),
            Real.mul_rpow (mul_nonneg (mul_nonneg hCq_grad0.le hCembed0.le)
              (Real.rpow_nonneg hε0.le _)) (torusBesovNorm_nonneg q β (u s)),
            Real.mul_rpow (mul_nonneg hCq_grad0.le hCembed0.le) (Real.rpow_nonneg hε0.le _)]
          ring
      _ = C_sp * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁ * torusBesovNorm q β (u s) ^ e₂ := by
          rw [← Real.rpow_mul hε0.le, ← Real.rpow_mul hε0.le, ← Real.rpow_add hε0,
            show (-1 : ℝ) * e₁ + (β - 1) * e₂ = -1 by
              dsimp only [e₁, e₂]; field_simp [hβ0.ne']; ring]
  have hdiss_int : IntegrableOn
      (fun s ↦ ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT)
      (Set.Ioo 0 T) volume := by
    refine (hbn_int.const_mul (C_sp * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁)).mono' hdiss_meas ?_
    filter_upwards [hdiss_pw] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hs.trans_eq (by ring)
  have hint_le : ∫ s in Set.Ioo 0 T,
      ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT ≤
      C_sp * C_time * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁ *
        spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β u ^ e₂ := by
    calc ∫ s in Set.Ioo 0 T, ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT
        ≤ ∫ s in Set.Ioo 0 T,
            C_sp * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁ * torusBesovNorm q β (u s) ^ e₂ := by
          refine setIntegral_mono_ae_restrict hdiss_int
            (hbn_int.const_mul (C_sp * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁)) ?_
          filter_upwards [hdiss_pw] with s hs; exact hs.trans_eq (by ring)
      _ = C_sp * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁ *
            ∫ s in Set.Ioo 0 T, torusBesovNorm q β (u s) ^ e₂ := integral_const_mul _ _
      _ ≤ C_sp * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁ *
            (C_time * spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β u ^ e₂) :=
          mul_le_mul_of_nonneg_left hbn_bd
            (mul_nonneg (mul_nonneg hC_sp0.le (Real.rpow_nonneg hε0.le _))
              (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      _ = C_sp * C_time * ε ^ (-1 : ℝ) * (Real.sqrt C2) ^ e₁ *
            spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β u ^ e₂ := by ring
  exact (mul_le_mul_of_nonneg_left hint_le hν.le).trans_eq (by ring)

/-! ### 3. Balanced Energy-Discrepancy Rates (`main.tex:846–889`) -/

private lemma lerayHopf_bounded_l2_of_energy_ineq {T ν C0 : ℝ} (hν : 0 ≤ ν)
    {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3} (hv : IsLerayHopfWeakSolution T ν v₀ v)
    (hv₀_le : ∫ z, ‖v₀ z‖ ^ 2 ∂μT ≤ C0) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (v s) ∧ ∫ z, ‖v s z‖ ^ 2 ∂μT ≤ C0 := by
  obtain ⟨_, _, _, ⟨G, _, _, _, _, h_en⟩, _⟩ := isLerayHopfWeakSolution_iff.1 hv
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  obtain ⟨hs_df, hs_in⟩ := h_en s (Set.Ioo_subset_Icc_self hs)
  have hν_nn : 0 ≤ ν * ∫ τ in Set.Ioo 0 s, ∫ z, ‖G τ z‖ ^ 2 ∂μT :=
    mul_nonneg hν (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨hs_df, by linarith⟩

private lemma integrableOn_grad_mollify_norm_sq_of_l2 {T : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {u : ℝ → Torus3 → Vec3}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    {C0 : ℝ} (hu_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (u s) ∧ ∫ z, ‖u s z‖ ^ 2 ∂μT ≤ C0) :
    IntegrableOn
      (fun s ↦ ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT)
      (Set.Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨C2_grad, hCg0, hCg⟩ := exists_const_torusSpatialGrad_periodicMollify_le hρ
  have hm := aestronglyMeasurable_grad_mollify_norm_sq hρ hε0 hε1 hu_meas
    (hu_bd.mono fun _ h ↦ h.1.memLp.mono_exponent one_le_two)
  refine (integrable_const ((C2_grad * ε⁻¹) ^ 2 * max C0 0)).mono' hm ?_
  filter_upwards [hu_bd] with s ⟨hs_df, hs_bd⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hgrad_2 := (isSmoothTorus_periodicMollify hρ hε0
    (hs_df.memLp.mono_exponent one_le_two)).spatialGrad.memLp 2
  have hraw := hCg hε0 one_le_two hs_df.memLp
  have hm_top : (ENNReal.ofReal (C2_grad * ε⁻¹) * eLpNorm (u s) 2 μT) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs_df.memLp.eLpNorm_lt_top.ne
  have hr := ENNReal.toReal_mono hm_top hraw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hCg0.le (inv_nonneg.2 hε0.le))] at hr
  rw [← eLpNorm_two_sq_eq_int hgrad_2]
  calc (eLpNorm (torusSpatialGrad (periodicMollify ρ ε (u s))) 2 μT).toReal ^ 2
      ≤ ((C2_grad * ε⁻¹) * (eLpNorm (u s) 2 μT).toReal) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
    _ = (C2_grad * ε⁻¹) ^ 2 * ∫ z, ‖u s z‖ ^ 2 ∂μT := by
        rw [mul_pow, eLpNorm_two_sq_eq_int hs_df.memLp]
    _ ≤ (C2_grad * ε⁻¹) ^ 2 * max C0 0 :=
        mul_le_mul_of_nonneg_left (hs_bd.trans (le_max_left _ _)) (sq_nonneg _)

/-- Balanced mollified energy discrepancy rate for Leray–Hopf weak solutions (`β ≤ 1/2`):
choosing $\varepsilon = \nu^{\alpha / (\alpha + \beta - 2\alpha\beta)}$ yields discrepancy
$O(\nu^{(\beta - \alpha)/(\alpha - 2\alpha\beta + \beta)})$ uniformly on $[0, T]$. -/
theorem lerayHopf_mollified_energy_discrepancy_rate_low {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {α β C0 B : ℝ} (hα13 : 1 / 3 < α) (hαβ : α < β)
    (hβ_half : β ≤ 1 / 2) (_hC0 : 0 ≤ C0) (_hB : 0 ≤ B) :
    ∃ C > 0, ∀ {ν : ℝ}, ν ∈ Set.Ioc (0 : ℝ) 1 → ∀ {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3},
      IsLerayHopfWeakSolution T ν v₀ v →
      (∫ z, ‖v₀ z‖ ^ 2 ∂μT ≤ C0) →
      MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β v →
      spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β v ≤ B →
      let ε : ℝ := ν ^ (α / (α + β - 2 * α * β))
      ∃ hε0 : 0 < ε, ∃ hε1 : ε ≤ 1, ∃ W : ℝ → divFreeHSubmodule,
        ContinuousOn W (Set.Icc 0 T) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          ∃ ht : MemDivFreeH (v t), W t = mollifiedDivFreeH hρ hε0 hε1 ht) ∧
        ∀ t ∈ Set.Icc 0 T,
          |(1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT| ≤
            C * ν ^ ((β - α) / (α - 2 * α * β + β)) := by
  have hα_half : α ≤ 1 / 2 := hαβ.le.trans hβ_half
  have hβ1 : β < 1 := by linarith
  have hden_pos : 0 < α + β - 2 * α * β := by
    have : α + β - 2 * α * β = α * (1 - β) + β * (1 - α) := by ring
    rw [this]; nlinarith [show (0 : ℝ) < α by linarith, show (0 : ℝ) < β by linarith]
  obtain ⟨C_comm, hCc0, hCc⟩ := exists_const_abs_spaceTime_commutator_le hT hρ hα13 hαβ hβ1 C0
  obtain ⟨C_diss, hCd0, hCd⟩ :=
    mollified_dissipation_le_of_besov_le_half hT hρ hα13 hα_half hαβ hβ1
  let Ctot : ℝ := C_comm * B ^ (1 / α) + C_diss * B ^ 2
  refine ⟨max Ctot 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {ν} hν {v₀ v} hv hv₀_le
      hv_bes hv_norm ↦ ?_⟩
  let ε : ℝ := ν ^ (α / (α + β - 2 * α * β))
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hν.1 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one hν.1.le hν.2 (div_pos (by linarith) hden_pos).le
  refine ⟨hε0, hε1, ?_⟩
  obtain ⟨W, hW_cont, -, hW_ae, hW_en⟩ := exists_continuous_mollified_lerayHopf_rep hT hρ hε0 hε1 hv
  refine ⟨W, hW_cont, ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hW_ae] with s ⟨hs_df, hws⟩; exact ⟨hs_df, hws⟩
  · have hv_bd := lerayHopf_bounded_l2_of_energy_ineq hν.1.le hv hv₀_le
    have hv_meas := (isLerayHopfWeakSolution_iff.1 hv).2.1
    have hd_int := integrableOn_grad_mollify_norm_sq_of_l2 hρ hε0 hε1 hv_meas hv_bd
    have hcomm := hCc hε0 hε1 hv_bd hv_bes ht
    have hdiss := hCd hν.1 hε0 hε1 hv_bes
    have hd_sub : ∫ s in Set.Ioo 0 t,
          ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT ≤
        ∫ s in Set.Ioo 0 T,
          ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT :=
      setIntegral_mono_set hd_int (Eventually.of_forall fun _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _) (Set.Ioo_subset_Ioo_right ht.2).eventuallySubset
    have hd_nn : 0 ≤ ν * ∫ s in Set.Ioo 0 t,
        ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT :=
      mul_nonneg hν.1.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)
    have he1 : ε ^ ((β - α) / α) = ν ^ ((β - α) / (α - 2 * α * β + β)) := by
      dsimp only [ε]; rw [← Real.rpow_mul hν.1.le]
      congr 1; field_simp [show α ≠ 0 by linarith, hden_pos.ne']; ring
    have he2 : ν * ε ^ (2 * (β - 1)) = ν ^ ((β - α) / (α - 2 * α * β + β)) := by
      dsimp only [ε]
      let d : ℝ := α + β - 2 * α * β
      have hd : d ≠ 0 := hden_pos.ne'
      have h_exp : 1 + (α / d) * (2 * (β - 1)) = (β - α) / d := by field_simp; ring
      conv_lhs => lhs; rw [← Real.rpow_one ν]
      rw [← Real.rpow_mul hν.1.le, ← Real.rpow_add hν.1,
        show α - 2 * α * β + β = d by ring]
      exact congrArg (ν ^ ·) h_exp
    have hbv_nn : 0 ≤ spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
        (ENNReal.ofReal (2 / (1 - α))) β v := by
      rw [spaceTimeBesovNorm_def]; exact ENNReal.toReal_nonneg
    have hpow1 : spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
        (ENNReal.ofReal (2 / (1 - α))) β v ^ (1 / α) ≤ B ^ (1 / α) :=
      Real.rpow_le_rpow hbv_nn hv_norm (div_pos zero_lt_one (by linarith)).le
    have hpow2 : spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
        (ENNReal.ofReal (2 / (1 - α))) β v ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ hbv_nn hv_norm 2
    have hbal := hW_en t ht
    have hdiff_eq :
        (1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT =
        (∫ s in Set.Ioo 0 t,
          (∫ z, ⟪cetRemainder ρ ε (v s) z, torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
            ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                (v s z - periodicMollify ρ ε (v s) z),
              torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)) -
        ν * ∫ s in Set.Ioo 0 t, ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT := by
      linarith
    rw [hdiff_eq]
    calc |((∫ s in Set.Ioo 0 t, _) - ν * ∫ s in Set.Ioo 0 t, _)|
        ≤ |∫ s in Set.Ioo 0 t, _| +
            |ν * ∫ s in Set.Ioo 0 t,
              ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT| := abs_sub _ _
      _ ≤ C_comm * ε ^ ((β - α) / α) * B ^ (1 / α) +
            C_diss * (ν * ε ^ (2 * (β - 1))) * B ^ 2 := by
          rw [abs_of_nonneg hd_nn]
          refine add_le_add (hcomm.trans (mul_le_mul_of_nonneg_left hpow1
              (mul_nonneg hCc0.le (Real.rpow_nonneg hε0.le _)))) ?_
          refine ((mul_le_mul_of_nonneg_left hd_sub hν.1.le).trans hdiss).trans ?_
          rw [mul_assoc C_diss ν _]
          exact mul_le_mul_of_nonneg_left hpow2
            (mul_nonneg hCd0.le (mul_nonneg hν.1.le (Real.rpow_nonneg hε0.le _)))
      _ = Ctot * ν ^ ((β - α) / (α - 2 * α * β + β)) := by
          rw [he1, he2]; dsimp only [Ctot]; ring
      _ ≤ max Ctot 1 * ν ^ ((β - α) / (α - 2 * α * β + β)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hν.1.le _)

/-- Balanced mollified energy discrepancy rate for Leray–Hopf weak solutions (`1/2 < β < 1`):
choosing $\varepsilon = \nu^{\alpha / \beta}$ yields discrepancy $O(\nu^{(\beta - \alpha)/\beta})$
uniformly on $[0, T]$. -/
theorem lerayHopf_mollified_energy_discrepancy_rate_high {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {α β C0 B : ℝ} (hα13 : 1 / 3 < α) (hαβ : α < β)
    (hβ_half : 1 / 2 < β) (hβ1 : β < 1) (hC0 : 0 ≤ C0) (_hB : 0 ≤ B) :
    ∃ C > 0, ∀ {ν : ℝ}, ν ∈ Set.Ioc (0 : ℝ) 1 → ∀ {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3},
      IsLerayHopfWeakSolution T ν v₀ v →
      (∫ z, ‖v₀ z‖ ^ 2 ∂μT ≤ C0) →
      MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β v →
      spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β v ≤ B →
      let ε : ℝ := ν ^ (α / β)
      ∃ hε0 : 0 < ε, ∃ hε1 : ε ≤ 1, ∃ W : ℝ → divFreeHSubmodule,
        ContinuousOn W (Set.Icc 0 T) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          ∃ ht : MemDivFreeH (v t), W t = mollifiedDivFreeH hρ hε0 hε1 ht) ∧
        ∀ t ∈ Set.Icc 0 T,
          |(1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT| ≤
            C * ν ^ ((β - α) / β) := by
  obtain ⟨C_comm, hCc0, hCc⟩ := exists_const_abs_spaceTime_commutator_le hT hρ hα13 hαβ hβ1 C0
  obtain ⟨C_diss, hCd0, hCd⟩ :=
    mollified_dissipation_le_of_besov_half_lt hT hρ hα13 hαβ hβ_half.le hβ1 C0 hC0
  let Ctot : ℝ := C_comm * B ^ (1 / α) + C_diss * (Real.sqrt C0) ^ (2 - 1 / β) * B ^ (1 / β)
  refine ⟨max Ctot 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {ν} hν {v₀ v} hv hv₀_le
      hv_bes hv_norm ↦ ?_⟩
  let ε : ℝ := ν ^ (α / β)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hν.1 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one hν.1.le hν.2 (div_pos (by linarith) (by linarith)).le
  refine ⟨hε0, hε1, ?_⟩
  obtain ⟨W, hW_cont, -, hW_ae, hW_en⟩ := exists_continuous_mollified_lerayHopf_rep hT hρ hε0 hε1 hv
  refine ⟨W, hW_cont, ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hW_ae] with s ⟨hs_df, hws⟩; exact ⟨hs_df, hws⟩
  · have hv_bd := lerayHopf_bounded_l2_of_energy_ineq hν.1.le hv hv₀_le
    have hv_meas := (isLerayHopfWeakSolution_iff.1 hv).2.1
    have hd_int := integrableOn_grad_mollify_norm_sq_of_l2 hρ hε0 hε1 hv_meas hv_bd
    have hcomm := hCc hε0 hε1 hv_bd hv_bes ht
    have hdiss := hCd hν.1 hε0 hε1 hv_bd hv_bes
    have hd_sub : ∫ s in Set.Ioo 0 t,
          ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT ≤
        ∫ s in Set.Ioo 0 T,
          ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT :=
      setIntegral_mono_set hd_int (Eventually.of_forall fun _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _) (Set.Ioo_subset_Ioo_right ht.2).eventuallySubset
    have hd_nn : 0 ≤ ν * ∫ s in Set.Ioo 0 t,
        ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT :=
      mul_nonneg hν.1.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)
    have he1 : ε ^ ((β - α) / α) = ν ^ ((β - α) / β) := by
      dsimp only [ε]; rw [← Real.rpow_mul hν.1.le]
      congr 1; field_simp [show α ≠ 0 by linarith, show β ≠ 0 by linarith]
    have he2 : ν * ε ^ (-1 : ℝ) = ν ^ ((β - α) / β) := by
      dsimp only [ε]
      conv_lhs => lhs; rw [← Real.rpow_one ν]
      rw [← Real.rpow_mul hν.1.le, ← Real.rpow_add hν.1]
      congr 1; field_simp [show β ≠ 0 by linarith]; ring
    have hbv_nn : 0 ≤ spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
        (ENNReal.ofReal (2 / (1 - α))) β v := by
      rw [spaceTimeBesovNorm_def]; exact ENNReal.toReal_nonneg
    have hpow1 : spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
        (ENNReal.ofReal (2 / (1 - α))) β v ^ (1 / α) ≤ B ^ (1 / α) :=
      Real.rpow_le_rpow hbv_nn hv_norm (div_pos zero_lt_one (by linarith)).le
    have hpow2 : spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
        (ENNReal.ofReal (2 / (1 - α))) β v ^ (1 / β) ≤ B ^ (1 / β) :=
      Real.rpow_le_rpow hbv_nn hv_norm (div_pos zero_lt_one (by linarith)).le
    have hbal := hW_en t ht
    have hdiff_eq :
        (1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT =
        (∫ s in Set.Ioo 0 t,
          (∫ z, ⟪cetRemainder ρ ε (v s) z, torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
            ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                (v s z - periodicMollify ρ ε (v s) z),
              torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)) -
        ν * ∫ s in Set.Ioo 0 t, ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT := by
      linarith
    rw [hdiff_eq]
    calc |((∫ s in Set.Ioo 0 t, _) - ν * ∫ s in Set.Ioo 0 t, _)|
        ≤ |∫ s in Set.Ioo 0 t, _| +
            |ν * ∫ s in Set.Ioo 0 t,
              ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT| := abs_sub _ _
      _ ≤ C_comm * ε ^ ((β - α) / α) * B ^ (1 / α) +
            C_diss * (ν * ε ^ (-1 : ℝ)) * (Real.sqrt C0) ^ (2 - 1 / β) * B ^ (1 / β) := by
          rw [abs_of_nonneg hd_nn]
          refine add_le_add (hcomm.trans (mul_le_mul_of_nonneg_left hpow1
              (mul_nonneg hCc0.le (Real.rpow_nonneg hε0.le _)))) ?_
          refine ((mul_le_mul_of_nonneg_left hd_sub hν.1.le).trans hdiss).trans ?_
          rw [mul_assoc C_diss ν _, mul_assoc C_diss (ν * ε ^ (-1 : ℝ)) _]
          exact (mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hCd0.le
            (mul_nonneg (mul_nonneg hν.1.le (Real.rpow_nonneg hε0.le _))
              (Real.rpow_nonneg (Real.sqrt_nonneg _) _)))).trans_eq (by ring)
      _ = Ctot * ν ^ ((β - α) / β) := by rw [he1, he2]; dsimp only [Ctot]; ring
      _ ≤ max Ctot 1 * ν ^ ((β - α) / β) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hν.1.le _)

end Papers.arxiv_2307_04410

end

