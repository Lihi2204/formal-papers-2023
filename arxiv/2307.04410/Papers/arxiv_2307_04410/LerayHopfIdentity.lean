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

public import Papers.arxiv_2307_04410.EnergyIdentity

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mollified Leray–Hopf Energy-Dissipation Identity

Constructs continuous-in-time mollified trajectories in $H$ for Leray–Hopf weak solutions of
the 3D Navier–Stokes equations and establishes the mollified energy-dissipation identity on
`[0, T]` and almost everywhere on `(0, T)`.

## Source correspondence

* Section 4 (`main.tex`, lines 726, 810–889):
  * Mollified Leray–Hopf energy-dissipation balance:
    `exists_continuous_mollified_lerayHopf_rep`, `lerayHopf_mollified_energy_identity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-- Continuous-in-time mollified Leray–Hopf Navier–Stokes trajectory in $H$ satisfying the
mollified energy-dissipation balance for every $t \in [0, T]$. -/
theorem exists_continuous_mollified_lerayHopf_rep {T ν : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3} (hv : IsLerayHopfWeakSolution T ν v₀ v) :
    ∃ W : ℝ → divFreeHSubmodule,
      ContinuousOn W (Set.Icc 0 T) ∧
      W 0 = mollifiedDivFreeH hρ hε0 hε1 (isLerayHopfWeakSolution_iff.1 hv).1 ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∃ ht : MemDivFreeH (v t), W t = mollifiedDivFreeH hρ hε0 hε1 ht) ∧
      (∀ t ∈ Set.Icc 0 T,
        (1 / 2 : ℝ) * ‖W t‖ ^ 2 +
            ν * (∫ s in Set.Ioo 0 t,
              ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT) -
            (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT =
          ∫ s in Set.Ioo 0 t,
            (∫ z, ⟪cetRemainder ρ ε (v s) z,
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
              ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                  (v s z - periodicMollify ρ ε (v s) z),
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)) := by
  obtain ⟨hv₀, hv_meas, ⟨C, hv_bd⟩, ⟨G, hG_meas, hG_mem, hG_int, hG_weak, _⟩, _⟩ :=
    isLerayHopfWeakSolution_iff.1 hv
  let A : ℝ → Torus3 → Mat3 := fun t z ↦ outerVec3 (v t z) (v t z) - ν • G t z
  have hA_meas : AEStronglyMeasurable (Function.uncurry A)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) :=
    (continuous_outerVec3.comp_aestronglyMeasurable (hv_meas.prodMk hv_meas)).sub
      (hG_meas.const_smul ν)
  have hA_mem : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (A t) 1 μT := by
    filter_upwards [hv_bd, hG_mem] with t ⟨ht_df, _⟩ ⟨_, hG2⟩
    exact (memLp_outerVec3_self ht_df.memLp).sub ((hG2.mono_exponent one_le_two).const_smul ν)
  have hA_int : IntegrableOn (fun t ↦ ∫ z, ‖A t z‖ ∂μT) (Set.Ioo 0 T) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hdom : IntegrableOn (fun t ↦ max C 0 + |ν| * (μT.real Set.univ + ∫ z, ‖G t z‖ ^ 2 ∂μT))
        (Set.Ioo 0 T) volume :=
      (integrable_const _).add ((integrable_const _).add hG_int |>.const_mul |ν|)
    refine hdom.mono' hA_meas.norm.integral_prod_right' ?_
    filter_upwards [hv_bd, hG_mem] with t ⟨ht_df, hbd⟩ ⟨_, hG2⟩
    have hnn : 0 ≤ ∫ z, ‖A t z‖ ∂μT := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hi1 : Integrable (fun z ↦ ‖v t z‖ ^ 2) μT := by
      simpa only [norm_outerVec3, sq] using
        ((memLp_outerVec3_self ht_df.memLp).integrable le_rfl).norm
    have hi2 : Integrable (fun z ↦ |ν| * (1 + ‖G t z‖ ^ 2)) μT :=
      ((integrable_const (1 : ℝ)).add (hG2.integrable_norm_pow two_ne_zero)).const_mul |ν|
    calc ∫ z, ‖A t z‖ ∂μT
        ≤ ∫ z, (‖v t z‖ ^ 2 + |ν| * (1 + ‖G t z‖ ^ 2)) ∂μT := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hi1.add hi2) (Eventually.of_forall fun z ↦ ?_)
          dsimp only [A]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_outerVec3, sq, norm_smul, Real.norm_eq_abs]
          gcongr
          nlinarith [sq_nonneg (‖G t z‖ - 1), norm_nonneg (G t z)]
      _ = (∫ z, ‖v t z‖ ^ 2 ∂μT) + |ν| * (μT.real Set.univ + ∫ z, ‖G t z‖ ^ 2 ∂μT) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_add (integrable_const _)
            (hG2.integrable_norm_pow two_ne_zero), integral_const, smul_eq_mul, mul_one]
      _ ≤ max C 0 + |ν| * (μT.real Set.univ + ∫ z, ‖G t z‖ ^ 2 ∂μT) :=
          add_le_add (hbd.trans (le_max_left _ _))
            (mul_le_mul_of_nonneg_left (add_le_add_left le_rfl _) (abs_nonneg _))
  have hweak : ∀ φ : ℝ → Torus3 → Vec3, IsTestFieldT T φ →
      ∫ t in Set.Ioo 0 T, ∫ z,
        (⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
          ⟪A t z, torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
        - ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT := by
    intro φ hφ
    have hpw (t : ℝ) (z : Torus3) :
        ⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ + ⟪A t z, torusSpatialGrad (φ t) z⟫_ℝ =
          ⟪v t z, deriv (fun s ↦ φ s z) t⟫_ℝ - ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ +
            ⟪outerVec3 (v t z) (v t z), torusSpatialGrad (φ t) z⟫_ℝ := by
      dsimp only [A]; rw [inner_sub_left, inner_smul_left]; simp; ring
    simp_rw [hpw]
    exact hG_weak φ hφ
  obtain ⟨W, _, _, hW_cont, hW0, _, hW_ae, _, hW_en⟩ :=
    exists_continuous_mollified_pde_rep hT hρ hε0 hε1 hv₀ hv_meas ⟨C, hv_bd⟩
      hA_meas hA_mem hA_int hweak
  refine ⟨W, hW_cont, hW0, hW_ae, fun t ht ↦ ?_⟩
  have h_en := hW_en t ht
  have hsplit : ∫ s in Set.Ioo 0 t,
      ∫ z, ⟪periodicMollify ρ ε (A s) z, torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT =
      (∫ s in Set.Ioo 0 t,
        (∫ z, ⟪cetRemainder ρ ε (v s) z,
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
              (v s z - periodicMollify ρ ε (v s) z),
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)) -
      ν * ∫ s in Set.Ioo 0 t,
        ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT := by
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
      (hv_bd.and hG_mem)
    have hint_diss : IntegrableOn (fun s ↦
        ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT) (Set.Ioo 0 t) volume := by
      have hsub := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) hG_mem
      have hmeas : AEStronglyMeasurable (fun s ↦
          ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT)
          (volume.restrict (Set.Ioo 0 t)) := by
        have hG_eq : (fun s ↦ ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT)
            =ᵐ[volume.restrict (Set.Ioo 0 t)]
            fun s ↦ ∫ z, ‖periodicMollify ρ ε (G s) z‖ ^ 2 ∂μT := by
          filter_upwards [hsub] with s ⟨hG_wg, _⟩
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by
            dsimp only
            rw [torusSpatialGrad_periodicMollify_eq_periodicMollify hρ hε0 hε1 hG_wg z])
        refine AEStronglyMeasurable.congr ?_ hG_eq.symm
        let K := periodizedKernel ρ ε
        have hK := (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous
        have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun s z ↦
            ‖∫ w : Torus3, K (z - w) • G s w ∂μT‖ ^ 2)
            ((volume.restrict (Set.Ioo 0 t)).prod μT) := by
          have hconv : AEStronglyMeasurable (Function.uncurry fun (p : ℝ × Torus3) (w : Torus3) ↦
              K (p.2 - w) • G p.1 w) (((volume.restrict (Set.Ioo 0 t)).prod μT).prod μT) := by
            have hK3 : AEStronglyMeasurable (fun q : (ℝ × Torus3) × Torus3 ↦ K (q.1.2 - q.2))
                (((volume.restrict (Set.Ioo 0 t)).prod μT).prod μT) :=
              (hK.comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable
            have hG_sub : AEStronglyMeasurable (Function.uncurry G)
                ((volume.restrict (Set.Ioo 0 t)).prod μT) :=
              hG_meas.mono_measure (Measure.prod_mono
                (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
            have hqmp : QuasiMeasurePreserving
                (fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.2))
                (((volume.restrict (Set.Ioo 0 t)).prod μT).prod μT)
                ((volume.restrict (Set.Ioo 0 t)).prod μT) := by
              have hm : Measurable (fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.2)) :=
                measurable_fst.fst.prodMk measurable_snd
              refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
              rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm)]
              have hpre (p : ℝ × Torus3) :
                  μT (Prod.mk p ⁻¹' ((fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.2)) ⁻¹' s)) =
                    μT (Prod.mk p.1 ⁻¹' s) := rfl
              simp_rw [hpre]
              rw [Measure.prod_apply hs] at hμs
              have hae1 : (fun r : ℝ ↦ μT (Prod.mk r ⁻¹' s))
                  =ᵐ[volume.restrict (Set.Ioo 0 t)] 0 :=
                (lintegral_eq_zero_iff'
                  (measurable_measure_prodMk_left hs).aemeasurable).1 hμs
              have hae2 : (fun p : ℝ × Torus3 ↦ μT (Prod.mk p.1 ⁻¹' s))
                  =ᵐ[(volume.restrict (Set.Ioo 0 t)).prod μT] 0 :=
                Measure.quasiMeasurePreserving_fst.ae hae1
              exact (lintegral_congr_ae hae2).trans lintegral_zero
            have hG3 : AEStronglyMeasurable (fun q : (ℝ × Torus3) × Torus3 ↦ G q.1.1 q.2)
                (((volume.restrict (Set.Ioo 0 t)).prod μT).prod μT) :=
              hG_sub.comp_quasiMeasurePreserving hqmp
            exact hK3.smul hG3
          exact hconv.integral_prod_right'.norm.pow 2
        have hcongr_prod : (fun s ↦ ∫ z, ‖periodicMollify ρ ε (G s) z‖ ^ 2 ∂μT)
            =ᵐ[volume.restrict (Set.Ioo 0 t)]
            fun s ↦ ∫ z, ‖∫ w : Torus3, K (z - w) • G s w ∂μT‖ ^ 2 ∂μT := by
          filter_upwards [hsub] with s ⟨_, _⟩
          exact integral_congr_ae (Eventually.of_forall fun z ↦ by
            dsimp only; rw [periodicMollify_eq_torusIntegral_sub hρ hε0 hε1 (G s) z])
        exact hmeas_prod.integral_prod_right'.congr hcongr_prod.symm
      refine (hG_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)).mono' hmeas ?_
      filter_upwards [hsub] with s ⟨hG_wg, hG2⟩
      have hnn : 0 ≤ ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT :=
        integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have h_eq : ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT =
          ∫ z, ‖periodicMollify ρ ε (G s) z‖ ^ 2 ∂μT :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only
          rw [torusSpatialGrad_periodicMollify_eq_periodicMollify hρ hε0 hε1 hG_wg z])
      rw [h_eq]
      have hm2 := (isSmoothTorus_periodicMollify hρ hε0 (hG2.mono_exponent one_le_two)).memLp 2
      have hnr : ‖hm2.toLp (periodicMollify ρ ε (G s))‖ ≤ ‖hG2.toLp (G s)‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hm2.coeFn_toLp,
          eLpNorm_congr_ae hG2.coeFn_toLp]
        exact ENNReal.toReal_mono hG2.eLpNorm_lt_top.ne
          (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hG2.aestronglyMeasurable)
      rw [← hm2.norm_toLp_sq, ← hG2.norm_toLp_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnr 2
    have hsplit_pw : (fun s ↦ ∫ z, ⟪periodicMollify ρ ε (A s) z,
          torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)
        =ᵐ[volume.restrict (Set.Ioo 0 t)]
        fun s ↦ (∫ z, ⟪cetRemainder ρ ε (v s) z,
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
              (v s z - periodicMollify ρ ε (v s) z),
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT) -
          ν * ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT := by
      filter_upwards [hsub_ae] with s ⟨⟨hs_df, _⟩, ⟨hG_wg, hG2⟩⟩
      have hvs_sm := (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 hs_df)).1
      have hgrad_sm := hvs_sm.spatialGrad
      have hA_eq (z : Torus3) : periodicMollify ρ ε (A s) z =
          periodicMollify ρ ε (fun w ↦ outerVec3 (v s w) (v s w)) z -
            ν • torusSpatialGrad (periodicMollify ρ ε (v s)) z := by
        have hm1 : MemLp (fun w ↦ outerVec3 (v s w) (v s w)) 1 μT :=
          memLp_outerVec3_self hs_df.memLp
        have hm2 : MemLp (fun w ↦ ν • G s w) 1 μT :=
          (hG2.mono_exponent one_le_two).const_smul ν
        change periodicMollify ρ ε (fun w ↦ outerVec3 (v s w) (v s w) - ν • G s w) z = _
        rw [periodicMollify_sub hρ hε0 hm1 hm2, periodicMollify_smul,
          ← torusSpatialGrad_periodicMollify_eq_periodicMollify hρ hε0 hε1 hG_wg z]
      have hi1 : Integrable (fun z ↦ ⟪periodicMollify ρ ε (fun w ↦ outerVec3 (v s w) (v s w)) z,
          torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ) μT :=
        ((isSmoothTorus_periodicMollify hρ hε0
          (memLp_outerVec3_self hs_df.memLp)).continuous.inner
          hgrad_sm.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hi2 : Integrable (fun z ↦ ν * ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2)
          μT :=
        ((continuous_const.mul (hgrad_sm.continuous.norm.pow 2))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hpw_z (z : Torus3) : ⟪periodicMollify ρ ε (A s) z,
          torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ =
          ⟪periodicMollify ρ ε (fun w ↦ outerVec3 (v s w) (v s w)) z,
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ -
            ν * ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 := by
        rw [hA_eq z, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
      simp_rw [hpw_z]
      rw [integral_sub hi1 hi2, integral_const_mul,
        integral_inner_periodicMollify_outerVec3_eq_commutator hρ hε0 hε1 hs_df]
    have hint_rhs : IntegrableOn (fun s ↦
        (∫ z, ⟪cetRemainder ρ ε (v s) z,
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
              (v s z - periodicMollify ρ ε (v s) z),
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT))
        (Set.Ioo 0 t) volume := by
      let B : ℝ → Torus3 → Mat3 := fun s z ↦ outerVec3 (v s z) (v s z)
      have hB_meas : AEStronglyMeasurable (Function.uncurry B)
          ((volume.restrict (Set.Ioo 0 T)).prod μT) :=
        continuous_outerVec3.comp_aestronglyMeasurable (hv_meas.prodMk hv_meas)
      have hB_mem : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (B s) 1 μT :=
        hv_bd.mono fun s ⟨hs_df, _⟩ ↦ memLp_outerVec3_self hs_df.memLp
      have hB_int : IntegrableOn (fun s ↦ ∫ z, ‖B s z‖ ∂μT) (Set.Ioo 0 T) volume := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
          isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
        refine (integrable_const (max C 0)).mono' hB_meas.norm.integral_prod_right' ?_
        filter_upwards [hv_bd] with s ⟨_, hbd⟩
        have hnn : 0 ≤ ∫ z, ‖B s z‖ ∂μT := integral_nonneg fun _ ↦ norm_nonneg _
        have h_eq : ∫ z, ‖B s z‖ ∂μT = ∫ z, ‖v s z‖ ^ 2 ∂μT := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only [B]; rw [norm_outerVec3, sq]
        rw [Real.norm_of_nonneg hnn, h_eq]; exact hbd.trans (le_max_left _ _)
      obtain ⟨W₀, hW₀_int, hW₀_eq⟩ := mollifiedFieldLp_spec hρ hε0 hε1 hv_meas ⟨C, hv_bd⟩
      obtain ⟨DB, hDB_int, _, hDB_moll⟩ :=
        mollifiedMatDivProj_spec hT hρ hε0 hε1 hB_meas hB_mem hB_int
      let M_w : ℝ := Real.sqrt (max C 0)
      have hsub_int : IntegrableOn (fun s ↦ ⟪DB s, W₀ s⟫_ℝ) (Set.Ioo 0 t) volume := by
        refine ((hDB_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)).norm.const_mul M_w).mono'
          (((hDB_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)).aestronglyMeasurable).inner
            ((hW₀_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)).aestronglyMeasurable)) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
          (hW₀_eq.and hv_bd)] with s ⟨⟨hs_df, hw₀⟩, ⟨_, hbd⟩⟩
        rw [Real.norm_eq_abs, mul_comm]
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine Real.le_sqrt_of_sq_le ?_
        rw [hw₀, norm_sq_mollifiedDivFreeH]
        have hv2 := hs_df.memLp
        have hm2 := (isSmoothDivFree_iff.1
          (isSmoothDivFree_periodicMollify hρ hε0 hε1 hs_df)).1.memLp 2
        have hnr : ‖hm2.toLp (periodicMollify ρ ε (v s))‖ ≤ ‖hv2.toLp (v s)‖ := by
          rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hm2.coeFn_toLp,
            eLpNorm_congr_ae hv2.coeFn_toLp]
          exact ENNReal.toReal_mono hv2.eLpNorm_lt_top.ne
            (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hv2.aestronglyMeasurable)
        have hsq : ∫ z, ‖periodicMollify ρ ε (v s) z‖ ^ 2 ∂μT ≤ ∫ z, ‖v s z‖ ^ 2 ∂μT := by
          rw [← hm2.norm_toLp_sq, ← hv2.norm_toLp_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hnr 2
        exact hsq.trans (hbd.trans (le_max_left _ _))
      refine hsub_int.congr ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
        (hW₀_eq.and hDB_moll)] with s ⟨⟨hs_df, hw₀⟩, hdm⟩
      rw [hw₀, hdm hs_df, integral_inner_periodicMollify_outerVec3_eq_commutator hρ hε0 hε1 hs_df]
    rw [integral_congr_ae hsplit_pw,
      integral_sub hint_rhs (hint_diss.const_mul ν), integral_const_mul]
  rw [hsplit] at h_en
  rw [add_sub_right_comm, h_en, sub_add_cancel]

/-- Almost-everywhere energy-dissipation balance for mollified Leray–Hopf Navier–Stokes
weak solutions on `(0, T)`. -/
theorem lerayHopf_mollified_energy_identity {T ν : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3} (hv : IsLerayHopfWeakSolution T ν v₀ v) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε (v t) z‖ ^ 2 ∂μT +
          ν * (∫ s in Set.Ioo 0 t,
            ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (v s)) z‖ ^ 2 ∂μT) -
          (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT =
        ∫ s in Set.Ioo 0 t,
          (∫ z, ⟪cetRemainder ρ ε (v s) z,
              torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
            ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                (v s z - periodicMollify ρ ε (v s) z),
              torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT) := by
  obtain ⟨W, _, _, hW_ae, hW_en⟩ :=
    exists_continuous_mollified_lerayHopf_rep hT hρ hε0 hε1 hv
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hW_ae] with t ht ⟨ht_df, hwt⟩
  have h1 := hW_en t (Set.Ioo_subset_Icc_self ht)
  rw [hwt, norm_sq_mollifiedDivFreeH] at h1
  exact h1

end Papers.arxiv_2307_04410

end
