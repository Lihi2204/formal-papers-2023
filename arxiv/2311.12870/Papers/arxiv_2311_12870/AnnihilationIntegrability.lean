module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v1),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.UnitShellUpperBounds
public import Papers.arxiv_2311_12870.OffLastFiberBounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Annihilation Integrability and Ball-Box Convergence on $V$

This module formalizes the global $L^2$ annihilation bound on $\hat 1_{T^\complement}\psi$,
unconditional almost-everywhere annihilation fiber integrability, and local ball-box $L^2$
annihilation and $R' \to \infty$ convergence on $V$ from Sections 7 and 8 of Mads J. Damgaard,
*Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v1`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 7 & Section 8 annihilation integrability and ball-box limits on $V$:
  `memLp_aMinusSector_projTComplSector_of_inDomainV`,
  `ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV`,
  `memLp_indicator_ballBox_aMinusSector_of_inDomainV`,
  `tendsto_cutoffAMinusLp_zero_projTComplSector`,
  `tendsto_projBoxSector_cutoffAMinusLp_ballBox_of_inDomainV`,
  `tendsto_inner_cutoffAMinusLp_ballBox_of_inDomainV`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

private theorem lintegral_mul_sq_le_loc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∫⁻ q, u q * v q ∂μ) ^ 2 ≤ (∫⁻ q, u q ^ 2 ∂μ) * ∫⁻ q, v q ^ 2 ∂μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h2 := ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hu hv)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h2
  simp only [Pi.mul_apply, one_div] at h2
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_one] at h2
  simp only [ENNReal.rpow_two] at h2
  exact h2

private theorem norm_sq_eq_integral_norm_sq_loc {n : ℕ} (f : SectorHilbert n) :
    ‖f‖ ^ 2 = ∫ x : ConfigSpace n, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

/-! ### 1. Global $L^2$ Annihilation on $\hat 1_{T^\complement}\psi$ and Fiber Integrability -/

private noncomputable def aMinusAbsSup (n : ℕ) (l : Fin (n + 1))
    (g : ConfigSpace (n + 1) → ℂ) (x : ConfigSpace n) : ℝ≥0∞ :=
  ∫⁻ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * g (insertCoord l q x.1, x.2 - q)‖ₑ

private theorem measurable_aMinusAbsSup {n : ℕ} (l : Fin (n + 1)) {g : ConfigSpace (n + 1) → ℂ}
    (hg : Measurable g) : Measurable (aMinusAbsSup n l g) := by
  have hm : Measurable (fun p : ConfigSpace n × Vec3 ↦
      ‖(((Real.sqrt ‖p.2‖)⁻¹ : ℝ) : ℂ) * g (insertCoord l p.2 p.1.1, p.1.2 - p.2)‖ₑ) := by
    have h1 : Measurable (fun p : ConfigSpace n × Vec3 ↦ (((Real.sqrt ‖p.2‖)⁻¹ : ℝ) : ℂ)) := by
      fun_prop
    have h2 : Measurable (fun p : ConfigSpace n × Vec3 ↦
        g (insertCoord l p.2 p.1.1, p.1.2 - p.2)) :=
      hg.comp (measurePreserving_insertCoord_sub l).measurable
    exact (h1.mul h2).eNorm
  exact hm.lintegral_prod_right'

private theorem tendsto_natCast_sq_ennreal : Tendsto (fun K : ℕ ↦ (K : ℝ≥0∞) ^ 2) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro M
  filter_upwards [eventually_ge_atTop (M + 1)] with K hK
  have h1 : (M : ℝ≥0∞) < (K : ℝ≥0∞) := by exact_mod_cast (by omega : M < K)
  have h2 : (K : ℝ≥0∞) ≤ (K : ℝ≥0∞) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right zero_le (by exact_mod_cast (by omega : 1 ≤ K))
  exact h1.trans_le h2

private theorem lintegral_aMinusAbsSup_sq_le_of_inDomainV {ψ : FockHilbert} (hψ : inDomainV ψ)
    (n : ℕ) (l : Fin (n + 1)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ g₀ : ConfigSpace (n + 1) → ℂ, Measurable g₀ ∧
      (projTComplSector (n + 1) (ψ (n + 1)) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume] g₀ ∧
      (∫⁻ x : ConfigSpace n, aMinusAbsSup n l g₀ x ^ 2) ≤ B := by
  let T'ψ := projTComplSector (n + 1) (ψ (n + 1))
  let g₀ : ConfigSpace (n + 1) → ℂ := (Lp.aestronglyMeasurable T'ψ).mk T'ψ
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable T'ψ).stronglyMeasurable_mk.measurable
  have hg₀_ae : (T'ψ : ConfigSpace (n + 1) → ℂ) =ᵐ[volume] g₀ :=
    (Lp.aestronglyMeasurable T'ψ).ae_eq_mk
  obtain ⟨C, hC_nn, hC⟩ := exists_shellPiece_decay_of_inDomainV (Nat.succ_pos n) hψ
  let M_real : ℝ := Real.sqrt (2 * Real.pi * C) * constC4
  let B := ENNReal.ofReal (M_real ^ 2)
  let eShear : ConfigSpace n × Vec3 ≃ᵐ ConfigSpace (n + 1) :=
    { toFun := fun yq ↦ (insertCoord l yq.2 yq.1.1, yq.1.2 - yq.2)
      invFun := fun y ↦ ((removeCoord l y.1, y.2 + y.1 l), y.1 l)
      left_inv := fun ⟨⟨k, p⟩, q⟩ ↦ by simp
      right_inv := fun ⟨k, p⟩ ↦ by simp
      measurable_toFun := (measurePreserving_insertCoord_sub l).measurable
      measurable_invFun := (measurePreserving_removeCoord_add_prod l).measurable }
  refine ⟨B, ENNReal.ofReal_ne_top, g₀, hg₀_meas, hg₀_ae, ?_⟩
  let G := aMinusAbsSup n l g₀
  have hmG : Measurable G := measurable_aMinusAbsSup l hg₀_meas
  let h : ℕ → ConfigSpace n → ℝ≥0∞ := fun K x ↦
    (ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ)).indicator (fun x ↦ min (G x) (K : ℝ≥0∞)) x
  have hm_h : ∀ K : ℕ, Measurable (h K) := fun K ↦
    (hmG.min measurable_const).indicator ((measurableSet_ballBox n _).prod (measurableSet_ball3 _))
  have hfin_h : ∀ K : ℕ, (∫⁻ x : ConfigSpace n, h K x ^ 2) < ⊤ := fun K ↦ by
    have hE : MeasurableSet (ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ)) :=
      (measurableSet_ballBox n _).prod (measurableSet_ball3 _)
    have hsub : ballBox n (K : ℝ) ⊆ Metric.ball (0 : PhotonMomenta n) (max (K : ℝ) 1) := by
      intro k hk
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by positivity)]
      exact fun j ↦ ((mem_ballBox_iff n _ _).mp hk j).trans_le (le_max_left _ _)
    have hvol : (volume : Measure (ConfigSpace n)) (ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ)) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, ball3_def]
      exact ENNReal.mul_lt_top (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top)
        measure_ball_lt_top
    have hle : (∫⁻ x, h K x ^ 2) ≤
        (K : ℝ≥0∞) ^ 2 * volume (ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ)) := by
      calc (∫⁻ x, h K x ^ 2)
          ≤ ∫⁻ x, (ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ)).indicator
              (fun _ ↦ (K : ℝ≥0∞) ^ 2) x := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ)
            · simp only [h, Set.indicator_of_mem hx]
              exact pow_le_pow_left' (min_le_right _ _) 2
            · simp [h, hx]
        _ = (K : ℝ≥0∞) ^ 2 * volume (ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ)) := by
            rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
              Set.univ_inter]
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top K)) hvol)
  have hK_bound : ∀ K : ℕ, (∫⁻ x : ConfigSpace n, h K x ^ 2) ≤ B := fun K ↦ by
    let I_K := ∫⁻ x : ConfigSpace n, h K x ^ 2
    have hstep1 : I_K ≤ ∫⁻ x : ConfigSpace n, h K x * G x := by
      refine lintegral_mono fun x ↦ ?_
      have hle : h K x ≤ G x := by
        by_cases hx : x ∈ ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ)
        · simp only [h, Set.indicator_of_mem hx]; exact min_le_left _ _
        · simp [h, hx]
      rw [sq]; exact mul_le_mul_of_nonneg_left hle zero_le
    let F_prod : ConfigSpace n × Vec3 → ℝ≥0∞ := fun p ↦
      h K p.1 * ‖(((Real.sqrt ‖p.2‖)⁻¹ : ℝ) : ℂ) * g₀ (insertCoord l p.2 p.1.1, p.1.2 - p.2)‖ₑ
    have hmF : Measurable F_prod :=
      ((hm_h K).comp measurable_fst).mul ((by fun_prop : Measurable fun p : ConfigSpace n × Vec3 ↦
        (((Real.sqrt ‖p.2‖)⁻¹ : ℝ) : ℂ)).mul
        (hg₀_meas.comp (measurePreserving_insertCoord_sub l).measurable)).eNorm
    have hstep2 : (∫⁻ x : ConfigSpace n, h K x * G x) = ∫⁻ y : ConfigSpace (n + 1),
        h K (removeCoord l y.1, y.2 + y.1 l) *
          ENNReal.ofReal (Real.sqrt ‖y.1 l‖)⁻¹ * ‖g₀ y‖ₑ := by
      have hconst : ∀ x : ConfigSpace n, h K x * G x = ∫⁻ q : Vec3, F_prod (x, q) := fun x ↦ by
        dsimp [G, aMinusAbsSup, F_prod]
        rw [← lintegral_const_mul'' (h K x)]
        have hm_ins : Measurable (fun q : Vec3 ↦ insertCoord l q x.1) := by
          simp only [insertCoord_def]; fun_prop
        exact ((by fun_prop : Measurable fun q : Vec3 ↦
          (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ)).mul (hg₀_meas.comp
          (hm_ins.prodMk (measurable_const.sub measurable_id)))).eNorm.aemeasurable
      simp_rw [hconst]
      rw [← lintegral_prod _ hmF.aemeasurable, ← Measure.volume_eq_prod]
      rw [← (measurePreserving_insertCoord_sub l).lintegral_comp_emb eShear.measurableEmbedding]
      refine lintegral_congr fun ⟨k, p⟩ ↦ ?_
      dsimp only [eShear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, F_prod]
      rw [insertCoord_apply_self, removeCoord_insertCoord_self, sub_add_cancel, eNorm_mul,
        eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_assoc]
    have hsplit : (∫⁻ y : ConfigSpace (n + 1),
        h K (removeCoord l y.1, y.2 + y.1 l) *
          ENNReal.ofReal (Real.sqrt ‖y.1 l‖)⁻¹ * ‖g₀ y‖ₑ) =
        ∑' j : Fin (n + 1) → ℕ, ∫⁻ y in shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3),
          (h K (removeCoord l y.1, y.2 + y.1 l) * ENNReal.ofReal (Real.sqrt ‖y.1 l‖)⁻¹) *
            ‖g₀ y‖ₑ := by
      have hm_sh : ∀ j : Fin (n + 1) → ℕ,
          MeasurableSet (shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)) := fun j ↦
        (measurableSet_shellBox (n + 1) j).prod MeasurableSet.univ
      have hdisj : Pairwise (fun j₁ j₂ : Fin (n + 1) → ℕ ↦
          Disjoint (shellBox (n + 1) j₁ ×ˢ (Set.univ : Set Vec3))
            (shellBox (n + 1) j₂ ×ˢ (Set.univ : Set Vec3))) :=
        fun _ _ hj ↦ (disjoint_shellBox_of_ne hj).set_prod_left _ _
      have huniv : (⋃ j : Fin (n + 1) → ℕ,
          shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)) = Set.univ := by
        ext y; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
        exact ⟨_, mem_shellBox_floor (n + 1) y.1⟩
      have hi := lintegral_iUnion (μ := (volume : Measure (ConfigSpace (n + 1)))) hm_sh hdisj
        (fun y : ConfigSpace (n + 1) ↦
          (h K (removeCoord l y.1, y.2 + y.1 l) * ENNReal.ofReal (Real.sqrt ‖y.1 l‖)⁻¹) *
            ‖g₀ y‖ₑ)
      rw [huniv, Measure.restrict_univ] at hi
      exact hi
    have hj_term : ∀ j : Fin (n + 1) → ℕ,
        (∫⁻ y in shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3),
          (h K (removeCoord l y.1, y.2 + y.1 l) * ENNReal.ofReal (Real.sqrt ‖y.1 l‖)⁻¹) *
            ‖g₀ y‖ₑ) ^ 2 ≤
          (ENNReal.ofReal (2 * Real.pi * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1)) * I_K) *
            ENNReal.ofReal (C * Real.exp (-pWeightNat (n + 1) j)) := fun j ↦ by
      let u_j : ConfigSpace (n + 1) → ℝ≥0∞ := fun y ↦
        (shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator
          (fun y ↦ h K (removeCoord l y.1, y.2 + y.1 l) * ENNReal.ofReal (Real.sqrt ‖y.1 l‖)⁻¹) y
      let v_j : ConfigSpace (n + 1) → ℝ≥0∞ := fun y ↦
        (shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)).indicator (fun y ↦ ‖g₀ y‖ₑ) y
      have hmj : MeasurableSet (shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)) :=
        (measurableSet_shellBox (n + 1) j).prod MeasurableSet.univ
      have hmu : Measurable u_j :=
        (((hm_h K).comp (measurePreserving_removeCoord_add_prod l).measurable.fst).mul
          (ENNReal.measurable_ofReal.comp (by fun_prop))).indicator hmj
      have hmv : Measurable v_j := hg₀_meas.eNorm.indicator hmj
      have hind_eq : ∫⁻ y in shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3),
          (h K (removeCoord l y.1, y.2 + y.1 l) * ENNReal.ofReal (Real.sqrt ‖y.1 l‖)⁻¹) *
            ‖g₀ y‖ₑ = ∫⁻ y, u_j y * v_j y := by
        rw [← lintegral_indicator hmj]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3) <;> simp [u_j, v_j, hy]
      rw [hind_eq]
      refine (lintegral_mul_sq_le_loc hmu.aemeasurable hmv.aemeasurable).trans (mul_le_mul ?_ ?_
        zero_le zero_le)
      · have hcomp : (∫⁻ y : ConfigSpace (n + 1), u_j y ^ 2) ≤
            ∫⁻ p : ConfigSpace n × Vec3,
              h K p.1 ^ 2 * (shellIcc3 (j l : ℝ) ((j l : ℝ) + 1)).indicator
                (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) p.2 := by
          rw [← (measurePreserving_insertCoord_sub l).lintegral_comp_emb eShear.measurableEmbedding]
          refine lintegral_mono fun ⟨x, q⟩ ↦ ?_
          dsimp only [eShear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, u_j]
          by_cases hmem :
              (insertCoord l q x.1, x.2 - q) ∈ shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)
          · have hql : q ∈ shellIcc3 (j l : ℝ) ((j l : ℝ) + 1) := by
              have hq_u : q ∈ unitShell3 (j l) := by
                simpa [insertCoord_apply_self] using (mem_shellBox_iff (n + 1) j _).mp hmem.1 l
              rw [mem_unitShell3_iff] at hq_u
              exact (mem_shellIcc3_iff _ _ _).mpr ⟨hq_u.2, hq_u.1.le⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hql]
            simp only [removeCoord_insertCoord_self, sub_add_cancel, insertCoord_apply_self]
            rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), inv_pow,
              Real.sq_sqrt (norm_nonneg q)]
          · rw [Set.indicator_of_notMem hmem, zero_pow two_ne_zero]; exact zero_le
        have hprod_eq : (∫⁻ p : ConfigSpace n × Vec3,
              h K p.1 ^ 2 * (shellIcc3 (j l : ℝ) ((j l : ℝ) + 1)).indicator
                (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) p.2) =
            (∫⁻ x : ConfigSpace n, h K x ^ 2) *
              ∫⁻ q : Vec3, (shellIcc3 (j l : ℝ) ((j l : ℝ) + 1)).indicator
                (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) q := by
          rw [Measure.volume_eq_prod]
          exact lintegral_prod_mul ((hm_h K).pow_const 2).aemeasurable
            ((ENNReal.measurable_ofReal.comp continuous_norm.measurable.inv).indicator
              (measurableSet_shellIcc3 _ _)).aemeasurable
        refine hcomp.trans ?_
        rw [hprod_eq, lintegral_indicator_inv_norm_eq (measurableSet_shellIcc3 _ _)
            (integrableOn_inv_norm_shellIcc3 _ _), integral_unitShell_inv_norm (j l), mul_comm]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        have hsup : (j l : ℝ) ≤ ((Finset.univ.sup j : ℕ) : ℝ) := by
          exact_mod_cast Finset.le_sup (Finset.mem_univ l)
        gcongr
      · have hnorm_piece : (∫⁻ y : ConfigSpace (n + 1), v_j y ^ 2) =
            ENNReal.ofReal (‖shellPiece (n + 1) j T'ψ‖ ^ 2) := by
          rw [← lp_lintegral_ofReal_norm_sq (shellPiece (n + 1) j T'ψ)]
          refine lintegral_congr_ae ?_
          filter_upwards [coeFn_shellPiece (n + 1) j T'ψ, hg₀_ae] with y hy1 hy2
          rw [hy1]
          by_cases hy : y ∈ shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3)
          · simp only [v_j, Set.indicator_of_mem hy, hy2]
            rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
              ← ENNReal.ofReal_pow (norm_nonneg _)]
          · simp [v_j, hy]
        rw [hnorm_piece]; exact ENNReal.ofReal_le_ofReal (hC j)
    have hsqrt_le : I_K ≤ I_K ^ (1 / 2 : ℝ) * ENNReal.ofReal M_real := by
      have hterm_rpow : ∀ j : Fin (n + 1) → ℕ,
          (∫⁻ y in shellBox (n + 1) j ×ˢ (Set.univ : Set Vec3),
            (h K (removeCoord l y.1, y.2 + y.1 l) * ENNReal.ofReal (Real.sqrt ‖y.1 l‖)⁻¹) *
              ‖g₀ y‖ₑ) ≤
            I_K ^ (1 / 2 : ℝ) * ENNReal.ofReal (Real.sqrt (2 * Real.pi * C) *
              (Real.sqrt ((2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1)) *
                Real.exp (-pWeightNat (n + 1) j / 2))) := fun j ↦ by
        have h1 := ENNReal.rpow_le_rpow (hj_term j) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
          mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
        refine h1.trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hsq_eq : Real.sqrt (2 * Real.pi * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1)) *
            Real.sqrt (C * Real.exp (-pWeightNat (n + 1) j)) =
            Real.sqrt (2 * Real.pi * C) * (Real.sqrt (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
              Real.exp (-pWeightNat (n + 1) j / 2)) := by
          have h2piC : Real.sqrt (2 * Real.pi) * Real.sqrt C = Real.sqrt (2 * Real.pi * C) :=
            (Real.sqrt_mul (by positivity) C).symm
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_mul hC_nn,
            ← Real.exp_half]
          calc Real.sqrt (2 * Real.pi) * Real.sqrt (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
                (Real.sqrt C * Real.exp (-pWeightNat (n + 1) j / 2))
              = (Real.sqrt (2 * Real.pi) * Real.sqrt C) *
                  (Real.sqrt (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
                    Real.exp (-pWeightNat (n + 1) j / 2)) := by ring
            _ = _ := by rw [h2piC]
        rw [mul_right_comm (ENNReal.ofReal _) (I_K ^ (1 / 2 : ℝ)),
          ← ENNReal.ofReal_mul (by positivity), mul_comm _ (I_K ^ (1 / 2 : ℝ)), hsq_eq]
      have hsum_terms : (∑' j : Fin (n + 1) → ℕ,
          ENNReal.ofReal (Real.sqrt (2 * Real.pi * C) *
            (Real.sqrt (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
              Real.exp (-pWeightNat (n + 1) j / 2)))) ≤ ENNReal.ofReal M_real := by
        have hsumm := (summable_shell_sqrt_exp_neg_pWeightNat (n + 1)).mul_left
          (Real.sqrt (2 * Real.pi * C))
        have hle_sum : ∀ j : Fin (n + 1) → ℕ,
            Real.sqrt (2 * Real.pi * C) * (Real.sqrt (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
              Real.exp (-pWeightNat (n + 1) j / 2)) ≤
            Real.sqrt (2 * Real.pi * C) *
              (Real.sqrt (((n + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1)) *
                Real.exp (-pWeightNat (n + 1) j / 2)) := fun j ↦ by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le) (Real.sqrt_nonneg _)
          exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos n)
        have hsumm_lhs : Summable (fun j : Fin (n + 1) → ℕ ↦
            Real.sqrt (2 * Real.pi * C) * (Real.sqrt (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
              Real.exp (-pWeightNat (n + 1) j / 2))) :=
          hsumm.of_nonneg_of_le (fun _ ↦ by positivity) hle_sum
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_lhs]
        refine ENNReal.ofReal_le_ofReal ((hsumm_lhs.tsum_le_tsum hle_sum hsumm).trans ?_)
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_shell_sqrt_exp_neg_pWeightNat_le (Nat.succ_pos n))
          (Real.sqrt_nonneg _)
      calc I_K ≤ _ := hstep1
        _ = _ := hstep2
        _ = _ := hsplit
        _ ≤ ∑' j : Fin (n + 1) → ℕ, I_K ^ (1 / 2 : ℝ) *
              ENNReal.ofReal (Real.sqrt (2 * Real.pi * C) *
                (Real.sqrt (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
                  Real.exp (-pWeightNat (n + 1) j / 2))) :=
            tsum_le_tsum hterm_rpow
        _ = I_K ^ (1 / 2 : ℝ) * ∑' j : Fin (n + 1) → ℕ,
              ENNReal.ofReal (Real.sqrt (2 * Real.pi * C) *
                (Real.sqrt (2 * ((Finset.univ.sup j : ℕ) : ℝ) + 1) *
                  Real.exp (-pWeightNat (n + 1) j / 2))) := ENNReal.tsum_mul_left
        _ ≤ I_K ^ (1 / 2 : ℝ) * ENNReal.ofReal M_real :=
            mul_le_mul_of_nonneg_left hsum_terms zero_le
    have hIK_top : I_K ≠ ⊤ := (hfin_h K).ne
    have hM_nn : 0 ≤ M_real := mul_nonneg (Real.sqrt_nonneg _) constC4_pos.le
    have hreal : I_K.toReal ≤ I_K.toReal ^ (1 / 2 : ℝ) * M_real := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
        (by norm_num) hIK_top) ENNReal.ofReal_ne_top) hsqrt_le
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM_nn] at h1
    have hsq_real : I_K.toReal ≤ M_real ^ 2 := by
      rw [← Real.sqrt_eq_rpow] at hreal
      have h1 : Real.sqrt I_K.toReal * Real.sqrt I_K.toReal = I_K.toReal :=
        Real.mul_self_sqrt ENNReal.toReal_nonneg
      by_cases h0 : Real.sqrt I_K.toReal = 0
      · have hIK0 : I_K.toReal = 0 := by rw [← h1, h0, mul_zero]
        rw [hIK0]; positivity
      · have hpos : 0 < Real.sqrt I_K.toReal :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        have hsqrt_le_M : Real.sqrt I_K.toReal ≤ M_real := by nlinarith
        calc I_K.toReal = Real.sqrt I_K.toReal ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
          _ ≤ M_real ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_M 2
    change I_K ≤ B
    rw [← ENNReal.ofReal_toReal hIK_top]
    exact ENNReal.ofReal_le_ofReal hsq_real
  have hmono : ∀ᵐ x : ConfigSpace n ∂volume, Monotone (fun K : ℕ ↦ h K x ^ 2) :=
    Eventually.of_forall fun x K₁ K₂ hle ↦ by
      refine pow_le_pow_left' ?_ 2
      by_cases hx1 : x ∈ ballBox n (K₁ : ℝ) ×ˢ ball3 (K₁ : ℝ)
      · have hx2 : x ∈ ballBox n (K₂ : ℝ) ×ˢ ball3 (K₂ : ℝ) :=
          ⟨(mem_ballBox_iff n _ _).mpr fun j ↦
              ((mem_ballBox_iff n _ _).mp hx1.1 j).trans_le (Nat.cast_le.mpr hle),
            (mem_ball3_iff _ _).mpr (((mem_ball3_iff _ _).mp hx1.2).trans_le
              (Nat.cast_le.mpr hle))⟩
        simp only [h, Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
        exact min_le_min_left (G x) (Nat.cast_le.mpr hle)
      · simp [h, hx1]
  have htend : ∀ᵐ x : ConfigSpace n ∂volume,
      Tendsto (fun K : ℕ ↦ h K x ^ 2) atTop (𝓝 (G x ^ 2)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have h_ev : ∀ᶠ K : ℕ in atTop, x ∈ ballBox n (K : ℝ) ×ˢ ball3 (K : ℝ) := by
      let K₀ : ℕ := max ⌈‖x.1‖⌉₊ ⌈‖x.2‖⌉₊ + 1
      filter_upwards [eventually_ge_atTop K₀] with K hK
      have hK_real : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
      refine ⟨(mem_ballBox_iff n _ _).mpr fun j ↦ ?_, (mem_ball3_iff _ _).mpr ?_⟩
      · have h1 : ‖x.1 j‖ ≤ ‖x.1‖ := norm_le_pi_norm x.1 j
        have h2 : ‖x.1‖ ≤ (⌈‖x.1‖⌉₊ : ℝ) := Nat.le_ceil ‖x.1‖
        have h3 : (⌈‖x.1‖⌉₊ : ℝ) + 1 ≤ (K₀ : ℝ) := by
          have : ⌈‖x.1‖⌉₊ + 1 ≤ K₀ := by dsimp [K₀]; omega
          exact_mod_cast this
        linarith
      · have h2 : ‖x.2‖ ≤ (⌈‖x.2‖⌉₊ : ℝ) := Nat.le_ceil ‖x.2‖
        have h3 : (⌈‖x.2‖⌉₊ : ℝ) + 1 ≤ (K₀ : ℝ) := by
          have : ⌈‖x.2‖⌉₊ + 1 ≤ K₀ := by dsimp [K₀]; omega
          exact_mod_cast this
        linarith
    cases hGx : G x using ENNReal.recTopCoe with
    | top =>
      rw [ENNReal.top_pow two_ne_zero]
      exact tendsto_natCast_sq_ennreal.congr' (h_ev.mono fun K hKx ↦ by simp [h, hKx, hGx])
    | coe r =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev, eventually_ge_atTop (⌈(r : ℝ)⌉₊ + 1)] with K hKx hK
      have h1 : (r : ℝ) ≤ (K : ℝ) :=
        (Nat.le_ceil (r : ℝ)).trans (by exact_mod_cast (by omega : ⌈(r : ℝ)⌉₊ ≤ K))
      have hrK : (r : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by simpa using ENNReal.ofReal_le_ofReal h1
      simp [h, hKx, hGx, min_eq_left hrK]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun K ↦ ((hm_h K).pow_const 2).aemeasurable) hmono htend
  exact le_of_tendsto hlim (Eventually.of_forall hK_bound)

/-- For every state $\psi \in V$ and every $n \in \mathbb{N}$, the annihilation fibers of
$\hat 1_{T^\complement} \psi_{n+1}$ are integrable almost everywhere and
$\hat A^-_{n+1} (\hat 1_{T^\complement} \psi_{n+1}) \in L^2(\mathrm{ConfigSpace}\, n)$. -/
theorem memLp_aMinusSector_projTComplSector_of_inDomainV {ψ : FockHilbert} (hψ : inDomainV ψ)
    (n : ℕ) :
    (∀ l : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        (projTComplSector (n + 1) (ψ (n + 1))) (insertCoord l q x.1, x.2 - q)) volume) ∧
    MemLp (aMinusSector n (projTComplSector (n + 1) (ψ (n + 1)))) 2 volume := by
  let T'ψ := projTComplSector (n + 1) (ψ (n + 1))
  have hbound : ∀ l : Fin (n + 1), ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ g₀ : ConfigSpace (n + 1) → ℂ,
      Measurable g₀ ∧ (T'ψ : ConfigSpace (n + 1) → ℂ) =ᵐ[volume] g₀ ∧
      (∫⁻ x : ConfigSpace n, aMinusAbsSup n l g₀ x ^ 2) ≤ B :=
    fun l ↦ lintegral_aMinusAbsSup_sq_le_of_inDomainV hψ n l
  have hfib : ∀ l : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * T'ψ (insertCoord l q x.1, x.2 - q)) volume := by
    intro l
    obtain ⟨B, hB_top, g₀, hg₀_meas, hg₀_ae, hB⟩ := hbound l
    have hae_lt : ∀ᵐ x : ConfigSpace n ∂volume, aMinusAbsSup n l g₀ x < ⊤ := by
      have hsq_lt : (∫⁻ x : ConfigSpace n, aMinusAbsSup n l g₀ x ^ 2) < ⊤ :=
        hB.trans_lt (lt_top_iff_ne_top.mpr hB_top)
      have hae_sq : ∀ᵐ x : ConfigSpace n ∂volume, aMinusAbsSup n l g₀ x ^ 2 < ⊤ :=
        ae_lt_top ((measurable_aMinusAbsSup l hg₀_meas).pow_const 2) hsq_lt.ne
      filter_upwards [hae_sq] with x hx
      by_contra htop; rw [not_lt, top_le_iff] at htop; simp [htop] at hx
    have hcomp_eq := ae_ae_of_ae_prod
      ((measurePreserving_insertCoord_sub l).quasiMeasurePreserving.ae_eq_comp hg₀_ae)
    have hcomp_aesm := ((by fun_prop : Measurable fun xq : ConfigSpace n × Vec3 ↦
      (((Real.sqrt ‖xq.2‖)⁻¹ : ℝ) : ℂ)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable T'ψ).comp_measurePreserving
        (measurePreserving_insertCoord_sub l))).prodMk_left
    filter_upwards [hae_lt, hcomp_eq, hcomp_aesm] with x hx_lt hx_eq hx_asm
    refine ⟨hx_asm, ?_⟩
    change (∫⁻ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
      T'ψ (insertCoord l q x.1, x.2 - q)‖ₑ) < ⊤
    rw [lintegral_congr_ae (hx_eq.mono fun _ hq ↦ by
      dsimp only [Function.comp_apply] at hq; rw [hq])]
    exact hx_lt
  have hterm_lp : ∀ l : Fin (n + 1), MemLp (aMinusTerm n l T'ψ) 2 volume := by
    intro l
    obtain ⟨B, hB_top, g₀, hg₀_meas, hg₀_ae, hB⟩ := hbound l
    have hcongr := aMinusTerm_congr_ae l hg₀_ae
    have hasm : AEStronglyMeasurable (aMinusTerm n l g₀) volume :=
      AEStronglyMeasurable.aMinusTerm l hg₀_meas.aestronglyMeasurable
    have hsq_le : (∫⁻ x : ConfigSpace n, ‖aMinusTerm n l g₀ x‖ₑ ^ 2) ≤
        ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * B := by
      have hpw : ∀ x : ConfigSpace n, ‖aMinusTerm n l g₀ x‖ₑ ^ 2 ≤
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * aMinusAbsSup n l g₀ x ^ 2 := fun x ↦ by
        have h1 : ‖aMinusTerm n l g₀ x‖ₑ ≤
            ENNReal.ofReal ((Real.sqrt (n + 1 : ℝ))⁻¹) * aMinusAbsSup n l g₀ x := by
          rw [aMinusTerm_apply, eNorm_mul, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
            coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le
        refine (pow_le_pow_left' h1 2).trans_eq ?_
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
      refine (lintegral_mono hpw).trans ?_
      rw [lintegral_const_mul _ ((measurable_aMinusAbsSup l hg₀_meas).pow_const 2)]
      exact mul_le_mul_of_nonneg_left hB zero_le
    rw [← ENNReal.ofReal_toReal hB_top, ← ENNReal.ofReal_mul (by positivity)] at hsq_le
    have hlp : MemLp (aMinusTerm n l g₀) 2 volume :=
      (memLp_two_and_norm_sq_le_of_lintegral hasm (by positivity) hsq_le).1
    exact hlp.ae_eq hcongr.symm
  refine ⟨hfib, ?_⟩
  have hsum_eq : aMinusSector n T'ψ = ∑ l : Fin (n + 1), aMinusTerm n l T'ψ := by
    ext x; simp [aMinusSector_apply]
  rw [hsum_eq]; exact memLp_finset_sum_local Finset.univ fun l _ ↦ hterm_lp l

private theorem ae_coeFn_sector_split {n : ℕ} (g : SectorHilbert (n + 1)) :
    (g : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
      (projTComplSector (n + 1) g : ConfigSpace (n + 1) → ℂ) +
        (projTSector (n + 1) g : ConfigSpace (n + 1) → ℂ) := by
  have hsum := Lp.coeFn_add (projTComplSector (n + 1) g) (projTSector (n + 1) g)
  rwa [projTComplSector_add_projTSector] at hsum

/-- **Unconditional Fiber Integrability on $V$**: for every $\psi \in V$, $n \in \mathbb{N}$, and
$i \in \mathrm{Fin}\,(n + 1)$, the annihilation integral kernel
$q \mapsto |q|^{-1/2} \psi_{n+1}(\mathrm{insertCoord}\, i\, q\, k, p - q)$ is integrable over
$\mathbb{R}^3$ for almost every $(k, p) \in \mathrm{ConfigSpace}\, n$. -/
theorem ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV {ψ : FockHilbert}
    (hψ : inDomainV ψ) (n : ℕ) (i : Fin (n + 1)) :
    ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * ψ (n + 1) (insertCoord i q x.1, x.2 - q)) volume := by
  have hT_fib : ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        (projTSector (n + 1) (ψ (n + 1))) (insertCoord i q x.1, x.2 - q)) volume := by
    have hψ_sq : Integrable (fun yq : ConfigSpace n × Vec3 ↦
        ‖ψ (n + 1) (insertCoord i yq.2 yq.1.1, yq.1.2 - yq.2)‖ ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (measurePreserving_insertCoord_sub i).integrable_comp_of_integrable
        ((Lp.memLp (ψ (n + 1))).integrable_norm_pow two_ne_zero)
    have hψ_aesm : AEStronglyMeasurable (fun yq : ConfigSpace n × Vec3 ↦
        ψ (n + 1) (insertCoord i yq.2 yq.1.1, yq.1.2 - yq.2)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (Lp.aestronglyMeasurable (ψ (n + 1))).comp_measurePreserving
        (measurePreserving_insertCoord_sub i)
    have hT_ae := ae_ae_of_ae_prod
      ((measurePreserving_insertCoord_sub i).quasiMeasurePreserving.ae_eq_comp
        (coeFn_projTSector (n + 1) (ψ (n + 1))))
    have hT_aesm := ((by fun_prop : Measurable fun yq : ConfigSpace n × Vec3 ↦
      (((Real.sqrt ‖yq.2‖)⁻¹ : ℝ) : ℂ)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (projTSector (n + 1) (ψ (n + 1)))).comp_measurePreserving
        (measurePreserving_insertCoord_sub i))).prodMk_left
    filter_upwards [hψ_sq.prod_right_ae, hψ_aesm.prodMk_left, hT_ae, hT_aesm] with
        x hsq hasm hTx hTasm
    let R := Real.exp (pWeight n x.1)
    let w : Vec3 → ℂ := (ball3 R).indicator fun q ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ)
    have hw_lp : MemLp w 2 volume := by
      have hm : Measurable w := (by fun_prop : Measurable fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ)).indicator (measurableSet_ball3 R)
      rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
      have heq : (fun q : Vec3 ↦ ‖w q‖ ^ 2) = (ball3 R).indicator fun q ↦ ‖q‖⁻¹ := by
        ext q; by_cases hq : q ∈ ball3 R <;>
          simp [w, hq, Complex.norm_real, inv_pow, Real.sq_sqrt (norm_nonneg q)]
      rw [heq]
      exact (integrable_indicator_iff (measurableSet_ball3 R)).mpr (integrableOn_inv_norm_ball3 R)
    have hslice_lp : MemLp (fun q : Vec3 ↦ ψ (n + 1) (insertCoord i q x.1, x.2 - q)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hasm).mpr hsq
    refine (hw_lp.integrable_mul hslice_lp).mono hTasm ?_
    filter_upwards [hTx] with q hq
    dsimp only [Function.comp_apply] at hq
    rw [hq, indicatorT_apply]
    by_cases hmem : (insertCoord i q x.1, x.2 - q) ∈ setF (n + 1) ×ˢ (Set.univ : Set Vec3)
    · have hqB : q ∈ ball3 R := insertCoord_mem_setF_subset_ball3 n x.1 i hmem.1
      rw [Set.indicator_of_mem hmem]; simp [w, hqB]
    · rw [Set.indicator_of_notMem hmem, mul_zero, norm_zero]; exact norm_nonneg _
  have hT'_fib := (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).1 i
  have hsplit_ae := ae_ae_of_ae_prod
    ((measurePreserving_insertCoord_sub i).quasiMeasurePreserving.ae_eq_comp
      (ae_coeFn_sector_split (ψ (n + 1))))
  filter_upwards [hT_fib, hT'_fib, hsplit_ae] with x h1 h2 hsum
  refine (h2.add h1).congr ?_
  filter_upwards [hsum] with q hq
  dsimp only [Function.comp_apply, Pi.add_apply] at hq ⊢
  rw [hq]; ring

/-! ### 2. Local Ball-Box Annihilation $L^2$ and $R' \to \infty$ Convergence on $V$ -/

private theorem indicator_ballBox_cutoffAMinusFn_indicatorT_eq {n : ℕ} (R R' : ℝ)
    (hR' : max R (Real.exp (Real.exp ((n + 1 : ℕ) : ℝ) * (max R 0 ^ 2 + 1) ^ (2 * n))) ≤ R')
    (f : ConfigSpace (n + 1) → ℂ) :
    (ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator
        (cutoffAMinusFn n 0 R' (indicatorT (n + 1) f)) =
      (ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator
        (aMinusSector n (indicatorT (n + 1) f)) := by
  ext x
  by_cases hxB : x ∈ ballBox n R ×ˢ (Set.univ : Set Vec3)
  · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, cutoffAMinusFn_apply]
    have hxR' : x ∈ annulusBox n 0 R' ×ˢ (Set.univ : Set Vec3) := by
      rw [annulusBox_eq_ballBox_of_nonpos n le_rfl R']
      exact ⟨(mem_ballBox_iff n _ _).mpr fun j ↦
        ((mem_ballBox_iff n _ _).mp hxB.1 j).trans_le ((le_max_left _ _).trans hR'), trivial⟩
    rw [Set.indicator_of_mem hxR']
    simp only [aMinusSector_apply, aMinusTerm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 2; ext q
    by_cases hqF : (insertCoord i q x.1, x.2 - q) ∈ setF (n + 1) ×ˢ (Set.univ : Set Vec3)
    · have hqR' : (insertCoord i q x.1, x.2 - q) ∈
          annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3) := by
        rw [annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R']
        refine ⟨(mem_ballBox_iff (n + 1) _ _).mpr fun l ↦ ?_, trivial⟩
        by_cases hli : l = i
        · subst hli; dsimp only; rw [insertCoord_apply_self]
          have hlt_p := (mem_ball3_iff _ _).mp (insertCoord_mem_setF_subset_ball3 n x.1 l hqF.1)
          have hp_le : pWeight n x.1 ≤
              Real.exp ((n + 1 : ℕ) : ℝ) * (max R 0 ^ 2 + 1) ^ (2 * n) := by
            rw [pWeight_apply]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            calc ∏ j : Fin n, (‖x.1 j‖ ^ 2 + 1) ^ 2
                ≤ ∏ _j : Fin n, (max R 0 ^ 2 + 1) ^ 2 := by
                  gcongr with j _
                  exact ((mem_ballBox_iff n _ _).mp hxB.1 j).le.trans (le_max_left _ _)
              _ = ((max R 0 ^ 2 + 1) ^ 2) ^ n := by simp
              _ = (max R 0 ^ 2 + 1) ^ (2 * n) := (pow_mul _ 2 n).symm
          exact ((hlt_p.trans_le (Real.exp_le_exp.mpr hp_le)).trans_le
            (le_max_right _ _)).trans_le hR'
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hli
          dsimp only; rw [insertCoord_apply_succAbove]
          exact ((mem_ballBox_iff n _ _).mp hxB.1 j).trans_le ((le_max_left _ _).trans hR')
      rw [Set.indicator_of_mem hqR']
    · simp [indicatorT_apply, Set.indicator_of_notMem hqF]
  · simp [Set.indicator_of_notMem hxB]

/-- For every $\psi \in V$, $n \in \mathbb{N}$, and $R \in \mathbb{R}$, the localized annihilation
function $1_{B_{R,3}^n \times \mathbb{R}^3} \hat A^-_{n+1} \psi_{n+1}$ belongs to
$L^2(\mathrm{ConfigSpace}\, n)$. -/
theorem memLp_indicator_ballBox_aMinusSector_of_inDomainV {ψ : FockHilbert} (hψ : inDomainV ψ)
    (n : ℕ) (R : ℝ) :
    MemLp ((ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator (aMinusSector n (ψ (n + 1))))
      2 volume := by
  have hT'_int := (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).1
  have hT'_lp : MemLp ((ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator
      (aMinusSector n (projTComplSector (n + 1) (ψ (n + 1))))) 2 volume :=
    (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).2.indicator
      ((measurableSet_ballBox n R).prod MeasurableSet.univ).nullMeasurableSet
  have hT_int : ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        (projTSector (n + 1) (ψ (n + 1))) (insertCoord i q x.1, x.2 - q)) volume := fun i ↦ by
    filter_upwards [ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV hψ n i,
      hT'_int i, ae_ae_of_ae_prod
        ((measurePreserving_insertCoord_sub i).quasiMeasurePreserving.ae_eq_comp
          (ae_coeFn_sector_split (ψ (n + 1))))] with x htot hT' hsum
    refine (htot.sub hT').congr ?_
    filter_upwards [hsum] with q hq
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply] at hq ⊢
    rw [hq]; ring
  let R₁ := max R (Real.exp (Real.exp ((n + 1 : ℕ) : ℝ) * (max R 0 ^ 2 + 1) ^ (2 * n)))
  have hT_loc : (ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator
        (aMinusSector n (projTSector (n + 1) (ψ (n + 1)))) =ᵐ[volume]
      (ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator
        (cutoffAMinusFn n 0 R₁ (indicatorT (n + 1) (ψ (n + 1)))) := by
    have hae1 : aMinusSector n (projTSector (n + 1) (ψ (n + 1))) =ᵐ[volume]
        aMinusSector n (indicatorT (n + 1) (ψ (n + 1))) :=
      aMinusSector_congr_ae (coeFn_projTSector (n + 1) (ψ (n + 1)))
    have hpt := indicator_ballBox_cutoffAMinusFn_indicatorT_eq R R₁ le_rfl (ψ (n + 1))
    filter_upwards [hae1] with x hx
    rw [hpt]
    by_cases hxB : x ∈ ballBox n R ×ˢ (Set.univ : Set Vec3)
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, hx]
    · simp [Set.indicator_of_notMem hxB]
  have hcut_lp : MemLp ((ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator
      (cutoffAMinusFn n 0 R₁ (indicatorT (n + 1) (ψ (n + 1))))) 2 volume := by
    rw [indicatorT_def]
    exact (memLp_cutoffAMinusFn 0 R₁ ((Lp.memLp (ψ (n + 1))).indicator
      (((MeasurableSet.setF (n + 1)).prod MeasurableSet.univ).nullMeasurableSet))).indicator
      ((measurableSet_ballBox n R).prod MeasurableSet.univ).nullMeasurableSet
  have hT_lp := hcut_lp.ae_eq hT_loc.symm
  have hae_add :
      (ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator (aMinusSector n (ψ (n + 1))) =ᵐ[volume]
      (ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator
        (aMinusSector n (projTComplSector (n + 1) (ψ (n + 1)))) +
      (ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator
        (aMinusSector n (projTSector (n + 1) (ψ (n + 1)))) := by
    have hae_sec := (aMinusSector_congr_ae (ae_coeFn_sector_split (ψ (n + 1)))).trans
      (aMinusSector_add_ae hT'_int hT_int)
    filter_upwards [hae_sec] with x hx
    by_cases hxB : x ∈ ballBox n R ×ˢ (Set.univ : Set Vec3) <;> simp [hxB, hx]
  exact (hT'_lp.add hT_lp).ae_eq hae_add.symm

private theorem memLp_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ a ∈ s, MemLp (f a) 2 μ) :
    MemLp (fun x ↦ ∑ a ∈ s, f a x) 2 μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | cons a s _ ih =>
    have hfun : (fun x ↦ ∑ b ∈ Finset.cons a s ‹_›, f b x) =
        f a + fun x ↦ ∑ b ∈ s, f b x := by
      ext x; rw [Finset.sum_cons, Pi.add_apply]
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- For every $\psi \in V$ and $n \in \mathbb{N}$, the cutoff annihilation operators
$\hat A^{(0, R')-}_{n+1} (\hat 1_{T^\complement} \psi_{n+1})$ converge in
`SectorHilbert n` to $\hat A^-_{n+1} (\hat 1_{T^\complement} \psi_{n+1})$ as $R' \to \infty$. -/
theorem tendsto_cutoffAMinusLp_zero_projTComplSector {ψ : FockHilbert} (hψ : inDomainV ψ)
    (n : ℕ) :
    Tendsto (fun R' : ℝ ↦ cutoffAMinusLp n 0 R' (projTComplSector (n + 1) (ψ (n + 1))))
      atTop (𝓝 ((memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).2.toLp
        (aMinusSector n (projTComplSector (n + 1) (ψ (n + 1)))))) := by
  let T'ψ := projTComplSector (n + 1) (ψ (n + 1))
  let target : SectorHilbert n := (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).2.toLp
    (aMinusSector n T'ψ)
  have hT'_int := (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun R' : ℝ ↦ ‖cutoffAMinusLp n 0 R' T'ψ - target‖ ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ l : Fin (n + 1), ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ g₀ : ConfigSpace (n + 1) → ℂ,
        Measurable g₀ ∧ (T'ψ : ConfigSpace (n + 1) → ℂ) =ᵐ[volume] g₀ ∧
        (∫⁻ x : ConfigSpace n, aMinusAbsSup n l g₀ x ^ 2) ≤ B :=
      fun l ↦ lintegral_aMinusAbsSup_sq_le_of_inDomainV hψ n l
    let F_sup : Fin (n + 1) → ConfigSpace n → ℝ := fun l x ↦
      (Real.sqrt (n + 1 : ℝ))⁻¹ * (∫⁻ q : Vec3,
        ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * T'ψ (insertCoord l q x.1, x.2 - q)‖ₑ).toReal
    have hF_lp : ∀ l : Fin (n + 1), MemLp (F_sup l) 2 volume := fun l ↦ by
      obtain ⟨B, hB_top, g₀, hg₀_meas, hg₀_ae, hB⟩ := hbound l
      have hm_sup : Measurable (fun x : ConfigSpace n ↦
          ((Real.sqrt (n + 1 : ℝ))⁻¹ * (aMinusAbsSup n l g₀ x).toReal)) :=
        measurable_const.mul (ENNReal.measurable_toReal.comp (measurable_aMinusAbsSup l hg₀_meas))
      have hsq_int : (∫⁻ x : ConfigSpace n, ENNReal.ofReal
          (((Real.sqrt (n + 1 : ℝ))⁻¹ * (aMinusAbsSup n l g₀ x).toReal) ^ 2)) ≤
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * B := by
        have hpw : ∀ x : ConfigSpace n, ENNReal.ofReal
            (((Real.sqrt (n + 1 : ℝ))⁻¹ * (aMinusAbsSup n l g₀ x).toReal) ^ 2) ≤
            ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * aMinusAbsSup n l g₀ x ^ 2 := fun x ↦ by
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
          exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
        refine (lintegral_mono hpw).trans ?_
        rw [lintegral_const_mul _ ((measurable_aMinusAbsSup l hg₀_meas).pow_const 2)]
        exact mul_le_mul_of_nonneg_left hB zero_le
      have hae_eq : (fun x : ConfigSpace n ↦
          (Real.sqrt (n + 1 : ℝ))⁻¹ * (aMinusAbsSup n l g₀ x).toReal) =ᵐ[volume] F_sup l := by
        have hcomp := ae_ae_of_ae_prod
          ((measurePreserving_insertCoord_sub l).quasiMeasurePreserving.ae_eq_comp hg₀_ae)
        filter_upwards [hcomp] with x hqx
        dsimp only [F_sup, aMinusAbsSup]
        congr 2
        exact lintegral_congr_ae (hqx.mono fun q hq ↦ by
          dsimp only [Function.comp_apply] at hq ⊢; rw [← hq])
      rw [← ENNReal.ofReal_toReal hB_top, ← ENNReal.ofReal_mul (by positivity)] at hsq_int
      have hm_sq : AEStronglyMeasurable (fun x : ConfigSpace n ↦
          ((Real.sqrt (n + 1 : ℝ))⁻¹ * (aMinusAbsSup n l g₀ x).toReal) ^ 2) volume :=
        (hm_sup.pow_const 2).aestronglyMeasurable
      have hfin_sq : HasFiniteIntegral (fun x : ConfigSpace n ↦
          ((Real.sqrt (n + 1 : ℝ))⁻¹ * (aMinusAbsSup n l g₀ x).toReal) ^ 2) volume := by
        rw [HasFiniteIntegral]
        refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (hsq_int.trans_lt ENNReal.ofReal_lt_top)
        rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          Real.norm_of_nonneg (sq_nonneg _)]
      have hlp_real : MemLp (fun x : ConfigSpace n ↦
          (Real.sqrt (n + 1 : ℝ))⁻¹ * (aMinusAbsSup n l g₀ x).toReal) 2 volume :=
        (memLp_two_iff_integrable_sq hm_sup.aestronglyMeasurable).mpr ⟨hm_sq, hfin_sq⟩
      exact hlp_real.ae_eq hae_eq
    let F_tot : ConfigSpace n → ℝ := fun x ↦ ∑ l : Fin (n + 1), F_sup l x
    have hF_tot_lp : MemLp F_tot 2 volume := memLp_finset_sum_real Finset.univ fun l _ ↦ hF_lp l
    let bound : ConfigSpace n → ℝ := fun x ↦ (2 * F_tot x) ^ 2
    have hbound_int : Integrable bound volume :=
      ((hF_tot_lp.const_mul 2).integrable_norm_pow two_ne_zero).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only [bound]; rw [Real.norm_of_nonneg (by positivity)])
    have hlim_ae : ∀ᵐ x : ConfigSpace n ∂volume,
        Tendsto (fun R' : ℝ ↦ ‖cutoffAMinusFn n 0 R' T'ψ x - aMinusSector n T'ψ x‖ ^ 2)
          atTop (𝓝 0) := by
      filter_upwards [eventually_all.mpr hT'_int] with x hx
      have h_ev : ∀ᶠ R' : ℝ in atTop, x ∈ annulusBox n 0 R' ×ˢ (Set.univ : Set Vec3) := by
        let R₀ : ℝ := max (‖x.1‖ + 1) 1
        filter_upwards [eventually_ge_atTop R₀] with R' hR'
        rw [annulusBox_eq_ballBox_of_nonpos n le_rfl R']
        refine ⟨(mem_ballBox_iff n _ _).mpr fun j ↦ ?_, trivial⟩
        have h1 : ‖x.1 j‖ ≤ ‖x.1‖ := norm_le_pi_norm x.1 j
        have h2 : ‖x.1‖ + 1 ≤ R' := (le_max_left _ _).trans hR'
        linarith
      have hS_meas : ∀ (R' : ℝ) (l : Fin (n + 1)), MeasurableSet
          {q : Vec3 | (insertCoord l q x.1, x.2 - q) ∈
            annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)} := fun R' l ↦
        ((measurableSet_annulusBox (n + 1) 0 R').prod MeasurableSet.univ).preimage
          (by simp only [insertCoord_def]; fun_prop)
      have h_term : ∀ l : Fin (n + 1),
          Tendsto (fun R' : ℝ ↦ aMinusTerm n l
              ((annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)).indicator T'ψ) x)
            atTop (𝓝 (aMinusTerm n l T'ψ x)) := fun l ↦ by
        rw [aMinusTerm_apply]
        simp_rw [aMinusTerm_apply]
        refine tendsto_const_nhds.mul ?_
        have hrew : ∀ (R' : ℝ) (q : Vec3),
            (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
              (annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)).indicator T'ψ
                (insertCoord l q x.1, x.2 - q) =
            {q : Vec3 | (insertCoord l q x.1, x.2 - q) ∈
              annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)}.indicator
              (fun q ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * T'ψ (insertCoord l q x.1, x.2 - q)) q :=
          fun R' q ↦ by
            by_cases hq : (insertCoord l q x.1, x.2 - q) ∈
                annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)
            · have hqS : q ∈ {q : Vec3 | (insertCoord l q x.1, x.2 - q) ∈
                  annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)} := hq
              rw [Set.indicator_of_mem hq, Set.indicator_of_mem hqS]
            · have hqS : q ∉ {q : Vec3 | (insertCoord l q x.1, x.2 - q) ∈
                  annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)} := hq
              rw [Set.indicator_of_notMem hq, mul_zero, Set.indicator_of_notMem hqS]
        refine tendsto_integral_filter_of_dominated_convergence
          (fun q : Vec3 ↦ ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * T'ψ (insertCoord l q x.1, x.2 - q)‖)
          (Eventually.of_forall fun R' ↦
            ((hx l).indicator (hS_meas R' l)).aestronglyMeasurable.congr
              (Eventually.of_forall fun q ↦ (hrew R' q).symm))
          (Eventually.of_forall fun R' ↦ Eventually.of_forall fun q ↦ ?_)
          (hx l).norm (Eventually.of_forall fun q ↦ ?_)
        · rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (norm_nonneg _)
        · refine tendsto_const_nhds.congr' ?_
          let R₀ := max (‖x.1‖ + 1) (max (‖q‖ + 1) 1)
          filter_upwards [eventually_ge_atTop R₀] with R' hR'
          have hmem : (insertCoord l q x.1, x.2 - q) ∈
              annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3) := by
            rw [annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R']
            refine ⟨(mem_ballBox_iff (n + 1) _ _).mpr fun j ↦ ?_, trivial⟩
            by_cases hjl : j = l
            · subst hjl; dsimp only; rw [insertCoord_apply_self]
              have : ‖q‖ + 1 ≤ R' := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hR'
              linarith
            · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjl
              dsimp only; rw [insertCoord_apply_succAbove]
              have h1 : ‖x.1 j'‖ ≤ ‖x.1‖ := norm_le_pi_norm x.1 j'
              have : ‖x.1‖ + 1 ≤ R' := (le_max_left _ _).trans hR'
              linarith
          rw [Set.indicator_of_mem hmem]
      have hsec_lim : Tendsto (fun R' : ℝ ↦ cutoffAMinusFn n 0 R' T'ψ x)
          atTop (𝓝 (aMinusSector n T'ψ x)) := by
        have hsum_lim : ∀ s : Finset (Fin (n + 1)), Tendsto (fun R' : ℝ ↦ ∑ l ∈ s, aMinusTerm n l
            ((annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)).indicator T'ψ) x)
            atTop (𝓝 (∑ l ∈ s, aMinusTerm n l T'ψ x)) := fun s ↦ by
          induction s using Finset.cons_induction with
          | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
          | cons a s _ ih =>
            simp only [Finset.sum_cons]
            exact (h_term a).add ih
        have hsum_all := hsum_lim Finset.univ
        rw [← aMinusSector_apply] at hsum_all
        exact hsum_all.congr' (h_ev.mono fun R' hRx ↦ by
          dsimp only; rw [cutoffAMinusFn_apply, Set.indicator_of_mem hRx, aMinusSector_apply])
      have hsub := hsec_lim.sub_const (aMinusSector n T'ψ x)
      rw [sub_self] at hsub
      simpa using (hsub.norm.pow 2)
    have hint_eq : ∀ R' : ℝ, ‖cutoffAMinusLp n 0 R' T'ψ - target‖ ^ 2 =
        ∫ x : ConfigSpace n, ‖cutoffAMinusFn n 0 R' T'ψ x - aMinusSector n T'ψ x‖ ^ 2 := fun R' ↦ by
      rw [norm_sq_eq_integral_norm_sq_loc]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (cutoffAMinusLp n 0 R' T'ψ) target,
        coeFn_cutoffAMinusLp n 0 R' T'ψ,
        MemLp.coeFn_toLp (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).2]
        with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hbound_ae : ∀ᶠ R' : ℝ in atTop, ∀ᵐ x : ConfigSpace n ∂volume,
        ‖‖cutoffAMinusFn n 0 R' T'ψ x - aMinusSector n T'ψ x‖ ^ 2‖ ≤ bound x := by
      refine Eventually.of_forall fun R' ↦ ?_
      filter_upwards [eventually_all.mpr hT'_int] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle_tot : ‖aMinusSector n T'ψ x‖ ≤ F_tot x := by
        rw [aMinusSector_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [aMinusTerm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
        have hl1 := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hx l).norm.aestronglyMeasurable
        rw [hl1]
        refine le_of_eq (congrArg ENNReal.toReal (lintegral_congr fun q ↦ ?_))
        rw [ofReal_norm]
      have hS_meas : ∀ l : Fin (n + 1), MeasurableSet
          {q : Vec3 | (insertCoord l q x.1, x.2 - q) ∈
            annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)} := fun l ↦
        ((measurableSet_annulusBox (n + 1) 0 R').prod MeasurableSet.univ).preimage
          (by simp only [insertCoord_def]; fun_prop)
      have hcut_le : ‖cutoffAMinusFn n 0 R' T'ψ x‖ ≤ F_tot x := by
        rw [cutoffAMinusFn_apply]
        refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [aMinusSector_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [aMinusTerm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
        have hrew : ∀ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
            (annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)).indicator T'ψ
              (insertCoord l q x.1, x.2 - q)‖ =
            ‖{q : Vec3 | (insertCoord l q x.1, x.2 - q) ∈
              annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)}.indicator
              (fun q ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
                T'ψ (insertCoord l q x.1, x.2 - q)) q‖ := fun q ↦ by
          by_cases hq : (insertCoord l q x.1, x.2 - q) ∈
              annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)
          · have hqS : q ∈ {q : Vec3 | (insertCoord l q x.1, x.2 - q) ∈
                annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)} := hq
            rw [Set.indicator_of_mem hq, Set.indicator_of_mem hqS]
          · have hqS : q ∉ {q : Vec3 | (insertCoord l q x.1, x.2 - q) ∈
                annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)} := hq
            rw [Set.indicator_of_notMem hq, mul_zero, Set.indicator_of_notMem hqS]
        have hint_le : (∫ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
              (annulusBox (n + 1) 0 R' ×ˢ (Set.univ : Set Vec3)).indicator T'ψ
                (insertCoord l q x.1, x.2 - q)‖) ≤
            ∫ q : Vec3, ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
              T'ψ (insertCoord l q x.1, x.2 - q)‖ := by
          simp_rw [hrew]
          exact integral_mono ((hx l).indicator (hS_meas l)).norm (hx l).norm
            (fun q ↦ norm_indicator_le_norm_self _ _)
        refine hint_le.trans ?_
        have hl1 := integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hx l).norm.aestronglyMeasurable
        rw [hl1]
        refine le_of_eq (congrArg ENNReal.toReal (lintegral_congr fun q ↦ ?_))
        rw [ofReal_norm]
      have htri : ‖cutoffAMinusFn n 0 R' T'ψ x - aMinusSector n T'ψ x‖ ≤ 2 * F_tot x :=
        (norm_sub_le _ _).trans (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    simp_rw [hint_eq]
    have haesm_diff : ∀ R' : ℝ, AEStronglyMeasurable (fun x : ConfigSpace n ↦
        ‖cutoffAMinusFn n 0 R' T'ψ x - aMinusSector n T'ψ x‖ ^ 2) volume := fun R' ↦
      (((Lp.aestronglyMeasurable (cutoffAMinusLp n 0 R' T'ψ)).sub
        (Lp.aestronglyMeasurable target)).congr
        ((coeFn_cutoffAMinusLp n 0 R' T'ψ).sub
          (MemLp.coeFn_toLp (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).2))).norm.pow 2
    simpa using tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall haesm_diff) hbound_ae hbound_int hlim_ae
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim).congr fun R' ↦
    Real.sqrt_sq (norm_nonneg _)

/-- For every $\psi \in V$, $n \in \mathbb{N}$, and $R \in \mathbb{R}$, the localized cutoff
annihilation operators $1_{B_{R,3}^n \times \mathbb{R}^3} \hat A^{(0, R')-}_{n+1} \psi_{n+1}$
converge in $L^2$ to $1_{B_{R,3}^n \times \mathbb{R}^3} \hat A^-_{n+1} \psi_{n+1}$ as
$R' \to \infty$. -/
theorem tendsto_projBoxSector_cutoffAMinusLp_ballBox_of_inDomainV {ψ : FockHilbert}
    (hψ : inDomainV ψ) (n : ℕ) (R : ℝ) :
    Tendsto (fun R' : ℝ ↦ projBoxSector (ballBox n R ×ˢ (Set.univ : Set Vec3))
        ((measurableSet_ballBox n R).prod MeasurableSet.univ)
        (cutoffAMinusLp n 0 R' (ψ (n + 1))))
      atTop
      (𝓝 ((memLp_indicator_ballBox_aMinusSector_of_inDomainV hψ n R).toLp
        ((ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator (aMinusSector n (ψ (n + 1)))))) := by
  let S : Set (ConfigSpace n) := ballBox n R ×ˢ (Set.univ : Set Vec3)
  let hS : MeasurableSet S := (measurableSet_ballBox n R).prod MeasurableSet.univ
  let P := projBoxSector S hS
  let T'ψ := projTComplSector (n + 1) (ψ (n + 1))
  let Tψ := projTSector (n + 1) (ψ (n + 1))
  have hT'_int := (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).1
  have hT_int : ∀ i : Fin (n + 1), ∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * Tψ (insertCoord i q x.1, x.2 - q)) volume := fun i ↦ by
    filter_upwards [ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV hψ n i,
      hT'_int i, ae_ae_of_ae_prod
        ((measurePreserving_insertCoord_sub i).quasiMeasurePreserving.ae_eq_comp
          (ae_coeFn_sector_split (ψ (n + 1))))] with x htot hT' hsum
    refine (htot.sub hT').congr ?_
    filter_upwards [hsum] with q hq
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply] at hq ⊢
    rw [hq]; ring
  let targ' : SectorHilbert n := P ((memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).2.toLp
    (aMinusSector n T'ψ))
  have htarg'_ae : (targ' : ConfigSpace n → ℂ) =ᵐ[volume] S.indicator (aMinusSector n T'ψ) :=
    (coeFn_projBoxSector S hS _).trans
      ((MemLp.coeFn_toLp (memLp_aMinusSector_projTComplSector_of_inDomainV hψ n).2).indicator)
  have hlim' : Tendsto (fun R' : ℝ ↦ P (cutoffAMinusLp n 0 R' T'ψ)) atTop (𝓝 targ') :=
    P.continuous.continuousAt.tendsto.comp (tendsto_cutoffAMinusLp_zero_projTComplSector hψ n)
  let R₀ := max R (Real.exp (Real.exp ((n + 1 : ℕ) : ℝ) * (max R 0 ^ 2 + 1) ^ (2 * n)))
  let targT : SectorHilbert n := P (cutoffAMinusLp n 0 R₀ Tψ)
  have htargT_ae : (targT : ConfigSpace n → ℂ) =ᵐ[volume] S.indicator (aMinusSector n Tψ) := by
    have hae1 : (cutoffAMinusLp n 0 R₀ Tψ : ConfigSpace n → ℂ) =ᵐ[volume]
        cutoffAMinusFn n 0 R₀ (indicatorT (n + 1) (ψ (n + 1))) :=
      (coeFn_cutoffAMinusLp n 0 R₀ Tψ).trans
        (cutoffAMinusFn_congr_ae 0 R₀ (coeFn_projTSector (n + 1) (ψ (n + 1))))
    have hae2 : S.indicator (aMinusSector n (indicatorT (n + 1) (ψ (n + 1)))) =ᵐ[volume]
        S.indicator (aMinusSector n Tψ) :=
      (aMinusSector_congr_ae (coeFn_projTSector (n + 1) (ψ (n + 1))).symm).indicator
    exact (coeFn_projBoxSector S hS _).trans
      (hae1.indicator.trans ((EventuallyEq.of_eq
        (indicator_ballBox_cutoffAMinusFn_indicatorT_eq R R₀ le_rfl (ψ (n + 1)))).trans hae2))
  have hlimT : Tendsto (fun R' : ℝ ↦ P (cutoffAMinusLp n 0 R' Tψ)) atTop (𝓝 targT) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R' hR'
    apply Lp.ext
    have hae_l : (P (cutoffAMinusLp n 0 R₀ Tψ) : ConfigSpace n → ℂ) =ᵐ[volume]
        S.indicator (cutoffAMinusFn n 0 R₀ (indicatorT (n + 1) (ψ (n + 1)))) :=
      (coeFn_projBoxSector S hS _).trans
        ((coeFn_cutoffAMinusLp n 0 R₀ Tψ).trans
          (cutoffAMinusFn_congr_ae 0 R₀ (coeFn_projTSector (n + 1) (ψ (n + 1))))).indicator
    have hae_r : (P (cutoffAMinusLp n 0 R' Tψ) : ConfigSpace n → ℂ) =ᵐ[volume]
        S.indicator (cutoffAMinusFn n 0 R' (indicatorT (n + 1) (ψ (n + 1)))) :=
      (coeFn_projBoxSector S hS _).trans
        ((coeFn_cutoffAMinusLp n 0 R' Tψ).trans
          (cutoffAMinusFn_congr_ae 0 R' (coeFn_projTSector (n + 1) (ψ (n + 1))))).indicator
    exact hae_l.trans ((EventuallyEq.of_eq
      ((indicator_ballBox_cutoffAMinusFn_indicatorT_eq R R₀ le_rfl (ψ (n + 1))).trans
        (indicator_ballBox_cutoffAMinusFn_indicatorT_eq R R' hR' (ψ (n + 1))).symm)).trans
      hae_r.symm)
  have htarg_sum : targ' + targT =
      (memLp_indicator_ballBox_aMinusSector_of_inDomainV hψ n R).toLp
        (S.indicator (aMinusSector n (ψ (n + 1)))) := by
    apply Lp.ext
    have hae_sec := (aMinusSector_congr_ae (ae_coeFn_sector_split (ψ (n + 1)))).trans
      (aMinusSector_add_ae hT'_int hT_int)
    filter_upwards [Lp.coeFn_add targ' targT, htarg'_ae, htargT_ae,
      MemLp.coeFn_toLp (memLp_indicator_ballBox_aMinusSector_of_inDomainV hψ n R),
      hae_sec] with x hadd h1 h2 h3 hxsec
    rw [hadd, Pi.add_apply, h1, h2]
    change _ = S.indicator (aMinusSector n (ψ (n + 1))) x at h3
    rw [h3]
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS, hxsec, Pi.add_apply]; rfl
    · simp only [Set.indicator_of_notMem hxS, add_zero]
  rw [← htarg_sum]
  refine (hlim'.add hlimT).congr fun R' ↦ ?_
  have hsplit : ψ (n + 1) = T'ψ + Tψ := (projTComplSector_add_projTSector (n + 1) (ψ (n + 1))).symm
  rw [← map_add, ← map_add, ← hsplit]

/-- For every $\psi \in V$, $n \in \mathbb{N}$, $R \in \mathbb{R}$, and test vector $g$ supported
almost everywhere on $B_{R,3}^n \times \mathbb{R}^3$,
$\langle \hat A^{(0, R')-}_{n+1} \psi_{n+1} \mid g \rangle \to
\langle 1_{B_{R,3}^n \times \mathbb{R}^3} \hat A^-_{n+1} \psi_{n+1} \mid g \rangle$ as
$R' \to \infty$. -/
theorem tendsto_inner_cutoffAMinusLp_ballBox_of_inDomainV {ψ : FockHilbert} (hψ : inDomainV ψ)
    (n : ℕ) (R : ℝ) {g : SectorHilbert n}
    (hg : (ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator (g : ConfigSpace n → ℂ) =ᵐ[volume] g) :
    Tendsto (fun R' : ℝ ↦ inner ℂ (cutoffAMinusLp n 0 R' (ψ (n + 1))) g) atTop
      (𝓝 (inner ℂ ((memLp_indicator_ballBox_aMinusSector_of_inDomainV hψ n R).toLp
        ((ballBox n R ×ˢ (Set.univ : Set Vec3)).indicator (aMinusSector n (ψ (n + 1))))) g)) := by
  let S : Set (ConfigSpace n) := ballBox n R ×ˢ (Set.univ : Set Vec3)
  let hS : MeasurableSet S := (measurableSet_ballBox n R).prod MeasurableSet.univ
  have hcont : Tendsto (fun R' : ℝ ↦
      inner ℂ (projBoxSector S hS (cutoffAMinusLp n 0 R' (ψ (n + 1)))) g) atTop
      (𝓝 (inner ℂ ((memLp_indicator_ballBox_aMinusSector_of_inDomainV hψ n R).toLp
        (S.indicator (aMinusSector n (ψ (n + 1))))) g)) :=
    (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp
      (tendsto_projBoxSector_cutoffAMinusLp_ballBox_of_inDomainV hψ n R)
  refine hcont.congr fun R' ↦ ?_
  exact inner_projBoxSector_left_of_ae S hS (cutoffAMinusLp n 0 R' (ψ (n + 1))) hg

end Papers.arxiv_2311_12870
end
end
