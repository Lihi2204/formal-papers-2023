module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Brown, "An estimate arising in
   scattering theory", arXiv:2303.17501, https://arxiv.org/abs/2303.17501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17501.ScatteringOperatorEstimate

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Complex.Euclidean.Plane
import TauCeti.Analysis.Complex.Pompeiu.Disc.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Density Extension and Main $L^p(\mathbb{C})$ Estimates (`Theorem 1` / `\label{Main}`)

This module completes the formalization of R. M. Brown, *An estimate arising in scattering theory*
(`arXiv:2303.17501v1`), under standard Lean axioms. Starting from the smooth-data estimate
`abOperator_eLpNorm_le_of_contDiff_hasCompactSupport`, it extends the unified
$L^{\tilde p}(\Omega) \to L^p(\mathbb{C})$ bound to arbitrary functions by $C_c^\infty(\mathbb{C})$
density and Fatou's lemma, deduces both inequalities of `Theorem 1`, verifies
joint intended-domain non-vacuity on the unit disc at `k = 1`, and proves that the nonzero
frequency assumption `k ≠ 0` is sharp.

## Main declarations

* `Papers.arxiv_2303_17501.abOperator_eLpNorm_le_rpow_pair`: unified
  `L^{\tilde p}(\Omega) \to L^p(\mathbb{C})` estimate for `abOperator Ω k`
  (`1 < \tilde p < 2`, `1/p = 1/\tilde p - 1/2`, `k \ne 0`).
* `Papers.arxiv_2303_17501.scatteringOperator_eLpNorm_le_of_gt_two`: main unweighted
  `L^p(\mathbb{C}) \to L^p(\mathbb{C})` estimate (`2 < p < \infty`, `Theorem 1`).
* `Papers.arxiv_2303_17501.scatteringOperator_memLp_and_norm_le_of_gt_two`: `MemLp` and
  real-norm formulation of `scatteringOperator_eLpNorm_le_of_gt_two`.
* `Papers.arxiv_2303_17501.scatteringOperator_weighted_eLpNorm_le_of_le_two`: main
  Japanese-bracket weighted bound
  `L^p(\mathbb{C}) \to \langle \cdot \rangle^\varepsilon L^p(\mathbb{C})`
  (`1 < p \le 2`, `\varepsilon > 2/p - 1`).
* `Papers.arxiv_2303_17501.scatteringOperator_weighted_memLp_and_norm_le_of_le_two`: `MemLp` and
  real-norm formulation of `scatteringOperator_weighted_eLpNorm_le_of_le_two`.
* `Papers.arxiv_2303_17501.scatteringOperator_main_estimates`: combined statement of
  `Theorem 1` (`\label{Main}`, `arXiv:2303.17501v1`, lines 95–103).
* `Papers.arxiv_2303_17501.scatteringOperator_unitDisc_joint_sanity`: joint intended-domain
  witness on the unit disc at `k = 1`.
* `Papers.arxiv_2303_17501.abOperator_zero_freq_unitBall_const_one_exterior`: exact exterior
  cancellation of `abOperator` at zero frequency `k = 0` on the unit disc.

## Source correspondence

* Density argument and unified `L^{\tilde p}(\Omega) \to L^p(\mathbb{C})` bound
  (`arXiv:2303.17501v1`, line 142 and lines 186–205): `abOperator_eLpNorm_le_rpow_pair`.
* Main `Theorem 1` (`\label{Main}`, lines 95–103 and 199–205):
  `scatteringOperator_eLpNorm_le_of_gt_two`, `scatteringOperator_weighted_eLpNorm_le_of_le_two`,
  `scatteringOperator_main_estimates`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17501

open MeasureTheory Metric Set Filter Complex TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Real Topology ContDiff

/-! ### Section 1: Density extension to $L^{\tilde p}(\Omega) \to L^p(\mathbb{C})$ -/

private lemma abOperator_indicator_eq (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (k : ℂ) (u : ℂ → ℂ) :
    abOperator Ω k (Ω.indicator u) = abOperator Ω k u := by
  funext z
  rw [abOperator_def Ω k (Ω.indicator u) z, abOperator_def Ω k u z]
  congr 1
  refine setIntegral_congr_ae hΩ (ae_of_all _ fun ζ _ ↦ ?_)
  congr 1
  refine setIntegral_congr_ae hΩ (ae_of_all _ fun w hwΩ ↦ ?_)
  simp [Set.indicator_of_mem hwΩ]

/-- **Unified `L^{\tilde p}(\Omega) \to L^p(\mathbb{C})` estimate for `abOperator Ω k`**
(`1 < \tilde p < 2`, `1 / p = 1 / \tilde p - 1 / 2`, `k \ne 0`), extended from
`C_c^\infty(\mathbb{C})` to all functions `u : \mathbb{C} \to \mathbb{C}` by smooth density and
Fatou's lemma (`arXiv:2303.17501v1`, line 142 and lines 186–205). -/
theorem abOperator_eLpNorm_le_rpow_pair {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {p_tilde p : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hpq : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ → ℂ,
      eLpNorm (abOperator Ω k u) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
  have hp_tilde_pos : 0 < p_tilde := zero_lt_one.trans hp1
  have hp_pos : 0 < p :=
    one_div_pos.mp (by rw [hpq, sub_pos]; exact one_div_lt_one_div_of_lt hp_tilde_pos hp2)
  have hp_gt2 : 2 < p := by
    have h1 : 1 / p_tilde < 1 := (div_lt_one hp_tilde_pos).mpr hp1
    exact (one_div_lt_one_div hp_pos two_pos).mp (by linarith)
  have hpt_enn_gt1 : 1 < ENNReal.ofReal p_tilde := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp1
  have : Fact (1 ≤ ENNReal.ofReal p_tilde) := ⟨hpt_enn_gt1.le⟩
  obtain ⟨C, hC_pos, hsmooth⟩ :=
    abOperator_eLpNorm_le_of_contDiff_hasCompactSupport hΩ_bdd hΩ_lip hk hp1 hp2 hpq
  obtain ⟨C_HLS, hC_HLS_pos, hHLS⟩ := rieszPotentialOp_memLp_and_norm_le hp1 hp2 hpq
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  by_cases hu_mem : MemLp (Ω.indicator u) (ENNReal.ofReal p_tilde) volume
  · have hex_seq : ∀ n : ℕ, ∃ u_n : ℂ → ℂ, HasCompactSupport u_n ∧ ContDiff ℝ ∞ u_n ∧
        eLpNorm (Ω.indicator u - u_n) (ENNReal.ofReal p_tilde) volume ≤
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := fun n ↦
      MemLp.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top Fact.out hu_mem
        (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)
    choose u_n hu_n_cpt hu_n_cd hu_n_dist using hex_seq
    have hind_diff_le : ∀ n : ℕ,
        eLpNorm (Ω.indicator (u - u_n n)) (ENNReal.ofReal p_tilde) volume ≤
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := fun n ↦ by
      have heq_ind : Ω.indicator (u - u_n n) = Ω.indicator u - Ω.indicator (u_n n) := by
        ext ζ; by_cases hζΩ : ζ ∈ Ω <;> simp [Set.indicator, hζΩ]
      have hasm : AEStronglyMeasurable (Ω.indicator (u - u_n n)) volume := by
        rw [heq_ind]
        exact hu_mem.aestronglyMeasurable.sub
          ((hu_n_cd n).continuous.aestronglyMeasurable.indicator hΩ_lip.isOpen.measurableSet)
      refine (eLpNorm_mono_eNorm hasm fun ζ ↦ ?_).trans (hu_n_dist n)
      by_cases hζΩ : ζ ∈ Ω
      · simp [Set.indicator_of_mem hζΩ]
      · simp [Set.indicator_of_notMem hζΩ]
    let p' : ℝ := p / (p - 1)
    have hp_sub1 : 0 < p - 1 := by linarith
    have hp_conj : Real.HolderConjugate p' p := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp [p']; rw [one_lt_div hp_sub1]; linarith, ?_⟩
      dsimp [p']; field_simp [hp_pos.ne', hp_sub1.ne']; ring
    have hp'_gt1 : 1 < p' := hp_conj.lt
    have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
    have hp'_lt2 : p' < 2 := by
      dsimp [p']; rw [div_lt_iff₀ hp_sub1]; linarith
    have hpq_enn : ENNReal.HolderTriple (ENNReal.ofReal p') (ENNReal.ofReal p) 1 := ⟨by
      rw [← ENNReal.ofReal_inv_of_pos hp'_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp'_pos.le) (inv_nonneg.mpr hp_pos.le),
        inv_one, hp_conj.inv_add_inv_eq_one, ENNReal.ofReal_one]⟩
    have hpointwise : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ abOperator Ω k (u_n n) z) atTop
        (𝓝 (abOperator Ω k u z)) := by
      intro z
      obtain ⟨R_z, hR_z⟩ := hΩ_bdd.closure.subset_closedBall z
      let R₀ : ℝ := max R_z 1
      have hR₀_pos : 0 < R₀ := by positivity
      let K_z : ℂ → ℝ := (closedBall z R₀).indicator (fun ζ ↦ ‖z - ζ‖⁻¹)
      have hKz_mem : MemLp K_z (ENNReal.ofReal p') volume := by
        rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
          (ENNReal.ofReal_pos.mpr hp'_pos).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp'_pos.le]
        · have hpow : ∀ ζ : ℂ, ‖K_z ζ‖ₑ ^ p' =
              (closedBall z R₀).indicator (fun ζ ↦ ENNReal.ofReal (‖z - ζ‖ ^ (-p'))) ζ := by
            intro ζ
            by_cases hζ : ζ ∈ closedBall z R₀
            · dsimp [K_z]
              rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ,
                Real.eNorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg _))]
              rcases eq_or_lt_of_le (norm_nonneg (z - ζ)) with h0 | hpos
              · rw [← h0, inv_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp'_pos,
                  Real.zero_rpow (by linarith), ENNReal.ofReal_zero]
              · rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le,
                  ← Real.rpow_neg hpos.le]
            · dsimp [K_z]
              rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, eNorm_zero,
                ENNReal.zero_rpow_of_pos hp'_pos]
          simp_rw [hpow]
          rw [lintegral_indicator measurableSet_closedBall]
          have hint_loc : IntegrableOn (fun ζ : ℂ ↦ ‖z - ζ‖ ^ (-p')) (closedBall z R₀) volume := by
            have hshift : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-p')) (closedBall 0 R₀) volume := by
              have hb : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-p')) (ball (0 : ℂ) (R₀ + 1)) volume := by
                refine TauCeti.integrableOn_norm_rpow_ball ?_
                rw [Complex.finrank_real_complex]
                push_cast; linarith
              exact hb.mono_set (closedBall_subset_ball (by linarith))
            have hmp : MeasurePreserving (fun ζ : ℂ ↦ z + -ζ) volume volume :=
              (MeasureTheory.measurePreserving_add_left volume z).comp
                (Measure.measurePreserving_neg volume)
            have hemb : MeasurableEmbedding (fun ζ : ℂ ↦ z + -ζ) :=
              (Homeomorph.addLeft z).measurableEmbedding.comp (Homeomorph.neg ℂ).measurableEmbedding
            have hpre : (fun ζ : ℂ ↦ z + -ζ) ⁻¹' closedBall 0 R₀ = closedBall z R₀ := by
              ext ζ; simp [mem_closedBall, dist_eq_norm, ← sub_eq_add_neg, norm_sub_rev]
            have heq : (fun ζ : ℂ ↦ ‖z - ζ‖ ^ (-p')) =
                (fun w : ℂ ↦ ‖w‖ ^ (-p')) ∘ (fun ζ : ℂ ↦ z + -ζ) := by
              ext ζ; simp [sub_eq_add_neg]
            rw [heq, ← hpre]
            exact (hmp.integrableOn_comp_preimage hemb).mpr hshift
          have hfin := hint_loc.hasFiniteIntegral
          rw [hasFiniteIntegral_iff_eNorm] at hfin
          refine lt_of_le_of_lt (lintegral_mono fun ζ ↦ ?_) hfin
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
        · exact ((continuous_const.sub continuous_id).norm.measurable.inv.indicator
            measurableSet_closedBall).aestronglyMeasurable
      let C_Kz : ℝ := (eLpNorm K_z (ENNReal.ofReal p') volume).toReal
      obtain ⟨C_I1, hC_I1_pos, hI1⟩ := rieszPotential_one_eLpNorm_le hp1 hp2 hpq
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero
        (g := fun n : ℕ ↦ (4 * Real.pi ^ 2)⁻¹ * C_Kz * (C_I1 * (n + 1 : ℝ)⁻¹))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · have hdiff_mem : MemLp (Ω.indicator (u - u_n n)) (ENNReal.ofReal p_tilde) volume :=
          memLp_iff.mpr ((hind_diff_le n).trans_lt ENNReal.ofReal_lt_top)
        have hdom_inner (v : ℂ → ℂ)
            (hv_mem : MemLp (Ω.indicator v) (ENNReal.ofReal p_tilde) volume) :
            ∃ I_real : ℂ → ℝ,
              MemLp I_real (ENNReal.ofReal p) volume ∧
              (eLpNorm I_real (ENNReal.ofReal p) volume).toReal ≤
                C_I1 * (eLpNorm (Ω.indicator v) (ENNReal.ofReal p_tilde) volume).toReal ∧
              (∀ᵐ ζ : ℂ ∂volume, ‖innerConjCauchy k (Ω.indicator v) ζ‖ ≤ I_real ζ) ∧
              IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * scatteringPhase (-k) ζ *
                (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w))
                Ω volume ∧
              ∀ᵐ ζ : ℂ ∂volume,
                Integrable (fun w : ℂ ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ *
                  scatteringPhase k w * Ω.indicator v w) := by
          let I_enn : ℂ → ℝ≥0∞ := TauCeti.rieszPotential volume 1 (Ω.indicator v)
          have hI_meas : AEMeasurable I_enn volume :=
            aemeasurable_rieszPotential_one hv_mem.aestronglyMeasurable.aemeasurable.eNorm volume
          have hI_eLp : eLpNorm I_enn (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal C_I1 * eLpNorm (Ω.indicator v) (ENNReal.ofReal p_tilde) volume :=
            hI1 (Ω.indicator v)
          have hI_lt_top : eLpNorm I_enn (ENNReal.ofReal p) volume < (∞ : ℝ≥0∞) :=
            hI_eLp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_mem.eLpNorm_lt_top)
          have hp_enn_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
          have hI_ae_fin : ∀ᵐ ζ : ℂ ∂volume, I_enn ζ ≠ (∞ : ℝ≥0∞) := by
            have hlint_lt : ∫⁻ ζ : ℂ, I_enn ζ ^ p ∂volume < (∞ : ℝ≥0∞) := by
              have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne0 ENNReal.ofReal_ne_top
                hI_meas.aestronglyMeasurable
              rw [ENNReal.toReal_ofReal hp_pos.le] at heq
              simp_rw [eNorm_eq_self] at heq
              have hrpow_lt : (∫⁻ ζ : ℂ, I_enn ζ ^ p ∂volume) ^ (1 / p) < (∞ : ℝ≥0∞) :=
                heq ▸ hI_lt_top
              by_contra htop
              rw [not_lt, top_le_iff] at htop
              rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hrpow_lt
              exact lt_irrefl _ hrpow_lt
            filter_upwards [ae_lt_top' (hI_meas.pow_const p) hlint_lt.ne] with ζ hζ htop
            rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hζ
            exact lt_irrefl _ hζ
          let I_real : ℂ → ℝ := fun ζ ↦ (I_enn ζ).toReal
          have hIr_asm : AEStronglyMeasurable I_real volume :=
            hI_meas.ennreal_toReal.aestronglyMeasurable
          have hIr_enorm : (fun ζ ↦ ‖I_real ζ‖ₑ) =ᵐ[volume] I_enn := by
            filter_upwards [hI_ae_fin] with ζ hζ
            rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hζ]
          have hIr_eLp : eLpNorm I_real (ENNReal.ofReal p) volume =
              eLpNorm I_enn (ENNReal.ofReal p) volume := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne0 ENNReal.ofReal_ne_top hIr_asm,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne0 ENNReal.ofReal_ne_top
                hI_meas.aestronglyMeasurable]
            congr 1
            refine lintegral_congr_ae (hIr_enorm.mono fun ζ hζ ↦ ?_)
            change ‖I_real ζ‖ₑ ^ (ENNReal.ofReal p).toReal = ‖I_enn ζ‖ₑ ^ (ENNReal.ofReal p).toReal
            change ‖I_real ζ‖ₑ = I_enn ζ at hζ
            rw [hζ, eNorm_eq_self]
          have hIr_mem : MemLp I_real (ENNReal.ofReal p) volume :=
            memLp_iff.mpr (hIr_eLp.trans_lt hI_lt_top)
          have hIr_toReal : (eLpNorm I_real (ENNReal.ofReal p) volume).toReal ≤
              C_I1 * (eLpNorm (Ω.indicator v) (ENNReal.ofReal p_tilde) volume).toReal := by
            rw [hIr_eLp]
            have hfin : ENNReal.ofReal C_I1 *
                eLpNorm (Ω.indicator v) (ENNReal.ofReal p_tilde) volume ≠ (∞ : ℝ≥0∞) :=
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_mem.eLpNorm_lt_top).ne
            exact (ENNReal.toReal_mono hfin hI_eLp).trans_eq
              (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_I1_pos.le])
          have hJ_le_Ir : ∀ᵐ ζ : ℂ ∂volume, ‖innerConjCauchy k (Ω.indicator v) ζ‖ ≤ I_real ζ := by
            filter_upwards [hI_ae_fin] with ζ hζ
            have h1 : ‖innerConjCauchy k (Ω.indicator v) ζ‖ₑ ≤ I_enn ζ := by
              dsimp [I_enn]
              rw [innerConjCauchy_def k (Ω.indicator v) ζ,
                TauCeti.rieszPotential_def volume 1 (Ω.indicator v) ζ]
              refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
              filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ζ)] with w hw
              have hzw : ζ ≠ w := Ne.symm hw
              have hne : starRingEnd ℂ ζ - starRingEnd ℂ w ≠ 0 :=
                sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne hzw)
              rw [eNorm_mul, eNorm_mul, ← ofReal_norm (scatteringPhase k w), norm_scatteringPhase,
                ENNReal.ofReal_one, mul_one, eNorm_inv hne, ← map_sub,
                ← ofReal_norm (starRingEnd ℂ _), Complex.norm_conj, ofReal_norm,
                Complex.finrank_real_complex]
              norm_num [ENNReal.rpow_neg_one]
            rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
              ENNReal.ofReal_toReal hζ]
            exact h1
          have hasm_J : AEStronglyMeasurable (fun ζ ↦ ∫ w in Ω,
              (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w) volume := by
            have heq : (fun ζ ↦ ∫ w in Ω,
                (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w) =
                innerConjCauchy k (Ω.indicator v) :=
              funext fun ζ ↦ (innerConjCauchy_indicator_eq Ω hΩ_lip.isOpen.measurableSet k v ζ).symm
            rw [heq]
            have hJ_mk : AEStronglyMeasurable (fun ζ ↦ ∫ w : ℂ,
                (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w *
                  hv_mem.aestronglyMeasurable.mk (Ω.indicator v) w) volume := by
              have hk : StronglyMeasurable (fun p : ℂ × ℂ ↦
                  (starRingEnd ℂ p.1 - starRingEnd ℂ p.2)⁻¹ * scatteringPhase k p.2 *
                    hv_mem.aestronglyMeasurable.mk (Ω.indicator v) p.2) :=
                (((Complex.continuous_conj.comp continuous_fst).sub
                  (Complex.continuous_conj.comp continuous_snd)).measurable.inv.mul
                  ((contDiff_scatteringPhase k (n := 0)).continuous.measurable.comp
                    measurable_snd)).stronglyMeasurable.mul
                  (hv_mem.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
                    measurable_snd)
              exact hk.integral_prod_right'.aestronglyMeasurable
            refine hJ_mk.congr (ae_of_all _ fun ζ ↦ ?_)
            rw [innerConjCauchy_def k (Ω.indicator v) ζ]
            exact integral_congr_ae
              (hv_mem.aestronglyMeasurable.ae_eq_mk.symm.mono fun w hw ↦ by dsimp only; rw [hw])
          have hasm_tot : AEStronglyMeasurable (fun ζ ↦ (z - ζ)⁻¹ * scatteringPhase (-k) ζ *
              (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w))
              (volume.restrict Ω) := by
            have hasm1 : AEStronglyMeasurable
                (fun ζ ↦ (z - ζ)⁻¹ * scatteringPhase (-k) ζ) volume :=
              Measurable.aestronglyMeasurable
                ((continuous_const.sub continuous_id).measurable.inv.mul
                  (contDiff_scatteringPhase (-k) (n := 0)).continuous.measurable)
            exact (hasm1.mul hasm_J).restrict
          have hprod : Integrable (fun ζ ↦ K_z ζ * I_real ζ) :=
            memLp_one_iff_integrable.mp (MemLp.fun_mul hKz_mem hIr_mem (hpqr := hpq_enn))
          have hint_tot : IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * scatteringPhase (-k) ζ *
              (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w))
              Ω volume := by
            refine Integrable.mono' hprod.integrableOn hasm_tot ?_
            filter_upwards [ae_restrict_mem hΩ_lip.isOpen.measurableSet, ae_restrict_of_ae hJ_le_Ir]
              with ζ hζΩ hJζ
            have hζ_cb : ζ ∈ closedBall z R₀ := by
              have h1 := hR_z (subset_closure hζΩ)
              rw [mem_closedBall] at h1 ⊢
              dsimp [R₀]; linarith [le_max_left R_z 1]
            rw [norm_mul, norm_mul, norm_scatteringPhase, mul_one, norm_inv]
            dsimp [K_z]
            rw [Set.indicator_of_mem hζ_cb,
              ← innerConjCauchy_indicator_eq Ω hΩ_lip.isOpen.measurableSet k v ζ]
            exact mul_le_mul_of_nonneg_left hJζ (inv_nonneg.mpr (norm_nonneg _))
          have hae_int_inner : ∀ᵐ ζ : ℂ ∂volume,
              Integrable (fun w : ℂ ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ *
                scatteringPhase k w * Ω.indicator v w) := by
            filter_upwards [hI_ae_fin] with ζ hζ
            have hasm1 : AEStronglyMeasurable
                (fun w : ℂ ↦ (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w)
                volume :=
              Measurable.aestronglyMeasurable
                ((continuous_const.sub Complex.continuous_conj).measurable.inv.mul
                  (contDiff_scatteringPhase k (n := 0)).continuous.measurable)
            have hasm : AEStronglyMeasurable (fun w : ℂ ↦
                (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * Ω.indicator v w)
                volume :=
              hasm1.mul hv_mem.aestronglyMeasurable
            refine ⟨hasm, ?_⟩
            rw [hasFiniteIntegral_iff_eNorm]
            calc ∫⁻ w : ℂ, ‖(starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w *
                  Ω.indicator v w‖ₑ
                = I_enn ζ := by
                  dsimp [I_enn]
                  rw [TauCeti.rieszPotential_def volume 1 (Ω.indicator v) ζ]
                  refine lintegral_congr_ae ?_
                  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ζ)] with w hw
                  have hzw : ζ ≠ w := Ne.symm hw
                  have hne : starRingEnd ℂ ζ - starRingEnd ℂ w ≠ 0 :=
                    sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne hzw)
                  rw [eNorm_mul, eNorm_mul, ← ofReal_norm (scatteringPhase k w),
                    norm_scatteringPhase, ENNReal.ofReal_one, mul_one, eNorm_inv hne, ← map_sub,
                    ← ofReal_norm (starRingEnd ℂ _), Complex.norm_conj, ofReal_norm,
                    Complex.finrank_real_complex]
                  norm_num [ENNReal.rpow_neg_one]
              _ < (∞ : ℝ≥0∞) := lt_top_iff_ne_top.mpr hζ
          exact ⟨I_real, hIr_mem, hIr_toReal, hJ_le_Ir, hint_tot, hae_int_inner⟩
        obtain ⟨-, -, -, -, hint_u, hae_int_u⟩ := hdom_inner u hu_mem
        obtain ⟨-, -, -, -, hint_un, hae_int_un⟩ := hdom_inner (u_n n)
          (((hu_n_cd n).continuous.memLp_of_hasCompactSupport (hu_n_cpt n)).indicator
            hΩ_lip.isOpen.measurableSet.nullMeasurableSet)
        obtain ⟨I_diff, hId_mem, hId_toReal, hJ_diff_le, -, -⟩ := hdom_inner (u - u_n n) hdiff_mem
        have hsub_ab : abOperator Ω k u z - abOperator Ω k (u_n n) z =
            abOperator Ω k (u - u_n n) z := by
          rw [abOperator_def Ω k u z, abOperator_def Ω k (u_n n) z,
            abOperator_def Ω k (u - u_n n) z, ← mul_sub, ← integral_sub hint_u hint_un]
          congr 1
          refine setIntegral_congr_ae hΩ_lip.isOpen.measurableSet ?_
          filter_upwards [hae_int_u, hae_int_un] with ζ hiu hiun _
          rw [← innerConjCauchy_indicator_eq Ω hΩ_lip.isOpen.measurableSet k u ζ,
            ← innerConjCauchy_indicator_eq Ω hΩ_lip.isOpen.measurableSet k (u_n n) ζ,
            ← innerConjCauchy_indicator_eq Ω hΩ_lip.isOpen.measurableSet k (u - u_n n) ζ,
            innerConjCauchy_def k (Ω.indicator u) ζ, innerConjCauchy_def k (Ω.indicator (u_n n)) ζ,
            innerConjCauchy_def k (Ω.indicator (u - u_n n)) ζ, ← mul_sub, ← integral_sub hiu hiun]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          by_cases hwΩ : w ∈ Ω
          · simp [Set.indicator_of_mem hwΩ]; ring
          · simp [Set.indicator_of_notMem hwΩ]
        rw [norm_sub_rev, hsub_ab, abOperator_def Ω k (u - u_n n) z, norm_mul]
        have hpi_const : ‖(4 * (Real.pi : ℂ) ^ 2)⁻¹‖ = (4 * Real.pi ^ 2)⁻¹ := by
          rw [norm_inv, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
        rw [hpi_const, mul_assoc ((4 * Real.pi ^ 2)⁻¹)]
        refine mul_le_mul_of_nonneg_left (a := (4 * Real.pi ^ 2)⁻¹) ?_ (by positivity)
        have hprod_diff : Integrable (fun ζ ↦ K_z ζ * I_diff ζ) :=
          memLp_one_iff_integrable.mp (MemLp.fun_mul hKz_mem hId_mem (hpqr := hpq_enn))
        have hdom_int : ‖∫ ζ in Ω, (z - ζ)⁻¹ * scatteringPhase (-k) ζ *
            (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w *
              (u - u_n n) w)‖ ≤
            ∫ ζ : ℂ, K_z ζ * I_diff ζ := by
          rw [← integral_indicator hΩ_lip.isOpen.measurableSet]
          refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
            (Integrable.norm ?_) hprod_diff ?_)
          · obtain ⟨-, -, -, -, hint_d, -⟩ := hdom_inner (u - u_n n) hdiff_mem
            exact (integrable_indicator_iff hΩ_lip.isOpen.measurableSet).mpr hint_d
          · filter_upwards [hJ_diff_le] with ζ hJζ
            by_cases hζΩ : ζ ∈ Ω
            · have hζ_cb : ζ ∈ closedBall z R₀ := by
                have h1 := hR_z (subset_closure hζΩ)
                rw [mem_closedBall] at h1 ⊢
                dsimp [R₀]; linarith [le_max_left R_z 1]
              rw [Set.indicator_of_mem hζΩ, norm_mul, norm_mul, norm_scatteringPhase, mul_one,
                norm_inv,
                ← innerConjCauchy_indicator_eq Ω hΩ_lip.isOpen.measurableSet k (u - u_n n) ζ]
              dsimp [K_z]
              rw [Set.indicator_of_mem hζ_cb]
              exact mul_le_mul_of_nonneg_left hJζ (inv_nonneg.mpr (norm_nonneg _))
            · rw [Set.indicator_of_notMem hζΩ, norm_zero]
              exact mul_nonneg (Set.indicator_apply_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
                (le_trans (norm_nonneg _) hJζ)
        have hholder_diff : ∫ ζ : ℂ, K_z ζ * I_diff ζ ≤ C_Kz * (C_I1 * (n + 1 : ℝ)⁻¹) := by
          have hhold := eLpNorm_smul_le_mul_eLpNorm hKz_mem.aestronglyMeasurable
            hId_mem.aestronglyMeasurable (hpqr := hpq_enn)
          have h1_eq : eLpNorm (K_z • I_diff) 1 volume =
              ∫⁻ ζ, ‖K_z ζ * I_diff ζ‖ₑ := by
            have hsm : K_z • I_diff = fun ζ ↦ K_z ζ * I_diff ζ := rfl
            rw [hsm]
            exact eLpNorm_one_eq_lintegral_eNorm hprod_diff.aestronglyMeasurable
          rw [h1_eq] at hhold
          have hnonneg_ae : ∀ᵐ ζ : ℂ ∂volume, 0 ≤ K_z ζ * I_diff ζ :=
            hJ_diff_le.mono fun ζ hJζ ↦
              mul_nonneg (Set.indicator_apply_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
                (le_trans (norm_nonneg _) hJζ)
          rw [integral_eq_lintegral_of_nonneg_ae hnonneg_ae hprod_diff.aestronglyMeasurable]
          have hfin : eLpNorm K_z (ENNReal.ofReal p') volume *
              eLpNorm I_diff (ENNReal.ofReal p) volume ≠ (∞ : ℝ≥0∞) :=
            (ENNReal.mul_lt_top hKz_mem.eLpNorm_lt_top hId_mem.eLpNorm_lt_top).ne
          have htr1 : (∫⁻ ζ, ENNReal.ofReal (K_z ζ * I_diff ζ)).toReal ≤
              C_Kz * (eLpNorm I_diff (ENNReal.ofReal p) volume).toReal := by
            have hconv : (∫⁻ ζ, ENNReal.ofReal (K_z ζ * I_diff ζ)) =
                ∫⁻ ζ, ‖K_z ζ * I_diff ζ‖ₑ :=
              lintegral_congr_ae (hnonneg_ae.mono fun ζ hnn ↦ (Real.eNorm_eq_ofReal hnn).symm)
            rw [hconv]
            exact (ENNReal.toReal_mono hfin hhold).trans_eq
              (ENNReal.toReal_mul (a := eLpNorm K_z _ _) (b := eLpNorm I_diff _ _))
          have hId_le_n : (eLpNorm I_diff (ENNReal.ofReal p) volume).toReal ≤
              C_I1 * (n + 1 : ℝ)⁻¹ :=
            hId_toReal.trans (mul_le_mul_of_nonneg_left
              ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hind_diff_le n)).trans_eq
                (ENNReal.toReal_ofReal (by positivity))) hC_I1_pos.le)
          exact htr1.trans (mul_le_mul_of_nonneg_left hId_le_n ENNReal.toReal_nonneg)
        exact hdom_int.trans hholder_diff
      · have hinv : Tendsto (fun n : ℕ ↦ (4 * Real.pi ^ 2)⁻¹ * C_Kz * (C_I1 * (n + 1 : ℝ)⁻¹))
            atTop (𝓝 ((4 * Real.pi ^ 2)⁻¹ * C_Kz * (C_I1 * 0))) :=
          ((tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul
            C_I1).const_mul _
        simpa using hinv
    have hp_enn_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hasm_u : AEStronglyMeasurable (abOperator Ω k u) volume := by
      rw [← abOperator_indicator_eq Ω hΩ_lip.isOpen.measurableSet k u]
      exact aestronglyMeasurable_abOperator
        hΩ_lip.isOpen.measurableSet k hu_mem.aestronglyMeasurable
    have hasm_un : ∀ n : ℕ, AEStronglyMeasurable (abOperator Ω k (u_n n)) volume := fun n ↦
      aestronglyMeasurable_abOperator hΩ_lip.isOpen.measurableSet k
        (hu_n_cd n).continuous.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne0 ENNReal.ofReal_ne_top hasm_u,
      ENNReal.toReal_ofReal hp_pos.le]
    have hfatou : ∫⁻ z : ℂ, ‖abOperator Ω k u z‖ₑ ^ p ∂volume ≤
        liminf (fun n : ℕ ↦ ∫⁻ z : ℂ, ‖abOperator Ω k (u_n n) z‖ₑ ^ p ∂volume) atTop := by
      have hpt_lim : ∀ z : ℂ, ‖abOperator Ω k u z‖ₑ ^ p =
          liminf (fun n : ℕ ↦ ‖abOperator Ω k (u_n n) z‖ₑ ^ p) atTop := by
        intro z
        have ht_nn : Tendsto (fun n : ℕ ↦ ‖abOperator Ω k (u_n n) z‖₊) atTop
            (𝓝 ‖abOperator Ω k u z‖₊) :=
          (continuous_nnNorm.tendsto _).comp (hpointwise z)
        have ht1 : Tendsto (fun n : ℕ ↦ ‖abOperator Ω k (u_n n) z‖ₑ) atTop
            (𝓝 ‖abOperator Ω k u z‖ₑ) :=
          ENNReal.tendsto_coe.mpr ht_nn
        have ht2 : Tendsto (fun n : ℕ ↦ ‖abOperator Ω k (u_n n) z‖ₑ ^ p) atTop
            (𝓝 (‖abOperator Ω k u z‖ₑ ^ p)) :=
          ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp ht1
        exact ht2.liminf_eq.symm
      simp_rw [hpt_lim]
      exact lintegral_liminf_le' fun n ↦ (hasm_un n).eNorm.pow_const p
    have hterm_le : ∀ n : ℕ,
        ∫⁻ z : ℂ, ‖abOperator Ω k (u_n n) z‖ₑ ^ p ∂volume ≤
          (ENNReal.ofReal C *
            (eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume +
              ENNReal.ofReal ((n + 1 : ℝ)⁻¹))) ^ p := fun n ↦ by
      have hn_bound := hsmooth (hu_n_cd n) (hu_n_cpt n)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_enn_ne0 ENNReal.ofReal_ne_top (hasm_un n),
        ENNReal.toReal_ofReal hp_pos.le] at hn_bound
      have hp_bound := ENNReal.rpow_le_rpow hn_bound hp_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hp_bound
      have htri_n : eLpNorm (Ω.indicator (u_n n)) (ENNReal.ofReal p_tilde) volume ≤
          eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume +
            ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
        have heq : Ω.indicator (u_n n) = Ω.indicator u - Ω.indicator (u - u_n n) := by
          ext ζ; by_cases hζΩ : ζ ∈ Ω <;> simp [Set.indicator, hζΩ]
        rw [heq]
        exact (eLpNorm_sub_le Fact.out).trans (by gcongr; exact hind_diff_le n)
      exact hp_bound.trans (ENNReal.rpow_le_rpow (mul_le_mul_right htri_n _) hp_pos.le)
    have h0_edist : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h0 := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      rwa [ENNReal.ofReal_zero] at h0
    have hadd0 : Tendsto (fun n : ℕ ↦
        eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume +
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop
        (𝓝 (eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume + 0)) :=
      Filter.Tendsto.add tendsto_const_nhds h0_edist
    rw [add_zero] at hadd0
    have hmul0 : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal C * (eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume +
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹))) atTop
        (𝓝 (ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume)) :=
      ENNReal.Tendsto.const_mul hadd0 (Or.inr ENNReal.ofReal_ne_top)
    have hrpow0 : Tendsto (fun n : ℕ ↦
        (ENNReal.ofReal C * (eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume +
          ENNReal.ofReal ((n + 1 : ℝ)⁻¹))) ^ p) atTop
        (𝓝 ((ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume) ^ p)) :=
      ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp hmul0
    have hlint_le : liminf (fun n : ℕ ↦ ∫⁻ z : ℂ, ‖abOperator Ω k (u_n n) z‖ₑ ^ p ∂volume) atTop ≤
        (ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume) ^ p :=
      (liminf_le_liminf (Eventually.of_forall hterm_le)).trans_eq hrpow0.liminf_eq
    calc (∫⁻ z : ℂ, ‖abOperator Ω k u z‖ₑ ^ p ∂volume) ^ (1 / p)
        ≤ ((ENNReal.ofReal C *
              eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (hfatou.trans hlint_le) (by positivity)
      _ = ENNReal.ofReal C * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  · have htop : eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume = (∞ : ℝ≥0∞) := by
      by_cases hasm : AEStronglyMeasurable (Ω.indicator u) volume
      · exact top_le_iff.mp (not_lt.mp fun hlt ↦ hu_mem (memLp_iff.mpr hlt))
      · exact eLpNorm_of_not_aestronglyMeasurable hasm
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top

/-! ### Section 2: Main estimates (`\label{Main}` of `arXiv:2303.17501v1`) -/

/-- **Main unweighted estimate (`\label{Main}`, first inequality)** of `arXiv:2303.17501v1`:
for any bounded planar Lipschitz domain `Ω ⊆ ℂ`, `k ≠ 0`, and `2 < p < ∞`, there exists `C > 0`
such that `‖AB u\|_{L^p(ℂ)} ≤ C ‖u\|_{L^p(ℂ)}` for every `u : ℂ → ℂ`. -/
theorem scatteringOperator_eLpNorm_le_of_gt_two {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ → ℂ,
      eLpNorm (abOperator Ω k u) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := by linarith
  let p_tilde : ℝ := 2 * p / (p + 2)
  have hpt_pos : 0 < p_tilde := by positivity
  have hpt_gt1 : 1 < p_tilde := by
    dsimp [p_tilde]; rw [one_lt_div (by linarith)]; linarith
  have hpt_lt2 : p_tilde < 2 := by
    dsimp [p_tilde]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hpq : 1 / p = 1 / p_tilde - 1 / 2 := by
    dsimp [p_tilde]
    have hp2_ne : p + 2 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hp2_ne]
    ring
  obtain ⟨C₁, hC₁_pos, hAB⟩ := abOperator_eLpNorm_le_rpow_pair hΩ_bdd hΩ_lip hk hpt_gt1 hpt_lt2 hpq
  have hvol_lt : volume Ω < (∞ : ℝ≥0∞) := hΩ_bdd.measure_lt_top
  let C_Ω : ℝ := (volume Ω).toReal ^ (1 / 2 : ℝ) + 1
  have hC_Ω_pos : 0 < C_Ω := by positivity
  refine ⟨C₁ * C_Ω, mul_pos hC₁_pos hC_Ω_pos, fun u ↦ ?_⟩
  by_cases hu_asm : AEStronglyMeasurable u volume
  · have hpt_le_p : ENNReal.ofReal p_tilde ≤ ENNReal.ofReal p :=
      ENNReal.ofReal_le_ofReal (by dsimp [p_tilde]; rw [div_le_iff₀ (by linarith)]; nlinarith)
    have hexp_eq :
        1 / (ENNReal.ofReal p_tilde).toReal - 1 / (ENNReal.ofReal p).toReal = 1 / 2 := by
      rw [ENNReal.toReal_ofReal hpt_pos.le, ENNReal.toReal_ofReal hp_pos.le, hpq]
      ring
    have hholder_Ω : eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume ≤
        ENNReal.ofReal C_Ω * eLpNorm u (ENNReal.ofReal p) volume := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ_lip.isOpen.measurableSet.nullMeasurableSet]
      have hres := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpt_le_p hu_asm.restrict
        (μ := volume.restrict Ω)
      rw [Measure.restrict_apply_univ, hexp_eq] at hres
      calc eLpNorm u (ENNReal.ofReal p_tilde) (volume.restrict Ω)
          ≤ eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) * (volume Ω) ^ (1 / 2 : ℝ) := hres
        _ = (volume Ω) ^ (1 / 2 : ℝ) * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) :=
            mul_comm _ _
        _ ≤ ENNReal.ofReal C_Ω * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) := by
            gcongr
            rw [← ENNReal.ofReal_toReal hvol_lt.ne,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
            exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
        _ ≤ ENNReal.ofReal C_Ω * eLpNorm u (ENNReal.ofReal p) volume :=
            mul_le_mul_right (eLpNorm_restrict_le _ _ _ _) _
    calc eLpNorm (abOperator Ω k u) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C₁ * eLpNorm (Ω.indicator u) (ENNReal.ofReal p_tilde) volume := hAB u
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C_Ω * eLpNorm u (ENNReal.ofReal p) volume) :=
          mul_le_mul_right hholder_Ω _
      _ = ENNReal.ofReal (C₁ * C_Ω) * eLpNorm u (ENNReal.ofReal p) volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁_pos.le]
  · rw [eLpNorm_of_not_aestronglyMeasurable hu_asm,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hC₁_pos hC_Ω_pos)).ne']
    exact le_top

/-- `MemLp` and real-norm formulation of `scatteringOperator_eLpNorm_le_of_gt_two` (`2 < p < ∞`). -/
theorem scatteringOperator_memLp_and_norm_le_of_gt_two {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℂ → ℂ}, MemLp u (ENNReal.ofReal p) volume →
      MemLp (abOperator Ω k u) (ENNReal.ofReal p) volume ∧
        (eLpNorm (abOperator Ω k u) (ENNReal.ofReal p) volume).toReal ≤
          C * (eLpNorm u (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨C, hC_pos, hAB⟩ := scatteringOperator_eLpNorm_le_of_gt_two hΩ_bdd hΩ_lip hk hp
  refine ⟨C, hC_pos, fun {u} hu ↦ ?_⟩
  have hb := hAB u
  have hlt : eLpNorm (abOperator Ω k u) (ENNReal.ofReal p) volume < (∞ : ℝ≥0∞) :=
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top)
  refine ⟨memLp_iff.mpr hlt, ?_⟩
  have hfin : ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) volume ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top).ne
  exact (ENNReal.toReal_mono hfin hb).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le])

/-- **Main Japanese-bracket weighted estimate (`\label{Main}`, second inequality)** of
`arXiv:2303.17501v1`: for any bounded planar Lipschitz domain `Ω ⊆ ℂ`, `k ≠ 0`, `1 < p ≤ 2`,
and `ε > 2 / p - 1`, there exists `C > 0` such that
`‖AB u\|_{\langle \cdot \rangle^\varepsilon L^p(ℂ)} ≤ C ‖u\|_{L^p(ℂ)}` for every `u : ℂ → ℂ`. -/
theorem scatteringOperator_weighted_eLpNorm_le_of_le_two {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {p ε : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hε : 2 / p - 1 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ → ℂ,
      weightedScatteringELpNorm ε (ENNReal.ofReal p) (abOperator Ω k u) ≤
        ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let δ : ℝ := min (1 / 2) (ε - (2 / p - 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  let inv_r : ℝ := max (1 / p - 1 / 2) (1 / 2 - δ / 4)
  have hinv_r_ge : 1 / p - 1 / 2 ≤ inv_r := le_max_left _ _
  have hinv_r_ge2 : 1 / 2 - δ / 4 ≤ inv_r := le_max_right _ _
  have hinv_r_pos : 0 < inv_r := by
    have : 0 < 1 / 2 - δ / 4 := by
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    linarith
  have hinv_r_lt_half : inv_r < 1 / 2 := by
    refine max_lt ?_ (by linarith)
    have h1 : 1 / p < 1 := (div_lt_one hp_pos).mpr hp1
    linarith
  let r : ℝ := inv_r⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hinv_r_pos
  have hr_gt2 : 2 < r := by
    dsimp [r]
    rw [show (2 : ℝ) = ((1 / 2 : ℝ))⁻¹ by norm_num]
    exact inv_strictAnti₀ hinv_r_pos hinv_r_lt_half
  have h1r_eq : 1 / r = inv_r := by dsimp [r]; rw [one_div, inv_inv]
  let r_tilde : ℝ := 2 * r / (r + 2)
  have hrt_pos : 0 < r_tilde := by positivity
  have hrt_gt1 : 1 < r_tilde := by
    dsimp [r_tilde]; rw [one_lt_div (by linarith)]; linarith
  have hrt_lt2 : r_tilde < 2 := by
    dsimp [r_tilde]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hrq : 1 / r = 1 / r_tilde - 1 / 2 := by
    dsimp [r_tilde]
    have hr2_ne : r + 2 ≠ 0 := by linarith
    field_simp [hr_pos.ne', hr2_ne]
    ring
  have hrt_le_p : r_tilde ≤ p := by
    have hinv_ge : 1 / p ≤ 1 / r_tilde := by linarith
    exact (one_div_le_one_div hp_pos hrt_pos).mp hinv_ge
  obtain ⟨C₁, hC₁_pos, hAB⟩ := abOperator_eLpNorm_le_rpow_pair hΩ_bdd hΩ_lip hk hrt_gt1 hrt_lt2 hrq
  let inv_s : ℝ := 1 / p - 1 / r
  have hinv_s_pos : 0 < inv_s := by
    dsimp [inv_s]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hp_pos (hp2.trans_lt hr_gt2))
  let s : ℝ := inv_s⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hinv_s_pos
  have hs_mul_ε : 2 < s * ε := by
    have hε_gt : 2 * inv_s < ε := by
      dsimp [inv_s]
      have : δ ≤ ε - (2 / p - 1) := min_le_right _ _
      have h2p : 2 * (1 / p) = 2 / p := by ring
      rw [h1r_eq]
      linarith
    dsimp [s]
    rw [inv_mul_eq_div, lt_div_iff₀ hinv_s_pos]
    linarith
  let w_fn : ℂ → ℝ := fun z : ℂ ↦ japaneseBracket z ^ (-ε)
  have hw_meas : Measurable w_fn := by
    have hc : Continuous japaneseBracket := by
      rw [show japaneseBracket = fun z : ℂ ↦ Real.sqrt (1 + ‖z‖ ^ 2) from
        funext japaneseBracket_apply]
      exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
    exact hc.measurable.pow_const (-ε)
  have hw_mem : MemLp w_fn (ENNReal.ofReal s) volume := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs_pos.le]
    · have hdom : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ (-(s * ε / 2))) volume := by
        have htail :
            IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-(s * ε))) (closedBall (0 : ℂ) 1)ᶜ volume := by
          rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
            Complex.finrank_real_complex]
          push_cast; linarith
        have hball : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) (closedBall (0 : ℂ) 1) volume :=
          integrableOn_const measure_closedBall_lt_top.ne
        have hcomb : Integrable ((closedBall (0 : ℂ) 1).indicator (fun _ : ℂ ↦ (1 : ℝ)) +
            (closedBall (0 : ℂ) 1)ᶜ.indicator (fun z : ℂ ↦ ‖z‖ ^ (-(s * ε)))) volume :=
          ((integrable_indicator_iff measurableSet_closedBall).mpr hball).add
            ((integrable_indicator_iff measurableSet_closedBall.compl).mpr htail)
        have hdom_asm :
            AEStronglyMeasurable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ (-(s * ε / 2))) volume :=
          ((continuous_const.add (continuous_norm.pow 2)).aemeasurable.pow_const
            (-(s * ε / 2))).aestronglyMeasurable
        refine hcomb.mono' hdom_asm (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Pi.add_apply]
        by_cases hz : z ∈ closedBall (0 : ℂ) 1
        · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (by simp [hz]), add_zero]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem hz, zero_add]
          rw [mem_closedBall, dist_zero_right, not_le] at hz
          have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
          have hle1 : ‖z‖ ^ (2 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by
            rw [Real.rpow_two]; linarith
          calc (1 + ‖z‖ ^ 2) ^ (-(s * ε / 2))
              ≤ (‖z‖ ^ (2 : ℝ)) ^ (-(s * ε / 2)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hle1 (by linarith)
            _ = ‖z‖ ^ (-(s * ε)) := by
                rw [← Real.rpow_mul hz_pos.le]; congr 1; ring
      have hfin := hdom.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hfin
      have hjb_pos : 0 < japaneseBracket z := japaneseBracket_pos z
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hjb_pos.le _),
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)]
      calc ENNReal.ofReal (japaneseBracket z ^ (-ε)) ^ s
          = ENNReal.ofReal ((japaneseBracket z ^ (-ε)) ^ s) :=
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hjb_pos (-ε))
        _ ≤ ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-(s * ε / 2))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.rpow_mul hjb_pos.le, japaneseBracket_apply,
              Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
            ring_nf
            exact le_rfl
    · exact hw_meas.aestronglyMeasurable
  let C_w : ℝ := (eLpNorm w_fn (ENNReal.ofReal s) volume).toReal + 1
  have hC_w_pos : 0 < C_w := by positivity
  have hvol_lt : volume Ω < (∞ : ℝ≥0∞) := hΩ_bdd.measure_lt_top
  let C_Ω : ℝ := (volume Ω).toReal ^ (1 / r_tilde - 1 / p) + 1
  have hC_Ω_pos : 0 < C_Ω := by positivity
  let C_tot : ℝ := C_w * (C₁ * C_Ω)
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot_pos, fun u ↦ ?_⟩
  by_cases hu_asm : AEStronglyMeasurable u volume
  · have hsrp_triple :
        ENNReal.HolderTriple (ENNReal.ofReal s) (ENNReal.ofReal r) (ENNReal.ofReal p) := ⟨by
      rw [← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
        ← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hs_pos.le) (inv_nonneg.mpr hr_pos.le)]
      congr 1
      dsimp [s, inv_s]
      rw [inv_inv, ← one_div, ← one_div]
      ring⟩
    have hAB_asm : AEStronglyMeasurable (abOperator Ω k u) volume :=
      aestronglyMeasurable_abOperator hΩ_lip.isOpen.measurableSet k hu_asm
    have hhold_lhs : weightedScatteringELpNorm ε (ENNReal.ofReal p) (abOperator Ω k u) ≤
        ENNReal.ofReal C_w * eLpNorm (abOperator Ω k u) (ENNReal.ofReal r) volume := by
      rw [weightedScatteringELpNorm_apply]
      calc eLpNorm (fun z : ℂ ↦ w_fn z • abOperator Ω k u z) (ENNReal.ofReal p) volume
          ≤ eLpNorm w_fn (ENNReal.ofReal s) volume *
              eLpNorm (abOperator Ω k u) (ENNReal.ofReal r) volume :=
            eLpNorm_smul_le_mul_eLpNorm hw_meas.aestronglyMeasurable hAB_asm (hpqr := hsrp_triple)
        _ ≤ ENNReal.ofReal C_w * eLpNorm (abOperator Ω k u) (ENNReal.ofReal r) volume := by
            gcongr
            rw [← ENNReal.ofReal_toReal hw_mem.eLpNorm_ne_top]
            exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    have hholder_Ω : eLpNorm (Ω.indicator u) (ENNReal.ofReal r_tilde) volume ≤
        ENNReal.ofReal C_Ω * eLpNorm u (ENNReal.ofReal p) volume := by
      have hexp_eq :
          1 / (ENNReal.ofReal r_tilde).toReal - 1 / (ENNReal.ofReal p).toReal =
            1 / r_tilde - 1 / p := by
        rw [ENNReal.toReal_ofReal hrt_pos.le, ENNReal.toReal_ofReal hp_pos.le]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ_lip.isOpen.measurableSet.nullMeasurableSet]
      have hres := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (ENNReal.ofReal_le_ofReal hrt_le_p) hu_asm.restrict (μ := volume.restrict Ω)
      rw [Measure.restrict_apply_univ, hexp_eq] at hres
      calc eLpNorm u (ENNReal.ofReal r_tilde) (volume.restrict Ω)
          ≤ eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) *
              (volume Ω) ^ (1 / r_tilde - 1 / p) := hres
        _ = (volume Ω) ^ (1 / r_tilde - 1 / p) * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) :=
            mul_comm _ _
        _ ≤ ENNReal.ofReal C_Ω * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) := by
            gcongr
            have hexp_nn : 0 ≤ 1 / r_tilde - 1 / p :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hrt_pos hrt_le_p)
            rw [← ENNReal.ofReal_toReal hvol_lt.ne,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nn]
            exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
        _ ≤ ENNReal.ofReal C_Ω * eLpNorm u (ENNReal.ofReal p) volume :=
            mul_le_mul_right (eLpNorm_restrict_le _ _ _ _) _
    calc weightedScatteringELpNorm ε (ENNReal.ofReal p) (abOperator Ω k u)
        ≤ ENNReal.ofReal C_w * eLpNorm (abOperator Ω k u) (ENNReal.ofReal r) volume := hhold_lhs
      _ ≤ ENNReal.ofReal C_w *
            (ENNReal.ofReal C₁ * eLpNorm (Ω.indicator u) (ENNReal.ofReal r_tilde) volume) :=
          mul_le_mul_right (hAB u) _
      _ ≤ ENNReal.ofReal C_w *
            (ENNReal.ofReal C₁ * (ENNReal.ofReal C_Ω * eLpNorm u (ENNReal.ofReal p) volume)) :=
          mul_le_mul_right (mul_le_mul_right hholder_Ω _) _
      _ = ENNReal.ofReal C_tot * eLpNorm u (ENNReal.ofReal p) volume := by
          dsimp [C_tot]
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC_w_pos.le,
            ← ENNReal.ofReal_mul (mul_nonneg hC_w_pos.le hC₁_pos.le), mul_assoc C_w C₁ C_Ω]
  · rw [eLpNorm_of_not_aestronglyMeasurable hu_asm,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_tot_pos).ne']
    exact le_top

/-- `MemLp` and real-norm formulation of `scatteringOperator_weighted_eLpNorm_le_of_le_two`
(`1 < p ≤ 2`, `ε > 2 / p - 1`). -/
theorem scatteringOperator_weighted_memLp_and_norm_le_of_le_two {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {p ε : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hε : 2 / p - 1 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℂ → ℂ}, MemLp u (ENNReal.ofReal p) volume →
      MemLp (fun z : ℂ ↦ (japaneseBracket z ^ (-ε)) • abOperator Ω k u z)
        (ENNReal.ofReal p) volume ∧
        (weightedScatteringELpNorm ε (ENNReal.ofReal p) (abOperator Ω k u)).toReal ≤
          C * (eLpNorm u (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨C, hC_pos, hAB⟩ :=
    scatteringOperator_weighted_eLpNorm_le_of_le_two hΩ_bdd hΩ_lip hk hp1 hp2 hε
  refine ⟨C, hC_pos, fun {u} hu ↦ ?_⟩
  have hb := hAB u
  rw [weightedScatteringELpNorm_apply] at hb
  have hlt : eLpNorm (fun z : ℂ ↦ (japaneseBracket z ^ (-ε)) • abOperator Ω k u z)
      (ENNReal.ofReal p) volume < (∞ : ℝ≥0∞) :=
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top)
  refine ⟨memLp_iff.mpr hlt, ?_⟩
  have hfin : ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) volume ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top).ne
  rw [weightedScatteringELpNorm_apply]
  exact (ENNReal.toReal_mono hfin hb).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le])

/-- **Main scattering operator estimates** of R. M. Brown, *An estimate arising in
scattering theory* (`arXiv:2303.17501v1`, lines 95–103): for any bounded planar Lipschitz domain
`Ω ⊆ ℂ` and `k ≠ 0`, `AB` is bounded `L^p(ℂ) → L^p(ℂ)` for `2 < p < ∞`, and bounded
`L^p(ℂ) → \langle \cdot \rangle^\varepsilon L^p(ℂ)` for `1 < p ≤ 2` and `ε > 2 / p - 1`. -/
theorem scatteringOperator_main_estimates {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) :
    (∀ {p : ℝ}, 2 < p → ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ → ℂ,
      eLpNorm (abOperator Ω k u) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) volume) ∧
    (∀ {p ε : ℝ}, 1 < p → p ≤ 2 → 2 / p - 1 < ε → ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ → ℂ,
      weightedScatteringELpNorm ε (ENNReal.ofReal p) (abOperator Ω k u) ≤
        ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) volume) :=
  ⟨fun hp ↦ scatteringOperator_eLpNorm_le_of_gt_two hΩ_bdd hΩ_lip hk hp,
   fun hp1 hp2 hε ↦ scatteringOperator_weighted_eLpNorm_le_of_le_two hΩ_bdd hΩ_lip hk hp1 hp2 hε⟩

/-! ### Section 3: Joint intended-domain non-vacuity check and zero-frequency unit-disc identity -/

/-- **Joint intended-domain non-vacuity check** for `scatteringOperator_main_estimates`: on the
unit disc `Ω = ball (0 : ℂ) 1` (a nonempty bounded Lipschitz domain) at `k = 1 ≠ 0`, both the
`p = 4 > 2` unweighted bound and the `p = 2, ε = 1/8 > 2/2 - 1` weighted bound hold on the
nonzero test function `u = (ball (0 : ℂ) 1).indicator 1`. -/
theorem scatteringOperator_unitDisc_joint_sanity :
    let Ω : Set ℂ := ball (0 : ℂ) 1
    let u : ℂ → ℂ := Ω.indicator 1
    Bornology.IsBounded Ω ∧ Ω.IsLipschitzDomain ℝ ∧
      MemLp u (ENNReal.ofReal 4) volume ∧ MemLp u (ENNReal.ofReal 2) volume ∧
      MemLp (abOperator Ω 1 u) (ENNReal.ofReal 4) volume ∧
      MemLp (fun z : ℂ ↦ (japaneseBracket z ^ (-(1 / 8 : ℝ))) • abOperator Ω 1 u z)
        (ENNReal.ofReal 2) volume := by
  intro Ω u
  obtain ⟨hΩ_bdd, hΩ_lip⟩ := isBounded_and_isLipschitzDomain_unitDisc
  have hball_meas : MeasurableSet (ball (0 : ℂ) 1) := measurableSet_ball
  have hu4 : MemLp u (ENNReal.ofReal 4) volume := by
    rw [show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num]
    exact memLp_indicator_const (4 : ℝ≥0∞) hball_meas.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_ball_lt_top.ne)
  have hu2 : MemLp u (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact memLp_indicator_const (2 : ℝ≥0∞) hball_meas.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_ball_lt_top.ne)
  have hres4 := scatteringOperator_memLp_and_norm_le_of_gt_two hΩ_bdd hΩ_lip one_ne_zero
    (by norm_num : (2 : ℝ) < 4)
  have hres2 := scatteringOperator_weighted_memLp_and_norm_le_of_le_two hΩ_bdd hΩ_lip
    one_ne_zero (by norm_num : (1 : ℝ) < 2) le_rfl (by norm_num : (2 : ℝ) / 2 - 1 < 1 / 8)
  exact ⟨hΩ_bdd, hΩ_lip, hu4, hu2, (hres4.choose_spec.2 hu4).1, (hres2.choose_spec.2 hu2).1⟩

/-- **Zero-frequency exterior cancellation on radial unit-disc data:**
On the bounded Lipschitz domain `Ω = ball (0 : ℂ) 1` at `k = 0` with `u = Ω.indicator 1 ∈ L^2(ℂ)`,
the inner conjugate Cauchy transform on `Ω` is nonzero (`innerConjCauchy 0 u ζ = π ζ` for
`ζ ∈ Ω`), while for every exterior point `z : ℂ` with `1 < ‖z‖`, Cauchy's integral formula on the
unit disc (`∫_{‖ζ‖ < 1} (z - ζ)⁻¹ dA(ζ) = π / z`) yields exact cancellation of the `z⁻¹` mode:
`abOperator Ω 0 u z = 0`. -/
theorem abOperator_zero_freq_unitBall_const_one_exterior :
    let Ω : Set ℂ := ball (0 : ℂ) 1
    let u : ℂ → ℂ := Ω.indicator 1
    Bornology.IsBounded Ω ∧ Ω.IsLipschitzDomain ℝ ∧
      MemLp u (ENNReal.ofReal 2) volume ∧
      (∀ ζ ∈ Ω, innerConjCauchy 0 u ζ = (Real.pi : ℂ) * ζ) ∧
      (∀ z : ℂ, 1 < ‖z‖ → abOperator Ω 0 u z = 0) := by
  intro Ω u
  obtain ⟨hΩ_bdd, hΩ_lip⟩ := isBounded_and_isLipschitzDomain_unitDisc
  have hball_meas : MeasurableSet (ball (0 : ℂ) 1) := measurableSet_ball
  have hu2 : MemLp u (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact memLp_indicator_const (2 : ℝ≥0∞) hball_meas.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_ball_lt_top.ne)
  have hinner : ∀ ζ ∈ Ω, innerConjCauchy 0 u ζ = (Real.pi : ℂ) * ζ := fun ζ hζ ↦
    innerConjCauchy_unitDisc_const_one hζ
  have hval : ∀ z : ℂ, 1 < ‖z‖ → abOperator Ω 0 u z = 0 := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
    rw [abOperator_def Ω 0 u z]
    have hinner_int : ∀ ζ ∈ Ω,
        (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase 0 w * u w) =
          (Real.pi : ℂ) * ζ := by
      intro ζ hζ
      have heq : (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase 0 w * u w) =
          innerConjCauchy 0 (Ω.indicator 1) ζ := by
        rw [innerConjCauchy_indicator_eq Ω hball_meas 0 1 ζ]
        refine setIntegral_congr_fun hball_meas fun w hw ↦ ?_
        simp [u, Set.indicator_of_mem hw]
      rw [heq]
      exact innerConjCauchy_unitDisc_const_one hζ
    have hcongr : (∫ ζ in Ω, (z - ζ)⁻¹ * scatteringPhase (-0) ζ *
        (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase 0 w * u w)) =
        ∫ ζ in Ω, (Real.pi : ℂ) * (z * (z - ζ)⁻¹ - 1) := by
      refine setIntegral_congr_fun hball_meas fun ζ hζ ↦ ?_
      rw [hinner_int ζ hζ, neg_zero, scatteringPhase_zero_left, mul_one]
      have hne : z - ζ ≠ 0 := by
        intro h0
        have heq_z : z = ζ := sub_eq_zero.mp h0
        have hlt1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
        linarith [heq_z ▸ hz]
      field_simp [hne]
      ring
    have hint_cauchy : (∫ ζ in Ω, (z - ζ)⁻¹) = (Real.pi : ℂ) * z⁻¹ := by
      have hc := TauCeti.pi_inv_mul_integral_sub_inv_ball_zero zero_le_one z
      rw [ite_eq_right (not_le.mpr hz)] at hc
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      calc (∫ ζ in Ω, (z - ζ)⁻¹)
          = (Real.pi : ℂ) * ((Real.pi : ℂ)⁻¹ * ∫ ζ in ball (0 : ℂ) 1, (z - ζ)⁻¹) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]
        _ = (Real.pi : ℂ) * z⁻¹ := by
            congr 1
            simpa using hc
    have hint_one : (∫ _ in Ω, (1 : ℂ)) = (Real.pi : ℂ) := by
      rw [setIntegral_const, Complex.real_smul, mul_one, Measure.real, Complex.volume_ball,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
        ENNReal.coe_toReal, NNReal.coe_real_pi]
      norm_num
    have hint_inv_int : IntegrableOn (fun ζ : ℂ ↦ z * (z - ζ)⁻¹) Ω volume := by
      have hsub : Ω ⊆ closedBall z (‖z‖ + 1) := fun ζ hζ ↦ by
        rw [mem_closedBall, dist_eq_norm]
        have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
        calc ‖ζ - z‖ ≤ ‖ζ‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ ‖z‖ + 1 := by linarith
      exact (((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact
        (isCompact_closedBall z (‖z‖ + 1))).mono_set hsub).const_mul z
    have hint_const_int : IntegrableOn (fun _ : ℂ ↦ (1 : ℂ)) Ω volume :=
      integrableOn_const measure_ball_lt_top.ne
    rw [hcongr, integral_const_mul, integral_sub hint_inv_int hint_const_int,
      integral_const_mul, hint_cauchy, mul_left_comm z (Real.pi : ℂ) z⁻¹,
      mul_inv_cancel₀ hz_ne, mul_one, hint_one, sub_self, mul_zero, mul_zero]
  exact ⟨hΩ_bdd, hΩ_lip, hu2, hinner, hval⟩

end Papers.arxiv_2303_17501
