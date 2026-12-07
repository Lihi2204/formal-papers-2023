module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.DualCertificateTangent

import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Uniform Inexact Dual Certificate via Sphere Covering

Uniform dual-certificate construction simultaneously across all `x₀ : Fin n → ℝ` (Section 4.3,
Lemma 4 at `Adversarial_PhaseLift.tex:744`):

1. `dualCert_fixed_signal`: fixed-signal specialization combining `dualCert_perp_posDef_fixed_unit`
   and `dualCert_tangent_frob_fixed_unit` (handling both `x₀ = 0` and nonzero `x₀`).
2. `exists_measurableSet_dual_certificate`: constructs an explicit `MeasurableSet E` via a
   Euclidean unit-sphere `ε`-net and `dualCert_transfer_of_close_unit` on which every
   `x₀ : Fin n → ℝ` admits a valid inexact dual certificate `(y, Y = measureAdjoint a y)`.
3. `lemma4_dual_certificate`, `lemma4_dual_certificate_of_le_half`, and
   `dualCert_subgradient_align_of_eq`.

## Main declarations

* `Papers.arxiv_2311_13219.dualCertSampleConst`,
  `Papers.arxiv_2311_13219.dualCertRateConst`,
  `Papers.arxiv_2311_13219.dualCert_fixed_signal`,
  `Papers.arxiv_2311_13219.exists_measurableSet_dual_certificate`,
  `Papers.arxiv_2311_13219.lemma4_dual_certificate`,
  `Papers.arxiv_2311_13219.lemma4_dual_certificate_of_le_half`,
  `Papers.arxiv_2311_13219.dualCert_subgradient_align_of_eq`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 4 (`Adversarial_PhaseLift.tex:700`,
Lemma 4 at `Adversarial_PhaseLift.tex:744`) and Section 4.3 of `arXiv:2311.13219v1`.

## Formalization Notes

Lemma 4 (`Adversarial_PhaseLift.tex:744-758`) and Section 4.2 state the sample complexity as
linear in
`Δ⁻¹` and tail exponent `-c₀ m Δ`; the repaired quadratic-in-`Δ` scaling `Δ⁻¹ ^ 2` and tail
exponent `-dualCertRateConst * m * Δ²` are established here (while preserving Theorems 1 and 2,
which choose `Δ = Θ(γ)`). See `DualCertificateCounterexample.lean` for the refutation of the
literal linear-in-`Δ` bound.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2311_13219

/-! ### Uniform Dual Certificate (`§4.3`, Lemma 4) and Fixed-Signal Specialization -/

/-- Sample-complexity constant `2 * 10 ^ 11` for the uniform dual certificate across `ℝⁿ`. -/
def dualCertSampleConst : ℝ := 2 * 10 ^ 11

theorem dualCertSampleConst_def : dualCertSampleConst = 2 * 10 ^ 11 := by rfl

@[simp] theorem dualCertSampleConst_pos : 0 < dualCertSampleConst := by
  rw [dualCertSampleConst_def]; norm_num

/-- Exponential tail-rate constant `1 / (2 * 10 ^ 10)` for the uniform dual certificate. -/
def dualCertRateConst : ℝ := 1 / (2 * 10 ^ 10)

theorem dualCertRateConst_def : dualCertRateConst = 1 / (2 * 10 ^ 10) := by rfl

@[simp] theorem dualCertRateConst_pos : 0 < dualCertRateConst := by
  rw [dualCertRateConst_def]; norm_num

private lemma p_measureReal_compl_ge_dc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B G : Set Ω} (hBm : MeasurableSet B) {p : ℝ} (hB : μ.real B ≤ p)
    (hsub : Bᶜ ⊆ G) : 1 - p ≤ μ.real G :=
  (by rw [measureReal_compl hBm, probReal_univ]; linarith : 1 - p ≤ μ.real Bᶜ).trans
    (measureReal_mono hsub)

private lemma p_rademacher_ae_unit_coords (m n : ℕ) :
    let R_bad : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      ⋃ i : Fin m, {p | ¬ (p.2 i = 1 ∨ p.2 i = -1)}
    MeasurableSet R_bad ∧ (phaseLiftJointMeasure m n).real R_bad = 0 := by
  intro R_bad
  have hRm : MeasurableSet R_bad := MeasurableSet.iUnion fun i ↦
    ((measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const).union
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const)).compl
  have hR0 : phaseLiftJointMeasure m n R_bad = 0 := measure_iUnion_null fun i ↦ by
    have hmap_i : (phaseLiftJointMeasure m n).map (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
        p.2 i) = rademacherMeasure := by
      change (phaseLiftJointMeasure m n).map ((fun ε : Fin m → ℝ ↦ ε i) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, map_snd_phaseLiftJointMeasure,
        map_eval_stdRademacherVecMeasure]
    have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap_i
    rw [ae_iff] at hae; exact hae
  exact ⟨hRm, by simp [Measure.real, hR0]⟩

private lemma p_exists_dualCert_net {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N_net : Finset (EuclideanSpace ℝ (Fin n)),
      N_net.Nonempty ∧
      (∀ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1) ∧
      (∀ u : Fin n → ℝ, dotProduct u u = 1 →
        ∃ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1 ∧ vecNorm (u - u₀.ofLp) ≤ ε) ∧
      (N_net.card : ℝ) ≤ (3 / ε) ^ n := by
  let η : ℝ≥0 := ⟨ε, hε0.le⟩
  obtain ⟨N_net, hN_sub, hcover, hcard⟩ :=
    exists_finset_isCover_sphere_euclideanSpace n (η := η) (NNReal.coe_ne_zero.mp hε0.ne')
  have hN_ne : N_net.Nonempty := by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    obtain ⟨v, hv, _⟩ := hcover.exists_norm_sub_le (by simp [e₀] : e₀ ∈ sphere 0 1)
    exact ⟨v, hv⟩
  have hunit : ∀ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1 := fun u₀ hu₀ ↦ by
    have hsq := EuclideanSpace.norm_sq_eq u₀
    rw [(by simpa using hN_sub hu₀ : ‖u₀‖ = 1), one_pow] at hsq
    rw [dotProduct_self_eq_sum_sq]; simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  refine ⟨N_net, hN_ne, hunit, fun u hu ↦ ?_, ?_⟩
  · let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have huE : ‖uE‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, one_pow, dotProduct_self_eq_sum_sq] at *
      simpa [uE, Real.norm_eq_abs, sq_abs] using hu
    obtain ⟨u₀, hu₀_mem, hdist⟩ := hcover.exists_norm_sub_le (by simp [huE] : uE ∈ sphere 0 1)
    have hvec : vecNorm (u - u₀.ofLp) = ‖uE - u₀‖ :=
      (sq_eq_sq₀ (by rw [vecNorm_def]; exact Real.sqrt_nonneg _) (norm_nonneg _)).mp <| by
        rw [vecNorm_sq, dotProduct_self_eq_sum_sq, EuclideanSpace.norm_sq_eq]
        simp [uE, Real.norm_eq_abs, sq_abs]
    exact ⟨u₀, hu₀_mem, hunit u₀ hu₀_mem, hvec.trans_le hdist⟩
  · refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ n)
    change 1 + 2 / ε ≤ 3 / ε; have h1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
    rw [show (3 : ℝ) / ε = 1 / ε + 2 / ε by ring]; linarith

/-- **Fixed-signal dual certificate concentration**: for fixed `x₀ : Fin n → ℝ`, `s < s*`,
`|S| ≤ s m`, `lam, Δ ∈ (0, 1]`, and
`m ≥ max (perpPosDefSampleConst / lam²) (tanFrobSampleConst / Δ²) * n`,
the explicit weights `y = dualCertWeights a S ε (unitDir x₀)` satisfy `|y i| ≤ (9 - beta0) / m`,
`y i = -(9 - beta0) / m * ε i` on `S`, `‖(measureAdjoint a y)_T‖_F ≤ 2 Δ / 3`, and
`Y_{T^\perp} ⪰ [(1 - s*)(beta0 - alpha0) - lam / 2] I_{T^\perp}` with probability at least
`1 - (6 * exp (-perpPosDefRateConst * m * lam²) + 5 * exp (-tanFrobRateConst * m * Δ²))`. -/
theorem dualCert_fixed_signal {m n : ℕ} {s : ℝ} (hs_lt : s < criticalOutlierRatio)
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) {lam Δ : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) (hΔ : Δ ∈ Ioc (0 : ℝ) 1) (x₀ : Fin n → ℝ)
    (hm_perp : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ))
    (hm_tan : tanFrobSampleConst * (n : ℝ) / Δ ^ 2 ≤ (m : ℝ)) :
    1 - (6 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) +
        5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2)) ≤
      (phaseLiftJointMeasure m n).real {p |
        (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
        let y := dualCertWeights p.1 S p.2 (unitDir x₀)
        let Y := measureAdjoint p.1 y
        (∀ i ∈ S, y i = -((9 - beta0) / (m : ℝ)) * p.2 i) ∧
        (∀ i : Fin m, |y i| ≤ (9 - beta0) / (m : ℝ)) ∧
        frobeniusNorm (projTangent (unitDir x₀) Y) ≤ 2 * Δ / 3 ∧
        (∀ w : Fin n → ℝ, dotProduct w x₀ = 0 →
          ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2) * dotProduct w w ≤
            dotProduct w (Y.mulVec w))} := by
  obtain ⟨hRm, hR0⟩ := p_rademacher_ae_unit_coords m n
  let R_bad : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
    ⋃ i : Fin m, {p | ¬ (p.2 i = 1 ∨ p.2 i = -1)}
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine p_measureReal_compl_ge_dc hRm (by rw [hR0]; positivity) fun p hp ↦ ?_
      have hrad : ∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1 := fun i ↦ by
        by_contra hnot; exact hp (mem_iUnion.mpr ⟨i, hnot⟩)
      refine ⟨hrad, fun i hi ↦ by simp [hi], fun i ↦ abs_dualCertWeights_le p.1 S
        (fun j _ ↦ by rcases hrad j with hj | hj <;> simp [hj]) _ i, ?_, ?_⟩
      · have : projTangent (unitDir (0 : Fin 0 → ℝ))
            (measureAdjoint p.1 (dualCertWeights p.1 S p.2 (unitDir 0))) = 0 :=
          Subsingleton.elim _ 0
        rw [this, frobeniusNorm_zero]
        exact div_nonneg (mul_nonneg zero_le_two hΔ.1.le) (by norm_num)
      · intro w _; rw [(Subsingleton.elim w 0 : w = 0)]; simp
    · let E0 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
        {p | lam / 6 < spectralNorm (dualCertY0 p.1 S -
          (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ))}
      let E2 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
        {p | lam / 6 < spectralNorm (dualCertY2 p.1 S p.2)}
      have hE0m : MeasurableSet E0 := measurableSet_lt measurable_const
        (continuous_spectralNorm_matrix.measurable.comp
          (Measurable.of_eval_matrix _ fun j l ↦ by
            simp only [Matrix.sub_apply]
            exact ((Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).comp
              (measurable_dualCertY0 S)).sub measurable_const))
      have hE2m : MeasurableSet E2 := measurableSet_lt measurable_const
        (continuous_spectralNorm_matrix.measurable.comp (measurable_dualCertY2 S))
      have hbad : (phaseLiftJointMeasure m n).real (R_bad ∪ (E0 ∪ E2)) ≤
          6 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) +
            5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
        have hu := (measureReal_union_le R_bad (E0 ∪ E2)).trans
          (add_le_add hR0.le (measureReal_union_le E0 E2))
        have hp1 := perp_part1_Y0 hn hs_lt hS hlam hm_perp
        have hp3 := perp_part3_Y2 hn hs_lt hS hlam hm_perp
        linarith [Real.exp_pos (-perpPosDefRateConst * (m : ℝ) * lam ^ 2),
          Real.exp_pos (-tanFrobRateConst * (m : ℝ) * Δ ^ 2)]
      refine p_measureReal_compl_ge_dc (hRm.union (hE0m.union hE2m)) hbad fun p hp ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union, not_or, not_or] at hp
      have hrad : ∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1 := fun i ↦ by
        by_contra hnot; exact hp.1 (mem_iUnion.mpr ⟨i, hnot⟩)
      have hY0 : dualCertY1 p.1 S 0 = 0 := by
        rw [dualCertY1_def]; exact Finset.sum_eq_zero fun i _ ↦ by simp
      have hY_eq : measureAdjoint p.1 (dualCertWeights p.1 S p.2 (unitDir 0)) =
          dualCertY0 p.1 S + dualCertY2 p.1 S p.2 := by
        rw [unitDir_zero, ← dualCertMatrix_def, dualCertMatrix_eq, hY0, sub_zero]
      refine ⟨hrad, fun i hi ↦ by simp [hi], fun i ↦ abs_dualCertWeights_le p.1 S
        (fun j _ ↦ by rcases hrad j with hj | hj <;> simp [hj]) _ i, ?_, ?_⟩
      · rw [unitDir_zero, projTangent_def, rankOneLift_def, vecOuter_zero_left, zero_mul,
          mul_zero, add_zero, smul_zero, sub_zero, frobeniusNorm_zero]
        exact div_nonneg (mul_nonneg zero_le_two hΔ.1.le) (by norm_num)
      · intro w _; rw [hY_eq]
        exact perp_Y0_Y2_combine_all hn hs_lt hS hlam hm_perp (le_of_not_gt hp.2.1)
          (le_of_not_gt hp.2.2) w
  · have hu : dotProduct (unitDir x₀) (unitDir x₀) = 1 := dotProduct_unitDir_self hx₀
    have hperp := dualCert_perp_posDef_fixed_unit hs_lt hS hlam hu hm_perp
    have htan := dualCert_tangent_frob_fixed_unit hs_lt hS hΔ hu hm_tan
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (hx₀ (Subsingleton.elim x₀ 0)).elim
    · have hmat_meas : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
          dualCertMatrix p.1 S p.2 (unitDir x₀)) := measurable_dualCertMatrix S (unitDir x₀)
      let B0 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
        {p | lam / 6 < spectralNorm (dualCertY0 p.1 S -
          (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ))}
      let B1 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
        {p | lam / 6 < spectralNorm (projTangentPerp (unitDir x₀)
          (dualCertY1 p.1 S (unitDir x₀)) -
          (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift (unitDir x₀)))}
      let B2 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
        {p | lam / 6 < spectralNorm (dualCertY2 p.1 S p.2)}
      let B_perp : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) := B0 ∪ B1 ∪ B2
      let B_tan : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
        {p | 2 * Δ / 3 < frobeniusNorm (projTangent (unitDir x₀)
          (dualCertMatrix p.1 S p.2 (unitDir x₀)))}
      have hBp_m : MeasurableSet B_perp :=
        ((measurableSet_lt measurable_const (continuous_spectralNorm_matrix.measurable.comp
          (Measurable.of_eval_matrix _ fun j l ↦ by
            simp only [Matrix.sub_apply]
            exact ((Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).comp
              (measurable_dualCertY0 S)).sub measurable_const))).union
          (measurableSet_lt measurable_const (continuous_spectralNorm_matrix.measurable.comp
            (Measurable.of_eval_matrix _ fun j l ↦ by
              simp only [Matrix.sub_apply]
              exact ((Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).comp
                ((measurable_projTangentPerp_const _).comp
                  (measurable_dualCertY1 S _))).sub measurable_const)))).union
          (measurableSet_lt measurable_const (continuous_spectralNorm_matrix.measurable.comp
            (measurable_dualCertY2 S)))
      have hBt_m : MeasurableSet B_tan := measurableSet_lt measurable_const
        (continuous_frobeniusNorm_matrix.measurable.comp
          ((measurable_projTangent_const _).comp hmat_meas))
      have hBp_le : (phaseLiftJointMeasure m n).real B_perp ≤
          6 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := by
        have h1 : (phaseLiftJointMeasure m n).real B_perp ≤
            (phaseLiftJointMeasure m n).real B0 + (phaseLiftJointMeasure m n).real B1 +
              (phaseLiftJointMeasure m n).real B2 :=
          (measureReal_union_le (μ := phaseLiftJointMeasure m n) (B0 ∪ B1) B2).trans
            (add_le_add (measureReal_union_le (μ := phaseLiftJointMeasure m n) B0 B1) le_rfl)
        linarith [perp_part1_Y0 hn hs_lt hS hlam hm_perp,
          perp_part2_Y1 hn hs_lt hS hlam hm_perp hu, perp_part3_Y2 hn hs_lt hS hlam hm_perp]
      have hBt_le : (phaseLiftJointMeasure m n).real B_tan ≤
          5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
        have hcompl_tan : B_tanᶜ = {p | frobeniusNorm (projTangent (unitDir x₀)
            (dualCertMatrix p.1 S p.2 (unitDir x₀))) ≤ 2 * Δ / 3} := by
          ext p; simp [B_tan]
        rw [← hcompl_tan, measureReal_compl hBt_m, probReal_univ] at htan; linarith
      have hbad : (phaseLiftJointMeasure m n).real (R_bad ∪ (B_perp ∪ B_tan)) ≤
          6 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) +
            5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) :=
        (measureReal_union_le R_bad (B_perp ∪ B_tan)).trans
          ((add_le_add hR0.le ((measureReal_union_le B_perp B_tan).trans
            (add_le_add hBp_le hBt_le))).trans_eq (zero_add _))
      refine p_measureReal_compl_ge_dc (hRm.union (hBp_m.union hBt_m)) hbad fun p hp ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union, not_or, not_or] at hp
      obtain ⟨hR, ⟨hPp, hPt⟩⟩ := hp
      have hrad : ∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1 := fun i ↦ by
        by_contra hnot; exact hR (mem_iUnion.mpr ⟨i, hnot⟩)
      rw [Set.mem_union, Set.mem_union, not_or, not_or] at hPp
      have hcomb := perp_Y0_Y1_Y2_combine hn hs_lt hS hlam hm_perp hu
        (le_of_not_gt hPp.1.1) (le_of_not_gt hPp.1.2) (le_of_not_gt hPp.2)
      refine ⟨hrad, fun i hi ↦ by simp [hi], fun i ↦ abs_dualCertWeights_le p.1 S
        (fun j _ ↦ by rcases hrad j with hj | hj <;> simp [hj]) _ i,
        by simpa [← dualCertMatrix_def] using le_of_not_gt hPt, fun w hw ↦ ?_⟩
      have hwu : dotProduct w (unitDir x₀) = 0 := by
        rw [unitDir_of_ne_zero hx₀, dotProduct_smul, smul_eq_mul, hw, mul_zero]
      simpa [← dualCertMatrix_def] using hcomb.2.1 w hwu

/-- **Measurable uniform dual-certificate event across all signals `x₀ : Fin n → ℝ`**:
exposes an explicit `MeasurableSet E` under `phaseLiftJointMeasure m n` whose complement has
probability at most
`6 * exp (-dualCertRateConst * m * lam²) + 5 * exp (-dualCertRateConst * m * Δ²)`
and on which every signal `x₀ : Fin n → ℝ` admits a dual certificate `(y, Y = A*(y))`. -/
theorem exists_measurableSet_dual_certificate {m n : ℕ} {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {lam Δ : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (hΔ : Δ ∈ Ioc (0 : ℝ) 1)
    (hm_ge : dualCertSampleConst *
      (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) ≤ (m : ℝ)) :
    ∃ E : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)),
      MeasurableSet E ∧
      1 - (6 * rexp (-dualCertRateConst * (m : ℝ) * lam ^ 2) +
          5 * rexp (-dualCertRateConst * (m : ℝ) * Δ ^ 2)) ≤
        (phaseLiftJointMeasure m n).real E ∧
      ∀ p ∈ E, (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
        ∀ x₀ : Fin n → ℝ, ∃ y : Fin m → ℝ,
          (∀ i ∈ S, y i = -((9 - beta0) / (m : ℝ)) * p.2 i) ∧
          (∀ i : Fin m, |y i| ≤ (9 - beta0) / (m : ℝ)) ∧
          let Y := measureAdjoint p.1 y
          frobeniusNorm (projTangent (unitDir x₀) Y) ≤ Δ ∧
          (∀ w : Fin n → ℝ, dotProduct w x₀ = 0 →
            ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam) * dotProduct w w ≤
              dotProduct w (Y.mulVec w)) := by
  obtain ⟨hRm, hR0⟩ := p_rademacher_ae_unit_coords m n
  let R_bad : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
    ⋃ i : Fin m, {p | ¬ (p.2 i = 1 ∨ p.2 i = -1)}
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨R_badᶜ, hRm.compl, ?_, fun p hp ↦ ?_⟩
    · rw [measureReal_compl hRm, probReal_univ, hR0, sub_zero]
      linarith [Real.exp_pos (-dualCertRateConst * (m : ℝ) * lam ^ 2),
        Real.exp_pos (-dualCertRateConst * (m : ℝ) * Δ ^ 2)]
    · have hrad : ∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1 := fun i ↦ by
        by_contra hnot; exact hp (mem_iUnion.mpr ⟨i, hnot⟩)
      refine ⟨hrad, fun x₀ ↦ ⟨dualCertWeights p.1 S p.2 0, fun i hi ↦ by simp [hi],
        fun i ↦ abs_dualCertWeights_le p.1 S
          (fun j _ ↦ by rcases hrad j with hj | hj <;> simp [hj]) _ i, ?_, ?_⟩⟩
      · rw [Subsingleton.elim (projTangent (unitDir x₀) _) 0, frobeniusNorm_zero]
        exact hΔ.1.le
      · intro w _; rw [Subsingleton.elim w 0]; simp
  · have hmin_pos : 0 < min lam Δ := lt_min hlam.1 hΔ.1
    have hmin_le1 : min lam Δ ≤ 1 := (min_le_left _ _).trans hlam.2
    have hinv_ge1 : 1 ≤ (min lam Δ)⁻¹ := (one_le_inv₀ hmin_pos).mpr hmin_le1
    have hlog_nn : 0 ≤ Real.log ((min lam Δ)⁻¹) := Real.log_nonneg hinv_ge1
    have h1log : 1 ≤ 1 + Real.log ((min lam Δ)⁻¹) := by linarith
    have hm_perp : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ) := by
      rw [perpPosDefSampleConst_def]
      have h1 : (3 * 10 ^ 10 : ℝ) * (n : ℝ) / lam ^ 2 =
          (3 * 10 ^ 10 : ℝ) * lam⁻¹ ^ 2 * (n : ℝ) := by ring
      have hmax : lam⁻¹ ^ 2 ≤ max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹)) :=
        (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_of_le_left (sq_nonneg _)) h1log)
      have hcoef : (3 * 10 ^ 10 : ℝ) * lam⁻¹ ^ 2 ≤
          dualCertSampleConst * (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) := by
        rw [dualCertSampleConst_def]
        nlinarith [sq_nonneg lam⁻¹]
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)).trans hm_ge
    have hm_tan : tanFrobSampleConst * (n : ℝ) / Δ ^ 2 ≤ (m : ℝ) := by
      rw [tanFrobSampleConst_def]
      have h1 : (4 * 10 ^ 6 : ℝ) * (n : ℝ) / Δ ^ 2 =
          (4 * 10 ^ 6 : ℝ) * Δ⁻¹ ^ 2 * (n : ℝ) := by ring
      have hmax : Δ⁻¹ ^ 2 ≤ max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹)) :=
        (le_max_right _ _).trans
          (le_mul_of_one_le_right (le_max_of_le_right (sq_nonneg _)) h1log)
      have hcoef : (4 * 10 ^ 6 : ℝ) * Δ⁻¹ ^ 2 ≤
          dualCertSampleConst * (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) := by
        rw [dualCertSampleConst_def]
        nlinarith [sq_nonneg Δ⁻¹]
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)).trans hm_ge
    let ε_net : ℝ := min Δ lam / 200
    have hε0 : 0 < ε_net := div_pos (lt_min hΔ.1 hlam.1) (by norm_num)
    have hε1 : ε_net ≤ 1 := by
      dsimp [ε_net]
      exact (div_le_one (by norm_num)).mpr ((min_le_left _ _).trans (by linarith [hΔ.2]))
    obtain ⟨N_net, hN_ne, hN_unit, hN_cover, hN_card⟩ := p_exists_dualCert_net hn hε0 hε1
    have hlog_3ε : Real.log (3 / ε_net) ≤ 10 * (1 + Real.log ((min lam Δ)⁻¹)) := by
      have hrew : 3 / ε_net = 600 * (min lam Δ)⁻¹ := by
        dsimp [ε_net]; rw [min_comm]; ring
      have h600 : Real.log 600 ≤ 10 := by
        rw [← Real.log_exp 10]
        refine Real.log_le_log (by norm_num) ?_
        have h1 : (2 : ℝ) ^ 10 ≤ rexp 10 := by
          rw [show rexp 10 = (rexp 1) ^ 10 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
        linarith [show (600 : ℝ) ≤ 2 ^ 10 by norm_num]
      rw [hrew, Real.log_mul (by norm_num) (inv_pos.mpr hmin_pos).ne']
      linarith
    have hcard_exp_perp : (N_net.card : ℝ) * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) ≤
        rexp (-dualCertRateConst * (m : ℝ) * lam ^ 2) := by
      have hpow : (N_net.card : ℝ) ≤ rexp ((n : ℝ) * Real.log (3 / ε_net)) := by
        refine hN_card.trans_eq ?_
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      refine (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hn_log : (n : ℝ) * Real.log (3 / ε_net) ≤
          (1 / (2 * 10 ^ 10) : ℝ) * (m : ℝ) * lam ^ 2 := by
        have hlam_inv : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp [hlam.1.ne']
        have hcoef : (10 : ℝ) * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ) ≤
            (1 / (2 * 10 ^ 10) : ℝ) * (m : ℝ) * lam ^ 2 := by
          have hm1 := mul_le_mul_of_nonneg_right hm_ge
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * 10 ^ 10)) (sq_nonneg lam))
          rw [dualCertSampleConst_def] at hm1
          have hlam_max : lam⁻¹ ^ 2 * (1 + Real.log ((min lam Δ)⁻¹)) ≤
              max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
          have h2 : (10 : ℝ) * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ) =
              (2 * 10 ^ 11 : ℝ) * (lam⁻¹ ^ 2 * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) *
                ((1 / (2 * 10 ^ 10) : ℝ) * lam ^ 2) := by
            calc (10 : ℝ) * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ)
                = 10 * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ) * (lam⁻¹ ^ 2 * lam ^ 2) := by
                  rw [hlam_inv, mul_one]
              _ = (2 * 10 ^ 11 : ℝ) * (lam⁻¹ ^ 2 * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) *
                  ((1 / (2 * 10 ^ 10) : ℝ) * lam ^ 2) := by ring
          have h3 : (2 * 10 ^ 11 : ℝ) * (lam⁻¹ ^ 2 * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) *
                ((1 / (2 * 10 ^ 10) : ℝ) * lam ^ 2) ≤
              (2 * 10 ^ 11 : ℝ) *
                (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) *
                ((1 / (2 * 10 ^ 10) : ℝ) * lam ^ 2) := by
            gcongr
          calc (10 : ℝ) * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ)
              = _ := h2
            _ ≤ _ := h3
            _ ≤ (m : ℝ) * ((1 / (2 * 10 ^ 10) : ℝ) * lam ^ 2) := hm1
            _ = (1 / (2 * 10 ^ 10) : ℝ) * (m : ℝ) * lam ^ 2 := by ring
        exact (mul_le_mul_of_nonneg_left hlog_3ε (Nat.cast_nonneg n)).trans (by linarith)
      rw [perpPosDefRateConst_def, dualCertRateConst_def]; linarith
    have hcard_exp_tan : (N_net.card : ℝ) * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) ≤
        rexp (-dualCertRateConst * (m : ℝ) * Δ ^ 2) := by
      have hpow : (N_net.card : ℝ) ≤ rexp ((n : ℝ) * Real.log (3 / ε_net)) := by
        refine hN_card.trans_eq ?_
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      refine (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hn_log : (n : ℝ) * Real.log (3 / ε_net) ≤
          (1 / (2 * 10 ^ 6) : ℝ) * (m : ℝ) * Δ ^ 2 := by
        have hΔ_inv : Δ⁻¹ ^ 2 * Δ ^ 2 = 1 := by field_simp [hΔ.1.ne']
        have hm1 := mul_le_mul_of_nonneg_right hm_ge
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * 10 ^ 6)) (sq_nonneg Δ))
        rw [dualCertSampleConst_def] at hm1
        have hΔ_max : Δ⁻¹ ^ 2 * (1 + Real.log ((min lam Δ)⁻¹)) ≤
            max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
        have h1 : (10 : ℝ) * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ) ≤
            (1 / (2 * 10 ^ 6) : ℝ) * (m : ℝ) * Δ ^ 2 := by
          calc (10 : ℝ) * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ)
              = 10 * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ) * (Δ⁻¹ ^ 2 * Δ ^ 2) := by
                rw [hΔ_inv, mul_one]
            _ ≤ 10 ^ 5 * (1 + Real.log ((min lam Δ)⁻¹)) * (n : ℝ) * (Δ⁻¹ ^ 2 * Δ ^ 2) := by
                gcongr; norm_num
            _ = (2 * 10 ^ 11 : ℝ) * (Δ⁻¹ ^ 2 * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) *
                ((1 / (2 * 10 ^ 6) : ℝ) * Δ ^ 2) := by ring
            _ ≤ (2 * 10 ^ 11 : ℝ) *
                (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) *
                ((1 / (2 * 10 ^ 6) : ℝ) * Δ ^ 2) := by gcongr
            _ ≤ (m : ℝ) * ((1 / (2 * 10 ^ 6) : ℝ) * Δ ^ 2) := hm1
            _ = (1 / (2 * 10 ^ 6) : ℝ) * (m : ℝ) * Δ ^ 2 := by ring
        exact (mul_le_mul_of_nonneg_left hlog_3ε (Nat.cast_nonneg n)).trans (by linarith)
      rw [tanFrobRateConst_def, dualCertRateConst_def]
      linarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg Δ)]
    let E0 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | lam / 6 < spectralNorm (dualCertY0 p.1 S -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ))}
    let E2 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | lam / 6 < spectralNorm (dualCertY2 p.1 S p.2)}
    let E1 (u₀ : EuclideanSpace ℝ (Fin n)) : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | lam / 6 < spectralNorm (projTangentPerp u₀.ofLp (dualCertY1 p.1 S u₀.ofLp) -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀.ofLp))}
    let Etan (u₀ : EuclideanSpace ℝ (Fin n)) : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | 2 * Δ / 3 < frobeniusNorm (projTangent u₀.ofLp (dualCertMatrix p.1 S p.2 u₀.ofLp))}
    have hE0m : MeasurableSet E0 := measurableSet_lt measurable_const
      (continuous_spectralNorm_matrix.measurable.comp
        (Measurable.of_eval_matrix _ fun j l ↦ by
          simp only [Matrix.sub_apply]
          exact ((Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).comp
            (measurable_dualCertY0 S)).sub measurable_const))
    have hE2m : MeasurableSet E2 := measurableSet_lt measurable_const
      (continuous_spectralNorm_matrix.measurable.comp (measurable_dualCertY2 S))
    have hE1m : ∀ u₀ : EuclideanSpace ℝ (Fin n), MeasurableSet (E1 u₀) := fun u₀ ↦
      measurableSet_lt measurable_const (continuous_spectralNorm_matrix.measurable.comp
        (Measurable.of_eval_matrix _ fun j l ↦ by
          simp only [Matrix.sub_apply]
          exact ((Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).comp
            ((measurable_projTangentPerp_const u₀.ofLp).comp
              (measurable_dualCertY1 S u₀.ofLp))).sub measurable_const))
    have hEtm : ∀ u₀ : EuclideanSpace ℝ (Fin n), MeasurableSet (Etan u₀) := fun u₀ ↦
      measurableSet_lt measurable_const (continuous_frobeniusNorm_matrix.measurable.comp
        ((measurable_projTangent_const u₀.ofLp).comp (measurable_dualCertMatrix S u₀.ofLp)))
    let B_all := R_bad ∪ E0 ∪ E2 ∪ (⋃ u₀ ∈ N_net, E1 u₀) ∪ (⋃ u₀ ∈ N_net, Etan u₀)
    have hBm : MeasurableSet B_all :=
      (((hRm.union hE0m).union hE2m).union (N_net.measurableSet_biUnion fun u₀ _ ↦ hE1m u₀)).union
        (N_net.measurableSet_biUnion fun u₀ _ ↦ hEtm u₀)
    have hN_ge1 : (1 : ℝ) ≤ N_net.card := Nat.one_le_cast.mpr hN_ne.card_pos
    have hE0_le : (phaseLiftJointMeasure m n).real E0 ≤
        (N_net.card : ℝ) * (2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2)) :=
      (perp_part1_Y0 hn hs_lt hS hlam hm_perp).trans
        (le_mul_of_one_le_left (by positivity) hN_ge1)
    have hE2_le : (phaseLiftJointMeasure m n).real E2 ≤
        (N_net.card : ℝ) * (2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2)) :=
      (perp_part3_Y2 hn hs_lt hS hlam hm_perp).trans
        (le_mul_of_one_le_left (by positivity) hN_ge1)
    have hE1_le : (phaseLiftJointMeasure m n).real (⋃ u₀ ∈ N_net, E1 u₀) ≤
        (N_net.card : ℝ) * (2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2)) :=
      (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun u₀ hu₀ ↦
        perp_part2_Y1 hn hs_lt hS hlam hm_perp (hN_unit u₀ hu₀)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hEtan_each : ∀ u₀ ∈ N_net, (phaseLiftJointMeasure m n).real (Etan u₀) ≤
        5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := fun u₀ hu₀ ↦ by
      have htan := dualCert_tangent_frob_fixed_unit hs_lt hS hΔ (hN_unit u₀ hu₀) hm_tan
      have hc : (Etan u₀)ᶜ = {p | frobeniusNorm (projTangent u₀.ofLp
          (dualCertMatrix p.1 S p.2 u₀.ofLp)) ≤ 2 * Δ / 3} := by ext p; simp [Etan]
      rw [← hc, measureReal_compl (hEtm u₀), probReal_univ] at htan
      linarith
    have hEt_le : (phaseLiftJointMeasure m n).real (⋃ u₀ ∈ N_net, Etan u₀) ≤
        (N_net.card : ℝ) * (5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2)) :=
      (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum hEtan_each).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hB_le : (phaseLiftJointMeasure m n).real B_all ≤
        6 * rexp (-dualCertRateConst * (m : ℝ) * lam ^ 2) +
          5 * rexp (-dualCertRateConst * (m : ℝ) * Δ ^ 2) := by
      have hu1 := measureReal_union_le (μ := phaseLiftJointMeasure m n)
        (R_bad ∪ E0 ∪ E2 ∪ (⋃ u₀ ∈ N_net, E1 u₀)) (⋃ u₀ ∈ N_net, Etan u₀)
      have hu2 := measureReal_union_le (μ := phaseLiftJointMeasure m n)
        (R_bad ∪ E0 ∪ E2) (⋃ u₀ ∈ N_net, E1 u₀)
      have hu3 := measureReal_union_le (μ := phaseLiftJointMeasure m n) (R_bad ∪ E0) E2
      have hu4 := measureReal_union_le (μ := phaseLiftJointMeasure m n) R_bad E0
      have hperp_tot : (N_net.card : ℝ) * (6 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2)) ≤
          6 * rexp (-dualCertRateConst * (m : ℝ) * lam ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hcard_exp_perp (by norm_num : (0 : ℝ) ≤ 6)]
      have htan_tot : (N_net.card : ℝ) * (5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2)) ≤
          5 * rexp (-dualCertRateConst * (m : ℝ) * Δ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hcard_exp_tan (by norm_num : (0 : ℝ) ≤ 5)]
      linarith
    refine ⟨B_allᶜ, hBm.compl, ?_, fun p hp ↦ ?_⟩
    · rw [measureReal_compl hBm, probReal_univ]; linarith
    · simp only [B_all, Set.mem_compl_iff, Set.mem_union, not_or] at hp
      obtain ⟨⟨⟨⟨hpR, hp0⟩, hp2⟩, hp1⟩, hpt⟩ := hp
      have hrad : ∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1 := fun i ↦ by
        by_contra hnot; exact hpR (mem_iUnion.mpr ⟨i, hnot⟩)
      refine ⟨hrad, fun x₀ ↦ ?_⟩
      by_cases hx₀ : x₀ = 0
      · refine ⟨dualCertWeights p.1 S p.2 0, fun i hi ↦ by simp [hi],
          fun i ↦ abs_dualCertWeights_le p.1 S
            (fun j _ ↦ by rcases hrad j with hj | hj <;> simp [hj]) _ i, ?_, ?_⟩
        · rw [hx₀, unitDir_zero, projTangent_def, rankOneLift_def, vecOuter_zero_left, zero_mul,
            mul_zero, add_zero, smul_zero, sub_zero, frobeniusNorm_zero]
          exact hΔ.1.le
        · intro w _; have hY0 : dualCertY1 p.1 S 0 = 0 := by
            rw [dualCertY1_def]; exact Finset.sum_eq_zero fun i _ ↦ by simp
          rw [← dualCertMatrix_def, dualCertMatrix_eq, hY0, sub_zero]
          have hlow := perp_Y0_Y2_combine_all hn hs_lt hS hlam hm_perp
            (le_of_not_gt hp0) (le_of_not_gt hp2) w
          linarith [mul_le_mul_of_nonneg_right (by linarith [hlam.1] :
            (1 - criticalOutlierRatio) * (beta0 - alpha0) - lam ≤
            (1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2) (dotProduct_self_nonneg w)]
      · have hu_unit := dotProduct_unitDir_self hx₀
        obtain ⟨u₀, hu₀_mem, hu₀_unit, hclose⟩ := hN_cover (unitDir x₀) hu_unit
        have hp1_u₀ : ¬ p ∈ E1 u₀ := fun h ↦ hp1 (mem_biUnion hu₀_mem h)
        have hpt_u₀ : ¬ p ∈ Etan u₀ := fun h ↦ hpt (mem_biUnion hu₀_mem h)
        have hcomb := perp_Y0_Y1_Y2_combine hn hs_lt hS hlam hm_perp hu₀_unit
          (le_of_not_gt hp0) (le_of_not_gt hp1_u₀) (le_of_not_gt hp2)
        have htrans := dualCert_transfer_of_close_unit hu_unit hu₀_unit hclose le_rfl hcomb.2.2
          hcomb.2.1 (le_of_not_gt hpt_u₀) hΔ.2 (by dsimp [ε_net]; rw [min_comm])
        refine ⟨dualCertWeights p.1 S p.2 u₀.ofLp, fun i hi ↦ by simp [hi],
          fun i ↦ abs_dualCertWeights_le p.1 S
            (fun j _ ↦ by rcases hrad j with hj | hj <;> simp [hj]) _ i,
          by simpa [← dualCertMatrix_def] using htrans.1, fun w hw ↦ ?_⟩
        have hwu : dotProduct w (unitDir x₀) = 0 := by
          rw [unitDir_of_ne_zero hx₀, dotProduct_smul, smul_eq_mul, hw, mul_zero]
        have hq := htrans.2 w hwu
        rw [show ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2 - lam / 2) =
          (1 - criticalOutlierRatio) * (beta0 - alpha0) - lam by ring] at hq
        simpa [← dualCertMatrix_def] using hq

/-- **Uniform Inexact Dual Certificate (Lemma 4 at `Adversarial_PhaseLift.tex:744`)**: for
`s < criticalOutlierRatio`, `|S| ≤ s m`, `lam, Δ ∈ (0, 1]`, and
`m ≥ dualCertSampleConst * max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + log ((min lam Δ)⁻¹)) * n`, with
probability at least
`1 - 6 exp (-dualCertRateConst * m * lam²) - 5 exp (-dualCertRateConst * m * Δ²)`,
for every `x₀ : Fin n → ℝ` there exists `y : Fin m → ℝ` in the subgradient box obeying `Y_T` and
`Y_{T^\perp}` bounds. -/
theorem lemma4_dual_certificate {m n : ℕ} {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {lam Δ : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (hΔ : Δ ∈ Ioc (0 : ℝ) 1)
    (hm_ge : dualCertSampleConst *
      (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) * (n : ℝ) ≤ (m : ℝ)) :
    1 - (6 * rexp (-dualCertRateConst * (m : ℝ) * lam ^ 2) +
        5 * rexp (-dualCertRateConst * (m : ℝ) * Δ ^ 2)) ≤
      (phaseLiftJointMeasure m n).real {p |
        (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
        ∀ x₀ : Fin n → ℝ, ∃ y : Fin m → ℝ,
          (∀ i ∈ S, y i = -((9 - beta0) / (m : ℝ)) * p.2 i) ∧
          (∀ i : Fin m, |y i| ≤ (9 - beta0) / (m : ℝ)) ∧
          let Y := measureAdjoint p.1 y
          frobeniusNorm (projTangent (unitDir x₀) Y) ≤ Δ ∧
          (∀ w : Fin n → ℝ, dotProduct w x₀ = 0 →
            ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam) * dotProduct w w ≤
              dotProduct w (Y.mulVec w))} := by
  obtain ⟨E, _, hE_prob, hE_sub⟩ :=
    exists_measurableSet_dual_certificate hs_lt hS hlam hΔ hm_ge
  exact hE_prob.trans (measureReal_mono hE_sub)

/-- Specialization of `lemma4_dual_certificate` matching the paper's pure `log ((min lam Δ)⁻¹)`
sample-complexity threshold when `min lam Δ ≤ 1 / 2`. -/
theorem lemma4_dual_certificate_of_le_half {m n : ℕ} {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {lam Δ : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) (hΔ : Δ ∈ Ioc (0 : ℝ) 1)
    (hmin : min lam Δ ≤ 1 / 2)
    (hm_ge : 3 * dualCertSampleConst *
      (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * Real.log ((min lam Δ)⁻¹)) * (n : ℝ) ≤ (m : ℝ)) :
    1 - (6 * rexp (-dualCertRateConst * (m : ℝ) * lam ^ 2) +
        5 * rexp (-dualCertRateConst * (m : ℝ) * Δ ^ 2)) ≤
      (phaseLiftJointMeasure m n).real {p |
        (∀ i : Fin m, p.2 i = 1 ∨ p.2 i = -1) ∧
        ∀ x₀ : Fin n → ℝ, ∃ y : Fin m → ℝ,
          (∀ i ∈ S, y i = -((9 - beta0) / (m : ℝ)) * p.2 i) ∧
          (∀ i : Fin m, |y i| ≤ (9 - beta0) / (m : ℝ)) ∧
          let Y := measureAdjoint p.1 y
          frobeniusNorm (projTangent (unitDir x₀) Y) ≤ Δ ∧
          (∀ w : Fin n → ℝ, dotProduct w x₀ = 0 →
            ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam) * dotProduct w w ≤
              dotProduct w (Y.mulVec w))} := by
  have hmin_pos : 0 < min lam Δ := lt_min hlam.1 hΔ.1
  have h2 : (2 : ℝ) ≤ (min lam Δ)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hmin_pos).mpr (by linarith)
  have hexp_half : rexp (1 / 2) < 2 := by
    have h1 := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have hlog_ge : 1 / 2 ≤ Real.log ((min lam Δ)⁻¹) := by
    have hlog2 : 1 / 2 < Real.log 2 := by
      have h := Real.log_lt_log (Real.exp_pos _) hexp_half
      simpa [Real.log_exp] using h
    linarith [Real.log_le_log (by norm_num) h2]
  have hlog3 : 1 + Real.log ((min lam Δ)⁻¹) ≤ 3 * Real.log ((min lam Δ)⁻¹) := by linarith
  have hcoef : dualCertSampleConst *
      (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * (1 + Real.log ((min lam Δ)⁻¹))) ≤
      3 * dualCertSampleConst * (max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2) * Real.log ((min lam Δ)⁻¹)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog3
      (mul_nonneg dualCertSampleConst_pos.le
        (le_max_of_le_left (sq_nonneg lam⁻¹) : 0 ≤ max (lam⁻¹ ^ 2) (Δ⁻¹ ^ 2)))
    linarith
  exact lemma4_dual_certificate hs_lt hS hlam hΔ
    ((mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)).trans hm_ge)

/-- Subgradient alignment bridge: if `y i = -((9 - beta0) / m) * ε i` and `ε i * η i = |η i|` on
`S`, then `y i * η i = -((9 - beta0) / m) * |η i|`. -/
theorem dualCert_subgradient_align_of_eq {m : ℕ} {S : Finset (Fin m)} {y ε η : Fin m → ℝ}
    (hy : ∀ i ∈ S, y i = -((9 - beta0) / (m : ℝ)) * ε i)
    (halign : ∀ i ∈ S, ε i * η i = |η i|) :
    ∀ i ∈ S, y i * η i = -((9 - beta0) / (m : ℝ)) * |η i| := fun i hi ↦ by
  rw [hy i hi, mul_assoc, halign i hi]

end Papers.arxiv_2311_13219
end
