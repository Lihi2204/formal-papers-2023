module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar and Aaditya Ramdas, "Reducing sequential change detection to sequential
estimation", arXiv:2309.09111 (v2), https://arxiv.org/abs/2309.09111. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_09111.BoundedMeanNonPartitioned

import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Partitioned Bounded-Mean Change Detection, Boundary Corollaries, and Witnesses

Building on `Papers.arxiv_2309_09111.BoundedMeanOracle` and
`Papers.arxiv_2309_09111.BoundedMeanNonPartitioned`, this module formalizes Part 2 (partitioned
SCD) of Proposition 2.7 (`\label{prop:bounded-mean}`), its Remark 2.8 Pinsker specialization, the
`{0, 1}` boundary case, a concrete infinite-horizon Bernoulli witness on `ℕ → ℝ`, and Section 4.3
edge-case counterexamples:

- **Partitioned bounded-mean SCD (`boundedMean_partitioned_arl_and_delay`)**: proves ARL control
  `E_∞[τ] ≥ 1 / α` and a uniform non-asymptotic detection-delay bound
  `E_T[(τ - T)^+] ≤ (8 * log(2 / α) + C₀) / K₂` with a constant `C₀ ≥ 0` independent of
  `α ∈ (0, 1)` whenever `Θ₀ ⊆ [0, 1]`, `0 < infDist θ₁ Θ₀`, and `(Θ₀ ∩ (0, 1)).Nonempty`.
- **Interior and boundary specializations**: proves the closed-form interior bound
  `boundedMean_partitioned_arl_and_delay_interior` for `Θ₀ ⊆ [a, b] ⊂ (0, 1)` and the `{0, 1}`
  boundary bound `boundedMean_partitioned_boundary_arl_and_delay` (`1 / (1 - p₁({0})) +
  1 / (1 - p₁({1}))` uniformly over `α ∈ (0, 1)`).
- **Asymptotic and Pinsker rates (`α → 0⁺`)**: proves `boundedMean_partitioned_delay_isBigO`
  (`O(log(1 / (α * K₂)) / K₂)`) and `boundedMean_pinsker_partitioned_delay_isBigO`
  (`O(log(1 / (α * Δ)) / Δ^2)`).
- **Concrete Bernoulli witness and Section 4.3 counterexamples**: exhibits a concrete process on
  `ℕ → ℝ` (`exists_nontrivial_boundedMean_witness`) and formalizes counterexamples to closure
  points (`exists_klInfSet_eq_zero_of_closure`), `{0, 1}` boundaries where `K₂ = ∞`
  (`exists_boundary_klInfSet_eq_top_finite_delay`), and `1 - λ^* ≤ 0` in the overshoot bound of
  Step 4 (`exists_klDualSup_maximizer_one_sub_neg`).

## Main declarations

- `Papers.arxiv_2309_09111.boundedMean_partitioned_arl_and_delay`,
  `Papers.arxiv_2309_09111.boundedMean_partitioned_arl_and_delay_interior`,
  `Papers.arxiv_2309_09111.boundedMean_partitioned_delay_isBigO`,
  `Papers.arxiv_2309_09111.boundedMean_pinsker_partitioned_delay_isBigO`,
  `Papers.arxiv_2309_09111.boundedMean_partitioned_boundary_arl_and_delay`,
  `Papers.arxiv_2309_09111.boundedMean_partitioned_boundary_arl_and_delay_zero`,
  `Papers.arxiv_2309_09111.boundedMean_partitioned_boundary_arl_and_delay_one`,
  `Papers.arxiv_2309_09111.boundedMean_partitioned_boundary_arl_and_delay_of_infDist`.
- `Papers.arxiv_2309_09111.exists_nontrivial_boundedMean_witness`.
- `Papers.arxiv_2309_09111.exists_klInfSet_eq_zero_of_closure`,
  `Papers.arxiv_2309_09111.exists_boundary_klInfSet_eq_top_finite_delay`,
  `Papers.arxiv_2309_09111.exists_klDualSup_maximizer_one_sub_neg`.

## Source correspondence

From `main.tex` (`arXiv:2309.09111v2`):

- `\label{subsec:bounded-mean}`, `\label{prop:bounded-mean}` (Part 2, `\label{eq:bounded-mean-2}`),
  and `\label{proof:bounded-mean}` (Steps 1–4):
  `boundedMean_partitioned_arl_and_delay`, `boundedMean_partitioned_arl_and_delay_interior`,
  `boundedMean_partitioned_delay_isBigO`, `boundedMean_partitioned_boundary_arl_and_delay`,
  `boundedMean_partitioned_boundary_arl_and_delay_zero`,
  `boundedMean_partitioned_boundary_arl_and_delay_one`,
  `boundedMean_partitioned_boundary_arl_and_delay_of_infDist`.
- Remark 2.8: `boundedMean_pinsker_partitioned_delay_isBigO`.
-/

@[expose] public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2309_09111

/-! ### Section 1: Partitioned bounded-mean Proposition 2.7 and Remark 2.8 -/

section PartitionedMain

private lemma integral_mem_Icc_zero_one {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, x ∂p ∈ Set.Icc (0 : ℝ) 1 := by
  have hint := Integrable.of_mem_Icc 0 1 aemeasurable_id hp
  refine ⟨integral_nonneg_of_ae (hp.mono fun _ hx ↦ hx.1), ?_⟩
  calc ∫ x, x ∂p ≤ ∫ _x, (1 : ℝ) ∂p :=
        integral_mono_ae hint (integrable_const 1) (hp.mono fun _ hx ↦ hx.2)
    _ = 1 := by simp

private lemma klInfSet_pos_and_ne_top_of_inter_Ioo {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {Θ₀ : Set ℝ}
    (hdist : 0 < Metric.infDist (∫ x, x ∂p₁) Θ₀) (hIoo : (Θ₀ ∩ Set.Ioo (0 : ℝ) 1).Nonempty) :
    klInfSet p₁ Θ₀ ≠ ⊤ ∧ 0 < (klInfSet p₁ Θ₀).toReal := by
  obtain ⟨θ', hθ'Θ, hθ'Ioo⟩ := hIoo
  have hfin : klInfSet p₁ Θ₀ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (klInfEq_ne_top_of_mem_Ioo hp₁ hθ'Ioo) ?_
    rw [klInfEq_def]
    refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hqI ↦ le_iInf fun hqm ↦ ?_
    let _ := hq_prob
    exact klInfSet_le_klDiv hqI (hqm ▸ hθ'Θ)
  have hpos : 0 < (klInfSet p₁ Θ₀).toReal := by
    have hp := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (two_mul_sq_infDist_le_klInfSet hp₁ Θ₀)
    exact lt_of_lt_of_le (by positivity) hp
  exact ⟨hfin, hpos⟩

private noncomputable def partitionedDelayConstRight (p₁ : Measure ℝ) (Θ₀ : Set ℝ) : ℝ := by
  classical
  let θ₁ := ∫ x, x ∂p₁
  let K₂ := (klInfSet p₁ Θ₀).toReal
  let Θ₀R := Θ₀ ∩ Set.Ioi θ₁
  exact if Θ₀R.Nonempty then
    if sInf Θ₀R < 1 then
      max 0 (2 * Real.log (2 / K₂) + 4 * Real.log (1 / (1 - sInf Θ₀R)))
    else K₂ / (1 - p₁.real {1})
  else 0

private noncomputable def partitionedDelayConstLeft (p₁ : Measure ℝ) (Θ₀ : Set ℝ) : ℝ := by
  classical
  let θ₁ := ∫ x, x ∂p₁
  let K₂ := (klInfSet p₁ Θ₀).toReal
  let Θ₀L := Θ₀ ∩ Set.Iio θ₁
  exact if Θ₀L.Nonempty then
    if 0 < sSup Θ₀L then
      max 0 (2 * Real.log (2 / K₂) + 4 * Real.log (1 / sSup Θ₀L))
    else K₂ / (1 - p₁.real {0})
  else 0

private lemma partitionedDelayConstRight_of_not_nonempty (p₁ : Measure ℝ) {Θ₀ : Set ℝ}
    (h : ¬ (Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁)).Nonempty) :
    partitionedDelayConstRight p₁ Θ₀ = 0 := by
  classical
  dsimp [partitionedDelayConstRight]
  exact ite_eq_right h

private lemma partitionedDelayConstRight_of_lt_one (p₁ : Measure ℝ) {Θ₀ : Set ℝ}
    (h : (Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁)).Nonempty) (hm : sInf (Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁)) < 1) :
    partitionedDelayConstRight p₁ Θ₀ =
      max 0 (2 * Real.log (2 / (klInfSet p₁ Θ₀).toReal) +
        4 * Real.log (1 / (1 - sInf (Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁))))) := by
  classical
  dsimp [partitionedDelayConstRight]
  rw [ite_eq_left h, ite_eq_left hm]

private lemma partitionedDelayConstRight_of_not_lt_one (p₁ : Measure ℝ) {Θ₀ : Set ℝ}
    (h : (Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁)).Nonempty) (hm : ¬ sInf (Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁)) < 1) :
    partitionedDelayConstRight p₁ Θ₀ = (klInfSet p₁ Θ₀).toReal / (1 - p₁.real {1}) := by
  classical
  dsimp [partitionedDelayConstRight]
  rw [ite_eq_left h, ite_eq_right hm]

private lemma partitionedDelayConstLeft_of_not_nonempty (p₁ : Measure ℝ) {Θ₀ : Set ℝ}
    (h : ¬ (Θ₀ ∩ Set.Iio (∫ x, x ∂p₁)).Nonempty) :
    partitionedDelayConstLeft p₁ Θ₀ = 0 := by
  classical
  dsimp [partitionedDelayConstLeft]
  exact ite_eq_right h

private lemma partitionedDelayConstLeft_of_pos (p₁ : Measure ℝ) {Θ₀ : Set ℝ}
    (h : (Θ₀ ∩ Set.Iio (∫ x, x ∂p₁)).Nonempty) (hm : 0 < sSup (Θ₀ ∩ Set.Iio (∫ x, x ∂p₁))) :
    partitionedDelayConstLeft p₁ Θ₀ =
      max 0 (2 * Real.log (2 / (klInfSet p₁ Θ₀).toReal) +
        4 * Real.log (1 / sSup (Θ₀ ∩ Set.Iio (∫ x, x ∂p₁)))) := by
  classical
  dsimp [partitionedDelayConstLeft]
  rw [ite_eq_left h, ite_eq_left hm]

private lemma partitionedDelayConstLeft_of_not_pos (p₁ : Measure ℝ) {Θ₀ : Set ℝ}
    (h : (Θ₀ ∩ Set.Iio (∫ x, x ∂p₁)).Nonempty) (hm : ¬ 0 < sSup (Θ₀ ∩ Set.Iio (∫ x, x ∂p₁))) :
    partitionedDelayConstLeft p₁ Θ₀ = (klInfSet p₁ Θ₀).toReal / (1 - p₁.real {0}) := by
  classical
  dsimp [partitionedDelayConstLeft]
  rw [ite_eq_left h, ite_eq_right hm]

private lemma partitioned_delay_right_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {p₁ : Measure ℝ}
    [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁) {Θ₀ : Set ℝ}
    (hΘ₀_Icc : Θ₀ ⊆ Set.Icc (0 : ℝ) 1) (hK₂_pos : 0 < (klInfSet p₁ Θ₀).toReal)
    (hR : (Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁)).Nonempty)
    (hmR_lt : ∫ x, x ∂p₁ < sInf (Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁)))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let K₂ := (klInfSet p₁ Θ₀).toReal
    let Θ₀R := Θ₀ ∩ Set.Ioi (∫ x, x ∂p₁)
    let C_R := partitionedDelayConstRight p₁ Θ₀
    0 ≤ C_R ∧ ∃ σR : Ω → WithTop ℕ, Measurable σR ∧
      (∀ᵐ ω ∂P, ktSingleTestTime X α T Θ₀R ω ≤ σR ω) ∧
      ∫⁻ ω, ENat.toENNReal (σR ω) ∂P ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (σR ω) ∂P).toReal ≤ (4 * Real.log (2 / α) + C_R) / K₂ := by
  intro K₂ Θ₀R C_R
  set mR := sInf Θ₀R
  have hΘR_Icc : Θ₀R ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left.trans hΘ₀_Icc
  have hae_all : ∀ᵐ ω ∂P, ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun t ↦ hX_mem (T + t)
  have hmR_le1 : mR ≤ 1 := by
    obtain ⟨θ, hθ⟩ := hR
    exact (csInf_le ⟨0, fun _ h ↦ (hΘR_Icc h).1⟩ hθ).trans (hΘR_Icc hθ).2
  by_cases hmR1 : mR < 1
  · have hCR_eq : C_R = max 0 (2 * Real.log (2 / K₂) + 4 * Real.log (1 / (1 - mR))) :=
      partitionedDelayConstRight_of_lt_one p₁ hR hmR1
    have hCR_nn : 0 ≤ C_R := hCR_eq ▸ le_max_left 0 _
    have hΘR_sub : Θ₀R ⊆ Set.Icc mR 1 := fun θ hθ ↦
      ⟨csInf_le ⟨0, fun _ h ↦ (hΘR_Icc h).1⟩ hθ, (hΘR_Icc hθ).2⟩
    have hm0 : 0 < mR :=
      lt_of_le_of_lt (integral_nonneg_of_ae (hp₁.mono fun _ hx ↦ hx.1)) hmR_lt
    have hmR_Ioo : mR ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm0, hmR1⟩
    set KR := (klInfGe p₁ mR).toReal
    have hKR_pos : 0 < KR := by
      rw [show KR = klDualSup p₁ mR from toReal_klInfGe_eq_klDualSup hp₁ hmR_lt hmR1]
      exact klDualSup_pos_of_integral_lt hp₁ hmR_lt hmR1
    have hK₂_le_KR : K₂ ≤ KR := by
      have h1 : klInfSet p₁ Θ₀ ≤ klInfSet p₁ Θ₀R := klInfSet_anti p₁ Set.inter_subset_left
      have h3 : klInfSet p₁ Θ₀R = klInfGe p₁ mR :=
        klInfSet_eq_klInfGe_of_integral_lt_sInf hp₁ hR hΘR_Icc hmR_lt hmR1
      exact ENNReal.toReal_mono (klInfGe_ne_top_of_lt_one hp₁ hmR1) (h1.trans_eq h3)
    obtain ⟨lam, hlam_Ioo, hlam_gt⟩ :=
      exists_mem_Ioo_klDualObj_gt hp₁ hmR_lt hmR1 (half_pos hKR_pos)
    set μ_V := klDualObj p₁ mR lam
    have hKR_eq : KR = klDualSup p₁ mR := toReal_klInfGe_eq_klDualSup hp₁ hmR_lt hmR1
    have hμ_ge : KR / 2 < μ_V := by linarith
    have hμ_pos : 0 < μ_V := lt_trans (half_pos hKR_pos) hμ_ge
    have hρ_fin := lintegral_ktOracleStoppingTimeRight_ne_top hX_meas hX_mem hindep hlaw
      hmR_Ioo hlam_Ioo hα0 hμ_pos
    have hρ_toReal := toReal_lintegral_ktOracleStoppingTimeRight_le hX_meas hX_mem hindep hlaw
      hmR_Ioo hlam_Ioo hα0 hα1 hμ_pos
    have hlog_inv : Real.log (1 / μ_V) ≤ Real.log (2 / K₂) := by
      refine Real.log_le_log (one_div_pos.mpr hμ_pos) ?_
      rw [div_le_div_iff₀ hμ_pos hK₂_pos]; linarith
    have hlog_m : Real.log (1 + lam * mR) ≤ Real.log (1 / (1 - mR)) := by
      have h1m : 0 < 1 - mR := sub_pos.mpr hmR1
      have hlt : lam * (1 - mR) < 1 := (lt_div_iff₀ h1m).mp hlam_Ioo.2
      have h1 : 1 + lam * mR ≤ 1 / (1 - mR) := by
        rw [le_div_iff₀ h1m]; nlinarith [hlam_Ioo.1, hmR1]
      have hpos : 0 < 1 + lam * mR := by nlinarith [hlam_Ioo.1, hm0]
      exact Real.log_le_log hpos h1
    have hnum_nn :
        0 ≤ 2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * mR) :=
      nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans hρ_toReal) (inv_pos.mpr hμ_pos)
    have hfinal :
        (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * mR)) / μ_V ≤
          (4 * Real.log (2 / α) + C_R) / K₂ := by
      calc (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * mR)) / μ_V
          ≤ (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * mR)) /
              (KR / 2) :=
            div_le_div_of_nonneg_left hnum_nn (half_pos hKR_pos) hμ_ge.le
        _ = (4 * Real.log (2 / α) + 2 * Real.log (1 / μ_V) +
              4 * Real.log (1 + lam * mR)) / KR := by ring
        _ ≤ (4 * Real.log (2 / α) + 2 * Real.log (1 / μ_V) +
              4 * Real.log (1 + lam * mR)) / K₂ :=
            div_le_div_of_nonneg_left (by linarith) hK₂_pos hK₂_le_KR
        _ ≤ (4 * Real.log (2 / α) + C_R) / K₂ := by
            refine div_le_div_of_nonneg_right ?_ hK₂_pos.le
            have hle_max : 2 * Real.log (2 / K₂) + 4 * Real.log (1 / (1 - mR)) ≤ C_R :=
              hCR_eq ▸ le_max_right 0 _
            linarith
    refine ⟨hCR_nn, ktOracleStoppingTimeRight X T mR lam α,
      measurable_ktOracleStoppingTimeRight hX_meas T mR lam α, ?_, hρ_fin, hρ_toReal.trans hfinal⟩
    filter_upwards [hae_all] with ω hω
    exact ktSingleTestTime_le_ktOracleStoppingTimeRight hα0 hmR_Ioo hlam_Ioo hΘR_sub hω
  · have hmR_eq1 : mR = 1 := le_antisymm hmR_le1 (not_lt.mp hmR1)
    have hΘR_eq : Θ₀R = {1} := by
      ext θ
      refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
      · have hge := csInf_le ⟨0, fun _ h ↦ (hΘR_Icc h).1⟩ hθ
        have hle := (hΘR_Icc hθ).2
        rw [Set.mem_singleton_iff]; linarith
      · obtain ⟨θ', hθ'⟩ := hR
        have hge := csInf_le ⟨0, fun _ h ↦ (hΘR_Icc h).1⟩ hθ'
        have hle := (hΘR_Icc hθ').2
        have hθ'_eq : θ' = 1 := by linarith
        rwa [Set.mem_singleton_iff.mp hθ, ← hθ'_eq]
    have hθ₁_lt1 : ∫ x, x ∂p₁ < 1 := hmR_eq1 ▸ hmR_lt
    obtain ⟨hq1_lt, hb_le⟩ := lintegral_ktBoundaryOneTime_le hX_meas hX_mem hindep hlaw hθ₁_lt1
    have h1q_pos : 0 < 1 - p₁.real {1} := sub_pos.mpr hq1_lt
    have hCR_eq : C_R = K₂ / (1 - p₁.real {1}) :=
      partitionedDelayConstRight_of_not_lt_one p₁ hR hmR1
    have hCR_nn : 0 ≤ C_R := hCR_eq ▸ div_nonneg hK₂_pos.le h1q_pos.le
    have hfin : ∫⁻ ω, ENat.toENNReal (ktBoundaryOneTime X T ω) ∂P ≠ ⊤ :=
      (hb_le.trans_lt ENNReal.ofReal_lt_top).ne
    have htoReal : (∫⁻ ω, ENat.toENNReal (ktBoundaryOneTime X T ω) ∂P).toReal ≤
        1 / (1 - p₁.real {1}) := by
      simpa [ENNReal.toReal_ofReal (div_nonneg zero_le_one h1q_pos.le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hb_le
    have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
    have hfinal : 1 / (1 - p₁.real {1}) ≤ (4 * Real.log (2 / α) + C_R) / K₂ := by
      have heq_ck : C_R / K₂ = 1 / (1 - p₁.real {1}) := by
        rw [hCR_eq, div_right_comm, div_self hK₂_pos.ne']
      rw [← heq_ck]
      exact div_le_div_of_nonneg_right (by linarith) hK₂_pos.le
    refine ⟨hCR_nn, ktBoundaryOneTime X T, measurable_ktBoundaryOneTime hX_meas T, ?_, hfin,
      htoReal.trans hfinal⟩
    filter_upwards [hae_all] with ω hω
    rw [hΘR_eq]
    exact ktSingleTestTime_singleton_one_le hω

private lemma partitioned_delay_left_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {p₁ : Measure ℝ}
    [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁) {Θ₀ : Set ℝ}
    (hΘ₀_Icc : Θ₀ ⊆ Set.Icc (0 : ℝ) 1) (hK₂_pos : 0 < (klInfSet p₁ Θ₀).toReal)
    (hL : (Θ₀ ∩ Set.Iio (∫ x, x ∂p₁)).Nonempty)
    (hmL_lt : sSup (Θ₀ ∩ Set.Iio (∫ x, x ∂p₁)) < ∫ x, x ∂p₁)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let K₂ := (klInfSet p₁ Θ₀).toReal
    let Θ₀L := Θ₀ ∩ Set.Iio (∫ x, x ∂p₁)
    let C_L := partitionedDelayConstLeft p₁ Θ₀
    0 ≤ C_L ∧ ∃ σL : Ω → WithTop ℕ, Measurable σL ∧
      (∀ᵐ ω ∂P, ktSingleTestTime X α T Θ₀L ω ≤ σL ω) ∧
      ∫⁻ ω, ENat.toENNReal (σL ω) ∂P ≠ ⊤ ∧
      (∫⁻ ω, ENat.toENNReal (σL ω) ∂P).toReal ≤ (4 * Real.log (2 / α) + C_L) / K₂ := by
  intro K₂ Θ₀L C_L
  set mL := sSup Θ₀L
  have hΘL_Icc : Θ₀L ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left.trans hΘ₀_Icc
  have hae_all : ∀ᵐ ω ∂P, ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun t ↦ hX_mem (T + t)
  have hmL_ge0 : 0 ≤ mL := by
    obtain ⟨θ, hθ⟩ := hL
    exact (hΘL_Icc hθ).1.trans (le_csSup ⟨1, fun _ h ↦ (hΘL_Icc h).2⟩ hθ)
  by_cases hmL0 : 0 < mL
  · have hCL_eq : C_L = max 0 (2 * Real.log (2 / K₂) + 4 * Real.log (1 / mL)) :=
      partitionedDelayConstLeft_of_pos p₁ hL hmL0
    have hCL_nn : 0 ≤ C_L := hCL_eq ▸ le_max_left 0 _
    have hΘL_sub : Θ₀L ⊆ Set.Icc 0 mL := fun θ hθ ↦
      ⟨(hΘL_Icc hθ).1, le_csSup ⟨1, fun _ h ↦ (hΘL_Icc h).2⟩ hθ⟩
    have hθ₁_le1 : ∫ x, x ∂p₁ ≤ 1 := (integral_mem_Icc_zero_one hp₁).2
    have hmL_lt1 : mL < 1 := lt_of_lt_of_le hmL_lt hθ₁_le1
    have hmL_Ioo : mL ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmL0, hmL_lt1⟩
    let X' : ℕ → Ω → ℝ := fun t ω ↦ 1 - X t ω
    let p₁' : Measure ℝ := p₁.map (fun x : ℝ ↦ 1 - x)
    obtain ⟨hp₁'_prob, hp₁'_Icc, hmean_eq⟩ := reflectMeasure_Icc_props hp₁
    obtain ⟨hX'_meas, hX'_mem, hindep', hlaw'⟩ :=
      reflectStream_iid_props hX_meas hX_mem hindep hlaw
    have hmean' : ∫ x, x ∂p₁' < 1 - mL := by rw [hmean_eq]; linarith
    have hm'_Ioo : 1 - mL ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hmL_lt1, by linarith⟩
    set KL := (klInfLe p₁ mL).toReal
    have hKL_eq : KL = klDualSup p₁' (1 - mL) := by
      change (klInfLe p₁ mL).toReal = _
      rw [klInfLe_eq_klInfGe_map_one_sub]
      exact toReal_klInfGe_eq_klDualSup hp₁'_Icc hmean' hm'_Ioo.2
    have hKL_pos : 0 < KL := hKL_eq ▸ klDualSup_pos_of_integral_lt hp₁'_Icc hmean' hm'_Ioo.2
    have hK₂_le_KL : K₂ ≤ KL := by
      have h1 : klInfSet p₁ Θ₀ ≤ klInfSet p₁ Θ₀L := klInfSet_anti p₁ Set.inter_subset_left
      have h3 : klInfSet p₁ Θ₀L = klInfLe p₁ mL :=
        klInfSet_eq_klInfLe_of_sSup_lt_integral hp₁ hL hΘL_Icc hmL0 hmL_lt
      have hfinL : klInfLe p₁ mL ≠ ⊤ :=
        ne_top_of_le_ne_top (klInfEq_ne_top_of_mem_Ioo hp₁ hmL_Ioo) (klInfLe_le_klInfEq p₁ mL)
      exact ENNReal.toReal_mono hfinL (h1.trans_eq h3)
    obtain ⟨lam, hlam_Ioo, hlam_gt⟩ :=
      exists_mem_Ioo_klDualObj_gt hp₁'_Icc hmean' hm'_Ioo.2 (half_pos hKL_pos)
    set μ_V := klDualObj p₁' (1 - mL) lam
    have hμ_ge : KL / 2 < μ_V := by linarith
    have hμ_pos : 0 < μ_V := lt_trans (half_pos hKL_pos) hμ_ge
    have hρ_fin := lintegral_ktOracleStoppingTimeRight_ne_top hX'_meas hX'_mem hindep' hlaw'
      hm'_Ioo hlam_Ioo hα0 hμ_pos
    have hρ_toReal := toReal_lintegral_ktOracleStoppingTimeRight_le hX'_meas hX'_mem hindep'
      hlaw' hm'_Ioo hlam_Ioo hα0 hα1 hμ_pos
    have hlog_inv : Real.log (1 / μ_V) ≤ Real.log (2 / K₂) := by
      refine Real.log_le_log (one_div_pos.mpr hμ_pos) ?_
      rw [div_le_div_iff₀ hμ_pos hK₂_pos]; linarith
    have hlog_m : Real.log (1 + lam * (1 - mL)) ≤ Real.log (1 / mL) := by
      have hlt : lam * mL < 1 :=
        (lt_div_iff₀ hmL0).mp (by simpa [sub_sub_cancel] using hlam_Ioo.2)
      have h1 : 1 + lam * (1 - mL) ≤ 1 / mL := by
        rw [le_div_iff₀ hmL0]; nlinarith [hlam_Ioo.1, hmL0]
      have hpos : 0 < 1 + lam * (1 - mL) := by nlinarith [hlam_Ioo.1, hm'_Ioo.1]
      exact Real.log_le_log hpos h1
    have hnum_nn :
        0 ≤ 2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * (1 - mL)) :=
      nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans hρ_toReal) (inv_pos.mpr hμ_pos)
    have hfinal :
        (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * (1 - mL))) / μ_V ≤
          (4 * Real.log (2 / α) + C_L) / K₂ := by
      calc (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * (1 - mL))) / μ_V
          ≤ (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * (1 - mL))) /
              (KL / 2) :=
            div_le_div_of_nonneg_left hnum_nn (half_pos hKL_pos) hμ_ge.le
        _ = (4 * Real.log (2 / α) + 2 * Real.log (1 / μ_V) +
              4 * Real.log (1 + lam * (1 - mL))) / KL := by ring
        _ ≤ (4 * Real.log (2 / α) + 2 * Real.log (1 / μ_V) +
              4 * Real.log (1 + lam * (1 - mL))) / K₂ :=
            div_le_div_of_nonneg_left (by linarith) hK₂_pos hK₂_le_KL
        _ ≤ (4 * Real.log (2 / α) + C_L) / K₂ := by
            refine div_le_div_of_nonneg_right ?_ hK₂_pos.le
            have hle_max : 2 * Real.log (2 / K₂) + 4 * Real.log (1 / mL) ≤ C_L :=
              hCL_eq ▸ le_max_right 0 _
            linarith
    refine ⟨hCL_nn, ktOracleStoppingTimeLeft X T mL lam α,
      measurable_ktOracleStoppingTimeRight hX'_meas T (1 - mL) lam α, ?_, hρ_fin,
      hρ_toReal.trans hfinal⟩
    filter_upwards [hae_all] with ω hω
    have hlam' : lam ∈ Set.Ioo (0 : ℝ) (1 / mL) := by simpa [sub_sub_cancel] using hlam_Ioo
    exact ktSingleTestTime_le_ktOracleStoppingTimeLeft hα0 hmL_Ioo hlam' hΘL_sub hω
  · have hmL_eq0 : mL = 0 := le_antisymm (not_lt.mp hmL0) hmL_ge0
    have hΘL_eq : Θ₀L = {0} := by
      ext θ
      refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
      · have hle := le_csSup ⟨1, fun _ h ↦ (hΘL_Icc h).2⟩ hθ
        have hge := (hΘL_Icc hθ).1
        rw [Set.mem_singleton_iff]; linarith
      · obtain ⟨θ', hθ'⟩ := hL
        have hle := le_csSup ⟨1, fun _ h ↦ (hΘL_Icc h).2⟩ hθ'
        have hge := (hΘL_Icc hθ').1
        have hθ'_eq : θ' = 0 := by linarith
        rwa [Set.mem_singleton_iff.mp hθ, ← hθ'_eq]
    have hθ₁_pos : 0 < ∫ x, x ∂p₁ := hmL_eq0 ▸ hmL_lt
    obtain ⟨hq0_lt, hb_le⟩ := lintegral_ktBoundaryZeroTime_le hX_meas hX_mem hp₁ hindep hlaw
      hθ₁_pos
    have h1q_pos : 0 < 1 - p₁.real {0} := sub_pos.mpr hq0_lt
    have hCL_eq : C_L = K₂ / (1 - p₁.real {0}) :=
      partitionedDelayConstLeft_of_not_pos p₁ hL hmL0
    have hCL_nn : 0 ≤ C_L := hCL_eq ▸ div_nonneg hK₂_pos.le h1q_pos.le
    have hfin : ∫⁻ ω, ENat.toENNReal (ktBoundaryZeroTime X T ω) ∂P ≠ ⊤ :=
      (hb_le.trans_lt ENNReal.ofReal_lt_top).ne
    have htoReal : (∫⁻ ω, ENat.toENNReal (ktBoundaryZeroTime X T ω) ∂P).toReal ≤
        1 / (1 - p₁.real {0}) := by
      simpa [ENNReal.toReal_ofReal (div_nonneg zero_le_one h1q_pos.le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hb_le
    have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
    have hfinal : 1 / (1 - p₁.real {0}) ≤ (4 * Real.log (2 / α) + C_L) / K₂ := by
      have heq_ck : C_L / K₂ = 1 / (1 - p₁.real {0}) := by
        rw [hCL_eq, div_right_comm, div_self hK₂_pos.ne']
      rw [← heq_ck]
      exact div_le_div_of_nonneg_right (by linarith) hK₂_pos.le
    refine ⟨hCL_nn, ktBoundaryZeroTime X T, measurable_ktBoundaryZeroTime hX_meas T, ?_, hfin,
      htoReal.trans hfinal⟩
    filter_upwards [hae_all] with ω hω
    rw [hΘL_eq]
    exact ktSingleTestTime_singleton_zero_le hω

private lemma partitioned_delay_bound_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {p₁ : Measure ℝ}
    [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hindep : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁) {Θ₀ : Set ℝ}
    (hΘ₀_Icc : Θ₀ ⊆ Set.Icc (0 : ℝ) 1) (hdist : 0 < Metric.infDist (∫ x, x ∂p₁) Θ₀)
    (hIoo : (Θ₀ ∩ Set.Ioo (0 : ℝ) 1).Nonempty) :
    let K₂ := (klInfSet p₁ Θ₀).toReal
    let C₀ := partitionedDelayConstLeft p₁ Θ₀ + partitionedDelayConstRight p₁ Θ₀
    0 < K₂ ∧
      klInfSet p₁ Θ₀ ≠ ⊤ ∧
      0 ≤ C₀ ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P ≠ ⊤ ∧
        (∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P).toReal ≤
          (8 * Real.log (2 / α) + C₀) / K₂ := by
  intro K₂ C₀
  set θ₁ := ∫ x, x ∂p₁
  set Θ₀R := Θ₀ ∩ Set.Ioi θ₁
  set Θ₀L := Θ₀ ∩ Set.Iio θ₁
  obtain ⟨hK₂_fin, hK₂_pos⟩ := klInfSet_pos_and_ne_top_of_inter_Ioo hp₁ hdist hIoo
  have hθ₁_notMem : θ₁ ∉ Θ₀ := fun hmem ↦ by
    have h0 := Metric.infDist_zero_of_mem hmem
    linarith
  have hsplit_eq : Θ₀ = Θ₀L ∪ Θ₀R := by
    ext θ; simp only [Θ₀L, Θ₀R, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]
    refine ⟨fun hθ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy θ θ₁ with hlt | rfl | hgt
    · exact Or.inl ⟨hθ, hlt⟩
    · exact absurd hθ hθ₁_notMem
    · exact Or.inr ⟨hθ, hgt⟩
  have hmR_lt (hR : Θ₀R.Nonempty) : θ₁ < sInf Θ₀R := by
    have hge : θ₁ + Metric.infDist θ₁ Θ₀ ≤ sInf Θ₀R := by
      refine le_csInf hR fun θ ⟨hθΘ, hθgt⟩ ↦ ?_
      have hd := (Metric.infDist_le_dist_of_mem (x := θ₁) hθΘ).trans_eq (Real.dist_eq θ₁ θ)
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hθgt)] at hd
      linarith
    linarith
  have hmL_lt (hL : Θ₀L.Nonempty) : sSup Θ₀L < θ₁ := by
    have hle : sSup Θ₀L ≤ θ₁ - Metric.infDist θ₁ Θ₀ := by
      refine csSup_le hL fun θ ⟨hθΘ, hθlt⟩ ↦ ?_
      have hd := (Metric.infDist_le_dist_of_mem (x := θ₁) hθΘ).trans_eq (Real.dist_eq θ₁ θ)
      rw [abs_of_pos (sub_pos.mpr hθlt)] at hd
      linarith
    linarith
  have hCR_nn : 0 ≤ partitionedDelayConstRight p₁ Θ₀ := by
    by_cases hR : Θ₀R.Nonempty
    · exact (partitioned_delay_right_bound hX_meas hX_mem hp₁ hindep hlaw hΘ₀_Icc hK₂_pos hR
        (hmR_lt hR) (1 / 2) (by norm_num) (by norm_num)).1
    · rw [partitionedDelayConstRight_of_not_nonempty p₁ hR]
  have hCL_nn : 0 ≤ partitionedDelayConstLeft p₁ Θ₀ := by
    by_cases hL : Θ₀L.Nonempty
    · exact (partitioned_delay_left_bound hX_meas hX_mem hp₁ hindep hlaw hΘ₀_Icc hK₂_pos hL
        (hmL_lt hL) (1 / 2) (by norm_num) (by norm_num)).1
    · rw [partitionedDelayConstLeft_of_not_nonempty p₁ hL]
  refine ⟨hK₂_pos, hK₂_fin, add_nonneg hCL_nn hCR_nn, fun α ⟨hα0, hα1⟩ ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα0]; linarith)
  by_cases hL : Θ₀L.Nonempty <;> by_cases hR : Θ₀R.Nonempty
  · obtain ⟨_, σL, hσL_m, hσL_ae, hσL_fin, hσL_le⟩ :=
      partitioned_delay_left_bound hX_meas hX_mem hp₁ hindep hlaw hΘ₀_Icc hK₂_pos hL (hmL_lt hL)
        α hα0 hα1
    obtain ⟨_, σR, hσR_m, hσR_ae, hσR_fin, hσR_le⟩ :=
      partitioned_delay_right_bound hX_meas hX_mem hp₁ hindep hlaw hΘ₀_Icc hK₂_pos hR (hmR_lt hR)
        α hα0 hα1
    have hdom_ae : ∀ᵐ ω ∂P,
        detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ≤
          ENat.toENNReal (σL ω) + ENat.toENNReal (σR ω) := by
      filter_upwards [hσL_ae, hσR_ae] with ω hLω hRω
      calc detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω
          = detectionDelay (repeatedFCSStoppingTime (Θ₀L ∪ Θ₀R) (ktBettingCS X α)) T ω := by
              rw [hsplit_eq]
        _ ≤ ENat.toENNReal (ktSingleTestTime X α T Θ₀L ω) +
              ENat.toENNReal (ktSingleTestTime X α T Θ₀R ω) :=
              detectionDelay_repeatedFCSStoppingTime_union_le X α T Θ₀L Θ₀R ω
        _ ≤ ENat.toENNReal (σL ω) + ENat.toENNReal (σR ω) :=
              add_le_add (ENat.toENNReal_mono hLω) (ENat.toENNReal_mono hRω)
    have hmeasL : Measurable fun ω ↦ ENat.toENNReal (σL ω) :=
      (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hσL_m
    have hdom_lint :
        ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P ≤
          ∫⁻ ω, ENat.toENNReal (σL ω) ∂P + ∫⁻ ω, ENat.toENNReal (σR ω) ∂P := by
      calc ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P
          ≤ ∫⁻ ω, (ENat.toENNReal (σL ω) + ENat.toENNReal (σR ω)) ∂P := lintegral_mono_ae hdom_ae
        _ = ∫⁻ ω, ENat.toENNReal (σL ω) ∂P + ∫⁻ ω, ENat.toENNReal (σR ω) ∂P :=
            lintegral_add_left hmeasL _
    have hsum_fin :
        ∫⁻ ω, ENat.toENNReal (σL ω) ∂P + ∫⁻ ω, ENat.toENNReal (σR ω) ∂P ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hσL_fin, hσR_fin⟩
    refine ⟨(hdom_lint.trans_lt (lt_top_iff_ne_top.mpr hsum_fin)).ne, ?_⟩
    have htoReal :
        (∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P).toReal ≤
          (∫⁻ ω, ENat.toENNReal (σL ω) ∂P).toReal +
            (∫⁻ ω, ENat.toENNReal (σR ω) ∂P).toReal := by
      rw [← ENNReal.toReal_add hσL_fin hσR_fin]
      exact ENNReal.toReal_mono hsum_fin hdom_lint
    refine htoReal.trans ((add_le_add hσL_le hσR_le).trans_eq ?_)
    dsimp [C₀]; ring
  · obtain ⟨_, σL, _, hσL_ae, hσL_fin, hσL_le⟩ :=
      partitioned_delay_left_bound hX_meas hX_mem hp₁ hindep hlaw hΘ₀_Icc hK₂_pos hL (hmL_lt hL)
        α hα0 hα1
    have hΘ_eq : Θ₀ = Θ₀L := by
      rw [hsplit_eq, Set.not_nonempty_iff_eq_empty.mp hR, Set.union_empty]
    have hdom_ae : ∀ᵐ ω ∂P,
        detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ≤
          ENat.toENNReal (σL ω) := by
      filter_upwards [hσL_ae] with ω hLω
      calc detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω
          = detectionDelay (repeatedFCSStoppingTime Θ₀L (ktBettingCS X α)) T ω := by
              rw [hΘ_eq]
        _ ≤ ENat.toENNReal (ktSingleTestTime X α T Θ₀L ω) :=
              detectionDelay_repeatedFCSStoppingTime_le_ktSingleTestTime X α T Θ₀L ω
        _ ≤ ENat.toENNReal (σL ω) := ENat.toENNReal_mono hLω
    have hdom_lint := lintegral_mono_ae hdom_ae
    refine ⟨(hdom_lint.trans_lt (lt_top_iff_ne_top.mpr hσL_fin)).ne, ?_⟩
    refine (ENNReal.toReal_mono hσL_fin hdom_lint).trans (hσL_le.trans ?_)
    exact div_le_div_of_nonneg_right (by dsimp [C₀]; linarith) hK₂_pos.le
  · obtain ⟨_, σR, _, hσR_ae, hσR_fin, hσR_le⟩ :=
      partitioned_delay_right_bound hX_meas hX_mem hp₁ hindep hlaw hΘ₀_Icc hK₂_pos hR (hmR_lt hR)
        α hα0 hα1
    have hΘ_eq : Θ₀ = Θ₀R := by
      rw [hsplit_eq, Set.not_nonempty_iff_eq_empty.mp hL, Set.empty_union]
    have hdom_ae : ∀ᵐ ω ∂P,
        detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ≤
          ENat.toENNReal (σR ω) := by
      filter_upwards [hσR_ae] with ω hRω
      calc detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω
          = detectionDelay (repeatedFCSStoppingTime Θ₀R (ktBettingCS X α)) T ω := by
              rw [hΘ_eq]
        _ ≤ ENat.toENNReal (ktSingleTestTime X α T Θ₀R ω) :=
              detectionDelay_repeatedFCSStoppingTime_le_ktSingleTestTime X α T Θ₀R ω
        _ ≤ ENat.toENNReal (σR ω) := ENat.toENNReal_mono hRω
    have hdom_lint := lintegral_mono_ae hdom_ae
    refine ⟨(hdom_lint.trans_lt (lt_top_iff_ne_top.mpr hσR_fin)).ne, ?_⟩
    refine (ENNReal.toReal_mono hσR_fin hdom_lint).trans (hσR_le.trans ?_)
    exact div_le_div_of_nonneg_right (by dsimp [C₀]; linarith) hK₂_pos.le
  · exfalso
    obtain ⟨θ, hθ, _⟩ := hIoo
    rw [hsplit_eq] at hθ
    exact hθ.elim (fun h ↦ hL ⟨θ, h⟩) (fun h ↦ hR ⟨θ, h⟩)

private lemma isBigO_log_div_of_le {f : ℝ → ℝ} {A B innerRate outerRate : ℝ}
    (hinner : 0 < innerRate) (houter : 0 < outerRate) (hf_nn : ∀ α, 0 ≤ f α)
    (hf_le : ∀ α ∈ Set.Ioo (0 : ℝ) 1, f α ≤ (A * Real.log (2 / α) + B) / outerRate) :
    f =O[𝓝[>] (0 : ℝ)] fun α ↦ Real.log (1 / (α * innerRate)) / outerRate := by
  set D : ℝ := max 0 (A * Real.log (2 * innerRate) + B)
  set C : ℝ := A + D
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  set δ := min (1 : ℝ) (1 / (Real.exp 1 * innerRate))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds hδ_pos] with α hα_lt hα_pos
  change 0 < α at hα_pos
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt.trans_le (min_le_left _ _)⟩
  have hα_small : α ≤ 1 / (Real.exp 1 * innerRate) := hα_lt.le.trans (min_le_right _ _)
  have hlog_ge1 : 1 ≤ Real.log (1 / (α * innerRate)) := by
    have hmul : Real.exp 1 ≤ 1 / (α * innerRate) := by
      rw [le_div_iff₀ (mul_pos hα_pos hinner)]
      have h1 : α * (Real.exp 1 * innerRate) ≤ 1 :=
        (le_div_iff₀ (mul_pos (Real.exp_pos 1) hinner)).mp hα_small
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / (α * innerRate)) := Real.log_le_log (Real.exp_pos 1) hmul
  have hlog_split :
      Real.log (2 / α) = Real.log (1 / (α * innerRate)) + Real.log (2 * innerRate) := by
    have hrew : 2 / α = (1 / (α * innerRate)) * (2 * innerRate) := by
      field_simp [hα_pos.ne', hinner.ne']
    rw [hrew, Real.log_mul (by positivity) (by positivity)]
  have hnum_le : A * Real.log (2 / α) + B ≤ C * Real.log (1 / (α * innerRate)) := by
    rw [hlog_split]
    have hD_ge : A * Real.log (2 * innerRate) + B ≤ D * Real.log (1 / (α * innerRate)) :=
      (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hlog_ge1)
    dsimp [C]; linarith
  have hrhs_pos : 0 ≤ Real.log (1 / (α * innerRate)) / outerRate :=
    div_nonneg (by linarith) houter.le
  rw [Real.norm_of_nonneg (hf_nn α), Real.norm_of_nonneg hrhs_pos]
  exact (hf_le α hα_Ioo).trans ((div_le_div_of_nonneg_right hnum_le houter.le).trans_eq (by ring))

/-- **Partitioned bounded-mean SCD (ARL & explicit delay)**:
for `[0, 1]`-valued observations adapted to `ℱ` and a known pre-change parameter set
`Θ₀ ⊆ [0, 1]` separated from the post-change mean `θ₁ = ∫ x, x ∂p₁` (`0 < infDist θ₁ Θ₀`) with
`(Θ₀ ∩ (0, 1)).Nonempty`:
1. `0 < K₂ < ∞` (`K₂ := (klInfSet p₁ Θ₀).toReal`).
2. There exists a constant `C₀ ≥ 0` independent of `α ∈ (0, 1)` such that for every
   `α ∈ (0, 1)`, under any pre-change law `P₀` with conditional mean `θ₀ ∈ Θ₀` we have
   `E_∞[τ] ≥ 1 / α`, and for any post-change law `P` whose post-change increments
   `(X (T + k))_{k ≥ 0}` are i.i.d. with law `p₁`, the detection delay is finite and satisfies
   `E_T[(τ - T)^+] ≤ (8 * Real.log (2 / α) + C₀) / K₂`. -/
theorem boundedMean_partitioned_arl_and_delay {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {Θ₀ : Set ℝ} {θ₀ : ℝ}
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (hX₀_mem : ∀ k, ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond₀ : ∀ k, P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ θ₀) (hθ₀ : θ₀ ∈ Θ₀)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    (hΘ₀_Icc : Θ₀ ⊆ Set.Icc (0 : ℝ) 1)
    (hdist : 0 < Metric.infDist (∫ x, x ∂p₁) Θ₀)
    (hIoo : (Θ₀ ∩ Set.Ioo (0 : ℝ) 1).Nonempty) :
    let K₂ := (klInfSet p₁ Θ₀).toReal
    0 < K₂ ∧
      klInfSet p₁ Θ₀ ≠ ⊤ ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        let τ := repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)
        ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ∧
        ∫⁻ ω, detectionDelay τ T ω ∂P ≠ ⊤ ∧
        (∫⁻ ω, detectionDelay τ T ω ∂P).toReal ≤ (8 * Real.log (2 / α) + C₀) / K₂ := by
  have hX_amb (k : ℕ) : Measurable (X k) := ((hX_meas k).mono (ℱ.le (k + 1))).measurable
  obtain ⟨hK₂_pos, hK₂_fin, hC₀_nn, hbound⟩ := partitioned_delay_bound_aux hX_amb hX_mem hp₁
    hindep_post hlaw_post hΘ₀_Icc hdist hIoo
  refine ⟨hK₂_pos, hK₂_fin, _, hC₀_nn, fun α hα ↦ ?_⟩
  obtain ⟨hfin, hle⟩ := hbound α hα
  exact ⟨ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime hX_meas hX₀_mem hθ₀
    hcond₀ hα.1, hfin, hle⟩

/-- **Explicit closed-form interior specialization of partitioned bounded-mean SCD**: when
`Θ₀ ⊆ Set.Icc a b` with `0 < a` and `b < 1`, the partitioned KT repeated-FCS detector satisfies
`E_∞[τ] ≥ 1 / α` and the explicit non-asymptotic delay bound
`E_T[(τ - T)^+] ≤`
`(8 * log(2 / α) + 4 * max 0 (log(2 / K₂)) + 4 * log(1 / a) + 4 * log(1 / (1 - b))) / K₂`. -/
theorem boundedMean_partitioned_arl_and_delay_interior {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {Θ₀ : Set ℝ} {a b θ₀ α : ℝ}
    (ha : 0 < a) (hb : b < 1) (hΘ₀_ab : Θ₀ ⊆ Set.Icc a b)
    (hα0 : 0 < α) (hα1 : α < 1)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (hX₀_mem : ∀ k, ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond₀ : ∀ k, P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ θ₀) (hθ₀ : θ₀ ∈ Θ₀)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    (hdist : 0 < Metric.infDist (∫ x, x ∂p₁) Θ₀) :
    let τ := repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)
    let K₂ := (klInfSet p₁ Θ₀).toReal
    ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ∧
      0 < K₂ ∧
      klInfSet p₁ Θ₀ ≠ ⊤ ∧
      ∫⁻ ω, detectionDelay τ T ω ∂P ≠ ⊤ ∧
      (∫⁻ ω, detectionDelay τ T ω ∂P).toReal ≤
        (8 * Real.log (2 / α) + 4 * max 0 (Real.log (2 / K₂)) +
          4 * Real.log (1 / a) + 4 * Real.log (1 / (1 - b))) / K₂ := by
  have harl := ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime hX_meas hX₀_mem hθ₀
    hcond₀ hα0
  have hX_amb (k : ℕ) : Measurable (X k) := ((hX_meas k).mono (ℱ.le (k + 1))).measurable
  have hΘ₀_Icc : Θ₀ ⊆ Set.Icc (0 : ℝ) 1 := fun θ hθ ↦
    ⟨ha.le.trans (hΘ₀_ab hθ).1, (hΘ₀_ab hθ).2.trans hb.le⟩
  have hIoo : (Θ₀ ∩ Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨θ₀, hθ₀, lt_of_lt_of_le ha (hΘ₀_ab hθ₀).1, lt_of_le_of_lt (hΘ₀_ab hθ₀).2 hb⟩
  obtain ⟨hK₂_pos, hK₂_fin, _, hbound⟩ := partitioned_delay_bound_aux hX_amb hX_mem hp₁
    hindep_post hlaw_post hΘ₀_Icc hdist hIoo
  obtain ⟨hfin, hle⟩ := hbound α ⟨hα0, hα1⟩
  refine ⟨harl, hK₂_pos, hK₂_fin, hfin, hle.trans ?_⟩
  set θ₁ := ∫ x, x ∂p₁
  set K₂ := (klInfSet p₁ Θ₀).toReal
  set Θ₀R := Θ₀ ∩ Set.Ioi θ₁
  set Θ₀L := Θ₀ ∩ Set.Iio θ₁
  have hΘR_Icc : Θ₀R ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left.trans hΘ₀_Icc
  have hΘL_Icc : Θ₀L ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left.trans hΘ₀_Icc
  have hθ₀_ab := hΘ₀_ab hθ₀
  have ha_le1 : a ≤ 1 := hθ₀_ab.1.trans (hθ₀_ab.2.trans hb.le)
  have hlog_b_nn : 0 ≤ Real.log (1 / (1 - b)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hb)).mpr (by linarith [hθ₀_ab.1, hθ₀_ab.2, ha]))
  have hlog_a_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((one_le_div ha).mpr ha_le1)
  have hCR_le : partitionedDelayConstRight p₁ Θ₀ ≤
      2 * max 0 (Real.log (2 / K₂)) + 4 * Real.log (1 / (1 - b)) := by
    by_cases hR : Θ₀R.Nonempty
    · have hsInf_le : sInf Θ₀R ≤ b := by
        obtain ⟨θ, hθ⟩ := hR
        exact (csInf_le ⟨0, fun _ h ↦ (hΘR_Icc h).1⟩ hθ).trans (hΘ₀_ab hθ.1).2
      have hsInf_lt1 : sInf Θ₀R < 1 := lt_of_le_of_lt hsInf_le hb
      rw [partitionedDelayConstRight_of_lt_one p₁ hR hsInf_lt1]
      have hlog_sub : Real.log (1 / (1 - sInf Θ₀R)) ≤ Real.log (1 / (1 - b)) :=
        Real.log_le_log (one_div_pos.mpr (sub_pos.mpr hsInf_lt1))
          (one_div_le_one_div_of_le (sub_pos.mpr hb) (sub_le_sub_left hsInf_le 1))
      refine max_le (by positivity) ?_
      have hmaxK : Real.log (2 / K₂) ≤ max 0 (Real.log (2 / K₂)) := le_max_right _ _
      linarith
    · rw [partitionedDelayConstRight_of_not_nonempty p₁ hR]
      have : 0 ≤ max 0 (Real.log (2 / K₂)) := le_max_left _ _
      positivity
  have hCL_le : partitionedDelayConstLeft p₁ Θ₀ ≤
      2 * max 0 (Real.log (2 / K₂)) + 4 * Real.log (1 / a) := by
    by_cases hL : Θ₀L.Nonempty
    · have ha_le_sSup : a ≤ sSup Θ₀L := by
        obtain ⟨θ, hθ⟩ := hL
        exact (hΘ₀_ab hθ.1).1.trans (le_csSup ⟨1, fun _ h ↦ (hΘL_Icc h).2⟩ hθ)
      have hsSup_pos : 0 < sSup Θ₀L := lt_of_lt_of_le ha ha_le_sSup
      rw [partitionedDelayConstLeft_of_pos p₁ hL hsSup_pos]
      have hlog_sub : Real.log (1 / sSup Θ₀L) ≤ Real.log (1 / a) :=
        Real.log_le_log (one_div_pos.mpr hsSup_pos) (one_div_le_one_div_of_le ha ha_le_sSup)
      refine max_le (by positivity) ?_
      have hmaxK : Real.log (2 / K₂) ≤ max 0 (Real.log (2 / K₂)) := le_max_right _ _
      linarith
    · rw [partitionedDelayConstLeft_of_not_nonempty p₁ hL]
      have : 0 ≤ max 0 (Real.log (2 / K₂)) := le_max_left _ _
      positivity
  refine div_le_div_of_nonneg_right ?_ hK₂_pos.le
  linarith

/-- **Asymptotic partitioned bounded-mean delay (`O(log(1 / (α * K₂)) / K₂)`)**: for fixed
post-change observations `(X (T + k))_{k ≥ 0}` i.i.d. with law `p₁` and pre-change set
`Θ₀ ⊆ [0, 1]` with `0 < infDist θ₁ Θ₀` and `(Θ₀ ∩ (0, 1)).Nonempty`, the expected detection delay
of `repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)` is `O(Real.log (1 / (α * K₂)) / K₂)` as
`α → 0⁺`. -/
theorem boundedMean_partitioned_delay_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {p₁ : Measure ℝ}
    [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁) {Θ₀ : Set ℝ}
    (hΘ₀_Icc : Θ₀ ⊆ Set.Icc (0 : ℝ) 1)
    (hdist : 0 < Metric.infDist (∫ x, x ∂p₁) Θ₀)
    (hIoo : (Θ₀ ∩ Set.Ioo (0 : ℝ) 1).Nonempty) :
    let K₂ := (klInfSet p₁ Θ₀).toReal
    (fun α ↦ (∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P).toReal)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ Real.log (1 / (α * K₂)) / K₂) := by
  intro K₂
  obtain ⟨hK₂_pos, _, _, hbound⟩ := partitioned_delay_bound_aux hX_meas hX_mem hp₁
    hindep_post hlaw_post hΘ₀_Icc hdist hIoo
  exact isBigO_log_div_of_le (A := 8) (B := partitionedDelayConstLeft p₁ Θ₀ +
    partitionedDelayConstRight p₁ Θ₀) hK₂_pos hK₂_pos (fun _ ↦ ENNReal.toReal_nonneg)
    fun α hα ↦ (hbound α hα).2

/-- **Asymptotic Pinsker bound (`O(log(1 / (α * Δ)) / Δ^2)`) for partitioned bounded-mean SCD**
where `Δ = Metric.infDist θ₁ Θ₀`. -/
theorem boundedMean_pinsker_partitioned_delay_isBigO {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) {p₁ : Measure ℝ}
    [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁) {Θ₀ : Set ℝ}
    (hΘ₀_Icc : Θ₀ ⊆ Set.Icc (0 : ℝ) 1)
    (hdist : 0 < Metric.infDist (∫ x, x ∂p₁) Θ₀)
    (hIoo : (Θ₀ ∩ Set.Ioo (0 : ℝ) 1).Nonempty) :
    let Δ := Metric.infDist (∫ x, x ∂p₁) Θ₀
    (fun α ↦ (∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P).toReal)
      =O[𝓝[>] (0 : ℝ)] (fun α ↦ Real.log (1 / (α * Δ)) / Δ ^ 2) := by
  intro Δ
  obtain ⟨hK₂_pos, hK₂_fin, _, hbound⟩ := partitioned_delay_bound_aux hX_meas hX_mem hp₁
    hindep_post hlaw_post hΘ₀_Icc hdist hIoo
  set K₂ := (klInfSet p₁ Θ₀).toReal
  set C₀ := partitionedDelayConstLeft p₁ Θ₀ + partitionedDelayConstRight p₁ Θ₀
  have hPinsker : 2 * Δ ^ 2 ≤ K₂ :=
    (ENNReal.ofReal_le_iff_le_toReal hK₂_fin).mp (two_mul_sq_infDist_le_klInfSet hp₁ Θ₀)
  refine isBigO_log_div_of_le (A := 4) (B := C₀ / 2) hdist (sq_pos_of_pos hdist)
    (fun _ ↦ ENNReal.toReal_nonneg) fun α hα ↦ ?_
  have hle := (hbound α hα).2
  have hC₀_nn : 0 ≤ 8 * Real.log (2 / α) + C₀ :=
    nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans hle) (inv_pos.mpr hK₂_pos)
  calc (∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P).toReal
      ≤ (8 * Real.log (2 / α) + C₀) / K₂ := hle
    _ ≤ (8 * Real.log (2 / α) + C₀) / (2 * Δ ^ 2) :=
        div_le_div_of_nonneg_left hC₀_nn (by positivity) hPinsker
    _ = (4 * Real.log (2 / α) + C₀ / 2) / Δ ^ 2 := by ring

/-- **Boundary `{0, 1}` specialization of partitioned bounded-mean SCD**: when `Θ₀ ⊆ {0, 1}`
with `θ₀ ∈ Θ₀` and the post-change mean satisfies `0 < ∫ x, x ∂p₁ < 1` (so `(Θ₀ ∩ (0, 1)) = ∅`
and `K₂` may be `⊤`), `p₁.real {0} < 1`, `p₁.real {1} < 1`, and for every `α ∈ (0, 1)`, the
partitioned KT repeated-FCS detector satisfies `E_∞[τ] ≥ 1 / α` and
`E_T[(τ - T)^+] ≤ 1 / (1 - p₁.real {0}) + 1 / (1 - p₁.real {1})` uniformly in `α`. -/
theorem boundedMean_partitioned_boundary_arl_and_delay {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {Θ₀ : Set ℝ} {θ₀ : ℝ}
    (hΘ₀ : Θ₀ ⊆ ({0, 1} : Set ℝ)) (hθ₀ : θ₀ ∈ Θ₀)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (hX₀_mem : ∀ k, ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond₀ : ∀ k, P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ θ₀)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    (hθ₁_pos : 0 < ∫ x, x ∂p₁) (hθ₁_lt1 : ∫ x, x ∂p₁ < 1) :
    p₁.real {0} < 1 ∧ p₁.real {1} < 1 ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        let τ := repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)
        ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ∧
        ∫⁻ ω, detectionDelay τ T ω ∂P ≠ ⊤ ∧
        (∫⁻ ω, detectionDelay τ T ω ∂P).toReal ≤
          1 / (1 - p₁.real {0}) + 1 / (1 - p₁.real {1}) := by
  have hX_amb (k : ℕ) : Measurable (X k) := ((hX_meas k).mono (ℱ.le (k + 1))).measurable
  obtain ⟨hq0_lt, hb0_le⟩ :=
    lintegral_ktBoundaryZeroTime_le hX_amb hX_mem hp₁ hindep_post hlaw_post hθ₁_pos
  obtain ⟨hq1_lt, hb1_le⟩ :=
    lintegral_ktBoundaryOneTime_le hX_amb hX_mem hindep_post hlaw_post hθ₁_lt1
  refine ⟨hq0_lt, hq1_lt, fun α ⟨hα0, _⟩ ↦ ?_⟩
  have hΘ₀_union : Θ₀ ⊆ ({0} : Set ℝ) ∪ {1} := fun x hx ↦ hΘ₀ hx
  have hae_all : ∀ᵐ ω ∂P, ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun t ↦ hX_mem (T + t)
  have hdom_ae : ∀ᵐ ω ∂P,
      detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ≤
        ENat.toENNReal (ktBoundaryZeroTime X T ω) +
          ENat.toENNReal (ktBoundaryOneTime X T ω) := by
    filter_upwards [hae_all] with ω hω
    calc detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω
        ≤ detectionDelay (repeatedFCSStoppingTime ({0} ∪ {1}) (ktBettingCS X α)) T ω :=
          tsub_le_tsub_right
            (ENat.toENNReal_mono (repeatedFCSStoppingTime_mono_set hΘ₀_union _ ω)) _
      _ ≤ ENat.toENNReal (ktSingleTestTime X α T {0} ω) +
            ENat.toENNReal (ktSingleTestTime X α T {1} ω) :=
          detectionDelay_repeatedFCSStoppingTime_union_le X α T {0} {1} ω
      _ ≤ ENat.toENNReal (ktBoundaryZeroTime X T ω) +
            ENat.toENNReal (ktBoundaryOneTime X T ω) :=
          add_le_add (ENat.toENNReal_mono (ktSingleTestTime_singleton_zero_le hω))
            (ENat.toENNReal_mono (ktSingleTestTime_singleton_one_le hω))
  have hmeas0 : Measurable fun ω ↦ ENat.toENNReal (ktBoundaryZeroTime X T ω) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (measurable_ktBoundaryZeroTime hX_amb T)
  have h1q0_pos : 0 < 1 - p₁.real {0} := sub_pos.mpr hq0_lt
  have h1q1_pos : 0 < 1 - p₁.real {1} := sub_pos.mpr hq1_lt
  have hdom_lint :
      ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P ≤
        ENNReal.ofReal (1 / (1 - p₁.real {0}) + 1 / (1 - p₁.real {1})) := by
    calc ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)) T ω ∂P
        ≤ ∫⁻ ω, (ENat.toENNReal (ktBoundaryZeroTime X T ω) +
            ENat.toENNReal (ktBoundaryOneTime X T ω)) ∂P := lintegral_mono_ae hdom_ae
      _ = ∫⁻ ω, ENat.toENNReal (ktBoundaryZeroTime X T ω) ∂P +
            ∫⁻ ω, ENat.toENNReal (ktBoundaryOneTime X T ω) ∂P := lintegral_add_left hmeas0 _
      _ ≤ ENNReal.ofReal (1 / (1 - p₁.real {0})) + ENNReal.ofReal (1 / (1 - p₁.real {1})) :=
          add_le_add hb0_le hb1_le
      _ = ENNReal.ofReal (1 / (1 - p₁.real {0}) + 1 / (1 - p₁.real {1})) :=
          (ENNReal.ofReal_add (div_nonneg zero_le_one h1q0_pos.le)
            (div_nonneg zero_le_one h1q1_pos.le)).symm
  refine ⟨ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime hX_meas hX₀_mem hθ₀
    hcond₀ hα0, (hdom_lint.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  have hnn : 0 ≤ 1 / (1 - p₁.real {0}) + 1 / (1 - p₁.real {1}) := by positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdom_lint).trans_eq (ENNReal.toReal_ofReal hnn)

/-- **Boundary `{0}` specialization of partitioned bounded-mean SCD**: when `Θ₀ = {0}` and
`0 < ∫ x, x ∂p₁` (including `∫ x, x ∂p₁ = 1`), `p₁.real {0} < 1`, and for every `α ∈ (0, 1)`, the
partitioned KT repeated-FCS detector satisfies `E_∞[τ] ≥ 1 / α` and
`E_T[(τ - T)^+] ≤ 1 / (1 - p₁.real {0})` uniformly in `α`. -/
theorem boundedMean_partitioned_boundary_arl_and_delay_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (hX₀_mem : ∀ k, ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond₀ : ∀ k, P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ (0 : ℝ))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    (hθ₁_pos : 0 < ∫ x, x ∂p₁) :
    p₁.real {0} < 1 ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        let τ := repeatedFCSStoppingTime ({0} : Set ℝ) (ktBettingCS X α)
        ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ∧
        ∫⁻ ω, detectionDelay τ T ω ∂P ≠ ⊤ ∧
        (∫⁻ ω, detectionDelay τ T ω ∂P).toReal ≤ 1 / (1 - p₁.real {0}) := by
  have hX_amb (k : ℕ) : Measurable (X k) := ((hX_meas k).mono (ℱ.le (k + 1))).measurable
  obtain ⟨hq0_lt, hb0_le⟩ :=
    lintegral_ktBoundaryZeroTime_le hX_amb hX_mem hp₁ hindep_post hlaw_post hθ₁_pos
  refine ⟨hq0_lt, fun α ⟨hα0, _⟩ ↦ ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun t ↦ hX_mem (T + t)
  have hdom_ae : ∀ᵐ ω ∂P,
      detectionDelay (repeatedFCSStoppingTime ({0} : Set ℝ) (ktBettingCS X α)) T ω ≤
        ENat.toENNReal (ktBoundaryZeroTime X T ω) := by
    filter_upwards [hae_all] with ω hω
    exact (detectionDelay_repeatedFCSStoppingTime_le_ktSingleTestTime X α T {0} ω).trans
      (ENat.toENNReal_mono (ktSingleTestTime_singleton_zero_le hω))
  have hdom_lint :
      ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime ({0} : Set ℝ) (ktBettingCS X α)) T ω ∂P ≤
        ENNReal.ofReal (1 / (1 - p₁.real {0})) :=
    (lintegral_mono_ae hdom_ae).trans hb0_le
  have h1q0_pos : 0 < 1 - p₁.real {0} := sub_pos.mpr hq0_lt
  refine ⟨ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime hX_meas hX₀_mem
    (Set.mem_singleton 0) hcond₀ hα0, (hdom_lint.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdom_lint).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg zero_le_one h1q0_pos.le))

/-- **Boundary `{1}` specialization of partitioned bounded-mean SCD**: when `Θ₀ = {1}` and
`∫ x, x ∂p₁ < 1` (including `∫ x, x ∂p₁ = 0`), `p₁.real {1} < 1`, and for every `α ∈ (0, 1)`, the
partitioned KT repeated-FCS detector satisfies `E_∞[τ] ≥ 1 / α` and
`E_T[(τ - T)^+] ≤ 1 / (1 - p₁.real {1})` uniformly in `α`. -/
theorem boundedMean_partitioned_boundary_arl_and_delay_one {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (hX₀_mem : ∀ k, ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond₀ : ∀ k, P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ (1 : ℝ))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    (hθ₁_lt1 : ∫ x, x ∂p₁ < 1) :
    p₁.real {1} < 1 ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        let τ := repeatedFCSStoppingTime ({1} : Set ℝ) (ktBettingCS X α)
        ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ∧
        ∫⁻ ω, detectionDelay τ T ω ∂P ≠ ⊤ ∧
        (∫⁻ ω, detectionDelay τ T ω ∂P).toReal ≤ 1 / (1 - p₁.real {1}) := by
  have hX_amb (k : ℕ) : Measurable (X k) := ((hX_meas k).mono (ℱ.le (k + 1))).measurable
  obtain ⟨hq1_lt, hb1_le⟩ :=
    lintegral_ktBoundaryOneTime_le hX_amb hX_mem hindep_post hlaw_post hθ₁_lt1
  refine ⟨hq1_lt, fun α ⟨hα0, _⟩ ↦ ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ t, X (T + t) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun t ↦ hX_mem (T + t)
  have hdom_ae : ∀ᵐ ω ∂P,
      detectionDelay (repeatedFCSStoppingTime ({1} : Set ℝ) (ktBettingCS X α)) T ω ≤
        ENat.toENNReal (ktBoundaryOneTime X T ω) := by
    filter_upwards [hae_all] with ω hω
    exact (detectionDelay_repeatedFCSStoppingTime_le_ktSingleTestTime X α T {1} ω).trans
      (ENat.toENNReal_mono (ktSingleTestTime_singleton_one_le hω))
  have hdom_lint :
      ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime ({1} : Set ℝ) (ktBettingCS X α)) T ω ∂P ≤
        ENNReal.ofReal (1 / (1 - p₁.real {1})) :=
    (lintegral_mono_ae hdom_ae).trans hb1_le
  have h1q1_pos : 0 < 1 - p₁.real {1} := sub_pos.mpr hq1_lt
  refine ⟨ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime hX_meas hX₀_mem
    (Set.mem_singleton 1) hcond₀ hα0, (hdom_lint.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdom_lint).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg zero_le_one h1q1_pos.le))

/-- **Complete boundary `{0, 1}` partitioned theorem under `0 < Metric.infDist`**: for every
nonempty subset `Θ₀ ⊆ {0, 1}` with `θ₀ ∈ Θ₀` and `0 < Metric.infDist (∫ x, x ∂p₁) Θ₀` (closing
the dichotomy alongside `boundedMean_partitioned_arl_and_delay` across all `Θ₀ ⊆ [0, 1]`),
the partitioned KT repeated-FCS detector has `E_∞[τ] ≥ 1 / α` and `O(1)` finite detection delay
uniformly in `α ∈ (0, 1)`. -/
theorem boundedMean_partitioned_boundary_arl_and_delay_of_infDist {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {Θ₀ : Set ℝ} {θ₀ : ℝ}
    (hΘ₀ : Θ₀ ⊆ ({0, 1} : Set ℝ)) (hθ₀ : θ₀ ∈ Θ₀)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (hX₀_mem : ∀ k, ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond₀ : ∀ k, P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ θ₀)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    (hdist : 0 < Metric.infDist (∫ x, x ∂p₁) Θ₀) :
    ((0 : ℝ) ∈ Θ₀ → p₁.real {0} < 1) ∧
      ((1 : ℝ) ∈ Θ₀ → p₁.real {1} < 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ((0 : ℝ) ∈ Θ₀ → (1 : ℝ) ∉ Θ₀ → C = 1 / (1 - p₁.real {0})) ∧
        ((1 : ℝ) ∈ Θ₀ → (0 : ℝ) ∉ Θ₀ → C = 1 / (1 - p₁.real {1})) ∧
        ((0 : ℝ) ∈ Θ₀ → (1 : ℝ) ∈ Θ₀ → C = 1 / (1 - p₁.real {0}) + 1 / (1 - p₁.real {1})) ∧
        ∀ α ∈ Set.Ioo (0 : ℝ) 1,
          let τ := repeatedFCSStoppingTime Θ₀ (ktBettingCS X α)
          ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ∧
          ∫⁻ ω, detectionDelay τ T ω ∂P ≠ ⊤ ∧
          (∫⁻ ω, detectionDelay τ T ω ∂P).toReal ≤ C := by
  have hmean := integral_mem_Icc_zero_one hp₁
  have hθ₁_pos_of_0 : (0 : ℝ) ∈ Θ₀ → 0 < ∫ x, x ∂p₁ := fun h0 ↦ by
    have h0_le : 0 < dist (∫ x, x ∂p₁) (0 : ℝ) :=
      lt_of_lt_of_le hdist (Metric.infDist_le_dist_of_mem h0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hmean.1] at h0_le
    exact h0_le
  have hθ₁_lt1_of_1 : (1 : ℝ) ∈ Θ₀ → ∫ x, x ∂p₁ < 1 := fun h1 ↦ by
    have h1_le : 0 < dist (∫ x, x ∂p₁) (1 : ℝ) :=
      lt_of_lt_of_le hdist (Metric.infDist_le_dist_of_mem h1)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmean.2)] at h1_le
    linarith
  by_cases h0 : (0 : ℝ) ∈ Θ₀ <;> by_cases h1 : (1 : ℝ) ∈ Θ₀
  · obtain ⟨hq0, hq1, hres⟩ := boundedMean_partitioned_boundary_arl_and_delay hX_meas hΘ₀ hθ₀ P₀
      hX₀_mem hcond₀ P hX_mem hp₁ hindep_post hlaw_post (hθ₁_pos_of_0 h0) (hθ₁_lt1_of_1 h1)
    exact ⟨fun _ ↦ hq0, fun _ ↦ hq1, 1 / (1 - p₁.real {0}) + 1 / (1 - p₁.real {1}),
      add_nonneg (div_nonneg zero_le_one (sub_pos.mpr hq0).le)
        (div_nonneg zero_le_one (sub_pos.mpr hq1).le),
      fun _ hnot ↦ absurd h1 hnot, fun _ hnot ↦ absurd h0 hnot, fun _ _ ↦ rfl, hres⟩
  · have hΘ₀_eq : Θ₀ = {0} := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ Set.mem_singleton_iff.mp hx ▸ h0⟩
      rcases hΘ₀ hx with rfl | rfl
      · exact Set.mem_singleton 0
      · exact absurd hx h1
    have hθ₀_eq : θ₀ = 0 := Set.mem_singleton_iff.mp (hΘ₀_eq ▸ hθ₀)
    subst hΘ₀_eq; subst hθ₀_eq
    obtain ⟨hq0, hres⟩ := boundedMean_partitioned_boundary_arl_and_delay_zero hX_meas P₀ hX₀_mem
      hcond₀ P hX_mem hp₁ hindep_post hlaw_post (hθ₁_pos_of_0 h0)
    exact ⟨fun _ ↦ hq0, fun hmem ↦ absurd hmem h1, 1 / (1 - p₁.real {0}),
      div_nonneg zero_le_one (sub_pos.mpr hq0).le, fun _ _ ↦ rfl,
      fun hmem _ ↦ absurd hmem h1, fun _ hmem ↦ absurd hmem h1, hres⟩
  · have hΘ₀_eq : Θ₀ = {1} := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ Set.mem_singleton_iff.mp hx ▸ h1⟩
      rcases hΘ₀ hx with rfl | rfl
      · exact absurd hx h0
      · exact Set.mem_singleton 1
    have hθ₀_eq : θ₀ = 1 := Set.mem_singleton_iff.mp (hΘ₀_eq ▸ hθ₀)
    subst hΘ₀_eq; subst hθ₀_eq
    obtain ⟨hq1, hres⟩ := boundedMean_partitioned_boundary_arl_and_delay_one hX_meas P₀ hX₀_mem
      hcond₀ P hX_mem hindep_post hlaw_post (hθ₁_lt1_of_1 h1)
    exact ⟨fun hmem ↦ absurd hmem h0, fun _ ↦ hq1, 1 / (1 - p₁.real {1}),
      div_nonneg zero_le_one (sub_pos.mpr hq1).le, fun hmem _ ↦ absurd hmem h0,
      fun _ _ ↦ rfl, fun hmem _ ↦ absurd hmem h0, hres⟩
  · exfalso
    rcases hΘ₀ hθ₀ with hmem0 | hmem1
    · exact h0 (hmem0 ▸ hθ₀)
    · exact h1 (hmem1 ▸ hθ₀)

end PartitionedMain

/-! ### Section 2: Concrete non-degenerate infinite-horizon Bernoulli witness -/

section Witness

private lemma twoPoint_integral {a b : ℝ} (f : ℝ → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1) =
      ENNReal.toReal (ENNReal.ofReal a) * f 0 + ENNReal.toReal (ENNReal.ofReal b) * f 1 := by
  have h1 : Integrable f (ENNReal.ofReal a • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal b • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

private lemma twoPoint_prob_Icc_mean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let p : Measure ℝ := ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1
    IsProbabilityMeasure p ∧ (∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ x, x ∂p = b := by
  intro p
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [p, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  · rw [ae_add_measure_iff]
    exact ⟨by rw [ae_iff]; simp, by rw [ae_iff]; simp⟩
  · dsimp [p]
    rw [twoPoint_integral (fun x : ℝ ↦ x), ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    ring

private lemma log_2048_lt_8 : Real.log 2048 < 8 := by
  have h2048 : (2048 : ℝ) < Real.exp 8 := by
    have he := Real.exp_one_gt_d9
    have he2 : (7 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    have he4 : (49 : ℝ) < Real.exp 1 ^ 4 := by nlinarith
    have he8 : (2048 : ℝ) < Real.exp 1 ^ 8 := by nlinarith
    simpa [← Real.exp_nat_mul] using he8
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2048

/-- **Concrete intended-domain witness for bounded-mean SCD**: on the infinite product space
`Ω = ℕ → ℝ` with coordinate stream `X k ω = ω k`, prefix filtration `ℱ`, pre-change
`Bernoulli(1/4)` law `P_inf`, post-change `Bernoulli(3/4)` law `P_T` at changepoint `T = 3000`,
significance level `α = 1 / 8`, and partitioned null `Θ₀ = [1 / 8, 3 / 8]`:
both the non-partitioned and partitioned KT repeated-FCS detectors simultaneously satisfy
ARL `E_∞[τ] ≥ 8`, `7 / 8 ≤ P_T.real ℰ`, and finite explicit detection-delay bounds. -/
theorem exists_nontrivial_boundedMean_witness :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
        (P_inf P_T : Measure (ℕ → ℝ)) (p₁ : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P_inf ∧ IsProbabilityMeasure P_T ∧ IsProbabilityMeasure p₁ ∧
        (∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) ∧
        (∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∫ x, x ∂p₁ = 3 / 4 ∧
        ENNReal.ofReal 8 ≤
          ∫⁻ ω, ENat.toENNReal (nonPartitionedFCSStoppingTime (ktBettingCS X (1 / 8)) ω) ∂P_inf ∧
        7 / 8 ≤ P_T.real {ω | ∀ n ∈ Set.Icc 1 3000, (1 / 4 : ℝ) ∈ ktBettingCS X (1 / 8) 0 n ω} ∧
        ∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime (ktBettingCS X (1 / 8))) 3000 ω
          ∂P_T[|{ω | ∀ n ∈ Set.Icc 1 3000, (1 / 4 : ℝ) ∈ ktBettingCS X (1 / 8) 0 n ω}] ≠ ⊤ ∧
        ENNReal.ofReal 8 ≤
          ∫⁻ ω, ENat.toENNReal
            (repeatedFCSStoppingTime (Set.Icc (1 / 8 : ℝ) (3 / 8)) (ktBettingCS X (1 / 8)) ω)
            ∂P_inf ∧
        ∫⁻ ω, detectionDelay
          (repeatedFCSStoppingTime (Set.Icc (1 / 8 : ℝ) (3 / 8)) (ktBettingCS X (1 / 8))) 3000 ω
          ∂P_T ≠ ⊤ := by
  let μ₀ : Measure ℝ := bernoulliQuarterMeasure
  let μ₁ : Measure ℝ :=
    ENNReal.ofReal (1 / 4) • Measure.dirac 0 + ENNReal.ofReal (3 / 4) • Measure.dirac 1
  have hμ₀_aux := twoPoint_prob_Icc_mean (a := 3 / 4) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← bernoulliQuarterMeasure_def] at hμ₀_aux
  have hμ₀_Icc : ∀ᵐ x ∂μ₀, x ∈ Set.Icc (0 : ℝ) 1 := hμ₀_aux.2.1
  have hμ₀_mean : ∫ x, x ∂μ₀ = 1 / 4 := hμ₀_aux.2.2
  have hμ₁_aux := twoPoint_prob_Icc_mean (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hμ₁_prob : IsProbabilityMeasure μ₁ := hμ₁_aux.1
  have hμ₁_Icc : ∀ᵐ x ∂μ₁, x ∈ Set.Icc (0 : ℝ) 1 := hμ₁_aux.2.1
  have hμ₁_mean : ∫ x, x ∂μ₁ = 3 / 4 := hμ₁_aux.2.2
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let P_T : Measure (ℕ → ℝ) := Measure.infinitePi (fun k : ℕ ↦ if k < 3000 then μ₀ else μ₁)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_amb (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  let ℱ := prefixFiltration X hX_amb
  have hX_meas (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (X k) :=
    (measurable_prefixFiltration_succ X hX_amb k).stronglyMeasurable
  have hind_inf : iIndepFun X P_inf :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hind_T : iIndepFun X P_T :=
    iIndepFun_infinitePi (P := fun k : ℕ ↦ if k < 3000 then μ₀ else μ₁)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hlaw_inf (k : ℕ) : Measure.map (X k) P_inf = μ₀ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) k
  have hlaw_T (k : ℕ) : Measure.map (X k) P_T = if k < 3000 then μ₀ else μ₁ :=
    Measure.infinitePi_map_eval (fun j : ℕ ↦ if j < 3000 then μ₀ else μ₁) k
  have hX₀_mem (k : ℕ) : ∀ᵐ ω ∂P_inf, X k ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hlaw_inf k] at hμ₀_Icc
    exact (ae_map_iff (p := fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1)
      (hX_amb k).aemeasurable measurableSet_Icc).mp hμ₀_Icc
  have hX_mem (k : ℕ) : ∀ᵐ ω ∂P_T, X k ω ∈ Set.Icc (0 : ℝ) 1 := by
    have hlaw_k : ∀ᵐ x ∂(Measure.map (X k) P_T), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hlaw_T k]; split_ifs <;> [exact hμ₀_Icc; exact hμ₁_Icc]
    exact (ae_map_iff (p := fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1)
      (hX_amb k).aemeasurable measurableSet_Icc).mp hlaw_k
  have hcond_inf (k : ℕ) : P_inf[X k | ℱ k] =ᵐ[P_inf] fun _ ↦ (1 / 4 : ℝ) := by
    have hce := condExp_comp_of_indep hX_meas (hind_inf.indep_prefixFiltration hX_amb) id
      measurable_id k
    have hint : ∫ ω, X k ω ∂P_inf = 1 / 4 := by
      rw [← hμ₀_mean, ← hlaw_inf k, integral_map (hX_amb k).aemeasurable
        (measurable_id' : Measurable fun x : ℝ ↦ x).aestronglyMeasurable]
    filter_upwards [hce] with ω hω
    simpa [hint] using hω
  have hcond_pre (k : ℕ) (hk : k < 3000) : P_T[X k | ℱ k] =ᵐ[P_T] fun _ ↦ (1 / 4 : ℝ) := by
    have hce := condExp_comp_of_indep hX_meas (hind_T.indep_prefixFiltration hX_amb) id
      measurable_id k
    have hint : ∫ ω, X k ω ∂P_T = 1 / 4 := by
      have hk_law : Measure.map (X k) P_T = μ₀ := by rw [hlaw_T k, ite_eq_left hk]
      rw [← hμ₀_mean, ← hk_law, integral_map (hX_amb k).aemeasurable
        (measurable_id' : Measurable fun x : ℝ ↦ x).aestronglyMeasurable]
    filter_upwards [hce] with ω hω
    simpa [hint] using hω
  have hindep_post : iIndepFun (fun k ω ↦ X (3000 + k) ω) P_T :=
    hind_T.precomp (g := fun k ↦ 3000 + k) (fun _ _ h ↦ Nat.add_left_cancel h)
  have hlaw_post (k : ℕ) : Measure.map (fun ω ↦ X (3000 + k) ω) P_T = μ₁ := by
    rw [show (fun ω ↦ X (3000 + k) ω) = X (3000 + k) from rfl, hlaw_T (3000 + k),
      ite_eq_right (by omega)]
  have hpre_post :
      IndepFun (fun ω (i : Fin 3000) ↦ X i ω) (fun ω (k : ℕ) ↦ X (3000 + k) ω) P_T := by
    have hind_set := hind_T.indepFun_set {k : ℕ | k < 3000} {k : ℕ | 3000 ≤ k}
      (Set.disjoint_left.mpr fun (_ : ℕ) (h1 : _ < 3000) (h2 : 3000 ≤ _) ↦ not_lt_of_ge h2 h1)
      hX_amb
    let φ₁ : ({k : ℕ | k < 3000} → ℝ) → (Fin 3000 → ℝ) := fun f i ↦ f ⟨i.1, i.2⟩
    let φ₂ : ({k : ℕ | 3000 ≤ k} → ℝ) → (ℕ → ℝ) := fun f k ↦ f ⟨3000 + k, Nat.le_add_right _ _⟩
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
    exact hind_set.comp hφ₁ hφ₂
  have hT_cal :
      64 * Real.log (64 / (|∫ x, x ∂μ₁ - (1 / 4 : ℝ)| ^ 2 * (1 / 8 : ℝ))) /
          |∫ x, x ∂μ₁ - (1 / 4 : ℝ)| ^ 2 ≤ (3000 : ℝ) := by
    rw [hμ₁_mean]
    have hΔ_eq : |(3 / 4 : ℝ) - 1 / 4| = 1 / 2 := by norm_num
    rw [hΔ_eq]
    have hnum_eq : (64 : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 8 : ℝ)) = 2048 := by norm_num
    rw [hnum_eq]
    have h8 : Real.log 2048 < 8 := log_2048_lt_8
    have hsq : 64 * Real.log 2048 / (1 / 2 : ℝ) ^ 2 = 256 * Real.log 2048 := by ring
    linarith
  have hnp := boundedMean_nonPartitioned_arl_and_delay hX_meas (θ₀ := 1 / 4) (α := 1 / 8)
    (by norm_num) (by norm_num) P_inf hX₀_mem hcond_inf P_T hX_mem hcond_pre hμ₁_Icc
    hindep_post hlaw_post hpre_post (by norm_num) (by rw [hμ₁_mean]; norm_num) hT_cal
  have hdist : 0 < Metric.infDist (∫ x, x ∂μ₁) (Set.Icc (1 / 8 : ℝ) (3 / 8)) := by
    rw [hμ₁_mean]
    have hle_mem : ∀ θ ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), (3 / 8 : ℝ) ≤ dist (3 / 4 : ℝ) θ :=
      fun θ hθ ↦ by rw [Real.dist_eq, abs_of_pos (by linarith [hθ.2])]; linarith [hθ.2]
    exact lt_of_lt_of_le (by norm_num) ((Metric.le_infDist ⟨1 / 4, by norm_num⟩).mpr hle_mem)
  have hp := boundedMean_partitioned_arl_and_delay_interior hX_meas (θ₀ := 1 / 4) (α := 1 / 8)
    (a := 1 / 8) (b := 3 / 8) (by norm_num) (by norm_num) Set.Subset.rfl
    (by norm_num) (by norm_num) P_inf hX₀_mem hcond_inf (by norm_num) P_T hX_mem hμ₁_Icc
    hindep_post hlaw_post hdist
  refine ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩⟩,
    ℱ, P_inf, P_T, μ₁, X, inferInstance, inferInstance, hμ₁_prob, hX_meas, hμ₁_Icc, hμ₁_mean,
    ?_, ?_, hnp.2.2.2.2.1, ?_, hp.2.2.2.1⟩
  · simpa [show (1 : ℝ) / (1 / 8 : ℝ) = 8 by norm_num] using hnp.1
  · linarith [hnp.2.1]
  · simpa [show (1 : ℝ) / (1 / 8 : ℝ) = 8 by norm_num] using hp.1

end Witness

/-! ### Section 3: Section 4.3 edge-case and overshoot counterexamples -/

section Counterexamples

/-- **Closure-point vanishing of `klInfSet`**: when `θ₁ = 1 / 2 ∈ closure Θ₀ \ Θ₀` for
`Θ₀ = Set.Ioo 0 (1 / 2)` and `p₁ = Measure.dirac (1 / 2)`, all standing bounded-mean assumptions
hold with `∫ x, x ∂p₁ ∉ Θ₀`, yet `Metric.infDist (∫ x, x ∂p₁) Θ₀ = 0` and `klInfSet p₁ Θ₀ = 0`. -/
theorem exists_klInfSet_eq_zero_of_closure :
    ∃ (p₁ : Measure ℝ) (Θ₀ : Set ℝ),
      IsProbabilityMeasure p₁ ∧
      (∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) ∧
      Θ₀ ⊆ Set.Icc (0 : ℝ) 1 ∧
      Θ₀.Nonempty ∧
      ∫ x, x ∂p₁ ∉ Θ₀ ∧
      ∫ x, x ∂p₁ ∈ closure Θ₀ ∧
      Metric.infDist (∫ x, x ∂p₁) Θ₀ = 0 ∧
      klInfSet p₁ Θ₀ = 0 := by
  let p₁ : Measure ℝ := Measure.dirac (1 / 2)
  let Θ₀ : Set ℝ := Set.Ioo (0 : ℝ) (1 / 2)
  have hp₁_Icc : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; simp [p₁]; norm_num
  have hp₁_mean : ∫ x, x ∂p₁ = 1 / 2 := by simp [p₁]
  have hΘ₀_Icc : Θ₀ ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
  have hΘ₀_ne : Θ₀.Nonempty := ⟨1 / 4, by norm_num [Θ₀]⟩
  have hnot_mem : ∫ x, x ∂p₁ ∉ Θ₀ := by simp [hp₁_mean, Θ₀]
  have hclos : ∫ x, x ∂p₁ ∈ closure Θ₀ := by
    rw [hp₁_mean, show closure Θ₀ = Set.Icc (0 : ℝ) (1 / 2) from
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
    norm_num
  have hinf : Metric.infDist (∫ x, x ∂p₁) Θ₀ = 0 := Metric.infDist_zero_of_mem_closure hclos
  have heps : ∀ ε : ℝ, 0 < ε → klInfSet p₁ Θ₀ ≤ ENNReal.ofReal ε := by
    intro ε hε
    set t := min (1 / 2 : ℝ) (1 - Real.exp (-ε))
    have ht_pos : 0 < t :=
      lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have h1t_pos : 0 < 1 - t := by linarith
    let q : Measure ℝ := ENNReal.ofReal (1 - t) • p₁ + ENNReal.ofReal t • Measure.dirac 0
    have hq_prob : IsProbabilityMeasure q := by
      constructor
      simp [q, ← ENNReal.ofReal_add h1t_pos.le ht_pos.le]
    have hq_Icc : ∀ᵐ x ∂q, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_add_measure_iff]
      refine ⟨?_, by rw [ae_iff]; simp⟩
      rw [ae_iff, smul_apply, ae_iff.mp hp₁_Icc, smul_eq_mul, mul_zero]
    have hq_mean : ∫ x, x ∂q ∈ Θ₀ := by
      have h1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 - t) • p₁) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have h2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal t • Measure.dirac 0) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hm : ∫ x, x ∂q = (1 - t) / 2 := by
        dsimp [q]
        rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal h1t_pos.le, ENNReal.toReal_ofReal ht_pos.le,
          show ∫ x, x ∂p₁ = 1 / 2 from hp₁_mean, integral_dirac, smul_eq_mul, smul_eq_mul]
        ring
      rw [hm]
      exact ⟨by linarith, by linarith⟩
    have hlog_le : -Real.log (1 - t) ≤ ε := by
      have h1 : Real.exp (-ε) ≤ 1 - t := by
        have : t ≤ 1 - Real.exp (-ε) := min_le_right _ _
        linarith
      rw [neg_le]
      exact (Real.le_log_iff_exp_le h1t_pos).mpr h1
    set c : ℝ≥0 := ⟨1 - t, h1t_pos.le⟩
    have hc_pos : 0 < c := by change 0 < 1 - t; exact h1t_pos
    have hle_q : (c : ℝ≥0∞) • p₁ ≤ q := by
      have hce : (c : ℝ≥0∞) = ENNReal.ofReal (1 - t) :=
        (ENNReal.ofReal_eq_coe_nnreal h1t_pos.le).symm
      rw [hce]
      exact Measure.le_add_right le_rfl
    have hkl_div : klDiv p₁ q ≤ ENNReal.ofReal (-Real.log (1 - t)) := by
      have h1 := klDiv_le_of_smul_le_right (Q := p₁) (P := p₁) (R := q) hc_pos hle_q
      rwa [klDiv_self, add_zero] at h1
    exact (klInfSet_le_klDiv hq_Icc hq_mean).trans
      (hkl_div.trans (ENNReal.ofReal_le_ofReal hlog_le))
  have hfin : klInfSet p₁ Θ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (heps 1 zero_lt_one)
  have htoReal0 : (klInfSet p₁ Θ₀).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (klInfSet p₁ Θ₀).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    set ε := (klInfSet p₁ Θ₀).toReal / 2
    have hε : 0 < ε := half_pos hpos
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (heps ε hε)
    rw [ENNReal.toReal_ofReal hε.le] at hto
    dsimp [ε] at hto; linarith
  have hkl0 : klInfSet p₁ Θ₀ = 0 := by
    rw [← ENNReal.ofReal_toReal hfin, htoReal0, ENNReal.ofReal_zero]
  exact ⟨p₁, Θ₀, inferInstance, hp₁_Icc, hΘ₀_Icc, hΘ₀_ne, hnot_mem, hclos, hinf, hkl0⟩

/-- **Boundary `{0, 1}` infinitude of `K₂` with finite geometric delay**: for
`Θ₀ = {1}`, `p₁ = (1 / 2) δ₀ + (1 / 2) δ₁` (`∫ x, x ∂p₁ = 1 / 2`, `infDist = 1 / 2 > 0`), and
the i.i.d. Rademacher-`{0, 1}` post-change process on `ℕ → ℝ`, we have `klInfSet p₁ {1} = ⊤` (so
`(klInfSet p₁ {1}).toReal = 0`), while the partitioned KT repeated-FCS detector satisfies
`E_∞[τ] ≥ 1 / α` and `E_0[(τ - 0)^+] ≤ 2` for every `α ∈ (0, 1)`. -/
theorem exists_boundary_klInfSet_eq_top_finite_delay :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (P₀ P : Measure (ℕ → ℝ)) (p₁ : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure p₁ ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) ∧
      (∀ k, ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ (1 : ℝ)) ∧
      (∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ x, x ∂p₁ = 1 / 2 ∧
      0 < Metric.infDist (∫ x, x ∂p₁) ({1} : Set ℝ) ∧
      klInfSet p₁ ({1} : Set ℝ) = ⊤ ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / α) ≤
          ∫⁻ ω, ENat.toENNReal (repeatedFCSStoppingTime ({1} : Set ℝ) (ktBettingCS X α) ω) ∂P₀ ∧
        ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime ({1} : Set ℝ) (ktBettingCS X α)) 0 ω ∂P ≠ ⊤ ∧
        (∫⁻ ω,
          detectionDelay (repeatedFCSStoppingTime ({1} : Set ℝ) (ktBettingCS X α)) 0 ω ∂P).toReal
          ≤ 2 := by
  let p₁ : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 2) • Measure.dirac 1
  have hp₁_aux := twoPoint_prob_Icc_mean (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hp₁_prob : IsProbabilityMeasure p₁ := hp₁_aux.1
  have hp₁_Icc : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1 := hp₁_aux.2.1
  have hp₁_mean : ∫ x, x ∂p₁ = 1 / 2 := hp₁_aux.2.2
  have hp₁_zero : p₁ {0} = ENNReal.ofReal (1 / 2) := by simp [p₁]
  have hp₁_one : p₁.real {1} = 1 / 2 := by
    have hone : p₁ {1} = ENNReal.ofReal (1 / 2) := by simp [p₁]
    rw [measureReal_def, hone, ENNReal.toReal_ofReal (by norm_num)]
  have hkl_top : klInfSet p₁ ({1} : Set ℝ) = ⊤ := by
    rw [klInfSet_def]
    refine eq_top_iff.mpr (le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hq_Icc ↦
      le_iInf fun hqm ↦ ?_)
    let _ := hq_prob
    have hq_eq1 : ∫ x, x ∂q = 1 := Set.mem_singleton_iff.mp hqm
    have hae1 : ∀ᵐ x ∂q, x = 1 := by
      have h1x_nn : ∀ᵐ x ∂q, 0 ≤ 1 - x := hq_Icc.mono fun _ hx ↦ sub_nonneg.mpr hx.2
      have hqx : Integrable (fun x : ℝ ↦ x) q := Integrable.of_mem_Icc 0 1 aemeasurable_id hq_Icc
      have hint_sub : Integrable (fun x : ℝ ↦ 1 - x) q := (integrable_const 1).sub hqx
      have hint0 : ∫ x, (1 - x) ∂q = 0 := by
        rw [integral_sub (integrable_const 1) hqx, integral_const, probReal_univ,
          smul_eq_mul, mul_one, hq_eq1, sub_self]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae h1x_nn hint_sub).mp hint0
      exact hae0.mono fun x hx ↦ by dsimp at hx; linarith
    have hq_zero : q {0} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae1)
      rw [Set.mem_singleton_iff.mp hx]; norm_num
    have hnot_ac : ¬ p₁ ≪ q := fun hac ↦ by
      have h0 : p₁ {0} = 0 := hac hq_zero
      rw [hp₁_zero] at h0
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h0
    rw [InformationTheory.klDiv_of_not_ac hnot_ac]
  let P₀ : Measure (ℕ → ℝ) := Measure.dirac (fun _ ↦ 1)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ p₁)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_amb (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  let ℱ := prefixFiltration X hX_amb
  have hX_meas (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (X k) :=
    (measurable_prefixFiltration_succ X hX_amb k).stronglyMeasurable
  have hX₀_mem (k : ℕ) : ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; simp [P₀, X]
  have hcond₀ (k : ℕ) : P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ (1 : ℝ) := by
    have hX_eq1 : X k =ᵐ[P₀] fun _ ↦ (1 : ℝ) := by
      change ∀ᵐ ω ∂P₀, X k ω = 1
      rw [ae_iff]; simp [P₀, X]
    refine (condExp_congr_ae hX_eq1).trans ?_
    rw [condExp_const (ℱ.le k)]
  have hind_P : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ p₁) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hlaw_P (k : ℕ) : Measure.map (X k) P = p₁ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ p₁) k
  have hX_mem (k : ℕ) : ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hlaw_P k] at hp₁_Icc
    exact (ae_map_iff (p := fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1)
      (hX_amb k).aemeasurable measurableSet_Icc).mp hp₁_Icc
  have hdist : 0 < Metric.infDist (∫ x, x ∂p₁) ({1} : Set ℝ) := by
    rw [hp₁_mean, Metric.infDist_singleton, Real.dist_eq]
    norm_num
  refine ⟨ℱ, P₀, P, p₁, X, inferInstance, inferInstance, hp₁_prob, hX_meas, hX₀_mem, hcond₀,
    hX_mem, hp₁_Icc, hp₁_mean, hdist, hkl_top, fun α ⟨hα0, _⟩ ↦ ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ t, X (0 + t) ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun t ↦ hX_mem (0 + t)
  obtain ⟨_, hb1_le⟩ := lintegral_ktBoundaryOneTime_le hX_amb hX_mem (T := 0)
    (by simpa using hind_P) (by simpa using hlaw_P) (by rw [hp₁_mean]; norm_num)
  have hb1_le2 : ∫⁻ ω, ENat.toENNReal (ktBoundaryOneTime X 0 ω) ∂P ≤ ENNReal.ofReal 2 := by
    refine hb1_le.trans_eq ?_
    rw [hp₁_one]
    norm_num
  have hdom_ae : ∀ᵐ ω ∂P,
      detectionDelay (repeatedFCSStoppingTime ({1} : Set ℝ) (ktBettingCS X α)) 0 ω ≤
        ENat.toENNReal (ktBoundaryOneTime X 0 ω) := by
    filter_upwards [hae_all] with ω hω
    calc detectionDelay (repeatedFCSStoppingTime ({1} : Set ℝ) (ktBettingCS X α)) 0 ω
        ≤ ENat.toENNReal (ktSingleTestTime X α 0 {1} ω) :=
          detectionDelay_repeatedFCSStoppingTime_le_ktSingleTestTime X α 0 {1} ω
      _ ≤ ENat.toENNReal (ktBoundaryOneTime X 0 ω) :=
          ENat.toENNReal_mono (ktSingleTestTime_singleton_one_le hω)
  have hdom_lint := (lintegral_mono_ae hdom_ae).trans hb1_le2
  exact ⟨ofReal_one_div_le_lintegral_ktBetting_repeatedFCSStoppingTime hX_meas hX₀_mem
    (Set.mem_singleton 1) hcond₀ hα0, (hdom_lint.trans_lt ENNReal.ofReal_lt_top).ne,
    by simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hdom_lint⟩

/-- **Dual-maximizer overshoot counterexample (`1 - λ^* ≤ 0`)**: for `p₁ = bernoulliQuarterMeasure`
(mean `1 / 4`, supported on `[0, 1]`) and threshold `m = 3 / 4`, the unique dual maximizer in
`[0, 1 / (1 - m)) = [0, 4)` is `lam* = 8 / 3`, which satisfies `1 < lam*` and `1 - lam* < 0`
(outside the domain `(0, ∞)` of `Real.log`). -/
theorem exists_klDualSup_maximizer_one_sub_neg :
    ∃ (p₁ : Measure ℝ) (m lamStar : ℝ),
      IsProbabilityMeasure p₁ ∧
      (∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ x, x ∂p₁ < m ∧
      m < 1 ∧
      lamStar ∈ Set.Ioo (0 : ℝ) (1 / (1 - m)) ∧
      klDualObj p₁ m lamStar = klDualSup p₁ m ∧
      (∀ lam ∈ Set.Ico (0 : ℝ) (1 / (1 - m)), lam ≠ lamStar →
        klDualObj p₁ m lam < klDualObj p₁ m lamStar) ∧
      1 - lamStar ≤ 0 := by
  let p₁ : Measure ℝ := bernoulliQuarterMeasure
  let m : ℝ := 3 / 4
  let lamStar : ℝ := 8 / 3
  have hp₁_aux := twoPoint_prob_Icc_mean (a := 3 / 4) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← bernoulliQuarterMeasure_def] at hp₁_aux
  have hp₁_Icc : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1 := hp₁_aux.2.1
  have hp₁_mean : ∫ x, x ∂p₁ = 1 / 4 := hp₁_aux.2.2
  have hobj_eval (lam : ℝ) :
      klDualObj p₁ m lam =
        (3 / 4 : ℝ) * Real.log (1 + lam * (3 / 4)) +
          (1 / 4 : ℝ) * Real.log (1 - lam * (1 / 4)) := by
    rw [klDualObj_def]
    dsimp [p₁, m]
    rw [bernoulliQuarterMeasure_def, twoPoint_integral, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    ring_nf
  have hstrict (lam : ℝ) (hlam : lam ∈ Set.Ico (0 : ℝ) (1 / (1 - m))) (hne : lam ≠ lamStar) :
      klDualObj p₁ m lam < klDualObj p₁ m lamStar := by
    have ha_pos : 0 < 1 + lam * (3 / 4) := by nlinarith [hlam.1]
    have hlam4 : lam < 4 := by
      have h2 := hlam.2
      dsimp [m] at h2
      linarith
    have hb_pos : 0 < 1 - lam * (1 / 4) := by linarith
    have ha3_pos : 0 < (1 + lam * (3 / 4)) / 3 := by positivity
    have hb3_pos : 0 < 3 * (1 - lam * (1 / 4)) := by positivity
    have ha3_ne : (1 + lam * (3 / 4)) / 3 ≠ 1 := by
      intro heq; apply hne; dsimp [lamStar]; linarith
    have hlog_a : Real.log ((1 + lam * (3 / 4)) / 3) < (1 + lam * (3 / 4)) / 3 - 1 :=
      Real.log_lt_sub_one_of_pos ha3_pos ha3_ne
    have hlog_b : Real.log (3 * (1 - lam * (1 / 4))) ≤ 3 * (1 - lam * (1 / 4)) - 1 :=
      Real.log_le_sub_one_of_pos hb3_pos
    have hsplit_a :
        Real.log ((1 + lam * (3 / 4)) / 3) = Real.log (1 + lam * (3 / 4)) - Real.log 3 :=
      Real.log_div ha_pos.ne' (by norm_num)
    have hsplit_b :
        Real.log (3 * (1 - lam * (1 / 4))) = Real.log 3 + Real.log (1 - lam * (1 / 4)) :=
      Real.log_mul (by norm_num) hb_pos.ne'
    have hstar : klDualObj p₁ m lamStar = (1 / 2 : ℝ) * Real.log 3 := by
      rw [hobj_eval]
      dsimp [lamStar]
      rw [show (1 : ℝ) + 8 / 3 * (3 / 4) = 3 by norm_num,
        show (1 : ℝ) - 8 / 3 * (1 / 4) = 3⁻¹ by norm_num, Real.log_inv]
      ring
    rw [hobj_eval, hstar]
    linarith
  have hle_all (lam : ℝ) (hlam : lam ∈ Set.Ico (0 : ℝ) (1 / (1 - m))) :
      klDualObj p₁ m lam ≤ klDualObj p₁ m lamStar := by
    by_cases hne : lam = lamStar
    · rw [hne]
    · exact (hstrict lam hlam hne).le
  have hsup : klDualObj p₁ m lamStar = klDualSup p₁ m := by
    rw [klDualSup_def]
    refine le_antisymm ?_ ?_
    · exact le_csSup
        (bddAbove_def.mpr ⟨klDualObj p₁ m lamStar, by rintro _ ⟨l, hl, rfl⟩; exact hle_all l hl⟩)
        ⟨lamStar, ⟨by dsimp [lamStar]; norm_num, by dsimp [lamStar, m]; norm_num⟩, rfl⟩
    · refine csSup_le ⟨klDualObj p₁ m 0, ⟨0, ⟨le_rfl, by dsimp [m]; norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨l, hl, rfl⟩
      exact hle_all l hl
  exact ⟨p₁, m, lamStar, inferInstance, hp₁_Icc, by rw [hp₁_mean]; norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, hsup, hstrict, by norm_num⟩

end Counterexamples

end Papers.arxiv_2309_09111
