module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar and Aaditya Ramdas, "Reducing sequential change detection to sequential
estimation", arXiv:2309.09111 (v2), https://arxiv.org/abs/2309.09111. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2309_09111.BoundedMeanOracle

import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Information-Projection Equalities and Non-Partitioned Bounded-Mean Detection Delay

This module develops the bounded-support KL information-projection equalities, Pinsker lower
bounds (Remark 2.8), and the non-partitioned part of Proposition 2.7 (`\label{prop:bounded-mean}`)
for detecting changes in the mean of `[0, 1]`-valued random variables using the repeated-FCS
detector instantiated with `ktBettingCS`:

- **Set-to-threshold information projections**: proves `klInfSet_eq_klInfGe_of_integral_lt_sInf`
  and `klInfSet_eq_klInfLe_of_sSup_lt_integral`, identifying `klInfSet p S` with `klInfGe` or
  `klInfLe` at the closest boundary point when `S ⊆ [0, 1]` avoids `0`, `1`, and `∫ x, x ∂p`.
- **Pinsker lower bounds (Remark 2.8)**: proves `half_sq_delta_le_klInfSet_ball`
  (`Δ^2 / 2 ≤ K₁`) and `two_mul_sq_infDist_le_klInfSet` (`2 * infDist θ₁ Θ₀ ^ 2 ≤ K₂`).
- **Non-partitioned Proposition 2.7 and Remark 2.8**: proves
  `boundedMean_nonPartitioned_arl_and_delay` (ARL control `E_∞[τ] ≥ 1 / α`, pre-change coverage
  `1 - α ≤ P.real ℰ`, explicit conditional delay bound in terms of `K₁` and `Δ`, and Pinsker
  bound), `boundedMean_nonPartitioned_delay_isBigO` (`O(log(1 / (α * K₁)) / K₁)` as `α → 0⁺`),
  and `boundedMean_pinsker_nonPartitioned_delay_isBigO` (`O(log(1 / (α * Δ)) / Δ^2)`).

## Main declarations

- `Papers.arxiv_2309_09111.klInfSet_eq_klInfGe_of_integral_lt_sInf`,
  `Papers.arxiv_2309_09111.klInfSet_eq_klInfLe_of_sSup_lt_integral`,
  `Papers.arxiv_2309_09111.half_sq_delta_le_klInfSet_ball`,
  `Papers.arxiv_2309_09111.two_mul_sq_infDist_le_klInfSet`.
- `Papers.arxiv_2309_09111.boundedMean_nonPartitioned_arl_and_delay`,
  `Papers.arxiv_2309_09111.boundedMean_nonPartitioned_delay_isBigO`,
  `Papers.arxiv_2309_09111.boundedMean_pinsker_nonPartitioned_delay_isBigO`.

## Source correspondence

From `main.tex` (`arXiv:2309.09111v2`):

- `\label{subsec:bounded-mean}`, `\label{prop:bounded-mean}` (Part 1, `\label{eq:bounded-mean-1}`),
  and `\label{proof:bounded-mean}` (`Proof of (\ref{eq:bounded-mean-1})`):
  `boundedMean_nonPartitioned_arl_and_delay`, `boundedMean_nonPartitioned_delay_isBigO`.
- Remark 2.8: `half_sq_delta_le_klInfSet_ball`, `two_mul_sq_infDist_le_klInfSet`,
  `boundedMean_pinsker_nonPartitioned_delay_isBigO`.
-/

@[expose] public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2309_09111

/-! ### Section 1: Information-projection equalities and Pinsker bounds -/

section InfoProjectionLemmas

/-- For any nonempty set `S ⊆ [0, 1]` with `∫ x, x ∂p < sInf S < 1`,
`klInfSet p S = klInfGe p (sInf S)`. -/
theorem klInfSet_eq_klInfGe_of_integral_lt_sInf {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {S : Set ℝ} (hSne : S.Nonempty)
    (hS_Icc : S ⊆ Set.Icc (0 : ℝ) 1) (hμm : ∫ x, x ∂p < sInf S) (hm1 : sInf S < 1) :
    klInfSet p S = klInfGe p (sInf S) := by
  have hbdd_below : BddBelow S := ⟨0, fun _ hx ↦ (hS_Icc hx).1⟩
  have hm_le : ∀ θ ∈ S, sInf S ≤ θ := fun _ hθ ↦ csInf_le hbdd_below hθ
  refine le_antisymm ?_ (klInfGe_le_klInfSet p hm_le)
  have heps : ∀ ε : ℝ, 0 < ε → klInfSet p S ≤ ENNReal.ofReal ε + klInfEq p (sInf S) := by
    intro ε hε
    have h1m : 0 < 1 - sInf S := sub_pos.mpr hm1
    set s₀ := min (1 / 2 : ℝ) (1 - Real.exp (-ε))
    have hs₀_pos : 0 < s₀ :=
      lt_min (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hlt_thr : sInf S < sInf S + s₀ * (1 - sInf S) := by linarith [mul_pos hs₀_pos h1m]
    obtain ⟨θ, hθS, hθ_lt⟩ := exists_lt_of_csInf_lt hSne hlt_thr
    have hθ_ge : sInf S ≤ θ := hm_le θ hθS
    set t := (θ - sInf S) / (1 - sInf S)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hθ_ge) h1m.le
    have ht_lt_s0 : t < s₀ := (div_lt_iff₀ h1m).mpr (by linarith)
    have ht1 : t < 1 := lt_of_lt_of_le ht_lt_s0 ((min_le_left _ _).trans (by norm_num))
    set c : ℝ≥0 := ⟨1 - t, by linarith⟩
    have hc_pos : 0 < c := by change 0 < 1 - t; linarith
    have hlog_le : -Real.log (1 - t) ≤ ε := by
      have h1s0 : Real.exp (-ε) ≤ 1 - s₀ := by
        have : s₀ ≤ 1 - Real.exp (-ε) := min_le_right _ _
        linarith
      have h1t : Real.exp (-ε) ≤ 1 - t := h1s0.trans (by linarith)
      rw [neg_le]
      exact (Real.le_log_iff_exp_le (by linarith)).mpr h1t
    rw [← tsub_le_iff_left, klInfEq_def]
    refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hq_Icc ↦ le_iInf fun hqm ↦ ?_
    let _ := hq_prob
    rw [tsub_le_iff_left]
    let r : Measure ℝ := (c : ℝ≥0∞) • q + ENNReal.ofReal t • Measure.dirac 1
    have hce : (c : ℝ≥0∞) = ENNReal.ofReal (1 - t) :=
      (ENNReal.ofReal_eq_coe_nnreal (by linarith)).symm
    have hr_prob : IsProbabilityMeasure r := by
      constructor
      simp [r, hce, ← ENNReal.ofReal_add (show 0 ≤ 1 - t by linarith) ht0]
    have hr_Icc : ∀ᵐ x ∂r, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_add_measure_iff]
      refine ⟨?_, by rw [ae_iff]; simp⟩
      rw [ae_iff, smul_apply, ae_iff.mp hq_Icc, smul_eq_mul, mul_zero]
    have hr_mean : ∫ x, x ∂r = θ := by
      have h1 : Integrable (fun x : ℝ ↦ x) ((c : ℝ≥0∞) • q) :=
        (Integrable.of_mem_Icc 0 1 aemeasurable_id hq_Icc).smul_measure ENNReal.coe_ne_top
      have h2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal t • Measure.dirac 1) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        ENNReal.coe_toReal, ENNReal.toReal_ofReal ht0, integral_dirac, smul_eq_mul, smul_eq_mul]
      change (1 - t) * ∫ x, x ∂q + t * 1 = θ
      rw [hqm]
      dsimp [t]; field_simp [h1m.ne']; ring
    have hkl : klDiv p r ≤ ENNReal.ofReal (-Real.log (1 - t)) + klDiv p q :=
      klDiv_le_of_smul_le_right (Q := p) (P := q) (R := r) hc_pos (Measure.le_add_right le_rfl)
    exact (klInfSet_le_klDiv hr_Icc (hr_mean ▸ hθS)).trans
      (hkl.trans (add_le_add (ENNReal.ofReal_le_ofReal hlog_le) le_rfl))
  rw [klInfGe_eq_klInfEq hp hμm hm1]
  by_contra hlt
  push Not at hlt
  have hfin : klInfEq p (sInf S) ≠ ⊤ := by
    rw [← klInfGe_eq_klInfEq hp hμm hm1]
    exact klInfGe_ne_top_of_lt_one hp hm1
  have hdiff_pos : 0 < (klInfSet p S).toReal - (klInfEq p (sInf S)).toReal := by
    have hfinS : klInfSet p S ≠ ⊤ := by
      have h1 := heps 1 zero_lt_one
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩) h1
    have hto := (ENNReal.toReal_lt_toReal hfin hfinS).mpr hlt
    linarith
  set ε := ((klInfSet p S).toReal - (klInfEq p (sInf S)).toReal) / 2
  have hε_pos : 0 < ε := half_pos hdiff_pos
  have hle := heps ε hε_pos
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal hε_pos.le] at hto
  dsimp [ε] at hto
  linarith

/-- For any nonempty set `S ⊆ [0, 1]` with `0 < sSup S < ∫ x, x ∂p`,
`klInfSet p S = klInfLe p (sSup S)`. -/
theorem klInfSet_eq_klInfLe_of_sSup_lt_integral {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) {S : Set ℝ} (hSne : S.Nonempty)
    (hS_Icc : S ⊆ Set.Icc (0 : ℝ) 1) (hm0 : 0 < sSup S) (hmμ : sSup S < ∫ x, x ∂p) :
    klInfSet p S = klInfLe p (sSup S) := by
  let p' : Measure ℝ := p.map (fun x : ℝ ↦ 1 - x)
  obtain ⟨hp'_prob, hp'_Icc, hmean_p'⟩ := reflectMeasure_Icc_props hp
  have h1sub_meas : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  let S' : Set ℝ := (fun θ ↦ 1 - θ) '' S
  have hS'_ne : S'.Nonempty := hSne.image _
  have hS'_Icc : S' ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨θ, hθ, rfl⟩; have h := hS_Icc hθ; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hsInf_eq : sInf S' = 1 - sSup S := by
    have hbdd : BddAbove S := ⟨1, fun _ hx ↦ (hS_Icc hx).2⟩
    refine le_antisymm ?_ ?_
    · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      refine csSup_le hSne fun θ hθ ↦ ?_
      have := csInf_le ⟨0, fun _ hx ↦ (hS'_Icc hx).1⟩ ⟨θ, hθ, rfl⟩
      linarith
    · refine le_csInf hS'_ne ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact sub_le_sub_left (le_csSup hbdd hθ) 1
  have hmean' : ∫ x, x ∂p' < sInf S' := by rw [hmean_p', hsInf_eq]; linarith
  have hm1' : sInf S' < 1 := by rw [hsInf_eq]; linarith
  have hge := klInfSet_eq_klInfGe_of_integral_lt_sInf hp'_Icc hS'_ne hS'_Icc hmean' hm1'
  rw [hsInf_eq, ← klInfLe_eq_klInfGe_map_one_sub p (sSup S)] at hge
  have hset_eq : klInfSet p S = klInfSet p' S' := by
    refine le_antisymm ?_ ?_
    · nth_rw 2 [klInfSet_def]
      refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hq_Icc ↦ le_iInf fun hqm ↦ ?_
      let _ := hq_prob
      let q' := q.map (fun x : ℝ ↦ 1 - x)
      obtain ⟨hq'_prob, hq'_Icc, hmean_q'⟩ := reflectMeasure_Icc_props hq_Icc
      have hq'_mean : ∫ x, x ∂q' ∈ S := by
        obtain ⟨θ, hθS, hθeq⟩ := hqm
        rw [hmean_q', ← hθeq, sub_sub_cancel]; exact hθS
      have hdiv_le : klDiv p q' ≤ klDiv p' q := by
        have hp2 : p'.map (fun x : ℝ ↦ 1 - x) = p := by
          rw [show p' = p.map (fun x : ℝ ↦ 1 - x) from rfl,
            Measure.map_map h1sub_meas h1sub_meas,
            show ((fun x : ℝ ↦ 1 - x) ∘ fun x : ℝ ↦ 1 - x) = id by ext x; simp,
            Measure.map_id]
        calc klDiv p q'
            = klDiv (p'.map (fun x : ℝ ↦ 1 - x)) (q.map (fun x : ℝ ↦ 1 - x)) := by
                rw [hp2]
          _ ≤ klDiv p' q := klDiv_map_le p' q h1sub_meas
      exact (klInfSet_le_klDiv hq'_Icc hq'_mean).trans hdiv_le
    · nth_rw 2 [klInfSet_def]
      refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hq_Icc ↦ le_iInf fun hqm ↦ ?_
      let _ := hq_prob
      let q' := q.map (fun x : ℝ ↦ 1 - x)
      obtain ⟨hq'_prob, hq'_Icc, hmean_q'⟩ := reflectMeasure_Icc_props hq_Icc
      have hq'_mean : ∫ x, x ∂q' ∈ S' := ⟨∫ x, x ∂q, hqm, hmean_q'.symm⟩
      exact (klInfSet_le_klDiv hq'_Icc hq'_mean).trans (klDiv_map_le p q h1sub_meas)
  rw [hset_eq, hge]

/-- **Pinsker lower bound for the `(Δ / 2)`-ball KL projection `K₁`**: for `p₁` supported on
`[0, 1]` with mean `θ₁` and any `θ₀ : ℝ`, setting `Δ = |θ₁ - θ₀|`,
`ENNReal.ofReal (Δ ^ 2 / 2) ≤ klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2))`. -/
theorem half_sq_delta_le_klInfSet_ball {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) (θ₀ : ℝ) :
    ENNReal.ofReal (|∫ x, x ∂p₁ - θ₀| ^ 2 / 2) ≤
      klInfSet p₁ (Set.Icc (θ₀ - |∫ x, x ∂p₁ - θ₀| / 2) (θ₀ + |∫ x, x ∂p₁ - θ₀| / 2)) := by
  set θ₁ := ∫ x, x ∂p₁
  set Δ := |θ₁ - θ₀|
  have hle : ENNReal.ofReal (2 * (Δ / 2) ^ 2) ≤
      klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) := by
    refine ofReal_two_mul_sq_le_klInfSet hp₁ (div_nonneg (abs_nonneg _) zero_le_two) ?_
    intro θ hθ
    have h1 : |θ - θ₀| ≤ Δ / 2 := abs_sub_le_iff.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h2 : Δ ≤ |θ₁ - θ| + |θ - θ₀| := abs_sub_le θ₁ θ θ₀
    rw [abs_sub_comm θ₁ θ] at h2
    linarith
  simpa [show 2 * (Δ / 2) ^ 2 = Δ ^ 2 / 2 by ring] using hle

/-- **Pinsker lower bound for the set KL projection `K₂`**: for `p₁` supported on `[0, 1]` with
mean `θ₁` and any `Θ₀ : Set ℝ`,
`ENNReal.ofReal (2 * (Metric.infDist θ₁ Θ₀) ^ 2) ≤ klInfSet p₁ Θ₀`. -/
theorem two_mul_sq_infDist_le_klInfSet {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) (Θ₀ : Set ℝ) :
    ENNReal.ofReal (2 * (Metric.infDist (∫ x, x ∂p₁) Θ₀) ^ 2) ≤ klInfSet p₁ Θ₀ := by
  refine ofReal_two_mul_sq_le_klInfSet hp₁ Metric.infDist_nonneg fun θ hθ ↦ ?_
  rw [abs_sub_comm]
  exact (Metric.infDist_le_dist_of_mem hθ).trans_eq (Real.dist_eq _ _)

end InfoProjectionLemmas

/-! ### Section 2: Non-partitioned bounded-mean Proposition 2.7 and Remark 2.8 -/

section NonPartitionedMain

private lemma mean_mem_Icc_zero_one {p : Measure ℝ} [IsProbabilityMeasure p]
    (hp : ∀ᵐ x ∂p, x ∈ Set.Icc (0 : ℝ) 1) : ∫ x, x ∂p ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable (fun x : ℝ ↦ x) p := Integrable.of_mem_Icc 0 1 aemeasurable_id hp
  refine ⟨integral_nonneg_of_ae (hp.mono fun _ hx ↦ hx.1), ?_⟩
  calc ∫ x, x ∂p ≤ ∫ _x, (1 : ℝ) ∂p :=
        integral_mono_ae hint (integrable_const 1) (hp.mono fun _ hx ↦ hx.2)
    _ = 1 := by simp

private lemma klInfSet_ball_ne_top_and_pos {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hθ_ne : ∫ x, x ∂p₁ ≠ θ₀) :
    let Δ := |∫ x, x ∂p₁ - θ₀|
    klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) ≠ ⊤ ∧
      0 < (klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2))).toReal := by
  intro Δ
  have hθ₁_mem : ∫ x, x ∂p₁ ∈ Set.Icc (0 : ℝ) 1 := mean_mem_Icc_zero_one hp₁
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hθ_ne)
  have hfin : klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) ≠ ⊤ := by
    rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
    · set m := ∫ x, x ∂p₁ + (θ₀ - ∫ x, x ∂p₁) / 2
      have hm1 : m < 1 := by dsimp [m]; linarith [hθ₀.2]
      have hm0 : 0 < m := by dsimp [m]; linarith [hθ₁_mem.1]
      have hm_mem : m ∈ Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2) := by
        have hΔ_eq : Δ = θ₀ - ∫ x, x ∂p₁ := by
          dsimp [Δ]; rw [abs_of_neg (sub_neg.mpr hlt)]; ring
        rw [hΔ_eq]; dsimp [m]; exact ⟨by linarith, by linarith⟩
      refine ne_top_of_le_ne_top (klInfEq_ne_top_of_mem_Ioo hp₁ ⟨hm0, hm1⟩) ?_
      rw [klInfEq_def]
      refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hqI ↦ le_iInf fun hqm ↦ ?_
      let _ := hq_prob
      exact klInfSet_le_klDiv hqI (hqm ▸ hm_mem)
    · set m := ∫ x, x ∂p₁ - (∫ x, x ∂p₁ - θ₀) / 2
      have hm0 : 0 < m := by dsimp [m]; linarith [hθ₀.1]
      have hm1 : m < 1 := by dsimp [m]; linarith [hθ₁_mem.2]
      have hm_mem : m ∈ Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2) := by
        have hΔ_eq : Δ = ∫ x, x ∂p₁ - θ₀ := by
          dsimp [Δ]; rw [abs_of_pos (sub_pos.mpr hgt)]
        rw [hΔ_eq]; dsimp [m]; exact ⟨by linarith, by linarith⟩
      refine ne_top_of_le_ne_top (klInfEq_ne_top_of_mem_Ioo hp₁ ⟨hm0, hm1⟩) ?_
      rw [klInfEq_def]
      refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hqI ↦ le_iInf fun hqm ↦ ?_
      let _ := hq_prob
      exact klInfSet_le_klDiv hqI (hqm ▸ hm_mem)
  have hp := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (half_sq_delta_le_klInfSet_ball hp₁ θ₀)
  exact ⟨hfin, lt_of_lt_of_le (by positivity) hp⟩

private lemma indep_cond_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hpre_post : IndepFun (fun ω (i : Fin T) ↦ X i ω) (fun ω (k : ℕ) ↦ X (T + k) ω) P)
    {θ₀ α : ℝ} (hℰ_pos : 0 < P {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω}) :
    let ℰ : Set Ω := {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω}
    let post : Ω → (ℕ → ℝ) := fun ω k ↦ X (T + k) ω
    (P[|ℰ]).map post = P.map post := by
  intro ℰ post
  let pre : Ω → (Fin T → ℝ) := fun ω i ↦ X i ω
  have hpre_meas : Measurable pre := measurable_pi_iff.mpr fun i ↦ hX_meas i
  have hpost_meas : Measurable post := measurable_pi_iff.mpr fun k ↦ hX_meas (T + k)
  let X_pre : ℕ → (Fin T → ℝ) → ℝ := fun k y ↦ if hk : k < T then y ⟨k, hk⟩ else 0
  have hX_pre_meas (k : ℕ) : Measurable (X_pre k) := by
    by_cases hk : k < T
    · simp only [X_pre, hk, ↓reduceDIte]
      exact measurable_pi_apply (⟨k, hk⟩ : Fin T)
    · simp only [X_pre, hk, ↓reduceDIte]
      exact measurable_const
  let ℱ_fin : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → ℝ)) := ⊤
  let S_pre : Set (Fin T → ℝ) := {y | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X_pre α 0 n y}
  have hS_pre_meas : MeasurableSet S_pre := by
    have heq : S_pre = ⋂ n ∈ Set.Icc 1 T, {y | θ₀ ∈ ktBettingCS X_pre α 0 n y} := by
      ext y; simp [S_pre]
    exact heq ▸ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      measurableSet_mem_ktBettingCS (ℱ := ℱ_fin)
        (fun k ↦ (hX_pre_meas k).stronglyMeasurable) α 0 n θ₀
  have hℰ_eq : ℰ = pre ⁻¹' S_pre := by
    ext ω
    simp only [ℰ, S_pre, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
    refine forall₂_congr fun n ⟨_, hnT⟩ ↦ ?_
    have hcongr : ktBettingCS X α 0 n ω = ktBettingCS X_pre α 0 n (pre ω) := by
      refine ktBettingCS_congr fun t ht ↦ ?_
      have htT : t < T := by omega
      simp [X_pre, pre, htT]
    rw [hcongr]
  have hℰ_meas : MeasurableSet ℰ := hℰ_eq ▸ hpre_meas hS_pre_meas
  have hℰ_ne0 : P ℰ ≠ 0 := hℰ_pos.ne'
  have hℰ_ne_top : P ℰ ≠ ⊤ := measure_ne_top P ℰ
  ext B hB
  rw [Measure.map_apply hpost_meas hB, Measure.map_apply hpost_meas hB,
    cond_apply hℰ_meas, hℰ_eq,
    hpre_post.measure_inter_preimage_eq_mul S_pre B hS_pre_meas hB,
    ← hℰ_eq, ← mul_assoc, ENNReal.inv_mul_cancel hℰ_ne0 hℰ_ne_top, one_mul]

private lemma measurableSet_pre_event {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (θ₀ α : ℝ) :
    MeasurableSet {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω} := by
  let ℱ_amb : Filtration ℕ ‹MeasurableSpace Ω› := ⊤
  have heq : {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω} =
      ⋂ n ∈ Set.Icc 1 T, {ω | θ₀ ∈ ktBettingCS X α 0 n ω} := by
    ext ω; simp
  exact heq ▸ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
    measurableSet_mem_ktBettingCS (ℱ := ℱ_amb) (fun k ↦ (hX_meas k).stronglyMeasurable) α 0 n θ₀

private lemma boundedMean_nonPartitioned_delay_only {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {θ₀ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hcond_pre : ∀ k < T, P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀)
    {p₁ : Measure ℝ} [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    (hpre_post : IndepFun (fun ω (i : Fin T) ↦ X i ω) (fun ω (k : ℕ) ↦ X (T + k) ω) P)
    (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1) (hθ_ne : ∫ x, x ∂p₁ ≠ θ₀)
    (hT : 64 * Real.log (64 / (|∫ x, x ∂p₁ - θ₀| ^ 2 * α)) / |∫ x, x ∂p₁ - θ₀| ^ 2 ≤ (T : ℝ)) :
    let τ := nonPartitionedFCSStoppingTime (ktBettingCS X α)
    let ℰ : Set Ω := {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω}
    let θ₁ := ∫ x, x ∂p₁
    let Δ := |θ₁ - θ₀|
    let K₁ := (klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2))).toReal
    1 - α ≤ P.real ℰ ∧
      0 < K₁ ∧
      klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) ≠ ⊤ ∧
      ∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ] ≠ ⊤ ∧
      (∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ]).toReal ≤
        (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / K₁ ∧
      (∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ]).toReal ≤
        (8 * Real.log (2 / α) + 16 * Real.log (2 / Δ)) / Δ ^ 2 := by
  intro τ ℰ θ₁ Δ K₁
  have hℰ_prob : 1 - α ≤ P.real ℰ :=
    measureReal_forall_ktBettingCS_mem_ge hX_meas hX_mem hθ₀ hcond_pre hα0
  have hℰ_pos : 0 < P ℰ := by
    have hreal_pos : 0 < P.real ℰ := lt_of_lt_of_le (sub_pos.mpr hα1) hℰ_prob
    rw [measureReal_def] at hreal_pos
    exact (ENNReal.toReal_pos_iff.mp hreal_pos).1
  have hX_amb (k : ℕ) : Measurable (X k) := ((hX_meas k).mono (ℱ.le (k + 1))).measurable
  have hℰ_meas : MeasurableSet ℰ := measurableSet_pre_event hX_amb θ₀ α
  have hθ₁_mem : θ₁ ∈ Set.Icc (0 : ℝ) 1 := mean_mem_Icc_zero_one hp₁
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hθ_ne)
  have hΔ_le1 : Δ ≤ 1 := by
    rw [show Δ = |θ₁ - θ₀| from rfl, abs_le]
    exact ⟨by linarith [hθ₀.2, hθ₁_mem.1], by linarith [hθ₀.1, hθ₁_mem.2]⟩
  have hT_ge1 : 1 ≤ T := by
    by_contra hT0
    have hT_eq : T = 0 := by omega
    rw [hT_eq, Nat.cast_zero] at hT
    have harg : (1 : ℝ) < 64 / (Δ ^ 2 * α) := by
      have : Δ ^ 2 * α ≤ 1 := by nlinarith
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hpos : 0 < 64 * Real.log (64 / (Δ ^ 2 * α)) / Δ ^ 2 := by
      have := Real.log_pos harg; positivity
    linarith
  let Θ_ball := Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2) ∩ Set.Icc (0 : ℝ) 1
  have hK₁_eq_inter : klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) = klInfSet p₁ Θ_ball := by
    refine le_antisymm (klInfSet_anti p₁ Set.inter_subset_left) ?_
    nth_rw 2 [klInfSet_def]
    refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hq_Icc ↦ le_iInf fun hqm ↦ ?_
    let _ := hq_prob
    exact klInfSet_le_klDiv hq_Icc ⟨hqm, mean_mem_Icc_zero_one hq_Icc⟩
  have hpost_map := indep_cond_map_eq hX_amb hpre_post hℰ_pos
  have hae_cond_Icc : ∀ᵐ ω ∂P[|ℰ], ∀ j, X j ω ∈ Set.Icc (0 : ℝ) 1 :=
    (cond_absolutelyContinuous : P[|ℰ] ≪ P).ae_le (ae_all_iff.mpr hX_mem)
  have hae_cond_mem : ∀ᵐ ω ∂P[|ℰ], ω ∈ ℰ := ae_cond_mem hℰ_meas
  let post : Ω → (ℕ → ℝ) := fun ω k ↦ X (T + k) ω
  have hpost_meas : Measurable post := measurable_pi_iff.mpr fun k ↦ hX_amb (T + k)
  let X_seq : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦ u k
  have hX_seq_meas (k : ℕ) : Measurable (X_seq k) := measurable_pi_apply k
  obtain ⟨hK₁_fin, hK₁_pos⟩ := klInfSet_ball_ne_top_and_pos hp₁ hθ₀ hθ_ne
  have hPinsker_real : Δ ^ 2 / 2 ≤ K₁ :=
    (ENNReal.ofReal_le_iff_le_toReal hK₁_fin).mp (half_sq_delta_le_klInfSet_ball hp₁ θ₀)
  have hmain_delay :
      1 - α ≤ P.real ℰ ∧ 0 < K₁ ∧ klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) ≠ ⊤ ∧
        ∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ] ≠ ⊤ ∧
        (∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ]).toReal ≤
          (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / K₁ := by
    rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
    · have hΔ_eq : Δ = θ₀ - θ₁ := by
        dsimp [Δ]; rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      set m := θ₁ + Δ / 2
      have hm_eq : m = θ₀ - Δ / 2 := by dsimp [m]; linarith
      have hm0 : 0 < m := by dsimp [m]; linarith [hθ₁_mem.1]
      have hm1 : m < 1 := by dsimp [m]; linarith [hθ₀.2]
      have hm_Ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm0, hm1⟩
      have hΘ_sub : Θ_ball ⊆ Set.Icc m 1 := fun θ ⟨h1, h2⟩ ↦ ⟨hm_eq ▸ h1.1, h2.2⟩
      have hm_mem : m ∈ Θ_ball := ⟨⟨hm_eq.symm.le, by linarith⟩, ⟨hm0.le, hm1.le⟩⟩
      have hK₁_eq_ge : klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) = klInfGe p₁ m := by
        rw [hK₁_eq_inter]
        refine le_antisymm ?_ (klInfGe_le_klInfSet p₁ fun θ hθ ↦ (hΘ_sub hθ).1)
        calc klInfSet p₁ Θ_ball ≤ klInfEq p₁ m := by
              rw [klInfEq_def]
              refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hqI ↦ le_iInf fun hqm ↦ ?_
              let _ := hq_prob
              exact klInfSet_le_klDiv hqI (hqm ▸ hm_mem)
          _ = klInfGe p₁ m := (klInfGe_eq_klInfEq hp₁ (by dsimp [m]; linarith) hm1).symm
      obtain ⟨lam, hlam_Ioo, hlam_gt⟩ :=
        exists_mem_Ioo_klDualObj_gt hp₁ (by dsimp [m]; linarith) hm1 (half_pos hK₁_pos)
      set μ_V := klDualObj p₁ m lam
      have hK_eq_dual : K₁ = klDualSup p₁ m := by
        rw [show K₁ = (klInfGe p₁ m).toReal by rw [← hK₁_eq_ge]]
        exact toReal_klInfGe_eq_klDualSup hp₁ (by dsimp [m]; linarith) hm1
      have hμ_ge : K₁ / 2 < μ_V := by linarith
      have hμ_pos : 0 < μ_V := lt_trans (half_pos hK₁_pos) hμ_ge
      have hae_dom : ∀ᵐ ω ∂P[|ℰ], detectionDelay τ T ω ≤
          ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) := by
        filter_upwards [hae_cond_mem, hae_cond_Icc] with ω hωℰ hωIcc
        have hle1 := detectionDelay_nonPartitioned_le_ktSingleTestTime hα0 hα1 hθ₀ hθ₁_mem hΔ_pos
          hT (fun t _ ↦ hωIcc t) (hωℰ T ⟨hT_ge1, le_rfl⟩)
        have hle2 := ENat.toENNReal_mono (ktSingleTestTime_le_ktOracleStoppingTimeRight hα0 hm_Ioo
          hlam_Ioo hΘ_sub (fun t ↦ hωIcc (T + t)))
        exact hle1.trans hle2
      have hlint_cond_eq :
          ∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) ∂P[|ℰ] =
            ∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) ∂P := by
        let g : (ℕ → ℝ) → ℝ≥0∞ :=
          fun u ↦ ENat.toENNReal (ktOracleStoppingTimeRight X_seq 0 m lam α u)
        have hmeas_seq : Measurable g :=
          (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
            (measurable_ktOracleStoppingTimeRight hX_seq_meas 0 m lam α)
        have hcomp :
            (fun ω ↦ ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω)) = g ∘ post := by
          ext ω
          simp only [g, comp_apply, ktOracleStoppingTimeRight_def, X_seq, post, zero_add]
        rw [hcomp]
        calc ∫⁻ ω, (g ∘ post) ω ∂P[|ℰ]
            = ∫⁻ u, g u ∂((P[|ℰ]).map post) := (lintegral_map hmeas_seq hpost_meas).symm
          _ = ∫⁻ u, g u ∂(P.map post) := by rw [hpost_map]
          _ = ∫⁻ ω, (g ∘ post) ω ∂P := lintegral_map hmeas_seq hpost_meas
      have hρ_fin := lintegral_ktOracleStoppingTimeRight_ne_top hX_amb hX_mem hindep_post
        hlaw_post hm_Ioo hlam_Ioo hα0 hμ_pos
      have hdelay_le_ρ : ∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ] ≤
          ∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeRight X T m lam α ω) ∂P :=
        (lintegral_mono_ae hae_dom).trans_eq hlint_cond_eq
      have hdelay_fin : ∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ] ≠ ⊤ :=
        (hdelay_le_ρ.trans_lt (lt_top_iff_ne_top.mpr hρ_fin)).ne
      have hρ_toReal := toReal_lintegral_ktOracleStoppingTimeRight_le hX_amb hX_mem hindep_post
        hlaw_post hm_Ioo hlam_Ioo hα0 hα1 hμ_pos
      have hlog_inv : Real.log (1 / μ_V) ≤ Real.log (2 / K₁) := by
        refine Real.log_le_log (one_div_pos.mpr hμ_pos) ?_
        rw [div_le_div_iff₀ hμ_pos hK₁_pos]; linarith
      have hlog_m : Real.log (1 + lam * m) ≤ Real.log (2 / Δ) := by
        have h1m : 0 < 1 - m := sub_pos.mpr hm1
        have h1 : 1 + lam * m ≤ 1 / (1 - m) := by
          have hlt : lam * (1 - m) < 1 := (lt_div_iff₀ h1m).mp hlam_Ioo.2
          rw [le_div_iff₀ h1m]; nlinarith [hlam_Ioo.1, hm1]
        have h2 : 1 / (1 - m) ≤ 2 / Δ := by
          rw [div_le_div_iff₀ h1m hΔ_pos]; dsimp [m]; linarith [hθ₀.2]
        have hpos_arg : 0 < 1 + lam * m := by nlinarith [hlam_Ioo.1, hm0]
        exact Real.log_le_log hpos_arg (h1.trans h2)
      have hnum_nn :
          0 ≤ 2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m) :=
        nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans hρ_toReal) (inv_pos.mpr hμ_pos)
      have hdelay_toReal : (∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ]).toReal ≤
          (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / K₁ := by
        refine (ENNReal.toReal_mono hρ_fin hdelay_le_ρ).trans (hρ_toReal.trans ?_)
        calc (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m)) / μ_V
            ≤ (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * m)) /
                (K₁ / 2) := div_le_div_of_nonneg_left hnum_nn (half_pos hK₁_pos) hμ_ge.le
          _ = (4 * Real.log (2 / α) + 2 * Real.log (1 / μ_V) + 4 * Real.log (1 + lam * m)) / K₁ :=
              by ring
          _ ≤ (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / K₁ :=
              div_le_div_of_nonneg_right (by linarith) hK₁_pos.le
      exact ⟨hℰ_prob, hK₁_pos, hK₁_fin, hdelay_fin, hdelay_toReal⟩
    · have hΔ_eq : Δ = θ₁ - θ₀ := abs_of_pos (sub_pos.mpr hgt)
      set m := θ₁ - Δ / 2
      have hm_eq : m = θ₀ + Δ / 2 := by dsimp [m]; linarith
      have hm0 : 0 < m := by dsimp [m]; linarith [hθ₀.1]
      have hm1 : m < 1 := by dsimp [m]; linarith [hθ₁_mem.2]
      have hm_Ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm0, hm1⟩
      have hΘ_sub : Θ_ball ⊆ Set.Icc 0 m := fun θ ⟨h1, h2⟩ ↦ ⟨h2.1, hm_eq ▸ h1.2⟩
      have hm_mem : m ∈ Θ_ball := ⟨⟨by linarith, hm_eq.le⟩, ⟨hm0.le, hm1.le⟩⟩
      let X' : ℕ → Ω → ℝ := fun t ω ↦ 1 - X t ω
      let p₁' : Measure ℝ := p₁.map (fun x : ℝ ↦ 1 - x)
      obtain ⟨hp₁'_prob, hp₁'_Icc, hmean_eq'⟩ := reflectMeasure_Icc_props hp₁
      obtain ⟨hX'_amb, hX'_mem, hindep', hlaw'⟩ :=
        reflectStream_iid_props hX_amb hX_mem hindep_post hlaw_post
      have hm' : 1 - m ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hm1, by linarith⟩
      have hμm' : ∫ x, x ∂p₁' < 1 - m := by rw [hmean_eq']; dsimp [m]; linarith
      have hK₁_eq_le : klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) = klInfLe p₁ m := by
        rw [hK₁_eq_inter]
        refine le_antisymm ?_ (klInfLe_le_klInfSet p₁ fun θ hθ ↦ (hΘ_sub hθ).2)
        have hle_eq : klInfSet p₁ Θ_ball ≤ klInfEq p₁ m := by
          rw [klInfEq_def]
          refine le_iInf fun q ↦ le_iInf fun hq_prob ↦ le_iInf fun hqI ↦ le_iInf fun hqm ↦ ?_
          let _ := hq_prob
          exact klInfSet_le_klDiv hqI (hqm ▸ hm_mem)
        have heq_le : klInfLe p₁ m = klInfEq p₁ m := by
          have hpair := klInfLe_eq_ofReal_klDualSup_neg hp₁ hm0 (by dsimp [m]; linarith)
          rw [hpair.1, hpair.2]
        exact hle_eq.trans_eq heq_le.symm
      have hK₁_eq_ge' : klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) = klInfGe p₁' (1 - m) := by
        rw [hK₁_eq_le, klInfLe_eq_klInfGe_map_one_sub]
      obtain ⟨lam, hlam_Ioo, hlam_gt⟩ :=
        exists_mem_Ioo_klDualObj_gt hp₁'_Icc hμm' hm'.2 (half_pos hK₁_pos)
      set μ_V := klDualObj p₁' (1 - m) lam
      have hK_eq_dual : K₁ = klDualSup p₁' (1 - m) := by
        rw [show K₁ = (klInfGe p₁' (1 - m)).toReal by rw [← hK₁_eq_ge']]
        exact toReal_klInfGe_eq_klDualSup hp₁'_Icc hμm' hm'.2
      have hμ_ge : K₁ / 2 < μ_V := by linarith
      have hμ_pos : 0 < μ_V := lt_trans (half_pos hK₁_pos) hμ_ge
      have hae_dom : ∀ᵐ ω ∂P[|ℰ], detectionDelay τ T ω ≤
          ENat.toENNReal (ktOracleStoppingTimeLeft X T m lam α ω) := by
        filter_upwards [hae_cond_mem, hae_cond_Icc] with ω hωℰ hωIcc
        have hle1 := detectionDelay_nonPartitioned_le_ktSingleTestTime hα0 hα1 hθ₀ hθ₁_mem hΔ_pos
          hT (fun t _ ↦ hωIcc t) (hωℰ T ⟨hT_ge1, le_rfl⟩)
        have hlam' : lam ∈ Set.Ioo (0 : ℝ) (1 / m) := by
          simpa [sub_sub_cancel] using hlam_Ioo
        have hle2 := ENat.toENNReal_mono (ktSingleTestTime_le_ktOracleStoppingTimeLeft hα0 hm_Ioo
          hlam' hΘ_sub (fun t ↦ hωIcc (T + t)))
        exact hle1.trans hle2
      have h1sub_meas : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
      have hlint_cond_eq :
          ∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeLeft X T m lam α ω) ∂P[|ℰ] =
            ∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeLeft X T m lam α ω) ∂P := by
        let g : (ℕ → ℝ) → ℝ≥0∞ := fun u ↦
          ENat.toENNReal (ktOracleStoppingTimeRight (fun k (v : ℕ → ℝ) ↦ 1 - v k)
            0 (1 - m) lam α u)
        have hmeas_seq : Measurable g :=
          (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
            (measurable_ktOracleStoppingTimeRight
              (fun k ↦ h1sub_meas.comp (hX_seq_meas k)) 0 (1 - m) lam α)
        have hcomp :
            (fun ω ↦ ENat.toENNReal (ktOracleStoppingTimeLeft X T m lam α ω)) = g ∘ post := by
          ext ω
          simp only [g, comp_apply, ktOracleStoppingTimeLeft_def, ktOracleStoppingTimeRight_def,
            post, zero_add]
        rw [hcomp]
        calc ∫⁻ ω, (g ∘ post) ω ∂P[|ℰ]
            = ∫⁻ u, g u ∂((P[|ℰ]).map post) := (lintegral_map hmeas_seq hpost_meas).symm
          _ = ∫⁻ u, g u ∂(P.map post) := by rw [hpost_map]
          _ = ∫⁻ ω, (g ∘ post) ω ∂P := lintegral_map hmeas_seq hpost_meas
      have hρ_fin := lintegral_ktOracleStoppingTimeRight_ne_top hX'_amb hX'_mem hindep'
        hlaw' hm' hlam_Ioo hα0 hμ_pos
      have hdelay_le_ρ : ∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ] ≤
          ∫⁻ ω, ENat.toENNReal (ktOracleStoppingTimeLeft X T m lam α ω) ∂P :=
        (lintegral_mono_ae hae_dom).trans_eq hlint_cond_eq
      have hdelay_fin : ∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ] ≠ ⊤ :=
        (hdelay_le_ρ.trans_lt (lt_top_iff_ne_top.mpr hρ_fin)).ne
      have hρ_toReal := toReal_lintegral_ktOracleStoppingTimeRight_le hX'_amb hX'_mem hindep'
        hlaw' hm' hlam_Ioo hα0 hα1 hμ_pos
      have hlog_inv : Real.log (1 / μ_V) ≤ Real.log (2 / K₁) := by
        refine Real.log_le_log (one_div_pos.mpr hμ_pos) ?_
        rw [div_le_div_iff₀ hμ_pos hK₁_pos]; linarith
      have hlog_m : Real.log (1 + lam * (1 - m)) ≤ Real.log (2 / Δ) := by
        have h1 : 1 + lam * (1 - m) ≤ 1 / m := by
          have hlt : lam * m < 1 :=
            (lt_div_iff₀ hm0).mp (by simpa [sub_sub_cancel] using hlam_Ioo.2)
          rw [le_div_iff₀ hm0]; nlinarith [hlam_Ioo.1, hm0]
        have h2 : 1 / m ≤ 2 / Δ := by
          rw [div_le_div_iff₀ hm0 hΔ_pos]; dsimp [m]; linarith [hθ₀.1]
        have hpos_arg : 0 < 1 + lam * (1 - m) := by nlinarith [hlam_Ioo.1, hm'.1]
        exact Real.log_le_log hpos_arg (h1.trans h2)
      have hnum_nn :
          0 ≤ 2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * (1 - m)) :=
        nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans hρ_toReal) (inv_pos.mpr hμ_pos)
      have hdelay_toReal : (∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ]).toReal ≤
          (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / K₁ := by
        refine (ENNReal.toReal_mono hρ_fin hdelay_le_ρ).trans (hρ_toReal.trans ?_)
        calc (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * (1 - m))) / μ_V
            ≤ (2 * Real.log (2 / α) + Real.log (1 / μ_V) + 2 * Real.log (1 + lam * (1 - m))) /
                (K₁ / 2) := div_le_div_of_nonneg_left hnum_nn (half_pos hK₁_pos) hμ_ge.le
          _ = (4 * Real.log (2 / α) + 2 * Real.log (1 / μ_V) +
                4 * Real.log (1 + lam * (1 - m))) / K₁ := by ring
          _ ≤ (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / K₁ :=
              div_le_div_of_nonneg_right (by linarith) hK₁_pos.le
      exact ⟨hℰ_prob, hK₁_pos, hK₁_fin, hdelay_fin, hdelay_toReal⟩
  rcases hmain_delay with ⟨h1, h2, h3, h4, h5⟩
  have hpinsker_bound :
      (∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ]).toReal ≤
        (8 * Real.log (2 / α) + 16 * Real.log (2 / Δ)) / Δ ^ 2 := by
    have hK_inv : 1 / K₁ ≤ 2 / Δ ^ 2 := by
      rw [div_le_div_iff₀ h2 (sq_pos_of_pos hΔ_pos)]; linarith
    have hlogK : 2 * Real.log (2 / K₁) ≤ 4 * Real.log (2 / Δ) := by
      have h1_le : 2 / K₁ ≤ (2 / Δ) ^ 2 := by
        calc 2 / K₁ ≤ 2 * (2 / Δ ^ 2) := by
              rw [show 2 / K₁ = 2 * (1 / K₁) by ring]; linarith
          _ = (2 / Δ) ^ 2 := by ring
      calc 2 * Real.log (2 / K₁)
          ≤ 2 * Real.log ((2 / Δ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos two_pos h2) h1_le) zero_le_two
        _ = 4 * Real.log (2 / Δ) := by rw [Real.log_pow]; ring
    have hnum_pos : 0 ≤ 4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ) :=
      nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans h5) (inv_pos.mpr h2)
    refine h5.trans ?_
    calc (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / K₁
        ≤ (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / (Δ ^ 2 / 2) :=
          div_le_div_of_nonneg_left hnum_pos (by positivity) hPinsker_real
      _ = (8 * Real.log (2 / α) + 4 * Real.log (2 / K₁) + 8 * Real.log (2 / Δ)) / Δ ^ 2 := by ring
      _ ≤ (8 * Real.log (2 / α) + 16 * Real.log (2 / Δ)) / Δ ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg Δ)
  exact ⟨h1, h2, h3, h4, h5, hpinsker_bound⟩

/-- **Non-partitioned bounded-mean SCD (ARL & explicit delay, Proposition 2.7 Part 1)**:
for `[0, 1]`-valued observations adapted to `ℱ`,
1. Under any stationary pre-change law `P₀` with conditional mean `θ₀`, the non-partitioned
   KT repeated-FCS detector satisfies `E_∞[τ] ≥ 1 / α`.
2. Under any post-change law `P` with pre-change conditional mean `θ₀` up to `T`, i.i.d.
   post-change observations `(X (T + k))_{k ≥ 0}` with law `p₁` (`∫ x, x ∂p₁ = θ₁ ≠ θ₀`)
   independent of `(X_0, …, X_{T-1})`, `0 < α < 1`, and `T ≥ 64 * log(64 / (Δ^2 α)) / Δ^2`
   (`Δ = |θ₁ - θ₀|`), on the good pre-change event
   `ℰ = {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω}`:
   `1 - α ≤ P.real ℰ`, `0 < K₁ < ∞`, and the conditional detection delay satisfies
   `E_T[(τ - T)^+ | ℰ] ≤ (4 * log(2 / α) + 2 * log(2 / K₁) + 4 * log(2 / Δ)) / K₁`
   (together with the Pinsker bound `(8 * log(2 / α) + 16 * log(2 / Δ)) / Δ^2`). -/
theorem boundedMean_nonPartitioned_arl_and_delay {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {θ₀ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (hX₀_mem : ∀ k, ∀ᵐ ω ∂P₀, X k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond₀ : ∀ k, P₀[X k | ℱ k] =ᵐ[P₀] fun _ ↦ θ₀)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hX_mem : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hcond_pre : ∀ k < T, P[X k | ℱ k] =ᵐ[P] fun _ ↦ θ₀)
    {p₁ : Measure ℝ} [IsProbabilityMeasure p₁] (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hindep_post : iIndepFun (fun k ω ↦ X (T + k) ω) P)
    (hlaw_post : ∀ k, Measure.map (fun ω ↦ X (T + k) ω) P = p₁)
    (hpre_post : IndepFun (fun ω (i : Fin T) ↦ X i ω) (fun ω (k : ℕ) ↦ X (T + k) ω) P)
    (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1) (hθ_ne : ∫ x, x ∂p₁ ≠ θ₀)
    (hT : 64 * Real.log (64 / (|∫ x, x ∂p₁ - θ₀| ^ 2 * α)) / |∫ x, x ∂p₁ - θ₀| ^ 2 ≤ (T : ℝ)) :
    let τ := nonPartitionedFCSStoppingTime (ktBettingCS X α)
    let ℰ : Set Ω := {ω | ∀ n ∈ Set.Icc 1 T, θ₀ ∈ ktBettingCS X α 0 n ω}
    let θ₁ := ∫ x, x ∂p₁
    let Δ := |θ₁ - θ₀|
    let K₁ := (klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2))).toReal
    ENNReal.ofReal (1 / α) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ ∧
      1 - α ≤ P.real ℰ ∧
      0 < K₁ ∧
      klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2)) ≠ ⊤ ∧
      ∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ] ≠ ⊤ ∧
      (∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ]).toReal ≤
        (4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ)) / K₁ ∧
      (∫⁻ ω, detectionDelay τ T ω ∂P[|ℰ]).toReal ≤
        (8 * Real.log (2 / α) + 16 * Real.log (2 / Δ)) / Δ ^ 2 :=
  ⟨ofReal_one_div_le_lintegral_ktBetting_nonPartitionedFCSStoppingTime hX_meas hX₀_mem hcond₀ hα0,
    boundedMean_nonPartitioned_delay_only hX_meas hα0 hα1 P hX_mem hcond_pre hp₁ hindep_post
      hlaw_post hpre_post hθ₀ hθ_ne hT⟩

/-- **Asymptotic non-partitioned bounded-mean delay (`O(log(1 / (α * K₁)) / K₁)`)**: uniform
in `T`, for any family `(Ω α, ℱ α, X α, P α, T α)` satisfying the non-partitioned bounded-mean
assumptions at each `α ∈ (0, 1)` with fixed `(p₁, θ₀)`, the conditional detection delay is
`O(Real.log (1 / (α * K₁)) / K₁)` as `α → 0⁺`. -/
theorem boundedMean_nonPartitioned_delay_isBigO {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hθ_ne : ∫ x, x ∂p₁ ≠ θ₀)
    (Ω : ℝ → Type*) (mΩ : ∀ α, MeasurableSpace (Ω α))
    (ℱ : ∀ α, Filtration ℕ (mΩ α)) (X : ∀ α, ℕ → Ω α → ℝ)
    (P : ∀ α, Measure (Ω α)) (T : ℝ → ℕ)
    (hvalid : ∀ α, α ∈ Set.Ioo (0 : ℝ) 1 →
      IsProbabilityMeasure (P α) ∧
      (∀ k, StronglyMeasurable[ℱ α (k + 1)] (X α k)) ∧
      (∀ k, ∀ᵐ ω ∂(P α), X α k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k < T α, (P α)[X α k | ℱ α k] =ᵐ[P α] fun _ ↦ θ₀) ∧
      iIndepFun (fun k ω ↦ X α (T α + k) ω) (P α) ∧
      (∀ k, Measure.map (fun ω ↦ X α (T α + k) ω) (P α) = p₁) ∧
      IndepFun (fun ω (i : Fin (T α)) ↦ X α i ω) (fun ω (k : ℕ) ↦ X α (T α + k) ω) (P α) ∧
      64 * Real.log (64 / (|∫ x, x ∂p₁ - θ₀| ^ 2 * α)) / |∫ x, x ∂p₁ - θ₀| ^ 2 ≤ (T α : ℝ)) :
    let Δ := |∫ x, x ∂p₁ - θ₀|
    let K₁ := (klInfSet p₁ (Set.Icc (θ₀ - Δ / 2) (θ₀ + Δ / 2))).toReal
    (fun α ↦ if α ∈ Set.Ioo (0 : ℝ) 1 then
      (∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime (ktBettingCS (X α) α)) (T α) ω
        ∂(P α)[|{ω | ∀ n ∈ Set.Icc 1 (T α), θ₀ ∈ ktBettingCS (X α) α 0 n ω}]).toReal
      else 0) =O[𝓝[>] (0 : ℝ)] (fun α ↦ Real.log (1 / (α * K₁)) / K₁) := by
  intro Δ K₁
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hθ_ne)
  obtain ⟨_, hK₁_pos⟩ := klInfSet_ball_ne_top_and_pos hp₁ hθ₀ hθ_ne
  set B : ℝ := max 0 (4 * Real.log (2 * K₁) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ))
  set C : ℝ := 4 + B
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  set δ := min (1 : ℝ) (1 / (Real.exp 1 * K₁))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds hδ_pos] with α hα_lt hα_pos
  change 0 < α at hα_pos
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt.trans_le (min_le_left _ _)⟩
  have hα_small : α ≤ 1 / (Real.exp 1 * K₁) := hα_lt.le.trans (min_le_right _ _)
  have hlog_ge1 : 1 ≤ Real.log (1 / (α * K₁)) := by
    have hmul : Real.exp 1 ≤ 1 / (α * K₁) := by
      rw [le_div_iff₀ (mul_pos hα_pos hK₁_pos)]
      have h1 : α * (Real.exp 1 * K₁) ≤ 1 :=
        (le_div_iff₀ (mul_pos (Real.exp_pos 1) hK₁_pos)).mp hα_small
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / (α * K₁)) := Real.log_le_log (Real.exp_pos 1) hmul
  rcases hvalid α hα_Ioo with ⟨hP_prob, hXm, hXmem, hcond, hindep, hlaw, hpre, hT⟩
  have hRes := boundedMean_nonPartitioned_delay_only hXm hα_Ioo.1 hα_Ioo.2 (P α) hXmem hcond hp₁
    hindep hlaw hpre hθ₀ hθ_ne hT
  have hle := hRes.2.2.2.2.1
  have hlog_split : Real.log (2 / α) = Real.log (1 / (α * K₁)) + Real.log (2 * K₁) := by
    have hK₁_ne : K₁ ≠ 0 := hK₁_pos.ne'
    have hrew : 2 / α = (1 / (α * K₁)) * (2 * K₁) := by field_simp [hα_pos.ne', hK₁_ne]
    rw [hrew, Real.log_mul (by positivity) (by positivity)]
  have hnum_le : 4 * Real.log (2 / α) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ) ≤
      C * Real.log (1 / (α * K₁)) := by
    rw [hlog_split]
    have hB_ge : 4 * Real.log (2 * K₁) + 2 * Real.log (2 / K₁) + 4 * Real.log (2 / Δ) ≤
        B * Real.log (1 / (α * K₁)) :=
      (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hlog_ge1)
    dsimp [C]; linarith
  have hrhs_pos : 0 ≤ Real.log (1 / (α * K₁)) / K₁ := div_nonneg (by linarith) hK₁_pos.le
  rw [ite_eq_left hα_Ioo, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrhs_pos]
  exact hle.trans ((div_le_div_of_nonneg_right hnum_le hK₁_pos.le).trans_eq (by ring))

/-- **Asymptotic Pinsker bound (`O(log(1 / (α * Δ)) / Δ^2)`) for non-partitioned bounded-mean
SCD**. -/
theorem boundedMean_pinsker_nonPartitioned_delay_isBigO {p₁ : Measure ℝ} [IsProbabilityMeasure p₁]
    (hp₁ : ∀ᵐ x ∂p₁, x ∈ Set.Icc (0 : ℝ) 1) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hθ_ne : ∫ x, x ∂p₁ ≠ θ₀)
    (Ω : ℝ → Type*) (mΩ : ∀ α, MeasurableSpace (Ω α))
    (ℱ : ∀ α, Filtration ℕ (mΩ α)) (X : ∀ α, ℕ → Ω α → ℝ)
    (P : ∀ α, Measure (Ω α)) (T : ℝ → ℕ)
    (hvalid : ∀ α, α ∈ Set.Ioo (0 : ℝ) 1 →
      IsProbabilityMeasure (P α) ∧
      (∀ k, StronglyMeasurable[ℱ α (k + 1)] (X α k)) ∧
      (∀ k, ∀ᵐ ω ∂(P α), X α k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k < T α, (P α)[X α k | ℱ α k] =ᵐ[P α] fun _ ↦ θ₀) ∧
      iIndepFun (fun k ω ↦ X α (T α + k) ω) (P α) ∧
      (∀ k, Measure.map (fun ω ↦ X α (T α + k) ω) (P α) = p₁) ∧
      IndepFun (fun ω (i : Fin (T α)) ↦ X α i ω) (fun ω (k : ℕ) ↦ X α (T α + k) ω) (P α) ∧
      64 * Real.log (64 / (|∫ x, x ∂p₁ - θ₀| ^ 2 * α)) / |∫ x, x ∂p₁ - θ₀| ^ 2 ≤ (T α : ℝ)) :
    let Δ := |∫ x, x ∂p₁ - θ₀|
    (fun α ↦ if α ∈ Set.Ioo (0 : ℝ) 1 then
      (∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime (ktBettingCS (X α) α)) (T α) ω
        ∂(P α)[|{ω | ∀ n ∈ Set.Icc 1 (T α), θ₀ ∈ ktBettingCS (X α) α 0 n ω}]).toReal
      else 0) =O[𝓝[>] (0 : ℝ)] (fun α ↦ Real.log (1 / (α * Δ)) / Δ ^ 2) := by
  intro Δ
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hθ_ne)
  set B : ℝ := max 0 (8 * Real.log (2 * Δ) + 16 * Real.log (2 / Δ))
  set C : ℝ := 8 + B
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  set δ := min (1 : ℝ) (1 / (Real.exp 1 * Δ))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds hδ_pos] with α hα_lt hα_pos
  change 0 < α at hα_pos
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt.trans_le (min_le_left _ _)⟩
  have hα_small : α ≤ 1 / (Real.exp 1 * Δ) := hα_lt.le.trans (min_le_right _ _)
  have hlog_ge1 : 1 ≤ Real.log (1 / (α * Δ)) := by
    have hmul : Real.exp 1 ≤ 1 / (α * Δ) := by
      rw [le_div_iff₀ (mul_pos hα_pos hΔ_pos)]
      have h1 : α * (Real.exp 1 * Δ) ≤ 1 :=
        (le_div_iff₀ (mul_pos (Real.exp_pos 1) hΔ_pos)).mp hα_small
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / (α * Δ)) := Real.log_le_log (Real.exp_pos 1) hmul
  rcases hvalid α hα_Ioo with ⟨hP_prob, hXm, hXmem, hcond, hindep, hlaw, hpre, hT⟩
  have hRes := boundedMean_nonPartitioned_delay_only hXm hα_Ioo.1 hα_Ioo.2 (P α) hXmem hcond hp₁
    hindep hlaw hpre hθ₀ hθ_ne hT
  have hle := hRes.2.2.2.2.2
  have hlog_split : Real.log (2 / α) = Real.log (1 / (α * Δ)) + Real.log (2 * Δ) := by
    have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
    have hrew : 2 / α = (1 / (α * Δ)) * (2 * Δ) := by field_simp [hα_pos.ne', hΔ_ne]
    rw [hrew, Real.log_mul (by positivity) (by positivity)]
  have hnum_le : 8 * Real.log (2 / α) + 16 * Real.log (2 / Δ) ≤ C * Real.log (1 / (α * Δ)) := by
    rw [hlog_split]
    have hB_ge : 8 * Real.log (2 * Δ) + 16 * Real.log (2 / Δ) ≤ B * Real.log (1 / (α * Δ)) :=
      (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hlog_ge1)
    dsimp [C]; linarith
  have hrhs_pos : 0 ≤ Real.log (1 / (α * Δ)) / Δ ^ 2 := div_nonneg (by linarith) (sq_nonneg Δ)
  rw [ite_eq_left hα_Ioo, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrhs_pos]
  exact hle.trans ((div_le_div_of_nonneg_right hnum_le (sq_nonneg Δ)).trans_eq (by ring))

end NonPartitionedMain

end Papers.arxiv_2309_09111
