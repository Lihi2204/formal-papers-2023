module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Janus, Bogumil Ulanicki, and
   Kegong Diao, "Optimal Scheduling of Variable Speed Pumps using Mixed Integer Linear
   Programming - Towards an Automated Approach", arXiv:2309.04715 (v1),
   https://arxiv.org/abs/2309.04715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_04715.CaseStudyMILP

import Papers.arxiv_2309_04715.CaseStudyMILPMonotonicity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unconditional Concrete Section 3 Coupled VSP MILP Witness

This module constructs an unconditional concrete benchmark witness
(`caseStudyMILP_section3_witness`) over the **full coupled** variable-speed pump (VSP)
mixed-integer linear program (`caseStudyMILPConfig` and `caseStudyMILPFeasibleWithMinLevel` from
`CaseStudyMILP`) instantiated on `ulanickiVSPBenchmark`, verifying strict global minimum cost
increases under:
1. raising the required terminal tank level gain `Δx = 0 < 1 / 2`;
2. raising the water demand profile `![1, 1] < ![1, 9]`;
3. raising the tank base elevation `z = 200 < 260`.
-/

public section

open Matrix

namespace Papers.arxiv_2309_04715

section ConcreteMILPWitness

private lemma caseStudy_pipe1_feasible (r : ℝ) (q h1 h2 : ℝ)
    (hq : 1 ≤ q ∧ q ≤ 10) (hh : h1 - h2 = 11 * r * q - 10 * r) :
    IsLinearizedPipeStep r 1 10 q h1 h2 ![0, 0, q] ![0, 0, 1] := by
  rw [isLinearizedPipeStep_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Optimization.isBinaryVec_iff]; intro i; fin_cases i <;> simp
  · intro i; fin_cases i
    · simp [pipeSegLower_zero, pipeSegUpper_zero]
    · simp [pipeSegLower_one, pipeSegUpper_one]
    · simpa [pipeSegLower_two, pipeSegUpper_two] using hq
  · rw [Fin.sum_univ_three]; norm_num
  · rw [Fin.sum_univ_three]; norm_num
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pipeSegSlope_two r (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 10),
      pipeSegIntercept_two r (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 10)]
    linarith

private lemma caseStudy_pipe_mid_feasible (r : ℝ) (q h1 h2 : ℝ)
    (hq : -1 ≤ q ∧ q ≤ 1) (hh : h1 - h2 = r * q) :
    IsLinearizedPipeStep r 1 10 q h1 h2 ![0, q, 0] ![0, 1, 0] := by
  rw [isLinearizedPipeStep_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Optimization.isBinaryVec_iff]; intro i; fin_cases i <;> simp
  · intro i; fin_cases i
    · simp [pipeSegLower_zero, pipeSegUpper_zero]
    · simpa [pipeSegLower_one, pipeSegUpper_one] using hq
    · simp [pipeSegLower_two, pipeSegUpper_two]
  · rw [Fin.sum_univ_three]; norm_num
  · rw [Fin.sum_univ_three]; norm_num
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pipeSegSlope_one r (by norm_num : (0 : ℝ) < 1) 10, pipeSegIntercept_one]
    linarith

private lemma linPipeHeadloss_nonneg_of_q_nonneg {R q1 q2 q h1 h2 : ℝ} {ww bb : Fin 3 → ℝ}
    (hR : 0 ≤ R) (hq1 : 0 < q1) (hq2 : q1 < q2) (hq : 0 ≤ q)
    (hp : IsLinearizedPipeStep R q1 q2 q h1 h2 ww bb) :
    0 ≤ h1 - h2 := by
  rw [isLinearizedPipeStep_iff] at hp
  obtain ⟨hb, hbox, hsum_w, hsum_b, hlin⟩ := hp
  have hb01 : ∀ i, bb i = 0 ∨ bb i = 1 := fun i ↦ (Optimization.isBinary_iff (bb i)).mp (hb i)
  have hlo0 : -q2 * bb 0 ≤ ww 0 := by
    simpa [pipeSegLower_zero, mul_comm] using (hbox 0).1
  have hhi0 : ww 0 ≤ -q1 * bb 0 := by
    simpa [pipeSegUpper_zero, mul_comm] using (hbox 0).2
  have hlo1 : -q1 * bb 1 ≤ ww 1 := by
    simpa [pipeSegLower_one, mul_comm] using (hbox 1).1
  have hhi1 : ww 1 ≤ q1 * bb 1 := by
    simpa [pipeSegUpper_one, mul_comm] using (hbox 1).2
  have hlo2 : q1 * bb 2 ≤ ww 2 := by
    simpa [pipeSegLower_two, mul_comm] using (hbox 2).1
  have hhi2 : ww 2 ≤ q2 * bb 2 := by
    simpa [pipeSegUpper_two, mul_comm] using (hbox 2).2
  rw [Fin.sum_univ_three] at hsum_w hsum_b hlin
  rcases hb01 0 with h0 | h0 <;> rcases hb01 1 with h1_b | h1_b <;>
    rcases hb01 2 with h2_b | h2_b <;>
    simp only [h0, h1_b, h2_b, mul_zero, mul_one] at hsum_b hlo0 hhi0 hlo1 hhi1 hlo2 hhi2
  · exfalso; linarith
  · have hw0 : ww 0 = 0 := by linarith
    have hw1 : ww 1 = 0 := by linarith
    have hw2 : ww 2 = q := by linarith
    have hq_ge : q1 ≤ q := by linarith
    have hslope : pipeSegSlope R q1 q2 2 = R * (q1 + q2) := by
      rw [pipeSegSlope_two R hq1.le hq2, add_comm]
    have hint : pipeSegIntercept R q1 q2 2 = -R * q1 * q2 := pipeSegIntercept_two R hq1.le hq2
    have heval : h1 - h2 = R * (q1 + q2) * q - R * q1 * q2 := by
      rw [h0, h1_b, h2_b, hw0, hw1, hw2, hslope, hint] at hlin
      linarith
    rw [heval]
    have hprod : R * q1 * q2 ≤ R * (q1 + q2) * q := by
      have h1_nn : 0 ≤ R * (q1 + q2) := mul_nonneg hR (by linarith)
      have hsq : 0 ≤ R * q1 * q1 := mul_nonneg (mul_nonneg hR hq1.le) hq1.le
      calc R * q1 * q2 ≤ R * (q1 + q2) * q1 := by nlinarith
        _ ≤ R * (q1 + q2) * q := mul_le_mul_of_nonneg_left hq_ge h1_nn
    linarith
  · have hw0 : ww 0 = 0 := by linarith
    have hw2 : ww 2 = 0 := by linarith
    have hw1 : ww 1 = q := by linarith
    have hslope : pipeSegSlope R q1 q2 1 = R * q1 := pipeSegSlope_one R hq1 q2
    have hint : pipeSegIntercept R q1 q2 1 = 0 := pipeSegIntercept_one R q1 q2
    have heval : h1 - h2 = R * q1 * q := by
      rw [h0, h1_b, h2_b, hw0, hw1, hw2, hslope, hint] at hlin
      linarith
    rw [heval]
    exact mul_nonneg (mul_nonneg hR hq1.le) hq
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

private lemma caseStudy_vsp_on_facet0 (s q dh : ℝ)
    (hq : 0 ≤ q ∧ q ≤ 5) (hs1 : 1 / 2 + q / 10 ≤ s) (hs2 : s ≤ 6 / 5 - q / 25)
    (hdh : dh = 170 * s - 7 * q - 60) :
    IsLinearizedVSPStep ulanickiVSPBenchmark 200 1 s q dh
      ![1, 0, 0, 0] ![s, 0, 0, 0] ![q, 0, 0, 0] := by
  obtain ⟨hqMax, hdd, hee, hff⟩ := ulanickiVSPBenchmark_plane_coeffs
  obtain ⟨hv_nom, hv0_pt, hv1_pt, _, _⟩ := ulanickiVSPBenchmark_vertices
  have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
  have htri0 : ![q, s] ∈ convexHull ℝ
      {vspNomProj ulanickiVSPBenchmark, vspBoundaryProj ulanickiVSPBenchmark 0,
        vspBoundaryProj ulanickiVSPBenchmark (nextSeg 0)} := by
    rw [nextSeg_zero, hv_nom, hv0_pt, hv1_pt]
    let w₀ : ℝ := q / 5
    let w₁ : ℝ := (10 / 7) * (6 / 5 - q / 25 - s)
    let w₂ : ℝ := (10 / 7) * (s - 1 / 2 - q / 10)
    refine mem_convexHull_of_exists_fintype ![w₀, w₁, w₂] ![![5, 1], ![0, 1 / 2], ![0, 6 / 5]]
      (fun r ↦ by fin_cases r <;> dsimp [w₀, w₁, w₂] <;> linarith)
      (by rw [Fin.sum_univ_three]; dsimp [w₀, w₁, w₂]; ring)
      (fun r ↦ by fin_cases r <;> simp) ?_
    rw [Fin.sum_univ_three]
    ext c; fin_cases c
    · dsimp; simp [w₀, w₁, w₂]
    · dsimp; simp [w₀, w₁, w₂]; ring
  rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff, isHomogenizedVSPDomain_iff]
  refine ⟨⟨Optimization.isBinary_one, ?_, by rw [Fin.sum_univ_four]; norm_num,
      by rw [Fin.sum_univ_four]; norm_num, by rw [Fin.sum_univ_four]; norm_num,
      fun i ↦ by
        fin_cases i <;>
          (dsimp; simp only [one_div, one_mul, zero_mul]; exact ⟨by linarith, by linarith⟩),
      fun i ↦ by
        rw [hqMax]; fin_cases i <;>
          (dsimp; simp only [one_mul, zero_mul]; exact ⟨by linarith, by linarith⟩)⟩,
    ?_, fun i r ↦ ?_⟩
  · rw [Optimization.isBinaryVec_iff]; intro i; fin_cases i <;> simp
  · rw [Fin.sum_univ_four]
    simp only [hdd, hee, hff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by linarith, by linarith⟩
  · by_cases hi0 : i = 0
    · subst hi0
      simpa only [Matrix.cons_val_zero, one_mul] using
        (vspTriDomainMat_mulVec_add_offset_le_zero_iff isWellFormed_ulanickiVSPBenchmark 0
          ![q, s]).mpr htri0 r
    · have hai : (![1, 0, 0, 0] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
      have hqi : (![q, 0, 0, 0] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
      have hsi : (![s, 0, 0, 0] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
      rw [hai, hqi, hsi, hv0, Matrix.mulVec_zero, Pi.zero_apply, zero_mul, add_zero]

private lemma caseStudy_vsp_on_facet3 (s q dh : ℝ)
    (hq : 0 ≤ q ∧ q ≤ 5) (hs1 : 1 / 2 ≤ s) (hs2 : s ≤ 1 / 2 + q / 10)
    (hdh : dh = 150 * s - 5 * q - 50) :
    IsLinearizedVSPStep ulanickiVSPBenchmark 200 1 s q dh
      ![0, 0, 0, 1] ![0, 0, 0, s] ![0, 0, 0, q] := by
  obtain ⟨hqMax, hdd, hee, hff⟩ := ulanickiVSPBenchmark_plane_coeffs
  obtain ⟨hv_nom, hv0_pt, _, _, hv3_pt⟩ := ulanickiVSPBenchmark_vertices
  have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
  have htri3 : ![q, s] ∈ convexHull ℝ
      {vspNomProj ulanickiVSPBenchmark, vspBoundaryProj ulanickiVSPBenchmark 3,
        vspBoundaryProj ulanickiVSPBenchmark (nextSeg 3)} := by
    rw [nextSeg_three, hv_nom, hv3_pt, hv0_pt]
    let w₀ : ℝ := 2 * s - 1
    let w₁ : ℝ := q / 5 - (2 * s - 1)
    let w₂ : ℝ := 1 - q / 5
    refine mem_convexHull_of_exists_fintype ![w₀, w₁, w₂] ![![5, 1], ![5, 1 / 2], ![0, 1 / 2]]
      (fun r ↦ by fin_cases r <;> dsimp [w₀, w₁, w₂] <;> linarith)
      (by rw [Fin.sum_univ_three]; dsimp [w₀, w₁, w₂]; ring)
      (fun r ↦ by fin_cases r <;> simp) ?_
    rw [Fin.sum_univ_three]
    ext c; fin_cases c <;> (dsimp; simp [w₀, w₁, w₂]; ring)
  rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff, isHomogenizedVSPDomain_iff]
  refine ⟨⟨Optimization.isBinary_one, ?_, by rw [Fin.sum_univ_four]; norm_num,
      by rw [Fin.sum_univ_four]; norm_num, by rw [Fin.sum_univ_four]; norm_num,
      fun i ↦ by
        fin_cases i <;>
          (dsimp; simp only [one_div, one_mul, zero_mul]; exact ⟨by linarith, by linarith⟩),
      fun i ↦ by
        rw [hqMax]; fin_cases i <;>
          (dsimp; simp only [one_mul, zero_mul]; exact ⟨by linarith, by linarith⟩)⟩,
    ?_, fun i r ↦ ?_⟩
  · rw [Optimization.isBinaryVec_iff]; intro i; fin_cases i <;> simp
  · rw [Fin.sum_univ_four]
    simp only [hdd, hee, hff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by linarith, by linarith⟩
  · by_cases hi3 : i = 3
    · subst hi3
      have hpoly := (vspTriDomainMat_mulVec_add_offset_le_zero_iff
        isWellFormed_ulanickiVSPBenchmark 3 ![q, s]).mpr htri3 r
      rw [show (![0, 0, 0, (1 : ℝ)] : Fin 4 → ℝ) 3 = 1 from rfl,
        show (![0, 0, 0, q] : Fin 4 → ℝ) 3 = q from rfl,
        show (![0, 0, 0, s] : Fin 4 → ℝ) 3 = s from rfl, one_mul]
      exact hpoly
    · have hai : (![0, 0, 0, 1] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
      have hqi : (![0, 0, 0, q] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
      have hsi : (![0, 0, 0, s] : Fin 4 → ℝ) i = 0 := by fin_cases i <;> simp_all
      rw [hai, hqi, hsi, hv0, Matrix.mulVec_zero, Pi.zero_apply, zero_mul, add_zero]

private lemma caseStudy_vsp_off (dh : ℝ) (hdh : |dh| ≤ 200) :
    IsLinearizedVSPStep ulanickiVSPBenchmark 200 0 0 0 dh 0 0 0 := by
  have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
  rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff, isHomogenizedVSPDomain_iff]
  refine ⟨⟨Optimization.isBinary_zero, Optimization.isBinaryVec_zero, by simp, by simp,
      by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩, ?_, fun i r ↦ ?_⟩
  · simp only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, sub_eq_add_neg,
      neg_zero, one_mul]
    simpa [one_mul] using abs_le.mp hdh
  · simp only [Pi.zero_apply, hv0, Matrix.mulVec_zero, zero_mul, add_zero, le_refl]

private lemma ulanicki_active_pPump_lower_bound {n q s p : ℝ}
    (hpow : IsPumpPowerBigU 500
      (linPumpPowerFlowCoeff 0 0 10 1 (1 / 2))
      (linPumpPowerSpeedCoeff 0 10 1 1 (1 / 2))
      (linPumpPowerIntercept 0 0 10 1 1 (1 / 2)) n q s p)
    (hq0 : n = 0 → q = 0)
    (hs : n = 1 → 1 / 2 ≤ s) :
    (5 / 2) * q ≤ p := by
  have hmq : linPumpPowerFlowCoeff 0 0 10 1 (1 / 2) = 5 / 2 := by
    rw [linPumpPowerFlowCoeff_apply]; norm_num
  have hms : linPumpPowerSpeedCoeff 0 10 1 1 (1 / 2) = 43 / 4 := by
    rw [linPumpPowerSpeedCoeff_apply]; norm_num
  have hc : linPumpPowerIntercept 0 0 10 1 1 (1 / 2) = -21 / 4 := by
    rw [linPumpPowerIntercept_apply]; norm_num
  rw [hmq, hms, hc, isPumpPowerBigU_iff] at hpow
  rcases (Optimization.isBinary_iff n).mp hpow.1 with rfl | rfl
  · rw [hq0 rfl, mul_zero]; exact hpow.2.2.2.1
  · have hlin : p = 5 / 2 * q + 43 / 4 * s - 21 / 4 := by linarith [hpow.2.1, hpow.2.2.1]
    linarith [hs rfl]

private lemma linear_ge_of_mem_convexHull_three {v₀ v₁ v₂ x : Fin 2 → ℝ} {a b c : ℝ}
    (hx : x ∈ convexHull ℝ {v₀, v₁, v₂})
    (h0 : c ≤ a * v₀ 0 + b * v₀ 1)
    (h1 : c ≤ a * v₁ 0 + b * v₁ 1)
    (h2 : c ≤ a * v₂ 0 + b * v₂ 1) :
    c ≤ a * x 0 + b * x 1 := by
  have hconv : Convex ℝ {y : Fin 2 → ℝ | c ≤ a * y 0 + b * y 1} := by
    intro y hy z hz u v hu hv huv
    change c ≤ a * (u • y + v • z) 0 + b * (u • y + v • z) 1
    have hy' : u * c ≤ u * (a * y 0 + b * y 1) := mul_le_mul_of_nonneg_left hy hu
    have hz' : v * c ≤ v * (a * z 0 + b * z 1) := mul_le_mul_of_nonneg_left hz hv
    have hcu : c = u * c + v * c := by
      calc c = (u + v) * c := by rw [huv, one_mul]
        _ = u * c + v * c := by ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  exact convexHull_min (by rintro y (rfl | rfl | rfl) <;> assumption) hconv hx

private lemma caseStudy_ulanicki_s_ge_of_dh_ge {s q dh : ℝ} {aa ss qq : Fin 4 → ℝ}
    (hstep : IsLinearizedVSPStep ulanickiVSPBenchmark 200 1 s q dh aa ss qq)
    (hdh : 102 ≤ dh) :
    19 / 20 ≤ s := by
  have hmem := (exists_isLinearizedVSPStep_iff isWellFormed_ulanickiVSPBenchmark 200 1 s q dh).mp
    ⟨aa, ss, qq, hstep⟩
  rcases hmem with ⟨h0, _⟩ | ⟨_, i, htri, hplane⟩
  · norm_num at h0
  · obtain ⟨hq0, hqMax, hsMin, hsMax⟩ :=
      vspTriDomain_subset_box isWellFormed_ulanickiVSPBenchmark i htri
    obtain ⟨_, hdd, hee, hff⟩ := ulanickiVSPBenchmark_plane_coeffs
    obtain ⟨hv_nom, hv0, hv1, hv2, hv3⟩ := ulanickiVSPBenchmark_vertices
    rw [hdd i, hee i, hff i] at hplane
    dsimp at hq0 hqMax hsMin hsMax
    fin_cases i <;> dsimp at htri hplane ⊢
    · linarith
    · rw [hv_nom, hv1, hv2] at htri
      have hs1 : 1 ≤ s := by
        simpa using linear_ge_of_mem_convexHull_three (a := 0) (b := 1) (c := 1) htri
          (by norm_num) (by norm_num) (by norm_num)
      linarith
    · rw [hv_nom, hv2, hv3] at htri
      have hq5 : 5 ≤ q := by
        simpa using linear_ge_of_mem_convexHull_three (a := 1) (b := 0) (c := 5) htri
          (by norm_num) (by norm_num) (by norm_num)
      linarith
    · linarith

private noncomputable def wDBase : CaseStudyDesign :=
  { tankElevation := 200, initLevel := 5 / 2, endLevel := 5 / 2,
    avgDemand := 1, tankDiameter := 4 }

private noncomputable def wRPipe : Fin 4 → ℝ := ![1 / 1000, 1 / 1000, 1 / 500, 1 / 500]

private def wBpPipe : Fin 4 → PipeBreakpoints := fun _ ↦ { q1 := 1, q2 := 10 }

private def wTariff : Fin 2 → ℝ := ![1, 1]

private noncomputable def wCfgBase :
    WaterNetworkMILPConfig 2 (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2) :=
  caseStudyMILPConfig (by decide : 0 < 2) wDBase 160 wRPipe wBpPipe
    ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2) (fun _ ↦ 190) (fun _ ↦ 280) 10
    ![1, 1] wTariff 1

private noncomputable def wCfgDem :
    WaterNetworkMILPConfig 2 (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2) :=
  caseStudyMILPConfig (by decide : 0 < 2) wDBase 160 wRPipe wBpPipe
    ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2) (fun _ ↦ 190) (fun _ ↦ 280) 10
    ![1, 9] wTariff 1

private noncomputable def wCfgElev :
    WaterNetworkMILPConfig 2 (Fin 4) (Fin 1) (Fin 1) (Fin 4) (Fin 2) :=
  caseStudyMILPConfig (by decide : 0 < 2) { wDBase with tankElevation := 260 }
    160 wRPipe wBpPipe ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
    (fun _ ↦ 250) (fun _ ↦ 340) 10 ![1, 1] wTariff 1

private lemma wArea_eq : wDBase.tankArea = 4 * Real.pi := by
  rw [CaseStudyDesign.tankArea_apply, cylindricalTankArea_def]; dsimp [wDBase]; ring

private lemma wArea_lo : 12 < wDBase.tankArea := by rw [wArea_eq]; linarith [Real.pi_gt_three]

private lemma wArea_hi : wDBase.tankArea < 16 := by rw [wArea_eq]; linarith [Real.pi_lt_four]

private lemma wArea_ne : wDBase.tankArea ≠ 0 := by linarith [wArea_lo]

private lemma wHmq : linPumpPowerFlowCoeff 0 0 10 1 (1 / 2) = 5 / 2 := by
  rw [linPumpPowerFlowCoeff_apply]; norm_num

private lemma wHms : linPumpPowerSpeedCoeff 0 10 1 1 (1 / 2) = 43 / 4 := by
  rw [linPumpPowerSpeedCoeff_apply]; norm_num

private lemma wHc : linPumpPowerIntercept 0 0 10 1 1 (1 / 2) = -21 / 4 := by
  rw [linPumpPowerIntercept_apply]; norm_num

private lemma wActive_lb {st : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2)}
    {dh : Fin 2 → Fin 2 → ℝ}
    (hvsp : ∀ k j, IsLinearizedVSPStep ulanickiVSPBenchmark 200 (st.nPump k j) (st.sPump k j)
      (st.qPump k j) (dh k j) (st.aaPump k j) (st.ssPump k j) (st.qqPump k j))
    (hpow : ∀ k j, IsPumpPowerBigU 500
      (linPumpPowerFlowCoeff 0 0 10 1 (1 / 2))
      (linPumpPowerSpeedCoeff 0 10 1 1 (1 / 2))
      (linPumpPowerIntercept 0 0 10 1 1 (1 / 2))
      (st.nPump k j) (st.qPump k j) (st.sPump k j) (st.pPump k j)) :
    (5 / 2) * (st.qPump 1 0 + st.qPump 1 1) ≤ st.pPump 1 0 + st.pPump 1 1 := by
  have hq_ge : ∀ j, st.nPump 1 j = 0 → st.qPump 1 j = 0 := fun j hn0 ↦ by
    have h := (exists_isLinearizedVSPStep_iff isWellFormed_ulanickiVSPBenchmark 200
      (st.nPump 1 j) (st.sPump 1 j) (st.qPump 1 j) (dh 1 j)).mp
      ⟨st.aaPump 1 j, st.ssPump 1 j, st.qqPump 1 j, hvsp 1 j⟩
    rcases h with ⟨_, _, hq, _⟩ | ⟨h1, _⟩
    · exact hq
    · linarith
  have hs_ge : ∀ j, st.nPump 1 j = 1 → 1 / 2 ≤ st.sPump 1 j := fun j hn1 ↦ by
    have h := (exists_isLinearizedVSPStep_iff isWellFormed_ulanickiVSPBenchmark 200
      (st.nPump 1 j) (st.sPump 1 j) (st.qPump 1 j) (dh 1 j)).mp
      ⟨st.aaPump 1 j, st.ssPump 1 j, st.qqPump 1 j, hvsp 1 j⟩
    rcases h with ⟨h0, _⟩ | ⟨_, i, htri, _⟩
    · linarith
    · exact (vspTriDomain_subset_box isWellFormed_ulanickiVSPBenchmark i htri).2.2.1
  linarith [ulanicki_active_pPump_lower_bound (hpow 1 0) (hq_ge 0) (hs_ge 0),
    ulanicki_active_pPump_lower_bound (hpow 1 1) (hq_ge 1) (hs_ge 1)]

private lemma wPump_nonneg_0 {st : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2)}
    (hpow : ∀ k j, IsPumpPowerBigU 500
      (linPumpPowerFlowCoeff 0 0 10 1 (1 / 2))
      (linPumpPowerSpeedCoeff 0 10 1 1 (1 / 2))
      (linPumpPowerIntercept 0 0 10 1 1 (1 / 2))
      (st.nPump k j) (st.qPump k j) (st.sPump k j) (st.pPump k j)) :
    0 ≤ st.pPump 0 0 + st.pPump 0 1 := by
  have hp0 := hpow 0 0
  have hp1 := hpow 0 1
  rw [isPumpPowerBigU_iff] at hp0 hp1
  linarith [hp0.2.2.2.1, hp1.2.2.2.1]

private lemma wCfg_pPump_bounds
    {design : CaseStudyDesign} {hTankMin hTankMax : Fin 2 → ℝ} {demand : Fin 2 → ℝ}
    {st : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2)}
    (hfeas : (caseStudyMILPConfig (by decide : 0 < 2) design 160 wRPipe wBpPipe
      ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2) hTankMin hTankMax 10
      demand wTariff 1).IsFeasible st) :
    (5 / 2) * (st.qPump 1 0 + st.qPump 1 1) ≤ st.pPump 1 0 + st.pPump 1 1 ∧
      0 ≤ st.pPump 0 0 + st.pPump 0 1 := by
  have hvsp : ∀ k j, IsLinearizedVSPStep ulanickiVSPBenchmark 200 (st.nPump k j) (st.sPump k j)
      (st.qPump k j) (st.hConn k 1 - st.hConn k 0) (st.aaPump k j) (st.ssPump k j)
      (st.qqPump k j) := fun k j ↦ by
    simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
      caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl] using hfeas.2.2.2.1 k j
  have hpow : ∀ k j, IsPumpPowerBigU 500
      (linPumpPowerFlowCoeff 0 0 10 1 (1 / 2))
      (linPumpPowerSpeedCoeff 0 10 1 1 (1 / 2))
      (linPumpPowerIntercept 0 0 10 1 1 (1 / 2))
      (st.nPump k j) (st.qPump k j) (st.sPump k j) (st.pPump k j) := fun k j ↦ by
    simpa only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
      caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
      caseStudyMILPConfig_s0] using hfeas.2.2.2.2.1 k j
  exact ⟨wActive_lb hvsp hpow, wPump_nonneg_0 hpow⟩

private lemma wBase_bounds :
    (caseStudyMILPFeasibleWithMinLevel wCfgBase 0).Nonempty ∧
      (5 / 2 : ℝ) ≤ sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase 0) ∧
      sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase 0) < 5 := by
  let s1 : ℝ := 109502 / 170000
  let p1 : ℝ := (5 / 2 : ℝ) * 1 + (43 / 4) * s1 - 21 / 4
  let stBase : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2) :=
    { qPipe := fun k ↦ if k = 0 then ![0, 0, -1, 1] else ![1, 1, 0, 1]
      qPump := fun k ↦ if k = 0 then ![0, 0] else ![1, 0]
      hConn := fun k ↦ if k = 0 then ![160, 202.498, 202.498, 202.496]
        else ![159.999, 202.501, 202.5, 202.498]
      hTank := fun _ _ ↦ 202.5
      pPump := fun k ↦ if k = 0 then ![0, 0] else ![p1, 0]
      nPump := fun k ↦ if k = 0 then ![0, 0] else ![1, 0]
      sPump := fun k ↦ if k = 0 then ![0, 0] else ![s1, 0]
      wwPipe := fun k e ↦
        if k = 0 then match e with
          | 0 => ![0, 0, 0] | 1 => ![0, 0, 0] | 2 => ![0, -1, 0] | 3 => ![0, 1, 0]
        else match e with
          | 0 => ![0, 1, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 0] | 3 => ![0, 1, 0]
      bbPipe := fun _ _ ↦ ![0, 1, 0]
      aaPump := fun k j ↦ if k = 1 ∧ j = 0 then ![1, 0, 0, 0] else 0
      ssPump := fun k j ↦ if k = 1 ∧ j = 0 then ![s1, 0, 0, 0] else 0
      qqPump := fun k j ↦ if k = 1 ∧ j = 0 then ![1, 0, 0, 0] else 0 }
  have hstBase_mem : stBase ∈ caseStudyMILPFeasibleWithMinLevel wCfgBase 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by norm_num [stBase]⟩
    · rw [show IsNodalMassBalance (connIncidence wCfgBase.fromNode wCfgBase.toNode)
          (fun k ↦ Sum.elim (stBase.qPipe k) (stBase.qPump k)) wCfgBase.demand ↔
          IsNodalMassBalance caseStudyConnIncidence
            (fun k ↦ caseStudyFlow (stBase.qPipe k) (stBase.qPump k))
            (fun k ↦ caseStudyDemand ((![1, 1] : Fin 2 → ℝ) k)) by
        dsimp only [wCfgBase]; simp [connIncidence_caseStudyMILP, caseStudyFlow_def]]
      rw [isNodalMassBalance_caseStudy_iff]
      intro k; fin_cases k <;> norm_num [stBase]
    · intro v; fin_cases v
      rw [isTankDynamics_iff]
      refine ⟨by dsimp only [wCfgBase]; simp [wDBase, stBase]; norm_num, fun k hk ↦ ?_⟩
      fin_cases k
      · norm_num at hk
      · dsimp only [wCfgBase]; simp [fixedIncidence_caseStudyMILP_tank_mulVec, stBase]
    · intro k e; fin_cases k <;> fin_cases e
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stBase]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stBase, nodeHead_inl, nodeHead_inr])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stBase]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stBase, nodeHead_inl])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stBase]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stBase, nodeHead_inl, nodeHead_inr]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stBase]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stBase, nodeHead_inl]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stBase]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stBase, nodeHead_inl, nodeHead_inr]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stBase]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stBase, nodeHead_inl]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stBase]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stBase, nodeHead_inl, nodeHead_inr])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stBase]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stBase, nodeHead_inl]; norm_num)
    · intro k j; fin_cases k <;> fin_cases j
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgBase]; simp [stBase, nodeHead_inl]; norm_num)
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgBase]; simp [stBase, nodeHead_inl]; norm_num)
      · exact caseStudy_vsp_on_facet0 s1 1 (202.501 - 159.999)
          (by norm_num) (by norm_num [s1]) (by norm_num [s1]) (by norm_num [s1])
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgBase]; simp [stBase, nodeHead_inl]; norm_num)
    · intro k j; fin_cases k <;> fin_cases j
      · dsimp only [wCfgBase]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stBase, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
      · dsimp only [wCfgBase]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stBase, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
      · dsimp only [wCfgBase]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stBase, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num [p1, s1]
      · dsimp only [wCfgBase]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stBase, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
    · intro k v; fin_cases k <;> fin_cases v <;>
        (dsimp only [wCfgBase]; simp [stBase]; norm_num)
    · intro v; fin_cases v; dsimp only [wCfgBase]; simp [stBase]
  have hobj_base_lt : wCfgBase.objective stBase < 5 := by
    dsimp only [wCfgBase]
    simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply, Fin.sum_univ_two,
      caseStudyMILPConfig_tariff, caseStudyMILPConfig_dt, stBase, wTariff]
    norm_num [p1, s1]
  obtain ⟨st₁, hst₁, hmin₁⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel wCfgBase 0 ⟨stBase, hstBase_mem⟩
  have hs1 : sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase 0) =
      wCfgBase.objective st₁ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, st₁, hst₁, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin₁ hx) (fun w hw ↦ ⟨_, ⟨st₁, hst₁, rfl⟩, hw⟩)
  have hle : wCfgBase.objective st₁ ≤ wCfgBase.objective stBase := hmin₁ hstBase_mem
  have hge : (5 / 2 : ℝ) ≤
      sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase 0) := by
    apply le_csInf (Set.Nonempty.image wCfgBase.objective ⟨stBase, hstBase_mem⟩)
    rintro _ ⟨st, ⟨hfeas, hlev⟩, rfl⟩
    have hqsum := sum_pumpedFlow_postInit_eq_of_isFeasible wArea_ne hfeas
    have hfilt : (Finset.univ.filter (fun m : Fin 2 ↦ 0 < m.val)) = {1} := by decide
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at hqsum
    have h0 : (0 : ℝ) ≤ (st.hTank ⟨1, by decide⟩ 0 - st.hTank ⟨0, by decide⟩ 0) *
        wDBase.tankArea :=
      mul_nonneg hlev (by linarith [wArea_lo])
    have hq1 : 1 ≤ st.qPump 1 0 + st.qPump 1 1 := by
      have hd1 : (![1, 1] : Fin 2 → ℝ) 1 = 1 := rfl
      rw [hd1] at hqsum
      linarith
    obtain ⟨hp1_lb, hp0_lb⟩ := wCfg_pPump_bounds hfeas
    dsimp only [wCfgBase]
    simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply, Fin.sum_univ_two,
      caseStudyMILPConfig_tariff, caseStudyMILPConfig_dt, wTariff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  exact ⟨⟨stBase, hstBase_mem⟩, hge, by rw [hs1]; linarith [hle, hobj_base_lt]⟩

private lemma wBase_sInf_lt :
    sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase 0) < 5 :=
  wBase_bounds.2.2

private lemma wH1 :
    sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase 0) <
      sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase (1 / 2)) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  let qL : ℝ := 1 / 2 + Real.pi
  let hL : ℝ := 203
  let dhL : ℝ := hL + 11 / 1000 * (1 + 2 * Real.pi) - 10 / 1000 +
    (11 / 500 * (2 * Real.pi) - 10 / 500) -
    (160 - (11 / 1000 * (1 + 2 * Real.pi) - 10 / 1000))
  let sL : ℝ := (dhL + 5 * qL + 50) / 150
  let pL : ℝ := (5 / 2) * qL + (43 / 4) * sL - 21 / 4
  let stLvl : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2) :=
    { qPipe := fun k ↦ if k = 0 then ![0, 0, -1, 1]
        else ![1 + 2 * Real.pi, 1 + 2 * Real.pi, 2 * Real.pi, 1]
      qPump := fun k ↦ if k = 0 then ![0, 0] else ![qL, qL]
      hConn := fun k ↦ if k = 0 then ![160, 202.498, 202.498, 202.496]
        else ![160 - (11 / 1000 * (1 + 2 * Real.pi) - 10 / 1000),
          hL + 11 / 1000 * (1 + 2 * Real.pi) - 10 / 1000 +
            (11 / 500 * (2 * Real.pi) - 10 / 500),
          hL + (11 / 500 * (2 * Real.pi) - 10 / 500),
          hL + (11 / 500 * (2 * Real.pi) - 10 / 500) - 1 / 500]
      hTank := fun k _ ↦ if k = 0 then 202.5 else hL
      pPump := fun k ↦ if k = 0 then ![0, 0] else ![pL, pL]
      nPump := fun k ↦ if k = 0 then ![0, 0] else ![1, 1]
      sPump := fun k ↦ if k = 0 then ![0, 0] else ![sL, sL]
      wwPipe := fun k e ↦
        if k = 0 then match e with
          | 0 => ![0, 0, 0] | 1 => ![0, 0, 0] | 2 => ![0, -1, 0] | 3 => ![0, 1, 0]
        else match e with
          | 0 => ![0, 0, 1 + 2 * Real.pi] | 1 => ![0, 0, 1 + 2 * Real.pi]
          | 2 => ![0, 0, 2 * Real.pi] | 3 => ![0, 1, 0]
      bbPipe := fun k e ↦
        if k = 0 then ![0, 1, 0]
        else if e = 3 then ![0, 1, 0] else ![0, 0, 1]
      aaPump := fun k _ ↦ if k = 1 then ![0, 0, 0, 1] else 0
      ssPump := fun k _ ↦ if k = 1 then ![0, 0, 0, sL] else 0
      qqPump := fun k _ ↦ if k = 1 then ![0, 0, 0, qL] else 0 }
  have hstLvl_mem : stLvl ∈ caseStudyMILPFeasibleWithMinLevel wCfgBase (1 / 2) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by norm_num [stLvl, hL]⟩
    · rw [show IsNodalMassBalance (connIncidence wCfgBase.fromNode wCfgBase.toNode)
          (fun k ↦ Sum.elim (stLvl.qPipe k) (stLvl.qPump k)) wCfgBase.demand ↔
          IsNodalMassBalance caseStudyConnIncidence
            (fun k ↦ caseStudyFlow (stLvl.qPipe k) (stLvl.qPump k))
            (fun k ↦ caseStudyDemand ((![1, 1] : Fin 2 → ℝ) k)) by
        dsimp only [wCfgBase]; simp [connIncidence_caseStudyMILP, caseStudyFlow_def]]
      rw [isNodalMassBalance_caseStudy_iff]
      intro k; fin_cases k
      · norm_num [stLvl]
      · simp only [stLvl, qL]; norm_num; refine ⟨by ring, by ring, by ring⟩
    · intro v; fin_cases v
      rw [isTankDynamics_iff]
      refine ⟨by dsimp only [wCfgBase]; simp [wDBase, stLvl]; norm_num, fun k hk ↦ ?_⟩
      fin_cases k
      · norm_num at hk
      · dsimp only [wCfgBase]
        simp [fixedIncidence_caseStudyMILP_tank_mulVec, stLvl, hL,
          CaseStudyDesign.tankArea_apply, cylindricalTankArea_def, wDBase]
        field_simp [hpi3.ne']; ring
    · intro k e; fin_cases k <;> fin_cases e
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stLvl]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stLvl, nodeHead_inl, nodeHead_inr])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stLvl]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stLvl, nodeHead_inl])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stLvl]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stLvl, nodeHead_inl, nodeHead_inr]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stLvl]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stLvl, nodeHead_inl]; norm_num)
      · exact caseStudy_pipe1_feasible _ _ _ _
          ⟨by dsimp [stLvl]; linarith [Real.pi_gt_three],
            by dsimp [stLvl]; linarith [Real.pi_lt_four]⟩
          (by dsimp only [wCfgBase]; simp [wRPipe, stLvl, nodeHead_inl, nodeHead_inr]; ring)
      · exact caseStudy_pipe1_feasible _ _ _ _
          ⟨by dsimp [stLvl]; linarith [Real.pi_gt_three],
            by dsimp [stLvl]; linarith [Real.pi_lt_four]⟩
          (by dsimp only [wCfgBase]; simp [wRPipe, stLvl, nodeHead_inl]; ring)
      · exact caseStudy_pipe1_feasible _ _ _ _
          ⟨by dsimp [stLvl]; linarith [Real.pi_gt_three],
            by dsimp [stLvl]; linarith [Real.pi_lt_four]⟩
          (by dsimp only [wCfgBase]; simp [wRPipe, stLvl, nodeHead_inl, nodeHead_inr, hL]; ring)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stLvl]; norm_num)
          (by dsimp only [wCfgBase]; simp [wRPipe, stLvl, nodeHead_inl])
    · intro k j; fin_cases k <;> fin_cases j
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgBase]; simp [stLvl, nodeHead_inl]; norm_num)
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgBase]; simp [stLvl, nodeHead_inl]; norm_num)
      · exact caseStudy_vsp_on_facet3 sL qL dhL
          ⟨by dsimp [qL]; linarith [Real.pi_gt_three],
            by dsimp [qL]; linarith [Real.pi_lt_four]⟩
          (by dsimp [sL, dhL, qL, hL]; linarith [Real.pi_gt_three, Real.pi_lt_four])
          (by dsimp [sL, dhL, qL, hL]; linarith [Real.pi_gt_three, Real.pi_lt_four])
          (by dsimp [sL, dhL, qL, hL]; ring)
      · exact caseStudy_vsp_on_facet3 sL qL dhL
          ⟨by dsimp [qL]; linarith [Real.pi_gt_three],
            by dsimp [qL]; linarith [Real.pi_lt_four]⟩
          (by dsimp [sL, dhL, qL, hL]; linarith [Real.pi_gt_three, Real.pi_lt_four])
          (by dsimp [sL, dhL, qL, hL]; linarith [Real.pi_gt_three, Real.pi_lt_four])
          (by dsimp [sL, dhL, qL, hL]; ring)
    · intro k j; fin_cases k <;> fin_cases j
      · dsimp only [wCfgBase]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stLvl, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
      · dsimp only [wCfgBase]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stLvl, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
      · dsimp only [wCfgBase]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stLvl, wHmq, wHms, wHc, isPumpPowerBigU_iff,
          Optimization.isBinary_iff]
        norm_num
        refine ⟨by dsimp [pL]; linarith, by dsimp [pL]; linarith,
          by dsimp [pL, qL, sL, dhL, hL]; linarith [Real.pi_gt_three],
          by dsimp [pL, qL, sL, dhL, hL]; linarith [Real.pi_lt_four]⟩
      · dsimp only [wCfgBase]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stLvl, wHmq, wHms, wHc, isPumpPowerBigU_iff,
          Optimization.isBinary_iff]
        norm_num
        refine ⟨by dsimp [pL]; linarith, by dsimp [pL]; linarith,
          by dsimp [pL, qL, sL, dhL, hL]; linarith [Real.pi_gt_three],
          by dsimp [pL, qL, sL, dhL, hL]; linarith [Real.pi_lt_four]⟩
    · intro k v; fin_cases k <;> fin_cases v <;>
        (dsimp only [wCfgBase]; simp [stLvl, hL]; norm_num)
    · intro v; fin_cases v; dsimp only [wCfgBase]; simp [stLvl, hL]; norm_num
  obtain ⟨st₂, hst₂, hmin₂⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel wCfgBase (1 / 2) ⟨stLvl, hstLvl_mem⟩
  have hs2 : sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase (1 / 2)) =
      wCfgBase.objective st₂ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, st₂, hst₂, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin₂ hx) (fun w hw ↦ ⟨_, ⟨st₂, hst₂, rfl⟩, hw⟩)
  have hq_sum := sum_pumpedFlow_postInit_eq_of_isFeasible wArea_ne hst₂.1
  have hfilt : (Finset.univ.filter (fun m : Fin 2 ↦ 0 < m.val)) = {1} := by decide
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at hq_sum
  have hq_lb : (7 : ℝ) ≤ st₂.qPump 1 0 + st₂.qPump 1 1 := by
    have hlvl := hst₂.2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq_sum
    nlinarith [wArea_lo]
  have hp1_lb := wActive_lb (dh := fun k _ ↦ st₂.hConn k 1 - st₂.hConn k 0)
    (fun k j ↦ by
      have h := hst₂.1.2.2.2.1 k j
      dsimp only [wCfgBase] at h
      simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
        caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
        caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl] using h)
    (fun k j ↦ by
      have h := hst₂.1.2.2.2.2.1 k j
      dsimp only [wCfgBase] at h
      simpa only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
        caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
        caseStudyMILPConfig_s0] using h)
  have hp0_lb := wPump_nonneg_0
    (fun k j ↦ by
      have h := hst₂.1.2.2.2.2.1 k j
      dsimp only [wCfgBase] at h
      simpa only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
        caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
        caseStudyMILPConfig_s0] using h)
  have hobj2_lb : (5 : ℝ) < wCfgBase.objective st₂ := by
    dsimp only [wCfgBase]
    simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply, Fin.sum_univ_two,
      caseStudyMILPConfig_tariff, caseStudyMILPConfig_dt, wTariff,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  linarith [wBase_sInf_lt, hs2]

private lemma wH2 :
    sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase 0) <
      sInf (wCfgDem.objective '' caseStudyMILPFeasibleWithMinLevel wCfgDem 0) := by
  let sD : ℝ := (42.678 + 5 * (9 / 2) + 50) / 150
  let pD : ℝ := (5 / 2 : ℝ) * (9 / 2) + (43 / 4) * sD - 21 / 4
  let stDem : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2) :=
    { qPipe := fun k ↦ if k = 0 then ![0, 0, -1, 1] else ![9, 9, 0, 9]
      qPump := fun k ↦ if k = 0 then ![0, 0] else ![9 / 2, 9 / 2]
      hConn := fun k ↦ if k = 0 then ![160, 202.498, 202.498, 202.496]
        else ![159.911, 202.589, 202.5, 202.322]
      hTank := fun _ _ ↦ 202.5
      pPump := fun k ↦ if k = 0 then ![0, 0] else ![pD, pD]
      nPump := fun k ↦ if k = 0 then ![0, 0] else ![1, 1]
      sPump := fun k ↦ if k = 0 then ![0, 0] else ![sD, sD]
      wwPipe := fun k e ↦
        if k = 0 then match e with
          | 0 => ![0, 0, 0] | 1 => ![0, 0, 0] | 2 => ![0, -1, 0] | 3 => ![0, 1, 0]
        else match e with
          | 0 => ![0, 0, 9] | 1 => ![0, 0, 9] | 2 => ![0, 0, 0] | 3 => ![0, 0, 9]
      bbPipe := fun k e ↦
        if k = 0 then ![0, 1, 0]
        else if e = 2 then ![0, 1, 0] else ![0, 0, 1]
      aaPump := fun k _ ↦ if k = 1 then ![0, 0, 0, 1] else 0
      ssPump := fun k _ ↦ if k = 1 then ![0, 0, 0, sD] else 0
      qqPump := fun k _ ↦ if k = 1 then ![0, 0, 0, 9 / 2] else 0 }
  have hstDem_mem : stDem ∈ caseStudyMILPFeasibleWithMinLevel wCfgDem 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by norm_num [stDem]⟩
    · rw [show IsNodalMassBalance (connIncidence wCfgDem.fromNode wCfgDem.toNode)
          (fun k ↦ Sum.elim (stDem.qPipe k) (stDem.qPump k)) wCfgDem.demand ↔
          IsNodalMassBalance caseStudyConnIncidence
            (fun k ↦ caseStudyFlow (stDem.qPipe k) (stDem.qPump k))
            (fun k ↦ caseStudyDemand ((![1, 9] : Fin 2 → ℝ) k)) by
        dsimp only [wCfgDem]; simp [connIncidence_caseStudyMILP, caseStudyFlow_def]]
      rw [isNodalMassBalance_caseStudy_iff]
      intro k; fin_cases k <;> norm_num [stDem]
    · intro v; fin_cases v
      rw [isTankDynamics_iff]
      refine ⟨by dsimp only [wCfgDem]; simp [wDBase, stDem]; norm_num, fun k hk ↦ ?_⟩
      fin_cases k
      · norm_num at hk
      · dsimp only [wCfgDem]; simp [fixedIncidence_caseStudyMILP_tank_mulVec, stDem]
    · intro k e; fin_cases k <;> fin_cases e
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stDem]; norm_num)
          (by dsimp only [wCfgDem]; simp [wRPipe, stDem, nodeHead_inl, nodeHead_inr])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stDem]; norm_num)
          (by dsimp only [wCfgDem]; simp [wRPipe, stDem, nodeHead_inl])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stDem]; norm_num)
          (by dsimp only [wCfgDem]; simp [wRPipe, stDem, nodeHead_inl, nodeHead_inr]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stDem]; norm_num)
          (by dsimp only [wCfgDem]; simp [wRPipe, stDem, nodeHead_inl]; norm_num)
      · exact caseStudy_pipe1_feasible _ _ _ _ (by dsimp [stDem]; norm_num)
          (by dsimp only [wCfgDem]; simp [wRPipe, stDem, nodeHead_inl, nodeHead_inr]; norm_num)
      · exact caseStudy_pipe1_feasible _ _ _ _ (by dsimp [stDem]; norm_num)
          (by dsimp only [wCfgDem]; simp [wRPipe, stDem, nodeHead_inl]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stDem]; norm_num)
          (by dsimp only [wCfgDem]; simp [wRPipe, stDem, nodeHead_inl, nodeHead_inr])
      · exact caseStudy_pipe1_feasible _ _ _ _ (by dsimp [stDem]; norm_num)
          (by dsimp only [wCfgDem]; simp [wRPipe, stDem, nodeHead_inl]; norm_num)
    · intro k j; fin_cases k <;> fin_cases j
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgDem]; simp [stDem, nodeHead_inl]; norm_num)
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgDem]; simp [stDem, nodeHead_inl]; norm_num)
      · exact caseStudy_vsp_on_facet3 sD (9 / 2) (202.589 - 159.911)
          (by norm_num) (by norm_num [sD]) (by norm_num [sD])
          (by dsimp [sD]; norm_num)
      · exact caseStudy_vsp_on_facet3 sD (9 / 2) (202.589 - 159.911)
          (by norm_num) (by norm_num [sD]) (by norm_num [sD])
          (by dsimp [sD]; norm_num)
    · intro k j; fin_cases k <;> fin_cases j
      · dsimp only [wCfgDem]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stDem, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
      · dsimp only [wCfgDem]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stDem, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
      · dsimp only [wCfgDem]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stDem, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num [pD, sD]
      · dsimp only [wCfgDem]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stDem, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num [pD, sD]
    · intro k v; fin_cases k <;> fin_cases v <;>
        (dsimp only [wCfgDem]; simp [stDem]; norm_num)
    · intro v; fin_cases v; dsimp only [wCfgDem]; simp [stDem]
  obtain ⟨st₂, hst₂, hmin₂⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel wCfgDem 0 ⟨stDem, hstDem_mem⟩
  have hs2 : sInf (wCfgDem.objective '' caseStudyMILPFeasibleWithMinLevel wCfgDem 0) =
      wCfgDem.objective st₂ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, st₂, hst₂, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin₂ hx) (fun w hw ↦ ⟨_, ⟨st₂, hst₂, rfl⟩, hw⟩)
  have hq_sum := sum_pumpedFlow_postInit_eq_of_isFeasible wArea_ne hst₂.1
  have hfilt : (Finset.univ.filter (fun m : Fin 2 ↦ 0 < m.val)) = {1} := by decide
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at hq_sum
  have hq_lb : (9 : ℝ) ≤ st₂.qPump 1 0 + st₂.qPump 1 1 := by
    have hlvl := hst₂.2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq_sum
    nlinarith [wArea_lo]
  have hp1_lb := wActive_lb (dh := fun k _ ↦ st₂.hConn k 1 - st₂.hConn k 0)
    (fun k j ↦ by
      have h := hst₂.1.2.2.2.1 k j
      dsimp only [wCfgDem] at h
      simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
        caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
        caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl] using h)
    (fun k j ↦ by
      have h := hst₂.1.2.2.2.2.1 k j
      dsimp only [wCfgDem] at h
      simpa only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
        caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
        caseStudyMILPConfig_s0] using h)
  have hp0_lb := wPump_nonneg_0
    (fun k j ↦ by
      have h := hst₂.1.2.2.2.2.1 k j
      dsimp only [wCfgDem] at h
      simpa only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
        caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
        caseStudyMILPConfig_s0] using h)
  have hobj2_lb : (5 : ℝ) < wCfgDem.objective st₂ := by
    dsimp only [wCfgDem]
    simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply, Fin.sum_univ_two,
      caseStudyMILPConfig_tariff, caseStudyMILPConfig_dt, wTariff,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  linarith [wBase_sInf_lt, hs2]

private lemma wH3 :
    sInf (wCfgBase.objective '' caseStudyMILPFeasibleWithMinLevel wCfgBase 0) <
      sInf (wCfgElev.objective '' caseStudyMILPFeasibleWithMinLevel wCfgElev 0) := by
  let sE : ℝ := 169502 / 170000
  let pE : ℝ := (5 / 2 : ℝ) * 1 + (43 / 4) * sE - 21 / 4
  let stElev : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2) :=
    { qPipe := fun k ↦ if k = 0 then ![0, 0, -1, 1] else ![1, 1, 0, 1]
      qPump := fun k ↦ if k = 0 then ![0, 0] else ![1, 0]
      hConn := fun k ↦ if k = 0 then ![160, 262.498, 262.498, 262.496]
        else ![159.999, 262.501, 262.5, 262.498]
      hTank := fun _ _ ↦ 262.5
      pPump := fun k ↦ if k = 0 then ![0, 0] else ![pE, 0]
      nPump := fun k ↦ if k = 0 then ![0, 0] else ![1, 0]
      sPump := fun k ↦ if k = 0 then ![0, 0] else ![sE, 0]
      wwPipe := fun k e ↦
        if k = 0 then match e with
          | 0 => ![0, 0, 0] | 1 => ![0, 0, 0] | 2 => ![0, -1, 0] | 3 => ![0, 1, 0]
        else match e with
          | 0 => ![0, 1, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 0] | 3 => ![0, 1, 0]
      bbPipe := fun _ _ ↦ ![0, 1, 0]
      aaPump := fun k j ↦ if k = 1 ∧ j = 0 then ![1, 0, 0, 0] else 0
      ssPump := fun k j ↦ if k = 1 ∧ j = 0 then ![sE, 0, 0, 0] else 0
      qqPump := fun k j ↦ if k = 1 ∧ j = 0 then ![1, 0, 0, 0] else 0 }
  have hstElev_mem : stElev ∈ caseStudyMILPFeasibleWithMinLevel wCfgElev 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by norm_num [stElev]⟩
    · rw [show IsNodalMassBalance (connIncidence wCfgElev.fromNode wCfgElev.toNode)
          (fun k ↦ Sum.elim (stElev.qPipe k) (stElev.qPump k)) wCfgElev.demand ↔
          IsNodalMassBalance caseStudyConnIncidence
            (fun k ↦ caseStudyFlow (stElev.qPipe k) (stElev.qPump k))
            (fun k ↦ caseStudyDemand ((![1, 1] : Fin 2 → ℝ) k)) by
        dsimp only [wCfgElev]; simp [connIncidence_caseStudyMILP, caseStudyFlow_def]]
      rw [isNodalMassBalance_caseStudy_iff]
      intro k; fin_cases k <;> norm_num [stElev]
    · intro v; fin_cases v
      rw [isTankDynamics_iff]
      refine ⟨by dsimp only [wCfgElev]; simp [CaseStudyDesign.initHead_apply, wDBase, stElev];
                  norm_num,
        fun k hk ↦ ?_⟩
      fin_cases k
      · norm_num at hk
      · dsimp only [wCfgElev]; simp [fixedIncidence_caseStudyMILP_tank_mulVec, stElev]
    · intro k e; fin_cases k <;> fin_cases e
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stElev]; norm_num)
          (by dsimp only [wCfgElev]; simp [wRPipe, stElev, nodeHead_inl, nodeHead_inr])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stElev]; norm_num)
          (by dsimp only [wCfgElev]; simp [wRPipe, stElev, nodeHead_inl])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stElev]; norm_num)
          (by dsimp only [wCfgElev]; simp [wRPipe, stElev, nodeHead_inl, nodeHead_inr]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stElev]; norm_num)
          (by dsimp only [wCfgElev]; simp [wRPipe, stElev, nodeHead_inl]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stElev]; norm_num)
          (by dsimp only [wCfgElev]; simp [wRPipe, stElev, nodeHead_inl, nodeHead_inr]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stElev]; norm_num)
          (by dsimp only [wCfgElev]; simp [wRPipe, stElev, nodeHead_inl]; norm_num)
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stElev]; norm_num)
          (by dsimp only [wCfgElev]; simp [wRPipe, stElev, nodeHead_inl, nodeHead_inr])
      · exact caseStudy_pipe_mid_feasible _ _ _ _ (by dsimp [stElev]; norm_num)
          (by dsimp only [wCfgElev]; simp [wRPipe, stElev, nodeHead_inl]; norm_num)
    · intro k j; fin_cases k <;> fin_cases j
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgElev]; simp [stElev, nodeHead_inl]; norm_num)
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgElev]; simp [stElev, nodeHead_inl]; norm_num)
      · dsimp only [wCfgElev]
        simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
          caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl]
        have hdh : stElev.hConn ⟨1, by decide⟩ 1 - stElev.hConn ⟨1, by decide⟩ 0 =
            262.501 - 159.999 := by
          simp [stElev]
        rw [hdh]
        exact caseStudy_vsp_on_facet0 sE 1 (262.501 - 159.999)
          (by norm_num) (by norm_num [sE]) (by norm_num [sE]) (by dsimp [sE]; norm_num)
      · exact caseStudy_vsp_off _
          (by dsimp only [wCfgElev]; simp [stElev, nodeHead_inl]; norm_num)
    · intro k j; fin_cases k <;> fin_cases j
      · dsimp only [wCfgElev]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stElev, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
      · dsimp only [wCfgElev]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stElev, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
      · dsimp only [wCfgElev]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stElev, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num [pE, sE]
      · dsimp only [wCfgElev]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, stElev, wHmq, wHms, wHc, isPumpPowerBigU_iff]; norm_num
    · intro k v; fin_cases k <;> fin_cases v <;>
        (dsimp only [wCfgElev]; simp [stElev]; norm_num)
    · intro v; fin_cases v; dsimp only [wCfgElev]; simp [stElev]
  obtain ⟨st₂, hst₂, hmin₂⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel wCfgElev 0 ⟨stElev, hstElev_mem⟩
  have hs2 : sInf (wCfgElev.objective '' caseStudyMILPFeasibleWithMinLevel wCfgElev 0) =
      wCfgElev.objective st₂ :=
    csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, st₂, hst₂, rfl⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmin₂ hx) (fun w hw ↦ ⟨_, ⟨st₂, hst₂, rfl⟩, hw⟩)
  have hmb' := (isNodalMassBalance_caseStudy_iff st₂.qPipe st₂.qPump ![1, 1]).mp
    (by
      have hmb := hst₂.1.1
      dsimp only [wCfgElev] at hmb
      simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
        caseStudyMILPConfig_demand, connIncidence_caseStudyMILP, caseStudyFlow_def] using hmb)
  have hdyn0 := ((isTankDynamics_iff _ _ _ _ _).mp (hst₂.1.2.1 0)).1
  have ht0 : st₂.hTank 0 0 = 262.5 := by
    change st₂.hTank 0 0 = wCfgElev.hTankInit 0 at hdyn0
    simp only [wCfgElev, caseStudyMILPConfig_hTankInit,
      CaseStudyDesign.initHead_apply, wDBase] at hdyn0
    linarith
  have hlvl_le : st₂.hTank 0 0 ≤ st₂.hTank 1 0 := sub_nonneg.mp hst₂.2
  have hq_sum := sum_pumpedFlow_postInit_eq_of_isFeasible
    (design := { wDBase with tankElevation := 260 }) wArea_ne hst₂.1
  have hfilt : (Finset.univ.filter (fun m : Fin 2 ↦ 0 < m.val)) = {1} := by decide
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at hq_sum
  have hq_lb : (1 : ℝ) ≤ st₂.qPump 1 0 + st₂.qPump 1 1 := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq_sum
    have ha_eq : ({ wDBase with tankElevation := 260 } : CaseStudyDesign).tankArea =
        wDBase.tankArea := rfl
    have hlvl' : st₂.hTank ⟨0, wCfgElev.hK⟩ 0 ≤ st₂.hTank ⟨1, by decide⟩ 0 := hlvl_le
    rw [ha_eq] at hq_sum
    nlinarith [wArea_lo, wArea_hi]
  have hdyn1 := ((isTankDynamics_iff _ _ _ _ _).mp (hst₂.1.2.1 0)).2 1 (by decide)
  have hq2_nn : 0 ≤ st₂.qPipe 1 2 := by
    have hq2_eq : st₂.hTank 1 0 = st₂.hTank 0 0 + (1 / wDBase.tankArea) * st₂.qPipe 1 2 := by
      dsimp only [wCfgElev] at hdyn1
      simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
        caseStudyMILPConfig_aTank, fixedIncidence_caseStudyMILP_tank_mulVec,
        CaseStudyDesign.tankArea_apply, wDBase] at hdyn1
      exact hdyn1
    have ha_pos : 0 < wDBase.tankArea := by linarith [wArea_lo]
    nlinarith [one_div_pos.mpr ha_pos]
  obtain ⟨e0, e1, e2, e3⟩ := hmb' 1
  have hq3_nn : 0 ≤ st₂.qPipe 1 3 := by
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e3; linarith
  have hq1_nn : 0 ≤ st₂.qPipe 1 1 := by linarith
  have hq0_nn : 0 ≤ st₂.qPipe 1 0 := by linarith
  have hp0_drop := linPipeHeadloss_nonneg_of_q_nonneg (q1 := 1) (q2 := 10)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num) (by norm_num) hq0_nn
    (by
      have hp := hst₂.1.2.2.1 1 0
      dsimp only [wCfgElev] at hp
      simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
        caseStudyMILPConfig_hRes, caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe,
        caseStudyMILPFromNode_inl_zero, caseStudyMILPToNode_inl_zero, nodeHead_inl,
        nodeHead_inr, Sum.elim_inl, wRPipe, wBpPipe, Matrix.cons_val_zero] using hp)
  have hp1_drop := linPipeHeadloss_nonneg_of_q_nonneg (q1 := 1) (q2 := 10)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num) (by norm_num) hq1_nn
    (by
      have hp := hst₂.1.2.2.1 1 1
      dsimp only [wCfgElev] at hp
      simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
        caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe,
        caseStudyMILPFromNode_inl_one, caseStudyMILPToNode_inl_one, nodeHead_inl,
        wRPipe, wBpPipe, Matrix.cons_val_one, Matrix.cons_val_zero] using hp)
  have hp2_drop := linPipeHeadloss_nonneg_of_q_nonneg (q1 := 1) (q2 := 10)
    (by norm_num : (0 : ℝ) ≤ 1 / 500) (by norm_num) (by norm_num) hq2_nn
    (by
      have hp := hst₂.1.2.2.1 1 2
      dsimp only [wCfgElev] at hp
      simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
        caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe,
        caseStudyMILPFromNode_inl_two, caseStudyMILPToNode_inl_two, nodeHead_inl,
        nodeHead_inr, Sum.elim_inr, wRPipe, wBpPipe, Matrix.cons_val,
        Matrix.cons_val_one, Matrix.cons_val_zero] using hp)
  have hdh_lb : 102 ≤ st₂.hConn 1 1 - st₂.hConn 1 0 := by
    linarith
  have hj_pos : ∃ j₀ : Fin 2, 0 < st₂.qPump 1 j₀ := by
    by_contra hnone; push Not at hnone
    linarith [hnone 0, hnone 1]
  obtain ⟨j₀, hj₀_pos⟩ := hj_pos
  have hvsp_node : ∀ j : Fin 2,
      IsLinearizedVSPStep ulanickiVSPBenchmark 200 (st₂.nPump 1 j) (st₂.sPump 1 j)
        (st₂.qPump 1 j) (st₂.hConn 1 1 - st₂.hConn 1 0)
        (st₂.aaPump 1 j) (st₂.ssPump 1 j) (st₂.qqPump 1 j) := fun j ↦ by
    have hvsp := hst₂.1.2.2.2.1 1 j
    dsimp only [wCfgElev] at hvsp
    simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
      caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl] using hvsp
  have hn_j0 : st₂.nPump 1 j₀ = 1 := by
    have hmem := (exists_isLinearizedVSPStep_iff isWellFormed_ulanickiVSPBenchmark 200
      (st₂.nPump 1 j₀) (st₂.sPump 1 j₀) (st₂.qPump 1 j₀) (st₂.hConn 1 1 - st₂.hConn 1 0)).mp
      ⟨st₂.aaPump 1 j₀, st₂.ssPump 1 j₀, st₂.qqPump 1 j₀, hvsp_node j₀⟩
    rcases hmem with ⟨_, _, hq0, _⟩ | ⟨h1_eq, _⟩
    · linarith
    · exact h1_eq
  have hs_j0 : 19 / 20 ≤ st₂.sPump 1 j₀ := by
    have hvsp' := hvsp_node j₀
    rw [show st₂.nPump 1 j₀ = 1 from hn_j0] at hvsp'
    exact caseStudy_ulanicki_s_ge_of_dh_ge hvsp' hdh_lb
  let jOther : Fin 2 := 1 - j₀
  have hp_j0_eq : st₂.pPump 1 j₀ = 5 / 2 * st₂.qPump 1 j₀ + 43 / 4 * st₂.sPump 1 j₀ - 21 / 4 := by
    have hp := hst₂.1.2.2.2.2.1 1 j₀
    simp only [wCfgElev, caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3,
      caseStudyMILPConfig_a2, caseStudyMILPConfig_a1, caseStudyMILPConfig_a0,
      caseStudyMILPConfig_q0, caseStudyMILPConfig_s0, wHmq, wHms, wHc, hn_j0,
      isPumpPowerBigU_iff, sub_self, zero_mul] at hp
    linarith [hp.2.1, hp.2.2.1]
  have hp_jOther_lb : 5 / 2 * st₂.qPump 1 jOther ≤ st₂.pPump 1 jOther := by
    have hp := hst₂.1.2.2.2.2.1 1 jOther
    have hq_ge : st₂.nPump 1 jOther = 0 → st₂.qPump 1 jOther = 0 := fun hn0 ↦ by
      have h := (exists_isLinearizedVSPStep_iff isWellFormed_ulanickiVSPBenchmark 200
        (st₂.nPump 1 jOther) (st₂.sPump 1 jOther) (st₂.qPump 1 jOther)
        (st₂.hConn 1 1 - st₂.hConn 1 0)).mp
        ⟨st₂.aaPump 1 jOther, st₂.ssPump 1 jOther, st₂.qqPump 1 jOther, hvsp_node jOther⟩
      rcases h with ⟨_, _, hq, _⟩ | ⟨h1, _⟩
      · exact hq
      · linarith
    have hs_ge : st₂.nPump 1 jOther = 1 → 1 / 2 ≤ st₂.sPump 1 jOther := fun hn1 ↦ by
      have h := (exists_isLinearizedVSPStep_iff isWellFormed_ulanickiVSPBenchmark 200
        (st₂.nPump 1 jOther) (st₂.sPump 1 jOther) (st₂.qPump 1 jOther)
        (st₂.hConn 1 1 - st₂.hConn 1 0)).mp
        ⟨st₂.aaPump 1 jOther, st₂.ssPump 1 jOther, st₂.qqPump 1 jOther, hvsp_node jOther⟩
      rcases h with ⟨h0, _⟩ | ⟨_, i, htri, _⟩
      · linarith
      · exact (vspTriDomain_subset_box isWellFormed_ulanickiVSPBenchmark i htri).2.2.1
    dsimp only [wCfgElev] at hp
    exact ulanicki_active_pPump_lower_bound
      (by
        simpa only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0] using hp)
      hq_ge hs_ge
  have hp_sum_lb : (597 : ℝ) / 80 ≤ st₂.pPump 1 0 + st₂.pPump 1 1 := by
    have hpair : st₂.pPump 1 0 + st₂.pPump 1 1 = st₂.pPump 1 j₀ + st₂.pPump 1 jOther := by
      fin_cases j₀ <;> simp [jOther, add_comm]
    have hqpair : st₂.qPump 1 0 + st₂.qPump 1 1 = st₂.qPump 1 j₀ + st₂.qPump 1 jOther := by
      fin_cases j₀ <;> simp [jOther, add_comm]
    linarith
  have hp0_lb := wPump_nonneg_0
    (fun k j ↦ by
      have h := hst₂.1.2.2.2.2.1 k j
      dsimp only [wCfgElev] at h
      simpa only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
        caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
        caseStudyMILPConfig_s0] using h)
  have hobj2_lb : (5 : ℝ) < wCfgElev.objective st₂ := by
    dsimp only [wCfgElev]
    simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply, Fin.sum_univ_two,
      caseStudyMILPConfig_tariff, caseStudyMILPConfig_dt, wTariff,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  linarith [wBase_sInf_lt, hs2]

/-- **Unconditional concrete Section 3 coupled MILP benchmark witness.** Instantiates
`caseStudyMILPConfig` on the one-reservoir, one-tank, two-parallel-VSP, four-pipe network with
`ulanickiVSPBenchmark` (`sMin = 1/2`, `sMax = 6/5`, `qMax = 12`), strictly positive pipe
resistances `![1/1000, 1/1000, 1/500, 1/500]`, reservoir head `160` m, and cylindrical tank
diameter `4` m (`aTank = 4 π`), verifying unconditionally on the full coupled
`WaterNetworkMILPConfig` that the baseline feasible set is nonempty with minimum cost at least
`5 / 2` (so all compared feasible sets are nonempty with strictly positive minimum costs), and:
1. raising the required terminal level gain `Δx = 0 < 1 / 2` strictly increases the global minimum
   MILP cost;
2. raising the demand profile `![1, 1] < ![1, 9]` strictly increases the global minimum MILP cost;
3. raising tank base elevation `z = 200 < 260` strictly increases the global minimum MILP cost. -/
theorem caseStudyMILP_section3_witness :
    let dBase : CaseStudyDesign :=
      { tankElevation := 200, initLevel := 5 / 2, endLevel := 5 / 2,
        avgDemand := 1, tankDiameter := 4 }
    let rPipe : Fin 4 → ℝ := ![1 / 1000, 1 / 1000, 1 / 500, 1 / 500]
    let bpPipe : Fin 4 → PipeBreakpoints := fun _ ↦ { q1 := 1, q2 := 10 }
    let tariff : Fin 2 → ℝ := ![1, 1]
    let cfgBase := caseStudyMILPConfig (by decide : 0 < 2) dBase 160 rPipe bpPipe
      ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2) (fun _ ↦ 190) (fun _ ↦ 280) 10
      ![1, 1] tariff 1
    let cfgDem := caseStudyMILPConfig (by decide : 0 < 2) dBase 160 rPipe bpPipe
      ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2) (fun _ ↦ 190) (fun _ ↦ 280) 10
      ![1, 9] tariff 1
    let cfgElev := caseStudyMILPConfig (by decide : 0 < 2) { dBase with tankElevation := 260 }
      160 rPipe bpPipe ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
      (fun _ ↦ 250) (fun _ ↦ 340) 10 ![1, 1] tariff 1
    (caseStudyMILPFeasibleWithMinLevel cfgBase 0).Nonempty ∧
      (5 / 2 : ℝ) ≤ sInf (cfgBase.objective '' caseStudyMILPFeasibleWithMinLevel cfgBase 0) ∧
      sInf (cfgBase.objective '' caseStudyMILPFeasibleWithMinLevel cfgBase 0) <
        sInf (cfgBase.objective '' caseStudyMILPFeasibleWithMinLevel cfgBase (1 / 2)) ∧
      sInf (cfgBase.objective '' caseStudyMILPFeasibleWithMinLevel cfgBase 0) <
        sInf (cfgDem.objective '' caseStudyMILPFeasibleWithMinLevel cfgDem 0) ∧
      sInf (cfgBase.objective '' caseStudyMILPFeasibleWithMinLevel cfgBase 0) <
        sInf (cfgElev.objective '' caseStudyMILPFeasibleWithMinLevel cfgElev 0) :=
  ⟨wBase_bounds.1, wBase_bounds.2.1, wH1, wH2, wH3⟩

end ConcreteMILPWitness

section NonVacuity

private noncomputable def nv2Design : CaseStudyDesign :=
  { tankElevation := 260, initLevel := 0, endLevel := 0, avgDemand := 1, tankDiameter := 4 }

private noncomputable def nv2RPipe : Fin 4 → ℝ := ![1 / 1000, 1 / 1000, 1 / 500, 1 / 500]
private def nv2BpPipe : Fin 4 → PipeBreakpoints := fun _ ↦ { q1 := 5, q2 := 10 }
private def nv2Tariff : Fin 2 → ℝ := ![1, 1]

private lemma nv2Area_eq : nv2Design.tankArea = 4 * Real.pi := by
  rw [CaseStudyDesign.tankArea_apply, cylindricalTankArea_def]; dsimp [nv2Design]; ring

private lemma nv2Area_pos : 0 < nv2Design.tankArea := by rw [nv2Area_eq]; positivity

private lemma nv2Area_lo : 12 < nv2Design.tankArea := by
  rw [nv2Area_eq]; linarith [Real.pi_gt_three]

private lemma nv2Mem_tri0 {q s : ℝ} (hq0 : 0 ≤ q) (_hq5 : q ≤ 5)
    (hs1 : 1 / 2 + q / 10 ≤ s) (hs2 : s ≤ 6 / 5 - q / 25) :
    ![q, s] ∈ convexHull ℝ
      {vspNomProj ulanickiVSPBenchmark, vspBoundaryProj ulanickiVSPBenchmark 0,
        vspBoundaryProj ulanickiVSPBenchmark (nextSeg 0)} := by
  obtain ⟨hv_nom, hv0_pt, hv1_pt, _, _⟩ := ulanickiVSPBenchmark_vertices
  rw [nextSeg_zero, hv_nom, hv0_pt, hv1_pt]
  let w₀ : ℝ := q / 5
  let w₁ : ℝ := (10 / 7) * (6 / 5 - q / 25 - s)
  let w₂ : ℝ := (10 / 7) * (s - 1 / 2 - q / 10)
  refine mem_convexHull_of_exists_fintype ![w₀, w₁, w₂] ![![5, 1], ![0, 1 / 2], ![0, 6 / 5]]
    (fun r ↦ by fin_cases r <;> dsimp [w₀, w₁, w₂] <;> linarith)
    (by rw [Fin.sum_univ_three]; dsimp [w₀, w₁, w₂]; ring)
    (fun r ↦ by fin_cases r <;> simp) ?_
  rw [Fin.sum_univ_three]; ext c; fin_cases c
  · dsimp; simp [w₀, w₁, w₂]
  · dsimp; simp [w₀, w₁, w₂]; ring

private lemma nv2Pipe_mid_unique {r q ho hd : ℝ} {ww bb : Fin 3 → ℝ}
    (hstep : IsLinearizedPipeStep r 5 10 q ho hd ww bb) (_hq1 : -5 < q) (_hq2 : q < 5) :
    bb 1 = 1 ∧ ww 1 = q ∧ ho - hd = 5 * r * q := by
  rw [isLinearizedPipeStep_iff] at hstep
  obtain ⟨hbin, hbox, hsumw, hsumb, hdh⟩ := hstep
  have h1 := hbin 0; have h2 := hbin 1; have h3 := hbin 2
  have hb0 := hbox 0; have hb1 := hbox 1; have hb2 := hbox 2
  simp only [pipeSegLower_zero, pipeSegLower_one, pipeSegLower_two, pipeSegUpper_zero,
    pipeSegUpper_one, pipeSegUpper_two] at hb0 hb1 hb2
  simp only [Fin.sum_univ_three] at hsumw hsumb hdh
  have hbb1 : bb 1 = 1 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> linarith
  have hbb0 : bb 0 = 0 := by rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> linarith
  have hbb2 : bb 2 = 0 := by rcases h3 with h3 | h3 <;> linarith
  refine ⟨hbb1, by linarith, ?_⟩
  rw [hbb0, hbb1, hbb2, show ww 0 = 0 by linarith, show ww 2 = 0 by linarith,
    show ww 1 = q by linarith, pipeSegSlope_one r (by norm_num : (0 : ℝ) < 5) 10,
    pipeSegIntercept_one r 5 10] at hdh
  linarith

private lemma nv2Active_vsp_facet0 {s q : ℝ} {aa ss qq : Fin 4 → ℝ}
    (hvsp : IsLinearizedVSPStep ulanickiVSPBenchmark 200 1 s q (10002 / 100) aa ss qq)
    (_hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    aa 0 = 1 ∧ s = (16002 / 100 + 7 * q) / 170 := by
  obtain ⟨hv_nom, hv0, hv1, hv2, hv3⟩ := ulanickiVSPBenchmark_vertices
  obtain ⟨_, hcs, hcq, hcc⟩ := ulanickiVSPBenchmark_plane_coeffs
  obtain ⟨hbox, hbigm, hdom⟩ := (isLinearizedVSPStep_iff).mp hvsp
  obtain ⟨_, haabin, hsums, hsumq, hsumaa, hboxs, hboxq⟩ := (isVSPSegmentBox_iff).mp hbox
  rw [isVSPHeadBigM_iff] at hbigm
  rw [isHomogenizedVSPDomain_iff] at hdom
  have ⟨j, hj⟩ : ∃ j : Fin 4, aa j = 1 := by
    by_contra hnone; push Not at hnone
    have hz : ∀ j : Fin 4, aa j = 0 := fun j ↦ (haabin j).eq_zero_of_ne_one (hnone j)
    linarith [Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ hz j]
  have hoth : ∀ l ≠ j, aa l = 0 := fun l hl ↦ (haabin l).eq_zero_of_ne_one fun h ↦ by
    linarith [Finset.add_le_sum (f := aa) (fun m _ ↦ (haabin m).nonneg)
      (Finset.mem_univ j) (Finset.mem_univ l) hl.symm]
  have hss0 : ∀ l ≠ j, ss l = 0 := fun l hl ↦ by
    have hb := hboxs l; rw [hoth l hl, zero_mul] at hb; linarith [hb.1, hb.2]
  have hqq0 : ∀ l ≠ j, qq l = 0 := fun l hl ↦ by
    have hb := hboxq l; rw [hoth l hl, zero_mul] at hb; linarith [hb.1, hb.2]
  have hss_j : ss j = s := by
    linarith [Finset.sum_eq_single j (fun l _ ↦ hss0 l) (fun h ↦ absurd (Finset.mem_univ j) h)]
  have hqq_j : qq j = q := by
    linarith [Finset.sum_eq_single j (fun l _ ↦ hqq0 l) (fun h ↦ absurd (Finset.mem_univ j) h)]
  have htri : ![q, s] ∈ convexHull ℝ
      {vspNomProj ulanickiVSPBenchmark, vspBoundaryProj ulanickiVSPBenchmark j,
        vspBoundaryProj ulanickiVSPBenchmark (nextSeg j)} := by
    rw [← vspTriDomainMat_mulVec_add_offset_le_zero_iff isWellFormed_ulanickiVSPBenchmark j]
    intro r; have hr := hdom j r; rwa [hj, hss_j, hqq_j, one_mul] at hr
  have hzsum : ∑ l : Fin 4, (vspPlaneSpeedCoeff ulanickiVSPBenchmark l * ss l +
      vspPlaneFlowCoeff ulanickiVSPBenchmark l * qq l +
      vspPlaneInterceptCoeff ulanickiVSPBenchmark l * aa l) =
    vspPlaneSpeedCoeff ulanickiVSPBenchmark j * s +
      vspPlaneFlowCoeff ulanickiVSPBenchmark j * q +
      vspPlaneInterceptCoeff ulanickiVSPBenchmark j := by
    rw [Finset.sum_eq_single j]
    · rw [hj, hss_j, hqq_j]; ring
    · intro l _ hl; rw [hoth l hl, hss0 l hl, hqq0 l hl]; ring
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hzsum] at hbigm
  have hdh : 10002 / 100 = vspPlaneSpeedCoeff ulanickiVSPBenchmark j * s +
      vspPlaneFlowCoeff ulanickiVSPBenchmark j * q +
      vspPlaneInterceptCoeff ulanickiVSPBenchmark j := by linarith [hbigm.1, hbigm.2]
  rw [hcs j, hcq j, hcc j] at hdh
  fin_cases j <;> dsimp at htri hdh
  · exact ⟨hj, by linarith⟩
  · rw [hv_nom, hv1, hv2] at htri
    have := linear_ge_of_mem_convexHull_three (a := 0) (b := 1) (c := 1) htri
      (by norm_num) (by norm_num) (by norm_num)
    simp at this; linarith
  · rw [hv_nom, hv2, hv3] at htri
    have := linear_ge_of_mem_convexHull_three (a := 1) (b := 0) (c := 5) htri
      (by norm_num) (by norm_num) (by norm_num)
    simp at this; linarith
  · rw [hv_nom, hv3, hv0] at htri
    have := linear_ge_of_mem_convexHull_three (a := 1 / 10) (b := -1) (c := -1 / 2) htri
      (by norm_num) (by norm_num) (by norm_num)
    simp at this; linarith

private noncomputable def nv2State2 : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2) where
  qPipe := ![0, ![2, 2, 0, 2]]
  qPump := ![0, ![2, 0]]
  hConn := ![![160, 260, 260, 260], ![160 - 1 / 100, 260 + 1 / 100, 260, 260 - 2 / 100]]
  hTank := fun _ _ ↦ 260
  pPump := ![0, ![(5 / 2) * 2 + (43 / 4) * ((16002 / 100 + 14) / 170) - 21 / 4, 0]]
  nPump := ![0, ![1, 0]]
  sPump := ![0, ![(16002 / 100 + 14) / 170, 0]]
  wwPipe := ![fun _ ↦ 0, ![![0, 2, 0], ![0, 2, 0], ![0, 0, 0], ![0, 2, 0]]]
  bbPipe := fun _ _ ↦ ![0, 1, 0]
  aaPump := ![0, ![![1, 0, 0, 0], 0]]
  ssPump := ![0, ![![(16002 / 100 + 14) / 170, 0, 0, 0], 0]]
  qqPump := ![0, ![![2, 0, 0, 0], 0]]

private lemma nv2State2_feasible (xMin : Fin 2 → ℝ) (hxMin : ∀ k, xMin k ≤ 0) :
    nv2State2 ∈ caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by decide : 0 < 2) nv2Design 160 nv2RPipe nv2BpPipe
        ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
        (fun k ↦ 260 + xMin k) (fun _ ↦ 260) 0 ![0, 2] nv2Tariff 1) 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change IsNodalMassBalance (connIncidence caseStudyMILPFromNode caseStudyMILPToNode)
      (fun k ↦ caseStudyFlow (nv2State2.qPipe k) (nv2State2.qPump k))
      (fun k ↦ caseStudyDemand ((![0, 2] : Fin 2 → ℝ) k))
    rw [connIncidence_caseStudyMILP, isNodalMassBalance_caseStudy_iff]
    intro k; fin_cases k <;> norm_num [nv2State2]
  · intro v; have hv0 : v = 0 := Subsingleton.elim v 0; subst hv0
    rw [isTankDynamics_iff]
    refine ⟨by norm_num [nv2State2, nv2Design, CaseStudyDesign.initHead_apply], fun k hk ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [nv2State2, caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      fixedIncidence_caseStudyMILP_tank_mulVec, caseStudyMILPConfig_aTank]; norm_num
  · intro k e
    have hs1 : ∀ r : ℝ, pipeSegSlope r 5 10 1 = r * 5 := fun r ↦ pipeSegSlope_one r (by norm_num) 10
    have hi1 : ∀ r : ℝ, pipeSegIntercept r 5 10 1 = 0 := fun r ↦ pipeSegIntercept_one r 5 10
    simp only [caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe,
      caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode, caseStudyMILPConfig_hRes,
      nv2RPipe, nv2BpPipe, isLinearizedPipeStep_iff]
    fin_cases k <;> fin_cases e <;>
    · dsimp only [nv2State2]
      refine ⟨fun i ↦ by fin_cases i <;> simp [Optimization.IsBinary],
        fun i ↦ by fin_cases i <;> norm_num [pipeSegLower_zero, pipeSegLower_one, pipeSegLower_two,
          pipeSegUpper_zero, pipeSegUpper_one, pipeSegUpper_two],
        by solve | simp | simp [Fin.sum_univ_three],
        by simp [Fin.sum_univ_three], ?_⟩
      solve
      | simp [Fin.sum_univ_three, hi1]
      | (simp [Fin.sum_univ_three, hs1, hi1]; norm_num)
  · intro k j
    simp only [caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
      caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode, caseStudyMILPConfig_hRes,
      caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl]
    fin_cases k <;> fin_cases j
    · convert caseStudy_vsp_off 100 (by norm_num) using 2 <;> norm_num [nv2State2]
    · convert caseStudy_vsp_off 100 (by norm_num) using 2 <;> norm_num [nv2State2]
    · convert caseStudy_vsp_on_facet0 ((16002 / 100 + 14) / 170) 2 (10002 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2 <;> norm_num [nv2State2]
    · convert caseStudy_vsp_off (10002 / 100) (by norm_num) using 2 <;> norm_num [nv2State2]
  · intro k j
    simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
      caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
      caseStudyMILPConfig_s0]
    rw [isPumpPowerBigU_iff, wHmq, wHms, wHc]
    fin_cases k <;> fin_cases j <;>
    · dsimp only [nv2State2]
      first
      | exact ⟨Or.inl rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | exact ⟨Or.inr rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro k v; fin_cases v; simp [nv2State2]; linarith [hxMin k]
  · intro v; fin_cases v; norm_num [nv2State2]
  · norm_num [nv2State2]

private lemma nv2Step1_forced {xMin : Fin 2 → ℝ}
    {st₂ : WaterNetworkMILPState 2 (Fin 4) (Fin 1) (Fin 4) (Fin 2)}
    (hst₂ : st₂ ∈ caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by decide : 0 < 2) nv2Design 160 nv2RPipe nv2BpPipe
        ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
        (fun k ↦ 260 + xMin k) (fun _ ↦ 260) 0 ![0, 2] nv2Tariff 1) 0) :
    st₂.hTank 1 0 = 260 ∧
    st₂.qPipe 1 0 = 2 ∧ st₂.qPipe 1 1 = 2 ∧ st₂.qPipe 1 2 = 0 ∧ st₂.qPipe 1 3 = 2 ∧
    (∀ j : Fin 2, 0 ≤ st₂.qPump 1 j ∧ st₂.qPump 1 j ≤ 2) ∧
    (∀ e : Fin 4, st₂.bbPipe 1 e 1 = 1 ∧ st₂.wwPipe 1 e 1 = st₂.qPipe 1 e) ∧
    st₂.hConn 1 0 = 15999 / 100 ∧ st₂.hConn 1 1 = 26001 / 100 ∧
    (∃ j₀ : Fin 2, st₂.nPump 1 j₀ = 1 ∧ 1 ≤ st₂.qPump 1 j₀) ∧
    (∀ j : Fin 2, st₂.nPump 1 j = 1 →
      st₂.aaPump 1 j 0 = 1 ∧ st₂.sPump 1 j = (16002 / 100 + 7 * st₂.qPump 1 j) / 170 ∧
      st₂.pPump 1 j = (5 / 2) * st₂.qPump 1 j + (43 / 4) * st₂.sPump 1 j - 21 / 4) := by
  obtain ⟨⟨hmb, hdyn, hpipe, hvsp, hpow, htb, _⟩, hml⟩ := hst₂
  have hdyn0 := (isTankDynamics_iff _ _ _ _ _).mp (hdyn 0)
  have hT0 : st₂.hTank 0 0 = 260 := by
    have h0 := hdyn0.1; change st₂.hTank 0 0 = _ at h0
    simp only [caseStudyMILPConfig_hTankInit, nv2Design, CaseStudyDesign.initHead_apply] at h0
    linarith
  have hT1 : st₂.hTank 1 0 = 260 := le_antisymm (htb 1 0).2 (by simp at hml; linarith)
  have hq2 : st₂.qPipe 1 2 = 0 := by
    have h1 := hdyn0.2 1 (by decide)
    simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      fixedIncidence_caseStudyMILP_tank_mulVec, caseStudyMILPConfig_aTank] at h1
    rw [show (⟨(1 : Fin 2).val - 1, by omega⟩ : Fin 2) = 0 from rfl, hT1, hT0] at h1
    exact (mul_eq_zero.mp (by linarith : (1 / nv2Design.tankArea) * st₂.qPipe 1 2 = 0)).resolve_left
      (one_div_ne_zero nv2Area_pos.ne')
  change IsNodalMassBalance (connIncidence caseStudyMILPFromNode caseStudyMILPToNode)
    (fun k ↦ caseStudyFlow (st₂.qPipe k) (st₂.qPump k))
    (fun k ↦ caseStudyDemand ((![0, 2] : Fin 2 → ℝ) k)) at hmb
  rw [connIncidence_caseStudyMILP, isNodalMassBalance_caseStudy_iff] at hmb
  obtain ⟨hq0, hq1, hq123, hq3⟩ := hmb 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq3
  have hqtot : st₂.qPump 1 0 + st₂.qPump 1 1 = 2 := by linarith
  have hqnn : ∀ j : Fin 2, 0 ≤ st₂.qPump 1 j := fun j ↦ by
    obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 1 j)
    obtain ⟨_, _, _, hsumq, _, _, hboxq⟩ := (isVSPSegmentBox_iff).mp hbox
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hboxq i).1]
  have hqb : ∀ j : Fin 2, 0 ≤ st₂.qPump 1 j ∧ st₂.qPump 1 j ≤ 2 := fun j ↦ by
    have h0 := hqnn 0; have h1 := hqnn 1
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hp0 := nv2Pipe_mid_unique (hpipe 1 0) (by linarith) (by linarith)
  have hp1 := nv2Pipe_mid_unique (hpipe 1 1) (by linarith) (by linarith)
  have hp2 := nv2Pipe_mid_unique (hpipe 1 2) (by linarith) (by linarith)
  have hp3 := nv2Pipe_mid_unique (hpipe 1 3) (by linarith) (by linarith)
  simp only [caseStudyMILPConfig_rPipe, caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
    caseStudyMILPConfig_hRes, caseStudyMILPFromNode_inl_zero, caseStudyMILPFromNode_inl_one,
    caseStudyMILPFromNode_inl_two, caseStudyMILPFromNode_inl_three, caseStudyMILPToNode_inl_zero,
    caseStudyMILPToNode_inl_one, caseStudyMILPToNode_inl_two, caseStudyMILPToNode_inl_three,
    nv2RPipe, nodeHead_inl, nodeHead_inr, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hp0 hp1 hp2 hp3
  rw [hq2, mul_zero] at hp2
  have hC0 : st₂.hConn 1 0 = 15999 / 100 := by linarith [hp0.2.2]
  have hC2 : st₂.hConn 1 2 = 260 := by linarith [hp2.2.2]
  have hC1 : st₂.hConn 1 1 = 26001 / 100 := by linarith [hp1.2.2]
  have hex_act : ∃ j₀ : Fin 2, st₂.nPump 1 j₀ = 1 ∧ 1 ≤ st₂.qPump 1 j₀ := by
    have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, 1 ≤ st₂.qPump 1 j₀ := by
      by_contra hall; push Not at hall; linarith [hall 0, hall 1]
    refine ⟨j₀, ?_, hj₀⟩
    obtain ⟨hbox, _, _⟩ := (isLinearizedVSPStep_iff).mp (hvsp 1 j₀)
    obtain ⟨hnbin, haabin, _, hsumq, hsumaa, _, hboxq⟩ := (isVSPSegmentBox_iff).mp hbox
    rcases hnbin with hn0 | hn1
    · exfalso
      have ha0 : ∀ i : Fin 4, st₂.aaPump 1 j₀ i = 0 := fun i ↦ by
        rcases haabin i with h | h; · exact h
        exfalso; have := Finset.single_le_sum (f := st₂.aaPump 1 j₀) (fun k _ ↦ (haabin k).nonneg)
          (Finset.mem_univ i); linarith
      have hzq : ∀ i : Fin 4, st₂.qqPump 1 j₀ i = 0 := fun i ↦ by
        have hb := hboxq i; rw [ha0 i] at hb; linarith
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hzq i]
    · exact hn1
  refine ⟨hT1, by linarith, by linarith, hq2, hq3, hqb, ?_, hC0, hC1, hex_act, ?_⟩
  · intro e; fin_cases e <;> [exact ⟨hp0.1, hp0.2.1⟩; exact ⟨hp1.1, hp1.2.1⟩;
      exact ⟨hp2.1, hp2.2.1.trans hq2.symm⟩; exact ⟨hp3.1, hp3.2.1⟩]
  · intro j hnj
    have hvj := hvsp 1 j
    simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
      caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl, hnj, hC1, hC0] at hvj
    rw [show (26001 / 100 : ℝ) - 15999 / 100 = 10002 / 100 by norm_num] at hvj
    obtain ⟨haa0, hs⟩ := nv2Active_vsp_facet0 hvj (hqb j).1 (hqb j).2
    have hpj := hpow 1 j
    simp only [caseStudyMILPConfig_a3, caseStudyMILPConfig_a2, caseStudyMILPConfig_a1,
      caseStudyMILPConfig_a0, caseStudyMILPConfig_q0, caseStudyMILPConfig_s0] at hpj
    rw [hnj, isPumpPowerBigU_one_iff, wHmq, wHms, wHc] at hpj
    exact ⟨haa0, hs, by linarith [hpj.1]⟩

/-- Joint non-vacuity witness invoking `sInf_caseStudyMILP_cost_lt_of_demand_lt` on the coupled
Section 3 case-study VSP MILP. -/
example :
    let cfg₁ := caseStudyMILPConfig (by decide : 0 < 2) nv2Design 160 nv2RPipe nv2BpPipe
      ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
      (fun _ ↦ 260) (fun _ ↦ 260) 0 ![0, 1] nv2Tariff 1
    let cfg₂ := caseStudyMILPConfig (by decide : 0 < 2) nv2Design 160 nv2RPipe nv2BpPipe
      ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
      (fun _ ↦ 260) (fun _ ↦ 260) 0 ![0, 2] nv2Tariff 1
    sInf (cfg₁.objective '' caseStudyMILPFeasibleWithMinLevel cfg₁ 0) <
      sInf (cfg₂.objective '' caseStudyMILPFeasibleWithMinLevel cfg₂ 0) := by
  have hne₂ : (caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by decide : 0 < 2) nv2Design 160 nv2RPipe nv2BpPipe
        ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
        (fun _ ↦ 260) (fun _ ↦ 260) 0 ![0, 2] nv2Tariff 1) 0).Nonempty :=
    ⟨nv2State2, by simpa using nv2State2_feasible (fun _ ↦ 0) (fun _ ↦ le_rfl)⟩
  have ⟨_, hcs, hcq, _⟩ := ulanickiVSPBenchmark_plane_coeffs
  refine sInf_caseStudyMILP_cost_lt_of_demand_lt (by decide : 0 < 2) (k₀ := 1)
    (by norm_num) (fun k hk ↦ by fin_cases k <;> simp at hk ⊢)
    (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [nv2Tariff])
    (fun e ↦ by fin_cases e <;> norm_num [nv2RPipe]) (fun e ↦ by norm_num [nv2BpPipe])
    (by rw [wHmq]; norm_num) (by rw [wHms]; norm_num) isWellFormed_ulanickiVSPBenchmark hne₂ ?_
  intro st₂ hst₂ _
  obtain ⟨_, hqp0, hqp1, _, hqp3, hqbound, hbbww, hC0, hC1, ⟨j₀, hnj₀, hq0_ge⟩, hact⟩ :=
    nv2Step1_forced (xMin := fun _ ↦ 0) (by simpa using hst₂)
  obtain ⟨haa0, hs0, hp0⟩ := hact j₀ hnj₀
  refine ⟨j₀, 1, 1, 1, 0, ?_⟩
  have hm0 : pipeSegSlope (nv2RPipe 0) (nv2BpPipe 0).q1 (nv2BpPipe 0).q2 1 = 1 / 200 := by
    simp only [nv2BpPipe, nv2RPipe]; rw [pipeSegSlope_one _ (by norm_num) 10]; norm_num
  have hm1 : pipeSegSlope (nv2RPipe 1) (nv2BpPipe 1).q1 (nv2BpPipe 1).q2 1 = 1 / 200 := hm0
  have hq0_le : st₂.qPump 1 j₀ ≤ 2 := (hqbound j₀).2
  dsimp only [Matrix.cons_val_one]
  rw [hm0, hm1, hcs 0, hcq 0, wHmq, wHms, (hbbww 0).2, (hbbww 1).2, (hbbww 3).2,
    hqp0, hqp1, hqp3, hC0, hC1]
  simp only [Matrix.cons_val_zero, Fin.isValue]
  refine ⟨(hbbww 0).1, by norm_num [nv2BpPipe, pipeSegLower_one],
    by norm_num [nv2BpPipe, pipeSegUpper_one], (hbbww 1).1,
    by norm_num [nv2BpPipe, pipeSegLower_one], by norm_num [nv2BpPipe, pipeSegUpper_one],
    (hbbww 3).1, by norm_num [nv2BpPipe, pipeSegLower_one],
    by norm_num [nv2BpPipe, pipeSegUpper_one], hnj₀, haa0, by norm_num, by norm_num,
    nv2Mem_tri0 (by linarith) (by linarith) (by linarith) (by linarith), by linarith,
    fun _ ↦ by norm_num, fun hnOther ↦ ?_⟩
  obtain ⟨haa1, hs1, hp1⟩ := hact (1 - j₀) hnOther
  have ⟨hq1_ge, hq1_le⟩ := hqbound (1 - j₀)
  refine ⟨0, ?_⟩; rw [hcs 0]; simp only [Matrix.cons_val_zero]
  exact ⟨haa1, by norm_num, nv2Mem_tri0 hq1_ge (by linarith) (by linarith) (by linarith),
    by linarith, by linarith⟩

/-- Joint non-vacuity witness invoking `sInf_caseStudyMILP_cost_lt_of_levelDiff_lt` on the coupled
Section 3 case-study VSP MILP. -/
example :
    let cfg := caseStudyMILPConfig (by decide : 0 < 2) nv2Design 160 nv2RPipe nv2BpPipe
      ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
      (fun k ↦ 260 + ![(0 : ℝ), -1 / 4] k) (fun _ ↦ 260) 0 ![0, 2] nv2Tariff 1
    sInf (cfg.objective '' caseStudyMILPFeasibleWithMinLevel cfg (-1 / 4)) <
      sInf (cfg.objective '' caseStudyMILPFeasibleWithMinLevel cfg 0) := by
  have hne₂ : (caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by decide : 0 < 2) nv2Design 160 nv2RPipe nv2BpPipe
        ulanickiVSPBenchmark 200 500 0 0 10 1 1 (1 / 2)
        (fun k ↦ 260 + ![(0 : ℝ), -1 / 4] k) (fun _ ↦ 260) 0 ![0, 2] nv2Tariff 1) 0).Nonempty :=
    ⟨nv2State2, nv2State2_feasible ![(0 : ℝ), -1 / 4] (fun k ↦ by fin_cases k <;> norm_num)⟩
  have ⟨_, hcs, hcq, _⟩ := ulanickiVSPBenchmark_plane_coeffs
  refine sInf_caseStudyMILP_cost_lt_of_levelDiff_lt (by decide : 2 ≤ 2)
    (by norm_num) (fun k ↦ by fin_cases k <;> norm_num [nv2Tariff]) nv2Area_pos
    (fun e ↦ by fin_cases e <;> norm_num [nv2RPipe]) (fun e ↦ by norm_num [nv2BpPipe])
    (by rw [wHmq]; norm_num) (by rw [wHms]; norm_num) isWellFormed_ulanickiVSPBenchmark hne₂ ?_
  intro st₂ hst₂ _
  obtain ⟨hT1, hqp0, hqp1, hqp2, _, hqbound, hbbww, hC0, hC1, ⟨j₀, hnj₀, hq0_ge⟩, hact⟩ :=
    nv2Step1_forced (xMin := ![(0 : ℝ), -1 / 4]) hst₂
  obtain ⟨haa0, hs0, hp0⟩ := hact j₀ hnj₀
  refine ⟨j₀, 1, by norm_num, 1, 1, 1, 0, ?_⟩
  have hm0 : pipeSegSlope (nv2RPipe 0) (nv2BpPipe 0).q1 (nv2BpPipe 0).q2 1 = 1 / 200 := by
    simp only [nv2BpPipe, nv2RPipe]; rw [pipeSegSlope_one _ (by norm_num) 10]; norm_num
  have hm1 : pipeSegSlope (nv2RPipe 1) (nv2BpPipe 1).q1 (nv2BpPipe 1).q2 1 = 1 / 200 := hm0
  have hm2 : pipeSegSlope (nv2RPipe 2) (nv2BpPipe 2).q1 (nv2BpPipe 2).q2 1 = 1 / 100 := by
    simp only [nv2BpPipe, nv2RPipe]; rw [pipeSegSlope_one _ (by norm_num) 10]; norm_num
  have hΔh_pos : 0 < 1 / nv2Design.tankArea := div_pos zero_lt_one nv2Area_pos
  have hΔh_lt : 1 / nv2Design.tankArea < 1 / 12 := by
    rw [div_lt_div_iff₀ nv2Area_pos (by norm_num : (0 : ℝ) < 12)]; linarith [nv2Area_lo]
  have hq0_le : st₂.qPump 1 j₀ ≤ 2 := (hqbound j₀).2
  have h1_eq : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
  dsimp only; change (1 : ℝ) ≤ nv2Design.tankArea * (0 - -1 / 4) ∧ _
  simp only [h1_eq, hm0, hm1, hm2, hcs 0, hcq 0, wHmq, wHms, (hbbww 0).2, (hbbww 1).2,
    (hbbww 2).2, hqp0, hqp1, hqp2, hT1, hC0, hC1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  refine ⟨by linarith [nv2Area_lo], by linarith, by linarith, (hbbww 0).1,
    by norm_num [nv2BpPipe, pipeSegLower_one], by norm_num [nv2BpPipe, pipeSegUpper_one],
    (hbbww 1).1, by norm_num [nv2BpPipe, pipeSegLower_one],
    by norm_num [nv2BpPipe, pipeSegUpper_one], (hbbww 2).1,
    by norm_num [nv2BpPipe, pipeSegLower_one], by norm_num [nv2BpPipe, pipeSegUpper_one],
    hnj₀, haa0, by norm_num, by linarith,
    nv2Mem_tri0 (by linarith) (by linarith) (by linarith) (by linarith), by linarith,
    fun _ ↦ by rw [abs_le]; constructor <;> linarith, fun hnOther ↦ ?_⟩
  obtain ⟨haa1, hs1, hp1⟩ := hact (1 - j₀) hnOther
  have ⟨hq1_ge, hq1_le⟩ := hqbound (1 - j₀)
  refine ⟨0, ?_⟩; rw [hcs 0]; simp only [Matrix.cons_val_zero]
  exact ⟨haa1, by norm_num, nv2Mem_tri0 hq1_ge (by linarith) (by linarith) (by linarith),
    by linarith, by linarith⟩

end NonVacuity

end Papers.arxiv_2309_04715
