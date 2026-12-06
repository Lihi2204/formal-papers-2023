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

/-!
# Strict Level-Difference and Demand Cost Monotonicity on the Coupled VSP MILP

This module formalizes the remaining two strict comparative-statics cost-monotonicity theorems from
Section 3 (`milp_scheduling_manuscript.tex:705–820`, lines 802–803, Figs. 4, 11, 12) over the
**full coupled** variable-speed pump (VSP) mixed-integer linear program
(`WaterNetworkMILPConfig.IsFeasible` via `caseStudyMILPConfig` and
`caseStudyMILPFeasibleWithMinLevel` from `CaseStudyMILP`):
- `sInf_caseStudyMILP_cost_lt_of_levelDiff_lt`: strict cost monotonicity in terminal tank level
  difference `Δx₁ < Δx₂` (under interior perturbation slack at final step `kLast`);
- `sInf_caseStudyMILP_cost_lt_of_demand_lt`: strict cost monotonicity in single-step water demand
  `d₁ k₀ < d₂ k₀` (under interior perturbation slack at step `k₀`).
-/

public section

open Matrix

namespace Papers.arxiv_2309_04715

section CoupledMonotonicity

private lemma pipeSegSlope_nonneg {R q1 q2 : ℝ} (hR : 0 ≤ R) (hq1 : 0 < q1) (hq2 : q1 < q2)
    (i : Fin 3) : 0 ≤ pipeSegSlope R q1 q2 i := by
  fin_cases i <;> dsimp
  · rw [pipeSegSlope_zero R hq1.le hq2]; nlinarith
  · rw [pipeSegSlope_one R hq1 q2]; exact mul_nonneg hR hq1.le
  · rw [pipeSegSlope_two R hq1.le hq2]; nlinarith

private lemma ite_pos {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private lemma ite_neg {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

private lemma caseStudy_singleStep_pump_perturb
    {vspGeom : VSPGeometry} (hg : vspGeom.IsWellFormed)
    {uPump uPower a3 a2 a1 a0 q0 s0 : ℝ}
    (hmq : 0 < linPumpPowerFlowCoeff a3 a2 a1 q0 s0)
    (hms : 0 < linPumpPowerSpeedCoeff a2 a1 a0 q0 s0)
    {nPump sPump qPump pPump : Fin 2 → ℝ}
    {aaPump ssPump qqPump : Fin 2 → Fin 4 → ℝ}
    {dh dh₁ : ℝ}
    (hvsp : ∀ j : Fin 2,
      IsLinearizedVSPStep vspGeom uPump (nPump j) (sPump j) (qPump j) dh
        (aaPump j) (ssPump j) (qqPump j))
    (hpow : ∀ j : Fin 2,
      IsPumpPowerBigU uPower
        (linPumpPowerFlowCoeff a3 a2 a1 q0 s0)
        (linPumpPowerSpeedCoeff a2 a1 a0 q0 s0)
        (linPumpPowerIntercept a3 a2 a1 a0 q0 s0)
        (nPump j) (qPump j) (sPump j) (pPump j))
    {j₀ : Fin 2} {δq Δdh : ℝ} (hδq : 0 < δq) (hΔdh : 0 ≤ Δdh)
    (hdh₁ : dh₁ = dh - Δdh) {iv0 : Fin 4}
    (hn0 : nPump j₀ = 1) (haa0 : aaPump j₀ iv0 = 1)
    (hdd0_pos : 0 < vspPlaneSpeedCoeff vspGeom iv0)
    (hδs0_pos : 0 < (Δdh - vspPlaneFlowCoeff vspGeom iv0 * δq) / vspPlaneSpeedCoeff vspGeom iv0)
    (htri0 : ![qPump j₀ - δq, sPump j₀ -
      (Δdh - vspPlaneFlowCoeff vspGeom iv0 * δq) / vspPlaneSpeedCoeff vspGeom iv0] ∈
      convexHull ℝ {vspNomProj vspGeom, vspBoundaryProj vspGeom iv0,
        vspBoundaryProj vspGeom (nextSeg iv0)})
    (hp0_lo : 0 ≤ pPump j₀ - (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * δq +
      linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 *
        ((Δdh - vspPlaneFlowCoeff vspGeom iv0 * δq) / vspPlaneSpeedCoeff vspGeom iv0)))
    (hoff1 : nPump (1 - j₀) = 0 → |dh₁| ≤ uPump)
    (hon1 : nPump (1 - j₀) = 1 →
      ∃ iv1 : Fin 4,
        let dd1 := vspPlaneSpeedCoeff vspGeom iv1
        let δs1 := Δdh / dd1
        aaPump (1 - j₀) iv1 = 1 ∧ 0 < dd1 ∧
        ![qPump (1 - j₀), sPump (1 - j₀) - δs1] ∈
          convexHull ℝ {vspNomProj vspGeom, vspBoundaryProj vspGeom iv1,
            vspBoundaryProj vspGeom (nextSeg iv1)} ∧
        0 ≤ pPump (1 - j₀) - linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs1 ∧
        pPump (1 - j₀) - linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs1 ≤ uPower) :
    let q₁ : Fin 2 → ℝ := fun j ↦ if j = j₀ then qPump j - δq else qPump j
    ∃ s₁ p₁ : Fin 2 → ℝ, ∃ ss₁ qq₁ : Fin 2 → Fin 4 → ℝ,
      (∀ j : Fin 2, IsLinearizedVSPStep vspGeom uPump (nPump j) (s₁ j) (q₁ j) dh₁
        (aaPump j) (ss₁ j) (qq₁ j)) ∧
      (∀ j : Fin 2, IsPumpPowerBigU uPower
        (linPumpPowerFlowCoeff a3 a2 a1 q0 s0)
        (linPumpPowerSpeedCoeff a2 a1 a0 q0 s0)
        (linPumpPowerIntercept a3 a2 a1 a0 q0 s0)
        (nPump j) (q₁ j) (s₁ j) (p₁ j)) ∧
      p₁ j₀ < pPump j₀ ∧
      p₁ (1 - j₀) ≤ pPump (1 - j₀) := by
  intro q₁
  let jOther : Fin 2 := 1 - j₀
  have hj_ne : jOther ≠ j₀ := by fin_cases j₀ <;> decide
  let dd0 := vspPlaneSpeedCoeff vspGeom iv0
  let ee0 := vspPlaneFlowCoeff vspGeom iv0
  let δs0 := (Δdh - ee0 * δq) / dd0
  let s₁ : Fin 2 → ℝ := fun j ↦
    if j = j₀ then sPump j - δs0
    else if nPump j = 1 then
      ∑ i : Fin 4, if aaPump j i = 1 then sPump j - Δdh / vspPlaneSpeedCoeff vspGeom i else 0
    else 0
  let ss₁ : Fin 2 → Fin 4 → ℝ := fun j i ↦
    if j = j₀ then (if i = iv0 then sPump j - δs0 else 0)
    else if aaPump j i = 1 then ssPump j i - Δdh / vspPlaneSpeedCoeff vspGeom i else 0
  let qq₁ : Fin 2 → Fin 4 → ℝ := fun j i ↦
    if j = j₀ ∧ i = iv0 then qqPump j i - δq else qqPump j i
  let p₁ : Fin 2 → ℝ := fun j ↦
    if j = j₀ then
      pPump j - (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * δq +
        linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs0)
    else pPump j - linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * (sPump j - s₁ j)
  refine ⟨s₁, p₁, ss₁, qq₁, ?_, ?_, ?_, ?_⟩
  · intro j
    have hstep₂ := hvsp j
    rw [isLinearizedVSPStep_iff, isVSPSegmentBox_iff, isVSPHeadBigM_iff,
      isHomogenizedVSPDomain_iff] at hstep₂ ⊢
    by_cases hj : j = j₀
    · subst hj
      have hMC := (isVSPSegmentBox_iff_isMultipleChoiceBox _ _ _ _ _ _ _).mp hstep₂.1
      have hMC1 : Optimization.IsMultipleChoiceBox 1 (fun _ ↦ ![0, vspGeom.sMin])
          (fun _ ↦ ![vspGeom.qMax, vspGeom.sMax]) (aaPump j)
          (fun i ↦ ![qqPump j i, ssPump j i]) ![qPump j, sPump j] := by simpa [hn0] using hMC
      obtain ⟨i₀, ⟨hi₀, _, hoth_pair, _⟩, _⟩ := hMC1.existsUnique_active_of_gate_one
      have hoth : ∀ i ≠ i₀, aaPump j i = 0 := fun i hi ↦ (hoth_pair i hi).1
      have hiv : i₀ = iv0 := by by_contra hne; have h0 := hoth iv0 (Ne.symm hne); linarith
      subst hiv
      have hss_oth : ∀ i ≠ i₀, ssPump j i = 0 := fun i hi ↦ by
        have hb := hstep₂.1.2.2.2.2.2.1 i; rw [hoth i hi, zero_mul] at hb; linarith [hb.1, hb.2]
      have hqq_oth : ∀ i ≠ i₀, qqPump j i = 0 := fun i hi ↦ by
        have hb := hstep₂.1.2.2.2.2.2.2 i; rw [hoth i hi, zero_mul] at hb; linarith [hb.1, hb.2]
      have hss_i : ssPump j i₀ = sPump j := by
        have := hstep₂.1.2.2.1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at this
        have hz := Finset.sum_eq_zero (s := Finset.univ.erase i₀) fun x hx ↦
          hss_oth x (Finset.ne_of_mem_erase hx)
        linarith
      have hqq_i : qqPump j i₀ = qPump j := by
        have := hstep₂.1.2.2.2.1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at this
        have hz := Finset.sum_eq_zero (s := Finset.univ.erase i₀) fun x hx ↦
          hqq_oth x (Finset.ne_of_mem_erase hx)
        linarith
      have hbox_tri := vspTriDomain_subset_box hg i₀ htri0
      have hdh₂ : dh = dd0 * sPump j + ee0 * qPump j + vspPlaneInterceptCoeff vspGeom i₀ := by
        have hsum₂ : (∑ i : Fin 4,
            (vspPlaneSpeedCoeff vspGeom i * ssPump j i +
              vspPlaneFlowCoeff vspGeom i * qqPump j i +
              vspPlaneInterceptCoeff vspGeom i * aaPump j i)) =
            dd0 * sPump j + ee0 * qPump j + vspPlaneInterceptCoeff vspGeom i₀ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, hss_i, hqq_i,
            Finset.sum_eq_zero (fun i hi ↦ by
              have hne := Finset.ne_of_mem_erase hi
              simp [hoth i hne, hss_oth i hne, hqq_oth i hne]),
            add_zero, mul_one]
        have hhead₂ := hstep₂.2.1
        simp only [hn0, sub_self, zero_mul, neg_zero] at hhead₂
        linarith [hhead₂.1, hhead₂.2, hsum₂]
      refine ⟨⟨hstep₂.1.1, hstep₂.1.2.1, ?_, ?_, hstep₂.1.2.2.2.2.1,
          fun i ↦ ?_, fun i ↦ ?_⟩, ?_, fun i r ↦ ?_⟩
      · dsimp only [s₁, ss₁]
        rw [ite_pos rfl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ite_pos rfl, ite_pos rfl,
          Finset.sum_eq_zero (fun i hi ↦ by
            rw [ite_pos rfl, ite_neg (Finset.ne_of_mem_erase hi)]),
          add_zero, sub_self]
      · dsimp only [q₁, qq₁]
        rw [ite_pos rfl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ite_pos ⟨rfl, rfl⟩, hqq_i,
          Finset.sum_congr rfl (fun i hi ↦ by
            have hne := Finset.ne_of_mem_erase hi; rw [ite_neg (by tauto)])]
        have hzero := Finset.sum_eq_zero (s := Finset.univ.erase i₀) fun i hi ↦
          hqq_oth i (Finset.ne_of_mem_erase hi)
        linarith
      · by_cases hi : i = i₀
        · subst hi; dsimp only [ss₁]; rw [ite_pos rfl, ite_pos rfl, hi₀]
          simpa only [one_mul, Matrix.cons_val_one, Matrix.cons_val_zero] using
            And.intro hbox_tri.2.2.1 hbox_tri.2.2.2
        · dsimp only [ss₁]; rw [ite_pos rfl, ite_neg hi, hoth i hi, zero_mul]
          exact ⟨by norm_num, by norm_num⟩
      · by_cases hi : i = i₀
        · subst hi; dsimp only [qq₁]; rw [ite_pos ⟨rfl, rfl⟩, hqq_i, hi₀, one_mul]
          exact ⟨hbox_tri.1, hbox_tri.2.1⟩
        · dsimp only [qq₁]; rw [ite_neg (by tauto), hoth i hi, zero_mul, hqq_oth i hi]
          exact ⟨le_refl 0, le_refl 0⟩
      · have hsum₁ : (∑ i : Fin 4,
            (vspPlaneSpeedCoeff vspGeom i * ss₁ j i +
              vspPlaneFlowCoeff vspGeom i * qq₁ j i +
              vspPlaneInterceptCoeff vspGeom i * aaPump j i)) =
            dd0 * (sPump j - δs0) + ee0 * (qPump j - δq) +
              vspPlaneInterceptCoeff vspGeom i₀ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hz : ∑ i ∈ Finset.univ.erase i₀,
              (vspPlaneSpeedCoeff vspGeom i * ss₁ j i +
                vspPlaneFlowCoeff vspGeom i * qq₁ j i +
                vspPlaneInterceptCoeff vspGeom i * aaPump j i) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne := Finset.ne_of_mem_erase hi
              simp [ss₁, qq₁, hoth i hne, hqq_oth i hne, hne]
          rw [hz, add_zero]; dsimp only [ss₁, qq₁, dd0, ee0]
          rw [ite_pos rfl, ite_pos rfl, ite_pos ⟨rfl, rfl⟩, hqq_i, hi₀, mul_one]
        have hres1 : dh₁ - ∑ i : Fin 4,
            (vspPlaneSpeedCoeff vspGeom i * ss₁ j i +
              vspPlaneFlowCoeff vspGeom i * qq₁ j i +
              vspPlaneInterceptCoeff vspGeom i * aaPump j i) = 0 := by
          rw [hsum₁, hdh₁, hdh₂]; dsimp only [δs0, dd0, ee0]; field_simp [hdd0_pos.ne']; ring
        simp only [hn0, sub_self, zero_mul, neg_zero]
        refine ⟨by linarith [hres1], by linarith [hres1]⟩
      · by_cases hi : i = i₀
        · subst i
          have hpoly := (vspTriDomainMat_mulVec_add_offset_le_zero_iff hg i₀
            ![qPump j - δq, sPump j - δs0]).mpr htri0 r
          simpa [qq₁, ss₁, hi₀, hqq_i] using hpoly
        · have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
          simp only [qq₁, ss₁, hoth i hi, hqq_oth i hi, hi, hv0,
            and_false, ite_pos rfl, ↓reduceIte,
            Matrix.mulVec_zero, Pi.zero_apply, zero_mul, add_zero, le_refl]
    · have hj_eq : j = jOther := by fin_cases j <;> fin_cases j₀ <;> first | contradiction | rfl
      subst hj_eq
      rcases (Optimization.isBinary_iff (nPump jOther)).mp hstep₂.1.1 with hn | hn
      · have hzero : ∀ i : Fin 4, aaPump jOther i = 0 := fun i ↦ by
          have hsum := hstep₂.1.2.2.2.2.1
          have hnn : ∀ i, 0 ≤ aaPump jOther i := fun i ↦ (hstep₂.1.2.1 i).nonneg
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i)).mp (by linarith) i
            (Finset.mem_univ i)
        have hqq0 : ∀ i : Fin 4, qqPump jOther i = 0 := fun i ↦ by
          have hb := hstep₂.1.2.2.2.2.2.2 i; rw [hzero i, zero_mul] at hb; linarith [hb.1, hb.2]
        have hss1 : ∀ i, ss₁ jOther i = 0 := fun i ↦ by simp [ss₁, hj_ne, hzero i]
        have hs1 : s₁ jOther = 0 := by simp [s₁, hj_ne, hn]
        refine ⟨⟨hstep₂.1.1, hstep₂.1.2.1, by simp [hs1, hss1],
            by simpa [q₁, qq₁, hj_ne] using hstep₂.1.2.2.2.1,
            hstep₂.1.2.2.2.2.1, fun i ↦ by simp [hss1 i, hzero i],
            fun i ↦ by simpa [qq₁, hj_ne] using hstep₂.1.2.2.2.2.2.2 i⟩,
          ?_, fun i r ↦ ?_⟩
        · have hsum0 : (∑ i : Fin 4,
              (vspPlaneSpeedCoeff vspGeom i * ss₁ jOther i +
                vspPlaneFlowCoeff vspGeom i * qq₁ jOther i +
                vspPlaneInterceptCoeff vspGeom i * aaPump jOther i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              have hqq' : qq₁ jOther i = 0 := by simp [qq₁, hj_ne, hqq0 i]
              simp [hss1 i, hqq', hzero i]
          simp only [hn, sub_zero, one_mul, hsum0]
          have hbig := abs_le.mp (hoff1 hn)
          exact ⟨by linarith, by linarith⟩
        · have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
          have hqq' : qq₁ jOther i = 0 := by simp [qq₁, hj_ne, hqq0 i]
          simp only [hzero i, hqq', hss1 i, hv0, Matrix.mulVec_zero, Pi.zero_apply,
            zero_mul, add_zero, le_refl]
      · obtain ⟨iv1, haa1_raw, hdd1_pos, htri1_raw, _, _⟩ := hon1 hn
        have haa1 : aaPump jOther iv1 = 1 := haa1_raw
        have htri1 : ![qPump jOther, sPump jOther - Δdh / vspPlaneSpeedCoeff vspGeom iv1] ∈
            convexHull ℝ {vspNomProj vspGeom, vspBoundaryProj vspGeom iv1,
              vspBoundaryProj vspGeom (nextSeg iv1)} := htri1_raw
        have hoth1 : ∀ i ≠ iv1, aaPump jOther i = 0 := fun i hi ↦ by
          have hsum := hstep₂.1.2.2.2.2.1
          have hnn : ∀ i, 0 ≤ aaPump jOther i := fun i ↦ (hstep₂.1.2.1 i).nonneg
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1), haa1] at hsum
          have hzero : ∑ x ∈ Finset.univ.erase iv1, aaPump jOther x = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnn x)).mp hzero i
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        have hss_oth : ∀ i ≠ iv1, ssPump jOther i = 0 := fun i hi ↦ by
          have hb := hstep₂.1.2.2.2.2.2.1 i; rw [hoth1 i hi, zero_mul] at hb; linarith [hb.1, hb.2]
        have hqq_oth : ∀ i ≠ iv1, qqPump jOther i = 0 := fun i hi ↦ by
          have hb := hstep₂.1.2.2.2.2.2.2 i; rw [hoth1 i hi, zero_mul] at hb; linarith [hb.1, hb.2]
        have hss_i : ssPump jOther iv1 = sPump jOther := by
          have := hstep₂.1.2.2.1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1)] at this
          have hz := Finset.sum_eq_zero (s := Finset.univ.erase iv1) fun x hx ↦
            hss_oth x (Finset.ne_of_mem_erase hx)
          linarith
        have hqq_i : qqPump jOther iv1 = qPump jOther := by
          have := hstep₂.1.2.2.2.1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1)] at this
          have hz := Finset.sum_eq_zero (s := Finset.univ.erase iv1) fun x hx ↦
            hqq_oth x (Finset.ne_of_mem_erase hx)
          linarith
        have hs1_eq : s₁ jOther = sPump jOther - Δdh / vspPlaneSpeedCoeff vspGeom iv1 := by
          dsimp only [s₁]
          rw [ite_neg hj_ne, ite_pos hn,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1), ite_pos haa1,
            Finset.sum_eq_zero (fun i hi ↦ by
              rw [ite_neg (hoth1 i (Finset.ne_of_mem_erase hi) ▸ zero_ne_one)]),
            add_zero]
        have hbox_tri1 := vspTriDomain_subset_box hg iv1 htri1
        have hdh₂ : dh = vspPlaneSpeedCoeff vspGeom iv1 * sPump jOther +
            vspPlaneFlowCoeff vspGeom iv1 * qPump jOther +
            vspPlaneInterceptCoeff vspGeom iv1 := by
          have hsum₂ : (∑ i : Fin 4,
              (vspPlaneSpeedCoeff vspGeom i * ssPump jOther i +
                vspPlaneFlowCoeff vspGeom i * qqPump jOther i +
                vspPlaneInterceptCoeff vspGeom i * aaPump jOther i)) =
              vspPlaneSpeedCoeff vspGeom iv1 * sPump jOther +
                vspPlaneFlowCoeff vspGeom iv1 * qPump jOther +
                vspPlaneInterceptCoeff vspGeom iv1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1), haa1, hss_i, hqq_i,
              Finset.sum_eq_zero (fun i hi ↦ by
                have hne := Finset.ne_of_mem_erase hi
                simp [hoth1 i hne, hss_oth i hne, hqq_oth i hne]),
              add_zero, mul_one]
          have hhead₂ := hstep₂.2.1
          simp only [hn, sub_self, zero_mul, neg_zero] at hhead₂
          linarith [hhead₂.1, hhead₂.2, hsum₂]
        refine ⟨⟨hstep₂.1.1, hstep₂.1.2.1, ?_,
            by simpa [q₁, qq₁, hj_ne] using hstep₂.1.2.2.2.1,
            hstep₂.1.2.2.2.2.1, fun i ↦ ?_,
            fun i ↦ by simpa [qq₁, hj_ne] using hstep₂.1.2.2.2.2.2.2 i⟩,
          ?_, fun i r ↦ ?_⟩
        · dsimp only [ss₁]
          rw [hs1_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1),
            ite_neg hj_ne, ite_pos haa1, hss_i,
            Finset.sum_eq_zero (fun i hi ↦ by
              rw [ite_neg hj_ne, ite_neg (hoth1 i (Finset.ne_of_mem_erase hi) ▸ zero_ne_one)]),
            add_zero, sub_self]
        · by_cases hi : i = iv1
          · subst hi; dsimp only [ss₁]
            rw [ite_neg hj_ne, ite_pos haa1, hss_i, haa1]
            simpa only [one_mul, Matrix.cons_val_one, Matrix.cons_val_zero] using
              And.intro hbox_tri1.2.2.1 hbox_tri1.2.2.2
          · dsimp only [ss₁]
            rw [ite_neg hj_ne, ite_neg (hoth1 i hi ▸ zero_ne_one), hoth1 i hi, zero_mul]
            exact ⟨by norm_num, by norm_num⟩
        · have hsum₁ : (∑ i : Fin 4,
              (vspPlaneSpeedCoeff vspGeom i * ss₁ jOther i +
                vspPlaneFlowCoeff vspGeom i * qq₁ jOther i +
                vspPlaneInterceptCoeff vspGeom i * aaPump jOther i)) =
              vspPlaneSpeedCoeff vspGeom iv1 * s₁ jOther +
                vspPlaneFlowCoeff vspGeom iv1 * qPump jOther +
                vspPlaneInterceptCoeff vspGeom iv1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1)]
            have hz : ∑ i ∈ Finset.univ.erase iv1,
                (vspPlaneSpeedCoeff vspGeom i * ss₁ jOther i +
                  vspPlaneFlowCoeff vspGeom i * qq₁ jOther i +
                  vspPlaneInterceptCoeff vspGeom i * aaPump jOther i) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                have hne := Finset.ne_of_mem_erase hi
                simp [ss₁, qq₁, hj_ne, hoth1 i hne, hqq_oth i hne]
            rw [hz, add_zero, hs1_eq]; dsimp only [ss₁, qq₁]
            rw [ite_neg hj_ne, ite_pos haa1, hss_i, ite_neg (by tauto), hqq_i, haa1, mul_one]
          have hres1 : dh₁ - ∑ i : Fin 4,
              (vspPlaneSpeedCoeff vspGeom i * ss₁ jOther i +
                vspPlaneFlowCoeff vspGeom i * qq₁ jOther i +
                vspPlaneInterceptCoeff vspGeom i * aaPump jOther i) = 0 := by
            rw [hsum₁, hs1_eq, hdh₁, hdh₂]; field_simp [hdd1_pos.ne']; ring
          simp only [hn, sub_self, zero_mul, neg_zero]
          exact ⟨by linarith [hres1], by linarith [hres1]⟩
        · by_cases hi : i = iv1
          · subst i
            have hpoly := (vspTriDomainMat_mulVec_add_offset_le_zero_iff hg iv1
              ![qPump jOther, sPump jOther - Δdh / vspPlaneSpeedCoeff vspGeom iv1]).mpr htri1 r
            simpa [ss₁, qq₁, hj_ne, haa1, hss_i, hqq_i] using hpoly
          · have hv0 : ![(0 : ℝ), 0] = (0 : Fin 2 → ℝ) := by ext c; fin_cases c <;> rfl
            have hqq' : qq₁ jOther i = 0 := by simp [qq₁, hj_ne, hqq_oth i hi]
            have hss' : ss₁ jOther i = 0 := by simp [ss₁, hj_ne, hoth1 i hi]
            simp only [hoth1 i hi, hqq', hss', hv0, Matrix.mulVec_zero, Pi.zero_apply,
              zero_mul, add_zero, le_refl]
  · intro j
    have hp₂ := hpow j
    rw [isPumpPowerBigU_iff] at hp₂ ⊢
    by_cases hj : j = j₀
    · subst hj
      have hlin_diff :
          (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * q₁ j +
            linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * s₁ j +
            linPumpPowerIntercept a3 a2 a1 a0 q0 s0 - p₁ j) =
          (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * qPump j +
            linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * sPump j +
            linPumpPowerIntercept a3 a2 a1 a0 q0 s0 - pPump j) := by
        dsimp only [q₁, s₁, p₁]; rw [ite_pos rfl, ite_pos rfl, ite_pos rfl]; ring
      refine ⟨hp₂.1, by linarith [hp₂.2.1, hlin_diff], by linarith [hp₂.2.2.1, hlin_diff],
        by dsimp only [p₁]; rw [ite_pos rfl]; exact hp0_lo, ?_⟩
      dsimp only [p₁]; rw [ite_pos rfl]
      linarith [hp₂.2.2.2.2, mul_pos hmq hδq, mul_pos hms hδs0_pos]
    · have hj_eq : j = jOther := by fin_cases j <;> fin_cases j₀ <;> first | contradiction | rfl
      subst hj_eq
      rcases (Optimization.isBinary_iff (nPump jOther)).mp hp₂.1 with hn | hn
      · have hs₂0 : sPump jOther = 0 := by
          have h := (exists_isLinearizedVSPStep_iff hg uPump (nPump jOther)
            (sPump jOther) (qPump jOther) _).mp
            ⟨aaPump jOther, ssPump jOther, qqPump jOther, hvsp jOther⟩
          rcases h with ⟨_, hs, _, _⟩ | ⟨h1, _⟩
          · exact hs
          · linarith
        have hp₂0 : pPump jOther = 0 := by
          have hp2 := hp₂.2.2.2.2; rw [hn, zero_mul] at hp2; linarith [hp₂.2.2.2.1, hp2]
        have hs1 : s₁ jOther = 0 := by simp [s₁, hj_ne, hn]
        have hp1 : p₁ jOther = 0 := by
          dsimp only [p₁]; rw [ite_neg hj_ne, hs1, hs₂0, hp₂0]; ring
        simpa [q₁, hj_ne, hs1, hp1, hs₂0, hp₂0] using hp₂
      · obtain ⟨iv1, haa1_raw, _, _, hp1_lo_raw, hp1_hi_raw⟩ := hon1 hn
        have haa1 : aaPump jOther iv1 = 1 := haa1_raw
        have hp1_lo : 0 ≤ pPump jOther -
            linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * (Δdh / vspPlaneSpeedCoeff vspGeom iv1) :=
          hp1_lo_raw
        have hp1_hi : pPump jOther -
            linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * (Δdh / vspPlaneSpeedCoeff vspGeom iv1) ≤
            uPower := hp1_hi_raw
        have hs1_eq : s₁ jOther = sPump jOther - Δdh / vspPlaneSpeedCoeff vspGeom iv1 := by
          have hoth1 : ∀ i ≠ iv1, aaPump jOther i = 0 := fun i hi ↦ by
            have hsum := (hvsp jOther).1.2.2.2.2.1
            have hnn : ∀ i, 0 ≤ aaPump jOther i := fun i ↦ ((hvsp jOther).1.2.1 i).nonneg
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1), haa1] at hsum
            have hzero : ∑ x ∈ Finset.univ.erase iv1, aaPump jOther x = 0 := by linarith
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnn x)).mp hzero i
              (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          dsimp only [s₁]
          rw [ite_neg hj_ne, ite_pos hn,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1), ite_pos haa1,
            Finset.sum_eq_zero (fun i hi ↦ by
              rw [ite_neg (hoth1 i (Finset.ne_of_mem_erase hi) ▸ zero_ne_one)]),
            add_zero]
        have hp1_eq : p₁ jOther = pPump jOther -
            linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * (Δdh / vspPlaneSpeedCoeff vspGeom iv1) := by
          dsimp only [p₁]; rw [ite_neg hj_ne, hs1_eq]; ring
        have hlin_diff :
            (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * q₁ jOther +
              linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * s₁ jOther +
              linPumpPowerIntercept a3 a2 a1 a0 q0 s0 - p₁ jOther) =
            (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * qPump jOther +
              linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * sPump jOther +
              linPumpPowerIntercept a3 a2 a1 a0 q0 s0 - pPump jOther) := by
          dsimp only [q₁]; rw [ite_neg hj_ne, hs1_eq, hp1_eq]; ring
        refine ⟨hp₂.1, by linarith [hp₂.2.1, hlin_diff], by linarith [hp₂.2.2.1, hlin_diff],
          hp1_eq ▸ hp1_lo, ?_⟩
        rw [hp1_eq, hn, one_mul]; exact hp1_hi
  · dsimp only [p₁]; rw [ite_pos rfl]
    linarith [mul_pos hmq hδq, mul_pos hms hδs0_pos]
  · have hstep₂ := hvsp jOther
    rcases (Optimization.isBinary_iff (nPump jOther)).mp hstep₂.1.1 with hn | hn
    · have hs₂0 : sPump jOther = 0 := by
        have h := (exists_isLinearizedVSPStep_iff hg uPump (nPump jOther)
          (sPump jOther) (qPump jOther) _).mp
          ⟨aaPump jOther, ssPump jOther, qqPump jOther, hstep₂⟩
        rcases h with ⟨_, hs, _, _⟩ | ⟨h1, _⟩
        · exact hs
        · linarith
      have hp₂0 : pPump jOther = 0 := by
        have hp := hpow jOther
        rw [hn, isPumpPowerBigU_iff] at hp
        linarith [hp.2.2.2.1, hp.2.2.2.2]
      have hs1 : s₁ jOther = 0 := by simp [s₁, hj_ne, hn]
      dsimp only [p₁]; rw [ite_neg hj_ne, hs1, hs₂0, hp₂0]; ring_nf; exact le_rfl
    · obtain ⟨iv1, haa1_raw, hdd1_pos, _, _, _⟩ := hon1 hn
      have haa1 : aaPump jOther iv1 = 1 := haa1_raw
      have hs1_eq : s₁ jOther = sPump jOther - Δdh / vspPlaneSpeedCoeff vspGeom iv1 := by
        have hoth1 : ∀ i ≠ iv1, aaPump jOther i = 0 := fun i hi ↦ by
          have hsum := hstep₂.1.2.2.2.2.1
          have hnn : ∀ i, 0 ≤ aaPump jOther i := fun i ↦ (hstep₂.1.2.1 i).nonneg
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1), haa1] at hsum
          have hzero : ∑ x ∈ Finset.univ.erase iv1, aaPump jOther x = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnn x)).mp hzero i
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        dsimp only [s₁]
        rw [ite_neg hj_ne, ite_pos hn,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iv1), ite_pos haa1,
          Finset.sum_eq_zero (fun i hi ↦ by
            rw [ite_neg (hoth1 i (Finset.ne_of_mem_erase hi) ▸ zero_ne_one)]),
          add_zero]
      dsimp only [p₁]; rw [ite_neg hj_ne, hs1_eq]
      have hshift_nn : 0 ≤ linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 *
          (Δdh / vspPlaneSpeedCoeff vspGeom iv1) :=
        mul_nonneg hms.le (div_nonneg hΔdh hdd1_pos.le)
      linarith

/-- **Strict cost monotonicity in final tank level difference on the full coupled VSP MILP
(Section 3, line 802).** Comparing `caseStudyMILPFeasibleWithMinLevel cfg Δx₁` and `Δx₂`
(`Δx₁ < Δx₂`), whenever an optimal schedule `st₂` at `Δx₂` has an active pump `j₀` at the final
step `kLast = ⟨K - 1, _⟩` (`2 ≤ K`) admitting an interior flow reduction `0 < δq ≤ aTank *
(Δx₂ - Δx₁)` inside its active VSP facet and pipe linear segments, the global minimum MILP cost
at `Δx₁` is strictly smaller than at `Δx₂`. -/
theorem sInf_caseStudyMILP_cost_lt_of_levelDiff_lt {K : ℕ} (hK2 : 2 ≤ K)
    {design : CaseStudyDesign} {hRes : ℝ} {rPipe : Fin 4 → ℝ}
    {bpPipe : Fin 4 → PipeBreakpoints} {vspGeom : VSPGeometry}
    {uPump uPower a3 a2 a1 a0 q0 s0 : ℝ} {hTankMin hTankMax : Fin K → ℝ}
    {deltaTank Δx₁ Δx₂ : ℝ} {demand tariff : Fin K → ℝ} {dt : ℝ}
    (hdt : 0 < dt) (htariff : ∀ k : Fin K, 0 < tariff k)
    (haTank : 0 < design.tankArea)
    (hr : ∀ e : Fin 4, 0 ≤ rPipe e)
    (hbp : ∀ e : Fin 4, 0 < (bpPipe e).q1 ∧ (bpPipe e).q1 < (bpPipe e).q2)
    (hmq : 0 < linPumpPowerFlowCoeff a3 a2 a1 q0 s0)
    (hms : 0 < linPumpPowerSpeedCoeff a2 a1 a0 q0 s0)
    (hg : vspGeom.IsWellFormed)
    (hne₂ : (caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig (by omega) design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0
        s0 hTankMin hTankMax deltaTank demand tariff dt) Δx₂).Nonempty)
    (hslack : ∀ st₂,
      st₂ ∈ caseStudyMILPFeasibleWithMinLevel
        (caseStudyMILPConfig (by omega) design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0
          q0 s0 hTankMin hTankMax deltaTank demand tariff dt) Δx₂ →
      IsMinOn
        (caseStudyMILPConfig (by omega) design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0
          q0 s0 hTankMin hTankMax deltaTank demand tariff dt).objective
        (caseStudyMILPFeasibleWithMinLevel
          (caseStudyMILPConfig (by omega) design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0
            q0 s0 hTankMin hTankMax deltaTank demand tariff dt) Δx₂) st₂ →
      ∃ j₀ : Fin 2, ∃ δq > 0, ∃ ie0 ie1 ie2 : Fin 3, ∃ iv0 : Fin 4,
        let kLast : Fin K := ⟨K - 1, by omega⟩
        let jOther : Fin 2 := 1 - j₀
        let m0 := pipeSegSlope (rPipe 0) (bpPipe 0).q1 (bpPipe 0).q2 ie0
        let m1 := pipeSegSlope (rPipe 1) (bpPipe 1).q1 (bpPipe 1).q2 ie1
        let m2 := pipeSegSlope (rPipe 2) (bpPipe 2).q1 (bpPipe 2).q2 ie2
        let Δh := δq / design.tankArea
        let Δdh := (m0 + m1 + m2) * δq + Δh
        let dd0 := vspPlaneSpeedCoeff vspGeom iv0
        let ee0 := vspPlaneFlowCoeff vspGeom iv0
        let δs0 := (Δdh - ee0 * δq) / dd0
        δq ≤ design.tankArea * (Δx₂ - Δx₁) ∧
        hTankMin kLast ≤ st₂.hTank kLast 0 - Δh ∧
        st₂.hTank kLast 0 - Δh ≤ hTankMax kLast ∧
        st₂.bbPipe kLast 0 ie0 = 1 ∧
        pipeSegLower (bpPipe 0).q1 (bpPipe 0).q2 ie0 ≤ st₂.wwPipe kLast 0 ie0 - δq ∧
        st₂.wwPipe kLast 0 ie0 - δq ≤ pipeSegUpper (bpPipe 0).q1 (bpPipe 0).q2 ie0 ∧
        st₂.bbPipe kLast 1 ie1 = 1 ∧
        pipeSegLower (bpPipe 1).q1 (bpPipe 1).q2 ie1 ≤ st₂.wwPipe kLast 1 ie1 - δq ∧
        st₂.wwPipe kLast 1 ie1 - δq ≤ pipeSegUpper (bpPipe 1).q1 (bpPipe 1).q2 ie1 ∧
        st₂.bbPipe kLast 2 ie2 = 1 ∧
        pipeSegLower (bpPipe 2).q1 (bpPipe 2).q2 ie2 ≤ st₂.wwPipe kLast 2 ie2 - δq ∧
        st₂.wwPipe kLast 2 ie2 - δq ≤ pipeSegUpper (bpPipe 2).q1 (bpPipe 2).q2 ie2 ∧
        st₂.nPump kLast j₀ = 1 ∧ st₂.aaPump kLast j₀ iv0 = 1 ∧
        0 < dd0 ∧ 0 < δs0 ∧
        ![st₂.qPump kLast j₀ - δq, st₂.sPump kLast j₀ - δs0] ∈
          convexHull ℝ {vspNomProj vspGeom, vspBoundaryProj vspGeom iv0,
            vspBoundaryProj vspGeom (nextSeg iv0)} ∧
        0 ≤ st₂.pPump kLast j₀ - (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * δq +
          linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs0) ∧
        (st₂.nPump kLast jOther = 0 →
          |(st₂.hConn kLast 1 - (m1 + m2) * δq - Δh) - (st₂.hConn kLast 0 + m0 * δq)| ≤
            uPump) ∧
        (st₂.nPump kLast jOther = 1 →
          ∃ iv1 : Fin 4,
            let dd1 := vspPlaneSpeedCoeff vspGeom iv1
            let δs1 := Δdh / dd1
            st₂.aaPump kLast jOther iv1 = 1 ∧ 0 < dd1 ∧
            ![st₂.qPump kLast jOther, st₂.sPump kLast jOther - δs1] ∈
              convexHull ℝ {vspNomProj vspGeom, vspBoundaryProj vspGeom iv1,
                vspBoundaryProj vspGeom (nextSeg iv1)} ∧
            0 ≤ st₂.pPump kLast jOther -
              linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs1 ∧
            st₂.pPump kLast jOther -
              linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs1 ≤ uPower)) :
    let cfg := caseStudyMILPConfig (by omega) design hRes rPipe bpPipe vspGeom uPump uPower a3 a2
      a1 a0 q0 s0 hTankMin hTankMax deltaTank demand tariff dt
    sInf (cfg.objective '' caseStudyMILPFeasibleWithMinLevel cfg Δx₁) <
      sInf (cfg.objective '' caseStudyMILPFeasibleWithMinLevel cfg Δx₂) := by
  intro cfg
  obtain ⟨st₂, hst₂_mem, hmin₂⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel cfg Δx₂ hne₂
  have hst₂_mem' := hst₂_mem
  obtain ⟨j₀, δq, hδq, ie0, ie1, ie2, iv0, h_all⟩ := hslack st₂ hst₂_mem hmin₂
  let kLast : Fin K := ⟨K - 1, by omega⟩
  let jOther : Fin 2 := 1 - j₀
  have hj_ne : jOther ≠ j₀ := by fin_cases j₀ <;> decide
  let m0 := pipeSegSlope (rPipe 0) (bpPipe 0).q1 (bpPipe 0).q2 ie0
  let m1 := pipeSegSlope (rPipe 1) (bpPipe 1).q1 (bpPipe 1).q2 ie1
  let m2 := pipeSegSlope (rPipe 2) (bpPipe 2).q1 (bpPipe 2).q2 ie2
  let Δh := δq / design.tankArea
  let Δdh := (m0 + m1 + m2) * δq + Δh
  let dd0 := vspPlaneSpeedCoeff vspGeom iv0
  let ee0 := vspPlaneFlowCoeff vspGeom iv0
  let δs0 := (Δdh - ee0 * δq) / dd0
  obtain ⟨hδq_hi, hhT_lo, hhT_hi, hbb0, hwl0, hwu0, hbb1, hwl1, hwu1, hbb2, hwl2, hwu2,
    hn0, haa0, hdd0_pos, hδs0_pos, htri0, hp0_lo, hoff1, hon1⟩ := h_all
  obtain ⟨⟨hmb₂, hdyn₂, hpipe₂, hpump₂, hpow₂, hhb₂, hfin₂⟩, hminLvl₂⟩ := hst₂_mem
  have hzero_ne : (⟨0, cfg.hK⟩ : Fin K) ≠ kLast := by
    intro h; have := congrArg Fin.val h; dsimp [kLast] at this; omega
  let pipeAct (e : Fin 4) : Fin 3 :=
    match e with | 0 => ie0 | 1 => ie1 | 2 => ie2 | 3 => 0
  let wwPipe₁ : Fin K → Fin 4 → Fin 3 → ℝ := fun k e i ↦
    if k = kLast ∧ e ≠ 3 ∧ i = pipeAct e then st₂.wwPipe k e i - δq else st₂.wwPipe k e i
  let qPipe₁ : Fin K → Fin 4 → ℝ := fun k e ↦
    if k = kLast ∧ e ≠ 3 then st₂.qPipe k e - δq else st₂.qPipe k e
  have hm_nn : 0 ≤ m0 + m1 + m2 := add_nonneg (add_nonneg
    (pipeSegSlope_nonneg (hr 0) (hbp 0).1 (hbp 0).2 ie0)
    (pipeSegSlope_nonneg (hr 1) (hbp 1).1 (hbp 1).2 ie1))
    (pipeSegSlope_nonneg (hr 2) (hbp 2).1 (hbp 2).2 ie2)
  have hΔdh_nn : 0 ≤ Δdh := add_nonneg (mul_nonneg hm_nn hδq.le) (div_nonneg hδq.le haTank.le)
  have hdh_rel : (st₂.hConn kLast 1 - (m1 + m2) * δq - Δh) - (st₂.hConn kLast 0 + m0 * δq) =
      (st₂.hConn kLast 1 - st₂.hConn kLast 0) - Δdh := by dsimp [Δdh]; ring
  obtain ⟨sStep, pStep, ssStep, qqStep, hStep_vsp, hStep_pow, hStep_p_lt, hStep_p_le⟩ :=
    caseStudy_singleStep_pump_perturb hg hmq hms
      (fun j ↦ by dsimp only [cfg] at hpump₂; simpa [nodeHead_inl] using hpump₂ kLast j)
      (fun j ↦ by dsimp only [cfg] at hpow₂; simpa using hpow₂ kLast j)
      hδq hΔdh_nn hdh_rel hn0 haa0 hdd0_pos hδs0_pos htri0 hp0_lo hoff1 hon1
  let qPump₁ : Fin K → Fin 2 → ℝ := fun k j ↦
    if k = kLast ∧ j = j₀ then st₂.qPump k j - δq else st₂.qPump k j
  let sPump₁ : Fin K → Fin 2 → ℝ := fun k ↦ if k = kLast then sStep else st₂.sPump k
  let pPump₁ : Fin K → Fin 2 → ℝ := fun k ↦ if k = kLast then pStep else st₂.pPump k
  let ssPump₁ : Fin K → Fin 2 → Fin 4 → ℝ := fun k ↦ if k = kLast then ssStep else st₂.ssPump k
  let qqPump₁ : Fin K → Fin 2 → Fin 4 → ℝ := fun k ↦ if k = kLast then qqStep else st₂.qqPump k
  let hConn₁ : Fin K → Fin 4 → ℝ := fun k v ↦
    if k = kLast then
      match v with
      | 0 => st₂.hConn k 0 + m0 * δq
      | 1 => st₂.hConn k 1 - (m1 + m2) * δq - Δh
      | 2 => st₂.hConn k 2 - m2 * δq - Δh
      | 3 => st₂.hConn k 3 - m2 * δq - Δh
    else st₂.hConn k v
  let hTank₁ : Fin K → Fin 1 → ℝ := fun k v ↦
    if k = kLast then st₂.hTank k v - Δh else st₂.hTank k v
  let st₁ : WaterNetworkMILPState K (Fin 4) (Fin 1) (Fin 4) (Fin 2) :=
    { qPipe := qPipe₁, qPump := qPump₁, hConn := hConn₁, hTank := hTank₁, pPump := pPump₁,
      nPump := st₂.nPump, sPump := sPump₁, wwPipe := wwPipe₁, bbPipe := st₂.bbPipe,
      aaPump := st₂.aaPump, ssPump := ssPump₁, qqPump := qqPump₁ }
  have hst₁_mem : st₁ ∈ caseStudyMILPFeasibleWithMinLevel cfg Δx₁ := by
    have hmb' := (isNodalMassBalance_caseStudy_iff st₂.qPipe st₂.qPump demand).mp
      (by
        dsimp only [cfg] at hmb₂
        simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_demand, connIncidence_caseStudyMILP, caseStudyFlow_def] using hmb₂)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [show IsNodalMassBalance (connIncidence cfg.fromNode cfg.toNode)
          (fun k ↦ Sum.elim (st₁.qPipe k) (st₁.qPump k)) cfg.demand ↔
          IsNodalMassBalance caseStudyConnIncidence
            (fun k ↦ caseStudyFlow (st₁.qPipe k) (st₁.qPump k))
            (fun k ↦ caseStudyDemand (demand k)) by
        dsimp only [cfg]
        simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_demand, connIncidence_caseStudyMILP, caseStudyFlow_def]]
      rw [isNodalMassBalance_caseStudy_iff]
      intro k
      obtain ⟨e0, e1, e2, e3⟩ := hmb' k
      by_cases hk : k = kLast
      · subst hk
        fin_cases j₀ <;>
          refine ⟨by simp [st₁, qPipe₁, qPump₁]; linarith [e0],
            by simp [st₁, qPipe₁, qPump₁]; linarith [e1],
            by simp [st₁, qPipe₁]; linarith [e2],
            by dsimp only [st₁, qPipe₁]; rw [ite_neg (by tauto)]; exact e3⟩
      · simpa [st₁, qPipe₁, qPump₁, hk] using ⟨e0, e1, e2, e3⟩
    · intro v
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      have hdyn := hdyn₂ 0
      rw [isTankDynamics_iff] at hdyn ⊢
      refine ⟨?_, fun k hk ↦ ?_⟩
      · have h0 := hdyn.1; dsimp only [st₁, hTank₁]; rw [ite_neg hzero_ne]; exact h0
      · have hk₂ := hdyn.2 k hk
        dsimp only [st₁, hTank₁, cfg] at hk₂ ⊢
        simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_aTank] at hk₂ ⊢
        rw [fixedIncidence_caseStudyMILP_tank_mulVec] at hk₂ ⊢
        have hprev_ne : (⟨k.val - 1, by omega⟩ : Fin K) ≠ kLast := by
          intro h; have hv := congrArg Fin.val h; dsimp [kLast] at hv; have hklt := k.isLt; omega
        rw [ite_neg hprev_ne]
        split_ifs with hkl
        · subst hkl; dsimp only [qPipe₁, Δh]
          rw [ite_pos ⟨rfl, by decide⟩, hk₂]; ring
        · simpa only [qPipe₁, hkl, false_and, ↓reduceIte] using hk₂
    · intro k e
      by_cases hk : k = kLast
      · subst hk
        have hp := hpipe₂ kLast e
        rw [isLinearizedPipeStep_iff] at hp ⊢
        by_cases he3 : e = 3
        · subst he3
          dsimp only [cfg] at hp ⊢
          simpa [st₁, qPipe₁, wwPipe₁, hConn₁, pipeAct] using hp
        · obtain ⟨hb, hbox, hsum_w, hsum_b, hlin⟩ := hp
          have hb_act : st₂.bbPipe kLast e (pipeAct e) = 1 := by
            fin_cases e
            · exact hbb0
            · exact hbb1
            · exact hbb2
            · contradiction
          refine ⟨hb, fun i ↦ ?_, ?_, hsum_b, ?_⟩
          · by_cases hi : i = pipeAct e
            · subst hi; dsimp only [st₁, wwPipe₁, cfg]
              rw [ite_pos ⟨rfl, he3, rfl⟩, hb_act, one_mul]
              simp only [caseStudyMILPConfig_bpPipe]
              rcases ((by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) e) with
                rfl | rfl | rfl | rfl
              · exact ⟨hwl0, by simpa only [one_mul] using hwu0⟩
              · exact ⟨hwl1, by simpa only [one_mul] using hwu1⟩
              · exact ⟨hwl2, by simpa only [one_mul] using hwu2⟩
              · contradiction
            · dsimp only [st₁, wwPipe₁]; rw [ite_neg (by tauto)]; exact hbox i
          · dsimp only [st₁, qPipe₁, wwPipe₁]
            rw [ite_pos ⟨rfl, he3⟩,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pipeAct e)),
              ite_pos ⟨rfl, he3, rfl⟩,
              Finset.sum_congr rfl (fun i hi ↦ by
                have hne := Finset.ne_of_mem_erase hi; rw [ite_neg (by tauto)])]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pipeAct e))] at hsum_w
            linarith [hsum_w]
          · have hsum_new :
                (∑ i : Fin 3,
                  (pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 i * st₁.wwPipe kLast e i +
                    pipeSegIntercept (rPipe e) (bpPipe e).q1 (bpPipe e).q2 i *
                      st₁.bbPipe kLast e i)) =
                (∑ i : Fin 3,
                  (pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 i * st₂.wwPipe kLast e i +
                    pipeSegIntercept (rPipe e) (bpPipe e).q1 (bpPipe e).q2 i *
                      st₂.bbPipe kLast e i)) -
                  pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 (pipeAct e) * δq := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pipeAct e))]
              conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pipeAct e))]
              have hrest :
                  ∑ x ∈ Finset.univ.erase (pipeAct e),
                    (pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 x *
                        st₁.wwPipe kLast e x +
                      pipeSegIntercept (rPipe e) (bpPipe e).q1 (bpPipe e).q2 x *
                        st₁.bbPipe kLast e x) =
                  ∑ x ∈ Finset.univ.erase (pipeAct e),
                    (pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 x *
                        st₂.wwPipe kLast e x +
                      pipeSegIntercept (rPipe e) (bpPipe e).q1 (bpPipe e).q2 x *
                        st₂.bbPipe kLast e x) :=
                Finset.sum_congr rfl fun i hi ↦ by
                  have hne := Finset.ne_of_mem_erase hi
                  dsimp [st₁, wwPipe₁]; rw [ite_neg (by tauto)]
              rw [hrest]; dsimp [st₁, wwPipe₁]; rw [ite_pos ⟨rfl, he3, rfl⟩]; ring
            dsimp only [cfg] at hlin ⊢
            simp only [caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe] at hlin ⊢
            rw [hsum_new]
            rcases ((by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) e) with
                rfl | rfl | rfl | rfl
            · simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
                caseStudyMILPConfig_hRes, caseStudyMILPFromNode_inl_zero,
                caseStudyMILPToNode_inl_zero, nodeHead_inl, nodeHead_inr, Sum.elim_inl,
                st₁, hConn₁, ↓reduceIte] at hlin ⊢
              dsimp only [pipeAct, m0] at hlin ⊢; linarith [hlin]
            · simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
                caseStudyMILPFromNode_inl_one, caseStudyMILPToNode_inl_one,
                nodeHead_inl, st₁, hConn₁, ↓reduceIte] at hlin ⊢
              dsimp only [pipeAct, m1] at hlin ⊢; linarith [hlin]
            · simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
                caseStudyMILPFromNode_inl_two, caseStudyMILPToNode_inl_two,
                nodeHead_inl, nodeHead_inr, Sum.elim_inr, st₁, hConn₁, hTank₁,
                ↓reduceIte] at hlin ⊢
              dsimp only [pipeAct, m2] at hlin ⊢; linarith [hlin]
            · contradiction
      · simpa only [st₁, qPipe₁, wwPipe₁, hConn₁, hTank₁, hk, false_and, ↓reduceIte] using
          hpipe₂ k e
    · intro k j
      by_cases hk : k = kLast
      · subst hk
        have hq : qPump₁ kLast j =
            if j = j₀ then st₂.qPump kLast j - δq else st₂.qPump kLast j := by
          by_cases hj : j = j₀ <;> simp [qPump₁, hj]
        have hvsp_j := hStep_vsp j
        dsimp only at hvsp_j
        dsimp only [st₁, sPump₁, ssPump₁, qqPump₁, hConn₁, cfg]
        simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
          caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl, ↓reduceIte]
        rw [hq]; exact hvsp_j
      · simpa only [st₁, qPump₁, sPump₁, hConn₁, hTank₁, ssPump₁, qqPump₁,
          hk, false_and, ↓reduceIte] using hpump₂ k j
    · intro k j
      by_cases hk : k = kLast
      · subst hk
        have hq : qPump₁ kLast j =
            if j = j₀ then st₂.qPump kLast j - δq else st₂.qPump kLast j := by
          by_cases hj : j = j₀ <;> simp [qPump₁, hj]
        have hpow_j := hStep_pow j
        dsimp only at hpow_j
        dsimp only [st₁, sPump₁, pPump₁, cfg]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, ↓reduceIte]
        rw [hq]; exact hpow_j
      · simpa only [st₁, qPump₁, sPump₁, pPump₁, hk, false_and, ↓reduceIte] using hpow₂ k j
    · rw [isTankHeadBounded_iff] at hhb₂ ⊢
      intro k v; fin_cases v
      by_cases hk : k = kLast
      · subst hk; dsimp only [st₁, hTank₁]; rw [ite_pos rfl]; exact ⟨hhT_lo, hhT_hi⟩
      · dsimp only [st₁, hTank₁]; rw [ite_neg hk]; exact hhb₂ k 0
    · rw [isFinalTankLevelEnforced_iff] at hfin₂ ⊢
      intro v; have hv0 : v = 0 := Subsingleton.elim v 0; subst hv0
      dsimp only [st₁, hTank₁]; rw [ite_pos rfl, ite_neg hzero_ne]
      have hΔh_nonneg : 0 ≤ Δh := div_nonneg hδq.le haTank.le
      linarith [hfin₂ 0]
    · dsimp only [st₁, hTank₁]; rw [ite_pos rfl, ite_neg hzero_ne]
      have : Δh ≤ Δx₂ - Δx₁ := (div_le_iff₀ haTank).mpr (by linarith)
      linarith
  have hobj_lt : cfg.objective st₁ < cfg.objective st₂ := by
    simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply]
    have hp_lt_j0 : st₁.pPump kLast j₀ < st₂.pPump kLast j₀ := by
      simpa [st₁, pPump₁] using hStep_p_lt
    have hterm_le : ∀ k j, st₁.pPump k j * tariff k * dt ≤ st₂.pPump k j * tariff k * dt := by
      intro k j
      by_cases hk : k = kLast
      · subst hk
        have hp_le : st₁.pPump kLast j ≤ st₂.pPump kLast j := by
          by_cases hj : j = j₀
          · subst hj; exact hp_lt_j0.le
          · have hj_eq : j = jOther := by
              fin_cases j <;> fin_cases j₀ <;> first | contradiction | rfl
            subst hj_eq; simpa [st₁, pPump₁] using hStep_p_le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp_le (htariff kLast).le) hdt.le
      · dsimp only [st₁, pPump₁]; rw [ite_neg hk]
    exact Finset.sum_lt_sum (fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le k j)
      ⟨kLast, Finset.mem_univ kLast, Finset.sum_lt_sum (fun j _ ↦ hterm_le kLast j)
        ⟨j₀, Finset.mem_univ j₀,
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp_lt_j0 (htariff kLast)) hdt⟩⟩
  obtain ⟨st₁_min, hst₁_min, hmin₁⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel cfg Δx₁ ⟨st₁, hst₁_mem⟩
  exact sInf_lt_of_isMinOn hst₁_min hmin₁ hst₂_mem' hmin₂
    (lt_of_le_of_lt (hmin₁ hst₁_mem) hobj_lt)

/-- **Strict cost monotonicity in water demand on the full coupled VSP MILP (Section 3, line
803).** Comparing two full coupled Section 3 MILPs whose demand profiles agree outside step `k₀`
and satisfy `d₁ k₀ < d₂ k₀`, whenever an optimal schedule `st₂` at `d₂` has an active pump `j₀`
at step `k₀` admitting flow reduction `δd = d₂ k₀ - d₁ k₀` inside its active VSP facet and
the linear segments of pipes `0, 1, 3` (leaving tank inflow `qPipe k₀ 2` and all tank heads `hTank`
invariant), the global minimum MILP cost under `d₁` is strictly smaller than under `d₂`. -/
theorem sInf_caseStudyMILP_cost_lt_of_demand_lt {K : ℕ} (hK : 0 < K)
    {design : CaseStudyDesign} {hRes : ℝ} {rPipe : Fin 4 → ℝ}
    {bpPipe : Fin 4 → PipeBreakpoints} {vspGeom : VSPGeometry}
    {uPump uPower a3 a2 a1 a0 q0 s0 : ℝ} {hTankMin hTankMax : Fin K → ℝ}
    {deltaTank levelDiff : ℝ} {d₁ d₂ tariff : Fin K → ℝ} {dt : ℝ} {k₀ : Fin K}
    (hd_lt : d₁ k₀ < d₂ k₀) (hd_eq : ∀ k ≠ k₀, d₁ k = d₂ k)
    (hdt : 0 < dt) (htariff : ∀ k : Fin K, 0 < tariff k)
    (hr : ∀ e : Fin 4, 0 ≤ rPipe e)
    (hbp : ∀ e : Fin 4, 0 < (bpPipe e).q1 ∧ (bpPipe e).q1 < (bpPipe e).q2)
    (hmq : 0 < linPumpPowerFlowCoeff a3 a2 a1 q0 s0)
    (hms : 0 < linPumpPowerSpeedCoeff a2 a1 a0 q0 s0)
    (hg : vspGeom.IsWellFormed)
    (hne₂ : (caseStudyMILPFeasibleWithMinLevel
      (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
        hTankMin hTankMax deltaTank d₂ tariff dt) levelDiff).Nonempty)
    (hslack : ∀ st₂,
      st₂ ∈ caseStudyMILPFeasibleWithMinLevel
        (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
          hTankMin hTankMax deltaTank d₂ tariff dt) levelDiff →
      IsMinOn
        (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
          hTankMin hTankMax deltaTank d₂ tariff dt).objective
        (caseStudyMILPFeasibleWithMinLevel
          (caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0 q0 s0
            hTankMin hTankMax deltaTank d₂ tariff dt) levelDiff) st₂ →
      ∃ j₀ : Fin 2, ∃ ie0 ie1 ie3 : Fin 3, ∃ iv0 : Fin 4,
        let δq := d₂ k₀ - d₁ k₀
        let jOther : Fin 2 := 1 - j₀
        let m0 := pipeSegSlope (rPipe 0) (bpPipe 0).q1 (bpPipe 0).q2 ie0
        let m1 := pipeSegSlope (rPipe 1) (bpPipe 1).q1 (bpPipe 1).q2 ie1
        let Δdh := (m0 + m1) * δq
        let dd0 := vspPlaneSpeedCoeff vspGeom iv0
        let ee0 := vspPlaneFlowCoeff vspGeom iv0
        let δs0 := (Δdh - ee0 * δq) / dd0
        st₂.bbPipe k₀ 0 ie0 = 1 ∧
        pipeSegLower (bpPipe 0).q1 (bpPipe 0).q2 ie0 ≤ st₂.wwPipe k₀ 0 ie0 - δq ∧
        st₂.wwPipe k₀ 0 ie0 - δq ≤ pipeSegUpper (bpPipe 0).q1 (bpPipe 0).q2 ie0 ∧
        st₂.bbPipe k₀ 1 ie1 = 1 ∧
        pipeSegLower (bpPipe 1).q1 (bpPipe 1).q2 ie1 ≤ st₂.wwPipe k₀ 1 ie1 - δq ∧
        st₂.wwPipe k₀ 1 ie1 - δq ≤ pipeSegUpper (bpPipe 1).q1 (bpPipe 1).q2 ie1 ∧
        st₂.bbPipe k₀ 3 ie3 = 1 ∧
        pipeSegLower (bpPipe 3).q1 (bpPipe 3).q2 ie3 ≤ st₂.wwPipe k₀ 3 ie3 - δq ∧
        st₂.wwPipe k₀ 3 ie3 - δq ≤ pipeSegUpper (bpPipe 3).q1 (bpPipe 3).q2 ie3 ∧
        st₂.nPump k₀ j₀ = 1 ∧ st₂.aaPump k₀ j₀ iv0 = 1 ∧
        0 < dd0 ∧ 0 < δs0 ∧
        ![st₂.qPump k₀ j₀ - δq, st₂.sPump k₀ j₀ - δs0] ∈
          convexHull ℝ {vspNomProj vspGeom, vspBoundaryProj vspGeom iv0,
            vspBoundaryProj vspGeom (nextSeg iv0)} ∧
        0 ≤ st₂.pPump k₀ j₀ - (linPumpPowerFlowCoeff a3 a2 a1 q0 s0 * δq +
          linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs0) ∧
        (st₂.nPump k₀ jOther = 0 →
          |(st₂.hConn k₀ 1 - m1 * δq) - (st₂.hConn k₀ 0 + m0 * δq)| ≤ uPump) ∧
        (st₂.nPump k₀ jOther = 1 →
          ∃ iv1 : Fin 4,
            let dd1 := vspPlaneSpeedCoeff vspGeom iv1
            let δs1 := Δdh / dd1
            st₂.aaPump k₀ jOther iv1 = 1 ∧ 0 < dd1 ∧
            ![st₂.qPump k₀ jOther, st₂.sPump k₀ jOther - δs1] ∈
              convexHull ℝ {vspNomProj vspGeom, vspBoundaryProj vspGeom iv1,
                vspBoundaryProj vspGeom (nextSeg iv1)} ∧
            0 ≤ st₂.pPump k₀ jOther -
              linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs1 ∧
            st₂.pPump k₀ jOther -
              linPumpPowerSpeedCoeff a2 a1 a0 q0 s0 * δs1 ≤ uPower)) :
    let cfg₁ := caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0
      q0 s0 hTankMin hTankMax deltaTank d₁ tariff dt
    let cfg₂ := caseStudyMILPConfig hK design hRes rPipe bpPipe vspGeom uPump uPower a3 a2 a1 a0
      q0 s0 hTankMin hTankMax deltaTank d₂ tariff dt
    sInf (cfg₁.objective '' caseStudyMILPFeasibleWithMinLevel cfg₁ levelDiff) <
      sInf (cfg₂.objective '' caseStudyMILPFeasibleWithMinLevel cfg₂ levelDiff) := by
  intro cfg₁ cfg₂
  obtain ⟨st₂, hst₂_mem, hmin₂⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel cfg₂ levelDiff hne₂
  obtain ⟨j₀, ie0, ie1, ie3, iv0, h_all⟩ := hslack st₂ hst₂_mem hmin₂
  let δq : ℝ := d₂ k₀ - d₁ k₀
  have hδq : 0 < δq := sub_pos.mpr hd_lt
  let jOther : Fin 2 := 1 - j₀
  have hj_ne : jOther ≠ j₀ := by fin_cases j₀ <;> decide
  let m0 := pipeSegSlope (rPipe 0) (bpPipe 0).q1 (bpPipe 0).q2 ie0
  let m1 := pipeSegSlope (rPipe 1) (bpPipe 1).q1 (bpPipe 1).q2 ie1
  let m3 := pipeSegSlope (rPipe 3) (bpPipe 3).q1 (bpPipe 3).q2 ie3
  let Δdh := (m0 + m1) * δq
  let dd0 := vspPlaneSpeedCoeff vspGeom iv0
  let ee0 := vspPlaneFlowCoeff vspGeom iv0
  let δs0 := (Δdh - ee0 * δq) / dd0
  obtain ⟨hbb0, hwl0, hwu0, hbb1, hwl1, hwu1, hbb3, hwl3, hwu3,
    hn0, haa0, hdd0_pos, hδs0_pos, htri0, hp0_lo, hoff1, hon1⟩ := h_all
  have hst₂_mem' := hst₂_mem
  obtain ⟨⟨hmb₂, hdyn₂, hpipe₂, hpump₂, hpow₂, hhb₂, hfin₂⟩, hminLvl₂⟩ := hst₂_mem
  let pipeAct (e : Fin 4) : Fin 3 :=
    match e with | 0 => ie0 | 1 => ie1 | 2 => 0 | 3 => ie3
  let wwPipe₁ : Fin K → Fin 4 → Fin 3 → ℝ := fun k e i ↦
    if k = k₀ ∧ e ≠ 2 ∧ i = pipeAct e then st₂.wwPipe k e i - δq else st₂.wwPipe k e i
  let qPipe₁ : Fin K → Fin 4 → ℝ := fun k e ↦
    if k = k₀ ∧ e ≠ 2 then st₂.qPipe k e - δq else st₂.qPipe k e
  have hm_nn : 0 ≤ m0 + m1 := add_nonneg
    (pipeSegSlope_nonneg (hr 0) (hbp 0).1 (hbp 0).2 ie0)
    (pipeSegSlope_nonneg (hr 1) (hbp 1).1 (hbp 1).2 ie1)
  have hΔdh_nn : 0 ≤ Δdh := mul_nonneg hm_nn hδq.le
  have hdh_rel : (st₂.hConn k₀ 1 - m1 * δq) - (st₂.hConn k₀ 0 + m0 * δq) =
      (st₂.hConn k₀ 1 - st₂.hConn k₀ 0) - Δdh := by dsimp [Δdh]; ring
  obtain ⟨sStep, pStep, ssStep, qqStep, hStep_vsp, hStep_pow, hStep_p_lt, hStep_p_le⟩ :=
    caseStudy_singleStep_pump_perturb hg hmq hms
      (fun j ↦ by dsimp only [cfg₂] at hpump₂; simpa [nodeHead_inl] using hpump₂ k₀ j)
      (fun j ↦ by dsimp only [cfg₂] at hpow₂; simpa using hpow₂ k₀ j)
      hδq hΔdh_nn hdh_rel hn0 haa0 hdd0_pos hδs0_pos htri0 hp0_lo hoff1 hon1
  let qPump₁ : Fin K → Fin 2 → ℝ := fun k j ↦
    if k = k₀ ∧ j = j₀ then st₂.qPump k j - δq else st₂.qPump k j
  let sPump₁ : Fin K → Fin 2 → ℝ := fun k ↦ if k = k₀ then sStep else st₂.sPump k
  let pPump₁ : Fin K → Fin 2 → ℝ := fun k ↦ if k = k₀ then pStep else st₂.pPump k
  let ssPump₁ : Fin K → Fin 2 → Fin 4 → ℝ := fun k ↦ if k = k₀ then ssStep else st₂.ssPump k
  let qqPump₁ : Fin K → Fin 2 → Fin 4 → ℝ := fun k ↦ if k = k₀ then qqStep else st₂.qqPump k
  let hConn₁ : Fin K → Fin 4 → ℝ := fun k v ↦
    if k = k₀ then
      match v with
      | 0 => st₂.hConn k 0 + m0 * δq
      | 1 => st₂.hConn k 1 - m1 * δq
      | 2 => st₂.hConn k 2
      | 3 => st₂.hConn k 3 + m3 * δq
    else st₂.hConn k v
  let st₁ : WaterNetworkMILPState K (Fin 4) (Fin 1) (Fin 4) (Fin 2) :=
    { qPipe := qPipe₁, qPump := qPump₁, hConn := hConn₁, hTank := st₂.hTank, pPump := pPump₁,
      nPump := st₂.nPump, sPump := sPump₁, wwPipe := wwPipe₁, bbPipe := st₂.bbPipe,
      aaPump := st₂.aaPump, ssPump := ssPump₁, qqPump := qqPump₁ }
  have hst₁_mem : st₁ ∈ caseStudyMILPFeasibleWithMinLevel cfg₁ levelDiff := by
    have hmb' := (isNodalMassBalance_caseStudy_iff st₂.qPipe st₂.qPump d₂).mp
      (by
        dsimp only [cfg₂] at hmb₂
        simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_demand, connIncidence_caseStudyMILP, caseStudyFlow_def] using hmb₂)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, hhb₂, hfin₂⟩, hminLvl₂⟩
    · rw [show IsNodalMassBalance (connIncidence cfg₁.fromNode cfg₁.toNode)
          (fun k ↦ Sum.elim (st₁.qPipe k) (st₁.qPump k)) cfg₁.demand ↔
          IsNodalMassBalance caseStudyConnIncidence
            (fun k ↦ caseStudyFlow (st₁.qPipe k) (st₁.qPump k))
            (fun k ↦ caseStudyDemand (d₁ k)) by
        dsimp only [cfg₁]
        simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_demand, connIncidence_caseStudyMILP, caseStudyFlow_def]]
      rw [isNodalMassBalance_caseStudy_iff]
      intro k
      obtain ⟨e0, e1, e2, e3⟩ := hmb' k
      by_cases hk : k = k₀
      · subst hk
        fin_cases j₀ <;>
          refine ⟨by simp [st₁, qPipe₁, qPump₁]; linarith [e0],
            by simp [st₁, qPipe₁, qPump₁]; linarith [e1],
            by simp [st₁, qPipe₁]; linarith [e2],
            by simp [st₁, qPipe₁]; dsimp only [δq]; linarith [e3]⟩
      · simpa [st₁, qPipe₁, qPump₁, hk, hd_eq k hk] using ⟨e0, e1, e2, e3⟩
    · intro v
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      have hdyn := hdyn₂ 0
      rw [isTankDynamics_iff] at hdyn ⊢
      refine ⟨hdyn.1, fun k hk ↦ ?_⟩
      have hk₂ := hdyn.2 k hk
      dsimp only [cfg₁, cfg₂] at hk₂ ⊢
      simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
        caseStudyMILPConfig_aTank] at hk₂ ⊢
      rw [fixedIncidence_caseStudyMILP_tank_mulVec] at hk₂ ⊢
      have hq2 : st₁.qPipe k 2 = st₂.qPipe k 2 := by
        dsimp only [st₁, qPipe₁]; rw [ite_neg (by tauto)]
      rw [hq2]
      exact hk₂
    · intro k e
      by_cases hk : k = k₀
      · subst k
        have hp := hpipe₂ k₀ e
        rw [isLinearizedPipeStep_iff] at hp ⊢
        by_cases he2 : e = 2
        · subst he2
          obtain ⟨hb, hbox, hsum_w, hsum_b, hlin⟩ := hp
          refine ⟨hb, fun i ↦ ?_, ?_, hsum_b, ?_⟩
          · dsimp only [st₁, wwPipe₁]; rw [ite_neg (by tauto)]; exact hbox i
          · dsimp only [st₁, qPipe₁, wwPipe₁]; rw [ite_neg (by tauto)]
            rw [Finset.sum_congr rfl fun i _ ↦ ite_neg (by tauto)]
            exact hsum_w
          · dsimp only [cfg₁, cfg₂, st₁, hConn₁] at hlin ⊢
            simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
              caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe,
              caseStudyMILPFromNode_inl_two, caseStudyMILPToNode_inl_two,
              nodeHead_inl, nodeHead_inr, Sum.elim_inr, ↓reduceIte] at hlin ⊢
            dsimp only [wwPipe₁]
            rw [Finset.sum_congr rfl fun i _ ↦ by rw [ite_neg (by tauto)]]
            exact hlin
        · obtain ⟨hb, hbox, hsum_w, hsum_b, hlin⟩ := hp
          have hb_act : st₂.bbPipe k₀ e (pipeAct e) = 1 := by
            fin_cases e
            · exact hbb0
            · exact hbb1
            · contradiction
            · exact hbb3
          refine ⟨hb, fun i ↦ ?_, ?_, hsum_b, ?_⟩
          · by_cases hi : i = pipeAct e
            · subst hi; dsimp only [st₁, wwPipe₁, cfg₁]
              rw [ite_pos ⟨rfl, he2, rfl⟩, hb_act, one_mul]
              simp only [caseStudyMILPConfig_bpPipe]
              rcases ((by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) e) with
                rfl | rfl | rfl | rfl
              · exact ⟨hwl0, by simpa only [one_mul] using hwu0⟩
              · exact ⟨hwl1, by simpa only [one_mul] using hwu1⟩
              · contradiction
              · exact ⟨hwl3, by simpa only [one_mul] using hwu3⟩
            · dsimp only [st₁, wwPipe₁]; rw [ite_neg (by tauto)]; exact hbox i
          · dsimp only [st₁, qPipe₁, wwPipe₁]
            rw [ite_pos ⟨rfl, he2⟩,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pipeAct e)),
              ite_pos ⟨rfl, he2, rfl⟩,
              Finset.sum_congr rfl (fun i hi ↦ by
                have hne := Finset.ne_of_mem_erase hi; rw [ite_neg (by tauto)])]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pipeAct e))] at hsum_w
            linarith [hsum_w]
          · have hsum_new :
                (∑ i : Fin 3,
                  (pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 i * st₁.wwPipe k₀ e i +
                    pipeSegIntercept (rPipe e) (bpPipe e).q1 (bpPipe e).q2 i *
                      st₁.bbPipe k₀ e i)) =
                (∑ i : Fin 3,
                  (pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 i * st₂.wwPipe k₀ e i +
                    pipeSegIntercept (rPipe e) (bpPipe e).q1 (bpPipe e).q2 i *
                      st₂.bbPipe k₀ e i)) -
                  pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 (pipeAct e) * δq := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pipeAct e))]
              conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pipeAct e))]
              have hrest :
                  ∑ x ∈ Finset.univ.erase (pipeAct e),
                    (pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 x *
                        st₁.wwPipe k₀ e x +
                      pipeSegIntercept (rPipe e) (bpPipe e).q1 (bpPipe e).q2 x *
                        st₁.bbPipe k₀ e x) =
                  ∑ x ∈ Finset.univ.erase (pipeAct e),
                    (pipeSegSlope (rPipe e) (bpPipe e).q1 (bpPipe e).q2 x *
                        st₂.wwPipe k₀ e x +
                      pipeSegIntercept (rPipe e) (bpPipe e).q1 (bpPipe e).q2 x *
                        st₂.bbPipe k₀ e x) :=
                Finset.sum_congr rfl fun i hi ↦ by
                  have hne := Finset.ne_of_mem_erase hi
                  dsimp [st₁, wwPipe₁]; rw [ite_neg (by tauto)]
              rw [hrest]; dsimp [st₁, wwPipe₁]; rw [ite_pos ⟨rfl, he2, rfl⟩]; ring
            dsimp only [cfg₁, cfg₂] at hlin ⊢
            simp only [caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe] at hlin ⊢
            rw [hsum_new]
            rcases ((by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) e) with
                rfl | rfl | rfl | rfl
            · simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
                caseStudyMILPConfig_hRes, caseStudyMILPFromNode_inl_zero,
                caseStudyMILPToNode_inl_zero, nodeHead_inl, nodeHead_inr, Sum.elim_inl,
                st₁, hConn₁, ↓reduceIte] at hlin ⊢
              dsimp only [pipeAct, m0] at hlin ⊢; linarith [hlin]
            · simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
                caseStudyMILPFromNode_inl_one, caseStudyMILPToNode_inl_one,
                nodeHead_inl, st₁, hConn₁, ↓reduceIte] at hlin ⊢
              dsimp only [pipeAct, m1] at hlin ⊢; linarith [hlin]
            · contradiction
            · simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
                caseStudyMILPFromNode_inl_three, caseStudyMILPToNode_inl_three,
                nodeHead_inl, st₁, hConn₁, ↓reduceIte] at hlin ⊢
              dsimp only [pipeAct, m3] at hlin ⊢; linarith [hlin]
      · have hp := hpipe₂ k e
        dsimp only [cfg₁, cfg₂] at hp ⊢
        simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_hRes, caseStudyMILPConfig_rPipe, caseStudyMILPConfig_bpPipe,
          st₁, qPipe₁, wwPipe₁, hConn₁, hk, false_and, ↓reduceIte] using hp
    · intro k j
      by_cases hk : k = k₀
      · subst k
        have hq : qPump₁ k₀ j =
            if j = j₀ then st₂.qPump k₀ j - δq else st₂.qPump k₀ j := by
          by_cases hj : j = j₀ <;> simp [qPump₁, hj]
        have hvsp_j := hStep_vsp j
        dsimp only at hvsp_j
        dsimp only [st₁, sPump₁, ssPump₁, qqPump₁, hConn₁, cfg₁]
        simp only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump,
          caseStudyMILPFromNode_inr, caseStudyMILPToNode_inr, nodeHead_inl, ↓reduceIte]
        rw [hq]; exact hvsp_j
      · have hp := hpump₂ k j
        dsimp only [cfg₁, cfg₂] at hp ⊢
        simpa only [caseStudyMILPConfig_fromNode, caseStudyMILPConfig_toNode,
          caseStudyMILPConfig_vspGeom, caseStudyMILPConfig_uPump, caseStudyMILPConfig_hRes,
          st₁, qPump₁, sPump₁, hConn₁, ssPump₁, qqPump₁, hk, false_and, ↓reduceIte] using hp
    · intro k j
      by_cases hk : k = k₀
      · subst k
        have hq : qPump₁ k₀ j =
            if j = j₀ then st₂.qPump k₀ j - δq else st₂.qPump k₀ j := by
          by_cases hj : j = j₀ <;> simp [qPump₁, hj]
        have hpow_j := hStep_pow j
        dsimp only at hpow_j
        dsimp only [st₁, sPump₁, pPump₁, cfg₁]
        simp only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, ↓reduceIte]
        rw [hq]; exact hpow_j
      · have hp := hpow₂ k j
        dsimp only [cfg₁, cfg₂] at hp ⊢
        simpa only [caseStudyMILPConfig_uPower, caseStudyMILPConfig_a3, caseStudyMILPConfig_a2,
          caseStudyMILPConfig_a1, caseStudyMILPConfig_a0, caseStudyMILPConfig_q0,
          caseStudyMILPConfig_s0, st₁, qPump₁, sPump₁, pPump₁, hk, false_and, ↓reduceIte] using hp
  have hobj_lt : cfg₁.objective st₁ < cfg₂.objective st₂ := by
    simp only [WaterNetworkMILPConfig.objective_apply, totalPumpingCost_apply]
    have hp_lt_j0 : st₁.pPump k₀ j₀ < st₂.pPump k₀ j₀ := by
      simpa [st₁, pPump₁] using hStep_p_lt
    have hterm_le : ∀ k j, st₁.pPump k j * tariff k * dt ≤ st₂.pPump k j * tariff k * dt := by
      intro k j
      by_cases hk : k = k₀
      · subst k
        have hp_le : st₁.pPump k₀ j ≤ st₂.pPump k₀ j := by
          by_cases hj : j = j₀
          · subst hj; exact hp_lt_j0.le
          · have hj_eq : j = jOther := by
              fin_cases j <;> fin_cases j₀ <;> first | contradiction | rfl
            subst hj_eq; simpa [st₁, pPump₁] using hStep_p_le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp_le (htariff k₀).le) hdt.le
      · dsimp only [st₁, pPump₁]; rw [ite_neg hk]
    exact Finset.sum_lt_sum (fun k _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le k j)
      ⟨k₀, Finset.mem_univ k₀, Finset.sum_lt_sum (fun j _ ↦ hterm_le k₀ j)
        ⟨j₀, Finset.mem_univ j₀,
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp_lt_j0 (htariff k₀)) hdt⟩⟩
  obtain ⟨st₁_min, hst₁_min, hmin₁⟩ :=
    exists_isMinOn_caseStudyMILPFeasibleWithMinLevel cfg₁ levelDiff ⟨st₁, hst₁_mem⟩
  exact sInf_lt_of_isMinOn hst₁_min hmin₁ hst₂_mem' hmin₂
    (lt_of_le_of_lt (hmin₁ hst₁_mem) hobj_lt)

end CoupledMonotonicity

end Papers.arxiv_2309_04715
