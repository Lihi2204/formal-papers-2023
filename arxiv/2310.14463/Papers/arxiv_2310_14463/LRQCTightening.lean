module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rasoul Narimani,
   Daniel K. Molzahn, Katherine R. Davis, and Mariesa L. Crow, "Tightening QC
   Relaxations of AC Optimal Power Flow through Improved Linear Convex Envelopes",
   arXiv:2310.14463, https://arxiv.org/abs/2310.14463. Original paper copyright (c)
   2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14463.LRQCRelaxation
public import Papers.arxiv_2310_14463.QCRelaxation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# LRQC Tightening and Zero-Gap Separation (`arXiv:2310.14463`, Sections V–VII)

This module proves strict tightening and objective separation of the repaired Linear Rotated QC
(LRQC) relaxation (`Papers.arxiv_2310_14463.LRQCRelaxation`) relative to the traditional QC
relaxation (`Papers.arxiv_2310_14463.QCRelaxation`):

- **Pointwise polyhedral envelope tightening**: `inPolyCosEnvelope_excludes_qc_slack_witness` shows
  `(π / 3, 5 / 9)` belongs to `InQCCosEnvelope 0 (π / 2)` yet violates
  `InPolyCosEnvelope 0 (π / 2) nTan` for every `2 ≤ nTan`.
- **Pointwise circular-arc polytope tightening**: `arcPolytope_excludes_qc_box_witness` shows
  `(19 / 36, √3 / 2)` lies inside the QC trigonometric box on `[0, π / 3]` yet violates the outer
  polytope's right-endpoint tangent half-space for all `0 < nSeg`.
- **Strict objective gap separation**: on the well-formed 2-bus network `twoBusGapNetwork` with
  angle limits `[3π / 8, π / 2]`, LRQC achieves zero optimality gap `1 - cos(3π / 8)` for all
  `0 < nSeg, 0 < nTan`, while `QCRelaxation` admits a strictly lower objective value
  (`exampleTwoBusLRQC_exact_zero_gap_vs_qc_strict_gap`).

## Main declarations

- `inPolyCosEnvelope_excludes_qc_slack_witness`, `arcPolytope_excludes_qc_box_witness`.
- `twoBusGapNetwork`, `twoBusGapACPoint`, `exampleTwoBusLRQC_exact_zero_gap_vs_qc_strict_gap`.

## Source correspondence

- `main2.tex`, Sections V–VII.

## Formalization Notes

None (uses the repaired LRQC formulation from `Papers/arxiv_2310_14463/LRQCRelaxation.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2310_14463

open PaperLib

/-! ### Strict tightening and zero-gap separation over traditional QC -/

section TighteningAndSeparation

/-- Pointwise polyhedral cosine-envelope tightening over QC on `[0, π / 2]`: `(π / 3, 5 / 9)` lies
in `InQCCosEnvelope 0 (π / 2)` yet violates `InPolyCosEnvelope 0 (π / 2) nTan` for every
`2 ≤ nTan` because `π / 6 < 5 / 9`. -/
theorem inPolyCosEnvelope_excludes_qc_slack_witness {nTan : ℕ} (hN : 2 ≤ nTan) :
    Optimization.InQCCosEnvelope 0 (Real.pi / 2) (Real.pi / 3) (5 / 9) ∧
    ¬ Optimization.InPolyCosEnvelope 0 (Real.pi / 2) nTan (Real.pi / 3) (5 / 9) := by
  have hmax : max |(0 : ℝ)| |Real.pi / 2| = Real.pi / 2 := by
    rw [abs_zero, abs_of_pos (div_pos Real.pi_pos two_pos)]
    exact max_eq_right (by positivity)
  have hqc : Optimization.InQCCosEnvelope 0 (Real.pi / 2) (Real.pi / 3) (5 / 9) := by
    rw [Optimization.inQCCosEnvelope_iff, hmax, Real.cos_zero, Real.cos_pi_div_two]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlow : ((0 - 1) / (Real.pi / 2 - 0)) * (Real.pi / 3 - 0) + 1 = 1 / 3 := by
      field_simp; ring
    have hhi : 1 - ((1 - 0) / (Real.pi / 2) ^ 2) * (Real.pi / 3) ^ 2 = 5 / 9 := by
      field_simp; ring
    rw [hlow, hhi]
    norm_num
  refine ⟨hqc, fun hpoly ↦ ?_⟩
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.cos t := fun t ht ↦
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  rw [Optimization.inPolyCosEnvelope_iff_of_nonneg (div_pos Real.pi_pos two_pos)
    (by linarith [Real.pi_pos]) (by omega) hnonneg] at hpoly
  have hlast := hpoly.2 ⟨nTan - 1, by omega⟩
  rw [Optimization.unifGrid_last 0 (Real.pi / 2) hN, Optimization.cosTangent_def,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at hlast
  linarith [Real.pi_lt_d2]

/-- Pointwise circular-arc polytope tightening over the QC `(c, s)` box on `[0, π / 3]`:
`(19 / 36, √3 / 2)` lies inside `[qcCosMin 0 (π/3), qcCosMax 0 (π/3)] ×
[qcSinMin 0 (π/3), qcSinMax 0 (π/3)]`, yet violates the right-endpoint tangent half-space and
therefore lies outside `convexHull ℝ (Set.range (arcPolytopeVertices 0 (π / 3) nSeg))` for all
`0 < nSeg`. -/
theorem arcPolytope_excludes_qc_box_witness {nSeg : ℕ} (hN : 0 < nSeg) :
    (19 / 36 : ℝ) ∈ Set.Icc (Optimization.qcCosMin 0 (Real.pi / 3))
      (Optimization.qcCosMax 0 (Real.pi / 3)) ∧
    Real.sqrt 3 / 2 ∈ Set.Icc (Optimization.qcSinMin 0 (Real.pi / 3))
      (Optimization.qcSinMax 0 (Real.pi / 3)) ∧
    ((19 / 36 : ℝ), Real.sqrt 3 / 2) ∉
      convexHull ℝ (Set.range (Optimization.arcPolytopeVertices 0 (Real.pi / 3) nSeg)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmid : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ Real.pi / 3 := ⟨le_rfl, by linarith⟩
  have hmax : max |(0 : ℝ)| |Real.pi / 3| = Real.pi / 3 := by
    rw [abs_zero, abs_of_pos (by linarith)]
    exact max_eq_right (by positivity)
  have hcMin : Optimization.qcCosMin 0 (Real.pi / 3) = 1 / 2 := by
    rw [Optimization.qcCosMin_def, Real.cos_zero, Real.cos_pi_div_three]
    norm_num
  have hcMax : Optimization.qcCosMax 0 (Real.pi / 3) = 1 := by
    rw [Optimization.qcCosMax_def, ite_eq_left_iff.mpr fun h ↦ absurd hmid h]
  have hsMin : Optimization.qcSinMin 0 (Real.pi / 3) =
      (Real.sqrt 3 / 2) * (Real.pi / 6) - 1 / 2 := by
    rw [Optimization.qcSinMin_def, ite_eq_left_iff.mpr fun h ↦ absurd hmid h, hmax,
      show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six, Real.sin_pi_div_six,
      zero_add]
  have hsMax : Optimization.qcSinMax 0 (Real.pi / 3) =
      (Real.sqrt 3 / 2) * (Real.pi / 6) + 1 / 2 := by
    rw [Optimization.qcSinMax_def, ite_eq_left_iff.mpr fun h ↦ absurd hmid h, hmax,
      show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have hrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hrt3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsin_mem : Real.sqrt 3 / 2 ∈ Set.Icc (Optimization.qcSinMin 0 (Real.pi / 3))
      (Optimization.qcSinMax 0 (Real.pi / 3)) := by
    rw [hsMin, hsMax, Set.mem_Icc]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    constructor <;> nlinarith
  refine ⟨by rw [hcMin, hcMax, Set.mem_Icc]; norm_num, hsin_mem, fun hmem ↦ ?_⟩
  have hhalf := Optimization.tangent_halfspace_le_of_mem_convexHull_arcPolytopeVertices
    (L := 0) (U := Real.pi / 3) (N := nSeg) (i := nSeg)
    (by positivity) (by linarith) hN
    ((div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr
      (by have : (1 : ℝ) ≤ nSeg := by exact_mod_cast hN
          nlinarith))
    le_rfl hmem
  rw [Optimization.arcSubdivNode_self 0 (Real.pi / 3) hN.ne', Real.cos_pi_div_three,
    Real.sin_pi_div_three] at hhalf
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq3]

/-- Well-formed 2-bus network isolating the LRQC-vs-QC objective separation:
unit-admittance line `0 → 1` (`Y = 1, δ = 0, b_c = 0`), fixed slack voltage `V_0 = 1`, load-bus
voltage limits `[1/2, 3/2]`, angle limits `[3π / 8, π / 2]`, and load
`(P_1^d, Q_1^d) = (-(1 - cos(3π/8)), -sin(3π/8))` with objective `pg 0`. -/
noncomputable def twoBusGapNetwork : PowerNetwork (Fin 2) (Fin 1) (Fin 1) where
  refBuses := {0}
  pd := fun i ↦ if i = 0 then 0 else -(1 - Real.cos (3 * Real.pi / 8))
  qd := fun i ↦ if i = 0 then 0 else -Real.sin (3 * Real.pi / 8)
  gSh := fun _ ↦ 0
  bSh := fun _ ↦ 0
  vmin := fun i ↦ if i = 0 then 1 else 1 / 2
  vmax := fun i ↦ if i = 0 then 1 else 3 / 2
  genBus := fun _ ↦ 0
  c2 := fun _ ↦ 0
  c1 := fun _ ↦ 1
  c0 := fun _ ↦ 0
  pgMin := fun _ ↦ 0
  pgMax := fun _ ↦ 2
  qgMin := fun _ ↦ -2
  qgMax := fun _ ↦ 2
  fromBus := fun _ ↦ 0
  toBus := fun _ ↦ 1
  gLine := fun _ ↦ 1 * Real.cos 0
  bLine := fun _ ↦ 1 * Real.sin 0
  bcLine := fun _ ↦ 0
  yMag := fun _ ↦ 1
  delta := fun _ ↦ 0
  sMax := fun _ ↦ 5
  thetaMin := fun _ ↦ 3 * Real.pi / 8
  thetaMax := fun _ ↦ Real.pi / 2

/-- Optimal AC OPF operating point for `twoBusGapNetwork` at `V_1 = 1`, `θ₀₁ = 3π / 8`. -/
noncomputable def twoBusGapACPoint : ACOperatingPoint (Fin 2) (Fin 1) (Fin 1) where
  pg := fun _ ↦ 1 - Real.cos (3 * Real.pi / 8)
  qg := fun _ ↦ -Real.sin (3 * Real.pi / 8)
  v := fun _ ↦ 1
  θ := fun i ↦ if i = 0 then 0 else -(3 * Real.pi / 8)
  pSend := fun _ ↦ 1 - Real.cos (3 * Real.pi / 8)
  qSend := fun _ ↦ -Real.sin (3 * Real.pi / 8)
  pRecv := fun _ ↦ 1 - Real.cos (3 * Real.pi / 8)
  qRecv := fun _ ↦ Real.sin (3 * Real.pi / 8)

private lemma cos_three_pi_div_eight_bounds :
    0 < Real.cos (3 * Real.pi / 8) ∧ Real.cos (3 * Real.pi / 8) < 2 / 5 ∧
    0 < Real.sin (3 * Real.pi / 8) := by
  have hcos_pos : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin (3 * Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcos_eq : Real.cos (3 * Real.pi / 8) = Real.sin (Real.pi / 8) := by
    rw [show (3 * Real.pi / 8 : ℝ) = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
  have hsin_lt : Real.sin (Real.pi / 8) < Real.pi / 8 :=
    Real.sin_lt (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos (3 * Real.pi / 8) < 2 / 5 := by
    rw [hcos_eq]
    linarith [Real.pi_lt_d2]
  exact ⟨hcos_pos, hcos_lt, hsin_pos⟩

private lemma arcPolytopeVertices_fst_le_cos {L U : ℝ} {nSeg : ℕ}
    (hL0 : 0 ≤ L) (hLU : L < U) (hU : U ≤ Real.pi / 2) (hn : 0 < nSeg)
    (hstep : (U - L) / nSeg < Real.pi) (r : Fin (nSeg + 2)) :
    (Optimization.arcPolytopeVertices L U nSeg r).1 ≤ Real.cos L := by
  rw [Optimization.arcPolytopeVertices_def]
  split_ifs with hrN hreq
  · set a := Optimization.arcSubdivNode L U nSeg r.val
    set b := Optimization.arcSubdivNode L U nSeg (r.val + 1)
    set m := (a + b) / 2
    set h := (b - a) / 2
    have hdiff : b - a = (U - L) / nSeg := Optimization.arcSubdivNode_succ_sub L U nSeg r.val
    have hh_pos : 0 < h := by
      dsimp only [h]; rw [hdiff]
      exact half_pos (div_pos (sub_pos.mpr hLU) (Nat.cast_pos.mpr hn))
    have hh_lt : h < Real.pi / 2 := by dsimp only [h]; rw [hdiff]; linarith
    have hcos_h_pos : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh_lt⟩
    have ha_ge : L ≤ a :=
      (Optimization.arcSubdivNode_mem_Icc hLU.le (Nat.le_of_lt hrN)).1
    have hb_le : b ≤ U :=
      (Optimization.arcSubdivNode_mem_Icc hLU.le (Nat.succ_le_of_lt hrN)).2
    have hm_ge : L + h ≤ m := by dsimp only [m, h]; linarith
    have hab : a ≤ b := by dsimp only [h] at hh_pos; linarith
    have hm_le : m ≤ Real.pi := by dsimp only [m]; linarith [hb_le, hU, Real.pi_pos, hab]
    have hLh_pos : 0 ≤ L + h := add_nonneg hL0 hh_pos.le
    have hm_cos : Real.cos m ≤ Real.cos (L + h) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hLh_pos, hm_ge.trans hm_le⟩ ⟨hLh_pos.trans hm_ge, hm_le⟩
        hm_ge
    have hadd : Real.cos (L + h) = Real.cos L * Real.cos h - Real.sin L * Real.sin h :=
      Real.cos_add L h
    have hsinL : 0 ≤ Real.sin L :=
      Real.sin_nonneg_of_nonneg_of_le_pi hL0 (hLU.le.trans (hU.trans (by linarith [Real.pi_pos])))
    have hsinh : 0 ≤ Real.sin h :=
      Real.sin_nonneg_of_nonneg_of_le_pi hh_pos.le (by linarith [Real.pi_pos])
    rw [Optimization.circleTangentPoint_def]
    dsimp only
    rw [div_le_iff₀ hcos_h_pos]
    have hnum : Real.cos ((a + b) / 2) ≤ Real.cos L * Real.cos h := by
      calc Real.cos ((a + b) / 2) = Real.cos m := rfl
        _ ≤ Real.cos (L + h) := hm_cos
        _ = Real.cos L * Real.cos h - Real.sin L * Real.sin h := hadd
        _ ≤ Real.cos L * Real.cos h := sub_le_self _ (mul_nonneg hsinL hsinh)
    simpa only [h] using hnum
  · exact le_rfl
  · exact Real.strictAntiOn_cos.antitoneOn
      ⟨hL0, hLU.le.trans (hU.trans (by linarith [Real.pi_pos]))⟩
      ⟨hL0.trans hLU.le, hU.trans (by linarith [Real.pi_pos])⟩ hLU.le

private lemma twoBusGap_isWellFormed : twoBusGapNetwork.IsWellFormed := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [twoBusGapNetwork],
    fun k ↦ by fin_cases k; norm_num [twoBusGapNetwork], fun e ↦ ?_⟩
  refine ⟨by norm_num [twoBusGapNetwork], by simp [twoBusGapNetwork],
    by simp [twoBusGapNetwork], by norm_num [twoBusGapNetwork], ?_⟩
  dsimp [twoBusGapNetwork]; linarith

private lemma twoBusGap_isACOPFFeasible :
    IsACOPFFeasible twoBusGapNetwork twoBusGapACPoint := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcb := cos_three_pi_div_eight_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [busGenSum_def, busSendSum_def, busRecvSum_def, twoBusGapNetwork, twoBusGapACPoint]
  · intro r hr; rw [Finset.mem_singleton.mp hr]; rfl
  · intro k; fin_cases k; dsimp [twoBusGapNetwork, twoBusGapACPoint]
    exact ⟨by linarith, by linarith, by linarith [Real.sin_le_one (3 * Real.pi / 8)], by linarith⟩
  · intro i; fin_cases i <;> norm_num [twoBusGapNetwork, twoBusGapACPoint]
  · intro e; fin_cases e
    simp only [acThetaDiff_apply, twoBusGapNetwork, twoBusGapACPoint]
    norm_num; linarith
  · intro e; fin_cases e
    simp only [acThetaDiff_apply]
    dsimp [twoBusGapNetwork, twoBusGapACPoint]
    rw [show (0 : ℝ) - -(3 * Real.pi / 8) = 3 * Real.pi / 8 by ring, Real.cos_zero,
      Real.sin_zero]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro e; fin_cases e
    dsimp [twoBusGapNetwork, twoBusGapACPoint]
    have hsq : Real.cos (3 * Real.pi / 8) ^ 2 + Real.sin (3 * Real.pi / 8) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    constructor <;> nlinarith

private lemma twoBusGap_lrqc_lb (nSeg nTan : ℕ) (hn : 0 < nSeg) (_ : 0 < nTan)
    (q : LRQCPoint (Fin 2) (Fin 1) (Fin 1) nSeg)
    (hq : IsLRQCFeasible twoBusGapNetwork 0 nSeg nTan q) :
    1 - Real.cos (3 * Real.pi / 8) ≤ lrqcObjective twoBusGapNetwork 0 q := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcb := cos_three_pi_div_eight_bounds
  have hv0 : q.v 0 = 1 := by
    have h0 := hq.2.2.2.2.1 0
    dsimp [twoBusGapNetwork] at h0
    exact le_antisymm h0.2 h0.1
  have hw0 : q.w 0 = 1 := by
    have hw := (hq.2.1 0).1
    have hw' := (hq.2.1 0).2.1
    dsimp [twoBusGapNetwork] at hw hw'
    exact le_antisymm (by linarith) (by linarith)
  have hbal0 := hq.1 0
  have hbal1 := hq.1 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [busGenSum_def, busSendSum_def, busRecvSum_def, twoBusGapNetwork, Finset.sum_filter,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte, h01, h01.symm,
    Pi.zero_apply, rotP_apply, rotQ_apply, Real.cos_zero, Real.sin_zero, one_mul, zero_mul,
    sub_zero, add_zero, neg_zero] at hbal0 hbal1
  have hpS_eq : q.pg 0 = q.pSend 0 := by linarith [hbal0.1]
  have hrecv : q.pRecv 0 = 1 - Real.cos (3 * Real.pi / 8) ∧
      q.qRecv 0 = Real.sin (3 * Real.pi / 8) := ⟨by linarith [hbal1.1], by linarith [hbal1.2]⟩
  have hflow := hq.2.2.2.2.2.2.1 0
  dsimp [twoBusGapNetwork] at hflow
  simp only [add_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, one_mul,
    zero_mul] at hflow
  have hc_rel : q.cTilde 0 = q.w 1 - (1 - Real.cos (3 * Real.pi / 8)) := by
    linarith [hflow.2.2.1, hrecv.1]
  have hs_eq : q.sTilde 0 = Real.sin (3 * Real.pi / 8) := by linarith [hflow.2.2.2, hrecv.2]
  have htril := hq.2.2.2.2.2.2.2.2.1 0
  have hlam0 : ∀ k, 0 ≤ q.lam 0 k := htril.2.2.1
  have hlam_sum := htril.2.2.2.2
  simp only [rqcThetaLo_apply, rqcThetaHi_apply] at hlam_sum
  dsimp [twoBusGapNetwork] at hlam_sum
  have hLU : (3 * Real.pi / 8 : ℝ) < Real.pi / 2 := by linarith
  have hstep : (Real.pi / 2 - 3 * Real.pi / 8) / (nSeg : ℝ) < Real.pi := by
    have hn1 : (1 : ℝ) ≤ nSeg := by exact_mod_cast hn
    have hdiv :
        (Real.pi / 2 - 3 * Real.pi / 8) / (nSeg : ℝ) ≤ Real.pi / 2 - 3 * Real.pi / 8 :=
      div_le_self (by linarith) hn1
    linarith
  have hhalf_pt : ∀ r : Fin (nSeg + 2),
      let p := Optimization.arcPolytopeVertices (3 * Real.pi / 8) (Real.pi / 2) nSeg r
      Real.cos (3 * Real.pi / 8) * p.1 + Real.sin (3 * Real.pi / 8) * p.2 ≤ 1 := by
    intro r
    simpa only [Optimization.arcSubdivNode_zero] using
      Optimization.tangent_halfspace_le_of_mem_convexHull_arcPolytopeVertices
        hLU.le (by linarith) hn hstep (Nat.zero_le nSeg)
        (subset_convexHull ℝ _ (Set.mem_range_self r))
  have hc_pt : ∀ r : Fin (nSeg + 2),
      (Optimization.arcPolytopeVertices (3 * Real.pi / 8) (Real.pi / 2) nSeg r).1 ≤
        Real.cos (3 * Real.pi / 8) :=
    arcPolytopeVertices_fst_le_cos (by linarith) hLU le_rfl hn hstep
  have hv1_eq : q.v 1 = ∑ k, q.lam 0 k *
      Optimization.boxEndpoint (1 / 2) (3 / 2) k.2.1 := by
    have h := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1) hlam_sum
    simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, Optimization.boxLiftVertex_def,
      hv0] using h.symm
  have hc_sum : q.cTilde 0 = ∑ k, q.lam 0 k *
      (Optimization.boxEndpoint 1 1 k.1 * Optimization.boxEndpoint (1 / 2) (3 / 2) k.2.1 *
        (Optimization.arcPolytopeVertices (3 * Real.pi / 8) (Real.pi / 2) nSeg k.2.2).1) := by
    have h := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1) hlam_sum
    simpa [Prod.snd_sum, Prod.fst_sum, smul_eq_mul, Optimization.boxLiftVertex_def] using
      h.symm
  have hs_sum : q.sTilde 0 = ∑ k, q.lam 0 k *
      (Optimization.boxEndpoint 1 1 k.1 * Optimization.boxEndpoint (1 / 2) (3 / 2) k.2.1 *
        (Optimization.arcPolytopeVertices (3 * Real.pi / 8) (Real.pi / 2) nSeg k.2.2).2) := by
    have h := congrArg (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.2) hlam_sum
    simpa [Prod.snd_sum, smul_eq_mul, Optimization.boxLiftVertex_def] using h.symm
  have hbox0 : ∀ i : Fin 2, Optimization.boxEndpoint 1 1 i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hbox1_nonneg : ∀ j : Fin 2, 0 ≤ Optimization.boxEndpoint (1 / 2) (3 / 2) j :=
    fun j ↦ by fin_cases j <;> norm_num
  have hcomb_half : Real.cos (3 * Real.pi / 8) * q.cTilde 0 +
      Real.sin (3 * Real.pi / 8) * q.sTilde 0 ≤ q.v 1 := by
    rw [hc_sum, hs_sum, hv1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hbox0 k.1, one_mul]
    have hterm := mul_le_mul_of_nonneg_left (hhalf_pt k.2.2)
      (mul_nonneg (hlam0 k) (hbox1_nonneg k.2.1))
    linarith
  have hcomb_c : q.cTilde 0 ≤ q.v 1 * Real.cos (3 * Real.pi / 8) := by
    rw [hc_sum, hv1_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hbox0 k.1, one_mul]
    have hterm := mul_le_mul_of_nonneg_left (hc_pt k.2.2)
      (mul_nonneg (hlam0 k) (hbox1_nonneg k.2.1))
    linarith
  have hw1_sq : q.v 1 ^ 2 ≤ q.w 1 := (hq.2.1 1).2.2.sq_le
  have hv1_bds := hq.2.2.2.2.1 1
  dsimp [twoBusGapNetwork] at hv1_bds
  have hsq_id : Real.cos (3 * Real.pi / 8) ^ 2 + Real.sin (3 * Real.pi / 8) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcos_mul : Real.cos (3 * Real.pi / 8) * (q.v 1 ^ 2 - (1 - Real.cos (3 * Real.pi / 8))) ≤
      Real.cos (3 * Real.pi / 8) * q.cTilde 0 :=
    mul_le_mul_of_nonneg_left (by linarith [hc_rel, hw1_sq]) hcb.1.le
  have h1 : Real.cos (3 * Real.pi / 8) * (q.v 1 ^ 2 - (1 - Real.cos (3 * Real.pi / 8))) +
      Real.sin (3 * Real.pi / 8) * Real.sin (3 * Real.pi / 8) ≤ q.v 1 := by
    rw [hs_eq] at hcomb_half
    linarith [hcomb_half, hcos_mul]
  have hprod_lo : (q.v 1 - 1) * (Real.cos (3 * Real.pi / 8) * (q.v 1 + 1) - 1) ≤ 0 := by
    have hlin : (q.v 1 - 1) * (Real.cos (3 * Real.pi / 8) * (q.v 1 + 1) - 1) ≤
        (Real.cos (3 * Real.pi / 8) * (q.v 1 ^ 2 - (1 - Real.cos (3 * Real.pi / 8))) +
          Real.sin (3 * Real.pi / 8) * Real.sin (3 * Real.pi / 8) - q.v 1) := by
      linear_combination -hsq_id
    linarith
  have hfac_neg : Real.cos (3 * Real.pi / 8) * (q.v 1 + 1) - 1 < 0 := by
    have hv1_pos : 0 < q.v 1 + 1 := by linarith [hv1_bds.1]
    have hmul : Real.cos (3 * Real.pi / 8) * (q.v 1 + 1) < (2 / 5) * (q.v 1 + 1) :=
      mul_lt_mul_of_pos_right hcb.2.1 hv1_pos
    linarith [hv1_bds.2]
  have hv1_ge_one : 1 ≤ q.v 1 := by
    by_contra hlt
    push Not at hlt
    have hpos_prod : 0 < (q.v 1 - 1) * (Real.cos (3 * Real.pi / 8) * (q.v 1 + 1) - 1) :=
      mul_pos_of_neg_of_neg (by linarith) hfac_neg
    linarith
  have hprod_hi : (q.v 1 - 1) * (q.v 1 + 1 - Real.cos (3 * Real.pi / 8)) ≤ 0 := by
    have h1 :
        q.v 1 ^ 2 - (1 - Real.cos (3 * Real.pi / 8)) ≤ q.v 1 * Real.cos (3 * Real.pi / 8) := by
      linarith [hcomb_c, hc_rel, hw1_sq]
    linarith
  have hfac_pos : 0 < q.v 1 + 1 - Real.cos (3 * Real.pi / 8) := by linarith [hcb.2.1]
  have hv1_le_one : q.v 1 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpos_prod : 0 < (q.v 1 - 1) * (q.v 1 + 1 - Real.cos (3 * Real.pi / 8)) :=
      mul_pos (by linarith) hfac_pos
    linarith
  have hv1_one : q.v 1 = 1 := le_antisymm hv1_le_one hv1_ge_one
  have hc_le : q.cTilde 0 ≤ Real.cos (3 * Real.pi / 8) := by simpa [hv1_one] using hcomb_c
  have hobj : lrqcObjective twoBusGapNetwork 0 q = q.pg 0 := by
    simp [lrqcObjective_def, twoBusGapNetwork, unrotP_apply]
  rw [hobj, hpS_eq, hflow.1, hw0]
  linarith [hc_le]

private lemma twoBusGap_qc_witness :
    ∃ qQC : QCRelaxationPoint (Fin 2) (Fin 1) (Fin 1),
      IsQCFeasible twoBusGapNetwork qQC ∧
      qcObjective twoBusGapNetwork qQC < 1 - Real.cos (3 * Real.pi / 8) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcb := cos_three_pi_div_eight_bounds
  let cMax := Optimization.qcCosMax (3 * Real.pi / 8) (Real.pi / 2)
  let cMin := Optimization.qcCosMin (3 * Real.pi / 8) (Real.pi / 2)
  let sMax := Optimization.qcSinMax (3 * Real.pi / 8) (Real.pi / 2)
  let sMin := Optimization.qcSinMin (3 * Real.pi / 8) (Real.pi / 2)
  have hcMin_eq : cMin = 0 := by
    simp only [cMin, Optimization.qcCosMin_def, Real.cos_pi_div_two]
    exact min_eq_right hcb.1.le
  have hcMax_eq : cMax = 7 / 16 := by
    have hneg_cond : ¬ (3 * Real.pi / 8 ≤ 0 ∧ 0 ≤ Real.pi / 2) := fun h ↦ by linarith [h.1]
    have hpos_cond : 0 < 3 * Real.pi / 8 := by positivity
    rw [show cMax = Optimization.qcCosMax (3 * Real.pi / 8) (Real.pi / 2) from rfl,
      Optimization.qcCosMax_def, ite_eq_right_iff.mpr fun h ↦ absurd h hneg_cond,
      ite_eq_left_iff.mpr fun h ↦ absurd hpos_cond h]
    have hmax : max |3 * Real.pi / 8| |Real.pi / 2| = Real.pi / 2 := by
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact max_eq_right (by linarith)
    rw [hmax, Real.cos_pi_div_two]
    have hne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  have hsMin_eq : sMin = Real.sin (3 * Real.pi / 8) := by
    have hneg_cond : ¬ (3 * Real.pi / 8 ≤ 0 ∧ 0 ≤ Real.pi / 2) := fun h ↦ by linarith [h.1]
    rw [show sMin = Optimization.qcSinMin (3 * Real.pi / 8) (Real.pi / 2) from rfl,
      Optimization.qcSinMin_def, ite_eq_right_iff.mpr fun h ↦ absurd h hneg_cond]
  have hsMax_eq : sMax = 1 := by
    have hneg_cond : ¬ (3 * Real.pi / 8 ≤ 0 ∧ 0 ≤ Real.pi / 2) := fun h ↦ by linarith [h.1]
    rw [show sMax = Optimization.qcSinMax (3 * Real.pi / 8) (Real.pi / 2) from rfl,
      Optimization.qcSinMax_def, ite_eq_right_iff.mpr fun h ↦ absurd h hneg_cond,
      Real.sin_pi_div_two]
  let cVal : ℝ := Real.cos (3 * Real.pi / 8) + 1 / 32
  have hcVal_bds : cMin ≤ cVal ∧ cVal ≤ cMax := by
    rw [hcMin_eq, hcMax_eq]
    exact ⟨by dsimp [cVal]; linarith [hcb.1], by dsimp [cVal]; linarith [hcb.2.1]⟩
  have hc_lt : cMin < cMax := by rw [hcMin_eq, hcMax_eq]; norm_num
  let w0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let w1 : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let αC : Fin 2 → ℝ := fun r ↦ if r = 0 then (cMax - cVal) / (cMax - cMin)
    else (cVal - cMin) / (cMax - cMin)
  let αS : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 else 0
  have hw0_1 : ∑ i, w0 i = 1 := by simp [w0]
  have hw1_1 : ∑ j, w1 j = 1 := by simp [w1]
  have hαC_1 : ∑ r, αC r = 1 := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hne : cMax - cMin ≠ 0 := (sub_pos.mpr hc_lt).ne'
    simp only [αC, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp; ring
  have hαS_1 : ∑ r, αS r = 1 := by simp [αS]
  have hw0_x : ∑ i, w0 i * Optimization.boxEndpoint 1 1 i = 1 := by simp [w0]
  have hw1_x : ∑ j, w1 j * Optimization.boxEndpoint (1 / 2) (3 / 2) j = 1 := by
    simp [w1, Fin.sum_univ_two]; norm_num
  have hαC_x : ∑ r, αC r * Optimization.boxEndpoint cMin cMax r = cVal := by
    rw [Fin.sum_univ_two, Optimization.boxEndpoint_zero, Optimization.boxEndpoint_one]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hne : cMax - cMin ≠ 0 := (sub_pos.mpr hc_lt).ne'
    simp only [αC, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
    field_simp; ring
  have hαS_x : ∑ r, αS r * Optimization.boxEndpoint sMin sMax r = Real.sin (3 * Real.pi / 8) := by
    simp [αS, hsMin_eq]
  let qQC : QCRelaxationPoint (Fin 2) (Fin 1) (Fin 1) :=
    { pg := fun _ ↦ 1 - cVal
      qg := fun _ ↦ -Real.sin (3 * Real.pi / 8)
      v := fun _ ↦ 1
      θ := fun i ↦ if i = 0 then 0 else -(3 * Real.pi / 8)
      w := fun i ↦ if i = 0 then 1 else 33 / 32
      pSend := fun _ ↦ 1 - cVal
      qSend := fun _ ↦ -Real.sin (3 * Real.pi / 8)
      pRecv := fun _ ↦ 1 - Real.cos (3 * Real.pi / 8)
      qRecv := fun _ ↦ Real.sin (3 * Real.pi / 8)
      c := fun _ ↦ cVal
      s := fun _ ↦ Real.sin (3 * Real.pi / 8)
      cLift := fun _ ↦ cVal
      sLift := fun _ ↦ Real.sin (3 * Real.pi / 8)
      ell := fun _ ↦ 1 + 33 / 32 - 2 * cVal
      mu := fun _ k ↦ w0 k.1 * w1 k.2.1 * αC k.2.2
      gamma := fun _ k ↦ w0 k.1 * w1 k.2.1 * αS k.2.2 }
  refine ⟨qQC, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp [busGenSum_def, busSendSum_def, busRecvSum_def, twoBusGapNetwork, qQC]
    · intro i
      fin_cases i <;>
      · refine ⟨by norm_num [qQC, twoBusGapNetwork], by norm_num [qQC, twoBusGapNetwork], ?_⟩
        rw [Optimization.isQuadEnvelope_iff]
        dsimp [qQC, twoBusGapNetwork]
        norm_num
    · intro r hr; rw [Finset.mem_singleton.mp hr]; rfl
    · intro k; fin_cases k
      dsimp [qQC, twoBusGapNetwork, cVal]
      exact ⟨by linarith [hcb.2.1], by linarith [hcb.1],
        by linarith [Real.sin_le_one (3 * Real.pi / 8)], by linarith [hcb.2.2]⟩
    · intro i; fin_cases i <;> norm_num [qQC, twoBusGapNetwork]
    · intro e; fin_cases e
      simp only [qcThetaDiff_apply, qQC, twoBusGapNetwork]
      norm_num; linarith
    · intro e; fin_cases e
      dsimp [qQC, twoBusGapNetwork, cVal]
      rw [Real.cos_zero, Real.sin_zero]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · intro e; fin_cases e
      dsimp [qQC, twoBusGapNetwork, cVal]
      have hsq : Real.cos (3 * Real.pi / 8) ^ 2 + Real.sin (3 * Real.pi / 8) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      constructor <;> nlinarith [hcb.1, hcb.2.1]
    · intro e
      have hcos_env : Optimization.InQCCosEnvelope (3 * Real.pi / 8) (Real.pi / 2)
          (3 * Real.pi / 8) cVal := by
        rw [Optimization.inQCCosEnvelope_iff]
        have hsec : ((Real.cos (Real.pi / 2) - Real.cos (3 * Real.pi / 8)) /
            (Real.pi / 2 - 3 * Real.pi / 8)) * (3 * Real.pi / 8 - 3 * Real.pi / 8) +
            Real.cos (3 * Real.pi / 8) = Real.cos (3 * Real.pi / 8) := by simp
        have hcap : 1 - ((1 - Real.cos (max |3 * Real.pi / 8| |Real.pi / 2|)) /
            (max |3 * Real.pi / 8| |Real.pi / 2|) ^ 2) * (3 * Real.pi / 8) ^ 2 = cMax := by
          have hmax : max |3 * Real.pi / 8| |Real.pi / 2| = Real.pi / 2 := by
            rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
            exact max_eq_right (by linarith)
          rw [hmax, Real.cos_pi_div_two, hcMax_eq]
          have hne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp; norm_num
        rw [hsec, hcap]
        exact ⟨by dsimp [cVal]; norm_num, hcVal_bds.2⟩
      have hsin_env : Optimization.InQCSinEnvelope (3 * Real.pi / 8) (Real.pi / 2)
          (3 * Real.pi / 8) (Real.sin (3 * Real.pi / 8)) :=
        Optimization.sin_mem_inQCSinEnvelope (by linarith) (by linarith) le_rfl
          ⟨le_rfl, by linarith⟩
      have hsum1 : ∀ {h : Fin 2 → ℝ}, (∑ r, h r = 1) →
          ∑ k : Fin 2 × Fin 2 × Fin 2, w0 k.1 * w1 k.2.1 * h k.2.2 = 1 := by
        intro h hh
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hh, mul_one, ← Finset.mul_sum, hw1_1,
          mul_one]
        exact hw0_1
      have hmu_eq : ∀ i j r, qQC.mu e (i, j, r) = w0 i * w1 j * αC r := fun _ _ _ ↦ rfl
      have hgamma_eq : ∀ i j r, qQC.gamma e (i, j, r) = w0 i * w1 j * αS r := fun _ _ _ ↦ rfl
      refine ⟨?_, ?_, ?_, hsum1 hαC_1, ?_, ?_, hsum1 hαS_1, ?_, ?_⟩
      · simpa [qQC, twoBusGapNetwork, qcThetaDiff_apply] using hcos_env
      · simpa [qQC, twoBusGapNetwork, qcThetaDiff_apply] using hsin_env
      · rintro ⟨k1, k21, k22⟩
        refine mul_nonneg (mul_nonneg ?_ ?_) ?_
        · fin_cases k1 <;> norm_num [w0]
        · norm_num [w1]
        · fin_cases k22 <;> dsimp [αC]
          · exact div_nonneg (sub_nonneg.mpr hcVal_bds.2) (sub_pos.mpr hc_lt).le
          · exact div_nonneg (sub_nonneg.mpr hcVal_bds.1) (sub_pos.mpr hc_lt).le
      · simpa [qQC, twoBusGapNetwork, one_mul] using
          Optimization.trilinearBoxVertex_factorized_sum hw0_1 hw1_1 hαC_1 hw0_x hw1_x hαC_x
      · rintro ⟨k1, k21, k22⟩
        refine mul_nonneg (mul_nonneg ?_ ?_) ?_
        · fin_cases k1 <;> norm_num [w0]
        · norm_num [w1]
        · fin_cases k22 <;> norm_num [αS]
      · simpa [qQC, twoBusGapNetwork, one_mul] using
          Optimization.trilinearBoxVertex_factorized_sum hw0_1 hw1_1 hαS_1 hw0_x hw1_x hαS_x
      · exact Optimization.trilinearBox_marginal_linking_eq_zero _ _ _ _
          hmu_eq hgamma_eq hαC_1 hαS_1
    · intro e; fin_cases e
      dsimp [qQC, twoBusGapNetwork, cVal]
      have hsq : Real.cos (3 * Real.pi / 8) ^ 2 + Real.sin (3 * Real.pi / 8) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      refine ⟨?_, by ring⟩
      have hdiff : (1 - (Real.cos (3 * Real.pi / 8) + 1 / 32)) ^ 2 +
          (-Real.sin (3 * Real.pi / 8)) ^ 2 =
          (1 + 33 / 32 - 2 * (Real.cos (3 * Real.pi / 8) + 1 / 32)) -
          ((1 - 2 * Real.cos (3 * Real.pi / 8)) / 32 - 1 / 1024) := by
        linear_combination hsq
      rw [one_mul, hdiff]
      linarith [hcb.2.1]
  · simp only [qcObjective_def, twoBusGapNetwork, qQC, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, zero_mul, zero_add, one_mul, add_zero, cVal]
    linarith

/-- **Zero-gap LRQC exactness vs. strict QC gap on `twoBusGapNetwork`**:
1. `twoBusGapNetwork` is well-formed and `twoBusGapACPoint` is AC OPF feasible with objective
   `1 - cos(3π / 8)`.
2. For every `0 < nSeg`, `0 < nTan` and every LRQC-feasible point `q` at `ψ = 0`,
   `1 - cos(3π / 8) ≤ lrqcObjective twoBusGapNetwork 0 q` (achieved with zero gap by
   `liftACToLRQC`).
3. There exists a QC-feasible point `qQC` strictly below the AC/LRQC optimum:
   `qcObjective twoBusGapNetwork qQC = 1 - cos(3π / 8) - 1 / 32 < 1 - cos(3π / 8)`. -/
theorem exampleTwoBusLRQC_exact_zero_gap_vs_qc_strict_gap :
    twoBusGapNetwork.IsWellFormed ∧
    IsACOPFFeasible twoBusGapNetwork twoBusGapACPoint ∧
    acObjective twoBusGapNetwork twoBusGapACPoint = 1 - Real.cos (3 * Real.pi / 8) ∧
    (∀ (nSeg nTan : ℕ), 0 < nSeg → 0 < nTan →
      ∀ q : LRQCPoint (Fin 2) (Fin 1) (Fin 1) nSeg,
        IsLRQCFeasible twoBusGapNetwork 0 nSeg nTan q →
        1 - Real.cos (3 * Real.pi / 8) ≤ lrqcObjective twoBusGapNetwork 0 q) ∧
    (∃ qQC : QCRelaxationPoint (Fin 2) (Fin 1) (Fin 1),
      IsQCFeasible twoBusGapNetwork qQC ∧
      qcObjective twoBusGapNetwork qQC < 1 - Real.cos (3 * Real.pi / 8)) :=
  ⟨twoBusGap_isWellFormed, twoBusGap_isACOPFFeasible,
    by simp [acObjective_def, twoBusGapNetwork, twoBusGapACPoint],
    twoBusGap_lrqc_lb, twoBusGap_qc_witness⟩

end TighteningAndSeparation

end Papers.arxiv_2310_14463
