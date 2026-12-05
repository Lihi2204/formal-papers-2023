module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import Papers.arxiv_2304_00488.CriticalPoints
public import Papers.arxiv_2304_00488.ConstrainedMin

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum

/-!
# Saddle-to-Saddle Algorithm and Well-Definedness

This module formalizes Algorithm 1 (`alg:algo`, `Sections/intuition.tex`) and Proposition 6
(`lemma:alg_defined`, `Appendix/appendix.tex` Section D.1) from Scott Pesme and Nicolas Flammarion,
*Saddle-to-Saddle Dynamics in Diagonal Linear Networks* (`arXiv:2304.00488v1`):

- Active coordinate set `activeSet`, hitting time `coordHitTime`, and step gap `stepGap`
  (`stepGap_pos`, `stepGap_eq_sInf`).
- State trace `S2SState`, `s2sState`, loop invariants `s2sState_invariants`, strict loss decrease
  `s2sState_step_strictMono`, stopping step `s2sNumSteps`, and Proposition 6
  (`s2s_terminates_and_props`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00488

open Filter Finset Matrix Metric Set Topology Real
open scoped BigOperators InnerProductSpace

/-! ### 1. Active Coordinates, Hitting Times, and Step Gap -/

/-- Set of coordinates with nonzero gradient `𝒜 = {j ∈ [d] | ∇L(β)_j ≠ 0}`. -/
def activeSet {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) := by
  classical exact Finset.univ.filter fun j ↦ quadGrad X y β j ≠ 0

@[simp]
theorem mem_activeSet_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    j ∈ activeSet X y β ↔ quadGrad X y β j ≠ 0 := by
  classical simp [activeSet]

/-- `activeSet X y β` is nonempty iff `quadGrad X y β ≠ 0`. -/
theorem activeSet_nonempty_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    (activeSet X y β).Nonempty ↔ quadGrad X y β ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩ h0
    rw [mem_activeSet_iff, h0, PiLp.zero_apply] at hj
    exact hj rfl
  · intro hne
    by_contra hempty
    apply hne
    ext j
    by_contra hj
    exact hempty ⟨j, (mem_activeSet_iff X y β j).2 hj⟩

/-- Time `(1 + sign(g) * s) / |g|` required for `s - δ * g` to hit `±1`. -/
def coordHitTime (g s : ℝ) : ℝ :=
  (1 + Real.sign g * s) / |g|

/-- Definitional equality for `coordHitTime`. -/
theorem coordHitTime_def (g s : ℝ) : coordHitTime g s = (1 + Real.sign g * s) / |g| :=
  rfl

private lemma coordHitTime_pos {g s : ℝ} (hg : g ≠ 0) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hkkt : (s = 1 → 0 ≤ g) ∧ (s = -1 → g ≤ 0)) :
    0 < coordHitTime g s := by
  rw [coordHitTime_def]
  refine div_pos ?_ (abs_pos.2 hg)
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · rw [Real.sign_of_neg hneg]
    have hlt1 : s < 1 := lt_of_le_of_ne hs.2 (fun h1 ↦ absurd (hkkt.1 h1) (not_le.2 hneg))
    linarith
  · rw [Real.sign_of_pos hpos]
    have hgt_m1 : -1 < s :=
      lt_of_le_of_ne hs.1 (fun hm1 ↦ absurd (hkkt.2 hm1.symm) (not_le.2 hpos))
    linarith

/-- Evaluates `s - coordHitTime g s * g` as `-Real.sign g` when `g ≠ 0`. -/
theorem sub_coordHitTime_mul_eq {g s : ℝ} (hg : g ≠ 0) :
    s - coordHitTime g s * g = -Real.sign g := by
  rw [coordHitTime_def]
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    field_simp [hneg.ne]; ring
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
    field_simp [hpos.ne']; ring

private lemma sub_mul_mem_Icc_of_le_coordHitTime {g s δ : ℝ} (hg : g ≠ 0)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ coordHitTime g s) :
    s - δ * g ∈ Icc (-1 : ℝ) 1 := by
  have hhit := sub_coordHitTime_mul_eq (s := s) hg
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · rw [Real.sign_of_neg hneg] at hhit
    have hle1 : s - δ * g ≤ s - coordHitTime g s * g := by nlinarith [hδ_le, hneg]
    exact ⟨by nlinarith [hs.1, hδ_nn, hneg], by linarith⟩
  · rw [Real.sign_of_pos hpos] at hhit
    have hge_m1 : s - coordHitTime g s * g ≤ s - δ * g := by nlinarith [hδ_le, hpos]
    exact ⟨by linarith, by nlinarith [hs.2, hδ_nn, hpos]⟩

private lemma eq_coordHitTime_of_sub_mul_eq_pm_one {g s δ : ℝ} (hg : g ≠ 0)
    (hs : s ∈ Icc (-1 : ℝ) 1) (hδ_pos : 0 < δ) (hpm : s - δ * g = 1 ∨ s - δ * g = -1) :
    δ = coordHitTime g s := by
  rw [coordHitTime_def]
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    rcases hpm with h1 | hm1
    · field_simp [hneg.ne]; linarith
    · exfalso; nlinarith [hs.1, hδ_pos, hneg]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
    rcases hpm with h1 | hm1
    · exfalso; nlinarith [hs.2, hδ_pos, hpos]
    · field_simp [hpos.ne']; linarith

/-- Step gap `Δ` at state `(β, s)`: minimum hitting time over `activeSet X y β`
(and `0` when `quadGrad X y β = 0`). -/
noncomputable def stepGap {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β s : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if h : (activeSet X y β).Nonempty then
    (activeSet X y β).inf' h (fun j ↦ coordHitTime (quadGrad X y β j) (s j))
  else 0

/-- Definitional equality for `stepGap`. -/
theorem stepGap_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β s : EuclideanSpace ℝ (Fin d)) :
    stepGap X y β s =
      by classical exact if h : (activeSet X y β).Nonempty then
          (activeSet X y β).inf' h (fun j ↦ coordHitTime (quadGrad X y β j) (s j))
        else 0 :=
  rfl

/-- Upper bound `stepGap X y β s ≤ coordHitTime (quadGrad X y β j) (s j)` for any active `j`. -/
theorem stepGap_le_coordHitTime {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β s : EuclideanSpace ℝ (Fin d))
    {j : Fin d} (hj : quadGrad X y β j ≠ 0) :
    stepGap X y β s ≤ coordHitTime (quadGrad X y β j) (s j) := by
  classical
  have hj_act : j ∈ activeSet X y β := (mem_activeSet_iff X y β j).2 hj
  have hne : (activeSet X y β).Nonempty := ⟨j, hj_act⟩
  rw [stepGap_def, dite_eq_left hne]
  exact Finset.inf'_le _ hj_act

/-- Feasibility of `s - δ • quadGrad X y β` in `[-1, 1]^d` for `0 ≤ δ ≤ stepGap X y β s`. -/
theorem sub_step_mem_Icc_of_le_stepGap {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {β s : EuclideanSpace ℝ (Fin d)}
    (hs : ∀ j, s j ∈ Icc (-1 : ℝ) 1) {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ stepGap X y β s) :
    ∀ j : Fin d, (s - δ • quadGrad X y β) j ∈ Icc (-1 : ℝ) 1 := by
  intro j
  change s j - δ * quadGrad X y β j ∈ Icc (-1 : ℝ) 1
  by_cases hj : quadGrad X y β j = 0
  · rw [hj, mul_zero, sub_zero]; exact hs j
  · exact sub_mul_mem_Icc_of_le_coordHitTime hj (hs j) hδ_nn
      (hδ_le.trans (stepGap_le_coordHitTime X y β s hj))

/-- Whenever `quadGrad X y β ≠ 0`, `s ∈ [-1, 1]^d`, and KKT boundary signs hold,
`stepGap X y β s` is strictly positive. -/
theorem stepGap_pos {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {β s : EuclideanSpace ℝ (Fin d)}
    (hgrad : quadGrad X y β ≠ 0) (hs : ∀ j, s j ∈ Icc (-1 : ℝ) 1)
    (hkkt : ∀ j, (s j = 1 → 0 ≤ quadGrad X y β j) ∧ (s j = -1 → quadGrad X y β j ≤ 0)) :
    0 < stepGap X y β s := by
  classical
  have hne : (activeSet X y β).Nonempty := (activeSet_nonempty_iff X y β).2 hgrad
  rw [stepGap_def, dite_eq_left hne, Finset.lt_inf'_iff]
  intro j hj
  exact coordHitTime_pos ((mem_activeSet_iff X y β j).1 hj) (hs j) (hkkt j)

/-- Characterization of `stepGap X y β s` as the infimum of positive hitting times, together with
nonemptiness, boundedness below, feasibility of `s - Δ • ∇L(β)`, and existence of a hitting
coordinate `j₀ ∈ activeSet X y β`. -/
theorem stepGap_eq_sInf {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {β s : EuclideanSpace ℝ (Fin d)}
    (hgrad : quadGrad X y β ≠ 0) (hs : ∀ j, s j ∈ Icc (-1 : ℝ) 1)
    (hkkt : ∀ j, (s j = 1 → 0 ≤ quadGrad X y β j) ∧ (s j = -1 → quadGrad X y β j ≤ 0)) :
    let H : Set ℝ :=
      {δ : ℝ | 0 < δ ∧ ∃ j ∈ activeSet X y β,
        s j - δ * quadGrad X y β j = 1 ∨ s j - δ * quadGrad X y β j = -1}
    H.Nonempty ∧ BddBelow H ∧ stepGap X y β s = sInf H ∧
      (∀ j : Fin d, (s - stepGap X y β s • quadGrad X y β) j ∈ Icc (-1 : ℝ) 1) ∧
      (∃ j₀ ∈ activeSet X y β,
        (s - stepGap X y β s • quadGrad X y β) j₀ = 1 ∨
          (s - stepGap X y β s • quadGrad X y β) j₀ = -1) := by
  classical
  intro H
  have hne : (activeSet X y β).Nonempty := (activeSet_nonempty_iff X y β).2 hgrad
  have hΔ_pos : 0 < stepGap X y β s := stepGap_pos hgrad hs hkkt
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun j ↦ coordHitTime (quadGrad X y β j) (s j))
  have hΔ_eq_j₀ : stepGap X y β s = coordHitTime (quadGrad X y β j₀) (s j₀) := by
    rw [stepGap_def, dite_eq_left hne, hj₀_eq]
  have hj₀_grad : quadGrad X y β j₀ ≠ 0 := (mem_activeSet_iff X y β j₀).1 hj₀_mem
  have hj₀_hit : s j₀ - stepGap X y β s * quadGrad X y β j₀ = 1 ∨
      s j₀ - stepGap X y β s * quadGrad X y β j₀ = -1 := by
    rw [hΔ_eq_j₀, sub_coordHitTime_mul_eq (s := s j₀) hj₀_grad]
    rcases lt_or_gt_of_ne hj₀_grad with hn | hp
    · left; rw [Real.sign_of_neg hn]; norm_num
    · right; rw [Real.sign_of_pos hp]
  have hΔ_mem : stepGap X y β s ∈ H := ⟨hΔ_pos, j₀, hj₀_mem, hj₀_hit⟩
  have hΔ_lb : ∀ δ ∈ H, stepGap X y β s ≤ δ := by
    rintro δ ⟨hδ_pos, j, hj_mem, hj_pm⟩
    have hj_grad : quadGrad X y β j ≠ 0 := (mem_activeSet_iff X y β j).1 hj_mem
    have hδ_eq := eq_coordHitTime_of_sub_mul_eq_pm_one hj_grad (hs j) hδ_pos hj_pm
    rw [hδ_eq, stepGap_def, dite_eq_left hne]
    exact Finset.inf'_le _ hj_mem
  refine ⟨⟨stepGap X y β s, hΔ_mem⟩, ⟨stepGap X y β s, hΔ_lb⟩,
    le_antisymm (le_csInf ⟨stepGap X y β s, hΔ_mem⟩ hΔ_lb)
      (csInf_le ⟨stepGap X y β s, hΔ_lb⟩ hΔ_mem),
    sub_step_mem_Icc_of_le_stepGap hs hΔ_pos.le le_rfl, ⟨j₀, hj₀_mem, ?_⟩⟩
  simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hj₀_hit

/-! ### 2. Algorithm 1 State Trace and Proposition 6 (`lemma:alg_defined`) -/

/-- State `(t, β, s)` of Algorithm 1 (`alg:algo`). -/
@[ext]
structure S2SState (d : ℕ) where
  /-- Current jump time `t_k`. -/
  t : ℝ
  /-- Current saddle vector `β_k ∈ ℝ^d`. -/
  β : EuclideanSpace ℝ (Fin d)
  /-- Current integrated negative-gradient state `s_k ∈ [-1, 1]^d`. -/
  s : EuclideanSpace ℝ (Fin d)

/-- Recursive trace `(t_k, β_k, s_k)` generated by Algorithm 1 (`alg:algo`), stabilizing once
`quadGrad X y β_k = 0`. -/
noncomputable def s2sState {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℕ → S2SState d
  | 0 => ⟨0, 0, 0⟩
  | k + 1 =>
    let st := s2sState X y k
    if quadGrad X y st.β = 0 then st
    else
      let Δ := stepGap X y st.β st.s
      let s' := st.s - Δ • quadGrad X y st.β
      let β' := constrainedQuadMin X y s'
      ⟨st.t + Δ, β', s'⟩

@[simp]
theorem s2sState_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    s2sState X y 0 = ⟨0, 0, 0⟩ :=
  rfl

/-- Unfolding equation for `s2sState` at `k + 1`. -/
theorem s2sState_succ {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    s2sState X y (k + 1) =
      let st := s2sState X y k
      if quadGrad X y st.β = 0 then st
      else
        let Δ := stepGap X y st.β st.s
        let s' := st.s - Δ • quadGrad X y st.β
        let β' := constrainedQuadMin X y s'
        ⟨st.t + Δ, β', s'⟩ :=
  rfl

/-- Loop invariants maintained at every step `k` of Algorithm 1 under `GeneralPosition X`. -/
theorem s2sState_invariants {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 ≤ (s2sState X y k).t ∧
      inRowSpan X (s2sState X y k).s ∧
      (∀ j : Fin d, (s2sState X y k).s j ∈ Icc (-1 : ℝ) 1) ∧
      LinearIndependent ℝ (fun j : equicorrSet (s2sState X y k).s ↦ matrixCol X j) ∧
      (equicorrSet (s2sState X y k).s).card ≤ min n d ∧
      (s2sState X y k).β ∈ algConstraintSet (s2sState X y k).s ∧
      IsMinOn (quadLoss X y) (algConstraintSet (s2sState X y k).s) (s2sState X y k).β ∧
      (s2sState X y k).s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) (s2sState X y k).β ∧
      EuclideanSpace.l0Norm (s2sState X y k).β ≤ min n d ∧
      IsMinOn (quadLoss X y)
        {β' : EuclideanSpace ℝ (Fin d) | ∀ j, (s2sState X y k).β j = 0 → β' j = 0}
        (s2sState X y k).β := by
  induction k with
  | zero =>
    have hempty : equicorrSet (0 : EuclideanSpace ℝ (Fin d)) = ∅ := by ext j; simp
    have hli0 : LinearIndependent ℝ (fun j : equicorrSet (0 : EuclideanSpace ℝ (Fin d)) ↦
        matrixCol X j) := by
      have : IsEmpty (equicorrSet (0 : EuclideanSpace ℝ (Fin d))) := by
        rw [hempty]; infer_instance
      exact linearIndependent_empty_type
    have hmin0 : IsMinOn (quadLoss X y) (algConstraintSet (0 : EuclideanSpace ℝ (Fin d))) 0 := by
      intro β hβ
      have hb0 : β = 0 := by
        ext j; exact ((mem_algConstraintSet_iff 0 β).1 hβ j).2.2 (by norm_num) (by norm_num)
      rw [hb0]; exact le_rfl
    have hsupp0 : IsMinOn (quadLoss X y)
        {β' : EuclideanSpace ℝ (Fin d) | ∀ j, (0 : EuclideanSpace ℝ (Fin d)) j = 0 → β' j = 0}
        0 := by
      intro β hβ
      have hb0 : β = 0 := by ext j; exact hβ j (by simp)
      rw [hb0]; exact le_rfl
    refine ⟨le_rfl, inRowSpan_zero X, fun _ ↦ ⟨by norm_num, by norm_num⟩, hli0,
      by simp [hempty], zero_mem_algConstraintSet 0, hmin0,
      mem_subdifferential_l1Norm_of_mem_algConstraintSet (fun _ ↦ ⟨by norm_num, by norm_num⟩)
        (zero_mem_algConstraintSet 0),
      by simp, hsupp0⟩
  | succ k ih =>
    rcases ih with ⟨ht_nn, hrow, hs_Icc, hli, hcard, hmem, hmin, hsub, hl0, hsupp⟩
    rw [s2sState_succ]
    dsimp only
    by_cases hgrad : quadGrad X y (s2sState X y k).β = 0
    · rw [ite_eq_left hgrad]
      exact ⟨ht_nn, hrow, hs_Icc, hli, hcard, hmem, hmin, hsub, hl0, hsupp⟩
    · rw [ite_eq_right hgrad]
      set st := s2sState X y k
      set Δ := stepGap X y st.β st.s
      set s' := st.s - Δ • quadGrad X y st.β
      set β' := constrainedQuadMin X y s'
      have hkkt := ((isMinOn_algConstraintSet_iff_kkt X y st.s st.β).1 ⟨hmem, hmin⟩).2
      have hΔ_pos : 0 < Δ := stepGap_pos hgrad hs_Icc fun j ↦ ⟨(hkkt j).1, (hkkt j).2.1⟩
      have hrow' : inRowSpan X s' := by
        change inRowSpan X (st.s - Δ • quadGrad X y st.β)
        rw [sub_eq_add_neg]
        exact inRowSpan_add X hrow (neg_smul_quadGrad_inRowSpan X y st.β Δ)
      have hs'_Icc : ∀ j : Fin d, s' j ∈ Icc (-1 : ℝ) 1 :=
        sub_step_mem_Icc_of_le_stepGap hs_Icc hΔ_pos.le le_rfl
      obtain ⟨hli', hcard'⟩ := linearIndependent_equicorrSet_of_generalPosition hgp hrow'
      obtain ⟨hmem', hmin'⟩ := constrainedQuadMin_mem_and_isMinOn X y hli'
      have hl0' : EuclideanSpace.l0Norm β' ≤ min n d := by
        classical
        have hsub_set : (Finset.univ.filter fun j : Fin d ↦ β' j ≠ 0) ⊆ equicorrSet s' := by
          intro j hj
          by_contra hnot
          exact (Finset.mem_filter.1 hj).2 (eq_zero_of_notMem_equicorrSet hmem' hnot)
        rw [EuclideanSpace.l0Norm_def]
        exact (Finset.card_le_card hsub_set).trans hcard'
      exact ⟨add_nonneg ht_nn hΔ_pos.le, hrow', hs'_Icc, hli', hcard', hmem', hmin',
        mem_subdifferential_l1Norm_of_mem_algConstraintSet hs'_Icc hmem', hl0',
        (isMinOn_algConstraintSet_implies_isMinOn_supp X y hmem' hmin').1⟩

/-- Strict progress of `t` and strict decrease of `quadLoss` whenever `quadGrad X y β_k ≠ 0`
(regardless of how many coordinates simultaneously hit `±1`). -/
theorem s2sState_step_strictMono {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hgrad : quadGrad X y (s2sState X y k).β ≠ 0) :
    0 < stepGap X y (s2sState X y k).β (s2sState X y k).s ∧
      (s2sState X y k).t < (s2sState X y (k + 1)).t ∧
      quadLoss X y (s2sState X y (k + 1)).β < quadLoss X y (s2sState X y k).β := by
  rcases s2sState_invariants hgp y k with ⟨_, hrow, hs_Icc, _, _, hmem, hmin, _, _, _⟩
  have hkkt := ((isMinOn_algConstraintSet_iff_kkt X y (s2sState X y k).s
    (s2sState X y k).β).1 ⟨hmem, hmin⟩).2
  have hΔ_pos : 0 < stepGap X y (s2sState X y k).β (s2sState X y k).s :=
    stepGap_pos hgrad hs_Icc fun j ↦ ⟨(hkkt j).1, (hkkt j).2.1⟩
  have hgap := stepGap_eq_sInf hgrad hs_Icc fun j ↦ ⟨(hkkt j).1, (hkkt j).2.1⟩
  obtain ⟨j₀, hj₀_act, hj₀_hit⟩ := hgap.2.2.2.2
  have hsucc := s2sState_succ X y k
  dsimp only at hsucc
  rw [ite_eq_right hgrad] at hsucc
  set st := s2sState X y k
  set Δ := stepGap X y st.β st.s
  set s' := st.s - Δ • quadGrad X y st.β
  set β' := constrainedQuadMin X y s'
  have ht_lt : st.t < (s2sState X y (k + 1)).t := by
    rw [hsucc]; exact lt_add_of_pos_right st.t hΔ_pos
  have hmem_prev : st.β ∈ algConstraintSet s' := by
    rw [mem_algConstraintSet_iff]
    intro j
    by_cases hbj : st.β j = 0
    · simp [hbj]
    · have hg0 : quadGrad X y st.β j = 0 := (hkkt j).2.2 hbj
      have hs'_eq : s' j = st.s j := by
        change st.s j - Δ * quadGrad X y st.β j = st.s j
        rw [hg0, mul_zero, sub_zero]
      rw [hs'_eq]
      exact (mem_algConstraintSet_iff st.s st.β).1 hmem j
  have hrow' : inRowSpan X s' := by
    change inRowSpan X (st.s - Δ • quadGrad X y st.β)
    rw [sub_eq_add_neg]
    exact inRowSpan_add X hrow (neg_smul_quadGrad_inRowSpan X y st.β Δ)
  obtain ⟨hli', _⟩ := linearIndependent_equicorrSet_of_generalPosition hgp hrow'
  obtain ⟨_, hmin'⟩ := constrainedQuadMin_mem_and_isMinOn X y hli'
  have hne : β' ≠ st.β := by
    intro heq
    have hmin_prev : IsMinOn (quadLoss X y) (algConstraintSet s') st.β := by
      rw [← heq]; exact hmin'
    have hkkt' := ((isMinOn_algConstraintSet_iff_kkt X y s' st.β).1 ⟨hmem_prev, hmin_prev⟩).2
    have hg_ne := (mem_activeSet_iff X y st.β j₀).1 hj₀_act
    rcases hj₀_hit with h1 | hm1
    · have hgt : 0 < quadGrad X y st.β j₀ := lt_of_le_of_ne ((hkkt' j₀).1 h1) hg_ne.symm
      have hsj_le : st.s j₀ ≤ 1 := (hs_Icc j₀).2
      have hlt1 : s' j₀ < 1 := by
        change st.s j₀ - Δ * quadGrad X y st.β j₀ < 1; nlinarith [hΔ_pos, hgt]
      exact hlt1.ne h1
    · have hlt : quadGrad X y st.β j₀ < 0 := lt_of_le_of_ne ((hkkt' j₀).2.1 hm1) hg_ne
      have hsj_ge : -1 ≤ st.s j₀ := (hs_Icc j₀).1
      have hgt_m1 : -1 < s' j₀ := by
        change -1 < st.s j₀ - Δ * quadGrad X y st.β j₀; nlinarith [hΔ_pos, hlt]
      exact hgt_m1.ne' hm1
  have hlt : quadLoss X y β' < quadLoss X y st.β := by
    refine lt_of_le_of_ne (hmin' hmem_prev) fun heq ↦ hne ?_
    have hmin_prev : IsMinOn (quadLoss X y) (algConstraintSet s') st.β := fun b hb ↦ by
      change quadLoss X y st.β ≤ quadLoss X y b
      rw [← heq]
      exact hmin' hb
    exact (eq_constrainedQuadMin_of_isMinOn X y hli' hmem_prev hmin_prev).symm
  refine ⟨hΔ_pos, ht_lt, ?_⟩
  rw [hsucc]
  exact hlt

private lemma sum_range_min_choose_eq (n d : ℕ) :
    ∑ k ∈ Finset.range (min n d + 1), d.choose k =
      min (2 ^ d) (∑ k ∈ Finset.range (n + 1), d.choose k) := by
  by_cases hnd : n ≤ d
  · rw [min_eq_left hnd]
    have hle : ∑ k ∈ Finset.range (n + 1), d.choose k ≤ 2 ^ d :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnd))).trans_eq
        (Nat.sum_range_choose d)
    exact (min_eq_right hle).symm
  · have hdn : d ≤ n := (not_le.1 hnd).le
    rw [min_eq_right hdn, Nat.sum_range_choose d]
    have hge : 2 ^ d ≤ ∑ k ∈ Finset.range (n + 1), d.choose k :=
      (Nat.sum_range_choose d).symm.trans_le
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hdn)))
    exact (min_eq_left hge).symm

private lemma card_filter_card_le (n d : ℕ) :
    ((Finset.univ : Finset (Finset (Fin d))).filter fun S ↦ S.card ≤ min n d).card =
      min (2 ^ d) (∑ k ∈ Finset.range (n + 1), d.choose k) := by
  classical
  have hpart : ((Finset.univ : Finset (Finset (Fin d))).filter fun S ↦ S.card ≤ min n d) =
      (Finset.range (min n d + 1)).biUnion fun k ↦
        (Finset.univ : Finset (Fin d)).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hle ↦ ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩, fun ⟨k, hk, hcard⟩ ↦ by omega⟩
  rw [hpart, Finset.card_biUnion]
  · simp_rw [Finset.card_powersetCard, Finset.card_fin]
    exact sum_range_min_choose_eq n d
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

private lemma exists_s2s_grad_eq_zero {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ k < min (2 ^ d) (∑ j ∈ Finset.range (n + 1), d.choose j),
      quadGrad X y (s2sState X y k).β = 0 := by
  classical
  set M : ℕ := min (2 ^ d) (∑ j ∈ Finset.range (n + 1), d.choose j)
  by_contra hall
  push Not at hall
  have hstrict : ∀ {a b : ℕ}, a < b → b ≤ M →
      quadLoss X y (s2sState X y b).β < quadLoss X y (s2sState X y a).β := by
    intro a b hab hbM
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep := (s2sState_step_strictMono hgp y (hall b (by omega))).2.2
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hab) with hlt | heq
      · exact hstep.trans (ih hlt (by omega))
      · subst heq; exact hstep
  let suppOf : ℕ → Finset (Fin d) :=
    fun k ↦ Finset.univ.filter fun j : Fin d ↦ (s2sState X y k).β j ≠ 0
  let C : Finset (Finset (Fin d)) :=
    (Finset.univ : Finset (Finset (Fin d))).filter fun S ↦ S.card ≤ min n d
  have hmaps : ∀ k ∈ Finset.range (M + 1), suppOf k ∈ C := fun k _ ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hl0 := (s2sState_invariants hgp y k).2.2.2.2.2.2.2.2.1
    rw [EuclideanSpace.l0Norm_def] at hl0
    exact hl0
  have hinj : Set.InjOn suppOf (Finset.range (M + 1)) := by
    intro a ha b hb hab
    have hsub_of_eq : ∀ {u v : ℕ}, suppOf u = suppOf v →
        ∀ j : Fin d, (s2sState X y u).β j = 0 → (s2sState X y v).β j = 0 := by
      intro u v huv j hj
      by_contra hne
      have : j ∈ suppOf v := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
      rw [← huv, Finset.mem_filter] at this
      exact this.2 hj
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hle : quadLoss X y (s2sState X y a).β ≤ quadLoss X y (s2sState X y b).β :=
        (s2sState_invariants hgp y a).2.2.2.2.2.2.2.2.2 (hsub_of_eq hab)
      linarith [hstrict hlt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))]
    · exact heq
    · have hle : quadLoss X y (s2sState X y b).β ≤ quadLoss X y (s2sState X y a).β :=
        (s2sState_invariants hgp y b).2.2.2.2.2.2.2.2.2 (hsub_of_eq hab.symm)
      linarith [hstrict hgt (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
  have hcard_le := Finset.card_le_card_of_injOn suppOf hmaps hinj
  rw [Finset.card_range, card_filter_card_le n d] at hcard_le
  omega

/-- Number of steps `p` until Algorithm 1 terminates with `∇L(β_p) = 0`. -/
noncomputable def s2sNumSteps {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, quadGrad X y (s2sState X y k).β = 0 then Nat.find h else 0

/-- Definitional equality for `s2sNumSteps`. -/
theorem s2sNumSteps_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    s2sNumSteps X y =
      by classical exact if h : ∃ k : ℕ, quadGrad X y (s2sState X y k).β = 0
        then Nat.find h else 0 :=
  rfl

/-- Characterization of `s2sNumSteps X y` as the least index `k` with `quadGrad X y β_k = 0`. -/
theorem s2sNumSteps_eq_of_first_zero {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : quadGrad X y (s2sState X y k).β = 0)
    (hlt : ∀ j < k, quadGrad X y (s2sState X y j).β ≠ 0) :
    s2sNumSteps X y = k := by
  classical
  have hex : ∃ m : ℕ, quadGrad X y (s2sState X y m).β = 0 := ⟨k, hk⟩
  rw [s2sNumSteps_def, dite_eq_left hex]
  exact le_antisymm (Nat.find_le hk) ((Nat.le_find_iff hex k).2 hlt)

/-- **Proposition 6 (`lemma:alg_defined`)**: under `GeneralPosition X`, Algorithm 1 is well
defined at every step `< p` (`0 < Δ_k`, equicorrelation linear independence, unique `β_k`,
`‖β_k‖₀ ≤ min n d`, strict decrease `L(β_{k+1}) < L(β_k)`), terminates in
`p < min (2^d) (∑ k ∈ range (n + 1), d.choose k)` steps with `∇L(β_p) = 0`, stabilizes after
`p`, and outputs a minimum `ℓ₁`-norm solution among all global minimizers of `L`. -/
theorem s2s_terminates_and_props {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hgp : GeneralPosition X) (y : EuclideanSpace ℝ (Fin n)) :
    let p := s2sNumSteps X y
    p < min (2 ^ d) (∑ k ∈ Finset.range (n + 1), d.choose k) ∧
      quadGrad X y (s2sState X y p).β = 0 ∧
      (∀ k < p, quadGrad X y (s2sState X y k).β ≠ 0 ∧
        0 < stepGap X y (s2sState X y k).β (s2sState X y k).s ∧
        (s2sState X y k).t < (s2sState X y (k + 1)).t ∧
        quadLoss X y (s2sState X y (k + 1)).β < quadLoss X y (s2sState X y k).β) ∧
      (∀ k : ℕ, LinearIndependent ℝ (fun j : equicorrSet (s2sState X y k).s ↦ matrixCol X j) ∧
        (∃! β : EuclideanSpace ℝ (Fin d),
          β ∈ algConstraintSet (s2sState X y k).s ∧
          IsMinOn (quadLoss X y) (algConstraintSet (s2sState X y k).s) β) ∧
        EuclideanSpace.l0Norm (s2sState X y k).β ≤ min n d) ∧
      (∀ k ≥ p, s2sState X y k = s2sState X y p) ∧
      IsMinOn (quadLoss X y) univ (s2sState X y p).β ∧
      IsMinOn EuclideanSpace.l1Norm {β | IsMinOn (quadLoss X y) univ β} (s2sState X y p).β := by
  classical
  intro p
  obtain ⟨k₀, hk₀_lt, hk₀_grad⟩ := exists_s2s_grad_eq_zero hgp y
  have hex : ∃ k : ℕ, quadGrad X y (s2sState X y k).β = 0 := ⟨k₀, hk₀_grad⟩
  have hp_def : p = Nat.find hex := by dsimp [p, s2sNumSteps]; rw [dite_eq_left hex]
  have hp_lt : p < min (2 ^ d) (∑ k ∈ Finset.range (n + 1), d.choose k) := by
    rw [hp_def]; exact (Nat.find_le hk₀_grad).trans_lt hk₀_lt
  have hp_grad : quadGrad X y (s2sState X y p).β = 0 := by
    rw [hp_def]; exact Nat.find_spec hex
  have hk_lt_p : ∀ k < p, quadGrad X y (s2sState X y k).β ≠ 0 := fun k hk ↦ by
    rw [hp_def] at hk; exact Nat.find_min hex hk
  have hstab : ∀ k ≥ p, s2sState X y k = s2sState X y p := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [s2sState_succ]; dsimp only; rw [ih, ite_eq_left hp_grad]
  have hglobal : IsMinOn (quadLoss X y) univ (s2sState X y p).β :=
    (quadGrad_eq_zero_iff_isMinOn X y (s2sState X y p).β).1 hp_grad
  have hl1_min : IsMinOn EuclideanSpace.l1Norm {β | IsMinOn (quadLoss X y) univ β}
      (s2sState X y p).β := by
    intro β' hβ'
    change IsMinOn (quadLoss X y) univ β' at hβ'
    have hloss_eq : quadLoss X y β' = quadLoss X y (s2sState X y p).β :=
      le_antisymm (hβ' (Set.mem_univ _)) (hglobal (Set.mem_univ _))
    have ht := quadLoss_taylor X y (s2sState X y p).β β'
    rw [hp_grad, inner_zero_left, add_zero] at ht
    have inv_p := s2sState_invariants hgp y p
    obtain ⟨r, hr⟩ := inv_p.2.1
    have hinner0 : ⟪β' - (s2sState X y p).β, (s2sState X y p).s⟫_ℝ = 0 := by
      have hrow_orth : ∀ i : Fin n, ⟪β' - (s2sState X y p).β, matrixRow X i⟫_ℝ = 0 := fun i ↦ by
        by_cases hn0 : n = 0
        · subst hn0; exact Fin.elim0 i
        · have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
          have hsum0 : ∑ i' : Fin n, ⟪β' - (s2sState X y p).β, matrixRow X i'⟫_ℝ ^ 2 = 0 := by
            have heq0 : (2 * (n : ℝ))⁻¹ *
                ∑ i' : Fin n, ⟪β' - (s2sState X y p).β, matrixRow X i'⟫_ℝ ^ 2 = 0 := by linarith
            exact (mul_eq_zero.1 heq0).resolve_left (inv_ne_zero hn_pos.ne')
          exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1
            hsum0 i (Finset.mem_univ i))
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, hr, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, matrixCol_apply]
      calc ∑ j : Fin d, (∑ i : Fin n, r i * X i j) * (β' - (s2sState X y p).β) j
          = ∑ i : Fin n, r i * ∑ j : Fin d, X i j * (β' - (s2sState X y p).β) j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin n, r i * ⟪β' - (s2sState X y p).β, matrixRow X i⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [inner_matrixRow_eq]
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hrow_orth i, mul_zero]
    have hsub_ineq := (TauCeti.mem_subdifferential_coe_iff
      (innerₗ (EuclideanSpace ℝ (Fin d))) (fun x ↦ EuclideanSpace.l1Norm x)).1
      inv_p.2.2.2.2.2.2.2.1 β'
    rw [innerₗ_apply_apply, hinner0, add_zero] at hsub_ineq
    exact hsub_ineq
  refine ⟨hp_lt, hp_grad, fun k hk ↦ ?_, fun k ↦ ?_, hstab, hglobal, hl1_min⟩
  · have hne := hk_lt_p k hk
    have hsm := s2sState_step_strictMono hgp y hne
    exact ⟨hne, hsm.1, hsm.2.1, hsm.2.2⟩
  · have inv_k := s2sState_invariants hgp y k
    exact ⟨inv_k.2.2.2.1, existsUnique_isMinOn_algConstraintSet X y inv_k.2.2.2.1,
      inv_k.2.2.2.2.2.2.2.2.1⟩

end Papers.arxiv_2304_00488
