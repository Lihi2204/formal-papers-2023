module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.OccupancyLemma

import Papers.arxiv_2304_07278.AugmentedMDP
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stage 1.1 Occupancy Error Decomposition and Deterministic Bounds

Deterministic algebraic decomposition and bounds for Stage 1.1 empirical occupancy estimation
under standard Lean axioms:

1. **Initial-state error propagation**: `initPropErr`, zero-step simplification, and bound under
   pointwise `initEmpStateDist` deviations.
2. **Post-threshold transition fluctuation terms**: `betaStepTerm` and `stageOneOneBetaErr`.
3. **Exact inductive telescoping identity**:
   `stageOneOneEmpOcc - detOcc = initPropErr + stageOneOneBetaErr - stageOneOneLowVisitErr`.
4. **Sequential prefix congruence**: `extendPrefixData`, `prefixRoundEq`, and locality lemmas.
5. **Low-visit error sum bound**: `sum_stageOneOneLowVisitErr_le` and
   `sum_stageOneOneLowVisitErr_le_of_meanD_bound` (`2|S||A|/K + 13|S||A|Hξ/N`).
6. **Fluctuation summand bounds**: `betaStepSummand`, conditional mean zero, pointwise bound
   `16|S||A|/N`, and conditional second-moment bound.

## Source correspondence

- `analysis.tex`: Section 6.3 (Proof of Lemma 4), Step 2.1, Step 2.2, Step 2.3.1, Step 2.3.2.

## Formalization Notes

None (the telescoping identity explicitly tracks `initPropErr`, while `|1_{s'=sNext} - E[T]| ≤ 1`
directly yields `L_j ≤ 16|S||A|/N`).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2304_07278

/-! ### 1. Initial-state error propagation -/

section InitPropErr

/-- Propagated initial-state distribution error from step `0` to `(h, s, a)`. -/
def initPropErr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (s₀ : Fin N → S) (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) : ℝ :=
  let j0 : Fin H := ⟨0, h.pos⟩
  ∑ sInit : S, (initEmpStateDist s₀ sInit - (ρ sInit).toReal) *
    stateActionTrans P (detToMarkovPolicy π) j0 sInit (π j0 sInit) h s a

/-- Definitional unfolding of `Papers.arxiv_2304_07278.initPropErr`. -/
theorem initPropErr_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (s₀ : Fin N → S) (π : Fin H → S → A) (h : Fin H) :
    initPropErr P ρ s₀ π h = fun s a ↦
      let j0 : Fin H := ⟨0, h.pos⟩
      ∑ sInit : S, (initEmpStateDist s₀ sInit - (ρ sInit).toReal) *
        stateActionTrans P (detToMarkovPolicy π) j0 sInit (π j0 sInit) h s a := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.initPropErr`. -/
@[simp, grind =]
theorem initPropErr_apply {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (s₀ : Fin N → S) (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) :
    initPropErr P ρ s₀ π h s a =
      let j0 : Fin H := ⟨0, h.pos⟩
      ∑ sInit : S, (initEmpStateDist s₀ sInit - (ρ sInit).toReal) *
        stateActionTrans P (detToMarkovPolicy π) j0 sInit (π j0 sInit) h s a := by rfl

/-- At `h.val = 0`, `initPropErr` simplifies to `initEmpStateDist s₀ s - (ρ s).toReal` when
`π h s = a` and `0` otherwise. -/
theorem initPropErr_zero {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (s₀ : Fin N → S) (π : Fin H → S → A) {h : Fin H} (hh : h.val = 0) (s : S) (a : A) :
    initPropErr P ρ s₀ π h s a =
      if π h s = a then initEmpStateDist s₀ s - (ρ s).toReal else 0 := by
  have hj0 : (⟨0, h.pos⟩ : Fin H) = h := Fin.ext hh.symm
  rw [initPropErr_apply]; dsimp only; rw [hj0]; simp_rw [stateActionTrans_self]
  by_cases ha : π h s = a
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ha hc, Finset.sum_eq_single s]
    · simp [ha]
    · intro sInit _ hs; simp [hs.symm]
    · simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc ha]
    refine Finset.sum_eq_zero fun sInit _ ↦ ?_
    by_cases hs : s = sInit
    · subst hs; simp [Ne.symm ha]
    · simp [hs]

/-- Propagated initial-state error bound from pointwise bounds on `initEmpStateDist - ρ`. -/
theorem abs_initPropErr_le_of_init_bound {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (s₀ : Fin N → S) (π : Fin H → S → A) (h : Fin H) (s : S) (a : A)
    {α β : ℝ} (hβ : 0 ≤ β)
    (hinit : ∀ sInit : S, |initEmpStateDist s₀ sInit - (ρ sInit).toReal| ≤
      α * (ρ sInit).toReal + β) :
    |initPropErr P ρ s₀ π h s a| ≤ α * detOcc P ρ π h s a + (Fintype.card S : ℝ) * β := by
  let j0 : Fin H := ⟨0, h.pos⟩
  let T sInit := stateActionTrans P (detToMarkovPolicy π) j0 sInit (π j0 sInit) h s a
  have hT_nn sInit : 0 ≤ T sInit := stateActionTrans_nonneg P _ j0 sInit _ h s a
  have hT_le1 sInit : T sInit ≤ 1 := stateActionTrans_le_one P _ j0 sInit _ h s a
  have hocc : (∑ sInit : S, (ρ sInit).toReal * T sInit) = detOcc P ρ π h s a := by
    rw [detOcc_def, ← sum_occ_mul_stateActionTrans P ρ (detToMarkovPolicy π)
      (j := j0) (h := h) (Nat.zero_le h.val) s a]
    refine Finset.sum_congr rfl fun sInit _ ↦ ?_
    rw [Finset.sum_eq_single (π j0 sInit)]
    · rw [occ_apply, detToMarkovPolicy_apply, PMF.pure_apply]; dsimp only [T]
      simp [show j0.castSucc = (0 : Fin (H + 1)) from Fin.ext rfl]
    · intro aInit _ haInit
      rw [occ_apply, detToMarkovPolicy_apply, PMF.pure_apply]; simp [haInit]
    · simp
  rw [initPropErr_apply]
  calc |∑ sInit : S, (initEmpStateDist s₀ sInit - (ρ sInit).toReal) * T sInit|
      ≤ ∑ sInit : S, |initEmpStateDist s₀ sInit - (ρ sInit).toReal| * T sInit :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun sInit _ ↦ by rw [abs_mul, abs_of_nonneg (hT_nn sInit)])
    _ ≤ ∑ sInit : S, (α * (ρ sInit).toReal + β) * T sInit :=
        Finset.sum_le_sum fun sInit _ ↦ mul_le_mul_of_nonneg_right (hinit sInit) (hT_nn sInit)
    _ ≤ α * detOcc P ρ π h s a + (Fintype.card S : ℝ) * β := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hocc]
        refine add_le_add le_rfl ?_
        calc β * ∑ sInit : S, T sInit ≤ β * ∑ _sInit : S, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sInit _ ↦ hT_le1 sInit) hβ
          _ = (Fintype.card S : ℝ) * β := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

end InitPropErr

/-! ### 2. Post-threshold transition fluctuation terms -/

section BetaErr

/-- Single-step `j < h` post-threshold transition fluctuation contribution to
`stageOneOneBetaErr`. -/
def betaStepTerm {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (j h : Fin H)
    (s : S) (a : A) : ℝ :=
  if hj : j.val < h.val then
    let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
    let r := data.2 ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)⟩
    let sVec := r.1; let aVec := r.2.1; let Z := r.2.2
    ∑ s_j : S, ∑ a_j : A,
      if ξ < (visitCount sVec aVec s_j a_j : ℝ) then
        (stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
          ∑ n : Fin N, if sVec n = s_j ∧ aVec n = a_j then
            ∑ s' : S,
              ((if Z s_j a_j n = s' then (1 : ℝ) else 0) - (P j s_j a_j s').toReal) *
                stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
          else 0
      else 0
  else 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.betaStepTerm`. -/
theorem betaStepTerm_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (j h : Fin H) :
    betaStepTerm P ξ data π j h = fun s a ↦
      if hj : j.val < h.val then
        let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
        let r := data.2 ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)⟩
        let sVec := r.1; let aVec := r.2.1; let Z := r.2.2
        ∑ s_j : S, ∑ a_j : A,
          if ξ < (visitCount sVec aVec s_j a_j : ℝ) then
            (stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
              ∑ n : Fin N, if sVec n = s_j ∧ aVec n = a_j then
                ∑ s' : S,
                  ((if Z s_j a_j n = s' then (1 : ℝ) else 0) - (P j s_j a_j s').toReal) *
                    stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
              else 0
          else 0
      else 0 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.betaStepTerm`. -/
@[simp, grind =]
theorem betaStepTerm_apply {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (j h : Fin H) (s : S) (a : A) :
    betaStepTerm P ξ data π j h s a =
      if hj : j.val < h.val then
        let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
        let r := data.2 ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)⟩
        let sVec := r.1; let aVec := r.2.1; let Z := r.2.2
        ∑ s_j : S, ∑ a_j : A,
          if ξ < (visitCount sVec aVec s_j a_j : ℝ) then
            (stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
              ∑ n : Fin N, if sVec n = s_j ∧ aVec n = a_j then
                ∑ s' : S,
                  ((if Z s_j a_j n = s' then (1 : ℝ) else 0) - (P j s_j a_j s').toReal) *
                    stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
              else 0
          else 0
      else 0 := by rfl

/-- `betaStepTerm` vanishes when `h.val ≤ j.val`. -/
theorem betaStepTerm_of_le {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {j h : Fin H}
    (hle : h.val ≤ j.val) (s : S) (a : A) :
    betaStepTerm P ξ data π j h s a = 0 := by
  rw [betaStepTerm_apply, dite_eq_right (not_lt.mpr hle)]

/-- Total post-threshold transition fluctuation error `β_h^π(s, a)` at step `h`. -/
def stageOneOneBetaErr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (h : Fin H)
    (s : S) (a : A) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ j.val < h.val),
    betaStepTerm P ξ data π j h s a

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneOneBetaErr`. -/
theorem stageOneOneBetaErr_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (h : Fin H) :
    stageOneOneBetaErr P ξ data π h = fun s a ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ j.val < h.val),
        betaStepTerm P ξ data π j h s a := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageOneOneBetaErr`. -/
@[simp, grind =]
theorem stageOneOneBetaErr_apply {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) :
    stageOneOneBetaErr P ξ data π h s a =
      ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ j.val < h.val),
        betaStepTerm P ξ data π j h s a := by rfl

/-- At `h.val = 0`, `stageOneOneBetaErr` vanishes. -/
theorem stageOneOneBetaErr_zero {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {h : Fin H}
    (hh : h.val = 0) (s : S) (a : A) :
    stageOneOneBetaErr P ξ data π h s a = 0 := by
  have hfilt : Finset.univ.filter (fun j : Fin H ↦ j.val < h.val) = ∅ := by ext j; simp [hh]
  rw [stageOneOneBetaErr_apply, hfilt, Finset.sum_empty]

end BetaErr

/-! ### 3. Exact inductive telescoping identity -/

section TelescopingIdentity

private lemma stageOneOnePKernel_sub_toReal {H N : ℕ} {S A : Type*}
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (data : StageOneOneData H N S A) {j : Fin H} (hjH : j.val < H - 1)
    (s_j : S) (a_j : A) (s : S) :
    stageOneOnePKernel ξ data j s_j a_j s - (P j s_j a_j s).toReal =
      let r := data.2 ⟨j.val, hjH⟩
      if ξ < (visitCount r.1 r.2.1 s_j a_j : ℝ) then
        (1 / (visitCount r.1 r.2.1 s_j a_j : ℝ)) *
          ∑ n : Fin N, if r.1 n = s_j ∧ r.2.1 n = a_j then
            ((if r.2.2 s_j a_j n = s then (1 : ℝ) else 0) - (P j s_j a_j s).toReal)
          else 0
      else -(P j s_j a_j s).toReal := by
  let r := data.2 ⟨j.val, hjH⟩
  let sVec := r.1; let aVec := r.2.1; let Z := r.2.2
  rw [stageOneOnePKernel_lt _ _ hjH]
  by_cases hgt : ξ < (visitCount sVec aVec s_j a_j : ℝ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, threshEmpiricalKernel_eq_div_of_gt hξ hgt]
    have hne : (visitCount sVec aVec s_j a_j : ℝ) ≠ 0 := (hξ.trans_lt hgt).ne'
    have hcnt : (∑ n : Fin N, if sVec n = s_j ∧ aVec n = a_j then
        (P j s_j a_j s).toReal else 0) =
        (visitCount sVec aVec s_j a_j : ℝ) * (P j s_j a_j s).toReal := by
      rw [visitCount_eq_sum_ite, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
    conv_lhs => rhs; rw [← mul_div_cancel_left₀ (P j s_j a_j s).toReal hne, ← hcnt]
    rw [← sub_div, ← Finset.sum_sub_distrib, one_div, div_eq_inv_mul]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hna : sVec n = s_j ∧ aVec n = a_j
    · have hs : (data.2 ⟨j.val, hjH⟩).1 n = s_j := hna.1
      have ha : (data.2 ⟨j.val, hjH⟩).2.1 n = a_j := hna.2
      simp [hna.1, hna.2, hs, ha]
    · have hna' : ¬((data.2 ⟨j.val, hjH⟩).1 n = s_j ∧ (data.2 ⟨j.val, hjH⟩).2.1 n = a_j) := hna
      simp [← and_assoc, hna, hna']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
      threshEmpiricalKernel_eq_zero_of_le (not_lt.mp hgt), zero_sub]

private lemma stateActionTrans_det_step_one {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (π : Fin H → S → A)
    {j h : Fin H} (hh : h.val = j.val + 1) (s_j : S) (a_j : A) (s : S) (a : A) :
    stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a =
      if π h s = a then (P j s_j a_j s).toReal else 0 := by
  rw [stateActionTrans_succ P (detToMarkovPolicy π) (hPrev := j) (h := h) le_rfl hh,
    Finset.sum_eq_single s_j]
  · rw [Finset.sum_eq_single a_j]
    · rw [stateActionTrans_self, detToMarkovPolicy_apply, PMF.pure_apply]
      by_cases ha : π h s = a <;> simp [ha, Ne.symm]
    · intro a' _ ha'; simp [stateActionTrans_self, ha']
    · simp
  · intro s' _ hs'; exact Finset.sum_eq_zero fun a' _ ↦ by simp [stateActionTrans_self, hs']
  · simp

private lemma sum_comm_pair {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c) = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_step_initPropErr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (s₀ : Fin N → S) (π : Fin H → S → A) {j h : Fin H} (hjh : j.val ≤ h.val)
    (s : S) (a : A) :
    ∑ s_j : S, ∑ a_j : A, initPropErr P ρ s₀ π j s_j a_j *
        stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a =
      initPropErr P ρ s₀ π h s a := by
  let j0 : Fin H := ⟨0, j.pos⟩
  have hj0_h : (⟨0, h.pos⟩ : Fin H) = j0 := Fin.ext rfl
  simp_rw [initPropErr_apply, Finset.sum_mul]; rw [sum_comm_pair]
  refine Finset.sum_congr rfl fun sInit _ ↦ ?_
  rw [hj0_h]; simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [stateActionTrans_chapman P (detToMarkovPolicy π) (Nat.zero_le _) hjh sInit s
    (π j0 sInit) a]

private lemma sum_step_betaStepTerm {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {k j h : Fin H}
    (hkj : k.val < j.val) (hjh : j.val ≤ h.val) (s : S) (a : A) :
    ∑ s_j : S, ∑ a_j : A, betaStepTerm P ξ data π k j s_j a_j *
        stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a =
      betaStepTerm P ξ data π k h s a := by
  have hkh : k.val < h.val := Nat.lt_of_lt_of_le hkj hjh
  let kSucc : Fin H := ⟨k.val + 1, Nat.lt_of_le_of_lt hkh h.isLt⟩
  simp only [betaStepTerm_apply, dite_eq_left hkj, dite_eq_left hkh]
  simp_rw [Finset.sum_mul]; rw [sum_comm_pair]
  refine Finset.sum_congr rfl fun s_k _ ↦ ?_
  rw [sum_comm_pair]; refine Finset.sum_congr rfl fun a_k _ ↦ ?_
  split_ifs
  · simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [sum_comm_pair]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs
    · simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [sum_comm_pair]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [stateActionTrans_chapman P (detToMarkovPolicy π)
        (show kSucc.val ≤ j.val from hkj) hjh s' s (π kSucc s') a]
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
  · simp only [zero_mul, Finset.sum_const_zero]

private lemma sum_step_stageOneOneBetaErr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {j h : Fin H}
    (hjh : j.val ≤ h.val) (s : S) (a : A) :
    ∑ s_j : S, ∑ a_j : A, stageOneOneBetaErr P ξ data π j s_j a_j *
        stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a =
      ∑ k ∈ Finset.univ.filter (fun k : Fin H ↦ k.val < j.val),
        betaStepTerm P ξ data π k h s a := by
  simp_rw [stageOneOneBetaErr_apply, Finset.sum_mul]; rw [sum_comm_pair]
  exact Finset.sum_congr rfl fun k hk ↦
    sum_step_betaStepTerm P ξ data π (Finset.mem_filter.mp hk).2 hjh s a

private lemma sum_step_stageOneOneLowVisitErr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {j h : Fin H}
    (hjh : j.val ≤ h.val) (s : S) (a : A) :
    ∑ s_j : S, ∑ a_j : A, stageOneOneLowVisitErr P ξ data π j s_j a_j *
        stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a =
      ∑ k ∈ Finset.univ.filter (fun k : Fin H ↦ k.val < j.val),
        if hk : k.val < h.val then
          let r := data.2 ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.le_sub_one_of_lt h.isLt)⟩
          ∑ s_k : S, ∑ a_k : A,
            if (visitCount r.1 r.2.1 s_k a_k : ℝ) ≤ ξ then
              stageOneOneEmpOcc ξ data π k s_k a_k *
                stateActionTrans P (detToMarkovPolicy π) k s_k a_k h s a
            else 0
        else 0 := by
  simp_rw [stageOneOneLowVisitErr_def, Finset.sum_mul]; rw [sum_comm_pair]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k.val < j.val := (Finset.mem_filter.mp hk).2
  have hkh : k.val < h.val := lt_of_lt_of_le hkj hjh
  simp only [dite_eq_left hkj, dite_eq_left hkh]
  simp_rw [Finset.sum_mul]
  rw [sum_comm_pair]; refine Finset.sum_congr rfl fun s_k _ ↦ ?_
  rw [sum_comm_pair]; refine Finset.sum_congr rfl fun a_k _ ↦ ?_
  split_ifs
  · simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [stateActionTrans_chapman P (detToMarkovPolicy π) hkj.le hjh s_k s a_k a]
  · simp only [zero_mul, Finset.sum_const_zero]

/-- Exact inductive telescoping decomposition of `stageOneOneEmpOcc - detOcc` at step `h`. -/
theorem stageOneOneEmpOcc_sub_detOcc_eq {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (data : StageOneOneData H N S A) (π : Fin H → S → A) (h : Fin H)
    (s : S) (a : A) :
    stageOneOneEmpOcc ξ data π h s a - detOcc P ρ π h s a =
      initPropErr P ρ data.1 π h s a + stageOneOneBetaErr P ξ data π h s a -
        stageOneOneLowVisitErr P ξ data π h s a := by
  obtain ⟨m, hm⟩ := h
  induction m generalizing s a with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin H).val = 0 := rfl
    rw [initPropErr_zero P ρ data.1 π h0, stageOneOneBetaErr_zero P ξ data π h0]
    have hfilt : Finset.univ.filter (fun j : Fin H ↦ j.val < (⟨0, hm⟩ : Fin H).val) = ∅ := by
      ext j; simp
    rw [stageOneOneLowVisitErr_def, hfilt, Finset.sum_empty, add_zero, sub_zero,
      stageOneOneEmpOcc_apply, empOcc_apply, detOcc_apply,
      show (⟨0, hm⟩ : Fin H).castSucc = (0 : Fin (H + 1)) from Fin.ext rfl,
      empStateOcc_zero, detStateOcc_zero]
    by_cases ha : π ⟨0, hm⟩ s = a <;> simp [ha, Ne.symm]
  | succ m ih =>
    let jLast : Fin H := ⟨m, Nat.lt_of_succ_lt hm⟩
    let hCurr : Fin H := ⟨m + 1, hm⟩
    have hh_val : hCurr.val = jLast.val + 1 := rfl
    have h_cast : hCurr.castSucc = jLast.succ := Fin.ext rfl
    have hj_lt : jLast.val < hCurr.val := Nat.lt_succ_self m
    have hjH : jLast.val < H - 1 := Nat.lt_of_lt_of_le hj_lt (Nat.le_sub_one_of_lt hCurr.isLt)
    have hdet : detOcc P ρ π hCurr s a = (if π hCurr s = a then 1 else 0) *
        ∑ s_j : S, ∑ a_j : A, detOcc P ρ π jLast s_j a_j * (P jLast s_j a_j s).toReal := by
      rw [detOcc_apply, h_cast, detStateOcc_succ]
      have hsum : (∑ s_j : S, ∑ a_j : A, detOcc P ρ π jLast s_j a_j *
          (P jLast s_j a_j s).toReal) =
          ∑ s_j : S, detStateOcc P ρ π jLast.castSucc s_j *
            (P jLast s_j (π jLast s_j) s).toReal := by
        refine Finset.sum_congr rfl fun s_j _ ↦ ?_
        rw [Finset.sum_eq_single (π jLast s_j)]
        · rw [detOcc_apply, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
        · intro a_j _ ha_j
          rw [detOcc_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc ha_j, zero_mul]
        · simp
      rw [hsum]; by_cases ha : π hCurr s = a <;> simp [ha, Ne.symm]
    have hemp : stageOneOneEmpOcc ξ data π hCurr s a = (if π hCurr s = a then 1 else 0) *
        ∑ s_j : S, ∑ a_j : A, stageOneOneEmpOcc ξ data π jLast s_j a_j *
          stageOneOnePKernel ξ data jLast s_j a_j s := by
      rw [stageOneOneEmpOcc_apply, empOcc_apply, h_cast, empStateOcc_succ_eq_inner]
      split_ifs <;> simp
    have hdiff : stageOneOneEmpOcc ξ data π hCurr s a - detOcc P ρ π hCurr s a =
        (∑ s_j : S, ∑ a_j : A, stageOneOneEmpOcc ξ data π jLast s_j a_j *
          (stageOneOnePKernel ξ data jLast s_j a_j s - (P jLast s_j a_j s).toReal) *
          (if π hCurr s = a then 1 else 0)) +
        (∑ s_j : S, ∑ a_j : A, (stageOneOneEmpOcc ξ data π jLast s_j a_j -
          detOcc P ρ π jLast s_j a_j) *
          stateActionTrans P (detToMarkovPolicy π) jLast s_j a_j hCurr s a) := by
      rw [hemp, hdet]
      simp_rw [stateActionTrans_det_step_one P π hh_val, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s_j _ ↦ Finset.sum_congr rfl fun a_j _ ↦ ?_
      split_ifs <;> ring
    have hfirst : (∑ s_j : S, ∑ a_j : A, stageOneOneEmpOcc ξ data π jLast s_j a_j *
        (stageOneOnePKernel ξ data jLast s_j a_j s - (P jLast s_j a_j s).toReal) *
        (if π hCurr s = a then 1 else 0)) =
        betaStepTerm P ξ data π jLast hCurr s a -
          if hj : jLast.val < hCurr.val then
            let r := data.2 ⟨jLast.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt hCurr.isLt)⟩
            ∑ s_j : S, ∑ a_j : A,
              if (visitCount r.1 r.2.1 s_j a_j : ℝ) ≤ ξ then
                stageOneOneEmpOcc ξ data π jLast s_j a_j *
                  stateActionTrans P (detToMarkovPolicy π) jLast s_j a_j hCurr s a
              else 0
          else 0 := by
      have hsucc : (⟨jLast.val + 1, Nat.lt_of_le_of_lt hj_lt hCurr.isLt⟩ : Fin H) = hCurr :=
        Fin.ext rfl
      simp only [betaStepTerm_apply, dite_eq_left hj_lt]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s_j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a_j _ ↦ ?_
      rw [stageOneOnePKernel_sub_toReal P hξ data hjH s_j a_j s,
        stateActionTrans_det_step_one P π hh_val]
      dsimp only
      let r := data.2 ⟨jLast.val, hjH⟩
      by_cases hgt : ξ < (visitCount r.1 r.2.1 s_j a_j : ℝ)
      · have hnotle : ¬ (visitCount r.1 r.2.1 s_j a_j : ℝ) ≤ ξ := not_le.mpr hgt
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, sub_zero]
        have hinner (sNext : S) :
            (∑ s' : S, ((if sNext = s' then (1 : ℝ) else 0) -
              (P jLast s_j a_j s').toReal) *
              stateActionTrans P (detToMarkovPolicy π) hCurr s' (π hCurr s') hCurr s a) =
              ((if sNext = s then (1 : ℝ) else 0) -
                (P jLast s_j a_j s).toReal) * (if π hCurr s = a then 1 else 0) := by
          rw [Finset.sum_eq_single s]
          · rw [stateActionTrans_self]; by_cases ha : π hCurr s = a <;> simp [ha, Ne.symm]
          · intro s' _ hs'; rw [stateActionTrans_self]; simp [hs'.symm]
          · simp
        simp_rw [hsucc, hinner]
        have hpull : (∑ n : Fin N, if r.1 n = s_j ∧ r.2.1 n = a_j then
            ((if r.2.2 s_j a_j n = s then (1 : ℝ) else 0) -
              (P jLast s_j a_j s).toReal) * (if π hCurr s = a then 1 else 0) else 0) =
            (∑ n : Fin N, if r.1 n = s_j ∧ r.2.1 n = a_j then
              ((if r.2.2 s_j a_j n = s then (1 : ℝ) else 0) -
                (P jLast s_j a_j s).toReal) else 0) * (if π hCurr s = a then 1 else 0) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
        rw [hpull]; ring
      · have hle : (visitCount r.1 r.2.1 s_j a_j : ℝ) ≤ ξ := not_lt.mp hgt
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
          ite_eq_right_iff.mpr fun h ↦ absurd h hgt,
          ite_eq_left_iff.mpr fun h ↦ absurd hle h, zero_sub]
        split_ifs <;> ring
    have hsecond : (∑ s_j : S, ∑ a_j : A, (stageOneOneEmpOcc ξ data π jLast s_j a_j -
        detOcc P ρ π jLast s_j a_j) *
        stateActionTrans P (detToMarkovPolicy π) jLast s_j a_j hCurr s a) =
        initPropErr P ρ data.1 π hCurr s a +
          (∑ k ∈ Finset.univ.filter (fun k : Fin H ↦ k.val < jLast.val),
            betaStepTerm P ξ data π k hCurr s a) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin H ↦ k.val < jLast.val),
            if hk : k.val < hCurr.val then
              let r := data.2 ⟨k.val, Nat.lt_of_lt_of_le hk (Nat.le_sub_one_of_lt hCurr.isLt)⟩
              ∑ s_k : S, ∑ a_k : A,
                if (visitCount r.1 r.2.1 s_k a_k : ℝ) ≤ ξ then
                  stageOneOneEmpOcc ξ data π k s_k a_k *
                    stateActionTrans P (detToMarkovPolicy π) k s_k a_k hCurr s a
                else 0
            else 0 := by
      have hih s_j a_j : stageOneOneEmpOcc ξ data π jLast s_j a_j - detOcc P ρ π jLast s_j a_j =
          initPropErr P ρ data.1 π jLast s_j a_j + stageOneOneBetaErr P ξ data π jLast s_j a_j -
            stageOneOneLowVisitErr P ξ data π jLast s_j a_j :=
        ih s_j a_j (Nat.lt_of_succ_lt hm)
      simp_rw [hih, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [sum_step_initPropErr P ρ data.1 π (Nat.le_succ m),
        sum_step_stageOneOneBetaErr P ξ data π (Nat.le_succ m),
        sum_step_stageOneOneLowVisitErr P ξ data π (Nat.le_succ m)]
    have hsplit : Finset.univ.filter (fun k : Fin H ↦ k.val < hCurr.val) =
        insert jLast (Finset.univ.filter (fun k : Fin H ↦ k.val < jLast.val)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, hCurr, jLast]; omega
    rw [hdiff, hfirst, hsecond, stageOneOneBetaErr_apply, stageOneOneLowVisitErr_def,
      hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring

end TelescopingIdentity

/-! ### 4. Sequential prefix congruence -/

section PrefixCongruence

/-- Extend a `k`-round prefix `τ : StageOneOnePrefix N S A k` to `StageOneOneData H N S A` by
padding rounds `i.val ≥ k` with constant `(sFill, aFill)`. -/
def extendPrefixData {H N k : ℕ} {S A : Type*} (τ : StageOneOnePrefix N S A k)
    (sFill : S) (aFill : A) : StageOneOneData H N S A :=
  (τ.1, fun i ↦ if hi : i.val < k then τ.2 ⟨i.val, hi⟩ else
    (fun _ ↦ sFill, fun _ ↦ aFill, fun _ _ _ ↦ sFill))

/-- Definitional unfolding of `Papers.arxiv_2304_07278.extendPrefixData`. -/
theorem extendPrefixData_def {H N k : ℕ} {S A : Type*} (τ : StageOneOnePrefix N S A k)
    (sFill : S) (aFill : A) :
    extendPrefixData (H := H) τ sFill aFill =
      (τ.1, fun i ↦ if hi : i.val < k then τ.2 ⟨i.val, hi⟩ else
        (fun _ ↦ sFill, fun _ ↦ aFill, fun _ _ _ ↦ sFill)) := by rfl

/-- Initial states of `extendPrefixData` agree with `τ.1`. -/
@[simp, grind =]
theorem extendPrefixData_fst {H N k : ℕ} {S A : Type*} (τ : StageOneOnePrefix N S A k)
    (sFill : S) (aFill : A) :
    (extendPrefixData (H := H) τ sFill aFill).1 = τ.1 := by rfl

/-- Round `i` of `extendPrefixData` recovers `τ.2` when `i.val < k` and pads otherwise. -/
@[simp, grind =]
theorem extendPrefixData_snd {H N k : ℕ} {S A : Type*} (τ : StageOneOnePrefix N S A k)
    (sFill : S) (aFill : A) (i : Fin (H - 1)) :
    (extendPrefixData (H := H) τ sFill aFill).2 i =
      if hi : i.val < k then τ.2 ⟨i.val, hi⟩ else
        (fun _ ↦ sFill, fun _ ↦ aFill, fun _ _ _ ↦ sFill) := by rfl

/-- Round `i` of `extendPrefixData` equals `τ.2 ⟨i.val, hi⟩` for `i.val < k`. -/
theorem extendPrefixData_snd_lt {H N k : ℕ} {S A : Type*} (τ : StageOneOnePrefix N S A k)
    (sFill : S) (aFill : A) {i : Fin (H - 1)} (hi : i.val < k) :
    (extendPrefixData (H := H) τ sFill aFill).2 i = τ.2 ⟨i.val, hi⟩ := by
  rw [extendPrefixData_snd, dite_eq_left hi]

/-- Prefix agreement on initial states `data₁.1 = data₂.1` and rounds `i.val < m`. -/
def prefixRoundEq {H N : ℕ} {S A : Type*}
    (data₁ data₂ : StageOneOneData H N S A) (m : ℕ) : Prop :=
  data₁.1 = data₂.1 ∧ ∀ i : Fin (H - 1), i.val < m → data₁.2 i = data₂.2 i

/-- Definitional unfolding of `Papers.arxiv_2304_07278.prefixRoundEq`. -/
theorem prefixRoundEq_def {H N : ℕ} {S A : Type*}
    (data₁ data₂ : StageOneOneData H N S A) (m : ℕ) :
    prefixRoundEq data₁ data₂ m =
      (data₁.1 = data₂.1 ∧ ∀ i : Fin (H - 1), i.val < m → data₁.2 i = data₂.2 i) := by rfl

/-- Characterization of `Papers.arxiv_2304_07278.prefixRoundEq`. -/
@[grind =]
theorem prefixRoundEq_iff {H N : ℕ} {S A : Type*}
    (data₁ data₂ : StageOneOneData H N S A) (m : ℕ) :
    prefixRoundEq data₁ data₂ m ↔
      data₁.1 = data₂.1 ∧ ∀ i : Fin (H - 1), i.val < m → data₁.2 i = data₂.2 i := by rfl

/-- Monotonicity of `prefixRoundEq` to shorter prefixes. -/
theorem prefixRoundEq_mono {H N : ℕ} {S A : Type*} {data₁ data₂ : StageOneOneData H N S A}
    {m n : ℕ} (hmn : m ≤ n) (hpre : prefixRoundEq data₁ data₂ n) :
    prefixRoundEq data₁ data₂ m :=
  ⟨hpre.1, fun i hi ↦ hpre.2 i (lt_of_lt_of_le hi hmn)⟩

/-- Any two fill choices for `extendPrefixData` agree on the `k`-round prefix. -/
theorem prefixRoundEq_extendPrefixData {H N k : ℕ} {S A : Type*}
    (τ : StageOneOnePrefix N S A k) (s₁ s₂ : S) (a₁ a₂ : A) :
    prefixRoundEq (extendPrefixData (H := H) τ s₁ a₁)
      (extendPrefixData (H := H) τ s₂ a₂) k := by
  refine ⟨rfl, fun i hi ↦ ?_⟩
  rw [extendPrefixData_snd_lt _ _ _ hi, extendPrefixData_snd_lt _ _ _ hi]

/-- `stageOneOnePKernel ξ data j` depends only on `data.2 ⟨j.val, hjH⟩` when `j.val < H - 1`. -/
theorem stageOneOnePKernel_congr {H N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) {data₁ data₂ : StageOneOneData H N S A} {j : Fin H}
    (hj : ∀ hjH : j.val < H - 1, data₁.2 ⟨j.val, hjH⟩ = data₂.2 ⟨j.val, hjH⟩) :
    stageOneOnePKernel ξ data₁ j = stageOneOnePKernel ξ data₂ j := by
  by_cases hjH : j.val < H - 1
  · ext s a s'; simp only [stageOneOnePKernel_apply, hjH, ↓reduceDIte, hj hjH]
  · rw [stageOneOnePKernel_ge _ _ (not_lt.mp hjH),
      stageOneOnePKernel_ge _ _ (not_lt.mp hjH)]

/-- `stageOneOnePKernel` on `extendPrefixData` at `j.val < k` (with `j.val < H - 1`) agrees with
`threshEmpiricalKernel` on `τ.2 ⟨j.val, hj⟩`. -/
theorem stageOneOnePKernel_extendPrefixData_lt {H N k : ℕ} {S A : Type*}
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) (τ : StageOneOnePrefix N S A k)
    (sFill : S) (aFill : A) {j : Fin H} (hjH : j.val < H - 1) (hj : j.val < k) :
    stageOneOnePKernel ξ (extendPrefixData (H := H) τ sFill aFill) j =
      threshEmpiricalKernel ξ (τ.2 ⟨j.val, hj⟩).1 (τ.2 ⟨j.val, hj⟩).2.1
        (fun n ↦ (τ.2 ⟨j.val, hj⟩).2.2 ((τ.2 ⟨j.val, hj⟩).1 n)
          ((τ.2 ⟨j.val, hj⟩).2.1 n) n) := by
  ext s a s'
  rw [stageOneOnePKernel_apply, dite_eq_left hjH]
  exact congr_arg (fun r ↦ threshEmpiricalKernel ξ r.1 r.2.1
      (fun n ↦ r.2.2 (r.1 n) (r.2.1 n) n) s a s')
    (extendPrefixData_snd_lt τ sFill aFill (i := ⟨j.val, hjH⟩) hj)

/-- `stageOneOneEmpOcc ξ data π j` depends only on `(data.1, fun i ↦ i.val < j.val → data.2 i)`.
-/
theorem stageOneOneEmpOcc_congr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) {data₁ data₂ : StageOneOneData H N S A}
    (π : Fin H → S → A) {j : Fin H} (hpre : prefixRoundEq data₁ data₂ j.val) :
    stageOneOneEmpOcc ξ data₁ π j = stageOneOneEmpOcc ξ data₂ π j := by
  rw [prefixRoundEq_iff] at hpre
  ext s a
  rw [stageOneOneEmpOcc_apply, stageOneOneEmpOcc_apply, hpre.1]
  exact congr_fun (congr_fun (empOcc_congr_le fun i hi ↦
    stageOneOnePKernel_congr ξ fun hiH ↦ hpre.2 ⟨i.val, hiH⟩ hi) s) a

/-- `stageOneOneEmpOcc` at step `j.val ≤ k` on `extendPrefixData` is independent of fill. -/
theorem stageOneOneEmpOcc_extendPrefixData {H N k : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) (τ : StageOneOnePrefix N S A k)
    (s₁ s₂ : S) (a₁ a₂ : A) (π : Fin H → S → A) {j : Fin H} (hj : j.val ≤ k) :
    stageOneOneEmpOcc ξ (extendPrefixData (H := H) τ s₁ a₁) π j =
      stageOneOneEmpOcc ξ (extendPrefixData (H := H) τ s₂ a₂) π j :=
  stageOneOneEmpOcc_congr ξ π
    (prefixRoundEq_mono hj (prefixRoundEq_extendPrefixData τ s₁ s₂ a₁ a₂))

/-- `stageOneOneExplorePolicy K ξ data j` depends only on `prefixRoundEq` up to `j.val`. -/
theorem stageOneOneExplorePolicy_congr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    {data₁ data₂ : StageOneOneData H N S A} {j : Fin H}
    (hpre : prefixRoundEq data₁ data₂ j.val) :
    stageOneOneExplorePolicy K ξ data₁ j = stageOneOneExplorePolicy K ξ data₂ j := by
  rw [prefixRoundEq_iff] at hpre
  rw [stageOneOneExplorePolicy_def, stageOneOneExplorePolicy_def, hpre.1]
  exact algSubroutineStepDP_congr_lt K (initEmpStateDist data₂.1) fun i hi ↦
    stageOneOnePKernel_congr ξ fun hiH ↦ hpre.2 ⟨i.val, hiH⟩ hi

/-- `stageOneOneEmpMeanOcc K ξ data j` depends only on `prefixRoundEq` up to `j.val`. -/
theorem stageOneOneEmpMeanOcc_congr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    {data₁ data₂ : StageOneOneData H N S A} {j : Fin H}
    (hpre : prefixRoundEq data₁ data₂ j.val) :
    stageOneOneEmpMeanOcc K ξ data₁ j = stageOneOneEmpMeanOcc K ξ data₂ j := by
  ext s a; simp only [stageOneOneEmpMeanOcc_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [stageOneOneExplorePolicy_congr K ξ hpre, stageOneOneEmpOcc_congr ξ π hpre]

/-- `betaStepTerm P ξ data π j h s a` depends only on `prefixRoundEq` up to `j.val + 1`
(i.e. `data.1` and rounds `i.val ≤ j.val`). -/
theorem betaStepTerm_congr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    {data₁ data₂ : StageOneOneData H N S A} (π : Fin H → S → A) {j h : Fin H}
    (hpre : prefixRoundEq data₁ data₂ (j.val + 1)) (s : S) (a : A) :
    betaStepTerm P ξ data₁ π j h s a = betaStepTerm P ξ data₂ π j h s a := by
  by_cases hj : j.val < h.val
  · have hjH : j.val < H - 1 := Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)
    have hj_eq : data₁.2 ⟨j.val, hjH⟩ = data₂.2 ⟨j.val, hjH⟩ :=
      ((prefixRoundEq_iff _ _ _).mp hpre).2 ⟨j.val, hjH⟩ (Nat.lt_succ_self _)
    have hocc := stageOneOneEmpOcc_congr ξ π (prefixRoundEq_mono (Nat.le_succ _) hpre)
    simp only [betaStepTerm_apply, dite_eq_left hj, hj_eq, hocc]
  · simp only [betaStepTerm_apply, dite_eq_right hj]

/-- `stageOneOneBetaErr P ξ data π h s a` depends only on `prefixRoundEq` up to `h.val`. -/
theorem stageOneOneBetaErr_congr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    {data₁ data₂ : StageOneOneData H N S A} (π : Fin H → S → A) {h : Fin H}
    (hpre : prefixRoundEq data₁ data₂ h.val) (s : S) (a : A) :
    stageOneOneBetaErr P ξ data₁ π h s a = stageOneOneBetaErr P ξ data₂ π h s a := by
  simp only [stageOneOneBetaErr_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact betaStepTerm_congr P ξ π
    (prefixRoundEq_mono (Finset.mem_filter.mp hj).2 hpre) s a

/-- `stageOneOneLowVisitErr P ξ data π h s a` depends only on `prefixRoundEq` up to `h.val`. -/
theorem stageOneOneLowVisitErr_congr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    {data₁ data₂ : StageOneOneData H N S A} (π : Fin H → S → A) {h : Fin H}
    (hpre : prefixRoundEq data₁ data₂ h.val) (s : S) (a : A) :
    stageOneOneLowVisitErr P ξ data₁ π h s a = stageOneOneLowVisitErr P ξ data₂ π h s a := by
  simp only [stageOneOneLowVisitErr_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjh : j.val < h.val := (Finset.mem_filter.mp hj).2
  have hjH : j.val < H - 1 := Nat.lt_of_lt_of_le hjh (Nat.le_sub_one_of_lt h.isLt)
  have hj_eq : data₁.2 ⟨j.val, hjH⟩ = data₂.2 ⟨j.val, hjH⟩ :=
    ((prefixRoundEq_iff _ _ _).mp hpre).2 ⟨j.val, hjH⟩ hjh
  have hocc := stageOneOneEmpOcc_congr ξ π (prefixRoundEq_mono hjh.le hpre)
  simp only [dite_eq_left hjh, hj_eq, hocc]

end PrefixCongruence

/-! ### 5. Low-visit error sum bound -/

section LowVisitSumBound

private lemma sum_stageOneOneEmpOcc_div_le {H N K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A] (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hN : 1 ≤ N) {ξ : ℝ} (_hξ : 0 ≤ ξ) (data : StageOneOneData H N S A) (π : Fin H → S → A)
    (j : Fin H) :
    ∑ s : S, ∑ a : A, stageOneOneEmpOcc ξ data π j s a /
        (1 / ((K : ℝ) * (H : ℝ)) + stageOneOneEmpMeanOcc K ξ data j s a) ≤
      2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
  simp_rw [stageOneOneEmpMeanOcc_apply, stageOneOneExplorePolicy_def, stageOneOneEmpOcc_apply]
  exact (algSubroutineStepDP_empOcc_ratio_le hK hH (initEmpStateDist_nonneg data.1)
    (sum_initEmpStateDist_eq_one hN data.1).le (stageOneOnePKernel_nonneg ξ data)
    (sum_stageOneOnePKernel_le_one_all ξ data) j π).1

/-- Deterministic Step 2.2 sum bound on `stageOneOneLowVisitErr` given low-visit bounds on
`stageOneOneEmpMeanOcc`. -/
theorem sum_stageOneOneLowVisitErr_le {H N K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hN : 1 ≤ N) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : Fin H → S → A → PMF S) (data : StageOneOneData H N S A) (π : Fin H → S → A)
    (h : Fin H)
    (hlow : ∀ (j : Fin H) (hjH : j.val < H - 1), j.val < h.val → ∀ s_j a_j,
      (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) ≤ ξ →
      stageOneOneEmpMeanOcc K ξ data j s_j a_j ≤ (6.5 : ℝ) * ξ / (N : ℝ)) :
    ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
      2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
        13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ε : ℝ := 1 / ((K : ℝ) * (H : ℝ))
  let flt := Finset.univ.filter (fun j : Fin H ↦ j.val < h.val)
  have hswap : (∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a) =
      ∑ j ∈ flt, if hjH : j.val < H - 1 then
        ∑ s_j : S, ∑ a_j : A,
          if (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) ≤ ξ then
            stageOneOneEmpOcc ξ data π j s_j a_j else 0
      else 0 := by
    simp_rw [stageOneOneLowVisitErr_def]; rw [sum_comm_pair]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjh : j.val < h.val := (Finset.mem_filter.mp hj).2
    have hjH : j.val < H - 1 := Nat.lt_of_lt_of_le hjh (Nat.le_sub_one_of_lt h.isLt)
    simp only [dite_eq_left hjh, dite_eq_left hjH]
    rw [sum_comm_pair]; refine Finset.sum_congr rfl fun s_j _ ↦ ?_
    rw [sum_comm_pair]; refine Finset.sum_congr rfl fun a_j _ ↦ ?_
    split_ifs
    · simp_rw [← Finset.mul_sum, sum_stateActionTrans_eq_one P _ hjh.le s_j a_j, mul_one]
    · simp
  have hj_le (j : Fin H) (hjH : j.val < H - 1) (hjh : j.val < h.val) :
      (∑ s_j : S, ∑ a_j : A,
        if (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) ≤ ξ then
          stageOneOneEmpOcc ξ data π j s_j a_j else 0) ≤
        (ε + (6.5 : ℝ) * ξ / (N : ℝ)) * (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
    let d := stageOneOneEmpOcc ξ data π j
    let m := stageOneOneEmpMeanOcc K ξ data j
    let sVec := (data.2 ⟨j.val, hjH⟩).1; let aVec := (data.2 ⟨j.val, hjH⟩).2.1
    calc ∑ s_j : S, ∑ a_j : A,
          (if (visitCount sVec aVec s_j a_j : ℝ) ≤ ξ then d s_j a_j else 0)
        ≤ ∑ s_j : S, ∑ a_j : A, (ε + (6.5 : ℝ) * ξ / (N : ℝ)) *
            (d s_j a_j / (ε + m s_j a_j)) := by
          refine Finset.sum_le_sum fun s_j _ ↦ Finset.sum_le_sum fun a_j _ ↦ ?_
          have hd_nn := stageOneOneEmpOcc_nonneg ξ data π j s_j a_j
          have hden : 0 < ε + m s_j a_j := add_pos_of_pos_of_nonneg (by positivity)
            (stageOneOneEmpMeanOcc_nonneg K ξ data j s_j a_j)
          split_ifs with hle
          · have hnum : ε + m s_j a_j ≤ ε + (6.5 : ℝ) * ξ / (N : ℝ) :=
              add_le_add le_rfl (hlow j hjH hjh s_j a_j hle)
            calc d s_j a_j = (ε + m s_j a_j) * (d s_j a_j / (ε + m s_j a_j)) :=
                  (mul_div_cancel₀ _ hden.ne').symm
              _ ≤ (ε + (6.5 : ℝ) * ξ / (N : ℝ)) * (d s_j a_j / (ε + m s_j a_j)) :=
                  mul_le_mul_of_nonneg_right hnum (div_nonneg hd_nn hden.le)
          · exact mul_nonneg (by positivity) (div_nonneg hd_nn hden.le)
      _ = (ε + (6.5 : ℝ) * ξ / (N : ℝ)) * ∑ s_j : S, ∑ a_j : A, d s_j a_j / (ε + m s_j a_j) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (ε + (6.5 : ℝ) * ξ / (N : ℝ)) * (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_stageOneOneEmpOcc_div_le hK hH hN hξ data π j)
            (by positivity)
  have hflt_card : (flt.card : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin H)) _).trans_eq
      (Fintype.card_fin H)
  calc ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a
      ≤ ∑ _j ∈ flt, (ε + (6.5 : ℝ) * ξ / (N : ℝ)) *
          (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
        rw [hswap]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjh : j.val < h.val := (Finset.mem_filter.mp hj).2
        have hjH : j.val < H - 1 := Nat.lt_of_lt_of_le hjh (Nat.le_sub_one_of_lt h.isLt)
        rw [dite_eq_left hjH]
        exact hj_le j hjH hjh
    _ = (flt.card : ℝ) * ((ε + (6.5 : ℝ) * ξ / (N : ℝ)) *
          (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H : ℝ) * ((ε + (6.5 : ℝ) * ξ / (N : ℝ)) *
          (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))) :=
        mul_le_mul_of_nonneg_right hflt_card (by positivity)
    _ = 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
          13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ) := by
        dsimp only [ε]; field_simp [hKpos.ne', hHpos.ne', hNpos.ne']; ring

/-- Step 2.2 sum bound on `stageOneOneLowVisitErr` derived from the population mean occupancy
low-visit bound `meanD ≤ 3 * ξ / N` and inductive lower bound `(1/2) * d̂ - ξ/(4N) ≤ d`. -/
theorem sum_stageOneOneLowVisitErr_le_of_meanD_bound {H N K : ℕ} {S A : Type*} [Fintype S]
    [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hN : 1 ≤ N) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (data : StageOneOneData H N S A)
    (π : Fin H → S → A) (h : Fin H)
    (hmeanD : ∀ (j : Fin H) (hjH : j.val < H - 1), j.val < h.val → ∀ s_j a_j,
      (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) ≤ ξ →
      (∑ π' : Fin H → S → A,
        (stageOneOneExplorePolicy K ξ data j π').toReal * detOcc P ρ π' j s_j a_j) ≤
        3 * ξ / (N : ℝ))
    (hIH : ∀ j : Fin H, j.val < h.val → ∀ π' s_j a_j,
      (1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π' j s_j a_j - ξ / (4 * (N : ℝ)) ≤
        detOcc P ρ π' j s_j a_j) :
    ∑ s : S, ∑ a : A, stageOneOneLowVisitErr P ξ data π h s a ≤
      2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (K : ℝ) +
        13 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (H : ℝ) * ξ / (N : ℝ) := by
  refine sum_stageOneOneLowVisitErr_le hK hH hN hξ P data π h fun j hjH hj s_j a_j hle ↦ ?_
  have hhalf : (1 / 2 : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j - ξ / (4 * (N : ℝ)) ≤
      3 * ξ / (N : ℝ) := by
    calc (1 / 2 : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j - ξ / (4 * (N : ℝ))
        = ∑ π' : Fin H → S → A, (stageOneOneExplorePolicy K ξ data j π').toReal *
            ((1 / 2 : ℝ) * stageOneOneEmpOcc ξ data π' j s_j a_j - ξ / (4 * (N : ℝ))) := by
          rw [stageOneOneEmpMeanOcc_apply]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
            one_mul, mul_left_comm, ← Finset.mul_sum]
      _ ≤ ∑ π' : Fin H → S → A, (stageOneOneExplorePolicy K ξ data j π').toReal *
            detOcc P ρ π' j s_j a_j :=
          Finset.sum_le_sum fun π' _ ↦
            mul_le_mul_of_nonneg_left (hIH j hj π' s_j a_j) ENNReal.toReal_nonneg
      _ ≤ 3 * ξ / (N : ℝ) := hmeanD j hjH hj s_j a_j hle
  have h65 : (6.5 : ℝ) * ξ / (N : ℝ) = 2 * (3 * ξ / (N : ℝ) + ξ / (4 * (N : ℝ))) := by ring
  linarith

end LowVisitSumBound

/-! ### 6. Fluctuation summand bounds -/

section BetaSummandBounds

/-- Single-episode summand for `betaStepTerm` at round `j`, sample `n`, and next state
`sNext` (zero when `h.val ≤ j.val`). -/
def betaStepSummand {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (j h : Fin H)
    (s : S) (a : A) (n : Fin N) (sNext : S) : ℝ :=
  if hj : j.val < h.val then
    let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
    let r := data.2 ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)⟩
    let sVec := r.1; let aVec := r.2.1
    let s_j := sVec n; let a_j := aVec n
    if ξ < (visitCount sVec aVec s_j a_j : ℝ) then
      (stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
        ∑ s' : S, ((if sNext = s' then (1 : ℝ) else 0) - (P j s_j a_j s').toReal) *
          stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
    else 0
  else 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.betaStepSummand`. -/
theorem betaStepSummand_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (j h : Fin H)
    (s : S) (a : A) :
    betaStepSummand P ξ data π j h s a = fun n sNext ↦
      if hj : j.val < h.val then
        let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
        let r := data.2 ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)⟩
        let sVec := r.1; let aVec := r.2.1
        let s_j := sVec n; let a_j := aVec n
        if ξ < (visitCount sVec aVec s_j a_j : ℝ) then
          (stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
            ∑ s' : S, ((if sNext = s' then (1 : ℝ) else 0) - (P j s_j a_j s').toReal) *
              stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
        else 0
      else 0 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.betaStepSummand`. -/
@[simp, grind =]
theorem betaStepSummand_apply {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (j h : Fin H)
    (s : S) (a : A) (n : Fin N) (sNext : S) :
    betaStepSummand P ξ data π j h s a n sNext =
      if hj : j.val < h.val then
        let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
        let r := data.2 ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)⟩
        let sVec := r.1; let aVec := r.2.1
        let s_j := sVec n; let a_j := aVec n
        if ξ < (visitCount sVec aVec s_j a_j : ℝ) then
          (stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
            ∑ s' : S, ((if sNext = s' then (1 : ℝ) else 0) - (P j s_j a_j s').toReal) *
              stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
        else 0
      else 0 := by rfl

/-- Exact equality writing `betaStepTerm` as the sum over `n : Fin N` of `betaStepSummand`. -/
theorem betaStepTerm_eq_sum_betaStepSummand {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {j : Fin H} (hjH : j.val < H - 1)
    (h : Fin H) (s : S) (a : A) :
    betaStepTerm P ξ data π j h s a =
      ∑ n : Fin N, betaStepSummand P ξ data π j h s a n
        ((data.2 ⟨j.val, hjH⟩).2.2 ((data.2 ⟨j.val, hjH⟩).1 n)
          ((data.2 ⟨j.val, hjH⟩).2.1 n) n) := by
  by_cases hj : j.val < h.val
  · simp only [betaStepTerm_apply, betaStepSummand_apply, dite_eq_left hj]
    have hmove (r : StageOneRound S A N) s_j a_j :
        (if ξ < (visitCount r.1 r.2.1 s_j a_j : ℝ) then
          (stageOneOneEmpOcc ξ data π j s_j a_j /
            (visitCount r.1 r.2.1 s_j a_j : ℝ)) *
            ∑ n : Fin N, if r.1 n = s_j ∧ r.2.1 n = a_j then
              ∑ s' : S, ((if r.2.2 s_j a_j n = s' then (1 : ℝ) else 0) -
                (P j s_j a_j s').toReal) *
                stateActionTrans P (detToMarkovPolicy π)
                  ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩ s'
                  (π ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩ s') h s a
            else 0
        else 0) =
        ∑ n : Fin N, if r.1 n = s_j ∧ r.2.1 n = a_j then
          if ξ < (visitCount r.1 r.2.1 s_j a_j : ℝ) then
            (stageOneOneEmpOcc ξ data π j s_j a_j /
              (visitCount r.1 r.2.1 s_j a_j : ℝ)) *
              ∑ s' : S, ((if r.2.2 s_j a_j n = s' then (1 : ℝ) else 0) -
                (P j s_j a_j s').toReal) *
                stateActionTrans P (detToMarkovPolicy π)
                  ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩ s'
                  (π ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩ s') h s a
          else 0
        else 0 := by
      split_ifs
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
      · simp
    simp_rw [hmove (data.2 ⟨j.val, _⟩)]; rw [sum_comm_pair]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_eq_single ((data.2 ⟨j.val, hjH⟩).1 n)]
    · rw [Finset.sum_eq_single ((data.2 ⟨j.val, hjH⟩).2.1 n)]
      · exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨rfl, rfl⟩ hnot
      · intro a_j _ ha; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 ha.symm
      · simp
    · intro s_j _ hs
      exact Finset.sum_eq_zero fun a_j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hs.symm
    · simp
  · simp_rw [betaStepTerm_apply, betaStepSummand_apply, dite_eq_right hj]; simp

private lemma sum_ite_sub_pmf_mul {S : Type*} [Fintype S] [DecidableEq S]
    (p : PMF S) (T : S → ℝ) (sNext : S) :
    (∑ s' : S, ((if sNext = s' then (1 : ℝ) else 0) - (p s').toReal) * T s') =
      T sNext - ∑ s' : S, (p s').toReal * T s' := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
  rw [Finset.sum_eq_single sNext]
  · simp
  · intro s' _ hs'; simp [hs'.symm]
  · simp

private lemma abs_sub_sum_pmf_mul_le_one {S : Type*} [Fintype S] (p : PMF S) {T : S → ℝ}
    (hT : ∀ s', 0 ≤ T s' ∧ T s' ≤ 1) (sNext : S) :
    |T sNext - ∑ s' : S, (p s').toReal * T s'| ≤ 1 := by
  have hμ_nn : 0 ≤ ∑ s' : S, (p s').toReal * T s' :=
    Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hT s').1
  have hμ_le1 : ∑ s' : S, (p s').toReal * T s' ≤ 1 := calc
    ∑ s' : S, (p s').toReal * T s' ≤ ∑ s' : S, (p s').toReal * 1 :=
      Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hT s').2 ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]
  exact abs_le.mpr ⟨by linarith [(hT sNext).1], by linarith [(hT sNext).2]⟩

private lemma sum_pmf_mul_sub_sq_le {S : Type*} [Fintype S] (p : PMF S) {T : S → ℝ}
    (hT : ∀ s', 0 ≤ T s' ∧ T s' ≤ 1) :
    (∑ sNext : S, (p sNext).toReal * (T sNext - ∑ s' : S, (p s').toReal * T s') ^ 2) ≤
      ∑ sNext : S, (p sNext).toReal * T sNext := by
  let μ := ∑ s' : S, (p s').toReal * T s'
  have hexp : (∑ sNext : S, (p sNext).toReal * (T sNext - μ) ^ 2) =
      (∑ sNext : S, (p sNext).toReal * T sNext ^ 2) - μ ^ 2 := by
    have hsub sNext : (p sNext).toReal * (T sNext - μ) ^ 2 =
        (p sNext).toReal * T sNext ^ 2 - 2 * μ * ((p sNext).toReal * T sNext) +
          μ ^ 2 * (p sNext).toReal := by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      PMF.sum_toReal_eq_one]
    dsimp only [μ]; ring
  have hsq : (∑ sNext : S, (p sNext).toReal * T sNext ^ 2) ≤
      ∑ sNext : S, (p sNext).toReal * T sNext := by
    refine Finset.sum_le_sum fun sNext _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    nlinarith [(hT sNext).1, (hT sNext).2]
  linarith [sq_nonneg μ]

private lemma stageOneOneEmpOcc_div_visitCount_le {H N K : ℕ} {S A : Type*} [Fintype S]
    [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty A]
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hN : 1 ≤ N) (hNKH : N ≤ K * H) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {j : Fin H} (hjH : j.val < H - 1)
    {s_j : S} {a_j : A}
    (hvisit : (1 / 8 : ℝ) * ((N : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j + 1) ≤
      (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ)) :
    stageOneOneEmpOcc ξ data π j s_j a_j /
        (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) ≤
      16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ) := by
  let _ : Nonempty S := ⟨s_j⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNKHr : (N : ℝ) ≤ (K : ℝ) * (H : ℝ) := by exact_mod_cast hNKH
  let ε : ℝ := 1 / ((K : ℝ) * (H : ℝ))
  let m : ℝ := stageOneOneEmpMeanOcc K ξ data j s_j a_j
  let d : ℝ := stageOneOneEmpOcc ξ data π j s_j a_j
  let cnt : ℝ := (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ)
  have hd_nn : 0 ≤ d := stageOneOneEmpOcc_nonneg ξ data π j s_j a_j
  have hε_pos : 0 < ε := div_pos one_pos (mul_pos hKpos hHpos)
  have hεm_pos : 0 < ε + m := add_pos_of_pos_of_nonneg hε_pos (stageOneOneEmpMeanOcc_nonneg ..)
  have hlb : ((N : ℝ) / 8) * (ε + m) ≤ cnt := by
    have hε_le : ε ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos hNKHr
    calc ((N : ℝ) / 8) * (ε + m) ≤ ((N : ℝ) / 8) * (1 / (N : ℝ) + m) := by gcongr
      _ = (1 / 8 : ℝ) * ((N : ℝ) * m + 1) := by field_simp [hNpos.ne']; ring
      _ ≤ cnt := hvisit
  have hinv : 1 / cnt ≤ (8 / (N : ℝ)) / (ε + m) := by
    rw [show (8 / (N : ℝ)) / (ε + m) = 1 / (((N : ℝ) / 8) * (ε + m)) by
      field_simp [hNpos.ne', hεm_pos.ne']]
    exact one_div_le_one_div_of_le (by positivity) hlb
  have hterm : d / (ε + m) ≤ 2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by
    let f s' a' := stageOneOneEmpOcc ξ data π j s' a' /
      (ε + stageOneOneEmpMeanOcc K ξ data j s' a')
    have hf_nn s' a' : 0 ≤ f s' a' := div_nonneg (stageOneOneEmpOcc_nonneg ..)
      (add_pos_of_pos_of_nonneg hε_pos (stageOneOneEmpMeanOcc_nonneg ..)).le
    have h1 : f s_j a_j ≤ ∑ a' : A, f s_j a' :=
      Finset.single_le_sum (fun a' _ ↦ hf_nn s_j a') (Finset.mem_univ a_j)
    have h2 : (∑ a' : A, f s_j a') ≤ ∑ s' : S, ∑ a' : A, f s' a' :=
      Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ hf_nn s' a')
        (Finset.mem_univ s_j)
    exact (h1.trans h2).trans (sum_stageOneOneEmpOcc_div_le hK hH hN hξ data π j)
  calc d / cnt = d * (1 / cnt) := div_eq_mul_one_div d cnt
    _ ≤ d * ((8 / (N : ℝ)) / (ε + m)) := mul_le_mul_of_nonneg_left hinv hd_nn
    _ = (8 / (N : ℝ)) * (d / (ε + m)) := by ring
    _ ≤ (8 / (N : ℝ)) * (2 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = 16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ) := by ring

/-- Conditional mean zero of `betaStepSummand` given `P j sVec n aVec n`. -/
theorem sum_P_mul_betaStepSummand_eq_zero {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {j : Fin H} (hjH : j.val < H - 1)
    (h : Fin H) (s : S) (a : A) (n : Fin N) :
    ∑ sNext : S,
        (P j ((data.2 ⟨j.val, hjH⟩).1 n) ((data.2 ⟨j.val, hjH⟩).2.1 n) sNext).toReal *
          betaStepSummand P ξ data π j h s a n sNext = 0 := by
  by_cases hj : j.val < h.val
  · simp only [betaStepSummand_apply, dite_eq_left hj]
    split_ifs with hgt
    · let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
      simp_rw [sum_ite_sub_pmf_mul]
      let p := P j ((data.2 ⟨j.val, hjH⟩).1 n) ((data.2 ⟨j.val, hjH⟩).2.1 n)
      let T s' := stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
      have hinner : (∑ sNext : S, (p sNext).toReal * (T sNext - ∑ s' : S, (p s').toReal * T s')) =
          0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
          one_mul, sub_self]
      change ∑ sNext : S, (p sNext).toReal * (_ * (T sNext - ∑ s' : S, (p s').toReal * T s')) = 0
      simp_rw [mul_left_comm (p _).toReal, ← Finset.mul_sum]; rw [hinner, mul_zero]
    · simp
  · simp_rw [betaStepSummand_apply, dite_eq_right hj]; simp

/-- Pointwise bound `|betaStepSummand ...| ≤ 16 * |S| * |A| / N` (`eq:Lj-UB-lemma-2`). -/
theorem abs_betaStepSummand_le {H N K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hN : 1 ≤ N) (hNKH : N ≤ K * H)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (P : Fin H → S → A → PMF S) (data : StageOneOneData H N S A)
    (π : Fin H → S → A) {j : Fin H} (hjH : j.val < H - 1) (h : Fin H) (s : S) (a : A)
    (n : Fin N) (sNext : S)
    (hvisit : ∀ s_j a_j,
      ξ < (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) →
      (1 / 8 : ℝ) * ((N : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j + 1) ≤
        (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ)) :
    |betaStepSummand P ξ data π j h s a n sNext| ≤
      16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ) := by
  by_cases hj : j.val < h.val
  · simp only [betaStepSummand_apply, dite_eq_left hj]
    split_ifs with hgt
    · let sVec := (data.2 ⟨j.val, hjH⟩).1; let aVec := (data.2 ⟨j.val, hjH⟩).2.1
      let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
      let T s' := stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
      rw [sum_ite_sub_pmf_mul (P j (sVec n) (aVec n)) T sNext, abs_mul]
      have hc_nn : 0 ≤ stageOneOneEmpOcc ξ data π j (sVec n) (aVec n) /
          (visitCount sVec aVec (sVec n) (aVec n) : ℝ) :=
        div_nonneg (stageOneOneEmpOcc_nonneg ξ data π j _ _) (Nat.cast_nonneg _)
      rw [abs_of_nonneg hc_nn]
      have hc_le :=
        stageOneOneEmpOcc_div_visitCount_le hK hH hN hNKH hξ data π hjH (hvisit _ _ hgt)
      have hdiff_le : |T sNext - ∑ s' : S, (P j (sVec n) (aVec n) s').toReal * T s'| ≤ 1 :=
        abs_sub_sum_pmf_mul_le_one (P j (sVec n) (aVec n)) (fun s' ↦
          ⟨stateActionTrans_nonneg P _ jSucc s' _ h s a,
            stateActionTrans_le_one P _ jSucc s' _ h s a⟩) sNext
      calc (stageOneOneEmpOcc ξ data π j (sVec n) (aVec n) /
              (visitCount sVec aVec (sVec n) (aVec n) : ℝ)) *
            |T sNext - ∑ s' : S, (P j (sVec n) (aVec n) s').toReal * T s'|
          ≤ (16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ)) * 1 :=
            mul_le_mul hc_le hdiff_le (abs_nonneg _) (by positivity)
        _ = 16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ) := mul_one _
    · simp only [abs_zero]; positivity
  · simp only [betaStepSummand_apply, dite_eq_right hj, abs_zero]; positivity

/-- Conditional second-moment sum bound for `betaStepSummand` (`eq:Vj-UB-lemma-2`). -/
theorem sum_P_mul_betaStepSummand_sq_le {H N K : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hN : 1 ≤ N) (hNKH : N ≤ K * H)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) {j : Fin H} (hjH : j.val < H - 1)
    (h : Fin H) (s : S) (a : A)
    (hvisit : ∀ s_j a_j,
      ξ < (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ) →
      (1 / 8 : ℝ) * ((N : ℝ) * stageOneOneEmpMeanOcc K ξ data j s_j a_j + 1) ≤
        (visitCount (data.2 ⟨j.val, hjH⟩).1 (data.2 ⟨j.val, hjH⟩).2.1 s_j a_j : ℝ))
    (hocc : ∀ s_j a_j, stageOneOneEmpOcc ξ data π j s_j a_j ≤
      2 * detOcc P ρ π j s_j a_j + ξ / (2 * (N : ℝ))) :
    (∑ n : Fin N, ∑ sNext : S,
        (P j ((data.2 ⟨j.val, hjH⟩).1 n) ((data.2 ⟨j.val, hjH⟩).2.1 n) sNext).toReal *
          (betaStepSummand P ξ data π j h s a n sNext) ^ 2) ≤
      (16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ)) *
        (2 * detOcc P ρ π h s a +
          (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (2 * (N : ℝ))) := by
  have hdet_nn : 0 ≤ detOcc P ρ π h s a := by rw [detOcc_def]; exact occ_nonneg P ρ _ h s a
  by_cases hj : j.val < h.val
  · let sVec := (data.2 ⟨j.val, hjH⟩).1; let aVec := (data.2 ⟨j.val, hjH⟩).2.1
    let jSucc : Fin H := ⟨j.val + 1, Nat.lt_of_le_of_lt hj h.isLt⟩
    let T s' := stateActionTrans P (detToMarkovPolicy π) jSucc s' (π jSucc s') h s a
    let L : ℝ := 16 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / (N : ℝ)
    let w (s_j : S) (a_j : A) : ℝ :=
      if ξ < (visitCount sVec aVec s_j a_j : ℝ) then
        (stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
          stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a
      else 0
    have hvar s_j a_j :
        (∑ sNext : S, (P j s_j a_j sNext).toReal *
          (T sNext - ∑ s' : S, (P j s_j a_j s').toReal * T s') ^ 2) ≤
          stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a := by
      refine (sum_pmf_mul_sub_sq_le (P j s_j a_j) fun s' ↦
        ⟨stateActionTrans_nonneg P _ jSucc s' _ h s a,
          stateActionTrans_le_one P _ jSucc s' _ h s a⟩).trans_eq ?_
      rw [← step_trans_mul_stateActionTrans P (detToMarkovPolicy π) hj s_j s a_j a]
      refine Finset.sum_congr rfl fun sNext _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_detToMarkovPolicy_mul]; rfl
    have hn_le (n : Fin N) :
        (∑ sNext : S, (P j (sVec n) (aVec n) sNext).toReal *
          (betaStepSummand P ξ data π j h s a n sNext) ^ 2) ≤ L * w (sVec n) (aVec n) := by
      simp only [betaStepSummand_apply, dite_eq_left hj]; dsimp only [w]
      split_ifs with hgt
      · let c := stageOneOneEmpOcc ξ data π j (sVec n) (aVec n) /
          (visitCount sVec aVec (sVec n) (aVec n) : ℝ)
        have hc_nn : 0 ≤ c :=
          div_nonneg (stageOneOneEmpOcc_nonneg ξ data π j _ _) (Nat.cast_nonneg _)
        have hc_le : c ≤ L :=
          stageOneOneEmpOcc_div_visitCount_le hK hH hN hNKH hξ data π hjH (hvisit _ _ hgt)
        have hsum_eq : (∑ sNext : S, (P j (sVec n) (aVec n) sNext).toReal *
            (c * ∑ s' : S, ((if sNext = s' then (1 : ℝ) else 0) -
              (P j (sVec n) (aVec n) s').toReal) * T s') ^ 2) =
            c ^ 2 * ∑ sNext : S, (P j (sVec n) (aVec n) sNext).toReal *
              (T sNext - ∑ s' : S, (P j (sVec n) (aVec n) s').toReal * T s') ^ 2 := by
          simp_rw [sum_ite_sub_pmf_mul, mul_pow, mul_left_comm _ (c ^ 2), ← Finset.mul_sum]
        rw [hsum_eq]
        have htr_nn := stateActionTrans_nonneg P (detToMarkovPolicy π) j (sVec n) (aVec n) h s a
        calc c ^ 2 * ∑ sNext : S, (P j (sVec n) (aVec n) sNext).toReal *
                (T sNext - ∑ s' : S, (P j (sVec n) (aVec n) s').toReal * T s') ^ 2
            ≤ c ^ 2 * stateActionTrans P (detToMarkovPolicy π) j (sVec n) (aVec n) h s a :=
              mul_le_mul_of_nonneg_left (hvar _ _) (sq_nonneg c)
          _ ≤ L * (c * stateActionTrans P (detToMarkovPolicy π) j (sVec n) (aVec n) h s a) := by
              rw [sq, mul_assoc]
              exact mul_le_mul_of_nonneg_right hc_le (mul_nonneg hc_nn htr_nn)
      · simp
    have hsplit_n (n : Fin N) : w (sVec n) (aVec n) =
        ∑ s_j : S, ∑ a_j : A, if sVec n = s_j ∧ aVec n = a_j then w s_j a_j else 0 := by
      symm
      rw [Finset.sum_eq_single (sVec n)]
      · rw [Finset.sum_eq_single (aVec n)]
        · exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨rfl, rfl⟩ hnot
        · intro a_j _ ha; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 ha.symm
        · simp
      · intro s_j _ hs
        exact Finset.sum_eq_zero fun a_j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hs.symm
      · simp
    have hgroup : (∑ n : Fin N, w (sVec n) (aVec n)) ≤ ∑ s_j : S, ∑ a_j : A,
        stageOneOneEmpOcc ξ data π j s_j a_j *
          stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a := by
      simp_rw [hsplit_n]; rw [← sum_comm_pair]
      refine Finset.sum_le_sum fun s_j _ ↦ Finset.sum_le_sum fun a_j _ ↦ ?_
      dsimp only [w]; split_ifs with hgt
      · have hne : (visitCount sVec aVec s_j a_j : ℝ) ≠ 0 := (hξ.trans_lt hgt).ne'
        have hvc : (∑ n : Fin N, if sVec n = s_j ∧ aVec n = a_j then (1 : ℝ) else 0) =
            (visitCount sVec aVec s_j a_j : ℝ) := by
          rw [visitCount_eq_sum_ite, Nat.cast_sum]
          simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have hcnt : (∑ n : Fin N, if sVec n = s_j ∧ aVec n = a_j then
            (stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
              stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a else 0) =
            (visitCount sVec aVec s_j a_j : ℝ) *
              ((stageOneOneEmpOcc ξ data π j s_j a_j / (visitCount sVec aVec s_j a_j : ℝ)) *
                stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a) := by
          rw [← hvc, Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
        rw [hcnt, ← mul_assoc, mul_div_cancel₀ _ hne]
      · simp only [ite_self, Finset.sum_const_zero]
        exact mul_nonneg (stageOneOneEmpOcc_nonneg ξ data π j s_j a_j)
          (stateActionTrans_nonneg P _ j s_j a_j h s a)
    have hocc_sum : (∑ s_j : S, ∑ a_j : A, stageOneOneEmpOcc ξ data π j s_j a_j *
          stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a) ≤
        2 * detOcc P ρ π h s a +
          (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (2 * (N : ℝ)) := by
      have hpush : (∑ s_j : S, ∑ a_j : A, detOcc P ρ π j s_j a_j *
          stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a) = detOcc P ρ π h s a := by
        rw [detOcc_def]; exact sum_occ_mul_stateActionTrans P ρ (detToMarkovPolicy π) hj.le s a
      calc (∑ s_j : S, ∑ a_j : A, stageOneOneEmpOcc ξ data π j s_j a_j *
              stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a)
          ≤ ∑ s_j : S, ∑ a_j : A, (2 * detOcc P ρ π j s_j a_j + ξ / (2 * (N : ℝ))) *
              stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a :=
            Finset.sum_le_sum fun s_j _ ↦ Finset.sum_le_sum fun a_j _ ↦
              mul_le_mul_of_nonneg_right (hocc s_j a_j)
                (stateActionTrans_nonneg P _ j s_j a_j h s a)
        _ = 2 * detOcc P ρ π h s a + (ξ / (2 * (N : ℝ))) * ∑ s_j : S, ∑ a_j : A,
              stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hpush]
        _ ≤ 2 * detOcc P ρ π h s a + (ξ / (2 * (N : ℝ))) * ∑ _s_j : S, ∑ _a_j : A, (1 : ℝ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun s_j _ ↦ Finset.sum_le_sum fun a_j _ ↦
                stateActionTrans_le_one P _ j s_j a_j h s a) (by positivity))
        _ = 2 * detOcc P ρ π h s a +
              (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (2 * (N : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc (∑ n : Fin N, ∑ sNext : S, (P j (sVec n) (aVec n) sNext).toReal *
            (betaStepSummand P ξ data π j h s a n sNext) ^ 2)
        ≤ ∑ n : Fin N, L * w (sVec n) (aVec n) := Finset.sum_le_sum fun n _ ↦ hn_le n
      _ = L * ∑ n : Fin N, w (sVec n) (aVec n) := (Finset.mul_sum _ _ _).symm
      _ ≤ L * (2 * detOcc P ρ π h s a +
            (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ξ / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (hgroup.trans hocc_sum) (by positivity)
  · have hzero : (∑ n : Fin N, ∑ sNext : S,
        (P j ((data.2 ⟨j.val, hjH⟩).1 n) ((data.2 ⟨j.val, hjH⟩).2.1 n) sNext).toReal *
          (betaStepSummand P ξ data π j h s a n sNext) ^ 2) = 0 := by
      simp_rw [betaStepSummand_apply, dite_eq_right hj]; simp
    rw [hzero]; positivity

end BetaSummandBounds

end Papers.arxiv_2304_07278

