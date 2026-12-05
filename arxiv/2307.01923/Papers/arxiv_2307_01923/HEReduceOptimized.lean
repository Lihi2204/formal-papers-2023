module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.HECircuitsAndComplexity

import Mathlib.Tactic.Ring

/-!
# Optimized Homomorphic Reduction (`HE-Reduce-Optimized`, Algorithm 7)

This module formalizes Algorithm 7 (`HE-Reduce-Optimized`) from Section 4.1 via cumulative gated
modulo-2 updates (`cumModTwoUpdateRect`, `cumModTwoUpdate`, `heReduceOptInnerLoop`,
`heReduceOptInner`, `heReduceOptColStep`, `heReduceOptCol`, `heReduceOptimizedAux`,
`heReduceOptimizedRect`, `heReduceOptimized`), constructs its explicit composable arithmetic
circuit `heReduceOptCircuit`, proves exact plaintext and homomorphic `HEScheme` evaluation, and
proves exact multiplicative depth formulas for every matrix output entry, worst-case matrix depth
`m * (m - 1) / 2 * (D_L + D_C + 1)`, and final internal `Low` register depth `+ D_L`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

/-! ### Algorithm 7: `HE-Reduce-Optimized` and Cumulative Updates -/

section HEReduceOptimized

/-- Rectangular cumulative gated modulo-2 column update for step `j` over preceding columns. -/
noncomputable def cumModTwoUpdateRect {n m : ℕ} (j : ℕ) (prev : Fin m → Fin n → ℝ)
    (col : Fin n → ℝ) (omegas : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ (∑ j₀ ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j),
      omegas j₀ * (col i - prev j₀ i) ^ 2) +
    (1 - ∑ j₀ ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j), omegas j₀) * col i
/-- Definitional unfolding of `cumModTwoUpdateRect`. -/
theorem cumModTwoUpdateRect_def {n m : ℕ} :
    (@cumModTwoUpdateRect n m) = fun j prev col omegas i ↦
      (∑ j₀ ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j),
        omegas j₀ * (col i - prev j₀ i) ^ 2) +
      (1 - ∑ j₀ ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j), omegas j₀) * col i := by rfl
/-- Coordinate evaluation of `cumModTwoUpdateRect`. -/
@[simp] theorem cumModTwoUpdateRect_apply {n m : ℕ} (j : ℕ) (prev : Fin m → Fin n → ℝ)
    (col : Fin n → ℝ) (omegas : Fin m → ℝ) (i : Fin n) :
    cumModTwoUpdateRect j prev col omegas i =
      (∑ j₀ ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j),
        omegas j₀ * (col i - prev j₀ i) ^ 2) +
      (1 - ∑ j₀ ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j), omegas j₀) * col i := by rfl

/-- Square cumulative gated modulo-2 column update matching Equation (8) of Algorithm 7. -/
noncomputable def cumModTwoUpdate {n : ℕ} (j : ℕ) (prev : Fin n → Fin n → ℝ)
    (col : Fin n → ℝ) (omegas : Fin n → ℝ) : Fin n → ℝ :=
  cumModTwoUpdateRect j prev col omegas
/-- Definitional unfolding of `cumModTwoUpdate`. -/
theorem cumModTwoUpdate_def {n : ℕ} :
    (@cumModTwoUpdate n) = fun j prev col omegas i ↦
      (∑ j₀ ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < j),
        omegas j₀ * (col i - prev j₀ i) ^ 2) +
      (1 - ∑ j₀ ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < j), omegas j₀) * col i := by rfl
/-- Coordinate evaluation of `cumModTwoUpdate`. -/
@[simp] theorem cumModTwoUpdate_apply {n : ℕ} (j : ℕ) (prev : Fin n → Fin n → ℝ)
    (col : Fin n → ℝ) (omegas : Fin n → ℝ) (i : Fin n) :
    cumModTwoUpdate j prev col omegas i =
      (∑ j₀ ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < j),
        omegas j₀ * (col i - prev j₀ i) ^ 2) +
      (1 - ∑ j₀ ∈ Finset.univ.filter (fun x : Fin n ↦ x.val < j), omegas j₀) * col i := by rfl

/-- When every preceding weight `omegas j₀` (`j₀ < j`) vanishes, `cumModTwoUpdateRect` leaves
`col` unchanged. -/
theorem cumModTwoUpdateRect_all_zero {n m : ℕ} (j : ℕ) (prev : Fin m → Fin n → ℝ)
    (col : Fin n → ℝ) (omegas : Fin m → ℝ)
    (hzero : ∀ j₀ : Fin m, j₀.val < j → omegas j₀ = 0) :
    cumModTwoUpdateRect j prev col omegas = col := by
  ext i; rw [cumModTwoUpdateRect_apply]
  rw [Finset.sum_eq_zero fun j₀ hj₀ ↦ by rw [hzero j₀ (Finset.mem_filter.mp hj₀).2, zero_mul],
    Finset.sum_eq_zero fun j₀ hj₀ ↦ hzero j₀ (Finset.mem_filter.mp hj₀).2]; ring

/-- Square specialization of `cumModTwoUpdateRect_all_zero`. -/
theorem cumModTwoUpdate_all_zero {n : ℕ} (j : ℕ) (prev : Fin n → Fin n → ℝ)
    (col : Fin n → ℝ) (omegas : Fin n → ℝ)
    (hzero : ∀ j₀ : Fin n, j₀.val < j → omegas j₀ = 0) :
    cumModTwoUpdate j prev col omegas = col :=
  cumModTwoUpdateRect_all_zero j prev col omegas hzero

/-- When `omegas k = 1` for a unique `k < j` and `omegas j₀ = 0` for all other `j₀ < j`,
`cumModTwoUpdateRect` yields `(col i - prev k i) ^ 2`. -/
theorem cumModTwoUpdateRect_single_match {n m : ℕ} (j : ℕ) (prev : Fin m → Fin n → ℝ)
    (col : Fin n → ℝ) (omegas : Fin m → ℝ) {k : Fin m} (hkj : k.val < j)
    (hk1 : omegas k = 1) (hzero : ∀ j₀ : Fin m, j₀.val < j → j₀ ≠ k → omegas j₀ = 0) :
    cumModTwoUpdateRect j prev col omegas = fun i ↦ (col i - prev k i) ^ 2 := by
  ext i; rw [cumModTwoUpdateRect_apply]
  have hm : k ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩
  rw [Finset.sum_eq_single k (fun j₀ hj₀ hne ↦ by
        rw [hzero j₀ (Finset.mem_filter.mp hj₀).2 hne, zero_mul]) (fun h ↦ absurd hm h),
    Finset.sum_eq_single k (fun j₀ hj₀ hne ↦ hzero j₀ (Finset.mem_filter.mp hj₀).2 hne)
      (fun h ↦ absurd hm h), hk1]; ring

/-- Square specialization of `cumModTwoUpdateRect_single_match`. -/
theorem cumModTwoUpdate_single_match {n : ℕ} (j : ℕ) (prev : Fin n → Fin n → ℝ)
    (col : Fin n → ℝ) (omegas : Fin n → ℝ) {k : Fin n} (hkj : k.val < j)
    (hk1 : omegas k = 1) (hzero : ∀ j₀ : Fin n, j₀.val < j → j₀ ≠ k → omegas j₀ = 0) :
    cumModTwoUpdate j prev col omegas = fun i ↦ (col i - prev k i) ^ 2 :=
  cumModTwoUpdateRect_single_match j prev col omegas hkj hk1 hzero

/-- Exact `ZMod 2` verification of `cumModTwoUpdate` on a unique matching column `k < j`. -/
theorem cumModTwoUpdate_single_match_zmod {n : ℕ} (j : ℕ) (prev : Fin n → Fin n → ZMod 2)
    (col : Fin n → ZMod 2) (omegas : Fin n → ℝ) {k : Fin n} (hkj : k.val < j)
    (hk1 : omegas k = 1) (hzero : ∀ j₀ : Fin n, j₀.val < j → j₀ ≠ k → omegas j₀ = 0) :
    cumModTwoUpdate j (fun r ↦ zmodTwoToRealVec (prev r)) (zmodTwoToRealVec col) omegas =
      zmodTwoToRealVec (col + prev k) := by
  rw [cumModTwoUpdate_single_match j _ _ omegas hkj hk1 hzero]
  ext i; exact (zmodTwoToRealVec_add col (prev k) i).symm

/-- Inner loop accumulator `(cumOmega, cumLeft)` of Algorithm 7 running over `j₀ < s`. -/
noncomputable def heReduceOptInnerLoop {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC : ℕ) : ℕ → ℝ × (Fin n → ℝ)
  | 0 => (0, fun _ ↦ 0)
  | s + 1 => let acc := heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC s
    if hs : s < m then let ω := lowCompApprox n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC
      (acc.1 + ω, fun i ↦ acc.2 i + ω * (col i - prev ⟨s, hs⟩ i) ^ 2)
    else acc
/-- Definitional unfolding of `heReduceOptInnerLoop`. -/
theorem heReduceOptInnerLoop_def {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC s : ℕ) :
    heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC s = match s with
      | 0 => (0, fun _ ↦ 0)
      | r + 1 => let acc := heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC r
        if hr : r < m then let ω := lowCompApprox n (prevL ⟨r, hr⟩) Lcol ϕ dC dC' mC tC
          (acc.1 + ω, fun i ↦ acc.2 i + ω * (col i - prev ⟨r, hr⟩ i) ^ 2)
        else acc := by cases s <;> rfl
/-- Zero-step base case of `heReduceOptInnerLoop`. -/
@[simp] theorem heReduceOptInnerLoop_zero {n m : ℕ} (prev : Fin m → Fin n → ℝ)
    (prevL : Fin m → ℝ) (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC : ℕ) :
    heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC 0 = (0, fun _ ↦ 0) := by rfl
/-- Successor step of `heReduceOptInnerLoop`. -/
theorem heReduceOptInnerLoop_succ {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC s : ℕ) :
    heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC (s + 1) =
      let acc := heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC s
      if hs : s < m then let ω := lowCompApprox n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC
        (acc.1 + ω, fun i ↦ acc.2 i + ω * (col i - prev ⟨s, hs⟩ i) ^ 2)
      else acc := by rfl

/-- Full inner update of Algorithm 7 returning `cumLeft + (1 - cumOmega) * col`. -/
noncomputable def heReduceOptInner {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC j : ℕ) : Fin n → ℝ :=
  let acc := heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC j
  fun i ↦ acc.2 i + (1 - acc.1) * col i
/-- Definitional unfolding of `heReduceOptInner`. -/
theorem heReduceOptInner_def {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC j : ℕ) :
    heReduceOptInner prev prevL col Lcol ϕ dC dC' mC tC j =
      let acc := heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC j
      fun i ↦ acc.2 i + (1 - acc.1) * col i := by rfl
/-- Coordinate evaluation of `heReduceOptInner`. -/
@[simp] theorem heReduceOptInner_apply {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC j : ℕ) (i : Fin n) :
    heReduceOptInner prev prevL col Lcol ϕ dC dC' mC tC j i =
      (heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC j).2 i +
        (1 - (heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC j).1) * col i := by rfl

private lemma finset_filter_lt_succ {m s : ℕ} (hs : s < m) :
    Finset.univ.filter (fun x : Fin m ↦ x.val < s + 1) =
      insert ⟨s, hs⟩ (Finset.univ.filter (fun x : Fin m ↦ x.val < s)) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma heReduceOptInnerLoop_spec {n m : ℕ} (prev : Fin m → Fin n → ℝ)
    (prevL : Fin m → ℝ) (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC : ℕ) :
    ∀ s ≤ m, let omegas : Fin m → ℝ := fun j₀ ↦ lowCompApprox n (prevL j₀) Lcol ϕ dC dC' mC tC
      (heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC s).1 =
          ∑ j₀ ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < s), omegas j₀ ∧
        ∀ i : Fin n, (heReduceOptInnerLoop prev prevL col Lcol ϕ dC dC' mC tC s).2 i =
          ∑ j₀ ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < s),
            omegas j₀ * (col i - prev j₀ i) ^ 2 := by
  intro s hs; induction s with
  | zero => simp
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hs); have hr : r < m := hs
    have hnot : (⟨r, hr⟩ : Fin m) ∉ Finset.univ.filter (fun x : Fin m ↦ x.val < r) := by simp
    rw [heReduceOptInnerLoop_succ]; dsimp only; rw [dite_eq_left hr, finset_filter_lt_succ hr]
    exact ⟨by dsimp only; rw [Finset.sum_insert hnot, ih1, add_comm],
      fun i ↦ by dsimp only; rw [Finset.sum_insert hnot, ih2 i, add_comm]⟩

/-- The sequential inner accumulator `heReduceOptInner` equals `cumModTwoUpdateRect`. -/
theorem heReduceOptInner_eq_cumModTwoUpdateRect {n m : ℕ} (prev : Fin m → Fin n → ℝ)
    (prevL : Fin m → ℝ) (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC j : ℕ) (hj : j ≤ m) :
    heReduceOptInner prev prevL col Lcol ϕ dC dC' mC tC j =
      cumModTwoUpdateRect j prev col
        (fun j₀ ↦ lowCompApprox n (prevL j₀) Lcol ϕ dC dC' mC tC) := by
  obtain ⟨h1, h2⟩ := heReduceOptInnerLoop_spec prev prevL col Lcol ϕ dC dC' mC tC j hj
  ext i; rw [heReduceOptInner_apply, cumModTwoUpdateRect_apply, h1, h2 i]

/-- Square specialization of `heReduceOptInner_eq_cumModTwoUpdateRect`. -/
theorem heReduceOptInner_eq_cumModTwoUpdate {n : ℕ} (prev : Fin n → Fin n → ℝ)
    (prevL : Fin n → ℝ) (col : Fin n → ℝ) (Lcol ϕ : ℝ) (dC dC' mC tC j : ℕ) (hj : j ≤ n) :
    heReduceOptInner prev prevL col Lcol ϕ dC dC' mC tC j =
      cumModTwoUpdate j prev col
        (fun j₀ ↦ lowCompApprox n (prevL j₀) Lcol ϕ dC dC' mC tC) :=
  heReduceOptInner_eq_cumModTwoUpdateRect prev prevL col Lcol ϕ dC dC' mC tC j hj

/-- One outer `k`-iteration for column `j` in Algorithm 7, updating the column vector and
refreshing its `Low` approximation. -/
noncomputable def heReduceOptColStep {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) (st : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  let col' := heReduceOptInner prev prevL st.1 st.2 ϕ dC dC' mC tC j
  (col', lowApprox col' dL dL' mL tL)
/-- Definitional unfolding of `heReduceOptColStep`. -/
theorem heReduceOptColStep_def {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    heReduceOptColStep prev prevL ϕ dL dL' mL tL dC dC' mC tC j = fun st ↦
      let col' := heReduceOptInner prev prevL st.1 st.2 ϕ dC dC' mC tC j
      (col', lowApprox col' dL dL' mL tL) := by rfl
/-- Evaluation of `heReduceOptColStep`. -/
@[simp] theorem heReduceOptColStep_apply {n m : ℕ} (prev : Fin m → Fin n → ℝ)
    (prevL : Fin m → ℝ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) (st : (Fin n → ℝ) × ℝ) :
    heReduceOptColStep prev prevL ϕ dL dL' mL tL dC dC' mC tC j st =
      (heReduceOptInner prev prevL st.1 st.2 ϕ dC dC' mC tC j,
        lowApprox (heReduceOptInner prev prevL st.1 st.2 ϕ dC dC' mC tC j) dL dL' mL tL) := by rfl

/-- Full `j`-step reduction loop for column `j` in Algorithm 7. -/
noncomputable def heReduceOptCol {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col0 : Fin n → ℝ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) : (Fin n → ℝ) × ℝ :=
  Nat.iterate (heReduceOptColStep prev prevL ϕ dL dL' mL tL dC dC' mC tC j) j
    (col0, lowApprox col0 dL dL' mL tL)
/-- Definitional unfolding of `heReduceOptCol`. -/
theorem heReduceOptCol_def {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col0 : Fin n → ℝ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    heReduceOptCol prev prevL col0 ϕ dL dL' mL tL dC dC' mC tC j =
      Nat.iterate (heReduceOptColStep prev prevL ϕ dL dL' mL tL dC dC' mC tC j) j
        (col0, lowApprox col0 dL dL' mL tL) := by rfl
/-- At `j = 0`, `heReduceOptCol` performs zero iterations. -/
@[simp] theorem heReduceOptCol_zero {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col0 : Fin n → ℝ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptCol prev prevL col0 ϕ dL dL' mL tL dC dC' mC tC 0 =
      (col0, lowApprox col0 dL dL' mL tL) := by rfl
/-- Applied unfolding of `heReduceOptCol`. -/
theorem heReduceOptCol_apply {n m : ℕ} (prev : Fin m → Fin n → ℝ) (prevL : Fin m → ℝ)
    (col0 : Fin n → ℝ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    heReduceOptCol prev prevL col0 ϕ dL dL' mL tL dC dC' mC tC j =
      Nat.iterate (heReduceOptColStep prev prevL ϕ dL dL' mL tL dC dC' mC tC j) j
        (col0, lowApprox col0 dL dL' mL tL) := by rfl

/-- Column-by-column prefix state `(M, L)` of Algorithm 7 after columns `0 .. s - 1`. -/
noncomputable def heReduceOptimizedAux {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) : ℕ → (Fin m → Fin n → ℝ) × (Fin m → ℝ)
  | 0 => (fun j i ↦ ((B i j).val : ℝ),
      fun j ↦ lowApprox (fun i ↦ ((B i j).val : ℝ)) dL dL' mL tL)
  | s + 1 => let st := heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC s
    if hs : s < m then
      let res := heReduceOptCol st.1 st.2 (st.1 ⟨s, hs⟩) ϕ dL dL' mL tL dC dC' mC tC s
      (fun j ↦ if j = ⟨s, hs⟩ then res.1 else st.1 j,
        fun j ↦ if j = ⟨s, hs⟩ then res.2 else st.2 j)
    else st
/-- Definitional unfolding of `heReduceOptimizedAux`. -/
theorem heReduceOptimizedAux_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC s : ℕ) :
    heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC s = match s with
      | 0 => (fun j i ↦ ((B i j).val : ℝ),
        fun j ↦ lowApprox (fun i ↦ ((B i j).val : ℝ)) dL dL' mL tL)
      | r + 1 => let st := heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC r
        if hr : r < m then
          let res := heReduceOptCol st.1 st.2 (st.1 ⟨r, hr⟩) ϕ dL dL' mL tL dC dC' mC tC r
          (fun j ↦ if j = ⟨r, hr⟩ then res.1 else st.1 j,
            fun j ↦ if j = ⟨r, hr⟩ then res.2 else st.2 j)
        else st := by cases s <;> rfl
/-- Base state of `heReduceOptimizedAux`. -/
@[simp] theorem heReduceOptimizedAux_zero {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC 0 =
      (fun j i ↦ ((B i j).val : ℝ),
        fun j ↦ lowApprox (fun i ↦ ((B i j).val : ℝ)) dL dL' mL tL) := by rfl
/-- Successor step of `heReduceOptimizedAux`. -/
theorem heReduceOptimizedAux_succ {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC s : ℕ) :
    heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC (s + 1) =
      let st := heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC s
      if hs : s < m then
        let res := heReduceOptCol st.1 st.2 (st.1 ⟨s, hs⟩) ϕ dL dL' mL tL dC dC' mC tC s
        (fun j ↦ if j = ⟨s, hs⟩ then res.1 else st.1 j,
          fun j ↦ if j = ⟨s, hs⟩ then res.2 else st.2 j)
      else st := by rfl

/-- Rectangular Algorithm 7 (`HE-Reduce-Optimized`) on an `n × m` binary matrix. -/
noncomputable def heReduceOptimizedRect {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC m).1 j i
/-- Definitional unfolding of `heReduceOptimizedRect`. -/
theorem heReduceOptimizedRect_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC = Matrix.of fun i j ↦
      (heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC m).1 j i := by rfl
/-- Entry evaluation of `heReduceOptimizedRect`. -/
@[simp] theorem heReduceOptimizedRect_apply {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) (i : Fin n) (j : Fin m) :
    heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC i j =
      (heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC m).1 j i := by rfl

/-- Algorithm 7 (`HE-Reduce-Optimized`) on an `n × n` binary boundary matrix. -/
noncomputable def heReduceOptimized {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC
/-- Definitional unfolding of `heReduceOptimized`. -/
theorem heReduceOptimized_def {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptimized B ϕ dL dL' mL tL dC dC' mC tC = Matrix.of fun i j ↦
      (heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC n).1 j i := by rfl
/-- Entry evaluation of `heReduceOptimized`. -/
@[simp] theorem heReduceOptimized_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) (i : Fin n) (j : Fin n) :
    heReduceOptimized B ϕ dL dL' mL tL dC dC' mC tC i j =
      (heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC n).1 j i := by rfl

private theorem heReduceOptimizedAux_col_of_lt {n m : ℕ}
    (B : Matrix (Fin n) (Fin m) (ZMod 2)) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ)
    {s k : ℕ} (hks : k ≤ s) {j : Fin m} (hjk : j.val < k) :
    (heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC s).1 j =
      (heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC k).1 j := by
  induction s with
  | zero => exact absurd hjk (by omega)
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hks with rfl | hlt
    · rfl
    · rw [heReduceOptimizedAux_succ]; dsimp only; split_ifs with hr
      · have hne : j ≠ ⟨r, hr⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        simp [hne, ih (Nat.le_of_lt_succ hlt)]
      · exact ih (Nat.le_of_lt_succ hlt)

/-- Column `0` is left unchanged by `heReduceOptimizedRect`. -/
theorem heReduceOptimizedRect_col_zero {n m : ℕ} [NeZero m]
    (B : Matrix (Fin n) (Fin m) (ZMod 2)) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) (i : Fin n) :
    heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC i ⟨0, NeZero.pos m⟩ =
      ((B i ⟨0, NeZero.pos m⟩).val : ℝ) := by
  rw [heReduceOptimizedRect_apply, heReduceOptimizedAux_col_of_lt B ϕ dL dL' mL tL dC dC' mC tC
      (Nat.succ_le_of_lt (NeZero.pos m)) (by simp : (⟨0, NeZero.pos m⟩ : Fin m).val < 1),
    heReduceOptimizedAux_succ]
  dsimp only; rw [dite_eq_left (NeZero.pos m)]; simp

/-- Explicit inner-loop arithmetic circuit matching `heReduceOptInnerLoop`. -/
noncomputable def heReduceOptInnerLoopCircuit {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col : Fin n → ArithCircuit ℝ ι) (Lcol : ArithCircuit ℝ ι)
    (ϕ : ℝ) (dC dC' mC tC : ℕ) : ℕ → ArithCircuit ℝ ι × (Fin n → ArithCircuit ℝ ι)
  | 0 => (.const 0, fun _ ↦ .const 0)
  | s + 1 => let acc := heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC s
    if hs : s < m then let ω := lowCompApproxCircuit n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC
      (.add acc.1 ω, fun i ↦
        let diff := .sub (col i) (prev ⟨s, hs⟩ i); .add (acc.2 i) (.mul ω (.mul diff diff)))
    else acc
/-- Definitional unfolding of `heReduceOptInnerLoopCircuit`. -/
theorem heReduceOptInnerLoopCircuit_def {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col : Fin n → ArithCircuit ℝ ι) (Lcol : ArithCircuit ℝ ι) (ϕ : ℝ) (dC dC' mC tC s : ℕ) :
    heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC s = match s with
      | 0 => (.const 0, fun _ ↦ .const 0)
      | r + 1 => let acc := heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC r
        if hr : r < m then let ω := lowCompApproxCircuit n (prevL ⟨r, hr⟩) Lcol ϕ dC dC' mC tC
          (.add acc.1 ω, fun i ↦ .add (acc.2 i)
            (.mul ω (.mul (.sub (col i) (prev ⟨r, hr⟩ i)) (.sub (col i) (prev ⟨r, hr⟩ i)))))
        else acc := by cases s <;> rfl
/-- Base case of `heReduceOptInnerLoopCircuit`. -/
@[simp] theorem heReduceOptInnerLoopCircuit_zero {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col : Fin n → ArithCircuit ℝ ι) (Lcol : ArithCircuit ℝ ι) (ϕ : ℝ) (dC dC' mC tC : ℕ) :
    heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC 0 =
      (.const 0, fun _ ↦ .const 0) := by rfl
/-- Successor step of `heReduceOptInnerLoopCircuit`. -/
theorem heReduceOptInnerLoopCircuit_succ {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col : Fin n → ArithCircuit ℝ ι) (Lcol : ArithCircuit ℝ ι) (ϕ : ℝ) (dC dC' mC tC s : ℕ) :
    heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC (s + 1) =
      let acc := heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC s
      if hs : s < m then let ω := lowCompApproxCircuit n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC
        (.add acc.1 ω, fun i ↦ .add (acc.2 i)
          (.mul ω (.mul (.sub (col i) (prev ⟨s, hs⟩ i)) (.sub (col i) (prev ⟨s, hs⟩ i)))))
      else acc := by rfl

/-- Explicit inner-update arithmetic circuit matching `heReduceOptInner`. -/
noncomputable def heReduceOptInnerCircuit {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col : Fin n → ArithCircuit ℝ ι) (Lcol : ArithCircuit ℝ ι)
    (ϕ : ℝ) (dC dC' mC tC j : ℕ) : Fin n → ArithCircuit ℝ ι :=
  let acc := heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC j
  fun i ↦ .add (acc.2 i) (.mul (.sub (.const 1) acc.1) (col i))
/-- Definitional unfolding of `heReduceOptInnerCircuit`. -/
theorem heReduceOptInnerCircuit_def {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col : Fin n → ArithCircuit ℝ ι) (Lcol : ArithCircuit ℝ ι) (ϕ : ℝ) (dC dC' mC tC j : ℕ) :
    heReduceOptInnerCircuit prev prevL col Lcol ϕ dC dC' mC tC j =
      let acc := heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC j
      fun i ↦ .add (acc.2 i) (.mul (.sub (.const 1) acc.1) (col i)) := by rfl
/-- Coordinate evaluation of `heReduceOptInnerCircuit`. -/
@[simp] theorem heReduceOptInnerCircuit_apply {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col : Fin n → ArithCircuit ℝ ι) (Lcol : ArithCircuit ℝ ι)
    (ϕ : ℝ) (dC dC' mC tC j : ℕ) (i : Fin n) :
    heReduceOptInnerCircuit prev prevL col Lcol ϕ dC dC' mC tC j i =
      let acc := heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC j
      .add (acc.2 i) (.mul (.sub (.const 1) acc.1) (col i)) := by rfl

/-- Explicit one-step `k`-loop arithmetic circuit matching `heReduceOptColStep`. -/
noncomputable def heReduceOptColStepCircuit {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ)
    (st : (Fin n → ArithCircuit ℝ ι) × ArithCircuit ℝ ι) :
    (Fin n → ArithCircuit ℝ ι) × ArithCircuit ℝ ι :=
  let col' := heReduceOptInnerCircuit prev prevL st.1 st.2 ϕ dC dC' mC tC j
  (col', lowApproxCircuit col' dL dL' mL tL)
/-- Definitional unfolding of `heReduceOptColStepCircuit`. -/
theorem heReduceOptColStepCircuit_def {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    heReduceOptColStepCircuit prev prevL ϕ dL dL' mL tL dC dC' mC tC j = fun st ↦
      let col' := heReduceOptInnerCircuit prev prevL st.1 st.2 ϕ dC dC' mC tC j
      (col', lowApproxCircuit col' dL dL' mL tL) := by rfl
/-- Evaluation of `heReduceOptColStepCircuit`. -/
@[simp] theorem heReduceOptColStepCircuit_apply {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ)
    (st : (Fin n → ArithCircuit ℝ ι) × ArithCircuit ℝ ι) :
    heReduceOptColStepCircuit prev prevL ϕ dL dL' mL tL dC dC' mC tC j st =
      let col' := heReduceOptInnerCircuit prev prevL st.1 st.2 ϕ dC dC' mC tC j
      (col', lowApproxCircuit col' dL dL' mL tL) := by rfl

/-- Explicit column-reduction arithmetic circuit matching `heReduceOptCol`. -/
noncomputable def heReduceOptColCircuit {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col0 : Fin n → ArithCircuit ℝ ι) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    (Fin n → ArithCircuit ℝ ι) × ArithCircuit ℝ ι :=
  Nat.iterate (heReduceOptColStepCircuit prev prevL ϕ dL dL' mL tL dC dC' mC tC j) j
    (col0, lowApproxCircuit col0 dL dL' mL tL)
/-- Definitional unfolding of `heReduceOptColCircuit`. -/
theorem heReduceOptColCircuit_def {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col0 : Fin n → ArithCircuit ℝ ι) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    heReduceOptColCircuit prev prevL col0 ϕ dL dL' mL tL dC dC' mC tC j =
      Nat.iterate (heReduceOptColStepCircuit prev prevL ϕ dL dL' mL tL dC dC' mC tC j) j
        (col0, lowApproxCircuit col0 dL dL' mL tL) := by rfl
/-- Zero-step base case of `heReduceOptColCircuit`. -/
@[simp] theorem heReduceOptColCircuit_zero {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col0 : Fin n → ArithCircuit ℝ ι) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptColCircuit prev prevL col0 ϕ dL dL' mL tL dC dC' mC tC 0 =
      (col0, lowApproxCircuit col0 dL dL' mL tL) := by rfl
/-- Applied unfolding of `heReduceOptColCircuit`. -/
theorem heReduceOptColCircuit_apply {n m : ℕ} {ι : Type*}
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col0 : Fin n → ArithCircuit ℝ ι) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    heReduceOptColCircuit prev prevL col0 ϕ dL dL' mL tL dC dC' mC tC j =
      Nat.iterate (heReduceOptColStepCircuit prev prevL ϕ dL dL' mL tL dC dC' mC tC j) j
        (col0, lowApproxCircuit col0 dL dL' mL tL) := by rfl

/-- Explicit prefix-reduction circuit state matching `heReduceOptimizedAux`. -/
noncomputable def heReduceOptAuxCircuit (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    ℕ → (Fin m → Fin n → ArithCircuit ℝ (Fin n × Fin m)) ×
      (Fin m → ArithCircuit ℝ (Fin n × Fin m))
  | 0 => (fun j i ↦ .input (i, j),
      fun j ↦ lowApproxCircuit (fun i ↦ .input (i, j)) dL dL' mL tL)
  | s + 1 => let st := heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC s
    if hs : s < m then
      let res := heReduceOptColCircuit st.1 st.2 (st.1 ⟨s, hs⟩) ϕ dL dL' mL tL dC dC' mC tC s
      (fun j ↦ if j = ⟨s, hs⟩ then res.1 else st.1 j,
        fun j ↦ if j = ⟨s, hs⟩ then res.2 else st.2 j)
    else st
/-- Definitional unfolding of `heReduceOptAuxCircuit`. -/
theorem heReduceOptAuxCircuit_def (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC s : ℕ) :
    heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC s = match s with
      | 0 => (fun j i ↦ .input (i, j),
        fun j ↦ lowApproxCircuit (fun i ↦ .input (i, j)) dL dL' mL tL)
      | r + 1 => let st := heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC r
        if hr : r < m then
          let res :=
            heReduceOptColCircuit st.1 st.2 (st.1 ⟨r, hr⟩) ϕ dL dL' mL tL dC dC' mC tC r
          (fun j ↦ if j = ⟨r, hr⟩ then res.1 else st.1 j,
            fun j ↦ if j = ⟨r, hr⟩ then res.2 else st.2 j)
        else st := by cases s <;> rfl
/-- Base case of `heReduceOptAuxCircuit`. -/
@[simp] theorem heReduceOptAuxCircuit_zero (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC 0 =
      (fun j i ↦ .input (i, j),
        fun j ↦ lowApproxCircuit (fun i ↦ .input (i, j)) dL dL' mL tL) := by rfl
/-- Successor step of `heReduceOptAuxCircuit`. -/
theorem heReduceOptAuxCircuit_succ (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC s : ℕ) :
    heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC (s + 1) =
      let st := heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC s
      if hs : s < m then
        let res := heReduceOptColCircuit st.1 st.2 (st.1 ⟨s, hs⟩) ϕ dL dL' mL tL dC dC' mC tC s
        (fun j ↦ if j = ⟨s, hs⟩ then res.1 else st.1 j,
          fun j ↦ if j = ⟨s, hs⟩ then res.2 else st.2 j)
      else st := by rfl

/-- Explicit arithmetic circuit evaluating Algorithm 7 (`HE-Reduce-Optimized`) on an `n × m`
input matrix indexed by `Fin n × Fin m`. -/
noncomputable def heReduceOptCircuit (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    Fin n × Fin m → ArithCircuit ℝ (Fin n × Fin m) :=
  fun p ↦ (heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC m).1 p.2 p.1
/-- Definitional unfolding of `heReduceOptCircuit`. -/
theorem heReduceOptCircuit_def (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptCircuit n m ϕ dL dL' mL tL dC dC' mC tC =
      fun p ↦ (heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC m).1 p.2 p.1 := by rfl
/-- Entry evaluation of `heReduceOptCircuit`. -/
@[simp] theorem heReduceOptCircuit_apply (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ)
    (p : Fin n × Fin m) :
    heReduceOptCircuit n m ϕ dL dL' mL tL dC dC' mC tC p =
      (heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC m).1 p.2 p.1 := by rfl

private theorem eval_heReduceOptInnerLoopCircuit {n m : ℕ} {ι : Type*}
    (prevC : Fin m → Fin n → ArithCircuit ℝ ι) (prevLC : Fin m → ArithCircuit ℝ ι)
    (colC : Fin n → ArithCircuit ℝ ι) (LcolC : ArithCircuit ℝ ι)
    (ϕ : ℝ) (dC dC' mC tC : ℕ) (x : ι → ℝ) (s : ℕ) :
    let loopC := heReduceOptInnerLoopCircuit prevC prevLC colC LcolC ϕ dC dC' mC tC s
    (loopC.1.eval x, fun i ↦ (loopC.2 i).eval x) =
      heReduceOptInnerLoop (fun j i ↦ (prevC j i).eval x) (fun j ↦ (prevLC j).eval x)
        (fun i ↦ (colC i).eval x) (LcolC.eval x) ϕ dC dC' mC tC s := by
  induction s with
  | zero => simp
  | succ r ih =>
    dsimp only at ih ⊢; rw [heReduceOptInnerLoopCircuit_succ, heReduceOptInnerLoop_succ]
    have ih1 := congrArg Prod.fst ih
    have ih2 := fun i ↦ congrFun (congrArg Prod.snd ih) i; dsimp only at ih1 ih2
    split_ifs with hr
    · exact Prod.ext (by simp [ih1]) (funext fun i ↦ by simp [ih2 i, sq])
    · exact ih

private theorem eval_heReduceOptInnerCircuit {n m : ℕ} {ι : Type*}
    (prevC : Fin m → Fin n → ArithCircuit ℝ ι) (prevLC : Fin m → ArithCircuit ℝ ι)
    (colC : Fin n → ArithCircuit ℝ ι) (LcolC : ArithCircuit ℝ ι)
    (ϕ : ℝ) (dC dC' mC tC j : ℕ) (x : ι → ℝ) (i : Fin n) :
    (heReduceOptInnerCircuit prevC prevLC colC LcolC ϕ dC dC' mC tC j i).eval x =
      heReduceOptInner (fun r c ↦ (prevC r c).eval x) (fun r ↦ (prevLC r).eval x)
        (fun c ↦ (colC c).eval x) (LcolC.eval x) ϕ dC dC' mC tC j i := by
  have hloop := eval_heReduceOptInnerLoopCircuit prevC prevLC colC LcolC ϕ dC dC' mC tC x j
  have h1 := congrArg Prod.fst hloop; have h2 := congrFun (congrArg Prod.snd hloop) i
  dsimp only at h1 h2; rw [heReduceOptInnerCircuit_apply, heReduceOptInner_apply]; simp [h1, h2]

private theorem eval_heReduceOptColCircuit {n m : ℕ} {ι : Type*}
    (prevC : Fin m → Fin n → ArithCircuit ℝ ι) (prevLC : Fin m → ArithCircuit ℝ ι)
    (col0C : Fin n → ArithCircuit ℝ ι) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) (x : ι → ℝ) :
    let colC := heReduceOptColCircuit prevC prevLC col0C ϕ dL dL' mL tL dC dC' mC tC j
    (fun i ↦ (colC.1 i).eval x, colC.2.eval x) =
      heReduceOptCol (fun r c ↦ (prevC r c).eval x) (fun r ↦ (prevLC r).eval x)
        (fun c ↦ (col0C c).eval x) ϕ dL dL' mL tL dC dC' mC tC j := by
  rw [heReduceOptColCircuit_apply, heReduceOptCol_apply]
  let stepC := heReduceOptColStepCircuit prevC prevLC ϕ dL dL' mL tL dC dC' mC tC j
  let stepR := heReduceOptColStep (fun r c ↦ (prevC r c).eval x) (fun r ↦ (prevLC r).eval x)
    ϕ dL dL' mL tL dC dC' mC tC j
  suffices h : ∀ k : ℕ,
      let stC := Nat.iterate stepC k (col0C, lowApproxCircuit col0C dL dL' mL tL)
      (fun i ↦ (stC.1 i).eval x, stC.2.eval x) = Nat.iterate stepR k
        (fun c ↦ (col0C c).eval x, lowApprox (fun c ↦ (col0C c).eval x) dL dL' mL tL) from h j
  intro k; induction k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih1 := congrArg Prod.fst ih; have ih2 := congrArg Prod.snd ih
    dsimp only [stepC, stepR] at ih1 ih2 ⊢
    rw [heReduceOptColStepCircuit_apply, heReduceOptColStep_apply]; dsimp only
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · exact (eval_heReduceOptInnerCircuit _ _ _ _ _ _ _ _ _ _ _ _).trans (by rw [ih1, ih2])
    · dsimp only; rw [eval_lowApproxCircuit]; congr 1; ext i
      exact (eval_heReduceOptInnerCircuit _ _ _ _ _ _ _ _ _ _ _ _).trans (by rw [ih1, ih2])

private theorem eval_heReduceOptAuxCircuit {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC s : ℕ) :
    let x : Fin n × Fin m → ℝ := fun q ↦ ((B q.1 q.2).val : ℝ)
    let stC := heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC s
    (fun j i ↦ (stC.1 j i).eval x, fun j ↦ (stC.2 j).eval x) =
      heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC s := by
  intro x; induction s with
  | zero =>
    rw [heReduceOptAuxCircuit_zero, heReduceOptimizedAux_zero]
    exact Prod.ext (funext fun j ↦ funext fun i ↦ by simp [x]) (funext fun j ↦ by simp [x])
  | succ r ih =>
    dsimp only at ih ⊢; rw [heReduceOptAuxCircuit_succ, heReduceOptimizedAux_succ]; dsimp only
    have ih1 := congrArg Prod.fst ih; have ih2 := congrArg Prod.snd ih; dsimp only at ih1 ih2
    split_ifs with hr
    · let stC := heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC r
      have hcol := eval_heReduceOptColCircuit stC.1 stC.2 (stC.1 ⟨r, hr⟩)
        ϕ dL dL' mL tL dC dC' mC tC r x
      dsimp only at hcol; rw [ih1, ih2, congrFun ih1 ⟨r, hr⟩] at hcol
      refine Prod.ext (funext fun j ↦ funext fun i ↦ ?_) (funext fun j ↦ ?_) <;>
        · dsimp only; by_cases hj : j = ⟨r, hr⟩
          · subst hj; simp only [↓reduceIte]
            first | exact congrFun (congrArg Prod.fst hcol) i | exact congrArg Prod.snd hcol
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
            first | exact congrFun (congrFun ih1 j) i | exact congrFun ih2 j
    · exact ih

/-- Plaintext evaluation of `heReduceOptCircuit` coincides entrywise with
`heReduceOptimizedRect`. -/
theorem eval_heReduceOptCircuit {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) (p : Fin n × Fin m) :
    (heReduceOptCircuit n m ϕ dL dL' mL tL dC dC' mC tC p).eval
        (fun q ↦ ((B q.1 q.2).val : ℝ)) =
      heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC p.1 p.2 := by
  rw [heReduceOptCircuit_apply, heReduceOptimizedRect_apply]
  exact congrFun (congrFun (congrArg Prod.fst
    (eval_heReduceOptAuxCircuit B ϕ dL dL' mL tL dC dC' mC tC m)) p.2) p.1

/-- Homomorphic ciphertext evaluation of Algorithm 7 (`HE-Reduce-Optimized`) under any
`HEScheme ℝ C`. -/
theorem HEScheme.dec_evalCircuit_heReduceOpt {C : Type*} [CommRing C] (H : HEScheme ℝ C)
    {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) (p : Fin n × Fin m) :
    H.dec (H.evalCircuit (heReduceOptCircuit n m ϕ dL dL' mL tL dC dC' mC tC p)
        (fun q ↦ H.enc ((B q.1 q.2).val : ℝ))) =
      heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC p.1 p.2 := by
  rw [H.dec_evalCircuit_enc, eval_heReduceOptCircuit]

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private lemma tri_succ (s : ℕ) : (s + 1) * s / 2 + (s + 1) = (s + 1) * (s + 2) / 2 := by
  rw [← Nat.add_mul_div_left _ _ (by norm_num)]; congr 1; ring

private lemma multDepth_heReduceOptInnerCircuit {n m mC : ℕ} {ι : Type*}
    (hmC : 1 ≤ mC) (D_L cDepth target : ℕ) (hDL : 1 ≤ D_L)
    (prev : Fin m → Fin n → ArithCircuit ℝ ι) (prevL : Fin m → ArithCircuit ℝ ι)
    (col : Fin n → ArithCircuit ℝ ι) (Lcol : ArithCircuit ℝ ι)
    (ϕ : ℝ) (dC dC' tC s : ℕ) (hs : s < m)
    (hprev : ∀ j₀ : Fin m, j₀.val ≤ s → ∀ i : Fin n, (prev j₀ i).multDepth ≤ target)
    (hprevL : ∀ j₀ : Fin m, j₀.val ≤ s → (prevL j₀).multDepth ≤ target + D_L)
    (hcol : ∀ i : Fin n, (col i).multDepth = cDepth) (hc : cDepth ≤ target)
    (hLcol : Lcol.multDepth = cDepth + D_L)
    (hmax : max (prevL ⟨s, hs⟩).multDepth Lcol.multDepth = target + D_L) (i : Fin n) :
    let D_C := lowCompDepth dC dC' mC tC
    (heReduceOptInnerCircuit prev prevL col Lcol ϕ dC dC' mC tC (s + 1) i).multDepth =
      target + (D_L + D_C + 1) := by
  intro D_C
  have hDC : 2 ≤ D_C := two_le_lowCompDepth dC dC' mC tC
  have hloop_le : ∀ t ≤ s,
      let acc := heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC t
      acc.1.multDepth ≤ target + D_L + D_C ∧
        ∀ i' : Fin n, (acc.2 i').multDepth ≤ target + D_L + D_C + 1 := by
    intro t ht
    induction t with
    | zero =>
      simp only [heReduceOptInnerLoopCircuit_zero, ArithCircuit.multDepth_const]
      exact ⟨Nat.zero_le _, fun _ ↦ Nat.zero_le _⟩
    | succ q ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le ht)
      have hqm : q < m := by omega
      rw [heReduceOptInnerLoopCircuit_succ]; dsimp only
      rw [dite_eq_left hqm]; dsimp only
      have hω : (lowCompApproxCircuit n (prevL ⟨q, hqm⟩) Lcol ϕ dC dC' mC tC).multDepth ≤
          target + D_L + D_C := by
        rw [multDepth_lowCompApproxCircuit n _ _ ϕ dC dC' hmC tC]
        have hq1 := hprevL ⟨q, hqm⟩ (by dsimp; omega)
        rw [hLcol]; dsimp only [D_C]; omega
      refine ⟨by rw [ArithCircuit.multDepth_add]; exact max_le ih1 hω, fun i' ↦ ?_⟩
      rw [ArithCircuit.multDepth_add, ArithCircuit.multDepth_mul, ArithCircuit.multDepth_mul,
        ArithCircuit.multDepth_sub, hcol i']
      have hq0 := hprev ⟨q, hqm⟩ (by dsimp; omega) i'
      exact max_le (ih2 i') (by omega)
  obtain ⟨hs1, hs2⟩ := hloop_le s le_rfl
  rw [heReduceOptInnerCircuit_apply, heReduceOptInnerLoopCircuit_succ]; dsimp only
  rw [dite_eq_left hs]; dsimp only
  have hωs : (lowCompApproxCircuit n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC).multDepth =
      target + D_L + D_C := by
    rw [multDepth_lowCompApproxCircuit n _ _ ϕ dC dC' hmC tC, hmax]
  have hdiff : (ArithCircuit.mul (.sub (col i) (prev ⟨s, hs⟩ i))
      (.sub (col i) (prev ⟨s, hs⟩ i))).multDepth ≤ target + 1 := by
    rw [ArithCircuit.multDepth_mul, ArithCircuit.multDepth_sub, hcol i]
    have hps := hprev ⟨s, hs⟩ le_rfl i; omega
  have hterm : (ArithCircuit.mul (lowCompApproxCircuit n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC)
      (ArithCircuit.mul (.sub (col i) (prev ⟨s, hs⟩ i))
        (.sub (col i) (prev ⟨s, hs⟩ i)))).multDepth = target + D_L + D_C + 1 := by
    rw [ArithCircuit.multDepth_mul, hωs]; omega
  have hacc1 : (ArithCircuit.add
      (heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC s).1
      (lowCompApproxCircuit n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC)).multDepth =
      target + D_L + D_C := by
    rw [ArithCircuit.multDepth_add, hωs, max_eq_right hs1]
  have hacc2 : (ArithCircuit.add
      ((heReduceOptInnerLoopCircuit prev prevL col Lcol ϕ dC dC' mC tC s).2 i)
      (ArithCircuit.mul (lowCompApproxCircuit n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC)
        (ArithCircuit.mul (.sub (col i) (prev ⟨s, hs⟩ i))
          (.sub (col i) (prev ⟨s, hs⟩ i))))).multDepth = target + D_L + D_C + 1 := by
    rw [ArithCircuit.multDepth_add, hterm, max_eq_right (hs2 i)]
  rw [ArithCircuit.multDepth_add, ArithCircuit.multDepth_mul, ArithCircuit.multDepth_sub,
    ArithCircuit.multDepth_const, Nat.zero_max, hcol i, hacc1, hacc2]
  omega

private lemma multDepth_lowApprox_const {n : ℕ} {ι : Type*} (hn : 2 ≤ n)
    {mL : ℕ} (hmL : 1 ≤ mL) (v' : Fin n → ArithCircuit ℝ ι) (dL dL' tL val : ℕ)
    (hv' : ∀ i : Fin n, (v' i).multDepth = val) :
    (lowApproxCircuit v' dL dL' mL tL).multDepth = val + maxIdxDepth n dL dL' mL tL := by
  rw [multDepth_lowApproxCircuit hn v' dL dL' hmL tL]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  congr 1; apply le_antisymm
  · rw [Finset.sup_le_iff]; intro i _; exact (hv' i).le
  · obtain ⟨i₀, hi₀⟩ := hne
    exact le_trans (hv' i₀).ge (Finset.le_sup (f := fun i ↦ (v' i).multDepth) hi₀)

/-- Exact column and cached-`Low` multiplicative depth invariant for `heReduceOptAuxCircuit` at
every prefix step `s`. -/
theorem multDepth_heReduceOptAuxCircuit {n m mL mC : ℕ} (hn : 2 ≤ n)
    (hmL : 1 ≤ mL) (hmC : 1 ≤ mC) (ϕ : ℝ) (dL dL' tL dC dC' tC s : ℕ) :
    let D_L := maxIdxDepth n dL dL' mL tL
    let D_C := lowCompDepth dC dC' mC tC
    let st := heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC s
    (∀ j : Fin m, j.val < s →
        (∀ i : Fin n, (st.1 j i).multDepth = (j.val * (j.val + 1) / 2) * (D_L + D_C + 1)) ∧
        (st.2 j).multDepth = (j.val * (j.val + 1) / 2) * (D_L + D_C + 1) + D_L) ∧
      (∀ j : Fin m, s ≤ j.val →
        (∀ i : Fin n, (st.1 j i).multDepth = 0) ∧ (st.2 j).multDepth = D_L) := by
  intro D_L D_C
  have hDL : 1 ≤ D_L := one_le_maxIdxDepth hn dL dL' mL tL
  induction s with
  | zero =>
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun j _ ↦ ?_⟩
    rw [heReduceOptAuxCircuit_zero]; dsimp only
    exact ⟨fun _ ↦ by simp,
      by simpa using multDepth_lowApprox_const hn hmL _ dL dL' tL 0 fun _ ↦ by simp⟩
  | succ r ih =>
    obtain ⟨ih_lt, ih_ge⟩ := ih
    rw [heReduceOptAuxCircuit_succ]; dsimp only
    split_ifs with hr
    · let st := heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC r
      have hr0_col : ∀ i : Fin n, (st.1 ⟨r, hr⟩ i).multDepth = 0 :=
        (ih_ge ⟨r, hr⟩ le_rfl).1
      have hres : (∀ i : Fin n, ((heReduceOptColCircuit st.1 st.2 (st.1 ⟨r, hr⟩)
            ϕ dL dL' mL tL dC dC' mC tC r).1 i).multDepth =
            (r * (r + 1) / 2) * (D_L + D_C + 1)) ∧
          ((heReduceOptColCircuit st.1 st.2 (st.1 ⟨r, hr⟩)
            ϕ dL dL' mL tL dC dC' mC tC r).2).multDepth =
            (r * (r + 1) / 2) * (D_L + D_C + 1) + D_L := by
        cases r with
        | zero =>
          rw [heReduceOptColCircuit_zero]; dsimp only
          exact ⟨fun i ↦ by simpa using hr0_col i,
            by simpa using multDepth_lowApprox_const hn hmL _ dL dL' tL 0 hr0_col⟩
        | succ q =>
          let target₀ := ((q + 1) * q / 2) * (D_L + D_C + 1)
          have hprev : ∀ j₀ : Fin m, j₀.val ≤ q → ∀ i : Fin n,
              (st.1 j₀ i).multDepth ≤ target₀ := fun j₀ hj₀ i ↦ by
            rw [(ih_lt j₀ (by omega)).1 i]
            exact Nat.mul_le_mul_right _ (by simpa [Nat.mul_comm] using tri_mono hj₀)
          have hprevL : ∀ j₀ : Fin m, j₀.val ≤ q →
              (st.2 j₀).multDepth ≤ target₀ + D_L := fun j₀ hj₀ ↦ by
            rw [(ih_lt j₀ (by omega)).2]
            exact Nat.add_le_add_right
              (Nat.mul_le_mul_right _ (by simpa [Nat.mul_comm] using tri_mono hj₀)) D_L
          have hq_lt : q < m := by omega
          have hqL : (st.2 ⟨q, hq_lt⟩).multDepth = target₀ + D_L := by
            rw [(ih_lt ⟨q, hq_lt⟩ (Nat.lt_succ_self q)).2]; dsimp [target₀]
            rw [Nat.mul_comm q (q + 1)]
          have hiter : ∀ k : ℕ,
              let cur := Nat.iterate (heReduceOptColStepCircuit st.1 st.2
                ϕ dL dL' mL tL dC dC' mC tC (q + 1)) (k + 1)
                (st.1 ⟨q + 1, hr⟩, lowApproxCircuit (st.1 ⟨q + 1, hr⟩) dL dL' mL tL)
              (∀ i : Fin n, (cur.1 i).multDepth =
                ((q + 1) * q / 2 + (k + 1)) * (D_L + D_C + 1)) ∧
              cur.2.multDepth =
                ((q + 1) * q / 2 + (k + 1)) * (D_L + D_C + 1) + D_L := by
            intro k
            induction k with
            | zero =>
              rw [Function.iterate_one, heReduceOptColStepCircuit_apply]; dsimp only
              have hL0 : (lowApproxCircuit (st.1 ⟨q + 1, hr⟩) dL dL' mL tL).multDepth =
                  0 + D_L :=
                multDepth_lowApprox_const hn hmL _ dL dL' tL 0 hr0_col
              have hmax0 : max (st.2 ⟨q, hq_lt⟩).multDepth
                  (lowApproxCircuit (st.1 ⟨q + 1, hr⟩) dL dL' mL tL).multDepth =
                  target₀ + D_L := by
                rw [hqL, hL0]; omega
              have hc' : ∀ i : Fin n,
                  (heReduceOptInnerCircuit st.1 st.2 (st.1 ⟨q + 1, hr⟩)
                    (lowApproxCircuit (st.1 ⟨q + 1, hr⟩) dL dL' mL tL)
                    ϕ dC dC' mC tC (q + 1) i).multDepth =
                    ((q + 1) * q / 2 + 1) * (D_L + D_C + 1) := fun i ↦ by
                have hm := multDepth_heReduceOptInnerCircuit hmC D_L 0 target₀ hDL
                  st.1 st.2 (st.1 ⟨q + 1, hr⟩) (lowApproxCircuit (st.1 ⟨q + 1, hr⟩) dL dL' mL tL)
                  ϕ dC dC' tC q hq_lt hprev hprevL hr0_col (Nat.zero_le _) hL0 hmax0 i
                simpa [target₀, D_C, Nat.add_mul] using hm
              exact ⟨hc', multDepth_lowApprox_const hn hmL _ dL dL' tL _ hc'⟩
            | succ p ihp =>
              obtain ⟨ihp1, ihp2⟩ := ihp
              rw [Function.iterate_succ_apply', heReduceOptColStepCircuit_apply]; dsimp only
              set prevCur := Nat.iterate (heReduceOptColStepCircuit st.1 st.2
                ϕ dL dL' mL tL dC dC' mC tC (q + 1)) (p + 1)
                (st.1 ⟨q + 1, hr⟩, lowApproxCircuit (st.1 ⟨q + 1, hr⟩) dL dL' mL tL)
              set cD := ((q + 1) * q / 2 + (p + 1)) * (D_L + D_C + 1)
              have htarget_le : target₀ ≤ cD := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
              have hprev' : ∀ j₀ : Fin m, j₀.val ≤ q → ∀ i : Fin n,
                  (st.1 j₀ i).multDepth ≤ cD := fun j₀ hj₀ i ↦
                le_trans (hprev j₀ hj₀ i) htarget_le
              have hprevL' : ∀ j₀ : Fin m, j₀.val ≤ q →
                  (st.2 j₀).multDepth ≤ cD + D_L := fun j₀ hj₀ ↦
                le_trans (hprevL j₀ hj₀) (Nat.add_le_add_right htarget_le _)
              have hc' : ∀ i : Fin n,
                  (heReduceOptInnerCircuit st.1 st.2 prevCur.1 prevCur.2
                    ϕ dC dC' mC tC (q + 1) i).multDepth =
                    ((q + 1) * q / 2 + (p + 2)) * (D_L + D_C + 1) := fun i ↦ by
                have hm := multDepth_heReduceOptInnerCircuit hmC D_L cD cD hDL
                  st.1 st.2 prevCur.1 prevCur.2 ϕ dC dC' tC q hq_lt hprev' hprevL'
                  ihp1 le_rfl ihp2
                  (by rw [hqL, ihp2]; exact max_eq_right (Nat.add_le_add_right htarget_le _)) i
                dsimp only [D_C] at hm
                rwa [show cD + (D_L + lowCompDepth dC dC' mC tC + 1) =
                  ((q + 1) * q / 2 + (p + 2)) * (D_L + lowCompDepth dC dC' mC tC + 1) by
                    dsimp [cD]; ring] at hm
              exact ⟨hc', multDepth_lowApprox_const hn hmL _ dL dL' tL _ hc'⟩
          rw [heReduceOptColCircuit_apply]
          have hfin := hiter q
          rw [tri_succ q] at hfin
          exact hfin
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hjr : j = ⟨r, hr⟩
        · subst hjr; simp only [↓reduceIte]; exact hres
        · have hjlt : j.val < r := by
            have hne : j.val ≠ r := fun h ↦ hjr (Fin.ext h)
            omega
          simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
          exact ih_lt j hjlt
      · have hne : j ≠ ⟨r, hr⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        exact ih_ge j (Nat.le_of_succ_le hj)
    · refine ⟨fun j hj ↦ ih_lt j (by omega), fun j hj ↦ ih_ge j (by omega)⟩

/-- Exact multiplicative depth of every `(i, j)` output of `heReduceOptCircuit` under
`2 ≤ n`, `1 ≤ mL`, `1 ≤ mC`: `(j.val * (j.val + 1) / 2) * (D_L + D_C + 1)`. -/
theorem multDepth_heReduceOptCircuit {n m mL mC : ℕ} (hn : 2 ≤ n)
    (hmL : 1 ≤ mL) (hmC : 1 ≤ mC)
    (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) (p : Fin n × Fin m) :
    (heReduceOptCircuit n m ϕ dL dL' mL tL dC dC' mC tC p).multDepth =
      (p.2.val * (p.2.val + 1) / 2) *
        (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) := by
  rw [heReduceOptCircuit_apply]
  exact ((multDepth_heReduceOptAuxCircuit hn hmL hmC ϕ dL dL' tL dC dC' tC m).1
    p.2 p.2.isLt).1 p.1

/-- Worst-case output matrix multiplicative depth of `heReduceOptCircuit` across all entries
`Fin n × Fin m`: `m * (m - 1) / 2 * (D_L + D_C + 1)`. -/
theorem multDepth_heReduceOptCircuit_sup {n m mL mC : ℕ} (hn : 2 ≤ n)
    (hmL : 1 ≤ mL) (hmC : 1 ≤ mC)
    (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) :
    Finset.sup (Finset.univ : Finset (Fin n × Fin m))
        (fun p ↦ (heReduceOptCircuit n m ϕ dL dL' mL tL dC dC' mC tC p).multDepth) =
      m * (m - 1) / 2 * (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) := by
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro p _
      rw [multDepth_heReduceOptCircuit hn hmL hmC]
      exact Nat.mul_le_mul_right _
        (by simpa [Nat.mul_comm] using tri_mono (Nat.le_of_lt_succ p.2.isLt))
    · let p0 : Fin n × Fin (r + 1) := (⟨0, by omega⟩, Fin.last r)
      refine le_trans ?_ (Finset.le_sup
        (f := fun p : Fin n × Fin (r + 1) ↦
          (heReduceOptCircuit n (r + 1) ϕ dL dL' mL tL dC dC' mC tC p).multDepth)
        (Finset.mem_univ p0))
      rw [multDepth_heReduceOptCircuit hn hmL hmC]
      simp [p0, Nat.mul_comm r (r + 1)]

/-- Exact multiplicative depth of the final internal `Low` register `L_{m - 1}` in
`heReduceOptAuxCircuit` for `2 ≤ n` and `1 ≤ m`:
`m * (m - 1) / 2 * (D_L + D_C + 1) + D_L`, strictly exceeding the output matrix depth. -/
theorem multDepth_heReduceOptAuxCircuit_low_last {n m mL mC : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) (hmL : 1 ≤ mL) (hmC : 1 ≤ mC) (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) :
    ((heReduceOptAuxCircuit n m ϕ dL dL' mL tL dC dC' mC tC m).2 ⟨m - 1, by omega⟩).multDepth =
      m * (m - 1) / 2 * (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) +
        maxIdxDepth n dL dL' mL tL := by
  have hL := ((multDepth_heReduceOptAuxCircuit (m := m) hn hmL hmC ϕ dL dL' tL dC dC' tC m).1
    (⟨m - 1, by omega⟩ : Fin m) (by dsimp; omega)).2
  dsimp only at hL
  rw [hL, show m - 1 + 1 = m by omega, Nat.mul_comm (m - 1) m]

end HEReduceOptimized

end

end Papers.arxiv_2307_01923
