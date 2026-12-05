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

public import Papers.arxiv_2307_01923.HEDAGReduceOpt

import Mathlib.Tactic.Ring

/-!
# Shared-Wire Gate-Count and Complexity Analysis of `HE-Reduce-Optimized`

This module proves exact sharing-aware arithmetic gate-count bounds (`dagMulCount`,
`dagSmulCount`, `dagAddCount`, `dagOpCount`) for `heReduceOptDAG` (`alg:secure persistence alg
optimized`, `thm: depth and complexity optimized`, Section 4.1):

1. Exact step-level upper and lower bounds for `heReduceOptInnerLoopDAG`, `heReduceOptInnerDAG`,
   `heReduceOptColDAG`, and `heReduceOptAuxDAG`;
2. Exact call-count weighted upper bound and asymptotic complexity bound
   `opCount_heReduceOptDAG_le`, explicitly separating row dimension `n` and column count `m`;
3. Explicit lower bound `opCount_heReduceOptDAG_ge`, establishing the linear dependence on `n`
   even for small fixed `m`;
4. Square `n × n`, `m_L = m_C = 2` specialization (`heReduceOptDAG_square_complexity`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

namespace DagState

private lemma tri_succ_c (r : ℕ) : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]; rw [← Nat.add_mul_div_left _ _ (by norm_num)]; congr 1; ring

private lemma sq_sum_succ_c (r : ℕ) :
    r * (r - 1) * (2 * r - 1) / 6 + r * r = (r + 1) * r * (2 * (r + 1) - 1) / 6 := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h6 : (k + 1) * k * (2 * (k + 1) - 1) + 6 * ((k + 1) * (k + 1)) =
        (k + 2) * (k + 1) * (2 * (k + 2) - 1) := by
      have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      rw [h1, h2]; ring
    rw [← h6, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma wire_lt_heReduceOptInnerDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' mC tC j : ℕ) (i : Fin n) :
    (heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' mC tC j).2.1 i <
      (heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' mC tC j).1.gates.length := by
  rw [heReduceOptInnerDAG_apply]
  exact wire_lt_mapFinDAG _ n _
    (fun _ _ _ ↦ (extends_allocMul _ _ _).trans (extends_allocAdd _ _ _))
    (fun _ _ _ ↦ allocAdd_wire_lt _ _ _) i

/-- Exact gate-count upper and lower bounds for `s ≤ m` iterations of `heReduceOptInnerLoopDAG`. -/
theorem counts_heReduceOptInnerLoopDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC) (tC : ℕ) {s : ℕ} (hs : s ≤ m) :
    let acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC s
    acc.1.dagMulCount ≤
        S.dagMulCount + s * (2 * dC' + 2 + 2 * n + tC * (4 * Nat.log 2 mC + 2 * dC + 1)) ∧
      acc.1.dagSmulCount = S.dagSmulCount + s * 4 ∧
      acc.1.dagAddCount = S.dagAddCount + s * (7 + dC' + 2 * n + tC * (dC + 4)) ∧
      S.dagOpCount + s * (2 * n + 11 + dC' + tC * (dC + 4)) ≤ acc.1.dagOpCount := by
  induction s with
  | zero =>
    rw [heReduceOptInnerLoopDAG_zero]
    dsimp only; simp only [allocConst_eq, dagMulCount_pushGate, DagGate.isMul_const,
      Bool.false_eq_true, ↓reduceIte, add_zero, Nat.zero_mul, le_refl,
      dagSmulCount_pushGate, DagGate.isSmul_const, dagAddCount_pushGate, DagGate.isAdd_const,
      true_and]
    rw [dagOpCount_def, dagOpCount_def]; simp
  | succ r ih =>
    obtain ⟨ihM, ihS, ihA, ihOp⟩ := ih (Nat.le_of_succ_le hs)
    have hr : r < m := hs
    rw [heReduceOptInnerLoopDAG_succ]; dsimp only; rw [dite_eq_left hr]; dsimp only
    set acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC r
    set ω := acc.1.lowCompApproxDAG n (prevL ⟨r, hr⟩) Lcol ϕ dC dC' mC tC
    set cumΩ := ω.1.allocAdd acc.2.1 ω.2
    have hωC := counts_lowCompApproxDAG acc.1 n (prevL ⟨r, hr⟩) Lcol ϕ dC dC' hmC tC
    change ω.1.dagMulCount ≤ acc.1.dagMulCount + (2 * dC' + 2 +
        tC * (4 * Nat.log 2 mC + 2 * dC + 1)) ∧
      ω.1.dagSmulCount = acc.1.dagSmulCount + 4 ∧
      ω.1.dagAddCount = acc.1.dagAddCount + (6 + dC' + tC * (dC + 4)) at hωC
    have hωGe := dagMulCount_mono (extends_lowCompApproxDAG acc.1 n (prevL ⟨r, hr⟩) Lcol
      ϕ dC dC' mC tC)
    change acc.1.dagMulCount ≤ ω.1.dagMulCount at hωGe
    have hcumΩ : cumΩ.1.dagMulCount = ω.1.dagMulCount ∧
        cumΩ.1.dagSmulCount = ω.1.dagSmulCount ∧ cumΩ.1.dagAddCount = ω.1.dagAddCount + 1 := by
      dsimp [cumΩ]; simp
    have hcumL := counts_mapFinDAG cumΩ.1 n
      (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1)
      (fun _ _ _ ↦ extends_optInnerCoordStep _ _ _ _ _ _) 2 0 2
      (fun T i _ ↦ (counts_optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 T i).1.le)
      (fun T i _ ↦ (counts_optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 T i).2.1)
      (fun T i _ ↦ (counts_optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 T i).2.2)
    have hcumLGe := dagMulCount_mono (extends_mapFinDAG cumΩ.1 n
      (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1)
      fun _ _ _ ↦ extends_optInnerCoordStep _ _ _ _ _ _)
    set cumL := mapFinDAG cumΩ.1 n (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1)
    change cumL.1.dagMulCount ≤ cumΩ.1.dagMulCount + n * 2 ∧
      cumL.1.dagSmulCount = cumΩ.1.dagSmulCount + n * 0 ∧
      cumL.1.dagAddCount = cumΩ.1.dagAddCount + n * 2 at hcumL
    change cumΩ.1.dagMulCount ≤ cumL.1.dagMulCount at hcumLGe
    have hn2 : n * 2 = 2 * n := Nat.mul_comm n 2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul r]; omega
    · rw [Nat.succ_mul r]; omega
    · rw [Nat.succ_mul r]; omega
    · rw [dagOpCount_def S, dagOpCount_def acc.1] at ihOp
      rw [dagOpCount_def S, dagOpCount_def cumL.1, Nat.succ_mul r]; omega

/-- Gate-count upper and lower bounds for `heReduceOptInnerDAG` when `j ≤ m`. -/
theorem counts_heReduceOptInnerDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC) (tC : ℕ) {j : ℕ} (hj : j ≤ m) :
    let inn := heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' mC tC j
    inn.1.dagMulCount ≤ S.dagMulCount +
        (n + j * (2 * dC' + 2 + 2 * n + tC * (4 * Nat.log 2 mC + 2 * dC + 1))) ∧
      inn.1.dagSmulCount = S.dagSmulCount + j * 4 ∧
      inn.1.dagAddCount = S.dagAddCount + (n + 1 + j * (7 + dC' + 2 * n + tC * (dC + 4))) ∧
      S.dagOpCount + (n + 1 + j * (2 * n + 11 + dC' + tC * (dC + 4))) ≤ inn.1.dagOpCount := by
  rw [heReduceOptInnerDAG_apply]; dsimp only
  have hLoop := counts_heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' hmC tC hj
  dsimp only at hLoop
  set acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC j
  set c1 := acc.1.allocConst 1
  set oneMinus := c1.1.allocSub c1.2 acc.2.1
  have h1m : oneMinus.1.dagMulCount = acc.1.dagMulCount ∧
      oneMinus.1.dagSmulCount = acc.1.dagSmulCount ∧
      oneMinus.1.dagAddCount = acc.1.dagAddCount + 1 := by
    dsimp [oneMinus, c1]; simp
  have hFin := counts_mapFinDAG oneMinus.1 n
    (fun S' i ↦ let term := S'.allocMul oneMinus.2 (col i)
      term.1.allocAdd (acc.2.2.1 i) term.2)
    (fun _ _ _ ↦ (extends_allocMul _ _ _).trans (extends_allocAdd _ _ _)) 1 0 1
    (fun T _ _ ↦ by simp) (fun T _ _ ↦ by simp) (fun T _ _ ↦ by simp)
  have hFinGe := dagMulCount_mono (extends_mapFinDAG oneMinus.1 n
    (fun S' i ↦ let term := S'.allocMul oneMinus.2 (col i)
      term.1.allocAdd (acc.2.2.1 i) term.2)
    fun _ _ _ ↦ (extends_allocMul _ _ _).trans (extends_allocAdd _ _ _))
  set res := mapFinDAG oneMinus.1 n fun S' i ↦
    let term := S'.allocMul oneMinus.2 (col i); term.1.allocAdd (acc.2.2.1 i) term.2
  change res.1.dagMulCount ≤ oneMinus.1.dagMulCount + n * 1 ∧
    res.1.dagSmulCount = oneMinus.1.dagSmulCount + n * 0 ∧
    res.1.dagAddCount = oneMinus.1.dagAddCount + n * 1 at hFin
  change oneMinus.1.dagMulCount ≤ res.1.dagMulCount at hFinGe
  have hn1 : n * 1 = n := Nat.mul_one n
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [dagOpCount_def S, dagOpCount_def acc.1] at hLoop
  rw [dagOpCount_def S, dagOpCount_def res.1]; omega

/-- Total operation-count upper bound for `heReduceOptInnerDAG` (`j ≤ m`). -/
theorem opCount_heReduceOptInnerDAG_le {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC) (tC : ℕ) {j : ℕ} (hj : j ≤ m) :
    (heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' mC tC j).1.dagOpCount ≤
      S.dagOpCount + (2 * n + 1 +
        j * (4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5))) := by
  obtain ⟨hM, hS, hA, _⟩ := counts_heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' hmC tC hj
  rw [dagOpCount_def, dagOpCount_def]
  have hring :
      j * (2 * dC' + 2 + 2 * n + tC * (4 * Nat.log 2 mC + 2 * dC + 1)) + j * 4 +
          j * (7 + dC' + 2 * n + tC * (dC + 4)) =
        j * (4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5)) := by ring
  omega

/-- Gate-count upper and lower bounds for `heReduceOptColDAG` (`1 ≤ n`, `1 ≤ mL`, `1 ≤ mC`,
`j ≤ m`). -/
theorem counts_heReduceOptColDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ} (hn : 1 ≤ n)
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col0 : Fin n → ℕ) (L0 : ℕ)
    (ϕ : ℝ) (dL dL' : ℕ) {mL : ℕ} (hmL : 1 ≤ mL) (tL dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC)
    (tC : ℕ) {j : ℕ} (hj : j ≤ m) :
    let res := heReduceOptColDAG S prev prevL col0 L0 ϕ dL dL' mL tL dC dC' mC tC j
    res.1.dagMulCount ≤ S.dagMulCount +
        j * (2 * n - 1 + 2 * dL' + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) +
        (j * j) * (2 * dC' + 2 + 2 * n + tC * (4 * Nat.log 2 mC + 2 * dC + 1)) ∧
      res.1.dagSmulCount ≤ S.dagSmulCount + j * (3 * n) + (j * j) * 4 ∧
      res.1.dagAddCount ≤ S.dagAddCount + j * (6 * n + dL' + tL * (2 * n + dL)) +
        (j * j) * (7 + dC' + 2 * n + tC * (dC + 4)) ∧
      res.1.dagOpCount ≤ S.dagOpCount +
        j * (11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
        (j * j) * (4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5)) ∧
      S.dagOpCount + j * (5 * n + 1) +
        (j * j) * (2 * n + 11 + dC' + tC * (dC + 4)) ≤ res.1.dagOpCount := by
  rw [heReduceOptColDAG_apply]
  suffices h : ∀ k : ℕ,
      let st := Nat.iterate
        (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j) k (S, col0, L0, 0, 0)
      st.1.dagMulCount ≤ S.dagMulCount +
          k * (2 * n - 1 + 2 * dL' + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) +
          (k * j) * (2 * dC' + 2 + 2 * n + tC * (4 * Nat.log 2 mC + 2 * dC + 1)) ∧
        st.1.dagSmulCount ≤ S.dagSmulCount + k * (3 * n) + (k * j) * 4 ∧
        st.1.dagAddCount ≤ S.dagAddCount + k * (6 * n + dL' + tL * (2 * n + dL)) +
          (k * j) * (7 + dC' + 2 * n + tC * (dC + 4)) ∧
        st.1.dagOpCount ≤ S.dagOpCount +
          k * (11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
          (k * j) * (4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5)) ∧
        S.dagOpCount + k * (5 * n + 1) +
          (k * j) * (2 * n + 11 + dC' + tC * (dC + 4)) ≤ st.1.dagOpCount from h j
  intro k; induction k with
  | zero => simp
  | succ q ih =>
    obtain ⟨ihM, ihS, ihA, ihOpLe, ihOpGe⟩ := ih
    rw [Function.iterate_succ_apply', heReduceOptColStepDAG_apply]; dsimp only
    set st := Nat.iterate
      (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j) q (S, col0, L0, 0, 0)
    have hInn := counts_heReduceOptInnerDAG st.1 prev prevL st.2.1 st.2.2.1 ϕ dC dC' hmC tC hj
    have hInnOp :=
      opCount_heReduceOptInnerDAG_le st.1 prev prevL st.2.1 st.2.2.1 ϕ dC dC' hmC tC hj
    set inn := heReduceOptInnerDAG st.1 prev prevL st.2.1 st.2.2.1 ϕ dC dC' mC tC j
    have hInnLt : ∀ i : Fin n, inn.2.1 i < inn.1.gates.length :=
      wire_lt_heReduceOptInnerDAG st.1 prev prevL st.2.1 st.2.2.1 ϕ dC dC' mC tC j
    have hLow := counts_lowApproxDAG inn.1 hn hInnLt dL dL' hmL tL
    have hLowOpLe := opCount_lowApproxDAG inn.1 hn hInnLt dL dL' hmL tL
    have hLowOpGe := opCount_lowApproxDAG_ge inn.1 n hInnLt dL dL' mL tL
    change inn.1.dagMulCount ≤ st.1.dagMulCount +
        (n + j * (2 * dC' + 2 + 2 * n + tC * (4 * Nat.log 2 mC + 2 * dC + 1))) ∧
      inn.1.dagSmulCount = st.1.dagSmulCount + j * 4 ∧
      inn.1.dagAddCount = st.1.dagAddCount + (n + 1 + j * (7 + dC' + 2 * n + tC * (dC + 4))) ∧
      st.1.dagOpCount + (n + 1 + j * (2 * n + 11 + dC' + tC * (dC + 4))) ≤ inn.1.dagOpCount at hInn
    change inn.1.dagOpCount ≤ st.1.dagOpCount + (2 * n + 1 +
      j * (4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5))) at hInnOp
    have hqj : (q + 1) * j = q * j + j := Nat.succ_mul q j
    have hm1 : q * (2 * n - 1 + 2 * dL' + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) +
        (2 * n - 1 + 2 * dL' + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) =
        (q + 1) * (2 * n - 1 + 2 * dL' + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) :=
      (Nat.succ_mul q _).symm
    have hm2 : q * (3 * n) + 3 * n = (q + 1) * (3 * n) := (Nat.succ_mul q _).symm
    have hm3 : q * (6 * n + dL' + tL * (2 * n + dL)) + (6 * n + dL' + tL * (2 * n + dL)) =
        (q + 1) * (6 * n + dL' + tL * (2 * n + dL)) := (Nat.succ_mul q _).symm
    have hm4 : q * (11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
        (11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) =
        (q + 1) * (11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) :=
      (Nat.succ_mul q _).symm
    have hm5 : q * (5 * n + 1) + (5 * n + 1) = (q + 1) * (5 * n + 1) := (Nat.succ_mul q _).symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hqj, Nat.add_mul (q * j) j _, ← hm1]; omega
    · rw [hqj, Nat.add_mul (q * j) j 4, ← hm2]; omega
    · rw [hqj, Nat.add_mul (q * j) j _, ← hm3]; omega
    · rw [hqj, Nat.add_mul (q * j) j _, ← hm4]; omega
    · rw [hqj, Nat.add_mul (q * j) j _, ← hm5]; omega

/-- Complete inductive gate-count invariant for `heReduceOptAuxDAG` (`1 ≤ n`, `1 ≤ mL`, `1 ≤ mC`,
`s ≤ m`). -/
theorem counts_heReduceOptAuxDAG {n m : ℕ} (hn : 1 ≤ n) (ϕ : ℝ) (dL dL' : ℕ) {mL : ℕ}
    (hmL : 1 ≤ mL) (tL dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC) (tC : ℕ) :
    ∀ s ≤ m, let res := heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC s
      let L_loop := s * (s - 1) / 2
      let C_tot := s * (s - 1) * (2 * s - 1) / 6
      res.1.dagMulCount ≤
          m * (2 * dL' + (n - 1) + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) +
          L_loop * (2 * n - 1 + 2 * dL' + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) +
          C_tot * (2 * dC' + 2 + 2 * n + tC * (4 * Nat.log 2 mC + 2 * dC + 1)) ∧
        res.1.dagSmulCount ≤ (m + L_loop) * (3 * n) + C_tot * 4 ∧
        res.1.dagAddCount ≤ m * (5 * n - 1 + dL' + tL * (2 * n + dL)) +
          L_loop * (6 * n + dL' + tL * (2 * n + dL)) +
          C_tot * (7 + dC' + 2 * n + tC * (dC + 4)) ∧
        res.1.dagOpCount ≤ m * (9 * n + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
          L_loop * (11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
          C_tot * (4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5)) ∧
        m * (4 * n) + L_loop * (5 * n + 1) + C_tot * (2 * n + 11 + dC' + tC * (dC + 4)) ≤
          res.1.dagOpCount := by
  intro s hs; induction s with
  | zero =>
    have hInit := heReduceOptInitDAG_spec n m dL dL' mL tL
    rw [heReduceOptAuxDAG_zero]; dsimp only
    obtain ⟨hM, hS, hA⟩ := hInit.2.2.2.2.2.2.2.2.2.2.1 hn hmL
    have hGe := hInit.2.2.2.2.2.2.2.2.2.2.2
    have hOpLe : (heReduceOptInitDAG n m dL dL' mL tL).1.dagOpCount ≤
        m * (9 * n + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) := by
      rw [dagOpCount_def]
      have hsum :
          m * (2 * dL' + (n - 1) + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) + m * (3 * n) +
              m * (5 * n - 1 + dL' + tL * (2 * n + dL)) ≤
            m * (9 * n + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) := by
        rw [← Nat.mul_add, ← Nat.mul_add]; refine Nat.mul_le_mul_left m ?_
        have htl : tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1)) + tL * (2 * n + dL) ≤
            tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n) :=
          (Nat.mul_add tL _ _).symm.trans_le (Nat.mul_le_mul_left tL (by omega))
        omega
      omega
    simpa using ⟨hM, hS, hA, hOpLe, hGe⟩
  | succ r ih =>
    obtain ⟨ihM, ihS, ihA, ihOpLe, ihOpGe⟩ := ih (Nat.le_of_succ_le hs)
    have hr : r < m := hs
    rw [heReduceOptAuxDAG_succ]; dsimp only; rw [dite_eq_left hr]; dsimp only
    set st := heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC r
    have hCol := counts_heReduceOptColDAG st.1 hn st.2.1 st.2.2.1 (st.2.1 ⟨r, hr⟩)
      (st.2.2.1 ⟨r, hr⟩) ϕ dL dL' hmL tL dC dC' hmC tC (Nat.le_of_lt hr)
    have htri : r * (r - 1) / 2 + r = (r + 1) * (r + 1 - 1) / 2 := by
      rw [Nat.add_sub_cancel]; exact tri_succ_c r
    have hsq : r * (r - 1) * (2 * r - 1) / 6 + r * r =
        (r + 1) * (r + 1 - 1) * (2 * (r + 1) - 1) / 6 := by
      rw [Nat.add_sub_cancel]; exact sq_sum_succ_c r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← htri, ← hsq, Nat.add_mul (r * (r - 1) / 2) r,
        Nat.add_mul (r * (r - 1) * (2 * r - 1) / 6) (r * r)]; omega
    · rw [← htri, ← hsq, ← Nat.add_assoc m _ r, Nat.add_mul (m + r * (r - 1) / 2) r (3 * n),
        Nat.add_mul (r * (r - 1) * (2 * r - 1) / 6) (r * r) 4]; omega
    · rw [← htri, ← hsq, Nat.add_mul (r * (r - 1) / 2) r,
        Nat.add_mul (r * (r - 1) * (2 * r - 1) / 6) (r * r)]; omega
    · rw [← htri, ← hsq, Nat.add_mul (r * (r - 1) / 2) r,
        Nat.add_mul (r * (r - 1) * (2 * r - 1) / 6) (r * r)]; omega
    · rw [← htri, ← hsq, Nat.add_mul (r * (r - 1) / 2) r,
        Nat.add_mul (r * (r - 1) * (2 * r - 1) / 6) (r * r)]; omega

/-- Exact gate-count upper bounds for the shared-wire Algorithm 7 DAG `heReduceOptDAG`
(`1 ≤ n`, `1 ≤ mL`, `1 ≤ mC`). -/
theorem counts_heReduceOptDAG {n m : ℕ} (hn : 1 ≤ n) (ϕ : ℝ) (dL dL' : ℕ) {mL : ℕ}
    (hmL : 1 ≤ mL) (tL dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC) (tC : ℕ) :
    let res := heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC
    let L_loop := m * (m - 1) / 2
    let C_tot := m * (m - 1) * (2 * m - 1) / 6
    res.1.dagMulCount ≤
        m * (2 * dL' + (n - 1) + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) +
        L_loop * (2 * n - 1 + 2 * dL' + tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) +
        C_tot * (2 * dC' + 2 + 2 * n + tC * (4 * Nat.log 2 mC + 2 * dC + 1)) ∧
      res.1.dagSmulCount ≤ (m + L_loop) * (3 * n) + C_tot * 4 ∧
      res.1.dagAddCount ≤ m * (5 * n - 1 + dL' + tL * (2 * n + dL)) +
        L_loop * (6 * n + dL' + tL * (2 * n + dL)) +
        C_tot * (7 + dC' + 2 * n + tC * (dC + 4)) := by
  have h := counts_heReduceOptAuxDAG hn ϕ dL dL' hmL tL dC dC' hmC tC m le_rfl
  rw [heReduceOptDAG_def]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Exact call-count weighted operation upper bound for `heReduceOptDAG` (`1 ≤ n`, `1 ≤ mL`,
`1 ≤ mC`), cleanly separating row dimension `n` from column count `m`. -/
theorem opCount_heReduceOptDAG_exact_bound {n m : ℕ} (hn : 1 ≤ n) (ϕ : ℝ) (dL dL' : ℕ)
    {mL : ℕ} (hmL : 1 ≤ mL) (tL dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC) (tC : ℕ) :
    (heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).1.dagOpCount ≤
      m * (9 * n + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
      (m * (m - 1) / 2) *
        (11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
      (m * (m - 1) * (2 * m - 1) / 6) *
        (4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5)) := by
  rw [heReduceOptDAG_def]
  exact (counts_heReduceOptAuxDAG hn ϕ dL dL' hmL tL dC dC' hmC tC m le_rfl).2.2.2.1

/-- Asymptotic arithmetic complexity upper bound (`thm: depth and complexity optimized`) for
`heReduceOptDAG` (`1 ≤ n`, `1 ≤ mL`, `1 ≤ mC`) explicitly separating `n` and `m`:
`O(m^3 (n + d'_C + t_C (d_C + log m_C)) + m^2 (n + d'_L + t_L (d_L + n log m_L)))` (where the
`4 * n` per inner-loop step is scalar column arithmetic without SIMD packing). -/
theorem opCount_heReduceOptDAG_le {n m : ℕ} (hn : 1 ≤ n) (ϕ : ℝ) (dL dL' : ℕ) {mL : ℕ}
    (hmL : 1 ≤ mL) (tL dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC) (tC : ℕ) :
    (heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).1.dagOpCount ≤
      m ^ 3 * (4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5)) +
      m ^ 2 * (11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) := by
  have hex := opCount_heReduceOptDAG_exact_bound (n := n) (m := m) hn ϕ dL dL' hmL tL dC dC' hmC tC
  have hm_sq : m + m * (m - 1) / 2 ≤ m ^ 2 := by
    cases m with
    | zero => simp
    | succ r =>
      have hle : (r + 1) * r / 2 + (r + 1) ≤ (r + 1) * (r + 1) := by
        have h1 : (r + 1) * r + 2 * (r + 1) ≤ 2 * ((r + 1) * (r + 1)) := by nlinarith
        rw [← Nat.add_mul_div_left _ _ (by norm_num)]
        exact Nat.div_le_of_le_mul h1
      simpa [Nat.add_sub_cancel, sq, Nat.add_comm] using hle
  have hm_cube : m * (m - 1) * (2 * m - 1) / 6 ≤ m ^ 3 := by
    have h1 : m - 1 ≤ m := Nat.sub_le m 1
    have h2 : 2 * m - 1 ≤ 2 * m := Nat.sub_le (2 * m) 1
    have h3 : m * (m - 1) * (2 * m - 1) ≤ m * m * (2 * m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left m h1) h2
    have h4 : m * m * (2 * m) ≤ 6 * m ^ 3 := by
      have : m * m * (2 * m) = 2 * m ^ 3 := by ring
      omega
    exact Nat.div_le_of_le_mul (h3.trans h4)
  set BL := 11 * n + 1 + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)
  set BC := 4 * n + 3 * dC' + 13 + tC * (3 * dC + 4 * Nat.log 2 mC + 5)
  have h1 : m * (9 * n + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
      (m * (m - 1) / 2) * BL ≤ m ^ 2 * BL := by
    have hsub : 9 * n + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n) ≤ BL := by
      dsimp [BL]; omega
    calc m * (9 * n + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
          (m * (m - 1) / 2) * BL
        ≤ m * BL + (m * (m - 1) / 2) * BL := Nat.add_le_add_right (Nat.mul_le_mul_left m hsub) _
      _ = (m + m * (m - 1) / 2) * BL := (Nat.add_mul _ _ _).symm
      _ ≤ m ^ 2 * BL := Nat.mul_le_mul_right BL hm_sq
  have h2 : (m * (m - 1) * (2 * m - 1) / 6) * BC ≤ m ^ 3 * BC :=
    Nat.mul_le_mul_right BC hm_cube
  calc (heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).1.dagOpCount
      ≤ m * (9 * n + 3 * dL' + tL * (3 * dL + 2 * n * Nat.log 2 mL + 3 * n)) +
          (m * (m - 1) / 2) * BL + (m * (m - 1) * (2 * m - 1) / 6) * BC := hex
    _ ≤ m ^ 2 * BL + m ^ 3 * BC := Nat.add_le_add h1 h2
    _ = m ^ 3 * BC + m ^ 2 * BL := Nat.add_comm _ _

/-- Explicit operation-count lower bound for `heReduceOptDAG` (`1 ≤ n`, `1 ≤ mL`, `1 ≤ mC`),
establishing linear dependence on row dimension `n` even when `m` is fixed and small (`m ≥ 1`). -/
theorem opCount_heReduceOptDAG_ge {n m : ℕ} (hn : 1 ≤ n) (ϕ : ℝ) (dL dL' : ℕ) {mL : ℕ}
    (hmL : 1 ≤ mL) (tL dC dC' : ℕ) {mC : ℕ} (hmC : 1 ≤ mC) (tC : ℕ) :
    m * (4 * n) + (m * (m - 1) / 2) * (5 * n + 1) +
        (m * (m - 1) * (2 * m - 1) / 6) * (2 * n + 11 + dC' + tC * (dC + 4)) ≤
      (heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).1.dagOpCount := by
  rw [heReduceOptDAG_def]
  exact (counts_heReduceOptAuxDAG hn ϕ dL dL' hmL tL dC dC' hmC tC m le_rfl).2.2.2.2

/-- Square `n × n` specialization (`m_L = m_C = 2`, `1 ≤ n`) of the optimized reduction complexity
bound, retaining the explicit scalar-wire `O(n^4)` term from non-SIMD coordinate updates alongside
the `n^3` and `n^2` terms. -/
theorem heReduceOptDAG_square_complexity {n : ℕ} (hn : 1 ≤ n) (ϕ : ℝ)
    (dL dL' tL dC dC' tC : ℕ) :
    (heReduceOptDAG n n ϕ dL dL' 2 tL dC dC' 2 tC).1.dagOpCount ≤
      n ^ 3 * (4 * n + 3 * dC' + 13 + tC * (3 * dC + 9)) +
      n ^ 2 * (11 * n + 1 + 3 * dL' + tL * (3 * dL + 5 * n)) := by
  have h := opCount_heReduceOptDAG_le (n := n) (m := n) hn ϕ dL dL' (mL := 2) (by decide)
    tL dC dC' (mC := 2) (by decide) tC
  have hlog : Nat.log 2 2 = 1 := by decide
  rw [hlog, show 3 * dC + 4 * 1 + 5 = 3 * dC + 9 by ring,
    show 3 * dL + 2 * n * 1 + 3 * n = 3 * dL + 5 * n by ring] at h
  exact h

end DagState

end

end Papers.arxiv_2307_01923
