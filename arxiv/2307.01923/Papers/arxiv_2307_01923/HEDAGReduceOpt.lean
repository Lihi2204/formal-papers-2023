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

public import Papers.arxiv_2307_01923.HEDAGComp
public import Papers.arxiv_2307_01923.HEDAGLow
public import Papers.arxiv_2307_01923.HEReduceOptimized

import Mathlib.Tactic.Ring

/-!
# Shared-Wire Arithmetic DAG Realization of `HE-Reduce-Optimized` (Algorithm 7)

This module compiles Algorithm 7 (`HE-Reduce-Optimized`) from Section 4.1 into a single shared-wire
`DagState ℝ (Fin n × Fin m)` builder (`heReduceOptDAG`) and single-entry `ArithDAG` projections
(`heReduceOptEntryDAG`), proving:

1. Well-formedness and output-wire validity for all `n, m : ℕ`;
2. Exact plaintext equivalence with `heReduceOptimizedRect` and homomorphic decryption correctness
   (`HEScheme.dec_evalDAG_heReduceOpt`) under any `HEScheme ℝ C`;
3. Exact multiplicative depths (`(j * (j + 1) / 2) * (D_L + D_C + 1)` per entry, worst-case
   `m * (m - 1) / 2 * (D_L + D_C + 1)` across the output matrix, and internal maximum gate depth
   `m * (m - 1) / 2 * (D_L + D_C + 1) + D_L` attained at the final cached `Low` register `L_{m-1}`);
4. Exact structural call counts `lowCalls = m + m * (m - 1) / 2` and
   `lowCompCalls = m * (m - 1) * (2 * m - 1) / 6`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

namespace DagState

section InnerDAG

/-- Single-coordinate update `cumLeft_i + ω * (col_i - prev_i) ^ 2` inside a shared `DagState`.
-/
noncomputable def optInnerCoordStep {ι : Type*} {n : ℕ} (wOmega : ℕ)
    (col prevCol cumLeft : Fin n → ℕ) (S' : DagState ℝ ι) (i : Fin n) :
    DagState ℝ ι × ℕ :=
  let diff := S'.allocSub (col i) (prevCol i)
  let diffSq := diff.1.allocMul diff.2 diff.2
  let prod := diffSq.1.allocMul wOmega diffSq.2
  prod.1.allocAdd (cumLeft i) prod.2

/-- `optInnerCoordStep` extends `S'`. -/
theorem extends_optInnerCoordStep {ι : Type*} {n : ℕ} (wOmega : ℕ)
    (col prevCol cumLeft : Fin n → ℕ) (S' : DagState ℝ ι) (i : Fin n) :
    S'.Extends (optInnerCoordStep wOmega col prevCol cumLeft S' i).1 := by
  rw [optInnerCoordStep]
  exact (extends_allocSub _ _ _).trans ((extends_allocMul _ _ _).trans
    ((extends_allocMul _ _ _).trans (extends_allocAdd _ _ _)))

/-- Exact gate counts added by `optInnerCoordStep`: `2` `.mul`, `0` `.smul`, `2` `.add`/`.sub`. -/
theorem counts_optInnerCoordStep {ι : Type*} {n : ℕ} (wOmega : ℕ)
    (col prevCol cumLeft : Fin n → ℕ) (S' : DagState ℝ ι) (i : Fin n) :
    (optInnerCoordStep wOmega col prevCol cumLeft S' i).1.dagMulCount = S'.dagMulCount + 2 ∧
      (optInnerCoordStep wOmega col prevCol cumLeft S' i).1.dagSmulCount = S'.dagSmulCount ∧
      (optInnerCoordStep wOmega col prevCol cumLeft S' i).1.dagAddCount = S'.dagAddCount + 2 := by
  rw [optInnerCoordStep]; simp [Nat.add_assoc]

private lemma optInnerCoordStep_spec {ι : Type*} {n : ℕ} {S₀ S' : DagState ℝ ι}
    (hE : S₀.Extends S') {wOmega : ℕ} (hwO : wOmega < S₀.gates.length)
    {col prevCol cumLeft : Fin n → ℕ}
    (hcol : ∀ i, col i < S₀.gates.length) (hprev : ∀ i, prevCol i < S₀.gates.length)
    (hcum : ∀ i, cumLeft i < S₀.gates.length) (i : Fin n) :
    let res := optInnerCoordStep wOmega col prevCol cumLeft S' i
    S'.Extends res.1 ∧ res.2 < res.1.gates.length ∧ (S'.Wf → res.1.Wf) ∧
      (∀ x, res.1.evalWire x res.2 = S₀.evalWire x (cumLeft i) +
        S₀.evalWire x wOmega * (S₀.evalWire x (col i) - S₀.evalWire x (prevCol i)) ^ 2) ∧
      res.1.wireDepth res.2 = max (S₀.wireDepth (cumLeft i))
        (max (S₀.wireDepth wOmega)
          (max (S₀.wireDepth (col i)) (S₀.wireDepth (prevCol i)) + 1) + 1) ∧
      res.1.maxGateDepth = max S'.maxGateDepth (max (S₀.wireDepth (cumLeft i))
        (max (S₀.wireDepth wOmega)
          (max (S₀.wireDepth (col i)) (S₀.wireDepth (prevCol i)) + 1) + 1)) := by
  rw [optInnerCoordStep]
  set d := S'.allocSub (col i) (prevCol i)
  set d2 := d.1.allocMul d.2 d.2
  set pr := d2.1.allocMul wOmega d2.2
  set res := pr.1.allocAdd (cumLeft i) pr.2
  have hdLt : d.2 < d.1.gates.length := allocSub_wire_lt _ _ _
  have hd2Lt : d2.2 < d2.1.gates.length := allocMul_wire_lt _ _ _
  have hprLt : pr.2 < pr.1.gates.length := allocMul_wire_lt _ _ _
  have hEd : S₀.Extends d.1 := hE.trans (extends_allocSub _ _ _)
  have hEd2 : S₀.Extends d2.1 := hEd.trans (extends_allocMul _ _ _)
  have hEpr : S₀.Extends pr.1 := hEd2.trans (extends_allocMul _ _ _)
  have hdEv : ∀ x, d.1.evalWire x d.2 = S₀.evalWire x (col i) - S₀.evalWire x (prevCol i) := by
    intro x; dsimp [d]; rw [allocSub_eq, evalWire_pushGate_self, DagGate.eval_sub,
      evalWire_of_extends hE x (hcol i), evalWire_of_extends hE x (hprev i)]
  have hd2Ev : ∀ x, d2.1.evalWire x d2.2 =
      (S₀.evalWire x (col i) - S₀.evalWire x (prevCol i)) ^ 2 := fun x ↦ by
    dsimp [d2]; rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul, hdEv x, sq]
  have hprEv : ∀ x, pr.1.evalWire x pr.2 =
      S₀.evalWire x wOmega * (S₀.evalWire x (col i) - S₀.evalWire x (prevCol i)) ^ 2 := fun x ↦ by
    dsimp [pr]; rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul,
      evalWire_of_extends hEd2 x hwO, hd2Ev x]
  have hdD : d.1.wireDepth d.2 = max (S₀.wireDepth (col i)) (S₀.wireDepth (prevCol i)) := by
    dsimp [d]; rw [allocSub_eq, wireDepth_pushGate_self, DagGate.depth_sub,
      wireDepth_of_extends hE (hcol i), wireDepth_of_extends hE (hprev i)]
  have hd2D : d2.1.wireDepth d2.2 =
      max (S₀.wireDepth (col i)) (S₀.wireDepth (prevCol i)) + 1 := by
    dsimp [d2]; rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul, hdD, max_self]
  have hprD : pr.1.wireDepth pr.2 = max (S₀.wireDepth wOmega)
      (max (S₀.wireDepth (col i)) (S₀.wireDepth (prevCol i)) + 1) + 1 := by
    dsimp [pr]; rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul,
      wireDepth_of_extends hEd2 hwO, hd2D]
  have hcLt : S₀.wireDepth (col i) ≤ S'.maxGateDepth :=
    (wireDepth_of_extends hE (hcol i)).symm ▸ S'.wireDepth_le_maxGateDepth _
  have hpLt : S₀.wireDepth (prevCol i) ≤ S'.maxGateDepth :=
    (wireDepth_of_extends hE (hprev i)).symm ▸ S'.wireDepth_le_maxGateDepth _
  have hdMax : d.1.maxGateDepth = S'.maxGateDepth := by
    dsimp [d]; rw [allocSub_eq, maxGateDepth_pushGate, DagGate.depth_sub,
      wireDepth_of_extends hE (hcol i), wireDepth_of_extends hE (hprev i)]; omega
  have hd2Max : d2.1.maxGateDepth = max S'.maxGateDepth
      (max (S₀.wireDepth (col i)) (S₀.wireDepth (prevCol i)) + 1) := by
    dsimp [d2]; rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul, hdD, max_self, hdMax]
    omega
  have hprMax : pr.1.maxGateDepth = max S'.maxGateDepth (max (S₀.wireDepth wOmega)
      (max (S₀.wireDepth (col i)) (S₀.wireDepth (prevCol i)) + 1) + 1) := by
    dsimp [pr]; rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul,
      wireDepth_of_extends hEd2 hwO, hd2D, hd2Max]; omega
  refine ⟨(extends_allocSub _ _ _).trans ((extends_allocMul _ _ _).trans
      ((extends_allocMul _ _ _).trans (extends_allocAdd _ _ _))),
    allocAdd_wire_lt _ _ _, fun hS ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · have hw1 := wf_allocSub hS (lt_of_lt_of_le (hcol i) hE.length_le)
      (lt_of_lt_of_le (hprev i) hE.length_le)
    have hw2 := wf_allocMul hw1 hdLt hdLt
    have hw3 := wf_allocMul hw2 (lt_of_lt_of_le hwO hEd2.length_le) hd2Lt
    exact wf_allocAdd hw3 (lt_of_lt_of_le (hcum i) hEpr.length_le) hprLt
  · dsimp [res]; rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add,
      evalWire_of_extends hEpr x (hcum i), hprEv x]
  · dsimp [res]; rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add,
      wireDepth_of_extends hEpr (hcum i), hprD]
  · dsimp [res]; rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add,
      wireDepth_of_extends hEpr (hcum i), hprD, hprMax]; omega

/-- Shared-wire DAG accumulator for `heReduceOptInnerLoop`, executing `s` steps and recording
`(S', cumOmegaWire, cumLeftWires, lowCompCalls)`. -/
noncomputable def heReduceOptInnerLoopDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' mC tC : ℕ) : ℕ → DagState ℝ ι × ℕ × (Fin n → ℕ) × ℕ
  | 0 =>
    let c0 := S.allocConst 0
    (c0.1, c0.2, fun _ ↦ c0.2, 0)
  | s + 1 =>
    let acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC s
    if hs : s < m then
      let j₀ : Fin m := ⟨s, hs⟩
      let ω := acc.1.lowCompApproxDAG n (prevL j₀) Lcol ϕ dC dC' mC tC
      let cumΩ := ω.1.allocAdd acc.2.1 ω.2
      let cumL := mapFinDAG cumΩ.1 n (optInnerCoordStep ω.2 col (prev j₀) acc.2.2.1)
      (cumL.1, cumΩ.2, cumL.2, acc.2.2.2 + 1)
    else acc

/-- Base case `s = 0` of `heReduceOptInnerLoopDAG`. -/
theorem heReduceOptInnerLoopDAG_zero {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' mC tC : ℕ) :
    heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC 0 =
      let c0 := S.allocConst 0; (c0.1, c0.2, fun _ ↦ c0.2, 0) := by rfl

/-- Successor step of `heReduceOptInnerLoopDAG`. -/
theorem heReduceOptInnerLoopDAG_succ {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' mC tC s : ℕ) :
    heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC (s + 1) =
      let acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC s
      if hs : s < m then
        let j₀ : Fin m := ⟨s, hs⟩
        let ω := acc.1.lowCompApproxDAG n (prevL j₀) Lcol ϕ dC dC' mC tC
        let cumΩ := ω.1.allocAdd acc.2.1 ω.2
        let cumL := mapFinDAG cumΩ.1 n (optInnerCoordStep ω.2 col (prev j₀) acc.2.2.1)
        (cumL.1, cumΩ.2, cumL.2, acc.2.2.2 + 1)
      else acc := by rfl

/-- `heReduceOptInnerLoopDAG` extends `S`. -/
theorem extends_heReduceOptInnerLoopDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' mC tC s : ℕ) :
    S.Extends (heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC s).1 := by
  induction s with
  | zero => rw [heReduceOptInnerLoopDAG_zero]; exact extends_allocConst S 0
  | succ r ih =>
    rw [heReduceOptInnerLoopDAG_succ]; dsimp only; split_ifs with hr
    · exact ih.trans ((extends_lowCompApproxDAG _ _ _ _ _ _ _ _ _).trans
        ((extends_allocAdd _ _ _).trans
          (extends_mapFinDAG _ n _ fun _ _ _ ↦ extends_optInnerCoordStep _ _ _ _ _ _)))
    · exact ih

private lemma innerLoopDAG_meta {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (hprev : ∀ j i, prev j i < S.gates.length) (hprevL : ∀ j, prevL j < S.gates.length)
    (hcol : ∀ i, col i < S.gates.length) (hLcol : Lcol < S.gates.length)
    (ϕ : ℝ) (dC dC' mC tC : ℕ) :
    ∀ s ≤ m,
      let acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC s
      acc.2.1 < acc.1.gates.length ∧ (∀ i, acc.2.2.1 i < acc.1.gates.length) ∧
      (S.Wf → acc.1.Wf) ∧ acc.2.2.2 = s ∧
      ∀ x : ι → ℝ,
        (acc.1.evalWire x acc.2.1, fun i ↦ acc.1.evalWire x (acc.2.2.1 i)) =
          heReduceOptInnerLoop (fun j i ↦ S.evalWire x (prev j i)) (fun j ↦ S.evalWire x (prevL j))
            (fun i ↦ S.evalWire x (col i)) (S.evalWire x Lcol) ϕ dC dC' mC tC s := by
  intro s hs; induction s with
  | zero =>
    refine ⟨allocConst_wire_lt S 0, fun _ ↦ allocConst_wire_lt S 0, fun hS ↦ wf_allocConst hS 0,
      rfl, fun x ↦ ?_⟩
    exact Prod.ext (by simp [heReduceOptInnerLoopDAG_zero])
      (funext fun _ ↦ by simp [heReduceOptInnerLoopDAG_zero])
  | succ r ih =>
    obtain ⟨ihOm, ihL, ihWf, ihCalls, ihEv⟩ := ih (Nat.le_of_succ_le hs)
    have hr : r < m := hs
    rw [heReduceOptInnerLoopDAG_succ]; dsimp only; rw [dite_eq_left hr]; dsimp only
    set acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC r
    have hEacc : S.Extends acc.1 :=
      extends_heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC r
    set ω := acc.1.lowCompApproxDAG n (prevL ⟨r, hr⟩) Lcol ϕ dC dC' mC tC
    set cumΩ := ω.1.allocAdd acc.2.1 ω.2
    have hprevL_acc : prevL ⟨r, hr⟩ < acc.1.gates.length :=
      lt_of_lt_of_le (hprevL ⟨r, hr⟩) hEacc.length_le
    have hLcol_acc : Lcol < acc.1.gates.length := lt_of_lt_of_le hLcol hEacc.length_le
    have hωSpec := wf_lt_lowCompApproxDAG acc.1 n hprevL_acc hLcol_acc ϕ dC dC' mC tC
    have hEω : acc.1.Extends ω.1 := extends_lowCompApproxDAG _ _ _ _ _ _ _ _ _
    have hEc : ω.1.Extends cumΩ.1 := extends_allocAdd _ _ _
    have hE0 : S.Extends cumΩ.1 := hEacc.trans (hEω.trans hEc)
    have hCoord : ∀ S' (i : Fin n), cumΩ.1.Extends S' →
        S'.Extends (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).1 ∧
        (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).2 <
          (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).1.gates.length := by
      intro S' i hES
      have hs0 := optInnerCoordStep_spec hES (lt_of_lt_of_le hωSpec.1 hEc.length_le)
        (fun k ↦ lt_of_lt_of_le (hcol k) hE0.length_le)
        (fun k ↦ lt_of_lt_of_le (hprev ⟨r, hr⟩ k) hE0.length_le)
        (fun k ↦ lt_of_lt_of_le (ihL k) (hEω.trans hEc).length_le) i
      exact ⟨hs0.1, hs0.2.1⟩
    have hEcL := extends_mapFinDAG cumΩ.1 n _ (fun S' i hES ↦ (hCoord S' i hES).1)
    have hCumOmLt : cumΩ.2 < (mapFinDAG cumΩ.1 n
        (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1)).1.gates.length :=
      lt_of_lt_of_le (allocAdd_wire_lt _ _ _) hEcL.length_le
    refine ⟨hCumOmLt, wire_lt_mapFinDAG _ n _ (fun S' i hES ↦ (hCoord S' i hES).1)
        (fun S' i hES ↦ (hCoord S' i hES).2), fun hS ↦ ?_, by omega, fun x ↦ ?_⟩
    · have hCumWf : cumΩ.1.Wf := wf_allocAdd (hωSpec.2 (ihWf hS))
        (lt_of_lt_of_le ihOm hEω.length_le) hωSpec.1
      exact wf_mapFinDAG hCumWf n _ (fun S' i hES ↦ (hCoord S' i hES).1) fun S' i hES hS' ↦
        (optInnerCoordStep_spec hES (lt_of_lt_of_le hωSpec.1 hEc.length_le)
          (fun k ↦ lt_of_lt_of_le (hcol k) hE0.length_le)
          (fun k ↦ lt_of_lt_of_le (hprev ⟨r, hr⟩ k) hE0.length_le)
          (fun k ↦ lt_of_lt_of_le (ihL k) (hEω.trans hEc).length_le) i).2.2.1 hS'
    · rw [heReduceOptInnerLoop_succ]; dsimp only; rw [dite_eq_left hr]
      have ih1 := congrArg Prod.fst (ihEv x)
      have ih2 := congrArg Prod.snd (ihEv x); dsimp only at ih1 ih2
      have hωEv : ω.1.evalWire x ω.2 =
          lowCompApprox n (S.evalWire x (prevL ⟨r, hr⟩)) (S.evalWire x Lcol) ϕ dC dC' mC tC := by
        rw [evalWire_lowCompApproxDAG _ _ hprevL_acc hLcol_acc,
          evalWire_of_extends hEacc x (hprevL ⟨r, hr⟩), evalWire_of_extends hEacc x hLcol]
      have hCumOmEv : cumΩ.1.evalWire x cumΩ.2 =
          (heReduceOptInnerLoop (fun j i ↦ S.evalWire x (prev j i))
            (fun j ↦ S.evalWire x (prevL j)) (fun i ↦ S.evalWire x (col i))
            (S.evalWire x Lcol) ϕ dC dC' mC tC r).1 +
          lowCompApprox n (S.evalWire x (prevL ⟨r, hr⟩)) (S.evalWire x Lcol) ϕ dC dC' mC tC := by
        dsimp [cumΩ]; rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add,
          evalWire_of_extends hEω x ihOm, ih1, hωEv]
      refine Prod.ext ((evalWire_of_extends hEcL x (allocAdd_wire_lt _ _ _)).trans hCumOmEv)
        (funext fun i ↦ ?_)
      refine evalWire_mapFinDAG cumΩ.1 n _ (fun S' k hES ↦ (hCoord S' k hES).1)
        (fun S' k hES ↦ (hCoord S' k hES).2) x _ (fun S' k hES ↦ ?_) i
      have hs0 := optInnerCoordStep_spec hES (lt_of_lt_of_le hωSpec.1 hEc.length_le)
        (fun l ↦ lt_of_lt_of_le (hcol l) hE0.length_le)
        (fun l ↦ lt_of_lt_of_le (hprev ⟨r, hr⟩ l) hE0.length_le)
        (fun l ↦ lt_of_lt_of_le (ihL l) (hEω.trans hEc).length_le) k
      rw [hs0.2.2.2.1 x, evalWire_of_extends hEc x hωSpec.1, hωEv,
        evalWire_of_extends (hEω.trans hEc) x (ihL k), evalWire_of_extends hE0 x (hcol k),
        evalWire_of_extends hE0 x (hprev ⟨r, hr⟩ k), congrFun ih2 k]

private lemma innerLoopDAG_depth {ι : Type*} (S : DagState ℝ ι) {n m mC D_L target : ℕ}
    (hmC : 1 ≤ mC) (hDL : 1 ≤ D_L)
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (hprev : ∀ j i, prev j i < S.gates.length) (hprevL : ∀ j, prevL j < S.gates.length)
    (hcol : ∀ i, col i < S.gates.length) (hLcol : Lcol < S.gates.length)
    (hcolD : ∀ i, S.wireDepth (col i) ≤ target) (hLcolD : S.wireDepth Lcol ≤ target + D_L)
    (ϕ : ℝ) (dC dC' tC : ℕ) :
    ∀ s ≤ m,
      (∀ j₀ : Fin m, j₀.val < s → ∀ i, S.wireDepth (prev j₀ i) ≤ target) →
      (∀ j₀ : Fin m, j₀.val < s → S.wireDepth (prevL j₀) ≤ target + D_L) →
      let acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC s
      let D_C := lowCompDepth dC dC' mC tC
      acc.1.wireDepth acc.2.1 ≤ target + D_L + D_C ∧
      (∀ i, acc.1.wireDepth (acc.2.2.1 i) ≤ target + D_L + D_C + 1) ∧
      acc.1.maxGateDepth ≤ max S.maxGateDepth (target + D_L + D_C + 1) := by
  intro s hs hprevD hprevLD; induction s with
  | zero => simp [heReduceOptInnerLoopDAG_zero]
  | succ r ih =>
    obtain ⟨ihOm, ihL, ihMax⟩ := ih (Nat.le_of_succ_le hs)
      (fun j₀ hj₀ ↦ hprevD j₀ (Nat.lt_succ_of_lt hj₀))
      (fun j₀ hj₀ ↦ hprevLD j₀ (Nat.lt_succ_of_lt hj₀))
    have hr : r < m := hs
    rw [heReduceOptInnerLoopDAG_succ]; dsimp only; rw [dite_eq_left hr]; dsimp only
    set acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC r
    have hEacc : S.Extends acc.1 :=
      extends_heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC r
    obtain ⟨haccOmLt, haccLLt, _⟩ :=
      innerLoopDAG_meta S prev prevL col Lcol hprev hprevL hcol hLcol ϕ dC dC' mC tC r
        (Nat.le_of_lt hr)
    have hprevL_acc : prevL ⟨r, hr⟩ < acc.1.gates.length :=
      lt_of_lt_of_le (hprevL ⟨r, hr⟩) hEacc.length_le
    have hLcol_acc : Lcol < acc.1.gates.length := lt_of_lt_of_le hLcol hEacc.length_le
    set ω := acc.1.lowCompApproxDAG n (prevL ⟨r, hr⟩) Lcol ϕ dC dC' mC tC
    set cumΩ := ω.1.allocAdd acc.2.1 ω.2
    have hωD := depth_lowCompApproxDAG acc.1 n hprevL_acc hLcol_acc ϕ dC dC' hmC tC
    rw [wireDepth_of_extends hEacc (hprevL ⟨r, hr⟩), wireDepth_of_extends hEacc hLcol] at hωD
    have h1 := hprevLD ⟨r, hr⟩ (Nat.lt_succ_self r)
    have hω_le : ω.1.wireDepth ω.2 ≤ target + D_L + lowCompDepth dC dC' mC tC := by
      rw [hωD.1]; omega
    have hωMax : ω.1.maxGateDepth ≤
        max S.maxGateDepth (target + D_L + lowCompDepth dC dC' mC tC + 1) := by
      rw [hωD.2]; exact max_le ihMax (le_max_of_le_right (by omega))
    have hωLt : ω.2 < ω.1.gates.length :=
      (wf_lt_lowCompApproxDAG acc.1 n hprevL_acc hLcol_acc ϕ dC dC' mC tC).1
    have hEω : acc.1.Extends ω.1 := extends_lowCompApproxDAG _ _ _ _ _ _ _ _ _
    have hEc : ω.1.Extends cumΩ.1 := extends_allocAdd _ _ _
    have hE0 : S.Extends cumΩ.1 := hEacc.trans (hEω.trans hEc)
    have hCumOmD : cumΩ.1.wireDepth cumΩ.2 ≤ target + D_L + lowCompDepth dC dC' mC tC := by
      dsimp [cumΩ]; rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add,
        wireDepth_of_extends hEω haccOmLt]
      exact max_le ihOm hω_le
    have hCumOmMax : cumΩ.1.maxGateDepth ≤
        max S.maxGateDepth (target + D_L + lowCompDepth dC dC' mC tC + 1) := by
      dsimp [cumΩ]; rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add,
        wireDepth_of_extends hEω haccOmLt]
      exact max_le (max_le ihOm hω_le |>.trans (by omega)) hωMax
    let depFn : Fin n → ℕ := fun i ↦ max (acc.1.wireDepth (acc.2.2.1 i))
      (max (ω.1.wireDepth ω.2) (max (S.wireDepth (col i)) (S.wireDepth (prev ⟨r, hr⟩ i)) + 1) + 1)
    have hdep_le : ∀ i, depFn i ≤ target + D_L + lowCompDepth dC dC' mC tC + 1 := fun i ↦ by
      have h1 := ihL i; have h2 := hcolD i; have h3 := hprevD ⟨r, hr⟩ (Nat.lt_succ_self r) i
      dsimp only [depFn]; omega
    have hCoord : ∀ S' (i : Fin n), cumΩ.1.Extends S' →
        S'.Extends (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).1 ∧
        (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).2 <
          (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).1.gates.length ∧
        (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).1.wireDepth
          (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).2 = depFn i ∧
        (optInnerCoordStep ω.2 col (prev ⟨r, hr⟩) acc.2.2.1 S' i).1.maxGateDepth =
          max S'.maxGateDepth (depFn i) := fun S' i hES ↦ by
      have hs0 := optInnerCoordStep_spec hES (lt_of_lt_of_le hωLt hEc.length_le)
        (fun k ↦ lt_of_lt_of_le (hcol k) hE0.length_le)
        (fun k ↦ lt_of_lt_of_le (hprev ⟨r, hr⟩ k) hE0.length_le)
        (fun k ↦ lt_of_lt_of_le (haccLLt k) (hEω.trans hEc).length_le) i
      rw [wireDepth_of_extends hEc hωLt, wireDepth_of_extends hE0 (hcol i),
        wireDepth_of_extends hE0 (hprev ⟨r, hr⟩ i),
        wireDepth_of_extends (hEω.trans hEc) (haccLLt i)] at hs0
      exact ⟨hs0.1, hs0.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2⟩
    have hEcL := extends_mapFinDAG cumΩ.1 n _ (fun S' i hES ↦ (hCoord S' i hES).1)
    have hcumLt : cumΩ.2 < cumΩ.1.gates.length := allocAdd_wire_lt _ _ _
    refine ⟨(wireDepth_of_extends hEcL hcumLt).trans_le hCumOmD, fun i ↦ ?_, ?_⟩
    · rw [wireDepth_mapFinDAG cumΩ.1 n _ (fun S' k hES ↦ (hCoord S' k hES).1)
        (fun S' k hES ↦ (hCoord S' k hES).2.1) depFn (fun S' k hES ↦ (hCoord S' k hES).2.2.1) i]
      exact hdep_le i
    · rw [maxGateDepth_mapFinDAG cumΩ.1 n _ (fun S' k hES ↦ (hCoord S' k hES).1) depFn
        (fun S' k hES ↦ (hCoord S' k hES).2.2.2)]
      exact max_le hCumOmMax (Finset.sup_le_iff.mpr fun i _ ↦ le_max_of_le_right (hdep_le i))

/-- Shared-wire DAG realization of `heReduceOptInner`, allocating `c1 = 1` and
`oneMinus = 1 - cumOmega` once outside the `n`-coordinate loop. -/
noncomputable def heReduceOptInnerDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' mC tC j : ℕ) : DagState ℝ ι × (Fin n → ℕ) × ℕ :=
  let acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC j
  let c1 := acc.1.allocConst 1
  let oneMinus := c1.1.allocSub c1.2 acc.2.1
  let res := mapFinDAG oneMinus.1 n fun S' i ↦
    let term := S'.allocMul oneMinus.2 (col i)
    term.1.allocAdd (acc.2.2.1 i) term.2
  (res.1, res.2, acc.2.2.2)

/-- Unfolding lemma for `heReduceOptInnerDAG`. -/
theorem heReduceOptInnerDAG_apply {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' mC tC j : ℕ) :
    heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' mC tC j =
      let acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC j
      let c1 := acc.1.allocConst 1
      let oneMinus := c1.1.allocSub c1.2 acc.2.1
      let res := mapFinDAG oneMinus.1 n fun S' i ↦
        let term := S'.allocMul oneMinus.2 (col i)
        term.1.allocAdd (acc.2.2.1 i) term.2
      (res.1, res.2, acc.2.2.2) := by rfl

/-- `heReduceOptInnerDAG` extends `S`. -/
theorem extends_heReduceOptInnerDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (ϕ : ℝ) (dC dC' mC tC j : ℕ) :
    S.Extends (heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' mC tC j).1 := by
  rw [heReduceOptInnerDAG_apply]
  exact (extends_heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC j).trans
    ((extends_allocConst _ 1).trans ((extends_allocSub _ _ _).trans
      (extends_mapFinDAG _ n _ fun _ _ _ ↦ (extends_allocMul _ _ _).trans
        (extends_allocAdd _ _ _))))

private lemma innerDAG_meta {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (hprev : ∀ j i, prev j i < S.gates.length) (hprevL : ∀ j, prevL j < S.gates.length)
    (hcol : ∀ i, col i < S.gates.length) (hLcol : Lcol < S.gates.length)
    (ϕ : ℝ) (dC dC' mC tC : ℕ) {j : ℕ} (hj : j ≤ m) :
    let res := heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' mC tC j
    (∀ i, res.2.1 i < res.1.gates.length) ∧ (S.Wf → res.1.Wf) ∧ res.2.2 = j ∧
      ∀ x : ι → ℝ, ∀ i : Fin n, res.1.evalWire x (res.2.1 i) =
        heReduceOptInner (fun r i' ↦ S.evalWire x (prev r i')) (fun r ↦ S.evalWire x (prevL r))
          (fun i' ↦ S.evalWire x (col i')) (S.evalWire x Lcol) ϕ dC dC' mC tC j i := by
  rw [heReduceOptInnerDAG_apply]; dsimp only
  set acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC j
  obtain ⟨hOmLt, hLLt, hAccWf, hCalls, hEv⟩ :=
    innerLoopDAG_meta S prev prevL col Lcol hprev hprevL hcol hLcol ϕ dC dC' mC tC j hj
  have hOmLt' : acc.2.1 < acc.1.gates.length := hOmLt
  have hLLt' : ∀ i, acc.2.2.1 i < acc.1.gates.length := hLLt
  have hEv' : ∀ x : ι → ℝ,
      (acc.1.evalWire x acc.2.1, fun i ↦ acc.1.evalWire x (acc.2.2.1 i)) =
        heReduceOptInnerLoop (fun j i ↦ S.evalWire x (prev j i)) (fun j ↦ S.evalWire x (prevL j))
          (fun i ↦ S.evalWire x (col i)) (S.evalWire x Lcol) ϕ dC dC' mC tC j := hEv
  have hEacc : S.Extends acc.1 :=
    extends_heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC j
  set c1 := acc.1.allocConst 1
  set oneMinus := c1.1.allocSub c1.2 acc.2.1
  have hEc1 : acc.1.Extends c1.1 := extends_allocConst _ _
  have hE1m : acc.1.Extends oneMinus.1 := hEc1.trans (extends_allocSub _ _ _)
  have hE0 : S.Extends oneMinus.1 := hEacc.trans hE1m
  have hStep : ∀ S' (i : Fin n), oneMinus.1.Extends S' →
      S'.Extends (let t := S'.allocMul oneMinus.2 (col i); t.1.allocAdd (acc.2.2.1 i) t.2).1 :=
    fun _ _ _ ↦ (extends_allocMul _ _ _).trans (extends_allocAdd _ _ _)
  have hLt : ∀ S' (i : Fin n), oneMinus.1.Extends S' →
      (let t := S'.allocMul oneMinus.2 (col i); t.1.allocAdd (acc.2.2.1 i) t.2).2 <
        (let t := S'.allocMul oneMinus.2 (col i); t.1.allocAdd (acc.2.2.1 i) t.2).1.gates.length :=
    fun _ _ _ ↦ allocAdd_wire_lt _ _ _
  refine ⟨wire_lt_mapFinDAG _ n _ hStep hLt, fun hS ↦ ?_, hCalls, fun x i ↦ ?_⟩
  · have h1mWf : oneMinus.1.Wf := wf_allocSub (wf_allocConst (hAccWf hS) 1)
      (allocConst_wire_lt _ _) (lt_of_lt_of_le hOmLt' hEc1.length_le)
    refine wf_mapFinDAG h1mWf n _ hStep fun S' k hES hS' ↦ ?_
    have htm := wf_allocMul hS' (lt_of_lt_of_le (allocSub_wire_lt _ _ _) hES.length_le)
      (lt_of_lt_of_le (hcol k) (hE0.trans hES).length_le)
    exact wf_allocAdd htm
      (lt_of_lt_of_le (hLLt' k) (hE1m.trans (hES.trans (extends_allocMul _ _ _))).length_le)
      (allocMul_wire_lt _ _ _)
  · refine evalWire_mapFinDAG oneMinus.1 n _ hStep hLt x _ (fun S' k hES ↦ ?_) i
    have h1mEv : oneMinus.1.evalWire x oneMinus.2 = 1 - acc.1.evalWire x acc.2.1 := by
      dsimp [oneMinus]; rw [allocSub_eq, evalWire_pushGate_self, DagGate.eval_sub,
        evalWire_of_extends hEc1 x hOmLt']
      dsimp [c1]; simp
    have htmEv : (S'.allocMul oneMinus.2 (col k)).1.evalWire x
        (S'.allocMul oneMinus.2 (col k)).2 =
        (1 - acc.1.evalWire x acc.2.1) * S.evalWire x (col k) := by
      rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul,
        evalWire_of_extends hES x (allocSub_wire_lt _ _ _), h1mEv,
        evalWire_of_extends (hE0.trans hES) x (hcol k)]
    rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add, htmEv,
      evalWire_of_extends (hE1m.trans (hES.trans (extends_allocMul _ _ _))) x (hLLt' k),
      heReduceOptInner_apply, ← hEv' x]

private lemma innerDAG_depth_succ {ι : Type*} (S : DagState ℝ ι)
    {n m mC D_L cDepth target s : ℕ} (hn : 2 ≤ n) (hmC : 1 ≤ mC) (hDL : 1 ≤ D_L) (hs : s < m)
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col : Fin n → ℕ) (Lcol : ℕ)
    (hprev : ∀ j i, prev j i < S.gates.length) (hprevL : ∀ j, prevL j < S.gates.length)
    (hcol : ∀ i, col i < S.gates.length) (hLcol : Lcol < S.gates.length)
    (hprevD : ∀ j₀ : Fin m, j₀.val ≤ s → ∀ i, S.wireDepth (prev j₀ i) ≤ target)
    (hprevLD : ∀ j₀ : Fin m, j₀.val ≤ s → S.wireDepth (prevL j₀) ≤ target + D_L)
    (hcolD : ∀ i, S.wireDepth (col i) = cDepth) (hc : cDepth ≤ target)
    (hLcolD : S.wireDepth Lcol = cDepth + D_L)
    (hmax : max (S.wireDepth (prevL ⟨s, hs⟩)) (S.wireDepth Lcol) = target + D_L)
    (ϕ : ℝ) (dC dC' tC : ℕ) :
    let res := heReduceOptInnerDAG S prev prevL col Lcol ϕ dC dC' mC tC (s + 1)
    let D_C := lowCompDepth dC dC' mC tC
    (∀ i, res.1.wireDepth (res.2.1 i) = target + (D_L + D_C + 1)) ∧
      res.1.maxGateDepth = max S.maxGateDepth (target + (D_L + D_C + 1)) := by
  intro res D_C; dsimp only [res]
  have hDC : 2 ≤ D_C := two_le_lowCompDepth dC dC' mC tC
  have hn0 : 0 < n := by omega
  have hcTgt : cDepth ≤ target + D_L + D_C := by omega
  have hAssoc : target + D_L + D_C + 1 = target + (D_L + D_C + 1) := by omega
  rw [heReduceOptInnerDAG_apply, heReduceOptInnerLoopDAG_succ]; dsimp only
  rw [dite_eq_left hs]; dsimp only
  set acc := heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC s
  have hEacc : S.Extends acc.1 :=
    extends_heReduceOptInnerLoopDAG S prev prevL col Lcol ϕ dC dC' mC tC s
  obtain ⟨haccOmLt, haccLLt, _⟩ :=
    innerLoopDAG_meta S prev prevL col Lcol hprev hprevL hcol hLcol ϕ dC dC' mC tC s
      (Nat.le_of_lt hs)
  have haccOmLt' : acc.2.1 < acc.1.gates.length := haccOmLt
  have haccLLt' : ∀ i, acc.2.2.1 i < acc.1.gates.length := haccLLt
  obtain ⟨haccOmD, haccLD, haccMax⟩ :=
    innerLoopDAG_depth S hmC hDL prev prevL col Lcol hprev hprevL hcol hLcol
      (fun i ↦ (hcolD i).le.trans hc) (hLcolD ▸ Nat.add_le_add_right hc D_L)
      ϕ dC dC' tC s (Nat.le_of_lt hs)
      (fun j₀ hj₀ ↦ hprevD j₀ hj₀.le) (fun j₀ hj₀ ↦ hprevLD j₀ hj₀.le)
  have hprevL_acc : prevL ⟨s, hs⟩ < acc.1.gates.length :=
    lt_of_lt_of_le (hprevL ⟨s, hs⟩) hEacc.length_le
  have hLcol_acc : Lcol < acc.1.gates.length := lt_of_lt_of_le hLcol hEacc.length_le
  set ω := acc.1.lowCompApproxDAG n (prevL ⟨s, hs⟩) Lcol ϕ dC dC' mC tC
  set cumΩ := ω.1.allocAdd acc.2.1 ω.2
  have hωD := depth_lowCompApproxDAG acc.1 n hprevL_acc hLcol_acc ϕ dC dC' hmC tC
  rw [wireDepth_of_extends hEacc (hprevL ⟨s, hs⟩), wireDepth_of_extends hEacc hLcol, hmax] at hωD
  have hωLt : ω.2 < ω.1.gates.length :=
    (wf_lt_lowCompApproxDAG acc.1 n hprevL_acc hLcol_acc ϕ dC dC' mC tC).1
  have hEω : acc.1.Extends ω.1 := extends_lowCompApproxDAG _ _ _ _ _ _ _ _ _
  have hEc : ω.1.Extends cumΩ.1 := extends_allocAdd _ _ _
  have hE0 : S.Extends cumΩ.1 := hEacc.trans (hEω.trans hEc)
  have hωMax : ω.1.maxGateDepth ≤ max S.maxGateDepth (target + D_L + D_C + 1) := by
    rw [hωD.2]; exact max_le haccMax (le_max_of_le_right (Nat.le_succ _))
  have hCumOmD : cumΩ.1.wireDepth cumΩ.2 = target + D_L + D_C := by
    dsimp [cumΩ]; rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add,
      wireDepth_of_extends hEω haccOmLt', hωD.1, max_eq_right haccOmD]
  have hCumOmMax : cumΩ.1.maxGateDepth ≤ max S.maxGateDepth (target + D_L + D_C + 1) := by
    dsimp [cumΩ]; rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add,
      wireDepth_of_extends hEω haccOmLt', hωD.1, max_eq_right haccOmD]
    exact max_le (le_max_of_le_right (Nat.le_succ _)) hωMax
  set coordStep : DagState ℝ ι → Fin n → DagState ℝ ι × ℕ :=
    optInnerCoordStep (ι := ι) ω.2 col (prev ⟨s, hs⟩) acc.2.2.1
  have hCoord : ∀ S' (i : Fin n), cumΩ.1.Extends S' →
      S'.Extends (coordStep S' i).1 ∧ (coordStep S' i).2 < (coordStep S' i).1.gates.length ∧
      (coordStep S' i).1.wireDepth (coordStep S' i).2 = target + D_L + D_C + 1 ∧
      (coordStep S' i).1.maxGateDepth = max S'.maxGateDepth (target + D_L + D_C + 1) := by
    intro S' i hES
    have hs0 := optInnerCoordStep_spec hES (lt_of_lt_of_le hωLt hEc.length_le)
      (fun k ↦ lt_of_lt_of_le (hcol k) hE0.length_le)
      (fun k ↦ lt_of_lt_of_le (hprev ⟨s, hs⟩ k) hE0.length_le)
      (fun k ↦ lt_of_lt_of_le (haccLLt' k) (hEω.trans hEc).length_le) i
    rw [wireDepth_of_extends hEc hωLt, hωD.1, wireDepth_of_extends hE0 (hcol i), hcolD i,
      wireDepth_of_extends hE0 (hprev ⟨s, hs⟩ i),
      wireDepth_of_extends (hEω.trans hEc) (haccLLt' i)] at hs0
    have h1 : acc.1.wireDepth (acc.2.2.1 i) ≤ target + D_L + D_C + 1 := haccLD i
    have h2 := hprevD ⟨s, hs⟩ le_rfl i
    have h3 : max cDepth (S.wireDepth (prev ⟨s, hs⟩ i)) + 1 ≤ target + D_L + D_C :=
      (Nat.add_le_add_right (max_le hc h2) 1).trans
        ((Nat.add_le_add_left hDL target).trans (Nat.le_add_right _ _))
    have hdep : max (acc.1.wireDepth (acc.2.2.1 i)) (max (target + D_L + D_C)
        (max cDepth (S.wireDepth (prev ⟨s, hs⟩ i)) + 1) + 1) = target + D_L + D_C + 1 := by
      rw [max_eq_left h3, max_eq_right h1]
    exact ⟨hs0.1, hs0.2.1, hs0.2.2.2.2.1.trans hdep, hs0.2.2.2.2.2.trans (by rw [hdep])⟩
  set cumL := mapFinDAG cumΩ.1 n coordStep
  have hEcL := extends_mapFinDAG cumΩ.1 n coordStep (fun S' i hES ↦ (hCoord S' i hES).1)
  have hCumLD : ∀ i, cumL.1.wireDepth (cumL.2 i) = target + D_L + D_C + 1 := fun i ↦
    wireDepth_mapFinDAG cumΩ.1 n coordStep (fun S' k hES ↦ (hCoord S' k hES).1)
      (fun S' k hES ↦ (hCoord S' k hES).2.1) _ (fun S' k hES ↦ (hCoord S' k hES).2.2.1) i
  have hCumLMax : cumL.1.maxGateDepth ≤ max S.maxGateDepth (target + D_L + D_C + 1) := by
    rw [show cumL.1.maxGateDepth = max cumΩ.1.maxGateDepth
        (Finset.sup (Finset.univ : Finset (Fin n)) fun _ ↦ target + D_L + D_C + 1) from
      maxGateDepth_mapFinDAG cumΩ.1 n coordStep (fun S' k hES ↦ (hCoord S' k hES).1) _
        (fun S' k hES ↦ (hCoord S' k hES).2.2.2)]
    exact max_le hCumOmMax (Finset.sup_le_iff.mpr fun _ _ ↦ le_max_of_le_right le_rfl)
  set c1 := cumL.1.allocConst 1
  set oneMinus := c1.1.allocSub c1.2 cumΩ.2
  have hEc1 : cumL.1.Extends c1.1 := extends_allocConst _ _
  have hE1m : cumL.1.Extends oneMinus.1 := hEc1.trans (extends_allocSub _ _ _)
  have h1mLt : oneMinus.2 < oneMinus.1.gates.length := allocSub_wire_lt _ _ _
  have hCumOmLt : cumΩ.2 < cumL.1.gates.length :=
    lt_of_lt_of_le (allocAdd_wire_lt _ _ _) hEcL.length_le
  have h1mD : oneMinus.1.wireDepth oneMinus.2 = target + D_L + D_C := by
    dsimp [oneMinus]; rw [allocSub_eq, wireDepth_pushGate_self, DagGate.depth_sub,
      wireDepth_of_extends hEc1 hCumOmLt, wireDepth_of_extends hEcL (allocAdd_wire_lt _ _ _),
      hCumOmD]; dsimp [c1]; simp
  have h1mMax : oneMinus.1.maxGateDepth ≤ max S.maxGateDepth (target + D_L + D_C + 1) := by
    dsimp [oneMinus]; rw [allocSub_eq, maxGateDepth_pushGate, DagGate.depth_sub,
      wireDepth_of_extends hEc1 hCumOmLt, wireDepth_of_extends hEcL (allocAdd_wire_lt _ _ _),
      hCumOmD]
    have hc1Max : c1.1.maxGateDepth = cumL.1.maxGateDepth := by dsimp [c1]; simp
    have hc1D : c1.1.wireDepth c1.2 = 0 := by dsimp [c1]; simp
    rw [hc1D, hc1Max, Nat.zero_max]
    exact max_le (le_max_of_le_right (Nat.le_succ _)) hCumLMax
  set finStep : DagState ℝ ι → Fin n → DagState ℝ ι × ℕ := fun S' i ↦
    let term := S'.allocMul oneMinus.2 (col i)
    term.1.allocAdd (cumL.2 i) term.2
  have hFinStep : ∀ S' (i : Fin n), oneMinus.1.Extends S' →
      S'.Extends (finStep S' i).1 ∧ (finStep S' i).2 < (finStep S' i).1.gates.length ∧
      (finStep S' i).1.wireDepth (finStep S' i).2 = target + (D_L + D_C + 1) ∧
      (finStep S' i).1.maxGateDepth = max S'.maxGateDepth (target + (D_L + D_C + 1)) := by
    intro S' i hES
    have hE0' := hEacc.trans (hEω.trans (hEc.trans (hEcL.trans (hE1m.trans hES))))
    have hcolS' : S'.wireDepth (col i) = cDepth :=
      (wireDepth_of_extends hE0' (hcol i)).trans (hcolD i)
    have h1mS' : S'.wireDepth oneMinus.2 = target + D_L + D_C :=
      (wireDepth_of_extends hES h1mLt).trans h1mD
    have htermD : (S'.allocMul oneMinus.2 (col i)).1.wireDepth
        (S'.allocMul oneMinus.2 (col i)).2 = target + D_L + D_C + 1 := by
      rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul, h1mS', hcolS',
        max_eq_left hcTgt]
    have htermMax : (S'.allocMul oneMinus.2 (col i)).1.maxGateDepth =
        max S'.maxGateDepth (target + D_L + D_C + 1) := by
      rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul, h1mS', hcolS',
        max_eq_left hcTgt, max_comm]
    have hcumLi : (S'.allocMul oneMinus.2 (col i)).1.wireDepth (cumL.2 i) =
        target + D_L + D_C + 1 :=
      (wireDepth_of_extends (hE1m.trans (hES.trans (extends_allocMul _ _ _)))
        (wire_lt_mapFinDAG _ n _ (fun T k hT ↦ (hCoord T k hT).1)
          (fun T k hT ↦ (hCoord T k hT).2.1) i)).trans (hCumLD i)
    refine ⟨(extends_allocMul _ _ _).trans (extends_allocAdd _ _ _), allocAdd_wire_lt _ _ _, ?_, ?_⟩
    · dsimp [finStep]; rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add,
        hcumLi, htermD, max_self, hAssoc]
    · dsimp [finStep]; rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add,
        hcumLi, htermD, htermMax, max_self, max_comm, max_assoc, max_self, hAssoc]
  have h1mMax' : oneMinus.1.maxGateDepth ≤ max S.maxGateDepth (target + (D_L + D_C + 1)) := by
    rw [← hAssoc]; exact h1mMax
  have hResExt : S.Extends (mapFinDAG oneMinus.1 n finStep).1 :=
    (hEacc.trans (hEω.trans (hEc.trans (hEcL.trans hE1m)))).trans
      (extends_mapFinDAG oneMinus.1 n finStep fun S' k hES ↦ (hFinStep S' k hES).1)
  have hD : ∀ i,
      (mapFinDAG oneMinus.1 n finStep).1.wireDepth ((mapFinDAG oneMinus.1 n finStep).2 i) =
        target + (D_L + D_C + 1) := fun i ↦
    wireDepth_mapFinDAG oneMinus.1 n finStep (fun S' k hES ↦ (hFinStep S' k hES).1)
      (fun S' k hES ↦ (hFinStep S' k hES).2.1) _ (fun S' k hES ↦ (hFinStep S' k hES).2.2.1) i
  refine ⟨hD, le_antisymm ?_ (max_le (maxGateDepth_mono hResExt)
    ((hD ⟨0, hn0⟩).symm.trans_le ((mapFinDAG oneMinus.1 n finStep).1.wireDepth_le_maxGateDepth _)))⟩
  rw [maxGateDepth_mapFinDAG oneMinus.1 n finStep (fun S' k hES ↦ (hFinStep S' k hES).1) _
    (fun S' k hES ↦ (hFinStep S' k hES).2.2.2)]
  exact max_le h1mMax' (Finset.sup_le_iff.mpr fun _ _ ↦ le_max_of_le_right le_rfl)

end InnerDAG

section ColumnAndMatrixDAG

/-- One outer `k`-iteration step for column `j` in the shared-wire Algorithm 7 DAG,
returning `(S', colWires, LcolWire, lowCalls, lowCompCalls)`. -/
noncomputable def heReduceOptColStepDAG {ι : Type*} {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ)
    (st : DagState ℝ ι × (Fin n → ℕ) × ℕ × ℕ × ℕ) :
    DagState ℝ ι × (Fin n → ℕ) × ℕ × ℕ × ℕ :=
  let inn := heReduceOptInnerDAG st.1 prev prevL st.2.1 st.2.2.1 ϕ dC dC' mC tC j
  let low := inn.1.lowApproxDAG n inn.2.1 dL dL' mL tL
  (low.1, inn.2.1, low.2, st.2.2.2.1 + 1, st.2.2.2.2 + inn.2.2)

/-- Unfolding lemma for `heReduceOptColStepDAG`. -/
theorem heReduceOptColStepDAG_apply {ι : Type*} {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ)
    (st : DagState ℝ ι × (Fin n → ℕ) × ℕ × ℕ × ℕ) :
    heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j st =
      let inn := heReduceOptInnerDAG st.1 prev prevL st.2.1 st.2.2.1 ϕ dC dC' mC tC j
      let low := inn.1.lowApproxDAG n inn.2.1 dL dL' mL tL
      (low.1, inn.2.1, low.2, st.2.2.2.1 + 1, st.2.2.2.2 + inn.2.2) := by rfl

/-- `heReduceOptColStepDAG` extends `st.1`. -/
theorem extends_heReduceOptColStepDAG {ι : Type*} {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ)
    (st : DagState ℝ ι × (Fin n → ℕ) × ℕ × ℕ × ℕ) :
    st.1.Extends (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j st).1 := by
  rw [heReduceOptColStepDAG_apply]
  exact (extends_heReduceOptInnerDAG _ _ _ _ _ _ _ _ _ _ _).trans
    (extends_lowApproxDAG _ _ _ _ _ _ _)

/-- Full `j`-step column reduction loop in the shared-wire Algorithm 7 DAG, starting from column
wires `col0` and cached initial `Low` wire `L0`. -/
noncomputable def heReduceOptColDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col0 : Fin n → ℕ) (L0 : ℕ)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    DagState ℝ ι × (Fin n → ℕ) × ℕ × ℕ × ℕ :=
  Nat.iterate (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j) j
    (S, col0, L0, 0, 0)

/-- Unfolding lemma for `heReduceOptColDAG`. -/
theorem heReduceOptColDAG_apply {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col0 : Fin n → ℕ) (L0 : ℕ)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    heReduceOptColDAG S prev prevL col0 L0 ϕ dL dL' mL tL dC dC' mC tC j =
      Nat.iterate (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j) j
        (S, col0, L0, 0, 0) := by rfl

/-- `heReduceOptColDAG` extends `S`. -/
theorem extends_heReduceOptColDAG {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col0 : Fin n → ℕ) (L0 : ℕ)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC j : ℕ) :
    S.Extends (heReduceOptColDAG S prev prevL col0 L0 ϕ dL dL' mL tL dC dC' mC tC j).1 := by
  rw [heReduceOptColDAG_apply]
  have hiter : ∀ k (st : DagState ℝ ι × (Fin n → ℕ) × ℕ × ℕ × ℕ),
      st.1.Extends (Nat.iterate
        (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j) k st).1 := by
    intro k st; induction k with
    | zero => exact Extends.refl st.1
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (extends_heReduceOptColStepDAG _ _ _ _ _ _ _ _ _ _ _ _ _)
  exact hiter j (S, col0, L0, 0, 0)

private lemma colDAG_meta {ι : Type*} (S : DagState ℝ ι) {n m : ℕ}
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col0 : Fin n → ℕ) (L0 : ℕ)
    (hprev : ∀ r i, prev r i < S.gates.length) (hprevL : ∀ r, prevL r < S.gates.length)
    (hcol0 : ∀ i, col0 i < S.gates.length) (hL0 : L0 < S.gates.length)
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) {j : ℕ} (hj : j ≤ m)
    (hL0Ev : ∀ x : ι → ℝ,
      S.evalWire x L0 = lowApprox (fun i ↦ S.evalWire x (col0 i)) dL dL' mL tL) :
    let res := heReduceOptColDAG S prev prevL col0 L0 ϕ dL dL' mL tL dC dC' mC tC j
    (∀ i, res.2.1 i < res.1.gates.length) ∧ res.2.2.1 < res.1.gates.length ∧
      (S.Wf → res.1.Wf) ∧ res.2.2.2.1 = j ∧ res.2.2.2.2 = j * j ∧
      ∀ x : ι → ℝ,
        (fun i ↦ res.1.evalWire x (res.2.1 i), res.1.evalWire x res.2.2.1) =
          heReduceOptCol (fun r i ↦ S.evalWire x (prev r i)) (fun r ↦ S.evalWire x (prevL r))
            (fun i ↦ S.evalWire x (col0 i)) ϕ dL dL' mL tL dC dC' mC tC j := by
  rw [heReduceOptColDAG_apply]
  suffices h : ∀ k : ℕ,
      let st := Nat.iterate
        (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j) k (S, col0, L0, 0, 0)
      S.Extends st.1 ∧ (∀ i, st.2.1 i < st.1.gates.length) ∧ st.2.2.1 < st.1.gates.length ∧
        (S.Wf → st.1.Wf) ∧ st.2.2.2.1 = k ∧ st.2.2.2.2 = k * j ∧
        ∀ x : ι → ℝ, (fun i ↦ st.1.evalWire x (st.2.1 i), st.1.evalWire x st.2.2.1) =
          Nat.iterate (heReduceOptColStep (fun r i ↦ S.evalWire x (prev r i))
            (fun r ↦ S.evalWire x (prevL r)) ϕ dL dL' mL tL dC dC' mC tC j) k
            (fun i ↦ S.evalWire x (col0 i),
              lowApprox (fun i ↦ S.evalWire x (col0 i)) dL dL' mL tL) by
    obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h j
    exact ⟨h1, h2, h3, h4, h5, fun x ↦
      (h6 x).trans (heReduceOptCol_apply _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
  intro k; induction k with
  | zero =>
    refine ⟨Extends.refl S, hcol0, hL0, fun h ↦ h, rfl, (Nat.zero_mul j).symm, fun x ↦ ?_⟩
    exact Prod.ext rfl (hL0Ev x)
  | succ q ih =>
    obtain ⟨ihE, ihCol, ihL, ihWf, ihLC, ihLCC, ihEv⟩ := ih
    rw [Function.iterate_succ_apply', heReduceOptColStepDAG_apply]; dsimp only
    set st := Nat.iterate
      (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC j) q (S, col0, L0, 0, 0)
    have hInn := innerDAG_meta st.1 prev prevL st.2.1 st.2.2.1
      (fun r i ↦ lt_of_lt_of_le (hprev r i) ihE.length_le)
      (fun r ↦ lt_of_lt_of_le (hprevL r) ihE.length_le) ihCol ihL ϕ dC dC' mC tC hj
    set inn := heReduceOptInnerDAG st.1 prev prevL st.2.1 st.2.2.1 ϕ dC dC' mC tC j
    have hInnLt : ∀ i, inn.2.1 i < inn.1.gates.length := hInn.1
    have hInnWf : st.1.Wf → inn.1.Wf := hInn.2.1
    have hInnCalls : inn.2.2 = j := hInn.2.2.1
    have hInnEv := hInn.2.2.2
    have hEinn : st.1.Extends inn.1 := extends_heReduceOptInnerDAG _ _ _ _ _ _ _ _ _ _ _
    have hElow : inn.1.Extends (inn.1.lowApproxDAG n inn.2.1 dL dL' mL tL).1 :=
      extends_lowApproxDAG _ _ _ _ _ _ _
    have hLowSpec := wf_lt_lowApproxDAG inn.1 n hInnLt dL dL' mL tL
    refine ⟨ihE.trans (hEinn.trans hElow),
      fun i ↦ lt_of_lt_of_le (hInnLt i) hElow.length_le, hLowSpec.1,
      fun hS ↦ hLowSpec.2 (hInnWf (ihWf hS)), by omega,
      by rw [hInnCalls, ihLCC, Nat.succ_mul], fun x ↦ ?_⟩
    rw [Function.iterate_succ_apply', heReduceOptColStep_apply]
    have hColEv : (fun i ↦ (inn.1.lowApproxDAG n inn.2.1 dL dL' mL tL).1.evalWire x
          (inn.2.1 i)) =
        heReduceOptInner (fun r i ↦ S.evalWire x (prev r i)) (fun r ↦ S.evalWire x (prevL r))
          (fun i ↦ st.1.evalWire x (st.2.1 i)) (st.1.evalWire x st.2.2.1) ϕ dC dC' mC tC j := by
      ext i; rw [evalWire_of_extends hElow x (hInnLt i), hInnEv x i]
      congr 1
      · ext r i'; exact evalWire_of_extends ihE x (hprev r i')
      · ext r; exact evalWire_of_extends ihE x (hprevL r)
    have ih1 := congrArg Prod.fst (ihEv x); have ih2 := congrArg Prod.snd (ihEv x)
    dsimp only at ih1 ih2
    have hColEv' : (fun i ↦ (inn.1.lowApproxDAG n inn.2.1 dL dL' mL tL).1.evalWire x
          (inn.2.1 i)) =
        heReduceOptInner (fun r i ↦ S.evalWire x (prev r i)) (fun r ↦ S.evalWire x (prevL r))
          (Nat.iterate (heReduceOptColStep (fun r i ↦ S.evalWire x (prev r i))
            (fun r ↦ S.evalWire x (prevL r)) ϕ dL dL' mL tL dC dC' mC tC j) q
            (fun i ↦ S.evalWire x (col0 i),
              lowApprox (fun i ↦ S.evalWire x (col0 i)) dL dL' mL tL)).1
          (Nat.iterate (heReduceOptColStep (fun r i ↦ S.evalWire x (prev r i))
            (fun r ↦ S.evalWire x (prevL r)) ϕ dL dL' mL tL dC dC' mC tC j) q
            (fun i ↦ S.evalWire x (col0 i),
              lowApprox (fun i ↦ S.evalWire x (col0 i)) dL dL' mL tL)).2
          ϕ dC dC' mC tC j := by
      rw [hColEv, ih1, ih2]
    refine Prod.ext hColEv' ?_
    dsimp only
    rw [evalWire_lowApproxDAG inn.1 n hInnLt]; congr 1; ext i
    rw [← evalWire_of_extends hElow x (hInnLt i)]
    exact congrFun hColEv' i

private lemma tri_succ_dag (s : ℕ) : (s + 1) * s / 2 + (s + 1) = (s + 1) * (s + 2) / 2 := by
  rw [← Nat.add_mul_div_left _ _ (by norm_num)]; congr 1; ring

private lemma colDAG_depth_succ {ι : Type*} (S : DagState ℝ ι)
    {n m mL mC q : ℕ} (hn : 2 ≤ n) (hmL : 1 ≤ mL) (hmC : 1 ≤ mC) (hq : q + 1 < m)
    (prev : Fin m → Fin n → ℕ) (prevL : Fin m → ℕ) (col0 : Fin n → ℕ) (L0 : ℕ)
    (hprev : ∀ r i, prev r i < S.gates.length) (hprevL : ∀ r, prevL r < S.gates.length)
    (hcol0 : ∀ i, col0 i < S.gates.length) (hL0 : L0 < S.gates.length)
    (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ)
    (hprevD : ∀ j₀ : Fin m, j₀.val ≤ q → ∀ i,
      S.wireDepth (prev j₀ i) ≤ ((q + 1) * q / 2) *
        (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1))
    (hprevLD : ∀ j₀ : Fin m, j₀.val ≤ q →
      S.wireDepth (prevL j₀) ≤ ((q + 1) * q / 2) *
        (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) + maxIdxDepth n dL dL' mL tL)
    (hqL : S.wireDepth (prevL ⟨q, by omega⟩) = ((q + 1) * q / 2) *
      (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) + maxIdxDepth n dL dL' mL tL)
    (hcol0D : ∀ i, S.wireDepth (col0 i) = 0)
    (hL0D : S.wireDepth L0 = maxIdxDepth n dL dL' mL tL) :
    let D_L := maxIdxDepth n dL dL' mL tL
    let D_C := lowCompDepth dC dC' mC tC
    let res := heReduceOptColDAG S prev prevL col0 L0 ϕ dL dL' mL tL dC dC' mC tC (q + 1)
    (∀ i, res.1.wireDepth (res.2.1 i) = ((q + 1) * (q + 2) / 2) * (D_L + D_C + 1)) ∧
      res.1.wireDepth res.2.2.1 = ((q + 1) * (q + 2) / 2) * (D_L + D_C + 1) + D_L ∧
      res.1.maxGateDepth =
        max S.maxGateDepth (((q + 1) * (q + 2) / 2) * (D_L + D_C + 1) + D_L) := by
  intro D_L D_C
  have hDL : 1 ≤ D_L := one_le_maxIdxDepth hn dL dL' mL tL
  set target₀ := ((q + 1) * q / 2) * (D_L + D_C + 1)
  have hiter : ∀ k : ℕ,
      let cur := Nat.iterate (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC (q + 1))
        (k + 1) (S, col0, L0, 0, 0)
      S.Extends cur.1 ∧ (∀ i, cur.2.1 i < cur.1.gates.length) ∧ cur.2.2.1 < cur.1.gates.length ∧
        (∀ i, cur.1.wireDepth (cur.2.1 i) = ((q + 1) * q / 2 + (k + 1)) * (D_L + D_C + 1)) ∧
        cur.1.wireDepth cur.2.2.1 = ((q + 1) * q / 2 + (k + 1)) * (D_L + D_C + 1) + D_L ∧
        cur.1.maxGateDepth =
          max S.maxGateDepth (((q + 1) * q / 2 + (k + 1)) * (D_L + D_C + 1) + D_L) := by
    intro k; induction k with
    | zero =>
      rw [Function.iterate_one, heReduceOptColStepDAG_apply]; dsimp only
      have hmax0 : max (S.wireDepth (prevL ⟨q, by omega⟩)) (S.wireDepth L0) = target₀ + D_L := by
        dsimp only [target₀, D_L, D_C]; rw [hqL, hL0D]; exact max_eq_left (Nat.le_add_left _ _)
      have hInn := innerDAG_depth_succ S hn hmC hDL (by omega : q < m) prev prevL col0 L0
        hprev hprevL hcol0 hL0 hprevD hprevLD hcol0D (Nat.zero_le target₀)
        (by rw [Nat.zero_add]; exact hL0D) hmax0 ϕ dC dC' tC
      have hInnMeta := innerDAG_meta S prev prevL col0 L0 hprev hprevL hcol0 hL0 ϕ dC dC' mC tC
        (by omega : q + 1 ≤ m)
      set inn := heReduceOptInnerDAG S prev prevL col0 L0 ϕ dC dC' mC tC (q + 1)
      have hInnLt : ∀ i, inn.2.1 i < inn.1.gates.length := hInnMeta.1
      have hInn1 : ∀ i, inn.1.wireDepth (inn.2.1 i) = target₀ + (D_L + D_C + 1) := hInn.1
      have hInn2 : inn.1.maxGateDepth = max S.maxGateDepth (target₀ + (D_L + D_C + 1)) := hInn.2
      have hElow : inn.1.Extends (inn.1.lowApproxDAG n inn.2.1 dL dL' mL tL).1 :=
        extends_lowApproxDAG _ _ _ _ _ _ _
      have hLowLt := wf_lt_lowApproxDAG inn.1 n hInnLt dL dL' mL tL
      have hLowD := depth_lowApproxDAG inn.1 hn hInnLt dL dL' hmL tL
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hsup : Finset.sup Finset.univ (fun j ↦ inn.1.wireDepth (inn.2.1 j)) =
          target₀ + (D_L + D_C + 1) := by
        rw [show (fun j ↦ inn.1.wireDepth (inn.2.1 j)) = fun _ ↦ target₀ + (D_L + D_C + 1) from
          funext hInn1, Finset.sup_const hne]
      rw [hsup] at hLowD
      have hcEq : target₀ + (D_L + D_C + 1) = ((q + 1) * q / 2 + (0 + 1)) * (D_L + D_C + 1) := by
        dsimp [target₀]; ring
      refine ⟨(extends_heReduceOptInnerDAG _ _ _ _ _ _ _ _ _ _ _).trans hElow,
        fun i ↦ lt_of_lt_of_le (hInnLt i) hElow.length_le, hLowLt.1,
        fun i ↦ (wireDepth_of_extends hElow (hInnLt i)).trans ((hInn1 i).trans hcEq),
        hLowD.1.trans (congrArg (· + D_L) hcEq), ?_⟩
      rw [hLowD.2, hInn2, hcEq]; omega
    | succ p ihp =>
      obtain ⟨ihE, ihCol, ihL, ihD, ihLD, ihMax⟩ := ihp
      rw [Function.iterate_succ_apply', heReduceOptColStepDAG_apply]; dsimp only
      set prevCur := Nat.iterate
        (heReduceOptColStepDAG prev prevL ϕ dL dL' mL tL dC dC' mC tC (q + 1)) (p + 1)
        (S, col0, L0, 0, 0)
      set cD := ((q + 1) * q / 2 + (p + 1)) * (D_L + D_C + 1)
      have htarget_le : target₀ ≤ cD := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have htarget_le' : ((q + 1) * q / 2) *
          (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) ≤ cD := htarget_le
      have hprev' : ∀ j₀ : Fin m, j₀.val ≤ q → ∀ i, prevCur.1.wireDepth (prev j₀ i) ≤ cD :=
        fun j₀ hj₀ i ↦ (wireDepth_of_extends ihE (hprev j₀ i)).trans_le
          ((hprevD j₀ hj₀ i).trans htarget_le')
      have hprevL' : ∀ j₀ : Fin m, j₀.val ≤ q → prevCur.1.wireDepth (prevL j₀) ≤ cD + D_L :=
        fun j₀ hj₀ ↦ (wireDepth_of_extends ihE (hprevL j₀)).trans_le
          ((hprevLD j₀ hj₀).trans (Nat.add_le_add_right htarget_le' _))
      have hmax' : max (prevCur.1.wireDepth (prevL ⟨q, by omega⟩))
          (prevCur.1.wireDepth prevCur.2.2.1) = cD + D_L := by
        rw [wireDepth_of_extends ihE (hprevL ⟨q, by omega⟩), hqL, ihLD]
        dsimp only [D_L, D_C] at htarget_le' ⊢
        exact max_eq_right (Nat.add_le_add_right htarget_le' _)
      have hInn := innerDAG_depth_succ prevCur.1 hn hmC hDL (by omega : q < m) prev prevL
        prevCur.2.1 prevCur.2.2.1
        (fun r i ↦ lt_of_lt_of_le (hprev r i) ihE.length_le)
        (fun r ↦ lt_of_lt_of_le (hprevL r) ihE.length_le) ihCol ihL
        hprev' hprevL' ihD le_rfl ihLD hmax' ϕ dC dC' tC
      have hInnMeta := innerDAG_meta prevCur.1 prev prevL prevCur.2.1 prevCur.2.2.1
        (fun r i ↦ lt_of_lt_of_le (hprev r i) ihE.length_le)
        (fun r ↦ lt_of_lt_of_le (hprevL r) ihE.length_le) ihCol ihL ϕ dC dC' mC tC
        (by omega : q + 1 ≤ m)
      set inn := heReduceOptInnerDAG prevCur.1 prev prevL prevCur.2.1 prevCur.2.2.1
        ϕ dC dC' mC tC (q + 1)
      have hInnLt : ∀ i, inn.2.1 i < inn.1.gates.length := hInnMeta.1
      have hInn1 : ∀ i, inn.1.wireDepth (inn.2.1 i) = cD + (D_L + D_C + 1) := hInn.1
      have hInn2 : inn.1.maxGateDepth = max prevCur.1.maxGateDepth (cD + (D_L + D_C + 1)) :=
        hInn.2
      have hElow : inn.1.Extends (inn.1.lowApproxDAG n inn.2.1 dL dL' mL tL).1 :=
        extends_lowApproxDAG _ _ _ _ _ _ _
      have hLowLt := wf_lt_lowApproxDAG inn.1 n hInnLt dL dL' mL tL
      have hLowD := depth_lowApproxDAG inn.1 hn hInnLt dL dL' hmL tL
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hsup : Finset.sup Finset.univ (fun j ↦ inn.1.wireDepth (inn.2.1 j)) =
          cD + (D_L + D_C + 1) := by
        rw [show (fun j ↦ inn.1.wireDepth (inn.2.1 j)) = fun _ ↦ cD + (D_L + D_C + 1) from
          funext hInn1, Finset.sup_const hne]
      rw [hsup] at hLowD
      have hcEq : cD + (D_L + D_C + 1) = ((q + 1) * q / 2 + (p + 1 + 1)) * (D_L + D_C + 1) := by
        dsimp [cD]; ring
      refine ⟨ihE.trans ((extends_heReduceOptInnerDAG _ _ _ _ _ _ _ _ _ _ _).trans hElow),
        fun i ↦ lt_of_lt_of_le (hInnLt i) hElow.length_le, hLowLt.1,
        fun i ↦ (wireDepth_of_extends hElow (hInnLt i)).trans ((hInn1 i).trans hcEq),
        hLowD.1.trans (congrArg (· + D_L) hcEq), ?_⟩
      rw [hLowD.2, hInn2, ihMax, hcEq]
      have hle : ((q + 1) * q / 2 + (p + 1)) * (D_L + D_C + 1) + D_L ≤
          ((q + 1) * q / 2 + (p + 1 + 1)) * (D_L + D_C + 1) + D_L :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) D_L
      omega
  rw [heReduceOptColDAG_apply]
  obtain ⟨_, _, _, hd, hld, hmax⟩ := hiter q
  rw [tri_succ_dag q] at hd hld hmax
  exact ⟨hd, hld, hmax⟩

private noncomputable def initColsAux (n m : ℕ) :
    ℕ → DagState ℝ (Fin n × Fin m) × (Fin m → Fin n → ℕ)
  | 0 => (DagState.empty ℝ (Fin n × Fin m), fun _ _ ↦ 0)
  | s + 1 =>
    let st := initColsAux n m s
    if hs : s < m then
      let col := mapFinDAG st.1 n fun S' i ↦ S'.allocInput (i, ⟨s, hs⟩)
      (col.1, fun j ↦ if j = ⟨s, hs⟩ then col.2 else st.2 j)
    else st

private lemma initColsAux_spec (n m : ℕ) :
    ∀ s ≤ m, let st := initColsAux n m s
      st.1.Wf ∧
      (∀ j : Fin m, j.val < s → ∀ i : Fin n,
        st.2 j i < st.1.gates.length ∧
        (∀ x, st.1.evalWire x (st.2 j i) = x (i, j)) ∧
        st.1.wireDepth (st.2 j i) = 0) ∧
      st.1.maxGateDepth = 0 ∧ st.1.dagMulCount = 0 ∧
      st.1.dagSmulCount = 0 ∧ st.1.dagAddCount = 0 := by
  intro s hs; induction s with
  | zero =>
    rw [initColsAux]
    exact ⟨wf_empty, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      maxGateDepth_empty, dagMulCount_empty, dagSmulCount_empty, dagAddCount_empty⟩
  | succ r ih =>
    obtain ⟨ihWf, ihCol, ihMax, ihM, ihS, ihA⟩ := ih (Nat.le_of_succ_le hs)
    have hr : r < m := hs
    rw [initColsAux]; dsimp only; rw [dite_eq_left hr]; dsimp only
    set prev := initColsAux n m r
    have hExt : ∀ S' (i : Fin n),
        prev.1.Extends S' → S'.Extends (S'.allocInput (i, ⟨r, hr⟩)).1 :=
      fun _ _ _ ↦ extends_allocInput _ _
    have hLt : ∀ S' (i : Fin n), prev.1.Extends S' →
        (S'.allocInput (i, ⟨r, hr⟩)).2 < (S'.allocInput (i, ⟨r, hr⟩)).1.gates.length :=
      fun _ _ _ ↦ allocInput_wire_lt _ _
    set col := mapFinDAG prev.1 n fun S' i ↦ S'.allocInput (i, ⟨r, hr⟩)
    have hEcol : prev.1.Extends col.1 := extends_mapFinDAG prev.1 n _ hExt
    have hC := counts_mapFinDAG prev.1 n _ hExt 0 0 0
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    change col.1.dagMulCount ≤ prev.1.dagMulCount + n * 0 ∧
      col.1.dagSmulCount = prev.1.dagSmulCount + n * 0 ∧
      col.1.dagAddCount = prev.1.dagAddCount + n * 0 at hC
    have hMax : col.1.maxGateDepth = 0 := by
      rw [maxGateDepth_mapFinDAG prev.1 n _ hExt (fun _ ↦ 0)
        (fun S' _ _ ↦ by simp), ihMax]
      cases n with
      | zero => simp
      | succ _ => simp
    refine ⟨wf_mapFinDAG ihWf n _ hExt fun _ _ _ hS' ↦ wf_allocInput hS' _, fun j hj i ↦ ?_,
        hMax, by omega, by omega, by omega⟩
    by_cases hjr : j = ⟨r, hr⟩
    · subst hjr; simp only [↓reduceIte]
      exact ⟨wire_lt_mapFinDAG _ n _ hExt hLt i,
        fun x ↦ evalWire_mapFinDAG _ n _ hExt hLt x (fun k ↦ x (k, ⟨r, hr⟩))
          (fun _ _ _ ↦ by simp) i,
        wireDepth_mapFinDAG _ n _ hExt hLt (fun _ ↦ 0) (fun _ _ _ ↦ by simp) i⟩
    · have hjlt : j.val < r := by have hne : j.val ≠ r := fun h ↦ hjr (Fin.ext h); omega
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
      have hPrev := ihCol j hjlt i
      exact ⟨lt_of_lt_of_le hPrev.1 hEcol.length_le,
        fun x ↦ (evalWire_of_extends hEcol x hPrev.1).trans (hPrev.2.1 x),
        (wireDepth_of_extends hEcol hPrev.1).trans hPrev.2.2⟩

private noncomputable def initLowsAux {ι : Type*} (n m dL dL' mL tL : ℕ)
    (cols : Fin m → Fin n → ℕ) (S : DagState ℝ ι) :
    ℕ → DagState ℝ ι × (Fin m → ℕ) × ℕ
  | 0 => (S, fun _ ↦ 0, 0)
  | s + 1 =>
    let st := initLowsAux n m dL dL' mL tL cols S s
    if hs : s < m then
      let low := st.1.lowApproxDAG n (cols ⟨s, hs⟩) dL dL' mL tL
      (low.1, fun j ↦ if j = ⟨s, hs⟩ then low.2 else st.2.1 j, st.2.2 + 1)
    else st

private lemma extends_initLowsAux {ι : Type*} (n m dL dL' mL tL : ℕ)
    (cols : Fin m → Fin n → ℕ) (S : DagState ℝ ι) :
    ∀ s, S.Extends (initLowsAux n m dL dL' mL tL cols S s).1
  | 0 => Extends.refl S
  | r + 1 => by
    rw [initLowsAux]; dsimp only; split_ifs
    · exact (extends_initLowsAux n m dL dL' mL tL cols S r).trans
        (extends_lowApproxDAG _ _ _ _ _ _ _)
    · exact extends_initLowsAux n m dL dL' mL tL cols S r

private lemma initLowsAux_spec {ι : Type*} (n m dL dL' mL tL : ℕ)
    (cols : Fin m → Fin n → ℕ) (S : DagState ℝ ι)
    (hcols : ∀ j i, cols j i < S.gates.length)
    (hcolsD : ∀ j i, S.wireDepth (cols j i) = 0) (hSMax : S.maxGateDepth = 0) :
    ∀ s ≤ m, let res := initLowsAux n m dL dL' mL tL cols S s
      (S.Wf → res.1.Wf) ∧ res.2.2 = s ∧
      (∀ j : Fin m, j.val < s → res.2.1 j < res.1.gates.length ∧
        (∀ x, res.1.evalWire x (res.2.1 j) =
          lowApprox (fun i ↦ S.evalWire x (cols j i)) dL dL' mL tL) ∧
        (2 ≤ n → 1 ≤ mL → res.1.wireDepth (res.2.1 j) = maxIdxDepth n dL dL' mL tL)) ∧
      (2 ≤ n → 1 ≤ mL → 1 ≤ s → res.1.maxGateDepth = maxIdxDepth n dL dL' mL tL) ∧
      (n ≤ 1 → res.1.maxGateDepth = 0) ∧
      (1 ≤ n → 1 ≤ mL →
        res.1.dagMulCount ≤ S.dagMulCount + s * (2 * dL' + (n - 1) +
          tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) ∧
        res.1.dagSmulCount ≤ S.dagSmulCount + s * (3 * n) ∧
        res.1.dagAddCount ≤ S.dagAddCount + s * (5 * n - 1 + dL' + tL * (2 * n + dL))) ∧
      S.dagOpCount + s * (4 * n) ≤ res.1.dagOpCount := by
  intro s hs; induction s with
  | zero =>
    rw [initLowsAux]
    refine ⟨fun h ↦ h, rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ _ h0 ↦ absurd h0 (by omega), fun _ ↦ hSMax,
      fun _ _ ↦ ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
      by simp⟩
  | succ r ih =>
    obtain ⟨ihWf, ihC, ihL, ihMax, ihMax1, ihCts, ihGe⟩ := ih (Nat.le_of_succ_le hs)
    have hr : r < m := hs
    rw [initLowsAux]; dsimp only; rw [dite_eq_left hr]; dsimp only
    set st := initLowsAux n m dL dL' mL tL cols S r
    have hEst : S.Extends st.1 := extends_initLowsAux n m dL dL' mL tL cols S r
    have hcols_st : ∀ i, cols ⟨r, hr⟩ i < st.1.gates.length := fun i ↦
      lt_of_lt_of_le (hcols ⟨r, hr⟩ i) hEst.length_le
    have hLowWf := wf_lt_lowApproxDAG st.1 n hcols_st dL dL' mL tL
    have hElow : st.1.Extends (st.1.lowApproxDAG n (cols ⟨r, hr⟩) dL dL' mL tL).1 :=
      extends_lowApproxDAG _ _ _ _ _ _ _
    have hLowGe := opCount_lowApproxDAG_ge st.1 n hcols_st dL dL' mL tL
    refine ⟨fun hS ↦ hLowWf.2 (ihWf hS), by omega, fun j hj ↦ ?_, fun hn hm _ ↦ ?_,
        fun hn ↦ ?_, fun hn hm ↦ ?_, by rw [Nat.succ_mul]; omega⟩
    · by_cases hjr : j = ⟨r, hr⟩
      · subst hjr; simp only [↓reduceIte]
        refine ⟨hLowWf.1, fun x ↦ ?_, fun hn hm ↦ ?_⟩
        · rw [evalWire_lowApproxDAG st.1 n hcols_st]
          congr 1; ext i; exact evalWire_of_extends hEst x (hcols ⟨r, hr⟩ i)
        · have hD := depth_lowApproxDAG st.1 hn hcols_st dL dL' hm tL
          have hsup : Finset.sup (Finset.univ : Finset (Fin n))
              (fun i ↦ st.1.wireDepth (cols ⟨r, hr⟩ i)) = 0 :=
            Nat.eq_zero_of_le_zero (Finset.sup_le_iff.mpr fun i _ ↦ by
              rw [wireDepth_of_extends hEst (hcols ⟨r, hr⟩ i), hcolsD ⟨r, hr⟩ i])
          rw [hD.1, hsup, Nat.zero_add]
      · have hjlt : j.val < r := by have hne : j.val ≠ r := fun h ↦ hjr (Fin.ext h); omega
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
        have hp := ihL j hjlt
        exact ⟨lt_of_lt_of_le hp.1 hElow.length_le,
          fun x ↦ (evalWire_of_extends hElow x hp.1).trans (hp.2.1 x),
          fun hn hm ↦ (wireDepth_of_extends hElow hp.1).trans (hp.2.2 hn hm)⟩
    · have hD := depth_lowApproxDAG st.1 hn hcols_st dL dL' hm tL
      have hsup : Finset.sup (Finset.univ : Finset (Fin n))
          (fun i ↦ st.1.wireDepth (cols ⟨r, hr⟩ i)) = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le_iff.mpr fun i _ ↦ by
          rw [wireDepth_of_extends hEst (hcols ⟨r, hr⟩ i), hcolsD ⟨r, hr⟩ i])
      rw [hD.2, hsup, Nat.zero_add]
      cases r with
      | zero => dsimp only [st]; rw [initLowsAux]; dsimp only; rw [hSMax, Nat.zero_max]
      | succ r' => rw [ihMax hn hm (Nat.succ_pos r'), max_self]
    · have hD := depth_lowApproxDAG_le_one st.1 hn hcols_st dL dL' mL tL
      exact hD.2.trans (ihMax1 hn)
    · obtain ⟨i1, i2, i3⟩ := ihCts hn hm
      have hC := counts_lowApproxDAG st.1 hn hcols_st dL dL' hm tL
      refine ⟨?_, ?_, ?_⟩ <;> · rw [Nat.succ_mul]; omega

/-- Initial stage of the shared-wire Algorithm 7 DAG, allocating `n * m` input wires and `m`
initial `Low` calls `L_0, ..., L_{m-1}`. Returns `(S, cols, lows, lowCalls)`. -/
noncomputable def heReduceOptInitDAG (n m dL dL' mL tL : ℕ) :
    DagState ℝ (Fin n × Fin m) × (Fin m → Fin n → ℕ) × (Fin m → ℕ) × ℕ :=
  let c := initColsAux n m m
  let l := initLowsAux n m dL dL' mL tL c.2 c.1 m
  (l.1, c.2, l.2.1, l.2.2)

/-- Complete invariant for `heReduceOptInitDAG`: well-formedness, plaintext evaluation, exact wire
and gate depths, `lowCalls = m`, and gate-count bounds. -/
theorem heReduceOptInitDAG_spec (n m dL dL' mL tL : ℕ) :
    let res := heReduceOptInitDAG n m dL dL' mL tL
    res.1.Wf ∧ (∀ j i, res.2.1 j i < res.1.gates.length) ∧
      (∀ j, res.2.2.1 j < res.1.gates.length) ∧ res.2.2.2 = m ∧
      (∀ x j i, res.1.evalWire x (res.2.1 j i) = x (i, j)) ∧
      (∀ x j, res.1.evalWire x (res.2.2.1 j) =
        lowApprox (fun i ↦ x (i, j)) dL dL' mL tL) ∧
      (∀ j i, res.1.wireDepth (res.2.1 j i) = 0) ∧
      (2 ≤ n → 1 ≤ mL → ∀ j, res.1.wireDepth (res.2.2.1 j) = maxIdxDepth n dL dL' mL tL) ∧
      (2 ≤ n → 1 ≤ mL → 1 ≤ m → res.1.maxGateDepth = maxIdxDepth n dL dL' mL tL) ∧
      (n ≤ 1 → res.1.maxGateDepth = 0) ∧
      (1 ≤ n → 1 ≤ mL →
        res.1.dagMulCount ≤ m * (2 * dL' + (n - 1) +
          tL * (2 * n * Nat.log 2 mL + 2 * dL + (n - 1))) ∧
        res.1.dagSmulCount ≤ m * (3 * n) ∧
        res.1.dagAddCount ≤ m * (5 * n - 1 + dL' + tL * (2 * n + dL))) ∧
      m * (4 * n) ≤ res.1.dagOpCount := by
  dsimp only [heReduceOptInitDAG]
  obtain ⟨hcWf, hcSpec, hcMax, hcM, hcS, hcA⟩ := initColsAux_spec n m m le_rfl
  set c := initColsAux n m m
  have hEL : c.1.Extends (initLowsAux n m dL dL' mL tL c.2 c.1 m).1 :=
    extends_initLowsAux n m dL dL' mL tL c.2 c.1 m
  obtain ⟨hlWf, hlC, hlSpec, hlMax, hlMax1, hlCts, hlGe⟩ :=
    initLowsAux_spec n m dL dL' mL tL c.2 c.1 (fun j i ↦ (hcSpec j j.isLt i).1)
      (fun j i ↦ (hcSpec j j.isLt i).2.2) hcMax m le_rfl
  have hcOp0 : c.1.dagOpCount = 0 := by rw [dagOpCount_def]; omega
  rw [hcOp0, Nat.zero_add] at hlGe
  refine ⟨hlWf hcWf, fun j i ↦ lt_of_lt_of_le (hcSpec j j.isLt i).1 hEL.length_le,
    fun j ↦ (hlSpec j j.isLt).1, hlC,
    fun x j i ↦ (evalWire_of_extends hEL x (hcSpec j j.isLt i).1).trans
      ((hcSpec j j.isLt i).2.1 x),
    fun x j ↦ (hlSpec j j.isLt).2.1 x |>.trans (by
      congr 1; ext i; exact (hcSpec j j.isLt i).2.1 x),
    fun j i ↦ (wireDepth_of_extends hEL (hcSpec j j.isLt i).1).trans (hcSpec j j.isLt i).2.2,
    fun hn hm j ↦ (hlSpec j j.isLt).2.2 hn hm, hlMax, hlMax1, fun hn hm ↦ ?_, hlGe⟩
  obtain ⟨m1, s1, a1⟩ := hlCts hn hm
  rw [hcM, Nat.zero_add] at m1
  rw [hcS, Nat.zero_add] at s1
  rw [hcA, Nat.zero_add] at a1
  exact ⟨m1, s1, a1⟩

/-- Prefix state `(S, cols, lows, lowCalls, lowCompCalls)` of the shared-wire Algorithm 7 DAG
after processing columns `0 .. s - 1`. -/
noncomputable def heReduceOptAuxDAG (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    ℕ → DagState ℝ (Fin n × Fin m) × (Fin m → Fin n → ℕ) × (Fin m → ℕ) × ℕ × ℕ
  | 0 =>
    let init := heReduceOptInitDAG n m dL dL' mL tL
    (init.1, init.2.1, init.2.2.1, init.2.2.2, 0)
  | s + 1 =>
    let st := heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC s
    if hs : s < m then
      let res := heReduceOptColDAG st.1 st.2.1 st.2.2.1 (st.2.1 ⟨s, hs⟩) (st.2.2.1 ⟨s, hs⟩)
        ϕ dL dL' mL tL dC dC' mC tC s
      (res.1,
        fun j ↦ if j = ⟨s, hs⟩ then res.2.1 else st.2.1 j,
        fun j ↦ if j = ⟨s, hs⟩ then res.2.2.1 else st.2.2.1 j,
        st.2.2.2.1 + res.2.2.2.1, st.2.2.2.2 + res.2.2.2.2)
    else st

/-- Base case `s = 0` of `heReduceOptAuxDAG`. -/
theorem heReduceOptAuxDAG_zero (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC 0 =
      let init := heReduceOptInitDAG n m dL dL' mL tL
      (init.1, init.2.1, init.2.2.1, init.2.2.2, 0) := by rfl

/-- Successor step of `heReduceOptAuxDAG`. -/
theorem heReduceOptAuxDAG_succ (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC s : ℕ) :
    heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC (s + 1) =
      let st := heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC s
      if hs : s < m then
        let res := heReduceOptColDAG st.1 st.2.1 st.2.2.1 (st.2.1 ⟨s, hs⟩) (st.2.2.1 ⟨s, hs⟩)
          ϕ dL dL' mL tL dC dC' mC tC s
        (res.1,
          fun j ↦ if j = ⟨s, hs⟩ then res.2.1 else st.2.1 j,
          fun j ↦ if j = ⟨s, hs⟩ then res.2.2.1 else st.2.2.1 j,
          st.2.2.2.1 + res.2.2.2.1, st.2.2.2.2 + res.2.2.2.2)
      else st := by rfl

private lemma tri_call_succ (r : ℕ) : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
  cases r with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]; rw [← Nat.add_mul_div_left _ _ (by norm_num)]; congr 1; ring

private lemma sq_sum_call_succ (r : ℕ) :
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

private lemma auxDAG_meta (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    ∀ s ≤ m, let st := heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC s
      (∀ j i, st.2.1 j i < st.1.gates.length) ∧ (∀ j, st.2.2.1 j < st.1.gates.length) ∧
      st.1.Wf ∧ st.2.2.2.1 = m + s * (s - 1) / 2 ∧
      st.2.2.2.2 = s * (s - 1) * (2 * s - 1) / 6 ∧
      (∀ x : Fin n × Fin m → ℝ, ∀ j : Fin m, s ≤ j.val →
        (∀ i, st.1.evalWire x (st.2.1 j i) = x (i, j)) ∧
        st.1.evalWire x (st.2.2.1 j) = lowApprox (fun i ↦ x (i, j)) dL dL' mL tL) ∧
      ∀ B : Matrix (Fin n) (Fin m) (ZMod 2),
        (fun j i ↦ st.1.evalWire (fun q ↦ ((B q.1 q.2).val : ℝ)) (st.2.1 j i),
          fun j ↦ st.1.evalWire (fun q ↦ ((B q.1 q.2).val : ℝ)) (st.2.2.1 j)) =
          heReduceOptimizedAux B ϕ dL dL' mL tL dC dC' mC tC s := by
  intro s hs; induction s with
  | zero =>
    have hInit := heReduceOptInitDAG_spec n m dL dL' mL tL
    rw [heReduceOptAuxDAG_zero]; dsimp only
    refine ⟨hInit.2.1, hInit.2.2.1, hInit.1, by simp [hInit.2.2.2], rfl,
      fun x j _ ↦ ⟨hInit.2.2.2.2.1 x j, hInit.2.2.2.2.2.1 x j⟩, fun B ↦ ?_⟩
    rw [heReduceOptimizedAux_zero]
    exact Prod.ext (funext fun j ↦ funext fun i ↦ hInit.2.2.2.2.1 _ j i)
      (funext fun j ↦ hInit.2.2.2.2.2.1 _ j)
  | succ r ih =>
    obtain ⟨ihCol, ihL, ihWf, ihLC, ihLCC, ihTail, ihEv⟩ := ih (Nat.le_of_succ_le hs)
    have hr : r < m := hs
    rw [heReduceOptAuxDAG_succ]; dsimp only; rw [dite_eq_left hr]; dsimp only
    set st := heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC r
    have hL0Ev : ∀ x : Fin n × Fin m → ℝ, st.1.evalWire x (st.2.2.1 ⟨r, hr⟩) =
        lowApprox (fun i ↦ st.1.evalWire x (st.2.1 ⟨r, hr⟩ i)) dL dL' mL tL := fun x ↦ by
      have ht := ihTail x ⟨r, hr⟩ le_rfl
      rw [ht.2]; congr 1; ext i; exact (ht.1 i).symm
    have hColMeta := colDAG_meta st.1 st.2.1 st.2.2.1 (st.2.1 ⟨r, hr⟩) (st.2.2.1 ⟨r, hr⟩)
      ihCol ihL (ihCol ⟨r, hr⟩) (ihL ⟨r, hr⟩) ϕ dL dL' mL tL dC dC' mC tC (Nat.le_of_lt hr) hL0Ev
    set res := heReduceOptColDAG st.1 st.2.1 st.2.2.1 (st.2.1 ⟨r, hr⟩) (st.2.2.1 ⟨r, hr⟩)
      ϕ dL dL' mL tL dC dC' mC tC r
    have hEres : st.1.Extends res.1 := extends_heReduceOptColDAG st.1 st.2.1 st.2.2.1
      (st.2.1 ⟨r, hr⟩) (st.2.2.1 ⟨r, hr⟩) ϕ dL dL' mL tL dC dC' mC tC r
    refine ⟨fun j i ↦ ?_, fun j ↦ ?_, hColMeta.2.2.1 ihWf,
      by rw [hColMeta.2.2.2.1, ihLC, Nat.add_assoc, tri_call_succ r, Nat.add_sub_cancel],
      by rw [hColMeta.2.2.2.2.1, ihLCC, sq_sum_call_succ r, Nat.add_sub_cancel],
      fun x j hj ↦ ?_, fun B ↦ ?_⟩
    · split_ifs
      · exact hColMeta.1 i
      · exact lt_of_lt_of_le (ihCol j i) hEres.length_le
    · split_ifs
      · exact hColMeta.2.1
      · exact lt_of_lt_of_le (ihL j) hEres.length_le
    · have hne : j ≠ ⟨r, hr⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      have ht := ihTail x j (Nat.le_of_succ_le hj)
      simp only [hne, ↓reduceIte]
      exact ⟨fun i ↦ (evalWire_of_extends hEres x (ihCol j i)).trans (ht.1 i),
        (evalWire_of_extends hEres x (ihL j)).trans ht.2⟩
    · rw [heReduceOptimizedAux_succ]; dsimp only; rw [dite_eq_left hr]
      have ih1 := congrArg Prod.fst (ihEv B); have ih2 := congrArg Prod.snd (ihEv B)
      dsimp only at ih1 ih2
      have hCE := hColMeta.2.2.2.2.2 (fun q ↦ ((B q.1 q.2).val : ℝ))
      rw [ih1, ih2, congrFun ih1 ⟨r, hr⟩] at hCE
      refine Prod.ext (funext fun j ↦ funext fun i ↦ ?_) (funext fun j ↦ ?_) <;>
        · dsimp only; by_cases hjr : j = ⟨r, hr⟩
          · subst hjr; simp only [↓reduceIte]
            first | exact congrFun (congrArg Prod.fst hCE) i | exact congrArg Prod.snd hCE
          · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
            first
            | exact (evalWire_of_extends hEres _ (ihCol j i)).trans
                (congrFun (congrFun ih1 j) i)
            | exact (evalWire_of_extends hEres _ (ihL j)).trans (congrFun ih2 j)

/-- Full shared-wire Algorithm 7 DAG returning `(S, colWires, lowWires, lowCalls, lowCompCalls)`.
-/
noncomputable def heReduceOptDAG (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    DagState ℝ (Fin n × Fin m) × (Fin m → Fin n → ℕ) × (Fin m → ℕ) × ℕ × ℕ :=
  heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC m

/-- Definitional unfolding of `heReduceOptDAG`. -/
theorem heReduceOptDAG_def (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC =
      heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC m := by rfl

/-- Well-formedness and wire validity for `heReduceOptDAG`. -/
theorem wf_lt_heReduceOptDAG (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    let res := heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC
    (∀ j i, res.2.1 j i < res.1.gates.length) ∧
      (∀ j, res.2.2.1 j < res.1.gates.length) ∧ res.1.Wf := by
  have h := auxDAG_meta n m ϕ dL dL' mL tL dC dC' mC tC m le_rfl
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Single-entry bundled well-formed `ArithDAG ℝ (Fin n × Fin m)` evaluating entry `p` of
Algorithm 7 (`HE-Reduce-Optimized`) with shared wire structure. -/
noncomputable def heReduceOptEntryDAG (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ)
    (p : Fin n × Fin m) : ArithDAG ℝ (Fin n × Fin m) :=
  let res := heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC
  ⟨res.1, res.2.1 p.2 p.1, (wf_lt_heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).1 p.2 p.1,
    (wf_lt_heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).2.2⟩

/-- Definitional unfolding of `heReduceOptEntryDAG`. -/
theorem heReduceOptEntryDAG_def (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ)
    (p : Fin n × Fin m) :
    heReduceOptEntryDAG n m ϕ dL dL' mL tL dC dC' mC tC p =
      let res := heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC
      ⟨res.1, res.2.1 p.2 p.1, (wf_lt_heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).1 p.2 p.1,
        (wf_lt_heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).2.2⟩ := by rfl

/-- Plaintext evaluation of every output wire of `heReduceOptDAG` coincides with
`heReduceOptimizedRect`. -/
theorem evalWire_heReduceOptDAG {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) (i : Fin n) (j : Fin m) :
    (heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).1.evalWire
        (fun q ↦ ((B q.1 q.2).val : ℝ))
        ((heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).2.1 j i) =
      heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC i j := by
  rw [heReduceOptDAG_def, heReduceOptimizedRect_apply]
  have h := (auxDAG_meta n m ϕ dL dL' mL tL dC dC' mC tC m le_rfl).2.2.2.2.2.2 B
  exact congrFun (congrFun (congrArg Prod.fst h) j) i

/-- Plaintext evaluation of `heReduceOptEntryDAG` coincides with `heReduceOptimizedRect`. -/
theorem eval_heReduceOptEntryDAG {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) (p : Fin n × Fin m) :
    (heReduceOptEntryDAG n m ϕ dL dL' mL tL dC dC' mC tC p).eval
        (fun q ↦ ((B q.1 q.2).val : ℝ)) =
      heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC p.1 p.2 := by
  rw [heReduceOptEntryDAG_def, ArithDAG.eval_def]
  exact evalWire_heReduceOptDAG B ϕ dL dL' mL tL dC dC' mC tC p.1 p.2

/-- Exact structural `Low` call count in `heReduceOptDAG`: `m + m * (m - 1) / 2`. -/
theorem lowCalls_heReduceOptDAG (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    (heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).2.2.2.1 = m + m * (m - 1) / 2 :=
  (auxDAG_meta n m ϕ dL dL' mL tL dC dC' mC tC m le_rfl).2.2.2.1

/-- Exact structural `LowComp` call count in `heReduceOptDAG`: `m * (m - 1) * (2 * m - 1) / 6`. -/
theorem lowCompCalls_heReduceOptDAG (n m : ℕ) (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) :
    (heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).2.2.2.2 =
      m * (m - 1) * (2 * m - 1) / 6 :=
  (auxDAG_meta n m ϕ dL dL' mL tL dC dC' mC tC m le_rfl).2.2.2.2.1

private lemma tri_mono_dag {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private lemma auxDAG_depth {n m mL mC : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hmL : 1 ≤ mL) (hmC : 1 ≤ mC)
    (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) :
    ∀ s ≤ m,
      let D_L := maxIdxDepth n dL dL' mL tL
      let D_C := lowCompDepth dC dC' mC tC
      let st := heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC s
      (∀ j : Fin m, j.val < s →
          (∀ i : Fin n, st.1.wireDepth (st.2.1 j i) = (j.val * (j.val + 1) / 2) * (D_L + D_C + 1)) ∧
          st.1.wireDepth (st.2.2.1 j) = (j.val * (j.val + 1) / 2) * (D_L + D_C + 1) + D_L) ∧
        (∀ j : Fin m, s ≤ j.val →
          (∀ i : Fin n, st.1.wireDepth (st.2.1 j i) = 0) ∧ st.1.wireDepth (st.2.2.1 j) = D_L) ∧
        st.1.maxGateDepth = (s * (s - 1) / 2) * (D_L + D_C + 1) + D_L := by
  intro s hs D_L D_C; induction s with
  | zero =>
    have hInit := heReduceOptInitDAG_spec n m dL dL' mL tL
    rw [heReduceOptAuxDAG_zero]; dsimp only
    refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun j _ ↦ ⟨hInit.2.2.2.2.2.2.1 j, hInit.2.2.2.2.2.2.2.1 hn hmL j⟩, ?_⟩
    rw [hInit.2.2.2.2.2.2.2.2.1 hn hmL hm]; dsimp only [D_L]; simp
  | succ r ih =>
    obtain ⟨ihLt, ihGe, ihMax⟩ := ih (Nat.le_of_succ_le hs)
    have hr : r < m := hs
    have hMeta := auxDAG_meta n m ϕ dL dL' mL tL dC dC' mC tC r (Nat.le_of_lt hr)
    rw [heReduceOptAuxDAG_succ]; dsimp only; rw [dite_eq_left hr]; dsimp only
    set st := heReduceOptAuxDAG n m ϕ dL dL' mL tL dC dC' mC tC r
    set res := heReduceOptColDAG st.1 st.2.1 st.2.2.1 (st.2.1 ⟨r, hr⟩) (st.2.2.1 ⟨r, hr⟩)
      ϕ dL dL' mL tL dC dC' mC tC r
    have hEres : st.1.Extends res.1 := extends_heReduceOptColDAG st.1 st.2.1 st.2.2.1
      (st.2.1 ⟨r, hr⟩) (st.2.2.1 ⟨r, hr⟩) ϕ dL dL' mL tL dC dC' mC tC r
    have hres : (∀ i : Fin n, res.1.wireDepth (res.2.1 i) =
          (r * (r + 1) / 2) * (D_L + D_C + 1)) ∧
        res.1.wireDepth res.2.2.1 = (r * (r + 1) / 2) * (D_L + D_C + 1) + D_L ∧
        res.1.maxGateDepth = ((r + 1) * r / 2) * (D_L + D_C + 1) + D_L := by
      cases r with
      | zero =>
        dsimp only [res]; rw [heReduceOptColDAG_apply, Function.iterate_zero_apply]; dsimp only
        have hg := ihGe ⟨0, hr⟩ le_rfl
        refine ⟨fun i ↦ by simpa using hg.1 i, by simpa using hg.2, ?_⟩
        simpa using ihMax
      | succ q =>
        have hcol0D := (ihGe ⟨q + 1, hr⟩ le_rfl).1
        have hL0D := (ihGe ⟨q + 1, hr⟩ le_rfl).2
        have hprevD : ∀ j₀ : Fin m, j₀.val ≤ q → ∀ i : Fin n,
            st.1.wireDepth (st.2.1 j₀ i) ≤ ((q + 1) * q / 2) * (D_L + D_C + 1) := by
          intro j₀ hj₀ i
          rw [(ihLt j₀ (by omega)).1 i]
          exact Nat.mul_le_mul_right _ (by simpa [Nat.mul_comm] using tri_mono_dag hj₀)
        have hprevLD : ∀ j₀ : Fin m, j₀.val ≤ q →
            st.1.wireDepth (st.2.2.1 j₀) ≤ ((q + 1) * q / 2) * (D_L + D_C + 1) + D_L := by
          intro j₀ hj₀
          rw [(ihLt j₀ (by omega)).2]
          exact Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (by simpa [Nat.mul_comm] using tri_mono_dag hj₀)) D_L
        have hqL : st.1.wireDepth (st.2.2.1 ⟨q, by omega⟩) =
            ((q + 1) * q / 2) * (D_L + D_C + 1) + D_L := by
          rw [(ihLt ⟨q, by omega⟩ (Nat.lt_succ_self q)).2, Nat.mul_comm q (q + 1)]
        have hColD := colDAG_depth_succ st.1 hn hmL hmC hr st.2.1 st.2.2.1 (st.2.1 ⟨q + 1, hr⟩)
          (st.2.2.1 ⟨q + 1, hr⟩) hMeta.1 hMeta.2.1 (hMeta.1 ⟨q + 1, hr⟩) (hMeta.2.1 ⟨q + 1, hr⟩)
          ϕ dL dL' tL dC dC' tC hprevD hprevLD hqL hcol0D hL0D
        refine ⟨hColD.1, hColD.2.1, ?_⟩
        rw [hColD.2.2, ihMax]
        simp only [Nat.add_sub_cancel]
        have hle : (q + 1) * q / 2 ≤ (q + 1) * (q + 2) / 2 := by
          simpa [Nat.mul_comm] using tri_mono_dag (Nat.le_succ q)
        have hmaxEq : max (((q + 1) * q / 2) * (D_L + D_C + 1) + D_L)
            (((q + 1) * (q + 2) / 2) * (D_L + D_C + 1) + D_L) =
            ((q + 1) * (q + 2) / 2) * (D_L + D_C + 1) + D_L :=
          max_eq_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) D_L)
        rw [hmaxEq, Nat.mul_comm (q + 2) (q + 1)]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · by_cases hjr : j = ⟨r, hr⟩
      · subst hjr; simp only [↓reduceIte]; exact ⟨hres.1, hres.2.1⟩
      · have hjlt : j.val < r := by have hne : j.val ≠ r := fun h ↦ hjr (Fin.ext h); omega
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
        have hp := ihLt j hjlt
        exact ⟨fun i ↦ (wireDepth_of_extends hEres (hMeta.1 j i)).trans (hp.1 i),
          (wireDepth_of_extends hEres (hMeta.2.1 j)).trans hp.2⟩
    · have hne : j ≠ ⟨r, hr⟩ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have hp := ihGe j (Nat.le_of_succ_le hj)
      exact ⟨fun i ↦ (wireDepth_of_extends hEres (hMeta.1 j i)).trans (hp.1 i),
        (wireDepth_of_extends hEres (hMeta.2.1 j)).trans hp.2⟩
    · simpa [Nat.add_sub_cancel] using hres.2.2

/-- Exact multiplicative depth of output entry `p = (i, j)` in `heReduceOptEntryDAG`:
`(j * (j + 1) / 2) * (D_L + D_C + 1)`. -/
theorem depth_heReduceOptEntryDAG {n m mL mC : ℕ} (hn : 2 ≤ n) (hmL : 1 ≤ mL) (hmC : 1 ≤ mC)
    (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) (p : Fin n × Fin m) :
    (heReduceOptEntryDAG n m ϕ dL dL' mL tL dC dC' mC tC p).depth =
      (p.2.val * (p.2.val + 1) / 2) *
        (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) := by
  have hm : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  rw [heReduceOptEntryDAG_def, ArithDAG.depth_def]; dsimp only; rw [heReduceOptDAG_def]
  exact ((auxDAG_depth hn hm hmL hmC ϕ dL dL' tL dC dC' tC m le_rfl).1 p.2 p.2.isLt).1 p.1

/-- Worst-case output matrix depth of `heReduceOptEntryDAG` over `Fin n × Fin m`:
`m * (m - 1) / 2 * (D_L + D_C + 1)`. -/
theorem depth_heReduceOptDAG_sup {n m mL mC : ℕ} (hn : 2 ≤ n) (hmL : 1 ≤ mL) (hmC : 1 ≤ mC)
    (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) :
    Finset.sup (Finset.univ : Finset (Fin n × Fin m))
        (fun p ↦ (heReduceOptEntryDAG n m ϕ dL dL' mL tL dC dC' mC tC p).depth) =
      m * (m - 1) / 2 * (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) := by
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro p _
      rw [depth_heReduceOptEntryDAG hn hmL hmC]
      exact Nat.mul_le_mul_right _
        (by simpa [Nat.mul_comm] using tri_mono_dag (Nat.le_of_lt_succ p.2.isLt))
    · let p0 : Fin n × Fin (r + 1) := (⟨0, by omega⟩, Fin.last r)
      refine le_trans ?_ (Finset.le_sup
        (f := fun p : Fin n × Fin (r + 1) ↦
          (heReduceOptEntryDAG n (r + 1) ϕ dL dL' mL tL dC dC' mC tC p).depth)
        (Finset.mem_univ p0))
      rw [depth_heReduceOptEntryDAG hn hmL hmC]
      simp [p0, Nat.mul_comm r (r + 1)]

/-- Exact maximum internal gate depth across all gates in `heReduceOptDAG` (`2 ≤ n`, `1 ≤ m`):
`m * (m - 1) / 2 * (D_L + D_C + 1) + D_L`, strictly exceeding the output matrix depth by `D_L`. -/
theorem maxGateDepth_heReduceOptDAG {n m mL mC : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hmL : 1 ≤ mL) (hmC : 1 ≤ mC) (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) :
    (heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC).1.maxGateDepth =
      m * (m - 1) / 2 * (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) +
        maxIdxDepth n dL dL' mL tL := by
  rw [heReduceOptDAG_def]
  exact (auxDAG_depth hn hm hmL hmC ϕ dL dL' tL dC dC' tC m le_rfl).2.2

/-- Exact wire depth of the final cached `Low` wire `L_{m - 1}` in `heReduceOptDAG`:
`m * (m - 1) / 2 * (D_L + D_C + 1) + D_L`. -/
theorem wireDepth_heReduceOptDAG_low_last {n m mL mC : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hmL : 1 ≤ mL) (hmC : 1 ≤ mC) (ϕ : ℝ) (dL dL' tL dC dC' tC : ℕ) :
    let res := heReduceOptDAG n m ϕ dL dL' mL tL dC dC' mC tC
    res.1.wireDepth (res.2.2.1 ⟨m - 1, by omega⟩) =
      m * (m - 1) / 2 * (maxIdxDepth n dL dL' mL tL + lowCompDepth dC dC' mC tC + 1) +
        maxIdxDepth n dL dL' mL tL := by
  dsimp only
  have hL := ((auxDAG_depth hn hm hmL hmC ϕ dL dL' tL dC dC' tC m le_rfl).1
    (⟨m - 1, by omega⟩ : Fin m) (by dsimp; omega)).2
  dsimp only at hL
  rw [heReduceOptDAG_def, hL, show m - 1 + 1 = m by omega, Nat.mul_comm (m - 1) m]

end ColumnAndMatrixDAG

end DagState

/-- Homomorphic ciphertext evaluation of `heReduceOptEntryDAG` under any `HEScheme ℝ C`. -/
theorem HEScheme.dec_evalDAG_heReduceOpt
    {C : Type*} [CommRing C] (H : HEScheme ℝ C) {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2))
    (ϕ : ℝ) (dL dL' mL tL dC dC' mC tC : ℕ) (p : Fin n × Fin m) :
    H.dec (H.evalDAG (DagState.heReduceOptEntryDAG n m ϕ dL dL' mL tL dC dC' mC tC p)
        (fun q ↦ H.enc ((B q.1 q.2).val : ℝ))) =
      heReduceOptimizedRect B ϕ dL dL' mL tL dC dC' mC tC p.1 p.2 := by
  rw [H.dec_evalDAG_enc, DagState.eval_heReduceOptEntryDAG]

end

end Papers.arxiv_2307_01923
