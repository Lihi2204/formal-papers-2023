module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v2), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2306_05581.ThroughputLagrangian

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Throughput Linear Programming Strong Duality

Formalization of strong duality, primal–dual attainment, momentary and
original network specializations, and concrete finite-network witnesses for the parametric Urban
Air Mobility (UAM) throughput linear program from Section 3.2 and Appendix A of Wei, Gao, Clarke,
and Topcu (`arXiv:2306.05581v2`). Dual definitions, Lagrangian decomposition, and weak duality
live in `Papers.arxiv_2306_05581.ThroughputLagrangian`.

## Main declarations

- **Strong duality**:
  `Papers.arxiv_2306_05581.isFlowLPOptimal_iff_exists_dual`,
  `Papers.arxiv_2306_05581.isFlowLPDualOptimal_iff_exists_primal`,
  `Papers.arxiv_2306_05581.exists_isFlowLPOptimal_and_dual_of_nonempty`,
  `Papers.arxiv_2306_05581.exists_isFlowLPOptimal_and_dual_of_feasible`.
- **Network specializations**:
  `Papers.arxiv_2306_05581.MomentaryNetwork.isOptimal_iff_exists_dual`,
  `Papers.arxiv_2306_05581.MomentaryNetwork.exists_optimal_and_dual`,
  `Papers.arxiv_2306_05581.OriginalNetwork.exists_moment_optimal_and_dual`.
- **Witnesses**: `Papers.arxiv_2306_05581.twoNodeNetwork_undisturbed_optimal_witness`,
  `Papers.arxiv_2306_05581.twoNodeNetwork_undisturbed_zero_not_optimal`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 3.2 and Appendix A,
`\label{thm:LP_sol}` and `\label{appendix:LP_solution_pf}`).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Unrestricted-variable inequality LP reduction -/

section UnrestrictedLPBridge

private lemma trace_transpose_mul_eq_sum {m s : ℕ} (A B : Matrix (Fin m) (Fin s) ℝ) :
    (Aᵀ * B).trace = ∑ i : Fin m, ∑ ℓ : Fin s, A i ℓ * B i ℓ := by
  rw [trace_transpose_mul_eq_grandSum_hadamard, UnitCommitment.grandSum_def]
  simp [Matrix.hadamard_apply]

private inductive FlowCol (m n s : ℕ) where
  | varX (j : Fin n) (ℓ : Fin s)
  | varD1 (i : Fin m) (ℓ : Fin s)
  | varD2 (i : Fin m) (ℓ : Fin s)
  deriving DecidableEq

private def FlowCol.toSum (m n s : ℕ) :
    FlowCol m n s ≃ (Fin n × Fin s) ⊕ (Fin m × Fin s) ⊕ (Fin m × Fin s) where
  toFun := fun
    | .varX j ℓ => .inl (j, ℓ) | .varD1 i ℓ => .inr (.inl (i, ℓ))
    | .varD2 i ℓ => .inr (.inr (i, ℓ))
  invFun := fun
    | .inl (j, ℓ) => .varX j ℓ | .inr (.inl (i, ℓ)) => .varD1 i ℓ
    | .inr (.inr (i, ℓ)) => .varD2 i ℓ
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨j, ℓ⟩ | (⟨i, ℓ⟩ | ⟨i, ℓ⟩) <;> rfl

private instance instFintypeFlowCol (m n s : ℕ) : Fintype (FlowCol m n s) :=
  Fintype.ofEquiv _ (FlowCol.toSum m n s).symm

private lemma sum_flowCol {m n s : ℕ} (f : FlowCol m n s → ℝ) :
    ∑ v : FlowCol m n s, f v = (∑ j : Fin n, ∑ ℓ : Fin s, f (.varX j ℓ)) +
      (∑ i : Fin m, ∑ ℓ : Fin s, f (.varD1 i ℓ)) +
      (∑ i : Fin m, ∑ ℓ : Fin s, f (.varD2 i ℓ)) := by
  rw [Fintype.sum_equiv (FlowCol.toSum m n s) _
    (fun x ↦ f ((FlowCol.toSum m n s).symm x)) (fun v ↦ by cases v <;> rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, FlowCol.toSum, Equiv.coe_fn_symm_mk]
  ring

private inductive FlowRow (m n s : ℕ) where
  | eq1 (pos : Bool) (i : Fin m) (ℓ : Fin s)
  | xNonneg (j : Fin n) (ℓ : Fin s)
  | capE (j : Fin n)
  | capV (i : Fin m)
  | demBal (pos : Bool) (ℓ : Fin s)
  | d1Bound (isUp : Bool) (i : Fin m) (ℓ : Fin s)
  | d2Bound (isLow : Bool) (i : Fin m) (ℓ : Fin s)
  deriving DecidableEq

private def FlowRow.toSum (m n s : ℕ) :
    FlowRow m n s ≃ (Bool × Fin m × Fin s) ⊕ (Fin n × Fin s) ⊕ Fin n ⊕ Fin m ⊕
      (Bool × Fin s) ⊕ (Bool × Fin m × Fin s) ⊕ (Bool × Fin m × Fin s) where
  toFun := fun
    | .eq1 b i ℓ => .inl (b, i, ℓ) | .xNonneg j ℓ => .inr (.inl (j, ℓ))
    | .capE j => .inr (.inr (.inl j)) | .capV i => .inr (.inr (.inr (.inl i)))
    | .demBal b ℓ => .inr (.inr (.inr (.inr (.inl (b, ℓ)))))
    | .d1Bound b i ℓ => .inr (.inr (.inr (.inr (.inr (.inl (b, i, ℓ))))))
    | .d2Bound b i ℓ => .inr (.inr (.inr (.inr (.inr (.inr (b, i, ℓ))))))
  invFun := fun
    | .inl (b, i, ℓ) => .eq1 b i ℓ | .inr (.inl (j, ℓ)) => .xNonneg j ℓ
    | .inr (.inr (.inl j)) => .capE j | .inr (.inr (.inr (.inl i))) => .capV i
    | .inr (.inr (.inr (.inr (.inl (b, ℓ))))) => .demBal b ℓ
    | .inr (.inr (.inr (.inr (.inr (.inl (b, i, ℓ)))))) => .d1Bound b i ℓ
    | .inr (.inr (.inr (.inr (.inr (.inr (b, i, ℓ)))))) => .d2Bound b i ℓ
  left_inv r := by cases r <;> rfl
  right_inv x := by
    rcases x with ⟨b, i, ℓ⟩ | ⟨j, ℓ⟩ | j | i | ⟨b, ℓ⟩ | ⟨b, i, ℓ⟩ | ⟨b, i, ℓ⟩ <;> rfl

private instance instFintypeFlowRow (m n s : ℕ) : Fintype (FlowRow m n s) :=
  Fintype.ofEquiv _ (FlowRow.toSum m n s).symm

private lemma sum_flowRow {m n s : ℕ} (g : FlowRow m n s → ℝ) :
    ∑ r : FlowRow m n s, g r = (∑ i : Fin m, ∑ ℓ : Fin s, g (.eq1 true i ℓ)) +
      (∑ i : Fin m, ∑ ℓ : Fin s, g (.eq1 false i ℓ)) +
      (∑ j : Fin n, ∑ ℓ : Fin s, g (.xNonneg j ℓ)) +
      (∑ j : Fin n, g (.capE j)) + (∑ i : Fin m, g (.capV i)) +
      (∑ ℓ : Fin s, g (.demBal true ℓ)) + (∑ ℓ : Fin s, g (.demBal false ℓ)) +
      (∑ i : Fin m, ∑ ℓ : Fin s, g (.d1Bound true i ℓ)) +
      (∑ i : Fin m, ∑ ℓ : Fin s, g (.d1Bound false i ℓ)) +
      (∑ i : Fin m, ∑ ℓ : Fin s, g (.d2Bound true i ℓ)) +
      (∑ i : Fin m, ∑ ℓ : Fin s, g (.d2Bound false i ℓ)) := by
  rw [Fintype.sum_equiv (FlowRow.toSum m n s) _
    (fun x ↦ g ((FlowRow.toSum m n s).symm x)) (fun r ↦ by cases r <;> rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, FlowRow.toSum,
    Equiv.coe_fn_symm_mk]
  ring

private noncomputable def flowLPMatrix {m n s : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (FlowRow m n s) (FlowCol m n s) ℝ :=
  Matrix.of fun r v ↦
    match r, v with
    | .eq1 b i ℓ, .varX j ℓ' => if ℓ' = ℓ then cond b (E i j) (-E i j) else 0
    | .eq1 b i ℓ, .varD1 i' ℓ' => if i' = i then (if ℓ' = ℓ then cond b (-1) 1 else 0) else 0
    | .eq1 b i ℓ, .varD2 i' ℓ' => if i' = i then (if ℓ' = ℓ then cond b (-1) 1 else 0) else 0
    | .xNonneg j ℓ, .varX j' ℓ' => if j' = j then (if ℓ' = ℓ then 1 else 0) else 0
    | .capE j, .varX j' _ => if j' = j then -1 else 0
    | .capV i, .varX j' _ => -entryAbs E i j'
    | .demBal b ℓ, .varD1 _ ℓ' => if ℓ' = ℓ then cond b 1 (-1) else 0
    | .demBal b ℓ, .varD2 _ ℓ' => if ℓ' = ℓ then cond b 1 (-1) else 0
    | .d1Bound b i ℓ, .varD1 i' ℓ' =>
      if i' = i then (if ℓ' = ℓ then cond b (-1) 1 else 0) else 0
    | .d2Bound b i ℓ, .varD2 i' ℓ' =>
      if i' = i then (if ℓ' = ℓ then cond b 1 (-1) else 0) else 0
    | _, _ => 0

private def flowLPB {m n s : ℕ} (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ) : FlowRow m n s → ℝ
  | .eq1 _ _ _ | .xNonneg _ _ | .demBal _ _ => 0
  | .capE j => -cE j
  | .capV i => -cV i
  | .d1Bound b i ℓ => cond b (-(Δ₁ i ℓ * M)) 0
  | .d2Bound b i ℓ => cond b (Δ₂ i ℓ * M) 0

private def flowLPC {m n s : ℕ} : FlowCol m n s → ℝ
  | .varD1 _ _ => -1
  | _ => 0

private def packFlow {m n s : ℕ} (X : Matrix (Fin n) (Fin s) ℝ)
    (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) : FlowCol m n s → ℝ
  | .varX j ℓ => X j ℓ
  | .varD1 i ℓ => D₁ i ℓ
  | .varD2 i ℓ => D₂ i ℓ

private def unpackX {m n s : ℕ} (x : FlowCol m n s → ℝ) := Matrix.of fun j ℓ ↦ x (.varX j ℓ)
private def unpackD1 {m n s : ℕ} (x : FlowCol m n s → ℝ) := Matrix.of fun i ℓ ↦ x (.varD1 i ℓ)
private def unpackD2 {m n s : ℕ} (x : FlowCol m n s → ℝ) := Matrix.of fun i ℓ ↦ x (.varD2 i ℓ)

private lemma packFlow_unpack {m n s : ℕ} (x : FlowCol m n s → ℝ) :
    packFlow (unpackX x) (unpackD1 x) (unpackD2 x) = x := by ext v; cases v <;> rfl

private lemma flowLPC_dotProduct_packFlow {m n s : ℕ}
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) :
    flowLPC ⬝ᵥ packFlow X D₁ D₂ = -flowLPObj D₁ := by
  simp only [dotProduct, sum_flowCol, flowLPC, packFlow, zero_mul, Finset.sum_const_zero,
    neg_one_mul, Finset.sum_neg_distrib, zero_add, add_zero, flowLPObj_def,
    UnitCommitment.grandSum_def]

private lemma flowLPMatrix_mulVec_packFlow_apply {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ)
    (r : FlowRow m n s) :
    (flowLPMatrix E *ᵥ packFlow X D₁ D₂) r =
      match r with
      | .eq1 true i ℓ => (E * X) i ℓ - D₁ i ℓ - D₂ i ℓ
      | .eq1 false i ℓ => -(E * X) i ℓ + D₁ i ℓ + D₂ i ℓ
      | .xNonneg j ℓ => X j ℓ
      | .capE j => -UnitCommitment.rowSum X j
      | .capV i => -UnitCommitment.rowSum (entryAbs E * X) i
      | .demBal true ℓ => (D₁ᵀ *ᵥ onesVec m) ℓ + (D₂ᵀ *ᵥ onesVec m) ℓ
      | .demBal false ℓ => -(D₁ᵀ *ᵥ onesVec m) ℓ - (D₂ᵀ *ᵥ onesVec m) ℓ
      | .d1Bound true i ℓ => -D₁ i ℓ
      | .d1Bound false i ℓ => D₁ i ℓ
      | .d2Bound true i ℓ => D₂ i ℓ
      | .d2Bound false i ℓ => -D₂ i ℓ := by
  simp only [Matrix.mulVec, dotProduct, sum_flowCol, flowLPMatrix, Matrix.of_apply, packFlow]
  cases r with
  | eq1 b i ℓ => cases b <;> [simp [Matrix.mul_apply]; (simp [Matrix.mul_apply]; ring)]
  | xNonneg j ℓ => simp
  | capE j => simp [UnitCommitment.rowSum_apply]
  | capV i => simp only [UnitCommitment.rowSum_apply, Matrix.mul_apply]; rw [Finset.sum_comm]; simp
  | demBal b ℓ => cases b <;> [(simp [onesVec_apply]; ring); simp [onesVec_apply]]
  | d1Bound b i ℓ => cases b <;> simp
  | d2Bound b i ℓ => cases b <;> simp

private lemma isUnrestrictedIneqPrimalFeasible_flowLP_iff {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (flowLPMatrix E)
        (flowLPB Δ₁ Δ₂ cE cV M) (packFlow X D₁ D₂) ↔
      IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isFlowLPFeasible_iff]
  constructor
  · intro h
    refine ⟨?_, fun j ℓ ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_, fun i ℓ ↦ ?_, fun i ℓ ↦ ?_,
      fun i ℓ ↦ ?_, fun i ℓ ↦ ?_⟩
    · ext i ℓ; have hp := h (.eq1 true i ℓ); have hn := h (.eq1 false i ℓ)
      simp only [flowLPMatrix_mulVec_packFlow_apply, flowLPB, Matrix.add_apply] at hp hn ⊢
      linarith
    · simpa [flowLPMatrix_mulVec_packFlow_apply, flowLPB] using h (.xNonneg j ℓ)
    · have hj := h (.capE j); simp only [flowLPMatrix_mulVec_packFlow_apply,
      flowLPB] at hj; linarith
    · have hi := h (.capV i); simp only [flowLPMatrix_mulVec_packFlow_apply,
      flowLPB] at hi; linarith
    · ext ℓ; have hp := h (.demBal true ℓ); have hn := h (.demBal false ℓ)
      simp only [flowLPMatrix_mulVec_packFlow_apply, flowLPB, Pi.neg_apply] at hp hn ⊢
      linarith
    · have hi := h (.d1Bound true i ℓ); simp only [flowLPMatrix_mulVec_packFlow_apply, flowLPB,
        Bool.cond_true] at hi; linarith
    · have hi := h (.d2Bound true i ℓ); simp only [flowLPMatrix_mulVec_packFlow_apply, flowLPB,
        Bool.cond_true] at hi; linarith
    · simpa [flowLPMatrix_mulVec_packFlow_apply, flowLPB, Bool.cond_false] using
        h (.d1Bound false i ℓ)
    · have hi := h (.d2Bound false i ℓ); simp only [flowLPMatrix_mulVec_packFlow_apply, flowLPB,
        Bool.cond_false] at hi; linarith
  · rintro ⟨hcons, hX0, hcE, hcV, hbal, hD₁up, hD₂low, hD₁0, hD₂0⟩ r
    rw [flowLPMatrix_mulVec_packFlow_apply]
    cases r with
    | eq1 b i ℓ =>
      have := congr_fun (congr_fun hcons i) ℓ
      simp only [Matrix.add_apply] at this; cases b <;> simp only [flowLPB] <;> linarith
    | xNonneg j ℓ => exact hX0 j ℓ
    | capE j => simp only [flowLPB]; linarith [hcE j]
    | capV i => simp only [flowLPB]; linarith [hcV i]
    | demBal b ℓ =>
      have := congr_fun hbal ℓ
      simp only [Pi.neg_apply] at this; cases b <;> simp only [flowLPB] <;> linarith
    | d1Bound b i ℓ =>
      cases b <;> simp only [flowLPB, Bool.cond_true, Bool.cond_false] <;>
        [exact hD₁0 i ℓ; linarith [hD₁up i ℓ]]
    | d2Bound b i ℓ =>
      cases b <;> simp only [flowLPB, Bool.cond_true, Bool.cond_false] <;>
        [linarith [hD₂0 i ℓ]; linarith [hD₂low i ℓ]]

private lemma isUnrestrictedIneqPrimalOptimal_flowLP_iff {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalOptimal (flowLPMatrix E)
        (flowLPB Δ₁ Δ₂ cE cV M) flowLPC (packFlow X D₁ D₂) ↔
      IsFlowLPOptimal E Δ₁ Δ₂ cE cV M X D₁ D₂ := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff, isFlowLPOptimal_iff,
    isUnrestrictedIneqPrimalFeasible_flowLP_iff]
  refine and_congr_right' ⟨fun h X' D'₁ D'₂ h' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · have hle := h (packFlow X' D'₁ D'₂)
      ((isUnrestrictedIneqPrimalFeasible_flowLP_iff E Δ₁ Δ₂ cE cV M X' D'₁ D'₂).mpr h')
    rw [flowLPC_dotProduct_packFlow, flowLPC_dotProduct_packFlow] at hle; linarith
  · have hpack : packFlow (unpackX x') (unpackD1 x') (unpackD2 x') = x' := packFlow_unpack x'
    rw [← hpack] at hx' ⊢
    have hfeas' := (isUnrestrictedIneqPrimalFeasible_flowLP_iff E Δ₁ Δ₂ cE cV M
      (unpackX x') (unpackD1 x') (unpackD2 x')).mp hx'
    have hle := h (unpackX x') (unpackD1 x') (unpackD2 x') hfeas'
    rw [flowLPC_dotProduct_packFlow, flowLPC_dotProduct_packFlow]; linarith

private def packDual {m n s : ℕ} (d : FlowLPDual m n s) : FlowRow m n s → ℝ
  | .eq1 b i ℓ => cond b (max (-d.u1 i ℓ) 0) (max (d.u1 i ℓ) 0)
  | .xNonneg j ℓ => d.u2 j ℓ
  | .capE j => d.h1 j
  | .capV i => d.h2 i
  | .demBal b ℓ => cond b (max (-d.h3 ℓ) 0) (max (d.h3 ℓ) 0)
  | .d1Bound b i ℓ => cond b (d.u3 i ℓ) (d.u5 i ℓ)
  | .d2Bound b i ℓ => cond b (d.u4 i ℓ) (d.u6 i ℓ)

private def unpackDual {m n s : ℕ} (y : FlowRow m n s → ℝ) : FlowLPDual m n s where
  u1 := Matrix.of fun i ℓ ↦ y (.eq1 false i ℓ) - y (.eq1 true i ℓ)
  u2 := Matrix.of fun j ℓ ↦ y (.xNonneg j ℓ)
  u3 := Matrix.of fun i ℓ ↦ y (.d1Bound true i ℓ)
  u4 := Matrix.of fun i ℓ ↦ y (.d2Bound true i ℓ)
  u5 := Matrix.of fun i ℓ ↦ y (.d1Bound false i ℓ)
  u6 := Matrix.of fun i ℓ ↦ y (.d2Bound false i ℓ)
  h1 := fun j ↦ y (.capE j)
  h2 := fun i ↦ y (.capV i)
  h3 := fun ℓ ↦ y (.demBal false ℓ) - y (.demBal true ℓ)

private lemma unpackDual_packDual {m n s : ℕ} (d : FlowLPDual m n s) :
    unpackDual (packDual d) = d := by ext i ℓ <;> simp [unpackDual, packDual]

private lemma packDual_nonneg {m n s : ℕ} {E : Matrix (Fin m) (Fin n) ℝ}
    {d : FlowLPDual m n s} (hd : IsFlowLPDualFeasible E d) (r : FlowRow m n s) :
    0 ≤ packDual d r := by
  cases r with
  | eq1 b _ _ => cases b <;> exact le_max_right _ _
  | xNonneg j ℓ => exact hd.u2_nonneg j ℓ
  | capE j => exact hd.h1_nonneg j
  | capV i => exact hd.h2_nonneg i
  | demBal b _ => cases b <;> exact le_max_right _ _
  | d1Bound b i ℓ => cases b <;> [exact hd.u5_nonneg i ℓ; exact hd.u3_nonneg i ℓ]
  | d2Bound b i ℓ => cases b <;> [exact hd.u6_nonneg i ℓ; exact hd.u4_nonneg i ℓ]

private lemma flowLPMatrix_transpose_mulVec_apply {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (y : FlowRow m n s → ℝ) (v : FlowCol m n s) :
    ((flowLPMatrix E)ᵀ *ᵥ y) v =
      match v with
      | .varX j ℓ =>
        -(Eᵀ * (unpackDual y).u1 - (unpackDual y).u2 +
          colBroadcast ((unpackDual y).h1 + (entryAbs E)ᵀ *ᵥ (unpackDual y).h2) (Fin s)) j ℓ
      | .varD1 i ℓ =>
        -1 - (-(allOnesMatrix (Fin m) (Fin s)) + (colBroadcast (unpackDual y).h3 (Fin m))ᵀ -
          (unpackDual y).u1 + (unpackDual y).u3 - (unpackDual y).u5) i ℓ
      | .varD2 i ℓ =>
        -((colBroadcast (unpackDual y).h3 (Fin m))ᵀ - (unpackDual y).u1 -
          (unpackDual y).u4 + (unpackDual y).u6) i ℓ := by
  simp only [Matrix.mulVec, dotProduct, sum_flowRow, Matrix.transpose_apply, flowLPMatrix,
    Matrix.of_apply]
  cases v with
  | varX j ℓ =>
    simp [unpackDual, Matrix.mul_apply, colBroadcast_apply, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib]; ring
  | varD1 i ℓ => simp [unpackDual, allOnesMatrix_apply, colBroadcast_apply]; ring
  | varD2 i ℓ => simp [unpackDual, colBroadcast_apply]; ring

private lemma isUnrestrictedIneqDualFeasible_flowLP_implies {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {y : FlowRow m n s → ℝ}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible (flowLPMatrix E) flowLPC y) :
    IsFlowLPDualFeasible E (unpackDual y) := by
  refine ⟨?_, ?_, ?_, fun j ℓ ↦ hy.nonneg (.xNonneg j ℓ),
    fun i ℓ ↦ hy.nonneg (.d1Bound true i ℓ), fun i ℓ ↦ hy.nonneg (.d2Bound true i ℓ),
    fun i ℓ ↦ hy.nonneg (.d1Bound false i ℓ), fun i ℓ ↦ hy.nonneg (.d2Bound false i ℓ),
    fun j ↦ hy.nonneg (.capE j), fun i ↦ hy.nonneg (.capV i)⟩
  · ext j ℓ; have h := congr_fun hy.transpose_mulVec_eq (.varX j ℓ)
    rw [flowLPMatrix_transpose_mulVec_apply] at h; simp [flowLPC] at h ⊢; linarith
  · ext i ℓ; have h := congr_fun hy.transpose_mulVec_eq (.varD1 i ℓ)
    rw [flowLPMatrix_transpose_mulVec_apply] at h; simp [flowLPC] at h ⊢; linarith
  · ext i ℓ; have h := congr_fun hy.transpose_mulVec_eq (.varD2 i ℓ)
    rw [flowLPMatrix_transpose_mulVec_apply] at h; simp [flowLPC] at h ⊢; linarith

private lemma isFlowLPDualFeasible_implies_unrestricted {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {d : FlowLPDual m n s} (hd : IsFlowLPDualFeasible E d) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible (flowLPMatrix E) flowLPC (packDual d) := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
  refine ⟨funext fun v ↦ ?_, packDual_nonneg hd⟩
  rw [flowLPMatrix_transpose_mulVec_apply, unpackDual_packDual]
  cases v with
  | varX j ℓ =>
    have h := congr_fun (congr_fun hd.eq_one j) ℓ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, colBroadcast_apply,
      Pi.add_apply] at h; simp [flowLPC]; linarith
  | varD1 i ℓ =>
    have h := congr_fun (congr_fun hd.eq_two i) ℓ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
      allOnesMatrix_apply, Matrix.transpose_apply, colBroadcast_apply] at h
    simp [flowLPC]; linarith
  | varD2 i ℓ =>
    have h := congr_fun (congr_fun hd.eq_three i) ℓ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.transpose_apply,
      colBroadcast_apply] at h; simp [flowLPC]; linarith

private lemma flowLPB_dotProduct_eq_neg_flowLPDualObj {m n s : ℕ}
    (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ) (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (y : FlowRow m n s → ℝ) :
    flowLPB Δ₁ Δ₂ cE cV M ⬝ᵥ y = -flowLPDualObj Δ₁ Δ₂ cE cV M (unpackDual y) := by
  simp only [dotProduct, sum_flowRow, flowLPB, flowLPDualObj_def, unpackDual,
    trace_transpose_mul_eq_sum, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Bool.cond_true, Bool.cond_false, zero_mul, Finset.sum_const_zero, add_zero, zero_add, neg_mul,
    Finset.sum_neg_distrib]
  simp_rw [mul_comm (cE _), mul_comm (cV _), mul_comm (_ * M), mul_comm M]
  ring

end UnrestrictedLPBridge

/-! ### Strong duality and primal–dual attainment -/

section StrongDuality

/-- **Theorem**: `(X, D₁, D₂)` is an optimal solution of the parametric
throughput linear program if and only if it is primal feasible and there exists a dual feasible
certificate `d : FlowLPDual m n s` achieving zero duality gap `flowLPObj D₁ = flowLPDualObj ... d`.
-/
theorem isFlowLPOptimal_iff_exists_dual {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) :
    IsFlowLPOptimal E Δ₁ Δ₂ cE cV M X D₁ D₂ ↔
      IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧
        ∃ d : FlowLPDual m n s, IsFlowLPDualFeasible E d ∧
          flowLPObj D₁ = flowLPDualObj Δ₁ Δ₂ cE cV M d := by
  rw [← isUnrestrictedIneqPrimalOptimal_flowLP_iff,
    LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff_exists_isUnrestrictedIneqDualFeasible_eq,
    isUnrestrictedIneqPrimalFeasible_flowLP_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨y, hy, hEq⟩
    refine ⟨unpackDual y, isUnrestrictedIneqDualFeasible_flowLP_implies hy, ?_⟩
    rw [flowLPC_dotProduct_packFlow, flowLPB_dotProduct_eq_neg_flowLPDualObj] at hEq; linarith
  · rintro ⟨d, hd, hEq⟩
    refine ⟨packDual d, isFlowLPDualFeasible_implies_unrestricted hd, ?_⟩
    rw [flowLPC_dotProduct_packFlow, flowLPB_dotProduct_eq_neg_flowLPDualObj, unpackDual_packDual]
    linarith

/-- **Zero-gap dual characterization**: `d : FlowLPDual m n s` is dual optimal if and only if
it is dual feasible and matches some primal feasible objective value. -/
theorem isFlowLPDualOptimal_iff_exists_primal {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ) (d : FlowLPDual m n s) :
    IsFlowLPDualOptimal E Δ₁ Δ₂ cE cV M d ↔ IsFlowLPDualFeasible E d ∧
      ∃ X D₁ D₂, IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧
        flowLPObj D₁ = flowLPDualObj Δ₁ Δ₂ cE cV M d := by
  refine ⟨fun hd ↦ ?_, fun ⟨hd, X, D₁, D₂, hP, hEq⟩ ↦ isFlowLPDualOptimal_of_eq hP hd hEq⟩
  have hy_opt : LinearProgramming.IsUnrestrictedIneqDualOptimal (flowLPMatrix E)
      (flowLPB Δ₁ Δ₂ cE cV M) flowLPC (packDual d) := by
    refine ⟨isFlowLPDualFeasible_implies_unrestricted hd.1, fun y' hy' ↦ ?_⟩
    rw [flowLPB_dotProduct_eq_neg_flowLPDualObj, flowLPB_dotProduct_eq_neg_flowLPDualObj,
      unpackDual_packDual]
    exact neg_le_neg (hd.2 (unpackDual y') (isUnrestrictedIneqDualFeasible_flowLP_implies hy'))
  obtain ⟨x, hx, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalFeasible_of_isUnrestrictedIneqDualOptimal
      hy_opt
  rw [← packFlow_unpack x] at hx hEq; rw [isUnrestrictedIneqPrimalFeasible_flowLP_iff] at hx
  rw [flowLPC_dotProduct_packFlow, flowLPB_dotProduct_eq_neg_flowLPDualObj,
    unpackDual_packDual] at hEq
  exact ⟨hd.1, unpackX x, unpackD1 x, unpackD2 x, hx, by linarith⟩

/-- Simultaneous primal–dual attainment from arbitrary primal feasibility of the parametric
throughput LP (using the universal upper bound `M * grandSum Δ₁`). -/
theorem exists_isFlowLPOptimal_and_dual_of_nonempty {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    (hfeas : ∃ X₀ D₁₀ D₂₀, IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X₀ D₁₀ D₂₀) :
    ∃ X D₁ D₂ d, IsFlowLPOptimal E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧
      IsFlowLPDualFeasible E d ∧ flowLPObj D₁ = flowLPDualObj Δ₁ Δ₂ cE cV M d := by
  obtain ⟨X₀, D₁₀, D₂₀, h₀⟩ := hfeas
  have hbdd : BddBelow ((flowLPC ⬝ᵥ ·) ''
      {x | LinearProgramming.IsUnrestrictedIneqPrimalFeasible (flowLPMatrix E)
        (flowLPB Δ₁ Δ₂ cE cV M) x}) := by
    refine ⟨-(M * UnitCommitment.grandSum Δ₁), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← packFlow_unpack x] at hx ⊢
    rw [Set.mem_ofPred_eq, isUnrestrictedIneqPrimalFeasible_flowLP_iff] at hx
    dsimp only; rw [flowLPC_dotProduct_packFlow]
    exact neg_le_neg (flowLPObj_le_of_isFlowLPFeasible hx)
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      ⟨packFlow X₀ D₁₀ D₂₀, (isUnrestrictedIneqPrimalFeasible_flowLP_iff E Δ₁ Δ₂ cE cV M
        X₀ D₁₀ D₂₀).mpr h₀⟩ hbdd
  rw [← packFlow_unpack x] at hx hEq; rw [isUnrestrictedIneqPrimalOptimal_flowLP_iff] at hx
  rw [flowLPC_dotProduct_packFlow, flowLPB_dotProduct_eq_neg_flowLPDualObj] at hEq
  exact ⟨unpackX x, unpackD1 x, unpackD2 x, unpackDual y, hx,
    isUnrestrictedIneqDualFeasible_flowLP_implies hy.isUnrestrictedIneqDualFeasible, by linarith⟩

/-- Simultaneous primal–dual attainment for the parametric throughput LP under nonnegative
capacities and box-consistent demand bounds `0 ≤ Δ₁ i ℓ * M`, `Δ₂ i ℓ * M ≤ 0`. -/
theorem exists_isFlowLPOptimal_and_dual_of_feasible {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    (hcE : ∀ j, 0 ≤ cE j) (hcV : ∀ i, 0 ≤ cV i)
    (hΔ₁ : ∀ i ℓ, 0 ≤ Δ₁ i ℓ * M) (hΔ₂ : ∀ i ℓ, Δ₂ i ℓ * M ≤ 0) :
    ∃ X D₁ D₂ d, IsFlowLPOptimal E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧
      IsFlowLPDualFeasible E d ∧ flowLPObj D₁ = flowLPDualObj Δ₁ Δ₂ cE cV M d :=
  exists_isFlowLPOptimal_and_dual_of_nonempty ⟨0, 0, 0, isFlowLPFeasible_zero hcE hcV hΔ₁ hΔ₂⟩

end StrongDuality

/-! ### Momentary and original network specializations -/

section MomentarySpecialization

/-- Momentary network specialization of `\label{thm:LP_sol}`: `(X, D₁, D₂)` is optimal for
`N_M.IsOptimal D M` if and only if it is feasible and admits a dual certificate matching
`flowLPObj D₁`. -/
theorem MomentaryNetwork.isOptimal_iff_exists_dual {N_V N_E N_S : ℕ}
    (N_M : MomentaryNetwork N_V N_E) (D : DemandSet N_V N_S) (M : ℝ)
    (X : Matrix (Fin N_E) (Fin N_S) ℝ) (D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ) :
    N_M.IsOptimal D M X D₁ D₂ ↔
      N_M.IsFeasible D M X D₁ D₂ ∧
        ∃ d : FlowLPDual N_V N_E N_S,
          IsFlowLPDualFeasible (incidenceMatrix N_M.graph) d ∧
          flowLPObj D₁ =
            flowLPDualObj (destIndicator D) (origIndicator D) N_M.capE N_M.capV M d :=
  isFlowLPOptimal_iff_exists_dual (incidenceMatrix N_M.graph) (destIndicator D)
    (origIndicator D) N_M.capE N_M.capV M X D₁ D₂

/-- Primal–dual attainment for any momentary network with nonnegative capacities and `0 ≤ M`. -/
theorem MomentaryNetwork.exists_optimal_and_dual {N_V N_E N_S : ℕ}
    (N_M : MomentaryNetwork N_V N_E) (D : DemandSet N_V N_S) {M : ℝ}
    (hcE : ∀ j, 0 ≤ N_M.capE j) (hcV : ∀ i, 0 ≤ N_M.capV i) (hM : 0 ≤ M) :
    ∃ X D₁ D₂ d, N_M.IsOptimal D M X D₁ D₂ ∧
      IsFlowLPDualFeasible (incidenceMatrix N_M.graph) d ∧
      flowLPObj D₁ =
        flowLPDualObj (destIndicator D) (origIndicator D) N_M.capE N_M.capV M d :=
  exists_isFlowLPOptimal_and_dual_of_feasible (incidenceMatrix N_M.graph) (destIndicator D)
    (origIndicator D) hcE hcV
    (fun i ℓ ↦ mul_nonneg (destIndicator_nonneg D i ℓ) hM)
    (fun i ℓ ↦ mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos D i ℓ) hM)

/-- Every realized moment `N.moment s` of a valid disturbed risk-aware network attains primal
optimality and a matching zero-gap dual certificate for `0 ≤ M`. -/
theorem OriginalNetwork.exists_moment_optimal_and_dual {N_V N_E N_S : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (s : Scenario N.kE N.kV) {M : ℝ} (hM : 0 ≤ M) :
    ∃ X D₁ D₂ d, (N.moment s).IsOptimal N.demands M X D₁ D₂ ∧
      IsFlowLPDualFeasible (incidenceMatrix N.graph) d ∧
      flowLPObj D₁ = flowLPDualObj (destIndicator N.demands) (origIndicator N.demands)
        (N.moment s).capE (N.moment s).capV M d := by
  simpa using MomentaryNetwork.exists_optimal_and_dual (N.moment s) N.demands
    (N.moment_capE_nonneg hN s) (N.moment_capV_nonneg hN s) hM

end MomentarySpecialization

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete primal–dual optimality witness on the undisturbed moment of `twoNodeNetwork` with
`M = 10`, exhibiting an explicit dual certificate `d : FlowLPDual 2 2 2` attaining zero duality gap
`flowLPObj D₁ = flowLPDualObj ... d = 8 = throughput`. -/
theorem twoNodeNetwork_undisturbed_optimal_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j ℓ ↦ if j = ℓ then 4 else 0
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i ℓ ↦ destIndicator twoNodeNetwork.demands i ℓ * 4
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i ℓ ↦ origIndicator twoNodeNetwork.demands i ℓ * 4
    let d : FlowLPDual 2 2 2 :=
      { u1 := Matrix.of fun i ℓ ↦ if i = ℓ then 0 else -1
        u2 := Matrix.of fun j ℓ ↦ if j = ℓ then 0 else 2
        u3 := Matrix.of fun i ℓ ↦ if i = ℓ then 1 else 0
        u4 := Matrix.of fun i ℓ ↦ if i = ℓ then 0 else 1
        u5 := 0, u6 := 0, h1 := fun _ ↦ 1, h2 := fun _ ↦ 0, h3 := fun _ ↦ 0 }
    (twoNodeNetwork.moment .undisturbed).IsOptimal twoNodeNetwork.demands 10 X D₁ D₂ ∧
      IsFlowLPDualFeasible (incidenceMatrix twoNodeNetwork.graph) d ∧
      flowLPObj D₁ = 8 ∧
      flowLPDualObj (destIndicator twoNodeNetwork.demands) (origIndicator twoNodeNetwork.demands)
        (twoNodeNetwork.moment .undisturbed).capE (twoNodeNetwork.moment .undisturbed).capV
        10 d = 8 ∧
      (twoNodeNetwork.moment .undisturbed).throughput twoNodeNetwork.demands 10 = 8 := by
  intro X D₁ D₂ d
  have htail (j : Fin 2) : twoNodeNetwork.graph.src j = j := by fin_cases j <;> rfl
  have hhead (j : Fin 2) : twoNodeNetwork.graph.tgt j = if j = 0 then 1 else 0 := by
    fin_cases j <;> rfl
  have hdest (ℓ : Fin 2) : twoNodeNetwork.demands.dest ℓ = if ℓ = 0 then 1 else 0 := by
    fin_cases ℓ <;> rfl
  have horig (ℓ : Fin 2) : twoNodeNetwork.demands.origin ℓ = ℓ := by fin_cases ℓ <;> rfl
  have hcapE (j : Fin 2) : (twoNodeNetwork.moment .undisturbed).capE j = 4 := by
    fin_cases j <;> rfl
  have hcapV (i : Fin 2) : (twoNodeNetwork.moment .undisturbed).capV i = 10 := by
    fin_cases i <;> rfl
  have hfeas :
      (twoNodeNetwork.moment .undisturbed).IsFeasible twoNodeNetwork.demands 10 X D₁ D₂ := by
    refine ⟨?_, fun j ℓ ↦ by dsimp [X]; split_ifs <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [X, UnitCommitment.rowSum_apply, hcapE], ?_, ?_,
      fun i ℓ ↦ mul_le_mul_of_nonneg_left (by norm_num) (destIndicator_nonneg _ i ℓ),
      fun i ℓ ↦ ?_, fun i ℓ ↦ mul_nonneg (destIndicator_nonneg _ i ℓ) (by norm_num),
      fun i ℓ ↦ mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos _ i ℓ) (by norm_num)⟩
    · ext i ℓ; fin_cases i <;> fin_cases ℓ <;> simp [X, D₁, D₂, Matrix.mul_apply,
        incidenceMatrix_apply, destIndicator_apply, origIndicator_apply, htail, hhead, hdest, horig]
    · intro i; fin_cases i <;> simp [X, UnitCommitment.rowSum_apply, Matrix.mul_apply,
        Fin.sum_univ_two, entryAbs_apply, incidenceMatrix_apply, htail, hhead, hcapV] <;> norm_num
    · ext ℓ; fin_cases ℓ <;> simp [D₁, D₂, Matrix.mulVec, dotProduct, onesVec_apply,
        destIndicator_apply, origIndicator_apply, hdest, horig]
    · dsimp [D₂]; rw [← neg_mul, ← neg_mul]
      exact mul_le_mul_of_nonneg_left (by norm_num) (neg_nonneg.mpr (origIndicator_nonpos _ i ℓ))
  have hd : IsFlowLPDualFeasible (incidenceMatrix twoNodeNetwork.graph) d := by
    refine ⟨?_, ?_, ?_, fun j ℓ ↦ by dsimp [d]; split_ifs <;> norm_num,
      fun i ℓ ↦ by dsimp [d]; split_ifs <;> norm_num,
      fun i ℓ ↦ by dsimp [d]; split_ifs <;> norm_num,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
    · ext j ℓ; fin_cases j <;> fin_cases ℓ <;> simp [d, Matrix.mul_apply, colBroadcast_apply,
        Matrix.mulVec, dotProduct, incidenceMatrix_apply, entryAbs_apply, htail, hhead] <;> norm_num
    · ext i ℓ; fin_cases i <;> fin_cases ℓ <;> simp [d, allOnesMatrix_apply, colBroadcast_apply]
    · ext i ℓ; fin_cases i <;> fin_cases ℓ <;> simp [d, colBroadcast_apply]
  have hobjP : flowLPObj D₁ = 8 := by
    simp [flowLPObj_def, UnitCommitment.grandSum_def, D₁, destIndicator_apply, hdest,
      Fin.sum_univ_two]; norm_num
  have hobjD : flowLPDualObj (destIndicator twoNodeNetwork.demands)
      (origIndicator twoNodeNetwork.demands) (twoNodeNetwork.moment .undisturbed).capE
      (twoNodeNetwork.moment .undisturbed).capV 10 d = 8 := by
    rw [flowLPDualObj_def, trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
    simp [d, dotProduct, Fin.sum_univ_two, hcapE, hcapV, destIndicator_apply,
      origIndicator_apply, hdest, horig]; norm_num
  have hopt : (twoNodeNetwork.moment .undisturbed).IsOptimal twoNodeNetwork.demands 10 X D₁ D₂ :=
    (MomentaryNetwork.isOptimal_iff_exists_dual (twoNodeNetwork.moment .undisturbed)
      twoNodeNetwork.demands 10 X D₁ D₂).mpr ⟨hfeas, d, hd, by linarith⟩
  exact ⟨hopt, hd, hobjP, hobjD, by rw [← hopt.flowLPObj_eq_throughput, hobjP]⟩

/-- Negative separation witness: the zero flow `(0, 0, 0)` is feasible for the undisturbed
moment of `twoNodeNetwork`, yet strictly suboptimal because throughput equals `8`. -/
theorem twoNodeNetwork_undisturbed_zero_not_optimal :
    ¬ (twoNodeNetwork.moment .undisturbed).IsOptimal twoNodeNetwork.demands 10 0 0 0 := by
  intro hopt
  have htp := twoNodeNetwork_undisturbed_optimal_witness.2.2.2.2
  have hzero := hopt.flowLPObj_eq_throughput
  rw [flowLPObj_zero, htp] at hzero; norm_num at hzero

end Witnesses

end Papers.arxiv_2306_05581
