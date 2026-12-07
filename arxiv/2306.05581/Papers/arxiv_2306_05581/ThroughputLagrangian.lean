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

public import Papers.arxiv_2306_05581.BigMAndBilinear
public import Papers.arxiv_2306_05581.Network

/-!
# Throughput Linear Programming Lagrangian and Weak Duality

Formalization of the dual variables, dual feasibility, dual objective, Lagrangian decomposition,
and weak duality for the parametric Urban Air Mobility (UAM)
throughput linear program from Section 3.2 and Appendix A of Wei, Gao, Clarke, and Topcu
(`arXiv:2306.05581v2`).

## Main declarations

- **Dual variables, feasibility, and optimality**: `Papers.arxiv_2306_05581.FlowLPDual`,
  `Papers.arxiv_2306_05581.IsFlowLPDualFeasible`, `Papers.arxiv_2306_05581.flowLPDualObj`,
  `Papers.arxiv_2306_05581.IsFlowLPDualOptimal`.
- **Lagrangian and weak duality**: `Papers.arxiv_2306_05581.flowLagrangian`,
  `Papers.arxiv_2306_05581.flowLagrangian_eq_trace_add`,
  `Papers.arxiv_2306_05581.flowLagrangian_eq_of_dualFeasible`,
  `Papers.arxiv_2306_05581.flowLagrangian_le_neg_flowLPObj`,
  `Papers.arxiv_2306_05581.flowLP_weak_duality`,
  `Papers.arxiv_2306_05581.isFlowLPOptimal_of_eq`,
  `Papers.arxiv_2306_05581.isFlowLPDualOptimal_of_eq`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 3.2 and Appendix A):

- `\label{eq:dual_1}`–`\label{eq:dual_4}`: `Papers.arxiv_2306_05581.FlowLPDual`,
  `Papers.arxiv_2306_05581.IsFlowLPDualFeasible`, and projection lemmas.
- `\label{eq:lagrangian}`–`\label{eq:dual_prob2}` (Appendix A):
  `Papers.arxiv_2306_05581.flowLagrangian`,
  `Papers.arxiv_2306_05581.flowLagrangian_eq_of_dualFeasible`,
  `Papers.arxiv_2306_05581.flowLPDualObj`, `Papers.arxiv_2306_05581.IsFlowLPDualOptimal`.
  Note that Appendix A line 2026 writes `\Delta_1` in place of `\Delta_2` on the `U_4` term of
  the Lagrangian, whereas `\label{eq:dual_prob2}` and `\label{thm:LP_sol}` carry the matching
  `\Delta_2`; the formalization uses `\Delta_2`.
- `\label{eq:zero_duality_gap}`: `Papers.arxiv_2306_05581.flowLP_weak_duality`,
  `Papers.arxiv_2306_05581.isFlowLPOptimal_of_eq`,
  `Papers.arxiv_2306_05581.isFlowLPDualOptimal_of_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Dual variables, feasibility, objective, and optimality -/

section DualDefinitions

/-- Dual variables `(U_1, U_2, U_3, U_4, U_5, U_6, \vec{h}_1, \vec{h}_2, \vec{h}_3)` for the
parametric throughput linear program with `m` nodes, `n` links, and `s` O-D pairs. -/
@[ext]
structure FlowLPDual (m n s : ℕ) where
  /-- Dual multiplier matrix `U_1 \in \mathbb{R}^{m \times s}` for flow conservation
  `EX = D_1 + D_2`. -/
  u1 : Matrix (Fin m) (Fin s) ℝ
  /-- Dual multiplier matrix `U_2 \in \mathbb{R}^{n \times s}` for flow nonnegativity `X \ge 0`. -/
  u2 : Matrix (Fin n) (Fin s) ℝ
  /-- Dual multiplier matrix `U_3 \in \mathbb{R}^{m \times s}` for `D_1 \le \Delta_1 M`. -/
  u3 : Matrix (Fin m) (Fin s) ℝ
  /-- Dual multiplier matrix `U_4 \in \mathbb{R}^{m \times s}` for `-D_2 \le -\Delta_2 M`. -/
  u4 : Matrix (Fin m) (Fin s) ℝ
  /-- Dual multiplier matrix `U_5 \in \mathbb{R}^{m \times s}` for `D_1 \ge 0`. -/
  u5 : Matrix (Fin m) (Fin s) ℝ
  /-- Dual multiplier matrix `U_6 \in \mathbb{R}^{m \times s}` for `D_2 \le 0`. -/
  u6 : Matrix (Fin m) (Fin s) ℝ
  /-- Dual multiplier vector `\vec{h}_1 \in \mathbb{R}^n` for link capacities. -/
  h1 : Fin n → ℝ
  /-- Dual multiplier vector `\vec{h}_2 \in \mathbb{R}^m` for node capacities. -/
  h2 : Fin m → ℝ
  /-- Dual multiplier vector `\vec{h}_3 \in \mathbb{R}^s` for demand balance. -/
  h3 : Fin s → ℝ

/-- Dual feasibility predicate for `d : FlowLPDual m n s` with incidence matrix `E`. -/
def IsFlowLPDualFeasible {m n s : ℕ} (E : Matrix (Fin m) (Fin n) ℝ)
    (d : FlowLPDual m n s) : Prop :=
  Eᵀ * d.u1 - d.u2 + colBroadcast (d.h1 + (entryAbs E)ᵀ *ᵥ d.h2) (Fin s) = 0 ∧
    -(allOnesMatrix (Fin m) (Fin s)) + (colBroadcast d.h3 (Fin m))ᵀ - d.u1 + d.u3 - d.u5 = 0 ∧
    (colBroadcast d.h3 (Fin m))ᵀ - d.u1 - d.u4 + d.u6 = 0 ∧
    (∀ j ℓ, 0 ≤ d.u2 j ℓ) ∧ (∀ i ℓ, 0 ≤ d.u3 i ℓ) ∧ (∀ i ℓ, 0 ≤ d.u4 i ℓ) ∧
    (∀ i ℓ, 0 ≤ d.u5 i ℓ) ∧ (∀ i ℓ, 0 ≤ d.u6 i ℓ) ∧
    (∀ j, 0 ≤ d.h1 j) ∧ (∀ i, 0 ≤ d.h2 i)

lemma isFlowLPDualFeasible_def {m n s : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (d : FlowLPDual m n s) :
    IsFlowLPDualFeasible E d =
      (Eᵀ * d.u1 - d.u2 + colBroadcast (d.h1 + (entryAbs E)ᵀ *ᵥ d.h2) (Fin s) = 0 ∧
        -(allOnesMatrix (Fin m) (Fin s)) + (colBroadcast d.h3 (Fin m))ᵀ - d.u1 + d.u3 - d.u5 = 0 ∧
        (colBroadcast d.h3 (Fin m))ᵀ - d.u1 - d.u4 + d.u6 = 0 ∧
        (∀ j ℓ, 0 ≤ d.u2 j ℓ) ∧ (∀ i ℓ, 0 ≤ d.u3 i ℓ) ∧ (∀ i ℓ, 0 ≤ d.u4 i ℓ) ∧
        (∀ i ℓ, 0 ≤ d.u5 i ℓ) ∧ (∀ i ℓ, 0 ≤ d.u6 i ℓ) ∧
        (∀ j, 0 ≤ d.h1 j) ∧ (∀ i, 0 ≤ d.h2 i)) := rfl

@[simp, grind =]
lemma isFlowLPDualFeasible_iff {m n s : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (d : FlowLPDual m n s) :
    IsFlowLPDualFeasible E d ↔
      Eᵀ * d.u1 - d.u2 + colBroadcast (d.h1 + (entryAbs E)ᵀ *ᵥ d.h2) (Fin s) = 0 ∧
        -(allOnesMatrix (Fin m) (Fin s)) + (colBroadcast d.h3 (Fin m))ᵀ - d.u1 + d.u3 - d.u5 = 0 ∧
        (colBroadcast d.h3 (Fin m))ᵀ - d.u1 - d.u4 + d.u6 = 0 ∧
        (∀ j ℓ, 0 ≤ d.u2 j ℓ) ∧ (∀ i ℓ, 0 ≤ d.u3 i ℓ) ∧ (∀ i ℓ, 0 ≤ d.u4 i ℓ) ∧
        (∀ i ℓ, 0 ≤ d.u5 i ℓ) ∧ (∀ i ℓ, 0 ≤ d.u6 i ℓ) ∧
        (∀ j, 0 ≤ d.h1 j) ∧ (∀ i, 0 ≤ d.h2 i) := Iff.rfl

section DualFeasibleProjections
variable {m n s : ℕ} {E : Matrix (Fin m) (Fin n) ℝ} {d : FlowLPDual m n s}
lemma IsFlowLPDualFeasible.eq_one (hd : IsFlowLPDualFeasible E d) :
    Eᵀ * d.u1 - d.u2 + colBroadcast (d.h1 + (entryAbs E)ᵀ *ᵥ d.h2) (Fin s) = 0 := hd.1
lemma IsFlowLPDualFeasible.eq_two (hd : IsFlowLPDualFeasible E d) :
    -(allOnesMatrix (Fin m) (Fin s)) + (colBroadcast d.h3 (Fin m))ᵀ - d.u1 + d.u3 - d.u5 = 0 :=
  hd.2.1
lemma IsFlowLPDualFeasible.eq_three (hd : IsFlowLPDualFeasible E d) :
    (colBroadcast d.h3 (Fin m))ᵀ - d.u1 - d.u4 + d.u6 = 0 := hd.2.2.1
lemma IsFlowLPDualFeasible.u2_nonneg (hd : IsFlowLPDualFeasible E d) (j : Fin n) (ℓ : Fin s) :
    0 ≤ d.u2 j ℓ := hd.2.2.2.1 j ℓ
lemma IsFlowLPDualFeasible.u3_nonneg (hd : IsFlowLPDualFeasible E d) (i : Fin m) (ℓ : Fin s) :
    0 ≤ d.u3 i ℓ := hd.2.2.2.2.1 i ℓ
lemma IsFlowLPDualFeasible.u4_nonneg (hd : IsFlowLPDualFeasible E d) (i : Fin m) (ℓ : Fin s) :
    0 ≤ d.u4 i ℓ := hd.2.2.2.2.2.1 i ℓ
lemma IsFlowLPDualFeasible.u5_nonneg (hd : IsFlowLPDualFeasible E d) (i : Fin m) (ℓ : Fin s) :
    0 ≤ d.u5 i ℓ := hd.2.2.2.2.2.2.1 i ℓ
lemma IsFlowLPDualFeasible.u6_nonneg (hd : IsFlowLPDualFeasible E d) (i : Fin m) (ℓ : Fin s) :
    0 ≤ d.u6 i ℓ := hd.2.2.2.2.2.2.2.1 i ℓ
lemma IsFlowLPDualFeasible.h1_nonneg (hd : IsFlowLPDualFeasible E d) (j : Fin n) :
    0 ≤ d.h1 j := hd.2.2.2.2.2.2.2.2.1 j
lemma IsFlowLPDualFeasible.h2_nonneg (hd : IsFlowLPDualFeasible E d) (i : Fin m) :
    0 ≤ d.h2 i := hd.2.2.2.2.2.2.2.2.2 i
end DualFeasibleProjections

/-- Dual objective value `\vec{h}_1^T C^{\mathcal{E}} + \vec{h}_2^T C^{\mathcal{V}} +
\mathrm{tr}(U_3^T M \Delta_1) - \mathrm{tr}(U_4^T M \Delta_2)` of the parametric throughput LP. -/
def flowLPDualObj {m n s : ℕ}
    (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ) (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (d : FlowLPDual m n s) : ℝ :=
  dotProduct d.h1 cE + dotProduct d.h2 cV + (d.u3ᵀ * (M • Δ₁)).trace -
    (d.u4ᵀ * (M • Δ₂)).trace

lemma flowLPDualObj_def {m n s : ℕ}
    (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ) (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (d : FlowLPDual m n s) : flowLPDualObj Δ₁ Δ₂ cE cV M d =
      dotProduct d.h1 cE + dotProduct d.h2 cV + (d.u3ᵀ * (M • Δ₁)).trace -
        (d.u4ᵀ * (M • Δ₂)).trace := rfl

/-- Optimality predicate for `d : FlowLPDual m n s` in the dual of the parametric throughput LP. -/
def IsFlowLPDualOptimal {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ) (d : FlowLPDual m n s) : Prop :=
  IsFlowLPDualFeasible E d ∧
    ∀ d', IsFlowLPDualFeasible E d' →
      flowLPDualObj Δ₁ Δ₂ cE cV M d ≤ flowLPDualObj Δ₁ Δ₂ cE cV M d'

lemma isFlowLPDualOptimal_def {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ) (d : FlowLPDual m n s) :
    IsFlowLPDualOptimal E Δ₁ Δ₂ cE cV M d = (IsFlowLPDualFeasible E d ∧
      ∀ d', IsFlowLPDualFeasible E d' →
        flowLPDualObj Δ₁ Δ₂ cE cV M d ≤ flowLPDualObj Δ₁ Δ₂ cE cV M d') := rfl

@[simp, grind =]
lemma isFlowLPDualOptimal_iff {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ) (d : FlowLPDual m n s) :
    IsFlowLPDualOptimal E Δ₁ Δ₂ cE cV M d ↔ IsFlowLPDualFeasible E d ∧
      ∀ d', IsFlowLPDualFeasible E d' →
        flowLPDualObj Δ₁ Δ₂ cE cV M d ≤ flowLPDualObj Δ₁ Δ₂ cE cV M d' := Iff.rfl

end DualDefinitions

/-! ### Lagrangian decomposition and weak duality -/

section LagrangianAndWeakDuality

/-- The Lagrangian `\mathcal{L}(X, D_1, D_2, U_1, \dots, U_6, \vec{h}_1, \vec{h}_2, \vec{h}_3)`
for the parametric throughput linear program. -/
def flowLagrangian {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ)
    (d : FlowLPDual m n s) : ℝ :=
  -dotProduct (onesVec s) (D₁ᵀ *ᵥ onesVec m) + (d.u1ᵀ * (E * X)).trace - (d.u1ᵀ * D₁).trace -
    (d.u1ᵀ * D₂).trace - (d.u2ᵀ * X).trace + dotProduct d.h1 (X *ᵥ onesVec s - cE) +
    dotProduct d.h2 ((entryAbs E * X) *ᵥ onesVec s - cV) + dotProduct d.h3 (D₁ᵀ *ᵥ onesVec m) +
    dotProduct d.h3 (D₂ᵀ *ᵥ onesVec m) + (d.u3ᵀ * D₁).trace - (d.u3ᵀ * (M • Δ₁)).trace -
    (d.u4ᵀ * D₂).trace + (d.u4ᵀ * (M • Δ₂)).trace - (d.u5ᵀ * D₁).trace + (d.u6ᵀ * D₂).trace

lemma flowLagrangian_def {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ)
    (d : FlowLPDual m n s) : flowLagrangian E Δ₁ Δ₂ cE cV M X D₁ D₂ d =
      -dotProduct (onesVec s) (D₁ᵀ *ᵥ onesVec m) + (d.u1ᵀ * (E * X)).trace -
        (d.u1ᵀ * D₁).trace - (d.u1ᵀ * D₂).trace - (d.u2ᵀ * X).trace +
        dotProduct d.h1 (X *ᵥ onesVec s - cE) +
        dotProduct d.h2 ((entryAbs E * X) *ᵥ onesVec s - cV) +
        dotProduct d.h3 (D₁ᵀ *ᵥ onesVec m) + dotProduct d.h3 (D₂ᵀ *ᵥ onesVec m) +
        (d.u3ᵀ * D₁).trace - (d.u3ᵀ * (M • Δ₁)).trace - (d.u4ᵀ * D₂).trace +
        (d.u4ᵀ * (M • Δ₂)).trace - (d.u5ᵀ * D₁).trace + (d.u6ᵀ * D₂).trace := rfl

private lemma trace_transpose_mul_eq_sum {m s : ℕ} (A B : Matrix (Fin m) (Fin s) ℝ) :
    (Aᵀ * B).trace = ∑ i : Fin m, ∑ ℓ : Fin s, A i ℓ * B i ℓ := by
  rw [trace_transpose_mul_eq_grandSum_hadamard, UnitCommitment.grandSum_def]
  simp [Matrix.hadamard_apply]

private lemma trace_transpose_colBroadcast_mul {n s : ℕ} (v : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) :
    ((colBroadcast v (Fin s))ᵀ * X).trace = dotProduct v (X *ᵥ onesVec s) := by
  rw [trace_transpose_mul_eq_sum]
  simp only [colBroadcast_apply, dotProduct, Matrix.mulVec, onesVec_apply, mul_one, Finset.mul_sum]

private lemma trace_colBroadcast_transpose_mul {m s : ℕ} (h : Fin s → ℝ)
    (D : Matrix (Fin m) (Fin s) ℝ) :
    (((colBroadcast h (Fin m))ᵀ)ᵀ * D).trace = dotProduct h (Dᵀ *ᵥ onesVec m) := by
  rw [trace_transpose_mul_eq_sum, Finset.sum_comm]
  simp only [Matrix.transpose_apply, colBroadcast_apply, dotProduct, Matrix.mulVec,
    onesVec_apply, mul_one, Finset.mul_sum]

private lemma trace_transpose_allOnesMatrix_mul {m s : ℕ} (D : Matrix (Fin m) (Fin s) ℝ) :
    ((allOnesMatrix (Fin m) (Fin s))ᵀ * D).trace = dotProduct (onesVec s) (Dᵀ *ᵥ onesVec m) := by
  rw [trace_transpose_mul_eq_sum, Finset.sum_comm]
  simp only [allOnesMatrix_apply, one_mul, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    onesVec_apply, mul_one]

private lemma trace_transpose_mul_nonneg {m s : ℕ} {A B : Matrix (Fin m) (Fin s) ℝ}
    (hA : ∀ i ℓ, 0 ≤ A i ℓ) (hB : ∀ i ℓ, 0 ≤ B i ℓ) : 0 ≤ (Aᵀ * B).trace := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hA i ℓ) (hB i ℓ)

private lemma trace_transpose_mul_nonpos {m s : ℕ} {A B : Matrix (Fin m) (Fin s) ℝ}
    (hA : ∀ i ℓ, 0 ≤ A i ℓ) (hB : ∀ i ℓ, B i ℓ ≤ 0) : (Aᵀ * B).trace ≤ 0 := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun ℓ _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hA i ℓ) (hB i ℓ)

/-- Decomposition of `flowLagrangian` into the primal-variable trace inner products with the
three dual stationarity residuals minus `flowLPDualObj`. -/
theorem flowLagrangian_eq_trace_add {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ)
    (d : FlowLPDual m n s) : flowLagrangian E Δ₁ Δ₂ cE cV M X D₁ D₂ d =
      ((Eᵀ * d.u1 - d.u2 + colBroadcast (d.h1 + (entryAbs E)ᵀ *ᵥ d.h2) (Fin s))ᵀ * X).trace +
        ((-(allOnesMatrix (Fin m) (Fin s)) + (colBroadcast d.h3 (Fin m))ᵀ - d.u1 + d.u3 -
          d.u5)ᵀ * D₁).trace +
        (((colBroadcast d.h3 (Fin m))ᵀ - d.u1 - d.u4 + d.u6)ᵀ * D₂).trace -
        flowLPDualObj Δ₁ Δ₂ cE cV M d := by
  have hX_E : ((Eᵀ * d.u1)ᵀ * X).trace = (d.u1ᵀ * (E * X)).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hcb_split : colBroadcast (d.h1 + (entryAbs E)ᵀ *ᵥ d.h2) (Fin s) =
      colBroadcast d.h1 (Fin s) + colBroadcast ((entryAbs E)ᵀ *ᵥ d.h2) (Fin s) := by
    ext j ℓ; simp [colBroadcast_apply]
  have hX_h2 : dotProduct ((entryAbs E)ᵀ *ᵥ d.h2) (X *ᵥ onesVec s) =
      dotProduct d.h2 ((entryAbs E * X) *ᵥ onesVec s) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  rw [flowLagrangian_def, flowLPDualObj_def, hcb_split]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.add_mul,
    Matrix.sub_mul, Matrix.neg_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
  rw [hX_E, trace_transpose_colBroadcast_mul, trace_transpose_colBroadcast_mul, hX_h2,
    trace_transpose_allOnesMatrix_mul, trace_colBroadcast_transpose_mul,
    trace_colBroadcast_transpose_mul, dotProduct_sub, dotProduct_sub]
  ring

/-- When `d` is dual feasible, `flowLagrangian` is independent of `(X, D₁, D₂)` and equals
`-flowLPDualObj Δ₁ Δ₂ cE cV M d`. -/
theorem flowLagrangian_eq_of_dualFeasible {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ)
    {d : FlowLPDual m n s} (hd : IsFlowLPDualFeasible E d) :
    flowLagrangian E Δ₁ Δ₂ cE cV M X D₁ D₂ d = -flowLPDualObj Δ₁ Δ₂ cE cV M d := by
  rw [flowLagrangian_eq_trace_add, hd.eq_one, hd.eq_two, hd.eq_three]; simp

/-- When `(X, D₁, D₂)` is primal feasible and `d` is dual feasible, the Lagrangian is bounded
above by `-flowLPObj D₁`. -/
theorem flowLagrangian_le_neg_flowLPObj {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {D₁ D₂ : Matrix (Fin m) (Fin s) ℝ}
    {d : FlowLPDual m n s}
    (hP : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) (hd : IsFlowLPDualFeasible E d) :
    flowLagrangian E Δ₁ Δ₂ cE cV M X D₁ D₂ d ≤ -flowLPObj D₁ := by
  rw [flowLagrangian_def, flowLPObj_eq_dotProduct_onesVec]
  have hcons : (d.u1ᵀ * (E * X)).trace - (d.u1ᵀ * D₁).trace - (d.u1ᵀ * D₂).trace = 0 := by
    rw [hP.flow_conservation, Matrix.mul_add, Matrix.trace_add]; ring
  have hu2 : 0 ≤ (d.u2ᵀ * X).trace := trace_transpose_mul_nonneg hd.u2_nonneg hP.flow_nonneg
  have hh1 : dotProduct d.h1 (X *ᵥ onesVec s - cE) ≤ 0 := Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hd.h1_nonneg j) (by
      simp only [Pi.sub_apply, sub_nonpos, ← rowSum_eq_mulVec_onesVec]; exact hP.link_cap j)
  have hh2 : dotProduct d.h2 ((entryAbs E * X) *ᵥ onesVec s - cV) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hd.h2_nonneg i) (by
      simp only [Pi.sub_apply, sub_nonpos, ← rowSum_eq_mulVec_onesVec]; exact hP.node_cap i)
  have hbal : dotProduct d.h3 (D₁ᵀ *ᵥ onesVec m) + dotProduct d.h3 (D₂ᵀ *ᵥ onesVec m) = 0 := by
    rw [hP.demand_balance, dotProduct_neg]; ring
  have hu3 : (d.u3ᵀ * D₁).trace - (d.u3ᵀ * (M • Δ₁)).trace ≤ 0 := by
    have hdiff : (d.u3ᵀ * (D₁ - M • Δ₁)).trace ≤ 0 := trace_transpose_mul_nonpos hd.u3_nonneg
      fun i ℓ ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_comm M]
        exact sub_nonpos.mpr (hP.dest_le i ℓ)
    simpa [Matrix.mul_sub, Matrix.trace_sub] using hdiff
  have hu4 : -(d.u4ᵀ * D₂).trace + (d.u4ᵀ * (M • Δ₂)).trace ≤ 0 := by
    have hdiff : (d.u4ᵀ * (M • Δ₂ - D₂)).trace ≤ 0 := trace_transpose_mul_nonpos hd.u4_nonneg
      fun i ℓ ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_comm M]
        linarith [hP.orig_le i ℓ]
    simpa [Matrix.mul_sub, Matrix.trace_sub] using hdiff
  have hu5 : 0 ≤ (d.u5ᵀ * D₁).trace := trace_transpose_mul_nonneg hd.u5_nonneg hP.dest_nonneg
  have hu6 : (d.u6ᵀ * D₂).trace ≤ 0 := trace_transpose_mul_nonpos hd.u6_nonneg hP.orig_nonpos
  linarith

/-- **Weak duality** for the parametric throughput LP: every primal feasible objective value
`flowLPObj D₁` is at most every dual feasible objective value `flowLPDualObj Δ₁ Δ₂ cE cV M d`. -/
theorem flowLP_weak_duality {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {D₁ D₂ : Matrix (Fin m) (Fin s) ℝ}
    {d : FlowLPDual m n s}
    (hP : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) (hd : IsFlowLPDualFeasible E d) :
    flowLPObj D₁ ≤ flowLPDualObj Δ₁ Δ₂ cE cV M d := by
  have h1 := flowLagrangian_le_neg_flowLPObj hP hd
  rw [flowLagrangian_eq_of_dualFeasible Δ₁ Δ₂ cE cV M X D₁ D₂ hd] at h1; linarith

/-- Zero duality gap certifies primal optimality in the parametric throughput LP. -/
theorem isFlowLPOptimal_of_eq {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {D₁ D₂ : Matrix (Fin m) (Fin s) ℝ} {d : FlowLPDual m n s}
    (hP : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) (hd : IsFlowLPDualFeasible E d)
    (hEq : flowLPObj D₁ = flowLPDualObj Δ₁ Δ₂ cE cV M d) :
    IsFlowLPOptimal E Δ₁ Δ₂ cE cV M X D₁ D₂ :=
  ⟨hP, fun _ _ _ hP' ↦ (flowLP_weak_duality hP' hd).trans_eq hEq.symm⟩

/-- Zero duality gap certifies dual optimality in the parametric throughput LP. -/
theorem isFlowLPDualOptimal_of_eq {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {D₁ D₂ : Matrix (Fin m) (Fin s) ℝ} {d : FlowLPDual m n s}
    (hP : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) (hd : IsFlowLPDualFeasible E d)
    (hEq : flowLPObj D₁ = flowLPDualObj Δ₁ Δ₂ cE cV M d) :
    IsFlowLPDualOptimal E Δ₁ Δ₂ cE cV M d :=
  ⟨hd, fun _ hd' ↦ hEq.symm.trans_le (flowLP_weak_duality hP hd')⟩

end LagrangianAndWeakDuality

end Papers.arxiv_2306_05581
