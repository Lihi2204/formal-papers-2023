module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v1), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2306_05581.NetworkModel

/-!
# Risk-Aware Urban Air Mobility Parametric Flow Linear Program

Formalization of the parametric throughput linear program (`IsFlowLPFeasible`, `flowLPObj`,
`flowLPThroughput`, `IsFlowLPOptimal`), basic feasibility and boundedness properties, and the
demand-constraint equivalence (`D_constr_iff_exists_fulfilled` and
`D_constr_iff_exists_fulfilled_padZeroRows`) from Section 3.2 of Wei, Gao, Clarke, and Topcu
(`arXiv:2306.05581v1`).

The foundational matrix notation, directed network graph, demand indicators, disturbance model,
and momentary network definitions live in `Papers.arxiv_2306_05581.NetworkModel`. Large-`M`
redundancy, momentary network specialization, and concrete witnesses live in
`Papers.arxiv_2306_05581.Network`.

## Main declarations

- **Parametric flow LP formulation and basic properties**:
  `Papers.arxiv_2306_05581.IsFlowLPFeasible`, `Papers.arxiv_2306_05581.flowLPObj`,
  `Papers.arxiv_2306_05581.flowLPObj_eq_dotProduct_onesVec`,
  `Papers.arxiv_2306_05581.flowLPThroughput`, `Papers.arxiv_2306_05581.IsFlowLPOptimal`,
  `Papers.arxiv_2306_05581.isFlowLPFeasible_zero`,
  `Papers.arxiv_2306_05581.flowLPObj_le_of_isFlowLPFeasible`,
  `Papers.arxiv_2306_05581.bddAbove_flowLPThroughputSet`,
  `Papers.arxiv_2306_05581.flowLPThroughput_nonneg`,
  `Papers.arxiv_2306_05581.IsFlowLPFeasible.flowLPObj_le_flowLPThroughput`,
  `Papers.arxiv_2306_05581.IsFlowLPOptimal.flowLPObj_eq_flowLPThroughput`.
- **Fulfilled-demand equivalence**:
  `Papers.arxiv_2306_05581.D_constr_iff_exists_fulfilled_padZeroRows`,
  `Papers.arxiv_2306_05581.D_constr_iff_exists_fulfilled`,
  `Papers.arxiv_2306_05581.flowLPObj_eq_sum_fulfilled_padZeroRows`,
  `Papers.arxiv_2306_05581.flowLPObj_eq_sum_fulfilled`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 3.2):

- `\label{eq:n2D}`–`\label{eq:flow_cons}`, `\label{eq:tp_mat}`:
  `IsFlowLPFeasible`, `flowLPObj`, `flowLPThroughput`, `IsFlowLPOptimal`,
  `D_constr_iff_exists_fulfilled`, `D_constr_iff_exists_fulfilled_padZeroRows`,
  `flowLPObj_eq_sum_fulfilled`, `flowLPObj_eq_sum_fulfilled_padZeroRows`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Parametric flow LP and fulfilled-demand equivalence -/

section FlowLP

/-- Feasibility predicate for the parametric flow LP with incidence matrix `E`, indicator
matrices `Δ₁, Δ₂`, link capacities `cE`, node capacities `cV`, and demand upper bound `M`. -/
def IsFlowLPFeasible {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ)
    (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ)
    (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) : Prop :=
  E * X = D₁ + D₂ ∧ (∀ j ℓ, 0 ≤ X j ℓ) ∧
    (∀ j, UnitCommitment.rowSum X j ≤ cE j) ∧
    (∀ i, UnitCommitment.rowSum (entryAbs E * X) i ≤ cV i) ∧
    D₁ᵀ *ᵥ onesVec m = -(D₂ᵀ *ᵥ onesVec m) ∧
    (∀ i ℓ, D₁ i ℓ ≤ Δ₁ i ℓ * M) ∧ (∀ i ℓ, -D₂ i ℓ ≤ -(Δ₂ i ℓ * M)) ∧
    (∀ i ℓ, 0 ≤ D₁ i ℓ) ∧ (∀ i ℓ, D₂ i ℓ ≤ 0)

lemma isFlowLPFeasible_def {m n s : ℕ} (E : Matrix (Fin m) (Fin n) ℝ)
    (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ) (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) :
    IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ =
      (E * X = D₁ + D₂ ∧ (∀ j ℓ, 0 ≤ X j ℓ) ∧ (∀ j, UnitCommitment.rowSum X j ≤ cE j) ∧
        (∀ i, UnitCommitment.rowSum (entryAbs E * X) i ≤ cV i) ∧
        D₁ᵀ *ᵥ onesVec m = -(D₂ᵀ *ᵥ onesVec m) ∧ (∀ i ℓ, D₁ i ℓ ≤ Δ₁ i ℓ * M) ∧
        (∀ i ℓ, -D₂ i ℓ ≤ -(Δ₂ i ℓ * M)) ∧ (∀ i ℓ, 0 ≤ D₁ i ℓ) ∧ (∀ i ℓ, D₂ i ℓ ≤ 0)) := rfl

lemma isFlowLPFeasible_iff {m n s : ℕ} (E : Matrix (Fin m) (Fin n) ℝ)
    (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ) (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) :
    IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ↔
      E * X = D₁ + D₂ ∧ (∀ j ℓ, 0 ≤ X j ℓ) ∧ (∀ j, UnitCommitment.rowSum X j ≤ cE j) ∧
        (∀ i, UnitCommitment.rowSum (entryAbs E * X) i ≤ cV i) ∧
        D₁ᵀ *ᵥ onesVec m = -(D₂ᵀ *ᵥ onesVec m) ∧ (∀ i ℓ, D₁ i ℓ ≤ Δ₁ i ℓ * M) ∧
        (∀ i ℓ, -D₂ i ℓ ≤ -(Δ₂ i ℓ * M)) ∧ (∀ i ℓ, 0 ≤ D₁ i ℓ) ∧ (∀ i ℓ, D₂ i ℓ ≤ 0) := Iff.rfl

section FeasibleProjections
variable {m n s : ℕ} {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
  {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ} {X : Matrix (Fin n) (Fin s) ℝ}
  {D₁ D₂ : Matrix (Fin m) (Fin s) ℝ}
lemma IsFlowLPFeasible.flow_conservation (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) :
    E * X = D₁ + D₂ := h.1
lemma IsFlowLPFeasible.flow_nonneg (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂)
    (j : Fin n) (ℓ : Fin s) : 0 ≤ X j ℓ := h.2.1 j ℓ
lemma IsFlowLPFeasible.link_cap (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) (j : Fin n) :
    UnitCommitment.rowSum X j ≤ cE j := h.2.2.1 j
lemma IsFlowLPFeasible.node_cap (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) (i : Fin m) :
    UnitCommitment.rowSum (entryAbs E * X) i ≤ cV i := h.2.2.2.1 i
lemma IsFlowLPFeasible.demand_balance (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) :
    D₁ᵀ *ᵥ onesVec m = -(D₂ᵀ *ᵥ onesVec m) := h.2.2.2.2.1
lemma IsFlowLPFeasible.dest_le (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂)
    (i : Fin m) (ℓ : Fin s) : D₁ i ℓ ≤ Δ₁ i ℓ * M := h.2.2.2.2.2.1 i ℓ
lemma IsFlowLPFeasible.orig_le (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂)
    (i : Fin m) (ℓ : Fin s) : -D₂ i ℓ ≤ -(Δ₂ i ℓ * M) := h.2.2.2.2.2.2.1 i ℓ
lemma IsFlowLPFeasible.dest_nonneg (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂)
    (i : Fin m) (ℓ : Fin s) : 0 ≤ D₁ i ℓ := h.2.2.2.2.2.2.2.1 i ℓ
lemma IsFlowLPFeasible.orig_nonpos (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂)
    (i : Fin m) (ℓ : Fin s) : D₂ i ℓ ≤ 0 := h.2.2.2.2.2.2.2.2 i ℓ
end FeasibleProjections

/-- The objective value `\mathrm{grandSum}(D_1)` of the throughput LP. -/
def flowLPObj {m s : ℕ} (D₁ : Matrix (Fin m) (Fin s) ℝ) : ℝ :=
  UnitCommitment.grandSum D₁

lemma flowLPObj_def {m s : ℕ} (D₁ : Matrix (Fin m) (Fin s) ℝ) :
    flowLPObj D₁ = UnitCommitment.grandSum D₁ := rfl

@[simp]
lemma flowLPObj_zero {m s : ℕ} : flowLPObj (0 : Matrix (Fin m) (Fin s) ℝ) = 0 := by
  simp [flowLPObj_def]

/-- The throughput LP objective equals `\mathbf{1}_s^T D_1^T \mathbf{1}_m`. -/
theorem flowLPObj_eq_dotProduct_onesVec {m s : ℕ} (D₁ : Matrix (Fin m) (Fin s) ℝ) :
    flowLPObj D₁ = dotProduct (onesVec s) (D₁ᵀ *ᵥ onesVec m) :=
  grandSum_eq_dotProduct_onesVec D₁

/-- The optimal value (throughput) of the parametric flow LP. -/
noncomputable def flowLPThroughput {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ X D₁ D₂, IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧ flowLPObj D₁ = val}

lemma flowLPThroughput_def {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ) :
    flowLPThroughput E Δ₁ Δ₂ cE cV M =
      sSup {val : ℝ | ∃ X D₁ D₂, IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧ flowLPObj D₁ = val} :=
  rfl

/-- Optimality predicate for `(X, D₁, D₂)` in the parametric flow LP. -/
def IsFlowLPOptimal {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) : Prop :=
  IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧
    ∀ X' D'₁ D'₂, IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X' D'₁ D'₂ →
      flowLPObj D'₁ ≤ flowLPObj D₁

lemma isFlowLPOptimal_def {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) :
    IsFlowLPOptimal E Δ₁ Δ₂ cE cV M X D₁ D₂ =
      (IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧
        ∀ X' D'₁ D'₂, IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X' D'₁ D'₂ →
          flowLPObj D'₁ ≤ flowLPObj D₁) := rfl

lemma isFlowLPOptimal_iff {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (D₁ D₂ : Matrix (Fin m) (Fin s) ℝ) :
    IsFlowLPOptimal E Δ₁ Δ₂ cE cV M X D₁ D₂ ↔
      IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧
        ∀ X' D'₁ D'₂, IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X' D'₁ D'₂ →
          flowLPObj D'₁ ≤ flowLPObj D₁ := Iff.rfl

/-- The zero triple `(0, 0, 0)` is feasible whenever capacities are nonnegative and the upper
bounds satisfy `0 ≤ Δ₁ i ℓ * M` and `Δ₂ i ℓ * M ≤ 0`. -/
theorem isFlowLPFeasible_zero {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    (hcE : ∀ j, 0 ≤ cE j) (hcV : ∀ i, 0 ≤ cV i)
    (hΔ₁ : ∀ i ℓ, 0 ≤ Δ₁ i ℓ * M) (hΔ₂ : ∀ i ℓ, Δ₂ i ℓ * M ≤ 0) :
    IsFlowLPFeasible E Δ₁ Δ₂ cE cV M 0 0 0 := by
  refine ⟨by simp, fun _ _ ↦ le_rfl, fun j ↦ by simpa using hcE j,
    fun i ↦ by simpa using hcV i, by simp, hΔ₁,
    fun i ℓ ↦ by simpa using neg_nonneg.mpr (hΔ₂ i ℓ),
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Every feasible solution `(X, D₁, D₂)` satisfies `flowLPObj D₁ ≤ M * grandSum Δ₁`. -/
theorem flowLPObj_le_of_isFlowLPFeasible {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {D₁ D₂ : Matrix (Fin m) (Fin s) ℝ}
    (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) :
    flowLPObj D₁ ≤ M * UnitCommitment.grandSum Δ₁ := by
  have hsum :
      UnitCommitment.grandSum D₁ ≤ UnitCommitment.grandSum (Matrix.of fun i ℓ ↦ Δ₁ i ℓ * M) :=
    UnitCommitment.grandSum_mono fun i ℓ ↦ h.dest_le i ℓ
  have hmul : UnitCommitment.grandSum (Matrix.of fun i ℓ ↦ Δ₁ i ℓ * M) =
      M * UnitCommitment.grandSum Δ₁ := by
    simp only [UnitCommitment.grandSum_def, Matrix.of_apply, ← Finset.sum_mul, mul_comm M]
  rw [flowLPObj_def, ← hmul]
  exact hsum

/-- The set of feasible objective values of the parametric flow LP is bounded above. -/
theorem bddAbove_flowLPThroughputSet {m n s : ℕ}
    (E : Matrix (Fin m) (Fin n) ℝ) (Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ)
    (cE : Fin n → ℝ) (cV : Fin m → ℝ) (M : ℝ) :
    BddAbove {val : ℝ | ∃ X D₁ D₂, IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂ ∧ flowLPObj D₁ = val} :=
  ⟨M * UnitCommitment.grandSum Δ₁, by
    rintro _ ⟨X, D₁, D₂, h, rfl⟩
    exact flowLPObj_le_of_isFlowLPFeasible h⟩

/-- The throughput `flowLPThroughput` is nonnegative whenever `(0, 0, 0)` is feasible. -/
theorem flowLPThroughput_nonneg {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    (hcE : ∀ j, 0 ≤ cE j) (hcV : ∀ i, 0 ≤ cV i)
    (hΔ₁ : ∀ i ℓ, 0 ≤ Δ₁ i ℓ * M) (hΔ₂ : ∀ i ℓ, Δ₂ i ℓ * M ≤ 0) :
    0 ≤ flowLPThroughput E Δ₁ Δ₂ cE cV M := by
  rw [flowLPThroughput_def]
  exact le_csSup (bddAbove_flowLPThroughputSet E Δ₁ Δ₂ cE cV M)
    ⟨0, 0, 0, isFlowLPFeasible_zero hcE hcV hΔ₁ hΔ₂, flowLPObj_zero⟩

/-- Any feasible solution has objective value at most `flowLPThroughput`. -/
theorem IsFlowLPFeasible.flowLPObj_le_flowLPThroughput {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {D₁ D₂ : Matrix (Fin m) (Fin s) ℝ}
    (h : IsFlowLPFeasible E Δ₁ Δ₂ cE cV M X D₁ D₂) :
    flowLPObj D₁ ≤ flowLPThroughput E Δ₁ Δ₂ cE cV M :=
  le_csSup (bddAbove_flowLPThroughputSet E Δ₁ Δ₂ cE cV M) ⟨X, D₁, D₂, h, rfl⟩

/-- Any optimal solution `(X, D₁, D₂)` achieves objective value equal to `flowLPThroughput`. -/
theorem IsFlowLPOptimal.flowLPObj_eq_flowLPThroughput {m n s : ℕ}
    {E : Matrix (Fin m) (Fin n) ℝ} {Δ₁ Δ₂ : Matrix (Fin m) (Fin s) ℝ}
    {cE : Fin n → ℝ} {cV : Fin m → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin s) ℝ} {D₁ D₂ : Matrix (Fin m) (Fin s) ℝ}
    (hopt : IsFlowLPOptimal E Δ₁ Δ₂ cE cV M X D₁ D₂) :
    flowLPObj D₁ = flowLPThroughput E Δ₁ Δ₂ cE cV M := by
  apply le_antisymm hopt.1.flowLPObj_le_flowLPThroughput
  refine csSup_le ⟨flowLPObj D₁, X, D₁, D₂, hopt.1, rfl⟩ ?_
  rintro _ ⟨X', D'₁, D'₂, h', rfl⟩
  exact hopt.2 X' D'₁ D'₂ h'

private lemma padZeroRows_destIndicator_eq_zero_of_ne {N_V m₁ N_S : ℕ}
    (D : DemandSet N_V N_S) {i : Fin (N_V + m₁)} {ℓ : Fin N_S}
    (hi : i ≠ Fin.castAdd m₁ (D.dest ℓ)) :
    padZeroRows m₁ (destIndicator D) i ℓ = 0 := by
  simp only [padZeroRows_apply, destIndicator_apply]
  split_ifs with hlt heq
  · exfalso; exact hi (Fin.ext (by simp [heq]))
  · rfl
  · rfl

private lemma padZeroRows_origIndicator_eq_zero_of_ne {N_V m₁ N_S : ℕ}
    (D : DemandSet N_V N_S) {i : Fin (N_V + m₁)} {ℓ : Fin N_S}
    (hi : i ≠ Fin.castAdd m₁ (D.origin ℓ)) :
    padZeroRows m₁ (origIndicator D) i ℓ = 0 := by
  simp only [padZeroRows_apply, origIndicator_apply]
  split_ifs with hlt heq
  · exfalso; exact hi (Fin.ext (by simp [heq]))
  · rfl
  · rfl

/-- Exact equivalence between the matrix demand constraints (with vertical zero padding `m₁`)
and existence of a fulfilled demand vector `n : Fin N_S → ℝ` bounded in `[0, M]`. -/
theorem D_constr_iff_exists_fulfilled_padZeroRows {N_V m₁ N_S : ℕ}
    (D : DemandSet N_V N_S) (M : ℝ)
    (D₁ D₂ : Matrix (Fin (N_V + m₁)) (Fin N_S) ℝ) :
    (D₁ᵀ *ᵥ onesVec (N_V + m₁) = -(D₂ᵀ *ᵥ onesVec (N_V + m₁)) ∧
        (∀ i ℓ, D₁ i ℓ ≤ padZeroRows m₁ (destIndicator D) i ℓ * M) ∧
        (∀ i ℓ, -D₂ i ℓ ≤ -(padZeroRows m₁ (origIndicator D) i ℓ * M)) ∧
        (∀ i ℓ, 0 ≤ D₁ i ℓ) ∧
        (∀ i ℓ, D₂ i ℓ ≤ 0)) ↔
      ∃ n : Fin N_S → ℝ, (∀ ℓ, 0 ≤ n ℓ ∧ n ℓ ≤ M) ∧
        (∀ i ℓ, D₁ i ℓ = padZeroRows m₁ (destIndicator D) i ℓ * n ℓ) ∧
        (∀ i ℓ, D₂ i ℓ = padZeroRows m₁ (origIndicator D) i ℓ * n ℓ) := by
  constructor
  · rintro ⟨hbal, hD₁le, hD₂le, hD₁ge, hD₂le0⟩
    refine ⟨fun ℓ ↦ D₁ (Fin.castAdd m₁ (D.dest ℓ)) ℓ, ?_, ?_, ?_⟩
    · intro ℓ
      refine ⟨hD₁ge _ ℓ, ?_⟩
      have h := hD₁le (Fin.castAdd m₁ (D.dest ℓ)) ℓ
      simp only [padZeroRows_castAdd, destIndicator_apply] at h
      simpa using h
    · intro i ℓ
      by_cases hi : i = Fin.castAdd m₁ (D.dest ℓ)
      · subst hi; simp [destIndicator_apply]
      · have hz := padZeroRows_destIndicator_eq_zero_of_ne D hi
        have hle0 := hD₁le i ℓ
        rw [hz, zero_mul] at hle0
        rw [le_antisymm hle0 (hD₁ge i ℓ), hz, zero_mul]
    · intro i ℓ
      have hD₁col : (D₁ᵀ *ᵥ onesVec (N_V + m₁)) ℓ = D₁ (Fin.castAdd m₁ (D.dest ℓ)) ℓ := by
        rw [← colSum_eq_transpose_mulVec_onesVec, UnitCommitment.colSum_apply]
        refine Finset.sum_eq_single (Fin.castAdd m₁ (D.dest ℓ)) ?_
          (fun hm ↦ False.elim (hm (Finset.mem_univ _)))
        intro r _ hne
        have hz := padZeroRows_destIndicator_eq_zero_of_ne D hne
        have hle0 := hD₁le r ℓ
        rw [hz, zero_mul] at hle0
        exact le_antisymm hle0 (hD₁ge r ℓ)
      have hD₂col :
          (-(D₂ᵀ *ᵥ onesVec (N_V + m₁))) ℓ = -D₂ (Fin.castAdd m₁ (D.origin ℓ)) ℓ := by
        rw [Pi.neg_apply, ← colSum_eq_transpose_mulVec_onesVec, UnitCommitment.colSum_apply]
        congr 1
        refine Finset.sum_eq_single (Fin.castAdd m₁ (D.origin ℓ)) ?_
          (fun hm ↦ False.elim (hm (Finset.mem_univ _)))
        intro r _ hne
        have hz := padZeroRows_origIndicator_eq_zero_of_ne D hne
        have hge0 := hD₂le r ℓ
        rw [hz, zero_mul, neg_zero] at hge0
        exact le_antisymm (hD₂le0 r ℓ) (by linarith)
      have hbal_ℓ := congr_fun hbal ℓ
      rw [hD₁col, hD₂col] at hbal_ℓ
      by_cases hi : i = Fin.castAdd m₁ (D.origin ℓ)
      · subst hi
        simp only [padZeroRows_castAdd, origIndicator_apply, ↓reduceIte, neg_one_mul]
        linarith
      · have hz := padZeroRows_origIndicator_eq_zero_of_ne D hi
        have hge0 := hD₂le i ℓ
        rw [hz, zero_mul, neg_zero] at hge0
        rw [le_antisymm (hD₂le0 i ℓ) (by linarith), hz, zero_mul]
  · rintro ⟨n, hn, hD₁, hD₂⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext ℓ
      rw [Pi.neg_apply, ← colSum_eq_transpose_mulVec_onesVec, ← colSum_eq_transpose_mulVec_onesVec,
        UnitCommitment.colSum_apply, UnitCommitment.colSum_apply]
      have h1 : ∑ i : Fin (N_V + m₁), D₁ i ℓ = n ℓ := by
        simp_rw [hD₁, ← Finset.sum_mul]
        have hcs : ∑ i : Fin (N_V + m₁), padZeroRows m₁ (destIndicator D) i ℓ = 1 := by
          simpa [UnitCommitment.colSum_apply, onesVec_apply] using
            congr_fun (colSum_padZeroRows m₁ (destIndicator D)) ℓ
        rw [hcs, one_mul]
      have h2 : ∑ i : Fin (N_V + m₁), D₂ i ℓ = -n ℓ := by
        simp_rw [hD₂, ← Finset.sum_mul]
        have hcs : ∑ i : Fin (N_V + m₁), padZeroRows m₁ (origIndicator D) i ℓ = -1 := by
          simpa [UnitCommitment.colSum_apply, onesVec_apply] using
            congr_fun (colSum_padZeroRows m₁ (origIndicator D)) ℓ
        rw [hcs, neg_one_mul]
      rw [h1, h2, neg_neg]
    · intro i ℓ
      rw [hD₁]
      refine mul_le_mul_of_nonneg_left (hn ℓ).2 ?_
      simp only [padZeroRows_apply]; split_ifs
      · exact destIndicator_nonneg D _ ℓ
      · exact le_rfl
    · intro i ℓ
      rw [hD₂, ← neg_mul, ← neg_mul]
      refine mul_le_mul_of_nonneg_left (hn ℓ).2 ?_
      simp only [padZeroRows_apply]; split_ifs
      · exact neg_nonneg.mpr (origIndicator_nonpos D _ ℓ)
      · simp
    · intro i ℓ
      rw [hD₁]
      refine mul_nonneg ?_ (hn ℓ).1
      simp only [padZeroRows_apply]; split_ifs
      · exact destIndicator_nonneg D _ ℓ
      · exact le_rfl
    · intro i ℓ
      rw [hD₂]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (hn ℓ).1
      simp only [padZeroRows_apply]; split_ifs
      · exact origIndicator_nonpos D _ ℓ
      · exact le_rfl

/-- Exact equivalence between the unpadded matrix demand constraints and existence of a
fulfilled demand vector `n : Fin N_S → ℝ` bounded in `[0, M]`. -/
theorem D_constr_iff_exists_fulfilled {N_V N_S : ℕ}
    (D : DemandSet N_V N_S) (M : ℝ)
    (D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ) :
    (D₁ᵀ *ᵥ onesVec N_V = -(D₂ᵀ *ᵥ onesVec N_V) ∧
        (∀ i ℓ, D₁ i ℓ ≤ destIndicator D i ℓ * M) ∧
        (∀ i ℓ, -D₂ i ℓ ≤ -(origIndicator D i ℓ * M)) ∧
        (∀ i ℓ, 0 ≤ D₁ i ℓ) ∧
        (∀ i ℓ, D₂ i ℓ ≤ 0)) ↔
      ∃ n : Fin N_S → ℝ, (∀ ℓ, 0 ≤ n ℓ ∧ n ℓ ≤ M) ∧
        (∀ i ℓ, D₁ i ℓ = destIndicator D i ℓ * n ℓ) ∧
        (∀ i ℓ, D₂ i ℓ = origIndicator D i ℓ * n ℓ) := by
  simpa [padZeroRows_zero] using D_constr_iff_exists_fulfilled_padZeroRows D M (m₁ := 0) D₁ D₂

/-- When `D₁` has the factored form `padZeroRows m₁ (destIndicator D) i ℓ * n ℓ`, its
objective `flowLPObj D₁` equals `∑ ℓ, n ℓ`. -/
theorem flowLPObj_eq_sum_fulfilled_padZeroRows {N_V m₁ N_S : ℕ}
    (D : DemandSet N_V N_S) (D₁ : Matrix (Fin (N_V + m₁)) (Fin N_S) ℝ)
    (n : Fin N_S → ℝ)
    (hD₁ : ∀ i ℓ, D₁ i ℓ = padZeroRows m₁ (destIndicator D) i ℓ * n ℓ) :
    flowLPObj D₁ = ∑ ℓ, n ℓ := by
  rw [flowLPObj_def, UnitCommitment.grandSum_eq_sum_colSum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [UnitCommitment.colSum_apply]
  simp_rw [hD₁, ← Finset.sum_mul]
  have hcs : ∑ i : Fin (N_V + m₁), padZeroRows m₁ (destIndicator D) i ℓ = 1 := by
    simpa [UnitCommitment.colSum_apply, onesVec_apply] using
      congr_fun (colSum_padZeroRows m₁ (destIndicator D)) ℓ
  rw [hcs, one_mul]

/-- When `D₁` has the factored form `destIndicator D i ℓ * n ℓ`, its objective `flowLPObj D₁`
equals `∑ ℓ, n ℓ`. -/
theorem flowLPObj_eq_sum_fulfilled {N_V N_S : ℕ}
    (D : DemandSet N_V N_S) (D₁ : Matrix (Fin N_V) (Fin N_S) ℝ)
    (n : Fin N_S → ℝ)
    (hD₁ : ∀ i ℓ, D₁ i ℓ = destIndicator D i ℓ * n ℓ) :
    flowLPObj D₁ = ∑ ℓ, n ℓ := by
  simpa [padZeroRows_zero] using
    flowLPObj_eq_sum_fulfilled_padZeroRows D (m₁ := 0) D₁ n (by simpa [padZeroRows_zero] using hD₁)

end FlowLP

end Papers.arxiv_2306_05581
