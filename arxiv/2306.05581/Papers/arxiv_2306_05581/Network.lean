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

public import Papers.arxiv_2306_05581.FlowLP

/-!
# Risk-Aware Urban Air Mobility Large-`M` Redundancy and Momentary Network LP

Formalization of the large-`M` demand-bound redundancy theorems, momentary network LP
specialization, and non-vacuity witnesses from Section 3.2 of Wei, Gao, Clarke, and Topcu
(`arXiv:2306.05581v2`).

The foundational matrix notation, directed network graph, demand indicators, disturbance model,
and momentary network definitions live in `Papers.arxiv_2306_05581.NetworkModel`, and the
parametric flow LP definitions and fulfilled-demand equivalence live in
`Papers.arxiv_2306_05581.FlowLP`.

## Main declarations

- **Large-`M` redundancy (`LargeMRedundancy`)**:
  `Papers.arxiv_2306_05581.dest_demand_le_capV_of_isFlowLPFeasible_padZeroRows`,
  `Papers.arxiv_2306_05581.dest_demand_le_capV_of_isFlowLPFeasible`,
  `Papers.arxiv_2306_05581.isFlowLPFeasible_largeM_padZeroRows`,
  `Papers.arxiv_2306_05581.dest_and_orig_le_smul_of_isFlowLPFeasible_padZeroRows`,
  `Papers.arxiv_2306_05581.isFlowLPFeasible_largeM`,
  `Papers.arxiv_2306_05581.dest_and_orig_le_smul_of_isFlowLPFeasible`,
  `Papers.arxiv_2306_05581.flowLPThroughput_eq_of_largeM_padZeroRows`,
  `Papers.arxiv_2306_05581.flowLPThroughput_eq_of_largeM`.
- **Momentary network LP specialization (`MomentaryLP`)**:
  `Papers.arxiv_2306_05581.MomentaryNetwork.IsFeasible`,
  `Papers.arxiv_2306_05581.MomentaryNetwork.throughput`,
  `Papers.arxiv_2306_05581.MomentaryNetwork.IsOptimal`,
  `Papers.arxiv_2306_05581.MomentaryNetwork.IsFeasible.zero`,
  `Papers.arxiv_2306_05581.MomentaryNetwork.IsOptimal.flowLPObj_eq_throughput`,
  `Papers.arxiv_2306_05581.MomentaryNetwork.throughput_nonneg`,
  `Papers.arxiv_2306_05581.OriginalNetwork.moment_throughput_nonneg`.
- **Non-vacuity and separation witnesses (`Witnesses`)**:
  `Papers.arxiv_2306_05581.twoNodeNetwork`,
  `Papers.arxiv_2306_05581.isValidDisturbedNetwork_twoNodeNetwork`,
  `Papers.arxiv_2306_05581.twoNodeNetwork_undisturbed_throughput_pos`,
  `Papers.arxiv_2306_05581.not_isValidDisturbedNetwork_selfLoop`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 3.2, building on
`Papers.arxiv_2306_05581.NetworkModel` and `Papers.arxiv_2306_05581.FlowLP`):

- `\label{eq:n2D}`–`\label{eq:flow_cons}`, `\label{eq:tp_mat}` (Large-`M` demand redundancy):
  `dest_demand_le_capV_of_isFlowLPFeasible`,
  `dest_demand_le_capV_of_isFlowLPFeasible_padZeroRows`, `isFlowLPFeasible_largeM`,
  `isFlowLPFeasible_largeM_padZeroRows`, `dest_and_orig_le_smul_of_isFlowLPFeasible`,
  `dest_and_orig_le_smul_of_isFlowLPFeasible_padZeroRows`, `flowLPThroughput_eq_of_largeM`,
  `flowLPThroughput_eq_of_largeM_padZeroRows`.
- `\label{def:moment_ATN}`, `\label{eq:tp_mat}` (Momentary network LP specialization):
  `MomentaryNetwork.IsFeasible`, `MomentaryNetwork.throughput`, `MomentaryNetwork.IsOptimal`,
  `MomentaryNetwork.IsFeasible.zero`, `MomentaryNetwork.throughput_nonneg`,
  `OriginalNetwork.moment_throughput_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### Large-`M` redundancy -/

section LargeMRedundancy

/-- When `D.IsDistinct`, any feasible flow for the zero-padded parametric LP fulfills at most
`cV (Fin.castAdd m₁ (D.dest ℓ))` on O-D pair `ℓ`. -/
theorem dest_demand_le_capV_of_isFlowLPFeasible_padZeroRows {N_V m₁ n N_S : ℕ}
    {E : Matrix (Fin (N_V + m₁)) (Fin n) ℝ}
    {D : DemandSet N_V N_S} (hD : D.IsDistinct)
    {cE : Fin n → ℝ} {cV : Fin (N_V + m₁) → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin N_S) ℝ}
    {D₁ D₂ : Matrix (Fin (N_V + m₁)) (Fin N_S) ℝ}
    (h : IsFlowLPFeasible E (padZeroRows m₁ (destIndicator D))
      (padZeroRows m₁ (origIndicator D)) cE cV M X D₁ D₂)
    (ℓ : Fin N_S) :
    D₁ (Fin.castAdd m₁ (D.dest ℓ)) ℓ ≤ cV (Fin.castAdd m₁ (D.dest ℓ)) := by
  let i₀ : Fin (N_V + m₁) := Fin.castAdd m₁ (D.dest ℓ)
  have horig0 : padZeroRows m₁ (origIndicator D) i₀ ℓ = 0 := by
    rw [padZeroRows_castAdd]; simp [origIndicator_apply, hD ℓ]
  have hD₂0 : D₂ i₀ ℓ = 0 := by
    have hge := h.orig_le i₀ ℓ
    rw [horig0, zero_mul, neg_zero] at hge
    exact le_antisymm (h.orig_nonpos i₀ ℓ) (by linarith)
  have hcons : D₁ i₀ ℓ = (E * X) i₀ ℓ := by
    have := congr_fun (congr_fun h.flow_conservation i₀) ℓ
    simp only [Matrix.add_apply, hD₂0, add_zero] at this
    exact this.symm
  have hle_abs : (E * X) i₀ ℓ ≤ (entryAbs E * X) i₀ ℓ :=
    mul_le_entryAbs_mul h.flow_nonneg i₀ ℓ
  have hle_row : (entryAbs E * X) i₀ ℓ ≤ UnitCommitment.rowSum (entryAbs E * X) i₀ := by
    rw [UnitCommitment.rowSum_apply]
    exact Finset.single_le_sum (fun ℓ' _ ↦ entryAbs_mul_nonneg E h.flow_nonneg i₀ ℓ')
      (Finset.mem_univ ℓ)
  exact hcons.le.trans (hle_abs.trans (hle_row.trans (h.node_cap i₀)))

/-- When `D.IsDistinct`, any feasible flow for the unpadded parametric LP fulfills at most
`cV (D.dest ℓ)` on O-D pair `ℓ`. -/
theorem dest_demand_le_capV_of_isFlowLPFeasible {N_V n N_S : ℕ}
    {E : Matrix (Fin N_V) (Fin n) ℝ}
    {D : DemandSet N_V N_S} (hD : D.IsDistinct)
    {cE : Fin n → ℝ} {cV : Fin N_V → ℝ} {M : ℝ}
    {X : Matrix (Fin n) (Fin N_S) ℝ}
    {D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ}
    (h : IsFlowLPFeasible E (destIndicator D) (origIndicator D) cE cV M X D₁ D₂)
    (ℓ : Fin N_S) :
    D₁ (D.dest ℓ) ℓ ≤ cV (D.dest ℓ) := by
  simpa [padZeroRows_zero] using
    dest_demand_le_capV_of_isFlowLPFeasible_padZeroRows (m₁ := 0) hD
      (by simpa [padZeroRows_zero] using h) ℓ

/-- Large-`M` automatic transfer (zero-padded case): if `D.IsDistinct`, `(X, D₁, D₂)` is
feasible for some parameter `M₀`, and `cV` is bounded above by `M` on all original nodes, then
`(X, D₁, D₂)` is feasible for `M`. -/
theorem isFlowLPFeasible_largeM_padZeroRows {N_V m₁ n N_S : ℕ}
    {E : Matrix (Fin (N_V + m₁)) (Fin n) ℝ}
    {D : DemandSet N_V N_S} (hD : D.IsDistinct)
    {cE : Fin n → ℝ} {cV : Fin (N_V + m₁) → ℝ} {M₀ M : ℝ}
    {X : Matrix (Fin n) (Fin N_S) ℝ}
    {D₁ D₂ : Matrix (Fin (N_V + m₁)) (Fin N_S) ℝ}
    (h : IsFlowLPFeasible E (padZeroRows m₁ (destIndicator D))
      (padZeroRows m₁ (origIndicator D)) cE cV M₀ X D₁ D₂)
    (hcV : ∀ i : Fin N_V, cV (Fin.castAdd m₁ i) ≤ M) :
    IsFlowLPFeasible E (padZeroRows m₁ (destIndicator D))
      (padZeroRows m₁ (origIndicator D)) cE cV M X D₁ D₂ := by
  obtain ⟨nVec, _, hD₁_eq, hD₂_eq⟩ :=
    (D_constr_iff_exists_fulfilled_padZeroRows D M₀ D₁ D₂).mp
      ⟨h.demand_balance, h.dest_le, h.orig_le, h.dest_nonneg, h.orig_nonpos⟩
  have hn_bound : ∀ ℓ, 0 ≤ nVec ℓ ∧ nVec ℓ ≤ M := by
    intro ℓ
    have hdest_eq : nVec ℓ = D₁ (Fin.castAdd m₁ (D.dest ℓ)) ℓ := by
      have := hD₁_eq (Fin.castAdd m₁ (D.dest ℓ)) ℓ
      rw [padZeroRows_castAdd, destIndicator_apply] at this
      simpa using this.symm
    rw [hdest_eq]
    exact ⟨h.dest_nonneg _ ℓ,
      (dest_demand_le_capV_of_isFlowLPFeasible_padZeroRows hD h ℓ).trans (hcV (D.dest ℓ))⟩
  obtain ⟨hbal', hdest', horig', hD₁ge', hD₂le'⟩ :=
    (D_constr_iff_exists_fulfilled_padZeroRows D M D₁ D₂).mpr ⟨nVec, hn_bound, hD₁_eq, hD₂_eq⟩
  exact ⟨h.flow_conservation, h.flow_nonneg, h.link_cap, h.node_cap,
    hbal', hdest', horig', hD₁ge', hD₂le'⟩

/-- Entrywise matrix form of the large-`M` automatic bounds `D₁ ≤ M • Δ₁` and
`-D₂ ≤ -(M • Δ₂)` for zero-padded indicator matrices. -/
theorem dest_and_orig_le_smul_of_isFlowLPFeasible_padZeroRows {N_V m₁ n N_S : ℕ}
    {E : Matrix (Fin (N_V + m₁)) (Fin n) ℝ}
    {D : DemandSet N_V N_S} (hD : D.IsDistinct)
    {cE : Fin n → ℝ} {cV : Fin (N_V + m₁) → ℝ} {M₀ M : ℝ}
    {X : Matrix (Fin n) (Fin N_S) ℝ}
    {D₁ D₂ : Matrix (Fin (N_V + m₁)) (Fin N_S) ℝ}
    (h : IsFlowLPFeasible E (padZeroRows m₁ (destIndicator D))
      (padZeroRows m₁ (origIndicator D)) cE cV M₀ X D₁ D₂)
    (hcV : ∀ i : Fin N_V, cV (Fin.castAdd m₁ i) ≤ M) :
    (∀ i ℓ, D₁ i ℓ ≤ (M • padZeroRows m₁ (destIndicator D)) i ℓ) ∧
      (∀ i ℓ, (-D₂) i ℓ ≤ (-(M • padZeroRows m₁ (origIndicator D))) i ℓ) := by
  have hM := isFlowLPFeasible_largeM_padZeroRows hD h hcV
  refine ⟨fun i ℓ ↦ ?_, fun i ℓ ↦ ?_⟩
  · simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using hM.dest_le i ℓ
  · simpa [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hM.orig_le i ℓ

/-- Large-`M` redundancy theorem (unpadded case): if `D.IsDistinct`, `(X, D₁, D₂)` is feasible
for some `M₀`, and `∀ i, cV i ≤ M`, then `(X, D₁, D₂)` is feasible for `M`. -/
theorem isFlowLPFeasible_largeM {N_V n N_S : ℕ}
    {E : Matrix (Fin N_V) (Fin n) ℝ}
    {D : DemandSet N_V N_S} (hD : D.IsDistinct)
    {cE : Fin n → ℝ} {cV : Fin N_V → ℝ} {M₀ M : ℝ}
    {X : Matrix (Fin n) (Fin N_S) ℝ}
    {D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ}
    (h : IsFlowLPFeasible E (destIndicator D) (origIndicator D) cE cV M₀ X D₁ D₂)
    (hcV : ∀ i : Fin N_V, cV i ≤ M) :
    IsFlowLPFeasible E (destIndicator D) (origIndicator D) cE cV M X D₁ D₂ := by
  simpa [padZeroRows_zero] using
    isFlowLPFeasible_largeM_padZeroRows (m₁ := 0) hD (by simpa [padZeroRows_zero] using h) hcV

/-- Entrywise matrix form of the large-`M` automatic bounds `D₁ ≤ M • destIndicator D` and
`-D₂ ≤ -(M • origIndicator D)`. -/
theorem dest_and_orig_le_smul_of_isFlowLPFeasible {N_V n N_S : ℕ}
    {E : Matrix (Fin N_V) (Fin n) ℝ}
    {D : DemandSet N_V N_S} (hD : D.IsDistinct)
    {cE : Fin n → ℝ} {cV : Fin N_V → ℝ} {M₀ M : ℝ}
    {X : Matrix (Fin n) (Fin N_S) ℝ}
    {D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ}
    (h : IsFlowLPFeasible E (destIndicator D) (origIndicator D) cE cV M₀ X D₁ D₂)
    (hcV : ∀ i : Fin N_V, cV i ≤ M) :
    (∀ i ℓ, D₁ i ℓ ≤ (M • destIndicator D) i ℓ) ∧
      (∀ i ℓ, (-D₂) i ℓ ≤ (-(M • origIndicator D)) i ℓ) := by
  simpa [padZeroRows_zero] using
    dest_and_orig_le_smul_of_isFlowLPFeasible_padZeroRows (m₁ := 0) hD
      (by simpa [padZeroRows_zero] using h) hcV

/-- The zero-padded throughput LP value is independent of `M` provided `M` dominates `cV` on
all original nodes. -/
theorem flowLPThroughput_eq_of_largeM_padZeroRows {N_V m₁ n N_S : ℕ}
    (E : Matrix (Fin (N_V + m₁)) (Fin n) ℝ)
    {D : DemandSet N_V N_S} (hD : D.IsDistinct)
    (cE : Fin n → ℝ) (cV : Fin (N_V + m₁) → ℝ) {M₁ M₂ : ℝ}
    (hM₁ : ∀ i : Fin N_V, cV (Fin.castAdd m₁ i) ≤ M₁)
    (hM₂ : ∀ i : Fin N_V, cV (Fin.castAdd m₁ i) ≤ M₂) :
    flowLPThroughput E (padZeroRows m₁ (destIndicator D))
        (padZeroRows m₁ (origIndicator D)) cE cV M₁ =
      flowLPThroughput E (padZeroRows m₁ (destIndicator D))
        (padZeroRows m₁ (origIndicator D)) cE cV M₂ := by
  simp only [flowLPThroughput_def]
  congr 1; ext val
  constructor <;> rintro ⟨X, D₁, D₂, h, rfl⟩
  · exact ⟨X, D₁, D₂, isFlowLPFeasible_largeM_padZeroRows hD h hM₂, rfl⟩
  · exact ⟨X, D₁, D₂, isFlowLPFeasible_largeM_padZeroRows hD h hM₁, rfl⟩

/-- The unpadded throughput LP value is independent of `M` provided `∀ i, cV i ≤ M`. -/
theorem flowLPThroughput_eq_of_largeM {N_V n N_S : ℕ}
    (E : Matrix (Fin N_V) (Fin n) ℝ)
    {D : DemandSet N_V N_S} (hD : D.IsDistinct)
    (cE : Fin n → ℝ) (cV : Fin N_V → ℝ) {M₁ M₂ : ℝ}
    (hM₁ : ∀ i : Fin N_V, cV i ≤ M₁) (hM₂ : ∀ i : Fin N_V, cV i ≤ M₂) :
    flowLPThroughput E (destIndicator D) (origIndicator D) cE cV M₁ =
      flowLPThroughput E (destIndicator D) (origIndicator D) cE cV M₂ := by
  simpa [padZeroRows_zero] using
    flowLPThroughput_eq_of_largeM_padZeroRows (m₁ := 0) E hD cE cV hM₁ hM₂

end LargeMRedundancy

/-! ### Momentary network specialization and non-vacuity witnesses -/

section MomentaryLP

/-- Feasibility of `(X, D₁, D₂)` for the throughput LP of a momentary network `N_M` with
demand set `D` and demand bound `M`. -/
def MomentaryNetwork.IsFeasible {N_V N_E N_S : ℕ}
    (N_M : MomentaryNetwork N_V N_E) (D : DemandSet N_V N_S) (M : ℝ)
    (X : Matrix (Fin N_E) (Fin N_S) ℝ) (D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ) : Prop :=
  IsFlowLPFeasible (incidenceMatrix N_M.graph) (destIndicator D) (origIndicator D)
    N_M.capE N_M.capV M X D₁ D₂

lemma MomentaryNetwork.isFeasible_def {N_V N_E N_S : ℕ} (N_M : MomentaryNetwork N_V N_E)
    (D : DemandSet N_V N_S) (M : ℝ) (X : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ) : N_M.IsFeasible D M X D₁ D₂ =
      IsFlowLPFeasible (incidenceMatrix N_M.graph) (destIndicator D) (origIndicator D)
        N_M.capE N_M.capV M X D₁ D₂ := rfl

lemma MomentaryNetwork.isFeasible_iff {N_V N_E N_S : ℕ} (N_M : MomentaryNetwork N_V N_E)
    (D : DemandSet N_V N_S) (M : ℝ) (X : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ) : N_M.IsFeasible D M X D₁ D₂ ↔
      IsFlowLPFeasible (incidenceMatrix N_M.graph) (destIndicator D) (origIndicator D)
        N_M.capE N_M.capV M X D₁ D₂ := Iff.rfl

/-- The throughput `S^*(\mathcal{N}^M)` of a momentary network `N_M` with respect to demand
set `D` and demand bound `M`. -/
noncomputable def MomentaryNetwork.throughput {N_V N_E N_S : ℕ}
    (N_M : MomentaryNetwork N_V N_E) (D : DemandSet N_V N_S) (M : ℝ) : ℝ :=
  flowLPThroughput (incidenceMatrix N_M.graph) (destIndicator D) (origIndicator D)
    N_M.capE N_M.capV M

lemma MomentaryNetwork.throughput_def {N_V N_E N_S : ℕ} (N_M : MomentaryNetwork N_V N_E)
    (D : DemandSet N_V N_S) (M : ℝ) : N_M.throughput D M =
      flowLPThroughput (incidenceMatrix N_M.graph) (destIndicator D) (origIndicator D)
        N_M.capE N_M.capV M := rfl

/-- Optimality of `(X, D₁, D₂)` for the throughput LP of a momentary network `N_M` with
respect to demand set `D` and demand bound `M`. -/
def MomentaryNetwork.IsOptimal {N_V N_E N_S : ℕ}
    (N_M : MomentaryNetwork N_V N_E) (D : DemandSet N_V N_S) (M : ℝ)
    (X : Matrix (Fin N_E) (Fin N_S) ℝ) (D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ) : Prop :=
  IsFlowLPOptimal (incidenceMatrix N_M.graph) (destIndicator D) (origIndicator D)
    N_M.capE N_M.capV M X D₁ D₂

lemma MomentaryNetwork.isOptimal_def {N_V N_E N_S : ℕ} (N_M : MomentaryNetwork N_V N_E)
    (D : DemandSet N_V N_S) (M : ℝ) (X : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ) : N_M.IsOptimal D M X D₁ D₂ =
      IsFlowLPOptimal (incidenceMatrix N_M.graph) (destIndicator D) (origIndicator D)
        N_M.capE N_M.capV M X D₁ D₂ := rfl

lemma MomentaryNetwork.isOptimal_iff {N_V N_E N_S : ℕ} (N_M : MomentaryNetwork N_V N_E)
    (D : DemandSet N_V N_S) (M : ℝ) (X : Matrix (Fin N_E) (Fin N_S) ℝ)
    (D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ) : N_M.IsOptimal D M X D₁ D₂ ↔
      IsFlowLPOptimal (incidenceMatrix N_M.graph) (destIndicator D) (origIndicator D)
        N_M.capE N_M.capV M X D₁ D₂ := Iff.rfl

/-- The zero triple `(0, 0, 0)` is feasible for `N_M.IsFeasible D M` whenever `N_M` has
nonnegative capacities and `0 ≤ M`. -/
theorem MomentaryNetwork.IsFeasible.zero {N_V N_E N_S : ℕ}
    {N_M : MomentaryNetwork N_V N_E} {D : DemandSet N_V N_S} {M : ℝ}
    (hcE : ∀ j, 0 ≤ N_M.capE j) (hcV : ∀ i, 0 ≤ N_M.capV i) (hM : 0 ≤ M) :
    N_M.IsFeasible D M 0 0 0 :=
  isFlowLPFeasible_zero hcE hcV
    (fun i ℓ ↦ mul_nonneg (destIndicator_nonneg D i ℓ) hM)
    (fun i ℓ ↦ mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos D i ℓ) hM)

/-- Any optimal flow for `N_M` achieves objective value equal to `N_M.throughput D M`. -/
theorem MomentaryNetwork.IsOptimal.flowLPObj_eq_throughput {N_V N_E N_S : ℕ}
    {N_M : MomentaryNetwork N_V N_E} {D : DemandSet N_V N_S} {M : ℝ}
    {X : Matrix (Fin N_E) (Fin N_S) ℝ} {D₁ D₂ : Matrix (Fin N_V) (Fin N_S) ℝ}
    (hopt : N_M.IsOptimal D M X D₁ D₂) :
    flowLPObj D₁ = N_M.throughput D M :=
  IsFlowLPOptimal.flowLPObj_eq_flowLPThroughput hopt

/-- The throughput of a momentary network with nonnegative capacities and `0 ≤ M` is
nonnegative. -/
theorem MomentaryNetwork.throughput_nonneg {N_V N_E N_S : ℕ}
    (N_M : MomentaryNetwork N_V N_E) (D : DemandSet N_V N_S) {M : ℝ}
    (hcE : ∀ j, 0 ≤ N_M.capE j) (hcV : ∀ i, 0 ≤ N_M.capV i) (hM : 0 ≤ M) :
    0 ≤ N_M.throughput D M :=
  flowLPThroughput_nonneg hcE hcV
    (fun i ℓ ↦ mul_nonneg (destIndicator_nonneg D i ℓ) hM)
    (fun i ℓ ↦ mul_nonpos_of_nonpos_of_nonneg (origIndicator_nonpos D i ℓ) hM)

/-- The throughput of every realized moment `N.moment s` of a valid disturbed network is
nonnegative for `0 ≤ M`. -/
theorem OriginalNetwork.moment_throughput_nonneg {N_V N_E N_S : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (s : Scenario N.kE N.kV) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ (N.moment s).throughput N.demands M :=
  MomentaryNetwork.throughput_nonneg (N.moment s) N.demands
    (N.moment_capE_nonneg hN s) (N.moment_capV_nonneg hN s) hM

end MomentaryLP

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete 2-node, 2-link, 2-demand risk-aware network witness on
`DirectedMultigraph (Fin 2) (Fin 2)` with two disturbed capacity levels per element and
`P_{\mathrm{dis}} = 4 / 5`. -/
noncomputable def twoNodeNetwork : OriginalNetwork 2 2 2 where
  graph := { src := fun j ↦ j, tgt := fun j ↦ if j = 0 then 1 else 0 }
  demands := ⟨fun ℓ ↦ ℓ, fun ℓ ↦ if ℓ = 0 then 1 else 0⟩
  capE := fun _ ↦ 4
  capV := fun _ ↦ 10
  probDis := 4 / 5
  kE := fun _ ↦ 2
  distCapE := fun _ k ↦ if k.val = 0 then 2 else 1
  probE := fun _ _ ↦ 1 / 10
  kV := fun _ ↦ 2
  distCapV := fun _ k ↦ if k.val = 0 then 5 else 2
  probV := fun _ _ ↦ 1 / 10

/-- The concrete `twoNodeNetwork` satisfies every condition of `IsValidDisturbedNetwork`
(including `DirectedMultigraph.IsLoopless`). -/
theorem isValidDisturbedNetwork_twoNodeNetwork :
    IsValidDisturbedNetwork twoNodeNetwork := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLoopless_iff_src_ne_tgt]
    intro j; fin_cases j <;> decide
  · intro ℓ; fin_cases ℓ <;> decide
  · norm_num [twoNodeNetwork]
  · norm_num [twoNodeNetwork]
  · intro i; norm_num [twoNodeNetwork]
  · intro j; norm_num [twoNodeNetwork]
  · intro i; simp [twoNodeNetwork]
  · intro j; simp [twoNodeNetwork]
  · intro i ⟨k, hk⟩; dsimp [twoNodeNetwork]; split_ifs <;> norm_num
  · intro i ⟨k, hk⟩; dsimp [twoNodeNetwork]; split_ifs <;> norm_num
  · intro i ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hlt
    change k₁ < 2 at hk₁; change k₂ < 2 at hk₂; change k₁ < k₂ at hlt
    dsimp [twoNodeNetwork]; split_ifs <;> first | (norm_num; done) | omega
  · intro j ⟨k, hk⟩; dsimp [twoNodeNetwork]; split_ifs <;> norm_num
  · intro j ⟨k, hk⟩; dsimp [twoNodeNetwork]; split_ifs <;> norm_num
  · intro j ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hlt
    change k₁ < 2 at hk₁; change k₂ < 2 at hk₂; change k₁ < k₂ at hlt
    dsimp [twoNodeNetwork]; split_ifs <;> first | (norm_num; done) | omega
  · intro i _; dsimp [twoNodeNetwork]; norm_num
  · intro j _; dsimp [twoNodeNetwork]; norm_num
  · change (∑ _ : Fin 2, ∑ _ : Fin 2, (1 / 10 : ℝ)) +
      (∑ _ : Fin 2, ∑ _ : Fin 2, (1 / 10 : ℝ)) = 4 / 5
    norm_num

/-- The undisturbed moment of `twoNodeNetwork` achieves strictly positive throughput. -/
theorem twoNodeNetwork_undisturbed_throughput_pos :
    0 < (twoNodeNetwork.moment .undisturbed).throughput twoNodeNetwork.demands 10 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j ℓ ↦ if j = ℓ then 4 else 0
  let D₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i ℓ ↦ destIndicator twoNodeNetwork.demands i ℓ * 4
  let D₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i ℓ ↦ origIndicator twoNodeNetwork.demands i ℓ * 4
  have hfeas :
      (twoNodeNetwork.moment .undisturbed).IsFeasible twoNodeNetwork.demands 10 X D₁ D₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i ℓ; fin_cases i <;> fin_cases ℓ <;> simp [X, D₁, D₂, twoNodeNetwork, Matrix.mul_apply]
    · intro j ℓ; fin_cases j <;> fin_cases ℓ <;> norm_num [X]
    · intro j; fin_cases j <;> simp [X, twoNodeNetwork, UnitCommitment.rowSum_apply]
    · intro i
      fin_cases i <;>
        simp [X, twoNodeNetwork, UnitCommitment.rowSum_apply, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    · ext ℓ; fin_cases ℓ <;> simp [D₁, D₂, twoNodeNetwork, Matrix.mulVec, dotProduct]
    · intro i ℓ; fin_cases i <;> fin_cases ℓ <;> simp [D₁, twoNodeNetwork] <;> norm_num
    · intro i ℓ; fin_cases i <;> fin_cases ℓ <;> simp [D₂, twoNodeNetwork] <;> norm_num
    · intro i ℓ; fin_cases i <;> fin_cases ℓ <;> simp [D₁, twoNodeNetwork]
    · intro i ℓ; fin_cases i <;> fin_cases ℓ <;> simp [D₂, twoNodeNetwork]
  have hobj : flowLPObj D₁ = 8 := by
    simp [flowLPObj_def, UnitCommitment.grandSum_def, D₁, twoNodeNetwork, Fin.sum_univ_two]
    norm_num
  have hle :
      flowLPObj D₁ ≤ (twoNodeNetwork.moment .undisturbed).throughput twoNodeNetwork.demands 10 :=
    IsFlowLPFeasible.flowLPObj_le_flowLPThroughput hfeas
  linarith

/-- Negative separation witness: adding a self-loop violates `IsValidDisturbedNetwork`
(`DirectedMultigraph.IsLoopless`). -/
theorem not_isValidDisturbedNetwork_selfLoop :
    ¬ IsValidDisturbedNetwork
      { twoNodeNetwork with graph := { src := fun _ ↦ 0, tgt := fun _ ↦ 0 } } := by
  intro h
  exact (isLoopless_iff_src_ne_tgt _).mp h.noSelfLoops 0 rfl

end Witnesses

end Papers.arxiv_2306_05581
