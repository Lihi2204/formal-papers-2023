module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Brown, Saumya Sinha, Andrew Schaefer,
   "Markov Decision Process Design: A Framework for Integrating Strategic and Operational
   Decisions", arXiv:2304.03765 (v4), https://arxiv.org/abs/2304.03765v4. Original paper
   copyright (c) 2023 Seth Brown, Saumya Sinha, and Andrew J. Schaefer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03765.Inventory

/-!
# MDP Design Application: Inventory Dual LP Augmentation and Occupancy Suppression

Formalization of Section 3.2 Item 2 (`\label{sec:inventory}`, line 462) of Seth Brown, Saumya Sinha,
and Andrew Schaefer, *Markov Decision Process Design: A Framework for Integrating Strategic and
Operational Decisions* (`arXiv:2304.03765v4`, `main-notemplate.tex`):
exact decoupling of Item 2's uncoupled dual LP (`uncoupledPenaltyDual_invariant_argmin`), strong LP
duality (`coupledPenaltyDual_strong_lp_duality`), and occupancy suppression for order and state
capacity violations (`coupledPenaltyDual_eq_zero_of_order_violation`,
`coupledPenaltyDual_eq_zero_of_state_violation`) under the repaired coupled dual penalty. Concrete
counterexamples and joint-hypothesis witnesses live in
`Papers/arxiv_2304_03765/InventoryWitnesses.lean`.

## Main declarations

- `Papers.arxiv_2304_03765.IsUncoupledPenaltyDualFeasible`,
  `Papers.arxiv_2304_03765.isUncoupledPenaltyDualFeasible_def`,
  `Papers.arxiv_2304_03765.isUncoupledPenaltyDualFeasible_iff`,
  `Papers.arxiv_2304_03765.uncoupledPenaltyDualObj`,
  `Papers.arxiv_2304_03765.uncoupledPenaltyDualObj_def`,
  `Papers.arxiv_2304_03765.uncoupledPenaltyDualObj_apply`,
  `Papers.arxiv_2304_03765.uncoupledPenaltyDual_invariant_argmin`,
  `Papers.arxiv_2304_03765.IsUncoupledEqPenaltyDualFeasible`,
  `Papers.arxiv_2304_03765.isUncoupledEqPenaltyDualFeasible_def`,
  `Papers.arxiv_2304_03765.isUncoupledEqPenaltyDualFeasible_iff`,
  `Papers.arxiv_2304_03765.uncoupledEqPenaltyDual_invariant_argmin`,
  `Papers.arxiv_2304_03765.uncoupledPenaltyDual_min_eq_add`.
- `Papers.arxiv_2304_03765.coupledPenaltyDualObj`,
  `Papers.arxiv_2304_03765.coupledPenaltyDualObj_def`,
  `Papers.arxiv_2304_03765.coupledPenaltyDualObj_apply`,
  `Papers.arxiv_2304_03765.coupledPenaltyDual_strong_lp_duality`,
  `Papers.arxiv_2304_03765.coupledPenaltyDual_eq_zero_of_order_violation`,
  `Papers.arxiv_2304_03765.coupledPenaltyDual_eq_zero_of_state_violation`.

## Source correspondence

- `main-notemplate.tex`:
  - Section 3.2, Item 2 (`\label{sec:inventory}`, line 462): `IsUncoupledPenaltyDualFeasible`,
    `uncoupledPenaltyDualObj`, `uncoupledPenaltyDual_invariant_argmin`,
    `IsUncoupledEqPenaltyDualFeasible`, `uncoupledEqPenaltyDual_invariant_argmin`,
    `uncoupledPenaltyDual_min_eq_add`, `coupledPenaltyDualObj`,
    `coupledPenaltyDual_strong_lp_duality`, `coupledPenaltyDual_eq_zero_of_order_violation`,
    `coupledPenaltyDual_eq_zero_of_state_violation`.

## Formalization Notes

- Section 3.2, Item 2 (`main-notemplate.tex:462`, `arXiv:2304.03765v4`): introducing uncoupled
  auxiliary variables `ρ_s`, `μ_{s,a}` with additive dual objective terms `M_1 ρ_s + M_2 μ_{s,a}`
  leaves optimal dual occupancy flows `γ` identical to those of the unpenalized dual LP at fixed
  `(x, u)` (`uncoupledPenaltyDual_invariant_argmin`, `uncoupledEqPenaltyDual_invariant_argmin`),
  permitting strictly positive occupancy mass on unselected-location orders (witnessed by
  `exists_inventory_uncoupled_dual_permits_forbidden_order` in `InventoryWitnesses.lean`).
  Multiplying the repaired capacity excesses by `γ (s, a)` restores strong duality and suppresses
  violating occupancy flows (`coupledPenaltyDual_eq_zero_of_order_violation`,
  `coupledPenaltyDual_eq_zero_of_state_violation`).
-/

public section

namespace Papers.arxiv_2304_03765

open Finset Matrix
open scoped BigOperators

/-! ### 1. Item 2 Dual Augmentation Analysis and Repaired Coupled Dual Penalty -/

section InventoryDualAnalysis
variable {R K : Type*} {S A : K → Type*} [Fintype R] (I : InventoryDesign R K S A)

/-- Feasibility predicate for Section 3.2 Item 2's uncoupled dual LP augmentation over
`(γ, ρ, μ)`. -/
def IsUncoupledPenaltyDualFeasible (k : K) [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ)
    (targetS : S k → ℝ) (targetSA : S k → A k → ℝ)
    (p : (S k × A k → ℝ) × (S k → ℝ) × (S k × A k → ℝ)) : Prop :=
  I.toMdpDesignProgram.IsDualMdpLPFeasible k w p.1 ∧
    (∀ s, targetS s ≤ p.2.1 s ∧ 0 ≤ p.2.1 s) ∧
    (∀ s a, targetSA s a ≤ p.2.2 (s, a) ∧ 0 ≤ p.2.2 (s, a))

/-- Definitional formula for `IsUncoupledPenaltyDualFeasible`. -/
lemma isUncoupledPenaltyDualFeasible_def (k : K) [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ)
    (targetS : S k → ℝ) (targetSA : S k → A k → ℝ)
    (p : (S k × A k → ℝ) × (S k → ℝ) × (S k × A k → ℝ)) :
    IsUncoupledPenaltyDualFeasible I k w targetS targetSA p =
      (I.toMdpDesignProgram.IsDualMdpLPFeasible k w p.1 ∧
        (∀ s, targetS s ≤ p.2.1 s ∧ 0 ≤ p.2.1 s) ∧
        (∀ s a, targetSA s a ≤ p.2.2 (s, a) ∧ 0 ≤ p.2.2 (s, a))) := by rfl

/-- Equivalence characterization for `IsUncoupledPenaltyDualFeasible`. -/
@[simp, grind =]
lemma isUncoupledPenaltyDualFeasible_iff (k : K) [Fintype (S k)] [Fintype (A k)]
    (w : S k → ℝ) (targetS : S k → ℝ) (targetSA : S k → A k → ℝ)
    (p : (S k × A k → ℝ) × (S k → ℝ) × (S k × A k → ℝ)) :
    IsUncoupledPenaltyDualFeasible I k w targetS targetSA p ↔
      I.toMdpDesignProgram.IsDualMdpLPFeasible k w p.1 ∧
        (∀ s, targetS s ≤ p.2.1 s ∧ 0 ≤ p.2.1 s) ∧
        (∀ s a, targetSA s a ≤ p.2.2 (s, a) ∧ 0 ≤ p.2.2 (s, a)) := by rfl

/-- Objective function of Section 3.2 Item 2's uncoupled dual LP augmentation. -/
def uncoupledPenaltyDualObj (M₁ M₂ : ℝ) (k : K) [Fintype (S k)] [Fintype (A k)]
    (x u : R → ℝ) (p : (S k × A k → ℝ) × (S k → ℝ) × (S k × A k → ℝ)) : ℝ :=
  (∑ s, ∑ a, p.1 (s, a) * I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u)) +
    M₁ * ∑ s, p.2.1 s + M₂ * ∑ s, ∑ a, p.2.2 (s, a)

/-- Definitional formula for `uncoupledPenaltyDualObj`. -/
lemma uncoupledPenaltyDualObj_def (M₁ M₂ : ℝ) (k : K) [Fintype (S k)] [Fintype (A k)]
    (x u : R → ℝ) : uncoupledPenaltyDualObj I M₁ M₂ k x u = fun p ↦
      (∑ s, ∑ a, p.1 (s, a) * I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u)) +
        M₁ * ∑ s, p.2.1 s + M₂ * ∑ s, ∑ a, p.2.2 (s, a) := by rfl

/-- Pointwise evaluation of `uncoupledPenaltyDualObj`. -/
@[simp, grind =]
lemma uncoupledPenaltyDualObj_apply (M₁ M₂ : ℝ) (k : K) [Fintype (S k)]
    [Fintype (A k)] (x u : R → ℝ) (p : (S k × A k → ℝ) × (S k → ℝ) × (S k × A k → ℝ)) :
    uncoupledPenaltyDualObj I M₁ M₂ k x u p =
      (∑ s, ∑ a, p.1 (s, a) * I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u)) +
        M₁ * ∑ s, p.2.1 s + M₂ * ∑ s, ∑ a, p.2.2 (s, a) := by rfl

/-- Exact decoupling theorem for Section 3.2 Item 2's uncoupled dual LP. -/
theorem uncoupledPenaltyDual_invariant_argmin {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (k : K)
    [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ) (targetS : S k → ℝ)
    (targetSA : S k → A k → ℝ) (x u : R → ℝ) (γ : S k × A k → ℝ) :
    (∃ ρ μ, IsUncoupledPenaltyDualFeasible I k w targetS targetSA (γ, ρ, μ) ∧
        IsMinOn (uncoupledPenaltyDualObj I M₁ M₂ k x u)
          {p | IsUncoupledPenaltyDualFeasible I k w targetS targetSA p} (γ, ρ, μ)) ↔
      I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ ∧
        IsMinOn (fun γ' ↦ ∑ s, ∑ a, γ' (s, a) *
            I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u))
          {γ' | I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ'} γ := by
  constructor
  · rintro ⟨ρ, μ, hfeas, hmin⟩; refine ⟨hfeas.1, fun γ' hγ' ↦ ?_⟩
    have hle := hmin (show (γ', ρ, μ) ∈ _ from ⟨hγ', hfeas.2.1, hfeas.2.2⟩)
    simp only [uncoupledPenaltyDualObj_apply] at hle
    exact le_of_add_le_add_right (le_of_add_le_add_right hle)
  · rintro ⟨hγ, hmin⟩
    refine ⟨fun s ↦ max 0 (targetS s), fun sa ↦ max 0 (targetSA sa.1 sa.2),
      ⟨hγ, fun s ↦ ⟨le_max_right _ _, le_max_left _ _⟩,
        fun s a ↦ ⟨le_max_right _ _, le_max_left _ _⟩⟩, fun p hp ↦ ?_⟩
    obtain ⟨hp1, hp2, hp3⟩ := (isUncoupledPenaltyDualFeasible_iff I k w targetS targetSA p).mp hp
    exact add_le_add (add_le_add (hmin hp1) (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s _ ↦ max_le (hp2 s).2 (hp2 s).1) hM₁))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        max_le (hp3 s a).2 (hp3 s a).1) hM₂)

/-- Feasibility predicate for Section 3.2 Item 2's equality-constrained uncoupled dual LP
augmentation over `(γ, ρ, μ)`. -/
def IsUncoupledEqPenaltyDualFeasible (k : K) [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ)
    (targetS : S k → ℝ) (targetSA : S k → A k → ℝ)
    (p : (S k × A k → ℝ) × (S k → ℝ) × (S k × A k → ℝ)) : Prop :=
  I.toMdpDesignProgram.IsDualMdpLPFeasible k w p.1 ∧
    (∀ s, p.2.1 s = max 0 (targetS s)) ∧
    (∀ s a, p.2.2 (s, a) = max 0 (targetSA s a))

/-- Definitional formula for `IsUncoupledEqPenaltyDualFeasible`. -/
lemma isUncoupledEqPenaltyDualFeasible_def (k : K) [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ)
    (targetS : S k → ℝ) (targetSA : S k → A k → ℝ)
    (p : (S k × A k → ℝ) × (S k → ℝ) × (S k × A k → ℝ)) :
    IsUncoupledEqPenaltyDualFeasible I k w targetS targetSA p =
      (I.toMdpDesignProgram.IsDualMdpLPFeasible k w p.1 ∧
        (∀ s, p.2.1 s = max 0 (targetS s)) ∧
        (∀ s a, p.2.2 (s, a) = max 0 (targetSA s a))) := by rfl

/-- Equivalence characterization for `IsUncoupledEqPenaltyDualFeasible`. -/
@[simp, grind =]
lemma isUncoupledEqPenaltyDualFeasible_iff (k : K) [Fintype (S k)] [Fintype (A k)]
    (w : S k → ℝ) (targetS : S k → ℝ) (targetSA : S k → A k → ℝ)
    (p : (S k × A k → ℝ) × (S k → ℝ) × (S k × A k → ℝ)) :
    IsUncoupledEqPenaltyDualFeasible I k w targetS targetSA p ↔
      I.toMdpDesignProgram.IsDualMdpLPFeasible k w p.1 ∧
        (∀ s, p.2.1 s = max 0 (targetS s)) ∧
        (∀ s a, p.2.2 (s, a) = max 0 (targetSA s a)) := by rfl

/-- Exact decoupling theorem for Section 3.2 Item 2's equality-constrained uncoupled dual LP,
holding for arbitrary real penalty multipliers `M₁, M₂ : ℝ`. -/
theorem uncoupledEqPenaltyDual_invariant_argmin (M₁ M₂ : ℝ) (k : K) [Fintype (S k)]
    [Fintype (A k)] (w : S k → ℝ) (targetS : S k → ℝ) (targetSA : S k → A k → ℝ)
    (x u : R → ℝ) (γ : S k × A k → ℝ) :
    (∃ ρ μ, IsUncoupledEqPenaltyDualFeasible I k w targetS targetSA (γ, ρ, μ) ∧
        IsMinOn (uncoupledPenaltyDualObj I M₁ M₂ k x u)
          {p | IsUncoupledEqPenaltyDualFeasible I k w targetS targetSA p} (γ, ρ, μ)) ↔
      I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ ∧
        IsMinOn (fun γ' ↦ ∑ s, ∑ a, γ' (s, a) *
            I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u))
          {γ' | I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ'} γ := by
  constructor
  · rintro ⟨ρ, μ, hfeas, hmin⟩; refine ⟨hfeas.1, fun γ' hγ' ↦ ?_⟩
    have hle := hmin (show (γ', ρ, μ) ∈ _ from ⟨hγ', hfeas.2.1, hfeas.2.2⟩)
    simp only [uncoupledPenaltyDualObj_apply] at hle
    exact le_of_add_le_add_right (le_of_add_le_add_right hle)
  · rintro ⟨hγ, hmin⟩
    refine ⟨fun s ↦ max 0 (targetS s), fun sa ↦ max 0 (targetSA sa.1 sa.2),
      ⟨hγ, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨hp1, hp2, hp3⟩ := (isUncoupledEqPenaltyDualFeasible_iff I k w targetS targetSA p).mp hp
    simp only [Set.mem_ofPred_eq, uncoupledPenaltyDualObj_apply]
    have h1 : ∑ s, p.2.1 s = ∑ s, max 0 (targetS s) :=
      Finset.sum_congr rfl fun s _ ↦ hp2 s
    have h2 : ∑ s, ∑ a, p.2.2 (s, a) = ∑ s, ∑ a, max 0 (targetSA s a) :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ hp3 s a
    rw [h1, h2]
    exact add_le_add (add_le_add (hmin hp1) le_rfl) le_rfl

/-- Exact optimal objective decomposition for Section 3.2 Item 2's equality-constrained uncoupled
dual LP. -/
theorem uncoupledPenaltyDual_min_eq_add {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (k : K)
    [Fintype (S k)] [Fintype (A k)] (w : S k → ℝ) (targetS : S k → ℝ)
    (targetSA : S k → A k → ℝ) (x u : R → ℝ) {γ : S k × A k → ℝ} {ρ : S k → ℝ}
    {μ : S k × A k → ℝ}
    (hfeas : IsUncoupledEqPenaltyDualFeasible I k w targetS targetSA (γ, ρ, μ))
    (hmin : IsMinOn (uncoupledPenaltyDualObj I M₁ M₂ k x u)
      {p | IsUncoupledEqPenaltyDualFeasible I k w targetS targetSA p} (γ, ρ, μ)) :
    uncoupledPenaltyDualObj I M₁ M₂ k x u (γ, ρ, μ) =
      (∑ s, ∑ a, γ (s, a) * I.toMdpDesignProgram.immediateCost k s a (Sum.elim x u)) +
        M₁ * ∑ s, max 0 (targetS s) + M₂ * ∑ s, ∑ a, max 0 (targetSA s a) := by
  obtain ⟨hγ, hρ, hμ⟩ := (isUncoupledEqPenaltyDualFeasible_iff I k w targetS targetSA (γ, ρ, μ)).mp
    hfeas
  refine le_antisymm ?_ ?_
  · have hle := hmin (show (γ, fun s ↦ max 0 (targetS s), fun sa ↦ max 0 (targetSA sa.1 sa.2)) ∈
      {p | IsUncoupledEqPenaltyDualFeasible I k w targetS targetSA p} from
      ⟨hγ, fun _ ↦ rfl, fun _ _ ↦ rfl⟩)
    simpa only [Set.mem_ofPred_eq, uncoupledPenaltyDualObj_apply] using hle
  · simp only [uncoupledPenaltyDualObj_apply]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s _ ↦ (hρ s).symm.le) hM₁))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
        (hμ s a).symm.le) hM₂)

/-- Repaired coupled dual LP objective multiplying the capacity-excess penalties by `γ (s, a)`. -/
def coupledPenaltyDualObj (M₁ M₂ : ℝ) (k : K) [Fintype (S k)] [Fintype (A k)]
    (x u : R → ℝ) (γ : S k × A k → ℝ) : ℝ :=
  ∑ s, ∑ a, γ (s, a) * augmentedInventoryCost I M₁ M₂ k s a x u

/-- Definitional formula for `coupledPenaltyDualObj`. -/
lemma coupledPenaltyDualObj_def (M₁ M₂ : ℝ) (k : K) [Fintype (S k)] [Fintype (A k)]
    (x u : R → ℝ) : coupledPenaltyDualObj I M₁ M₂ k x u =
      fun γ ↦ ∑ s, ∑ a, γ (s, a) * augmentedInventoryCost I M₁ M₂ k s a x u := by rfl

/-- Pointwise evaluation of `coupledPenaltyDualObj`. -/
@[simp, grind =]
lemma coupledPenaltyDualObj_apply (M₁ M₂ : ℝ) (k : K) [Fintype (S k)]
    [Fintype (A k)] (x u : R → ℝ) (γ : S k × A k → ℝ) :
    coupledPenaltyDualObj I M₁ M₂ k x u γ =
      ∑ s, ∑ a, γ (s, a) * augmentedInventoryCost I M₁ M₂ k s a x u := by rfl

section CoupledDualDuality
variable {I} [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]

/-- Strong LP duality between Item 1's penalized primal MDP and `coupledPenaltyDualObj`. -/
theorem coupledPenaltyDual_strong_lp_duality (hI : I.WellFormed) (M₁ M₂ : ℝ) (k : K)
    {w : S k → ℝ} (hw : ∀ s, 0 ≤ w s) (x u : R → ℝ) :
    IsGreatest ((fun v : S k → ℝ ↦ ∑ s, w s * v s) ''
        {v | ProbabilityTheory.IsMdpSubharmonic (I.transition k)
          (fun s a ↦ augmentedInventoryCost I M₁ M₂ k s a x u) (I.discount k) v})
        (∑ s, w s * ProbabilityTheory.mdpOptimalValue (I.transition k)
          (fun s a ↦ augmentedInventoryCost I M₁ M₂ k s a x u) (I.discount k) s) ∧
      IsLeast (coupledPenaltyDualObj I M₁ M₂ k x u ''
          {γ | I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ})
        (∑ s, w s * ProbabilityTheory.mdpOptimalValue (I.transition k)
          (fun s a ↦ augmentedInventoryCost I M₁ M₂ k s a x u) (I.discount k) s) := by
  have heq_set : {γ | I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ} =
      {γ | ProbabilityTheory.IsMdpCostOccupancyFlow (I.transition k) (I.discount k) w γ} := by
    ext γ; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      MdpDesignProgram.isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow,
      InventoryDesign.toMdpDesignProgram_transition, InventoryDesign.toMdpDesignProgram_discount]
  have heq_img : coupledPenaltyDualObj I M₁ M₂ k x u ''
        {γ | I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ} =
      (fun γ ↦ ∑ s, ∑ a, γ (s, a) * augmentedInventoryCost I M₁ M₂ k s a x u) ''
        {γ | ProbabilityTheory.IsMdpCostOccupancyFlow (I.transition k) (I.discount k) w γ} := by
    rw [heq_set, coupledPenaltyDualObj_def]
  rw [heq_img]
  exact ProbabilityTheory.mdp_cost_strong_lp_duality (hI.transition_kernel k)
    (fun s a ↦ augmentedInventoryCost I M₁ M₂ k s a x u) (hI.discount_pos k).le
    (hI.discount_lt_one k) hw

omit [Fintype R] I [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] in
private lemma add_mul_div_one_sub {L γ : ℝ} (hγ : γ ≠ 1) :
    L + γ * (L / (1 - γ)) = L / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm; field_simp [h1γ]; ring

omit [Fintype R] I [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] in
private lemma qValue_lt_of_excess_gap {S' : Type*} [Fintype S'] {p0 pa : S' → ℝ}
    (hpa : ∀ s', 0 ≤ pa s') (hsuma : ∑ s', pa s' = 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {V : S' → ℝ} {L U pen extra c0 ca : ℝ} (hV_lb : ∀ s', L / (1 - γ) ≤ V s')
    (hV_ub : ∑ s', p0 s' * V s' ≤ U / (1 - γ)) (hc0 : c0 ≤ U + pen)
    (hca : L + pen + extra ≤ ca) (hgap : (U - L) / (1 - γ) < extra) :
    c0 + γ * ∑ s', p0 s' * V s' < ca + γ * ∑ s', pa s' * V s' := by
  have hge : L / (1 - γ) ≤ ∑ s', pa s' * V s' :=
    (by rw [← Finset.sum_mul, hsuma, one_mul] :
      L / (1 - γ) = ∑ s', pa s' * (L / (1 - γ))).trans_le
      (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV_lb s') (hpa s'))
  have hdiff : U / (1 - γ) - L / (1 - γ) = (U - L) / (1 - γ) := by ring
  linarith [add_mul_div_one_sub (L := U) hγ1.ne, add_mul_div_one_sub (L := L) hγ1.ne,
    mul_le_mul_of_nonneg_left hV_ub hγ0, mul_le_mul_of_nonneg_left hge hγ0]

omit [Fintype R] I [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] in
private lemma le_mdpOptimalValue_const_div {S' A' : Type*} [Fintype S'] [Fintype A'] [Nonempty A']
    {P : S' → A' → S' → ℝ} (hP : ProbabilityTheory.IsMDPTransitionKernel P) {c : S' → A' → ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {L : ℝ} (hL : ∀ s a, L ≤ c s a) (s : S') :
    L / (1 - γ) ≤ ProbabilityTheory.mdpOptimalValue P c γ s := by
  have hsub : ProbabilityTheory.IsMdpSubharmonic P c γ (fun _ ↦ L / (1 - γ)) := by
    rw [ProbabilityTheory.isMdpSubharmonic_iff]; intro s' a'
    rw [← Finset.sum_mul, hP.sum_eq_one s' a', one_mul]
    linarith [hL s' a', add_mul_div_one_sub (L := L) hγ₁.ne]
  exact hsub.le_mdpOptimalValue hP hγ₀ hγ₁ s

omit [Fintype R] I [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] in
private lemma mdpPolicyValue_le_const_div_of_closed {S' A' : Type*} [Fintype S'] [Fintype A']
    {P : S' → A' → S' → ℝ} (hP : ProbabilityTheory.IsMDPTransitionKernel P) {c : S' → A' → ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {F : Set S'} {d : S' → A'}
    (hF_closed : ∀ s ∈ F, ∀ s', P s (d s) s' ≠ 0 → s' ∈ F) {U : ℝ}
    (hU : ∀ s ∈ F, c s (d s) ≤ U) {s : S'} (hs : s ∈ F) :
    ProbabilityTheory.mdpPolicyValue P c γ (ProbabilityTheory.deterministicPolicyMatrix d) s ≤
      U / (1 - γ) := by
  let π := ProbabilityTheory.deterministicPolicyMatrix d
  let step : (S' → ℝ) → (S' → ℝ) := fun v ↦ ProbabilityTheory.mdpPolicyTransitionMatrix P π *ᵥ v
  have hstep : ∀ t : ℕ, ∀ s' ∈ F, (step^[t] (ProbabilityTheory.mdpPolicyCost c π)) s' ≤ U := by
    intro t; induction t with
    | zero => intro s' hs'; rw [Function.iterate_zero_apply,
        ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix]; exact hU s' hs'
    | succ t ih =>
      intro s' hs'; rw [Function.iterate_succ_apply']; simp only [step, π, Matrix.mulVec,
        dotProduct, ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      refine (Finset.sum_le_sum fun s'' _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, hP.sum_eq_one s' (d s'), one_mul])
      by_cases h0 : P s' (d s') s'' = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left
          (ih s'' (hF_closed s' hs' s'' h0)) (hP.nonneg s' (d s') s'')
  rw [ProbabilityTheory.mdpPolicyValue_apply]
  refine ((ProbabilityTheory.summable_mdpPolicyValue hP c hγ₀ hγ₁
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix d) s).tsum_le_tsum
    (fun t ↦ mul_le_mul_of_nonneg_left (hstep t s hs) (pow_nonneg hγ₀ t))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right U)).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_mul_inv, mul_comm]

private lemma coupledPenaltyDual_complementary_slackness (hI : I.WellFormed) (M₁ M₂ : ℝ) (k : K)
    {w : S k → ℝ} (hw : ∀ s, 0 ≤ w s) (x u : R → ℝ) {γ : S k × A k → ℝ}
    (hγ_feas : I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ)
    (hγ_min : IsMinOn (coupledPenaltyDualObj I M₁ M₂ k x u)
      {γ' | I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ'} γ) :
    let cAug := fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u
    let vStar := ProbabilityTheory.mdpOptimalValue (I.transition k) cAug (I.discount k)
    ProbabilityTheory.IsMdpCostOccupancyFlow (I.transition k) (I.discount k) w γ ∧
      (∀ s' a', 0 < γ (s', a') →
        vStar s' = cAug s' a' + I.discount k * ∑ s'', I.transition k s' a' s'' * vStar s'') := by
  intro cAug vStar
  have hflow : ProbabilityTheory.IsMdpCostOccupancyFlow (I.transition k) (I.discount k) w γ := by
    rwa [← InventoryDesign.toMdpDesignProgram_transition I,
      ← InventoryDesign.toMdpDesignProgram_discount I,
      ← MdpDesignProgram.isDualMdpLPFeasible_iff_isMdpCostOccupancyFlow]
  have hleast := (coupledPenaltyDual_strong_lp_duality hI M₁ M₂ k hw x u).2
  have heq_opt : ∑ s', w s' * vStar s' = ∑ s', ∑ a', γ (s', a') * cAug s' a' := by
    refine le_antisymm (hleast.2 ⟨γ, hγ_feas, rfl⟩) ?_
    rcases hleast.1 with ⟨γstar, hγstar, hval⟩; exact (hγ_min hγstar).trans_eq hval
  exact ⟨hflow, (ProbabilityTheory.mdp_cost_complementary_slackness_iff
    (ProbabilityTheory.isMdpSubharmonic_mdpOptimalValue (hI.transition_kernel k) cAug
      (hI.discount_pos k).le (hI.discount_lt_one k)) hflow).mp heq_opt⟩

private lemma augmented_optValue_ge_add_stateExcess (hI : I.WellFormed) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (k : K) (x u : R → ℝ) {L : ℝ}
    (hL : ∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost k s' a' (Sum.elim x u)) (s' : S k) :
    L / (1 - I.discount k) +
        M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) ≤
      ProbabilityTheory.mdpOptimalValue (I.transition k)
        (fun u' a' ↦ augmentedInventoryCost I M₁ M₂ k u' a' x u) (I.discount k) s' := by
  let cAug := fun u' a' ↦ augmentedInventoryCost I M₁ M₂ k u' a' x u
  let vStar := ProbabilityTheory.mdpOptimalValue (I.transition k) cAug (I.discount k)
  have hge_base : ∀ u', L / (1 - I.discount k) ≤ vStar u' :=
    le_mdpOptimalValue_const_div (hI.transition_kernel k) (hI.discount_pos k).le
      (hI.discount_lt_one k) fun u' a' ↦ by
        have h1 : 0 ≤ ∑ i : R, inventoryStateExcess (I.stateInv k u' i) (I.capacity i) (x i) :=
          Finset.sum_nonneg fun i _ ↦ inventoryStateExcess_nonneg _ _ _
        have h2 : 0 ≤ ∑ i : R, inventoryOrderExcess (I.stateInv k u' i)
            (I.actionOrder k a' i) (I.capacity i) (x i) :=
          Finset.sum_nonneg fun i _ ↦ inventoryOrderExcess_nonneg _ _ _ _
        simp only [cAug, augmentedInventoryCost_apply]
        linarith [hL u' a', mul_nonneg hM₁ h1, mul_nonneg hM₂ h2]
  have hfp := congr_fun (ProbabilityTheory.mdpBellmanValueOp_mdpOptimalValue
    (hI.transition_kernel k) cAug (hI.discount_pos k).le (hI.discount_lt_one k)) s'
  change ProbabilityTheory.mdpBellmanValueOp (I.transition k) cAug (I.discount k) vStar s' =
    vStar s' at hfp
  change L / (1 - I.discount k) + M₁ * ∑ i : R,
    inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) ≤ vStar s'
  rw [← hfp, ProbabilityTheory.mdpBellmanValueOp_apply, Finset.le_inf'_iff]; intro a' _
  have h2 : 0 ≤ ∑ i : R, inventoryOrderExcess (I.stateInv k s' i)
      (I.actionOrder k a' i) (I.capacity i) (x i) :=
    Finset.sum_nonneg fun i _ ↦ inventoryOrderExcess_nonneg _ _ _ _
  have hca' : L + M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) ≤
      cAug s' a' := by
    simp only [cAug, augmentedInventoryCost_apply]; linarith [hL s' a', mul_nonneg hM₂ h2]
  have hsum' : L / (1 - I.discount k) ≤ ∑ s'', I.transition k s' a' s'' * vStar s'' :=
    calc L / (1 - I.discount k) = ∑ s'', I.transition k s' a' s'' * (L / (1 - I.discount k)) := by
          rw [← Finset.sum_mul, (hI.transition_kernel k).sum_eq_one s' a', one_mul]
      _ ≤ ∑ s'', I.transition k s' a' s'' * vStar s'' := Finset.sum_le_sum fun s'' _ ↦
          mul_le_mul_of_nonneg_left (hge_base s'') ((hI.transition_kernel k).nonneg s' a' s'')
  linarith [add_mul_div_one_sub (L := L) (hI.discount_lt_one k).ne,
    mul_le_mul_of_nonneg_left hsum' (hI.discount_pos k).le]

private lemma augmented_optValue_le_on_ok (hI : I.WellFormed) (M₁ M₂ : ℝ) (k : K) (x u : R → ℝ)
    {d₀ : S k → A k} {U : ℝ}
    (hd₀ : ∀ s', (∀ i, I.stateInv k s' i ≤ I.capacity i * x i) →
      (∀ i, I.stateInv k s' i + I.actionOrder k (d₀ s') i ≤ I.capacity i * x i) ∧
      (∀ s'', I.transition k s' (d₀ s') s'' ≠ 0 → ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i) ∧
      I.toMdpDesignProgram.immediateCost k s' (d₀ s') (Sum.elim x u) ≤ U)
    {s' : S k} (hs' : ∀ i, I.stateInv k s' i ≤ I.capacity i * x i) :
    ProbabilityTheory.mdpOptimalValue (I.transition k)
        (fun u' a' ↦ augmentedInventoryCost I M₁ M₂ k u' a' x u) (I.discount k) s' ≤
      U / (1 - I.discount k) := by
  let F : Set (S k) := {u' | ∀ i, I.stateInv k u' i ≤ I.capacity i * x i}
  have hU_aug : ∀ u' ∈ F, augmentedInventoryCost I M₁ M₂ k u' (d₀ u') x u ≤ U := fun u' hu' ↦ by
    rw [augmentedInventoryCost_apply]
    have hst0 : ∑ i : R, inventoryStateExcess (I.stateInv k u' i) (I.capacity i) (x i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (inventoryStateExcess_eq_zero_iff _ _ _).mpr (hu' i)
    have hord0 : ∑ i : R, inventoryOrderExcess (I.stateInv k u' i) (I.actionOrder k (d₀ u') i)
        (I.capacity i) (x i) = 0 := Finset.sum_eq_zero fun i _ ↦
      (inventoryOrderExcess_eq_zero_iff _ _ _ _).mpr ((hd₀ u' hu').1 i)
    rw [hst0, hord0, mul_zero, mul_zero, add_zero, add_zero]; exact (hd₀ u' hu').2.2
  exact (ProbabilityTheory.mdpOptimalValue_le_mdpPolicyValue_deterministic
    (hI.transition_kernel k) (fun u' a' ↦ augmentedInventoryCost I M₁ M₂ k u' a' x u)
    (hI.discount_pos k).le (hI.discount_lt_one k) d₀ s').trans
    (mdpPolicyValue_le_const_div_of_closed (hI.transition_kernel k) (hI.discount_pos k).le
      (hI.discount_lt_one k) (F := F) (fun u' hu' ↦ (hd₀ u' hu').2.1) hU_aug (show s' ∈ F from hs'))

omit [Fintype R] I [Fintype K] [∀ k, Fintype (S k)] [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] in
private lemma occupancyFlow_eq_zero_on_closed_complement {S' A' : Type*} [Fintype S'] [Fintype A']
    {P : S' → A' → S' → ℝ} (hP : ProbabilityTheory.IsMDPTransitionKernel P) {γ_disc : ℝ}
    (hγ₀ : 0 ≤ γ_disc) (hγ₁ : γ_disc < 1) {w : S' → ℝ} {μ : S' × A' → ℝ}
    (hμ : ProbabilityTheory.IsMdpCostOccupancyFlow P γ_disc w μ) (Fbad : Finset S')
    (hw_bad : ∀ s ∈ Fbad, w s = 0)
    (hno_enter : ∀ s ∉ Fbad, ∀ a, ∀ s' ∈ Fbad, μ (s, a) * P s a s' = 0)
    {s : S'} (hs : s ∈ Fbad) (a : A') : μ (s, a) = 0 := by
  classical
  have hbal : ∑ s' ∈ Fbad, ∑ a', μ (s', a') =
      γ_disc * ∑ s' ∈ Fbad, ∑ u, ∑ a', μ (u, a') * P u a' s' := by
    have hsum : ∑ s' ∈ Fbad, ((∑ a', μ (s', a')) -
        γ_disc * ∑ u, ∑ a', μ (u, a') * P u a' s') = 0 :=
      Finset.sum_eq_zero fun s' hs' ↦ by rw [hμ.flow_eq s', hw_bad s' hs']
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum; linarith
  have hinner : ∑ s' ∈ Fbad, ∑ u, ∑ a', μ (u, a') * P u a' s' ≤
      ∑ u ∈ Fbad, ∑ a', μ (u, a') := by
    rw [Finset.sum_comm]
    calc ∑ u, ∑ s' ∈ Fbad, ∑ a', μ (u, a') * P u a' s'
        = ∑ u ∈ Fbad, ∑ s' ∈ Fbad, ∑ a', μ (u, a') * P u a' s' := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ Fbad),
            Finset.filter_mem_eq_inter, Finset.univ_inter]
          have h0 : ∑ u ∈ Finset.univ.filter (fun u ↦ u ∉ Fbad),
              ∑ s' ∈ Fbad, ∑ a', μ (u, a') * P u a' s' = 0 :=
            Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun s' hs' ↦
              Finset.sum_eq_zero fun a' _ ↦ hno_enter u (Finset.mem_filter.mp hu).2 a' s' hs'
          rw [h0, add_zero]
      _ = ∑ u ∈ Fbad, ∑ a', μ (u, a') * ∑ s' ∈ Fbad, P u a' s' := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a' _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ u ∈ Fbad, ∑ a', μ (u, a') * 1 := Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left ((Finset.sum_le_univ_sum_of_nonneg
            fun s' ↦ hP.nonneg u a' s').trans_eq (hP.sum_eq_one u a')) (hμ.nonneg u a')
      _ = ∑ u ∈ Fbad, ∑ a', μ (u, a') := by simp_rw [mul_one]
  have hle : ∑ s' ∈ Fbad, ∑ a', μ (s', a') ≤ γ_disc * ∑ u ∈ Fbad, ∑ a', μ (u, a') :=
    hbal.trans_le (mul_le_mul_of_nonneg_left hinner hγ₀)
  have hnn : 0 ≤ ∑ s' ∈ Fbad, ∑ a', μ (s', a') :=
    Finset.sum_nonneg fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ hμ.nonneg s' a'
  have hzero : ∑ s' ∈ Fbad, ∑ a', μ (s', a') = 0 := by
    by_contra hne; linarith [mul_pos (sub_pos.mpr hγ₁) (lt_of_le_of_ne hnn (Ne.symm hne))]
  have hs_zero := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦
    hμ.nonneg s' a').mp hzero s hs
  exact (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ hμ.nonneg s a').mp hs_zero a
    (Finset.mem_univ a)

/-- Order-violation occupancy suppression for the repaired coupled dual LP. -/
theorem coupledPenaltyDual_eq_zero_of_order_violation (hI : I.WellFormed) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (k : K) {w : S k → ℝ} (hw : ∀ s', 0 ≤ w s') (x u : R → ℝ)
    {γ : S k × A k → ℝ} (hγ_feas : I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ)
    (hγ_min : IsMinOn (coupledPenaltyDualObj I M₁ M₂ k x u)
      {γ' | I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ'} γ)
    {s : S k} {a a₀ : A k} {d₀ : S k → A k} {L U : ℝ}
    (ha₀_ord : ∀ i, I.stateInv k s i + I.actionOrder k a₀ i ≤ I.capacity i * x i)
    (ha₀_next : ∀ s'', I.transition k s a₀ s'' ≠ 0 →
      ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i)
    (ha₀_cost : I.toMdpDesignProgram.immediateCost k s a₀ (Sum.elim x u) ≤ U)
    (hd₀ : ∀ s', (∀ i, I.stateInv k s' i ≤ I.capacity i * x i) →
      (∀ i, I.stateInv k s' i + I.actionOrder k (d₀ s') i ≤ I.capacity i * x i) ∧
      (∀ s'', I.transition k s' (d₀ s') s'' ≠ 0 → ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i) ∧
      I.toMdpDesignProgram.immediateCost k s' (d₀ s') (Sum.elim x u) ≤ U)
    (hL : ∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost k s' a' (Sum.elim x u))
    (hM₂_thr : (U - L) / (1 - I.discount k) <
      M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
        (I.capacity i) (x i)) :
    γ (s, a) = 0 := by
  let cAug := fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u
  let vStar := ProbabilityTheory.mdpOptimalValue (I.transition k) cAug (I.discount k)
  obtain ⟨hflow, hcs⟩ := coupledPenaltyDual_complementary_slackness hI M₁ M₂ k hw x u hγ_feas hγ_min
  have hsub := ProbabilityTheory.isMdpSubharmonic_mdpOptimalValue (hI.transition_kernel k) cAug
    (hI.discount_pos k).le (hI.discount_lt_one k)
  have hopt_ge : ∀ s', L / (1 - I.discount k) ≤ vStar s' := fun s' ↦ by
    have hnn : 0 ≤ ∑ i : R, inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) :=
      Finset.sum_nonneg fun i _ ↦ inventoryStateExcess_nonneg _ _ _
    linarith [augmented_optValue_ge_add_stateExcess hI hM₁ hM₂ k x u hL s', mul_nonneg hM₁ hnn]
  have hsum_le : ∑ s'', I.transition k s a₀ s'' * vStar s'' ≤ U / (1 - I.discount k) :=
    calc ∑ s'', I.transition k s a₀ s'' * vStar s''
        ≤ ∑ s'', I.transition k s a₀ s'' * (U / (1 - I.discount k)) :=
          Finset.sum_le_sum fun s'' _ ↦ by
            by_cases h0 : I.transition k s a₀ s'' = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left
                (augmented_optValue_le_on_ok hI M₁ M₂ k x u hd₀ (ha₀_next s'' h0))
                ((hI.transition_kernel k).nonneg s a₀ s'')
      _ = U / (1 - I.discount k) := by
          rw [← Finset.sum_mul, (hI.transition_kernel k).sum_eq_one s a₀, one_mul]
  have hord0 : ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a₀ i)
      (I.capacity i) (x i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (inventoryOrderExcess_eq_zero_iff _ _ _ _).mpr (ha₀_ord i)
  have hca₀ : cAug s a₀ ≤ U + M₁ * ∑ i : R,
      inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) := by
    simp only [cAug, augmentedInventoryCost_apply, hord0, mul_zero, add_zero]; linarith [ha₀_cost]
  have hca : L + M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s i) (I.capacity i) (x i) +
      M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s i) (I.actionOrder k a i)
        (I.capacity i) (x i) ≤ cAug s a := by
    simp only [cAug, augmentedInventoryCost_apply]; linarith [hL s a]
  have hlt := (hsub s a₀).trans_lt (qValue_lt_of_excess_gap ((hI.transition_kernel k).nonneg s a)
    ((hI.transition_kernel k).sum_eq_one s a) (hI.discount_pos k).le (hI.discount_lt_one k)
    hopt_ge hsum_le hca₀ hca hM₂_thr)
  rcases (hflow.nonneg s a).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exact absurd (hcs s a hpos) hlt.ne

/-- State-violation occupancy suppression for the repaired coupled dual LP. -/
theorem coupledPenaltyDual_eq_zero_of_state_violation (hI : I.WellFormed) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (k : K) {w : S k → ℝ} (hw : ∀ s', 0 ≤ w s') (x u : R → ℝ)
    (hw_ok : ∀ s', w s' ≠ 0 → ∀ i, I.stateInv k s' i ≤ I.capacity i * x i)
    {γ : S k × A k → ℝ} (hγ_feas : I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ)
    (hγ_min : IsMinOn (coupledPenaltyDualObj I M₁ M₂ k x u)
      {γ' | I.toMdpDesignProgram.IsDualMdpLPFeasible k w γ'} γ)
    {d₀ : S k → A k} {L U : ℝ}
    (hd₀ : ∀ s', (∀ i, I.stateInv k s' i ≤ I.capacity i * x i) →
      (∀ i, I.stateInv k s' i + I.actionOrder k (d₀ s') i ≤ I.capacity i * x i) ∧
      (∀ s'', I.transition k s' (d₀ s') s'' ≠ 0 → ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i) ∧
      I.toMdpDesignProgram.immediateCost k s' (d₀ s') (Sum.elim x u) ≤ U)
    (hL : ∀ s' a', L ≤ I.toMdpDesignProgram.immediateCost k s' a' (Sum.elim x u))
    (hExit : ∀ s', (∀ i, I.stateInv k s' i ≤ I.capacity i * x i) → ∀ a',
      (∃ s'', I.transition k s' a' s'' ≠ 0 ∧ ¬ ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i) →
      (U - L) / (1 - I.discount k) <
        M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s' i) (I.actionOrder k a' i)
            (I.capacity i) (x i) +
          I.discount k * ∑ s'', if ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i then 0 else
            I.transition k s' a' s'' *
              (M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s'' i) (I.capacity i) (x i)))
    {s : S k} (hs_bad : ∃ i, I.capacity i * x i < I.stateInv k s i) (a : A k) :
    γ (s, a) = 0 := by
  classical
  let cAug := fun s' a' ↦ augmentedInventoryCost I M₁ M₂ k s' a' x u
  let vStar := ProbabilityTheory.mdpOptimalValue (I.transition k) cAug (I.discount k)
  let statePen : S k → ℝ := fun s'' ↦
    M₁ * ∑ i : R, inventoryStateExcess (I.stateInv k s'' i) (I.capacity i) (x i)
  obtain ⟨hflow, hcs⟩ := coupledPenaltyDual_complementary_slackness hI M₁ M₂ k hw x u hγ_feas hγ_min
  have hopt_ge_state := augmented_optValue_ge_add_stateExcess hI hM₁ hM₂ k x u hL
  have hopt_ge : ∀ s'', L / (1 - I.discount k) ≤ vStar s'' := fun s'' ↦ by
    have hnn : 0 ≤ ∑ i : R, inventoryStateExcess (I.stateInv k s'' i) (I.capacity i) (x i) :=
      Finset.sum_nonneg fun i _ ↦ inventoryStateExcess_nonneg _ _ _
    linarith [hopt_ge_state s'', show 0 ≤ statePen s'' from mul_nonneg hM₁ hnn]
  let Fbad : Finset (S k) :=
    Finset.univ.filter (fun s'' ↦ ¬ ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i)
  refine occupancyFlow_eq_zero_on_closed_complement (hI.transition_kernel k)
    (hI.discount_pos k).le (hI.discount_lt_one k) hflow Fbad
    (fun s'' hs'' ↦ by by_contra hne; exact (Finset.mem_filter.mp hs'').2 (hw_ok s'' hne))
    (fun s' hs' a' s'' hs'' ↦ ?_) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, fun hok ↦ by
      rcases hs_bad with ⟨i, hi⟩; exact absurd (hok i) (not_le.mpr hi)⟩) a
  have hs'_ok : ∀ i, I.stateInv k s' i ≤ I.capacity i * x i := by simpa [Fbad] using hs'
  have hs''_bad : ¬ ∀ i, I.stateInv k s'' i ≤ I.capacity i * x i := (Finset.mem_filter.mp hs'').2
  by_cases hp0 : I.transition k s' a' s'' = 0
  · simp [hp0]
  · have hthr := hExit s' hs'_ok a' ⟨s'', hp0, hs''_bad⟩
    have hv_ub := augmented_optValue_le_on_ok hI M₁ M₂ k x u hd₀ hs'_ok
    have hnn1 : 0 ≤ ∑ i : R, inventoryStateExcess (I.stateInv k s' i) (I.capacity i) (x i) :=
      Finset.sum_nonneg fun i _ ↦ inventoryStateExcess_nonneg _ _ _
    have hca' : L + M₂ * ∑ i : R, inventoryOrderExcess (I.stateInv k s' i)
        (I.actionOrder k a' i) (I.capacity i) (x i) ≤ cAug s' a' := by
      simp only [cAug, augmentedInventoryCost_apply]; linarith [hL s' a', mul_nonneg hM₁ hnn1]
    have hsum_lb : L / (1 - I.discount k) + ∑ s''', (if ∀ i, I.stateInv k s''' i ≤
          I.capacity i * x i then 0 else I.transition k s' a' s''' * statePen s''') ≤
        ∑ s''', I.transition k s' a' s''' * vStar s''' := by
      have hbase : L / (1 - I.discount k) =
          ∑ s''', I.transition k s' a' s''' * (L / (1 - I.discount k)) := by
        rw [← Finset.sum_mul, (hI.transition_kernel k).sum_eq_one s' a', one_mul]
      rw [hbase, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun s''' _ ↦ ?_
      split_ifs
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_left (hopt_ge s''') ((hI.transition_kernel k).nonneg s' a' s''')
      · linarith [mul_le_mul_of_nonneg_left (hopt_ge_state s''')
          ((hI.transition_kernel k).nonneg s' a' s''')]
    have hdiff : U / (1 - I.discount k) - L / (1 - I.discount k) =
        (U - L) / (1 - I.discount k) := by ring
    have hlt_q : vStar s' < cAug s' a' +
        I.discount k * ∑ s''', I.transition k s' a' s''' * vStar s''' := by
      linarith [add_mul_div_one_sub (L := L) (hI.discount_lt_one k).ne,
        mul_le_mul_of_nonneg_left hsum_lb (hI.discount_pos k).le]
    rcases (hflow.nonneg s' a').eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact absurd (hcs s' a' hpos) hlt_q.ne

end CoupledDualDuality
end InventoryDualAnalysis

end Papers.arxiv_2304_03765
