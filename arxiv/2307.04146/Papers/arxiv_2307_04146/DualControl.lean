module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Houska, "Intrinsic Separation
   Principles", arXiv:2307.04146 (v1), https://arxiv.org/abs/2307.04146. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04146.Separation
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Dual Control, Intrinsic Separation, Existence, and Recursive Feasibility

Formalizes Section 5 (`\label{sec::DualControl}`, subsections 5.1--5.5) of Boris Houska,
*Intrinsic Separation Principles* (`arXiv:2307.04146v1`), under standard Lean axioms.

## Source correspondence

- `paper.tex` lines 816--858 (Section 5.2): `IsRiskFun`, `IsExtrinsicRisk`, `stateIndicator`,
  `isRiskFun_stateIndicator`, `forall_subset_iff_stateIndicator_ensembleUnion_lt_top`,
  `augmentedStageCost`, `dualStageCost`.
- `paper.tex` lines 773--814, 860--898 (Sections 5.1 & 5.3): `principalEnsemble`,
  `IsDualControlFeasible`, `dualControlObj`,
  `dualControlValue`, `IsDualControlMinimizer`, `intrinsicTube`, `isTightTube_intrinsicTube`,
  `intrinsicCostValue`.
- `paper.tex` lines 900--1022 (Section 5.4): `translateEnsembleFun`, `auxCouplingSet`,
  `translatedUnionCompact`,
  `IsExtrinsicControlFeasible`, `extrinsicControlObj`, `extrinsicControlValue`,
  `IsExtrinsicControlMinimizer`, four counterexamples to the literal Section 5.4 proofs,
  repaired `dualControl_intrinsic_separation`, `isCompact_compactEnsemble_vietorisUpper`,
  `dualControl_exists_minimizer_of_compact`, `dualControl_exists_minimizer_of_compact_tubes`,
  and `dualControl_separation_and_existence_witness`.
- `paper.tex` lines 1026--1048 (Section 5.5):
  `recursiveFeasibility_of_terminalInvariant`, `valueDescent_of_terminalLyapunov`.
-/

public section

namespace Papers.arxiv_2307_04146

open Set Filter Topology TopologicalSpace Metric Pointwise ENNReal
open scoped Matrix

/-! ### Section 5.2: Risk measures and dual control stage objectives -/

section RiskAndObjectives

/-- Risk measure `R : Compacts (StateSpace n) → EReal`:
lower semicontinuous and monotone. -/
def IsRiskFun {n : ℕ} (R : Compacts (StateSpace n) → EReal) : Prop :=
  LowerSemicontinuous R ∧ Monotone R

/-- Characterization of `IsRiskFun`. -/
theorem isRiskFun_iff {n : ℕ} {R : Compacts (StateSpace n) → EReal} :
    IsRiskFun R ↔ LowerSemicontinuous R ∧ Monotone R := Iff.rfl

/-- Extrinsic risk measure `ℜ : CompactEnsemble (StateSpace n) → EReal`:
factors as `R (ensembleUnion 𝔛)` for a risk function `R`. -/
def IsExtrinsicRisk {n : ℕ} (ℜ : CompactEnsemble (StateSpace n) → EReal) : Prop :=
  ∃ R : Compacts (StateSpace n) → EReal,
    IsRiskFun R ∧ ∀ 𝔛 : CompactEnsemble (StateSpace n), ℜ 𝔛 = R (ensembleUnion 𝔛)

/-- Characterization of `IsExtrinsicRisk`. -/
theorem isExtrinsicRisk_iff {n : ℕ} {ℜ : CompactEnsemble (StateSpace n) → EReal} :
    IsExtrinsicRisk ℜ ↔ ∃ R : Compacts (StateSpace n) → EReal,
      IsRiskFun R ∧ ∀ 𝔛 : CompactEnsemble (StateSpace n), ℜ 𝔛 = R (ensembleUnion 𝔛) := Iff.rfl

/-- Extrinsic risk measures are monotone with respect to ensemble inclusion. -/
theorem IsExtrinsicRisk.mono {n : ℕ} {ℜ : CompactEnsemble (StateSpace n) → EReal}
    (hℜ : IsExtrinsicRisk ℜ) {𝔛 𝔜 : CompactEnsemble (StateSpace n)}
    (hsub : (𝔛 : Set (Compacts (StateSpace n))) ⊆ (𝔜 : Set (Compacts (StateSpace n)))) :
    ℜ 𝔛 ≤ ℜ 𝔜 := let ⟨_, ⟨_, hR⟩, hfac⟩ := hℜ; (hfac 𝔛).symm ▸ (hfac 𝔜).symm ▸ hR fun _ hx ↦
  let ⟨X, hX, hxX⟩ := mem_ensembleUnion_iff.mp hx; mem_ensembleUnion_iff.mpr ⟨X, hsub hX, hxX⟩

/-- Extrinsic risk measures are lower semicontinuous on `CompactEnsemble (StateSpace n)`. -/
theorem IsExtrinsicRisk.lowerSemicontinuous {n : ℕ}
    {ℜ : CompactEnsemble (StateSpace n) → EReal} (hℜ : IsExtrinsicRisk ℜ) :
    LowerSemicontinuous ℜ := let ⟨R, ⟨hR_lsc, _⟩, hfac⟩ := hℜ
  (show ℜ = R ∘ ensembleUnion from funext hfac) ▸ hR_lsc.comp (continuous_ensembleUnion n)

/-- Indicator `I_𝕏 : Compacts (StateSpace n) → EReal` (`0` if `K ⊆ 𝕏`, `⊤` otherwise). -/
noncomputable def stateIndicator {n : ℕ} (𝕏 : Set (StateSpace n))
    (K : Compacts (StateSpace n)) : EReal :=
  @ite _ ((K : Set (StateSpace n)) ⊆ 𝕏) (Classical.propDecidable _) 0 ⊤

/-- Evaluation of `stateIndicator` on subsets of `𝕏`. -/
theorem stateIndicator_apply_of_subset {n : ℕ} {𝕏 : Set (StateSpace n)}
    {K : Compacts (StateSpace n)} (hK : (K : Set (StateSpace n)) ⊆ 𝕏) :
    stateIndicator 𝕏 K = 0 := by unfold stateIndicator; split_ifs; rfl

/-- Evaluation of `stateIndicator` outside `𝕏`. -/
theorem stateIndicator_apply_of_not_subset {n : ℕ} {𝕏 : Set (StateSpace n)}
    {K : Compacts (StateSpace n)} (hK : ¬ (K : Set (StateSpace n)) ⊆ 𝕏) :
    stateIndicator 𝕏 K = ⊤ := by unfold stateIndicator; split_ifs; rfl

/-- `stateIndicator 𝕏 K < ⊤` iff `(K : Set (StateSpace n)) ⊆ 𝕏`. -/
@[simp, grind =]
theorem stateIndicator_lt_top_iff {n : ℕ} {𝕏 : Set (StateSpace n)}
    {K : Compacts (StateSpace n)} : stateIndicator 𝕏 K < ⊤ ↔ (K : Set (StateSpace n)) ⊆ 𝕏 := by
  by_cases hK : (K : Set (StateSpace n)) ⊆ 𝕏 <;> simp [stateIndicator_apply_of_subset,
    stateIndicator_apply_of_not_subset, hK]

/-- For closed `𝕏`, `stateIndicator 𝕏` is a risk function. -/
theorem isRiskFun_stateIndicator {n : ℕ} {𝕏 : Set (StateSpace n)} (h𝕏 : IsClosed 𝕏) :
    IsRiskFun (stateIndicator 𝕏) := by
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun y ↦ ?_, fun K L hKL ↦ ?_⟩
  · by_cases hy : y = ⊤; · simp [hy]
    by_cases hy0 : (0 : EReal) ≤ y <;>
      [convert Compacts.isClosed_vietorisUpper h𝕏; convert isClosed_empty] <;>
      (ext K; by_cases hK : (K : Set (StateSpace n)) ⊆ 𝕏 <;>
        simp [stateIndicator_apply_of_subset, stateIndicator_apply_of_not_subset, hK, hy0, hy])
  · by_cases hL : (L : Set (StateSpace n)) ⊆ 𝕏 <;> [simp [stateIndicator_apply_of_subset, hL,
      Set.Subset.trans hKL hL]; simp [stateIndicator_apply_of_not_subset hL]]

/-- **State-constraint indicator equivalence**:
`(∀ X ∈ 𝔛, X ⊆ 𝕏) ↔ I_𝕏(⋃_{X ∈ 𝔛} X) < ∞`. -/
theorem forall_subset_iff_stateIndicator_ensembleUnion_lt_top {n : ℕ}
    {𝕏 : Set (StateSpace n)} {𝔛 : CompactEnsemble (StateSpace n)} :
    (∀ X ∈ (𝔛 : Set (Compacts (StateSpace n))), (X : Set (StateSpace n)) ⊆ 𝕏) ↔
      stateIndicator 𝕏 (ensembleUnion 𝔛) < ⊤ := by
  rw [stateIndicator_lt_top_iff, coe_ensembleUnion, iUnion₂_subset_iff]

private theorem ereal_lsc_add {α : Type*} [TopologicalSpace α] {f g : α → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun x ↦ f x + g x := lowerSemicontinuous_iff_le_liminf.mpr fun x ↦
  (add_le_add (lowerSemicontinuous_iff_le_liminf.mp hf x)
    (lowerSemicontinuous_iff_le_liminf.mp hg x)).trans (EReal.le_liminf_add (u := f) (v := g))
private theorem ereal_lsc_sum {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → EReal} (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using ereal_lsc_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Augmented dual control stage cost `\label{eq::L2}`: `ℜ(𝔛) + τ · D₀(𝔛) + ℭ(μ)`. -/
noncomputable def augmentedStageCost {n n_u : ℕ} (ℜ : CompactEnsemble (StateSpace n) → EReal)
    (D₀ : CompactEnsemble (StateSpace n) → ℝ) (τ : ℝ) (ℭ : PolicySpace n n_u → EReal)
    (𝔛 : CompactEnsemble (StateSpace n)) (μ : PolicySpace n n_u) : EReal :=
  ℜ 𝔛 + ((τ * D₀ 𝔛 : ℝ) : EReal) + ℭ μ

/-- Evaluation of `augmentedStageCost`. -/
@[simp, grind =]
theorem augmentedStageCost_apply {n n_u : ℕ} (ℜ : CompactEnsemble (StateSpace n) → EReal)
    (D₀ : CompactEnsemble (StateSpace n) → ℝ) (τ : ℝ) (ℭ : PolicySpace n n_u → EReal)
    (𝔛 : CompactEnsemble (StateSpace n)) (μ : PolicySpace n n_u) :
    augmentedStageCost ℜ D₀ τ ℭ 𝔛 μ =
      ℜ 𝔛 + ((τ * D₀ 𝔛 : ℝ) : EReal) + ℭ μ := by unfold augmentedStageCost; rfl

/-- Dual control stage cost `\label{eq::L}`: `ℜ(𝔛) + τ · D₀(𝔛)`. -/
noncomputable def dualStageCost {n n_u : ℕ} (ℜ : CompactEnsemble (StateSpace n) → EReal)
    (D₀ : CompactEnsemble (StateSpace n) → ℝ) (τ : ℝ)
    (𝔛 : CompactEnsemble (StateSpace n)) (_μ : PolicySpace n n_u) : EReal :=
  ℜ 𝔛 + ((τ * D₀ 𝔛 : ℝ) : EReal)

/-- Evaluation of `dualStageCost`. -/
@[simp, grind =]
theorem dualStageCost_apply {n n_u : ℕ} (ℜ : CompactEnsemble (StateSpace n) → EReal)
    (D₀ : CompactEnsemble (StateSpace n) → ℝ) (τ : ℝ)
    (𝔛 : CompactEnsemble (StateSpace n)) (μ : PolicySpace n n_u) :
    dualStageCost ℜ D₀ τ 𝔛 μ = ℜ 𝔛 + ((τ * D₀ 𝔛 : ℝ) : EReal) := by unfold dualStageCost; rfl

/-- `dualStageCost` coincides with `augmentedStageCost` when `ℭ = 0`. -/
theorem dualStageCost_eq_augmentedStageCost_zero {n n_u : ℕ}
    (ℜ : CompactEnsemble (StateSpace n) → EReal) (D₀ : CompactEnsemble (StateSpace n) → ℝ)
    (τ : ℝ) (𝔛 : CompactEnsemble (StateSpace n)) (μ : PolicySpace n n_u) :
    dualStageCost ℜ D₀ τ 𝔛 μ = augmentedStageCost ℜ D₀ τ (fun _ ↦ 0) 𝔛 μ := by simp [add_zero]

end RiskAndObjectives

/-! ### Sections 5.1 & 5.3: Dual control problem and intrinsic tube -/

section DualControlProblem

/-- Principal compact ensemble `{X ∈ 𝕂_c^n | X ⊆ X₀}`. -/
def principalEnsemble {n : ℕ} (X₀ : Compacts (StateSpace n)) :
    CompactEnsemble (StateSpace n) where
  carrier := ⟨Compacts.vietorisUpper (X₀ : Set (StateSpace n)),
    Compacts.isCompact_vietorisUpper X₀.isCompact⟩
  isEnsemble := ⟨fun _ hx ↦ False.elim hx, fun _ hX _ _ hx ↦ hX hx.1⟩

/-- Underlying set characterization of `principalEnsemble X₀`. -/
theorem coe_principalEnsemble {n : ℕ} (X₀ : Compacts (StateSpace n)) :
    (principalEnsemble X₀ : Set (Compacts (StateSpace n))) =
      {X : Compacts (StateSpace n) | X ≤ X₀} := by unfold principalEnsemble; rfl

/-- Membership characterization of `principalEnsemble X₀`. -/
@[simp, grind =]
theorem mem_principalEnsemble_iff {n : ℕ} {X₀ X : Compacts (StateSpace n)} :
    X ∈ principalEnsemble X₀ ↔ X ≤ X₀ := by rw [← SetLike.mem_coe, coe_principalEnsemble]; rfl

/-- `ensembleUnion (principalEnsemble X₀) = X₀`. -/
@[simp, grind =]
theorem ensembleUnion_principalEnsemble {n : ℕ} (X₀ : Compacts (StateSpace n)) :
    ensembleUnion (principalEnsemble X₀) = X₀ := by
  ext x; rw [SetLike.mem_coe, mem_ensembleUnion_iff]; exact ⟨fun ⟨_, hX, hx⟩ ↦
    (mem_principalEnsemble_iff.mp hX) hx, fun hx ↦ ⟨X₀, mem_principalEnsemble_iff.mpr le_rfl, hx⟩⟩

/-- Feasibility of `(𝔛, μ)` for the receding-horizon dual control problem `\label{eq::dcp}`. -/
def IsDualControlFeasible {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕌 : Compacts (StateSpace n_u)) (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (𝕏 : Set (StateSpace n)) (X₀ : Compacts (StateSpace n))
    (𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)) (μ : Fin N → PolicySpace n n_u) : Prop :=
  X₀ ∈ 𝔛 0 ∧ (∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k) ∧
    infoStep A B C 𝕎 𝕍 (𝔛 k.castSucc : Set (Compacts (StateSpace n))) (μ k) ⊆
      (𝔛 k.succ : Set (Compacts (StateSpace n)))) ∧
    (∀ k : Fin (N + 1), ∀ X ∈ (𝔛 k : Set (Compacts (StateSpace n))), (X : Set (StateSpace n)) ⊆ 𝕏)

/-- Characterization of `IsDualControlFeasible`. -/
theorem isDualControlFeasible_iff {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝕏 : Set (StateSpace n)} {X₀ : Compacts (StateSpace n)}
    {𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)} {μ : Fin N → PolicySpace n n_u} :
    IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ ↔
      X₀ ∈ 𝔛 0 ∧ (∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k) ∧
        infoStep A B C 𝕎 𝕍 (𝔛 k.castSucc : Set (Compacts (StateSpace n))) (μ k) ⊆
          (𝔛 k.succ : Set (Compacts (StateSpace n)))) ∧
      (∀ k : Fin (N + 1), ∀ X ∈ (𝔛 k : Set (Compacts (StateSpace n))),
        (X : Set (StateSpace n)) ⊆ 𝕏) := Iff.rfl

/-- Objective value of `(𝔛, μ)` in `\label{eq::dcp}`. -/
noncomputable def dualControlObj {n n_u : ℕ} (N : ℕ)
    (L : CompactEnsemble (StateSpace n) → PolicySpace n n_u → EReal)
    (M : CompactEnsemble (StateSpace n) → EReal)
    (𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)) (μ : Fin N → PolicySpace n n_u) : EReal :=
  (∑ k : Fin N, L (𝔛 k.castSucc) (μ k)) + M (𝔛 (Fin.last N))

/-- Unfolding of `dualControlObj`. -/
theorem dualControlObj_eq {n n_u : ℕ} (N : ℕ)
    (L : CompactEnsemble (StateSpace n) → PolicySpace n n_u → EReal)
    (M : CompactEnsemble (StateSpace n) → EReal)
    (𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)) (μ : Fin N → PolicySpace n n_u) :
    dualControlObj N L M 𝔛 μ = (∑ k : Fin N, L (𝔛 k.castSucc) (μ k)) + M (𝔛 (Fin.last N)) := by
  unfold dualControlObj; rfl

/-- Optimal value `J(X₀)` of `\label{eq::dcp}` (`⊤` when infeasible). -/
noncomputable def dualControlValue {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕌 : Compacts (StateSpace n_u)) (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (𝕏 : Set (StateSpace n)) (L : CompactEnsemble (StateSpace n) → PolicySpace n n_u → EReal)
    (M : CompactEnsemble (StateSpace n) → EReal) (X₀ : Compacts (StateSpace n)) : EReal :=
  sInf {v : EReal | ∃ (𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n))
    (μ : Fin N → PolicySpace n n_u),
    IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ ∧ v = dualControlObj N L M 𝔛 μ}

/-- Every feasible trajectory bounds `dualControlValue` from above. -/
theorem dualControlValue_le_of_feasible {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝕏 : Set (StateSpace n)} {L : CompactEnsemble (StateSpace n) → PolicySpace n n_u → EReal}
    {M : CompactEnsemble (StateSpace n) → EReal} {X₀ : Compacts (StateSpace n)}
    {𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)} {μ : Fin N → PolicySpace n n_u}
    (hfeas : IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ) :
    dualControlValue N A B C 𝕌 𝕎 𝕍 𝕏 L M X₀ ≤ dualControlObj N L M 𝔛 μ :=
  sInf_le ⟨𝔛, μ, hfeas, rfl⟩

/-- Lower-bound criterion for `dualControlValue`. -/
theorem le_dualControlValue_iff {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝕏 : Set (StateSpace n)} {L : CompactEnsemble (StateSpace n) → PolicySpace n n_u → EReal}
    {M : CompactEnsemble (StateSpace n) → EReal} {X₀ : Compacts (StateSpace n)} {v : EReal} :
    v ≤ dualControlValue N A B C 𝕌 𝕎 𝕍 𝕏 L M X₀ ↔
      ∀ (𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)) (μ : Fin N → PolicySpace n n_u),
        IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ → v ≤ dualControlObj N L M 𝔛 μ := by
  unfold dualControlValue; rw [le_sInf_iff]
  exact ⟨fun h 𝔛 μ hf ↦ h _ ⟨𝔛, μ, hf, rfl⟩, fun h _ ⟨𝔛, μ, hf, hv⟩ ↦ hv ▸ h 𝔛 μ hf⟩

/-- Optimality predicate for `(𝔛, μ)` in `\label{eq::dcp}`. -/
def IsDualControlMinimizer {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    (𝕌 : Compacts (StateSpace n_u)) (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (𝕏 : Set (StateSpace n)) (L : CompactEnsemble (StateSpace n) → PolicySpace n n_u → EReal)
    (M : CompactEnsemble (StateSpace n) → EReal) (X₀ : Compacts (StateSpace n))
    (𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)) (μ : Fin N → PolicySpace n n_u) : Prop :=
  IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ ∧
    dualControlObj N L M 𝔛 μ = dualControlValue N A B C 𝕌 𝕎 𝕍 𝕏 L M X₀

/-- Characterization of `IsDualControlMinimizer`. -/
theorem isDualControlMinimizer_iff {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝕏 : Set (StateSpace n)} {L : CompactEnsemble (StateSpace n) → PolicySpace n n_u → EReal}
    {M : CompactEnsemble (StateSpace n) → EReal} {X₀ : Compacts (StateSpace n)}
    {𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)} {μ : Fin N → PolicySpace n n_u} :
    IsDualControlMinimizer N A B C 𝕌 𝕎 𝕍 𝕏 L M X₀ 𝔛 μ ↔
      IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ ∧
        ∀ (𝔛' : Fin (N + 1) → CompactEnsemble (StateSpace n)) (μ' : Fin N → PolicySpace n n_u),
          IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛' μ' →
            dualControlObj N L M 𝔛 μ ≤ dualControlObj N L M 𝔛' μ' :=
  ⟨fun ⟨hf, ho⟩ ↦ ⟨hf, fun _ _ hf' ↦ ho ▸ dualControlValue_le_of_feasible hf'⟩, fun ⟨hf, hm⟩ ↦
    ⟨hf, le_antisymm (le_dualControlValue_iff.mpr hm) (dualControlValue_le_of_feasible hf)⟩⟩

/-- Precomputed constant intrinsic tube `𝔜_k`. -/
noncomputable def intrinsicTube {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (X₀ : Compacts (StateSpace n)) : ℕ → CompactEnsemble (StateSpace n)
  | 0 => principalEnsemble X₀
  | k + 1 => closedInfoStepCompact A B C 𝕎 𝕍 (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k)
      (isAdmissiblePolicy_const hU0)

/-- Base step of `intrinsicTube`. -/
@[simp, grind =]
theorem intrinsicTube_zero {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (X₀ : Compacts (StateSpace n)) :
    intrinsicTube A B C hU0 𝕎 𝕍 X₀ 0 = principalEnsemble X₀ := by unfold intrinsicTube; rfl

/-- Inductive step of `intrinsicTube`. -/
@[simp, grind =]
theorem intrinsicTube_succ {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (X₀ : Compacts (StateSpace n)) (k : ℕ) : intrinsicTube A B C hU0 𝕎 𝕍 X₀ (k + 1) =
      closedInfoStepCompact A B C 𝕎 𝕍 (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k)
        (isAdmissiblePolicy_const hU0) := by rw [intrinsicTube]

/-- `intrinsicTube` is a tight information tube. -/
theorem isTightTube_intrinsicTube {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (X₀ : Compacts (StateSpace n)) : IsTightTube A B C 𝕌 𝕎 𝕍
      (fun k ↦ (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k : Set (Compacts (StateSpace n)))) :=
  isTightTube_iff.mpr ⟨fun k ↦ (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k).isEnsemble, fun _ _ ↦ 0,
    fun k ↦ ⟨isAdmissiblePolicy_const hU0, by rw [intrinsicTube_succ, coe_closedInfoStepCompact]⟩⟩

/-- Intrinsic information cost `J_I(X₀) = τ · ∑_{k=0}^{N-1} D₀(𝔜_k)`. -/
noncomputable def intrinsicCostValue {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (D₀ : CompactEnsemble (StateSpace n) → ℝ) (τ : ℝ) (X₀ : Compacts (StateSpace n)) : EReal :=
  ((τ * ∑ k : Fin N, D₀ (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k.castSucc) : ℝ) : EReal)

/-- Unfolding of `intrinsicCostValue`. -/
theorem intrinsicCostValue_eq {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (D₀ : CompactEnsemble (StateSpace n) → ℝ) (τ : ℝ) (X₀ : Compacts (StateSpace n)) :
    intrinsicCostValue N A B C hU0 𝕎 𝕍 D₀ τ X₀ = ((τ * ∑ k : Fin N,
      D₀ (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k.castSucc) : ℝ) : EReal) := by
  unfold intrinsicCostValue; rfl

end DualControlProblem

/-! ### Section 5.4: Extrinsic control formulation and counterexamples -/

section ExtrinsicControlAndCounterexamples

/-- Function-translated ensemble `{Y + c(Y) | Y ∈ 𝔜}`. -/
noncomputable def translateEnsembleFun {n : ℕ} (𝔜 : Set (Compacts (StateSpace n)))
    (c : Compacts (StateSpace n) → StateSpace n) : Set (Compacts (StateSpace n)) :=
  (fun Y ↦ compactTranslate Y (c Y)) '' 𝔜

/-- Membership characterization for `translateEnsembleFun`. -/
@[simp, grind =]
theorem mem_translateEnsembleFun_iff {n : ℕ} {𝔜 : Set (Compacts (StateSpace n))}
    {c : Compacts (StateSpace n) → StateSpace n} {Z : Compacts (StateSpace n)} :
    Z ∈ translateEnsembleFun 𝔜 c ↔ ∃ Y ∈ 𝔜, compactTranslate Y (c Y) = Z := Iff.rfl

/-- Auxiliary coupling set `𝒞_k`: `∀ X ∈ ∂[𝔜_k ∩ 𝔙], A c(X) - c⁺(A X + 𝕎) ∈ (-B 𝕌)`. -/
def auxCouplingSet {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ) (𝕌 : Compacts (StateSpace n_u))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (𝔜_k : Set (Compacts (StateSpace n))) :
    Set ((Compacts (StateSpace n) → StateSpace n) × (Compacts (StateSpace n) → StateSpace n)) :=
  {p | ∀ X ∈ extremeSets (𝔜_k ∩ (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n)))),
    ∃ u ∈ (𝕌 : Set (StateSpace n_u)),
      matLin A (p.1 X) - p.2 (compactAdd (compactAffineMap (matLin A) 0 X) 𝕎) = -(matLin B u)}

/-- Membership characterization for `auxCouplingSet`. -/
theorem mem_auxCouplingSet_iff {n n_u n_v : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝔜_k : Set (Compacts (StateSpace n))}
    {p : (Compacts (StateSpace n) → StateSpace n) × (Compacts (StateSpace n) → StateSpace n)} :
    p ∈ auxCouplingSet A B C 𝕌 𝕎 𝕍 𝔜_k ↔
      ∀ X ∈ extremeSets (𝔜_k ∩ (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n)))),
        ∃ u ∈ (𝕌 : Set (StateSpace n_u)), matLin A (p.1 X) -
          p.2 (compactAdd (compactAffineMap (matLin A) 0 X) 𝕎) = -(matLin B u) := Iff.rfl

/-- Closure of `⋃_{Y ∈ 𝔜} (Y + c(Y))` as `Compacts (StateSpace n)` when `c` is bounded on `𝔜`
(and `⊥` otherwise). -/
noncomputable def translatedUnionCompact {n : ℕ} (𝔜 : CompactEnsemble (StateSpace n))
    (c : Compacts (StateSpace n) → StateSpace n) : Compacts (StateSpace n) :=
  @dite _ (Bornology.IsBounded (c '' (𝔜 : Set (Compacts (StateSpace n)))))
    (Classical.propDecidable _) (fun hc ↦ ⟨_root_.closure (⋃ Y ∈ (𝔜 : Set (Compacts
      (StateSpace n))), (compactTranslate Y (c Y) : Set (StateSpace n))),
      isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,
        (((ensembleUnion 𝔜).isCompact.isBounded.add hc).subset (fun _ hz ↦ by
          rcases mem_iUnion₂.mp hz with ⟨Y, hY, hzY⟩
          simpa [sub_add_cancel] using Set.add_mem_add (mem_ensembleUnion_iff.mpr ⟨Y, hY,
            mem_compactTranslate_iff.mp (SetLike.mem_coe.mp hzY)⟩)
            (mem_image_of_mem c hY))).closure⟩⟩) (fun _ ↦ ⊥)

/-- Underlying set of `translatedUnionCompact` when `c` is bounded on `𝔜`. -/
theorem coe_translatedUnionCompact_of_isBounded {n : ℕ} {𝔜 : CompactEnsemble (StateSpace n)}
    {c : Compacts (StateSpace n) → StateSpace n}
    (hc : Bornology.IsBounded (c '' (𝔜 : Set (Compacts (StateSpace n))))) :
    (translatedUnionCompact 𝔜 c : Set (StateSpace n)) = _root_.closure
      (⋃ Y ∈ (𝔜 : Set (Compacts (StateSpace n))), (compactTranslate Y (c Y) : Set _)) := by
  unfold translatedUnionCompact; split_ifs with h; exacts [rfl, absurd hc h]

/-- Feasibility for `\label{eq::dcp2}`. -/
def IsExtrinsicControlFeasible {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) (𝕏 : Set (StateSpace n))
    (X₀ : Compacts (StateSpace n)) (c : Fin (N + 1) → Compacts (StateSpace n) → StateSpace n) :
    Prop :=
  let 𝔜 := intrinsicTube A B C hU0 𝕎 𝕍 X₀
  (∀ k : Fin (N + 1), Bornology.IsBounded (c k '' (𝔜 k : Set (Compacts (StateSpace n))))) ∧
    (∀ Y ∈ (𝔜 0 : Set (Compacts (StateSpace n))), c 0 Y = 0) ∧
    (∀ k : Fin N, (c k.castSucc, c k.succ) ∈
      auxCouplingSet A B C 𝕌 𝕎 𝕍 (𝔜 k.castSucc : Set (Compacts (StateSpace n)))) ∧
    (∀ k : Fin (N + 1), ∀ Y ∈ (𝔜 k : Set (Compacts (StateSpace n))),
      (compactTranslate Y (c k Y) : Set (StateSpace n)) ⊆ 𝕏)

/-- Characterization of `IsExtrinsicControlFeasible`. -/
theorem isExtrinsicControlFeasible_iff {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u))}
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)} {𝕏 : Set (StateSpace n)}
    {X₀ : Compacts (StateSpace n)} {c : Fin (N + 1) → Compacts (StateSpace n) → StateSpace n} :
    IsExtrinsicControlFeasible N A B C hU0 𝕎 𝕍 𝕏 X₀ c ↔
      let 𝔜 := intrinsicTube A B C hU0 𝕎 𝕍 X₀
      (∀ k : Fin (N + 1), Bornology.IsBounded (c k '' (𝔜 k : Set (Compacts (StateSpace n))))) ∧
        (∀ Y ∈ (𝔜 0 : Set (Compacts (StateSpace n))), c 0 Y = 0) ∧
        (∀ k : Fin N, (c k.castSucc, c k.succ) ∈
          auxCouplingSet A B C 𝕌 𝕎 𝕍 (𝔜 k.castSucc : Set (Compacts (StateSpace n)))) ∧
        (∀ k : Fin (N + 1), ∀ Y ∈ (𝔜 k : Set (Compacts (StateSpace n))),
          (compactTranslate Y (c k Y) : Set (StateSpace n)) ⊆ 𝕏) := Iff.rfl

/-- Objective value of `\label{eq::dcp2}`. -/
noncomputable def extrinsicControlObj {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (R M_R : Compacts (StateSpace n) → EReal) (X₀ : Compacts (StateSpace n))
    (c : Fin (N + 1) → Compacts (StateSpace n) → StateSpace n) : EReal :=
  let 𝔜 := intrinsicTube A B C hU0 𝕎 𝕍 X₀
  (∑ k : Fin N, R (translatedUnionCompact (𝔜 k.castSucc) (c k.castSucc))) +
    M_R (translatedUnionCompact (𝔜 (Fin.last N)) (c (Fin.last N)))

/-- Optimal value `J_E(X₀)` of `\label{eq::dcp2}`. -/
noncomputable def extrinsicControlValue {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) (𝕏 : Set (StateSpace n))
    (R M_R : Compacts (StateSpace n) → EReal) (X₀ : Compacts (StateSpace n)) : EReal :=
  sInf {v : EReal | ∃ c : Fin (N + 1) → Compacts (StateSpace n) → StateSpace n,
    IsExtrinsicControlFeasible N A B C hU0 𝕎 𝕍 𝕏 X₀ c ∧
      v = extrinsicControlObj N A B C hU0 𝕎 𝕍 R M_R X₀ c}

/-- Every feasible translation sequence bounds `extrinsicControlValue` from above. -/
theorem extrinsicControlValue_le_of_feasible {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u))}
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)} {𝕏 : Set (StateSpace n)}
    {R M_R : Compacts (StateSpace n) → EReal} {X₀ : Compacts (StateSpace n)}
    {c : Fin (N + 1) → Compacts (StateSpace n) → StateSpace n}
    (hf : IsExtrinsicControlFeasible N A B C hU0 𝕎 𝕍 𝕏 X₀ c) :
    extrinsicControlValue N A B C hU0 𝕎 𝕍 𝕏 R M_R X₀ ≤
      extrinsicControlObj N A B C hU0 𝕎 𝕍 R M_R X₀ c := sInf_le ⟨c, hf, rfl⟩

/-- Minimizer predicate for `\label{eq::dcp2}`. -/
def IsExtrinsicControlMinimizer {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) (𝕏 : Set (StateSpace n))
    (R M_R : Compacts (StateSpace n) → EReal) (X₀ : Compacts (StateSpace n))
    (c : Fin (N + 1) → Compacts (StateSpace n) → StateSpace n) : Prop :=
  IsExtrinsicControlFeasible N A B C hU0 𝕎 𝕍 𝕏 X₀ c ∧ extrinsicControlObj N A B C hU0 𝕎 𝕍 R M_R
    X₀ c = extrinsicControlValue N A B C hU0 𝕎 𝕍 𝕏 R M_R X₀

private noncomputable abbrev s1 (r : ℝ) : StateSpace 1 := EuclideanSpace.single 0 r
private theorem matLin_zero_apply {n m : ℕ} (x : StateSpace m) :
    matLin (0 : Matrix (Fin n) (Fin m) ℝ) x = 0 := by ext i; rw [matLin_apply_coord]; simp
private theorem single0_eq (r : ℝ) : (s1 r) 0 = r := by simp
private theorem single0_add (a b : ℝ) : s1 a + s1 b = s1 (a + b) := by ext i; fin_cases i; simp
private theorem dist_stateSpace1_eq (x y : StateSpace 1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
private theorem mem_closedBall1_zero {r : ℝ} (hr : 0 ≤ r) : (0 : StateSpace 1) ∈
    (closedBallCompact (n := 1) r : Set _) := mem_closedBallCompact_one_iff.mpr (by simp [hr])
private theorem singleton_ne_bot {n : ℕ} (x : StateSpace n) : ({x} : Compacts _) ≠ ⊥ :=
  fun h ↦ Set.singleton_ne_empty x (congrArg SetLike.coe h)
private theorem eq_bot_or_singleton_of_subset_singleton {x : StateSpace 1}
    {X : Compacts (StateSpace 1)} (h : (X : Set (StateSpace 1)) ⊆ {x}) : X = ⊥ ∨ X = {x} :=
  (X : Set (StateSpace 1)).eq_empty_or_nonempty.elim (fun he ↦ Or.inl (Compacts.ext he))
    fun ⟨_, hz⟩ ↦ Or.inr (by ext w; exact ⟨(h ·), fun hw ↦ by rwa [show w = x from hw, ← h hz]⟩)
private theorem singleton_mem_sensor1D (C : Matrix (Fin 1) (Fin 1) ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : StateSpace 1) : ({x} : Compacts _) ∈ sensorEnsemble C (closedBallCompact r) :=
  singleton_mem_sensorEnsemble C ⟨0, mem_closedBall1_zero hr⟩ x
private theorem mem_compactAdd_affine_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : StateSpace n} {X W : Compacts (StateSpace n)} {z : StateSpace n} :
    z ∈ (compactAdd (compactAffineMap (matLin A) b X) W : Set (StateSpace n)) ↔
      ∃ x ∈ (X : Set (StateSpace n)), ∃ w ∈ (W : Set (StateSpace n)), matLin A x + b + w = z :=
  by rw [coe_compactAdd, coe_compactAffineMap, Set.mem_add]; exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, w,
    hw, h⟩ ↦ ⟨x, hx, w, hw, h⟩, fun ⟨x, hx, w, hw, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, w, hw, h⟩⟩
private theorem infoStep_zero_subset_bot_or_sing {n_u n_v : ℕ} (C : Matrix (Fin n_v) (Fin 1) ℝ)
    (B : Matrix (Fin 1) (Fin n_u) ℝ) (𝕍 : Compacts (StateSpace n_v))
    (𝔛 : Set (Compacts (StateSpace 1))) {μ : PolicySpace 1 n_u} {u₀ : StateSpace 1}
    (hu : ∀ X ∈ 𝔛, matLin B (μ X) = u₀) : closure (infoStep (0 : Matrix (Fin 1) (Fin 1) ℝ)
      B C {(0 : StateSpace 1)} 𝕍 𝔛 μ) ⊆ {⊥, ({u₀} : Compacts (StateSpace 1))} :=
  (Set.finite_singleton _ |>.insert _).isClosed.closure_subset_iff.mpr fun _ hXp ↦
    let ⟨X, ⟨hX, _⟩, hle⟩ := mem_infoStep_iff.mp hXp
    eq_bot_or_singleton_of_subset_singleton fun _ hz ↦ by
      obtain ⟨_, _, w, hw, rfl⟩ := mem_compactAdd_affine_iff.mp (hle hz)
      rw [show w = 0 from hw, matLin_zero_apply, hu X hX, zero_add, add_zero]; rfl
private noncomputable def closedInterval1D (a b : ℝ) : Compacts (StateSpace 1) where
  carrier := {x : StateSpace 1 | x 0 ∈ Icc a b}
  isCompact' := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_Icc.preimage (EuclideanSpace.proj
    (0 : Fin 1)).continuous, Metric.isBounded_iff.mpr ⟨max (b - a) 0, fun _ hx _ hy ↦ by
      rw [dist_stateSpace1_eq, abs_le]; constructor <;>
        linarith [hx.1, hx.2, hy.1, hy.2, le_max_left (b - a) 0]⟩⟩

/-- **Counterexample 1 for Section 5.4**:
`translateEnsembleFun 𝔜 c` need not be downward closed, and `𝔛₁ ≠ translateEnsembleFun 𝔜₁ c`
for every `c` despite `IsIntrinsicallyEquiv 𝔛₁ 𝔜₁`. -/
theorem translateEnsembleFun_not_ensemble_counterexample :
    (∃ (𝔜 : CompactEnsemble (StateSpace 1)) (c : Compacts (StateSpace 1) → StateSpace 1),
      ¬ IsInformationEnsemble (translateEnsembleFun (𝔜 : Set (Compacts (StateSpace 1))) c)) ∧
    (let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
     let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let 𝕌 : Compacts (StateSpace 1) := closedBallCompact 1
     let 𝕎 : Compacts (StateSpace 1) := {(0 : StateSpace 1)}
     let 𝕍 : Compacts (StateSpace 1) := closedBallCompact 10
     let X₀ : Compacts (StateSpace 1) := closedBallCompact 1
     let e1 : StateSpace 1 := EuclideanSpace.single 0 1
     let μ₀ : PolicySpace 1 1 := fun X ↦
       @ite _ (e1 ∈ (X : Set (StateSpace 1))) (Classical.propDecidable _) 0 e1
     let hμ₀ : IsAdmissiblePolicy 𝕌 μ₀ := isAdmissiblePolicy_iff.mpr fun X ↦ by
       dsimp only [μ₀]; split_ifs
       · exact mem_closedBallCompact_one_iff.mpr (by simp)
       · exact mem_closedBallCompact_one_iff.mpr (by simp [e1])
     let hU0 : (0 : StateSpace 1) ∈ (𝕌 : Set (StateSpace 1)) :=
       mem_closedBallCompact_one_iff.mpr (by simp)
     let 𝔛₁ := closedInfoStepCompact A B C 𝕎 𝕍 (principalEnsemble X₀) hμ₀
     let 𝔜₁ := closedInfoStepCompact A B C 𝕎 𝕍 (principalEnsemble X₀)
       (isAdmissiblePolicy_const hU0)
     IsIntrinsicallyEquiv (𝔛₁ : Set (Compacts (StateSpace 1)))
         (𝔜₁ : Set (Compacts (StateSpace 1))) ∧
       ∀ c : Compacts (StateSpace 1) → StateSpace 1, (𝔛₁ : Set (Compacts (StateSpace 1))) ≠
         translateEnsembleFun (𝔜₁ : Set (Compacts (StateSpace 1))) c) := by
  classical
  refine ⟨?_, ?_⟩
  · let B₁ : Compacts (StateSpace 1) := closedBallCompact 1
    let c : Compacts (StateSpace 1) → StateSpace 1 := fun Y ↦ if Y = {0} then s1 5 else 0
    have h1 : s1 1 ∈ (B₁ : Set _) := mem_closedBallCompact_one_iff.mpr (by simp)
    have hne : B₁ ≠ ({(0 : StateSpace 1)} : Compacts _) :=
      fun h ↦ by rw [h] at h1; simpa using congrArg (· 0) (show s1 1 = 0 from h1)
    refine ⟨principalEnsemble B₁, c, fun hEns ↦ ?_⟩
    obtain ⟨Y, _, hY⟩ := (isInformationEnsemble_iff_forall_le.mp hEns).2 B₁
      ⟨B₁, mem_principalEnsemble_iff.mpr le_rfl, by simp [c, hne, compactTranslate_zero]⟩ {0}
      fun _ hx ↦ (show _ = (0 : StateSpace 1) from hx) ▸ mem_closedBall1_zero zero_le_one
    dsimp only [c] at hY; split_ifs at hY with hY0
    · have h5 : s1 5 ∈ (({(0 : StateSpace 1)} : Compacts _) : Set _) := by
        rw [← hY, hY0, SetLike.mem_coe, mem_compactTranslate_iff, sub_self]; rfl
      simpa using congrArg (· 0) (show s1 5 = 0 from h5)
    · exact hY0 (compactTranslate_zero Y ▸ hY)
  · intro A B C 𝕌 𝕎 𝕍 X₀ e1 μ₀ hμ₀ hU0 𝔛₁ 𝔜₁; refine ⟨?_, fun c hEq ↦ ?_⟩
    · dsimp only [𝔛₁, 𝔜₁]; rw [coe_closedInfoStepCompact, coe_closedInfoStepCompact]
      exact IsIntrinsicallyEquiv.closure_of_isCompact (coe_closedInfoStepCompact _ _ _ _ _ _ hμ₀ ▸
        𝔛₁.carrier.isCompact) (coe_closedInfoStepCompact _ _ _ _ _ _ _ ▸ 𝔜₁.carrier.isCompact)
        (isInformationEnsemble_infoStep _ _ _ _ _ (principalEnsemble X₀).isEnsemble _)
        (isInformationEnsemble_infoStep _ _ _ _ _ (principalEnsemble X₀).isEnsemble _)
        (isIntrinsicallyEquiv_infoStep _ _ _ _ _ (isIntrinsicallyEquiv_refl _) _ _)
    · have hm_tr {x : StateSpace 1} (hx : x ∈ (X₀ : Set _)) : ({μ₀ {x}} : Compacts _) ∈
          translateEnsembleFun (𝔜₁ : Set _) c := hEq ▸ mem_closedInfoStepCompact_iff.mpr
        (subset_closure (mem_infoStep_iff.mpr ⟨{x}, ⟨mem_principalEnsemble_iff.mpr
          (singleton_subset_iff.mpr hx), singleton_mem_sensor1D C (by norm_num) x⟩, fun z hz ↦
          (show z = μ₀ {x} from hz) ▸ mem_compactAdd_affine_iff.mpr
            ⟨x, rfl, 0, rfl, by simp [A, B]⟩⟩))
      have hsub2 : translateEnsembleFun (𝔜₁ : Set _) c ⊆ {⊥, ({c {0}} : Compacts _)} := by
        rintro _ ⟨Y, hY, rfl⟩; rw [coe_closedInfoStepCompact] at hY
        rcases infoStep_zero_subset_bot_or_sing C B 𝕍 _ (fun _ _ ↦ map_zero _) hY with
          rfl | rfl <;> [exact Or.inl (compactTranslate_bot _); exact Or.inr (by ext z; simp)]
      simpa [e1] using congrArg (· 0) (Set.singleton_eq_singleton_iff.mp (congrArg SetLike.coe
        (((hsub2 ((ite_eq_right_iff.mpr fun h ↦ absurd (congrArg (· 0) (show e1 = 0 from h))
          (by simp [e1]) : μ₀ {0} = e1) ▸ hm_tr (mem_closedBall1_zero zero_le_one))).resolve_left
          (singleton_ne_bot e1)).trans ((hsub2 ((ite_eq_left_iff.mpr fun h ↦ absurd
          (mem_singleton e1) h : μ₀ {e1} = 0) ▸ hm_tr (mem_closedBallCompact_one_iff.mpr
          (by simp [e1])))).resolve_left (singleton_ne_bot 0)).symm)))

/-- **Counterexample 2 for Section 5.4** (failure without monotonicity of `D₀`):
`D₀ 𝔛 := max 0 (2 - maxDiamDeviation 𝔛)` is continuous, `≥ 0`, and intrinsic, yet tight tubes
cost `4` while a non-tight feasible tube costs `2 < 4`. -/
theorem nonmonotone_intrinsic_breaks_separation_counterexample :
    let D₀ : CompactEnsemble (StateSpace 1) → ℝ := fun 𝔛 ↦ max 0 (2 - maxDiamDeviation 𝔛)
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let 𝕌 : Compacts (StateSpace 1) := {(0 : StateSpace 1)}
    let 𝕎 : Compacts (StateSpace 1) := {(0 : StateSpace 1)}
    let 𝕍 : Compacts (StateSpace 1) := closedBallCompact 10
    let 𝕏 : Set (StateSpace 1) := (closedBallCompact (n := 1) 1 : Set (StateSpace 1))
    let X₀ : Compacts (StateSpace 1) := {(0 : StateSpace 1)}
    let L := dualStageCost (n := 1) (n_u := 1) (fun _ ↦ 0) D₀ 1
    let M : CompactEnsemble (StateSpace 1) → EReal := fun _ ↦ 0
    Continuous D₀ ∧ (∀ 𝔛, 0 ≤ D₀ 𝔛) ∧ IsIntrinsicMeasure D₀ ∧
      (∀ (𝔛 : Fin 3 → CompactEnsemble (StateSpace 1)) (μ : Fin 2 → PolicySpace 1 1),
        IsDualControlFeasible 2 A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ → (𝔛 0 = principalEnsemble X₀) →
        (∀ k : Fin 2, (𝔛 k.succ : Set (Compacts (StateSpace 1))) =
          closure (infoStep A B C 𝕎 𝕍 (𝔛 k.castSucc : Set (Compacts (StateSpace 1))) (μ k))) →
        D₀ (𝔛 1) = 2 ∧ dualControlObj 2 L M 𝔛 μ = ((4 : ℝ) : EReal)) ∧
      ∃ (𝔛' : Fin 3 → CompactEnsemble (StateSpace 1)) (μ' : Fin 2 → PolicySpace 1 1),
        IsDualControlFeasible 2 A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛' μ' ∧
          D₀ (𝔛' 1) = 0 ∧ dualControlObj 2 L M 𝔛' μ' = ((2 : ℝ) : EReal) := by
  intro D₀ A B C 𝕌 𝕎 𝕍 𝕏 X₀ L M
  have hsing_eq : (principalEnsemble ({(0 : StateSpace 1)} : Compacts (StateSpace 1)) : Set _) =
      {⊥, ({(0 : StateSpace 1)} : Compacts _)} := Set.ext fun X ↦ (SetLike.mem_coe.trans
    mem_principalEnsemble_iff).trans ⟨eq_bot_or_singleton_of_subset_singleton,
      fun h ↦ by rcases h with rfl | rfl <;> [exact bot_le; rfl]⟩
  have hD_sing {𝔛k : CompactEnsemble (StateSpace 1)} (hEq : (𝔛k : Set _) =
      {⊥, ({(0 : StateSpace 1)} : Compacts _)}) : D₀ 𝔛k = 2 := by
    dsimp only [D₀]; rw [le_antisymm (maxDiamDeviation_le fun X hX ↦ by
      rw [hEq] at hX; rcases hX with rfl | rfl <;> simp) (maxDiamDeviation_nonneg _)]; norm_num
  refine ⟨continuous_const.max (continuous_const.sub (continuous_maxDiamDeviation 1)),
    fun _ ↦ le_max_left _ _, isIntrinsicMeasure_iff_invariant.mpr fun 𝔛 𝔜 heq ↦ by
      dsimp only [D₀]; rw [(isIntrinsicMeasure_iff_invariant.mp
        (isIntrinsicDeviation_maxDiam 1).intrinsic) 𝔛 𝔜 heq], ?_, ?_⟩
  · intro 𝔛 μ _ h0 htight; have h1 := htight 0
    rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl] at h1
    have h𝔛1 : (𝔛 1 : Set _) = {⊥, ({(0 : StateSpace 1)} : Compacts _)} := subset_antisymm
      (h1 ▸ infoStep_zero_subset_bot_or_sing C B 𝕍 (𝔛 0) fun _ _ ↦ matLin_zero_apply _) (by
        rintro _ (rfl | rfl); · exact (𝔛 1).isEnsemble.bot_mem
        · exact h1 ▸ subset_closure (mem_infoStep_iff.mpr ⟨{0}, ⟨h0 ▸ hsing_eq ▸ Or.inr rfl,
            singleton_mem_sensor1D C (by norm_num) 0⟩, fun z hz ↦ (show (0 : StateSpace 1) = z
              from hz.symm) ▸ mem_compactAdd_affine_iff.mpr ⟨0, rfl, 0, rfl, by simp [A, B]⟩⟩))
    refine ⟨hD_sing h𝔛1, ?_⟩; dsimp only [dualControlObj, L, M, dualStageCost]
    rw [Fin.sum_univ_two, show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1
      from rfl, hD_sing (h0 ▸ hsing_eq), hD_sing h𝔛1]
    simp only [zero_add, add_zero, one_mul, ← EReal.coe_add]; norm_num
  · let 𝔛' : Fin 3 → CompactEnsemble (StateSpace 1) :=
      fun k ↦ if k = 1 then principalEnsemble (closedBallCompact 1) else principalEnsemble X₀
    have hD1' : D₀ (𝔛' 1) = 0 := max_eq_left <| sub_nonpos.mpr <| (show dist (s1 (-1)) (s1 1) =
      2 by rw [dist_stateSpace1_eq]; simp; norm_num).symm.trans_le ((Metric.dist_le_diam_of_mem
        (closedBallCompact (n := 1) 1).isCompact.isBounded (mem_closedBallCompact_one_iff.mpr
          (by norm_num)) (mem_closedBallCompact_one_iff.mpr (by norm_num))).trans
        (diam_le_maxDiamDeviation (by dsimp only [𝔛']; simp [mem_principalEnsemble_iff])))
    refine ⟨𝔛', fun _ _ ↦ 0, isDualControlFeasible_iff.mpr ⟨by simp [𝔛'], fun k ↦
        ⟨isAdmissiblePolicy_const (mem_singleton 0), fun Xp hXp ↦ by
          rcases infoStep_zero_subset_bot_or_sing C B 𝕍 _ (fun _ _ ↦ matLin_zero_apply _)
            (subset_closure hXp) with rfl | rfl <;> fin_cases k <;> simp [𝔛', X₀,
            SetLike.mem_coe, mem_principalEnsemble_iff, mem_closedBallCompact_one_iff]⟩,
        fun k X hX ↦ by
          dsimp only [𝔛'] at hX; split_ifs at hX
          · exact mem_principalEnsemble_iff.mp hX
          · exact (mem_principalEnsemble_iff.mp hX).trans (by
              simp [X₀, mem_closedBallCompact_one_iff])⟩, hD1', ?_⟩
    dsimp only [dualControlObj, L, M, dualStageCost]; rw [Fin.sum_univ_two, Fin.castSucc_zero,
      Fin.castSucc_one, hD_sing (by dsimp only [𝔛', X₀]; simp [hsing_eq]), hD1']; simp

private theorem diam_le_one_of_mem_sensor1D {X : Compacts (StateSpace 1)} (hX : X ∈
    sensorEnsemble (1 : Matrix (Fin 1) (Fin 1) ℝ) (closedBallCompact (1 / 2))) :
    Metric.diam (X : Set (StateSpace 1)) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ by
    obtain ⟨η, hη⟩ := mem_sensorEnsemble_iff.mp hX
    obtain ⟨hx1, hx2⟩ := mem_closedBallCompact_one_iff.mp (hη x hx); obtain ⟨hy1, hy2⟩ :=
      mem_closedBallCompact_one_iff.mp (hη y hy); simp only [PiLp.sub_apply, matLin_one] at *
    rw [dist_stateSpace1_eq, abs_le]; constructor <;> linarith
private theorem step1D_prop {a b : ℝ} {𝔛 : Set (Compacts (StateSpace 1))}
    (h𝔛 : ∀ X ∈ 𝔛, (X : Set (StateSpace 1)) ⊆ (closedInterval1D a b : Set (StateSpace 1))) :
    ∀ Y ∈ closure (infoStep (n := 1) (n_u := 1) (n_v := 1) 1 0 1 (closedBallCompact 1)
      (closedBallCompact (1 / 2)) 𝔛 (fun _ ↦ 0)), (Y : Set (StateSpace 1)) ⊆
      (closedInterval1D (a - 1) (b + 1) : Set _) ∧ Metric.diam (Y : Set (StateSpace 1)) ≤ 3 :=
  ((Compacts.isClosed_vietorisUpper (closedInterval1D (a - 1) (b + 1)).isCompact.isClosed).inter
    (isClosed_le (isDeviationFun_diam 1).continuous continuous_const)).closure_subset_iff.mpr
    fun Z hZp ↦ let ⟨X, ⟨hX, hXV⟩, hle⟩ := mem_infoStep_iff.mp hZp; ⟨(fun _ hz ↦ by
      obtain ⟨x, hxX, w, hw, rfl⟩ := mem_compactAdd_affine_iff.mp (hle hz)
      obtain ⟨hx1, hx2⟩ := h𝔛 X hX hxX; obtain ⟨hw1, hw2⟩ := mem_closedBallCompact_one_iff.mp hw
      simp [closedInterval1D]; constructor <;> linarith),
    Metric.diam_le_of_forall_dist_le (by norm_num) (fun _ h₁ _ h₂ ↦ by
      obtain ⟨x₁, hx₁, w₁, hw₁, rfl⟩ := mem_compactAdd_affine_iff.mp (hle h₁)
      obtain ⟨x₂, hx₂, w₂, hw₂, rfl⟩ := mem_compactAdd_affine_iff.mp (hle h₂)
      obtain ⟨hd1, hd2⟩ := abs_le.mp <| dist_stateSpace1_eq x₁ x₂ ▸ (Metric.dist_le_diam_of_mem
        X.isCompact.isBounded hx₁ hx₂).trans (diam_le_one_of_mem_sensor1D hXV)
      obtain ⟨ha1, ha2⟩ := mem_closedBallCompact_one_iff.mp hw₁; obtain ⟨hb1, hb2⟩ :=
        mem_closedBallCompact_one_iff.mp hw₂
      rw [dist_stateSpace1_eq, abs_le]; simp; constructor <;> linarith)⟩
private theorem exists_sInf_coord0 {Z : Compacts (StateSpace 1)}
    (hZ : (Z : Set (StateSpace 1)).Nonempty) : ∃ xM ∈ (Z : Set (StateSpace 1)),
      xM 0 = sInf ((EuclideanSpace.proj (0 : Fin 1)) '' (Z : Set (StateSpace 1))) ∧
      ∀ y ∈ (Z : Set (StateSpace 1)), xM 0 ≤ y 0 :=
  let hcs := Z.isCompact.image (EuclideanSpace.proj (0 : Fin 1)).continuous
  let ⟨xM, hm, he⟩ := hcs.sInf_mem (hZ.image _); ⟨xM, hm, by simpa using he,
    fun y hy ↦ (by simpa using he : xM 0 = _) ▸ csInf_le hcs.bddBelow ⟨y, hy, rfl⟩⟩

/-- **Counterexample 3 for Section 5.4** (failure of `\label{eq::dcp2}`):
on `N = 2, A = 1, B = 0, C = 1, 𝕌 = {0}, 𝕎 = [-1, 1], 𝕍 = [-1/2, 1/2], X₀ = [0, 2], 𝕏 = univ`,
`c₁` decouples from `c₀ ≡ 0`, yielding (a) `J_E ≤ 3 < 6 ≤ J` for `M_R = diam`, and
(b) `J_E = 0` is unattained for `M_R K = sup_{x ∈ K} exp(-x₀)`. -/
theorem dcp2_decoupled_strictly_less_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let 𝕌 : Compacts (StateSpace 1) := {(0 : StateSpace 1)}
    let hU0 : (0 : StateSpace 1) ∈ (𝕌 : Set (StateSpace 1)) := mem_singleton 0
    let 𝕎 : Compacts (StateSpace 1) := closedBallCompact 1
    let 𝕍 : Compacts (StateSpace 1) := closedBallCompact (1 / 2)
    let X₀ : Compacts (StateSpace 1) :=
      compactTranslate (closedBallCompact 1) (EuclideanSpace.single 0 1)
    let M_diam : Compacts (StateSpace 1) → EReal :=
      fun K ↦ ((Metric.diam (K : Set (StateSpace 1)) : ℝ) : EReal)
    let M_exp : Compacts (StateSpace 1) → EReal := fun K ↦
      @ite _ ((K : Set (StateSpace 1)) = ∅) (Classical.propDecidable _) 0
        ((sSup ((fun x : StateSpace 1 ↦ Real.exp (-(x 0))) '' (K : Set _)) : ℝ) : EReal)
    (extrinsicControlValue 2 A B C hU0 𝕎 𝕍 Set.univ (fun _ ↦ 0) M_diam X₀ ≤ ((3 : ℝ) : EReal) ∧
      ((6 : ℝ) : EReal) ≤ dualControlValue 2 A B C 𝕌 𝕎 𝕍 Set.univ (fun _ _ ↦ 0)
        (fun 𝔛 ↦ M_diam (ensembleUnion 𝔛)) X₀) ∧
    (extrinsicControlValue 2 A B C hU0 𝕎 𝕍 Set.univ (fun _ ↦ 0) M_exp X₀ = 0 ∧
      ¬ ∃ c, IsExtrinsicControlMinimizer 2 A B C hU0 𝕎 𝕍 Set.univ (fun _ ↦ 0) M_exp X₀ c) := by
  classical
  intro A B C 𝕌 hU0 𝕎 𝕍 X₀ M_diam M_exp
  let 𝔜 := intrinsicTube A B C hU0 𝕎 𝕍 X₀
  have hX₀ : X₀ = closedInterval1D 0 2 := by
    ext x; rw [coe_compactTranslate, mem_image]
    refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ?_, fun ⟨h1, h2⟩ ↦ ⟨x - s1 1, mem_closedBallCompact_one_iff.mpr
      (by simp; constructor <;> linarith), sub_add_cancel x _⟩⟩
    obtain ⟨h1, h2⟩ := mem_closedBallCompact_one_iff.mp hy
    simp [closedInterval1D]; constructor <;> linarith
  have hY0_sub : ∀ X ∈ (𝔜 0 : Set (Compacts (StateSpace 1))), (X : Set (StateSpace 1)) ⊆
      (closedInterval1D 0 2 : Set _) := fun X hX ↦
    hX₀ ▸ mem_principalEnsemble_iff.mp (intrinsicTube_zero A B C hU0 𝕎 𝕍 X₀ ▸ hX)
  have h0_mem {r : ℝ} (hr : r ∈ Icc 0 2) : ({s1 r} : Compacts _) ∈ (𝔜 0 : Set _) := by
    dsimp only [𝔜]; rw [SetLike.mem_coe, intrinsicTube_zero, mem_principalEnsemble_iff, hX₀]
    exact fun _ h ↦ (show _ = s1 r from h) ▸ show (s1 r) 0 ∈ Icc 0 2 from (single0_eq r).symm ▸ hr
  have hYs {k a b} (h : ∀ X ∈ (𝔜 k : Set (Compacts (StateSpace 1))), (X : Set (StateSpace 1)) ⊆
      (closedInterval1D a b : Set _)) : ∀ Y ∈ (𝔜 (k + 1) : Set (Compacts (StateSpace 1))),
      (Y : Set (StateSpace 1)) ⊆ (closedInterval1D (a - 1) (b + 1) : Set _) ∧
        Metric.diam (Y : Set (StateSpace 1)) ≤ 3 := fun Y hY ↦ step1D_prop h Y (by
    simpa only [𝔜, SetLike.mem_coe, intrinsicTube_succ, mem_closedInfoStepCompact_iff] using hY)
  have hY2_prop := hYs (fun Y hY ↦ (hYs hY0_sub Y hY).1)
  have h2_mem (r₀ : ℝ) (hr₀ : r₀ ∈ Icc 0 2) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ({s1 (r₀ + t + t)} : Compacts _) ∈ (𝔜 2 : Set _) :=
    have hs {k x} (hx : ({x} : Compacts _) ∈ (𝔜 k : Set _)) : ({x + s1 t} : Compacts _) ∈
        (𝔜 (k + 1) : Set _) := by
      simpa only [𝔜, SetLike.mem_coe, intrinsicTube_succ, mem_closedInfoStepCompact_iff] using
        subset_closure (mem_infoStep_iff.mpr ⟨{x}, ⟨hx, singleton_mem_sensor1D 1 (by norm_num) x⟩,
          singleton_subset_iff.mpr (mem_compactAdd_affine_iff.mpr ⟨x, rfl, s1 t,
            mem_closedBallCompact_one_iff.mpr (by simpa using ht), by simp [A]⟩)⟩)
    single0_add _ _ ▸ single0_add _ _ ▸ hs (hs (h0_mem hr₀))
  have hExt0_diam : ∀ X ∈ extremeSets ((𝔜 0 : Set _) ∩ (sensorEnsemble C 𝕍 : Set _)),
      1 < Metric.diam (compactAdd (compactAffineMap (matLin A) 0 X) 𝕎 : Set (StateSpace 1)) := by
    intro X hX; obtain ⟨x₀, hx₀⟩ : (X : Set (StateSpace 1)).Nonempty := nonempty_iff_ne_empty.mpr
      fun hXe ↦ singleton_ne_bot 0 (((mem_extremeSets_iff.mp hX).2 {0} (subset_closure ⟨(show s1 0
        = 0 by simp) ▸ h0_mem (by simp), singleton_mem_sensor1D C (by norm_num) 0⟩) fun _ hx ↦
        False.elim (by rw [← SetLike.mem_coe, hXe] at hx; exact hx)).trans (Compacts.ext hXe))
    have hpt {t : ℝ} (ht : |t| ≤ 1) : x₀ + s1 t ∈ (compactAdd (compactAffineMap (matLin A) 0 X)
        𝕎 : Set (StateSpace 1)) := mem_compactAdd_affine_iff.mpr ⟨x₀, hx₀, s1 t,
      mem_closedBallCompact_one_iff.mpr (by simpa [abs_le] using ht), by simp [A]⟩
    linarith [Metric.dist_le_diam_of_mem (compactAdd (compactAffineMap (matLin A) 0 X)
      𝕎).isCompact.isBounded (hpt (t := -1) (by norm_num)) (hpt (t := 1) (by norm_num)),
      show dist (x₀ + s1 (-1)) (x₀ + s1 1) = 2 by rw [dist_stateSpace1_eq]; simp; norm_num]
  have hdecoupled_feas (c₂ : Compacts (StateSpace 1) → StateSpace 1)
      (hc₂ : Bornology.IsBounded (c₂ '' (𝔜 2 : Set (Compacts (StateSpace 1))))) :
      let c₁ : Compacts (StateSpace 1) → StateSpace 1 := fun Y ↦ if Y ∈ (sensorEnsemble C 𝕍 :
        Set _) then c₂ (compactAdd (compactAffineMap (matLin A) 0 Y) 𝕎) else 0
      IsExtrinsicControlFeasible 2 A B C hU0 𝕎 𝕍 Set.univ X₀
        (fun k ↦ match k with | 0 => fun _ ↦ 0 | 1 => c₁ | 2 => c₂) := by
    intro c₁; refine isExtrinsicControlFeasible_iff.mpr
      ⟨fun k ↦ ?_, fun _ _ ↦ rfl, fun k ↦ ?_, fun _ _ _ _ _ ↦ mem_univ _⟩
    · fin_cases k <;> [exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, _, rfl⟩; rfl);
        (refine (hc₂.insert 0).subset ?_; rintro _ ⟨Y, hY1, rfl⟩; dsimp only [c₁]
         split_ifs with h; exacts [Or.inr (mem_image_of_mem c₂ (mem_closedInfoStepCompact_iff.mpr
           (subset_closure (mem_infoStep_iff.mpr ⟨Y, ⟨hY1, h⟩, by rw [matLin_zero_apply]⟩)))),
           Or.inl rfl]); exact hc₂]
    · rw [mem_auxCouplingSet_iff]; fin_cases k <;> intro X hX <;> refine ⟨0, hU0, ?_⟩
      · change matLin A 0 - c₁ (compactAdd (compactAffineMap (matLin A) 0 X) 𝕎) = -(matLin B 0)
        rw [map_zero, map_zero, neg_zero, sub_eq_zero, show c₁ _ = 0 from ite_eq_right_iff.mpr
          fun h ↦ absurd h fun hm ↦ (hExt0_diam X hX).not_ge (diam_le_one_of_mem_sensor1D hm)]
      · dsimp only [c₁]; change matLin A (if X ∈ (sensorEnsemble C 𝕍 : Set _) then _ else 0) -
          c₂ _ = -(matLin B 0)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (show X ∈ (sensorEnsemble C 𝕍 : Set _) from
          (((𝔜 1).carrier.isCompact.isClosed.inter (sensorEnsemble C 𝕍).carrier.isClosed
            ).closure_subset (mem_extremeSets_iff.mp hX).1).2) h]; simp [A, B]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let c₂ : Compacts (StateSpace 1) → StateSpace 1 :=
      fun Z ↦ -s1 (sInf ((EuclideanSpace.proj (0 : Fin 1)) '' (Z : Set (StateSpace 1))))
    have hc₂ : Bornology.IsBounded (c₂ '' (𝔜 2 : Set (Compacts (StateSpace 1)))) :=
      (Metric.isBounded_closedBall (x := (0 : StateSpace 1)) (r := 4)).subset fun _ ⟨Z, hZ2, h⟩ ↦
        h ▸ coe_closedBallCompact 4 ▸ mem_closedBallCompact_one_iff.mpr (by
          dsimp only [c₂]; rw [PiLp.neg_apply, single0_eq]
          rcases (Z : Set (StateSpace 1)).eq_empty_or_nonempty with hZe | hZne; · simp [hZe]
          obtain ⟨_, hm, he, _⟩ := exists_sInf_coord0 hZne
          obtain ⟨h1, h2⟩ := (hY2_prop Z hZ2).1 hm; rw [← he]; constructor <;> linarith)
    have hU2_sub : (translatedUnionCompact (𝔜 2) c₂ : Set (StateSpace 1)) ⊆
        (closedInterval1D 0 3 : Set (StateSpace 1)) := coe_translatedUnionCompact_of_isBounded
      hc₂ ▸ (closedInterval1D 0 3).isCompact.isClosed.closure_subset_iff.mpr fun z hz ↦ by
        rcases mem_iUnion₂.mp hz with ⟨Z, hZ2, hzZ⟩
        have hzZ' := mem_compactTranslate_iff.mp (SetLike.mem_coe.mp hzZ)
        obtain ⟨xM, hm, he, hle⟩ := exists_sInf_coord0 ⟨z - c₂ Z, hzZ'⟩
        have h1 := hle _ hzZ'; have hc2v : (c₂ Z) 0 = -(xM 0) := he ▸ by simp [c₂]
        have hd : |(z - c₂ Z) 0 - xM 0| ≤ 3 := dist_stateSpace1_eq _ _ ▸
          (Metric.dist_le_diam_of_mem Z.isCompact.isBounded hzZ' hm).trans (hY2_prop Z hZ2).2
        simp only [PiLp.sub_apply, hc2v, sub_neg_eq_add, abs_le] at h1 hd
        exact ⟨by linarith, by linarith⟩
    refine (extrinsicControlValue_le_of_feasible (hdecoupled_feas c₂ hc₂)).trans ?_
    simp only [extrinsicControlObj, M_diam, Finset.sum_const_zero, zero_add, EReal.coe_le_coe_iff]
    exact (Metric.diam_mono hU2_sub (closedInterval1D 0 3).isCompact.isBounded).trans
      (Metric.diam_le_of_forall_dist_le (by norm_num) fun _ hx _ hy ↦ by
        rw [dist_stateSpace1_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  · rw [le_dualControlValue_iff]; intro 𝔛 μ hfeas
    have hfeas' := isDualControlFeasible_iff.mp hfeas
    have hstep_sub (k : Fin 2) (hk : (𝔜 k.castSucc : Set (Compacts (StateSpace 1))) ⊆
        (𝔛 k.castSucc : Set _)) : (𝔜 k.succ : Set (Compacts (StateSpace 1))) ⊆
        (𝔛 k.succ : Set _) := by
      dsimp only [𝔜]; rw [Fin.val_succ, intrinsicTube_succ, coe_closedInfoStepCompact]
      exact (𝔛 k.succ).carrier.isCompact.isClosed.closure_subset_iff.mpr fun _ hXp ↦
        let ⟨X, ⟨hXk, hXV⟩, hle⟩ := mem_infoStep_iff.mp hXp; (hfeas'.2.1 k).2 <|
          mem_infoStep_iff.mpr ⟨X, ⟨hk hXk, hXV⟩, hle.trans (le_of_eq (by simp [B]))⟩
    have hsub2 := hstep_sub 1 (hstep_sub 0 fun _ hX ↦ (isInformationEnsemble_iff_forall_le.mp
      (𝔛 0).isEnsemble).2 X₀ hfeas'.1 _ (by simpa [𝔜] using hX))
    simp only [dualControlObj, M_diam, Finset.sum_const_zero, zero_add, EReal.coe_le_coe_iff]
    exact (show dist (s1 (0 + -1 + -1)) (s1 (2 + 1 + 1)) = 6 by
        rw [dist_stateSpace1_eq, single0_eq, single0_eq]; norm_num) ▸
      Metric.dist_le_diam_of_mem (ensembleUnion (𝔛 2)).isCompact.isBounded
        (mem_ensembleUnion_iff.mpr ⟨_, hsub2 (h2_mem 0 (by norm_num) (-1) (by norm_num)), rfl⟩)
        (mem_ensembleUnion_iff.mpr ⟨_, hsub2 (h2_mem 2 (by norm_num) 1 (by norm_num)), rfl⟩)
  · have hfCont : Continuous fun x : StateSpace 1 ↦ Real.exp (-(x 0)) :=
      Real.continuous_exp.comp (continuous_neg.comp (EuclideanSpace.proj (0 : Fin 1)).continuous)
    have hM_exp_pos (K : Compacts (StateSpace 1)) (hKne : (K : Set (StateSpace 1)).Nonempty) :
        0 < M_exp K := (show M_exp K = _ from ite_eq_right_iff.mpr fun h ↦ absurd h
      hKne.ne_empty) ▸ EReal.coe_pos.mpr ((Real.exp_pos _).trans_le (le_csSup
        (K.isCompact.image hfCont).bddAbove ⟨hKne.some, hKne.some_mem, rfl⟩))
    let val := extrinsicControlValue 2 A B C hU0 𝕎 𝕍 Set.univ (fun _ ↦ 0) M_exp X₀
    have hval_nn : 0 ≤ val := le_sInf fun v ⟨c, _, hv⟩ ↦ hv ▸ by
      dsimp only [extrinsicControlObj, M_exp]; rw [Finset.sum_const_zero, zero_add]
      split_ifs with h; · rfl
      exact EReal.coe_nonneg.mpr ((Real.exp_pos _).le.trans (le_csSup ((translatedUnionCompact _
        (c 2)).isCompact.image hfCont).bddAbove ⟨_, (nonempty_iff_ne_empty.mpr h).some_mem, rfl⟩))
    have hval0 : val = 0 := le_antisymm (le_of_not_gt fun hlt ↦ by
      obtain ⟨ε, hε0, hεv⟩ := EReal.exists_between_coe_real hlt
      let c₂ : Compacts (StateSpace 1) → StateSpace 1 := fun _ ↦ s1 (2 - Real.log (ε / 2))
      have hc₂ : Bornology.IsBounded (c₂ '' (𝔜 2 : Set (Compacts (StateSpace 1)))) :=
        Bornology.isBounded_singleton.subset (by rintro _ ⟨_, _, rfl⟩; rfl)
      have hle := hεv.le.trans (extrinsicControlValue_le_of_feasible (hdecoupled_feas c₂ hc₂))
      simp only [extrinsicControlObj, M_exp, Finset.sum_const_zero, zero_add] at hle
      split_ifs at hle with hKe; · linarith [EReal.coe_pos.mp hε0, EReal.coe_nonpos.mp hle]
      · have hM : ε ≤ Real.exp (Real.log (ε / 2)) := (EReal.coe_le_coe_iff.mp hle).trans
          (csSup_le ((nonempty_iff_ne_empty.mpr hKe).image _) (Set.forall_mem_image.mpr
            fun z hz ↦ Real.exp_le_exp.mpr <| neg_le.mp <| (isClosed_le continuous_const
              (EuclideanSpace.proj (0 : Fin 1)).continuous).closure_subset_iff.mpr (fun w hw ↦ by
                rcases mem_iUnion₂.mp hw with ⟨Z, hZ2, hwZ⟩; change -(Real.log (ε / 2)) ≤ w 0
                linarith [((hY2_prop Z hZ2).1 (mem_compactTranslate_iff.mp
                  (SetLike.mem_coe.mp hwZ))).1,
                  show (w - c₂ Z) 0 = w 0 - (2 - Real.log (ε / 2)) by simp [c₂]])
              (coe_translatedUnionCompact_of_isBounded hc₂ ▸ hz)))
        rw [Real.exp_log (half_pos (EReal.coe_pos.mp hε0))] at hM
        linarith [EReal.coe_pos.mp hε0]) hval_nn
    refine ⟨hval0, fun ⟨c, hfeas, hmin⟩ ↦ ?_⟩; dsimp only [val] at hval0; rw [hval0] at hmin
    have hc0 : c 2 {0} ∈ (translatedUnionCompact (𝔜 2) (c 2) : Set (StateSpace 1)) := by
      rw [coe_translatedUnionCompact_of_isBounded (by convert hfeas.1 2; rfl)]
      exact subset_closure (mem_biUnion ((show s1 (0 + 0 + 0) = 0 by simp) ▸
        h2_mem 0 (by norm_num) 0 (by norm_num)) (SetLike.mem_coe.mpr
          (mem_compactTranslate_iff.mpr (by rw [sub_self]; rfl))))
    dsimp only [extrinsicControlObj] at hmin; rw [Finset.sum_const_zero, zero_add] at hmin
    exact lt_irrefl (0 : EReal) (hmin ▸ hM_exp_pos _ ⟨_, hc0⟩)

/-- **Counterexample 4 for Section 5.4**:
`B† y` can exit `𝕌` even when `y ∈ B 𝕌`. -/
theorem moorePenrose_exits_controlSet_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let 𝕌 : Set (StateSpace 2) := {u : StateSpace 2 | u 0 ∈ Icc (0 : ℝ) 1 ∧ u 1 = 1}
    let y : StateSpace 2 := EuclideanSpace.single 0 (1 / 2)
    y ∈ (matLin B) '' 𝕌 ∧
      (matLin B : StateSpace 2 →ₗ[ℝ] StateSpace 2).moorePenroseInverse y ∉ 𝕌 := by
  intro B 𝕌 y
  have hBB : B * B = B := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  have hBh : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  have hMP : (matLin B : StateSpace 2 →ₗ[ℝ] StateSpace 2).moorePenroseInverse = matLin B :=
    ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp (coe_matLin B ▸
      Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose (by rw [hBB, hBB]) (by rw [hBB, hBB])
        (by rw [hBB]; exact hBh) (by rw [hBB]; exact hBh))).symm
  refine ⟨⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1), ⟨by norm_num, rfl⟩,
    by ext i; fin_cases i <;> rw [matLin_apply_coord] <;> simp [B, y, Matrix.mulVec, dotProduct]⟩,
    ?_⟩
  rw [hMP]; change matLin B y ∉ 𝕌; rw [show matLin B y = y by
    ext i; fin_cases i <;> rw [matLin_apply_coord] <;> simp [B, y, Matrix.mulVec, dotProduct]]
  exact fun hy ↦ one_ne_zero (hy.2.symm.trans (by simp [y]))

end ExtrinsicControlAndCounterexamples

/-! ### Repaired Theorem 2: Intrinsic Separation & Existence of Minimizers -/

section RepairedTheorem2

/-- Extend `Fin N → PolicySpace n n_u` to `ℕ → PolicySpace n n_u` by zero-padding past `N`. -/
noncomputable def extendPolicy {n n_u : ℕ} (N : ℕ) (μ : Fin N → PolicySpace n n_u) (k : ℕ) :
    PolicySpace n n_u := if h : k < N then μ ⟨k, h⟩ else fun _ ↦ 0

/-- Restriction of `extendPolicy N μ` to `k : Fin N` recovers `μ k`. -/
@[simp, grind =]
theorem extendPolicy_castSucc {n n_u N : ℕ} (μ : Fin N → PolicySpace n n_u) (k : Fin N) :
    extendPolicy N μ k.1 = μ k := by
  unfold extendPolicy; split_ifs with h <;> first | rfl | exact absurd k.isLt h

/-- `extendPolicy N μ` is admissible whenever each `μ k` is admissible and `0 ∈ 𝕌`. -/
theorem isAdmissiblePolicy_extendPolicy {n n_u N : ℕ} {𝕌 : Compacts (StateSpace n_u)}
    (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u))) {μ : Fin N → PolicySpace n n_u}
    (hμ : ∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k)) (k : ℕ) :
    IsAdmissiblePolicy 𝕌 (extendPolicy N μ k) := by
  unfold extendPolicy; split_ifs with hk; exacts [hμ ⟨k, hk⟩, isAdmissiblePolicy_const hU0]

/-- Tightened compact information tube generated by an admissible policy sequence `μ`. -/
noncomputable def tightenTube {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (X₀ : Compacts (StateSpace n)) (μ : ℕ → PolicySpace n n_u)
    (hμ : ∀ k, IsAdmissiblePolicy 𝕌 (μ k)) : ℕ → CompactEnsemble (StateSpace n)
  | 0 => principalEnsemble X₀
  | k + 1 => closedInfoStepCompact A B C 𝕎 𝕍 (tightenTube A B C 𝕎 𝕍 X₀ μ hμ k) (hμ k)

/-- Base step of `tightenTube`. -/
@[simp, grind =]
theorem tightenTube_zero {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (X₀ : Compacts (StateSpace n)) (μ : ℕ → PolicySpace n n_u)
    (hμ : ∀ k, IsAdmissiblePolicy 𝕌 (μ k)) :
    tightenTube A B C 𝕎 𝕍 X₀ μ hμ 0 = principalEnsemble X₀ := by unfold tightenTube; rfl

/-- Inductive step of `tightenTube`. -/
@[simp, grind =]
theorem tightenTube_succ {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (X₀ : Compacts (StateSpace n)) (μ : ℕ → PolicySpace n n_u)
    (hμ : ∀ k, IsAdmissiblePolicy 𝕌 (μ k)) (k : ℕ) : tightenTube A B C 𝕎 𝕍 X₀ μ hμ (k + 1) =
      closedInfoStepCompact A B C 𝕎 𝕍 (tightenTube A B C 𝕎 𝕍 X₀ μ hμ k) (hμ k) := by
  rw [tightenTube]

/-- `tightenTube` is a tight information tube. -/
theorem isTightTube_tightenTube {n n_u n_v : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (X₀ : Compacts (StateSpace n)) (μ : ℕ → PolicySpace n n_u)
    (hμ : ∀ k, IsAdmissiblePolicy 𝕌 (μ k)) : IsTightTube A B C 𝕌 𝕎 𝕍
      (fun k ↦ (tightenTube A B C 𝕎 𝕍 X₀ μ hμ k : Set (Compacts (StateSpace n)))) :=
  isTightTube_iff.mpr ⟨fun k ↦ (tightenTube A B C 𝕎 𝕍 X₀ μ hμ k).isEnsemble, μ,
    fun k ↦ ⟨hμ k, by rw [tightenTube_succ, coe_closedInfoStepCompact]⟩⟩

/-- For any feasible `(𝔛, μ)`, the tightened tube generated by `extendPolicy N μ` is contained
levelwise in `𝔛`. -/
theorem tightenTube_subset_of_feasible {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)} {𝕏 : Set (StateSpace n)}
    {X₀ : Compacts (StateSpace n)} {𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)}
    {μ : Fin N → PolicySpace n n_u} (hfeas : IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ) :
    ∀ k : Fin (N + 1), (tightenTube A B C 𝕎 𝕍 X₀ (extendPolicy N μ)
        (isAdmissiblePolicy_extendPolicy hU0
          fun j ↦ ((isDualControlFeasible_iff.mp hfeas).2.1 j).1)
        k.1 : Set (Compacts (StateSpace n))) ⊆ (𝔛 k : Set (Compacts (StateSpace n))) := by
  have hfeas' := isDualControlFeasible_iff.mp hfeas
  suffices hind : ∀ (m : ℕ) (hm : m < N + 1), (tightenTube A B C 𝕎 𝕍 X₀ (extendPolicy N μ)
      (isAdmissiblePolicy_extendPolicy hU0 fun j ↦ (hfeas'.2.1 j).1) m : Set _) ⊆
      (𝔛 ⟨m, hm⟩ : Set (Compacts (StateSpace n))) from fun k ↦ hind k.1 k.isLt
  intro m; induction m with
  | zero => exact (fun _ X hX ↦ (isInformationEnsemble_iff_forall_le.mp (𝔛 0).isEnsemble).2 X₀
      hfeas'.1 X (by rwa [tightenTube_zero, SetLike.mem_coe, mem_principalEnsemble_iff] at hX))
  | succ m ih =>
    intro hm; have hlt : m < N := Nat.lt_of_succ_lt_succ hm
    rw [tightenTube_succ, coe_closedInfoStepCompact, extendPolicy_castSucc μ ⟨m, hlt⟩]
    exact (𝔛 ⟨m + 1, hm⟩).carrier.isCompact.isClosed.closure_subset_iff.mpr
      ((infoStep_mono A B C 𝕎 𝕍 (ih (hlt.trans (Nat.lt_succ_self N))) _).trans
        (hfeas'.2.1 ⟨m, hlt⟩).2)

/-- Extrinsic objective of a tight trajectory generated by `μ`. -/
noncomputable def tightExtrinsicObj {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v))
    (ℜ M : CompactEnsemble (StateSpace n) → EReal) (ℭ : PolicySpace n n_u → EReal)
    (X₀ : Compacts (StateSpace n)) (μ : Fin N → PolicySpace n n_u)
    (hμ : ∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k)) : EReal :=
  let 𝔛t := fun k : Fin (N + 1) ↦
    tightenTube A B C 𝕎 𝕍 X₀ (extendPolicy N μ) (isAdmissiblePolicy_extendPolicy hU0 hμ) k.1
  (∑ k : Fin N, (ℜ (𝔛t k.castSucc) + ℭ (μ k))) + M (𝔛t (Fin.last N))

/-- Optimal extrinsic value over all tightened feasible trajectories. -/
noncomputable def tightExtrinsicValue {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) (𝕏 : Set (StateSpace n))
    (ℜ M : CompactEnsemble (StateSpace n) → EReal) (ℭ : PolicySpace n n_u → EReal)
    (X₀ : Compacts (StateSpace n)) : EReal :=
  sInf {v : EReal | ∃ (μ : Fin N → PolicySpace n n_u)
    (hμ : ∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k)),
    IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ (fun k ↦ tightenTube A B C 𝕎 𝕍 X₀
      (extendPolicy N μ) (isAdmissiblePolicy_extendPolicy hU0 hμ) k.1) μ ∧
      v = tightExtrinsicObj N A B C hU0 𝕎 𝕍 ℜ M ℭ X₀ μ hμ}

/-- Predicate stating that `μ` induces a tight optimal trajectory for `\label{eq::dcp}`. -/
def IsTightDualMinimizer {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) (𝕏 : Set (StateSpace n))
    (ℜ M : CompactEnsemble (StateSpace n) → EReal) (D₀ : CompactEnsemble (StateSpace n) → ℝ)
    (τ : ℝ) (ℭ : PolicySpace n n_u → EReal) (X₀ : Compacts (StateSpace n))
    (μ : Fin N → PolicySpace n n_u) (hμ : ∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k)) : Prop :=
  IsDualControlMinimizer N A B C 𝕌 𝕎 𝕍 𝕏 (augmentedStageCost ℜ D₀ τ ℭ) M X₀ (fun k ↦
    tightenTube A B C 𝕎 𝕍 X₀ (extendPolicy N μ) (isAdmissiblePolicy_extendPolicy hU0 hμ) k.1) μ

private theorem ereal_add_coe_cancel (x : EReal) (r : ℝ) :
    (x + (r : EReal)) + ((-r : ℝ) : EReal) = x := by
  cases x with | bot => simp | top => simp | coe a => rw [← EReal.coe_add, ← EReal.coe_add]; simp
private theorem dualControlObj_tightenTube_eq {n n_u n_v : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ) {𝕌 : Compacts (StateSpace n_u)}
    (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u))) (𝕎 : Compacts (StateSpace n))
    (𝕍 : Compacts (StateSpace n_v)) (ℜ M : CompactEnsemble (StateSpace n) → EReal)
    {D₀ : CompactEnsemble (StateSpace n) → ℝ} (hD₀_intr : IsIntrinsicMeasure D₀) (τ : ℝ)
    (ℭ : PolicySpace n n_u → EReal) (X₀ : Compacts (StateSpace n))
    (μ : Fin N → PolicySpace n n_u) (hμ : ∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k)) :
    dualControlObj N (augmentedStageCost ℜ D₀ τ ℭ) M (fun k ↦ tightenTube A B C 𝕎 𝕍 X₀
      (extendPolicy N μ) (isAdmissiblePolicy_extendPolicy hU0 hμ) k.1) μ =
      tightExtrinsicObj N A B C hU0 𝕎 𝕍 ℜ M ℭ X₀ μ hμ +
        intrinsicCostValue N A B C hU0 𝕎 𝕍 D₀ τ X₀ := by
  have hD (k : ℕ) : D₀ (tightenTube A B C 𝕎 𝕍 X₀ (extendPolicy N μ)
      (isAdmissiblePolicy_extendPolicy hU0 hμ) k) = D₀ (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k) :=
    intrinsicMeasure_eq_of_isTightTube (isTightTube_tightenTube A B C 𝕎 𝕍 X₀ _ _)
      (isTightTube_intrinsicTube A B C hU0 𝕎 𝕍 X₀) (isIntrinsicallyEquiv_refl _) hD₀_intr k
  have hsum (f : Fin N → ℝ) : ((∑ k : Fin N, f k : ℝ) : EReal) = ∑ k : Fin N, (f k : EReal) :=
    map_sum Real.toERealAddHom f Finset.univ
  dsimp only [dualControlObj, tightExtrinsicObj, intrinsicCostValue, augmentedStageCost]
  simp_rw [hD]; rw [Finset.mul_sum, hsum, add_right_comm _ (M _), ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- **Repaired Theorem 2 (Intrinsic Separation)**:
when `ℜ, M` are extrinsic risk measures, `D₀` is intrinsic and set-monotone, `τ ≥ 0`, and
`0 ∈ 𝕌`, tightening preserves feasibility, preserves `D₀ = D₀(𝔜_k)`, does not increase cost,
splits `dualControlValue = tightExtrinsicValue + intrinsicCostValue`, and makes
`IsTightDualMinimizer` invariant across all `τ ≥ 0`. -/
theorem dualControl_intrinsic_separation {n n_u n_v : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n_u) ℝ) (C : Matrix (Fin n_v) (Fin n) ℝ)
    {𝕌 : Compacts (StateSpace n_u)} (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u)))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) (𝕏 : Set (StateSpace n))
    {ℜ M : CompactEnsemble (StateSpace n) → EReal} (hℜ : IsExtrinsicRisk ℜ)
    (hM : IsExtrinsicRisk M) {D₀ : CompactEnsemble (StateSpace n) → ℝ}
    (hD₀_intr : IsIntrinsicMeasure D₀) (hD₀_mono : ∀ 𝔛 𝔜 : CompactEnsemble (StateSpace n),
      (𝔛 : Set (Compacts (StateSpace n))) ⊆ (𝔜 : Set (Compacts (StateSpace n))) → D₀ 𝔛 ≤ D₀ 𝔜)
    {τ : ℝ} (hτ : 0 ≤ τ) (ℭ : PolicySpace n n_u → EReal) (X₀ : Compacts (StateSpace n)) :
    (∀ (𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n)) (μ : Fin N → PolicySpace n n_u)
      (hfeas : IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ),
      let hμ : ∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k) :=
        fun k ↦ ((isDualControlFeasible_iff.mp hfeas).2.1 k).1
      let 𝔛t := fun k : Fin (N + 1) ↦
        tightenTube A B C 𝕎 𝕍 X₀ (extendPolicy N μ) (isAdmissiblePolicy_extendPolicy hU0 hμ) k.1
      IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛t μ ∧
        (∀ k : Fin (N + 1), D₀ (𝔛t k) = D₀ (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k.1)) ∧
        dualControlObj N (augmentedStageCost ℜ D₀ τ ℭ) M 𝔛t μ ≤
          dualControlObj N (augmentedStageCost ℜ D₀ τ ℭ) M 𝔛 μ) ∧
    (dualControlValue N A B C 𝕌 𝕎 𝕍 𝕏 (augmentedStageCost ℜ D₀ τ ℭ) M X₀ =
      tightExtrinsicValue N A B C hU0 𝕎 𝕍 𝕏 ℜ M ℭ X₀ +
        intrinsicCostValue N A B C hU0 𝕎 𝕍 D₀ τ X₀) ∧
    (∀ (μ : Fin N → PolicySpace n n_u) (hμ : ∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k)),
      IsTightDualMinimizer N A B C hU0 𝕎 𝕍 𝕏 ℜ M D₀ τ ℭ X₀ μ hμ ↔
        IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀
          (fun k ↦ tightenTube A B C 𝕎 𝕍 X₀ (extendPolicy N μ)
            (isAdmissiblePolicy_extendPolicy hU0 hμ) k.1) μ ∧
        tightExtrinsicObj N A B C hU0 𝕎 𝕍 ℜ M ℭ X₀ μ hμ =
          tightExtrinsicValue N A B C hU0 𝕎 𝕍 𝕏 ℜ M ℭ X₀) := by
  have htight (𝔛 : _) (μ : _) (hfeas : IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ) :
      let hμ : ∀ k : Fin N, IsAdmissiblePolicy 𝕌 (μ k) :=
        fun k ↦ ((isDualControlFeasible_iff.mp hfeas).2.1 k).1
      let 𝔛t := fun k : Fin (N + 1) ↦
        tightenTube A B C 𝕎 𝕍 X₀ (extendPolicy N μ) (isAdmissiblePolicy_extendPolicy hU0 hμ) k.1
      IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛t μ ∧ (∀ k, D₀ (𝔛t k) = D₀ (intrinsicTube A B C
        hU0 𝕎 𝕍 X₀ k.1)) ∧ dualControlObj N (augmentedStageCost ℜ D₀ τ ℭ) M 𝔛t μ ≤
        dualControlObj N (augmentedStageCost ℜ D₀ τ ℭ) M 𝔛 μ := by
    intro hμ 𝔛t; have hsub := tightenTube_subset_of_feasible hU0 hfeas
    refine ⟨isDualControlFeasible_iff.mpr ⟨by simp [𝔛t], fun k ↦ ⟨hμ k, by
      simp [𝔛t, coe_closedInfoStepCompact, Fin.val_castSucc, subset_closure]⟩,
      fun k X hX ↦ (isDualControlFeasible_iff.mp hfeas).2.2 k X (hsub k hX)⟩,
      fun k ↦ intrinsicMeasure_eq_of_isTightTube
      (isTightTube_tightenTube A B C 𝕎 𝕍 X₀ _ _) (isTightTube_intrinsicTube A B C hU0 𝕎 𝕍 X₀)
      (isIntrinsicallyEquiv_refl _) hD₀_intr k.1, add_le_add (Finset.sum_le_sum fun k _ ↦
      add_le_add (add_le_add (hℜ.mono (hsub k.castSucc)) (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_left (hD₀_mono _ _ (hsub k.castSucc)) hτ))) le_rfl)
      (hM.mono (hsub (Fin.last N)))⟩
  let rI : ℝ := τ * ∑ k : Fin N, D₀ (intrinsicTube A B C hU0 𝕎 𝕍 X₀ k.castSucc)
  have hval_eq : dualControlValue N A B C 𝕌 𝕎 𝕍 𝕏 (augmentedStageCost ℜ D₀ τ ℭ) M X₀ =
      tightExtrinsicValue N A B C hU0 𝕎 𝕍 𝕏 ℜ M ℭ X₀ +
        intrinsicCostValue N A B C hU0 𝕎 𝕍 D₀ τ X₀ := le_antisymm (by
      have h' : dualControlValue N A B C 𝕌 𝕎 𝕍 𝕏 (augmentedStageCost ℜ D₀ τ ℭ) M X₀ +
          ((-rI : ℝ) : EReal) ≤ tightExtrinsicValue N A B C hU0 𝕎 𝕍 𝕏 ℜ M ℭ X₀ :=
        le_sInf fun _ ⟨μ, hμ, hft, hv⟩ ↦ hv ▸ (add_le_add
          (dualControlObj_tightenTube_eq N A B C hU0 𝕎 𝕍 ℜ M hD₀_intr τ ℭ X₀ μ hμ ▸
            dualControlValue_le_of_feasible (L := augmentedStageCost ℜ D₀ τ ℭ) (M := M) hft)
          le_rfl).trans (ereal_add_coe_cancel _ rI).le
      simpa only [intrinsicCostValue, add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
        add_zero] using add_le_add h' (le_refl (rI : EReal)))
    (le_dualControlValue_iff.mpr fun 𝔛 μ hfeas ↦ by
      obtain ⟨hft, _, hle⟩ := htight 𝔛 μ hfeas
      have hμ := fun k ↦ ((isDualControlFeasible_iff.mp hfeas).2.1 k).1
      refine le_trans ?_ hle; rw [dualControlObj_tightenTube_eq N A B C hU0 𝕎 𝕍 ℜ M hD₀_intr
        τ ℭ X₀ μ hμ]; exact add_le_add (sInf_le ⟨μ, hμ, hft, rfl⟩) le_rfl)
  refine ⟨htight, hval_eq, fun μ hμ ↦ ?_⟩
  dsimp only [IsTightDualMinimizer, IsDualControlMinimizer]
  rw [dualControlObj_tightenTube_eq N A B C hU0 𝕎 𝕍 ℜ M hD₀_intr τ ℭ X₀ μ hμ, hval_eq]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ((ereal_add_coe_cancel _ rI).symm.trans
    (congrArg (· + ((-rI : ℝ) : EReal)) h)).trans (ereal_add_coe_cancel _ rI), (· ▸ rfl)⟩

/-- Specialization of `dualControl_intrinsic_separation` to `dualStageCost` (`ℭ = 0`). -/
theorem dualControl_intrinsic_separation_dualStageCost {n n_u n_v : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ) {𝕌 : Compacts (StateSpace n_u)}
    (hU0 : (0 : StateSpace n_u) ∈ (𝕌 : Set (StateSpace n_u))) (𝕎 : Compacts (StateSpace n))
    (𝕍 : Compacts (StateSpace n_v)) (𝕏 : Set (StateSpace n))
    {ℜ M : CompactEnsemble (StateSpace n) → EReal} (hℜ : IsExtrinsicRisk ℜ)
    (hM : IsExtrinsicRisk M) {D₀ : CompactEnsemble (StateSpace n) → ℝ}
    (hD₀_intr : IsIntrinsicMeasure D₀) (hD₀_mono : ∀ 𝔛 𝔜 : CompactEnsemble (StateSpace n),
      (𝔛 : Set (Compacts (StateSpace n))) ⊆ (𝔜 : Set (Compacts (StateSpace n))) → D₀ 𝔛 ≤ D₀ 𝔜)
    {τ : ℝ} (hτ : 0 ≤ τ) (X₀ : Compacts (StateSpace n)) :
    dualControlValue N A B C 𝕌 𝕎 𝕍 𝕏 (dualStageCost ℜ D₀ τ) M X₀ =
      tightExtrinsicValue N A B C hU0 𝕎 𝕍 𝕏 ℜ M (fun _ ↦ 0) X₀ +
        intrinsicCostValue N A B C hU0 𝕎 𝕍 D₀ τ X₀ := by
  rw [show (dualStageCost (n_u := n_u) ℜ D₀ τ) = augmentedStageCost ℜ D₀ τ (fun _ ↦ 0) from
    funext fun 𝔛 ↦ funext fun μ ↦ dualStageCost_eq_augmentedStageCost_zero ℜ D₀ τ 𝔛 μ]
  exact (dualControl_intrinsic_separation N A B C hU0 𝕎 𝕍 𝕏 hℜ hM hD₀_intr hD₀_mono hτ _ X₀).2.1

end RepairedTheorem2

/-! ### Compactness in `CompactEnsemble`, Existence, and Joint Non-Vacuity Witness -/

section ExistenceOfMinimizers

private theorem isClosed_setOf_isInformationEnsemble (n : ℕ) : IsClosed
    {C : Compacts (Compacts (StateSpace n)) |
      IsInformationEnsemble (C : Set (Compacts (StateSpace n)))} := by
  rw [← isSeqClosed_iff_isClosed]; intro C Cinf hC hCt
  have t0 {f g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0)) (hle : ∀ᶠ k in atTop, f k ≤ g k) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ ↦ zero_le) hle
  have hbot : (⊥ : Compacts (StateSpace n)) ∈ (Cinf : Set _) :=
    let ⟨_, hC0, hb⟩ := Compacts.mem_vietorisLower_iff.mp ((Compacts.isClosed_vietorisLower
      isClosed_singleton).mem_of_tendsto hCt <| Eventually.of_forall fun k ↦ ⟨⊥,
      (hC k).bot_mem, rfl⟩); hb ▸ hC0
  refine ⟨hbot, fun X hX Y ↦ ?_⟩; by_cases hXYb : X ⊓ Y = ⊥; · rwa [hXYb]
  have hXYne : ((X ⊓ Y : Compacts (StateSpace n)) : Set (StateSpace n)).Nonempty :=
    nonempty_iff_ne_empty.mpr fun he ↦ hXYb (Compacts.ext he)
  have hedC := tendsto_iff_edist_tendsto_0.mp hCt
  choose Xs hXsm hXse using fun k ↦ (C k).isCompact.exists_infEDist_eq_edist ⟨⊥, (hC k).bot_mem⟩ X
  have hedX := t0 hedC <| Eventually.of_forall fun k ↦ (edist_comm _ _).trans_le
    ((hXse k).symm.trans_le (by
      rw [edist_comm, Compacts.edist_eq]; exact infEDist_le_hausdorffEDist_of_mem hX))
  let Z : ℕ → Compacts (StateSpace n) := fun k ↦ ⟨(Xs k : Set _) ∩ {z | infEDist z ((X ⊓ Y :
      Compacts (StateSpace n)) : Set _) ≤ edist (Xs k) X},
    (Xs k).isCompact.inter_right (isClosed_le continuous_infEDist continuous_const)⟩
  have hedZ : Tendsto (fun k ↦ edist (Z k) (X ⊓ Y)) atTop (𝓝 0) := t0 hedX ((hedX.eventually
    (gt_mem_nhds ENNReal.zero_lt_top)).mono fun k hk ↦ by
      rw [Compacts.edist_eq]; refine hausdorffEDist_le_of_mem_edist (fun w hw ↦
        let ⟨ξ₀, hξ₀, he⟩ := (X ⊓ Y).isCompact.exists_infEDist_eq_edist hXYne w
        ⟨ξ₀, hξ₀, he ▸ hw.2⟩) fun ξ hξ ↦ by
        obtain ⟨z, hz, hzx⟩ := (Xs k).isCompact.exists_infEDist_eq_edist
          (nonempty_iff_ne_empty.mpr fun he ↦ hk.ne' (by
            rw [Compacts.edist_eq, hausdorffEDist_comm, he]
            exact (hausdorffEDist_empty (hXYne.mono Set.inter_subset_left)).symm)) ξ
        have hle : edist ξ z ≤ edist (Xs k) X := hzx.symm.trans_le (by
          rw [Compacts.edist_eq, hausdorffEDist_comm]
          exact infEDist_le_hausdorffEDist_of_mem hξ.1)
        exact ⟨z, ⟨hz, (infEDist_le_edist_of_mem hξ).trans (edist_comm ξ z ▸ hle)⟩, hle⟩)
  choose W hWm hWe using fun k ↦ Cinf.isCompact.exists_infEDist_eq_edist ⟨⊥, hbot⟩ (Z k)
  exact Cinf.isCompact.isClosed.mem_of_tendsto (tendsto_iff_edist_tendsto_0.mpr (t0
    (by simpa using hedZ.add hedC) <| Eventually.of_forall fun k ↦
      (edist_triangle _ (Z k) _).trans ((add_le_add (((edist_comm (W k) (Z k)).trans
        (hWe k).symm).le.trans (by
          rw [Compacts.edist_eq]; exact infEDist_le_hausdorffEDist_of_mem
            ((inf_of_le_right Set.inter_subset_left : Xs k ⊓ Z k = Z k) ▸ (hC k).inf_mem _
              (hXsm k) _))) le_rfl).trans (add_comm _ _).le))) (Eventually.of_forall hWm)

/-- **Compactness in `CompactEnsemble`**: ensembles supported inside compact `K` form a compact
set in `CompactEnsemble (StateSpace n)`. -/
theorem isCompact_compactEnsemble_vietorisUpper {n : ℕ} (K : Compacts (StateSpace n)) :
    IsCompact {𝔛 : CompactEnsemble (StateSpace n) |
      (𝔛 : Set (Compacts (StateSpace n))) ⊆ Compacts.vietorisUpper (K : Set (StateSpace n))} := by
  rw [(show Isometry (CompactEnsemble.carrier : CompactEnsemble (StateSpace n) →
      Compacts (Compacts (StateSpace n))) from fun _ _ ↦ rfl).isEmbedding.isCompact_iff,
    show (CompactEnsemble.carrier '' _) = {C : Compacts (Compacts (StateSpace n)) |
      IsInformationEnsemble (C : Set (Compacts (StateSpace n)))} ∩ Compacts.vietorisUpper
        (Compacts.vietorisUpper (K : Set (StateSpace n))) from Set.ext fun C ↦
      ⟨fun ⟨𝔛, h𝔛, h⟩ ↦ h ▸ ⟨𝔛.isEnsemble, h𝔛⟩, fun ⟨hE, hU⟩ ↦ ⟨⟨C, hE⟩, hU, rfl⟩⟩]
  exact (Compacts.isCompact_vietorisUpper (Compacts.isCompact_vietorisUpper
    K.isCompact)).inter_left (isClosed_setOf_isInformationEnsemble n)

private theorem lowerSemicontinuous_mul_ereal {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : LowerSemicontinuous f) {τ : ℝ} (hτ : 0 ≤ τ) :
    LowerSemicontinuous (fun x ↦ ((τ * f x : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_const.mul continuous_id)).comp_lowerSemicontinuous
    hf fun _ _ hab ↦ EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hab hτ)

/-- **Repaired Theorem 2 (Existence of Minimizers)**: when `𝕏` is
compact, `ℜ, M` are extrinsic risk measures, `D₀, ℭ` are l.s.c., and `τ ≥ 0`, `dualControlObj`
attains its minimum over any closed nonempty family `ℱ` of feasible trajectories. -/
theorem dualControl_exists_minimizer_of_compact {n n_u n_v : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ) (𝕌 : Compacts (StateSpace n_u))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) {𝕏 : Set (StateSpace n)}
    (h𝕏 : IsCompact 𝕏) (X₀ : Compacts (StateSpace n))
    {ℜ M : CompactEnsemble (StateSpace n) → EReal} (hℜ : IsExtrinsicRisk ℜ)
    (hM : IsExtrinsicRisk M) {D₀ : CompactEnsemble (StateSpace n) → ℝ}
    (hD₀_lsc : LowerSemicontinuous D₀) {τ : ℝ} (hτ : 0 ≤ τ) {ℭ : PolicySpace n n_u → EReal}
    (hℭ_lsc : LowerSemicontinuous ℭ)
    {ℱ : Set ((Fin (N + 1) → CompactEnsemble (StateSpace n)) × (Fin N → PolicySpace n n_u))}
    (hℱ_ne : ℱ.Nonempty) (hℱ_closed : IsClosed ℱ)
    (hℱ_feas : ∀ p ∈ ℱ, IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ p.1 p.2) :
    ∃ pStar ∈ ℱ, IsMinOn (fun p : (Fin (N + 1) → CompactEnsemble (StateSpace n)) ×
      (Fin N → PolicySpace n n_u) ↦ dualControlObj N (augmentedStageCost ℜ D₀ τ ℭ) M p.1 p.2)
      ℱ pStar :=
  LowerSemicontinuousOn.exists_isMinOn hℱ_ne (((isCompact_univ_pi fun _ : Fin (N + 1) ↦
    isCompact_compactEnsemble_vietorisUpper ⟨𝕏, h𝕏⟩).prod (isCompact_univ_pi fun _ : Fin N ↦
    isCompact_univ_pi fun _ ↦ 𝕌.isCompact)).of_isClosed_subset hℱ_closed fun ⟨𝔛, μ⟩ hp ↦
      let h := isDualControlFeasible_iff.mp (hℱ_feas ⟨𝔛, μ⟩ hp)
      ⟨fun k _ X hX ↦ h.2.2 k X hX, fun k _ X _ ↦ isAdmissiblePolicy_iff.mp (h.2.1 k).1 X⟩)
    ((ereal_lsc_add (ereal_lsc_sum fun k _ ↦ ereal_lsc_add (ereal_lsc_add (hℜ.lowerSemicontinuous
      |>.comp ((continuous_apply k.castSucc).comp continuous_fst)) ((lowerSemicontinuous_mul_ereal
      hD₀_lsc hτ).comp ((continuous_apply k.castSucc).comp continuous_fst))) (hℭ_lsc.comp
      ((continuous_apply k).comp continuous_snd))) (hM.lowerSemicontinuous.comp
      ((continuous_apply (Fin.last N)).comp continuous_fst))).lowerSemicontinuousOn ℱ)

/-- Tube-only existence theorem for `dualStageCost` (`ℭ = 0`). -/
theorem dualControl_exists_minimizer_of_compact_tubes {n n_u n_v : ℕ} (N : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ) (𝕌 : Compacts (StateSpace n_u))
    (𝕎 : Compacts (StateSpace n)) (𝕍 : Compacts (StateSpace n_v)) {𝕏 : Set (StateSpace n)}
    (h𝕏 : IsCompact 𝕏) (X₀ : Compacts (StateSpace n))
    {ℜ M : CompactEnsemble (StateSpace n) → EReal} (hℜ : IsExtrinsicRisk ℜ)
    (hM : IsExtrinsicRisk M) {D₀ : CompactEnsemble (StateSpace n) → ℝ}
    (hD₀_lsc : LowerSemicontinuous D₀) {τ : ℝ} (hτ : 0 ≤ τ)
    {ℱ : Set (Fin (N + 1) → CompactEnsemble (StateSpace n))} (hℱ_ne : ℱ.Nonempty)
    (hℱ_closed : IsClosed ℱ) (hℱ_feas : ∀ 𝔛 ∈ ℱ, ∃ μ : Fin N → PolicySpace n n_u,
      IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ) :
    ∃ 𝔛Star ∈ ℱ, IsMinOn (fun 𝔛 ↦ (∑ k : Fin N, dualStageCost ℜ D₀ τ (𝔛 k.castSucc)
        (fun _ : Compacts (StateSpace n) ↦ (0 : StateSpace n_u))) + M (𝔛 (Fin.last N)))
      ℱ 𝔛Star :=
  LowerSemicontinuousOn.exists_isMinOn hℱ_ne ((isCompact_univ_pi fun _ : Fin (N + 1) ↦
    isCompact_compactEnsemble_vietorisUpper ⟨𝕏, h𝕏⟩).of_isClosed_subset hℱ_closed
    fun 𝔛 h𝔛 k _ X hX ↦ let ⟨_, hf⟩ := hℱ_feas 𝔛 h𝔛; (isDualControlFeasible_iff.mp hf).2.2 k X hX)
    ((ereal_lsc_add (ereal_lsc_sum fun k _ ↦ ereal_lsc_add (hℜ.lowerSemicontinuous.comp
      (continuous_apply k.castSucc)) ((lowerSemicontinuous_mul_ereal hD₀_lsc hτ).comp
      (continuous_apply k.castSucc))) (hM.lowerSemicontinuous.comp
      (continuous_apply (Fin.last N)))).lowerSemicontinuousOn ℱ)

/-- **Joint non-vacuity witness** satisfying ALL hypotheses of both
`dualControl_intrinsic_separation` and `dualControl_exists_minimizer_of_compact` simultaneously on
a non-singleton closed compact feasible family. -/
theorem dualControl_separation_and_existence_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let 𝕌 : Compacts (StateSpace 1) := closedBallCompact 1
    let hU0 : (0 : StateSpace 1) ∈ (𝕌 : Set (StateSpace 1)) :=
      mem_closedBallCompact_one_iff.mpr (by simp)
    let 𝕎 : Compacts (StateSpace 1) := {(0 : StateSpace 1)}; let 𝕍 := closedBallCompact (n := 1) 1
    let 𝕏 : Set (StateSpace 1) := (closedBallCompact (n := 1) 1 : Set (StateSpace 1))
    let X₀ : Compacts (StateSpace 1) := {(0 : StateSpace 1)}
    let ℜ : CompactEnsemble (StateSpace 1) → EReal :=
      fun 𝔛 ↦ ((Metric.diam (ensembleUnion 𝔛 : Set (StateSpace 1)) : ℝ) : EReal)
    let D₀ : CompactEnsemble (StateSpace 1) → ℝ := maxDiamDeviation
    let ℭ : PolicySpace 1 1 → EReal := fun _ ↦ 0
    IsExtrinsicRisk ℜ ∧ IsIntrinsicMeasure D₀ ∧ (∀ 𝔛 𝔜 : CompactEnsemble (StateSpace 1),
      (𝔛 : Set (Compacts (StateSpace 1))) ⊆ (𝔜 : Set (Compacts (StateSpace 1))) →
      D₀ 𝔛 ≤ D₀ 𝔜) ∧ IsCompact 𝕏 ∧ LowerSemicontinuous D₀ ∧ LowerSemicontinuous ℭ ∧
      ∃ ℱ : Set ((Fin 2 → CompactEnsemble (StateSpace 1)) × (Fin 1 → PolicySpace 1 1)),
        ℱ.Nonempty ∧ IsClosed ℱ ∧ (∃ p₁ ∈ ℱ, ∃ p₂ ∈ ℱ, p₁ ≠ p₂) ∧
        (∀ p ∈ ℱ, IsDualControlFeasible 1 A B C 𝕌 𝕎 𝕍 𝕏 X₀ p.1 p.2) ∧
        (dualControlValue 1 A B C 𝕌 𝕎 𝕍 𝕏 (augmentedStageCost ℜ D₀ 1 ℭ) ℜ X₀ =
          tightExtrinsicValue 1 A B C hU0 𝕎 𝕍 𝕏 ℜ ℜ ℭ X₀ +
            intrinsicCostValue 1 A B C hU0 𝕎 𝕍 D₀ 1 X₀) ∧
        (∃ pStar ∈ ℱ, IsMinOn (fun p : (Fin 2 → CompactEnsemble (StateSpace 1)) ×
          (Fin 1 → PolicySpace 1 1) ↦ dualControlObj 1 (augmentedStageCost ℜ D₀ 1 ℭ) ℜ p.1 p.2)
          ℱ pStar) := by
  intro A B C 𝕌 hU0 𝕎 𝕍 𝕏 X₀ ℜ D₀ ℭ
  have hℜ : IsExtrinsicRisk ℜ := ⟨_, ⟨(continuous_coe_real_ereal.comp
    (isDeviationFun_diam 1).continuous).lowerSemicontinuous, fun _ L hKL ↦
      EReal.coe_le_coe_iff.mpr (Metric.diam_mono hKL L.isCompact.isBounded)⟩, fun _ ↦ rfl⟩
  have hD_mono : ∀ 𝔛 𝔜 : CompactEnsemble (StateSpace 1), (𝔛 : Set (Compacts (StateSpace 1))) ⊆
      (𝔜 : Set _) → D₀ 𝔛 ≤ D₀ 𝔜 := fun _ _ hs ↦ maxDiamDeviation_le fun _ hX ↦
    diam_le_maxDiamDeviation (hs hX)
  have hm {a b : StateSpace 1} : ∀ X ∈ (singletonEnsemble a : Set (Compacts (StateSpace 1))),
      ∃ Y ∈ (singletonEnsemble b : Set (Compacts (StateSpace 1))), edist X Y ≤ edist a b :=
    fun _ hX ↦ (mem_singletonEnsemble_iff.mp hX).elim (fun h ↦ h ▸ ⟨⊥, by simp, by simp⟩)
      (fun h ↦ h ▸ ⟨{b}, by simp, by simp [Compacts.edist_eq, hausdorffEDist_singleton]⟩)
  let famMap : StateSpace 1 → (Fin 2 → CompactEnsemble (StateSpace 1)) ×
      (Fin 1 → PolicySpace 1 1) := fun u ↦ (fun k ↦ if k = 0 then principalEnsemble X₀ else
    singletonEnsemble u, fun _ _ ↦ u); let ℱ := famMap '' (𝕌 : Set (StateSpace 1))
  have hℱ_cl : IsClosed ℱ := (𝕌.isCompact.image ((continuous_pi fun k ↦ by
    by_cases hk : k = 0; · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]; exact EMetric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε,
        fun v huv ↦ (hausdorffEDist_le_of_mem_edist hm fun X hX ↦
          let ⟨Y, hY, h⟩ := hm X hX; ⟨Y, hY, edist_comm u v ▸ h⟩).trans_lt huv⟩).prodMk
    (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id))).isClosed
  have hℱ_feas : ∀ p ∈ ℱ, IsDualControlFeasible 1 A B C 𝕌 𝕎 𝕍 𝕏 X₀ p.1 p.2 := by
    rintro _ ⟨u, hu, rfl⟩; refine isDualControlFeasible_iff.mpr ⟨by simp [famMap], fun k ↦
      ⟨isAdmissiblePolicy_const hu, fun Xp hXp ↦ ?_⟩, fun k X hX ↦ ?_⟩
    · fin_cases k; simpa [famMap, A, B, 𝕎, mem_singletonEnsemble_iff] using
        infoStep_zero_subset_bot_or_sing C (1 : Matrix (Fin 1) (Fin 1) ℝ) 𝕍 _ (fun _ _ ↦
          by rw [matLin_one]) (subset_closure hXp)
    · dsimp only [famMap] at hX; split_ifs at hX
      · exact fun z hz ↦ (show z = 0 from mem_principalEnsemble_iff.mp hX hz) ▸ hU0
      · rcases mem_singletonEnsemble_iff.mp hX with rfl | rfl
        exacts [empty_subset _, singleton_subset_iff.mpr hu]
  exact ⟨hℜ, (isIntrinsicDeviation_maxDiam 1).intrinsic, hD_mono, 𝕌.isCompact,
    (continuous_maxDiamDeviation 1).lowerSemicontinuous, lowerSemicontinuous_const, ℱ,
    ⟨famMap 0, 0, hU0, rfl⟩, hℱ_cl, ⟨famMap 0, ⟨0, hU0, rfl⟩, famMap (s1 1),
      ⟨s1 1, mem_closedBallCompact_one_iff.mpr (by simp), rfl⟩, fun h ↦ one_ne_zero
        ((single0_eq 1).symm.trans (congrArg (fun p ↦ (p.2 0 ⊥) 0) h).symm)⟩, hℱ_feas,
    (dualControl_intrinsic_separation 1 A B C hU0 𝕎 𝕍 𝕏 hℜ hℜ
      (isIntrinsicDeviation_maxDiam 1).intrinsic hD_mono zero_le_one ℭ X₀).2.1,
    dualControl_exists_minimizer_of_compact 1 A B C 𝕌 𝕎 𝕍 𝕌.isCompact X₀ hℜ hℜ
      (continuous_maxDiamDeviation 1).lowerSemicontinuous zero_le_one lowerSemicontinuous_const
      ⟨famMap 0, 0, hU0, rfl⟩ hℱ_cl hℱ_feas⟩

end ExistenceOfMinimizers

/-! ### Section 5.5: Recursive feasibility and terminal Lyapunov value descent -/

section RecursiveFeasibilityAndStability

private theorem isDualControlFeasible_snoc {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝕏 : Set (StateSpace n)} {X₀ X₁ X₀Plus : Compacts (StateSpace n)}
    {𝔛 : Fin (N + 2) → CompactEnsemble (StateSpace n)} {μ : Fin (N + 1) → PolicySpace n n_u}
    (hf : IsDualControlFeasible (N + 1) A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ) (h1 : X₁ ≤ X₀)
    (h1s : X₁ ∈ sensorEnsemble C 𝕍) (hP : X₀Plus ≤ compactAdd (compactAffineMap (matLin A)
      (matLin B (μ 0 X₁)) X₁) 𝕎) {𝔛n : CompactEnsemble (StateSpace n)} {μn : PolicySpace n n_u}
    (hμ : IsAdmissiblePolicy 𝕌 μn) (hs : infoStep A B C 𝕎 𝕍 (𝔛 (Fin.last (N + 1)) : Set _) μn ⊆
      (𝔛n : Set _)) (hx : ∀ X ∈ (𝔛n : Set (Compacts (StateSpace n))), (X : Set _) ⊆ 𝕏) :
    IsDualControlFeasible (N + 1) A B C 𝕌 𝕎 𝕍 𝕏 X₀Plus (Fin.snoc (fun j : Fin (N + 1) ↦
      𝔛 j.succ) 𝔛n) (Fin.snoc (fun j : Fin N ↦ μ j.succ) μn) :=
  have hf' := isDualControlFeasible_iff.mp hf
  isDualControlFeasible_iff.mpr ⟨by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact (hf'.2.1 0).2 (mem_infoStep_iff.mpr ⟨X₁,
      ⟨(isInformationEnsemble_iff_forall_le.mp (𝔛 0).isEnsemble).2 X₀ hf'.1 _ h1, h1s⟩, hP⟩),
    Fin.lastCases (by simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact ⟨hμ, hs⟩)
      (fun j ↦ by simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ]; exact hf'.2.1 j.succ),
    Fin.lastCases (fun X h ↦ hx X (by simpa using h))
      (fun j X h ↦ hf'.2.2 j.succ X (by simpa using h))⟩

/-- **Recursive feasibility**: given a compact control-invariant
terminal ensemble `𝔛_s` inside `𝕏`, any feasible `(N + 1)`-step trajectory terminating inside
`𝔛_s` remains feasible after `X₁ ≤ X₀` (`X₁ ∈ 𝔙`) and `X₀⁺ ≤ A X₁ + B μ₀(X₁) + 𝕎`. -/
theorem recursiveFeasibility_of_terminalInvariant {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝕏 : Set (StateSpace n)} {𝔛_s : CompactEnsemble (StateSpace n)}
    (hinv : IsControlInvariant A B C 𝕌 𝕎 𝕍 (𝔛_s : Set (Compacts (StateSpace n))))
    (h𝔛s_state : ∀ X ∈ (𝔛_s : Set (Compacts (StateSpace n))), (X : Set (StateSpace n)) ⊆ 𝕏)
    {X₀ X₁ X₀Plus : Compacts (StateSpace n)} {𝔛 : Fin (N + 2) → CompactEnsemble (StateSpace n)}
    {μ : Fin (N + 1) → PolicySpace n n_u}
    (hfeas : IsDualControlFeasible (N + 1) A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ)
    (hterm : (𝔛 (Fin.last (N + 1)) : Set (Compacts (StateSpace n))) ⊆
      (𝔛_s : Set (Compacts (StateSpace n)))) (hX₁_le : X₁ ≤ X₀)
    (hX₁_sens : X₁ ∈ sensorEnsemble C 𝕍)
    (hX₀Plus : X₀Plus ≤ compactAdd (compactAffineMap (matLin A) (matLin B (μ 0 X₁)) X₁) 𝕎) :
    ∃ (𝔛' : Fin (N + 2) → CompactEnsemble (StateSpace n)) (μ' : Fin (N + 1) → PolicySpace n n_u),
      IsDualControlFeasible (N + 1) A B C 𝕌 𝕎 𝕍 𝕏 X₀Plus 𝔛' μ' ∧
        (𝔛' (Fin.last (N + 1)) : Set (Compacts (StateSpace n))) ⊆
          (𝔛_s : Set (Compacts (StateSpace n))) :=
  let ⟨_, μ_s, hμs_adm, hμs_inv⟩ := isControlInvariant_iff.mp hinv
  ⟨_, _, isDualControlFeasible_snoc hfeas hX₁_le hX₁_sens hX₀Plus hμs_adm
    ((infoStep_mono A B C 𝕎 𝕍 hterm μ_s).trans hμs_inv) h𝔛s_state, by rw [Fin.snoc_last]⟩

/-- **Terminal Lyapunov value descent**: if for every `𝔛` there exists an admissible policy
keeping `closedInfoStepCompact A B C 𝕎 𝕍 𝔛 hμ` inside `𝕏` and satisfying
`L 𝔛 μ + M (closedInfoStepCompact A B C 𝕎 𝕍 𝔛 hμ) ≤ M 𝔛`, shifting any feasible `(N + 1)`-step
trajectory after `X₁ ≤ X₀` (`X₁ ∈ 𝔙`) and `X₀⁺ ≤ A X₁ + B μ₀(X₁) + 𝕎` descends both
`dualControlObj` and `dualControlValue` by `L (𝔛 0) (μ 0)`. -/
theorem valueDescent_of_terminalLyapunov {n n_u n_v N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n_u) ℝ} {C : Matrix (Fin n_v) (Fin n) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {𝕏 : Set (StateSpace n)} {L : CompactEnsemble (StateSpace n) → PolicySpace n n_u → EReal}
    {M : CompactEnsemble (StateSpace n) → EReal}
    (hLyap : ∀ 𝔛 : CompactEnsemble (StateSpace n), ∃ (μ : PolicySpace n n_u)
      (hμ : IsAdmissiblePolicy 𝕌 μ),
      (∀ X ∈ (closedInfoStepCompact A B C 𝕎 𝕍 𝔛 hμ : Set (Compacts (StateSpace n))),
        (X : Set (StateSpace n)) ⊆ 𝕏) ∧ L 𝔛 μ + M (closedInfoStepCompact A B C 𝕎 𝕍 𝔛 hμ) ≤ M 𝔛)
    {X₀ X₁ X₀Plus : Compacts (StateSpace n)} {𝔛 : Fin (N + 2) → CompactEnsemble (StateSpace n)}
    {μ : Fin (N + 1) → PolicySpace n n_u}
    (hfeas : IsDualControlFeasible (N + 1) A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ) (hX₁_le : X₁ ≤ X₀)
    (hX₁_sens : X₁ ∈ sensorEnsemble C 𝕍)
    (hX₀Plus : X₀Plus ≤ compactAdd (compactAffineMap (matLin A) (matLin B (μ 0 X₁)) X₁) 𝕎) :
    ∃ (𝔛' : Fin (N + 2) → CompactEnsemble (StateSpace n)) (μ' : Fin (N + 1) → PolicySpace n n_u),
      IsDualControlFeasible (N + 1) A B C 𝕌 𝕎 𝕍 𝕏 X₀Plus 𝔛' μ' ∧
        dualControlObj (N + 1) L M 𝔛' μ' + L (𝔛 0) (μ 0) ≤ dualControlObj (N + 1) L M 𝔛 μ ∧
        dualControlValue (N + 1) A B C 𝕌 𝕎 𝕍 𝕏 L M X₀Plus + L (𝔛 0) (μ 0) ≤
          dualControlObj (N + 1) L M 𝔛 μ := by
  obtain ⟨μt, hμt, hts, htd⟩ := hLyap (𝔛 (Fin.last (N + 1)))
  let 𝔛t := closedInfoStepCompact A B C 𝕎 𝕍 (𝔛 (Fin.last (N + 1))) hμt
  let 𝔛' : Fin (N + 2) → CompactEnsemble (StateSpace n) := Fin.snoc (fun j ↦ 𝔛 j.succ) 𝔛t
  let μ' : Fin (N + 1) → PolicySpace n n_u := Fin.snoc (fun j ↦ μ j.succ) μt
  have hf_out := isDualControlFeasible_snoc hfeas hX₁_le hX₁_sens hX₀Plus hμt
    (coe_closedInfoStepCompact A B C 𝕎 𝕍 _ hμt ▸ subset_closure) hts
  have hdec : dualControlObj (N + 1) L M 𝔛' μ' + L (𝔛 0) (μ 0) ≤
      dualControlObj (N + 1) L M 𝔛 μ := by
    dsimp only [dualControlObj]; rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [𝔛', μ', Fin.snoc_castSucc, Fin.castSucc_succ, Fin.succ_last, Fin.snoc_last]
    refine (le_of_eq (by ac_rfl)).trans (add_le_add (le_refl (L (𝔛 0) (μ 0) + ∑ j : Fin N,
      L (𝔛 j.succ.castSucc) (μ j.succ))) htd)
  exact ⟨𝔛', μ', hf_out, hdec, (add_le_add (dualControlValue_le_of_feasible hf_out) le_rfl).trans
    hdec⟩

end RecursiveFeasibilityAndStability

end Papers.arxiv_2307_04146
