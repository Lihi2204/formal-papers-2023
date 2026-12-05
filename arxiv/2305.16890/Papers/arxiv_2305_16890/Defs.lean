module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import CslibFrontier.Probability.IID
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Core Definitions for Universal Weak Coresets (`arXiv:2305.16890`)

This module defines clustering instances, fractional assignments, constrained clustering costs,
optimal clustering costs, multi-labeled instances, $\alpha$-universal weak coresets
(Definition 1, `main.tex:315-334`), and a step-counted metric-oracle randomized algorithm model
used to track exact operation counts alongside `PMF` output distributions.

## Main definitions

* `Papers.arxiv_2305_16890.ClusteringInstance`: weighted metric clustering instance
  `(X, F, w, k)`.
* `Papers.arxiv_2305_16890.WeightedSubset`: weighted finite subset `(S, v)` of clients.
* `Papers.arxiv_2305_16890.IsAssignment`, `IsConsistentWith`, `IsValidTarget`: fractional
  assignments $\sigma : X \times [k] \to \mathbb{R}_{\ge 0}$ and cluster-weight profiles $\Gamma$.
* `Papers.arxiv_2305_16890.assignCost`, `constrainedCost`, `optCost`, `unconstrainedCost`,
  `unconstrainedOpt`: constrained and unconstrained $(k, z)$-clustering objectives.
* `Papers.arxiv_2305_16890.SatisfiesUniversalWeakCoreset`, `IsUniversalWeakCoreset`:
  $\alpha$-universal weak coreset (Definition 1, `def:core`).
* `Papers.arxiv_2305_16890.MultiLabeledInstance`, `multiConstrainedCost`, `multiOptCost`,
  `IsMultiUniversalWeakCoreset`: multi-labeled extension (`main.tex:515-558`).
* `Papers.arxiv_2305_16890.MetricProg`: genuine metric-oracle randomized algorithm tree
  whose `eval` produces the exact output `PMF` and whose `cost` counts every distance query and
  finite-support sampling scan.

## Main results

* `Papers.arxiv_2305_16890.exists_min_assignment`: attainment of `constrainedCost` on the
  compact transportation polytope whenever `IsValidTarget X w Γ`.
* `Papers.arxiv_2305_16890.unconstrainedCost_le_constrainedCost`: unconstrained clustering cost
  lower-bounds every constrained clustering cost.
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

/-- A clustering instance `(X, F, w, k)` in a metric space `𝒳`, where `clients` is the finite set
`X`, `facilities` is the set `F` of potential center locations, `weight` is the non-negative weight
function `w : 𝒳 → ℝ≥0`, and `k` is the number of clusters (`main.tex:294-295`). -/
@[ext]
structure ClusteringInstance (𝒳 : Type*) where
  /-- Finite set `X` of input client points. -/
  clients : Finset 𝒳
  /-- Set `F` of potential center (facility) locations. -/
  facilities : Set 𝒳
  /-- Non-negative weight function `w` on client points. -/
  weight : 𝒳 → ℝ≥0
  /-- Number of clusters `k`. -/
  k : ℕ

/-- A weighted finite point set `(S, v)` representing a coreset summary (`main.tex:316`). -/
@[ext]
structure WeightedSubset (𝒳 : Type*) where
  /-- Underlying finite set of representative points `S`. -/
  points : Finset 𝒳
  /-- Non-negative weight function `v` on `S`. -/
  weight : 𝒳 → ℝ≥0

/-- A candidate universal weak coreset tuple `(J, S, v)` consisting of a finite center set `J`
and a weighted subset `(S, v)` of clients (`main.tex:316`). -/
@[ext]
structure WeakCoreset (𝒳 : Type*) where
  /-- Finite set `J` of candidate center locations. -/
  centers : Finset 𝒳
  /-- Weighted subset `(S, v)` of representative clients. -/
  summary : WeightedSubset 𝒳

/-- The size `|J| + |S|` of a weak coreset `(J, S, v)` (`main.tex:333`). -/
def WeakCoreset.size {𝒳 : Type*} (wc : WeakCoreset 𝒳) : ℕ :=
  wc.centers.card + wc.summary.points.card

@[simp]
theorem WeakCoreset.size_mk {𝒳 : Type*} (J : Finset 𝒳) (S : WeightedSubset 𝒳) :
    (WeakCoreset.mk J S).size = J.card + S.points.card := by rfl

/-- Total weight `∑ x ∈ X, w x` of a finite weighted point set. -/
def totalWeight {𝒳 : Type*} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) : ℝ≥0 :=
  ∑ x ∈ X, w x

theorem totalWeight_eq_sum {𝒳 : Type*} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) :
    totalWeight X w = ∑ x ∈ X, w x := by rfl

@[simp]
theorem totalWeight_empty {𝒳 : Type*} (w : 𝒳 → ℝ≥0) : totalWeight ∅ w = 0 := by
  simp [totalWeight]

/-- A fractional assignment `σ : 𝒳 → Fin k → ℝ≥0` assigns each client `x ∈ X` its full weight
`w x` across the `k` clusters (`main.tex:297`). -/
def IsAssignment {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (σ : 𝒳 → Fin k → ℝ≥0) : Prop :=
  ∀ x ∈ X, ∑ i : Fin k, σ x i = w x

theorem isAssignment_iff {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {σ : 𝒳 → Fin k → ℝ≥0} :
    IsAssignment X w σ ↔ ∀ x ∈ X, ∑ i : Fin k, σ x i = w x := by rfl

/-- An assignment `σ` is consistent with cluster-weight tuple `Γ` (`σ ∼ Γ`) if every cluster `i`
receives total weight `Γ i` (`main.tex:298-299`). -/
def IsConsistentWith {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (Γ : Fin k → ℝ≥0) (σ : 𝒳 → Fin k → ℝ≥0) : Prop :=
  IsAssignment X w σ ∧ ∀ i : Fin k, ∑ x ∈ X, σ x i = Γ i

theorem isConsistentWith_iff {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {Γ : Fin k → ℝ≥0} {σ : 𝒳 → Fin k → ℝ≥0} :
    IsConsistentWith X w Γ σ ↔ IsAssignment X w σ ∧ ∀ i : Fin k, ∑ x ∈ X, σ x i = Γ i := by rfl

theorem IsConsistentWith.isAssignment {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {Γ : Fin k → ℝ≥0} {σ : 𝒳 → Fin k → ℝ≥0} (h : IsConsistentWith X w Γ σ) :
    IsAssignment X w σ := h.1

theorem IsConsistentWith.sum_cluster {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {Γ : Fin k → ℝ≥0} {σ : 𝒳 → Fin k → ℝ≥0} (h : IsConsistentWith X w Γ σ) (i : Fin k) :
    ∑ x ∈ X, σ x i = Γ i := h.2 i

/-- A cluster-weight tuple `Γ : Fin k → ℝ≥0` is valid for `(X, w)` when its entries sum to the
total client weight `∑ x ∈ X, w x` (`main.tex:297`). -/
def IsValidTarget {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (Γ : Fin k → ℝ≥0) : Prop :=
  ∑ i : Fin k, Γ i = totalWeight X w

theorem isValidTarget_iff {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {Γ : Fin k → ℝ≥0} :
    IsValidTarget X w Γ ↔ ∑ i : Fin k, Γ i = totalWeight X w := by rfl

/-- The `k`-tuple of cluster weights induced by an assignment `σ` on `X`. -/
def clusterWeights {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (σ : 𝒳 → Fin k → ℝ≥0) : Fin k → ℝ≥0 :=
  fun i ↦ ∑ x ∈ X, σ x i

theorem clusterWeights_apply {𝒳 : Type*} {k : ℕ} (X : Finset 𝒳) (σ : 𝒳 → Fin k → ℝ≥0) (i : Fin k) :
    clusterWeights X σ i = ∑ x ∈ X, σ x i := by rfl

theorem isValidTarget_clusterWeights {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {σ : 𝒳 → Fin k → ℝ≥0} (hσ : IsAssignment X w σ) :
    IsValidTarget X w (clusterWeights X σ) := by
  unfold IsValidTarget clusterWeights totalWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x hx ↦ hσ x hx

theorem isConsistentWith_clusterWeights {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {σ : 𝒳 → Fin k → ℝ≥0} (hσ : IsAssignment X w σ) :
    IsConsistentWith X w (clusterWeights X σ) σ :=
  ⟨hσ, fun _ ↦ rfl⟩

/-- Every valid target `Γ` admits a consistent product assignment (`σ(x, i) = w(x) Γ(i) / W`). -/
theorem exists_isConsistentWith {𝒳 : Type*} {k : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ) :
    ∃ σ : 𝒳 → Fin k → ℝ≥0, IsConsistentWith X w Γ σ := by
  by_cases hW : totalWeight X w = 0
  · refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
    · intro x hx
      have hwx : w x = 0 := by
        have hsum : ∑ y ∈ X, w y = 0 := hW
        exact (Finset.sum_eq_zero_iff.mp hsum) x hx
      simp [hwx]
    · intro i
      have hΓi : Γ i = 0 := by
        have hsum : ∑ j : Fin k, Γ j = 0 := hΓ.trans hW
        exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      simp [hΓi]
  · refine ⟨fun x i ↦ w x * Γ i / totalWeight X w, ?_, ?_⟩
    · intro x _
      rw [← Finset.sum_div, ← Finset.mul_sum, hΓ, mul_div_cancel_right₀ _ hW]
    · intro i
      rw [← Finset.sum_div, ← Finset.sum_mul]
      change totalWeight X w * Γ i / totalWeight X w = Γ i
      rw [mul_div_cancel_left₀ _ hW]

/-- Every instance with `k > 0` admits at least one valid assignment. -/
theorem exists_isAssignment {𝒳 : Type*} {k : ℕ} (hk : 0 < k) (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) :
    ∃ σ : 𝒳 → Fin k → ℝ≥0, IsAssignment X w σ := by
  classical
  refine ⟨fun x i ↦ if i = ⟨0, hk⟩ then w x else 0, ?_⟩
  intro x _
  simp

/-- The `(k, z)` assignment cost `∑ i, ∑ x ∈ X, σ(x, i) · D(x, c_i)^z` (`main.tex:302`). -/
def assignCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳) (z : ℕ)
    (C : Fin k → 𝒳) (σ : 𝒳 → Fin k → ℝ≥0) : ℝ :=
  ∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * dist x (C i) ^ z

theorem assignCost_eq_sum {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳) (z : ℕ)
    (C : Fin k → 𝒳) (σ : 𝒳 → Fin k → ℝ≥0) :
    assignCost X z C σ = ∑ i : Fin k, ∑ x ∈ X, (σ x i : ℝ) * dist x (C i) ^ z := by rfl

theorem assignCost_nonneg {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳) (z : ℕ)
    (C : Fin k → 𝒳) (σ : 𝒳 → Fin k → ℝ≥0) :
    0 ≤ assignCost X z C σ := by
  unfold assignCost
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The constrained clustering cost `cost_z(X, w, C, Γ)` (`main.tex:302`). -/
noncomputable def constrainedCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) (Γ : Fin k → ℝ≥0) : ℝ :=
  sInf { r : ℝ | ∃ σ : 𝒳 → Fin k → ℝ≥0, IsConsistentWith X w Γ σ ∧ r = assignCost X z C σ }

theorem constrainedCost_eq_sInf {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) (Γ : Fin k → ℝ≥0) :
    constrainedCost X w z C Γ =
      sInf { r : ℝ | ∃ σ : 𝒳 → Fin k → ℝ≥0,
        IsConsistentWith X w Γ σ ∧ r = assignCost X z C σ } := by rfl

theorem constrainedCost_nonneg {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) (Γ : Fin k → ℝ≥0) :
    0 ≤ constrainedCost X w z C Γ := by
  apply Real.sInf_nonneg
  rintro r ⟨σ, _, rfl⟩
  exact assignCost_nonneg X z C σ

theorem constrainedCost_le_assignCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} {z : ℕ} {C : Fin k → 𝒳} {Γ : Fin k → ℝ≥0} {σ : 𝒳 → Fin k → ℝ≥0}
    (hσ : IsConsistentWith X w Γ σ) :
    constrainedCost X w z C Γ ≤ assignCost X z C σ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨τ, _, rfl⟩
    exact assignCost_nonneg X z C τ
  · exact ⟨σ, hσ, rfl⟩

theorem le_constrainedCost_of_forall {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} {z : ℕ} {C : Fin k → 𝒳} {Γ : Fin k → ℝ≥0}
    (hΓ : IsValidTarget X w Γ) {a : ℝ}
    (ha : ∀ σ, IsConsistentWith X w Γ σ → a ≤ assignCost X z C σ) :
    a ≤ constrainedCost X w z C Γ := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isConsistentWith hΓ
  refine le_csInf ⟨assignCost X z C σ₀, σ₀, hσ₀, rfl⟩ ?_
  rintro r ⟨σ, hσ, rfl⟩
  exact ha σ hσ

/-- The transportation polytope of assignments consistent with `Γ` is compact and nonempty, so
`constrainedCost` is attained by an optimal consistent assignment. -/
theorem exists_min_assignment {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} (z : ℕ) (C : Fin k → 𝒳) {Γ : Fin k → ℝ≥0} (hΓ : IsValidTarget X w Γ) :
    ∃ σ : 𝒳 → Fin k → ℝ≥0, IsConsistentWith X w Γ σ ∧
      assignCost X z C σ = constrainedCost X w z C Γ := by
  classical
  let P : Set (X → Fin k → ℝ≥0) :=
    { τ | (∀ x : X, ∑ i : Fin k, τ x i = w x.1) ∧ (∀ i : Fin k, ∑ x : X, τ x i = Γ i) }
  have hP_sub : P ⊆ Set.pi Set.univ fun x : X ↦ Set.pi Set.univ fun _ : Fin k ↦
      Set.Icc (0 : ℝ≥0) (w x.1) := by
    intro τ hτ x _ i _
    refine ⟨bot_le, ?_⟩
    rw [← hτ.1 x]
    exact Finset.single_le_sum (fun j _ ↦ bot_le) (Finset.mem_univ i)
  have hP_closed : IsClosed P := by
    have h1 : IsClosed { τ : X → Fin k → ℝ≥0 | ∀ x : X, ∑ i : Fin k, τ x i = w x.1 } := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
      fun_prop
    have h2 : IsClosed { τ : X → Fin k → ℝ≥0 | ∀ i : Fin k, ∑ x : X, τ x i = Γ i } := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
      fun_prop
    exact h1.inter h2
  have hbox_compact : IsCompact (Set.pi Set.univ fun x : X ↦
      Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ≥0) (w x.1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hP_compact : IsCompact P := hbox_compact.of_isClosed_subset hP_closed hP_sub
  obtain ⟨σ₀, hσ₀⟩ := exists_isConsistentWith hΓ
  have hP_nonempty : P.Nonempty := by
    refine ⟨fun x i ↦ σ₀ x.1 i, fun x ↦ hσ₀.1 x.1 x.2, fun i ↦ ?_⟩
    rw [Finset.univ_eq_attach, Finset.sum_attach X fun x ↦ σ₀ x i]
    exact hσ₀.2 i
  let f : (X → Fin k → ℝ≥0) → ℝ := fun τ ↦
    ∑ i : Fin k, ∑ x : X, (τ x i : ℝ) * dist x.1 (C i) ^ z
  have hf_cont : Continuous f := by fun_prop
  obtain ⟨τ, hτP, hτ_min⟩ := hP_compact.exists_isMinOn hP_nonempty hf_cont.continuousOn
  let σ : 𝒳 → Fin k → ℝ≥0 := fun x i ↦ if hx : x ∈ X then τ ⟨x, hx⟩ i else 0
  have hσ_cons : IsConsistentWith X w Γ σ := by
    refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
    · simp only [σ, hx, ↓reduceDIte]
      exact hτP.1 ⟨x, hx⟩
    · calc
        ∑ x ∈ X, σ x i = ∑ x ∈ X.attach, τ x i := by
          rw [← Finset.sum_attach (s := X) (f := fun x ↦ σ x i)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [σ, x.2, ↓reduceDIte]
        _ = Γ i := by
          rw [← Finset.univ_eq_attach]
          exact hτP.2 i
  have hσ_cost : assignCost X z C σ = f τ := by
    unfold assignCost f
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_attach (s := X) (f := fun x ↦ (σ x i : ℝ) * dist x (C i) ^ z),
      ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [σ, x.2, ↓reduceDIte]
  refine ⟨σ, hσ_cons, le_antisymm ?_ (constrainedCost_le_assignCost hσ_cons)⟩
  rw [hσ_cost]
  apply le_constrainedCost_of_forall hΓ
  intro σ' hσ'
  let τ' : X → Fin k → ℝ≥0 := fun x i ↦ σ' x.1 i
  have hτ'P : τ' ∈ P := by
    refine ⟨fun x ↦ hσ'.1 x.1 x.2, fun i ↦ ?_⟩
    rw [Finset.univ_eq_attach, Finset.sum_attach X fun x ↦ σ' x i]
    exact hσ'.2 i
  have hcost' : assignCost X z C σ' = f τ' := by
    unfold assignCost f τ'
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.univ_eq_attach, Finset.sum_attach X fun x ↦ (σ' x i : ℝ) * dist x (C i) ^ z]
  rw [hcost']
  exact hτ_min hτ'P

/-- Optimal constrained clustering cost `opt_z(X, F, w, Γ)` over all `k`-tuples of centers in `F`
(`main.tex:305`). -/
noncomputable def optCost {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳) (z : ℕ)
    (Γ : Fin inst.k → ℝ≥0) : ℝ :=
  sInf { r : ℝ | ∃ C : Fin inst.k → 𝒳, (∀ i, C i ∈ inst.facilities) ∧
    r = constrainedCost inst.clients inst.weight z C Γ }

theorem optCost_nonneg {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳) (z : ℕ)
    (Γ : Fin inst.k → ℝ≥0) :
    0 ≤ optCost inst z Γ := by
  apply Real.sInf_nonneg
  rintro r ⟨C, _, rfl⟩
  exact constrainedCost_nonneg inst.clients inst.weight z C Γ

theorem optCost_le_constrainedCost {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) {C : Fin inst.k → 𝒳} (hC : ∀ i, C i ∈ inst.facilities) (Γ : Fin inst.k → ℝ≥0) :
    optCost inst z Γ ≤ constrainedCost inst.clients inst.weight z C Γ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨C', _, rfl⟩
    exact constrainedCost_nonneg inst.clients inst.weight z C' Γ
  · exact ⟨C, hC, rfl⟩

theorem le_optCost_of_forall {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳) (z : ℕ)
    (hF : inst.facilities.Nonempty) (Γ : Fin inst.k → ℝ≥0) {a : ℝ}
    (ha : ∀ C : Fin inst.k → 𝒳, (∀ i, C i ∈ inst.facilities) →
      a ≤ constrainedCost inst.clients inst.weight z C Γ) :
    a ≤ optCost inst z Γ := by
  obtain ⟨f₀, hf₀⟩ := hF
  refine le_csInf ⟨constrainedCost inst.clients inst.weight z (fun _ ↦ f₀) Γ,
    fun _ ↦ f₀, fun _ ↦ hf₀, rfl⟩ ?_
  rintro r ⟨C, hC, rfl⟩
  exact ha C hC

/-- Minimum `z`-th power distance from a point `x` to a nonempty finite center set `B`. -/
noncomputable def pointDistPow {𝒳 : Type*} [MetricSpace 𝒳] (z : ℕ) (x : 𝒳) (B : Finset 𝒳) : ℝ :=
  if hB : B.Nonempty then B.inf' hB fun b ↦ dist x b ^ z else 0

theorem pointDistPow_nonneg {𝒳 : Type*} [MetricSpace 𝒳] (z : ℕ) (x : 𝒳) (B : Finset 𝒳) :
    0 ≤ pointDistPow z x B := by
  unfold pointDistPow
  split_ifs with hB
  · exact Finset.le_inf' hB _ fun _ _ ↦ by positivity
  · exact le_rfl

theorem pointDistPow_le {𝒳 : Type*} [MetricSpace 𝒳] (z : ℕ) (x : 𝒳) {B : Finset 𝒳} {b : 𝒳}
    (hb : b ∈ B) :
    pointDistPow z x B ≤ dist x b ^ z := by
  unfold pointDistPow
  have hB : B.Nonempty := ⟨b, hb⟩
  simp only [hB, ↓reduceDIte]
  exact Finset.inf'_le (fun c ↦ dist x c ^ z) hb

theorem exists_mem_pointDistPow_eq {𝒳 : Type*} [MetricSpace 𝒳] (z : ℕ) (x : 𝒳) {B : Finset 𝒳}
    (hB : B.Nonempty) :
    ∃ b ∈ B, dist x b ^ z = pointDistPow z x B := by
  unfold pointDistPow
  simp only [hB, ↓reduceDIte]
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image B (fun c ↦ dist x c ^ z) hB
  refine ⟨b, hb, le_antisymm ?_ (Finset.inf'_le _ hb)⟩
  exact Finset.le_inf' hB _ hmin

theorem pointDistPow_mono_subset {𝒳 : Type*} [MetricSpace 𝒳] (z : ℕ) (x : 𝒳) {B₁ B₂ : Finset 𝒳}
    (hB₁ : B₁.Nonempty) (hsub : B₁ ⊆ B₂) :
    pointDistPow z x B₂ ≤ pointDistPow z x B₁ := by
  obtain ⟨b, hb, hbeq⟩ := exists_mem_pointDistPow_eq z x hB₁
  rw [← hbeq]
  exact pointDistPow_le z x (hsub hb)

/-- Unconstrained `(k, z)`-clustering cost `Φ_z(X, w, B) = ∑ x ∈ X, w(x) · min_{b ∈ B} D(x, b)^z`
for a finite center set `B`. -/
noncomputable def unconstrainedCostSet {𝒳 : Type*} [MetricSpace 𝒳] (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (z : ℕ) (B : Finset 𝒳) : ℝ :=
  ∑ x ∈ X, (w x : ℝ) * pointDistPow z x B

theorem unconstrainedCostSet_eq_sum {𝒳 : Type*} [MetricSpace 𝒳] (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (z : ℕ) (B : Finset 𝒳) :
    unconstrainedCostSet X w z B = ∑ x ∈ X, (w x : ℝ) * pointDistPow z x B := by rfl

theorem unconstrainedCostSet_nonneg {𝒳 : Type*} [MetricSpace 𝒳] (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (z : ℕ) (B : Finset 𝒳) :
    0 ≤ unconstrainedCostSet X w z B := by
  unfold unconstrainedCostSet
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (NNReal.coe_nonneg _) (pointDistPow_nonneg z x B)

theorem unconstrainedCostSet_mono_subset {𝒳 : Type*} [MetricSpace 𝒳] (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (z : ℕ) {B₁ B₂ : Finset 𝒳} (hB₁ : B₁.Nonempty) (hsub : B₁ ⊆ B₂) :
    unconstrainedCostSet X w z B₂ ≤ unconstrainedCostSet X w z B₁ := by
  unfold unconstrainedCostSet
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (pointDistPow_mono_subset z x hB₁ hsub) (NNReal.coe_nonneg _)

/-- Unconstrained `(k, z)`-clustering cost for an ordered `k`-tuple of centers `C : Fin k → 𝒳`. -/
noncomputable def unconstrainedCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) : ℝ :=
  if hk : 0 < k then
    ∑ x ∈ X, (w x : ℝ) *
      (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i ↦ dist x (C i) ^ z)
  else 0

theorem unconstrainedCost_eq_sum {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (hk : 0 < k)
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) :
    unconstrainedCost X w z C =
      ∑ x ∈ X, (w x : ℝ) *
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i ↦ dist x (C i) ^ z) := by
  unfold unconstrainedCost
  simp [hk]

theorem unconstrainedCost_nonneg {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) :
    0 ≤ unconstrainedCost X w z C := by
  unfold unconstrainedCost
  split_ifs with hk
  · refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (NNReal.coe_nonneg _) ?_
    exact Finset.le_inf' _ _ fun _ _ ↦ by positivity
  · exact le_rfl

theorem unconstrainedCost_eq_unconstrainedCostSet {𝒳 : Type*} [MetricSpace 𝒳] [DecidableEq 𝒳]
    {k : ℕ} (hk : 0 < k) (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (z : ℕ) (C : Fin k → 𝒳) :
    unconstrainedCost X w z C =
      unconstrainedCostSet X w z (Finset.univ.image C) := by
  unfold unconstrainedCost unconstrainedCostSet pointDistPow
  simp only [hk, ↓reduceDIte]
  have hne : (Finset.univ.image C).Nonempty :=
    ⟨C ⟨0, hk⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [hne, ↓reduceDIte]
  congr 1
  exact (Finset.inf'_image (s := Finset.univ) (hs := hne)
    (f := C) (g := fun b ↦ dist x b ^ z)).symm

theorem unconstrainedCost_le_assignCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (hk : 0 < k)
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} (z : ℕ) (C : Fin k → 𝒳) {σ : 𝒳 → Fin k → ℝ≥0}
    (hσ : IsAssignment X w σ) :
    unconstrainedCost X w z C ≤ assignCost X z C σ := by
  unfold unconstrainedCost assignCost
  simp only [hk, ↓reduceDIte]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hw : (w x : ℝ) = ∑ i : Fin k, (σ x i : ℝ) := by
    rw [← hσ x hx, NNReal.coe_sum]
  rw [hw, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.inf'_le (fun j ↦ dist x (C j) ^ z) (Finset.mem_univ i)) (NNReal.coe_nonneg _)

theorem unconstrainedCost_le_constrainedCost {𝒳 : Type*} [MetricSpace 𝒳] {k : ℕ} (hk : 0 < k)
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} (z : ℕ) (C : Fin k → 𝒳) {Γ : Fin k → ℝ≥0}
    (hΓ : IsValidTarget X w Γ) :
    unconstrainedCost X w z C ≤ constrainedCost X w z C Γ := by
  apply le_constrainedCost_of_forall hΓ
  intro σ hσ
  exact unconstrainedCost_le_assignCost hk z C hσ.1

/-- Optimal unconstrained `(k, z)`-clustering cost `OPT_unconstrained(X, F, w, k)`. -/
noncomputable def unconstrainedOpt {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ C : Fin inst.k → 𝒳, (∀ i, C i ∈ inst.facilities) ∧
    r = unconstrainedCost inst.clients inst.weight z C }

theorem le_unconstrainedOpt_of_forall {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) (hF : inst.facilities.Nonempty) {a : ℝ}
    (ha : ∀ C : Fin inst.k → 𝒳, (∀ i, C i ∈ inst.facilities) →
      a ≤ unconstrainedCost inst.clients inst.weight z C) :
    a ≤ unconstrainedOpt inst z := by
  unfold unconstrainedOpt
  obtain ⟨f₀, hf₀⟩ := hF
  refine le_csInf ⟨unconstrainedCost inst.clients inst.weight z (fun _ ↦ f₀),
    ⟨fun _ ↦ f₀, fun _ ↦ hf₀, rfl⟩⟩ ?_
  rintro r ⟨C, hC, rfl⟩
  exact ha C hC

theorem unconstrainedOpt_nonneg {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) :
    0 ≤ unconstrainedOpt inst z := by
  apply Real.sInf_nonneg
  rintro r ⟨C, _, rfl⟩
  exact unconstrainedCost_nonneg inst.clients inst.weight z C

theorem unconstrainedOpt_le_unconstrainedCost {𝒳 : Type*} [MetricSpace 𝒳]
    (inst : ClusteringInstance 𝒳) (z : ℕ) {C : Fin inst.k → 𝒳}
    (hC : ∀ i, C i ∈ inst.facilities) :
    unconstrainedOpt inst z ≤ unconstrainedCost inst.clients inst.weight z C := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨C', _, rfl⟩
    exact unconstrainedCost_nonneg inst.clients inst.weight z C'
  · exact ⟨C, hC, rfl⟩

theorem unconstrainedOpt_le_assignCost {𝒳 : Type*} [MetricSpace 𝒳]
    (inst : ClusteringInstance 𝒳) (hk : 0 < inst.k) (z : ℕ) {C : Fin inst.k → 𝒳}
    (hC : ∀ i, C i ∈ inst.facilities) {σ : 𝒳 → Fin inst.k → ℝ≥0}
    (hσ : IsAssignment inst.clients inst.weight σ) :
    unconstrainedOpt inst z ≤ assignCost inst.clients z C σ :=
  (unconstrainedOpt_le_unconstrainedCost inst z hC).trans
    (unconstrainedCost_le_assignCost hk z C hσ)

theorem unconstrainedOpt_le_constrainedCost {𝒳 : Type*} [MetricSpace 𝒳]
    (inst : ClusteringInstance 𝒳) (hk : 0 < inst.k) (z : ℕ) {C : Fin inst.k → 𝒳}
    (hC : ∀ i, C i ∈ inst.facilities) {Γ : Fin inst.k → ℝ≥0}
    (hΓ : IsValidTarget inst.clients inst.weight Γ) :
    unconstrainedOpt inst z ≤ constrainedCost inst.clients inst.weight z C Γ :=
  (unconstrainedOpt_le_unconstrainedCost inst z hC).trans
    (unconstrainedCost_le_constrainedCost hk z C hΓ)

/-- Property (A) of an `α`-universal weak coreset (`main.tex:324-329`) for a given assignment `σ`:
there exists a `k`-tuple `C` of centers in `J` whose assignment cost for `σ` is within `(α + ε)`
of the optimal center set in `F` for `σ`. -/
def SatisfiesCenterApprox {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) (α ε : ℝ) (σ : 𝒳 → Fin inst.k → ℝ≥0) (J : Finset 𝒳) : Prop :=
  ∃ C : Fin inst.k → 𝒳, (∀ i, C i ∈ J) ∧
    ∀ S : Fin inst.k → 𝒳, (∀ i, S i ∈ inst.facilities) →
      assignCost inst.clients z C σ ≤ (α + ε) * assignCost inst.clients z S σ

theorem satisfiesCenterApprox_iff {𝒳 : Type*} [MetricSpace 𝒳] {inst : ClusteringInstance 𝒳}
    {z : ℕ} {α ε : ℝ} {σ : 𝒳 → Fin inst.k → ℝ≥0} {J : Finset 𝒳} :
    SatisfiesCenterApprox inst z α ε σ J ↔
      ∃ C : Fin inst.k → 𝒳, (∀ i, C i ∈ J) ∧
        ∀ S : Fin inst.k → 𝒳, (∀ i, S i ∈ inst.facilities) →
          assignCost inst.clients z C σ ≤ (α + ε) * assignCost inst.clients z S σ := by rfl

/-- Property (B) of an `α`-universal weak coreset (`main.tex:330-332`): for every `k`-tuple of
centers `C` in `J` and every valid target `Γ`, `cost_z(X, w, C, Γ) ∈ (1 ± ε) · cost_z(S, v, C, Γ)`.
Total weight preservation `∑ s ∈ S, v(s) = ∑ x ∈ X, w(x)` ensures every valid `Γ` for `(X, w)` is
also valid for `(S, v)`. -/
def SatisfiesCostPreservation {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) (ε : ℝ) (wc : WeakCoreset 𝒳) : Prop :=
  (wc.summary.points ⊆ inst.clients) ∧
  (totalWeight wc.summary.points wc.summary.weight = totalWeight inst.clients inst.weight) ∧
  ∀ C : Fin inst.k → 𝒳, (∀ i, C i ∈ wc.centers) →
    ∀ Γ : Fin inst.k → ℝ≥0, IsValidTarget inst.clients inst.weight Γ →
      (1 - ε) * constrainedCost wc.summary.points wc.summary.weight z C Γ ≤
        constrainedCost inst.clients inst.weight z C Γ ∧
      constrainedCost inst.clients inst.weight z C Γ ≤
        (1 + ε) * constrainedCost wc.summary.points wc.summary.weight z C Γ

theorem satisfiesCostPreservation_iff {𝒳 : Type*} [MetricSpace 𝒳] {inst : ClusteringInstance 𝒳}
    {z : ℕ} {ε : ℝ} {wc : WeakCoreset 𝒳} :
    SatisfiesCostPreservation inst z ε wc ↔
      (wc.summary.points ⊆ inst.clients) ∧
      (totalWeight wc.summary.points wc.summary.weight = totalWeight inst.clients inst.weight) ∧
      ∀ C : Fin inst.k → 𝒳, (∀ i, C i ∈ wc.centers) →
        ∀ Γ : Fin inst.k → ℝ≥0, IsValidTarget inst.clients inst.weight Γ →
          (1 - ε) * constrainedCost wc.summary.points wc.summary.weight z C Γ ≤
            constrainedCost inst.clients inst.weight z C Γ ∧
          constrainedCost inst.clients inst.weight z C Γ ≤
            (1 + ε) * constrainedCost wc.summary.points wc.summary.weight z C Γ := by rfl

/-- Deterministic event that a realized weak coreset `(J, S, v)` satisfies Definition 1
(`def:core`, `main.tex:315-334`) for a target assignment `σ`. -/
def SatisfiesUniversalWeakCoreset {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) (α ε : ℝ) (σ : 𝒳 → Fin inst.k → ℝ≥0) (wc : WeakCoreset 𝒳) : Prop :=
  (↑wc.centers ⊆ inst.facilities) ∧
  SatisfiesCenterApprox inst z α ε σ wc.centers ∧
  SatisfiesCostPreservation inst z ε wc

theorem satisfiesUniversalWeakCoreset_iff {𝒳 : Type*} [MetricSpace 𝒳]
    {inst : ClusteringInstance 𝒳} {z : ℕ} {α ε : ℝ} {σ : 𝒳 → Fin inst.k → ℝ≥0}
    {wc : WeakCoreset 𝒳} :
    SatisfiesUniversalWeakCoreset inst z α ε σ wc ↔
      (↑wc.centers ⊆ inst.facilities) ∧
      SatisfiesCenterApprox inst z α ε σ wc.centers ∧
      SatisfiesCostPreservation inst z ε wc := by rfl

/-- **Definition 1 (`def:core`, `main.tex:315-334`)**: A randomized `α`-universal weak coreset
with parameter `ε` for a clustering instance `inst` is a distribution `μ : PMF (WeakCoreset 𝒳)`
such that every output in its support satisfies `J ⊆ F`, `S ⊆ X`, and `∑_S v = ∑_X w`, and for
every valid assignment `σ`, properties (A) and (B) hold simultaneously with high probability
(`≥ 99 / 100`, `main.tex:292`). -/
def IsUniversalWeakCoreset {𝒳 : Type*} [MetricSpace 𝒳] (inst : ClusteringInstance 𝒳)
    (z : ℕ) (α ε : ℝ) (μ : PMF (WeakCoreset 𝒳)) : Prop :=
  (∀ wc ∈ μ.support, (↑wc.centers ⊆ inst.facilities) ∧
    wc.summary.points ⊆ inst.clients ∧
    totalWeight wc.summary.points wc.summary.weight = totalWeight inst.clients inst.weight) ∧
  ∀ σ : 𝒳 → Fin inst.k → ℝ≥0, IsAssignment inst.clients inst.weight σ →
    (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
      { wc | SatisfiesUniversalWeakCoreset inst z α ε σ wc }).toReal

theorem isUniversalWeakCoreset_iff {𝒳 : Type*} [MetricSpace 𝒳] {inst : ClusteringInstance 𝒳}
    {z : ℕ} {α ε : ℝ} {μ : PMF (WeakCoreset 𝒳)} :
    IsUniversalWeakCoreset inst z α ε μ ↔
      (∀ wc ∈ μ.support, (↑wc.centers ⊆ inst.facilities) ∧
        wc.summary.points ⊆ inst.clients ∧
        totalWeight wc.summary.points wc.summary.weight = totalWeight inst.clients inst.weight) ∧
      ∀ σ : 𝒳 → Fin inst.k → ℝ≥0, IsAssignment inst.clients inst.weight σ →
        (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
          { wc | SatisfiesUniversalWeakCoreset inst z α ε σ wc }).toReal := by rfl

/-- A multi-labeled clustering instance `(X, F, w, k, ℓ)` with `m` labels (`main.tex:515-518`). -/
@[ext]
structure MultiLabeledInstance (𝒳 : Type*) (m : ℕ) extends ClusteringInstance 𝒳 where
  /-- Label function `ℓ : 𝒳 → Fin m`. -/
  label : 𝒳 → Fin m

/-- The subset `X_j = {x ∈ X | ℓ(x) = j}` of clients with label `j` (`main.tex:518`). -/
def MultiLabeledInstance.labelClass {𝒳 : Type*} {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (j : Fin m) : Finset 𝒳 :=
  inst.clients.filter fun x ↦ inst.label x = j

theorem MultiLabeledInstance.labelClass_eq_filter {𝒳 : Type*} {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (j : Fin m) :
    inst.labelClass j = inst.clients.filter fun x ↦ inst.label x = j := by rfl

/-- Multi-labeled cluster-weight profile `Γ : Fin k → Fin m → ℝ≥0` where `Γ i j` is the total
weight of label-`j` clients assigned to cluster `i` (`main.tex:541`). -/
def IsMultiConsistentWith {𝒳 : Type*} {k m : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (ℓ : 𝒳 → Fin m) (Γ : Fin k → Fin m → ℝ≥0) (σ : 𝒳 → Fin k → ℝ≥0) : Prop :=
  IsAssignment X w σ ∧ ∀ i : Fin k, ∀ j : Fin m,
    ∑ x ∈ X.filter (fun x ↦ ℓ x = j), σ x i = Γ i j

theorem isMultiConsistentWith_iff {𝒳 : Type*} {k m : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {ℓ : 𝒳 → Fin m} {Γ : Fin k → Fin m → ℝ≥0} {σ : 𝒳 → Fin k → ℝ≥0} :
    IsMultiConsistentWith X w ℓ Γ σ ↔
      IsAssignment X w σ ∧ ∀ i : Fin k, ∀ j : Fin m,
        ∑ x ∈ X.filter (fun x ↦ ℓ x = j), σ x i = Γ i j := by rfl

/-- Validity of a multi-labeled cluster-weight profile `Γ` for `(X, w, ℓ)`. -/
def IsValidMultiTarget {𝒳 : Type*} {k m : ℕ} (X : Finset 𝒳) (w : 𝒳 → ℝ≥0)
    (ℓ : 𝒳 → Fin m) (Γ : Fin k → Fin m → ℝ≥0) : Prop :=
  ∀ j : Fin m, ∑ i : Fin k, Γ i j = totalWeight (X.filter fun x ↦ ℓ x = j) w

theorem isValidMultiTarget_iff {𝒳 : Type*} {k m : ℕ} {X : Finset 𝒳} {w : 𝒳 → ℝ≥0}
    {ℓ : 𝒳 → Fin m} {Γ : Fin k → Fin m → ℝ≥0} :
    IsValidMultiTarget X w ℓ Γ ↔
      ∀ j : Fin m, ∑ i : Fin k, Γ i j = totalWeight (X.filter fun x ↦ ℓ x = j) w := by rfl

/-- Multi-labeled cluster-weight matrix induced by an assignment `σ`. -/
def multiClusterWeights {𝒳 : Type*} {k m : ℕ} (X : Finset 𝒳) (ℓ : 𝒳 → Fin m)
    (σ : 𝒳 → Fin k → ℝ≥0) : Fin k → Fin m → ℝ≥0 :=
  fun i j ↦ ∑ x ∈ X.filter (fun x ↦ ℓ x = j), σ x i

theorem multiClusterWeights_apply {𝒳 : Type*} {k m : ℕ} (X : Finset 𝒳) (ℓ : 𝒳 → Fin m)
    (σ : 𝒳 → Fin k → ℝ≥0) (i : Fin k) (j : Fin m) :
    multiClusterWeights X ℓ σ i j = ∑ x ∈ X.filter (fun x ↦ ℓ x = j), σ x i := by rfl

theorem isValidMultiTarget_multiClusterWeights {𝒳 : Type*} {k m : ℕ} {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} {ℓ : 𝒳 → Fin m} {σ : 𝒳 → Fin k → ℝ≥0} (hσ : IsAssignment X w σ) :
    IsValidMultiTarget X w ℓ (multiClusterWeights X ℓ σ) := by
  intro j
  unfold multiClusterWeights totalWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x hx ↦ hσ x (Finset.mem_filter.mp hx).1

theorem isMultiConsistentWith_multiClusterWeights {𝒳 : Type*} {k m : ℕ} {X : Finset 𝒳}
    {w : 𝒳 → ℝ≥0} {ℓ : 𝒳 → Fin m} {σ : 𝒳 → Fin k → ℝ≥0} (hσ : IsAssignment X w σ) :
    IsMultiConsistentWith X w ℓ (multiClusterWeights X ℓ σ) σ :=
  ⟨hσ, fun _ _ ↦ rfl⟩

/-- Constrained clustering cost `cost_z(X, w, C, Γ)` in the multi-labeled setting
(`main.tex:542-544`). -/
noncomputable def multiConstrainedCost {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) (z : ℕ) (C : Fin k → 𝒳) (Γ : Fin k → Fin m → ℝ≥0) : ℝ :=
  sInf { r : ℝ | ∃ σ : 𝒳 → Fin k → ℝ≥0,
    IsMultiConsistentWith X w ℓ Γ σ ∧ r = assignCost X z C σ }

/-- Optimal multi-labeled constrained clustering cost `opt_z(X, F, w, ℓ, Γ)` (`main.tex:545`). -/
noncomputable def multiOptCost {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (z : ℕ) (Γ : Fin inst.k → Fin m → ℝ≥0) : ℝ :=
  sInf { r : ℝ | ∃ C : Fin inst.k → 𝒳, (∀ i, C i ∈ inst.facilities) ∧
    r = multiConstrainedCost inst.clients inst.weight inst.label z C Γ }

theorem multiConstrainedCost_nonneg {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ} (X : Finset 𝒳)
    (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) (z : ℕ) (C : Fin k → 𝒳) (Γ : Fin k → Fin m → ℝ≥0) :
    0 ≤ multiConstrainedCost X w ℓ z C Γ := by
  apply Real.sInf_nonneg
  rintro r ⟨σ, _, rfl⟩
  exact assignCost_nonneg X z C σ

/-- Multi-labeled constrained cost decomposes additively across the `m` label classes `X_j`. -/
theorem multiConstrainedCost_eq_sum_labelClasses {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    (X : Finset 𝒳) (w : 𝒳 → ℝ≥0) (ℓ : 𝒳 → Fin m) (z : ℕ) (C : Fin k → 𝒳)
    {Γ : Fin k → Fin m → ℝ≥0} (hΓ : IsValidMultiTarget X w ℓ Γ) :
    multiConstrainedCost X w ℓ z C Γ =
      ∑ j : Fin m, constrainedCost (X.filter fun x ↦ ℓ x = j) w z C (fun i ↦ Γ i j) := by
  classical
  have hdec : ∀ σ : 𝒳 → Fin k → ℝ≥0,
      assignCost X z C σ =
        ∑ j : Fin m, assignCost (X.filter fun x ↦ ℓ x = j) z C σ := by
    intro σ
    unfold assignCost
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin k)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := X) (t := Finset.univ)
      (g := ℓ) (fun _ _ ↦ Finset.mem_univ _)]
  have hex : ∀ j : Fin m, ∃ σj : 𝒳 → Fin k → ℝ≥0,
      IsConsistentWith (X.filter fun x ↦ ℓ x = j) w (fun i ↦ Γ i j) σj ∧
      assignCost (X.filter fun x ↦ ℓ x = j) z C σj =
        constrainedCost (X.filter fun x ↦ ℓ x = j) w z C (fun i ↦ Γ i j) :=
    fun j ↦ exists_min_assignment z C (hΓ j)
  choose σj hσj_cons hσj_eq using hex
  let σstar : 𝒳 → Fin k → ℝ≥0 := fun x i ↦ σj (ℓ x) x i
  have hσstar_cons : IsMultiConsistentWith X w ℓ Γ σstar := by
    refine ⟨fun x hx ↦ ?_, fun i j ↦ ?_⟩
    · exact (hσj_cons (ℓ x)).1 x (Finset.mem_filter.mpr ⟨hx, rfl⟩)
    · calc
        ∑ x ∈ X.filter (fun x ↦ ℓ x = j), σstar x i =
            ∑ x ∈ X.filter (fun x ↦ ℓ x = j), σj j x i :=
          Finset.sum_congr rfl fun x hx ↦ by
            simp only [σstar, (Finset.mem_filter.mp hx).2]
        _ = Γ i j := (hσj_cons j).2 i
  have hσstar_cost : assignCost X z C σstar =
      ∑ j : Fin m, constrainedCost (X.filter fun x ↦ ℓ x = j) w z C (fun i ↦ Γ i j) := by
    rw [hdec σstar]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hσj_eq j]
    unfold assignCost
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [σstar, (Finset.mem_filter.mp hx).2]
  apply le_antisymm
  · rw [← hσstar_cost]
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨σ, _, rfl⟩
      exact assignCost_nonneg X z C σ
    · exact ⟨σstar, hσstar_cons, rfl⟩
  · refine le_csInf ⟨assignCost X z C σstar, σstar, hσstar_cons, rfl⟩ ?_
    rintro r ⟨σ, hσ, rfl⟩
    rw [hdec σ]
    refine Finset.sum_le_sum fun j _ ↦ constrainedCost_le_assignCost ?_
    refine ⟨fun x hx ↦ hσ.1 x (Finset.mem_filter.mp hx).1, fun i ↦ hσ.2 i j⟩

theorem multiConstrainedCost_le_assignCost {𝒳 : Type*} [MetricSpace 𝒳] {k m : ℕ}
    {X : Finset 𝒳} {w : 𝒳 → ℝ≥0} {ℓ : 𝒳 → Fin m} {z : ℕ} {C : Fin k → 𝒳}
    {Γ : Fin k → Fin m → ℝ≥0} {σ : 𝒳 → Fin k → ℝ≥0}
    (hσ : IsMultiConsistentWith X w ℓ Γ σ) :
    multiConstrainedCost X w ℓ z C Γ ≤ assignCost X z C σ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨τ, _, rfl⟩
    exact assignCost_nonneg X z C τ
  · exact ⟨σ, hσ, rfl⟩

/-- Property (B) in the multi-labeled setting (`main.tex:541-546`). -/
def SatisfiesMultiCostPreservation {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (z : ℕ) (ε : ℝ) (wc : WeakCoreset 𝒳) : Prop :=
  (wc.summary.points ⊆ inst.clients) ∧
  (∀ j : Fin m,
    totalWeight (wc.summary.points.filter fun x ↦ inst.label x = j) wc.summary.weight =
      totalWeight (inst.labelClass j) inst.weight) ∧
  ∀ C : Fin inst.k → 𝒳, (∀ i, C i ∈ wc.centers) →
    ∀ Γ : Fin inst.k → Fin m → ℝ≥0,
      IsValidMultiTarget inst.clients inst.weight inst.label Γ →
      (1 - ε) * multiConstrainedCost wc.summary.points wc.summary.weight inst.label z C Γ ≤
        multiConstrainedCost inst.clients inst.weight inst.label z C Γ ∧
      multiConstrainedCost inst.clients inst.weight inst.label z C Γ ≤
        (1 + ε) * multiConstrainedCost wc.summary.points wc.summary.weight inst.label z C Γ

theorem satisfiesMultiCostPreservation_iff {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    {inst : MultiLabeledInstance 𝒳 m} {z : ℕ} {ε : ℝ} {wc : WeakCoreset 𝒳} :
    SatisfiesMultiCostPreservation inst z ε wc ↔
      (wc.summary.points ⊆ inst.clients) ∧
      (∀ j : Fin m,
        totalWeight (wc.summary.points.filter fun x ↦ inst.label x = j) wc.summary.weight =
          totalWeight (inst.labelClass j) inst.weight) ∧
      ∀ C : Fin inst.k → 𝒳, (∀ i, C i ∈ wc.centers) →
        ∀ Γ : Fin inst.k → Fin m → ℝ≥0,
          IsValidMultiTarget inst.clients inst.weight inst.label Γ →
          (1 - ε) *
              multiConstrainedCost wc.summary.points wc.summary.weight inst.label z C Γ ≤
            multiConstrainedCost inst.clients inst.weight inst.label z C Γ ∧
          multiConstrainedCost inst.clients inst.weight inst.label z C Γ ≤
            (1 + ε) *
              multiConstrainedCost wc.summary.points wc.summary.weight inst.label z C Γ := by
  rfl

/-- Deterministic event that `(J, S, v)` satisfies the multi-labeled `α`-universal weak coreset
conditions (A) and (B) for assignment `σ` (`main.tex:545`). -/
def SatisfiesMultiUniversalWeakCoreset {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (z : ℕ) (α ε : ℝ)
    (σ : 𝒳 → Fin inst.k → ℝ≥0) (wc : WeakCoreset 𝒳) : Prop :=
  (↑wc.centers ⊆ inst.facilities) ∧
  SatisfiesCenterApprox inst.toClusteringInstance z α ε σ wc.centers ∧
  SatisfiesMultiCostPreservation inst z ε wc

theorem satisfiesMultiUniversalWeakCoreset_iff {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    {inst : MultiLabeledInstance 𝒳 m} {z : ℕ} {α ε : ℝ}
    {σ : 𝒳 → Fin inst.k → ℝ≥0} {wc : WeakCoreset 𝒳} :
    SatisfiesMultiUniversalWeakCoreset inst z α ε σ wc ↔
      (↑wc.centers ⊆ inst.facilities) ∧
      SatisfiesCenterApprox inst.toClusteringInstance z α ε σ wc.centers ∧
      SatisfiesMultiCostPreservation inst z ε wc := by rfl

/-- Randomized multi-labeled `α`-universal weak coreset (`main.tex:545, 553-555`). -/
def IsMultiUniversalWeakCoreset {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    (inst : MultiLabeledInstance 𝒳 m) (z : ℕ) (α ε : ℝ)
    (μ : PMF (WeakCoreset 𝒳)) : Prop :=
  (∀ wc ∈ μ.support, (↑wc.centers ⊆ inst.facilities) ∧
    wc.summary.points ⊆ inst.clients ∧
    ∀ j : Fin m,
      totalWeight (wc.summary.points.filter fun x ↦ inst.label x = j) wc.summary.weight =
        totalWeight (inst.labelClass j) inst.weight) ∧
  ∀ σ : 𝒳 → Fin inst.k → ℝ≥0, IsAssignment inst.clients inst.weight σ →
    (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
      { wc | SatisfiesMultiUniversalWeakCoreset inst z α ε σ wc }).toReal

theorem isMultiUniversalWeakCoreset_iff {𝒳 : Type*} [MetricSpace 𝒳] {m : ℕ}
    {inst : MultiLabeledInstance 𝒳 m} {z : ℕ} {α ε : ℝ} {μ : PMF (WeakCoreset 𝒳)} :
    IsMultiUniversalWeakCoreset inst z α ε μ ↔
      (∀ wc ∈ μ.support, (↑wc.centers ⊆ inst.facilities) ∧
        wc.summary.points ⊆ inst.clients ∧
        ∀ j : Fin m,
          totalWeight (wc.summary.points.filter fun x ↦ inst.label x = j) wc.summary.weight =
            totalWeight (inst.labelClass j) inst.weight) ∧
      ∀ σ : 𝒳 → Fin inst.k → ℝ≥0, IsAssignment inst.clients inst.weight σ →
        (99 / 100 : ℝ) ≤ (μ.toOuterMeasure
          { wc | SatisfiesMultiUniversalWeakCoreset inst z α ε σ wc }).toReal := by rfl

universe u v

/-- A genuine metric-oracle randomized program over a metric space `𝒳`. Every distance evaluation
must go through `queryDist` (charging `1` oracle query) and every random draw from a distribution
supported on a finite set `s ⊆ 𝒳` must go through `sample` (charging `s.card` scan operations). -/
inductive MetricProg (𝒳 : Type u) (α : Type v) : Type (max u v)
  /-- Terminate and return a value (cost `0`). -/
  | ret (a : α) : MetricProg 𝒳 α
  /-- Query `dist x y` from the metric oracle (cost `1`) and continue with the distance. -/
  | queryDist (x y : 𝒳) (k : ℝ → MetricProg 𝒳 α) : MetricProg 𝒳 α
  /-- Draw a random point from `p` supported on `s` (cost `s.card`) and continue. -/
  | sample (s : Finset 𝒳) (p : PMF 𝒳) (hs : ∀ x ∈ p.support, x ∈ s)
      (k : 𝒳 → MetricProg 𝒳 α) : MetricProg 𝒳 α

/-- Exact `PMF` semantics of a `MetricProg` evaluated against `[MetricSpace 𝒳]`. -/
noncomputable def MetricProg.eval {𝒳 : Type u} [MetricSpace 𝒳] {α : Type v} :
    MetricProg 𝒳 α → PMF α
  | .ret a => PMF.pure a
  | .queryDist x y k => (k (dist x y)).eval
  | .sample _ p _ k => p.bind fun x ↦ (k x).eval

/-- Exact worst-case oracle-query and sampling-scan operation count of a `MetricProg`. -/
noncomputable def MetricProg.cost {𝒳 : Type u} [MetricSpace 𝒳] {α : Type v} :
    MetricProg 𝒳 α → ℕ
  | .ret _ => 0
  | .queryDist x y k => 1 + (k (dist x y)).cost
  | .sample s _ _ k => s.card + s.sup fun x ↦ (k x).cost

/-- Sequential composition of `MetricProg`s. -/
def MetricProg.bind {𝒳 : Type u} {α β : Type v} :
    MetricProg 𝒳 α → (α → MetricProg 𝒳 β) → MetricProg 𝒳 β
  | .ret a, f => f a
  | .queryDist x y k, f => .queryDist x y fun d ↦ (k d).bind f
  | .sample s p hs k, f => .sample s p hs fun x ↦ (k x).bind f

/-- Post-processing the output of a `MetricProg` with a pure function. -/
def MetricProg.map {𝒳 : Type u} {α β : Type v} (prog : MetricProg 𝒳 α) (f : α → β) :
    MetricProg 𝒳 β :=
  prog.bind fun a ↦ .ret (f a)

@[simp]
theorem MetricProg.eval_ret {𝒳 : Type u} [MetricSpace 𝒳] {α : Type v} (a : α) :
    (MetricProg.ret (𝒳 := 𝒳) a).eval = PMF.pure a := by rfl

@[simp]
theorem MetricProg.cost_ret {𝒳 : Type u} [MetricSpace 𝒳] {α : Type v} (a : α) :
    (MetricProg.ret (𝒳 := 𝒳) a).cost = 0 := by rfl

@[simp]
theorem MetricProg.eval_queryDist {𝒳 : Type u} [MetricSpace 𝒳] {α : Type v}
    (x y : 𝒳) (k : ℝ → MetricProg 𝒳 α) :
    (MetricProg.queryDist x y k).eval = (k (dist x y)).eval := by rfl

@[simp]
theorem MetricProg.cost_queryDist {𝒳 : Type u} [MetricSpace 𝒳] {α : Type v}
    (x y : 𝒳) (k : ℝ → MetricProg 𝒳 α) :
    (MetricProg.cost (MetricProg.queryDist x y k)) = 1 + (k (dist x y)).cost := by rfl

@[simp]
theorem MetricProg.eval_sample {𝒳 : Type u} [MetricSpace 𝒳] {α : Type v}
    (s : Finset 𝒳) (p : PMF 𝒳) (hs : ∀ x ∈ p.support, x ∈ s) (k : 𝒳 → MetricProg 𝒳 α) :
    (MetricProg.sample s p hs k).eval = p.bind fun x ↦ (k x).eval := by rfl

@[simp]
theorem MetricProg.cost_sample {𝒳 : Type u} [MetricSpace 𝒳] {α : Type v}
    (s : Finset 𝒳) (p : PMF 𝒳) (hs : ∀ x ∈ p.support, x ∈ s) (k : 𝒳 → MetricProg 𝒳 α) :
    (MetricProg.sample s p hs k).cost = s.card + s.sup fun x ↦ (k x).cost := by rfl

theorem MetricProg.eval_bind {𝒳 : Type u} [MetricSpace 𝒳] {α β : Type v}
    (prog : MetricProg 𝒳 α) (f : α → MetricProg 𝒳 β) :
    (prog.bind f).eval = prog.eval.bind fun a ↦ (f a).eval := by
  induction prog with
  | ret a => simp [MetricProg.bind]
  | queryDist x y k ih => simpa [MetricProg.bind] using ih (dist x y)
  | sample s p hs k ih =>
    simp only [MetricProg.bind, MetricProg.eval_sample, PMF.bind_bind]
    congr 1
    funext x
    exact ih x

theorem MetricProg.eval_map {𝒳 : Type u} [MetricSpace 𝒳] {α β : Type v}
    (prog : MetricProg 𝒳 α) (f : α → β) :
    (prog.map f).eval = prog.eval.map f := by
  rw [MetricProg.map, MetricProg.eval_bind]
  rfl

theorem MetricProg.cost_bind_le {𝒳 : Type u} [MetricSpace 𝒳] {α β : Type v}
    (prog : MetricProg 𝒳 α) (f : α → MetricProg 𝒳 β) {B : ℕ}
    (hB : ∀ a, (f a).cost ≤ B) :
    (prog.bind f).cost ≤ prog.cost + B := by
  induction prog with
  | ret a => simpa [MetricProg.bind] using hB a
  | queryDist x y k ih =>
    simp only [MetricProg.bind, MetricProg.cost_queryDist]
    have h := ih (dist x y)
    omega
  | sample s p hs k ih =>
    simp only [MetricProg.bind, MetricProg.cost_sample]
    have hsup : (s.sup fun x ↦ ((k x).bind f).cost) ≤ (s.sup fun x ↦ (k x).cost) + B := by
      refine Finset.sup_le fun x hx ↦ ?_
      exact (ih x).trans (Nat.add_le_add_right (Finset.le_sup (f := fun y ↦ (k y).cost) hx) B)
    omega

theorem MetricProg.cost_map_eq {𝒳 : Type u} [MetricSpace 𝒳] {α β : Type v}
    (prog : MetricProg 𝒳 α) (f : α → β) :
    (prog.map f).cost = prog.cost := by
  induction prog with
  | ret a => rfl
  | queryDist x y k ih =>
    simp only [MetricProg.map, MetricProg.bind, MetricProg.cost_queryDist]
    exact congrArg (1 + ·) (ih (dist x y))
  | sample s p hs k ih =>
    simp only [MetricProg.map, MetricProg.bind, MetricProg.cost_sample]
    congr 1
    refine Finset.sup_congr rfl fun x _ ↦ ih x

/-- Query all distances from `x` to every point in a list `L`, returning the pair `(y*, d*)`
minimizing `dist x y` over `y :: L`. -/
noncomputable def MetricProg.nearestInList {𝒳 : Type u} (x : 𝒳) :
    (head : 𝒳) → (tail : List 𝒳) → MetricProg 𝒳 (𝒳 × ℝ)
  | y₀, [] => .queryDist x y₀ fun d₀ ↦ .ret (y₀, d₀)
  | y₀, y₁ :: rest =>
      .queryDist x y₀ fun d₀ ↦
        (nearestInList x y₁ rest).map fun p ↦ if d₀ ≤ p.2 then (y₀, d₀) else p

theorem MetricProg.nearestInList_cost {𝒳 : Type u} [MetricSpace 𝒳] (x y₀ : 𝒳) (rest : List 𝒳) :
    (MetricProg.nearestInList x y₀ rest).cost = rest.length + 1 := by
  induction rest generalizing y₀ with
  | nil => simp [MetricProg.nearestInList]
  | cons y₁ tail ih =>
    simp only [MetricProg.nearestInList, MetricProg.cost_queryDist, MetricProg.cost_map_eq,
      ih y₁, List.length_cons]
    omega

theorem MetricProg.nearestInList_eval {𝒳 : Type u} [MetricSpace 𝒳] (x y₀ : 𝒳) (rest : List 𝒳) :
    ∃ p : 𝒳 × ℝ, (MetricProg.nearestInList x y₀ rest).eval = PMF.pure p ∧
      p.1 ∈ y₀ :: rest ∧ p.2 = dist x p.1 ∧
      ∀ y ∈ y₀ :: rest, p.2 ≤ dist x y := by
  induction rest generalizing y₀ with
  | nil =>
    refine ⟨(y₀, dist x y₀), rfl, List.mem_cons_self .., rfl, ?_⟩
    intro y hy
    rcases List.mem_singleton.mp hy with rfl
    exact le_rfl
  | cons y₁ tail ih =>
    obtain ⟨p, heval, hmem, hdist, hmin⟩ := ih y₁
    by_cases hle : dist x y₀ ≤ p.2
    · refine ⟨(y₀, dist x y₀), ?_, List.mem_cons_self .., rfl, ?_⟩
      · simp only [MetricProg.nearestInList, MetricProg.eval_queryDist, MetricProg.eval_map,
          heval, PMF.pure_map, hle, ↓reduceIte]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact hle.trans (hmin y hy')
    · refine ⟨p, ?_, List.mem_cons_of_mem y₀ hmem, hdist, ?_⟩
      · simp only [MetricProg.nearestInList, MetricProg.eval_queryDist, MetricProg.eval_map,
          heval, PMF.pure_map, hle, ↓reduceIte]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_of_not_ge hle
        · exact hmin y hy'

/-- Query `dist x b` for every `x ∈ L` to update a distance table `cur : 𝒳 → ℝ` with a newly
added center `b`, costing exactly `L.length` distance queries. -/
noncomputable def MetricProg.updateMinDistList {𝒳 : Type u} (b : 𝒳) (cur : 𝒳 → ℝ) :
    List 𝒳 → MetricProg 𝒳 (𝒳 → ℝ)
  | [] => .ret cur
  | x :: xs =>
      .queryDist x b fun d ↦
        (updateMinDistList b cur xs).map fun nxt y ↦
          by classical exact if y = x then min (cur x) d else nxt y

theorem MetricProg.updateMinDistList_cost {𝒳 : Type u} [MetricSpace 𝒳]
    (b : 𝒳) (cur : 𝒳 → ℝ) (L : List 𝒳) :
    (MetricProg.updateMinDistList b cur L).cost = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [MetricProg.updateMinDistList, MetricProg.cost_queryDist, MetricProg.cost_map_eq,
      ih, List.length_cons]
    omega

theorem MetricProg.updateMinDistList_eval {𝒳 : Type u} [MetricSpace 𝒳]
    (b : 𝒳) (cur : 𝒳 → ℝ) (L : List 𝒳) :
    ∃ nxt : 𝒳 → ℝ, (MetricProg.updateMinDistList b cur L).eval = PMF.pure nxt ∧
      ∀ x ∈ L, nxt x = min (cur x) (dist x b) := by
  classical
  induction L with
  | nil => exact ⟨cur, by simp [MetricProg.updateMinDistList], fun _ h ↦ nomatch h⟩
  | cons x xs ih =>
    obtain ⟨nxt, heval, hnxt⟩ := ih
    refine ⟨fun y ↦ if y = x then min (cur x) (dist x b) else nxt y, ?_, ?_⟩
    · simp only [MetricProg.updateMinDistList, MetricProg.eval_queryDist, MetricProg.eval_map,
        heval, PMF.pure_map]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp
      · by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, hnxt y hy']

/-- Draw `m` IID samples from `p` (supported on `s`), costing exactly `m * s.card`. -/
def MetricProg.sampleIID {𝒳 : Type u} (s : Finset 𝒳) (p : PMF 𝒳)
    (hs : ∀ x ∈ p.support, x ∈ s) : (m : ℕ) → MetricProg 𝒳 (Fin m → 𝒳)
  | 0 => .ret Fin.elim0
  | m + 1 =>
      .sample s p hs fun x ↦
        (sampleIID s p hs m).map fun v ↦ Fin.cons x v

theorem MetricProg.sampleIID_cost {𝒳 : Type u} [MetricSpace 𝒳]
    (s : Finset 𝒳) (p : PMF 𝒳) (hs : ∀ x ∈ p.support, x ∈ s) (m : ℕ) :
    (MetricProg.sampleIID s p hs m).cost ≤ m * s.card := by
  induction m with
  | zero => simp [MetricProg.sampleIID]
  | succ m ih =>
    simp only [MetricProg.sampleIID, MetricProg.cost_sample, MetricProg.cost_map_eq]
    have hsup : (s.sup fun _ ↦ (MetricProg.sampleIID s p hs m).cost) ≤ m * s.card :=
      Finset.sup_le fun _ _ ↦ ih
    calc
      s.card + s.sup (fun _ ↦ (MetricProg.sampleIID s p hs m).cost)
          ≤ s.card + m * s.card := Nat.add_le_add_left hsup _
      _ = (m + 1) * s.card := by ring

theorem MetricProg.sampleIID_eval {𝒳 : Type u} [MetricSpace 𝒳]
    (s : Finset 𝒳) (p : PMF 𝒳) (hs : ∀ x ∈ p.support, x ∈ s) (m : ℕ) :
    (MetricProg.sampleIID s p hs m).eval = Cslib.Probability.PMF.iid p m := by
  induction m with
  | zero =>
    ext v
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    simp [MetricProg.sampleIID, Cslib.Probability.PMF.iid]
  | succ m ih =>
    simp only [MetricProg.sampleIID, MetricProg.eval_sample, MetricProg.eval_map, ih]
    rfl

end Papers.arxiv_2305_16890
