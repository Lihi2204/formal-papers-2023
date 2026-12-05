module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Tyrone Vincent, Eilyan
   Bitar, "A Multi-Battery Model for the Aggregate Flexibility of Heterogeneous Electric
   Vehicles", arXiv:2304.06769 (v1), https://arxiv.org/abs/2304.06769. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06769.Defs

/-!
# Aggregate Flexibility Sets and the Multi-Battery Inner-Approximation Problem

This module formalizes Sections II-B, II-C, and II-D (`Model.tex`) of `arXiv:2304.06769v1`:

1. **Aggregate flexibility set (Section II-B)**:
   - Aggregate flexibility set $\mathbb{U} := \sum_{i \in \mathcal{N}} \mathbb{U}_i$
     (`aggregateFlexibilitySet`, Eq. `\label{eq:agg_set}`), nonemptiness, convexity, compactness,
     sum-of-RHS outer approximation (`aggregateFlexibilitySet_subset_sum_rhs`), and cluster
     partition sum equality (`aggregateFlexibilitySet_eq_sum_clusters_of_partition`).
2. **Multi-battery flexibility sets and Problem 1 (Sections II-C and II-D)**:
   - Multi-battery flexibility set
     $\mathbb{B} := \mu + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k$ (`multiBatterySet`,
     Eq. `\label{eq:MBM}`), nonemptiness, convexity, and compactness.
   - Homothetic preservation of battery H-polytope structure
     $\beta + \alpha \mathbb{B}_k = \{u \in \mathbb{R}^T \mid H u \le H \beta + \alpha b_k\}$
     for $\beta \in \mathbb{R}^T$ and $\alpha \ge 0$ (`vadd_smul_flexibilityPolytope_eq`, Eq. (5)
     `\label{eq:homothet}`).
   - Multi-battery inner-approximation feasibility predicate (`IsFeasibleMultiBattery`, Problem 1
     `\label{eq:problem}`).

## Main declarations

- `Papers.arxiv_2304_06769.aggregateFlexibilitySet`,
  `Papers.arxiv_2304_06769.aggregateFlexibilitySet_subset_sum_rhs`,
  `Papers.arxiv_2304_06769.aggregateFlexibilitySet_eq_sum_clusters_of_partition`
- `Papers.arxiv_2304_06769.multiBatterySet`,
  `Papers.arxiv_2304_06769.vadd_smul_flexibilityPolytope_eq`,
  `Papers.arxiv_2304_06769.IsFeasibleMultiBattery`

## Source correspondence

- `Model.tex`: Section II,
  Eq., outer approximation (line 45), Eq., Eq., and Problem.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Pointwise

namespace Papers.arxiv_2304_06769

/-! ### 1. Section II-B: Aggregate Flexibility Set -/

section Aggregate

/-- The aggregate flexibility set $\mathbb{U} := \sum_{i \in \mathcal{N}} \mathbb{U}_i$
(Eq. (3)), defined as the Minkowski sum of the individual flexibility sets. -/
def aggregateFlexibilitySet {ι : Type*} [Fintype ι] {T : ℕ} (δ : ℝ)
    (h : ι → Fin 4 × Fin T → ℝ) : Set (Fin T → ℝ) :=
  ∑ i : ι, flexibilityPolytope δ (h i)

/-- Definitional equality for `aggregateFlexibilitySet`. -/
lemma aggregateFlexibilitySet_def {ι : Type*} [Fintype ι] {T : ℕ} (δ : ℝ)
    (h : ι → Fin 4 × Fin T → ℝ) :
    aggregateFlexibilitySet δ h = ∑ i : ι, flexibilityPolytope δ (h i) := by
  rfl

/-- A profile $u \in \mathbb{R}^T$ belongs to the aggregate flexibility set $\mathbb{U}$ if and
only if it decomposes as $u = \sum_{i \in \mathcal{N}} u_i$ with $u_i \in \mathbb{U}_i$ for each
$i \in \mathcal{N}$. -/
theorem mem_aggregateFlexibilitySet_iff {ι : Type*} [Fintype ι] {T : ℕ} {δ : ℝ}
    {h : ι → Fin 4 × Fin T → ℝ} {u : Fin T → ℝ} :
    u ∈ aggregateFlexibilitySet δ h ↔
      ∃ f : ι → Fin T → ℝ, (∀ i, f i ∈ flexibilityPolytope δ (h i)) ∧ ∑ i, f i = u := by
  simpa [aggregateFlexibilitySet_def] using
    mem_finset_sum_set_iff Finset.univ (fun i ↦ flexibilityPolytope δ (h i)) u

/-- If every individual flexibility set $\mathbb{U}_i$ is nonempty, then the aggregate flexibility
set $\mathbb{U}$ is nonempty. -/
theorem aggregateFlexibilitySet_nonempty {ι : Type*} [Fintype ι] {T : ℕ} {δ : ℝ}
    {h : ι → Fin 4 × Fin T → ℝ} (hne : ∀ i, (flexibilityPolytope δ (h i)).Nonempty) :
    (aggregateFlexibilitySet δ h).Nonempty := by
  choose f hf using hne
  exact ⟨∑ i, f i, mem_aggregateFlexibilitySet_iff.mpr ⟨f, hf, rfl⟩⟩

/-- The aggregate flexibility set $\mathbb{U}$ is convex. -/
theorem convex_aggregateFlexibilitySet {ι : Type*} [Fintype ι] {T : ℕ} (δ : ℝ)
    (h : ι → Fin 4 × Fin T → ℝ) :
    Convex ℝ (aggregateFlexibilitySet δ h) := by
  classical
  rw [aggregateFlexibilitySet_def]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact convex_singleton 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (convex_flexibilityPolytope δ (h i)).add ih

/-- The aggregate flexibility set $\mathbb{U}$ is compact. -/
theorem isCompact_aggregateFlexibilitySet {ι : Type*} [Fintype ι] {T : ℕ} (δ : ℝ)
    (h : ι → Fin 4 × Fin T → ℝ) :
    IsCompact (aggregateFlexibilitySet δ h) := by
  classical
  rw [aggregateFlexibilitySet_def]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompact_singleton
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (isCompact_flexibilityPolytope δ (h i)).add ih

/-- **Outer approximation of the aggregate flexibility set (Section II-B, line 45).**
Adding the right-hand side vectors yields an H-polytope outer approximation:
$\mathbb{U} \subseteq \{u \in \mathbb{R}^T \mid H u \le \sum_{i \in \mathcal{N}} h_i\}$. -/
theorem aggregateFlexibilitySet_subset_sum_rhs {ι : Type*} [Fintype ι] {T : ℕ} (δ : ℝ)
    (h : ι → Fin 4 × Fin T → ℝ) :
    aggregateFlexibilitySet δ h ⊆ flexibilityPolytope δ (∑ i : ι, h i) := by
  intro u hu
  rcases mem_aggregateFlexibilitySet_iff.mp hu with ⟨f, hf, rfl⟩
  rw [mem_flexibilityPolytope_iff, mulVec_sum]
  intro p
  simp only [Finset.sum_apply]
  exact Finset.sum_le_sum fun i _ ↦ mem_flexibilityPolytope_iff.mp (hf i) p

/-- Partition identity for the aggregate flexibility set: for any disjoint covering
$\{\mathcal{C}_k\}_{k \in \mathcal{K}}$ of $\mathcal{N}$,
$$\sum_{k \in \mathcal{K}} \sum_{i \in \mathcal{C}_k} \mathbb{U}_i = \mathbb{U}.$$ -/
theorem aggregateFlexibilitySet_eq_sum_clusters_of_partition {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {T : ℕ} (δ : ℝ) (C : κ → Finset ι) (h : ι → Fin 4 × Fin T → ℝ)
    (hC_disj : Pairwise fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂))
    (hC_cover : Finset.univ.biUnion C = Finset.univ) :
    (∑ k : κ, ∑ i ∈ C k, flexibilityPolytope δ (h i)) = aggregateFlexibilitySet δ h := by
  rw [aggregateFlexibilitySet_def]
  symm
  rw [← hC_cover, Finset.sum_biUnion]
  intro k₁ _ k₂ _ hk
  exact hC_disj hk

end Aggregate

/-! ### 2. Sections II-C and II-D: Multi-Battery Flexibility Set and Approximation Problem -/

section MultiBattery

/-- The multi-battery flexibility set
$\mathbb{B} := \mu + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k$ (Eq. (4)),
where $\mathbb{B}_k = \{u \in \mathbb{R}^T \mid H u \le b_k\}$, $\mu \in \mathbb{R}^T$ is a
translation vector, and $\sigma_k \ge 0$ are scaling factors. -/
def multiBatterySet {κ : Type*} [Fintype κ] {T : ℕ} (δ : ℝ)
    (b : κ → Fin 4 × Fin T → ℝ) (μ : Fin T → ℝ) (σ : κ → ℝ) : Set (Fin T → ℝ) :=
  {μ} + ∑ k : κ, σ k • flexibilityPolytope δ (b k)

/-- Definitional equality for `multiBatterySet`. -/
lemma multiBatterySet_def {κ : Type*} [Fintype κ] {T : ℕ} (δ : ℝ)
    (b : κ → Fin 4 × Fin T → ℝ) (μ : Fin T → ℝ) (σ : κ → ℝ) :
    multiBatterySet δ b μ σ = {μ} + ∑ k : κ, σ k • flexibilityPolytope δ (b k) := by
  rfl

/-- An element $u \in \mathbb{R}^T$ belongs to `multiBatterySet δ b μ σ` if and only if
$u = \mu + \sum_{k \in \mathcal{K}} \sigma_k \tilde{u}_k$ for some
$\tilde{u}_k \in \mathbb{B}_k$. -/
theorem mem_multiBatterySet_iff {κ : Type*} [Fintype κ] {T : ℕ} {δ : ℝ}
    {b : κ → Fin 4 × Fin T → ℝ} {μ : Fin T → ℝ} {σ : κ → ℝ} {u : Fin T → ℝ} :
    u ∈ multiBatterySet δ b μ σ ↔
      ∃ uTilde : κ → Fin T → ℝ,
        (∀ k, uTilde k ∈ flexibilityPolytope δ (b k)) ∧ μ + ∑ k, σ k • uTilde k = u := by
  rw [multiBatterySet_def, Set.singleton_add, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (mem_finset_sum_set_iff Finset.univ
      (fun k ↦ σ k • flexibilityPolytope δ (b k)) w).mp hw with ⟨g, hg, rfl⟩
    choose uTilde huTilde hgu using fun k ↦ (mem_smul_set.mp (hg k (Finset.mem_univ k)))
    refine ⟨uTilde, huTilde, ?_⟩
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ hgu k
  · rintro ⟨uTilde, huTilde, rfl⟩
    refine ⟨∑ k, σ k • uTilde k, ?_, rfl⟩
    refine (mem_finset_sum_set_iff Finset.univ
      (fun k ↦ σ k • flexibilityPolytope δ (b k)) _).mpr ?_
    exact ⟨fun k ↦ σ k • uTilde k, fun k _ ↦ mem_smul_set.mpr ⟨uTilde k, huTilde k, rfl⟩, rfl⟩

/-- If every base set $\mathbb{B}_k$ is nonempty, then the multi-battery flexibility set
$\mathbb{B}$ is nonempty. -/
theorem multiBatterySet_nonempty {κ : Type*} [Fintype κ] {T : ℕ} {δ : ℝ}
    {b : κ → Fin 4 × Fin T → ℝ} (hne : ∀ k, (flexibilityPolytope δ (b k)).Nonempty)
    (μ : Fin T → ℝ) (σ : κ → ℝ) :
    (multiBatterySet δ b μ σ).Nonempty := by
  choose uTilde huTilde using hne
  exact ⟨μ + ∑ k, σ k • uTilde k, mem_multiBatterySet_iff.mpr ⟨uTilde, huTilde, rfl⟩⟩

/-- Every multi-battery flexibility set `multiBatterySet δ b μ σ` is convex. -/
theorem convex_multiBatterySet {κ : Type*} [Fintype κ] {T : ℕ} (δ : ℝ)
    (b : κ → Fin 4 × Fin T → ℝ) (μ : Fin T → ℝ) (σ : κ → ℝ) :
    Convex ℝ (multiBatterySet δ b μ σ) := by
  classical
  rw [multiBatterySet_def]
  refine (convex_singleton μ).add ?_
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact convex_singleton 0
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact ((convex_flexibilityPolytope δ (b k)).smul (σ k)).add ih

/-- Every multi-battery flexibility set `multiBatterySet δ b μ σ` is compact. -/
theorem isCompact_multiBatterySet {κ : Type*} [Fintype κ] {T : ℕ} (δ : ℝ)
    (b : κ → Fin 4 × Fin T → ℝ) (μ : Fin T → ℝ) (σ : κ → ℝ) :
    IsCompact (multiBatterySet δ b μ σ) := by
  classical
  rw [multiBatterySet_def]
  refine isCompact_singleton.add ?_
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompact_singleton
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact ((isCompact_flexibilityPolytope δ (b k)).image
      (continuous_const_smul (σ k))).add ih

/-- **Homothetic preservation of battery structure (Eq. (5)).**
For any translation $\beta \in \mathbb{R}^T$, nonnegative scaling $\alpha \in \mathbb{R}_+$, and
nonempty base set $\mathbb{B}_k = \{u \in \mathbb{R}^T \mid H u \le b_k\}$,
$$\beta + \alpha \mathbb{B}_k = \{u \in \mathbb{R}^T \mid H u \le H \beta + \alpha b_k\}.$$ -/
theorem vadd_smul_flexibilityPolytope_eq {T : ℕ} (δ : ℝ) {b : Fin 4 × Fin T → ℝ}
    (hne : (flexibilityPolytope δ b).Nonempty) (β : Fin T → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    {β} + α • flexibilityPolytope δ b =
      flexibilityPolytope δ (batteryMatrix T δ *ᵥ β + α • b) := by
  ext u
  rw [Set.singleton_add, mem_image, mem_flexibilityPolytope_iff]
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    rw [mulVec_add, mulVec_smul]
    intro p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hvp : (batteryMatrix T δ *ᵥ v) p ≤ b p := mem_flexibilityPolytope_iff.mp hv p
    linarith [mul_le_mul_of_nonneg_left hvp hα]
  · intro hu
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · obtain ⟨v₀, hv₀⟩ := hne
      have hzero : batteryMatrix T δ *ᵥ (u - β) ≤ 0 := by
        intro p
        have hp := hu p
        simp only [zero_smul, add_zero, mulVec_sub, Pi.sub_apply, Pi.zero_apply] at hp ⊢
        linarith
      have hub : u - β = 0 := (batteryMatrix_mulVec_le_zero_iff δ).mp hzero
      have hu_eq : u = β := sub_eq_zero.mp hub
      refine ⟨0, ⟨v₀, hv₀, by simp⟩, by simp [hu_eq]⟩
    · refine ⟨α • (α⁻¹ • (u - β)), ⟨α⁻¹ • (u - β), ?_, rfl⟩, ?_⟩
      · rw [mem_flexibilityPolytope_iff, mulVec_smul, mulVec_sub]
        intro p
        have hp := hu p
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hp ⊢
        have hinv : 0 ≤ α⁻¹ := inv_nonneg.mpr (le_of_lt hα_pos)
        have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hp) hinv
        rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα_pos), one_mul] at hmul
      · rw [smul_inv_smul₀ (ne_of_gt hα_pos), add_sub_cancel]

/-- Feasibility predicate for the multi-battery approximation problem (Eq. (6)): $\sigma_k \ge
0$ for all $k \in \mathcal{K}$ and
$\mathbb{B} = \mu + \sum_{k \in \mathcal{K}} \sigma_k \mathbb{B}_k \subseteq \mathbb{U}$. -/
def IsFeasibleMultiBattery {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℕ} (δ : ℝ)
    (h : ι → Fin 4 × Fin T → ℝ) (b : κ → Fin 4 × Fin T → ℝ)
    (μ : Fin T → ℝ) (σ : κ → ℝ) : Prop :=
  (∀ k, 0 ≤ σ k) ∧ multiBatterySet δ b μ σ ⊆ aggregateFlexibilitySet δ h

/-- Definitional unfolding of `IsFeasibleMultiBattery`. -/
lemma isFeasibleMultiBattery_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℕ} {δ : ℝ}
    {h : ι → Fin 4 × Fin T → ℝ} {b : κ → Fin 4 × Fin T → ℝ}
    {μ : Fin T → ℝ} {σ : κ → ℝ} :
    IsFeasibleMultiBattery δ h b μ σ ↔
      (∀ k, 0 ≤ σ k) ∧ multiBatterySet δ b μ σ ⊆ aggregateFlexibilitySet δ h := by
  rfl

end MultiBattery

end Papers.arxiv_2304_06769
