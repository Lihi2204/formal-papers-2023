module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import TauCeti.Probability.Kernel.PMF

/-!
# Interacting Edge-Reinforced Random Walks on $\mathbb{Z}$: Model and Canonical Law

Formalization of the single-walker ERRW on $\mathbb{Z}$, the $K$-walker interacting ERRW on
$\mathbb{Z}$, and its canonical Ionescu--Tulcea path-space realization (`MultiPathSpace K`,
`multiWalkerKernel`, `multiWalkerERRWMeasure`, `isMultiWalkerERRW_canonical`) from
Gantert--Michel--Reis (`arXiv:2311.08796v1`, Definition 1 and §4.1 Model). Walkers are indexed by
`Fin K` with `[NeZero K]`.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_08796

private theorem measurable_to_countable_with {α β : Type*} [MeasurableSpace α] [Countable α]
    (m : MeasurableSpace β) {f : β → α} (h : ∀ x, MeasurableSet[m] (f ⁻¹' {x})) :
    Measurable[m] f := @measurable_to_countable' α β _ _ m f h

private theorem measurable_finset_sum_with {ι β : Type*} (m : MeasurableSpace β)
    (s : Finset ι) {f : ι → β → ℕ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact @measurable_const ℕ β _ m 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Reinforcement Schemes and Edge Traversals -/

/-- A reinforcement scheme assigns to each edge `{z, z + 1}` and crossing count `k : ℕ` a
strictly positive, non-decreasing weight `W z k`. -/
structure IsReinforcementScheme (W : ℤ → ℕ → ℝ) : Prop where
  /-- Every edge weight is strictly positive. -/
  pos : ∀ z k, 0 < W z k
  /-- Edge weights are non-decreasing in the crossing count. -/
  mono : ∀ z, Monotone (W z)

namespace IsReinforcementScheme
variable {W : ℤ → ℕ → ℝ}
/-- Every edge weight of a reinforcement scheme is nonnegative. -/
theorem nonneg (hW : IsReinforcementScheme W) (z : ℤ) (k : ℕ) : 0 ≤ W z k := (hW.pos z k).le
/-- Every edge weight of a reinforcement scheme is nonzero. -/
theorem ne_zero (hW : IsReinforcementScheme W) (z : ℤ) (k : ℕ) : W z k ≠ 0 := (hW.pos z k).ne'
/-- The sum of two edge weights in a reinforcement scheme is strictly positive. -/
theorem pos_add (hW : IsReinforcementScheme W) (z₁ z₂ : ℤ) (k₁ k₂ : ℕ) :
    0 < W z₁ k₁ + W z₂ k₂ := add_pos (hW.pos z₁ k₁) (hW.pos z₂ k₂)
/-- The sum of two edge weights in a reinforcement scheme is nonzero. -/
theorem ne_zero_add (hW : IsReinforcementScheme W) (z₁ z₂ : ℤ) (k₁ k₂ : ℕ) :
    W z₁ k₁ + W z₂ k₂ ≠ 0 := (hW.pos_add z₁ z₂ k₁ k₂).ne'
/-- Spatial translation preserves reinforcement schemes. -/
theorem translate (hW : IsReinforcementScheme W) (z₀ : ℤ) :
    IsReinforcementScheme (fun z k ↦ W (z - z₀) k) :=
  ⟨fun z k ↦ hW.pos (z - z₀) k, fun z ↦ hW.mono (z - z₀)⟩
/-- Spatial reflection preserves reinforcement schemes. -/
theorem neg (hW : IsReinforcementScheme W) : IsReinforcementScheme (fun z k ↦ W (-z - 1) k) :=
  ⟨fun z k ↦ hW.pos (-z - 1) k, fun z ↦ hW.mono (-z - 1)⟩
/-- Shifting crossing counts by an edge-dependent offset preserves reinforcement schemes. -/
theorem shiftCount (hW : IsReinforcementScheme W) (c : ℤ → ℕ) :
    IsReinforcementScheme (fun z k ↦ W z (c z + k)) :=
  ⟨fun z k ↦ hW.pos z (c z + k), fun z _ _ h ↦ hW.mono z (Nat.add_le_add_left h (c z))⟩
end IsReinforcementScheme

/-- Linear edge-reinforcement weight function `W z k = 1 + k`. -/
def linearReinforcement (_z : ℤ) (k : ℕ) : ℝ := 1 + (k : ℝ)
/-- Unfolding identity for `linearReinforcement`. -/
theorem linearReinforcement_def :
    linearReinforcement = fun (_z : ℤ) (k : ℕ) ↦ 1 + (k : ℝ) := by rfl
/-- Evaluation of `linearReinforcement` at an edge and crossing count. -/
@[simp] theorem linearReinforcement_apply (z : ℤ) (k : ℕ) :
    linearReinforcement z k = 1 + (k : ℝ) := by rfl
/-- Linear reinforcement is a valid reinforcement scheme. -/
theorem isReinforcementScheme_linear : IsReinforcementScheme linearReinforcement :=
  ⟨fun _ _ ↦ by simp only [linearReinforcement_apply]; positivity,
    fun _ _ _ h ↦ by simp only [linearReinforcement_apply]; gcongr⟩
/-- Predicate stating that a transition from `u` to `v` traverses `{z, z + 1}`. -/
def edgeTraversed (u v z : ℤ) : Prop := (u = z ∧ v = z + 1) ∨ (u = z + 1 ∧ v = z)
/-- Characterization of `edgeTraversed u v z`. -/
theorem edgeTraversed_iff (u v z : ℤ) :
    edgeTraversed u v z ↔ (u = z ∧ v = z + 1) ∨ (u = z + 1 ∧ v = z) := by rfl
instance instDecidableEdgeTraversed (u v z : ℤ) : Decidable (edgeTraversed u v z) :=
  decidable_of_iff _ (edgeTraversed_iff u v z).symm
/-- A step from `z` to `z + 1` traverses edge `z`. -/
@[simp] theorem edgeTraversed_self_add_one (z : ℤ) :
    edgeTraversed z (z + 1) z := Or.inl ⟨rfl, rfl⟩
/-- A step from `z + 1` to `z` traverses edge `z`. -/
@[simp] theorem edgeTraversed_add_one_self (z : ℤ) :
    edgeTraversed (z + 1) z z := Or.inr ⟨rfl, rfl⟩
/-- A step from `z` to `z - 1` traverses edge `z - 1`. -/
theorem edgeTraversed_self_sub_one (z : ℤ) :
    edgeTraversed z (z - 1) (z - 1) := Or.inr ⟨by ring, rfl⟩
/-- A step from `z - 1` to `z` traverses edge `z - 1`. -/
@[simp] theorem edgeTraversed_sub_one_self (z : ℤ) :
    edgeTraversed (z - 1) z (z - 1) := Or.inl ⟨rfl, by ring⟩
/-- Edge traversal is symmetric in its endpoints. -/
theorem edgeTraversed_symm (u v z : ℤ) : edgeTraversed u v z ↔ edgeTraversed v u z := by
  simp only [edgeTraversed_iff]; tauto
/-- Edge traversal is invariant under simultaneous spatial translation. -/
@[simp] theorem edgeTraversed_add_right (u v z z₀ : ℤ) :
    edgeTraversed (u + z₀) (v + z₀) (z + z₀) ↔ edgeTraversed u v z := by
  rw [edgeTraversed_iff, edgeTraversed_iff]; omega
/-- Edge traversal under spatial negation `u ↦ -u` corresponds to edge `-z - 1`. -/
@[simp] theorem edgeTraversed_neg (u v z : ℤ) :
    edgeTraversed (-u) (-v) z ↔ edgeTraversed u v (-z - 1) := by
  rw [edgeTraversed_iff, edgeTraversed_iff]; omega
/-- A stationary step never traverses any edge. -/
@[simp] theorem not_edgeTraversed_self (u z : ℤ) : ¬edgeTraversed u u z := by
  rw [edgeTraversed_iff]; omega
/-- A right step from `u` to `u + 1` traverses edge `z` iff `z = u`. -/
@[simp] theorem edgeTraversed_add_one_iff (u z : ℤ) : edgeTraversed u (u + 1) z ↔ z = u := by
  rw [edgeTraversed_iff]; omega
/-- A left step from `u` to `u - 1` traverses edge `z` iff `z = u - 1`. -/
@[simp] theorem edgeTraversed_sub_one_iff (u z : ℤ) : edgeTraversed u (u - 1) z ↔ z = u - 1 := by
  rw [edgeTraversed_iff]; omega

/-! ### Single-Walker ERRW (Definition 1) -/

/-- Number of traversals of edge `{z, z + 1}` by a single walk `X` up to time `n`. -/
def singleCrossingCount {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (z : ℤ) (ω : Ω) : ℕ :=
  ∑ m ∈ Finset.range n, if edgeTraversed (X m ω) (X (m + 1) ω) z then 1 else 0
/-- Unfolding identity for `singleCrossingCount`. -/
theorem singleCrossingCount_def {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (z : ℤ) (ω : Ω) :
    singleCrossingCount X n z ω =
      ∑ m ∈ Finset.range n, if edgeTraversed (X m ω) (X (m + 1) ω) z then 1 else 0 := by rfl
/-- At time `0`, no edges have been traversed by a single walk. -/
@[simp] theorem singleCrossingCount_zero {Ω : Type*} (X : ℕ → Ω → ℤ) (z : ℤ) (ω : Ω) :
    singleCrossingCount X 0 z ω = 0 := by simp [singleCrossingCount_def]
/-- One-step recursion for `singleCrossingCount`. -/
theorem singleCrossingCount_succ {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (z : ℤ) (ω : Ω) :
    singleCrossingCount X (n + 1) z ω = singleCrossingCount X n z ω +
      if edgeTraversed (X n ω) (X (n + 1) ω) z then 1 else 0 := by
  simp only [singleCrossingCount_def, Finset.sum_range_succ]
/-- Edge weight of `{z, z + 1}` at time `n` for a single walk `X` and scheme `W`. -/
def singleEdgeWeight {Ω : Type*} (W : ℤ → ℕ → ℝ) (X : ℕ → Ω → ℤ)
    (n : ℕ) (z : ℤ) (ω : Ω) : ℝ := W z (singleCrossingCount X n z ω)
/-- Unfolding identity for `singleEdgeWeight`. -/
theorem singleEdgeWeight_def {Ω : Type*} (W : ℤ → ℕ → ℝ) (X : ℕ → Ω → ℤ) (n : ℕ) (z : ℤ)
    (ω : Ω) : singleEdgeWeight W X n z ω = W z (singleCrossingCount X n z ω) := by rfl
/-- Natural filtration `ℋₙ = σ(Xₘ : m ≤ n)` of a single integer-valued walk. -/
def singleHistory {Ω : Type*} [mΩ : MeasurableSpace Ω] (X : ℕ → Ω → ℤ)
    (hX : ∀ n, Measurable (X n)) : Filtration ℕ mΩ where
  seq n := ⨆ m ≤ n, MeasurableSpace.comap (X m) inferInstance
  mono' _ _ hnm := biSup_mono fun _ hm ↦ hm.trans hnm
  le' _ := iSup₂_le fun m _ ↦ (hX m).comap_le
/-- Characterization of the `n`-th σ-algebra of `singleHistory`. -/
theorem singleHistory_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (X : ℕ → Ω → ℤ)
    (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    singleHistory X hX n = ⨆ m ≤ n, MeasurableSpace.comap (X m) inferInstance := by rfl
/-- Single-walker edge-reinforced random walk on `ℤ` with reinforcement scheme `W`. -/
structure IsSingleWalkerERRW {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (W : ℤ → ℕ → ℝ) (X : ℕ → Ω → ℤ) (P : Measure Ω) [IsProbabilityMeasure P] : Prop where
  /-- The reinforcement scheme is strictly positive and monotone in the crossing count. -/
  scheme : IsReinforcementScheme W
  /-- Each position random variable is measurable. -/
  measurable_X : ∀ n, Measurable (X n)
  /-- Each step moves by `+1` or `-1` almost surely. -/
  step_support : ∀ n, ∀ᵐ ω ∂P, X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1
  /-- Conditional probability of jumping right given the history up to time `n`. -/
  condProb_right : ∀ n,
    P[{ω | X (n + 1) ω = X n ω + 1}.indicator (1 : Ω → ℝ) | singleHistory X measurable_X n] =ᵐ[P]
      fun ω ↦ singleEdgeWeight W X n (X n ω) ω /
        (singleEdgeWeight W X n (X n ω - 1) ω + singleEdgeWeight W X n (X n ω) ω)
  /-- Conditional probability of jumping left given the history up to time `n`. -/
  condProb_left : ∀ n,
    P[{ω | X (n + 1) ω = X n ω - 1}.indicator (1 : Ω → ℝ) | singleHistory X measurable_X n] =ᵐ[P]
      fun ω ↦ singleEdgeWeight W X n (X n ω - 1) ω /
        (singleEdgeWeight W X n (X n ω - 1) ω + singleEdgeWeight W X n (X n ω) ω)

/-! ### Multi-Walker Interacting ERRW (§4.1) -/

/-- Total number of traversals of edge `{z, z + 1}` by all `K` walkers up to time `n`. -/
def multiCrossingCount {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (z : ℤ) (ω : Ω) : ℕ :=
  ∑ i : Fin K, ∑ m ∈ Finset.range n, if edgeTraversed (X i m ω) (X i (m + 1) ω) z then 1 else 0
/-- Unfolding identity for `multiCrossingCount`. -/
theorem multiCrossingCount_def {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (z : ℤ)
    (ω : Ω) : multiCrossingCount X n z ω = ∑ i : Fin K, ∑ m ∈ Finset.range n,
      if edgeTraversed (X i m ω) (X i (m + 1) ω) z then 1 else 0 := by rfl
/-- At time `0`, no edges have been traversed by any walker. -/
@[simp] theorem multiCrossingCount_zero {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (z : ℤ) (ω : Ω) : multiCrossingCount X 0 z ω = 0 := by simp [multiCrossingCount_def]
/-- One-step recursion for `multiCrossingCount`. -/
theorem multiCrossingCount_succ {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (z : ℤ) (ω : Ω) : multiCrossingCount X (n + 1) z ω = multiCrossingCount X n z ω +
      ∑ i : Fin K, if edgeTraversed (X i n ω) (X i (n + 1) ω) z then 1 else 0 := by
  simp only [multiCrossingCount_def, Finset.sum_range_succ, Finset.sum_add_distrib]
/-- Monotonicity of `multiCrossingCount` in the time parameter. -/
theorem multiCrossingCount_mono {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (z : ℤ) (ω : Ω) : Monotone (fun n ↦ multiCrossingCount X n z ω) := by
  intro m n hmn; induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k _ hk =>
    dsimp only at hk ⊢; rw [multiCrossingCount_succ]; exact hk.trans (Nat.le_add_right _ _)
/-- Splits `multiCrossingCount` at an intermediate time `n₀ + m`. -/
theorem multiCrossingCount_add {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n₀ m : ℕ) (z : ℤ) (ω : Ω) : multiCrossingCount X (n₀ + m) z ω = multiCrossingCount X n₀ z ω +
      multiCrossingCount (fun i k ω ↦ X i (n₀ + k) ω) m z ω := by
  simp only [multiCrossingCount_def, Finset.sum_range_add, Finset.sum_add_distrib, Nat.add_assoc]
/-- `multiCrossingCount` under spatial translation by `z₀`. -/
@[simp] theorem multiCrossingCount_translate {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (z₀ : ℤ) (n : ℕ) (z : ℤ) (ω : Ω) :
    multiCrossingCount (fun i m ω ↦ X i m ω + z₀) n z ω = multiCrossingCount X n (z - z₀) ω := by
  simp only [multiCrossingCount_def, show ∀ u v, edgeTraversed (u + z₀) (v + z₀) z ↔
    edgeTraversed u v (z - z₀) from fun u v ↦ by
      have h := edgeTraversed_add_right u v (z - z₀) z₀; rwa [sub_add_cancel] at h]
/-- `multiCrossingCount` under spatial reflection `u ↦ -u`. -/
@[simp] theorem multiCrossingCount_neg {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (z : ℤ) (ω : Ω) :
    multiCrossingCount (fun i m ω ↦ -X i m ω) n z ω = multiCrossingCount X n (-z - 1) ω := by
  simp only [multiCrossingCount_def, edgeTraversed_neg]
/-- `multiCrossingCount` is invariant under permuting walker indices. -/
theorem multiCrossingCount_permute {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (e : Equiv.Perm (Fin K)) (n : ℕ) (z : ℤ) (ω : Ω) :
    multiCrossingCount (fun i m ω ↦ X (e i) m ω) n z ω = multiCrossingCount X n z ω :=
  Equiv.sum_comp e fun i ↦
    ∑ m ∈ Finset.range n, if edgeTraversed (X i m ω) (X i (m + 1) ω) z then 1 else 0
/-- For `K = 1`, `multiCrossingCount` coincides with `singleCrossingCount` of walker `0`. -/
theorem multiCrossingCount_eq_singleCrossingCount {Ω : Type*} (X : Fin 1 → ℕ → Ω → ℤ)
    (n : ℕ) (z : ℤ) (ω : Ω) : multiCrossingCount X n z ω = singleCrossingCount (X 0) n z ω := by
  simp [multiCrossingCount_def, singleCrossingCount_def]
/-- Shared edge weight of `{z, z + 1}` at time `n` for `K` walkers under scheme `W`. -/
def multiEdgeWeight {K : ℕ} {Ω : Type*} (W : ℤ → ℕ → ℝ) (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (z : ℤ) (ω : Ω) : ℝ := W z (multiCrossingCount X n z ω)
/-- Unfolding identity for `multiEdgeWeight`. -/
theorem multiEdgeWeight_def {K : ℕ} {Ω : Type*} (W : ℤ → ℕ → ℝ) (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (z : ℤ) (ω : Ω) :
    multiEdgeWeight W X n z ω = W z (multiCrossingCount X n z ω) := by rfl
/-- Positivity of `multiEdgeWeight` under a valid reinforcement scheme. -/
theorem multiEdgeWeight_pos {K : ℕ} {Ω : Type*} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (z : ℤ) (ω : Ω) : 0 < multiEdgeWeight W X n z ω :=
  hW.pos z (multiCrossingCount X n z ω)
/-- Monotonicity of `multiEdgeWeight` in the time parameter. -/
theorem multiEdgeWeight_mono {K : ℕ} {Ω : Type*} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (X : Fin K → ℕ → Ω → ℤ) (z : ℤ) (ω : Ω) :
    Monotone (fun n ↦ multiEdgeWeight W X n z ω) :=
  fun _ _ hmn ↦ hW.mono z (multiCrossingCount_mono X z ω hmn)
/-- `multiEdgeWeight` is invariant under permuting walker indices. -/
theorem multiEdgeWeight_permute {K : ℕ} {Ω : Type*} (W : ℤ → ℕ → ℝ) (X : Fin K → ℕ → Ω → ℤ)
    (e : Equiv.Perm (Fin K)) (n : ℕ) (z : ℤ) (ω : Ω) :
    multiEdgeWeight W (fun i m ω ↦ X (e i) m ω) n z ω = multiEdgeWeight W X n z ω := by
  simp only [multiEdgeWeight_def, multiCrossingCount_permute]
/-- For `K = 1`, `multiEdgeWeight` coincides with `singleEdgeWeight` of walker `0`. -/
theorem multiEdgeWeight_eq_singleEdgeWeight {Ω : Type*} (W : ℤ → ℕ → ℝ)
    (X : Fin 1 → ℕ → Ω → ℤ) (n : ℕ) (z : ℤ) (ω : Ω) :
    multiEdgeWeight W X n z ω = singleEdgeWeight W (X 0) n z ω := by
  simp [multiEdgeWeight_def, singleEdgeWeight_def, multiCrossingCount_eq_singleCrossingCount]
/-- Natural joint filtration `𝒢ₙ = σ(X^{(i)}ₘ : m ≤ n, i ∈ Fin K)` of `K` walkers on `ℤ`. -/
def multiHistory {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin K → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) : Filtration ℕ mΩ where
  seq n := ⨆ m ≤ n, ⨆ i : Fin K, MeasurableSpace.comap (X i m) inferInstance
  mono' _ _ hnm := biSup_mono fun _ hm ↦ hm.trans hnm
  le' _ := iSup₂_le fun m _ ↦ iSup_le fun i ↦ (hX i m).comap_le
/-- Characterization of the `n`-th σ-algebra of `multiHistory`. -/
theorem multiHistory_apply {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin K → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) : multiHistory X hX n =
      ⨆ m ≤ n, ⨆ i : Fin K, MeasurableSpace.comap (X i m) inferInstance := by rfl
/-- Each coordinate `X i m` with `m ≤ n` is measurable with respect to `multiHistory X hX n`. -/
theorem measurable_coord_multiHistory {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (i : Fin K) {m n : ℕ}
    (hmn : m ≤ n) : Measurable[multiHistory X hX n] (X i m) := by
  rw [multiHistory_apply]; exact Measurable.of_comap_le (le_iSup₂_of_le m hmn
    (le_iSup (fun j ↦ MeasurableSpace.comap (X j m) inferInstance) i))
/-- Each `multiCrossingCount X n z` is measurable with respect to `multiHistory X hX n`. -/
theorem measurable_multiCrossingCount_history {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) (z : ℤ) :
    Measurable[multiHistory X hX n] (multiCrossingCount X n z) :=
  measurable_finset_sum_with _ _ fun i _ ↦ measurable_finset_sum_with _ _ fun _ hm ↦
    Measurable.ite (((measurable_coord_multiHistory hX i
      (Nat.le_of_succ_le (Finset.mem_range.mp hm))).prodMk (measurable_coord_multiHistory hX i
      (Finset.mem_range.mp hm))) (MeasurableSet.of_discrete :
        MeasurableSet {p : ℤ × ℤ | edgeTraversed p.1 p.2 z})) measurable_const measurable_const
/-- Each `multiCrossingCount X n z` is measurable with respect to the ambient σ-algebra. -/
theorem measurable_multiCrossingCount {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) (z : ℤ) :
    Measurable (multiCrossingCount X n z) :=
  (measurable_multiCrossingCount_history hX n z).mono ((multiHistory X hX).le n) le_rfl
/-- Each shifted edge weight `multiEdgeWeight W X n (X i n ω + d)` is
`multiHistory X hX n`-measurable. -/
theorem measurable_multiEdgeWeight_at_history {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (W : ℤ → ℕ → ℝ) {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n))
    (n : ℕ) (i : Fin K) (d : ℤ) :
    Measurable[multiHistory X hX n] (fun ω ↦ multiEdgeWeight W X n (X i n ω + d) ω) := by
  have h1 := measurable_coord_multiHistory hX i (le_refl n)
  have h2 : Measurable[multiHistory X hX n] (fun ω ↦ multiCrossingCount X n (X i n ω + d) ω) :=
    measurable_to_countable_with _ fun k ↦ by
      rw [show (fun ω ↦ multiCrossingCount X n (X i n ω + d) ω) ⁻¹' {k} =
          ⋃ z : ℤ, ({ω | X i n ω + d = z} ∩ {ω | multiCrossingCount X n z ω = k}) from by
        ext ω; simp [eq_comm]]
      exact MeasurableSet.iUnion fun z ↦ ((h1.add_const d) (measurableSet_singleton z)).inter
        ((measurable_multiCrossingCount_history hX n z) (measurableSet_singleton k))
  exact (measurable_of_countable (f := fun p : ℤ × ℕ ↦ W p.1 p.2)).comp
    ((h1.add_const d).prodMk h2)
/-- For `K = 1`, `multiHistory` coincides with `singleHistory` of walker `0`. -/
theorem multiHistory_eq_singleHistory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 1 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) :
    multiHistory X hX = singleHistory (X 0) (hX 0) := by
  refine Filtration.ext (funext fun n ↦ ?_)
  rw [multiHistory_apply, singleHistory_apply]; simp_rw [iSup_unique]; rfl
/-- Finite-prefix map `ω ↦ (m : Fin (n + 1)) ↦ (i : Fin K) ↦ X i m ω`. -/
def multiPrefix {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    Fin (n + 1) → Fin K → ℤ := fun m i ↦ X i m ω
/-- Unfolding identity for `multiPrefix`. -/
theorem multiPrefix_def {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    multiPrefix X n ω = fun (m : Fin (n + 1)) i ↦ X i m ω := by rfl
/-- Evaluation of `multiPrefix` at time `m` and walker `i`. -/
@[simp] theorem multiPrefix_apply {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (ω : Ω) (m : Fin (n + 1)) (i : Fin K) : multiPrefix X n ω m i = X i m ω := by rfl
/-- Measurability of `multiPrefix X n` with respect to `multiHistory X hX n`. -/
theorem measurable_multiPrefix_history {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable[multiHistory X hX n] (multiPrefix X n) := by
  refine measurable_to_countable_with (multiHistory X hX n) fun γ ↦ ?_
  rw [show multiPrefix X n ⁻¹' {γ} = ⋂ m : Fin (n + 1), ⋂ i : Fin K, {ω | X i m ω = γ m i} from
    by ext ω; simp [multiPrefix_apply, funext_iff]]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun i ↦
    (measurable_coord_multiHistory hX i (Nat.lt_succ_iff.mp m.isLt)) (measurableSet_singleton _)
/-- Measurability of `multiPrefix X n` with respect to the ambient σ-algebra. -/
@[fun_prop] theorem measurable_multiPrefix {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin K → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable (multiPrefix X n) :=
  (measurable_multiPrefix_history hX n).mono ((multiHistory X hX).le n) le_rfl
/-- Characterization of `multiHistory X hX n` as the pullback σ-algebra of `multiPrefix X n`. -/
theorem multiHistory_eq_comap_multiPrefix {K : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin K → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    multiHistory X hX n = MeasurableSpace.comap (multiPrefix X n) inferInstance := by
  refine le_antisymm ?_ (measurable_multiPrefix_history hX n).comap_le
  rw [multiHistory_apply]; exact iSup₂_le fun m hm ↦ iSup_le fun i ↦ Measurable.comap_le <|
    ((measurable_pi_apply i).comp (measurable_pi_apply
      (X := fun _ : Fin (n + 1) ↦ Fin K → ℤ) ⟨m, Nat.lt_succ_of_le hm⟩)).comp (comap_measurable _)
/-- Number of traversals of edge `{z, z + 1}` along a finite trajectory prefix `γ`. -/
def prefixCrossingCount {K n : ℕ} (γ : Fin (n + 1) → Fin K → ℤ) (z : ℤ) : ℕ :=
  ∑ i : Fin K, ∑ m : Fin n, if edgeTraversed (γ m.castSucc i) (γ m.succ i) z then 1 else 0
/-- Unfolding identity for `prefixCrossingCount`. -/
theorem prefixCrossingCount_def {K n : ℕ} (γ : Fin (n + 1) → Fin K → ℤ) (z : ℤ) :
    prefixCrossingCount γ z = ∑ i : Fin K, ∑ m : Fin n,
      if edgeTraversed (γ m.castSucc i) (γ m.succ i) z then 1 else 0 := by rfl
/-- At length `1` (time `0`), a prefix has zero crossings. -/
@[simp] theorem prefixCrossingCount_zero {K : ℕ} (γ : Fin 1 → Fin K → ℤ) (z : ℤ) :
    prefixCrossingCount γ z = 0 := by simp [prefixCrossingCount_def]
/-- Evaluation of `prefixCrossingCount` on `multiPrefix X n ω` equals `multiCrossingCount`. -/
theorem prefixCrossingCount_multiPrefix {K : ℕ} {Ω : Type*} (X : Fin K → ℕ → Ω → ℤ)
    (n : ℕ) (z : ℤ) (ω : Ω) :
    prefixCrossingCount (multiPrefix X n ω) z = multiCrossingCount X n z ω := by
  simp only [prefixCrossingCount_def, multiCrossingCount_def, multiPrefix_apply,
    Fin.val_castSucc, Fin.val_succ]
  exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun m ↦
    if edgeTraversed (X i m ω) (X i (m + 1) ω) z then 1 else 0) n
/-- `prefixCrossingCount` is invariant under permuting walker indices. -/
theorem prefixCrossingCount_permute {K n : ℕ} (γ : Fin (n + 1) → Fin K → ℤ)
    (e : Equiv.Perm (Fin K)) (z : ℤ) :
    prefixCrossingCount (fun m i ↦ γ m (e i)) z = prefixCrossingCount γ z :=
  Equiv.sum_comp e fun i ↦
    ∑ m : Fin n, if edgeTraversed (γ m.castSucc i) (γ m.succ i) z then 1 else 0
/-- A finite prefix traverses only finitely many edges. -/
theorem finite_ne_zero_prefixCrossingCount {K n : ℕ} (γ : Fin (n + 1) → Fin K → ℤ) :
    {z : ℤ | prefixCrossingCount γ z ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun i : Fin K ↦ Set.finite_iUnion fun m : Fin n ↦
      Set.toFinite {γ m.castSucc i, γ m.succ i}).subset fun z hz ↦ ?_
  obtain ⟨i, m, hm⟩ : ∃ (i : Fin K) (m : Fin n), edgeTraversed (γ m.castSucc i) (γ m.succ i) z :=
    by simpa [prefixCrossingCount_def, Finset.sum_eq_zero_iff] using hz
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m, by
    rcases (edgeTraversed_iff _ _ _).mp hm with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp⟩⟩
/-- Shifting crossing counts by a finite prefix preserves the property that all but finitely many
initial edge weights equal `1`. -/
theorem finite_ne_one_shiftCount_of_finite {K n : ℕ} {W : ℤ → ℕ → ℝ}
    (h1 : {z : ℤ | W z 0 ≠ 1}.Finite) (γ : Fin (n + 1) → Fin K → ℤ) :
    {z : ℤ | W z (prefixCrossingCount γ z) ≠ 1}.Finite :=
  (h1.union (finite_ne_zero_prefixCrossingCount γ)).subset fun z hz ↦
    if h0 : prefixCrossingCount γ z = 0 then Or.inl (by simpa [h0] using hz) else Or.inr h0

/-- Multi-walker interacting edge-reinforced random walk on `ℤ` with reinforcement scheme `W` and
initial positions `x₀` (§4.1). -/
structure IsMultiWalkerERRW {K : ℕ} [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (W : ℤ → ℕ → ℝ) (x₀ : Fin K → ℤ) (X : Fin K → ℕ → Ω → ℤ) (P : Measure Ω)
    [IsProbabilityMeasure P] : Prop where
  /-- The reinforcement scheme is strictly positive and monotone in the crossing count. -/
  scheme : IsReinforcementScheme W
  /-- Each walker position random variable is measurable. -/
  measurable_X : ∀ i n, Measurable (X i n)
  /-- All walkers start at `x₀` almost surely. -/
  init_pos : ∀ᵐ ω ∂P, ∀ i, X i 0 ω = x₀ i
  /-- At each step, almost surely exactly one walker jumps by `±1` and the others stay fixed. -/
  step_support : ∀ n, ∀ᵐ ω ∂P, ∃ i : Fin K,
    (X i (n + 1) ω = X i n ω + 1 ∨ X i (n + 1) ω = X i n ω - 1) ∧
    ∀ j ≠ i, X j (n + 1) ω = X j n ω
  /-- Conditional probability that walker `i` jumps right at step `n` given `𝒢ₙ`. -/
  condProb_right : ∀ n (i : Fin K),
    P[{ω | X i (n + 1) ω = X i n ω + 1 ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω}.indicator
      (1 : Ω → ℝ) | multiHistory X measurable_X n] =ᵐ[P]
    fun ω ↦ (1 / (K : ℝ)) * (multiEdgeWeight W X n (X i n ω) ω /
      (multiEdgeWeight W X n (X i n ω - 1) ω + multiEdgeWeight W X n (X i n ω) ω))
  /-- Conditional probability that walker `i` jumps left at step `n` given `𝒢ₙ`. -/
  condProb_left : ∀ n (i : Fin K),
    P[{ω | X i (n + 1) ω = X i n ω - 1 ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω}.indicator
      (1 : Ω → ℝ) | multiHistory X measurable_X n] =ᵐ[P]
    fun ω ↦ (1 / (K : ℝ)) * (multiEdgeWeight W X n (X i n ω - 1) ω /
      (multiEdgeWeight W X n (X i n ω - 1) ω + multiEdgeWeight W X n (X i n ω) ω))

/-- A `1`-walker `IsMultiWalkerERRW` yields a single-walker `IsSingleWalkerERRW`. -/
theorem IsMultiWalkerERRW.toSingle {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {x₀ : Fin 1 → ℤ} {X : Fin 1 → ℕ → Ω → ℤ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P) : IsSingleWalkerERRW W (X 0) P where
  scheme := h.scheme; measurable_X := h.measurable_X 0
  step_support n := by
    filter_upwards [h.step_support n] with ω ⟨i, hi, _⟩; rwa [Subsingleton.elim i 0] at hi
  condProb_right n := by
    rw [← multiHistory_eq_singleHistory X h.measurable_X,
      show {ω | X 0 (n + 1) ω = X 0 n ω + 1} = {ω | X 0 (n + 1) ω = X 0 n ω + 1 ∧
        ∀ j : Fin 1, j ≠ 0 → X j (n + 1) ω = X j n ω} from by ext ω; simp]
    exact (h.condProb_right n 0).mono fun ω hω ↦ by
      simpa [multiEdgeWeight_eq_singleEdgeWeight] using hω
  condProb_left n := by
    rw [← multiHistory_eq_singleHistory X h.measurable_X,
      show {ω | X 0 (n + 1) ω = X 0 n ω - 1} = {ω | X 0 (n + 1) ω = X 0 n ω - 1 ∧
        ∀ j : Fin 1, j ≠ 0 → X j (n + 1) ω = X j n ω} from by ext ω; simp]
    exact (h.condProb_left n 0).mono fun ω hω ↦ by
      simpa [multiEdgeWeight_eq_singleEdgeWeight] using hω
/-- A single-walker ERRW starting at `x₀` almost surely yields a `1`-walker
`IsMultiWalkerERRW`. -/
theorem IsSingleWalkerERRW.toMulti {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {W : ℤ → ℕ → ℝ} {X : ℕ → Ω → ℤ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsSingleWalkerERRW W X P) (x₀ : ℤ) (hx₀ : ∀ᵐ ω ∂P, X 0 ω = x₀) :
    IsMultiWalkerERRW (K := 1) W (fun _ ↦ x₀) (fun _ ↦ X) P where
  scheme := h.scheme; measurable_X _ := h.measurable_X
  init_pos := by filter_upwards [hx₀] with ω hω _; exact hω
  step_support n := by
    filter_upwards [h.step_support n] with ω hω
    exact ⟨0, hω, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩
  condProb_right n i := by
    rw [Subsingleton.elim i 0, multiHistory_eq_singleHistory (fun _ ↦ X) (fun _ ↦ h.measurable_X),
      show {ω | X (n + 1) ω = X n ω + 1 ∧ ∀ j : Fin 1, j ≠ 0 → X (n + 1) ω = X n ω} =
        {ω | X (n + 1) ω = X n ω + 1} from by ext ω; simp]
    exact (h.condProb_right n).mono fun ω hω ↦ by
      simpa [multiEdgeWeight_eq_singleEdgeWeight] using hω
  condProb_left n i := by
    rw [Subsingleton.elim i 0, multiHistory_eq_singleHistory (fun _ ↦ X) (fun _ ↦ h.measurable_X),
      show {ω | X (n + 1) ω = X n ω - 1 ∧ ∀ j : Fin 1, j ≠ 0 → X (n + 1) ω = X n ω} =
        {ω | X (n + 1) ω = X n ω - 1} from by ext ω; simp]
    exact (h.condProb_left n).mono fun ω hω ↦ by
      simpa [multiEdgeWeight_eq_singleEdgeWeight] using hω
/-- Measurability of a finite-prefix cylinder event under `multiHistory X h.measurable_X n`. -/
theorem IsMultiWalkerERRW.measurableSet_prefixEvent {K : ℕ} [NeZero K] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P) {n : ℕ}
    (γ : Fin (n + 1) → Fin K → ℤ) : MeasurableSet[multiHistory X h.measurable_X n]
      {ω | ∀ m : Fin (n + 1), ∀ i, X i m ω = γ m i} :=
  (show {ω | ∀ m : Fin (n + 1), ∀ i, X i m ω = γ m i} = multiPrefix X n ⁻¹' {γ} from by
    ext ω; simp [multiPrefix_apply, funext_iff]) ▸
    (measurable_multiPrefix_history h.measurable_X n) (measurableSet_singleton γ)
/-- Measurability of a single-walker one-step displacement event. -/
theorem IsMultiWalkerERRW.measurableSet_stepEvent {K : ℕ} [NeZero K] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {W : ℤ → ℕ → ℝ} {x₀ : Fin K → ℤ} {X : Fin K → ℕ → Ω → ℤ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : IsMultiWalkerERRW W x₀ X P) (n : ℕ) (i : Fin K)
    (d : ℤ) : MeasurableSet
      {ω | X i (n + 1) ω = X i n ω + d ∧ ∀ j ≠ i, X j (n + 1) ω = X j n ω} := by
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_eq_fun (h.measurable_X i (n + 1))
      ((h.measurable_X i n).add_const d)).inter (MeasurableSet.iInter fun j ↦ ?_)
  by_cases hj : j = i <;>
    simp [hj, measurableSet_eq_fun (h.measurable_X j (n + 1)) (h.measurable_X j n)]

/-! ### Canonical Ionescu--Tulcea Construction -/

/-- Canonical path space for `K` integer-valued walkers. -/
abbrev MultiPathSpace (K : ℕ) := ℕ → (Fin K → ℤ)
/-- Coordinate process on `MultiPathSpace K` for walker `i` at time `n`. -/
def multiCoord {K : ℕ} (i : Fin K) (n : ℕ) (ω : MultiPathSpace K) : ℤ := ω n i
/-- Unfolding identity for `multiCoord`. -/
theorem multiCoord_def {K : ℕ} (i : Fin K) (n : ℕ) (ω : MultiPathSpace K) :
    multiCoord i n ω = ω n i := by rfl
/-- Evaluation of the canonical coordinate process. -/
@[simp] theorem multiCoord_apply {K : ℕ} (i : Fin K) (n : ℕ) (ω : MultiPathSpace K) :
    multiCoord i n ω = ω n i := by rfl
/-- Measurability of the canonical coordinate process. -/
@[fun_prop] theorem measurable_multiCoord {K : ℕ} (i : Fin K) (n : ℕ) :
    Measurable (multiCoord (K := K) i n) := (measurable_pi_apply i).comp (measurable_pi_apply n)
/-- On canonical path space, `multiHistory multiCoord` at time `n` equals Mathlib's `piLE n`. -/
theorem multiHistory_multiCoord_eq_piLE {K : ℕ} (n : ℕ) :
    multiHistory (multiCoord (K := K)) measurable_multiCoord n =
      Filtration.piLE (X := fun _ : ℕ ↦ Fin K → ℤ) n := by
  rw [Filtration.piLE_eq_comap_frestrictLe, multiHistory_apply]; refine le_antisymm ?_ ?_
  · exact iSup₂_le fun m hm ↦ iSup_le fun i ↦ Measurable.comap_le <| ((measurable_pi_apply i).comp
      (measurable_pi_apply (X := fun _ : Finset.Iic n ↦ Fin K → ℤ)
        ⟨m, Finset.mem_Iic.2 hm⟩)).comp (comap_measurable _)
  · refine Measurable.comap_le (measurable_to_countable_with _ fun u ↦ ?_)
    rw [show frestrictLe (π := fun _ : ℕ ↦ Fin K → ℤ) n ⁻¹' {u} = ⋂ m : Finset.Iic n,
        ⋂ i : Fin K, {ω : MultiPathSpace K | multiCoord i m.1 ω = u m i} from by
      ext ω; simp [frestrictLe_apply, funext_iff]]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun i ↦
      (measurable_coord_multiHistory measurable_multiCoord i (Finset.mem_Iic.1 m.2))
        (measurableSet_singleton _)
/-- Crossing count of edge `{z, z + 1}` read from a `Finset.Iic n` trajectory prefix. -/
def iicCrossings {K n : ℕ} (u : Π _ : Finset.Iic n, Fin K → ℤ) (z : ℤ) : ℕ :=
  ∑ i : Fin K, ∑ m : Fin n, if edgeTraversed (u ⟨m.1, Finset.mem_Iic.2 (Nat.le_of_lt m.isLt)⟩ i)
    (u ⟨m.1 + 1, Finset.mem_Iic.2 m.isLt⟩ i) z then 1 else 0
/-- Unfolding identity for `iicCrossings`. -/
theorem iicCrossings_def {K n : ℕ} (u : Π _ : Finset.Iic n, Fin K → ℤ) (z : ℤ) :
    iicCrossings u z = ∑ i : Fin K, ∑ m : Fin n,
      if edgeTraversed (u ⟨m.1, Finset.mem_Iic.2 (Nat.le_of_lt m.isLt)⟩ i)
        (u ⟨m.1 + 1, Finset.mem_Iic.2 m.isLt⟩ i) z then 1 else 0 := by rfl
private theorem iicCrossings_frestrictLe {K : ℕ} (n : ℕ) (z : ℤ) (ω : MultiPathSpace K) :
    iicCrossings (frestrictLe n ω) z = multiCrossingCount multiCoord n z ω := by
  simp only [iicCrossings_def, multiCrossingCount_def]
  exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (fun m ↦
    if edgeTraversed (multiCoord i m ω) (multiCoord i (m + 1) ω) z then 1 else 0) n
/-- Target state after moving walker `p.1` right (`p.2 = true`) or left (`p.2 = false`). -/
def stepTarget {K : ℕ} (x : Fin K → ℤ) (p : Fin K × Bool) : Fin K → ℤ :=
  Function.update x p.1 (if p.2 then x p.1 + 1 else x p.1 - 1)
/-- Unfolding identity for `stepTarget`. -/
theorem stepTarget_def {K : ℕ} (x : Fin K → ℤ) (p : Fin K × Bool) : stepTarget x p =
    Function.update x p.1 (if p.2 then x p.1 + 1 else x p.1 - 1) := by rfl
/-- Injectivity of `stepTarget x` in the move choice `(i, b)`. -/
theorem stepTarget_injective {K : ℕ} (x : Fin K → ℤ) : Function.Injective (stepTarget x) := by
  intro p₁ p₂ hp; have hval := congrFun hp p₁.1
  by_cases hi : p₁.1 = p₂.1
  · simp only [stepTarget_def, Function.update_self, ← hi] at hval
    cases h1 : p₁.2 <;> cases h2 : p₂.2 <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hval <;>
      [exact Prod.ext hi (by rw [h1, h2]); omega; omega; exact Prod.ext hi (by rw [h1, h2])]
  · simp only [stepTarget_def, Function.update_self, Function.update_of_ne hi] at hval
    cases h1 : p₁.2 <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hval <;> omega
/-- Branch probability for move `(i, b)` from state `x` with crossing counts `c`. -/
noncomputable def stepBranchProb {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ)
    (x : Fin K → ℤ) (p : Fin K × Bool) : ℝ :=
  (1 / (K : ℝ)) * ((if p.2 then W (x p.1) (c (x p.1)) else W (x p.1 - 1) (c (x p.1 - 1))) /
    (W (x p.1 - 1) (c (x p.1 - 1)) + W (x p.1) (c (x p.1))))
/-- Unfolding identity for `stepBranchProb`. -/
theorem stepBranchProb_def {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ)
    (x : Fin K → ℤ) (p : Fin K × Bool) : stepBranchProb W c x p = (1 / (K : ℝ)) *
      ((if p.2 then W (x p.1) (c (x p.1)) else W (x p.1 - 1) (c (x p.1 - 1))) /
        (W (x p.1 - 1) (c (x p.1 - 1)) + W (x p.1) (c (x p.1)))) := by rfl
/-- Nonnegativity of `stepBranchProb` under a reinforcement scheme. -/
theorem stepBranchProb_nonneg {K : ℕ} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (c : ℤ → ℕ) (x : Fin K → ℤ) (p : Fin K × Bool) : 0 ≤ stepBranchProb W c x p :=
  mul_nonneg (by positivity)
    (div_nonneg (by split_ifs <;> exact hW.nonneg _ _) (hW.pos_add _ _ _ _).le)
/-- Upper bound `stepBranchProb ≤ 1` under a reinforcement scheme with `K ≠ 0`. -/
theorem stepBranchProb_le_one {K : ℕ} [NeZero K] {W : ℤ → ℕ → ℝ}
    (hW : IsReinforcementScheme W) (c : ℤ → ℕ) (x : Fin K → ℤ) (p : Fin K × Bool) :
    stepBranchProb W c x p ≤ 1 := by
  rw [stepBranchProb_def]
  refine (mul_le_of_le_one_left ?_ ?_).trans ?_
  · exact div_nonneg (by split_ifs <;> exact hW.nonneg _ _) (hW.pos_add _ _ _ _).le
  · exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos K)) (by positivity)
  · exact div_le_one_of_le₀ (by split_ifs <;> [exact le_add_of_nonneg_left (hW.nonneg _ _);
      exact le_add_of_nonneg_right (hW.nonneg _ _)]) (hW.pos_add _ _ _ _).le
private theorem stepBranchProb_sum_bool {K : ℕ} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (c : ℤ → ℕ) (x : Fin K → ℤ) (i : Fin K) :
    stepBranchProb W c x (i, true) + stepBranchProb W c x (i, false) = 1 / (K : ℝ) := by
  simp only [stepBranchProb_def, ↓reduceIte, Bool.false_eq_true]
  rw [← mul_add, ← add_div, add_comm (W (x i) _),
    div_self (hW.ne_zero_add (x i - 1) (x i) (c (x i - 1)) (c (x i))), mul_one]
/-- One-step transition probability from state `x` to state `y` with crossing counts `c`. -/
noncomputable def stepTransitionProb {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ)
    (x y : Fin K → ℤ) : ℝ :=
  ∑ i : Fin K,
    ((if y = Function.update x i (x i + 1) then stepBranchProb W c x (i, true) else 0) +
      (if y = Function.update x i (x i - 1) then stepBranchProb W c x (i, false) else 0))
/-- Unfolding identity for `stepTransitionProb`. -/
theorem stepTransitionProb_def {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ) (x y : Fin K → ℤ) :
    stepTransitionProb W c x y = ∑ i : Fin K,
      ((if y = Function.update x i (x i + 1) then (1 / (K : ℝ)) *
        (W (x i) (c (x i)) / (W (x i - 1) (c (x i - 1)) + W (x i) (c (x i)))) else 0) +
      (if y = Function.update x i (x i - 1) then (1 / (K : ℝ)) *
        (W (x i - 1) (c (x i - 1)) / (W (x i - 1) (c (x i - 1)) + W (x i) (c (x i))))
      else 0)) := by
  simp only [stepTransitionProb, stepBranchProb_def, ↓reduceIte, Bool.false_eq_true]
/-- Nonnegativity of `stepTransitionProb` under a reinforcement scheme. -/
theorem stepTransitionProb_nonneg {K : ℕ} {W : ℤ → ℕ → ℝ} (hW : IsReinforcementScheme W)
    (c : ℤ → ℕ) (x y : Fin K → ℤ) : 0 ≤ stepTransitionProb W c x y :=
  Finset.sum_nonneg fun i _ ↦ add_nonneg
    (by split_ifs <;> first | exact stepBranchProb_nonneg hW c x _ | exact le_rfl)
    (by split_ifs <;> first | exact stepBranchProb_nonneg hW c x _ | exact le_rfl)
private theorem stepTransitionProb_eq_sum_target {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ)
    (x y : Fin K → ℤ) : stepTransitionProb W c x y =
      ∑ p : Fin K × Bool, if y = stepTarget x p then stepBranchProb W c x p else 0 := by
  rw [stepTransitionProb, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Fintype.sum_bool, stepTarget_def, ↓reduceIte, Bool.false_eq_true]
/-- Transition probability to a target state `stepTarget x p` equals `stepBranchProb W c x p`. -/
theorem stepTransitionProb_stepTarget {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ)
    (x : Fin K → ℤ) (p : Fin K × Bool) :
    stepTransitionProb W c x (stepTarget x p) = stepBranchProb W c x p := by
  rw [stepTransitionProb_eq_sum_target, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; exact ite_eq_right (fun h ↦ absurd (stepTarget_injective x h).symm hqp)
  · intro hp; exact (hp (Finset.mem_univ p)).elim
/-- Right-jump transition weight formula for `stepTransitionProb`. -/
@[simp] theorem stepTransitionProb_update_add_one {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ)
    (x : Fin K → ℤ) (i : Fin K) :
    stepTransitionProb W c x (Function.update x i (x i + 1)) =
      (1 / (K : ℝ)) * (W (x i) (c (x i)) / (W (x i - 1) (c (x i - 1)) + W (x i) (c (x i)))) :=
  stepTransitionProb_stepTarget W c x (i, true)
/-- Left-jump transition weight formula for `stepTransitionProb`. -/
@[simp] theorem stepTransitionProb_update_sub_one {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ)
    (x : Fin K → ℤ) (i : Fin K) :
    stepTransitionProb W c x (Function.update x i (x i - 1)) = (1 / (K : ℝ)) *
      (W (x i - 1) (c (x i - 1)) / (W (x i - 1) (c (x i - 1)) + W (x i) (c (x i)))) :=
  stepTransitionProb_stepTarget W c x (i, false)
/-- If `y` is not a valid single-walker nearest-neighbor step from `x`, its transition probability
is zero. -/
theorem stepTransitionProb_eq_zero_of_not_step {K : ℕ} (W : ℤ → ℕ → ℝ) (c : ℤ → ℕ)
    {x y : Fin K → ℤ}
    (hy : ¬∃ i : Fin K, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j ≠ i, y j = x j) :
    stepTransitionProb W c x y = 0 := by
  rw [stepTransitionProb]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : y ≠ Function.update x i (x i + 1) := fun h ↦
    hy ⟨i, Or.inl (by simpa using congrFun h i), fun j hj ↦ by simpa [hj] using congrFun h j⟩
  have h2 : y ≠ Function.update x i (x i - 1) := fun h ↦
    hy ⟨i, Or.inr (by simpa using congrFun h i), fun j hj ↦ by simpa [hj] using congrFun h j⟩
  simp [h1, h2]
private noncomputable def multiStepPMF (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (n : ℕ) (u : Π _ : Finset.Iic n, Fin K → ℤ) :
    PMF (Fin K → ℤ) :=
  let x := u ⟨n, Finset.mem_Iic.2 le_rfl⟩; let c := iicCrossings u
  (PMF.ofFintype (fun p : Fin K × Bool ↦ ENNReal.ofReal (stepBranchProb W c x p)) (by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, ← ENNReal.ofReal_add (stepBranchProb_nonneg hW c x (_, true))
      (stepBranchProb_nonneg hW c x (_, false)), stepBranchProb_sum_bool hW c x]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)), ENNReal.ofReal_one])).map
    (stepTarget x)
private theorem multiStepPMF_apply (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (n : ℕ) (u : Π _ : Finset.Iic n, Fin K → ℤ)
    (y : Fin K → ℤ) : multiStepPMF K W hW n u y = ENNReal.ofReal
      (stepTransitionProb W (iicCrossings u) (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) y) := by
  let x := u ⟨n, Finset.mem_Iic.2 le_rfl⟩; let c := iicCrossings u
  simp only [multiStepPMF, PMF.map_apply, PMF.ofFintype_apply, tsum_fintype,
    stepTransitionProb_eq_sum_target]
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦
    by split_ifs; exacts [stepBranchProb_nonneg hW c x p, le_rfl]]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
/-- One-step Markov transition kernel for the `K`-walker ERRW on `ℤ`. -/
noncomputable def multiWalkerKernel (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (n : ℕ) : Kernel (Π _ : Finset.Iic n, Fin K → ℤ) (Fin K → ℤ) :=
  Kernel.ofPMF (multiStepPMF K W hW n)
instance instIsMarkovKernelMultiWalkerKernel (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (n : ℕ) : IsMarkovKernel (multiWalkerKernel K W hW n) := by
  rw [multiWalkerKernel]; infer_instance
/-- Singleton transition mass of `multiWalkerKernel`. -/
@[simp] theorem multiWalkerKernel_apply_singleton (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (n : ℕ) (u : Π _ : Finset.Iic n, Fin K → ℤ) (y : Fin K → ℤ) :
    multiWalkerKernel K W hW n u {y} = ENNReal.ofReal
      (stepTransitionProb W (iicCrossings u) (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) y) := by
  rw [multiWalkerKernel, Kernel.ofPMF_apply_singleton, multiStepPMF_apply]
/-- Canonical Ionescu--Tulcea path-space probability measure for the `K`-walker ERRW on `ℤ`
starting at `x₀`. -/
noncomputable def multiWalkerERRWMeasure (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (x₀ : Fin K → ℤ) : Measure (MultiPathSpace K) :=
  Kernel.trajMeasure (Measure.dirac x₀) (multiWalkerKernel K W hW)
/-- Unfolding identity for `multiWalkerERRWMeasure`. -/
theorem multiWalkerERRWMeasure_def (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (x₀ : Fin K → ℤ) : multiWalkerERRWMeasure K W hW x₀ =
      Kernel.trajMeasure (Measure.dirac x₀) (multiWalkerKernel K W hW) := by rfl
instance instIsProbabilityMeasureMultiWalkerERRWMeasure (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (x₀ : Fin K → ℤ) :
    IsProbabilityMeasure (multiWalkerERRWMeasure K W hW x₀) := by
  rw [multiWalkerERRWMeasure_def]; infer_instance
private theorem canonical_condProb_step (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (x₀ : Fin K → ℤ) (n : ℕ) (i : Fin K) (b : Bool) :
    let P := multiWalkerERRWMeasure K W hW x₀
    let E : Set (MultiPathSpace K) := {ω | multiCoord i (n + 1) ω =
      (if b then multiCoord i n ω + 1 else multiCoord i n ω - 1) ∧
      ∀ j ≠ i, multiCoord j (n + 1) ω = multiCoord j n ω}
    P[E.indicator (1 : MultiPathSpace K → ℝ) |
        multiHistory (multiCoord (K := K)) measurable_multiCoord n] =ᵐ[P]
      fun ω ↦ stepBranchProb W (fun z ↦ multiCrossingCount multiCoord n z ω)
        (fun j ↦ multiCoord j n ω) (i, b) := by
  intro P E; rw [multiHistory_multiCoord_eq_piLE, Filtration.piLE_eq_comap_frestrictLe]
  let π : MultiPathSpace K → Π _ : Finset.Iic n, Fin K → ℤ := frestrictLe n
  let g : (Π _ : Finset.Iic n, Fin K → ℤ) → ℝ := fun u ↦
    stepBranchProb W (iicCrossings u) (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (i, b)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap π inferInstance] (fun ω ↦ g (π ω)) :=
    ((measurable_of_countable (f := g)).comp (comap_measurable π)).stronglyMeasurable
  simp_rw [← show ∀ ω, g (π ω) = stepBranchProb W (fun z ↦ multiCrossingCount multiCoord n z ω)
      (fun j ↦ multiCoord j n ω) (i, b) from fun ω ↦ by
    simp [g, π, stepBranchProb_def, iicCrossings_frestrictLe]]
  let S₀ : Set ((Π _ : Finset.Iic n, Fin K → ℤ) × (Fin K → ℤ)) :=
    {p | p.2 = stepTarget (p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩) (i, b)}
  let f₀ := S₀.indicator (fun _ ↦ (1 : ℝ))
  have hE_eq : E = (fun ω ↦ (π ω, ω (n + 1))) ⁻¹' S₀ := by
    ext ω; simp only [E, S₀, π, Set.mem_preimage, Set.mem_ofPred_eq, multiCoord_apply,
      stepTarget_def, frestrictLe_apply, funext_iff]
    exact ⟨fun ⟨h1, h2⟩ j ↦ by by_cases hj : j = i <;> [subst hj; skip] <;> simp_all,
      fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩⟩
  have hE_ind : E.indicator (1 : MultiPathSpace K → ℝ) = fun ω ↦ f₀ (π ω, ω (n + 1)) :=
    hE_eq ▸ rfl
  have hmap : Measurable (fun ω : MultiPathSpace K ↦ (π ω, ω (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hE_int : Integrable (E.indicator (1 : MultiPathSpace K → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (by rw [hE_eq]; exact hmap MeasurableSet.of_discrete)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (measurable_frestrictLe n).comap_le hE_int
    (fun _ _ _ ↦ (Integrable.of_bound (hg_sm.mono (measurable_frestrictLe n).comap_le
      ).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (stepBranchProb_nonneg hW _ _ _)]
        exact stepBranchProb_le_one hW _ _ _)).integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
  rintro s ⟨T, hT, rfl⟩ _
  have h_cp : P.map (fun ω ↦ (π ω, ω (n + 1))) = P.map π ⊗ₘ multiWalkerKernel K W hW n := by
    dsimp only [P, π]; rw [multiWalkerERRWMeasure_def]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hf₀_int : IntegrableOn f₀ (T ×ˢ Set.univ) (P.map π ⊗ₘ multiWalkerKernel K W hW n) := by
    rw [← h_cp]; refine Integrable.integrableOn ((integrable_map_measure
      (measurable_of_countable (f := f₀)).aestronglyMeasurable hmap.aemeasurable).mpr ?_)
    change Integrable (fun ω ↦ f₀ (π ω, ω (n + 1))) P; rwa [← hE_ind]
  rw [← setIntegral_map hT (measurable_of_countable (f := g)).aestronglyMeasurable
      (measurable_frestrictLe n).aemeasurable,
    show ∫ ω in π ⁻¹' T, E.indicator (1 : MultiPathSpace K → ℝ) ω ∂P =
      ∫ u in T, ∫ y, f₀ (u, y) ∂multiWalkerKernel K W hW n u ∂(P.map π) from by
      rw [hE_ind, show π ⁻¹' T = (fun ω ↦ (π ω, ω (n + 1))) ⁻¹' (T ×ˢ Set.univ) from by
          ext ω; simp,
        ← setIntegral_map (hT.prod .univ)
          (measurable_of_countable (f := f₀)).aestronglyMeasurable hmap.aemeasurable,
        h_cp, Measure.setIntegral_compProd hT .univ hf₀_int]; simp_rw [setIntegral_univ]]
  refine setIntegral_congr_fun hT fun u _ ↦ ?_
  let y₀ := stepTarget (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (i, b)
  rw [show (fun y ↦ f₀ (u, y)) = ({y₀} : Set (Fin K → ℤ)).indicator (fun _ ↦ 1) from by
      ext y; simp only [f₀, S₀, y₀, Set.indicator_apply, Set.mem_ofPred_eq,
        Set.mem_singleton_iff],
    integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one, Measure.real,
    multiWalkerKernel_apply_singleton, stepTransitionProb_stepTarget,
    ENNReal.toReal_ofReal (stepBranchProb_nonneg hW _ _ (i, b))]
/-- The canonical coordinate process under `multiWalkerERRWMeasure K W hW x₀` satisfies
`IsMultiWalkerERRW W x₀ multiCoord`. -/
theorem isMultiWalkerERRW_canonical (K : ℕ) [NeZero K] (W : ℤ → ℕ → ℝ)
    (hW : IsReinforcementScheme W) (x₀ : Fin K → ℤ) :
    IsMultiWalkerERRW W x₀ multiCoord (multiWalkerERRWMeasure K W hW x₀) where
  scheme := hW; measurable_X := measurable_multiCoord
  init_pos := by
    let ev0 : (Π _ : Finset.Iic 0, Fin K → ℤ) → Fin K → ℤ :=
      fun u ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩
    have hev0 : Measurable ev0 := measurable_pi_apply _
    have h0 : (multiWalkerERRWMeasure K W hW x₀).map (ev0 ∘ frestrictLe 0) =
        Measure.dirac x₀ := by
      rw [← Measure.map_map hev0 (measurable_frestrictLe 0), multiWalkerERRWMeasure_def,
        Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
        Measure.map_map hev0 (MeasurableEquiv.measurable _), (by ext x i; rfl : (ev0 ∘
        (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Fin K → ℤ).symm) = id), Measure.map_id]
    filter_upwards [ae_of_ae_map (measurable_pi_apply 0).aemeasurable
      (h0.symm ▸ (ae_dirac_iff (measurableSet_singleton x₀)).mpr rfl)] with ω hω i
    simp [multiCoord_apply, hω]
  step_support n := by
    let P := multiWalkerERRWMeasure K W hW x₀
    let φ : MultiPathSpace K → (Π _ : Finset.Iic n, Fin K → ℤ) × (Fin K → ℤ) :=
      fun ω ↦ (frestrictLe n ω, ω (n + 1))
    let S : Set ((Π _ : Finset.Iic n, Fin K → ℤ) × (Fin K → ℤ)) :=
      {p | ∃ i : Fin K, (p.2 i = p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩ i + 1 ∨
        p.2 i = p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩ i - 1) ∧
        ∀ j ≠ i, p.2 j = p.1 ⟨n, Finset.mem_Iic.2 le_rfl⟩ j}
    have hS : P.map φ Sᶜ = 0 := by
      rw [show P.map φ = P.map (frestrictLe n) ⊗ₘ multiWalkerKernel K W hW n from by
          dsimp only [P, φ]; rw [multiWalkerERRWMeasure_def]
          exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm,
        Measure.compProd_apply MeasurableSet.of_discrete]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun u ↦ ?_)
      change (multiWalkerKernel K W hW n u) (Prod.mk u ⁻¹' Sᶜ) = 0
      rw [multiWalkerKernel, Kernel.ofPMF_apply,
        (multiStepPMF K W hW n u).toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
        Set.disjoint_iff]
      intro y ⟨hy_supp, hy_not⟩; exact (PMF.mem_support_iff _ _).mp hy_supp <| by
        rw [multiStepPMF_apply, stepTransitionProb_eq_zero_of_not_step _ _ hy_not,
          ENNReal.ofReal_zero]
    rw [Measure.map_apply ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
      MeasurableSet.of_discrete] at hS
    filter_upwards [ae_iff.mpr hS] with ω hω
    simpa [S, φ, multiCoord_apply, frestrictLe_apply] using hω
  condProb_right n i := (canonical_condProb_step K W hW x₀ n i true).mono fun ω hω ↦ by
    simpa [stepBranchProb_def, multiEdgeWeight_def] using hω
  condProb_left n i := (canonical_condProb_step K W hW x₀ n i false).mono fun ω hω ↦ by
    simpa [stepBranchProb_def, multiEdgeWeight_def] using hω

end Papers.arxiv_2311_08796

end
