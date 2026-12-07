module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Block Approximation Plans, Relative Entropy Bounds, and $W_\infty$ Couplings

This module formalizes the Carlier--Duval--Peyré--Schmitzer multi-marginal block approximation
machinery from Section 3.1 (`\label{subsec:upper_bound}`) of Nenna and Pegon (2024):

* the block approximation plan $\gamma_\delta$ (`blockApproxPlan`), its marginal identity
  (`isMultiCoupling_blockApproxPlan`), cell mass preservation (`blockApproxPlan_pi_cell`), and
  relative entropy upper bound (`klDiv_blockApproxPlan_le`);
* the diagonal-block $W_\infty$ coupling $\kappa_\delta \in \Pi(\gamma_0, \gamma_\delta)$
  (`blockApproxCoupling`, `isCoupling_blockApproxCoupling`, `ae_dist_le_of_blockApproxCoupling`,
  `ae_mem_pi_of_blockApproxCoupling`).

The locally Lipschitz upper bound (Theorem 3.2), Rényi-dimension variant (Remark 3.3), and
entropic convergence limit appear in `Papers.«arxiv-2307.03023».LipschitzUpperBound`.
All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

/-! ### Block Approximation Plan and Marginal Identity -/

section BlockPlan

/-- The conditional probability measure `(μ S)⁻¹ • (μ.restrict S)` on a set `S` of nonzero
measure, and `0` when `μ S = 0`. -/
@[expose]
def blockConditionalMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) : Measure α :=
  if μ S = 0 then 0 else (μ S)⁻¹ • (μ.restrict S)

/-- Definitional unfolding of `blockConditionalMeasure`. -/
theorem blockConditionalMeasure_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) :
    blockConditionalMeasure μ S = if μ S = 0 then 0 else (μ S)⁻¹ • (μ.restrict S) :=
  rfl

/-- `blockConditionalMeasure` vanishes on sets of measure zero. -/
@[simp]
theorem blockConditionalMeasure_of_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (h : μ S = 0) :
    blockConditionalMeasure μ S = 0 :=
  ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- `blockConditionalMeasure` on a set of nonzero measure. -/
theorem blockConditionalMeasure_of_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (h : μ S ≠ 0) :
    blockConditionalMeasure μ S = (μ S)⁻¹ • (μ.restrict S) :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- Evaluation of `blockConditionalMeasure` on a measurable conditioning set. -/
theorem blockConditionalMeasure_apply {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) (T : Set α) :
    blockConditionalMeasure μ S T = if μ S = 0 then 0 else (μ S)⁻¹ * μ (T ∩ S) := by
  by_cases h : μ S = 0
  · simp [h]
  · simp [blockConditionalMeasure_of_ne_zero h, smul_apply, Measure.restrict_apply' hS, h]

/-- On a finite measure space, `blockConditionalMeasure μ S` is a probability measure whenever
`μ S ≠ 0`. -/
theorem isProbabilityMeasure_blockConditionalMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {S : Set α} (h : μ S ≠ 0) :
    IsProbabilityMeasure (blockConditionalMeasure μ S) where
  measure_univ := by
    rw [blockConditionalMeasure_of_ne_zero h, smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, ENNReal.inv_mul_cancel h (measure_ne_top μ S)]

/-- On a finite measure space, `blockConditionalMeasure μ S` is a finite measure. -/
instance isFiniteMeasure_blockConditionalMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) :
    IsFiniteMeasure (blockConditionalMeasure μ S) := by
  by_cases h : μ S = 0
  · rw [blockConditionalMeasure_of_eq_zero h]; infer_instance
  · have : IsProbabilityMeasure (blockConditionalMeasure μ S) :=
      isProbabilityMeasure_blockConditionalMeasure h
    infer_instance

/-- The product cell `∏ i, A i (n i)` indexed by `n : Fin m → ℕ`. -/
@[expose]
def blockCell {m : ℕ} {X : Fin m → Type*}
    (A : ∀ i, ℕ → Set (X i)) (n : Fin m → ℕ) : Set (∀ i, X i) :=
  univ.pi fun i ↦ A i (n i)

/-- Definitional unfolding of `blockCell`. -/
theorem blockCell_def {m : ℕ} {X : Fin m → Type*}
    (A : ∀ i, ℕ → Set (X i)) (n : Fin m → ℕ) :
    blockCell A n = univ.pi fun i ↦ A i (n i) :=
  rfl

/-- Membership in `blockCell A n`. -/
@[simp]
theorem mem_blockCell_iff {m : ℕ} {X : Fin m → Type*}
    {A : ∀ i, ℕ → Set (X i)} {n : Fin m → ℕ} {x : ∀ i, X i} :
    x ∈ blockCell A n ↔ ∀ i, x i ∈ A i (n i) := by
  simp [blockCell_def]

/-- Measurability of `blockCell A n`. -/
theorem measurableSet_blockCell {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {A : ∀ i, ℕ → Set (X i)} (hA : ∀ i k, MeasurableSet (A i k)) (n : Fin m → ℕ) :
    MeasurableSet (blockCell A n) :=
  MeasurableSet.univ_pi fun i ↦ hA i (n i)

/-- Pairwise disjointness of `blockCell A` from marginal pairwise disjointness. -/
theorem pairwise_disjoint_blockCell {m : ℕ} {X : Fin m → Type*}
    {A : ∀ i, ℕ → Set (X i)} (hA : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂)) :
    Pairwise fun n₁ n₂ ↦ Disjoint (blockCell A n₁) (blockCell A n₂) := by
  intro n n' hne
  rw [Set.disjoint_left]
  intro x hx hx'
  have hcoord : ∃ i, n i ≠ n' i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hcoord
  exact Set.disjoint_left.mp (hA i hi) ((mem_blockCell_iff.mp hx) i) ((mem_blockCell_iff.mp hx') i)

/-- Union of all `blockCell A n` is `Set.univ` when each marginal family covers `Set.univ`. -/
theorem iUnion_blockCell_eq_univ {m : ℕ} {X : Fin m → Type*}
    {A : ∀ i, ℕ → Set (X i)} (hA : ∀ i, (⋃ k, A i k) = univ) :
    (⋃ n : Fin m → ℕ, blockCell A n) = univ := by
  ext x
  simp only [mem_iUnion, mem_blockCell_iff, mem_univ, iff_true]
  choose n hn using fun i ↦ mem_iUnion.mp (hA i ▸ mem_univ (x i))
  exact ⟨n, hn⟩

/-- The cell product measure `(γ₀)_n = γ₀(A_n) • ⨂_i μ_i^{n_i}` (eq. 432). -/
@[expose]
def blockCellPlan {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    (A : ∀ i, ℕ → Set (X i)) (n : Fin m → ℕ) : Measure (∀ i, X i) :=
  γ₀ (blockCell A n) • Measure.pi (fun i ↦ blockConditionalMeasure (μ i) (A i (n i)))

/-- Definitional unfolding of `blockCellPlan`. -/
theorem blockCellPlan_def {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    (A : ∀ i, ℕ → Set (X i)) (n : Fin m → ℕ) :
    blockCellPlan γ₀ μ A n =
      γ₀ (blockCell A n) • Measure.pi (fun i ↦ blockConditionalMeasure (μ i) (A i (n i))) :=
  rfl

/-- The block approximation plan `γ_δ = ∑_{n ∈ ℕ^m} (γ₀)_n` (eq. 434). -/
@[expose]
def blockApproxPlan {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    (A : ∀ i, ℕ → Set (X i)) : Measure (∀ i, X i) :=
  Measure.sum (blockCellPlan γ₀ μ A)

/-- Definitional unfolding of `blockApproxPlan`. -/
theorem blockApproxPlan_def {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    (A : ∀ i, ℕ → Set (X i)) :
    blockApproxPlan γ₀ μ A = Measure.sum (blockCellPlan γ₀ μ A) :=
  rfl

private lemma blockCell_le_marginal {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {γ₀ : Measure (∀ i, X i)}
    (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (n : Fin m → ℕ) (i : Fin m) :
    γ₀ (blockCell A n) ≤ μ i (A i (n i)) := by
  calc
    γ₀ (blockCell A n) ≤ γ₀ (Function.eval i ⁻¹' A i (n i)) :=
      measure_mono fun x hx ↦ (mem_blockCell_iff.mp hx) i
    _ = (γ₀.map (Function.eval i)) (A i (n i)) :=
      (Measure.map_apply (measurable_pi_apply i) (hA_meas i (n i))).symm
    _ = μ i (A i (n i)) := by rw [hγ₀.marginal_eq i]

private lemma marginal_ne_zero_of_blockCell_ne_zero {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {γ₀ : Measure (∀ i, X i)}
    (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    {n : Fin m → ℕ} (hn : γ₀ (blockCell A n) ≠ 0) (i : Fin m) :
    μ i (A i (n i)) ≠ 0 := by
  intro h0
  have hle := blockCell_le_marginal hγ₀ hA_meas n i
  rw [h0] at hle
  exact hn (nonpos_iff_eq_zero.mp hle)

private lemma isFiniteMeasure_of_isMultiCoupling {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ) :
    IsFiniteMeasure γ₀ where
  measure_univ_lt_top := by
    have h0 : γ₀ univ = (γ₀.map (Function.eval 0)) univ := by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, preimage_univ]
    rw [h0, hγ₀.marginal_eq 0]; exact measure_lt_top (μ 0) univ

private lemma blockCellPlan_blockCell {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (n n' : Fin m → ℕ) :
    blockCellPlan γ₀ μ A n (blockCell A n') = if n = n' then γ₀ (blockCell A n) else 0 := by
  have : IsFiniteMeasure γ₀ := isFiniteMeasure_of_isMultiCoupling hγ₀
  by_cases hn : γ₀ (blockCell A n) = 0
  · simp [blockCellPlan_def, hn]
  · have hμ_ne : ∀ i, μ i (A i (n i)) ≠ 0 :=
      marginal_ne_zero_of_blockCell_ne_zero hγ₀ hA_meas hn
    have hprob : ∀ i, IsProbabilityMeasure (blockConditionalMeasure (μ i) (A i (n i))) :=
      fun i ↦ isProbabilityMeasure_blockConditionalMeasure (hμ_ne i)
    have hself : blockCellPlan γ₀ μ A n (blockCell A n) = γ₀ (blockCell A n) := by
      rw [blockCellPlan_def, smul_apply, smul_eq_mul, blockCell_def, Measure.pi_pi,
        Finset.prod_eq_one fun i _ ↦ by
          rw [blockConditionalMeasure_apply (hA_meas i (n i)), ite_eq_right (hμ_ne i),
            inter_self, ENNReal.inv_mul_cancel (hμ_ne i) (measure_ne_top (μ i) (A i (n i)))],
        mul_one]
    by_cases heq : n = n'
    · subst heq; simp [hself]
    · rw [ite_eq_right heq, ← nonpos_iff_eq_zero]
      calc
        blockCellPlan γ₀ μ A n (blockCell A n') ≤ blockCellPlan γ₀ μ A n (blockCell A n)ᶜ :=
          measure_mono (pairwise_disjoint_blockCell hA_disj (Ne.symm heq)).subset_compl_right
        _ = 0 := by
          have hfin : blockCellPlan γ₀ μ A n (blockCell A n) ≠ ⊤ := by
            rw [hself]; exact measure_ne_top γ₀ _
          have huniv : blockCellPlan γ₀ μ A n univ = γ₀ (blockCell A n) := by
            simp [blockCellPlan_def]
          rw [measure_compl (measurableSet_blockCell hA_meas n) hfin, huniv, hself, tsub_self]

/-- The block approximation plan `γ_δ` preserves the measure of every product cell
`∏_i A_i^{n_i}` (eq. 436). -/
theorem blockApproxPlan_pi_cell {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂)) (n : Fin m → ℕ) :
    blockApproxPlan γ₀ μ A (blockCell A n) = γ₀ (blockCell A n) := by
  rw [blockApproxPlan_def, Measure.sum_apply _ (measurableSet_blockCell hA_meas n),
    tsum_eq_single n]
  · simp [blockCellPlan_blockCell hγ₀ hA_meas hA_disj n n]
  · intro n' hne; simp [blockCellPlan_blockCell hγ₀ hA_meas hA_disj n' n, hne]

private def splitPiAt {m : ℕ} (i₀ : Fin m) :
    (Fin m → ℕ) ≃ ℕ × ({j : Fin m // j ≠ i₀} → ℕ) where
  toFun n := (n i₀, fun j ↦ n j.1)
  invFun p i := if hi : i = i₀ then p.1 else p.2 ⟨i, hi⟩
  left_inv n := by ext i; dsimp only; split_ifs with hi <;> [subst hi; skip] <;> rfl
  right_inv p := by
    rcases p with ⟨k, f⟩
    refine Prod.ext (by simp) (funext fun j ↦ ?_)
    dsimp only
    simp [j.2]

private lemma iUnion_blockCell_splitPiAt {m : ℕ} {X : Fin m → Type*}
    {A : ∀ i, ℕ → Set (X i)} (hA_union : ∀ i, (⋃ k, A i k) = univ)
    (i₀ : Fin m) (k : ℕ) :
    (⋃ n' : {j : Fin m // j ≠ i₀} → ℕ, blockCell A ((splitPiAt i₀).symm (k, n'))) =
      Function.eval i₀ ⁻¹' A i₀ k := by
  ext x
  simp only [mem_iUnion, mem_blockCell_iff, mem_preimage, Function.eval]
  refine ⟨fun ⟨n', hn'⟩ ↦ by simpa [splitPiAt] using hn' i₀, fun hxk ↦ ?_⟩
  choose n' hn' using fun j : {j : Fin m // j ≠ i₀} ↦
    mem_iUnion.mp (hA_union j.1 ▸ mem_univ (x j.1))
  refine ⟨n', fun i ↦ ?_⟩
  simp only [splitPiAt, Equiv.coe_fn_symm_mk]
  split_ifs with hi
  · subst hi; exact hxk
  · exact hn' ⟨i, hi⟩

private lemma tsum_blockCell_slice {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {γ₀ : Measure (∀ i, X i)}
    (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ) (j : Fin m) (k : ℕ) :
    (∑' n' : {i : Fin m // i ≠ j} → ℕ, γ₀ (blockCell A ((splitPiAt j).symm (k, n')))) =
      μ j (A j k) := by
  have hdisj_k : Pairwise fun n₁ n₂ : {i : Fin m // i ≠ j} → ℕ ↦
      Disjoint (blockCell A ((splitPiAt j).symm (k, n₁)))
        (blockCell A ((splitPiAt j).symm (k, n₂))) :=
    fun _ _ hne ↦ pairwise_disjoint_blockCell hA_disj
      (fun h ↦ hne (Prod.ext_iff.mp ((splitPiAt j).symm.injective h)).2)
  rw [← measure_iUnion hdisj_k (fun n' ↦ measurableSet_blockCell hA_meas _),
    iUnion_blockCell_splitPiAt hA_union j k,
    ← Measure.map_apply (measurable_pi_apply j) (hA_meas j k), hγ₀.marginal_eq j]

/-- The block approximation plan `γ_δ` has marginals `μ` (`γ_δ ∈ Π(μ_1, …, μ_m)`, eq. 435). -/
theorem isMultiCoupling_blockApproxPlan {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ) :
    TauCeti.Measure.IsMultiCoupling (blockApproxPlan γ₀ μ A) μ := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  refine ⟨fun i₀ ↦ ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i₀) hS, blockApproxPlan_def,
    Measure.sum_apply _ ((measurable_pi_apply i₀) hS), ← (splitPiAt i₀).symm.tsum_eq,
    tsum_prod (f := fun k n' ↦
      blockCellPlan γ₀ μ A ((splitPiAt i₀).symm (k, n')) (Function.eval i₀ ⁻¹' S))]
  have hterm : ∀ (k : ℕ) (n' : {j : Fin m // j ≠ i₀} → ℕ),
      blockCellPlan γ₀ μ A ((splitPiAt i₀).symm (k, n')) (Function.eval i₀ ⁻¹' S) =
        γ₀ (blockCell A ((splitPiAt i₀).symm (k, n'))) *
          ((μ i₀ (A i₀ k))⁻¹ * μ i₀ (S ∩ A i₀ k)) := by
    intro k n'
    set n := (splitPiAt i₀).symm (k, n')
    have hni₀ : n i₀ = k := by simp [n, splitPiAt]
    by_cases hn : γ₀ (blockCell A n) = 0
    · simp [blockCellPlan_def, hn]
    · have hprob : ∀ i, IsProbabilityMeasure (blockConditionalMeasure (μ i) (A i (n i))) :=
        fun i ↦ isProbabilityMeasure_blockConditionalMeasure
          (marginal_ne_zero_of_blockCell_ne_zero hγ₀ hA_meas hn i)
      have hpre : Function.eval i₀ ⁻¹' S = univ.pi (Function.update (fun _ ↦ univ) i₀ S) := by
        ext x; simp only [mem_preimage, Function.eval, Set.mem_pi, mem_univ, true_implies]
        refine ⟨fun hx i ↦ ?_, fun h ↦ by simpa using h i₀⟩
        by_cases hi : i = i₀
        · subst hi; simp [hx]
        · simp [hi]
      have hμ_ne : μ i₀ (A i₀ k) ≠ 0 := by
        rw [← hni₀]; exact marginal_ne_zero_of_blockCell_ne_zero hγ₀ hA_meas hn i₀
      rw [blockCellPlan_def, smul_apply, smul_eq_mul, hpre, Measure.pi_pi,
        Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [hi])
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi),
        hni₀, Function.update_self, blockConditionalMeasure_apply (hA_meas i₀ k)]
      simp [hμ_ne]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  have hk_sum : ∀ k : ℕ,
      (∑' n' : {j : Fin m // j ≠ i₀} → ℕ, γ₀ (blockCell A ((splitPiAt i₀).symm (k, n')))) *
        ((μ i₀ (A i₀ k))⁻¹ * μ i₀ (S ∩ A i₀ k)) = μ i₀ (S ∩ A i₀ k) := by
    intro k
    rw [tsum_blockCell_slice hγ₀ hA_meas hA_disj hA_union i₀ k]
    by_cases hk0 : μ i₀ (A i₀ k) = 0
    · simp [hk0, measure_mono_null inter_subset_right hk0]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel hk0 (measure_ne_top (μ i₀) (A i₀ k)), one_mul]
  simp_rw [hk_sum]
  have hdisj_S : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (S ∩ A i₀ k₁) (S ∩ A i₀ k₂) :=
    fun _ _ hne ↦ (hA_disj i₀ hne).mono inter_subset_right inter_subset_right
  rw [← measure_iUnion hdisj_S (fun k ↦ hS.inter (hA_meas i₀ k)), ← inter_iUnion,
    hA_union i₀, inter_univ]

end BlockPlan

/-! ### Relative Entropy Upper Bound for the Block Approximation Plan -/

section BlockEntropy

private def blockApproxDensity {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    (A : ∀ i, ℕ → Set (X i)) (x : ∀ i, X i) : ℝ≥0∞ :=
  ∑' n : Fin m → ℕ,
    (blockCell A n).indicator (fun _ ↦ γ₀ (blockCell A n) / ∏ i, μ i (A i (n i))) x

private lemma measurable_blockApproxDensity {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k)) :
    Measurable (blockApproxDensity γ₀ μ A) :=
  Measurable.tsum fun n ↦ measurable_const.indicator (measurableSet_blockCell hA_meas n)

private lemma blockApproxDensity_eq_of_mem {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    {A : ∀ i, ℕ → Set (X i)} (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    {n : Fin m → ℕ} {x : ∀ i, X i} (hx : x ∈ blockCell A n) :
    blockApproxDensity γ₀ μ A x = γ₀ (blockCell A n) / ∏ i, μ i (A i (n i)) := by
  unfold blockApproxDensity
  rw [tsum_eq_single n]
  · exact Set.indicator_of_mem hx _
  · intro n' hne
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_blockCell hA_disj hne.symm) hx) _

private lemma blockCellPlan_apply_eq {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (n : Fin m → ℕ) {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    blockCellPlan γ₀ μ A n E =
      (γ₀ (blockCell A n) / ∏ i, μ i (A i (n i))) * (Measure.pi μ) (E ∩ blockCell A n) := by
  by_cases hn : γ₀ (blockCell A n) = 0
  · simp [blockCellPlan_def, hn]
  · have hμ_ne : ∀ i, μ i (A i (n i)) ≠ 0 :=
      marginal_ne_zero_of_blockCell_ne_zero hγ₀ hA_meas hn
    have hprob : ∀ i, IsProbabilityMeasure (blockConditionalMeasure (μ i) (A i (n i))) :=
      fun i ↦ isProbabilityMeasure_blockConditionalMeasure (hμ_ne i)
    have hmeas_eq :
        Measure.pi (fun i ↦ blockConditionalMeasure (μ i) (A i (n i))) =
          (∏ i, (μ i (A i (n i)))⁻¹) • (Measure.pi μ).restrict (blockCell A n) := by
      have h_eq := Measure.pi_eq
        (μ := fun i ↦ blockConditionalMeasure (μ i) (A i (n i)))
        (μ' := (∏ i, (μ i (A i (n i)))⁻¹) • (Measure.pi μ).restrict (blockCell A n))
      refine h_eq fun s hs ↦ ?_
      have hinter : Set.univ.pi s ∩ Set.univ.pi (fun i ↦ A i (n i)) =
          Set.univ.pi (fun i ↦ s i ∩ A i (n i)) := by
        ext x; simp only [mem_inter_iff, Set.mem_pi, mem_univ, true_implies]; exact forall_and.symm
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
        blockCell_def, hinter, Measure.pi_pi]
      have hprod :
          (∏ i, μ i (s i ∩ A i (n i))) =
            (∏ i, μ i (A i (n i))) *
              ∏ i, blockConditionalMeasure (μ i) (A i (n i)) (s i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [blockConditionalMeasure_apply (hA_meas i (n i)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hμ_ne i)),
          ← mul_assoc, ENNReal.mul_inv_cancel (hμ_ne i) (measure_ne_top (μ i) (A i (n i))),
          one_mul]
      rw [hprod, ← mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one fun i _ ↦
          ENNReal.inv_mul_cancel (hμ_ne i) (measure_ne_top (μ i) (A i (n i))), one_mul]
    rw [blockCellPlan_def, smul_apply, smul_eq_mul, hmeas_eq, smul_apply, smul_eq_mul,
      Measure.restrict_apply hE, ← mul_assoc, div_eq_mul_inv,
      ENNReal.prod_inv_distrib fun _ _ j _ _ ↦ Or.inr (measure_ne_top (μ j) (A j (n j)))]

private lemma blockApproxPlan_eq_withDensity {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k)) :
    blockApproxPlan γ₀ μ A = (Measure.pi μ).withDensity (blockApproxDensity γ₀ μ A) := by
  ext E hE
  rw [blockApproxPlan_def, Measure.sum_apply _ hE, withDensity_apply _ hE]
  simp only [blockApproxDensity]
  rw [lintegral_tsum fun n ↦
    (measurable_const.indicator (measurableSet_blockCell hA_meas n)).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [setLIntegral_indicator (measurableSet_blockCell hA_meas n), lintegral_const,
    Measure.restrict_apply_univ, Set.inter_comm, blockCellPlan_apply_eq hγ₀ hA_meas n hE]

private lemma klDiv_blockApproxPlan_eq_tsum {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ) :
    InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ) =
      ∑' n : Fin m → ℕ,
        ENNReal.ofReal
          ((∏ i, (μ i).real (A i (n i))) *
            InformationTheory.klFun
              ((γ₀ (blockCell A n)).toReal / ∏ i, (μ i).real (A i (n i)))) := by
  have : IsProbabilityMeasure (blockApproxPlan γ₀ μ A) :=
    (isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union).isProbabilityMeasure 0
  have hwd := blockApproxPlan_eq_withDensity hγ₀ hA_meas
  have hac : blockApproxPlan γ₀ μ A ≪ Measure.pi μ := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (blockApproxPlan γ₀ μ A).rnDeriv (Measure.pi μ) =ᵐ[Measure.pi μ]
      blockApproxDensity γ₀ μ A := by
    rw [hwd]; exact Measure.rnDeriv_withDensity (Measure.pi μ)
      (measurable_blockApproxDensity γ₀ μ hA_meas)
  have huniv :
      (∫⁻ x, ENNReal.ofReal
        (InformationTheory.klFun ((blockApproxDensity γ₀ μ A x).toReal)) ∂Measure.pi μ) =
      ∫⁻ x in (⋃ n : Fin m → ℕ, blockCell A n), ENNReal.ofReal
        (InformationTheory.klFun ((blockApproxDensity γ₀ μ A x).toReal)) ∂Measure.pi μ := by
    rw [iUnion_blockCell_eq_univ hA_union, Measure.restrict_univ]
  have hcongr :
      (∫⁻ a, ENNReal.ofReal
        (InformationTheory.klFun
          (((blockApproxPlan γ₀ μ A).rnDeriv (Measure.pi μ) a).toReal)) ∂Measure.pi μ) =
      ∫⁻ x, ENNReal.ofReal
        (InformationTheory.klFun ((blockApproxDensity γ₀ μ A x).toReal)) ∂Measure.pi μ :=
    lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac, hcongr, huniv,
    lintegral_iUnion (fun n ↦ measurableSet_blockCell hA_meas n)
      (pairwise_disjoint_blockCell hA_disj)]
  refine tsum_congr fun n ↦ ?_
  have hcell_congr :
      (∫⁻ x in blockCell A n, ENNReal.ofReal
        (InformationTheory.klFun ((blockApproxDensity γ₀ μ A x).toReal)) ∂Measure.pi μ) =
      ∫⁻ _ in blockCell A n, ENNReal.ofReal
        (InformationTheory.klFun
          ((γ₀ (blockCell A n)).toReal / ∏ i, (μ i).real (A i (n i)))) ∂Measure.pi μ :=
    setLIntegral_congr_fun (measurableSet_blockCell hA_meas n) fun x hx ↦ by
      rw [blockApproxDensity_eq_of_mem γ₀ μ hA_disj hx, ENNReal.toReal_div, ENNReal.toReal_prod]
      rfl
  rw [hcell_congr, lintegral_const, Measure.restrict_apply_univ, blockCell_def, Measure.pi_pi]
  have hpi_cell : (∏ i, μ i (A i (n i))) = ENNReal.ofReal (∏ i, (μ i).real (A i (n i))) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
    exact Finset.prod_congr rfl fun i _ ↦
      (ENNReal.ofReal_toReal (measure_ne_top (μ i) (A i (n i)))).symm
  rw [hpi_cell, mul_comm, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)]

private lemma term_klFun_decomp {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (i₀ : Fin m) (n : Fin m → ℕ) :
    (∏ i, (μ i).real (A i (n i))) *
        InformationTheory.klFun ((γ₀ (blockCell A n)).toReal / ∏ i, (μ i).real (A i (n i))) =
      (if (γ₀ (blockCell A n)).toReal = 0 then 0
       else (γ₀ (blockCell A n)).toReal *
         Real.log ((γ₀ (blockCell A n)).toReal / (μ i₀).real (A i₀ (n i₀)))) +
      ((∏ i, (μ i).real (A i (n i))) - (γ₀ (blockCell A n)).toReal) +
      ∑ j ∈ Finset.univ.erase i₀,
        (γ₀ (blockCell A n)).toReal * (-Real.log ((μ j).real (A j (n j)))) := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  set p : ℝ := (γ₀ (blockCell A n)).toReal
  set q : ℝ := ∏ i, (μ i).real (A i (n i))
  set q₀ : ℝ := (μ i₀).real (A i₀ (n i₀))
  have hp_le_marg : ∀ i, p ≤ (μ i).real (A i (n i)) := fun i ↦
    ENNReal.toReal_mono (measure_ne_top (μ i) (A i (n i))) (blockCell_le_marginal hγ₀ hA_meas n i)
  by_cases hp : p = 0
  · simp [hp, InformationTheory.klFun_zero]
  · have hp_pos : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hmarg_pos : ∀ i, 0 < (μ i).real (A i (n i)) := fun i ↦ lt_of_lt_of_le hp_pos (hp_le_marg i)
    have hq_pos : 0 < q := Finset.prod_pos fun i _ ↦ hmarg_pos i
    have hq_split : q = q₀ * ∏ j ∈ Finset.univ.erase i₀, (μ j).real (A j (n j)) :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ (μ i).real (A i (n i))) (Finset.mem_univ i₀)).symm
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, (μ j).real (A j (n j)) :=
      Finset.prod_pos fun j _ ↦ hmarg_pos j
    rw [ite_eq_right hp, InformationTheory.klFun_apply, mul_sub, mul_add, mul_one,
      mul_div_cancel₀ _ hq_pos.ne', ← mul_assoc, mul_div_cancel₀ _ hq_pos.ne',
      hq_split, ← div_div, Real.log_div (div_ne_zero hp_pos.ne' (hmarg_pos i₀).ne') hprod_pos.ne',
      Real.log_prod (fun j _ ↦ (hmarg_pos j).ne'), sub_eq_add_neg, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, mul_add, Finset.mul_sum]
    ring

private lemma summable_blockCell_prob {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {ν : Measure (∀ i, X i)} [IsProbabilityMeasure ν]
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ) :
    Summable (fun n : Fin m → ℕ ↦ (ν (blockCell A n)).toReal) ∧
    (∑' n : Fin m → ℕ, (ν (blockCell A n)).toReal) = 1 := by
  have henn : (∑' n : Fin m → ℕ, ν (blockCell A n)) = 1 := by
    rw [← measure_iUnion (pairwise_disjoint_blockCell hA_disj)
      (fun n ↦ measurableSet_blockCell hA_meas n), iUnion_blockCell_eq_univ hA_union, measure_univ]
  refine ⟨ENNReal.summable_toReal (by rw [henn]; exact ENNReal.one_ne_top), ?_⟩
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top ν _), henn, ENNReal.toReal_one]

private lemma summable_marginal_entropy_slice {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ) (j : Fin m)
    (hsumm : Summable fun k ↦ Real.negMulLog ((μ j).real (A j k))) :
    Summable (fun n : Fin m → ℕ ↦
      (γ₀ (blockCell A n)).toReal * (-Real.log ((μ j).real (A j (n j))))) ∧
    (∑' n : Fin m → ℕ,
      (γ₀ (blockCell A n)).toReal * (-Real.log ((μ j).real (A j (n j))))) =
      ∑' k : ℕ, Real.negMulLog ((μ j).real (A j k)) := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have hp_summ := (summable_blockCell_prob (ν := γ₀) hA_meas hA_disj hA_union).1
  let g : (Fin m → ℕ) → ℝ :=
    fun n ↦ (γ₀ (blockCell A n)).toReal * (-Real.log ((μ j).real (A j (n j))))
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n ↦ mul_nonneg ENNReal.toReal_nonneg (neg_nonneg.mpr
    (Real.log_nonpos measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq (by simp))))
  have hg_split : ∀ (k : ℕ) (n' : {i : Fin m // i ≠ j} → ℕ),
      g ((splitPiAt j).symm (k, n')) =
        (γ₀ (blockCell A ((splitPiAt j).symm (k, n')))).toReal *
          (-Real.log ((μ j).real (A j k))) := fun k n' ↦ by simp [g, splitPiAt]
  have hs_k : ∀ k : ℕ, Summable fun n' : {i : Fin m // i ≠ j} → ℕ ↦
      g ((splitPiAt j).symm (k, n')) := fun k ↦ by
    simp_rw [hg_split]
    exact (hp_summ.comp_injective
      ((splitPiAt j).symm.injective.comp fun _ _ h ↦ (Prod.mk.inj h).2)).mul_right _
  have hslice : ∀ k : ℕ,
      (∑' n' : {i : Fin m // i ≠ j} → ℕ, g ((splitPiAt j).symm (k, n'))) =
        Real.negMulLog ((μ j).real (A j k)) := by
    intro k
    simp_rw [hg_split]
    have henn_k := tsum_blockCell_slice hγ₀ hA_meas hA_disj hA_union j k
    have hp_slice_summ : Summable fun n' : {i : Fin m // i ≠ j} → ℕ ↦
        (γ₀ (blockCell A ((splitPiAt j).symm (k, n')))).toReal :=
      ENNReal.summable_toReal (by rw [henn_k]; exact measure_ne_top (μ j) (A j k))
    have hp_slice_sum :
        (∑' n' : {i : Fin m // i ≠ j} → ℕ,
          (γ₀ (blockCell A ((splitPiAt j).symm (k, n')))).toReal) = (μ j).real (A j k) := by
      rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top γ₀ _), henn_k]; rfl
    rw [hp_slice_summ.tsum_mul_right, hp_slice_sum, Real.negMulLog_def]; ring
  have henn_eq :
      (∑' n : Fin m → ℕ, ENNReal.ofReal (g n)) =
        ∑' k : ℕ, ENNReal.ofReal (Real.negMulLog ((μ j).real (A j k))) := by
    rw [← (splitPiAt j).symm.tsum_eq,
      tsum_prod (f := fun k n' ↦ ENNReal.ofReal (g ((splitPiAt j).symm (k, n'))))]
    exact tsum_congr fun k ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hg_nonneg _) (hs_k k), hslice k]
  have hlog_nonneg : ∀ k, 0 ≤ Real.negMulLog ((μ j).real (A j k)) := fun k ↦
    Real.negMulLog_nonneg measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq (by simp))
  have htop : (∑' n : Fin m → ℕ, ENNReal.ofReal (g n)) ≠ ⊤ := by
    rw [henn_eq, ← ENNReal.ofReal_tsum_of_nonneg hlog_nonneg hsumm]; exact ENNReal.ofReal_ne_top
  have hg_summ : Summable g := by
    simpa [ENNReal.toReal_ofReal (hg_nonneg _)] using ENNReal.summable_toReal htop
  refine ⟨hg_summ, ?_⟩
  have h1 := congr_arg ENNReal.toReal henn_eq
  rwa [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summ,
    ← ENNReal.ofReal_tsum_of_nonneg hlog_nonneg hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg hg_nonneg),
    ENNReal.toReal_ofReal (tsum_nonneg hlog_nonneg)] at h1

/-- Relative entropy upper bound for `blockApproxPlan` (eqs. 441--455): for any chosen
coordinate `i₀ : Fin m`,
`D_KL(γ_δ ‖ ⊗_i μ_i) ≤ ∑_{j ≠ i₀} ∑_{k ∈ ℕ} (-μ_j(A_j^k) log μ_j(A_j^k))`. -/
theorem klDiv_blockApproxPlan_le {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ)
    (i₀ : Fin m)
    (hsumm : ∀ j ∈ Finset.univ.erase i₀,
      Summable fun k ↦ Real.negMulLog ((μ j).real (A j k))) :
    InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ) ≠ ⊤ ∧
    (InformationTheory.klDiv (blockApproxPlan γ₀ μ A) (Measure.pi μ)).toReal ≤
      ∑ j ∈ Finset.univ.erase i₀, ∑' k, Real.negMulLog ((μ j).real (A j k)) := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have hp_summ := summable_blockCell_prob (ν := γ₀) hA_meas hA_disj hA_union
  have hpi_summ := summable_blockCell_prob (ν := Measure.pi μ) hA_meas hA_disj hA_union
  have hb_summ :
      Summable (fun n : Fin m → ℕ ↦
        (∏ i, (μ i).real (A i (n i))) - (γ₀ (blockCell A n)).toReal) ∧
      (∑' n : Fin m → ℕ,
        ((∏ i, (μ i).real (A i (n i))) - (γ₀ (blockCell A n)).toReal)) = 0 := by
    have hsub_eq :
        (fun n : Fin m → ℕ ↦ (∏ i, (μ i).real (A i (n i))) - (γ₀ (blockCell A n)).toReal) =
          fun n ↦ ((Measure.pi μ) (blockCell A n)).toReal - (γ₀ (blockCell A n)).toReal :=
      funext fun n ↦ by rw [blockCell_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl
    rw [hsub_eq]
    exact ⟨hpi_summ.1.sub hp_summ.1,
      by rw [hpi_summ.1.tsum_sub hp_summ.1, hpi_summ.2, hp_summ.2, sub_self]⟩
  have hc_term := fun j hj ↦
    summable_marginal_entropy_slice hγ₀ hA_meas hA_disj hA_union j (hsumm j hj)
  have hc_summ :
      Summable (fun n : Fin m → ℕ ↦
        ∑ j ∈ Finset.univ.erase i₀,
          (γ₀ (blockCell A n)).toReal * (-Real.log ((μ j).real (A j (n j))))) ∧
      (∑' n : Fin m → ℕ,
        ∑ j ∈ Finset.univ.erase i₀,
          (γ₀ (blockCell A n)).toReal * (-Real.log ((μ j).real (A j (n j))))) =
        ∑ j ∈ Finset.univ.erase i₀, ∑' k, Real.negMulLog ((μ j).real (A j k)) := by
    refine ⟨summable_sum fun j hj ↦ (hc_term j hj).1, ?_⟩
    rw [Summable.tsum_finsetSum (fun j hj ↦ (hc_term j hj).1)]
    exact Finset.sum_congr rfl fun j hj ↦ (hc_term j hj).2
  have ha_nonpos : ∀ n : Fin m → ℕ,
      (if (γ₀ (blockCell A n)).toReal = 0 then 0
       else (γ₀ (blockCell A n)).toReal *
         Real.log ((γ₀ (blockCell A n)).toReal / (μ i₀).real (A i₀ (n i₀)))) ≤ 0 := by
    intro n
    split_ifs with hp
    · exact le_rfl
    · have hp_pos : 0 < (γ₀ (blockCell A n)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      have hp_le : (γ₀ (blockCell A n)).toReal ≤ (μ i₀).real (A i₀ (n i₀)) :=
        ENNReal.toReal_mono (measure_ne_top (μ i₀) (A i₀ (n i₀)))
          (blockCell_le_marginal hγ₀ hA_meas n i₀)
      have hq₀_pos : 0 < (μ i₀).real (A i₀ (n i₀)) := lt_of_lt_of_le hp_pos hp_le
      exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le
        (Real.log_nonpos (div_nonneg hp_pos.le hq₀_pos.le) ((div_le_one hq₀_pos).mpr hp_le))
  have hf_nonneg : ∀ n : Fin m → ℕ,
      0 ≤ (∏ i, (μ i).real (A i (n i))) *
        InformationTheory.klFun
          ((γ₀ (blockCell A n)).toReal / ∏ i, (μ i).real (A i (n i))) := fun n ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
      (InformationTheory.klFun_nonneg (div_nonneg ENNReal.toReal_nonneg
        (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)))
  have hf_eq := fun n ↦ term_klFun_decomp hγ₀ hA_meas i₀ n
  have ha_summ :
      Summable (fun n : Fin m → ℕ ↦
        if (γ₀ (blockCell A n)).toReal = 0 then 0
        else (γ₀ (blockCell A n)).toReal *
          Real.log ((γ₀ (blockCell A n)).toReal / (μ i₀).real (A i₀ (n i₀)))) := by
    have hneg := Summable.of_nonneg_of_le (fun n ↦ neg_nonneg.mpr (ha_nonpos n))
      (fun n ↦ by linarith [hf_nonneg n, hf_eq n]) (hb_summ.1.add hc_summ.1)
    simpa using hneg.neg
  have hf_fun :
      (fun n : Fin m → ℕ ↦
        (∏ i, (μ i).real (A i (n i))) *
          InformationTheory.klFun
            ((γ₀ (blockCell A n)).toReal / ∏ i, (μ i).real (A i (n i)))) =
      fun n : Fin m → ℕ ↦
        ((if (γ₀ (blockCell A n)).toReal = 0 then 0
          else (γ₀ (blockCell A n)).toReal *
            Real.log ((γ₀ (blockCell A n)).toReal / (μ i₀).real (A i₀ (n i₀)))) +
          ((∏ i, (μ i).real (A i (n i))) - (γ₀ (blockCell A n)).toReal)) +
        ∑ j ∈ Finset.univ.erase i₀,
          (γ₀ (blockCell A n)).toReal * (-Real.log ((μ j).real (A j (n j)))) :=
    funext hf_eq
  have hf_summ :
      Summable (fun n : Fin m → ℕ ↦
        (∏ i, (μ i).real (A i (n i))) *
          InformationTheory.klFun
            ((γ₀ (blockCell A n)).toReal / ∏ i, (μ i).real (A i (n i)))) := by
    rw [hf_fun]; exact (ha_summ.add hb_summ.1).add hc_summ.1
  rw [klDiv_blockApproxPlan_eq_tsum hγ₀ hA_meas hA_disj hA_union,
    ← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_summ]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_ofReal (tsum_nonneg hf_nonneg), hf_fun,
    (ha_summ.add hb_summ.1).tsum_add hc_summ.1, ha_summ.tsum_add hb_summ.1,
    hb_summ.2, hc_summ.2]
  linarith [ha_summ.hasSum.nonpos ha_nonpos]

end BlockEntropy

/-! ### Diagonal-Block $W_\infty$ Coupling Between $\gamma_0$ and $\gamma_\delta$ -/

section BlockCoupling

/-- The diagonal-block coupling
`κ_δ = ∑_{n : γ₀(A_n) > 0} γ₀(A_n)⁻¹ • ((γ₀.restrict A_n).prod (γ_δ.restrict A_n))`
between `γ₀` and `blockApproxPlan γ₀ μ A` (eq. 457). -/
@[expose]
def blockApproxCoupling {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    (A : ∀ i, ℕ → Set (X i)) : Measure ((∀ i, X i) × (∀ i, X i)) :=
  Measure.sum fun n : Fin m → ℕ ↦
    if γ₀ (blockCell A n) = 0 then 0
    else (γ₀ (blockCell A n))⁻¹ •
      ((γ₀.restrict (blockCell A n)).prod
        ((blockApproxPlan γ₀ μ A).restrict (blockCell A n)))

/-- Definitional unfolding of `blockApproxCoupling`. -/
theorem blockApproxCoupling_def {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (γ₀ : Measure (∀ i, X i)) (μ : ∀ i, Measure (X i))
    (A : ∀ i, ℕ → Set (X i)) :
    blockApproxCoupling γ₀ μ A =
      Measure.sum fun n : Fin m → ℕ ↦
        if γ₀ (blockCell A n) = 0 then 0
        else (γ₀ (blockCell A n))⁻¹ •
          ((γ₀.restrict (blockCell A n)).prod
            ((blockApproxPlan γ₀ μ A).restrict (blockCell A n))) :=
  rfl

private lemma measure_eq_tsum_inter_blockCell {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : Measure (∀ i, X i))
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ) {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    (∑' n : Fin m → ℕ, ν (E ∩ blockCell A n)) = ν E := by
  have hdisj : Pairwise fun n₁ n₂ : Fin m → ℕ ↦
      Disjoint (E ∩ blockCell A n₁) (E ∩ blockCell A n₂) :=
    fun _ _ hne ↦ (pairwise_disjoint_blockCell hA_disj hne).mono
      inter_subset_right inter_subset_right
  rw [← measure_iUnion hdisj (fun n ↦ hE.inter (measurableSet_blockCell hA_meas n)),
    ← inter_iUnion, iUnion_blockCell_eq_univ hA_union, inter_univ]

/-- `blockApproxCoupling γ₀ μ A` is a coupling of `γ₀` and `blockApproxPlan γ₀ μ A`
(eq. 457). -/
theorem isCoupling_blockApproxCoupling {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ) :
    TauCeti.IsCoupling (blockApproxCoupling γ₀ μ A) γ₀ (blockApproxPlan γ₀ μ A) := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have : IsProbabilityMeasure (blockApproxPlan γ₀ μ A) :=
    (isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union).isProbabilityMeasure 0
  refine ⟨?_, ?_⟩
  · ext E hE
    rw [Measure.fst_apply hE, blockApproxCoupling_def,
      Measure.sum_apply _ (measurable_fst hE)]
    have hterm : ∀ n : Fin m → ℕ,
        (if γ₀ (blockCell A n) = 0 then (0 : Measure ((∀ i, X i) × (∀ i, X i)))
          else (γ₀ (blockCell A n))⁻¹ •
            ((γ₀.restrict (blockCell A n)).prod
              ((blockApproxPlan γ₀ μ A).restrict (blockCell A n)))) (Prod.fst ⁻¹' E) =
          γ₀ (E ∩ blockCell A n) := by
      intro n
      by_cases hn : γ₀ (blockCell A n) = 0
      · simp [hn, measure_mono_null inter_subset_right hn]
      · rw [ite_eq_right hn, smul_apply, smul_eq_mul, ← Set.prod_univ, Measure.prod_prod,
          Measure.restrict_apply hE, Measure.restrict_apply_univ,
          blockApproxPlan_pi_cell hγ₀ hA_meas hA_disj n, mul_comm, mul_assoc,
          ENNReal.mul_inv_cancel hn (measure_ne_top γ₀ _), mul_one]
    simp_rw [hterm]
    exact measure_eq_tsum_inter_blockCell γ₀ hA_meas hA_disj hA_union hE
  · ext E hE
    rw [Measure.snd_apply hE, blockApproxCoupling_def,
      Measure.sum_apply _ (measurable_snd hE)]
    have hterm : ∀ n : Fin m → ℕ,
        (if γ₀ (blockCell A n) = 0 then (0 : Measure ((∀ i, X i) × (∀ i, X i)))
          else (γ₀ (blockCell A n))⁻¹ •
            ((γ₀.restrict (blockCell A n)).prod
              ((blockApproxPlan γ₀ μ A).restrict (blockCell A n)))) (Prod.snd ⁻¹' E) =
          (blockApproxPlan γ₀ μ A) (E ∩ blockCell A n) := by
      intro n
      by_cases hn : γ₀ (blockCell A n) = 0
      · have hn' : (blockApproxPlan γ₀ μ A) (blockCell A n) = 0 := by
          rw [blockApproxPlan_pi_cell hγ₀ hA_meas hA_disj n, hn]
        simp [hn, measure_mono_null inter_subset_right hn']
      · rw [ite_eq_right hn, smul_apply, smul_eq_mul, ← Set.univ_prod, Measure.prod_prod,
          Measure.restrict_apply_univ, Measure.restrict_apply hE, ← mul_assoc,
          ENNReal.inv_mul_cancel hn (measure_ne_top γ₀ _), one_mul]
    simp_rw [hterm]
    exact measure_eq_tsum_inter_blockCell (blockApproxPlan γ₀ μ A) hA_meas hA_disj hA_union hE

/-- Under `blockApproxCoupling γ₀ μ A`, almost every pair `(x₀, x)` lies in a common block cell
and therefore satisfies `dist (x₀ i) (x i) ≤ δ` in every coordinate `i`. -/
theorem ae_forall_dist_le_of_blockApproxCoupling {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ)
    {δ : ℝ} (hA_dist : ∀ i k, ∀ x ∈ A i k, ∀ y ∈ A i k, dist x y ≤ δ) :
    ∀ᵐ p ∂blockApproxCoupling γ₀ μ A, ∀ i, dist (p.1 i) (p.2 i) ≤ δ := by
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have : IsProbabilityMeasure (blockApproxPlan γ₀ μ A) :=
    (isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union).isProbabilityMeasure 0
  let D : Set ((∀ i, X i) × (∀ i, X i)) := {p | ∀ i, dist (p.1 i) (p.2 i) ≤ δ}
  have hD_meas : MeasurableSet D := by
    have : D = ⋂ i : Fin m, {p : (∀ i, X i) × (∀ i, X i) | dist (p.1 i) (p.2 i) ≤ δ} := by
      ext p; simp [D]
    rw [this]
    refine MeasurableSet.iInter fun i ↦ measurableSet_le ?_ measurable_const
    exact continuous_dist.measurable.comp
      ((continuous_apply i).comp continuous_fst |>.prodMk
        ((continuous_apply i).comp continuous_snd) |>.measurable)
  rw [ae_iff, blockApproxCoupling_def]
  change (Measure.sum _) Dᶜ = 0
  rw [Measure.sum_apply _ hD_meas.compl]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  by_cases hn : γ₀ (blockCell A n) = 0
  · simp [hn]
  · rw [ite_eq_right hn, smul_apply, smul_eq_mul]
    have hsub : (blockCell A n) ×ˢ (blockCell A n) ⊆ D := by
      rintro ⟨x₀, x⟩ ⟨hx₀, hx⟩ i
      exact hA_dist i (n i) (x₀ i) ((mem_blockCell_iff.mp hx₀) i)
        (x i) ((mem_blockCell_iff.mp hx) i)
    have hcompl_sub : Dᶜ ⊆ ((blockCell A n) ×ˢ (blockCell A n))ᶜ := compl_subset_compl.mpr hsub
    have hzero :
        ((γ₀.restrict (blockCell A n)).prod
          ((blockApproxPlan γ₀ μ A).restrict (blockCell A n)))
          ((blockCell A n) ×ˢ (blockCell A n))ᶜ = 0 := by
      have h1 : ((blockCell A n) ×ˢ (blockCell A n))ᶜ =
          ((blockCell A n)ᶜ ×ˢ univ) ∪ (univ ×ˢ (blockCell A n)ᶜ) := by
        ext ⟨x₀, x⟩
        simp only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_univ, and_true, true_and]
      rw [h1, ← nonpos_iff_eq_zero]
      calc
        ((γ₀.restrict (blockCell A n)).prod
          ((blockApproxPlan γ₀ μ A).restrict (blockCell A n)))
            (((blockCell A n)ᶜ ×ˢ univ) ∪ (univ ×ˢ (blockCell A n)ᶜ))
          ≤ ((γ₀.restrict (blockCell A n)).prod
              ((blockApproxPlan γ₀ μ A).restrict (blockCell A n))) ((blockCell A n)ᶜ ×ˢ univ) +
            ((γ₀.restrict (blockCell A n)).prod
              ((blockApproxPlan γ₀ μ A).restrict (blockCell A n))) (univ ×ˢ (blockCell A n)ᶜ) :=
          measure_union_le _ _
        _ = 0 := by
          rw [Measure.prod_prod, Measure.prod_prod,
            Measure.restrict_apply (measurableSet_blockCell hA_meas n).compl,
            Measure.restrict_apply (measurableSet_blockCell hA_meas n).compl,
            compl_inter_self, measure_empty, zero_mul, measure_empty, mul_zero, add_zero]
    rw [measure_mono_null hcompl_sub hzero, mul_zero]

/-- Under `blockApproxCoupling γ₀ μ A`, almost every pair `(x₀, x)` satisfies `dist x₀ x ≤ δ`
in the product sup-metric (eq. 457). -/
theorem ae_dist_le_of_blockApproxCoupling {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hA_dist : ∀ i k, ∀ x ∈ A i k, ∀ y ∈ A i k, dist x y ≤ δ) :
    ∀ᵐ p ∂blockApproxCoupling γ₀ μ A, dist p.1 p.2 ≤ δ := by
  filter_upwards [ae_forall_dist_le_of_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union hA_dist]
    with p hp
  exact (dist_pi_le_iff hδ).mpr hp

/-- Any multi-marginal coupling `γ ∈ Π(μ_1, …, μ_m)` assigns zero measure to the complement of
`∏_i K_i` whenever each `μ_i` assigns zero measure to `(K_i)ᶜ`. -/
theorem measure_pi_compl_eq_zero_of_isMultiCoupling {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    {γ : Measure (∀ i, X i)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    {K : ∀ i, Set (X i)} (hK_meas : ∀ i, MeasurableSet (K i))
    (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    γ (univ.pi K)ᶜ = 0 := by
  have hsub : (univ.pi K)ᶜ ⊆ ⋃ i, Function.eval i ⁻¹' (K i)ᶜ := fun x hx ↦ by
    simpa only [mem_compl_iff, Set.mem_pi, mem_univ, true_implies, not_forall,
      mem_iUnion, mem_preimage] using hx
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i) (hK_meas i).compl, hγ.marginal_eq i]
  exact hμK i

/-- Under `blockApproxCoupling γ₀ μ A`, if each marginal `μ i` is supported on `K i`, then
almost every pair `(x₀, x)` lies in `(Set.univ.pi K) × (Set.univ.pi K)`. -/
theorem ae_mem_pi_of_blockApproxCoupling {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {γ₀ : Measure (∀ i, X i)} (hγ₀ : TauCeti.Measure.IsMultiCoupling γ₀ μ)
    {A : ∀ i, ℕ → Set (X i)} (hA_meas : ∀ i k, MeasurableSet (A i k))
    (hA_disj : ∀ i, Pairwise fun k₁ k₂ ↦ Disjoint (A i k₁) (A i k₂))
    (hA_union : ∀ i, (⋃ k, A i k) = univ)
    {K : ∀ i, Set (X i)} (hK_meas : ∀ i, MeasurableSet (K i))
    (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    ∀ᵐ p ∂blockApproxCoupling γ₀ μ A, p.1 ∈ univ.pi K ∧ p.2 ∈ univ.pi K := by
  have hcoup := isCoupling_blockApproxCoupling hγ₀ hA_meas hA_disj hA_union
  have hγ_δ := isMultiCoupling_blockApproxPlan hγ₀ hA_meas hA_disj hA_union
  have hpi_meas : MeasurableSet (univ.pi K) := MeasurableSet.univ_pi hK_meas
  have h1 : ∀ᵐ p ∂blockApproxCoupling γ₀ μ A, p.1 ∈ univ.pi K := by
    rw [ae_iff]
    have hset : {p : (∀ i, X i) × (∀ i, X i) | p.1 ∉ univ.pi K} = Prod.fst ⁻¹' (univ.pi K)ᶜ := rfl
    rw [hset, ← Measure.fst_apply hpi_meas.compl, hcoup.fst_eq]
    exact measure_pi_compl_eq_zero_of_isMultiCoupling hγ₀ hK_meas hμK
  have h2 : ∀ᵐ p ∂blockApproxCoupling γ₀ μ A, p.2 ∈ univ.pi K := by
    rw [ae_iff]
    have hset : {p : (∀ i, X i) × (∀ i, X i) | p.2 ∉ univ.pi K} = Prod.snd ⁻¹' (univ.pi K)ᶜ := rfl
    rw [hset, ← Measure.snd_apply hpi_meas.compl, hcoup.snd_eq]
    exact measure_pi_compl_eq_zero_of_isMultiCoupling hγ_δ hK_meas hμK
  exact h1.and h2

end BlockCoupling

end Papers.arxiv_2307_03023
