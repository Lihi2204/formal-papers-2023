module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.Distributions.HardCore
public import Papers.arxiv_2306_03429.CayleyTree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Two-State Hard-Core Model, Finite-Volume Weights, and Consistency Equations

This module formalizes the two-state Hard-Core (HC) model with activity parameter $\lambda > 0$
on the rooted half-tree `HalfTree`, admissible configurations and their canonical equivalence with
`SimpleGraph.IsIndepSet`, the bridge at unit boundary field to `SimpleGraph.hardCorePartition`
and `SimpleGraph.hardCorePMF`, finite-volume partition functions, and the equivalence between
the boundary-field equations and finite-volume consistency.

## Main declarations

* `Papers.arxiv_2306_03429.IsAdmissible`, `Papers.arxiv_2306_03429.IsAdmissibleOn`,
  `Papers.arxiv_2306_03429.isAdmissible_iff_isIndepSet`,
  `Papers.arxiv_2306_03429.isAdmissibleOn_iff_isIndepSet`,
  `Papers.arxiv_2306_03429.admissibleEquivIndepSet`: admissible Hard-Core configurations and
  canonical equivalence with independent sets.
* `Papers.arxiv_2306_03429.halfPartitionFn_const_one_eq_hardCorePartition`,
  `Papers.arxiv_2306_03429.halfMuWeight_const_one_eq_hardCorePMF`: exact match with
  `SimpleGraph.hardCorePartition` and `SimpleGraph.hardCorePMF` under unit boundary weights.
* `Papers.arxiv_2306_03429.occupiedCount`, `Papers.arxiv_2306_03429.extendConfig`,
  `Papers.arxiv_2306_03429.halfConfigWeight`, `Papers.arxiv_2306_03429.halfPartitionFn`,
  `Papers.arxiv_2306_03429.halfMuWeight`, `Papers.arxiv_2306_03429.IsBoundaryField`:
  finite-volume Hard-Core weights, partition functions, exact product formula
  `halfPartitionFn_eq`, and consistency equivalence `isBoundaryField_iff_consistent`.

## Source correspondence

Formalizes Section 1 (eqs. `\label{e1}`) of `arXiv:2306.03429v1`
(`HC-2-AGM.tex`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2306_03429

/-! ### Admissible Configurations and Canonical Independent-Set Bridge -/

/-- A configuration `σ : V → Bool` is admissible for the Hard-Core model on `G` if no two
adjacent vertices are both occupied (`true`). -/
def IsAdmissible {V : Type*} (G : SimpleGraph V) (σ : V → Bool) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → ¬ (σ x = true ∧ σ y = true)

/-- Unfolding characterization of `IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff {V : Type*} (G : SimpleGraph V) (σ : V → Bool) :
    IsAdmissible G σ ↔ ∀ ⦃x y : V⦄, G.Adj x y → ¬ (σ x = true ∧ σ y = true) :=
  Iff.rfl

/-- A configuration `σ : S → Bool` on a finite vertex set `S` is admissible for the Hard-Core
model on `G` if no two adjacent vertices in `S` are both occupied (`true`). -/
def IsAdmissibleOn {V : Type*} (G : SimpleGraph V) (S : Finset V) (σ : S → Bool) : Prop :=
  ∀ x y : S, G.Adj x.1 y.1 → ¬ (σ x = true ∧ σ y = true)

/-- Unfolding characterization of `IsAdmissibleOn`. -/
@[simp, grind =]
theorem isAdmissibleOn_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) (σ : S → Bool) :
    IsAdmissibleOn G S σ ↔ ∀ x y : S, G.Adj x.1 y.1 → ¬ (σ x = true ∧ σ y = true) :=
  Iff.rfl

/-- Decidability of `IsAdmissibleOn` whenever graph adjacency is decidable. -/
instance instDecidableIsAdmissibleOn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (σ : S → Bool) : Decidable (IsAdmissibleOn G S σ) :=
  inferInstanceAs (Decidable (∀ x y : S, G.Adj x.1 y.1 → ¬ (σ x = true ∧ σ y = true)))

/-- Equivalence between `IsAdmissible G σ` and `G.IsIndepSet {x | σ x = true}`. -/
theorem isAdmissible_iff_isIndepSet {V : Type*} (G : SimpleGraph V) (σ : V → Bool) :
    IsAdmissible G σ ↔ G.IsIndepSet {x | σ x = true} := by
  rw [isAdmissible_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h x hx y hy _ hadj ↦ h hadj ⟨hx, hy⟩, fun h x y hadj ⟨hx, hy⟩ ↦ ?_⟩
  exact h hx hy (G.ne_of_adj hadj) hadj

/-- Equivalence between `IsAdmissibleOn G S σ` and `IsIndepSet` on the induced subgraph
`G.induce (S : Set V)`. -/
theorem isAdmissibleOn_iff_isIndepSet {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (σ : S → Bool) :
    IsAdmissibleOn G S σ ↔ (G.induce (S : Set V)).IsIndepSet {x : S | σ x = true} := by
  rw [isAdmissibleOn_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h x hx y hy _ hadj ↦ h x y hadj ⟨hx, hy⟩, fun h x y hadj ⟨hx, hy⟩ ↦ ?_⟩
  have hadj' : (G.induce (S : Set V)).Adj x y := hadj
  exact h hx hy ((G.induce (S : Set V)).ne_of_adj hadj') hadj'

/-- The number `#σ` of occupied (`true`) vertices in a finite-volume configuration `σ`. -/
def occupiedCount {V : Type*} {S : Finset V} (σ : S → Bool) : ℕ :=
  (Finset.univ.filter fun x : S ↦ σ x = true).card

/-- Definitional expansion of `occupiedCount`. -/
theorem occupiedCount_def {V : Type*} {S : Finset V} (σ : S → Bool) :
    occupiedCount σ = (Finset.univ.filter fun x : S ↦ σ x = true).card := by
  rfl

/-- Map an admissible configuration on `halfBall k n` to the finite independent set of its
occupied vertices in the induced graph `(halfTreeGraph k).induce (halfBall k n : Set _)`. -/
def indepSetOfAdmissible {k n : ℕ}
    (σ : {σ : halfBall k n → Bool // IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ}) :
    {s : Finset (halfBall k n) //
      ((halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))).IsIndepSet
        (s : Set (halfBall k n))} :=
  ⟨Finset.univ.filter fun x ↦ σ.1 x = true, by
    have h := (isAdmissibleOn_iff_isIndepSet (halfTreeGraph k) (halfBall k n) σ.1).1 σ.2
    have heq : (↑(Finset.univ.filter fun x : halfBall k n ↦ σ.1 x = true) :
        Set (halfBall k n)) = {x : halfBall k n | σ.1 x = true} := by
      ext x
      simp
    rw [heq]
    exact h⟩

/-- Definitional expansion of `indepSetOfAdmissible`. -/
theorem indepSetOfAdmissible_def {k n : ℕ}
    (σ : {σ : halfBall k n → Bool // IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ}) :
    (indepSetOfAdmissible σ).1 = Finset.univ.filter fun x ↦ σ.1 x = true := by
  rfl

/-- Canonical equivalence between admissible configurations on `halfBall k n` and independent
sets of `(halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))`. -/
def admissibleEquivIndepSet (k n : ℕ) :
    {σ : halfBall k n → Bool // IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ} ≃
      {s : Finset (halfBall k n) //
        ((halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))).IsIndepSet
          (s : Set (halfBall k n))} where
  toFun := indepSetOfAdmissible
  invFun s :=
    ⟨fun x ↦ decide (x ∈ s.1), by
      rw [isAdmissibleOn_iff_isIndepSet]
      have heq : {x : halfBall k n | decide (x ∈ s.1) = true} = (s.1 : Set (halfBall k n)) := by
        ext x
        simp
      rw [heq]
      exact s.2⟩
  left_inv σ := by
    ext x
    simp [indepSetOfAdmissible_def]
  right_inv s := by
    ext x
    simp [indepSetOfAdmissible_def]

/-- Evaluation of `admissibleEquivIndepSet`. -/
@[simp, grind =]
theorem admissibleEquivIndepSet_apply (k n : ℕ)
    (σ : {σ : halfBall k n → Bool // IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ}) :
    admissibleEquivIndepSet k n σ = indepSetOfAdmissible σ := by
  rfl

/-- The cardinality of `indepSetOfAdmissible σ` equals `occupiedCount σ.1`. -/
@[simp]
theorem card_indepSetOfAdmissible {k n : ℕ}
    (σ : {σ : halfBall k n → Bool // IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ}) :
    (indepSetOfAdmissible σ).1.card = occupiedCount σ.1 := by
  rfl

/-! ### Configuration Extensions, Finite-Volume Weights, and Boundary Fields -/

/-- Concatenation `σ ∨ ω` of a configuration `σ` on `V_n` and a boundary configuration `ω` on
`W_{n+1}` into a configuration on `V_{n+1}`. -/
def extendConfig {k n : ℕ} (σ : halfBall k n → Bool) (ω : halfSphere k (n + 1) → Bool) :
    halfBall k (n + 1) → Bool :=
  fun x ↦
    if hx : x.1 ∈ halfBall k n then σ ⟨x.1, hx⟩
    else ω ⟨x.1, by
      have hx' : x.1 ∈ halfBall k n ∪ halfSphere k (n + 1) := x.2
      exact (Finset.mem_union.1 hx').resolve_left hx⟩

/-- Definitional expansion of `extendConfig`. -/
theorem extendConfig_def {k n : ℕ} (σ : halfBall k n → Bool) (ω : halfSphere k (n + 1) → Bool)
    (x : halfBall k (n + 1)) :
    extendConfig σ ω x =
      if hx : x.1 ∈ halfBall k n then σ ⟨x.1, hx⟩
      else ω ⟨x.1, by
        have hx' : x.1 ∈ halfBall k n ∪ halfSphere k (n + 1) := x.2
        exact (Finset.mem_union.1 hx').resolve_left hx⟩ := by
  rfl

/-- Evaluating `extendConfig σ ω` at a vertex in `halfBall k n` recovers `σ`. -/
@[simp, grind =]
theorem extendConfig_of_mem_halfBall {k n : ℕ} (σ : halfBall k n → Bool)
    (ω : halfSphere k (n + 1) → Bool) {x : HalfTree k} (hx : x ∈ halfBall k n) :
    extendConfig σ ω ⟨x, halfBall_subset_succ k n hx⟩ = σ ⟨x, hx⟩ := by
  simp [extendConfig_def, hx]

/-- Evaluating `extendConfig σ ω` at a vertex in `halfSphere k (n + 1)` recovers `ω`. -/
@[simp, grind =]
theorem extendConfig_of_mem_halfSphere {k n : ℕ} (σ : halfBall k n → Bool)
    (ω : halfSphere k (n + 1) → Bool) {x : HalfTree k} (hx : x ∈ halfSphere k (n + 1)) :
    extendConfig σ ω ⟨x, halfSphere_subset_halfBall k (n + 1) hx⟩ = ω ⟨x, hx⟩ := by
  have hnot : x ∉ halfBall k n :=
    Finset.disjoint_right.1 (disjoint_halfBall_halfSphere k n) hx
  simp [extendConfig_def, hnot]

/-- Equivalence splitting configurations on `V_{n+1}` into pairs of configurations on `V_n`
and `W_{n+1}`. -/
def extendConfigEquiv (k n : ℕ) :
    (halfBall k n → Bool) × (halfSphere k (n + 1) → Bool) ≃ (halfBall k (n + 1) → Bool) where
  toFun p := extendConfig p.1 p.2
  invFun τ :=
    (fun x ↦ τ ⟨x.1, halfBall_subset_succ k n x.2⟩,
      fun y ↦ τ ⟨y.1, halfSphere_subset_halfBall k (n + 1) y.2⟩)
  left_inv p := by
    ext x <;> simp
  right_inv τ := by
    ext x
    by_cases hx : x.1 ∈ halfBall k n
    · simp [extendConfig_def, hx]
    · simp [extendConfig_def, hx]

/-- Evaluation of `extendConfigEquiv`. -/
@[simp, grind =]
theorem extendConfigEquiv_apply {k n : ℕ}
    (p : (halfBall k n → Bool) × (halfSphere k (n + 1) → Bool)) :
    extendConfigEquiv k n p = extendConfig p.1 p.2 := by
  rfl

/-- Adding a child index `i : Fin k` to a vertex in `halfSphere k n` lands in
`halfSphere k (n + 1)`. -/
lemma mem_halfSphere_cons {k n : ℕ} {x : HalfTree k}
    (hx : x ∈ halfSphere k n) (i : Fin k) :
    i :: x ∈ halfSphere k (n + 1) := by
  rw [mem_halfSphere] at hx ⊢
  simp [hx]

/-- Characterization of admissibility for an extended configuration `extendConfig σ ω` on
`V_{n+1}`: `σ` must be admissible on `V_n`, and no child of an occupied vertex in `W_n` may be
occupied in `ω`. -/
theorem isAdmissibleOn_extendConfig {k n : ℕ} (σ : halfBall k n → Bool)
    (ω : halfSphere k (n + 1) → Bool) :
    IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ ω) ↔
      IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ ∧
        ∀ (x : halfSphere k n), σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
          ∀ i : Fin k, ω ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ = false := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x y hxy
      simpa using h ⟨x.1, halfBall_subset_succ k n x.2⟩ ⟨y.1, halfBall_subset_succ k n y.2⟩ hxy
    · intro x hσx i
      have hadj : (halfTreeGraph k).Adj x.1 (i :: x.1) := Or.inl ⟨i, rfl⟩
      have hnot := h ⟨x.1, halfBall_subset_succ k n (halfSphere_subset_halfBall k n x.2)⟩
        ⟨i :: x.1, halfSphere_subset_halfBall k (n + 1) (mem_halfSphere_cons x.2 i)⟩ hadj
      rw [extendConfig_of_mem_halfBall _ _ (halfSphere_subset_halfBall k n x.2),
        extendConfig_of_mem_halfSphere _ _ (mem_halfSphere_cons x.2 i), hσx] at hnot
      simpa using hnot
  · rintro ⟨hσ, hbd⟩ u v huv
    by_cases hu : u.1 ∈ halfBall k n <;> by_cases hv : v.1 ∈ halfBall k n
    · have hu' : u = ⟨u.1, halfBall_subset_succ k n hu⟩ := rfl
      have hv' : v = ⟨v.1, halfBall_subset_succ k n hv⟩ := rfl
      rw [hu', hv', extendConfig_of_mem_halfBall, extendConfig_of_mem_halfBall]
      exact hσ ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv
    · have hv_sph : v.1 ∈ halfSphere k (n + 1) :=
        (Finset.mem_union.1 (v.2 : v.1 ∈ halfBall k n ∪ halfSphere k (n + 1))).resolve_left hv
      have hulen : u.1.length ≤ n := (mem_halfBall k n u.1).1 hu
      have hvlen : v.1.length = n + 1 := (mem_halfSphere k (n + 1) v.1).1 hv_sph
      rcases huv with ⟨i, hvu⟩ | ⟨i, huv'⟩
      · have hu_sph : u.1 ∈ halfSphere k n := by
          rw [mem_halfSphere]; have := congrArg List.length hvu; simp at this; omega
        rintro ⟨h1, h2⟩
        have h1' : σ ⟨u.1, hu⟩ = true := by simpa [extendConfig_def, hu] using h1
        have h2' : ω ⟨i :: u.1, mem_halfSphere_cons hu_sph i⟩ = true := by
          have : ω ⟨v.1, hv_sph⟩ = true := by simpa [extendConfig_def, hv] using h2
          simpa [hvu] using this
        have hfalse := hbd ⟨u.1, hu_sph⟩ h1' i
        simp [hfalse] at h2'
      · have := congrArg List.length huv'; simp at this; omega
    · have hu_sph : u.1 ∈ halfSphere k (n + 1) :=
        (Finset.mem_union.1 (u.2 : u.1 ∈ halfBall k n ∪ halfSphere k (n + 1))).resolve_left hu
      have hvlen : v.1.length ≤ n := (mem_halfBall k n v.1).1 hv
      have hulen : u.1.length = n + 1 := (mem_halfSphere k (n + 1) u.1).1 hu_sph
      rcases huv with ⟨i, hvu⟩ | ⟨i, huv'⟩
      · have := congrArg List.length hvu; simp at this; omega
      · have hv_sph : v.1 ∈ halfSphere k n := by
          rw [mem_halfSphere]; have := congrArg List.length huv'; simp at this; omega
        rintro ⟨h1, h2⟩
        have h2' : σ ⟨v.1, hv⟩ = true := by simpa [extendConfig_def, hv] using h2
        have h1' : ω ⟨i :: v.1, mem_halfSphere_cons hv_sph i⟩ = true := by
          have : ω ⟨u.1, hu_sph⟩ = true := by simpa [extendConfig_def, hu] using h1
          simpa [huv'] using this
        have hfalse := hbd ⟨v.1, hv_sph⟩ h2' i
        simp [hfalse] at h1'
    · have hu_sph : u.1 ∈ halfSphere k (n + 1) :=
        (Finset.mem_union.1 (u.2 : u.1 ∈ halfBall k n ∪ halfSphere k (n + 1))).resolve_left hu
      have hv_sph : v.1 ∈ halfSphere k (n + 1) :=
        (Finset.mem_union.1 (v.2 : v.1 ∈ halfBall k n ∪ halfSphere k (n + 1))).resolve_left hv
      have hulen : u.1.length = n + 1 := (mem_halfSphere k (n + 1) u.1).1 hu_sph
      have hvlen : v.1.length = n + 1 := (mem_halfSphere k (n + 1) v.1).1 hv_sph
      rcases huv with ⟨i, hvu⟩ | ⟨i, huv'⟩
      · have := congrArg List.length hvu; simp at this; omega
      · have := congrArg List.length huv'; simp at this; omega

/-- Occupied vertex count is additive under `extendConfig`. -/
theorem occupiedCount_extendConfig {k n : ℕ} (σ : halfBall k n → Bool)
    (ω : halfSphere k (n + 1) → Bool) :
    occupiedCount (extendConfig σ ω) = occupiedCount σ + occupiedCount ω := by
  classical
  simp only [occupiedCount_def, Finset.card_filter]
  let f : HalfTree k → ℕ := fun x ↦
    if hx : x ∈ halfBall k (n + 1) then if extendConfig σ ω ⟨x, hx⟩ then 1 else 0 else 0
  have hL : (∑ x : halfBall k (n + 1), if extendConfig σ ω x = true then 1 else 0) =
      ∑ x ∈ halfBall k (n + 1), f x := by
    rw [← Finset.sum_attach (halfBall k (n + 1)) f]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [f, x.2, ↓reduceDIte]
  have hB : (∑ x : halfBall k n, if σ x = true then 1 else 0) = ∑ x ∈ halfBall k n, f x := by
    rw [← Finset.sum_attach (halfBall k n) f]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [f, halfBall_subset_succ k n x.2, ↓reduceDIte]
      rw [extendConfig_of_mem_halfBall]
  have hS : (∑ x : halfSphere k (n + 1), if ω x = true then 1 else 0) =
      ∑ x ∈ halfSphere k (n + 1), f x := by
    rw [← Finset.sum_attach (halfSphere k (n + 1)) f]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [f, halfSphere_subset_halfBall k (n + 1) x.2, ↓reduceDIte]
      rw [extendConfig_of_mem_halfSphere]
  rw [hL, hB, hS, halfBall_succ, Finset.sum_union (disjoint_halfBall_halfSphere k n)]

/-- Product representation of `lam ^ occupiedCount σ`. -/
lemma pow_occupiedCount_eq_prod {V : Type*} {S : Finset V} (lam : ℝ) (σ : S → Bool) :
    lam ^ occupiedCount σ = ∏ x : S, if σ x then lam else 1 := by
  rw [occupiedCount_def]
  have h : ∏ x : S, (if σ x = true then lam else 1) =
      ∏ x ∈ Finset.univ.filter (fun x : S ↦ σ x = true), lam := by
    rw [Finset.prod_filter]
  simpa using h.symm

/-- Finite-volume unnormalized Hard-Core weight on `halfBall k n` with activity `lam` and
boundary field `z`. -/
def halfConfigWeight (k n : ℕ) (lam : ℝ) (z : HalfTree k → ℝ)
    (σ : halfBall k n → Bool) : ℝ :=
  if IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ then
    lam ^ occupiedCount σ *
      ∏ x : halfSphere k n,
        if σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ then z x.1 else 1
  else 0

/-- Definitional expansion of `halfConfigWeight`. -/
theorem halfConfigWeight_def (k n : ℕ) (lam : ℝ) (z : HalfTree k → ℝ)
    (σ : halfBall k n → Bool) :
    halfConfigWeight k n lam z σ =
      if IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ then
        lam ^ occupiedCount σ *
          ∏ x : halfSphere k n,
            if σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ then z x.1 else 1
      else 0 := by
  rfl

/-- Unnormalized finite-volume Hard-Core weights are nonnegative for `0 ≤ lam` and `0 ≤ z`. -/
theorem halfConfigWeight_nonneg {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 ≤ lam) (hz : ∀ x, 0 ≤ z x) (σ : halfBall k n → Bool) :
    0 ≤ halfConfigWeight k n lam z σ := by
  rw [halfConfigWeight_def]
  split_ifs
  · refine mul_nonneg (pow_nonneg hlam _) (Finset.prod_nonneg fun x _ ↦ ?_)
    split_ifs
    · exact hz x.1
    · exact zero_le_one
  · exact le_rfl

/-- Finite-volume Hard-Core partition function `Z_n` on `halfBall k n`. -/
def halfPartitionFn (k n : ℕ) (lam : ℝ) (z : HalfTree k → ℝ) : ℝ :=
  ∑ σ : halfBall k n → Bool, halfConfigWeight k n lam z σ

/-- Definitional expansion of `halfPartitionFn`. -/
theorem halfPartitionFn_def (k n : ℕ) (lam : ℝ) (z : HalfTree k → ℝ) :
    halfPartitionFn k n lam z = ∑ σ : halfBall k n → Bool, halfConfigWeight k n lam z σ := by
  rfl

/-- Finite-volume Hard-Core probability weight `μ^(n)(σ)` on `halfBall k n`. -/
noncomputable def halfMuWeight (k n : ℕ) (lam : ℝ) (z : HalfTree k → ℝ)
    (σ : halfBall k n → Bool) : ℝ :=
  halfConfigWeight k n lam z σ / halfPartitionFn k n lam z

/-- Definitional expansion of `halfMuWeight`. -/
theorem halfMuWeight_def (k n : ℕ) (lam : ℝ) (z : HalfTree k → ℝ)
    (σ : halfBall k n → Bool) :
    halfMuWeight k n lam z σ = halfConfigWeight k n lam z σ / halfPartitionFn k n lam z := by
  rfl

/-- At unit boundary field `z ≡ 1`, `halfPartitionFn` coincides with `SimpleGraph.hardCorePartition`
on the induced finite subgraph `(halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))`. -/
theorem halfPartitionFn_const_one_eq_hardCorePartition (k n : ℕ) (a : NNReal) :
    halfPartitionFn k n (a : ℝ) (fun _ ↦ 1) =
      (((halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))).hardCorePartition a : ℝ) := by
  classical
  rw [halfPartitionFn_def, SimpleGraph.hardCorePartition_def, NNReal.coe_sum]
  have hwt : ∀ σ : halfBall k n → Bool,
      halfConfigWeight k n (a : ℝ) (fun _ ↦ 1) σ =
        if IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ then
          (a : ℝ) ^ occupiedCount σ
        else 0 := by
    intro σ
    rw [halfConfigWeight_def]
    split_ifs <;> simp
  simp_rw [hwt]
  rw [← Finset.sum_filter]
  have hsub : (∑ σ ∈ Finset.univ.filter (IsAdmissibleOn (halfTreeGraph k) (halfBall k n)),
        (a : ℝ) ^ occupiedCount σ) =
      ∑ σ : {σ : halfBall k n → Bool // IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ},
        (a : ℝ) ^ occupiedCount σ.1 := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter _)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun _ ↦ rfl
  rw [hsub]
  have heq : (∑ σ : {σ : halfBall k n → Bool //
          IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ},
        (a : ℝ) ^ occupiedCount σ.1) =
      ∑ I : {s : Finset (halfBall k n) //
          ((halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))).IsIndepSet
            (s : Set (halfBall k n))},
        ((a ^ I.val.card : NNReal) : ℝ) := by
    refine Fintype.sum_equiv (admissibleEquivIndepSet k n) _ _ fun σ ↦ ?_
    simp [NNReal.coe_pow]
  convert heq

/-- At unit boundary field `z ≡ 1`, `halfMuWeight` coincides with `SimpleGraph.hardCorePMF` on the
induced finite subgraph `(halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))`. -/
theorem halfMuWeight_const_one_eq_hardCorePMF (k n : ℕ) (a : NNReal)
    (σ : {σ : halfBall k n → Bool // IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ}) :
    ENNReal.ofReal (halfMuWeight k n (a : ℝ) (fun _ ↦ 1) σ.1) =
      ((halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))).hardCorePMF a
        (admissibleEquivIndepSet k n σ) := by
  let Gn := (halfTreeGraph k).induce (halfBall k n : Set (HalfTree k))
  rw [halfMuWeight_def, halfConfigWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd σ.2 h]
  have hbd : (∏ x : halfSphere k n,
      if σ.1 ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ then (1 : ℝ) else 1) = 1 := by
    simp
  rw [hbd, mul_one, halfPartitionFn_const_one_eq_hardCorePartition]
  have hpow : (a : ℝ) ^ occupiedCount σ.1 =
      (((a ^ (admissibleEquivIndepSet k n σ).1.card : NNReal) : ℝ)) := by
    simp [NNReal.coe_pow]
  rw [hpow, ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_div (Gn.hardCorePartition_pos a).ne', SimpleGraph.hardCorePMF_apply,
    ENNReal.coe_pow]

/-- A positive boundary field `z : HalfTree k → ℝ` satisfies the Hard-Core consistency equation
`z_x = ∏_{y ∈ S(x)} (1 + λ z_y)⁻¹`. -/
def IsBoundaryField (k : ℕ) (lam : ℝ) (z : HalfTree k → ℝ) : Prop :=
  (∀ x : HalfTree k, 0 < z x) ∧
    ∀ x : HalfTree k, z x = ∏ y ∈ halfSucc x, (1 + lam * z y)⁻¹

/-- Unfolding characterization of `IsBoundaryField`. -/
@[simp, grind =]
theorem isBoundaryField_iff (k : ℕ) (lam : ℝ) (z : HalfTree k → ℝ) :
    IsBoundaryField k lam z ↔
      (∀ x : HalfTree k, 0 < z x) ∧
        ∀ x : HalfTree k, z x = ∏ y ∈ halfSucc x, (1 + lam * z y)⁻¹ :=
  Iff.rfl

private def halfSphereSuccEquiv (k n : ℕ) :
    (halfSphere k n × Fin k) ≃ halfSphere k (n + 1) where
  toFun p := ⟨p.2 :: p.1.1, mem_halfSphere_cons p.1.2 p.2⟩
  invFun y :=
    match h : y.1 with
    | [] => absurd (by simp [h] : y.1.length = 0) (by
        have hy := (mem_halfSphere k (n + 1) y.1).1 y.2
        omega)
    | i :: t =>
      (⟨t, (mem_halfSphere k n t).2 (by
        have hy := (mem_halfSphere k (n + 1) y.1).1 y.2
        simp only [h, List.length_cons, Nat.add_right_cancel_iff] at hy
        exact hy)⟩, i)
  left_inv p := by rcases p with ⟨⟨x, hx⟩, i⟩; rfl
  right_inv y := by
    rcases y with ⟨l, hl⟩
    cases l with
    | nil =>
      have hy := (mem_halfSphere k (n + 1) []).1 hl
      simp at hy
    | cons i t => rfl

/-- Equivalence identifying configurations on `halfSphere k (n + 1)` with child-indexed
configurations over `halfSphere k n`. -/
def sphereConfigEquiv (k n : ℕ) :
    (∀ _ : halfSphere k n, Fin k → Bool) ≃ (halfSphere k (n + 1) → Bool) :=
  (Equiv.curry (halfSphere k n) (Fin k) Bool).symm.trans
    (Equiv.arrowCongr (halfSphereSuccEquiv k n) (Equiv.refl Bool))

/-- Evaluation of `sphereConfigEquiv` at a child `i :: x.1`. -/
@[simp, grind =]
lemma sphereConfigEquiv_apply {k n : ℕ}
    (f : ∀ _ : halfSphere k n, Fin k → Bool) (x : halfSphere k n) (i : Fin k) :
    sphereConfigEquiv k n f ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ = f x i := by
  change (Equiv.curry (halfSphere k n) (Fin k) Bool).symm f
    ((halfSphereSuccEquiv k n).symm (halfSphereSuccEquiv k n (x, i))) = f x i
  rw [(halfSphereSuccEquiv k n).symm_apply_apply]
  rfl

/-- Product over `halfSphere k (n + 1)` factored by parent in `halfSphere k n` and child
index `i : Fin k`. -/
lemma prod_halfSphere_succ {k n : ℕ} (g : halfSphere k (n + 1) → ℝ) :
    ∏ y : halfSphere k (n + 1), g y =
      ∏ x : halfSphere k n, ∏ i : Fin k, g ⟨i :: x.1, mem_halfSphere_cons x.2 i⟩ := by
  rw [← (halfSphereSuccEquiv k n).prod_comp]
  exact Fintype.prod_prod_type _

/-- Product over `halfSucc x` written as a product over `Fin k`. -/
lemma prod_halfSucc_eq_fin {k : ℕ} (x : HalfTree k) (f : HalfTree k → ℝ) :
    ∏ y ∈ halfSucc x, f y = ∏ i : Fin k, f (i :: x) := by
  rw [halfSucc_def, Finset.prod_image (fun _ _ _ _ h ↦ (List.cons.inj h).1)]

/-- One-step extension sum for unnormalized Hard-Core weights under a boundary field satisfying
the consistency equation. -/
theorem sum_halfConfigWeight_extendConfig {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hz : IsBoundaryField k lam z) (σ : halfBall k n → Bool) :
    ∑ ω : halfSphere k (n + 1) → Bool,
        halfConfigWeight k (n + 1) lam z (extendConfig σ ω) =
      halfConfigWeight k n lam z σ * ∏ x ∈ halfSphere k n, (z x)⁻¹ := by
  by_cases hσ : IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ
  · rw [← (sphereConfigEquiv k n).sum_comp]
    have hterm : ∀ f : ∀ _ : halfSphere k n, Fin k → Bool,
        halfConfigWeight k (n + 1) lam z (extendConfig σ (sphereConfigEquiv k n f)) =
          lam ^ occupiedCount σ *
            ∏ x : halfSphere k n,
              if (σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
                  ∀ i : Fin k, f x i = false) then
                ∏ i : Fin k, if f x i then lam * z (i :: x.1) else 1
              else 0 := by
      intro f
      simp only [halfConfigWeight_def, isAdmissibleOn_extendConfig, sphereConfigEquiv_apply]
      by_cases hcond : ∀ x : halfSphere k n,
          σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true → ∀ i : Fin k, f x i = false
      · simp only [eq_true hσ, eq_true hcond, true_and, ↓reduceIte, occupiedCount_extendConfig,
          pow_add, pow_occupiedCount_eq_prod, mul_assoc]
        congr 1
        have htail : (∏ x : halfSphere k (n + 1),
            if extendConfig σ (sphereConfigEquiv k n f)
                ⟨x.1, halfSphere_subset_halfBall k (n + 1) x.2⟩ then
              z x.1
            else 1) = ∏ x : halfSphere k (n + 1),
            if sphereConfigEquiv k n f x then z x.1 else 1 := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          rw [extendConfig_of_mem_halfSphere]
        rw [htail, prod_halfSphere_succ, prod_halfSphere_succ, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        simp only [eq_true (hcond x), ↓reduceIte, sphereConfigEquiv_apply,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases f x i <;> simp
      · have hnot : ¬ (IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ ∧
            ∀ x : halfSphere k n,
              σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
                ∀ i : Fin k, f x i = false) := fun h ↦ hcond h.2
        simp only [hnot, ↓reduceIte]
        push Not at hcond
        rcases hcond with ⟨x₀, hσx₀, i₀, hfi₀⟩
        have hzero : (∏ x : halfSphere k n,
            if (σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
                ∀ i : Fin k, f x i = false) then
              ∏ i : Fin k, if f x i then lam * z (i :: x.1) else 1
            else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
          have hnotx : ¬ (σ ⟨x₀.1, halfSphere_subset_halfBall k n x₀.2⟩ = true →
              ∀ i : Fin k, f x₀ i = false) := fun h ↦ hfi₀ (h hσx₀ i₀)
          simp only [hnotx, ↓reduceIte]
        rw [hzero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (x : halfSphere k n) (g : Fin k → Bool) ↦
      if (σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true → ∀ i : Fin k, g i = false) then
        ∏ i : Fin k, if g i then lam * z (i :: x.1) else 1
      else 0)]
    have hinner : ∀ x : halfSphere k n,
        (∑ g : Fin k → Bool,
          if (σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
              ∀ i : Fin k, g i = false) then
            ∏ i : Fin k, if g i then lam * z (i :: x.1) else 1
          else 0) =
          (if σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ then z x.1 else 1) * (z x.1)⁻¹ := by
      intro x
      cases hσx : σ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩
      · simp only [Bool.false_eq_true, false_implies, ↓reduceIte, one_mul]
        rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) ↦
          if b = true then lam * z (i :: x.1) else 1)]
        have hsum : ∀ i : Fin k,
            (∑ b : Bool, if b then lam * z (i :: x.1) else 1) = 1 + lam * z (i :: x.1) := by
          intro i
          simp [add_comm]
        simp_rw [hsum]
        have hzx := hz.2 x.1
        rw [prod_halfSucc_eq_fin, Finset.prod_inv_distrib] at hzx
        rw [hzx, inv_inv]
      · simp only [true_implies, ↓reduceIte]
        have huniq : (∑ g : Fin k → Bool,
            if ∀ i : Fin k, g i = false then
              ∏ i : Fin k, if g i then lam * z (i :: x.1) else 1
            else 0) = 1 := by
          rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
          · simp
          · intro g _ hne
            have hnot : ¬ (∀ i : Fin k, g i = false) := fun hall ↦ hne (funext hall)
            simp only [hnot, ↓reduceIte]
          · intro h
            exact (h (Finset.mem_univ _)).elim
        rw [huniq, mul_inv_cancel₀ (hz.1 x.1).ne']
    simp_rw [hinner, Finset.prod_mul_distrib, halfConfigWeight_def]
    simp only [hσ, ↓reduceIte, mul_assoc]
    congr 2
    rw [Finset.prod_coe_sort (halfSphere k n) (fun y ↦ (z y)⁻¹)]
  · simp only [halfConfigWeight_def, hσ, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    have hnot : ¬ IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ ω) :=
      fun hadm ↦ hσ ((isAdmissibleOn_extendConfig σ ω).1 hadm).1
    simp only [hnot, ↓reduceIte]

/-- Base partition function on the root ball `V_0 = {[]}`. -/
theorem halfPartitionFn_zero (k : ℕ) (lam : ℝ) (z : HalfTree k → ℝ) :
    halfPartitionFn k 0 lam z = 1 + lam * z [] := by
  let e : Bool ≃ (halfBall k 0 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun σ ↦ σ ⟨[], by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ ↦ by
        ext ⟨x, hx⟩
        have hx' : x = [] := by simpa using hx
        subst hx'
        rfl }
  rw [halfPartitionFn_def, ← e.sum_comp, Fintype.sum_bool]
  have hadm : ∀ b : Bool, IsAdmissibleOn (halfTreeGraph k) (halfBall k 0) (e b) := by
    intro b x y hxy
    have hx : x.1 = [] := by simpa using x.2
    have hy : y.1 = [] := by simpa using y.2
    rw [hx, hy] at hxy
    exact False.elim ((halfTreeGraph k).loopless.irrefl [] hxy)
  have htrue : halfConfigWeight k 0 lam z (e true) = lam * z [] := by
    simp only [halfConfigWeight_def, hadm true, ↓reduceIte]
    have hocc : occupiedCount (e true) = 1 := by
      have hfilt : (Finset.univ.filter fun x : halfBall k 0 ↦ e true x = true) = Finset.univ :=
        Finset.filter_eq_self.2 fun _ _ ↦ rfl
      rw [occupiedCount_def, hfilt, Finset.card_univ, Fintype.card_coe, halfBall_zero,
        Finset.card_singleton]
    have hprod : (∏ x : halfSphere k 0,
        if e true ⟨x.1, halfSphere_subset_halfBall k 0 x.2⟩ then z x.1 else 1) = z [] := by
      have hpeq : (∏ x : halfSphere k 0,
          if e true ⟨x.1, halfSphere_subset_halfBall k 0 x.2⟩ then z x.1 else 1) =
          ∏ x : halfSphere k 0, z x.1 := Finset.prod_congr rfl fun x _ ↦ rfl
      rw [hpeq, Finset.prod_coe_sort (halfSphere k 0) z, halfSphere_zero, Finset.prod_singleton]
    rw [hocc, pow_one, hprod]
  have hfalse : halfConfigWeight k 0 lam z (e false) = 1 := by
    simp only [halfConfigWeight_def, hadm false, ↓reduceIte]
    have hocc : occupiedCount (e false) = 0 := by
      simp [occupiedCount_def, e]
    rw [hocc, pow_zero, one_mul]
    simp [e]
  rw [htrue, hfalse, add_comm]

/-- One-step recursion for the finite-volume partition function `Z_{n+1}` under a boundary field. -/
theorem halfPartitionFn_succ {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hz : IsBoundaryField k lam z) :
    halfPartitionFn k (n + 1) lam z =
      halfPartitionFn k n lam z * ∏ x ∈ halfSphere k n, (z x)⁻¹ := by
  rw [halfPartitionFn_def, ← (extendConfigEquiv k n).sum_comp, Fintype.sum_prod_type]
  simp_rw [extendConfigEquiv_apply, sum_halfConfigWeight_extendConfig hz, ← Finset.sum_mul,
    halfPartitionFn_def]

/-- Exact closed-form product formula for the finite-volume Hard-Core partition function
`Z_{n+1} = (1 + λ z_{[]}) ∏_{x ∈ V_n} z_x⁻¹`. -/
theorem halfPartitionFn_eq {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hz : IsBoundaryField k lam z) :
    halfPartitionFn k (n + 1) lam z =
      (1 + lam * z []) * ∏ x ∈ halfBall k n, (z x)⁻¹ := by
  induction n with
  | zero =>
    rw [halfPartitionFn_succ hz, halfPartitionFn_zero]
    simp
  | succ n ih =>
    rw [halfPartitionFn_succ hz, ih, mul_assoc, ← Finset.prod_union
      (disjoint_halfBall_halfSphere k n), ← halfBall_succ]

/-- The all-vacant configuration contributes `1` to `halfPartitionFn`, giving `1 ≤ Z_n` whenever
`0 ≤ lam` and `0 ≤ z`. -/
theorem one_le_halfPartitionFn {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 ≤ lam) (hz : ∀ x : HalfTree k, 0 ≤ z x) :
    1 ≤ halfPartitionFn k n lam z := by
  let σ₀ : halfBall k n → Bool := fun _ ↦ false
  have hadm0 : IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ₀ :=
    fun _ _ _ h ↦ by simp [σ₀] at h
  have hw0 : halfConfigWeight k n lam z σ₀ = 1 := by
    rw [halfConfigWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hadm0 h]
    have hocc0 : occupiedCount σ₀ = 0 := by simp [occupiedCount_def, σ₀]
    rw [hocc0, pow_zero, one_mul]
    simp [σ₀]
  rw [← hw0, halfPartitionFn_def]
  exact Finset.single_le_sum (fun σ _ ↦ halfConfigWeight_nonneg hlam hz σ) (Finset.mem_univ σ₀)

/-- Positivity of the finite-volume Hard-Core partition function for `0 ≤ lam` and `0 ≤ z`. -/
theorem halfPartitionFn_pos_of_nonneg {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 ≤ lam) (hz : ∀ x : HalfTree k, 0 ≤ z x) :
    0 < halfPartitionFn k n lam z :=
  lt_of_lt_of_le zero_lt_one (one_le_halfPartitionFn hlam hz)

/-- Positivity of the finite-volume Hard-Core partition function for `λ > 0` and a
boundary field `z`. -/
theorem halfPartitionFn_pos {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) :
    0 < halfPartitionFn k n lam z :=
  halfPartitionFn_pos_of_nonneg hlam.le fun x ↦ (hz.1 x).le

/-- Finite-volume Hard-Core probability weights are nonnegative for `λ > 0` and a
boundary field `z`. -/
theorem halfMuWeight_nonneg {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) (σ : halfBall k n → Bool) :
    0 ≤ halfMuWeight k n lam z σ :=
  div_nonneg (halfConfigWeight_nonneg hlam.le (fun x ↦ (hz.1 x).le) σ)
    (halfPartitionFn_pos hlam hz).le

/-- The finite-volume weights `μ^(n)` sum to `1`. -/
theorem sum_halfMuWeight {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz : IsBoundaryField k lam z) :
    ∑ σ : halfBall k n → Bool, halfMuWeight k n lam z σ = 1 := by
  simp_rw [halfMuWeight_def, ← Finset.sum_div, ← halfPartitionFn_def]
  exact div_self (halfPartitionFn_pos hlam hz).ne'

/-- Compatibility (consistency) of the finite-volume Hard-Core distributions `μ^(n)` under a
boundary field satisfying the functional equation. -/
theorem sum_halfMuWeight_extendConfig {k n : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hz : IsBoundaryField k lam z) (σ : halfBall k n → Bool) :
    ∑ ω : halfSphere k (n + 1) → Bool, halfMuWeight k (n + 1) lam z (extendConfig σ ω) =
      halfMuWeight k n lam z σ := by
  simp_rw [halfMuWeight_def, ← Finset.sum_div, sum_halfConfigWeight_extendConfig hz,
    halfPartitionFn_succ hz]
  have hprod : (∏ x ∈ halfSphere k n, (z x)⁻¹) ≠ 0 :=
    (Finset.prod_pos fun x _ ↦ inv_pos.2 (hz.1 x)).ne'
  exact mul_div_mul_right _ _ hprod

/-- Converse of finite-volume consistency: for `lam > 0` and a nonnegative field
`z : HalfTree k → ℝ`, if the finite-volume distributions `halfMuWeight` are consistent across all
levels `n`, then `z` is a positive Hard-Core boundary field. -/
theorem isBoundaryField_of_consistent {k : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz_nonneg : ∀ x : HalfTree k, 0 ≤ z x)
    (hcons : ∀ (n : ℕ) (σ : halfBall k n → Bool),
      ∑ ω : halfSphere k (n + 1) → Bool,
          halfMuWeight k (n + 1) lam z (extendConfig σ ω) =
        halfMuWeight k n lam z σ) :
    IsBoundaryField k lam z := by
  have hfactor_pos : ∀ y : HalfTree k, 0 < 1 + lam * z y := fun y ↦ by
    have hnonneg := mul_nonneg hlam.le (hz_nonneg y)
    linarith
  have heq : ∀ x₀ : HalfTree k, z x₀ = ∏ y ∈ halfSucc x₀, (1 + lam * z y)⁻¹ := by
    intro x₀
    let n : ℕ := x₀.length
    have hx₀_sph : x₀ ∈ halfSphere k n := (mem_halfSphere k n x₀).2 rfl
    have hx₀_ball : x₀ ∈ halfBall k n := halfSphere_subset_halfBall k n hx₀_sph
    have hPn_pos : 0 < halfPartitionFn k n lam z :=
      halfPartitionFn_pos_of_nonneg hlam.le hz_nonneg
    have hPn1_pos : 0 < halfPartitionFn k (n + 1) lam z :=
      halfPartitionFn_pos_of_nonneg hlam.le hz_nonneg
    let σ₀ : halfBall k n → Bool := fun _ ↦ false
    have hadm0 : IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ₀ :=
      fun _ _ _ h ↦ by simp [σ₀] at h
    have hw0 : halfConfigWeight k n lam z σ₀ = 1 := by
      rw [halfConfigWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hadm0 h]
      have hocc0 : occupiedCount σ₀ = 0 := by simp [occupiedCount_def, σ₀]
      rw [hocc0, pow_zero, one_mul]
      simp [σ₀]
    have hsum0 : (∑ ω : halfSphere k (n + 1) → Bool,
          halfConfigWeight k (n + 1) lam z (extendConfig σ₀ ω)) =
        ∏ y : halfSphere k (n + 1), (1 + lam * z y.1) := by
      have hterm : ∀ ω : halfSphere k (n + 1) → Bool,
          halfConfigWeight k (n + 1) lam z (extendConfig σ₀ ω) =
            ∏ y : halfSphere k (n + 1), if ω y then lam * z y.1 else 1 := by
        intro ω
        have hadm : IsAdmissibleOn (halfTreeGraph k) (halfBall k (n + 1)) (extendConfig σ₀ ω) := by
          rw [isAdmissibleOn_extendConfig]
          exact ⟨hadm0, fun _ h ↦ by simp [σ₀] at h⟩
        rw [halfConfigWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hadm h,
          occupiedCount_extendConfig]
        have hocc0 : occupiedCount σ₀ = 0 := by simp [occupiedCount_def, σ₀]
        rw [hocc0, zero_add, pow_occupiedCount_eq_prod]
        have htail : (∏ y : halfSphere k (n + 1),
            if extendConfig σ₀ ω ⟨y.1, halfSphere_subset_halfBall k (n + 1) y.2⟩ then
              z y.1
            else 1) = ∏ y : halfSphere k (n + 1), if ω y then z y.1 else 1 := by
          refine Finset.prod_congr rfl fun y _ ↦ ?_
          rw [extendConfig_of_mem_halfSphere]
        rw [htail, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        cases ω y <;> simp
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (y : halfSphere k (n + 1)) (b : Bool) ↦
        if b = true then lam * z y.1 else 1)]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      simp [add_comm]
    have hcons0 := hcons n σ₀
    simp_rw [halfMuWeight_def, ← Finset.sum_div, hsum0, hw0] at hcons0
    have hP_ratio : halfPartitionFn k (n + 1) lam z =
        halfPartitionFn k n lam z * ∏ y : halfSphere k (n + 1), (1 + lam * z y.1) := by
      have hmul := (div_eq_div_iff hPn1_pos.ne' hPn_pos.ne').1 hcons0
      linarith
    let σ₁ : halfBall k n → Bool := fun y ↦ decide (y.1 = x₀)
    have hadm1 : IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ₁ := by
      rintro u v huv ⟨hu, hv⟩
      have hu' : u.1 = x₀ := by simpa [σ₁] using hu
      have hv' : v.1 = x₀ := by simpa [σ₁] using hv
      rw [hu', hv'] at huv
      exact (halfTreeGraph k).loopless.irrefl x₀ huv
    have hw1 : halfConfigWeight k n lam z σ₁ = lam * z x₀ := by
      rw [halfConfigWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hadm1 h]
      have hocc1 : occupiedCount σ₁ = 1 := by
        rw [occupiedCount_def]
        have hfilt : (Finset.univ.filter fun y : halfBall k n ↦ σ₁ y = true) =
            {⟨x₀, hx₀_ball⟩} := by
          ext y
          simp [σ₁, Subtype.ext_iff]
        rw [hfilt, Finset.card_singleton]
      have hprod1 : (∏ y : halfSphere k n,
          if σ₁ ⟨y.1, halfSphere_subset_halfBall k n y.2⟩ then z y.1 else 1) = z x₀ := by
        rw [Finset.prod_eq_single ⟨x₀, hx₀_sph⟩]
        · simp [σ₁]
        · intro y _ hne
          have hneq : y.1 ≠ x₀ := fun h ↦ hne (Subtype.ext h)
          simp [σ₁, hneq]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      rw [hocc1, pow_one, hprod1]
    let A : halfSphere k n → ℝ := fun x ↦ ∏ i : Fin k, (1 + lam * z (i :: x.1))
    have hsum1 : (∑ ω : halfSphere k (n + 1) → Bool,
          halfConfigWeight k (n + 1) lam z (extendConfig σ₁ ω)) =
        lam * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x := by
      rw [← (sphereConfigEquiv k n).sum_comp]
      have hterm : ∀ f : ∀ _ : halfSphere k n, Fin k → Bool,
          halfConfigWeight k (n + 1) lam z (extendConfig σ₁ (sphereConfigEquiv k n f)) =
            lam * ∏ x : halfSphere k n,
              if (x = ⟨x₀, hx₀_sph⟩ → ∀ i : Fin k, f x i = false) then
                ∏ i : Fin k, if f x i then lam * z (i :: x.1) else 1
              else 0 := by
        intro f
        have hcond_iff : (∀ x : halfSphere k n,
              σ₁ ⟨x.1, halfSphere_subset_halfBall k n x.2⟩ = true →
                ∀ i : Fin k, f x i = false) ↔
            (∀ x : halfSphere k n, x = ⟨x₀, hx₀_sph⟩ → ∀ i : Fin k, f x i = false) := by
          refine forall_congr' fun x ↦ ?_
          simp [σ₁, Subtype.ext_iff]
        simp only [halfConfigWeight_def, isAdmissibleOn_extendConfig, sphereConfigEquiv_apply,
          hcond_iff]
        by_cases hcond : ∀ x : halfSphere k n, x = ⟨x₀, hx₀_sph⟩ → ∀ i : Fin k, f x i = false
        · simp only [eq_true hadm1, eq_true hcond, true_and, ↓reduceIte, occupiedCount_extendConfig]
          have hocc1 : occupiedCount σ₁ = 1 := by
            rw [occupiedCount_def]
            have hfilt : (Finset.univ.filter fun y : halfBall k n ↦ σ₁ y = true) =
                {⟨x₀, hx₀_ball⟩} := by
              ext y
              simp [σ₁, Subtype.ext_iff]
            rw [hfilt, Finset.card_singleton]
          rw [hocc1, pow_add, pow_one, pow_occupiedCount_eq_prod, mul_assoc]
          congr 1
          have htail : (∏ x : halfSphere k (n + 1),
              if extendConfig σ₁ (sphereConfigEquiv k n f)
                  ⟨x.1, halfSphere_subset_halfBall k (n + 1) x.2⟩ then
                z x.1
              else 1) = ∏ x : halfSphere k (n + 1),
              if sphereConfigEquiv k n f x then z x.1 else 1 := by
            refine Finset.prod_congr rfl fun x _ ↦ ?_
            rw [extendConfig_of_mem_halfSphere]
          rw [htail, prod_halfSphere_succ, prod_halfSphere_succ, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          simp only [eq_true (hcond x), ↓reduceIte, sphereConfigEquiv_apply,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          cases f x i <;> simp
        · have hnot : ¬ (IsAdmissibleOn (halfTreeGraph k) (halfBall k n) σ₁ ∧
              ∀ x : halfSphere k n, x = ⟨x₀, hx₀_sph⟩ → ∀ i : Fin k, f x i = false) :=
            fun h ↦ hcond h.2
          simp only [hnot, ↓reduceIte]
          push Not at hcond
          rcases hcond with ⟨x₁, hx₁, i₁, hfi₁⟩
          have hzero : (∏ x : halfSphere k n,
              if (x = ⟨x₀, hx₀_sph⟩ → ∀ i : Fin k, f x i = false) then
                ∏ i : Fin k, if f x i then lam * z (i :: x.1) else 1
              else 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ x₁) ?_
            have hnotx : ¬ (x₁ = ⟨x₀, hx₀_sph⟩ → ∀ i : Fin k, f x₁ i = false) :=
              fun h ↦ hfi₁ (h hx₁ i₁)
            simp only [hnotx, ↓reduceIte]
          rw [hzero, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun (x : halfSphere k n) (g : Fin k → Bool) ↦
        if (x = ⟨x₀, hx₀_sph⟩ → ∀ i : Fin k, g i = false) then
          ∏ i : Fin k, if g i then lam * z (i :: x.1) else 1
        else 0)]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hx : x = ⟨x₀, hx₀_sph⟩
      · simp only [hx, true_implies, ↓reduceIte]
        rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
        · simp
        · intro g _ hne
          have hnot : ¬ (∀ i : Fin k, g i = false) := fun hall ↦ hne (funext hall)
          simp only [hnot, ↓reduceIte]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      · simp only [hx, false_implies, ↓reduceIte]
        rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) ↦
          if b = true then lam * z (i :: x.1) else 1)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [add_comm]
    have hcons1 := hcons n σ₁
    simp_rw [halfMuWeight_def, ← Finset.sum_div, hsum1, hw1] at hcons1
    have hprod_all : (∏ y : halfSphere k (n + 1), (1 + lam * z y.1)) =
        A ⟨x₀, hx₀_sph⟩ * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x := by
      rw [prod_halfSphere_succ]
      change (∏ x : halfSphere k n, A x) =
        A ⟨x₀, hx₀_sph⟩ * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (halfSphere k n)) A
        (Finset.mem_univ ⟨x₀, hx₀_sph⟩)]
      congr 1
      have hite : (∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then (1 : ℝ) else A x) =
          ∏ x ∈ Finset.univ.erase ⟨x₀, hx₀_sph⟩, A x := by
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (halfSphere k n))
          (fun x ↦ if x = ⟨x₀, hx₀_sph⟩ then (1 : ℝ) else A x)
          (Finset.mem_univ ⟨x₀, hx₀_sph⟩)]
        simp only [↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        simp [Finset.ne_of_mem_erase hx]
      exact hite.symm
    have hP_mul : halfPartitionFn k (n + 1) lam z =
        halfPartitionFn k n lam z *
          (A ⟨x₀, hx₀_sph⟩ * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x) :=
      hP_ratio.trans (by rw [hprod_all])
    have hrest_pos : 0 < ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x := by
      refine Finset.prod_pos fun x _ ↦ ?_
      split_ifs
      · exact zero_lt_one
      · exact Finset.prod_pos fun i _ ↦ hfactor_pos (i :: x.1)
    have hA_pos : 0 < A ⟨x₀, hx₀_sph⟩ := Finset.prod_pos fun i _ ↦ hfactor_pos (i :: x₀)
    have hmul_eq := (div_eq_div_iff hPn1_pos.ne' hPn_pos.ne').1 hcons1
    rw [hP_mul] at hmul_eq
    have hcancel : (lam * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x) *
        halfPartitionFn k n lam z =
        (lam * z x₀ * A ⟨x₀, hx₀_sph⟩) *
          (halfPartitionFn k n lam z *
            ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x) := by
      calc
        _ = (lam * z x₀) * (halfPartitionFn k n lam z *
              (A ⟨x₀, hx₀_sph⟩ * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x)) :=
            hmul_eq
        _ = _ := by ring
    have hstep1 : 1 = z x₀ * A ⟨x₀, hx₀_sph⟩ := by
      have h2 := mul_right_cancel₀ hPn_pos.ne' (by
        calc (1 : ℝ) * (lam * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x) *
                halfPartitionFn k n lam z
            = (lam * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x) *
                halfPartitionFn k n lam z := by ring
          _ = (lam * z x₀ * A ⟨x₀, hx₀_sph⟩) *
                (halfPartitionFn k n lam z *
                  ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x) := hcancel
          _ = (z x₀ * A ⟨x₀, hx₀_sph⟩) *
                (lam * ∏ x : halfSphere k n, if x = ⟨x₀, hx₀_sph⟩ then 1 else A x) *
                halfPartitionFn k n lam z := by ring)
      exact mul_right_cancel₀ (mul_pos hlam hrest_pos).ne' h2
    have hinv : z x₀ = (A ⟨x₀, hx₀_sph⟩)⁻¹ := eq_inv_of_mul_eq_one_left hstep1.symm
    rw [hinv, prod_halfSucc_eq_fin, Finset.prod_inv_distrib]
  refine ⟨fun x ↦ ?_, heq⟩
  rw [heq x]
  exact Finset.prod_pos fun y _ ↦ inv_pos.2 (hfactor_pos y)

/-- Equivalence between `IsBoundaryField k lam z` and consistency of the finite-volume Hard-Core
distributions `halfMuWeight` for `lam > 0` and `0 ≤ z`. -/
theorem isBoundaryField_iff_consistent {k : ℕ} {lam : ℝ} {z : HalfTree k → ℝ}
    (hlam : 0 < lam) (hz_nonneg : ∀ x : HalfTree k, 0 ≤ z x) :
    IsBoundaryField k lam z ↔
      ∀ (n : ℕ) (σ : halfBall k n → Bool),
        ∑ ω : halfSphere k (n + 1) → Bool,
            halfMuWeight k (n + 1) lam z (extendConfig σ ω) =
          halfMuWeight k n lam z σ :=
  ⟨fun hz _ σ ↦ sum_halfMuWeight_extendConfig hz σ, isBoundaryField_of_consistent hlam hz_nonneg⟩

end Papers.arxiv_2306_03429
