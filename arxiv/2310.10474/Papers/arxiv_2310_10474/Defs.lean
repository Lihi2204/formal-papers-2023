module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Owusu Adu, Daniel Keliher, "Optimal
   transport for some symmetric, multidimensional integer partitions", arXiv:2310.10474,
   https://arxiv.org/abs/2310.10474. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.MultidimDiagram
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Core Definitions for Multidimensional Integer Partitions and Symmetries

This module defines the foundational data structures, equivalences, Euclidean Young diagrams,
empirical Dirac measures, and coordinate-permutation symmetries for Daniel Owusu Adu and
Daniel Keliher, *"Optimal transport for some symmetric, multidimensional integer partitions"*
(`arXiv:2310.10474`).

## Main declarations

1. **Multidimensional partitions and coordinatewise-antitone arrays**:
   - `MultiDimPartition`, `MultiDimPartition.mem_diagram`, `MultiDimPartition.mem_cells`,
     `MultiDimPartition.mem_of_le`, `MultiDimPartition.ofFinset`,
     `MultiDimPartition.mem_ofFinset`, `ofProdFinset2`, `ofProdFinset3`.
   - `MultiDimArray`, `partitionToArray`, `arrayFiber`, `arrayToPartition`,
     `multiDimPartitionEquivArray`, `mem_iff_lt_multiDimPartitionEquivArray`,
     `multiDimPartitionEquivArray_symm_mem_iff`.
2. **Euclidean Young diagrams and empirical measures**:
   - `youngDiagram`, `youngDiagram_def`, `mem_youngDiagram_iff`.
   - `cellPoint`, `cellPoint_apply`, `cellPoint_injective`, `cellUpperPoint`,
     `cellUpperPoint_apply`, `partitionMeasure`, `partitionMeasureUpper`.
3. **Coordinate-permutation symmetry**:
   - `symmLinearIso`, `symmLinearIso_apply`, `symmLinearIso_single`, `symmLinearIso_one`,
     `symmLinearIso_mul`, `symmLinearIso_symm`, `symmLinearIso_cellPoint`.
   - `permCellEquiv`, `symmPartition`, `mem_symmPartition_iff`, `symmPartition_one`,
     `symmPartition_mul`, `symmPartition_involutive`, `IsSelfSymmetric`, `isSelfSymmetric_def`.

## Source correspondence

- Section 2 (`\label{sec:partitions}`), Definition 2.2 (`\label{def:multipart}`):
  `MultiDimPartition`, `MultiDimArray`, `multiDimPartitionEquivArray`.
- Section 2, Definition 2.3 (`\label{def:YD}`, `\eqref{eq:YDdef}`):
  `youngDiagram`, `youngDiagram_def`, `mem_youngDiagram_iff`.
- Section 2, Equation `\eqref{eq:YDmeaure}`:
  `cellPoint`, `cellUpperPoint`, `partitionMeasure`, `partitionMeasureUpper`.
- Section 2, Definition 2.4 (`\label{def:selfsym}`):
  `symmLinearIso`, `symmPartition`, `IsSelfSymmetric`.
  (Coordinates follow `\eqref{eq:YDmeaure}` and Figures 2–4 with array coordinates first and
  height coordinate last via `Fin.snoc`, matching `MultidimYoungDiagram (m + 1)` up to cyclic
  coordinate relabeling relative to `\eqref{eq:YDdef}`.)

## Design notes

- Definition 2.2 (`\label{def:multipart}`) requires a full rectangular box of positive entries,
  which excludes the paper's own examples and fails closure under `symmPartition` (proved in
  `Partitions.lean`). We model `MultiDimPartition m n` using finite downward-closed cell sets
  (`MultidimYoungDiagram (m + 1)` of volume `n`), equivalently finitely supported
  coordinatewise-antitone arrays (`MultiDimArray m n`).
-/

@[expose] public section

namespace Papers.arxiv_2310_10474

open MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Multidimensional partitions and coordinatewise-antitone arrays -/

/-- An **$m$-dimensional integer partition of $n$**, modeled as an $(m + 1)$-dimensional Young
diagram of total volume $n$. -/
@[ext]
structure MultiDimPartition (m n : ℕ) where
  /-- The underlying $(m + 1)$-dimensional Young diagram. -/
  diagram : MultidimYoungDiagram (m + 1)
  /-- The number of unit cells in the diagram equals `n`. -/
  volume_eq : diagram.volume = n

/-- `SetLike` membership of lattice cells in $\mathbb{N}^{m+1}$ for a `MultiDimPartition m n`. -/
instance MultiDimPartition.instSetLike (m n : ℕ) :
    SetLike (MultiDimPartition m n) (Fin (m + 1) → ℕ) where
  coe π := π.diagram
  coe_injective _ _ h := by
    rwa [MultiDimPartition.ext_iff, MultidimYoungDiagram.ext_iff, ← Finset.coe_inj]

/-- Membership in `π.diagram` coincides with membership in `π`. -/
@[simp, grind =]
theorem MultiDimPartition.mem_diagram {m n : ℕ} {π : MultiDimPartition m n}
    {c : Fin (m + 1) → ℕ} : c ∈ π.diagram ↔ c ∈ π :=
  Iff.rfl

/-- Membership in `π.diagram.cells` coincides with membership in `π`. -/
theorem MultiDimPartition.mem_cells {m n : ℕ} {π : MultiDimPartition m n}
    {c : Fin (m + 1) → ℕ} : c ∈ π.diagram.cells ↔ c ∈ π :=
  Iff.rfl

/-- Downward closure of cells in a `MultiDimPartition`. -/
theorem MultiDimPartition.mem_of_le {m n : ℕ} (π : MultiDimPartition m n)
    {x y : Fin (m + 1) → ℕ} (hxy : x ≤ y) (hy : y ∈ π) : x ∈ π :=
  π.diagram.mem_of_le hxy hy

/-- Decidable cell membership in a `MultiDimPartition m n`. -/
instance MultiDimPartition.decidableMem (m n : ℕ) (π : MultiDimPartition m n) :
    DecidablePred (· ∈ π) :=
  inferInstanceAs (DecidablePred (· ∈ π.diagram))

/-- Decidable equality on `MultiDimPartition m n` via its underlying diagram. -/
instance MultiDimPartition.instDecidableEq (m n : ℕ) : DecidableEq (MultiDimPartition m n) :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.diagram = π₂.diagram) MultiDimPartition.ext_iff.symm

/-- Finiteness of `MultiDimPartition m n` inherited from `MultidimYoungDiagram`. -/
instance MultiDimPartition.instFintype (m n : ℕ) : Fintype (MultiDimPartition m n) :=
  Fintype.ofEquiv {D : MultidimYoungDiagram (m + 1) // D.volume = n}
    { toFun := fun ⟨D, hD⟩ ↦ ⟨D, hD⟩
      invFun := fun π ↦ ⟨π.diagram, π.volume_eq⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Nonemptiness of `MultiDimPartition m n` for all `m` and `n`. -/
instance MultiDimPartition.instNonempty (m n : ℕ) : Nonempty (MultiDimPartition m n) :=
  let ⟨⟨D, hD⟩⟩ := MultidimYoungDiagram.nonempty_volume_eq (d := m + 1) n
  ⟨⟨D, hD⟩⟩

/-- Construct a `MultiDimPartition m n` from a finite downward-closed set of cells in
$\mathbb{N}^{m+1}$ of cardinality `n`. -/
def MultiDimPartition.ofFinset {m n : ℕ} (cells : Finset (Fin (m + 1) → ℕ))
    (hLower : IsLowerSet (cells : Set (Fin (m + 1) → ℕ))) (hCard : cells.card = n) :
    MultiDimPartition m n where
  diagram := ⟨cells, hLower⟩
  volume_eq := by simpa using hCard

/-- Cell membership in `MultiDimPartition.ofFinset`. -/
@[simp]
theorem MultiDimPartition.mem_ofFinset {m n : ℕ} {cells : Finset (Fin (m + 1) → ℕ)}
    {hLower : IsLowerSet (cells : Set (Fin (m + 1) → ℕ))} {hCard : cells.card = n}
    {c : Fin (m + 1) → ℕ} :
    c ∈ MultiDimPartition.ofFinset cells hLower hCard ↔ c ∈ cells :=
  Iff.rfl

/-- Construct a `MultiDimPartition 1 n` from a downward-closed finite set of pairs in `ℕ × ℕ`
via `MultidimYoungDiagram.orderIsoYoungDiagram`. -/
def ofProdFinset2 {n : ℕ} (S : Finset (ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2 + 1),
      (a, b) ∈ S)
    (hCard : S.card = n) : MultiDimPartition 1 n :=
  let hLowerSet : IsLowerSet (S : Set (ℕ × ℕ)) := fun _ _ hpq hp ↦
    hLower _ hp _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hpq.1))
      _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hpq.2))
  { diagram := MultidimYoungDiagram.orderIsoYoungDiagram.symm ⟨S, hLowerSet⟩
    volume_eq := by
      rw [MultidimYoungDiagram.volume_orderIsoYoungDiagram_symm]
      exact hCard }

/-- Cell membership characterization for `ofProdFinset2`. -/
@[simp]
theorem mem_ofProdFinset2 {n : ℕ} {S : Finset (ℕ × ℕ)}
    {hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2 + 1),
      (a, b) ∈ S}
    {hCard : S.card = n} (c : Fin 2 → ℕ) :
    c ∈ ofProdFinset2 S hLower hCard ↔ (c 0, c 1) ∈ S := by
  change c ∈ MultidimYoungDiagram.orderIsoYoungDiagram.symm _ ↔ _
  rw [MultidimYoungDiagram.mem_orderIsoYoungDiagram_symm]
  rfl

/-- Construct a `MultiDimPartition 2 n` from a downward-closed finite set of triples in
`ℕ × ℕ × ℕ` via `MultidimYoungDiagram.orderIsoSolidYoungDiagram`. -/
def ofProdFinset3 {n : ℕ} (S : Finset (ℕ × ℕ × ℕ))
    (hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2.1 + 1),
      ∀ c ∈ Finset.range (p.2.2 + 1), (a, b, c) ∈ S)
    (hCard : S.card = n) : MultiDimPartition 2 n :=
  let hLowerSet : IsLowerSet (S : Set (ℕ × ℕ × ℕ)) := fun _ q hpq hp ↦ by
    rcases q with ⟨a, b, c⟩
    exact hLower _ hp a (Finset.mem_range.mpr (Nat.lt_succ_of_le hpq.1))
      b (Finset.mem_range.mpr (Nat.lt_succ_of_le hpq.2.1))
      c (Finset.mem_range.mpr (Nat.lt_succ_of_le hpq.2.2))
  { diagram := MultidimYoungDiagram.orderIsoSolidYoungDiagram.symm ⟨S, hLowerSet⟩
    volume_eq := by
      rw [MultidimYoungDiagram.volume_orderIsoSolidYoungDiagram_symm, SolidYoungDiagram.volume_mk]
      exact hCard }

/-- Cell membership characterization for `ofProdFinset3`. -/
@[simp]
theorem mem_ofProdFinset3 {n : ℕ} {S : Finset (ℕ × ℕ × ℕ)}
    {hLower : ∀ p ∈ S, ∀ a ∈ Finset.range (p.1 + 1), ∀ b ∈ Finset.range (p.2.1 + 1),
      ∀ c ∈ Finset.range (p.2.2 + 1), (a, b, c) ∈ S}
    {hCard : S.card = n} (c : Fin 3 → ℕ) :
    c ∈ ofProdFinset3 S hLower hCard ↔ (c 0, c 1, c 2) ∈ S := by
  change c ∈ MultidimYoungDiagram.orderIsoSolidYoungDiagram.symm _ ↔ _
  rw [MultidimYoungDiagram.mem_orderIsoSolidYoungDiagram_symm]
  rfl

/-- An **$m$-dimensional partition array of $n$**, given by a finitely supported,
coordinatewise-antitone function `vals : (Fin m → ℕ) → ℕ` summing to `n`. -/
@[ext]
structure MultiDimArray (m n : ℕ) where
  /-- Nonnegative integer entries indexed by $\mathbb{N}^m$. -/
  vals : (Fin m → ℕ) → ℕ
  /-- Coordinatewise non-increasing condition. -/
  antitone : Antitone vals
  /-- Finiteness of the nonzero support. -/
  finite_support : Set.Finite {x : Fin m → ℕ | vals x ≠ 0}
  /-- Total sum of all entries equals `n`. -/
  sum_eq : ∑ᶠ x : Fin m → ℕ, vals x = n

private lemma fin_snoc_le_snoc {m : ℕ} {x y : Fin m → ℕ} {a b : ℕ}
    (hxy : x ≤ y) (hab : a ≤ b) : (Fin.snoc x a : Fin (m + 1) → ℕ) ≤ Fin.snoc y b := fun i ↦
  Fin.lastCases (by simp [hab]) (fun j ↦ by simp [hxy j]) i

private lemma mem_fiber_iff_lt_card {m n : ℕ} (π : MultiDimPartition m n) (x : Fin m → ℕ)
    (α : ℕ) :
    Fin.snoc x α ∈ π ↔
      α < ((Finset.range n).filter fun β ↦ Fin.snoc x β ∈ π).card := by
  let S : Finset ℕ := (Finset.range n).filter fun β ↦ Fin.snoc x β ∈ π
  have hS : ∀ β, β ∈ S ↔ Fin.snoc x β ∈ π := fun β ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hmem
    have hlt := π.diagram.lt_volume_of_mem hmem (Fin.last m)
    simpa [π.volume_eq] using hlt
  have hdown : ∀ β ∈ S, ∀ γ ≤ β, γ ∈ S := fun β hβ γ hγβ ↦
    (hS γ).mpr (π.mem_of_le (fin_snoc_le_snoc le_rfl hγβ) ((hS β).mp hβ))
  have hEq : S = Finset.range S.card := by
    refine Finset.eq_of_subset_of_card_le (fun β hβ ↦ Finset.mem_range.mpr ?_)
      (by rw [Finset.card_range])
    have hsub : Finset.range (β + 1) ⊆ S := fun γ hγ ↦
      hdown β hβ γ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hγ))
    simpa using Finset.card_le_card hsub
  rw [← hS α, hEq, Finset.mem_range]

/-- Convert a `MultiDimPartition m n` to its corresponding coordinatewise-antitone
`MultiDimArray m n`. -/
def partitionToArray {m n : ℕ} (π : MultiDimPartition m n) : MultiDimArray m n where
  vals x := ((Finset.range n).filter fun α ↦ Fin.snoc x α ∈ π).card
  antitone x y hxy := by
    refine Finset.card_le_card (Finset.monotone_filter_right _ fun α _ hα ↦ ?_)
    exact π.mem_of_le (fin_snoc_le_snoc hxy le_rfl) hα
  finite_support := by
    refine (π.diagram.cells.image Fin.init).finite_toSet.subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, ← Nat.pos_iff_ne_zero, ← mem_fiber_iff_lt_card] at hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Fin.snoc x 0, hx, by simp⟩)
  sum_eq := by
    let B : Finset (Fin m → ℕ) := π.diagram.cells.image Fin.init
    have hsupp : Function.support
        (fun x : Fin m → ℕ ↦ ((Finset.range n).filter fun α ↦ Fin.snoc x α ∈ π).card) ⊆
        (B : Set (Fin m → ℕ)) := fun x hx ↦ by
      rw [Function.mem_support, ← Nat.pos_iff_ne_zero, ← mem_fiber_iff_lt_card] at hx
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Fin.snoc x 0, hx, by simp⟩)
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hcard :
        ∑ x ∈ B, ((Finset.range n).filter fun α ↦ Fin.snoc x α ∈ π).card =
          ((B ×ˢ Finset.range n).filter fun p : (Fin m → ℕ) × ℕ ↦
            Fin.snoc p.1 p.2 ∈ π).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    rw [hcard]
    trans π.diagram.volume
    swap
    · exact π.volume_eq
    rw [MultidimYoungDiagram.volume_def]
    refine Finset.card_bij (fun p _ ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ heq
      obtain ⟨h1, h2⟩ := Fin.snoc_inj.mp heq
      exact Prod.ext h1 h2
    · intro c hc
      refine ⟨(Fin.init c, c (Fin.last m)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hc, Finset.mem_range.mpr ?_⟩, ?_⟩, Fin.snoc_init_self c⟩
      · simpa [π.volume_eq] using π.diagram.lt_volume_of_mem hc (Fin.last m)
      · simpa [Fin.snoc_init_self] using hc

private lemma partitionToArray_vals {m n : ℕ} (π : MultiDimPartition m n) (x : Fin m → ℕ) :
    (partitionToArray π).vals x = ((Finset.range n).filter fun α ↦ Fin.snoc x α ∈ π).card :=
  rfl

/-- The vertical column of unit cells above `x : Fin m → ℕ` of height `vals x`. -/
def arrayFiber {m : ℕ} (vals : (Fin m → ℕ) → ℕ) (x : Fin m → ℕ) :
    Finset (Fin (m + 1) → ℕ) :=
  (Finset.range (vals x)).map ⟨Fin.snoc x, fun _ _ h ↦ by simpa using congrFun h (Fin.last m)⟩

private lemma mem_biUnion_arrayFiber {m n : ℕ} (a : MultiDimArray m n)
    (c : Fin (m + 1) → ℕ) :
    c ∈ a.finite_support.toFinset.biUnion (arrayFiber a.vals) ↔
      c (Fin.last m) < a.vals (Fin.init c) := by
  rw [Finset.mem_biUnion]
  simp only [arrayFiber, Finset.mem_map, Finset.mem_range,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, _, α, hα, hceq⟩
    change Fin.snoc x α = c at hceq
    subst hceq
    simpa using hα
  · intro hlt
    refine ⟨Fin.init c, ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt),
      c (Fin.last m), hlt, ?_⟩
    exact Fin.snoc_init_self c

/-- Convert a `MultiDimArray m n` to its corresponding `MultiDimPartition m n`. -/
noncomputable def arrayToPartition {m n : ℕ} (a : MultiDimArray m n) :
    MultiDimPartition m n :=
  let supp : Finset (Fin m → ℕ) := a.finite_support.toFinset
  let cells : Finset (Fin (m + 1) → ℕ) := supp.biUnion (arrayFiber a.vals)
  have hLower : IsLowerSet (cells : Set (Fin (m + 1) → ℕ)) := by
    intro c₁ c₂ hle hc₁
    rw [Finset.mem_coe, mem_biUnion_arrayFiber] at hc₁ ⊢
    have hinit : (Fin.init c₂ : Fin m → ℕ) ≤ Fin.init c₁ := fun j ↦ hle j.castSucc
    exact lt_of_le_of_lt (hle (Fin.last m)) (lt_of_lt_of_le hc₁ (a.antitone hinit))
  have hCard : cells.card = n := by
    rw [Finset.card_biUnion]
    · have hsum : ∑ x ∈ supp, (arrayFiber a.vals x).card = ∑ x ∈ supp, a.vals x :=
        Finset.sum_congr rfl fun x _ ↦ by simp [arrayFiber]
      rw [hsum]
      exact (finsum_eq_sum_of_support_subset a.vals fun x hx ↦ by
        simpa [supp] using hx).symm.trans a.sum_eq
    · intro x _ y _ hxy
      simp only [Function.onFun, Finset.disjoint_left, arrayFiber, Finset.mem_map,
        Finset.mem_range]
      rintro c ⟨α, _, h1⟩ ⟨β, _, h2⟩
      change Fin.snoc x α = c at h1
      change Fin.snoc y β = c at h2
      exact hxy (Fin.snoc_inj.mp (h1.trans h2.symm)).1
  MultiDimPartition.ofFinset cells hLower hCard

/-- Canonical equivalence `MultiDimPartition m n ≃ MultiDimArray m n` between $(m + 1)$-dimensional
Young diagrams of volume $n$ and finitely supported coordinatewise-antitone arrays in $\mathbb{N}^m$
summing to $n$. -/
noncomputable def multiDimPartitionEquivArray (m n : ℕ) :
    MultiDimPartition m n ≃ MultiDimArray m n where
  toFun := partitionToArray
  invFun := arrayToPartition
  left_inv π := by
    ext c
    change c ∈ (partitionToArray π).finite_support.toFinset.biUnion
      (arrayFiber (partitionToArray π).vals) ↔ c ∈ π
    rw [mem_biUnion_arrayFiber, partitionToArray_vals, ← mem_fiber_iff_lt_card,
      Fin.snoc_init_self]
  right_inv a := by
    ext x
    by_contra hne
    have hlt_iff : ∀ α : ℕ, α < (partitionToArray (arrayToPartition a)).vals x ↔ α < a.vals x := by
      intro α
      rw [partitionToArray_vals, ← mem_fiber_iff_lt_card]
      change Fin.snoc x α ∈ a.finite_support.toFinset.biUnion (arrayFiber a.vals) ↔ α < a.vals x
      rw [mem_biUnion_arrayFiber, Fin.init_snoc, Fin.snoc_last]
    rcases lt_trichotomy ((partitionToArray (arrayToPartition a)).vals x) (a.vals x) with
      h | heq | h
    · exact (lt_irrefl _) ((hlt_iff _).mpr h)
    · exact hne heq
    · exact (lt_irrefl _) ((hlt_iff _).mp h)

/-- Characterization of cell membership in terms of the associated `MultiDimArray`. -/
@[simp]
theorem mem_iff_lt_multiDimPartitionEquivArray {m n : ℕ} (π : MultiDimPartition m n)
    (x : Fin m → ℕ) (α : ℕ) :
    Fin.snoc x α ∈ π ↔ α < (multiDimPartitionEquivArray m n π).vals x :=
  mem_fiber_iff_lt_card π x α

/-- Characterization of cell membership in `(multiDimPartitionEquivArray m n).symm a`. -/
@[simp]
theorem multiDimPartitionEquivArray_symm_mem_iff {m n : ℕ} (a : MultiDimArray m n)
    (c : Fin (m + 1) → ℕ) :
    c ∈ (multiDimPartitionEquivArray m n).symm a ↔ c (Fin.last m) < a.vals (Fin.init c) := by
  change c ∈ a.finite_support.toFinset.biUnion (arrayFiber a.vals) ↔ _
  exact mem_biUnion_arrayFiber a c

/-! ### 2. Euclidean Young diagrams and empirical measures -/

/-- The **Young diagram** $Y(\pi) \subset \mathbb{R}^{m+1}$ of an $m$-dimensional partition $\pi$,
defined as the union of closed unit cubes $\prod_{i=0}^{m} [c_i, c_i + 1]$ over all cells
$c \in \pi$. -/
def youngDiagram {m n : ℕ} (π : MultiDimPartition m n) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  π.diagram.cubeBody

/-- Definitional equation for `youngDiagram`. -/
theorem youngDiagram_def {m n : ℕ} (π : MultiDimPartition m n) :
    youngDiagram π = π.diagram.cubeBody :=
  rfl

/-- Membership characterization for `youngDiagram`. -/
@[simp]
theorem mem_youngDiagram_iff {m n : ℕ} (π : MultiDimPartition m n)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    x ∈ youngDiagram π ↔
      ∃ c ∈ π, ∀ i : Fin (m + 1), (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1 :=
  MultidimYoungDiagram.mem_cubeBody_iff

/-- The corner `(c 0, ..., c m) ∈ ℝ^{m+1}` of unit cube `c` closest to the origin. -/
def cellPoint {m : ℕ} (c : Fin (m + 1) → ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (fun i ↦ (c i : ℝ))

/-- Coordinate evaluation of `cellPoint`. -/
@[simp]
theorem cellPoint_apply {m : ℕ} (c : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    cellPoint c i = (c i : ℝ) :=
  rfl

/-- `cellPoint` is injective on lattice cells. -/
theorem cellPoint_injective {m : ℕ} : Function.Injective (cellPoint (m := m)) := by
  intro c₁ c₂ h
  ext i
  exact Nat.cast_injective (congrFun (congrArg WithLp.ofLp h) i)

/-- The upper-right corner `(c 0 + 1, ..., c m + 1) ∈ ℝ^{m+1}` of unit cube `c`. -/
def cellUpperPoint {m : ℕ} (c : Fin (m + 1) → ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (fun i ↦ (c i : ℝ) + 1)

/-- Coordinate evaluation of `cellUpperPoint`. -/
@[simp]
theorem cellUpperPoint_apply {m : ℕ} (c : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    cellUpperPoint c i = (c i : ℝ) + 1 :=
  rfl

/-- The empirical probability measure $\delta_\pi = \frac{1}{n} \sum_{c \in \pi}
\delta_{\mathrm{cellPoint}(c)}$ concentrated on the origin-closest corners of the cubes of $\pi$. -/
noncomputable def partitionMeasure {m n : ℕ} (π : MultiDimPartition m n) :
    Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  MeasureTheory.uniformProbMeasure (fun c : π.diagram.cells ↦ cellPoint c.1)

/-- Definitional equation for `partitionMeasure`. -/
theorem partitionMeasure_def {m n : ℕ} (π : MultiDimPartition m n) :
    partitionMeasure π =
      MeasureTheory.uniformProbMeasure (fun c : π.diagram.cells ↦ cellPoint c.1) :=
  rfl

/-- The shifted empirical probability measure concentrated on the upper corners `cellUpperPoint c`
of the cubes of $\pi$. -/
noncomputable def partitionMeasureUpper {m n : ℕ} (π : MultiDimPartition m n) :
    Measure (EuclideanSpace ℝ (Fin (m + 1))) :=
  MeasureTheory.uniformProbMeasure (fun c : π.diagram.cells ↦ cellUpperPoint c.1)

/-- Definitional equation for `partitionMeasureUpper`. -/
theorem partitionMeasureUpper_def {m n : ℕ} (π : MultiDimPartition m n) :
    partitionMeasureUpper π =
      MeasureTheory.uniformProbMeasure (fun c : π.diagram.cells ↦ cellUpperPoint c.1) :=
  rfl

/-! ### 3. Coordinate-permutation operator $T_\sigma$ and $\sigma$-symmetric partitions -/

/-- The orthogonal linear isometry $T_\sigma : \mathbb{R}^{m+1} \to \mathbb{R}^{m+1}$ sending each
standard basis vector $e_i$ to $e_{\sigma(i)}$, i.e. $(T_\sigma x)_j = x_{\sigma^{-1}(j)}$. -/
def symmLinearIso (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  let toLin : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (σ⁻¹ j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invLin : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun i ↦ y (σ i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eqv : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext fun y ↦ PiLp.ext fun j ↦ by change y (σ (σ⁻¹ j)) = y j; simp)
      (LinearMap.ext fun x ↦ PiLp.ext fun i ↦ by change x (σ⁻¹ (σ i)) = x i; simp)
  { toLinearEquiv := eqv
    norm_map' := fun x ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      exact Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ rfl }

/-- Coordinate evaluation of `symmLinearIso`. -/
@[simp]
theorem symmLinearIso_apply (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin (m + 1)) :
    symmLinearIso m σ x j = x (σ⁻¹ j) :=
  rfl

/-- `symmLinearIso m σ` sends the $i$-th standard basis vector `EuclideanSpace.single i 1` to
`EuclideanSpace.single (σ i) 1`. -/
theorem symmLinearIso_single (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    symmLinearIso m σ (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (σ i) (1 : ℝ) := by
  ext j
  simp only [symmLinearIso_apply, PiLp.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-- Identity permutation induces the identity isometry. -/
@[simp]
theorem symmLinearIso_one (m : ℕ) :
    symmLinearIso m 1 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
  ext x j
  change x ((1 : Equiv.Perm (Fin (m + 1)))⁻¹ j) = x j
  rw [inv_one]
  rfl

/-- Composition of `symmLinearIso` respects group multiplication in $S_{m+1}$. -/
theorem symmLinearIso_mul (m : ℕ) (σ τ : Equiv.Perm (Fin (m + 1)))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    symmLinearIso m (σ * τ) x = symmLinearIso m σ (symmLinearIso m τ x) := by
  ext j
  simp [Equiv.Perm.mul_def]

/-- The inverse of `symmLinearIso m σ` is `symmLinearIso m σ⁻¹`. -/
@[simp]
theorem symmLinearIso_symm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    (symmLinearIso m σ).symm = symmLinearIso m σ⁻¹ := by
  ext y i
  rfl

/-- Action of `symmLinearIso m σ` on a lattice corner `cellPoint c`. -/
@[simp]
theorem symmLinearIso_cellPoint (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (c : Fin (m + 1) → ℕ) :
    symmLinearIso m σ (cellPoint c) = cellPoint (fun j ↦ c (σ⁻¹ j)) := by
  ext j
  simp

/-- Coordinate-permutation equivalence `(Fin (m + 1) → ℕ) ≃ (Fin (m + 1) → ℕ)` induced by
`σ : Equiv.Perm (Fin (m + 1))`. -/
def permCellEquiv {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (Fin (m + 1) → ℕ) ≃ (Fin (m + 1) → ℕ) where
  toFun c j := c (σ⁻¹ j)
  invFun c i := c (σ i)
  left_inv c := funext fun i ↦ by simp
  right_inv c := funext fun j ↦ by simp

/-- Coordinate evaluation of `permCellEquiv`. -/
@[simp]
theorem permCellEquiv_apply {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (c : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    permCellEquiv σ c j = c (σ⁻¹ j) :=
  rfl

/-- Coordinate evaluation of `(permCellEquiv σ).symm`. -/
@[simp]
theorem permCellEquiv_symm_apply {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (c : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    (permCellEquiv σ).symm c i = c (σ i) :=
  rfl

/-- The **$\sigma$-symmetric partition** $\mathrm{sym}_\sigma(\pi)$ obtained by permuting the
coordinates of every cell of $\pi$ by $\sigma \in S_{m+1}$. -/
def symmPartition {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n) :
    MultiDimPartition m n :=
  MultiDimPartition.ofFinset (π.diagram.cells.map (permCellEquiv σ).toEmbedding)
    (fun c₁ c₂ hle hc₂ ↦ by
      rw [Finset.mem_coe, Finset.mem_map_equiv] at hc₂ ⊢
      exact π.mem_of_le (fun i ↦ by simpa [permCellEquiv] using hle (σ i)) hc₂)
    (by rw [Finset.card_map, ← MultidimYoungDiagram.volume_def, π.volume_eq])

/-- Cell set of `symmPartition`. -/
theorem cells_symmPartition {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) :
    (symmPartition σ π).diagram.cells = π.diagram.cells.map (permCellEquiv σ).toEmbedding :=
  rfl

/-- Membership characterization for `symmPartition`. -/
@[simp]
theorem mem_symmPartition_iff {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) (c : Fin (m + 1) → ℕ) :
    c ∈ symmPartition σ π ↔ (fun i ↦ c (σ i)) ∈ π := by
  change c ∈ π.diagram.cells.map (permCellEquiv σ).toEmbedding ↔ _
  rw [Finset.mem_map_equiv]
  rfl

/-- Identity permutation fixes every partition. -/
@[simp]
theorem symmPartition_one {m n : ℕ} (π : MultiDimPartition m n) :
    symmPartition (1 : Equiv.Perm (Fin (m + 1))) π = π := by
  ext c
  simp

/-- Action of `symmPartition` is compatible with multiplication in $S_{m+1}$. -/
theorem symmPartition_mul {m n : ℕ} (σ τ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) :
    symmPartition (σ * τ) π = symmPartition σ (symmPartition τ π) := by
  ext c
  simp [Equiv.Perm.mul_apply]

/-- Every involution `σ * σ = 1` in $S_{m+1}$ induces an involution `symmPartition σ`. -/
theorem symmPartition_involutive {m n : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hσ : σ * σ = 1) :
    Function.Involutive (symmPartition (m := m) (n := n) σ) := by
  intro π
  rw [← symmPartition_mul, hσ, symmPartition_one]

/-- A partition $\pi$ is **$\sigma$-self-symmetric** if $\pi = \mathrm{sym}_\sigma(\pi)$. -/
def IsSelfSymmetric {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n) :
    Prop :=
  π = symmPartition σ π

/-- Definitional characterization of `IsSelfSymmetric`. -/
theorem isSelfSymmetric_def {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) :
    IsSelfSymmetric σ π ↔ π = symmPartition σ π :=
  Iff.rfl

end Papers.arxiv_2310_10474
