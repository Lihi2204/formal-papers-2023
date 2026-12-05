module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Nikhil Krishnan, Anoop Thomas, Birenjith
   Sasidharan, "Hierarchical Coded Gradient Aggregation Based on Layered MDS Codes",
   arXiv:2311.14116 (v1), https://arxiv.org/abs/2311.14116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex
public import Papers.arxiv_2311_14116.SystemModel
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered MDS Client Code Construction

This module formalizes the layered MDS client code `𝒞_ν` parameterized by `ν ∈ [n_h - s]`:
combinatorial layer counts `L = choose n_h (ν + s)`, partition count `λ = L * ν`,
subpacketization `b = choose (n_h - 1) (ν + s - 1)`, lexicographic ordering of `(ν + s)`-subsets
of `[n_h]`, layer-to-helper placement and column stacking, MDS submatrix invertibility, and
injectivity of the linear client encoder.

## Main declarations

- `Papers.arxiv_2311_14116.numLayers`, `Papers.arxiv_2311_14116.numPartitions`,
  `Papers.arxiv_2311_14116.subpacketization`: combinatorial layer, fragment, and
  subpacketization parameters `L`, `λ`, and `b`.
- `Papers.arxiv_2311_14116.finsetLexLinearOrder`, `Papers.arxiv_2311_14116.layerSubsets`,
  `Papers.arxiv_2311_14116.layerSet`, `Papers.arxiv_2311_14116.layerElem`,
  `Papers.arxiv_2311_14116.layerPos`: lexicographically ordered `(ν + s)`-subsets
  `ℋ_1, …, ℋ_L` of helper indices and their sorted elements.
- `Papers.arxiv_2311_14116.activeLayers`, `Papers.arxiv_2311_14116.columnLayer`,
  `Papers.arxiv_2311_14116.columnSlot`: column-incidence bijection between `[b]` and active
  layers for each helper `j`.
- `Papers.arxiv_2311_14116.gradientEquiv`, `Papers.arxiv_2311_14116.encodeLayer`,
  `Papers.arxiv_2311_14116.layeredClientCode`: layered MDS client code `𝒞_ν`.
- `Papers.arxiv_2311_14116.mds_submatrix_bijective`,
  `Papers.arxiv_2311_14116.layeredClientCode_injective`: invertibility on any `ν` coordinates
  of a `[ν + s, ν]`-MDS code and 1-to-1 correspondence of `𝒞_ν`.

## Source correspondence

- `arXiv:2311.14116v1`, Section II-A: layered code parameters, Steps 1–3
  (fragmentation and MDS encoding, lexicographic placement in the `L × n_h` array, and column
  compression to `b × n_h`), and 1-to-1 correspondence of the encoding map.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2311_14116

/-- Number of layers `L = choose n_h (ν + s)` in the layered coding scheme. -/
def numLayers (n_h s ν : ℕ) : ℕ :=
  Nat.choose n_h (ν + s)

/-- Unfolding lemma for `numLayers`. -/
theorem numLayers_def (n_h s ν : ℕ) : numLayers n_h s ν = Nat.choose n_h (ν + s) := by rfl

/-- Total number of gradient subvectors `λ = L * ν` per local gradient. -/
def numPartitions (n_h s ν : ℕ) : ℕ :=
  numLayers n_h s ν * ν

/-- Unfolding lemma for `numPartitions`. -/
theorem numPartitions_def (n_h s ν : ℕ) : numPartitions n_h s ν = numLayers n_h s ν * ν := by rfl

/-- Subpacketization level `b = choose (n_h - 1) (ν + s - 1)` transmitted per edge-helper pair. -/
def subpacketization (n_h s ν : ℕ) : ℕ :=
  Nat.choose (n_h - 1) (ν + s - 1)

/-- Unfolding lemma for `subpacketization`. -/
theorem subpacketization_def (n_h s ν : ℕ) :
    subpacketization n_h s ν = Nat.choose (n_h - 1) (ν + s - 1) := by rfl

/-- `numLayers n_h s ν` is strictly positive whenever `ν + s ≤ n_h`. -/
theorem numLayers_pos {n_h s ν : ℕ} (h : ν + s ≤ n_h) : 0 < numLayers n_h s ν :=
  Nat.choose_pos h

/-- `numPartitions n_h s ν` is strictly positive whenever `1 ≤ ν` and `ν + s ≤ n_h`. -/
theorem numPartitions_pos {n_h s ν : ℕ} (hν : 1 ≤ ν) (h : ν + s ≤ n_h) :
    0 < numPartitions n_h s ν :=
  Nat.mul_pos (numLayers_pos h) hν

/-- `subpacketization n_h s ν` is strictly positive whenever `1 ≤ ν + s` and `ν + s ≤ n_h`. -/
theorem subpacketization_pos {n_h s ν : ℕ} (h1 : 1 ≤ ν + s) (h2 : ν + s ≤ n_h) :
    0 < subpacketization n_h s ν := by
  unfold subpacketization
  exact Nat.choose_pos (by omega)

/-- Fundamental binomial absorption identity `n_h * b = L * (ν + s)` for `1 ≤ ν + s ≤ n_h`. -/
theorem mul_subpacketization_eq_numLayers_mul {n_h s ν : ℕ} (h1 : 1 ≤ ν + s) (h2 : ν + s ≤ n_h) :
    n_h * subpacketization n_h s ν = numLayers n_h s ν * (ν + s) := by
  unfold subpacketization numLayers
  have hn : (n_h - 1) + 1 = n_h := by omega
  have hk : (ν + s - 1) + 1 = ν + s := by omega
  have h := Nat.add_one_mul_choose_eq (n_h - 1) (ν + s - 1)
  rwa [hn, hk] at h

/-- Indicator map embedding `Finset (Fin n_h)` into `Lex (Fin n_h → OrderDual Bool)`, inducing the
standard lexicographic ordering on subsets of `Fin n_h` (smaller elements come first). -/
def finsetLexIndicator (n_h : ℕ) (A : Finset (Fin n_h)) : Lex (Fin n_h → OrderDual Bool) :=
  toLex fun i ↦ OrderDual.toDual (decide (i ∈ A))

/-- Injectivity of `finsetLexIndicator`. -/
theorem finsetLexIndicator_injective (n_h : ℕ) :
    Function.Injective (finsetLexIndicator n_h) := by
  intro A B h
  have hfun : (fun i : Fin n_h ↦ decide (i ∈ A)) = fun i ↦ decide (i ∈ B) := by
    ext i
    have hi := congrFun (ofLex.injective h) i
    exact OrderDual.toDual.injective hi
  ext i
  have hi := congrFun hfun i
  simpa using hi

/-- Lexicographic linear order on finite subsets of `Fin n_h`. -/
@[instance_reducible]
noncomputable def finsetLexLinearOrder (n_h : ℕ) : LinearOrder (Finset (Fin n_h)) :=
  LinearOrder.lift' (finsetLexIndicator n_h) (finsetLexIndicator_injective n_h)

/-- Strict inequality in `finsetLexLinearOrder` holds iff at the first index where `A` and `B`
differ, `k ∈ A` and `k ∉ B`. -/
theorem finsetLexLinearOrder_lt_iff {n_h : ℕ} {A B : Finset (Fin n_h)} :
    @LT.lt _ (finsetLexLinearOrder n_h).toLT A B ↔
      ∃ k : Fin n_h, (∀ x : Fin n_h, x < k → (x ∈ A ↔ x ∈ B)) ∧ k ∈ A ∧ k ∉ B := by
  change Pi.Lex (· < ·) (fun {_} x y ↦ x < y) (ofLex (finsetLexIndicator n_h A))
      (ofLex (finsetLexIndicator n_h B)) ↔ _
  constructor
  · rintro ⟨k, hprev, hk⟩
    refine ⟨k, fun x hxk ↦ ?_, ?_⟩
    · have := OrderDual.toDual.injective (hprev x hxk)
      simpa [finsetLexIndicator] using this
    · simp only [finsetLexIndicator, ofLex_toLex, OrderDual.toDual_lt_toDual] at hk
      cases hB : decide (k ∈ B) <;> cases hA : decide (k ∈ A) <;> simp_all [Bool.lt_iff]
  · rintro ⟨k, hprev, hkA, hkB⟩
    refine ⟨k, fun x hxk ↦ ?_, ?_⟩
    · simp [finsetLexIndicator, hprev x hxk]
    · simp [finsetLexIndicator, hkA, hkB]

/-- Collection `ℋ` of all `(ν + s)`-element subsets of `Fin n_h`. -/
def layerSubsets (n_h s ν : ℕ) : Finset (Finset (Fin n_h)) :=
  (Finset.univ : Finset (Fin n_h)).powersetCard (ν + s)

/-- Unfolding lemma for `layerSubsets`. -/
theorem layerSubsets_def (n_h s ν : ℕ) :
    layerSubsets n_h s ν = (Finset.univ : Finset (Fin n_h)).powersetCard (ν + s) := by rfl

/-- Membership characterization for `layerSubsets`. -/
@[simp]
theorem mem_layerSubsets {n_h s ν : ℕ} {H : Finset (Fin n_h)} :
    H ∈ layerSubsets n_h s ν ↔ H.card = ν + s := by
  simp [layerSubsets]

/-- Cardinality of `layerSubsets n_h s ν` is `numLayers n_h s ν`. -/
theorem card_layerSubsets (n_h s ν : ℕ) :
    (layerSubsets n_h s ν).card = numLayers n_h s ν := by
  simp [layerSubsets, numLayers]

/-- Lexicographically ordered enumeration `ℋ_0, …, ℋ_{L-1}` of all `(ν + s)`-element subsets of
`Fin n_h`. -/
noncomputable def layerSet (n_h s ν : ℕ) : Fin (numLayers n_h s ν) → Finset (Fin n_h) :=
  fun ℓ ↦ @Finset.orderEmbOfFin (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
    (layerSubsets n_h s ν) (numLayers n_h s ν) (card_layerSubsets n_h s ν) ℓ

/-- Injectivity of `layerSet`. -/
theorem layerSet_injective (n_h s ν : ℕ) : Function.Injective (layerSet n_h s ν) :=
  (@Finset.orderEmbOfFin (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
    (layerSubsets n_h s ν) (numLayers n_h s ν) (card_layerSubsets n_h s ν)).injective

/-- Each layer subset `ℋ_ℓ` belongs to `layerSubsets n_h s ν`. -/
theorem layerSet_mem_layerSubsets (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) :
    layerSet n_h s ν ℓ ∈ layerSubsets n_h s ν :=
  @Finset.orderEmbOfFin_mem (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
    (layerSubsets n_h s ν) (numLayers n_h s ν) (card_layerSubsets n_h s ν) ℓ

/-- Layer `0` is the lexicographically smallest `(ν + s)`-element subset of `Fin n_h`. -/
theorem layerSet_zero_eq_min' (n_h s ν : ℕ) (h : ν + s ≤ n_h) :
    layerSet n_h s ν ⟨0, numLayers_pos h⟩ =
      @Finset.min' (Finset (Fin n_h)) (finsetLexLinearOrder n_h) (layerSubsets n_h s ν)
        ⟨layerSet n_h s ν ⟨0, numLayers_pos h⟩,
          layerSet_mem_layerSubsets n_h s ν ⟨0, numLayers_pos h⟩⟩ :=
  @Finset.orderEmbOfFin_zero (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
    (layerSubsets n_h s ν) (numLayers n_h s ν) (card_layerSubsets n_h s ν) (numLayers_pos h)

/-- Each layer subset `ℋ_ℓ` has cardinality `ν + s`. -/
theorem card_layerSet (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) :
    (layerSet n_h s ν ℓ).card = ν + s :=
  (Finset.mem_powersetCard.mp (layerSet_mem_layerSubsets n_h s ν ℓ)).2

/-- Every `(ν + s)`-element subset of `Fin n_h` appears as `layerSet n_h s ν ℓ` for a unique
layer `ℓ`. -/
theorem exists_layerSet_eq {n_h s ν : ℕ} {H : Finset (Fin n_h)} (hH : H.card = ν + s) :
    ∃ ℓ : Fin (numLayers n_h s ν), layerSet n_h s ν ℓ = H := by
  have hmem : H ∈ layerSubsets n_h s ν :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ H, hH⟩
  have hrange :
      Set.range (layerSet n_h s ν) = (layerSubsets n_h s ν : Set (Finset (Fin n_h))) :=
    @Finset.range_orderEmbOfFin (Finset (Fin n_h)) (finsetLexLinearOrder n_h)
      (layerSubsets n_h s ν) (numLayers n_h s ν) (card_layerSubsets n_h s ν)
  have hx : H ∈ Set.range (layerSet n_h s ν) := by
    rw [hrange]
    exact hmem
  exact hx

/-- Strictly increasing enumeration `ℋ_{ℓ,0} < ⋯ < ℋ_{ℓ,ν+s-1}` of the elements of `ℋ_ℓ`. -/
noncomputable def layerElem (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) :
    Fin (ν + s) ↪o Fin n_h :=
  (layerSet n_h s ν ℓ).orderEmbOfFin (card_layerSet n_h s ν ℓ)

/-- Every element of `layerElem n_h s ν ℓ` belongs to `layerSet n_h s ν ℓ`. -/
theorem layerElem_mem (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) (r : Fin (ν + s)) :
    layerElem n_h s ν ℓ r ∈ layerSet n_h s ν ℓ :=
  Finset.orderEmbOfFin_mem (layerSet n_h s ν ℓ) (card_layerSet n_h s ν ℓ) r

/-- Any `j ∈ layerSet n_h s ν ℓ` lies in the range of `layerElem n_h s ν ℓ`. -/
theorem mem_range_layerElem (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) (j : Fin n_h)
    (hj : j ∈ layerSet n_h s ν ℓ) :
    j ∈ Set.range (layerElem n_h s ν ℓ) := by
  have hrange : Set.range (layerElem n_h s ν ℓ) = (layerSet n_h s ν ℓ : Set (Fin n_h)) :=
    Finset.range_orderEmbOfFin (layerSet n_h s ν ℓ) (card_layerSet n_h s ν ℓ)
  rw [hrange]
  exact hj

/-- Position `r ∈ Fin (ν + s)` of helper `j ∈ ℋ_ℓ` inside the sorted subset `ℋ_ℓ`. -/
noncomputable def layerPos (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) (j : Fin n_h)
    (hj : j ∈ layerSet n_h s ν ℓ) : Fin (ν + s) :=
  Classical.choose (mem_range_layerElem n_h s ν ℓ j hj)

/-- `layerElem n_h s ν ℓ (layerPos n_h s ν ℓ j hj) = j`. -/
@[simp]
theorem layerElem_layerPos (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) (j : Fin n_h)
    (hj : j ∈ layerSet n_h s ν ℓ) :
    layerElem n_h s ν ℓ (layerPos n_h s ν ℓ j hj) = j :=
  Classical.choose_spec (mem_range_layerElem n_h s ν ℓ j hj)

/-- `layerPos` is inverse to `layerElem`. -/
@[simp]
theorem layerPos_layerElem (n_h s ν : ℕ) (ℓ : Fin (numLayers n_h s ν)) (r : Fin (ν + s)) :
    layerPos n_h s ν ℓ (layerElem n_h s ν ℓ r) (layerElem_mem n_h s ν ℓ r) = r :=
  (layerElem n_h s ν ℓ).injective (layerElem_layerPos n_h s ν ℓ _ _)

/-- Set of layers `ℓ` in which helper `j` participates (`j ∈ ℋ_ℓ`). -/
noncomputable def activeLayers (n_h s ν : ℕ) (j : Fin n_h) : Finset (Fin (numLayers n_h s ν)) :=
  Finset.univ.filter fun ℓ ↦ j ∈ layerSet n_h s ν ℓ

/-- Membership characterization for `activeLayers`. -/
@[simp]
theorem mem_activeLayers {n_h s ν : ℕ} {j : Fin n_h} {ℓ : Fin (numLayers n_h s ν)} :
    ℓ ∈ activeLayers n_h s ν j ↔ j ∈ layerSet n_h s ν ℓ := by
  simp [activeLayers]

/-- Each helper column `j` is active in precisely `b = choose (n_h - 1) (ν + s - 1)` layers. -/
theorem card_activeLayers (n_h s ν : ℕ) (h1 : 1 ≤ ν + s) (j : Fin n_h) :
    (activeLayers n_h s ν j).card = subpacketization n_h s ν := by
  have hbij :
      (activeLayers n_h s ν j).card =
        ((Finset.univ.erase j : Finset (Fin n_h)).powersetCard (ν + s - 1)).card := by
    refine Finset.card_bij (fun ℓ _ ↦ (layerSet n_h s ν ℓ).erase j) ?_ ?_ ?_
    · intro ℓ hℓ
      have hj : j ∈ layerSet n_h s ν ℓ := mem_activeLayers.mp hℓ
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hj, card_layerSet]
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      have hj₁ : j ∈ layerSet n_h s ν ℓ₁ := mem_activeLayers.mp hℓ₁
      have hj₂ : j ∈ layerSet n_h s ν ℓ₂ := mem_activeLayers.mp hℓ₂
      apply layerSet_injective n_h s ν
      calc
        layerSet n_h s ν ℓ₁ = insert j ((layerSet n_h s ν ℓ₁).erase j) :=
          (Finset.insert_erase hj₁).symm
        _ = insert j ((layerSet n_h s ν ℓ₂).erase j) := by rw [heq]
        _ = layerSet n_h s ν ℓ₂ := Finset.insert_erase hj₂
    · intro T hT
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
      have hjT : j ∉ T := fun hj ↦ (Finset.mem_erase.mp (hTsub hj)).1 rfl
      have hcard' : (insert j T).card = ν + s := by
        rw [Finset.card_insert_of_notMem hjT, hTcard]
        omega
      obtain ⟨ℓ, hℓ⟩ := exists_layerSet_eq (n_h := n_h) (s := s) (ν := ν) hcard'
      refine ⟨ℓ, ?_, ?_⟩
      · rw [mem_activeLayers, hℓ]
        exact Finset.mem_insert_self j T
      · rw [hℓ]
        exact Finset.erase_insert hjT
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- Increasing enumeration of the `b` active layers for helper column `j`. -/
noncomputable def columnLayer (n_h s ν : ℕ) (h1 : 1 ≤ ν + s) (j : Fin n_h) :
    Fin (subpacketization n_h s ν) ↪o Fin (numLayers n_h s ν) :=
  (activeLayers n_h s ν j).orderEmbOfFin (card_activeLayers n_h s ν h1 j)

/-- Every layer enumerated by `columnLayer` contains helper `j`. -/
theorem mem_layerSet_columnLayer (n_h s ν : ℕ) (h1 : 1 ≤ ν + s)
    (j : Fin n_h) (row : Fin (subpacketization n_h s ν)) :
    j ∈ layerSet n_h s ν (columnLayer n_h s ν h1 j row) := by
  have hmem := Finset.orderEmbOfFin_mem
    (activeLayers n_h s ν j) (card_activeLayers n_h s ν h1 j) row
  exact mem_activeLayers.mp hmem

/-- Any active layer `ℓ` with `j ∈ layerSet n_h s ν ℓ` lies in the range of `columnLayer`. -/
theorem mem_range_columnLayer (n_h s ν : ℕ) (h1 : 1 ≤ ν + s)
    (ℓ : Fin (numLayers n_h s ν)) (j : Fin n_h) (hj : j ∈ layerSet n_h s ν ℓ) :
    ℓ ∈ Set.range (columnLayer n_h s ν h1 j) := by
  have hrange :
      Set.range (columnLayer n_h s ν h1 j) =
        (activeLayers n_h s ν j : Set (Fin (numLayers n_h s ν))) :=
    Finset.range_orderEmbOfFin (activeLayers n_h s ν j) (card_activeLayers n_h s ν h1 j)
  rw [hrange]
  exact mem_activeLayers.mpr hj

/-- Compressed column index `row ∈ Fin b` corresponding to an active layer `ℓ` with `j ∈ ℋ_ℓ`. -/
noncomputable def columnSlot (n_h s ν : ℕ) (h1 : 1 ≤ ν + s)
    (ℓ : Fin (numLayers n_h s ν)) (j : Fin n_h) (hj : j ∈ layerSet n_h s ν ℓ) :
    Fin (subpacketization n_h s ν) :=
  Classical.choose (mem_range_columnLayer n_h s ν h1 ℓ j hj)

/-- `columnLayer` recovers `ℓ` at `columnSlot`. -/
@[simp]
theorem columnLayer_columnSlot (n_h s ν : ℕ) (h1 : 1 ≤ ν + s)
    (ℓ : Fin (numLayers n_h s ν)) (j : Fin n_h) (hj : j ∈ layerSet n_h s ν ℓ) :
    columnLayer n_h s ν h1 j (columnSlot n_h s ν h1 ℓ j hj) = ℓ :=
  Classical.choose_spec (mem_range_columnLayer n_h s ν h1 ℓ j hj)

/-- Index equivalence identifying `(Fin (numLayers n_h s ν) × Fin ν) × Fin d` with `Fin p`
when `p = numPartitions n_h s ν * d`. -/
def partitionIndexEquiv {p n_h s ν d : ℕ} (hp : p = numPartitions n_h s ν * d) :
    (Fin (numLayers n_h s ν) × Fin ν) × Fin d ≃ Fin p :=
  ((finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv).trans
    (finCongr hp).symm

/-- Linear isomorphism partitioning a local gradient vector `g ∈ F^p` (`p = L * ν * d`) into
`L × ν` fragments in the alphabet `F^d`. -/
def gradientEquiv {F : Type*} [Semiring F] {p n_h s ν d : ℕ}
    (hp : p = numPartitions n_h s ν * d) :
    (Fin p → F) ≃ₗ[F] (Fin (numLayers n_h s ν) → Fin ν → Alphabet F d) where
  toFun g ℓ m a := g (partitionIndexEquiv hp ((ℓ, m), a))
  invFun h idx :=
    let q := (partitionIndexEquiv hp).symm idx
    h q.1.1 q.1.2 q.2
  left_inv g := by
    ext idx
    simp
  right_inv h := by
    ext ℓ m a
    simp
  map_add' g₁ g₂ := by
    ext ℓ m a
    rfl
  map_smul' c g := by
    ext ℓ m a
    rfl

/-- Single-layer MDS encoding map sending `ν` input fragments in `F^d` to `ν + s` coded fragments
in `F^d` via right multiplication by the `ν × (ν + s)` generator matrix `G`. -/
def encodeLayer {F : Type*} [Semiring F] {ν s d : ℕ}
    (G : Matrix (Fin ν) (Fin (ν + s)) F) (g_l : Fin ν → Alphabet F d) :
    Fin (ν + s) → Alphabet F d :=
  fun r a ↦ ((fun m ↦ g_l m a) ᵥ* G) r

/-- Coordinate evaluation of `encodeLayer`. -/
@[simp]
theorem encodeLayer_apply {F : Type*} [Semiring F] {ν s d : ℕ}
    (G : Matrix (Fin ν) (Fin (ν + s)) F) (g_l : Fin ν → Alphabet F d)
    (r : Fin (ν + s)) (a : Fin d) :
    encodeLayer G g_l r a = ∑ m : Fin ν, g_l m a * G m r := by
  simp [encodeLayer, Matrix.vecMul, dotProduct]

/-- `F`-linear map realizing the layered MDS client code `𝒞_ν`: partitions `g ∈ F^p` into `L × ν`
subvectors, encodes each layer `ℓ` with `G`, places outputs into `ℋ_ℓ`, and compresses each
helper column to `b` symbols. -/
noncomputable def layeredClientCode {F : Type*} [Semiring F] {p n_h s ν d : ℕ}
    (h1 : 1 ≤ ν + s) (hp : p = numPartitions n_h s ν * d)
    (G : Matrix (Fin ν) (Fin (ν + s)) F) :
    ClientCode F p n_h d (subpacketization n_h s ν) where
  toFun g j row :=
    let ℓ := columnLayer n_h s ν h1 j row
    let hj := mem_layerSet_columnLayer n_h s ν h1 j row
    encodeLayer G (gradientEquiv hp g ℓ) (layerPos n_h s ν ℓ j hj)
  map_add' g₁ g₂ := by
    ext j row a
    simp [encodeLayer_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    ext j row a
    simp [encodeLayer_apply, mul_assoc, Finset.mul_sum]

private theorem layerPos_congr {n_h s ν : ℕ} {ℓ₁ ℓ₂ : Fin (numLayers n_h s ν)}
    (hℓ : ℓ₁ = ℓ₂) (j : Fin n_h) (hj₁ : j ∈ layerSet n_h s ν ℓ₁)
    (hj₂ : j ∈ layerSet n_h s ν ℓ₂) :
    layerPos n_h s ν ℓ₁ j hj₁ = layerPos n_h s ν ℓ₂ j hj₂ := by
  subst hℓ
  rfl

/-- Evaluation of `layeredClientCode` at the compressed row corresponding to an active layer `ℓ`. -/
@[simp]
theorem layeredClientCode_apply_columnSlot {F : Type*} [Semiring F] {p n_h s ν d : ℕ}
    (h1 : 1 ≤ ν + s) (hp : p = numPartitions n_h s ν * d)
    (G : Matrix (Fin ν) (Fin (ν + s)) F) (g : Fin p → F)
    (ℓ : Fin (numLayers n_h s ν)) (j : Fin n_h) (hj : j ∈ layerSet n_h s ν ℓ) :
    layeredClientCode h1 hp G g j (columnSlot n_h s ν h1 ℓ j hj) =
      encodeLayer G (gradientEquiv hp g ℓ) (layerPos n_h s ν ℓ j hj) := by
  have hℓ : columnLayer n_h s ν h1 j (columnSlot n_h s ν h1 ℓ j hj) = ℓ :=
    columnLayer_columnSlot n_h s ν h1 ℓ j hj
  dsimp [layeredClientCode]
  rw [layerPos_congr hℓ j _ hj, hℓ]

/-- **MDS submatrix invertibility**: if `G ∈ F^{ν × (ν + s)}` is a full-row-rank generator matrix of
a `[ν + s, ν]`-MDS code `C_MDS`, then for every `ν`-element subset `S ⊆ Fin (ν + s)`, the
coordinate restriction `u ↦ (u ᵥ* G)|_S` is bijective. -/
theorem mds_submatrix_bijective {F : Type*} [Field F] [DecidableEq F] {ν s : ℕ}
    {C_MDS : TauCeti.LinearCode F (Fin (ν + s))} (hMDS : TauCeti.IsMDS C_MDS)
    {G : Matrix (Fin ν) (Fin (ν + s)) F} (hG : C_MDS.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row)
    {S : Finset (Fin (ν + s))} (hS : S.card = ν) :
    Function.Bijective (fun (u : Fin ν → F) (r : S) ↦ (u ᵥ* G) r.1) := by
  have hdim : Module.finrank F C_MDS = ν := by
    have hcard :=
      TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
    simpa [Fintype.card_fin] using hcard.symm
  have hcol_li : LinearIndepOn F G.col (S : Set (Fin (ν + s))) := by
    have hiff :=
      TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hMDS.ne_bot hG hli
    exact hiff.mp hMDS (S : Set (Fin (ν + s))) (by rw [Set.ncard_coe_finset, hS, hdim])
  let M : Matrix (Fin ν) S F := G.submatrix id Subtype.val
  have hM_col : LinearIndependent F Mᵀ.row := hcol_li
  have hM_rank : M.rank = ν := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card hM_col, Fintype.card_coe, hS]
  have hM_range : LinearMap.range M.vecMulLinear = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.generatedBy_def, Matrix.generatedBy_eq_span_rows,
      ← Matrix.rank_eq_finrank_span_row, hM_rank, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hS]
  have hM_surj : Function.Surjective M.vecMulLinear := LinearMap.range_eq_top.mp hM_range
  have hfin : Module.finrank F (Fin ν → F) = Module.finrank F (S → F) := by
    simp [hS]
  have hM_inj : Function.Injective M.vecMulLinear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hM_surj
  exact ⟨hM_inj, hM_surj⟩

/-- **1-to-1 correspondence of `𝒞_ν`** (Section II-A): when `1 ≤ ν` and `G` is a full-row-rank
generator matrix of a `[ν + s, ν]`-MDS code, the layered client encoding `layeredClientCode` is
injective. -/
theorem layeredClientCode_injective {F : Type*} [Field F] [DecidableEq F] {p n_h s ν d : ℕ}
    (hν : 1 ≤ ν) (hp : p = numPartitions n_h s ν * d)
    {C_MDS : TauCeti.LinearCode F (Fin (ν + s))} (hMDS : TauCeti.IsMDS C_MDS)
    {G : Matrix (Fin ν) (Fin (ν + s)) F} (hG : C_MDS.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) :
    Function.Injective (layeredClientCode (by omega : 1 ≤ ν + s) hp G) := by
  intro g₁ g₂ hcode
  apply (gradientEquiv hp).injective
  ext ℓ m a
  let S : Finset (Fin (ν + s)) :=
    Finset.univ.image fun k : Fin ν ↦ ⟨k.1, by omega⟩
  have hScard : S.card = ν := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hbij := mds_submatrix_bijective hMDS hG hli hScard
  have hsub_eq :
      (fun (r : S) ↦ ((fun m' ↦ gradientEquiv hp g₁ ℓ m' a) ᵥ* G) r.1) =
        (fun (r : S) ↦ ((fun m' ↦ gradientEquiv hp g₂ ℓ m' a) ᵥ* G) r.1) := by
    ext ⟨r, _⟩
    let j := layerElem n_h s ν ℓ r
    have hj : j ∈ layerSet n_h s ν ℓ := layerElem_mem n_h s ν ℓ r
    have hslot := congrFun (congrFun (congrFun hcode j)
      (columnSlot n_h s ν (by omega) ℓ j hj)) a
    rw [layeredClientCode_apply_columnSlot, layeredClientCode_apply_columnSlot] at hslot
    simpa [j, encodeLayer] using hslot
  exact congrFun (hbij.1 hsub_eq) m

end Papers.arxiv_2311_14116
