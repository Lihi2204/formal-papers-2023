module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.NonconsecutiveSubset
public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.Combinatorics.ParkingFunction.UnitInterval
public import Mathlib.Data.Fintype.Perm

/-!
# Core Definitions for `arxiv-2306.14734`

Core definitions for Fubini rankings, unit Fubini rankings, tie operators $\delta_i$ and
$\delta_I$, outcome fibers, and Boolean intervals in the right weak order of $\mathfrak{S}_n$.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics TauCeti TauCeti.BraidGroup

universe u

/-! ### Fubini rankings and unit Fubini rankings -/

/-- A tuple `r : Fin n → Fin n` is a *Fubini ranking* if each competitor's 0-indexed rank `r i`
equals the number of competitors strictly ahead of `i`. -/
def IsFubiniRanking {n : ℕ} (r : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, (r i : ℕ) = (Finset.univ.filter fun j : Fin n ↦ r j < r i).card

/-- Definitional unfolding of `IsFubiniRanking`. -/
theorem isFubiniRanking_def {n : ℕ} (r : Fin n → Fin n) :
    IsFubiniRanking r =
      ∀ i : Fin n, (r i : ℕ) = (Finset.univ.filter fun j : Fin n ↦ r j < r i).card := (rfl)

/-- Characterization of `IsFubiniRanking`. -/
theorem isFubiniRanking_iff {n : ℕ} {r : Fin n → Fin n} :
    IsFubiniRanking r ↔
      ∀ i : Fin n, (r i : ℕ) = (Finset.univ.filter fun j : Fin n ↦ r j < r i).card := Iff.rfl

/-- Decidability instance for `IsFubiniRanking`. -/
instance instDecidableIsFubiniRanking {n : ℕ} (r : Fin n → Fin n) :
    Decidable (IsFubiniRanking r) :=
  decidable_of_iff
    (∀ i : Fin n, (r i : ℕ) = (Finset.univ.filter fun j : Fin n ↦ r j < r i).card)
    isFubiniRanking_iff.symm

/-- The finset of all Fubini rankings of length `n`. -/
def fubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsFubiniRanking

/-- Definitional unfolding of `fubiniRankings`. -/
theorem fubiniRankings_def (n : ℕ) :
    fubiniRankings n = Finset.univ.filter IsFubiniRanking := (rfl)

/-- Membership characterization for `fubiniRankings`. -/
@[simp, grind =]
theorem mem_fubiniRankings {n : ℕ} {r : Fin n → Fin n} :
    r ∈ fubiniRankings n ↔ IsFubiniRanking r := by simp [fubiniRankings]

/-- A tuple `α : Fin n → Fin n` is a *unit Fubini ranking* if it is both a Fubini ranking and a
unit interval parking function. -/
def IsUnitFubiniRanking {n : ℕ} (α : Fin n → Fin n) : Prop :=
  IsFubiniRanking α ∧ IsUnitIntervalParkingFunction α

/-- Definitional unfolding of `IsUnitFubiniRanking`. -/
theorem isUnitFubiniRanking_def {n : ℕ} (α : Fin n → Fin n) :
    IsUnitFubiniRanking α = (IsFubiniRanking α ∧ IsUnitIntervalParkingFunction α) := (rfl)

/-- Characterization of `IsUnitFubiniRanking`. -/
theorem isUnitFubiniRanking_iff {n : ℕ} {α : Fin n → Fin n} :
    IsUnitFubiniRanking α ↔ IsFubiniRanking α ∧ IsUnitIntervalParkingFunction α := Iff.rfl

/-- Underlying Fubini ranking property of a unit Fubini ranking. -/
theorem IsUnitFubiniRanking.isFubiniRanking {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α) : IsFubiniRanking α := hα.1

/-- Underlying unit interval parking function property of a unit Fubini ranking. -/
theorem IsUnitFubiniRanking.isUnitIntervalParkingFunction {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α) : IsUnitIntervalParkingFunction α := hα.2

/-- Decidability instance for `IsUnitFubiniRanking`. -/
instance instDecidableIsUnitFubiniRanking {n : ℕ} (α : Fin n → Fin n) :
    Decidable (IsUnitFubiniRanking α) :=
  decidable_of_iff (IsFubiniRanking α ∧ IsUnitIntervalParkingFunction α)
    isUnitFubiniRanking_iff.symm

/-- The finset of all unit Fubini rankings of length `n`. -/
def unitFubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsUnitFubiniRanking

/-- Definitional unfolding of `unitFubiniRankings`. -/
theorem unitFubiniRankings_def (n : ℕ) :
    unitFubiniRankings n = Finset.univ.filter IsUnitFubiniRanking := (rfl)

/-- Membership characterization for `unitFubiniRankings`. -/
@[simp, grind =]
theorem mem_unitFubiniRankings {n : ℕ} {α : Fin n → Fin n} :
    α ∈ unitFubiniRankings n ↔ IsUnitFubiniRanking α := by simp [unitFubiniRankings]

/-- `unitFubiniRankings n` equals `fubiniRankings n ∩ unitIntervalParkingFunctions n`. -/
theorem unitFubiniRankings_eq_inter (n : ℕ) :
    unitFubiniRankings n = fubiniRankings n ∩ unitIntervalParkingFunctions n := by
  ext α
  simp only [mem_unitFubiniRankings, Finset.mem_inter, mem_fubiniRankings,
    mem_unitIntervalParkingFunctions, isUnitFubiniRanking_iff]

/-! ### Ascents, descents, Boolean posets, and nonconsecutive reflections -/

/-- The ascent set of `σ : Equiv.Perm (Fin n)`: indices `j : Fin (n - 1)` with
`σ (strand j) < σ (strandSucc j)`. -/
def ascentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun j ↦ σ (strand j) < σ (strandSucc j)

/-- Definitional unfolding of `ascentSet`. -/
theorem ascentSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ascentSet σ = Finset.univ.filter fun j ↦ σ (strand j) < σ (strandSucc j) := (rfl)

/-- The ascent number `(ascentSet σ).card` of `σ`. -/
def ascentNum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := (ascentSet σ).card

/-- Definitional unfolding of `ascentNum`. -/
theorem ascentNum_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ascentNum σ = (ascentSet σ).card := (rfl)

/-- The descent set of `σ : Equiv.Perm (Fin n)`: indices `j : Fin (n - 1)` with
`σ (strandSucc j) < σ (strand j)`. -/
def descentSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun j ↦ σ (strandSucc j) < σ (strand j)

/-- Definitional unfolding of `descentSet`. -/
theorem descentSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    descentSet σ = Finset.univ.filter fun j ↦ σ (strandSucc j) < σ (strand j) := (rfl)

/-- The descent number `(descentSet σ).card` of `σ`. -/
def descentNum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := (descentSet σ).card

/-- Definitional unfolding of `descentNum`. -/
theorem descentNum_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    descentNum σ = (descentSet σ).card := (rfl)

/-- Membership in `ascentSet σ` means `σ (strand j) < σ (strandSucc j)`. -/
@[simp, grind =]
theorem mem_ascentSet {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin (n - 1)} :
    j ∈ ascentSet σ ↔ σ (strand j) < σ (strandSucc j) := by simp [ascentSet]

/-- Membership in `descentSet σ` means `σ (strandSucc j) < σ (strand j)`. -/
@[simp, grind =]
theorem mem_descentSet {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : Fin (n - 1)} :
    j ∈ descentSet σ ↔ σ (strandSucc j) < σ (strand j) := by simp [descentSet]

/-- A partial order `P` is a Boolean poset if it is order-isomorphic to `Set I` ordered by
inclusion for some index type `I`. -/
def IsBooleanPoset (P : Type u) [PartialOrder P] : Prop :=
  ∃ I : Type u, Nonempty (P ≃o Set I)

/-- Definitional unfolding of `IsBooleanPoset`. -/
theorem isBooleanPoset_def (P : Type u) [PartialOrder P] :
    IsBooleanPoset P = ∃ I : Type u, Nonempty (P ≃o Set I) := (rfl)

/-- A partial order `P` is a Boolean poset of rank `k` if it is order-isomorphic to `Finset (Fin k)`
ordered by inclusion. -/
def IsBooleanPosetOfRank (P : Type*) [PartialOrder P] (k : ℕ) : Prop :=
  Nonempty (P ≃o Finset (Fin k))

/-- Definitional unfolding of `IsBooleanPosetOfRank`. -/
theorem isBooleanPosetOfRank_def (P : Type*) [PartialOrder P] (k : ℕ) :
    IsBooleanPosetOfRank P k = Nonempty (P ≃o Finset (Fin k)) := (rfl)

/-- A finset `I : Finset (Fin m)` is nonconsecutive if its natural-number image has no adjacent
elements. -/
def IsNonconsecutive {m : ℕ} (I : Finset (Fin m)) : Prop :=
  (I.image Fin.val).IsNonconsecutive

/-- Definitional unfolding of `IsNonconsecutive`. -/
theorem isNonconsecutive_def {m : ℕ} (I : Finset (Fin m)) :
    IsNonconsecutive I = (I.image Fin.val).IsNonconsecutive := (rfl)

/-- Pairwise non-adjacency characterization of `IsNonconsecutive`. -/
theorem isNonconsecutive_iff {m : ℕ} {I : Finset (Fin m)} :
    IsNonconsecutive I ↔
      ∀ ⦃i j : Fin m⦄, i ∈ I → j ∈ I → i ≠ j →
        (i : ℕ) + 1 ≠ (j : ℕ) ∧ (j : ℕ) + 1 ≠ (i : ℕ) := by
  rw [isNonconsecutive_def, Finset.isNonconsecutive_iff_forall_ne]
  constructor
  · intro h i j hi hj _
    exact ⟨h _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj),
      fun hji ↦ h _ (Finset.mem_image_of_mem _ hj) _ (Finset.mem_image_of_mem _ hi) hji⟩
  · rintro h a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact (h hi hj (fun heq ↦ by subst heq; exact absurd hab (by omega))).1 hab

/-- Computable decidability of `IsNonconsecutive`. -/
instance instDecidableIsNonconsecutive {m : ℕ} (I : Finset (Fin m)) :
    Decidable (IsNonconsecutive I) :=
  inferInstanceAs (Decidable (I.image Fin.val).IsNonconsecutive)

/-- The product of adjacent transpositions indexed by `I : Finset (Fin (n - 1))` in increasing
order. -/
def simpleSetProd {n : ℕ} (I : Finset (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  ((I.sort (· ≤ ·)).map transposition).prod

/-- Definitional unfolding of `simpleSetProd`. -/
theorem simpleSetProd_def {n : ℕ} (I : Finset (Fin (n - 1))) :
    simpleSetProd I = ((I.sort (· ≤ ·)).map transposition).prod := (rfl)

/-- `(v, w)` forms a Boolean interval in the right weak order on `Equiv.Perm (Fin n)` when
`v ≤_R w` and the closed interval `[v, w]_R` is a Boolean poset. -/
def IsWeakBooleanInterval {n : ℕ} (v w : Equiv.Perm (Fin n)) : Prop :=
  (permCoxeterSystem n).RightWeakLE v w ∧
    IsBooleanPoset (Set.Icc
      (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) v)
      (CoxeterSystem.RightWeak.ofElem w))

/-- Definitional unfolding of `IsWeakBooleanInterval`. -/
theorem isWeakBooleanInterval_def {n : ℕ} (v w : Equiv.Perm (Fin n)) :
    IsWeakBooleanInterval v w =
      ((permCoxeterSystem n).RightWeakLE v w ∧
        IsBooleanPoset (Set.Icc
          (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) v)
          (CoxeterSystem.RightWeak.ofElem w))) := (rfl)

/-- `(v, w)` forms a Boolean interval of rank `k` in the right weak order on `Equiv.Perm (Fin n)`
when `v ≤_R w` and `[v, w]_R` is a Boolean poset of rank `k`. -/
def IsWeakBooleanIntervalOfRank {n : ℕ} (k : ℕ) (v w : Equiv.Perm (Fin n)) : Prop :=
  (permCoxeterSystem n).RightWeakLE v w ∧
    IsBooleanPosetOfRank (Set.Icc
      (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) v)
      (CoxeterSystem.RightWeak.ofElem w)) k

/-- Definitional unfolding of `IsWeakBooleanIntervalOfRank`. -/
theorem isWeakBooleanIntervalOfRank_def {n : ℕ} (k : ℕ) (v w : Equiv.Perm (Fin n)) :
    IsWeakBooleanIntervalOfRank k v w =
      ((permCoxeterSystem n).RightWeakLE v w ∧
        IsBooleanPosetOfRank (Set.Icc
          (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) v)
          (CoxeterSystem.RightWeak.ofElem w)) k) := (rfl)

/-! ### Inequality bound, tie operators, and outcome fibers -/

/-- Lower-bound sequence `c_k` (0-indexed) in the inequality characterization of unit Fubini
rankings on weakly increasing tuples `α' : Fin n → Fin n`. -/
def ufrLowerBound {n : ℕ} (α' : Fin n → Fin n) (k : Fin n) : ℕ :=
  if k.1 = 0 then 0
  else if (α' ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℕ) + 2 = k.1 then k.1
  else k.1 - 1

/-- Definitional unfolding of `ufrLowerBound`. -/
theorem ufrLowerBound_def {n : ℕ} (α' : Fin n → Fin n) (k : Fin n) :
    ufrLowerBound α' k =
      if k.1 = 0 then 0
      else if (α' ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℕ) + 2 = k.1 then
        k.1
      else k.1 - 1 := (rfl)

/-- Single-index tie-forming operator `δ_i` on `Fin n → Fin n`. -/
def ufrDelta {n : ℕ} (i : Fin (n - 1)) (α : Fin n → Fin n) : Fin n → Fin n :=
  if (∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount α p = 2) ∨
      prefCount α (strand i) = 2 ∨ prefCount α (strandSucc i) = 2 then
    α
  else
    fun k ↦ if α k = strandSucc i then strand i else α k

/-- Definitional unfolding of `ufrDelta`. -/
theorem ufrDelta_def {n : ℕ} (i : Fin (n - 1)) (α : Fin n → Fin n) :
    ufrDelta i α =
      if (∃ p : Fin n, p.1 + 1 = i.1 ∧ prefCount α p = 2) ∨
          prefCount α (strand i) = 2 ∨ prefCount α (strandSucc i) = 2 then
        α
      else
        fun k ↦ if α k = strandSucc i then strand i else α k := (rfl)

/-- Subset-indexed tie-forming operator `δ_I`, defined by folding `ufrDelta` over `I` in
increasing order. -/
def ufrDeltaSet {n : ℕ} (I : Finset (Fin (n - 1))) (α : Fin n → Fin n) : Fin n → Fin n :=
  (I.sort (· ≤ ·)).foldr ufrDelta α

/-- Definitional unfolding of `ufrDeltaSet`. -/
theorem ufrDeltaSet_def {n : ℕ} (I : Finset (Fin (n - 1))) (α : Fin n → Fin n) :
    ufrDeltaSet I α = (I.sort (· ≤ ·)).foldr ufrDelta α := (rfl)

/-- The parking-outcome permutation `O(α) ∈ S_n` associated to `hα : IsUnitFubiniRanking α`,
mapping each parking spot `j` to the car `(ufrParkingOutcome hα) j` that parks there. -/
noncomputable def ufrParkingOutcome {n : ℕ} {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α) :
    Equiv.Perm (Fin n) :=
  (Combinatorics.parkingOutcome hα.isUnitIntervalParkingFunction.isParkingFunction)⁻¹

/-- Definitional unfolding of `ufrParkingOutcome`. -/
theorem ufrParkingOutcome_def {n : ℕ} {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α) :
    ufrParkingOutcome hα =
      (Combinatorics.parkingOutcome hα.isUnitIntervalParkingFunction.isParkingFunction)⁻¹ :=
  (rfl)

/-- The outcome map `O : unitFubiniRankings n → Equiv.Perm (Fin n)`. -/
noncomputable def ufrOutcome (n : ℕ) (α : unitFubiniRankings n) : Equiv.Perm (Fin n) :=
  ufrParkingOutcome (mem_unitFubiniRankings.mp α.2)

/-- Definitional unfolding of `ufrOutcome`. -/
theorem ufrOutcome_def (n : ℕ) (α : unitFubiniRankings n) :
    ufrOutcome n α = ufrParkingOutcome (mem_unitFubiniRankings.mp α.2) := (rfl)

/-- The fiber `O⁻¹(π) ⊆ UFR_n` of unit Fubini rankings with parking outcome `π`. -/
noncomputable def ufrFiber {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n → Fin n) :=
  (unitFubiniRankings n).filter fun α ↦
    if h : IsUnitFubiniRanking α then ufrParkingOutcome h = π else False

/-- Definitional unfolding of `ufrFiber`. -/
theorem ufrFiber_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ufrFiber π =
      (unitFubiniRankings n).filter fun α ↦
        if h : IsUnitFubiniRanking α then ufrParkingOutcome h = π else False := (rfl)

end Papers.arxiv_2306_14734
