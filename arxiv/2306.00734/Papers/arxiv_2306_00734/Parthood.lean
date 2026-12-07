module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron J. Gutknecht, Abdullah Makkeh,
   Michael Wibral, "From Babel to Boole: The Logical Organization of Information
   Decompositions", arXiv:2306.00734 (v2), https://arxiv.org/abs/2306.00734v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import PaperLib.Order.UpperLower.Antichain

/-!
# Parthood Distributions and Redundancy-Based Partial Information Decomposition

This module formalizes Section 2 (`sec:babel_to_boole:mereological_approach`) of Gutknecht,
Makkeh, and Wibral (`arXiv:2306.00734v2`).

## Main declarations

- `ParthoodDist`: parthood distributions `f : Finset ι → Bool` satisfying `f ∅ = false`,
  `f Finset.univ = true`, and monotonicity (`babel_to_boole:axioms`), with accessibility order and
  `DistribLattice`/`BoundedOrder` structure (Equation 9).
- `card_parthoodDist_add_two`, `card_parthoodDist_fin0`–`card_parthoodDist_fin3`: general Dedekind
  count `M(n) - 2` and explicit values `0, 1, 4, 18` for `n = 0, 1, 2, 3`.
- `IsConsistentAtoms`, `twoSource_decomposition_eq`, `redundancyOfSet`,
  `redundancyOfSet_erase_superset`, `redundancyOfSet_singleton`: PID consistency equation
  (Equation 4), two-source equations (Equations 1–3), redundancy from atoms (Equation 5), and
  implied Williams–Beer properties (Equations 6–8).
- `RedundancyAntichain`, `redundancyOrderIso`: `DistribLattice` and `BoundedOrder` on `𝒜`, order
  isomorphism `(𝒜, ⪯) ≃o (ParthoodDist ι, ⊑)` (Equations 10–13), and unique Möbius-inverted atom
  reconstruction `atomsOfRedundancy` with consistency (`atomsOfRedundancy_consistent`).

## Source correspondence

- `main.tex`, Section 1 (Equations 1–3) and Section 2
  (`sec:babel_to_boole:mereological_approach`, lines 105–171), Definition `babel_to_boole:axioms`,
  Equations (4)–(13).

## Formalization Notes

None in Section 2.
-/

namespace Papers.arxiv_2306_00734

open Finset

@[expose] public section

/-- A parthood distribution on a finite source index set `ι` is a monotonic Boolean function
`f : Finset ι → Bool` satisfying `f ∅ = false` and `f Finset.univ = true`
(`babel_to_boole:axioms`). -/
@[ext]
structure ParthoodDist (ι : Type*) [Fintype ι] where
  /-- Indicator of whether the atom is part of the mutual information of source subset `a`. -/
  toFun : Finset ι → Bool
  /-- Empty source collection carries no information (`f(∅) = 0`). -/
  map_empty' : toFun ∅ = false
  /-- Full source collection carries all information (`f({1,...,n}) = 1`). -/
  map_univ' : toFun Finset.univ = true
  /-- Any information in `a` is also in every superset `b ⊇ a`. -/
  monotone' : Monotone toFun

instance {ι : Type*} [Fintype ι] : CoeFun (ParthoodDist ι) (fun _ ↦ Finset ι → Bool) where
  coe := ParthoodDist.toFun

namespace ParthoodDist

section Basic

variable {ι : Type*} [Fintype ι]

/-- Evaluation at the empty set is `false`. -/
@[simp] lemma map_empty (f : ParthoodDist ι) : f ∅ = false := f.map_empty'

/-- Evaluation at `Finset.univ` is `true`. -/
@[simp] lemma map_univ (f : ParthoodDist ι) : f Finset.univ = true := f.map_univ'

/-- Monotonicity of a parthood distribution. -/
lemma monotone (f : ParthoodDist ι) : Monotone f := f.monotone'

/-- If `a ⊆ b` and `f a = true`, then `f b = true`. -/
lemma of_subset {f : ParthoodDist ι} {a b : Finset ι} (hab : a ⊆ b) (ha : f a = true) :
    f b = true := by
  have h := f.monotone hab
  rw [ha] at h
  exact Bool.eq_true_of_true_le h

/-- Contrapositive monotonicity: if `a ⊆ b` and `f b = false`, then `f a = false`. -/
lemma of_subset_false {f : ParthoodDist ι} {a b : Finset ι} (hab : a ⊆ b) (hb : f b = false) :
    f a = false := by
  cases hfa : f a with
  | false => rfl
  | true => exact absurd (of_subset hab hfa) (by simp [hb])

/-- If `f a = true`, then `a` is nonempty. -/
lemma nonempty_of_eq_true {f : ParthoodDist ι} {a : Finset ι} (ha : f a = true) :
    a.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp at ha

/-- If `f a = false`, then `a ≠ Finset.univ`. -/
lemma ne_univ_of_eq_false {f : ParthoodDist ι} {a : Finset ι} (ha : f a = false) :
    a ≠ Finset.univ := by
  rintro rfl
  simp at ha

/-- Definitional equality for `ParthoodDist` via `toFun`. -/
lemma toFun_inj : Function.Injective (ParthoodDist.toFun : ParthoodDist ι → Finset ι → Bool) :=
  fun _ _ h ↦ ParthoodDist.ext h

instance instDecidableEq : DecidableEq (ParthoodDist ι) :=
  Function.Injective.decidableEq toFun_inj

/-- Subtype equivalence realizing `ParthoodDist ι` as a decidable subtype of `Finset ι → Bool`. -/
def subtypeEquiv :
    ParthoodDist ι ≃
      { g : Finset ι → Bool // g ∅ = false ∧ g Finset.univ = true ∧ Monotone g } where
  toFun f := ⟨f.toFun, f.map_empty', f.map_univ', f.monotone'⟩
  invFun g := ⟨g.1, g.2.1, g.2.2.1, g.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [DecidableEq ι] : Fintype (ParthoodDist ι) :=
  Fintype.ofEquiv _ subtypeEquiv.symm

/-- Accessibility ordering `f ⊑ g ↔ ∀ a, g a = true → f a = true` (Equation 9). -/
instance instPartialOrder : PartialOrder (ParthoodDist ι) where
  le f g := ∀ a : Finset ι, g a = true → f a = true
  le_refl _ _ h := h
  le_trans _ _ _ hfg hgh a ha := hfg a (hgh a ha)
  le_antisymm f g hfg hgf := by
    ext a
    cases hfa : f a <;> cases hga : g a
    · rfl
    · exact absurd (hfg a hga) (by simp [hfa])
    · exact absurd (hgf a hfa) (by simp [hga])
    · rfl

/-- Characterization of `f ≤ g` in `ParthoodDist ι`. -/
lemma le_iff {f g : ParthoodDist ι} : f ≤ g ↔ ∀ a : Finset ι, g a = true → f a = true :=
  Iff.rfl

/-- Equivalent characterization of `f ≤ g` via `f a = false → g a = false`. -/
lemma le_iff_false {f g : ParthoodDist ι} : f ≤ g ↔ ∀ a : Finset ι, f a = false → g a = false := by
  constructor
  · intro h a hfa
    cases hga : g a with
    | false => rfl
    | true => exact absurd (h a hga) (by simp [hfa])
  · intro h a hga
    cases hfa : f a with
    | true => rfl
    | false => exact absurd (h a hfa) (by simp [hga])

instance instDecidableLE : DecidableRel (α := ParthoodDist ι) (· ≤ ·) :=
  fun _ _ ↦ Fintype.decidableForallFintype

instance instDecidableLT : DecidableRel (α := ParthoodDist ι) (· < ·) :=
  fun f g ↦ inferInstanceAs (Decidable (f ≤ g ∧ ¬g ≤ f))

instance instLocallyFiniteOrder [DecidableEq ι] : LocallyFiniteOrder (ParthoodDist ι) :=
  Fintype.toLocallyFiniteOrder

/-- Meet `f ⊓ g` in the accessibility lattice `(ParthoodDist ι, ⊑)`: `(f ⊓ g)(a) = f(a) ∨ g(a)`. -/
def inf (f g : ParthoodDist ι) : ParthoodDist ι where
  toFun a := f a || g a
  map_empty' := by simp
  map_univ' := by simp
  monotone' a b hab := by
    simp only [Bool.le_iff_imp, Bool.or_eq_true]
    rintro (h | h)
    · exact Or.inl (f.of_subset hab h)
    · exact Or.inr (g.of_subset hab h)

/-- Join `f ⊔ g` in the accessibility lattice `(ParthoodDist ι, ⊑)`: `(f ⊔ g)(a) = f(a) ∧ g(a)`. -/
def sup (f g : ParthoodDist ι) : ParthoodDist ι where
  toFun a := f a && g a
  map_empty' := by simp
  map_univ' := by simp
  monotone' a b hab := by
    simp only [Bool.le_iff_imp, Bool.and_eq_true]
    rintro ⟨hf, hg⟩
    exact ⟨f.of_subset hab hf, g.of_subset hab hg⟩

instance instDistribLattice : DistribLattice (ParthoodDist ι) where
  inf := inf
  sup := sup
  inf_le_left f g a ha := by simp [inf, ha]
  inf_le_right f g a ha := by simp [inf, ha]
  le_inf f g h hfg hfh a ha := by
    simp only [inf, Bool.or_eq_true] at ha
    exact ha.elim (hfg a) (hfh a)
  le_sup_left f g a ha := by
    simp only [sup, Bool.and_eq_true] at ha
    exact ha.1
  le_sup_right f g a ha := by
    simp only [sup, Bool.and_eq_true] at ha
    exact ha.2
  sup_le f g h hfh hgh a ha := by
    simp only [sup, Bool.and_eq_true]
    exact ⟨hfh a ha, hgh a ha⟩
  le_sup_inf f g h a ha := by
    change (f a && (g a || h a)) = true at ha
    change ((f a && g a) || (f a && h a)) = true
    cases hfa : f a <;> cases hga : g a <;> cases hha : h a <;> simp_all

/-- Pointwise evaluation of meet `f ⊓ g` in `ParthoodDist ι`. -/
@[simp] lemma inf_apply (f g : ParthoodDist ι) (a : Finset ι) : (f ⊓ g) a = (f a || g a) := rfl

/-- Pointwise evaluation of join `f ⊔ g` in `ParthoodDist ι`. -/
@[simp] lemma sup_apply (f g : ParthoodDist ι) (a : Finset ι) : (f ⊔ g) a = (f a && g a) := rfl

end Basic

section Bounded

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Bottom element of `(ParthoodDist ι, ⊑)`: all-way redundancy (`f(a) = 1 ↔ a ≠ ∅`). -/
def allWayRedundancy : ParthoodDist ι where
  toFun a := decide a.Nonempty
  map_empty' := by simp
  map_univ' := by simp
  monotone' _ _ hab h := by
    simp only [decide_eq_true_eq] at h ⊢
    exact h.mono hab

/-- Top element of `(ParthoodDist ι, ⊑)`: all-way synergy (`f(a) = 1 ↔ a = univ`). -/
def allWaySynergy [DecidableEq ι] : ParthoodDist ι where
  toFun a := decide (a = Finset.univ)
  map_empty' := by
    simp only [decide_eq_false_iff_not]
    exact Finset.univ_nonempty.ne_empty.symm
  map_univ' := by simp
  monotone' a b hab h := by
    simp only [decide_eq_true_eq] at h ⊢
    subst h
    exact Finset.eq_univ_iff_forall.mpr fun x ↦ hab (Finset.mem_univ x)

instance instOrderBot : OrderBot (ParthoodDist ι) where
  bot := allWayRedundancy
  bot_le f a ha := by
    simp only [allWayRedundancy, decide_eq_true_eq]
    exact nonempty_of_eq_true ha

instance instOrderTop [DecidableEq ι] : OrderTop (ParthoodDist ι) where
  top := allWaySynergy
  le_top f a ha := by
    simp only [allWaySynergy, decide_eq_true_eq] at ha
    subst ha
    exact f.map_univ

instance instBoundedOrder [DecidableEq ι] : BoundedOrder (ParthoodDist ι) where

/-- Evaluation of `⊥ : ParthoodDist ι`. -/
@[simp] lemma bot_apply (a : Finset ι) : (⊥ : ParthoodDist ι) a = decide a.Nonempty := rfl

/-- Evaluation of `⊤ : ParthoodDist ι`. -/
@[simp] lemma top_apply [DecidableEq ι] (a : Finset ι) :
    (⊤ : ParthoodDist ι) a = decide (a = Finset.univ) := rfl

end Bounded

/-! ### Exact Cardinalities `M(n) - 2` for `n = 0, 1, 2, 3` -/

/-- For `n = 0` sources (`Fin 0`), there are `M(0) - 2 = 0` parthood distributions. -/
theorem card_parthoodDist_fin0 : Fintype.card (ParthoodDist (Fin 0)) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun f ↦ ?_⟩
  have h1 := f.map_empty
  have h2 := f.map_univ
  rw [Subsingleton.elim (Finset.univ : Finset (Fin 0)) ∅, h1] at h2
  cases h2

/-- For `n = 1` source (`Fin 1`), there is `M(1) - 2 = 1` parthood distribution. -/
theorem card_parthoodDist_fin1 : Fintype.card (ParthoodDist (Fin 1)) = 1 := by
  rw [Fintype.card_congr subtypeEquiv]
  decide

/-- For `n = 2` sources (`Fin 2`), there are `M(2) - 2 = 4` parthood distributions. -/
theorem card_parthoodDist_fin2 : Fintype.card (ParthoodDist (Fin 2)) = 4 := by
  rw [Fintype.card_congr subtypeEquiv]
  decide

/-- Compact representation of `ParthoodDist ι` by restricting to proper nonempty subsets,
used to compute the `n = 3` count `M(3) - 2 = 18` efficiently. -/
private def properSubtypeEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ParthoodDist ι ≃
      { h : { s : Finset ι // s ≠ ∅ ∧ s ≠ Finset.univ } → Bool //
        ∀ (a b : { s : Finset ι // s ≠ ∅ ∧ s ≠ Finset.univ }),
          a.1 ⊆ b.1 → h a = true → h b = true } where
  toFun f :=
    ⟨fun s ↦ f s.1, fun a b hab ha ↦ f.of_subset hab ha⟩
  invFun h :=
    { toFun := fun s ↦
        if hs0 : s = ∅ then false
        else if hsu : s = Finset.univ then true
        else h.1 ⟨s, hs0, hsu⟩
      map_empty' := by simp
      map_univ' := by simp [Finset.univ_nonempty.ne_empty]
      monotone' := by
        intro a b hab
        by_cases ha0 : a = ∅
        · simp [ha0]
        by_cases hbu : b = Finset.univ
        · simp [ha0, hbu, Finset.univ_nonempty.ne_empty]
        have hau : a ≠ Finset.univ := fun h' ↦
          hbu (Finset.eq_univ_iff_forall.mpr fun x ↦ (h' ▸ hab) (Finset.mem_univ x))
        have hb0 : b ≠ ∅ := fun h' ↦ ha0 (Finset.subset_empty.mp (h' ▸ hab))
        simp only [ha0, hau, hb0, hbu, ↓reduceDIte]
        cases hfa : h.1 ⟨a, ha0, hau⟩ with
        | false => exact Bool.false_le _
        | true =>
          have hfb := h.2 ⟨a, ha0, hau⟩ ⟨b, hb0, hbu⟩ hab hfa
          simp [hfb] }
  left_inv f := by
    ext s
    by_cases hs0 : s = ∅
    · simp [hs0]
    by_cases hsu : s = Finset.univ
    · simp [hsu, Finset.univ_nonempty.ne_empty]
    simp [hs0, hsu]
  right_inv h := by
    ext ⟨s, hs0, hsu⟩
    simp [hs0, hsu]

/-- For `n = 3` sources (`Fin 3`), there are `M(3) - 2 = 18` parthood distributions. -/
theorem card_parthoodDist_fin3 : Fintype.card (ParthoodDist (Fin 3)) = 18 := by
  rw [Fintype.card_congr (properSubtypeEquiv (Fin 3))]
  decide

/-- Bijection between `ParthoodDist ι` and non-constant monotone Boolean functions on `Finset ι`
(`main.tex`, Section 2, line 120). -/
def equivNonconstMonotone (ι : Type*) [Fintype ι] :
    ParthoodDist ι ≃
      { g : Finset ι → Bool // Monotone g ∧ g ≠ (fun _ ↦ false) ∧ g ≠ (fun _ ↦ true) } where
  toFun f :=
    ⟨f.toFun, f.monotone',
      fun h ↦ by have h1 := congrFun h Finset.univ; simp at h1,
      fun h ↦ by have h0 := congrFun h ∅; simp at h0⟩
  invFun g :=
    { toFun := g.1
      map_empty' := by
        cases h0 : g.1 ∅ with
        | false => rfl
        | true =>
          exfalso
          apply g.2.2.2
          funext a
          have h := g.2.1 (Finset.empty_subset a)
          rw [h0] at h
          exact Bool.eq_true_of_true_le h
      map_univ' := by
        cases h1 : g.1 Finset.univ with
        | true => rfl
        | false =>
          exfalso
          apply g.2.2.1
          funext a
          have h := g.2.1 (Finset.subset_univ a)
          rw [h1] at h
          exact Bool.eq_false_of_le_false h
      monotone' := g.2.1 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of parthood distributions on `ι` equals the Dedekind number (total number of
monotone Boolean functions on `Finset ι`) minus two (`main.tex`, Section 2, line 120). -/
theorem card_parthoodDist_add_two (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (ParthoodDist ι) + 2 = Fintype.card { g : Finset ι → Bool // Monotone g } := by
  classical
  let cFalse : { g : Finset ι → Bool // Monotone g } := ⟨fun _ ↦ false, monotone_const⟩
  let cTrue : { g : Finset ι → Bool // Monotone g } := ⟨fun _ ↦ true, monotone_const⟩
  have hne : cFalse ≠ cTrue := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) ∅
    cases this
  let S : Finset { g : Finset ι → Bool // Monotone g } := {cFalse, cTrue}
  have hcardS : S.card = 2 := Finset.card_pair hne
  have heq :
      Fintype.card (ParthoodDist ι) =
        (Finset.univ.filter fun g : { g : Finset ι → Bool // Monotone g } ↦ g ∉ S).card := by
    rw [Fintype.card_congr (equivNonconstMonotone ι), ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, ?_⟩
        invFun := fun g ↦ ⟨g.1.1, g.1.2, ?_, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
        Finset.mem_singleton, not_or, ne_eq]
      exact ⟨fun h ↦ g.2.2.1 (congrArg Subtype.val h), fun h ↦ g.2.2.2 (congrArg Subtype.val h)⟩
    · intro h
      have hmem := (Finset.mem_filter.mp g.2).2
      exact hmem (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
    · intro h
      have hmem := (Finset.mem_filter.mp g.2).2
      exact hmem (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h))))
  rw [heq, ← hcardS]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset { g : Finset ι → Bool // Monotone g })) (p := (· ∈ S))
  have hfilt : (Finset.univ.filter (· ∈ S)) = S := by ext x; simp
  rw [hfilt, Finset.card_univ, add_comm] at hpart
  exact hpart

end ParthoodDist

/-! ### Consistency Equation and Redundancy Measure -/

section RedundancyMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The PID consistency equation (Equation 4): for every subset `a` of sources,
`I(a : T) = ∑_{f(a)=1} Π(f)`. -/
def IsConsistentAtoms (I_mi : Finset ι → ℝ) (atom : ParthoodDist ι → ℝ) : Prop :=
  ∀ a : Finset ι, I_mi a = ∑ f : ParthoodDist ι with f a = true, atom f

/-- Any consistent atom assignment forces `I(∅ : T) = 0`. -/
lemma IsConsistentAtoms.map_empty {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) : I_mi ∅ = 0 := by
  rw [h ∅]
  simp

/-- Two-source unique information atom for source `i : Fin 2` (`f(a) = 1 ↔ i ∈ a`). -/
def uniqueAtomFin2 (i : Fin 2) : ParthoodDist (Fin 2) where
  toFun a := decide (i ∈ a)
  map_empty' := by simp
  map_univ' := by simp
  monotone' _ _ hab h := by
    simp only [decide_eq_true_eq] at h ⊢
    exact hab h

/-- Equations (1)–(3) for two sources (`main.tex`, lines 88–92): consistency on `Fin 2` yields
`I({0,1} : T) = R + U₀ + U₁ + S`, `I({0} : T) = R + U₀`, and `I({1} : T) = R + U₁`. -/
theorem twoSource_decomposition_eq {I_mi : Finset (Fin 2) → ℝ}
    {atom : ParthoodDist (Fin 2) → ℝ} (h : IsConsistentAtoms I_mi atom) :
    I_mi Finset.univ =
        atom (⊥ : ParthoodDist (Fin 2)) + atom (uniqueAtomFin2 0) +
          atom (uniqueAtomFin2 1) + atom (⊤ : ParthoodDist (Fin 2)) ∧
      I_mi {0} = atom (⊥ : ParthoodDist (Fin 2)) + atom (uniqueAtomFin2 0) ∧
      I_mi {1} = atom (⊥ : ParthoodDist (Fin 2)) + atom (uniqueAtomFin2 1) := by
  have hmem : ∀ f : ParthoodDist (Fin 2),
      f = ⊥ ∨ f = uniqueAtomFin2 0 ∨ f = uniqueAtomFin2 1 ∨ f = ⊤ := by
    intro f
    cases h0 : f {0} <;> cases h1 : f {1}
    · right; right; right
      ext a
      have ha : a = ∅ ∨ a = {0} ∨ a = {1} ∨ a = Finset.univ := by revert a; decide
      rcases ha with rfl | rfl | rfl | rfl
      · simp only [ParthoodDist.map_empty, ParthoodDist.top_apply]; decide
      · simp only [h0, ParthoodDist.top_apply]; decide
      · simp only [h1, ParthoodDist.top_apply]; decide
      · simp only [ParthoodDist.map_univ, ParthoodDist.top_apply, decide_true]
    · right; right; left
      ext a
      have ha : a = ∅ ∨ a = {0} ∨ a = {1} ∨ a = Finset.univ := by revert a; decide
      rcases ha with rfl | rfl | rfl | rfl <;> simp [uniqueAtomFin2, h0, h1]
    · right; left
      ext a
      have ha : a = ∅ ∨ a = {0} ∨ a = {1} ∨ a = Finset.univ := by revert a; decide
      rcases ha with rfl | rfl | rfl | rfl <;> simp [uniqueAtomFin2, h0, h1]
    · left
      ext a
      have ha : a = ∅ ∨ a = {0} ∨ a = {1} ∨ a = Finset.univ := by revert a; decide
      rcases ha with rfl | rfl | rfl | rfl <;> simp [h0, h1]
  have hne01 : (⊥ : ParthoodDist (Fin 2)) ≠ uniqueAtomFin2 0 := by
    intro heq; have := congrFun (congrArg ParthoodDist.toFun heq) {1}; revert this; decide
  have hne02 : (⊥ : ParthoodDist (Fin 2)) ≠ uniqueAtomFin2 1 := by
    intro heq; have := congrFun (congrArg ParthoodDist.toFun heq) {0}; revert this; decide
  have hne03 : (⊥ : ParthoodDist (Fin 2)) ≠ ⊤ := by
    intro heq; have := congrFun (congrArg ParthoodDist.toFun heq) {0}; revert this; decide
  have hne12 : uniqueAtomFin2 0 ≠ uniqueAtomFin2 1 := by
    intro heq; have := congrFun (congrArg ParthoodDist.toFun heq) {0}; revert this; decide
  have hne13 : uniqueAtomFin2 0 ≠ ⊤ := by
    intro heq; have := congrFun (congrArg ParthoodDist.toFun heq) {0}; revert this; decide
  have hne23 : uniqueAtomFin2 1 ≠ ⊤ := by
    intro heq; have := congrFun (congrArg ParthoodDist.toFun heq) {1}; revert this; decide
  have huniv :
      (Finset.univ.filter fun f : ParthoodDist (Fin 2) ↦ f Finset.univ = true) =
        {⊥, uniqueAtomFin2 0, uniqueAtomFin2 1, ⊤} := by
    ext f; simp only [mem_filter, mem_univ, ParthoodDist.map_univ, and_self, mem_insert,
      mem_singleton, true_iff]; exact hmem f
  have h0set :
      (Finset.univ.filter fun f : ParthoodDist (Fin 2) ↦ f {0} = true) =
        {⊥, uniqueAtomFin2 0} := by
    ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hf ↦ ?_, ?_⟩
    · rcases hmem f with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [uniqueAtomFin2] at hf
      · revert hf; decide
    · rintro (rfl | rfl) <;> decide
  have h1set :
      (Finset.univ.filter fun f : ParthoodDist (Fin 2) ↦ f {1} = true) =
        {⊥, uniqueAtomFin2 1} := by
    ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hf ↦ ?_, ?_⟩
    · rcases hmem f with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · simp [uniqueAtomFin2] at hf
      · exact Or.inr rfl
      · revert hf; decide
    · rintro (rfl | rfl) <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rw [h Finset.univ, huniv]
    simp [hne01, hne02, hne03, hne12, hne13, hne23, add_assoc]
  · rw [h {0}, h0set]
    simp [hne01]
  · rw [h {1}, h1set]
    simp [hne02]

/-- Redundancy `I_∩(C : T)` of a finite family `C` of source subsets induced by atom weights
`atom` (Equation 5): `∑_{∀ a ∈ C, f(a)=1} atom(f)`. -/
def redundancyOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with ∀ a ∈ C, f a = true, atom f

/-- Definitional unfolding of `redundancyOfSet`. -/
lemma redundancyOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    redundancyOfSet atom C = ∑ f : ParthoodDist ι with ∀ a ∈ C, f a = true, atom f := rfl

/-- Symmetry of redundancy under arbitrary permutations of an indexed tuple `(a₁, ..., aₘ)`
(Equation 6). -/
theorem redundancyOfTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ) (a : Fin m → Finset ι)
    (σ : Equiv.Perm (Fin m)) :
    redundancyOfSet atom (Finset.univ.image (a ∘ σ)) =
      redundancyOfSet atom (Finset.univ.image a) := by
  congr 1
  ext b
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

/-- Superset invariance of redundancy (Equation 7): if `a ∈ C`, `b ∈ C`, `a ≠ b`, and `a ⊆ b`,
removing `b` from `C` leaves `redundancyOfSet atom C` unchanged. -/
theorem redundancyOfSet_erase_superset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (ha : a ∈ C) (hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    redundancyOfSet atom (C.erase b) = redundancyOfSet atom C := by
  rw [redundancyOfSet_def, redundancyOfSet_def]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ h c hc.2⟩
  by_cases hcb : c = b
  · subst hcb
    exact f.of_subset hab (h a ⟨hab_ne, ha⟩)
  · exact h c ⟨hcb, hc⟩

/-- Self-redundancy (Equation 8): under the consistency equation, `I_∩({a} : T) = I(a : T)`. -/
theorem redundancyOfSet_singleton {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) (a : Finset ι) :
    redundancyOfSet atom {a} = I_mi a := by
  rw [redundancyOfSet_def, h a]
  simp

end RedundancyMeasure

/-! ### Redundancy Lattice and Möbius Inversion -/

section RedundancyLattice

/-- The domain `𝒜` of redundancy functions: antichains of `(Finset ι, ⊆)` excluding `∅` and
`{∅}` (Section 2, line 142). -/
@[ext]
structure RedundancyAntichain (ι : Type*) where
  /-- Underlying antichain in `(Finset ι, ⊆)`. -/
  toAntichain : Order.Antichain (Finset ι)
  /-- Non-emptiness (`α ≠ ∅`). -/
  ne_bot : toAntichain ≠ ⊥
  /-- Excludes the trivial singleton antichain `{∅}`. -/
  ne_singleton_empty : toAntichain ≠ Order.Antichain.singleton ∅

/-- Every member of an antichain `α ∈ 𝒜` is nonempty. -/
lemma nonempty_of_mem_redundancyAntichain {ι : Type*} (α : RedundancyAntichain ι) {a : Finset ι}
    (ha : a ∈ α.toAntichain) : a.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  apply α.ne_singleton_empty
  ext b
  rw [Order.Antichain.mem_singleton_iff]
  refine ⟨fun hb ↦ (Order.Antichain.eq ha hb (Finset.empty_subset b)).symm, ?_⟩
  rintro rfl
  exact ha

/-- Every antichain `α ∈ 𝒜` has a nonempty underlying set. -/
lemma set_nonempty_of_redundancyAntichain {ι : Type*} (α : RedundancyAntichain ι) :
    (α.toAntichain : Set (Finset ι)).Nonempty :=
  Order.Antichain.coe_nonempty.mpr α.ne_bot

variable {ι : Type*} [Fintype ι]

/-- The parthood distribution `f_α` assigning `1` (`true`) to exactly the elements of `α` and
their supersets (Section 2, line 148). -/
noncomputable def parthoodOfRedundancy (α : RedundancyAntichain ι) : ParthoodDist ι where
  toFun b := by
    classical
    exact decide (∃ a ∈ α.toAntichain, a ⊆ b)
  map_empty' := by
    classical
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro a ha hab
    have hne := nonempty_of_mem_redundancyAntichain α ha
    rw [Finset.subset_empty] at hab
    simp [hab] at hne
  map_univ' := by
    classical
    simp only [decide_eq_true_eq]
    obtain ⟨a, ha⟩ := set_nonempty_of_redundancyAntichain α
    exact ⟨a, ha, Finset.subset_univ a⟩
  monotone' b₁ b₂ hbb := by
    classical
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    rintro ⟨a, ha, hab⟩
    exact ⟨a, ha, hab.trans hbb⟩

/-- Evaluation criterion for `parthoodOfRedundancy α`. -/
@[simp] lemma parthoodOfRedundancy_apply (α : RedundancyAntichain ι) (b : Finset ι) :
    parthoodOfRedundancy α b = true ↔ ∃ a ∈ α.toAntichain, a ⊆ b := by
  classical
  simp [parthoodOfRedundancy]

/-- Upper set `{ b : Finset ι | f b = true }` associated to a parthood distribution `f`. -/
def trueUpperSet (f : ParthoodDist ι) : UpperSet (Finset ι) :=
  ⟨{ b : Finset ι | f b = true }, fun _ _ h ha ↦ f.of_subset h ha⟩

/-- The antichain `α_f` of `⊆`-minimal subsets `a` with `f(a) = 1` (Equation 12). -/
def minimalAntichainOfParthood (f : ParthoodDist ι) : RedundancyAntichain ι where
  toAntichain := (trueUpperSet f).minimalAntichain
  ne_bot hbot := by
    have hmem : Finset.univ ∈ trueUpperSet f := f.map_univ
    rw [← (trueUpperSet f).upperClosure_minimalAntichain, hbot] at hmem
    simp at hmem
  ne_singleton_empty hsing := by
    have hmem : (∅ : Finset ι) ∈ (trueUpperSet f).minimalAntichain := by
      rw [hsing, Order.Antichain.mem_singleton_iff]
    have h0 : f ∅ = true := hmem.1
    simp at h0

/-- Membership characterization for `minimalAntichainOfParthood f` (Equation 12). -/
@[simp] lemma mem_minimalAntichainOfParthood_iff (f : ParthoodDist ι) (a : Finset ι) :
    a ∈ (minimalAntichainOfParthood f).toAntichain ↔
      f a = true ∧ ∀ b : Finset ι, b ⊂ a → f b = false := by
  change Minimal (fun b : Finset ι ↦ f b = true) a ↔ _
  simp only [Minimal]
  refine ⟨fun ⟨ha, hmin⟩ ↦ ⟨ha, fun b hb ↦ ?_⟩, fun ⟨ha, hmin⟩ ↦ ⟨ha, fun b hb hba ↦ ?_⟩⟩
  · cases hfb : f b with
    | false => rfl
    | true => exact absurd (hmin hfb hb.1) (not_le_of_gt hb)
  · by_contra hba'
    have hlt : b ⊂ a := lt_of_le_of_ne hba fun h ↦ hba' (h ▸ le_rfl)
    have hfb := hmin b hlt
    rw [hb] at hfb
    cases hfb

/-- Left inverse: `minimalAntichainOfParthood (parthoodOfRedundancy α) = α`. -/
@[simp] theorem minimalAntichainOfParthood_parthoodOfRedundancy (α : RedundancyAntichain ι) :
    minimalAntichainOfParthood (parthoodOfRedundancy α) = α := by
  apply RedundancyAntichain.ext
  have hup : trueUpperSet (parthoodOfRedundancy α) =
      upperClosure (α.toAntichain : Set (Finset ι)) := by
    ext b
    simp [trueUpperSet, mem_upperClosure]
  change (trueUpperSet (parthoodOfRedundancy α)).minimalAntichain = α.toAntichain
  rw [hup, UpperSet.minimalAntichain_upperClosure]

/-- Right inverse: `parthoodOfRedundancy (minimalAntichainOfParthood f) = f`. -/
@[simp] theorem parthoodOfRedundancy_minimalAntichainOfParthood (f : ParthoodDist ι) :
    parthoodOfRedundancy (minimalAntichainOfParthood f) = f := by
  ext b
  rw [Bool.eq_iff_iff, parthoodOfRedundancy_apply]
  change b ∈ upperClosure ((trueUpperSet f).minimalAntichain : Set (Finset ι)) ↔ b ∈ trueUpperSet f
  rw [(trueUpperSet f).upperClosure_minimalAntichain]

/-- Redundancy ordering `α ⪯ β ↔ f_α ⊑ f_β` on `RedundancyAntichain ι` (Equation 11). -/
instance instPartialOrderRedundancyAntichain : PartialOrder (RedundancyAntichain ι) where
  le α β := parthoodOfRedundancy α ≤ parthoodOfRedundancy β
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hαβ hβα := by
    have h := le_antisymm hαβ hβα
    have := congrArg minimalAntichainOfParthood h
    simpa using this

/-- Definitional unfolding of `≤` on `RedundancyAntichain ι` (Equation 11). -/
lemma redundancyAntichain_le_def {α β : RedundancyAntichain ι} :
    α ≤ β ↔ parthoodOfRedundancy α ≤ parthoodOfRedundancy β := Iff.rfl

/-- Characterization of `α ≤ β` on `RedundancyAntichain ι`: every `b ∈ β` contains some `a ∈ α`. -/
theorem redundancyAntichain_le_iff {α β : RedundancyAntichain ι} :
    α ≤ β ↔ ∀ b ∈ β.toAntichain, ∃ a ∈ α.toAntichain, a ⊆ b := by
  rw [redundancyAntichain_le_def, ParthoodDist.le_iff]
  simp only [parthoodOfRedundancy_apply]
  refine ⟨fun h b hb ↦ h b ⟨b, hb, Finset.Subset.refl b⟩, ?_⟩
  rintro h c ⟨b, hb, hbc⟩
  obtain ⟨a, ha, hab⟩ := h b hb
  exact ⟨a, ha, hab.trans hbc⟩

/-- Order isomorphism `(𝒜, ⪯) ≃o (ParthoodDist ι, ⊑)` between the redundancy lattice and the
parthood lattice (Section 2, line 156). -/
noncomputable def redundancyOrderIso : RedundancyAntichain ι ≃o ParthoodDist ι where
  toFun := parthoodOfRedundancy
  invFun := minimalAntichainOfParthood
  left_inv := minimalAntichainOfParthood_parthoodOfRedundancy
  right_inv := parthoodOfRedundancy_minimalAntichainOfParthood
  map_rel_iff' := Iff.rfl

/-- Evaluation of `redundancyOrderIso` at `α`. -/
@[simp] lemma redundancyOrderIso_apply (α : RedundancyAntichain ι) :
    redundancyOrderIso α = parthoodOfRedundancy α := rfl

/-- Evaluation of `redundancyOrderIso.symm` at `f`. -/
@[simp] lemma redundancyOrderIso_symm_apply (f : ParthoodDist ι) :
    redundancyOrderIso.symm f = minimalAntichainOfParthood f := rfl

noncomputable instance instLatticeRedundancyAntichain :
    Lattice (RedundancyAntichain ι) where
  inf α β := minimalAntichainOfParthood (parthoodOfRedundancy α ⊓ parthoodOfRedundancy β)
  sup α β := minimalAntichainOfParthood (parthoodOfRedundancy α ⊔ parthoodOfRedundancy β)
  inf_le_left α β := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_minimalAntichainOfParthood]
    exact inf_le_left
  inf_le_right α β := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_minimalAntichainOfParthood]
    exact inf_le_right
  le_inf α β γ hαβ hαγ := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_minimalAntichainOfParthood]
    exact le_inf hαβ hαγ
  le_sup_left α β := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_minimalAntichainOfParthood]
    exact le_sup_left
  le_sup_right α β := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_minimalAntichainOfParthood]
    exact le_sup_right
  sup_le α β γ hαγ hβγ := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_minimalAntichainOfParthood]
    exact sup_le hαγ hβγ

/-- `parthoodOfRedundancy` preserves meet `⊓`. -/
@[simp] lemma parthoodOfRedundancy_inf (α β : RedundancyAntichain ι) :
    parthoodOfRedundancy (α ⊓ β) = parthoodOfRedundancy α ⊓ parthoodOfRedundancy β :=
  parthoodOfRedundancy_minimalAntichainOfParthood _

/-- `parthoodOfRedundancy` preserves join `⊔`. -/
@[simp] lemma parthoodOfRedundancy_sup (α β : RedundancyAntichain ι) :
    parthoodOfRedundancy (α ⊔ β) = parthoodOfRedundancy α ⊔ parthoodOfRedundancy β :=
  parthoodOfRedundancy_minimalAntichainOfParthood _

noncomputable instance instDistribLatticeRedundancyAntichain :
    DistribLattice (RedundancyAntichain ι) where
  le_sup_inf α β γ := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_inf, parthoodOfRedundancy_sup,
      parthoodOfRedundancy_sup, parthoodOfRedundancy_sup, parthoodOfRedundancy_inf]
    exact le_sup_inf

noncomputable instance instBoundedOrderRedundancyAntichain [DecidableEq ι] [Nonempty ι] :
    BoundedOrder (RedundancyAntichain ι) where
  bot := minimalAntichainOfParthood ⊥
  top := minimalAntichainOfParthood ⊤
  bot_le α := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_minimalAntichainOfParthood]
    exact bot_le
  le_top α := by
    rw [redundancyAntichain_le_def, parthoodOfRedundancy_minimalAntichainOfParthood]
    exact le_top

noncomputable instance instFintypeRedundancyAntichain [DecidableEq ι] :
    Fintype (RedundancyAntichain ι) :=
  Fintype.ofEquiv (ParthoodDist ι) redundancyOrderIso.symm.toEquiv

noncomputable instance instDecidableLERedundancyAntichain :
    DecidableRel (α := RedundancyAntichain ι) (· ≤ ·) :=
  fun _ _ ↦ Classical.propDecidable _

section Moebius

variable [DecidableEq ι] [Nonempty ι]

/-- Redundancy `I_∩(α : T)` evaluated at an antichain `α ∈ 𝒜` via `parthoodOfRedundancy α`
(Equation 10): `I_∩(α : T) = ∑_{g ⊑ f_α} atom(g)`. -/
noncomputable def redundancyOfAntichain (atom : ParthoodDist ι → ℝ)
    (α : RedundancyAntichain ι) : ℝ :=
  ∑ g ∈ Finset.Iic (parthoodOfRedundancy α), atom g

/-- Equation 10: `redundancyOfAntichain atom α` equals the sum over all `g` assigning `1` to
every element of `α`. -/
theorem redundancyOfAntichain_eq_sum_mem (atom : ParthoodDist ι → ℝ)
    (α : RedundancyAntichain ι)
    [DecidablePred fun g : ParthoodDist ι ↦ ∀ a ∈ α.toAntichain, g a = true] :
    redundancyOfAntichain atom α =
      ∑ g : ParthoodDist ι with ∀ a ∈ α.toAntichain, g a = true, atom g := by
  rw [redundancyOfAntichain]
  congr 1
  ext g
  simp only [mem_Iic, mem_filter, mem_univ, true_and, ParthoodDist.le_iff,
    parthoodOfRedundancy_apply]
  refine ⟨fun h a ha ↦ h a ⟨a, ha, Finset.Subset.refl a⟩, ?_⟩
  rintro h b ⟨a, ha, hab⟩
  exact g.of_subset hab (h a ha)

/-- Equation 13: `redundancyOfAntichain atom α = ∑_{β ⪯ α} atom(f_β)`. -/
theorem redundancyOfAntichain_eq_sum_antichain (atom : ParthoodDist ι → ℝ)
    (α : RedundancyAntichain ι) :
    redundancyOfAntichain atom α =
      ∑ β : RedundancyAntichain ι with β ≤ α, atom (parthoodOfRedundancy β) := by
  rw [redundancyOfAntichain]
  refine Finset.sum_bij (fun g _ ↦ redundancyOrderIso.symm g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_Iic] at hg
    simp only [mem_filter, mem_univ, true_and]
    exact (redundancyOrderIso.map_rel_iff).mp (by simpa using hg)
  · intro g₁ _ g₂ _ h
    exact redundancyOrderIso.symm.injective h
  · intro β hβ
    simp only [mem_filter, mem_univ, true_and] at hβ
    refine ⟨parthoodOfRedundancy β, mem_Iic.mpr (redundancyOrderIso.monotone hβ), ?_⟩
    exact redundancyOrderIso.symm_apply_apply β
  · intro g _
    rw [← redundancyOrderIso_apply, redundancyOrderIso.apply_symm_apply]

/-- Möbius-inverted atom weights `Π(f) = ∑_{g ⊑ f} μ(g, f) I_∩(α_g : T)` from a redundancy
measure `I_red : 𝒜 → ℝ` (Section 2, line 162). -/
noncomputable def atomsOfRedundancy (I_red : RedundancyAntichain ι → ℝ)
    (f : ParthoodDist ι) : ℝ :=
  ∑ g ∈ Finset.Iic f, IncidenceAlgebra.mu ℝ g f * I_red (redundancyOrderIso.symm g)

/-- Existence of a redundancy-based PID: `atomsOfRedundancy I_red` recovers `I_red` at every
antichain `α ∈ 𝒜` (Equations 10 and 13). -/
theorem redundancyOfAntichain_atomsOfRedundancy (I_red : RedundancyAntichain ι → ℝ)
    (α : RedundancyAntichain ι) :
    redundancyOfAntichain (atomsOfRedundancy I_red) α = I_red α := by
  let f := parthoodOfRedundancy α
  let G : ParthoodDist ι → ℝ := fun g ↦ I_red (redundancyOrderIso.symm g)
  have h1 : redundancyOfAntichain (atomsOfRedundancy I_red) α =
      ∑ y ∈ Finset.Iic f, ∑ z ∈ Finset.Iic y, IncidenceAlgebra.mu ℝ z y * G z := rfl
  rw [h1, Finset.sum_sigma' (Finset.Iic f) fun y ↦ Finset.Iic y]
  have hswap : ∑ p ∈ (Finset.Iic f).sigma fun y ↦ Finset.Iic y,
      IncidenceAlgebra.mu ℝ p.2 p.1 * G p.2 =
      ∑ q ∈ (Finset.Iic f).sigma fun z ↦ Finset.Icc z f,
      IncidenceAlgebra.mu ℝ q.1 q.2 * G q.1 := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Iic, mem_Icc] at hp ⊢
      exact ⟨hp.2.trans hp.1, hp.2, hp.1⟩
    · intro q hq
      simp only [mem_sigma, mem_Iic, mem_Icc] at hq ⊢
      exact ⟨hq.2.2, hq.2.1⟩
    · intro _ _
      rfl
    · intro _ _
      rfl
    · intro _ _
      rfl
  rw [hswap, ← Finset.sum_sigma' (Finset.Iic f) (fun z ↦ Finset.Icc z f)
    (fun z y ↦ IncidenceAlgebra.mu ℝ z y * G z)]
  simp_rw [← Finset.sum_mul, IncidenceAlgebra.sum_Icc_mu_right]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Iic, le_refl, ↓reduceIte]
  change I_red (redundancyOrderIso.symm (redundancyOrderIso α)) = I_red α
  rw [redundancyOrderIso.symm_apply_apply]

/-- Uniqueness of the Möbius-inverted atom solution on `(ParthoodDist ι, ⊑)` (Section 2,
line 164): any atom weights `atom` inducing `I_red` equal `atomsOfRedundancy I_red`. -/
theorem atomsOfRedundancy_unique {I_red : RedundancyAntichain ι → ℝ}
    {atom : ParthoodDist ι → ℝ}
    (h : ∀ α : RedundancyAntichain ι, redundancyOfAntichain atom α = I_red α) :
    atom = atomsOfRedundancy I_red := by
  ext f
  have hG : ∀ g : ParthoodDist ι,
      I_red (redundancyOrderIso.symm g) = ∑ x ∈ Finset.Iic g, atom x := by
    intro g
    rw [← h (redundancyOrderIso.symm g), redundancyOfAntichain,
      redundancyOrderIso_symm_apply, parthoodOfRedundancy_minimalAntichainOfParthood]
  exact IncidenceAlgebra.moebius_inversion_bot atom
    (fun g ↦ I_red (redundancyOrderIso.symm g)) hG f

/-- Consistency of a redundancy-based PID (Section 2, Equations 4 and 8): if `I_red` satisfies
self-redundancy on all nonempty subsets and `I_mi ∅ = 0`, then `atomsOfRedundancy I_red`
satisfies the PID consistency equation. -/
theorem atomsOfRedundancy_consistent {I_mi : Finset ι → ℝ}
    {I_red : RedundancyAntichain ι → ℝ} (hmi0 : I_mi ∅ = 0)
    (hself : ∀ (a : Finset ι) (ha : a ≠ ∅),
      I_red ⟨Order.Antichain.singleton a, Order.Antichain.singleton_ne_bot a,
        fun h ↦ ha (Order.Antichain.singleton_injective h)⟩ = I_mi a) :
    IsConsistentAtoms I_mi (atomsOfRedundancy I_red) := by
  classical
  intro a
  by_cases ha : a = ∅
  · subst ha
    simp [hmi0]
  · let αa : RedundancyAntichain ι :=
      ⟨Order.Antichain.singleton a, Order.Antichain.singleton_ne_bot a,
        fun h ↦ ha (Order.Antichain.singleton_injective h)⟩
    have hrec := redundancyOfAntichain_atomsOfRedundancy I_red αa
    rw [redundancyOfAntichain_eq_sum_mem, hself a ha] at hrec
    rw [← hrec]
    congr 1
    ext f
    simp [αa]

end Moebius

end RedundancyLattice

end

end Papers.arxiv_2306_00734
