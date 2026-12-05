module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "HMC real numbers in
   Countable Mathematical Analysis", arXiv:2308.04474 (v1), https://arxiv.org/abs/2308.04474.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.PNat.Basic

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

/-!
# Set-Theoretic Foundations of Hereditarily At Most Countable Analysis

This module formalizes, under standard Lean axioms, the foundational constructions on
Zermelo–Fraenkel sets (`ZFSet`) underlying Martin Klazar's Countable Mathematical Analysis:

1. **Hereditarily at most countable (HMC) sets**: at-most-countable, countably infinite,
   uncountable, and HMC predicates on `ZFSet.{u}` defined via finite descending membership chains,
   their equivalence with `ZFSet.Hereditarily` and membership in `ZFSet.hereditarilyLt ℵ₁`, closure
   under subsets, separation, set difference, binary unions, Kuratowski pairs, Cartesian products,
   and countable ranges, and the uncountability of `ZFSet.hereditarilyLt ℵ₁`.
2. **Von Neumann naturals, integers, and fractions**: finite von Neumann ordinals `natToZF`,
   Klazar's integer carrier `klazarIntZF = ω ∪ ((ω \ {∅}) × {∅})` with bijection `ℤ ≃ klazarIntZF`,
   fraction pairs `FracPair = ℤ × {n : ℤ // n ≠ 0}` with decidable relation `fracRel`, the quotient
   ordered field `KlazarRat` with ordered ring isomorphism `KlazarRat ≃+*o ℚ`, the subring of
   integral fractions isomorphic to `ℤ`, and Zermelo–Fraenkel equivalence blocks `fracBlockZF` and
   `ratToZF` proved to be countably infinite HMC sets.
3. **Graphs of rational sequences**: Zermelo–Fraenkel function graphs `ratSeqGraphZF` of
   `ℕ+`-indexed rational sequences, proved injective, functional on `ω \ {∅}`, countably infinite,
   and HMC.
4. **Failure of the least upper bound property in `ℚ` and Dedekind cuts**: nonemptiness, boundedness
   above, and absence of a rational least upper bound for `{α ∈ ℚ | α ^ 2 < 2}`, together with
   `IsDedekindCut`, `sqrtTwoDedekindCut`, and the HMC subset encoding `ratSubsetZF`.

## Main declarations

* `Papers.arxiv_2308_04474.IsAtMostCountableZF`,
  `Papers.arxiv_2308_04474.IsCountableInfiniteZF`,
  `Papers.arxiv_2308_04474.IsUncountableZF`, `Papers.arxiv_2308_04474.IsHMCZF`,
  `Papers.arxiv_2308_04474.isHMCZF_iff_hereditarily`,
  `Papers.arxiv_2308_04474.isHMCZF_iff_mem_hereditarilyLt`,
  `Papers.arxiv_2308_04474.isHMCZF_range_of_countable`,
  `Papers.arxiv_2308_04474.isUncountableZF_hereditarilyLt_aleph_one`.
* `Papers.arxiv_2308_04474.natToZF`, `Papers.arxiv_2308_04474.klazarIntZF`,
  `Papers.arxiv_2308_04474.intToKlazarZF`, `Papers.arxiv_2308_04474.intEquivKlazarIntZF`.
* `Papers.arxiv_2308_04474.FracPair`, `Papers.arxiv_2308_04474.fracRel`,
  `Papers.arxiv_2308_04474.KlazarRat`, `Papers.arxiv_2308_04474.klazarRatOrderRingIso`,
  `Papers.arxiv_2308_04474.IsIntegralKlazarRat`,
  `Papers.arxiv_2308_04474.integralKlazarRatSubring`,
  `Papers.arxiv_2308_04474.intToIntegralKlazarRatRingEquiv`,
  `Papers.arxiv_2308_04474.fracBlockZF`, `Papers.arxiv_2308_04474.ratToZF`.
* `Papers.arxiv_2308_04474.ratSeqGraphZF`, `Papers.arxiv_2308_04474.ratSeqGraphZF_injective`,
  `Papers.arxiv_2308_04474.isCountableInfiniteZF_ratSeqGraphZF`,
  `Papers.arxiv_2308_04474.isHMCZF_ratSeqGraphZF`.
* `Papers.arxiv_2308_04474.ratSqLtTwo`, `Papers.arxiv_2308_04474.not_exists_isLUB_ratSqLtTwo`,
  `Papers.arxiv_2308_04474.IsDedekindCut`, `Papers.arxiv_2308_04474.sqrtTwoDedekindCut`,
  `Papers.arxiv_2308_04474.isDedekindCut_sqrtTwoDedekindCut`,
  `Papers.arxiv_2308_04474.ratSubsetZF`, `Papers.arxiv_2308_04474.isHMCZF_ratSubsetZF`.

## Source correspondence

* `arXiv:2308.04474v1`, Section 1 (lines 49–55): set-theoretic definitions of at most countable,
  countably infinite, uncountable, and HMC sets via finite membership chains (`IsAtMostCountableZF`,
  `IsCountableInfiniteZF`, `IsUncountableZF`, `IsHMCZF`, `isHMCZF_iff_hereditarily`,
  `isHMCZF_iff_mem_hereditarilyLt`, `isUncountableZF_hereditarilyLt_aleph_one`).
* `arXiv:2308.04474v1`, Section 1 (lines 120–124, 136): Dedekind cuts on `ℚ` and their HMC
  realization (`IsDedekindCut`, `sqrtTwoDedekindCut`, `isDedekindCut_sqrtTwoDedekindCut`,
  `ratSubsetZF`, `isHMCZF_ratSubsetZF`).
* `arXiv:2308.04474v1`, Section 2 (lines 150–207): constructions of `ω`,
  `ℤ := ω ∪ ((ω \ {0}) × {0})`, `Z := ℤ × (ℤ \ {0})`, `ℚ := Z / ~`, decidability of `~`, countably
  infinite HMC fraction blocks, integral fractions, and the ordered field `ℚ` (`natToZF`,
  `klazarIntZF`, `intToKlazarZF`, `intEquivKlazarIntZF`, `FracPair`, `fracRel`,
  `instDecidableRelFracRel`, `KlazarRat`, `klazarRatOrderRingIso`, `IsIntegralKlazarRat`,
  `intToIntegralKlazarRatRingEquiv`, `fracBlockZF`, `ratToZF`).
* `arXiv:2308.04474v1`, Section 2 (lines 208–214): non-LUBP of `ℚ` on `{α ∈ ℚ | α ^ 2 < 2}`
  (`ratSqLtTwo`, `ratSqLtTwo_nonempty`, `bddAbove_ratSqLtTwo`, `not_exists_isLUB_ratSqLtTwo`).
* `arXiv:2308.04474v1`, Section 3 (lines 269–275, 298–306): rational sequences as sets of ordered
  pairs in `(ω \ {0}) × ℚ` and their HMC property (`ratSeqGraphZF`, `ratSeqGraphZF_isFunc`,
  `isCountableInfiniteZF_ratSeqGraphZF`, `isHMCZF_ratSeqGraphZF`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2308_04474

/-! ### Part 1: Hereditarily at most countable Zermelo–Fraenkel sets -/

section HMC

/-- A Zermelo–Fraenkel set `x` is at most countable when its cardinality is at most `ℵ₀`. -/
def IsAtMostCountableZF (x : ZFSet.{u}) : Prop := x.card ≤ Cardinal.aleph0

/-- Definitional unfolding of `IsAtMostCountableZF`. -/
theorem isAtMostCountableZF_def (x : ZFSet.{u}) :
    IsAtMostCountableZF x = (x.card ≤ Cardinal.aleph0) := by rfl

/-- Characterization of `IsAtMostCountableZF` as `x.card ≤ ℵ₀`. -/
@[simp, grind =]
theorem isAtMostCountableZF_iff {x : ZFSet.{u}} :
    IsAtMostCountableZF x ↔ x.card ≤ Cardinal.aleph0 := by rfl

/-- A Zermelo–Fraenkel set is at most countable iff its cardinality is strictly below `ℵ₁`. -/
theorem isAtMostCountableZF_iff_card_lt_aleph_one {x : ZFSet.{u}} :
    IsAtMostCountableZF x ↔ x.card < Cardinal.aleph 1 := by
  rw [isAtMostCountableZF_iff, Cardinal.lt_aleph_one_iff]

/-- A Zermelo–Fraenkel set `x` is countably infinite when its cardinality equals `ℵ₀`. -/
def IsCountableInfiniteZF (x : ZFSet.{u}) : Prop := x.card = Cardinal.aleph0

/-- Definitional unfolding of `IsCountableInfiniteZF`. -/
theorem isCountableInfiniteZF_def (x : ZFSet.{u}) :
    IsCountableInfiniteZF x = (x.card = Cardinal.aleph0) := by rfl

/-- Characterization of `IsCountableInfiniteZF` as `x.card = ℵ₀`. -/
@[simp, grind =]
theorem isCountableInfiniteZF_iff {x : ZFSet.{u}} :
    IsCountableInfiniteZF x ↔ x.card = Cardinal.aleph0 := by rfl

/-- Every countably infinite Zermelo–Fraenkel set is at most countable. -/
theorem IsCountableInfiniteZF.isAtMostCountableZF {x : ZFSet.{u}}
    (hx : IsCountableInfiniteZF x) : IsAtMostCountableZF x := hx.le

/-- A Zermelo–Fraenkel set is at most countable iff it is finite or countably infinite. -/
theorem isAtMostCountableZF_iff_finite_or_countableInfinite {x : ZFSet.{u}} :
    IsAtMostCountableZF x ↔ x.card < Cardinal.aleph0 ∨ IsCountableInfiniteZF x := by
  rw [isAtMostCountableZF_iff, isCountableInfiniteZF_iff, le_iff_lt_or_eq]

/-- A Zermelo–Fraenkel set `x` is uncountable when it is not at most countable. -/
def IsUncountableZF (x : ZFSet.{u}) : Prop := ¬ IsAtMostCountableZF x

/-- Definitional unfolding of `IsUncountableZF`. -/
theorem isUncountableZF_def (x : ZFSet.{u}) :
    IsUncountableZF x = ¬ IsAtMostCountableZF x := by rfl

/-- A Zermelo–Fraenkel set is uncountable iff its cardinality is at least `ℵ₁`. -/
@[simp, grind =]
theorem isUncountableZF_iff {x : ZFSet.{u}} :
    IsUncountableZF x ↔ Cardinal.aleph 1 ≤ x.card := by
  rw [IsUncountableZF, isAtMostCountableZF_iff_card_lt_aleph_one, not_lt]

/-- A Zermelo–Fraenkel set `x` is hereditarily at most countable (HMC) when for every `n : ℕ` and
every descending membership chain `c (n) ∈ ... ∈ c 0 = x`, `c (Fin.last n)` is at most countable. -/
def IsHMCZF (x : ZFSet.{u}) : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 1) → ZFSet.{u}),
    c 0 = x → (∀ i : Fin n, c i.succ ∈ c i.castSucc) → IsAtMostCountableZF (c (Fin.last n))

/-- Definitional unfolding of `IsHMCZF`. -/
theorem isHMCZF_def (x : ZFSet.{u}) :
    IsHMCZF x = (∀ (n : ℕ) (c : Fin (n + 1) → ZFSet.{u}),
      c 0 = x → (∀ i : Fin n, c i.succ ∈ c i.castSucc) →
        IsAtMostCountableZF (c (Fin.last n))) := by rfl

private theorem reflTransGen_mem_iff_exists_chain {x z : ZFSet.{u}} :
    Relation.ReflTransGen (· ∈ ·) z x ↔
      ∃ (n : ℕ) (c : Fin (n + 1) → ZFSet.{u}),
        c 0 = x ∧ (∀ i : Fin n, c i.succ ∈ c i.castSucc) ∧ c (Fin.last n) = z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact ⟨0, fun _ ↦ z, rfl, fun i ↦ Fin.elim0 i, rfl⟩
    | @tail w u _ hwu ih =>
      obtain ⟨n, c', hc'0, hc'step, hc'last⟩ := ih
      refine ⟨n + 1, Fin.cons u c', Fin.cons_zero _ _, fun i ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [Fin.cons_zero, Fin.cons_succ, hc'0] using hwu
        · simpa [Fin.cons_succ, Fin.castSucc_succ] using hc'step j
      · rw [← Fin.succ_last, Fin.cons_succ]
        exact hc'last
  · rintro ⟨n, c, rfl, hstep, rfl⟩
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      let c' : Fin (n + 1) → ZFSet.{u} := fun j ↦ c j.succ
      have hc' : ∀ j : Fin n, c' j.succ ∈ c' j.castSucc := fun j ↦ by
        simpa [c', Fin.castSucc_succ] using hstep j.succ
      have hlast : c' (Fin.last n) = c (Fin.last (n + 1)) := by simp [c', Fin.succ_last]
      rw [← hlast]
      exact Relation.ReflTransGen.tail (ih c' hc') (by simpa [c'] using hstep 0)

/-- `IsHMCZF x` is equivalent to `x.Hereditarily IsAtMostCountableZF`. -/
theorem isHMCZF_iff_hereditarily {x : ZFSet.{u}} :
    IsHMCZF x ↔ x.Hereditarily IsAtMostCountableZF := by
  rw [IsHMCZF, ZFSet.hereditarily_iff_reflTransGen]
  simp_rw [reflTransGen_mem_iff_exists_chain]
  exact ⟨fun h z ⟨n, c, hc0, hcstep, hclast⟩ ↦ hclast ▸ h n c hc0 hcstep,
    fun h n c hc0 hcstep ↦ h (c (Fin.last n)) ⟨n, c, hc0, hcstep, rfl⟩⟩

/-- A Zermelo–Fraenkel set is HMC iff it belongs to `ZFSet.hereditarilyLt ℵ₁` (`H_ ℵ₁`). -/
@[grind =]
theorem isHMCZF_iff_mem_hereditarilyLt {x : ZFSet.{u}} :
    IsHMCZF x ↔ x ∈ ZFSet.hereditarilyLt (Cardinal.aleph 1) := by
  rw [isHMCZF_iff_hereditarily,
    ZFSet.mem_hereditarilyLt_iff_hereditarily Cardinal.isRegular_aleph_one,
    ZFSet.hereditarily_iff_reflTransGen, ZFSet.hereditarily_iff_reflTransGen]
  simp_rw [isAtMostCountableZF_iff_card_lt_aleph_one]

/-- Every HMC Zermelo–Fraenkel set is itself at most countable. -/
theorem IsHMCZF.isAtMostCountableZF {x : ZFSet.{u}} (hx : IsHMCZF x) : IsAtMostCountableZF x :=
  isAtMostCountableZF_iff_card_lt_aleph_one.2
    (ZFSet.card_lt_of_mem_hereditarilyLt (isHMCZF_iff_mem_hereditarilyLt.1 hx))

/-- Every element of an HMC Zermelo–Fraenkel set is HMC. -/
theorem IsHMCZF.mem {x y : ZFSet.{u}} (hy : y ∈ x) (hx : IsHMCZF x) : IsHMCZF y :=
  isHMCZF_iff_mem_hereditarilyLt.2 <|
    (ZFSet.isTransitive_hereditarilyLt (Cardinal.aleph 1)).mem_trans hy
      (isHMCZF_iff_mem_hereditarilyLt.1 hx)

/-- The empty Zermelo–Fraenkel set `∅` is HMC. -/
@[simp]
theorem isHMCZF_empty : IsHMCZF (∅ : ZFSet.{u}) :=
  isHMCZF_iff_mem_hereditarilyLt.2 (ZFSet.empty_mem_hereditarilyLt (Cardinal.aleph0_le_aleph 1))

/-- The von Neumann ordinal `ω` (`ZFSet.omega`) is countably infinite. -/
theorem isCountableInfiniteZF_omega : IsCountableInfiniteZF ZFSet.omega.{u} := by
  rw [isCountableInfiniteZF_iff, ZFSet.omega_eq_toZFSet_omega0, Ordinal.card_toZFSet,
    Ordinal.card_omega0]

/-- The von Neumann ordinal `ω` (`ZFSet.omega`) is HMC. -/
@[simp]
theorem isHMCZF_omega : IsHMCZF ZFSet.omega.{u} := by
  rw [isHMCZF_iff_mem_hereditarilyLt, ZFSet.mem_hereditarilyLt_iff,
    ZFSet.omega_eq_toZFSet_omega0, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet,
    Ordinal.card_omega0]
  exact Cardinal.aleph0_lt_aleph_one

/-- Every finite von Neumann ordinal `(n : Ordinal).toZFSet` is HMC. -/
@[simp]
theorem isHMCZF_natCast (n : ℕ) : IsHMCZF ((n : Ordinal.{u}).toZFSet) := by
  refine isHMCZF_omega.mem ?_
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.natCast_lt_omega0 n

/-- `IsHMCZF` is downward closed under subset inclusion. -/
theorem IsHMCZF.of_subset {x y : ZFSet.{u}} (h : y ⊆ x) (hx : IsHMCZF x) : IsHMCZF y :=
  isHMCZF_iff_mem_hereditarilyLt.2
    (ZFSet.mem_hereditarilyLt_of_subset h (isHMCZF_iff_mem_hereditarilyLt.1 hx))

/-- `IsHMCZF` is closed under singleton formation `{x}`. -/
theorem IsHMCZF.singleton {x : ZFSet.{u}} (hx : IsHMCZF x) : IsHMCZF ({x} : ZFSet.{u}) :=
  isHMCZF_iff_mem_hereditarilyLt.2 <|
    ZFSet.singleton_mem_hereditarilyLt (Cardinal.aleph0_le_aleph 1)
      (isHMCZF_iff_mem_hereditarilyLt.1 hx)

/-- `IsHMCZF` is closed under Kuratowski ordered pairs `ZFSet.pair x y`. -/
theorem IsHMCZF.pair {x y : ZFSet.{u}} (hx : IsHMCZF x) (hy : IsHMCZF y) :
    IsHMCZF (ZFSet.pair x y) :=
  isHMCZF_iff_mem_hereditarilyLt.2 <|
    ZFSet.kuratowskiPair_mem_hereditarilyLt (Cardinal.aleph0_le_aleph 1)
      (isHMCZF_iff_mem_hereditarilyLt.1 hx) (isHMCZF_iff_mem_hereditarilyLt.1 hy)

/-- `IsHMCZF` is closed under Cartesian products `ZFSet.prod x y`. -/
theorem IsHMCZF.prod {x y : ZFSet.{u}} (hx : IsHMCZF x) (hy : IsHMCZF y) :
    IsHMCZF (ZFSet.prod x y) :=
  isHMCZF_iff_mem_hereditarilyLt.2 <|
    ZFSet.prod_mem_hereditarilyLt (Cardinal.aleph0_le_aleph 1)
      (isHMCZF_iff_mem_hereditarilyLt.1 hx) (isHMCZF_iff_mem_hereditarilyLt.1 hy)

/-- `IsHMCZF` is closed under binary unions `x ∪ y`. -/
theorem IsHMCZF.union {x y : ZFSet.{u}} (hx : IsHMCZF x) (hy : IsHMCZF y) : IsHMCZF (x ∪ y) :=
  isHMCZF_iff_mem_hereditarilyLt.2 <|
    ZFSet.union_mem_hereditarilyLt (Cardinal.aleph0_le_aleph 1)
      (isHMCZF_iff_mem_hereditarilyLt.1 hx) (isHMCZF_iff_mem_hereditarilyLt.1 hy)

/-- `IsHMCZF` is closed under set differences `x \ y`. -/
theorem IsHMCZF.sdiff {x y : ZFSet.{u}} (hx : IsHMCZF x) : IsHMCZF (x \ y) :=
  isHMCZF_iff_mem_hereditarilyLt.2
    (ZFSet.sdiff_mem_hereditarilyLt (isHMCZF_iff_mem_hereditarilyLt.1 hx))

/-- `IsHMCZF` is closed under Zermelo separation `x.sep p`. -/
theorem IsHMCZF.sep {x : ZFSet.{u}} (p : ZFSet.{u} → Prop) (hx : IsHMCZF x) :
    IsHMCZF (x.sep p) :=
  isHMCZF_iff_mem_hereditarilyLt.2
    (ZFSet.sep_mem_hereditarilyLt p (isHMCZF_iff_mem_hereditarilyLt.1 hx))

/-- Any small countable range `ZFSet.range f` of HMC sets is HMC. -/
theorem isHMCZF_range_of_countable {α : Type*} [Countable α] [Small.{u} α] {f : α → ZFSet.{u}}
    (hf : ∀ a, IsHMCZF (f a)) : IsHMCZF (ZFSet.range f) := by
  rw [isHMCZF_iff_mem_hereditarilyLt, ZFSet.mem_hereditarilyLt_iff]
  have hrange : ZFSet.range f =
      ZFSet.iUnion (fun s : Shrink.{u} α ↦ ({f ((equivShrink α).symm s)} : ZFSet.{u})) := by
    ext z
    simp only [ZFSet.mem_range, ZFSet.mem_iUnion, ZFSet.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨equivShrink α a, by simpa using ha.symm⟩,
      fun ⟨s, hs⟩ ↦ ⟨(equivShrink α).symm s, hs.symm⟩⟩
  rw [hrange, ZFSet.transitiveClosure_iUnion]
  have : Countable (Shrink.{u} α) := (equivShrink α).surjective.countable
  have hcard_idx : Cardinal.mk (Shrink.{u} α) < Cardinal.aleph 1 :=
    Cardinal.lt_aleph_one_iff.2 Cardinal.mk_le_aleph0
  refine (Cardinal.lift_id _ ▸ ZFSet.lift_card_iUnion_le_sum_card.{u, u}).trans_lt ?_
  refine Cardinal.sum_lt_of_isRegular Cardinal.isRegular_aleph_one hcard_idx fun s ↦ ?_
  exact ZFSet.mem_hereditarilyLt_iff.1
    (isHMCZF_iff_mem_hereditarilyLt.1 ((hf ((equivShrink α).symm s)).singleton))

/-- The Zermelo–Fraenkel set `ZFSet.hereditarilyLt ℵ₁` of all HMC sets in universe `u` is itself
uncountable (`card = 2 ^ ℵ₀ ≥ ℵ₁`). -/
theorem isUncountableZF_hereditarilyLt_aleph_one :
    IsUncountableZF (ZFSet.hereditarilyLt (Cardinal.aleph 1 : Cardinal.{u})) := by
  rw [isUncountableZF_iff, ZFSet.card_hereditarilyLt_aleph_one]
  exact Cardinal.aleph_one_le_continuum

/-- Consequently, `ZFSet.hereditarilyLt ℵ₁` is not itself an HMC set. -/
theorem not_isHMCZF_hereditarilyLt_aleph_one :
    ¬ IsHMCZF (ZFSet.hereditarilyLt (Cardinal.aleph 1 : Cardinal.{u})) := fun h ↦
  isUncountableZF_hereditarilyLt_aleph_one h.isAtMostCountableZF

end HMC

/-! ### Part 2: Von Neumann naturals, Klazar's integer carrier, and fractions -/

section NaturalsAndIntegers

/-- The `n`-th von Neumann natural number in `ZFSet.{u}` (`0 ↦ ∅`, `n + 1 ↦ insert n n`). -/
def natToZF (n : ℕ) : ZFSet.{u} := ZFSet.mk (PSet.ofNat n)

/-- Definitional unfolding of `natToZF`. -/
theorem natToZF_def (n : ℕ) : natToZF.{u} n = ZFSet.mk (PSet.ofNat n) := by rfl

/-- Zero is encoded by the empty set `∅`. -/
@[simp, grind =]
theorem natToZF_zero : natToZF.{u} 0 = ∅ := by rfl

/-- Successor step for `natToZF`: `n + 1` is encoded as `insert (natToZF n) (natToZF n)`. -/
@[simp, grind =]
theorem natToZF_succ (n : ℕ) :
    natToZF.{u} (n + 1) = insert (natToZF.{u} n) (natToZF.{u} n) := by rfl

/-- `natToZF n` coincides with `(n : Ordinal).toZFSet`. -/
theorem natToZF_eq_toZFSet (n : ℕ) : natToZF.{u} n = (n : Ordinal.{u}).toZFSet :=
  ZFSet.mk_ofNat_eq_toZFSet n

/-- Every `natToZF n` belongs to `ZFSet.omega`. -/
@[simp]
theorem natToZF_mem_omega (n : ℕ) : natToZF.{u} n ∈ ZFSet.omega.{u} := by
  rw [natToZF_eq_toZFSet, ZFSet.omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.natCast_lt_omega0 n

/-- Membership in `ZFSet.omega` holds iff the element is `natToZF n` for some `n : ℕ`. -/
theorem mem_omega_iff {x : ZFSet.{u}} :
    x ∈ ZFSet.omega.{u} ↔ ∃ n : ℕ, natToZF.{u} n = x := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, (natToZF_eq_toZFSet n).trans hax⟩
  · exact ⟨n, Ordinal.natCast_lt_omega0 n, (natToZF_eq_toZFSet n).symm.trans hn⟩

/-- The encoding `natToZF : ℕ → ZFSet.{u}` is injective. -/
theorem natToZF_injective : Function.Injective natToZF.{u} := fun m n h ↦ by
  rw [natToZF_eq_toZFSet, natToZF_eq_toZFSet] at h
  exact Nat.cast_injective (Ordinal.toZFSet_injective h)

/-- Injectivity equivalence for `natToZF`. -/
@[simp]
theorem natToZF_inj {m n : ℕ} : natToZF.{u} m = natToZF.{u} n ↔ m = n :=
  natToZF_injective.eq_iff

/-- `natToZF n` equals `∅` iff `n = 0`. -/
@[simp]
theorem natToZF_eq_empty_iff {n : ℕ} : natToZF.{u} n = ∅ ↔ n = 0 := by
  rw [← natToZF_zero, natToZF_inj]

/-- Every `natToZF n` is HMC. -/
@[simp]
theorem isHMCZF_natToZF (n : ℕ) : IsHMCZF (natToZF.{u} n) := by
  rw [natToZF_eq_toZFSet]; exact isHMCZF_natCast n

/-- Klazar's set-theoretic carrier of integers `ω ∪ ((ω \ {∅}) × {∅})` in `ZFSet.{0}`. -/
def klazarIntZF : ZFSet.{0} := ZFSet.omega ∪ (ZFSet.omega \ {∅}).prod {∅}

/-- Definitional unfolding of `klazarIntZF`. -/
theorem klazarIntZF_def : klazarIntZF = ZFSet.omega ∪ (ZFSet.omega \ {∅}).prod {∅} := by rfl

/-- Klazar's integer carrier `klazarIntZF` is an HMC set. -/
theorem isHMCZF_klazarIntZF : IsHMCZF klazarIntZF :=
  isHMCZF_omega.union (isHMCZF_omega.sdiff.prod isHMCZF_empty.singleton)

/-- Encoding of `ℤ` into `klazarIntZF`: `(n : ℕ) ↦ natToZF n` (with `0 ↦ ∅`) and
`Int.negSucc n ↦ (natToZF (n + 1)).pair ∅`. -/
def intToKlazarZF : ℤ → ZFSet.{0}
  | Int.ofNat n => natToZF.{0} n
  | Int.negSucc n => (natToZF.{0} (n + 1)).pair ∅

/-- Definitional unfolding of `intToKlazarZF`. -/
theorem intToKlazarZF_def (z : ℤ) :
    intToKlazarZF z = match z with
      | Int.ofNat n => natToZF.{0} n
      | Int.negSucc n => (natToZF.{0} (n + 1)).pair ∅ := by rfl

/-- `intToKlazarZF` sends `0 : ℤ` to `∅`. -/
@[simp, grind =]
theorem intToKlazarZF_zero : intToKlazarZF 0 = ∅ := by rfl

/-- `intToKlazarZF` sends `(n : ℕ) : ℤ` to `natToZF n`. -/
@[simp, grind =]
theorem intToKlazarZF_natCast (n : ℕ) : intToKlazarZF (n : ℤ) = natToZF.{0} n := by rfl

/-- `intToKlazarZF` sends `Int.negSucc n` to `(natToZF (n + 1)).pair ∅`. -/
@[simp, grind =]
theorem intToKlazarZF_negSucc (n : ℕ) :
    intToKlazarZF (Int.negSucc n) = (natToZF.{0} (n + 1)).pair ∅ := by rfl

/-- Every encoded integer `intToKlazarZF z` belongs to `klazarIntZF`. -/
theorem intToKlazarZF_mem (z : ℤ) : intToKlazarZF z ∈ klazarIntZF := by
  rw [klazarIntZF_def, ZFSet.mem_union]
  cases z with
  | ofNat n => exact Or.inl (natToZF_mem_omega n)
  | negSucc n =>
    refine Or.inr (ZFSet.pair_mem_prod.2 ⟨?_, ZFSet.mem_singleton.2 rfl⟩)
    rw [ZFSet.mem_sdiff, ZFSet.mem_singleton, natToZF_eq_empty_iff]
    exact ⟨natToZF_mem_omega (n + 1), Nat.succ_ne_zero n⟩

/-- Membership in `klazarIntZF` holds iff the element equals `intToKlazarZF z` for some `z : ℤ`. -/
theorem mem_klazarIntZF_iff {x : ZFSet.{0}} :
    x ∈ klazarIntZF ↔ ∃ z : ℤ, intToKlazarZF z = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ intToKlazarZF_mem z⟩
  rw [klazarIntZF_def, ZFSet.mem_union] at hx
  rcases hx with hω | hprod
  · obtain ⟨n, rfl⟩ := mem_omega_iff.1 hω
    exact ⟨(n : ℤ), rfl⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 hprod
    rw [ZFSet.mem_sdiff, ZFSet.mem_singleton] at ha
    rw [ZFSet.mem_singleton] at hb
    subst hb
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 ha.1
    cases m with
    | zero => exact (ha.2 rfl).elim
    | succ n => exact ⟨Int.negSucc n, rfl⟩

private theorem natToZF_ne_pair_empty (m n : ℕ) :
    natToZF.{0} m ≠ (natToZF.{0} (n + 1)).pair ∅ := by
  intro h
  let a : ZFSet.{0} := natToZF.{0} (n + 1)
  have htrans : (natToZF.{0} m).IsTransitive := by
    rw [natToZF_eq_toZFSet]; exact (ZFSet.isOrdinal_toZFSet _).isTransitive
  have hsing : ({a} : ZFSet.{0}) ∈ natToZF.{0} m := by
    rw [h, ZFSet.pair]; exact ZFSet.mem_pair.2 (Or.inl rfl)
  have ha_mem : a ∈ natToZF.{0} m := htrans.mem_trans (ZFSet.mem_singleton.2 rfl) hsing
  rw [h, ZFSet.pair, ZFSet.mem_pair] at ha_mem
  rcases ha_mem with ha_eq | ha_eq
  · have hmem : a ∈ ({a} : ZFSet.{0}) := ZFSet.mem_singleton.2 rfl
    rw [← ha_eq] at hmem
    exact ZFSet.mem_irrefl a hmem
  · have hmem : a ∈ ({a, ∅} : ZFSet.{0}) := ZFSet.mem_pair.2 (Or.inl rfl)
    rw [← ha_eq] at hmem
    exact ZFSet.mem_irrefl a hmem

/-- The encoding `intToKlazarZF : ℤ → ZFSet.{0}` is injective. -/
theorem intToKlazarZF_injective : Function.Injective intToKlazarZF
  | Int.ofNat _, Int.ofNat _, h => congrArg Int.ofNat (natToZF_injective h)
  | Int.ofNat m₁, Int.negSucc n₂, h => (natToZF_ne_pair_empty m₁ n₂ h).elim
  | Int.negSucc n₁, Int.ofNat m₂, h => (natToZF_ne_pair_empty m₂ n₁ h.symm).elim
  | Int.negSucc _, Int.negSucc _, h =>
    congrArg Int.negSucc (Nat.succ.inj (natToZF_injective (ZFSet.pair_injective h).1))

/-- Injectivity equivalence for `intToKlazarZF`. -/
@[simp]
theorem intToKlazarZF_inj {z₁ z₂ : ℤ} :
    intToKlazarZF z₁ = intToKlazarZF z₂ ↔ z₁ = z₂ :=
  intToKlazarZF_injective.eq_iff

/-- `intToKlazarZF z` equals `∅` iff `z = 0`. -/
@[simp]
theorem intToKlazarZF_eq_empty_iff {z : ℤ} : intToKlazarZF z = ∅ ↔ z = 0 := by
  rw [← intToKlazarZF_zero, intToKlazarZF_inj]

/-- Every encoded integer `intToKlazarZF z` is an HMC set. -/
@[simp]
theorem isHMCZF_intToKlazarZF (z : ℤ) : IsHMCZF (intToKlazarZF z) :=
  isHMCZF_klazarIntZF.mem (intToKlazarZF_mem z)

/-- Canonical bijection between `ℤ` and the elements of `klazarIntZF`. -/
noncomputable def intEquivKlazarIntZF : ℤ ≃ klazarIntZF :=
  Equiv.ofBijective (fun z ↦ ⟨intToKlazarZF z, intToKlazarZF_mem z⟩)
    ⟨fun _ _ h ↦ intToKlazarZF_injective (congrArg Subtype.val h),
      fun x ↦ let ⟨z, hz⟩ := mem_klazarIntZF_iff.1 x.2; ⟨z, Subtype.ext hz⟩⟩

/-- Coercing `intEquivKlazarIntZF z` to `ZFSet.{0}` yields `intToKlazarZF z`. -/
@[simp]
theorem intEquivKlazarIntZF_apply_coe (z : ℤ) :
    (intEquivKlazarIntZF z : ZFSet.{0}) = intToKlazarZF z := by rfl

/-- Klazar's integer carrier `klazarIntZF` is countably infinite (`card = ℵ₀`). -/
theorem isCountableInfiniteZF_klazarIntZF : IsCountableInfiniteZF klazarIntZF := by
  rw [isCountableInfiniteZF_iff, ← Cardinal.lift_inj.{0, 1}, ← ZFSet.cardinalMk_coe_sort,
    ← Cardinal.mk_congr (Equiv.ulift.{1, 0}.trans intEquivKlazarIntZF), Cardinal.mk_uLift,
    Cardinal.mk_int]

end NaturalsAndIntegers

/-! ### Part 3: Fraction pairs, `KlazarRat`, and HMC fraction blocks -/

section Fractions

/-- Klazar's set of formal fraction pairs `Z = ℤ × (ℤ \ {0})`. -/
abbrev FracPair : Type := ℤ × {n : ℤ // n ≠ 0}

/-- Cross-multiplication identity relation `(k, l) ~ (m, n) ↔ k * n = l * m` on `FracPair`. -/
@[expose]
def fracRel (p q : FracPair) : Prop := p.1 * q.2.1 = p.2.1 * q.1

/-- Definitional unfolding of `fracRel`. -/
theorem fracRel_def (p q : FracPair) :
    fracRel p q = (p.1 * q.2.1 = p.2.1 * q.1) := by rfl

/-- Simp characterization of `fracRel`. -/
@[simp, grind =]
theorem fracRel_iff {p q : FracPair} :
    fracRel p q ↔ p.1 * q.2.1 = p.2.1 * q.1 := by rfl

/-- Algorithmic decidability of `fracRel` via integer equality. -/
instance instDecidableRelFracRel : DecidableRel fracRel :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 * q.2.1 = p.2.1 * q.1))

/-- `fracRel` is an equivalence relation on `FracPair`. -/
theorem equivalence_fracRel : Equivalence fracRel where
  refl p := by exact mul_comm p.1 p.2.1
  symm h := by rw [fracRel_iff] at h ⊢; linear_combination -h
  trans {p q r} hpq hqr := by
    rw [fracRel_iff] at hpq hqr ⊢
    have hmul : q.2.1 * (p.1 * r.2.1 - p.2.1 * r.1) = 0 := by
      calc q.2.1 * (p.1 * r.2.1 - p.2.1 * r.1)
          = (p.1 * q.2.1) * r.2.1 - p.2.1 * (q.2.1 * r.1) := by ring
        _ = (p.2.1 * q.1) * r.2.1 - p.2.1 * (q.1 * r.2.1) := by rw [hpq, ← hqr]
        _ = 0 := by ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left q.2.2)

/-- Setoid structure on `FracPair` induced by `fracRel`. -/
@[expose]
def fracSetoid : Setoid FracPair where
  r := fracRel
  iseqv := equivalence_fracRel

/-- Klazar's quotient type of fractions `ℚ = Z / ~`. -/
@[expose]
def KlazarRat : Type := Quotient fracSetoid

/-- Canonical projection `(m, n) ↦ [m / n]_~` into `KlazarRat`. -/
@[expose]
def mkKlazarRat (m : ℤ) (n : {k : ℤ // k ≠ 0}) : KlazarRat := Quotient.mk fracSetoid (m, n)

/-- Definitional unfolding of `mkKlazarRat`. -/
theorem mkKlazarRat_def (m : ℤ) (n : {k : ℤ // k ≠ 0}) :
    mkKlazarRat m n = Quotient.mk fracSetoid (m, n) := by rfl

/-- Two fraction classes `mkKlazarRat k l` and `mkKlazarRat m n` are equal iff `k * n.1 = l.1 * m`.
-/
@[simp]
theorem mkKlazarRat_eq_iff {k m : ℤ} {l n : {d : ℤ // d ≠ 0}} :
    mkKlazarRat k l = mkKlazarRat m n ↔ k * n.1 = l.1 * m :=
  Quotient.eq (r := fracSetoid)

/-- Equality on `KlazarRat` is decidable. -/
instance instDecidableEqKlazarRat : DecidableEq KlazarRat :=
  @Quotient.decidableEq FracPair fracSetoid instDecidableRelFracRel

private theorem fracAdd_congr {p₁ p₂ q₁ q₂ : FracPair} (hp : fracRel p₁ p₂)
    (hq : fracRel q₁ q₂) :
    fracRel (p₁.1 * q₁.2.1 + p₁.2.1 * q₁.1, ⟨p₁.2.1 * q₁.2.1, mul_ne_zero p₁.2.2 q₁.2.2⟩)
      (p₂.1 * q₂.2.1 + p₂.2.1 * q₂.1, ⟨p₂.2.1 * q₂.2.1, mul_ne_zero p₂.2.2 q₂.2.2⟩) := by
  rw [fracRel_iff] at hp hq ⊢; dsimp
  linear_combination (q₁.2.1 * q₂.2.1) * hp + (p₁.2.1 * p₂.2.1) * hq

private theorem fracNeg_congr {p₁ p₂ : FracPair} (hp : fracRel p₁ p₂) :
    fracRel (-p₁.1, p₁.2) (-p₂.1, p₂.2) := by
  rw [fracRel_iff] at hp ⊢; dsimp; linear_combination -hp

private theorem fracMul_congr {p₁ p₂ q₁ q₂ : FracPair} (hp : fracRel p₁ p₂)
    (hq : fracRel q₁ q₂) :
    fracRel (p₁.1 * q₁.1, ⟨p₁.2.1 * q₁.2.1, mul_ne_zero p₁.2.2 q₁.2.2⟩)
      (p₂.1 * q₂.1, ⟨p₂.2.1 * q₂.2.1, mul_ne_zero p₂.2.2 q₂.2.2⟩) := by
  rw [fracRel_iff] at hp hq ⊢; dsimp
  calc p₁.1 * q₁.1 * (p₂.2.1 * q₂.2.1)
      = (p₁.1 * p₂.2.1) * (q₁.1 * q₂.2.1) := by ring
    _ = (p₁.2.1 * p₂.1) * (q₁.2.1 * q₂.1) := by rw [hp, hq]
    _ = p₁.2.1 * q₁.2.1 * (p₂.1 * q₂.1) := by ring

private theorem fracInv_congr {p₁ p₂ : FracPair} (hp : fracRel p₁ p₂) :
    fracRel
      (if hm : p₁.1 = 0 then (0, (⟨1, one_ne_zero⟩ : {d : ℤ // d ≠ 0})) else (p₁.2.1, ⟨p₁.1, hm⟩))
      (if hm : p₂.1 = 0 then (0, (⟨1, one_ne_zero⟩ : {d : ℤ // d ≠ 0})) else (p₂.2.1, ⟨p₂.1, hm⟩))
      := by
  rw [fracRel_iff] at hp ⊢
  split_ifs with h₁ h₂ h₂
  · simp
  · rw [h₁, zero_mul] at hp; exact ((mul_eq_zero.1 hp.symm).elim p₁.2.2 h₂).elim
  · rw [h₂, mul_zero] at hp; exact ((mul_eq_zero.1 hp).elim h₁ p₂.2.2).elim
  · exact hp.symm

instance instZeroKlazarRat : Zero KlazarRat := ⟨mkKlazarRat 0 ⟨1, one_ne_zero⟩⟩
instance instOneKlazarRat : One KlazarRat := ⟨mkKlazarRat 1 ⟨1, one_ne_zero⟩⟩

instance instAddKlazarRat : Add KlazarRat where
  add := Quotient.map₂ (sa := fracSetoid) (sb := fracSetoid) (sc := fracSetoid)
    (fun p q : FracPair ↦
      (p.1 * q.2.1 + p.2.1 * q.1, ⟨p.2.1 * q.2.1, mul_ne_zero p.2.2 q.2.2⟩))
    (by intro _ _ hp _ _ hq; exact fracAdd_congr hp hq)

instance instNegKlazarRat : Neg KlazarRat where
  neg := Quotient.map (sa := fracSetoid) (sb := fracSetoid) (fun p : FracPair ↦ (-p.1, p.2))
    (by intro _ _ hp; exact fracNeg_congr hp)

instance instMulKlazarRat : Mul KlazarRat where
  mul := Quotient.map₂ (sa := fracSetoid) (sb := fracSetoid) (sc := fracSetoid)
    (fun p q : FracPair ↦ (p.1 * q.1, ⟨p.2.1 * q.2.1, mul_ne_zero p.2.2 q.2.2⟩))
    (by intro _ _ hp _ _ hq; exact fracMul_congr hp hq)

instance instInvKlazarRat : Inv KlazarRat where
  inv := Quotient.map (sa := fracSetoid) (sb := fracSetoid)
    (fun p : FracPair ↦
      if hm : p.1 = 0 then (0, (⟨1, one_ne_zero⟩ : {d : ℤ // d ≠ 0})) else (p.2.1, ⟨p.1, hm⟩))
    (by intro _ _ hp; exact fracInv_congr hp)

/-- Zero in `KlazarRat` is `[0 / 1]_~`. -/
theorem zero_eq_mkKlazarRat : (0 : KlazarRat) = mkKlazarRat 0 ⟨1, one_ne_zero⟩ := by rfl

/-- One in `KlazarRat` is `[1 / 1]_~`. -/
theorem one_eq_mkKlazarRat : (1 : KlazarRat) = mkKlazarRat 1 ⟨1, one_ne_zero⟩ := by rfl

/-- Addition formula on fraction classes in `KlazarRat`. -/
@[simp]
theorem mkKlazarRat_add (k m : ℤ) (l n : {d : ℤ // d ≠ 0}) :
    mkKlazarRat k l + mkKlazarRat m n =
      mkKlazarRat (k * n.1 + l.1 * m) ⟨l.1 * n.1, mul_ne_zero l.2 n.2⟩ := by rfl

/-- Negation formula on fraction classes in `KlazarRat`. -/
@[simp]
theorem mkKlazarRat_neg (m : ℤ) (n : {d : ℤ // d ≠ 0}) :
    -mkKlazarRat m n = mkKlazarRat (-m) n := by rfl

/-- Multiplication formula on fraction classes in `KlazarRat`. -/
@[simp]
theorem mkKlazarRat_mul (k m : ℤ) (l n : {d : ℤ // d ≠ 0}) :
    mkKlazarRat k l * mkKlazarRat m n =
      mkKlazarRat (k * m) ⟨l.1 * n.1, mul_ne_zero l.2 n.2⟩ := by rfl

/-- Inverse formula on nonzero fraction classes in `KlazarRat`. -/
@[simp]
theorem mkKlazarRat_inv_of_ne_zero {m : ℤ} (n : {d : ℤ // d ≠ 0}) (hm : m ≠ 0) :
    (mkKlazarRat m n)⁻¹ = mkKlazarRat n.1 ⟨m, hm⟩ := by
  change Quotient.mk fracSetoid (if h : m = 0 then _ else _) = _
  split_ifs with h
  · exact (hm h).elim
  · rfl

/-- Commutative ring structure on `KlazarRat` extending integer arithmetic. -/
instance instCommRingKlazarRat : CommRing KlazarRat where
  natCast n := mkKlazarRat n ⟨1, one_ne_zero⟩
  intCast m := mkKlazarRat m ⟨1, one_ne_zero⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun _ _ _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  zero_add a := by
    refine Quotient.inductionOn a fun _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  add_zero a := by
    refine Quotient.inductionOn a fun _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun _ _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  neg_add_cancel a := by
    refine Quotient.inductionOn a fun _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun _ _ _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  one_mul a := by
    refine Quotient.inductionOn a fun _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  mul_one a := by
    refine Quotient.inductionOn a fun _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b fun _ _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun _ _ _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun _ _ _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  zero_mul a := by
    refine Quotient.inductionOn a fun _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  mul_zero a := by
    refine Quotient.inductionOn a fun _ ↦ Quotient.sound ?_
    change fracRel _ _; simp only [fracRel_iff]; ring
  natCast_zero := by rfl
  natCast_succ n := by apply Quotient.sound; change fracRel _ _; simp only [fracRel_iff]; omega
  intCast_ofNat _ := by rfl
  intCast_negSucc n := by apply Quotient.sound; change fracRel _ _; simp only [fracRel_iff]; omega

/-- Reciprocal identity `[m / n]_~ * [n / m]_~ = 1` for every nonzero numerator `m ≠ 0`. -/
theorem mkKlazarRat_mul_inv_of_ne_zero {m : ℤ} (n : {d : ℤ // d ≠ 0}) (hm : m ≠ 0) :
    mkKlazarRat m n * mkKlazarRat n.1 ⟨m, hm⟩ = 1 := by
  rw [mkKlazarRat_mul, one_eq_mkKlazarRat, mkKlazarRat_eq_iff]; ring

/-- Field structure on `KlazarRat`. -/
instance instFieldKlazarRat : Field KlazarRat where
  exists_pair_ne := by exact ⟨0, 1, by simp [zero_eq_mkKlazarRat, one_eq_mkKlazarRat]⟩
  mul_inv_cancel a ha := by
    rcases Quotient.exists_rep a with ⟨⟨m, n⟩, rfl⟩
    change mkKlazarRat m n ≠ 0 at ha
    have hm : m ≠ 0 := fun h0 ↦ ha (by rw [h0, zero_eq_mkKlazarRat, mkKlazarRat_eq_iff]; simp)
    change mkKlazarRat m n * (mkKlazarRat m n)⁻¹ = 1
    rw [mkKlazarRat_inv_of_ne_zero n hm]
    exact mkKlazarRat_mul_inv_of_ne_zero n hm
  inv_zero := by rfl
  nnqsmul := _
  qsmul := _

private theorem fracLE_congr {p₁ p₂ q₁ q₂ : FracPair} (hp : fracRel p₁ p₂)
    (hq : fracRel q₁ q₂) :
    ((p₁.1 * p₁.2.1) * (q₁.2.1 * q₁.2.1) ≤ (p₁.2.1 * p₁.2.1) * (q₁.1 * q₁.2.1)) ↔
      ((p₂.1 * p₂.2.1) * (q₂.2.1 * q₂.2.1) ≤ (p₂.2.1 * p₂.2.1) * (q₂.1 * q₂.2.1)) := by
  rw [fracRel_iff] at hp hq
  have hpos₁ : 0 < (p₁.2.1 * p₁.2.1) * (q₁.2.1 * q₁.2.1) :=
    mul_pos (mul_self_pos.2 p₁.2.2) (mul_self_pos.2 q₁.2.2)
  have hpos₂ : 0 < (p₂.2.1 * p₂.2.1) * (q₂.2.1 * q₂.2.1) :=
    mul_pos (mul_self_pos.2 p₂.2.2) (mul_self_pos.2 q₂.2.2)
  have hid₁ :
      (p₁.1 * p₁.2.1 * (q₁.2.1 * q₁.2.1)) * ((p₂.2.1 * p₂.2.1) * (q₂.2.1 * q₂.2.1)) =
        ((p₁.2.1 * p₁.2.1) * (q₁.2.1 * q₁.2.1)) * (p₂.1 * p₂.2.1 * (q₂.2.1 * q₂.2.1)) := by
    linear_combination (p₁.2.1 * p₂.2.1 * q₁.2.1 * q₁.2.1 * q₂.2.1 * q₂.2.1) * hp
  have hid₂ :
      (p₁.2.1 * p₁.2.1 * (q₁.1 * q₁.2.1)) * ((p₂.2.1 * p₂.2.1) * (q₂.2.1 * q₂.2.1)) =
        ((p₁.2.1 * p₁.2.1) * (q₁.2.1 * q₁.2.1)) * (p₂.2.1 * p₂.2.1 * (q₂.1 * q₂.2.1)) := by
    linear_combination (p₁.2.1 * p₁.2.1 * p₂.2.1 * p₂.2.1 * q₁.2.1 * q₂.2.1) * hq
  rw [← mul_le_mul_iff_left₀ hpos₂, hid₁, hid₂, mul_le_mul_iff_right₀ hpos₁]

private theorem fracLT_iff_le_not_ge {p q : FracPair} :
    ((p.1 * p.2.1) * (q.2.1 * q.2.1) < (p.2.1 * p.2.1) * (q.1 * q.2.1)) ↔
      ((p.1 * p.2.1) * (q.2.1 * q.2.1) ≤ (p.2.1 * p.2.1) * (q.1 * q.2.1)) ∧
        ¬ ((q.1 * q.2.1) * (p.2.1 * p.2.1) ≤ (q.2.1 * q.2.1) * (p.1 * p.2.1)) :=
  ⟨fun h ↦ ⟨h.le, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

private theorem fracLT_congr {p₁ p₂ q₁ q₂ : FracPair} (hp : fracRel p₁ p₂)
    (hq : fracRel q₁ q₂) :
    ((p₁.1 * p₁.2.1) * (q₁.2.1 * q₁.2.1) < (p₁.2.1 * p₁.2.1) * (q₁.1 * q₁.2.1)) ↔
      ((p₂.1 * p₂.2.1) * (q₂.2.1 * q₂.2.1) < (p₂.2.1 * p₂.2.1) * (q₂.1 * q₂.2.1)) := by
  rw [fracLT_iff_le_not_ge, fracLT_iff_le_not_ge, fracLE_congr hp hq, fracLE_congr hq hp]

instance instLEKlazarRat : LE KlazarRat where
  le := Quotient.lift₂ (s₁ := fracSetoid) (s₂ := fracSetoid)
    (fun p q : FracPair ↦ (p.1 * p.2.1) * (q.2.1 * q.2.1) ≤ (p.2.1 * p.2.1) * (q.1 * q.2.1))
    (by intro _ _ _ _ hp hq; exact propext (fracLE_congr hp hq))

instance instLTKlazarRat : LT KlazarRat where
  lt := Quotient.lift₂ (s₁ := fracSetoid) (s₂ := fracSetoid)
    (fun p q : FracPair ↦ (p.1 * p.2.1) * (q.2.1 * q.2.1) < (p.2.1 * p.2.1) * (q.1 * q.2.1))
    (by intro _ _ _ _ hp hq; exact propext (fracLT_congr hp hq))

/-- Linear order on `KlazarRat` induced by positive-denominator cross-multiplication. -/
instance instLinearOrderKlazarRat : LinearOrder KlazarRat where
  le_refl a := by
    refine Quotient.inductionOn a fun p ↦ ?_
    change (p.1 * p.2.1) * (p.2.1 * p.2.1) ≤ (p.2.1 * p.2.1) * (p.1 * p.2.1); linarith
  le_trans a b c := by
    refine Quotient.inductionOn₃ a b c fun p q r hpq hqr ↦ ?_
    change (p.1 * p.2.1) * (q.2.1 * q.2.1) ≤ (p.2.1 * p.2.1) * (q.1 * q.2.1) at hpq
    change (q.1 * q.2.1) * (r.2.1 * r.2.1) ≤ (q.2.1 * q.2.1) * (r.1 * r.2.1) at hqr
    change (p.1 * p.2.1) * (r.2.1 * r.2.1) ≤ (p.2.1 * p.2.1) * (r.1 * r.2.1)
    have hq2 : 0 < q.2.1 * q.2.1 := mul_self_pos.2 q.2.2
    nlinarith
  le_antisymm a b := by
    refine Quotient.inductionOn₂ a b fun p q hpq hqp ↦ Quotient.sound ?_
    change (p.1 * p.2.1) * (q.2.1 * q.2.1) ≤ (p.2.1 * p.2.1) * (q.1 * q.2.1) at hpq
    change (q.1 * q.2.1) * (p.2.1 * p.2.1) ≤ (q.2.1 * q.2.1) * (p.1 * p.2.1) at hqp
    change fracRel p q; rw [fracRel_iff]
    have heq : (p.1 * p.2.1) * (q.2.1 * q.2.1) = (p.2.1 * p.2.1) * (q.1 * q.2.1) := by linarith
    have hprod : (p.2.1 * q.2.1) * (p.1 * q.2.1 - p.2.1 * q.1) = 0 := by linear_combination heq
    exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left (mul_ne_zero p.2.2 q.2.2))
  le_total a b := by
    refine Quotient.inductionOn₂ a b fun p q ↦ ?_
    change ((p.1 * p.2.1) * (q.2.1 * q.2.1) ≤ (p.2.1 * p.2.1) * (q.1 * q.2.1)) ∨
      ((q.1 * q.2.1) * (p.2.1 * p.2.1) ≤ (q.2.1 * q.2.1) * (p.1 * p.2.1))
    rcases le_total ((p.1 * p.2.1) * (q.2.1 * q.2.1)) ((p.2.1 * p.2.1) * (q.1 * q.2.1)) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  lt_iff_le_not_ge a b := by exact Quotient.inductionOn₂ a b fun _ _ ↦ fracLT_iff_le_not_ge
  toDecidableLE a b := Quotient.recOnSubsingleton₂ (s₁ := fracSetoid) (s₂ := fracSetoid) a b
    fun p q ↦ (inferInstance :
      Decidable ((p.1 * p.2.1) * (q.2.1 * q.2.1) ≤ (p.2.1 * p.2.1) * (q.1 * q.2.1)))
  toDecidableLT a b := Quotient.recOnSubsingleton₂ (s₁ := fracSetoid) (s₂ := fracSetoid) a b
    fun p q ↦ (inferInstance :
      Decidable ((p.1 * p.2.1) * (q.2.1 * q.2.1) < (p.2.1 * p.2.1) * (q.1 * q.2.1)))
  toDecidableEq := instDecidableEqKlazarRat

/-- Klazar's positive-denominator strict order criterion: when `0 < l.1` and `0 < n.1`,
`[k / l]_~ < [m / n]_~ ↔ k * n.1 < l.1 * m`. -/
theorem mkKlazarRat_lt_mkKlazarRat_iff {k m : ℤ} {l n : {d : ℤ // d ≠ 0}}
    (hl : 0 < l.1) (hn : 0 < n.1) :
    mkKlazarRat k l < mkKlazarRat m n ↔ k * n.1 < l.1 * m := by
  change (k * l.1) * (n.1 * n.1) < (l.1 * l.1) * (m * n.1) ↔ k * n.1 < l.1 * m
  have hln : 0 < l.1 * n.1 := mul_pos hl hn
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Positive-denominator non-strict order criterion on `KlazarRat`: when `0 < l.1` and `0 < n.1`,
`[k / l]_~ ≤ [m / n]_~ ↔ k * n.1 ≤ l.1 * m`. -/
theorem mkKlazarRat_le_mkKlazarRat_iff {k m : ℤ} {l n : {d : ℤ // d ≠ 0}}
    (hl : 0 < l.1) (hn : 0 < n.1) :
    mkKlazarRat k l ≤ mkKlazarRat m n ↔ k * n.1 ≤ l.1 * m := by
  change (k * l.1) * (n.1 * n.1) ≤ (l.1 * l.1) * (m * n.1) ↔ k * n.1 ≤ l.1 * m
  have hln : 0 < l.1 * n.1 := mul_pos hl hn
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private theorem exists_pos_den_mkKlazarRat (x : KlazarRat) :
    ∃ (m : ℤ) (n : {d : ℤ // d ≠ 0}), 0 < n.1 ∧ x = mkKlazarRat m n := by
  refine Quotient.inductionOn x fun ⟨m, n⟩ ↦ ?_
  rcases lt_or_gt_of_ne n.2 with hneg | hpos
  · refine ⟨-m, ⟨-n.1, neg_ne_zero.2 n.2⟩, neg_pos.2 hneg, ?_⟩
    change mkKlazarRat m n = mkKlazarRat (-m) ⟨-n.1, neg_ne_zero.2 n.2⟩
    rw [mkKlazarRat_eq_iff]; ring
  · exact ⟨m, n, hpos, rfl⟩

instance instIsOrderedAddMonoidKlazarRat : IsOrderedAddMonoid KlazarRat where
  add_le_add_left a b hab c := by
    obtain ⟨ka, la, hla, rfl⟩ := exists_pos_den_mkKlazarRat a
    obtain ⟨kb, lb, hlb, rfl⟩ := exists_pos_den_mkKlazarRat b
    obtain ⟨kc, lc, hlc, rfl⟩ := exists_pos_den_mkKlazarRat c
    rw [mkKlazarRat_le_mkKlazarRat_iff hla hlb] at hab
    rw [mkKlazarRat_add, mkKlazarRat_add,
      mkKlazarRat_le_mkKlazarRat_iff (mul_pos hla hlc) (mul_pos hlb hlc)]
    dsimp only at *
    have hlc2 : 0 < lc.1 * lc.1 := mul_pos hlc hlc
    nlinarith

instance instZeroLEOneClassKlazarRat : ZeroLEOneClass KlazarRat where
  zero_le_one := by
    rw [zero_eq_mkKlazarRat, one_eq_mkKlazarRat,
      mkKlazarRat_le_mkKlazarRat_iff zero_lt_one zero_lt_one]
    simp

/-- `KlazarRat` is a strict ordered ring (hence a linearly ordered field). -/
instance instIsStrictOrderedRingKlazarRat : IsStrictOrderedRing KlazarRat :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    obtain ⟨ka, la, hla, rfl⟩ := exists_pos_den_mkKlazarRat a
    obtain ⟨kb, lb, hlb, rfl⟩ := exists_pos_den_mkKlazarRat b
    rw [zero_eq_mkKlazarRat, mkKlazarRat_lt_mkKlazarRat_iff zero_lt_one hla] at ha
    rw [zero_eq_mkKlazarRat, mkKlazarRat_lt_mkKlazarRat_iff zero_lt_one hlb] at hb
    rw [zero_eq_mkKlazarRat, mkKlazarRat_mul,
      mkKlazarRat_lt_mkKlazarRat_iff zero_lt_one (mul_pos hla hlb)]
    simp only [zero_mul, one_mul] at ha hb ⊢
    exact mul_pos ha hb

private theorem klazarRatToRat_congr (p q : FracPair) (hpq : fracRel p q) :
    (p.1 : ℚ) / (p.2.1 : ℚ) = (q.1 : ℚ) / (q.2.1 : ℚ) := by
  rw [fracRel_iff] at hpq
  have hcast : (p.1 : ℚ) * (q.2.1 : ℚ) = (p.2.1 : ℚ) * (q.1 : ℚ) := by exact_mod_cast hpq
  rw [div_eq_div_iff (Int.cast_ne_zero.2 p.2.2) (Int.cast_ne_zero.2 q.2.2)]
  linear_combination hcast

/-- Canonical ordered ring isomorphism `KlazarRat ≃+*o ℚ` identifying Klazar's quotient field of
fractions with Lean's `ℚ`. -/
def klazarRatOrderRingIso : KlazarRat ≃+*o ℚ where
  toFun := Quotient.lift (s := fracSetoid) (fun p : FracPair ↦ (p.1 : ℚ) / (p.2.1 : ℚ))
    (by intro p q hpq; exact klazarRatToRat_congr p q hpq)
  invFun q := mkKlazarRat q.num ⟨(q.den : ℤ), Int.natCast_ne_zero.2 q.den_nz⟩
  left_inv x := by
    refine Quotient.inductionOn x fun ⟨m, n⟩ ↦ ?_
    let r : ℚ := (m : ℚ) / (n.1 : ℚ)
    change mkKlazarRat r.num ⟨(r.den : ℤ), _⟩ = mkKlazarRat m n
    rw [mkKlazarRat_eq_iff]
    have hr : (r.num : ℚ) / (r.den : ℚ) = (m : ℚ) / (n.1 : ℚ) := Rat.num_div_den r
    have hmul := (div_eq_div_iff (Nat.cast_ne_zero.2 r.den_nz) (Int.cast_ne_zero.2 n.2)).1 hr
    exact_mod_cast hmul.trans (mul_comm (m : ℚ) (r.den : ℚ))
  right_inv q := by exact Rat.num_div_den q
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y fun p q ↦ ?_
    change ((p.1 * q.1 : ℤ) : ℚ) / ((p.2.1 * q.2.1 : ℤ) : ℚ) =
      ((p.1 : ℚ) / (p.2.1 : ℚ)) * ((q.1 : ℚ) / (q.2.1 : ℚ))
    push_cast
    exact (div_mul_div_comm (p.1 : ℚ) (p.2.1 : ℚ) (q.1 : ℚ) (q.2.1 : ℚ)).symm
  map_add' x y := by
    refine Quotient.inductionOn₂ x y fun p q ↦ ?_
    change ((p.1 * q.2.1 + p.2.1 * q.1 : ℤ) : ℚ) / ((p.2.1 * q.2.1 : ℤ) : ℚ) =
      ((p.1 : ℚ) / (p.2.1 : ℚ)) + ((q.1 : ℚ) / (q.2.1 : ℚ))
    rw [div_add_div _ _ (Int.cast_ne_zero.2 p.2.2) (Int.cast_ne_zero.2 q.2.2)]
    push_cast; rfl
  map_le_map_iff' {x y} := by
    obtain ⟨k, l, hl, rfl⟩ := exists_pos_den_mkKlazarRat x
    obtain ⟨m, n, hn, rfl⟩ := exists_pos_den_mkKlazarRat y
    change (k : ℚ) / (l.1 : ℚ) ≤ (m : ℚ) / (n.1 : ℚ) ↔ mkKlazarRat k l ≤ mkKlazarRat m n
    rw [div_le_div_iff₀ (Int.cast_pos.2 hl) (Int.cast_pos.2 hn),
      mkKlazarRat_le_mkKlazarRat_iff hl hn, mul_comm (m : ℚ) (l.1 : ℚ)]
    exact_mod_cast Iff.rfl

/-- `klazarRatOrderRingIso` sends `mkKlazarRat m n` to `(m : ℚ) / (n.1 : ℚ)`. -/
@[simp]
theorem klazarRatOrderRingIso_mkKlazarRat (m : ℤ) (n : {d : ℤ // d ≠ 0}) :
    klazarRatOrderRingIso (mkKlazarRat m n) = (m : ℚ) / (n.1 : ℚ) := by rfl

/-- Inverse of `klazarRatOrderRingIso` evaluated at `q : ℚ`. -/
theorem klazarRatOrderRingIso_symm_apply (q : ℚ) :
    klazarRatOrderRingIso.symm q =
      mkKlazarRat q.num ⟨(q.den : ℤ), Int.natCast_ne_zero.2 q.den_nz⟩ := by rfl

/-- A fraction `q : KlazarRat` is integral when it has the form `[m / 1]_~` for some `m : ℤ`. -/
def IsIntegralKlazarRat (q : KlazarRat) : Prop :=
  ∃ m : ℤ, q = mkKlazarRat m ⟨1, one_ne_zero⟩

/-- Definitional unfolding of `IsIntegralKlazarRat`. -/
theorem isIntegralKlazarRat_def (q : KlazarRat) :
    IsIntegralKlazarRat q = (∃ m : ℤ, q = mkKlazarRat m ⟨1, one_ne_zero⟩) := by rfl

/-- Simp characterization of `IsIntegralKlazarRat`. -/
@[simp, grind =]
theorem isIntegralKlazarRat_iff {q : KlazarRat} :
    IsIntegralKlazarRat q ↔ ∃ m : ℤ, q = mkKlazarRat m ⟨1, one_ne_zero⟩ := by rfl

/-- The subring of integral fractions `{[m / 1]_~ | m ∈ ℤ}` inside `KlazarRat`. -/
def integralKlazarRatSubring : Subring KlazarRat where
  carrier := {q | IsIntegralKlazarRat q}
  mul_mem' := by rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩; exact ⟨m₁ * m₂, by rw [mkKlazarRat_mul]; simp⟩
  one_mem' := by exact ⟨1, one_eq_mkKlazarRat⟩
  add_mem' := by rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩; exact ⟨m₁ + m₂, by rw [mkKlazarRat_add]; simp⟩
  zero_mem' := by exact ⟨0, zero_eq_mkKlazarRat⟩
  neg_mem' := by rintro _ ⟨m, rfl⟩; exact ⟨-m, mkKlazarRat_neg m ⟨1, one_ne_zero⟩⟩

/-- Membership in `integralKlazarRatSubring` coincides with `IsIntegralKlazarRat`. -/
@[simp]
theorem mem_integralKlazarRatSubring_iff {q : KlazarRat} :
    q ∈ integralKlazarRatSubring ↔ IsIntegralKlazarRat q := by rfl

/-- Ring isomorphism `ℤ ≃+* integralKlazarRatSubring` given by `m ↦ [m / 1]_~`. -/
def intToIntegralKlazarRatRingEquiv : ℤ ≃+* integralKlazarRatSubring where
  toFun m := ⟨mkKlazarRat m ⟨1, one_ne_zero⟩, by
    rw [mem_integralKlazarRatSubring_iff]; exact ⟨m, rfl⟩⟩
  invFun q := (klazarRatOrderRingIso q.1).num
  left_inv m := by simp [klazarRatOrderRingIso_mkKlazarRat]
  right_inv q := by
    obtain ⟨m, hm⟩ := mem_integralKlazarRatSubring_iff.1 q.2
    apply Subtype.ext; simp [hm, klazarRatOrderRingIso_mkKlazarRat]
  map_mul' m₁ m₂ := by
    apply Subtype.ext
    rw [Subring.coe_mul, mkKlazarRat_mul]; simp
  map_add' m₁ m₂ := by
    apply Subtype.ext
    rw [Subring.coe_add, mkKlazarRat_add]; simp

/-- Evaluating `intToIntegralKlazarRatRingEquiv` at `m : ℤ` gives `[m / 1]_~`. -/
theorem intToIntegralKlazarRatRingEquiv_apply_coe (m : ℤ) :
    (intToIntegralKlazarRatRingEquiv m : KlazarRat) = mkKlazarRat m ⟨1, one_ne_zero⟩ := by rfl

/-- Zermelo–Fraenkel equivalence block `[m / n]_~` of a fraction pair `p : FracPair` inside
`klazarIntZF × (klazarIntZF \ {∅})`. -/
noncomputable def fracBlockZF (p : FracPair) : ZFSet.{0} :=
  ZFSet.range fun q : {q : FracPair // fracRel p q} ↦
    (intToKlazarZF q.1.1).pair (intToKlazarZF q.1.2.1)

/-- Definitional unfolding of `fracBlockZF`. -/
theorem fracBlockZF_def (p : FracPair) :
    fracBlockZF p = ZFSet.range fun q : {q : FracPair // fracRel p q} ↦
      (intToKlazarZF q.1.1).pair (intToKlazarZF q.1.2.1) := by rfl

/-- Membership characterization for `fracBlockZF p`. -/
@[simp, grind =]
theorem mem_fracBlockZF_iff {p : FracPair} {z : ZFSet.{0}} :
    z ∈ fracBlockZF p ↔
      ∃ q : FracPair, fracRel p q ∧ (intToKlazarZF q.1).pair (intToKlazarZF q.2.1) = z := by
  rw [fracBlockZF_def, ZFSet.mem_range]
  exact ⟨fun ⟨⟨q, hq⟩, hz⟩ ↦ ⟨q, hq, hz⟩, fun ⟨q, hq, hz⟩ ↦ ⟨⟨q, hq⟩, hz⟩⟩

/-- Every fraction block `fracBlockZF p` is a subset of `klazarIntZF × (klazarIntZF \ {∅})`. -/
theorem fracBlockZF_subset_prod (p : FracPair) :
    fracBlockZF p ⊆ klazarIntZF.prod (klazarIntZF \ {∅}) := by
  intro z hz
  obtain ⟨q, _, rfl⟩ := mem_fracBlockZF_iff.1 hz
  refine ZFSet.pair_mem_prod.2 ⟨intToKlazarZF_mem q.1, ?_⟩
  rw [ZFSet.mem_sdiff, ZFSet.mem_singleton, intToKlazarZF_eq_empty_iff]
  exact ⟨intToKlazarZF_mem q.2.1, q.2.2⟩

/-- Two Zermelo–Fraenkel fraction blocks coincide iff their representing pairs satisfy `fracRel`. -/
@[simp]
theorem fracBlockZF_eq_iff {p q : FracPair} :
    fracBlockZF p = fracBlockZF q ↔ fracRel p q := by
  refine ⟨fun h ↦ ?_, fun hpq ↦ ?_⟩
  · have hp_mem : (intToKlazarZF p.1).pair (intToKlazarZF p.2.1) ∈ fracBlockZF p :=
      mem_fracBlockZF_iff.2 ⟨p, equivalence_fracRel.refl p, rfl⟩
    rw [h] at hp_mem
    obtain ⟨⟨rk, rl⟩, hqr, hrp⟩ := mem_fracBlockZF_iff.1 hp_mem
    obtain ⟨hk, hl⟩ := ZFSet.pair_injective hrp
    have hrk : rk = p.1 := intToKlazarZF_injective hk
    have hrl : rl = p.2 := Subtype.ext (intToKlazarZF_injective hl)
    subst hrk hrl
    exact equivalence_fracRel.symm hqr
  · ext z; simp only [mem_fracBlockZF_iff]
    exact ⟨fun ⟨r, hpr, hrz⟩ ↦ ⟨r, equivalence_fracRel.trans (equivalence_fracRel.symm hpq) hpr,
      hrz⟩, fun ⟨r, hqr, hrz⟩ ↦ ⟨r, equivalence_fracRel.trans hpq hqr, hrz⟩⟩

/-- Every fraction block `fracBlockZF p` is countably infinite (`card = ℵ₀`). -/
theorem isCountableInfiniteZF_fracBlockZF (p : FracPair) :
    IsCountableInfiniteZF (fracBlockZF p) := by
  rw [isCountableInfiniteZF_iff]
  refine le_antisymm ?_ ?_
  · have hle := Cardinal.lift_le.1 (ZFSet.lift_card_range_le.{0, 0}
      (f := fun q : {q : FracPair // fracRel p q} ↦
        (intToKlazarZF q.1.1).pair (intToKlazarZF q.1.2.1)))
    exact hle.trans Cardinal.mk_le_aleph0
  · let scale : ULift.{1} ℕ+ → fracBlockZF p := fun ⟨k⟩ ↦
      ⟨(intToKlazarZF (p.1 * (k : ℤ))).pair (intToKlazarZF (p.2.1 * (k : ℤ))),
        mem_fracBlockZF_iff.2 ⟨(p.1 * (k : ℤ),
          ⟨p.2.1 * (k : ℤ), mul_ne_zero p.2.2 (Int.natCast_ne_zero.2 k.ne_zero)⟩),
          by rw [fracRel_iff]; dsimp; ring, rfl⟩⟩
    have hinj : Function.Injective scale := fun ⟨k₁⟩ ⟨k₂⟩ hk ↦ by
      have hden := intToKlazarZF_injective (ZFSet.pair_injective (congrArg Subtype.val hk)).2
      have hcast : ((k₁ : ℕ) : ℤ) = ((k₂ : ℕ) : ℤ) := mul_left_cancel₀ p.2.2 hden
      exact congrArg ULift.up (PNat.coe_injective (Int.ofNat.inj hcast))
    have hmk := Cardinal.mk_le_of_injective hinj
    rw [ZFSet.cardinalMk_coe_sort, Cardinal.mk_uLift, Cardinal.mk_pnat, Cardinal.lift_le] at hmk
    exact hmk

/-- Every fraction block `fracBlockZF p` is an HMC set. -/
theorem isHMCZF_fracBlockZF (p : FracPair) : IsHMCZF (fracBlockZF p) :=
  isHMCZF_range_of_countable fun q ↦
    (isHMCZF_intToKlazarZF q.1.1).pair (isHMCZF_intToKlazarZF q.1.2.1)

/-- Encoding of `q : ℚ` as its Zermelo–Fraenkel fraction equivalence block in `ZFSet.{0}`, lifted
from `fracBlockZF` along `klazarRatOrderRingIso.symm`. -/
noncomputable def ratToZF (q : ℚ) : ZFSet.{0} :=
  Quotient.lift (s := fracSetoid) fracBlockZF (fun _ _ hpq ↦ fracBlockZF_eq_iff.2 hpq)
    (klazarRatOrderRingIso.symm q)

/-- Explicit formula for `ratToZF q` in terms of `fracBlockZF`. -/
theorem ratToZF_def (q : ℚ) :
    ratToZF q = fracBlockZF (q.num, ⟨(q.den : ℤ), Int.natCast_ne_zero.2 q.den_nz⟩) := by rfl

/-- The Zermelo–Fraenkel fraction encoding `ratToZF : ℚ → ZFSet.{0}` is injective. -/
theorem ratToZF_injective : Function.Injective ratToZF := by
  have hinj_lift : Function.Injective
      (Quotient.lift (s := fracSetoid) fracBlockZF fun _ _ hpq ↦ fracBlockZF_eq_iff.2 hpq) :=
    fun x y ↦ Quotient.inductionOn₂ x y fun _ _ hpq ↦ Quotient.sound (fracBlockZF_eq_iff.1 hpq)
  exact hinj_lift.comp klazarRatOrderRingIso.symm.injective

/-- Injectivity equivalence for `ratToZF`. -/
@[simp]
theorem ratToZF_inj {q₁ q₂ : ℚ} : ratToZF q₁ = ratToZF q₂ ↔ q₁ = q₂ := ratToZF_injective.eq_iff

/-- Every encoded rational number `ratToZF q` is a countably infinite Zermelo–Fraenkel set. -/
theorem isCountableInfiniteZF_ratToZF (q : ℚ) : IsCountableInfiniteZF (ratToZF q) := by
  rw [ratToZF_def]; exact isCountableInfiniteZF_fracBlockZF _

/-- Every encoded rational number `ratToZF q` is an HMC set. -/
@[simp]
theorem isHMCZF_ratToZF (q : ℚ) : IsHMCZF (ratToZF q) := by
  rw [ratToZF_def]; exact isHMCZF_fracBlockZF _

end Fractions

/-! ### Part 4: Zermelo–Fraenkel graphs of `ℕ+`-indexed rational sequences -/

section SequenceGraphs

/-- Zermelo–Fraenkel graph of a `ℕ+`-indexed rational sequence `a : ℕ+ → ℚ`, defined as the set of
Kuratowski ordered pairs `{(n, a_n) | n ∈ ω \ {∅}}`. -/
noncomputable def ratSeqGraphZF (a : ℕ+ → ℚ) : ZFSet.{0} :=
  ZFSet.range fun n : ℕ+ ↦ (natToZF.{0} (n : ℕ)).pair (ratToZF (a n))

/-- Definitional unfolding of `ratSeqGraphZF`. -/
theorem ratSeqGraphZF_def (a : ℕ+ → ℚ) :
    ratSeqGraphZF a = ZFSet.range fun n : ℕ+ ↦ (natToZF.{0} (n : ℕ)).pair (ratToZF (a n)) := by rfl

/-- Membership characterization for `ratSeqGraphZF a`. -/
@[simp, grind =]
theorem mem_ratSeqGraphZF_iff {a : ℕ+ → ℚ} {z : ZFSet.{0}} :
    z ∈ ratSeqGraphZF a ↔ ∃ n : ℕ+, (natToZF.{0} (n : ℕ)).pair (ratToZF (a n)) = z := by
  rw [ratSeqGraphZF_def, ZFSet.mem_range]

/-- An ordered pair `(natToZF n, w)` lies in `ratSeqGraphZF a` iff `w = ratToZF (a n)`. -/
theorem pair_mem_ratSeqGraphZF_iff {a : ℕ+ → ℚ} {n : ℕ+} {w : ZFSet.{0}} :
    (natToZF.{0} (n : ℕ)).pair w ∈ ratSeqGraphZF a ↔ w = ratToZF (a n) := by
  rw [mem_ratSeqGraphZF_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hw ↦ ⟨n, hw ▸ rfl⟩⟩
  obtain ⟨hmn, hw⟩ := ZFSet.pair_injective hm
  have hmn' : m = n := PNat.coe_injective (natToZF_injective hmn)
  subst hmn'; exact hw.symm

/-- `ratSeqGraphZF a` is a Zermelo–Fraenkel function (`ZFSet.IsFunc`) from `ω \ {∅}` to
`ZFSet.range ratToZF`. -/
theorem ratSeqGraphZF_isFunc (a : ℕ+ → ℚ) :
    ZFSet.IsFunc (ZFSet.omega \ {∅}) (ZFSet.range ratToZF) (ratSeqGraphZF a) := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := mem_ratSeqGraphZF_iff.1 hz
    refine ZFSet.pair_mem_prod.2 ⟨?_, ZFSet.mem_range_self (a n)⟩
    rw [ZFSet.mem_sdiff, ZFSet.mem_singleton, natToZF_eq_empty_iff]
    exact ⟨natToZF_mem_omega (n : ℕ), n.ne_zero⟩
  · rw [ZFSet.mem_sdiff, ZFSet.mem_singleton] at hx
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 hx.1
    have hm0 : m ≠ 0 := fun h0 ↦ hx.2 (by simp [h0])
    let n : ℕ+ := ⟨m, Nat.pos_of_ne_zero hm0⟩
    exact ⟨ratToZF (a n), (pair_mem_ratSeqGraphZF_iff (a := a) (n := n)).2 rfl,
      fun _ hw ↦ (pair_mem_ratSeqGraphZF_iff (a := a) (n := n)).1 hw⟩

/-- The sequence-graph encoding `ratSeqGraphZF : (ℕ+ → ℚ) → ZFSet.{0}` is injective. -/
theorem ratSeqGraphZF_injective : Function.Injective ratSeqGraphZF := fun a b hab ↦ by
  funext n
  have hmem : (natToZF.{0} (n : ℕ)).pair (ratToZF (a n)) ∈ ratSeqGraphZF b := by
    rw [← hab]; exact (pair_mem_ratSeqGraphZF_iff (a := a) (n := n)).2 rfl
  exact ratToZF_injective (pair_mem_ratSeqGraphZF_iff.1 hmem)

/-- Every rational sequence graph `ratSeqGraphZF a` is countably infinite (`card = ℵ₀`). -/
theorem isCountableInfiniteZF_ratSeqGraphZF (a : ℕ+ → ℚ) :
    IsCountableInfiniteZF (ratSeqGraphZF a) := by
  rw [isCountableInfiniteZF_iff]
  refine le_antisymm ?_ ?_
  · have hle := Cardinal.lift_le.1 (ZFSet.lift_card_range_le.{0, 0}
      (f := fun n : ℕ+ ↦ (natToZF.{0} (n : ℕ)).pair (ratToZF (a n))))
    exact hle.trans Cardinal.mk_le_aleph0
  · let emb : ULift.{1} ℕ+ → ratSeqGraphZF a := fun ⟨n⟩ ↦
      ⟨(natToZF.{0} (n : ℕ)).pair (ratToZF (a n)), mem_ratSeqGraphZF_iff.2 ⟨n, rfl⟩⟩
    have hinj : Function.Injective emb := fun ⟨n₁⟩ ⟨n₂⟩ h ↦
      congrArg ULift.up
        (PNat.coe_injective (natToZF_injective (ZFSet.pair_injective (congrArg Subtype.val h)).1))
    have hmk := Cardinal.mk_le_of_injective hinj
    rw [ZFSet.cardinalMk_coe_sort, Cardinal.mk_uLift, Cardinal.mk_pnat, Cardinal.lift_le] at hmk
    exact hmk

/-- Every rational sequence graph `ratSeqGraphZF a` is an HMC set. -/
theorem isHMCZF_ratSeqGraphZF (a : ℕ+ → ℚ) : IsHMCZF (ratSeqGraphZF a) :=
  isHMCZF_range_of_countable fun n ↦ (isHMCZF_natToZF (n : ℕ)).pair (isHMCZF_ratToZF (a n))

end SequenceGraphs

/-! ### Part 5: Failure of LUBP in `ℚ` and Dedekind cuts -/

section DedekindAndNonLUBP

/-- The set `{α ∈ ℚ | α ^ 2 < 2}` witnessing the failure of the least upper bound property in `ℚ`.
-/
def ratSqLtTwo : Set ℚ := {α : ℚ | α ^ 2 < 2}

/-- Definitional unfolding of `ratSqLtTwo`. -/
theorem ratSqLtTwo_def : ratSqLtTwo = {α : ℚ | α ^ 2 < 2} := by rfl

/-- Membership characterization for `ratSqLtTwo`. -/
@[simp, grind =]
theorem mem_ratSqLtTwo_iff {α : ℚ} : α ∈ ratSqLtTwo ↔ α ^ 2 < 2 := by rfl

/-- `ratSqLtTwo` is nonempty (`1 ∈ ratSqLtTwo`). -/
theorem ratSqLtTwo_nonempty : ratSqLtTwo.Nonempty :=
  ⟨1, by rw [mem_ratSqLtTwo_iff]; norm_num⟩

/-- `ratSqLtTwo` is bounded from above in `ℚ` (`2` is an upper bound). -/
theorem bddAbove_ratSqLtTwo : BddAbove ratSqLtTwo := by
  refine ⟨2, fun α hα ↦ ?_⟩
  rw [mem_ratSqLtTwo_iff] at hα
  by_contra! hgt; nlinarith

private theorem rat_sq_ne_two (s : ℚ) : s ^ 2 ≠ 2 := by
  intro hsq
  let p : ℕ := s.num.natAbs
  let q : ℕ := s.den
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.den_nz
  have hnum_sq : (s.num : ℚ) ^ 2 = 2 * (q : ℚ) ^ 2 := by
    have h1 : ((s.num : ℚ) / (q : ℚ)) ^ 2 = 2 := by rwa [Rat.num_div_den s]
    rwa [div_pow, div_eq_iff (pow_ne_zero 2 hq0)] at h1
  have hp_sq_int : (p : ℤ) ^ 2 = 2 * (q : ℤ) ^ 2 := by
    have h_int : s.num ^ 2 = 2 * (q : ℤ) ^ 2 := by exact_mod_cast hnum_sq
    dsimp [p]; rwa [Int.natAbs_sq]
  have hp_sq : p ^ 2 = 2 * q ^ 2 := by exact_mod_cast hp_sq_int
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨q ^ 2, hp_sq⟩
  have hq_sq : q ^ 2 = 2 * k ^ 2 := by rw [hk] at hp_sq; nlinarith
  have hdvd_q : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hq_sq⟩
  have hdvd_gcd : 2 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨k, hk⟩ hdvd_q
  have hcop : Nat.gcd p q = 1 := s.reduced
  rw [hcop] at hdvd_gcd; omega

private def mobiusSqrtTwoStep (s : ℚ) : ℚ := (2 * s + 2) / (s + 2)

private theorem mobiusSqrtTwoStep_sub (s : ℚ) (hs : 0 < s) :
    mobiusSqrtTwoStep s - s = (2 - s ^ 2) / (s + 2) := by
  have hden : s + 2 ≠ 0 := by linarith
  dsimp [mobiusSqrtTwoStep]; field_simp [hden]; ring

private theorem two_sub_mobiusSqrtTwoStep_sq (s : ℚ) (hs : 0 < s) :
    2 - (mobiusSqrtTwoStep s) ^ 2 = 2 * (2 - s ^ 2) / (s + 2) ^ 2 := by
  have hden : s + 2 ≠ 0 := by linarith
  dsimp [mobiusSqrtTwoStep]; field_simp [hden]; ring

/-- The nonempty bounded-above rational set `{α ∈ ℚ | α ^ 2 < 2}` has no least upper bound in `ℚ`.
-/
theorem not_exists_isLUB_ratSqLtTwo : ¬ ∃ s : ℚ, IsLUB ratSqLtTwo s := by
  rintro ⟨s, hs_ub, hs_lub⟩
  have hs1 : (1 : ℚ) ≤ s := hs_ub (by rw [mem_ratSqLtTwo_iff]; norm_num)
  have hs_pos : 0 < s := by linarith
  have hs_den : 0 < s + 2 := by linarith
  rcases lt_trichotomy (s ^ 2) 2 with hlt | heq | hgt
  · let t : ℚ := mobiusSqrtTwoStep s
    have hst : s < t := by
      have hdiff : 0 < t - s := by
        rw [mobiusSqrtTwoStep_sub s hs_pos]; exact div_pos (by linarith) hs_den
      linarith
    have ht_mem : t ∈ ratSqLtTwo := by
      rw [mem_ratSqLtTwo_iff]
      have hsq : 0 < 2 - t ^ 2 := by
        rw [two_sub_mobiusSqrtTwoStep_sq s hs_pos]
        exact div_pos (by linarith) (pow_pos hs_den 2)
      linarith
    exact (hs_ub ht_mem).not_gt hst
  · exact rat_sq_ne_two s heq
  · let u : ℚ := mobiusSqrtTwoStep s
    have hus : u < s := by
      have hdiff : u - s < 0 := by
        rw [mobiusSqrtTwoStep_sub s hs_pos]
        exact div_neg_of_neg_of_pos (by linarith) hs_den
      linarith
    have hu_pos : 0 < u := div_pos (by linarith) hs_den
    have hu_sq : 2 < u ^ 2 := by
      have hsq : 2 - u ^ 2 < 0 := by
        rw [two_sub_mobiusSqrtTwoStep_sq s hs_pos]
        exact div_neg_of_neg_of_pos (by linarith) (pow_pos hs_den 2)
      linarith
    have hu_ub : u ∈ upperBounds ratSqLtTwo := by
      intro α hα; rw [mem_ratSqLtTwo_iff] at hα; by_contra! hgt_u; nlinarith
    exact (hs_lub hu_ub).not_gt hus

/-- A subset `X ⊆ ℚ` is a Dedekind cut when both `X` and `ℚ \ X` are nonempty, `X` is downward
closed under `<`, and `X` has no greatest element. -/
def IsDedekindCut (X : Set ℚ) : Prop :=
  X.Nonempty ∧ (Set.univ \ X).Nonempty ∧
    (∀ ⦃a b : ℚ⦄, b ∈ X → a < b → a ∈ X) ∧ (∀ b ∈ X, ∃ c ∈ X, b < c)

/-- Definitional unfolding of `IsDedekindCut`. -/
theorem isDedekindCut_def (X : Set ℚ) :
    IsDedekindCut X =
      (X.Nonempty ∧ (Set.univ \ X).Nonempty ∧
        (∀ ⦃a b : ℚ⦄, b ∈ X → a < b → a ∈ X) ∧ (∀ b ∈ X, ∃ c ∈ X, b < c)) := by rfl

/-- Simp characterization of `IsDedekindCut`. -/
@[simp, grind =]
theorem isDedekindCut_iff {X : Set ℚ} :
    IsDedekindCut X ↔
      X.Nonempty ∧ (Set.univ \ X).Nonempty ∧
        (∀ ⦃a b : ℚ⦄, b ∈ X → a < b → a ∈ X) ∧ (∀ b ∈ X, ∃ c ∈ X, b < c) := by rfl

/-- Every rational number `r : ℚ` determines a rational Dedekind cut `Set.Iio r = {a ∈ ℚ | a < r}`.
-/
theorem isDedekindCut_Iio (r : ℚ) : IsDedekindCut (Set.Iio r) := by
  rw [isDedekindCut_iff]
  refine ⟨⟨r - 1, by simp⟩, ⟨r, by simp⟩, fun a b hb hab ↦ hab.trans hb, fun b hb ↦ ?_⟩
  refine ⟨(b + r) / 2, ?_, ?_⟩ <;> (simp only [Set.mem_Iio] at hb ⊢; linarith)

/-- The Dedekind cut `{α ∈ ℚ | α ≤ 0 ∨ α ^ 2 < 2}` representing the irrational real number `√2`. -/
def sqrtTwoDedekindCut : Set ℚ := {α : ℚ | α ≤ 0 ∨ α ^ 2 < 2}

/-- Definitional unfolding of `sqrtTwoDedekindCut`. -/
theorem sqrtTwoDedekindCut_def : sqrtTwoDedekindCut = {α : ℚ | α ≤ 0 ∨ α ^ 2 < 2} := by rfl

/-- Membership characterization for `sqrtTwoDedekindCut`. -/
@[simp, grind =]
theorem mem_sqrtTwoDedekindCut_iff {α : ℚ} :
    α ∈ sqrtTwoDedekindCut ↔ α ≤ 0 ∨ α ^ 2 < 2 := by rfl

/-- `sqrtTwoDedekindCut` satisfies all axioms of a Dedekind cut on `ℚ`. -/
theorem isDedekindCut_sqrtTwoDedekindCut : IsDedekindCut sqrtTwoDedekindCut := by
  rw [isDedekindCut_iff]
  refine ⟨⟨0, by simp⟩, ⟨2, by simp; norm_num⟩, ?_, ?_⟩
  · intro a b hb hab
    rw [mem_sqrtTwoDedekindCut_iff] at hb ⊢
    rcases le_or_gt a 0 with ha0 | ha_pos
    · exact Or.inl ha0
    · rcases hb with hb0 | hb_sq
      · linarith
      · exact Or.inr (by nlinarith)
  · intro b hb
    rw [mem_sqrtTwoDedekindCut_iff] at hb
    rcases le_or_gt b 0 with hb0 | hb_pos
    · exact ⟨1, mem_sqrtTwoDedekindCut_iff.2 (Or.inr (by norm_num)), by linarith⟩
    · rcases hb with hb0 | hb_sq
      · linarith
      · let c : ℚ := mobiusSqrtTwoStep b
        have hb_den : 0 < b + 2 := by linarith
        have hbc : b < c := by
          have hdiff : 0 < c - b := by
            rw [mobiusSqrtTwoStep_sub b hb_pos]; exact div_pos (by linarith) hb_den
          linarith
        have hc_sq : c ^ 2 < 2 := by
          have hsq : 0 < 2 - c ^ 2 := by
            rw [two_sub_mobiusSqrtTwoStep_sq b hb_pos]
            exact div_pos (by linarith) (pow_pos hb_den 2)
          linarith
        exact ⟨c, mem_sqrtTwoDedekindCut_iff.2 (Or.inr hc_sq), hbc⟩

/-- Zermelo–Fraenkel encoding of any subset `X : Set ℚ` by separation inside `ZFSet.range ratToZF`.
-/
noncomputable def ratSubsetZF (X : Set ℚ) : ZFSet.{0} :=
  (ZFSet.range ratToZF).sep (fun z ↦ ∃ q ∈ X, ratToZF q = z)

/-- Definitional unfolding of `ratSubsetZF`. -/
theorem ratSubsetZF_def (X : Set ℚ) :
    ratSubsetZF X = (ZFSet.range ratToZF).sep (fun z ↦ ∃ q ∈ X, ratToZF q = z) := by rfl

/-- Membership characterization for `ratSubsetZF X`. -/
@[simp, grind =]
theorem mem_ratSubsetZF_iff {X : Set ℚ} {z : ZFSet.{0}} :
    z ∈ ratSubsetZF X ↔ ∃ q ∈ X, ratToZF q = z := by
  rw [ratSubsetZF_def, ZFSet.mem_sep, ZFSet.mem_range]
  exact ⟨fun h ↦ h.2, fun ⟨q, hq, hqz⟩ ↦ ⟨⟨q, hqz⟩, ⟨q, hq, hqz⟩⟩⟩

/-- `ratToZF q` belongs to `ratSubsetZF X` iff `q ∈ X`. -/
@[grind =]
theorem ratToZF_mem_ratSubsetZF_iff {X : Set ℚ} {q : ℚ} :
    ratToZF q ∈ ratSubsetZF X ↔ q ∈ X := by
  rw [mem_ratSubsetZF_iff]
  exact ⟨fun ⟨r, hr, hrq⟩ ↦ ratToZF_injective hrq ▸ hr, fun hq ↦ ⟨q, hq, rfl⟩⟩

/-- The subset encoding `ratSubsetZF : Set ℚ → ZFSet.{0}` is injective. -/
theorem ratSubsetZF_injective : Function.Injective ratSubsetZF := fun X Y h ↦ by
  ext q; rw [← ratToZF_mem_ratSubsetZF_iff, h, ratToZF_mem_ratSubsetZF_iff]

/-- Every Zermelo–Fraenkel encoded subset `ratSubsetZF X` of `ℚ` (and in particular every Dedekind
cut) is an HMC set. -/
theorem isHMCZF_ratSubsetZF (X : Set ℚ) : IsHMCZF (ratSubsetZF X) :=
  (isHMCZF_range_of_countable isHMCZF_ratToZF).sep _

end DedekindAndNonLUBP

end Papers.arxiv_2308_04474
