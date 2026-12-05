module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteBooleanAlgebra
public import Papers.arxiv_2308_04910.Defs

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Application Semirings and Classical Model-Theory Bridge

Application semirings (`LatticeSemiring`, `MinMaxSemiring`, `BoolSemiring`, `NatTrunc2`, `ℕ∞`,
`TropSemiring`, `ViterbiSemiring`, `LukasiewiczSemiring`, `DoubtSemiring`), infinitary operations
and isomorphisms `𝕍 ≅ 𝕋` and `𝕃 ≅ 𝔻`, and the classical `FirstOrder.Language.Structure` bridge from
Sections 2–4 of Brinke, Grädel, and Mrkonjić (`arXiv:2308.04910v1`), proved under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
open scoped ENNReal NNReal
universe u v w w' s t

private lemma fiberMult_ne_zero_iff {S : Type s} {ι : Type w} {f : ι → S} {x : S} :
    fiberMult f x ≠ 0 ↔ ∃ i : ι, f i = x := by
  rw [fiberMult_def, Ne, ENat.card_eq_zero_iff_empty, not_isEmpty_iff]
  exact ⟨fun ⟨⟨i, hi⟩⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, hi⟩⟩⟩

private lemma constMult_ne_zero_iff {S : Type s} {a x : S} {k : ℕ∞} :
    constMult a k x ≠ 0 ↔ x = a ∧ k ≠ 0 := by rw [constMult_def]; by_cases h : x = a <;> simp [h]

private lemma iInf_fiberMult {S : Type s} {α : Type*} [CompleteLattice α] {ι : Type w}
    (f : ι → S) (g : S → α) : (⨅ a : {x : S // fiberMult f x ≠ 0}, g a.1) = ⨅ i, g (f i) :=
  le_antisymm (le_iInf fun i ↦ iInf_le (fun a : {x // fiberMult f x ≠ 0} ↦ g a.1)
      ⟨f i, fiberMult_ne_zero_iff.mpr ⟨i, rfl⟩⟩)
    (le_iInf fun ⟨_, hx⟩ ↦ let ⟨i, hi⟩ := fiberMult_ne_zero_iff.mp hx; hi ▸ iInf_le (g ∘ f) i)

private lemma iSup_fiberMult {S : Type s} {α : Type*} [CompleteLattice α] {ι : Type w}
    (f : ι → S) (g : S → α) : (⨆ a : {x : S // fiberMult f x ≠ 0}, g a.1) = ⨆ i, g (f i) :=
  iInf_fiberMult (α := αᵒᵈ) f g

private lemma iInf_add_profile {S : Type s} {α : Type*} [CompleteLattice α]
    (g : S → α) (μ₁ μ₂ : S → ℕ∞) : (⨅ a : {x : S // (μ₁ + μ₂) x ≠ 0}, g a.1) =
      (⨅ a : {x : S // μ₁ x ≠ 0}, g a.1) ⊓ (⨅ a : {x : S // μ₂ x ≠ 0}, g a.1) := by
  refine le_antisymm (le_inf
    (le_iInf fun ⟨x, h1⟩ ↦ iInf_le (fun a : {y // (μ₁ + μ₂) y ≠ 0} ↦ g a.1) ⟨x, by simp [h1]⟩)
    (le_iInf fun ⟨x, h2⟩ ↦ iInf_le (fun a : {y // (μ₁ + μ₂) y ≠ 0} ↦ g a.1) ⟨x, by simp [h2]⟩))
    (le_iInf fun ⟨x, hx⟩ ↦ ?_)
  by_cases h1 : μ₁ x = 0
  · exact inf_le_of_right_le (iInf_le (fun a : {y // μ₂ y ≠ 0} ↦ g a.1)
      ⟨x, fun h2 ↦ hx (by simp [h1, h2])⟩)
  · exact inf_le_of_left_le (iInf_le (fun a : {y // μ₁ y ≠ 0} ↦ g a.1) ⟨x, h1⟩)

private lemma iInf_constMult_fiber {S : Type s} {α : Type*} [CompleteLattice α]
    (g : S → α) (μ : S → ℕ∞) : (⨅ a : {x : S // μ x ≠ 0}, g a.1) =
      ⨅ c : S, ⨅ x : {y : S // constMult c (μ c) y ≠ 0}, g x.1 := by
  refine le_antisymm (le_iInf fun _ ↦ le_iInf fun ⟨x, hx⟩ ↦ ?_) (le_iInf fun ⟨a, ha⟩ ↦ ?_)
  · exact iInf_le (fun z : {y // μ y ≠ 0} ↦ g z.1)
      ⟨x, (constMult_ne_zero_iff.mp hx).1 ▸ (constMult_ne_zero_iff.mp hx).2⟩
  · exact (iInf_le (fun c : S ↦ ⨅ x : {y // constMult c (μ c) y ≠ 0}, g x.1) a).trans
      (iInf_le (fun x : {y // constMult a (μ a) y ≠ 0} ↦ g x.1)
        ⟨a, constMult_ne_zero_iff.mpr ⟨rfl, ha⟩⟩)

private lemma fin_inf_ind {α : Type*} [CompleteLattice α] {P : ∀ {k : ℕ}, (Fin k → α) → α}
    (h0 : ∀ f : Fin 0 → α, P f = ⊤)
    (hs : ∀ {k : ℕ} (f : Fin (k + 1) → α), P f = P (fun i ↦ f i.castSucc) ⊓ f (.last k)) :
    ∀ {k : ℕ} (f : Fin k → α), (⨅ i, f i) = P f
  | 0, f => by simp [h0 f]
  | k + 1, f => by
    rw [hs f, ← fin_inf_ind h0 hs (fun i ↦ f i.castSucc)]
    exact le_antisymm (le_inf (le_iInf fun i ↦ iInf_le f i.castSucc) (iInf_le f (.last k)))
      (le_iInf fun j ↦ Fin.lastCases inf_le_right
        (fun i ↦ inf_le_of_left_le (iInf_le (fun i' : Fin k ↦ f i'.castSucc) i)) j)

/-- Construct a `CommSemiring` structure from a section-retraction pair into a `CommSemiring`. -/
@[expose, instance_reducible]
def commSemiringOfRetract {S : Type s} {T : Type t} [Zero S] [One S] [Add S] [Mul S]
    [CommSemiring T] (i : S → T) (r : T → S) (hir : ∀ a, r (i a) = a) (h0 : r 0 = 0)
    (h1 : r 1 = 1) (hadd : ∀ x y, r (x + y) = r x + r y) (hmul : ∀ x y, r (x * y) = r x * r y) :
    CommSemiring S where
  zero := 0; one := 1; add := (· + ·); mul := (· * ·); nsmul := nsmulRec; npow := npowRec
  add_assoc a b c := by simpa only [hadd, hir] using congrArg r (add_assoc (i a) (i b) (i c))
  zero_add a := by simpa only [hadd, h0, hir] using congrArg r (zero_add (i a))
  add_zero a := by simpa only [hadd, h0, hir] using congrArg r (add_zero (i a))
  add_comm a b := by simpa only [hadd, hir] using congrArg r (add_comm (i a) (i b))
  mul_assoc a b c := by simpa only [hmul, hir] using congrArg r (mul_assoc (i a) (i b) (i c))
  one_mul a := by simpa only [hmul, h1, hir] using congrArg r (one_mul (i a))
  mul_one a := by simpa only [hmul, h1, hir] using congrArg r (mul_one (i a))
  mul_comm a b := by simpa only [hmul, hir] using congrArg r (mul_comm (i a) (i b))
  zero_mul a := by simpa only [hmul, h0, hir] using congrArg r (zero_mul (i a))
  mul_zero a := by simpa only [hmul, h0, hir] using congrArg r (mul_zero (i a))
  left_distrib a b c := by
    simpa only [hadd, hmul, hir] using congrArg r (left_distrib (i a) (i b) (i c))
  right_distrib a b c := by
    simpa only [hadd, hmul, hir] using congrArg r (right_distrib (i a) (i b) (i c))

/-! ### Distributive lattice semirings, min-max semirings, and `BoolSemiring` -/

/-- Wrapper equipping a bounded distributive lattice `α` with semiring operations `(⊔, ⊓, ⊥, ⊤)`. -/
@[ext] structure LatticeSemiring (α : Type u) where
  /-- Underlying lattice element. -/
  val : α

/-- Canonical equivalence `LatticeSemiring α ≃ α`. -/
def LatticeSemiring.equiv (α : Type u) : LatticeSemiring α ≃ α :=
  ⟨LatticeSemiring.val, fun a ↦ ⟨a⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

section Lattice
variable {α : Type u}

instance instDecidableEqLatticeSemiring [DecidableEq α] : DecidableEq (LatticeSemiring α) :=
  fun _ _ ↦ decidable_of_iff _ LatticeSemiring.ext_iff.symm
instance instFintypeLatticeSemiring [Fintype α] : Fintype (LatticeSemiring α) :=
  Fintype.ofEquiv α (LatticeSemiring.equiv α).symm
instance instFiniteLatticeSemiring [Finite α] : Finite (LatticeSemiring α) :=
  Finite.of_equiv α (LatticeSemiring.equiv α).symm
instance instNontrivialLatticeSemiring [Nontrivial α] : Nontrivial (LatticeSemiring α) :=
  let ⟨a, b, h⟩ := exists_pair_ne α; ⟨⟨a⟩, ⟨b⟩, fun e ↦ h (congrArg LatticeSemiring.val e)⟩
instance instPartialOrderLatticeSemiring [PartialOrder α] : PartialOrder (LatticeSemiring α) :=
  PartialOrder.lift LatticeSemiring.val fun _ _ ↦ LatticeSemiring.ext
@[simp] theorem LatticeSemiring.le_iff_val_le [PartialOrder α] {a b : LatticeSemiring α} :
    a ≤ b ↔ a.val ≤ b.val := by rfl
theorem LatticeSemiring.mk_le_mk [PartialOrder α] {a b : α} :
    (⟨a⟩ : LatticeSemiring α) ≤ ⟨b⟩ ↔ a ≤ b := by rfl

instance instZeroLatticeSemiring [LE α] [OrderBot α] : Zero (LatticeSemiring α) := ⟨⟨⊥⟩⟩
instance instOneLatticeSemiring [LE α] [OrderTop α] : One (LatticeSemiring α) := ⟨⟨⊤⟩⟩
instance instAddLatticeSemiring [SemilatticeSup α] : Add (LatticeSemiring α) :=
  ⟨fun a b ↦ ⟨a.val ⊔ b.val⟩⟩
instance instMulLatticeSemiring [SemilatticeInf α] : Mul (LatticeSemiring α) :=
  ⟨fun a b ↦ ⟨a.val ⊓ b.val⟩⟩

@[simp] theorem LatticeSemiring.zero_val [LE α] [OrderBot α] :
    (0 : LatticeSemiring α).val = ⊥ := by rfl
@[simp] theorem LatticeSemiring.one_val [LE α] [OrderTop α] :
    (1 : LatticeSemiring α).val = ⊤ := by rfl
@[simp] theorem LatticeSemiring.add_val [SemilatticeSup α]
    (a b : LatticeSemiring α) : (a + b).val = a.val ⊔ b.val := by rfl
@[simp] theorem LatticeSemiring.mul_val [SemilatticeInf α]
    (a b : LatticeSemiring α) : (a * b).val = a.val ⊓ b.val := by rfl

instance instCommSemiringLatticeSemiring [DistribLattice α] [BoundedOrder α] :
    CommSemiring (LatticeSemiring α) where
  zero := 0; one := 1; add := (· + ·); mul := (· * ·)
  nsmul := nsmulRec; npow := npowRec
  add_assoc a b c := LatticeSemiring.ext (sup_assoc a.val b.val c.val)
  zero_add a := LatticeSemiring.ext (bot_sup_eq a.val)
  add_zero a := LatticeSemiring.ext (sup_bot_eq a.val)
  add_comm a b := LatticeSemiring.ext (sup_comm a.val b.val)
  mul_assoc a b c := LatticeSemiring.ext (inf_assoc a.val b.val c.val)
  one_mul a := LatticeSemiring.ext (top_inf_eq a.val)
  mul_one a := LatticeSemiring.ext (inf_top_eq a.val)
  mul_comm a b := LatticeSemiring.ext (inf_comm a.val b.val)
  zero_mul a := LatticeSemiring.ext (bot_inf_eq a.val)
  mul_zero a := LatticeSemiring.ext (inf_bot_eq a.val)
  left_distrib a b c := LatticeSemiring.ext (inf_sup_left a.val b.val c.val)
  right_distrib a b c := LatticeSemiring.ext (inf_sup_right a.val b.val c.val)

instance instCanonicallyOrderedAddLatticeSemiring [DistribLattice α] :
    CanonicallyOrderedAdd (LatticeSemiring α) where
  exists_add_of_le {_a b} h := ⟨b, LatticeSemiring.ext (sup_eq_right.mpr h).symm⟩
  le_self_add _ _ := le_sup_left; le_add_self _ _ := le_sup_right

theorem isFullyIdempotent_latticeSemiring [DistribLattice α] :
    IsFullyIdempotent (LatticeSemiring α) := by
  rw [isFullyIdempotent_iff, isAddIdempotent_iff, isMulIdempotent_iff]
  exact ⟨fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
theorem isAbsorptive_latticeSemiring [DistribLattice α] :
    IsAbsorptive (LatticeSemiring α) := by rw [isAbsorptive_iff]; intro _ _; ext; simp
theorem isLatticeSemiring_latticeSemiring [DistribLattice α] :
    IsLatticeSemiring (LatticeSemiring α) :=
  isLatticeSemiring_iff.mpr ⟨isFullyIdempotent_latticeSemiring, isAbsorptive_latticeSemiring⟩

noncomputable instance instInfinitarySemiringLatticeSemiring [CompleteDistribLattice α]
    [Nontrivial α] : InfinitarySemiring (LatticeSemiring α) where
  msum μ := ⟨⨆ a : {x : LatticeSemiring α // μ x ≠ 0}, a.1.val⟩
  mprod μ := ⟨⨅ a : {x : LatticeSemiring α // μ x ≠ 0}, a.1.val⟩
  msum_fin f := by
    ext; rw [iSup_fiberMult f LatticeSemiring.val]
    exact fin_inf_ind (α := αᵒᵈ) (P := fun g ↦ (∑ i, (⟨g i⟩ : LatticeSemiring α)).val)
      (fun _ ↦ by simp; rfl) (fun _ ↦ by rw [Fin.sum_univ_castSucc, LatticeSemiring.add_val]; rfl) _
  mprod_fin f := by
    ext; rw [iInf_fiberMult f LatticeSemiring.val]
    exact fin_inf_ind (P := fun g ↦ (∏ i, (⟨g i⟩ : LatticeSemiring α)).val)
      (fun _ ↦ by simp) (fun _ ↦ by rw [Fin.prod_univ_castSucc, LatticeSemiring.mul_val]) _
  msum_const_zero k := by
    ext; rw [LatticeSemiring.zero_val, iSup_eq_bot]
    rintro ⟨_, hx⟩; obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp hx; rfl
  mprod_of_zero_pos μ h0 := by
    ext
    exact eq_bot_iff.mpr (iInf_le (fun a : {x : LatticeSemiring α // μ x ≠ 0} ↦ a.1.val) ⟨0, h0⟩)
  msum_add μ₁ μ₂ := by
    exact LatticeSemiring.ext (iInf_add_profile (α := αᵒᵈ) LatticeSemiring.val μ₁ μ₂)
  mprod_add μ₁ μ₂ := by exact LatticeSemiring.ext (iInf_add_profile LatticeSemiring.val μ₁ μ₂)
  msum_mono_carrier h := by
    rw [LatticeSemiring.mk_le_mk, iSup_fiberMult _ LatticeSemiring.val,
      iSup_fiberMult _ LatticeSemiring.val]; exact iSup_mono h
  mprod_mono_carrier h := by
    rw [LatticeSemiring.mk_le_mk, iInf_fiberMult _ LatticeSemiring.val,
      iInf_fiberMult _ LatticeSemiring.val]; exact iInf_mono h
  msum_fiber μ := by
    ext; rw [iSup_fiberMult _ LatticeSemiring.val]
    exact iInf_constMult_fiber (α := αᵒᵈ) LatticeSemiring.val μ
  mprod_fiber μ := by
    ext; rw [iInf_fiberMult _ LatticeSemiring.val]; exact iInf_constMult_fiber LatticeSemiring.val μ

@[simp] theorem isum_latticeSemiring [CompleteDistribLattice α] [Nontrivial α] {ι : Type w}
    (f : ι → LatticeSemiring α) : isum f = ⟨⨆ i, (f i).val⟩ := by
  rw [isum_def]; exact LatticeSemiring.ext (iSup_fiberMult f LatticeSemiring.val)
@[simp] theorem iprod_latticeSemiring [CompleteDistribLattice α] [Nontrivial α] {ι : Type w}
    (f : ι → LatticeSemiring α) : iprod f = ⟨⨅ i, (f i).val⟩ := by
  rw [iprod_def]; exact LatticeSemiring.ext (iInf_fiberMult f LatticeSemiring.val)

theorem isInfNIdempotent_one_latticeSemiring [CompleteDistribLattice α] [Nontrivial α] :
    IsInfNIdempotent (LatticeSemiring α) 1 := by
  rw [isInfNIdempotent_def]; intro a k l hk hl
  have hne {m : ℕ∞} (hm : (1 : ℕ∞) ≤ m) : m ≠ 0 := by rintro rfl; simp at hm
  have hp (m : ℕ∞) (hm : m ≠ 0) : InfinitarySemiring.mprod (constMult a m) = a :=
    LatticeSemiring.ext (le_antisymm (iInf_le (fun z : {x // constMult a m x ≠ 0} ↦ z.1.val)
      ⟨a, constMult_ne_zero_iff.mpr ⟨rfl, hm⟩⟩)
      (le_iInf fun ⟨_, hx⟩ ↦ by obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp hx; exact le_rfl))
  have hs (m : ℕ∞) (hm : m ≠ 0) : InfinitarySemiring.msum (constMult a m) = a :=
    LatticeSemiring.ext (le_antisymm (iSup_le fun ⟨_, hx⟩ ↦ by
      obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp hx; exact le_rfl)
      (le_iSup (fun z : {x // constMult a m x ≠ 0} ↦ z.1.val)
        ⟨a, constMult_ne_zero_iff.mpr ⟨rfl, hm⟩⟩))
  exact ⟨(hs k (hne hk)).trans (hs l (hne hl)).symm, (hp k (hne hk)).trans (hp l (hne hl)).symm⟩

end Lattice

/-- Converse extraction of a `DistribLattice` from `IsLatticeSemiring` (`⊔ = +`, `⊓ = *`). -/
@[expose, instance_reducible]
def IsLatticeSemiring.toDistribLattice {S : Type s} [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S) : DistribLattice S where
  __ := ‹PartialOrder S›
  sup := (· + ·); le_sup_left _ _ := le_self_add; le_sup_right _ _ := le_add_self
  sup_le a b c ha hb := by
    have hadd := (isFullyIdempotent_iff.mp (isLatticeSemiring_iff.mp hlat).1).1
    rw [le_iff_add_eq_right_of_isAddIdempotent hadd] at ha hb ⊢; rw [add_assoc, hb, ha]
  inf := (· * ·)
  inf_le_left a b := isAbsorptive_iff_mul_le.mp (isLatticeSemiring_iff.mp hlat).2 a b
  inf_le_right a b :=
    mul_comm a b ▸ isAbsorptive_iff_mul_le.mp (isLatticeSemiring_iff.mp hlat).2 b a
  le_inf a b c hb hc := by
    have hm := isMulIdempotent_iff.mp (isFullyIdempotent_iff.mp (isLatticeSemiring_iff.mp hlat).1).2
    obtain ⟨d, rfl⟩ := exists_add_of_le hb; obtain ⟨e, rfl⟩ := exists_add_of_le hc
    calc a = a * a := (hm a).symm
      _ ≤ a * a + (a * e + (d * a + d * e)) := le_self_add
      _ = (a + d) * (a + e) := by ring
  le_sup_inf x y z := by
    have hm := isMulIdempotent_iff.mp (isFullyIdempotent_iff.mp (isLatticeSemiring_iff.mp hlat).1).2
    have habs := isAbsorptive_iff.mp (isLatticeSemiring_iff.mp hlat).2
    change (x + y) * (x + z) ≤ x + y * z
    exact le_of_eq <| (show (x + y) * (x + z) = (x * x + x * z) + x * y + y * z by ring).trans
      (by rw [hm x, habs x z, habs x y])

/-- Converse extraction of a `BoundedOrder` (`⊥ = 0`, `⊤ = 1`) from `IsLatticeSemiring`. -/
@[expose, instance_reducible]
def IsLatticeSemiring.toBoundedOrder {S : Type s} [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hlat : IsLatticeSemiring S) : BoundedOrder S where
  top := 1; le_top a := one_mul a ▸ isAbsorptive_iff_mul_le.mp (isLatticeSemiring_iff.mp hlat).2 1 a
  bot := 0; bot_le _ := zero_le

/-- Min-max semiring `(α, max, min, ⊥, ⊤)` on a bounded linear order. -/
abbrev MinMaxSemiring (α : Type u) : Type u := LatticeSemiring α
/-- The Boolean semiring `𝔹 = ({false, true}, ∨, ∧, false, true)`. -/
abbrev BoolSemiring : Type := LatticeSemiring Bool

theorem BoolSemiring.val_eq_false_or_true (x : BoolSemiring) : x.val = false ∨ x.val = true := by
  cases x.val <;> simp
theorem eq_zero_or_eq_one_boolSemiring (x : BoolSemiring) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _⟩; · left; ext; simp
  · right; ext; simp
@[simp] theorem BoolSemiring.ne_zero_iff_eq_one {x : BoolSemiring} : x ≠ 0 ↔ x = 1 := by
  rcases eq_zero_or_eq_one_boolSemiring x with rfl | rfl <;> simp
@[simp] theorem BoolSemiring.ne_one_iff_eq_zero {x : BoolSemiring} : x ≠ 1 ↔ x = 0 := by
  rcases eq_zero_or_eq_one_boolSemiring x with rfl | rfl <;> simp
@[simp] theorem BoolSemiring.add_eq_one_iff {x y : BoolSemiring} : x + y = 1 ↔ x = 1 ∨ y = 1 := by
  rcases eq_zero_or_eq_one_boolSemiring x with rfl | rfl <;>
    rcases eq_zero_or_eq_one_boolSemiring y with rfl | rfl <;> simp [LatticeSemiring.ext_iff]
@[simp] theorem BoolSemiring.mul_eq_one_iff {x y : BoolSemiring} : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  rcases eq_zero_or_eq_one_boolSemiring x with rfl | rfl <;>
    rcases eq_zero_or_eq_one_boolSemiring y with rfl | rfl <;> simp
@[simp] theorem card_boolSemiring : Fintype.card BoolSemiring = 2 := by
  rw [Fintype.card_congr (LatticeSemiring.equiv Bool), Fintype.card_bool]
theorem eq_zero_or_eq_one_of_ringEquiv_boolSemiring {S : Type s} [CommSemiring S]
    (e : S ≃+* BoolSemiring) (x : S) : x = 0 ∨ x = 1 :=
  (eq_zero_or_eq_one_boolSemiring (e x)).imp
    (fun h ↦ e.injective (h.trans e.map_zero.symm)) (fun h ↦ e.injective (h.trans e.map_one.symm))

private lemma boolSemiring_eq_iff_eq_one {x y : BoolSemiring} : x = y ↔ (x = 1 ↔ y = 1) := by
  rcases eq_zero_or_eq_one_boolSemiring x with rfl | rfl <;>
    rcases eq_zero_or_eq_one_boolSemiring y with rfl | rfl <;> simp

/-! ### Classical `FirstOrder.Language.Structure` and `BoolSemiring` bridge -/

section ClassicalBridge

/-- Canonical model-defining `BoolSemiring`-interpretation induced by a classical `L.Structure`. -/
noncomputable def Interp.ofStructure (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    Interp L A BoolSemiring where
  val l :=
    if l.pos then @ite _ (Language.Structure.RelMap l.rel l.args) (Classical.propDecidable _) 1 0
    else @ite _ (¬ Language.Structure.RelMap l.rel l.args) (Classical.propDecidable _) 1 0

@[simp] theorem Interp.ofStructure_apply_true {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {k : ℕ} (R : L.Relations k) (args : Fin k → A) : Interp.ofStructure L A ⟨k, R, true, args⟩ =
      @ite _ (Language.Structure.RelMap R args) (Classical.propDecidable _) 1 0 := by rfl
@[simp] theorem Interp.ofStructure_apply_false {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {k : ℕ} (R : L.Relations k) (args : Fin k → A) : Interp.ofStructure L A ⟨k, R, false, args⟩ =
      @ite _ (¬ Language.Structure.RelMap R args) (Classical.propDecidable _) 1 0 := by rfl

theorem Interp.ofStructure_isModelDefining (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    (Interp.ofStructure L A).IsModelDefining := by
  rw [Interp.isModelDefining_iff]; rintro ⟨k, R, _ | _, args⟩
  · change Interp.ofStructure L A ⟨k, R, false, args⟩ = 0 ↔
      Interp.ofStructure L A ⟨k, R, true, args⟩ ≠ 0
    simp only [Interp.ofStructure_apply_false, Interp.ofStructure_apply_true]; split_ifs <;> simp
  · change Interp.ofStructure L A ⟨k, R, true, args⟩ = 0 ↔
      Interp.ofStructure L A ⟨k, R, false, args⟩ ≠ 0
    simp only [Interp.ofStructure_apply_true, Interp.ofStructure_apply_false]; split_ifs <;> simp

/-- Classical relational `L.Structure` extracted from a `BoolSemiring`-interpretation. -/
@[instance_reducible]
def Interp.toStructure {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    (π : Interp L A BoolSemiring) : L.Structure A where
  funMap f := isEmptyElim f; RelMap R args := π ⟨_, R, true, args⟩ = 1

@[simp] theorem Interp.relMap_toStructure {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    (π : Interp L A BoolSemiring) {k : ℕ} (R : L.Relations k) (args : Fin k → A) :
    @Language.Structure.RelMap L A π.toStructure k R args ↔ π ⟨k, R, true, args⟩ = 1 := by rfl

theorem Interp.ofStructure_toStructure {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    {π : Interp L A BoolSemiring} (hπ : π.IsModelDefining) :
    @Interp.ofStructure L A π.toStructure = π := by
  apply DFunLike.ext; rintro ⟨k, R, _ | _, args⟩ <;> rw [boolSemiring_eq_iff_eq_one]
  · let _ : L.Structure A := π.toStructure
    have h0 : π ⟨k, R, false, args⟩ = 0 ↔ π ⟨k, R, true, args⟩ = 1 :=
      (Interp.isModelDefining_iff.mp hπ ⟨k, R, false, args⟩).trans BoolSemiring.ne_zero_iff_eq_one
    have h1 : π ⟨k, R, false, args⟩ = 1 ↔ ¬ π ⟨k, R, true, args⟩ = 1 := by
      rw [← BoolSemiring.ne_zero_iff_eq_one]; exact not_congr h0
    simp only [Interp.ofStructure_apply_false, Interp.relMap_toStructure, h1]
    split_ifs <;> simp [*]
  · let _ : L.Structure A := π.toStructure
    simp only [Interp.ofStructure_apply_true, Interp.relMap_toStructure]; split_ifs <;> simp [*]

/-- Translation of an NNF first-order formula into `FirstOrder.Language.BoundedFormula Empty n`. -/
def NNFFormula.toBoundedFormula {L : Language.{u, v}} :
    ∀ {n : ℕ}, NNFFormula L n → L.BoundedFormula Empty n
  | _, .verum => ⊤ | _, .falsum => ⊥
  | _, .eq i j => (Language.Term.var (Sum.inr i)).bdEqual (Language.Term.var (Sum.inr j))
  | _, .ne i j => ((Language.Term.var (Sum.inr i)).bdEqual (Language.Term.var (Sum.inr j))).not
  | _, .lit l =>
    let atom := l.rel.boundedFormula fun k ↦ Language.Term.var (Sum.inr (l.args k))
    if l.pos then atom else atom.not
  | _, .disj φ ψ => φ.toBoundedFormula ⊔ ψ.toBoundedFormula
  | _, .conj φ ψ => φ.toBoundedFormula ⊓ ψ.toBoundedFormula
  | _, .ex φ => φ.toBoundedFormula.ex | _, .all φ => φ.toBoundedFormula.all

@[simp] theorem NNFFormula.quantifierRank_toBoundedFormula {L : Language.{u, v}} {n : ℕ}
    (φ : NNFFormula L n) : φ.toBoundedFormula.quantifierRank = φ.qr := by
  induction φ with
  | verum | falsum | eq _ _ | ne _ _ => simp [NNFFormula.toBoundedFormula]
  | lit l => rcases l with ⟨_, _, _ | _, _⟩ <;> simp [NNFFormula.toBoundedFormula]
  | disj _ _ ih₁ ih₂ | conj _ _ ih₁ ih₂ => simp [NNFFormula.toBoundedFormula, ih₁, ih₂]
  | ex _ ih | all _ ih => simp [NNFFormula.toBoundedFormula, ih]

theorem NNFFormula.quantifierRank_toBoundedFormula_le {L : Language.{u, v}} {n : ℕ}
    (φ : NNFFormula L n) : φ.toBoundedFormula.quantifierRank ≤ φ.qr := by
  rw [NNFFormula.quantifierRank_toBoundedFormula]

private lemma boolSemiring_isum_eq_one_iff {ι : Type w} (f : ι → BoolSemiring) :
    isum f = 1 ↔ ∃ i : ι, f i = 1 := by
  rw [isum_latticeSemiring, LatticeSemiring.ext_iff, LatticeSemiring.one_val]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ top_unique (by simpa [hi] using le_iSup (fun j ↦ (f j).val) i)⟩
  by_contra hno; push Not at hno
  exact bot_ne_top ((iSup_eq_bot.mpr fun i ↦ by
    rw [BoolSemiring.ne_one_iff_eq_zero.mp (hno i), LatticeSemiring.zero_val]).symm.trans h)

private lemma boolSemiring_iprod_eq_one_iff {ι : Type w} (f : ι → BoolSemiring) :
    iprod f = 1 ↔ ∀ i : ι, f i = 1 := by
  rw [iprod_latticeSemiring, LatticeSemiring.ext_iff, LatticeSemiring.one_val, iInf_eq_top]
  exact forall_congr' fun _ ↦ by rw [LatticeSemiring.ext_iff, LatticeSemiring.one_val]

theorem eval_ofStructure_eq_one_iff_realize {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} (φ : NNFFormula L n) (a : Fin n → A) :
    (Interp.ofStructure L A).eval φ a = 1 ↔ φ.toBoundedFormula.Realize Empty.elim a := by
  induction φ with
  | verum => rw [Interp.eval_verum, NNFFormula.toBoundedFormula]; simp
  | falsum => rw [Interp.eval_falsum, NNFFormula.toBoundedFormula]; simp
  | eq i j => rw [Interp.eval_eq, NNFFormula.toBoundedFormula]; split_ifs <;> simp [*]
  | ne i j =>
    rw [Interp.eval_ne, NNFFormula.toBoundedFormula]; split_ifs with h; · simp [h]
    · push Not at h; simp [h]
  | lit l =>
    rw [Interp.eval_lit, NNFFormula.toBoundedFormula]; rcases l with ⟨k, R, _ | _, args⟩
    · change Interp.ofStructure L A ⟨k, R, false, a ∘ args⟩ = 1 ↔ _
      simp only [Bool.false_eq_true, ↓reduceIte, Interp.ofStructure_apply_false,
        Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_rel,
        Language.Term.realize_var, Sum.elim_inr]
      change _ ↔ ¬ Language.Structure.RelMap R (a ∘ args); split_ifs <;> simp [*]
    · change Interp.ofStructure L A ⟨k, R, true, a ∘ args⟩ = 1 ↔ _
      simp only [↓reduceIte, Interp.ofStructure_apply_true, Language.BoundedFormula.realize_rel,
        Language.Term.realize_var, Sum.elim_inr]
      change _ ↔ Language.Structure.RelMap R (a ∘ args); split_ifs <;> simp [*]
  | disj _ _ ih₁ ih₂ => rw [Interp.eval_disj, NNFFormula.toBoundedFormula]; simp [ih₁, ih₂]
  | conj _ _ ih₁ ih₂ => rw [Interp.eval_conj, NNFFormula.toBoundedFormula]; simp [ih₁, ih₂]
  | ex φ ih =>
    rw [Interp.eval_ex, boolSemiring_isum_eq_one_iff, NNFFormula.toBoundedFormula,
      Language.BoundedFormula.realize_ex]; exact exists_congr fun x ↦ ih (Fin.snoc a x)
  | all φ ih =>
    rw [Interp.eval_all, boolSemiring_iprod_eq_one_iff, NNFFormula.toBoundedFormula,
      Language.BoundedFormula.realize_all]; exact forall_congr' fun x ↦ ih (Fin.snoc a x)

private def termToFin {L : Language.{u, v}} [L.IsRelational] {n : ℕ} :
    L.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => e.elim | .var (.inr i) => i | .func f _ => isEmptyElim f

private lemma term_realize_eq_termToFin {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    [L.Structure A] {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (a : Fin n → A) :
    t.realize (Sum.elim Empty.elim a) = a (termToFin t) := by
  cases t with
  | var v => cases v with | inl e => exact e.elim | inr _ => rfl
  | func f _ => exact isEmptyElim f

/-- Polarity-indexed NNF translation of `L.BoundedFormula Empty n` over `[L.IsRelational]`. -/
def BoundedFormula.toNNFFormula {L : Language.{u, v}} [L.IsRelational] :
    ∀ {n : ℕ}, L.BoundedFormula Empty n → Bool → NNFFormula L n
  | _, .falsum, true => .falsum | _, .falsum, false => .verum
  | _, .equal t₁ t₂, true => .eq (termToFin t₁) (termToFin t₂)
  | _, .equal t₁ t₂, false => .ne (termToFin t₁) (termToFin t₂)
  | _, .rel R ts, p => .lit ⟨_, R, p, fun k ↦ termToFin (ts k)⟩
  | _, .imp φ₁ φ₂, true =>
      .disj (BoundedFormula.toNNFFormula φ₁ false) (BoundedFormula.toNNFFormula φ₂ true)
  | _, .imp φ₁ φ₂, false =>
      .conj (BoundedFormula.toNNFFormula φ₁ true) (BoundedFormula.toNNFFormula φ₂ false)
  | _, .all φ, true => .all (BoundedFormula.toNNFFormula φ true)
  | _, .all φ, false => .ex (BoundedFormula.toNNFFormula φ false)

@[simp] theorem BoundedFormula.qr_toNNFFormula {L : Language.{u, v}} [L.IsRelational] {n : ℕ}
    (ψ : L.BoundedFormula Empty n) (p : Bool) :
    (BoundedFormula.toNNFFormula ψ p).qr = ψ.quantifierRank := by
  induction ψ generalizing p with
  | falsum | equal _ _ => cases p <;> simp [BoundedFormula.toNNFFormula]
  | rel _ _ => simp [BoundedFormula.toNNFFormula]
  | imp _ _ ih₁ ih₂ => cases p <;> simp [BoundedFormula.toNNFFormula, ih₁, ih₂]
  | all _ ih => cases p <;> simp [BoundedFormula.toNNFFormula, ih]

theorem BoundedFormula.qr_toNNFFormula_le {L : Language.{u, v}} [L.IsRelational] {n : ℕ}
    (ψ : L.BoundedFormula Empty n) (p : Bool) :
    (BoundedFormula.toNNFFormula ψ p).qr ≤ ψ.quantifierRank := by
  rw [BoundedFormula.qr_toNNFFormula]

theorem eval_toNNFFormula_eq_one_iff {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    [L.Structure A] {n : ℕ} (ψ : L.BoundedFormula Empty n) (p : Bool) (a : Fin n → A) :
    (Interp.ofStructure L A).eval (BoundedFormula.toNNFFormula ψ p) a = 1 ↔
      (if p then ψ.Realize Empty.elim a else ¬ ψ.Realize Empty.elim a) := by
  rw [eval_ofStructure_eq_one_iff_realize]
  induction ψ generalizing p with
  | falsum =>
    have hf : (Language.BoundedFormula.falsum : L.BoundedFormula Empty _).Realize Empty.elim a ↔
        False := Language.BoundedFormula.realize_bot
    cases p <;> simp [BoundedFormula.toNNFFormula, NNFFormula.toBoundedFormula, hf]
  | equal t₁ t₂ =>
    change _ ↔ if p then (t₁.bdEqual t₂).Realize Empty.elim a else ¬ (t₁.bdEqual t₂).Realize _ a
    cases p <;> simp [BoundedFormula.toNNFFormula, NNFFormula.toBoundedFormula,
      term_realize_eq_termToFin]
  | rel R ts =>
    change _ ↔ if p then (R.boundedFormula ts).Realize Empty.elim a
      else ¬ (R.boundedFormula ts).Realize Empty.elim a
    cases p <;> simp [BoundedFormula.toNNFFormula, NNFFormula.toBoundedFormula,
      term_realize_eq_termToFin]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases p <;> simp [BoundedFormula.toNNFFormula, NNFFormula.toBoundedFormula,
      ih₁ _ a, ih₂ _ a, imp_iff_not_or]
  | all φ ih =>
    rcases p with _ | _
    · simp only [BoundedFormula.toNNFFormula, NNFFormula.toBoundedFormula, Bool.false_eq_true,
        ↓reduceIte, Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_all,
        not_forall]; exact exists_congr fun x ↦ by simpa using ih false (Fin.snoc a x)
    · simp only [BoundedFormula.toNNFFormula, NNFFormula.toBoundedFormula, ↓reduceIte,
        Language.BoundedFormula.realize_all]
      exact forall_congr' fun x ↦ by simpa using ih true (Fin.snoc a x)

theorem rankEquiv_ofStructure_iff_boundedRankEquiv {L : Language.{u, v}} [L.IsRelational]
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] (m : ℕ) {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) :
    (Interp.ofStructure L A).RankEquiv m a (Interp.ofStructure L B) b ↔
      L.BoundedRankEquiv m a b := by
  rw [Interp.rankEquiv_def, Language.boundedRankEquiv_iff]
  refine ⟨fun h ψ hψ ↦ ?_, fun h φ hφ ↦ boolSemiring_eq_iff_eq_one.mpr ?_⟩
  · have heq := h (BoundedFormula.toNNFFormula ψ true)
      ((BoundedFormula.qr_toNNFFormula_le ψ true).trans hψ)
    have hA := eval_toNNFFormula_eq_one_iff ψ true a
    have hB := eval_toNNFFormula_eq_one_iff ψ true b
    simp only [↓reduceIte] at hA hB; rw [← hA, ← hB, heq]
  · rw [eval_ofStructure_eq_one_iff_realize, eval_ofStructure_eq_one_iff_realize]
    exact h φ.toBoundedFormula ((NNFFormula.quantifierRank_toBoundedFormula_le φ).trans hφ)

end ClassicalBridge

/-! ### Truncated natural semiring `NatTrunc2` and infinitary natural semiring `ℕ∞` -/

/-- Truncated natural semiring `ℕ_{≤ 2} = ({0, 1, 2}, min(· + ·, 2), min(· * ·, 2), 0, 1)`. -/
@[ext] structure NatTrunc2 where
  /-- Underlying value in `{0, 1, 2}`. -/
  val : ℕ
  /-- Upper bound `val ≤ 2`. -/
  le_two : val ≤ 2

/-- Equivalence `NatTrunc2 ≃ Fin 3`. -/
def NatTrunc2.equivFin3 : NatTrunc2 ≃ Fin 3 :=
  ⟨fun x ↦ ⟨x.val, Nat.lt_succ_of_le x.le_two⟩, fun i ↦ ⟨i.val, Nat.le_of_lt_succ i.isLt⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instDecidableEqNatTrunc2 : DecidableEq NatTrunc2 :=
  fun _ _ ↦ decidable_of_iff _ NatTrunc2.ext_iff.symm
instance instFintypeNatTrunc2 : Fintype NatTrunc2 := Fintype.ofEquiv _ NatTrunc2.equivFin3.symm
instance instPartialOrderNatTrunc2 : PartialOrder NatTrunc2 :=
  PartialOrder.lift NatTrunc2.val fun _ _ ↦ NatTrunc2.ext
@[simp] theorem NatTrunc2.le_iff_val_le {a b : NatTrunc2} : a ≤ b ↔ a.val ≤ b.val := by rfl
theorem NatTrunc2.mk_le_mk {a b : ℕ} {ha : a ≤ 2} {hb : b ≤ 2} :
    (⟨a, ha⟩ : NatTrunc2) ≤ ⟨b, hb⟩ ↔ a ≤ b := by rfl
instance instZeroNatTrunc2 : Zero NatTrunc2 := ⟨⟨0, by decide⟩⟩
instance instOneNatTrunc2 : One NatTrunc2 := ⟨⟨1, by decide⟩⟩
instance instAddNatTrunc2 : Add NatTrunc2 :=
  ⟨fun a b ↦ ⟨min (a.val + b.val) 2, Nat.min_le_right _ _⟩⟩
instance instMulNatTrunc2 : Mul NatTrunc2 :=
  ⟨fun a b ↦ ⟨min (a.val * b.val) 2, Nat.min_le_right _ _⟩⟩
@[simp] theorem NatTrunc2.zero_val : (0 : NatTrunc2).val = 0 := by rfl
@[simp] theorem NatTrunc2.one_val : (1 : NatTrunc2).val = 1 := by rfl
@[simp] theorem NatTrunc2.add_val (a b : NatTrunc2) : (a + b).val = min (a.val + b.val) 2 := by rfl
@[simp] theorem NatTrunc2.mul_val (a b : NatTrunc2) : (a * b).val = min (a.val * b.val) 2 := by rfl

private lemma natTrunc2_mul_min : ∀ x y : ℕ, min (x * y) 2 = min (min x 2 * min y 2) 2
  | 0, _ | 1, _ | _ + 2, 0 | _ + 2, 1 => by simp
  | x + 2, y + 2 => by
    have h1 : 2 ≤ x + 2 := by omega
    have h2 : 2 ≤ y + 2 := by omega
    have h3 : 2 ≤ (x + 2) * (y + 2) := (by decide : 2 ≤ 4).trans (Nat.mul_le_mul h1 h2)
    rw [Nat.min_eq_right h3, Nat.min_eq_right h1, Nat.min_eq_right h2]; rfl

instance instCommSemiringNatTrunc2 : CommSemiring NatTrunc2 :=
  commSemiringOfRetract NatTrunc2.val (fun n ↦ ⟨min n 2, Nat.min_le_right n 2⟩)
    (fun a ↦ by have := a.le_two; ext; simp only; omega) rfl rfl
    (fun x y ↦ by ext; simp only [NatTrunc2.add_val]; omega)
    (fun x y ↦ by exact NatTrunc2.ext (natTrunc2_mul_min x y))

instance instCanonicallyOrderedAddNatTrunc2 : CanonicallyOrderedAdd NatTrunc2 where
  exists_add_of_le {a b} h := ⟨⟨b.val - a.val, by have := b.le_two; omega⟩, by
    have : a.val ≤ b.val := h; have := b.le_two; ext; simp; omega⟩
  le_self_add a b := by have := a.le_two; change a.val ≤ min (a.val + b.val) 2; omega
  le_add_self a b := by have := a.le_two; change a.val ≤ min (b.val + a.val) 2; omega

instance instNontrivialNatTrunc2 : Nontrivial NatTrunc2 := ⟨⟨0, 1, by decide⟩⟩

/-- Quotient semiring homomorphism `n ↦ min(n, 2)` from `ℕ` onto `NatTrunc2`. -/
def trunc2Hom : ℕ →+* NatTrunc2 where
  toFun n := ⟨min n 2, Nat.min_le_right n 2⟩; map_one' := rfl; map_zero' := rfl
  map_add' x y := by ext; simp; omega
  map_mul' x y := by exact NatTrunc2.ext (natTrunc2_mul_min x y)

theorem trunc2Hom_val (n : ℕ) : (trunc2Hom n).val = min n 2 := by rfl

theorem isFinNIdempotent_two_natTrunc2 : IsFinNIdempotent NatTrunc2 2 := by
  rw [isFinNIdempotent_iff]; intro a k l hk hl
  have ha : trunc2Hom a.val = a := by have := a.le_two; ext; simp only [trunc2Hom_val]; omega
  have hns (m : ℕ) (hm : 2 ≤ m) : (m • a).val = min (2 * a.val) 2 := by
    have hm1 := congrArg NatTrunc2.val (map_nsmul trunc2Hom m a.val)
    rw [ha, smul_eq_mul, trunc2Hom_val] at hm1; rw [← hm1]
    rcases a with ⟨_ | _ | _ | _, _⟩ <;> simp <;> omega
  have hpw (m : ℕ) (hm : 2 ≤ m) : (a ^ m).val = min (a.val ^ 2) 2 := by
    have hm1 := congrArg NatTrunc2.val (map_pow trunc2Hom a.val m)
    rw [ha, trunc2Hom_val] at hm1; rw [← hm1]; rcases a with ⟨_ | _ | _ | _, _⟩
    · rw [zero_pow (by omega)]; simp
    · simp
    · have : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      change min (2 ^ m) 2 = min (2 ^ 2) 2; omega
    · omega
  exact ⟨NatTrunc2.ext ((hns k hk).trans (hns l hl).symm),
    NatTrunc2.ext ((hpw k hk).trans (hpw l hl).symm)⟩

private lemma exists_emb_of_fiberMult_eq {S : Type s} {ι₁ : Type w} {ι₂ : Type w'}
    {f₁ : ι₁ → S} {f₂ : ι₂ → S} (hμ : fiberMult f₁ = fiberMult f₂) (s₁ : Finset ι₁) :
    ∃ emb : s₁ ↪ ι₂, ∀ x : s₁, f₂ (emb x) = f₁ x.1 := by
  classical
  have hfib (a : S) : Nonempty ({x : s₁ // f₁ x.1 = a} ↪ {j : ι₂ // f₂ j = a}) := by
    by_cases hfin₂ : Finite {j : ι₂ // f₂ j = a}
    · have hcard := congrFun hμ a; rw [fiberMult_def, fiberMult_def] at hcard
      have hfin₁ : Finite {i : ι₁ // f₁ i = a} := by
        rwa [← ENat.card_lt_top, hcard, ENat.card_lt_top]
      let _ := Fintype.ofFinite {i : ι₁ // f₁ i = a}
      let _ := Fintype.ofFinite {j : ι₂ // f₂ j = a}
      have hc1 : Fintype.card {x : s₁ // f₁ x.1 = a} ≤ Fintype.card {i : ι₁ // f₁ i = a} :=
        Fintype.card_le_of_injective (fun x ↦ (⟨x.1.1, x.2⟩ : {i : ι₁ // f₁ i = a}))
          fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      have hc2 : Fintype.card {i : ι₁ // f₁ i = a} = Fintype.card {j : ι₂ // f₂ j = a} := by
        simpa using hcard
      exact ⟨(Fintype.equivFin _).toEmbedding.trans
        ((Fin.castLEEmb (hc2 ▸ hc1)).trans (Fintype.equivFin _).symm.toEmbedding)⟩
    · have _ : Infinite {j : ι₂ // f₂ j = a} := not_finite_iff_infinite.mp hfin₂
      exact ⟨(Fintype.equivFin _).toEmbedding.trans
        ((⟨Fin.val, Fin.val_injective⟩ : Fin _ ↪ ℕ).trans (Infinite.natEmbedding _))⟩
  let gFib := fun a ↦ Classical.choice (hfib a)
  refine ⟨⟨fun x ↦ (gFib (f₁ x.1) ⟨x, rfl⟩).1, fun x y hxy ↦ ?_⟩,
    fun x ↦ (gFib (f₁ x.1) ⟨x, rfl⟩).2⟩
  have hp : ∀ (a₁ a₂ : S) (u₁ : {x : s₁ // f₁ x.1 = a₁}) (u₂ : {x : s₁ // f₁ x.1 = a₂}),
      (gFib a₁ u₁).1 = (gFib a₂ u₂).1 → u₁.1 = u₂.1 := fun a₁ a₂ u₁ u₂ h ↦ by
    have ha : a₁ = a₂ := by rw [← (gFib a₁ u₁).2, h, (gFib a₂ u₂).2]
    subst ha; exact congrArg Subtype.val ((gFib a₁).injective (Subtype.ext h))
  exact hp (f₁ x.1) (f₁ y.1) ⟨x, rfl⟩ ⟨y, rfl⟩ hxy

@[to_additive]
private lemma iSup_finset_prod_le_of_fiberMult_eq {S : Type s} {M : Type*} [CompleteLattice M]
    [CommMonoid M] {ι₁ : Type w} {ι₂ : Type w'} {f₁ : ι₁ → S} {f₂ : ι₂ → S}
    (hμ : fiberMult f₁ = fiberMult f₂) (w : S → M) :
    (⨆ s₁ : Finset ι₁, ∏ i ∈ s₁, w (f₁ i)) ≤ ⨆ s₂ : Finset ι₂, ∏ j ∈ s₂, w (f₂ j) := by
  refine iSup_le fun s₁ ↦ ?_; obtain ⟨emb, hemb⟩ := exists_emb_of_fiberMult_eq hμ s₁
  have heq : ∏ j ∈ Finset.univ.map emb, w (f₂ j) = ∏ i ∈ s₁, w (f₁ i) :=
    (Finset.prod_map _ _ _).trans ((Finset.prod_congr rfl fun x _ ↦
      congrArg w (hemb x)).trans (Finset.prod_coe_sort s₁ (fun i ↦ w (f₁ i))))
  exact heq ▸ le_iSup (fun s₂ : Finset ι₂ ↦ ∏ j ∈ s₂, w (f₂ j)) (Finset.univ.map emb)

@[to_additive]
private lemma iSup_finset_prod_of_fiberMult_eq {S : Type s} {M : Type*} [CompleteLattice M]
    [CommMonoid M] {ι₁ : Type w} {ι₂ : Type w'} {f₁ : ι₁ → S} {f₂ : ι₂ → S}
    (hμ : fiberMult f₁ = fiberMult f₂) (w : S → M) :
    (⨆ s₁ : Finset ι₁, ∏ i ∈ s₁, w (f₁ i)) = ⨆ s₂ : Finset ι₂, ∏ j ∈ s₂, w (f₂ j) :=
  le_antisymm (iSup_finset_prod_le_of_fiberMult_eq hμ w)
    (iSup_finset_prod_le_of_fiberMult_eq hμ.symm w)

private lemma subset_disjSum_of_finset_sum {ι₁ ι₂ : Type*} (s : Finset (ι₁ ⊕ ι₂)) :
    ∃ (s₁ : Finset ι₁) (s₂ : Finset ι₂), s ⊆ s₁.disjSum s₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, ∅, Finset.empty_subset _⟩
  | insert x s _ ih =>
    obtain ⟨s₁, s₂, hs⟩ := ih; cases x with
    | inl a => exact ⟨insert a s₁, s₂, Finset.insert_subset_iff.mpr
        ⟨Finset.mem_disjSum.mpr (Or.inl ⟨a, Finset.mem_insert_self a s₁, rfl⟩),
          hs.trans (Finset.disjSum_mono (Finset.subset_insert a s₁) Finset.Subset.rfl)⟩⟩
    | inr b => exact ⟨s₁, insert b s₂, Finset.insert_subset_iff.mpr
        ⟨Finset.mem_disjSum.mpr (Or.inr ⟨b, Finset.mem_insert_self b s₂, rfl⟩),
          hs.trans (Finset.disjSum_mono Finset.Subset.rfl (Finset.subset_insert b s₂))⟩⟩

@[to_additive]
private lemma finset_prod_le_prod_of_mul_mono {α M : Type*} [PartialOrder M] [CommMonoid M]
    (hmul : ∀ ⦃a b c d : M⦄, a ≤ b → c ≤ d → a * c ≤ b * d) {s : Finset α} {f g : α → M}
    (h : ∀ x ∈ s, f x ≤ g x) : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact hmul (h a (Finset.mem_insert_self a t)) (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

@[to_additive]
private lemma finset_prod_subset_of_one_le {α M : Type*} [PartialOrder M] [CommMonoid M]
    (hmul : ∀ ⦃a b c d : M⦄, a ≤ b → c ≤ d → a * c ≤ b * d) {s₁ s₂ : Finset α} (hs : s₁ ⊆ s₂)
    {f : α → M} (hone : ∀ x, 1 ≤ f x) : ∏ x ∈ s₁, f x ≤ ∏ x ∈ s₂, f x := by
  classical
  rw [← Finset.prod_sdiff hs]
  have h1 : 1 ≤ ∏ x ∈ s₂ \ s₁, f x := by
    simpa using finset_prod_le_prod_of_mul_mono hmul (s := s₂ \ s₁) (f := fun _ ↦ 1) (g := f)
      fun x _ ↦ hone x
  simpa using hmul h1 le_rfl

@[to_additive]
private lemma iSup_finset_prod_sumElim {M : Type*} [CompleteLattice M] [CommMonoid M]
    {ι₁ ι₂ : Type s}
    (hdist : ∀ {ι : Type s} [Nonempty ι] (g : ι → M) (c : M), (⨆ i, g i) * c = ⨆ i, (g i * c))
    (hmul : ∀ ⦃a b c d : M⦄, a ≤ b → c ≤ d → a * c ≤ b * d)
    (w : ι₁ ⊕ ι₂ → M) (hone : ∀ z, 1 ≤ w z) :
    (⨆ s : Finset (ι₁ ⊕ ι₂), ∏ z ∈ s, w z) =
      (⨆ s₁ : Finset ι₁, ∏ x ∈ s₁, w (.inl x)) * (⨆ s₂ : Finset ι₂, ∏ y ∈ s₂, w (.inr y)) := by
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · obtain ⟨s₁, s₂, hs⟩ := subset_disjSum_of_finset_sum s
    refine (finset_prod_subset_of_one_le hmul hs hone).trans ?_; rw [Finset.prod_disjSum]
    exact hmul (le_iSup (fun t₁ : Finset ι₁ ↦ ∏ x ∈ t₁, w (.inl x)) s₁)
      (le_iSup (fun t₂ : Finset ι₂ ↦ ∏ y ∈ t₂, w (.inr y)) s₂)
  · rw [hdist]; refine iSup_le fun s₁ ↦ ?_; rw [mul_comm, hdist]; refine iSup_le fun s₂ ↦ ?_
    rw [mul_comm, ← Finset.prod_disjSum s₁ s₂ w]
    exact le_iSup (fun s : Finset (ι₁ ⊕ ι₂) ↦ ∏ z ∈ s, w z) (s₁.disjSum s₂)

@[to_additive]
private lemma iSup_finset_prod_fiber {S : Type s} {M : Type*} [CompleteLattice M] [CommMonoid M]
    (hdist : ∀ {ι : Type s} [Nonempty ι] (g : ι → M) (c : M), (⨆ i, g i) * c = ⨆ i, (g i * c))
    (hmul : ∀ ⦃a b c d : M⦄, a ≤ b → c ≤ d → a * c ≤ b * d) (w : S → M) (μ : S → ℕ∞) :
    (⨆ s : Finset (MultCarrier μ), ∏ x ∈ s, w x.1) =
      ⨆ A : Finset S, ∏ a ∈ A, ⨆ t : Finset (MultCarrier (constMult a (μ a))), ∏ z ∈ t, w z.1 := by
  classical
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_; let A : Finset S := s.image Sigma.fst
    rw [← Finset.prod_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem Sigma.fst hx)]
    refine (finset_prod_le_prod_of_mul_mono hmul fun a _ ↦ ?_).trans
      (le_iSup (fun B : Finset S ↦ ∏ b ∈ B,
        ⨆ t : Finset (MultCarrier (constMult b (μ b))), ∏ z ∈ t, w z.1) A)
    let emb : {x // x ∈ s.filter (·.1 = a)} ↪ MultCarrier (constMult a (μ a)) :=
      ⟨fun ⟨⟨b, n, hn⟩, hx⟩ ↦ ⟨a, n, by
          have hb := (Finset.mem_filter.mp hx).2; subst hb
          rwa [constMult_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]⟩,
        fun ⟨⟨b₁, n₁, _⟩, hx₁⟩ ⟨⟨b₂, n₂, _⟩, hx₂⟩ h ↦ by
          have hb₁ := (Finset.mem_filter.mp hx₁).2; have hb₂ := (Finset.mem_filter.mp hx₂).2
          subst hb₁; subst hb₂
          have hn : n₁ = n₂ := congrArg (fun z : MultCarrier _ ↦ z.2.1) h; subst hn; rfl⟩
    have heq : ∏ z ∈ (s.filter (·.1 = a)).attach.map emb, w z.1 = ∏ x ∈ s with x.1 = a, w x.1 :=
      (Finset.prod_map _ _ _).trans ((Finset.prod_congr rfl fun ⟨x, hx⟩ _ ↦
        congrArg w (Finset.mem_filter.mp hx).2.symm).trans (Finset.prod_attach _ _))
    exact heq ▸ le_iSup (fun t : Finset (MultCarrier (constMult a (μ a))) ↦ ∏ z ∈ t, w z.1) _
  · refine iSup_le fun A ↦ ?_
    suffices hA : (∏ a ∈ A, ⨆ t : Finset (MultCarrier (constMult a (μ a))), ∏ z ∈ t, w z.1) ≤
        ⨆ u : Finset (MultCarrier μ), ∏ x ∈ u with x.1 ∈ A, w x.1 by
      exact hA.trans (iSup_le fun u ↦ le_iSup (fun s : Finset (MultCarrier μ) ↦ ∏ z ∈ s, w z.1)
        (u.filter (·.1 ∈ A)))
    induction A using Finset.induction_on with
    | empty => simp
    | insert a₀ B ha₀ ih =>
      rw [Finset.prod_insert ha₀]; refine (hmul le_rfl ih).trans ?_
      rw [hdist, iSup_le_iff]; intro t₀; rw [mul_comm, hdist, iSup_le_iff]; intro uB
      let emb₀ : MultCarrier (constMult a₀ (μ a₀)) ↪ MultCarrier μ :=
        ⟨fun ⟨b, n, hn⟩ ↦ ⟨a₀, n, by
            obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt zero_le hn))
            rwa [constMult_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hn⟩,
          fun ⟨b₁, n₁, hn₁⟩ ⟨b₂, n₂, hn₂⟩ h ↦ by
            obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt zero_le hn₁))
            obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt zero_le hn₂))
            have hn : n₁ = n₂ := congrArg (fun z : MultCarrier μ ↦ z.2.1) h; subst hn; rfl⟩
      let vB := uB.filter (·.1 ∈ B); let v₀ := t₀.map emb₀
      have hdisj : Disjoint vB v₀ := Finset.disjoint_left.mpr fun _ hyB hy0 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hy0; exact ha₀ (Finset.mem_filter.mp hyB).2
      have hfilt : (vB ∪ v₀).filter (·.1 ∈ insert a₀ B) = vB ∪ v₀ := Finset.filter_true_of_mem
        fun y hy ↦ by
          rcases Finset.mem_union.mp hy with hyB | hy0
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hyB).2
          · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hy0; exact Finset.mem_insert_self a₀ B
      have heq0 : ∏ y ∈ v₀, w y.1 = ∏ z ∈ t₀, w z.1 := (Finset.prod_map _ _ _).trans
        (Finset.prod_congr rfl fun ⟨b, _, hn⟩ _ ↦ by
          obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt zero_le hn)); rfl)
      rw [← heq0, ← Finset.prod_union hdisj, ← hfilt]
      exact le_iSup (fun u : Finset (MultCarrier μ) ↦ ∏ x ∈ u with x.1 ∈ insert a₀ B, w x.1) _

@[to_additive]
private lemma mSupProd_fin {S : Type s} {M : Type*} [CompleteLattice M] [CommMonoid M]
    (hmul : ∀ ⦃a b c d : M⦄, a ≤ b → c ≤ d → a * c ≤ b * d) {k : ℕ} (f : Fin k → S) (w : S → M)
    (hone : ∀ i, 1 ≤ w (f i)) :
    (⨆ s : Finset (MultCarrier (fiberMult f)), ∏ x ∈ s, w x.1) = ∏ i, w (f i) := by
  rw [iSup_finset_prod_of_fiberMult_eq (fiberMult_multCarrier_fst (fiberMult f)) w]
  exact le_antisymm (iSup_le fun s ↦ finset_prod_subset_of_one_le hmul (Finset.subset_univ s) hone)
    (le_iSup (fun s : Finset (Fin k) ↦ ∏ i ∈ s, w (f i)) Finset.univ)

@[to_additive]
private lemma mSupProd_add {S : Type s} {M : Type*} [CompleteLattice M] [CommMonoid M]
    (hdist : ∀ {ι : Type s} [Nonempty ι] (g : ι → M) (c : M), (⨆ i, g i) * c = ⨆ i, (g i * c))
    (hmul : ∀ ⦃a b c d : M⦄, a ≤ b → c ≤ d → a * c ≤ b * d) (w : S → M) (μ₁ μ₂ : S → ℕ∞)
    (hone₁ : ∀ x : MultCarrier μ₁, 1 ≤ w x.1) (hone₂ : ∀ x : MultCarrier μ₂, 1 ≤ w x.1) :
    (⨆ s : Finset (MultCarrier (μ₁ + μ₂)), ∏ x ∈ s, w x.1) =
      (⨆ s : Finset (MultCarrier μ₁), ∏ x ∈ s, w x.1) *
        (⨆ s : Finset (MultCarrier μ₂), ∏ x ∈ s, w x.1) := by
  let F : MultCarrier μ₁ ⊕ MultCarrier μ₂ → S := Sum.elim Sigma.fst Sigma.fst
  have hμ : μ₁ + μ₂ = fiberMult F := by
    rw [fiberMult_sumElim, fiberMult_multCarrier_fst, fiberMult_multCarrier_fst]
  conv_lhs => rw [hμ]
  rw [iSup_finset_prod_of_fiberMult_eq (fiberMult_multCarrier_fst _) w]
  exact iSup_finset_prod_sumElim hdist hmul (w ∘ F) (Sum.rec hone₁ hone₂)

@[to_additive]
private lemma mSupProd_mono {S : Type s} {M : Type*} [CompleteLattice M] [CommMonoid M]
    (hmul : ∀ ⦃a b c d : M⦄, a ≤ b → c ≤ d → a * c ≤ b * d) {ι : Type s} {f g : ι → S}
    (w : S → M) (h : ∀ i, w (f i) ≤ w (g i)) :
    (⨆ s : Finset (MultCarrier (fiberMult f)), ∏ x ∈ s, w x.1) ≤
      ⨆ s : Finset (MultCarrier (fiberMult g)), ∏ x ∈ s, w x.1 := by
  rw [iSup_finset_prod_of_fiberMult_eq (fiberMult_multCarrier_fst (fiberMult f)) w,
    iSup_finset_prod_of_fiberMult_eq (fiberMult_multCarrier_fst (fiberMult g)) w]
  exact iSup_mono fun s ↦ finset_prod_le_prod_of_mul_mono hmul fun i _ ↦ h i

noncomputable instance instInfinitarySemiringENat : InfinitarySemiring ℕ∞ where
  msum μ := ⨆ s : Finset (MultCarrier μ), ∑ x ∈ s, x.1
  mprod μ := @ite _ (μ 0 ≠ 0) (Classical.propDecidable _) 0
    (⨆ s : Finset (MultCarrier μ), ∏ x ∈ s, x.1)
  msum_fin f := by exact mSupSum_fin (fun _ _ _ _ ↦ add_le_add) f (fun x ↦ x) fun _ ↦ zero_le
  mprod_fin f := by
    split_ifs with h0
    · obtain ⟨i, hi⟩ := fiberMult_ne_zero_iff.mp h0
      exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm
    · exact mSupProd_fin (fun _ _ _ _ ↦ mul_le_mul') f (fun x ↦ x) fun i ↦
        Order.one_le_iff_ne_zero.mpr fun hi ↦ h0 (fiberMult_ne_zero_iff.mpr ⟨i, hi⟩)
  msum_const_zero k := by
    refine le_antisymm (iSup_le fun s ↦ le_of_eq (Finset.sum_eq_zero fun z _ ↦ ?_)) zero_le
    exact (constMult_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt zero_le z.2.2))).1
  mprod_of_zero_pos μ h0 := by simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
  msum_add μ₁ μ₂ := by
    exact mSupSum_add (fun g _ ↦ ENat.iSup_add g) (fun _ _ _ _ ↦ add_le_add) (fun x ↦ x) μ₁ μ₂
      (fun _ ↦ zero_le) (fun _ ↦ zero_le)
  mprod_add μ₁ μ₂ := by
    by_cases h1 : μ₁ 0 = 0
    · by_cases h2 : μ₂ 0 = 0
      · have h12 : (μ₁ + μ₂) 0 = 0 := by simp [h1, h2]
        simp only [h1, h2, h12, ne_eq, not_true_eq_false, ↓reduceIte]
        exact mSupProd_add (fun g c ↦ ENat.iSup_mul g c) (fun _ _ _ _ ↦ mul_le_mul') (fun x ↦ x)
          μ₁ μ₂ (fun ⟨a, _, hn⟩ ↦ Order.one_le_iff_ne_zero.mpr fun ha ↦ by
            subst ha; rw [h1] at hn; exact not_lt_bot hn)
          (fun ⟨b, _, hn⟩ ↦ Order.one_le_iff_ne_zero.mpr fun hb ↦ by
            subst hb; rw [h2] at hn; exact not_lt_bot hn)
      · have h12 : (μ₁ + μ₂) 0 ≠ 0 := by simp [h2]
        simp only [h12, h2, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero]
    · have h12 : (μ₁ + μ₂) 0 ≠ 0 := by simp [h1]
      simp only [h12, h1, ne_eq, not_false_eq_true, ↓reduceIte, zero_mul]
  msum_mono_carrier h := by exact mSupSum_mono (fun _ _ _ _ ↦ add_le_add) (fun x ↦ x) h
  mprod_mono_carrier h := by
    split_ifs with hf0 hg0 hg0
    · exact zero_le
    · exact zero_le
    · obtain ⟨i, hi⟩ := fiberMult_ne_zero_iff.mp hg0
      exact absurd (fiberMult_ne_zero_iff.mpr ⟨i, nonpos_iff_eq_zero.mp (hi ▸ h i)⟩) hf0
    · exact mSupProd_mono (fun _ _ _ _ ↦ mul_le_mul') (fun x ↦ x) h
  msum_fiber μ := by
    rw [iSup_finset_sum_of_fiberMult_eq (fiberMult_multCarrier_fst _) (fun x ↦ x)]
    exact iSup_finset_sum_fiber (fun g _ ↦ ENat.iSup_add g) (fun _ _ _ _ ↦ add_le_add) (fun x ↦ x) μ
  mprod_fiber μ := by
    split_ifs with h0 hg0 hg0
    · rfl
    · exfalso; refine hg0 (fiberMult_ne_zero_iff.mpr ⟨0, ?_⟩)
      have hc0 : constMult (0 : ℕ∞) (μ 0) 0 ≠ 0 := constMult_ne_zero_iff.mpr ⟨rfl, h0⟩
      simp only [hc0, ne_eq, not_false_eq_true, ↓reduceIte]
    · exfalso; push Not at h0; obtain ⟨a, ha⟩ := fiberMult_ne_zero_iff.mp hg0
      have hc0 : constMult a (μ a) 0 = 0 := by
        by_contra hc; exact (constMult_ne_zero_iff.mp hc).2 ((constMult_ne_zero_iff.mp hc).1 ▸ h0)
      simp only [hc0, ne_eq, not_true_eq_false, ↓reduceIte] at ha
      have h1 : (1 : ℕ∞) ≤ ⨆ s : Finset (MultCarrier (constMult a (μ a))), ∏ x ∈ s, x.1 := by
        simpa using le_iSup (fun s : Finset (MultCarrier (constMult a (μ a))) ↦ ∏ x ∈ s, x.1) ∅
      exact absurd (ha ▸ h1) (by decide)
    · push Not at h0
      rw [iSup_finset_prod_of_fiberMult_eq (fiberMult_multCarrier_fst _) (fun x ↦ x),
        iSup_finset_prod_fiber (fun g c ↦ ENat.iSup_mul g c) (fun _ _ _ _ ↦ mul_le_mul')
          (fun x ↦ x) μ]
      refine iSup_congr fun A ↦ Finset.prod_congr rfl fun a _ ↦ ?_
      have hc0 : constMult a (μ a) 0 = 0 := by
        by_contra hc; exact (constMult_ne_zero_iff.mp hc).2 ((constMult_ne_zero_iff.mp hc).1 ▸ h0)
      simp only [hc0, ne_eq, not_true_eq_false, ↓reduceIte]

@[simp] theorem isum_enat {ι : Type w} (f : ι → ℕ∞) : isum f = ⨆ s : Finset ι, ∑ i ∈ s, f i := by
  rw [isum_def]
  exact iSup_finset_sum_of_fiberMult_eq (fiberMult_multCarrier_fst (fiberMult f)) (fun x ↦ x)

theorem iprod_enat {ι : Type w} (f : ι → ℕ∞) : iprod f =
    @ite _ (∃ i, f i = 0) (Classical.propDecidable _) 0 (⨆ s : Finset ι, ∏ i ∈ s, f i) := by
  rw [iprod_def]; change @ite _ (fiberMult f 0 ≠ 0) (Classical.propDecidable _) 0 _ = _
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fiberMult_ne_zero_iff.mp h1) h2
  · exact absurd (fiberMult_ne_zero_iff.mpr h2) h1
  · exact iSup_finset_prod_of_fiberMult_eq (fiberMult_multCarrier_fst (fiberMult f)) (fun x ↦ x)

/-! ### Tropical, Viterbi, Łukasiewicz, and Doubt semirings (`𝕋`, `𝕍`, `𝕃`, `𝔻`) -/

private lemma ringEquiv_le_iff {S T : Type s} [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] [CommSemiring T] [PartialOrder T] [CanonicallyOrderedAdd T]
    (e : S ≃+* T) {a b : S} : a ≤ b ↔ e a ≤ e b :=
  ⟨fun h ↦ let ⟨c, hc⟩ := exists_add_of_le h; hc ▸ (map_add e a c).symm ▸ le_self_add,
   fun h ↦ let ⟨d, hd⟩ := exists_add_of_le h
     (e.injective (by rw [map_add, e.apply_symm_apply, hd]) : b = a + e.symm d) ▸ le_self_add⟩

private lemma fiberMult_comp_ringEquiv_symm {S T : Type s} [CommSemiring S] [CommSemiring T]
    {ι : Type w} (e : S ≃+* T) (f : ι → S) : fiberMult f ∘ ⇑e.symm = fiberMult (⇑e ∘ f) := by
  funext y; simp only [Function.comp_apply, fiberMult_def]
  exact ENat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩)

private lemma constMult_comp_ringEquiv_symm {S T : Type s} [CommSemiring S] [CommSemiring T]
    (e : S ≃+* T) (a : S) (k : ℕ∞) : constMult a k ∘ ⇑e.symm = constMult (e a) k := by
  funext y; simp only [Function.comp_apply, constMult_def]; by_cases h : y = e a
  · subst h; simp
  · have h' : e.symm y ≠ a := fun h' ↦ h (by rw [← h', e.apply_symm_apply])
    split_ifs <;> first | rfl | contradiction

/-- Transport an `InfinitarySemiring` structure along a semiring isomorphism `S ≃+* T`. -/
@[expose, instance_reducible]
noncomputable def InfinitarySemiring.ofRingEquiv {S T : Type s} [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] [Nontrivial S] [InfinitarySemiring T] (e : S ≃+* T) :
    InfinitarySemiring S where
  msum μ := e.symm (InfinitarySemiring.msum (μ ∘ e.symm))
  mprod μ := e.symm (InfinitarySemiring.mprod (μ ∘ e.symm))
  msum_fin f := by
    rw [fiberMult_comp_ringEquiv_symm e, InfinitarySemiring.msum_fin]
    simp only [Function.comp_apply, ← map_sum, e.symm_apply_apply]
  mprod_fin f := by
    rw [fiberMult_comp_ringEquiv_symm e, InfinitarySemiring.mprod_fin]
    simp only [Function.comp_apply, ← map_prod, e.symm_apply_apply]
  msum_const_zero k := by
    rw [constMult_comp_ringEquiv_symm e, map_zero, InfinitarySemiring.msum_const_zero, map_zero]
  mprod_of_zero_pos μ h0 := by
    rw [InfinitarySemiring.mprod_of_zero_pos _ (by simpa using h0), map_zero]
  msum_add μ₁ μ₂ := by
    change e.symm (InfinitarySemiring.msum ((μ₁ ∘ ⇑e.symm) + (μ₂ ∘ ⇑e.symm))) = _
    rw [InfinitarySemiring.msum_add, map_add]
  mprod_add μ₁ μ₂ := by
    change e.symm (InfinitarySemiring.mprod ((μ₁ ∘ ⇑e.symm) + (μ₂ ∘ ⇑e.symm))) = _
    rw [InfinitarySemiring.mprod_add, map_mul]
  msum_mono_carrier h := by
    refine (ringEquiv_le_iff e).mpr ?_; rw [e.apply_symm_apply, e.apply_symm_apply,
      fiberMult_comp_ringEquiv_symm e, fiberMult_comp_ringEquiv_symm e]
    exact InfinitarySemiring.msum_mono_carrier fun i ↦ (ringEquiv_le_iff e).mp (h i)
  mprod_mono_carrier h := by
    refine (ringEquiv_le_iff e).mpr ?_; rw [e.apply_symm_apply, e.apply_symm_apply,
      fiberMult_comp_ringEquiv_symm e, fiberMult_comp_ringEquiv_symm e]
    exact InfinitarySemiring.mprod_mono_carrier fun i ↦ (ringEquiv_le_iff e).mp (h i)
  msum_fiber μ := by
    rw [fiberMult_comp_ringEquiv_symm e]
    have hfn : (⇑e ∘ fun a : S ↦ e.symm (InfinitarySemiring.msum (constMult a (μ a) ∘ ⇑e.symm))) =
        ((fun b : T ↦ InfinitarySemiring.msum (constMult b ((μ ∘ ⇑e.symm) b))) ∘ e.toEquiv) := by
      funext a; simp [constMult_comp_ringEquiv_symm e]
    rw [hfn, fiberMult_comp_equiv e.toEquiv, ← InfinitarySemiring.msum_fiber (μ ∘ ⇑e.symm)]
  mprod_fiber μ := by
    rw [fiberMult_comp_ringEquiv_symm e]
    have hfn : (⇑e ∘ fun a : S ↦ e.symm (InfinitarySemiring.mprod (constMult a (μ a) ∘ ⇑e.symm))) =
        ((fun b : T ↦ InfinitarySemiring.mprod (constMult b ((μ ∘ ⇑e.symm) b))) ∘ e.toEquiv) := by
      funext a; simp [constMult_comp_ringEquiv_symm e]
    rw [hfn, fiberMult_comp_equiv e.toEquiv, ← InfinitarySemiring.mprod_fiber (μ ∘ ⇑e.symm)]

/-- The tropical semiring `𝕋 = (ℝ₊^∞, min, +, ∞, 0)` with natural order reversed on costs. -/
@[ext] structure TropSemiring where
  /-- Cost in `ℝ≥0∞ = [0, ∞]`. -/
  cost : ℝ≥0∞

instance instPartialOrderTropSemiring : PartialOrder TropSemiring :=
  PartialOrder.lift (fun x : TropSemiring ↦ OrderDual.toDual x.cost) fun _ _ h ↦ TropSemiring.ext h
@[simp] theorem TropSemiring.le_iff_cost_ge {a b : TropSemiring} : a ≤ b ↔ b.cost ≤ a.cost := by rfl
theorem TropSemiring.mk_le_mk {a b : ℝ≥0∞} : (⟨a⟩ : TropSemiring) ≤ ⟨b⟩ ↔ b ≤ a := by rfl

instance instZeroTropSemiring : Zero TropSemiring := ⟨⟨⊤⟩⟩
instance instOneTropSemiring : One TropSemiring := ⟨⟨0⟩⟩
instance instAddTropSemiring : Add TropSemiring := ⟨fun a b ↦ ⟨min a.cost b.cost⟩⟩
instance instMulTropSemiring : Mul TropSemiring := ⟨fun a b ↦ ⟨a.cost + b.cost⟩⟩

@[simp] theorem TropSemiring.zero_cost : (0 : TropSemiring).cost = ⊤ := by rfl
@[simp] theorem TropSemiring.one_cost : (1 : TropSemiring).cost = 0 := by rfl
@[simp] theorem TropSemiring.add_cost (a b : TropSemiring) :
    (a + b).cost = min a.cost b.cost := by rfl
@[simp] theorem TropSemiring.mul_cost (a b : TropSemiring) :
    (a * b).cost = a.cost + b.cost := by rfl

instance instCommSemiringTropSemiring : CommSemiring TropSemiring where
  zero := 0; one := 1; add := (· + ·); mul := (· * ·)
  nsmul := nsmulRec; npow := npowRec
  add_assoc a b c := TropSemiring.ext (min_assoc a.cost b.cost c.cost)
  zero_add a := TropSemiring.ext (top_inf_eq a.cost)
  add_zero a := TropSemiring.ext (inf_top_eq a.cost)
  add_comm a b := TropSemiring.ext (min_comm a.cost b.cost)
  mul_assoc a b c := TropSemiring.ext (add_assoc a.cost b.cost c.cost)
  one_mul a := TropSemiring.ext (zero_add a.cost); mul_one a := TropSemiring.ext (add_zero a.cost)
  mul_comm a b := TropSemiring.ext (add_comm a.cost b.cost)
  zero_mul _ := TropSemiring.ext (by simp); mul_zero _ := TropSemiring.ext (by simp)
  left_distrib a b c := TropSemiring.ext <| by
    simp only [TropSemiring.mul_cost, TropSemiring.add_cost]
    rcases le_total b.cost c.cost with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add le_rfl h)]
    · rw [min_eq_right h, min_eq_right (add_le_add le_rfl h)]
  right_distrib a b c := TropSemiring.ext <| by
    simp only [TropSemiring.mul_cost, TropSemiring.add_cost]
    rcases le_total a.cost b.cost with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add h le_rfl)]
    · rw [min_eq_right h, min_eq_right (add_le_add h le_rfl)]

instance instCanonicallyOrderedAddTropSemiring : CanonicallyOrderedAdd TropSemiring where
  exists_add_of_le {_a b} h := ⟨b, TropSemiring.ext (min_eq_right h).symm⟩
  le_self_add a b := min_le_left a.cost b.cost; le_add_self a b := min_le_right b.cost a.cost

instance instNontrivialTropSemiring : Nontrivial TropSemiring :=
  ⟨⟨0, 1, fun h ↦ ENNReal.top_ne_zero (congrArg TropSemiring.cost h)⟩⟩
theorem isAbsorptive_tropSemiring : IsAbsorptive TropSemiring := by
  rw [isAbsorptive_iff]; intro _ _; ext; simp

/-- Ring isomorphism between `TropSemiring` and `(MinTropical (WithTop ℝ≥0))ᵒᵈ`. -/
def tropSemiringRingEquiv : TropSemiring ≃+* (MinTropical (WithTop ℝ≥0))ᵒᵈ where
  toFun x := OrderDual.toDual (MinTropical.withTopOrderIso x.cost)
  invFun y := ⟨MinTropical.withTopOrderIso.symm (OrderDual.ofDual y)⟩
  left_inv x := TropSemiring.ext (MinTropical.withTopOrderIso.symm_apply_apply x.cost)
  right_inv _ := OrderDual.toDual.injective (MinTropical.withTopOrderIso.apply_symm_apply _)
  map_mul' x y := congrArg OrderDual.toDual (MinTropical.withTopOrderIso_add x.cost y.cost)
  map_add' x y := congrArg OrderDual.toDual (MinTropical.withTopOrderIso_min x.cost y.cost)

private lemma prod_tropSemiring_cost {k : ℕ} (f : Fin k → TropSemiring) :
    (∏ i, f i).cost = ∑ i, (f i).cost := by
  induction k with
  | zero => simp
  | succ _ ih => rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, TropSemiring.mul_cost, ih]

noncomputable instance instInfinitarySemiringTropSemiring : InfinitarySemiring TropSemiring where
  msum μ := ⟨⨅ a : {x : TropSemiring // μ x ≠ 0}, a.1.cost⟩
  mprod μ := ⟨⨆ s : Finset (MultCarrier μ), ∑ x ∈ s, x.1.cost⟩
  msum_fin f := by
    ext; rw [iInf_fiberMult f TropSemiring.cost]
    exact fin_inf_ind (P := fun g ↦ (∑ i, (⟨g i⟩ : TropSemiring)).cost)
      (fun _ ↦ by simp) (fun _ ↦ by rw [Fin.sum_univ_castSucc, TropSemiring.add_cost]) _
  mprod_fin f := by
    ext; rw [mSupSum_fin (fun _ _ _ _ ↦ add_le_add) f TropSemiring.cost fun _ ↦ zero_le,
      prod_tropSemiring_cost]
  msum_const_zero k := by
    ext; rw [TropSemiring.zero_cost, iInf_eq_top]
    rintro ⟨_, hx⟩; obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp hx; rfl
  mprod_of_zero_pos μ h0 := by
    ext; rw [TropSemiring.zero_cost, eq_top_iff]
    let z₀ : MultCarrier μ := ⟨0, 0, pos_iff_ne_zero.mpr h0⟩
    simpa [z₀] using le_iSup (fun s : Finset (MultCarrier μ) ↦ ∑ x ∈ s, x.1.cost) {z₀}
  msum_add μ₁ μ₂ := by exact TropSemiring.ext (iInf_add_profile TropSemiring.cost μ₁ μ₂)
  mprod_add μ₁ μ₂ := by
    exact TropSemiring.ext (mSupSum_add (fun g _ ↦ ENNReal.iSup_add g) (fun _ _ _ _ ↦ add_le_add)
      TropSemiring.cost μ₁ μ₂ (fun _ ↦ zero_le) (fun _ ↦ zero_le))
  msum_mono_carrier h := by
    rw [TropSemiring.mk_le_mk, iInf_fiberMult _ TropSemiring.cost,
      iInf_fiberMult _ TropSemiring.cost]; exact iInf_mono fun i ↦ h i
  mprod_mono_carrier h := by exact mSupSum_mono (fun _ _ _ _ ↦ add_le_add) TropSemiring.cost h
  msum_fiber μ := by
    ext; rw [iInf_fiberMult _ TropSemiring.cost]; exact iInf_constMult_fiber TropSemiring.cost μ
  mprod_fiber μ := by
    ext; rw [iSup_finset_sum_of_fiberMult_eq (fiberMult_multCarrier_fst _) TropSemiring.cost]
    exact iSup_finset_sum_fiber (fun g _ ↦ ENNReal.iSup_add g) (fun _ _ _ _ ↦ add_le_add)
      TropSemiring.cost μ

@[simp] theorem isum_tropSemiring_cost {ι : Type w} (f : ι → TropSemiring) :
    (isum f).cost = ⨅ i, (f i).cost := by rw [isum_def]; exact iInf_fiberMult f TropSemiring.cost
@[simp] theorem iprod_tropSemiring_cost {ι : Type w} (f : ι → TropSemiring) :
    (iprod f).cost = ⨆ s : Finset ι, ∑ i ∈ s, (f i).cost := by
  rw [iprod_def]
  exact iSup_finset_sum_of_fiberMult_eq (fiberMult_multCarrier_fst (fiberMult f)) TropSemiring.cost

/-- The Viterbi semiring `𝕍 = ([0, 1]_ℝ, max, ·, 0, 1)`. -/
@[ext] structure ViterbiSemiring where
  /-- Confidence value in `[0, 1]`. -/
  val : ℝ
  /-- Lower bound `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

instance instPartialOrderViterbiSemiring : PartialOrder ViterbiSemiring :=
  PartialOrder.lift ViterbiSemiring.val fun _ _ ↦ ViterbiSemiring.ext
@[simp] theorem ViterbiSemiring.le_iff_val_le {a b : ViterbiSemiring} :
    a ≤ b ↔ a.val ≤ b.val := by rfl

instance instZeroViterbiSemiring : Zero ViterbiSemiring := ⟨⟨0, le_rfl, zero_le_one⟩⟩
instance instOneViterbiSemiring : One ViterbiSemiring := ⟨⟨1, zero_le_one, le_rfl⟩⟩
instance instAddViterbiSemiring : Add ViterbiSemiring :=
  ⟨fun a b ↦ ⟨max a.val b.val, le_max_of_le_left a.nonneg, max_le a.le_one b.le_one⟩⟩
instance instMulViterbiSemiring : Mul ViterbiSemiring :=
  ⟨fun a b ↦ ⟨a.val * b.val, mul_nonneg a.nonneg b.nonneg,
    (mul_le_of_le_one_right a.nonneg b.le_one).trans a.le_one⟩⟩

@[simp] theorem ViterbiSemiring.zero_val : (0 : ViterbiSemiring).val = 0 := by rfl
@[simp] theorem ViterbiSemiring.one_val : (1 : ViterbiSemiring).val = 1 := by rfl
@[simp] theorem ViterbiSemiring.add_val (a b : ViterbiSemiring) :
    (a + b).val = max a.val b.val := by rfl
@[simp] theorem ViterbiSemiring.mul_val (a b : ViterbiSemiring) :
    (a * b).val = a.val * b.val := by rfl

instance instCommSemiringViterbiSemiring : CommSemiring ViterbiSemiring where
  zero := 0; one := 1; add := (· + ·); mul := (· * ·)
  nsmul := nsmulRec; npow := npowRec
  add_assoc a b c := ViterbiSemiring.ext (max_assoc a.val b.val c.val)
  zero_add a := ViterbiSemiring.ext (max_eq_right a.nonneg)
  add_zero a := ViterbiSemiring.ext (max_eq_left a.nonneg)
  add_comm a b := ViterbiSemiring.ext (max_comm a.val b.val)
  mul_assoc a b c := ViterbiSemiring.ext (mul_assoc a.val b.val c.val)
  one_mul a := ViterbiSemiring.ext (one_mul a.val); mul_one a := ViterbiSemiring.ext (mul_one a.val)
  mul_comm a b := ViterbiSemiring.ext (mul_comm a.val b.val)
  zero_mul a := ViterbiSemiring.ext (zero_mul a.val)
  mul_zero a := ViterbiSemiring.ext (mul_zero a.val)
  left_distrib a b c := ViterbiSemiring.ext (mul_max_of_nonneg b.val c.val a.nonneg)
  right_distrib a b c := ViterbiSemiring.ext (max_mul_of_nonneg a.val b.val c.nonneg)

instance instCanonicallyOrderedAddViterbiSemiring : CanonicallyOrderedAdd ViterbiSemiring where
  exists_add_of_le {_a b} h := ⟨b, ViterbiSemiring.ext (max_eq_right h).symm⟩
  le_self_add a b := le_max_left a.val b.val; le_add_self a b := le_max_right b.val a.val

instance instNontrivialViterbiSemiring : Nontrivial ViterbiSemiring :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg ViterbiSemiring.val h)⟩⟩
theorem isAbsorptive_viterbiSemiring : IsAbsorptive ViterbiSemiring := by
  rw [isAbsorptive_iff]; intro a b; ext
  exact max_eq_left (mul_le_of_le_one_right a.nonneg b.le_one)

/-- Semiring isomorphism `𝕍 ≃+* 𝕋` given by `y ↦ -ln y`. -/
noncomputable def viterbiTropRingEquiv : ViterbiSemiring ≃+* TropSemiring where
  toFun y := @ite _ (y.val = 0) (Classical.propDecidable _) 0 ⟨ENNReal.ofReal (-Real.log y.val)⟩
  invFun c := @ite _ (c.cost = ⊤) (Classical.propDecidable _) 0
    ⟨Real.exp (-c.cost.toReal), (Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩
  left_inv y := by
    classical
    by_cases hy : y.val = 0
    · simp only [hy, ↓reduceIte, TropSemiring.zero_cost]; ext; exact hy.symm
    · simp only [hy, ↓reduceIte, ENNReal.ofReal_ne_top]; ext; dsimp only
      rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos y.nonneg y.le_one)), neg_neg,
        Real.exp_log (lt_of_le_of_ne y.nonneg (Ne.symm hy))]
  right_inv c := by
    classical
    by_cases hc : c.cost = ⊤; · ext; simp [hc]
    · simp only [hc, ↓reduceIte, (Real.exp_pos _).ne']; ext; dsimp only
      rw [Real.log_exp, neg_neg, ENNReal.ofReal_toReal hc]
  map_mul' x y := by
    classical
    by_cases hx : x.val = 0
    · have hxy : (x * y).val = 0 := by simp [hx]
      simp only [hx, hxy, ↓reduceIte, zero_mul]
    · by_cases hy : y.val = 0
      · have hxy : (x * y).val = 0 := by simp [hy]
        simp only [hy, hxy, ↓reduceIte, mul_zero]
      · have hxy : (x * y).val ≠ 0 := (mul_pos (lt_of_le_of_ne x.nonneg (Ne.symm hx))
          (lt_of_le_of_ne y.nonneg (Ne.symm hy))).ne'
        simp only [hx, hy, hxy, ↓reduceIte]; ext
        simp only [TropSemiring.mul_cost, ViterbiSemiring.mul_val, Real.log_mul hx hy]
        rw [show -(Real.log x.val + Real.log y.val) = -Real.log x.val + -Real.log y.val by ring,
          ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos x.nonneg x.le_one))
            (neg_nonneg.mpr (Real.log_nonpos y.nonneg y.le_one))]
  map_add' x y := by
    classical
    have hm (u v : ViterbiSemiring) (huv : u.val ≤ v.val) :
        (@ite _ (v.val = 0) (Classical.propDecidable _) (0 : TropSemiring)
          ⟨ENNReal.ofReal (-Real.log v.val)⟩).cost ≤
        (@ite _ (u.val = 0) (Classical.propDecidable _) (0 : TropSemiring)
          ⟨ENNReal.ofReal (-Real.log u.val)⟩).cost := by
      by_cases hu : u.val = 0; · simp [hu]
      · have hup : 0 < u.val := lt_of_le_of_ne u.nonneg (Ne.symm hu)
        simp only [hu, (hup.trans_le huv).ne', ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hup huv))
    rcases le_total x.val y.val with hxy | hyx
    · rw [show x + y = y from ViterbiSemiring.ext (max_eq_right hxy)]
      exact TropSemiring.ext (min_eq_right (hm x y hxy)).symm
    · rw [show x + y = x from ViterbiSemiring.ext (max_eq_left hyx)]
      exact TropSemiring.ext (min_eq_left (hm y x hyx)).symm

noncomputable instance instInfinitarySemiringViterbiSemiring :
    InfinitarySemiring ViterbiSemiring := InfinitarySemiring.ofRingEquiv viterbiTropRingEquiv

/-- Infinitary semiring isomorphism `𝕍 ≅ 𝕋` via `y ↦ -ln y`. -/
noncomputable def viterbiTropEquiv : InfinitaryEquiv ViterbiSemiring TropSemiring where
  toRingEquiv := viterbiTropRingEquiv
  map_isum' _ := by
    rw [isum_def, isum_def]; change viterbiTropRingEquiv (viterbiTropRingEquiv.symm _) = _
    rw [viterbiTropRingEquiv.apply_symm_apply, fiberMult_comp_ringEquiv_symm viterbiTropRingEquiv]
  map_iprod' _ := by
    rw [iprod_def, iprod_def]; change viterbiTropRingEquiv (viterbiTropRingEquiv.symm _) = _
    rw [viterbiTropRingEquiv.apply_symm_apply, fiberMult_comp_ringEquiv_symm viterbiTropRingEquiv]

/-- The semiring of doubt `𝔻 = ([0, 1]_ℝ, min, ⊕, 1, 0)` with `s ⊕ t = min(s + t, 1)`. -/
@[ext] structure DoubtSemiring where
  /-- Doubt value in `[0, 1]`. -/
  val : ℝ
  /-- Lower bound `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

instance instPartialOrderDoubtSemiring : PartialOrder DoubtSemiring :=
  PartialOrder.lift (fun x : DoubtSemiring ↦ OrderDual.toDual x.val) fun _ _ h ↦ DoubtSemiring.ext h
@[simp] theorem DoubtSemiring.le_iff_val_ge {a b : DoubtSemiring} : a ≤ b ↔ b.val ≤ a.val := by rfl
instance instZeroDoubtSemiring : Zero DoubtSemiring := ⟨⟨1, zero_le_one, le_rfl⟩⟩
instance instOneDoubtSemiring : One DoubtSemiring := ⟨⟨0, le_rfl, zero_le_one⟩⟩
instance instAddDoubtSemiring : Add DoubtSemiring :=
  ⟨fun a b ↦ ⟨min a.val b.val, le_min a.nonneg b.nonneg, min_le_of_left_le a.le_one⟩⟩
instance instMulDoubtSemiring : Mul DoubtSemiring :=
  ⟨fun a b ↦ ⟨min (a.val + b.val) 1, le_min (add_nonneg a.nonneg b.nonneg) zero_le_one,
    min_le_right _ _⟩⟩
@[simp] theorem DoubtSemiring.zero_val : (0 : DoubtSemiring).val = 1 := by rfl
@[simp] theorem DoubtSemiring.one_val : (1 : DoubtSemiring).val = 0 := by rfl
@[simp] theorem DoubtSemiring.add_val (a b : DoubtSemiring) :
    (a + b).val = min a.val b.val := by rfl
@[simp] theorem DoubtSemiring.mul_val (a b : DoubtSemiring) :
    (a * b).val = min (a.val + b.val) 1 := by rfl

private lemma ennreal_min_add_one (x y : ℝ≥0∞) : min (x + y) 1 = min (min x 1 + min y 1) 1 := by
  rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, min_eq_right (le_add_left hy),
      min_eq_right (le_add_left le_rfl)]
  · rw [min_eq_right hx, min_eq_left hy, min_eq_right (le_add_right hx),
      min_eq_right (le_add_right le_rfl)]
  · rw [min_eq_right hx, min_eq_right hy, min_eq_right (le_add_right hx),
      min_eq_right (le_add_right le_rfl)]

private lemma ennreal_cap_add (x y : ℝ≥0∞) : (min (x + y) (1 : ℝ≥0∞)).toReal =
    min ((min x (1 : ℝ≥0∞)).toReal + (min y (1 : ℝ≥0∞)).toReal) 1 := by
  rw [ennreal_min_add_one]
  have hxt : min x (1 : ℝ≥0∞) ≠ ⊤ := (min_le_right _ _ |>.trans_lt ENNReal.one_lt_top).ne
  have hyt : min y (1 : ℝ≥0∞) ≠ ⊤ := (min_le_right _ _ |>.trans_lt ENNReal.one_lt_top).ne
  rcases le_total (min x (1 : ℝ≥0∞) + min y 1) 1 with hle | hge
  · have hle' : (min x (1 : ℝ≥0∞)).toReal + (min y 1).toReal ≤ 1 := by
      simpa [← ENNReal.toReal_add hxt hyt] using ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [min_eq_left hle, ENNReal.toReal_add hxt hyt, min_eq_left hle']
  · have hge' : 1 ≤ (min x (1 : ℝ≥0∞)).toReal + (min y 1).toReal := by
      simpa [← ENNReal.toReal_add hxt hyt] using
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxt, hyt⟩) hge
    rw [min_eq_right hge, ENNReal.toReal_one, min_eq_right hge']

private lemma ennreal_cap_min (x y : ℝ≥0∞) : (min (min x y) (1 : ℝ≥0∞)).toReal =
    min (min x (1 : ℝ≥0∞)).toReal (min y (1 : ℝ≥0∞)).toReal := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono
      (min_le_right y (1 : ℝ≥0∞) |>.trans_lt ENNReal.one_lt_top).ne (min_le_min_right 1 h))]
  · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono
      (min_le_right x (1 : ℝ≥0∞) |>.trans_lt ENNReal.one_lt_top).ne (min_le_min_right 1 h))]

private lemma ennreal_finset_sum_min_one {α : Type*} (s : Finset α) (g : α → ℝ≥0∞) :
    min (∑ x ∈ s, g x) 1 = min (∑ x ∈ s, min (g x) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ennreal_min_add_one, ih]
    conv_rhs => rw [ennreal_min_add_one, min_eq_left (min_le_right (g a) 1)]

noncomputable instance instCommSemiringDoubtSemiring : CommSemiring DoubtSemiring :=
  commSemiringOfRetract (fun d ↦ (⟨ENNReal.ofReal d.val⟩ : TropSemiring))
    (fun t ↦ ⟨(min t.cost (1 : ℝ≥0∞)).toReal, ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)⟩)
    (fun d ↦ DoubtSemiring.ext <| by
      dsimp only
      rw [min_eq_left (ENNReal.ofReal_le_one.mpr d.le_one), ENNReal.toReal_ofReal d.nonneg])
    (by ext; simp) (by ext; simp)
    (fun x y ↦ by exact DoubtSemiring.ext (ennreal_cap_min x.cost y.cost))
    (fun x y ↦ by exact DoubtSemiring.ext (ennreal_cap_add x.cost y.cost))

instance instCanonicallyOrderedAddDoubtSemiring : CanonicallyOrderedAdd DoubtSemiring where
  exists_add_of_le {_a b} h := ⟨b, DoubtSemiring.ext (min_eq_right h).symm⟩
  le_self_add a b := min_le_left a.val b.val; le_add_self a b := min_le_right b.val a.val

instance instNontrivialDoubtSemiring : Nontrivial DoubtSemiring :=
  ⟨⟨0, 1, fun h ↦ one_ne_zero (congrArg DoubtSemiring.val h)⟩⟩
theorem isAbsorptive_doubtSemiring : IsAbsorptive DoubtSemiring := by
  rw [isAbsorptive_iff]; intro a b; ext
  exact min_eq_left (le_min (le_add_of_nonneg_right b.nonneg) a.le_one)

/-- Truncation semiring homomorphism `t ↦ min(t, 1)` from `TropSemiring` onto `DoubtSemiring`. -/
noncomputable def tropToDoubtHom : TropSemiring →+* DoubtSemiring where
  toFun t := ⟨(min t.cost (1 : ℝ≥0∞)).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by exact DoubtSemiring.ext (ennreal_cap_min x.cost y.cost)
  map_mul' x y := by exact DoubtSemiring.ext (ennreal_cap_add x.cost y.cost)

/-- Cost embedding `d ↦ ENNReal.ofReal d.val` from `DoubtSemiring` into `ℝ≥0∞`. -/
noncomputable abbrev DoubtSemiring.toENNReal (d : DoubtSemiring) : ℝ≥0∞ := ENNReal.ofReal d.val

private noncomputable abbrev dCost : DoubtSemiring → ℝ≥0∞ := DoubtSemiring.toENNReal

noncomputable instance instInfinitarySemiringDoubtSemiring : InfinitarySemiring DoubtSemiring where
  msum μ := tropToDoubtHom ⟨⨅ a : {x : DoubtSemiring // μ x ≠ 0}, a.1.toENNReal⟩
  mprod μ := tropToDoubtHom ⟨⨆ s : Finset (MultCarrier μ), ∑ x ∈ s, x.1.toENNReal⟩
  msum_fin {k} f := by
    have h1 : (⟨⨅ a : {x : DoubtSemiring // fiberMult f x ≠ 0}, dCost a.1⟩ : TropSemiring) =
        ∑ i : Fin k, (⟨dCost (f i)⟩ : TropSemiring) := by
      rw [← isum_fintype]; ext; rw [isum_tropSemiring_cost, iInf_fiberMult f dCost]
    change tropToDoubtHom ⟨⨅ a : {x // fiberMult f x ≠ 0}, dCost a.1⟩ = _
    rw [h1, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ DoubtSemiring.ext <| by
      change (min (ENNReal.ofReal (f i).val) (1 : ℝ≥0∞)).toReal = (f i).val
      rw [min_eq_left (ENNReal.ofReal_le_one.mpr (f i).le_one), ENNReal.toReal_ofReal (f i).nonneg]
  mprod_fin {k} f := by
    have h1 : (⟨⨆ s : Finset (MultCarrier (fiberMult f)), ∑ x ∈ s, dCost x.1⟩ : TropSemiring) =
        ∏ i : Fin k, (⟨dCost (f i)⟩ : TropSemiring) := by
      rw [← iprod_fintype]; ext; rw [iprod_tropSemiring_cost]
      exact iSup_finset_sum_of_fiberMult_eq (fiberMult_multCarrier_fst (fiberMult f)) dCost
    change tropToDoubtHom ⟨⨆ s : Finset (MultCarrier (fiberMult f)), ∑ x ∈ s, dCost x.1⟩ = _
    rw [h1, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ DoubtSemiring.ext <| by
      change (min (ENNReal.ofReal (f i).val) (1 : ℝ≥0∞)).toReal = (f i).val
      rw [min_eq_left (ENNReal.ofReal_le_one.mpr (f i).le_one), ENNReal.toReal_ofReal (f i).nonneg]
  msum_const_zero k := by
    ext; have h1 : (1 : ℝ≥0∞) ≤ ⨅ a : {x : DoubtSemiring // constMult 0 k x ≠ 0},
        ENNReal.ofReal a.1.val := le_iInf fun ⟨_, hx⟩ ↦ by
      obtain ⟨rfl, _⟩ := constMult_ne_zero_iff.mp hx; simp
    change (min _ (1 : ℝ≥0∞)).toReal = 1; rw [min_eq_right h1, ENNReal.toReal_one]
  mprod_of_zero_pos μ h0 := by
    ext; let z₀ : MultCarrier μ := ⟨0, 0, pos_iff_ne_zero.mpr h0⟩
    have h1 : (1 : ℝ≥0∞) ≤ ⨆ s : Finset (MultCarrier μ), ∑ x ∈ s, ENNReal.ofReal x.1.val := by
      simpa [z₀] using
        le_iSup (fun s : Finset (MultCarrier μ) ↦ ∑ x ∈ s, ENNReal.ofReal x.1.val) {z₀}
    change (min _ (1 : ℝ≥0∞)).toReal = 1; rw [min_eq_right h1, ENNReal.toReal_one]
  msum_add μ₁ μ₂ := by
    rw [← map_add]; congr 1; exact TropSemiring.ext (iInf_add_profile dCost μ₁ μ₂)
  mprod_add μ₁ μ₂ := by
    rw [← map_mul]; congr 1; exact TropSemiring.ext (mSupSum_add (fun g _ ↦ ENNReal.iSup_add g)
      (fun _ _ _ _ ↦ add_le_add) dCost μ₁ μ₂ (fun _ ↦ zero_le) (fun _ ↦ zero_le))
  msum_mono_carrier {ι f g} h := by
    have ht : (⟨⨅ a : {x // fiberMult f x ≠ 0}, dCost a.1⟩ : TropSemiring) ≤
        ⟨⨅ a : {x // fiberMult g x ≠ 0}, dCost a.1⟩ := by
      rw [TropSemiring.mk_le_mk, iInf_fiberMult g dCost, iInf_fiberMult f dCost]
      exact iInf_mono fun i ↦ ENNReal.ofReal_le_ofReal (h i)
    obtain ⟨c, hc⟩ := exists_add_of_le ht; change tropToDoubtHom _ ≤ tropToDoubtHom _
    rw [hc, map_add]; exact le_self_add
  mprod_mono_carrier {ι f g} h := by
    have ht : (⟨⨆ s : Finset (MultCarrier (fiberMult f)), ∑ x ∈ s, dCost x.1⟩ : TropSemiring) ≤
        ⟨⨆ s : Finset (MultCarrier (fiberMult g)), ∑ x ∈ s, dCost x.1⟩ :=
      mSupSum_mono (fun _ _ _ _ ↦ add_le_add) dCost fun i ↦ ENNReal.ofReal_le_ofReal (h i)
    obtain ⟨c, hc⟩ := exists_add_of_le ht; change tropToDoubtHom _ ≤ tropToDoubtHom _
    rw [hc, map_add]; exact le_self_add
  msum_fiber μ := by
    ext; have hof (u : ℝ≥0∞) : ENNReal.ofReal (min u (1 : ℝ≥0∞)).toReal = min u 1 :=
      ENNReal.ofReal_toReal (min_le_right u 1 |>.trans_lt ENNReal.one_lt_top).ne
    change (min _ (1 : ℝ≥0∞)).toReal = (min _ (1 : ℝ≥0∞)).toReal; congr 1
    rw [iInf_fiberMult _ dCost, iInf_constMult_fiber dCost μ]
    refine le_antisymm (le_min (le_iInf fun a ↦ ?_) (min_le_right _ 1))
      (le_min (le_iInf fun a ↦ ?_) (min_le_right _ 1))
    · change _ ≤ ENNReal.ofReal (min _ (1 : ℝ≥0∞)).toReal; rw [hof]
      exact le_min ((min_le_left _ 1).trans (iInf_le _ a)) (min_le_right _ 1)
    · refine min_le_of_left_le ((iInf_le _ a).trans ?_)
      change ENNReal.ofReal (min _ (1 : ℝ≥0∞)).toReal ≤ _; rw [hof]; exact min_le_left _ 1
  mprod_fiber μ := by
    ext; have hof (u : ℝ≥0∞) : ENNReal.ofReal (min u (1 : ℝ≥0∞)).toReal = min u 1 :=
      ENNReal.ofReal_toReal (min_le_right u 1 |>.trans_lt ENNReal.one_lt_top).ne
    change (min _ (1 : ℝ≥0∞)).toReal = (min _ (1 : ℝ≥0∞)).toReal; congr 1
    rw [iSup_finset_sum_of_fiberMult_eq (fiberMult_multCarrier_fst _) dCost,
      iSup_finset_sum_fiber (fun g _ ↦ ENNReal.iSup_add g) (fun _ _ _ _ ↦ add_le_add) dCost μ,
      iSup_inf_eq, iSup_inf_eq]
    refine iSup_congr fun A ↦ ?_; rw [ennreal_finset_sum_min_one]
    refine congrArg (min · 1) (Finset.sum_congr rfl fun a _ ↦ ?_)
    change min _ 1 = ENNReal.ofReal (min _ (1 : ℝ≥0∞)).toReal; rw [hof]

/-- The Łukasiewicz semiring `𝕃 = ([0, 1]_ℝ, max, ⊙, 0, 1)` with `s ⊙ t = max(s + t - 1, 0)`. -/
@[ext] structure LukasiewiczSemiring where
  /-- Truth value in `[0, 1]`. -/
  val : ℝ
  /-- Lower bound `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

instance instPartialOrderLukasiewiczSemiring : PartialOrder LukasiewiczSemiring :=
  PartialOrder.lift LukasiewiczSemiring.val fun _ _ ↦ LukasiewiczSemiring.ext
@[simp] theorem LukasiewiczSemiring.le_iff_val_le {a b : LukasiewiczSemiring} :
    a ≤ b ↔ a.val ≤ b.val := by rfl
instance instZeroLukasiewiczSemiring : Zero LukasiewiczSemiring := ⟨⟨0, le_rfl, zero_le_one⟩⟩
instance instOneLukasiewiczSemiring : One LukasiewiczSemiring := ⟨⟨1, zero_le_one, le_rfl⟩⟩
instance instAddLukasiewiczSemiring : Add LukasiewiczSemiring :=
  ⟨fun a b ↦ ⟨max a.val b.val, le_max_of_le_left a.nonneg, max_le a.le_one b.le_one⟩⟩
instance instMulLukasiewiczSemiring : Mul LukasiewiczSemiring :=
  ⟨fun a b ↦ ⟨max (a.val + b.val - 1) 0, le_max_right _ _,
    max_le (by linarith [a.le_one, b.le_one]) zero_le_one⟩⟩
@[simp] theorem LukasiewiczSemiring.zero_val : (0 : LukasiewiczSemiring).val = 0 := by rfl
@[simp] theorem LukasiewiczSemiring.one_val : (1 : LukasiewiczSemiring).val = 1 := by rfl
@[simp] theorem LukasiewiczSemiring.add_val (a b : LukasiewiczSemiring) :
    (a + b).val = max a.val b.val := by rfl
@[simp] theorem LukasiewiczSemiring.mul_val (a b : LukasiewiczSemiring) :
    (a * b).val = max (a.val + b.val - 1) 0 := by rfl

private lemma luk_sub_min (x y : ℝ) : 1 - min x y = max (1 - x) (1 - y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

private lemma luk_sub_mul (x y : ℝ) : 1 - min (x + y) 1 = max ((1 - x) + (1 - y) - 1) 0 := by
  rcases le_total (x + y) 1 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, sub_self, max_eq_right (by linarith)]

noncomputable instance instCommSemiringLukasiewiczSemiring : CommSemiring LukasiewiczSemiring :=
  commSemiringOfRetract
    (fun s : LukasiewiczSemiring ↦ (⟨1 - s.val, sub_nonneg.mpr s.le_one, sub_le_self 1 s.nonneg⟩ :
      DoubtSemiring))
    (fun d : DoubtSemiring ↦ ⟨1 - d.val, sub_nonneg.mpr d.le_one, sub_le_self 1 d.nonneg⟩)
    (fun _ ↦ LukasiewiczSemiring.ext (by ring))
    (LukasiewiczSemiring.ext (by simp)) (LukasiewiczSemiring.ext (by simp))
    (fun x y ↦ by exact LukasiewiczSemiring.ext (luk_sub_min x.val y.val))
    (fun x y ↦ by exact LukasiewiczSemiring.ext (luk_sub_mul x.val y.val))

instance instCanonicallyOrderedAddLukasiewiczSemiring :
    CanonicallyOrderedAdd LukasiewiczSemiring where
  exists_add_of_le {_a b} h := ⟨b, LukasiewiczSemiring.ext (max_eq_right h).symm⟩
  le_self_add a b := le_max_left a.val b.val; le_add_self a b := le_max_right b.val a.val

instance instNontrivialLukasiewiczSemiring : Nontrivial LukasiewiczSemiring :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg LukasiewiczSemiring.val h)⟩⟩
theorem isAbsorptive_lukasiewiczSemiring : IsAbsorptive LukasiewiczSemiring := by
  rw [isAbsorptive_iff]; intro a b; ext
  exact max_eq_left (max_le (by linarith [b.le_one]) a.nonneg)

/-- Semiring isomorphism `𝕃 ≃+* 𝔻` given by `s ↦ 1 - s`. -/
def lukasiewiczDoubtRingEquiv : LukasiewiczSemiring ≃+* DoubtSemiring where
  toFun s := ⟨1 - s.val, sub_nonneg.mpr s.le_one, sub_le_self 1 s.nonneg⟩
  invFun d := ⟨1 - d.val, sub_nonneg.mpr d.le_one, sub_le_self 1 d.nonneg⟩
  left_inv _ := LukasiewiczSemiring.ext (by ring); right_inv _ := DoubtSemiring.ext (by ring)
  map_add' s t := DoubtSemiring.ext <| by
    have h := luk_sub_min (1 - s.val) (1 - t.val); rw [sub_sub_cancel, sub_sub_cancel] at h
    simp only [LukasiewiczSemiring.add_val, DoubtSemiring.add_val]; linarith
  map_mul' s t := DoubtSemiring.ext <| by
    have h := luk_sub_mul (1 - s.val) (1 - t.val); rw [sub_sub_cancel, sub_sub_cancel] at h
    simp only [LukasiewiczSemiring.mul_val, DoubtSemiring.mul_val]; linarith

noncomputable instance instInfinitarySemiringLukasiewiczSemiring :
    InfinitarySemiring LukasiewiczSemiring :=
  InfinitarySemiring.ofRingEquiv lukasiewiczDoubtRingEquiv

/-- Infinitary semiring isomorphism `𝕃 ≅ 𝔻` via `s ↦ 1 - s`. -/
noncomputable def lukasiewiczDoubtEquiv : InfinitaryEquiv LukasiewiczSemiring DoubtSemiring where
  toRingEquiv := lukasiewiczDoubtRingEquiv
  map_isum' _ := by
    rw [isum_def, isum_def]; change lukasiewiczDoubtRingEquiv (lukasiewiczDoubtRingEquiv.symm _) = _
    rw [lukasiewiczDoubtRingEquiv.apply_symm_apply,
      fiberMult_comp_ringEquiv_symm lukasiewiczDoubtRingEquiv]
  map_iprod' _ := by
    rw [iprod_def, iprod_def]
    change lukasiewiczDoubtRingEquiv (lukasiewiczDoubtRingEquiv.symm _) = _
    rw [lukasiewiczDoubtRingEquiv.apply_symm_apply,
      fiberMult_comp_ringEquiv_symm lukasiewiczDoubtRingEquiv]

end Papers.arxiv_2308_04910
