module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_101.BitPigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential `RAT⁻` Lower Bound for `BPHP_{2^k}` (Buss–Thapen 2019, Theorem 5.4)

Self-contained proof of the Buss–Thapen exponential `RAT⁻` lower bound on the bit pigeonhole
principle `BPHP_{2^k}` (used in Sections 5.2 and 6 of Yolcu and Heule, *Exponential Separations
Using Guarded Extension Variables*, LIPIcs ITCS 2023).

Given a `RAT⁻` refutation of `BPHP_{2^k}` (`k ≥ 4`, `n = 2^k`, `w = n / 4`, `s = n / 8`) of size
`N < (24 / 23)^s`, a counting argument over ordered partial injections of size `s` produces a
partial injection `ρ` of size `s` satisfying every wide clause (`≥ w` pigeons) in the proof. By
induction on the `RAT⁻` derivation, no partial injection extending `ρ` can falsify any derived
clause (using Lemma 17 and `exists_card_le_one_of_upDerivesEmpty` on the flipped-hole `BPHP`
clause at each `RAT` step), contradicting `⊥ ∈ Δ`.

## Main definitions

* `BPHPInj`: partial injections of pigeons `Fin (2^k + 1)` into holes `Fin (2^k)` and their
  induced partial truth assignments on `BPHP k`.
* `bphpPigeonsOf`: the set of pigeons whose bit variables appear in a clause.

## Main results

* `bussThapen_sizeRATMinus_BPHP`: `2 ^ (2 ^ k / 136) ≤ sizeRATMinus (BPHP k)` for all `k ≥ 1`.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL Finset

/-! ### Bit Flipping and Partial Injections for `BPHP_{2^k}` -/

/-- Flip bit `ℓ` of hole `h : Fin (2 ^ k)`. -/
def flipBit {k : ℕ} (h : Fin (2 ^ k)) (ℓ : Fin k) : Fin (2 ^ k) :=
  ⟨h.1 ^^^ 2 ^ ℓ.1, Nat.xor_lt_two_pow h.2 (Nat.pow_lt_pow_right (by decide) ℓ.2)⟩

theorem testBit_flipBit_self {k : ℕ} (h : Fin (2 ^ k)) (ℓ : Fin k) :
    (flipBit h ℓ).1.testBit ℓ.1 = !(h.1.testBit ℓ.1) := by
  simp [flipBit, Nat.testBit_xor]

theorem testBit_flipBit_ne {k : ℕ} (h : Fin (2 ^ k)) {ℓ ℓ' : Fin k} (hne : ℓ' ≠ ℓ) :
    (flipBit h ℓ).1.testBit ℓ'.1 = h.1.testBit ℓ'.1 := by
  have hne' : ℓ.1 ≠ ℓ'.1 := fun heq => hne (Fin.ext heq.symm)
  simp [flipBit, Nat.testBit_xor, hne']

theorem flipBit_flipBit {k : ℕ} (h : Fin (2 ^ k)) (ℓ : Fin k) :
    flipBit (flipBit h ℓ) ℓ = h := by
  ext
  simp [flipBit, Nat.xor_assoc]

theorem flipBit_ne_self {k : ℕ} (h : Fin (2 ^ k)) (ℓ : Fin k) :
    flipBit h ℓ ≠ h := by
  intro heq
  have htb := congrArg (fun x : Fin (2 ^ k) => x.1.testBit ℓ.1) heq
  rw [testBit_flipBit_self] at htb
  cases hb : h.1.testBit ℓ.1 <;> simp [hb] at htb

/-- Holes `h : Fin (2 ^ k)` whose bit `ℓ` equals `b`. -/
def holesWithBit (k : ℕ) (ℓ : Fin k) (b : Bool) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun h => h.1.testBit ℓ.1 = b

theorem card_holesWithBit (k : ℕ) (ℓ : Fin k) (b : Bool) :
    2 * (holesWithBit k ℓ b).card = 2 ^ k := by
  have hbij : (holesWithBit k ℓ b).card = (holesWithBit k ℓ (!b)).card := by
    refine Finset.card_bij (fun h _ => flipBit h ℓ) ?_ ?_ ?_
    · intro h hh
      simp only [holesWithBit, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [testBit_flipBit_self, hh]
    · intro h₁ _ h₂ _ heq
      have := congrArg (fun x => flipBit x ℓ) heq
      simpa [flipBit_flipBit] using this
    · intro h hh
      refine ⟨flipBit h ℓ, ?_, flipBit_flipBit h ℓ⟩
      simp only [holesWithBit, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [testBit_flipBit_self, hh, Bool.not_not]
  have hdisj : Disjoint (holesWithBit k ℓ b) (holesWithBit k ℓ (!b)) := by
    refine Finset.disjoint_left.2 fun h h1 h2 => ?_
    simp only [holesWithBit, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases b <;> cases h2
  have hunion : holesWithBit k ℓ b ∪ holesWithBit k ℓ (!b) = Finset.univ := by
    ext h
    simp only [holesWithBit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases hb : h.1.testBit ℓ.1 <;> cases b <;> simp
  have htot : (holesWithBit k ℓ b).card + (holesWithBit k ℓ (!b)).card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- A partial injection from `2^k + 1` pigeons into `2^k` holes. -/
@[ext] structure BPHPInj (k : ℕ) where
  /-- Partial map assigning each pigeon to at most one hole. -/
  fn : Fin (2 ^ k + 1) → Option (Fin (2 ^ k))
  /-- Distinct assigned pigeons map to distinct holes. -/
  inj : ∀ {i₁ i₂ h}, fn i₁ = some h → fn i₂ = some h → i₁ = i₂

namespace BPHPInj

/-- Domain (assigned pigeons) of a partial injection. -/
def dom {k : ℕ} (ρ : BPHPInj k) : Finset (Fin (2 ^ k + 1)) :=
  Finset.univ.filter fun i => (ρ.fn i).isSome

/-- Range (occupied holes) of a partial injection. -/
noncomputable def ran {k : ℕ} (ρ : BPHPInj k) : Finset (Fin (2 ^ k)) := by
  classical exact Finset.univ.filter fun h => ∃ i, ρ.fn i = some h

theorem mem_dom {k : ℕ} {ρ : BPHPInj k} {i : Fin (2 ^ k + 1)} :
    i ∈ ρ.dom ↔ ∃ h, ρ.fn i = some h := by
  simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]

theorem mem_ran {k : ℕ} {ρ : BPHPInj k} {h : Fin (2 ^ k)} :
    h ∈ ρ.ran ↔ ∃ i, ρ.fn i = some h := by
  classical simp [ran]

theorem card_ran_eq_card_dom {k : ℕ} (ρ : BPHPInj k) : ρ.ran.card = ρ.dom.card := by
  classical
  refine (Finset.card_bij (fun i hi => Option.get (ρ.fn i) ((Finset.mem_filter.1 hi).2))
    ?_ ?_ ?_).symm
  · intro i hi
    refine mem_ran.2 ⟨i, ?_⟩
    exact (Option.some_get ((Finset.mem_filter.1 hi).2)).symm
  · intro i₁ hi1 i₂ hi2 heq
    have h1 := (Option.some_get ((Finset.mem_filter.1 hi1).2)).symm
    have h2 := (Option.some_get ((Finset.mem_filter.1 hi2).2)).symm
    exact ρ.inj h1 (heq ▸ h2)
  · intro h hh
    obtain ⟨i, hi⟩ := mem_ran.1 hh
    refine ⟨i, mem_dom.2 ⟨h, hi⟩, ?_⟩
    simp [hi]

/-- Partial truth assignment on `ℕ` induced by a partial injection `ρ : BPHPInj k`. -/
def toAssign {k : ℕ} (ρ : BPHPInj k) : PartialAssign ℕ :=
  fun v =>
    if hv : v < (2 ^ k + 1) * k then
      (ρ.fn ⟨v / k, by exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hv)⟩).map
        fun h => h.1.testBit (v % k)
    else none

theorem toAssign_bphpVar {k : ℕ} (ρ : BPHPInj k) (i : Fin (2 ^ k + 1)) (ℓ : Fin k) :
    ρ.toAssign (bphpVar k i ℓ) = (ρ.fn i).map fun h => h.1.testBit ℓ.1 := by
  have hlt := bphpVar_lt k i ℓ
  unfold toAssign
  rw [dite_eq_left hlt]
  have hfin : (⟨bphpVar k i ℓ / k, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)⟩ :
      Fin (2 ^ k + 1)) = i := Fin.ext (bphpVar_div i ℓ)
  rw [hfin, bphpVar_mod]

/-- `α` extends `ρ` as a partial injection. -/
def Extends {k : ℕ} (α ρ : BPHPInj k) : Prop :=
  ∀ i h, ρ.fn i = some h → α.fn i = some h

theorem extends_refl {k : ℕ} (ρ : BPHPInj k) : ρ.Extends ρ := fun _ _ h => h

theorem extends_trans {k : ℕ} {α β γ : BPHPInj k} (h1 : α.Extends β) (h2 : β.Extends γ) :
    α.Extends γ := fun i h hi => h1 i h (h2 i h hi)

theorem toAssign_extends {k : ℕ} {α ρ : BPHPInj k} (h : α.Extends ρ) :
    α.toAssign.Extends ρ.toAssign := by
  rw [PartialAssign.extends_iff]
  intro v b hv
  unfold toAssign at hv ⊢
  split_ifs at hv ⊢ with hlt
  rw [Option.map_eq_some_iff] at hv ⊢
  obtain ⟨hole, hhole, rfl⟩ := hv
  exact ⟨hole, h _ _ hhole, rfl⟩

theorem satisfiesClause_mono {k : ℕ} {α ρ : BPHPInj k} (h : α.Extends ρ)
    {C : Clause ℕ} (hρ : ρ.toAssign.SatisfiesClause C) : α.toAssign.SatisfiesClause C := by
  obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hρ
  exact PartialAssign.satisfiesClause_iff.2 ⟨l, hl,
    PartialAssign.satisfiesLit_iff.2
      (PartialAssign.extends_iff.1 (toAssign_extends h) l.1 l.2
        (PartialAssign.satisfiesLit_iff.1 hsatl))⟩

/-- `ρ` falsifies every literal of clause `C`. -/
def FalsifiesClause {k : ℕ} (ρ : BPHPInj k) (C : Clause ℕ) : Prop :=
  ∀ l ∈ C.lits, ρ.toAssign.FalsifiesLit l

theorem falsifiesClause_mono {k : ℕ} {α ρ : BPHPInj k} (h : α.Extends ρ)
    {C : Clause ℕ} (hρ : ρ.FalsifiesClause C) : α.FalsifiesClause C :=
  fun l hl => PartialAssign.falsifiesLit_iff.2
    (PartialAssign.extends_iff.1 (toAssign_extends h) l.1 (!l.2)
      (PartialAssign.falsifiesLit_iff.1 (hρ l hl)))

theorem falsifiesClause_empty {k : ℕ} (ρ : BPHPInj k) :
    ρ.FalsifiesClause Clause.empty :=
  fun _ hl => by simp at hl

theorem not_falsifiesClause_of_satisfies {k : ℕ} {ρ : BPHPInj k} {C : Clause ℕ}
    (hsat : ρ.toAssign.SatisfiesClause C) : ¬ ρ.FalsifiesClause C := by
  intro hfal
  obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hsat
  have hfl := hfal l hl
  rw [PartialAssign.satisfiesLit_iff] at hsatl
  rw [PartialAssign.falsifiesLit_iff, hsatl] at hfl
  have hbeq := Option.some.inj hfl
  cases hb : l.2 <;> simp [hb] at hbeq

/-- No partial injection can falsify any axiom of `BPHP k`. -/
theorem not_falsifiesClause_bphpClause {k : ℕ} (hk : 1 ≤ k) (ρ : BPHPInj k)
    (i j : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) (hij : i ≠ j) :
    ¬ ρ.FalsifiesClause (bphpClause k i j h hij) := by
  intro hfal
  have hmatch : ∀ a : Fin (2 ^ k + 1),
      (∀ ℓ : Fin k, ρ.toAssign.FalsifiesLit (bphpLit k a h ℓ)) → ρ.fn a = some h := by
    intro a ha
    have h0 := ha ⟨0, hk⟩
    rw [PartialAssign.falsifiesLit_iff, bphpLit_eq, toAssign_bphpVar] at h0
    cases hfa : ρ.fn a with
    | none => simp [hfa] at h0
    | some h₁ =>
      congr 1
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro m
      by_cases hmk : m < k
      · have hm := ha ⟨m, hmk⟩
        rw [PartialAssign.falsifiesLit_iff, bphpLit_eq, toAssign_bphpVar, hfa] at hm
        simpa using hm
      · have hle : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁.2 hle),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le h.2 hle)]
  have hi : ρ.fn i = some h := hmatch i fun ℓ =>
    hfal _ (by
      rw [lits_bphpClause]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)))
  have hj : ρ.fn j = some h := hmatch j fun ℓ =>
    hfal _ (by
      rw [lits_bphpClause]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)))
  exact hij (ρ.inj hi hj)

/-- Restrict a partial injection to a subset of pigeons `S`. -/
def restrictDom {k : ℕ} (ρ : BPHPInj k) (S : Finset (Fin (2 ^ k + 1))) : BPHPInj k where
  fn i := if i ∈ S then ρ.fn i else none
  inj := by
    intro i₁ i₂ h h1 h2
    split_ifs at h1 h2
    exact ρ.inj h1 h2

theorem dom_restrictDom {k : ℕ} (ρ : BPHPInj k) (S : Finset (Fin (2 ^ k + 1))) :
    (ρ.restrictDom S).dom = ρ.dom ∩ S := by
  ext i
  simp only [mem_dom, restrictDom, Finset.mem_inter]
  by_cases hi : i ∈ S <;> simp [hi]

/-- Extend a partial injection by mapping an unassigned pigeon `i` to an unoccupied hole `h`. -/
def extendOne {k : ℕ} (ρ : BPHPInj k) (i : Fin (2 ^ k + 1)) (h : Fin (2 ^ k))
    (hh : h ∉ ρ.ran) : BPHPInj k where
  fn x := if x = i then some h else ρ.fn x
  inj := by
    intro x₁ x₂ h' h1 h2
    split_ifs at h1 h2 with hx1 hx2 hx2
    · exact hx1.trans hx2.symm
    · have hh' : h = h' := Option.some.inj h1
      exact absurd (mem_ran.2 ⟨x₂, hh' ▸ h2⟩) hh
    · have hh' : h = h' := Option.some.inj h2
      exact absurd (mem_ran.2 ⟨x₁, hh' ▸ h1⟩) hh
    · exact ρ.inj h1 h2

theorem extendOne_extends {k : ℕ} (ρ : BPHPInj k) (i : Fin (2 ^ k + 1)) (h : Fin (2 ^ k))
    (hi : ρ.fn i = none) (hh : h ∉ ρ.ran) : (ρ.extendOne i h hh).Extends ρ := by
  intro x h' hx
  simp only [extendOne]
  split_ifs with hxi
  · subst hxi; rw [hi] at hx; cases hx
  · exact hx

theorem card_dom_extendOne {k : ℕ} (ρ : BPHPInj k) (i : Fin (2 ^ k + 1)) (h : Fin (2 ^ k))
    (hi : ρ.fn i = none) (hh : h ∉ ρ.ran) :
    (ρ.extendOne i h hh).dom.card = ρ.dom.card + 1 := by
  have hdom : (ρ.extendOne i h hh).dom = insert i ρ.dom := by
    ext x
    simp only [mem_dom, extendOne, Finset.mem_insert]
    by_cases hx : x = i
    · subst hx; simp
    · simp [hx]
  have hni : i ∉ ρ.dom := fun hm => by
    obtain ⟨h', hh'⟩ := mem_dom.1 hm; rw [hi] at hh'; cases hh'
  rw [hdom, Finset.card_insert_of_notMem hni]

end BPHPInj

/-! ### Pigeons Mentioned by a Clause and Ordered Injection Counting -/

/-- Set of pigeons `i : Fin (2 ^ k + 1)` with some bit variable occurring in `C`. -/
def bphpPigeonsOf (k : ℕ) (C : Clause ℕ) : Finset (Fin (2 ^ k + 1)) :=
  Finset.univ.filter fun i => ∃ ℓ : Fin k, bphpVar k i ℓ ∈ C.vars

theorem card_bphpPigeonsOf_bphpClause {k : ℕ} (i j : Fin (2 ^ k + 1)) (h : Fin (2 ^ k))
    (hij : i ≠ j) : (bphpPigeonsOf k (bphpClause k i j h hij)).card ≤ 2 := by
  refine (Finset.card_le_card (t := ({i, j} : Finset (Fin (2 ^ k + 1)))) ?_).trans
    (Finset.card_le_two)
  intro a ha
  simp only [bphpPigeonsOf, Finset.mem_filter, Finset.mem_univ, true_and, Clause.mem_vars,
    lits_bphpClause, Finset.mem_union, Finset.mem_image] at ha
  obtain ⟨ℓ, b, hmem⟩ := ha
  rcases hmem with ⟨ℓ', h1⟩ | ⟨ℓ', h1⟩
  · have : i = a := (bphpVar_eq (by simpa [bphpLit_eq] using congrArg Prod.fst h1)).1
    subst this; simp
  · have : j = a := (bphpVar_eq (by simpa [bphpLit_eq] using congrArg Prod.fst h1)).1
    subst this; simp

/-- Lookup in an association list. -/
private def listLookup {α β : Type*} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: rest, x => if x = a then some b else listLookup rest x

private theorem listLookup_eq_some_of_mem {α β : Type*} [DecidableEq α] :
    ∀ {L : List (α × β)}, (L.map Prod.fst).Nodup → ∀ {a b}, (a, b) ∈ L → listLookup L a = some b
  | [], _, _, _, h => by simp at h
  | (a', b') :: rest, hnd, a, b, hmem => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [listLookup]
    rcases List.mem_cons.1 hmem with heq | hrest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp
    · have hne : a ≠ a' := fun heq => hnd.1 ⟨(a, b), hrest, heq⟩
      simp [hne, listLookup_eq_some_of_mem hnd.2 hrest]

private theorem mem_of_listLookup_eq_some {α β : Type*} [DecidableEq α] :
    ∀ {L : List (α × β)} {a b}, listLookup L a = some b → (a, b) ∈ L
  | [], _, _, h => by cases h
  | (a', b') :: rest, a, b, h => by
    simp only [listLookup] at h
    split_ifs at h with ha
    · subst ha; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_listLookup_eq_some h)

private def seqPigeons {k : ℕ} (L : List (Fin (2 ^ k + 1) × Fin (2 ^ k))) :
    Finset (Fin (2 ^ k + 1)) :=
  (L.map Prod.fst).toFinset

private def seqHoles {k : ℕ} (L : List (Fin (2 ^ k + 1) × Fin (2 ^ k))) :
    Finset (Fin (2 ^ k)) :=
  (L.map Prod.snd).toFinset

private def injOfSeq {k : ℕ} (L : List (Fin (2 ^ k + 1) × Fin (2 ^ k)))
    (hnd2 : (L.map Prod.snd).Nodup) : BPHPInj k where
  fn := listLookup L
  inj := by
    intro i₁ i₂ h h1 h2
    have hm1 := mem_of_listLookup_eq_some h1
    have hm2 := mem_of_listLookup_eq_some h2
    have haux : ∀ (M : List (Fin (2 ^ k + 1) × Fin (2 ^ k))), (M.map Prod.snd).Nodup →
        (i₁, h) ∈ M → (i₂, h) ∈ M → i₁ = i₂ := by
      intro M
      induction M with
      | nil => intro _ hm; simp at hm
      | cons p rest ih =>
        intro hnd hm1 hm2
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        rcases List.mem_cons.1 hm1 with rfl | hr1 <;> rcases List.mem_cons.1 hm2 with heq | hr2
        · exact (Prod.mk.inj heq).1.symm
        · exact absurd ⟨(i₂, h), hr2, rfl⟩ hnd.1
        · exact absurd ⟨(i₁, h), hr1, by simpa using congrArg Prod.snd heq⟩ hnd.1
        · exact ih hnd.2 hr1 hr2
    exact haux L hnd2 hm1 hm2

/-- Finset of all ordered partial injections of size `r` for `BPHP_{2^k}`. -/
private def allSeq (k : ℕ) : ℕ → Finset (List (Fin (2 ^ k + 1) × Fin (2 ^ k)))
  | 0 => {[]}
  | r + 1 => (allSeq k r).biUnion fun L =>
      ((Finset.univ \ seqPigeons L) ×ˢ (Finset.univ \ seqHoles L)).image fun p => p :: L

private theorem allSeq_spec (k : ℕ) :
    ∀ r, ∀ L ∈ allSeq k r,
      L.length = r ∧ (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup
  | 0, L, hL => by
    simp only [allSeq, Finset.mem_singleton] at hL; subst hL; simp
  | r + 1, L, hL => by
    simp only [allSeq, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_sdiff, Finset.mem_univ, true_and] at hL
    obtain ⟨L', hL', ⟨i, h⟩, ⟨hi, hh⟩, rfl⟩ := hL
    obtain ⟨hlen, hnd1, hnd2⟩ := allSeq_spec k r L' hL'
    refine ⟨by simp [hlen], ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨by simpa [seqPigeons] using hi, hnd1⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨by simpa [seqHoles] using hh, hnd2⟩

private theorem card_allSeq_succ (k r : ℕ) :
    (allSeq k (r + 1)).card = (allSeq k r).card * ((2 ^ k + 1 - r) * (2 ^ k - r)) := by
  have hdisj : Set.PairwiseDisjoint (allSeq k r : Set (List (Fin (2 ^ k + 1) × Fin (2 ^ k))))
      fun L => ((Finset.univ \ seqPigeons L) ×ˢ (Finset.univ \ seqHoles L)).image (· :: L) := by
    intro L₁ _ L₂ _ hne
    refine Finset.disjoint_left.2 fun M h1 h2 => ?_
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨_, -, heq⟩ := Finset.mem_image.1 h2
    exact hne (List.cons.inj heq).2.symm
  rw [allSeq, Finset.card_biUnion hdisj]
  have hterm : ∀ L ∈ allSeq k r,
      (((Finset.univ \ seqPigeons L) ×ˢ (Finset.univ \ seqHoles L)).image (· :: L)).card =
      (2 ^ k + 1 - r) * (2 ^ k - r) := by
    intro L hL
    obtain ⟨hlen, hnd1, hnd2⟩ := allSeq_spec k r L hL
    rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1), Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hc1 : (seqPigeons L).card = r := by
      rw [seqPigeons, List.toFinset_card_of_nodup hnd1, List.length_map, hlen]
    have hc2 : (seqHoles L).card = r := by
      rw [seqHoles, List.toFinset_card_of_nodup hnd2, List.length_map, hlen]
    rw [hc1, hc2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Sequences of length `r` whose induced partial assignment does NOT satisfy `C`. -/
private noncomputable def badSeq (k : ℕ) (C : Clause ℕ) (r : ℕ) :
    Finset (List (Fin (2 ^ k + 1) × Fin (2 ^ k))) := by
  classical
  exact (allSeq k r).filter fun L =>
    ∃ hnd2 : (L.map Prod.snd).Nodup, ¬ (injOfSeq L hnd2).toAssign.SatisfiesClause C

private theorem badSeq_bound {k : ℕ} (hk : 4 ≤ k) (C : Clause ℕ)
    (hwide : 2 ^ k / 4 ≤ (bphpPigeonsOf k C).card) :
    ∀ r ≤ 2 ^ k / 8,
      24 ^ r * (badSeq k C r).card ≤ 23 ^ r * (allSeq k r).card := by
  classical
  have hk1 : 1 ≤ k := by omega
  let n := 2 ^ k
  let s := n / 8
  let w := n / 4
  have h16 : 16 ≤ n := by change 2 ^ 4 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by decide) hk
  have hn8 : 8 * s = n := by
    have hpow : 2 ^ k = 8 * 2 ^ (k - 3) := by
      have hk3 : k = 3 + (k - 3) := by omega
      conv_lhs => rw [hk3, pow_add]
      rfl
    dsimp [s, n]; omega
  have hw2 : w = 2 * s := by dsimp [w, s]; omega
  intro r
  induction r with
  | zero =>
    intro _
    simp only [pow_zero, one_mul, badSeq, allSeq, Finset.card_singleton]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ r ih =>
    intro hrs
    have hih := ih (by omega)
    -- Every `M ∈ badSeq C (r + 1)` has the form `(i, h) :: L` with `L ∈ badSeq C r`
    have hsub : badSeq k C (r + 1) ⊆
        (badSeq k C r).biUnion fun L =>
          (((Finset.univ \ seqPigeons L) ×ˢ (Finset.univ \ seqHoles L)).filter fun p =>
            ∀ l ∈ C.lits, ¬ (l.1 = bphpVar k p.1 (⟨l.1 % k, Nat.mod_lt _ hk1⟩) ∧
              p.2.1.testBit (l.1 % k) = l.2)).image (· :: L) := by
      intro M hM
      rw [badSeq, Finset.mem_filter] at hM
      obtain ⟨hMall, hndM, hnsatM⟩ := hM
      simp only [allSeq, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and] at hMall
      obtain ⟨L, hLall, ⟨i, h⟩, ⟨hi, hh⟩, rfl⟩ := hMall
      obtain ⟨hlenL, hnd1L, hnd2L⟩ := allSeq_spec k r L hLall
      have hext : (injOfSeq ((i, h) :: L) hndM).Extends (injOfSeq L hnd2L) := by
        intro x hx hLx
        change listLookup L x = some hx at hLx
        change listLookup ((i, h) :: L) x = some hx
        simp only [listLookup]
        have hne : x ≠ i := fun heq => by
          subst heq
          have hm := mem_of_listLookup_eq_some hLx
          exact hi (by
            simp only [seqPigeons, List.mem_toFinset, List.mem_map]
            exact ⟨(x, hx), hm, rfl⟩)
        simpa [hne] using hLx
      have hLbad : L ∈ badSeq k C r := by
        rw [badSeq, Finset.mem_filter]
        refine ⟨hLall, hnd2L, fun hsatL => hnsatM ?_⟩
        exact BPHPInj.satisfiesClause_mono hext hsatL
      refine Finset.mem_biUnion.2 ⟨L, hLbad, Finset.mem_image.2 ⟨(i, h), ?_, rfl⟩⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hh⟩⟩,
        fun l hl ⟨hvar, htb⟩ => hnsatM ?_⟩
      refine PartialAssign.satisfiesClause_iff.2 ⟨l, hl, ?_⟩
      rw [PartialAssign.satisfiesLit_iff, hvar, BPHPInj.toAssign_bphpVar]
      have hlook : (injOfSeq ((i, h) :: L) hndM).fn i = some h := by simp [injOfSeq, listLookup]
      rw [hlook]
      simp [htb]
    -- Count how many `(i, h)` survive for each `L ∈ badSeq C r`
    have hstepCard : ∀ L ∈ badSeq k C r,
        ((((Finset.univ \ seqPigeons L) ×ˢ (Finset.univ \ seqHoles L)).filter fun p =>
          ∀ l ∈ C.lits, ¬ (l.1 = bphpVar k p.1 (⟨l.1 % k, Nat.mod_lt _ hk1⟩) ∧
            p.2.1.testBit (l.1 % k) = l.2)).image (· :: L)).card ≤
        (n + 1 - r) * (n - r) - (w - r) * (n / 2 - r) := by
      intro L hL
      have hLall := (Finset.mem_filter.1 hL).1
      obtain ⟨hlenL, hnd1L, hnd2L⟩ := allSeq_spec k r L hLall
      have hc1 : (seqPigeons L).card = r := by
        rw [seqPigeons, List.toFinset_card_of_nodup hnd1L, List.length_map, hlenL]
      have hc2 : (seqHoles L).card = r := by
        rw [seqHoles, List.toFinset_card_of_nodup hnd2L, List.length_map, hlenL]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)]
      set U := (Finset.univ \ seqPigeons L) ×ˢ (Finset.univ \ seqHoles L)
      set Pgood := U.filter fun p =>
        ∃ l ∈ C.lits, l.1 = bphpVar k p.1 (⟨l.1 % k, Nat.mod_lt _ hk1⟩) ∧
          p.2.1.testBit (l.1 % k) = l.2
      have hUcard : U.card = (n + 1 - r) * (n - r) := by
        simp only [U, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hc1, hc2, n]
      have hcomp : (U.filter fun p => ∀ l ∈ C.lits,
          ¬ (l.1 = bphpVar k p.1 (⟨l.1 % k, Nat.mod_lt _ hk1⟩) ∧
            p.2.1.testBit (l.1 % k) = l.2)).card + Pgood.card = U.card := by
        have hdisj : Disjoint (U.filter fun p => ∀ l ∈ C.lits,
            ¬ (l.1 = bphpVar k p.1 (⟨l.1 % k, Nat.mod_lt _ hk1⟩) ∧
              p.2.1.testBit (l.1 % k) = l.2)) Pgood := by
          refine Finset.disjoint_left.2 fun p h1 h2 => ?_
          obtain ⟨-, hall⟩ := Finset.mem_filter.1 h1
          obtain ⟨-, l, hl, hgood⟩ := Finset.mem_filter.1 h2
          exact hall l hl hgood
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext p
        simp only [Pgood, Finset.mem_union, Finset.mem_filter]
        by_cases hp : p ∈ U
        · simp only [hp, true_and, iff_true]; by_cases h : ∃ l ∈ C.lits,
            l.1 = bphpVar k p.1 (⟨l.1 % k, Nat.mod_lt _ hk1⟩) ∧ p.2.1.testBit (l.1 % k) = l.2
          · exact Or.inr h
          · exact Or.inl fun l hl hbad => h ⟨l, hl, hbad⟩
        · simp [hp]
      -- Lower-bound `Pgood.card ≥ (w - r) * (n / 2 - r)`
      have hPgood : (w - r) * (n / 2 - r) ≤ Pgood.card := by
        set AvailP := bphpPigeonsOf k C \ seqPigeons L
        have hAvailP : w - r ≤ AvailP.card := by
          have := Finset.le_card_sdiff (seqPigeons L) (bphpPigeonsOf k C)
          dsimp [AvailP]; omega
        have hrow : ∀ i ∈ AvailP, n / 2 - r ≤ (Pgood.filter fun p => p.1 = i).card := by
          intro i hi
          have hiP := (Finset.mem_sdiff.1 hi).1
          have hiNot := (Finset.mem_sdiff.1 hi).2
          simp only [bphpPigeonsOf, Finset.mem_filter, Finset.mem_univ, true_and,
            Clause.mem_vars] at hiP
          obtain ⟨ℓ, b, hlb⟩ := hiP
          set AvailH := holesWithBit k ℓ b \ seqHoles L
          have hAvailH : n / 2 - r ≤ AvailH.card := by
            have hcardH := card_holesWithBit k ℓ b
            have hsd := Finset.le_card_sdiff (seqHoles L) (holesWithBit k ℓ b)
            dsimp [AvailH, n] at *; omega
          refine hAvailH.trans (Finset.card_le_card_of_injOn (fun h => (i, h)) (fun h hh => ?_)
            (fun _ _ _ _ heq => (Prod.mk.inj heq).2))
          obtain ⟨hhBit, hhNot⟩ := Finset.mem_sdiff.1 hh
          have htb : h.1.testBit ℓ.1 = b := (Finset.mem_filter.1 hhBit).2
          have hmod : bphpVar k i ℓ % k = ℓ.1 := bphpVar_mod i ℓ
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiNot⟩,
             Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hhNot⟩⟩,
            (bphpVar k i ℓ, b), hlb, ?_, ?_⟩, rfl⟩
          · have hfin : (⟨bphpVar k i ℓ % k, Nat.mod_lt _ hk1⟩ : Fin k) = ℓ := Fin.ext hmod
            rw [hfin]
          · simpa [hmod] using htb
        calc (w - r) * (n / 2 - r) ≤ AvailP.card * (n / 2 - r) := Nat.mul_le_mul_right _ hAvailP
          _ = ∑ _i ∈ AvailP, (n / 2 - r) := by simp
          _ ≤ ∑ i ∈ AvailP, (Pgood.filter fun p => p.1 = i).card := Finset.sum_le_sum hrow
          _ = (AvailP.biUnion fun i => Pgood.filter fun p => p.1 = i).card := by
            refine (Finset.card_biUnion fun i₁ _ i₂ _ hne =>
              Finset.disjoint_left.2 fun p h1 h2 => ?_).symm
            exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
          _ ≤ Pgood.card := Finset.card_le_card fun p hp => by
            obtain ⟨_, -, hp⟩ := Finset.mem_biUnion.1 hp
            exact (Finset.mem_filter.1 hp).1
      omega
    have hbad_le : (badSeq k C (r + 1)).card ≤
        (badSeq k C r).card * ((n + 1 - r) * (n - r) - (w - r) * (n / 2 - r)) := by
      calc (badSeq k C (r + 1)).card
          ≤ ((badSeq k C r).biUnion fun L =>
              (((Finset.univ \ seqPigeons L) ×ˢ (Finset.univ \ seqHoles L)).filter fun p =>
                ∀ l ∈ C.lits, ¬ (l.1 = bphpVar k p.1 (⟨l.1 % k, Nat.mod_lt _ hk1⟩) ∧
                  p.2.1.testBit (l.1 % k) = l.2)).image (· :: L)).card := Finset.card_le_card hsub
        _ ≤ ∑ L ∈ badSeq k C r,
              ((((Finset.univ \ seqPigeons L) ×ˢ (Finset.univ \ seqHoles L)).filter fun p =>
                ∀ l ∈ C.lits, ¬ (l.1 = bphpVar k p.1 (⟨l.1 % k, Nat.mod_lt _ hk1⟩) ∧
                  p.2.1.testBit (l.1 % k) = l.2)).image (· :: L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _L ∈ badSeq k C r, ((n + 1 - r) * (n - r) - (w - r) * (n / 2 - r)) :=
              Finset.sum_le_sum hstepCard
        _ = (badSeq k C r).card * ((n + 1 - r) * (n - r) - (w - r) * (n / 2 - r)) := by simp
    -- Key bound: 24 * ((n + 1 - r) * (n - r) - (w - r) * (n / 2 - r)) ≤ 23 * (n + 1 - r) * (n - r)
    have harith : 24 * ((n + 1 - r) * (n - r) - (w - r) * (n / 2 - r)) ≤
        23 * ((n + 1 - r) * (n - r)) := by
      have hs2 : 2 ≤ s := by dsimp [s]; omega
      have hrle : r + 1 ≤ s := hrs
      have h1 : s + 1 ≤ w - r := by omega
      have h2 : 3 * s + 1 ≤ n / 2 - r := by omega
      have h3 : n + 1 - r ≤ 8 * s + 1 := by omega
      have h4 : n - r ≤ 8 * s := by omega
      have hprod_lo : (s + 1) * (3 * s + 1) ≤ (w - r) * (n / 2 - r) := Nat.mul_le_mul h1 h2
      have hprod_hi : (n + 1 - r) * (n - r) ≤ (8 * s + 1) * (8 * s) := Nat.mul_le_mul h3 h4
      have hsub_le : (w - r) * (n / 2 - r) ≤ (n + 1 - r) * (n - r) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h24 : (n + 1 - r) * (n - r) ≤ 24 * ((w - r) * (n / 2 - r)) := by nlinarith
      set A := (n + 1 - r) * (n - r)
      set B := (w - r) * (n / 2 - r)
      set D := A - B
      have hDA : D + B = A := by omega
      nlinarith
    rw [card_allSeq_succ]
    calc 24 ^ (r + 1) * (badSeq k C (r + 1)).card
        = 24 ^ r * (24 * (badSeq k C (r + 1)).card) := by rw [pow_succ]; ring
      _ ≤ 24 ^ r * (24 * ((badSeq k C r).card *
            ((n + 1 - r) * (n - r) - (w - r) * (n / 2 - r)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 24 hbad_le)
      _ = (24 ^ r * (badSeq k C r).card) *
            (24 * ((n + 1 - r) * (n - r) - (w - r) * (n / 2 - r))) := by ring
      _ ≤ (23 ^ r * (allSeq k r).card) * (23 * ((n + 1 - r) * (n - r))) :=
          Nat.mul_le_mul hih harith
      _ = 23 ^ (r + 1) * ((allSeq k r).card * ((2 ^ k + 1 - r) * (2 ^ k - r))) := by
          rw [pow_succ]; dsimp [n]; ring

/-! ### Invariant Preservation Along `RAT⁻` Derivations -/

private theorem no_ext_falsifies_ratDeriv {k : ℕ} (hk : 4 ≤ k)
    {Δ : CNF ℕ} {N : ℕ} (hderiv : RedDerivNoNewVars .rat (BPHP k) Δ N)
    (ρ : BPHPInj k) (hρsize : ρ.dom.card = 2 ^ k / 8)
    (hρwide : ∀ C ∈ Δ, 2 ^ k / 4 ≤ (bphpPigeonsOf k C).card →
      ρ.toAssign.SatisfiesClause C) :
    ∀ C ∈ Δ, ∀ α : BPHPInj k, α.Extends ρ → ¬ α.FalsifiesClause C := by
  have hk1 : 1 ≤ k := by omega
  let n := 2 ^ k
  have h16 : 16 ≤ n := by change 2 ^ 4 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by decide) hk
  have h3s : 2 ^ k / 8 + 2 ^ k / 4 < 2 ^ k / 2 := by
    have : 2 ^ k = 8 * (2 ^ k / 8) := by
      have hk3 : k = 3 + (k - 3) := by omega
      have hpow : 2 ^ k = 8 * 2 ^ (k - 3) := by
        conv_lhs => rw [hk3, pow_add]
        rfl
      omega
    omega
  induction hderiv with
  | refl =>
    intro C hC α _
    obtain ⟨i, j, h, hij, rfl⟩ := mem_BPHP.1 hC
    exact α.not_falsifiesClause_bphpClause hk1 i j h hij
  | @step Θ m C hprev hstep hCvars ih =>
    have hih := ih (fun D hD hw => hρwide D (Finset.mem_insert_of_mem hD) hw)
    intro D hD
    rcases Finset.mem_insert.1 hD with hDC | hDΘ
    · rw [hDC]
      intro α hαext hαfal
      by_cases hwide : 2 ^ k / 4 ≤ (bphpPigeonsOf k C).card
      · have hsatρ := hρwide C (Finset.mem_insert_self C Θ) hwide
        exact α.not_falsifiesClause_of_satisfies (BPHPInj.satisfiesClause_mono hαext hsatρ) hαfal
      · -- `C` is narrow: restrict `α` to `α₀` on `ρ.dom ∪ bphpPigeonsOf k C`
        set S := ρ.dom ∪ bphpPigeonsOf k C
        let α₀ := α.restrictDom S
        have hα₀_ext_ρ : α₀.Extends ρ := by
          intro i h hi
          have hiS : i ∈ S := Finset.mem_union_left _ (BPHPInj.mem_dom.2 ⟨h, hi⟩)
          simp only [α₀, BPHPInj.restrictDom, ite_eq_left hiS]
          exact hαext i h hi
        have hα₀_dom : α₀.dom.card < 2 ^ k / 8 + 2 ^ k / 4 := by
          have hsub : α₀.dom ⊆ S := by
            rw [BPHPInj.dom_restrictDom]; exact Finset.inter_subset_right
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
        have hα₀_fal : α₀.FalsifiesClause C := by
          intro l hl
          have hvl : l.1 ∈ (BPHP k).vars := hCvars (Clause.mem_vars.2 ⟨l.2, hl⟩)
          rw [vars_BPHP] at hvl
          obtain ⟨⟨i, ℓ⟩, -, hveq⟩ := Finset.mem_image.1 hvl
          have hiS : i ∈ S := Finset.mem_union_right _ (Finset.mem_filter.2
            ⟨Finset.mem_univ _, ℓ, hveq ▸ Clause.mem_vars.2 ⟨l.2, hl⟩⟩)
          have hfl := hαfal l hl
          rw [PartialAssign.falsifiesLit_iff] at hfl ⊢
          rw [← hveq, BPHPInj.toAssign_bphpVar] at hfl ⊢
          simpa [α₀, BPHPInj.restrictDom, ite_eq_left hiS] using hfl
        -- Case split on `RedStep .rat Θ C`
        rcases redStep_iff.1 hstep with hres | hrat
        · rcases resStep_iff.1 hres with ⟨D₁, hD1, D₂, hD2, v, hR⟩ | ⟨D₁, hD1, hw⟩
          · -- Resolution step on pivot `v`
            obtain ⟨hp1, hnp2, hClits⟩ := isResolvent_iff.1 hR
            have hvBPHP : v ∈ (BPHP k).vars := by
              have hvΘ : v ∈ Θ.vars := CNF.mem_vars.2 ⟨D₁, hD1, Clause.mem_vars.2 ⟨true, hp1⟩⟩
              exact hprev.vars_eq ▸ hvΘ
            rw [vars_BPHP] at hvBPHP
            obtain ⟨⟨i, ℓ⟩, -, rfl⟩ := Finset.mem_image.1 hvBPHP
            -- Ensure `i` is assigned by extending `α₀` if needed
            have hex_α1 : ∃ α₁ : BPHPInj k, α₁.Extends α₀ ∧ (α₁.fn i).isSome := by
              cases hfi : α₀.fn i with
              | some h => exact ⟨α₀, α₀.extends_refl, by simp [hfi]⟩
              | none =>
                have hran_lt : α₀.ran.card < (Finset.univ : Finset (Fin (2 ^ k))).card := by
                  rw [BPHPInj.card_ran_eq_card_dom, Finset.card_univ, Fintype.card_fin]; omega
                obtain ⟨h, -, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hran_lt
                exact ⟨α₀.extendOne i h hh, α₀.extendOne_extends i h hfi hh,
                  by simp [BPHPInj.extendOne]⟩
            obtain ⟨α₁, hα1_ext, hi_some⟩ := hex_α1
            obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 hi_some
            have hα1_fal : α₁.FalsifiesClause C := BPHPInj.falsifiesClause_mono hα1_ext hα₀_fal
            cases hb : h.1.testBit ℓ.1
            · -- `(bphpVar k i ℓ, true)` is falsified by `α₁`, so `α₁` falsifies `D₁`!
              refine hih D₁ hD1 α₁ (BPHPInj.extends_trans hα1_ext hα₀_ext_ρ) fun l hl => ?_
              by_cases hlv : l = (bphpVar k i ℓ, true)
              · subst hlv
                rw [PartialAssign.falsifiesLit_iff, BPHPInj.toAssign_bphpVar, hh]
                simp [hb]
              · exact hα1_fal l (hClits ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩))
            · -- `(bphpVar k i ℓ, false)` is falsified by `α₁`, so `α₁` falsifies `D₂`!
              refine hih D₂ hD2 α₁ (BPHPInj.extends_trans hα1_ext hα₀_ext_ρ) fun l hl => ?_
              by_cases hlv : l = (bphpVar k i ℓ, false)
              · subst hlv
                rw [PartialAssign.falsifiesLit_iff, BPHPInj.toAssign_bphpVar, hh]
                simp [hb]
              · exact hα1_fal l (hClits ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hl⟩))
          · -- Weakening step
            exact hih D₁ hD1 α₀ hα₀_ext_ρ fun l hl => hα₀_fal l (isWeakening_iff.1 hw hl)
        · -- RAT step `IsRAT Θ C`!
          obtain ⟨p, hratFor0⟩ := isRAT_iff.1 (isRed_rat_iff.1 hrat)
          obtain ⟨hpC, hratFor⟩ := isRATFor_iff.1 hratFor0
          have hpvar : p.1 ∈ (BPHP k).vars := hCvars (Clause.mem_vars.2 ⟨p.2, hpC⟩)
          rw [vars_BPHP] at hpvar
          obtain ⟨⟨i, ℓ⟩, -, hpveq⟩ := Finset.mem_image.1 hpvar
          have hp_eq : p = (bphpVar k i ℓ, p.2) := Prod.ext hpveq.symm rfl
          have hflp := hα₀_fal p hpC
          rw [hp_eq, PartialAssign.falsifiesLit_iff, BPHPInj.toAssign_bphpVar] at hflp
          cases hfi : α₀.fn i with
          | none => simp [hfi] at hflp
          | some h₀ =>
            simp only [hfi, Option.map_some, Option.some.injEq] at hflp
            let h' := flipBit h₀ ℓ
            have hh'ne : h' ≠ h₀ := flipBit_ne_self h₀ ℓ
            have htb_self : h'.1.testBit ℓ.1 = p.2 := by
              rw [testBit_flipBit_self, hflp, Bool.not_not]
            -- Build partial injection `β` extending `α₀` with `β.fn j = some h'` for some `j ≠ i`
            -- and `β.dom.card ≤ 2 ^ k / 8 + 2 ^ k / 4`
            have hex_β : ∃ (β : BPHPInj k) (j : Fin (2 ^ k + 1)),
                β.Extends α₀ ∧ j ≠ i ∧ β.fn j = some h' ∧
                β.dom.card ≤ 2 ^ k / 8 + 2 ^ k / 4 := by
              by_cases hh'ran : h' ∈ α₀.ran
              · obtain ⟨j, hj⟩ := BPHPInj.mem_ran.1 hh'ran
                have hji : j ≠ i := by
                  rintro rfl; rw [hfi] at hj; exact hh'ne (Option.some.inj hj).symm
                exact ⟨α₀, j, α₀.extends_refl, hji, hj, Nat.le_of_lt hα₀_dom⟩
              · have hdom_lt : α₀.dom.card < (Finset.univ : Finset (Fin (2 ^ k + 1))).card := by
                  rw [Finset.card_univ, Fintype.card_fin]; omega
                obtain ⟨j, -, hjdom⟩ := Finset.exists_mem_notMem_of_card_lt_card hdom_lt
                have hjnone : α₀.fn j = none := by
                  cases hfj : α₀.fn j with
                  | none => rfl
                  | some x => exact absurd (BPHPInj.mem_dom.2 ⟨x, hfj⟩) hjdom
                have hji : j ≠ i := by
                  rintro rfl; rw [hfi] at hjnone; cases hjnone
                refine ⟨α₀.extendOne j h' hh'ran, j, α₀.extendOne_extends j h' hjnone hh'ran,
                  hji, by simp [BPHPInj.extendOne], ?_⟩
                rw [BPHPInj.card_dom_extendOne α₀ j h' hjnone hh'ran]; omega
            obtain ⟨β, j, hβ_ext, hji, hβj, hβ_card⟩ := hex_β
            have hβi : β.fn i = some h₀ := hβ_ext i h₀ hfi
            have hDmem : bphpClause k i j h' hji.symm ∈ Θ :=
              hprev.subset (bphpClause_mem_BPHP k i j h' hji.symm)
            have hnpD : litNeg p ∈ (bphpClause k i j h' hji.symm).lits := by
              rw [hp_eq, litNeg_mk, lits_bphpClause]
              refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨ℓ, Finset.mem_univ _, ?_⟩)
              simp [bphpLit_eq, htb_self]
            have hup : UPDerivesLitSet Θ
                (C.lits.erase p ∪ (bphpClause k i j h' hji.symm).lits.erase (litNeg p)) :=
              hratFor _ hDmem hnpD
            -- Every literal of `L` is falsified by `β.toAssign`!
            set L := C.lits.erase p ∪ (bphpClause k i j h' hji.symm).lits.erase (litNeg p)
            have hβ_falL : ∀ l ∈ L, β.toAssign.FalsifiesLit l := by
              intro l hl
              rcases Finset.mem_union.1 hl with hlC | hlD
              · exact BPHPInj.falsifiesClause_mono hβ_ext hα₀_fal l (Finset.mem_of_mem_erase hlC)
              · obtain ⟨hlne, hlD⟩ := Finset.mem_erase.1 hlD
                rw [lits_bphpClause, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hlD
                rcases hlD with ⟨ℓ', -, rfl⟩ | ⟨ℓ', -, rfl⟩
                · have hℓne : ℓ' ≠ ℓ := by
                    rintro rfl
                    exact hlne (by rw [bphpLit_eq, htb_self, hp_eq, litNeg_mk])
                  rw [PartialAssign.falsifiesLit_iff, bphpLit_eq, BPHPInj.toAssign_bphpVar, hβi]
                  simp only [Option.map_some, Option.some.injEq, Bool.not_not]
                  exact (testBit_flipBit_ne h₀ hℓne).symm
                · rw [PartialAssign.falsifiesLit_iff, bphpLit_eq, BPHPInj.toAssign_bphpVar, hβj]
                  simp
            have hnsatL : ¬ β.toAssign.SatisfiesLitSet L := by
              rintro hsatL
              obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesLitSet_iff.1 hsatL
              have hfl := hβ_falL l hl
              rw [PartialAssign.satisfiesLit_iff] at hsatl
              rw [PartialAssign.falsifiesLit_iff, hsatl] at hfl
              have hbeq := Option.some.inj hfl
              cases hb : l.2 <;> simp [hb] at hbeq
            have hresL : LitSet.restrict β.toAssign L = ∅ := by
              ext l
              simp only [LitSet.mem_restrict, Finset.notMem_empty, iff_false, not_and, not_not]
              exact hβ_falL l
            -- Apply Lemma 17 (`upDerivesLitSet_restrict`)!
            have hupRes := upDerivesLitSet_restrict hnsatL hup
            rw [hresL] at hupRes
            have hupEmpty : UPDerivesEmpty (CNF.restrict β.toAssign Θ) := by
              simpa [upDerivesLitSet_iff, addNegLitSet_eq] using hupRes
            -- By `exists_card_le_one_of_upDerivesEmpty`, some `E ∈ Θ` restricts to `≤ 1` literal!
            obtain ⟨E', hE'mem, hE'card⟩ := exists_card_le_one_of_upDerivesEmpty hupEmpty
            obtain ⟨E, hEΘ, hnsatE, rfl⟩ := CNF.mem_restrict.1 hE'mem
            rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hE'card with h0 | h1
            · -- `E.restrict β.toAssign = ∅`: `β` already falsifies `E ∈ Θ`!
              have hEmpty := Finset.card_eq_zero.1 h0
              refine hih E hEΘ β (BPHPInj.extends_trans hβ_ext hα₀_ext_ρ) fun l hl => ?_
              by_contra hnf
              have : l ∈ (E.restrict β.toAssign).lits := Clause.mem_restrict.2 ⟨hl, hnf⟩
              rw [hEmpty] at this
              exact Finset.notMem_empty _ this
            · -- `(E.restrict β.toAssign).lits = {q}`: extend `β` on `q`'s pigeon to falsify `q`!
              obtain ⟨q, hqEq⟩ := Finset.card_eq_one.1 h1
              have hqRes : q ∈ (E.restrict β.toAssign).lits := by rw [hqEq]; simp
              obtain ⟨hqE, hqnf⟩ := Clause.mem_restrict.1 hqRes
              have hqvar : q.1 ∈ (BPHP k).vars := by
                have := CNF.mem_vars.2 ⟨E, hEΘ, Clause.mem_vars.2 ⟨q.2, hqE⟩⟩
                exact hprev.vars_eq ▸ this
              rw [vars_BPHP] at hqvar
              obtain ⟨⟨i', ℓ'⟩, -, hqveq⟩ := Finset.mem_image.1 hqvar
              have hβi'_none : β.fn i' = none := by
                cases hfi' : β.fn i' with
                | none => rfl
                | some h'' =>
                  exfalso
                  cases htb : h''.1.testBit ℓ'.1 == q.2
                  · apply hqnf
                    rw [PartialAssign.falsifiesLit_iff, ← hqveq, BPHPInj.toAssign_bphpVar, hfi']
                    simp only [beq_eq_false_iff_ne] at htb
                    cases h1' : h''.1.testBit ℓ'.1 <;> cases h2' : q.2 <;>
                      simp [h1', h2'] at htb ⊢
                  · apply hnsatE
                    refine PartialAssign.satisfiesClause_iff.2 ⟨q, hqE, ?_⟩
                    rw [PartialAssign.satisfiesLit_iff, ← hqveq, BPHPInj.toAssign_bphpVar, hfi']
                    simp only [beq_iff_eq] at htb
                    simp [htb]
              -- Since `β.ran.card ≤ 3s < 4s = (holesWithBit k ℓ' (!q.2)).card`, pick free `h''`!
              have hcard_avail : β.ran.card < (holesWithBit k ℓ' (!q.2)).card := by
                have hcb := card_holesWithBit k ℓ' (!q.2)
                rw [BPHPInj.card_ran_eq_card_dom]; omega
              obtain ⟨h'', hh''bit, hh''free⟩ :=
                Finset.exists_mem_notMem_of_card_lt_card hcard_avail
              have hh''tb : h''.1.testBit ℓ'.1 = !q.2 := (Finset.mem_filter.1 hh''bit).2
              let γ := β.extendOne i' h'' hh''free
              have hγ_ext : γ.Extends β := β.extendOne_extends i' h'' hβi'_none hh''free
              refine hih E hEΘ γ
                (BPHPInj.extends_trans (BPHPInj.extends_trans hγ_ext hβ_ext) hα₀_ext_ρ)
                fun l hl => ?_
              by_cases hlq : l = q
              · subst hlq
                rw [PartialAssign.falsifiesLit_iff, ← hqveq, BPHPInj.toAssign_bphpVar]
                simp [γ, BPHPInj.extendOne, hh''tb]
              · have hflβ : β.toAssign.FalsifiesLit l := by
                  by_contra hnf
                  have hlres : l ∈ (E.restrict β.toAssign).lits :=
                    Clause.mem_restrict.2 ⟨hl, hnf⟩
                  rw [hqEq, Finset.mem_singleton] at hlres
                  exact hlq hlres
                exact PartialAssign.falsifiesLit_iff.2
                  (PartialAssign.extends_iff.1 (BPHPInj.toAssign_extends hγ_ext) l.1 (!l.2)
                    (PartialAssign.falsifiesLit_iff.1 hflβ))
    · exact hih D hDΘ

/-! ### Buss–Thapen Theorem 5.4: `RAT⁻` Lower Bound on `BPHP_{2^k}` -/

/-- **Buss–Thapen [2019, Theorem 5.4]**: For every `k : ℕ`, every `RAT⁻` proof of `BPHP_{2^k}`
has size at least `2 ^ (2 ^ k / 136)`. -/
theorem bussThapen_sizeRATMinus_BPHP (k : ℕ) :
    (2 ^ (2 ^ k / 136) : ENat) ≤ sizeRATMinus (BPHP k) := by
  classical
  refine le_sizeRedMinus_of_forall fun N hN => ?_
  suffices hnat : 2 ^ (2 ^ k / 136) ≤ N by exact_mod_cast hnat
  rcases lt_or_ge k 4 with hk4 | hk4
  · have hlt : 2 ^ k < 136 := by
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    obtain ⟨_, hderiv, _⟩ := redProofNoNewVars_iff.1 hN
    exact hderiv.pos
  · obtain ⟨Δ, hderiv, hempty⟩ := redProofNoNewVars_iff.1 hN
    set s := 2 ^ k / 8
    set w := 2 ^ k / 4
    have hpow24 : 24 ^ s ≤ N * 23 ^ s := by
      by_contra hlt
      push Not at hlt
      -- Wide clauses in `Δ` have cardinality `< N` (since no axiom of `BPHP k` is wide!)
      set W := Δ.filter fun C => w ≤ (bphpPigeonsOf k C).card
      have hW_card : W.card < N := by
        have hstep : ∀ {Θ : CNF ℕ} {M : ℕ}, RedDerivNoNewVars .rat (BPHP k) Θ M →
            (Θ.filter fun C => w ≤ (bphpPigeonsOf k C).card).card < M := by
          intro Θ M hd
          induction hd with
          | refl =>
            have h0 : (BPHP k).filter (fun C => w ≤ (bphpPigeonsOf k C).card) = ∅ := by
              ext C
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
              intro hC
              obtain ⟨i, j, h, hij, rfl⟩ := mem_BPHP.1 hC
              have hle := card_bphpPigeonsOf_bphpClause i j h hij
              have h16 : 16 ≤ 2 ^ k := by
                change 2 ^ 4 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by decide) hk4
              dsimp [w]; omega
            simp [h0]
          | @step Θ m C _ _ _ ih =>
            rw [Finset.filter_insert]
            split_ifs
            · have := Finset.card_insert_le C
                (Θ.filter fun C => w ≤ (bphpPigeonsOf k C).card)
              omega
            · omega
        exact hstep hderiv
      have hall_pos : 0 < (allSeq k s).card := by
        have hpos : ∀ r ≤ s, 0 < (allSeq k r).card := by
          intro r
          induction r with
          | zero => intro _; simp [allSeq]
          | succ r ih =>
            intro hr
            rw [card_allSeq_succ]
            have h1 := ih (by omega)
            have h2 : 0 < 2 ^ k + 1 - r := by dsimp [s] at hr; omega
            have h3 : 0 < 2 ^ k - r := by dsimp [s] at hr; omega
            exact Nat.mul_pos h1 (Nat.mul_pos h2 h3)
        exact hpos s le_rfl
      have hunion_lt : (W.biUnion fun C => badSeq k C s).card < (allSeq k s).card := by
        have h1 : 24 ^ s * (W.biUnion fun C => badSeq k C s).card ≤
            W.card * (23 ^ s * (allSeq k s).card) := by
          calc 24 ^ s * (W.biUnion fun C => badSeq k C s).card
              ≤ 24 ^ s * ∑ C ∈ W, (badSeq k C s).card :=
                Nat.mul_le_mul_left _ Finset.card_biUnion_le
            _ = ∑ C ∈ W, 24 ^ s * (badSeq k C s).card := Finset.mul_sum _ _ _
            _ ≤ ∑ _C ∈ W, 23 ^ s * (allSeq k s).card :=
                Finset.sum_le_sum fun C hC =>
                  badSeq_bound hk4 C (Finset.mem_filter.1 hC).2 s le_rfl
            _ = W.card * (23 ^ s * (allSeq k s).card) := by simp
        have h2 : W.card * (23 ^ s * (allSeq k s).card) < 24 ^ s * (allSeq k s).card := by
          have hW23 : W.card * 23 ^ s < 24 ^ s := by
            have : W.card * 23 ^ s ≤ N * 23 ^ s := Nat.mul_le_mul_right _ (Nat.le_of_lt hW_card)
            omega
          calc W.card * (23 ^ s * (allSeq k s).card)
              = (W.card * 23 ^ s) * (allSeq k s).card := by ring
            _ < 24 ^ s * (allSeq k s).card := Nat.mul_lt_mul_of_pos_right hW23 hall_pos
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
      obtain ⟨L, hLall, hLnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
      obtain ⟨hlenL, hnd1L, hnd2L⟩ := allSeq_spec k s L hLall
      let ρ := injOfSeq L hnd2L
      have hρdom : ρ.dom.card = s := by
        have hdomEq : ρ.dom = seqPigeons L := by
          ext i
          simp only [BPHPInj.mem_dom, ρ, injOfSeq, seqPigeons, List.mem_toFinset, List.mem_map,
            Prod.exists]
          constructor
          · rintro ⟨h, hh⟩; exact ⟨i, h, mem_of_listLookup_eq_some hh, rfl⟩
          · rintro ⟨_, h, hm, rfl⟩; exact ⟨h, listLookup_eq_some_of_mem hnd1L hm⟩
        rw [hdomEq, seqPigeons, List.toFinset_card_of_nodup hnd1L, List.length_map, hlenL]
      have hρwide : ∀ C ∈ Δ, w ≤ (bphpPigeonsOf k C).card → ρ.toAssign.SatisfiesClause C := by
        intro C hC hw
        by_contra hnsat
        exact hLnot (Finset.mem_biUnion.2 ⟨C, Finset.mem_filter.2 ⟨hC, hw⟩,
          Finset.mem_filter.2 ⟨hLall, hnd2L, hnsat⟩⟩)
      exact no_ext_falsifies_ratDeriv hk4 hderiv ρ hρdom hρwide Clause.empty hempty ρ
        ρ.extends_refl ρ.falsifiesClause_empty
    -- Convert `24 ^ s ≤ N * 23 ^ s` to `2 ^ (2 ^ k / 136) ≤ N` using `2 * 23 ^ 17 ≤ 24 ^ 17`
    set q := 2 ^ k / 136
    have h17q : 17 * q ≤ s := by dsimp [q, s]; omega
    obtain ⟨r, hr⟩ : ∃ r, s = 17 * q + r := ⟨s - 17 * q, by omega⟩
    have h2 : 2 * 23 ^ 17 ≤ 24 ^ 17 := by decide
    have h2q : 2 ^ q * (23 ^ 17) ^ q ≤ (24 ^ 17) ^ q := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h2 q
    have hle : 2 ^ q * 23 ^ s ≤ 24 ^ s := by
      calc 2 ^ q * 23 ^ s = 2 ^ q * (23 ^ 17) ^ q * 23 ^ r := by
            rw [hr, pow_add, pow_mul, mul_assoc]
        _ ≤ (24 ^ 17) ^ q * 24 ^ r := Nat.mul_le_mul h2q (Nat.pow_le_pow_left (by decide) r)
        _ = 24 ^ s := by rw [hr, pow_add, pow_mul]
    have hpos : 0 < 23 ^ s := Nat.pow_pos (by decide)
    exact Nat.le_of_mul_le_mul_right (hle.trans hpow24) hpos

end Papers.lipics_itcs_2023_101
