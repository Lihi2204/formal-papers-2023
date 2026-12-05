module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.RelaxPot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Box Overlap and Discrete Witness Checker (`arXiv:2305.01015`)

This module implements the pure-integer 1D affine feasibility test, exact affine box overlap
testing over `α ∈ [0, 1]`, and the polynomial-time discrete schedule witness checker
`checkDiscreteWitness` used in `Papers.arxiv_2305_01015.NPVerifier`.

## Main definitions

- `linearPosSystemFeasible`: pure-integer polynomial-time test for `∃ α ∈ [0, 1], ∀ c, a + b α > 0`.
- `AffineBox`, `affineBoxesOverlap`, `rawEntities`, `affineEntityBox`: exact affine box
  representation of every moving original and expansion entity during a single discrete step.
- `stepBasePositions`, `checkDiscreteWitness`: polynomial-time verifier checking that an ordering
  `π : List ℕ` of active couplings is cycle-free and collision-free.

## Main results

- `linearPosSystemFeasible_iff`, `affineBoxesOverlap_iff`: exact real-valued characterizations.
- `computableInPolyTime_checkDiscreteWitness`: polynomial-time computability of the witness
  checker under `encPair encGridInstance (encList encNat)`.
-/

namespace Papers.arxiv_2305_01015

public section

open Turing.MultiTapeTM


private theorem polyPair {α β₁ β₂ : Type} {encIn : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {f : α → β₁} {g : α → β₂}
    (hf : ComputableInPolyTime f encIn enc₁) (hg : ComputableInPolyTime g encIn enc₂) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair enc₁ enc₂) :=
  ComputableInPolyTime.pair hf hg

/-! ### Pure-integer 1D affine strict-inequality feasibility over `[0, 1]` -/

/-- Test whether a finite system `cs : List (ℤ × ℤ)` of strict affine inequalities
`(a : ℝ) + (b : ℝ) * α > 0` has a solution `α ∈ [0, 1]`, using pure integer arithmetic. -/
@[expose] def linearPosSystemFeasible (cs : List (ℤ × ℤ)) : Bool :=
  cs.all (fun c =>
    if c.2 == 0 then decide (0 < c.1)
    else if decide (0 < c.2) then decide (0 < c.1 + c.2)
    else decide (0 < c.1)) &&
  cs.all (fun c1 =>
    if decide (0 < c1.2) then
      cs.all fun c2 =>
        if decide (c2.2 < 0) then decide (c1.1 * c2.2 < c2.1 * c1.2) else true
    else true)

/-- Exact real-valued characterization of `linearPosSystemFeasible`. -/
theorem linearPosSystemFeasible_iff (cs : List (ℤ × ℤ)) :
    linearPosSystemFeasible cs = true ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ cs, 0 < (c.1 : ℝ) + (c.2 : ℝ) * α := by
  unfold linearPosSystemFeasible
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    have hconst : ∀ c ∈ cs, c.2 = 0 → (0 : ℝ) < (c.1 : ℝ) := by
      intro c hc h0
      have h := h1 c hc
      simp only [h0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      exact_mod_cast h
    have hpos : ∀ c ∈ cs, 0 < c.2 → -(c.1 : ℝ) / (c.2 : ℝ) < 1 := by
      intro c hc hp
      have h := h1 c hc
      have hne : (c.2 == 0) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hp, decide_true, decide_eq_true_eq] at h
      have hpR : (0 : ℝ) < (c.2 : ℝ) := by exact_mod_cast hp
      have hsum : (0 : ℝ) < (c.1 : ℝ) + (c.2 : ℝ) := by exact_mod_cast h
      rw [div_lt_one hpR]; linarith
    have hneg : ∀ c ∈ cs, c.2 < 0 → (0 : ℝ) < -(c.1 : ℝ) / (c.2 : ℝ) := by
      intro c hc hn
      have h := h1 c hc
      have hne : (c.2 == 0) = false := beq_false_of_ne (by omega)
      have hnp : ¬ (0 < c.2) := by omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hnp, decide_false, decide_eq_true_eq] at h
      have hnR : (c.2 : ℝ) < 0 := by exact_mod_cast hn
      have hc1 : (0 : ℝ) < (c.1 : ℝ) := by exact_mod_cast h
      exact div_pos_of_neg_of_neg (by linarith) hnR
    have hpair : ∀ c1 ∈ cs, 0 < c1.2 → ∀ c2 ∈ cs, c2.2 < 0 →
        -(c1.1 : ℝ) / (c1.2 : ℝ) < -(c2.1 : ℝ) / (c2.2 : ℝ) := by
      intro c1 hc1 hp1 c2 hc2 hn2
      have h := h2 c1 hc1
      simp only [hp1, decide_true, ↓reduceIte, List.all_eq_true] at h
      have h' := h c2 hc2
      simp only [hn2, decide_true, ↓reduceIte, decide_eq_true_eq] at h'
      have hmul : (c1.1 : ℝ) * (c2.2 : ℝ) < (c2.1 : ℝ) * (c1.2 : ℝ) := by exact_mod_cast h'
      have hp1R : (0 : ℝ) < (c1.2 : ℝ) := by exact_mod_cast hp1
      have hn2R : (c2.2 : ℝ) < 0 := by exact_mod_cast hn2
      have hmul_pos : (0 : ℝ) < (c1.2 : ℝ) * (-(c2.2 : ℝ)) := by nlinarith
      rw [show -(c2.1 : ℝ) / (c2.2 : ℝ) = (c2.1 : ℝ) / (-(c2.2 : ℝ)) by
        rw [div_neg, neg_div]]
      rw [div_lt_div_iff₀ hp1R (by linarith)]
      nlinarith
    classical
    let lowers : Finset ℝ :=
      insert (0 : ℝ) ((cs.filter fun c => decide (0 < c.2)).map
        fun c => -(c.1 : ℝ) / (c.2 : ℝ)).toFinset
    let uppers : Finset ℝ :=
      insert (1 : ℝ) ((cs.filter fun c => decide (c.2 < 0)).map
        fun c => -(c.1 : ℝ) / (c.2 : ℝ)).toFinset
    have hLne : lowers.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    have hUne : uppers.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    let L := lowers.max' hLne
    let U := uppers.min' hUne
    have hL_ge0 : 0 ≤ L := Finset.le_max' lowers 0 (Finset.mem_insert_self _ _)
    have hU_le1 : U ≤ 1 := Finset.min'_le uppers 1 (Finset.mem_insert_self _ _)
    have hLU : L < U := by
      have hLmem : L ∈ lowers := Finset.max'_mem lowers hLne
      have hUmem : U ∈ uppers := Finset.min'_mem uppers hUne
      simp only [lowers, uppers, Finset.mem_insert, List.mem_toFinset, List.mem_map,
        List.mem_filter, decide_eq_true_eq] at hLmem hUmem
      rcases hLmem with hL0 | ⟨c1, ⟨hc1, hp1⟩, hL1⟩ <;>
        rcases hUmem with hU1 | ⟨c2, ⟨hc2, hn2⟩, hU2⟩
      · linarith
      · rw [hL0, ← hU2]; exact hneg c2 hc2 hn2
      · rw [← hL1, hU1]; exact hpos c1 hc1 hp1
      · rw [← hL1, ← hU2]; exact hpair c1 hc1 hp1 c2 hc2 hn2
    refine ⟨(L + U) / 2, ⟨by linarith, by linarith⟩, fun c hc => ?_⟩
    rcases lt_trichotomy c.2 0 with hn | h0 | hp
    · have hU_le : U ≤ -(c.1 : ℝ) / (c.2 : ℝ) := by
        apply Finset.min'_le
        simp only [uppers, Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inr ⟨c, ⟨hc, hn⟩, rfl⟩
      have hnR : (c.2 : ℝ) < 0 := by exact_mod_cast hn
      have hα_lt : (L + U) / 2 < -(c.1 : ℝ) / (c.2 : ℝ) := by linarith
      have hmul : (-(c.1 : ℝ) / (c.2 : ℝ)) * (c.2 : ℝ) < ((L + U) / 2) * (c.2 : ℝ) :=
        mul_lt_mul_of_neg_right hα_lt hnR
      rw [div_mul_cancel₀ _ (ne_of_lt hnR)] at hmul
      linarith
    · rw [h0]; simp only [Int.cast_zero, zero_mul, add_zero]
      exact hconst c hc h0
    · have hL_ge : -(c.1 : ℝ) / (c.2 : ℝ) ≤ L := by
        apply Finset.le_max'
        simp only [lowers, Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inr ⟨c, ⟨hc, hp⟩, rfl⟩
      have hpR : (0 : ℝ) < (c.2 : ℝ) := by exact_mod_cast hp
      have hα_gt : -(c.1 : ℝ) / (c.2 : ℝ) < (L + U) / 2 := by linarith
      have hmul : (-(c.1 : ℝ) / (c.2 : ℝ)) * (c.2 : ℝ) < ((L + U) / 2) * (c.2 : ℝ) :=
        mul_lt_mul_of_pos_right hα_gt hpR
      rw [div_mul_cancel₀ _ (ne_of_gt hpR)] at hmul
      linarith
  · rintro ⟨α, ⟨hα0, hα1⟩, hall⟩
    refine ⟨fun c hc => ?_, fun c1 hc1 => ?_⟩
    · have hpos := hall c hc
      by_cases h0 : c.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
        rw [h0] at hpos; simp only [Int.cast_zero, zero_mul, add_zero] at hpos
        exact_mod_cast hpos
      · have hne : (c.2 == 0) = false := beq_false_of_ne h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hp : 0 < c.2
        · simp only [hp, decide_true, ↓reduceIte, decide_eq_true_eq]
          have hpR : (0 : ℝ) < (c.2 : ℝ) := by exact_mod_cast hp
          have hsum : (0 : ℝ) < (c.1 : ℝ) + (c.2 : ℝ) := by nlinarith
          exact_mod_cast hsum
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          have hnR : (c.2 : ℝ) ≤ 0 := by exact_mod_cast (show c.2 ≤ 0 by omega)
          have hc1 : (0 : ℝ) < (c.1 : ℝ) := by nlinarith
          exact_mod_cast hc1
    · by_cases hp1 : 0 < c1.2
      · simp only [hp1, decide_true, ↓reduceIte, List.all_eq_true]
        intro c2 hc2
        by_cases hn2 : c2.2 < 0
        · simp only [hn2, decide_true, ↓reduceIte, decide_eq_true_eq]
          have h1 := hall c1 hc1
          have h2 := hall c2 hc2
          have hp1R : (0 : ℝ) < (c1.2 : ℝ) := by exact_mod_cast hp1
          have hn2R : (c2.2 : ℝ) < 0 := by exact_mod_cast hn2
          have hmul : (c1.1 : ℝ) * (c2.2 : ℝ) < (c2.1 : ℝ) * (c1.2 : ℝ) := by nlinarith
          exact_mod_cast hmul
        · simp [hn2]
      · simp [hp1]

/-- `linearPosSystemFeasible` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_linearPosSystemFeasible :
    ComputableInPolyTime linearPosSystemFeasible
      (encList (encPair encIntBin encIntBin)) encBool := by
  unfold linearPosSystemFeasible
  let encC := encPair encIntBin encIntBin
  let encL := encList encC
  have h1 : ComputableInPolyTime
      (fun cs : List (ℤ × ℤ) => cs.all fun c =>
        if c.2 == 0 then decide (0 < c.1)
        else if decide (0 < c.2) then decide (0 < c.1 + c.2)
        else decide (0 < c.1)) encL encBool := by
    let encQ := encPair encBool encC
    have hid := ComputableInPolyTime.id' (encIn := encQ)
    have hc1 := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hid)
    have hc2 := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hid)
    have hzero := ComputableInPolyTime.const (encIn := encQ) (encOut := encIntBin) (0 : ℤ)
    have htest : ComputableInPolyTime
        (fun q : Bool × (ℤ × ℤ) =>
          if q.2.2 == 0 then decide (0 < q.2.1)
          else if decide (0 < q.2.2) then decide (0 < q.2.1 + q.2.2)
          else decide (0 < q.2.1)) encQ encBool :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.beq (encA := encQ) (encB := encIntBin) hc2 hzero)
        (ComputableInPolyTime.intBin_lt' hzero hc1)
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.intBin_lt' hzero hc2)
          (ComputableInPolyTime.intBin_lt' hzero (ComputableInPolyTime.intBin_add' hc1 hc2))
          (ComputableInPolyTime.intBin_lt' hzero hc1))
    exact ComputableInPolyTime.allWith htest
      (ComputableInPolyTime.const (encIn := encL) (encOut := encBool) false)
      (ComputableInPolyTime.id' (encIn := encL))
  have h2 : ComputableInPolyTime
      (fun cs : List (ℤ × ℤ) => cs.all fun c1 =>
        if decide (0 < c1.2) then
          cs.all fun c2 =>
            if decide (c2.2 < 0) then decide (c1.1 * c2.2 < c2.1 * c1.2) else true
        else true) encL encBool := by
    let encP := encPair encL encC
    let encR := encPair encP encC
    have hinner : ComputableInPolyTime
        (fun r : (List (ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ) =>
          if decide (r.2.2 < 0) then decide (r.1.2.1 * r.2.2 < r.2.1 * r.1.2.2) else true)
        encR encBool := by
      have hid := ComputableInPolyTime.id' (encIn := encR)
      have hc1 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hid)
      have hc2 := ComputableInPolyTime.snd' hid
      have hzero := ComputableInPolyTime.const (encIn := encR) (encOut := encIntBin) (0 : ℤ)
      exact ComputableInPolyTime.ite'
        (ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.snd' hc2) hzero)
        (ComputableInPolyTime.intBin_lt'
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.fst' hc1)
            (ComputableInPolyTime.snd' hc2))
          (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.fst' hc2)
            (ComputableInPolyTime.snd' hc1)))
        (ComputableInPolyTime.const (encIn := encR) (encOut := encBool) true)
    have houter : ComputableInPolyTime
        (fun p : List (ℤ × ℤ) × (ℤ × ℤ) =>
          if decide (0 < p.2.2) then
            p.1.all fun c2 =>
              if decide (c2.2 < 0) then decide (p.2.1 * c2.2 < c2.1 * p.2.2) else true
          else true) encP encBool := by
      have hid := ComputableInPolyTime.id' (encIn := encP)
      have hzero := ComputableInPolyTime.const (encIn := encP) (encOut := encIntBin) (0 : ℤ)
      have hall := ComputableInPolyTime.allWith hinner hid (ComputableInPolyTime.fst' hid)
      exact ComputableInPolyTime.ite'
        (ComputableInPolyTime.intBin_lt' hzero
          (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hid)))
        hall
        (ComputableInPolyTime.const (encIn := encP) (encOut := encBool) true)
    exact ComputableInPolyTime.allWith houter (ComputableInPolyTime.id' (encIn := encL))
      (ComputableInPolyTime.id' (encIn := encL))
  exact ComputableInPolyTime.bool_and' h1 h2

/-! ### Affine boxes and exact overlap test over `α ∈ [0, 1]` -/

/-- A 2D axis-aligned box whose four boundaries `(xMin, xMax, yMin, yMax)` vary affinely as
`a + b * α` over `α ∈ [0, 1]`. -/
abbrev AffineBox : Type := ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))

/-- Binary encoding of an `AffineBox`. -/
abbrev encAffineBox : AffineBox ↪ List Bool :=
  encPair
    (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))
    (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))

/-- Evaluate an `AffineBox` at parameter `α : ℝ`. -/
@[expose] def AffineBox.eval (b : AffineBox) (α : ℝ) : Box :=
  ⟨(b.1.1.1 : ℝ) + (b.1.1.2 : ℝ) * α,
   (b.1.2.1 : ℝ) + (b.1.2.2 : ℝ) * α,
   (b.2.1.1 : ℝ) + (b.2.1.2 : ℝ) * α,
   (b.2.2.1 : ℝ) + (b.2.2.2 : ℝ) * α⟩

/-- Left boundary of `AffineBox.eval`. -/
@[simp] theorem AffineBox.eval_xMin (b : AffineBox) (α : ℝ) :
    (b.eval α).xMin = (b.1.1.1 : ℝ) + (b.1.1.2 : ℝ) * α := rfl
/-- Right boundary of `AffineBox.eval`. -/
@[simp] theorem AffineBox.eval_xMax (b : AffineBox) (α : ℝ) :
    (b.eval α).xMax = (b.1.2.1 : ℝ) + (b.1.2.2 : ℝ) * α := rfl
/-- Bottom boundary of `AffineBox.eval`. -/
@[simp] theorem AffineBox.eval_yMin (b : AffineBox) (α : ℝ) :
    (b.eval α).yMin = (b.2.1.1 : ℝ) + (b.2.1.2 : ℝ) * α := rfl
/-- Top boundary of `AffineBox.eval`. -/
@[simp] theorem AffineBox.eval_yMax (b : AffineBox) (α : ℝ) :
    (b.eval α).yMax = (b.2.2.1 : ℝ) + (b.2.2.2 : ℝ) * α := rfl

/-- Difference of two affine functions `(a₁, b₁) - (a₂, b₂)`. -/
@[expose] def subAff (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)

/-- Pure-integer test for whether two `AffineBox`es overlap at some `α ∈ [0, 1]`. -/
@[expose] def affineBoxesOverlap (a b : AffineBox) : Bool :=
  linearPosSystemFeasible
    [subAff a.1.2 a.1.1, subAff b.1.2 b.1.1, subAff a.2.2 a.2.1, subAff b.2.2 b.2.1,
     subAff b.1.2 a.1.1, subAff a.1.2 b.1.1, subAff b.2.2 a.2.1, subAff a.2.2 b.2.1]

/-- Exact characterization of `affineBoxesOverlap`. -/
theorem affineBoxesOverlap_iff (a b : AffineBox) :
    affineBoxesOverlap a b = true ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, (a.eval α).Overlaps (b.eval α) := by
  unfold affineBoxesOverlap
  rw [linearPosSystemFeasible_iff]
  refine exists_congr fun α => and_congr_right fun _ => ?_
  rw [Box.overlaps_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, subAff,
    Int.cast_sub, AffineBox.eval_xMin, AffineBox.eval_xMax, AffineBox.eval_yMin,
    AffineBox.eval_yMax]
  constructor <;> intro h <;>
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1],
      by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.2.1],
      by linarith [h.2.2.2.2.2.2.1], by linarith [h.2.2.2.2.2.2.2]⟩

/-- `affineBoxesOverlap` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_affineBoxesOverlap :
    ComputableInPolyTime (fun p : AffineBox × AffineBox => affineBoxesOverlap p.1 p.2)
      (encPair encAffineBox encAffineBox) encBool := by
  unfold affineBoxesOverlap subAff
  let encP := encPair encAffineBox encAffineBox
  let encC := encPair encIntBin encIntBin
  have hid := ComputableInPolyTime.id' (encIn := encP)
  have ha := ComputableInPolyTime.fst' hid
  have hb := ComputableInPolyTime.snd' hid
  have ax0 := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ha)
  have ax1 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ha)
  have ay0 := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ha)
  have ay1 := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ha)
  have bx0 := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hb)
  have bx1 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hb)
  have by0 := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hb)
  have by1 := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hb)
  have mkSub : ∀ {f g : AffineBox × AffineBox → ℤ × ℤ},
      ComputableInPolyTime f encP encC → ComputableInPolyTime g encP encC →
      ComputableInPolyTime (fun p => ((f p).1 - (g p).1, (f p).2 - (g p).2)) encP encC :=
    fun hf hg => polyPair
      (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.fst' hf)
        (ComputableInPolyTime.fst' hg))
      (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.snd' hf)
        (ComputableInPolyTime.snd' hg))
  have c1 := mkSub ax1 ax0
  have c2 := mkSub bx1 bx0
  have c3 := mkSub ay1 ay0
  have c4 := mkSub by1 by0
  have c5 := mkSub bx1 ax0
  have c6 := mkSub ax1 bx0
  have c7 := mkSub by1 ay0
  have c8 := mkSub ay1 by0
  have hnil := ComputableInPolyTime.const (encIn := encP) (encOut := encList encC)
    ([] : List (ℤ × ℤ))
  have hlist := ComputableInPolyTime.cons' c1 (ComputableInPolyTime.cons' c2
    (ComputableInPolyTime.cons' c3 (ComputableInPolyTime.cons' c4
      (ComputableInPolyTime.cons' c5 (ComputableInPolyTime.cons' c6
        (ComputableInPolyTime.cons' c7 (ComputableInPolyTime.cons' c8 hnil)))))))
  exact computableInPolyTime_linearPosSystemFeasible.comp hlist

/-! ### Raw entity list and affine box evaluation -/

/-- Binary encoding of a raw entity `(isExp, (u, v))`. -/
abbrev encRawEntity : (Bool × (ℕ × ℕ)) ↪ List Bool :=
  encPair encBool (encPair encNat encNat)

/-- Construct the concrete list of all original and expansion entities of `inst`, normalizing
expansion edge endpoints so `u < v`. -/
@[expose] def rawEntities (inst : GridInstance) : List (Bool × (ℕ × ℕ)) :=
  (inst.positions.zipIdx.map fun p => (false, (p.2, 0))) ++
  ((inst.ops.filter fun o => o.2.1).map fun o =>
    if decide (o.1.1 < o.1.2) then (true, (o.1.1, o.1.2)) else (true, (o.1.2, o.1.1)))

/-- Formula for `rawEntities`. -/
theorem rawEntities_eq (inst : GridInstance) :
    rawEntities inst =
      (inst.positions.zipIdx.map fun p => (false, (p.2, 0))) ++
      ((inst.ops.filter fun o => o.2.1).map fun o =>
        if decide (o.1.1 < o.1.2) then (true, (o.1.1, o.1.2)) else (true, (o.1.2, o.1.1))) := rfl

/-- Boolean test checking whether two raw entities form an exempt contracting pair. -/
@[expose] def rawIsContracting (inst : GridInstance) (r₁ r₂ : Bool × (ℕ × ℕ)) : Bool :=
  (!r₁.1) && (!r₂.1) && inst.isContractingEdge r₁.2.1 r₂.2.1

/-- Formula for `rawIsContracting`. -/
theorem rawIsContracting_eq (inst : GridInstance) (r₁ r₂ : Bool × (ℕ × ℕ)) :
    rawIsContracting inst r₁ r₂ = ((!r₁.1) && (!r₂.1) && inst.isContractingEdge r₁.2.1 r₂.2.1) :=
  rfl

/-- Compute the `AffineBox` of a raw entity `r` given integer start positions `basePos` and
step velocities `velPos` for all vertices. -/
@[expose] def affineEntityBox (inst : GridInstance) (basePos velPos : List (ℤ × ℤ))
    (r : Bool × (ℕ × ℕ)) : AffineBox :=
  if !r.1 then
    let b := basePos.getD r.2.1 (0, 0)
    let v := velPos.getD r.2.1 (0, 0)
    (((b.1, v.1), (b.1 + 1, v.1)), ((b.2, v.2), (b.2 + 1, v.2)))
  else
    let p0u := inst.positions.getD r.2.1 (0, 0)
    let p0v := inst.positions.getD r.2.2 (0, 0)
    let bu := basePos.getD r.2.1 (0, 0)
    let vu := velPos.getD r.2.1 (0, 0)
    let bv := basePos.getD r.2.2 (0, 0)
    let vv := velPos.getD r.2.2 (0, 0)
    if p0v.1 == p0u.1 + 1 then
      (((bu.1 + 1, vu.1), (bv.1, vv.1)), ((bu.2, vu.2), (bu.2 + 1, vu.2)))
    else if p0u.1 == p0v.1 + 1 then
      (((bv.1 + 1, vv.1), (bu.1, vu.1)), ((bu.2, vu.2), (bu.2 + 1, vu.2)))
    else if p0v.2 == p0u.2 + 1 then
      (((bu.1, vu.1), (bu.1 + 1, vu.1)), ((bu.2 + 1, vu.2), (bv.2, vv.2)))
    else
      (((bu.1, vu.1), (bu.1 + 1, vu.1)), ((bv.2 + 1, vv.2), (bu.2, vu.2)))

/-- `affineEntityBox` for an original module `(false, (u, 0))`. -/
theorem affineEntityBox_orig (inst : GridInstance) (basePos velPos : List (ℤ × ℤ)) (u k : ℕ) :
    affineEntityBox inst basePos velPos (false, (u, k)) =
      let b := basePos.getD u (0, 0)
      let v := velPos.getD u (0, 0)
      (((b.1, v.1), (b.1 + 1, v.1)), ((b.2, v.2), (b.2 + 1, v.2))) := rfl

/-- `affineEntityBox` for an expansion module `(true, (u, v))`. -/
theorem affineEntityBox_exp (inst : GridInstance) (basePos velPos : List (ℤ × ℤ)) (u v : ℕ) :
    affineEntityBox inst basePos velPos (true, (u, v)) =
      let p0u := inst.positions.getD u (0, 0)
      let p0v := inst.positions.getD v (0, 0)
      let bu := basePos.getD u (0, 0)
      let vu := velPos.getD u (0, 0)
      let bv := basePos.getD v (0, 0)
      let vv := velPos.getD v (0, 0)
      if p0v.1 == p0u.1 + 1 then
        (((bu.1 + 1, vu.1), (bv.1, vv.1)), ((bu.2, vu.2), (bu.2 + 1, vu.2)))
      else if p0u.1 == p0v.1 + 1 then
        (((bv.1 + 1, vv.1), (bu.1, vu.1)), ((bu.2, vu.2), (bu.2 + 1, vu.2)))
      else if p0v.2 == p0u.2 + 1 then
        (((bu.1, vu.1), (bu.1 + 1, vu.1)), ((bu.2 + 1, vu.2), (bv.2, vv.2)))
      else
        (((bu.1, vu.1), (bu.1 + 1, vu.1)), ((bv.2 + 1, vv.2), (bu.2, vu.2))) := rfl

/-- `rawEntities` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawEntities :
    ComputableInPolyTime rawEntities encGridInstance (encList encRawEntity) := by
  unfold rawEntities
  let encPosItem := encPair (encPair encIntBin encIntBin) encUnary
  let encOp := encPair (encPair encNat encNat) (encPair encBool encNat)
  have h1 : ComputableInPolyTime
      (fun inst : GridInstance => inst.positions.zipIdx.map fun p => (false, (p.2, 0)))
      encGridInstance (encList encRawEntity) := by
    let encQ := encPair encBool encPosItem
    have hid := ComputableInPolyTime.id' (encIn := encQ)
    have hbody : ComputableInPolyTime
        (fun q : Bool × ((ℤ × ℤ) × ℕ) => (false, (q.2.2, 0))) encQ encRawEntity :=
      polyPair (ComputableInPolyTime.const (encIn := encQ) (encOut := encBool) false)
        (polyPair
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hid)))
          (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) 0))
    exact ComputableInPolyTime.mapWith hbody
      (ComputableInPolyTime.const (encIn := encGridInstance) (encOut := encBool) false)
      ((ComputableInPolyTime.zipIdx (encPair encIntBin encIntBin)).comp
        (encGridInstance_positions_polyTime (ComputableInPolyTime.id' (encIn := encGridInstance))))
  have h2 : ComputableInPolyTime
      (fun inst : GridInstance =>
        (inst.ops.filter fun o => o.2.1).map fun o =>
          if decide (o.1.1 < o.1.2) then (true, (o.1.1, o.1.2)) else (true, (o.1.2, o.1.1)))
      encGridInstance (encList encRawEntity) := by
    have hflt : ComputableInPolyTime
        (fun inst : GridInstance => inst.ops.filter fun o => o.2.1)
        encGridInstance encOpList := by
      let encR := encPair encGridInstance encOp
      have hid := ComputableInPolyTime.id' (encIn := encR)
      exact ComputableInPolyTime.filterWithInput
        (list := fun inst : GridInstance => inst.ops)
        (test := fun _ o => o.2.1)
        (encGridInstance_ops_polyTime (ComputableInPolyTime.id' (encIn := encGridInstance)))
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hid)))
    let encQ := encPair encBool encOp
    have hid := ComputableInPolyTime.id' (encIn := encQ)
    have ho := ComputableInPolyTime.snd' hid
    have hu := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ho)
    have hv := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ho)
    have htrue := ComputableInPolyTime.const (encIn := encQ) (encOut := encBool) true
    have hbody : ComputableInPolyTime
        (fun q : Bool × ((ℕ × ℕ) × (Bool × ℕ)) =>
          if decide (q.2.1.1 < q.2.1.2) then (true, (q.2.1.1, q.2.1.2))
          else (true, (q.2.1.2, q.2.1.1))) encQ encRawEntity :=
      ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hu hv)
        (polyPair htrue (polyPair hu hv))
        (polyPair htrue (polyPair hv hu))
    exact ComputableInPolyTime.mapWith hbody
      (ComputableInPolyTime.const (encIn := encGridInstance) (encOut := encBool) false) hflt
  exact ComputableInPolyTime.listAppend' h1 h2

/-- `rawIsContracting` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawIsContracting :
    ComputableInPolyTime
      (fun p : GridInstance × ((Bool × (ℕ × ℕ)) × (Bool × (ℕ × ℕ))) =>
        rawIsContracting p.1 p.2.1 p.2.2)
      (encPair encGridInstance (encPair encRawEntity encRawEntity)) encBool := by
  unfold rawIsContracting
  let encP := encPair encGridInstance (encPair encRawEntity encRawEntity)
  have hid := ComputableInPolyTime.id' (encIn := encP)
  have hr1 := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hid)
  have hr2 := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hid)
  have hc := computableInPolyTime_isContractingEdge.comp
    (polyPair (ComputableInPolyTime.fst' hid)
      (polyPair
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hr1))
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hr2))))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.fst' hr1))
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.fst' hr2)))
    hc

/-- `affineEntityBox` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_affineEntityBox :
    ComputableInPolyTime
      (fun p : (GridInstance × (List (ℤ × ℤ) × List (ℤ × ℤ))) × (Bool × (ℕ × ℕ)) =>
        affineEntityBox p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encGridInstance (encPair encGridPosList encGridPosList)) encRawEntity)
      encAffineBox := by
  unfold affineEntityBox
  let encP := encPair (encPair encGridInstance (encPair encGridPosList encGridPosList)) encRawEntity
  let encPt := encPair encIntBin encIntBin
  have hid := ComputableInPolyTime.id' (encIn := encP)
  have hinst := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hid)
  have hpos := encGridInstance_positions_polyTime hinst
  have hbase := ComputableInPolyTime.fst'
    (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hid))
  have hvel := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hid))
  have hr := ComputableInPolyTime.snd' hid
  have hu := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hr)
  have hv := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hr)
  have hp0u := ComputableInPolyTime.listGetD_binary (encA := encPt) ((0 : ℤ), (0 : ℤ)) hpos hu
  have hp0v := ComputableInPolyTime.listGetD_binary (encA := encPt) ((0 : ℤ), (0 : ℤ)) hpos hv
  have hbu := ComputableInPolyTime.listGetD_binary (encA := encPt) ((0 : ℤ), (0 : ℤ)) hbase hu
  have hvu := ComputableInPolyTime.listGetD_binary (encA := encPt) ((0 : ℤ), (0 : ℤ)) hvel hu
  have hbv := ComputableInPolyTime.listGetD_binary (encA := encPt) ((0 : ℤ), (0 : ℤ)) hbase hv
  have hvv := ComputableInPolyTime.listGetD_binary (encA := encPt) ((0 : ℤ), (0 : ℤ)) hvel hv
  have h1 := ComputableInPolyTime.const (encIn := encP) (encOut := encIntBin) (1 : ℤ)
  have bux := ComputableInPolyTime.fst' hbu
  have buy := ComputableInPolyTime.snd' hbu
  have vux := ComputableInPolyTime.fst' hvu
  have vuy := ComputableInPolyTime.snd' hvu
  have bvx := ComputableInPolyTime.fst' hbv
  have bvy := ComputableInPolyTime.snd' hbv
  have vvx := ComputableInPolyTime.fst' hvv
  have vvy := ComputableInPolyTime.snd' hvv
  have bux1 := ComputableInPolyTime.intBin_add' bux h1
  have buy1 := ComputableInPolyTime.intBin_add' buy h1
  have bvx1 := ComputableInPolyTime.intBin_add' bvx h1
  have bvy1 := ComputableInPolyTime.intBin_add' bvy h1
  have hboxOrig := polyPair
    (polyPair (polyPair bux vux)
      (polyPair bux1 vux))
    (polyPair (polyPair buy vuy)
      (polyPair buy1 vuy))
  have hbox1 := polyPair
    (polyPair (polyPair bux1 vux)
      (polyPair bvx vvx))
    (polyPair (polyPair buy vuy)
      (polyPair buy1 vuy))
  have hbox2 := polyPair
    (polyPair (polyPair bvx1 vvx)
      (polyPair bux vux))
    (polyPair (polyPair buy vuy)
      (polyPair buy1 vuy))
  have hbox3 := polyPair
    (polyPair (polyPair bux vux)
      (polyPair bux1 vux))
    (polyPair (polyPair buy1 vuy)
      (polyPair bvy vvy))
  have hbox4 := polyPair
    (polyPair (polyPair bux vux)
      (polyPair bux1 vux))
    (polyPair (polyPair bvy1 vvy)
      (polyPair buy vuy))
  have hc1 := ComputableInPolyTime.beq (encA := encP) (encB := encIntBin)
    (ComputableInPolyTime.fst' hp0v)
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.fst' hp0u) h1)
  have hc2 := ComputableInPolyTime.beq (encA := encP) (encB := encIntBin)
    (ComputableInPolyTime.fst' hp0u)
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.fst' hp0v) h1)
  have hc3 := ComputableInPolyTime.beq (encA := encP) (encB := encIntBin)
    (ComputableInPolyTime.snd' hp0v)
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.snd' hp0u) h1)
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.fst' hr))
    hboxOrig
    (ComputableInPolyTime.ite' hc1 hbox1
      (ComputableInPolyTime.ite' hc2 hbox2
        (ComputableInPolyTime.ite' hc3 hbox3 hbox4)))

/-! ### Discrete witness checker and its polynomial-time computability -/

/-- Compute the base positions `pos(v) + ∑_{j < s} pot_j(v)` for all vertices `v` from a prefix
`pref` of relaxed coupling potentials. -/
@[expose] def stepBasePositions (inst : GridInstance) (pref : List (List (Bool × (ℤ × ℤ)))) :
    List (ℤ × ℤ) :=
  inst.positions.zipIdx.map fun pv =>
    (pv.1.1 + (pref.map fun pot => (pot.getD pv.2 (false, (0, 0))).2.1).sum,
     pv.1.2 + (pref.map fun pot => (pot.getD pv.2 (false, (0, 0))).2.2).sum)

/-- Formula for `stepBasePositions`. -/
theorem stepBasePositions_eq (inst : GridInstance) (pref : List (List (Bool × (ℤ × ℤ)))) :
    stepBasePositions inst pref =
      inst.positions.zipIdx.map fun pv =>
        (pv.1.1 + (pref.map fun pot => (pot.getD pv.2 (false, (0, 0))).2.1).sum,
         pv.1.2 + (pref.map fun pot => (pot.getD pv.2 (false, (0, 0))).2.2).sum) := rfl

/-- Check that a witness ordering `π : List ℕ` of active coupling groups certifies a discrete
collision-free schedule for `inst`. -/
@[expose] def checkDiscreteWitness (p : GridInstance × List ℕ) : Bool :=
  let inst := p.1
  let π := p.2
  if !inst.checkValid then false
  else
    let piNodup := π.all fun c => decide (π.count c = 1)
    let piInOps := π.all fun c => inst.ops.any fun o => o.2.2 == c
    let opsInPi := inst.ops.all fun o => π.any fun c => c == o.2.2
    if !(piNodup && piInOps && opsInPi) then false
    else
      let pots := π.map fun c => inst.relaxPot (some c)
      let potsOk := π.zipIdx.all fun cs =>
        inst.checkPotEdges (some cs.1) (pots.getD cs.2 [])
      if !potsOk then false
      else
        let ents := rawEntities inst
        π.zipIdx.all fun cs =>
          let pref := pots.take cs.2
          let velPot := pots.getD cs.2 []
          let basePos := stepBasePositions inst pref
          let velPos := velPot.map fun e => e.2
          ents.all fun r1 => ents.all fun r2 =>
            if (r1 != r2) && !(rawIsContracting inst r1 r2) then
              !(affineBoxesOverlap (affineEntityBox inst basePos velPos r1)
                (affineEntityBox inst basePos velPos r2))
            else true

/-- Formula for `checkDiscreteWitness`. -/
theorem checkDiscreteWitness_eq (p : GridInstance × List ℕ) :
    checkDiscreteWitness p =
      let inst := p.1
      let π := p.2
      if !inst.checkValid then false
      else
        let piNodup := π.all fun c => decide (π.count c = 1)
        let piInOps := π.all fun c => inst.ops.any fun o => o.2.2 == c
        let opsInPi := inst.ops.all fun o => π.any fun c => c == o.2.2
        if !(piNodup && piInOps && opsInPi) then false
        else
          let pots := π.map fun c => inst.relaxPot (some c)
          let potsOk := π.zipIdx.all fun cs =>
            inst.checkPotEdges (some cs.1) (pots.getD cs.2 [])
          if !potsOk then false
          else
            let ents := rawEntities inst
            π.zipIdx.all fun cs =>
              let pref := pots.take cs.2
              let velPot := pots.getD cs.2 []
              let basePos := stepBasePositions inst pref
              let velPos := velPot.map fun e => e.2
              ents.all fun r1 => ents.all fun r2 =>
                if (r1 != r2) && !(rawIsContracting inst r1 r2) then
                  !(affineBoxesOverlap (affineEntityBox inst basePos velPos r1)
                    (affineEntityBox inst basePos velPos r2))
                else true := rfl

/-- `stepBasePositions` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_stepBasePositions :
    ComputableInPolyTime
      (fun p : GridInstance × List (List (Bool × (ℤ × ℤ))) => stepBasePositions p.1 p.2)
      (encPair encGridInstance (encList (encList (encPair encBool (encPair encIntBin encIntBin)))))
      encGridPosList := by
  unfold stepBasePositions
  let encEntry := encPair encBool (encPair encIntBin encIntBin)
  let encPot := encList encEntry
  let encPref := encList encPot
  let encIn := encPair encGridInstance encPref
  let encPV := encPair (encPair encIntBin encIntBin) encUnary
  let encQ := encPair encIn encPV
  let encR := encPair encQ encPot
  have hgetX : ComputableInPolyTime
      (fun r : ((GridInstance × List (List (Bool × (ℤ × ℤ)))) × ((ℤ × ℤ) × ℕ)) ×
          List (Bool × (ℤ × ℤ)) => (r.2.getD r.1.2.2 (false, (0, 0))).2.1) encR encIntBin := by
    have hid := ComputableInPolyTime.id' (encIn := encR)
    have hg := ComputableInPolyTime.listGetDWithInput
      (list := fun r : ((GridInstance × List (List (Bool × (ℤ × ℤ)))) × ((ℤ × ℤ) × ℕ)) ×
          List (Bool × (ℤ × ℤ)) => r.2)
      (index := fun r => r.1.2.2)
      (ComputableInPolyTime.snd' hid)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hid)))
      (false, ((0 : ℤ), (0 : ℤ)))
    exact ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hg)
  have hgetY : ComputableInPolyTime
      (fun r : ((GridInstance × List (List (Bool × (ℤ × ℤ)))) × ((ℤ × ℤ) × ℕ)) ×
          List (Bool × (ℤ × ℤ)) => (r.2.getD r.1.2.2 (false, (0, 0))).2.2) encR encIntBin := by
    have hid := ComputableInPolyTime.id' (encIn := encR)
    have hg := ComputableInPolyTime.listGetDWithInput
      (list := fun r : ((GridInstance × List (List (Bool × (ℤ × ℤ)))) × ((ℤ × ℤ) × ℕ)) ×
          List (Bool × (ℤ × ℤ)) => r.2)
      (index := fun r => r.1.2.2)
      (ComputableInPolyTime.snd' hid)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hid)))
      (false, ((0 : ℤ), (0 : ℤ)))
    exact ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hg)
  have hbody : ComputableInPolyTime
      (fun q : (GridInstance × List (List (Bool × (ℤ × ℤ)))) × ((ℤ × ℤ) × ℕ) =>
        (q.2.1.1 + (q.1.2.map fun pot => (pot.getD q.2.2 (false, (0, 0))).2.1).sum,
         q.2.1.2 + (q.1.2.map fun pot => (pot.getD q.2.2 (false, (0, 0))).2.2).sum))
      encQ (encPair encIntBin encIntBin) := by
    have hid := ComputableInPolyTime.id' (encIn := encQ)
    have hpref := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hid)
    have hmx := ComputableInPolyTime.mapWith hgetX hid hpref
    have hmy := ComputableInPolyTime.mapWith hgetY hid hpref
    have hpv := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hid)
    exact polyPair
      (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.fst' hpv)
        (ComputableInPolyTime.intBin_sum.comp hmx))
      (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.snd' hpv)
        (ComputableInPolyTime.intBin_sum.comp hmy))
  have hidIn := ComputableInPolyTime.id' (encIn := encIn)
  exact ComputableInPolyTime.mapWith hbody hidIn
    ((ComputableInPolyTime.zipIdx (encPair encIntBin encIntBin)).comp
      (encGridInstance_positions_polyTime (ComputableInPolyTime.fst' hidIn)))

/-- `checkDiscreteWitness` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkDiscreteWitness :
    ComputableInPolyTime checkDiscreteWitness
      (encPair encGridInstance (encList encNat)) encBool := by
  unfold checkDiscreteWitness
  let encP := encPair encGridInstance (encList encNat)
  let encOp := encPair (encPair encNat encNat) (encPair encBool encNat)
  let encEntry := encPair encBool (encPair encIntBin encIntBin)
  let encPot := encList encEntry
  let encPots := encList encPot
  have hid := ComputableInPolyTime.id' (encIn := encP)
  have hinst := ComputableInPolyTime.fst' hid
  have hpi := ComputableInPolyTime.snd' hid
  have hval := computableInPolyTime_checkValid.comp hinst
  have hnodup : ComputableInPolyTime
      (fun p : GridInstance × List ℕ => p.2.all fun c => decide (p.2.count c = 1))
      encP encBool := by
    let encQ := encPair encP encNat
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hc := ComputableInPolyTime.countWithInput
      (list := fun q : (GridInstance × List ℕ) × ℕ => q.1.2)
      (value := fun q => q.2)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hq))
      (ComputableInPolyTime.snd' hq)
    have hb := ComputableInPolyTime.unary_beq hc
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) 1)
    have htest : ComputableInPolyTime
        (fun q : (GridInstance × List ℕ) × ℕ => decide (q.1.2.count q.2 = 1)) encQ encBool := by
      convert hb using 1
    exact ComputableInPolyTime.allWith htest hid hpi
  have hpiInOps : ComputableInPolyTime
      (fun p : GridInstance × List ℕ => p.2.all fun c => p.1.ops.any fun o => o.2.2 == c)
      encP encBool := by
    let encQ := encPair encP encNat
    let encR := encPair encQ encOp
    have hr := ComputableInPolyTime.id' (encIn := encR)
    have htestR := ComputableInPolyTime.beq (encA := encR) (encB := encNat)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hr)))
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hr))
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hany := ComputableInPolyTime.anyWithInput
      (list := fun q : (GridInstance × List ℕ) × ℕ => q.1.1.ops)
      (test := fun q o => o.2.2 == q.2)
      (encGridInstance_ops_polyTime (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hq)))
      htestR
    exact ComputableInPolyTime.allWith hany hid hpi
  have hopsInPi : ComputableInPolyTime
      (fun p : GridInstance × List ℕ => p.1.ops.all fun o => p.2.any fun c => c == o.2.2)
      encP encBool := by
    let encQ := encPair encP encOp
    let encR := encPair encQ encNat
    have hr := ComputableInPolyTime.id' (encIn := encR)
    have htestR := ComputableInPolyTime.beq (encA := encR) (encB := encNat)
      (ComputableInPolyTime.snd' hr)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
        (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hr))))
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hany := ComputableInPolyTime.anyWithInput
      (list := fun q : (GridInstance × List ℕ) × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.2)
      (test := fun q c => c == q.2.2.2)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hq))
      htestR
    exact ComputableInPolyTime.allWith hany hid (encGridInstance_ops_polyTime hinst)
  have hpots : ComputableInPolyTime
      (fun p : GridInstance × List ℕ => p.2.map fun c => p.1.relaxPot (some c))
      encP encPots := by
    let encQ := encPair encP encNat
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hbody := computableInPolyTime_relaxPot.comp
      (polyPair
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hq))
        ((ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.snd' hq)))
    exact ComputableInPolyTime.mapWith hbody hid hpi
  have hpiZip := (ComputableInPolyTime.zipIdx encNat).comp hpi
  have hpotsOk : ComputableInPolyTime
      (fun p : GridInstance × List ℕ =>
        let pots := p.2.map fun c => p.1.relaxPot (some c)
        p.2.zipIdx.all fun cs => p.1.checkPotEdges (some cs.1) (pots.getD cs.2 []))
      encP encBool := by
    let encPar := encPair encP encPots
    let encQ := encPair encPar (encPair encNat encUnary)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hget := ComputableInPolyTime.listGetDWithInput
      (list := fun q : ((GridInstance × List ℕ) × List (List (Bool × (ℤ × ℤ)))) × (ℕ × ℕ) =>
        q.1.2)
      (index := fun q => q.2.2)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hq))
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hq))
      ([] : List (Bool × (ℤ × ℤ)))
    have htest := computableInPolyTime_checkPotEdges.comp
      (polyPair
        (polyPair
          (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hq)))
          ((ComputableInPolyTime.optionSome encNat).comp
            (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hq))))
        hget)
    exact ComputableInPolyTime.allWith htest (polyPair hid hpots) hpiZip
  have hsteps : ComputableInPolyTime
      (fun p : GridInstance × List ℕ =>
        let pots := p.2.map fun c => p.1.relaxPot (some c)
        let ents := rawEntities p.1
        p.2.zipIdx.all fun cs =>
          let pref := pots.take cs.2
          let velPot := pots.getD cs.2 []
          let basePos := stepBasePositions p.1 pref
          let velPos := velPot.map fun e => e.2
          ents.all fun r1 => ents.all fun r2 =>
            if (r1 != r2) && !(rawIsContracting p.1 r1 r2) then
              !(affineBoxesOverlap (affineEntityBox p.1 basePos velPos r1)
                (affineEntityBox p.1 basePos velPos r2))
            else true)
      encP encBool := by
    let encSt := encPair encGridInstance (encPair encGridPosList encGridPosList)
    let encM1 := encPair encSt (encList encRawEntity)
    let encM2 := encPair encM1 encRawEntity
    let encM3 := encPair encM2 encRawEntity
    have hpairCheck : ComputableInPolyTime
        (fun q : (((GridInstance × (List (ℤ × ℤ) × List (ℤ × ℤ))) ×
            List (Bool × (ℕ × ℕ))) × (Bool × (ℕ × ℕ))) × (Bool × (ℕ × ℕ)) =>
          if (q.1.2 != q.2) && !(rawIsContracting q.1.1.1.1 q.1.2 q.2) then
            !(affineBoxesOverlap
              (affineEntityBox q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2)
              (affineEntityBox q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.2))
          else true) encM3 encBool := by
      have hm3 := ComputableInPolyTime.id' (encIn := encM3)
      have hst := ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.fst' hm3))
      have hgi := ComputableInPolyTime.fst' hst
      have hr1 := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hm3)
      have hr2 := ComputableInPolyTime.snd' hm3
      have hne : ComputableInPolyTime
          (fun q : (((GridInstance × (List (ℤ × ℤ) × List (ℤ × ℤ))) ×
              List (Bool × (ℕ × ℕ))) × (Bool × (ℕ × ℕ))) × (Bool × (ℕ × ℕ)) =>
            q.1.2 != q.2) encM3 encBool := by
        have hb := ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq (encA := encM3) (encB := encRawEntity) hr1 hr2)
        convert hb using 1
        funext q; simp [bne]
      have hcon := computableInPolyTime_rawIsContracting.comp
        (polyPair hgi (polyPair hr1 hr2))
      have hb1 := computableInPolyTime_affineEntityBox.comp (polyPair hst hr1)
      have hb2 := computableInPolyTime_affineEntityBox.comp (polyPair hst hr2)
      have hov := computableInPolyTime_affineBoxesOverlap.comp (polyPair hb1 hb2)
      exact ComputableInPolyTime.ite'
        (ComputableInPolyTime.bool_and' hne (ComputableInPolyTime.bool_not.comp hcon))
        (ComputableInPolyTime.bool_not.comp hov)
        (ComputableInPolyTime.const (encIn := encM3) (encOut := encBool) true)
    have hallR2 : ComputableInPolyTime
        (fun q : ((GridInstance × (List (ℤ × ℤ) × List (ℤ × ℤ))) ×
            List (Bool × (ℕ × ℕ))) × (Bool × (ℕ × ℕ)) =>
          q.1.2.all fun r2 =>
            if (q.2 != r2) && !(rawIsContracting q.1.1.1 q.2 r2) then
              !(affineBoxesOverlap
                (affineEntityBox q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2)
                (affineEntityBox q.1.1.1 q.1.1.2.1 q.1.1.2.2 r2))
            else true) encM2 encBool := by
      have hm2 := ComputableInPolyTime.id' (encIn := encM2)
      exact ComputableInPolyTime.allWith hpairCheck hm2
        (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hm2))
    have hallR1 : ComputableInPolyTime
        (fun q : (GridInstance × (List (ℤ × ℤ) × List (ℤ × ℤ))) × List (Bool × (ℕ × ℕ)) =>
          q.2.all fun r1 => q.2.all fun r2 =>
            if (r1 != r2) && !(rawIsContracting q.1.1 r1 r2) then
              !(affineBoxesOverlap
                (affineEntityBox q.1.1 q.1.2.1 q.1.2.2 r1)
                (affineEntityBox q.1.1 q.1.2.1 q.1.2.2 r2))
            else true) encM1 encBool := by
      have hm1 := ComputableInPolyTime.id' (encIn := encM1)
      exact ComputableInPolyTime.allWith hallR2 hm1 (ComputableInPolyTime.snd' hm1)
    let encPar := encPair (encPair encP encPots) (encList encRawEntity)
    let encQ := encPair encPar (encPair encNat encUnary)
    have hstepTest : ComputableInPolyTime
        (fun q : (((GridInstance × List ℕ) × List (List (Bool × (ℤ × ℤ)))) ×
            List (Bool × (ℕ × ℕ))) × (ℕ × ℕ) =>
          let pref := q.1.1.2.take q.2.2
          let velPot := q.1.1.2.getD q.2.2 []
          let basePos := stepBasePositions q.1.1.1.1 pref
          let velPos := velPot.map fun e => e.2
          q.1.2.all fun r1 => q.1.2.all fun r2 =>
            if (r1 != r2) && !(rawIsContracting q.1.1.1.1 r1 r2) then
              !(affineBoxesOverlap (affineEntityBox q.1.1.1.1 basePos velPos r1)
                (affineEntityBox q.1.1.1.1 basePos velPos r2))
            else true) encQ encBool := by
      have hq := ComputableInPolyTime.id' (encIn := encQ)
      have hgi := ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hq)))
      have hpotsQ := ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
        (ComputableInPolyTime.fst' hq))
      have hentsQ := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hq)
      have hs := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hq)
      have hpref := ComputableInPolyTime.listTakeWithInput hpotsQ hs
      have hvelPot := ComputableInPolyTime.listGetDWithInput
        (list := fun q : (((GridInstance × List ℕ) × List (List (Bool × (ℤ × ℤ)))) ×
            List (Bool × (ℕ × ℕ))) × (ℕ × ℕ) => q.1.1.2)
        (index := fun q => q.2.2) hpotsQ hs ([] : List (Bool × (ℤ × ℤ)))
      have hbase := computableInPolyTime_stepBasePositions.comp
        (polyPair hgi hpref)
      have hvelPos : ComputableInPolyTime
          (fun q : (((GridInstance × List ℕ) × List (List (Bool × (ℤ × ℤ)))) ×
              List (Bool × (ℕ × ℕ))) × (ℕ × ℕ) =>
            (q.1.1.2.getD q.2.2 []).map fun e => e.2) encQ encGridPosList := by
        let encU := encPair encBool encEntry
        exact ComputableInPolyTime.mapWith
          (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
            (ComputableInPolyTime.id' (encIn := encU))))
          (ComputableInPolyTime.const (encIn := encQ) (encOut := encBool) false)
          hvelPot
      exact hallR1.comp (polyPair
        (polyPair hgi (polyPair hbase hvelPos)) hentsQ)
    exact ComputableInPolyTime.allWith hstepTest
      (polyPair (polyPair hid hpots)
        (computableInPolyTime_rawEntities.comp hinst))
      hpiZip
  have hfalse := ComputableInPolyTime.const (encIn := encP) (encOut := encBool) false
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_not.comp hval) hfalse
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hnodup hpiInOps) hopsInPi))
      hfalse
      (ComputableInPolyTime.ite' (ComputableInPolyTime.bool_not.comp hpotsOk) hfalse hsteps))


end

end Papers.arxiv_2305_01015
