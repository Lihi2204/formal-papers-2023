module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
public import Papers.arxiv_2305_15917.PolyTimeBase
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time 4-Consistency Closure in Bit-Matrix Form

This module constructs `fourConsStepMat` and `fourConsClosureMat`, proves exact agreement with
`fourConsistentClosure`, and certifies polynomial-time computability.
-/

public section

namespace Papers.arxiv_2305_15917

open Turing.MultiTapeTM

/-! ### 4-Consistency Closure in Bit-Matrix Form -/

/-- The `Fin 4` relational network determined by upper-triangle relations
`(r01, r02, r03, r12, r13, r23)`. -/
@[expose]
public def rel4 (r01 r02 r03 r12 r13 r23 : PotRel) : RelNet (Fin 4) := fun a b =>
  if a = b then .eq
  else if a = 0 ∧ b = 1 then r01
  else if a = 0 ∧ b = 2 then r02
  else if a = 0 ∧ b = 3 then r03
  else if a = 1 ∧ b = 2 then r12
  else if a = 1 ∧ b = 3 then r13
  else if a = 2 ∧ b = 3 then r23
  else if a = 1 ∧ b = 0 then r01.inv
  else if a = 2 ∧ b = 0 then r02.inv
  else if a = 3 ∧ b = 0 then r03.inv
  else if a = 2 ∧ b = 1 then r12.inv
  else if a = 3 ∧ b = 1 then r13.inv
  else r23.inv

/-- Whether `(r01, r02, r03, r12, r13, r23)` determines a consistent `RelNet (Fin 4)`: equivalent
to all four 3-element sub-triangles being consistent. -/
@[expose]
public def quadConsistent4 (r01 r02 r03 r12 r13 r23 : ℕ) : Bool :=
  triConsistent3 r01 r02 r12 &&
  triConsistent3 r01 r03 r13 &&
  triConsistent3 r02 r03 r23 &&
  triConsistent3 r12 r13 r23

private theorem rel4_embed (r01 r02 r03 r12 r13 r23 : PotRel) :
    (∀ a b : Fin 3, rel4 r01 r02 r03 r12 r13 r23 (Fin.castSucc a) (Fin.castSucc b) =
      rel3 r01 r02 r12 a b) ∧
    (∀ a b : Fin 3, rel4 r01 r02 r03 r12 r13 r23
      (if a = 0 then 0 else if a = 1 then 1 else 3)
      (if b = 0 then 0 else if b = 1 then 1 else 3) = rel3 r01 r03 r13 a b) ∧
    (∀ a b : Fin 3, rel4 r01 r02 r03 r12 r13 r23
      (if a = 0 then 0 else if a = 1 then 2 else 3)
      (if b = 0 then 0 else if b = 1 then 2 else 3) = rel3 r02 r03 r23 a b) ∧
    (∀ a b : Fin 3, rel4 r01 r02 r03 r12 r13 r23 a.succ b.succ = rel3 r12 r13 r23 a b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro a b; fin_cases a <;> fin_cases b <;> rfl)

/-- Exact equivalence between `quadConsistent4` and `IsConsistentRelNet (rel4 ...)`. -/
public theorem quadConsistent4_iff (r01 r02 r03 r12 r13 r23 : PotRel) :
    quadConsistent4 r01.toIdx r02.toIdx r03.toIdx r12.toIdx r13.toIdx r23.toIdx = true ↔
      IsConsistentRelNet (rel4 r01 r02 r03 r12 r13 r23) := by
  have hemb := rel4_embed r01 r02 r03 r12 r13 r23
  unfold quadConsistent4
  simp only [Bool.and_eq_true, triConsistent3_iff]
  constructor
  · rintro ⟨⟨⟨h012, h013⟩, h023⟩, h123⟩
    rw [isConsistentRelNet_iff]
    have hrefl : ∀ x : Fin 4, rel4 r01 r02 r03 r12 r13 r23 x x = .eq := fun x => by simp [rel4]
    have hsym : ∀ x y : Fin 4,
        rel4 r01 r02 r03 r12 r13 r23 y x = (rel4 r01 r02 r03 r12 r13 r23 x y).inv := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [rel4]
    refine ⟨hrefl, hsym, fun x y z => ?_⟩
    have hc1 := (isConsistentRelNet_iff _).mp h012 |>.2.2
    have hc2 := (isConsistentRelNet_iff _).mp h013 |>.2.2
    have hc3 := (isConsistentRelNet_iff _).mp h023 |>.2.2
    have hc4 := (isConsistentRelNet_iff _).mp h123 |>.2.2
    by_cases hx3 : x ≠ 3 ∧ y ≠ 3 ∧ z ≠ 3
    · let f : Fin 4 → Fin 3 := fun w => if w = 0 then 0 else if w = 1 then 1 else 2
      have hfeq : ∀ w : Fin 4, w ≠ 3 → Fin.castSucc (f w) = w := fun w hw => by
        fin_cases w <;> first | exact absurd rfl hw | rfl
      have hrel : ∀ u v : Fin 4, u ≠ 3 → v ≠ 3 →
          rel4 r01 r02 r03 r12 r13 r23 u v = rel3 r01 r02 r12 (f u) (f v) := fun u v hu hv => by
        rw [← hemb.1, hfeq u hu, hfeq v hv]
      rw [hrel x y hx3.1 hx3.2.1, hrel y z hx3.2.1 hx3.2.2, hrel x z hx3.1 hx3.2.2]
      exact hc1 (f x) (f y) (f z)
    · by_cases hx2 : x ≠ 2 ∧ y ≠ 2 ∧ z ≠ 2
      · let f : Fin 4 → Fin 3 := fun w => if w = 0 then 0 else if w = 1 then 1 else 2
        have hfeq : ∀ w : Fin 4, w ≠ 2 →
            (if f w = 0 then (0 : Fin 4) else if f w = 1 then 1 else 3) = w := fun w hw => by
          fin_cases w <;> first | exact absurd rfl hw | rfl
        have hrel : ∀ u v : Fin 4, u ≠ 2 → v ≠ 2 →
            rel4 r01 r02 r03 r12 r13 r23 u v = rel3 r01 r03 r13 (f u) (f v) := fun u v hu hv => by
          rw [← hemb.2.1, hfeq u hu, hfeq v hv]
        rw [hrel x y hx2.1 hx2.2.1, hrel y z hx2.2.1 hx2.2.2, hrel x z hx2.1 hx2.2.2]
        exact hc2 (f x) (f y) (f z)
      · by_cases hx1 : x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1
        · let f : Fin 4 → Fin 3 := fun w => if w = 0 then 0 else if w = 2 then 1 else 2
          have hfeq : ∀ w : Fin 4, w ≠ 1 →
              (if f w = 0 then (0 : Fin 4) else if f w = 1 then 2 else 3) = w := fun w hw => by
            fin_cases w <;> first | exact absurd rfl hw | rfl
          have hrel : ∀ u v : Fin 4, u ≠ 1 → v ≠ 1 →
              rel4 r01 r02 r03 r12 r13 r23 u v = rel3 r02 r03 r23 (f u) (f v) :=
            fun u v hu hv => by rw [← hemb.2.2.1, hfeq u hu, hfeq v hv]
          rw [hrel x y hx1.1 hx1.2.1, hrel y z hx1.2.1 hx1.2.2, hrel x z hx1.1 hx1.2.2]
          exact hc3 (f x) (f y) (f z)
        · have hx0 : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
            revert hx3 hx2 hx1; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
          let f : Fin 4 → Fin 3 := fun w => if w = 1 then 0 else if w = 2 then 1 else 2
          have hfeq : ∀ w : Fin 4, w ≠ 0 → (f w).succ = w := fun w hw => by
            fin_cases w <;> first | exact absurd rfl hw | rfl
          have hrel : ∀ u v : Fin 4, u ≠ 0 → v ≠ 0 →
              rel4 r01 r02 r03 r12 r13 r23 u v = rel3 r12 r13 r23 (f u) (f v) :=
            fun u v hu hv => by rw [← hemb.2.2.2, hfeq u hu, hfeq v hv]
          rw [hrel x y hx0.1 hx0.2.1, hrel y z hx0.2.1 hx0.2.2, hrel x z hx0.1 hx0.2.2]
          exact hc4 (f x) (f y) (f z)
  · rintro ⟨S, PS, φ, hφ⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · refine ⟨S, PS, fun a => φ (Fin.castSucc a), fun a b => ?_⟩
      rw [hφ, hemb.1]
    · refine ⟨S, PS, fun a => φ (if a = 0 then 0 else if a = 1 then 1 else 3), fun a b => ?_⟩
      rw [hφ, hemb.2.1]
    · refine ⟨S, PS, fun a => φ (if a = 0 then 0 else if a = 1 then 2 else 3), fun a b => ?_⟩
      rw [hφ, hemb.2.2.1]
    · refine ⟨S, PS, fun a => φ a.succ, fun a b => ?_⟩
      rw [hφ, hemb.2.2.2]

/-- Check whether `(i, j, r)` extends to a consistent `RelNet` on `{i, j, k, l}` inside `M`. -/
@[expose]
public def ext4At (n : ℕ) (M : List Bool) (i j k l r : ℕ) : Bool :=
  allRelIdxs.any fun r02 =>
    allRelIdxs.any fun r03 =>
      allRelIdxs.any fun r12 =>
        allRelIdxs.any fun r13 =>
          allRelIdxs.any fun r23 =>
            (if i == j then r == 3 else true) &&
            (if i == k then r02 == 3 else true) &&
            (if i == l then r03 == 3 else true) &&
            (if j == k then r12 == 3 else true) &&
            (if j == l then r13 == 3 else true) &&
            (if k == l then r23 == 3 else true) &&
            quadConsistent4 r r02 r03 r12 r13 r23 &&
            matGet n M i i 3 && matGet n M j j 3 && matGet n M k k 3 && matGet n M l l 3 &&
            matGet n M i j r && matGet n M j i (PotRel.invIdx r) &&
            matGet n M i k r02 && matGet n M k i (PotRel.invIdx r02) &&
            matGet n M i l r03 && matGet n M l i (PotRel.invIdx r03) &&
            matGet n M j k r12 && matGet n M k j (PotRel.invIdx r12) &&
            matGet n M j l r13 && matGet n M l j (PotRel.invIdx r13) &&
            matGet n M k l r23 && matGet n M l k (PotRel.invIdx r23)

/-- Exact equivalence between `ext4At` and local 4-consistency on `{i, j, k, l}`. -/
public theorem ext4At_iff (n : ℕ) (M : List Bool) (i j k l : Fin n) (r : PotRel) :
    ext4At n M i.val j.val k.val l.val r.toIdx = true ↔
      ∃ g : RelNet ({i, j, k, l} : Set (Fin n)), IsConsistentRelNet g ∧
        (∀ u v, g u v ∈ matToMrn n M u.1 v.1) ∧
        g ⟨i, by simp⟩ ⟨j, by simp⟩ = r := by
  unfold ext4At
  simp only [List.any_eq_true, PotRel.mem_allRelIdxs_iff, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r02, hr02, r03, hr03, r12, hr12, r13, hr13, r23, hr23, hcond⟩
    have ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hij_eq, hik_eq⟩, hil_eq⟩, hjk_eq⟩, hjl_eq⟩, hkl_eq⟩, hquad⟩,
      hmii⟩, hmjj⟩, hmkk⟩, hmll⟩, hm01⟩, hm10⟩, hm02⟩, hm20⟩, hm03⟩, hm30⟩,
      hm12⟩, hm21⟩, hm13⟩, hm31⟩, hm23⟩, hm32⟩ := hcond
    let p02 := PotRel.ofIdx r02; let p03 := PotRel.ofIdx r03
    let p12 := PotRel.ofIdx r12; let p13 := PotRel.ofIdx r13; let p23 := PotRel.ofIdx r23
    have hq' : IsConsistentRelNet (rel4 r p02 p03 p12 p13 p23) := by
      rw [← quadConsistent4_iff]
      simpa [p02, p03, p12, p13, p23, PotRel.toIdx_ofIdx hr02, PotRel.toIdx_ofIdx hr03,
        PotRel.toIdx_ofIdx hr12, PotRel.toIdx_ofIdx hr13, PotRel.toIdx_ofIdx hr23] using hquad
    rcases hq' with ⟨S, PS, φ, hφ⟩
    let elem : Fin 4 → ({i, j, k, l} : Set (Fin n)) := fun a =>
      if a = 0 then ⟨i, by simp⟩ else if a = 1 then ⟨j, by simp⟩
      else if a = 2 then ⟨k, by simp⟩ else ⟨l, by simp⟩
    have hφ_eq : ∀ a b : Fin 4, (elem a).1 = (elem b).1 → φ a = φ b := by
      intro a b hab
      have hrel_eq : rel4 r p02 p03 p12 p13 p23 a b = .eq := by
        have h1 : ∀ c d : Fin 4, (elem c).1 = (elem d).1 → c.val < d.val →
            rel4 r p02 p03 p12 p13 p23 c d = .eq := by
          intro c d hcd hlt
          fin_cases c <;> fin_cases d <;>
            simp only [elem, rel4, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
              and_self, and_false, false_and] at hcd ⊢
          all_goals first
            | exact absurd hlt (by decide)
            | (rw [congrArg Fin.val hcd] at hij_eq; simp only [↓reduceIte, beq_iff_eq] at hij_eq
               exact PotRel.toIdx_eq_three_iff r |>.mp hij_eq)
            | (rw [congrArg Fin.val hcd] at hik_eq; simp only [↓reduceIte, beq_iff_eq] at hik_eq
               simp [p02, hik_eq, PotRel.ofIdx_three])
            | (rw [congrArg Fin.val hcd] at hil_eq; simp only [↓reduceIte, beq_iff_eq] at hil_eq
               simp [p03, hil_eq, PotRel.ofIdx_three])
            | (rw [congrArg Fin.val hcd] at hjk_eq; simp only [↓reduceIte, beq_iff_eq] at hjk_eq
               simp [p12, hjk_eq, PotRel.ofIdx_three])
            | (rw [congrArg Fin.val hcd] at hjl_eq; simp only [↓reduceIte, beq_iff_eq] at hjl_eq
               simp [p13, hjl_eq, PotRel.ofIdx_three])
            | (rw [congrArg Fin.val hcd] at hkl_eq; simp only [↓reduceIte, beq_iff_eq] at hkl_eq
               simp [p23, hkl_eq, PotRel.ofIdx_three])
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact h1 a b hab hlt
        · rw [Fin.ext heq]; simp [rel4]
        · have hba := h1 b a hab.symm hgt
          have hsym := ((isConsistentRelNet_iff _).mp ⟨S, PS, φ, hφ⟩).2.1 b a
          rw [hba] at hsym; exact hsym
      exact (inducedRel_eq_eq_iff PS (φ a) (φ b)).mp (by rw [hφ, hrel_eq])
    let idxOf : ({i, j, k, l} : Set (Fin n)) → Fin 4 := fun u =>
      if u.1 = i then 0 else if u.1 = j then 1 else if u.1 = k then 2 else 3
    have helem_idx : ∀ u : ({i, j, k, l} : Set (Fin n)), (elem (idxOf u)).1 = u.1 := by
      intro u
      have hu : u.1 = i ∨ u.1 = j ∨ u.1 = k ∨ u.1 = l := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using u.2
      dsimp only [idxOf]
      split_ifs with h1 h2 h3 <;> simp only [elem, Fin.reduceEq, ↓reduceIte]
      · exact h1.symm
      · exact h2.symm
      · exact h3.symm
      · exact ((hu.resolve_left h1).resolve_left h2).resolve_left h3 |>.symm
    let g : RelNet ({i, j, k, l} : Set (Fin n)) := fun u v =>
      inducedRel PS (φ (idxOf u)) (φ (idxOf v))
    have hg_elem : ∀ a b : Fin 4, g (elem a) (elem b) = rel4 r p02 p03 p12 p13 p23 a b := by
      intro a b
      dsimp only [g]
      rw [hφ_eq (idxOf (elem a)) a (helem_idx (elem a)),
        hφ_eq (idxOf (elem b)) b (helem_idx (elem b)), hφ]
    refine ⟨g, ⟨S, PS, fun u => φ (idxOf u), fun _ _ => rfl⟩, ?_, ?_⟩
    · intro u v
      rw [mem_matToMrn_iff]
      have hu : u = elem (idxOf u) := Subtype.ext (helem_idx u).symm
      have hv : v = elem (idxOf v) := Subtype.ext (helem_idx v).symm
      have hge : g u v = rel4 r p02 p03 p12 p13 p23 (idxOf u) (idxOf v) := by
        conv_lhs => rw [hu, hv]
        exact hg_elem (idxOf u) (idxOf v)
      have hguv : u.1 = (elem (idxOf u)).1 := (helem_idx u).symm
      have hgv' : v.1 = (elem (idxOf v)).1 := (helem_idx v).symm
      rw [hge, hguv, hgv']
      have hinv4 : ∀ x : ℕ, x < 4 → (PotRel.ofIdx x).inv.toIdx = PotRel.invIdx x := fun x hx => by
        rw [← PotRel.ofIdx_invIdx hx, PotRel.toIdx_ofIdx (PotRel.invIdx_lt_four hx)]
      have hall_m : ∀ a b : Fin 4,
          matGet n M (elem a).1.val (elem b).1.val (rel4 r p02 p03 p12 p13 p23 a b).toIdx =
            true := by
        intro a b
        fin_cases a <;> fin_cases b
        · simpa [elem, rel4, PotRel.toIdx_eq] using hmii
        · simpa [elem, rel4] using hm01
        · simpa [elem, rel4, p02, PotRel.toIdx_ofIdx hr02] using hm02
        · simpa [elem, rel4, p03, PotRel.toIdx_ofIdx hr03] using hm03
        · simpa [elem, rel4, PotRel.invIdx_toIdx] using hm10
        · simpa [elem, rel4, PotRel.toIdx_eq] using hmjj
        · simpa [elem, rel4, p12, PotRel.toIdx_ofIdx hr12] using hm12
        · simpa [elem, rel4, p13, PotRel.toIdx_ofIdx hr13] using hm13
        · simpa [elem, rel4, p02, hinv4 r02 hr02] using hm20
        · simpa [elem, rel4, p12, hinv4 r12 hr12] using hm21
        · simpa [elem, rel4, PotRel.toIdx_eq] using hmkk
        · simpa [elem, rel4, p23, PotRel.toIdx_ofIdx hr23] using hm23
        · simpa [elem, rel4, p03, hinv4 r03 hr03] using hm30
        · simpa [elem, rel4, p13, hinv4 r13 hr13] using hm31
        · simpa [elem, rel4, p23, hinv4 r23 hr23] using hm32
        · simpa [elem, rel4, PotRel.toIdx_eq] using hmll
      exact hall_m (idxOf u) (idxOf v)
    · exact (hg_elem 0 1).trans (by simp [rel4])
  · rintro ⟨g, hg, hgm, hgr⟩
    have hgc := (isConsistentRelNet_iff g).mp hg
    let pi : ({i, j, k, l} : Set (Fin n)) := ⟨i, by simp⟩
    let pj : ({i, j, k, l} : Set (Fin n)) := ⟨j, by simp⟩
    let pk : ({i, j, k, l} : Set (Fin n)) := ⟨k, by simp⟩
    let pl : ({i, j, k, l} : Set (Fin n)) := ⟨l, by simp⟩
    let p02 := g pi pk; let p03 := g pi pl
    let p12 := g pj pk; let p13 := g pj pl; let p23 := g pk pl
    refine ⟨p02.toIdx, p02.toIdx_lt_four, p03.toIdx, p03.toIdx_lt_four,
      p12.toIdx, p12.toIdx_lt_four, p13.toIdx, p13.toIdx_lt_four,
      p23.toIdx, p23.toIdx_lt_four, ?_⟩
    have hm : ∀ u v : ({i, j, k, l} : Set (Fin n)),
        matGet n M u.1.val v.1.val (g u v).toIdx = true :=
      fun u v => (mem_matToMrn_iff n M u.1 v.1 (g u v)).mp (hgm u v)
    have hq : IsConsistentRelNet (rel4 r p02 p03 p12 p13 p23) := by
      rcases hg with ⟨S, PS, φ, hφ⟩
      let elem : Fin 4 → ({i, j, k, l} : Set (Fin n)) := fun a =>
        if a = 0 then pi else if a = 1 then pj else if a = 2 then pk else pl
      refine ⟨S, PS, fun a => φ (elem a), fun a b => ?_⟩
      rw [hφ]
      fin_cases a <;> fin_cases b <;>
        simp only [elem, rel4, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
          and_self, and_false, false_and] <;>
        first
        | exact hgc.1 _
        | exact hgr
        | rfl
        | (rw [hgc.2.1]; exact congrArg PotRel.inv hgr)
        | exact hgc.2.1 _ _
    have hq4 := (quadConsistent4_iff r p02 p03 p12 p13 p23).mpr hq
    have hguard : ∀ (a b : ({i, j, k, l} : Set (Fin n))),
        (if a.1.val = b.1.val then (g a b).toIdx == 3 else true) = true := fun a b => by
      split_ifs with h
      · have hab : a = b := Subtype.ext (Fin.ext h)
        rw [hab, hgc.1]; rfl
      · rfl
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hq4⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa [pi, pj, hgr] using hguard pi pj
    · exact hguard pi pk
    · exact hguard pi pl
    · exact hguard pj pk
    · exact hguard pj pl
    · exact hguard pk pl
    · simpa [PotRel.toIdx_eq, hgc.1] using hm pi pi
    · simpa [PotRel.toIdx_eq, hgc.1] using hm pj pj
    · simpa [PotRel.toIdx_eq, hgc.1] using hm pk pk
    · simpa [PotRel.toIdx_eq, hgc.1] using hm pl pl
    · simpa [pi, pj, hgr] using hm pi pj
    · have h1 := hm pj pi; rwa [hgc.2.1 pi pj, hgr, ← PotRel.invIdx_toIdx] at h1
    · exact hm pi pk
    · have h1 := hm pk pi; rwa [hgc.2.1 pi pk, ← PotRel.invIdx_toIdx] at h1
    · exact hm pi pl
    · have h1 := hm pl pi; rwa [hgc.2.1 pi pl, ← PotRel.invIdx_toIdx] at h1
    · exact hm pj pk
    · have h1 := hm pk pj; rwa [hgc.2.1 pj pk, ← PotRel.invIdx_toIdx] at h1
    · exact hm pj pl
    · have h1 := hm pl pj; rwa [hgc.2.1 pj pl, ← PotRel.invIdx_toIdx] at h1
    · exact hm pk pl
    · have h1 := hm pl pk; rwa [hgc.2.1 pk pl, ← PotRel.invIdx_toIdx] at h1

/-- One sweep of 4-consistency filtering in bit-matrix form. -/
public def fourConsStepMat (n : ℕ) (M : List Bool) : List Bool :=
  buildMat n fun i j r =>
    matGet n M i j r &&
      (if i == j then
        r == 3 &&
          (List.range n).all fun b =>
            (List.range n).all fun c =>
              (List.range n).all fun d =>
                allRelIdxs.any fun rbc => ext4At n M b c d i rbc
      else
        (List.range n).all fun k =>
          (List.range n).all fun l => ext4At n M i j k l r)

/-- Exact agreement between `fourConsStepMat` and `fourConsistentStep`. -/
public theorem matToMrn_fourConsStepMat (n : ℕ) (M : List Bool) :
    matToMrn n (fourConsStepMat n M) = fourConsistentStep (matToMrn n M) := by
  funext i j; ext r
  rw [mem_matToMrn_iff, mem_fourConsistentStep_iff, mem_matToMrn_iff]
  unfold fourConsStepMat
  rw [matGet_buildMat _ _ i.isLt j.isLt r.toIdx_lt_four]
  simp only [Bool.and_eq_true]
  refine and_congr_right fun _ => ?_
  by_cases hij : i = j
  · subst hij
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range, List.any_eq_true, PotRel.mem_allRelIdxs_iff]
    constructor
    · rintro ⟨hr3, hall⟩ a b c d hi_mem _
      have hr_eq : r = .eq := (PotRel.toIdx_eq_three_iff r).mp hr3
      subst hr_eq
      have hset : ∃ u v w : Fin n, ({a, b, c, d} : Set (Fin n)) = {u, v, w, i} := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem
        rcases hi_mem with rfl | rfl | rfl | rfl
        · exact ⟨b, c, d, by ext x; simp [or_comm, or_left_comm]⟩
        · exact ⟨a, c, d, by ext x; simp [or_comm, or_left_comm]⟩
        · exact ⟨a, b, d, by ext x; simp [or_comm, or_left_comm]⟩
        · exact ⟨a, b, c, by ext x; simp⟩
      rcases hset with ⟨u, v, w, hset⟩
      obtain ⟨rbc, hrbc, hext⟩ := hall u.val u.isLt v.val v.isLt w.val w.isLt
      have hrbc' : (PotRel.ofIdx rbc).toIdx = rbc := PotRel.toIdx_ofIdx hrbc
      rw [← hrbc'] at hext
      obtain ⟨g, hg, hgm, _⟩ := (ext4At_iff n M u v w i (PotRel.ofIdx rbc)).mp hext
      have hgc := (isConsistentRelNet_iff g).mp hg
      have hmap : ∀ x : ({a, b, c, d} : Set (Fin n)), x.1 ∈ ({u, v, w, i} : Set (Fin n)) :=
        fun x => hset ▸ x.2
      refine ⟨fun x y => g ⟨x.1, hmap x⟩ ⟨y.1, hmap y⟩, ?_, fun x y => hgm _ _,
        hgc.1 ⟨i, by simp⟩⟩
      rcases hg with ⟨S, PS, φ, hφ⟩
      exact ⟨S, PS, fun x => φ ⟨x.1, hmap x⟩, fun x y => hφ _ _⟩
    · intro hall
      refine ⟨?_, fun b hb c hc d hd => ?_⟩
      · obtain ⟨g, hg, _, hgr⟩ := hall i i i i (by simp) (by simp)
        rw [← hgr, ((isConsistentRelNet_iff g).mp hg).1]; rfl
      · let bf : Fin n := ⟨b, hb⟩; let cf : Fin n := ⟨c, hc⟩; let df : Fin n := ⟨d, hd⟩
        obtain ⟨g, hg, hgm, _⟩ := hall bf cf df i (by simp) (by simp)
        refine ⟨(g ⟨bf, by simp⟩ ⟨cf, by simp⟩).toIdx, (g _ _).toIdx_lt_four, ?_⟩
        exact (ext4At_iff n M bf cf df i _).mpr ⟨g, hg, hgm, rfl⟩
  · have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range]
    constructor
    · intro hall a b c d hi_mem hj_mem
      have hset : ∃ k l : Fin n, ({a, b, c, d} : Set (Fin n)) = {i, j, k, l} := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem hj_mem
        rcases hi_mem with rfl | rfl | rfl | rfl <;> rcases hj_mem with rfl | rfl | rfl | rfl
        · exact absurd rfl hij
        · exact ⟨c, d, by ext x; simp⟩
        · exact ⟨b, d, by ext x; simp [or_left_comm]⟩
        · exact ⟨b, c, by ext x; simp [or_comm, or_left_comm]⟩
        · exact ⟨c, d, by ext x; simp [or_left_comm]⟩
        · exact absurd rfl hij
        · exact ⟨a, d, by ext x; simp [or_left_comm]⟩
        · exact ⟨a, c, by ext x; simp [or_comm, or_left_comm]⟩
        · exact ⟨b, d, by ext x; simp [or_left_comm]⟩
        · exact ⟨a, d, by ext x; simp [or_left_comm]⟩
        · exact absurd rfl hij
        · exact ⟨a, b, by ext x; simp [or_comm, or_left_comm]⟩
        · exact ⟨b, c, by ext x; simp [or_comm, or_left_comm]⟩
        · exact ⟨a, c, by ext x; simp [or_comm, or_left_comm]⟩
        · exact ⟨a, b, by ext x; simp [or_comm, or_left_comm]⟩
        · exact absurd rfl hij
      rcases hset with ⟨k, l, hset⟩
      obtain ⟨g, hg, hgm, hgr⟩ := (ext4At_iff n M i j k l r).mp (hall k.val k.isLt l.val l.isLt)
      have hmap : ∀ x : ({a, b, c, d} : Set (Fin n)), x.1 ∈ ({i, j, k, l} : Set (Fin n)) :=
        fun x => hset ▸ x.2
      refine ⟨fun x y => g ⟨x.1, hmap x⟩ ⟨y.1, hmap y⟩, ?_, fun x y => hgm _ _, hgr⟩
      rcases hg with ⟨S, PS, φ, hφ⟩
      exact ⟨S, PS, fun x => φ ⟨x.1, hmap x⟩, fun x y => hφ _ _⟩
    · intro hall k hk l hl
      let kf : Fin n := ⟨k, hk⟩; let lf : Fin n := ⟨l, hl⟩
      exact (ext4At_iff n M i j kf lf r).mpr (hall i j kf lf (by simp) (by simp))

/-- Bit-matrix 4-consistency closure (`4 * n * n` sweeps). -/
public def fourConsClosureMat (n : ℕ) (M : List Bool) : List Bool :=
  (fourConsStepMat n)^[4 * n * n] M

/-- Exact agreement between `fourConsClosureMat` and `fourConsistentClosure`. -/
public theorem matToMrn_fourConsClosureMat (n : ℕ) (M : List Bool) :
    matToMrn n (fourConsClosureMat n M) = fourConsistentClosure (matToMrn n M) := by
  rw [fourConsClosureMat, fourConsistentClosure_eq_iterate]
  have hiter : ∀ k, matToMrn n ((fourConsStepMat n)^[k] M) =
      fourConsistentStep^[k] (matToMrn n M) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        matToMrn_fourConsStepMat, ih]
  simpa [Fintype.card_fin] using hiter (4 * n * n)

/-- `quadConsistent4` is computable in polynomial time. -/
public theorem computableInPolyTime_quadConsistent4 :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        quadConsistent4 p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        encUnary) encBool := by
  unfold quadConsistent4
  let encP := encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
    encUnary) encUnary
  have hidP : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p) encP encP :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h01 : ComputableInPolyTime (fun p => p.1.1.1.1.1) encP encUnary :=
    hidP.fst'.fst'.fst'.fst'.fst'
  have h02 : ComputableInPolyTime (fun p => p.1.1.1.1.2) encP encUnary :=
    hidP.fst'.fst'.fst'.fst'.snd'
  have h03 : ComputableInPolyTime (fun p => p.1.1.1.2) encP encUnary :=
    hidP.fst'.fst'.fst'.snd'
  have h12 : ComputableInPolyTime (fun p => p.1.1.2) encP encUnary := hidP.fst'.fst'.snd'
  have h13 : ComputableInPolyTime (fun p => p.1.2) encP encUnary := hidP.fst'.snd'
  have h23 : ComputableInPolyTime (fun p => p.2) encP encUnary := hidP.snd'
  have t1 := computableInPolyTime_triConsistent3.comp ((h01.prod h02).prod h12)
  have t2 := computableInPolyTime_triConsistent3.comp ((h01.prod h03).prod h13)
  have t3 := computableInPolyTime_triConsistent3.comp ((h02.prod h03).prod h23)
  have t4 := computableInPolyTime_triConsistent3.comp ((h12.prod h13).prod h23)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (t1.prod t2)).prod t3)).prod t4)

/-- `ext4At` is computable in polynomial time. -/
public theorem computableInPolyTime_ext4At :
    ComputableInPolyTime
      (fun q : (((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        ext4At q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary encBits) encUnary) encUnary)
        encUnary) encUnary) encUnary) encBool := by
  unfold ext4At
  let enc0 := encPair (encPair (encPair (encPair (encPair (encPair encUnary encBits) encUnary)
    encUnary) encUnary) encUnary) encUnary
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encUnary
  let enc3 := encPair enc2 encUnary
  let enc4 := encPair enc3 encUnary
  let encS := encPair enc4 encUnary
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.const (encIn := enc0) (encOut := encList encUnary) allRelIdxs) ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.const (encIn := enc1) (encOut := encList encUnary) allRelIdxs) ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.const (encIn := enc2) (encOut := encList encUnary) allRelIdxs) ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.const (encIn := enc3) (encOut := encList encUnary) allRelIdxs) ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.const (encIn := enc4) (encOut := encList encUnary) allRelIdxs) ?_
  have hidS : ComputableInPolyTime
      (fun p : (((((((((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => p)
      encS encS := ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.1.1.1.1.1) encS encUnary :=
    hidS.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have hM : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.1.1.1.1.2) encS encBits :=
    hidS.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hi : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.1.1.1.2) encS encUnary :=
    hidS.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hj : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.1.1.2) encS encUnary :=
    hidS.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hk : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.1.2) encS encUnary :=
    hidS.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hl : ComputableInPolyTime (fun p => p.1.1.1.1.1.1.2) encS encUnary :=
    hidS.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hr : ComputableInPolyTime (fun p => p.1.1.1.1.1.2) encS encUnary :=
    hidS.fst'.fst'.fst'.fst'.fst'.snd'
  have hr02 : ComputableInPolyTime (fun p => p.1.1.1.1.2) encS encUnary :=
    hidS.fst'.fst'.fst'.fst'.snd'
  have hr03 : ComputableInPolyTime (fun p => p.1.1.1.2) encS encUnary := hidS.fst'.fst'.fst'.snd'
  have hr12 : ComputableInPolyTime (fun p => p.1.1.2) encS encUnary := hidS.fst'.fst'.snd'
  have hr13 : ComputableInPolyTime (fun p => p.1.2) encS encUnary := hidS.fst'.snd'
  have hr23 : ComputableInPolyTime (fun p => p.2) encS encUnary := hidS.snd'
  have hinv : ∀ {f : _ → ℕ}, ComputableInPolyTime f encS encUnary →
      ComputableInPolyTime (fun p => PotRel.invIdx (f p)) encS encUnary :=
    fun hf => computableInPolyTime_potRel_invIdx hf
  have g1 := (hi.beq hj).ite (hr.beq (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const true)
  have g2 := (hi.beq hk).ite (hr02.beq (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const true)
  have g3 := (hi.beq hl).ite (hr03.beq (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const true)
  have g4 := (hj.beq hk).ite (hr12.beq (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const true)
  have g5 := (hj.beq hl).ite (hr13.beq (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const true)
  have g6 := (hk.beq hl).ite (hr23.beq (ComputableInPolyTime.const 3))
    (ComputableInPolyTime.const true)
  have hq := computableInPolyTime_quadConsistent4.comp
    (((((hr.prod hr02).prod hr03).prod hr12).prod hr13).prod hr23)
  have m1 := computableInPolyTime_matGet hn hM hi hi (ComputableInPolyTime.const 3)
  have m2 := computableInPolyTime_matGet hn hM hj hj (ComputableInPolyTime.const 3)
  have m3 := computableInPolyTime_matGet hn hM hk hk (ComputableInPolyTime.const 3)
  have m4 := computableInPolyTime_matGet hn hM hl hl (ComputableInPolyTime.const 3)
  have m5 := computableInPolyTime_matGet hn hM hi hj hr
  have m6 := computableInPolyTime_matGet hn hM hj hi (hinv hr)
  have m7 := computableInPolyTime_matGet hn hM hi hk hr02
  have m8 := computableInPolyTime_matGet hn hM hk hi (hinv hr02)
  have m9 := computableInPolyTime_matGet hn hM hi hl hr03
  have m10 := computableInPolyTime_matGet hn hM hl hi (hinv hr03)
  have m11 := computableInPolyTime_matGet hn hM hj hk hr12
  have m12 := computableInPolyTime_matGet hn hM hk hj (hinv hr12)
  have m13 := computableInPolyTime_matGet hn hM hj hl hr13
  have m14 := computableInPolyTime_matGet hn hM hl hj (hinv hr13)
  have m15 := computableInPolyTime_matGet hn hM hk hl hr23
  have m16 := computableInPolyTime_matGet hn hM hl hk (hinv hr23)
  have b_and := ComputableInPolyTime.bool_and
  exact b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp
    ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp
    ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp
    ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp
      (g1.prod g2)).prod g3)).prod g4)).prod g5)).prod g6)).prod hq)).prod m1)).prod
      m2)).prod m3)).prod m4)).prod m5)).prod m6)).prod m7)).prod m8)).prod m9)).prod
      m10)).prod m11)).prod m12)).prod m13)).prod m14)).prod m15)).prod m16)

/-- `fourConsStepMat` is computable in polynomial time. -/
public theorem computableInPolyTime_fourConsStepMat :
    ComputableInPolyTime (fun p : ℕ × List Bool => fourConsStepMat p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold fourConsStepMat
  refine computableInPolyTime_buildMat (by fun_prop) ?_
  let encQ := encPair (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encUnary
  have hidQ : ComputableInPolyTime (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ => q) encQ encQ :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun q => q.1.1.1.1) encQ encUnary := hidQ.fst'.fst'.fst'.fst'
  have hM : ComputableInPolyTime (fun q => q.1.1.1.2) encQ encBits := hidQ.fst'.fst'.fst'.snd'
  have hi : ComputableInPolyTime (fun q => q.1.1.2) encQ encUnary := hidQ.fst'.fst'.snd'
  have hj : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := hidQ.fst'.snd'
  have hr : ComputableInPolyTime (fun q => q.2) encQ encUnary := hidQ.snd'
  have hget := computableInPolyTime_matGet hn hM hi hj hr
  have hbranch_eq : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ =>
        q.2 == 3 && (List.range q.1.1.1.1).all fun b =>
          (List.range q.1.1.1.1).all fun c =>
            (List.range q.1.1.1.1).all fun d =>
              allRelIdxs.any fun rbc => ext4At q.1.1.1.1 q.1.1.1.2 b c d q.1.1.2 rbc)
      encQ encBool := by
    have hall : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ =>
          (List.range q.1.1.1.1).all fun b =>
            (List.range q.1.1.1.1).all fun c =>
              (List.range q.1.1.1.1).all fun d =>
                allRelIdxs.any fun rbc => ext4At q.1.1.1.1 q.1.1.1.2 b c d q.1.1.2 rbc)
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn) ?_
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.unary_range' (hn.comp (by fun_prop))) ?_
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.unary_range' (hn.comp (by fun_prop))) ?_
      let enc3 := encPair (encPair (encPair encQ encUnary) encUnary) encUnary
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.const (encIn := enc3) (encOut := encList encUnary) allRelIdxs) ?_
      let encT := encPair enc3 encUnary
      have hidT : ComputableInPolyTime
          (fun t : (((((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => t) encT encT :=
        ComputableInPolyTime.of_eq fun _ => rfl
      have ha : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.1.1) encT encUnary :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
      have hb : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.1.2) encT encBits :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
      have hc : ComputableInPolyTime (fun t => t.1.1.1.2) encT encUnary :=
        hidT.fst'.fst'.fst'.snd'
      have hd : ComputableInPolyTime (fun t => t.1.1.2) encT encUnary := hidT.fst'.fst'.snd'
      have he : ComputableInPolyTime (fun t => t.1.2) encT encUnary := hidT.fst'.snd'
      have hf : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.2) encT encUnary :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.snd'
      have hg : ComputableInPolyTime (fun t => t.2) encT encUnary := hidT.snd'
      exact (computableInPolyTime_ext4At.comp
        ((((((ha.prod hb).prod hc).prod hd).prod he).prod hf).prod hg)).of_enc_eq fun _ =>
          congrArg encBool rfl
    exact ComputableInPolyTime.bool_and.comp ((hr.beq (ComputableInPolyTime.const 3)).prod hall)
  have hbranch_ne : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.1.1).all fun k =>
          (List.range q.1.1.1.1).all fun l =>
            ext4At q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 k l q.2) encQ encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn) ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.unary_range' (hn.comp (by fun_prop))) ?_
    let encR := encPair (encPair encQ encUnary) encUnary
    have hidR : ComputableInPolyTime
        (fun t : (((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => t) encR encR :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have ha : ComputableInPolyTime (fun t => t.1.1.1.1.1.1) encR encUnary :=
      hidR.fst'.fst'.fst'.fst'.fst'.fst'
    have hb : ComputableInPolyTime (fun t => t.1.1.1.1.1.2) encR encBits :=
      hidR.fst'.fst'.fst'.fst'.fst'.snd'
    have hc : ComputableInPolyTime (fun t => t.1.1.1.1.2) encR encUnary :=
      hidR.fst'.fst'.fst'.fst'.snd'
    have hd : ComputableInPolyTime (fun t => t.1.1.1.2) encR encUnary :=
      hidR.fst'.fst'.fst'.snd'
    have he : ComputableInPolyTime (fun t => t.1.2) encR encUnary := hidR.fst'.snd'
    have hf : ComputableInPolyTime (fun t => t.2) encR encUnary := hidR.snd'
    have hg : ComputableInPolyTime (fun t => t.1.1.2) encR encUnary := hidR.fst'.fst'.snd'
    exact (computableInPolyTime_ext4At.comp
      ((((((ha.prod hb).prod hc).prod hd).prod he).prod hf).prod hg)).of_enc_eq fun _ =>
        congrArg encBool rfl
  exact ComputableInPolyTime.bool_and.comp (hget.prod ((hi.beq hj).ite hbranch_eq hbranch_ne))

/-- `fourConsClosureMat` is computable in polynomial time. -/
public theorem computableInPolyTime_fourConsClosureMat :
    ComputableInPolyTime (fun p : ℕ × List Bool => fourConsClosureMat p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let encP := encPair encUnary encBits
  have hidP : ComputableInPolyTime (fun p : ℕ × List Bool => p) encP encP :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := hidP.fst'
  have hM : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits := hidP.snd'
  have hcount : ComputableInPolyTime (fun p : ℕ × List Bool => 4 * p.1 * p.1) encP encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hn) hn
  let encQ := encPair encP encBits
  have hidQ : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q) encQ encQ :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => fourConsStepMat q.1.1 q.2) encQ encBits :=
    (computableInPolyTime_fourConsStepMat.comp (hidQ.fst'.fst'.prod hidQ.snd')).of_enc_eq
      fun _ => congrArg encBits rfl
  have hiter := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (step := fun p => fourConsStepMat p.1) hcount hM hstep
    (growth := fun p => 4 * p.1 * p.1) ⟨hcount.polyBounded, fun p _ => by
      simp only [encBits_apply, buildMat_length, fourConsStepMat]
      omega⟩
  exact hiter.of_enc_eq fun _ => congrArg encBits rfl


end Papers.arxiv_2305_15917
