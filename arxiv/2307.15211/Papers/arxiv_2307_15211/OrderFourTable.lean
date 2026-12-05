module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Chmutov, "Partial-dual genus
   polynomial as a weight system", arXiv:2307.15211, https://arxiv.org/abs/2307.15211, DOI:
   https://doi.org/10.46298/cm.11709. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15211/README.md.
-/

public import Papers.arxiv_2307_15211.SmallOrders
public import Papers.arxiv_2307_15211.MainResult

import PaperLib.Combinatorics.RibbonGraph.ComputableGenus
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Order-4 Chord Diagrams, Partial-Dual Genus Polynomials, and the Vassiliev Space `A₄`

Formalization of the order-`4` chord diagram table (`arXiv:2307.15211`, Section 3):
1. All `18` matchings `d4_1Matching .. d4_18Matching` and chord diagrams `d4_1 .. d4_18`, with
   distinctness, completeness, and `Fintype.card (ChordDiagram 4) = 18`.
2. Sorted interlace sequences `interlaceSorted` and connected-sum decompositions `d4_7 .. d4_18`.
3. Partial-dual genus polynomials for all `18` diagrams and formal disproofs of the
   four printed `4(2 + z)` typos (`d4_9`, `d4_10`, `d4_14`, `d4_17`).
4. All `12` `(4T)` relations, `WeightSystem 4 (Fin 6 → R)`, `vassilievBasis4`, and
   `Module.finrank ℚ (VassilievModule 4 ℚ) = 6`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_15211

open PaperLib Combinatorics TauCeti

/-! ### 1. The 18 matchings and chord diagrams of order 4 -/

/-- Order-`4` matching `(0, 4)(1, 5)(2, 6)(3, 7)`. -/
def d4_1Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 3 7) (by decide) (by decide)
/-- Underlying permutation of `d4_1Matching`. -/
@[simp] theorem d4_1Matching_val : d4_1Matching.val =
    Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 3 7 := by simp [d4_1Matching]
/-- Order-`4` matching `(0, 3)(1, 6)(2, 5)(4, 7)`. -/
def d4_2Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 3 * Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 4 7) (by decide) (by decide)
/-- Underlying permutation of `d4_2Matching`. -/
@[simp] theorem d4_2Matching_val : d4_2Matching.val =
    Equiv.swap 0 3 * Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 4 7 := by simp [d4_2Matching]
/-- Order-`4` matching `(0, 4)(1, 6)(2, 5)(3, 7)`. -/
def d4_3Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 4 * Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 3 7) (by decide) (by decide)
/-- Underlying permutation of `d4_3Matching`. -/
@[simp] theorem d4_3Matching_val : d4_3Matching.val =
    Equiv.swap 0 4 * Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 3 7 := by simp [d4_3Matching]
/-- Order-`4` matching `(0, 6)(1, 5)(2, 4)(3, 7)`. -/
def d4_4Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 6 * Equiv.swap 1 5 * Equiv.swap 2 4 * Equiv.swap 3 7) (by decide) (by decide)
/-- Underlying permutation of `d4_4Matching`. -/
@[simp] theorem d4_4Matching_val : d4_4Matching.val =
    Equiv.swap 0 6 * Equiv.swap 1 5 * Equiv.swap 2 4 * Equiv.swap 3 7 := by simp [d4_4Matching]
/-- Order-`4` matching `(0, 6)(1, 4)(2, 5)(3, 7)`. -/
def d4_5Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 6 * Equiv.swap 1 4 * Equiv.swap 2 5 * Equiv.swap 3 7) (by decide) (by decide)
/-- Underlying permutation of `d4_5Matching`. -/
@[simp] theorem d4_5Matching_val : d4_5Matching.val =
    Equiv.swap 0 6 * Equiv.swap 1 4 * Equiv.swap 2 5 * Equiv.swap 3 7 := by simp [d4_5Matching]
/-- Order-`4` matching `(0, 5)(1, 3)(2, 7)(4, 6)`. -/
def d4_6Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 7 * Equiv.swap 4 6) (by decide) (by decide)
/-- Underlying permutation of `d4_6Matching`. -/
@[simp] theorem d4_6Matching_val : d4_6Matching.val =
    Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 7 * Equiv.swap 4 6 := by simp [d4_6Matching]
/-- Order-`4` matching `(0, 2)(1, 3)(4, 6)(5, 7)`. -/
def d4_7Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 6 * Equiv.swap 5 7) (by decide) (by decide)
/-- Underlying permutation of `d4_7Matching`. -/
@[simp] theorem d4_7Matching_val : d4_7Matching.val =
    Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 6 * Equiv.swap 5 7 := by simp [d4_7Matching]
/-- Order-`4` matching `(0, 7)(1, 6)(2, 5)(3, 4)`. -/
def d4_8Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 7 * Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 3 4) (by decide) (by decide)
/-- Underlying permutation of `d4_8Matching`. -/
@[simp] theorem d4_8Matching_val : d4_8Matching.val =
    Equiv.swap 0 7 * Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 3 4 := by simp [d4_8Matching]
/-- Order-`4` matching `(0, 7)(1, 6)(2, 4)(3, 5)`. -/
def d4_9Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 7 * Equiv.swap 1 6 * Equiv.swap 2 4 * Equiv.swap 3 5) (by decide) (by decide)
/-- Underlying permutation of `d4_9Matching`. -/
@[simp] theorem d4_9Matching_val : d4_9Matching.val =
    Equiv.swap 0 7 * Equiv.swap 1 6 * Equiv.swap 2 4 * Equiv.swap 3 5 := by simp [d4_9Matching]
/-- Order-`4` matching `(0, 7)(1, 5)(2, 6)(3, 4)`. -/
def d4_10Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 7 * Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 3 4) (by decide) (by decide)
/-- Underlying permutation of `d4_10Matching`. -/
@[simp] theorem d4_10Matching_val : d4_10Matching.val =
    Equiv.swap 0 7 * Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 3 4 := by simp [d4_10Matching]
/-- Order-`4` matching `(0, 6)(1, 5)(2, 7)(3, 4)`. -/
def d4_11Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 6 * Equiv.swap 1 5 * Equiv.swap 2 7 * Equiv.swap 3 4) (by decide) (by decide)
/-- Underlying permutation of `d4_11Matching`. -/
@[simp] theorem d4_11Matching_val : d4_11Matching.val =
    Equiv.swap 0 6 * Equiv.swap 1 5 * Equiv.swap 2 7 * Equiv.swap 3 4 := by simp [d4_11Matching]
/-- Order-`4` matching `(0, 5)(1, 7)(2, 6)(3, 4)`. -/
def d4_12Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 5 * Equiv.swap 1 7 * Equiv.swap 2 6 * Equiv.swap 3 4) (by decide) (by decide)
/-- Underlying permutation of `d4_12Matching`. -/
@[simp] theorem d4_12Matching_val : d4_12Matching.val =
    Equiv.swap 0 5 * Equiv.swap 1 7 * Equiv.swap 2 6 * Equiv.swap 3 4 := by simp [d4_12Matching]
/-- Order-`4` matching `(0, 5)(1, 6)(2, 7)(3, 4)`. -/
def d4_13Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 5 * Equiv.swap 1 6 * Equiv.swap 2 7 * Equiv.swap 3 4) (by decide) (by decide)
/-- Underlying permutation of `d4_13Matching`. -/
@[simp] theorem d4_13Matching_val : d4_13Matching.val =
    Equiv.swap 0 5 * Equiv.swap 1 6 * Equiv.swap 2 7 * Equiv.swap 3 4 := by simp [d4_13Matching]
/-- Order-`4` matching `(0, 1)(2, 6)(3, 4)(5, 7)`. -/
def d4_14Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 1 * Equiv.swap 2 6 * Equiv.swap 3 4 * Equiv.swap 5 7) (by decide) (by decide)
/-- Underlying permutation of `d4_14Matching`. -/
@[simp] theorem d4_14Matching_val : d4_14Matching.val =
    Equiv.swap 0 1 * Equiv.swap 2 6 * Equiv.swap 3 4 * Equiv.swap 5 7 := by simp [d4_14Matching]
/-- Order-`4` matching `(0, 7)(1, 3)(2, 5)(4, 6)`. -/
def d4_15Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 7 * Equiv.swap 1 3 * Equiv.swap 2 5 * Equiv.swap 4 6) (by decide) (by decide)
/-- Underlying permutation of `d4_15Matching`. -/
@[simp] theorem d4_15Matching_val : d4_15Matching.val =
    Equiv.swap 0 7 * Equiv.swap 1 3 * Equiv.swap 2 5 * Equiv.swap 4 6 := by simp [d4_15Matching]
/-- Order-`4` matching `(0, 1)(2, 5)(3, 4)(6, 7)`. -/
def d4_16Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 4 * Equiv.swap 6 7) (by decide) (by decide)
/-- Underlying permutation of `d4_16Matching`. -/
@[simp] theorem d4_16Matching_val : d4_16Matching.val =
    Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 4 * Equiv.swap 6 7 := by simp [d4_16Matching]
/-- Order-`4` matching `(0, 1)(2, 4)(3, 5)(6, 7)`. -/
def d4_17Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 5 * Equiv.swap 6 7) (by decide) (by decide)
/-- Underlying permutation of `d4_17Matching`. -/
@[simp] theorem d4_17Matching_val : d4_17Matching.val =
    Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 5 * Equiv.swap 6 7 := by simp [d4_17Matching]
/-- Order-`4` matching `(0, 1)(2, 3)(4, 5)(6, 7)`. -/
def d4_18Matching : PerfectMatching (Fin 8) := PerfectMatching.mk
  (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7) (by decide) (by decide)
/-- Underlying permutation of `d4_18Matching`. -/
@[simp] theorem d4_18Matching_val : d4_18Matching.val =
    Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7 := by simp [d4_18Matching]

/-- First chord diagram of order `4`. -/
def d4_1 : ChordDiagram 4 := ChordDiagram.mk d4_1Matching
/-- Second chord diagram of order `4`. -/
def d4_2 : ChordDiagram 4 := ChordDiagram.mk d4_2Matching
/-- Third chord diagram of order `4` (basis element). -/
def d4_3 : ChordDiagram 4 := ChordDiagram.mk d4_3Matching
/-- Fourth chord diagram of order `4`. -/
def d4_4 : ChordDiagram 4 := ChordDiagram.mk d4_4Matching
/-- Fifth chord diagram of order `4`. -/
def d4_5 : ChordDiagram 4 := ChordDiagram.mk d4_5Matching
/-- Sixth chord diagram of order `4` (basis element). -/
def d4_6 : ChordDiagram 4 := ChordDiagram.mk d4_6Matching
/-- Seventh chord diagram of order `4` (basis element). -/
def d4_7 : ChordDiagram 4 := ChordDiagram.mk d4_7Matching
/-- Eighth chord diagram of order `4`. -/
def d4_8 : ChordDiagram 4 := ChordDiagram.mk d4_8Matching
/-- Ninth chord diagram of order `4`. -/
def d4_9 : ChordDiagram 4 := ChordDiagram.mk d4_9Matching
/-- Tenth chord diagram of order `4`. -/
def d4_10 : ChordDiagram 4 := ChordDiagram.mk d4_10Matching
/-- Eleventh chord diagram of order `4`. -/
def d4_11 : ChordDiagram 4 := ChordDiagram.mk d4_11Matching
/-- Twelfth chord diagram of order `4`. -/
def d4_12 : ChordDiagram 4 := ChordDiagram.mk d4_12Matching
/-- Thirteenth chord diagram of order `4`. -/
def d4_13 : ChordDiagram 4 := ChordDiagram.mk d4_13Matching
/-- Fourteenth chord diagram of order `4`. -/
def d4_14 : ChordDiagram 4 := ChordDiagram.mk d4_14Matching
/-- Fifteenth chord diagram of order `4` (basis element). -/
def d4_15 : ChordDiagram 4 := ChordDiagram.mk d4_15Matching
/-- Sixteenth chord diagram of order `4`. -/
def d4_16 : ChordDiagram 4 := ChordDiagram.mk d4_16Matching
/-- Seventeenth chord diagram of order `4` (basis element). -/
def d4_17 : ChordDiagram 4 := ChordDiagram.mk d4_17Matching
/-- Eighteenth chord diagram of order `4` (basis element). -/
def d4_18 : ChordDiagram 4 := ChordDiagram.mk d4_18Matching

/-- Indexed family of the `18` order-`4` matchings. -/
def d4MatchingList (i : Fin 18) : PerfectMatching (Fin 8) :=
  match i.1 with
  | 0 => d4_1Matching   | 1 => d4_2Matching   | 2 => d4_3Matching   | 3 => d4_4Matching
  | 4 => d4_5Matching   | 5 => d4_6Matching   | 6 => d4_7Matching   | 7 => d4_8Matching
  | 8 => d4_9Matching   | 9 => d4_10Matching  | 10 => d4_11Matching | 11 => d4_12Matching
  | 12 => d4_13Matching | 13 => d4_14Matching | 14 => d4_15Matching | 15 => d4_16Matching
  | 16 => d4_17Matching | _ => d4_18Matching

/-- Indexed family of the `18` order-`4` chord diagrams. -/
def d4List (i : Fin 18) : ChordDiagram 4 := ChordDiagram.mk (d4MatchingList i)

private def d4RawFun (i : Fin 18) : Fin 8 → Fin 8 :=
  match i.1 with
  | 0  => ![4, 5, 6, 7, 0, 1, 2, 3] | 1  => ![3, 6, 5, 0, 7, 2, 1, 4]
  | 2  => ![4, 6, 5, 7, 0, 2, 1, 3] | 3  => ![6, 5, 4, 7, 2, 1, 0, 3]
  | 4  => ![6, 4, 5, 7, 1, 2, 0, 3] | 5  => ![5, 3, 7, 1, 6, 0, 4, 2]
  | 6  => ![2, 3, 0, 1, 6, 7, 4, 5] | 7  => ![7, 6, 5, 4, 3, 2, 1, 0]
  | 8  => ![7, 6, 4, 5, 2, 3, 1, 0] | 9  => ![7, 5, 6, 4, 3, 1, 2, 0]
  | 10 => ![6, 5, 7, 4, 3, 1, 0, 2] | 11 => ![5, 7, 6, 4, 3, 0, 2, 1]
  | 12 => ![5, 6, 7, 4, 3, 0, 1, 2] | 13 => ![1, 0, 6, 4, 3, 7, 2, 5]
  | 14 => ![7, 3, 5, 1, 6, 2, 4, 0] | 15 => ![1, 0, 5, 4, 3, 2, 7, 6]
  | 16 => ![1, 0, 4, 5, 2, 3, 7, 6] | _  => ![1, 0, 3, 2, 5, 4, 7, 6]

private theorem d4MatchingList_val (i : Fin 18) (x : Fin 8) :
    (d4MatchingList i).val x = d4RawFun i x := by
  fin_cases i <;> simp only [d4MatchingList, d4RawFun, d4_1Matching_val, d4_2Matching_val,
    d4_3Matching_val, d4_4Matching_val, d4_5Matching_val, d4_6Matching_val, d4_7Matching_val,
    d4_8Matching_val, d4_9Matching_val, d4_10Matching_val, d4_11Matching_val, d4_12Matching_val,
    d4_13Matching_val, d4_14Matching_val, d4_15Matching_val, d4_16Matching_val,
    d4_17Matching_val, d4_18Matching_val] <;> revert x <;> decide

private theorem d4MatchingList_val_fun (i : Fin 18) :
    (d4MatchingList i).val = d4RawFun i := funext (d4MatchingList_val i)

private def shiftCode (f : Fin 8 → Fin 8) (k : Fin 8) : ℕ :=
  let d (i : Fin 8) := (f (i + k) - k).1
  ((((((d 0 * 8 + d 1) * 8 + d 2) * 8 + d 3) * 8 + d 4) * 8 + d 5) * 8 + d 6) * 8 + d 7

private def min8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : ℕ :=
  min (min (min a0 a1) (min a2 a3)) (min (min a4 a5) (min a6 a7))

private def canonCode (f : Fin 8 → Fin 8) : ℕ :=
  min8 (shiftCode f 0) (shiftCode f 1) (shiftCode f 2) (shiftCode f 3)
    (shiftCode f 4) (shiftCode f 5) (shiftCode f 6) (shiftCode f 7)

private theorem canonCode_cyclicShift (p : PerfectMatching (Fin 8)) :
    canonCode p.cyclicShift.val = canonCode p.val := by
  have hshift (k : Fin 8) : shiftCode p.cyclicShift.val k = shiftCode p.val (k + 1) := by
    have hpt (i : Fin 8) :
        (p.cyclicShift.val (i + k) - k).1 = (p.val (i + (k + 1)) - (k + 1)).1 := by
      rw [PerfectMatching.cyclicShift_val_apply_of_neZero, sub_sub, add_comm 1 k, add_assoc]
    simp only [shiftCode, hpt]
  simp only [canonCode, hshift, show (0 : Fin 8) + 1 = 1 from rfl,
    show (1 : Fin 8) + 1 = 2 from rfl, show (2 : Fin 8) + 1 = 3 from rfl,
    show (3 : Fin 8) + 1 = 4 from rfl, show (4 : Fin 8) + 1 = 5 from rfl,
    show (5 : Fin 8) + 1 = 6 from rfl, show (6 : Fin 8) + 1 = 7 from rfl,
    show (7 : Fin 8) + 1 = 0 from rfl, min8]; ac_rfl

private theorem canonCode_eq_of_cyclicEquiv {p q : PerfectMatching (Fin 8)}
    (h : p.CyclicEquiv 4 q) : canonCode p.val = canonCode q.val := by
  obtain ⟨s, hs⟩ := (p.cyclicEquiv_iff 4 q).mp h; subst hs; clear h
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', canonCode_cyclicShift, ih]

private def d4CodeTable (i : Fin 18) : ℕ :=
  match i.1 with
  | 0 => 9924691  | 1 => 8031884  | 2 => 7802452  | 3 => 5536867  | 4 => 5533276  | 5 => 5268445
  | 6 => 4988389  | 7 => 2353946  | 8 => 2350306  | 9 => 2325267  | 10 => 2318036 | 11 => 2292899
  | 12 => 2289308 | 13 => 2258347 | 14 => 2254301 | 15 => 2207660 | 16 => 2207205 | _ => 2206526

private theorem d4CanonCodes_eq (i : Fin 18) : canonCode (d4RawFun i) = d4CodeTable i := by
  revert i; decide

private theorem d4CanonCodes_injective : Function.Injective (fun i ↦ canonCode (d4RawFun i)) := by
  intro a b hab; dsimp only at hab; rw [d4CanonCodes_eq, d4CanonCodes_eq] at hab
  exact (by decide : ∀ x y : Fin 18, d4CodeTable x = d4CodeTable y → x = y) a b hab

/-- All `18` chord diagrams `d4_1 .. d4_18` are pairwise distinct. -/
theorem d4List_injective : Function.Injective d4List := fun i j hij ↦
  d4CanonCodes_injective (by
    have heq := canonCode_eq_of_cyclicEquiv (ChordDiagram.mk_eq_iff.mp hij)
    rwa [d4MatchingList_val_fun, d4MatchingList_val_fun] at heq)

private theorem orbit_disjoint_d4 {i j : Fin 18} (hij : i ≠ j) :
    Disjoint (d4MatchingList i).cyclicShiftOrbit (d4MatchingList j).cyclicShiftOrbit := by
  rw [Finset.disjoint_left]; intro x hxi hxj
  have heq := (canonCode_eq_of_cyclicEquiv hxi).trans (canonCode_eq_of_cyclicEquiv hxj).symm
  rw [d4MatchingList_val_fun, d4MatchingList_val_fun] at heq; exact hij (d4CanonCodes_injective heq)

private def d4StabCount (i : Fin 18) : ℕ :=
  (Finset.univ.filter fun k : Fin 8 ↦ ∀ x : Fin 8, d4RawFun i (x + k) - k = d4RawFun i x).card

private theorem orbit_card_d4 (i : Fin 18) :
    (d4MatchingList i).cyclicShiftOrbit.card = 8 / d4StabCount i := by
  have h := PerfectMatching.card_cyclicShiftOrbit_mul_stabilizer (by decide : 0 < 8)
    (d4MatchingList i)
  have hstab : (Finset.univ.filter fun k : Fin 8 ↦
      (PerfectMatching.cyclicShift^[k.1]) (d4MatchingList i) = d4MatchingList i).card =
      d4StabCount i := by
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine Subtype.ext_iff.trans (Equiv.ext_iff.trans (forall_congr' fun x ↦ ?_))
    rw [PerfectMatching.cyclicShift_iterate_val_apply_of_neZero, d4MatchingList_val,
      d4MatchingList_val, show Fin.ofNat 8 k.1 = k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]
  rw [hstab] at h
  exact Nat.eq_div_of_mul_eq_left ((by decide : ∀ a : Fin 18, 0 < d4StabCount a) i).ne' h

private theorem biUnion_orbits_eq_univ :
    Finset.univ.biUnion (fun i : Fin 18 ↦ (d4MatchingList i).cyclicShiftOrbit) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_biUnion (fun _ _ _ _ hij ↦ orbit_disjoint_d4 hij)]
  have hcard : Fintype.card (PerfectMatching (Fin 8)) = 105 := by
    rw [TauCeti.card_perfectMatching (m := 4) (Fin 8) (by decide)]; decide
  simp only [orbit_card_d4]; rw [(by decide : (∑ i : Fin 18, 8 / d4StabCount i) = 105), hcard]

/-- Completeness: every chord diagram of order `4` equals `d4List i` for some `i : Fin 18`. -/
theorem mem_d4_finset (d : ChordDiagram 4) : ∃ i : Fin 18, d = d4List i := by
  induction d using Quotient.inductionOn with | _ p =>
  rw [← ChordDiagram.mk_def]
  have hp : p ∈ Finset.univ.biUnion (fun i : Fin 18 ↦ (d4MatchingList i).cyclicShiftOrbit) := by
    rw [biUnion_orbits_eq_univ]; exact Finset.mem_univ p
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
  exact ⟨i, ChordDiagram.sound (PerfectMatching.mem_cyclicShiftOrbit_comm.mp hi)⟩

/-- Equivalence `Fin 18 ≃ ChordDiagram 4` via `d4List`. -/
noncomputable def d4Equiv : Fin 18 ≃ ChordDiagram 4 :=
  Equiv.ofBijective d4List ⟨d4List_injective, fun d ↦ let ⟨i, hi⟩ := mem_d4_finset d; ⟨i, hi.symm⟩⟩

/-- There are exactly `18` chord diagrams of order `4`. -/
theorem card_chordDiagram_four : Fintype.card (ChordDiagram 4) = 18 := by
  rw [← Fintype.card_fin 18]; exact (Fintype.card_congr d4Equiv).symm

private def indexOfCanonCode (code : ℕ) : Fin 18 :=
  ((List.finRange 18).find? fun i ↦ d4CodeTable i == code).getD 0

/-- Canonical table index `ChordDiagram 4 → Fin 18`, inverse to `d4List`. -/
def d4Index : ChordDiagram 4 → Fin 18 :=
  Quotient.lift (fun p : PerfectMatching (Fin 8) ↦ indexOfCanonCode (canonCode p.val))
    fun _ _ h ↦ congrArg indexOfCanonCode (canonCode_eq_of_cyclicEquiv h)

/-- Evaluating `d4Index` on `d4List i` returns `i`. -/
@[simp] theorem d4Index_d4List (i : Fin 18) : d4Index (d4List i) = i := by
  rw [d4List]; change indexOfCanonCode (canonCode (d4MatchingList i).val) = i
  rw [d4MatchingList_val_fun, d4CanonCodes_eq]
  exact (by decide : ∀ a : Fin 18, indexOfCanonCode (d4CodeTable a) = a) i

/-- Every chord diagram of order `4` is recovered by `d4List (d4Index d)`. -/
@[simp] theorem d4List_d4Index (d : ChordDiagram 4) : d4List (d4Index d) = d := by
  obtain ⟨i, rfl⟩ := mem_d4_finset d; rw [d4Index_d4List]

/-! ### 2. Interlace sequences and connected-sum decompositions -/

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x] | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private def sortNat : List ℕ → List ℕ
  | [] => [] | x :: xs => insertNat x (sortNat xs)

private def interlaceFun {k : ℕ} (f : Fin (2 * k) → Fin (2 * k)) : List ℕ :=
  let deg (a : Fin (2 * k)) :=
    ((List.finRange (2 * k)).filter fun c ↦
      decide (a < c ∧ c < f a ∧ (f c < a ∨ f a < f c))).length
  sortNat (((List.finRange (2 * k)).filter fun a ↦ decide (a < f a)).map deg)

/-- Sorted interlace sequence (crossing degrees of all `k` chords) of a matching. -/
def interlaceSorted {k : ℕ} (p : PerfectMatching (Fin (2 * k))) : List ℕ :=
  interlaceFun p.val

private def d4InterlaceTable (i : Fin 18) : List ℕ :=
  match i.1 with
  | 0 => [3, 3, 3, 3]  | 1 => [2, 2, 2, 2]  | 2 => [2, 2, 3, 3]  | 3 => [1, 1, 1, 3]
  | 4 => [1, 2, 2, 3]  | 5 => [1, 1, 2, 2]  | 6 => [1, 1, 1, 1]  | 7 => [0, 0, 0, 0]
  | 8 => [0, 0, 1, 1]  | 9 => [0, 0, 1, 1]  | 10 => [0, 1, 1, 2] | 11 => [0, 1, 1, 2]
  | 12 => [0, 2, 2, 2] | 13 => [0, 0, 1, 1] | 14 => [0, 1, 1, 2] | 15 => [0, 0, 0, 0]
  | 16 => [0, 0, 1, 1] | _ => [0, 0, 0, 0]

private theorem d4Match_interlace (i : Fin 18) :
    interlaceSorted (k := 4) (d4MatchingList i) = d4InterlaceTable i := by
  have h : ∀ j : Fin 18, interlaceFun (k := 4) (d4RawFun j) = d4InterlaceTable j := by decide
  simpa [interlaceSorted, d4MatchingList_val_fun] using h i

/-- Interlace sequences of all `18` matchings `d4_1Matching .. d4_18Matching`. -/
theorem interlaceSorted_d4_table :
    interlaceSorted (k := 4) d4_1Matching = [3, 3, 3, 3] ∧
      interlaceSorted (k := 4) d4_2Matching = [2, 2, 2, 2] ∧
      interlaceSorted (k := 4) d4_3Matching = [2, 2, 3, 3] ∧
      interlaceSorted (k := 4) d4_4Matching = [1, 1, 1, 3] ∧
      interlaceSorted (k := 4) d4_5Matching = [1, 2, 2, 3] ∧
      interlaceSorted (k := 4) d4_6Matching = [1, 1, 2, 2] ∧
      interlaceSorted (k := 4) d4_7Matching = [1, 1, 1, 1] ∧
      interlaceSorted (k := 4) d4_8Matching = [0, 0, 0, 0] ∧
      interlaceSorted (k := 4) d4_9Matching = [0, 0, 1, 1] ∧
      interlaceSorted (k := 4) d4_10Matching = [0, 0, 1, 1] ∧
      interlaceSorted (k := 4) d4_11Matching = [0, 1, 1, 2] ∧
      interlaceSorted (k := 4) d4_12Matching = [0, 1, 1, 2] ∧
      interlaceSorted (k := 4) d4_13Matching = [0, 2, 2, 2] ∧
      interlaceSorted (k := 4) d4_14Matching = [0, 0, 1, 1] ∧
      interlaceSorted (k := 4) d4_15Matching = [0, 1, 1, 2] ∧
      interlaceSorted (k := 4) d4_16Matching = [0, 0, 0, 0] ∧
      interlaceSorted (k := 4) d4_17Matching = [0, 0, 1, 1] ∧
      interlaceSorted (k := 4) d4_18Matching = [0, 0, 0, 0] :=
  ⟨d4Match_interlace 0, d4Match_interlace 1, d4Match_interlace 2, d4Match_interlace 3,
   d4Match_interlace 4, d4Match_interlace 5, d4Match_interlace 6, d4Match_interlace 7,
   d4Match_interlace 8, d4Match_interlace 9, d4Match_interlace 10, d4Match_interlace 11,
   d4Match_interlace 12, d4Match_interlace 13, d4Match_interlace 14, d4Match_interlace 15,
   d4Match_interlace 16, d4Match_interlace 17⟩

private theorem mk_eq_cs22 {d : ChordDiagram 4} (i : Fin 18) (s : ℕ) {fq₁ fq₂ : Fin 4 → Fin 4}
    {q₁ q₂ : PerfectMatching (Fin 4)} (hq1 : ∀ y, q₁.val y = fq₁ y)
    (hq2 : ∀ y, q₂.val y = fq₂ y)
    (h : ∀ x : Fin 8, (d4RawFun i (x + Fin.ofNat 8 s) - Fin.ofNat 8 s).1 =
      if hx : x.1 < 4 then (fq₁ ⟨x.1, hx⟩).1 else 4 + (fq₂ ⟨x.1 - 4, by omega⟩).1)
    (hd : d = d4List i := by rfl) :
    d = ChordDiagram.mk (k := 4) (q₁.connectedSum (m := 2) (n := 2) q₂) := by
  have hs : (PerfectMatching.cyclicShift^[s]) (d4MatchingList i) =
      q₁.connectedSum (m := 2) (n := 2) q₂ := by
    refine Subtype.ext (Equiv.ext fun x ↦ Fin.ext ?_)
    rw [PerfectMatching.cyclicShift_iterate_val_apply_of_neZero, d4MatchingList_val]
    have hx := h x; split_ifs at hx with hlt
    · rw [PerfectMatching.connectedSum_val_lt (m := 2) (n := 2) q₁ q₂ ⟨x.1, x.isLt⟩ hlt, hq1]
      exact hx
    · have hge : 2 * 2 ≤ (⟨x.1, x.isLt⟩ : Fin (2 * (2 + 2))).1 := by dsimp only; omega
      rw [PerfectMatching.connectedSum_val_ge (m := 2) (n := 2) q₁ q₂ ⟨x.1, x.isLt⟩ hge, hq2]
      exact hx
  rw [hd, d4List]
  exact hs ▸ ChordDiagram.sound (((d4MatchingList i).cyclicEquiv_iff 4 _).mpr ⟨s, rfl⟩)

private theorem mk_eq_cs31 {d : ChordDiagram 4} (i : Fin 18) (s : ℕ)
    {fq₁ : Fin 6 → Fin 6} {fq₂ : Fin 2 → Fin 2}
    {q₁ : PerfectMatching (Fin 6)} {q₂ : PerfectMatching (Fin 2)}
    (hq1 : ∀ y, q₁.val y = fq₁ y) (hq2 : ∀ y, q₂.val y = fq₂ y)
    (h : ∀ x : Fin 8, (d4RawFun i (x + Fin.ofNat 8 s) - Fin.ofNat 8 s).1 =
      if hx : x.1 < 6 then (fq₁ ⟨x.1, hx⟩).1 else 6 + (fq₂ ⟨x.1 - 6, by omega⟩).1)
    (hd : d = d4List i := by rfl) :
    d = ChordDiagram.mk (k := 4) (q₁.connectedSum (m := 3) (n := 1) q₂) := by
  have hs : (PerfectMatching.cyclicShift^[s]) (d4MatchingList i) =
      q₁.connectedSum (m := 3) (n := 1) q₂ := by
    refine Subtype.ext (Equiv.ext fun x ↦ Fin.ext ?_)
    rw [PerfectMatching.cyclicShift_iterate_val_apply_of_neZero, d4MatchingList_val]
    have hx := h x; split_ifs at hx with hlt
    · rw [PerfectMatching.connectedSum_val_lt (m := 3) (n := 1) q₁ q₂ ⟨x.1, x.isLt⟩ hlt, hq1]
      exact hx
    · have hge : 2 * 3 ≤ (⟨x.1, x.isLt⟩ : Fin (2 * (3 + 1))).1 := by dsimp only; omega
      rw [PerfectMatching.connectedSum_val_ge (m := 3) (n := 1) q₁ q₂ ⟨x.1, x.isLt⟩ hge, hq2]
      exact hx
  rw [hd, d4List]
  exact hs ▸ ChordDiagram.sound (((d4MatchingList i).cyclicEquiv_iff 4 _).mpr ⟨s, rfl⟩)

private theorem shift_val6 {s : ℕ} {q : PerfectMatching (Fin 6)} {fq : Equiv.Perm (Fin 6)}
    (hq : q.val = fq) (y : Fin 6) :
    ((PerfectMatching.cyclicShift^[s]) q).val y = fq (y + Fin.ofNat 6 s) - Fin.ofNat 6 s := by
  rw [PerfectMatching.cyclicShift_iterate_val_apply_of_neZero, hq]

/-- Connected-sum decompositions `d4_7 .. d4_18` into smaller chord diagrams. -/
theorem d4_7_eq_cs : d4_7 =
    ChordDiagram.mk (k := 4) (cd22Matching.connectedSum (m := 2) (n := 2) cd22Matching) :=
  mk_eq_cs22 6 0 (DFunLike.congr_fun cd22Matching_val) (DFunLike.congr_fun cd22Matching_val)
    (by decide)
/-- Connected-sum decomposition of `d4_8` as `cd31 ∨ cd1`. -/
theorem d4_8_eq_cs : d4_8 =
    ChordDiagram.mk (k := 4) (cd31Matching.connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 7 5 (DFunLike.congr_fun cd31Matching_val) (DFunLike.congr_fun cd1Matching_val)
    (by decide)
/-- Connected-sum decomposition of `d4_9` via a cyclic shift of `cd33` and `cd1`. -/
theorem d4_9_eq_cs : d4_9 = ChordDiagram.mk (k := 4)
    (((PerfectMatching.cyclicShift^[3]) cd33Matching).connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 8 1 (shift_val6 cd33Matching_val) (DFunLike.congr_fun cd1Matching_val) (by decide)
/-- Connected-sum decomposition of `d4_10` as `cd33 ∨ cd1`. -/
theorem d4_10_eq_cs : d4_10 =
    ChordDiagram.mk (k := 4) (cd33Matching.connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 9 5 (DFunLike.congr_fun cd33Matching_val) (DFunLike.congr_fun cd1Matching_val)
    (by decide)
/-- Connected-sum decomposition of `d4_11` via a cyclic shift of `cd34` and `cd1`. -/
theorem d4_11_eq_cs : d4_11 = ChordDiagram.mk (k := 4)
    (((PerfectMatching.cyclicShift^[2]) cd34Matching).connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 10 5 (shift_val6 cd34Matching_val) (DFunLike.congr_fun cd1Matching_val) (by decide)
/-- Connected-sum decomposition of `d4_12` via a cyclic shift of `cd34` and `cd1`. -/
theorem d4_12_eq_cs : d4_12 = ChordDiagram.mk (k := 4)
    (((PerfectMatching.cyclicShift^[1]) cd34Matching).connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 11 5 (shift_val6 cd34Matching_val) (DFunLike.congr_fun cd1Matching_val) (by decide)
/-- Connected-sum decomposition of `d4_13` as `cd35 ∨ cd1`. -/
theorem d4_13_eq_cs : d4_13 =
    ChordDiagram.mk (k := 4) (cd35Matching.connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 12 5 (DFunLike.congr_fun cd35Matching_val) (DFunLike.congr_fun cd1Matching_val)
    (by decide)
/-- Connected-sum decomposition of `d4_14` via a cyclic shift of `cd33` and `cd1`. -/
theorem d4_14_eq_cs : d4_14 = ChordDiagram.mk (k := 4)
    (((PerfectMatching.cyclicShift^[1]) cd33Matching).connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 13 2 (shift_val6 cd33Matching_val) (DFunLike.congr_fun cd1Matching_val) (by decide)
/-- Connected-sum decomposition of `d4_15` as `cd34 ∨ cd1`. -/
theorem d4_15_eq_cs : d4_15 =
    ChordDiagram.mk (k := 4) (cd34Matching.connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 14 1 (DFunLike.congr_fun cd34Matching_val) (DFunLike.congr_fun cd1Matching_val)
    (by decide)
/-- Connected-sum decomposition of `d4_16` via a cyclic shift of `cd31` and `cd1`. -/
theorem d4_16_eq_cs : d4_16 = ChordDiagram.mk (k := 4)
    (((PerfectMatching.cyclicShift^[2]) cd31Matching).connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 15 0 (shift_val6 cd31Matching_val) (DFunLike.congr_fun cd1Matching_val) (by decide)
/-- Connected-sum decomposition of `d4_17` as `(cd1 ∨ cd22) ∨ cd1`. -/
theorem d4_17_eq_cs : d4_17 = ChordDiagram.mk (k := 4)
    ((cd1Matching.connectedSum (m := 1) (n := 2) cd22Matching).connectedSum (m := 3) (n := 1)
      cd1Matching) := by
  let f12 : Fin 6 → Fin 6 := fun y ↦
    if hy : y.1 < 2 then ⟨(cd1Matching.val ⟨y.1, hy⟩).1, by omega⟩
    else ⟨2 + (cd22Matching.val ⟨y.1 - 2, by omega⟩).1, by omega⟩
  have hf12 (y : Fin 6) :
      (cd1Matching.connectedSum (m := 1) (n := 2) cd22Matching).val y = f12 y := by
    apply Fin.ext; by_cases hy : y.1 < 2
    · rw [PerfectMatching.connectedSum_val_lt (m := 1) (n := 2) _ _ ⟨y.1, y.isLt⟩ hy]
      simp only [f12, hy, ↓reduceDIte]
    · have hge : 2 * 1 ≤ (⟨y.1, y.isLt⟩ : Fin (2 * (1 + 2))).1 := by dsimp only; omega
      rw [PerfectMatching.connectedSum_val_ge (m := 1) (n := 2) _ _ ⟨y.1, y.isLt⟩ hge]
      simp only [f12, hy, ↓reduceDIte]
  refine mk_eq_cs31 16 0 hf12 (DFunLike.congr_fun cd1Matching_val) ?_
  intro x; dsimp only [f12]; simp only [cd1Matching_val, cd22Matching_val]; revert x; decide
/-- Connected-sum decomposition of `d4_18` as `cd32 ∨ cd1`. -/
theorem d4_18_eq_cs : d4_18 =
    ChordDiagram.mk (k := 4) (cd32Matching.connectedSum (m := 3) (n := 1) cd1Matching) :=
  mk_eq_cs31 17 0 (DFunLike.congr_fun cd32Matching_val) (DFunLike.congr_fun cd1Matching_val)
    (by decide)

/-! ### 3. Partial-dual genus polynomials and table typo disproofs -/

private def finBouquet4 (k : ℕ) (f : Equiv.Perm (Fin (2 * k)))
    (hf : IsPerfectMatching f) : RibbonGraph.{0} :=
  ⟨Fin (2 * k), inferInstance, inferInstance, finRotate (2 * k), f, hf⟩

private theorem poly_mk_eq_finBouquet (k : ℕ) (p : PerfectMatching (Fin (2 * k)))
    (f : Equiv.Perm (Fin (2 * k))) (hf : p.val = f) (hpf : IsPerfectMatching f) (N : ℕ)
    (hN : ∀ g ∈ (finBouquet4 k f hpf).computableGenusList (Equiv.refl _), g ≤ N) :
    (ChordDiagram.mk p).partialDualGenusPoly =
      ∑ g ∈ Finset.range (N + 1),
        ((((finBouquet4 k f hpf).computableGenusList (Equiv.refl _)).count g : ℕ) : ℤ) •
          (Polynomial.X : Polynomial ℤ) ^ g := by
  rw [ChordDiagram.partialDualGenusPoly_mk]
  have hpoly : p.toRibbonGraph.partialDualGenusPoly = (finBouquet4 k f hpf).partialDualGenusPoly :=
    RibbonGraph.partialDualGenusPoly_eq_of_equiv (Equiv.refl (Fin (2 * k))) (Equiv.ext fun _ ↦ rfl)
      (Equiv.ext fun x ↦ by
        dsimp only [finBouquet4]; rw [PerfectMatching.toRibbonGraph_edgeRev]
        exact congrArg (fun (g : Equiv.Perm (Fin (2 * k))) ↦ g x) hf)
  rw [hpoly]
  exact (finBouquet4 k f hpf).partialDualGenusPoly_eq_sum_range_count (Equiv.refl _) N hN

private def listHasCounts2 (L : List ℕ) (c₀ c₁ c₂ : ℕ) : Bool :=
  L.all (· ≤ 2) && L.count 0 == c₀ && L.count 1 == c₁ && L.count 2 == c₂

private theorem poly_deg2 {k : ℕ} {p : PerfectMatching (Fin (2 * k))}
    {f : Equiv.Perm (Fin (2 * k))} (hf : p.val = f) (hpf : IsPerfectMatching f) (c₀ c₁ c₂ : ℕ)
    (h : listHasCounts2 ((finBouquet4 k f hpf).computableGenusList (Equiv.refl _)) c₀ c₁ c₂ =
      true) :
    (ChordDiagram.mk p).partialDualGenusPoly =
      (c₀ : Polynomial ℤ) + (c₁ : Polynomial ℤ) * Polynomial.X +
        (c₂ : Polynomial ℤ) * Polynomial.X ^ 2 := by
  simp only [listHasCounts2, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rw [poly_mk_eq_finBouquet k p f hf hpf 2 h.1.1.1, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h.1.1.2, h.1.2, h.2]; simp [zsmul_eq_mul]

private theorem poly_mk_cd1 : (ChordDiagram.mk (k := 1) cd1Matching).partialDualGenusPoly = 2 := by
  rw [eq_cd1 (ChordDiagram.mk cd1Matching), partialDualGenusPoly_cd1]
private theorem poly_mk_cd22 :
    (ChordDiagram.mk (k := 2) cd22Matching).partialDualGenusPoly = 2 + 2 * Polynomial.X := by
  simpa using poly_deg2 cd22Matching_val (by decide) 2 2 0 (by decide)
private theorem poly_mk_cd31 :
    (ChordDiagram.mk (k := 3) cd31Matching).partialDualGenusPoly = 8 := by
  simpa using poly_deg2 cd31Matching_val (by decide) 8 0 0 (by decide)
private theorem poly_mk_cd32 :
    (ChordDiagram.mk (k := 3) cd32Matching).partialDualGenusPoly = 8 := by
  simpa using poly_deg2 cd32Matching_val (by decide) 8 0 0 (by decide)
private theorem poly_mk_cd33 :
    (ChordDiagram.mk (k := 3) cd33Matching).partialDualGenusPoly = 4 + 4 * Polynomial.X := by
  simpa using poly_deg2 cd33Matching_val (by decide) 4 4 0 (by decide)
private theorem poly_mk_cd34 :
    (ChordDiagram.mk (k := 3) cd34Matching).partialDualGenusPoly = 2 + 6 * Polynomial.X := by
  simpa using poly_deg2 cd34Matching_val (by decide) 2 6 0 (by decide)
private theorem poly_mk_cd35 :
    (ChordDiagram.mk (k := 3) cd35Matching).partialDualGenusPoly = 8 * Polynomial.X := by
  simpa using poly_deg2 cd35Matching_val (by decide) 0 8 0 (by decide)

private theorem poly_iterate_shift {k : ℕ} (s : ℕ) (p : PerfectMatching (Fin (2 * k))) :
    ((PerfectMatching.cyclicShift^[s]) p).toRibbonGraph.partialDualGenusPoly =
      p.toRibbonGraph.partialDualGenusPoly :=
  PerfectMatching.partialDualGenusPoly_toRibbonGraph_eq_of_cyclicEquiv
    (PerfectMatching.mem_cyclicShiftOrbit_comm.mp ((p.mem_cyclicShiftOrbit_iff _).mpr ⟨s, rfl⟩))

private theorem poly_cs31 {d : ChordDiagram 4} {s : ℕ} {q : PerfectMatching (Fin 6)}
    (hd : d = ChordDiagram.mk (k := 4)
      (((PerfectMatching.cyclicShift^[s]) q).connectedSum (m := 3) (n := 1) cd1Matching)) :
    d.partialDualGenusPoly = (ChordDiagram.mk (k := 3) q).partialDualGenusPoly * 2 := by
  rw [hd, ChordDiagram.partialDualGenusPoly_mk, PerfectMatching.partialDualGenusPoly_connectedSum,
    poly_iterate_shift, ← ChordDiagram.partialDualGenusPoly_mk,
    ← ChordDiagram.partialDualGenusPoly_mk, poly_mk_cd1]

/-- Partial-dual genus polynomial of `d4_1` is `8 * X + 8 * X^2`. -/
theorem partialDualGenusPoly_d4_1 :
    d4_1.partialDualGenusPoly = 8 * Polynomial.X + 8 * Polynomial.X ^ 2 := by
  rw [d4_1]; simpa using poly_deg2 d4_1Matching_val (by decide) 0 8 8 (by decide)
/-- Partial-dual genus polynomial of `d4_2` is `2 + 10 * X + 4 * X^2`. -/
theorem partialDualGenusPoly_d4_2 :
    d4_2.partialDualGenusPoly = 2 + 10 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  rw [d4_2]; simpa using poly_deg2 d4_2Matching_val (by decide) 2 10 4 (by decide)
/-- Partial-dual genus polynomial of `d4_3` is `12 * X + 4 * X^2`. -/
theorem partialDualGenusPoly_d4_3 :
    d4_3.partialDualGenusPoly = 12 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  rw [d4_3]; simpa using poly_deg2 d4_3Matching_val (by decide) 0 12 4 (by decide)
/-- Partial-dual genus polynomial of `d4_4` is `2 + 14 * X`. -/
theorem partialDualGenusPoly_d4_4 : d4_4.partialDualGenusPoly = 2 + 14 * Polynomial.X := by
  rw [d4_4]; simpa using poly_deg2 d4_4Matching_val (by decide) 2 14 0 (by decide)
/-- Partial-dual genus polynomial of `d4_5` is `12 * X + 4 * X^2`. -/
theorem partialDualGenusPoly_d4_5 :
    d4_5.partialDualGenusPoly = 12 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  rw [d4_5]; simpa using poly_deg2 d4_5Matching_val (by decide) 0 12 4 (by decide)
/-- Partial-dual genus polynomial of `d4_6` is `2 + 10 * X + 4 * X^2`. -/
theorem partialDualGenusPoly_d4_6 :
    d4_6.partialDualGenusPoly = 2 + 10 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  rw [d4_6]; simpa using poly_deg2 d4_6Matching_val (by decide) 2 10 4 (by decide)
/-- Partial-dual genus polynomial of `d4_7` is `(2 + 2 * X)^2`. -/
theorem partialDualGenusPoly_d4_7 : d4_7.partialDualGenusPoly = (2 + 2 * Polynomial.X) ^ 2 := by
  rw [d4_7_eq_cs, ChordDiagram.partialDualGenusPoly_mk,
    PerfectMatching.partialDualGenusPoly_connectedSum, ← ChordDiagram.partialDualGenusPoly_mk,
    poly_mk_cd22]; ring
/-- Partial-dual genus polynomial of `d4_8` is `16`. -/
theorem partialDualGenusPoly_d4_8 : d4_8.partialDualGenusPoly = 16 := by
  rw [poly_cs31 (s := 0) d4_8_eq_cs, poly_mk_cd31]; norm_num
/-- Partial-dual genus polynomial of `d4_9` is `4 * (2 + 2 * X)`. -/
theorem partialDualGenusPoly_d4_9 : d4_9.partialDualGenusPoly = 4 * (2 + 2 * Polynomial.X) := by
  rw [poly_cs31 d4_9_eq_cs, poly_mk_cd33]; ring
/-- Partial-dual genus polynomial of `d4_10` is `4 * (2 + 2 * X)`. -/
theorem partialDualGenusPoly_d4_10 : d4_10.partialDualGenusPoly = 4 * (2 + 2 * Polynomial.X) := by
  rw [poly_cs31 (s := 0) d4_10_eq_cs, poly_mk_cd33]; ring
/-- Partial-dual genus polynomial of `d4_11` is `2 * (2 + 6 * X)`. -/
theorem partialDualGenusPoly_d4_11 : d4_11.partialDualGenusPoly = 2 * (2 + 6 * Polynomial.X) := by
  rw [poly_cs31 d4_11_eq_cs, poly_mk_cd34]; ring
/-- Partial-dual genus polynomial of `d4_12` is `2 * (2 + 6 * X)`. -/
theorem partialDualGenusPoly_d4_12 : d4_12.partialDualGenusPoly = 2 * (2 + 6 * Polynomial.X) := by
  rw [poly_cs31 d4_12_eq_cs, poly_mk_cd34]; ring
/-- Partial-dual genus polynomial of `d4_13` is `16 * X`. -/
theorem partialDualGenusPoly_d4_13 : d4_13.partialDualGenusPoly = 16 * Polynomial.X := by
  rw [poly_cs31 (s := 0) d4_13_eq_cs, poly_mk_cd35]; ring
/-- Partial-dual genus polynomial of `d4_14` is `4 * (2 + 2 * X)`. -/
theorem partialDualGenusPoly_d4_14 : d4_14.partialDualGenusPoly = 4 * (2 + 2 * Polynomial.X) := by
  rw [poly_cs31 d4_14_eq_cs, poly_mk_cd33]; ring
/-- Partial-dual genus polynomial of `d4_15` is `2 * (2 + 6 * X)`. -/
theorem partialDualGenusPoly_d4_15 : d4_15.partialDualGenusPoly = 2 * (2 + 6 * Polynomial.X) := by
  rw [poly_cs31 (s := 0) d4_15_eq_cs, poly_mk_cd34]; ring
/-- Partial-dual genus polynomial of `d4_16` is `16`. -/
theorem partialDualGenusPoly_d4_16 : d4_16.partialDualGenusPoly = 16 := by
  rw [poly_cs31 d4_16_eq_cs, poly_mk_cd31]; norm_num
/-- Partial-dual genus polynomial of `d4_17` is `4 * (2 + 2 * X)`. -/
theorem partialDualGenusPoly_d4_17 : d4_17.partialDualGenusPoly = 4 * (2 + 2 * Polynomial.X) := by
  rw [poly_cs31 (s := 0) d4_17_eq_cs, ChordDiagram.partialDualGenusPoly_mk,
    PerfectMatching.partialDualGenusPoly_connectedSum, ← ChordDiagram.partialDualGenusPoly_mk,
    ← ChordDiagram.partialDualGenusPoly_mk, poly_mk_cd1, poly_mk_cd22]; ring
/-- Partial-dual genus polynomial of `d4_18` is `16`. -/
theorem partialDualGenusPoly_d4_18 : d4_18.partialDualGenusPoly = 16 := by
  rw [poly_cs31 (s := 0) d4_18_eq_cs, poly_mk_cd32]; norm_num

private theorem typo_ne_of_eq {d : ChordDiagram 4}
    (h : d.partialDualGenusPoly = 4 * (2 + 2 * Polynomial.X)) :
    d.partialDualGenusPoly ≠ 4 * (2 + Polynomial.X) := by
  intro heq; have he := congrArg (Polynomial.eval 1) heq; rw [h] at he; norm_num at he

/-- Printed-table disproof: `d4_9`'s partial-dual genus polynomial differs from `4 * (2 + X)`. -/
theorem d4_9_partialDualGenusPoly_ne_paper_typo :
    d4_9.partialDualGenusPoly ≠ 4 * (2 + Polynomial.X) := typo_ne_of_eq partialDualGenusPoly_d4_9
/-- Evaluation check at `1`: `d4_9.partialDualGenusPoly.eval 1 ≠ 12`. -/
theorem d4_9_eval_one_ne_twelve : d4_9.partialDualGenusPoly.eval 1 ≠ 12 := by
  rw [partialDualGenusPoly_d4_9]; norm_num
/-- Printed-table disproof: `d4_10`'s partial-dual genus polynomial differs from `4 * (2 + X)`. -/
theorem d4_10_partialDualGenusPoly_ne_paper_typo :
    d4_10.partialDualGenusPoly ≠ 4 * (2 + Polynomial.X) := typo_ne_of_eq partialDualGenusPoly_d4_10
/-- Evaluation check at `1`: `d4_10.partialDualGenusPoly.eval 1 ≠ 12`. -/
theorem d4_10_eval_one_ne_twelve : d4_10.partialDualGenusPoly.eval 1 ≠ 12 := by
  rw [partialDualGenusPoly_d4_10]; norm_num
/-- Printed-table disproof: `d4_14`'s partial-dual genus polynomial differs from `4 * (2 + X)`. -/
theorem d4_14_partialDualGenusPoly_ne_paper_typo :
    d4_14.partialDualGenusPoly ≠ 4 * (2 + Polynomial.X) := typo_ne_of_eq partialDualGenusPoly_d4_14
/-- Evaluation check at `1`: `d4_14.partialDualGenusPoly.eval 1 ≠ 12`. -/
theorem d4_14_eval_one_ne_twelve : d4_14.partialDualGenusPoly.eval 1 ≠ 12 := by
  rw [partialDualGenusPoly_d4_14]; norm_num
/-- Printed-table disproof: `d4_17`'s partial-dual genus polynomial differs from `4 * (2 + X)`. -/
theorem d4_17_partialDualGenusPoly_ne_paper_typo :
    d4_17.partialDualGenusPoly ≠ 4 * (2 + Polynomial.X) := typo_ne_of_eq partialDualGenusPoly_d4_17
/-- Evaluation check at `1`: `d4_17.partialDualGenusPoly.eval 1 ≠ 12`. -/
theorem d4_17_eval_one_ne_twelve : d4_17.partialDualGenusPoly.eval 1 ≠ 12 := by
  rw [partialDualGenusPoly_d4_17]; norm_num

/-! ### 4. Four-term configurations and all 12 `(4T)` relations in `A₄` -/

private def pm4Fun : Fin 3 → Fin 4 → Fin 4
  | ⟨0, _⟩ => ![1, 0, 3, 2] | ⟨1, _⟩ => ![2, 3, 0, 1] | _ => ![3, 2, 1, 0]

private def pm4 (mIdx : Fin 3) : PerfectMatching (Fin 4) :=
  match mIdx.1 with
  | 0 => PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)
  | 1 => PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)
  | _ => PerfectMatching.mk (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide) (by decide)

private theorem pm4_val_eq (mIdx : Fin 3) (x : Fin 4) : (pm4 mIdx).val x = pm4Fun mIdx x := by
  fin_cases mIdx <;> simp only [pm4, pm4Fun, PerfectMatching.val_mk] <;> revert x <;> decide

private def modelDartPartner (f : Fin 4 → Fin 4) :
    FourTermConfig.ModelDart 2 → FourTermConfig.ModelDart 2
  | none => some (Sum.inl 0)             | some (Sum.inl ⟨0, _⟩) => none
  | some (Sum.inl ⟨1, _⟩) => some (Sum.inl 2) | some (Sum.inl ⟨2, _⟩) => some (Sum.inl 1)
  | some (Sum.inr u) => some (Sum.inr (f u))

private def cfg2 (a b c : ℕ) (h : a + b + c = 4) (mIdx : Fin 3) : FourTermConfig 2 :=
  ⟨a, b, c, h, pm4 mIdx⟩

private def cfg2RawFun (a b c : ℕ) (h : a + b + c = 4) (mIdx : Fin 3) (idx : Fin 4)
    (i : Fin 8) : Fin 8 :=
  let cfg := cfg2 a b c h mIdx; let L := cfg.dartList idx
  let x := modelDartPartner (pm4Fun mIdx) (L[i.1]'(by rw [cfg.length_dartList]; exact i.isLt))
  ⟨L.idxOf x, by
    have hmem : x ∈ L := by
      have hcard : L.toFinset.card = Fintype.card (FourTermConfig.ModelDart 2) := by
        rw [List.toFinset_card_of_nodup (cfg.nodup_dartList idx), cfg.length_dartList]
        simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ x
    exact (List.idxOf_lt_length_iff.mpr hmem).trans_eq (cfg.length_dartList idx)⟩

private theorem cfg2_diagram_val_eq (a b c : ℕ) (h : a + b + c = 4) (mIdx : Fin 3) (idx : Fin 4) :
    ((cfg2 a b c h mIdx).diagram idx).val = cfg2RawFun a b c h mIdx idx := by
  ext i; let cfg := cfg2 a b c h mIdx; let L := cfg.dartList idx
  have hmod : ∀ d : FourTermConfig.ModelDart 2,
      (FourTermConfig.modelMatching (pm4 mIdx)).val d = modelDartPartner (pm4Fun mIdx) d := by
    intro d; rcases d with _ | (u | u)
    · exact FourTermConfig.modelMatching_none _
    · fin_cases u
      · exact FourTermConfig.modelMatching_inl_zero _
      · exact FourTermConfig.modelMatching_inl_one _
      · exact FourTermConfig.modelMatching_inl_two _
    · rw [FourTermConfig.modelMatching_inr, pm4_val_eq]; rfl
  have hdv := (cfg.diagram_val_eq_iff idx i ((cfg.diagram idx).val i)).mp rfl
  have hm_eq : cfg.matching = pm4 mIdx := rfl
  rw [hm_eq, cfg.dartEquiv_apply, cfg.dartEquiv_apply, hmod] at hdv
  change _ = L.idxOf (modelDartPartner (pm4Fun mIdx)
    (L[i.1]'(by rw [cfg.length_dartList]; exact i.isLt)))
  rw [hdv, (cfg.nodup_dartList idx).idxOf_getElem]

private theorem cfg2_chordDiagram_eq (a b c : ℕ) (h : a + b + c = 4) (mIdx : Fin 3) (idx : Fin 4)
    (k : Fin 18) (s : ℕ)
    (heq : ∀ i : Fin 8, d4RawFun k (i + Fin.ofNat 8 s) - Fin.ofNat 8 s =
      cfg2RawFun a b c h mIdx idx i) :
    (cfg2 a b c h mIdx).chordDiagram idx = d4List k := by
  rw [FourTermConfig.chordDiagram_def, d4List]
  have hdiag : (cfg2 a b c h mIdx).diagram idx =
      (PerfectMatching.cyclicShift^[s]) (d4MatchingList k) := by
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    rw [cfg2_diagram_val_eq, PerfectMatching.cyclicShift_iterate_val_apply_of_neZero,
      d4MatchingList_val]
    exact (heq i).symm
  rw [hdiag]; exact ChordDiagram.sound (PerfectMatching.mem_cyclicShiftOrbit_comm.mp
    (((d4MatchingList k).mem_cyclicShiftOrbit_iff _).mpr ⟨s, rfl⟩))

private theorem d4_rel_cfg (a b c : ℕ) (h : a + b + c = 4) (mIdx : Fin 3)
    {d0 d1 d2 d3 : ChordDiagram 4} (k0 k1 k2 k3 : Fin 18) (s0 s1 s2 s3 : ℕ)
    {R : Type*} [CommRing R]
    (h0 : ∀ i : Fin 8, d4RawFun k0 (i + Fin.ofNat 8 s0) - Fin.ofNat 8 s0 =
      cfg2RawFun a b c h mIdx 0 i)
    (h1 : ∀ i : Fin 8, d4RawFun k1 (i + Fin.ofNat 8 s1) - Fin.ofNat 8 s1 =
      cfg2RawFun a b c h mIdx 1 i)
    (h2 : ∀ i : Fin 8, d4RawFun k2 (i + Fin.ofNat 8 s2) - Fin.ofNat 8 s2 =
      cfg2RawFun a b c h mIdx 2 i)
    (h3 : ∀ i : Fin 8, d4RawFun k3 (i + Fin.ofNat 8 s3) - Fin.ofNat 8 s3 =
      cfg2RawFun a b c h mIdx 3 i)
    (hd0 : d0 = d4List k0 := by rfl) (hd1 : d1 = d4List k1 := by rfl)
    (hd2 : d2 = d4List k2 := by rfl) (hd3 : d3 = d4List k3 := by rfl) :
    VassilievModule.of 4 R d0 - VassilievModule.of 4 R d1 +
      VassilievModule.of 4 R d2 - VassilievModule.of 4 R d3 = 0 := by
  subst hd0 hd1 hd2 hd3
  exact VassilievModule.fourTerm ⟨2, rfl, cfg2 a b c h mIdx,
    (cfg2_chordDiagram_eq a b c h mIdx 0 k0 s0 h0).symm,
    (cfg2_chordDiagram_eq a b c h mIdx 1 k1 s1 h1).symm,
    (cfg2_chordDiagram_eq a b c h mIdx 2 k2 s2 h2).symm,
    (cfg2_chordDiagram_eq a b c h mIdx 3 k3 s3 h3).symm⟩

private theorem d4_eq_of_cfg (a b c : ℕ) (h : a + b + c = 4) (mIdx : Fin 3)
    {d0 d1 d2 : ChordDiagram 4} (k0 k1 k2 : Fin 18) (s0 s1 s2 : ℕ) {R : Type*} [CommRing R]
    (h0 : ∀ i : Fin 8, d4RawFun k0 (i + Fin.ofNat 8 s0) - Fin.ofNat 8 s0 =
      cfg2RawFun a b c h mIdx 0 i)
    (h1 : ∀ i : Fin 8, d4RawFun k1 (i + Fin.ofNat 8 s1) - Fin.ofNat 8 s1 =
      cfg2RawFun a b c h mIdx 1 i)
    (h2 : ∀ i : Fin 8, d4RawFun k1 (i + Fin.ofNat 8 s1) - Fin.ofNat 8 s1 =
      cfg2RawFun a b c h mIdx 2 i)
    (h3 : ∀ i : Fin 8, d4RawFun k2 (i + Fin.ofNat 8 s2) - Fin.ofNat 8 s2 =
      cfg2RawFun a b c h mIdx 3 i)
    (hd0 : d0 = d4List k0 := by rfl) (hd1 : d1 = d4List k1 := by rfl)
    (hd2 : d2 = d4List k2 := by rfl) :
    VassilievModule.of 4 R d0 = VassilievModule.of 4 R d2 := by
  have hr := d4_rel_cfg a b c h mIdx k0 k1 k1 k2 s0 s1 s1 s2 (R := R) h0 h1 h2 h3 hd0 hd1 hd1 hd2
  rwa [sub_add_cancel, sub_eq_zero] at hr

/-- `(4T)` relation: `d4_16 = d4_18` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_16_eq_d4_18 {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_16 = VassilievModule.of 4 R d4_18 :=
  (d4_eq_of_cfg 0 0 4 rfl 0 (d0 := d4_18) (d1 := d4_17) (d2 := d4_16) 17 16 15 6 2 2
    (by decide) (by decide) (by decide) (by decide)).symm

/-- `(4T)` relation: `d4_9 = d4_17` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_9_eq_d4_17 {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_9 = VassilievModule.of 4 R d4_17 :=
  (d4_eq_of_cfg 0 0 4 rfl 1 (d0 := d4_17) (d1 := d4_7) (d2 := d4_9) 16 6 8 6 4 6
    (by decide) (by decide) (by decide) (by decide)).symm

/-- `(4T)` relation: `d4_8 = d4_18` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_8_eq_d4_18 {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_8 = VassilievModule.of 4 R d4_18 :=
  (d4_eq_of_cfg 0 0 4 rfl 2 (d0 := d4_16) (d1 := d4_9) (d2 := d4_8) 15 8 7 6 2 6
    (by decide) (by decide) (by decide) (by decide)).symm.trans vassiliev_d4_16_eq_d4_18

/-- `(4T)` relation: `d4_14 = d4_17` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_14_eq_d4_17 {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_14 = VassilievModule.of 4 R d4_17 :=
  (d4_eq_of_cfg 1 0 3 rfl 2 (d0 := d4_17) (d1 := d4_15) (d2 := d4_14) 16 14 13 3 2 6
    (by decide) (by decide) (by decide) (by decide)).symm

/-- `(4T)` relation: `d4_10 = d4_17` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_10_eq_d4_17 {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_10 = VassilievModule.of 4 R d4_17 :=
  (d4_eq_of_cfg 1 0 3 rfl 0 (d0 := d4_14) (d1 := d4_12) (d2 := d4_10) 13 11 9 5 5 5
    (by decide) (by decide) (by decide) (by decide)).symm.trans vassiliev_d4_14_eq_d4_17

/-- `(4T)` relation: `d4_11 = d4_15` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_11_eq_d4_15 {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_11 = VassilievModule.of 4 R d4_15 :=
  (d4_eq_of_cfg 1 0 3 rfl 1 (d0 := d4_15) (d1 := d4_6) (d2 := d4_11) 14 5 10 4 7 1
    (by decide) (by decide) (by decide) (by decide)).symm

/-- `(4T)` relation: `d4_12 = d4_15` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_12_eq_d4_15 {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_12 = VassilievModule.of 4 R d4_15 :=
  d4_eq_of_cfg 3 0 1 rfl 1 (d0 := d4_12) (d1 := d4_6) (d2 := d4_15) 11 5 14 6 0 3
    (by decide) (by decide) (by decide) (by decide)

/-- `(4T)` relation: `d4_13 = 2 • d4_15 - d4_17` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_13_relation {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_13 =
      (2 : R) • VassilievModule.of 4 R d4_15 - VassilievModule.of 4 R d4_17 := by
  have h := d4_rel_cfg 3 1 0 rfl 0 (d0 := d4_12) (d1 := d4_13) (d2 := d4_15) (d3 := d4_17)
    11 12 14 16 2 2 6 7 (R := R) (by decide) (by decide) (by decide) (by decide)
  rw [vassiliev_d4_12_eq_d4_15] at h
  rw [← sub_eq_zero]; convert neg_eq_zero.mpr h using 1; rw [two_smul]; abel

/-- `(4T)` relation: `d4_5 = 2 • d4_6 - d4_7` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_5_relation {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_5 =
      (2 : R) • VassilievModule.of 4 R d4_6 - VassilievModule.of 4 R d4_7 := by
  have h := d4_rel_cfg 1 1 2 rfl 2 (d0 := d4_7) (d1 := d4_6) (d2 := d4_5) (d3 := d4_6)
    6 5 4 5 5 5 7 2 (R := R) (by decide) (by decide) (by decide) (by decide)
  rw [← sub_eq_zero]; convert h using 1; rw [two_smul]; abel

/-- `(4T)` relation: `d4_4 = d4_6 - d4_7 + d4_15` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_4_relation {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_4 =
      VassilievModule.of 4 R d4_6 - VassilievModule.of 4 R d4_7 + VassilievModule.of 4 R d4_15 := by
  have h := d4_rel_cfg 3 1 0 rfl 1 (d0 := d4_4) (d1 := d4_5) (d2 := d4_6) (d3 := d4_15)
    3 4 5 14 5 5 3 0 (R := R) (by decide) (by decide) (by decide) (by decide)
  rw [vassiliev_d4_5_relation, two_smul] at h; rw [← sub_eq_zero]; convert h using 1; abel

/-- `(4T)` relation: `d4_2 = d4_3 - d4_6 + d4_7` in `VassilievModule 4 R`. -/
theorem vassiliev_d4_2_relation {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_2 =
      VassilievModule.of 4 R d4_3 - VassilievModule.of 4 R d4_6 + VassilievModule.of 4 R d4_7 := by
  have h := d4_rel_cfg 1 1 2 rfl 1 (d0 := d4_6) (d1 := d4_2) (d2 := d4_3) (d3 := d4_5)
    5 1 2 4 1 6 4 4 (R := R) (by decide) (by decide) (by decide) (by decide)
  rw [vassiliev_d4_5_relation, two_smul] at h
  rw [← sub_eq_zero]; convert neg_eq_zero.mpr h using 1; abel

/-- `(4T)` relation: `d4_1 = d4_3 + 2 • d4_6 - d4_7 - 2 • d4_15 + d4_17` in
`VassilievModule 4 R`. -/
theorem vassiliev_d4_1_relation {R : Type*} [CommRing R] :
    VassilievModule.of 4 R d4_1 =
      VassilievModule.of 4 R d4_3 + (2 : R) • VassilievModule.of 4 R d4_6 -
        VassilievModule.of 4 R d4_7 - (2 : R) • VassilievModule.of 4 R d4_15 +
        VassilievModule.of 4 R d4_17 := by
  have h := d4_rel_cfg 0 2 2 rfl 1 (d0 := d4_13) (d1 := d4_5) (d2 := d4_1) (d3 := d4_3)
    12 4 0 2 3 6 7 5 (R := R) (by decide) (by decide) (by decide) (by decide)
  rw [vassiliev_d4_13_relation, vassiliev_d4_5_relation, two_smul, two_smul] at h
  rw [← sub_eq_zero]; convert h using 1; rw [two_smul, two_smul]; abel

/-! ### 5. Weight system, `6`-element basis, and `finrank (VassilievModule 4 ℚ) = 6` -/

/-- Basis coordinate table expressing each `d4_1 .. d4_18` in `{d4_3, d4_6, d4_7, d4_15, d4_17,
d4_18}`. -/
@[expose] def d4BasisCoords (i : Fin 18) : Fin 6 → ℤ :=
  match i.1 with
  | 0  => ![1,  2, -1, -2,  1, 0] | 1  => ![1, -1,  1,  0,  0, 0]
  | 2  => ![1,  0,  0,  0,  0, 0] | 3  => ![0,  1, -1,  1,  0, 0]
  | 4  => ![0,  2, -1,  0,  0, 0] | 5  => ![0,  1,  0,  0,  0, 0]
  | 6  => ![0,  0,  1,  0,  0, 0] | 7  => ![0,  0,  0,  0,  0, 1]
  | 8  => ![0,  0,  0,  0,  1, 0] | 9  => ![0,  0,  0,  0,  1, 0]
  | 10 => ![0,  0,  0,  1,  0, 0] | 11 => ![0,  0,  0,  1,  0, 0]
  | 12 => ![0,  0,  0,  2, -1, 0] | 13 => ![0,  0,  0,  0,  1, 0]
  | 14 => ![0,  0,  0,  1,  0, 0] | 15 => ![0,  0,  0,  0,  0, 1]
  | 16 => ![0,  0,  0,  0,  1, 0] | _  => ![0,  0,  0,  0,  0, 1]

private def rawCfgIndex (a b c : ℕ) (h : a + b + c = 4) (mIdx : Fin 3) (idx : Fin 4) : Fin 18 :=
  indexOfCanonCode (canonCode (cfg2RawFun a b c h mIdx idx))

private theorem d4Index_cfg2_eq (a b c : ℕ) (h : a + b + c = 4) (mIdx : Fin 3) (idx : Fin 4) :
    d4Index ((cfg2 a b c h mIdx).chordDiagram idx) = rawCfgIndex a b c h mIdx idx := by
  rw [FourTermConfig.chordDiagram_def]
  change indexOfCanonCode (canonCode ((cfg2 a b c h mIdx).diagram idx).val) = _
  rw [cfg2_diagram_val_eq]; rfl

private def triples4 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 4), (0, 1, 3), (0, 2, 2), (0, 3, 1), (0, 4, 0), (1, 0, 3), (1, 1, 2), (1, 2, 1),
   (1, 3, 0), (2, 0, 2), (2, 1, 1), (2, 2, 0), (3, 0, 1), (3, 1, 0), (4, 0, 0)]

private theorem mem_triples4 (a b c : ℕ) (h : a + b + c = 4) : (a, b, c) ∈ triples4 := by
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  have hc : c ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide

private def checkCoords (k0 k1 k2 k3 : Fin 18) : Bool :=
  (List.finRange 6).all fun j ↦
    d4BasisCoords k0 j - d4BasisCoords k1 j + d4BasisCoords k2 j - d4BasisCoords k3 j == 0

private def checkTriple (t : ℕ × ℕ × ℕ) : Bool :=
  if h : t.1 + t.2.1 + t.2.2 = 4 then
    (List.finRange 3).all fun mIdx ↦
      checkCoords (rawCfgIndex t.1 t.2.1 t.2.2 h mIdx 0) (rawCfgIndex t.1 t.2.1 t.2.2 h mIdx 1)
        (rawCfgIndex t.1 t.2.1 t.2.2 h mIdx 2) (rawCfgIndex t.1 t.2.1 t.2.2 h mIdx 3)
  else false

private theorem basisCoords_fourTerm_all : triples4.all checkTriple = true := by decide

private theorem matching_fin4_eq_pm4 (ρ : PerfectMatching (Fin 4)) :
    ∃ mIdx : Fin 3, ρ = pm4 mIdx := by
  rcases (isPerfectMatching_fin_four_iff ρ.val).mp ρ.prop with h | h | h
  · exact ⟨0, Subtype.ext (h.trans (by simp [pm4]))⟩
  · exact ⟨1, Subtype.ext (h.trans (by simp [pm4]))⟩
  · exact ⟨2, Subtype.ext (h.trans (by simp [pm4]))⟩

/-- The `6`-coordinate table `d4BasisCoords ∘ d4Index` satisfies all `(4T)` relations. -/
theorem satisfiesFourTerm_basisCoords {R : Type*} [CommRing R] :
    SatisfiesFourTerm (fun d : ChordDiagram 4 ↦ fun j : Fin 6 ↦
      (d4BasisCoords (d4Index d) j : R)) := by
  intro c₁ c₂ c₃ c₄ ⟨n, hk, cfg, h1, h2, h3, h4⟩
  obtain rfl : n = 2 := by omega
  obtain ⟨mIdx, hm⟩ := matching_fin4_eq_pm4 cfg.matching
  have hcfg : cfg = cfg2 cfg.a cfg.b cfg.c cfg.sum_eq mIdx := FourTermConfig.ext rfl rfl rfl hm
  have hkr : hk = rfl := rfl
  rw [h1, h2, h3, h4, hkr, hcfg]; dsimp only
  ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, d4Index_cfg2_eq]
  have h0 := List.all_eq_true.mp basisCoords_fourTerm_all (cfg.a, cfg.b, cfg.c)
    (mem_triples4 cfg.a cfg.b cfg.c cfg.sum_eq)
  simp only [checkTriple, cfg.sum_eq, ↓reduceDIte, List.all_eq_true, List.mem_finRange,
    true_implies, checkCoords, beq_iff_eq] at h0
  simpa using congrArg (Int.cast (R := R)) (h0 mIdx j)

/-- The `6`-coordinate weight system `WeightSystem 4 (Fin 6 → R)` expressing every order-`4`
diagram in the canonical `6`-element basis. -/
@[expose] def d4WeightSystem (R : Type*) [CommRing R] : WeightSystem 4 (Fin 6 → R) :=
  ⟨fun d j ↦ (d4BasisCoords (d4Index d) j : R), satisfiesFourTerm_basisCoords⟩

/-- Evaluation of `d4WeightSystem R`. -/
@[simp] theorem d4WeightSystem_apply (R : Type*) [CommRing R] (d : ChordDiagram 4) (j : Fin 6) :
    (d4WeightSystem R).1 d j = (d4BasisCoords (d4Index d) j : R) := rfl

private def d4CoordWeight (j : Fin 6) (R : Type*) [CommRing R] : WeightSystem 4 R :=
  ⟨fun d ↦ (d4WeightSystem R).1 d j, fun _ _ _ _ h ↦
    congrFun ((d4WeightSystem R).map_fourTerm h) j⟩

/-- The six classes `d4_3, d4_6, d4_7, d4_15, d4_17, d4_18` are `R`-linearly independent in
`VassilievModule 4 R`. -/
theorem linearIndependent_vassiliev_four (R : Type*) [CommRing R] :
    LinearIndependent R
      ![VassilievModule.of 4 R d4_3, VassilievModule.of 4 R d4_6, VassilievModule.of 4 R d4_7,
        VassilievModule.of 4 R d4_15, VassilievModule.of 4 R d4_17,
        VassilievModule.of 4 R d4_18] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  let φ (j : Fin 6) := VassilievModule.liftEquiv 4 R (d4CoordWeight j R)
  have hzero := congrArg (φ i) hc; rw [map_zero, map_sum] at hzero
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_smul, smul_eq_mul, φ, VassilievModule.liftEquiv_of, d4CoordWeight,
    d4WeightSystem_apply] at hzero
  have h3 : d4Index d4_3 = 2 := d4Index_d4List 2; have h6 : d4Index d4_6 = 5 := d4Index_d4List 5
  have h7 : d4Index d4_7 = 6 := d4Index_d4List 6; have h15 : d4Index d4_15 = 14 := d4Index_d4List 14
  have h17 : d4Index d4_17 = 16 := d4Index_d4List 16
  have h18 : d4Index d4_18 = 17 := d4Index_d4List 17
  rw [h3, h6, h7, h15, h17, h18] at hzero
  fin_cases i <;> simpa [d4BasisCoords] using hzero

/-- Every generator `VassilievModule.of 4 R d` belongs to the `R`-span of the `6` basis
diagrams. -/
theorem of_mem_span_vassiliev_four (R : Type*) [CommRing R] (d : ChordDiagram 4) :
    VassilievModule.of 4 R d ∈ Submodule.span R (Set.range
      ![VassilievModule.of 4 R d4_3, VassilievModule.of 4 R d4_6, VassilievModule.of 4 R d4_7,
        VassilievModule.of 4 R d4_15, VassilievModule.of 4 R d4_17,
        VassilievModule.of 4 R d4_18]) := by
  let S := Submodule.span R (Set.range
    ![VassilievModule.of 4 R d4_3, VassilievModule.of 4 R d4_6, VassilievModule.of 4 R d4_7,
      VassilievModule.of 4 R d4_15, VassilievModule.of 4 R d4_17,
      VassilievModule.of 4 R d4_18])
  have hmem (j : Fin 6) :
      (![VassilievModule.of 4 R d4_3, VassilievModule.of 4 R d4_6, VassilievModule.of 4 R d4_7,
        VassilievModule.of 4 R d4_15, VassilievModule.of 4 R d4_17,
        VassilievModule.of 4 R d4_18] : Fin 6 → VassilievModule 4 R) j ∈ S :=
    Submodule.subset_span ⟨j, rfl⟩
  have h3 := hmem 0; have h6 := hmem 1; have h7 := hmem 2
  have h15 := hmem 3; have h17 := hmem 4; have h18 := hmem 5
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3 h6 h7 h15 h17 h18
  obtain ⟨i, rfl⟩ := mem_d4_finset d
  fin_cases i
  · change VassilievModule.of 4 R d4_1 ∈ S; rw [vassiliev_d4_1_relation]
    exact add_mem (sub_mem (sub_mem (add_mem h3 (Submodule.smul_mem _ _ h6)) h7)
      (Submodule.smul_mem _ _ h15)) h17
  · change VassilievModule.of 4 R d4_2 ∈ S; rw [vassiliev_d4_2_relation]
    exact add_mem (sub_mem h3 h6) h7
  · exact h3
  · change VassilievModule.of 4 R d4_4 ∈ S; rw [vassiliev_d4_4_relation]
    exact add_mem (sub_mem h6 h7) h15
  · change VassilievModule.of 4 R d4_5 ∈ S; rw [vassiliev_d4_5_relation]
    exact sub_mem (Submodule.smul_mem _ _ h6) h7
  · exact h6
  · exact h7
  · change VassilievModule.of 4 R d4_8 ∈ S; rw [vassiliev_d4_8_eq_d4_18]; exact h18
  · change VassilievModule.of 4 R d4_9 ∈ S; rw [vassiliev_d4_9_eq_d4_17]; exact h17
  · change VassilievModule.of 4 R d4_10 ∈ S; rw [vassiliev_d4_10_eq_d4_17]; exact h17
  · change VassilievModule.of 4 R d4_11 ∈ S; rw [vassiliev_d4_11_eq_d4_15]; exact h15
  · change VassilievModule.of 4 R d4_12 ∈ S; rw [vassiliev_d4_12_eq_d4_15]; exact h15
  · change VassilievModule.of 4 R d4_13 ∈ S; rw [vassiliev_d4_13_relation]
    exact sub_mem (Submodule.smul_mem _ _ h15) h17
  · change VassilievModule.of 4 R d4_14 ∈ S; rw [vassiliev_d4_14_eq_d4_17]; exact h17
  · exact h15
  · change VassilievModule.of 4 R d4_16 ∈ S; rw [vassiliev_d4_16_eq_d4_18]; exact h18
  · exact h17
  · exact h18

private theorem vassiliev_dual_eq_zero_of_of4 {R : Type*} [CommRing R]
    {φ : VassilievModule 4 R →ₗ[R] R}
    (hφ : ∀ c : ChordDiagram 4, φ (VassilievModule.of 4 R c) = 0) : φ = 0 := by
  refine (VassilievModule.liftEquiv 4 R).symm.injective (Subtype.ext (funext fun c ↦ ?_))
  have h1 := VassilievModule.liftEquiv_of ((VassilievModule.liftEquiv 4 R).symm φ) c
  have h2 := VassilievModule.liftEquiv_of ((VassilievModule.liftEquiv 4 R).symm 0) c
  simp only [Equiv.apply_symm_apply, LinearMap.zero_apply, hφ c] at h1 h2
  exact h1.symm.trans h2

/-- Over any field `K`, the six classes `d4_3, d4_6, d4_7, d4_15, d4_17, d4_18` span
`VassilievModule 4 K`. -/
theorem span_vassiliev_four (K : Type*) [Field K] :
    Submodule.span K (Set.range
      ![VassilievModule.of 4 K d4_3, VassilievModule.of 4 K d4_6, VassilievModule.of 4 K d4_7,
        VassilievModule.of 4 K d4_15, VassilievModule.of 4 K d4_17,
        VassilievModule.of 4 K d4_18]) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  exact hφ_ne (vassiliev_dual_eq_zero_of_of4 fun d ↦
    LinearMap.mem_ker.mp (hφ_ker (of_mem_span_vassiliev_four K d)))

/-- Canonical `6`-element `K`-basis `{d4_3, d4_6, d4_7, d4_15, d4_17, d4_18}` of
`VassilievModule 4 K` over any field `K`. -/
noncomputable def vassilievBasis4 (K : Type*) [Field K] :
    Module.Basis (Fin 6) K (VassilievModule 4 K) :=
  Module.Basis.mk (linearIndependent_vassiliev_four K) (le_of_eq (span_vassiliev_four K).symm)

/-- Evaluation of `vassilievBasis4 K`. -/
@[simp] theorem vassilievBasis4_apply (K : Type*) [Field K] (i : Fin 6) :
    vassilievBasis4 K i =
      ![VassilievModule.of 4 K d4_3, VassilievModule.of 4 K d4_6, VassilievModule.of 4 K d4_7,
        VassilievModule.of 4 K d4_15, VassilievModule.of 4 K d4_17,
        VassilievModule.of 4 K d4_18] i :=
  Module.Basis.mk_apply _ _ i

/-- `VassilievModule 4 ℚ` has dimension `6`. -/
theorem finrank_vassilievModule_four : Module.finrank ℚ (VassilievModule 4 ℚ) = 6 := by
  rw [Module.finrank_eq_card_basis (vassilievBasis4 ℚ), Fintype.card_fin]

/-- Consistency check: `partialDualGenusPoly` satisfies the `(4T)` basis relation for `d4_1`. -/
theorem partialDualGenusPoly_d4_1_identity :
    d4_1.partialDualGenusPoly =
      d4_3.partialDualGenusPoly + 2 * d4_6.partialDualGenusPoly -
        d4_7.partialDualGenusPoly - 2 * d4_15.partialDualGenusPoly +
        d4_17.partialDualGenusPoly := by
  have hmap := congrArg (partialDualGenusPolyVassilievMap 4) (vassiliev_d4_1_relation (R := ℚ))
  simp only [map_add, map_sub, map_smul, partialDualGenusPolyVassilievMap_of] at hmap
  ext n
  refine Int.cast_injective (α := ℚ) ?_
  have hn := congrArg (fun p : Polynomial ℚ ↦ p.coeff n) hmap
  rw [show (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) from rfl]
  simpa [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.smul_eq_C_mul] using hn

end Papers.arxiv_2307_15211
