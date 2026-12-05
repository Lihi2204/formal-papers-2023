module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark E. AlSukaiti, Nafaa Chbili, "Alexander
   and Jones Polynomials of weaving 3-braid links and Whitney rank polynomials of Lucas
   lattice", arXiv:2303.11398, https://arxiv.org/abs/2303.11398v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11398.FoxConjectureFigure1
public import PaperLib.KnotTheory.BraidWord.Homogeneous
public import PaperLib.KnotTheory.PDCode.Alternating

import TauCeti.KnotTheory.BraidWord.Alexander.Ideal
import PaperLib.KnotTheory.BraidWord.Planarity
import PaperLib.KnotTheory.BraidWord.StrandPerm
import PaperLib.KnotTheory.RandomDiagram.AlexanderDeterminant
import PaperLib.KnotTheory.JonesPolynomial.SpecialValues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating Weaving 3-Braid Diagrams and Fox's Trapezoidal Conjecture

This module constructs explicit alternating 3-braid word representatives `weavingBraidWord n`
for the weaving braids $b_n = (\sigma_1 \sigma_2^{-1})^n$ and connects their closed PD-code
diagrams `(weavingBraidWord n).closure` directly to the Conway-normalized Alexander polynomial
and Fox's trapezoidal conjecture (`KnotTheory.FoxTrapezoidalConjecture`):

- `weavingBraidWord`: recursive 3-strand braid word for $(\sigma_1 \sigma_2^{-1})^n$, with
  `weavingBraidWord_zero`, `weavingBraidWord_succ`, `length_weavingBraidWord`,
  `toBraid_weavingBraidWord`, and `isAlternating_weavingBraidWord`.
- `isAlternating_closure_of_isAlternating`: general theorem showing that the PD-code closure
  `w.closure.toPDCode` of any alternating braid word `w.IsAlternating` is an alternating PD-code.
- `isPlanar_closure_weavingBraidWord` and `isAlternating_closure_weavingBraidWord`: planarity and
  alternation of `(weavingBraidWord n).closure.toPDCode`.
- `componentCount_weavingLink_eq` and `componentCount_closure_weavingBraidWord_eq_one_iff`:
  component count of $W(3,n)$ equals $3$ when $3 \mid n$ and $1$ when $3 \nmid n$.
- `normalizedAlexanderPoly_closure_weavingBraidWord`: for $3 \nmid n$, identification of the
  diagram-level Conway-normalized Alexander polynomial
  `(weavingBraidWord n).closure.normalizedAlexanderPoly` with the alternating-sign Laurent
  polynomial of Theorem 1.2(1).
- `isTrapezoidalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture_of_not_dvd` and
  `isUnimodalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture_of_not_dvd`: unconditional
  diagram-level specialization of `KnotTheory.FoxTrapezoidalConjecture` to all weaving knots
  $W(3,n)$ ($3 \nmid n$).
-/

@[expose] public section

namespace Papers.arxiv_2303_11398

open _root_.TauCeti _root_.TauCeti.BraidGroup _root_.TauCeti.KnotTheory PaperLib.KnotTheory
open scoped LaurentPolynomial

/-! ### 1. Alternating Braid Word for $W(3,n)$ and Closure Alternation -/

/-- Recursive 3-strand braid word representing the classical weaving braid
$b_n = (\sigma_1 \sigma_2^{-1})^n \in B_3$. -/
def weavingBraidWord : ℕ → BraidWord 3
  | 0 => []
  | n + 1 => (0, 1) :: (1, -1) :: weavingBraidWord n

/-- The 0-th weaving braid word is empty. -/
@[simp]
lemma weavingBraidWord_zero : weavingBraidWord 0 = [] := rfl

/-- Inductive step for `weavingBraidWord`. -/
lemma weavingBraidWord_succ (n : ℕ) :
    weavingBraidWord (n + 1) = (0, 1) :: (1, -1) :: weavingBraidWord n := rfl

/-- The weaving braid word for $W(3,n)$ has length $2n$. -/
@[simp]
lemma length_weavingBraidWord (n : ℕ) : (weavingBraidWord n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weavingBraidWord_succ, List.length_cons, List.length_cons, ih]
    omega

private lemma weavingStep_one :
    weavingStep 1 = sigma (n := 3) (0 : Fin 2) * (sigma (n := 3) (1 : Fin 2))⁻¹ := by
  have h0 : weavingStep 1 =
      (sigma (n := 3) (0 : Fin 2)) ^ 1 * ((sigma (n := 3) (1 : Fin 2))⁻¹) ^ 1 := rfl
  rw [h0, pow_one, pow_one]

/-- Evaluating `weavingBraidWord n` in `BraidGroup 3` recovers `weavingBraid n`. -/
theorem toBraid_weavingBraidWord (n : ℕ) : (weavingBraidWord n).toBraid = weavingBraid n := by
  induction n with
  | zero =>
    rw [weavingBraidWord_zero, TauCeti.BraidWord.toBraid_nil, weavingBraid_def,
      generalizedWeavingBraid_def, pow_zero]
  | succ n ih =>
    rw [weavingBraidWord_succ, TauCeti.BraidWord.toBraid_cons, TauCeti.BraidWord.toBraid_cons, ih]
    simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg_one]
    rw [weavingBraid_def (n + 1), generalizedWeavingBraid_def (n + 1) 1, pow_succ',
      ← generalizedWeavingBraid_def n 1, ← weavingBraid_def n, weavingStep_one, mul_assoc]

private lemma mem_weavingBraidWord {n : ℕ} {x : Fin (3 - 1) × ℤˣ}
    (hx : x ∈ weavingBraidWord n) : x = (0, 1) ∨ x = (1, -1) := by
  induction n with
  | zero =>
    rw [weavingBraidWord_zero] at hx
    exact False.elim (List.not_mem_nil hx)
  | succ n ih =>
    rw [weavingBraidWord_succ, List.mem_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih hx

/-- Every `weavingBraidWord n` is an alternating braid word (`η = 1`). -/
theorem isAlternating_weavingBraidWord (n : ℕ) : (weavingBraidWord n).IsAlternating := by
  rw [TauCeti.BraidWord.isAlternating_iff]
  refine ⟨1, fun x hx ↦ ?_⟩
  rcases mem_weavingBraidWord hx with rfl | rfl <;> decide

private lemma neg_one_pow_units_eq_one_iff_even (m : ℕ) :
    ((-1 : ℤˣ) ^ m = 1) ↔ Even m := by
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨r, rfl⟩ := hm
    simp [← two_mul, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide]
  · obtain ⟨r, rfl⟩ := hm
    have hpow : (-1 : ℤˣ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, one_mul]
    rw [hpow]
    have hodd : ¬ Even (2 * r + 1) := by
      intro ⟨k, hk⟩
      omega
    simp [hodd, show (-1 : ℤˣ) ≠ 1 by decide]

private lemma mul_neg_one_pow_eq_one_iff (m : ℕ) (η : ℤˣ) :
    ((-1 : ℤˣ) ^ m * η = 1) ↔ (Even m ↔ η = 1) := by
  have h1 : ((-1 : ℤˣ) ^ m = 1) ↔ Even m := neg_one_pow_units_eq_one_iff_even m
  rcases Int.units_eq_one_or η with rfl | rfl
  · simp [h1]
  · have hneg : (-1 : ℤˣ) ^ m * (-1 : ℤˣ) = 1 ↔ (-1 : ℤˣ) ^ m = -1 := by
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ m) with h | h <;> rw [h] <;> decide
    have hneq : ((-1 : ℤˣ) ^ m = -1) ↔ ¬ ((-1 : ℤˣ) ^ m = 1) := by
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ m) with h | h <;> rw [h] <;> decide
    rw [hneg, hneq, h1]
    have hfalse : (-1 : ℤˣ) ≠ 1 := by decide
    tauto

private lemma isOver_incomingSlot_of_isAlternating {n : ℕ} {w : BraidWord n}
    {η : ℤˣ} (hη : ∀ x ∈ w, x.2 = (-1) ^ (x.1 : ℕ) * η)
    {k : Fin w.length} {p : Fin n} (hk : k ∈ w.crossingsAt p) :
    w.closure.toPDCode.isOver k (w.incomingSlot k p) = decide (Even p.val ↔ η = 1) := by
  have hmem : w[k.1] ∈ w := List.getElem_mem k.isLt
  have hsign := hη w[k.1] hmem
  have hover : w.closure.toPDCode.overPair k = decide (w[k.1].2 = 1) := w.overPair_closure k
  rw [TauCeti.BraidWord.mem_crossingsAt] at hk
  rcases hk with hp | hp
  · rw [hp, w.incomingSlot_strand, TauCeti.PDCode.isOver_three, hover, hsign,
      TauCeti.BraidGroup.val_strand]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_iff]
      exact mul_neg_one_pow_eq_one_iff (w[k.1].1 : ℕ) η)
  · rw [hp, w.incomingSlot_strandSucc, TauCeti.PDCode.isOver_zero, hover, hsign,
      TauCeti.BraidGroup.val_strandSucc]
    exact Bool.eq_iff_iff.mpr (by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff,
        mul_neg_one_pow_eq_one_iff, Nat.even_add_one]
      tauto)

private lemma isOver_outgoingSlot_eq_not_incomingSlot {n : ℕ} {w : BraidWord n}
    {k : Fin w.length} {p : Fin n} (hk : k ∈ w.crossingsAt p) :
    w.closure.toPDCode.isOver k (w.outgoingSlot k p) =
      !w.closure.toPDCode.isOver k (w.incomingSlot k p) := by
  rw [TauCeti.BraidWord.mem_crossingsAt] at hk
  rcases hk with rfl | rfl
  · rw [w.outgoingSlot_strand, w.incomingSlot_strand, TauCeti.PDCode.isOver_two,
      TauCeti.PDCode.isOver_three]
  · rw [w.outgoingSlot_strandSucc, w.incomingSlot_strandSucc, TauCeti.PDCode.isOver_one,
      TauCeti.PDCode.isOver_zero, Bool.not_not]

private lemma halfEdgeIsOver_closure_crossingSlotEquiv {n : ℕ} (w : BraidWord n)
    (j : Fin w.length) (s : Fin 4) :
    w.closure.toPDCode.halfEdgeIsOver (TauCeti.PDCode.crossingSlotEquiv w.length (j, s)) =
      w.closure.toPDCode.isOver j s := by
  have h := TauCeti.PDCode.halfEdgeIsOver_halfEdge_crossingSlotEquiv w.closure.toPDCode j s
  have hh : w.closure.toPDCode.halfEdge = 1 := w.halfEdge_closure
  rwa [hh, Equiv.Perm.one_apply] at h

/-- The PD-code closure of any alternating braid word is an alternating PD-code. -/
theorem isAlternating_closure_of_isAlternating {n : ℕ} {w : BraidWord n}
    (hw : w.IsAlternating) : w.closure.toPDCode.IsAlternating := by
  obtain ⟨η, hη⟩ := TauCeti.BraidWord.isAlternating_iff.mp hw
  rw [TauCeti.PDCode.isAlternating_iff]
  intro h
  obtain ⟨⟨j, slot⟩, rfl⟩ := (TauCeti.PDCode.crossingSlotEquiv w.length).surjective h
  have hinc_over {k : Fin w.length} {p : Fin n} (hk : k ∈ w.crossingsAt p) :
      w.closure.toPDCode.halfEdgeIsOver
        (TauCeti.PDCode.crossingSlotEquiv w.length (k, w.incomingSlot k p)) =
      decide (Even p.val ↔ η = 1) := by
    rw [halfEdgeIsOver_closure_crossingSlotEquiv]
    exact isOver_incomingSlot_of_isAlternating hη hk
  have hout_over {k : Fin w.length} {p : Fin n} (hk : k ∈ w.crossingsAt p) :
      w.closure.toPDCode.halfEdgeIsOver
        (TauCeti.PDCode.crossingSlotEquiv w.length (k, w.outgoingSlot k p)) =
      !decide (Even p.val ↔ η = 1) := by
    rw [halfEdgeIsOver_closure_crossingSlotEquiv, isOver_outgoingSlot_eq_not_incomingSlot hk]
    exact congrArg Bool.not (isOver_incomingSlot_of_isAlternating hη hk)
  have hslot : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by
    fin_cases slot <;> simp
  rcases hslot with rfl | rfl | rfl | rfl
  · have hmem : (w.nextCrossing (strandSucc w[j.1].1)).symm j ∈
        w.crossingsAt (strandSucc w[j.1].1) :=
      w.nextCrossing_symm_mem_crossingsAt_iff.mpr (w.mem_crossingsAt_strandSucc j)
    have hedge : w.closure.toPDCode.edgePair.val
        (TauCeti.PDCode.crossingSlotEquiv w.length (j, 0)) =
        TauCeti.PDCode.crossingSlotEquiv w.length
          ((w.nextCrossing (strandSucc w[j.1].1)).symm j,
            w.outgoingSlot ((w.nextCrossing (strandSucc w[j.1].1)).symm j)
              (strandSucc w[j.1].1)) :=
      w.edgePair_closure_crossingSlotEquiv_zero j
    rw [hedge, hout_over hmem]
    have h0 : (0 : Fin 4) = w.incomingSlot j (strandSucc w[j.1].1) :=
      (w.incomingSlot_strandSucc j).symm
    rw [h0, hinc_over (w.mem_crossingsAt_strandSucc j)]
  · have hmem : w.nextCrossing (strandSucc w[j.1].1) j ∈
        w.crossingsAt (strandSucc w[j.1].1) :=
      w.nextCrossing_mem_crossingsAt_iff.mpr (w.mem_crossingsAt_strandSucc j)
    have hedge : w.closure.toPDCode.edgePair.val
        (TauCeti.PDCode.crossingSlotEquiv w.length (j, 1)) =
        TauCeti.PDCode.crossingSlotEquiv w.length
          (w.nextCrossing (strandSucc w[j.1].1) j,
            w.incomingSlot (w.nextCrossing (strandSucc w[j.1].1) j)
              (strandSucc w[j.1].1)) :=
      w.edgePair_closure_crossingSlotEquiv_one j
    rw [hedge, hinc_over hmem]
    have h1 : (1 : Fin 4) = w.outgoingSlot j (strandSucc w[j.1].1) :=
      (w.outgoingSlot_strandSucc j).symm
    rw [h1, hout_over (w.mem_crossingsAt_strandSucc j), Bool.not_not]
  · have hmem : w.nextCrossing (strand w[j.1].1) j ∈ w.crossingsAt (strand w[j.1].1) :=
      w.nextCrossing_mem_crossingsAt_iff.mpr (w.mem_crossingsAt_strand j)
    have hedge : w.closure.toPDCode.edgePair.val
        (TauCeti.PDCode.crossingSlotEquiv w.length (j, 2)) =
        TauCeti.PDCode.crossingSlotEquiv w.length
          (w.nextCrossing (strand w[j.1].1) j,
            w.incomingSlot (w.nextCrossing (strand w[j.1].1) j) (strand w[j.1].1)) :=
      w.edgePair_closure_crossingSlotEquiv_two j
    rw [hedge, hinc_over hmem]
    have h2 : (2 : Fin 4) = w.outgoingSlot j (strand w[j.1].1) :=
      (w.outgoingSlot_strand j).symm
    rw [h2, hout_over (w.mem_crossingsAt_strand j), Bool.not_not]
  · have hmem : (w.nextCrossing (strand w[j.1].1)).symm j ∈ w.crossingsAt (strand w[j.1].1) :=
      w.nextCrossing_symm_mem_crossingsAt_iff.mpr (w.mem_crossingsAt_strand j)
    have hedge : w.closure.toPDCode.edgePair.val
        (TauCeti.PDCode.crossingSlotEquiv w.length (j, 3)) =
        TauCeti.PDCode.crossingSlotEquiv w.length
          ((w.nextCrossing (strand w[j.1].1)).symm j,
            w.outgoingSlot ((w.nextCrossing (strand w[j.1].1)).symm j) (strand w[j.1].1)) :=
      w.edgePair_closure_crossingSlotEquiv_three j
    rw [hedge, hout_over hmem]
    have h3 : (3 : Fin 4) = w.incomingSlot j (strand w[j.1].1) :=
      (w.incomingSlot_strand j).symm
    rw [h3, hinc_over (w.mem_crossingsAt_strand j)]

/-- The PD-code closure `(weavingBraidWord n).closure.toPDCode` is planar. -/
theorem isPlanar_closure_weavingBraidWord (n : ℕ) :
    (weavingBraidWord n).closure.toPDCode.IsPlanar :=
  TauCeti.BraidWord.isPlanar_closure (weavingBraidWord n)

/-- The PD-code closure `(weavingBraidWord n).closure.toPDCode` is alternating. -/
theorem isAlternating_closure_weavingBraidWord (n : ℕ) :
    (weavingBraidWord n).closure.toPDCode.IsAlternating :=
  isAlternating_closure_of_isAlternating (isAlternating_weavingBraidWord n)

/-! ### 2. Component Count of $W(3,n)$ -/

private def weavingStepPerm : Equiv.Perm (Fin 3) :=
  permHom 3 (weavingStep 1)

private lemma weavingStepPerm_eq :
    weavingStepPerm = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
  rw [show weavingStepPerm = permHom 3 (weavingStep 1) from rfl, weavingStep_one]
  simp only [map_mul, map_inv, permHom_sigma]
  have hs0 : strand (n := 3) 0 = 0 := Fin.ext (by simp)
  have hs1 : strandSucc (n := 3) 0 = 1 := Fin.ext (by simp)
  have hs1' : strand (n := 3) 1 = 1 := Fin.ext (by simp)
  have hs2 : strandSucc (n := 3) 1 = 2 := Fin.ext (by simp)
  have h0 : transposition (n := 3) (0 : Fin 2) = Equiv.swap (0 : Fin 3) 1 := by
    rw [TauCeti.BraidGroup.transposition_eq_swap, hs0, hs1]
  have h1 : transposition (n := 3) (1 : Fin 2) = Equiv.swap (1 : Fin 3) 2 := by
    rw [TauCeti.BraidGroup.transposition_eq_swap, hs1', hs2]
  rw [h0, h1, Equiv.swap_inv]

private lemma weavingStepPerm_pow_three : weavingStepPerm ^ 3 = 1 := by
  rw [weavingStepPerm_eq]
  ext x
  fin_cases x <;> decide

private lemma weavingStepPerm_sameCycle_one (x y : Fin 3) :
    weavingStepPerm.SameCycle x y := by
  rw [weavingStepPerm_eq]
  fin_cases x <;> fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, rfl⟩

private lemma weavingStepPerm_sameCycle_two (x y : Fin 3) :
    (weavingStepPerm ^ 2).SameCycle x y := by
  rw [weavingStepPerm_eq]
  fin_cases x <;> fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, rfl⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, rfl⟩

/-- The weaving 3-braid link $W(3,n)$ has $3$ components when $3 \mid n$ and $1$ component when
$3 \nmid n$. -/
theorem componentCount_weavingLink_eq (n : ℕ) :
    (weavingLink n).componentCount = if 3 ∣ n then 3 else 1 := by
  rw [TauCeti.MarkovBraid.componentCount_eq_orbitCount, weavingLink_def]
  dsimp only
  rw [weavingBraid_def, generalizedWeavingBraid_def, map_pow]
  change orbitCount (weavingStepPerm ^ n) = if 3 ∣ n then 3 else 1
  have hmod : weavingStepPerm ^ n = weavingStepPerm ^ (n % 3) := by
    have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, weavingStepPerm_pow_three, one_pow, one_mul]
  rw [hmod]
  split_ifs with hdvd
  · have hrem : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hrem, pow_zero, TauCeti.orbitCount_one, Nat.card_fin]
  · have hcases : n % 3 = 1 ∨ n % 3 = 2 := by omega
    have hle : orbitCount (weavingStepPerm ^ (n % 3)) ≤ 1 := by
      rw [TauCeti.orbitCount_le_one_iff]
      rcases hcases with hr | hr
      · rw [hr, pow_one]
        exact weavingStepPerm_sameCycle_one
      · rw [hr]
        exact weavingStepPerm_sameCycle_two
    have hpos : 0 < orbitCount (weavingStepPerm ^ (n % 3)) :=
      Equiv.Perm.orbitCount_pos _
    omega

/-- The closure of `weavingBraidWord n` is a knot (has $1$ component) if and only if
$3 \nmid n$. -/
theorem componentCount_closure_weavingBraidWord_eq_one_iff (n : ℕ) :
    (weavingBraidWord n).closure.componentCount = 1 ↔ ¬ 3 ∣ n := by
  have hmarkov : (weavingBraidWord n).closure.componentCount = (weavingLink n).componentCount := by
    rw [TauCeti.BraidWord.componentCount_closure_eq_markov, toBraid_weavingBraidWord]
    rfl
  rw [hmarkov, componentCount_weavingLink_eq]
  split_ifs <;> omega

/-! ### 3. Normalized Alexander Polynomial of `(weavingBraidWord n).closure` and Conjecture 1.1 -/

private lemma halfExponentCompress_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → LaurentPolynomial R) :
    halfExponentCompress (∑ i ∈ s, f i) = ∑ i ∈ s, halfExponentCompress (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma evalOne_eval₂_sq (p : LaurentPolynomial ℤ) :
    (LaurentPolynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.genericUnit ℤ ^ 2) p).evalOne =
      p.evalOne := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T m r =>
    have hm :
        ((LaurentPolynomial.genericUnit ℤ ^ 2 : (LaurentPolynomial ℤ)ˣ) ^ m :
          (LaurentPolynomial ℤ)ˣ).val = LaurentPolynomial.T (2 * m) := by
      rw [← zpow_natCast, ← zpow_mul, show ((2 : ℕ) : ℤ) * m = 2 * m by ring]
      exact LaurentPolynomial.genericUnit_zpow_val ℤ (2 * m)
    simp [LaurentPolynomial.eval₂_T, hm]

private lemma coeff_weavingAlexanderSum (n : ℕ) (z : ℤ) :
    (((-1 : ℤ) ^ (n - 1)) • ∑ k : Fin (2 * (n - 1) + 1),
      LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
        LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))).coeff z =
      if -((n - 1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((n - 1 : ℕ) : ℤ) then
        (-1 : ℤ) ^ (n - 1) *
          (weavingAlexanderCoeff n (z + ((n - 1 : ℕ) : ℤ)).toNat *
            (-1 : ℤ) ^ (z + ((n - 1 : ℕ) : ℤ)).toNat)
      else 0 := by
  have hsmul :
      (((-1 : ℤ) ^ (n - 1)) • ∑ k : Fin (2 * (n - 1) + 1),
        LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
          LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))).coeff z =
      (-1 : ℤ) ^ (n - 1) * (∑ k : Fin (2 * (n - 1) + 1),
        LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
          LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))).coeff z := by
    rw [Algebra.smul_def]
    exact LaurentPolynomial.coeff_C_mul _ _ z
  rw [hsmul]
  have hsum :
      (∑ k : Fin (2 * (n - 1) + 1),
        LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
          LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))).coeff z =
      ∑ k : Fin (2 * (n - 1) + 1),
        (LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
          LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))).coeff z := by
    rw [AddMonoidAlgebra.coeff_sum]
    induction (Finset.univ : Finset (Fin (2 * (n - 1) + 1))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
  rw [hsum]
  simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs with h
  · let k₀ : Fin (2 * (n - 1) + 1) := ⟨(z + ((n - 1 : ℕ) : ℤ)).toNat, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hidx : ((k₀ : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) = z := by
        dsimp only [k₀]
        omega
      rw [ite_eq_left hidx]
    · intro k _ hk_ne
      split_ifs with hk_eq
      · have hk_val : (k : ℕ) = (k₀ : ℕ) := by
          dsimp only [k₀]
          omega
        exact absurd (Fin.ext hk_val) hk_ne
      · rfl
    · intro hk_not
      exact absurd (Finset.mem_univ k₀) hk_not
  · rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk_eq
    · omega
    · rfl

/-- For every $n$ with $3 \nmid n$, the Conway-normalized Alexander polynomial of the planar
alternating knot diagram `(weavingBraidWord n).closure` equals the explicit weaving Alexander
polynomial $\Delta_{W(3,n)}(t)$ in the alternating-sign convention of Conjecture 1.1. -/
theorem normalizedAlexanderPoly_closure_weavingBraidWord {n : ℕ} (hn : ¬ 3 ∣ n) :
    (weavingBraidWord n).closure.normalizedAlexanderPoly =
      ((-1 : ℤ) ^ (n - 1)) •
        ∑ k : Fin (2 * (n - 1) + 1),
          LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
            LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact hn (dvd_zero 3)
  let D : TauCeti.OrientedPDCode (weavingBraidWord n).length := (weavingBraidWord n).closure
  let T1 : (LaurentPolynomial ℤ)ˣ := LaurentPolynomial.genericUnit ℤ
  let Q : LaurentPolynomial ℤ := (weavingLink n).normalizedBurauAlexander T1
  let P : LaurentPolynomial ℤ := halfExponentCompress Q
  let φ : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
    LaurentPolynomial.eval₂ LaurentPolynomial.C (T1 ^ 2)
  let B : LaurentPolynomial ℤ :=
    (weavingLink n).burauAlexander (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have hφ_unit : Units.map φ.toMonoidHom (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit = T1 ^ 2 := by
    ext
    simp [φ, T1, LaurentPolynomial.eval₂_T, LaurentPolynomial.genericUnit_val]
  have hQ_eq : Q = φ (LaurentPolynomial.T (-1) * B) := by
    dsimp only [Q]
    rw [weavingLink_def, TauCeti.MarkovBraid.normalizedBurauAlexander_def]
    dsimp only
    rw [exponentSum_weavingBraid, zero_add]
    have hneg1 : (-1 : LaurentPolynomial ℤ) ^ 2 = 1 := by norm_num
    have hT2 : ((T1 ^ (-((2 : ℕ) : ℤ)) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T (-2) := by
      rw [show (-((2 : ℕ) : ℤ)) = -2 by norm_num]
      exact LaurentPolynomial.genericUnit_zpow_val ℤ (-2)
    have hφ_Tneg1 : φ (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-2) := by
      dsimp only [φ]
      rw [LaurentPolynomial.eval₂_T, ← zpow_natCast T1 2, ← zpow_mul,
        show ((2 : ℕ) : ℤ) * (-1 : ℤ) = -2 by norm_num]
      exact LaurentPolynomial.genericUnit_zpow_val ℤ (-2)
    have hφ_B : φ B = (⟨2, weavingBraid n⟩ : TauCeti.MarkovBraid).burauAlexander (T1 ^ 2) := by
      dsimp only [B]
      rw [weavingLink_def, TauCeti.MarkovBraid.map_burauAlexander φ, hφ_unit]
    rw [hneg1, one_mul, hT2, map_mul, hφ_Tneg1, hφ_B]
  have hP_eq : P = LaurentPolynomial.T (-1) * B := by
    dsimp only [P]
    rw [hQ_eq]
    exact halfExponentCompress_eval₂_sq _
  have hP_explicit :
      P = ((-1 : ℤ) ^ (n - 1)) •
        ∑ k : Fin (2 * (n - 1) + 1),
          LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
            LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
    dsimp only [P, Q, T1]
    rw [normalizedBurauAlexander_weavingLink_T1_eq_sum hn1, halfExponentCompress_smul,
      halfExponentCompress_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [halfExponentCompress_C_mul, halfExponentCompress_T_two_mul]
  have hspan_PB : Ideal.span {P} = Ideal.span {B} := by
    rw [hP_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      (associated_unit_mul_left B (LaurentPolynomial.T (-1)) (LaurentPolynomial.isUnit_T (-1)))
  have hB_ideal : Ideal.span {B} = D.elementaryIdeal 1 := by
    dsimp only [D, B]
    rw [TauCeti.BraidWord.elementaryIdeal_closure_one_eq_span_burauAlexander (weavingBraidWord n),
      toBraid_weavingBraidWord]
    rfl
  have hp : D.toPDCode.IsPlanar := isPlanar_closure_weavingBraidWord n
  have hc : D.componentCount = 1 := (componentCount_closure_weavingBraidWord_eq_one_iff n).mpr hn
  have hspan : Ideal.span {D.normalizedAlexanderPoly} = Ideal.span {P} := by
    rw [D.span_singleton_normalizedAlexanderPoly hp hc, ← hB_ideal, ← hspan_PB]
  have hQ_evalOne : Q.evalOne = 1 := by
    let ev1 : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.evalOne
    dsimp only [Q]
    change ev1 ((weavingLink n).normalizedBurauAlexander T1) = 1
    rw [TauCeti.MarkovBraid.map_normalizedBurauAlexander ev1]
    have hunit1 : Units.map ev1.toMonoidHom T1 = (1 : ℤˣ) := by
      ext
      simp [ev1, T1, LaurentPolynomial.genericUnit_val]
    rw [hunit1, TauCeti.MarkovBraid.normalizedBurauAlexander_one_param,
      componentCount_weavingLink_eq n, ite_eq_right hn, ite_eq_left rfl]
  have hP_evalOne : P.evalOne = 1 := by
    have h1 : Q.evalOne = (LaurentPolynomial.T (-1) * B).evalOne := by
      rw [hQ_eq]
      exact evalOne_eval₂_sq _
    rw [← hP_eq] at h1
    rw [← h1, hQ_evalOne]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hP_evalOne
    exact one_ne_zero hP_evalOne.symm
  have ha0 : weavingAlexanderCoeff n 0 = 1 := by
    have h := weavingAlexanderCoeff_add_prev_three hn1 0
    simpa [foldedLucasWhitneyCoeff_zero_right hn1] using h
  have ha_end : weavingAlexanderCoeff n (2 * (n - 1)) = 1 := by
    have hsym := weavingAlexanderCoeff_symm hn1 (k := 0) (by omega)
    have hsub : 2 * n - 2 - 0 = 2 * (n - 1) := by omega
    rw [hsub, ha0] at hsym
    exact hsym
  have hmin : PaperLib.LaurentPolynomial.minExp P = -((n - 1 : ℕ) : ℤ) := by
    refine (PaperLib.LaurentPolynomial.minExp_eq_iff hP0 (-((n - 1 : ℕ) : ℤ))).mpr
      ⟨?_, fun m hm ↦ ?_⟩
    · rw [hP_explicit, coeff_weavingAlexanderSum]
      have hcond : -((n - 1 : ℕ) : ℤ) ≤ -((n - 1 : ℕ) : ℤ) ∧
          -((n - 1 : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_left hcond]
      simp [ha0]
    · rw [hP_explicit, coeff_weavingAlexanderSum]
      have hcond : ¬ (-((n - 1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((n - 1 : ℕ) : ℤ)) := by omega
      rw [ite_eq_right hcond]
  have hmax : PaperLib.LaurentPolynomial.maxExp P = ((n - 1 : ℕ) : ℤ) := by
    refine (PaperLib.LaurentPolynomial.maxExp_eq_iff hP0 ((n - 1 : ℕ) : ℤ)).mpr
      ⟨?_, fun m hm ↦ ?_⟩
    · rw [hP_explicit, coeff_weavingAlexanderSum]
      have hcond : -((n - 1 : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) ∧
          ((n - 1 : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_left hcond]
      have hidx : (((n - 1 : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ)).toNat = 2 * (n - 1) := by omega
      rw [hidx, ha_end, one_mul]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    · rw [hP_explicit, coeff_weavingAlexanderSum]
      have hcond : ¬ (-((n - 1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((n - 1 : ℕ) : ℤ)) := by omega
      rw [ite_eq_right hcond]
  have hnormP : TauCeti.normalizeAlexanderLaurent P = P := by
    rw [TauCeti.normalizeAlexanderLaurent_def, hP_evalOne, hmin, hmax]
    simp
  have hD_eq : D.normalizedAlexanderPoly = P := by
    have heq := TauCeti.normalizeAlexanderLaurent_eq_of_span_singleton_eq hspan
      (.inl (D.evalOne_normalizedAlexanderPoly hp hc))
    rwa [D.normalizeAlexanderLaurent_normalizedAlexanderPoly hp hc, hnormP] at heq
  exact hD_eq.trans hP_explicit

/-- Direct specialization of `KnotTheory.FoxTrapezoidalConjecture` to `(weavingBraidWord n).closure`
for every $n$ with $3 \nmid n$: assuming Fox's trapezoidal conjecture, the weaving coefficient
sequence $k \mapsto \alpha_{n,k}$ satisfies `IsTrapezoidalFin`. -/
theorem isTrapezoidalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture_of_not_dvd
    (hfox : FoxTrapezoidalConjecture) {n : ℕ} (hn : ¬ 3 ∣ n) :
    IsTrapezoidalFin (fun k : Fin (2 * (n - 1) + 1) ↦ weavingAlexanderCoeff n k) := by
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact hn (dvd_zero 3)
  exact isTrapezoidalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture hfox
    (weavingBraidWord n).closure (isPlanar_closure_weavingBraidWord n)
    (isAlternating_closure_weavingBraidWord n)
    ((componentCount_closure_weavingBraidWord_eq_one_iff n).mpr hn)
    hn1 (normalizedAlexanderPoly_closure_weavingBraidWord hn)

/-- Direct specialization of `KnotTheory.FoxTrapezoidalConjecture` to `(weavingBraidWord n).closure`
for every $n$ with $3 \nmid n$: assuming Fox's trapezoidal conjecture, the weaving coefficient
sequence $k \mapsto \alpha_{n,k}$ satisfies `IsUnimodalFin`. -/
theorem isUnimodalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture_of_not_dvd
    (hfox : FoxTrapezoidalConjecture) {n : ℕ} (hn : ¬ 3 ∣ n) :
    IsUnimodalFin (fun k : Fin (2 * (n - 1) + 1) ↦ weavingAlexanderCoeff n k) :=
  (isTrapezoidalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture_of_not_dvd
    hfox hn).isUnimodalFin

end Papers.arxiv_2303_11398
