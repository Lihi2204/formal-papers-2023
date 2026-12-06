module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979v2,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19979.ABFTauRecurrence
public import Papers.arxiv_2310_19979.WheelBraidCrossings

/-!
# Presentation of the Reduced Alexander-Burau-Fox Module of Wheel Graph Diagrams

Constructs the explicit `ℤ[T;T⁻¹]`-linear isomorphism `reducedAbfWheelEquivCokernel` identifying
`ReducedABFModule (wheelDiagram n) (wheelBaseGen hn)` (`1 ≤ n`) with the row-relation cokernel of
`abfMatrix (T 1) (T (-1)) n` (Section 3, line 654).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.PDCode TauCeti.OrientedPDCode LaurentPolynomial Matrix

section ABFPresentation

/-- The positive Laurent monomial `T` in `ℤ[T;T⁻¹]`. -/
def tAbf : ℤ[T;T⁻¹] := LaurentPolynomial.T 1

/-- The negative Laurent monomial `T⁻¹` in `ℤ[T;T⁻¹]`. -/
def tAbfInv : ℤ[T;T⁻¹] := LaurentPolynomial.T (-1)

/-- Generator of `ABFModule (wheelDiagram n)` on strand `0` entering crossing `2k` (slot `3`). -/
def wheelAbfX (n : ℕ) (k : Fin n) : ABFModule (wheelDiagram n) :=
  (wheelDiagram n).alexanderGenerator
    (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 3)))

/-- Generator of `ABFModule (wheelDiagram n)` on strand `1` entering crossing `2k` (slot `0`). -/
def wheelAbfY (n : ℕ) (k : Fin n) : ABFModule (wheelDiagram n) :=
  (wheelDiagram n).alexanderGenerator
    (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 0)))

/-- Generator of `ABFModule (wheelDiagram n)` on strand `2` entering crossing `2k + 1`
(slot `0`). -/
def wheelAbfZ (n : ℕ) (k : Fin n) : ABFModule (wheelDiagram n) :=
  (wheelDiagram n).alexanderGenerator
    (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 0)))

theorem wheelAbfY_zero_eq_base {n : ℕ} (hn : 1 ≤ n) :
    wheelAbfY n ⟨0, hn⟩ = (wheelDiagram n).alexanderGenerator (wheelBaseGen hn) := by
  rw [wheelAbfY, wheelBaseGen_def]
  rfl

theorem wheelDiagram_alexanderWeight_even_zero {n k : ℕ} (hk : k < n) :
    (wheelDiagram n).alexanderWeight ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ 0 = tAbf := by
  have hletter := wheelBraidWord_getElem_even (n := n) hk
  have ho : (wheelDiagram n).isOver ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ 0 = false := by
    change (wheelBraidWord n).closure.isOver _ 0 = false
    rw [PDCode.isOver_def, BraidWord.overPair_closure, hletter]; decide
  have hor : (wheelDiagram n).orientation
      ((wheelDiagram n).crossing ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ 0) = false := by
    change (wheelBraidWord n).closure.orientation ((wheelBraidWord n).closure.crossing _ 0) = false
    rw [BraidWord.crossing_closure, BraidWord.orientation_closure]; decide
  have hcs : (wheelDiagram n).crossingSign ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ = 1 := by
    change (wheelBraidWord n).closure.crossingSign _ = 1
    rw [BraidWord.crossingSign_closure, hletter]; rfl
  rw [alexanderWeight_of_not_isOver _ ho, hor, hcs]
  simp [tAbf]

theorem wheelDiagram_alexanderWeight_odd_three {n k : ℕ} (hk : k < n) :
    (wheelDiagram n).alexanderWeight ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ 3 =
      tAbfInv := by
  have hletter := wheelBraidWord_getElem_odd (n := n) hk
  have ho :
      (wheelDiagram n).isOver ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ 3 = false := by
    change (wheelBraidWord n).closure.isOver _ 3 = false
    rw [PDCode.isOver_def, BraidWord.overPair_closure, hletter]; decide
  have hor : (wheelDiagram n).orientation
      ((wheelDiagram n).crossing ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ 3) = false := by
    change (wheelBraidWord n).closure.orientation ((wheelBraidWord n).closure.crossing _ 3) = false
    rw [BraidWord.crossing_closure, BraidWord.orientation_closure]; decide
  have hcs : (wheelDiagram n).crossingSign
      ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ = -1 := by
    change (wheelBraidWord n).closure.crossingSign _ = -1
    rw [BraidWord.crossingSign_closure, hletter]; rfl
  rw [alexanderWeight_of_not_isOver _ ho, hor, hcs]
  simp [tAbfInv]

theorem wheelAbf_slot_even_one (n : ℕ) (k : Fin n) :
    (wheelDiagram n).alexanderGenerator
      (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 1))) =
      wheelAbfX n k := by
  have hletter := wheelBraidWord_getElem_even (n := n) k.2
  have hover :
      (wheelDiagram n).isOver ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ 3 = true := by
    change (wheelBraidWord n).closure.isOver _ 3 = true
    rw [PDCode.isOver_def, BraidWord.overPair_closure, hletter]; decide
  have hrel := (wheelDiagram n).alexanderGenerator_crossing_add_two_of_isOver hover
  have hcr : ∀ s : Fin 4, (wheelDiagram n).crossing
      ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ s =
      crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, s) := fun s ↦ by
    change (wheelBraidWord n).closure.crossing _ s = _; rw [BraidWord.crossing_closure]
  rw [hcr, hcr] at hrel
  simpa [wheelAbfX] using hrel

theorem wheelAbf_slot_even_two (n : ℕ) (k : Fin n) :
    (wheelDiagram n).alexanderGenerator
      (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 2))) =
      (1 - tAbf) • wheelAbfX n k + tAbf • wheelAbfY n k := by
  have hrel := (wheelDiagram n).alexanderGenerator_crossing_add_two
    ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ 0
  have hcr : ∀ s : Fin 4, (wheelDiagram n).crossing
      ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ s =
      crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, s) := fun s ↦ by
    change (wheelBraidWord n).closure.crossing _ s = _; rw [BraidWord.crossing_closure]
  rw [hcr, hcr, hcr, wheelDiagram_alexanderWeight_even_zero k.2] at hrel
  simp only [zero_add] at hrel
  rw [wheelAbf_slot_even_one] at hrel
  change _ = tAbf • wheelAbfY n k + (1 - tAbf) • wheelAbfX n k at hrel
  rw [hrel]
  module

theorem wheelAbf_slot_odd_two (n : ℕ) (k : Fin n) :
    (wheelDiagram n).alexanderGenerator
      (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 2))) =
      wheelAbfZ n k := by
  have hletter := wheelBraidWord_getElem_odd (n := n) k.2
  have hover : (wheelDiagram n).isOver
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ 0 = true := by
    change (wheelBraidWord n).closure.isOver _ 0 = true
    rw [PDCode.isOver_def, BraidWord.overPair_closure, hletter]; decide
  have hrel := (wheelDiagram n).alexanderGenerator_crossing_add_two_of_isOver hover
  have hcr : ∀ s : Fin 4, (wheelDiagram n).crossing
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ s =
      crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, s) := fun s ↦ by
    change (wheelBraidWord n).closure.crossing _ s = _; rw [BraidWord.crossing_closure]
  rw [hcr, hcr] at hrel
  simpa [wheelAbfZ] using hrel

theorem wheelAbf_slot_odd_three (n : ℕ) (k : Fin n) :
    (wheelDiagram n).alexanderGenerator
      (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 3))) =
      wheelAbfX n k := by
  have h1 := (wheelDiagram n).alexanderGenerator_edgePair
    (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 1))
  have hletter := wheelBraidWord_getElem_even (n := n) k.2
  have hnext := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * k.1) (by omega)
  have hjl : 2 * k.1 + 1 ≠ 2 * n := by omega
  rw [dite_eq_right hjl] at hnext
  have hss : strandSucc ((wheelBraidWord n)[2 * k.1]'(by rw [length_wheelBraidWord]; omega)).1 =
      (1 : Fin 3) := by
    rw [hletter]; exact Fin.ext (by simp [val_strandSucc])
  have hin : (wheelBraidWord n).incomingSlot
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ 1 = 3 := by
    have hletter' := wheelBraidWord_getElem_odd (n := n) k.2
    have hp : (1 : Fin 3) = strand
        ((wheelBraidWord n)[2 * k.1 + 1]'(by rw [length_wheelBraidWord]; omega)).1 := by
      rw [hletter']; exact Fin.ext (by simp [val_strand])
    rw [hp]
    exact (wheelBraidWord n).incomingSlot_strand _
  have hep : (wheelDiagram n).edgePair.val
      (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 1)) =
      crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 3) := by
    change (wheelBraidWord n).closure.edgePair.val _ = _
    rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
    simp only [hss, hnext, hin]
  rw [hep, wheelAbf_slot_even_one] at h1
  exact h1

theorem wheelAbf_slot_odd_one (n : ℕ) (k : Fin n) :
    (wheelDiagram n).alexanderGenerator
      (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 1))) =
      tAbfInv • wheelAbfX n k + (1 - tAbfInv) • wheelAbfZ n k := by
  have hrel := (wheelDiagram n).alexanderGenerator_crossing_add_two
    ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ 3
  have hcr : ∀ s : Fin 4, (wheelDiagram n).crossing
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ s =
      crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, s) := fun s ↦ by
    change (wheelBraidWord n).closure.crossing _ s = _; rw [BraidWord.crossing_closure]
  rw [hcr, hcr, hcr, wheelDiagram_alexanderWeight_odd_three k.2] at hrel
  simp only [Fin.reduceAdd] at hrel
  rw [wheelAbf_slot_odd_three] at hrel
  exact hrel

theorem wheelAbfX_succ_mod (n : ℕ) (k : Fin n) :
    wheelAbfX n ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩ =
      (1 - tAbf) • wheelAbfX n k + tAbf • wheelAbfY n k := by
  have hkn : k.1 < n := k.2
  have hkmod_lt : (k.1 + 1) % n < n := Nat.mod_lt (k.1 + 1) k.pos
  have h2 := (wheelDiagram n).alexanderGenerator_edgePair
    (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 2))
  have hletter := wheelBraidWord_getElem_even (n := n) hkn
  have hs : strand ((wheelBraidWord n)[2 * k.1]'(by rw [length_wheelBraidWord]; omega)).1 =
      (0 : Fin 3) := by
    rw [hletter]; exact Fin.ext (by simp [val_strand])
  have hnext := nextCrossing_wheelBraidWord_zero (n := n) hkn
  have hidx : (wheelBraidWord n).nextCrossing 0
      ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ =
      ⟨2 * ((k.1 + 1) % n), by rw [length_wheelBraidWord]; omega⟩ := by
    rw [hnext]
    split_ifs with hkl
    · ext; simp [hkl]
    · ext; simp [Nat.mod_eq_of_lt (by omega : k.1 + 1 < n)]
  have hin : (wheelBraidWord n).incomingSlot
      ⟨2 * ((k.1 + 1) % n), by rw [length_wheelBraidWord]; omega⟩ 0 = 3 := by
    have hletter' := wheelBraidWord_getElem_even (n := n) hkmod_lt
    have hp : (0 : Fin 3) = strand
        ((wheelBraidWord n)[2 * ((k.1 + 1) % n)]'(by rw [length_wheelBraidWord]; omega)).1 := by
      rw [hletter']; exact Fin.ext (by simp [val_strand])
    rw [hp]
    exact (wheelBraidWord n).incomingSlot_strand _
  have hep : (wheelDiagram n).edgePair.val
      (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 2)) =
      crossingSlotEquiv _
        (⟨2 * ((k.1 + 1) % n), by rw [length_wheelBraidWord]; omega⟩, 3) := by
    change (wheelBraidWord n).closure.edgePair.val _ = _
    rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
    simp only [hs, hidx, hin]
  rw [hep, wheelAbf_slot_even_two] at h2
  exact h2

theorem wheelAbfY_succ_mod (n : ℕ) (k : Fin n) :
    wheelAbfY n ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩ = wheelAbfZ n k := by
  have hkn : k.1 < n := k.2
  have hkmod_lt : (k.1 + 1) % n < n := Nat.mod_lt (k.1 + 1) k.pos
  have h2 := (wheelDiagram n).alexanderGenerator_edgePair
    (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 2))
  have hletter := wheelBraidWord_getElem_odd (n := n) hkn
  have hs : strand ((wheelBraidWord n)[2 * k.1 + 1]'(by rw [length_wheelBraidWord]; omega)).1 =
      (1 : Fin 3) := by
    rw [hletter]; exact Fin.ext (by simp [val_strand])
  have hnext := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * k.1 + 1) (by omega)
  have hidx : (wheelBraidWord n).nextCrossing 1
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ =
      ⟨2 * ((k.1 + 1) % n), by rw [length_wheelBraidWord]; omega⟩ := by
    rw [hnext]
    split_ifs with hjl
    · have hk1 : k.1 + 1 = n := by omega
      ext; simp [hk1]
    · have hk1 : k.1 + 1 < n := by omega
      ext; simp [Nat.mod_eq_of_lt hk1]; omega
  have hin : (wheelBraidWord n).incomingSlot
      ⟨2 * ((k.1 + 1) % n), by rw [length_wheelBraidWord]; omega⟩ 1 = 0 := by
    have hletter' := wheelBraidWord_getElem_even (n := n) hkmod_lt
    have hp : (1 : Fin 3) = strandSucc
        ((wheelBraidWord n)[2 * ((k.1 + 1) % n)]'(by rw [length_wheelBraidWord]; omega)).1 := by
      rw [hletter']; exact Fin.ext (by simp [val_strandSucc])
    rw [hp]
    exact (wheelBraidWord n).incomingSlot_strandSucc _
  have hep : (wheelDiagram n).edgePair.val
      (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 2)) =
      crossingSlotEquiv _
        (⟨2 * ((k.1 + 1) % n), by rw [length_wheelBraidWord]; omega⟩, 0) := by
    change (wheelBraidWord n).closure.edgePair.val _ = _
    rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
    simp only [hs, hidx, hin]
  rw [hep, wheelAbf_slot_odd_two] at h2
  exact h2

theorem wheelAbfZ_succ_mod (n : ℕ) (k : Fin n) :
    wheelAbfZ n ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩ =
      tAbfInv • wheelAbfX n k + (1 - tAbfInv) • wheelAbfZ n k := by
  have hkn : k.1 < n := k.2
  have hkmod_lt : (k.1 + 1) % n < n := Nat.mod_lt (k.1 + 1) k.pos
  have h1 := (wheelDiagram n).alexanderGenerator_edgePair
    (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 1))
  have hletter := wheelBraidWord_getElem_odd (n := n) hkn
  have hss : strandSucc ((wheelBraidWord n)[2 * k.1 + 1]'(by rw [length_wheelBraidWord]; omega)).1 =
      (2 : Fin 3) := by
    rw [hletter]; exact Fin.ext (by simp [val_strandSucc])
  have hnext := nextCrossing_wheelBraidWord_two (n := n) hkn
  have hidx : (wheelBraidWord n).nextCrossing 2
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ =
      ⟨2 * ((k.1 + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩ := by
    rw [hnext]
    split_ifs with hkl
    · ext; simp [hkl]
    · ext; simp [Nat.mod_eq_of_lt (by omega : k.1 + 1 < n)]
  have hin : (wheelBraidWord n).incomingSlot
      ⟨2 * ((k.1 + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩ 2 = 0 := by
    have hletter' := wheelBraidWord_getElem_odd (n := n) hkmod_lt
    have hp : (2 : Fin 3) = strandSucc
        ((wheelBraidWord n)[2 * ((k.1 + 1) % n) + 1]'(by rw [length_wheelBraidWord]; omega)).1 := by
      rw [hletter']; exact Fin.ext (by simp [val_strandSucc])
    rw [hp]
    exact (wheelBraidWord n).incomingSlot_strandSucc _
  have hep : (wheelDiagram n).edgePair.val
      (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 1)) =
      crossingSlotEquiv _
        (⟨2 * ((k.1 + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩, 0) := by
    change (wheelBraidWord n).closure.edgePair.val _ = _
    rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
    simp only [hss, hidx, hin]
  rw [hep, wheelAbf_slot_odd_one] at h1
  exact h1

/-- Quotient projection onto the `ℤ[T;T⁻¹]`-cokernel of `tauAbfMatrix tAbf tAbfInv n`. -/
def tauAbfCokernelMk (n : ℕ) :
    (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) :=
  (matRowSpaceR (tauAbfMatrix tAbf tAbfInv n)).mkQ

/-- Step-`k` image of strand `0` in `MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n)`
with `y₀ = 0`. -/
def wheelTauCokernelX (n k : ℕ) : MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) :=
  tauAbfCokernelMk n ![1, 0] +
    (tauAbfPa tAbf tAbfInv k • tauAbfCokernelMk n ![1, 0] +
      tauAbfPc tAbf tAbfInv k • tauAbfCokernelMk n ![0, 1])

/-- Step-`k` image of strand `2` in `MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n)`
with `y₀ = 0`. -/
def wheelTauCokernelZ (n k : ℕ) : MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) :=
  tauAbfCokernelMk n ![0, 1] +
    (tauAbfQa tAbf tAbfInv k • tauAbfCokernelMk n ![1, 0] +
      tauAbfQc tAbf tAbfInv k • tauAbfCokernelMk n ![0, 1])

/-- Step-`k` image of strand `1` in `MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n)`
with `y₀ = 0`. -/
def wheelTauCokernelY (n k : ℕ) : MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) :=
  if k = 0 then 0 else wheelTauCokernelZ n (k - 1)

theorem wheelTauCokernelX_succ (n k : ℕ) :
    wheelTauCokernelX n (k + 1) =
      (1 - tAbf) • wheelTauCokernelX n k + tAbf • wheelTauCokernelY n k := by
  simp only [wheelTauCokernelX, wheelTauCokernelY, wheelTauCokernelZ, tauAbfP_succ_step,
    tauAbfPc_succ_step]
  cases k with
  | zero =>
    simp only [↓reduceIte, tauAbfPa_def, tauAbfPc_def, tauAbfP_zero, zero_smul, add_zero, smul_zero]
    module
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    module

theorem wheelTauCokernelZ_succ (n k : ℕ) :
    wheelTauCokernelZ n (k + 1) =
      tAbfInv • wheelTauCokernelX n k + (1 - tAbfInv) • wheelTauCokernelZ n k := by
  simp only [wheelTauCokernelX, wheelTauCokernelZ, tauAbfQa_succ_step, tauAbfQc_succ_step]
  module

theorem wheelTauCokernelX_eq_zero (n : ℕ) : wheelTauCokernelX n n = wheelTauCokernelX n 0 := by
  have hrow : tauAbfPa tAbf tAbfInv n • tauAbfCokernelMk n ![1, 0] +
      tauAbfPc tAbf tAbfInv n • tauAbfCokernelMk n ![0, 1] = 0 := by
    rw [← map_smul, ← map_smul, ← map_add]
    have hv : tauAbfPa tAbf tAbfInv n • (![1, 0] : Fin 2 → ℤ[T;T⁻¹]) +
        tauAbfPc tAbf tAbfInv n • ![0, 1] = tauAbfMatrix tAbf tAbfInv n 0 := by
      ext i; fin_cases i <;> simp [tauAbfMatrix_def]
    rw [hv, tauAbfCokernelMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨0, rfl⟩
  simp only [wheelTauCokernelX, hrow, add_zero]
  simp [tauAbfPa_def, tauAbfPc_def]

theorem wheelTauCokernelZ_eq_zero (n : ℕ) : wheelTauCokernelZ n n = wheelTauCokernelZ n 0 := by
  have hrow : tauAbfQa tAbf tAbfInv n • tauAbfCokernelMk n ![1, 0] +
      tauAbfQc tAbf tAbfInv n • tauAbfCokernelMk n ![0, 1] = 0 := by
    rw [← map_smul, ← map_smul, ← map_add]
    have hv : tauAbfQa tAbf tAbfInv n • (![1, 0] : Fin 2 → ℤ[T;T⁻¹]) +
        tauAbfQc tAbf tAbfInv n • ![0, 1] = tauAbfMatrix tAbf tAbfInv n 1 := by
      ext i; fin_cases i <;> simp [tauAbfMatrix_def]
    rw [hv, tauAbfCokernelMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨1, rfl⟩
  simp only [wheelTauCokernelZ, hrow, add_zero]
  simp [tauAbfQa_def, tauAbfQc_def]

private theorem tauAbf_row_combo_a {R : Type*} [CommRing R] (t tinv : R)
    (ht : t * tinv = 1) (m : ℕ) :
    tinv * tauAbfPa t tinv (m + 1) + t * tauAbfQa t tinv (m + 1) + tauAbfQa t tinv m = 0 := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, tauAbfPa_def, tauAbfQa_def, tauAbfP_one, tauAbfQ_one, tauAbfQ_zero]
    ring
  | succ m ih =>
    have hp := tauAbfP_succ_succ t tinv m 1 0
    have hq := tauAbfQ_succ t tinv (m + 1) 1 0
    simp only [← tauAbfPa_def, ← tauAbfQa_def, add_zero, sub_zero, Nat.add_assoc,
      Nat.reduceAdd] at hp hq
    rw [hp, hq]
    linear_combination ih + (tauAbfQa t tinv m - tauAbfQa t tinv (m + 1)) * ht

private theorem tauAbf_row_combo_c {R : Type*} [CommRing R] (t tinv : R)
    (ht : t * tinv = 1) (m : ℕ) :
    tinv * tauAbfPc t tinv (m + 1) + t * tauAbfQc t tinv (m + 1) + tauAbfQc t tinv m + 1 = 0 := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, tauAbfPc_def, tauAbfQc_def, tauAbfP_one, tauAbfQ_one, tauAbfQ_zero]
    linear_combination (-1) * ht
  | succ m ih =>
    have hp := tauAbfP_succ_succ t tinv m 0 1
    have hq := tauAbfQ_succ t tinv (m + 1) 0 1
    simp only [← tauAbfPc_def, ← tauAbfQc_def, add_zero, sub_zero, Nat.add_assoc,
      Nat.reduceAdd] at hp hq
    rw [hp, hq]
    linear_combination ih + (tauAbfQc t tinv m - tauAbfQc t tinv (m + 1)) * ht

theorem wheelTauCokernelY_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    wheelTauCokernelY n n = wheelTauCokernelY n 0 := by
  have hn0 : n ≠ 0 := by omega
  simp only [wheelTauCokernelY, hn0, ↓reduceIte, wheelTauCokernelZ]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have htt : tAbf * tAbfInv = 1 := by simp only [tAbf, tAbfInv, ← T_add]; simp
  have hrow0 : tauAbfCokernelMk (m + 1) (tauAbfMatrix tAbf tAbfInv (m + 1) 0) = 0 := by
    rw [tauAbfCokernelMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hrow1 : tauAbfCokernelMk (m + 1) (tauAbfMatrix tAbf tAbfInv (m + 1) 1) = 0 := by
    rw [tauAbfCokernelMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hv : ![0, 1] +
      (tauAbfQa tAbf tAbfInv m • (![1, 0] : Fin 2 → ℤ[T;T⁻¹]) +
        tauAbfQc tAbf tAbfInv m • ![0, 1]) =
      -(tAbfInv • tauAbfMatrix tAbf tAbfInv (m + 1) 0 +
        tAbf • tauAbfMatrix tAbf tAbfInv (m + 1) 1) := by
    funext i
    fin_cases i
    · simp [tauAbfMatrix_def]
      have ha := tauAbf_row_combo_a tAbf tAbfInv htt m
      linear_combination ha
    · simp [tauAbfMatrix_def]
      have hc := tauAbf_row_combo_c tAbf tAbfInv htt m
      linear_combination hc
  rw [← map_smul, ← map_smul, ← map_add, ← map_add, hv]
  simp [hrow0, hrow1]

theorem wheelTauCokernel_add_n {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    wheelTauCokernelX n (r + n) = wheelTauCokernelX n r ∧
      wheelTauCokernelY n (r + n) = wheelTauCokernelY n r ∧
      wheelTauCokernelZ n (r + n) = wheelTauCokernelZ n r := by
  induction r with
  | zero =>
    simp [wheelTauCokernelX_eq_zero, wheelTauCokernelY_eq_zero hn, wheelTauCokernelZ_eq_zero]
  | succ m ih =>
    rcases ih with ⟨ihx, ihy, ihz⟩
    have hm1 : m + 1 + n = (m + n) + 1 := by omega
    rw [hm1]
    refine ⟨?_, ?_, ?_⟩
    · rw [wheelTauCokernelX_succ, wheelTauCokernelX_succ, ihx, ihy]
    · simp only [wheelTauCokernelY, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ihz]
    · rw [wheelTauCokernelZ_succ, wheelTauCokernelZ_succ, ihz, ihx]

theorem wheelTauCokernel_mod {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    wheelTauCokernelX n (m % n) = wheelTauCokernelX n m ∧
      wheelTauCokernelY n (m % n) = wheelTauCokernelY n m ∧
      wheelTauCokernelZ n (m % n) = wheelTauCokernelZ n m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < n
    · rw [Nat.mod_eq_of_lt hlt]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + n := ⟨m - n, by omega⟩
      have hmod : (r + n) % n = r % n := Nat.add_mod_right r n
      rw [hmod]
      rcases ih r (by omega) with ⟨ihx, ihy, ihz⟩
      rcases wheelTauCokernel_add_n hn r with ⟨ax, ay, az⟩
      exact ⟨ihx.trans ax.symm, ihy.trans ay.symm, ihz.trans az.symm⟩

theorem wheelTauCokernelX_mod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    wheelTauCokernelX n ((k + 1) % n) =
      (1 - tAbf) • wheelTauCokernelX n k + tAbf • wheelTauCokernelY n k := by
  rw [(wheelTauCokernel_mod hn (k + 1)).1, wheelTauCokernelX_succ]

theorem wheelTauCokernelY_mod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    wheelTauCokernelY n ((k + 1) % n) = wheelTauCokernelZ n k := by
  rw [(wheelTauCokernel_mod hn (k + 1)).2.1]
  simp [wheelTauCokernelY]

theorem wheelTauCokernelZ_mod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    wheelTauCokernelZ n ((k + 1) % n) =
      tAbfInv • wheelTauCokernelX n k + (1 - tAbfInv) • wheelTauCokernelZ n k := by
  rw [(wheelTauCokernel_mod hn (k + 1)).2.2, wheelTauCokernelZ_succ]

/-- Cokernel-valued assignment on `(crossing, slot)` pairs of `wheelBraidWord n`. -/
def wheelAbfCokernelSlotVal (n : ℕ) (i : Fin (wheelBraidWord n).length) (s : Fin 4) :
    MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) :=
  let k := i.1 / 2
  if i.1 % 2 = 0 then
    ![wheelTauCokernelY n k, wheelTauCokernelX n k,
      (1 - tAbf) • wheelTauCokernelX n k + tAbf • wheelTauCokernelY n k,
      wheelTauCokernelX n k] s
  else
    ![wheelTauCokernelZ n k,
      tAbfInv • wheelTauCokernelX n k + (1 - tAbfInv) • wheelTauCokernelZ n k,
      wheelTauCokernelZ n k, wheelTauCokernelX n k] s

/-- Generator assignment
`ABFGen (wheelDiagram n) → MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n)`. -/
def wheelAbfCokernelVal {n : ℕ} (hn : 1 ≤ n) :
    ABFGen (wheelDiagram n) → MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) :=
  Sum.elim
    (fun h ↦
      let p := (crossingSlotEquiv _).symm h
      wheelAbfCokernelSlotVal n p.1 p.2)
    (fun c ↦
      have hc : c.1 < 0 := crossinglessComponentCount_wheelDiagram hn ▸ c.isLt
      absurd hc (by omega))

theorem wheelAbfCokernelVal_crossingSlotEquiv {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (wheelBraidWord n).length) (s : Fin 4) :
    wheelAbfCokernelVal hn (.inl (crossingSlotEquiv _ (i, s))) =
      wheelAbfCokernelSlotVal n i s := by
  dsimp only [wheelAbfCokernelVal, Sum.elim_inl]
  rw [Equiv.symm_apply_apply]

theorem wheelAbfCokernelVal_edgePair_outgoing {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (wheelBraidWord n).length) (s : Fin 4) (hs : s = 1 ∨ s = 2) :
    wheelAbfCokernelVal hn
      (.inl ((wheelDiagram n).edgePair.val (crossingSlotEquiv _ (i, s)))) =
      wheelAbfCokernelVal hn (.inl (crossingSlotEquiv _ (i, s))) := by
  have hi2n : i.1 < 2 * n := length_wheelBraidWord n ▸ i.2
  have hparity : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
  rcases hparity with heven | hodd
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k := ⟨i.1 / 2, by omega⟩
    have hkn : k < n := by omega
    have hkmod_lt : (k + 1) % n < n := Nat.mod_lt (k + 1) (by omega)
    have hdiv : i.1 / 2 = k := by omega
    have hletter := wheelBraidWord_getElem_even (n := n) hkn
    have hle : (wheelBraidWord n)[i.1] = ((0 : Fin 2), (1 : ℤˣ)) := by
      convert hletter using 2
    rcases hs with rfl | rfl
    · have hss : strandSucc ((wheelBraidWord n)[i.1]).1 = (1 : Fin 3) := by
        rw [hle]; exact Fin.ext (by simp [val_strandSucc])
      have hnext := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * k) (by omega)
      have hjl : 2 * k + 1 ≠ 2 * n := by omega
      rw [dite_eq_right hjl] at hnext
      have hnext' : (wheelBraidWord n).nextCrossing 1 i =
          ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := by
        convert hnext using 2; ext; exact hk
      have hin : (wheelBraidWord n).incomingSlot
          ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ 1 = 3 := by
        have hletter' := wheelBraidWord_getElem_odd (n := n) hkn
        have hp : (1 : Fin 3) = strand
            ((wheelBraidWord n)[2 * k + 1]'(by rw [length_wheelBraidWord]; omega)).1 := by
          rw [hletter']; exact Fin.ext (by simp [val_strand])
        rw [hp]
        exact (wheelBraidWord n).incomingSlot_strand _
      have hep : (wheelDiagram n).edgePair.val (crossingSlotEquiv _ (i, 1)) =
          crossingSlotEquiv _ (⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩, 3) := by
        change (wheelBraidWord n).closure.edgePair.val _ = _
        rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
        simp only [hss, hnext', hin]
      rw [hep, wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv]
      simp [wheelAbfCokernelSlotVal, heven, hdiv, (by omega : (2 * k + 1) % 2 = 1),
        (by omega : (2 * k + 1) / 2 = k)]
    · have hs0 : strand ((wheelBraidWord n)[i.1]).1 = (0 : Fin 3) := by
        rw [hle]; exact Fin.ext (by simp [val_strand])
      have hnext := nextCrossing_wheelBraidWord_zero (n := n) hkn
      have hnext' : (wheelBraidWord n).nextCrossing 0 i =
          ⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩ := by
        have h1 : (wheelBraidWord n).nextCrossing 0 i =
            (wheelBraidWord n).nextCrossing 0 ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := by
          congr 1; ext; exact hk
        rw [h1, hnext]
        split_ifs with hkl
        · ext; simp [hkl]
        · ext; simp [Nat.mod_eq_of_lt (by omega : k + 1 < n)]
      have hin : (wheelBraidWord n).incomingSlot
          ⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩ 0 = 3 := by
        have hletter' := wheelBraidWord_getElem_even (n := n) hkmod_lt
        have hp : (0 : Fin 3) = strand
            ((wheelBraidWord n)[2 * ((k + 1) % n)]'(by rw [length_wheelBraidWord]; omega)).1 := by
          rw [hletter']; exact Fin.ext (by simp [val_strand])
        rw [hp]
        exact (wheelBraidWord n).incomingSlot_strand _
      have hep : (wheelDiagram n).edgePair.val (crossingSlotEquiv _ (i, 2)) =
          crossingSlotEquiv _
            (⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩, 3) := by
        change (wheelBraidWord n).closure.edgePair.val _ = _
        rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
        simp only [hs0, hnext', hin]
      rw [hep, wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv]
      simpa [wheelAbfCokernelSlotVal, heven, hdiv,
        (by omega : (2 * ((k + 1) % n)) % 2 = 0),
        (by omega : (2 * ((k + 1) % n)) / 2 = (k + 1) % n)] using wheelTauCokernelX_mod hn k
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k + 1 := ⟨i.1 / 2, by omega⟩
    have hkn : k < n := by omega
    have hkmod_lt : (k + 1) % n < n := Nat.mod_lt (k + 1) (by omega)
    have hdiv : i.1 / 2 = k := by omega
    have hletter := wheelBraidWord_getElem_odd (n := n) hkn
    have hle : (wheelBraidWord n)[i.1] = ((1 : Fin 2), (-1 : ℤˣ)) := by
      convert hletter using 2
    rcases hs with rfl | rfl
    · have hss : strandSucc ((wheelBraidWord n)[i.1]).1 = (2 : Fin 3) := by
        rw [hle]; exact Fin.ext (by simp [val_strandSucc])
      have hnext := nextCrossing_wheelBraidWord_two (n := n) hkn
      have hnext' : (wheelBraidWord n).nextCrossing 2 i =
          ⟨2 * ((k + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩ := by
        have h1 : (wheelBraidWord n).nextCrossing 2 i =
            (wheelBraidWord n).nextCrossing 2
              ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := by
          congr 1; ext; exact hk
        rw [h1, hnext]
        split_ifs with hkl
        · ext; simp [hkl]
        · ext; simp [Nat.mod_eq_of_lt (by omega : k + 1 < n)]
      have hin : (wheelBraidWord n).incomingSlot
          ⟨2 * ((k + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩ 2 = 0 := by
        have hletter' := wheelBraidWord_getElem_odd (n := n) hkmod_lt
        have hp : (2 : Fin 3) = strandSucc
            ((wheelBraidWord n)[2 * ((k + 1) % n) + 1]'(by
              rw [length_wheelBraidWord]; omega)).1 := by
          rw [hletter']; exact Fin.ext (by simp [val_strandSucc])
        rw [hp]
        exact (wheelBraidWord n).incomingSlot_strandSucc _
      have hep : (wheelDiagram n).edgePair.val (crossingSlotEquiv _ (i, 1)) =
          crossingSlotEquiv _
            (⟨2 * ((k + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩, 0) := by
        change (wheelBraidWord n).closure.edgePair.val _ = _
        rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
        simp only [hss, hnext', hin]
      rw [hep, wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv]
      simpa [wheelAbfCokernelSlotVal, hodd, one_ne_zero, hdiv,
        (by omega : (2 * ((k + 1) % n) + 1) % 2 = 1),
        (by omega : (2 * ((k + 1) % n) + 1) / 2 = (k + 1) % n)] using wheelTauCokernelZ_mod hn k
    · have hs1 : strand ((wheelBraidWord n)[i.1]).1 = (1 : Fin 3) := by
        rw [hle]; exact Fin.ext (by simp [val_strand])
      have hnext := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * k + 1) (by omega)
      have hnext' : (wheelBraidWord n).nextCrossing 1 i =
          ⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩ := by
        have h1 : (wheelBraidWord n).nextCrossing 1 i =
            (wheelBraidWord n).nextCrossing 1
              ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := by
          congr 1; ext; exact hk
        rw [h1, hnext]
        split_ifs with hjl
        · have hk1 : k + 1 = n := by omega
          ext; simp [hk1]
        · have hk1 : k + 1 < n := by omega
          ext; simp [Nat.mod_eq_of_lt hk1]; omega
      have hin : (wheelBraidWord n).incomingSlot
          ⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩ 1 = 0 := by
        have hletter' := wheelBraidWord_getElem_even (n := n) hkmod_lt
        have hp : (1 : Fin 3) = strandSucc
            ((wheelBraidWord n)[2 * ((k + 1) % n)]'(by rw [length_wheelBraidWord]; omega)).1 := by
          rw [hletter']; exact Fin.ext (by simp [val_strandSucc])
        rw [hp]
        exact (wheelBraidWord n).incomingSlot_strandSucc _
      have hep : (wheelDiagram n).edgePair.val (crossingSlotEquiv _ (i, 2)) =
          crossingSlotEquiv _
            (⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩, 0) := by
        change (wheelBraidWord n).closure.edgePair.val _ = _
        rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
        simp only [hs1, hnext', hin]
      rw [hep, wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv]
      simp only [wheelAbfCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte,
        (by omega : (2 * ((k + 1) % n)) % 2 = 0),
        (by omega : (2 * ((k + 1) % n)) / 2 = (k + 1) % n)]
      exact wheelTauCokernelY_mod hn k

theorem wheelAbfCokernelVal_edgePair {n : ℕ} (hn : 1 ≤ n)
    (h : Fin (4 * (wheelBraidWord n).length)) :
    wheelAbfCokernelVal hn (.inl ((wheelDiagram n).edgePair.val h)) =
      wheelAbfCokernelVal hn (.inl h) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
  fin_cases s
  · set h' := (wheelDiagram n).edgePair.val (crossingSlotEquiv _ (i, 0))
    have hinv : (wheelDiagram n).edgePair.val h' = crossingSlotEquiv _ (i, 0) :=
      PerfectMatching.apply_apply _ _
    obtain ⟨⟨i', s'⟩, hs'⟩ := (crossingSlotEquiv _).surjective h'
    have hor : (wheelDiagram n).orientation h' = true := by
      have h0 : (wheelDiagram n).orientation (crossingSlotEquiv _ (i, 0)) = false := by
        change (wheelBraidWord n).closure.orientation _ = false
        rw [BraidWord.orientation_closure]; decide
      have he := (wheelDiagram n).orientation_edgePair (crossingSlotEquiv _ (i, 0))
      rw [h0] at he
      simpa [h'] using he
    have hs'_out : s' = 1 ∨ s' = 2 := by
      rw [← hs'] at hor
      change (wheelBraidWord n).closure.orientation _ = true at hor
      rw [BraidWord.orientation_closure, decide_eq_true_iff] at hor
      exact hor
    change wheelAbfCokernelVal hn (.inl h') =
      wheelAbfCokernelVal hn (.inl (crossingSlotEquiv _ (i, 0)))
    rw [← hs', ← hinv, ← hs']
    exact (wheelAbfCokernelVal_edgePair_outgoing hn i' s' hs'_out).symm
  · exact wheelAbfCokernelVal_edgePair_outgoing hn i 1 (Or.inl rfl)
  · exact wheelAbfCokernelVal_edgePair_outgoing hn i 2 (Or.inr rfl)
  · set h' := (wheelDiagram n).edgePair.val (crossingSlotEquiv _ (i, 3))
    have hinv : (wheelDiagram n).edgePair.val h' = crossingSlotEquiv _ (i, 3) :=
      PerfectMatching.apply_apply _ _
    obtain ⟨⟨i', s'⟩, hs'⟩ := (crossingSlotEquiv _).surjective h'
    have hor : (wheelDiagram n).orientation h' = true := by
      have h3 : (wheelDiagram n).orientation (crossingSlotEquiv _ (i, 3)) = false := by
        change (wheelBraidWord n).closure.orientation _ = false
        rw [BraidWord.orientation_closure]; decide
      have he := (wheelDiagram n).orientation_edgePair (crossingSlotEquiv _ (i, 3))
      rw [h3] at he
      simpa [h'] using he
    have hs'_out : s' = 1 ∨ s' = 2 := by
      rw [← hs'] at hor
      change (wheelBraidWord n).closure.orientation _ = true at hor
      rw [BraidWord.orientation_closure, decide_eq_true_iff] at hor
      exact hor
    change wheelAbfCokernelVal hn (.inl h') =
      wheelAbfCokernelVal hn (.inl (crossingSlotEquiv _ (i, 3)))
    rw [← hs', ← hinv, ← hs']
    exact (wheelAbfCokernelVal_edgePair_outgoing hn i' s' hs'_out).symm

theorem wheelAbfCokernelVal_hcross {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (wheelBraidWord n).length) (s : Fin 4) :
    wheelAbfCokernelVal hn (.inl ((wheelDiagram n).crossing i (s + 2))) =
      (wheelDiagram n).alexanderWeight i s •
          wheelAbfCokernelVal hn (.inl ((wheelDiagram n).crossing i s)) +
        (1 - (wheelDiagram n).alexanderWeight i s) •
          wheelAbfCokernelVal hn (.inl ((wheelDiagram n).crossing i (s + 1))) := by
  have hi2n : i.1 < 2 * n := length_wheelBraidWord n ▸ i.2
  have hparity : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
  rcases hparity with heven | hodd
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k := ⟨i.1 / 2, by omega⟩
    have hkn : k < n := by omega
    have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
    rw [hi_eq]
    have hcr : ∀ t : Fin 4,
        (wheelDiagram n).crossing ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ t =
          crossingSlotEquiv _ (⟨2 * k, by rw [length_wheelBraidWord]; omega⟩, t) := fun t ↦ by
      change (wheelBraidWord n).closure.crossing _ t = _; rw [BraidWord.crossing_closure]
    refine (wheelDiagram n).apply_crossing_add_two_of_two_of_one
      (fun h ↦ wheelAbfCokernelVal hn (.inl h)) _ ?_ ?_ s
    · rw [hcr, hcr, hcr, wheelAbfCokernelVal_crossingSlotEquiv,
        wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv,
        wheelDiagram_alexanderWeight_even_zero hkn]
      simp [wheelAbfCokernelSlotVal]
      module
    · rw [hcr, hcr, hcr, wheelAbfCokernelVal_crossingSlotEquiv,
        wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv]
      have hw3 : (wheelDiagram n).alexanderWeight
          ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ 3 = 1 := by
        have hletter := wheelBraidWord_getElem_even (n := n) hkn
        have ho : (wheelDiagram n).isOver
            ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ 3 = true := by
          change (wheelBraidWord n).closure.isOver _ 3 = true
          rw [PDCode.isOver_def, BraidWord.overPair_closure, hletter]; decide
        exact (wheelDiagram n).alexanderWeight_of_isOver ho
      rw [hw3]
      simp [wheelAbfCokernelSlotVal]
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k + 1 := ⟨i.1 / 2, by omega⟩
    have hkn : k < n := by omega
    have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
    rw [hi_eq]
    have hcr : ∀ t : Fin 4,
        (wheelDiagram n).crossing ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ t =
          crossingSlotEquiv _ (⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩, t) := fun t ↦ by
      change (wheelBraidWord n).closure.crossing _ t = _; rw [BraidWord.crossing_closure]
    refine (wheelDiagram n).apply_crossing_add_two_of_two_of_one
      (fun h ↦ wheelAbfCokernelVal hn (.inl h)) _ ?_ ?_ s
    · rw [hcr, hcr, hcr, wheelAbfCokernelVal_crossingSlotEquiv,
        wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv]
      have hw0 : (wheelDiagram n).alexanderWeight
          ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ 0 = 1 := by
        have hletter := wheelBraidWord_getElem_odd (n := n) hkn
        have ho : (wheelDiagram n).isOver
            ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ 0 = true := by
          change (wheelBraidWord n).closure.isOver _ 0 = true
          rw [PDCode.isOver_def, BraidWord.overPair_closure, hletter]; decide
        exact (wheelDiagram n).alexanderWeight_of_isOver ho
      rw [hw0]
      simp [wheelAbfCokernelSlotVal, one_ne_zero]
    · rw [hcr, hcr, hcr, wheelAbfCokernelVal_crossingSlotEquiv,
        wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv,
        wheelDiagram_alexanderWeight_odd_three hkn]
      simp [wheelAbfCokernelSlotVal, one_ne_zero]

/-- Forward `ℤ[T;T⁻¹]`-linear map from `ReducedABFModule (wheelDiagram n)` to
`MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n)`. -/
def reducedAbfToTauCokernel {n : ℕ} (hn : 1 ≤ n) :
    ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) →ₗ[ℤ[T;T⁻¹]]
      MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) :=
  (Submodule.span ℤ[T;T⁻¹]
      ({(wheelDiagram n).alexanderGenerator (wheelBaseGen hn)} :
        Set (wheelDiagram n).AlexanderModule)).liftQ
    ((wheelDiagram n).alexanderLift (wheelAbfCokernelVal hn)
      (wheelAbfCokernelVal_edgePair hn)
      (wheelAbfCokernelVal_hcross hn))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      rw [LinearMap.mem_ker, (wheelDiagram n).alexanderLift_alexanderGenerator, wheelBaseGen_def,
        wheelAbfCokernelVal_crossingSlotEquiv]
      simp [wheelAbfCokernelSlotVal, wheelTauCokernelY]))

/-- Inverse `ℤ[T;T⁻¹]`-linear map from `MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n)` to
`ReducedABFModule (wheelDiagram n)`. -/
def tauCokernelToReducedAbf {n : ℕ} (hn : 1 ≤ n) :
    MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) →ₗ[ℤ[T;T⁻¹]]
      ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) :=
  let mkR :=
    (Submodule.span ℤ[T;T⁻¹]
      ({(wheelDiagram n).alexanderGenerator (wheelBaseGen hn)} :
        Set (wheelDiagram n).AlexanderModule)).mkQ
  let qX : Fin n → ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) :=
    fun k ↦ mkR (wheelAbfX n k)
  let qY : Fin n → ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) :=
    fun k ↦ mkR (wheelAbfY n k)
  let qZ : Fin n → ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) :=
    fun k ↦ mkR (wheelAbfZ n k)
  have hy0 : qY ⟨0, hn⟩ = 0 := by
    dsimp only [qY, mkR]
    rw [wheelAbfY_zero_eq_base hn, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  have hunroll := wheel_abf_unroll_of_y0_zero tAbf tAbfInv hn
    (fun m ↦ qX ⟨m % n, Nat.mod_lt m (by omega)⟩)
    (fun m ↦ qY ⟨m % n, Nat.mod_lt m (by omega)⟩)
    (fun m ↦ qZ ⟨m % n, Nat.mod_lt m (by omega)⟩)
    (by simpa [Nat.zero_mod] using hy0)
    (fun k hk ↦ by
      have hkmod : k % n = k := Nat.mod_eq_of_lt hk
      simp only [Nat.mod_mod, hkmod]; dsimp only [qX, qY, mkR]
      rw [wheelAbfX_succ_mod n ⟨k, hk⟩, map_add, map_smul, map_smul])
    (fun k hk ↦ by
      have hkmod : k % n = k := Nat.mod_eq_of_lt hk
      simp only [Nat.mod_mod, hkmod]; dsimp only [qY, qZ, mkR]
      rw [wheelAbfY_succ_mod n ⟨k, hk⟩])
    (fun k hk ↦ by
      have hkmod : k % n = k := Nat.mod_eq_of_lt hk
      simp only [Nat.mod_mod, hkmod]; dsimp only [qZ, qX, mkR]
      rw [wheelAbfZ_succ_mod n ⟨k, hk⟩, map_add, map_smul, map_smul])
    n
  have hrel0 : tauAbfPa tAbf tAbfInv n • qX ⟨0, hn⟩ +
      tauAbfPc tAbf tAbfInv n • qZ ⟨0, hn⟩ = 0 := by
    have hx := hunroll.1
    simp only [Nat.mod_self, Nat.zero_mod] at hx
    exact add_eq_left.1 hx.symm
  have hrel1 : tauAbfQa tAbf tAbfInv n • qX ⟨0, hn⟩ +
      tauAbfQc tAbf tAbfInv n • qZ ⟨0, hn⟩ = 0 := by
    have hz := hunroll.2.1
    simp only [Nat.mod_self, Nat.zero_mod] at hz
    exact add_eq_left.1 hz.symm
  (matRowSpaceR (tauAbfMatrix tAbf tAbfInv n)).liftQ
    ({ toFun := fun v ↦ v 0 • qX ⟨0, hn⟩ + v 1 • qZ ⟨0, hn⟩
       map_add' := fun u v ↦ by
         simp only [Pi.add_apply, add_smul]; module
       map_smul' := fun r v ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] } :
      (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]]
        ReducedABFModule (wheelDiagram n) (wheelBaseGen hn))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      fin_cases i
      · simpa [tauAbfMatrix_def] using hrel0
      · simpa [tauAbfMatrix_def] using hrel1))

/-- Explicit `ℤ[T;T⁻¹]`-linear isomorphism between `ReducedABFModule (wheelDiagram n)` and the
row-relation cokernel of `tauAbfMatrix (T 1) (T (-1)) n`. -/
def reducedAbfWheelEquivTauCokernel {n : ℕ} (hn : 1 ≤ n) :
    ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) ≃ₗ[ℤ[T;T⁻¹]]
      MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) :=
  LinearEquiv.ofLinearMap (reducedAbfToTauCokernel hn) (tauCokernelToReducedAbf hn)
    (by
      apply LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have hleft : v 0 • tauAbfCokernelMk n ![1, 0] + v 1 • tauAbfCokernelMk n ![0, 1] =
            tauAbfCokernelMk n v := by
          rw [← map_smul, ← map_smul, ← map_add]
          congr 1; ext i; fin_cases i <;> simp
        simp only [LinearMap.comp_apply, LinearMap.id_apply, tauCokernelToReducedAbf,
          reducedAbfToTauCokernel, Submodule.mkQ_apply, Submodule.liftQ_apply,
          LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
          (wheelDiagram n).alexanderLift_alexanderGenerator, wheelAbfX, wheelAbfZ]
        rw [wheelAbfCokernelVal_crossingSlotEquiv, wheelAbfCokernelVal_crossingSlotEquiv]
        simpa [wheelAbfCokernelSlotVal, wheelTauCokernelX, wheelTauCokernelZ, tauAbfCokernelMk,
          tauAbfPa_def, tauAbfPc_def, tauAbfQa_def, tauAbfQc_def] using hleft)
    (by
      apply LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        change tauCokernelToReducedAbf hn (reducedAbfToTauCokernel hn (Submodule.Quotient.mk x)) =
          Submodule.Quotient.mk x
        obtain ⟨f, rfl⟩ := (wheelDiagram n).alexanderModuleMk_surjective x
        have hf : f = ∑ g : ABFGen (wheelDiagram n), f g • Pi.single g (1 : ℤ[T;T⁻¹]) := by
          ext g; simp [Finset.sum_apply, Pi.single_apply]
        have hx : (wheelDiagram n).alexanderModuleMk f =
            ∑ g : ABFGen (wheelDiagram n), f g • (wheelDiagram n).alexanderGenerator g := by
          conv_lhs => rw [hf]
          rw [map_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [map_smul, alexanderModuleMk_eq_linearCombination]
          simp
        rw [hx]
        change tauCokernelToReducedAbf hn (reducedAbfToTauCokernel hn
          ((Submodule.span ℤ[T;T⁻¹]
            ({(wheelDiagram n).alexanderGenerator (wheelBaseGen hn)} :
              Set (wheelDiagram n).AlexanderModule)).mkQ
              (∑ g, f g • (wheelDiagram n).alexanderGenerator g))) =
          (Submodule.span ℤ[T;T⁻¹]
            ({(wheelDiagram n).alexanderGenerator (wheelBaseGen hn)} :
              Set (wheelDiagram n).AlexanderModule)).mkQ
              (∑ g, f g • (wheelDiagram n).alexanderGenerator g)
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [map_smul, map_smul, map_smul]
        congr 1
        rw [Submodule.mkQ_apply]
        simp only [reducedAbfToTauCokernel, Submodule.liftQ_apply,
          (wheelDiagram n).alexanderLift_alexanderGenerator]
        rcases g with h | c
        · obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
          rw [wheelAbfCokernelVal_crossingSlotEquiv]
          let mkR := (Submodule.span ℤ[T;T⁻¹]
            ({(wheelDiagram n).alexanderGenerator (wheelBaseGen hn)} :
              Set (wheelDiagram n).AlexanderModule)).mkQ
          let qX : Fin n → ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) :=
            fun k ↦ mkR (wheelAbfX n k)
          let qY : Fin n → ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) :=
            fun k ↦ mkR (wheelAbfY n k)
          let qZ : Fin n → ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) :=
            fun k ↦ mkR (wheelAbfZ n k)
          have hy0 : qY ⟨0, hn⟩ = 0 := by
            dsimp only [qY, mkR]
            rw [wheelAbfY_zero_eq_base hn, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.subset_span rfl
          have hunroll := wheel_abf_unroll_of_y0_zero tAbf tAbfInv hn
            (fun m ↦ qX ⟨m % n, Nat.mod_lt m (by omega)⟩)
            (fun m ↦ qY ⟨m % n, Nat.mod_lt m (by omega)⟩)
            (fun m ↦ qZ ⟨m % n, Nat.mod_lt m (by omega)⟩)
            (by simpa [Nat.zero_mod] using hy0)
            (fun k hk ↦ by
              have hkmod : k % n = k := Nat.mod_eq_of_lt hk
              simp only [Nat.mod_mod, hkmod]; dsimp only [qX, qY, mkR]
              rw [wheelAbfX_succ_mod n ⟨k, hk⟩, map_add, map_smul, map_smul])
            (fun k hk ↦ by
              have hkmod : k % n = k := Nat.mod_eq_of_lt hk
              simp only [Nat.mod_mod, hkmod]; dsimp only [qY, qZ, mkR]
              rw [wheelAbfY_succ_mod n ⟨k, hk⟩])
            (fun k hk ↦ by
              have hkmod : k % n = k := Nat.mod_eq_of_lt hk
              simp only [Nat.mod_mod, hkmod]; dsimp only [qZ, qX, mkR]
              rw [wheelAbfZ_succ_mod n ⟨k, hk⟩, map_add, map_smul, map_smul])
          have hliftX : ∀ m, tauCokernelToReducedAbf hn (wheelTauCokernelX n m) =
              qX ⟨m % n, Nat.mod_lt m (by omega)⟩ := fun m ↦ by
            have h1 := (hunroll m).1
            simp only [Nat.zero_mod, Nat.mod_mod] at h1
            rw [h1]
            dsimp only [qX, qZ, mkR]
            simp [tauCokernelToReducedAbf, wheelTauCokernelX, tauAbfCokernelMk]
          have hliftZ : ∀ m, tauCokernelToReducedAbf hn (wheelTauCokernelZ n m) =
              qZ ⟨m % n, Nat.mod_lt m (by omega)⟩ := fun m ↦ by
            have h2 := (hunroll m).2.1
            simp only [Nat.zero_mod, Nat.mod_mod] at h2
            rw [h2]
            dsimp only [qX, qZ, mkR]
            simp [tauCokernelToReducedAbf, wheelTauCokernelZ, tauAbfCokernelMk]
          have hliftY : ∀ m, tauCokernelToReducedAbf hn (wheelTauCokernelY n m) =
              qY ⟨m % n, Nat.mod_lt m (by omega)⟩ := fun m ↦ by
            cases m with
            | zero => simp [wheelTauCokernelY, hy0]
            | succ r =>
              simp only [wheelTauCokernelY, Nat.succ_ne_zero, ↓reduceIte,
                Nat.add_sub_cancel, hliftZ]
              have h3 := (hunroll (r + 1)).2.2 r rfl
              have h2 := (hunroll r).2.1
              simp only [Nat.zero_mod, Nat.mod_mod] at h2 h3
              rw [h3, h2]
          have hi2n : i.1 < 2 * n := length_wheelBraidWord n ▸ i.2
          have hparity : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
          rcases hparity with heven | hodd
          · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k := ⟨i.1 / 2, by omega⟩
            have hkn : k < n := by omega
            have hkfin : (⟨k % n, Nat.mod_lt k (by omega)⟩ : Fin n) = ⟨k, hkn⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hkn)
            have hdiv : i.1 / 2 = k := by omega
            fin_cases s
            · simp only [wheelAbfCokernelSlotVal, heven, hdiv, ↓reduceIte]
              change tauCokernelToReducedAbf hn (wheelTauCokernelY n k) = _
              rw [hliftY, hkfin]
              have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq]; rfl
            · simp only [wheelAbfCokernelSlotVal, heven, hdiv, ↓reduceIte]
              change tauCokernelToReducedAbf hn (wheelTauCokernelX n k) = _
              rw [hliftX, hkfin]
              dsimp only [qX, mkR]
              have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheelAbf_slot_even_one]; rfl
            · simp only [wheelAbfCokernelSlotVal, heven, hdiv, ↓reduceIte]
              change tauCokernelToReducedAbf hn
                ((1 - tAbf) • wheelTauCokernelX n k + tAbf • wheelTauCokernelY n k) = _
              rw [map_add, map_smul, map_smul, hliftX, hliftY, hkfin]
              dsimp only [qX, qY, mkR]
              rw [← map_smul, ← map_smul, ← map_add]
              have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheelAbf_slot_even_two]; rfl
            · simp only [wheelAbfCokernelSlotVal, heven, hdiv, ↓reduceIte]
              change tauCokernelToReducedAbf hn (wheelTauCokernelX n k) = _
              rw [hliftX, hkfin]
              have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq]; rfl
          · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k + 1 := ⟨i.1 / 2, by omega⟩
            have hkn : k < n := by omega
            have hkfin : (⟨k % n, Nat.mod_lt k (by omega)⟩ : Fin n) = ⟨k, hkn⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hkn)
            have hdiv : i.1 / 2 = k := by omega
            fin_cases s
            · simp only [wheelAbfCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte]
              change tauCokernelToReducedAbf hn (wheelTauCokernelZ n k) = _
              rw [hliftZ, hkfin]
              have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq]; rfl
            · simp only [wheelAbfCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte]
              change tauCokernelToReducedAbf hn
                (tAbfInv • wheelTauCokernelX n k + (1 - tAbfInv) • wheelTauCokernelZ n k) = _
              rw [map_add, map_smul, map_smul, hliftX, hliftZ, hkfin]
              dsimp only [qX, qZ, mkR]
              rw [← map_smul, ← map_smul, ← map_add]
              have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheelAbf_slot_odd_one]; rfl
            · simp only [wheelAbfCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte]
              change tauCokernelToReducedAbf hn (wheelTauCokernelZ n k) = _
              rw [hliftZ, hkfin]
              dsimp only [qZ, mkR]
              have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheelAbf_slot_odd_two]; rfl
            · simp only [wheelAbfCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte]
              change tauCokernelToReducedAbf hn (wheelTauCokernelX n k) = _
              rw [hliftX, hkfin]
              dsimp only [qX, mkR]
              have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheelAbf_slot_odd_three]; rfl
        · have hc : c.1 < 0 := crossinglessComponentCount_wheelDiagram hn ▸ c.isLt
          exact absurd hc (by omega))

/-- Explicit `ℤ[T;T⁻¹]`-linear isomorphism identifying `ReducedABFModule (wheelDiagram n)`
(`1 ≤ n`) with the row-relation cokernel of `abfMatrix (T 1) (T (-1)) n`. -/
def reducedAbfWheelEquivCokernel {n : ℕ} (hn : 1 ≤ n) :
    ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) ≃ₗ[ℤ[T;T⁻¹]]
      MatrixCokernelR (abfMatrix (T (1 : ℤ) : ℤ[T;T⁻¹]) (T (-1)) n) :=
  let U : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![1, 0; 0, tAbfInv ^ 3]
  let V : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := !![tAbf, 0; 0, tAbf ^ 2]
  have htt : tAbf * tAbfInv = 1 := by simp only [tAbf, tAbfInv, ← T_add]; simp
  have htUnit : IsUnit tAbf := isUnit_iff_exists_inv.2 ⟨tAbfInv, htt⟩
  have htInvUnit : IsUnit tAbfInv :=
    isUnit_iff_exists_inv.2 ⟨tAbf, by rw [mul_comm]; exact htt⟩
  have hU : IsUnit U.det := by
    have hd : U.det = tAbfInv ^ 3 := by simp [U, Matrix.det_fin_two]
    rw [hd]
    exact htInvUnit.pow 3
  have hV : IsUnit V.det := by
    have hd : V.det = tAbf ^ 3 := by
      simp [V, Matrix.det_fin_two]
      ring
    rw [hd]
    exact htUnit.pow 3
  have hUV : U * abfMatrix tAbf tAbfInv n * V = tauAbfMatrix tAbf tAbfInv n :=
    diag_mul_abfMatrix_mul_diag_eq_tauAbfMatrix tAbf tAbfInv htt n
  let e1 : ReducedABFModule (wheelDiagram n) (wheelBaseGen hn) ≃ₗ[ℤ[T;T⁻¹]]
      MatrixCokernelR (tauAbfMatrix tAbf tAbfInv n) := reducedAbfWheelEquivTauCokernel hn
  let e2 := Submodule.quotEquivOfEq _ _ (congrArg matRowSpaceR hUV.symm)
  let e3 := (cokernelEquivMulRightR (M := U * abfMatrix tAbf tAbfInv n) hV).symm
  let e4 := Submodule.quotEquivOfEq _ _ (matRowSpaceR_mul_left_eq hU)
  e1.trans (e2.trans (e3.trans e4))

end ABFPresentation

end Papers.arxiv_2310_19979
