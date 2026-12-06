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

public import Papers.arxiv_2310_19979.FoxBraidAction
public import Papers.arxiv_2310_19979.WheelBraidCrossings

/-!
# Arc Relations and Cyclic Unrolling for `FoxColoringGroup (wheelDiagram n).toPDCode`

Expresses all `8n` half-edge generators of `FoxColoringGroup (wheelDiagram n).toPDCode` in terms
of the three strand sequences `wheelArcX`, `wheelArcY`, `wheelArcZ` and unrolls them along
`n` steps of `(σ₁ σ₂⁻¹)^n` using `foxP` and `foxQ`.
-/

public section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.PDCode

section ArcGenerators

/-- Generator of `FoxColoringGroup (wheelDiagram n).toPDCode` on strand `0` entering crossing `2k`
(slot `3`). -/
def wheelArcX (n : ℕ) (k : Fin n) : FoxColoringGroup (wheelDiagram n).toPDCode :=
  foxColoringGenerator (wheelDiagram n).toPDCode
    (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 3)))

theorem wheelArcX_def (n : ℕ) (k : Fin n) :
    wheelArcX n k =
      foxColoringGenerator (wheelDiagram n).toPDCode
        (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 3))) := by rfl

/-- Generator of `FoxColoringGroup (wheelDiagram n).toPDCode` on strand `1` entering crossing `2k`
(slot `0`). -/
def wheelArcY (n : ℕ) (k : Fin n) : FoxColoringGroup (wheelDiagram n).toPDCode :=
  foxColoringGenerator (wheelDiagram n).toPDCode
    (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 0)))

theorem wheelArcY_def (n : ℕ) (k : Fin n) :
    wheelArcY n k =
      foxColoringGenerator (wheelDiagram n).toPDCode
        (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 0))) := by rfl

/-- Generator of `FoxColoringGroup (wheelDiagram n).toPDCode` on strand `2` entering crossing
`2k + 1` (slot `0`). -/
def wheelArcZ (n : ℕ) (k : Fin n) : FoxColoringGroup (wheelDiagram n).toPDCode :=
  foxColoringGenerator (wheelDiagram n).toPDCode
    (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 0)))

theorem wheelArcZ_def (n : ℕ) (k : Fin n) :
    wheelArcZ n k =
      foxColoringGenerator (wheelDiagram n).toPDCode
        (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 0))) := by
  rfl

theorem wheelArcY_zero_eq_base {n : ℕ} (hn : 1 ≤ n) :
    wheelArcY n ⟨0, hn⟩ = foxColoringGenerator (wheelDiagram n).toPDCode (wheelBaseGen hn) := by
  rw [wheelArcY, wheelBaseGen_def]
  rfl

theorem wheelDiagram_isOver_even {n k : ℕ} (hk : k < n) (s : Fin 4) :
    (wheelDiagram n).toPDCode.isOver ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ s =
      decide (s = 1 ∨ s = 3) := by
  have hletter := wheelBraidWord_getElem_even (n := n) hk
  change (wheelBraidWord n).closure.isOver _ s = _
  rw [PDCode.isOver_def, BraidWord.overPair_closure, hletter]
  simp

theorem wheelDiagram_isOver_odd {n k : ℕ} (hk : k < n) (s : Fin 4) :
    (wheelDiagram n).toPDCode.isOver ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ s =
      decide (s = 0 ∨ s = 2) := by
  have hletter := wheelBraidWord_getElem_odd (n := n) hk
  change (wheelBraidWord n).closure.isOver _ s = _
  rw [PDCode.isOver_def, BraidWord.overPair_closure, hletter]
  fin_cases s <;> simp

theorem wheel_slot_even_one (n : ℕ) (k : Fin n) :
    foxColoringGenerator (wheelDiagram n).toPDCode
      (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 1))) =
      wheelArcX n k := by
  have hover : (wheelDiagram n).toPDCode.isOver
      ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ 3 = true := by
    rw [wheelDiagram_isOver_even k.2]; decide
  have hrel := foxColoringGenerator_crossing_of_isOver (wheelDiagram n).toPDCode
    ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ 3 hover
  have hcr : ∀ s : Fin 4, (wheelDiagram n).toPDCode.crossing
      ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ s =
      crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, s) := fun s ↦ by
    change (wheelBraidWord n).closure.crossing _ s = _
    rw [BraidWord.crossing_closure]
  rw [hcr, hcr] at hrel
  simpa [wheelArcX] using hrel

theorem wheel_slot_even_two (n : ℕ) (k : Fin n) :
    foxColoringGenerator (wheelDiagram n).toPDCode
      (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 2))) =
      (2 : ℤ) • wheelArcX n k - wheelArcY n k := by
  have hunder : (wheelDiagram n).toPDCode.isOver
      ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ 0 = false := by
    rw [wheelDiagram_isOver_even k.2]; decide
  have hrel := foxColoringGenerator_crossing_of_not_isOver (wheelDiagram n).toPDCode
    ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ 0 hunder
  have hcr : ∀ s : Fin 4, (wheelDiagram n).toPDCode.crossing
      ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ s =
      crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, s) := fun s ↦ by
    change (wheelBraidWord n).closure.crossing _ s = _
    rw [BraidWord.crossing_closure]
  rw [hcr, hcr, hcr] at hrel
  simp only [zero_add] at hrel
  rw [wheel_slot_even_one] at hrel
  change (2 : ℤ) • wheelArcX n k - wheelArcY n k -
    foxColoringGenerator (wheelDiagram n).toPDCode
      (.inl (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 2))) = 0 at hrel
  exact (sub_eq_zero.1 hrel).symm

theorem wheel_slot_odd_two (n : ℕ) (k : Fin n) :
    foxColoringGenerator (wheelDiagram n).toPDCode
      (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 2))) =
      wheelArcZ n k := by
  have hover : (wheelDiagram n).toPDCode.isOver
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ 0 = true := by
    rw [wheelDiagram_isOver_odd k.2]; decide
  have hrel := foxColoringGenerator_crossing_of_isOver (wheelDiagram n).toPDCode
    ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ 0 hover
  have hcr : ∀ s : Fin 4, (wheelDiagram n).toPDCode.crossing
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ s =
      crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, s) := fun s ↦ by
    change (wheelBraidWord n).closure.crossing _ s = _
    rw [BraidWord.crossing_closure]
  rw [hcr, hcr] at hrel
  simpa [wheelArcZ] using hrel

theorem wheel_slot_odd_three (n : ℕ) (k : Fin n) :
    foxColoringGenerator (wheelDiagram n).toPDCode
      (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 3))) =
      wheelArcX n k := by
  have h1 := foxColoringGenerator_edgePair (wheelDiagram n).toPDCode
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
  have hep : (wheelDiagram n).toPDCode.edgePair.val
      (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 1)) =
      crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 3) := by
    change (wheelBraidWord n).closure.edgePair.val _ = _
    rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
    simp only [hss, hnext, hin]
  rw [hep, wheel_slot_even_one] at h1
  exact h1

theorem wheel_slot_odd_one (n : ℕ) (k : Fin n) :
    foxColoringGenerator (wheelDiagram n).toPDCode
      (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 1))) =
      (2 : ℤ) • wheelArcZ n k - wheelArcX n k := by
  have hunder : (wheelDiagram n).toPDCode.isOver
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ 3 = false := by
    rw [wheelDiagram_isOver_odd k.2]; decide
  have hrel := foxColoringGenerator_crossing_of_not_isOver (wheelDiagram n).toPDCode
    ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ 3 hunder
  have hcr : ∀ s : Fin 4, (wheelDiagram n).toPDCode.crossing
      ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ s =
      crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, s) := fun s ↦ by
    change (wheelBraidWord n).closure.crossing _ s = _
    rw [BraidWord.crossing_closure]
  rw [hcr, hcr, hcr] at hrel
  simp only [Fin.reduceAdd] at hrel
  rw [wheel_slot_odd_three] at hrel
  change (2 : ℤ) • wheelArcZ n k - wheelArcX n k -
    foxColoringGenerator (wheelDiagram n).toPDCode
      (.inl (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 1))) =
    0 at hrel
  exact (sub_eq_zero.1 hrel).symm

/-- Cyclic step for `wheelArcX`: `x_{(k+1) mod n} = 2 x_k - y_k`. -/
theorem wheelArcX_succ_mod (n : ℕ) (k : Fin n) :
    wheelArcX n ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩ =
      (2 : ℤ) • wheelArcX n k - wheelArcY n k := by
  have hkn : k.1 < n := k.2
  have hkmod_lt : (k.1 + 1) % n < n := Nat.mod_lt (k.1 + 1) k.pos
  have h2 := foxColoringGenerator_edgePair (wheelDiagram n).toPDCode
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
  have hep : (wheelDiagram n).toPDCode.edgePair.val
      (crossingSlotEquiv _ (⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩, 2)) =
      crossingSlotEquiv _
        (⟨2 * ((k.1 + 1) % n), by rw [length_wheelBraidWord]; omega⟩, 3) := by
    change (wheelBraidWord n).closure.edgePair.val _ = _
    rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
    simp only [hs, hidx, hin]
  rw [hep, wheel_slot_even_two] at h2
  exact h2

/-- Cyclic step for `wheelArcY`: `y_{(k+1) mod n} = z_k`. -/
theorem wheelArcY_succ_mod (n : ℕ) (k : Fin n) :
    wheelArcY n ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩ = wheelArcZ n k := by
  have hkn : k.1 < n := k.2
  have hkmod_lt : (k.1 + 1) % n < n := Nat.mod_lt (k.1 + 1) k.pos
  have h2 := foxColoringGenerator_edgePair (wheelDiagram n).toPDCode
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
  have hep : (wheelDiagram n).toPDCode.edgePair.val
      (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 2)) =
      crossingSlotEquiv _
        (⟨2 * ((k.1 + 1) % n), by rw [length_wheelBraidWord]; omega⟩, 0) := by
    change (wheelBraidWord n).closure.edgePair.val _ = _
    rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
    simp only [hs, hidx, hin]
  rw [hep, wheel_slot_odd_two] at h2
  exact h2

/-- Cyclic step for `wheelArcZ`: `z_{(k+1) mod n} = 2 z_k - x_k`. -/
theorem wheelArcZ_succ_mod (n : ℕ) (k : Fin n) :
    wheelArcZ n ⟨(k.1 + 1) % n, Nat.mod_lt _ k.pos⟩ =
      (2 : ℤ) • wheelArcZ n k - wheelArcX n k := by
  have hkn : k.1 < n := k.2
  have hkmod_lt : (k.1 + 1) % n < n := Nat.mod_lt (k.1 + 1) k.pos
  have h1 := foxColoringGenerator_edgePair (wheelDiagram n).toPDCode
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
  have hep : (wheelDiagram n).toPDCode.edgePair.val
      (crossingSlotEquiv _ (⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩, 1)) =
      crossingSlotEquiv _
        (⟨2 * ((k.1 + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩, 0) := by
    change (wheelBraidWord n).closure.edgePair.val _ = _
    rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
    simp only [hss, hidx, hin]
  rw [hep, wheel_slot_odd_one] at h1
  exact h1

end ArcGenerators

section Unrolling

@[simp] theorem foxQy_zero : foxQy 0 = 0 := by rw [foxQy_eq_foxPx, foxPx_zero]

theorem foxPx_succ_step (j : ℕ) : foxPx (j + 1) = foxPx j + foxQx j + 1 := by
  have h := foxP_succ j 1 0
  simpa [foxP_def, foxQ_def] using h

theorem foxPy_succ_step (j : ℕ) : foxPy (j + 1) = foxPy j + foxQy j := by
  have h := foxP_succ j 0 1
  simpa [foxP_def, foxQ_def] using h

theorem foxQx_succ_step (j : ℕ) : foxQx (j + 1) = foxPx (j + 1) + foxQx j := by
  have h := foxQ_succ j 1 0
  simpa [foxP_def, foxQ_def] using h

theorem foxQy_succ_step (j : ℕ) : foxQy (j + 1) = foxPy (j + 1) + foxQy j + 1 := by
  have h := foxQ_succ j 0 1
  simpa [foxP_def, foxQ_def] using h

/-- Closed formula unrolling `(x_k, y_k, z_k)` in terms of `(x_0, y_0, z_0)` and `foxP`, `foxQ`
when `y_0 = 0` in an additive commutative group `M`. -/
theorem wheel_unroll_of_y0_zero {M : Type*} [AddCommGroup M] {n : ℕ} (hn : 1 ≤ n)
    (x y z : ℕ → M) (hy0 : y 0 = 0)
    (hx : ∀ k < n, x ((k + 1) % n) = (2 : ℤ) • x k - y k)
    (hy : ∀ k < n, y ((k + 1) % n) = z k)
    (hz : ∀ k < n, z ((k + 1) % n) = (2 : ℤ) • z k - x k)
    (m : ℕ) :
    x (m % n) = x 0 - (foxPx m • (-x 0) + foxPy m • z 0) ∧
      z (m % n) = z 0 + (foxQx m • (-x 0) + foxQy m • z 0) ∧
      ∀ r, m = r + 1 → y (m % n) = z 0 + (foxQx r • (-x 0) + foxQy r • z 0) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, fun _ h ↦ absurd h (by omega)⟩
    · simp
    · simp
  | succ k ih =>
    rcases ih with ⟨ihx, ihz, ihy⟩
    have hkmod : k % n < n := Nat.mod_lt k (by omega)
    have hmod_succ : (k + 1) % n = (k % n + 1) % n := by
      simp [Nat.add_mod]
    have hy_step : y ((k + 1) % n) = z 0 + (foxQx k • (-x 0) + foxQy k • z 0) := by
      rw [hmod_succ, hy (k % n) hkmod, ihz]
    have hx_step : x ((k + 1) % n) = x 0 - (foxPx (k + 1) • (-x 0) + foxPy (k + 1) • z 0) := by
      rw [hmod_succ, hx (k % n) hkmod, ihx, foxPx_succ_step, foxPy_succ_step]
      cases k with
      | zero =>
        rw [Nat.zero_mod, hy0]
        simp only [foxPx_zero, foxPy_zero, foxQx_zero, foxQy_zero, zero_smul, add_zero, sub_zero,
          one_smul, zero_add]
        abel
      | succ r =>
        rw [ihy r rfl, foxQx_succ_step, foxQy_succ_step, foxPx_succ_step, foxPy_succ_step]
        simp only [add_zsmul, one_zsmul, two_zsmul, zsmul_add, zsmul_sub, zsmul_neg]
        abel
    have hz_step : z ((k + 1) % n) = z 0 + (foxQx (k + 1) • (-x 0) + foxQy (k + 1) • z 0) := by
      rw [hmod_succ, hz (k % n) hkmod, ihz, ihx, foxQx_succ_step, foxQy_succ_step,
        foxPx_succ_step, foxPy_succ_step]
      simp only [add_zsmul, one_zsmul, two_zsmul, zsmul_add, zsmul_neg]
      abel
    refine ⟨hx_step, hz_step, fun r hr ↦ ?_⟩
    cases hr
    exact hy_step

end Unrolling

end Papers.arxiv_2310_19979
