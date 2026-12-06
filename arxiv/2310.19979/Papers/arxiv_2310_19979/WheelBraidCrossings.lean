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

public import Papers.arxiv_2310_19979.WheelDiagram
import Mathlib.Tactic.FinCases

/-!
# Crossing-Permutation Combinatorics of the Wheel Braid Closure

Computes the letter sequence, strand-crossing lists `crossingsAt p`, and cyclic permutation
`nextCrossing p` for the wheel braid word `wheelBraidWord n = [σ₁, σ₂⁻¹]^n`, providing reusable
arc-gluing lemmas for both the Fox coloring group and Alexander-Burau-Fox module presentations
of `wheelDiagram n`.
-/

public section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.PDCode

/-- Canonical base half-edge of `wheelDiagram n` (`1 ≤ n`), at crossing `0`, slot `0`
(the bottom of the middle strand `1`). -/
def wheelBaseGen {n : ℕ} (hn : 1 ≤ n) : FoxGen (wheelDiagram n).toPDCode :=
  .inl (crossingSlotEquiv _ (⟨0, by rw [length_wheelBraidWord]; omega⟩, 0))

theorem wheelBaseGen_def {n : ℕ} (hn : 1 ≤ n) :
    wheelBaseGen hn =
      .inl (crossingSlotEquiv _ (⟨0, by rw [length_wheelBraidWord]; omega⟩, 0)) := by rfl

/-- Even-indexed letters of `wheelBraidWord n` are `σ₁` (`(0, 1)`). -/
theorem wheelBraidWord_getElem_even {n k : ℕ} (hk : k < n) :
    (wheelBraidWord n)[2 * k]'(by rw [length_wheelBraidWord]; omega) =
      ((0 : Fin 2), (1 : ℤˣ)) := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ r =>
      simp only [wheelBraidWord_succ, wheelStepWord_def, List.cons_append, List.nil_append]
      exact ih (by omega)

/-- Odd-indexed letters of `wheelBraidWord n` are `σ₂⁻¹` (`(1, -1)`). -/
theorem wheelBraidWord_getElem_odd {n k : ℕ} (hk : k < n) :
    (wheelBraidWord n)[2 * k + 1]'(by rw [length_wheelBraidWord]; omega) =
      ((1 : Fin 2), (-1 : ℤˣ)) := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ r =>
      simp only [wheelBraidWord_succ, wheelStepWord_def, List.cons_append, List.nil_append]
      exact ih (by omega)

private lemma map_val_crossingsAt_wheelBraidWord_succ (m : ℕ) (p : Fin 3) :
    List.map Fin.val ((wheelBraidWord (m + 1)).crossingsAt p) =
      (if p = strand (0 : Fin 2) ∨ p = strandSucc (0 : Fin 2) then [0] else []) ++
        ((if p = strand (1 : Fin 2) ∨ p = strandSucc (1 : Fin 2) then [1] else []) ++
          List.map (fun y ↦ y + 2) (List.map Fin.val ((wheelBraidWord m).crossingsAt p))) := by
  rw [wheelBraidWord_succ, wheelStepWord_def]
  simp only [List.cons_append, List.nil_append, BraidWord.crossingsAt_cons,
    List.map_append, List.map_map, Function.comp_def]
  split_ifs <;> simp [Nat.add_assoc]

/-- Crossings touching strand `0` in `wheelBraidWord n` are the even indices `2k`. -/
theorem crossingsAt_wheelBraidWord_zero (n : ℕ) :
    (wheelBraidWord n).crossingsAt 0 =
      (List.finRange n).map fun k ↦ ⟨2 * k.1, by rw [length_wheelBraidWord]; omega⟩ := by
  apply (List.map_injective_iff.2 Fin.val_injective)
  simp only [List.map_map, Function.comp_def]
  induction n with
  | zero =>
    rw [wheelBraidWord_zero, BraidWord.crossingsAt_nil]
    simp
  | succ m ih =>
    have h0 : ((0 : Fin 3) = strand (0 : Fin 2) ∨ (0 : Fin 3) = strandSucc (0 : Fin 2)) :=
      Or.inl (Fin.ext (by simp [val_strand]))
    have h1 : ¬((0 : Fin 3) = strand (1 : Fin 2) ∨ (0 : Fin 3) = strandSucc (1 : Fin 2)) := by
      rintro (h | h) <;> have hv := congrArg Fin.val h <;>
        simp [val_strand, val_strandSucc] at hv
    rw [map_val_crossingsAt_wheelBraidWord_succ, ite_eq_left h0, ite_eq_right h1, ih, List.map_map]
    simp only [List.singleton_append, List.nil_append, List.finRange_succ, List.map_cons,
      List.map_map, Function.comp_def, Fin.val_zero, Fin.val_succ, mul_zero]
    congr 1

/-- Crossings touching strand `2` in `wheelBraidWord n` are the odd indices `2k + 1`. -/
theorem crossingsAt_wheelBraidWord_two (n : ℕ) :
    (wheelBraidWord n).crossingsAt 2 =
      (List.finRange n).map fun k ↦ ⟨2 * k.1 + 1, by rw [length_wheelBraidWord]; omega⟩ := by
  apply (List.map_injective_iff.2 Fin.val_injective)
  simp only [List.map_map, Function.comp_def]
  induction n with
  | zero =>
    rw [wheelBraidWord_zero, BraidWord.crossingsAt_nil]
    simp
  | succ m ih =>
    have h0 : ¬((2 : Fin 3) = strand (0 : Fin 2) ∨ (2 : Fin 3) = strandSucc (0 : Fin 2)) := by
      rintro (h | h) <;> have hv := congrArg Fin.val h <;>
        simp [val_strand, val_strandSucc] at hv
    have h1 : ((2 : Fin 3) = strand (1 : Fin 2) ∨ (2 : Fin 3) = strandSucc (1 : Fin 2)) :=
      Or.inr (Fin.ext (by simp [val_strandSucc]))
    rw [map_val_crossingsAt_wheelBraidWord_succ, ite_eq_right h0, ite_eq_left h1, ih, List.map_map]
    simp only [List.singleton_append, List.nil_append, List.finRange_succ, List.map_cons,
      List.map_map, Function.comp_def, Fin.val_zero, Fin.val_succ]
    congr 1

/-- Crossings touching strand `1` in `wheelBraidWord n` are all indices `0, 1, ..., 2n - 1`. -/
theorem crossingsAt_wheelBraidWord_one (n : ℕ) :
    (wheelBraidWord n).crossingsAt 1 =
      (List.finRange (2 * n)).map fun j ↦ ⟨j.1, by rw [length_wheelBraidWord]; exact j.2⟩ := by
  apply (List.map_injective_iff.2 Fin.val_injective)
  simp only [List.map_map, Function.comp_def]
  induction n with
  | zero =>
    rw [wheelBraidWord_zero, BraidWord.crossingsAt_nil]
    simp
  | succ m ih =>
    have h0 : ((1 : Fin 3) = strand (0 : Fin 2) ∨ (1 : Fin 3) = strandSucc (0 : Fin 2)) :=
      Or.inr (Fin.ext (by simp [val_strandSucc]))
    have h1 : ((1 : Fin 3) = strand (1 : Fin 2) ∨ (1 : Fin 3) = strandSucc (1 : Fin 2)) :=
      Or.inl (Fin.ext (by simp [val_strand]))
    rw [map_val_crossingsAt_wheelBraidWord_succ, ite_eq_left h0, ite_eq_left h1, ih, List.map_map]
    have hlen : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hlen, List.finRange_succ, List.finRange_succ]
    simp only [List.singleton_append, List.map_cons, List.map_map, Function.comp_def, Fin.val_zero,
      Fin.val_succ]

/-- Next crossing on strand `0` after `2k` is `2(k+1)` (or `0` when `k + 1 = n`). -/
theorem nextCrossing_wheelBraidWord_zero {n k : ℕ} (hk : k < n) :
    (wheelBraidWord n).nextCrossing 0 ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ =
      if hkl : k + 1 = n then ⟨0, by rw [length_wheelBraidWord]; omega⟩
      else ⟨2 * (k + 1), by rw [length_wheelBraidWord]; omega⟩ := by
  have hk' : k < ((wheelBraidWord n).crossingsAt 0).length := by
    rw [crossingsAt_wheelBraidWord_zero]
    simp only [List.length_map, List.length_finRange]
    exact hk
  have hcur : ((wheelBraidWord n).crossingsAt 0)[k] =
      ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := by
    simp [crossingsAt_wheelBraidWord_zero]
  have hfp := (wheelBraidWord n).nextCrossing_apply_getElem 0 k hk'
  rw [hcur] at hfp
  rw [hfp]
  simp only [crossingsAt_wheelBraidWord_zero, List.length_map, List.length_finRange,
    List.getElem_map, List.getElem_finRange]
  split_ifs with hkl
  · have hmod : (k + 1) % n = 0 := by rw [hkl, Nat.mod_self]
    simp [hmod]
  · have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt (by omega)
    simp [hmod]

/-- Previous crossing on strand `0` before `2k` is `2(k-1)` (or `2(n-1)` when `k = 0`). -/
theorem nextCrossing_symm_wheelBraidWord_zero {n k : ℕ} (hk : k < n) :
    ((wheelBraidWord n).nextCrossing 0).symm ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ =
      if hk0 : k = 0 then ⟨2 * (n - 1), by rw [length_wheelBraidWord]; omega⟩
      else ⟨2 * (k - 1), by rw [length_wheelBraidWord]; omega⟩ := by
  rw [Equiv.symm_apply_eq]
  split_ifs with hk0
  · subst hk0
    have h := nextCrossing_wheelBraidWord_zero (n := n) (k := n - 1) (by omega)
    have hkl : (n - 1) + 1 = n := by omega
    rw [dite_eq_left hkl] at h
    exact h.symm
  · have h := nextCrossing_wheelBraidWord_zero (n := n) (k := k - 1) (by omega)
    have hkl : (k - 1) + 1 ≠ n := by omega
    rw [dite_eq_right hkl] at h
    convert h.symm using 2
    omega

/-- Next crossing on strand `2` after `2k + 1` is `2(k+1) + 1` (or `1` when `k + 1 = n`). -/
theorem nextCrossing_wheelBraidWord_two {n k : ℕ} (hk : k < n) :
    (wheelBraidWord n).nextCrossing 2 ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ =
      if hkl : k + 1 = n then ⟨1, by rw [length_wheelBraidWord]; omega⟩
      else ⟨2 * (k + 1) + 1, by rw [length_wheelBraidWord]; omega⟩ := by
  have hk' : k < ((wheelBraidWord n).crossingsAt 2).length := by
    rw [crossingsAt_wheelBraidWord_two]
    simp only [List.length_map, List.length_finRange]
    exact hk
  have hcur : ((wheelBraidWord n).crossingsAt 2)[k] =
      ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := by
    simp [crossingsAt_wheelBraidWord_two]
  have hfp := (wheelBraidWord n).nextCrossing_apply_getElem 2 k hk'
  rw [hcur] at hfp
  rw [hfp]
  simp only [crossingsAt_wheelBraidWord_two, List.length_map, List.length_finRange,
    List.getElem_map, List.getElem_finRange]
  split_ifs with hkl
  · have hmod : (k + 1) % n = 0 := by rw [hkl, Nat.mod_self]
    simp [hmod]
  · have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt (by omega)
    simp [hmod]

/-- Previous crossing on strand `2` before `2k + 1` is `2(k-1) + 1`
(or `2(n-1) + 1` when `k = 0`). -/
theorem nextCrossing_symm_wheelBraidWord_two {n k : ℕ} (hk : k < n) :
    ((wheelBraidWord n).nextCrossing 2).symm ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ =
      if hk0 : k = 0 then ⟨2 * (n - 1) + 1, by rw [length_wheelBraidWord]; omega⟩
      else ⟨2 * (k - 1) + 1, by rw [length_wheelBraidWord]; omega⟩ := by
  rw [Equiv.symm_apply_eq]
  split_ifs with hk0
  · subst hk0
    have h := nextCrossing_wheelBraidWord_two (n := n) (k := n - 1) (by omega)
    have hkl : (n - 1) + 1 = n := by omega
    rw [dite_eq_left hkl] at h
    exact h.symm
  · have h := nextCrossing_wheelBraidWord_two (n := n) (k := k - 1) (by omega)
    have hkl : (k - 1) + 1 ≠ n := by omega
    rw [dite_eq_right hkl] at h
    convert h.symm using 2
    omega

/-- Next crossing on strand `1` after `j` (`j < 2n`) is `j + 1` (or `0` when `j + 1 = 2n`). -/
theorem nextCrossing_wheelBraidWord_one {n j : ℕ} (hj : j < 2 * n) :
    (wheelBraidWord n).nextCrossing 1 ⟨j, by rw [length_wheelBraidWord]; exact hj⟩ =
      if hjl : j + 1 = 2 * n then ⟨0, by rw [length_wheelBraidWord]; omega⟩
      else ⟨j + 1, by rw [length_wheelBraidWord]; omega⟩ := by
  have hj' : j < ((wheelBraidWord n).crossingsAt 1).length := by
    rw [crossingsAt_wheelBraidWord_one]
    simp only [List.length_map, List.length_finRange]
    exact hj
  have hcur : ((wheelBraidWord n).crossingsAt 1)[j] =
      ⟨j, by rw [length_wheelBraidWord]; exact hj⟩ := by
    simp [crossingsAt_wheelBraidWord_one]
  have hfp := (wheelBraidWord n).nextCrossing_apply_getElem 1 j hj'
  rw [hcur] at hfp
  rw [hfp]
  simp only [crossingsAt_wheelBraidWord_one, List.length_map, List.length_finRange,
    List.getElem_map, List.getElem_finRange]
  split_ifs with hjl
  · have hmod : (j + 1) % (2 * n) = 0 := by rw [hjl, Nat.mod_self]
    simp [hmod]
  · have hmod : (j + 1) % (2 * n) = j + 1 := Nat.mod_eq_of_lt (by omega)
    simp [hmod]

/-- Previous crossing on strand `1` before `j` (`j < 2n`) is `j - 1` (or `2n - 1` when `j = 0`). -/
theorem nextCrossing_symm_wheelBraidWord_one {n j : ℕ} (hj : j < 2 * n) :
    ((wheelBraidWord n).nextCrossing 1).symm ⟨j, by rw [length_wheelBraidWord]; exact hj⟩ =
      if hj0 : j = 0 then ⟨2 * n - 1, by rw [length_wheelBraidWord]; omega⟩
      else ⟨j - 1, by rw [length_wheelBraidWord]; omega⟩ := by
  rw [Equiv.symm_apply_eq]
  split_ifs with hj0
  · subst hj0
    have h := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * n - 1) (by omega)
    have hjl : (2 * n - 1) + 1 = 2 * n := by omega
    rw [dite_eq_left hjl] at h
    exact h.symm
  · have h := nextCrossing_wheelBraidWord_one (n := n) (j := j - 1) (by omega)
    have hjl : (j - 1) + 1 ≠ 2 * n := by omega
    rw [dite_eq_right hjl] at h
    convert h.symm using 2
    omega

/-- `wheelDiagram 0` has `3` crossing-free circle components (the 3-component unlink). -/
@[simp]
theorem crossinglessComponentCount_wheelDiagram_zero :
    (wheelDiagram 0).crossinglessComponentCount = 3 := by
  change (wheelBraidWord 0).closure.crossinglessComponentCount = 3
  rw [BraidWord.crossinglessComponentCount_closure]
  have hf : (Finset.univ.filter fun p : Fin 3 ↦ (wheelBraidWord 0).crossingsAt p = []) =
      Finset.univ := by
    rw [Finset.filter_eq_self]
    intro p _
    exact (crossingsAt_wheelBraidWord_eq_nil_iff 0 p).2 rfl
  rw [hf, Finset.card_univ, Fintype.card_fin]

private def wheelTwoIdx (i : Fin 4) : Fin (wheelBraidWord 2).length :=
  ⟨i.1, by rw [length_wheelBraidWord]; omega⟩

private def wheelTwoPair : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 0) => (3, 2) | (0, 1) => (1, 3) | (0, 2) => (2, 3) | (0, 3) => (2, 2)
  | (1, 0) => (3, 1) | (1, 1) => (3, 0) | (1, 2) => (2, 0) | (1, 3) => (0, 1)
  | (2, 0) => (1, 2) | (2, 1) => (3, 3) | (2, 2) => (0, 3) | (2, 3) => (0, 2)
  | (3, 0) => (1, 1) | (3, 1) => (1, 0) | (3, 2) => (0, 0) | (3, 3) => (2, 1)

private lemma wheelTwo_edgePair (i s : Fin 4) :
    (wheelDiagram 2).toPDCode.edgePair.val
      (crossingSlotEquiv _ (wheelTwoIdx i, s)) =
      crossingSlotEquiv _
        (wheelTwoIdx (wheelTwoPair (i, s)).1, (wheelTwoPair (i, s)).2) := by
  change (wheelBraidWord 2).closure.edgePair.val _ = _
  have hw0 : (wheelBraidWord 2)[(wheelTwoIdx 0).1] =
      ((0 : Fin 2), (1 : ℤˣ)) := wheelBraidWord_getElem_even (n := 2) (k := 0) (by omega)
  have hw1 : (wheelBraidWord 2)[(wheelTwoIdx 1).1] =
      ((1 : Fin 2), (-1 : ℤˣ)) := wheelBraidWord_getElem_odd (n := 2) (k := 0) (by omega)
  have hw2 : (wheelBraidWord 2)[(wheelTwoIdx 2).1] =
      ((0 : Fin 2), (1 : ℤˣ)) := wheelBraidWord_getElem_even (n := 2) (k := 1) (by omega)
  have hw3 : (wheelBraidWord 2)[(wheelTwoIdx 3).1] =
      ((1 : Fin 2), (-1 : ℤˣ)) := wheelBraidWord_getElem_odd (n := 2) (k := 1) (by omega)
  have hs0 : strand (0 : Fin 2) = (0 : Fin 3) := Fin.ext (by simp [val_strand])
  have hss0 : strandSucc (0 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp [val_strandSucc])
  have hs1 : strand (1 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp [val_strand])
  have hss1 : strandSucc (1 : Fin 2) = (2 : Fin 3) := Fin.ext (by simp [val_strandSucc])
  have nz0 : (wheelBraidWord 2).nextCrossing 0 (wheelTwoIdx 0) = wheelTwoIdx 2 := by
    simpa [wheelTwoIdx] using nextCrossing_wheelBraidWord_zero (n := 2) (k := 0) (by omega)
  have nz2 : (wheelBraidWord 2).nextCrossing 0 (wheelTwoIdx 2) = wheelTwoIdx 0 := by
    simpa [wheelTwoIdx] using nextCrossing_wheelBraidWord_zero (n := 2) (k := 1) (by omega)
  have nzs0 : ((wheelBraidWord 2).nextCrossing 0).symm (wheelTwoIdx 0) = wheelTwoIdx 2 := by
    simpa [wheelTwoIdx] using nextCrossing_symm_wheelBraidWord_zero (n := 2) (k := 0) (by omega)
  have nzs2 : ((wheelBraidWord 2).nextCrossing 0).symm (wheelTwoIdx 2) = wheelTwoIdx 0 := by
    simpa [wheelTwoIdx] using nextCrossing_symm_wheelBraidWord_zero (n := 2) (k := 1) (by omega)
  have nt1 : (wheelBraidWord 2).nextCrossing 2 (wheelTwoIdx 1) = wheelTwoIdx 3 := by
    simpa [wheelTwoIdx] using nextCrossing_wheelBraidWord_two (n := 2) (k := 0) (by omega)
  have nt3 : (wheelBraidWord 2).nextCrossing 2 (wheelTwoIdx 3) = wheelTwoIdx 1 := by
    simpa [wheelTwoIdx] using nextCrossing_wheelBraidWord_two (n := 2) (k := 1) (by omega)
  have nts1 : ((wheelBraidWord 2).nextCrossing 2).symm (wheelTwoIdx 1) = wheelTwoIdx 3 := by
    simpa [wheelTwoIdx] using nextCrossing_symm_wheelBraidWord_two (n := 2) (k := 0) (by omega)
  have nts3 : ((wheelBraidWord 2).nextCrossing 2).symm (wheelTwoIdx 3) = wheelTwoIdx 1 := by
    simpa [wheelTwoIdx] using nextCrossing_symm_wheelBraidWord_two (n := 2) (k := 1) (by omega)
  have no0 : (wheelBraidWord 2).nextCrossing 1 (wheelTwoIdx 0) = wheelTwoIdx 1 := by
    simpa [wheelTwoIdx] using nextCrossing_wheelBraidWord_one (n := 2) (j := 0) (by omega)
  have no1 : (wheelBraidWord 2).nextCrossing 1 (wheelTwoIdx 1) = wheelTwoIdx 2 := by
    simpa [wheelTwoIdx] using nextCrossing_wheelBraidWord_one (n := 2) (j := 1) (by omega)
  have no2 : (wheelBraidWord 2).nextCrossing 1 (wheelTwoIdx 2) = wheelTwoIdx 3 := by
    simpa [wheelTwoIdx] using nextCrossing_wheelBraidWord_one (n := 2) (j := 2) (by omega)
  have no3 : (wheelBraidWord 2).nextCrossing 1 (wheelTwoIdx 3) = wheelTwoIdx 0 := by
    simpa [wheelTwoIdx] using nextCrossing_wheelBraidWord_one (n := 2) (j := 3) (by omega)
  have nos0 : ((wheelBraidWord 2).nextCrossing 1).symm (wheelTwoIdx 0) = wheelTwoIdx 3 := by
    simpa [wheelTwoIdx] using nextCrossing_symm_wheelBraidWord_one (n := 2) (j := 0) (by omega)
  have nos1 : ((wheelBraidWord 2).nextCrossing 1).symm (wheelTwoIdx 1) = wheelTwoIdx 0 := by
    simpa [wheelTwoIdx] using nextCrossing_symm_wheelBraidWord_one (n := 2) (j := 1) (by omega)
  have nos2 : ((wheelBraidWord 2).nextCrossing 1).symm (wheelTwoIdx 2) = wheelTwoIdx 1 := by
    simpa [wheelTwoIdx] using nextCrossing_symm_wheelBraidWord_one (n := 2) (j := 2) (by omega)
  have nos3 : ((wheelBraidWord 2).nextCrossing 1).symm (wheelTwoIdx 3) = wheelTwoIdx 2 := by
    simpa [wheelTwoIdx] using nextCrossing_symm_wheelBraidWord_one (n := 2) (j := 3) (by omega)
  have hin : ∀ {j : Fin (wheelBraidWord 2).length} {ε : ℤˣ} {p : Fin 2} {a b : Fin 3},
      (wheelBraidWord 2)[j.1] = (p, ε) → strand p = a → strandSucc p = b →
        (wheelBraidWord 2).incomingSlot j a = 3 ∧
          (wheelBraidWord 2).incomingSlot j b = 0 := by
    rintro j ε p _ _ h rfl rfl
    constructor
    · have hp : strand p = strand (wheelBraidWord 2)[j.1].1 := congrArg (fun x ↦ strand x.1) h.symm
      rw [hp]; exact (wheelBraidWord 2).incomingSlot_strand j
    · have hp : strandSucc p = strandSucc (wheelBraidWord 2)[j.1].1 :=
        congrArg (fun x ↦ strandSucc x.1) h.symm
      rw [hp]; exact (wheelBraidWord 2).incomingSlot_strandSucc j
  have hout : ∀ {j : Fin (wheelBraidWord 2).length} {ε : ℤˣ} {p : Fin 2} {a b : Fin 3},
      (wheelBraidWord 2)[j.1] = (p, ε) → strand p = a → strandSucc p = b →
        (wheelBraidWord 2).outgoingSlot j a = 2 ∧
          (wheelBraidWord 2).outgoingSlot j b = 1 := by
    rintro j ε p _ _ h rfl rfl
    constructor
    · have hp : strand p = strand (wheelBraidWord 2)[j.1].1 := congrArg (fun x ↦ strand x.1) h.symm
      rw [hp]; exact (wheelBraidWord 2).outgoingSlot_strand j
    · have hp : strandSucc p = strandSucc (wheelBraidWord 2)[j.1].1 :=
        congrArg (fun x ↦ strandSucc x.1) h.symm
      rw [hp]; exact (wheelBraidWord 2).outgoingSlot_strandSucc j
  have hi0 := hin (j := wheelTwoIdx 0) hw0 hs0 hss0
  have hi1 := hin (j := wheelTwoIdx 1) hw1 hs1 hss1
  have hi2 := hin (j := wheelTwoIdx 2) hw2 hs0 hss0
  have hi3 := hin (j := wheelTwoIdx 3) hw3 hs1 hss1
  have ho0 := hout (j := wheelTwoIdx 0) hw0 hs0 hss0
  have ho1 := hout (j := wheelTwoIdx 1) hw1 hs1 hss1
  have ho2 := hout (j := wheelTwoIdx 2) hw2 hs0 hss0
  have ho3 := hout (j := wheelTwoIdx 3) hw3 hs1 hss1
  have hslot : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    intro a; fin_cases a <;> simp
  rcases hslot i with rfl | rfl | rfl | rfl <;>
    rcases hslot s with rfl | rfl | rfl | rfl
  all_goals
    change (wheelBraidWord 2).closure.edgePair.val _ = _
    first
    | rw [BraidWord.edgePair_closure_crossingSlotEquiv_zero]
    | rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
    | rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
    | rw [BraidWord.edgePair_closure_crossingSlotEquiv_three]
    try rw [hw0]
    try rw [hw1]
    try rw [hw2]
    try rw [hw3]
    try rw [hs0]
    try rw [hss0]
    try rw [hs1]
    try rw [hss1]
    try rw [nz0]
    try rw [nz2]
    try rw [nzs0]
    try rw [nzs2]
    try rw [nt1]
    try rw [nt3]
    try rw [nts1]
    try rw [nts3]
    try rw [no0]
    try rw [no1]
    try rw [no2]
    try rw [no3]
    try rw [nos0]
    try rw [nos1]
    try rw [nos2]
    try rw [nos3]
    try rw [hi0.1]
    try rw [hi0.2]
    try rw [hi1.1]
    try rw [hi1.2]
    try rw [hi2.1]
    try rw [hi2.2]
    try rw [hi3.1]
    try rw [hi3.2]
    try rw [ho0.1]
    try rw [ho0.2]
    try rw [ho1.1]
    try rw [ho1.2]
    try rw [ho2.1]
    try rw [ho2.2]
    try rw [ho3.1]
    try rw [ho3.2]
    rfl

private lemma wheelTwo_isOver (i s : Fin 4) :
    (wheelDiagram 2).toPDCode.isOver (wheelTwoIdx i) s =
      if i.1 % 2 = 0 then decide (s = 1 ∨ s = 3) else decide (s = 0 ∨ s = 2) := by
  change (wheelBraidWord 2).closure.isOver (wheelTwoIdx i) s = _
  rw [PDCode.isOver_def, BraidWord.overPair_closure]
  have hw0 : (wheelBraidWord 2)[(wheelTwoIdx 0).1] = ((0 : Fin 2), (1 : ℤˣ)) :=
    wheelBraidWord_getElem_even (n := 2) (k := 0) (by omega)
  have hw1 : (wheelBraidWord 2)[(wheelTwoIdx 1).1] = ((1 : Fin 2), (-1 : ℤˣ)) :=
    wheelBraidWord_getElem_odd (n := 2) (k := 0) (by omega)
  have hw2 : (wheelBraidWord 2)[(wheelTwoIdx 2).1] = ((0 : Fin 2), (1 : ℤˣ)) :=
    wheelBraidWord_getElem_even (n := 2) (k := 1) (by omega)
  have hw3 : (wheelBraidWord 2)[(wheelTwoIdx 3).1] = ((1 : Fin 2), (-1 : ℤˣ)) :=
    wheelBraidWord_getElem_odd (n := 2) (k := 1) (by omega)
  fin_cases i <;> dsimp
  · simp only [hw0]; fin_cases s <;> decide
  · simp only [hw1]; fin_cases s <;> decide
  · simp only [hw2]; fin_cases s <;> decide
  · simp only [hw3]; fin_cases s <;> decide

private def wheelTwoSlotLab : Fin (wheelBraidWord 2).length × Fin 4 → Fin 4
  | (⟨0, _⟩, 3) | (⟨0, _⟩, 1) | (⟨1, _⟩, 3) | (⟨2, _⟩, 2) => 0
  | (⟨0, _⟩, 0) | (⟨3, _⟩, 2) | (⟨3, _⟩, 0) | (⟨1, _⟩, 1) => 1
  | (⟨1, _⟩, 0) | (⟨1, _⟩, 2) | (⟨2, _⟩, 0) | (⟨3, _⟩, 1) => 2
  | _ => 3

private def wheelTwoLab : FoxGen (wheelDiagram 2).toPDCode → Fin 4
  | .inl h => wheelTwoSlotLab ((crossingSlotEquiv _).symm h)
  | .inr c => Fin.elim0 (by
      have hc := crossinglessComponentCount_wheelDiagram (n := 2) (by omega)
      exact hc ▸ c)

private def wheelTwoRep : Fin 4 → FoxGen (wheelDiagram 2).toPDCode
  | 0 => .inl (crossingSlotEquiv _ (wheelTwoIdx 0, 3))
  | 1 => .inl (crossingSlotEquiv _ (wheelTwoIdx 0, 0))
  | 2 => .inl (crossingSlotEquiv _ (wheelTwoIdx 1, 0))
  | 3 => .inl (crossingSlotEquiv _ (wheelTwoIdx 2, 3))

private lemma wheelTwoLab_rep (k : Fin 4) : wheelTwoLab (wheelTwoRep k) = k := by
  fin_cases k <;>
    simp [wheelTwoLab, wheelTwoRep, wheelTwoSlotLab, wheelTwoIdx, Equiv.symm_apply_apply]

private lemma wheelTwoLab_step {x y : FoxGen (wheelDiagram 2).toPDCode}
    (h : ArcStep (wheelDiagram 2).toPDCode x y) : wheelTwoLab x = wheelTwoLab y := by
  cases h with
  | edgePair h =>
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
    have hi2 : i.1 < 4 := by have hl := length_wheelBraidWord 2; have := i.isLt; omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin 4, i = wheelTwoIdx k := ⟨⟨i.1, hi2⟩, Fin.ext rfl⟩
    rw [wheelTwo_edgePair]
    simp only [wheelTwoLab, Equiv.symm_apply_apply]
    fin_cases k <;> fin_cases s <;> decide
  | over i s hs =>
    have hi2 : i.1 < 4 := by have hl := length_wheelBraidWord 2; have := i.isLt; omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin 4, i = wheelTwoIdx k := ⟨⟨i.1, hi2⟩, Fin.ext rfl⟩
    rw [wheelTwo_isOver] at hs
    change wheelTwoLab (.inl ((wheelBraidWord 2).closure.crossing _ s)) =
      wheelTwoLab (.inl ((wheelBraidWord 2).closure.crossing _ (s + 2)))
    simp only [BraidWord.crossing_closure, wheelTwoLab, Equiv.symm_apply_apply]
    fin_cases k <;> fin_cases s <;> simp at hs <;> decide

private lemma pdArcMk_step_edgePair (i s : Fin 4) :
    pdArcMk (wheelDiagram 2).toPDCode
      (.inl (crossingSlotEquiv _
        (wheelTwoIdx (wheelTwoPair (i, s)).1, (wheelTwoPair (i, s)).2))) =
      pdArcMk (wheelDiagram 2).toPDCode
        (.inl (crossingSlotEquiv _ (wheelTwoIdx i, s))) := by
  rw [← wheelTwo_edgePair i s, pdArcMk_edgePair]

private lemma pdArcMk_step_over (i s : Fin 4)
    (hs : (wheelDiagram 2).toPDCode.isOver (wheelTwoIdx i) s = true) :
    pdArcMk (wheelDiagram 2).toPDCode
      (.inl (crossingSlotEquiv _ (wheelTwoIdx i, s + 2))) =
      pdArcMk (wheelDiagram 2).toPDCode
        (.inl (crossingSlotEquiv _ (wheelTwoIdx i, s))) := by
  have h := pdArcMk_crossing_of_isOver (wheelDiagram 2).toPDCode (wheelTwoIdx i) s hs
  change pdArcMk _ (.inl ((wheelBraidWord 2).closure.crossing _ (s + 2))) =
    pdArcMk _ (.inl ((wheelBraidWord 2).closure.crossing _ s)) at h
  simpa [BraidWord.crossing_closure] using h

private lemma wheelTwoRep_lab (x : FoxGen (wheelDiagram 2).toPDCode) :
    pdArcMk (wheelDiagram 2).toPDCode (wheelTwoRep (wheelTwoLab x)) =
      pdArcMk (wheelDiagram 2).toPDCode x := by
  rcases x with h | c
  · obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
    have hi2 : i.1 < 4 := by have hl := length_wheelBraidWord 2; have := i.isLt; omega
    obtain ⟨k, rfl⟩ : ∃ k : Fin 4, i = wheelTwoIdx k := ⟨⟨i.1, hi2⟩, Fin.ext rfl⟩
    simp only [wheelTwoLab, Equiv.symm_apply_apply]
    have ho03 : (wheelDiagram 2).toPDCode.isOver (wheelTwoIdx 0) 3 = true := by
      rw [wheelTwo_isOver]; decide
    have ho10 : (wheelDiagram 2).toPDCode.isOver (wheelTwoIdx 1) 0 = true := by
      rw [wheelTwo_isOver]; decide
    have ho23 : (wheelDiagram 2).toPDCode.isOver (wheelTwoIdx 2) 3 = true := by
      rw [wheelTwo_isOver]; decide
    have ho32 : (wheelDiagram 2).toPDCode.isOver (wheelTwoIdx 3) 2 = true := by
      rw [wheelTwo_isOver]; decide
    have h01 : pdArcMk (wheelDiagram 2).toPDCode (.inl (crossingSlotEquiv _ (wheelTwoIdx 0, 1))) =
        pdArcMk _ (.inl (crossingSlotEquiv _ (wheelTwoIdx 0, 3))) := by
      simpa using pdArcMk_step_over 0 3 ho03
    have h30 : pdArcMk (wheelDiagram 2).toPDCode (.inl (crossingSlotEquiv _ (wheelTwoIdx 3, 0))) =
        pdArcMk _ (.inl (crossingSlotEquiv _ (wheelTwoIdx 3, 2))) := by
      simpa using pdArcMk_step_over 3 2 ho32
    have h12 : pdArcMk (wheelDiagram 2).toPDCode (.inl (crossingSlotEquiv _ (wheelTwoIdx 1, 2))) =
        pdArcMk _ (.inl (crossingSlotEquiv _ (wheelTwoIdx 1, 0))) := by
      simpa using pdArcMk_step_over 1 0 ho10
    have h21 : pdArcMk (wheelDiagram 2).toPDCode (.inl (crossingSlotEquiv _ (wheelTwoIdx 2, 1))) =
        pdArcMk _ (.inl (crossingSlotEquiv _ (wheelTwoIdx 2, 3))) := by
      simpa using pdArcMk_step_over 2 3 ho23
    fin_cases k <;> fin_cases s <;>
      dsimp only [wheelTwoSlotLab, wheelTwoIdx, wheelTwoRep]
    · rfl
    · exact h01.symm
    · exact (pdArcMk_step_edgePair 2 3).symm
    · rfl
    · rfl
    · exact ((pdArcMk_step_edgePair 3 0).trans h30 |>.trans (pdArcMk_step_edgePair 0 0)).symm
    · exact h12.symm
    · exact ((pdArcMk_step_edgePair 0 1).trans h01).symm
    · exact ((pdArcMk_step_edgePair 1 2).trans h12).symm
    · exact h21.symm
    · exact (pdArcMk_step_edgePair 0 3).symm
    · rfl
    · exact (h30.trans (pdArcMk_step_edgePair 0 0)).symm
    · exact (pdArcMk_step_edgePair 1 0).symm
    · exact (pdArcMk_step_edgePair 0 0).symm
    · exact ((pdArcMk_step_edgePair 2 1).trans h21).symm
  · exact Fin.elim0 (by
      have hc := crossinglessComponentCount_wheelDiagram (n := 2) (by omega)
      exact hc ▸ c)

private noncomputable def wheelDiagramTwoArcEquiv : PDArc (wheelDiagram 2).toPDCode ≃ Fin 4 where
  toFun := Quotient.lift wheelTwoLab fun _ _ h ↦ by
    induction h with
    | rel _ _ hr => exact wheelTwoLab_step hr
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  invFun k := pdArcMk (wheelDiagram 2).toPDCode (wheelTwoRep k)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | _ x => exact wheelTwoRep_lab x
  right_inv k := wheelTwoLab_rep k

/-- `wheelDiagram 2` has exactly `4` distinct arcs (`|arcs(D_2)| = 4`). -/
theorem card_pdArc_wheelDiagram_two :
    Fintype.card (PDArc (wheelDiagram 2).toPDCode) = 4 := by
  rw [Fintype.card_congr wheelDiagramTwoArcEquiv, Fintype.card_fin]

/-- The augmentation of the sum of all `4` distinct arc generators of `wheelDiagram 2` is `4`. -/
theorem foxColoringAugmentation_sum_arcs_wheelDiagram_two :
    foxColoringAugmentation (wheelDiagram 2).toPDCode
      (∑ a : PDArc (wheelDiagram 2).toPDCode,
        foxColoringArcGenerator (wheelDiagram 2).toPDCode a) = 4 := by
  rw [map_sum]
  have h1 : ∀ a : PDArc (wheelDiagram 2).toPDCode,
      foxColoringAugmentation (wheelDiagram 2).toPDCode
        (foxColoringArcGenerator (wheelDiagram 2).toPDCode a) = 1 := by
    intro a
    induction a using Quotient.inductionOn with
    | _ x =>
      change foxColoringAugmentation _ (foxColoringArcGenerator _ (pdArcMk _ x)) = 1
      rw [foxColoringArcGenerator_pdArcMk, foxColoringAugmentation_foxColoringGenerator]
  simp only [h1, Finset.sum_const, Finset.card_univ, card_pdArc_wheelDiagram_two, nsmul_eq_mul]
  norm_num

end Papers.arxiv_2310_19979
