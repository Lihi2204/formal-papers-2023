module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979,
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

@[expose] public section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.PDCode

/-- Canonical base half-edge of `wheelDiagram n` (`1 ≤ n`), at crossing `0`, slot `0`
(the bottom of the middle strand `1`). -/
def wheelBaseGen {n : ℕ} (hn : 1 ≤ n) : FoxGen (wheelDiagram n).toPDCode :=
  .inl (crossingSlotEquiv _ (⟨0, by rw [length_wheelBraidWord]; omega⟩, 0))

theorem wheelBaseGen_def {n : ℕ} (hn : 1 ≤ n) :
    wheelBaseGen hn =
      .inl (crossingSlotEquiv _ (⟨0, by rw [length_wheelBraidWord]; omega⟩, 0)) := rfl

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

end Papers.arxiv_2310_19979
