module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Zaborniak, Ulrike Stege, "Discrete
   quadratic model QUBO solution landscapes", arXiv:2305.00568,
   https://arxiv.org/abs/2305.00568. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00568.Encodings
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Domain-Wall QUBO-Encoded DQM Solution Landscapes

This module formalizes Section 3.2 of *Discrete quadratic model QUBO solution landscapes*
by Tristan Zaborniak and Ulrike Stege (`arXiv:2305.00568`):

- **Lemma 2** (`\label{lemma_2}`, `main.tex:450-452`): single-bit flips change the domain-wall
  penalty by `-Δp ∈ {-1, 0, +1}` (Eq. 27), and `p(x_a) - p(x_b) = 0` is achievable for all
  `k ≥ 1, l ≥ 2` (plus verification of the length-7 register `1 0 1 0 0 0 1` of Eq. 26).
- **Five-class classification** (`main.tex:506-518`): every invalid domain-wall register belongs
  to one of the five classes `A = {-1, 0, 1}`, `B = {0, 1}`, `C = {-1, 0}`, `D = {0}`, `E = {1}`;
  classes `{-1}` and `{-1, 1}` are impossible, and all five classes are inhabited.
- **Theorem 3** (`\label{theorem_dw_no_invalid_local_minima}`, `main.tex:483-485`): while invalid
  solutions with a class-`A`/`B`/`E` register (and hence all DQMs with `l ≤ 4`) admit a finite
  upper threshold `γ'_{DW}` (Eq. 29), in general no such `γ'_{DW}` exists — witnessed for
  `k = 1, l = 5` by a class-`D` invalid solution (`0 0 1 1`) that is a strict local minimum for
  every `γ ∈ ℝ`, and generalized to every `k ≥ 1, l ≥ 5`.
- **Theorem 4** (`\label{theorem 6}`, `main.tex:550-552`):
  - *Part 1 counterexample & sharp repair*: for `l = 2` and `l = 3`, Part 1 fails because valid
    solutions (such as `(1, 0)` at `k = 1, l = 3`) can have zero invalid 1-local neighbors; we
    prove the counterexamples (`theorem_4_part1_counterexample_l3`, `_l2`), the exact
    necessary-and-sufficient characterization (`theorem_4_part1_iff`), and unconditional existence
    of `γ''_{DW}` for all `k ≥ 1, l ≥ 4` (`theorem_4_part1_of_four_le`, Eq. 30).
  - *Part 2*: unconditionally for all `k ≥ 1, l ≥ 2`, no `γ'''_{DW}` makes all valid solutions
    local minima (`theorem_4_part2_no_all_valid_local_minima`, plus the weak-local-minimum
    version for non-constant DQMs matching `main.tex:580`).
-/

public section

namespace Papers.arxiv_2305_00568

open Finset Function
open scoped BigOperators

/-! ### Single-bit-flip domain-wall penalty difference (Lemma 2, Eq. 27) -/

/-- Left neighbor bit `b_{i, α - 1}` of position `α` in register `i` (`true` at `α = 0`). -/
def dwLeftBit {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin (l - 1)) : Bool :=
  dwRegPrevBit x i α

/-- Right neighbor bit `b_{i, α + 1}` of position `α` in register `i` (`false` at `α = l - 2`). -/
def dwRightBit {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin (l - 1)) : Bool :=
  if h : α.val + 1 < l - 1 then x (i, ⟨α.val + 1, h⟩) else false

theorem dwLeftBit_of_zero {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin (l - 1)}
    (h : α.val = 0) : dwLeftBit x i α = true :=
  dwRegPrevBit_of_zero x i h

theorem dwLeftBit_of_pos {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin (l - 1)}
    (h : 0 < α.val) : dwLeftBit x i α = x (i, ⟨α.val - 1, by omega⟩) :=
  dwRegPrevBit_of_pos x i h

theorem dwRightBit_of_lt {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin (l - 1)}
    (h : α.val + 1 < l - 1) : dwRightBit x i α = x (i, ⟨α.val + 1, h⟩) := by
  simp [dwRightBit, h]

theorem dwRightBit_of_last {k l : ℕ} (x : DWVec k l) (i : Fin k) {α : Fin (l - 1)}
    (h : ¬(α.val + 1 < l - 1)) : dwRightBit x i α = false := by
  simp [dwRightBit, h]

/-- Register penalty as a real-valued sum of `01`-transition indicators. -/
theorem dwRegPenalty_eq_sum_ind {k l : ℕ} (x : DWVec k l) (i : Fin k) :
    dwRegPenalty x i =
      ∑ α : Fin (l - 1),
        (if dwRegPrevBit x i α = false ∧ x (i, α) = true then (1 : ℝ) else 0) := by
  rw [dwRegPenalty_eq_nat, dwRegPenaltyNat_eq_card, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs <;> simp

private theorem dwRegPenalty_update_ne {k l : ℕ} (x : DWVec k l) {i i' : Fin k}
    (α' : Fin (l - 1)) (v : Bool) (hii' : i ≠ i') :
    dwRegPenalty (update x (i', α') v) i = dwRegPenalty x i := by
  rw [dwRegPenalty_eq_sum_ind, dwRegPenalty_eq_sum_ind]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h1 : update x (i', α') v (i, β) = x (i, β) :=
    update_of_ne (fun h ↦ hii' (congrArg Prod.fst h)) _ _
  have h2 : dwRegPrevBit (update x (i', α') v) i β = dwRegPrevBit x i β := by
    by_cases h0 : 0 < β.val
    · rw [dwRegPrevBit_of_pos _ _ h0, dwRegPrevBit_of_pos _ _ h0]
      exact update_of_ne (fun h ↦ hii' (congrArg Prod.fst h)) _ _
    · rw [dwRegPrevBit_of_zero _ _ (by omega), dwRegPrevBit_of_zero _ _ (by omega)]
  rw [h1, h2]

/-- Exact single-bit-flip penalty difference formula for domain-wall encoding:
`p(x) - p(update x (i, α) v) = (bitVal (x (i, α)) - bitVal v) * (1 - L - R)`. -/
theorem dwPenalty_sub_update {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin (l - 1)) (v : Bool) :
    dwPenalty x - dwPenalty (update x (i, α) v) =
      (bitVal (x (i, α)) - bitVal v) *
        (1 - bitVal (dwLeftBit x i α) - bitVal (dwRightBit x i α)) := by
  rw [dwPenalty_eq_sum_reg, dwPenalty_eq_sum_reg,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ dwRegPenalty (update x (i, α) v) j) (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, dwRegPenalty (update x (i, α) v) j =
        ∑ j ∈ Finset.univ.erase i, dwRegPenalty x j :=
    Finset.sum_congr rfl fun j hj ↦ dwRegPenalty_update_ne x α v (Finset.ne_of_mem_erase hj)
  rw [hrest]
  have hcancel :
      (dwRegPenalty x i + ∑ j ∈ Finset.univ.erase i, dwRegPenalty x j) -
        (dwRegPenalty (update x (i, α) v) i + ∑ j ∈ Finset.univ.erase i, dwRegPenalty x j) =
      dwRegPenalty x i - dwRegPenalty (update x (i, α) v) i := by ring
  rw [hcancel, dwRegPenalty_eq_sum_ind, dwRegPenalty_eq_sum_ind, ← Finset.sum_sub_distrib]
  let term : Fin (l - 1) → ℝ := fun β ↦
    (if dwRegPrevBit x i β = false ∧ x (i, β) = true then (1 : ℝ) else 0) -
    (if dwRegPrevBit (update x (i, α) v) i β = false ∧ update x (i, α) v (i, β) = true
      then (1 : ℝ) else 0)
  change ∑ β : Fin (l - 1), term β = _
  have hprev_α : dwRegPrevBit (update x (i, α) v) i α = dwLeftBit x i α := by
    by_cases h0 : 0 < α.val
    · rw [dwRegPrevBit_of_pos _ _ h0, dwLeftBit_of_pos _ _ h0]
      exact update_of_ne (fun h ↦ by
        have hv : α.val - 1 = α.val := congrArg (fun p : Fin k × Fin (l - 1) ↦ p.2.val) h
        omega) _ _
    · rw [dwRegPrevBit_of_zero _ _ (by omega), dwLeftBit_of_zero _ _ (by omega)]
  have hterm_α : term α = (bitVal (x (i, α)) - bitVal v) * (1 - bitVal (dwLeftBit x i α)) := by
    dsimp only [term]
    rw [hprev_α, update_self]
    change (if dwLeftBit x i α = false ∧ x (i, α) = true then (1 : ℝ) else 0) -
      (if dwLeftBit x i α = false ∧ v = true then 1 else 0) = _
    cases dwLeftBit x i α <;> cases x (i, α) <;> cases v <;> norm_num
  have hterm_other : ∀ β : Fin (l - 1), β ≠ α → β.val ≠ α.val + 1 → term β = 0 := by
    intro β hβα hβsucc
    dsimp only [term]
    have hcur : update x (i, α) v (i, β) = x (i, β) :=
      update_of_ne (fun h ↦ hβα (congrArg Prod.snd h)) _ _
    have hprv : dwRegPrevBit (update x (i, α) v) i β = dwRegPrevBit x i β := by
      by_cases h0 : 0 < β.val
      · rw [dwRegPrevBit_of_pos _ _ h0, dwRegPrevBit_of_pos _ _ h0]
        refine update_of_ne (fun h ↦ ?_) _ _
        have hv : β.val - 1 = α.val := congrArg (fun p : Fin k × Fin (l - 1) ↦ p.2.val) h
        omega
      · rw [dwRegPrevBit_of_zero _ _ (by omega), dwRegPrevBit_of_zero _ _ (by omega)]
    rw [hcur, hprv, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
  by_cases hR : α.val + 1 < l - 1
  · let α1 : Fin (l - 1) := ⟨α.val + 1, hR⟩
    have hα1_mem : α1 ∈ Finset.univ.erase α :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [α1]; omega), Finset.mem_univ _⟩
    have hsum_erase : ∑ β ∈ Finset.univ.erase α, term β = term α1 := by
      rw [Finset.sum_eq_single α1]
      · intro β hβ hβα1
        exact hterm_other β (Finset.ne_of_mem_erase hβ) (fun hv ↦ hβα1 (Fin.ext hv))
      · intro h; exact absurd hα1_mem h
    have hterm_α1 : term α1 = (bitVal v - bitVal (x (i, α))) * bitVal (dwRightBit x i α) := by
      dsimp only [term]
      have hpos : 0 < α1.val := by dsimp [α1]; omega
      have hcur1 : x (i, α1) = dwRightBit x i α := (dwRightBit_of_lt x i hR).symm
      have hcur2 : update x (i, α) v (i, α1) = dwRightBit x i α := by
        rw [update_of_ne (fun h ↦ by
          have hv : α1.val = α.val := congrArg (fun p : Fin k × Fin (l - 1) ↦ p.2.val) h
          dsimp [α1] at hv; omega)]
        exact hcur1
      have hidx : (⟨α1.val - 1, by omega⟩ : Fin (l - 1)) = α := Fin.ext (by dsimp [α1])
      have hprv1 : dwRegPrevBit x i α1 = x (i, α) := by
        rw [dwRegPrevBit_of_pos _ _ hpos, hidx]
      have hprv2 : dwRegPrevBit (update x (i, α) v) i α1 = v := by
        rw [dwRegPrevBit_of_pos _ _ hpos, hidx, update_self]
      rw [hcur1, hcur2, hprv1, hprv2]
      cases x (i, α) <;> cases v <;> cases dwRightBit x i α <;> norm_num
    rw [hsum_erase, hterm_α, hterm_α1]
    ring
  · have hsum_erase : ∑ β ∈ Finset.univ.erase α, term β = 0 :=
      Finset.sum_eq_zero fun β hβ ↦
        hterm_other β (Finset.ne_of_mem_erase hβ) (by have := β.isLt; omega)
    rw [hsum_erase, add_zero, hterm_α, dwRightBit_of_last x i hR, bitVal_false]
    ring

theorem dwPenalty_sub_update_false {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin (l - 1))
    (h : x (i, α) = false) :
    dwPenalty x - dwPenalty (update x (i, α) true) =
      bitVal (dwLeftBit x i α) + bitVal (dwRightBit x i α) - 1 := by
  rw [dwPenalty_sub_update, h, bitVal_false, bitVal_true]
  ring

theorem dwPenalty_sub_update_true {k l : ℕ} (x : DWVec k l) (i : Fin k) (α : Fin (l - 1))
    (h : x (i, α) = true) :
    dwPenalty x - dwPenalty (update x (i, α) false) =
      1 - bitVal (dwLeftBit x i α) - bitVal (dwRightBit x i α) := by
  rw [dwPenalty_sub_update, h, bitVal_true, bitVal_false]
  ring

/-- **Eq. (27)** (`main.tex:477`): for any 1-local neighboring domain-wall vectors `x_a` and `x_b`,
`p(x_a) - p(x_b) ∈ {-1, 0, +1}`. -/
theorem dwPenalty_sub_mem {k l : ℕ} {x_a x_b : DWVec k l} (hdist : hammingDist x_a x_b = 1) :
    dwPenalty x_a - dwPenalty x_b = -1 ∨
      dwPenalty x_a - dwPenalty x_b = 0 ∨
      dwPenalty x_a - dwPenalty x_b = 1 := by
  obtain ⟨⟨i, α⟩, hne, _⟩ := hammingDist_eq_one_iff.mp hdist
  have hxb : update x_a (i, α) (!x_a (i, α)) = x_b :=
    update_not_eq_of_hammingDist_le_one (le_of_eq hdist) hne
  rw [← hxb, dwPenalty_sub_update]
  cases x_a (i, α) <;> cases dwLeftBit x_a i α <;> cases dwRightBit x_a i α <;>
    simp only [Bool.not_false, Bool.not_true, bitVal_false, bitVal_true] <;> norm_num

/-- **Lemma 2** (`\label{lemma_2}`, `main.tex:450-452`): for any domain-wall QUBO-encoded DQM
(`k ≥ 1, l ≥ 2`), there exist 1-local neighboring solutions `x_a, x_b` with
`p(x_a) - p(x_b) = 0`. -/
theorem lemma_2_dwPenalty_diff_zero_exists {k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) :
    ∃ x_a x_b : DWVec k l, hammingDist x_a x_b = 1 ∧ dwPenalty x_a - dwPenalty x_b = 0 := by
  let x_a : DWVec k l := fun _ ↦ false
  let i0 : Fin k := ⟨0, hk⟩
  let α0 : Fin (l - 1) := ⟨0, by omega⟩
  refine ⟨x_a, update x_a (i0, α0) true, hammingDist_update_of_ne (by simp [x_a]), ?_⟩
  rw [dwPenalty_sub_update_false x_a i0 α0 rfl, dwLeftBit_of_zero _ _ rfl]
  have hR : dwRightBit x_a i0 α0 = false := by
    by_cases h : α0.val + 1 < l - 1
    · rw [dwRightBit_of_lt _ _ h]
    · exact dwRightBit_of_last _ _ h
  rw [hR]
  norm_num

/-- Verification of the length-7 register `1 0 1 0 0 0 1` in the proof of Lemma 2 (Eq. 26,
`main.tex:471-474`), exhibiting `-Δp = +1` (bit 1), `-Δp = 0` (bit 3), and `-Δp = -1` (bit 4). -/
theorem lemma_2_example_length7 :
    let x : DWVec 1 8 := fun p ↦ decide (p.2.val = 0 ∨ p.2.val = 2 ∨ p.2.val = 6)
    dwPenalty x - dwPenalty (update x (0, ⟨1, by omega⟩) true) = 1 ∧
      dwPenalty x - dwPenalty (update x (0, ⟨3, by omega⟩) true) = 0 ∧
      dwPenalty x - dwPenalty (update x (0, ⟨4, by omega⟩) true) = -1 := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · rw [dwPenalty_sub_update_false x 0 ⟨1, by omega⟩ (by decide),
      dwLeftBit_of_pos _ _ (by simp), dwRightBit_of_lt _ _ (by simp)]
    norm_num [x]
  · rw [dwPenalty_sub_update_false x 0 ⟨3, by omega⟩ (by decide),
      dwLeftBit_of_pos _ _ (by simp), dwRightBit_of_lt _ _ (by simp)]
    norm_num [x]
  · rw [dwPenalty_sub_update_false x 0 ⟨4, by omega⟩ (by decide),
      dwLeftBit_of_pos _ _ (by simp), dwRightBit_of_lt _ _ (by simp)]
    norm_num [x]

/-! ### Five-class classification of invalid domain-wall registers (`main.tex:506-518`) -/

/-- Set of penalty changes `-Δp = p(x) - p(x')` achievable by flipping a single bit in register
`i` of a domain-wall vector `x`. -/
def dwRegDeltaSet {k l : ℕ} (x : DWVec k l) (i : Fin k) : Set ℝ :=
  {d : ℝ | ∃ α : Fin (l - 1), d = dwPenalty x - dwPenalty (update x (i, α) (!x (i, α)))}

/-- Every achievable single-bit flip in register `i` lies in `{-1, 0, 1}`. -/
theorem dwRegDeltaSet_subset {k l : ℕ} (x : DWVec k l) (i : Fin k) :
    dwRegDeltaSet x i ⊆ ({-1, 0, 1} : Set ℝ) := by
  rintro d ⟨α, rfl⟩
  have h := dwPenalty_sub_mem (x_a := x) (x_b := update x (i, α) (!x (i, α)))
    (hammingDist_update_of_ne (by simp))
  simpa using h

/-- Structural impossibility of classes `{-1}` and `{-1, 1}` (`main.tex:518`): if a register admits
a bit-flip with `-Δp = -1` (adding a domain wall), then it also admits a bit-flip with `-Δp = 0`. -/
theorem dwReg_zero_mem_of_neg_one_mem {k l : ℕ} {x : DWVec k l} {i : Fin k}
    (hneg : (-1 : ℝ) ∈ dwRegDeltaSet x i) :
    (0 : ℝ) ∈ dwRegDeltaSet x i := by
  rcases hneg with ⟨α, hα⟩
  cases hxa : x (i, α)
  · simp only [hxa, Bool.not_false] at hα
    rw [dwPenalty_sub_update_false x i α hxa] at hα
    have hL : dwLeftBit x i α = false := by
      cases h : dwLeftBit x i α
      · rfl
      · rw [h, bitVal_true] at hα
        have := bitVal_nonneg (dwRightBit x i α)
        linarith
    have hαpos : 0 < α.val := by
      by_contra h0
      rw [dwLeftBit_of_zero _ _ (by omega)] at hL
      exact Bool.false_ne_true hL.symm
    have hprev_false : x (i, ⟨α.val - 1, by omega⟩) = false := by
      rwa [dwLeftBit_of_pos _ _ hαpos] at hL
    let S : Finset (Fin (l - 1)) :=
      Finset.univ.filter fun β ↦ β ≤ α ∧ ∀ γ : Fin (l - 1), β ≤ γ → γ ≤ α → x (i, γ) = false
    have hα_prev_mem : (⟨α.val - 1, by omega⟩ : Fin (l - 1)) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le _ _, fun γ h1 h2 ↦ ?_⟩
      by_cases hγ : γ = α
      · subst hγ; exact hxa
      · have heq : γ = ⟨α.val - 1, by omega⟩ := Fin.ext (by
          have hne : γ.val ≠ α.val := fun h ↦ hγ (Fin.ext h)
          have h1' : α.val - 1 ≤ γ.val := h1
          have h2' : γ.val ≤ α.val := h2
          dsimp only
          omega)
        rw [heq]
        exact hprev_false
    let β : Fin (l - 1) := S.min' ⟨⟨α.val - 1, by omega⟩, hα_prev_mem⟩
    have hβ_mem : β ∈ S := Finset.min'_mem S _
    have hβ_le_prev : β ≤ ⟨α.val - 1, by omega⟩ := Finset.min'_le S _ hα_prev_mem
    have hβ_prop := (Finset.mem_filter.mp hβ_mem).2
    have hβ_false : x (i, β) = false := hβ_prop.2 β le_rfl hβ_prop.1
    have hβ_succ_lt : β.val + 1 < l - 1 := by
      have : β.val ≤ α.val - 1 := hβ_le_prev
      omega
    have hβR : dwRightBit x i β = false := by
      rw [dwRightBit_of_lt _ _ hβ_succ_lt]
      refine hβ_prop.2 ⟨β.val + 1, hβ_succ_lt⟩ (Nat.le_succ _) ?_
      change β.val + 1 ≤ α.val
      have : β.val ≤ α.val - 1 := hβ_le_prev
      omega
    have hβL : dwLeftBit x i β = true := by
      by_cases h0 : 0 < β.val
      · rw [dwLeftBit_of_pos _ _ h0]
        cases hprev : x (i, ⟨β.val - 1, by omega⟩)
        · exfalso
          have hmem : (⟨β.val - 1, by omega⟩ : Fin (l - 1)) ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun γ h1 h2 ↦ ?_⟩
            · change β.val - 1 ≤ α.val; have := hβ_prop.1; omega
            · by_cases hγ : γ = ⟨β.val - 1, by omega⟩
              · rw [hγ]; exact hprev
              · refine hβ_prop.2 γ ?_ h2
                have hne : γ.val ≠ β.val - 1 := fun h ↦ hγ (Fin.ext h)
                have h1' : β.val - 1 ≤ γ.val := h1
                change β.val ≤ γ.val
                omega
          have hmin : β ≤ ⟨β.val - 1, by omega⟩ := Finset.min'_le S _ hmem
          have hmin' : β.val ≤ β.val - 1 := hmin
          omega
        · rfl
      · exact dwLeftBit_of_zero _ _ (by omega)
    refine ⟨β, ?_⟩
    simp only [hβ_false, Bool.not_false]
    rw [dwPenalty_sub_update_false x i β hβ_false, hβL, hβR]
    norm_num
  · simp only [hxa, Bool.not_true] at hα
    rw [dwPenalty_sub_update_true x i α hxa] at hα
    have hR : dwRightBit x i α = true := by
      cases h : dwRightBit x i α
      · rw [h, bitVal_false] at hα
        have := bitVal_le_one (dwLeftBit x i α)
        linarith
      · rfl
    have hαR : α.val + 1 < l - 1 := by
      by_contra hge
      rw [dwRightBit_of_last _ _ hge] at hR
      exact Bool.false_ne_true hR
    have hnext_true : x (i, ⟨α.val + 1, hαR⟩) = true := by
      rwa [dwRightBit_of_lt _ _ hαR] at hR
    let S : Finset (Fin (l - 1)) :=
      Finset.univ.filter fun β ↦ α ≤ β ∧ ∀ γ : Fin (l - 1), α ≤ γ → γ ≤ β → x (i, γ) = true
    have hα_next_mem : (⟨α.val + 1, hαR⟩ : Fin (l - 1)) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_succ _, fun γ h1 h2 ↦ ?_⟩
      by_cases hγ : γ = α
      · subst hγ; exact hxa
      · have heq : γ = ⟨α.val + 1, hαR⟩ := Fin.ext (by
          have hne : γ.val ≠ α.val := fun h ↦ hγ (Fin.ext h)
          have h1' : α.val ≤ γ.val := h1
          have h2' : γ.val ≤ α.val + 1 := h2
          dsimp only
          omega)
        rw [heq]
        exact hnext_true
    let β : Fin (l - 1) := S.max' ⟨⟨α.val + 1, hαR⟩, hα_next_mem⟩
    have hβ_mem : β ∈ S := Finset.max'_mem S _
    have hnext_le_β : (⟨α.val + 1, hαR⟩ : Fin (l - 1)) ≤ β := Finset.le_max' S _ hα_next_mem
    have hβ_prop := (Finset.mem_filter.mp hβ_mem).2
    have hβ_true : x (i, β) = true := hβ_prop.2 β hβ_prop.1 le_rfl
    have hβ_pos : 0 < β.val := by
      have : α.val + 1 ≤ β.val := hnext_le_β
      omega
    have hβL : dwLeftBit x i β = true := by
      rw [dwLeftBit_of_pos _ _ hβ_pos]
      refine hβ_prop.2 ⟨β.val - 1, by omega⟩ ?_ (Nat.sub_le _ _)
      change α.val ≤ β.val - 1
      have : α.val + 1 ≤ β.val := hnext_le_β
      omega
    have hβR : dwRightBit x i β = false := by
      by_cases hlt : β.val + 1 < l - 1
      · rw [dwRightBit_of_lt _ _ hlt]
        cases hnext : x (i, ⟨β.val + 1, hlt⟩)
        · rfl
        · exfalso
          have hmem : (⟨β.val + 1, hlt⟩ : Fin (l - 1)) ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun γ h1 h2 ↦ ?_⟩
            · change α.val ≤ β.val + 1; have := hβ_prop.1; omega
            · by_cases hγ : γ = ⟨β.val + 1, hlt⟩
              · rw [hγ]; exact hnext
              · refine hβ_prop.2 γ h1 ?_
                have hne : γ.val ≠ β.val + 1 := fun h ↦ hγ (Fin.ext h)
                have h2' : γ.val ≤ β.val + 1 := h2
                change γ.val ≤ β.val
                omega
          have hmax : (⟨β.val + 1, hlt⟩ : Fin (l - 1)) ≤ β := Finset.le_max' S _ hmem
          have hmax' : β.val + 1 ≤ β.val := hmax
          omega
      · exact dwRightBit_of_last _ _ hlt
    refine ⟨β, ?_⟩
    simp only [hβ_true, Bool.not_true]
    rw [dwPenalty_sub_update_true x i β hβ_true, hβL, hβR]
    norm_num

/-- **Five-class classification** (`main.tex:506-518`): for every invalid register `i`
(`dwRegPenaltyNat x i ≠ 0`), its achievable `-Δp` set is one of the 5 classes `A, B, C, D, E`. -/
theorem dwReg_five_classes {k l : ℕ} {x : DWVec k l} {i : Fin k}
    (hinv : dwRegPenaltyNat x i ≠ 0) :
    dwRegDeltaSet x i = {-1, 0, 1} ∨
      dwRegDeltaSet x i = {0, 1} ∨
      dwRegDeltaSet x i = {-1, 0} ∨
      dwRegDeltaSet x i = {0} ∨
      dwRegDeltaSet x i = {1} := by
  have hne : (dwRegDeltaSet x i).Nonempty := by
    have hpos : 0 < dwRegPenaltyNat x i := Nat.pos_of_ne_zero hinv
    rw [dwRegPenaltyNat_eq_card, Finset.card_pos] at hpos
    obtain ⟨α, _⟩ := hpos
    exact ⟨dwPenalty x - dwPenalty (update x (i, α) (!x (i, α))), α, rfl⟩
  have hsub := dwRegDeltaSet_subset x i
  by_cases hm1 : (-1 : ℝ) ∈ dwRegDeltaSet x i
  · have h0 : (0 : ℝ) ∈ dwRegDeltaSet x i := dwReg_zero_mem_of_neg_one_mem hm1
    by_cases hp1 : (1 : ℝ) ∈ dwRegDeltaSet x i
    · left
      ext d; constructor
      · exact fun hd ↦ hsub hd
      · rintro (rfl | rfl | rfl) <;> assumption
    · right; right; left
      ext d; constructor
      · intro hd
        rcases hsub hd with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hd hp1
      · rintro (rfl | rfl) <;> assumption
  · by_cases h0 : (0 : ℝ) ∈ dwRegDeltaSet x i
    · by_cases hp1 : (1 : ℝ) ∈ dwRegDeltaSet x i
      · right; left
        ext d; constructor
        · intro hd
          rcases hsub hd with rfl | rfl | rfl
          · exact absurd hd hm1
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> assumption
      · right; right; right; left
        ext d; constructor
        · intro hd
          rcases hsub hd with rfl | rfl | rfl
          · exact absurd hd hm1
          · exact rfl
          · exact absurd hd hp1
        · rintro rfl; exact h0
    · right; right; right; right
      have hp1 : (1 : ℝ) ∈ dwRegDeltaSet x i := by
        rcases hne with ⟨d, hd⟩
        rcases hsub hd with rfl | rfl | rfl
        · exact absurd hd hm1
        · exact absurd hd h0
        · exact hd
      ext d; constructor
      · intro hd
        rcases hsub hd with rfl | rfl | rfl
        · exact absurd hd hm1
        · exact absurd hd h0
        · exact rfl
      · rintro rfl; exact hp1

/-! ### Theorem 3: No universal `γ'_{DW}` for domain-wall invalid local minima -/

/-- Positive sub-result (`main.tex:520-536`, Eq. 29): for any DQM `M`, there exists `γ'` such that
for all `γ > γ'`, every invalid domain-wall solution admitting a penalty-decreasing 1-local
neighbor (i.e., containing a class `A`, `B`, or `E` register) has a strictly lower-energy
neighbor. -/
theorem dw_classABE_no_local_min {k l : ℕ} (M : DQM k l) :
    ∃ γ' : ℝ, ∀ γ : ℝ, γ' < γ → ∀ x_a : DWVec k l,
      (∃ x_b : DWVec k l, hammingDist x_a x_b = 1 ∧ dwPenalty x_a - dwPenalty x_b = 1) →
      ∃ x_b : DWVec k l, hammingDist x_a x_b = 1 ∧ dwEnergy M γ x_b < dwEnergy M γ x_a := by
  classical
  let S_abe : Finset (DWVec k l) :=
    Finset.univ.filter fun x_a ↦
      ∃ x_b : DWVec k l, hammingDist x_a x_b = 1 ∧ dwPenalty x_a - dwPenalty x_b = 1
  by_cases hne : S_abe.Nonempty
  · let γ' : ℝ := S_abe.sup' hne fun x_a ↦
      Finset.univ.sup' ⟨x_a, Finset.mem_univ _⟩ fun x_b ↦ dwCost M x_b - dwCost M x_a
    refine ⟨γ', fun γ hγ x_a ⟨x_b, hdist, hdp⟩ ↦ ?_⟩
    have hmem : x_a ∈ S_abe := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x_b, hdist, hdp⟩
    have hle1 : dwCost M x_b - dwCost M x_a ≤
        Finset.univ.sup' ⟨x_a, Finset.mem_univ _⟩ (fun y ↦ dwCost M y - dwCost M x_a) :=
      Finset.le_sup' (f := fun y ↦ dwCost M y - dwCost M x_a) (Finset.mem_univ x_b)
    have hle2 :
        Finset.univ.sup' ⟨x_a, Finset.mem_univ _⟩ (fun y ↦ dwCost M y - dwCost M x_a) ≤ γ' :=
      Finset.le_sup'
        (f := fun z ↦ Finset.univ.sup' ⟨z, Finset.mem_univ _⟩ (fun y ↦ dwCost M y - dwCost M z))
        hmem
    refine ⟨x_b, hdist, ?_⟩
    rw [dwEnergy_eq, dwEnergy_eq]
    have hlt : dwCost M x_b - dwCost M x_a < γ := lt_of_le_of_lt (hle1.trans hle2) hγ
    have hmul : γ * dwPenalty x_a - γ * dwPenalty x_b = γ := by
      calc
        γ * dwPenalty x_a - γ * dwPenalty x_b = γ * (dwPenalty x_a - dwPenalty x_b) := by ring
        _ = γ * 1 := by rw [hdp]
        _ = γ := mul_one γ
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun _ _ x_a h ↦ ?_⟩
    exfalso
    have hmem : x_a ∈ S_abe := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hne] at hmem
    exact Finset.notMem_empty _ hmem

/-- Sharpness boundary `l ≤ 4`: every invalid domain-wall solution with `l ≤ 4` has a
penalty-decreasing neighbor (only classes `E` at `l = 3` and `B` at `l = 4` occur), so `γ'_{DW}`
exists whenever `l ≤ 4`. -/
theorem dw_exists_gammaPrime_of_le_four {k l : ℕ} (M : DQM k l) (hl : l ≤ 4) :
    ∃ γ' : ℝ, ∀ γ : ℝ, γ' < γ → ∀ x_a : DWVec k l, ¬IsDWValid x_a →
      ∃ x_b : DWVec k l, hammingDist x_a x_b = 1 ∧ dwEnergy M γ x_b < dwEnergy M γ x_a := by
  obtain ⟨γ', hγ'⟩ := dw_classABE_no_local_min M
  refine ⟨γ', fun γ hγ x_a hinv ↦ hγ' γ hγ x_a ?_⟩
  have hpos : 0 < dwPenalty x_a := dwPenalty_pos_iff.mpr hinv
  rw [dwPenalty_eq_nat, Nat.cast_pos] at hpos
  have hex_reg : ∃ i : Fin k, 0 < dwRegPenaltyNat x_a i := by
    by_contra hall
    push Not at hall
    have h0 : dwPenaltyNat x_a = 0 := by
      have : dwPenalty x_a = 0 := by
        rw [dwPenalty_eq_sum_reg]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [dwRegPenalty_eq_nat, Nat.eq_zero_of_le_zero (hall i), Nat.cast_zero]
      rw [dwPenalty_eq_nat, Nat.cast_eq_zero] at this
      exact this
    omega
  obtain ⟨i, hi⟩ := hex_reg
  rw [dwRegPenaltyNat_eq_card, Finset.card_pos] at hi
  obtain ⟨α, hα⟩ := hi
  have hα_prop := (Finset.mem_filter.mp hα).2
  have hα_pos : 0 < α.val := by
    by_contra h0
    rw [dwRegPrevBit_of_zero _ _ (by omega)] at hα_prop
    exact Bool.false_ne_true hα_prop.1.symm
  have hα_prev_false : x_a (i, ⟨α.val - 1, by omega⟩) = false := by
    have h1 := hα_prop.1
    rwa [dwRegPrevBit_of_pos _ _ hα_pos] at h1
  by_cases h1 : α.val = 1
  · let β : Fin (l - 1) := ⟨0, by omega⟩
    have hβ_false : x_a (i, β) = false := by
      have heq : (⟨α.val - 1, by omega⟩ : Fin (l - 1)) = β := Fin.ext (by dsimp [β]; omega)
      rwa [heq] at hα_prev_false
    refine ⟨update x_a (i, β) true, hammingDist_update_of_ne (by simp [hβ_false]), ?_⟩
    rw [dwPenalty_sub_update_false x_a i β hβ_false, dwLeftBit_of_zero _ _ rfl]
    have hlt : β.val + 1 < l - 1 := by dsimp [β]; omega
    rw [dwRightBit_of_lt _ _ hlt]
    have heq : (⟨β.val + 1, hlt⟩ : Fin (l - 1)) = α := Fin.ext (by dsimp [β]; omega)
    rw [heq, hα_prop.2]
    norm_num
  · have h2 : α.val = 2 ∧ l - 1 = 3 := by omega
    refine ⟨update x_a (i, α) false, hammingDist_update_of_ne (by simp [hα_prop.2]), ?_⟩
    rw [dwPenalty_sub_update_true x_a i α hα_prop.2]
    have hL : dwLeftBit x_a i α = false := hα_prop.1
    have hR : dwRightBit x_a i α = false := dwRightBit_of_last _ _ (by omega)
    rw [hL, hR]
    norm_num

/-- Explicit `k = 1, l = 5` (register length `l - 1 = 4`) standard diagonal DQM witnessing
Theorem 3 (`main.tex:538`): `c(b) = (b_0 - b_1)^2 + (b_2 - b_3)^2`. -/
def dwClassDCounterexample : DQM 1 5 :=
  DQM.ofDiagonal fun _ α ↦ if α.val = 1 ∨ α.val = 3 then 1 else 0

theorem dwClassDCounterexample_isStandard : dwClassDCounterexample.IsStandard :=
  DQM.ofDiagonal_isStandard _

/-- The class-`D` invalid register `0 0 1 1` for `k = 1, l = 5` (`main.tex:538`). -/
def dwClassDVec : DWVec 1 5 :=
  fun p ↦ decide (2 ≤ p.2.val)

/-- `dwClassDVec` (`0 0 1 1`) is invalid, belongs to class `D` (`-Δp = 0` for all 1-local
neighbors), and is a strict local minimum of `dwClassDCounterexample` for **every** `γ : ℝ`. -/
theorem dwClassDVec_local_min_forall_gamma (γ : ℝ) :
    ¬IsDWValid dwClassDVec ∧
      dwRegDeltaSet dwClassDVec 0 = {0} ∧
      IsHammingLocalMin (dwEnergy dwClassDCounterexample γ) dwClassDVec := by
  have hinv : ¬IsDWValid dwClassDVec := by
    rw [isDWValid_iff]
    push Not
    exact ⟨0, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by decide, by decide⟩
  have hdelta : ∀ α : Fin 4,
      dwPenalty dwClassDVec - dwPenalty (update dwClassDVec (0, α) (!dwClassDVec (0, α))) = 0 := by
    intro α
    fin_cases α <;> dsimp only
    · have h0 : dwClassDVec (0, ⟨0, by omega⟩) = false := by decide
      rw [h0, Bool.not_false, dwPenalty_sub_update_false dwClassDVec 0 ⟨0, by omega⟩ h0,
        dwLeftBit_of_zero _ _ rfl, dwRightBit_of_lt _ _ (by simp)]
      norm_num [dwClassDVec]
    · have h1 : dwClassDVec (0, ⟨1, by omega⟩) = false := by decide
      rw [h1, Bool.not_false, dwPenalty_sub_update_false dwClassDVec 0 ⟨1, by omega⟩ h1,
        dwLeftBit_of_pos _ _ (by simp), dwRightBit_of_lt _ _ (by simp)]
      norm_num [dwClassDVec]
    · have h2 : dwClassDVec (0, ⟨2, by omega⟩) = true := by decide
      rw [h2, Bool.not_true, dwPenalty_sub_update_true dwClassDVec 0 ⟨2, by omega⟩ h2,
        dwLeftBit_of_pos _ _ (by simp), dwRightBit_of_lt _ _ (by simp)]
      norm_num [dwClassDVec]
    · have h3 : dwClassDVec (0, ⟨3, by omega⟩) = true := by decide
      rw [h3, Bool.not_true, dwPenalty_sub_update_true dwClassDVec 0 ⟨3, by omega⟩ h3,
        dwLeftBit_of_pos _ _ (by simp), dwRightBit_of_last _ _ (by simp)]
      norm_num [dwClassDVec]
  have hset : dwRegDeltaSet dwClassDVec 0 = {0} := by
    ext d
    simp only [dwRegDeltaSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨α, rfl⟩; exact hdelta α
    · rintro rfl; exact ⟨⟨0, by omega⟩, (hdelta ⟨0, by omega⟩).symm⟩
  have hcost_formula : ∀ x : DWVec 1 5,
      dwCost dwClassDCounterexample x =
        (dwSubvar x 0 ⟨1, by omega⟩) ^ 2 + (dwSubvar x 0 ⟨3, by omega⟩) ^ 2 := by
    intro x
    rw [dwClassDCounterexample, dwCost_ofDiagonal, Fin.sum_univ_one, Fin.sum_univ_five]
    norm_num
  have hcost0 : dwCost dwClassDCounterexample dwClassDVec = 0 := by
    rw [hcost_formula, dwSubvar_eq, dwSubvar_eq,
      dwPrevBit_of_pos _ _ (by simp), dwCurrBit_of_lt _ _ (by simp),
      dwPrevBit_of_pos _ _ (by simp), dwCurrBit_of_lt _ _ (by simp)]
    norm_num [dwClassDVec]
  refine ⟨hinv, hset, ?_⟩
  rw [isHammingLocalMin_iff_update]
  intro ⟨i, α⟩
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hpeq : dwPenalty (update dwClassDVec (0, α) (!dwClassDVec (0, α))) =
      dwPenalty dwClassDVec := by
    have := hdelta α
    linarith
  have hcost_pos : 0 < dwCost dwClassDCounterexample
      (update dwClassDVec (0, α) (!dwClassDVec (0, α))) := by
    rw [hcost_formula]
    fin_cases α <;>
      simp [dwSubvar_eq, dwPrevBit_of_pos, dwCurrBit_of_lt, dwClassDVec]
  rw [dwEnergy_eq, dwEnergy_eq, hpeq, hcost0]
  linarith

/-- **Theorem 3** (`\label{theorem_dw_no_invalid_local_minima}`, `main.tex:483-485`):
for domain-wall QUBO-encoded DQMs, there is not guaranteed to exist a `γ'_{DW}` above which every
invalid solution has a strictly lower-energy 1-local neighbor (and hence no invalid solution
occupies a local minimum). -/
theorem theorem_3_dw_no_invalid_local_minima :
    ∃ (k l : ℕ) (M : DQM k l), 1 ≤ k ∧ 2 ≤ l ∧ M.IsStandard ∧
      ¬∃ γ' : ℝ, ∀ γ : ℝ, γ' < γ → ∀ x_a : DWVec k l, ¬IsDWValid x_a →
        ∃ x_b : DWVec k l, hammingDist x_a x_b = 1 ∧ dwEnergy M γ x_b < dwEnergy M γ x_a := by
  refine ⟨1, 5, dwClassDCounterexample, by omega, by omega,
    dwClassDCounterexample_isStandard, ?_⟩
  rintro ⟨γ', hγ'⟩
  have ⟨hinv, _, hlmin⟩ := dwClassDVec_local_min_forall_gamma (γ' + 1)
  obtain ⟨x_b, hdist, hlt⟩ := hγ' (γ' + 1) (by linarith) dwClassDVec hinv
  exact not_isHammingLocalMin_of_lt hdist hlt hlmin

/-- Generalization of Theorem 3 to every `k ≥ 1` and `l ≥ 5`: for all `k ≥ 1, l ≥ 5`, there exists
a standard diagonal DQM admitting an invalid solution that is a strict local minimum for every
`γ ≥ 0` (so no `γ'_{DW}` exists). -/
theorem theorem_3_dw_no_gammaPrime_of_ge_five {k l : ℕ} (hk : 1 ≤ k) (hl : 5 ≤ l) :
    ∃ M : DQM k l, M.IsStandard ∧
      ¬∃ γ' : ℝ, ∀ γ : ℝ, γ' < γ → ∀ x_a : DWVec k l, ¬IsDWValid x_a →
        ∃ x_b : DWVec k l, hammingDist x_a x_b = 1 ∧ dwEnergy M γ x_b < dwEnergy M γ x_a := by
  let x0 : DWVec k l := fun p ↦ decide (p.2.val = 2 ∨ p.2.val = 3)
  let w : Fin k → Fin l → ℝ := fun _ α ↦
    if α.val = 1 ∨ α.val = 3 ∨ 5 ≤ α.val then 1 else 0
  let M : DQM k l := DQM.ofDiagonal w
  have hinv : ¬IsDWValid x0 := by
    rw [isDWValid_iff]
    push Not
    refine ⟨⟨0, hk⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, ?_, ?_⟩ <;> simp [x0]
  have hpen_le : ∀ (i : Fin k) (α : Fin (l - 1)),
      dwPenalty x0 ≤ dwPenalty (update x0 (i, α) (!x0 (i, α))) := by
    intro i α
    have hdiff : dwPenalty x0 - dwPenalty (update x0 (i, α) (!x0 (i, α))) ≤ 0 := by
      by_cases h0 : α.val = 0
      · have hxa : x0 (i, α) = false := by simp [x0, h0]
        simp only [hxa, Bool.not_false]
        rw [dwPenalty_sub_update_false x0 i α hxa, dwLeftBit_of_zero _ _ h0,
          dwRightBit_of_lt _ _ (by omega)]
        simp [x0, h0]
      · by_cases h1 : α.val = 1
        · have hxa : x0 (i, α) = false := by simp [x0, h1]
          simp only [hxa, Bool.not_false]
          rw [dwPenalty_sub_update_false x0 i α hxa, dwLeftBit_of_pos _ _ (by omega),
            dwRightBit_of_lt _ _ (by omega)]
          simp [x0, h1]
        · by_cases h2 : α.val = 2
          · have hxa : x0 (i, α) = true := by simp [x0, h2]
            simp only [hxa, Bool.not_true]
            rw [dwPenalty_sub_update_true x0 i α hxa, dwLeftBit_of_pos _ _ (by omega),
              dwRightBit_of_lt _ _ (by omega)]
            simp [x0, h2]
          · by_cases h3 : α.val = 3
            · have hxa : x0 (i, α) = true := by simp [x0, h3]
              simp only [hxa, Bool.not_true]
              rw [dwPenalty_sub_update_true x0 i α hxa, dwLeftBit_of_pos _ _ (by omega)]
              have hR : dwRightBit x0 i α = false := by
                by_cases hlt : α.val + 1 < l - 1
                · rw [dwRightBit_of_lt _ _ hlt]; simp [x0, h3]
                · exact dwRightBit_of_last _ _ hlt
              rw [hR]
              simp [x0, h3]
            · have hxa : x0 (i, α) = false := by simp [x0, h2, h3]
              simp only [hxa, Bool.not_false]
              rw [dwPenalty_sub_update_false x0 i α hxa]
              have hR : dwRightBit x0 i α = false := by
                by_cases hlt : α.val + 1 < l - 1
                · rw [dwRightBit_of_lt _ _ hlt]; simp [x0]; omega
                · exact dwRightBit_of_last _ _ hlt
              rw [hR, bitVal_false]
              have := bitVal_le_one (dwLeftBit x0 i α)
              linarith
    linarith
  have hcost_x0 : dwCost M x0 = 0 := by
    rw [dwCost_ofDiagonal]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    dsimp [w]
    split_ifs with hα
    · have hsub : dwSubvar x0 i α = 0 := by
        rw [dwSubvar_eq]
        rcases hα with h1 | h3 | h5
        · rw [dwPrevBit_of_pos _ _ (by omega), dwCurrBit_of_lt _ _ (by omega)]
          simp [x0, h1]
        · rw [dwPrevBit_of_pos _ _ (by omega), dwCurrBit_of_lt _ _ (by omega)]
          simp [x0, h3]
        · rw [dwPrevBit_of_pos _ _ (by omega)]
          have hP : x0 (i, ⟨α.val - 1, by omega⟩) = false := by simp [x0]; omega
          have hC : dwCurrBit x0 i α = false := by
            by_cases hlt : α.val < l - 1
            · rw [dwCurrBit_of_lt _ _ hlt]; simp [x0]; omega
            · exact dwCurrBit_of_last _ _ (by omega)
          rw [hP, hC]
          simp
      rw [hsub]; ring
    · simp
  have hcost_flip_pos : ∀ (i : Fin k) (α : Fin (l - 1)),
      0 < dwCost M (update x0 (i, α) (!x0 (i, α))) := by
    intro i α
    have hnonneg : ∀ (j : Fin k) (β : Fin l),
        0 ≤ w j β * (dwSubvar (update x0 (i, α) (!x0 (i, α))) j β) ^ 2 := by
      intro j β
      dsimp [w]
      split_ifs
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
      · simp
    have hterm_pos :
        ∃ β : Fin l, 0 < w i β * (dwSubvar (update x0 (i, α) (!x0 (i, α))) i β) ^ 2 := by
      by_cases h01 : α.val = 0 ∨ α.val = 1
      · refine ⟨⟨1, by omega⟩, ?_⟩
        have hw : w i ⟨1, by omega⟩ = 1 := by simp [w]
        rw [hw, one_mul, sq_pos_iff, dwSubvar_eq,
          dwPrevBit_of_pos _ _ (by simp), dwCurrBit_of_lt _ _ (show (1 : ℕ) < l - 1 by omega)]
        rcases h01 with h0 | h1
        · have hα0 : α = ⟨0, by omega⟩ := Fin.ext h0
          rw [hα0]
          simp [update_self, x0]
        · have hα1 : α = ⟨1, by omega⟩ := Fin.ext h1
          rw [hα1]
          simp [update_self, x0]
      · by_cases h23 : α.val = 2 ∨ α.val = 3
        · refine ⟨⟨3, by omega⟩, ?_⟩
          have hw : w i ⟨3, by omega⟩ = 1 := by simp [w]
          rw [hw, one_mul, sq_pos_iff, dwSubvar_eq,
            dwPrevBit_of_pos _ _ (by simp), dwCurrBit_of_lt _ _ (show (3 : ℕ) < l - 1 by omega)]
          rcases h23 with h2 | h3
          · have hα2 : α = ⟨2, by omega⟩ := Fin.ext h2
            rw [hα2]
            simp [update_self, x0]
          · have hα3 : α = ⟨3, by omega⟩ := Fin.ext h3
            rw [hα3]
            simp [update_self, x0]
        · have h4 : 4 ≤ α.val := by omega
          refine ⟨⟨α.val + 1, by omega⟩, ?_⟩
          have hw : w i ⟨α.val + 1, by omega⟩ = 1 := by
            simp only [w]
            exact ite_eq_left (Or.inr (Or.inr (by omega)))
          rw [hw, one_mul, sq_pos_iff, dwSubvar_eq, dwPrevBit_of_pos _ _ (by simp)]
          have hidx : (⟨(⟨α.val + 1, by omega⟩ : Fin l).val - 1, by omega⟩ : Fin (l - 1)) = α :=
            Fin.ext (by dsimp)
          rw [hidx]
          have hyα : update x0 (i, α) (!x0 (i, α)) (i, α) = true := by
            rw [update_self]; simp [x0]; omega
          have hC : dwCurrBit (update x0 (i, α) (!x0 (i, α))) i ⟨α.val + 1, by omega⟩ = false := by
            by_cases hlt : α.val + 1 < l - 1
            · rw [dwCurrBit_of_lt _ _ (show (⟨α.val + 1, by omega⟩ : Fin l).val < l - 1 from hlt)]
              have hne : (i, (⟨α.val + 1, hlt⟩ : Fin (l - 1))) ≠ (i, α) := by
                intro h
                have hv := congrArg (fun p : Fin k × Fin (l - 1) ↦ p.2.val) h
                dsimp at hv; omega
              rw [update_of_ne hne]
              simp [x0]; omega
            · exact dwCurrBit_of_last _ _ (by dsimp; omega)
          rw [hyα, hC]
          norm_num
    obtain ⟨β, hβ⟩ := hterm_pos
    rw [dwCost_ofDiagonal]
    have hinner : 0 < ∑ γ : Fin l, w i γ * (dwSubvar (update x0 (i, α) (!x0 (i, α))) i γ) ^ 2 :=
      Finset.sum_pos' (fun γ _ ↦ hnonneg i γ) ⟨β, Finset.mem_univ _, hβ⟩
    exact Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun γ _ ↦ hnonneg j γ)
      ⟨i, Finset.mem_univ _, hinner⟩
  refine ⟨M, DQM.ofDiagonal_isStandard w, ?_⟩
  rintro ⟨γ', hγ'⟩
  set γ : ℝ := max 0 (γ' + 1)
  have hγ_gt : γ' < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hγ_nonneg : 0 ≤ γ := le_max_left _ _
  obtain ⟨x_b, hdist, hlt⟩ := hγ' γ hγ_gt x0 hinv
  obtain ⟨⟨i, α⟩, hne, _⟩ := hammingDist_eq_one_iff.mp hdist
  have hxb : update x0 (i, α) (!x0 (i, α)) = x_b :=
    update_not_eq_of_hammingDist_le_one (le_of_eq hdist) hne
  rw [← hxb] at hlt
  have h1 := hcost_flip_pos i α
  have h2 := hpen_le i α
  rw [dwEnergy_eq, dwEnergy_eq] at hlt
  nlinarith

/-! ### Theorem 4: Counterexamples for `l = 2, 3`, sharp repair (`l ≥ 4`),
and Part 2 (no `γ'''_{DW}` for all `k ≥ 1, l ≥ 2`) -/

/-- Counterexample DQM for Part 1 of Theorem 4 at `k = 1, l = 3`:
`c(state 0) = 1, c(state 1) = 0, c(state 2) = 1`. -/
def dwThm4CounterexampleL3 : DQM 1 3 :=
  DQM.ofDiagonal fun _ α ↦ if α.val = 1 then 0 else 1

/-- Counterexample to the unrestricted Part 1 of Theorem 4 (`\label{theorem 6}`, `main.tex:550-552`)
at `k = 1, l = 3`: valid solution `(1, 0)` has zero invalid 1-local neighbors and is a strict
local minimum for **every** `γ : ℝ`. -/
theorem theorem_4_part1_counterexample_l3 :
    dwThm4CounterexampleL3.IsStandard ∧
      (∃ x_a : DWVec 1 3, IsDWValid x_a ∧
        (∀ x_b : DWVec 1 3, hammingDist x_a x_b = 1 → IsDWValid x_b) ∧
        ∀ γ : ℝ, IsHammingLocalMin (dwEnergy dwThm4CounterexampleL3 γ) x_a) ∧
      ¬∃ γ'' : ℝ, ∀ γ : ℝ, γ < γ'' →
        ∀ x_a : DWVec 1 3, IsDWValid x_a →
          ¬IsHammingLocalMin (dwEnergy dwThm4CounterexampleL3 γ) x_a := by
  let x_a : DWVec 1 3 := fun p ↦ decide (p.2.val = 0)
  have hval : IsDWValid x_a := by
    rw [isDWValid_iff]
    intro i α β hαβ hβ
    fin_cases i; fin_cases α <;> fin_cases β <;> simp_all [x_a]
  have hnbrs_valid : ∀ x_b : DWVec 1 3, hammingDist x_a x_b = 1 → IsDWValid x_b := by
    intro x_b hdist
    obtain ⟨⟨i, α⟩, hne, _⟩ := hammingDist_eq_one_iff.mp hdist
    have hxb : update x_a (i, α) (!x_a (i, α)) = x_b :=
      update_not_eq_of_hammingDist_le_one (le_of_eq hdist) hne
    rw [← hxb, isDWValid_iff]
    fin_cases i; fin_cases α <;>
      · intro j β γ hβγ hγ
        fin_cases j; fin_cases β <;> fin_cases γ <;> simp_all [x_a]
  have hcost_formula : ∀ x : DWVec 1 3,
      dwCost dwThm4CounterexampleL3 x =
        (dwSubvar x 0 ⟨0, by omega⟩) ^ 2 + (dwSubvar x 0 ⟨2, by omega⟩) ^ 2 := by
    intro x
    rw [dwThm4CounterexampleL3, dwCost_ofDiagonal, Fin.sum_univ_one, Fin.sum_univ_three]
    norm_num
  have hlmin : ∀ γ : ℝ, IsHammingLocalMin (dwEnergy dwThm4CounterexampleL3 γ) x_a := by
    intro γ
    rw [isHammingLocalMin_iff_update]
    intro ⟨i, α⟩
    have hpa : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
    have hpb : dwPenalty (update x_a (i, α) (!x_a (i, α))) = 0 :=
      dwPenalty_eq_zero_iff.mpr (hnbrs_valid _ (hammingDist_update_of_ne (by simp)))
    rw [dwEnergy_eq, dwEnergy_eq]
    simp only [hpa, hpb, mul_zero, add_zero]
    rw [hcost_formula, hcost_formula]
    fin_cases i; fin_cases α <;>
      simp [dwSubvar_eq, dwPrevBit_of_zero, dwPrevBit_of_pos, dwCurrBit_of_lt,
        dwCurrBit_of_last, x_a]
  refine ⟨DQM.ofDiagonal_isStandard _, ⟨x_a, hval, hnbrs_valid, hlmin⟩, ?_⟩
  rintro ⟨γ'', hγ''⟩
  exact hγ'' (γ'' - 1) (by linarith) x_a hval (hlmin (γ'' - 1))

/-- Counterexample to the unrestricted Part 1 of Theorem 4 at `k = 1, l = 2`:
every vector is valid (`S' = ∅`), and `(0)` is a strict local minimum for every `γ : ℝ`. -/
theorem theorem_4_part1_counterexample_l2 :
    let M : DQM 1 2 := DQM.ofDiagonal fun _ α ↦ if α.val = 0 then 0 else 1
    M.IsStandard ∧
      ¬∃ γ'' : ℝ, ∀ γ : ℝ, γ < γ'' →
        ∀ x_a : DWVec 1 2, IsDWValid x_a → ¬IsHammingLocalMin (dwEnergy M γ) x_a := by
  intro M
  let x_a : DWVec 1 2 := fun _ ↦ false
  have hval : IsDWValid x_a := isDWValid_of_le_two (by omega) x_a
  have hcost : ∀ x : DWVec 1 2, dwCost M x = (dwSubvar x 0 ⟨1, by omega⟩) ^ 2 := by
    intro x
    rw [dwCost_ofDiagonal, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num [M]
  have hlmin : ∀ γ : ℝ, IsHammingLocalMin (dwEnergy M γ) x_a := by
    intro γ
    rw [isHammingLocalMin_iff_update]
    intro ⟨i, α⟩
    have hpa : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
    have hpb : dwPenalty (update x_a (i, α) (!x_a (i, α))) = 0 :=
      dwPenalty_eq_zero_iff.mpr (isDWValid_of_le_two (by omega) _)
    rw [dwEnergy_eq, dwEnergy_eq]
    simp only [hpa, hpb, mul_zero, add_zero]
    rw [hcost, hcost]
    fin_cases i; fin_cases α
    simp [dwSubvar_eq, dwPrevBit_of_pos, dwCurrBit_of_last, x_a]
  refine ⟨DQM.ofDiagonal_isStandard _, ?_⟩
  rintro ⟨γ'', hγ''⟩
  exact hγ'' (γ'' - 1) (by linarith) x_a hval (hlmin (γ'' - 1))

/-- A valid domain-wall vector `x_a` is a strict local minimum among its valid 1-local neighbors
(the condition in `main.tex:566, 578`). -/
def IsDWValidLocalMin {k l : ℕ} (M : DQM k l) (x_a : DWVec k l) : Prop :=
  IsDWValid x_a ∧
    ∀ x_b : DWVec k l, IsDWValid x_b → hammingDist x_a x_b = 1 → dwCost M x_a < dwCost M x_b

/-- Every invalid 1-local neighbor of a valid domain-wall vector has penalty `1`
(`main.tex:557`). -/
theorem dwPenalty_invalid_neighbor_of_valid {k l : ℕ} {x_a x_b : DWVec k l}
    (hval : IsDWValid x_a) (hinv : ¬IsDWValid x_b) (hdist : hammingDist x_a x_b = 1) :
    dwPenalty x_b = 1 := by
  have hpa : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
  have hpb_pos : 0 < dwPenalty x_b := dwPenalty_pos_iff.mpr hinv
  rcases dwPenalty_sub_mem hdist with h | h | h <;> linarith

/-- Exact necessary-and-sufficient repair of Theorem 4 Part 1 for all
`k ≥ 1, l ≥ 2`: a threshold `γ''_{DW}` eliminating all valid local minima exists **if and only if**
every valid solution that is a strict local minimum among valid neighbors has at least one invalid
1-local neighbor. -/
theorem theorem_4_part1_iff {k l : ℕ} (M : DQM k l) :
    (∃ γ'' : ℝ, ∀ γ : ℝ, γ < γ'' →
      ∀ x_a : DWVec k l, IsDWValid x_a → ¬IsHammingLocalMin (dwEnergy M γ) x_a) ↔
    (∀ x_a : DWVec k l, IsDWValidLocalMin M x_a →
      ∃ x_b : DWVec k l, ¬IsDWValid x_b ∧ hammingDist x_a x_b = 1) := by
  classical
  constructor
  · rintro ⟨γ'', hγ''⟩ x_a ⟨hval, hvlmin⟩
    by_contra hno
    push Not at hno
    have hlmin : IsHammingLocalMin (dwEnergy M (γ'' - 1)) x_a := by
      rw [isHammingLocalMin_iff]
      intro x_b hdist
      have hxb_val : IsDWValid x_b := by
        by_contra hxb_inv
        exact hno x_b hxb_inv hdist
      have hpa : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
      have hpb : dwPenalty x_b = 0 := dwPenalty_eq_zero_iff.mpr hxb_val
      rw [dwEnergy_eq, dwEnergy_eq]
      simp only [hpa, hpb, mul_zero, add_zero]
      exact hvlmin x_b hxb_val hdist
    exact hγ'' (γ'' - 1) (by linarith) x_a hval hlmin
  · intro hex
    let S_vlmin : Finset (DWVec k l) := Finset.univ.filter fun x_a ↦ IsDWValidLocalMin M x_a
    by_cases hne : S_vlmin.Nonempty
    · let invNbrs : DWVec k l → Finset (DWVec k l) := fun x_a ↦
        Finset.univ.filter fun x_b ↦ ¬IsDWValid x_b ∧ hammingDist x_a x_b = 1
      let γ'' : ℝ := S_vlmin.inf' hne fun x_a ↦
        if h : (invNbrs x_a).Nonempty then
          (invNbrs x_a).sup' h fun x_b ↦ dwCost M x_a - dwCost M x_b
        else 0
      refine ⟨γ'', fun γ hγ x_a hval ↦ ?_⟩
      by_cases hvl : IsDWValidLocalMin M x_a
      · have hx_mem : x_a ∈ S_vlmin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvl⟩
        have hnbr_ne : (invNbrs x_a).Nonempty := by
          obtain ⟨x_b, hinv, hdist⟩ := hex x_a hvl
          exact ⟨x_b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv, hdist⟩⟩
        have hle_sup : γ'' ≤
            (invNbrs x_a).sup' hnbr_ne (fun x_b ↦ dwCost M x_a - dwCost M x_b) := by
          have h1 := Finset.inf'_le
            (fun y ↦ if h : (invNbrs y).Nonempty then
              (invNbrs y).sup' h (fun x_b ↦ dwCost M y - dwCost M x_b) else 0) hx_mem
          simpa [hnbr_ne] using h1
        have hlt_sup : γ < (invNbrs x_a).sup' hnbr_ne (fun x_b ↦ dwCost M x_a - dwCost M x_b) :=
          lt_of_lt_of_le hγ hle_sup
        obtain ⟨x_b, hxb_mem, hxb_eq⟩ :=
          Finset.exists_mem_eq_sup' hnbr_ne (fun x_b ↦ dwCost M x_a - dwCost M x_b)
        have hxb_prop := (Finset.mem_filter.mp hxb_mem).2
        have hpa : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
        have hpb : dwPenalty x_b = 1 :=
          dwPenalty_invalid_neighbor_of_valid hval hxb_prop.1 hxb_prop.2
        have hlt_e : dwEnergy M γ x_b < dwEnergy M γ x_a := by
          rw [dwEnergy_eq, dwEnergy_eq]
          rw [hpa, hpb, mul_zero, add_zero, mul_one]
          linarith
        exact not_isHammingLocalMin_of_lt hxb_prop.2 hlt_e
      · rw [IsDWValidLocalMin] at hvl
        push Not at hvl
        obtain ⟨x_b, hxb_val, hdist, hle⟩ := hvl hval
        intro hlmin
        have hlt := isHammingLocalMin_iff.mp hlmin x_b hdist
        have hpa : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
        have hpb : dwPenalty x_b = 0 := dwPenalty_eq_zero_iff.mpr hxb_val
        rw [dwEnergy_eq, dwEnergy_eq] at hlt
        simp only [hpa, hpb, mul_zero, add_zero] at hlt
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun γ _ x_a hval hlmin ↦ ?_⟩
      have hvl : IsDWValidLocalMin M x_a := by
        refine ⟨hval, fun x_b hxb_val hdist ↦ ?_⟩
        have hlt := isHammingLocalMin_iff.mp hlmin x_b hdist
        have hpa : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval
        have hpb : dwPenalty x_b = 0 := dwPenalty_eq_zero_iff.mpr hxb_val
        rw [dwEnergy_eq, dwEnergy_eq] at hlt
        simp only [hpa, hpb, mul_zero, add_zero] at hlt
        exact hlt
      have hmem : x_a ∈ S_vlmin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvl⟩
      rw [hne] at hmem
      exact Finset.notMem_empty _ hmem

/-- **Theorem 4 Part 1 (sharp repair)** (`main.tex:550-552`): for all
`k ≥ 1` and `l ≥ 4` and every DQM `M`, there exists `γ''_{DW}` such that for all `γ < γ''_{DW}`,
no valid domain-wall solution occupies a local minimum. -/
theorem theorem_4_part1_of_four_le {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 4 ≤ l) :
    ∃ γ'' : ℝ, ∀ γ : ℝ, γ < γ'' →
      ∀ x_a : DWVec k l, IsDWValid x_a → ¬IsHammingLocalMin (dwEnergy M γ) x_a :=
  (theorem_4_part1_iff M).mpr fun _ hvl ↦ exists_dwInvalid_neighbor hk hl hvl.1

/-- For every `k ≥ 1, l ≥ 2`, every DQM `M`, and every penalty `γ : ℝ`, there exists at least one
valid domain-wall solution that is **not** a strict local minimum. -/
theorem dw_exists_valid_not_local_min {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 2 ≤ l) (γ : ℝ) :
    ∃ x_a : DWVec k l, IsDWValid x_a ∧ ¬IsHammingLocalMin (dwEnergy M γ) x_a := by
  have hVal : (validFinset (@dwPenalty k l)).Nonempty := dwValidFinset_nonempty (by omega)
  obtain ⟨x_a, hx_mem, hx_max⟩ := Finset.exists_mem_eq_sup' hVal (dwCost M)
  have hval_a : IsDWValid x_a := dwPenalty_eq_zero_iff.mp (mem_validFinset.mp hx_mem)
  obtain ⟨x_b, hval_b, hdist⟩ := exists_dwValid_neighbor hk hl hval_a
  have hle : dwCost M x_b ≤ dwCost M x_a := by
    rw [← hx_max]
    exact Finset.le_sup' (dwCost M) (mem_validFinset.mpr (dwPenalty_eq_zero_iff.mpr hval_b))
  refine ⟨x_a, hval_a, fun hlmin ↦ ?_⟩
  have hlt := isHammingLocalMin_iff.mp hlmin x_b hdist
  have hpa : dwPenalty x_a = 0 := dwPenalty_eq_zero_iff.mpr hval_a
  have hpb : dwPenalty x_b = 0 := dwPenalty_eq_zero_iff.mpr hval_b
  rw [dwEnergy_eq, dwEnergy_eq] at hlt
  simp only [hpa, hpb, mul_zero, add_zero] at hlt
  linarith

/-- **Theorem 4 Part 2 (`\label{theorem 6}`, `main.tex:551-552`)**: unconditionally for all
`k ≥ 1, l ≥ 2` and every DQM `M`, there does **not** exist `γ'''_{DW}` such that all valid
solutions occupy local minima for `γ > γ'''_{DW}`. -/
theorem theorem_4_part2_no_all_valid_local_minima {k l : ℕ} (M : DQM k l)
    (hk : 1 ≤ k) (hl : 2 ≤ l) :
    ¬∃ γ''' : ℝ, ∀ γ : ℝ, γ''' < γ →
      ∀ x_a : DWVec k l, IsDWValid x_a → IsHammingLocalMin (dwEnergy M γ) x_a := by
  rintro ⟨γ''', hγ'''⟩
  obtain ⟨x_a, hval, hnot⟩ := dw_exists_valid_not_local_min M hk hl (γ''' + 1)
  exact hnot (hγ''' (γ''' + 1) (by linarith) x_a hval)

/-- Strengthened Part 2 for weak local minima on non-trivial DQMs (`main.tex:580`): if `dwCost M`
is not constant on valid solutions (`l ≥ 1`), then for every `γ : ℝ`, some valid solution has a
valid 1-local neighbor of strictly lower energy (hence is not even a weak local minimum). -/
theorem theorem_4_part2_weak_of_nonconst {k l : ℕ} (M : DQM k l) (hl : 1 ≤ l)
    (hnc : ∃ x y : DWVec k l, IsDWValid x ∧ IsDWValid y ∧ dwCost M x ≠ dwCost M y) (γ : ℝ) :
    ∃ x_a : DWVec k l, IsDWValid x_a ∧ ¬IsWeakHammingLocalMin (dwEnergy M γ) x_a := by
  by_contra hall
  push Not at hall
  have hadj : ∀ x y : DWVec k l, IsDWValid x → IsDWValid y → hammingDist x y = 1 →
      dwCost M x = dwCost M y := by
    intro x y hx hy hdist
    have hpx : dwPenalty x = 0 := dwPenalty_eq_zero_iff.mpr hx
    have hpy : dwPenalty y = 0 := dwPenalty_eq_zero_iff.mpr hy
    have h1 := isWeakHammingLocalMin_iff.mp (hall x hx) y hdist
    have h2 := isWeakHammingLocalMin_iff.mp (hall y hy) x (by rwa [hammingDist_comm])
    simp only [dwEnergy_eq, hpx, hpy, mul_zero, add_zero] at h1 h2
    linarith
  rcases hnc with ⟨x, y, hx, hy, hne⟩
  exact hne (dwValid_const_of_adj_eq hl hadj hx hy)

/-- **Combined Theorem 4 (`\label{theorem 6}`, repaired for `l ≥ 4`)**: for all `k ≥ 1, l ≥ 4` and
every DQM `M`, there exists `γ''_{DW}` below which no valid solution is a local minimum, and there
does not exist `γ'''_{DW}` above which all valid solutions are local minima. -/
theorem theorem_4_dw_valid_local_minima {k l : ℕ} (M : DQM k l) (hk : 1 ≤ k) (hl : 4 ≤ l) :
    (∃ γ'' : ℝ, ∀ γ : ℝ, γ < γ'' →
      ∀ x_a : DWVec k l, IsDWValid x_a → ¬IsHammingLocalMin (dwEnergy M γ) x_a) ∧
    (¬∃ γ''' : ℝ, ∀ γ : ℝ, γ''' < γ →
      ∀ x_a : DWVec k l, IsDWValid x_a → IsHammingLocalMin (dwEnergy M γ) x_a) :=
  ⟨theorem_4_part1_of_four_le M hk hl, theorem_4_part2_no_all_valid_local_minima M hk (by omega)⟩

end Papers.arxiv_2305_00568
