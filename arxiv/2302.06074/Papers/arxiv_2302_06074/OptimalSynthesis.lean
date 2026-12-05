module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06074.FullControlSwap
public import Papers.arxiv_2302_06074.MatrixSelection

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotically Optimal Reversible Circuit Synthesis (Theorems 1 and 2)

This module formalizes Section 3 of arXiv:2302.06074 ("Asymptotically optimal synthesis of
reversible circuits" by Xian Wu Lvzhou Li): the target-state encoding `P_{map}`, the iterative
main-swap reduction (**Theorem 2**), the main asymptotically optimal
`O(2^n n / log n)` zero-ancilla synthesis theorem (**Theorem 1**, `\label{maintheorem}` /
`\label{main-theorem}`), and the worked `n = 8, m = 2` example (`main.tex:481-640`).

## Main definitions

* `Papers.arxiv_2302_06074.yVec`: the target basis states `|y_j⟩ = |1 0 … 0⟩_{n-m} |j⟩_m`
  (`0 ≤ j < 2^m`, `main.tex:430-432`).

## Main results

* `Papers.arxiv_2302_06074.construct_Pmap_circuit`: constructs `P_{map}` mapping `e_j ↦ y_j`
  (`0 ≤ j < 2^m`) in `O(2^m m)` gates over `mainCoreGateLibrary` (`main.tex:472`).
* `Papers.arxiv_2302_06074.main_swap_reduction`: **Theorem 2** (`\label{mainswap}`,
  `main.tex:419-478`).
* `Papers.arxiv_2302_06074.optimal_reversible_synthesis`: **Theorem 1** (`\label{maintheorem}`,
  `main.tex:73-77, 644-650`).
* `Papers.arxiv_2302_06074.optimal_reversible_synthesis_le_one`: exact synthesis companion for
  `n ≤ 1` qubits.
* `Papers.arxiv_2302_06074.worked_example_n8`: verification of the `n = 8, m = 2` example
  (`main.tex:481-640`).
-/

namespace Papers.arxiv_2302_06074

open Cslib.Quantum

public section

/-! ### Target states `y_j` and binary encoding helpers -/

/-- Target basis state `|y_j⟩ = |1 0 … 0⟩_{n-m} |j⟩_m` (`0 ≤ j < 2^m`, `main.tex:430-432`), with
`1` on wire `0`, `0` on wires `1, …, n - m - 1`, and the `m`-bit binary expansion of `j` (MSB on
wire `n - m`, LSB on wire `n - 1`) on the last `m` wires. -/
def yVec (n m j : ℕ) : Fin n → Bool :=
  fun s ↦
    if s.val = 0 then true
    else if s.val < n - m then false
    else Nat.testBit j (n - 1 - s.val)

/-- Coordinatewise formula for `yVec`. -/
theorem yVec_apply (n m j : ℕ) (s : Fin n) :
    yVec n m j s =
      if s.val = 0 then true
      else if s.val < n - m then false
      else Nat.testBit j (n - 1 - s.val) := by
  rfl

private lemma stdBasisBitVec_apply {n : ℕ} (t i : Fin n) :
    stdBasisBitVec t i = decide (i = t) := by
  have h := congrFun (bitVecEquiv_stdBasisBitVec t) i
  rw [bitVecEquiv_apply] at h
  apply boolEquivZMod2.injective
  by_cases hit : i = t
  · subst hit; simp [h, boolEquivZMod2_true]
  · simp [h, hit, boolEquivZMod2_false]

/-- `yVec n m 0` equals the first standard basis state `e_0` (`main.tex:607`). -/
theorem yVec_zero {n m : ℕ} (hn : 0 < n) :
    yVec n m 0 = stdBasisBitVec ⟨0, hn⟩ := by
  ext s
  rw [yVec_apply, stdBasisBitVec_apply]
  by_cases hs : s.val = 0
  · have h0 : s = ⟨0, hn⟩ := Fin.ext hs
    simp [h0]
  · have hne : s ≠ ⟨0, hn⟩ := fun h ↦ hs (congrArg Fin.val h)
    by_cases hlt : s.val < n - m
    · simp [hs, hlt, hne]
    · simp [hs, hlt, hne]

/-- Middle wires `0 < s < n - m` of `yVec n m j` are always `false`. -/
theorem yVec_bit_lt {n m j : ℕ} {s : Fin n} (h0 : 0 < s.val) (hlt : s.val < n - m) :
    yVec n m j s = false := by
  have hne : s.val ≠ 0 := by omega
  simp [yVec_apply, hne, hlt]

private lemma testBit_two_mul_add_ite (k : ℕ) (b : Bool) (d : ℕ) :
    Nat.testBit (2 * k + if b then 1 else 0) d =
      match d with
      | 0 => b
      | d' + 1 => Nat.testBit k d' := by
  cases d with
  | zero =>
    cases b <;> simp [Nat.testBit_eq_decide_div_mod_eq]
  | succ d' =>
    dsimp only
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ',
      ← Nat.div_div_eq_div_mul]
    have hdiv : (2 * k + if b then 1 else 0) / 2 = k := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hdiv]

private lemma testBit_eq_false_of_lt_pow {j m b : ℕ} (hj : j < 2 ^ m) (hb : m ≤ b) :
    Nat.testBit j b = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ m ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hdiv : j / 2 ^ b = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hj hpow)
  simp [hdiv]

/-- Two target states `yVec n m j₁` and `yVec n m j₂` (`j₁, j₂ < 2^m`) agree on the last `m` wires
if and only if `j₁ = j₂`. -/
theorem yVec_last_bits_eq_iff {n m j₁ j₂ : ℕ} (hm : m < n) (hj₁ : j₁ < 2 ^ m) (hj₂ : j₂ < 2 ^ m) :
    (∀ r : Fin m,
      yVec n m j₁ ⟨n - m + r.val, by omega⟩ = yVec n m j₂ ⟨n - m + r.val, by omega⟩) ↔
      j₁ = j₂ := by
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < m
    · let r : Fin m := ⟨m - 1 - b, by omega⟩
      have hr := hall r
      have hne0 : (⟨n - m + r.val, by omega⟩ : Fin n).val ≠ 0 := by dsimp [r]; omega
      have hnotlt : ¬(⟨n - m + r.val, by omega⟩ : Fin n).val < n - m := by dsimp [r]; omega
      simp only [yVec_apply, hne0, hnotlt, ↓reduceIte] at hr
      have hidx : n - 1 - (n - m + r.val) = b := by dsimp [r]; omega
      simpa [hidx] using hr
    · rw [testBit_eq_false_of_lt_pow hj₁ (by omega), testBit_eq_false_of_lt_pow hj₂ (by omega)]
  · rintro rfl _
    rfl

private def bitsToNat : ∀ m : ℕ, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b => 2 * bitsToNat k (fun r ↦ b r.castSucc) + if b (Fin.last k) then 1 else 0

private lemma bitsToNat_lt : ∀ (m : ℕ) (b : Fin m → Bool), bitsToNat m b < 2 ^ m
  | 0, _ => by simp [bitsToNat]
  | k + 1, b => by
    have ih := bitsToNat_lt k (fun r ↦ b r.castSucc)
    simp only [bitsToNat, pow_succ']
    cases b (Fin.last k) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma testBit_bitsToNat : ∀ (m : ℕ) (b : Fin m → Bool) (r : Fin m),
    Nat.testBit (bitsToNat m b) (m - 1 - r.val) = b r
  | 0, _, r => Fin.elim0 r
  | k + 1, b, r => by
    simp only [bitsToNat]
    by_cases hr : r.val < k
    · have hsub : k + 1 - 1 - r.val = (k - 1 - r.val) + 1 := by omega
      rw [hsub, testBit_two_mul_add_ite]
      have ih := testBit_bitsToNat k (fun i ↦ b i.castSucc) ⟨r.val, hr⟩
      have hreq : (⟨r.val, hr⟩ : Fin k).castSucc = r := Fin.ext rfl
      simpa [hreq] using ih
    · have hrk : r.val = k := by omega
      have hsub : k + 1 - 1 - r.val = 0 := by omega
      have hrl : r = Fin.last k := Fin.ext hrk
      rw [hsub, testBit_two_mul_add_ite, hrl]

/-- Any `n`-bit string with prefix `1 0 … 0` on wires `0, …, n - m - 1` equals `yVec n m j` for
some `j < 2^m`. -/
theorem eq_yVec_of_prefix {n m : ℕ} (hm : m < n) (x : Fin n → Bool)
    (h0 : x ⟨0, by omega⟩ = true)
    (hmid : ∀ s : Fin n, 0 < s.val → s.val < n - m → x s = false) :
    ∃ j < 2 ^ m, x = yVec n m j := by
  let b : Fin m → Bool := fun r ↦ x ⟨n - m + r.val, by omega⟩
  refine ⟨bitsToNat m b, bitsToNat_lt m b, ?_⟩
  ext s
  rw [yVec_apply]
  by_cases hs0 : s.val = 0
  · have : s = ⟨0, by omega⟩ := Fin.ext hs0
    simp [this, h0]
  · by_cases hlt : s.val < n - m
    · simp [hs0, hlt, hmid s (by omega) hlt]
    · simp only [hs0, hlt, ↓reduceIte]
      let r : Fin m := ⟨s.val - (n - m), by omega⟩
      have hidx : n - 1 - s.val = m - 1 - r.val := by dsimp [r]; omega
      rw [hidx, testBit_bitsToNat]
      dsimp only [b, r]
      congr 1
      exact Fin.ext (show s.val = n - m + (s.val - (n - m)) by omega)

/-- Flipping the last bit `n - 1` maps `yVec n m (2 * t)` to `yVec n m (2 * t + 1)`. -/
theorem yVec_flip_last_even {n m t : ℕ} (hm1 : 1 ≤ m) (hm : m < n) :
    Function.update (yVec n m (2 * t)) ⟨n - 1, by omega⟩
      (!(yVec n m (2 * t) ⟨n - 1, by omega⟩)) = yVec n m (2 * t + 1) := by
  ext s
  by_cases hsl : s = ⟨n - 1, by omega⟩
  · subst hsl
    rw [Function.update_self, yVec_apply, yVec_apply]
    have hne0 : (⟨n - 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp; omega
    have hnotlt : ¬(⟨n - 1, by omega⟩ : Fin n).val < n - m := by dsimp; omega
    simp only [hne0, hnotlt, ↓reduceIte]
    have h0 : n - 1 - (n - 1) = 0 := by omega
    rw [h0]
    have h1 := testBit_two_mul_add_ite t false 0
    have h2 := testBit_two_mul_add_ite t true 0
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1
    simp only [↓reduceIte] at h2
    rw [h1, h2]
    rfl
  · rw [Function.update_of_ne hsl, yVec_apply, yVec_apply]
    by_cases hs0 : s.val = 0
    · simp [hs0]
    · by_cases hlt : s.val < n - m
      · simp [hs0, hlt]
      · simp only [hs0, hlt, ↓reduceIte]
        have hsne : s.val ≠ n - 1 := fun h ↦ hsl (Fin.ext h)
        have hpos : 1 ≤ n - 1 - s.val := by omega
        obtain ⟨d, hd⟩ : ∃ d, n - 1 - s.val = d + 1 := ⟨n - 1 - s.val - 1, by omega⟩
        rw [hd]
        have h1 := testBit_two_mul_add_ite t false (d + 1)
        have h2 := testBit_two_mul_add_ite t true (d + 1)
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1
        simp only [↓reduceIte] at h2
        rw [h1, h2]

/-- Flipping the last bit `n - 1` maps `yVec n m (2 * t + 1)` back to `yVec n m (2 * t)`. -/
theorem yVec_flip_last_odd {n m t : ℕ} (hm1 : 1 ≤ m) (hm : m < n) :
    Function.update (yVec n m (2 * t + 1)) ⟨n - 1, by omega⟩
      (!(yVec n m (2 * t + 1) ⟨n - 1, by omega⟩)) = yVec n m (2 * t) := by
  have he := yVec_flip_last_even (n := n) (m := m) (t := t) hm1 hm
  rw [← he, Function.update_idem, Function.update_self, Bool.not_not]
  exact Function.update_eq_self _ _

/-! ### Construction of `P_{map}` (`main.tex:472`) -/

private lemma cnotTargetList_circuit {n : ℕ} (c : Fin n) (targets : List (Fin n))
    (hnd : targets.Nodup) (hc : c ∉ targets) :
    ∃ (E : Circuit n) (e : Equiv.Perm (Fin n → Bool)),
      E.IsOver {⟨2, Gate.cnot⟩} ∧ E.length = targets.length ∧ ComputesPerm E e ∧
      ∀ (x : Fin n → Bool) (i : Fin n), e x i = xor (x i) (x c && decide (i ∈ targets)) := by
  induction targets with
  | nil =>
    refine ⟨[], 1, by simp [Circuit.IsOver], rfl, computesPerm_nil n, fun x i ↦ by simp⟩
  | cons s rest ih =>
    have hnod := List.nodup_cons.mp hnd
    have hcs : c ≠ s := fun h ↦ hc (List.mem_cons_self .. |> fun hm ↦ h ▸ hm)
    have hcr : c ∉ rest := fun h ↦ hc (List.mem_cons_of_mem s h)
    rcases ih hnod.2 hcr with ⟨Er, er, hLr, hlenr, hcompr, hactr⟩
    let g := placeCnot c s hcs
    refine ⟨g :: Er, er * cnotPerm c s hcs, ?_, by simp [hlenr],
      (computesPerm_singleton (eval_placeCnot_ket c s hcs)).append hcompr, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · dsimp only [g]; rw [placeCnot_sig]; rfl
      · exact hLr u hu
    · intro x i
      change er (cnotPerm c s hcs x) i = _
      rw [hactr]
      have hxc : cnotPerm c s hcs x c = x c := by simp [cnotPerm_apply, hcs]
      rw [hxc]
      by_cases his : i = s
      · subst his
        simp [cnotPerm_apply, hnod.1]
      · simp [cnotPerm_apply, his]

private lemma exists_testBit_true_of_pos {j m : ℕ} (hj0 : 0 < j) (hjm : j < 2 ^ m) :
    ∃ r : Fin m, Nat.testBit j (m - 1 - r.val) = true := by
  by_contra hall
  push Not at hall
  have hj_eq : j = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < m
    · let r : Fin m := ⟨m - 1 - b, by omega⟩
      have hr := hall r
      have hidx : m - 1 - r.val = b := by dsimp [r]; omega
      rw [hidx] at hr
      simpa using Bool.eq_false_iff.mpr hr
    · rw [testBit_eq_false_of_lt_pow hjm (by omega)]
      simp
  omega

/-- Constructs the mapping circuit `P_{map}` (`main.tex:472`) over `mainCoreGateLibrary` taking
each standard basis state `e_j` (`0 ≤ j < 2^m`) to `yVec n m j` in at most
`(2^m - 1) * (43 * m + 6)` elementary gates whenever `1 ≤ m` and `2^m < n - m`. -/
theorem construct_Pmap_circuit {n m : ℕ} (hm1 : 1 ≤ m) (h2m : 2 ^ m < n - m) :
    ∃ (Pmap : Circuit n) (pmap : Equiv.Perm (Fin n → Bool)),
      Pmap.IsOver mainCoreGateLibrary ∧
      Pmap.length ≤ (2 ^ m - 1) * (43 * m + 6) ∧
      ComputesPerm Pmap pmap ∧
      ∀ j : Fin (2 ^ m), pmap (stdBasisBitVec ⟨j.val, by omega⟩) = yVec n m j.val := by
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hn0 : 0 < n := by omega
  have hm_lt : m < n := by omega
  have hm2_le : m + 2 ≤ n := by omega
  let csLast : Fin m ↪ Fin n :=
    ⟨fun r ↦ ⟨n - m + r.val, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hcsLast_val : ∀ r : Fin m, (csLast r).val = n - m + r.val := fun _ ↦ rfl
  have hstep : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < 2 ^ m),
      ∃ (S : Circuit n) (s : Equiv.Perm (Fin n → Bool)),
        S.IsOver mainCoreGateLibrary ∧ S.length ≤ 43 * m + 6 ∧ ComputesPerm S s ∧
        s (stdBasisBitVec ⟨j, by omega⟩) = yVec n m j ∧
        (∀ i : ℕ, (hi : i < 2 ^ m) → i ≠ j →
          s (stdBasisBitVec ⟨i, by omega⟩) = stdBasisBitVec ⟨i, by omega⟩) ∧
        (∀ i : ℕ, i < j → s (yVec n m i) = yVec n m i) := by
    intro j hj1 hjm
    let qj : Fin n := ⟨j, by omega⟩
    let lastTargets : List (Fin n) :=
      ((List.finRange m).filter (fun r ↦ Nat.testBit j (m - 1 - r.val))).map
        (fun r ↦ ⟨n - m + r.val, by omega⟩)
    let targets : List (Fin n) := ⟨0, hn0⟩ :: lastTargets
    have hlt_nd : lastTargets.Nodup := by
      apply List.Nodup.map
      · intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      · exact (List.nodup_finRange m).filter _
    have h0_not : (⟨0, hn0⟩ : Fin n) ∉ lastTargets := by
      simp only [lastTargets, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      rintro ⟨r, _, hr⟩
      have := congrArg Fin.val hr; dsimp at this; omega
    have hnd : targets.Nodup := List.nodup_cons.mpr ⟨h0_not, hlt_nd⟩
    have hqj_not : qj ∉ targets := by
      simp only [targets, lastTargets, List.mem_cons, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and]
      rintro (h | ⟨r, _, hr⟩)
      · have := congrArg Fin.val h; dsimp [qj] at this; omega
      · have := congrArg Fin.val hr; dsimp [qj] at this; omega
    have hmem_targets : ∀ s : Fin n, s ∈ targets ↔
        s.val = 0 ∨ (n - m ≤ s.val ∧ Nat.testBit j (n - 1 - s.val) = true) := by
      intro s
      simp only [targets, lastTargets, List.mem_cons, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and]
      constructor
      · rintro (rfl | ⟨r, hrbit, rfl⟩)
        · exact Or.inl rfl
        · right
          refine ⟨show n - m ≤ n - m + r.val by omega, ?_⟩
          have hidx : n - 1 - (n - m + r.val) = m - 1 - r.val := by omega
          simpa [hidx] using hrbit
      · rintro (hs0 | ⟨hsge, hsbit⟩)
        · exact Or.inl (Fin.ext hs0)
        · right
          refine ⟨⟨s.val - (n - m), by omega⟩, ?_,
            Fin.ext (show n - m + (s.val - (n - m)) = s.val by omega)⟩
          have hidx : m - 1 - (s.val - (n - m)) = n - 1 - s.val := by omega
          simpa [hidx] using hsbit
    rcases cnotTargetList_circuit qj targets hnd hqj_not with ⟨E, e, hLE, hlenE, hcompE, hactE⟩
    have hLE' : E.IsOver mainCoreGateLibrary :=
      isOver_mono (by
        intro g hg; rw [Set.mem_singleton_iff.mp hg]; exact cnot_mem_mainCoreGateLibrary) hLE
    have hlenE_le : E.length ≤ m + 1 := by
      rw [hlenE]
      simp only [targets, lastTargets, List.length_cons, List.length_map]
      have hflt : ((List.finRange m).filter (fun r ↦ Nat.testBit j (m - 1 - r.val))).length ≤
          (List.finRange m).length :=
        List.length_filter_le (fun r : Fin m ↦ Nat.testBit j (m - 1 - r.val)) (List.finRange m)
      rw [List.length_finRange] at hflt
      omega
    have hqj_not_last : qj ∉ Set.range csLast := by
      rintro ⟨r, hr⟩
      have hval := congrArg Fin.val hr
      rw [hcsLast_val] at hval
      dsimp only [qj] at hval
      omega
    let pol : Fin m → Bool := fun r ↦ Nat.testBit j (m - 1 - r.val)
    rcases generalMcnot_cost_linear_mainCore csLast pol qj hqj_not_last hm2_le with
      ⟨M, hLM, hlenM, hcompM⟩
    refine ⟨E ++ M, generalMcnotPerm csLast pol qj hqj_not_last * e,
      isOver_append hLE' hLM, by rw [List.length_append]; omega, hcompE.append hcompM, ?_, ?_, ?_⟩
    · have hej : ∀ s : Fin n, e (stdBasisBitVec qj) s =
          if s = qj then true
          else if s.val = 0 then true
          else if s.val < n - m then false
          else Nat.testBit j (n - 1 - s.val) := by
        intro s
        rw [hactE]
        have hqjt : stdBasisBitVec qj qj = true := by simp [stdBasisBitVec_apply]
        rw [hqjt, Bool.true_and]
        by_cases hsq : s = qj
        · subst hsq
          simp [stdBasisBitVec_apply, hqj_not]
        · have hsf : stdBasisBitVec qj s = false := by simp [stdBasisBitVec_apply, hsq]
          rw [hsf, Bool.false_xor]
          by_cases hs0 : s.val = 0
          · have hmem : s ∈ targets := (hmem_targets s).mpr (Or.inl hs0)
            simp [hsq, hs0, hmem]
          · by_cases hlt : s.val < n - m
            · have hnm : s ∉ targets := by
                rw [hmem_targets]; push Not; exact ⟨hs0, fun h ↦ by omega⟩
              simp [hsq, hs0, hlt, hnm]
            · simp only [hsq, hs0, hlt, ↓reduceIte]
              apply Bool.eq_iff_iff.mpr
              rw [decide_eq_true_iff, hmem_targets]
              constructor
              · rintro (h | ⟨_, h⟩)
                · exact False.elim (hs0 h)
                · exact h
              · intro h; exact Or.inr ⟨by omega, h⟩
      ext s
      change generalMcnotPerm csLast pol qj hqj_not_last (e (stdBasisBitVec qj)) s = yVec n m j s
      rw [generalMcnotPerm_apply, yVec_apply]
      have hall : ∀ r : Fin m, e (stdBasisBitVec qj) (csLast r) = pol r := by
        intro r
        rw [hej]
        have hne : csLast r ≠ qj := fun h ↦ hqj_not_last ⟨r, h⟩
        have hne0 : (csLast r).val ≠ 0 := by rw [hcsLast_val]; omega
        have hnotlt : ¬(csLast r).val < n - m := by rw [hcsLast_val]; omega
        simp only [hne, hne0, hnotlt, ↓reduceIte]
        rw [hcsLast_val]
        dsimp only [pol]
        congr 1; omega
      by_cases hsq : s = qj
      · subst hsq
        rw [Function.update_self, hej qj]
        have hqj0 : qj.val ≠ 0 := by dsimp [qj]; omega
        have hqjlt : qj.val < n - m := by dsimp [qj]; omega
        simp [hall, hqj0, hqjlt]
      · rw [Function.update_of_ne hsq, hej s]
        simp [hsq]
    · intro i hi hij
      have hei : e (stdBasisBitVec ⟨i, by omega⟩) = stdBasisBitVec ⟨i, by omega⟩ := by
        ext s
        rw [hactE]
        have hne : qj ≠ ⟨i, by omega⟩ := fun h ↦ hij (by
          have := congrArg Fin.val h; dsimp [qj] at this; omega)
        have hf : stdBasisBitVec ⟨i, by omega⟩ qj = false := by simp [stdBasisBitVec_apply, hne]
        simp [hf]
      change generalMcnotPerm csLast pol qj hqj_not_last (e (stdBasisBitVec ⟨i, by omega⟩)) = _
      rw [hei]
      ext s
      rw [generalMcnotPerm_apply]
      have hnotall : ¬∀ r : Fin m, stdBasisBitVec ⟨i, by omega⟩ (csLast r) = pol r := by
        intro hall
        rcases exists_testBit_true_of_pos (by omega : 0 < j) hjm with ⟨r, hr⟩
        have h1 := hall r
        have hne : csLast r ≠ ⟨i, by omega⟩ := fun h ↦ by
          have hval := congrArg Fin.val h; rw [hcsLast_val] at hval; dsimp at hval; omega
        rw [stdBasisBitVec_apply, decide_eq_false hne] at h1
        dsimp only [pol] at h1
        rw [hr] at h1
        exact Bool.noConfusion h1
      by_cases hsq : s = qj
      · subst hsq; simp [hnotall]
      · simp [hsq]
    · intro i hij
      have hei : e (yVec n m i) = yVec n m i := by
        ext s
        rw [hactE]
        have hqjf : yVec n m i qj = false :=
          yVec_bit_lt (by dsimp [qj]; omega) (by dsimp [qj]; omega)
        simp [hqjf]
      change generalMcnotPerm csLast pol qj hqj_not_last (e (yVec n m i)) = yVec n m i
      rw [hei]
      ext s
      rw [generalMcnotPerm_apply]
      have hnotall : ¬∀ r : Fin m, yVec n m i (csLast r) = pol r := by
        intro hall
        have heq_last : ∀ r : Fin m,
            yVec n m i ⟨n - m + r.val, by omega⟩ = yVec n m j ⟨n - m + r.val, by omega⟩ := by
          intro r
          have h1 := hall r
          have hne0 : (csLast r).val ≠ 0 := by rw [hcsLast_val]; omega
          have hnotlt : ¬(csLast r).val < n - m := by rw [hcsLast_val]; omega
          have hcs_eq : csLast r = ⟨n - m + r.val, by omega⟩ := Fin.ext (hcsLast_val r)
          rw [hcs_eq] at h1
          rw [h1, yVec_apply]
          have hne0' : (⟨n - m + r.val, by omega⟩ : Fin n).val ≠ 0 := by dsimp; omega
          have hnotlt' : ¬(⟨n - m + r.val, by omega⟩ : Fin n).val < n - m := by dsimp; omega
          simp only [hne0', hnotlt', ↓reduceIte]
          dsimp only [pol]
          congr 1; omega
        have hij_eq := (yVec_last_bits_eq_iff hm_lt (by omega) hjm).mp heq_last
        omega
      by_cases hsq : s = qj
      · subst hsq; simp [hnotall]
      · simp [hsq]
  have hrec : ∀ k : ℕ, 1 ≤ k → (hk_le : k ≤ 2 ^ m) →
      ∃ (C : Circuit n) (p : Equiv.Perm (Fin n → Bool)),
        C.IsOver mainCoreGateLibrary ∧ C.length ≤ (k - 1) * (43 * m + 6) ∧ ComputesPerm C p ∧
        (∀ i : ℕ, (hi : i < k) → p (stdBasisBitVec ⟨i, by omega⟩) = yVec n m i) ∧
        (∀ i : ℕ, k ≤ i → (hi : i < 2 ^ m) →
          p (stdBasisBitVec ⟨i, by omega⟩) = stdBasisBitVec ⟨i, by omega⟩) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk_le
      cases k with
      | zero =>
        refine ⟨[], 1, by simp [Circuit.IsOver], by norm_num, computesPerm_nil n, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact (yVec_zero hn0).symm
        · intro i _ _; rfl
      | succ k' =>
        rcases ih (by omega) (by omega) with ⟨C, p, hL, hlen, hcomp, hdone, htodo⟩
        rcases hstep (k' + 1) (by omega) (by omega) with
          ⟨S, s, hLS, hlenS, hcompS, hs_cur, hs_e, hs_y⟩
        refine ⟨C ++ S, s * p, isOver_append hL hLS, ?_, hcomp.append hcompS, ?_, ?_⟩
        · rw [List.length_append]
          have h1 : k' + 1 - 1 = k' := rfl
          have h2 : k' + 1 + 1 - 1 = k' + 1 := rfl
          rw [h1] at hlen
          have hmul : (k' + 1) * (43 * m + 6) = k' * (43 * m + 6) + (43 * m + 6) := by ring
          rw [h2, hmul]
          omega
        · intro i hi
          change s (p (stdBasisBitVec ⟨i, by omega⟩)) = yVec n m i
          by_cases hik : i < k' + 1
          · rw [hdone i hik, hs_y i hik]
          · have heq : i = k' + 1 := by omega
            subst heq
            rw [htodo (k' + 1) le_rfl (by omega), hs_cur]
        · intro i hik hi2m
          change s (p (stdBasisBitVec ⟨i, by omega⟩)) = stdBasisBitVec ⟨i, by omega⟩
          rw [htodo i (by omega) hi2m, hs_e i hi2m (by omega)]
  rcases hrec (2 ^ m) (by omega) le_rfl with ⟨Pmap, pmap, hL, hlen, hcomp, hdone, _⟩
  exact ⟨Pmap, pmap, hL, hlen, hcomp, fun j ↦ hdone j.val j.isLt⟩

/-! ### Elementary analytic bounds for Theorems 1 and 2 -/

private lemma log2_sub_one_lt_pow {l : ℕ} (hl : 3 ≤ l) : l - 1 < 2 ^ (l - 1) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h3 : 3 ≤ l
    · have hih := ih h3
      have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
        have : l = (l - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hsub : l + 1 - 1 = l := rfl
      rw [hsub, hpow]
      omega
    · have hl2 : l = 2 := by omega
      subst hl2
      norm_num

private lemma log_sq_le_four_mul_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 4 * x := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  rw [Real.log_sqrt (le_of_lt hx_pos)] at h1
  have h2 : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have hnonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (Real.log x) ^ 2
      ≤ (2 * Real.sqrt x) ^ 2 := by nlinarith
    _ = 4 * (Real.sqrt x) ^ 2 := by ring
    _ = 4 * x := by rw [Real.sq_sqrt (le_of_lt hx_pos)]

private lemma sq_le_sixteen_mul_pow_half : ∀ n : ℕ, n ^ 2 ≤ 16 * 2 ^ (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h7 : n < 7
    · interval_cases n <;> norm_num
    · have hih := ih (n - 2) (by omega)
      have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
      rw [hdiv, pow_succ' 2]
      have hsq : n ^ 2 ≤ 2 * (n - 2) ^ 2 := by
        have h : n = (n - 2) + 2 := by omega
        have hk : 5 ≤ n - 2 := by omega
        nlinarith
      calc n ^ 2
          ≤ 2 * (n - 2) ^ 2 := hsq
        _ ≤ 2 * (16 * 2 ^ ((n - 2) / 2)) := by omega
        _ = 16 * (2 * 2 ^ ((n - 2) / 2)) := by ring

private lemma swap_reduce_changedSet {n : ℕ} (f : Equiv.Perm (Fin n → Bool)) :
    ∃ (circ : Circuit n) (p : Equiv.Perm (Fin n → Bool)),
      circ.IsOver (mainGateLibrary n) ∧
      circ.length ≤ (changedSet f).card * (44 * n ^ 2) ∧
      ComputesPerm circ p ∧ p * f = 1 := by
  have hrec : ∀ s : ℕ, ∀ f : Equiv.Perm (Fin n → Bool), (changedSet f).card ≤ s →
      ∃ (circ : Circuit n) (p : Equiv.Perm (Fin n → Bool)),
        circ.IsOver (mainGateLibrary n) ∧
        circ.length ≤ s * (44 * n ^ 2) ∧
        ComputesPerm circ p ∧ p * f = 1 := by
    intro s
    induction s with
    | zero =>
      intro f hcard
      have hemp : changedSet f = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hf1 : f = 1 := by
        apply Equiv.ext
        intro x
        by_contra hne
        have hmem : x ∈ changedSet f := (mem_changedSet_iff f x).mpr hne
        rw [hemp] at hmem
        exact Finset.notMem_empty x hmem
      exact ⟨[], 1, by simp [Circuit.IsOver], by norm_num, computesPerm_nil n, by simp [hf1]⟩
    | succ s ih =>
      intro f hcard
      by_cases h0 : (changedSet f).card = 0
      · rcases ih f (by omega) with ⟨C, p, hL, hlen, hcomp, h1⟩
        exact ⟨C, p, hL, le_trans hlen (Nat.mul_le_mul_right _ (by omega)), hcomp, h1⟩
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨a, ha⟩
        have hfa : f a ≠ a := (mem_changedSet_iff f a).mp ha
        rcases swap_two_states_main a (f a) hfa.symm with ⟨S, hLS, hlenS, hcompS⟩
        let f' : Equiv.Perm (Fin n → Bool) := Equiv.swap a (f a) * f
        have hsub : changedSet f' ⊆ (changedSet f).erase a := by
          intro x hx
          rw [Finset.mem_erase, mem_changedSet_iff]
          have hx' : Equiv.swap a (f a) (f x) ≠ x := (mem_changedSet_iff f' x).mp hx
          refine ⟨?_, ?_⟩
          · intro hxa
            subst x
            exact hx' (Equiv.swap_apply_right a (f a))
          · intro hfx
            apply hx'
            rw [hfx]
            have hxa : x ≠ a := fun h ↦ by subst x; exact hfa hfx
            have hxfa : x ≠ f a := fun h ↦ by
              subst h; exact hfa (f.injective hfx)
            exact Equiv.swap_apply_of_ne_of_ne hxa hxfa
        have hcard' : (changedSet f').card ≤ s := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha] at h1
          omega
        rcases ih f' hcard' with ⟨C, p, hL, hlen, hcomp, hp1⟩
        refine ⟨S ++ C, p * Equiv.swap a (f a), isOver_append hLS hL, ?_, hcompS.append hcomp, ?_⟩
        · rw [List.length_append]
          calc S.length + C.length
              ≤ 44 * n ^ 2 + s * (44 * n ^ 2) := by omega
            _ = (s + 1) * (44 * n ^ 2) := by ring
        · rw [mul_assoc]
          exact hp1
  exact hrec (changedSet f).card f le_rfl

/-! ### Main Swap Iteration and Theorem 2 (`\label{mainswap}`, `main.tex:419-478`) -/

private lemma main_swap_step :
    ∃ Cstep : ℝ, 0 < Cstep ∧ ∀ (n : ℕ), 8 ≤ n →
      let m := Nat.log 2 n - 1
      ∀ (f : Equiv.Perm (Fin n → Bool)),
        2 ^ (n / 2 - 1) < (changedSet f).card →
        ∃ (Q : Circuit n) (q : Equiv.Perm (Fin n → Bool)),
          Q.IsOver (mainGateLibrary n) ∧
          ComputesPerm Q q ∧
          (changedSet (q * f)).card + 2 ^ (m - 1) ≤ (changedSet f).card ∧
          (Q.length : ℝ) ≤ Cstep * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
  rcases construct_Pe_circuit with ⟨C9, hC9_pos, hPe_all⟩
  refine ⟨2 * C9 + 400, by linarith, fun n hn f hcard ↦ ?_⟩
  let m := Nat.log 2 n - 1
  have hlog3 : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2m_half : 2 ^ m ≤ n / 2 := by
    have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
      have : Nat.log 2 n = m + 1 := by dsimp [m]; omega
      rw [this, pow_succ']
    omega
  have hm_lt_2m : m < 2 ^ m := log2_sub_one_lt_pow hlog3
  have h2m_lt_nm : 2 ^ m < n - m := by omega
  have h2m_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  rcases hPe_all n (by omega) f hcard with
    ⟨pairs, Pe, pe, hmem, hdisj, hinj, hLPe, hlenPe, hcompPe, hpe_even, hpe_odd⟩
  rcases construct_Pmap_circuit (n := n) (m := m) (by omega) h2m_lt_nm with
    ⟨Pmap, pmap, hLPmap, hlenPmap, hcompPmap, hpmap⟩
  let csPrefix : Fin (n - m) ↪ Fin n :=
    ⟨fun r ↦ ⟨r.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hcsPrefix_val : ∀ r : Fin (n - m), (csPrefix r).val = r.val := fun _ ↦ rfl
  let lastWire : Fin n := ⟨n - 1, by omega⟩
  have hlast_not : lastWire ∉ Set.range csPrefix := by
    rintro ⟨r, hr⟩
    have hval := congrArg Fin.val hr
    rw [hcsPrefix_val] at hval
    dsimp only [lastWire] at hval
    omega
  let polPrefix : Fin (n - m) → Bool := fun r ↦ decide (r.val = 0)
  rcases generalMcnot_cost_linear_mainCore csPrefix polPrefix lastWire hlast_not (by omega) with
    ⟨Tms, hLTms, hlenTms, hcompTms⟩
  let tms := generalMcnotPerm csPrefix polPrefix lastWire hlast_not
  let Q : Circuit n := Pe ++ Pmap ++ Tms ++ invCircuit Pmap ++ invCircuit Pe
  let q : Equiv.Perm (Fin n → Bool) := pe⁻¹ * pmap⁻¹ * tms * pmap * pe
  have hLQ_core : Q.IsOver mainCoreGateLibrary :=
    isOver_append
      (isOver_append
        (isOver_append (isOver_append hLPe hLPmap) hLTms)
        (invCircuit_isOver_mainCore hLPmap))
      (invCircuit_isOver_mainCore hLPe)
  have hLQ : Q.IsOver (mainGateLibrary n) :=
    isOver_mono (mainCoreGateLibrary_subset (by omega)) hLQ_core
  have hcompQ : ComputesPerm Q q := by
    have h1 :=
      (((hcompPe.append hcompPmap).append hcompTms).append hcompPmap.inv).append hcompPe.inv
    simpa only [q, mul_assoc] using h1
  have htms_even : ∀ t : Fin (2 ^ (m - 1)),
      tms (yVec n m (2 * t.val)) = yVec n m (2 * t.val + 1) := by
    intro t
    have hpref : ∀ r : Fin (n - m), yVec n m (2 * t.val) (csPrefix r) = polPrefix r := by
      intro r
      rw [yVec_apply, hcsPrefix_val]
      dsimp only [polPrefix]
      by_cases hr0 : r.val = 0
      · simp [hr0]
      · simp [hr0, r.isLt]
    ext s
    rw [generalMcnotPerm_apply]
    have hflip :=
      congrFun (yVec_flip_last_even (n := n) (m := m) (t := t.val) (by omega) (by omega)) s
    by_cases hsl : s = lastWire
    · subst hsl
      simpa [lastWire, hpref] using hflip
    · simpa [lastWire, hsl] using hflip
  have htms_odd : ∀ t : Fin (2 ^ (m - 1)),
      tms (yVec n m (2 * t.val + 1)) = yVec n m (2 * t.val) := by
    intro t
    have hpref : ∀ r : Fin (n - m), yVec n m (2 * t.val + 1) (csPrefix r) = polPrefix r := by
      intro r
      rw [yVec_apply, hcsPrefix_val]
      dsimp only [polPrefix]
      by_cases hr0 : r.val = 0
      · simp [hr0]
      · simp [hr0, r.isLt]
    ext s
    rw [generalMcnotPerm_apply]
    have hflip :=
      congrFun (yVec_flip_last_odd (n := n) (m := m) (t := t.val) (by omega) (by omega)) s
    by_cases hsl : s = lastWire
    · subst hsl
      simpa [lastWire, hpref] using hflip
    · simpa [lastWire, hsl] using hflip
  have htms_other : ∀ z : Fin n → Bool, (∀ j < 2 ^ m, z ≠ yVec n m j) → tms z = z := by
    intro z hnoty
    have hnotpref : ¬∀ r : Fin (n - m), z (csPrefix r) = polPrefix r := by
      intro hall
      have h0 : z ⟨0, by omega⟩ = true := by
        have hr := hall ⟨0, by omega⟩
        have hcs0 : csPrefix ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (hcsPrefix_val _)
        rw [hcs0] at hr
        simpa [polPrefix] using hr
      have hmid : ∀ s : Fin n, 0 < s.val → s.val < n - m → z s = false := by
        intro s hs0 hslt
        have hs := hall ⟨s.val, hslt⟩
        have hcss : csPrefix ⟨s.val, hslt⟩ = s := Fin.ext (hcsPrefix_val _)
        rw [hcss] at hs
        have hne0 : s.val ≠ 0 := by omega
        simpa [polPrefix, hne0] using hs
      rcases eq_yVec_of_prefix (by omega) z h0 hmid with ⟨j, hjm, hzj⟩
      exact hnoty j hjm hzj
    ext s
    rw [generalMcnotPerm_apply]
    by_cases hsl : s = lastWire
    · subst hsl; simp [hnotpref]
    · simp [hsl]
  have hqf_fix_pair : ∀ t : Fin (2 ^ (m - 1)), (q * f) (pairs t) = pairs t := by
    intro t
    change pe⁻¹ (pmap⁻¹ (tms (pmap (pe (f (pairs t)))))) = pairs t
    have ht := t.isLt
    rw [hpe_odd t]
    have h1 : pmap (stdBasisBitVec ⟨2 * t.val + 1, by omega⟩) = yVec n m (2 * t.val + 1) :=
      hpmap ⟨2 * t.val + 1, by omega⟩
    have h2 : pmap (stdBasisBitVec ⟨2 * t.val, by omega⟩) = yVec n m (2 * t.val) :=
      hpmap ⟨2 * t.val, by omega⟩
    rw [h1, htms_odd t, ← h2]
    change pe.symm (pmap.symm (pmap (stdBasisBitVec ⟨2 * t.val, by omega⟩))) = pairs t
    rw [Equiv.symm_apply_apply, ← hpe_even t, Equiv.symm_apply_apply]
  have hq_fix_unchanged : ∀ x : Fin n → Bool, x ∉ changedSet f → (q * f) x = x := by
    intro x hx
    have hfx : f x = x := by
      by_contra hne
      exact hx ((mem_changedSet_iff f x).mpr hne)
    change pe⁻¹ (pmap⁻¹ (tms (pmap (pe (f x))))) = x
    rw [hfx]
    have hnoty : ∀ j < 2 ^ m, pmap (pe x) ≠ yVec n m j := by
      intro j hjm heq
      have hje : pmap (pe x) = pmap (stdBasisBitVec ⟨j, by omega⟩) := by
        rw [heq, ← hpmap ⟨j, hjm⟩]
      have hpe_x : pe x = stdBasisBitVec ⟨j, by omega⟩ := pmap.injective hje
      by_cases heven : j % 2 = 0
      · let t : Fin (2 ^ (m - 1)) := ⟨j / 2, by omega⟩
        have hidx : (⟨2 * t.val, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (show 2 * (j / 2) = j by omega)
        have hx_eq : x = pairs t := pe.injective (by rw [hpe_x, ← hidx, ← hpe_even t])
        rw [hx_eq] at hx
        exact hx (hmem t)
      · let t : Fin (2 ^ (m - 1)) := ⟨j / 2, by omega⟩
        have hidx : (⟨2 * t.val + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (show 2 * (j / 2) + 1 = j by omega)
        have hx_eq : x = f (pairs t) := pe.injective (by rw [hpe_x, ← hidx, ← hpe_odd t])
        rw [hx_eq] at hx
        exact hx (apply_mem_changedSet (hmem t))
    rw [htms_other _ hnoty]
    change pe.symm (pmap.symm (pmap (pe x))) = x
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let img : Finset (Fin n → Bool) := Finset.univ.image pairs
  have himg_sub : img ⊆ changedSet f := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hmem t
  have himg_card : img.card = 2 ^ (m - 1) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsub : changedSet (q * f) ⊆ changedSet f \ img := by
    intro x hx
    rw [Finset.mem_sdiff]
    constructor
    · by_contra hnot
      exact (mem_changedSet_iff (q * f) x).mp hx (hq_fix_unchanged x hnot)
    · intro hxin
      rcases Finset.mem_image.mp hxin with ⟨t, _, rfl⟩
      exact (mem_changedSet_iff (q * f) (pairs t)).mp hx (hqf_fix_pair t)
  have hcard_red : (changedSet (q * f)).card + 2 ^ (m - 1) ≤ (changedSet f).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, himg_card] at h1
    have hle := Finset.card_le_card himg_sub
    rw [himg_card] at hle
    omega
  refine ⟨Q, q, hLQ, hcompQ, hcard_red, ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hn_le_q : (n : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    nlinarith
  have hm_real : (m : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h2m_n : (2 : ℝ) ^ m ≤ (n : ℝ) := by
      have : 2 ^ m ≤ n := by omega
      exact_mod_cast this
    have hlog_pow : (m : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity) h2m_n
      rwa [Real.log_pow] at h
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ))
        linarith
      rw [Real.exp_neg] at h1
      have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
        rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at h2
        linarith
      have h3 := Real.log_le_log hexp_pos hexp_le
      rwa [Real.log_exp] at h3
    nlinarith
  have h2m_m_bound : ((2 ^ m : ℕ) : ℝ) * (m : ℝ) ≤ 4 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have h2m_r : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * 2 ^ m ≤ n := by omega
      have hR : (2 : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) := log_sq_le_four_mul_of_one_le hn_ge1
    rw [mul_div_assoc', le_div_iff₀ hlog_pos]
    have hmul : (m : ℝ) * Real.log (n : ℝ) ≤ 8 * (n : ℝ) := by nlinarith
    nlinarith
  have hPmap_real : (Pmap.length : ℝ) ≤ 175 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have h1 : Pmap.length ≤ 2 ^ m * (43 * m + 6) :=
      le_trans hlenPmap (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h1R : (Pmap.length : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (43 * (m : ℝ) + 6) := by exact_mod_cast h1
    have h2m_r : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * 2 ^ m ≤ n := by omega
      have hR : (2 : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    calc (Pmap.length : ℝ)
        ≤ 43 * (((2 ^ m : ℕ) : ℝ) * (m : ℝ)) + 6 * ((2 ^ m : ℕ) : ℝ) := by linarith
      _ ≤ 43 * (4 * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) + 3 * (n : ℝ) := by linarith
      _ ≤ 43 * (4 * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) + 3 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
          linarith
      _ = 175 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by ring
  have hTms_real : (Tms.length : ℝ) ≤ 50 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
    have h1 : Tms.length ≤ 50 * n := by omega
    have h1R : (Tms.length : ℝ) ≤ 50 * (n : ℝ) := by exact_mod_cast h1
    linarith
  have hlenQ : Q.length = 2 * Pe.length + 2 * Pmap.length + Tms.length := by
    simp only [Q, List.length_append, invCircuit_length]
    omega
  rw [hlenQ]
  push_cast
  linarith

/-- **Theorem 2 (`\label{mainswap}`, `main.tex:419-478`)**: there exists a universal constant
`C > 0` such that for all `n ≥ 2` and every `n`-bit reversible function `f`, there exists an
`n`-qubit circuit over `mainGateLibrary n` of length at most `C * (2^n * n / Real.log n)`
computing a permutation `pQ` with `|S_{pQ * f}| ≤ 2^{n/2 - 1}`. -/
theorem main_swap_reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (f : Equiv.Perm (Fin n → Bool)),
        ∃ (circ : Circuit n) (pQ : Equiv.Perm (Fin n → Bool)),
          circ.IsOver (mainGateLibrary n) ∧
          ComputesPerm circ pQ ∧
          (changedSet (pQ * f)).card ≤ 2 ^ (n / 2 - 1) ∧
          (circ.length : ℝ) ≤ C * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) := by
  rcases main_swap_step with ⟨Cstep, hCstep_pos, hstep⟩
  let C : ℝ := max (8 * Cstep) 1100
  refine ⟨C, by positivity, fun n hn f ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  by_cases hn8 : 8 ≤ n
  · let m := Nat.log 2 n - 1
    have hlog3 : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hm2 : 2 ≤ m := by dsimp [m]; omega
    have h2m1_pos : (0 : ℝ) < ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
    have hn_lt_8 : (n : ℝ) ≤ 8 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hpow : 2 ^ (Nat.log 2 n + 1) = 8 * 2 ^ (m - 1) := by
        have h1 : Nat.log 2 n + 1 = (m - 1) + 3 := by dsimp [m]; omega
        rw [h1, pow_add]
        ring
      have hle : n ≤ 8 * 2 ^ (m - 1) := by omega
      exact_mod_cast hle
    have hind : ∀ s : ℕ, ∀ g : Equiv.Perm (Fin n → Bool), (changedSet g).card ≤ s →
        ∃ (circ : Circuit n) (pQ : Equiv.Perm (Fin n → Bool)),
          circ.IsOver (mainGateLibrary n) ∧
          ComputesPerm circ pQ ∧
          (changedSet (pQ * g)).card ≤ 2 ^ (n / 2 - 1) ∧
          (circ.length : ℝ) ≤
            ((s : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) * (Cstep * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro g hgs
        by_cases hdone : (changedSet g).card ≤ 2 ^ (n / 2 - 1)
        · refine ⟨[], 1, by simp [Circuit.IsOver], computesPerm_nil n, by simpa using hdone, ?_⟩
          simp only [List.length_nil, Nat.cast_zero]
          positivity
        · have hgt : 2 ^ (n / 2 - 1) < (changedSet g).card := by omega
          rcases hstep n hn8 g hgt with ⟨Q, q, hLQ, hcompQ, hred, hlenQ⟩
          change (changedSet (q * g)).card + 2 ^ (m - 1) ≤ (changedSet g).card at hred
          have hstep_pos : 0 < 2 ^ (m - 1) := Nat.pos_of_ne_zero (by positivity)
          have hlt_s : (changedSet (q * g)).card < s := by omega
          rcases ih (changedSet (q * g)).card hlt_s (q * g) le_rfl with
            ⟨C', p', hLC', hcompC', hcard', hlenC'⟩
          refine ⟨Q ++ C', p' * q, isOver_append hLQ hLC', hcompQ.append hcompC',
            by simpa [mul_assoc] using hcard', ?_⟩
          rw [List.length_append, Nat.cast_add]
          have hredR : ((changedSet (q * g)).card : ℝ) + ((2 ^ (m - 1) : ℕ) : ℝ) ≤ (s : ℝ) := by
            have : (changedSet (q * g)).card + 2 ^ (m - 1) ≤ s := by omega
            exact_mod_cast this
          have hdiv_add :
              1 + ((changedSet (q * g)).card : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ) ≤
                (s : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ) := by
            rw [one_add_div (ne_of_gt h2m1_pos)]
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2m1_pos)
          have hK_nonneg : 0 ≤ Cstep * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by positivity
          calc (Q.length : ℝ) + (C'.length : ℝ)
              ≤ 1 * (Cstep * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) +
                  (((changedSet (q * g)).card : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) *
                    (Cstep * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) := by linarith
            _ = (1 + ((changedSet (q * g)).card : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) *
                  (Cstep * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) := by ring
            _ ≤ ((s : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) *
                  (Cstep * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_right hdiv_add hK_nonneg
    have hcard_le : (changedSet f).card ≤ 2 ^ n := by
      calc (changedSet f).card
          ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    rcases hind (2 ^ n) f hcard_le with ⟨circ, pQ, hL, hcomp, hcard, hlen⟩
    refine ⟨circ, pQ, hL, hcomp, hcard, ?_⟩
    have hdiv_le : (n : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ) ≤ 8 := by
      rw [div_le_iff₀ h2m1_pos]
      exact hn_lt_8
    have h8C : 8 * Cstep ≤ C := le_max_left _ _
    calc (circ.length : ℝ)
        ≤ (((2 ^ n : ℕ) : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) *
            (Cstep * ((n : ℝ) ^ 2 / Real.log (n : ℝ))) := hlen
      _ = ((n : ℝ) / ((2 ^ (m - 1) : ℕ) : ℝ)) * Cstep *
            ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) := by push_cast; ring
      _ ≤ (8 * Cstep) * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) := by
          gcongr
      _ ≤ C * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) := by
          gcongr
  · rcases swap_reduce_changedSet f with ⟨circ, pQ, hL, hlen, hcomp, hp1⟩
    have hcard_le : (changedSet f).card ≤ 2 ^ n := by
      calc (changedSet f).card
          ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    refine ⟨circ, pQ, hL, hcomp, ?_, ?_⟩
    · rw [hp1]
      have hemp : changedSet (1 : Equiv.Perm (Fin n → Bool)) = ∅ := by
        ext x; simp [mem_changedSet_iff]
      simp [hemp]
    · have hn_lt8 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
      have hlog_le3 : Real.log (n : ℝ) ≤ 3 := by
        have h1 : Real.log (n : ℝ) ≤ Real.log (2 ^ 3 : ℝ) :=
          Real.log_le_log hn_pos (by linarith)
        rw [Real.log_pow] at h1
        have h2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        push_cast at h1
        linarith
      have hlenR : (circ.length : ℝ) ≤ (2 : ℝ) ^ n * (44 * (n : ℝ) ^ 2) := by
        have h1 : circ.length ≤ 2 ^ n * (44 * n ^ 2) :=
          le_trans hlen (Nat.mul_le_mul_right _ hcard_le)
        exact_mod_cast h1
      have h1100 : (1100 : ℝ) ≤ C := le_max_right _ _
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]
      have hbound : (2 : ℝ) ^ n * (44 * (n : ℝ) ^ 2) * Real.log (n : ℝ) ≤
          1100 * ((2 : ℝ) ^ n * (n : ℝ)) := by
        have h44 : 44 * (n : ℝ) * Real.log (n : ℝ) ≤ 1100 := by nlinarith
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        nlinarith
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) := by positivity
      nlinarith

/-! ### Theorem 1 (`\label{maintheorem}`, `main.tex:73-77, 644-650`) -/

/-- **Theorem 1 (`\label{maintheorem}` / `\label{main-theorem}`, `main.tex:73-77, 644-650`)**:
there exists a universal constant `C > 0` such that for all `n ≥ 2`, every `n`-bit reversible
function `f` can be exactly synthesized (with zero ancillary bits) over `mainGateLibrary n` using
at most `C * (2^n * n / Real.log n)` elementary gates. -/
theorem optimal_reversible_synthesis :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (f : Equiv.Perm (Fin n → Bool)),
        ∃ circ : Circuit n,
          circ.IsOver (mainGateLibrary n) ∧
          ComputesPerm circ f ∧
          (circ.length : ℝ) ≤ C * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) := by
  rcases main_swap_reduction with ⟨C2, hC2_pos, hthm2⟩
  refine ⟨C2 + 704, by linarith, fun n hn f ↦ ?_⟩
  rcases hthm2 n hn f⁻¹ with ⟨C₁, pQ, hL1, hcomp1, hcard1, hlen1⟩
  rcases swap_reduce_changedSet (pQ * f⁻¹) with ⟨C₂, pR, hL2, hlen2, hcomp2, hpR1⟩
  have hperm : pR * pQ = f := by
    have h1 : (pR * pQ) * f⁻¹ = 1 := by simpa [mul_assoc] using hpR1
    calc pR * pQ = (pR * pQ) * f⁻¹ * f := by rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = 1 * f := by rw [h1]
      _ = f := one_mul f
  refine ⟨C₁ ++ C₂, isOver_append hL1 hL2, hperm ▸ hcomp1.append hcomp2, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hrem_nat : C₂.length ≤ 2 ^ (n / 2 - 1) * (44 * n ^ 2) :=
    le_trans hlen2 (Nat.mul_le_mul_right _ hcard1)
  have hrem_real : (C₂.length : ℝ) ≤ 704 * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) := by
    have hsq := sq_le_sixteen_mul_pow_half n
    have hpow_mul : 2 ^ (n / 2 - 1) * 2 ^ (n / 2) ≤ 2 ^ n := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hprod_nat : 2 ^ (n / 2 - 1) * (44 * n ^ 2) * n ≤ 704 * (2 ^ n * n) := by
      calc 2 ^ (n / 2 - 1) * (44 * n ^ 2) * n
          ≤ 2 ^ (n / 2 - 1) * (44 * (16 * 2 ^ (n / 2))) * n := by
            gcongr
        _ = 704 * ((2 ^ (n / 2 - 1) * 2 ^ (n / 2)) * n) := by ring
        _ ≤ 704 * (2 ^ n * n) := by gcongr
    have hprod_R : (C₂.length : ℝ) * (n : ℝ) ≤ 704 * ((2 : ℝ) ^ n * (n : ℝ)) := by
      have h1 : C₂.length * n ≤ 704 * (2 ^ n * n) :=
        le_trans (Nat.mul_le_mul_right n hrem_nat) hprod_nat
      exact_mod_cast h1
    have hmul_log : (C₂.length : ℝ) * Real.log (n : ℝ) ≤ 704 * ((2 : ℝ) ^ n * (n : ℝ)) := by
      have hnn : (0 : ℝ) ≤ (C₂.length : ℝ) := by positivity
      calc (C₂.length : ℝ) * Real.log (n : ℝ)
          ≤ (C₂.length : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hlog_le_n hnn
        _ ≤ 704 * ((2 : ℝ) ^ n * (n : ℝ)) := hprod_R
    rw [mul_div_assoc', le_div_iff₀ hlog_pos]
    linarith
  rw [List.length_append, Nat.cast_add]
  calc (C₁.length : ℝ) + (C₂.length : ℝ)
      ≤ C2 * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) +
          704 * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) := by linarith
    _ = (C2 + 704) * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) := by ring

/-- Exact synthesis companion to Theorem 1 for `n ≤ 1` qubits (where `Real.log n = 0`): every
permutation on `n ≤ 1` bits is implemented in at most `1` elementary gate over `mainGateLibrary n`.
-/
theorem optimal_reversible_synthesis_le_one {n : ℕ} (hn : n ≤ 1)
    (f : Equiv.Perm (Fin n → Bool)) :
    ∃ circ : Circuit n,
      circ.IsOver (mainGateLibrary n) ∧ ComputesPerm circ f ∧ circ.length ≤ 1 := by
  interval_cases n
  · have hf : f = 1 := by
      ext x i; exact Fin.elim0 i
    exact ⟨[], by simp [Circuit.IsOver], hf ▸ computesPerm_nil 0, by norm_num⟩
  · by_cases hf0 : f (fun _ ↦ false) = (fun _ ↦ false)
    · have hf : f = 1 := by
        ext x i
        fin_cases i
        cases hx : x 0
        · have hx0 : x = fun _ ↦ false := funext fun j ↦ by fin_cases j; exact hx
          simp [hx0, hf0]
        · have hne : f x ≠ fun _ ↦ false := fun h ↦ by
            have := f.injective (h.trans hf0.symm)
            have h0 := congrFun this 0
            rw [hx] at h0
            exact Bool.noConfusion h0
          cases hfx : f x 0
          · exfalso; apply hne; ext j; fin_cases j; exact hfx
          · simp [hx, hfx]
      exact ⟨[], by simp [Circuit.IsOver], hf ▸ computesPerm_nil 1, by norm_num⟩
    · have hfn : f = notPerm 0 := by
        ext x i
        fin_cases i
        have hf0t : f (fun _ ↦ false) 0 = true := by
          cases h : f (fun _ ↦ false) 0
          · exfalso; apply hf0; ext j; fin_cases j; exact h
          · rfl
        have hf0eq : f (fun _ ↦ false) = fun _ ↦ true := funext fun j ↦ by fin_cases j; exact hf0t
        cases hx : x 0
        · have hx0 : x = fun _ ↦ false := funext fun j ↦ by fin_cases j; exact hx
          rw [hx0, hf0eq, notPerm_apply]; simp
        · have hx1 : x = fun _ ↦ true := funext fun j ↦ by fin_cases j; exact hx
          have hne : f x ≠ fun _ ↦ true := fun h ↦ by
            have := f.injective (h.trans hf0eq.symm)
            have h0 := congrFun this 0
            rw [hx] at h0
            exact Bool.noConfusion h0
          cases hfx : f x 0
          · simp [notPerm_apply, hx, hfx]
          · exfalso; apply hne; ext j; fin_cases j; exact hfx
      refine ⟨[placeNot 0], ?_, hfn ▸ computesPerm_singleton (eval_placeNot_ket 0), by norm_num⟩
      intro g hg
      rw [List.mem_singleton.mp hg, placeNot_sig]
      exact not_mem_mainGateLibrary 1

/-! ### Worked `n = 8, m = 2` Example (`main.tex:481-640`) -/

/-- Big-endian `8`-bit binary encoding of a natural number `k` (`main.tex:494-504`). -/
def natToBits8 (k : ℕ) : Fin 8 → Bool :=
  fun s ↦ Nat.testBit k (7 - s.val)

private def bits8ToNat (x : Fin 8 → Bool) : ℕ :=
  bitsToNat 8 x

private lemma bits8ToNat_lt (x : Fin 8 → Bool) : bits8ToNat x < 256 :=
  bitsToNat_lt 8 x

private lemma bits8ToNat_natToBits8 {k : ℕ} (hk : k < 256) :
    bits8ToNat (natToBits8 k) = k := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8
  · have h1 := testBit_bitsToNat 8 (natToBits8 k) ⟨7 - b, by omega⟩
    have hidx : 8 - 1 - (7 - b) = b := by omega
    rw [hidx] at h1
    simpa [bits8ToNat, natToBits8, hidx] using h1
  · rw [testBit_eq_false_of_lt_pow (m := 8) (bits8ToNat_lt _) (by omega),
      testBit_eq_false_of_lt_pow (m := 8) hk (by omega)]

private lemma natToBits8_bits8ToNat (x : Fin 8 → Bool) :
    natToBits8 (bits8ToNat x) = x := by
  ext s
  exact testBit_bitsToNat 8 x s

private def exampleFunNat (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k = 254 then 1
  else if k = 255 then 2
  else k + 2

private def exampleInvNat (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k = 1 then 254
  else if k = 2 then 255
  else k - 2

/-- The `8`-bit reversible function from the worked example (`main.tex:481-490`):
`f(0) = 0`, `f(254) = 1`, `f(255) = 2`, and `f(x) = x + 2` otherwise. -/
def workedExamplePerm : Equiv.Perm (Fin 8 → Bool) where
  toFun x := natToBits8 (exampleFunNat (bits8ToNat x))
  invFun x := natToBits8 (exampleInvNat (bits8ToNat x))
  left_inv x := by
    dsimp only
    have hx := bits8ToNat_lt x
    have hlt : exampleFunNat (bits8ToNat x) < 256 := by
      dsimp only [exampleFunNat]; split_ifs <;> omega
    rw [bits8ToNat_natToBits8 hlt]
    have hinv : exampleInvNat (exampleFunNat (bits8ToNat x)) = bits8ToNat x := by
      set k := bits8ToNat x
      by_cases h0 : k = 0
      · simp [h0, exampleFunNat, exampleInvNat]
      · by_cases h254 : k = 254
        · simp [h254, exampleFunNat, exampleInvNat]
        · by_cases h255 : k = 255
          · simp [h255, exampleFunNat, exampleInvNat]
          · simp [exampleFunNat, exampleInvNat, h0, h254, h255, show k + 2 ≠ 1 by omega]
    rw [hinv, natToBits8_bits8ToNat]
  right_inv x := by
    dsimp only
    have hx := bits8ToNat_lt x
    have hlt : exampleInvNat (bits8ToNat x) < 256 := by
      dsimp only [exampleInvNat]; split_ifs <;> omega
    rw [bits8ToNat_natToBits8 hlt]
    have hfun : exampleFunNat (exampleInvNat (bits8ToNat x)) = bits8ToNat x := by
      set k := bits8ToNat x
      by_cases h0 : k = 0
      · simp [h0, exampleFunNat, exampleInvNat]
      · by_cases h1 : k = 1
        · simp [h1, exampleFunNat, exampleInvNat]
        · by_cases h2 : k = 2
          · simp [h2, exampleFunNat, exampleInvNat]
          · simp [exampleFunNat, exampleInvNat, h0, h1, h2,
              show k - 2 ≠ 0 by omega, show k - 2 ≠ 254 by omega, show k - 2 ≠ 255 by omega]
            omega
    rw [hfun, natToBits8_bits8ToNat]

/-- **Worked Example (`main.tex:481-640`)**: on `n = 8, m = 2`, the reversible function
`workedExamplePerm` satisfies `|S_P| = 255 > 2^{8/2 - 1} = 8`, and a single iteration swapping the
pairs `(1, 3)` and `(4, 6)` produces `Q` over `mainGateLibrary 8` fixing all other states and
reducing `|S_{Q P}| = |S_P| - 2 = 253`. -/
theorem worked_example_n8 :
    (changedSet workedExamplePerm).card = 255 ∧
    ∃ (Q : Circuit 8) (q : Equiv.Perm (Fin 8 → Bool)),
      Q.IsOver (mainGateLibrary 8) ∧
      ComputesPerm Q q ∧
      q = Equiv.swap (natToBits8 1) (natToBits8 3) * Equiv.swap (natToBits8 4) (natToBits8 6) ∧
      (changedSet (q * workedExamplePerm)).card = 253 := by
  have hfix0 : workedExamplePerm (natToBits8 0) = natToBits8 0 := by
    change natToBits8 (exampleFunNat (bits8ToNat (natToBits8 0))) = natToBits8 0
    rw [bits8ToNat_natToBits8 (by norm_num)]
    rfl
  have hS_eq : changedSet workedExamplePerm = Finset.univ.erase (natToBits8 0) := by
    ext x
    rw [mem_changedSet_iff, Finset.mem_erase]
    constructor
    · intro hne
      refine ⟨fun h0 ↦ hne (by rw [h0, hfix0]), Finset.mem_univ x⟩
    · rintro ⟨hne0, _⟩ hfix
      apply hne0
      have hx := bits8ToNat_lt x
      have hlt : exampleFunNat (bits8ToNat x) < 256 := by
        dsimp only [exampleFunNat]; split_ifs <;> omega
      have hnat : exampleFunNat (bits8ToNat x) = bits8ToNat x := by
        have h := congrArg bits8ToNat hfix
        change bits8ToNat (natToBits8 (exampleFunNat (bits8ToNat x))) = bits8ToNat x at h
        rwa [bits8ToNat_natToBits8 hlt] at h
      have hx0 : bits8ToNat x = 0 := by
        dsimp only [exampleFunNat] at hnat; split_ifs at hnat <;> omega
      rw [← natToBits8_bits8ToNat x, hx0]
  have hcardP : (changedSet workedExamplePerm).card = 255 := by
    rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have h13 : natToBits8 1 ≠ natToBits8 3 := fun h ↦ by
    have := congrArg bits8ToNat h
    rw [bits8ToNat_natToBits8 (by norm_num), bits8ToNat_natToBits8 (by norm_num)] at this
    omega
  have h46 : natToBits8 4 ≠ natToBits8 6 := fun h ↦ by
    have := congrArg bits8ToNat h
    rw [bits8ToNat_natToBits8 (by norm_num), bits8ToNat_natToBits8 (by norm_num)] at this
    omega
  rcases swap_two_states_main (natToBits8 1) (natToBits8 3) h13 with ⟨C1, hL1, _, hcomp1⟩
  rcases swap_two_states_main (natToBits8 4) (natToBits8 6) h46 with ⟨C2, hL2, _, hcomp2⟩
  let q : Equiv.Perm (Fin 8 → Bool) :=
    Equiv.swap (natToBits8 1) (natToBits8 3) * Equiv.swap (natToBits8 4) (natToBits8 6)
  refine ⟨hcardP, C2 ++ C1, q, isOver_append hL2 hL1, hcomp2.append hcomp1, rfl, ?_⟩
  have hneq : ∀ a b : ℕ, a < 256 → b < 256 → a ≠ b → natToBits8 a ≠ natToBits8 b :=
    fun a b ha hb hab h ↦ hab (by
      have := congrArg bits8ToNat h
      rwa [bits8ToNat_natToBits8 ha, bits8ToNat_natToBits8 hb] at this)
  have hS_qp : changedSet (q * workedExamplePerm) =
      ((Finset.univ.erase (natToBits8 0)).erase (natToBits8 1)).erase (natToBits8 4) := by
    ext x
    rw [mem_changedSet_iff, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    have hx := bits8ToNat_lt x
    have hval : ∀ k : ℕ, k < 256 →
        workedExamplePerm (natToBits8 k) = natToBits8 (exampleFunNat k) :=
      fun k hk ↦ by
        change natToBits8 (exampleFunNat (bits8ToNat (natToBits8 k))) = _
        rw [bits8ToNat_natToBits8 hk]
    have hq0 : (q * workedExamplePerm) (natToBits8 0) = natToBits8 0 := by
      change Equiv.swap (natToBits8 1) (natToBits8 3)
        (Equiv.swap (natToBits8 4) (natToBits8 6) (workedExamplePerm (natToBits8 0))) = _
      rw [hfix0,
        Equiv.swap_apply_of_ne_of_ne (hneq 0 4 (by norm_num) (by norm_num) (by omega))
          (hneq 0 6 (by norm_num) (by norm_num) (by omega)),
        Equiv.swap_apply_of_ne_of_ne (hneq 0 1 (by norm_num) (by norm_num) (by omega))
          (hneq 0 3 (by norm_num) (by norm_num) (by omega))]
    have hq1 : (q * workedExamplePerm) (natToBits8 1) = natToBits8 1 := by
      change Equiv.swap (natToBits8 1) (natToBits8 3)
        (Equiv.swap (natToBits8 4) (natToBits8 6) (workedExamplePerm (natToBits8 1))) = _
      rw [hval 1 (by norm_num)]
      change Equiv.swap (natToBits8 1) (natToBits8 3)
        (Equiv.swap (natToBits8 4) (natToBits8 6) (natToBits8 3)) = natToBits8 1
      rw [Equiv.swap_apply_of_ne_of_ne (hneq 3 4 (by norm_num) (by norm_num) (by omega))
          (hneq 3 6 (by norm_num) (by norm_num) (by omega)),
        Equiv.swap_apply_right]
    have hq4 : (q * workedExamplePerm) (natToBits8 4) = natToBits8 4 := by
      change Equiv.swap (natToBits8 1) (natToBits8 3)
        (Equiv.swap (natToBits8 4) (natToBits8 6) (workedExamplePerm (natToBits8 4))) = _
      rw [hval 4 (by norm_num)]
      change Equiv.swap (natToBits8 1) (natToBits8 3)
        (Equiv.swap (natToBits8 4) (natToBits8 6) (natToBits8 6)) = natToBits8 4
      rw [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (hneq 4 1 (by norm_num) (by norm_num) (by omega))
          (hneq 4 3 (by norm_num) (by norm_num) (by omega))]
    constructor
    · intro hne
      refine ⟨fun h4 ↦ hne (h4 ▸ hq4), fun h1 ↦ hne (h1 ▸ hq1),
        fun h0 ↦ hne (h0 ▸ hq0), Finset.mem_univ x⟩
    · rintro ⟨hne4, hne1, hne0, _⟩ hfix
      have hk0 : bits8ToNat x ≠ 0 := fun h ↦ hne0 (by rw [← natToBits8_bits8ToNat x, h])
      have hk1 : bits8ToNat x ≠ 1 := fun h ↦ hne1 (by rw [← natToBits8_bits8ToNat x, h])
      have hk4 : bits8ToNat x ≠ 4 := fun h ↦ hne4 (by rw [← natToBits8_bits8ToNat x, h])
      set k := bits8ToNat x
      have hx_eq : x = natToBits8 k := (natToBits8_bits8ToNat x).symm
      rw [hx_eq] at hfix
      have hwk : workedExamplePerm (natToBits8 k) = natToBits8 (exampleFunNat k) := hval k hx
      have hfk_lt : exampleFunNat k < 256 := by dsimp only [exampleFunNat]; split_ifs <;> omega
      have hcase : exampleFunNat k = 1 ∨ exampleFunNat k = 3 ∨ exampleFunNat k = 4 ∨
          exampleFunNat k = 6 ∨
          (exampleFunNat k ≠ 1 ∧ exampleFunNat k ≠ 3 ∧ exampleFunNat k ≠ 4 ∧
            exampleFunNat k ≠ 6) := by omega
      rcases hcase with h | h | h | h | ⟨h1, h3, h4, h6⟩
      · have hk254 : k = 254 := by dsimp only [exampleFunNat] at h; split_ifs at h <;> omega
        rw [hk254] at hfix hwk h
        change Equiv.swap (natToBits8 1) (natToBits8 3)
          (Equiv.swap (natToBits8 4) (natToBits8 6) (workedExamplePerm (natToBits8 254))) = _
          at hfix
        rw [hwk, h,
          Equiv.swap_apply_of_ne_of_ne (hneq 1 4 (by norm_num) (by norm_num) (by omega))
            (hneq 1 6 (by norm_num) (by norm_num) (by omega)),
          Equiv.swap_apply_left] at hfix
        exact hneq 3 254 (by norm_num) (by norm_num) (by omega) hfix
      · have : k = 1 := by dsimp only [exampleFunNat] at h; split_ifs at h <;> omega
        exact hk1 this
      · have hk2 : k = 2 := by dsimp only [exampleFunNat] at h; split_ifs at h <;> omega
        rw [hk2] at hfix hwk h
        change Equiv.swap (natToBits8 1) (natToBits8 3)
          (Equiv.swap (natToBits8 4) (natToBits8 6) (workedExamplePerm (natToBits8 2))) = _
          at hfix
        rw [hwk, h, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (hneq 6 1 (by norm_num) (by norm_num) (by omega))
            (hneq 6 3 (by norm_num) (by norm_num) (by omega))] at hfix
        exact hneq 6 2 (by norm_num) (by norm_num) (by omega) hfix
      · have : k = 4 := by dsimp only [exampleFunNat] at h; split_ifs at h <;> omega
        exact hk4 this
      · change Equiv.swap (natToBits8 1) (natToBits8 3)
          (Equiv.swap (natToBits8 4) (natToBits8 6) (workedExamplePerm (natToBits8 k))) = _
          at hfix
        rw [hwk,
          Equiv.swap_apply_of_ne_of_ne (hneq _ 4 hfk_lt (by norm_num) h4)
            (hneq _ 6 hfk_lt (by norm_num) h6),
          Equiv.swap_apply_of_ne_of_ne (hneq _ 1 hfk_lt (by norm_num) h1)
            (hneq _ 3 hfk_lt (by norm_num) h3)] at hfix
        have heq_n := congrArg bits8ToNat hfix
        rw [bits8ToNat_natToBits8 hfk_lt, bits8ToNat_natToBits8 hx] at heq_n
        dsimp only [exampleFunNat] at heq_n
        split_ifs at heq_n <;> omega
  rw [hS_qp]
  have h1mem : natToBits8 1 ∈ Finset.univ.erase (natToBits8 0) :=
    Finset.mem_erase.mpr ⟨hneq 1 0 (by norm_num) (by norm_num) (by omega), Finset.mem_univ _⟩
  have h4mem : natToBits8 4 ∈ (Finset.univ.erase (natToBits8 0)).erase (natToBits8 1) :=
    Finset.mem_erase.mpr ⟨hneq 4 1 (by norm_num) (by norm_num) (by omega),
      Finset.mem_erase.mpr ⟨hneq 4 0 (by norm_num) (by norm_num) (by omega), Finset.mem_univ _⟩⟩
  rw [Finset.card_erase_of_mem h4mem, Finset.card_erase_of_mem h1mem,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp

end

end Papers.arxiv_2302_06074
