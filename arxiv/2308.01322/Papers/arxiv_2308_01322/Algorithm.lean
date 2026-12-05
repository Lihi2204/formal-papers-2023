module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Li, J. Deka, K. Deka, D. Li, "An
   Algorithm for the Constrained Longest Common Subsequence and Substring Problem",
   arXiv:2308.01322, https://arxiv.org/abs/2308.01322. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2308_01322.Recursions

/-!
# Section 3 Dynamic Programming Algorithm, Correctness, and Complexity (`arXiv:2308.01322`)

Formalization of Section 3 (`main.tex:237-283`) of R. Li, J. Deka, K. Deka, and D. Li,
*An Algorithm for the Constrained Longest Common Subsequence and Substring Problem*
(`arXiv:2308.01322`), incorporating the sharp repairs for Claim 2 Case 5 (`main.tex:130, 191,
264-273`) and the boundary condition `i < k ∨ j < k` (`main.tex:243`).

## Main definitions

- `Papers.arxiv_2308_01322.dpCell`: repaired 3D DP recurrence in `WithBot ℕ`.
- `Papers.arxiv_2308_01322.dpCellInt`: finite-sentinel integer 3D DP (`-C` with `C > max m n`,
  modeling `main.tex:243-244`).
- `Papers.arxiv_2308_01322.unrepairedDPCell` and `Papers.arxiv_2308_01322.unrepairedLtRDPCell`:
  literal unrepaired variants used to state concrete failure counterexamples.
- `Papers.arxiv_2308_01322.buildDPTableTimeM`: bottom-up `O((m+1)(n+1)(r+1))` 3D `Array` DP
  table constructor instrumented with `Cslib.Algorithms.Lean.TimeM ℕ`.
- `Papers.arxiv_2308_01322.clcsSeqSStrTimeM` and `Papers.arxiv_2308_01322.clcsSeqSStr`:
  complete sound and complete CLCSSeqSStr solver returning `Option (List α)`.
- `Papers.arxiv_2308_01322.clcsSeqSStrLoop`: the paper's `maxLength = 0, lastIndexOnY = n`
  reconstruction loop (`main.tex:276-280`) over the repaired DP table.
- `Papers.arxiv_2308_01322.tableCellCount`: exact total cell count stored in the 3D array.

## Main results

- `dpCell_eq_optSuffixLen`: exact agreement of the repaired 3D recurrence with `optSuffixLen`.
- `dpCellInt_eq_of_optSuffixLen_coe` and `dpCellInt_neg_of_optSuffixLen_bot`: exact soundness of
  the finite-sentinel `-C` representation for any `C > max m n` (`main.tex:243-244`).
- `unrepairedDP_fails_counterexample`, `unrepairedDP_infeasible_counterexample`, and
  `unrepairedLtRDP_fails_counterexample`: concrete disproofs showing why both source repairs are
  necessary for algorithm correctness.
- `clcsSeqSStr_isSome_iff` and `clcsSeqSStr_spec`: full soundness and completeness of the
  bottom-up 3D DP algorithm.
- `clcsSeqSStrLoop_spec`: correctness of the paper's `maxLength`/`lastIndexOnY` loop whenever a
  solution exists (`main.tex:275-280`).
- `clcsSeqSStrTimeM_time_le`, `clcsSeqSStrTimeM_time_le_mnr`, `clcsSeqSStrTimeM_time_bigO`,
  and `tableCellCount_buildDPTable`: exact `O((m+1)(n+1)(r+1))` (and `O(mnr)` for `m, n, r ≥ 1`)
  time and space complexity bounds (`main.tex:282`).
- Concrete non-degenerate intended-domain witnesses covering all 5 cases of Claim 2, infeasible
  instances, and the empty-constraint `P = []` reduction to LCSSeqSStr.
-/

public section

namespace Papers.arxiv_2308_01322

open Cslib.Algorithms.Lean

universe u

variable {α : Type u}

private theorem array_getD_eq_getElem {β : Type*} (a : Array β) (i : ℕ) (d : β)
    (hi : i < a.size) : a.getD i d = a[i]'hi := by
  simp [Array.getD, hi]

/-! ### Repaired 3D DP Recurrence in `WithBot ℕ` -/

/-- Repaired 3D dynamic-programming cell `M[i][j][k]` in `WithBot ℕ` (`main.tex:247-273` with
Case 5 unified into the `x_i ≠ y_j` transition). -/
def dpCell [DecidableEq α] (X Y P : List α) : ℕ → ℕ → ℕ → WithBot ℕ
  | 0, _, 0 => (0 : ℕ)
  | _, 0, 0 => (0 : ℕ)
  | 0, _, _ + 1 => ⊥
  | _, 0, _ + 1 => ⊥
  | i + 1, j + 1, 0 =>
    if h : i < X.length ∧ j < Y.length then
      if X[i]'h.1 = Y[j]'h.2 then dpCell X Y P i j 0 + 1
      else dpCell X Y P i (j + 1) 0
    else ⊥
  | i + 1, j + 1, k + 1 =>
    if h : i < X.length ∧ j < Y.length ∧ k < P.length then
      if X[i]'h.1 = Y[j]'h.2.1 then
        if Y[j]'h.2.1 = P[k]'h.2.2 then dpCell X Y P i j k + 1
        else dpCell X Y P i j (k + 1) + 1
      else dpCell X Y P i (j + 1) (k + 1)
    else ⊥

/-- Exact correctness of `dpCell`: for all `i ≤ X.length`, `j ≤ Y.length`, and `k ≤ P.length`,
`dpCell X Y P i j k` equals the semantic optimum `optSuffixLen X Y P i j k`. -/
theorem dpCell_eq_optSuffixLen [DecidableEq α] (X Y P : List α) :
    ∀ (i j k : ℕ), i ≤ X.length → j ≤ Y.length → k ≤ P.length →
      dpCell X Y P i j k = optSuffixLen X Y P i j k
  | 0, j, 0, _, _, _ => by
    simp only [dpCell]
    exact (optSuffixLen_zero_left_zero X Y P j).symm
  | i + 1, 0, 0, _, _, _ => by
    simp only [dpCell]
    exact (optSuffixLen_zero_right_zero X Y P (i + 1)).symm
  | 0, j, k + 1, _, _, hkr => by
    simp only [dpCell]
    exact (optSuffixLen_zero_left_pos X Y P j (Nat.succ_pos k) hkr).symm
  | i + 1, 0, k + 1, _, _, hkr => by
    simp only [dpCell]
    exact (optSuffixLen_zero_right_pos X Y P (i + 1) (Nat.succ_pos k) hkr).symm
  | i + 1, j + 1, 0, him, hjn, _ => by
    have hi : i < X.length := Nat.lt_of_succ_le him
    have hj : j < Y.length := Nat.lt_of_succ_le hjn
    simp only [dpCell, hi, hj, and_self, ↓reduceDIte]
    split_ifs with hxy
    · rw [dpCell_eq_optSuffixLen X Y P i j 0 (Nat.le_of_lt hi) (Nat.le_of_lt hj) (Nat.zero_le _)]
      exact (optSuffixLen_k_zero_eq X Y P (Nat.succ_pos i) him (Nat.succ_pos j) hjn hxy).symm
    · rw [dpCell_eq_optSuffixLen X Y P i (j + 1) 0 (Nat.le_of_lt hi) hjn (Nat.zero_le _)]
      exact (optSuffixLen_k_zero_ne X Y P (Nat.succ_pos i) him (Nat.succ_pos j) hjn hxy).symm
  | i + 1, j + 1, k + 1, him, hjn, hkr => by
    have hi : i < X.length := Nat.lt_of_succ_le him
    have hj : j < Y.length := Nat.lt_of_succ_le hjn
    have hk : k < P.length := Nat.lt_of_succ_le hkr
    simp only [dpCell, hi, hj, hk, and_self, ↓reduceDIte]
    split_ifs with hxy hyp
    · rw [dpCell_eq_optSuffixLen X Y P i j k (Nat.le_of_lt hi) (Nat.le_of_lt hj)
        (Nat.le_of_lt hk)]
      exact (optSuffixLen_case1 X Y P (Nat.succ_pos i) him (Nat.succ_pos j) hjn
        (Nat.succ_pos k) hkr hxy hyp).symm
    · rw [dpCell_eq_optSuffixLen X Y P i j (k + 1) (Nat.le_of_lt hi) (Nat.le_of_lt hj) hkr]
      exact (optSuffixLen_case2 X Y P (Nat.succ_pos i) him (Nat.succ_pos j) hjn
        (Nat.succ_pos k) hkr hxy hyp).symm
    · rw [dpCell_eq_optSuffixLen X Y P i (j + 1) (k + 1) (Nat.le_of_lt hi) hjn hkr]
      exact (optSuffixLen_ne X Y P (Nat.succ_pos i) him (Nat.succ_pos j) hjn
        (Nat.succ_pos k) hkr hxy).symm

/-! ### Finite-Sentinel Integer DP Verification (`main.tex:243-244`) -/

/-- Integer-valued 3D DP table modeling Section 3's finite sentinel `-∞ = -C` (`main.tex:243-244`),
where `C > max(|X|, |Y|)`. -/
def dpCellInt [DecidableEq α] (X Y P : List α) (C : ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, 0 => 0
  | _, 0, 0 => 0
  | 0, _, _ + 1 => -C
  | _, 0, _ + 1 => -C
  | i + 1, j + 1, 0 =>
    if h : i < X.length ∧ j < Y.length then
      if X[i]'h.1 = Y[j]'h.2 then dpCellInt X Y P C i j 0 + 1
      else dpCellInt X Y P C i (j + 1) 0
    else -C
  | i + 1, j + 1, k + 1 =>
    if h : i < X.length ∧ j < Y.length ∧ k < P.length then
      if X[i]'h.1 = Y[j]'h.2.1 then
        if Y[j]'h.2.1 = P[k]'h.2.2 then dpCellInt X Y P C i j k + 1
        else dpCellInt X Y P C i j (k + 1) + 1
      else dpCellInt X Y P C i (j + 1) (k + 1)
    else -C

/-- Joint invariant relating `dpCellInt` to `dpCell`: feasible entries equal their exact integer
lengths, while infeasible entries stay bounded above by `-C + min i j`. -/
theorem dpCellInt_spec [DecidableEq α] (X Y P : List α) (C : ℤ) :
    ∀ (i j k : ℕ), i ≤ X.length → j ≤ Y.length → k ≤ P.length →
      (∀ L : ℕ, dpCell X Y P i j k = (L : WithBot ℕ) → dpCellInt X Y P C i j k = (L : ℤ)) ∧
      (dpCell X Y P i j k = ⊥ → dpCellInt X Y P C i j k ≤ -C + (min i j : ℤ))
  | 0, j, 0, _, _, _ => by
    simp only [dpCell, dpCellInt]
    refine ⟨fun L hL ↦ ?_, fun hbot ↦ absurd hbot WithBot.coe_ne_bot⟩
    have h0 : (0 : ℕ) = L := WithBot.coe_injective hL
    subst h0
    rfl
  | i + 1, 0, 0, _, _, _ => by
    simp only [dpCell, dpCellInt]
    refine ⟨fun L hL ↦ ?_, fun hbot ↦ absurd hbot WithBot.coe_ne_bot⟩
    have h0 : (0 : ℕ) = L := WithBot.coe_injective hL
    subst h0
    rfl
  | 0, j, k + 1, _, _, _ => by
    simp only [dpCell, dpCellInt]
    refine ⟨fun L hL ↦ absurd hL WithBot.bot_ne_coe, fun _ ↦ ?_⟩
    simp
  | i + 1, 0, k + 1, _, _, _ => by
    simp only [dpCell, dpCellInt]
    refine ⟨fun L hL ↦ absurd hL WithBot.bot_ne_coe, fun _ ↦ ?_⟩
    omega
  | i + 1, j + 1, 0, him, hjn, _ => by
    have hi : i < X.length := Nat.lt_of_succ_le him
    have hj : j < Y.length := Nat.lt_of_succ_le hjn
    simp only [dpCell, dpCellInt, hi, hj, and_self, ↓reduceDIte]
    split_ifs with hxy
    · have ih := dpCellInt_spec X Y P C i j 0 (Nat.le_of_lt hi) (Nat.le_of_lt hj) (Nat.zero_le _)
      refine ⟨fun L hL ↦ ?_, fun hbot ↦ ?_⟩
      · cases hprev : dpCell X Y P i j 0 with
        | bot =>
          rw [hprev, WithBot.bot_add] at hL
          exact absurd hL WithBot.bot_ne_coe
        | coe a =>
          rw [hprev] at hL
          have hL' : ((a + 1 : ℕ) : WithBot ℕ) = (L : WithBot ℕ) := hL
          have hEq : a + 1 = L := WithBot.coe_injective hL'
          rw [ih.1 a hprev, ← hEq]
          omega
      · cases hprev : dpCell X Y P i j 0 with
        | bot =>
          have hle := ih.2 hprev
          omega
        | coe a =>
          rw [hprev] at hbot
          have hbot' : ((a + 1 : ℕ) : WithBot ℕ) = ⊥ := hbot
          exact absurd hbot' WithBot.coe_ne_bot
    · have ih := dpCellInt_spec X Y P C i (j + 1) 0 (Nat.le_of_lt hi) hjn (Nat.zero_le _)
      refine ⟨ih.1, fun hbot ↦ ?_⟩
      have hle := ih.2 hbot
      omega
  | i + 1, j + 1, k + 1, him, hjn, hkr => by
    have hi : i < X.length := Nat.lt_of_succ_le him
    have hj : j < Y.length := Nat.lt_of_succ_le hjn
    have hk : k < P.length := Nat.lt_of_succ_le hkr
    simp only [dpCell, dpCellInt, hi, hj, hk, and_self, ↓reduceDIte]
    split_ifs with hxy hyp
    · have ih := dpCellInt_spec X Y P C i j k (Nat.le_of_lt hi) (Nat.le_of_lt hj) (Nat.le_of_lt hk)
      refine ⟨fun L hL ↦ ?_, fun hbot ↦ ?_⟩
      · cases hprev : dpCell X Y P i j k with
        | bot =>
          rw [hprev, WithBot.bot_add] at hL
          exact absurd hL WithBot.bot_ne_coe
        | coe a =>
          rw [hprev] at hL
          have hL' : ((a + 1 : ℕ) : WithBot ℕ) = (L : WithBot ℕ) := hL
          have hEq : a + 1 = L := WithBot.coe_injective hL'
          rw [ih.1 a hprev, ← hEq]
          omega
      · cases hprev : dpCell X Y P i j k with
        | bot =>
          have hle := ih.2 hprev
          omega
        | coe a =>
          rw [hprev] at hbot
          have hbot' : ((a + 1 : ℕ) : WithBot ℕ) = ⊥ := hbot
          exact absurd hbot' WithBot.coe_ne_bot
    · have ih := dpCellInt_spec X Y P C i j (k + 1) (Nat.le_of_lt hi) (Nat.le_of_lt hj) hkr
      refine ⟨fun L hL ↦ ?_, fun hbot ↦ ?_⟩
      · cases hprev : dpCell X Y P i j (k + 1) with
        | bot =>
          rw [hprev, WithBot.bot_add] at hL
          exact absurd hL WithBot.bot_ne_coe
        | coe a =>
          rw [hprev] at hL
          have hL' : ((a + 1 : ℕ) : WithBot ℕ) = (L : WithBot ℕ) := hL
          have hEq : a + 1 = L := WithBot.coe_injective hL'
          rw [ih.1 a hprev, ← hEq]
          omega
      · cases hprev : dpCell X Y P i j (k + 1) with
        | bot =>
          have hle := ih.2 hprev
          omega
        | coe a =>
          rw [hprev] at hbot
          have hbot' : ((a + 1 : ℕ) : WithBot ℕ) = ⊥ := hbot
          exact absurd hbot' WithBot.coe_ne_bot
    · have ih := dpCellInt_spec X Y P C i (j + 1) (k + 1) (Nat.le_of_lt hi) hjn hkr
      refine ⟨ih.1, fun hbot ↦ ?_⟩
      have hle := ih.2 hbot
      omega

/-- Whenever a valid optimal suffix of length `L` exists for `(i, j, k)`, the finite-sentinel
integer table computes the exact integer `L`. -/
theorem dpCellInt_eq_of_optSuffixLen_coe [DecidableEq α] (X Y P : List α) (C : ℤ)
    {i j k L : ℕ} (him : i ≤ X.length) (hjn : j ≤ Y.length) (hkr : k ≤ P.length)
    (hopt : optSuffixLen X Y P i j k = (L : WithBot ℕ)) :
    dpCellInt X Y P C i j k = (L : ℤ) := by
  have hdp : dpCell X Y P i j k = (L : WithBot ℕ) :=
    (dpCell_eq_optSuffixLen X Y P i j k him hjn hkr).trans hopt
  exact (dpCellInt_spec X Y P C i j k him hjn hkr).1 L hdp

/-- Soundness of the sentinel choice `C > max(|X|, |Y|)` (`main.tex:243-244`): every infeasible
cell in `dpCellInt` remains strictly negative, so it can never be mistaken for a valid length. -/
theorem dpCellInt_neg_of_optSuffixLen_bot [DecidableEq α] (X Y P : List α) {C : ℤ}
    (hC : (max X.length Y.length : ℤ) < C)
    {i j k : ℕ} (him : i ≤ X.length) (hjn : j ≤ Y.length) (hkr : k ≤ P.length)
    (hbot : optSuffixLen X Y P i j k = ⊥) :
    dpCellInt X Y P C i j k < 0 := by
  have hdp : dpCell X Y P i j k = ⊥ :=
    (dpCell_eq_optSuffixLen X Y P i j k him hjn hkr).trans hbot
  have hle := (dpCellInt_spec X Y P C i j k him hjn hkr).2 hdp
  omega

/-! ### Unrepaired Algorithm Counterexamples (`main.tex:191, 243, 264-273`) -/

/-- Literal unrepaired Section 3 DP recurrence (`main.tex:264-273`) that omits Case 5
(`x_i ≠ y_j`, `x_i = p_k`, `y_j ≠ p_k`), leaving any Case 5 cell at a default value `d`
(such as `⊥` for `-∞` or `(0 : ℕ)` for zero-initialized arrays). -/
def unrepairedDPCell [DecidableEq α] (d : WithBot ℕ) (X Y P : List α) : ℕ → ℕ → ℕ → WithBot ℕ
  | 0, _, 0 => (0 : ℕ)
  | _, 0, 0 => (0 : ℕ)
  | 0, _, _ + 1 => ⊥
  | _, 0, _ + 1 => ⊥
  | i + 1, j + 1, 0 =>
    if h : i < X.length ∧ j < Y.length then
      if X[i]'h.1 = Y[j]'h.2 then unrepairedDPCell d X Y P i j 0 + 1
      else unrepairedDPCell d X Y P i (j + 1) 0
    else ⊥
  | i + 1, j + 1, k + 1 =>
    if h : i < X.length ∧ j < Y.length ∧ k < P.length then
      if X[i]'h.1 = Y[j]'h.2.1 then
        if Y[j]'h.2.1 = P[k]'h.2.2 then unrepairedDPCell d X Y P i j k + 1
        else unrepairedDPCell d X Y P i j (k + 1) + 1
      else if X[i]'h.1 ≠ P[k]'h.2.2 then
        unrepairedDPCell d X Y P i (j + 1) (k + 1)
      else
        d
    else ⊥

private theorem finset_sup_Icc_prod_le {m n : ℕ} {f : ℕ × ℕ → WithBot ℕ} {a : WithBot ℕ}
    (h : ∀ i ≤ m, ∀ j ≤ n, f (i, j) ≤ a) :
    (Finset.Icc 0 m ×ˢ Finset.Icc 0 n).sup f ≤ a := by
  refine Finset.sup_le fun p hp ↦ ?_
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  exact h p.1 (Finset.mem_Icc.mp h1).2 p.2 (Finset.mem_Icc.mp h2).2

private theorem forall_le_succ_iff {P : ℕ → Prop} {m : ℕ} :
    (∀ i ≤ m + 1, P i) ↔ P (m + 1) ∧ ∀ i ≤ m, P i := by
  constructor
  · intro h
    exact ⟨h (m + 1) le_rfl, fun i hi ↦ h i (Nat.le_succ_of_le hi)⟩
  · rintro ⟨hm, h⟩ i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact hm
    · exact h i (Nat.lt_succ_iff.mp hlt)

/-- **Counterexample showing omission of Case 5 breaks Section 3's algorithm**:
On `X = [0, 1, 0, 2]`, `Y = [0, 1, 2]`, `P = [0]`, the unique optimal CLCSSeqSStr solution is
`[0, 1, 2]` of length `3`. Yet whether Case 5 defaults to `⊥` (`-∞`) or `(0 : ℕ)`, the unrepaired
table's maximum over all `(i, j)` is `2 ≠ 3`. -/
theorem unrepairedDP_fails_counterexample :
    let X : List (Fin 3) := [0, 1, 0, 2]
    let Y : List (Fin 3) := [0, 1, 2]
    let P : List (Fin 3) := [0]
    IsOptimalCLCSSeqSStr X Y P [0, 1, 2] ∧
    (Finset.Icc 0 X.length ×ˢ Finset.Icc 0 Y.length).sup
      (fun p ↦ unrepairedDPCell ⊥ X Y P p.1 p.2 P.length) = (2 : ℕ) ∧
    (Finset.Icc 0 X.length ×ˢ Finset.Icc 0 Y.length).sup
      (fun p ↦ unrepairedDPCell (0 : ℕ) X Y P p.1 p.2 P.length) = (2 : ℕ) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun Z hZ ↦ hZ.length_le_right⟩, ?_, ?_⟩
  · exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 1 (List.Sublist.cons 0
      (List.Sublist.refl _)))
  · exact List.infix_refl _
  · exact List.Sublist.cons_cons 0 (List.nil_sublist _)
  · apply le_antisymm
    · refine finset_sup_Icc_prod_le ?_
      simp only [List.length_cons, List.length_nil, forall_le_succ_iff, Nat.le_zero,
        forall_eq]
      decide
    · have hmem : (2, 2) ∈ Finset.Icc 0 ([0, 1, 0, 2] : List (Fin 3)).length ×ˢ
          Finset.Icc 0 ([0, 1, 2] : List (Fin 3)).length := by decide
      have hval : unrepairedDPCell ⊥ ([0, 1, 0, 2] : List (Fin 3)) [0, 1, 2] [0] 2 2 1 =
          (2 : ℕ) := by decide
      exact hval ▸ Finset.le_sup
        (f := fun p : ℕ × ℕ ↦ unrepairedDPCell ⊥ ([0, 1, 0, 2] : List (Fin 3))
          [0, 1, 2] [0] p.1 p.2 1) hmem
  · apply le_antisymm
    · refine finset_sup_Icc_prod_le ?_
      simp only [List.length_cons, List.length_nil, forall_le_succ_iff, Nat.le_zero,
        forall_eq]
      decide
    · have hmem : (2, 2) ∈ Finset.Icc 0 ([0, 1, 0, 2] : List (Fin 3)).length ×ˢ
          Finset.Icc 0 ([0, 1, 2] : List (Fin 3)).length := by decide
      have hval : unrepairedDPCell (0 : ℕ) ([0, 1, 0, 2] : List (Fin 3)) [0, 1, 2] [0] 2 2 1 =
          (2 : ℕ) := by decide
      exact hval ▸ Finset.le_sup
        (f := fun p : ℕ × ℕ ↦ unrepairedDPCell (0 : ℕ) ([0, 1, 0, 2] : List (Fin 3))
          [0, 1, 2] [0] p.1 p.2 1) hmem

/-- **Infeasibility false-negative counterexample for omitted Case 5**:
On `X = [0, 1, 0, 2]`, `Y = [0, 1, 2]`, `P = [0, 2]`, `[0, 1, 2]` is optimal of length `3`, yet
leaving Case 5 at `⊥` causes the unrepaired table's maximum at `k = 2` to be `⊥`. -/
theorem unrepairedDP_infeasible_counterexample :
    let X : List (Fin 3) := [0, 1, 0, 2]
    let Y : List (Fin 3) := [0, 1, 2]
    let P : List (Fin 3) := [0, 2]
    IsOptimalCLCSSeqSStr X Y P [0, 1, 2] ∧
    (Finset.Icc 0 X.length ×ˢ Finset.Icc 0 Y.length).sup
      (fun p ↦ unrepairedDPCell ⊥ X Y P p.1 p.2 P.length) = ⊥ := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun Z hZ ↦ hZ.length_le_right⟩, ?_⟩
  · exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 1 (List.Sublist.cons 0
      (List.Sublist.refl _)))
  · exact List.infix_refl _
  · exact List.Sublist.cons_cons 0 (List.Sublist.cons 1 (List.Sublist.cons_cons 2
      (List.nil_sublist _)))
  · apply le_antisymm _ bot_le
    refine finset_sup_Icc_prod_le ?_
    simp only [List.length_cons, List.length_nil, forall_le_succ_iff, Nat.le_zero, forall_eq]
    decide

/-- Literal DP variant applying the `main.tex:243` condition (`i < P.length ∨ j < P.length → ⊥`)
before transitions. -/
def unrepairedLtRDPCell [DecidableEq α] (X Y P : List α) : ℕ → ℕ → ℕ → WithBot ℕ
  | i, j, k =>
    if i < P.length ∨ j < P.length then ⊥
    else match i, j, k with
      | 0, _, 0 => (0 : ℕ)
      | _, 0, 0 => (0 : ℕ)
      | 0, _, _ + 1 => ⊥
      | _, 0, _ + 1 => ⊥
      | i' + 1, j' + 1, 0 =>
        if h : i' < X.length ∧ j' < Y.length then
          if X[i']'h.1 = Y[j']'h.2 then unrepairedLtRDPCell X Y P i' j' 0 + 1
          else unrepairedLtRDPCell X Y P i' (j' + 1) 0
        else ⊥
      | i' + 1, j' + 1, k' + 1 =>
        if h : i' < X.length ∧ j' < Y.length ∧ k' < P.length then
          if X[i']'h.1 = Y[j']'h.2.1 then
            if Y[j']'h.2.1 = P[k']'h.2.2 then unrepairedLtRDPCell X Y P i' j' k' + 1
            else unrepairedLtRDPCell X Y P i' j' (k' + 1) + 1
          else unrepairedLtRDPCell X Y P i' (j' + 1) (k' + 1)
        else ⊥

/-- **Counterexample showing the literal `i < r ∨ j < r` rule (`main.tex:243`) breaks the DP**:
On `X = Y = P = [0, 1]`, `[0, 1]` is optimal of length `2`, yet forcing `M[i][j][k] = -∞` for
`i < r ∨ j < r` sets `M[1][1][1] = ⊥` and therefore makes the entire `k = 2` slice `⊥`. -/
theorem unrepairedLtRDP_fails_counterexample :
    let X : List (Fin 2) := [0, 1]
    IsOptimalCLCSSeqSStr X X X X ∧
    (Finset.Icc 0 X.length ×ˢ Finset.Icc 0 X.length).sup
      (fun p ↦ unrepairedLtRDPCell X X X p.1 p.2 X.length) = ⊥ := by
  refine ⟨⟨⟨List.Sublist.refl _, List.infix_refl _, List.Sublist.refl _⟩,
    fun _ hZ ↦ hZ.length_le_right⟩, ?_⟩
  apply le_antisymm _ bot_le
  refine finset_sup_Icc_prod_le ?_
  simp only [List.length_cons, List.length_nil, forall_le_succ_iff, Nat.le_zero, forall_eq]
  decide

/-! ### Bottom-Up 3D `Array` DP and `TimeM ℕ` Instrumentation -/

/-- Fill an `Array` of length `len` by evaluating `f idx` for `0 ≤ idx < len`, charging `1` tick
per cell in `Cslib.Algorithms.Lean.TimeM ℕ`. -/
def fillArrayTimeM {β : Type*} : (len : ℕ) → ((i : ℕ) → i < len → β) → TimeM ℕ (Array β)
  | 0, _ => pure #[]
  | len + 1, f => do
    let arr ← fillArrayTimeM len (fun i hi ↦ f i (Nat.lt_succ_of_lt hi))
    TimeM.tick 1
    pure (arr.push (f len (Nat.lt_succ_self len)))

private theorem fillArrayTimeM_time {β : Type*} :
    ∀ (len : ℕ) (f : (i : ℕ) → i < len → β), (fillArrayTimeM len f).time = len
  | 0, _ => rfl
  | len + 1, f => by
    simp only [fillArrayTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [fillArrayTimeM_time len]

private theorem fillArrayTimeM_size {β : Type*} :
    ∀ (len : ℕ) (f : (i : ℕ) → i < len → β), (fillArrayTimeM len f).ret.size = len
  | 0, _ => rfl
  | len + 1, f => by
    simp only [fillArrayTimeM, TimeM.ret_bind, TimeM.ret_pure, Array.size_push]
    rw [fillArrayTimeM_size len]

private theorem fillArrayTimeM_getElem {β : Type*} :
    ∀ (len : ℕ) (f : (i : ℕ) → i < len → β) (i : ℕ) (hi : i < (fillArrayTimeM len f).ret.size),
      (fillArrayTimeM len f).ret[i]'hi = f i (by rwa [fillArrayTimeM_size] at hi)
  | 0, _, i, hi => by
    simp only [fillArrayTimeM, TimeM.ret_pure, Array.size_empty] at hi
    omega
  | len + 1, f, i, hi => by
    have hlt : i < len + 1 := by rwa [fillArrayTimeM_size] at hi
    simp only [fillArrayTimeM, TimeM.ret_bind, TimeM.ret_pure]
    rw [Array.getElem_push]
    split_ifs with h
    · have h' : i < (fillArrayTimeM len (fun i hi ↦ f i (Nat.lt_succ_of_lt hi))).ret.size := h
      exact fillArrayTimeM_getElem len (fun i hi ↦ f i (Nat.lt_succ_of_lt hi)) i h'
    · have hsize := fillArrayTimeM_size len (fun i hi ↦ f i (Nat.lt_succ_of_lt hi))
      have hiEq : i = len := by omega
      subst hiEq
      rfl

/-- Iteratively build an `Array` of `steps + 1` states starting from `init`, computing layer
`t + 1` from layer `t` via `step t prev` inside `TimeM ℕ`. -/
def iterateArrayTimeM {β : Type*} (steps : ℕ) (init : TimeM ℕ β)
    (step : (t : ℕ) → t < steps → β → TimeM ℕ β) :
    (k : ℕ) → k ≤ steps → TimeM ℕ (Array β)
  | 0, _ => do
    let x₀ ← init
    pure #[x₀]
  | k + 1, hk => do
    let arr ← iterateArrayTimeM steps init step k (Nat.le_of_succ_le hk)
    let x ← step k hk (arr.getD k init.ret)
    pure (arr.push x)

private theorem iterateArrayTimeM_size {β : Type*} (steps : ℕ) (init : TimeM ℕ β)
    (step : (t : ℕ) → t < steps → β → TimeM ℕ β) :
    ∀ (k : ℕ) (hk : k ≤ steps), (iterateArrayTimeM steps init step k hk).ret.size = k + 1
  | 0, _ => by simp [iterateArrayTimeM]
  | k + 1, hk => by
    simp only [iterateArrayTimeM, TimeM.ret_bind, TimeM.ret_pure, Array.size_push]
    rw [iterateArrayTimeM_size steps init step k (Nat.le_of_succ_le hk)]

private theorem iterateArrayTimeM_time_of_const {β : Type*} (steps c : ℕ) (init : TimeM ℕ β)
    (step : (t : ℕ) → t < steps → β → TimeM ℕ β)
    (hinit : init.time = c) (hstep : ∀ t ht x, (step t ht x).time = c) :
    ∀ (k : ℕ) (hk : k ≤ steps), (iterateArrayTimeM steps init step k hk).time = (k + 1) * c
  | 0, _ => by
    simp only [iterateArrayTimeM, TimeM.time_bind, TimeM.time_pure, add_zero, hinit, zero_add,
      one_mul]
  | k + 1, hk => by
    simp only [iterateArrayTimeM, TimeM.time_bind, TimeM.time_pure, add_zero]
    rw [iterateArrayTimeM_time_of_const steps c init step hinit hstep k (Nat.le_of_succ_le hk),
      hstep]
    simp only [Nat.add_mul, one_mul]

private theorem iterateArrayTimeM_getElem_zero {β : Type*} (steps : ℕ) (init : TimeM ℕ β)
    (step : (t : ℕ) → t < steps → β → TimeM ℕ β) :
    ∀ (k : ℕ) (hk : k ≤ steps),
      (iterateArrayTimeM steps init step k hk).ret[0]'(by
        rw [iterateArrayTimeM_size]; omega) = init.ret
  | 0, _ => by simp [iterateArrayTimeM]
  | k + 1, hk => by
    simp only [iterateArrayTimeM, TimeM.ret_bind, TimeM.ret_pure]
    rw [Array.getElem_push_lt (by rw [iterateArrayTimeM_size]; omega)]
    exact iterateArrayTimeM_getElem_zero steps init step k (Nat.le_of_succ_le hk)

private theorem iterateArrayTimeM_getElem_succ {β : Type*} (steps : ℕ) (init : TimeM ℕ β)
    (step : (t : ℕ) → t < steps → β → TimeM ℕ β) :
    ∀ (k : ℕ) (hk : k ≤ steps) (t : ℕ) (ht : t + 1 ≤ k),
      (iterateArrayTimeM steps init step k hk).ret[t + 1]'(by
        rw [iterateArrayTimeM_size]; omega) =
        (step t (by omega)
          ((iterateArrayTimeM steps init step k hk).ret[t]'(by
            rw [iterateArrayTimeM_size]; omega))).ret
  | 0, _, t, ht => by omega
  | k + 1, hk, t, ht => by
    simp only [iterateArrayTimeM, TimeM.ret_bind, TimeM.ret_pure]
    by_cases htk : t < k
    · rw [Array.getElem_push_lt (by rw [iterateArrayTimeM_size]; omega),
        Array.getElem_push_lt (by rw [iterateArrayTimeM_size]; omega)]
      exact iterateArrayTimeM_getElem_succ steps init step k (Nat.le_of_succ_le hk) t
        (by omega)
    · have htEq : t = k := by omega
      subst htEq
      have hsize : (iterateArrayTimeM steps init step t (Nat.le_of_succ_le hk)).ret.size = t + 1 :=
        iterateArrayTimeM_size steps init step t (Nat.le_of_succ_le hk)
      rw [Array.getElem_push, Array.getElem_push_lt (by omega)]
      simp only [hsize, lt_irrefl, ↓reduceDIte]
      have hgetD : (iterateArrayTimeM steps init step t (Nat.le_of_succ_le hk)).ret.getD
          t init.ret =
          (iterateArrayTimeM steps init step t (Nat.le_of_succ_le hk)).ret[t]'(by omega) :=
        array_getD_eq_getElem _ _ _ (by omega)
      rw [hgetD]

/-- Build the `k = 0` two-dimensional slice `M[0..m][0..n][0]` bottom-up in `(m + 1)(n + 1)`
time steps (`main.tex:247-253`). -/
def buildSliceZeroTimeM [DecidableEq α] (XArr YArr : Array α) :
    TimeM ℕ (Array (Array (WithBot ℕ))) :=
  iterateArrayTimeM XArr.size
    (fillArrayTimeM (YArr.size + 1) (fun _ _ ↦ (0 : WithBot ℕ)))
    (fun i hi prevRow ↦
      fillArrayTimeM (YArr.size + 1) (fun j hj ↦
        match j with
        | 0 => (0 : WithBot ℕ)
        | j' + 1 =>
          if XArr[i]'hi = YArr[j']'(by omega) then
            prevRow.getD j' ⊥ + 1
          else
            prevRow.getD (j' + 1) ⊥))
    XArr.size le_rfl

/-- Build slice `k + 1` (`M[0..m][0..n][k + 1]`) bottom-up from the already-computed slice
`prevSlice` (`M[0..m][0..n][k]`) and constraint letter `pk` in `(m + 1)(n + 1)` time steps
(`main.tex:256-273`, repaired with Case 5). -/
def buildSliceSuccTimeM [DecidableEq α] (XArr YArr : Array α) (pk : α)
    (prevSlice : Array (Array (WithBot ℕ))) :
    TimeM ℕ (Array (Array (WithBot ℕ))) :=
  iterateArrayTimeM XArr.size
    (fillArrayTimeM (YArr.size + 1) (fun _ _ ↦ (⊥ : WithBot ℕ)))
    (fun i hi prevRow ↦
      let prevSliceRow := prevSlice.getD i #[]
      fillArrayTimeM (YArr.size + 1) (fun j hj ↦
        match j with
        | 0 => ⊥
        | j' + 1 =>
          if XArr[i]'hi = YArr[j']'(by omega) then
            if YArr[j']'(by omega) = pk then
              prevSliceRow.getD j' ⊥ + 1
            else
              prevRow.getD j' ⊥ + 1
          else
            prevRow.getD (j' + 1) ⊥))
    XArr.size le_rfl

/-- Build the full 3D DP array `M[k][i][j]` (`0 ≤ k ≤ r`, `0 ≤ i ≤ m`, `0 ≤ j ≤ n`) bottom-up
in `(m + 1)(n + 1)(r + 1)` time steps. -/
def buildDPTableTimeM [DecidableEq α] (X Y P : List α) :
    TimeM ℕ (Array (Array (Array (WithBot ℕ)))) :=
  let XArr := X.toArray
  let YArr := Y.toArray
  let PArr := P.toArray
  iterateArrayTimeM PArr.size
    (buildSliceZeroTimeM XArr YArr)
    (fun k hk prevSlice ↦ buildSliceSuccTimeM XArr YArr (PArr[k]'hk) prevSlice)
    PArr.size le_rfl

/-- Pure 3D DP table returned by `buildDPTableTimeM`. -/
def buildDPTable [DecidableEq α] (X Y P : List α) : Array (Array (Array (WithBot ℕ))) :=
  (buildDPTableTimeM X Y P).ret

/-- Total number of scalar cells stored in a 3D `Array (Array (Array β))` table (exact space
metric). -/
def tableCellCount {β : Type*} (M : Array (Array (Array β))) : ℕ :=
  (M.toList.map fun slice ↦ (slice.toList.map fun row ↦ row.size).sum).sum

private theorem buildSliceZeroTimeM_time [DecidableEq α] (XArr YArr : Array α) :
    (buildSliceZeroTimeM XArr YArr).time = (XArr.size + 1) * (YArr.size + 1) := by
  unfold buildSliceZeroTimeM
  exact iterateArrayTimeM_time_of_const XArr.size (YArr.size + 1) _ _
    (fillArrayTimeM_time _ _) (fun _ _ _ ↦ fillArrayTimeM_time _ _) XArr.size le_rfl

private theorem buildSliceSuccTimeM_time [DecidableEq α] (XArr YArr : Array α) (pk : α)
    (prevSlice : Array (Array (WithBot ℕ))) :
    (buildSliceSuccTimeM XArr YArr pk prevSlice).time = (XArr.size + 1) * (YArr.size + 1) := by
  unfold buildSliceSuccTimeM
  exact iterateArrayTimeM_time_of_const XArr.size (YArr.size + 1) _ _
    (fillArrayTimeM_time _ _) (fun _ _ _ ↦ fillArrayTimeM_time _ _) XArr.size le_rfl

/-- Exact time complexity of building the 3D DP table: `(m + 1) * (n + 1) * (r + 1)` ticks. -/
theorem buildDPTableTimeM_time [DecidableEq α] (X Y P : List α) :
    (buildDPTableTimeM X Y P).time =
      (X.length + 1) * (Y.length + 1) * (P.length + 1) := by
  unfold buildDPTableTimeM
  have h := iterateArrayTimeM_time_of_const P.toArray.size
    ((X.toArray.size + 1) * (Y.toArray.size + 1))
    (buildSliceZeroTimeM X.toArray Y.toArray)
    (fun k hk prevSlice ↦ buildSliceSuccTimeM X.toArray Y.toArray (P.toArray[k]'hk) prevSlice)
    (buildSliceZeroTimeM_time X.toArray Y.toArray)
    (fun k hk prevSlice ↦ buildSliceSuccTimeM_time X.toArray Y.toArray (P.toArray[k]'hk) prevSlice)
    P.toArray.size le_rfl
  dsimp only
  rw [h]
  simp only [List.size_toArray]
  exact Nat.mul_comm _ _

private theorem buildSliceZeroTimeM_shape [DecidableEq α] (XArr YArr : Array α) :
    (buildSliceZeroTimeM XArr YArr).ret.size = XArr.size + 1 ∧
      ∀ (i : ℕ) (hi : i < (buildSliceZeroTimeM XArr YArr).ret.size),
        ((buildSliceZeroTimeM XArr YArr).ret[i]'hi).size = YArr.size + 1 := by
  have hsz : (buildSliceZeroTimeM XArr YArr).ret.size = XArr.size + 1 :=
    iterateArrayTimeM_size _ _ _ _ le_rfl
  refine ⟨hsz, fun i hi ↦ ?_⟩
  cases i with
  | zero =>
    have h0 : (buildSliceZeroTimeM XArr YArr).ret[0]'hi =
        (fillArrayTimeM (YArr.size + 1) (fun _ _ ↦ (0 : WithBot ℕ))).ret :=
      iterateArrayTimeM_getElem_zero _ _ _ _ le_rfl
    rw [h0]
    exact fillArrayTimeM_size _ _
  | succ i' =>
    have hi' : i' + 1 ≤ XArr.size := by omega
    have hs : (buildSliceZeroTimeM XArr YArr).ret[i' + 1]'hi =
        (fillArrayTimeM (YArr.size + 1) (fun j hj ↦
          match j with
          | 0 => (0 : WithBot ℕ)
          | j' + 1 =>
            if XArr[i']'(by omega) = YArr[j']'(by omega) then
              ((buildSliceZeroTimeM XArr YArr).ret[i']'(by omega)).getD j' ⊥ + 1
            else
              ((buildSliceZeroTimeM XArr YArr).ret[i']'(by omega)).getD (j' + 1) ⊥)).ret :=
      iterateArrayTimeM_getElem_succ _ _ _ _ le_rfl i' hi'
    rw [hs]
    exact fillArrayTimeM_size _ _

private theorem buildSliceSuccTimeM_shape [DecidableEq α] (XArr YArr : Array α) (pk : α)
    (prevSlice : Array (Array (WithBot ℕ))) :
    (buildSliceSuccTimeM XArr YArr pk prevSlice).ret.size = XArr.size + 1 ∧
      ∀ (i : ℕ) (hi : i < (buildSliceSuccTimeM XArr YArr pk prevSlice).ret.size),
        ((buildSliceSuccTimeM XArr YArr pk prevSlice).ret[i]'hi).size = YArr.size + 1 := by
  have hsz : (buildSliceSuccTimeM XArr YArr pk prevSlice).ret.size = XArr.size + 1 :=
    iterateArrayTimeM_size _ _ _ _ le_rfl
  refine ⟨hsz, fun i hi ↦ ?_⟩
  cases i with
  | zero =>
    have h0 : (buildSliceSuccTimeM XArr YArr pk prevSlice).ret[0]'hi =
        (fillArrayTimeM (YArr.size + 1) (fun _ _ ↦ (⊥ : WithBot ℕ))).ret :=
      iterateArrayTimeM_getElem_zero _ _ _ _ le_rfl
    rw [h0]
    exact fillArrayTimeM_size _ _
  | succ i' =>
    have hi' : i' + 1 ≤ XArr.size := by omega
    have hs : (buildSliceSuccTimeM XArr YArr pk prevSlice).ret[i' + 1]'hi =
        (fillArrayTimeM (YArr.size + 1) (fun j hj ↦
          match j with
          | 0 => ⊥
          | j' + 1 =>
            if XArr[i']'(by omega) = YArr[j']'(by omega) then
              if YArr[j']'(by omega) = pk then
                (prevSlice.getD i' #[]).getD j' ⊥ + 1
              else
                ((buildSliceSuccTimeM XArr YArr pk prevSlice).ret[i']'(by omega)).getD j' ⊥ + 1
            else
              ((buildSliceSuccTimeM XArr YArr pk prevSlice).ret[i']'(by omega)).getD
                (j' + 1) ⊥)).ret :=
      iterateArrayTimeM_getElem_succ _ _ _ _ le_rfl i' hi'
    rw [hs]
    exact fillArrayTimeM_size _ _

/-- Exact dimensions of the materialized 3D DP table `buildDPTable X Y P`:
`r + 1` slices, each with `m + 1` rows of `n + 1` cells. -/
theorem buildDPTable_shape [DecidableEq α] (X Y P : List α) :
    (buildDPTable X Y P).size = P.length + 1 ∧
      ∀ (k : ℕ) (hk : k < (buildDPTable X Y P).size),
        ((buildDPTable X Y P)[k]'hk).size = X.length + 1 ∧
        ∀ (i : ℕ) (hi : i < ((buildDPTable X Y P)[k]'hk).size),
          (((buildDPTable X Y P)[k]'hk)[i]'hi).size = Y.length + 1 := by
  have hsz : (buildDPTable X Y P).size = P.length + 1 := by
    unfold buildDPTable buildDPTableTimeM
    simpa [List.size_toArray] using iterateArrayTimeM_size P.toArray.size _ _ P.toArray.size le_rfl
  refine ⟨hsz, fun k hk ↦ ?_⟩
  cases k with
  | zero =>
    have h0 : (buildDPTable X Y P)[0]'hk = (buildSliceZeroTimeM X.toArray Y.toArray).ret := by
      unfold buildDPTable buildDPTableTimeM
      exact iterateArrayTimeM_getElem_zero _ _ _ _ le_rfl
    have hsh := buildSliceZeroTimeM_shape X.toArray Y.toArray
    simp only [List.size_toArray] at hsh
    refine ⟨by rw [h0]; exact hsh.1, fun i hi ↦ ?_⟩
    simpa [h0] using hsh.2 i (by simpa [h0] using hi)
  | succ k' =>
    have hk' : k' + 1 ≤ P.toArray.size := by
      simpa [List.size_toArray] using Nat.le_of_lt_succ (by omega : k' + 1 < P.length + 1)
    have hs : (buildDPTable X Y P)[k' + 1]'hk =
        (buildSliceSuccTimeM X.toArray Y.toArray (P.toArray[k']'(by omega))
          ((buildDPTable X Y P)[k']'(by omega))).ret := by
      unfold buildDPTable buildDPTableTimeM
      exact iterateArrayTimeM_getElem_succ _ _ _ _ le_rfl k' hk'
    have hsh := buildSliceSuccTimeM_shape X.toArray Y.toArray (P.toArray[k']'(by omega))
      ((buildDPTable X Y P)[k']'(by omega))
    simp only [List.size_toArray] at hsh
    refine ⟨by rw [hs]; exact hsh.1, fun i hi ↦ ?_⟩
    simpa [hs] using hsh.2 i (by simpa [hs] using hi)

/-- Exact space complexity of `buildDPTable X Y P`: it stores literally
`(X.length + 1) * (Y.length + 1) * (P.length + 1)` cells (`main.tex:240, 282`). -/
theorem tableCellCount_buildDPTable [DecidableEq α] (X Y P : List α) :
    tableCellCount (buildDPTable X Y P) =
      (X.length + 1) * (Y.length + 1) * (P.length + 1) := by
  have hsh := buildDPTable_shape X Y P
  unfold tableCellCount
  have hslice : ∀ s ∈ (buildDPTable X Y P).toList,
      (s.toList.map fun row ↦ row.size).sum = (X.length + 1) * (Y.length + 1) := by
    intro s hs
    rw [Array.mem_toList_iff] at hs
    rcases Array.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
    have hksh := hsh.2 k hk
    have hrow : ∀ r ∈ ((buildDPTable X Y P)[k]'hk).toList, r.size = Y.length + 1 := by
      intro r hr
      rw [Array.mem_toList_iff] at hr
      rcases Array.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
      exact hksh.2 i hi
    have hmap : (((buildDPTable X Y P)[k]'hk).toList.map fun row ↦ row.size) =
        List.replicate (((buildDPTable X Y P)[k]'hk).toList.length) (Y.length + 1) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, fun x hx ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact hrow r hr
    rw [hmap, List.sum_replicate, Nat.nsmul_eq_mul, Array.length_toList, hksh.1]
  have houter : ((buildDPTable X Y P).toList.map fun slice ↦
      (slice.toList.map fun row ↦ row.size).sum) =
      List.replicate ((buildDPTable X Y P).toList.length) ((X.length + 1) * (Y.length + 1)) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    exact hslice s hs
  rw [houter, List.sum_replicate, Nat.nsmul_eq_mul, Array.length_toList, hsh.1, Nat.mul_comm]

private theorem buildSliceZeroTimeM_getElem_succ [DecidableEq α] (XArr YArr : Array α)
    (i : ℕ) (hi : i + 1 ≤ XArr.size) :
    (buildSliceZeroTimeM XArr YArr).ret[i + 1]'(by
      rw [(buildSliceZeroTimeM_shape XArr YArr).1]; omega) =
      (fillArrayTimeM (YArr.size + 1) (fun j hj ↦
        match j with
        | 0 => (0 : WithBot ℕ)
        | j' + 1 =>
          if XArr[i]'(by omega) = YArr[j']'(by omega) then
            ((buildSliceZeroTimeM XArr YArr).ret[i]'(by
              rw [(buildSliceZeroTimeM_shape XArr YArr).1]; omega)).getD j' ⊥ + 1
          else
            ((buildSliceZeroTimeM XArr YArr).ret[i]'(by
              rw [(buildSliceZeroTimeM_shape XArr YArr).1]; omega)).getD (j' + 1) ⊥)).ret :=
  iterateArrayTimeM_getElem_succ _ _ _ _ le_rfl i hi

private theorem buildSliceSuccTimeM_getElem_succ [DecidableEq α] (XArr YArr : Array α) (pk : α)
    (prevSlice : Array (Array (WithBot ℕ))) (i : ℕ) (hi : i + 1 ≤ XArr.size) :
    (buildSliceSuccTimeM XArr YArr pk prevSlice).ret[i + 1]'(by
      rw [(buildSliceSuccTimeM_shape XArr YArr pk prevSlice).1]; omega) =
      (fillArrayTimeM (YArr.size + 1) (fun j hj ↦
        match j with
        | 0 => ⊥
        | j' + 1 =>
          if XArr[i]'(by omega) = YArr[j']'(by omega) then
            if YArr[j']'(by omega) = pk then
              (prevSlice.getD i #[]).getD j' ⊥ + 1
            else
              ((buildSliceSuccTimeM XArr YArr pk prevSlice).ret[i]'(by
                rw [(buildSliceSuccTimeM_shape XArr YArr pk prevSlice).1]; omega)).getD j' ⊥ + 1
          else
            ((buildSliceSuccTimeM XArr YArr pk prevSlice).ret[i]'(by
              rw [(buildSliceSuccTimeM_shape XArr YArr pk prevSlice).1]; omega)).getD
              (j' + 1) ⊥)).ret :=
  iterateArrayTimeM_getElem_succ _ _ _ _ le_rfl i hi

private theorem buildSliceZero_getElem [DecidableEq α] (X Y P : List α) :
    ∀ (i : ℕ) (hi : i ≤ X.length) (j : ℕ) (hj : j ≤ Y.length),
      (((buildSliceZeroTimeM X.toArray Y.toArray).ret[i]'(by
        have h := (buildSliceZeroTimeM_shape X.toArray Y.toArray).1
        simp only [List.size_toArray] at h; omega))[j]'(by
        have h1 := (buildSliceZeroTimeM_shape X.toArray Y.toArray).2 i (by
          have h := (buildSliceZeroTimeM_shape X.toArray Y.toArray).1
          simp only [List.size_toArray] at h; omega)
        simp only [List.size_toArray] at h1; omega)) = dpCell X Y P i j 0
  | 0, _, j, hj => by
    have hrow : (buildSliceZeroTimeM X.toArray Y.toArray).ret[0]'(by
        have h := (buildSliceZeroTimeM_shape X.toArray Y.toArray).1
        simp only [List.size_toArray] at h; omega) =
        (fillArrayTimeM (Y.toArray.size + 1) (fun _ _ ↦ (0 : WithBot ℕ))).ret :=
      iterateArrayTimeM_getElem_zero _ _ _ _ le_rfl
    simp only [hrow]
    rw [fillArrayTimeM_getElem]
    rfl
  | i + 1, hi, j, hj => by
    have hi' : i + 1 ≤ X.toArray.size := by rw [List.size_toArray]; exact hi
    have hrow := buildSliceZeroTimeM_getElem_succ X.toArray Y.toArray i hi'
    simp only [hrow]
    rw [fillArrayTimeM_getElem]
    cases j with
    | zero => rfl
    | succ j' =>
      have hilt : i < X.length := Nat.lt_of_succ_le hi
      have hjlt : j' < Y.length := Nat.lt_of_succ_le hj
      have hprevSz : ((buildSliceZeroTimeM X.toArray Y.toArray).ret[i]'(by
          have h := (buildSliceZeroTimeM_shape X.toArray Y.toArray).1
          simp only [List.size_toArray] at h; omega)).size = Y.length + 1 := by
        have h1 := (buildSliceZeroTimeM_shape X.toArray Y.toArray).2 i (by
          have h := (buildSliceZeroTimeM_shape X.toArray Y.toArray).1
          simp only [List.size_toArray] at h; omega)
        simpa [List.size_toArray] using h1
      simp only [dpCell, hilt, hjlt, and_self, ↓reduceDIte, List.getElem_toArray]
      split_ifs with hxy
      · rw [array_getD_eq_getElem _ _ _ (by omega)]
        rw [buildSliceZero_getElem X Y P i (Nat.le_of_lt hilt) j' (Nat.le_of_lt hjlt)]
      · rw [array_getD_eq_getElem _ _ _ (by omega)]
        rw [buildSliceZero_getElem X Y P i (Nat.le_of_lt hilt) (j' + 1) hj]

private theorem buildSliceSucc_getElem [DecidableEq α] (X Y P : List α)
    (k : ℕ) (hk : k < P.length) (prevSlice : Array (Array (WithBot ℕ)))
    (hprevSz : prevSlice.size = X.length + 1)
    (hprevRowSz : ∀ (i : ℕ) (hi : i < prevSlice.size), (prevSlice[i]'hi).size = Y.length + 1)
    (hprevEq : ∀ (i : ℕ) (hi : i ≤ X.length) (j : ℕ) (hj : j ≤ Y.length),
      (prevSlice[i]'(by omega))[j]'(by rw [hprevRowSz]; omega) = dpCell X Y P i j k) :
    ∀ (i : ℕ) (hi : i ≤ X.length) (j : ℕ) (hj : j ≤ Y.length),
      (((buildSliceSuccTimeM X.toArray Y.toArray (P[k]'hk) prevSlice).ret[i]'(by
        have h := (buildSliceSuccTimeM_shape X.toArray Y.toArray (P[k]'hk) prevSlice).1
        simp only [List.size_toArray] at h; omega))[j]'(by
        have h1 := (buildSliceSuccTimeM_shape X.toArray Y.toArray (P[k]'hk) prevSlice).2 i (by
          have h := (buildSliceSuccTimeM_shape X.toArray Y.toArray (P[k]'hk) prevSlice).1
          simp only [List.size_toArray] at h; omega)
        simp only [List.size_toArray] at h1; omega)) = dpCell X Y P i j (k + 1)
  | 0, _, j, hj => by
    have hrow : (buildSliceSuccTimeM X.toArray Y.toArray (P[k]'hk) prevSlice).ret[0]'(by
        have h := (buildSliceSuccTimeM_shape X.toArray Y.toArray (P[k]'hk) prevSlice).1
        simp only [List.size_toArray] at h; omega) =
        (fillArrayTimeM (Y.toArray.size + 1) (fun _ _ ↦ (⊥ : WithBot ℕ))).ret :=
      iterateArrayTimeM_getElem_zero _ _ _ _ le_rfl
    simp only [hrow]
    rw [fillArrayTimeM_getElem]
    rfl
  | i + 1, hi, j, hj => by
    have hi' : i + 1 ≤ X.toArray.size := by rw [List.size_toArray]; exact hi
    have hrow := buildSliceSuccTimeM_getElem_succ X.toArray Y.toArray (P[k]'hk) prevSlice i hi'
    simp only [hrow]
    rw [fillArrayTimeM_getElem]
    cases j with
    | zero => rfl
    | succ j' =>
      have hilt : i < X.length := Nat.lt_of_succ_le hi
      have hjlt : j' < Y.length := Nat.lt_of_succ_le hj
      have hcurSz : ((buildSliceSuccTimeM X.toArray Y.toArray (P[k]'hk) prevSlice).ret[i]'(by
          have h := (buildSliceSuccTimeM_shape X.toArray Y.toArray (P[k]'hk) prevSlice).1
          simp only [List.size_toArray] at h; omega)).size = Y.length + 1 := by
        have h1 := (buildSliceSuccTimeM_shape X.toArray Y.toArray (P[k]'hk) prevSlice).2 i (by
          have h := (buildSliceSuccTimeM_shape X.toArray Y.toArray (P[k]'hk) prevSlice).1
          simp only [List.size_toArray] at h; omega)
        simpa [List.size_toArray] using h1
      simp only [dpCell, hilt, hjlt, hk, and_self, ↓reduceDIte, List.getElem_toArray]
      split_ifs with hxy hyp
      · have hpi : i < prevSlice.size := by omega
        have hpsSz : (prevSlice[i]'hpi).size = Y.length + 1 := hprevRowSz i hpi
        rw [array_getD_eq_getElem prevSlice i #[] hpi,
          array_getD_eq_getElem (prevSlice[i]'hpi) j' ⊥ (by omega)]
        rw [hprevEq i (Nat.le_of_lt hilt) j' (Nat.le_of_lt hjlt)]
      · rw [array_getD_eq_getElem _ j' ⊥ (by omega)]
        rw [buildSliceSucc_getElem X Y P k hk prevSlice hprevSz hprevRowSz hprevEq
          i (Nat.le_of_lt hilt) j' (Nat.le_of_lt hjlt)]
      · rw [array_getD_eq_getElem _ (j' + 1) ⊥ (by omega)]
        rw [buildSliceSucc_getElem X Y P k hk prevSlice hprevSz hprevRowSz hprevEq
          i (Nat.le_of_lt hilt) (j' + 1) hj]

/-- Exact entry correctness of the materialized 3D DP table `buildDPTable X Y P`: every cell
`M[k][i][j]` equals `optSuffixLen X Y P i j k`. -/
theorem buildDPTable_getElem [DecidableEq α] (X Y P : List α) :
    ∀ (k : ℕ) (hk : k ≤ P.length) (i : ℕ) (hi : i ≤ X.length) (j : ℕ) (hj : j ≤ Y.length),
      (((buildDPTable X Y P)[k]'(by rw [(buildDPTable_shape X Y P).1]; omega))[i]'(by
        rw [((buildDPTable_shape X Y P).2 k _).1]; omega))[j]'(by
        rw [((buildDPTable_shape X Y P).2 k _).2 i _]; omega) =
        optSuffixLen X Y P i j k := by
  intro k
  induction k with
  | zero =>
    intro hk i hi j hj
    have h0 : (buildDPTable X Y P)[0]'(by rw [(buildDPTable_shape X Y P).1]; omega) =
        (buildSliceZeroTimeM X.toArray Y.toArray).ret := by
      unfold buildDPTable buildDPTableTimeM
      exact iterateArrayTimeM_getElem_zero _ _ _ _ le_rfl
    have hdp := buildSliceZero_getElem X Y P i hi j hj
    rw [← dpCell_eq_optSuffixLen X Y P i j 0 hi hj hk]
    simpa [h0] using hdp
  | succ k' ih =>
    intro hk i hi j hj
    have hklt : k' < P.length := Nat.lt_of_succ_le hk
    have hsh := buildDPTable_shape X Y P
    have hk'sz : k' < (buildDPTable X Y P).size := by rw [hsh.1]; omega
    have hsucc : (buildDPTable X Y P)[k' + 1]'(by rw [hsh.1]; omega) =
        (buildSliceSuccTimeM X.toArray Y.toArray (P[k']'hklt)
          ((buildDPTable X Y P)[k']'hk'sz)).ret := by
      unfold buildDPTable buildDPTableTimeM
      simpa [List.getElem_toArray] using
        iterateArrayTimeM_getElem_succ P.toArray.size _ _ P.toArray.size le_rfl k'
          (by simp; omega)
    have hprevEq : ∀ (i' : ℕ) (hi' : i' ≤ X.length) (j' : ℕ) (hj' : j' ≤ Y.length),
        (((buildDPTable X Y P)[k']'hk'sz)[i']'(by rw [(hsh.2 k' hk'sz).1]; omega))[j']'(by
          rw [(hsh.2 k' hk'sz).2 i' _]; omega) = dpCell X Y P i' j' k' := by
      intro i' hi' j' hj'
      rw [ih (Nat.le_of_lt hklt) i' hi' j' hj']
      exact (dpCell_eq_optSuffixLen X Y P i' j' k' hi' hj' (Nat.le_of_lt hklt)).symm
    have hdp := buildSliceSucc_getElem X Y P k' hklt ((buildDPTable X Y P)[k']'hk'sz)
      (hsh.2 k' hk'sz).1 (hsh.2 k' hk'sz).2 hprevEq i hi j hj
    rw [← dpCell_eq_optSuffixLen X Y P i j (k' + 1) hi hj hk]
    simpa [hsucc] using hdp

/-! ### Slice-`r` Scan, Reconstruction, and Exact Solver (`main.tex:275-282`) -/

/-- Scan a single row `0 ≤ j ≤ n` of the `k = r` DP slice in `TimeM ℕ`, updating `(bestLen, bestJ)`
whenever `row[j] > bestLen` (charging `1` tick per cell). -/
def scanRowTimeM (row : Array (WithBot ℕ)) :
    (cols : ℕ) → (WithBot ℕ × ℕ) → TimeM ℕ (WithBot ℕ × ℕ)
  | 0, acc => pure acc
  | j + 1, acc => do
    let acc' ← scanRowTimeM row j acc
    TimeM.tick 1
    let v := row.getD j ⊥
    pure (if acc'.1 < v then (v, j) else acc')

/-- Scan all `(m + 1) × (n + 1)` cells of the `k = r` DP slice in `TimeM ℕ`, charging `1` tick
per visited cell. -/
def scanSliceTimeM (slice : Array (Array (WithBot ℕ))) (cols : ℕ) :
    (rows : ℕ) → (WithBot ℕ × ℕ) → TimeM ℕ (WithBot ℕ × ℕ)
  | 0, acc => pure acc
  | i + 1, acc => do
    let acc' ← scanSliceTimeM slice cols i acc
    scanRowTimeM (slice.getD i #[]) cols acc'

private theorem scanRowTimeM_time (row : Array (WithBot ℕ)) :
    ∀ (cols : ℕ) (acc : WithBot ℕ × ℕ), (scanRowTimeM row cols acc).time = cols
  | 0, _ => rfl
  | j + 1, acc => by
    simp only [scanRowTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [scanRowTimeM_time row j acc]

private theorem scanSliceTimeM_time (slice : Array (Array (WithBot ℕ))) (cols : ℕ) :
    ∀ (rows : ℕ) (acc : WithBot ℕ × ℕ), (scanSliceTimeM slice cols rows acc).time = rows * cols
  | 0, _ => by simp [scanSliceTimeM, TimeM.time_pure]
  | i + 1, acc => by
    simp only [scanSliceTimeM, TimeM.time_bind, scanRowTimeM_time]
    rw [scanSliceTimeM_time slice cols i acc, Nat.add_mul, one_mul]

private theorem scanRowTimeM_fst (row : Array (WithBot ℕ)) :
    ∀ (cols : ℕ) (acc : WithBot ℕ × ℕ),
      (scanRowTimeM row cols acc).ret.1 =
        acc.1 ⊔ (Finset.range cols).sup (fun j ↦ row.getD j ⊥)
  | 0, acc => by simp [scanRowTimeM, TimeM.ret_pure]
  | j + 1, acc => by
    have ih := scanRowTimeM_fst row j acc
    simp only [scanRowTimeM, TimeM.ret_bind, TimeM.ret_pure, Finset.range_add_one,
      Finset.sup_insert]
    split_ifs with h
    · rw [ih] at h
      have hle : acc.1 ⊔ (Finset.range j).sup (fun t ↦ row.getD t ⊥) ≤ row.getD j ⊥ := le_of_lt h
      rw [sup_comm (row.getD j ⊥), ← sup_assoc, sup_eq_right.mpr hle]
    · rw [ih] at h ⊢
      have hle : row.getD j ⊥ ≤ acc.1 ⊔ (Finset.range j).sup (fun t ↦ row.getD t ⊥) :=
        not_lt.mp h
      rw [sup_comm (row.getD j ⊥), ← sup_assoc, sup_eq_left.mpr hle]

private theorem scanRowTimeM_mem (row : Array (WithBot ℕ)) :
    ∀ (cols : ℕ) (acc : WithBot ℕ × ℕ),
      (scanRowTimeM row cols acc).ret = acc ∨
        ∃ j < cols, (scanRowTimeM row cols acc).ret = (row.getD j ⊥, j)
  | 0, acc => Or.inl rfl
  | j + 1, acc => by
    simp only [scanRowTimeM, TimeM.ret_bind, TimeM.ret_pure]
    split_ifs with h
    · exact Or.inr ⟨j, Nat.lt_succ_self j, rfl⟩
    · rcases scanRowTimeM_mem row j acc with heq | ⟨j', hj', heq⟩
      · exact Or.inl heq
      · exact Or.inr ⟨j', Nat.lt_succ_of_lt hj', heq⟩

private theorem scanSliceTimeM_fst (slice : Array (Array (WithBot ℕ))) (cols : ℕ) :
    ∀ (rows : ℕ) (acc : WithBot ℕ × ℕ),
      (scanSliceTimeM slice cols rows acc).ret.1 =
        acc.1 ⊔ (Finset.range rows ×ˢ Finset.range cols).sup
          (fun p ↦ (slice.getD p.1 #[]).getD p.2 ⊥)
  | 0, acc => by simp [scanSliceTimeM, TimeM.ret_pure]
  | i + 1, acc => by
    simp only [scanSliceTimeM, TimeM.ret_bind, scanRowTimeM_fst]
    rw [scanSliceTimeM_fst slice cols i acc]
    rw [sup_assoc]
    congr 1
    apply le_antisymm
    · refine sup_le ?_ ?_
      · refine Finset.sup_le fun p hp ↦ ?_
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hmem : p ∈ Finset.range (i + 1) ×ˢ Finset.range cols :=
          Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hp1)), hp2⟩
        exact Finset.le_sup (f := fun p : ℕ × ℕ ↦ (slice.getD p.1 #[]).getD p.2 ⊥) hmem
      · refine Finset.sup_le fun j hj ↦ ?_
        have hmem : (i, j) ∈ Finset.range (i + 1) ×ˢ Finset.range cols :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), hj⟩
        exact Finset.le_sup (f := fun p : ℕ × ℕ ↦ (slice.getD p.1 #[]).getD p.2 ⊥) hmem
    · refine Finset.sup_le fun p hp ↦ ?_
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hlt := Finset.mem_range.mp hp1
      by_cases hi : p.1 < i
      · have hmem : p ∈ Finset.range i ×ˢ Finset.range cols :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hp2⟩
        exact le_trans
          (Finset.le_sup (f := fun q : ℕ × ℕ ↦ (slice.getD q.1 #[]).getD q.2 ⊥) hmem)
          le_sup_left
      · have heq : p.1 = i := by omega
        have hle : (slice.getD p.1 #[]).getD p.2 ⊥ ≤
            (Finset.range cols).sup (fun j ↦ (slice.getD i #[]).getD j ⊥) := by
          rw [heq]
          exact Finset.le_sup (f := fun j : ℕ ↦ (slice.getD i #[]).getD j ⊥) hp2
        exact le_trans hle le_sup_right

private theorem scanSliceTimeM_mem (slice : Array (Array (WithBot ℕ))) (cols : ℕ) :
    ∀ (rows : ℕ) (acc : WithBot ℕ × ℕ),
      (scanSliceTimeM slice cols rows acc).ret = acc ∨
        ∃ i < rows, ∃ j < cols,
          (scanSliceTimeM slice cols rows acc).ret = ((slice.getD i #[]).getD j ⊥, j)
  | 0, acc => Or.inl rfl
  | i + 1, acc => by
    simp only [scanSliceTimeM, TimeM.ret_bind]
    rcases scanRowTimeM_mem (slice.getD i #[]) cols
      (scanSliceTimeM slice cols i acc).ret with heq | ⟨j, hj, heq⟩
    · rw [heq]
      rcases scanSliceTimeM_mem slice cols i acc with h0 | ⟨i', hi', j', hj', h1⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i', Nat.lt_succ_of_lt hi', j', hj', h1⟩
    · exact Or.inr ⟨i, Nat.lt_succ_self i, j, hj, heq⟩

/-- Full executable CLCSSeqSStr algorithm instrumented with `Cslib.Algorithms.Lean.TimeM ℕ`:
converts inputs to arrays (`m + n + r` ticks), builds the `(m + 1) × (n + 1) × (r + 1)` DP table,
scans slice `r` (`(m + 1) * (n + 1)` ticks), and extracts the optimal substring of `Y` (`n` ticks).
Returns `some Z` for an optimal solution `Z`, or `none` if no valid solution exists. -/
def clcsSeqSStrTimeM [DecidableEq α] (X Y P : List α) : TimeM ℕ (Option (List α)) :=
  let tBuild := buildDPTableTimeM X Y P
  let sliceR := tBuild.ret.getD P.length #[]
  let tScan := scanSliceTimeM sliceR (Y.length + 1) (X.length + 1) (⊥, Y.length)
  let res : Option (List α) :=
    match tScan.ret.1 with
    | ⊥ => none
    | (L : ℕ) => some ((Y.take tScan.ret.2).drop (tScan.ret.2 - L))
  ⟨res, (X.length + Y.length + P.length) + tBuild.time + tScan.time + Y.length⟩

/-- Pure functional return value of `clcsSeqSStrTimeM`. -/
def clcsSeqSStr [DecidableEq α] (X Y P : List α) : Option (List α) :=
  (clcsSeqSStrTimeM X Y P).ret

/-- **Exact time complexity formula for `clcsSeqSStrTimeM`** (`main.tex:282`). -/
theorem clcsSeqSStrTimeM_time [DecidableEq α] (X Y P : List α) :
    (clcsSeqSStrTimeM X Y P).time =
      (X.length + 1) * (Y.length + 1) * (P.length + 1) +
        (X.length + 1) * (Y.length + 1) +
        (X.length + 2 * Y.length + P.length) := by
  unfold clcsSeqSStrTimeM
  dsimp only
  rw [buildDPTableTimeM_time, scanSliceTimeM_time]
  omega

/-- **Unconditional `O((m + 1)(n + 1)(r + 1))` time bound** (`main.tex:282`), valid for all
lengths `m, n, r ≥ 0`. -/
theorem clcsSeqSStrTimeM_time_le [DecidableEq α] (X Y P : List α) :
    (clcsSeqSStrTimeM X Y P).time ≤
      6 * ((X.length + 1) * (Y.length + 1) * (P.length + 1)) := by
  rw [clcsSeqSStrTimeM_time]
  set m := X.length
  set n := Y.length
  set r := P.length
  have h1 : (m + 1) * (n + 1) ≤ (m + 1) * (n + 1) * (r + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
  have hm : m ≤ (m + 1) * (n + 1) * (r + 1) :=
    le_trans (Nat.le_succ m)
      (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) h1)
  have hn : n ≤ (m + 1) * (n + 1) * (r + 1) :=
    le_trans (Nat.le_succ n)
      (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) h1)
  have hr : r ≤ (m + 1) * (n + 1) * (r + 1) :=
    le_trans (Nat.le_succ r)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)))
  omega

/-- **`O(m n r)` time bound for nonempty inputs** (`main.tex:282`): whenever `m, n, r ≥ 1`,
`(clcsSeqSStrTimeM X Y P).time ≤ 48 * m * n * r`. -/
theorem clcsSeqSStrTimeM_time_le_mnr [DecidableEq α] {X Y P : List α}
    (hm : 1 ≤ X.length) (hn : 1 ≤ Y.length) (hr : 1 ≤ P.length) :
    (clcsSeqSStrTimeM X Y P).time ≤ 48 * (X.length * Y.length * P.length) := by
  have hle := clcsSeqSStrTimeM_time_le X Y P
  have hm2 : X.length + 1 ≤ 2 * X.length := by omega
  have hn2 : Y.length + 1 ≤ 2 * Y.length := by omega
  have hr2 : P.length + 1 ≤ 2 * P.length := by omega
  have hprod : (X.length + 1) * (Y.length + 1) * (P.length + 1) ≤
      8 * (X.length * Y.length * P.length) := by
    calc (X.length + 1) * (Y.length + 1) * (P.length + 1)
        ≤ (2 * X.length) * (2 * Y.length) * (2 * P.length) := by
          gcongr
      _ = 8 * (X.length * Y.length * P.length) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
          have h8 : 2 * (2 * (2 * P.length)) = 8 * P.length := by omega
          rw [h8]
  omega

/-- Exact `O(m n r)` space bound for nonempty inputs (`main.tex:282`). -/
theorem tableCellCount_buildDPTable_le_mnr [DecidableEq α] {X Y P : List α}
    (hm : 1 ≤ X.length) (hn : 1 ≤ Y.length) (hr : 1 ≤ P.length) :
    tableCellCount (buildDPTable X Y P) ≤ 8 * (X.length * Y.length * P.length) := by
  rw [tableCellCount_buildDPTable]
  have hm2 : X.length + 1 ≤ 2 * X.length := by omega
  have hn2 : Y.length + 1 ≤ 2 * Y.length := by omega
  have hr2 : P.length + 1 ≤ 2 * P.length := by omega
  calc (X.length + 1) * (Y.length + 1) * (P.length + 1)
      ≤ (2 * X.length) * (2 * Y.length) * (2 * P.length) := by gcongr
    _ = 8 * (X.length * Y.length * P.length) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
        have h8 : 2 * (2 * (2 * P.length)) = 8 * P.length := by omega
        rw [h8]

/-- Big-O time complexity summary (`main.tex:282`): there is a universal constant `C` (namely
`C = 6`) bounding `(clcsSeqSStrTimeM X Y P).time` by `C * ((m + 1)(n + 1)(r + 1))` for all
inputs `(X, Y, P)`. -/
theorem clcsSeqSStrTimeM_time_bigO [DecidableEq α] :
    ∃ C : ℕ, ∀ (X Y P : List α),
      (clcsSeqSStrTimeM X Y P).time ≤
        C * ((X.length + 1) * (Y.length + 1) * (P.length + 1)) :=
  ⟨6, clcsSeqSStrTimeM_time_le⟩

/-! ### Soundness and Completeness of `clcsSeqSStr` -/

private theorem scanSliceR_fst_eq_opt [DecidableEq α] (X Y P : List α) :
    (scanSliceTimeM ((buildDPTable X Y P).getD P.length #[])
      (Y.length + 1) (X.length + 1) (⊥, Y.length)).ret.1 =
      optCLCSSeqSStrLen X Y P := by
  rw [scanSliceTimeM_fst, bot_sup_eq, optCLCSSeqSStrLen_eq_sup]
  have hsh := buildDPTable_shape X Y P
  have hrlt : P.length < (buildDPTable X Y P).size := by rw [hsh.1]; omega
  have hslice : (buildDPTable X Y P).getD P.length #[] = (buildDPTable X Y P)[P.length]'hrlt :=
    array_getD_eq_getElem _ _ _ hrlt
  rw [hslice]
  have hdom : Finset.range (X.length + 1) ×ˢ Finset.range (Y.length + 1) =
      Finset.Icc 0 X.length ×ˢ Finset.Icc 0 Y.length := by
    rw [Nat.range_succ_eq_Icc_zero, Nat.range_succ_eq_Icc_zero]
  rw [hdom]
  refine Finset.sup_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  have hi : p.1 ≤ X.length := (Finset.mem_Icc.mp hp1).2
  have hj : p.2 ≤ Y.length := (Finset.mem_Icc.mp hp2).2
  have hi' : p.1 < ((buildDPTable X Y P)[P.length]'hrlt).size := by
    rw [(hsh.2 P.length hrlt).1]; omega
  have hj' : p.2 < (((buildDPTable X Y P)[P.length]'hrlt)[p.1]'hi').size := by
    rw [(hsh.2 P.length hrlt).2 p.1 hi']; omega
  rw [array_getD_eq_getElem _ p.1 #[] hi', array_getD_eq_getElem _ p.2 ⊥ hj']
  exact buildDPTable_getElem X Y P P.length le_rfl p.1 hi p.2 hj

/-- **Completeness of `clcsSeqSStr`**: `clcsSeqSStr X Y P` returns `some Z` if and only if a valid
CLCSSeqSStr solution exists for `(X, Y, P)`. -/
theorem clcsSeqSStr_isSome_iff [DecidableEq α] (X Y P : List α) :
    (clcsSeqSStr X Y P).isSome ↔ ∃ Z : List α, IsCommonSubseqSubstr X Y P Z := by
  have hfst := scanSliceR_fst_eq_opt X Y P
  unfold clcsSeqSStr clcsSeqSStrTimeM
  change (match (scanSliceTimeM ((buildDPTable X Y P).getD P.length #[])
      (Y.length + 1) (X.length + 1) (⊥, Y.length)).ret.1 with
      | ⊥ => (none : Option (List α))
      | (L : ℕ) => some ((Y.take _).drop (_ - L))).isSome ↔ _
  cases h : (scanSliceTimeM ((buildDPTable X Y P).getD P.length #[])
      (Y.length + 1) (X.length + 1) (⊥, Y.length)).ret.1 with
  | bot =>
    rw [h] at hfst
    have hno := optCLCSSeqSStrLen_eq_bot_iff.mp hfst.symm
    simp [hno]
  | coe L =>
    rw [h] at hfst
    rcases optCLCSSeqSStrLen_eq_coe_iff.mp hfst.symm with ⟨U, hU, _⟩
    simp only [Option.isSome_some, true_iff]
    exact ⟨U, hU.1⟩

/-- **Soundness and optimality of `clcsSeqSStr` (`main.tex:275-282`)**: whenever
`clcsSeqSStr X Y P = some Z`, the returned string `Z` is an optimal CLCSSeqSStr solution for
`(X, Y, P)` (a longest subsequence of `X` that is a substring of `Y` and has `P` as a
subsequence). -/
theorem clcsSeqSStr_spec [DecidableEq α] {X Y P Z : List α}
    (h : clcsSeqSStr X Y P = some Z) :
    IsOptimalCLCSSeqSStr X Y P Z := by
  have hsh := buildDPTable_shape X Y P
  have hrlt : P.length < (buildDPTable X Y P).size := by rw [hsh.1]; omega
  have hslice : (buildDPTable X Y P).getD P.length #[] = (buildDPTable X Y P)[P.length]'hrlt :=
    array_getD_eq_getElem _ _ _ hrlt
  have hfst := scanSliceR_fst_eq_opt X Y P
  have hmem := scanSliceTimeM_mem ((buildDPTable X Y P).getD P.length #[])
    (Y.length + 1) (X.length + 1) (⊥, Y.length)
  unfold clcsSeqSStr clcsSeqSStrTimeM at h
  set best := (scanSliceTimeM ((buildDPTable X Y P).getD P.length #[])
    (Y.length + 1) (X.length + 1) (⊥, Y.length)).ret
  change (match best.1 with
    | ⊥ => (none : Option (List α))
    | (L : ℕ) => some ((Y.take best.2).drop (best.2 - L))) = some Z at h
  cases h1 : best.1 with
  | bot =>
    rw [h1] at h
    exact absurd h (by simp)
  | coe L =>
    rw [h1] at h hfst
    have hZeq : (Y.take best.2).drop (best.2 - L) = Z := Option.some.inj h
    rcases hmem with heq | ⟨i, hi, j, hj, heq⟩
    · rw [heq] at h1
      exact absurd h1 WithBot.bot_ne_coe
    · have hiLe : i ≤ X.length := Nat.le_of_lt_succ hi
      have hjLe : j ≤ Y.length := Nat.le_of_lt_succ hj
      have hjEq : best.2 = j := congrArg Prod.snd heq
      have hvEq : (((buildDPTable X Y P).getD P.length #[]).getD i #[]).getD j ⊥ =
          (L : WithBot ℕ) := by
        have h1' : best.1 = (((buildDPTable X Y P).getD P.length #[]).getD i #[]).getD j ⊥ :=
          congrArg Prod.fst heq
        exact h1'.symm.trans h1
      have hi' : i < ((buildDPTable X Y P)[P.length]'hrlt).size := by
        rw [(hsh.2 P.length hrlt).1]; omega
      have hj' : j < (((buildDPTable X Y P)[P.length]'hrlt)[i]'hi').size := by
        rw [(hsh.2 P.length hrlt).2 i hi']; omega
      rw [hslice, array_getD_eq_getElem _ i #[] hi', array_getD_eq_getElem _ j ⊥ hj'] at hvEq
      rw [buildDPTable_getElem X Y P P.length le_rfl i hiLe j hjLe] at hvEq
      rcases optSuffixLen_eq_coe_iff.mp hvEq with ⟨Z₀, hZ₀, hZ₀len⟩
      have hZ₀eq : Z₀ = Z := by
        rw [hZ₀.eq_take_drop_of_le hjLe, hZ₀len, ← hjEq, hZeq]
      subst hZ₀eq
      rcases optCLCSSeqSStrLen_eq_coe_iff.mp hfst.symm with ⟨U, hU, hUlen⟩
      refine ⟨?_, fun W hW ↦ ?_⟩
      · simpa using hZ₀.1.to_isCommonSubseqSubstr
      · rw [hZ₀len, ← hUlen]
        exact hU.2 W hW

/-! ### Paper's Literal `maxLength`/`lastIndexOnY` Reconstruction Loop (`main.tex:276-280`) -/

/-- Exact reconstruction loop from Section 3 (`main.tex:276-280`): initializes `maxLength = 0` and
`lastIndexOnY = n`, scans all `(i, j)` in `0 ≤ i ≤ m, 0 ≤ j ≤ n` of the repaired slice `r`,
updating `(maxLength, lastIndexOnY)` whenever `M[i][j][r] > maxLength`, and returns
`(Y.take lastIndexOnY).drop (lastIndexOnY - maxLength)`. -/
def clcsSeqSStrLoop [DecidableEq α] (X Y P : List α) : List α :=
  let M := buildDPTable X Y P
  let sliceR := M.getD P.length #[]
  let best := (scanSliceTimeM sliceR (Y.length + 1) (X.length + 1) ((0 : ℕ), Y.length)).ret
  match best.1 with
  | ⊥ => []
  | WithBot.some L => (Y.take best.2).drop (best.2 - L)

/-- **Correctness of the paper's `maxLength`/`lastIndexOnY` loop (`main.tex:275-280`)**:
whenever a valid CLCSSeqSStr string exists (matching line 275's *"if a longest string ...
exists"*), `clcsSeqSStrLoop X Y P` returns an optimal CLCSSeqSStr solution. -/
theorem clcsSeqSStrLoop_spec [DecidableEq α] {X Y P : List α}
    (hex : ∃ Z : List α, IsCommonSubseqSubstr X Y P Z) :
    IsOptimalCLCSSeqSStr X Y P (clcsSeqSStrLoop X Y P) := by
  rcases hex with ⟨Z₀, hZ₀⟩
  rcases exists_isOptimalCLCSSeqSStr_of_isCommonSubseqSubstr hZ₀ with ⟨U, hU⟩
  have hsh := buildDPTable_shape X Y P
  have hrlt : P.length < (buildDPTable X Y P).size := by rw [hsh.1]; omega
  have hslice : (buildDPTable X Y P).getD P.length #[] = (buildDPTable X Y P)[P.length]'hrlt :=
    array_getD_eq_getElem _ _ _ hrlt
  have hsup : (Finset.range (X.length + 1) ×ˢ Finset.range (Y.length + 1)).sup
      (fun p ↦ (((buildDPTable X Y P).getD P.length #[]).getD p.1 #[]).getD p.2 ⊥) =
      (U.length : WithBot ℕ) := by
    have h1 := scanSliceR_fst_eq_opt X Y P
    rw [scanSliceTimeM_fst, bot_sup_eq, hU.optCLCSSeqSStrLen_eq] at h1
    exact h1
  set best := (scanSliceTimeM ((buildDPTable X Y P).getD P.length #[])
    (Y.length + 1) (X.length + 1) ((0 : ℕ), Y.length)).ret with hbest
  have hfst : best.1 = (U.length : WithBot ℕ) := by
    rw [hbest, scanSliceTimeM_fst, hsup]
    exact sup_eq_right.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le _))
  have hmem := scanSliceTimeM_mem ((buildDPTable X Y P).getD P.length #[])
    (Y.length + 1) (X.length + 1) ((0 : ℕ), Y.length)
  unfold clcsSeqSStrLoop
  change IsOptimalCLCSSeqSStr X Y P (match best.1 with
    | ⊥ => []
    | WithBot.some L => (Y.take best.2).drop (best.2 - L))
  rw [hfst]
  change IsOptimalCLCSSeqSStr X Y P ((Y.take best.2).drop (best.2 - U.length))
  rcases hmem with heq | ⟨i, hi, j, hj, heq⟩
  · have hU0 : U.length = 0 := WithBot.coe_injective (hfst.symm.trans (congrArg Prod.fst heq))
    have hUnil : U = [] := List.eq_nil_of_length_eq_zero hU0
    have hbest2 : best.2 = Y.length := congrArg Prod.snd heq
    rw [hU0, hbest2, Nat.sub_zero]
    have hdrop : (Y.take Y.length).drop Y.length = [] := by simp
    rw [hdrop, ← hUnil]
    exact hU
  · have hiLe : i ≤ X.length := Nat.le_of_lt_succ hi
    have hjLe : j ≤ Y.length := Nat.le_of_lt_succ hj
    have hjEq : best.2 = j := congrArg Prod.snd heq
    have hvEq : (((buildDPTable X Y P).getD P.length #[]).getD i #[]).getD j ⊥ =
        (U.length : WithBot ℕ) := (congrArg Prod.fst heq).symm.trans hfst
    have hi' : i < ((buildDPTable X Y P)[P.length]'hrlt).size := by
      rw [(hsh.2 P.length hrlt).1]; omega
    have hj' : j < (((buildDPTable X Y P)[P.length]'hrlt)[i]'hi').size := by
      rw [(hsh.2 P.length hrlt).2 i hi']; omega
    rw [hslice, array_getD_eq_getElem _ i #[] hi', array_getD_eq_getElem _ j ⊥ hj'] at hvEq
    rw [buildDPTable_getElem X Y P P.length le_rfl i hiLe j hjLe] at hvEq
    rcases optSuffixLen_eq_coe_iff.mp hvEq with ⟨Z, hZ, hZlen⟩
    have hZeq : Z = (Y.take best.2).drop (best.2 - U.length) := by
      rw [hZ.eq_take_drop_of_le hjLe, hZlen, hjEq]
    rw [← hZeq]
    refine ⟨by simpa using hZ.1.to_isCommonSubseqSubstr, fun W hW ↦ ?_⟩
    rw [hZlen]
    exact hU.2 W hW

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate intended-domain witness exercising a 4-letter alphabet and a Case 5 cell
(`X = [0, 1, 0, 2, 3]`, `Y = [3, 0, 1, 2]`, `P = [0, 2]`): `clcsSeqSStr` returns `some [0, 1, 2]`,
which is strictly optimal of length `3`. -/
theorem witness_feasible_nontrivial :
    let X : List (Fin 4) := [0, 1, 0, 2, 3]
    let Y : List (Fin 4) := [3, 0, 1, 2]
    let P : List (Fin 4) := [0, 2]
    clcsSeqSStr X Y P = some [0, 1, 2] ∧
    clcsSeqSStrLoop X Y P = [0, 1, 2] ∧
    IsOptimalCLCSSeqSStr X Y P [0, 1, 2] := by
  have hres : clcsSeqSStr ([0, 1, 0, 2, 3] : List (Fin 4)) [3, 0, 1, 2] [0, 2] =
      some [0, 1, 2] := by decide
  have hloop : clcsSeqSStrLoop ([0, 1, 0, 2, 3] : List (Fin 4)) [3, 0, 1, 2] [0, 2] =
      [0, 1, 2] := by decide
  exact ⟨hres, hloop, clcsSeqSStr_spec hres⟩

/-- Non-degenerate infeasible witness: `P = [0, 2]` is a subsequence of `X = [0, 1, 2]` and of
`Y = [0, 3, 2]` separately, yet no substring of `Y` containing `P` is a subsequence of `X`, so
`clcsSeqSStr X Y P = none`. -/
theorem witness_infeasible_nontrivial :
    let X : List (Fin 4) := [0, 1, 2]
    let Y : List (Fin 4) := [0, 3, 2]
    let P : List (Fin 4) := [0, 2]
    P.Sublist X ∧ P.Sublist Y ∧
    clcsSeqSStr X Y P = none ∧
    ¬ ∃ Z : List (Fin 4), IsCommonSubseqSubstr X Y P Z := by
  have hnone : clcsSeqSStr ([0, 1, 2] : List (Fin 4)) [0, 3, 2] [0, 2] = none := by decide
  have hno : ¬ ∃ Z : List (Fin 4), IsCommonSubseqSubstr [0, 1, 2] [0, 3, 2] [0, 2] Z := by
    rw [← clcsSeqSStr_isSome_iff, hnone]
    simp
  refine ⟨?_, ?_, hnone, hno⟩
  · exact List.Sublist.cons_cons 0 (List.Sublist.cons 1 (List.Sublist.cons_cons 2
      (List.nil_sublist _)))
  · exact List.Sublist.cons_cons 0 (List.Sublist.cons 3 (List.Sublist.cons_cons 2
      (List.nil_sublist _)))

/-- Non-degenerate empty-constraint (`P = []`) witness demonstrating the reduction to LCSSeqSStr
(`main.tex:251-253`). -/
theorem witness_empty_constraint :
    let X : List (Fin 3) := [0, 2, 1, 2]
    let Y : List (Fin 3) := [1, 0, 1, 2]
    clcsSeqSStr X Y [] = some [0, 1, 2] ∧
    IsOptimalCLCSSeqSStr X Y [] [0, 1, 2] := by
  have hres : clcsSeqSStr ([0, 2, 1, 2] : List (Fin 3)) [1, 0, 1, 2] [] = some [0, 1, 2] := by
    decide
  exact ⟨hres, clcsSeqSStr_spec hres⟩

end Papers.arxiv_2308_01322
