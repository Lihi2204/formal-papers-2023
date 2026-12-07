module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v1,
   https://arxiv.org/abs/2302.09798v1, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09798.Classification
public import Papers.arxiv_2302_09798.TwoBalls

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Code Constructions for `N ∈ {n + 4, n + 5}`

This module formalizes the second half of Section 4 of Ye, Liu, Zhang, and Ge
(`arXiv:2302.09798`): the inversion-count shift identity `eq_inv`, the bounded-period-free
density lower bound `lem_zq`, the embedding of `np4Code` and `np5Code` into the
Cai–Kiah–Nguyen–Wang `(n, 2; B^{I(1)})`-insertion reconstruction code, the `(n, n + 4)` code
construction and redundancy upper bound `thm_construction1`, the `(n, n + 5)` code
construction `np5Code`, and the parity discrepancy and sharp repair for `np5Code`'s parameter `P`,
all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.09798».eq_inv`, `boundedPeriodFreeSet_mono`, `lem_zq`: inversion-count
  shift difference, bounded-period-free monotonicity, and Chee–Gabrys–Kiah–Yaakobi density
  lower bound.
* `Papers.«arxiv-2302.09798».mem_caiInsertionCode_zmod2_iff`,
  `np4Code_subset_caiInsertionCode`, `np5Code_subset_caiInsertionCode`,
  `caiInsertionCode_isInsertionReconstructionCode_one_two`,
  `caiInsertionCode_isInsertionReconstructionCode_np6`: bridge to the
  Cai–Kiah–Nguyen–Wang `(n, 2; B^{I(1)})`- and `(n, n + 6; B^{I(2)})`-reconstruction codes.
* `Papers.«arxiv-2302.09798».thm_construction1_isCode`, `thm_construction1_redundancy`,
  `thm_construction1`, `optimalInsertionRedundancy_np4_np5_asymptotic`: correctness,
  pigeonhole cardinality, and `log₂ log₂ n + Θ(1)` optimal redundancy bounds for
  `N ∈ {n + 4, n + 5}`.
* `Papers.arxiv_2302_09798.np4Code_isInsertionReconstructionCode_np5`,
  `np5Code_isInsertionReconstructionCode`, `erratum_np5_two_mul_P_eq_three_clog_add_nine_false`,
  `np5Code_redundancy_repaired`, `np4Code_np5Code_witness`: `(n, n + 5)` code correctness,
  parity discrepancy disproof at `n = 4`, sharp repair `P = (3 * Nat.clog 2 n + 10) / 2`, and
  concrete non-vacuity witnesses.

## Source correspondence

* `RC_2insertion.tex`: L779 (`\label{eq_inv}`), L782
  (monotonicity), L784 (`\label{lem_zq}`), L792–794 (`\mathcal{C}_1`), L802–803 (`n + 6`
  bridge), L812–845 (`\label{thm_construction1}`), L847–848 (`\mathcal{C}_2` remark).

## Formalization notes

* `RC_2insertion.tex:848`: the paper specifies `2 * P = 3 * ⌈log₂ n⌉ + 9`,
  which has no integer solution `P` whenever `⌈log₂ n⌉` is even (e.g. `n = 4`, `⌈log₂ 4⌉ = 2`);
  formalized in `erratum_np5_two_mul_P_eq_three_clog_add_nine_false` and repaired sharply by
  `P = (3 * Nat.clog 2 n + 10) / 2` in `np5Code_redundancy_repaired`.
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Inversion-count shift identity and bounded-period-free density -/

/-- Inversion-count difference identity for a single Type-B-like two-bit shift:
`|Inv(u a ā v ā w) - Inv(u ā v ā a w)| = |Inv(a ā v ā) - Inv(ā v ā a)| = v.count ā + 2`. -/
theorem eq_inv (u v w : List (ZMod 2)) (a : ZMod 2) :
    Int.natAbs ((invCount (u ++ [a, compBit a] ++ v ++ [compBit a] ++ w) : ℤ) -
        (invCount (u ++ [compBit a] ++ v ++ [compBit a, a] ++ w) : ℤ)) =
      Int.natAbs ((invCount ([a, compBit a] ++ v ++ [compBit a]) : ℤ) -
        (invCount ([compBit a] ++ v ++ [compBit a, a]) : ℤ)) ∧
    Int.natAbs ((invCount ([a, compBit a] ++ v ++ [compBit a]) : ℤ) -
        (invCount ([compBit a] ++ v ++ [compBit a, a]) : ℤ)) =
      v.count (compBit a) + 2 := by
  have h1 := invCount_shift_diff u v w a
  have h2 := invCount_shift_diff [] v [] a
  simp only [List.nil_append, List.append_nil] at h2
  exact ⟨h1.trans h2.symm, h2⟩

/-- Monotonicity of bounded-period-free binary word sets `R(n, l, t)`: decreasing `l` and
increasing `t` yields a superset. -/
theorem boundedPeriodFreeSet_mono {n l₁ l₂ t₁ t₂ : ℕ} (hl : l₂ ≤ l₁) (ht : t₁ ≤ t₂) :
    Set.boundedPeriodFreeSet (ZMod 2) n l₁ t₁ ⊆
      Set.boundedPeriodFreeSet (ZMod 2) n l₂ t₂ :=
  Set.boundedPeriodFreeSet_subset_of_le (ZMod 2) n hl ht

/-- Chee–Gabrys–Kiah–Yaakobi density bound: for `1 ≤ l` and `Nat.clog 2 n + l + 1 ≤ t`, at
least `2 ^ (n - 1)` binary words of length `n` belong to `R(n, l, t)`. -/
theorem lem_zq {n l t : ℕ} (_hl : 1 ≤ l) (ht : Nat.clog 2 n + l + 1 ≤ t) :
    (2 : ℕ) ^ (n - 1) ≤ (Set.boundedPeriodFreeSet (ZMod 2) n l t).ncard :=
  Set.ncard_boundedPeriodFreeSet_ge (by simp : Fintype.card (ZMod 2) = 2) ht

/-! ### 2. Bridge to the Cai–Kiah–Nguyen–Wang `(n, 2; B^{I(1)})`-code `C₁` -/

/-- Membership characterization of the binary Cai–Kiah–Nguyen–Wang code over `ZMod 2` with
`bitLinearOrder` in terms of `boundedPeriodFreeSet`, `invCount`, and `hammingWeight`. -/
theorem mem_caiInsertionCode_zmod2_iff {n P : ℕ} {c : ZMod (1 + P)} {d : ZMod 2}
    {x : Fin n → ZMod 2} :
    x ∈ @Set.caiInsertionReconstructionCode (ZMod 2) bitLinearOrder _ n P c d ↔
      x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 2 (2 * P) ∧
        (invCount (List.ofFn x) : ZMod (1 + P)) = c ∧
        (hammingWeight x : ZMod 2) = d := by
  rw [@Set.mem_caiInsertionReconstructionCode_iff (ZMod 2) bitLinearOrder _,
    Set.mem_boundedPeriodFreeSet_iff, invCount_def, hammingWeight_eq_nonMin]

/-- `np4Code n P c d` is a subcode of the Cai–Kiah–Nguyen–Wang `(1, 2)`-code over `ZMod 2`. -/
theorem np4Code_subset_caiInsertionCode (n P : ℕ) (c : ZMod (1 + P)) (d : ZMod 2) :
    np4Code n P c d ⊆
      @Set.caiInsertionReconstructionCode (ZMod 2) bitLinearOrder _ n P c d := by
  intro x hx
  rw [mem_np4Code_iff, Set.mem_boundedPeriodFreeSet_iff] at hx
  rw [mem_caiInsertionCode_zmod2_iff, Set.mem_boundedPeriodFreeSet_iff]
  exact ⟨hx.1.mono (by decide) (by omega), hx.2.1, hx.2.2⟩

/-- `np5Code n P c d` is a subcode of the Cai–Kiah–Nguyen–Wang `(1, 2)`-code over `ZMod 2`. -/
theorem np5Code_subset_caiInsertionCode (n P : ℕ) (c : ZMod (1 + P)) (d : ZMod 2) :
    np5Code n P c d ⊆
      @Set.caiInsertionReconstructionCode (ZMod 2) bitLinearOrder _ n P c d := by
  intro x hx
  rw [mem_np5Code_iff, Set.mem_boundedPeriodFreeSet_iff] at hx
  rw [mem_caiInsertionCode_zmod2_iff, Set.mem_boundedPeriodFreeSet_iff]
  exact ⟨hx.1.mono le_rfl (by omega), hx.2.1, hx.2.2⟩

/-- The Cai–Kiah–Nguyen–Wang code over `ZMod 2` is an `(n, 2; B^{I(1)})`-reconstruction code. -/
theorem caiInsertionCode_isInsertionReconstructionCode_one_two (n P : ℕ)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode
      (@Set.caiInsertionReconstructionCode (ZMod 2) bitLinearOrder _ n P c d) 1 2 := by
  convert @Set.isInsertionReconstructionCode_caiInsertionReconstructionCode (ZMod 2)
    bitLinearOrder _ (by simp) n P c d

/-- For `4 ≤ n`, the Cai–Kiah–Nguyen–Wang code over `ZMod 2` is an
`(n, n + 6; B^{I(2)})`-reconstruction code. -/
theorem caiInsertionCode_isInsertionReconstructionCode_np6 {n : ℕ} (hn : 4 ≤ n) (P : ℕ)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode
      (@Set.caiInsertionReconstructionCode (ZMod 2) bitLinearOrder _ n P c d) 2 (n + 6) :=
  isInsertionReconstructionCode_two_of_one_two hn (by omega)
    (caiInsertionCode_isInsertionReconstructionCode_one_two n P c d)

/-- `np4Code n P c d` is an `(n, 2; B^{I(1)})`-insertion reconstruction code. -/
theorem np4Code_isInsertionReconstructionCode_one_two (n P : ℕ)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode (np4Code n P c d) 1 2 :=
  (caiInsertionCode_isInsertionReconstructionCode_one_two n P c d).subset
    (np4Code_subset_caiInsertionCode n P c d)

/-- For `4 ≤ n`, `np4Code n P c d` is an `(n, n + 6; B^{I(2)})`-insertion reconstruction code. -/
theorem np4Code_isInsertionReconstructionCode_np6 {n : ℕ} (hn : 4 ≤ n) (P : ℕ)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode (np4Code n P c d) 2 (n + 6) :=
  isInsertionReconstructionCode_two_of_one_two hn (by omega)
    (np4Code_isInsertionReconstructionCode_one_two n P c d)

/-- `np5Code n P c d` is an `(n, 2; B^{I(1)})`-insertion reconstruction code. -/
theorem np5Code_isInsertionReconstructionCode_one_two (n P : ℕ)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode (np5Code n P c d) 1 2 :=
  (caiInsertionCode_isInsertionReconstructionCode_one_two n P c d).subset
    (np5Code_subset_caiInsertionCode n P c d)

/-- For `4 ≤ n`, `np5Code n P c d` is an `(n, n + 6; B^{I(2)})`-insertion reconstruction code. -/
theorem np5Code_isInsertionReconstructionCode_np6 {n : ℕ} (hn : 4 ≤ n) (P : ℕ)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode (np5Code n P c d) 2 (n + 6) :=
  isInsertionReconstructionCode_two_of_one_two hn (by omega)
    (np5Code_isInsertionReconstructionCode_one_two n P c d)

/-! ### 3. Periodic-block, count, and Type-B reduction helpers -/

private lemma hasBoundedPeriod_wordPow {α : Type*} (u : List α) (hu : 1 ≤ u.length)
    {j : ℕ} (hj : 1 ≤ j) : (wordPow u j).HasBoundedPeriod u.length := by
  rcases j with _ | k
  · omega
  · rw [List.hasBoundedPeriod_iff_take_eq_drop, length_wordPow]
    refine ⟨hu, by nlinarith, ?_⟩
    have htake : (wordPow u (k + 1)).take ((k + 1) * u.length - u.length) = wordPow u k := by
      rw [wordPow_succ, show (k + 1) * u.length - u.length = (wordPow u k).length by
        rw [length_wordPow, Nat.succ_mul, Nat.add_sub_cancel]]
      exact List.take_left
    have hdrop : (wordPow u (k + 1)).drop u.length = wordPow u k := by
      rw [wordPow_succ_left]
      exact List.drop_left
    exact htake.trans hdrop.symm

private lemma wordPow_mul_le_of_isBoundedPeriodFree {α : Type*} {w : List α} (u : List α)
    {l t : ℕ} (j : ℕ) (hw : w.IsBoundedPeriodFree l t) (hinf : wordPow u j <:+: w)
    (hu1 : 1 ≤ u.length) (hul : u.length ≤ l) : j * u.length ≤ t := by
  rcases j with _ | k
  · simp
  · have hlen := (List.isBoundedPeriodFree_iff l t w).mp hw (wordPow u (k + 1)) hinf
      u.length hu1 hul (hasBoundedPeriod_wordPow u hu1 (by omega))
    rwa [length_wordPow] at hlen

private lemma replicate_le_of_isBoundedPeriodFree {α : Type*} {w : List α} {l t j : ℕ} {c : α}
    (hw : w.IsBoundedPeriodFree l t) (hl : 1 ≤ l) (hinf : List.replicate j c <:+: w) :
    j ≤ t := by
  rcases j with _ | k
  · simp
  · have hper : (List.replicate (k + 1) c).HasBoundedPeriod 1 := by
      rw [List.hasBoundedPeriod_iff_getElem]
      refine ⟨le_rfl, by simp, fun i hi ↦ by simp⟩
    have hlen := (List.isBoundedPeriodFree_iff l t w).mp hw (List.replicate (k + 1) c) hinf
      1 le_rfl hl hper
    simpa using hlen

private lemma count_wordPow {α : Type*} [DecidableEq α] (u : List α) (c : α) :
    ∀ k : ℕ, (wordPow u k).count c = k * u.count c
  | 0 => by simp
  | k + 1 => by rw [wordPow_succ, List.count_append, count_wordPow u c k, Nat.succ_mul]

private lemma count_pair_one (a : ZMod 2) :
    ([a, compBit a] : List (ZMod 2)).count 1 = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp only [compBit_zero, compBit_one] <;> decide

private lemma count_pair_compBit (a : ZMod 2) :
    ([a, compBit a] : List (ZMod 2)).count (compBit a) = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp only [compBit_zero, compBit_one] <;> decide

private lemma count_pair_compBit_rev (a : ZMod 2) :
    ([compBit a, a] : List (ZMod 2)).count (compBit a) = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp only [compBit_zero, compBit_one] <;> decide

private lemma count_triple_aba (a : ZMod 2) :
    ([a, compBit a, a] : List (ZMod 2)).count (compBit a) = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp only [compBit_zero, compBit_one] <;> decide

private lemma count_triple_bab (a : ZMod 2) :
    ([compBit a, a, compBit a] : List (ZMod 2)).count (compBit a) = 2 := by
  rcases zmod2_cases a with rfl | rfl <;> simp only [compBit_zero, compBit_one] <;> decide

private lemma count_self_compBit (a : ZMod 2) :
    ([a] : List (ZMod 2)).count (compBit a) = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> simp only [compBit_zero, compBit_one] <;> decide

private lemma count_replicate_compBit (a : ZMod 2) (j : ℕ) :
    (List.replicate j a).count (compBit a) = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [List.count_replicate]

private lemma compBit_eq_of_singleton_count_one_zmod2 {a b : ZMod 2}
    (h : (([b] : List (ZMod 2)).count 1 : ZMod 2) =
      (([compBit a] : List (ZMod 2)).count 1 : ZMod 2)) :
    a = compBit b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp at h ⊢

private lemma typeB_ordered_reduction {n P l t : ℕ} {x y : Fin n → ZMod 2}
    (hl : 2 ≤ l) (hne : x ≠ y)
    (hbp : (List.ofFn x).IsBoundedPeriodFree l t)
    (hinv : (invCount (List.ofFn x) : ZMod (1 + P)) = (invCount (List.ofFn y) : ZMod (1 + P)))
    (hhw : (hammingWeight x : ZMod 2) = (hammingWeight y : ZMod 2))
    (hn1 : (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card = 1)
    {u v w : List (ZMod 2)} {a b : ZMod 2}
    (hx_eq : List.ofFn x = u ++ [a, compBit a] ++ v ++ [b] ++ w)
    (hy_eq : List.ofFn y = u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) :
    (1 + P ∣ v.count (compBit a) + 2) ∧
      ((List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card = n + 5 →
        ∃ i j : ℕ, 2 * i ≤ t ∧ 2 * j ≤ t ∧ v.count (compBit a) = i + j) ∧
      ((List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card = n + 4 →
        3 ≤ l →
        ∃ i j k : ℕ, 2 * i ≤ t ∧ 2 * k ≤ t ∧
          ((j ≤ t ∧ v.count (compBit a) = i + j + k) ∨
           v.count (compBit a) = i + k ∨
           (3 * j ≤ t ∧ v.count (compBit a) = i + 2 * j + k) ∨
           (3 * j ≤ t ∧ v.count (compBit a) = i + j + k))) := by
  have hlne : List.ofFn x ≠ List.ofFn y := fun h ↦ hne (List.ofFn_inj.mp h)
  have hnA : ¬ List.TypeAConfusable (List.ofFn x) (List.ofFn y) := by
    rw [← lem_typA List.length_ofFn List.length_ofFn hlne]
    omega
  have hrsv : ¬ rsvCondition a b v := by
    rw [← prop_summary_two u v w a b]
    rwa [← hx_eq, ← hy_eq]
  have hab : a = compBit b := by
    rw [hammingWeight_eq_count_one, hammingWeight_eq_count_one] at hhw
    have hcx := congrArg (List.count 1) hx_eq
    have hcy := congrArg (List.count 1) hy_eq
    simp only [List.count_append, count_pair_one] at hcx hcy
    have hmod : (([b] : List (ZMod 2)).count 1 : ZMod 2) =
        (([compBit a] : List (ZMod 2)).count 1 : ZMod 2) := by
      have hcast : ((u.count 1 + 1 + v.count 1 + ([b] : List (ZMod 2)).count 1 +
            w.count 1 : ℕ) : ZMod 2) =
          ((u.count 1 + ([compBit a] : List (ZMod 2)).count 1 + v.count 1 + 1 +
            w.count 1 : ℕ) : ZMod 2) := by
        simpa only [← hcx, ← hcy] using hhw
      push_cast at hcast
      linear_combination hcast
    exact compBit_eq_of_singleton_count_one_zmod2 hmod
  have hba : b = compBit a := compBit_eq_iff.mp hab.symm
  have hdvd : 1 + P ∣ v.count (compBit a) + 2 := by
    have hdvd0 : 1 + P ∣ Int.natAbs ((invCount (List.ofFn x) : ℤ) -
        (invCount (List.ofFn y) : ℤ)) :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by push_cast; rw [hinv, sub_self]))
    have hx' : List.ofFn x = u ++ [a, compBit a] ++ v ++ [compBit a] ++ w := by
      simpa [hba] using hx_eq
    have hy' : List.ofFn y = u ++ [compBit a] ++ v ++ [compBit a, a] ++ w := by
      simpa [hba, compBit_compBit] using hy_eq
    rw [hx', hy', (eq_inv u v w a).1, (eq_inv u v w a).2] at hdvd0
    exact hdvd0
  have hv_inf : v <:+: List.ofFn x := by
    rw [hx_eq]
    exact ⟨u ++ [a, compBit a], [b] ++ w, by simp [List.append_assoc]⟩
  have hvbp : v.IsBoundedPeriodFree l t := hbp.infix hv_inf
  let n' := ([a, compBit a] ++ v ++ [b]).length
  have hn'3 : 3 ≤ n' := by simp [n']
  have hvlen : v.length = n' - 3 := by simp [n']
  have hred := lem_reduced_card_iff (n := n) (n' := n') u v w a b
    (by rw [← hx_eq, List.length_ofFn]) rfl (by rwa [← hx_eq, ← hy_eq])
  rw [← hx_eq, ← hy_eq] at hred
  have hcls := thm_classification1 hn'3 a b v hvlen hrsv
  refine ⟨hdvd, fun hc5 ↦ ?_, fun hc4 hl3 ↦ ?_⟩
  · have hc5' : (List.insertionBall ([a, compBit a] ++ v ++ [b]) 2 ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 2).card = n' + 5 :=
      hred.2.mp hc5
    rcases hcls.1.mp hc5' with ⟨hab', _⟩ | ⟨_, i, j, rfl | rfl⟩
    · exact absurd (hab'.symm.trans hab) (ne_compBit b)
    · have hi : 2 * i ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [a, compBit a] i hvbp
          ⟨[], wordPow [compBit a, a] j, rfl⟩ (by simp) hl
      have hj : 2 * j ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [compBit a, a] j hvbp
          ⟨wordPow [a, compBit a] i, [], List.append_nil _⟩ (by simp) hl
      refine ⟨i, j, hi, hj, ?_⟩
      simp only [List.count_append, count_wordPow, count_pair_compBit,
        count_pair_compBit_rev, mul_one]
    · have hi : 2 * i ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [a, compBit a] i hvbp
          ⟨[], [a, a] ++ wordPow [compBit a, a] j, (List.append_assoc _ _ _).symm⟩ (by simp) hl
      have hj : 2 * j ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [compBit a, a] j hvbp
          ⟨wordPow [a, compBit a] i ++ [a, a], [], List.append_nil _⟩ (by simp) hl
      refine ⟨i, j, hi, hj, ?_⟩
      simp only [List.count_append, count_wordPow, count_pair_compBit,
        count_pair_compBit_rev, mul_one]
      rw [show ([a, a] : List (ZMod 2)) = [a] ++ [a] from rfl, List.count_append,
        count_self_compBit]
      ring
  · have hc4' : (List.insertionBall ([a, compBit a] ++ v ++ [b]) 2 ∩
        List.insertionBall ([compBit a] ++ v ++ [b, compBit b]) 2).card = n' + 4 :=
      hred.1.mp hc4
    have htab := hcls.2.mp hc4'
    rw [tableC1Pred_def] at htab
    rcases htab with ⟨hab', _⟩ | ⟨_, i, j, k,
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · exact absurd (hab'.symm.trans hab) (ne_compBit b)
    · have hi : 2 * i ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [a, compBit a] i hvbp
          ⟨[], List.replicate j (compBit a) ++ wordPow [compBit a, a] k,
            (List.append_assoc _ _ _).symm⟩ (by simp) hl
      have hk : 2 * k ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [compBit a, a] k hvbp
          ⟨wordPow [a, compBit a] i ++ List.replicate j (compBit a), [],
            List.append_nil _⟩ (by simp) hl
      have hj : j ≤ t := replicate_le_of_isBoundedPeriodFree hvbp (by omega)
        ⟨wordPow [a, compBit a] i, wordPow [compBit a, a] k, rfl⟩
      refine ⟨i, j, k, hi, hk, Or.inl ⟨hj, ?_⟩⟩
      simp only [List.count_append, count_wordPow, count_pair_compBit,
        count_pair_compBit_rev, mul_one, List.count_replicate, beq_self_eq_true, ↓reduceIte]
    · have hi : 2 * i ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [a, compBit a] i hvbp
          ⟨[], List.replicate j a ++ wordPow [compBit a, a] k,
            (List.append_assoc _ _ _).symm⟩ (by simp) hl
      have hk : 2 * k ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [compBit a, a] k hvbp
          ⟨wordPow [a, compBit a] i ++ List.replicate j a, [], List.append_nil _⟩ (by simp) hl
      refine ⟨i, j, k, hi, hk, Or.inr (Or.inl ?_)⟩
      simp only [List.count_append, count_wordPow, count_pair_compBit,
        count_pair_compBit_rev, mul_one, count_replicate_compBit, Nat.add_zero]
    · have hi : 2 * i ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [a, compBit a] i hvbp
          ⟨[], wordPow [compBit a, a, compBit a] j ++ wordPow [compBit a, a] k,
            (List.append_assoc _ _ _).symm⟩ (by simp) hl
      have hj : 3 * j ≤ t := by
        simpa [Nat.mul_comm] using
          wordPow_mul_le_of_isBoundedPeriodFree [compBit a, a, compBit a] j hvbp
            ⟨wordPow [a, compBit a] i, wordPow [compBit a, a] k, rfl⟩ (by simp) hl3
      have hk : 2 * k ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [compBit a, a] k hvbp
          ⟨wordPow [a, compBit a] i ++ wordPow [compBit a, a, compBit a] j, [],
            List.append_nil _⟩ (by simp) hl
      refine ⟨i, j, k, hi, hk, Or.inr (Or.inr (Or.inl ⟨hj, ?_⟩))⟩
      simp only [List.count_append, count_wordPow, count_pair_compBit,
        count_triple_bab, count_pair_compBit_rev, mul_one]
      ring
    · have hi : 2 * i ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [a, compBit a] i hvbp
          ⟨[], [a] ++ wordPow [a, compBit a, a] j ++ wordPow [a, compBit a] k ++ [a],
            by simp only [List.nil_append, List.append_assoc]⟩ (by simp) hl
      have hj : 3 * j ≤ t := by
        simpa [Nat.mul_comm] using
          wordPow_mul_le_of_isBoundedPeriodFree [a, compBit a, a] j hvbp
            ⟨wordPow [a, compBit a] i ++ [a], wordPow [a, compBit a] k ++ [a],
              (List.append_assoc _ _ _).symm⟩ (by simp) hl3
      have hk : 2 * k ≤ t := by
        simpa [Nat.mul_comm] using wordPow_mul_le_of_isBoundedPeriodFree [a, compBit a] k hvbp
          ⟨wordPow [a, compBit a] i ++ [a] ++ wordPow [a, compBit a, a] j, [a], rfl⟩
          (by simp) hl
      refine ⟨i, j, k, hi, hk, Or.inr (Or.inr (Or.inr ⟨hj, ?_⟩))⟩
      have hcnt1 : ([a] : List (ZMod 2)).count (compBit a) = 0 := count_self_compBit a
      simp only [List.count_append, count_wordPow, count_pair_compBit,
        count_triple_aba, hcnt1, mul_one, Nat.add_zero]

private lemma exists_typeB_card_one_of_ge {n : ℕ} (hn : 4 ≤ n) {x y : Fin n → ZMod 2}
    (hne : x ≠ y)
    (h1_lt : (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card < 2)
    (h2_ge : n + 4 ≤
      (List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card) :
    (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card = 1 ∧
      TypeBConfusable (List.ofFn x) (List.ofFn y) := by
  have hlne : List.ofFn x ≠ List.ofFn y := fun h ↦ hne (List.ofFn_inj.mp h)
  have htri := lem_max2 hn List.length_ofFn List.length_ofFn hlne
  have h0 :
      (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card ≠ 0 := by
    intro h0'
    have hle6 := htri.2.2.mp h0'
    omega
  have h1 : (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card = 1 :=
    by omega
  exact ⟨h1, lem_typB List.length_ofFn List.length_ofFn h1⟩

private lemma exists_code_card_ge_pigeonhole {n P l t : ℕ}
    (ht : Nat.clog 2 n + l + 1 ≤ t) :
    ∃ (c : ZMod (1 + P)) (d : ZMod 2) (C : Finset (Fin n → ZMod 2)),
      (C : Set (Fin n → ZMod 2)) =
        {x | x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l t ∧
          (invCount (List.ofFn x) : ZMod (1 + P)) = c ∧
          (hammingWeight x : ZMod 2) = d} ∧
      (2 : ℝ) ^ (n - 1) / (2 * (1 + (P : ℝ))) ≤ (C.card : ℝ) := by
  classical
  have : NeZero (1 + P) := ⟨by omega⟩
  let R : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x ↦ x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l t
  have hR_coe : (R : Set (Fin n → ZMod 2)) = Set.boundedPeriodFreeSet (ZMod 2) n l t := by
    ext x; simp [R]
  have hR_card : 2 ^ (n - 1) ≤ R.card := by
    rw [← Set.ncard_coe_finset, hR_coe]
    exact Set.ncard_boundedPeriodFreeSet_ge (by simp : Fintype.card (ZMod 2) = 2) ht
  let g : (Fin n → ZMod 2) → ZMod (1 + P) × ZMod 2 := fun x ↦
    ((invCount (List.ofFn x) : ZMod (1 + P)), (hammingWeight x : ZMod 2))
  let fib (p : ZMod (1 + P) × ZMod 2) : Finset (Fin n → ZMod 2) := R.filter fun x ↦ g x = p
  have hsum : (∑ p : ZMod (1 + P) × ZMod 2, (fib p).card) = R.card := by
    simpa [fib] using Finset.sum_card_fiberwise_eq_card_filter
      (s := R) (t := (Finset.univ : Finset (ZMod (1 + P) × ZMod 2))) (g := g)
  have hex : ∃ p : ZMod (1 + P) × ZMod 2,
      (2 : ℝ) ^ (n - 1) / (2 * (1 + (P : ℝ))) ≤ ((fib p).card : ℝ) := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ hlt p
    have hsum_lhs : (∑ p : ZMod (1 + P) × ZMod 2, ((fib p).card : ℝ)) = (R.card : ℝ) := by
      exact_mod_cast hsum
    have hcard_prod : (Fintype.card (ZMod (1 + P) × ZMod 2) : ℝ) = 2 * (1 + (P : ℝ)) := by
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      push_cast; ring
    have hpos : (0 : ℝ) < 1 + (P : ℝ) := by positivity
    have hsum_rhs : (∑ _p : ZMod (1 + P) × ZMod 2,
        (2 : ℝ) ^ (n - 1) / (2 * (1 + (P : ℝ)))) = (2 : ℝ) ^ (n - 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]
      field_simp
    rw [hsum_lhs, hsum_rhs] at hsum_lt
    have hR_real : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_card
    push_cast at hR_real
    linarith
  rcases hex with ⟨⟨c, d⟩, hcard⟩
  refine ⟨c, d, fib (c, d), ?_, hcard⟩
  ext x
  simp only [fib, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, R, g, Prod.mk.injEq]

private lemma optimalInsertionRedundancy_le_of_card_ge {n N P : ℕ} (hn : 1 ≤ n)
    {C : Finset (Fin n → ZMod 2)}
    (hC : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 N)
    (hcard : (2 : ℝ) ^ (n - 1) / (2 * (1 + (P : ℝ))) ≤ (C.card : ℝ)) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤ Real.logb 2 ((P : ℝ) + 1) + 2 := by
  have hred := Set.optimalInsertionRedundancy_le_of_code hC
  rw [ZMod.card, Nat.cast_ofNat] at hred
  have hpow : (2 : ℝ) ^ n / (4 * ((P : ℝ) + 1)) =
      (2 : ℝ) ^ (n - 1) / (2 * (1 + (P : ℝ))) := by
    have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    rw [h2n]
    field_simp
    ring
  rw [← hpow] at hcard
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n / (4 * ((P : ℝ) + 1)) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hcard
  have h4 : (4 : ℝ) * ((P : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.logb_div (by positivity) h4, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) (by positivity),
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hlog
  norm_num at hlog
  linarith

/-! ### 4. The `(n, n + 4)` code construction `thm_construction1` -/

private lemma np4Code_contradiction_ordered {n P : ℕ} (hP : 6 ≤ P) (hdiv : 3 ∣ P)
    {c : ZMod (1 + P)} {d : ZMod 2} {x y : Fin n → ZMod 2} (hne : x ≠ y)
    (hx : x ∈ np4Code n P c d) (hy : y ∈ np4Code n P c d)
    (hn1 : (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card = 1)
    (hc_ge : n + 4 ≤
      (List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card)
    (hc_le : (List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card ≤
      n + 5)
    {u v w : List (ZMod 2)} {a b : ZMod 2}
    (hx_eq : List.ofFn x = u ++ [a, compBit a] ++ v ++ [b] ++ w)
    (hy_eq : List.ofFn y = u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) :
    False := by
  rw [mem_np4Code_iff, Set.mem_boundedPeriodFreeSet_iff] at hx hy
  obtain ⟨q, rfl⟩ := hdiv
  have hq2 : 2 ≤ q := by omega
  have hdiv3 : 3 * q / 3 = q := Nat.mul_div_right q (by decide)
  rw [hdiv3] at hx
  obtain ⟨hdvd, hc5, hc4⟩ := typeB_ordered_reduction (by decide : 2 ≤ 3) hne hx.1
    (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm) hn1 hx_eq hy_eq
  have hle_dvd : 1 + 3 * q ≤ v.count (compBit a) + 2 := Nat.le_of_dvd (by omega) hdvd
  rcases (by omega :
      (List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card = n + 5 ∨
      (List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card = n + 4) with
      h5 | h4
  · obtain ⟨i, j, hi, hj, hcnt⟩ := hc5 h5
    omega
  · obtain ⟨i, j, k, hi, hk, hrow⟩ := hc4 h4 le_rfl
    rcases hrow with ⟨hj, hcnt⟩ | hcnt | ⟨hj, hcnt⟩ | ⟨hj, hcnt⟩ <;> omega

/-- For `4 ≤ n`, `6 ≤ P`, and `3 ∣ P`, `np4Code n P c d` is an `(n, n + 4; B^{I(2)})`-insertion
reconstruction code. -/
theorem thm_construction1_isCode {n P : ℕ} (hn : 4 ≤ n) (hP : 6 ≤ P) (hdiv : 3 ∣ P)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode (np4Code n P c d) 2 (n + 4) := by
  have h12 := (Set.isInsertionReconstructionCode_iff_forall.mp
    (np4Code_isInsertionReconstructionCode_one_two n P c d)).2
  have hnp6 := (Set.isInsertionReconstructionCode_iff_forall.mp
    (np4Code_isInsertionReconstructionCode_np6 hn P c d)).2
  rw [Set.isInsertionReconstructionCode_iff_forall]
  refine ⟨by omega, fun x hx y hy hne ↦ ?_⟩
  by_contra! hge
  have hlt6 := hnp6 x hx y hy hne
  have hlt2 := h12 x hx y hy hne
  obtain ⟨h1, hB⟩ := exists_typeB_card_one_of_ge hn hne hlt2 hge
  rw [typeBConfusable_def] at hB
  rcases hB with ⟨_, _, _, u, v, w, a, b, ⟨hx_eq, hy_eq⟩ | ⟨hy_eq, hx_eq⟩⟩
  · exact np4Code_contradiction_ordered hP hdiv hne hx hy h1 hge (by omega) hx_eq hy_eq
  · exact np4Code_contradiction_ordered hP hdiv hne.symm hy hx (by rwa [Finset.inter_comm])
      (by rwa [Finset.inter_comm]) (by rw [Finset.inter_comm]; omega) hy_eq hx_eq

/-- For `4 ≤ n` and `P = 3 * Nat.clog 2 n + 12`, there exist `c`, `d`, and a finite code `C`
realizing `np4Code n P c d` as an `(n, n + 4; B^{I(2)})`-code of cardinality at least
`2 ^ (n - 1) / (2 * (1 + P))`, giving optimal redundancy at most `log₂(P + 1) + 2`. -/
theorem thm_construction1_redundancy {n : ℕ} (hn : 4 ≤ n) :
    let P := 3 * Nat.clog 2 n + 12
    ∃ (c : ZMod (1 + P)) (d : ZMod 2) (C : Finset (Fin n → ZMod 2)),
      (C : Set (Fin n → ZMod 2)) = np4Code n P c d ∧
      Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 (n + 4) ∧
      (2 : ℝ) ^ (n - 1) / (2 * (1 + (P : ℝ))) ≤ (C.card : ℝ) ∧
      Set.optimalInsertionRedundancy (ZMod 2) n 2 (n + 4) ≤ Real.logb 2 ((P : ℝ) + 1) + 2 := by
  intro P
  have hP6 : 6 ≤ P := by omega
  have hdiv : 3 ∣ P := ⟨Nat.clog 2 n + 4, by dsimp [P]; ring⟩
  have ht : Nat.clog 2 n + 3 + 1 ≤ P / 3 := by dsimp [P]; omega
  obtain ⟨c, d, C, hC_set, hcard⟩ := exists_code_card_ge_pigeonhole (P := P) ht
  have hC_np4 : (C : Set (Fin n → ZMod 2)) = np4Code n P c d := by
    rw [hC_set]; ext x; rw [mem_np4Code_iff]; rfl
  have hC_code : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 (n + 4) := by
    rw [hC_np4]
    exact thm_construction1_isCode hn hP6 hdiv c d
  exact ⟨c, d, C, hC_np4, hC_code, hcard,
    optimalInsertionRedundancy_le_of_card_ge (by omega) hC_code hcard⟩

/-- Combined correctness, cardinality, and redundancy upper bound for the `(n, n + 4)` code
construction `np4Code`. -/
theorem thm_construction1 {n : ℕ} (hn : 4 ≤ n) :
    (∀ P : ℕ, 6 ≤ P → 3 ∣ P → ∀ (c : ZMod (1 + P)) (d : ZMod 2),
      Set.IsInsertionReconstructionCode (np4Code n P c d) 2 (n + 4)) ∧
    (let P := 3 * Nat.clog 2 n + 12
     ∃ (c : ZMod (1 + P)) (d : ZMod 2) (C : Finset (Fin n → ZMod 2)),
       (C : Set (Fin n → ZMod 2)) = np4Code n P c d ∧
       Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 (n + 4) ∧
       (2 : ℝ) ^ (n - 1) / (2 * (1 + (P : ℝ))) ≤ (C.card : ℝ) ∧
       Set.optimalInsertionRedundancy (ZMod 2) n 2 (n + 4) ≤ Real.logb 2 ((P : ℝ) + 1) + 2) :=
  ⟨fun _ hP hdiv c d ↦ thm_construction1_isCode hn hP hdiv c d, thm_construction1_redundancy hn⟩

/-- Asymptotic `log₂ log₂ n + Θ(1)` optimal redundancy bounds for `N ∈ {n + 4, n + 5}`:
`ρ(n, 2, N) ≤ log₂(3 * log₂ n + 16) + 2` for `4 ≤ n`, and
`log₂(max 1 (⌊log₂ n / 4⌋)) - 1 ≤ ρ(n, 2, N)` for `16 ≤ n`. -/
theorem optimalInsertionRedundancy_np4_np5_asymptotic {n N : ℕ} (hn : 4 ≤ n)
    (hN : N = n + 4 ∨ N = n + 5) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
        Real.logb 2 (3 * Real.logb 2 (n : ℝ) + 16) + 2 ∧
      (16 ≤ n →
        Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N) := by
  obtain ⟨_, _, _, _, _, _, hred⟩ := thm_construction1_redundancy hn
  have hant : Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
      Set.optimalInsertionRedundancy (ZMod 2) n 2 (n + 4) :=
    Set.optimalInsertionRedundancy_antitone (ZMod 2) n 2 (by omega)
  have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast (by omega : 0 < n))]
    have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
      (by omega : Nat.clog 2 n - 1 < Nat.clog 2 n)
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.clog_pos (by decide) (by omega)), Nat.cast_one]
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by linarith
  have hpos_r : (0 : ℝ) < ((3 * Nat.clog 2 n + 12 : ℕ) : ℝ) + 1 := by positivity
  have harg : ((3 * Nat.clog 2 n + 12 : ℕ) : ℝ) + 1 ≤ 3 * Real.logb 2 (n : ℝ) + 16 := by
    push_cast; linarith
  have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_r harg
  exact ⟨hant.trans (hred.trans (by linarith)), (prop_summary1_np4_np5 hn hN).2⟩

/-! ### 5. The `(n, n + 5)` construction `np5Code`, parity discrepancy, and sharp repair -/

/-- For `4 ≤ n`, `6 ≤ P`, and `3 ∣ P`, `np4Code n P c d` is also an
`(n, n + 5; B^{I(2)})`-insertion reconstruction code. -/
theorem np4Code_isInsertionReconstructionCode_np5 {n P : ℕ} (hn : 4 ≤ n) (hP : 6 ≤ P)
    (hdiv : 3 ∣ P) (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode (np4Code n P c d) 2 (n + 5) :=
  isInsertionReconstructionCode_mono (by omega : n + 4 ≤ n + 5)
    (thm_construction1_isCode hn hP hdiv c d)

private lemma np5Code_contradiction_ordered {n P : ℕ} (hP : 4 ≤ P)
    {c : ZMod (1 + P)} {d : ZMod 2} {x y : Fin n → ZMod 2} (hne : x ≠ y)
    (hx : x ∈ np5Code n P c d) (hy : y ∈ np5Code n P c d)
    (hn1 : (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card = 1)
    (hc5 : (List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card = n + 5)
    {u v w : List (ZMod 2)} {a b : ZMod 2}
    (hx_eq : List.ofFn x = u ++ [a, compBit a] ++ v ++ [b] ++ w)
    (hy_eq : List.ofFn y = u ++ [compBit a] ++ v ++ [b, compBit b] ++ w) :
    False := by
  rw [mem_np5Code_iff, Set.mem_boundedPeriodFreeSet_iff] at hx hy
  obtain ⟨hdvd, hc5_fn, _⟩ := typeB_ordered_reduction le_rfl hne hx.1
    (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm) hn1 hx_eq hy_eq
  have hle_dvd : 1 + P ≤ v.count (compBit a) + 2 := Nat.le_of_dvd (by omega) hdvd
  obtain ⟨i, j, hi, hj, hcnt⟩ := hc5_fn hc5
  omega

/-- For `4 ≤ n` and `4 ≤ P`, `np5Code n P c d` is an `(n, n + 5; B^{I(2)})`-insertion
reconstruction code. -/
theorem np5Code_isInsertionReconstructionCode {n P : ℕ} (hn : 4 ≤ n) (hP : 4 ≤ P)
    (c : ZMod (1 + P)) (d : ZMod 2) :
    Set.IsInsertionReconstructionCode (np5Code n P c d) 2 (n + 5) := by
  have h12 := (Set.isInsertionReconstructionCode_iff_forall.mp
    (np5Code_isInsertionReconstructionCode_one_two n P c d)).2
  have hnp6 := (Set.isInsertionReconstructionCode_iff_forall.mp
    (np5Code_isInsertionReconstructionCode_np6 hn P c d)).2
  rw [Set.isInsertionReconstructionCode_iff_forall]
  refine ⟨by omega, fun x hx y hy hne ↦ ?_⟩
  by_contra! hge
  have hlt6 := hnp6 x hx y hy hne
  have hc5 : (List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card =
      n + 5 := by
    omega
  have hlt2 := h12 x hx y hy hne
  obtain ⟨h1, hB⟩ := exists_typeB_card_one_of_ge hn hne hlt2 (by omega)
  rw [typeBConfusable_def] at hB
  rcases hB with ⟨_, _, _, u, v, w, a, b, ⟨hx_eq, hy_eq⟩ | ⟨hy_eq, hx_eq⟩⟩
  · exact np5Code_contradiction_ordered hP hne hx hy h1 hc5 hx_eq hy_eq
  · exact np5Code_contradiction_ordered hP hne.symm hy hx (by rwa [Finset.inter_comm])
      (by rwa [Finset.inter_comm]) hy_eq hx_eq

/-- Parity obstruction disproof (`RC_2insertion.tex:848`): whenever `Nat.clog 2 n` is even (for
instance `n = 4`, where `Nat.clog 2 4 = 2`), the equation `2 * P = 3 * Nat.clog 2 n + 9` has no
integer solution `P`. -/
theorem erratum_np5_two_mul_P_eq_three_clog_add_nine_false :
    ∃ n : ℕ, 4 ≤ n ∧ Even (Nat.clog 2 n) ∧ ¬ ∃ P : ℕ, 2 * P = 3 * Nat.clog 2 n + 9 := by
  have hclog4 : Nat.clog 2 4 = 2 := by
    have h1 : Nat.clog 2 4 ≤ 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
    have h2 : 1 < Nat.clog 2 4 := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide)
    omega
  refine ⟨4, by decide, hclog4 ▸ ⟨1, rfl⟩, ?_⟩
  rintro ⟨P, hP⟩
  omega

/-- General parity obstruction: whenever `Even (Nat.clog 2 n)`, no integer `P` satisfies
`2 * P = 3 * Nat.clog 2 n + 9`. -/
theorem np5_two_mul_P_eq_three_clog_add_nine_false_of_even {n : ℕ} (heven : Even (Nat.clog 2 n)) :
    ¬ ∃ P : ℕ, 2 * P = 3 * Nat.clog 2 n + 9 := by
  rcases heven with ⟨k, hk⟩
  rintro ⟨P, hP⟩
  omega

/-- Sharp repair for `np5Code`: for all `4 ≤ n`, setting `P = (3 * Nat.clog 2 n + 10) / 2`
satisfies `4 ≤ P` and `Nat.clog 2 n + 2 + 1 ≤ 2 * P / 3`, yields a finite `(n, n + 5)`-code `C`
realizing `np5Code n P c d` of cardinality at least `2 ^ (n - 1) / (2 * (1 + P))`, and gives
optimal redundancy at most `log₂(P + 1) + 2`. -/
theorem np5Code_redundancy_repaired {n : ℕ} (hn : 4 ≤ n) :
    let P := (3 * Nat.clog 2 n + 10) / 2
    4 ≤ P ∧
    Nat.clog 2 n + 2 + 1 ≤ 2 * P / 3 ∧
    (∃ (c : ZMod (1 + P)) (d : ZMod 2) (C : Finset (Fin n → ZMod 2)),
      (C : Set (Fin n → ZMod 2)) = np5Code n P c d ∧
      Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 (n + 5) ∧
      (2 : ℝ) ^ (n - 1) / (2 * (1 + (P : ℝ))) ≤ (C.card : ℝ)) ∧
    Set.optimalInsertionRedundancy (ZMod 2) n 2 (n + 5) ≤ Real.logb 2 ((P : ℝ) + 1) + 2 := by
  intro P
  have hP4 : 4 ≤ P := by dsimp [P]; omega
  have ht : Nat.clog 2 n + 2 + 1 ≤ 2 * P / 3 := by dsimp [P]; omega
  obtain ⟨c, d, C, hC_set, hcard⟩ := exists_code_card_ge_pigeonhole (P := P) ht
  have hC_np5 : (C : Set (Fin n → ZMod 2)) = np5Code n P c d := by
    rw [hC_set]; ext x; rw [mem_np5Code_iff]; rfl
  have hC_code : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 (n + 5) := by
    rw [hC_np5]
    exact np5Code_isInsertionReconstructionCode hn hP4 c d
  exact ⟨hP4, ht, ⟨c, d, C, hC_np5, hC_code, hcard⟩,
    optimalInsertionRedundancy_le_of_card_ge (by omega) hC_code hcard⟩

/-- Joint non-vacuity witness showing `![0, 0, 1, 1]` belongs to `np4Code 4 9 0 0` (with
`4 ≤ 4`, `6 ≤ 9`, `3 ∣ 9`) and `np5Code 4 4 0 0` (with `4 ≤ 4`, `4 ≤ 4`). -/
theorem np4Code_np5Code_witness :
    (![0, 0, 1, 1] : Fin 4 → ZMod 2) ∈ np4Code 4 9 0 0 ∧
      (![0, 0, 1, 1] : Fin 4 → ZMod 2) ∈ np5Code 4 4 0 0 := by
  have hof : List.ofFn (![0, 0, 1, 1] : Fin 4 → ZMod 2) = [0, 0, 1, 1] := by decide
  have hbp3 : ([0, 0, 1, 1] : List (ZMod 2)).IsBoundedPeriodFree 3 3 := by
    rw [List.isBoundedPeriodFree_iff]
    intro u hu p hp1 hp3 hup
    by_contra! hgt
    have hle := hu.length_le
    have hu4 : u.length = 4 := by simp at hle; omega
    have hu_eq : u = [0, 0, 1, 1] := by
      rcases hu with ⟨s, t, hst⟩
      have hlen := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil, hu4] at hlen
      have hs0 : s = [] := List.length_eq_zero_iff.mp (by omega)
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
      subst hs0 ht0; simpa using hst
    subst hu_eq
    rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl <;>
      exact absurd hup (by decide)
  have hbp2 : ([0, 0, 1, 1] : List (ZMod 2)).IsBoundedPeriodFree 2 2 := by
    rw [List.isBoundedPeriodFree_iff]
    intro u hu p hp1 hp2 hup
    by_contra! hgt
    have hup' := (List.hasBoundedPeriod_iff_getElem).mp hup
    rcases hu with ⟨s, t, hst⟩
    have hlen := congrArg List.length hst
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hut : u = ([0, 0, 1, 1].drop s.length).take u.length := by
      rw [← hst, List.append_assoc, List.drop_left, List.take_left]
    rcases (by omega :
        (s.length = 0 ∧ u.length = 3) ∨ (s.length = 0 ∧ u.length = 4) ∨
        (s.length = 1 ∧ u.length = 3)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [h1, h2] at hut; subst hut
        rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
        · have h0 := hup'.2.2 0 (by simp)
          have h1' := hup'.2.2 1 (by simp)
          simp at h0 h1'
        · have h0 := hup'.2.2 0 (by simp)
          simp at h0
  have hinv : invCount ([0, 0, 1, 1] : List (ZMod 2)) = 0 := by
    have hlt00 : ¬ bitLinearOrder.lt (0 : ZMod 2) 0 := by rw [bitLinearOrder_lt_iff]; decide
    have hlt10 : ¬ bitLinearOrder.lt (1 : ZMod 2) 0 := by
      rw [bitLinearOrder_lt_iff, ZMod.val_one, ZMod.val_zero]; decide
    have hlt11 : ¬ bitLinearOrder.lt (1 : ZMod 2) 1 := by rw [bitLinearOrder_lt_iff]; decide
    rw [invCount_def,
      @List.inversionCount_cons _ bitLinearOrder,
      @List.inversionCount_cons _ bitLinearOrder,
      @List.inversionCount_cons _ bitLinearOrder,
      @List.inversionCount_singleton _ bitLinearOrder]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq,
      hlt00, hlt10, hlt11, ↓reduceIte, Nat.add_zero]
  have hhw : hammingWeight (![0, 0, 1, 1] : Fin 4 → ZMod 2) = 2 := by
    rw [hammingWeight_eq_count_one, hof]; decide
  rw [mem_np4Code_iff, mem_np5Code_iff, Set.mem_boundedPeriodFreeSet_iff,
    Set.mem_boundedPeriodFreeSet_iff, hof, hinv, hhw]
  refine ⟨⟨hbp3, rfl, by decide⟩, ⟨hbp2, rfl, by decide⟩⟩

end Papers.arxiv_2302_09798
