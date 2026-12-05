module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05216.SmallGraphSix

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# `7`-Vertex Kernel Checker, Graph Complements, and Structural Checkers

This module provides strict-`Bool` `7`-vertex kernel verification (`checkP7`), verifies permis
existence for `(pathGraph 7)ᶜ` and `(cycleGraph 7)ᶜ`, proves tail-sorting equivalence for
canonical neighbor-front orderings (`exists_tailSortEquiv`), and supplies reusable `Fin 7`
connectivity, minimum-degree, twin, and simplicial-domination Boolean checkers.

## Main declarations

- `Papers.arxiv_2307_05216.forallLt`
- `Papers.arxiv_2307_05216.exists_tailSortEquiv`
- `Papers.arxiv_2307_05216.checkP7`
- `Papers.arxiv_2307_05216.hasPermis_pathGraph_compl_seven`
- `Papers.arxiv_2307_05216.hasPermis_cycleGraph_compl_seven`
- `Papers.arxiv_2307_05216.isConn7`
- `Papers.arxiv_2307_05216.hasTwin7Adj`
- `Papers.arxiv_2307_05216.hasSimpDom7Adj`
- `Papers.arxiv_2307_05216.minDeg2_7_d2`
- `Papers.arxiv_2307_05216.hasDeg3_7_d2`
- `Papers.arxiv_2307_05216.minDeg3_7_d3`

## Source correspondence

- Section 4.1, Theorem 4(1): `7`-vertex structural checkers and
  `(P₇)ᶜ`, `(C₇)ᶜ` permis verification.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

/-! ### 1. Bounded Quantifier, Code Decoding, and Tail-Sorting Helpers -/

section TailSortAndQuantifiers

/-- Bounded strict-`Bool` universal quantifier over `{0, ..., n - 1}`. -/
@[expose, inline] def forallLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => forallLt n f && f n

lemma forallLt_eq_true : ∀ {n : ℕ} {f : ℕ → Bool},
    forallLt n f = true ↔ ∀ k < n, f k = true
  | 0, _ => by simp [forallLt]
  | n + 1, f => by
    simp only [forallLt, Bool.and_eq_true, forallLt_eq_true]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact h1 k hlt
      · exact h2
    · intro h
      exact ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩

/-- Strict `Bool` threshold check (`≥ 1` of `5`). -/
@[expose, inline] def atLeast1_5 (a b c d e : Bool) : Bool := a || b || c || d || e

lemma atLeast1_5_eq_true_iff (a b c d e : Bool) :
    atLeast1_5 a b c d e = true ↔ 1 ≤ [a, b, c, d, e].count true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Decode high bit of a `2`-bit code `c ∈ {0, 1, 2, 3}`. -/
@[expose, inline] def b2_1 (c : ℕ) : Bool := decide (2 ≤ c)

/-- Decode low bit of a `2`-bit code `c ∈ {0, 1, 2, 3}`. -/
@[expose, inline] def b2_0 (c : ℕ) : Bool := decide (c % 2 = 1)

/-- Decode bit `2` (for vertex `1`) of a `3`-bit code `c ∈ {0..7}`. -/
@[expose, inline] def b3_2 (c : ℕ) : Bool := decide (4 ≤ c)

/-- Decode bit `1` (for vertex `2`) of a `3`-bit code `c ∈ {0..7}`. -/
@[expose, inline] def b3_1 (c : ℕ) : Bool := decide ((c / 2) % 2 = 1)

/-- Decode bit `0` (for vertex `3`) of a `3`-bit code `c ∈ {0..7}`. -/
@[expose, inline] def b3_0 (c : ℕ) : Bool := decide (c % 2 = 1)

lemma code2_spec (a b : Bool) :
    let c := (if a then 2 else 0) + (if b then 1 else 0)
    c < 4 ∧ b2_1 c = a ∧ b2_0 c = b := by
  cases a <;> cases b <;> decide

lemma code3_spec (a b c : Bool) :
    let k := (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)
    k < 8 ∧ b3_2 k = a ∧ b3_1 k = b ∧ b3_0 k = c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Reorder the tail `{d + 1, ..., n - 1}` of `Fin n` in non-decreasing order of `key` while
fixing `{0, ..., d}` pointwise. -/
theorem exists_tailSortEquiv {n : ℕ} (d : ℕ) (hdn : d + 1 ≤ n) (key : Fin n → ℕ) :
    ∃ q : Fin n ≃ Fin n,
      (∀ j : Fin n, j.1 ≤ d → q j = j) ∧
      (∀ j : Fin n, d + 1 ≤ j.1 → d + 1 ≤ (q j).1) ∧
      (∀ i j : Fin n, d + 1 ≤ i.1 → i.1 ≤ j.1 → key (q i) ≤ key (q j)) := by
  let tail : List (Fin n) := (List.finRange (n - (d + 1))).map fun i ↦ ⟨d + 1 + i.1, by omega⟩
  have htail_len : tail.length = n - (d + 1) := by simp [tail]
  have htail_nodup : tail.Nodup :=
    (List.nodup_finRange _).map fun a b h ↦ Fin.ext (by simp only [Fin.ext_iff] at h; omega)
  have htail_mem : ∀ x ∈ tail, d + 1 ≤ x.1 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    simp
  let le : Fin n → Fin n → Bool := fun a b ↦ decide (key a ≤ key b)
  let sorted : List (Fin n) := tail.mergeSort le
  have hperm : sorted.Perm tail := List.mergeSort_perm tail le
  have hsorted_len : sorted.length = n - (d + 1) := hperm.length_eq.trans htail_len
  have hsorted_nodup : sorted.Nodup := hperm.nodup_iff.mpr htail_nodup
  have hsorted_mem : ∀ x ∈ sorted, d + 1 ≤ x.1 :=
    fun x hx ↦ htail_mem x (hperm.mem_iff.mp hx)
  have hsorted_pw : sorted.Pairwise (fun a b ↦ le a b = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _)
      tail
  let f : Fin n → Fin n := fun j ↦
    if hj : j.1 ≤ d then j else sorted[j.1 - (d + 1)]'(by rw [hsorted_len]; omega)
  have hinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.1 ≤ d <;> by_cases hj : j.1 ≤ d
    · simpa [f, hi, hj] using hij
    · have hge : d + 1 ≤ (f j).1 := by
        simp only [f, hj, ↓reduceDIte]
        exact hsorted_mem _ (List.getElem_mem _)
      have heq : f i = i := by simp [f, hi]
      rw [← hij, heq] at hge
      omega
    · have hge : d + 1 ≤ (f i).1 := by
        simp only [f, hi, ↓reduceDIte]
        exact hsorted_mem _ (List.getElem_mem _)
      have heq : f j = j := by simp [f, hj]
      rw [hij, heq] at hge
      omega
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      have heq := (List.Nodup.getElem_inj_iff hsorted_nodup).mp hij
      exact Fin.ext (by omega)
  let q : Fin n ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  refine ⟨q, fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hi hij ↦ ?_⟩
  · change f j = j
    simp [f, hj]
  · change d + 1 ≤ (f j).1
    have hj' : ¬ j.1 ≤ d := by omega
    simp only [f, hj', ↓reduceDIte]
    exact hsorted_mem _ (List.getElem_mem _)
  · rcases eq_or_lt_of_le hij with heq | hlt
    · obtain rfl : i = j := Fin.ext heq
      exact le_rfl
    · have hi' : ¬ i.1 ≤ d := by omega
      have hj' : ¬ j.1 ≤ d := by omega
      have hqi : q i = sorted[i.1 - (d + 1)]'(by rw [hsorted_len]; omega) := by
        change f i = _
        simp [f, hi']
      have hqj : q j = sorted[j.1 - (d + 1)]'(by rw [hsorted_len]; omega) := by
        change f j = _
        simp [f, hj']
      rw [hqi, hqj]
      exact of_decide_eq_true (List.pairwise_iff_getElem.mp hsorted_pw
        (i.1 - (d + 1)) (j.1 - (d + 1)) (by rw [hsorted_len]; omega)
        (by rw [hsorted_len]; omega) (by omega))

end TailSortAndQuantifiers

/-! ### 2. `7`-Vertex Kernel Checker and `(P₇)ᶜ`, `(C₇)ᶜ` Permises -/

section SevenBoolChecker

/-- Strict `Bool` verification that `[0, 1, 2, 3, 4, 5, 6]` is a permis for a `Fin 7`
graph given its upper-triangular adjacency bits. -/
@[expose, inline] def checkP7
    (e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26
     e34 e35 e36 e45 e46 e56 : Bool) : Bool :=
  forallB fun x1 ↦ forallB fun x2 ↦ forallB fun x3 ↦
  forallB fun x4 ↦ forallB fun x5 ↦ forallB fun x6 ↦
  slet (!((e01 && x1) || (e02 && x2) || (e03 && x3) ||
    (e04 && x4) || (e05 && x5) || (e06 && x6))) fun y0 ↦
  slet (!((e01 && y0) || (e12 && x2) || (e13 && x3) ||
    (e14 && x4) || (e15 && x5) || (e16 && x6))) fun y1 ↦
  slet (!((e02 && y0) || (e12 && y1) || (e23 && x3) ||
    (e24 && x4) || (e25 && x5) || (e26 && x6))) fun y2 ↦
  slet (!((e03 && y0) || (e13 && y1) || (e23 && y2) ||
    (e34 && x4) || (e35 && x5) || (e36 && x6))) fun y3 ↦
  slet (!((e04 && y0) || (e14 && y1) || (e24 && y2) ||
    (e34 && y3) || (e45 && x5) || (e46 && x6))) fun y4 ↦
  slet (!((e05 && y0) || (e15 && y1) || (e25 && y2) ||
    (e35 && y3) || (e45 && y4) || (e56 && x6))) fun y5 ↦
  slet (!((e06 && y0) || (e16 && y1) || (e26 && y2) ||
    (e36 && y3) || (e46 && y4) || (e56 && y5))) fun y6 ↦
  (y0 == !((e01 && y1) || (e02 && y2) || (e03 && y3) ||
    (e04 && y4) || (e05 && y5) || (e06 && y6))) &&
  (y1 == !((e01 && y0) || (e12 && y2) || (e13 && y3) ||
    (e14 && y4) || (e15 && y5) || (e16 && y6))) &&
  (y2 == !((e02 && y0) || (e12 && y1) || (e23 && y3) ||
    (e24 && y4) || (e25 && y5) || (e26 && y6))) &&
  (y3 == !((e03 && y0) || (e13 && y1) || (e23 && y2) ||
    (e34 && y4) || (e35 && y5) || (e36 && y6))) &&
  (y4 == !((e04 && y0) || (e14 && y1) || (e24 && y2) ||
    (e34 && y3) || (e45 && y5) || (e46 && y6))) &&
  (y5 == !((e05 && y0) || (e15 && y1) || (e25 && y2) ||
    (e35 && y3) || (e45 && y4) || (e56 && y6)))

/-- Symmetry of `decide (G.Adj j i)` for `0 ≤ i < j < 7`. -/
lemma adj_symm_fin7 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] :
    decide (G.Adj 1 0) = decide (G.Adj 0 1) ∧
    decide (G.Adj 2 0) = decide (G.Adj 0 2) ∧
    decide (G.Adj 2 1) = decide (G.Adj 1 2) ∧
    decide (G.Adj 3 0) = decide (G.Adj 0 3) ∧
    decide (G.Adj 3 1) = decide (G.Adj 1 3) ∧
    decide (G.Adj 3 2) = decide (G.Adj 2 3) ∧
    decide (G.Adj 4 0) = decide (G.Adj 0 4) ∧
    decide (G.Adj 4 1) = decide (G.Adj 1 4) ∧
    decide (G.Adj 4 2) = decide (G.Adj 2 4) ∧
    decide (G.Adj 4 3) = decide (G.Adj 3 4) ∧
    decide (G.Adj 5 0) = decide (G.Adj 0 5) ∧
    decide (G.Adj 5 1) = decide (G.Adj 1 5) ∧
    decide (G.Adj 5 2) = decide (G.Adj 2 5) ∧
    decide (G.Adj 5 3) = decide (G.Adj 3 5) ∧
    decide (G.Adj 5 4) = decide (G.Adj 4 5) ∧
    decide (G.Adj 6 0) = decide (G.Adj 0 6) ∧
    decide (G.Adj 6 1) = decide (G.Adj 1 6) ∧
    decide (G.Adj 6 2) = decide (G.Adj 2 6) ∧
    decide (G.Adj 6 3) = decide (G.Adj 3 6) ∧
    decide (G.Adj 6 4) = decide (G.Adj 4 6) ∧
    decide (G.Adj 6 5) = decide (G.Adj 5 6) :=
  ⟨decide_adj_comm G 1 0, decide_adj_comm G 2 0, decide_adj_comm G 2 1, decide_adj_comm G 3 0,
   decide_adj_comm G 3 1, decide_adj_comm G 3 2, decide_adj_comm G 4 0, decide_adj_comm G 4 1,
   decide_adj_comm G 4 2, decide_adj_comm G 4 3, decide_adj_comm G 5 0, decide_adj_comm G 5 1,
   decide_adj_comm G 5 2, decide_adj_comm G 5 3, decide_adj_comm G 5 4, decide_adj_comm G 6 0,
   decide_adj_comm G 6 1, decide_adj_comm G 6 2, decide_adj_comm G 6 3, decide_adj_comm G 6 4,
   decide_adj_comm G 6 5⟩

/-- Soundness of `checkP7`: if `checkP7` evaluates to `true`, then `[0..6]` is a permis. -/
lemma isPermis_of_checkP7 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (h : checkP7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2))
      (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5))
      (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) = true) :
    IsPermis G [0, 1, 2, 3, 4, 5, 6] := by
  refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> decide⟩, fun x ↦ ?_⟩
  rw [mem_fixedPoints_iff]
  simp only [checkP7, forallB_eq_true, slet_eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  have hk (z : Fin 7 → Bool) (v : Fin 7) :
      kernelNet G z v = !((List.finRange 7).any fun j ↦ decide (G.Adj v j) && z j) :=
    kernelNet_fin_eq z v
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  let x₁ := updateVertex (kernelNet G) 0 x
  let x₂ := updateVertex (kernelNet G) 1 x₁
  let x₃ := updateVertex (kernelNet G) 2 x₂
  let x₄ := updateVertex (kernelNet G) 3 x₃
  let x₅ := updateVertex (kernelNet G) 4 x₄
  let x₆ := updateVertex (kernelNet G) 5 x₅
  let x₇ := updateVertex (kernelNet G) 6 x₆
  have hx1_0 : x₁ 0 = !((decide (G.Adj 0 1) && x 1) || (decide (G.Adj 0 2) && x 2) ||
      (decide (G.Adj 0 3) && x 3) || (decide (G.Adj 0 4) && x 4) ||
      (decide (G.Adj 0 5) && x 5) || (decide (G.Adj 0 6) && x 6)) := by
    simp [x₁, updateVertex_self, hk, List.finRange_succ, Bool.or_assoc]
  have hx1_1 : x₁ 1 = x 1 :=
    updateVertex_fin_ne 0 1 x (by decide)
  have hx1_2 : x₁ 2 = x 2 :=
    updateVertex_fin_ne 0 2 x (by decide)
  have hx1_3 : x₁ 3 = x 3 :=
    updateVertex_fin_ne 0 3 x (by decide)
  have hx1_4 : x₁ 4 = x 4 :=
    updateVertex_fin_ne 0 4 x (by decide)
  have hx1_5 : x₁ 5 = x 5 :=
    updateVertex_fin_ne 0 5 x (by decide)
  have hx1_6 : x₁ 6 = x 6 :=
    updateVertex_fin_ne 0 6 x (by decide)
  have hx2_0 : x₂ 0 = x₁ 0 :=
    updateVertex_fin_ne 1 0 x₁ (by decide)
  have hx2_1 : x₂ 1 = !((decide (G.Adj 0 1) && x₁ 0) || (decide (G.Adj 1 2) && x 2) ||
      (decide (G.Adj 1 3) && x 3) || (decide (G.Adj 1 4) && x 4) ||
      (decide (G.Adj 1 5) && x 5) || (decide (G.Adj 1 6) && x 6)) := by
    simp [x₂, updateVertex_self, hk, List.finRange_succ, hx1_2, hx1_3, hx1_4, hx1_5, hx1_6, h10,
      Bool.or_assoc]
  have hx2_2 : x₂ 2 = x 2 :=
    (updateVertex_fin_ne 1 2 x₁ (by decide)).trans hx1_2
  have hx2_3 : x₂ 3 = x 3 :=
    (updateVertex_fin_ne 1 3 x₁ (by decide)).trans hx1_3
  have hx2_4 : x₂ 4 = x 4 :=
    (updateVertex_fin_ne 1 4 x₁ (by decide)).trans hx1_4
  have hx2_5 : x₂ 5 = x 5 :=
    (updateVertex_fin_ne 1 5 x₁ (by decide)).trans hx1_5
  have hx2_6 : x₂ 6 = x 6 :=
    (updateVertex_fin_ne 1 6 x₁ (by decide)).trans hx1_6
  have hx3_0 : x₃ 0 = x₁ 0 :=
    (updateVertex_fin_ne 2 0 x₂ (by decide)).trans hx2_0
  have hx3_1 : x₃ 1 = x₂ 1 :=
    updateVertex_fin_ne 2 1 x₂ (by decide)
  have hx3_2 : x₃ 2 = !((decide (G.Adj 0 2) && x₁ 0) || (decide (G.Adj 1 2) && x₂ 1) ||
      (decide (G.Adj 2 3) && x 3) || (decide (G.Adj 2 4) && x 4) ||
      (decide (G.Adj 2 5) && x 5) || (decide (G.Adj 2 6) && x 6)) := by
    simp [x₃, updateVertex_self, hk, List.finRange_succ, hx2_0, hx2_3, hx2_4, hx2_5, hx2_6, h20,
      h21, Bool.or_assoc]
  have hx3_3 : x₃ 3 = x 3 :=
    (updateVertex_fin_ne 2 3 x₂ (by decide)).trans hx2_3
  have hx3_4 : x₃ 4 = x 4 :=
    (updateVertex_fin_ne 2 4 x₂ (by decide)).trans hx2_4
  have hx3_5 : x₃ 5 = x 5 :=
    (updateVertex_fin_ne 2 5 x₂ (by decide)).trans hx2_5
  have hx3_6 : x₃ 6 = x 6 :=
    (updateVertex_fin_ne 2 6 x₂ (by decide)).trans hx2_6
  have hx4_0 : x₄ 0 = x₁ 0 :=
    (updateVertex_fin_ne 3 0 x₃ (by decide)).trans hx3_0
  have hx4_1 : x₄ 1 = x₂ 1 :=
    (updateVertex_fin_ne 3 1 x₃ (by decide)).trans hx3_1
  have hx4_2 : x₄ 2 = x₃ 2 :=
    updateVertex_fin_ne 3 2 x₃ (by decide)
  have hx4_3 : x₄ 3 = !((decide (G.Adj 0 3) && x₁ 0) || (decide (G.Adj 1 3) && x₂ 1) ||
      (decide (G.Adj 2 3) && x₃ 2) || (decide (G.Adj 3 4) && x 4) ||
      (decide (G.Adj 3 5) && x 5) || (decide (G.Adj 3 6) && x 6)) := by
    simp [x₄, updateVertex_self, hk, List.finRange_succ, hx3_0, hx3_1, hx3_4, hx3_5, hx3_6, h30,
      h31, h32, Bool.or_assoc]
  have hx4_4 : x₄ 4 = x 4 :=
    (updateVertex_fin_ne 3 4 x₃ (by decide)).trans hx3_4
  have hx4_5 : x₄ 5 = x 5 :=
    (updateVertex_fin_ne 3 5 x₃ (by decide)).trans hx3_5
  have hx4_6 : x₄ 6 = x 6 :=
    (updateVertex_fin_ne 3 6 x₃ (by decide)).trans hx3_6
  have hx5_0 : x₅ 0 = x₁ 0 :=
    (updateVertex_fin_ne 4 0 x₄ (by decide)).trans hx4_0
  have hx5_1 : x₅ 1 = x₂ 1 :=
    (updateVertex_fin_ne 4 1 x₄ (by decide)).trans hx4_1
  have hx5_2 : x₅ 2 = x₃ 2 :=
    (updateVertex_fin_ne 4 2 x₄ (by decide)).trans hx4_2
  have hx5_3 : x₅ 3 = x₄ 3 :=
    updateVertex_fin_ne 4 3 x₄ (by decide)
  have hx5_4 : x₅ 4 = !((decide (G.Adj 0 4) && x₁ 0) || (decide (G.Adj 1 4) && x₂ 1) ||
      (decide (G.Adj 2 4) && x₃ 2) || (decide (G.Adj 3 4) && x₄ 3) ||
      (decide (G.Adj 4 5) && x 5) || (decide (G.Adj 4 6) && x 6)) := by
    simp [x₅, updateVertex_self, hk, List.finRange_succ, hx4_0, hx4_1, hx4_2, hx4_5, hx4_6, h40,
      h41, h42, h43, Bool.or_assoc]
  have hx5_5 : x₅ 5 = x 5 :=
    (updateVertex_fin_ne 4 5 x₄ (by decide)).trans hx4_5
  have hx5_6 : x₅ 6 = x 6 :=
    (updateVertex_fin_ne 4 6 x₄ (by decide)).trans hx4_6
  have hx6_0 : x₆ 0 = x₁ 0 :=
    (updateVertex_fin_ne 5 0 x₅ (by decide)).trans hx5_0
  have hx6_1 : x₆ 1 = x₂ 1 :=
    (updateVertex_fin_ne 5 1 x₅ (by decide)).trans hx5_1
  have hx6_2 : x₆ 2 = x₃ 2 :=
    (updateVertex_fin_ne 5 2 x₅ (by decide)).trans hx5_2
  have hx6_3 : x₆ 3 = x₄ 3 :=
    (updateVertex_fin_ne 5 3 x₅ (by decide)).trans hx5_3
  have hx6_4 : x₆ 4 = x₅ 4 :=
    updateVertex_fin_ne 5 4 x₅ (by decide)
  have hx6_5 : x₆ 5 = !((decide (G.Adj 0 5) && x₁ 0) || (decide (G.Adj 1 5) && x₂ 1) ||
      (decide (G.Adj 2 5) && x₃ 2) || (decide (G.Adj 3 5) && x₄ 3) ||
      (decide (G.Adj 4 5) && x₅ 4) || (decide (G.Adj 5 6) && x 6)) := by
    simp [x₆, updateVertex_self, hk, List.finRange_succ, hx5_0, hx5_1, hx5_2, hx5_3, hx5_6, h50,
      h51, h52, h53, h54, Bool.or_assoc]
  have hx6_6 : x₆ 6 = x 6 :=
    (updateVertex_fin_ne 5 6 x₅ (by decide)).trans hx5_6
  have hx7_0 : x₇ 0 = x₁ 0 :=
    (updateVertex_fin_ne 6 0 x₆ (by decide)).trans hx6_0
  have hx7_1 : x₇ 1 = x₂ 1 :=
    (updateVertex_fin_ne 6 1 x₆ (by decide)).trans hx6_1
  have hx7_2 : x₇ 2 = x₃ 2 :=
    (updateVertex_fin_ne 6 2 x₆ (by decide)).trans hx6_2
  have hx7_3 : x₇ 3 = x₄ 3 :=
    (updateVertex_fin_ne 6 3 x₆ (by decide)).trans hx6_3
  have hx7_4 : x₇ 4 = x₅ 4 :=
    (updateVertex_fin_ne 6 4 x₆ (by decide)).trans hx6_4
  have hx7_5 : x₇ 5 = x₆ 5 :=
    updateVertex_fin_ne 6 5 x₆ (by decide)
  have hx7_6 : x₇ 6 = !((decide (G.Adj 0 6) && x₁ 0) || (decide (G.Adj 1 6) && x₂ 1) ||
      (decide (G.Adj 2 6) && x₃ 2) || (decide (G.Adj 3 6) && x₄ 3) ||
      (decide (G.Adj 4 6) && x₅ 4) || (decide (G.Adj 5 6) && x₆ 5)) := by
    simp [x₇, updateVertex_self, hk, List.finRange_succ, hx6_0, hx6_1, hx6_2, hx6_3, hx6_4, h60,
      h61, h62, h63, h64, h65, Bool.or_assoc]
  have hy : updateWord (kernelNet G) [0, 1, 2, 3, 4, 5, 6] x = x₇ := rfl
  rw [hy]
  funext v
  fin_cases v
  · simpa [hk, List.finRange_succ, hx7_0, hx7_1, hx7_2, hx7_3, hx7_4, hx7_5, hx7_6, hx1_0, hx2_1,
      hx3_2, hx4_3, hx5_4, hx6_5, Bool.or_assoc] using h0.symm
  · simpa [hk, List.finRange_succ, hx7_0, hx7_1, hx7_2, hx7_3, hx7_4, hx7_5, hx7_6, h10, hx1_0,
      hx2_1, hx3_2, hx4_3, hx5_4, hx6_5, Bool.or_assoc] using h1.symm
  · simpa [hk, List.finRange_succ, hx7_0, hx7_1, hx7_2, hx7_3, hx7_4, hx7_5, hx7_6, h20, h21,
      hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, hx6_5, Bool.or_assoc] using h2.symm
  · simpa [hk, List.finRange_succ, hx7_0, hx7_1, hx7_2, hx7_3, hx7_4, hx7_5, hx7_6, h30, h31, h32,
      hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, hx6_5, Bool.or_assoc] using h3.symm
  · simpa [hk, List.finRange_succ, hx7_0, hx7_1, hx7_2, hx7_3, hx7_4, hx7_5, hx7_6, h40, h41, h42,
      h43, hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, hx6_5, Bool.or_assoc] using h4.symm
  · simpa [hk, List.finRange_succ, hx7_0, hx7_1, hx7_2, hx7_3, hx7_4, hx7_5, hx7_6, h50, h51, h52,
      h53, h54, hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, hx6_5, Bool.or_assoc] using h5.symm
  · simp [hk, List.finRange_succ, hx7_0, hx7_1, hx7_2, hx7_3, hx7_4, hx7_5, hx7_6, h60, h61, h62,
      h63, h64, h65, hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, hx6_5, Bool.or_assoc]

/-- Transport `IsPermis (G.comap p) [0, 1, 2, 3, 4, 5, 6]` to `HasPermis G`. -/
lemma hasPermis_of_perm7 {G : SimpleGraph (Fin 7)} (p : Fin 7 ≃ Fin 7)
    (hp : IsPermis (G.comap p) [0, 1, 2, 3, 4, 5, 6]) : HasPermis G :=
  ⟨[0, 1, 2, 3, 4, 5, 6].map p, (Iso.isPermis_map_iff ⟨p, fun {_ _} ↦ Iff.rfl⟩ _).mpr hp⟩

/-- The complement of the `7`-vertex path graph has a permis (`[0, 1, 2, 3, 4, 5, 6]`). -/
theorem hasPermis_pathGraph_compl_seven : HasPermis (SimpleGraph.pathGraph 7)ᶜ := by
  refine ⟨[0, 1, 2, 3, 4, 5, 6], isPermis_of_checkP7 ?_⟩
  decide

/-- The complement of the `7`-vertex cycle graph has a permis (`[0, 1, 2, 3, 4, 5, 6]`). -/
theorem hasPermis_cycleGraph_compl_seven : HasPermis (SimpleGraph.cycleGraph 7)ᶜ := by
  refine ⟨[0, 1, 2, 3, 4, 5, 6], isPermis_of_checkP7 ?_⟩
  decide

end SevenBoolChecker

/-! ### 3. Reusable `Fin 7` Connectivity, Degree, Twin, and Simplicial Checkers -/

section SevenStructuralCheckers

/-- One strict-`Bool` BFS step on `Fin 7`. -/
@[expose, inline] def bfsStep7
    (e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26
     e34 e35 e36 e45 e46 e56 : Bool)
    (r0 r1 r2 r3 r4 r5 r6 : Bool)
    (k : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  slet (r0 || (e01 && r1) || (e02 && r2) || (e03 && r3) ||
    (e04 && r4) || (e05 && r5) || (e06 && r6)) fun n0 ↦
  slet (r1 || (e01 && r0) || (e12 && r2) || (e13 && r3) ||
    (e14 && r4) || (e15 && r5) || (e16 && r6)) fun n1 ↦
  slet (r2 || (e02 && r0) || (e12 && r1) || (e23 && r3) ||
    (e24 && r4) || (e25 && r5) || (e26 && r6)) fun n2 ↦
  slet (r3 || (e03 && r0) || (e13 && r1) || (e23 && r2) ||
    (e34 && r4) || (e35 && r5) || (e36 && r6)) fun n3 ↦
  slet (r4 || (e04 && r0) || (e14 && r1) || (e24 && r2) ||
    (e34 && r3) || (e45 && r5) || (e46 && r6)) fun n4 ↦
  slet (r5 || (e05 && r0) || (e15 && r1) || (e25 && r2) ||
    (e35 && r3) || (e45 && r4) || (e56 && r6)) fun n5 ↦
  slet (r6 || (e06 && r0) || (e16 && r1) || (e26 && r2) ||
    (e36 && r3) || (e46 && r4) || (e56 && r5)) fun n6 ↦
  k n0 n1 n2 n3 n4 n5 n6

/-- Strict-`Bool` connectivity check for a `Fin 7` graph (`6` BFS steps from `0`). -/
@[expose, inline] def isConn7
    (e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26
     e34 e35 e36 e45 e46 e56 : Bool) : Bool :=
  bfsStep7 e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56
    true false false false false false false fun r0 r1 r2 r3 r4 r5 r6 ↦
  bfsStep7 e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56
    r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
  bfsStep7 e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56
    r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
  bfsStep7 e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56
    r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
  bfsStep7 e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56
    r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
  bfsStep7 e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56
    r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
  r0 && r1 && r2 && r3 && r4 && r5 && r6

/-- Equality of adjacency to `5` external vertices (`u` and `v` are twins). -/
@[expose, inline] def twin5 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : Bool) : Bool :=
  (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)

/-- Strict-`Bool` check for the existence of a twin pair in a `Fin 7` graph. -/
@[expose, inline] def hasTwin7Adj
    (e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26
     e34 e35 e36 e45 e46 e56 : Bool) : Bool :=
  twin5 e02 e12 e03 e13 e04 e14 e05 e15 e06 e16 ||
  twin5 e01 e12 e03 e23 e04 e24 e05 e25 e06 e26 ||
  twin5 e01 e13 e02 e23 e04 e34 e05 e35 e06 e36 ||
  twin5 e01 e14 e02 e24 e03 e34 e05 e45 e06 e46 ||
  twin5 e01 e15 e02 e25 e03 e35 e04 e45 e06 e56 ||
  twin5 e01 e16 e02 e26 e03 e36 e04 e46 e05 e56 ||
  twin5 e01 e02 e13 e23 e14 e24 e15 e25 e16 e26 ||
  twin5 e01 e03 e12 e23 e14 e34 e15 e35 e16 e36 ||
  twin5 e01 e04 e12 e24 e13 e34 e15 e45 e16 e46 ||
  twin5 e01 e05 e12 e25 e13 e35 e14 e45 e16 e56 ||
  twin5 e01 e06 e12 e26 e13 e36 e14 e46 e15 e56 ||
  twin5 e02 e03 e12 e13 e24 e34 e25 e35 e26 e36 ||
  twin5 e02 e04 e12 e14 e23 e34 e25 e45 e26 e46 ||
  twin5 e02 e05 e12 e15 e23 e35 e24 e45 e26 e56 ||
  twin5 e02 e06 e12 e16 e23 e36 e24 e46 e25 e56 ||
  twin5 e03 e04 e13 e14 e23 e24 e35 e45 e36 e46 ||
  twin5 e03 e05 e13 e15 e23 e25 e34 e45 e36 e56 ||
  twin5 e03 e06 e13 e16 e23 e26 e34 e46 e35 e56 ||
  twin5 e04 e05 e14 e15 e24 e25 e34 e35 e46 e56 ||
  twin5 e04 e06 e14 e16 e24 e26 e34 e36 e45 e56 ||
  twin5 e05 e06 e15 e16 e25 e26 e35 e36 e45 e46

/-- Strict-`Bool` simplicial check for a vertex given `6` neighbors and `15` pair edges. -/
@[expose, inline] def isSimp6
    (a0 a1 a2 a3 a4 a5 e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 :
      Bool) : Bool :=
  (!a0 || !a1 || e01) && (!a0 || !a2 || e02) && (!a0 || !a3 || e03) &&
  (!a0 || !a4 || e04) && (!a0 || !a5 || e05) && (!a1 || !a2 || e12) &&
  (!a1 || !a3 || e13) && (!a1 || !a4 || e14) && (!a1 || !a5 || e15) &&
  (!a2 || !a3 || e23) && (!a2 || !a4 || e24) && (!a2 || !a5 || e25) &&
  (!a3 || !a4 || e34) && (!a3 || !a5 || e35) && (!a4 || !a5 || e45)

/-- Strict-`Bool` check whether simplicial vertices form a dominating set on `Fin 7`. -/
@[expose, inline] def hasSimpDom7Adj
    (e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26
     e34 e35 e36 e45 e46 e56 : Bool) : Bool :=
  slet (isSimp6 e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46
    e56) fun s0 ↦
  slet (isSimp6 e01 e12 e13 e14 e15 e16 e02 e03 e04 e05 e06 e23 e24 e25 e26 e34 e35 e36 e45 e46
    e56) fun s1 ↦
  slet (isSimp6 e02 e12 e23 e24 e25 e26 e01 e03 e04 e05 e06 e13 e14 e15 e16 e34 e35 e36 e45 e46
    e56) fun s2 ↦
  slet (isSimp6 e03 e13 e23 e34 e35 e36 e01 e02 e04 e05 e06 e12 e14 e15 e16 e24 e25 e26 e45 e46
    e56) fun s3 ↦
  slet (isSimp6 e04 e14 e24 e34 e45 e46 e01 e02 e03 e05 e06 e12 e13 e15 e16 e23 e25 e26 e35 e36
    e56) fun s4 ↦
  slet (isSimp6 e05 e15 e25 e35 e45 e56 e01 e02 e03 e04 e06 e12 e13 e14 e16 e23 e24 e26 e34 e36
    e46) fun s5 ↦
  slet (isSimp6 e06 e16 e26 e36 e46 e56 e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35
    e45) fun s6 ↦
  (s0 || (e01 && s1) || (e02 && s2) || (e03 && s3) ||
    (e04 && s4) || (e05 && s5) || (e06 && s6)) &&
  (s1 || (e01 && s0) || (e12 && s2) || (e13 && s3) ||
    (e14 && s4) || (e15 && s5) || (e16 && s6)) &&
  (s2 || (e02 && s0) || (e12 && s1) || (e23 && s3) ||
    (e24 && s4) || (e25 && s5) || (e26 && s6)) &&
  (s3 || (e03 && s0) || (e13 && s1) || (e23 && s2) ||
    (e34 && s4) || (e35 && s5) || (e36 && s6)) &&
  (s4 || (e04 && s0) || (e14 && s1) || (e24 && s2) ||
    (e34 && s3) || (e45 && s5) || (e46 && s6)) &&
  (s5 || (e05 && s0) || (e15 && s1) || (e25 && s2) ||
    (e35 && s3) || (e45 && s4) || (e56 && s6)) &&
  (s6 || (e06 && s0) || (e16 && s1) || (e26 && s2) ||
    (e36 && s3) || (e46 && s4) || (e56 && s5))

/-- Strict-`Bool` check that vertices `1..6` have degree `≥ 2` when `N(0) = {1, 2}`. -/
@[expose, inline] def minDeg2_7_d2
    (e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Bool) : Bool :=
  atLeast1_5 e12 e13 e14 e15 e16 &&
  atLeast1_5 e12 e23 e24 e25 e26 &&
  atLeast2_5 e13 e23 e34 e35 e36 &&
  atLeast2_5 e14 e24 e34 e45 e46 &&
  atLeast2_5 e15 e25 e35 e45 e56 &&
  atLeast2_5 e16 e26 e36 e46 e56

/-- Strict-`Bool` check that some vertex in `1..6` has degree `≥ 3` when `N(0) = {1, 2}`. -/
@[expose, inline] def hasDeg3_7_d2
    (e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Bool) : Bool :=
  atLeast2_5 e12 e13 e14 e15 e16 ||
  atLeast2_5 e12 e23 e24 e25 e26 ||
  atLeast3_5 e13 e23 e34 e35 e36 ||
  atLeast3_5 e14 e24 e34 e45 e46 ||
  atLeast3_5 e15 e25 e35 e45 e56 ||
  atLeast3_5 e16 e26 e36 e46 e56

/-- Strict-`Bool` check that vertices `1..6` have degree `≥ 3` when `N(0) = {1, 2, 3}`. -/
@[expose, inline] def minDeg3_7_d3
    (e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Bool) : Bool :=
  atLeast2_5 e12 e13 e14 e15 e16 &&
  atLeast2_5 e12 e23 e24 e25 e26 &&
  atLeast2_5 e13 e23 e34 e35 e36 &&
  atLeast3_5 e14 e24 e34 e45 e46 &&
  atLeast3_5 e15 e25 e35 e45 e56 &&
  atLeast3_5 e16 e26 e36 e46 e56

private lemma bfsStep7_eq (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (s : Fin 7 → Bool) (k : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool) :
    bfsStep7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
      (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3))
      (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
      (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
      (decide (G.Adj 5 6)) (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) k =
      let s' := reachStep 7 (fun a b ↦ decide (G.Adj a b)) s
      k (s' 0) (s' 1) (s' 2) (s' 3) (s' 4) (s' 5) (s' 6) := by
  have hfr7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  have hdiag : ∀ v : Fin 7, decide (G.Adj v v) = false := fun v ↦ decide_eq_false G.irrefl
  simp only [bfsStep7, slet_eq, reachStep_apply, hfr7, List.any_cons, List.any_nil, Bool.or_false,
    hdiag, Bool.and_false, Bool.false_or, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50,
    h51, h52, h53, h54, h60, h61, h62, h63, h64, h65, Bool.or_assoc]
  simp only [Bool.and_comm]

/-- Connectivity of a `Fin 7` graph implies `isConn7 = true`. -/
lemma isConn7_of_connected (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    isConn7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
      (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3))
      (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
      (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
      (decide (G.Adj 5 6)) =
        true := by
  let s0 : Fin 7 → Bool := fun i ↦ decide (i = 0)
  have his : isConn7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2))
      (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5))
      (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) =
      bfsStep7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
        (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3))
        (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
        (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
        (decide (G.Adj 5 6)) (s0 0) (s0 1) (s0 2) (s0 3) (s0 4) (s0 5) (s0 6)
        fun r0 r1 r2 r3 r4 r5 r6 ↦
      bfsStep7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
        (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3))
        (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
        (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
        (decide (G.Adj 5 6)) r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
      bfsStep7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
        (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3))
        (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
        (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
        (decide (G.Adj 5 6)) r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
      bfsStep7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
        (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3))
        (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
        (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
        (decide (G.Adj 5 6)) r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
      bfsStep7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
        (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3))
        (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
        (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
        (decide (G.Adj 5 6)) r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
      bfsStep7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
        (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3))
        (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
        (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
        (decide (G.Adj 5 6)) r0 r1 r2 r3 r4 r5 r6 fun r0 r1 r2 r3 r4 r5 r6 ↦
      r0 && r1 && r2 && r3 && r4 && r5 && r6 := rfl
  rw [his, bfsStep7_eq, bfsStep7_eq, bfsStep7_eq, bfsStep7_eq, bfsStep7_eq, bfsStep7_eq]
  have hreach (v : Fin 7) : ((reachStep 7 (fun a b ↦ decide (G.Adj a b)))^[6] s0) v = true :=
    reachStep_iterate_eq_true_of_connected (by decide) hconn v
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hreach
  simp [hreach]

/-- Connectivity of `Gᶜ` on `Fin 7` implies `isConn7` on negated adjacency bits is `true`. -/
lemma isConn7_compl_of_connected (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hconn : Gᶜ.Connected) :
    isConn7 (!decide (G.Adj 0 1)) (!decide (G.Adj 0 2)) (!decide (G.Adj 0 3))
      (!decide (G.Adj 0 4)) (!decide (G.Adj 0 5)) (!decide (G.Adj 0 6)) (!decide (G.Adj 1 2))
      (!decide (G.Adj 1 3)) (!decide (G.Adj 1 4)) (!decide (G.Adj 1 5)) (!decide (G.Adj 1 6))
      (!decide (G.Adj 2 3)) (!decide (G.Adj 2 4)) (!decide (G.Adj 2 5)) (!decide (G.Adj 2 6))
      (!decide (G.Adj 3 4)) (!decide (G.Adj 3 5)) (!decide (G.Adj 3 6)) (!decide (G.Adj 4 5))
      (!decide (G.Adj 4 6)) (!decide (G.Adj 5 6)) =
        true := by
  have hc := isConn7_of_connected Gᶜ hconn
  rwa [decide_compl_adj_fin G (by decide : (0 : Fin 7) ≠ 1),
    decide_compl_adj_fin G (by decide : (0 : Fin 7) ≠ 2),
    decide_compl_adj_fin G (by decide : (0 : Fin 7) ≠ 3),
    decide_compl_adj_fin G (by decide : (0 : Fin 7) ≠ 4),
    decide_compl_adj_fin G (by decide : (0 : Fin 7) ≠ 5),
    decide_compl_adj_fin G (by decide : (0 : Fin 7) ≠ 6),
    decide_compl_adj_fin G (by decide : (1 : Fin 7) ≠ 2),
    decide_compl_adj_fin G (by decide : (1 : Fin 7) ≠ 3),
    decide_compl_adj_fin G (by decide : (1 : Fin 7) ≠ 4),
    decide_compl_adj_fin G (by decide : (1 : Fin 7) ≠ 5),
    decide_compl_adj_fin G (by decide : (1 : Fin 7) ≠ 6),
    decide_compl_adj_fin G (by decide : (2 : Fin 7) ≠ 3),
    decide_compl_adj_fin G (by decide : (2 : Fin 7) ≠ 4),
    decide_compl_adj_fin G (by decide : (2 : Fin 7) ≠ 5),
    decide_compl_adj_fin G (by decide : (2 : Fin 7) ≠ 6),
    decide_compl_adj_fin G (by decide : (3 : Fin 7) ≠ 4),
    decide_compl_adj_fin G (by decide : (3 : Fin 7) ≠ 5),
    decide_compl_adj_fin G (by decide : (3 : Fin 7) ≠ 6),
    decide_compl_adj_fin G (by decide : (4 : Fin 7) ≠ 5),
    decide_compl_adj_fin G (by decide : (4 : Fin 7) ≠ 6),
    decide_compl_adj_fin G (by decide : (5 : Fin 7) ≠ 6)] at hc

/-- If `G` on `Fin 7` has `N(0) = {1, 2}` and `∀ v, 2 ≤ G.degree v`, then `minDeg2_7_d2 = true`. -/
lemma minDeg2_7_d2_of_forall (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 7, 2 ≤ G.degree v)
    (h01 : decide (G.Adj 0 1) = true) (h02 : decide (G.Adj 0 2) = true)
    (h03 : decide (G.Adj 0 3) = false) (h04 : decide (G.Adj 0 4) = false)
    (h05 : decide (G.Adj 0 5) = false) (h06 : decide (G.Adj 0 6) = false) :
    minDeg2_7_d2 (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5))
      (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
      (decide (G.Adj 5 6)) = true := by
  have hfr7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  have hd (v : Fin 7) : 2 ≤ ((List.finRange 7).map fun j ↦ decide (G.Adj v j)).count true := by
    rw [← degree_eq_count_finRange]
    exact hdeg v
  have hd1 : 1 ≤ [decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 1 5),
      decide (G.Adj 1 6)].count true := by
    have h' : 2 ≤ [true, decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 1 4),
        decide (G.Adj 1 5), decide (G.Adj 1 6)].count true := by
      simpa [hfr7, G.loopless, h10, h01, List.count_cons] using hd 1
    rw [List.count_cons] at h'
    simp only [beq_self_eq_true, ↓reduceIte] at h'
    omega
  have hd2 : 1 ≤ [decide (G.Adj 1 2), decide (G.Adj 2 3), decide (G.Adj 2 4), decide (G.Adj 2 5),
      decide (G.Adj 2 6)].count true := by
    have h' : 2 ≤ [true, decide (G.Adj 1 2), decide (G.Adj 2 3), decide (G.Adj 2 4),
        decide (G.Adj 2 5), decide (G.Adj 2 6)].count true := by
      simpa [hfr7, G.loopless, h20, h21, h02, List.count_cons] using hd 2
    rw [List.count_cons] at h'
    simp only [beq_self_eq_true, ↓reduceIte] at h'
    omega
  have hd3 : 2 ≤ [decide (G.Adj 1 3), decide (G.Adj 2 3), decide (G.Adj 3 4), decide (G.Adj 3 5),
      decide (G.Adj 3 6)].count true := by
    simpa [hfr7, G.loopless, h30, h31, h32, h03, List.count_cons] using hd 3
  have hd4 : 2 ≤ [decide (G.Adj 1 4), decide (G.Adj 2 4), decide (G.Adj 3 4), decide (G.Adj 4 5),
      decide (G.Adj 4 6)].count true := by
    simpa [hfr7, G.loopless, h40, h41, h42, h43, h04, List.count_cons] using hd 4
  have hd5 : 2 ≤ [decide (G.Adj 1 5), decide (G.Adj 2 5), decide (G.Adj 3 5), decide (G.Adj 4 5),
      decide (G.Adj 5 6)].count true := by
    simpa [hfr7, G.loopless, h50, h51, h52, h53, h54, h05, List.count_cons] using hd 5
  have hd6 : 2 ≤ [decide (G.Adj 1 6), decide (G.Adj 2 6), decide (G.Adj 3 6), decide (G.Adj 4 6),
      decide (G.Adj 5 6)].count true := by
    simpa [hfr7, G.loopless, h60, h61, h62, h63, h64, h65, h06, List.count_cons] using hd 6
  simp only [minDeg2_7_d2, Bool.and_eq_true, atLeast1_5_eq_true_iff, atLeast2_5_eq_true_iff]
  exact ⟨⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩

/-- If `G` on `Fin 7` has `N(0) = {1, 2}` and `∃ v, 3 ≤ G.degree v`, then
`hasDeg3_7_d2 = true`. -/
lemma hasDeg3_7_d2_of_exists (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hdeg : ∃ v : Fin 7, 3 ≤ G.degree v)
    (h01 : decide (G.Adj 0 1) = true) (h02 : decide (G.Adj 0 2) = true)
    (h03 : decide (G.Adj 0 3) = false) (h04 : decide (G.Adj 0 4) = false)
    (h05 : decide (G.Adj 0 5) = false) (h06 : decide (G.Adj 0 6) = false) :
    hasDeg3_7_d2 (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5))
      (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
      (decide (G.Adj 5 6)) = true := by
  have hfr7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  obtain ⟨v, hv⟩ := hdeg
  have hcv : 3 ≤ ((List.finRange 7).map fun j ↦ decide (G.Adj v j)).count true := by
    rw [← degree_eq_count_finRange]; exact hv
  simp only [hasDeg3_7_d2, Bool.or_eq_true, atLeast2_5_eq_true_iff, atLeast3_5_eq_true_iff]
  fin_cases v
  · simp [hfr7, h01, h02, h03, h04, h05, h06] at hcv
  · left; left; left; left; left
    have h' : 3 ≤ [true, decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 1 4),
        decide (G.Adj 1 5), decide (G.Adj 1 6)].count true := by
      simpa [hfr7, G.loopless, h10, h01, List.count_cons] using hcv
    rw [List.count_cons] at h'
    simp only [beq_self_eq_true, ↓reduceIte] at h'
    omega
  · left; left; left; left; right
    have h' : 3 ≤ [true, decide (G.Adj 1 2), decide (G.Adj 2 3), decide (G.Adj 2 4),
        decide (G.Adj 2 5), decide (G.Adj 2 6)].count true := by
      simpa [hfr7, G.loopless, h20, h21, h02, List.count_cons] using hcv
    rw [List.count_cons] at h'
    simp only [beq_self_eq_true, ↓reduceIte] at h'
    omega
  · left; left; left; right
    simpa [hfr7, G.loopless, h30, h31, h32, h03, List.count_cons] using hcv
  · left; left; right
    simpa [hfr7, G.loopless, h40, h41, h42, h43, h04, List.count_cons] using hcv
  · left; right
    simpa [hfr7, G.loopless, h50, h51, h52, h53, h54, h05, List.count_cons] using hcv
  · right
    simpa [hfr7, G.loopless, h60, h61, h62, h63, h64, h65, h06, List.count_cons] using hcv

/-- If `G` on `Fin 7` has `N(0) = {1, 2, 3}` and `∀ v, 3 ≤ G.degree v`, then
`minDeg3_7_d3 = true`. -/
lemma minDeg3_7_d3_of_forall (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 7, 3 ≤ G.degree v)
    (h01 : decide (G.Adj 0 1) = true) (h02 : decide (G.Adj 0 2) = true)
    (h03 : decide (G.Adj 0 3) = true) (h04 : decide (G.Adj 0 4) = false)
    (h05 : decide (G.Adj 0 5) = false) (h06 : decide (G.Adj 0 6) = false) :
    minDeg3_7_d3 (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5))
      (decide (G.Adj 3 6)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6))
      (decide (G.Adj 5 6)) = true := by
  have hfr7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  have hd (v : Fin 7) : 3 ≤ ((List.finRange 7).map fun j ↦ decide (G.Adj v j)).count true := by
    rw [← degree_eq_count_finRange]
    exact hdeg v
  have hd1 : 2 ≤ [decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 1 5),
      decide (G.Adj 1 6)].count true := by
    have h' : 3 ≤ [true, decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 1 4),
        decide (G.Adj 1 5), decide (G.Adj 1 6)].count true := by
      simpa [hfr7, G.loopless, h10, h01, List.count_cons] using hd 1
    rw [List.count_cons] at h'
    simp only [beq_self_eq_true, ↓reduceIte] at h'
    omega
  have hd2 : 2 ≤ [decide (G.Adj 1 2), decide (G.Adj 2 3), decide (G.Adj 2 4), decide (G.Adj 2 5),
      decide (G.Adj 2 6)].count true := by
    have h' : 3 ≤ [true, decide (G.Adj 1 2), decide (G.Adj 2 3), decide (G.Adj 2 4),
        decide (G.Adj 2 5), decide (G.Adj 2 6)].count true := by
      simpa [hfr7, G.loopless, h20, h21, h02, List.count_cons] using hd 2
    rw [List.count_cons] at h'
    simp only [beq_self_eq_true, ↓reduceIte] at h'
    omega
  have hd3 : 2 ≤ [decide (G.Adj 1 3), decide (G.Adj 2 3), decide (G.Adj 3 4), decide (G.Adj 3 5),
      decide (G.Adj 3 6)].count true := by
    have h' : 3 ≤ [true, decide (G.Adj 1 3), decide (G.Adj 2 3), decide (G.Adj 3 4),
        decide (G.Adj 3 5), decide (G.Adj 3 6)].count true := by
      simpa [hfr7, G.loopless, h30, h31, h32, h03, List.count_cons] using hd 3
    rw [List.count_cons] at h'
    simp only [beq_self_eq_true, ↓reduceIte] at h'
    omega
  have hd4 : 3 ≤ [decide (G.Adj 1 4), decide (G.Adj 2 4), decide (G.Adj 3 4), decide (G.Adj 4 5),
      decide (G.Adj 4 6)].count true := by
    simpa [hfr7, G.loopless, h40, h41, h42, h43, h04, List.count_cons] using hd 4
  have hd5 : 3 ≤ [decide (G.Adj 1 5), decide (G.Adj 2 5), decide (G.Adj 3 5), decide (G.Adj 4 5),
      decide (G.Adj 5 6)].count true := by
    simpa [hfr7, G.loopless, h50, h51, h52, h53, h54, h05, List.count_cons] using hd 5
  have hd6 : 3 ≤ [decide (G.Adj 1 6), decide (G.Adj 2 6), decide (G.Adj 3 6), decide (G.Adj 4 6),
      decide (G.Adj 5 6)].count true := by
    simpa [hfr7, G.loopless, h60, h61, h62, h63, h64, h65, h06, List.count_cons] using hd 6
  simp only [minDeg3_7_d3, Bool.and_eq_true, atLeast2_5_eq_true_iff, atLeast3_5_eq_true_iff]
  exact ⟨⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩

/-- If `G` on `Fin 7` is twin-free, then `hasTwin7Adj = false`. -/
lemma hasTwin7Adj_eq_false (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hnot : ∀ u v : Fin 7, u ≠ v → ¬ ∀ w : Fin 7, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) :
    hasTwin7Adj (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2))
      (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5))
      (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) =
        false := by
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  have nt (u v : Fin 7) (huv : u ≠ v) (ws : List (Fin 7))
      (hcov : ∀ w : Fin 7, w ≠ u → w ≠ v → w ∈ ws) :
      (ws.all fun w ↦ decide (G.Adj u w) == decide (G.Adj v w)) = false :=
    all_beq_adj_eq_false_of_not_twin (hnot u v huv) ws hcov
  have p01 := nt 0 1 (by decide) [2, 3, 4, 5, 6] (by decide)
  have p02 := nt 0 2 (by decide) [1, 3, 4, 5, 6] (by decide)
  have p03 := nt 0 3 (by decide) [1, 2, 4, 5, 6] (by decide)
  have p04 := nt 0 4 (by decide) [1, 2, 3, 5, 6] (by decide)
  have p05 := nt 0 5 (by decide) [1, 2, 3, 4, 6] (by decide)
  have p06 := nt 0 6 (by decide) [1, 2, 3, 4, 5] (by decide)
  have p12 := nt 1 2 (by decide) [0, 3, 4, 5, 6] (by decide)
  have p13 := nt 1 3 (by decide) [0, 2, 4, 5, 6] (by decide)
  have p14 := nt 1 4 (by decide) [0, 2, 3, 5, 6] (by decide)
  have p15 := nt 1 5 (by decide) [0, 2, 3, 4, 6] (by decide)
  have p16 := nt 1 6 (by decide) [0, 2, 3, 4, 5] (by decide)
  have p23 := nt 2 3 (by decide) [0, 1, 4, 5, 6] (by decide)
  have p24 := nt 2 4 (by decide) [0, 1, 3, 5, 6] (by decide)
  have p25 := nt 2 5 (by decide) [0, 1, 3, 4, 6] (by decide)
  have p26 := nt 2 6 (by decide) [0, 1, 3, 4, 5] (by decide)
  have p34 := nt 3 4 (by decide) [0, 1, 2, 5, 6] (by decide)
  have p35 := nt 3 5 (by decide) [0, 1, 2, 4, 6] (by decide)
  have p36 := nt 3 6 (by decide) [0, 1, 2, 4, 5] (by decide)
  have p45 := nt 4 5 (by decide) [0, 1, 2, 3, 6] (by decide)
  have p46 := nt 4 6 (by decide) [0, 1, 2, 3, 5] (by decide)
  have p56 := nt 5 6 (by decide) [0, 1, 2, 3, 4] (by decide)
  simp only [List.all_cons, List.all_nil, Bool.and_true, h10, h20, h21, h30, h31, h32, h40, h41,
    h42, h43, h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65]
      at p01 p02 p03 p04 p05 p06 p12 p13 p14 p15 p16 p23 p24 p25 p26 p34 p35 p36 p45 p46 p56
  simp [hasTwin7Adj, twin5, Bool.and_assoc, p01, p02, p03, p04, p05, p06, p12, p13, p14, p15, p16,
    p23, p24, p25, p26, p34, p35, p36, p45, p46, p56]

private lemma listPairAll_nil_local {α : Type*} (r : α → α → Bool) :
    listPairAll r [] = true := rfl

private lemma listPairAll_cons_local {α : Type*} (r : α → α → Bool) (x : α) (xs : List α) :
    listPairAll r (x :: xs) = ((xs.all fun y ↦ r x y) && listPairAll r xs) := rfl

private lemma isSimp6_to_simp (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (v w0 w1 w2 w3 w4 w5 : Fin 7)
    (hcov : ∀ w : Fin 7, w ≠ v → w ∈ [w0, w1, w2, w3, w4, w5])
    (h : isSimp6 (decide (G.Adj v w0)) (decide (G.Adj v w1)) (decide (G.Adj v w2))
      (decide (G.Adj v w3)) (decide (G.Adj v w4)) (decide (G.Adj v w5)) (decide (G.Adj w0 w1))
      (decide (G.Adj w0 w2)) (decide (G.Adj w0 w3)) (decide (G.Adj w0 w4)) (decide (G.Adj w0 w5))
      (decide (G.Adj w1 w2)) (decide (G.Adj w1 w3)) (decide (G.Adj w1 w4)) (decide (G.Adj w1 w5))
      (decide (G.Adj w2 w3)) (decide (G.Adj w2 w4)) (decide (G.Adj w2 w5)) (decide (G.Adj w3 w4))
      (decide (G.Adj w3 w5)) (decide (G.Adj w4 w5)) = true) :
    G.IsSimplicial v := by
  refine isSimplicial_of_listPairAll v [w0, w1, w2, w3, w4, w5] hcov ?_
  simpa [listPairAll_cons_local, listPairAll_nil_local, isSimp6, Bool.and_assoc] using h

/-- If simplicial vertices do not dominate `G` on `Fin 7`, then `hasSimpDom7Adj = false`. -/
lemma hasSimpDom7Adj_eq_false (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hnot : ¬ G.IsDominatingSet {v : Fin 7 | G.IsSimplicial v}) :
    hasSimpDom7Adj (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2))
      (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5))
      (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) =
        false := by
  by_contra h
  have ht := Bool.eq_true_of_not_eq_false h
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  simp only [hasSimpDom7Adj, slet_eq, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩ := ht
  have hs0 : isSimp6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2))
      (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5))
      (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) = true →
      G.IsSimplicial 0 := isSimp6_to_simp G 0 1 2 3 4 5 6 (by decide)
  have hs1 : isSimp6 (decide (G.Adj 0 1)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (decide (G.Adj 0 2))
      (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5))
      (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) = true →
      G.IsSimplicial 1 := fun hh ↦
    isSimp6_to_simp G 1 0 2 3 4 5 6 (by decide) (by simpa [h10] using hh)
  have hs2 : isSimp6 (decide (G.Adj 0 2)) (decide (G.Adj 1 2)) (decide (G.Adj 2 3))
      (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 0 1))
      (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6))
      (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 4 5))
      (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) = true →
      G.IsSimplicial 2 := fun hh ↦
    isSimp6_to_simp G 2 0 1 3 4 5 6 (by decide) (by simpa [h20, h21] using hh)
  have hs3 : isSimp6 (decide (G.Adj 0 3)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (decide (G.Adj 0 1))
      (decide (G.Adj 0 2)) (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6))
      (decide (G.Adj 1 2)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6))
      (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 4 5))
      (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) = true →
      G.IsSimplicial 3 := fun hh ↦
    isSimp6_to_simp G 3 0 1 2 4 5 6 (by decide) (by simpa [h30, h31, h32] using hh)
  have hs4 : isSimp6 (decide (G.Adj 0 4)) (decide (G.Adj 1 4)) (decide (G.Adj 2 4))
      (decide (G.Adj 3 4)) (decide (G.Adj 4 5)) (decide (G.Adj 4 6)) (decide (G.Adj 0 1))
      (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 5)) (decide (G.Adj 0 6))
      (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (decide (G.Adj 3 5))
      (decide (G.Adj 3 6)) (decide (G.Adj 5 6)) = true →
      G.IsSimplicial 4 := fun hh ↦
    isSimp6_to_simp G 4 0 1 2 3 5 6 (by decide) (by simpa [h40, h41, h42, h43] using hh)
  have hs5 : isSimp6 (decide (G.Adj 0 5)) (decide (G.Adj 1 5)) (decide (G.Adj 2 5))
      (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) (decide (G.Adj 5 6)) (decide (G.Adj 0 1))
      (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 0 6))
      (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 6))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 6)) (decide (G.Adj 3 4))
      (decide (G.Adj 3 6)) (decide (G.Adj 4 6)) = true →
      G.IsSimplicial 5 := fun hh ↦
    isSimp6_to_simp G 5 0 1 2 3 4 6 (by decide) (by simpa [h50, h51, h52, h53, h54] using hh)
  have hs6 : isSimp6 (decide (G.Adj 0 6)) (decide (G.Adj 1 6)) (decide (G.Adj 2 6))
      (decide (G.Adj 3 6)) (decide (G.Adj 4 6)) (decide (G.Adj 5 6)) (decide (G.Adj 0 1))
      (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 0 5))
      (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4)) (decide (G.Adj 1 5))
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 3 4))
      (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) = true →
      G.IsSimplicial 6 := fun hh ↦
    isSimp6_to_simp G 6 0 1 2 3 4 5 (by decide) (by simpa [h60, h61, h62, h63, h64, h65] using hh)
  apply hnot
  intro u hu
  fin_cases u
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd0
    rcases hd0 with
      (((((h0 | ⟨ha, h1⟩) | ⟨ha, h2⟩) | ⟨ha, h3⟩) |
        ⟨ha, h4⟩) | ⟨ha, h5⟩) | ⟨ha, h6⟩
    · exact False.elim (hu (hs0 h0))
    · exact ⟨1, hs1 h1, ha⟩
    · exact ⟨2, hs2 h2, ha⟩
    · exact ⟨3, hs3 h3, ha⟩
    · exact ⟨4, hs4 h4, ha⟩
    · exact ⟨5, hs5 h5, ha⟩
    · exact ⟨6, hs6 h6, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd1
    rcases hd1 with
      (((((h1 | ⟨ha, h0⟩) | ⟨ha, h2⟩) | ⟨ha, h3⟩) |
        ⟨ha, h4⟩) | ⟨ha, h5⟩) | ⟨ha, h6⟩
    · exact False.elim (hu (hs1 h1))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨2, hs2 h2, ha⟩
    · exact ⟨3, hs3 h3, ha⟩
    · exact ⟨4, hs4 h4, ha⟩
    · exact ⟨5, hs5 h5, ha⟩
    · exact ⟨6, hs6 h6, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd2
    rcases hd2 with
      (((((h2 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h3⟩) |
        ⟨ha, h4⟩) | ⟨ha, h5⟩) | ⟨ha, h6⟩
    · exact False.elim (hu (hs2 h2))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨3, hs3 h3, ha⟩
    · exact ⟨4, hs4 h4, ha⟩
    · exact ⟨5, hs5 h5, ha⟩
    · exact ⟨6, hs6 h6, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd3
    rcases hd3 with
      (((((h3 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h2⟩) |
        ⟨ha, h4⟩) | ⟨ha, h5⟩) | ⟨ha, h6⟩
    · exact False.elim (hu (hs3 h3))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨2, hs2 h2, ha.symm⟩
    · exact ⟨4, hs4 h4, ha⟩
    · exact ⟨5, hs5 h5, ha⟩
    · exact ⟨6, hs6 h6, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd4
    rcases hd4 with
      (((((h4 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h2⟩) |
        ⟨ha, h3⟩) | ⟨ha, h5⟩) | ⟨ha, h6⟩
    · exact False.elim (hu (hs4 h4))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨2, hs2 h2, ha.symm⟩
    · exact ⟨3, hs3 h3, ha.symm⟩
    · exact ⟨5, hs5 h5, ha⟩
    · exact ⟨6, hs6 h6, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd5
    rcases hd5 with
      (((((h5 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h2⟩) |
        ⟨ha, h3⟩) | ⟨ha, h4⟩) | ⟨ha, h6⟩
    · exact False.elim (hu (hs5 h5))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨2, hs2 h2, ha.symm⟩
    · exact ⟨3, hs3 h3, ha.symm⟩
    · exact ⟨4, hs4 h4, ha.symm⟩
    · exact ⟨6, hs6 h6, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd6
    rcases hd6 with
      (((((h6 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h2⟩) |
        ⟨ha, h3⟩) | ⟨ha, h4⟩) | ⟨ha, h5⟩
    · exact False.elim (hu (hs6 h6))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨2, hs2 h2, ha.symm⟩
    · exact ⟨3, hs3 h3, ha.symm⟩
    · exact ⟨4, hs4 h4, ha.symm⟩
    · exact ⟨5, hs5 h5, ha.symm⟩

end SevenStructuralCheckers

end Papers.arxiv_2307_05216
