module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965v1,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18965.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Gap Squaring, Hankel Factorization, and 1PFA Error Bounds

This module formalizes Lemma 2.2 (gap squaring), bilinear Hankel factorization of 1nfa gap
functions, and Lemma 4.14 (1PFA strict error-bound conversion for `1P`) from `arXiv:2310.18965v1`.
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. Lemma 2.2: Gap Squaring via Product Construction -/

/-- Product 1nfa for **Lemma 2.2**: simulates two independent runs of `M` on `Q_M × Q_M`,
accepting when both runs halt in the same class (`Q_acc × Q_acc ∪ Q_rej × Q_rej`) and rejecting
when they halt in opposite classes. -/
noncomputable def OneNFA.gapSquare {Sym : Type*} (M : OneNFA Sym) : OneNFA Sym :=
  let accP : Finset (Fin M.numStates × Fin M.numStates) :=
    (M.acc ×ˢ M.acc) ∪ (M.rej ×ˢ M.rej)
  let rejP : Finset (Fin M.numStates × Fin M.numStates) :=
    (M.acc ×ˢ M.rej) ∪ (M.rej ×ˢ M.acc)
  let deltaP : Fin M.numStates × Fin M.numStates → Endmarked Sym →
      Finset (Fin M.numStates × Fin M.numStates) := fun p a ↦
    if p.1 ∈ M.acc ∨ p.1 ∈ M.rej then
      ({p.1} : Finset _) ×ˢ M.delta p.2 a
    else if p.2 ∈ M.acc ∨ p.2 ∈ M.rej then
      M.delta p.1 a ×ˢ {p.2}
    else
      M.delta p.1 a ×ˢ M.delta p.2 a
  OneNFA.ofFintype (M.start, M.start) accP rejP
    (by
      rw [Finset.disjoint_left]
      rintro ⟨q1, q2⟩ h1 h2
      simp only [accP, rejP, Finset.mem_union, Finset.mem_product] at h1 h2
      rcases h1 with ⟨ha1, ha2⟩ | ⟨hr1, hr2⟩ <;> rcases h2 with ⟨ha1', hr2'⟩ | ⟨hr1', ha2'⟩
      · exact Finset.disjoint_left.mp M.disjoint_acc_rej ha2 hr2'
      · exact Finset.disjoint_left.mp M.disjoint_acc_rej ha1 hr1'
      · exact Finset.disjoint_left.mp M.disjoint_acc_rej ha1' hr1
      · exact Finset.disjoint_left.mp M.disjoint_acc_rej ha2' hr2)
    deltaP

lemma OneNFA.sc_gapSquare {Sym : Type*} (M : OneNFA Sym) : M.gapSquare.sc = M.sc ^ 2 := by
  rw [gapSquare, OneNFA.sc_ofFintype, OneNFA.sc_eq_numStates, Fintype.card_prod, Fintype.card_fin,
    sq]

private lemma nfaCountFrom_product_mul {Sym : Type*} (M : OneNFA Sym)
    (T₁ T₂ : Finset (Fin M.numStates))
    (q₁ q₂ : Fin M.numStates) (w : List (Endmarked Sym)) :
    nfaCountFrom ((M.acc ×ˢ M.acc) ∪ (M.rej ×ˢ M.rej))
      ((M.acc ×ˢ M.rej) ∪ (M.rej ×ˢ M.acc))
      (fun p a ↦
        if p.1 ∈ M.acc ∨ p.1 ∈ M.rej then ({p.1} : Finset _) ×ˢ M.delta p.2 a
        else if p.2 ∈ M.acc ∨ p.2 ∈ M.rej then M.delta p.1 a ×ˢ {p.2}
        else M.delta p.1 a ×ˢ M.delta p.2 a)
      (T₁ ×ˢ T₂) (q₁, q₂) w =
    nfaCountFrom M.acc M.rej M.delta T₁ q₁ w * nfaCountFrom M.acc M.rej M.delta T₂ q₂ w := by
  let accP := (M.acc ×ˢ M.acc) ∪ (M.rej ×ˢ M.rej)
  let rejP := (M.acc ×ˢ M.rej) ∪ (M.rej ×ˢ M.acc)
  have hhalt_iff : ∀ p : Fin M.numStates × Fin M.numStates,
      (p ∈ accP ∨ p ∈ rejP) ↔ (p.1 ∈ M.acc ∨ p.1 ∈ M.rej) ∧ (p.2 ∈ M.acc ∨ p.2 ∈ M.rej) := by
    intro p
    simp only [accP, rejP, Finset.mem_union, Finset.mem_product]
    tauto
  induction w generalizing q₁ q₂ with
  | nil =>
    rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
    by_cases h1 : q₁ ∈ M.acc ∨ q₁ ∈ M.rej <;> by_cases h2 : q₂ ∈ M.acc ∨ q₂ ∈ M.rej
    · have hhp : (q₁, q₂) ∈ accP ∨ (q₁, q₂) ∈ rejP := (hhalt_iff (q₁, q₂)).mpr ⟨h1, h2⟩
      dsimp only [accP, rejP] at hhp
      simp only [hhp, h1, h2, ↓reduceIte, Finset.mem_product]
      split_ifs <;> simp_all
    · have hhp : ¬ ((q₁, q₂) ∈ accP ∨ (q₁, q₂) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
      dsimp only [accP, rejP] at hhp
      simp only [hhp, h1, h2, ↓reduceIte, mul_zero]
    · have hhp : ¬ ((q₁, q₂) ∈ accP ∨ (q₁, q₂) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
      dsimp only [accP, rejP] at hhp
      simp only [hhp, h1, h2, ↓reduceIte, zero_mul]
    · have hhp : ¬ ((q₁, q₂) ∈ accP ∨ (q₁, q₂) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
      dsimp only [accP, rejP] at hhp
      simp only [hhp, h1, h2, ↓reduceIte, mul_zero]
  | cons a ws ih =>
    by_cases h1 : q₁ ∈ M.acc ∨ q₁ ∈ M.rej <;> by_cases h2 : q₂ ∈ M.acc ∨ q₂ ∈ M.rej
    · rw [nfaCountFrom_of_mem_halt ((hhalt_iff (q₁, q₂)).mpr ⟨h1, h2⟩),
        nfaCountFrom_of_mem_halt h1, nfaCountFrom_of_mem_halt h2]
      simp only [Finset.mem_product]
      split_ifs <;> simp_all
    · have hnh : ¬ ((q₁, q₂) ∈ accP ∨ (q₁, q₂) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
      rw [nfaCountFrom_cons_of_not_halt (fun h ↦ hnh (Or.inl h)) (fun h ↦ hnh (Or.inr h))]
      simp only [h1, ↓reduceIte, Finset.sum_product, Finset.sum_singleton]
      have hih : ∑ x ∈ M.delta q₂ a,
          nfaCountFrom accP rejP _ (T₁ ×ˢ T₂) (q₁, x) ws =
        ∑ x ∈ M.delta q₂ a,
          nfaCountFrom M.acc M.rej M.delta T₁ q₁ ws *
          nfaCountFrom M.acc M.rej M.delta T₂ x ws :=
        Finset.sum_congr rfl fun x _ ↦ ih q₁ x
      rw [hih, ← Finset.mul_sum]
      have hc1 : nfaCountFrom M.acc M.rej M.delta T₁ q₁ (a :: ws) =
          nfaCountFrom M.acc M.rej M.delta T₁ q₁ ws := by
        rcases h1 with ha1 | hr1
        · rw [nfaCountFrom_of_mem_acc ha1, nfaCountFrom_of_mem_acc ha1]
        · rw [nfaCountFrom_of_mem_rej hr1, nfaCountFrom_of_mem_rej hr1]
      rw [hc1, nfaCountFrom_cons_of_not_halt (fun h ↦ h2 (Or.inl h)) (fun h ↦ h2 (Or.inr h))]
    · have hnh : ¬ ((q₁, q₂) ∈ accP ∨ (q₁, q₂) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
      rw [nfaCountFrom_cons_of_not_halt (fun h ↦ hnh (Or.inl h)) (fun h ↦ hnh (Or.inr h))]
      simp only [h1, h2, ↓reduceIte, Finset.sum_product, Finset.sum_singleton]
      have hih : ∑ x ∈ M.delta q₁ a,
          nfaCountFrom accP rejP _ (T₁ ×ˢ T₂) (x, q₂) ws =
        ∑ x ∈ M.delta q₁ a,
          nfaCountFrom M.acc M.rej M.delta T₁ x ws *
          nfaCountFrom M.acc M.rej M.delta T₂ q₂ ws :=
        Finset.sum_congr rfl fun x _ ↦ ih x q₂
      rw [hih, ← Finset.sum_mul]
      have hc2 : nfaCountFrom M.acc M.rej M.delta T₂ q₂ (a :: ws) =
          nfaCountFrom M.acc M.rej M.delta T₂ q₂ ws := by
        rcases h2 with ha2 | hr2
        · rw [nfaCountFrom_of_mem_acc ha2, nfaCountFrom_of_mem_acc ha2]
        · rw [nfaCountFrom_of_mem_rej hr2, nfaCountFrom_of_mem_rej hr2]
      rw [hc2, nfaCountFrom_cons_of_not_halt (fun h ↦ h1 (Or.inl h)) (fun h ↦ h1 (Or.inr h))]
    · have hnh : ¬ ((q₁, q₂) ∈ accP ∨ (q₁, q₂) ∈ rejP) := by rw [hhalt_iff]; simp [h1, h2]
      rw [nfaCountFrom_cons_of_not_halt (fun h ↦ hnh (Or.inl h)) (fun h ↦ hnh (Or.inr h))]
      simp only [h1, h2, ↓reduceIte, Finset.sum_product]
      have hih : ∑ x ∈ M.delta q₁ a, ∑ y ∈ M.delta q₂ a,
          nfaCountFrom accP rejP _ (T₁ ×ˢ T₂) (x, y) ws =
        ∑ x ∈ M.delta q₁ a, ∑ y ∈ M.delta q₂ a,
          nfaCountFrom M.acc M.rej M.delta T₁ x ws *
          nfaCountFrom M.acc M.rej M.delta T₂ y ws :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ih x y
      rw [hih]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,
        nfaCountFrom_cons_of_not_halt (fun h ↦ h1 (Or.inl h)) (fun h ↦ h1 (Or.inr h)),
        nfaCountFrom_cons_of_not_halt (fun h ↦ h2 (Or.inl h)) (fun h ↦ h2 (Or.inr h))]

private lemma nfaCountFrom_target_union {Q Sym : Type*} [DecidableEq Q]
    (acc rej T₁ T₂ : Finset Q) (hdisj : Disjoint T₁ T₂)
    (delta : Q → Endmarked Sym → Finset Q) (q : Q) (w : List (Endmarked Sym)) :
    nfaCountFrom acc rej delta (T₁ ∪ T₂) q w =
      nfaCountFrom acc rej delta T₁ q w + nfaCountFrom acc rej delta T₂ q w := by
  induction w generalizing q with
  | nil =>
    rw [nfaCountFrom_nil_eq, nfaCountFrom_nil_eq, nfaCountFrom_nil_eq]
    by_cases hhalt : q ∈ acc ∨ q ∈ rej
    · simp only [hhalt, ↓reduceIte, Finset.mem_union]
      by_cases h1 : q ∈ T₁
      · have h2 : q ∉ T₂ := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · by_cases h2 : q ∈ T₂ <;> simp [h1, h2]
    · simp [hhalt]
  | cons a ws ih =>
    rw [nfaCountFrom_cons_eq, nfaCountFrom_cons_eq, nfaCountFrom_cons_eq]
    by_cases hhalt : q ∈ acc ∨ q ∈ rej
    · simp only [hhalt, ↓reduceIte, Finset.mem_union]
      by_cases h1 : q ∈ T₁
      · have h2 : q ∉ T₂ := Finset.disjoint_left.mp hdisj h1
        simp [h1, h2]
      · by_cases h2 : q ∈ T₂ <;> simp [h1, h2]
    · simp only [hhalt, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q' _ ↦ ih q'

lemma OneNFA.acceptCount_gapSquare {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.gapSquare.acceptCount x = M.acceptCount x ^ 2 + M.rejectCount x ^ 2 := by
  rw [gapSquare, acceptCount_ofFintype]
  have hdisj : Disjoint (M.acc ×ˢ M.acc) (M.rej ×ˢ M.rej) := by
    rw [Finset.disjoint_left]
    rintro ⟨q1, q2⟩ h1 h2
    exact Finset.disjoint_left.mp M.disjoint_acc_rej
      (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  rw [nfaCountFrom_target_union _ _ _ _ hdisj,
    nfaCountFrom_product_mul M M.acc M.acc,
    nfaCountFrom_product_mul M M.rej M.rej,
    ← OneNFA.acceptCount_eq_nfaCountFrom, ← OneNFA.rejectCount_eq_nfaCountFrom, sq, sq]

lemma OneNFA.rejectCount_gapSquare {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.gapSquare.rejectCount x = 2 * (M.acceptCount x * M.rejectCount x) := by
  rw [gapSquare, rejectCount_ofFintype]
  have hdisj : Disjoint (M.acc ×ˢ M.rej) (M.rej ×ˢ M.acc) := by
    rw [Finset.disjoint_left]
    rintro ⟨q1, q2⟩ h1 h2
    exact Finset.disjoint_left.mp M.disjoint_acc_rej
      (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  rw [nfaCountFrom_target_union _ _ _ _ hdisj,
    nfaCountFrom_product_mul M M.acc M.rej,
    nfaCountFrom_product_mul M M.rej M.acc,
    ← OneNFA.acceptCount_eq_nfaCountFrom, ← OneNFA.rejectCount_eq_nfaCountFrom]
  ring

lemma OneNFA.gap_gapSquare {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.gapSquare.gap x = (M.gap x) ^ 2 := by
  simp only [OneNFA.gap_eq_sub, acceptCount_gapSquare, rejectCount_gapSquare]
  push_cast
  ring

/-- **Lemma 2.2 (`counting-nfa-2023-web-posting-ver01.tex:662`)**: For any 1nfa `M`, the product
1nfa `N = M.gapSquare` satisfies `#M(x) = #M̄(x) → #N(x) = #N̄(x)` and
`#M(x) ≠ #M̄(x) → #N(x) > #N̄(x)` (with `<` obtained by `N.flip`), with `sc(N) = sc(M)^2`. -/
theorem lemma_2_2_cequal_path_number {Sym : Type*} (M : OneNFA Sym) :
    ∃ N : OneNFA Sym,
      (∀ x, M.acceptCount x = M.rejectCount x → N.acceptCount x = N.rejectCount x) ∧
      (∀ x, M.acceptCount x ≠ M.rejectCount x → N.rejectCount x < N.acceptCount x) ∧
      (∀ x, M.acceptCount x = M.rejectCount x → N.flip.acceptCount x = N.flip.rejectCount x) ∧
      (∀ x, M.acceptCount x ≠ M.rejectCount x → N.flip.acceptCount x < N.flip.rejectCount x) ∧
      N.sc = M.sc ^ 2 := by
  refine ⟨M.gapSquare, ?_, ?_, ?_, ?_, M.sc_gapSquare⟩
  · intro x h
    have hg : M.gap x = 0 := by simp [OneNFA.gap_eq_sub, h]
    have hN : M.gapSquare.gap x = 0 := by rw [M.gap_gapSquare, hg]; norm_num
    simp only [OneNFA.gap_eq_sub] at hN; omega
  · intro x h
    have hg : M.gap x ≠ 0 := by simp only [OneNFA.gap_eq_sub]; omega
    have hpos : 0 < M.gapSquare.gap x := by
      rw [M.gap_gapSquare]; exact sq_pos_of_ne_zero hg
    simp only [OneNFA.gap_eq_sub] at hpos; omega
  · intro x h
    rw [OneNFA.acceptCount_flip, OneNFA.rejectCount_flip]
    have hg : M.gap x = 0 := by simp [OneNFA.gap_eq_sub, h]
    have hN : M.gapSquare.gap x = 0 := by rw [M.gap_gapSquare, hg]; norm_num
    simp only [OneNFA.gap_eq_sub] at hN; omega
  · intro x h
    rw [OneNFA.acceptCount_flip, OneNFA.rejectCount_flip]
    have hg : M.gap x ≠ 0 := by simp only [OneNFA.gap_eq_sub]; omega
    have hpos : 0 < M.gapSquare.gap x := by
      rw [M.gap_gapSquare]; exact sq_pos_of_ne_zero hg
    simp only [OneNFA.gap_eq_sub] at hpos; omega

/-- Factual note on the product set cardinality in the proof of Lemma 2.2 (line 668):
`Q_M × Q_M ∪ {q_acc, q_rej}` has cardinality `|Q_M|^2 + 2`, which strictly exceeds
`2 * |Q_M| + 2` for every `|Q_M| ≥ 3`. -/
theorem lemma_2_2_product_card_exceeds_linear (m : ℕ) (hm : 3 ≤ m) :
    2 * m + 2 < m ^ 2 + 2 := by
  nlinarith

/-! ### 6. Bilinear Hankel Factorization of 1NFA Gap Functions -/

/-- Gap from state `q` on remaining endmarked word `v`. -/
def OneNFA.suffixGap {Sym : Type*} (M : OneNFA Sym) (q : Fin M.numStates)
    (v : List (Endmarked Sym)) : ℤ :=
  (nfaCountFrom M.acc M.rej M.delta M.acc q v : ℤ) -
    (nfaCountFrom M.acc M.rej M.delta M.rej q v : ℤ)

/-- Path reachability count from `cur` to `target` along endmarked prefix `u`. -/
def nfaReachCount {Sym : Type*} (M : OneNFA Sym) :
    Fin M.numStates → List (Endmarked Sym) → Fin M.numStates → ℕ
  | cur, [], target => if cur = target then 1 else 0
  | cur, a :: rest, target =>
    if cur ∈ M.acc ∨ cur ∈ M.rej then
      if cur = target then 1 else 0
    else
      ∑ next ∈ M.delta cur a, nfaReachCount M next rest target

private lemma nfaCountFrom_append_eq_sum {Sym : Type*} (M : OneNFA Sym)
    (T : Finset (Fin M.numStates)) (q : Fin M.numStates) (u v : List (Endmarked Sym)) :
    nfaCountFrom M.acc M.rej M.delta T q (u ++ v) =
      ∑ r : Fin M.numStates,
        nfaReachCount M q u r * nfaCountFrom M.acc M.rej M.delta T r v := by
  induction u generalizing q with
  | nil =>
    simp [nfaReachCount]
  | cons a us ih =>
    by_cases hhalt : q ∈ M.acc ∨ q ∈ M.rej
    · have h1 : nfaCountFrom M.acc M.rej M.delta T q ((a :: us) ++ v) =
          nfaCountFrom M.acc M.rej M.delta T q v := by
        rcases hhalt with ha | hr
        · rw [nfaCountFrom_of_mem_acc ha, nfaCountFrom_of_mem_acc ha]
        · rw [nfaCountFrom_of_mem_rej hr, nfaCountFrom_of_mem_rej hr]
      rw [h1]
      simp [nfaReachCount, hhalt]
    · simp only [List.cons_append]
      rw [nfaCountFrom_cons_of_not_halt (fun h ↦ hhalt (Or.inl h)) (fun h ↦ hhalt (Or.inr h))]
      simp only [nfaReachCount, hhalt, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun next _ ↦ ih next

/-- **Hankel factorization of a 1nfa gap function**: for any prefix `u` and suffix `v`,
`M.gap (u ++ v)` factors through `Fin M.numStates`. -/
theorem OneNFA.gap_append_eq_sum {Sym : Type*} (M : OneNFA Sym) (u v : List Sym) :
    M.gap (u ++ v) =
      ∑ r : Fin M.numStates,
        (nfaReachCount M M.start (Endmarked.left :: u.map Endmarked.sym) r : ℤ) *
          M.suffixGap r (v.map Endmarked.sym ++ [Endmarked.right]) := by
  have hend : endmarked (u ++ v) =
      (Endmarked.left :: u.map Endmarked.sym) ++ (v.map Endmarked.sym ++ [Endmarked.right]) :=
    endmarked_append u v
  simp only [OneNFA.gap_eq_sub, OneNFA.acceptCount_eq_nfaCountFrom,
    OneNFA.rejectCount_eq_nfaCountFrom, hend, nfaCountFrom_append_eq_sum, OneNFA.suffixGap]
  push_cast
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

/-- Prefix vector `u ↦ (nfaReachCount M M.start (▷ u) r : ℤ)` for Hankel factorization. -/
def OneNFA.prefixVec {Sym : Type*} (M : OneNFA Sym) (u : List Sym) (r : Fin M.numStates) : ℤ :=
  (nfaReachCount M M.start (Endmarked.left :: u.map Endmarked.sym) r : ℤ)

/-- Suffix vector `v ↦ M.suffixGap r (v ◁)` for Hankel factorization. -/
def OneNFA.suffixVec {Sym : Type*} (M : OneNFA Sym) (r : Fin M.numStates) (v : List Sym) : ℤ :=
  M.suffixGap r (v.map Endmarked.sym ++ [Endmarked.right])

lemma OneNFA.gap_append_eq_dot {Sym : Type*} (M : OneNFA Sym) (u v : List Sym) :
    M.gap (u ++ v) = ∑ r : Fin M.numStates, M.prefixVec u r * M.suffixVec r v :=
  M.gap_append_eq_sum u v

/-! ### 7. Direct 1NFA-to-1PFA Conversion and Lemma 4.14 (1PFA Error Bound) -/

/-- State space for the direct `(M.sc + 5)`-state 1PFA simulating a 1nfa `M` with bias `-1/3`,
achieving `pAcc(x) - pRej(x) = (2 * M.gap x - 1) / (3 * (M.sc + 1) ^ (|x| + 2))`. -/
private inductive BiasedPFAState (n : ℕ) where
  | live (q : Fin n)
  | accWait
  | rejWait
  | even
  | acc
  | rej
  deriving DecidableEq

private def biasedPFAStateEquiv (n : ℕ) : BiasedPFAState n ≃ Fin n ⊕ Fin 5 where
  toFun := fun
    | .live q => Sum.inl q
    | .accWait => Sum.inr 0
    | .rejWait => Sum.inr 1
    | .even => Sum.inr 2
    | .acc => Sum.inr 3
    | .rej => Sum.inr 4
  invFun := fun
    | Sum.inl q => .live q
    | Sum.inr 0 => .accWait
    | Sum.inr 1 => .rejWait
    | Sum.inr 2 => .even
    | Sum.inr 3 => .acc
    | Sum.inr 4 => .rej
  left_inv := by rintro (q | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (q | i)
    · rfl
    · fin_cases i <;> rfl

private instance instFintypeBiasedPFAState (n : ℕ) : Fintype (BiasedPFAState n) :=
  Fintype.ofEquiv (Fin n ⊕ Fin 5) (biasedPFAStateEquiv n).symm

/-- Construct a rational 1PFA with `M.sc + 5` states whose acceptance/rejection probabilities
satisfy `pAcc x + pRej x = 1` and `pAcc x - pRej x = (2 * M.gap x - 1) / (3 * c ^ (|x| + 2))`
where `c = M.sc + 1`. -/
noncomputable def OneNFA.toBiasedOnePFA {Sym : Type*} (M : OneNFA Sym) : OnePFA Sym :=
  let n := M.numStates
  let c : ℚ := (n + 1 : ℚ)
  let e := Fintype.equivFin (BiasedPFAState n)
  let liveTarget (r : Fin n) : BiasedPFAState n :=
    if r ∈ M.acc then .accWait else if r ∈ M.rej then .rejWait else .live r
  let rowFun (s : BiasedPFAState n) (a : Endmarked Sym) : BiasedPFAState n → ℚ :=
    match s with
    | .acc => fun t ↦ if t = .acc then 1 else 0
    | .rej => fun t ↦ if t = .rej then 1 else 0
    | .even =>
      match a with
      | .right => fun t ↦ if t = .acc then 1 / 2 else if t = .rej then 1 / 2 else 0
      | _ => fun t ↦ if t = .even then 1 else 0
    | .accWait =>
      match a with
      | .right => fun t ↦
        if t = .acc then (1 + 1 / c) / 2 else if t = .rej then (1 - 1 / c) / 2 else 0
      | _ => fun t ↦
        if t = .accWait then 1 / c else if t = .even then 1 - 1 / c else 0
    | .rejWait =>
      match a with
      | .right => fun t ↦
        if t = .acc then (1 - 1 / c) / 2 else if t = .rej then (1 + 1 / c) / 2 else 0
      | _ => fun t ↦
        if t = .rejWait then 1 / c else if t = .even then 1 - 1 / c else 0
    | .live q =>
      if q ∈ M.acc then
        match a with
        | .right => fun t ↦
          if t = .acc then (1 + 1 / c) / 2 else if t = .rej then (1 - 1 / c) / 2 else 0
        | _ => fun t ↦
          if t = .accWait then 1 / c else if t = .even then 1 - 1 / c else 0
      else if q ∈ M.rej then
        match a with
        | .right => fun t ↦
          if t = .acc then (1 - 1 / c) / 2 else if t = .rej then (1 + 1 / c) / 2 else 0
        | _ => fun t ↦
          if t = .rejWait then 1 / c else if t = .even then 1 - 1 / c else 0
      else
        let d := M.delta q a
        match a with
        | .right =>
          let na : ℚ := ((d.filter (· ∈ M.acc)).card : ℚ)
          let nr : ℚ := ((d.filter (· ∈ M.rej)).card : ℚ)
          fun t ↦
            if t = .acc then (c + na - nr) / (2 * c)
            else if t = .rej then (c + nr - na) / (2 * c)
            else 0
        | _ =>
          fun t ↦
            (∑ r ∈ d, if liveTarget r = t then (1 / c : ℚ) else 0) +
            (if t = .even then 1 - (d.card : ℚ) / c else 0)
  have hc_pos : (0 : ℚ) < c := by dsimp only [c]; positivity
  have hc_ge_one : (1 : ℚ) ≤ c := by dsimp only [c]; linarith [show (0 : ℚ) ≤ n by positivity]
  have hinv_le : (1 : ℚ) / c ≤ 1 := by rw [div_le_one hc_pos]; exact hc_ge_one
  have hcard_le : ∀ (q : Fin n) (a : Endmarked Sym), ((M.delta q a).card : ℚ) ≤ c := by
    intro q a
    have h1 : (M.delta q a).card ≤ n := by
      simpa [n] using (Finset.card_le_univ (M.delta q a))
    have h2 : ((M.delta q a).card : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
    dsimp only [c]; linarith
  have hrow_nonneg : ∀ a s t, 0 ≤ rowFun s a t := by
    intro a s t
    cases s with
    | acc => dsimp only [rowFun]; split_ifs <;> norm_num
    | rej => dsimp only [rowFun]; split_ifs <;> norm_num
    | even => cases a <;> dsimp only [rowFun] <;> split_ifs <;> norm_num
    | accWait =>
      cases a <;> dsimp only [rowFun] <;> split_ifs <;> positivity
    | rejWait =>
      cases a <;> dsimp only [rowFun] <;> split_ifs <;> positivity
    | live q =>
      dsimp only [rowFun]
      by_cases hqa : q ∈ M.acc
      · simp only [hqa, ↓reduceIte]
        cases a <;> dsimp only <;> split_ifs <;> positivity
      · by_cases hqr : q ∈ M.rej
        · simp only [hqa, hqr, ↓reduceIte]
          cases a <;> dsimp only <;> split_ifs <;> positivity
        · simp only [hqa, hqr, ↓reduceIte]
          cases a with
          | right =>
            dsimp only
            have hdisj : Disjoint ((M.delta q .right).filter (· ∈ M.acc))
                ((M.delta q .right).filter (· ∈ M.rej)) := by
              rw [Finset.disjoint_left]
              intro r hr1 hr2
              exact Finset.disjoint_left.mp M.disjoint_acc_rej
                (Finset.mem_filter.mp hr1).2 (Finset.mem_filter.mp hr2).2
            have hsum_card : ((M.delta q .right).filter (· ∈ M.acc)).card +
                ((M.delta q .right).filter (· ∈ M.rej)).card ≤ (M.delta q .right).card := by
              rw [← Finset.card_union_of_disjoint hdisj]
              exact Finset.card_le_card
                (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            have hsum_q : (((M.delta q .right).filter (· ∈ M.acc)).card : ℚ) +
                (((M.delta q .right).filter (· ∈ M.rej)).card : ℚ) ≤ c := by
              have hq1 : ((((M.delta q .right).filter (· ∈ M.acc)).card +
                  ((M.delta q .right).filter (· ∈ M.rej)).card : ℕ) : ℚ) ≤
                  ((M.delta q .right).card : ℚ) := by exact_mod_cast hsum_card
              push_cast at hq1
              linarith [hcard_le q .right]
            have hna0 : (0 : ℚ) ≤ ((M.delta q .right).filter (· ∈ M.acc)).card := by positivity
            have hnr0 : (0 : ℚ) ≤ ((M.delta q .right).filter (· ∈ M.rej)).card := by positivity
            split_ifs
            · exact div_nonneg (by linarith) (by positivity)
            · exact div_nonneg (by linarith) (by positivity)
            · exact le_refl 0
          | left =>
            have h1 : 0 ≤ ∑ r ∈ M.delta q .left, if liveTarget r = t then (1 / c : ℚ) else 0 :=
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
            have h2 : 0 ≤ if t = .even then 1 - ((M.delta q .left).card : ℚ) / c else 0 := by
              split_ifs
              · have := (div_le_one hc_pos).mpr (hcard_le q .left); linarith
              · exact le_refl 0
            linarith
          | sym sym0 =>
            have h1 : 0 ≤ ∑ r ∈ M.delta q (.sym sym0),
                if liveTarget r = t then (1 / c : ℚ) else 0 :=
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
            have h2 : 0 ≤ if t = .even then
                1 - ((M.delta q (.sym sym0)).card : ℚ) / c else 0 := by
              split_ifs
              · have := (div_le_one hc_pos).mpr (hcard_le q (.sym sym0)); linarith
              · exact le_refl 0
            linarith
  have hrow_sum : ∀ a s, ∑ t : BiasedPFAState n, rowFun s a t = 1 := by
    intro a s
    have hsum_two : ∀ (x y : ℚ),
        (∑ t : BiasedPFAState n, if t = .acc then x else if t = .rej then y else 0) = x + y := by
      intro x y
      have h1 : (∑ t : BiasedPFAState n, if t = .acc then x else if t = .rej then y else 0) =
          (∑ t : BiasedPFAState n, if t = .acc then x else 0) +
          (∑ t : BiasedPFAState n, if t = .rej then y else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hta : t = .acc
        · subst hta; simp
        · by_cases htr : t = .rej
          · subst htr; simp
          · simp [hta, htr]
      rw [h1, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    have hsum_wait : ∀ (w : BiasedPFAState n) (x y : ℚ), w ≠ .even →
        (∑ t : BiasedPFAState n, if t = w then x else if t = .even then y else 0) = x + y := by
      intro w x y hne
      have h1 : (∑ t : BiasedPFAState n, if t = w then x else if t = .even then y else 0) =
          (∑ t : BiasedPFAState n, if t = w then x else 0) +
          (∑ t : BiasedPFAState n, if t = .even then y else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases htw : t = w
        · subst htw; simp [hne]
        · by_cases hte : t = .even
          · subst hte; simp [htw]
          · simp [htw, hte]
      rw [h1, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    cases s with
    | acc => simp [rowFun]
    | rej => simp [rowFun]
    | even =>
      cases a <;> dsimp only [rowFun]
      · simp
      · simp
      · rw [hsum_two]; ring
    | accWait =>
      cases a <;> dsimp only [rowFun]
      · rw [hsum_wait _ _ _ (by intro h; cases h)]; ring
      · rw [hsum_wait _ _ _ (by intro h; cases h)]; ring
      · rw [hsum_two]; ring
    | rejWait =>
      cases a <;> dsimp only [rowFun]
      · rw [hsum_wait _ _ _ (by intro h; cases h)]; ring
      · rw [hsum_wait _ _ _ (by intro h; cases h)]; ring
      · rw [hsum_two]; ring
    | live q =>
      dsimp only [rowFun]
      by_cases hqa : q ∈ M.acc
      · simp only [hqa, ↓reduceIte]
        cases a
        · rw [hsum_wait _ _ _ (by intro h; cases h)]; ring
        · rw [hsum_wait _ _ _ (by intro h; cases h)]; ring
        · rw [hsum_two]; ring
      · by_cases hqr : q ∈ M.rej
        · simp only [hqa, hqr, ↓reduceIte]
          cases a
          · rw [hsum_wait _ _ _ (by intro h; cases h)]; ring
          · rw [hsum_wait _ _ _ (by intro h; cases h)]; ring
          · rw [hsum_two]; ring
        · simp only [hqa, hqr, ↓reduceIte]
          cases a with
          | right =>
            rw [hsum_two]
            have hcne : c ≠ 0 := ne_of_gt hc_pos
            field_simp [hcne]; ring
          | left =>
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
              nsmul_eq_mul, Finset.sum_ite_eq']
            have hcne : c ≠ 0 := ne_of_gt hc_pos
            field_simp [hcne]; ring
          | sym sym0 =>
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
              nsmul_eq_mul, Finset.sum_ite_eq']
            have hcne : c ≠ 0 := ne_of_gt hc_pos
            field_simp [hcne]; ring
  let initFun : BiasedPFAState n → ℚ := fun s ↦
    (if s = liveTarget M.start then (2 / 3 : ℚ) else 0) +
    (if s = .rejWait then (1 / 3 : ℚ) else 0)
  { numStates := Fintype.card (BiasedPFAState n)
    init := fun i ↦ initFun (e.symm i)
    trans := fun a ↦ Matrix.of fun i j ↦ rowFun (e.symm i) a (e.symm j)
    acc := {e .acc}
    rej := {e .rej}
    disjoint_acc_rej := by
      rw [Finset.disjoint_singleton]
      intro h
      have := e.injective h
      cases this
    init_nonneg := fun i ↦ by
      dsimp only [initFun]
      have h1 : (0 : ℚ) ≤ if e.symm i = liveTarget M.start then 2 / 3 else 0 := by
        split_ifs <;> norm_num
      have h2 : (0 : ℚ) ≤ if e.symm i = .rejWait then 1 / 3 else 0 := by
        split_ifs <;> norm_num
      linarith
    init_sum_one := by
      rw [Fintype.sum_equiv e.symm _ (fun s ↦ initFun s) (fun _ ↦ rfl)]
      simp only [initFun, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    trans_nonneg := fun a i j ↦ hrow_nonneg a (e.symm i) (e.symm j)
    trans_row_sum_one := fun a i ↦ by
      simp only [Matrix.of_apply]
      rw [Fintype.sum_equiv e.symm _ (fun t ↦ rowFun (e.symm i) a t) (fun _ ↦ rfl)]
      exact hrow_sum a (e.symm i) }

lemma OneNFA.sc_toBiasedOnePFA {Sym : Type*} (M : OneNFA Sym) :
    M.toBiasedOnePFA.sc = M.sc + 5 := by
  rw [OnePFA.sc_eq_numStates, OneNFA.sc_eq_numStates]
  change Fintype.card (BiasedPFAState M.numStates) = M.numStates + 5
  rw [Fintype.card_congr (biasedPFAStateEquiv M.numStates)]
  simp [Fintype.card_sum, Fintype.card_fin]

private lemma biasedOnePFA_eval {Sym : Type*} (M : OneNFA Sym) :
    ∀ (w : List (Endmarked Sym)) (hw : w ≠ []),
      w.getLast hw = Endmarked.right →
      (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
      let P := M.toBiasedOnePFA
      let e := Fintype.equivFin (BiasedPFAState M.numStates)
      let c : ℚ := (M.numStates + 1 : ℚ)
      (∀ s, P.transWord w (e s) (e .acc) + P.transWord w (e s) (e .rej) = 1) ∧
      P.transWord w (e .even) (e .acc) - P.transWord w (e .even) (e .rej) = 0 ∧
      P.transWord w (e .accWait) (e .acc) - P.transWord w (e .accWait) (e .rej) =
        1 / c ^ w.length ∧
      P.transWord w (e .rejWait) (e .acc) - P.transWord w (e .rejWait) (e .rej) =
        -(1 / c ^ w.length) ∧
      (∀ q : Fin M.numStates,
        P.transWord w (e (.live q)) (e .acc) - P.transWord w (e (.live q)) (e .rej) =
        ((nfaCountFrom M.acc M.rej M.delta M.acc q w : ℚ) -
         (nfaCountFrom M.acc M.rej M.delta M.rej q w : ℚ)) / c ^ w.length) := by
  intro w
  let P := M.toBiasedOnePFA
  let e := Fintype.equivFin (BiasedPFAState M.numStates)
  let c : ℚ := (M.numStates + 1 : ℚ)
  have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons a ws ih =>
    intro _ hlast hinit
    cases ws with
    | nil =>
      have ha : a = Endmarked.right := by simpa using hlast
      subst ha
      have htw : P.transWord [.right] = P.trans .right := by
        simp [OnePFA.transWord_cons]
      have hval : ∀ s t, P.transWord [.right] (e s) (e t) =
          (P.trans .right) (e s) (e t) := fun s t ↦ by rw [htw]
      have hrej_ne_acc : (BiasedPFAState.rej : BiasedPFAState M.numStates) ≠ .acc := by
        intro h; cases h
      have hc_ne' : ((M.numStates : ℚ) + 1) ≠ 0 := hc_ne
      have h1 : ∀ s, P.transWord [.right] (e s) (e .acc) +
          P.transWord [.right] (e s) (e .rej) = 1 := by
        intro s
        rw [hval, hval]
        cases s with
        | acc => simp [P, OneNFA.toBiasedOnePFA, e]
        | rej => simp [P, OneNFA.toBiasedOnePFA, e]
        | even =>
          simp only [P, OneNFA.toBiasedOnePFA, e, Matrix.of_apply, Equiv.symm_apply_apply,
            ↓reduceIte, hrej_ne_acc]
          ring
        | accWait =>
          simp only [P, OneNFA.toBiasedOnePFA, e, Matrix.of_apply, Equiv.symm_apply_apply,
            ↓reduceIte, hrej_ne_acc]
          ring
        | rejWait =>
          simp only [P, OneNFA.toBiasedOnePFA, e, Matrix.of_apply, Equiv.symm_apply_apply,
            ↓reduceIte, hrej_ne_acc]
          ring
        | live q =>
          simp only [P, OneNFA.toBiasedOnePFA, e, Matrix.of_apply, Equiv.symm_apply_apply]
          by_cases hqa : q ∈ M.acc
          · simp only [hqa, ↓reduceIte, hrej_ne_acc]; ring
          · by_cases hqr : q ∈ M.rej
            · simp only [hqa, hqr, ↓reduceIte, hrej_ne_acc]; ring
            · simp only [hqa, hqr, ↓reduceIte, hrej_ne_acc]
              field_simp [hc_ne']; ring
      refine ⟨h1, ?_, ?_, ?_, ?_⟩
      · rw [hval, hval]; simp [P, OneNFA.toBiasedOnePFA, e]
      · rw [hval, hval]
        simp only [P, OneNFA.toBiasedOnePFA, e, Matrix.of_apply, Equiv.symm_apply_apply,
          ↓reduceIte, hrej_ne_acc, List.length_singleton, pow_one]
        field_simp [hc_ne']; ring
      · rw [hval, hval]
        simp only [P, OneNFA.toBiasedOnePFA, e, Matrix.of_apply, Equiv.symm_apply_apply,
          ↓reduceIte, hrej_ne_acc, List.length_singleton, pow_one]
        field_simp [hc_ne']; ring
      · intro q
        rw [hval, hval]
        simp only [P, OneNFA.toBiasedOnePFA, e, Matrix.of_apply, Equiv.symm_apply_apply,
          List.length_singleton, pow_one]
        by_cases hqa : q ∈ M.acc
        · have hqr : q ∉ M.rej := Finset.disjoint_left.mp M.disjoint_acc_rej hqa
          rw [nfaCountFrom_of_mem_acc hqa, nfaCountFrom_of_mem_acc hqa]
          simp only [hqa, hqr, ↓reduceIte, hrej_ne_acc, Nat.cast_one, Nat.cast_zero]
          field_simp [hc_ne']; ring
        · by_cases hqr : q ∈ M.rej
          · rw [nfaCountFrom_of_mem_rej hqr, nfaCountFrom_of_mem_rej hqr]
            simp only [hqa, hqr, ↓reduceIte, hrej_ne_acc, Nat.cast_one, Nat.cast_zero]
            field_simp [hc_ne']; ring
          · rw [nfaCountFrom_cons_of_not_halt hqa hqr, nfaCountFrom_cons_of_not_halt hqa hqr]
            simp only [hqa, hqr, ↓reduceIte, hrej_ne_acc]
            have hca : ∑ r ∈ M.delta q .right,
                (nfaCountFrom M.acc M.rej M.delta M.acc r [] : ℚ) =
                (((M.delta q .right).filter (· ∈ M.acc)).card : ℚ) := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              push_cast
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [nfaCountFrom_nil_eq]
              by_cases hra : r ∈ M.acc
              · simp [hra]
              · by_cases hrr : r ∈ M.rej <;> simp [hra, hrr]
            have hcr : ∑ r ∈ M.delta q .right,
                (nfaCountFrom M.acc M.rej M.delta M.rej r [] : ℚ) =
                (((M.delta q .right).filter (· ∈ M.rej)).card : ℚ) := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              push_cast
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [nfaCountFrom_nil_eq]
              by_cases hrr : r ∈ M.rej
              · simp [hrr]
              · by_cases hra : r ∈ M.acc <;> simp [hra, hrr]
            rw [Nat.cast_sum, Nat.cast_sum, hca, hcr]
            field_simp [hc_ne']; ring
    | cons b bs =>
      have ha : a ≠ Endmarked.right := hinit a (by simp)
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hlast' : (b :: bs).getLast hne = Endmarked.right := by
        simpa [List.getLast_cons hne] using hlast
      have hinit' : ∀ y ∈ (b :: bs).dropLast, y ≠ Endmarked.right := fun y hy ↦
        hinit y (by simp [hy])
      rcases ih hne hlast' hinit' with ⟨ih_sum, ih_even, ih_accW, ih_rejW, ih_live⟩
      change (∀ s, P.transWord (b :: bs) (e s) (e .acc) + P.transWord (b :: bs) (e s) (e .rej) = 1)
        at ih_sum
      change P.transWord (b :: bs) (e .even) (e .acc) -
          P.transWord (b :: bs) (e .even) (e .rej) = 0 at ih_even
      change P.transWord (b :: bs) (e .accWait) (e .acc) -
          P.transWord (b :: bs) (e .accWait) (e .rej) = 1 / c ^ (b :: bs).length at ih_accW
      change P.transWord (b :: bs) (e .rejWait) (e .acc) -
          P.transWord (b :: bs) (e .rejWait) (e .rej) = -(1 / c ^ (b :: bs).length) at ih_rejW
      change (∀ q : Fin M.numStates,
          P.transWord (b :: bs) (e (.live q)) (e .acc) -
            P.transWord (b :: bs) (e (.live q)) (e .rej) =
          ((nfaCountFrom M.acc M.rej M.delta M.acc q (b :: bs) : ℚ) -
           (nfaCountFrom M.acc M.rej M.delta M.rej q (b :: bs) : ℚ)) / c ^ (b :: bs).length)
        at ih_live
      have hstep_sum : ∀ s,
          P.transWord (a :: b :: bs) (e s) (e .acc) +
          P.transWord (a :: b :: bs) (e s) (e .rej) = 1 := by
        intro s
        rw [OnePFA.transWord_cons,
          show (P.trans a * P.transWord (b :: bs)) (e s) (e .acc) =
            ∑ k, P.trans a (e s) k * P.transWord (b :: bs) k (e .acc) from Matrix.mul_apply,
          show (P.trans a * P.transWord (b :: bs)) (e s) (e .rej) =
            ∑ k, P.trans a (e s) k * P.transWord (b :: bs) k (e .rej) from Matrix.mul_apply,
          ← Finset.sum_add_distrib]
        calc ∑ k, (P.trans a (e s) k * P.transWord (b :: bs) k (e .acc) +
              P.trans a (e s) k * P.transWord (b :: bs) k (e .rej))
            = ∑ k, P.trans a (e s) k *
                (P.transWord (b :: bs) k (e .acc) + P.transWord (b :: bs) k (e .rej)) :=
              Finset.sum_congr rfl fun k _ ↦ (mul_add _ _ _).symm
          _ = ∑ t, P.trans a (e s) (e t) *
                (P.transWord (b :: bs) (e t) (e .acc) + P.transWord (b :: bs) (e t) (e .rej)) :=
              (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
          _ = ∑ t, P.trans a (e s) (e t) * 1 :=
              Finset.sum_congr rfl fun t _ ↦ by rw [ih_sum t]
          _ = ∑ k, P.trans a (e s) k := by
              simp only [mul_one]; exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
          _ = 1 := P.trans_row_sum_one a (e s)
      have hstep_diff : ∀ s,
          P.transWord (a :: b :: bs) (e s) (e .acc) -
          P.transWord (a :: b :: bs) (e s) (e .rej) =
          ∑ t : BiasedPFAState M.numStates,
            (P.trans a (e s) (e t)) *
              (P.transWord (b :: bs) (e t) (e .acc) - P.transWord (b :: bs) (e t) (e .rej)) := by
        intro s
        rw [OnePFA.transWord_cons,
          show (P.trans a * P.transWord (b :: bs)) (e s) (e .acc) =
            ∑ k, P.trans a (e s) k * P.transWord (b :: bs) k (e .acc) from Matrix.mul_apply,
          show (P.trans a * P.transWord (b :: bs)) (e s) (e .rej) =
            ∑ k, P.trans a (e s) k * P.transWord (b :: bs) k (e .rej) from Matrix.mul_apply,
          ← Finset.sum_sub_distrib]
        exact (Fintype.sum_equiv e _ _ (fun t ↦ by simp [mul_sub])).symm
      refine ⟨hstep_sum, ?_, ?_, ?_, ?_⟩
      · rw [hstep_diff]
        have hrow : ∀ t, P.trans a (e .even) (e t) = if t = .even then 1 else 0 := by
          intro t; cases a <;> simp [P, OneNFA.toBiasedOnePFA, e] at ha ⊢
        simp_rw [hrow]
        simp [ih_even]
      · rw [hstep_diff]
        have hrow : ∀ t, P.trans a (e .accWait) (e t) =
            if t = .accWait then 1 / c else if t = .even then 1 - 1 / c else 0 := by
          intro t; cases a <;> simp [P, OneNFA.toBiasedOnePFA, e, c] at ha ⊢
        simp_rw [hrow]
        have hsum_w : (∑ t : BiasedPFAState M.numStates,
            (if t = .accWait then 1 / c else if t = .even then 1 - 1 / c else 0) *
              (P.transWord (b :: bs) (e t) (e .acc) - P.transWord (b :: bs) (e t) (e .rej))) =
            (1 / c) * (1 / c ^ (b :: bs).length) := by
          rw [Finset.sum_eq_single .accWait]
          · simp [ih_accW]
          · intro t _ hne_t
            by_cases hte : t = .even
            · subst hte; simp [ih_even]
            · simp [hne_t, hte]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_w, show (a :: b :: bs).length = (b :: bs).length + 1 from rfl, pow_succ']
        field_simp [hc_ne]; rfl
      · rw [hstep_diff]
        have hrow : ∀ t, P.trans a (e .rejWait) (e t) =
            if t = .rejWait then 1 / c else if t = .even then 1 - 1 / c else 0 := by
          intro t; cases a <;> simp [P, OneNFA.toBiasedOnePFA, e, c] at ha ⊢
        simp_rw [hrow]
        have hsum_w : (∑ t : BiasedPFAState M.numStates,
            (if t = .rejWait then 1 / c else if t = .even then 1 - 1 / c else 0) *
              (P.transWord (b :: bs) (e t) (e .acc) - P.transWord (b :: bs) (e t) (e .rej))) =
            (1 / c) * (-(1 / c ^ (b :: bs).length)) := by
          rw [Finset.sum_eq_single .rejWait]
          · simp [ih_rejW]
          · intro t _ hne_t
            by_cases hte : t = .even
            · subst hte; simp [ih_even]
            · simp [hne_t, hte]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_w, show (a :: b :: bs).length = (b :: bs).length + 1 from rfl, pow_succ']
        field_simp [hc_ne]; rfl
      · intro q
        rw [hstep_diff]
        by_cases hqa : q ∈ M.acc
        · have hqr : q ∉ M.rej := Finset.disjoint_left.mp M.disjoint_acc_rej hqa
          have hrow : ∀ t, P.trans a (e (.live q)) (e t) =
              if t = .accWait then 1 / c else if t = .even then 1 - 1 / c else 0 := by
            intro t; cases a <;> simp [P, OneNFA.toBiasedOnePFA, e, c, hqa] at ha ⊢
          simp_rw [hrow]
          rw [Finset.sum_eq_single .accWait]
          · simp only [↓reduceIte, ih_accW, nfaCountFrom_of_mem_acc hqa, hqa, hqr,
              Nat.cast_one, Nat.cast_zero, sub_zero,
              show (a :: b :: bs).length = (b :: bs).length + 1 from rfl, pow_succ']
            field_simp [hc_ne]; rfl
          · intro t _ hne_t
            by_cases hte : t = .even
            · subst hte; simp [ih_even]
            · simp [hne_t, hte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hqr : q ∈ M.rej
          · have hrow : ∀ t, P.trans a (e (.live q)) (e t) =
                if t = .rejWait then 1 / c else if t = .even then 1 - 1 / c else 0 := by
              intro t; cases a <;> simp [P, OneNFA.toBiasedOnePFA, e, c, hqa, hqr] at ha ⊢
            simp_rw [hrow]
            rw [Finset.sum_eq_single .rejWait]
            · simp only [↓reduceIte, ih_rejW, nfaCountFrom_of_mem_rej hqr, hqa, hqr,
                Nat.cast_one, Nat.cast_zero, zero_sub,
                show (a :: b :: bs).length = (b :: bs).length + 1 from rfl, pow_succ']
              field_simp [hc_ne]; rfl
            · intro t _ hne_t
              by_cases hte : t = .even
              · subst hte; simp [ih_even]
              · simp [hne_t, hte]
            · intro h; exact absurd (Finset.mem_univ _) h
          · let liveTarget (r : Fin M.numStates) : BiasedPFAState M.numStates :=
              if r ∈ M.acc then .accWait else if r ∈ M.rej then .rejWait else .live r
            have hrow : ∀ t, P.trans a (e (.live q)) (e t) =
                (∑ r ∈ M.delta q a, if liveTarget r = t then (1 / c : ℚ) else 0) +
                (if t = .even then 1 - ((M.delta q a).card : ℚ) / c else 0) := by
              intro t; cases a <;>
                simp [P, OneNFA.toBiasedOnePFA, e, c, hqa, hqr, liveTarget] at ha ⊢
            simp_rw [hrow, add_mul]
            rw [Finset.sum_add_distrib]
            have heven_zero : ∑ t : BiasedPFAState M.numStates,
                (if t = .even then 1 - ((M.delta q a).card : ℚ) / c else 0) *
                  (P.transWord (b :: bs) (e t) (e .acc) - P.transWord (b :: bs) (e t) (e .rej)) =
                0 := by
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              split_ifs with ht
              · subst ht; rw [ih_even, mul_zero]
              · rw [zero_mul]
            rw [heven_zero, add_zero]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            have hinner : ∀ r ∈ M.delta q a,
                (∑ t : BiasedPFAState M.numStates,
                  (if liveTarget r = t then (1 / c : ℚ) else 0) *
                    (P.transWord (b :: bs) (e t) (e .acc) - P.transWord (b :: bs) (e t) (e .rej))) =
                (1 / c) *
                  (((nfaCountFrom M.acc M.rej M.delta M.acc r (b :: bs) : ℚ) -
                    (nfaCountFrom M.acc M.rej M.delta M.rej r (b :: bs) : ℚ)) /
                    c ^ (b :: bs).length) := by
              intro r _
              rw [Finset.sum_eq_single (liveTarget r)]
              · simp only [↓reduceIte]
                congr 1
                dsimp only [liveTarget]
                by_cases hra : r ∈ M.acc
                · have hrr : r ∉ M.rej := Finset.disjoint_left.mp M.disjoint_acc_rej hra
                  simp [hra, hrr, ih_accW, nfaCountFrom_of_mem_acc hra]
                · by_cases hrr : r ∈ M.rej
                  · simp only [hra, hrr, ↓reduceIte, ih_rejW, nfaCountFrom_of_mem_rej hrr,
                      Nat.cast_zero, Nat.cast_one]
                    ring
                  · simp [hra, hrr, ih_live r]
              · intro t _ hne_t; simp [hne_t.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_div,
              nfaCountFrom_cons_of_not_halt hqa hqr, nfaCountFrom_cons_of_not_halt hqa hqr,
              Nat.cast_sum, Nat.cast_sum, Finset.sum_sub_distrib,
              show (a :: b :: bs).length = (b :: bs).length + 1 from rfl, pow_succ']
            field_simp [hc_ne]; dsimp only [c]; ring

lemma OneNFA.toBiasedOnePFA_probs {Sym : Type*} (M : OneNFA Sym) (x : List Sym) :
    M.toBiasedOnePFA.pAcc x + M.toBiasedOnePFA.pRej x = 1 ∧
    M.toBiasedOnePFA.pAcc x - M.toBiasedOnePFA.pRej x =
      (2 * (M.gap x : ℚ) - 1) / (3 * ((M.numStates + 1 : ℚ)) ^ (x.length + 2)) := by
  let P := M.toBiasedOnePFA
  let e := Fintype.equivFin (BiasedPFAState M.numStates)
  let c : ℚ := (M.numStates + 1 : ℚ)
  have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
  rcases biasedOnePFA_eval M (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
      (fun _ ha ↦ endmarked_dropLast_ne_right x ha) with
    ⟨hsum, _, haccW, hrejW, hlive⟩
  rw [length_endmarked] at haccW hrejW hlive
  have hpAcc : P.pAcc x = ∑ s : BiasedPFAState M.numStates,
      P.init (e s) * P.transWord (endmarked x) (e s) (e .acc) := by
    simp only [OnePFA.pAcc_eq_sum, P, OneNFA.toBiasedOnePFA, Finset.sum_singleton,
      OnePFA.distAfter_eq_vecMul, Matrix.vecMul, dotProduct]
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
  have hpRej : P.pRej x = ∑ s : BiasedPFAState M.numStates,
      P.init (e s) * P.transWord (endmarked x) (e s) (e .rej) := by
    simp only [OnePFA.pRej_eq_sum, P, OneNFA.toBiasedOnePFA, Finset.sum_singleton,
      OnePFA.distAfter_eq_vecMul, Matrix.vecMul, dotProduct]
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
  let liveTarget (r : Fin M.numStates) : BiasedPFAState M.numStates :=
    if r ∈ M.acc then .accWait else if r ∈ M.rej then .rejWait else .live r
  constructor
  · rw [hpAcc, hpRej, ← Finset.sum_add_distrib]
    calc ∑ s, (P.init (e s) * P.transWord (endmarked x) (e s) (e .acc) +
          P.init (e s) * P.transWord (endmarked x) (e s) (e .rej))
        = ∑ s, P.init (e s) * 1 := Finset.sum_congr rfl fun s _ ↦ by
            rw [← mul_add, hsum s]
      _ = ∑ i, P.init i := by
            simp only [mul_one]
            exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = 1 := P.init_sum_one
  · rw [hpAcc, hpRej, ← Finset.sum_sub_distrib]
    have hinit_eq : ∀ s : BiasedPFAState M.numStates, P.init (e s) =
        (if s = liveTarget M.start then (2 / 3 : ℚ) else 0) +
        (if s = .rejWait then (1 / 3 : ℚ) else 0) := by
      intro s
      simp [P, OneNFA.toBiasedOnePFA, e, liveTarget]
    simp_rw [← mul_sub, hinit_eq, add_mul]
    rw [Finset.sum_add_distrib]
    have hs1 : (∑ s : BiasedPFAState M.numStates,
        (if s = liveTarget M.start then (2 / 3 : ℚ) else 0) *
          (P.transWord (endmarked x) (e s) (e .acc) - P.transWord (endmarked x) (e s) (e .rej))) =
        (2 / 3 : ℚ) * ((M.gap x : ℚ) / c ^ (x.length + 2)) := by
      rw [Finset.sum_eq_single (liveTarget M.start)]
      · simp only [↓reduceIte]
        congr 1
        dsimp only [liveTarget]
        by_cases hqa : M.start ∈ M.acc
        · have hqr : M.start ∉ M.rej := Finset.disjoint_left.mp M.disjoint_acc_rej hqa
          simp only [hqa, ↓reduceIte]
          dsimp only [P, e, c]
          rw [haccW]
          simp [OneNFA.gap_eq_sub, OneNFA.acceptCount_eq_nfaCountFrom,
            OneNFA.rejectCount_eq_nfaCountFrom, nfaCountFrom_of_mem_acc hqa, hqa, hqr]
        · by_cases hqr : M.start ∈ M.rej
          · simp only [hqa, hqr, ↓reduceIte]
            dsimp only [P, e, c]
            rw [hrejW]
            simp only [OneNFA.gap_eq_sub, OneNFA.acceptCount_eq_nfaCountFrom,
              OneNFA.rejectCount_eq_nfaCountFrom, nfaCountFrom_of_mem_rej hqr, hqa, hqr,
              ↓reduceIte]
            push_cast; ring
          · simp only [hqa, hqr, ↓reduceIte]
            dsimp only [P, e, c]
            rw [hlive M.start]
            simp [OneNFA.gap_eq_sub, OneNFA.acceptCount_eq_nfaCountFrom,
              OneNFA.rejectCount_eq_nfaCountFrom]
      · intro s _ hne_s; simp [hne_s]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ s : BiasedPFAState M.numStates,
        (if s = .rejWait then (1 / 3 : ℚ) else 0) *
          (P.transWord (endmarked x) (e s) (e .acc) - P.transWord (endmarked x) (e s) (e .rej))) =
        (1 / 3 : ℚ) * (-(1 / c ^ (x.length + 2))) := by
      rw [Finset.sum_eq_single .rejWait]
      · simp only [↓reduceIte]
        dsimp only [P, e, c]
        rw [hrejW]
      · intro s _ hne_s; simp [hne_s]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2]
    have hpow : c ^ (x.length + 2) ≠ 0 := pow_ne_zero _ hc_ne
    dsimp only [c] at hpow ⊢
    field_simp [hpow]; ring

/-- **Lemma 4.14 (`counting-nfa-2023-web-posting-ver01.tex:1158`)**: Every family `L ∈ 1P` is
witnessed by a polynomial-size family of `OnePFA`s satisfying strict `pAcc > 1/2` on `L_n^(+)` and
strict `pRej > 1/2` on `L_n^(-)`. -/
theorem lemma_4_14_error_bound_qpfa {Sym : Type*} {L : PromiseFamily Sym}
    (hL : L ∈ Class1P Sym) :
    ∃ (p : Polynomial ℕ) (M : ℕ → OnePFA Sym),
      (∀ n, (M n).sc ≤ p.eval n) ∧
      (∀ n, (∀ x ∈ (L n).yes, (1 : ℚ) / 2 < (M n).pAcc x) ∧
            (∀ x ∈ (L n).no, (1 : ℚ) / 2 < (M n).pRej x)) := by
  rw [mem_Class1P_iff_oneNFA] at hL
  rcases hL with ⟨p, N, hsc, hN⟩
  refine ⟨p + Polynomial.C 5, fun n ↦ (N n).toBiasedOnePFA, ?_, ?_⟩
  · intro n
    rw [OneNFA.sc_toBiasedOnePFA, Polynomial.eval_add, Polynomial.eval_C]
    exact Nat.add_le_add_right (hsc n) 5
  · intro n
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases (N n).toBiasedOnePFA_probs x with ⟨hsum, hdiff⟩
      have hg : (1 : ℚ) ≤ ((N n).gap x : ℚ) := by
        have := (hN n).1 x hx; exact_mod_cast (show (1 : ℤ) ≤ (N n).gap x by omega)
      have hden : (0 : ℚ) < 3 * (((N n).numStates + 1 : ℚ)) ^ (x.length + 2) := by positivity
      have hpos : (0 : ℚ) < (N n).toBiasedOnePFA.pAcc x - (N n).toBiasedOnePFA.pRej x := by
        rw [hdiff]; exact div_pos (by linarith) hden
      linarith
    · rcases (N n).toBiasedOnePFA_probs x with ⟨hsum, hdiff⟩
      have hg : ((N n).gap x : ℚ) ≤ 0 := by
        have := (hN n).2 x hx; exact_mod_cast this
      have hden : (0 : ℚ) < 3 * (((N n).numStates + 1 : ℚ)) ^ (x.length + 2) := by positivity
      have hneg : (N n).toBiasedOnePFA.pAcc x - (N n).toBiasedOnePFA.pRej x < 0 := by
        rw [hdiff]; exact div_neg_of_neg_of_pos (by linarith) hden
      linarith

end Papers.arxiv_2310_18965
