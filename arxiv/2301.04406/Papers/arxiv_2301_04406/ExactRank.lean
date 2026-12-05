module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Property
   Testing of the Binary Rank", arXiv:2301.04406, https://arxiv.org/abs/2301.04406. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04406.NonAdaptiveTester

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 5 & Main Theorems: Testing Exact $s$-Binary Rank, Theorems `\ref{TH1}` and `\ref{TH2}`

Formalizes Section 5 and the full headline Theorems `\ref{TH1}` and `\ref{TH2}` of Nader H.
Bshouty, *"A Note on Property Testing of the Binary Rank"* (`arXiv:2301.04406`):

- **Lemma `\ref{ChRC}` (`main.tex:613-618`)**: `sBinaryRank_le_add_one_of_diff_one_row`,
  `abs_sub_sBinaryRank_le_one_of_diff_one_row`, `abs_sub_sBinaryRank_le_one_of_diff_one_col`, and
  Lipschitz distance bound `abs_sub_sBinaryRank_le_matrixDist`.
- **Counterexample to unguarded Lemma `\ref{EEE}` and unguarded exact-rank reduction
  (`main.tex:620-637`)**: `lemma_EEE_counterexample_of_gt_min` at `n = 1, m = 100, d = 2, s = 1`,
  `ε = 1 / 2`, `M = 0` (`m * n = 100 ≥ 16 = 2 * d^2 / ε`, yet no `1 × 100` matrix has `1`-binary
  rank `2`, so `M` is `1/2`-far from `rank = 2` while the unguarded reduction accepts with
  probability `1`).
- **Repaired Lemma `\ref{EEE}` (`main.tex:620-628`)**: `isClose_sBinaryRank_eq_of_isClose_le`
  and `isFar_sBinaryRank_le_of_isFar_eq` under the sharp dimension hypothesis `d ≤ min n m`
  (with `0 < n`, `0 < m`).
- **Full-query exact tester (`main.tex:631`)**: `fullQueryExactTester` via `Cslib.Code.nonadaptive`.
- **Repaired exact-rank testers (`main.tex:631-637`)**: `adaptiveExactTester` and
  `nonAdaptiveExactTester`, with explicit 0-query non-adaptive guard for `min n m < d`.
- **Headline Theorems `\ref{TH1}` and `\ref{TH2}` (`main.tex:127-133`)**:
  `theorem_TH1_atMost`, `theorem_TH1_exact`, `theorem_TH2_atMost`, `theorem_TH2_exact`, plus a
  concrete non-degenerate `4 × 4` joint witness `joint_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2301_04406

open Cslib
open scoped Matrix

/-! ### Lemma `\ref{ChRC}`: Changing one row or column changes `\br_s` by at most `1` -/

/-- **Lemma `\ref{ChRC}` (`main.tex:613-618`), row upper bound**: if `M` and `M'` are
`(0, 1)`-matrices agreeing outside row `k`, then `sBinaryRank M' s ≤ sBinaryRank M s + 1`. -/
theorem sBinaryRank_le_add_one_of_diff_one_row {m n : Type*} [Finite m]
    {M M' : Matrix m n ℕ} {s : ℕ} (hs : 1 ≤ s) (k : m)
    (hdiff : ∀ i j, i ≠ k → M i j = M' i j) :
    sBinaryRank M' s ≤ sBinaryRank M s + 1 := by
  set d := sBinaryRank M s
  obtain ⟨A, B, hC⟩ := hasSBinaryRankLe_iff.mp (hasSBinaryRankLe_sBinaryRank M hs)
  obtain ⟨hmono, hcov⟩ := isSBinaryCover_iff.mp hC
  let A' : Fin (d + 1) → Set m := fun l ↦
    if hl : l.1 < d then A ⟨l.1, hl⟩ \ {k} else {k}
  let B' : Fin (d + 1) → Set n := fun l ↦
    if hl : l.1 < d then B ⟨l.1, hl⟩ else {j | M' k j = 1}
  refine sBinaryRank_le_of_hasSBinaryRankLe (hasSBinaryRankLe_iff.mpr
    ⟨A', B', isSBinaryCover_iff.mpr ⟨?_, ?_⟩⟩)
  · intro l i j hi hj
    dsimp only [A', B'] at hi hj
    split_ifs at hi hj with hl
    · have hik : i ≠ k := fun h ↦ hi.2 (Set.mem_singleton_iff.mpr h)
      rw [← hdiff i j hik]
      exact hmono ⟨l.1, hl⟩ i j hi.1 hj
    · rcases Set.mem_singleton_iff.mp hi with rfl
      exact hj
  · intro i j hij
    by_cases hik : i = k
    · have hset : ({l : Fin (d + 1) | i ∈ A' l ∧ j ∈ B' l} : Set (Fin (d + 1))) =
          {Fin.last d} := by
        ext l
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, A', B', hik]
        split_ifs with hl
        · constructor
          · rintro ⟨⟨_, hnk⟩, _⟩; exact False.elim (hnk (Set.mem_singleton k))
          · rintro rfl; simp at hl
        · constructor
          · intro _; exact Fin.ext (by simp [Fin.last]; omega)
          · intro _; exact ⟨Set.mem_singleton k, hik ▸ hij⟩
      rw [hset, Set.ncard_singleton]
      exact ⟨le_rfl, hs⟩
    · have hMij : M i j = 1 := (hdiff i j hik).trans hij
      have himg : Fin.castSucc '' ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)) =
          {l : Fin (d + 1) | i ∈ A' l ∧ j ∈ B' l} := by
        ext l
        constructor
        · rintro ⟨l₀, ⟨hi₀, hj₀⟩, rfl⟩
          simp only [Set.mem_ofPred_eq, A', B', Fin.val_castSucc, l₀.isLt, dite_true,
            Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨⟨hi₀, hik⟩, hj₀⟩
        · intro hl
          simp only [Set.mem_ofPred_eq, A', B'] at hl
          split_ifs at hl with hlt
          · exact ⟨⟨l.1, hlt⟩, ⟨hl.1.1, hl.2⟩, Fin.ext rfl⟩
          · exact False.elim (hik (Set.mem_singleton_iff.mp hl.1))
      rw [← himg, Set.ncard_image_of_injective _ (Fin.castSucc_injective d)]
      exact hcov i j hMij

/-- **Lemma `\ref{ChRC}` (`main.tex:613-618`), row version**: changing one row changes
`sBinaryRank` by at most `1`. -/
theorem abs_sub_sBinaryRank_le_one_of_diff_one_row {m n : Type*} [Finite m]
    {M M' : Matrix m n ℕ} {s : ℕ} (hs : 1 ≤ s) (k : m)
    (hdiff : ∀ i j, i ≠ k → M i j = M' i j) :
    |(sBinaryRank M s : ℤ) - (sBinaryRank M' s : ℤ)| ≤ 1 := by
  have h1 := sBinaryRank_le_add_one_of_diff_one_row hs k hdiff
  have h2 := sBinaryRank_le_add_one_of_diff_one_row hs k (fun i j hi ↦ (hdiff i j hi).symm)
  rw [abs_le]
  omega

/-- **Lemma `\ref{ChRC}` (`main.tex:613-618`), column version**: changing one column changes
`sBinaryRank` by at most `1`. -/
theorem abs_sub_sBinaryRank_le_one_of_diff_one_col {m n : Type*} [Finite n]
    {M M' : Matrix m n ℕ} {s : ℕ} (hs : 1 ≤ s) (k : n)
    (hdiff : ∀ i j, j ≠ k → M i j = M' i j) :
    |(sBinaryRank M s : ℤ) - (sBinaryRank M' s : ℤ)| ≤ 1 := by
  rw [← sBinaryRank_transpose M s, ← sBinaryRank_transpose M' s]
  exact abs_sub_sBinaryRank_le_one_of_diff_one_row hs k (fun j i hj ↦ hdiff i j hj)

/-- Corollary of Lemma `\ref{ChRC}`: changing a single matrix entry changes `sBinaryRank` by at
most `1`. -/
theorem abs_sub_sBinaryRank_le_one_of_diff_one_entry {m n : Type*} [Finite m]
    {M M' : Matrix m n ℕ} {s : ℕ} (hs : 1 ≤ s) (p : m × n)
    (hdiff : ∀ i j, (i, j) ≠ p → M i j = M' i j) :
    |(sBinaryRank M s : ℤ) - (sBinaryRank M' s : ℤ)| ≤ 1 :=
  abs_sub_sBinaryRank_le_one_of_diff_one_row hs p.1 fun i j hi ↦
    hdiff i j fun h ↦ hi (congrArg Prod.fst h)

/-- Lipschitz corollary of Lemma `\ref{ChRC}`: for any two finite matrices `M, M'`,
`|(sBinaryRank M s : ℤ) - (sBinaryRank M' s : ℤ)| ≤ matrixDist M M'`. -/
theorem abs_sub_sBinaryRank_le_matrixDist {n m s : ℕ} (hs : 1 ≤ s)
    (M M' : Matrix (Fin n) (Fin m) ℕ) :
    |(sBinaryRank M s : ℤ) - (sBinaryRank M' s : ℤ)| ≤ (matrixDist M M' : ℤ) := by
  classical
  have haux : ∀ (S : Finset (Fin n × Fin m)) (A B : Matrix (Fin n) (Fin m) ℕ),
      (∀ i j, (i, j) ∉ S → A i j = B i j) →
      |(sBinaryRank A s : ℤ) - (sBinaryRank B s : ℤ)| ≤ (S.card : ℤ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro A B hAB
        have heq : A = B := by ext i j; exact hAB i j (by simp)
        subst heq; simp
    | @insert p S hp ih =>
        intro A B hAB
        let C : Matrix (Fin n) (Fin m) ℕ :=
          Matrix.of fun i j ↦ if (i, j) = p then B i j else A i j
        have hAC : |(sBinaryRank A s : ℤ) - (sBinaryRank C s : ℤ)| ≤ 1 :=
          abs_sub_sBinaryRank_le_one_of_diff_one_entry hs p fun i j hij ↦ by
            simp [C, hij]
        have hCB : |(sBinaryRank C s : ℤ) - (sBinaryRank B s : ℤ)| ≤ (S.card : ℤ) :=
          ih C B fun i j hij ↦ by
            by_cases hpeq : (i, j) = p
            · simp [C, hpeq]
            · simp only [C, Matrix.of_apply, hpeq, ite_false]
              exact hAB i j (by simp [Finset.mem_insert, hpeq, hij])
        have htri : |(sBinaryRank A s : ℤ) - (sBinaryRank B s : ℤ)| ≤
            |(sBinaryRank A s : ℤ) - (sBinaryRank C s : ℤ)| +
              |(sBinaryRank C s : ℤ) - (sBinaryRank B s : ℤ)| :=
          abs_sub_le _ _ _
        rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
        linarith
  let S : Finset (Fin n × Fin m) := Finset.univ.filter fun p ↦ M p.1 p.2 ≠ M' p.1 p.2
  have hcard : S.card = matrixDist M M' := by
    rw [matrixDist_eq_ncard, Set.ncard_eq_toFinset_card']
    congr 1
    ext p
    simp [S]
  rw [← hcard]
  exact haux S M M' fun i j hij ↦ by
    by_contra hne
    exact hij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)

/-! ### Counterexample to unguarded Lemma `\ref{EEE}` and unguarded exact-rank reduction -/

/-- **Counterexample to the unguarded statement of Lemma `\ref{EEE}` and exact-rank reduction
(`main.tex:620-637`)**: without the dimension condition `d ≤ min n m`, take `n = 1`, `m = 100`,
`d = 2`, `s = 1`, `ε = 1 / 2`, and `M = 0 : Matrix (Fin 1) (Fin 100) ℕ`. Then:
1. `M` is a `(0, 1)`-matrix with `m * n = 100 ≥ 16 = 2 * d^2 / ε` (entering the large-matrix
   branch of `main.tex:632`),
2. `M` is `ε`-close to having `1`-binary rank `≤ 2`,
3. no `1 × 100` matrix has `1`-binary rank `= 2`,
4. hence `M` is NOT `(ε + d^2 / (n * m))`-close to `sBinaryRank · 1 = 2` (refuting unguarded
   Lemma `\ref{EEE}`), and `M` is `ε`-far from `sBinaryRank · 1 = 2`,
5. yet running `Adaptive-Test-Rank` or `Non-Adaptive-Test-Rank` at parameter `ε / 2 = 1 / 4`
   accepts `M` with probability `1 > 1 / 3` (refuting the unguarded exact-rank reduction). -/
theorem lemma_EEE_counterexample_of_gt_min :
    let M : Matrix (Fin 1) (Fin 100) ℕ := 0
    IsZeroOne M ∧
      2 * (2 : ℝ) ^ 2 / (1 / 2 : ℝ) ≤ ((1 * 100 : ℕ) : ℝ) ∧
      IsClose M (fun H ↦ sBinaryRank H 1 ≤ 2) (1 / 2) ∧
      (∀ H : Matrix (Fin 1) (Fin 100) ℕ, sBinaryRank H 1 ≠ 2) ∧
      ¬ IsClose M (fun H ↦ sBinaryRank H 1 = 2)
        ((1 / 2 : ℝ) + (2 : ℝ) ^ 2 / ((1 * 100 : ℕ) : ℝ)) ∧
      IsFar M (fun H ↦ sBinaryRank H 1 = 2) (1 / 2) ∧
      acceptProb (adaptiveAtMostTester 1 100 2 1 (1 / 4)) M = 1 ∧
      acceptProb (nonAdaptiveAtMostTester 1 100 2 1 (1 / 4)) M = 1 := by
  dsimp only
  have hno2 : ∀ H : Matrix (Fin 1) (Fin 100) ℕ, sBinaryRank H 1 ≠ 2 := by
    intro H h2
    have hle : sBinaryRank H 1 ≤ 1 := by simpa using sBinaryRank_le_card_left H (s := 1) le_rfl
    omega
  refine ⟨isZeroOne_zero, by norm_num, ?_, hno2, ?_, ?_, ?_, ?_⟩
  · exact (isClose_iff _ _ _).mpr ⟨0, isZeroOne_zero, by simp, by simp⟩
  · intro hcl
    obtain ⟨H, _, h2, _⟩ := (isClose_iff _ _ _).mp hcl
    exact hno2 H h2
  · exact (isFar_iff _ _ _).mpr fun H _ h2 ↦ False.elim (hno2 H h2)
  · exact (isOneSidedMatrixTester_adaptiveAtMostTester 1 100 2 1 le_rfl (by norm_num)).accept
      0 isZeroOne_zero (by simp)
  · exact (isOneSidedMatrixTester_nonAdaptiveAtMostTester 1 100 2 1 le_rfl (by norm_num)).accept
      0 isZeroOne_zero (by simp)

/-! ### Repaired Lemma `\ref{EEE}` (under `d ≤ min n m`, `0 < n`, `0 < m`) -/

/-- Discrete intermediate value theorem on `ℕ`: a sequence that increases by at most `1` per step
and starts `≤ b` and ends `≥ b` must hit `b`. -/
private theorem nat_discrete_ivt (f : ℕ → ℕ) {a b : ℕ} (h0 : f 0 ≤ b) (ha : b ≤ f a)
    (hstep : ∀ k < a, f (k + 1) ≤ f k + 1) : ∃ k ≤ a, f k = b := by
  induction a with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 ha⟩
  | succ a ih =>
      by_cases hle : b ≤ f a
      · obtain ⟨k, hk, hfk⟩ := ih hle (fun k hk' ↦ hstep k (Nat.lt_succ_of_lt hk'))
        exact ⟨k, Nat.le_succ_of_le hk, hfk⟩
      · have hlt : f a < b := Nat.lt_of_not_ge hle
        have h1 : f (a + 1) ≤ f a + 1 := hstep a (Nat.lt_succ_self a)
        exact ⟨a + 1, le_rfl, by omega⟩

/-- **Repaired Lemma `\ref{EEE}` (`main.tex:620-628`), matrix perturbation step**: if `1 ≤ s`,
`d ≤ min n m`, and `H` is an `n × m` `(0, 1)`-matrix with `sBinaryRank H s ≤ d`, then there exists
an `n × m` `(0, 1)`-matrix `G` with `sBinaryRank G s = d` and `matrixDist H G ≤ d ^ 2`. -/
theorem exists_sBinaryRank_eq_and_matrixDist_le {n m d s : ℕ} (hs : 1 ≤ s) (hd : d ≤ min n m)
    {H : Matrix (Fin n) (Fin m) ℕ} (hH : IsZeroOne H) (hrank : sBinaryRank H s ≤ d) :
    ∃ G : Matrix (Fin n) (Fin m) ℕ,
      IsZeroOne G ∧ sBinaryRank G s = d ∧ matrixDist H G ≤ d ^ 2 := by
  have hdn : d ≤ n := le_trans hd (min_le_left n m)
  have hdm : d ≤ m := le_trans hd (min_le_right n m)
  let G : ℕ → Matrix (Fin n) (Fin m) ℕ := fun k ↦
    Matrix.of fun i j ↦ if i.1 < d ∧ j.1 < k then (if i.1 = j.1 then 1 else 0) else H i j
  have hG01 : ∀ k, IsZeroOne (G k) := fun k ↦
    isZeroOne_iff.mpr fun i j ↦ by
      simp only [G, Matrix.of_apply]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact hH.apply i j
  have hG0 : G 0 = H := by
    ext i j
    simp [G]
  have hGd_ge : d ≤ sBinaryRank (G d) s := by
    let f : Fin d → Fin n := Fin.castLE hdn
    let g : Fin d → Fin m := Fin.castLE hdm
    have hsub : (G d).submatrix f g = (1 : Matrix (Fin d) (Fin d) ℕ) := by
      ext i j
      simp only [Matrix.submatrix_apply, G, Matrix.of_apply, f, g, Fin.val_castLE,
        i.isLt, j.isLt, and_self, ite_true]
      by_cases hij : i = j
      · subst hij; simp
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
    have h1 : sBinaryRank ((G d).submatrix f g) s = d := by
      rw [hsub, sBinaryRank_one hs, Fintype.card_fin]
    calc d = sBinaryRank ((G d).submatrix f g) s := h1.symm
      _ ≤ sBinaryRank (G d) s := sBinaryRank_submatrix_le (G d) hs f g
  have hstep : ∀ k < d, sBinaryRank (G (k + 1)) s ≤ sBinaryRank (G k) s + 1 := by
    intro k hk
    have hkm : k < m := lt_of_lt_of_le hk hdm
    have hdiff := abs_sub_sBinaryRank_le_one_of_diff_one_col hs (M := G k) (M' := G (k + 1))
      ⟨k, hkm⟩ fun i j hj ↦ by
        have hjk : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
        have hlt_iff : j.1 < k + 1 ↔ j.1 < k := by omega
        simp only [G, Matrix.of_apply, hlt_iff]
    rw [abs_le] at hdiff
    omega
  obtain ⟨k, hkd, hk_eq⟩ := nat_discrete_ivt (fun k ↦ sBinaryRank (G k) s)
    (by rwa [hG0]) hGd_ge hstep
  refine ⟨G k, hG01 k, hk_eq, ?_⟩
  rw [matrixDist_eq_ncard]
  let box : Set (Fin n × Fin m) := {p | p.1.1 < d ∧ p.2.1 < d}
  have hsub : {p : Fin n × Fin m | H p.1 p.2 ≠ G k p.1 p.2} ⊆ box := by
    intro p hp
    simp only [Set.mem_ofPred_eq, G, Matrix.of_apply] at hp
    by_contra hnot
    have hcond : ¬ (p.1.1 < d ∧ p.2.1 < k) := fun ⟨h1, h2⟩ ↦ hnot ⟨h1, lt_of_lt_of_le h2 hkd⟩
    simp only [hcond, ite_false] at hp
    exact hp rfl
  have hbox_card : box.ncard = d ^ 2 := by
    let emb : Fin d × Fin d → Fin n × Fin m := fun q ↦ (Fin.castLE hdn q.1, Fin.castLE hdm q.2)
    have hinj : Function.Injective emb := fun q₁ q₂ h ↦ by
      have h1 := Prod.mk.inj h
      exact Prod.ext (Fin.castLE_injective hdn h1.1) (Fin.castLE_injective hdm h1.2)
    have himg : emb '' Set.univ = box := by
      ext p
      constructor
      · rintro ⟨q, _, rfl⟩
        exact ⟨q.1.isLt, q.2.isLt⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(⟨p.1.1, h1⟩, ⟨p.2.1, h2⟩), Set.mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
    rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, sq]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hbox_card.le

/-- **Repaired Lemma `\ref{EEE}` (`main.tex:620-628`)**: if `1 ≤ s`, `0 < n`, `0 < m`,
`d ≤ min n m`, and `M` is `ε`-close to `sBinaryRank · s ≤ d`, then `M` is
`(ε + d^2 / (n * m))`-close to `sBinaryRank · s = d`. -/
theorem isClose_sBinaryRank_eq_of_isClose_le {n m d s : ℕ} (hs : 1 ≤ s)
    (hn : 0 < n) (hm : 0 < m) (hd : d ≤ min n m) {ε : ℝ} {M : Matrix (Fin n) (Fin m) ℕ}
    (hclose : IsClose M (fun H ↦ sBinaryRank H s ≤ d) ε) :
    IsClose M (fun H ↦ sBinaryRank H s = d) (ε + (d : ℝ) ^ 2 / ((n * m : ℕ) : ℝ)) := by
  obtain ⟨H, hH, hHrank, hdistMH⟩ := (isClose_iff _ _ _).mp hclose
  obtain ⟨G, hG, hGrank, hdistHG⟩ := exists_sBinaryRank_eq_and_matrixDist_le hs hd hH hHrank
  refine (isClose_iff _ _ _).mpr ⟨G, hG, hGrank, ?_⟩
  have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  have htri : (matrixDist M G : ℝ) ≤ (matrixDist M H : ℝ) + (matrixDist H G : ℝ) := by
    exact_mod_cast matrixDist_triangle M H G
  have hHG_r : (matrixDist H G : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hdistHG
  calc (matrixDist M G : ℝ)
      ≤ (matrixDist M H : ℝ) + (matrixDist H G : ℝ) := htri
    _ ≤ ε * ((n * m : ℕ) : ℝ) + (d : ℝ) ^ 2 := add_le_add hdistMH hHG_r
    _ = (ε + (d : ℝ) ^ 2 / ((n * m : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ) := by
        field_simp [hnm_pos.ne']

/-- Contrapositive of repaired Lemma `\ref{EEE}` (`main.tex:636`): if `1 ≤ s`, `0 < n`, `0 < m`,
`d ≤ min n m`, and `M` is `ε`-far from `sBinaryRank · s = d`, then `M` is
`(ε - d^2 / (n * m))`-far from `sBinaryRank · s ≤ d`. -/
theorem isFar_sBinaryRank_le_of_isFar_eq {n m d s : ℕ} (hs : 1 ≤ s)
    (hn : 0 < n) (hm : 0 < m) (hd : d ≤ min n m) {ε : ℝ} {M : Matrix (Fin n) (Fin m) ℕ}
    (hfar : IsFar M (fun H ↦ sBinaryRank H s = d) ε) :
    IsFar M (fun H ↦ sBinaryRank H s ≤ d) (ε - (d : ℝ) ^ 2 / ((n * m : ℕ) : ℝ)) := by
  rw [isFar_iff_not_isClose] at hfar ⊢
  intro hclose
  have h := isClose_sBinaryRank_eq_of_isClose_le hs hn hm hd hclose
  have heq : ε - (d : ℝ) ^ 2 / ((n * m : ℕ) : ℝ) + (d : ℝ) ^ 2 / ((n * m : ℕ) : ℝ) = ε := by ring
  rw [heq] at h
  exact hfar h

/-! ### Full-query exact tester and repaired exact-rank testers (`main.tex:631-637`) -/

/-- Deterministic `n * m`-query non-adaptive tester (`main.tex:631`) that reads every entry of `M`
and accepts iff `sBinaryRank M s = d`. -/
noncomputable def fullQueryExactTester (n m d s : ℕ) : MatrixTester n m :=
  Code.nonadaptive
    (pure ())
    (fun _ idx ↦ finProdFinEquiv.symm idx)
    (fun _ answers ↦
      let M : Matrix (Fin n) (Fin m) ℕ :=
        Matrix.of fun i j ↦ if answers (finProdFinEquiv (i, j)) then 1 else 0
      decide (sBinaryRank M s = d))

/-- `fullQueryExactTester` is non-adaptive with exact query count `n * m`. -/
theorem isNonAdaptive_fullQueryExactTester (n m d s : ℕ) :
    IsNonAdaptiveMatrixTester (fullQueryExactTester n m d s) (n * m) :=
  isNonAdaptiveMatrixTester_iff.mpr ⟨Unit, _, _, _, rfl⟩

/-- On any `(0, 1)`-matrix `M`, `fullQueryExactTester` accepts with probability `1` if
`sBinaryRank M s = d` and `0` otherwise. -/
theorem acceptProb_fullQueryExactTester {n m d s : ℕ} {M : Matrix (Fin n) (Fin m) ℕ}
    (hM : IsZeroOne M) :
    acceptProb (fullQueryExactTester n m d s) M = if sBinaryRank M s = d then 1 else 0 := by
  have hrec : Matrix.of (fun (i : Fin n) (j : Fin m) ↦
      if decide (M (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = 1) then 1 else 0) = M := by
    ext i j
    simp only [Matrix.of_apply, Equiv.symm_apply_apply]
    rcases hM.apply i j with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [acceptProb_eq, fullQueryExactTester, evalWith_nonadaptive]
  simp only [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def, hrec]
  by_cases h : sBinaryRank M s = d <;> simp [h]

/-- `n * m ≤ adaptiveAtMostQueryBound d s (ε / 2)` whenever `1 ≤ s`, `0 < ε`, and
`(n * m : ℝ) < 2 * d^2 / ε`. -/
private theorem mul_le_adaptiveAtMostQueryBound {n m d s : ℕ} {ε : ℝ}
    (hs : 1 ≤ s) (hε : 0 < ε) (hsmall : ((n * m : ℕ) : ℝ) < 2 * (d : ℝ) ^ 2 / ε) :
    n * m ≤ adaptiveAtMostQueryBound d s (ε / 2) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div] at hsmall
    linarith [Nat.cast_nonneg (α := ℝ) (n * m)]
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  rw [adaptiveAtMostQueryBound_of_ne_zero hd0]
  have hB : 2 * (d + 1) ≤ binomLe d s * 2 ^ d := by
    have h1 : d + 1 ≤ binomLe d s := add_one_le_binomLe d hs
    have h2 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    calc 2 * (d + 1) = (d + 1) * 2 := by ring
      _ ≤ binomLe d s * 2 ^ d := Nat.mul_le_mul h1 h2
  have hB_r : (2 * ((d : ℝ) + 1)) ≤ ((binomLe d s * 2 ^ d : ℕ) : ℝ) := by exact_mod_cast hB
  have hceil : 18 * (d : ℝ) / ε ≤ (Nat.ceil (9 * (d : ℝ) / (ε / 2)) : ℝ) := by
    have heq : 9 * (d : ℝ) / (ε / 2) = 18 * (d : ℝ) / ε := by field_simp [hε.ne']; ring
    rw [← heq]
    exact Nat.le_ceil _
  have hnm_le_r : ((n * m : ℕ) : ℝ) ≤
      ((3 * (binomLe d s * 2 ^ d) * Nat.ceil (9 * (d : ℝ) / (ε / 2)) + 1 : ℕ) : ℝ) := by
    have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlow : 2 * (d : ℝ) ^ 2 / ε ≤ 3 * (2 * ((d : ℝ) + 1)) * (18 * (d : ℝ) / ε) := by
      have hnum : 2 * (d : ℝ) ^ 2 ≤ 108 * (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum hε.le
      linarith [show 3 * (2 * ((d : ℝ) + 1)) * (18 * (d : ℝ) / ε) =
        108 * (d : ℝ) * ((d : ℝ) + 1) / ε by ring]
    have hmid : 3 * (2 * ((d : ℝ) + 1)) * (18 * (d : ℝ) / ε) ≤
        3 * ((binomLe d s * 2 ^ d : ℕ) : ℝ) * (Nat.ceil (9 * (d : ℝ) / (ε / 2)) : ℝ) := by
      have h1 : 3 * (2 * ((d : ℝ) + 1)) ≤ 3 * ((binomLe d s * 2 ^ d : ℕ) : ℝ) := by linarith
      exact mul_le_mul h1 hceil (by positivity) (by positivity)
    push_cast at hsmall hmid ⊢
    linarith
  exact_mod_cast hnm_le_r

/-- `T ≤ hyperbolicQueryCount T` for every `T : ℕ`. -/
private theorem le_hyperbolicQueryCount (T : ℕ) : T ≤ hyperbolicQueryCount T := by
  cases T with
  | zero => exact Nat.zero_le _
  | succ T' =>
      rw [hyperbolicQueryCount_eq_sum_div]
      have hmem : 1 ∈ Finset.Icc 1 (T' + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos T'⟩
      calc T' + 1 = (T' + 1) / 1 := (Nat.div_one _).symm
        _ ≤ ∑ i ∈ Finset.Icc 1 (T' + 1), (T' + 1) / i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem

/-- `n * m ≤ nonAdaptiveAtMostQueryBound d s (ε / 2)` whenever `1 ≤ s`, `0 < ε`, and
`(n * m : ℝ) < 2 * d^2 / ε`. -/
private theorem mul_le_nonAdaptiveAtMostQueryBound {n m d s : ℕ} {ε : ℝ}
    (hs : 1 ≤ s) (hε : 0 < ε) (hsmall : ((n * m : ℕ) : ℝ) < 2 * (d : ℝ) ^ 2 / ε) :
    n * m ≤ nonAdaptiveAtMostQueryBound d s (ε / 2) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div] at hsmall
    linarith [Nat.cast_nonneg (α := ℝ) (n * m)]
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  rw [nonAdaptiveAtMostQueryBound_of_ne_zero hd0]
  refine le_trans ?_ (le_hyperbolicQueryCount _)
  set t := nonAdaptiveTrialCount d (ε / 2)
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by
    have : 2 ≤ t := by dsimp only [t]; rw [nonAdaptiveTrialCount_eq]; exact le_max_left 2 _
    exact_mod_cast this
  have ht_ge : 18 * (d : ℝ) / ε ≤ (t : ℝ) := by
    have heq : 9 * (d : ℝ) / (ε / 2) = 18 * (d : ℝ) / ε := by field_simp [hε.ne']; ring
    rw [← heq]
    have hle : Nat.ceil (9 * (d : ℝ) / (ε / 2)) ≤ t := by
      dsimp only [t]; rw [nonAdaptiveTrialCount_eq]; exact le_max_right 2 _
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
  have hB : 2 * (d + 1) ≤ binomLe d s * 2 ^ d := by
    have h1 : d + 1 ≤ binomLe d s := add_one_le_binomLe d hs
    have h2 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    calc 2 * (d + 1) = (d + 1) * 2 := by ring
      _ ≤ binomLe d s * 2 ^ d := Nat.mul_le_mul h1 h2
  have hB_r : (2 * ((d : ℝ) + 1)) ≤ ((binomLe d s * 2 ^ d : ℕ) : ℝ) := by exact_mod_cast hB
  have hnm_le_r : ((n * m : ℕ) : ℝ) ≤ (nonAdaptiveTableSize d s t : ℝ) := by
    rw [nonAdaptiveTableSize_eq]
    have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have htsq : 2 * (18 * (d : ℝ) / ε) ≤ (t : ℝ) ^ 2 := by
      calc 2 * (18 * (d : ℝ) / ε) ≤ (t : ℝ) * (t : ℝ) :=
            mul_le_mul ht2 ht_ge (by positivity) (by positivity)
        _ = (t : ℝ) ^ 2 := (sq _).symm
    have hlow : 2 * (d : ℝ) ^ 2 / ε ≤ 4 * (2 * ((d : ℝ) + 1)) * (2 * (18 * (d : ℝ) / ε)) := by
      have hnum : 2 * (d : ℝ) ^ 2 ≤ 288 * (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum hε.le
      linarith [show 4 * (2 * ((d : ℝ) + 1)) * (2 * (18 * (d : ℝ) / ε)) =
        288 * (d : ℝ) * ((d : ℝ) + 1) / ε by ring]
    have hmid : 4 * (2 * ((d : ℝ) + 1)) * (2 * (18 * (d : ℝ) / ε)) ≤
        4 * ((binomLe d s * 2 ^ d : ℕ) : ℝ) * (t : ℝ) ^ 2 := by
      have h1 : 4 * (2 * ((d : ℝ) + 1)) ≤ 4 * ((binomLe d s * 2 ^ d : ℕ) : ℝ) := by linarith
      exact mul_le_mul h1 htsq (by positivity) (by positivity)
    push_cast at hsmall hmid ⊢
    linarith
  exact_mod_cast hnm_le_r

/-- Repaired adaptive one-sided tester for exact `s`-binary rank `sBinaryRank M s = d`
(`main.tex:631-637`): rejects immediately with `0` queries if `min n m < d`, queries the whole
matrix if `n * m < 2 * d^2 / ε`, and otherwise runs `adaptiveAtMostTester` at proximity `ε / 2`. -/
noncomputable def adaptiveExactTester (n m d s : ℕ) (ε : ℝ) : MatrixTester n m :=
  if min n m < d then
    constNonAdaptiveTester n m false
  else if ((n * m : ℕ) : ℝ) < 2 * (d : ℝ) ^ 2 / ε then
    fullQueryExactTester n m d s
  else
    adaptiveAtMostTester n m d s (ε / 2)

/-- Repaired non-adaptive one-sided tester for exact `s`-binary rank `sBinaryRank M s = d`
(`main.tex:631-637`): rejects immediately with `0` queries if `min n m < d`, queries the whole
matrix non-adaptively if `n * m < 2 * d^2 / ε`, and otherwise runs `nonAdaptiveAtMostTester` at
proximity `ε / 2`. -/
noncomputable def nonAdaptiveExactTester (n m d s : ℕ) (ε : ℝ) : MatrixTester n m :=
  if min n m < d then
    constNonAdaptiveTester n m false
  else if ((n * m : ℕ) : ℝ) < 2 * (d : ℝ) ^ 2 / ε then
    fullQueryExactTester n m d s
  else
    nonAdaptiveAtMostTester n m d s (ε / 2)

/-- `nonAdaptiveExactTester` is genuinely non-adaptive with query complexity at most
`nonAdaptiveAtMostQueryBound d s (ε / 2)`. -/
theorem isNonAdaptive_nonAdaptiveExactTester (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ≤ nonAdaptiveAtMostQueryBound d s (ε / 2),
      IsNonAdaptiveMatrixTester (nonAdaptiveExactTester n m d s ε) q := by
  unfold nonAdaptiveExactTester
  split_ifs with hlt hsmall
  · exact ⟨0, Nat.zero_le _, isNonAdaptive_constNonAdaptiveTester n m false⟩
  · exact ⟨n * m, mul_le_nonAdaptiveAtMostQueryBound hs hε hsmall,
      isNonAdaptive_fullQueryExactTester n m d s⟩
  · exact isNonAdaptive_nonAdaptiveAtMostTester n m d s (ε / 2)

/-- Correctness of the repaired adaptive exact-rank tester (`main.tex:631-637`). -/
theorem isOneSidedMatrixTester_adaptiveExactTester (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ}
    (hε : 0 < ε) :
    IsOneSidedMatrixTester (adaptiveExactTester n m d s ε) (fun M ↦ sBinaryRank M s = d) ε
      (adaptiveAtMostQueryBound d s (ε / 2)) := by
  unfold adaptiveExactTester
  split_ifs with hlt hsmall
  · refine
      { queryBounded := (isNonAdaptive_constNonAdaptiveTester n m false).isQueryBounded.mono
          (Nat.zero_le _)
        accept := fun M _ hrank ↦ by
          exfalso
          have h1 : sBinaryRank M s ≤ n := by simpa using sBinaryRank_le_card_left M hs
          have h2 : sBinaryRank M s ≤ m := by simpa using sBinaryRank_le_card_right M hs
          omega
        reject := fun M _ _ ↦ by
          rw [acceptProb_constNonAdaptiveTester]; norm_num }
  · refine
      { queryBounded := (isNonAdaptive_fullQueryExactTester n m d s).isQueryBounded.mono
          (mul_le_adaptiveAtMostQueryBound hs hε hsmall)
        accept := fun M hM hrank ↦ by
          simp [acceptProb_fullQueryExactTester hM, hrank]
        reject := fun M hM hfar ↦ by
          have hne : sBinaryRank M s ≠ d := fun hrank ↦ by
            have h0 := (isFar_iff _ _ _).mp hfar M hM hrank
            rw [matrixDist_self, Nat.cast_zero] at h0
            have hnn : 0 ≤ ε * ((n * m : ℕ) : ℝ) := by positivity
            linarith
          rw [acceptProb_fullQueryExactTester hM]
          simp only [hne, ite_false]
          norm_num }
  · have hd_le : d ≤ min n m := Nat.le_of_not_lt hlt
    have hlarge : 2 * (d : ℝ) ^ 2 / ε ≤ ((n * m : ℕ) : ℝ) := le_of_not_gt hsmall
    have hbase := isOneSidedMatrixTester_adaptiveAtMostTester n m d s hs (half_pos hε)
    refine
      { queryBounded := hbase.queryBounded
        accept := fun M hM hrank ↦ hbase.accept M hM (le_of_eq hrank)
        reject := fun M hM hfar ↦ by
          by_cases hd0 : d = 0
          · subst hd0
            have hfar0 : IsFar M (fun H ↦ sBinaryRank H s ≤ 0) (ε / 2) := by
              have hsame : (fun H : Matrix (Fin n) (Fin m) ℕ ↦ sBinaryRank H s ≤ 0) =
                  (fun H ↦ sBinaryRank H s = 0) := by
                funext H; exact propext Nat.le_zero
              rw [hsame]
              exact hfar.mono (by linarith)
            exact hbase.reject M hM hfar0
          · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
            have hn : 0 < n := lt_of_lt_of_le hd1 (le_trans hd_le (min_le_left n m))
            have hm : 0 < m := lt_of_lt_of_le hd1 (le_trans hd_le (min_le_right n m))
            have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
            have hη : (d : ℝ) ^ 2 / ((n * m : ℕ) : ℝ) ≤ ε / 2 := by
              rw [div_le_iff₀ hnm_pos]
              have hmul := (div_le_iff₀ hε).mp hlarge
              linarith
            have hfar' : IsFar M (fun H ↦ sBinaryRank H s ≤ d) (ε / 2) :=
              (isFar_sBinaryRank_le_of_isFar_eq hs hn hm hd_le hfar).mono (by linarith)
            exact hbase.reject M hM hfar' }

/-- Correctness of the repaired non-adaptive exact-rank tester (`main.tex:631-637`). -/
theorem isOneSidedMatrixTester_nonAdaptiveExactTester (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ}
    (hε : 0 < ε) :
    IsOneSidedMatrixTester (nonAdaptiveExactTester n m d s ε) (fun M ↦ sBinaryRank M s = d) ε
      (nonAdaptiveAtMostQueryBound d s (ε / 2)) := by
  unfold nonAdaptiveExactTester
  split_ifs with hlt hsmall
  · refine
      { queryBounded := (isNonAdaptive_constNonAdaptiveTester n m false).isQueryBounded.mono
          (Nat.zero_le _)
        accept := fun M _ hrank ↦ by
          exfalso
          have h1 : sBinaryRank M s ≤ n := by simpa using sBinaryRank_le_card_left M hs
          have h2 : sBinaryRank M s ≤ m := by simpa using sBinaryRank_le_card_right M hs
          omega
        reject := fun M _ _ ↦ by
          rw [acceptProb_constNonAdaptiveTester]; norm_num }
  · refine
      { queryBounded := (isNonAdaptive_fullQueryExactTester n m d s).isQueryBounded.mono
          (mul_le_nonAdaptiveAtMostQueryBound hs hε hsmall)
        accept := fun M hM hrank ↦ by
          simp [acceptProb_fullQueryExactTester hM, hrank]
        reject := fun M hM hfar ↦ by
          have hne : sBinaryRank M s ≠ d := fun hrank ↦ by
            have h0 := (isFar_iff _ _ _).mp hfar M hM hrank
            rw [matrixDist_self, Nat.cast_zero] at h0
            have hnn : 0 ≤ ε * ((n * m : ℕ) : ℝ) := by positivity
            linarith
          rw [acceptProb_fullQueryExactTester hM]
          simp only [hne, ite_false]
          norm_num }
  · have hd_le : d ≤ min n m := Nat.le_of_not_lt hlt
    have hlarge : 2 * (d : ℝ) ^ 2 / ε ≤ ((n * m : ℕ) : ℝ) := le_of_not_gt hsmall
    have hbase := isOneSidedMatrixTester_nonAdaptiveAtMostTester n m d s hs (half_pos hε)
    refine
      { queryBounded := hbase.queryBounded
        accept := fun M hM hrank ↦ hbase.accept M hM (le_of_eq hrank)
        reject := fun M hM hfar ↦ by
          by_cases hd0 : d = 0
          · subst hd0
            have hfar0 : IsFar M (fun H ↦ sBinaryRank H s ≤ 0) (ε / 2) := by
              have hsame : (fun H : Matrix (Fin n) (Fin m) ℕ ↦ sBinaryRank H s ≤ 0) =
                  (fun H ↦ sBinaryRank H s = 0) := by
                funext H; exact propext Nat.le_zero
              rw [hsame]
              exact hfar.mono (by linarith)
            exact hbase.reject M hM hfar0
          · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
            have hn : 0 < n := lt_of_lt_of_le hd1 (le_trans hd_le (min_le_left n m))
            have hm : 0 < m := lt_of_lt_of_le hd1 (le_trans hd_le (min_le_right n m))
            have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
            have hη : (d : ℝ) ^ 2 / ((n * m : ℕ) : ℝ) ≤ ε / 2 := by
              rw [div_le_iff₀ hnm_pos]
              have hmul := (div_le_iff₀ hε).mp hlarge
              linarith
            have hfar' : IsFar M (fun H ↦ sBinaryRank H s ≤ d) (ε / 2) :=
              (isFar_sBinaryRank_le_of_isFar_eq hs hn hm hd_le hfar).mono (by linarith)
            exact hbase.reject M hM hfar' }

/-! ### Headline Theorems `\ref{TH1}` and `\ref{TH2}` (`main.tex:127-133`) -/

/-- **Theorem `\ref{TH1}` (`main.tex:127-129`), `s`-binary rank at most `d`**: for all `n, m, d`,
`s ≥ 1`, and `ε > 0`, there exists an adaptive one-sided error tester for `\br_s(M) ≤ d` making
at most `adaptiveAtMostQueryBound d s ε` queries (at most `3 * \binom{d}{\le s} * 2^d * ⌈9 d / ε⌉
+ 1 = O(\binom{d}{\le s} * 2^d * d / ε)` for `d ≥ 1`, and `⌈2 / ε⌉` for `d = 0`). -/
theorem theorem_TH1_atMost (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : MatrixTester n m,
      IsOneSidedMatrixTester T (fun M ↦ sBinaryRank M s ≤ d) ε
        (adaptiveAtMostQueryBound d s ε) :=
  ⟨adaptiveAtMostTester n m d s ε, isOneSidedMatrixTester_adaptiveAtMostTester n m d s hs hε⟩

/-- **Theorem `\ref{TH1}` (`main.tex:127-129`), exact `s`-binary rank equal to `d`**: for all
`n, m, d`, `s ≥ 1`, and `ε > 0`, there exists an adaptive one-sided error tester for `\br_s(M) = d`
making at most `adaptiveAtMostQueryBound d s (ε / 2)` queries (`O(\binom{d}{\le s} * 2^d * d / ε)`
for `d ≥ 1`, and `⌈4 / ε⌉` for `d = 0`). -/
theorem theorem_TH1_exact (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : MatrixTester n m,
      IsOneSidedMatrixTester T (fun M ↦ sBinaryRank M s = d) ε
        (adaptiveAtMostQueryBound d s (ε / 2)) :=
  ⟨adaptiveExactTester n m d s ε, isOneSidedMatrixTester_adaptiveExactTester n m d s hs hε⟩

/-- **Theorem `\ref{TH2}` (`main.tex:131-133`), `s`-binary rank at most `d`**: for all `n, m, d`,
`s ≥ 1`, and `ε > 0`, there exists a non-adaptive one-sided error tester for `\br_s(M) ≤ d` making
`q ≤ nonAdaptiveAtMostQueryBound d s ε` queries, where for `d ≥ 1`,
`nonAdaptiveAtMostQueryBound d s ε ≤ T * (1 + log T)` with
`T = 4 * \binom{d}{\le s} * 2^d * (max 2 ⌈9 d / ε⌉)^2 = O(\binom{d}{\le s} * 2^d * d^2 / ε^2)`. -/
theorem theorem_TH2_atMost (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : MatrixTester n m) (q : ℕ),
      q ≤ nonAdaptiveAtMostQueryBound d s ε ∧
      IsNonAdaptiveMatrixTester T q ∧
      IsOneSidedMatrixTester T (fun M ↦ sBinaryRank M s ≤ d) ε
        (nonAdaptiveAtMostQueryBound d s ε) := by
  obtain ⟨q, hq, hna⟩ := isNonAdaptive_nonAdaptiveAtMostTester n m d s ε
  exact ⟨nonAdaptiveAtMostTester n m d s ε, q, hq, hna,
    isOneSidedMatrixTester_nonAdaptiveAtMostTester n m d s hs hε⟩

/-- **Theorem `\ref{TH2}` (`main.tex:131-133`), exact `s`-binary rank equal to `d`**: for all
`n, m, d`, `s ≥ 1`, and `ε > 0`, there exists a non-adaptive one-sided error tester for
`\br_s(M) = d` making `q ≤ nonAdaptiveAtMostQueryBound d s (ε / 2)` queries
(`O(T log T)` with `T = 4 * \binom{d}{\le s} * 2^d * (max 2 ⌈18 d / ε⌉)^2`). -/
theorem theorem_TH2_exact (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : MatrixTester n m) (q : ℕ),
      q ≤ nonAdaptiveAtMostQueryBound d s (ε / 2) ∧
      IsNonAdaptiveMatrixTester T q ∧
      IsOneSidedMatrixTester T (fun M ↦ sBinaryRank M s = d) ε
        (nonAdaptiveAtMostQueryBound d s (ε / 2)) := by
  obtain ⟨q, hq, hna⟩ := isNonAdaptive_nonAdaptiveExactTester n m d s hs hε
  exact ⟨nonAdaptiveExactTester n m d s ε, q, hq, hna,
    isOneSidedMatrixTester_nonAdaptiveExactTester n m d s hs hε⟩

/-! ### Non-degenerate joint non-vacuity witness -/

/-- Concrete non-degenerate `4 × 4` witness demonstrating that all four headline testers
(`theorem_TH1_atMost`, `theorem_TH1_exact`, `theorem_TH2_atMost`, `theorem_TH2_exact`) are jointly
non-vacuous at `n = 4, m = 4, d = 2, s = 1, ε = 1 / 16`: `M_yes` has exact `1`-binary rank `2`
(accepted with probability `1`), while `I_4` is `(1 / 16)`-far from both `≤ 2` and `= 2`
(accepted with probability `≤ 1 / 3`). -/
theorem joint_nonvacuity_witness :
    ∃ (M_yes M_far : Matrix (Fin 4) (Fin 4) ℕ),
      IsZeroOne M_yes ∧ IsZeroOne M_far ∧
      sBinaryRank M_yes 1 = 2 ∧
      IsFar M_far (fun H ↦ sBinaryRank H 1 ≤ 2) (1 / 16) ∧
      IsFar M_far (fun H ↦ sBinaryRank H 1 = 2) (1 / 16) ∧
      acceptProb (adaptiveAtMostTester 4 4 2 1 (1 / 16)) M_yes = 1 ∧
      acceptProb (adaptiveAtMostTester 4 4 2 1 (1 / 16)) M_far ≤ 1 / 3 ∧
      acceptProb (adaptiveExactTester 4 4 2 1 (1 / 16)) M_yes = 1 ∧
      acceptProb (adaptiveExactTester 4 4 2 1 (1 / 16)) M_far ≤ 1 / 3 ∧
      acceptProb (nonAdaptiveAtMostTester 4 4 2 1 (1 / 16)) M_yes = 1 ∧
      acceptProb (nonAdaptiveAtMostTester 4 4 2 1 (1 / 16)) M_far ≤ 1 / 3 ∧
      acceptProb (nonAdaptiveExactTester 4 4 2 1 (1 / 16)) M_yes = 1 ∧
      acceptProb (nonAdaptiveExactTester 4 4 2 1 (1 / 16)) M_far ≤ 1 / 3 := by
  let M_yes : Matrix (Fin 4) (Fin 4) ℕ :=
    Matrix.of fun i j ↦ if i.1 < 2 ∧ i.1 = j.1 then 1 else 0
  let M_far : Matrix (Fin 4) (Fin 4) ℕ := 1
  have hMyes01 : IsZeroOne M_yes :=
    isZeroOne_iff.mpr fun i j ↦ by simp only [M_yes, Matrix.of_apply]; split_ifs <;> simp
  have hMfar01 : IsZeroOne M_far := isZeroOne_one
  have hMyes_rank : sBinaryRank M_yes 1 = 2 := by
    apply le_antisymm
    · let A : Fin 2 → Set (Fin 4) := fun l ↦ {⟨l.1, by omega⟩}
      let B : Fin 2 → Set (Fin 4) := fun l ↦ {⟨l.1, by omega⟩}
      refine sBinaryRank_le_of_hasSBinaryRankLe (hasSBinaryRankLe_iff.mpr
        ⟨A, B, isSBinaryCover_iff.mpr ⟨?_, ?_⟩⟩)
      · intro l i j hi hj
        rcases Set.mem_singleton_iff.mp hi with rfl
        rcases Set.mem_singleton_iff.mp hj with rfl
        simp [M_yes]
        omega
      · intro i j hij
        simp only [M_yes, Matrix.of_apply] at hij
        split_ifs at hij with hcond
        have hset : ({l : Fin 2 | i ∈ A l ∧ j ∈ B l} : Set (Fin 2)) = {⟨i.1, hcond.1⟩} := by
          ext l
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, A, B]
          constructor
          · rintro ⟨hi, _⟩; exact Fin.ext (congrArg Fin.val hi).symm
          · rintro rfl; exact ⟨Fin.ext rfl, Fin.ext hcond.2.symm⟩
        rw [hset, Set.ncard_singleton]
        exact ⟨le_rfl, le_rfl⟩
    · let f : Fin 2 → Fin 4 := Fin.castLE (by omega)
      have hsub : M_yes.submatrix f f = (1 : Matrix (Fin 2) (Fin 2) ℕ) := by
        ext i j
        simp only [Matrix.submatrix_apply, M_yes, Matrix.of_apply, f, Fin.val_castLE, i.isLt,
          true_and]
        by_cases hij : i = j
        · subst hij; simp
        · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          simp [hij, hval]
      have h1 : sBinaryRank (M_yes.submatrix f f) 1 = 2 := by
        rw [hsub, sBinaryRank_one le_rfl, Fintype.card_fin]
      calc 2 = sBinaryRank (M_yes.submatrix f f) 1 := h1.symm
        _ ≤ sBinaryRank M_yes 1 := sBinaryRank_submatrix_le M_yes le_rfl f f
  have hMfar_le : IsFar M_far (fun H ↦ sBinaryRank H 1 ≤ 2) (1 / 16) := by
    refine (isFar_iff _ _ _).mpr fun H _ hHle ↦ ?_
    have h4 : sBinaryRank M_far 1 = 4 := by
      simp [M_far, sBinaryRank_one le_rfl]
    have hdist : 2 ≤ matrixDist M_far H := by
      have hlip := abs_sub_sBinaryRank_le_matrixDist le_rfl M_far H
      rw [h4, abs_le] at hlip
      omega
    have hdist_r : (2 : ℝ) ≤ (matrixDist M_far H : ℝ) := by exact_mod_cast hdist
    norm_num
    linarith
  have hMfar_eq : IsFar M_far (fun H ↦ sBinaryRank H 1 = 2) (1 / 16) :=
    (isFar_iff _ _ _).mpr fun H hH hH2 ↦ (isFar_iff _ _ _).mp hMfar_le H hH (le_of_eq hH2)
  have hε : (0 : ℝ) < 1 / 16 := by norm_num
  have ht1a := isOneSidedMatrixTester_adaptiveAtMostTester 4 4 2 1 le_rfl hε
  have ht1e := isOneSidedMatrixTester_adaptiveExactTester 4 4 2 1 le_rfl hε
  have ht2a := isOneSidedMatrixTester_nonAdaptiveAtMostTester 4 4 2 1 le_rfl hε
  have ht2e := isOneSidedMatrixTester_nonAdaptiveExactTester 4 4 2 1 le_rfl hε
  exact ⟨M_yes, M_far, hMyes01, hMfar01, hMyes_rank, hMfar_le, hMfar_eq,
    ht1a.accept M_yes hMyes01 (le_of_eq hMyes_rank),
    ht1a.reject M_far hMfar01 hMfar_le,
    ht1e.accept M_yes hMyes01 hMyes_rank,
    ht1e.reject M_far hMfar01 hMfar_eq,
    ht2a.accept M_yes hMyes01 (le_of_eq hMyes_rank),
    ht2a.reject M_far hMfar01 hMfar_le,
    ht2e.accept M_yes hMyes01 hMyes_rank,
    ht2e.reject M_far hMfar01 hMfar_eq⟩

end Papers.arxiv_2301_04406
