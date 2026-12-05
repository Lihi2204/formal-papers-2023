module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krit Kanopthamakun, Panupong
   Vichitkunakorn, "Ramsey numbers of connected 4-clique matchings", arXiv:2306.08412,
   https://arxiv.org/abs/2306.08412. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Partition Lemma and Red-Matching Bounds for Connected 4-Clique Matchings

This module establishes the finite-sequence partition lemmas and the piecewise-linear/halving
matching-count bound $f_k(u)$ used in the upper bound of $R_2(c(nK_4)) = 13n - 3$:

1. **Two-or-three-part combining lemmas**
   (`Papers.arxiv_2306_08412.exists_partition_three_or_two_sharp`,
   `Papers.arxiv_2306_08412.exists_partition_three_or_two_of_sum_le`): any antitone positive tuple
   $a_1 \ge \dots \ge a_t \ge 1$ with $a_i \le n - 1$ and sum
   $k \ge 2n - 3 + \lfloor (n-1)/4 \rfloor$ (and $k \ge 2$) admits either a surjective 3-part
   grouping with every part sum at least $\lceil n / 4 \rceil = (n + 3) / 4$, or a surjective 2-part
   grouping with every part sum at least $n - 2$ (occurring only when $t \ge 2$,
   $a_0, a_1 \ge n - 2$, $\sum_{i \ge 2} a_i < (n + 3) / 4$, and $k \le 2n - 3 + (n + 3) / 4$).
2. **Three-part budget splitting** (`Papers.arxiv_2306_08412.exists_le_sum_eq_three`):
   extracting $m_1 + m_2 + m_3 = n$ with $m_i \le a_i$ whenever $n \le a_1 + a_2 + a_3$.
3. **The function $f_k(u)$** (`Papers.arxiv_2306_08412.fuBound`): monotonicity, sub-shift
   superadditivity, and exact lower bounds for the three case splits in the proof of
   $R_2(c(nK_4)) = 13n - 3$.

## Main declarations

* `Papers.arxiv_2306_08412.exists_partition_three_or_two_sharp`,
  `Papers.arxiv_2306_08412.exists_partition_three_or_two_of_sum_le`: sharp and basic combining
  lemmas.
* `Papers.arxiv_2306_08412.exists_le_sum_eq_three`: splitting a target sum `n` across three
  capacities.
* `Papers.arxiv_2306_08412.fuBound`, `Papers.arxiv_2306_08412.fuBound_def`,
  `Papers.arxiv_2306_08412.fuBound_of_le_three`,
  `Papers.arxiv_2306_08412.fuBound_of_four_le_of_le`,
  `Papers.arxiv_2306_08412.fuBound_of_add_four_le`, `Papers.arxiv_2306_08412.fuBound_le_self`,
  `Papers.arxiv_2306_08412.fuBound_mono_right`, `Papers.arxiv_2306_08412.fuBound_mono_left`,
  `Papers.arxiv_2306_08412.fuBound_sub_three_le_add`,
  `Papers.arxiv_2306_08412.fuBound_sub_six_le_add_three`,
  `Papers.arxiv_2306_08412.fuBound_ge_n_case11`,
  `Papers.arxiv_2306_08412.fuBound_ge_sub_case12`,
  `Papers.arxiv_2306_08412.fuBound_ge_n_case22`.

## Source correspondence

* `main.tex` (`arXiv:2306.08412`, 2025-03-12):
  * Lemma `\label{lem:2part}` and line 138 remark:
    `Papers.arxiv_2306_08412.exists_partition_three_or_two_of_sum_le`,
    `Papers.arxiv_2306_08412.exists_partition_three_or_two_sharp`.
  * Lemma `\label{lem:fu}` (formula for $f_k(u)$): `Papers.arxiv_2306_08412.fuBound` and its
    API.
  * Case 1.1 / Case 1.2 / Case 2.2 arithmetic bounds (lines 243--248, 278--292, 343--354) and
    matching budget splitting (lines 250, 296): `Papers.arxiv_2306_08412.fuBound_ge_n_case11`,
    `Papers.arxiv_2306_08412.fuBound_ge_sub_case12`,
    `Papers.arxiv_2306_08412.fuBound_ge_n_case22`,
    `Papers.arxiv_2306_08412.exists_le_sum_eq_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_08412

/-! ### 1. Sequence Partition Helpers and Combining Lemmas -/

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  have hj : (j : ℕ) < 2 := j.isLt
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h0 | h1
  · exact Or.inl (Fin.ext (by omega))
  · exact Or.inr (Fin.ext h1)

private lemma fin_three_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  have hj : (j : ℕ) < 3 := j.isLt
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h01 | h2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h01) with h0 | h1
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Or.inl (Fin.ext h1))
  · exact Or.inr (Or.inr (Fin.ext h2))

private lemma exists_mem_of_one_le_sum_filter {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} {a : α → ℕ} {j : β}
    (h : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i) : ∃ i, f i = j := by
  by_contra hne
  push Not at hne
  have hemp : Finset.univ.filter (fun i ↦ f i = j) = ∅ := by
    ext i
    simp [hne i]
  rw [hemp, Finset.sum_empty] at h
  omega

private lemma sum_filter_two_le_add {t : ℕ} (ht2 : 2 ≤ t) (a : Fin t → ℕ) :
    a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ +
        a ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 ≤ (i : ℕ)), a i =
      ∑ i : Fin t, a i := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin t))
    (fun i : Fin t ↦ 2 ≤ (i : ℕ)) a
  have hhead : Finset.univ.filter (fun i : Fin t ↦ ¬ 2 ≤ (i : ℕ)) =
      {⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩,
       ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  have hne : (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ : Fin t) ≠
      ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩ := by
    simp [Fin.ext_iff]
  rw [hhead, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsplit
  omega

private lemma exists_partition_two_ge_of_sum_ge {m B : ℕ} (hB : 1 ≤ B) {b : Fin m → ℕ}
    (hb : ∀ i, b i ≤ B - 1) (hsum : 3 * B - 2 ≤ ∑ i : Fin m, b i) :
    ∃ g : Fin m → Fin 2, (∀ j : Fin 2, ∃ i, g i = j) ∧
      ∀ j : Fin 2, B ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), b i := by
  classical
  let pref : ℕ → ℕ := fun p ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < p), b i
  have hm : B ≤ pref m := by
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < m) = Finset.univ := by
      ext i
      simp
    dsimp [pref]
    rw [hfilt]
    omega
  have hex : ∃ p, B ≤ pref p := ⟨m, hm⟩
  let p := Nat.find hex
  have hp_spec : B ≤ pref p := Nat.find_spec hex
  have hp_le : p ≤ m := Nat.find_min' hex hm
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0 : pref 0 = 0 := by
      simp [pref]
    rw [hp0, h0] at hp_spec
    omega
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp_ne
  have hq_lt : pref (p - 1) < B :=
    Nat.lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hp_pos Nat.one_pos))
  have hp_eq : pref p = pref (p - 1) + b ⟨p - 1, by omega⟩ := by
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < p) =
        insert ⟨p - 1, by omega⟩ (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < p - 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨p - 1, by omega⟩ : Fin m) ∉
        Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < p - 1) := by
      simp
    dsimp [pref]
    rw [hfilt, Finset.sum_insert hnot]
    omega
  have hp_upper : pref p ≤ 2 * B - 2 := by
    have hbp := hb ⟨p - 1, by omega⟩
    omega
  let g : Fin m → Fin 2 := fun i ↦ if (i : ℕ) < p then 0 else 1
  have hpart : ∀ j : Fin 2, B ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), b i := by
    intro j
    rcases fin_two_cases j with rfl | rfl
    · have hfilt : Finset.univ.filter (fun i ↦ g i = 0) =
          Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < p) := by
        ext i
        simp [g]
      rw [hfilt]
      exact hp_spec
    · have hfilt : Finset.univ.filter (fun i ↦ g i = 1) =
          Finset.univ.filter (fun i : Fin m ↦ ¬ (i : ℕ) < p) := by
        ext i
        simp [g]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
        (fun i : Fin m ↦ (i : ℕ) < p) b
      rw [hfilt]
      dsimp [pref] at hp_upper
      omega
  exact ⟨g, fun j ↦ exists_mem_of_one_le_sum_filter (le_trans hB (hpart j)), hpart⟩

private lemma exists_partition_three_of_head_tail {m B : ℕ} (hB : 1 ≤ B)
    {a : Fin (m + 1) → ℕ} (h0 : B ≤ a 0) (htail_le : ∀ i : Fin m, a i.succ ≤ B - 1)
    (htail_sum : 3 * B - 2 ≤ ∑ i : Fin m, a i.succ) :
    ∃ f : Fin (m + 1) → Fin 3, (∀ j : Fin 3, ∃ i, f i = j) ∧
      ∀ j : Fin 3, B ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i := by
  obtain ⟨g, _, hg⟩ := exists_partition_two_ge_of_sum_ge hB htail_le htail_sum
  let f : Fin (m + 1) → Fin 3 := Fin.cons 2 (fun i ↦ (g i).castSucc)
  have hpart : ∀ j : Fin 3, B ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i := by
    intro j
    have hrewrite : ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i =
        (if (2 : Fin 3) = j then a 0 else 0) +
          ∑ i : Fin m, if (g i).castSucc = j then a i.succ else 0 := by
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [f, Fin.cons_zero, Fin.cons_succ]
    rw [hrewrite]
    rcases fin_three_cases j with rfl | rfl | rfl
    · have hsub : (∑ i : Fin m, if (g i).castSucc = (0 : Fin 3) then a i.succ else 0) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ g i = 0), a i.succ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases fin_two_cases (g i) with h | h <;> simp [h]
      simp only [Fin.reduceEq, ite_false, zero_add]
      rw [hsub]
      exact hg 0
    · have hsub : (∑ i : Fin m, if (g i).castSucc = (1 : Fin 3) then a i.succ else 0) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ g i = 1), a i.succ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases fin_two_cases (g i) with h | h <;> simp [h]
      simp only [Fin.reduceEq, ite_false, zero_add]
      rw [hsub]
      exact hg 1
    · simp only [ite_true]
      omega
  exact ⟨f, fun j ↦ exists_mem_of_one_le_sum_filter (le_trans hB (hpart j)), hpart⟩

private lemma exists_partition_three_of_two_head_tail {t B : ℕ} (hB : 1 ≤ B) (ht2 : 2 ≤ t)
    {a : Fin t → ℕ}
    (h0 : B ≤ a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩)
    (h1 : B ≤ a ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩)
    (htail : B ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 ≤ (i : ℕ)), a i) :
    ∃ f : Fin t → Fin 3, (∀ j : Fin 3, ∃ i, f i = j) ∧
      ∀ j : Fin 3, B ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i := by
  let f : Fin t → Fin 3 := fun i ↦ if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then 1 else 2
  have hpart : ∀ j : Fin 3, B ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i := by
    intro j
    rcases fin_three_cases j with rfl | rfl | rfl
    · have hfilt : Finset.univ.filter (fun i ↦ f i = 0) =
          {⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, f]
        split_ifs <;> simp_all
      rw [hfilt, Finset.sum_singleton]
      exact h0
    · have hfilt : Finset.univ.filter (fun i ↦ f i = 1) =
          {⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, f]
        split_ifs <;> simp_all
      rw [hfilt, Finset.sum_singleton]
      exact h1
    · have hfilt : Finset.univ.filter (fun i ↦ f i = 2) =
          Finset.univ.filter (fun i : Fin t ↦ 2 ≤ (i : ℕ)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        split_ifs <;> simp [Fin.ext_iff] <;> omega
      rw [hfilt]
      exact htail
  exact ⟨f, fun j ↦ exists_mem_of_one_le_sum_filter (le_trans hB (hpart j)), hpart⟩

private lemma exists_partition_three_diff_le :
    ∀ (m : ℕ) (b : Fin m → ℕ) {B : ℕ}, (∀ i, b i ≤ B) →
      ∃ f : Fin m → Fin 3, ∀ j₁ j₂ : Fin 3,
        (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j₁), b i) ≤
          (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j₂), b i) + B
  | 0, _, _, _ => ⟨Fin.elim0, fun j₁ j₂ ↦ by simp⟩
  | m + 1, b, B, hb => by
    let b' : Fin m → ℕ := fun i ↦ b i.castSucc
    have hb' : ∀ i, b' i ≤ B := fun i ↦ hb i.castSucc
    obtain ⟨f', hf'⟩ := exists_partition_three_diff_le m b' hb'
    let S : Fin 3 → ℕ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ f' i = j), b' i
    let j₀ : Fin 3 :=
      if S 0 ≤ S 1 then (if S 0 ≤ S 2 then 0 else 2) else (if S 1 ≤ S 2 then 1 else 2)
    have hj₀ : ∀ j : Fin 3, S j₀ ≤ S j := by
      intro j
      rcases fin_three_cases j with rfl | rfl | rfl <;> dsimp [j₀] <;> split_ifs <;> omega
    let f : Fin (m + 1) → Fin 3 := Fin.snoc f' j₀
    have hsum : ∀ j : Fin 3,
        (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), b i) =
          S j + if j₀ = j then b (Fin.last m) else 0 := by
      intro j
      rw [Finset.sum_filter, Fin.sum_univ_castSucc]
      have hcast : (∑ i : Fin m, if f i.castSucc = j then b i.castSucc else 0) = S j := by
        dsimp [S, b']
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [f, Fin.snoc_castSucc]
      rw [hcast]
      simp [f, Fin.snoc_last]
    refine ⟨f, fun j₁ j₂ ↦ ?_⟩
    rw [hsum j₁, hsum j₂]
    have hblast := hb (Fin.last m)
    have hj1 := hj₀ j₁
    have hj2 := hj₀ j₂
    have hdiff : S j₁ ≤ S j₂ + B := hf' j₁ j₂
    rcases eq_or_ne j₀ j₁ with rfl | h1
    · rcases eq_or_ne j₀ j₂ with rfl | h2
      · simp
      · simp [h2]; omega
    · rcases eq_or_ne j₀ j₂ with rfl | h2
      · simp [h1]; omega
      · simp [h1, h2]; omega

/-- Sharp refinement of the two-or-three-part combining lemma: either `a` can be partitioned into
three nonempty parts each with sum at least `(n + 3) / 4`, or `2 ≤ t`, `a` can be partitioned into
two nonempty parts each with sum at least `n - 2`, `n - 2 ≤ a 0`, `n - 2 ≤ a 1`, the remaining
entries satisfy `∑_{i ≥ 2} a i < (n + 3) / 4`, and `k ≤ 2 * n - 3 + (n + 3) / 4`. -/
theorem exists_partition_three_or_two_sharp {n k t : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k)
    (hk : 2 * n - 3 + (n - 1) / 4 ≤ k) {a : Fin t → ℕ} (hsum : ∑ i : Fin t, a i = k)
    (hle : ∀ i, a i ≤ n - 1) (hpos : ∀ i, 1 ≤ a i) (hanti : Antitone a) :
    (∃ f : Fin t → Fin 3, (∀ j : Fin 3, ∃ i, f i = j) ∧
        ∀ j : Fin 3, (n + 3) / 4 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i) ∨
      (∃ (ht2 : 2 ≤ t) (f : Fin t → Fin 2),
        (∀ j : Fin 2, ∃ i, f i = j) ∧
        (∀ j : Fin 2, n - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i) ∧
        n - 2 ≤ a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ ∧
        n - 2 ≤ a ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩ ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 ≤ (i : ℕ)), a i) < (n + 3) / 4 ∧
        k ≤ 2 * n - 3 + (n + 3) / 4) := by
  have ht2 : 2 ≤ t := by
    by_contra ht
    have hlt : t ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt with rfl | rfl
    · simp at hsum
      omega
    · have ha0 := hle ⟨0, Nat.zero_lt_one⟩
      have h0 : ∑ i : Fin 1, a i = a ⟨0, Nat.zero_lt_one⟩ := by simp
      rw [h0] at hsum
      omega
  let c : ℕ := (n + 3) / 4
  have hc_pos : 1 ≤ c := by omega
  have hsplit2 := sum_filter_two_le_add ht2 a
  have ha0_le := hle ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩
  have ha1_le := hle ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩
  by_cases hcase : a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ ≤ n - 3
  · have ha0_pos := hpos ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩
    have hn4 : 4 ≤ n := by omega
    by_cases h0c : c ≤ a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩
    · by_cases h1c : c ≤ a ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩
      · refine Or.inl (exists_partition_three_of_two_head_tail hc_pos ht2 h0c h1c ?_)
        omega
      · have ha1_pos := hpos ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩
        have hn5 : 5 ≤ n := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        have htail_le : ∀ i : Fin m, a i.succ ≤ c - 1 := by
          intro i
          have hle_i1 : a i.succ ≤ a ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩ :=
            hanti (by simp [Fin.le_def])
          omega
        have htail_sum : 3 * c - 2 ≤ ∑ i : Fin m, a i.succ := by
          have hs := hsum
          rw [Fin.sum_univ_succ] at hs
          change a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ +
            ∑ i : Fin m, a i.succ = k at hs
          omega
        exact Or.inl (exists_partition_three_of_head_tail hc_pos h0c htail_le htail_sum)
    · have hn5 : 5 ≤ n := by omega
      have hle_c : ∀ i : Fin t, a i ≤ c - 1 := by
        intro i
        have hle_i0 : a i ≤ a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ :=
          hanti (by simp [Fin.le_def])
        omega
      obtain ⟨f, hdiff⟩ := exists_partition_three_diff_le t a hle_c
      have hS_total :
          (∑ i ∈ Finset.univ.filter (fun i ↦ f i = 0), a i) +
            (∑ i ∈ Finset.univ.filter (fun i ↦ f i = 1), a i) +
            (∑ i ∈ Finset.univ.filter (fun i ↦ f i = 2), a i) = k := by
        have h3 : (∑ j : Fin 3, ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i) =
            ∑ i : Fin t, a i := by
          rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin t)) f a]
        rw [Fin.sum_univ_three, hsum] at h3
        exact h3
      have hpart : ∀ j : Fin 3, c ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i := by
        intro j
        have d0 := hdiff 0 j
        have d1 := hdiff 1 j
        have d2 := hdiff 2 j
        omega
      exact Or.inl ⟨f, fun j ↦ exists_mem_of_one_le_sum_filter (le_trans hc_pos (hpart j)), hpart⟩
  · have ha0_pos := hpos ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩
    have ha0_ge : n - 2 ≤ a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ := by omega
    have ha0_c : c ≤ a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ := by omega
    by_cases h1c : c ≤ a ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩
    · let tailSum := ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ 2 ≤ (i : ℕ)), a i
      by_cases htail_c : c ≤ tailSum
      · exact Or.inl (exists_partition_three_of_two_head_tail hc_pos ht2 ha0_c h1c htail_c)
      · refine Or.inr ⟨ht2, fun i ↦ if (i : ℕ) = 0 then 0 else 1, ?_, ?_, ha0_ge, ?_, ?_, ?_⟩
        · intro j
          rcases fin_two_cases j with rfl | rfl
          · exact ⟨⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩, by simp⟩
          · exact ⟨⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩, by simp⟩
        · intro j
          rcases fin_two_cases j with rfl | rfl
          · have hfilt : Finset.univ.filter
                (fun i : Fin t ↦ (if (i : ℕ) = 0 then (0 : Fin 2) else 1) = 0) =
                {⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
              split_ifs <;> simp_all
            rw [hfilt, Finset.sum_singleton]
            exact ha0_ge
          · have hi1_mem : (⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩ : Fin t) ∈
                Finset.univ.filter
                  (fun i : Fin t ↦ (if (i : ℕ) = 0 then (0 : Fin 2) else 1) = 1) := by
              simp
            have hadd := Finset.add_sum_erase
              (Finset.univ.filter
                (fun i : Fin t ↦ (if (i : ℕ) = 0 then (0 : Fin 2) else 1) = 1))
              a hi1_mem
            dsimp only
            omega
        · omega
        · omega
        · omega
    · have ha1_pos := hpos ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩
      have hn5 : 5 ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      have htail_le : ∀ i : Fin m, a i.succ ≤ c - 1 := by
        intro i
        have hle_i1 : a i.succ ≤ a ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht2⟩ :=
          hanti (by simp [Fin.le_def])
        omega
      have htail_sum : 3 * c - 2 ≤ ∑ i : Fin m, a i.succ := by
        have hs := hsum
        rw [Fin.sum_univ_succ] at hs
        change a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2⟩ +
          ∑ i : Fin m, a i.succ = k at hs
        omega
      exact Or.inl (exists_partition_three_of_head_tail hc_pos ha0_c htail_le htail_sum)

/-- Any antitone positive tuple `a : Fin t → ℕ` with `a i ≤ n - 1` and total sum
`k ≥ 2 * n - 3 + (n - 1) / 4` (with `2 ≤ n`, `2 ≤ k`) can be partitioned either into three
nonempty parts of sum at least `(n + 3) / 4` or into two nonempty parts of sum at least `n - 2`. -/
theorem exists_partition_three_or_two_of_sum_le {n k t : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k)
    (hk : 2 * n - 3 + (n - 1) / 4 ≤ k) {a : Fin t → ℕ} (hsum : ∑ i : Fin t, a i = k)
    (hle : ∀ i, a i ≤ n - 1) (hpos : ∀ i, 1 ≤ a i) (hanti : Antitone a) :
    (∃ f : Fin t → Fin 3, (∀ j : Fin 3, ∃ i, f i = j) ∧
        ∀ j : Fin 3, (n + 3) / 4 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i) ∨
      (∃ f : Fin t → Fin 2, (∀ j : Fin 2, ∃ i, f i = j) ∧
        ∀ j : Fin 2, n - 2 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), a i) := by
  rcases exists_partition_three_or_two_sharp hn hk2 hk hsum hle hpos hanti with
    h3 | ⟨_, f, hsurj, h2, _⟩
  · exact Or.inl h3
  · exact Or.inr ⟨f, hsurj, h2⟩

/-- Splitting a target total `n ≤ a₁ + a₂ + a₃` across three capacities `a₁, a₂, a₃`. -/
theorem exists_le_sum_eq_three {a₁ a₂ a₃ n : ℕ} (h : n ≤ a₁ + a₂ + a₃) :
    ∃ m₁ m₂ m₃ : ℕ, m₁ ≤ a₁ ∧ m₂ ≤ a₂ ∧ m₃ ≤ a₃ ∧ m₁ + m₂ + m₃ = n := by
  refine ⟨min a₁ n, min a₂ (n - min a₁ n), n - min a₁ n - min a₂ (n - min a₁ n), ?_⟩
  omega

/-! ### 2. The Matching Function `f_k(u)` (`fuBound`) -/

/-- The matching bound $f_k(u)$ equal to `0` for `u ≤ 3`, `u - 3` for `4 ≤ u ≤ k + 3`, and
`(u + k - 2) / 2` for `k + 4 ≤ u`. -/
def fuBound (k u : ℕ) : ℕ :=
  if u ≤ 3 then 0 else if u ≤ k + 3 then u - 3 else (u + k - 2) / 2

/-- Definitional equation for `Papers.arxiv_2306_08412.fuBound`. -/
theorem fuBound_def (k u : ℕ) :
    fuBound k u =
      if u ≤ 3 then 0 else if u ≤ k + 3 then u - 3 else (u + k - 2) / 2 := by
  unfold fuBound
  rfl

@[simp]
theorem fuBound_of_le_three {k u : ℕ} (hu : u ≤ 3) : fuBound k u = 0 := by
  simp [fuBound, hu]

/-- In the middle range `4 ≤ u ≤ k + 3`, `fuBound k u = u - 3`. -/
theorem fuBound_of_four_le_of_le {k u : ℕ} (hu4 : 4 ≤ u) (huk : u ≤ k + 3) :
    fuBound k u = u - 3 := by
  have hu3 : ¬ u ≤ 3 := by omega
  simp [fuBound, hu3, huk]

/-- In the upper range `k + 4 ≤ u`, `fuBound k u = (u + k - 2) / 2`. -/
theorem fuBound_of_add_four_le {k u : ℕ} (huk : k + 4 ≤ u) :
    fuBound k u = (u + k - 2) / 2 := by
  have hu3 : ¬ u ≤ 3 := by omega
  have huk3 : ¬ u ≤ k + 3 := by omega
  simp [fuBound, hu3, huk3]

/-- Upper bound `fuBound k u ≤ u` for all `k` and `u`. -/
theorem fuBound_le_self (k u : ℕ) : fuBound k u ≤ u := by
  rw [fuBound_def]
  split_ifs <;> omega

/-- Monotonicity of `fuBound k u` in the second argument `u`. -/
theorem fuBound_mono_right {k u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) :
    fuBound k u₁ ≤ fuBound k u₂ := by
  rw [fuBound_def, fuBound_def]
  split_ifs <;> omega

/-- Monotonicity of `fuBound k u` in the first argument `k`. -/
theorem fuBound_mono_left {k₁ k₂ u : ℕ} (hk : k₁ ≤ k₂) :
    fuBound k₁ u ≤ fuBound k₂ u := by
  rw [fuBound_def, fuBound_def]
  split_ifs <;> omega

/-- Sub-shift superadditivity of `fuBound k` when `1 ≤ k`. -/
theorem fuBound_sub_three_le_add {k u v : ℕ} (hk : 1 ≤ k) :
    fuBound k (u + v - 3) ≤ fuBound k u + fuBound k v := by
  rw [fuBound_def, fuBound_def, fuBound_def]
  split_ifs <;> omega

/-- Three-term sub-shift superadditivity of `fuBound` across monotone parameters `k₃ ≤ k₁, k₂`. -/
theorem fuBound_sub_six_le_add_three {k₁ k₂ k₃ u₁ u₂ u₃ : ℕ} (hk₃ : 1 ≤ k₃)
    (h13 : k₃ ≤ k₁) (h23 : k₃ ≤ k₂) :
    fuBound k₃ (u₁ + u₂ + u₃ - 6) ≤ fuBound k₁ u₁ + fuBound k₂ u₂ + fuBound k₃ u₃ := by
  have h1 : fuBound k₃ (u₁ + u₂ + u₃ - 6) ≤ fuBound k₃ ((u₁ + u₂ - 3) + u₃ - 3) :=
    fuBound_mono_right (by omega)
  have h2 : fuBound k₃ ((u₁ + u₂ - 3) + u₃ - 3) ≤ fuBound k₃ (u₁ + u₂ - 3) + fuBound k₃ u₃ :=
    fuBound_sub_three_le_add hk₃
  have h3 : fuBound k₃ (u₁ + u₂ - 3) ≤ fuBound k₃ u₁ + fuBound k₃ u₂ :=
    fuBound_sub_three_le_add hk₃
  have h4 : fuBound k₃ u₁ ≤ fuBound k₁ u₁ := fuBound_mono_left h13
  have h5 : fuBound k₃ u₂ ≤ fuBound k₂ u₂ := fuBound_mono_left h23
  omega

private theorem fuBound_ge_sub_case12_ordered {n k₁ k₂ k₃ u₁ u₂ u₃ m₄ : ℕ}
    (hn : 2 ≤ n) (hk₃ : 1 ≤ k₃) (h13 : k₃ ≤ k₁) (h23 : k₃ ≤ k₂)
    (h1n : k₁ ≤ n - 1) (h2n : k₂ ≤ n - 1) (h3n : k₃ ≤ n - 1)
    (hsum : 4 * (k₁ + k₂ + k₃) + u₁ + u₂ + u₃ + m₄ = 13 * n - 3) :
    n - m₄ ≤ fuBound k₁ u₁ + fuBound k₂ u₂ + fuBound k₃ u₃ := by
  have hadd := fuBound_sub_six_le_add_three (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) hk₃ h13 h23
  have hbound : n - m₄ ≤ fuBound k₃ (u₁ + u₂ + u₃ - 6) := by
    rw [fuBound_def]
    split_ifs <;> omega
  omega

/-- Lower bound on `fuBound k₁ u₁ + fuBound k₂ u₂ + fuBound k₃ u₃` against `n - m₄` when
`4 * (k₁ + k₂ + k₃) + u₁ + u₂ + u₃ + m₄ = 13 * n - 3` and `1 ≤ k₁, k₂, k₃ ≤ n - 1`. -/
theorem fuBound_ge_sub_case12 {n k₁ k₂ k₃ u₁ u₂ u₃ m₄ : ℕ} (hn : 2 ≤ n)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (h1n : k₁ ≤ n - 1) (h2n : k₂ ≤ n - 1) (h3n : k₃ ≤ n - 1)
    (hsum : 4 * (k₁ + k₂ + k₃) + u₁ + u₂ + u₃ + m₄ = 13 * n - 3) :
    n - m₄ ≤ fuBound k₁ u₁ + fuBound k₂ u₂ + fuBound k₃ u₃ := by
  rcases le_total k₃ k₁ with h31 | h13
  · rcases le_total k₃ k₂ with h32 | h23
    · exact fuBound_ge_sub_case12_ordered hn hk₃ h31 h32 h1n h2n h3n hsum
    · have h := fuBound_ge_sub_case12_ordered hn hk₂ (le_trans h23 h31) h23 h1n h3n h2n
        (u₁ := u₁) (u₂ := u₃) (u₃ := u₂) (m₄ := m₄) (by omega)
      omega
  · rcases le_total k₁ k₂ with h12 | h21
    · have h := fuBound_ge_sub_case12_ordered hn hk₁ h13 h12 h3n h2n h1n
        (u₁ := u₃) (u₂ := u₂) (u₃ := u₁) (m₄ := m₄) (by omega)
      omega
    · have h := fuBound_ge_sub_case12_ordered hn hk₂ h21 (le_trans h21 h13) h1n h3n h2n
        (u₁ := u₁) (u₂ := u₃) (u₃ := u₂) (m₄ := m₄) (by omega)
      omega

/-- Lower bound `n ≤ fuBound k₁ u₁ + fuBound k₂ u₂ + fuBound k₃ u₃` when
`4 * (k₁ + k₂ + k₃) + u₁ + u₂ + u₃ = 13 * n - 3` and `1 ≤ k₁, k₂, k₃ ≤ n - 1`. -/
theorem fuBound_ge_n_case11 {n k₁ k₂ k₃ u₁ u₂ u₃ : ℕ} (hn : 2 ≤ n)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (h1n : k₁ ≤ n - 1) (h2n : k₂ ≤ n - 1) (h3n : k₃ ≤ n - 1)
    (hsum : 4 * (k₁ + k₂ + k₃) + u₁ + u₂ + u₃ = 13 * n - 3) :
    n ≤ fuBound k₁ u₁ + fuBound k₂ u₂ + fuBound k₃ u₃ := by
  simpa using fuBound_ge_sub_case12 (m₄ := 0) hn hk₁ hk₂ hk₃ h1n h2n h3n (by omega)

/-- Lower bound `n ≤ fuBound k u` when `2 ≤ n`, `1 ≤ k`, and `2 * n + 1 ≤ u`. -/
theorem fuBound_ge_n_case22 {n k u : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hu : 2 * n + 1 ≤ u) :
    n ≤ fuBound k u := by
  rw [fuBound_def]
  split_ifs <;> omega

end Papers.arxiv_2306_08412
