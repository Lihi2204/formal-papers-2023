module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoei Takahashi, Hikaru Manabe, Aoi
   Murakami, Ryohei Miyadera, "Josephus Nim", arXiv:2312.02477,
   https://arxiv.org/abs/2312.02477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02477.Game

import Mathlib.Tactic.Linarith

/-!
# Independence, Domination, and the Grundy-Value Characterization of `\mathcal{G}_s`

This module formalizes the internal stability, external domination, and Sprague–Grundy
classification results from Section 1 of *Josephus Nim* (`arXiv:2312.02477`):

1. **Internal stability** (Lemma 1.2): no legal move in `josephusNimDigraph` stays within
   `gSet s`.
2. **External domination on the large-first-pile region** (Lemma 1.3): any position `(x, y)`
   outside `gSet s` with `2 * s ≤ x` can move in one step into `gSet s`.
3. **External domination on the small-first-pile region** (Lemma 1.4): any position `(x, y)`
   outside `⋃ i ≤ s, gSet i` with `x < 2 * s` (equivalently `1 ≤ s` and `x ≤ 2 * s - 1`) can
   move in one step into `gSet s`.
4. **Grundy-set theorem and P/N-position classification** (Theorem 1.1): `p ∈ gSet s` if and
   only if `grundyValue p = s`, yielding the partition `(⋃ s, gSet s) = Set.univ` and explicit
   descriptions of P-positions and N-positions via `gSet 0` and `gBlock 0`.

## Main declarations

- `Papers.arxiv_2312_02477.not_mem_gSet_of_adj`,
  `Papers.arxiv_2312_02477.disjoint_moveSet_gSet`,
  `Papers.arxiv_2312_02477.moveSet_inter_gSet_eq_empty`: internal stability of `gSet s`.
- `Papers.arxiv_2312_02477.exists_adj_mem_gSet_of_two_mul_le`,
  `Papers.arxiv_2312_02477.moveSet_inter_gSet_nonempty_of_two_mul_le`: domination for
  `2 * s ≤ p.1`.
- `Papers.arxiv_2312_02477.exists_adj_mem_gSet_of_lt_two_mul`,
  `Papers.arxiv_2312_02477.exists_adj_mem_gSet_of_le_two_mul_sub_one`,
  `Papers.arxiv_2312_02477.exists_adj_mem_gSet_of_int_le_two_mul_sub_one`,
  `Papers.arxiv_2312_02477.moveSet_inter_gSet_nonempty_of_lt_two_mul`: domination for
  `p.1 < 2 * s`.
- `Papers.arxiv_2312_02477.mem_gSet_iff_grundyValue_eq`,
  `Papers.arxiv_2312_02477.gSet_eq_grundyValue_preimage`,
  `Papers.arxiv_2312_02477.mem_gSet_grundyValue`,
  `Papers.arxiv_2312_02477.iUnion_gSet_eq_univ`,
  `Papers.arxiv_2312_02477.isPPosition_iff_mem_gSet_zero`,
  `Papers.arxiv_2312_02477.isPPosition_iff_exists_gBlock_zero`,
  `Papers.arxiv_2312_02477.isNPosition_iff_not_mem_gSet_zero`: Grundy-set theorem and P/N
  characterizations.

## Source correspondence

- `main.tex` (`arXiv:2312.02477`):
  - Lemma 1.2: `not_mem_gSet_of_adj`,
    `disjoint_moveSet_gSet`, `moveSet_inter_gSet_eq_empty`.
  - Lemma 1.3: `exists_adj_mem_gSet_of_two_mul_le`,
    `moveSet_inter_gSet_nonempty_of_two_mul_le`.
  - Lemma 1.4: `exists_adj_mem_gSet_of_lt_two_mul`,
    `exists_adj_mem_gSet_of_le_two_mul_sub_one`, `exists_adj_mem_gSet_of_int_le_two_mul_sub_one`,
    `moveSet_inter_gSet_nonempty_of_lt_two_mul`,
    `moveSet_inter_gSet_nonempty_of_le_two_mul_sub_one`.
  - Theorem 1.1: `mem_gSet_iff_grundyValue_eq`,
    `gSet_eq_grundyValue_preimage`, `mem_gSet_grundyValue`, `iUnion_gSet_eq_univ`,
    `isPPosition_iff_mem_gSet_zero`, `isPPosition_iff_exists_gBlock_zero`,
    `isNPosition_iff_not_mem_gSet_zero`.

## Formalization Notes

- In Case `(ii)` of Lemma 1.3 (`main.tex:404`), the source text writes `(x, m)` for the resulting
  position after removing `m - y` stones from the first pile, whereas subtracting `m - y` from the
  first coordinate actually lands at
  `(x - (m - y), y) = ((2s + 1) * 2^n - 1 + y, y) ∈ gBlock s n`.
  `exists_adj_mem_gSet_of_two_mul_le` formalizes the exact first-pile move `(x - (m - y), y)`.
-/

public section

namespace Papers.arxiv_2312_02477

open Set

/-! ### 1. Internal stability of `gSet s` -/

private lemma not_mem_gSet_of_adj_gBlock_zero {s : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ gBlock s 0) (hpq : josephusNimDigraph.Adj p q) : q ∉ gSet s := by
  rw [mem_gBlock_iff] at hp
  simp only [pow_zero, mul_one, Nat.add_sub_cancel] at hp
  rcases hp with ⟨hm, hp1⟩
  intro hq
  rcases mem_moveSet_iff.mp (josephusNimDigraph_adj_iff.mp hpq) with
    ⟨t, ht1, htp, htle, rfl⟩ | ⟨u, hu1, hup, _, rfl⟩
  · rcases mem_gSet_iff.mp hq with ⟨k, hqk⟩ | hqe | hqo
    · rw [mem_gBlock_iff] at hqk
      have hpow : 2 * s + 1 ≤ (2 * s + 1) * 2 ^ k :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
      dsimp only at hqk
      omega
    · have hlt := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inl hqe)).2
      dsimp only at hlt
      omega
    · have hlt := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inr hqo)).2
      dsimp only at hlt
      omega
  · rcases mem_gSet_iff.mp hq with ⟨k, hqk⟩ | hqe | hqo
    · rw [mem_gBlock_iff] at hqk
      dsimp only at hqk
      rcases k with rfl | k
      · simp only [pow_zero, mul_one, Nat.add_sub_cancel] at hqk
        omega
      · have hpow : 2 ≤ 2 ^ (k + 1) := by
          calc
            2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : (2 * s + 1) * 2 ≤ (2 * s + 1) * 2 ^ (k + 1) :=
          Nat.mul_le_mul_left _ hpow
        omega
    · have hlt := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inl hqe)).2
      dsimp only at hlt
      omega
    · have hlt := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inr hqo)).2
      dsimp only at hlt
      omega

private lemma not_mem_gSet_of_adj_gBlock_succ {s n : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ gBlock s (n + 1)) (hpq : josephusNimDigraph.Adj p q) : q ∉ gSet s := by
  have hge := two_mul_add_one_le_of_mem_gBlock_pos (by omega : 1 ≤ n + 1) hp
  rw [mem_gBlock_iff] at hp
  rcases hp with ⟨hm, hp1⟩
  have hpow_n : 1 ≤ (2 * s + 1) * 2 ^ n :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos n)
  have hpow_2s : 2 * s + 1 ≤ (2 * s + 1) * 2 ^ n :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
  have hpow_succ : (2 * s + 1) * 2 ^ (n + 1) = (2 * s + 1) * 2 ^ n * 2 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  intro hq
  rcases mem_moveSet_iff.mp (josephusNimDigraph_adj_iff.mp hpq) with
    ⟨t, ht1, htp, htle, rfl⟩ | ⟨u, hu1, hup, _, rfl⟩
  · have ht_le : t ≤ (2 * s + 1) * 2 ^ n - 1 := by omega
    rcases mem_gSet_iff.mp hq with ⟨k, hqk⟩ | hqe | hqo
    · rw [mem_gBlock_iff] at hqk
      dsimp only at hqk
      have hk_le : k ≤ n := by
        by_contra hgt
        have hle_pow : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : (2 * s + 1) * 2 ^ (n + 1) ≤ (2 * s + 1) * 2 ^ k :=
          Nat.mul_le_mul_left _ hle_pow
        omega
      have hpow_k : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hk_le
      have hmul_k : (2 * s + 1) * 2 ^ k ≤ (2 * s + 1) * 2 ^ n :=
        Nat.mul_le_mul_left _ hpow_k
      have hpow_k1 : 1 ≤ (2 * s + 1) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
      omega
    · have hbd := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inl hqe)).1
      dsimp only at hbd
      omega
    · have hbd := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inr hqo)).1
      dsimp only at hbd
      omega
  · rcases mem_gSet_iff.mp hq with ⟨k, hqk⟩ | hqe | hqo
    · rw [mem_gBlock_iff] at hqk
      dsimp only at hqk
      have hk_gt : n + 1 < k := by
        by_contra hle
        have hle_pow : 2 ^ k ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : (2 * s + 1) * 2 ^ k ≤ (2 * s + 1) * 2 ^ (n + 1) :=
          Nat.mul_le_mul_left _ hle_pow
        have hpow_k1 : 1 ≤ (2 * s + 1) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
        omega
      have hpow_k : 2 ^ (n + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_gt
      have hpow_n2 : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := by rw [Nat.pow_succ]
      have hmul : (2 * s + 1) * 2 ^ (n + 1) * 2 ≤ (2 * s + 1) * 2 ^ k := by
        calc
          (2 * s + 1) * 2 ^ (n + 1) * 2 = (2 * s + 1) * 2 ^ (n + 2) := by
            rw [hpow_n2, Nat.mul_assoc]
          _ ≤ (2 * s + 1) * 2 ^ k := Nat.mul_le_mul_left _ hpow_k
      omega
    · have hbd := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inl hqe)).1
      dsimp only at hbd
      omega
    · have hbd := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inr hqo)).1
      dsimp only at hbd
      omega

private lemma not_mem_gSet_of_adj_sporadic {s : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ gEven s ∪ gOdd s) (hpq : josephusNimDigraph.Adj p q) : q ∉ gSet s := by
  have hx_le : p.1 ≤ 2 * s - 1 := (le_and_lt_two_mul_of_mem_gEven_union_gOdd hp).1
  have hspec : ∃ k : ℕ, k < s ∧ (p.1 = 2 * k ∨ p.1 = 2 * k + 1) ∧
      2 ^ (s - k - 1) + k ≤ p.2 ∧ p.2 ≤ 2 ^ (s - k) + k - 1 := by
    rcases hp with hpe | hpo
    · rw [mem_gEven_iff] at hpe
      rcases hpe with ⟨k, hk, hx, hlo, hhi⟩
      exact ⟨k, hk, .inl hx, hlo, hhi⟩
    · rw [mem_gOdd_iff] at hpo
      rcases hpo with ⟨k, hk, hx, hlo, hhi⟩
      exact ⟨k, hk, .inr hx, hlo, hhi⟩
  rcases hspec with ⟨k, hks, hpar, hlo, hhi⟩
  have hpow1 : 1 ≤ 2 ^ (s - k - 1) := Nat.two_pow_pos _
  have hdiv : ((p.1 : ℤ) - 2 * p.2) / 2 = (k : ℤ) - p.2 := by
    rcases hpar with hx | hx <;> omega
  intro hq
  rcases mem_moveSet_iff.mp (josephusNimDigraph_adj_iff.mp hpq) with
    ⟨t, ht1, htp, htle, rfl⟩ | ⟨u, hu1, hup, hule, rfl⟩
  · omega
  · rcases mem_gSet_iff.mp hq with ⟨n, hqn⟩ | hqe | hqo
    · have hge := (two_mul_le_of_mem_gBlock hqn).1
      dsimp only at hge
      omega
    · have hpow_rel : 2 ^ (s - k) = 2 ^ (s - k - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      rw [mem_gEven_iff] at hqe
      rcases hqe with ⟨k', _, hxq, hloq, _⟩
      dsimp only at hxq hloq
      have hk_eq : k' = k := by rcases hpar with hxp | hxp <;> omega
      subst hk_eq
      omega
    · have hpow_rel : 2 ^ (s - k) = 2 ^ (s - k - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      rw [mem_gOdd_iff] at hqo
      rcases hqo with ⟨k', _, hxq, hloq, _⟩
      dsimp only at hxq hloq
      have hk_eq : k' = k := by rcases hpar with hxp | hxp <;> omega
      subst hk_eq
      omega

/-- No legal move from a position in `gSet s` lands inside `gSet s`. -/
theorem not_mem_gSet_of_adj {s : ℕ} {p q : ℕ × ℕ} (hp : p ∈ gSet s)
    (hpq : josephusNimDigraph.Adj p q) : q ∉ gSet s := by
  rcases mem_gSet_iff.mp hp with ⟨n, hpn⟩ | hpe | hpo
  · rcases n with rfl | n
    · exact not_mem_gSet_of_adj_gBlock_zero hpn hpq
    · exact not_mem_gSet_of_adj_gBlock_succ hpn hpq
  · exact not_mem_gSet_of_adj_sporadic (.inl hpe) hpq
  · exact not_mem_gSet_of_adj_sporadic (.inr hpo) hpq

/-- The move set of any position in `gSet s` is disjoint from `gSet s`. -/
theorem disjoint_moveSet_gSet {s : ℕ} {p : ℕ × ℕ} (hp : p ∈ gSet s) :
    Disjoint (moveSet p) (gSet s) :=
  Set.disjoint_left.mpr fun _ hqm hqs ↦
    not_mem_gSet_of_adj hp (josephusNimDigraph_adj_iff.mpr hqm) hqs

/-- The intersection of `moveSet p` with `gSet s` is empty whenever `p ∈ gSet s`. -/
theorem moveSet_inter_gSet_eq_empty {s : ℕ} {p : ℕ × ℕ} (hp : p ∈ gSet s) :
    moveSet p ∩ gSet s = ∅ :=
  (disjoint_moveSet_gSet hp).inter_eq

/-! ### 2. External domination for `2 * s ≤ p.1` -/

private lemma exists_mul_two_pow_interval {A N : ℕ} (hA : 1 ≤ A) (hN : A ≤ N) :
    ∃ n : ℕ, A * 2 ^ n ≤ N ∧ N < A * 2 ^ (n + 1) := by
  by_cases hlt : N < A * 2
  · exact ⟨0, by simpa using hN, by simpa using hlt⟩
  · have hhalf_ge : A ≤ N / 2 := by omega
    have hhalf_lt : N / 2 < N := Nat.div_lt_self (by omega) (by decide)
    obtain ⟨n, hlo, hhi⟩ := exists_mul_two_pow_interval hA hhalf_ge
    refine ⟨n + 1, ?_, ?_⟩
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
termination_by N

/-- Any position `p ∉ gSet s` with `2 * s ≤ p.1` has a legal move into `gSet s`. -/
theorem exists_adj_mem_gSet_of_two_mul_le {s : ℕ} {p : ℕ × ℕ} (hp : p ∉ gSet s)
    (hx : 2 * s ≤ p.1) : ∃ q : ℕ × ℕ, josephusNimDigraph.Adj p q ∧ q ∈ gSet s := by
  rcases p with ⟨x, y⟩
  dsimp only at hx
  obtain ⟨n, hlo, hhi⟩ :=
    exists_mul_two_pow_interval (by omega : 1 ≤ 2 * s + 1) (by omega : 2 * s + 1 ≤ x + 1)
  let m : ℕ := x - ((2 * s + 1) * 2 ^ n - 1)
  have hpow : 1 ≤ (2 * s + 1) * 2 ^ n := Nat.mul_pos (by omega) (Nat.two_pow_pos n)
  have hmul_succ : (2 * s + 1) * 2 ^ (n + 1) = (2 * s + 1) * 2 ^ n * 2 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  have hm_le : m ≤ (2 * s + 1) * 2 ^ n - 1 := by omega
  have hx_eq : x = (2 * s + 1) * 2 ^ n - 1 + m := by omega
  have hx_ge_2m : 2 * m ≤ x := by omega
  rcases lt_trichotomy y m with hym | rfl | hmy
  · refine ⟨(x - (m - y), y), adj_fst_sub (by omega) (by omega) (by omega), ?_⟩
    refine mem_gSet_of_mem_gBlock (n := n) (mem_gBlock_iff.mpr ?_)
    dsimp only
    exact ⟨by omega, by omega⟩
  · exact False.elim (hp (mem_gSet_of_mem_gBlock (mem_gBlock_iff.mpr ⟨hm_le, hx_eq⟩)))
  · refine ⟨(x, y - (y - m)), adj_snd_sub (by omega) (by omega) (by omega), ?_⟩
    refine mem_gSet_of_mem_gBlock (n := n) (mem_gBlock_iff.mpr ?_)
    dsimp only
    exact ⟨by omega, by omega⟩

/-- Set-intersection form of domination in the region `2 * s ≤ p.1`: if `p ∉ gSet s` and
`2 * s ≤ p.1`, then `moveSet p ∩ gSet s` is nonempty. -/
theorem moveSet_inter_gSet_nonempty_of_two_mul_le {s : ℕ} {p : ℕ × ℕ} (hp : p ∉ gSet s)
    (hx : 2 * s ≤ p.1) : (moveSet p ∩ gSet s).Nonempty := by
  obtain ⟨q, hadj, hq⟩ := exists_adj_mem_gSet_of_two_mul_le hp hx
  exact ⟨q, josephusNimDigraph_adj_iff.mp hadj, hq⟩

/-! ### 3. External domination for `p.1 < 2 * s` -/

/-- Any position `p` with `p.1 < 2 * s` that avoids `gSet i` for all `i ≤ s` has a legal move
into `gSet s`. -/
theorem exists_adj_mem_gSet_of_lt_two_mul {s : ℕ} {p : ℕ × ℕ}
    (hp : ∀ i ≤ s, p ∉ gSet i) (hx : p.1 < 2 * s) :
    ∃ q : ℕ × ℕ, josephusNimDigraph.Adj p q ∧ q ∈ gSet s := by
  rcases p with ⟨x, y⟩
  dsimp only at hx
  have hs : 1 ≤ s := by omega
  let k : ℕ := x / 2
  have hk_lt : k < s := by omega
  have hmod : x = 2 * k ∨ x = 2 * k + 1 := by omega
  by_cases htop : k = s - 1
  · have heq1 : s - k - 1 = 0 := by omega
    have heq2 : s - k = 1 := by omega
    have hmem : (x, s) ∈ gSet s := by
      rcases hmod with hxe | hxo
      · refine mem_gSet_of_mem_gEven (mem_gEven_iff.mpr ⟨k, hk_lt, hxe, ?_, ?_⟩)
        · rw [heq1]
          dsimp only
          omega
        · rw [heq2]
          dsimp only
          omega
      · refine mem_gSet_of_mem_gOdd (mem_gOdd_iff.mpr ⟨k, hk_lt, hxo, ?_, ?_⟩)
        · rw [heq1]
          dsimp only
          omega
        · rw [heq2]
          dsimp only
          omega
    have hy_ge : s + 1 ≤ y := by
      by_contra hlt
      have hy_le : y ≤ s := by omega
      rcases eq_or_lt_of_le hy_le with hys | hylt
      · have hxy : (x, y) = (x, s) := by rw [hys]
        exact hp s le_rfl (hxy ▸ hmem)
      · have hbi : (x, y) ∈ ⋃ i ∈ Set.Iic k, ⋃ n : ℕ, gBlock i n := by
          rcases hmod with hxe | hxo
          · rw [hxe]
            exact even_pair_mem_biUnion_gBlock (by omega)
          · rw [hxo]
            exact odd_pair_mem_biUnion_gBlock (by omega)
        simp only [mem_iUnion, mem_Iic, exists_prop] at hbi
        rcases hbi with ⟨i, hi, n, hbi⟩
        exact hp i (by omega) (mem_gSet_of_mem_gBlock hbi)
    refine ⟨(x, y - (y - s)), adj_snd_sub (by omega) (by omega) (by omega), ?_⟩
    rw [show y - (y - s) = s by omega]
    exact hmem
  · have hk_le : k + 2 ≤ s := by omega
    have hpow_rel : 2 ^ (s - k) = 2 ^ (s - k - 1) * 2 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    have hpow2 : 2 ≤ 2 ^ (s - k - 1) := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (s - k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    let target : ℕ := 2 ^ (s - k - 1) + k
    have hmem : (x, target) ∈ gSet s := by
      rcases hmod with hxe | hxo
      · refine mem_gSet_of_mem_gEven (mem_gEven_iff.mpr ⟨k, hk_lt, hxe, le_rfl, ?_⟩)
        dsimp only
        omega
      · refine mem_gSet_of_mem_gOdd (mem_gOdd_iff.mpr ⟨k, hk_lt, hxo, le_rfl, ?_⟩)
        dsimp only
        omega
    have hy_ge : 2 ^ (s - k) + k ≤ y := by
      by_contra hlt
      have hy_le : y ≤ 2 ^ (s - k) + k - 1 := by omega
      by_cases hyk : y ≤ k
      · have hbi : (x, y) ∈ ⋃ i ∈ Set.Iic k, ⋃ n : ℕ, gBlock i n := by
          rcases hmod with hxe | hxo
          · rw [hxe]
            exact even_pair_mem_biUnion_gBlock hyk
          · rw [hxo]
            exact odd_pair_mem_biUnion_gBlock hyk
        simp only [mem_iUnion, mem_Iic, exists_prop] at hbi
        rcases hbi with ⟨i, hi, n, hbi⟩
        exact hp i (by omega) (mem_gSet_of_mem_gBlock hbi)
      · by_cases hymid : y ≤ 2 ^ (s - k - 1) + k - 1
        · rcases hmod with hxe | hxo
          · have hbi := mem_biUnion_gEven_of_le hk_le (by omega) hymid
            rw [← hxe] at hbi
            simp only [mem_iUnion, mem_Icc, exists_prop] at hbi
            rcases hbi with ⟨i, hi, hbi⟩
            exact hp i (by omega) (mem_gSet_of_mem_gEven hbi)
          · have hbi := mem_biUnion_gOdd_of_le hk_le (by omega) hymid
            rw [← hxo] at hbi
            simp only [mem_iUnion, mem_Icc, exists_prop] at hbi
            rcases hbi with ⟨i, hi, hbi⟩
            exact hp i (by omega) (mem_gSet_of_mem_gOdd hbi)
        · rcases hmod with hxe | hxo
          · exact hp s le_rfl
              (mem_gSet_of_mem_gEven (mem_gEven_iff.mpr ⟨k, hk_lt, hxe, by omega, hy_le⟩))
          · exact hp s le_rfl
              (mem_gSet_of_mem_gOdd (mem_gOdd_iff.mpr ⟨k, hk_lt, hxo, by omega, hy_le⟩))
    have hadj : josephusNimDigraph.Adj (x, y) (x, y - (y - target)) := by
      refine adj_snd_sub (by omega) (by omega) ?_
      omega
    refine ⟨(x, y - (y - target)), hadj, ?_⟩
    rw [show y - (y - target) = target by omega]
    exact hmem

/-- Guarded natural-number boundary form of domination in the small-first-pile region: if `1 ≤ s`,
`p.1 ≤ 2 * s - 1`, and `p ∉ gSet i` for all `i ≤ s`, then `p` has a legal move into `gSet s`. -/
theorem exists_adj_mem_gSet_of_le_two_mul_sub_one {s : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s)
    (hp : ∀ i ≤ s, p ∉ gSet i) (hx : p.1 ≤ 2 * s - 1) :
    ∃ q : ℕ × ℕ, josephusNimDigraph.Adj p q ∧ q ∈ gSet s :=
  exists_adj_mem_gSet_of_lt_two_mul hp (by omega)

/-- Integer boundary form of domination in the small-first-pile region: if `(p.1 : ℤ) ≤ 2 * s - 1`
and `p ∉ gSet i` for all `i ≤ s`, then `p` has a legal move into `gSet s`. -/
theorem exists_adj_mem_gSet_of_int_le_two_mul_sub_one {s : ℕ} {p : ℕ × ℕ}
    (hp : ∀ i ≤ s, p ∉ gSet i) (hx : (p.1 : ℤ) ≤ 2 * (s : ℤ) - 1) :
    ∃ q : ℕ × ℕ, josephusNimDigraph.Adj p q ∧ q ∈ gSet s :=
  exists_adj_mem_gSet_of_lt_two_mul hp (by omega)

/-- Set-intersection form of domination in the region `p.1 < 2 * s`: if
`p ∉ ⋃ i ∈ Set.Iic s, gSet i` and `p.1 < 2 * s`, then `moveSet p ∩ gSet s` is nonempty. -/
theorem moveSet_inter_gSet_nonempty_of_lt_two_mul {s : ℕ} {p : ℕ × ℕ}
    (hp : p ∉ ⋃ i ∈ Set.Iic s, gSet i) (hx : p.1 < 2 * s) :
    (moveSet p ∩ gSet s).Nonempty := by
  have hp' : ∀ i ≤ s, p ∉ gSet i := fun i hi hmem ↦
    hp (mem_iUnion₂.mpr ⟨i, hi, hmem⟩)
  obtain ⟨q, hadj, hq⟩ := exists_adj_mem_gSet_of_lt_two_mul hp' hx
  exact ⟨q, josephusNimDigraph_adj_iff.mp hadj, hq⟩

/-- Guarded set-intersection form of domination for `1 ≤ s` and `p.1 ≤ 2 * s - 1`. -/
theorem moveSet_inter_gSet_nonempty_of_le_two_mul_sub_one {s : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s)
    (hp : p ∉ ⋃ i ∈ Set.Iic s, gSet i) (hx : p.1 ≤ 2 * s - 1) :
    (moveSet p ∩ gSet s).Nonempty :=
  moveSet_inter_gSet_nonempty_of_lt_two_mul hp (by omega)

/-! ### 4. The Grundy-set theorem and P/N-position characterizations -/

private lemma exists_adj_mem_gSet {s : ℕ} {p : ℕ × ℕ} (hp : ∀ i ≤ s, p ∉ gSet i) :
    ∃ q : ℕ × ℕ, josephusNimDigraph.Adj p q ∧ q ∈ gSet s := by
  by_cases hx : 2 * s ≤ p.1
  · exact exists_adj_mem_gSet_of_two_mul_le (hp s le_rfl) hx
  · exact exists_adj_mem_gSet_of_lt_two_mul hp (Nat.lt_of_not_le hx)

/-- Characterization of Grundy values by `gSet`: a position `p` belongs to `gSet s` if and only
if its Grundy value `grundyValue p` equals `s`. -/
theorem mem_gSet_iff_grundyValue_eq (s : ℕ) (p : ℕ × ℕ) : p ∈ gSet s ↔ grundyValue p = s := by
  induction s using Nat.strongRecOn generalizing p with
  | ind s ihs =>
    induction p using josephusNimDigraph_wellFounded_flip.induction with
    | h p ihp =>
      constructor
      · intro hps
        refine grundyValue_eq_iff.mpr ⟨fun q hpq hqs ↦ ?_, fun b hbs ↦ ?_⟩
        · exact not_mem_gSet_of_adj hps hpq ((ihp q hpq).mpr hqs)
        · have hnot : ∀ i ≤ b, p ∉ gSet i := fun i hib hpi ↦
            Set.disjoint_left.mp (gSet_disjoint (by omega : i ≠ s)) hpi hps
          obtain ⟨q, hpq, hqb⟩ := exists_adj_mem_gSet hnot
          exact ⟨q, hpq, (ihs b hbs q).mp hqb⟩
      · intro hgs
        by_contra hnot_s
        by_cases hprev : ∃ i < s, p ∈ gSet i
        · rcases hprev with ⟨i, his, hpi⟩
          have hgi : grundyValue p = i := (ihs i his p).mp hpi
          omega
        · push Not at hprev
          have hall : ∀ i ≤ s, p ∉ gSet i := by
            intro i hi
            rcases eq_or_lt_of_le hi with rfl | his
            · exact hnot_s
            · exact hprev i his
          obtain ⟨q, hpq, hqs⟩ := exists_adj_mem_gSet hall
          have hgq : grundyValue q = s := (ihp q hpq).mp hqs
          exact grundyValue_ne_of_adj hpq (hgq.trans hgs.symm)

/-- For every `s : ℕ`, `gSet s` equals the fiber `{ p : ℕ × ℕ | grundyValue p = s }`. -/
theorem gSet_eq_grundyValue_preimage (s : ℕ) : gSet s = { p : ℕ × ℕ | grundyValue p = s } := by
  ext p
  exact mem_gSet_iff_grundyValue_eq s p

/-- Every position `p : ℕ × ℕ` belongs to `gSet (grundyValue p)`. -/
theorem mem_gSet_grundyValue (p : ℕ × ℕ) : p ∈ gSet (grundyValue p) :=
  (mem_gSet_iff_grundyValue_eq (grundyValue p) p).mpr rfl

/-- The sets `gSet s` (`s : ℕ`) cover all positions `ℕ × ℕ`. -/
theorem iUnion_gSet_eq_univ : (⋃ s : ℕ, gSet s) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun p ↦ mem_iUnion.mpr ⟨grundyValue p, mem_gSet_grundyValue p⟩

/-- A position `p : ℕ × ℕ` is a P-position in `josephusNimDigraph` if and only if `p ∈ gSet 0`. -/
theorem isPPosition_iff_mem_gSet_zero (p : ℕ × ℕ) :
    josephusNimDigraph.IsPPosition josephusNimDigraph_wellFounded_flip p ↔ p ∈ gSet 0 := by
  rw [← grundyValue_eq_zero_iff_isPPosition, ← mem_gSet_iff_grundyValue_eq 0 p]

/-- A position `p : ℕ × ℕ` is a P-position in `josephusNimDigraph` if and only if `p ∈ gBlock 0 n`
for some `n : ℕ`. -/
theorem isPPosition_iff_exists_gBlock_zero (p : ℕ × ℕ) :
    josephusNimDigraph.IsPPosition josephusNimDigraph_wellFounded_flip p ↔
      ∃ n : ℕ, p ∈ gBlock 0 n := by
  rw [isPPosition_iff_mem_gSet_zero, mem_gSet_iff, gEven_zero, gOdd_zero]
  simp only [mem_empty_iff_false, or_self, or_false]

/-- A position `p : ℕ × ℕ` is an N-position in `josephusNimDigraph` if and only if
`p ∉ gSet 0`. -/
theorem isNPosition_iff_not_mem_gSet_zero (p : ℕ × ℕ) :
    josephusNimDigraph.IsNPosition josephusNimDigraph_wellFounded_flip p ↔ p ∉ gSet 0 := by
  rw [← grundyValue_pos_iff_isNPosition, Nat.pos_iff_ne_zero, ne_eq,
    ← mem_gSet_iff_grundyValue_eq 0 p]

end Papers.arxiv_2312_02477
