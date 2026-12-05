module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Shoei Takahashi, Aoi
   Murakami, Akito Tsujii, Hikaru Manabe, "Impartial and Partizan Restricted Chocolate Bar
   Games", arXiv:2308.06694 (v1), https://arxiv.org/abs/2308.06694. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06694.PartizanLemmas

import Mathlib.Tactic.IntervalCases

/-!
# Partizan Chocolate Bar Games: Main Outcome Classification Theorem

This module completes the classification of all positions in the Partizan Restricted Chocolate Bar
Game into the four Conway outcome classes `IsPPosition`, `IsNPosition`, `IsLPosition`, and
`IsRPosition` under standard Lean axioms:

1. **No move within `partizanP`**: proves that no legal Left or Right move from a position in
   `partizanP` can land in `partizanP` (`notMem_partizanP_of_leftStep`,
   `notMem_partizanP_of_rightStep`).
2. **Transition invariants for `partizanP`**: combines the four-way candidate partition with the
   exclusion of moves into `partizanP`, `partizanL` (for Left), and `partizanR` (for Right) to
   show that every Left move from `partizanP` enters `partizanR ∪ partizanN` (`lemmaforP_left`)
   and every Right move from `partizanP` enters `partizanL ∪ partizanN` (`lemmaforP_right`).
3. **Winning-move existence from `partizanN`**: proves that from every position in `partizanN`,
   Left has a legal move into `partizanP ∪ partizanL` (`lemmaforN_left`) and Right has a legal
   move into `partizanP ∪ partizanR` (`lemmaforN_right`).
4. **Main outcome classification theorem and Section 4 figure benchmarks**: proves by strong
   induction on `PartizanChocoBar.size` that `partizanP`, `partizanN`, `partizanL`, and
   `partizanR` coincide with `IsPPosition`, `IsNPosition`, `IsLPosition`, and `IsRPosition`
   (`mem_partizanP_iff_isPPosition`, `mem_partizanN_iff_isNPosition`,
   `mem_partizanL_iff_isLPosition`, `mem_partizanR_iff_isRPosition`), and verifies all
   twelve Section 4 figure positions (`partizan_figures_benchmark`).

## Main declarations

- `notMem_partizanP_of_leftStep`, `notMem_partizanP_of_rightStep`: no legal move stays in
  `partizanP`.
- `lemmaforP_left`, `lemmaforP_right`: one-step transition invariants out of `partizanP`.
- `lemmaforN_left`, `lemmaforN_right`: existence of moves into `partizanP ∪ partizanL` and
  `partizanP ∪ partizanR` from `partizanN`.
- `partizan_classification_aux`, `mem_partizanP_iff_isPPosition`, `mem_partizanN_iff_isNPosition`,
  `mem_partizanL_iff_isLPosition`, `mem_partizanR_iff_isRPosition`: exact equivalence between
  the closed-form candidate sets and the Conway pre-game outcome classes.
- `partizan_figures_benchmark`: outcome-class verification for all Section 4 figure examples.

## Source correspondence

- Section `partizan1` (`main.tex`):
  - `frompton` -> `notMem_partizanP_of_leftStep`, `notMem_partizanP_of_rightStep`
  - `lemmaforP` -> `lemmaforP_left`, `lemmaforP_right`
  - `lemmaforN` -> `lemmaforN_left`, `lemmaforN_right`
  - Main Section 4 classification theorem -> `partizan_classification_aux`,
    `mem_partizanP_iff_isPPosition`, `mem_partizanN_iff_isNPosition`,
    `mem_partizanL_iff_isLPosition`, `mem_partizanR_iff_isRPosition`
  - Figures `bwchocolate1`, `bwchocolate2`, `1by5`, `5by1`, `1by1`, `parp` ->
    `partizan_figures_benchmark`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_06694

/-! ### 1. Arithmetic and cut-step helpers -/

private theorem two_pow_mul_odd_inj {s₁ k₁ s₂ k₂ : ℕ}
    (hk₁ : Odd k₁) (hk₂ : Odd k₂)
    (h : 2 ^ s₁ * k₁ = 2 ^ s₂ * k₂) : s₁ = s₂ ∧ k₁ = k₂ := by
  induction s₁ generalizing s₂ with
  | zero =>
    rcases s₂ with _ | s₂
    · rw [pow_zero, one_mul, one_mul] at h
      exact ⟨rfl, h⟩
    · obtain ⟨m, rfl⟩ := hk₁
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ s₁ ih =>
    rcases s₂ with _ | s₂
    · obtain ⟨m, rfl⟩ := hk₂
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    · rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
      obtain ⟨rfl, rfl⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide) h)
      exact ⟨rfl, rfl⟩

private theorem lt_two_pow_self_aux (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    omega

private theorem exists_dyadic_interval {a z : ℕ} (ha : 1 ≤ a) (haz : a ≤ z)
    (hne : ¬ ∃ k : ℕ, z = 2 ^ k * a) :
    ∃ k : ℕ, 2 ^ k * a < z ∧ z < 2 ^ (k + 1) * a := by
  have hbound : ∀ m z : ℕ, a ≤ z → (¬ ∃ k : ℕ, z = 2 ^ k * a) →
      z < 2 ^ m * a → ∃ k : ℕ, 2 ^ k * a < z ∧ z < 2 ^ (k + 1) * a := by
    intro m
    induction m with
    | zero =>
      intro z haz _ hz
      rw [pow_zero, one_mul] at hz
      omega
    | succ m ih =>
      intro z haz hne hz
      rcases lt_trichotomy z (2 ^ m * a) with hlt | heq | hgt
      · exact ih z haz hne hlt
      · exact False.elim (hne ⟨m, heq⟩)
      · exact ⟨m, hgt, hz⟩
  have hzlt : z < 2 ^ z * a := by
    calc z < 2 ^ z := lt_two_pow_self_aux z
      _ = 2 ^ z * 1 := (Nat.mul_one (2 ^ z)).symm
      _ ≤ 2 ^ z * a := Nat.mul_le_mul_left (2 ^ z) ha
  exact hbound z z haz hne hzlt

private theorem not_lt_of_two_pow_mul (n n' c : ℕ)
    (hlt : 2 ^ n' * c < 2 ^ n * c) (h2 : 2 ^ n * c < 2 * (2 ^ n' * c)) : False := by
  have hpow : 2 ^ n' < 2 ^ n := Nat.lt_of_mul_lt_mul_right hlt
  have hn : n' < n := (Nat.pow_lt_pow_iff_right (by decide)).mp hpow
  have hle : 2 ^ (n' + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hmul : 2 ^ (n' + 1) * c ≤ 2 ^ n * c := Nat.mul_le_mul_right c hle
  rw [pow_succ', mul_assoc] at hmul
  omega

private theorem exists_leftStep_horiz {x y : ℕ} (x₁ : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hx₁ : 1 ≤ x₁)
    (s : Bool) (hx₁x : x₁ < x) (hle : x - x₁ ≤ x₁) :
    ∃ t : Bool, LeftStep (.bar x y hx hy s) (.bar x₁ y hx₁ hy t) := by
  set P₁ : PartizanChocoBar := .bar x₁ y hx₁ hy s
  set P₂ : PartizanChocoBar :=
    .bar (x - x₁) y (Nat.sub_pos_of_lt hx₁x) hy (xor s (decide (Odd x₁)))
  have hcut : HasCut (.bar x y hx hy s) P₁ P₂ := HasCut.horiz x y hx hy s x₁ hx₁ hx₁x
  rcases eq_or_lt_of_le hle with heq | hlt
  · rcases le_total P₂.blackCount P₁.blackCount with h21 | h12
    · exact ⟨s, LeftStep.eatSecond hcut h21⟩
    · refine ⟨xor s (decide (Odd x₁)), ?_⟩
      have hbar : P₂ = .bar x₁ y hx₁ hy (xor s (decide (Odd x₁))) := bar_ext heq rfl rfl
      rw [← hbar]
      exact LeftStep.eatFirst hcut h12
  · refine ⟨s, LeftStep.eatSecond hcut ?_⟩
    rcases le_or_gt 2 y with hy2 | hy1
    · exact Nat.le_of_lt (blackCount_lt_of_lt (Nat.sub_pos_of_lt hx₁x) hy hy2 hlt hx₁ s _)
    · have hy_eq : y = 1 := by omega
      subst hy_eq
      simp only [P₂, blackCount_bar, mul_one]
      cases s <;> cases xor _ (decide (Odd x₁)) <;> simp <;> omega

private theorem exists_leftStep_vert {x y : ℕ} (y₁ : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hy₁ : 1 ≤ y₁)
    (s : Bool) (hy₁y : y₁ < y) (hle : y - y₁ ≤ y₁) :
    ∃ t : Bool, LeftStep (.bar x y hx hy s) (.bar x y₁ hx hy₁ t) := by
  obtain ⟨t, hstep⟩ := exists_leftStep_horiz y₁ hy hx hy₁ s hy₁y hle
  refine ⟨t, ?_⟩
  rw [← transpose_bar y x hy hx s, leftStep_transpose_iff, transpose_bar]
  exact hstep

/-! ### 2. Lemma `frompton`: no move stays in `partizanP` -/

private theorem notMem_partizanP_of_height_lt {x x' y : ℕ}
    {hx : 1 ≤ x} {hx' : 1 ≤ x'} {hy : 1 ≤ y} {s s' : Bool}
    (hy2 : 2 ≤ y) (hx'lt : x' < x) (hx2lt : x + 1 < 2 * (x' + 1))
    (hp : PartizanChocoBar.bar x y hx hy s ∈ partizanP)
    (hq : PartizanChocoBar.bar x' y hx' hy s' ∈ partizanP) : False := by
  rw [bar_mem_partizanP_iff] at hp hq
  rcases hp with ⟨n, m, c, hx_eq, hy_eq⟩ | ⟨n, m, hx_eq, hy_eq⟩ | ⟨n, m, hx_eq, hy_eq⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rcases hq with ⟨n', m', c', hx'_eq, hy'_eq⟩ | ⟨n', m', _, hy'_eq⟩ | ⟨n', m', _, hy'_eq⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hy_mul : 2 ^ m * (2 * c + 5) = 2 ^ m' * (2 * c' + 5) := by
        have h1 : 1 ≤ 2 ^ m * (2 * c + 5) := Nat.mul_pos (Nat.two_pow_pos m) (by omega)
        have h2 : 1 ≤ 2 ^ m' * (2 * c' + 5) := Nat.mul_pos (Nat.two_pow_pos m') (by omega)
        omega
      obtain ⟨_, hc_eq⟩ := two_pow_mul_odd_inj ⟨c + 2, by omega⟩ ⟨c' + 2, by omega⟩ hy_mul
      have hc' : c' = c := by omega
      have hx'_eq' : x' = 2 ^ n' * (2 * c + 5) - 1 := hc' ▸ hx'_eq
      have h1 : 1 ≤ 2 ^ n * (2 * c + 5) := Nat.mul_pos (Nat.two_pow_pos n) (by omega)
      have h2 : 1 ≤ 2 ^ n' * (2 * c + 5) := Nat.mul_pos (Nat.two_pow_pos n') (by omega)
      exact not_lt_of_two_pow_mul n n' (2 * c + 5) (by omega) (by omega)
    · have hy_mul : 2 ^ m * (2 * c + 5) = 2 ^ (m' + 2) * 1 := by
        have hpow : 2 ^ (m' + 2) * 1 = 2 ^ m' * 4 := by
          rw [pow_add]
          norm_num
        have h1 : 1 ≤ 2 ^ m * (2 * c + 5) := Nat.mul_pos (Nat.two_pow_pos m) (by omega)
        have h2 : 1 ≤ 2 ^ m' * 4 := Nat.mul_pos (Nat.two_pow_pos m') (by decide)
        omega
      obtain ⟨_, hodd⟩ := two_pow_mul_odd_inj ⟨c + 2, by omega⟩ ⟨0, rfl⟩ hy_mul
      omega
    · have hy_mul : 2 ^ m * (2 * c + 5) = 2 ^ m' * 3 := by
        have h1 : 1 ≤ 2 ^ m * (2 * c + 5) := Nat.mul_pos (Nat.two_pow_pos m) (by omega)
        have h2 : 1 ≤ 2 ^ m' * 3 := Nat.mul_pos (Nat.two_pow_pos m') (by decide)
        omega
      obtain ⟨_, hodd⟩ := two_pow_mul_odd_inj ⟨c + 2, by omega⟩ ⟨1, rfl⟩ hy_mul
      omega
    · have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 5 ≤ 2 ^ m * (2 * c + 5) := Nat.mul_le_mul h1 (by omega : 5 ≤ 2 * c + 5)
      omega
    · omega
  · rcases hq with ⟨n', m', c', _, hy'_eq⟩ | ⟨n', m', hx'_eq, _⟩ | ⟨n', m', _, hy'_eq⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hy_mul : 2 ^ (m + 2) * 1 = 2 ^ m' * (2 * c' + 5) := by
        have hpow : 2 ^ (m + 2) * 1 = 2 ^ m * 4 := by
          rw [pow_add]
          norm_num
        have h1 : 1 ≤ 2 ^ m * 4 := Nat.mul_pos (Nat.two_pow_pos m) (by decide)
        have h2 : 1 ≤ 2 ^ m' * (2 * c' + 5) := Nat.mul_pos (Nat.two_pow_pos m') (by omega)
        omega
      obtain ⟨_, hodd⟩ := two_pow_mul_odd_inj ⟨0, rfl⟩ ⟨c' + 2, by omega⟩ hy_mul
      omega
    · have h1 : 1 ≤ 2 ^ n * 3 := Nat.mul_pos (Nat.two_pow_pos n) (by decide)
      have h2 : 1 ≤ 2 ^ n' * 3 := Nat.mul_pos (Nat.two_pow_pos n') (by decide)
      exact not_lt_of_two_pow_mul n n' 3 (by omega) (by omega)
    · have hy_mul : 2 ^ (m + 2) * 1 = 2 ^ m' * 3 := by
        have hpow : 2 ^ (m + 2) * 1 = 2 ^ m * 4 := by
          rw [pow_add]
          norm_num
        have h1 : 1 ≤ 2 ^ m * 4 := Nat.mul_pos (Nat.two_pow_pos m) (by decide)
        have h2 : 1 ≤ 2 ^ m' * 3 := Nat.mul_pos (Nat.two_pow_pos m') (by decide)
        omega
      obtain ⟨_, hodd⟩ := two_pow_mul_odd_inj ⟨0, rfl⟩ ⟨1, rfl⟩ hy_mul
      omega
    · have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    · omega
  · rcases hq with ⟨n', m', c', _, hy'_eq⟩ | ⟨n', m', _, hy'_eq⟩ | ⟨n', m', hx'_eq, _⟩ |
        ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · have hy_mul : 2 ^ m * 3 = 2 ^ m' * (2 * c' + 5) := by
        have h1 : 1 ≤ 2 ^ m * 3 := Nat.mul_pos (Nat.two_pow_pos m) (by decide)
        have h2 : 1 ≤ 2 ^ m' * (2 * c' + 5) := Nat.mul_pos (Nat.two_pow_pos m') (by omega)
        omega
      obtain ⟨_, hodd⟩ := two_pow_mul_odd_inj ⟨1, rfl⟩ ⟨c' + 2, by omega⟩ hy_mul
      omega
    · have hy_mul : 2 ^ m * 3 = 2 ^ (m' + 2) * 1 := by
        have hpow : 2 ^ (m' + 2) * 1 = 2 ^ m' * 4 := by
          rw [pow_add]
          norm_num
        have h1 : 1 ≤ 2 ^ m * 3 := Nat.mul_pos (Nat.two_pow_pos m) (by decide)
        have h2 : 1 ≤ 2 ^ m' * 4 := Nat.mul_pos (Nat.two_pow_pos m') (by decide)
        omega
      obtain ⟨_, hodd⟩ := two_pow_mul_odd_inj ⟨1, rfl⟩ ⟨0, rfl⟩ hy_mul
      omega
    · have h1 : 1 ≤ 2 ^ n * 4 := Nat.mul_pos (Nat.two_pow_pos n) (by decide)
      have h2 : 1 ≤ 2 ^ n' * 4 := Nat.mul_pos (Nat.two_pow_pos n') (by decide)
      exact not_lt_of_two_pow_mul n n' 4 (by omega) (by omega)
    · have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    · omega
  · omega
  · omega

private theorem notMem_partizanP_of_horiz_step {x y a : ℕ}
    {hx : 1 ≤ x} {hy : 1 ≤ y} {ha : 1 ≤ a} (hax : a < x) {s : Bool}
    (hy2 : 2 ≤ y) (hp : PartizanChocoBar.bar x y hx hy s ∈ partizanP)
    {q : PartizanChocoBar}
    (hq : ((PartizanChocoBar.bar a y ha hy s).size ≤
        (PartizanChocoBar.bar (x - a) y (Nat.sub_pos_of_lt hax) hy
          (xor s (decide (Odd a)))).size ∧
        q = .bar (x - a) y (Nat.sub_pos_of_lt hax) hy (xor s (decide (Odd a)))) ∨
      ((PartizanChocoBar.bar (x - a) y (Nat.sub_pos_of_lt hax) hy
          (xor s (decide (Odd a)))).size ≤
        (PartizanChocoBar.bar a y ha hy s).size ∧
        q = .bar a y ha hy s)) :
    q ∉ partizanP := by
  intro hqP
  rcases hq with ⟨hsz, rfl⟩ | ⟨hsz, rfl⟩
  · simp only [size_bar] at hsz
    have hle : a ≤ x - a := Nat.le_of_mul_le_mul_right hsz hy
    exact notMem_partizanP_of_height_lt hy2 (by omega) (by omega) hp hqP
  · simp only [size_bar] at hsz
    have hle : x - a ≤ a := Nat.le_of_mul_le_mul_right hsz hy
    exact notMem_partizanP_of_height_lt hy2 hax (by omega) hp hqP

/-- No legal Left move from a position in `partizanP` can lead to a position in `partizanP`. -/
theorem notMem_partizanP_of_leftStep :
    ∀ {p q : PartizanChocoBar}, p ∈ partizanP → LeftStep p q → q ∉ partizanP := by
  intro p q hp hstep
  cases p with
  | empty =>
    exact False.elim (leftStep_empty_iff.mp hstep)
  | bar x y hx hy s =>
    rcases ge_two_or_small_of_mem_partizanP hp with ⟨hx2, hy2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [leftStep_bar_of_ge_two hx2 hy2 q] at hstep
      rcases hstep with ⟨P₁, P₂, hcut, hmove⟩
      have hsz : (P₁.size ≤ P₂.size ∧ q = P₂) ∨ (P₂.size ≤ P₁.size ∧ q = P₁) := by
        rcases hmove with ⟨hlt, hq⟩ | ⟨hlt, hq⟩ | ⟨heq, ⟨_, hq⟩ | ⟨_, hq⟩⟩
        · exact Or.inl ⟨Nat.le_of_lt hlt, hq⟩
        · exact Or.inr ⟨Nat.le_of_lt hlt, hq⟩
        · exact Or.inl ⟨Nat.le_of_eq heq, hq⟩
        · exact Or.inr ⟨Nat.le_of_eq heq.symm, hq⟩
      cases hcut with
      | horiz _ _ _ _ _ a ha hax =>
        exact notMem_partizanP_of_horiz_step hax hy2 hp hsz
      | vert _ _ _ _ _ c hc hcy =>
        intro hqP
        have hpt : PartizanChocoBar.bar y x hy hx s ∈ partizanP :=
          transpose_bar x y hx hy s ▸ transpose_mem_partizanP_iff.mpr hp
        have hqt : q.transpose ∈ partizanP := transpose_mem_partizanP_iff.mpr hqP
        have hszt :
            ((PartizanChocoBar.bar c x hc hx s).size ≤
              (PartizanChocoBar.bar (y - c) x (Nat.sub_pos_of_lt hcy) hx
                (xor s (decide (Odd c)))).size ∧
              q.transpose = .bar (y - c) x (Nat.sub_pos_of_lt hcy) hx
                (xor s (decide (Odd c)))) ∨
            ((PartizanChocoBar.bar (y - c) x (Nat.sub_pos_of_lt hcy) hx
                (xor s (decide (Odd c)))).size ≤
              (PartizanChocoBar.bar c x hc hx s).size ∧
              q.transpose = .bar c x hc hx s) := by
          rcases hsz with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
          · simp only [size_bar] at hle ⊢
            exact Or.inl ⟨by rw [Nat.mul_comm c x, Nat.mul_comm (y - c) x]; exact hle,
              transpose_bar _ _ _ _ _⟩
          · simp only [size_bar] at hle ⊢
            exact Or.inr ⟨by rw [Nat.mul_comm c x, Nat.mul_comm (y - c) x]; exact hle,
              transpose_bar _ _ _ _ _⟩
        exact notMem_partizanP_of_horiz_step hcy hx2 hpt hszt hqt
    · have hne : PartizanChocoBar.bar 1 2 hx hy s ≠ .bar 1 1 le_rfl le_rfl false :=
        bar_ne_one_one_of_ne (Or.inr (by decide))
      rw [leftStep_bar_iff_of_ne hne] at hstep
      rcases hstep with ⟨P₁, P₂, hcut, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
        cases hcut with
        | horiz _ _ _ _ _ a ha hax => omega
        | vert _ _ _ _ _ c hc hcy =>
          have hc1 : c = 1 := by omega
          have hy1 : 2 - c = 1 := by omega
          intro hqP
          rcases ge_two_or_small_of_mem_partizanP hqP with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · have hne : PartizanChocoBar.bar 2 1 hx hy s ≠ .bar 1 1 le_rfl le_rfl false :=
        bar_ne_one_one_of_ne (Or.inl (by decide))
      rw [leftStep_bar_iff_of_ne hne] at hstep
      rcases hstep with ⟨P₁, P₂, hcut, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
        cases hcut with
        | horiz _ _ _ _ _ a ha hax =>
          have ha1 : a = 1 := by omega
          have hx1 : 2 - a = 1 := by omega
          intro hqP
          rcases ge_two_or_small_of_mem_partizanP hqP with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
        | vert _ _ _ _ _ c hc hcy => omega

/-- No legal Right move from a position in `partizanP` can lead to a position in `partizanP`. -/
theorem notMem_partizanP_of_rightStep :
    ∀ {p q : PartizanChocoBar}, p ∈ partizanP → RightStep p q → q ∉ partizanP := by
  intro p q hp hstep hq
  have hpf : p.flipColor ∈ partizanP := flipColor_mem_partizanP_iff.mpr hp
  have hqf : q.flipColor ∈ partizanP := flipColor_mem_partizanP_iff.mpr hq
  have hstep' : LeftStep p.flipColor q.flipColor :=
    leftStep_flipColor_iff.mpr (by simpa using hstep)
  exact notMem_partizanP_of_leftStep hpf hstep' hqf

/-! ### 3. Lemma `lemmaforP`: transition invariants out of `partizanP` -/

private theorem not_leftStep_partizanP_one_one_false {p : PartizanChocoBar}
    (hp : p ∈ partizanP) {hx hy : 1 ≤ 1}
    (hstep : LeftStep p (.bar 1 1 hx hy false)) : False := by
  cases p with
  | empty =>
    exact leftStep_empty_iff.mp hstep
  | bar x y hx' hy' s =>
    rcases ge_two_or_small_of_mem_partizanP hp with ⟨hx2, hy2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [leftStep_bar_of_ge_two hx2 hy2] at hstep
      rcases hstep with ⟨P₁, P₂, hcut, hmove⟩
      have hq : PartizanChocoBar.bar 1 1 hx hy false = P₂ ∨
          PartizanChocoBar.bar 1 1 hx hy false = P₁ := by
        rcases hmove with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, ⟨_, hq⟩ | ⟨_, hq⟩⟩ <;>
          first | exact Or.inl hq | exact Or.inr hq
      cases hcut with
      | horiz _ _ _ _ _ a ha hax =>
        rcases hq with hq | hq <;>
          obtain ⟨_, hy1, _⟩ := PartizanChocoBar.bar.inj hq <;>
          omega
      | vert _ _ _ _ _ c hc hcy =>
        rcases hq with hq | hq <;>
          obtain ⟨hx1, _, _⟩ := PartizanChocoBar.bar.inj hq <;>
          omega
    · have hne : PartizanChocoBar.bar 1 2 hx' hy' s ≠ .bar 1 1 le_rfl le_rfl false :=
        bar_ne_one_one_of_ne (Or.inr (by decide))
      rw [leftStep_bar_iff_of_ne hne] at hstep
      rcases hstep with ⟨P₁, P₂, hcut, hmove⟩
      cases hcut with
      | horiz _ _ _ _ _ a ha hax => omega
      | vert _ _ _ _ _ c hc hcy =>
        have hc1 : c = 1 := by omega
        subst hc1
        cases s with
        | false =>
          rcases hmove with ⟨_, hq⟩ | ⟨hle, hq⟩
          · obtain ⟨_, _, hs⟩ := PartizanChocoBar.bar.inj hq
            simp at hs
          · simp at hle
        | true =>
          rcases hmove with ⟨hle, hq⟩ | ⟨_, hq⟩
          · simp at hle
          · obtain ⟨_, _, hs⟩ := PartizanChocoBar.bar.inj hq
            simp at hs
    · have hstep' : LeftStep (.bar 1 2 hy' hx' s) (.bar 1 1 hy hx false) := by
        rw [← transpose_bar 2 1 hx' hy' s, leftStep_transpose_iff, transpose_bar]
        exact hstep
      have hne : PartizanChocoBar.bar 1 2 hy' hx' s ≠ .bar 1 1 le_rfl le_rfl false :=
        bar_ne_one_one_of_ne (Or.inr (by decide))
      rw [leftStep_bar_iff_of_ne hne] at hstep'
      rcases hstep' with ⟨P₁, P₂, hcut, hmove⟩
      cases hcut with
      | horiz _ _ _ _ _ a ha hax => omega
      | vert _ _ _ _ _ c hc hcy =>
        have hc1 : c = 1 := by omega
        subst hc1
        cases s with
        | false =>
          rcases hmove with ⟨_, hq⟩ | ⟨hle, hq⟩
          · obtain ⟨_, _, hs⟩ := PartizanChocoBar.bar.inj hq
            simp at hs
          · simp at hle
        | true =>
          rcases hmove with ⟨hle, hq⟩ | ⟨_, hq⟩
          · simp at hle
          · obtain ⟨_, _, hs⟩ := PartizanChocoBar.bar.inj hq
            simp at hs

private theorem not_leftStep_partizanP_partizanL1 {p q : PartizanChocoBar}
    (hp : p ∈ partizanP) (hq : q ∈ partizanL1) (hstep : LeftStep p q) : False := by
  rcases hq with ⟨x', hx', hy', rfl, k, rfl⟩
  have hy1 : hy' = le_rfl := rfl
  subst hy1
  cases p with
  | empty =>
    exact leftStep_empty_iff.mp hstep
  | bar x y hx hy s =>
    rcases ge_two_or_small_of_mem_partizanP hp with ⟨hx2, hy2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [leftStep_bar_of_ge_two hx2 hy2] at hstep
      rcases hstep with ⟨P₁, P₂, hcut, hmove⟩
      cases hcut with
      | horiz _ _ _ _ _ a ha hax =>
        rcases hmove with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, ⟨_, hq⟩ | ⟨_, hq⟩⟩ <;>
          obtain ⟨_, hy_eq, _⟩ := PartizanChocoBar.bar.inj hq <;>
          omega
      | vert _ _ _ _ _ c hc hcy =>
        rcases hmove with ⟨hlt, hq⟩ | ⟨hlt, hq⟩ | ⟨heq, ⟨hle, hq⟩ | ⟨hle, hq⟩⟩
        · obtain ⟨_, hy_eq, _⟩ := PartizanChocoBar.bar.inj hq
          simp only [size_bar] at hlt
          have hlt' : c < y - c := Nat.lt_of_mul_lt_mul_left hlt
          omega
        · obtain ⟨_, hc_eq, _⟩ := PartizanChocoBar.bar.inj hq
          simp only [size_bar] at hlt
          have hlt' : y - c < c := Nat.lt_of_mul_lt_mul_left hlt
          omega
        · obtain ⟨hx_eq, hy_eq, hs_eq⟩ := PartizanChocoBar.bar.inj hq
          subst hx_eq
          simp only [size_bar] at heq
          have hc_eq : c = y - c := Nat.eq_of_mul_eq_mul_left (by omega) heq
          have hc1 : c = 1 := by omega
          have hy2' : y = 2 := by omega
          subst hc1 hy2'
          cases s with
          | false => simp at hs_eq
          | true =>
            simp only [blackCount_bar, mul_one] at hle
            simp at hle
            omega
        · obtain ⟨hx_eq, hc_eq, hs_eq⟩ := PartizanChocoBar.bar.inj hq
          subst hx_eq hc_eq
          simp only [size_bar] at heq
          have hy_eq : 1 = y - 1 := Nat.eq_of_mul_eq_mul_left (by omega) heq
          have hy2' : y = 2 := by omega
          subst hy2'
          cases s with
          | false =>
            simp only [blackCount_bar, mul_one] at hle
            simp at hle
            omega
          | true => simp at hs_eq
    · have hsz := size_lt_of_leftStep hstep
      simp only [size_bar] at hsz
      omega
    · have hsz := size_lt_of_leftStep hstep
      simp only [size_bar] at hsz
      omega

/-- Every legal Left move from a position in `partizanP` leads to a position in
`partizanR ∪ partizanN`. -/
theorem lemmaforP_left :
    ∀ p ∈ partizanP, ∀ q, LeftStep p q → q ∈ partizanR ∨ q ∈ partizanN := by
  intro p hp q hstep
  rcases partizan_partition q with hqP | hqN | hqL | hqR
  · exact False.elim (notMem_partizanP_of_leftStep hp hstep hqP)
  · exact Or.inr hqN
  · exfalso
    rcases hqL with (hqL1 | hqL2) | ⟨hx', hy', rfl⟩
    · exact not_leftStep_partizanP_partizanL1 hp hqL1 hstep
    · have hpt : p.transpose ∈ partizanP := transpose_mem_partizanP_iff.mpr hp
      have hqt : q.transpose ∈ partizanL1 := transpose_mem_partizanL1_iff.mpr hqL2
      have hstept : LeftStep p.transpose q.transpose :=
        leftStep_transpose_iff.mpr (by simpa using hstep)
      exact not_leftStep_partizanP_partizanL1 hpt hqt hstept
    · exact not_leftStep_partizanP_one_one_false hp hstep
  · exact Or.inl hqR

/-- Every legal Right move from a position in `partizanP` leads to a position in
`partizanL ∪ partizanN`. -/
theorem lemmaforP_right :
    ∀ p ∈ partizanP, ∀ q, RightStep p q → q ∈ partizanL ∨ q ∈ partizanN := by
  intro p hp q hstep
  have hpf : p.flipColor ∈ partizanP := flipColor_mem_partizanP_iff.mpr hp
  have hstep' : LeftStep p.flipColor q.flipColor :=
    leftStep_flipColor_iff.mpr (by simpa using hstep)
  have hmem := lemmaforP_left p.flipColor hpf q.flipColor hstep'
  simpa [flipColor_mem_partizanL_iff, flipColor_mem_partizanN_iff] using hmem

/-! ### 4. Lemma `lemmaforN`: existence of good moves from `partizanN` -/

private theorem two_pow_mul_odd_ge_five_mem_L_or_R {n c : ℕ} (hn : 1 ≤ n)
    (hx : 1 ≤ 2 ^ n * (2 * c + 5) - 1) (hy : 1 ≤ 1) (s : Bool) :
    PartizanChocoBar.bar (2 ^ n * (2 * c + 5) - 1) 1 hx hy s ∈ partizanL ∨
      PartizanChocoBar.bar (2 ^ n * (2 * c + 5) - 1) 1 hx hy s ∈ partizanR := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ n' := Nat.one_le_two_pow
  have h5 : 5 ≤ 2 ^ n' * (2 * c + 5) := Nat.mul_le_mul h1 (by omega : 5 ≤ 2 * c + 5)
  have hpow : 2 ^ (n' + 1) * (2 * c + 5) = 2 * (2 ^ n' * (2 * c + 5)) := by
    rw [pow_succ', mul_assoc]
  set m := 2 ^ n' * (2 * c + 5) - 3
  have hm_eq : 2 ^ (n' + 1) * (2 * c + 5) - 1 = 2 * m + 5 := by omega
  have hy1 : hy = le_rfl := rfl
  subst hy1
  cases s with
  | false =>
    exact Or.inl (bar_mem_partizanL_iff.mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, m, hm_eq⟩)⟩)
  | true =>
    exact Or.inr (bar_mem_partizanR_iff.mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, m, hm_eq⟩)⟩)

private theorem two_pow_mul_four_ge_two_mem_L_or_R {n : ℕ} (hn : 1 ≤ n)
    (hx : 1 ≤ 2 ^ n * 4 - 1) (hy : 1 ≤ 1) (s : Bool) :
    PartizanChocoBar.bar (2 ^ n * 4 - 1) 1 hx hy s ∈ partizanL ∨
      PartizanChocoBar.bar (2 ^ n * 4 - 1) 1 hx hy s ∈ partizanR := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ n' := Nat.one_le_two_pow
  have h4 : 4 ≤ 2 ^ n' * 4 := by omega
  have hpow : 2 ^ (n' + 1) * 4 = 2 * (2 ^ n' * 4) := by
    rw [pow_succ', mul_assoc]
  set m := 2 ^ n' * 4 - 3
  have hm_eq : 2 ^ (n' + 1) * 4 - 1 = 2 * m + 5 := by omega
  have hy1 : hy = le_rfl := rfl
  subst hy1
  cases s with
  | false =>
    exact Or.inl (bar_mem_partizanL_iff.mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, m, hm_eq⟩)⟩)
  | true =>
    exact Or.inr (bar_mem_partizanR_iff.mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, m, hm_eq⟩)⟩)

private theorem two_pow_mul_three_ge_two_mem_L_or_R {n : ℕ} (hn : 1 ≤ n)
    (hx : 1 ≤ 2 ^ n * 3 - 1) (hy : 1 ≤ 1) (s : Bool) :
    PartizanChocoBar.bar (2 ^ n * 3 - 1) 1 hx hy s ∈ partizanL ∨
      PartizanChocoBar.bar (2 ^ n * 3 - 1) 1 hx hy s ∈ partizanR := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ n' := Nat.one_le_two_pow
  have h3 : 3 ≤ 2 ^ n' * 3 := by omega
  have hpow : 2 ^ (n' + 1) * 3 = 2 * (2 ^ n' * 3) := by
    rw [pow_succ', mul_assoc]
  set m := 2 ^ n' * 3 - 3
  have hm_eq : 2 ^ (n' + 1) * 3 - 1 = 2 * m + 5 := by omega
  have hy1 : hy = le_rfl := rfl
  subst hy1
  cases s with
  | false =>
    exact Or.inl (bar_mem_partizanL_iff.mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, m, hm_eq⟩)⟩)
  | true =>
    exact Or.inr (bar_mem_partizanR_iff.mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, m, hm_eq⟩)⟩)

private theorem leftStep_two_mul_add_six_one (m : ℕ) (hx : 1 ≤ 2 * m + 6) (hy : 1 ≤ 1)
    (s : Bool) :
    ∃ q, LeftStep (.bar (2 * m + 6) 1 hx hy s) q ∧ (q ∈ partizanP ∨ q ∈ partizanL) := by
  have hy1 : hy = le_rfl := rfl
  subst hy1
  have hq : 1 ≤ 2 * m + 5 := by omega
  refine ⟨.bar (2 * m + 5) 1 hq le_rfl false, ?_,
    Or.inr (bar_mem_partizanL_iff.mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, m, rfl⟩)⟩)⟩
  cases s with
  | false =>
    let hcut := HasCut.horiz (2 * m + 6) 1 hx le_rfl false (2 * m + 5) hq (by omega)
    refine LeftStep.eatSecond hcut ?_
    have hsub : 2 * m + 6 - (2 * m + 5) = 1 := by omega
    have hodd : decide (Odd (2 * m + 5)) = true := decide_eq_true ⟨m + 2, by omega⟩
    simp only [blackCount_bar, mul_one, Bool.false_xor, hsub, hodd]
    simp
    omega
  | true =>
    let hcut := HasCut.horiz (2 * m + 6) 1 hx le_rfl true 1 le_rfl (by omega)
    have hsub : 2 * m + 6 - 1 = 2 * m + 5 := by omega
    have hxor : xor true (decide (Odd 1)) = false := by decide
    have hbar : PartizanChocoBar.bar (2 * m + 6 - 1) 1 (Nat.sub_pos_of_lt (by omega)) le_rfl
        (xor true (decide (Odd 1))) = .bar (2 * m + 5) 1 hq le_rfl false :=
      bar_ext hsub rfl hxor
    rw [← hbar]
    refine LeftStep.eatFirst hcut ?_
    simp only [blackCount_bar, mul_one, hsub, hxor]
    simp
    omega

private theorem leftStep_one_two_mul_add_six (m : ℕ) (hx : 1 ≤ 1) (hy : 1 ≤ 2 * m + 6)
    (s : Bool) :
    ∃ q, LeftStep (.bar 1 (2 * m + 6) hx hy s) q ∧ (q ∈ partizanP ∨ q ∈ partizanL) := by
  obtain ⟨q, hstep, hmem⟩ := leftStep_two_mul_add_six_one m hy hx s
  refine ⟨q.transpose, leftStep_transpose_iff.mp (by simpa [transpose_bar] using hstep), ?_⟩
  simpa [transpose_mem_partizanP_iff, transpose_mem_partizanL_iff] using hmem

private theorem lemmaforN_left_row_one {y : ℕ} (hx : 1 ≤ 1) (hy : 1 ≤ y) (s : Bool)
    (hp : PartizanChocoBar.bar 1 y hx hy s ∈ partizanN) :
    ∃ q, LeftStep (.bar 1 y hx hy s) q ∧ (q ∈ partizanP ∨ q ∈ partizanL) := by
  rw [bar_mem_partizanN_iff] at hp
  rcases hp with ⟨hpP, hpL, hpR⟩
  have hy1 : y ≠ 1 := by
    rintro rfl
    cases s with
    | false => exact hpL (one_one_false_mem_partizanL hx hy)
    | true => exact hpR (one_one_true_mem_partizanR hx hy)
  have hy2 : y ≠ 2 := by
    rintro rfl
    exact hpP (one_two_mem_partizanP hx hy s)
  have hy_odd : ¬ ∃ n : ℕ, y = 2 * n + 5 := by
    rintro ⟨n, rfl⟩
    cases s with
    | false => exact hpL (bar_mem_partizanL_iff.mpr ⟨rfl, Or.inr (Or.inr ⟨rfl, n, rfl⟩)⟩)
    | true => exact hpR (bar_mem_partizanR_iff.mpr ⟨rfl, Or.inr (Or.inr ⟨rfl, n, rfl⟩)⟩)
  rcases le_or_gt y 4 with hy4 | hy5
  · have hy34 : y = 3 ∨ y = 4 := by omega
    rcases hy34 with rfl | rfl
    · obtain ⟨t, hstep⟩ := exists_leftStep_vert 2 hx hy (by decide) s (by decide) (by decide)
      exact ⟨.bar 1 2 hx (by decide) t, hstep, Or.inl (one_two_mem_partizanP hx (by decide) t)⟩
    · obtain ⟨t, hstep⟩ := exists_leftStep_vert 2 hx hy (by decide) s (by decide) (by decide)
      exact ⟨.bar 1 2 hx (by decide) t, hstep, Or.inl (one_two_mem_partizanP hx (by decide) t)⟩
  · rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk3 : 3 ≤ k := by omega
      have hy_eq : k + k = 2 * (k - 3) + 6 := by omega
      have hbar : PartizanChocoBar.bar 1 (k + k) hx hy s =
          .bar 1 (2 * (k - 3) + 6) hx (by omega) s := bar_ext rfl hy_eq rfl
      rw [hbar]
      exact leftStep_one_two_mul_add_six (k - 3) hx (by omega) s
    · exact False.elim (hy_odd ⟨k - 2, by omega⟩)

private theorem lemmaforN_left_natSet2 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool)
    (hx2 : x ∈ natSet2) (hp : PartizanChocoBar.bar x y hx hy s ∈ partizanN) :
    ∃ q, LeftStep (.bar x y hx hy s) q ∧ (q ∈ partizanP ∨ q ∈ partizanL) := by
  rw [bar_mem_partizanN_iff] at hp
  rcases hp with ⟨hpP, hpL, hpR⟩
  rcases hx2 with ⟨n, rfl⟩
  have hy_not3 : ¬ ∃ m : ℕ, y = 2 ^ m * 3 - 1 := by
    rintro ⟨m, rfl⟩
    exact hpP (bar_mem_partizanP_iff.mpr
      (Or.inr (Or.inr (Or.inl ⟨n, m, rfl, rfl⟩))))
  rcases eq_or_lt_of_le hy with rfl | hy2
  · rcases n with _ | n
    · obtain ⟨t, hstep⟩ := exists_leftStep_horiz 2 hx hy (by decide) s (by decide) (by decide)
      exact ⟨.bar 2 1 (by decide) hy t, hstep, Or.inl (two_one_mem_partizanP (by decide) hy t)⟩
    · rcases two_pow_mul_four_ge_two_mem_L_or_R (n := n + 1) (by omega) hx hy s with hL | hR
      · exact False.elim (hpL hL)
      · exact False.elim (hpR hR)
  · have hne : ¬ ∃ k : ℕ, y + 1 = 2 ^ k * 3 := by
      rintro ⟨k, hk⟩
      exact hy_not3 ⟨k, by omega⟩
    obtain ⟨k, hk1, hk2⟩ := exists_dyadic_interval (a := 3) (z := y + 1) (by decide) (by omega) hne
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    set y₁ := 2 ^ k * 3 - 1
    have hy₁ : 1 ≤ y₁ := by omega
    obtain ⟨t, hstep⟩ := exists_leftStep_vert y₁ hx hy hy₁ s (by omega) (by omega)
    refine ⟨.bar (2 ^ n * 4 - 1) y₁ hx hy₁ t, hstep, Or.inl ?_⟩
    exact bar_mem_partizanP_iff.mpr (Or.inr (Or.inr (Or.inl ⟨n, k, rfl, rfl⟩)))

private theorem lemmaforN_left_natSet3 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool)
    (hx3 : x ∈ natSet3) (hp : PartizanChocoBar.bar x y hx hy s ∈ partizanN) :
    ∃ q, LeftStep (.bar x y hx hy s) q ∧ (q ∈ partizanP ∨ q ∈ partizanL) := by
  rw [bar_mem_partizanN_iff] at hp
  rcases hp with ⟨hpP, hpL, hpR⟩
  rcases hx3 with ⟨n, rfl⟩
  have hy_not4 : ¬ ∃ m : ℕ, y = 2 ^ m * 4 - 1 := by
    rintro ⟨m, rfl⟩
    exact hpP (bar_mem_partizanP_iff.mpr (Or.inr (Or.inl ⟨n, m, rfl, rfl⟩)))
  rcases le_or_gt y 2 with hy2 | hy3
  · have hy12 : y = 1 ∨ y = 2 := by omega
    rcases hy12 with rfl | rfl
    · rcases n with _ | n
      · exact False.elim (hpP (two_one_mem_partizanP hx hy s))
      · rcases two_pow_mul_three_ge_two_mem_L_or_R (n := n + 1) (by omega) hx hy s with hL | hR
        · exact False.elim (hpL hL)
        · exact False.elim (hpR hR)
    · rcases n with _ | n
      · obtain ⟨t, hstep⟩ := exists_leftStep_vert 1 hx hy le_rfl s (by decide) (by decide)
        exact ⟨.bar (2 ^ 0 * 3 - 1) 1 hx le_rfl t, hstep,
          Or.inl (two_one_mem_partizanP hx le_rfl t)⟩
      · have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hpow : 2 ^ (n + 1) * 3 = 2 * (2 ^ n * 3) := by
          rw [pow_succ', mul_assoc]
        set x₁ := 2 ^ n * 4 - 1
        have hx₁ : 1 ≤ x₁ := by omega
        obtain ⟨t, hstep⟩ := exists_leftStep_horiz x₁ hx hy hx₁ s (by omega) (by omega)
        refine ⟨.bar x₁ 2 hx₁ hy t, hstep, Or.inl ?_⟩
        exact bar_mem_partizanP_iff.mpr (Or.inr (Or.inr (Or.inl ⟨n, 0, rfl, rfl⟩)))
  · have hne : ¬ ∃ k : ℕ, y + 1 = 2 ^ k * 4 := by
      rintro ⟨k, hk⟩
      exact hy_not4 ⟨k, by omega⟩
    obtain ⟨k, hk1, hk2⟩ := exists_dyadic_interval (a := 4) (z := y + 1) (by decide) (by omega) hne
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    set y₁ := 2 ^ k * 4 - 1
    have hy₁ : 1 ≤ y₁ := by omega
    obtain ⟨t, hstep⟩ := exists_leftStep_vert y₁ hx hy hy₁ s (by omega) (by omega)
    refine ⟨.bar (2 ^ n * 3 - 1) y₁ hx hy₁ t, hstep, Or.inl ?_⟩
    exact bar_mem_partizanP_iff.mpr (Or.inr (Or.inl ⟨n, k, rfl, rfl⟩))

private theorem lemmaforN_left_natSet1 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool)
    (hx1 : x ∈ natSet1) (hp : PartizanChocoBar.bar x y hx hy s ∈ partizanN) :
    ∃ q, LeftStep (.bar x y hx hy s) q ∧ (q ∈ partizanP ∨ q ∈ partizanL) := by
  have hx1' := hx1
  rcases hx1 with ⟨n, c, rfl⟩
  have hp' := hp
  rw [bar_mem_partizanN_iff] at hp'
  rcases hp' with ⟨hpP, hpL, hpR⟩
  have hy_not_same : ¬ ∃ m : ℕ, y = 2 ^ m * (2 * c + 5) - 1 := by
    rintro ⟨m, rfl⟩
    exact hpP (bar_mem_partizanP_iff.mpr (Or.inl ⟨n, m, c, rfl, rfl⟩))
  rcases le_or_gt (2 * c + 5) (y + 1) with hge | hlt
  · have hne : ¬ ∃ k : ℕ, y + 1 = 2 ^ k * (2 * c + 5) := by
      rintro ⟨k, hk⟩
      exact hy_not_same ⟨k, by omega⟩
    obtain ⟨k, hk1, hk2⟩ :=
      exists_dyadic_interval (a := 2 * c + 5) (z := y + 1) (by omega) hge hne
    rw [pow_succ', mul_assoc] at hk2
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h5 : 5 ≤ 2 ^ k * (2 * c + 5) := Nat.mul_le_mul h1 (by omega : 5 ≤ 2 * c + 5)
    set y₁ := 2 ^ k * (2 * c + 5) - 1
    have hy₁ : 1 ≤ y₁ := by omega
    obtain ⟨t, hstep⟩ := exists_leftStep_vert y₁ hx hy hy₁ s (by omega) (by omega)
    refine ⟨.bar (2 ^ n * (2 * c + 5) - 1) y₁ hx hy₁ t, hstep, Or.inl ?_⟩
    exact bar_mem_partizanP_iff.mpr (Or.inl ⟨n, k, c, rfl, rfl⟩)
  · rcases posNat_cases hy with rfl | hy1 | hy2 | hy3
    · rcases n with _ | n
      · rcases c with _ | c
        · obtain ⟨t, hstep⟩ := exists_leftStep_horiz 2 hx hy (by decide) s (by decide) (by decide)
          exact ⟨.bar 2 1 (by decide) hy t, hstep,
            Or.inl (two_one_mem_partizanP (by decide) hy t)⟩
        · have hx_eq : 2 ^ 0 * (2 * (c + 1) + 5) - 1 = 2 * c + 6 := by omega
          have hbar : PartizanChocoBar.bar (2 ^ 0 * (2 * (c + 1) + 5) - 1) 1 hx hy s =
              .bar (2 * c + 6) 1 (by omega) hy s := bar_ext hx_eq rfl rfl
          rw [hbar]
          exact leftStep_two_mul_add_six_one c (by omega) hy s
      · rcases two_pow_mul_odd_ge_five_mem_L_or_R (n := n + 1) (c := c) (by omega) hx hy s with
            hL | hR
        · exact False.elim (hpL hL)
        · exact False.elim (hpR hR)
    · rcases hy1 with ⟨k, d, rfl⟩
      set B := 2 ^ k * (2 * d + 5)
      set A := 2 * c + 5
      have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hB5 : 5 ≤ B := Nat.mul_le_mul h1k (by omega : 5 ≤ 2 * d + 5)
      have hBA : B ≤ A := by omega
      have hne : ¬ ∃ u : ℕ, A = 2 ^ u * B := by
        rintro ⟨u, hu⟩
        rcases u with _ | u
        · omega
        · rw [pow_succ', mul_assoc] at hu
          omega
      obtain ⟨u, hu1, hu2⟩ :=
        exists_dyadic_interval (a := B) (z := A) (by omega) hBA hne
      rw [pow_succ', mul_assoc] at hu2
      set M := 2 ^ u * B
      have hM5 : 5 ≤ M := by
        have h1u : 1 ≤ 2 ^ u := Nat.one_le_two_pow
        exact Nat.mul_le_mul h1u hB5
      have h1n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hn_pos : 0 < 2 ^ n := Nat.two_pow_pos n
      have hnM : 5 ≤ 2 ^ n * M := Nat.mul_le_mul h1n hM5
      have hnA : 5 ≤ 2 ^ n * A := Nat.mul_le_mul h1n (by omega : 5 ≤ A)
      set x₁ := 2 ^ n * M - 1
      have hx₁ : 1 ≤ x₁ := by omega
      have hx₁x : x₁ < 2 ^ n * A - 1 := by
        have hlt_mul : 2 ^ n * M < 2 ^ n * A := Nat.mul_lt_mul_of_pos_left hu1 hn_pos
        omega
      have hx_sub : (2 ^ n * A - 1) - x₁ ≤ x₁ := by
        have hAM_le : A - M ≤ M - 1 := by omega
        have hmul_le : 2 ^ n * (A - M) ≤ 2 ^ n * (M - 1) := Nat.mul_le_mul_left (2 ^ n) hAM_le
        have hsub1 : 2 ^ n * (A - M) = 2 ^ n * A - 2 ^ n * M := Nat.mul_sub_left_distrib (2 ^ n) A M
        have hsub2 : 2 ^ n * (M - 1) = 2 ^ n * M - 2 ^ n * 1 := Nat.mul_sub_left_distrib (2 ^ n) M 1
        rw [hsub1, hsub2, Nat.mul_one] at hmul_le
        omega
      obtain ⟨t, hstep⟩ := exists_leftStep_horiz x₁ hx hy hx₁ s hx₁x hx_sub
      refine ⟨.bar x₁ (B - 1) hx₁ hy t, hstep, Or.inl ?_⟩
      have hx₁_eq : x₁ = 2 ^ (n + (k + u)) * (2 * d + 5) - 1 := by
        dsimp only [x₁, M, B]
        rw [Nat.add_comm k u, pow_add, pow_add, mul_assoc, mul_assoc]
      exact bar_mem_partizanP_iff.mpr (Or.inl ⟨n + (k + u), k, d, hx₁_eq, rfl⟩)
    · have hx4 : 4 ≤ 2 ^ n * (2 * c + 5) - 1 := four_le_of_mem_natSet1 hx1'
      have hx_not3 : 2 ^ n * (2 * c + 5) - 1 ∉ natSet3 :=
        Set.disjoint_left.mp natSet_disjoint_natSet1_natSet3 hx1'
      have hne : ¬ ∃ m : ℕ, 2 ^ n * (2 * c + 5) = 2 ^ m * 3 := by
        rintro ⟨m, hm⟩
        exact hx_not3 ⟨m, by omega⟩
      obtain ⟨m, hm1, hm2⟩ :=
        exists_dyadic_interval (a := 3) (z := 2 ^ n * (2 * c + 5)) (by decide) (by omega) hne
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      set x₁ := 2 ^ m * 3 - 1
      have hx₁ : 1 ≤ x₁ := by omega
      obtain ⟨t, hstep⟩ := exists_leftStep_horiz x₁ hx hy hx₁ s (by omega) (by omega)
      rcases hy2 with ⟨k, rfl⟩
      refine ⟨.bar x₁ (2 ^ k * 4 - 1) hx₁ hy t, hstep, Or.inl ?_⟩
      exact bar_mem_partizanP_iff.mpr (Or.inr (Or.inl ⟨m, k, rfl, rfl⟩))
    · have hx4 : 4 ≤ 2 ^ n * (2 * c + 5) - 1 := four_le_of_mem_natSet1 hx1'
      have hx_not2 : 2 ^ n * (2 * c + 5) - 1 ∉ natSet2 :=
        Set.disjoint_left.mp natSet_disjoint_natSet1_natSet2 hx1'
      have hne : ¬ ∃ m : ℕ, 2 ^ n * (2 * c + 5) = 2 ^ m * 4 := by
        rintro ⟨m, hm⟩
        exact hx_not2 ⟨m, by omega⟩
      obtain ⟨m, hm1, hm2⟩ :=
        exists_dyadic_interval (a := 4) (z := 2 ^ n * (2 * c + 5)) (by decide) (by omega) hne
      have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      set x₁ := 2 ^ m * 4 - 1
      have hx₁ : 1 ≤ x₁ := by omega
      obtain ⟨t, hstep⟩ := exists_leftStep_horiz x₁ hx hy hx₁ s (by omega) (by omega)
      rcases hy3 with ⟨k, rfl⟩
      refine ⟨.bar x₁ (2 ^ k * 3 - 1) hx₁ hy t, hstep, Or.inl ?_⟩
      exact bar_mem_partizanP_iff.mpr (Or.inr (Or.inr (Or.inl ⟨m, k, rfl, rfl⟩)))

/-- From any position in `partizanN`, Left has a legal move into `partizanP ∪ partizanL`. -/
theorem lemmaforN_left :
    ∀ p ∈ partizanN, ∃ q, LeftStep p q ∧ (q ∈ partizanP ∨ q ∈ partizanL) := by
  intro p hp
  cases p with
  | empty =>
    exact False.elim (empty_notMem_partizanN hp)
  | bar x y hx hy s =>
    rcases posNat_cases hx with rfl | hx1 | hx2 | hx3
    · exact lemmaforN_left_row_one hx hy s hp
    · exact lemmaforN_left_natSet1 hx hy s hx1 hp
    · exact lemmaforN_left_natSet2 hx hy s hx2 hp
    · exact lemmaforN_left_natSet3 hx hy s hx3 hp

/-- From any position in `partizanN`, Right has a legal move into `partizanP ∪ partizanR`. -/
theorem lemmaforN_right :
    ∀ p ∈ partizanN, ∃ q, RightStep p q ∧ (q ∈ partizanP ∨ q ∈ partizanR) := by
  intro p hp
  have hpf : p.flipColor ∈ partizanN := flipColor_mem_partizanN_iff.mpr hp
  obtain ⟨q, hstep, hmem⟩ := lemmaforN_left p.flipColor hpf
  refine ⟨q.flipColor, leftStep_flipColor_iff.mp (by simpa using hstep), ?_⟩
  rcases hmem with hP | hL
  · exact Or.inl (by simpa using flipColor_mem_partizanP_iff.mpr hP)
  · exact Or.inr (by simpa using flipColor_mem_partizanR_iff.mpr hL)

/-! ### 5. Main Section 4 outcome classification theorem -/

/-- Simultaneous forward implication from candidate set membership (`partizanP`, `partizanN`,
`partizanL`, `partizanR`) to Conway outcome classes (`IsPPosition`, `IsNPosition`, `IsLPosition`,
`IsRPosition`), proved by strong induction on `PartizanChocoBar.size`. -/
theorem partizan_classification_aux (p : PartizanChocoBar) :
    (p ∈ partizanP → IsPPosition p) ∧
    (p ∈ partizanN → IsNPosition p) ∧
    (p ∈ partizanL → IsLPosition p) ∧
    (p ∈ partizanR → IsRPosition p) := by
  induction hsz : p.size using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    have ihq : ∀ {q : PartizanChocoBar}, q.size < p.size →
        (q ∈ partizanP → IsPPosition q) ∧
        (q ∈ partizanN → IsNPosition q) ∧
        (q ∈ partizanL → IsLPosition q) ∧
        (q ∈ partizanR → IsRPosition q) := by
      intro q hlt
      exact ih q.size (hsz ▸ hlt) q rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hpP
      rw [isPPosition_iff]
      refine ⟨fun q hstep ↦ ?_, fun q hstep ↦ ?_⟩
      · have hsub := ihq (size_lt_of_leftStep hstep)
        rcases lemmaforP_left p hpP q hstep with hR | hN
        · exact Or.inl (hsub.2.2.2 hR)
        · exact Or.inr (hsub.2.1 hN)
      · have hsub := ihq (size_lt_of_rightStep hstep)
        rcases lemmaforP_right p hpP q hstep with hL | hN
        · exact Or.inl (hsub.2.2.1 hL)
        · exact Or.inr (hsub.2.1 hN)
    · intro hpN
      rw [isNPosition_iff]
      refine ⟨?_, ?_⟩
      · obtain ⟨q, hstep, hP | hL⟩ := lemmaforN_left p hpN
        · exact ⟨q, hstep, Or.inr ((ihq (size_lt_of_leftStep hstep)).1 hP)⟩
        · exact ⟨q, hstep, Or.inl ((ihq (size_lt_of_leftStep hstep)).2.2.1 hL)⟩
      · obtain ⟨q, hstep, hP | hR⟩ := lemmaforN_right p hpN
        · exact ⟨q, hstep, Or.inr ((ihq (size_lt_of_rightStep hstep)).1 hP)⟩
        · exact ⟨q, hstep, Or.inl ((ihq (size_lt_of_rightStep hstep)).2.2.2 hR)⟩
    · intro hpL
      rw [isLPosition_iff]
      refine ⟨?_, fun q hstep ↦ ?_⟩
      · obtain ⟨q, hstep, hL | hP⟩ := decideLorR_left_of_mem_L p hpL
        · exact ⟨q, hstep, Or.inl ((ihq (size_lt_of_leftStep hstep)).2.2.1 hL)⟩
        · exact ⟨q, hstep, Or.inr ((ihq (size_lt_of_leftStep hstep)).1 hP)⟩
      · have hsub := ihq (size_lt_of_rightStep hstep)
        rcases decideLorR_right_of_mem_L p hpL q hstep with hL | hN
        · exact Or.inl (hsub.2.2.1 hL)
        · exact Or.inr (hsub.2.1 hN)
    · intro hpR
      rw [isRPosition_iff]
      refine ⟨fun q hstep ↦ ?_, ?_⟩
      · have hsub := ihq (size_lt_of_leftStep hstep)
        rcases decideLorR_left_of_mem_R p hpR q hstep with hR | hN
        · exact Or.inl (hsub.2.2.2 hR)
        · exact Or.inr (hsub.2.1 hN)
      · obtain ⟨q, hstep, hR | hP⟩ := decideLorR_right_of_mem_R p hpR
        · exact ⟨q, hstep, Or.inl ((ihq (size_lt_of_rightStep hstep)).2.2.2 hR)⟩
        · exact ⟨q, hstep, Or.inr ((ihq (size_lt_of_rightStep hstep)).1 hP)⟩

/-- A partizan chocolate bar belongs to `partizanP` if and only if it is a `P`-position. -/
theorem mem_partizanP_iff_isPPosition (p : PartizanChocoBar) :
    p ∈ partizanP ↔ IsPPosition p := by
  refine ⟨(partizan_classification_aux p).1, fun hP ↦ ?_⟩
  have hd := outcome_disjoint_of_isPPosition hP
  have hcls := partizan_classification_aux p
  rcases partizan_partition p with hpP | hpN | hpL | hpR
  · exact hpP
  · exact False.elim (hd.1 (hcls.2.1 hpN))
  · exact False.elim (hd.2.1 (hcls.2.2.1 hpL))
  · exact False.elim (hd.2.2 (hcls.2.2.2 hpR))

/-- A partizan chocolate bar belongs to `partizanN` if and only if it is an `N`-position. -/
theorem mem_partizanN_iff_isNPosition (p : PartizanChocoBar) :
    p ∈ partizanN ↔ IsNPosition p := by
  refine ⟨(partizan_classification_aux p).2.1, fun hN ↦ ?_⟩
  have hd := outcome_disjoint_of_isNPosition hN
  have hcls := partizan_classification_aux p
  rcases partizan_partition p with hpP | hpN | hpL | hpR
  · exact False.elim (hd.1 (hcls.1 hpP))
  · exact hpN
  · exact False.elim (hd.2.1 (hcls.2.2.1 hpL))
  · exact False.elim (hd.2.2 (hcls.2.2.2 hpR))

/-- A partizan chocolate bar belongs to `partizanL` if and only if it is an `L`-position. -/
theorem mem_partizanL_iff_isLPosition (p : PartizanChocoBar) :
    p ∈ partizanL ↔ IsLPosition p := by
  refine ⟨(partizan_classification_aux p).2.2.1, fun hL ↦ ?_⟩
  have hd := outcome_disjoint_of_isLPosition hL
  have hcls := partizan_classification_aux p
  rcases partizan_partition p with hpP | hpN | hpL | hpR
  · exact False.elim (hd.1 (hcls.1 hpP))
  · exact False.elim (hd.2.1 (hcls.2.1 hpN))
  · exact hpL
  · exact False.elim (hd.2.2 (hcls.2.2.2 hpR))

/-- A partizan chocolate bar belongs to `partizanR` if and only if it is an `R`-position. -/
theorem mem_partizanR_iff_isRPosition (p : PartizanChocoBar) :
    p ∈ partizanR ↔ IsRPosition p := by
  refine ⟨(partizan_classification_aux p).2.2.2, fun hR ↦ ?_⟩
  have hd := outcome_disjoint_of_isRPosition hR
  have hcls := partizan_classification_aux p
  rcases partizan_partition p with hpP | hpN | hpL | hpR
  · exact False.elim (hd.1 (hcls.1 hpP))
  · exact False.elim (hd.2.1 (hcls.2.1 hpN))
  · exact False.elim (hd.2.2 (hcls.2.2.1 hpL))
  · exact hpR

/-! ### 6. Section 4 figure benchmarks -/

private theorem notMem_partizanP_of_natSet3_natSet1 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (s : Bool) (hx3 : x ∈ natSet3) (hy1 : y ∈ natSet1) :
    PartizanChocoBar.bar x y hx hy s ∉ partizanP := by
  intro hp
  rw [bar_mem_partizanP_iff] at hp
  rcases hp with ⟨n, m, c, hx', _⟩ | ⟨n, m, _, hy'⟩ | ⟨n, m, _, hy'⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Set.disjoint_left.mp natSet_disjoint_natSet1_natSet3 ⟨n, c, hx'⟩ hx3
  · exact Set.disjoint_left.mp natSet_disjoint_natSet1_natSet2 hy1 ⟨m, hy'⟩
  · exact Set.disjoint_left.mp natSet_disjoint_natSet1_natSet3 hy1 ⟨m, hy'⟩
  · have h4 := four_le_of_mem_natSet1 hy1
    omega
  · have h4 := four_le_of_mem_natSet1 hy1
    omega

private theorem notMem_partizanP_of_natSet3_natSet3 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (s : Bool) (hx3 : x ∈ natSet3) (hy3 : y ∈ natSet3) :
    PartizanChocoBar.bar x y hx hy s ∉ partizanP := by
  intro hp
  rw [bar_mem_partizanP_iff] at hp
  rcases hp with ⟨n, m, c, hx', _⟩ | ⟨n, m, _, hy'⟩ | ⟨n, m, hx', _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Set.disjoint_left.mp natSet_disjoint_natSet1_natSet3 ⟨n, c, hx'⟩ hx3
  · exact Set.disjoint_left.mp natSet_disjoint_natSet2_natSet3 ⟨m, hy'⟩ hy3
  · exact Set.disjoint_left.mp natSet_disjoint_natSet2_natSet3 ⟨n, hx'⟩ hx3
  · have h2 := two_le_of_mem_natSet3 hx3
    omega
  · have h2 := two_le_of_mem_natSet3 hy3
    omega

private theorem five_four_isNPosition (s : Bool) :
    IsNPosition (.bar 5 4 (by decide) (by decide) s) := by
  rw [← mem_partizanN_iff_isNPosition, bar_mem_partizanN_iff]
  refine ⟨notMem_partizanP_of_natSet3_natSet1 _ _ s ⟨1, rfl⟩ ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rw [bar_mem_partizanL_iff]
    rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
  · rw [bar_mem_partizanR_iff]
    rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega

private theorem two_five_isNPosition (s : Bool) :
    IsNPosition (.bar 2 5 (by decide) (by decide) s) := by
  rw [← mem_partizanN_iff_isNPosition, bar_mem_partizanN_iff]
  refine ⟨notMem_partizanP_of_natSet3_natSet3 _ _ s ⟨0, rfl⟩ ⟨1, rfl⟩, ?_, ?_⟩
  · rw [bar_mem_partizanL_iff]
    rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
  · rw [bar_mem_partizanR_iff]
    rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega

/-- Verification of the outcome classes of all twelve checkerboard figure positions:
`(5, 4, true)`, `(5, 4, false)`, `(1, 5, true)`, `(2, 5, true)`, `(5, 2, false)`,
`(5, 1, false)`, `(1, 1, true)`, `(1, 1, false)`, `(7, 2, false)`, `(3, 2, true)`,
`(2, 3, false)`, and `(4, 4, true)`. -/
theorem partizan_figures_benchmark :
    IsNPosition (.bar 5 4 (by decide) (by decide) true) ∧
    IsNPosition (.bar 5 4 (by decide) (by decide) false) ∧
    IsRPosition (.bar 1 5 le_rfl (by decide) true) ∧
    IsNPosition (.bar 2 5 (by decide) (by decide) true) ∧
    IsNPosition (.bar 5 2 (by decide) (by decide) false) ∧
    IsLPosition (.bar 5 1 (by decide) le_rfl false) ∧
    IsRPosition (.bar 1 1 le_rfl le_rfl true) ∧
    IsLPosition (.bar 1 1 le_rfl le_rfl false) ∧
    IsPPosition (.bar 7 2 (by decide) (by decide) false) ∧
    IsPPosition (.bar 3 2 (by decide) (by decide) true) ∧
    IsPPosition (.bar 2 3 (by decide) (by decide) false) ∧
    IsPPosition (.bar 4 4 (by decide) (by decide) true) := by
  refine ⟨five_four_isNPosition true, five_four_isNPosition false, ?_,
    two_five_isNPosition true, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mem_partizanR_iff_isRPosition, bar_mem_partizanR_iff]
    exact ⟨rfl, Or.inr (Or.inr ⟨rfl, 0, rfl⟩)⟩
  · rw [← isNPosition_transpose_iff, transpose_bar]
    exact two_five_isNPosition false
  · rw [← mem_partizanL_iff_isLPosition, bar_mem_partizanL_iff]
    exact ⟨rfl, Or.inr (Or.inl ⟨rfl, 0, rfl⟩)⟩
  · rw [← mem_partizanR_iff_isRPosition]
    exact one_one_true_mem_partizanR le_rfl le_rfl
  · rw [← mem_partizanL_iff_isLPosition]
    exact one_one_false_mem_partizanL le_rfl le_rfl
  · rw [← mem_partizanP_iff_isPPosition, bar_mem_partizanP_iff]
    exact Or.inr (Or.inr (Or.inl ⟨1, 0, rfl, rfl⟩))
  · rw [← mem_partizanP_iff_isPPosition, bar_mem_partizanP_iff]
    exact Or.inr (Or.inr (Or.inl ⟨0, 0, rfl, rfl⟩))
  · rw [← mem_partizanP_iff_isPPosition, bar_mem_partizanP_iff]
    exact Or.inr (Or.inl ⟨0, 0, rfl, rfl⟩)
  · rw [← mem_partizanP_iff_isPPosition, bar_mem_partizanP_iff]
    exact Or.inl ⟨0, 0, 0, rfl, rfl⟩

end Papers.arxiv_2308_06694
