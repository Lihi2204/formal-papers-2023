module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson and Kevin O'Bryant,
"The fourth positive element in the greedy $B_h$-set", arXiv:2311.14021 (v1),
https://arxiv.org/abs/2311.14021 (published in Journal of Integer Sequences 27 (2024),
Article 24.7.3, pp. 1--10).
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2311_14021/README.md.
-/

public import PaperLib.Combinatorics.Additive.GreedyHigherSidon

/-!
# Lower Bound for the Fourth Positive Element in the Greedy $B_h$-Set

This module formalizes the interval-covering lower bound for $a_4(h) = \mathrm{greedyBhSeq}\ h\ 4$,
the fourth positive element of the greedy $B_h$-set, for all integers $h \ge 2$. Introducing the
set $\mathcal{B}$ of positive integers distinct from $a_4(h)$, support-disjoint linear equations
over $\{1, h + 1, h^2 + h + 1\}$ generate overlapping families of integer intervals inside
$\mathcal{B}$ whose union covers every positive integer strictly below
$(h^3 + 3h^2 + 3h + 1)/2$ when $h$ is odd and $(h^3 + 2h^2 + 3h + 2)/2$ when $h$ is even.

## Main declarations

* `Papers.arxiv_2311_14021.greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.greedyBhFourForbidden_def`,
  `Papers.arxiv_2311_14021.mem_greedyBhFourForbidden_iff`: the forbidden positive-integer set
  $\mathcal{B} = \{b \in \mathbb{Z} \mid 0 < b \wedge a_4(h) \neq b\}$.
* `Papers.arxiv_2311_14021.mem_greedyBhFourForbidden_of_linear_eq`,
  `Papers.arxiv_2311_14021.Icc_one_greedyBhSeq_three_subset_greedyBhFourForbidden`: linear-collision
  membership criterion in $\mathcal{B}$ and inclusion $[1, h^2 + h + 1] \subseteq \mathcal{B}$.
* `Papers.arxiv_2311_14021.Icc_beqn_y_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_yint_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_beqn_x_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_xint_subset_greedyBhFourForbidden`: individual interval blocks for
  $x_2 = 0$ and $y_2 = 0$ and their coalesced unions over $0 \le y_2 \le h - y_3$ and
  $0 \le x_2 \le h - y_3$.
* `Papers.arxiv_2311_14021.greedyBhFourInterval`,
  `Papers.arxiv_2311_14021.greedyBhFourInterval_def`,
  `Papers.arxiv_2311_14021.mem_greedyBhFourInterval_iff`,
  `greedyBhFourInterval_subset_greedyBhFourForbidden`: the combined forbidden
  interval $I(y_3) = [y_3(h^2 + 2h + 1) - h^2 - h + 1, y_3 h^2 + h^2 + h] \subseteq \mathcal{B}$.
* `Papers.arxiv_2311_14021.Icc_odd_union_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_odd_terminal_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_odd_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_even_union_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_even_terminal_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_even_subset_greedyBhFourForbidden`: parity-split unions of $I(y_3)$
  and terminal interval blocks covering $[h + 2, (h^3 + 3h^2 + 3h - 1)/2]$ for odd $h \ge 3$ and
  $[h + 2, (h^3 + 2h^2 + 3h)/2]$ for even $h \ge 2$.
* `Papers.arxiv_2311_14021.two_dvd_cube_odd_numer`,
  `Papers.arxiv_2311_14021.two_dvd_cube_even_numer`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_ge_of_odd`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_ge_of_even`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_ge`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_ge_rat`: parity divisibility guards and the lower
  bound on $a_4(h)$ for $h \ge 2$ in $\mathbb{N}$ and $\mathbb{Q}$.

## Source correspondence

Corresponds to Section 2 of `arXiv:2311.14021v1`:
* Lemma 1: `Papers.arxiv_2311_14021.two_dvd_cube_odd_numer`,
  `Papers.arxiv_2311_14021.two_dvd_cube_even_numer`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_ge_of_odd`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_ge_of_even`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_ge`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_ge_rat`.
* Equations (1)–(13): `Papers.arxiv_2311_14021.greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.mem_greedyBhFourForbidden_of_linear_eq`,
  `Papers.arxiv_2311_14021.Icc_one_greedyBhSeq_three_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_beqn_y_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_yint_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_beqn_x_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_xint_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.greedyBhFourInterval`,
  `Papers.arxiv_2311_14021.greedyBhFourInterval_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_odd_union_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_odd_terminal_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_odd_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_even_union_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_even_terminal_subset_greedyBhFourForbidden`,
  `Papers.arxiv_2311_14021.Icc_even_subset_greedyBhFourForbidden`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14021

/-! ### Forbidden-Value Set and Linear-Collision Criterion -/

/-- The set $\mathcal{B}$ of positive integers distinct from the fourth positive greedy $B_h$-term
`Nat.greedyBhSeq h 4`. -/
def greedyBhFourForbidden (h : ℕ) : Set ℤ :=
  {b : ℤ | 0 < b ∧ (Nat.greedyBhSeq h 4 : ℤ) ≠ b}

/-- Explicit set-builder unfolding of `Papers.arxiv_2311_14021.greedyBhFourForbidden`. -/
theorem greedyBhFourForbidden_def (h : ℕ) :
    greedyBhFourForbidden h = {b : ℤ | 0 < b ∧ (Nat.greedyBhSeq h 4 : ℤ) ≠ b} :=
  rfl

@[simp, grind =]
theorem mem_greedyBhFourForbidden_iff {h : ℕ} {b : ℤ} :
    b ∈ greedyBhFourForbidden h ↔ 0 < b ∧ (Nat.greedyBhSeq h 4 : ℤ) ≠ b :=
  Iff.rfl

/-- Any positive integer `b` expressible as
`y₃ * (h ^ 2 + h + 1) + (y₂ - x₂) * (h + 1) + (y₁ - x₁)` for natural numbers satisfying
`x₁ + x₂ ≤ h - 1`, `y₁ + y₂ + y₃ ≤ h`, `x₁ * y₁ = 0`, and `x₂ * y₂ = 0` belongs to
`Papers.arxiv_2311_14021.greedyBhFourForbidden h` whenever `1 ≤ h`. -/
theorem mem_greedyBhFourForbidden_of_linear_eq {h : ℕ} {b : ℤ} {x₁ x₂ y₁ y₂ y₃ : ℕ}
    (hh : 1 ≤ h) (hb : 0 < b) (hx : x₁ + x₂ ≤ h - 1) (hy : y₁ + y₂ + y₃ ≤ h)
    (hxy₁ : x₁ * y₁ = 0) (hxy₂ : x₂ * y₂ = 0)
    (heq : b = (y₃ : ℤ) * (h ^ 2 + h + 1) + ((y₂ : ℤ) - x₂) * (h + 1) + ((y₁ : ℤ) - x₁)) :
    b ∈ greedyBhFourForbidden h := by
  rw [mem_greedyBhFourForbidden_iff]
  refine ⟨hb, ?_⟩
  let b₀ : ℕ := b.toNat
  have hb₀ : (b₀ : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hlin_int :
      (b₀ : ℤ) + x₁ + x₂ * (h + 1) = y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1) := by
    rw [hb₀, heq]; ring
  have hlin_nat : b₀ + x₁ + x₂ * (h + 1) = y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1) := by
    exact_mod_cast hlin_int
  have hne := Nat.greedyBhSeq_four_ne_of_linear_eq hh hx hy hxy₁ hxy₂ hlin_nat
  intro hcast
  apply hne
  exact Int.ofNat.inj (hcast.trans hb₀.symm)

/-- Every positive integer up to `h ^ 2 + h + 1 = Nat.greedyBhSeq h 3` belongs to
`Papers.arxiv_2311_14021.greedyBhFourForbidden h` for `1 ≤ h`. -/
theorem Icc_one_greedyBhSeq_three_subset_greedyBhFourForbidden {h : ℕ} (hh : 1 ≤ h) :
    Set.Icc (1 : ℤ) ((h : ℤ) ^ 2 + h + 1) ⊆ greedyBhFourForbidden h := by
  intro b hb
  rw [mem_greedyBhFourForbidden_iff]
  have h34 : h ^ 2 + h + 1 < Nat.greedyBhSeq h 4 := by
    rw [← Nat.greedyBhSeq_three_right hh]
    exact Nat.strictMono_greedyBhSeq h (by omega)
  have h34_int : (h : ℤ) ^ 2 + h + 1 < (Nat.greedyBhSeq h 4 : ℤ) := by exact_mod_cast h34
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-! ### Private Interval-Coalescing and Linear-Shift Helpers -/

private lemma Icc_union_subset {S : Set ℤ} {a b c d : ℤ} (h1 : Set.Icc a b ⊆ S)
    (h2 : Set.Icc c d ⊆ S) (hoverlap : c ≤ b + 1) :
    Set.Icc a d ⊆ S := by
  intro x hx
  rcases le_or_gt x b with hxb | hbx
  · exact h1 ⟨hx.1, hxb⟩
  · exact h2 ⟨by omega, hx.2⟩

private lemma Icc_subset_of_step_right {S : Set ℤ} (L R : ℕ → ℤ) {m n : ℕ} (hmn : m ≤ n)
    (hbase : ∀ k, m ≤ k → k ≤ n → Set.Icc (L k) (R k) ⊆ S)
    (hoverlap : ∀ k, m ≤ k → k < n → L (k + 1) ≤ R k + 1) :
    Set.Icc (L m) (R n) ⊆ S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    simpa using hbase m le_rfl le_rfl
  | succ d ih =>
    have hbase' : ∀ k, m ≤ k → k ≤ m + d → Set.Icc (L k) (R k) ⊆ S :=
      fun k hmk hk ↦ hbase k hmk (by omega)
    have hoverlap' : ∀ k, m ≤ k → k < m + d → L (k + 1) ≤ R k + 1 :=
      fun k hmk hk ↦ hoverlap k hmk (by omega)
    exact Icc_union_subset (ih (Nat.le_add_right m d) hbase' hoverlap')
      (hbase (m + d + 1) (by omega) le_rfl) (hoverlap (m + d) (by omega) (by omega))

private lemma Icc_subset_of_step_left {S : Set ℤ} (L R : ℕ → ℤ) {m n : ℕ} (hmn : m ≤ n)
    (hbase : ∀ k, m ≤ k → k ≤ n → Set.Icc (L k) (R k) ⊆ S)
    (hoverlap : ∀ k, m ≤ k → k < n → L k ≤ R (k + 1) + 1) :
    Set.Icc (L n) (R m) ⊆ S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    simpa using hbase m le_rfl le_rfl
  | succ d ih =>
    have hbase' : ∀ k, m ≤ k → k ≤ m + d → Set.Icc (L k) (R k) ⊆ S :=
      fun k hmk hk ↦ hbase k hmk (by omega)
    have hoverlap' : ∀ k, m ≤ k → k < m + d → L k ≤ R (k + 1) + 1 :=
      fun k hmk hk ↦ hoverlap k hmk (by omega)
    exact Icc_union_subset (hbase (m + d + 1) (by omega) le_rfl)
      (ih (Nat.le_add_right m d) hbase' hoverlap') (hoverlap (m + d) (by omega) (by omega))

private lemma mem_greedyBhFourForbidden_of_shift {h x₂ y₂ y₃ : ℕ} {b : ℤ}
    (hh : 1 ≤ h) (hb : 0 < b) (hx₂ : x₂ ≤ h - 1) (hy₂₃ : y₂ + y₃ ≤ h) (hxy₂ : x₂ * y₂ = 0)
    (hlo : (y₃ : ℤ) * (h ^ 2 + h + 1) + ((y₂ : ℤ) - x₂) * (h + 1) - (h - 1 - x₂ : ℕ) ≤ b)
    (hhi : b ≤ (y₃ : ℤ) * (h ^ 2 + h + 1) + ((y₂ : ℤ) - x₂) * (h + 1) + (h - y₃ - y₂ : ℕ)) :
    b ∈ greedyBhFourForbidden h := by
  let c : ℤ := (y₃ : ℤ) * (h ^ 2 + h + 1) + ((y₂ : ℤ) - x₂) * (h + 1)
  let d : ℤ := b - c
  rcases le_or_gt 0 d with hd | hd
  · let y₁ : ℕ := d.toNat
    have hy₁_cast : (y₁ : ℤ) = d := Int.toNat_of_nonneg hd
    have hy₁_le : y₁ ≤ h - y₃ - y₂ := by
      have : (y₁ : ℤ) ≤ (h - y₃ - y₂ : ℕ) := by dsimp [d, c] at hy₁_cast ⊢; omega
      exact_mod_cast this
    refine mem_greedyBhFourForbidden_of_linear_eq hh hb (x₁ := 0) (x₂ := x₂)
      (y₁ := y₁) (y₂ := y₂) (y₃ := y₃) (by omega) (by omega) (by simp) hxy₂ ?_
    have : b = c + d := by dsimp [d]; ring
    rw [this, ← hy₁_cast]
    dsimp [c]; ring
  · let x₁ : ℕ := (-d).toNat
    have hx₁_cast : (x₁ : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    have hx₁_le : x₁ ≤ h - 1 - x₂ := by
      have : (x₁ : ℤ) ≤ (h - 1 - x₂ : ℕ) := by dsimp [d, c] at hx₁_cast ⊢; omega
      exact_mod_cast this
    refine mem_greedyBhFourForbidden_of_linear_eq hh hb (x₁ := x₁) (x₂ := x₂)
      (y₁ := 0) (y₂ := y₂) (y₃ := y₃) (by omega) (by omega) (by simp) hxy₂ ?_
    have : b = c - (-d) := by dsimp [d]; ring
    rw [this, ← hx₁_cast]
    dsimp [c]; ring

/-! ### Interval Families and Coalesced Unions -/

/-- Single `x₂ = 0` linear-collision interval block inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h` for `1 ≤ h`, `1 ≤ y₃ ≤ h`, and `y₂ ≤ h - y₃`. -/
theorem Icc_beqn_y_subset_greedyBhFourForbidden {h y₂ y₃ : ℕ} (hh : 1 ≤ h) (hy₃_pos : 1 ≤ y₃)
    (hy₃_le : y₃ ≤ h) (hy₂_le : y₂ ≤ h - y₃) :
    Set.Icc ((y₃ : ℤ) * (h ^ 2 + h + 1) + (y₂ : ℤ) * (h + 1) - h + 1)
      ((y₃ : ℤ) * (h ^ 2 + h + 1) + (y₂ : ℤ) * h + h - y₃) ⊆
      greedyBhFourForbidden h := by
  intro b hb
  have hb_pos : 0 < b := by
    have : (1 : ℤ) ≤ (y₃ : ℤ) := by exact_mod_cast hy₃_pos
    nlinarith [hb.1]
  have hu : ((h - 1 - 0 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
  have hv : ((h - y₃ - y₂ : ℕ) : ℤ) = (h : ℤ) - y₃ - y₂ := by omega
  refine mem_greedyBhFourForbidden_of_shift hh hb_pos (x₂ := 0) (y₂ := y₂) (y₃ := y₃)
    (by omega) (by omega) (by simp) ?_ ?_
  · rw [hu]; simp only [Nat.cast_zero, sub_zero]; linarith [hb.1]
  · rw [hv]; simp only [Nat.cast_zero, sub_zero]; linarith [hb.2]

/-- Coalesced union over `0 ≤ y₂ ≤ h - y₃` of the `x₂ = 0` collision intervals inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h` for `2 ≤ h` and `1 ≤ y₃ ≤ h`. -/
theorem Icc_yint_subset_greedyBhFourForbidden {h y₃ : ℕ} (hh : 2 ≤ h) (hy₃_pos : 1 ≤ y₃)
    (hy₃_le : y₃ ≤ h) :
    Set.Icc ((y₃ : ℤ) * (h ^ 2 + h + 1) - h + 1) ((y₃ : ℤ) * h ^ 2 + h ^ 2 + h) ⊆
      greedyBhFourForbidden h := by
  let L : ℕ → ℤ := fun y₂ ↦ (y₃ : ℤ) * (h ^ 2 + h + 1) + (y₂ : ℤ) * (h + 1) - h + 1
  let R : ℕ → ℤ := fun y₂ ↦ (y₃ : ℤ) * (h ^ 2 + h + 1) + (y₂ : ℤ) * h + h - y₃
  have hsub : Set.Icc (L 0) (R (h - y₃)) ⊆ greedyBhFourForbidden h := by
    refine Icc_subset_of_step_right L R (Nat.zero_le (h - y₃)) ?_ ?_
    · intro y₂ _ hy₂
      exact Icc_beqn_y_subset_greedyBhFourForbidden (by omega) hy₃_pos hy₃_le hy₂
    · intro y₂ _ hy₂
      have hy₂_int : (y₂ : ℤ) + y₃ + 1 ≤ h := by omega
      dsimp [L, R]
      linarith
  have hL0 : L 0 = (y₃ : ℤ) * (h ^ 2 + h + 1) - h + 1 := by dsimp [L]; ring
  have hRtop : R (h - y₃) = (y₃ : ℤ) * h ^ 2 + h ^ 2 + h := by
    have hcast : ((h - y₃ : ℕ) : ℤ) = (h : ℤ) - y₃ := by omega
    dsimp [R]; rw [hcast]; ring
  rwa [hL0, hRtop] at hsub

/-- Single `y₂ = 0` linear-collision interval block inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h` for `1 ≤ h`, `1 ≤ y₃ ≤ h`, and `x₂ ≤ h - 1`. -/
theorem Icc_beqn_x_subset_greedyBhFourForbidden {h x₂ y₃ : ℕ} (hh : 1 ≤ h) (hy₃_pos : 1 ≤ y₃)
    (hy₃_le : y₃ ≤ h) (hx₂_le : x₂ ≤ h - 1) :
    Set.Icc ((y₃ : ℤ) * (h ^ 2 + h + 1) - (x₂ : ℤ) * h - h + 1)
      ((y₃ : ℤ) * (h ^ 2 + h + 1) - (x₂ : ℤ) * (h + 1) + h - y₃) ⊆
      greedyBhFourForbidden h := by
  intro b hb
  have hb_pos : 0 < b := by
    have hy₃_int : (1 : ℤ) ≤ y₃ := by exact_mod_cast hy₃_pos
    have hx₂_int : (x₂ : ℤ) ≤ (h : ℤ) - 1 := by omega
    have hmin : (h : ℤ) + 2 ≤ (y₃ : ℤ) * (h ^ 2 + h + 1) - (x₂ : ℤ) * h - h + 1 := by
      nlinarith
    linarith [hb.1]
  have hu : ((h - 1 - x₂ : ℕ) : ℤ) = (h : ℤ) - 1 - x₂ := by omega
  have hv : ((h - y₃ - 0 : ℕ) : ℤ) = (h : ℤ) - y₃ := by omega
  refine mem_greedyBhFourForbidden_of_shift hh hb_pos (x₂ := x₂) (y₂ := 0) (y₃ := y₃)
    hx₂_le (by omega) (by simp) ?_ ?_
  · rw [hu]; simp only [Nat.cast_zero, zero_sub, neg_mul]; linarith [hb.1]
  · rw [hv]; simp only [Nat.cast_zero, zero_sub, neg_mul]; linarith [hb.2]

/-- Coalesced union over `0 ≤ x₂ ≤ h - y₃` of the `y₂ = 0` collision intervals inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h` for `2 ≤ h` and `1 ≤ y₃ ≤ h`. -/
theorem Icc_xint_subset_greedyBhFourForbidden {h y₃ : ℕ} (hh : 2 ≤ h) (hy₃_pos : 1 ≤ y₃)
    (hy₃_le : y₃ ≤ h) :
    Set.Icc ((y₃ : ℤ) * (h ^ 2 + 2 * h + 1) - h ^ 2 - h + 1)
      ((y₃ : ℤ) * (h ^ 2 + h) + h) ⊆ greedyBhFourForbidden h := by
  let L : ℕ → ℤ := fun x₂ ↦ (y₃ : ℤ) * (h ^ 2 + h + 1) - (x₂ : ℤ) * h - h + 1
  let R : ℕ → ℤ := fun x₂ ↦ (y₃ : ℤ) * (h ^ 2 + h + 1) - (x₂ : ℤ) * (h + 1) + h - y₃
  have hsub : Set.Icc (L (h - y₃)) (R 0) ⊆ greedyBhFourForbidden h := by
    refine Icc_subset_of_step_left L R (Nat.zero_le (h - y₃)) ?_ ?_
    · intro x₂ _ hx₂
      exact Icc_beqn_x_subset_greedyBhFourForbidden (by omega) hy₃_pos hy₃_le (by omega)
    · intro x₂ _ hx₂
      have hx₂_int : (x₂ : ℤ) + y₃ + 1 ≤ h := by omega
      dsimp [L, R]
      linarith
  have hLtop : L (h - y₃) = (y₃ : ℤ) * (h ^ 2 + 2 * h + 1) - h ^ 2 - h + 1 := by
    have hcast : ((h - y₃ : ℕ) : ℤ) = (h : ℤ) - y₃ := by omega
    dsimp [L]; rw [hcast]; ring
  have hR0 : R 0 = (y₃ : ℤ) * (h ^ 2 + h) + h := by dsimp [R]; ring
  rwa [hLtop, hR0] at hsub

/-- The combined forbidden integer interval
`I(y₃) = [y₃ * (h ^ 2 + 2 * h + 1) - h ^ 2 - h + 1, y₃ * h ^ 2 + h ^ 2 + h]`. -/
def greedyBhFourInterval (h y₃ : ℕ) : Set ℤ :=
  Set.Icc ((y₃ : ℤ) * (h ^ 2 + 2 * h + 1) - h ^ 2 - h + 1) ((y₃ : ℤ) * h ^ 2 + h ^ 2 + h)

/-- Explicit `Set.Icc` unfolding of `Papers.arxiv_2311_14021.greedyBhFourInterval`. -/
theorem greedyBhFourInterval_def (h y₃ : ℕ) :
    greedyBhFourInterval h y₃ =
      Set.Icc ((y₃ : ℤ) * (h ^ 2 + 2 * h + 1) - h ^ 2 - h + 1)
        ((y₃ : ℤ) * h ^ 2 + h ^ 2 + h) :=
  rfl

@[simp, grind =]
theorem mem_greedyBhFourInterval_iff {h y₃ : ℕ} {b : ℤ} :
    b ∈ greedyBhFourInterval h y₃ ↔
      (y₃ : ℤ) * (h ^ 2 + 2 * h + 1) - h ^ 2 - h + 1 ≤ b ∧
        b ≤ (y₃ : ℤ) * h ^ 2 + h ^ 2 + h :=
  Set.mem_Icc

/-- For `2 ≤ h` and `1 ≤ y₃ ≤ h`, the combined interval
`Papers.arxiv_2311_14021.greedyBhFourInterval h y₃` lies inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h`. -/
theorem greedyBhFourInterval_subset_greedyBhFourForbidden {h y₃ : ℕ} (hh : 2 ≤ h)
    (hy₃_pos : 1 ≤ y₃) (hy₃_le : y₃ ≤ h) :
    greedyBhFourInterval h y₃ ⊆ greedyBhFourForbidden h := by
  rw [greedyBhFourInterval_def]
  refine Icc_union_subset (Icc_xint_subset_greedyBhFourForbidden hh hy₃_pos hy₃_le)
    (Icc_yint_subset_greedyBhFourForbidden hh hy₃_pos hy₃_le) ?_
  have hy₃_int : (y₃ : ℤ) ≤ h := by exact_mod_cast hy₃_le
  linarith

/-! ### Parity-Split Interval Unions and Terminal Blocks -/

/-- For odd `h ≥ 3`, coalescing `Papers.arxiv_2311_14021.greedyBhFourInterval h y₃` across
`1 ≤ y₃ ≤ (h + 1) / 2` covers `[h + 2, (h ^ 3 + 3 * h ^ 2 + 2 * h) / 2]` inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h`. -/
theorem Icc_odd_union_subset_greedyBhFourForbidden {h : ℕ} (hh : 3 ≤ h) (hodd : Odd h) :
    Set.Icc ((h : ℤ) + 2) (((h : ℤ) ^ 3 + 3 * h ^ 2 + 2 * h) / 2) ⊆
      greedyBhFourForbidden h := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  let L : ℕ → ℤ := fun y₃ ↦
    (y₃ : ℤ) * ((2 * k + 1 : ℕ) ^ 2 + 2 * (2 * k + 1 : ℕ) + 1) -
      (2 * k + 1 : ℕ) ^ 2 - (2 * k + 1 : ℕ) + 1
  let R : ℕ → ℤ := fun y₃ ↦
    (y₃ : ℤ) * (2 * k + 1 : ℕ) ^ 2 + (2 * k + 1 : ℕ) ^ 2 + (2 * k + 1 : ℕ)
  have hsub : Set.Icc (L 1) (R (k + 1)) ⊆ greedyBhFourForbidden (2 * k + 1) := by
    refine Icc_subset_of_step_right L R (by omega) ?_ ?_
    · intro y₃ hy₃_lo hy₃_hi
      simpa only [L, R, greedyBhFourInterval_def] using
        greedyBhFourInterval_subset_greedyBhFourForbidden (h := 2 * k + 1) (by omega)
          hy₃_lo (by omega)
    · intro y₃ _ hy₃_lt
      have hy₃_le : (y₃ : ℤ) ≤ k := by omega
      dsimp [L, R]
      nlinarith
  have hL1 : L 1 = ((2 * k + 1 : ℕ) : ℤ) + 2 := by dsimp [L]; ring
  have hRtop : R (k + 1) =
      (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
        2 * ((2 * k + 1 : ℕ) : ℤ)) / 2 := by
    have hnum : (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
        2 * ((2 * k + 1 : ℕ) : ℤ)) = 2 * R (k + 1) := by
      dsimp [R]; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  rwa [hL1, hRtop] at hsub

/-- For odd `h ≥ 3`, the terminal `y₂ = 0` block at `y₃ = (h + 3) / 2` and `x₂ = (h + 1) / 2`
covers `[(h ^ 3 + 3 * h ^ 2 + h + 5) / 2, (h ^ 3 + 3 * h ^ 2 + 3 * h - 1) / 2]` inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h`. -/
theorem Icc_odd_terminal_subset_greedyBhFourForbidden {h : ℕ} (hh : 3 ≤ h) (hodd : Odd h) :
    Set.Icc (((h : ℤ) ^ 3 + 3 * h ^ 2 + h + 5) / 2)
      (((h : ℤ) ^ 3 + 3 * h ^ 2 + 3 * h - 1) / 2) ⊆ greedyBhFourForbidden h := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  have hsub := Icc_beqn_x_subset_greedyBhFourForbidden (h := 2 * k + 1)
    (y₃ := k + 2) (x₂ := k + 1) (by omega) (by omega) (by omega) (by omega)
  have hL :
      ((k + 2 : ℕ) : ℤ) * ((2 * k + 1 : ℕ) ^ 2 + (2 * k + 1 : ℕ) + 1) -
          ((k + 1 : ℕ) : ℤ) * (2 * k + 1 : ℕ) - (2 * k + 1 : ℕ) + 1 =
        (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
          ((2 * k + 1 : ℕ) : ℤ) + 5) / 2 := by
    have hnum :
        (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
            ((2 * k + 1 : ℕ) : ℤ) + 5) =
          2 * (((k + 2 : ℕ) : ℤ) * ((2 * k + 1 : ℕ) ^ 2 + (2 * k + 1 : ℕ) + 1) -
            ((k + 1 : ℕ) : ℤ) * (2 * k + 1 : ℕ) - (2 * k + 1 : ℕ) + 1) := by
      push_cast; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hR :
      ((k + 2 : ℕ) : ℤ) * ((2 * k + 1 : ℕ) ^ 2 + (2 * k + 1 : ℕ) + 1) -
          ((k + 1 : ℕ) : ℤ) * ((2 * k + 1 : ℕ) + 1) + (2 * k + 1 : ℕ) - (k + 2 : ℕ) =
        (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
          3 * ((2 * k + 1 : ℕ) : ℤ) - 1) / 2 := by
    have hnum :
        (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
            3 * ((2 * k + 1 : ℕ) : ℤ) - 1) =
          2 * (((k + 2 : ℕ) : ℤ) * ((2 * k + 1 : ℕ) ^ 2 + (2 * k + 1 : ℕ) + 1) -
            ((k + 1 : ℕ) : ℤ) * ((2 * k + 1 : ℕ) + 1) + (2 * k + 1 : ℕ) - (k + 2 : ℕ)) := by
      push_cast; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  rwa [hL, hR] at hsub

/-- For odd `h ≥ 3`, the interval `[h + 2, (h ^ 3 + 3 * h ^ 2 + 3 * h - 1) / 2]` is contained in
`Papers.arxiv_2311_14021.greedyBhFourForbidden h`. -/
theorem Icc_odd_subset_greedyBhFourForbidden {h : ℕ} (hh : 3 ≤ h) (hodd : Odd h) :
    Set.Icc ((h : ℤ) + 2) (((h : ℤ) ^ 3 + 3 * h ^ 2 + 3 * h - 1) / 2) ⊆
      greedyBhFourForbidden h := by
  refine Icc_union_subset (Icc_odd_union_subset_greedyBhFourForbidden hh hodd)
    (Icc_odd_terminal_subset_greedyBhFourForbidden hh hodd) ?_
  obtain ⟨k, rfl⟩ := hodd
  have hk : (1 : ℤ) ≤ k := by omega
  have h1 : (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
      ((2 * k + 1 : ℕ) : ℤ) + 5) / 2 =
      4 * (k : ℤ) ^ 3 + 12 * (k : ℤ) ^ 2 + 10 * k + 5 := by
    have hnum : (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
        ((2 * k + 1 : ℕ) : ℤ) + 5) =
        2 * (4 * (k : ℤ) ^ 3 + 12 * (k : ℤ) ^ 2 + 10 * k + 5) := by
      push_cast; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
      2 * ((2 * k + 1 : ℕ) : ℤ)) / 2 =
      4 * (k : ℤ) ^ 3 + 12 * (k : ℤ) ^ 2 + 11 * k + 3 := by
    have hnum : (((2 * k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((2 * k + 1 : ℕ) : ℤ) ^ 2 +
        2 * ((2 * k + 1 : ℕ) : ℤ)) =
        2 * (4 * (k : ℤ) ^ 3 + 12 * (k : ℤ) ^ 2 + 11 * k + 3) := by
      push_cast; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith

/-- For even `h ≥ 2`, coalescing `Papers.arxiv_2311_14021.greedyBhFourInterval h y₃` across
`1 ≤ y₃ ≤ h / 2` covers `[h + 2, (h ^ 3 + 2 * h ^ 2 + 2 * h) / 2]` inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h`. -/
theorem Icc_even_union_subset_greedyBhFourForbidden {h : ℕ} (hh : 2 ≤ h) (heven : Even h) :
    Set.Icc ((h : ℤ) + 2) (((h : ℤ) ^ 3 + 2 * h ^ 2 + 2 * h) / 2) ⊆
      greedyBhFourForbidden h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k := by
    obtain ⟨k, rfl⟩ := heven; exact ⟨k, (Nat.two_mul k).symm⟩
  have hk : 1 ≤ k := by omega
  let L : ℕ → ℤ := fun y₃ ↦
    (y₃ : ℤ) * ((2 * k : ℕ) ^ 2 + 2 * (2 * k : ℕ) + 1) -
      (2 * k : ℕ) ^ 2 - (2 * k : ℕ) + 1
  let R : ℕ → ℤ := fun y₃ ↦
    (y₃ : ℤ) * (2 * k : ℕ) ^ 2 + (2 * k : ℕ) ^ 2 + (2 * k : ℕ)
  have hsub : Set.Icc (L 1) (R k) ⊆ greedyBhFourForbidden (2 * k) := by
    refine Icc_subset_of_step_right L R hk ?_ ?_
    · intro y₃ hy₃_lo hy₃_hi
      simpa only [L, R, greedyBhFourInterval_def] using
        greedyBhFourInterval_subset_greedyBhFourForbidden (h := 2 * k) (by omega)
          hy₃_lo (by omega)
    · intro y₃ _ hy₃_lt
      have hy₃_le : (y₃ : ℤ) + 1 ≤ k := by omega
      dsimp [L, R]
      nlinarith
  have hL1 : L 1 = ((2 * k : ℕ) : ℤ) + 2 := by dsimp [L]; ring
  have hRtop : R k =
      (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
        2 * ((2 * k : ℕ) : ℤ)) / 2 := by
    have hnum : (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
        2 * ((2 * k : ℕ) : ℤ)) = 2 * R k := by
      dsimp [R]; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  rwa [hL1, hRtop] at hsub

/-- For even `h ≥ 2`, the terminal `y₂ = 0` block at `y₃ = (h + 2) / 2` and `x₂ = h / 2` covers
`[(h ^ 3 + 2 * h ^ 2 + h + 4) / 2, (h ^ 3 + 2 * h ^ 2 + 3 * h) / 2]` inside
`Papers.arxiv_2311_14021.greedyBhFourForbidden h`. -/
theorem Icc_even_terminal_subset_greedyBhFourForbidden {h : ℕ} (hh : 2 ≤ h) (heven : Even h) :
    Set.Icc (((h : ℤ) ^ 3 + 2 * h ^ 2 + h + 4) / 2)
      (((h : ℤ) ^ 3 + 2 * h ^ 2 + 3 * h) / 2) ⊆ greedyBhFourForbidden h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k := by
    obtain ⟨k, rfl⟩ := heven; exact ⟨k, (Nat.two_mul k).symm⟩
  have hk : 1 ≤ k := by omega
  have hsub := Icc_beqn_x_subset_greedyBhFourForbidden (h := 2 * k)
    (y₃ := k + 1) (x₂ := k) (by omega) (by omega) (by omega) (by omega)
  have hL :
      ((k + 1 : ℕ) : ℤ) * ((2 * k : ℕ) ^ 2 + (2 * k : ℕ) + 1) -
          (k : ℤ) * (2 * k : ℕ) - (2 * k : ℕ) + 1 =
        (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
          ((2 * k : ℕ) : ℤ) + 4) / 2 := by
    have hnum :
        (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
            ((2 * k : ℕ) : ℤ) + 4) =
          2 * (((k + 1 : ℕ) : ℤ) * ((2 * k : ℕ) ^ 2 + (2 * k : ℕ) + 1) -
            (k : ℤ) * (2 * k : ℕ) - (2 * k : ℕ) + 1) := by
      push_cast; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hR :
      ((k + 1 : ℕ) : ℤ) * ((2 * k : ℕ) ^ 2 + (2 * k : ℕ) + 1) -
          (k : ℤ) * ((2 * k : ℕ) + 1) + (2 * k : ℕ) - (k + 1 : ℕ) =
        (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
          3 * ((2 * k : ℕ) : ℤ)) / 2 := by
    have hnum :
        (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
            3 * ((2 * k : ℕ) : ℤ)) =
          2 * (((k + 1 : ℕ) : ℤ) * ((2 * k : ℕ) ^ 2 + (2 * k : ℕ) + 1) -
            (k : ℤ) * ((2 * k : ℕ) + 1) + (2 * k : ℕ) - (k + 1 : ℕ)) := by
      push_cast; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  rwa [hL, hR] at hsub

/-- For even `h ≥ 2`, the interval `[h + 2, (h ^ 3 + 2 * h ^ 2 + 3 * h) / 2]` is contained in
`Papers.arxiv_2311_14021.greedyBhFourForbidden h`. -/
theorem Icc_even_subset_greedyBhFourForbidden {h : ℕ} (hh : 2 ≤ h) (heven : Even h) :
    Set.Icc ((h : ℤ) + 2) (((h : ℤ) ^ 3 + 2 * h ^ 2 + 3 * h) / 2) ⊆
      greedyBhFourForbidden h := by
  refine Icc_union_subset (Icc_even_union_subset_greedyBhFourForbidden hh heven)
    (Icc_even_terminal_subset_greedyBhFourForbidden hh heven) ?_
  obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k := by
    obtain ⟨k, rfl⟩ := heven; exact ⟨k, (Nat.two_mul k).symm⟩
  have hk : (1 : ℤ) ≤ k := by omega
  have h1 : (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
      ((2 * k : ℕ) : ℤ) + 4) / 2 =
      4 * (k : ℤ) ^ 3 + 4 * (k : ℤ) ^ 2 + k + 2 := by
    have hnum : (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
        ((2 * k : ℕ) : ℤ) + 4) =
        2 * (4 * (k : ℤ) ^ 3 + 4 * (k : ℤ) ^ 2 + k + 2) := by
      push_cast; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  have h2 : (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
      2 * ((2 * k : ℕ) : ℤ)) / 2 =
      4 * (k : ℤ) ^ 3 + 4 * (k : ℤ) ^ 2 + 2 * k := by
    have hnum : (((2 * k : ℕ) : ℤ) ^ 3 + 2 * ((2 * k : ℕ) : ℤ) ^ 2 +
        2 * ((2 * k : ℕ) : ℤ)) =
        2 * (4 * (k : ℤ) ^ 3 + 4 * (k : ℤ) ^ 2 + 2 * k) := by
      push_cast; ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith

/-! ### Exact Parity Divisibility Guards and Lower Bound on $a_4(h)$ -/

/-- For odd `h`, the odd-branch cubic numerator `h ^ 3 + 3 * h ^ 2 + 3 * h + 1` is divisible by
`2`. -/
theorem two_dvd_cube_odd_numer {h : ℕ} (hh : Odd h) :
    2 ∣ h ^ 3 + 3 * h ^ 2 + 3 * h + 1 := by
  obtain ⟨k, rfl⟩ := hh
  exact ⟨4 * k ^ 3 + 12 * k ^ 2 + 12 * k + 4, by ring⟩

/-- For even `h`, the even-branch cubic numerator `h ^ 3 + 2 * h ^ 2 + 3 * h + 2` is divisible by
`2`. -/
theorem two_dvd_cube_even_numer {h : ℕ} (hh : Even h) :
    2 ∣ h ^ 3 + 2 * h ^ 2 + 3 * h + 2 := by
  obtain ⟨k, rfl⟩ := hh
  exact ⟨4 * k ^ 3 + 4 * k ^ 2 + 3 * k + 1, by ring⟩

/-- Lower bound for `Nat.greedyBhSeq h 4` when `h ≥ 2` is odd:
`(h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2 ≤ Nat.greedyBhSeq h 4`. -/
theorem greedyBhSeq_four_ge_of_odd {h : ℕ} (hh : 2 ≤ h) (hodd : Odd h) :
    (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2 ≤ Nat.greedyBhSeq h 4 := by
  have hh3 : 3 ≤ h := by obtain ⟨k, rfl⟩ := hodd; omega
  have hcover : Set.Icc (1 : ℤ) (((h : ℤ) ^ 3 + 3 * h ^ 2 + 3 * h - 1) / 2) ⊆
      greedyBhFourForbidden h := by
    refine Icc_union_subset (Icc_one_greedyBhSeq_three_subset_greedyBhFourForbidden (by omega))
      (Icc_odd_subset_greedyBhFourForbidden hh3 hodd) ?_
    nlinarith
  obtain ⟨m, hm⟩ := two_dvd_cube_odd_numer hodd
  have hdiv_nat : (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2 = m := by omega
  have hdiv_int : (((h : ℤ) ^ 3 + 3 * h ^ 2 + 3 * h - 1) / 2) = (m : ℤ) - 1 := by
    have hm_int : (h : ℤ) ^ 3 + 3 * h ^ 2 + 3 * h + 1 = 2 * (m : ℤ) := by exact_mod_cast hm
    have hnum : (h : ℤ) ^ 3 + 3 * h ^ 2 + 3 * h - 1 = 2 * ((m : ℤ) - 1) := by linarith
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv_nat]
  by_contra hlt
  have hpos : 1 ≤ Nat.greedyBhSeq h 4 := Nat.greedyBhSeq_pos (by omega)
  have hmem : (Nat.greedyBhSeq h 4 : ℤ) ∈
      Set.Icc (1 : ℤ) (((h : ℤ) ^ 3 + 3 * h ^ 2 + 3 * h - 1) / 2) := by
    rw [hdiv_int]
    exact ⟨by exact_mod_cast hpos, by omega⟩
  exact (mem_greedyBhFourForbidden_iff.mp (hcover hmem)).2 rfl

/-- Lower bound for `Nat.greedyBhSeq h 4` when `h ≥ 2` is even:
`(h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 ≤ Nat.greedyBhSeq h 4`. -/
theorem greedyBhSeq_four_ge_of_even {h : ℕ} (hh : 2 ≤ h) (heven : Even h) :
    (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 ≤ Nat.greedyBhSeq h 4 := by
  have hcover : Set.Icc (1 : ℤ) (((h : ℤ) ^ 3 + 2 * h ^ 2 + 3 * h) / 2) ⊆
      greedyBhFourForbidden h := by
    refine Icc_union_subset (Icc_one_greedyBhSeq_three_subset_greedyBhFourForbidden (by omega))
      (Icc_even_subset_greedyBhFourForbidden hh heven) ?_
    nlinarith
  obtain ⟨m, hm⟩ := two_dvd_cube_even_numer heven
  have hdiv_nat : (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 = m := by omega
  have hdiv_int : (((h : ℤ) ^ 3 + 2 * h ^ 2 + 3 * h) / 2) = (m : ℤ) - 1 := by
    have hm_int : (h : ℤ) ^ 3 + 2 * h ^ 2 + 3 * h + 2 = 2 * (m : ℤ) := by exact_mod_cast hm
    have hnum : (h : ℤ) ^ 3 + 2 * h ^ 2 + 3 * h = 2 * ((m : ℤ) - 1) := by linarith
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv_nat]
  by_contra hlt
  have hpos : 1 ≤ Nat.greedyBhSeq h 4 := Nat.greedyBhSeq_pos (by omega)
  have hmem : (Nat.greedyBhSeq h 4 : ℤ) ∈
      Set.Icc (1 : ℤ) (((h : ℤ) ^ 3 + 2 * h ^ 2 + 3 * h) / 2) := by
    rw [hdiv_int]
    exact ⟨by exact_mod_cast hpos, by omega⟩
  exact (mem_greedyBhFourForbidden_iff.mp (hcover hmem)).2 rfl

/-- For every integer `h ≥ 2`, the fourth positive element `Nat.greedyBhSeq h 4` of the greedy
$B_h$-set is at least `(h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2` when `h` is odd and at least
`(h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2` when `h` is even. -/
theorem greedyBhSeq_four_ge {h : ℕ} (hh : 2 ≤ h) :
    (if Odd h then (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2
     else (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2) ≤ Nat.greedyBhSeq h 4 := by
  split_ifs with hodd
  · exact greedyBhSeq_four_ge_of_odd hh hodd
  · exact greedyBhSeq_four_ge_of_even hh (Nat.not_odd_iff_even.mp hodd)

/-- Exact rational-division formulation of the lower bound on `Nat.greedyBhSeq h 4` for `2 ≤ h`. -/
theorem cast_greedyBhSeq_four_ge_rat {h : ℕ} (hh : 2 ≤ h) :
    (if Odd h then ((h : ℚ) ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2
     else ((h : ℚ) ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2) ≤ (Nat.greedyBhSeq h 4 : ℚ) := by
  split_ifs with hodd
  · obtain ⟨m, hm⟩ := two_dvd_cube_odd_numer hodd
    have hge : m ≤ Nat.greedyBhSeq h 4 := by
      have := greedyBhSeq_four_ge_of_odd hh hodd; omega
    have hm_rat : ((h : ℚ) ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2 = (m : ℚ) := by
      have : (h : ℚ) ^ 3 + 3 * h ^ 2 + 3 * h + 1 = 2 * (m : ℚ) := by exact_mod_cast hm
      linarith
    rw [hm_rat]
    exact_mod_cast hge
  · have heven : Even h := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := two_dvd_cube_even_numer heven
    have hge : m ≤ Nat.greedyBhSeq h 4 := by
      have := greedyBhSeq_four_ge_of_even hh heven; omega
    have hm_rat : ((h : ℚ) ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 = (m : ℚ) := by
      have : (h : ℚ) ^ 3 + 2 * h ^ 2 + 3 * h + 2 = 2 * (m : ℚ) := by exact_mod_cast hm
      linarith
    rw [hm_rat]
    exact_mod_cast hge

end Papers.arxiv_2311_14021
