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

public import Papers.arxiv_2308_06694.PartizanGame

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Partizan Chocolate Bar Games: Structural Lemmas and Candidate Outcome Sets

This module develops the arithmetic partition, square-count inequalities, width-1 strip move
characterizations, candidate outcome-class sets, and initial closure properties for the Partizan
Restricted Chocolate Bar Game:

1. **Positive-integer dyadic-odd partition**: partitions `{x : ℕ | 1 ≤ x}` into `{1}`,
   `natSet1`, `natSet2`, and `natSet3` according to the odd part of `x + 1` (`2 * p + 5`, `1` with
   exponent at least `2`, or `3`), and proves pairwise disjointness.
2. **More-than-half square count inequalities**: proves that whenever two pieces have the same
   dimension `m ≥ 2` along the cut and unequal orthogonal lengths `b < a`, the larger piece has
   strictly more black squares (`blackCount_lt_of_lt`) and strictly more white squares
   (`whiteCount_lt_of_lt`), yielding `leftStep_bar_of_ge_two` and `rightStep_bar_of_ge_two`.
3. **Width-1 strip move characterizations and source counterexamples**: characterizes all legal Left
   and Right moves from `(4 * n + 1, 1, false)` (for `1 ≤ n`) and `(4 * n + 3, 1, false)` (for
   all `n`), accounting for the color inversion on the bottom piece of odd-height cuts and the
   terminal `n = 0` case, together with explicit counterexamples to the un-repaired source text.
4. **Candidate outcome sets**: defines `partizanPa`, `partizanPb`, `partizanPc`, `partizanP`,
   `partizanL1`, `partizanL2`, `partizanL`, `partizanR1`, `partizanR2`, `partizanR`, and
   `partizanN`, together with membership characterizations, color-flip and transpose symmetries,
   pairwise disjointness, and four-way partition (`partizan_partition`).
5. **Membership in `partizanN` and step invariants for `partizanL` and `partizanR`**: verifies
   membership of `(3, 1, s)` and `(2 * n, 1, s)` (`2 ≤ n`) in `partizanN`, and proves the
   one-step transition invariants `decideLorR_left_of_mem_L`, `decideLorR_right_of_mem_R`,
   `decideLorR_right_of_mem_L`, and `decideLorR_left_of_mem_R`.

## Main declarations

- `natSet1`, `natSet2`, `natSet3`, `posNat_eq_union`, `posNat_cases`: dyadic-odd partition of
  positive natural numbers and pairwise disjointness theorems.
- `blackCount_lt_of_lt`, `whiteCount_lt_of_lt`, `blackCount_lt_of_lt_horiz`,
  `whiteCount_lt_of_lt_horiz`, `leftStep_bar_of_ge_two`, `rightStep_bar_of_ge_two`:
  strictly larger piece square-count dominance when the shared dimension is at least `2`.
- `leftStep_four_mul_add_one_iff`, `rightStep_four_mul_add_one_iff`,
  `rightStep_four_mul_add_three_iff`, `lemmaforheight1_counterexample_five_left`,
  `lemmaforheight1_counterexample_five_right`, `lemmaforheight1_counterexample_three_right`,
  `lemmaforheight1_counterexample_zero`: width-1 strip move characterizations and counterexamples.
- `partizanP`, `partizanL`, `partizanR`, `partizanN`, `partizan_partition`: candidate outcome sets,
  symmetries, disjointness, and partition.
- `three_one_mem_partizanN`, `two_mul_one_mem_partizanN`, `decideLorR_left_of_mem_L`,
  `decideLorR_right_of_mem_R`, `decideLorR_right_of_mem_L`, `decideLorR_left_of_mem_R`:
  membership in `partizanN` and one-step transition invariants for `partizanL` and `partizanR`.

## Source correspondence

- Section `partizan1` (`main.tex`):
  - `allnatural` -> `posNat_eq_union`, `posNat_cases`, `natSet_disjoint_*`
  - `morethanhalf` and `remarkbigsmall` -> `blackCount_lt_of_lt`, `whiteCount_lt_of_lt`,
    `blackCount_lt_of_lt_horiz`, `whiteCount_lt_of_lt_horiz`, `leftStep_bar_of_ge_two`,
    `rightStep_bar_of_ge_two`
  - `lemmaforheight1` -> `leftStep_four_mul_add_one_iff`, `rightStep_four_mul_add_one_iff`,
    `rightStep_four_mul_add_three_iff`, and `lemmaforheight1_counterexample_*`
  - `partizanpposition`, `defofL`, `deofR`, `deofN` -> `partizanP`, `partizanL`, `partizanR`,
    `partizanN`
  - `belongtoN` -> `three_one_mem_partizanN`, `two_mul_one_mem_partizanN`
  - `decideLorR` -> `decideLorR_left_of_mem_L`, `decideLorR_right_of_mem_R`,
    `decideLorR_right_of_mem_L`, `decideLorR_left_of_mem_R`

## Formalization Notes

- In `lemmaforheight1` (`main.tex`), parts `(i)` and `(ii)` fail at
  `n = 0` (`(1, 1, 0)` admits no cut; Left eats the single square to reach `empty` and Right has
  no move), and all three parts `(i)`–`(iii)` omit the bottom sub-bars `(k, 1, 1)` with top-left
  black square (`true`) obtained by cutting off an odd-height white-top top piece and eating it
  (for example, cutting `(5, 1, 0)` into `(1, 1, 0)` and `(4, 1, 1)`, or `(3, 1, 0)` into
  `(1, 1, 0)` and `(2, 1, 1)`).
- In `belongtoN(ii)`, the text writes `n ∈ \mathcal{N}` instead of `n ∈ \mathbb{N}` for `n ≥ 2`.
- In `decideLorR(iii.1)`, the upper bound on `2m + 3` in the range `2m + 3, ..., 4m + 4` is `5`
  rather than `> 5` when `m = 1` (`2 * 1 + 3 = 5`, which still belongs to `\mathcal{L}`), and the
  even-height moves include `(2k, 1, 1)` as well as `(2k, 1, 0)`, both belonging to `\mathcal{N}`.
-/

@[expose] public section

namespace Papers.arxiv_2308_06694

/-! ### 1. Positive-integer dyadic-odd partition -/

/-- Natural numbers `x` such that `x + 1 = 2 ^ s * (2 * p + 5)` for some `s, p : ℕ`. -/
def natSet1 : Set ℕ := {x : ℕ | ∃ s p : ℕ, x = 2 ^ s * (2 * p + 5) - 1}

/-- Natural numbers `x` such that `x + 1 = 2 ^ s * 4` for some `s : ℕ`. -/
def natSet2 : Set ℕ := {x : ℕ | ∃ s : ℕ, x = 2 ^ s * 4 - 1}

/-- Natural numbers `x` such that `x + 1 = 2 ^ s * 3` for some `s : ℕ`. -/
def natSet3 : Set ℕ := {x : ℕ | ∃ s : ℕ, x = 2 ^ s * 3 - 1}

/-- Definitional unfolding of `natSet1`. -/
theorem natSet1_def : natSet1 = {x : ℕ | ∃ s p : ℕ, x = 2 ^ s * (2 * p + 5) - 1} := rfl

/-- Definitional unfolding of `natSet2`. -/
theorem natSet2_def : natSet2 = {x : ℕ | ∃ s : ℕ, x = 2 ^ s * 4 - 1} := rfl

/-- Definitional unfolding of `natSet3`. -/
theorem natSet3_def : natSet3 = {x : ℕ | ∃ s : ℕ, x = 2 ^ s * 3 - 1} := rfl

@[simp]
theorem mem_natSet1_iff {x : ℕ} :
    x ∈ natSet1 ↔ ∃ s p : ℕ, x = 2 ^ s * (2 * p + 5) - 1 := Iff.rfl

@[simp]
theorem mem_natSet2_iff {x : ℕ} :
    x ∈ natSet2 ↔ ∃ s : ℕ, x = 2 ^ s * 4 - 1 := Iff.rfl

@[simp]
theorem mem_natSet3_iff {x : ℕ} :
    x ∈ natSet3 ↔ ∃ s : ℕ, x = 2 ^ s * 3 - 1 := Iff.rfl

private theorem two_pow_mul_odd_inj {s₁ k₁ s₂ k₂ : ℕ}
    (hk₁ : ¬ 2 ∣ k₁) (hk₂ : ¬ 2 ∣ k₂)
    (h : 2 ^ s₁ * k₁ = 2 ^ s₂ * k₂) : s₁ = s₂ ∧ k₁ = k₂ := by
  have hk : k₁ = k₂ := by
    have hc := congrArg (fun n ↦ ordCompl[2] n) h
    rwa [Nat.ordCompl_pow_mul_of_not_dvd s₁ Nat.prime_two hk₁,
      Nat.ordCompl_pow_mul_of_not_dvd s₂ Nat.prime_two hk₂] at hc
  subst hk
  have hkpos : 0 < k₁ := Nat.pos_of_ne_zero fun h0 ↦ hk₁ (h0 ▸ dvd_zero 2)
  have hp : 2 ^ s₁ = 2 ^ s₂ := Nat.eq_of_mul_eq_mul_right hkpos h
  exact ⟨Nat.pow_right_injective (by decide) hp, rfl⟩

/-- Every element of `natSet1` is at least `4`. -/
theorem four_le_of_mem_natSet1 {x : ℕ} (hx : x ∈ natSet1) : 4 ≤ x := by
  rcases hx with ⟨s, p, rfl⟩
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h2 : 5 ≤ 2 * p + 5 := by omega
  have h3 : 5 ≤ 2 ^ s * (2 * p + 5) := by
    simpa using Nat.mul_le_mul h1 h2
  omega

/-- Every element of `natSet2` is at least `3`. -/
theorem three_le_of_mem_natSet2 {x : ℕ} (hx : x ∈ natSet2) : 3 ≤ x := by
  rcases hx with ⟨s, rfl⟩
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

/-- Every element of `natSet3` is at least `2`. -/
theorem two_le_of_mem_natSet3 {x : ℕ} (hx : x ∈ natSet3) : 2 ≤ x := by
  rcases hx with ⟨s, rfl⟩
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  omega

/-- Every positive natural number belongs to `{1}`, `natSet1`, `natSet2`, or `natSet3`. -/
theorem posNat_cases {x : ℕ} (hx : 1 ≤ x) :
    x = 1 ∨ x ∈ natSet1 ∨ x ∈ natSet2 ∨ x ∈ natSet3 := by
  set n := x + 1
  have hn : n ≠ 0 := by omega
  set s := n.factorization 2
  set k := ordCompl[2] n
  have hdecomp : 2 ^ s * k = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hk_not_dvd : ¬ 2 ∣ k := Nat.not_dvd_ordCompl Nat.prime_two hn
  rcases Nat.even_or_odd k with ⟨j, hk_eq⟩ | ⟨j, hk_eq⟩
  · exact False.elim (hk_not_dvd ⟨j, by omega⟩)
  · rcases j with _ | _ | j
    · rw [hk_eq, mul_zero, zero_add, mul_one] at hdecomp
      rcases s with _ | _ | s'
      · rw [pow_zero] at hdecomp
        omega
      · rw [pow_one] at hdecomp
        exact Or.inl (by omega)
      · refine Or.inr (Or.inr (Or.inl ⟨s', ?_⟩))
        have hpow : 2 ^ (s' + 2) = 2 ^ s' * 4 := by
          rw [pow_add]
          norm_num
        omega
    · rw [hk_eq] at hdecomp
      exact Or.inr (Or.inr (Or.inr ⟨s, by omega⟩))
    · refine Or.inr (Or.inl ⟨s, j, ?_⟩)
      have hk_eq' : k = 2 * j + 5 := by omega
      rw [hk_eq'] at hdecomp
      omega

/-- The set of positive natural numbers `{x : ℕ | 1 ≤ x}` equals
`{1} ∪ natSet1 ∪ natSet2 ∪ natSet3`. -/
theorem posNat_eq_union :
    {x : ℕ | 1 ≤ x} = ({1} : Set ℕ) ∪ natSet1 ∪ natSet2 ∪ natSet3 := by
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hx
    rcases posNat_cases hx with rfl | h | h | h
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro (((rfl | h) | h) | h)
    · exact le_rfl
    · exact le_trans (by decide) (four_le_of_mem_natSet1 h)
    · exact le_trans (by decide) (three_le_of_mem_natSet2 h)
    · exact le_trans (by decide) (two_le_of_mem_natSet3 h)

/-- `{1}` and `natSet1` are disjoint. -/
theorem natSet_disjoint_one_natSet1 : Disjoint ({1} : Set ℕ) natSet1 := by
  rw [Set.disjoint_left]
  rintro x rfl hx
  have h4 := four_le_of_mem_natSet1 hx
  omega

/-- `{1}` and `natSet2` are disjoint. -/
theorem natSet_disjoint_one_natSet2 : Disjoint ({1} : Set ℕ) natSet2 := by
  rw [Set.disjoint_left]
  rintro x rfl hx
  have h3 := three_le_of_mem_natSet2 hx
  omega

/-- `{1}` and `natSet3` are disjoint. -/
theorem natSet_disjoint_one_natSet3 : Disjoint ({1} : Set ℕ) natSet3 := by
  rw [Set.disjoint_left]
  rintro x rfl hx
  have h2 := two_le_of_mem_natSet3 hx
  omega

/-- `natSet1` and `natSet2` are disjoint. -/
theorem natSet_disjoint_natSet1_natSet2 : Disjoint natSet1 natSet2 := by
  rw [Set.disjoint_left]
  rintro x ⟨s₁, p, rfl⟩ ⟨s₂, h⟩
  have hp1 : 0 < 2 ^ s₁ * (2 * p + 5) := Nat.mul_pos (Nat.two_pow_pos s₁) (by omega)
  have hp2 : 0 < 2 ^ s₂ * 4 := Nat.mul_pos (Nat.two_pow_pos s₂) (by decide)
  have heq : 2 ^ s₁ * (2 * p + 5) = 2 ^ (s₂ + 2) * 1 := by
    have hpow : 2 ^ (s₂ + 2) * 1 = 2 ^ s₂ * 4 := by
      rw [pow_add]
      norm_num
    omega
  have ⟨_, hk⟩ := two_pow_mul_odd_inj (by omega) (by decide) heq
  omega

/-- `natSet1` and `natSet3` are disjoint. -/
theorem natSet_disjoint_natSet1_natSet3 : Disjoint natSet1 natSet3 := by
  rw [Set.disjoint_left]
  rintro x ⟨s₁, p, rfl⟩ ⟨s₂, h⟩
  have hp1 : 0 < 2 ^ s₁ * (2 * p + 5) := Nat.mul_pos (Nat.two_pow_pos s₁) (by omega)
  have hp2 : 0 < 2 ^ s₂ * 3 := Nat.mul_pos (Nat.two_pow_pos s₂) (by decide)
  have heq : 2 ^ s₁ * (2 * p + 5) = 2 ^ s₂ * 3 := by omega
  have ⟨_, hk⟩ := two_pow_mul_odd_inj (by omega) (by decide) heq
  omega

/-- `natSet2` and `natSet3` are disjoint. -/
theorem natSet_disjoint_natSet2_natSet3 : Disjoint natSet2 natSet3 := by
  rw [Set.disjoint_left]
  rintro x ⟨s₁, rfl⟩ ⟨s₂, h⟩
  have hp1 : 0 < 2 ^ s₁ * 4 := Nat.mul_pos (Nat.two_pow_pos s₁) (by decide)
  have hp2 : 0 < 2 ^ s₂ * 3 := Nat.mul_pos (Nat.two_pow_pos s₂) (by decide)
  have heq : 2 ^ (s₁ + 2) * 1 = 2 ^ s₂ * 3 := by
    have hpow : 2 ^ (s₁ + 2) * 1 = 2 ^ s₁ * 4 := by
      rw [pow_add]
      norm_num
    omega
  have ⟨_, hk⟩ := two_pow_mul_odd_inj (by decide) (by decide) heq
  omega

/-! ### 2. More-than-half square count inequalities -/

/-- When `m ≥ 2` and `1 ≤ b < a`, an `a × m` bar has strictly more black squares than a `b × m`
bar, regardless of top-left square colors. -/
theorem blackCount_lt_of_lt {a b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hm2 : 2 ≤ m) (hba : b < a)
    (ha : 1 ≤ a) (s t : Bool) :
    (PartizanChocoBar.bar b m hb hm t).blackCount <
      (PartizanChocoBar.bar a m ha hm s).blackCount := by
  simp only [blackCount_bar]
  suffices h : (b * m + 1) / 2 < (a * m) / 2 by
    cases s <;> cases t <;> simp <;> omega
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · omega
  · have hmul : (b + 1) * m ≤ a * m := Nat.mul_le_mul_right m hba
    have hadd : (b + 1) * m = b * m + m := by rw [Nat.add_mul, Nat.one_mul]
    have hbm : b * m + 3 ≤ a * m := by omega
    omega

/-- When `m ≥ 2` and `1 ≤ b < a`, an `a × m` bar has strictly more white squares than a `b × m`
bar, regardless of top-left square colors. -/
theorem whiteCount_lt_of_lt {a b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hm2 : 2 ≤ m) (hba : b < a)
    (ha : 1 ≤ a) (s t : Bool) :
    (PartizanChocoBar.bar b m hb hm t).whiteCount <
      (PartizanChocoBar.bar a m ha hm s).whiteCount := by
  have h1 : (PartizanChocoBar.bar b m hb hm t).whiteCount =
      (PartizanChocoBar.bar b m hb hm (!t)).blackCount := by
    rw [← blackCount_flipColor, flipColor_bar]
  have h2 : (PartizanChocoBar.bar a m ha hm s).whiteCount =
      (PartizanChocoBar.bar a m ha hm (!s)).blackCount := by
    rw [← blackCount_flipColor, flipColor_bar]
  rw [h1, h2]
  exact blackCount_lt_of_lt hb hm hm2 hba ha (!s) (!t)

/-- Horizontal analogue of `blackCount_lt_of_lt`: when `m ≥ 2` and `1 ≤ b < a`, an `m × a` bar has
strictly more black squares than an `m × b` bar. -/
theorem blackCount_lt_of_lt_horiz {a b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hm2 : 2 ≤ m)
    (hba : b < a) (ha : 1 ≤ a) (s t : Bool) :
    (PartizanChocoBar.bar m b hm hb t).blackCount <
      (PartizanChocoBar.bar m a hm ha s).blackCount := by
  have h1 : (PartizanChocoBar.bar m b hm hb t).blackCount =
      (PartizanChocoBar.bar b m hb hm t).blackCount := by
    rw [← blackCount_transpose, transpose_bar]
  have h2 : (PartizanChocoBar.bar m a hm ha s).blackCount =
      (PartizanChocoBar.bar a m ha hm s).blackCount := by
    rw [← blackCount_transpose, transpose_bar]
  rw [h1, h2]
  exact blackCount_lt_of_lt hb hm hm2 hba ha s t

/-- Horizontal analogue of `whiteCount_lt_of_lt`: when `m ≥ 2` and `1 ≤ b < a`, an `m × a` bar has
strictly more white squares than an `m × b` bar. -/
theorem whiteCount_lt_of_lt_horiz {a b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hm2 : 2 ≤ m)
    (hba : b < a) (ha : 1 ≤ a) (s t : Bool) :
    (PartizanChocoBar.bar m b hm hb t).whiteCount <
      (PartizanChocoBar.bar m a hm ha s).whiteCount := by
  have h1 : (PartizanChocoBar.bar m b hm hb t).whiteCount =
      (PartizanChocoBar.bar b m hb hm t).whiteCount := by
    rw [← whiteCount_transpose, transpose_bar]
  have h2 : (PartizanChocoBar.bar m a hm ha s).whiteCount =
      (PartizanChocoBar.bar a m ha hm s).whiteCount := by
    rw [← whiteCount_transpose, transpose_bar]
  rw [h1, h2]
  exact whiteCount_lt_of_lt hb hm hm2 hba ha s t

/-- In a valid cut of a bar with both dimensions at least `2`, the strictly smaller piece has
strictly fewer black squares than the strictly larger piece. -/
theorem blackCount_lt_of_hasCut_size_lt {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) {P₁ P₂ : PartizanChocoBar}
    (hcut : HasCut (.bar x y hx hy s) P₁ P₂) (hsize : P₁.size < P₂.size) :
    P₁.blackCount < P₂.blackCount := by
  cases hcut with
  | horiz _ _ _ _ _ a ha hax =>
    simp only [size_bar] at hsize
    have hlt : a < x - a := Nat.lt_of_mul_lt_mul_right hsize
    exact blackCount_lt_of_lt ha hy hy2 hlt (Nat.sub_pos_of_lt hax) _ _
  | vert _ _ _ _ _ c hc hcy =>
    simp only [size_bar] at hsize
    have hlt : c < y - c := Nat.lt_of_mul_lt_mul_left hsize
    exact blackCount_lt_of_lt_horiz hc hx hx2 hlt (Nat.sub_pos_of_lt hcy) _ _

/-- In a valid cut of a bar with both dimensions at least `2`, the strictly smaller piece has
strictly fewer white squares than the strictly larger piece. -/
theorem whiteCount_lt_of_hasCut_size_lt {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) {P₁ P₂ : PartizanChocoBar}
    (hcut : HasCut (.bar x y hx hy s) P₁ P₂) (hsize : P₁.size < P₂.size) :
    P₁.whiteCount < P₂.whiteCount := by
  cases hcut with
  | horiz _ _ _ _ _ a ha hax =>
    simp only [size_bar] at hsize
    have hlt : a < x - a := Nat.lt_of_mul_lt_mul_right hsize
    exact whiteCount_lt_of_lt ha hy hy2 hlt (Nat.sub_pos_of_lt hax) _ _
  | vert _ _ _ _ _ c hc hcy =>
    simp only [size_bar] at hsize
    have hlt : c < y - c := Nat.lt_of_mul_lt_mul_left hsize
    exact whiteCount_lt_of_lt_horiz hc hx hx2 hlt (Nat.sub_pos_of_lt hcy) _ _

private theorem blackCount_lt_of_hasCut_size_gt {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) {P₁ P₂ : PartizanChocoBar}
    (hcut : HasCut (.bar x y hx hy s) P₁ P₂) (hsize : P₂.size < P₁.size) :
    P₂.blackCount < P₁.blackCount := by
  cases hcut with
  | horiz _ _ _ _ _ a ha hax =>
    simp only [size_bar] at hsize
    have hlt : x - a < a := Nat.lt_of_mul_lt_mul_right hsize
    exact blackCount_lt_of_lt (Nat.sub_pos_of_lt hax) hy hy2 hlt ha _ _
  | vert _ _ _ _ _ c hc hcy =>
    simp only [size_bar] at hsize
    have hlt : y - c < c := Nat.lt_of_mul_lt_mul_left hsize
    exact blackCount_lt_of_lt_horiz (Nat.sub_pos_of_lt hcy) hx hx2 hlt hc _ _

private theorem whiteCount_lt_of_hasCut_size_gt {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) {P₁ P₂ : PartizanChocoBar}
    (hcut : HasCut (.bar x y hx hy s) P₁ P₂) (hsize : P₂.size < P₁.size) :
    P₂.whiteCount < P₁.whiteCount := by
  cases hcut with
  | horiz _ _ _ _ _ a ha hax =>
    simp only [size_bar] at hsize
    have hlt : x - a < a := Nat.lt_of_mul_lt_mul_right hsize
    exact whiteCount_lt_of_lt (Nat.sub_pos_of_lt hax) hy hy2 hlt ha _ _
  | vert _ _ _ _ _ c hc hcy =>
    simp only [size_bar] at hsize
    have hlt : y - c < c := Nat.lt_of_mul_lt_mul_left hsize
    exact whiteCount_lt_of_lt_horiz (Nat.sub_pos_of_lt hcy) hx hx2 hlt hc _ _

/-- Characterization of legal Left moves from a chocolate bar with height `x ≥ 2` and width
`y ≥ 2`: Left eats the strictly smaller piece if the cut pieces have unequal size, and compares
black square counts if the two pieces have equal size. -/
theorem leftStep_bar_of_ge_two {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) (q : PartizanChocoBar) :
    LeftStep (.bar x y hx hy s) q ↔
      ∃ P₁ P₂, HasCut (.bar x y hx hy s) P₁ P₂ ∧
        ((P₁.size < P₂.size ∧ q = P₂) ∨
         (P₂.size < P₁.size ∧ q = P₁) ∨
         (P₁.size = P₂.size ∧
           ((P₁.blackCount ≤ P₂.blackCount ∧ q = P₂) ∨
            (P₂.blackCount ≤ P₁.blackCount ∧ q = P₁)))) := by
  have hne : PartizanChocoBar.bar x y hx hy s ≠ .bar 1 1 le_rfl le_rfl false :=
    bar_ne_one_one_of_ne (Or.inl (by omega))
  rw [leftStep_bar_iff_of_ne hne]
  constructor
  · rintro ⟨P₁, P₂, hcut, ⟨hle, hq⟩ | ⟨hle, hq⟩⟩
    · rcases lt_trichotomy P₁.size P₂.size with hlt | heq | hgt
      · exact ⟨P₁, P₂, hcut, Or.inl ⟨hlt, hq⟩⟩
      · exact ⟨P₁, P₂, hcut, Or.inr (Or.inr ⟨heq, Or.inl ⟨hle, hq⟩⟩)⟩
      · have hlt := blackCount_lt_of_hasCut_size_gt hx2 hy2 hcut hgt
        omega
    · rcases lt_trichotomy P₁.size P₂.size with hlt | heq | hgt
      · have hlt' := blackCount_lt_of_hasCut_size_lt hx2 hy2 hcut hlt
        omega
      · exact ⟨P₁, P₂, hcut, Or.inr (Or.inr ⟨heq, Or.inr ⟨hle, hq⟩⟩)⟩
      · exact ⟨P₁, P₂, hcut, Or.inr (Or.inl ⟨hgt, hq⟩)⟩
  · rintro ⟨P₁, P₂, hcut, ⟨hlt, hq⟩ | ⟨hgt, hq⟩ | ⟨_, hcmp⟩⟩
    · rw [hq]
      exact ⟨P₁, P₂, hcut, Or.inl ⟨Nat.le_of_lt (blackCount_lt_of_hasCut_size_lt hx2 hy2 hcut hlt),
        rfl⟩⟩
    · rw [hq]
      exact ⟨P₁, P₂, hcut, Or.inr ⟨Nat.le_of_lt (blackCount_lt_of_hasCut_size_gt hx2 hy2 hcut hgt),
        rfl⟩⟩
    · exact ⟨P₁, P₂, hcut, hcmp⟩

/-- Characterization of legal Right moves from a chocolate bar with height `x ≥ 2` and width
`y ≥ 2`: Right eats the strictly smaller piece if the cut pieces have unequal size, and compares
white square counts if the two pieces have equal size. -/
theorem rightStep_bar_of_ge_two {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) (q : PartizanChocoBar) :
    RightStep (.bar x y hx hy s) q ↔
      ∃ P₁ P₂, HasCut (.bar x y hx hy s) P₁ P₂ ∧
        ((P₁.size < P₂.size ∧ q = P₂) ∨
         (P₂.size < P₁.size ∧ q = P₁) ∨
         (P₁.size = P₂.size ∧
           ((P₁.whiteCount ≤ P₂.whiteCount ∧ q = P₂) ∨
            (P₂.whiteCount ≤ P₁.whiteCount ∧ q = P₁)))) := by
  have hne : PartizanChocoBar.bar x y hx hy s ≠ .bar 1 1 le_rfl le_rfl true :=
    bar_ne_one_one_of_ne (Or.inl (by omega))
  rw [rightStep_bar_iff_of_ne hne]
  constructor
  · rintro ⟨P₁, P₂, hcut, ⟨hle, hq⟩ | ⟨hle, hq⟩⟩
    · rcases lt_trichotomy P₁.size P₂.size with hlt | heq | hgt
      · exact ⟨P₁, P₂, hcut, Or.inl ⟨hlt, hq⟩⟩
      · exact ⟨P₁, P₂, hcut, Or.inr (Or.inr ⟨heq, Or.inl ⟨hle, hq⟩⟩)⟩
      · have hlt := whiteCount_lt_of_hasCut_size_gt hx2 hy2 hcut hgt
        omega
    · rcases lt_trichotomy P₁.size P₂.size with hlt | heq | hgt
      · have hlt' := whiteCount_lt_of_hasCut_size_lt hx2 hy2 hcut hlt
        omega
      · exact ⟨P₁, P₂, hcut, Or.inr (Or.inr ⟨heq, Or.inr ⟨hle, hq⟩⟩)⟩
      · exact ⟨P₁, P₂, hcut, Or.inr (Or.inl ⟨hgt, hq⟩)⟩
  · rintro ⟨P₁, P₂, hcut, ⟨hlt, hq⟩ | ⟨hgt, hq⟩ | ⟨_, hcmp⟩⟩
    · rw [hq]
      exact ⟨P₁, P₂, hcut, Or.inl ⟨Nat.le_of_lt (whiteCount_lt_of_hasCut_size_lt hx2 hy2 hcut hlt),
        rfl⟩⟩
    · rw [hq]
      exact ⟨P₁, P₂, hcut, Or.inr ⟨Nat.le_of_lt (whiteCount_lt_of_hasCut_size_gt hx2 hy2 hcut hgt),
        rfl⟩⟩
    · exact ⟨P₁, P₂, hcut, hcmp⟩

/-! ### 3. Width-1 strip move characterizations and source counterexamples -/

private theorem decide_odd_even {a j : ℕ} (ha : a = j + j) : decide (Odd a) = false := by
  rw [Bool.eq_false_iff, ne_eq, decide_eq_true_eq, Nat.not_odd_iff_even]
  exact ⟨j, ha⟩

private theorem decide_odd_odd {a j : ℕ} (ha : a = 2 * j + 1) : decide (Odd a) = true :=
  decide_eq_true ⟨j, ha⟩

private theorem blackCount_bar_one_false (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ 1) :
    (PartizanChocoBar.bar x 1 hx hy false).blackCount = x / 2 := by
  simp [blackCount_bar]

private theorem blackCount_bar_one_true (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ 1) :
    (PartizanChocoBar.bar x 1 hx hy true).blackCount = (x + 1) / 2 := by
  simp [blackCount_bar]

private theorem whiteCount_bar_one_false (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ 1) :
    (PartizanChocoBar.bar x 1 hx hy false).whiteCount = (x + 1) / 2 := by
  simp [whiteCount_bar]

private theorem whiteCount_bar_one_true (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ 1) :
    (PartizanChocoBar.bar x 1 hx hy true).whiteCount = x / 2 := by
  simp [whiteCount_bar]

/-- Exact characterization of legal Left moves from `(4 * n + 1, 1, false)` for `1 ≤ n`: Left can
reach `(k, 1, false)` for every `2 * n ≤ k ≤ 4 * n`, as well as `(k, 1, true)` for every even `k`
with `2 * n ≤ k ≤ 4 * n` by eating the top odd-height piece `(4 * n + 1 - k, 1, false)`. -/
theorem leftStep_four_mul_add_one_iff {n : ℕ} (hn : 1 ≤ n)
    {hx : 1 ≤ 4 * n + 1} {hy : 1 ≤ 1} {q : PartizanChocoBar} :
    LeftStep (.bar (4 * n + 1) 1 hx hy false) q ↔
      (∃ (k : ℕ) (hk : 1 ≤ k), 2 * n ≤ k ∧ k ≤ 4 * n ∧
        q = .bar k 1 hk le_rfl false) ∨
      (∃ (k : ℕ) (hk : 1 ≤ k), 2 * n ≤ k ∧ k ≤ 4 * n ∧ Even k ∧
        q = .bar k 1 hk le_rfl true) := by
  have hne : PartizanChocoBar.bar (4 * n + 1) 1 hx hy false ≠
      .bar 1 1 le_rfl le_rfl false :=
    bar_ne_one_one_of_ne (Or.inl (by omega))
  rw [leftStep_bar_iff_of_ne hne]
  constructor
  · rintro ⟨P₁, P₂, hcut, hmove⟩
    cases hcut with
    | vert _ _ _ _ _ c hc hcy => omega
    | horiz _ _ _ _ _ a ha hax =>
      rcases Nat.even_or_odd a with ⟨j, ha_eq⟩ | ⟨j, ha_eq⟩
      · have hodd : decide (Odd a) = false := decide_odd_even ha_eq
        have hxor : xor false (decide (Odd a)) = false := by simp [hodd]
        have hsub : 4 * n + 1 - a = (2 * n - j) + (2 * n - j) + 1 := by omega
        rcases hmove with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
        · rw [hxor, blackCount_bar_one_false, blackCount_bar_one_false, hsub, ha_eq] at hle
          exact Or.inl ⟨4 * n + 1 - a, by omega, by omega, by omega, bar_ext rfl rfl hxor⟩
        · rw [hxor, blackCount_bar_one_false, blackCount_bar_one_false, hsub, ha_eq] at hle
          exact Or.inl ⟨a, ha, by omega, by omega, rfl⟩
      · have hodd : decide (Odd a) = true := decide_odd_odd ha_eq
        have hxor : xor false (decide (Odd a)) = true := by simp [hodd]
        have hsub : 4 * n + 1 - a = (2 * n - j) + (2 * n - j) := by omega
        rcases hmove with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
        · rw [hxor, blackCount_bar_one_false, blackCount_bar_one_true, hsub, ha_eq] at hle
          exact Or.inr ⟨4 * n + 1 - a, by omega, by omega, by omega, ⟨2 * n - j, by omega⟩,
            bar_ext rfl rfl hxor⟩
        · rw [hxor, blackCount_bar_one_false, blackCount_bar_one_true, hsub, ha_eq] at hle
          exact Or.inl ⟨a, ha, by omega, by omega, rfl⟩
  · rintro (⟨k, hk, hk1, hk2, rfl⟩ | ⟨k, hk, hk1, hk2, ⟨j, rfl⟩, rfl⟩)
    · refine ⟨.bar k 1 hk le_rfl false,
        .bar (4 * n + 1 - k) 1 (by omega) le_rfl (xor false (decide (Odd k))),
        HasCut.horiz (4 * n + 1) 1 hx le_rfl false k hk (by omega), Or.inr ⟨?_, rfl⟩⟩
      rcases Nat.even_or_odd k with ⟨j, hk_eq⟩ | ⟨j, hk_eq⟩
      · have hodd : decide (Odd k) = false := decide_odd_even hk_eq
        have hxor : xor false (decide (Odd k)) = false := by simp [hodd]
        have hsub : 4 * n + 1 - k = (2 * n - j) + (2 * n - j) + 1 := by omega
        rw [hxor, blackCount_bar_one_false, blackCount_bar_one_false, hsub, hk_eq]
        omega
      · have hodd : decide (Odd k) = true := decide_odd_odd hk_eq
        have hxor : xor false (decide (Odd k)) = true := by simp [hodd]
        have hsub : 4 * n + 1 - k = (2 * n - j) + (2 * n - j) := by omega
        rw [hxor, blackCount_bar_one_false, blackCount_bar_one_true, hsub, hk_eq]
        omega
    · set a := 4 * n + 1 - (j + j)
      have ha_eq : a = 2 * (2 * n - j) + 1 := by omega
      have hodd : decide (Odd a) = true := decide_odd_odd ha_eq
      have hxor : xor false (decide (Odd a)) = true := by simp [hodd]
      have hsub : 4 * n + 1 - a = j + j := by omega
      refine ⟨.bar a 1 (by omega) le_rfl false,
        .bar (4 * n + 1 - a) 1 (by omega) le_rfl (xor false (decide (Odd a))),
        HasCut.horiz (4 * n + 1) 1 hx le_rfl false a (by omega) (by omega), Or.inl ⟨?_, ?_⟩⟩
      · rw [hxor, blackCount_bar_one_false, blackCount_bar_one_true, hsub, ha_eq]
        omega
      · exact bar_ext (by omega) rfl hxor.symm

private theorem rightStep_two_mul_add_one_iff {M : ℕ} (hM : 1 ≤ M)
    {hx : 1 ≤ 2 * M + 1} {hy : 1 ≤ 1} {q : PartizanChocoBar} :
    RightStep (.bar (2 * M + 1) 1 hx hy false) q ↔
      (∃ (k : ℕ) (hk : 1 ≤ k), (M / 2) * 2 + 1 ≤ k ∧ k ≤ 2 * M ∧
        q = .bar k 1 hk le_rfl false) ∨
      (∃ (k : ℕ) (hk : 1 ≤ k), (M / 2) * 2 + 1 ≤ k ∧ k ≤ 2 * M ∧ Even k ∧
        q = .bar k 1 hk le_rfl true) := by
  have hne : PartizanChocoBar.bar (2 * M + 1) 1 hx hy false ≠
      .bar 1 1 le_rfl le_rfl true :=
    bar_ne_one_one_of_ne (Or.inl (by omega))
  rw [rightStep_bar_iff_of_ne hne]
  constructor
  · rintro ⟨P₁, P₂, hcut, hmove⟩
    cases hcut with
    | vert _ _ _ _ _ c hc hcy => omega
    | horiz _ _ _ _ _ a ha hax =>
      rcases Nat.even_or_odd a with ⟨j, ha_eq⟩ | ⟨j, ha_eq⟩
      · have hodd : decide (Odd a) = false := decide_odd_even ha_eq
        have hxor : xor false (decide (Odd a)) = false := by simp [hodd]
        have hsub : 2 * M + 1 - a = (M - j) + (M - j) + 1 := by omega
        rcases hmove with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
        · rw [hxor, whiteCount_bar_one_false, whiteCount_bar_one_false, hsub, ha_eq] at hle
          exact Or.inl ⟨2 * M + 1 - a, by omega, by omega, by omega, bar_ext rfl rfl hxor⟩
        · rw [hxor, whiteCount_bar_one_false, whiteCount_bar_one_false, hsub, ha_eq] at hle
          exact Or.inl ⟨a, ha, by omega, by omega, rfl⟩
      · have hodd : decide (Odd a) = true := decide_odd_odd ha_eq
        have hxor : xor false (decide (Odd a)) = true := by simp [hodd]
        have hsub : 2 * M + 1 - a = (M - j) + (M - j) := by omega
        rcases hmove with ⟨hle, rfl⟩ | ⟨hle, rfl⟩
        · rw [hxor, whiteCount_bar_one_false, whiteCount_bar_one_true, hsub, ha_eq] at hle
          exact Or.inr ⟨2 * M + 1 - a, by omega, by omega, by omega, ⟨M - j, by omega⟩,
            bar_ext rfl rfl hxor⟩
        · rw [hxor, whiteCount_bar_one_false, whiteCount_bar_one_true, hsub, ha_eq] at hle
          exact Or.inl ⟨a, ha, by omega, by omega, rfl⟩
  · rintro (⟨k, hk, hk1, hk2, rfl⟩ | ⟨k, hk, hk1, hk2, ⟨j, rfl⟩, rfl⟩)
    · refine ⟨.bar k 1 hk le_rfl false,
        .bar (2 * M + 1 - k) 1 (by omega) le_rfl (xor false (decide (Odd k))),
        HasCut.horiz (2 * M + 1) 1 hx le_rfl false k hk (by omega), Or.inr ⟨?_, rfl⟩⟩
      rcases Nat.even_or_odd k with ⟨j, hk_eq⟩ | ⟨j, hk_eq⟩
      · have hodd : decide (Odd k) = false := decide_odd_even hk_eq
        have hxor : xor false (decide (Odd k)) = false := by simp [hodd]
        have hsub : 2 * M + 1 - k = (M - j) + (M - j) + 1 := by omega
        rw [hxor, whiteCount_bar_one_false, whiteCount_bar_one_false, hsub, hk_eq]
        omega
      · have hodd : decide (Odd k) = true := decide_odd_odd hk_eq
        have hxor : xor false (decide (Odd k)) = true := by simp [hodd]
        have hsub : 2 * M + 1 - k = (M - j) + (M - j) := by omega
        rw [hxor, whiteCount_bar_one_false, whiteCount_bar_one_true, hsub, hk_eq]
        omega
    · set a := 2 * M + 1 - (j + j)
      have ha_eq : a = 2 * (M - j) + 1 := by omega
      have hodd : decide (Odd a) = true := decide_odd_odd ha_eq
      have hxor : xor false (decide (Odd a)) = true := by simp [hodd]
      have hsub : 2 * M + 1 - a = j + j := by omega
      refine ⟨.bar a 1 (by omega) le_rfl false,
        .bar (2 * M + 1 - a) 1 (by omega) le_rfl (xor false (decide (Odd a))),
        HasCut.horiz (2 * M + 1) 1 hx le_rfl false a (by omega) (by omega), Or.inl ⟨?_, ?_⟩⟩
      · rw [hxor, whiteCount_bar_one_false, whiteCount_bar_one_true, hsub, ha_eq]
        omega
      · exact bar_ext (by omega) rfl hxor.symm

/-- Exact characterization of legal Right moves from `(4 * n + 1, 1, false)` for `1 ≤ n`: Right
can reach `(k, 1, false)` for every `2 * n + 1 ≤ k ≤ 4 * n`, as well as `(k, 1, true)` for every
even `k` with `2 * n + 1 ≤ k ≤ 4 * n`. -/
theorem rightStep_four_mul_add_one_iff {n : ℕ} (hn : 1 ≤ n)
    {hx : 1 ≤ 4 * n + 1} {hy : 1 ≤ 1} {q : PartizanChocoBar} :
    RightStep (.bar (4 * n + 1) 1 hx hy false) q ↔
      (∃ (k : ℕ) (hk : 1 ≤ k), 2 * n + 1 ≤ k ∧ k ≤ 4 * n ∧
        q = .bar k 1 hk le_rfl false) ∨
      (∃ (k : ℕ) (hk : 1 ≤ k), 2 * n + 1 ≤ k ∧ k ≤ 4 * n ∧ Even k ∧
        q = .bar k 1 hk le_rfl true) := by
  have hbar : PartizanChocoBar.bar (4 * n + 1) 1 hx hy false =
      .bar (2 * (2 * n) + 1) 1 (by omega) le_rfl false :=
    bar_ext (by omega) rfl rfl
  have h1 : (2 * n / 2) * 2 + 1 = 2 * n + 1 := by omega
  have h2 : 2 * (2 * n) = 4 * n := by omega
  rw [hbar, rightStep_two_mul_add_one_iff (M := 2 * n) (by omega), h1, h2]

/-- Exact characterization of legal Right moves from `(4 * n + 3, 1, false)` for all `n : ℕ`:
Right can reach `(k, 1, false)` for every `2 * n + 1 ≤ k ≤ 4 * n + 2`, as well as `(k, 1, true)`
for every even `k` with `2 * n + 1 ≤ k ≤ 4 * n + 2`. -/
theorem rightStep_four_mul_add_three_iff (n : ℕ)
    {hx : 1 ≤ 4 * n + 3} {hy : 1 ≤ 1} {q : PartizanChocoBar} :
    RightStep (.bar (4 * n + 3) 1 hx hy false) q ↔
      (∃ (k : ℕ) (hk : 1 ≤ k), 2 * n + 1 ≤ k ∧ k ≤ 4 * n + 2 ∧
        q = .bar k 1 hk le_rfl false) ∨
      (∃ (k : ℕ) (hk : 1 ≤ k), 2 * n + 1 ≤ k ∧ k ≤ 4 * n + 2 ∧ Even k ∧
        q = .bar k 1 hk le_rfl true) := by
  have hbar : PartizanChocoBar.bar (4 * n + 3) 1 hx hy false =
      .bar (2 * (2 * n + 1) + 1) 1 (by omega) le_rfl false :=
    bar_ext (by omega) rfl rfl
  have h1 : ((2 * n + 1) / 2) * 2 + 1 = 2 * n + 1 := by omega
  have h2 : 2 * (2 * n + 1) = 4 * n + 2 := by omega
  rw [hbar, rightStep_two_mul_add_one_iff (M := 2 * n + 1) (by omega), h1, h2]

/-- Counterexample showing that Left can move from `(5, 1, false)` to `(4, 1, true)` by cutting
off `(1, 1, false)` and eating it. -/
theorem lemmaforheight1_counterexample_five_left :
    LeftStep (.bar 5 1 (by decide) le_rfl false) (.bar 4 1 (by decide) le_rfl true) := by
  exact LeftStep.eatFirst (HasCut.horiz 5 1 (by decide) le_rfl false 1 le_rfl (by decide))
    (by decide)

/-- Counterexample showing that Right can move from `(5, 1, false)` to `(4, 1, true)` by cutting
off `(1, 1, false)` and eating it. -/
theorem lemmaforheight1_counterexample_five_right :
    RightStep (.bar 5 1 (by decide) le_rfl false) (.bar 4 1 (by decide) le_rfl true) := by
  exact RightStep.eatFirst (HasCut.horiz 5 1 (by decide) le_rfl false 1 le_rfl (by decide))
    (by decide)

/-- Counterexample showing that Right can move from `(3, 1, false)` to `(2, 1, true)` by cutting
off `(1, 1, false)` and eating it. -/
theorem lemmaforheight1_counterexample_three_right :
    RightStep (.bar 3 1 (by decide) le_rfl false) (.bar 2 1 (by decide) le_rfl true) := by
  exact RightStep.eatFirst (HasCut.horiz 3 1 (by decide) le_rfl false 1 le_rfl (by decide))
    (by decide)

/-- Counterexample at `n = 0` (`4 * 0 + 1 = 1`): `(1, 1, false)` admits neither a cut nor any
legal Right move. -/
theorem lemmaforheight1_counterexample_zero :
    (∀ P₁ P₂, ¬ HasCut (.bar (4 * 0 + 1) 1 le_rfl le_rfl false) P₁ P₂) ∧
    (∀ q, ¬ RightStep (.bar (4 * 0 + 1) 1 le_rfl le_rfl false) q) := by
  refine ⟨fun P₁ P₂ hcut ↦ ?_, fun q hstep ↦ ?_⟩
  · cases hcut with
    | horiz _ _ _ _ _ a ha hax => omega
    | vert _ _ _ _ _ c hc hcy => omega
  · exact (rightStep_one_one_false_iff (hx := le_rfl) (hy := le_rfl)).mp hstep

/-! ### 4. Candidate outcome sets -/

/-- First infinite family of candidate `P`-positions:
`{(2 ^ n * (2 * p + 5) - 1, 2 ^ m * (2 * p + 5) - 1, s)}`. -/
def partizanPa : Set PartizanChocoBar :=
  {q : PartizanChocoBar |
    ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool),
      q = .bar x y hx hy s ∧
      ∃ n m p : ℕ, x = 2 ^ n * (2 * p + 5) - 1 ∧ y = 2 ^ m * (2 * p + 5) - 1}

/-- Second infinite family of candidate `P`-positions:
`{(2 ^ n * 3 - 1, 2 ^ m * 4 - 1, s)}`. -/
def partizanPb : Set PartizanChocoBar :=
  {q : PartizanChocoBar |
    ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool),
      q = .bar x y hx hy s ∧
      ∃ n m : ℕ, x = 2 ^ n * 3 - 1 ∧ y = 2 ^ m * 4 - 1}

/-- Third infinite family of candidate `P`-positions:
`{(2 ^ n * 4 - 1, 2 ^ m * 3 - 1, s)}`. -/
def partizanPc : Set PartizanChocoBar :=
  {q : PartizanChocoBar |
    ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool),
      q = .bar x y hx hy s ∧
      ∃ n m : ℕ, x = 2 ^ n * 4 - 1 ∧ y = 2 ^ m * 3 - 1}

/-- Candidate set of `P`-positions for the partizan chocolate bar game. -/
def partizanP : Set PartizanChocoBar :=
  partizanPa ∪ partizanPb ∪ partizanPc ∪
    {q : PartizanChocoBar |
      (∃ (hx : 1 ≤ 1) (hy : 1 ≤ 2) (s : Bool), q = .bar 1 2 hx hy s) ∨
      (∃ (hx : 1 ≤ 2) (hy : 1 ≤ 1) (s : Bool), q = .bar 2 1 hx hy s)} ∪
    {.empty}

/-- Vertical family of candidate `L`-positions: `{(2 * n + 5, 1, false)}`. -/
def partizanL1 : Set PartizanChocoBar :=
  {q : PartizanChocoBar |
    ∃ (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ 1),
      q = .bar x 1 hx hy false ∧ ∃ n : ℕ, x = 2 * n + 5}

/-- Horizontal family of candidate `L`-positions: `{(1, 2 * n + 5, false)}`. -/
def partizanL2 : Set PartizanChocoBar :=
  {q : PartizanChocoBar |
    ∃ (y : ℕ) (hx : 1 ≤ 1) (hy : 1 ≤ y),
      q = .bar 1 y hx hy false ∧ ∃ n : ℕ, y = 2 * n + 5}

/-- Candidate set of `L`-positions for the partizan chocolate bar game. -/
def partizanL : Set PartizanChocoBar :=
  partizanL1 ∪ partizanL2 ∪
    {q : PartizanChocoBar | ∃ (hx hy : 1 ≤ 1), q = .bar 1 1 hx hy false}

/-- Vertical family of candidate `R`-positions: `{(2 * n + 5, 1, true)}`. -/
def partizanR1 : Set PartizanChocoBar :=
  {q : PartizanChocoBar |
    ∃ (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ 1),
      q = .bar x 1 hx hy true ∧ ∃ n : ℕ, x = 2 * n + 5}

/-- Horizontal family of candidate `R`-positions: `{(1, 2 * n + 5, true)}`. -/
def partizanR2 : Set PartizanChocoBar :=
  {q : PartizanChocoBar |
    ∃ (y : ℕ) (hx : 1 ≤ 1) (hy : 1 ≤ y),
      q = .bar 1 y hx hy true ∧ ∃ n : ℕ, y = 2 * n + 5}

/-- Candidate set of `R`-positions for the partizan chocolate bar game. -/
def partizanR : Set PartizanChocoBar :=
  partizanR1 ∪ partizanR2 ∪
    {q : PartizanChocoBar | ∃ (hx hy : 1 ≤ 1), q = .bar 1 1 hx hy true}

/-- Candidate set of `N`-positions: all non-empty bars outside `partizanP`, `partizanL`, and
`partizanR`. -/
def partizanN : Set PartizanChocoBar :=
  {p | p ≠ .empty ∧ p ∉ partizanP ∧ p ∉ partizanL ∧ p ∉ partizanR}

/-- Definitional unfolding of `partizanPa`. -/
theorem partizanPa_def : partizanPa =
    {q : PartizanChocoBar |
      ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool),
        q = .bar x y hx hy s ∧
        ∃ n m p : ℕ, x = 2 ^ n * (2 * p + 5) - 1 ∧ y = 2 ^ m * (2 * p + 5) - 1} := rfl

/-- Definitional unfolding of `partizanPb`. -/
theorem partizanPb_def : partizanPb =
    {q : PartizanChocoBar |
      ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool),
        q = .bar x y hx hy s ∧
        ∃ n m : ℕ, x = 2 ^ n * 3 - 1 ∧ y = 2 ^ m * 4 - 1} := rfl

/-- Definitional unfolding of `partizanPc`. -/
theorem partizanPc_def : partizanPc =
    {q : PartizanChocoBar |
      ∃ (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (s : Bool),
        q = .bar x y hx hy s ∧
        ∃ n m : ℕ, x = 2 ^ n * 4 - 1 ∧ y = 2 ^ m * 3 - 1} := rfl

/-- Definitional unfolding of `partizanP`. -/
theorem partizanP_def : partizanP =
    partizanPa ∪ partizanPb ∪ partizanPc ∪
      {q : PartizanChocoBar |
        (∃ (hx : 1 ≤ 1) (hy : 1 ≤ 2) (s : Bool), q = .bar 1 2 hx hy s) ∨
        (∃ (hx : 1 ≤ 2) (hy : 1 ≤ 1) (s : Bool), q = .bar 2 1 hx hy s)} ∪
      {.empty} := rfl

/-- Definitional unfolding of `partizanL1`. -/
theorem partizanL1_def : partizanL1 =
    {q : PartizanChocoBar |
      ∃ (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ 1),
        q = .bar x 1 hx hy false ∧ ∃ n : ℕ, x = 2 * n + 5} := rfl

/-- Definitional unfolding of `partizanL2`. -/
theorem partizanL2_def : partizanL2 =
    {q : PartizanChocoBar |
      ∃ (y : ℕ) (hx : 1 ≤ 1) (hy : 1 ≤ y),
        q = .bar 1 y hx hy false ∧ ∃ n : ℕ, y = 2 * n + 5} := rfl

/-- Definitional unfolding of `partizanL`. -/
theorem partizanL_def : partizanL =
    partizanL1 ∪ partizanL2 ∪
      {q : PartizanChocoBar | ∃ (hx hy : 1 ≤ 1), q = .bar 1 1 hx hy false} := rfl

/-- Definitional unfolding of `partizanR1`. -/
theorem partizanR1_def : partizanR1 =
    {q : PartizanChocoBar |
      ∃ (x : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ 1),
        q = .bar x 1 hx hy true ∧ ∃ n : ℕ, x = 2 * n + 5} := rfl

/-- Definitional unfolding of `partizanR2`. -/
theorem partizanR2_def : partizanR2 =
    {q : PartizanChocoBar |
      ∃ (y : ℕ) (hx : 1 ≤ 1) (hy : 1 ≤ y),
        q = .bar 1 y hx hy true ∧ ∃ n : ℕ, y = 2 * n + 5} := rfl

/-- Definitional unfolding of `partizanR`. -/
theorem partizanR_def : partizanR =
    partizanR1 ∪ partizanR2 ∪
      {q : PartizanChocoBar | ∃ (hx hy : 1 ≤ 1), q = .bar 1 1 hx hy true} := rfl

/-- Definitional unfolding of `partizanN`. -/
theorem partizanN_def : partizanN =
    {p | p ≠ .empty ∧ p ∉ partizanP ∧ p ∉ partizanL ∧ p ∉ partizanR} := rfl

@[simp]
theorem empty_notMem_partizanPa : PartizanChocoBar.empty ∉ partizanPa := by
  rintro ⟨_, _, _, _, _, h, _⟩; cases h

@[simp]
theorem empty_notMem_partizanPb : PartizanChocoBar.empty ∉ partizanPb := by
  rintro ⟨_, _, _, _, _, h, _⟩; cases h

@[simp]
theorem empty_notMem_partizanPc : PartizanChocoBar.empty ∉ partizanPc := by
  rintro ⟨_, _, _, _, _, h, _⟩; cases h

@[simp]
theorem empty_mem_partizanP : PartizanChocoBar.empty ∈ partizanP := by
  simp [partizanP]

@[simp]
theorem empty_notMem_partizanL1 : PartizanChocoBar.empty ∉ partizanL1 := by
  rintro ⟨_, _, _, h, _⟩; cases h

@[simp]
theorem empty_notMem_partizanL2 : PartizanChocoBar.empty ∉ partizanL2 := by
  rintro ⟨_, _, _, h, _⟩; cases h

@[simp]
theorem empty_notMem_partizanL : PartizanChocoBar.empty ∉ partizanL := by
  rintro ((h | h) | ⟨_, _, h⟩)
  · exact empty_notMem_partizanL1 h
  · exact empty_notMem_partizanL2 h
  · cases h

@[simp]
theorem empty_notMem_partizanR1 : PartizanChocoBar.empty ∉ partizanR1 := by
  rintro ⟨_, _, _, h, _⟩; cases h

@[simp]
theorem empty_notMem_partizanR2 : PartizanChocoBar.empty ∉ partizanR2 := by
  rintro ⟨_, _, _, h, _⟩; cases h

@[simp]
theorem empty_notMem_partizanR : PartizanChocoBar.empty ∉ partizanR := by
  rintro ((h | h) | ⟨_, _, h⟩)
  · exact empty_notMem_partizanR1 h
  · exact empty_notMem_partizanR2 h
  · cases h

@[simp]
theorem empty_notMem_partizanN : PartizanChocoBar.empty ∉ partizanN :=
  fun ⟨h, _⟩ ↦ h rfl

@[simp]
theorem bar_mem_partizanPa_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanPa ↔
      ∃ n m p : ℕ, x = 2 ^ n * (2 * p + 5) - 1 ∧ y = 2 ^ m * (2 * p + 5) - 1 := by
  constructor
  · rintro ⟨x', y', hx', hy', s', h, n, m, p, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
    exact ⟨n, m, p, rfl, rfl⟩
  · rintro ⟨n, m, p, rfl, rfl⟩
    exact ⟨_, _, hx, hy, s, rfl, n, m, p, rfl, rfl⟩

@[simp]
theorem bar_mem_partizanPb_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanPb ↔
      ∃ n m : ℕ, x = 2 ^ n * 3 - 1 ∧ y = 2 ^ m * 4 - 1 := by
  constructor
  · rintro ⟨x', y', hx', hy', s', h, n, m, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
    exact ⟨n, m, rfl, rfl⟩
  · rintro ⟨n, m, rfl, rfl⟩
    exact ⟨_, _, hx, hy, s, rfl, n, m, rfl, rfl⟩

@[simp]
theorem bar_mem_partizanPc_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanPc ↔
      ∃ n m : ℕ, x = 2 ^ n * 4 - 1 ∧ y = 2 ^ m * 3 - 1 := by
  constructor
  · rintro ⟨x', y', hx', hy', s', h, n, m, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
    exact ⟨n, m, rfl, rfl⟩
  · rintro ⟨n, m, rfl, rfl⟩
    exact ⟨_, _, hx, hy, s, rfl, n, m, rfl, rfl⟩

@[simp]
theorem bar_mem_partizanP_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanP ↔
      (∃ n m p : ℕ, x = 2 ^ n * (2 * p + 5) - 1 ∧ y = 2 ^ m * (2 * p + 5) - 1) ∨
      (∃ n m : ℕ, x = 2 ^ n * 3 - 1 ∧ y = 2 ^ m * 4 - 1) ∨
      (∃ n m : ℕ, x = 2 ^ n * 4 - 1 ∧ y = 2 ^ m * 3 - 1) ∨
      (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  simp only [partizanP, Set.mem_union, Set.mem_singleton_iff, bar_mem_partizanPa_iff,
    bar_mem_partizanPb_iff, bar_mem_partizanPc_iff, Set.mem_ofPred_eq, reduceCtorEq, or_false]
  constructor
  · rintro ((((h | h) | h) | (⟨hx', hy', s', h⟩ | ⟨hx', hy', s', h⟩)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · rintro (h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl ⟨hx, hy, s, rfl⟩)
    · exact Or.inr (Or.inr ⟨hx, hy, s, rfl⟩)

@[simp]
theorem bar_mem_partizanL1_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanL1 ↔
      y = 1 ∧ s = false ∧ ∃ n : ℕ, x = 2 * n + 5 := by
  constructor
  · rintro ⟨x', hx', hy', h, n, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
    exact ⟨rfl, rfl, n, rfl⟩
  · rintro ⟨rfl, rfl, n, rfl⟩
    exact ⟨_, hx, hy, rfl, n, rfl⟩

@[simp]
theorem bar_mem_partizanL2_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanL2 ↔
      x = 1 ∧ s = false ∧ ∃ n : ℕ, y = 2 * n + 5 := by
  constructor
  · rintro ⟨y', hx', hy', h, n, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
    exact ⟨rfl, rfl, n, rfl⟩
  · rintro ⟨rfl, rfl, n, rfl⟩
    exact ⟨_, hx, hy, rfl, n, rfl⟩

@[simp]
theorem bar_mem_partizanL_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanL ↔
      s = false ∧ ((x = 1 ∧ y = 1) ∨ (y = 1 ∧ ∃ n : ℕ, x = 2 * n + 5) ∨
        (x = 1 ∧ ∃ n : ℕ, y = 2 * n + 5)) := by
  simp only [partizanL, Set.mem_union, bar_mem_partizanL1_iff, bar_mem_partizanL2_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩) | ⟨hx', hy', h⟩)
    · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, h⟩)⟩
    · obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact Or.inr ⟨hx, hy, rfl⟩
    · exact Or.inl (Or.inl ⟨rfl, rfl, h⟩)
    · exact Or.inl (Or.inr ⟨rfl, rfl, h⟩)

@[simp]
theorem bar_mem_partizanR1_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanR1 ↔
      y = 1 ∧ s = true ∧ ∃ n : ℕ, x = 2 * n + 5 := by
  constructor
  · rintro ⟨x', hx', hy', h, n, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
    exact ⟨rfl, rfl, n, rfl⟩
  · rintro ⟨rfl, rfl, n, rfl⟩
    exact ⟨_, hx, hy, rfl, n, rfl⟩

@[simp]
theorem bar_mem_partizanR2_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanR2 ↔
      x = 1 ∧ s = true ∧ ∃ n : ℕ, y = 2 * n + 5 := by
  constructor
  · rintro ⟨y', hx', hy', h, n, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
    exact ⟨rfl, rfl, n, rfl⟩
  · rintro ⟨rfl, rfl, n, rfl⟩
    exact ⟨_, hx, hy, rfl, n, rfl⟩

@[simp]
theorem bar_mem_partizanR_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanR ↔
      s = true ∧ ((x = 1 ∧ y = 1) ∨ (y = 1 ∧ ∃ n : ℕ, x = 2 * n + 5) ∨
        (x = 1 ∧ ∃ n : ℕ, y = 2 * n + 5)) := by
  simp only [partizanR, Set.mem_union, bar_mem_partizanR1_iff, bar_mem_partizanR2_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩) | ⟨hx', hy', h⟩)
    · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, h⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, h⟩)⟩
    · obtain ⟨rfl, rfl, rfl⟩ := PartizanChocoBar.bar.inj h
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact Or.inr ⟨hx, hy, rfl⟩
    · exact Or.inl (Or.inl ⟨rfl, rfl, h⟩)
    · exact Or.inl (Or.inr ⟨rfl, rfl, h⟩)

/-- Membership characterization for `partizanN`. -/
theorem mem_partizanN_iff {p : PartizanChocoBar} :
    p ∈ partizanN ↔ p ≠ .empty ∧ p ∉ partizanP ∧ p ∉ partizanL ∧ p ∉ partizanR := Iff.rfl

@[simp]
theorem bar_mem_partizanN_iff {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool} :
    PartizanChocoBar.bar x y hx hy s ∈ partizanN ↔
      PartizanChocoBar.bar x y hx hy s ∉ partizanP ∧
      PartizanChocoBar.bar x y hx hy s ∉ partizanL ∧
      PartizanChocoBar.bar x y hx hy s ∉ partizanR := by
  simp [mem_partizanN_iff]

/-- Every `(1, 2, s)` bar belongs to `partizanP`. -/
theorem one_two_mem_partizanP (hx : 1 ≤ 1) (hy : 1 ≤ 2) (s : Bool) :
    PartizanChocoBar.bar 1 2 hx hy s ∈ partizanP := by
  simp

/-- Every `(2, 1, s)` bar belongs to `partizanP`. -/
theorem two_one_mem_partizanP (hx : 1 ≤ 2) (hy : 1 ≤ 1) (s : Bool) :
    PartizanChocoBar.bar 2 1 hx hy s ∈ partizanP := by
  simp

/-- `(1, 1, false)` belongs to `partizanL`. -/
theorem one_one_false_mem_partizanL (hx hy : 1 ≤ 1) :
    PartizanChocoBar.bar 1 1 hx hy false ∈ partizanL := by
  simp

/-- `(1, 1, true)` belongs to `partizanR`. -/
theorem one_one_true_mem_partizanR (hx hy : 1 ≤ 1) :
    PartizanChocoBar.bar 1 1 hx hy true ∈ partizanR := by
  simp

@[simp]
theorem flipColor_mem_partizanPa_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanPa ↔ p ∈ partizanPa := by
  cases p <;> simp

@[simp]
theorem flipColor_mem_partizanPb_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanPb ↔ p ∈ partizanPb := by
  cases p <;> simp

@[simp]
theorem flipColor_mem_partizanPc_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanPc ↔ p ∈ partizanPc := by
  cases p <;> simp

@[simp]
theorem flipColor_mem_partizanP_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanP ↔ p ∈ partizanP := by
  cases p <;> simp

@[simp]
theorem flipColor_mem_partizanL1_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanL1 ↔ p ∈ partizanR1 := by
  cases p with
  | empty => simp
  | bar x y hx hy s => cases s <;> simp

@[simp]
theorem flipColor_mem_partizanL2_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanL2 ↔ p ∈ partizanR2 := by
  cases p with
  | empty => simp
  | bar x y hx hy s => cases s <;> simp

@[simp]
theorem flipColor_mem_partizanL_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanL ↔ p ∈ partizanR := by
  cases p with
  | empty => simp
  | bar x y hx hy s => cases s <;> simp

@[simp]
theorem flipColor_mem_partizanR1_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanR1 ↔ p ∈ partizanL1 := by
  cases p with
  | empty => simp
  | bar x y hx hy s => cases s <;> simp

@[simp]
theorem flipColor_mem_partizanR2_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanR2 ↔ p ∈ partizanL2 := by
  cases p with
  | empty => simp
  | bar x y hx hy s => cases s <;> simp

@[simp]
theorem flipColor_mem_partizanR_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanR ↔ p ∈ partizanL := by
  cases p with
  | empty => simp
  | bar x y hx hy s => cases s <;> simp

@[simp]
theorem flipColor_mem_partizanN_iff {p : PartizanChocoBar} :
    p.flipColor ∈ partizanN ↔ p ∈ partizanN := by
  cases p with
  | empty => simp
  | bar x y hx hy s =>
    simp only [flipColor_bar, bar_mem_partizanN_iff]
    rw [← flipColor_bar x y hx hy s, flipColor_mem_partizanP_iff,
      flipColor_mem_partizanL_iff, flipColor_mem_partizanR_iff]
    tauto

@[simp]
theorem transpose_mem_partizanPa_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanPa ↔ p ∈ partizanPa := by
  cases p with
  | empty => simp
  | bar x y hx hy s =>
    simp only [transpose_bar, bar_mem_partizanPa_iff]
    constructor <;> rintro ⟨n, m, q, h1, h2⟩ <;> exact ⟨m, n, q, h2, h1⟩

@[simp]
theorem transpose_mem_partizanPb_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanPb ↔ p ∈ partizanPc := by
  cases p with
  | empty => simp
  | bar x y hx hy s =>
    simp only [transpose_bar, bar_mem_partizanPb_iff, bar_mem_partizanPc_iff]
    constructor <;> rintro ⟨n, m, h1, h2⟩ <;> exact ⟨m, n, h2, h1⟩

@[simp]
theorem transpose_mem_partizanPc_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanPc ↔ p ∈ partizanPb := by
  cases p with
  | empty => simp
  | bar x y hx hy s =>
    simp only [transpose_bar, bar_mem_partizanPc_iff, bar_mem_partizanPb_iff]
    constructor <;> rintro ⟨n, m, h1, h2⟩ <;> exact ⟨m, n, h2, h1⟩

private theorem transpose_mem_partizanP_imp {p : PartizanChocoBar} (hp : p ∈ partizanP) :
    p.transpose ∈ partizanP := by
  cases p with
  | empty => simp
  | bar x y hx hy s =>
    rw [bar_mem_partizanP_iff] at hp
    rw [transpose_bar, bar_mem_partizanP_iff]
    rcases hp with ⟨n, m, q, h1, h2⟩ | ⟨n, m, h1, h2⟩ | ⟨n, m, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨m, n, q, h2, h1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨m, n, h2, h1⟩))
    · exact Or.inr (Or.inl ⟨m, n, h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))

@[simp]
theorem transpose_mem_partizanP_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanP ↔ p ∈ partizanP :=
  ⟨fun h ↦ transpose_transpose p ▸ transpose_mem_partizanP_imp h, transpose_mem_partizanP_imp⟩

@[simp]
theorem transpose_mem_partizanL1_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanL1 ↔ p ∈ partizanL2 := by
  cases p <;> simp

@[simp]
theorem transpose_mem_partizanL2_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanL2 ↔ p ∈ partizanL1 := by
  cases p <;> simp

@[simp]
theorem transpose_mem_partizanL_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanL ↔ p ∈ partizanL := by
  cases p with
  | empty => simp
  | bar x y hx hy s =>
    simp only [transpose_bar, bar_mem_partizanL_iff]
    tauto

@[simp]
theorem transpose_mem_partizanR1_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanR1 ↔ p ∈ partizanR2 := by
  cases p with
  | empty => simp
  | bar x y hx hy s => simp

@[simp]
theorem transpose_mem_partizanR2_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanR2 ↔ p ∈ partizanR1 := by
  cases p with
  | empty => simp
  | bar x y hx hy s => simp

@[simp]
theorem transpose_mem_partizanR_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanR ↔ p ∈ partizanR := by
  cases p with
  | empty => simp
  | bar x y hx hy s =>
    simp only [transpose_bar, bar_mem_partizanR_iff]
    tauto

@[simp]
theorem transpose_mem_partizanN_iff {p : PartizanChocoBar} :
    p.transpose ∈ partizanN ↔ p ∈ partizanN := by
  cases p with
  | empty => simp
  | bar x y hx hy s =>
    simp only [transpose_bar, bar_mem_partizanN_iff]
    rw [← transpose_bar x y hx hy s, transpose_mem_partizanP_iff,
      transpose_mem_partizanL_iff, transpose_mem_partizanR_iff]

/-- `partizanPa` and `partizanPb` are disjoint. -/
theorem disjoint_partizanPa_partizanPb : Disjoint partizanPa partizanPb := by
  rw [Set.disjoint_left]
  intro q h1 h2
  cases q with
  | empty => exact empty_notMem_partizanPa h1
  | bar x y hx hy s =>
    rw [bar_mem_partizanPa_iff] at h1
    rw [bar_mem_partizanPb_iff] at h2
    rcases h1 with ⟨n, m, p, hx1, _⟩
    rcases h2 with ⟨n', m', hx2, _⟩
    exact Set.disjoint_left.mp natSet_disjoint_natSet1_natSet3
      ⟨n, p, hx1⟩ ⟨n', hx2⟩

/-- `partizanPa` and `partizanPc` are disjoint. -/
theorem disjoint_partizanPa_partizanPc : Disjoint partizanPa partizanPc := by
  rw [Set.disjoint_left]
  intro q h1 h2
  cases q with
  | empty => exact empty_notMem_partizanPa h1
  | bar x y hx hy s =>
    rw [bar_mem_partizanPa_iff] at h1
    rw [bar_mem_partizanPc_iff] at h2
    rcases h1 with ⟨n, m, p, hx1, _⟩
    rcases h2 with ⟨n', m', hx2, _⟩
    exact Set.disjoint_left.mp natSet_disjoint_natSet1_natSet2
      ⟨n, p, hx1⟩ ⟨n', hx2⟩

/-- `partizanPb` and `partizanPc` are disjoint. -/
theorem disjoint_partizanPb_partizanPc : Disjoint partizanPb partizanPc := by
  rw [Set.disjoint_left]
  intro q h1 h2
  cases q with
  | empty => exact empty_notMem_partizanPb h1
  | bar x y hx hy s =>
    rw [bar_mem_partizanPb_iff] at h1
    rw [bar_mem_partizanPc_iff] at h2
    rcases h1 with ⟨n, m, hx1, _⟩
    rcases h2 with ⟨n', m', hx2, _⟩
    exact Set.disjoint_left.mp natSet_disjoint_natSet2_natSet3
      ⟨n', hx2⟩ ⟨n, hx1⟩

/-- Every non-empty bar in `partizanP` either has `x = 1, y = 2`, or `x = 2, y = 1`, or satisfies
`2 ≤ x` and `2 ≤ y`. -/
theorem ge_two_or_small_of_mem_partizanP {x y : ℕ} {hx : 1 ≤ x} {hy : 1 ≤ y} {s : Bool}
    (hp : PartizanChocoBar.bar x y hx hy s ∈ partizanP) :
    (2 ≤ x ∧ 2 ≤ y) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  rw [bar_mem_partizanP_iff] at hp
  rcases hp with ⟨n, m, p, hx1, hy1⟩ | ⟨n, m, hx1, hy1⟩ | ⟨n, m, hx1, hy1⟩ | h | h
  · exact Or.inl ⟨le_trans (by decide) (four_le_of_mem_natSet1 ⟨n, p, hx1⟩),
      le_trans (by decide) (four_le_of_mem_natSet1 ⟨m, p, hy1⟩)⟩
  · exact Or.inl ⟨two_le_of_mem_natSet3 ⟨n, hx1⟩,
      le_trans (by decide) (three_le_of_mem_natSet2 ⟨m, hy1⟩)⟩
  · exact Or.inl ⟨le_trans (by decide) (three_le_of_mem_natSet2 ⟨n, hx1⟩),
      two_le_of_mem_natSet3 ⟨m, hy1⟩⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- `partizanP` and `partizanL` are disjoint. -/
theorem disjoint_partizanP_partizanL : Disjoint partizanP partizanL := by
  rw [Set.disjoint_left]
  intro q hp hl
  cases q with
  | empty => exact empty_notMem_partizanL hl
  | bar x y hx hy s =>
    rw [bar_mem_partizanL_iff] at hl
    rcases ge_two_or_small_of_mem_partizanP hp with ⟨hx2, hy2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hl with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> omega
    · rcases hl with ⟨_, ⟨_, h⟩ | ⟨_, n, h⟩ | ⟨_, n, h⟩⟩ <;> omega
    · rcases hl with ⟨_, ⟨h, _⟩ | ⟨_, n, h⟩ | ⟨h, _⟩⟩ <;> omega

/-- `partizanP` and `partizanR` are disjoint. -/
theorem disjoint_partizanP_partizanR : Disjoint partizanP partizanR := by
  rw [Set.disjoint_left]
  intro q hp hr
  exact Set.disjoint_left.mp disjoint_partizanP_partizanL
    (flipColor_mem_partizanP_iff.mpr hp) (flipColor_mem_partizanL_iff.mpr hr)

/-- `partizanL` and `partizanR` are disjoint. -/
theorem disjoint_partizanL_partizanR : Disjoint partizanL partizanR := by
  rw [Set.disjoint_left]
  intro q hl hr
  cases q with
  | empty => exact empty_notMem_partizanL hl
  | bar x y hx hy s =>
    rw [bar_mem_partizanL_iff] at hl
    rw [bar_mem_partizanR_iff] at hr
    rw [hl.1] at hr
    exact Bool.noConfusion hr.1

/-- `partizanP` and `partizanN` are disjoint. -/
theorem disjoint_partizanP_partizanN : Disjoint partizanP partizanN := by
  rw [Set.disjoint_left]
  intro q hp hn
  exact hn.2.1 hp

/-- `partizanN` and `partizanL` are disjoint. -/
theorem disjoint_partizanN_partizanL : Disjoint partizanN partizanL := by
  rw [Set.disjoint_left]
  intro q hn hl
  exact hn.2.2.1 hl

/-- `partizanN` and `partizanR` are disjoint. -/
theorem disjoint_partizanN_partizanR : Disjoint partizanN partizanR := by
  rw [Set.disjoint_left]
  intro q hn hr
  exact hn.2.2.2 hr

/-- Every `PartizanChocoBar` belongs to at least one of the four candidate sets `partizanP`,
`partizanN`, `partizanL`, or `partizanR`. -/
theorem partizan_partition (p : PartizanChocoBar) :
    p ∈ partizanP ∨ p ∈ partizanN ∨ p ∈ partizanL ∨ p ∈ partizanR := by
  by_cases he : p = .empty
  · subst he
    exact Or.inl empty_mem_partizanP
  · by_cases hp : p ∈ partizanP
    · exact Or.inl hp
    · by_cases hl : p ∈ partizanL
      · exact Or.inr (Or.inr (Or.inl hl))
      · by_cases hr : p ∈ partizanR
        · exact Or.inr (Or.inr (Or.inr hr))
        · exact Or.inr (Or.inl ⟨he, hp, hl, hr⟩)

/-! ### 5. Membership in `partizanN` and step invariants for `partizanL` and `partizanR` -/

private theorem notMem_partizanP_of_width_one {x : ℕ} (hx3 : 3 ≤ x)
    (hx : 1 ≤ x) (hy : 1 ≤ 1) (s : Bool) :
    PartizanChocoBar.bar x 1 hx hy s ∉ partizanP := by
  intro hp
  rcases ge_two_or_small_of_mem_partizanP hp with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Every `(3, 1, s)` bar belongs to `partizanN`. -/
theorem three_one_mem_partizanN (hx : 1 ≤ 3) (hy : 1 ≤ 1) (s : Bool) :
    PartizanChocoBar.bar 3 1 hx hy s ∈ partizanN := by
  rw [bar_mem_partizanN_iff]
  refine ⟨notMem_partizanP_of_width_one (by decide) hx hy s, ?_, ?_⟩
  · rw [bar_mem_partizanL_iff]
    rintro ⟨_, ⟨h, _⟩ | ⟨_, n, h⟩ | ⟨h, _⟩⟩ <;> omega
  · rw [bar_mem_partizanR_iff]
    rintro ⟨_, ⟨h, _⟩ | ⟨_, n, h⟩ | ⟨h, _⟩⟩ <;> omega

/-- Every `(1, 3, s)` bar belongs to `partizanN`. -/
theorem one_three_mem_partizanN (hx : 1 ≤ 1) (hy : 1 ≤ 3) (s : Bool) :
    PartizanChocoBar.bar 1 3 hx hy s ∈ partizanN := by
  rw [← transpose_mem_partizanN_iff, transpose_bar]
  exact three_one_mem_partizanN hy hx s

/-- Every `(2 * n, 1, s)` bar with `2 ≤ n` belongs to `partizanN`. -/
theorem two_mul_one_mem_partizanN {n : ℕ} (hn : 2 ≤ n)
    (hx : 1 ≤ 2 * n) (hy : 1 ≤ 1) (s : Bool) :
    PartizanChocoBar.bar (2 * n) 1 hx hy s ∈ partizanN := by
  rw [bar_mem_partizanN_iff]
  refine ⟨notMem_partizanP_of_width_one (by omega) hx hy s, ?_, ?_⟩
  · rw [bar_mem_partizanL_iff]
    rintro ⟨_, ⟨h, _⟩ | ⟨_, k, h⟩ | ⟨h, _⟩⟩ <;> omega
  · rw [bar_mem_partizanR_iff]
    rintro ⟨_, ⟨h, _⟩ | ⟨_, k, h⟩ | ⟨h, _⟩⟩ <;> omega

/-- Every `(1, 2 * n, s)` bar with `2 ≤ n` belongs to `partizanN`. -/
theorem one_two_mul_mem_partizanN {n : ℕ} (hn : 2 ≤ n)
    (hx : 1 ≤ 1) (hy : 1 ≤ 2 * n) (s : Bool) :
    PartizanChocoBar.bar 1 (2 * n) hx hy s ∈ partizanN := by
  rw [← transpose_mem_partizanN_iff, transpose_bar]
  exact two_mul_one_mem_partizanN hn hy hx s

private theorem decideLorR_left_of_mem_L1 {p : PartizanChocoBar} (hp : p ∈ partizanL1) :
    ∃ q, LeftStep p q ∧ (q ∈ partizanL ∨ q ∈ partizanP) := by
  rcases hp with ⟨x, hx, hy, rfl, n, rfl⟩
  rcases n with _ | m
  · refine ⟨.bar 2 1 (by decide) le_rfl false, ?_, Or.inr (two_one_mem_partizanP _ _ _)⟩
    exact (leftStep_four_mul_add_one_iff (n := 1) le_rfl).mpr
      (Or.inl ⟨2, by decide, by decide, by decide, rfl⟩)
  · have hq1 : 1 ≤ 2 * m + 5 := by omega
    refine ⟨.bar (2 * m + 5) 1 hq1 le_rfl false, ?_, Or.inl (by simp)⟩
    have hcut : HasCut (.bar (2 * (m + 1) + 5) 1 hx hy false)
        (.bar (2 * m + 5) 1 hq1 le_rfl false)
        (.bar (2 * (m + 1) + 5 - (2 * m + 5)) 1 (by omega) le_rfl
          (xor false (decide (Odd (2 * m + 5))))) :=
      HasCut.horiz (2 * (m + 1) + 5) 1 hx hy false (2 * m + 5) hq1 (by omega)
    refine LeftStep.eatSecond hcut ?_
    have hsub : 2 * (m + 1) + 5 - (2 * m + 5) = 2 := by omega
    have hodd : decide (Odd (2 * m + 5)) = true := by
      rw [decide_eq_true_eq]
      exact ⟨m + 2, by omega⟩
    simp only [blackCount_bar, mul_one, Bool.false_xor, hsub, hodd]
    simp
    omega

/-- From any position in `partizanL`, Left has a legal move into `partizanL ∪ partizanP`. -/
theorem decideLorR_left_of_mem_L :
    ∀ p ∈ partizanL, ∃ q, LeftStep p q ∧ (q ∈ partizanL ∨ q ∈ partizanP) := by
  rintro p ((hp | hp) | ⟨hx, hy, rfl⟩)
  · exact decideLorR_left_of_mem_L1 hp
  · have hpt : p.transpose ∈ partizanL1 := transpose_mem_partizanL1_iff.mpr hp
    obtain ⟨q, hstep, hmem⟩ := decideLorR_left_of_mem_L1 hpt
    refine ⟨q.transpose, leftStep_transpose_iff.mp hstep, ?_⟩
    simpa [transpose_mem_partizanL_iff, transpose_mem_partizanP_iff] using hmem
  · exact ⟨.empty, LeftStep.eatOne hx hy, Or.inr empty_mem_partizanP⟩

/-- From any position in `partizanR`, Right has a legal move into `partizanR ∪ partizanP`. -/
theorem decideLorR_right_of_mem_R :
    ∀ p ∈ partizanR, ∃ q, RightStep p q ∧ (q ∈ partizanR ∨ q ∈ partizanP) := by
  intro p hp
  have hpf : p.flipColor ∈ partizanL := flipColor_mem_partizanL_iff.mpr hp
  obtain ⟨q, hstep, hmem⟩ := decideLorR_left_of_mem_L p.flipColor hpf
  refine ⟨q.flipColor, leftStep_flipColor_iff.mp (by simpa using hstep), ?_⟩
  rcases hmem with hl | hp'
  · exact Or.inl (by simpa using flipColor_mem_partizanR_iff.mpr hl)
  · exact Or.inr (by simpa using flipColor_mem_partizanP_iff.mpr hp')

private theorem width_one_ge_three_mem_L_or_N {k : ℕ} (hk3 : 3 ≤ k) (hk : 1 ≤ k) (s : Bool)
    (hs : s = false ∨ Even k) :
    PartizanChocoBar.bar k 1 hk le_rfl s ∈ partizanL ∨
      PartizanChocoBar.bar k 1 hk le_rfl s ∈ partizanN := by
  rcases eq_or_lt_of_le hk3 with rfl | hk4
  · exact Or.inr (three_one_mem_partizanN hk le_rfl s)
  · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj2 : 2 ≤ j := by omega
      have h2j : j + j = 2 * j := by omega
      refine Or.inr ?_
      rw [bar_ext h2j rfl rfl]
      exact two_mul_one_mem_partizanN hj2 (by omega) le_rfl s
    · rcases hs with rfl | hev
      · refine Or.inl ?_
        have hj2 : 2 ≤ j := by omega
        have hodd : 2 * j + 1 = 2 * (j - 2) + 5 := by omega
        rw [bar_mem_partizanL_iff]
        exact ⟨rfl, Or.inr (Or.inl ⟨rfl, j - 2, hodd⟩)⟩
      · exact False.elim (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩ hev)

private theorem decideLorR_right_of_mem_L1 {p : PartizanChocoBar} (hp : p ∈ partizanL1) :
    ∀ q, RightStep p q → q ∈ partizanL ∨ q ∈ partizanN := by
  rcases hp with ⟨x, hx, hy, rfl, n, rfl⟩
  intro q hstep
  have hy1 : hy = le_rfl := rfl
  subst hy1
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hx_eq : 2 * (m + m) + 5 = 4 * (m + 1) + 1 := by omega
    have hstep' : RightStep (.bar (4 * (m + 1) + 1) 1 (by omega) le_rfl false) q :=
      bar_ext hx_eq rfl rfl ▸ hstep
    rcases (rightStep_four_mul_add_one_iff (n := m + 1) (by omega)).mp hstep' with
      ⟨k, hk, hk1, _, rfl⟩ | ⟨k, hk, hk1, _, hev, rfl⟩
    · exact width_one_ge_three_mem_L_or_N (by omega) hk false (Or.inl rfl)
    · exact width_one_ge_three_mem_L_or_N (by omega) hk true (Or.inr hev)
  · have hx_eq : 2 * (2 * m + 1) + 5 = 4 * (m + 1) + 3 := by omega
    have hstep' : RightStep (.bar (4 * (m + 1) + 3) 1 (by omega) le_rfl false) q :=
      bar_ext hx_eq rfl rfl ▸ hstep
    rcases (rightStep_four_mul_add_three_iff (m + 1)).mp hstep' with
      ⟨k, hk, hk1, _, rfl⟩ | ⟨k, hk, hk1, _, hev, rfl⟩
    · exact width_one_ge_three_mem_L_or_N (by omega) hk false (Or.inl rfl)
    · exact width_one_ge_three_mem_L_or_N (by omega) hk true (Or.inr hev)

/-- Every legal Right move from a position in `partizanL` leads to a position in
`partizanL ∪ partizanN`. -/
theorem decideLorR_right_of_mem_L :
    ∀ p ∈ partizanL, ∀ q, RightStep p q → q ∈ partizanL ∨ q ∈ partizanN := by
  rintro p ((hp | hp) | ⟨hx, hy, rfl⟩) q hstep
  · exact decideLorR_right_of_mem_L1 hp q hstep
  · have hpt : p.transpose ∈ partizanL1 := transpose_mem_partizanL1_iff.mpr hp
    have hstep' : RightStep p.transpose q.transpose :=
      rightStep_transpose_iff.mpr (by simpa using hstep)
    have hmem := decideLorR_right_of_mem_L1 hpt q.transpose hstep'
    simpa [transpose_mem_partizanL_iff, transpose_mem_partizanN_iff] using hmem
  · exact False.elim (rightStep_one_one_false_iff.mp hstep)

/-- Every legal Left move from a position in `partizanR` leads to a position in
`partizanR ∪ partizanN`. -/
theorem decideLorR_left_of_mem_R :
    ∀ p ∈ partizanR, ∀ q, LeftStep p q → q ∈ partizanR ∨ q ∈ partizanN := by
  intro p hp q hstep
  have hpf : p.flipColor ∈ partizanL := flipColor_mem_partizanL_iff.mpr hp
  have hstep' : RightStep p.flipColor q.flipColor :=
    rightStep_flipColor_iff.mpr (by simpa using hstep)
  have hmem := decideLorR_right_of_mem_L p.flipColor hpf q.flipColor hstep'
  simpa [flipColor_mem_partizanR_iff, flipColor_mem_partizanN_iff] using hmem

end Papers.arxiv_2308_06694
