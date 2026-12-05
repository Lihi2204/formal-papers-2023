module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shahram Mohsenipour, "An Infinitary Generalization of the Brauer-Schur Theorem",
arXiv:2305.08403, https://arxiv.org/abs/2305.08403. Original paper copyright (c) 2023
Shahram Mohsenipour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden
public import Mathlib.Algebra.Group.Even

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Definitions: Van der Waerden Towers, Cube Unions, and Sparse Step Sequences

This module defines the basic combinatorial objects used in the infinitary generalization of the
Brauer--Schur theorem (`1`-indexed on `ℕ` via `Finset.Icc 1 i` and `Finset.Ico 1 i`):

1. **Van der Waerden towers (`vdwTower`)**: Iterated van der Waerden numbers
   $W_0 = 1$ and $W_i = \mathbf{W}(k_i, c^{W_1 \cdots W_{i-1}})$ for $i \ge 1$, together with
   positivity, lower-bound, monotonicity, and single-color evaluation lemmas.
2. **Cube levels and cube unions (`cubeLevel`, `cubeUnion`)**: Finite combinatorial cubes
   $A_i = \{a_i + \sum_{j=1}^i x_j d_j \mid 0 \le x_j < k_j\}$ and their `1`-indexed unions
   $\bigcup_{i \ge 1} A_i$, together with membership characterizations, inclusion monotonicity,
   positivity, and translate-ordering separation.
3. **Sparse step sequences (`IsSparseStepSeq`)**: Step-growth sequences satisfying
   $\sum_{j=1}^{i-1} (w_j - 1) l_j < l_i$ for all $i \ge 1$, with explicit constructive
   existence (including even sparse sequences for parity counterexamples) and positive/negative
   benchmark witnesses.

## Main declarations

- `Papers.arxiv_2305_08403.vdwTower`, `Papers.arxiv_2305_08403.vdwTower_zero`,
  `Papers.arxiv_2305_08403.vdwTower_succ`, `Papers.arxiv_2305_08403.vdwTower_eq`,
  `Papers.arxiv_2305_08403.prod_vdwTower_pos`, `Papers.arxiv_2305_08403.le_vdwTower`,
  `Papers.arxiv_2305_08403.vdwTower_pos`, `Papers.arxiv_2305_08403.two_le_vdwTower`,
  `Papers.arxiv_2305_08403.vdwTower_mono_colors`,
  `Papers.arxiv_2305_08403.vdwTower_one_color`.
- `Papers.arxiv_2305_08403.cubeLevel`, `Papers.arxiv_2305_08403.cubeLevel_def`,
  `Papers.arxiv_2305_08403.mem_cubeLevel_iff`, `Papers.arxiv_2305_08403.cubeLevel_zero`,
  `Papers.arxiv_2305_08403.mem_cubeLevel_succ_iff`,
  `Papers.arxiv_2305_08403.cubeLevel_mono_length`,
  `Papers.arxiv_2305_08403.cubeLevel_subset_of_const_base_le`,
  `Papers.arxiv_2305_08403.base_mem_cubeLevel`,
  `Papers.arxiv_2305_08403.pos_of_mem_cubeLevel`,
  `Papers.arxiv_2305_08403.cubeLevel_translate_lt`.
- `Papers.arxiv_2305_08403.cubeUnion`, `Papers.arxiv_2305_08403.cubeUnion_def`,
  `Papers.arxiv_2305_08403.mem_cubeUnion_iff`,
  `Papers.arxiv_2305_08403.cubeLevel_subset_cubeUnion`,
  `Papers.arxiv_2305_08403.cubeUnion_mono_length`,
  `Papers.arxiv_2305_08403.pos_of_mem_cubeUnion`,
  `Papers.arxiv_2305_08403.zero_mem_cubeUnion`,
  `Papers.arxiv_2305_08403.cubeUnion_eq_iUnion_nat`.
- `Papers.arxiv_2305_08403.IsSparseStepSeq`, `Papers.arxiv_2305_08403.isSparseStepSeq_def`,
  `Papers.arxiv_2305_08403.isSparseStepSeq_iff`,
  `Papers.arxiv_2305_08403.IsSparseStepSeq.pos`,
  `Papers.arxiv_2305_08403.IsSparseStepSeq.sum_lt`,
  `Papers.arxiv_2305_08403.IsSparseStepSeq.mono_weights`,
  `Papers.arxiv_2305_08403.exists_isSparseStepSeq`,
  `Papers.arxiv_2305_08403.exists_isSparseStepSeq_vdwTower`,
  `Papers.arxiv_2305_08403.exists_even_isSparseStepSeq`,
  `Papers.arxiv_2305_08403.not_isSparseStepSeq_const_one`,
  `Papers.arxiv_2305_08403.one_mem_cubeUnion_succ`,
  `Papers.arxiv_2305_08403.zero_notMem_cubeUnion_pos`.

## Source correspondence

Corresponds to the definitions in Sections 1--3 of
`Infinitary_Brauer-Schur.tex`:
- Section 1 (`\section{Introduction}`, lines 66--86): van der Waerden number notation
  $\mathbf{W}(k, c)$ and finite cube configurations (`vdwTower`, `cubeLevel`).
- Section 2 (`\section{Generalized Infinitary van der Waerden's Theorem}`, `\label{1}` lines
  91--101, `\label{2}` lines 164--174, triplet notation lines 191--219): van der Waerden tower
  (`vdwTower`), sparse step condition (`IsSparseStepSeq`), finite cube level (`cubeLevel`),
  translate separation (`cubeLevel_translate_lt`), and cube union (`cubeUnion`).
- Section 3 (`\section{Infinitary Brauer-Schur Theorem}`, `\label{inductive}` lines 243--283):
  cube-union pairs and van der Waerden towers for squared progression lengths.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08403

/-! ### 1. Van der Waerden towers -/

section VdwTower

private noncomputable def vdwTowerAux (k : ℕ → ℕ) (c : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | i + 1 =>
    let p := (vdwTowerAux k c i).2
    let w := Nat.vanDerWaerden (c ^ p) (k (i + 1))
    (w, p * w)

/-- The `1`-indexed van der Waerden tower associated to progression-length sequence `k` and base
color count `c`, given by `W 0 = 1` and
`W i = Nat.vanDerWaerden (c ^ (∏ j ∈ Finset.Ico 1 i, W j)) (k i)` for `1 ≤ i`. -/
noncomputable def vdwTower (k : ℕ → ℕ) (c : ℕ) : ℕ → ℕ :=
  fun n ↦ (vdwTowerAux k c n).1

/-- Base value of `vdwTower` at index `0`. -/
@[simp] theorem vdwTower_zero (k : ℕ → ℕ) (c : ℕ) : vdwTower k c 0 = 1 := by
  rw [vdwTower, vdwTowerAux]

private lemma vdwTowerAux_snd (k : ℕ → ℕ) (c i : ℕ) :
    (vdwTowerAux k c i).2 = ∏ j ∈ Finset.Ico 1 (i + 1), vdwTower k c j := by
  induction i with
  | zero => simp [vdwTowerAux]
  | succ i ih =>
    rw [vdwTowerAux, Finset.prod_Ico_succ_top (by omega)]
    simp [vdwTower, vdwTowerAux, ih]

/-- Recursive step formula for `vdwTower` at `i + 1`. -/
theorem vdwTower_succ (k : ℕ → ℕ) (c i : ℕ) :
    vdwTower k c (i + 1) =
      Nat.vanDerWaerden (c ^ (∏ j ∈ Finset.Ico 1 (i + 1), vdwTower k c j)) (k (i + 1)) := by
  rw [vdwTower, vdwTowerAux, vdwTowerAux_snd]

/-- Unfolding formula for `vdwTower` at any index `1 ≤ i`. -/
theorem vdwTower_eq (k : ℕ → ℕ) (c : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    vdwTower k c i =
      Nat.vanDerWaerden (c ^ (∏ j ∈ Finset.Ico 1 i, vdwTower k c j)) (k i) := by
  rcases i with _ | m
  · omega
  · exact vdwTower_succ k c m

private lemma prod_vdwTower_pos_le {k : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c) :
    ∀ n : ℕ, (∀ j, 1 ≤ j → j ≤ n → 1 ≤ k j) →
      1 ≤ ∏ j ∈ Finset.Ico 1 (n + 1), vdwTower k c j := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hk
    rw [Finset.prod_Ico_succ_top (by omega), vdwTower_succ]
    have hprev := ih (fun j hj hjn ↦ hk j hj (by omega))
    have hpow : 1 ≤ c ^ (∏ j ∈ Finset.Ico 1 (n + 1), vdwTower k c j) := Nat.one_le_pow _ _ hc
    have hle : k (n + 1) ≤
        Nat.vanDerWaerden (c ^ (∏ j ∈ Finset.Ico 1 (n + 1), vdwTower k c j)) (k (n + 1)) :=
      Nat.le_vanDerWaerden hpow (k (n + 1))
    have hk_pos : 1 ≤ k (n + 1) := hk (n + 1) (by omega) le_rfl
    exact Nat.mul_pos hprev (lt_of_lt_of_le hk_pos hle)

/-- Positivity of the partial prefix products of `vdwTower` when `1 ≤ c` and `1 ≤ k i` for all
`1 ≤ i`. -/
theorem prod_vdwTower_pos {k : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c)
    (hk : ∀ i, 1 ≤ i → 1 ≤ k i) (n : ℕ) :
    1 ≤ ∏ j ∈ Finset.Ico 1 (n + 1), vdwTower k c j :=
  prod_vdwTower_pos_le hc n (fun j hj _ ↦ hk j hj)

/-- Lower bound `k i ≤ vdwTower k c i` for `1 ≤ i` when `1 ≤ c` and all earlier `k j` (`1 ≤ j < i`)
are positive. -/
theorem le_vdwTower {k : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c) {i : ℕ} (hi : 1 ≤ i)
    (hk : ∀ j, 1 ≤ j → j < i → 1 ≤ k j) : k i ≤ vdwTower k c i := by
  rw [vdwTower_eq k c hi]
  have hprod : 1 ≤ ∏ j ∈ Finset.Ico 1 i, vdwTower k c j := by
    rcases i with _ | m
    · omega
    · exact prod_vdwTower_pos_le hc m (fun j hj hjm ↦ hk j hj (by omega))
  have hc_pow : 1 ≤ c ^ (∏ j ∈ Finset.Ico 1 i, vdwTower k c j) :=
    le_trans hc (Nat.le_self_pow (Nat.ne_of_gt hprod) c)
  exact Nat.le_vanDerWaerden hc_pow (k i)

/-- Positivity of `vdwTower k c i` for every `i : ℕ` when `1 ≤ c` and `1 ≤ k j` for all
`1 ≤ j`. -/
theorem vdwTower_pos {k : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c)
    (hk : ∀ i, 1 ≤ i → 1 ≤ k i) (i : ℕ) : 1 ≤ vdwTower k c i := by
  rcases i with _ | m
  · simp
  · exact le_trans (hk (m + 1) (by omega))
      (le_vdwTower hc (by omega) (fun j hj _ ↦ hk j hj))

/-- Lower bound `2 ≤ vdwTower k c i` for `1 ≤ i` when `1 ≤ c`, `2 ≤ k 1`, and `k` is monotone on
positive indices. -/
theorem two_le_vdwTower {k : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c) (hk₁ : 2 ≤ k 1)
    (hk_mono : ∀ i, 1 ≤ i → k i ≤ k (i + 1)) {i : ℕ} (hi : 1 ≤ i) :
    2 ≤ vdwTower k c i := by
  have hk_two : ∀ j : ℕ, 1 ≤ j → 2 ≤ k j := by
    intro j hj
    induction j with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact hk₁
      · exact le_trans (ih hm) (hk_mono m hm)
  exact le_trans (hk_two i hi) (le_vdwTower hc hi (fun j hj _ ↦ le_trans (by omega) (hk_two j hj)))

/-- Monotonicity of `vdwTower` in the base color count `c` for `1 ≤ c₁ ≤ c₂` and positive lengths
on `1 ≤ i`. -/
theorem vdwTower_mono_colors {k : ℕ → ℕ} {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c₂)
    (hk : ∀ i, 1 ≤ i → 1 ≤ k i) (i : ℕ) :
    vdwTower k c₁ i ≤ vdwTower k c₂ i := by
  have hstrong : ∀ n : ℕ, ∀ j ≤ n, vdwTower k c₁ j ≤ vdwTower k c₂ j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      simp
    | succ n ih =>
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [vdwTower_succ, vdwTower_succ]
        have hprod :
            ∏ m ∈ Finset.Ico 1 (n + 1), vdwTower k c₁ m ≤
              ∏ m ∈ Finset.Ico 1 (n + 1), vdwTower k c₂ m := by
          apply Finset.prod_le_prod
          intro m hm
          exact ih m (by have := (Finset.mem_Ico.mp hm).2; omega)
        have hc_pow :
            c₁ ^ (∏ m ∈ Finset.Ico 1 (n + 1), vdwTower k c₁ m) ≤
              c₂ ^ (∏ m ∈ Finset.Ico 1 (n + 1), vdwTower k c₂ m) :=
          le_trans (Nat.pow_le_pow_right hc₁ hprod) (Nat.pow_le_pow_left hc _)
        have hprod_pos : 1 ≤ ∏ m ∈ Finset.Ico 1 (n + 1), vdwTower k c₁ m :=
          prod_vdwTower_pos hc₁ hk n
        have hc₁_pow : 1 ≤ c₁ ^ (∏ m ∈ Finset.Ico 1 (n + 1), vdwTower k c₁ m) :=
          le_trans hc₁ (Nat.le_self_pow (Nat.ne_of_gt hprod_pos) c₁)
        exact Nat.vanDerWaerden_mono_left hc₁_pow hc_pow (k (n + 1))
      · exact ih j (Nat.lt_succ_iff.mp hlt)
  exact hstrong i i le_rfl

/-- Single-color evaluation: `vdwTower k 1 i = k i` for every `1 ≤ i`. -/
theorem vdwTower_one_color (k : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    vdwTower k 1 i = k i := by
  rw [vdwTower_eq k 1 hi, one_pow, Nat.vanDerWaerden_one_left]

end VdwTower

/-! ### 2. Cube levels -/

section CubeLevel

/-- The `i`-th finite combinatorial cube associated to base sequence `a`, step sequence `d`, and
coordinate bounds `k`, consisting of all sums `a i + ∑ j ∈ Finset.Icc 1 i, x j * d j` with
`x j < k j` for all `1 ≤ j ≤ i`. -/
@[expose] def cubeLevel (a d k : ℕ → ℕ) (i : ℕ) : Set ℕ :=
  {m : ℕ | ∃ x : ℕ → ℕ, (∀ j ∈ Finset.Icc 1 i, x j < k j) ∧
    m = a i + ∑ j ∈ Finset.Icc 1 i, x j * d j}

/-- Definitional equality for `cubeLevel`. -/
theorem cubeLevel_def (a d k : ℕ → ℕ) (i : ℕ) :
    cubeLevel a d k i =
      {m : ℕ | ∃ x : ℕ → ℕ, (∀ j ∈ Finset.Icc 1 i, x j < k j) ∧
        m = a i + ∑ j ∈ Finset.Icc 1 i, x j * d j} :=
  rfl

/-- Membership characterization for `cubeLevel`. -/
@[simp, grind =] theorem mem_cubeLevel_iff {a d k : ℕ → ℕ} {i m : ℕ} :
    m ∈ cubeLevel a d k i ↔
      ∃ x : ℕ → ℕ, (∀ j ∈ Finset.Icc 1 i, x j < k j) ∧
        m = a i + ∑ j ∈ Finset.Icc 1 i, x j * d j :=
  Iff.rfl

/-- The `0`-th cube level is the singleton `{a 0}`. -/
@[simp] theorem cubeLevel_zero (a d k : ℕ → ℕ) : cubeLevel a d k 0 = {a 0} := by
  ext m
  simp

/-- Inductive decomposition of constant-base cube levels at `i + 1` in terms of level `i` and
translates by `u * d (i + 1)` with `u < k (i + 1)`. -/
theorem mem_cubeLevel_succ_iff {a₀ : ℕ} {d k : ℕ → ℕ} {i m : ℕ} :
    m ∈ cubeLevel (fun _ ↦ a₀) d k (i + 1) ↔
      ∃ m₀ ∈ cubeLevel (fun _ ↦ a₀) d k i, ∃ u < k (i + 1), m = m₀ + u * d (i + 1) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨a₀ + ∑ j ∈ Finset.Icc 1 i, x j * d j, ⟨x, fun j hj ↦ hx j ?_, rfl⟩,
      x (i + 1), hx (i + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), ?_⟩
    · have hj' := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
    · rw [Finset.sum_Icc_succ_top (by omega), Nat.add_assoc]
  · rintro ⟨m₀, ⟨x₀, hx₀, rfl⟩, u, hu, rfl⟩
    let x : ℕ → ℕ := fun j ↦ if j = i + 1 then u else x₀ j
    refine ⟨x, fun j hj ↦ ?_, ?_⟩
    · have hj' := Finset.mem_Icc.mp hj
      by_cases hji : j = i + 1
      · subst hji
        simpa [x] using hu
      · have hj_prev : j ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
        simpa [x, hji] using hx₀ j hj_prev
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hsum :
          ∑ j ∈ Finset.Icc 1 i, x j * d j = ∑ j ∈ Finset.Icc 1 i, x₀ j * d j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i + 1 := by
          have := (Finset.mem_Icc.mp hj).2
          omega
        simp [x, hji]
      rw [hsum]
      simp [x, Nat.add_assoc]

/-- Increasing coordinate bounds enlarges `cubeLevel`. -/
theorem cubeLevel_mono_length {a d k₁ k₂ : ℕ → ℕ} {i : ℕ}
    (hk : ∀ j ∈ Finset.Icc 1 i, k₁ j ≤ k₂ j) :
    cubeLevel a d k₁ i ⊆ cubeLevel a d k₂ i := by
  rintro m ⟨x, hx, rfl⟩
  exact ⟨x, fun j hj ↦ lt_of_lt_of_le (hx j hj) (hk j hj), rfl⟩

/-- For constant base `a₀` and positive coordinate bounds on `1 .. i'`, `cubeLevel` is monotone
in the level index `i ≤ i'`. -/
theorem cubeLevel_subset_of_const_base_le {a₀ : ℕ} {d k : ℕ → ℕ} {i i' : ℕ}
    (hii' : i ≤ i') (hk : ∀ j ∈ Finset.Icc 1 i', 1 ≤ k j) :
    cubeLevel (fun _ ↦ a₀) d k i ⊆ cubeLevel (fun _ ↦ a₀) d k i' := by
  induction i' with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hii'
    exact Set.Subset.rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hii' with rfl | hlt
    · exact Set.Subset.rfl
    · have hij : i ≤ j := Nat.lt_succ_iff.mp hlt
      have hsub := ih hij fun r hr ↦ hk r <| Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hr).1, by have := (Finset.mem_Icc.mp hr).2; omega⟩
      intro m hm
      have hkj : 1 ≤ k (j + 1) := hk (j + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      exact mem_cubeLevel_succ_iff.mpr ⟨m, hsub hm, 0, hkj, by simp⟩

/-- The base point `a i` belongs to `cubeLevel a d k i` whenever all coordinate bounds on `1 .. i`
are positive. -/
theorem base_mem_cubeLevel {a d k : ℕ → ℕ} {i : ℕ}
    (hk : ∀ j ∈ Finset.Icc 1 i, 1 ≤ k j) : a i ∈ cubeLevel a d k i :=
  ⟨fun _ ↦ 0, fun j hj ↦ hk j hj, by simp⟩

/-- Every element of `cubeLevel a d k i` is positive when `1 ≤ a i`. -/
theorem pos_of_mem_cubeLevel {a d k : ℕ → ℕ} {i m : ℕ}
    (ha : 1 ≤ a i) (hm : m ∈ cubeLevel a d k i) : 1 ≤ m := by
  rcases hm with ⟨x, _, rfl⟩
  omega

/-- Strict ordering of translates of `cubeLevel (fun _ ↦ a₀) l w i` when
`∑ j ∈ Finset.Icc 1 i, (w j - 1) * l j < l (i + 1)`. -/
theorem cubeLevel_translate_lt {a₀ : ℕ} {l w : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hstep : ∑ j ∈ Finset.Icc 1 i, (w j - 1) * l j < l (i + 1))
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ cubeLevel (fun _ ↦ a₀) l w i)
    (hm₂ : m₂ ∈ cubeLevel (fun _ ↦ a₀) l w i)
    {x₁ x₂ : ℕ} (hx : x₁ < x₂) :
    m₁ + x₁ * l (i + 1) < m₂ + x₂ * l (i + 1) := by
  rcases hm₁ with ⟨y₁, hy₁, rfl⟩
  rcases hm₂ with ⟨y₂, hy₂, rfl⟩
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 i, y₁ j * l j ≤ ∑ j ∈ Finset.Icc 1 i, (w j - 1) * l j := by
    apply Finset.sum_le_sum
    intro j hj
    exact Nat.mul_le_mul_right (l j) (Nat.le_sub_one_of_lt (hy₁ j hj))
  have hm₁_lt : a₀ + ∑ j ∈ Finset.Icc 1 i, y₁ j * l j < a₀ + l (i + 1) := by omega
  have h1mem : 1 ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨le_rfl, hi⟩
  have hm₂_ge : a₀ ≤ a₀ + ∑ j ∈ Finset.Icc 1 i, y₂ j * l j :=
    le_trans (Nat.le_add_right a₀ (y₂ 1 * l 1))
      (Nat.add_le_add_left
        (Finset.single_le_sum (f := fun j ↦ y₂ j * l j) (fun _ _ ↦ Nat.zero_le _) h1mem) a₀)
  calc (a₀ + ∑ j ∈ Finset.Icc 1 i, y₁ j * l j) + x₁ * l (i + 1)
      < (a₀ + l (i + 1)) + x₁ * l (i + 1) := Nat.add_lt_add_right hm₁_lt _
    _ = a₀ + (x₁ + 1) * l (i + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm (l (i + 1))]
    _ ≤ a₀ + x₂ * l (i + 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) a₀
    _ ≤ (a₀ + ∑ j ∈ Finset.Icc 1 i, y₂ j * l j) + x₂ * l (i + 1) :=
        Nat.add_le_add_right hm₂_ge _

end CubeLevel

/-! ### 3. Cube unions -/

section CubeUnion

/-- The `1`-indexed union `⋃ (i : ℕ) (_ : 1 ≤ i), cubeLevel a d k i` of combinatorial cubes. -/
@[expose] def cubeUnion (a d k : ℕ → ℕ) : Set ℕ :=
  ⋃ (i : ℕ) (_ : 1 ≤ i), cubeLevel a d k i

/-- Definitional equality for `cubeUnion`. -/
theorem cubeUnion_def (a d k : ℕ → ℕ) :
    cubeUnion a d k = ⋃ (i : ℕ) (_ : 1 ≤ i), cubeLevel a d k i :=
  rfl

/-- Membership characterization for `cubeUnion`. -/
@[simp, grind =] theorem mem_cubeUnion_iff {a d k : ℕ → ℕ} {m : ℕ} :
    m ∈ cubeUnion a d k ↔ ∃ i : ℕ, 1 ≤ i ∧ m ∈ cubeLevel a d k i := by
  simp [cubeUnion]

/-- Each positive-index cube level `cubeLevel a d k i` (`1 ≤ i`) is contained in
`cubeUnion a d k`. -/
theorem cubeLevel_subset_cubeUnion {a d k : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i) :
    cubeLevel a d k i ⊆ cubeUnion a d k :=
  fun _ hm ↦ mem_cubeUnion_iff.mpr ⟨i, hi, hm⟩

/-- Increasing coordinate bounds on positive indices enlarges `cubeUnion`. -/
theorem cubeUnion_mono_length {a d k₁ k₂ : ℕ → ℕ} (hk : ∀ j, 1 ≤ j → k₁ j ≤ k₂ j) :
    cubeUnion a d k₁ ⊆ cubeUnion a d k₂ := by
  intro m hm
  obtain ⟨i, hi, hmi⟩ := mem_cubeUnion_iff.mp hm
  refine mem_cubeUnion_iff.mpr ⟨i, hi, cubeLevel_mono_length (fun j hj ↦ ?_) hmi⟩
  exact hk j (Finset.mem_Icc.mp hj).1

/-- Every element of `cubeUnion a d k` is positive whenever `1 ≤ a i` for all `1 ≤ i`. -/
theorem pos_of_mem_cubeUnion {a d k : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    {m : ℕ} (hm : m ∈ cubeUnion a d k) : 1 ≤ m := by
  obtain ⟨i, hi, hmi⟩ := mem_cubeUnion_iff.mp hm
  exact pos_of_mem_cubeLevel (ha i hi) hmi

/-- Zero belongs to a zero-base cube union whenever `1 ≤ k 1`. -/
theorem zero_mem_cubeUnion {d k : ℕ → ℕ} (hk : 1 ≤ k 1) :
    0 ∈ cubeUnion (fun _ ↦ 0) d k := by
  refine cubeLevel_subset_cubeUnion le_rfl (base_mem_cubeLevel fun j hj ↦ ?_)
  have := Finset.mem_Icc.mp hj
  obtain rfl : j = 1 := by omega
  exact hk

/-- For constant base `a₀` and `1 ≤ k 1`, the `1`-indexed cube union coincides with the union
over all `i : ℕ`. -/
theorem cubeUnion_eq_iUnion_nat {a₀ : ℕ} {d k : ℕ → ℕ} (hk : 1 ≤ k 1) :
    cubeUnion (fun _ ↦ a₀) d k = ⋃ i : ℕ, cubeLevel (fun _ ↦ a₀) d k i := by
  ext m
  simp only [mem_cubeUnion_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨i, _, hm⟩
    exact ⟨i, hm⟩
  · rintro ⟨i, hm⟩
    rcases i with _ | n
    · rw [cubeLevel_zero, Set.mem_singleton_iff] at hm
      subst hm
      refine ⟨1, le_rfl, base_mem_cubeLevel (fun j hj ↦ ?_)⟩
      have := Finset.mem_Icc.mp hj
      obtain rfl : j = 1 := by omega
      exact hk
    · exact ⟨n + 1, by omega, hm⟩

end CubeUnion

/-! ### 4. Sparse step sequences and benchmark witnesses -/

section SparseStepSeq

/-- A step sequence `l : ℕ → ℕ` is sparse relative to weight sequence `w : ℕ → ℕ` if
`∑ j ∈ Finset.Ico 1 i, (w j - 1) * l j < l i` for all `1 ≤ i`. In particular `0 < l 1` and
each `l i` strictly dominates the full span of previous levels. -/
@[expose] def IsSparseStepSeq (w l : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∑ j ∈ Finset.Ico 1 i, (w j - 1) * l j < l i

/-- Definitional equality for `IsSparseStepSeq`. -/
theorem isSparseStepSeq_def (w l : ℕ → ℕ) :
    IsSparseStepSeq w l =
      ∀ i : ℕ, 1 ≤ i → ∑ j ∈ Finset.Ico 1 i, (w j - 1) * l j < l i :=
  rfl

/-- Unfolding equivalence for `IsSparseStepSeq`. -/
@[simp, grind =] theorem isSparseStepSeq_iff {w l : ℕ → ℕ} :
    IsSparseStepSeq w l ↔
      ∀ i : ℕ, 1 ≤ i → ∑ j ∈ Finset.Ico 1 i, (w j - 1) * l j < l i :=
  Iff.rfl

/-- Every sparse step sequence is positive on all `1 ≤ i`. -/
theorem IsSparseStepSeq.pos {w l : ℕ → ℕ} (hl : IsSparseStepSeq w l) {i : ℕ} (hi : 1 ≤ i) :
    0 < l i :=
  lt_of_le_of_lt (Nat.zero_le _) (isSparseStepSeq_iff.mp hl i hi)

/-- Any weighted prefix sum with coefficients `x j < w j` on `1 .. n` is strictly bounded above
by `l (n + 1)`. -/
theorem IsSparseStepSeq.sum_lt {w l x : ℕ → ℕ} {n : ℕ} (hl : IsSparseStepSeq w l)
    (hx : ∀ j ∈ Finset.Icc 1 n, x j < w j) (hw : ∀ j ∈ Finset.Icc 1 n, 1 ≤ w j) :
    ∑ j ∈ Finset.Icc 1 n, x j * l j < l (n + 1) := by
  have hle : ∑ j ∈ Finset.Icc 1 n, x j * l j ≤ ∑ j ∈ Finset.Icc 1 n, (w j - 1) * l j := by
    apply Finset.sum_le_sum
    intro j hj
    have hx_le : x j ≤ w j - 1 := by
      rw [← Nat.lt_add_one_iff, Nat.sub_add_cancel (hw j hj)]
      exact hx j hj
    exact Nat.mul_le_mul_right (l j) hx_le
  rw [← Finset.Ico_add_one_right_eq_Icc] at hle
  exact lt_of_le_of_lt hle (isSparseStepSeq_iff.mp hl (n + 1) (by omega))

/-- Decreasing the weights on `1 ≤ i` preserves `IsSparseStepSeq`. -/
theorem IsSparseStepSeq.mono_weights {w₁ w₂ l : ℕ → ℕ}
    (hw : ∀ i, 1 ≤ i → w₁ i ≤ w₂ i) (hl : IsSparseStepSeq w₂ l) :
    IsSparseStepSeq w₁ l := by
  intro i hi
  have hle :
      ∑ j ∈ Finset.Ico 1 i, (w₁ j - 1) * l j ≤ ∑ j ∈ Finset.Ico 1 i, (w₂ j - 1) * l j := by
    apply Finset.sum_le_sum
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    exact Nat.mul_le_mul_right (l j) (Nat.sub_le_sub_right (hw j hj1) 1)
  exact lt_of_le_of_lt hle (isSparseStepSeq_iff.mp hl i hi)

private def evenSparseAux (w : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 2)
  | i + 1 =>
    let s := (evenSparseAux w i).1
    let lNext := 2 * s + 2
    (s + (w (i + 1) - 1) * lNext, lNext)

private lemma evenSparseAux_fst (w : ℕ → ℕ) (i : ℕ) :
    (evenSparseAux w i).1 = ∑ j ∈ Finset.Ico 1 (i + 1), (w j - 1) * (evenSparseAux w j).2 := by
  induction i with
  | zero => simp [evenSparseAux]
  | succ i ih =>
    rw [evenSparseAux, Finset.sum_Ico_succ_top (by omega), ← ih]
    rfl

/-- For every weight sequence `w : ℕ → ℕ`, there exists a sparse step sequence `l` whose values
on `1 ≤ i` are all even. -/
theorem exists_even_isSparseStepSeq (w : ℕ → ℕ) :
    ∃ l : ℕ → ℕ, IsSparseStepSeq w l ∧ ∀ i, 1 ≤ i → Even (l i) := by
  refine ⟨fun i ↦ (evenSparseAux w i).2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases i with _ | m
    · omega
    · rw [← evenSparseAux_fst]
      simp only [evenSparseAux]
      omega
  · rcases i with _ | m
    · omega
    · refine ⟨(evenSparseAux w m).1 + 1, ?_⟩
      simp only [evenSparseAux]
      omega

/-- Every weight sequence `w : ℕ → ℕ` admits a sparse step sequence `l`. -/
theorem exists_isSparseStepSeq (w : ℕ → ℕ) : ∃ l : ℕ → ℕ, IsSparseStepSeq w l :=
  let ⟨l, hl, _⟩ := exists_even_isSparseStepSeq w
  ⟨l, hl⟩

/-- Positive non-vacuity witness: `IsSparseStepSeq` is inhabited for the concrete van der Waerden
tower `vdwTower (fun i ↦ i + 1) 2`. -/
theorem exists_isSparseStepSeq_vdwTower :
    ∃ l : ℕ → ℕ, IsSparseStepSeq (vdwTower (fun i ↦ i + 1) 2) l :=
  exists_isSparseStepSeq (vdwTower (fun i ↦ i + 1) 2)

/-- Negative benchmark witness: the constant-one step sequence `fun _ ↦ 1` fails
`IsSparseStepSeq w` whenever `2 ≤ w 1`. -/
theorem not_isSparseStepSeq_const_one {w : ℕ → ℕ} (hw : 2 ≤ w 1) :
    ¬ IsSparseStepSeq w (fun _ ↦ 1) := by
  intro h
  have h2 := isSparseStepSeq_iff.mp h 2 (by omega)
  simp only [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, mul_one] at h2
  omega

/-- Positive membership benchmark witness: `1` lies in `cubeUnion (fun _ ↦ 1) d (fun i ↦ i + 1)`
for every step sequence `d`. -/
theorem one_mem_cubeUnion_succ (d : ℕ → ℕ) :
    1 ∈ cubeUnion (fun _ ↦ 1) d (fun i ↦ i + 1) :=
  cubeLevel_subset_cubeUnion le_rfl (base_mem_cubeLevel (fun _ _ ↦ by omega))

/-- Negative membership benchmark witness: `0` never belongs to `cubeUnion a d k` when `a i` is
positive for all `1 ≤ i`. -/
theorem zero_notMem_cubeUnion_pos {a d k : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    0 ∉ cubeUnion a d k := by
  intro h0
  have h1 := pos_of_mem_cubeUnion ha h0
  omega

end SparseStepSeq

end Papers.arxiv_2305_08403
