module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Secluded Partitions of Euclidean Space by Half-Open Unit Cubes

This module constructs and verifies unconditionally (under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) the secluded unit-cube partitions of `Fin d → ℝ` cited in the
discussion (`4_discussion.tex:22-35`, `4_table.tex:12-13`) of Vander Woude, Dixon, Pavan,
Radcliffe, and Vinodchandran, *Neighborhood Variants of the KKM Lemma, Lebesgue Covering Theorem,
and Sperner's Lemma on the Cube* (`arXiv:2306.12593`):

1. **Part 1 (`secludedShift`, `secludedTile`)**: for every `d ≥ 1`, an explicit partition of
   `Fin d → ℝ` into translates of `[0, 1)^d` (`halfOpenCube d`) such that every closed `ℓ_∞`
   ball `Metric.closedBall p r` with `0 ≤ r ≤ 1 / (2 * d)` intersects at most `d + 1` tiles
   (`secludedTile_ball_encard_le`).
2. **Part 2 (`secludedBlockShift`, `secludedBlockTile`)**: for every `d : ℕ` and `n ≥ 1`, a
   blockwise product of `secludedTile` partitions of blocks of size at most `n`, partitioning
   `Fin d → ℝ` into translates of `[0, 1)^d` such that every closed `ℓ_∞` ball
   `Metric.closedBall p r` with `0 ≤ r ≤ 1 / (2 * n)` intersects at most
   `(n + 1) ^ ((d + n - 1) / n)` tiles (`secludedBlockTile_ball_encard_le`).
3. **Unit-cube coloring bridge (`4_discussion.tex:22-27`, Footnotes 6 & 7)**: properties of the
   induced tile-index maps `secludedTileIndex` and `secludedBlockTileIndex` on `[0, 1]^d`,
   including opposite-face separation, exact `2 ^ d` range cardinality via cube corners, and
   product-box preimages (`secludedTile_cube_inter_cards`, `secludedBlockTile_cube_inter_cards`).
-/

public section

namespace Papers.arxiv_2306_12593

open Set
open scoped Pointwise

section HalfOpenCube

/-- The half-open unit `d`-cube `[0, 1)^d` in `Fin d → ℝ`. -/
def halfOpenCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1

/-- Unfolding identity for `halfOpenCube`. -/
theorem halfOpenCube_def (d : ℕ) :
    halfOpenCube d = Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1 := (rfl)

/-- Coordinatewise characterization of membership in `halfOpenCube d`. -/
@[simp, grind =]
theorem mem_halfOpenCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ halfOpenCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i < 1 := by
  simp only [halfOpenCube_def, Set.mem_pi, Set.mem_univ, Set.mem_Ico, true_implies]

/-- The origin belongs to `halfOpenCube d`. -/
theorem zero_mem_halfOpenCube (d : ℕ) : (0 : Fin d → ℝ) ∈ halfOpenCube d :=
  mem_halfOpenCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩

/-- The half-open unit cube `halfOpenCube d` is nonempty. -/
theorem halfOpenCube_nonempty (d : ℕ) : (halfOpenCube d).Nonempty :=
  ⟨0, zero_mem_halfOpenCube d⟩

private lemma mem_vadd_halfOpenCube_iff {d : ℕ} {t x : Fin d → ℝ} :
    x ∈ t +ᵥ halfOpenCube d ↔ ∀ i : Fin d, t i ≤ x i ∧ x i < t i + 1 := by
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    have hui := mem_halfOpenCube_iff.mp hu i
    rw [vadd_eq_add, Pi.add_apply]
    exact ⟨by linarith, by linarith⟩
  · intro hx
    refine ⟨x - t, mem_halfOpenCube_iff.mpr fun i ↦ ?_, by rw [vadd_eq_add, add_sub_cancel]⟩
    have hxi := hx i
    exact ⟨sub_nonneg.mpr hxi.1, sub_lt_iff_lt_add'.mpr hxi.2⟩

private lemma vadd_halfOpenCube_eq_pi_Ico {d : ℕ} (t : Fin d → ℝ) :
    t +ᵥ halfOpenCube d = Set.pi Set.univ fun i ↦ Set.Ico (t i) (t i + 1) := by
  ext x
  simp only [mem_vadd_halfOpenCube_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ico, true_implies]

private lemma vadd_halfOpenCube_abs_sub_lt_one {d : ℕ} {t x y : Fin d → ℝ}
    (hx : x ∈ t +ᵥ halfOpenCube d) (hy : y ∈ t +ᵥ halfOpenCube d) :
    ∀ i : Fin d, |x i - y i| < 1 := by
  intro i
  have hxi := mem_vadd_halfOpenCube_iff.mp hx i
  have hyi := mem_vadd_halfOpenCube_iff.mp hy i
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma vadd_halfOpenCube_dist_lt_one {d : ℕ} {t x y : Fin d → ℝ}
    (hx : x ∈ t +ᵥ halfOpenCube d) (hy : y ∈ t +ᵥ halfOpenCube d) :
    dist x y < 1 := by
  rw [dist_pi_lt_iff zero_lt_one]
  intro i
  rw [Real.dist_eq]
  exact vadd_halfOpenCube_abs_sub_lt_one hx hy i

private lemma vadd_halfOpenCube_not_opposite_faces {d : ℕ} {t x y : Fin d → ℝ}
    (hx : x ∈ t +ᵥ halfOpenCube d) (hy : y ∈ t +ᵥ halfOpenCube d) :
    ¬ ∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0) := by
  rintro ⟨i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
  · have hlt := vadd_halfOpenCube_abs_sub_lt_one hx hy i
    rw [h0, h1] at hlt
    norm_num at hlt
  · have hlt := vadd_halfOpenCube_abs_sub_lt_one hx hy i
    rw [h1, h0] at hlt
    norm_num at hlt

end HalfOpenCube

section SecludedShiftTiling

/-- Alternating prefix sum of an integer shift vector `k : Fin d → ℤ`:
`altPrefixSum k 0 = 0` and `altPrefixSum k (m + 1) = k ⟨m, hm⟩ - altPrefixSum k m` for `m < d`. -/
def altPrefixSum {d : ℕ} (k : Fin d → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => if h : m < d then k ⟨m, h⟩ - altPrefixSum k m else 0

/-- Base value `altPrefixSum k 0 = 0`. -/
@[simp]
theorem altPrefixSum_zero {d : ℕ} (k : Fin d → ℤ) : altPrefixSum k 0 = 0 := (rfl)

/-- Unfolding identity for `altPrefixSum` at successor indices. -/
theorem altPrefixSum_succ {d : ℕ} (k : Fin d → ℤ) (m : ℕ) :
    altPrefixSum k (m + 1) = if h : m < d then k ⟨m, h⟩ - altPrefixSum k m else 0 := (rfl)

/-- Recurrence for `altPrefixSum` when `m < d`. -/
@[simp]
theorem altPrefixSum_succ_of_lt {d : ℕ} (k : Fin d → ℤ) {m : ℕ} (hm : m < d) :
    altPrefixSum k (m + 1) = k ⟨m, hm⟩ - altPrefixSum k m := by
  simp [altPrefixSum_succ, hm]

/-- Recurrence for `altPrefixSum` at a `Fin d` index. -/
theorem altPrefixSum_succ_fin {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    altPrefixSum k (i.val + 1) = k i - altPrefixSum k i.val := by
  rw [altPrefixSum_succ_of_lt k i.isLt]

private lemma altPrefixSum_congr_of_lt {d : ℕ} {k₁ k₂ : Fin d → ℤ} {m : ℕ}
    (h : ∀ j : Fin d, j.val < m → k₁ j = k₂ j) :
    altPrefixSum k₁ m = altPrefixSum k₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < d
    · rw [altPrefixSum_succ_of_lt k₁ hm, altPrefixSum_succ_of_lt k₂ hm,
        h ⟨m, hm⟩ (Nat.lt_succ_self m),
        ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]
    · simp [altPrefixSum_succ, hm]

/-- The `i`-th coordinate shift of the `(d + 1, 1 / (2 * d))`-secluded unit-cube tiling
indexed by `k : Fin d → ℤ`. -/
noncomputable def secludedShift {d : ℕ} (k : Fin d → ℤ) (i : Fin d) : ℝ :=
  (k i : ℝ) + (altPrefixSum k i : ℝ) / ((i : ℕ) + 1 : ℝ)

/-- Unfolding identity for `secludedShift`. -/
theorem secludedShift_def {d : ℕ} (k : Fin d → ℤ) :
    secludedShift k =
      fun i ↦ (k i : ℝ) + (altPrefixSum k i : ℝ) / ((i : ℕ) + 1 : ℝ) := (rfl)

/-- Coordinatewise evaluation of `secludedShift`. -/
theorem secludedShift_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    secludedShift k i = (k i : ℝ) + (altPrefixSum k i : ℝ) / ((i : ℕ) + 1 : ℝ) := (rfl)

/-- The half-open unit cube tile at integer label `k : Fin d → ℤ` in the secluded partition. -/
noncomputable def secludedTile {d : ℕ} (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  secludedShift k +ᵥ halfOpenCube d

/-- Unfolding identity for `secludedTile`. -/
theorem secludedTile_def {d : ℕ} (k : Fin d → ℤ) :
    secludedTile k = secludedShift k +ᵥ halfOpenCube d := (rfl)

/-- Coordinatewise characterization of membership in `secludedTile k`. -/
@[simp, grind =]
theorem mem_secludedTile_iff {d : ℕ} {k : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ secludedTile k ↔
      ∀ i : Fin d, secludedShift k i ≤ x i ∧ x i < secludedShift k i + 1 := by
  rw [secludedTile_def, mem_vadd_halfOpenCube_iff]

/-- Presentation of `secludedTile k` as a product of half-open unit intervals. -/
theorem secludedTile_eq_pi_Ico {d : ℕ} (k : Fin d → ℤ) :
    secludedTile k =
      Set.pi Set.univ fun i ↦ Set.Ico (secludedShift k i) (secludedShift k i + 1) := by
  rw [secludedTile_def, vadd_halfOpenCube_eq_pi_Ico]

/-- The anchor point `secludedShift k` belongs to `secludedTile k`. -/
theorem secludedShift_mem_secludedTile {d : ℕ} (k : Fin d → ℤ) :
    secludedShift k ∈ secludedTile k :=
  mem_secludedTile_iff.mpr fun _ ↦ ⟨le_rfl, lt_add_one _⟩

private noncomputable def greedyPrefixSum {d : ℕ} (x : Fin d → ℝ) : ℕ → ℤ
  | 0 => 0
  | m + 1 =>
    if hm : m < d then
      ⌊x ⟨m, hm⟩ - (greedyPrefixSum x m : ℝ) / ((m : ℝ) + 1)⌋ - greedyPrefixSum x m
    else 0

private noncomputable def greedyCoord {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℤ :=
  ⌊x i - (greedyPrefixSum x i.val : ℝ) / ((i : ℕ) + 1 : ℝ)⌋

private lemma altPrefixSum_greedyCoord {d : ℕ} (x : Fin d → ℝ) (m : ℕ) :
    altPrefixSum (greedyCoord x) m = greedyPrefixSum x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < d
    · rw [altPrefixSum_succ_of_lt (greedyCoord x) hm, ih]
      simp [greedyPrefixSum, greedyCoord, hm]
    · simp [altPrefixSum_succ, greedyPrefixSum, hm]

/-- **Partition property**: every point `x : Fin d → ℝ` belongs to a unique `secludedTile k`. -/
theorem existsUnique_mem_secludedTile {d : ℕ} (x : Fin d → ℝ) :
    ∃! k : Fin d → ℤ, x ∈ secludedTile k := by
  refine ⟨greedyCoord x, ?_, ?_⟩
  · refine mem_secludedTile_iff.mpr fun i ↦ ?_
    rw [secludedShift_apply, altPrefixSum_greedyCoord]
    set r : ℝ := (greedyPrefixSum x i.val : ℝ) / ((i : ℕ) + 1 : ℝ)
    have hfl : (greedyCoord x i : ℝ) ≤ x i - r := Int.floor_le (x i - r)
    have hlt : x i - r < (greedyCoord x i : ℝ) + 1 := Int.lt_floor_add_one (x i - r)
    exact ⟨by linarith, by linarith⟩
  · intro k hk
    have hprefix : ∀ m : ℕ, ∀ hm : m < d, k ⟨m, hm⟩ = greedyCoord x ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        have hag : ∀ j : Fin d, j.val < m → k j = greedyCoord x j := by
          intro j hj
          have hjeq := ih j.val hj j.isLt
          exact Fin.eta j j.isLt ▸ hjeq
        have hs : altPrefixSum k m = greedyPrefixSum x m := by
          rw [altPrefixSum_congr_of_lt hag, altPrefixSum_greedyCoord]
        have hkm := mem_secludedTile_iff.mp hk ⟨m, hm⟩
        rw [secludedShift_apply] at hkm
        change (k ⟨m, hm⟩ : ℝ) + (altPrefixSum k m : ℝ) / ((m : ℝ) + 1) ≤ x ⟨m, hm⟩ ∧
          x ⟨m, hm⟩ < (k ⟨m, hm⟩ : ℝ) + (altPrefixSum k m : ℝ) / ((m : ℝ) + 1) + 1 at hkm
        rw [hs] at hkm
        set r : ℝ := (greedyPrefixSum x m : ℝ) / ((m : ℝ) + 1)
        have hfl : k ⟨m, hm⟩ = ⌊x ⟨m, hm⟩ - r⌋ :=
          (Int.floor_eq_iff.mpr ⟨by linarith [hkm.1], by linarith [hkm.2]⟩).symm
        simpa [greedyCoord, r] using hfl
    ext i
    exact hprefix i.val i.isLt

/-- Distinct integer vectors label distinct tiles `secludedTile k`. -/
theorem secludedTile_injective (d : ℕ) :
    Function.Injective (secludedTile (d := d)) := by
  intro k₁ k₂ hEq
  have h1 : secludedShift k₁ ∈ secludedTile k₁ := secludedShift_mem_secludedTile k₁
  have h2 : secludedShift k₁ ∈ secludedTile k₂ := hEq ▸ h1
  exact (existsUnique_mem_secludedTile (secludedShift k₁)).unique h1 h2

/-- Distinct tiles `secludedTile k₁` and `secludedTile k₂` are disjoint. -/
theorem secludedTile_pairwise_disjoint (d : ℕ) :
    Pairwise fun k₁ k₂ : Fin d → ℤ ↦ Disjoint (secludedTile k₁) (secludedTile k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((existsUnique_mem_secludedTile x).unique hx₁ hx₂)

private lemma hitting_shift_diff_lt {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / (2 * (d : ℝ))) {k₁ k₂ : Fin d → ℤ}
    (hk₁ : (Metric.closedBall p r ∩ secludedTile k₁).Nonempty)
    (hk₂ : (Metric.closedBall p r ∩ secludedTile k₂).Nonempty) (j : Fin d) :
    |secludedShift k₁ j - secludedShift k₂ j| < 1 + 1 / ((j : ℕ) + 1 : ℝ) := by
  obtain ⟨x₁, hx₁_ball, hx₁_tile⟩ := hk₁
  obtain ⟨x₂, hx₂_ball, hx₂_tile⟩ := hk₂
  have hx₁_dist : |x₁ j - p j| ≤ r := by
    simpa [Real.dist_eq] using (dist_pi_le_iff hr₀).mp (Metric.mem_closedBall.mp hx₁_ball) j
  have hx₂_dist : |x₂ j - p j| ≤ r := by
    simpa [Real.dist_eq] using (dist_pi_le_iff hr₀).mp (Metric.mem_closedBall.mp hx₂_ball) j
  have hx₁_t := mem_secludedTile_iff.mp hx₁_tile j
  have hx₂_t := mem_secludedTile_iff.mp hx₂_tile j
  rw [abs_le] at hx₁_dist hx₂_dist
  have hdiff_lt : |secludedShift k₁ j - secludedShift k₂ j| < 1 + 2 * r := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < ((j : ℕ) + 1 : ℝ) := by positivity
  have hj_le_d : ((j : ℕ) + 1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast j.isLt
  have h2r : 2 * r ≤ 1 / (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (1 / (2 * (d : ℝ))) = 1 / (d : ℝ) := by
      field_simp [hd_pos.ne']
    linarith
  have hinv_le : 1 / (d : ℝ) ≤ 1 / ((j : ℕ) + 1 : ℝ) :=
    one_div_le_one_div_of_le hj_pos hj_le_d
  linarith

private lemma hitting_prefix_induction {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / (2 * (d : ℝ))) {m : ℕ} (hm : m ≤ d) :
    ∀ ⦃k₁ k₂ : Fin d → ℤ⦄,
      (Metric.closedBall p r ∩ secludedTile k₁).Nonempty →
      (Metric.closedBall p r ∩ secludedTile k₂).Nonempty →
      (altPrefixSum k₁ m = altPrefixSum k₂ m → ∀ j : Fin d, j.val < m → k₁ j = k₂ j) ∧
        |altPrefixSum k₁ m - altPrefixSum k₂ m| ≤ (m : ℤ) := by
  induction m with
  | zero =>
    intro k₁ k₂ _ _
    exact ⟨fun _ j hj ↦ absurd hj (Nat.not_lt_zero _), by simp⟩
  | succ m ih =>
    intro k₁ k₂ hk₁ hk₂
    have hm_le : m ≤ d := Nat.le_of_succ_le hm
    have hm_lt : m < d := hm
    obtain ⟨ih_inj, ih_bd⟩ := ih hm_le hk₁ hk₂
    let j₀ : Fin d := ⟨m, hm_lt⟩
    have hshift := hitting_shift_diff_lt hd p hr₀ hr hk₁ hk₂ j₀
    rw [secludedShift_apply, secludedShift_apply] at hshift
    set a : ℤ := k₁ j₀ - k₂ j₀
    set δ : ℤ := altPrefixSum k₁ m - altPrefixSum k₂ m
    have hden_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hshift_rew :
        |(a : ℝ) + (δ : ℝ) / ((m : ℝ) + 1)| < 1 + 1 / ((m : ℝ) + 1) := by
      have hrew : ((k₁ j₀ : ℝ) + (altPrefixSum k₁ m : ℝ) / ((m : ℝ) + 1)) -
          ((k₂ j₀ : ℝ) + (altPrefixSum k₂ m : ℝ) / ((m : ℝ) + 1)) =
          (a : ℝ) + (δ : ℝ) / ((m : ℝ) + 1) := by
        simp only [a, δ]
        push_cast
        ring
      simpa [j₀, hrew] using hshift
    have hmul_lt : |(a : ℝ) * ((m : ℝ) + 1) + (δ : ℝ)| < (m : ℝ) + 2 := by
      have h1 := mul_lt_mul_of_pos_right hshift_rew hden_pos
      have hlhs : |(a : ℝ) + (δ : ℝ) / ((m : ℝ) + 1)| * ((m : ℝ) + 1) =
          |(a : ℝ) * ((m : ℝ) + 1) + (δ : ℝ)| := by
        have heq : ((a : ℝ) + (δ : ℝ) / ((m : ℝ) + 1)) * ((m : ℝ) + 1) =
            (a : ℝ) * ((m : ℝ) + 1) + (δ : ℝ) := by
          field_simp [hden_pos.ne']
        rw [← heq, abs_mul, abs_of_pos hden_pos]
      have hrhs : (1 + 1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = (m : ℝ) + 2 := by
        field_simp [hden_pos.ne']
        ring
      linarith
    have hint_lt : |a * ((m : ℤ) + 1) + δ| < (m : ℤ) + 2 := by
      exact_mod_cast hmul_lt
    have hint_le : -(m : ℤ) - 1 ≤ a * ((m : ℤ) + 1) + δ ∧
        a * ((m : ℤ) + 1) + δ ≤ (m : ℤ) + 1 := by
      rw [abs_lt] at hint_lt
      omega
    have hδ_le : -(m : ℤ) ≤ δ ∧ δ ≤ (m : ℤ) := abs_le.mp ih_bd
    have hnext : altPrefixSum k₁ (m + 1) - altPrefixSum k₂ (m + 1) = a - δ := by
      rw [altPrefixSum_succ_of_lt k₁ hm_lt, altPrefixSum_succ_of_lt k₂ hm_lt]
      simp only [a, δ, j₀]
      ring
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    rcases lt_trichotomy δ 0 with hδ_neg | hδ_zero | hδ_pos
    · have ha0 : 0 ≤ a := by
        by_contra! ha_lt
        have hprod : a * ((m : ℤ) + 1) ≤ -((m : ℤ) + 1) := by nlinarith
        omega
      have ha1 : a ≤ 1 := by
        by_contra! ha_gt
        have hprod : 2 * ((m : ℤ) + 1) ≤ a * ((m : ℤ) + 1) := by nlinarith
        omega
      have hne_zero : a - δ ≠ 0 := by omega
      have hbd_next : |a - δ| ≤ (m : ℤ) + 1 := by
        rw [abs_le]
        omega
      refine ⟨fun hEq _ _ ↦ absurd (sub_eq_zero.mpr hEq) (hnext ▸ hne_zero), ?_⟩
      simpa [hnext] using hbd_next
    · have ha1 : a ≤ 1 := by
        by_contra! ha_gt
        have hprod : 2 * ((m : ℤ) + 1) ≤ a * ((m : ℤ) + 1) := by nlinarith
        omega
      have ha_neg1 : -1 ≤ a := by
        by_contra! ha_lt
        have hprod : a * ((m : ℤ) + 1) ≤ -2 * ((m : ℤ) + 1) := by nlinarith
        omega
      have hbd_next : |a - δ| ≤ (m : ℤ) + 1 := by
        rw [abs_le]
        omega
      refine ⟨fun hEq j hj ↦ ?_, by simpa [hnext] using hbd_next⟩
      have ha_zero : a = 0 := by
        have hsub : a - δ = 0 := hnext ▸ sub_eq_zero.mpr hEq
        omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · exact ih_inj (sub_eq_zero.mp hδ_zero) j hj_lt
      · have hj_eq_fin : j = j₀ := Fin.ext hj_eq
        rw [hj_eq_fin]
        exact sub_eq_zero.mp ha_zero
    · have ha0 : a ≤ 0 := by
        by_contra! ha_gt
        have hprod : (m : ℤ) + 1 ≤ a * ((m : ℤ) + 1) := by nlinarith
        omega
      have ha_neg1 : -1 ≤ a := by
        by_contra! ha_lt
        have hprod : a * ((m : ℤ) + 1) ≤ -2 * ((m : ℤ) + 1) := by nlinarith
        omega
      have hne_zero : a - δ ≠ 0 := by omega
      have hbd_next : |a - δ| ≤ (m : ℤ) + 1 := by
        rw [abs_le]
        omega
      refine ⟨fun hEq _ _ ↦ absurd (sub_eq_zero.mpr hEq) (hnext ▸ hne_zero), ?_⟩
      simpa [hnext] using hbd_next

/-- **Theorem 7.20 (`geometry_of_rounding`, `4_discussion.tex:22-27`, `4_table.tex:12`)**:
for `1 ≤ d`, `p : Fin d → ℝ`, and `0 ≤ r ≤ 1 / (2 * d)`, the closed `ℓ_∞` ball
`Metric.closedBall p r` intersects at most `d + 1` tiles of the `secludedTile` partition. -/
theorem secludedTile_ball_encard_le {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / (2 * (d : ℝ))) :
    {k : Fin d → ℤ | (Metric.closedBall p r ∩ secludedTile k).Nonempty}.encard ≤
      (d + 1 : ℕ∞) := by
  classical
  set H : Set (Fin d → ℤ) :=
    {k : Fin d → ℤ | (Metric.closedBall p r ∩ secludedTile k).Nonempty}
  let f : (Fin d → ℤ) → ℤ := fun k ↦ altPrefixSum k d
  by_cases hH : H.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hH
    have hinj : Set.InjOn f H := by
      intro k₁ hk₁ k₂ hk₂ hEq
      have hstep := (hitting_prefix_induction hd p hr₀ hr le_rfl hk₁ hk₂).1 hEq
      ext j
      exact hstep j j.isLt
    have hbd : ∀ k₁ ∈ H, ∀ k₂ ∈ H, |f k₁ - f k₂| ≤ (d : ℤ) := fun k₁ hk₁ k₂ hk₂ ↦
      (hitting_prefix_induction hd p hr₀ hr le_rfl hk₁ hk₂).2
    have hsub₀ : f '' H ⊆ (Finset.Icc (f k₀ - (d : ℤ)) (f k₀ + (d : ℤ)) : Set ℤ) := by
      rintro z ⟨k, hk, rfl⟩
      have hdz := abs_le.mp (hbd k hk k₀ hk₀)
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    have hfin : (f '' H).Finite := (Finset.finite_toSet _).subset hsub₀
    have hne_fin : hfin.toFinset.Nonempty := by
      rw [Set.Finite.toFinset_nonempty]
      exact ⟨f k₀, k₀, hk₀, rfl⟩
    let m_min : ℤ := hfin.toFinset.min' hne_fin
    have hm_min_mem : m_min ∈ f '' H :=
      (Set.Finite.mem_toFinset hfin).mp (Finset.min'_mem _ hne_fin)
    obtain ⟨k_min, hk_min, hk_min_eq⟩ := hm_min_mem
    have hsub_min : f '' H ⊆ (Finset.Icc m_min (m_min + (d : ℤ)) : Set ℤ) := by
      rintro z ⟨k, hk, rfl⟩
      have hz_mem : f k ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr ⟨k, hk, rfl⟩
      have hle_min : m_min ≤ f k := Finset.min'_le _ _ hz_mem
      have hle_max : f k ≤ m_min + (d : ℤ) := by
        have hdz := (abs_le.mp (hbd k hk k_min hk_min)).2
        omega
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hle_min, hle_max⟩
    have hcard : (Finset.Icc m_min (m_min + (d : ℤ))).card = d + 1 := by
      rw [Int.card_Icc]
      omega
    calc
      H.encard = (f '' H).encard := (hinj.encard_image).symm
      _ ≤ ((Finset.Icc m_min (m_min + (d : ℤ)) : Finset ℤ) : Set ℤ).encard :=
          Set.encard_le_encard hsub_min
      _ = ((Finset.Icc m_min (m_min + (d : ℤ))).card : ℕ∞) :=
          Set.encard_coe_eq_coe_finsetCard _
      _ = (d + 1 : ℕ∞) := by
          rw [hcard]
          norm_cast
  · rw [Set.not_nonempty_iff_eq_empty.mp hH, Set.encard_empty]
    simp

end SecludedShiftTiling

section SecludedBlockTiling

/-- Number of blocks of size at most `n` covering `Fin d`: `(d + n - 1) / n` (equals `⌈d / n⌉₊`
for `1 ≤ n`). -/
def blockCount (d n : ℕ) : ℕ := (d + n - 1) / n

/-- Unfolding identity for `blockCount`. -/
theorem blockCount_def (d n : ℕ) : blockCount d n = (d + n - 1) / n := (rfl)

/-- For `1 ≤ n`, `blockCount d n` equals the ceiling `⌈(d : ℝ) / n⌉₊`. -/
theorem blockCount_eq_natCeil {d n : ℕ} (hn : 1 ≤ n) :
    blockCount d n = ⌈(d : ℝ) / n⌉₊ := by
  rw [blockCount_def]
  symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hd0 : d = 0
  · subst hd0
    simp [Nat.div_eq_of_lt (Nat.sub_lt hn zero_lt_one)]
  · have hpos : 0 < (d + n - 1) / n := by
      rw [Nat.div_pos_iff]
      exact ⟨hn, by omega⟩
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt hpos)]
    have hdiv := Nat.div_add_mod (d + n - 1) n
    have hmod := Nat.mod_lt (d + n - 1) hn
    rw [mul_comm n _] at hdiv
    have hle : d ≤ ((d + n - 1) / n) * n := by omega
    have hmul : ((d + n - 1) / n) * n ≤ d + n - 1 := Nat.div_mul_le_self (d + n - 1) n
    have hsub : ((d + n - 1) / n - 1) * n + n = ((d + n - 1) / n) * n := by
      rw [← add_one_mul]
      congr 1
      omega
    have hlt : ((d + n - 1) / n - 1) * n < d := by omega
    constructor
    · rw [lt_div_iff₀ hn_pos]
      exact_mod_cast hlt
    · rw [div_le_iff₀ hn_pos]
      exact_mod_cast hle

/-- Length of the `b`-th block when partitioning `Fin d` into blocks of size at most `n`. -/
def blockLen (d n : ℕ) (b : Fin (blockCount d n)) : ℕ := min n (d - b.val * n)

/-- Unfolding identity for `blockLen`. -/
theorem blockLen_def (d n : ℕ) (b : Fin (blockCount d n)) :
    blockLen d n b = min n (d - b.val * n) := (rfl)

/-- Every block in the partition of `Fin d` into blocks of size at most `n` (`1 ≤ n`) has length
at least `1`. -/
theorem one_le_blockLen {d n : ℕ} (hn : 1 ≤ n) (b : Fin (blockCount d n)) :
    1 ≤ blockLen d n b := by
  have hb : b.val < (d + n - 1) / n := b.isLt
  have hmul : (b.val + 1) * n ≤ d + n - 1 := by
    have h1 : b.val + 1 ≤ (d + n - 1) / n := hb
    calc
      (b.val + 1) * n ≤ ((d + n - 1) / n) * n := Nat.mul_le_mul_right n h1
      _ ≤ d + n - 1 := Nat.div_mul_le_self (d + n - 1) n
  have hbn : b.val * n < d := by
    rw [add_mul, one_mul] at hmul
    omega
  rw [blockLen_def]
  exact le_min hn (by omega)

/-- Every block in the partition has length at most `n`. -/
theorem blockLen_le {d n : ℕ} (b : Fin (blockCount d n)) : blockLen d n b ≤ n :=
  min_le_left n _

private lemma div_lt_blockCount {d n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i < d) :
    i / n < blockCount d n := by
  rw [blockCount_def]
  have h1 : i / n ≤ (d - 1) / n := Nat.div_le_div_right (by omega)
  have h2 : (d - 1) / n + 1 = (d + n - 1) / n := by
    have hadd : d + n - 1 = (d - 1) + n := by omega
    rw [hadd, Nat.add_div_right (d - 1) (Nat.pos_of_ne_zero (by omega))]
  omega

/-- Coordinate equivalence splitting `Fin d` into `blockCount d n` contiguous blocks of sizes
`blockLen d n b ≤ n` when `1 ≤ n`. -/
def blockEquiv {d n : ℕ} (hn : 1 ≤ n) :
    Fin d ≃ Σ b : Fin (blockCount d n), Fin (blockLen d n b) where
  toFun i :=
    let b : Fin (blockCount d n) := ⟨i.val / n, div_lt_blockCount hn i.isLt⟩
    have hmod_n : i.val % n < n := Nat.mod_lt i.val hn
    have hmod_rem : i.val % n < d - b.val * n := by
      have hdiv := Nat.div_add_mod i.val n
      have hmul : b.val * n + i.val % n = i.val := by
        simpa [b, mul_comm] using hdiv
      omega
    ⟨b, ⟨i.val % n, lt_min hmod_n hmod_rem⟩⟩
  invFun p :=
    have hj_lt : p.2.val < d - p.1.val * n := lt_of_lt_of_le p.2.isLt (min_le_right _ _)
    have h1 : 1 ≤ blockLen d n p.1 := one_le_blockLen hn p.1
    have hpos : 0 < d - p.1.val * n := lt_of_lt_of_le h1 (min_le_right _ _)
    ⟨p.1.val * n + p.2.val, by omega⟩
  left_inv i := by
    ext
    dsimp only
    rw [Nat.div_add_mod']
  right_inv p := by
    rcases p with ⟨b, j⟩
    have hj_lt : j.val < n := lt_of_lt_of_le j.isLt (blockLen_le b)
    have hdiv : (b.val * n + j.val) / n = b.val := by
      rw [mul_comm b.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj_lt, add_zero]
    have hmod : (b.val * n + j.val) % n = j.val := by
      rw [mul_comm b.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
    have hb_eq :
        (⟨(b.val * n + j.val) / n,
          div_lt_blockCount hn
            (Nat.add_lt_of_lt_sub'
              (lt_of_lt_of_le j.isLt (min_le_right n (d - b.val * n))))⟩ :
            Fin (blockCount d n)) = b :=
      Fin.ext hdiv
    refine Sigma.ext hb_eq ?_
    exact (Fin.heq_ext_iff (congrArg (blockLen d n) hb_eq)).mpr hmod

/-- Restriction of `k : Fin d → ℤ` to the `b`-th block of size `blockLen d n b`. -/
def blockSlice {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) (b : Fin (blockCount d n)) :
    Fin (blockLen d n b) → ℤ :=
  fun j ↦ k ((blockEquiv hn).symm ⟨b, j⟩)

/-- Unfolding identity for `blockSlice`. -/
theorem blockSlice_def {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) (b : Fin (blockCount d n)) :
    blockSlice hn k b = fun j ↦ k ((blockEquiv hn).symm ⟨b, j⟩) := (rfl)

/-- Coordinatewise evaluation of `blockSlice`. -/
@[simp, grind =]
theorem blockSlice_apply {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ)
    (b : Fin (blockCount d n)) (j : Fin (blockLen d n b)) :
    blockSlice hn k b j = k ((blockEquiv hn).symm ⟨b, j⟩) := (rfl)

private def sliceEquiv {d n : ℕ} (hn : 1 ≤ n) :
    (Fin d → ℤ) ≃ ∀ b : Fin (blockCount d n), Fin (blockLen d n b) → ℤ where
  toFun k := blockSlice hn k
  invFun K i := (fun p : Σ b : Fin (blockCount d n), Fin (blockLen d n b) ↦ K p.1 p.2)
    (blockEquiv hn i)
  left_inv k := by
    ext i
    dsimp only [blockSlice]
    rw [(blockEquiv hn).symm_apply_apply]
  right_inv K := by
    ext b j
    dsimp only [blockSlice]
    rw [(blockEquiv hn).apply_symm_apply ⟨b, j⟩]

private def realSliceEquiv {d n : ℕ} (hn : 1 ≤ n) :
    (Fin d → ℝ) ≃ ∀ b : Fin (blockCount d n), Fin (blockLen d n b) → ℝ where
  toFun x b j := x ((blockEquiv hn).symm ⟨b, j⟩)
  invFun X i := (fun p : Σ b : Fin (blockCount d n), Fin (blockLen d n b) ↦ X p.1 p.2)
    (blockEquiv hn i)
  left_inv x := by
    ext i
    dsimp only
    rw [(blockEquiv hn).symm_apply_apply]
  right_inv X := by
    ext b j
    dsimp only
    rw [(blockEquiv hn).apply_symm_apply ⟨b, j⟩]

/-- Coordinate shift for the blockwise secluded partition with block-size cap `n` (`1 ≤ n`),
evaluated independently via `secludedShift` on each block of length `blockLen d n b ≤ n`. -/
noncomputable def secludedBlockShift {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) (i : Fin d) : ℝ :=
  (fun p : Σ b : Fin (blockCount d n), Fin (blockLen d n b) ↦
    secludedShift (blockSlice hn k p.1) p.2) (blockEquiv hn i)

/-- Unfolding identity for `secludedBlockShift`. -/
theorem secludedBlockShift_def {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) :
    secludedBlockShift hn k = fun i ↦
      (fun p : Σ b : Fin (blockCount d n), Fin (blockLen d n b) ↦
        secludedShift (blockSlice hn k p.1) p.2) (blockEquiv hn i) := (rfl)

/-- Evaluating `secludedBlockShift` at the coordinate `(blockEquiv hn).symm ⟨b, j⟩` reduces to
`secludedShift` on the `b`-th block slice. -/
@[simp]
theorem secludedBlockShift_apply_symm {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ)
    (b : Fin (blockCount d n)) (j : Fin (blockLen d n b)) :
    secludedBlockShift hn k ((blockEquiv hn).symm ⟨b, j⟩) =
      secludedShift (blockSlice hn k b) j := by
  rw [secludedBlockShift_def]
  dsimp only
  rw [(blockEquiv hn).apply_symm_apply ⟨b, j⟩]

/-- The half-open unit cube tile at integer label `k : Fin d → ℤ` in the blockwise secluded
partition with block bound `n` (`1 ≤ n`). -/
noncomputable def secludedBlockTile {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) :
    Set (Fin d → ℝ) :=
  secludedBlockShift hn k +ᵥ halfOpenCube d

/-- Unfolding identity for `secludedBlockTile`. -/
theorem secludedBlockTile_def {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) :
    secludedBlockTile hn k = secludedBlockShift hn k +ᵥ halfOpenCube d := (rfl)

/-- Coordinatewise characterization of membership in `secludedBlockTile hn k`. -/
@[simp, grind =]
theorem mem_secludedBlockTile_iff {d n : ℕ} (hn : 1 ≤ n) {k : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ secludedBlockTile hn k ↔
      ∀ i : Fin d, secludedBlockShift hn k i ≤ x i ∧ x i < secludedBlockShift hn k i + 1 := by
  rw [secludedBlockTile_def, mem_vadd_halfOpenCube_iff]

/-- Presentation of `secludedBlockTile hn k` as a product of half-open unit intervals. -/
theorem secludedBlockTile_eq_pi_Ico {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) :
    secludedBlockTile hn k =
      Set.pi Set.univ
        fun i ↦ Set.Ico (secludedBlockShift hn k i) (secludedBlockShift hn k i + 1) := by
  rw [secludedBlockTile_def, vadd_halfOpenCube_eq_pi_Ico]

/-- The anchor point `secludedBlockShift hn k` belongs to `secludedBlockTile hn k`. -/
theorem secludedBlockShift_mem_secludedBlockTile {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) :
    secludedBlockShift hn k ∈ secludedBlockTile hn k :=
  mem_secludedBlockTile_iff hn |>.mpr fun _ ↦ ⟨le_rfl, lt_add_one _⟩

private lemma mem_secludedBlockTile_iff_forall_block {d n : ℕ} (hn : 1 ≤ n) {k : Fin d → ℤ}
    {x : Fin d → ℝ} :
    x ∈ secludedBlockTile hn k ↔
      ∀ b : Fin (blockCount d n), realSliceEquiv hn x b ∈ secludedTile (sliceEquiv hn k b) := by
  rw [mem_secludedBlockTile_iff]
  constructor
  · intro hx b
    refine mem_secludedTile_iff.mpr fun j ↦ ?_
    have hxi := hx ((blockEquiv hn).symm ⟨b, j⟩)
    simpa [realSliceEquiv, sliceEquiv] using hxi
  · intro hx i
    have hbi := mem_secludedTile_iff.mp (hx (blockEquiv hn i).1) (blockEquiv hn i).2
    have hrew : realSliceEquiv hn x (blockEquiv hn i).1 (blockEquiv hn i).2 = x i := by
      change x ((blockEquiv hn).symm ⟨(blockEquiv hn i).1, (blockEquiv hn i).2⟩) = x i
      rw [Sigma.eta, (blockEquiv hn).symm_apply_apply]
    simpa [secludedBlockShift, sliceEquiv, hrew] using hbi

/-- **Partition property**: every point `x : Fin d → ℝ` belongs to a unique
`secludedBlockTile hn k`. -/
theorem existsUnique_mem_secludedBlockTile {d n : ℕ} (hn : 1 ≤ n) (x : Fin d → ℝ) :
    ∃! k : Fin d → ℤ, x ∈ secludedBlockTile hn k := by
  let K : ∀ b : Fin (blockCount d n), Fin (blockLen d n b) → ℤ := fun b ↦
    Classical.choose (existsUnique_mem_secludedTile (realSliceEquiv hn x b)).exists
  have hK : ∀ b, realSliceEquiv hn x b ∈ secludedTile (K b) := fun b ↦
    Classical.choose_spec (existsUnique_mem_secludedTile (realSliceEquiv hn x b)).exists
  refine ⟨(sliceEquiv hn).symm K, ?_, ?_⟩
  · dsimp only
    rw [mem_secludedBlockTile_iff_forall_block]
    intro b
    rw [(sliceEquiv hn).apply_symm_apply]
    exact hK b
  · intro k hk
    rw [mem_secludedBlockTile_iff_forall_block] at hk
    apply (sliceEquiv hn).injective
    rw [(sliceEquiv hn).apply_symm_apply]
    funext b
    exact (existsUnique_mem_secludedTile (realSliceEquiv hn x b)).unique (hk b) (hK b)

/-- Distinct integer vectors label distinct blockwise tiles `secludedBlockTile hn k`. -/
theorem secludedBlockTile_injective {d n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (secludedBlockTile (d := d) hn) := by
  intro k₁ k₂ hEq
  have h1 : secludedBlockShift hn k₁ ∈ secludedBlockTile hn k₁ :=
    secludedBlockShift_mem_secludedBlockTile hn k₁
  have h2 : secludedBlockShift hn k₁ ∈ secludedBlockTile hn k₂ := hEq ▸ h1
  exact (existsUnique_mem_secludedBlockTile hn (secludedBlockShift hn k₁)).unique h1 h2

/-- Distinct blockwise tiles `secludedBlockTile hn k₁` and `secludedBlockTile hn k₂` are
disjoint. -/
theorem secludedBlockTile_pairwise_disjoint {d n : ℕ} (hn : 1 ≤ n) :
    Pairwise fun k₁ k₂ : Fin d → ℤ ↦
      Disjoint (secludedBlockTile hn k₁) (secludedBlockTile hn k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((existsUnique_mem_secludedBlockTile hn x).unique hx₁ hx₂)

/-- **Theorem 1.9 (`FOCS23_submission`, `4_discussion.tex:29-31`, `4_table.tex:13`)**:
for `d : ℕ`, `1 ≤ n`, `p : Fin d → ℝ`, and `0 ≤ r ≤ 1 / (2 * n)`, the closed `ℓ_∞` ball
`Metric.closedBall p r` intersects at most `(n + 1) ^ ((d + n - 1) / n)` tiles of
`secludedBlockTile hn`. -/
theorem secludedBlockTile_ball_encard_le {d n : ℕ} (hn : 1 ≤ n) (p : Fin d → ℝ) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / (2 * (n : ℝ))) :
    {k : Fin d → ℤ | (Metric.closedBall p r ∩ secludedBlockTile hn k).Nonempty}.encard ≤
      ((n + 1 : ℕ) ^ ((d + n - 1) / n) : ℕ∞) := by
  let H : Set (Fin d → ℤ) :=
    {k : Fin d → ℤ | (Metric.closedBall p r ∩ secludedBlockTile hn k).Nonempty}
  let Hb : ∀ b : Fin (blockCount d n), Set (Fin (blockLen d n b) → ℤ) := fun b ↦
    {kb : Fin (blockLen d n b) → ℤ |
      (Metric.closedBall (realSliceEquiv hn p b) r ∩ secludedTile kb).Nonempty}
  have hsub : sliceEquiv hn '' H ⊆ Set.pi Set.univ Hb := by
    rintro _ ⟨k, ⟨x, hx_ball, hx_tile⟩, rfl⟩ b _
    refine ⟨realSliceEquiv hn x b, ?_, (mem_secludedBlockTile_iff_forall_block hn).mp hx_tile b⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff hr₀]
    intro j
    exact (dist_le_pi_dist x p ((blockEquiv hn).symm ⟨b, j⟩)).trans
      (Metric.mem_closedBall.mp hx_ball)
  have hb_card : ∀ b : Fin (blockCount d n), (Hb b).encard ≤ (n + 1 : ℕ∞) := by
    intro b
    have hlen_ge : 1 ≤ blockLen d n b := one_le_blockLen hn b
    have hlen_le : blockLen d n b ≤ n := blockLen_le b
    have hden_pos : (0 : ℝ) < 2 * (blockLen d n b : ℝ) := by positivity
    have hden_le : 2 * (blockLen d n b : ℝ) ≤ 2 * (n : ℝ) := by
      have : (blockLen d n b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_le
      linarith
    have hr_b : r ≤ 1 / (2 * (blockLen d n b : ℝ)) :=
      hr.trans (one_div_le_one_div_of_le hden_pos hden_le)
    have hle := secludedTile_ball_encard_le hlen_ge (realSliceEquiv hn p b) hr₀ hr_b
    have hcast : (blockLen d n b + 1 : ℕ∞) ≤ (n + 1 : ℕ∞) := by
      exact_mod_cast Nat.succ_le_succ hlen_le
    exact hle.trans hcast
  calc
    H.encard = (sliceEquiv hn '' H).encard := ((sliceEquiv hn).injective.encard_image H).symm
    _ ≤ (Set.pi Set.univ Hb).encard := Set.encard_le_encard hsub
    _ = ∏ b : Fin (blockCount d n), (Hb b).encard := Set.encard_pi_eq_prod_encard
    _ ≤ ∏ _b : Fin (blockCount d n), (n + 1 : ℕ∞) :=
        Finset.prod_le_prod fun b _ ↦ hb_card b
    _ = ((n + 1 : ℕ) ^ ((d + n - 1) / n) : ℕ∞) := by
        rw [Finset.prod_const, Finset.card_fin, blockCount_def]
        norm_cast

end SecludedBlockTiling

section UnitCubeBridge

private def boolCorner {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i ↦ if v i then 1 else 0

private lemma boolCorner_mem_unitCube {d : ℕ} (v : Fin d → Bool) :
    boolCorner v ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun i ↦ by cases h : v i <;> simp [boolCorner, h],
    fun i ↦ by cases h : v i <;> simp [boolCorner, h]⟩

private lemma inter_unitCube_nonempty_iff_exists_boolCorner {d : ℕ} (t : Fin d → ℝ) :
    (Set.Icc (0 : Fin d → ℝ) 1 ∩ (t +ᵥ halfOpenCube d)).Nonempty ↔
      ∃ v : Fin d → Bool, boolCorner v ∈ t +ᵥ halfOpenCube d := by
  constructor
  · rintro ⟨x, hx_cube, hx_tile⟩
    refine ⟨fun i ↦ decide (0 < t i), mem_vadd_halfOpenCube_iff.mpr fun i ↦ ?_⟩
    have hx_le : x i ≤ 1 := (Set.mem_Icc.mp hx_cube).2 i
    have hx_ge : 0 ≤ x i := (Set.mem_Icc.mp hx_cube).1 i
    have ht := mem_vadd_halfOpenCube_iff.mp hx_tile i
    by_cases hpos : 0 < t i
    · simp only [boolCorner, decide_eq_true_eq, hpos, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · simp only [boolCorner, decide_eq_true_eq, hpos, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨v, hv⟩
    exact ⟨boolCorner v, boolCorner_mem_unitCube v, hv⟩

private lemma cornerIndex_injective_aux {d : ℕ} {C : Type*} (shift : C → Fin d → ℝ)
    (hpart : ∀ x : Fin d → ℝ, ∃! k : C, x ∈ shift k +ᵥ halfOpenCube d) :
    let idx : (Fin d → ℝ) → C := fun x ↦ Classical.choose (hpart x).exists
    Function.Injective (fun v : Fin d → Bool ↦ idx (boolCorner v)) := by
  intro idx v₁ v₂ hEq
  dsimp only at hEq
  have h1 : boolCorner v₁ ∈ shift (idx (boolCorner v₁)) +ᵥ halfOpenCube d :=
    Classical.choose_spec (hpart (boolCorner v₁)).exists
  have h2 : boolCorner v₂ ∈ shift (idx (boolCorner v₁)) +ᵥ halfOpenCube d := by
    rw [hEq]
    exact Classical.choose_spec (hpart (boolCorner v₂)).exists
  ext i
  by_contra hne
  have hlt := vadd_halfOpenCube_abs_sub_lt_one h1 h2 i
  cases hv₁ : v₁ i <;> cases hv₂ : v₂ i
  · exact hne (hv₁.trans hv₂.symm)
  · simp [boolCorner, hv₁, hv₂] at hlt
  · simp [boolCorner, hv₁, hv₂] at hlt
  · exact hne (hv₁.trans hv₂.symm)

private lemma tileIndex_image_unitCube_eq_aux {d : ℕ} {C : Type*} (shift : C → Fin d → ℝ)
    (hpart : ∀ x : Fin d → ℝ, ∃! k : C, x ∈ shift k +ᵥ halfOpenCube d) :
    let idx : (Fin d → ℝ) → C := fun x ↦ Classical.choose (hpart x).exists
    idx '' Set.Icc (0 : Fin d → ℝ) 1 =
      {k : C | (Set.Icc (0 : Fin d → ℝ) 1 ∩ (shift k +ᵥ halfOpenCube d)).Nonempty} := by
  intro idx
  ext k
  constructor
  · rintro ⟨x, hx_cube, rfl⟩
    exact ⟨x, hx_cube, Classical.choose_spec (hpart x).exists⟩
  · rintro ⟨x, hx_cube, hx_tile⟩
    refine ⟨x, hx_cube, ?_⟩
    exact (hpart x).unique (Classical.choose_spec (hpart x).exists) hx_tile

private lemma tileIndex_image_unitCube_encard_aux {d : ℕ} {C : Type*} (shift : C → Fin d → ℝ)
    (hpart : ∀ x : Fin d → ℝ, ∃! k : C, x ∈ shift k +ᵥ halfOpenCube d) :
    {k : C | (Set.Icc (0 : Fin d → ℝ) 1 ∩ (shift k +ᵥ halfOpenCube d)).Nonempty}.encard =
      (2 ^ d : ℕ∞) := by
  let idx : (Fin d → ℝ) → C := fun x ↦ Classical.choose (hpart x).exists
  let cornerIdx : (Fin d → Bool) → C := fun v ↦ idx (boolCorner v)
  have hrange :
      Set.range cornerIdx =
        {k : C | (Set.Icc (0 : Fin d → ℝ) 1 ∩ (shift k +ᵥ halfOpenCube d)).Nonempty} := by
    ext k
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨boolCorner v, boolCorner_mem_unitCube v,
        Classical.choose_spec (hpart (boolCorner v)).exists⟩
    · intro hk
      obtain ⟨v, hv⟩ := (inter_unitCube_nonempty_iff_exists_boolCorner (shift k)).mp hk
      refine ⟨v, ?_⟩
      exact (hpart (boolCorner v)).unique (Classical.choose_spec (hpart (boolCorner v)).exists) hv
  rw [← hrange, ← Set.image_univ, (cornerIndex_injective_aux shift hpart).encard_image,
    ← Finset.coe_univ, Set.encard_coe_eq_coe_finsetCard, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  norm_cast

/-- The unique tile label `k : Fin d → ℤ` of `secludedTile` containing `x : Fin d → ℝ`. -/
noncomputable def secludedTileIndex {d : ℕ} (x : Fin d → ℝ) : Fin d → ℤ :=
  Classical.choose (existsUnique_mem_secludedTile x).exists

/-- Every `x : Fin d → ℝ` belongs to `secludedTile (secludedTileIndex x)`. -/
theorem mem_secludedTile_secludedTileIndex {d : ℕ} (x : Fin d → ℝ) :
    x ∈ secludedTile (secludedTileIndex x) :=
  Classical.choose_spec (existsUnique_mem_secludedTile x).exists

/-- `secludedTileIndex x = k` if and only if `x ∈ secludedTile k`. -/
theorem secludedTileIndex_eq_iff {d : ℕ} {x : Fin d → ℝ} {k : Fin d → ℤ} :
    secludedTileIndex x = k ↔ x ∈ secludedTile k := by
  constructor
  · rintro rfl
    exact mem_secludedTile_secludedTileIndex x
  · intro hx
    exact (existsUnique_mem_secludedTile x).unique (mem_secludedTile_secludedTileIndex x) hx

/-- `secludedTileIndex` recovers `k` at the anchor point `secludedShift k`. -/
@[simp]
theorem secludedTileIndex_secludedShift {d : ℕ} (k : Fin d → ℤ) :
    secludedTileIndex (secludedShift k) = k :=
  secludedTileIndex_eq_iff.mpr (secludedShift_mem_secludedTile k)

/-- **Opposite-face metric separation (`4_discussion.tex:22-27`)**: any two points in the same
tile `secludedTile k` satisfy `|x i - y i| < 1` in every coordinate. -/
theorem secludedTile_no_opposite_dist {d : ℕ} {k : Fin d → ℤ} {x y : Fin d → ℝ}
    (hx : x ∈ secludedTile k) (hy : y ∈ secludedTile k) :
    ∀ i : Fin d, |x i - y i| < 1 :=
  vadd_halfOpenCube_abs_sub_lt_one hx hy

/-- Any two points in the same tile `secludedTile k` have `ℓ_∞` distance strictly less than
`1`. -/
theorem secludedTile_dist_lt_one {d : ℕ} {k : Fin d → ℤ} {x y : Fin d → ℝ}
    (hx : x ∈ secludedTile k) (hy : y ∈ secludedTile k) :
    dist x y < 1 :=
  vadd_halfOpenCube_dist_lt_one hx hy

/-- No two points in the same tile `secludedTile k` can take values `0` and `1` in the same
coordinate. -/
theorem secludedTile_not_opposite_faces {d : ℕ} {k : Fin d → ℤ} {x y : Fin d → ℝ}
    (hx : x ∈ secludedTile k) (hy : y ∈ secludedTile k) :
    ¬ ∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0) :=
  vadd_halfOpenCube_not_opposite_faces hx hy

/-- Points taking opposite extremal values `0` and `1` in some coordinate receive distinct
`secludedTileIndex` labels. -/
theorem secludedTileIndex_ne_of_opposite_faces {d : ℕ} {x y : Fin d → ℝ}
    (h : ∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0)) :
    secludedTileIndex x ≠ secludedTileIndex y := by
  intro hEq
  have hx := mem_secludedTile_secludedTileIndex x
  have hy := secludedTileIndex_eq_iff.mp hEq.symm
  exact secludedTile_not_opposite_faces hx hy h

/-- The image of `[0, 1]^d` under `secludedTileIndex` is the set of tiles intersecting
`[0, 1]^d`. -/
theorem secludedTileIndex_image_unitCube_eq (d : ℕ) :
    secludedTileIndex '' Set.Icc (0 : Fin d → ℝ) 1 =
      {k : Fin d → ℤ | (Set.Icc (0 : Fin d → ℝ) 1 ∩ secludedTile k).Nonempty} :=
  tileIndex_image_unitCube_eq_aux secludedShift existsUnique_mem_secludedTile

/-- **Footnote 6 (`4_discussion.tex:23-24`)**: exactly `2 ^ d` tiles of `secludedTile`
intersect `[0, 1]^d`. -/
theorem secludedTileIndex_image_unitCube_encard (d : ℕ) :
    {k : Fin d → ℤ | (Set.Icc (0 : Fin d → ℝ) 1 ∩ secludedTile k).Nonempty}.encard =
      (2 ^ d : ℕ∞) :=
  tileIndex_image_unitCube_encard_aux secludedShift existsUnique_mem_secludedTile

/-- The set of `secludedTileIndex` labels occurring on `[0, 1]^d` is finite. -/
theorem secludedTileIndex_image_unitCube_finite (d : ℕ) :
    (secludedTileIndex '' Set.Icc (0 : Fin d → ℝ) 1).Finite := by
  refine Set.finite_of_encard_eq_coe (k := 2 ^ d) ?_
  rw [secludedTileIndex_image_unitCube_eq, secludedTileIndex_image_unitCube_encard]
  norm_cast

/-- **Footnote 7 (`4_discussion.tex:25-27`)**: each color class of `secludedTileIndex` on
`[0, 1]^d` is a coordinatewise product box. -/
theorem secludedTileIndex_inter_unitCube_eq_pi {d : ℕ} (k : Fin d → ℤ) :
    {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | secludedTileIndex x = k} =
      Set.pi Set.univ
        fun i ↦ Set.Icc (0 : ℝ) 1 ∩ Set.Ico (secludedShift k i) (secludedShift k i + 1) := by
  ext x
  simp only [Set.mem_ofPred_eq, secludedTileIndex_eq_iff, mem_secludedTile_iff, Set.mem_pi,
    Set.mem_univ, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Pi.le_def, Pi.zero_apply,
    Pi.one_apply, true_implies]
  exact ⟨fun ⟨⟨h0, h1⟩, ht⟩ i ↦ ⟨⟨h0 i, h1 i⟩, ht i⟩,
    fun h ↦ ⟨⟨fun i ↦ (h i).1.1, fun i ↦ (h i).1.2⟩, fun i ↦ (h i).2⟩⟩

/-- Combined unit-cube coloring properties of `secludedTileIndex` (`4_discussion.tex:22-27`,
Footnotes 6 & 7): opposite-face separation, exact `2 ^ d` color count, and product-box color
classes. -/
theorem secludedTile_cube_inter_cards (d : ℕ) :
    (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0)) →
        secludedTileIndex x ≠ secludedTileIndex y) ∧
    (secludedTileIndex '' Set.Icc (0 : Fin d → ℝ) 1).encard = (2 ^ d : ℕ∞) ∧
    (∀ k : Fin d → ℤ,
      {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | secludedTileIndex x = k} =
        Set.pi Set.univ
          fun i ↦ Set.Icc (0 : ℝ) 1 ∩ Set.Ico (secludedShift k i) (secludedShift k i + 1)) := by
  refine ⟨fun x _ y _ h ↦ secludedTileIndex_ne_of_opposite_faces h, ?_,
    secludedTileIndex_inter_unitCube_eq_pi⟩
  rw [secludedTileIndex_image_unitCube_eq, secludedTileIndex_image_unitCube_encard]

/-- The unique tile label `k : Fin d → ℤ` of `secludedBlockTile hn` containing
`x : Fin d → ℝ`. -/
noncomputable def secludedBlockTileIndex {d n : ℕ} (hn : 1 ≤ n) (x : Fin d → ℝ) : Fin d → ℤ :=
  Classical.choose (existsUnique_mem_secludedBlockTile hn x).exists

/-- Every `x : Fin d → ℝ` belongs to `secludedBlockTile hn (secludedBlockTileIndex hn x)`. -/
theorem mem_secludedBlockTile_secludedBlockTileIndex {d n : ℕ} (hn : 1 ≤ n) (x : Fin d → ℝ) :
    x ∈ secludedBlockTile hn (secludedBlockTileIndex hn x) :=
  Classical.choose_spec (existsUnique_mem_secludedBlockTile hn x).exists

/-- `secludedBlockTileIndex hn x = k` if and only if `x ∈ secludedBlockTile hn k`. -/
theorem secludedBlockTileIndex_eq_iff {d n : ℕ} (hn : 1 ≤ n) {x : Fin d → ℝ}
    {k : Fin d → ℤ} :
    secludedBlockTileIndex hn x = k ↔ x ∈ secludedBlockTile hn k := by
  constructor
  · rintro rfl
    exact mem_secludedBlockTile_secludedBlockTileIndex hn x
  · intro hx
    exact (existsUnique_mem_secludedBlockTile hn x).unique
      (mem_secludedBlockTile_secludedBlockTileIndex hn x) hx

/-- `secludedBlockTileIndex hn` recovers `k` at the anchor point `secludedBlockShift hn k`. -/
@[simp]
theorem secludedBlockTileIndex_secludedBlockShift {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) :
    secludedBlockTileIndex hn (secludedBlockShift hn k) = k :=
  (secludedBlockTileIndex_eq_iff hn).mpr (secludedBlockShift_mem_secludedBlockTile hn k)

/-- Any two points in the same blockwise tile `secludedBlockTile hn k` satisfy `|x i - y i| < 1`
in every coordinate. -/
theorem secludedBlockTile_no_opposite_dist {d n : ℕ} (hn : 1 ≤ n) {k : Fin d → ℤ}
    {x y : Fin d → ℝ} (hx : x ∈ secludedBlockTile hn k) (hy : y ∈ secludedBlockTile hn k) :
    ∀ i : Fin d, |x i - y i| < 1 :=
  vadd_halfOpenCube_abs_sub_lt_one hx hy

/-- Any two points in the same blockwise tile `secludedBlockTile hn k` have `ℓ_∞` distance
strictly less than `1`. -/
theorem secludedBlockTile_dist_lt_one {d n : ℕ} (hn : 1 ≤ n) {k : Fin d → ℤ}
    {x y : Fin d → ℝ} (hx : x ∈ secludedBlockTile hn k) (hy : y ∈ secludedBlockTile hn k) :
    dist x y < 1 :=
  vadd_halfOpenCube_dist_lt_one hx hy

/-- No two points in the same blockwise tile `secludedBlockTile hn k` can take values `0` and
`1` in the same coordinate. -/
theorem secludedBlockTile_not_opposite_faces {d n : ℕ} (hn : 1 ≤ n) {k : Fin d → ℤ}
    {x y : Fin d → ℝ} (hx : x ∈ secludedBlockTile hn k) (hy : y ∈ secludedBlockTile hn k) :
    ¬ ∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0) :=
  vadd_halfOpenCube_not_opposite_faces hx hy

/-- Points taking opposite extremal values `0` and `1` in some coordinate receive distinct
`secludedBlockTileIndex hn` labels. -/
theorem secludedBlockTileIndex_ne_of_opposite_faces {d n : ℕ} (hn : 1 ≤ n) {x y : Fin d → ℝ}
    (h : ∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0)) :
    secludedBlockTileIndex hn x ≠ secludedBlockTileIndex hn y := by
  intro hEq
  have hx := mem_secludedBlockTile_secludedBlockTileIndex hn x
  have hy := (secludedBlockTileIndex_eq_iff hn).mp hEq.symm
  exact secludedBlockTile_not_opposite_faces hn hx hy h

/-- The image of `[0, 1]^d` under `secludedBlockTileIndex hn` is the set of blockwise tiles
intersecting `[0, 1]^d`. -/
theorem secludedBlockTileIndex_image_unitCube_eq (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    secludedBlockTileIndex hn '' Set.Icc (0 : Fin d → ℝ) 1 =
      {k : Fin d → ℤ | (Set.Icc (0 : Fin d → ℝ) 1 ∩ secludedBlockTile hn k).Nonempty} :=
  tileIndex_image_unitCube_eq_aux (secludedBlockShift hn) (existsUnique_mem_secludedBlockTile hn)

/-- Exactly `2 ^ d` tiles of `secludedBlockTile hn` intersect `[0, 1]^d`. -/
theorem secludedBlockTileIndex_image_unitCube_encard (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {k : Fin d → ℤ | (Set.Icc (0 : Fin d → ℝ) 1 ∩ secludedBlockTile hn k).Nonempty}.encard =
      (2 ^ d : ℕ∞) :=
  tileIndex_image_unitCube_encard_aux (secludedBlockShift hn)
    (existsUnique_mem_secludedBlockTile hn)

/-- The set of `secludedBlockTileIndex hn` labels occurring on `[0, 1]^d` is finite. -/
theorem secludedBlockTileIndex_image_unitCube_finite (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (secludedBlockTileIndex hn '' Set.Icc (0 : Fin d → ℝ) 1).Finite := by
  refine Set.finite_of_encard_eq_coe (k := 2 ^ d) ?_
  rw [secludedBlockTileIndex_image_unitCube_eq, secludedBlockTileIndex_image_unitCube_encard]
  norm_cast

/-- Each color class of `secludedBlockTileIndex hn` on `[0, 1]^d` is a coordinatewise product
box. -/
theorem secludedBlockTileIndex_inter_unitCube_eq_pi {d n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℤ) :
    {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | secludedBlockTileIndex hn x = k} =
      Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) 1 ∩
        Set.Ico (secludedBlockShift hn k i) (secludedBlockShift hn k i + 1) := by
  ext x
  simp only [Set.mem_ofPred_eq, secludedBlockTileIndex_eq_iff, mem_secludedBlockTile_iff,
    Set.mem_pi, Set.mem_univ, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Pi.le_def,
    Pi.zero_apply, Pi.one_apply, true_implies]
  exact ⟨fun ⟨⟨h0, h1⟩, ht⟩ i ↦ ⟨⟨h0 i, h1 i⟩, ht i⟩,
    fun h ↦ ⟨⟨fun i ↦ (h i).1.1, fun i ↦ (h i).1.2⟩, fun i ↦ (h i).2⟩⟩

/-- Combined unit-cube coloring properties of `secludedBlockTileIndex hn`
(`4_discussion.tex:29-31`, Footnotes 6 & 7): opposite-face separation, exact `2 ^ d` color
count, and product-box color classes. -/
theorem secludedBlockTile_cube_inter_cards (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0)) →
        secludedBlockTileIndex hn x ≠ secludedBlockTileIndex hn y) ∧
    (secludedBlockTileIndex hn '' Set.Icc (0 : Fin d → ℝ) 1).encard = (2 ^ d : ℕ∞) ∧
    (∀ k : Fin d → ℤ,
      {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | secludedBlockTileIndex hn x = k} =
        Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) 1 ∩
          Set.Ico (secludedBlockShift hn k i) (secludedBlockShift hn k i + 1)) := by
  refine ⟨fun x _ y _ h ↦ secludedBlockTileIndex_ne_of_opposite_faces hn h, ?_,
    secludedBlockTileIndex_inter_unitCube_eq_pi hn⟩
  rw [secludedBlockTileIndex_image_unitCube_eq, secludedBlockTileIndex_image_unitCube_encard]

end UnitCubeBridge

end Papers.arxiv_2306_12593
