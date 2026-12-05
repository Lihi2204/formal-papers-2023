module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Grand Motzkin paths and
   $\{0,1,2\}$-trees -- a simple bijection", arXiv:2308.07884, https://arxiv.org/abs/2308.07884.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07884.TreesPaths

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Grand Motzkin Paths, Canonical 3-Part Decomposition, and Super-Rooted `{0,1,2}`-Trees

This module formalizes Section 2 (Figure 3) of Helmut Prodinger, *"Grand Motzkin paths and
$\{0,1,2\}$-trees -- a simple bijection"* (`arXiv:2308.07884v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.07884».GrandMotzkinPath`, `Papers.«arxiv-2308.07884».minHeight`,
  `Papers.«arxiv-2308.07884».minDepth`, `Papers.«arxiv-2308.07884».firstMinTime`,
  `Papers.«arxiv-2308.07884».lastMinTime`,
  `Papers.«arxiv-2308.07884».grandMotzkinMinDepthZeroEquiv`,
  `Papers.«arxiv-2308.07884».splitFirstMinEquiv`,
  `Papers.«arxiv-2308.07884».grandMotzkinThreePartEquiv`,
  `Papers.«arxiv-2308.07884».OddMotzkinTuple`,
  `Papers.«arxiv-2308.07884».grandMotzkinAtDepthEquiv`: Grand Motzkin paths, minimal-level
  3-part decomposition, and depth-`k` equivalence with `(2k + 1)`-tuples of ordinary Motzkin
  paths.
- `Papers.«arxiv-2308.07884».IsSuperRootedUnaryBinaryTree`,
  `Papers.«arxiv-2308.07884».SuperRootedUnaryBinaryTree`,
  `Papers.«arxiv-2308.07884».OddUnaryBinaryTreeList`,
  `Papers.«arxiv-2308.07884».superRootEquivOddTreeList`,
  `Papers.«arxiv-2308.07884».grandMotzkinEquivOddTreeList`,
  `Papers.«arxiv-2308.07884».grandMotzkinEquivSuperTree`,
  `Papers.«arxiv-2308.07884».card_grandMotzkinPath_minDepth`,
  `Papers.«arxiv-2308.07884».card_grandMotzkinPath`,
  `Papers.«arxiv-2308.07884».card_grandMotzkinPath_eq_card_superTree`:
  super-rooted `{0,1,2}`-trees, lifted bijection with Grand Motzkin paths, and exact
  depth-stratified enumeration.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.07884v1`):

- Section 2, lines 232--272 & Figure 3 (lines 236--256, $\sum_{k \ge 0} z^{2k} M^{2k+1}$,
  $z \sum_{k \ge 0} Q^{2k+1}$): `GrandMotzkinPath`, `minDepth`, `firstMinTime`, `lastMinTime`,
  `grandMotzkinMinDepthZeroEquiv`, `grandMotzkinThreePartEquiv`, `grandMotzkinAtDepthEquiv`,
  `IsSuperRootedUnaryBinaryTree`, `SuperRootedUnaryBinaryTree`, `OddUnaryBinaryTreeList`,
  `grandMotzkinEquivOddTreeList`, `grandMotzkinEquivSuperTree`, `card_grandMotzkinPath`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2308_07884

/-! ### 4. Grand Motzkin Paths, Canonical 3-Part Decomposition, and Lifted Bijection -/

/-- A Grand Motzkin path of length `n`: starts at `(0, 0)` and ends at `(n, 0)`. -/
abbrev GrandMotzkinPath (n : ℕ) : Type := {w : StepWalk n // walkHeight w (Fin.last n) = 0}

/-- Minimum height visited by a Grand Motzkin path `w`, always nonpositive. -/
def minHeight {n : ℕ} (w : GrandMotzkinPath n) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (walkHeight w.1)

/-- Every Grand Motzkin path satisfies `minHeight w ≤ 0` because `walkHeight w.1 0 = 0`. -/
theorem minHeight_nonpos {n : ℕ} (w : GrandMotzkinPath n) : minHeight w ≤ 0 := by
  have h := Finset.inf'_le (walkHeight w.1) (Finset.mem_univ (0 : Fin (n + 1)))
  rwa [walkHeight_zero] at h

/-- Minimal-level depth `k ≥ 0` of `w`, so `-k` is the minimum height visited along `w`. -/
def minDepth {n : ℕ} (w : GrandMotzkinPath n) : ℕ := (-minHeight w).toNat

/-- Definitional characterization of `minDepth`. -/
theorem minDepth_def {n : ℕ} (w : GrandMotzkinPath n) : minDepth w = (-minHeight w).toNat := by rfl

@[simp, grind =] theorem coe_minDepth_eq_neg_minHeight {n : ℕ} (w : GrandMotzkinPath n) :
    (minDepth w : ℤ) = -minHeight w :=
  Int.toNat_of_nonneg (by have := minHeight_nonpos w; omega)

/-- Every vertex height of `w` is at least `-(minDepth w : ℤ)`. -/
theorem neg_minDepth_le_walkHeight {n : ℕ} (w : GrandMotzkinPath n) (t : Fin (n + 1)) :
    -(minDepth w : ℤ) ≤ walkHeight w.1 t := by
  have h : minHeight w ≤ walkHeight w.1 t := Finset.inf'_le (walkHeight w.1) (Finset.mem_univ t)
  have := coe_minDepth_eq_neg_minHeight w; omega

/-- Some time `t` along `w` attains height `-(minDepth w : ℤ)`. -/
theorem exists_walkHeight_eq_neg_minDepth {n : ℕ} (w : GrandMotzkinPath n) :
    ∃ t : Fin (n + 1), walkHeight w.1 t = -(minDepth w : ℤ) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (walkHeight w.1)
  have := coe_minDepth_eq_neg_minHeight w
  exact ⟨t, by change minHeight w = walkHeight w.1 t at ht; omega⟩

/-- Characterization of `minDepth w = k` by lower bound `-k` and attainment of `-k`. -/
theorem minDepth_eq_iff {n : ℕ} (w : GrandMotzkinPath n) (k : ℕ) :
    minDepth w = k ↔
      (∀ t : Fin (n + 1), -(k : ℤ) ≤ walkHeight w.1 t) ∧
      ∃ t : Fin (n + 1), walkHeight w.1 t = -(k : ℤ) := by
  refine ⟨?_, fun ⟨hge, t, ht⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨neg_minDepth_le_walkHeight w, exists_walkHeight_eq_neg_minDepth w⟩
  · have := neg_minDepth_le_walkHeight w t
    obtain ⟨s, hs⟩ := exists_walkHeight_eq_neg_minDepth w; have := hge s; omega

/-- `minDepth w = 0` iff the Grand Motzkin path stays weakly above the `x`-axis. -/
@[simp, grind =] theorem minDepth_eq_zero_iff {n : ℕ} (w : GrandMotzkinPath n) :
    minDepth w = 0 ↔ ∀ t : Fin (n + 1), 0 ≤ walkHeight w.1 t := by
  rw [minDepth_eq_iff, Nat.cast_zero, neg_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, 0, walkHeight_zero w.1⟩⟩

/-- Grand Motzkin paths of length `n` with `minDepth w = 0` correspond to ordinary Motzkin paths. -/
def grandMotzkinMinDepthZeroEquiv (n : ℕ) :
    {w : GrandMotzkinPath n // minDepth w = 0} ≃ OrdinaryMotzkinPath n where
  toFun := fun ⟨w, hw⟩ ↦ ⟨w.1, ⟨(minDepth_eq_zero_iff w).mp hw, w.2⟩⟩
  invFun p := ⟨⟨p.1, p.2.2⟩, (minDepth_eq_zero_iff ⟨p.1, p.2.2⟩).mpr p.2.1⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Times `t` at which `w` attains its minimum height `-minDepth w`. -/
def minTimes {n : ℕ} (w : GrandMotzkinPath n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun t ↦ walkHeight w.1 t = -(minDepth w : ℤ))

/-- `minTimes w` is always nonempty. -/
theorem minTimes_nonempty {n : ℕ} (w : GrandMotzkinPath n) : (minTimes w).Nonempty := by
  obtain ⟨t, ht⟩ := exists_walkHeight_eq_neg_minDepth w
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩

/-- First time `t` at which a Grand Motzkin path `w` reaches its minimum height `-minDepth w`. -/
def firstMinTime {n : ℕ} (w : GrandMotzkinPath n) : Fin (n + 1) :=
  (minTimes w).min' (minTimes_nonempty w)

/-- Last time `t` at which a Grand Motzkin path `w` visits its minimum height `-minDepth w`. -/
def lastMinTime {n : ℕ} (w : GrandMotzkinPath n) : Fin (n + 1) :=
  (minTimes w).max' (minTimes_nonempty w)

@[simp] theorem walkHeight_firstMinTime {n : ℕ} (w : GrandMotzkinPath n) :
    walkHeight w.1 (firstMinTime w) = -(minDepth w : ℤ) :=
  (Finset.mem_filter.mp (Finset.min'_mem (minTimes w) (minTimes_nonempty w))).2

@[simp] theorem walkHeight_lastMinTime {n : ℕ} (w : GrandMotzkinPath n) :
    walkHeight w.1 (lastMinTime w) = -(minDepth w : ℤ) :=
  (Finset.mem_filter.mp (Finset.max'_mem (minTimes w) (minTimes_nonempty w))).2

/-- `firstMinTime w` is at most `lastMinTime w`. -/
theorem firstMinTime_le_lastMinTime {n : ℕ} (w : GrandMotzkinPath n) :
    firstMinTime w ≤ lastMinTime w :=
  Finset.min'_le (minTimes w) (lastMinTime w) (Finset.max'_mem _ _)

/-- Strictly before `firstMinTime w`, the walk is strictly above `-minDepth w`. -/
theorem lt_walkHeight_of_lt_firstMinTime {n : ℕ} (w : GrandMotzkinPath n) {t : Fin (n + 1)}
    (ht : t < firstMinTime w) : -(minDepth w : ℤ) < walkHeight w.1 t := by
  have := neg_minDepth_le_walkHeight w t
  have : walkHeight w.1 t ≠ -(minDepth w : ℤ) := fun heq ↦
    not_le_of_gt ht (Finset.min'_le (minTimes w) t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩))
  omega

/-- Strictly after `lastMinTime w`, the walk is strictly above `-minDepth w`. -/
theorem lt_walkHeight_of_lastMinTime_lt {n : ℕ} (w : GrandMotzkinPath n) {t : Fin (n + 1)}
    (ht : lastMinTime w < t) : -(minDepth w : ℤ) < walkHeight w.1 t := by
  have := neg_minDepth_le_walkHeight w t
  have : walkHeight w.1 t ≠ -(minDepth w : ℤ) := fun heq ↦
    not_le_of_gt ht (Finset.le_max' (minTimes w) t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩))
  omega

/-- Constructs a `GrandMotzkinPath n` from a list of `n` Motzkin steps with zero net displacement.
-/
def mkGrandOfList {n : ℕ} (l : List Combinatorics.MotzkinStep) (hlen : l.length = n)
    (hsum : listDeltaSum l = 0) : GrandMotzkinPath n :=
  ⟨walkOfList l hlen, by rw [walkHeight_last_eq_listDeltaSum, ofFn_walkOfList, hsum]⟩

@[simp] theorem ofFn_mkGrandOfList {n : ℕ} (l : List Combinatorics.MotzkinStep)
    (hlen : l.length = n) (hsum : listDeltaSum l = 0) :
    List.ofFn (mkGrandOfList l hlen hsum).1 = l := ofFn_walkOfList l hlen

theorem firstMin_list_decomp {n k : ℕ} (w : GrandMotzkinPath n)
    (hdepth : minDepth w = k + 1) :
    let a := (firstMinTime w).1; let L := List.ofFn w.1
    1 ≤ a ∧ a ≤ n ∧
      L = (L.take (a - 1) ++ [Combinatorics.MotzkinStep.down]) ++ L.drop a ∧
      listDeltaSum (revSteps (L.take (a - 1))) = k ∧
      listDeltaSum (L.drop a) = k + 1 ∧
      (∀ u, 0 ≤ listHeight (revSteps (L.take (a - 1))) u) ∧
      (∀ v, 0 ≤ listHeight (L.drop a) v) := by
  set a := (firstMinTime w).1; set L := List.ofFn w.1
  have hlen : L.length = n := List.length_ofFn
  have ha1 : 1 ≤ a := by
    by_contra h
    have ha_zero : a = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ h hpos
    have ha0 : firstMinTime w = 0 :=
      Fin.ext (show (firstMinTime w).1 = (0 : Fin (n + 1)).1 from ha_zero)
    have hwf := walkHeight_firstMinTime w
    rw [ha0, walkHeight_zero, hdepth] at hwf; push_cast at hwf; omega
  have han : a ≤ n := by have := (firstMinTime w).2; omega
  have hha : listHeight L a = -(k + 1 : ℤ) := by
    have h := walkHeight_firstMinTime w; rw [walkHeight_eq_listHeight, hdepth] at h
    push_cast at h; exact h
  have hlt_a : ∀ u < a, -(k : ℤ) ≤ listHeight L u := fun u hu ↦ by
    have h := lt_walkHeight_of_lt_firstMinTime w (t := ⟨u, by omega⟩) (Fin.lt_def.mpr hu)
    rw [walkHeight_eq_listHeight, hdepth] at h; push_cast at h
    change -(k + 1 : ℤ) < listHeight L u at h; omega
  have hlen_da : (L.drop (a - 1)).length = n - (a - 1) := by simp [hlen]
  rcases hda : L.drop (a - 1) with _ | ⟨sa, l₂⟩
  · simp only [hda, List.length_nil] at hlen_da; omega
  have hl₂_eq : L.drop a = l₂ := by
    rw [show a = (a - 1) + 1 by omega, ← List.drop_drop, hda]; rfl
  have hsplit : L = L.take (a - 1) ++ (sa :: l₂) := by rw [← hda, List.take_append_drop]
  have hlen_l₁ : (L.take (a - 1)).length = a - 1 := by simp [hlen]; omega
  have hsa_sum : sa = .down ∧ listDeltaSum (L.take (a - 1)) = -(k : ℤ) := by
    have hm₀ : -(k : ℤ) ≤ listDeltaSum (L.take (a - 1)) := by
      have h0 := hlt_a (a - 1) (by omega)
      rwa [listHeight_def] at h0
    have h1 := listHeight_append_right (L.take (a - 1)) (sa :: l₂) 1
    rw [hlen_l₁, show (a - 1) + 1 = a by omega, ← hsplit, hha] at h1
    simp only [listHeight_cons_succ, listHeight_zero, add_zero] at h1
    have := neg_one_le_stepDelta sa
    exact ⟨stepDelta_eq_neg_one_iff.mp (by omega), by omega⟩
  have hsplit' : L = (L.take (a - 1) ++ [Combinatorics.MotzkinStep.down]) ++ l₂ := by
    rw [List.append_assoc, List.singleton_append, ← hsa_sum.1, ← hsplit]
  have hsum_l₂ : listDeltaSum l₂ = k + 1 := by
    have htot : listDeltaSum L = 0 := by rw [← walkHeight_last_eq_listDeltaSum, w.2]
    rw [hsplit'] at htot; simp [hsa_sum.2] at htot; omega
  refine ⟨ha1, han, by rw [hl₂_eq]; exact hsplit', by simp [hsa_sum.2],
    by rw [hl₂_eq]; exact hsum_l₂, fun u ↦ ?_, fun v ↦ ?_⟩
  · by_cases hu : u ≤ a - 1
    · rw [listHeight_revSteps _ (by omega), hlen_l₁, hsa_sum.2]
      have h := hlt_a (a - 1 - u) (by omega)
      have hsub : listHeight (L.take (a - 1)) (a - 1 - u) = listHeight L (a - 1 - u) := by
        rw [listHeight_def, List.take_take, Nat.min_eq_left (by omega), ← listHeight_def]
      rw [hsub]; omega
    · rw [listHeight_of_length_le (by simp [hlen_l₁]; omega), listDeltaSum_revSteps, hsa_sum.2]
      omega
  · rw [hl₂_eq]
    by_cases hv : v ≤ n - a
    · have hge := neg_minDepth_le_walkHeight w ⟨a + v, by omega⟩
      rw [walkHeight_eq_listHeight, hdepth] at hge; push_cast at hge
      change -(k + 1 : ℤ) ≤ listHeight L (a + v) at hge
      have h1 := listHeight_append_right (L.take (a - 1) ++ [Combinatorics.MotzkinStep.down]) l₂ v
      have hlen_pref : (L.take (a - 1) ++ [Combinatorics.MotzkinStep.down]).length = a := by
        simp [hlen_l₁]; omega
      rw [hlen_pref, ← hsplit'] at h1; rw [h1] at hge; simp [hsa_sum.2] at hge; omega
    · rw [listHeight_of_length_le
          (by have := congrArg List.length hda; simp [hlen] at this; omega), hsum_l₂]; omega

/-- Assembles a `GrandMotzkinPath n` of minimal depth `k + 1` from a reversed
`MotzkinPathToLevel i k`, a separating down-step, and a `MotzkinPathToLevel (n - 1 - i) (k + 1)`. -/
def firstMinAssemble (n k : ℕ) :
    (Σ i : Fin n, MotzkinPathToLevel i.1 k × MotzkinPathToLevel (n - 1 - i.1) (k + 1)) →
    {w : GrandMotzkinPath n // minDepth w = k + 1}
  | ⟨i, p₀, q⟩ =>
    let l₁ := revSteps (List.ofFn p₀.1); let l₂ := List.ofFn q.1
    let L : List Combinatorics.MotzkinStep := (l₁ ++ [.down]) ++ l₂
    have hlen : L.length = n := by simp [L, l₁, l₂]; omega
    have hsum : listDeltaSum L = 0 := by
      simp [L, l₁, l₂, listDeltaSum_motzkinPathToLevel p₀, listDeltaSum_motzkinPathToLevel q]
    let w := mkGrandOfList L hlen hsum
    ⟨w, (minDepth_eq_iff w (k + 1)).mpr ⟨fun t ↦ by
        rw [walkHeight_eq_listHeight, ofFn_mkGrandOfList]; push_cast
        by_cases ht : t.1 ≤ i.1
        · rw [listHeight_append_left _ _ (by simp [l₁]; omega),
            listHeight_append_left _ _ (by simp [l₁]; omega)]
          dsimp [l₁]
          rw [listHeight_revSteps _ (by simp; omega), listDeltaSum_motzkinPathToLevel p₀]
          have := listHeight_motzkinPathToLevel p₀ ((List.ofFn p₀.1).length - t.1); omega
        · obtain ⟨v, hv⟩ : ∃ v, t.1 = (l₁ ++ [Combinatorics.MotzkinStep.down]).length + v :=
            ⟨t.1 - (i.1 + 1), by simp [l₁]; omega⟩
          rw [hv, listHeight_append_right]
          have := listHeight_motzkinPathToLevel q v
          simp [l₁, l₂, listDeltaSum_motzkinPathToLevel p₀]; omega,
      ⟨⟨i.1 + 1, by omega⟩, by
        rw [walkHeight_eq_listHeight, ofFn_mkGrandOfList]; push_cast
        have happ := listHeight_append_right (l₁ ++ [Combinatorics.MotzkinStep.down]) l₂ 0
        have hlen₁d : (l₁ ++ [Combinatorics.MotzkinStep.down]).length = i.1 + 1 := by simp [l₁]
        rw [hlen₁d, add_zero] at happ; rw [happ]
        simp [l₁, listDeltaSum_motzkinPathToLevel p₀]; omega⟩⟩⟩

/-- Decomposition of a Grand Motzkin path of minimal depth `k + 1` at `firstMinTime w` into a
reversed `MotzkinPathToLevel i k` and a shifted suffix `MotzkinPathToLevel (n - 1 - i) (k + 1)`. -/
def splitFirstMinEquiv (n k : ℕ) :
    {w : GrandMotzkinPath n // minDepth w = k + 1} ≃
      Σ i : Fin n, MotzkinPathToLevel i.1 k × MotzkinPathToLevel (n - 1 - i.1) (k + 1) where
  toFun := fun ⟨w, hdepth⟩ ↦
    have hd := firstMin_list_decomp w hdepth
    have ha1 := hd.1; have han := hd.2.1
    ⟨⟨(firstMinTime w).1 - 1, by omega⟩,
      mkMotzkinPathToLevelOfList (revSteps ((List.ofFn w.1).take ((firstMinTime w).1 - 1)))
        (by simp) hd.2.2.2.2.2.1 hd.2.2.2.1,
      mkMotzkinPathToLevelOfList ((List.ofFn w.1).drop (firstMinTime w).1)
        (by simp; omega) hd.2.2.2.2.2.2 hd.2.2.2.2.1⟩
  invFun := firstMinAssemble n k
  left_inv := fun ⟨w, hdepth⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext; apply List.ofFn_injective
    dsimp only [firstMinAssemble]
    rw [ofFn_mkGrandOfList, ofFn_mkMotzkinPathToLevelOfList, ofFn_mkMotzkinPathToLevelOfList,
      revSteps_revSteps]
    exact (firstMin_list_decomp w hdepth).2.2.1.symm
  right_inv := fun ⟨i, p₀, q⟩ ↦ by
    let x := firstMinAssemble n k ⟨i, p₀, q⟩; let w := x.1
    have hdepth : minDepth w = k + 1 := x.2
    let l₁ := revSteps (List.ofFn p₀.1); let l₂ := List.ofFn q.1
    have hwL : List.ofFn w.1 = (l₁ ++ [Combinatorics.MotzkinStep.down]) ++ l₂ := by
      dsimp only [w, x, firstMinAssemble]; rw [ofFn_mkGrandOfList]
    have hlen₁d : (l₁ ++ [Combinatorics.MotzkinStep.down]).length = i.1 + 1 := by simp [l₁]
    have hfa : (firstMinTime w).1 = i.1 + 1 := by
      have hlt : ∀ u < i.1 + 1, -(k : ℤ) ≤ listHeight (List.ofFn w.1) u := fun u hu ↦ by
        rw [hwL, listHeight_append_left _ _ (by omega),
          listHeight_append_left _ _ (by simp [l₁]; omega)]
        dsimp [l₁]; rw [listHeight_revSteps _ (by simp; omega), listDeltaSum_motzkinPathToLevel p₀]
        have := listHeight_motzkinPathToLevel p₀ ((List.ofFn p₀.1).length - u); omega
      have heq_a : walkHeight w.1 ⟨i.1 + 1, by omega⟩ = -(minDepth w : ℤ) := by
        rw [walkHeight_eq_listHeight, hdepth, hwL]; push_cast
        have happ := listHeight_append_right (l₁ ++ [Combinatorics.MotzkinStep.down]) l₂ 0
        rw [hlen₁d, add_zero] at happ; rw [happ]
        simp [l₁, listDeltaSum_motzkinPathToLevel p₀]; omega
      have hle : (firstMinTime w).1 ≤ i.1 + 1 := Fin.le_iff_val_le_val.mp <|
        Finset.min'_le (minTimes w) ⟨i.1 + 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_a⟩)
      by_contra hne
      have h1 := hlt (firstMinTime w).1 (by omega)
      have h2 := walkHeight_firstMinTime w
      rw [walkHeight_eq_listHeight, hdepth] at h2; push_cast at h2; omega
    have hd := firstMin_list_decomp w hdepth
    change (⟨⟨(firstMinTime w).1 - 1, _⟩,
        mkMotzkinPathToLevelOfList (revSteps ((List.ofFn w.1).take ((firstMinTime w).1 - 1)))
          (by simp) hd.2.2.2.2.2.1 hd.2.2.2.1,
        mkMotzkinPathToLevelOfList ((List.ofFn w.1).drop (firstMinTime w).1)
          (by simp; omega) hd.2.2.2.2.2.2 hd.2.2.2.2.1⟩ :
        Σ j : Fin n, MotzkinPathToLevel j.1 k × MotzkinPathToLevel (n - 1 - j.1) (k + 1)) =
      ⟨i, p₀, q⟩
    refine sigmaFinPathPair_ext (by simp [hfa]) ?_ ?_
    · rw [ofFn_mkMotzkinPathToLevelOfList, hwL, hfa, Nat.add_sub_cancel,
        List.take_append_of_le_length (by omega), List.take_append_of_le_length (by simp [l₁])]
      dsimp only [l₁]
      rw [List.take_of_length_le (by simp), revSteps_revSteps]
    · rw [ofFn_mkMotzkinPathToLevelOfList, hwL, hfa, ← hlen₁d, List.drop_left]

/-- Ordered pair `(a, b) : ℕ × ℕ` satisfying `a + b + 1 = m`. -/
abbrev PairSplit (m : ℕ) : Type := {ab : ℕ × ℕ // ab.1 + ab.2 + 1 = m}

/-- Reindexes a dependent sum over `PairSplit m` as a dependent sum over `Fin m`. -/
def pairSplitSigmaEquiv (m : ℕ) (F : ℕ → ℕ → Type*) :
    (Σ s : PairSplit m, F s.1.1 s.1.2) ≃ (Σ i : Fin m, F i.1 (m - 1 - i.1)) where
  toFun := fun ⟨⟨⟨a, b⟩, h⟩, x⟩ ↦
    ⟨⟨a, by dsimp at h; omega⟩, Eq.mp (congrArg (F a) (by dsimp at h ⊢; omega)) x⟩
  invFun := fun ⟨i, x⟩ ↦ ⟨⟨(i.1, m - 1 - i.1), by dsimp; omega⟩, x⟩
  left_inv := fun ⟨⟨⟨a, b⟩, h⟩, x⟩ ↦ by
    dsimp at h; have hb : m - 1 - a = b := by omega
    subst hb; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Reindexes a dependent sum over `LengthSplit 3 2 n` as nested sums over `PairSplit`. -/
def threeSplitToPairSplitEquiv (n : ℕ) (F : ℕ → ℕ → ℕ → Type*) :
    (Σ s : LengthSplit 3 2 n, F (s.val 0) (s.val 1) (s.val 2)) ≃
      (Σ u : PairSplit n, Σ v : PairSplit u.1.2, F u.1.1 v.1.1 v.1.2) where
  toFun := fun ⟨s, x⟩ ↦
    have hs : s.val 0 + s.val 1 + s.val 2 + 2 = n := by
      have h := s.sum_add_eq; rwa [Fin.sum_univ_three] at h
    ⟨⟨(s.val 0, s.val 1 + s.val 2 + 1), by dsimp; omega⟩, ⟨⟨(s.val 1, s.val 2), rfl⟩, x⟩⟩
  invFun := fun ⟨⟨⟨a, bc⟩, hu⟩, ⟨⟨⟨b, c⟩, hv⟩, x⟩⟩ ↦
    ⟨⟨![a, b, c], by dsimp at hu hv; rw [Fin.sum_univ_three]; dsimp; omega⟩, x⟩
  left_inv := fun ⟨s, x⟩ ↦ by
    have hs : LengthSplit.mk ![s.val 0, s.val 1, s.val 2]
        (by have h := s.sum_add_eq; rw [Fin.sum_univ_three] at h ⊢; exact h) = s := by
      apply LengthSplit.ext
      funext i
      fin_cases i <;> rfl
    have hhelper : ∀ (s' : LengthSplit 3 2 n) (heq : s' = s)
        (x' : F (s'.val 0) (s'.val 1) (s'.val 2)), HEq x' x →
        (⟨s', x'⟩ : Σ t : LengthSplit 3 2 n, F (t.val 0) (t.val 1) (t.val 2)) = ⟨s, x⟩ := by
      rintro s' rfl x' hx; exact congrArg (Sigma.mk s') (eq_of_heq hx)
    exact hhelper _ hs x HEq.rfl
  right_inv := fun ⟨⟨⟨a, bc⟩, hu⟩, ⟨⟨⟨b, c⟩, hv⟩, x⟩⟩ ↦ by
    have hbc : b + c + 1 = bc := hv
    subst hbc; rfl

/-- Canonical 3-part decomposition of Grand Motzkin paths of minimal depth `k + 1` into a reversed
`MotzkinPathToLevel m₀ k`, a middle `OrdinaryMotzkinPath m₁`, and a right `MotzkinPathToLevel m₂ k`
with `m₀ + m₁ + m₂ + 2 = n`. -/
def grandMotzkinThreePartEquiv (n k : ℕ) :
    {w : GrandMotzkinPath n // minDepth w = k + 1} ≃
      Σ s : LengthSplit 3 2 n,
        MotzkinPathToLevel (s.val 0) k × OrdinaryMotzkinPath (s.val 1) ×
          MotzkinPathToLevel (s.val 2) k :=
  let F₃ (a b c : ℕ) : Type :=
    MotzkinPathToLevel a k × OrdinaryMotzkinPath b × MotzkinPathToLevel c k
  (splitFirstMinEquiv n k).trans <|
    (Equiv.sigmaCongrRight fun (i : Fin n) ↦
      (Equiv.prodCongrRight fun _ ↦ splitLastZeroEquiv (n - 1 - i.1) k).trans <|
        ({ toFun := fun ⟨p, j, q, r⟩ ↦ ⟨j, p, q, r⟩
           invFun := fun ⟨j, p, q, r⟩ ↦ ⟨p, j, q, r⟩
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
          (MotzkinPathToLevel i.1 k × Σ j : Fin (n - 1 - i.1),
            OrdinaryMotzkinPath j.1 × MotzkinPathToLevel (n - 1 - i.1 - 1 - j.1) k) ≃
            Σ j : Fin (n - 1 - i.1), F₃ i.1 j.1 (n - 1 - i.1 - 1 - j.1)).trans
          (pairSplitSigmaEquiv (n - 1 - i.1) (fun b c ↦ F₃ i.1 b c)).symm).trans <|
      (pairSplitSigmaEquiv n (fun a bc ↦ Σ v : PairSplit bc, F₃ a v.1.1 v.1.2)).symm.trans
        (threeSplitToPairSplitEquiv n F₃).symm

/-- Tuple of `2k + 1` ordinary Motzkin paths whose lengths plus `2k` sum to `n`. -/
abbrev OddMotzkinTuple (n k : ℕ) : Type := MotzkinChain n (2 * k)

/-- Reassociates nested `PairSplit` sums of ordinary Motzkin paths and `MotzkinChain`s. -/
def pairSplitReassoc (q r m : ℕ) :
    (Σ s : PairSplit m, (Σ t : PairSplit s.1.1, OrdinaryMotzkinPath t.1.1 × MotzkinChain t.1.2 r) ×
      MotzkinChain s.1.2 q) ≃
      (Σ u : PairSplit m, OrdinaryMotzkinPath u.1.1 ×
        Σ v : PairSplit u.1.2, MotzkinChain v.1.1 r × MotzkinChain v.1.2 q) where
  toFun := fun ⟨⟨⟨ab, c⟩, hs⟩, ⟨⟨⟨a, b⟩, ht⟩, p₀, c₁⟩, c₂⟩ ↦
    ⟨⟨(a, b + c + 1), by dsimp at hs ht ⊢; omega⟩, p₀, ⟨⟨(b, c), rfl⟩, c₁, c₂⟩⟩
  invFun := fun ⟨⟨⟨a, bc⟩, hu⟩, p₀, ⟨⟨⟨b, c⟩, hv⟩, c₁, c₂⟩⟩ ↦
    ⟨⟨(a + b + 1, c), by dsimp at hu hv ⊢; omega⟩, ⟨⟨(a, b), rfl⟩, p₀, c₁⟩, c₂⟩
  left_inv := fun ⟨⟨⟨ab, c⟩, _⟩, ⟨⟨⟨a, b⟩, ht⟩, _, _⟩, _⟩ ↦ by
    have hab : a + b + 1 = ab := ht; subst hab; rfl
  right_inv := fun ⟨⟨⟨a, bc⟩, _⟩, _, ⟨⟨⟨b, c⟩, hv⟩, _, _⟩⟩ ↦ by
    have hbc : b + c + 1 = bc := hv; subst hbc; rfl

/-- Concatenates `MotzkinChain a r` and `MotzkinChain b q` across `a + b + 1 = m` into
`MotzkinChain m (q + 1 + r)`. -/
def chainAppendPair (q : ℕ) :
    ∀ (r m : ℕ),
      (Σ s : PairSplit m, MotzkinChain s.1.1 r × MotzkinChain s.1.2 q) ≃
        MotzkinChain m (q + 1 + r)
  | 0, m =>
    (pairSplitSigmaEquiv m (fun a b ↦ MotzkinChain a 0 × MotzkinChain b q)).trans <|
      (Equiv.sigmaCongrRight fun (i : Fin m) ↦
        Equiv.prodCongrLeft fun _ ↦ (motzkinChainZeroEquiv i.1).symm).trans
        (motzkinChainSuccEquiv m q)
  | r + 1, m =>
    (Equiv.sigmaCongrRight fun (s : PairSplit m) ↦
      Equiv.prodCongrLeft fun _ ↦
        (motzkinChainSuccEquiv s.1.1 r).symm.trans
          (pairSplitSigmaEquiv s.1.1
            (fun a b ↦ OrdinaryMotzkinPath a × MotzkinChain b r)).symm).trans <|
      (pairSplitReassoc q r m).trans <|
        (Equiv.sigmaCongrRight fun (u : PairSplit m) ↦
          Equiv.prodCongrRight fun _ ↦ chainAppendPair q r u.1.2).trans <|
          (pairSplitSigmaEquiv m
            (fun a b ↦ OrdinaryMotzkinPath a × MotzkinChain b (q + 1 + r))).trans
            (motzkinChainSuccEquiv m (q + 1 + r))

/-- Casts `MotzkinChain n a` along an equality `a = b`. -/
def motzkinChainCastEquiv {n a b : ℕ} (h : a = b) :
    MotzkinChain n a ≃ MotzkinChain n b := by subst h; exact Equiv.refl _

/-- Decomposition of Grand Motzkin paths of length `n` at exact minimal depth `k` into
`OddMotzkinTuple n k`, matching $z^{2k} M(z)^{2k+1}$. -/
def grandMotzkinAtDepthEquiv (n : ℕ) :
    ∀ k : ℕ, {w : GrandMotzkinPath n // minDepth w = k} ≃ OddMotzkinTuple n k
  | 0 => (grandMotzkinMinDepthZeroEquiv n).trans (motzkinChainZeroEquiv n)
  | k + 1 =>
    (splitFirstMinEquiv n k).trans <|
      (Equiv.sigmaCongrRight fun (i : Fin n) ↦
        Equiv.prodCongr (motzkinPathToLevelDecompEquiv i.1 k)
          (motzkinPathToLevelDecompEquiv (n - 1 - i.1) (k + 1))).trans <|
        (pairSplitSigmaEquiv n (fun a b ↦ MotzkinChain a k × MotzkinChain b (k + 1))).symm.trans <|
          (chainAppendPair (k + 1) k n).trans
            (motzkinChainCastEquiv (a := (k + 1) + 1 + k) (b := 2 * (k + 1)) (by omega))

/-- Every Grand Motzkin path of length `n` has `2 * minDepth w ≤ n`. -/
theorem two_mul_minDepth_le {n : ℕ} (w : GrandMotzkinPath n) : 2 * minDepth w ≤ n := by
  have := (grandMotzkinAtDepthEquiv n (minDepth w) ⟨w, rfl⟩).1.sum_add_eq; omega

/-- If `n < 2 * k`, no Grand Motzkin path of length `n` has `minDepth w = k`. -/
theorem isEmpty_grandMotzkinPath_minDepth_of_lt {n k : ℕ} (h : n < 2 * k) :
    IsEmpty {w : GrandMotzkinPath n // minDepth w = k} :=
  ⟨fun ⟨w, _⟩ ↦ by have := two_mul_minDepth_le w; omega⟩

/-- Predicate for a super-rooted `{0,1,2}`-tree: the root has odd outdegree `2k + 1` and every
child subtree is a `{0,1,2}`-tree. -/
def IsSuperRootedUnaryBinaryTree {α : Type*} : OrderedTree α → Prop
  | .node _ cs => Odd cs.length ∧ ∀ c ∈ cs, IsUnaryBinaryTree c

@[simp]
theorem isSuperRootedUnaryBinaryTree_node_iff {α : Type*} (u : α) (cs : List (OrderedTree α)) :
    IsSuperRootedUnaryBinaryTree (.node u cs) ↔ Odd cs.length ∧ ∀ c ∈ cs, IsUnaryBinaryTree c :=
  Iff.rfl

instance instDecidableIsSuperRootedUnaryBinaryTree {α : Type*} :
    ∀ t : OrderedTree α, Decidable (IsSuperRootedUnaryBinaryTree t)
  | .node _ cs => inferInstanceAs (Decidable (Odd cs.length ∧ ∀ c ∈ cs, IsUnaryBinaryTree c))

/-- Finite type of `Unit`-labelled super-rooted `{0,1,2}`-trees with `m` vertices. -/
abbrev SuperRootedUnaryBinaryTree (m : ℕ) : Type :=
  {t : OrderedTree Unit // IsSuperRootedUnaryBinaryTree t ∧ t.nodeCount = m}

instance instFintypeSuperRootedUnaryBinaryTree (m : ℕ) :
    Fintype (SuperRootedUnaryBinaryTree m) where
  elems := ((orderedTreesOfNodes m).filter IsSuperRootedUnaryBinaryTree).subtype
    (fun t : OrderedTree Unit ↦ IsSuperRootedUnaryBinaryTree t ∧ t.nodeCount = m)
  complete := fun ⟨_, h1, h2⟩ ↦ by simp [Finset.mem_subtype, h1, h2]

/-- Odd-length sequence of `Unit`-labelled `{0,1,2}`-trees with total vertex count `m`. -/
abbrev OddUnaryBinaryTreeList (m : ℕ) : Type :=
  {ts : List (OrderedTree Unit) //
    (Odd ts.length ∧ ∀ c ∈ ts, IsUnaryBinaryTree c) ∧ (ts.map OrderedTree.nodeCount).sum = m}

/-- Attaching a super-root identifies `OddUnaryBinaryTreeList m` with
`SuperRootedUnaryBinaryTree (m + 1)`. -/
def superRootEquivOddTreeList (m : ℕ) :
    SuperRootedUnaryBinaryTree (m + 1) ≃ OddUnaryBinaryTreeList m where
  toFun := fun ⟨⟨⟨⟩, cs⟩, hsr, hcnt⟩ ↦
    ⟨cs, hsr, by simp only [OrderedTree.nodeCount_node] at hcnt; omega⟩
  invFun := fun ⟨cs, hsr, hsum⟩ ↦ ⟨.node () cs, hsr, by simp [hsum]; omega⟩
  left_inv := fun ⟨⟨⟨⟩, _⟩, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

instance instFintypeOddUnaryBinaryTreeList (m : ℕ) : Fintype (OddUnaryBinaryTreeList m) :=
  Fintype.ofEquiv _ (superRootEquivOddTreeList m)

/-- Componentwise Deutsch–Shapiro equivalence between `OddMotzkinTuple n k` and lists of `2k + 1`
`Unit`-labelled `{0,1,2}`-trees with total vertex count `n + 1`. -/
def oddMotzkinTupleEquivFixedTreeList (n k : ℕ) :
    OddMotzkinTuple n k ≃
      {ts : List (OrderedTree Unit) //
        (ts.length = 2 * k + 1 ∧ ∀ c ∈ ts, IsUnaryBinaryTree c) ∧
          (ts.map OrderedTree.nodeCount).sum = n + 1} :=
  (Equiv.sigmaCongrRight fun (s : LengthSplit (2 * k + 1) (2 * k) n) ↦
    Equiv.piCongrRight fun (i : Fin (2 * k + 1)) ↦ (deutschShapiroEquiv (s.val i)).symm).trans
    { toFun := fun ⟨s, sub⟩ ↦
        ⟨List.ofFn (fun i ↦ (sub i).1), ⟨⟨List.length_ofFn, fun c hc ↦ by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; exact (sub i).2.1⟩, by
          have hmap : (List.ofFn (fun i ↦ (sub i).1)).map OrderedTree.nodeCount =
              List.ofFn (fun i ↦ s.val i + 1) :=
            List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun j hj _ ↦ by
              have hj' : j < 2 * k + 1 := by simpa only [List.length_map, List.length_ofFn] using hj
              simp only [List.getElem_map, List.getElem_ofFn, (sub ⟨j, hj'⟩).2.2]
          rw [hmap, sum_ofFn_eq_univ_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          have := s.sum_add_eq; omega⟩⟩
      invFun := fun ⟨ts, ⟨hlen, hub⟩, hsum⟩ ↦
        let f : Fin (2 * k + 1) → ℕ := fun i ↦ (ts[i.1]'(by omega)).nodeCount - 1
        have hf_sum : (∑ i, f i) + 2 * k = n := by
          have hmap : List.ofFn (fun i : Fin (2 * k + 1) ↦ f i + 1) =
              ts.map OrderedTree.nodeCount :=
            List.ext_getElem (by simp only [List.length_ofFn, List.length_map, hlen])
              fun j hj _ ↦ by
                have hj' : j < ts.length := by rw [List.length_ofFn] at hj; omega
                have := (ts[j]'hj').one_le_nodeCount
                simp only [List.getElem_ofFn, List.getElem_map, f]; omega
          have hs := congrArg List.sum hmap
          rw [sum_ofFn_eq_univ_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one] at hs; omega
        ⟨⟨f, hf_sum⟩, fun i ↦ ⟨ts[i.1]'(by omega), hub _ (List.getElem_mem _), by
          have := (ts[i.1]'(by omega)).one_le_nodeCount; dsimp [f]; omega⟩⟩
      left_inv := fun ⟨s, sub⟩ ↦ by
        have hhelper : ∀ (s' : LengthSplit (2 * k + 1) (2 * k) n) (hs : ∀ i, s'.val i = s.val i)
            (sub' : ∀ i : Fin (2 * k + 1), UnaryBinaryTree (s'.val i + 1))
            (hsub : ∀ i, (sub' i).1 = (sub i).1),
            (⟨s', sub'⟩ : Σ l : LengthSplit (2 * k + 1) (2 * k) n,
              ∀ i : Fin (2 * k + 1), UnaryBinaryTree (l.val i + 1)) = ⟨s, sub⟩ := by
          intro s' hs sub' hsub; obtain rfl : s' = s := LengthSplit.ext (funext hs)
          exact congrArg (Sigma.mk s') (funext fun i ↦ Subtype.ext (hsub i))
        refine hhelper _ (fun i ↦ ?_) _ (fun i ↦ by dsimp only; rw [List.getElem_ofFn])
        dsimp only; rw [List.getElem_ofFn, (sub i).2.2, Nat.add_sub_cancel]
      right_inv := fun ⟨ts, ⟨hlen, _⟩, _⟩ ↦
        Subtype.ext <| List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun _ _ _ ↦ by
          dsimp only; rw [List.getElem_ofFn] }

/-- Partitions `GrandMotzkinPath n` by minimal depth `k ∈ {0, …, n / 2}`. -/
def grandMotzkinPartitionEquiv (n : ℕ) :
    GrandMotzkinPath n ≃ Σ k : Fin (n / 2 + 1), {w : GrandMotzkinPath n // minDepth w = k.1} where
  toFun w := ⟨⟨minDepth w, by have := two_mul_minDepth_le w; omega⟩, ⟨w, rfl⟩⟩
  invFun := fun ⟨_, w, _⟩ ↦ w
  left_inv _ := rfl
  right_inv := fun ⟨k, w, hw⟩ ↦ by
    have hk : (⟨minDepth w, by have := two_mul_minDepth_le w; omega⟩ : Fin (n / 2 + 1)) = k :=
      Fin.ext hw
    have hhelper : ∀ (k' : Fin (n / 2 + 1)) (hk' : k' = k)
        (u : {v : GrandMotzkinPath n // minDepth v = k'.1}), u.1 = w →
        (⟨k', u⟩ : Σ j : Fin (n / 2 + 1), {v : GrandMotzkinPath n // minDepth v = j.1}) =
          ⟨k, w, hw⟩ := by
      rintro k' rfl u hu; exact congrArg (Sigma.mk k') (Subtype.ext hu)
    exact hhelper _ hk _ rfl

/-- **Main lifted bijection (odd-forest form)**: Grand Motzkin paths of length `n` are in canonical
bijection with odd-length sequences of `{0,1,2}`-trees having `n + 1` total vertices. -/
def grandMotzkinEquivOddTreeList (n : ℕ) :
    GrandMotzkinPath n ≃ OddUnaryBinaryTreeList (n + 1) :=
  (grandMotzkinPartitionEquiv n).trans <|
    (Equiv.sigmaCongrRight fun (k : Fin (n / 2 + 1)) ↦
      (grandMotzkinAtDepthEquiv n k.1).trans
        (oddMotzkinTupleEquivFixedTreeList n k.1)).trans
      { toFun := fun ⟨k, ts, ⟨hlen, hub⟩, hsum⟩ ↦ ⟨ts, ⟨⟨⟨k.1, hlen⟩, hub⟩, hsum⟩⟩
        invFun := fun ⟨ts, ⟨hodd, hub⟩, hsum⟩ ↦
          have hlen_le : ts.length ≤ n + 1 := by have := list_length_le_sum_nodeCount ts; omega
          have hdiv : ts.length = 2 * (ts.length / 2) + 1 := by rcases hodd with ⟨c, hc⟩; omega
          ⟨⟨ts.length / 2, by omega⟩, ts, ⟨hdiv, hub⟩, hsum⟩
        left_inv := fun ⟨k, ts, ⟨hlen, hub⟩, hsum⟩ ↦ by
          have hk : (⟨ts.length / 2, by
              have := list_length_le_sum_nodeCount ts; omega⟩ : Fin (n / 2 + 1)) = k :=
            Fin.ext (by dsimp; omega)
          have hhelper : ∀ (k' : Fin (n / 2 + 1)) (hk' : k' = k)
              (u : {l : List (OrderedTree Unit) //
                (l.length = 2 * k'.1 + 1 ∧ ∀ c ∈ l, IsUnaryBinaryTree c) ∧
                  (l.map OrderedTree.nodeCount).sum = n + 1}),
              u.1 = ts →
              (⟨k', u⟩ : Σ j : Fin (n / 2 + 1), {l : List (OrderedTree Unit) //
                (l.length = 2 * j.1 + 1 ∧ ∀ c ∈ l, IsUnaryBinaryTree c) ∧
                  (l.map OrderedTree.nodeCount).sum = n + 1}) = ⟨k, ts, ⟨hlen, hub⟩, hsum⟩ := by
            rintro k' rfl u hu; exact congrArg (Sigma.mk k') (Subtype.ext hu)
          exact hhelper _ hk _ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- **Main lifted bijection (super-root form)**: Grand Motzkin paths of length `n` are in canonical
bijection with `Unit`-labelled super-rooted `{0,1,2}`-trees on `n + 2` vertices (`n + 1` edges). -/
def grandMotzkinEquivSuperTree (n : ℕ) :
    GrandMotzkinPath n ≃
      {t : OrderedTree Unit // IsSuperRootedUnaryBinaryTree t ∧ t.nodeCount = n + 2} :=
  (grandMotzkinEquivOddTreeList n).trans (superRootEquivOddTreeList (n + 1)).symm

/-- Number of Grand Motzkin paths of length `n` with exact minimal depth `k`. -/
theorem card_grandMotzkinPath_minDepth (n k : ℕ) :
    Fintype.card {w : GrandMotzkinPath n // minDepth w = k} =
      ∑ s : LengthSplit (2 * k + 1) (2 * k) n, ∏ i : Fin (2 * k + 1), Nat.motzkin (s.val i) := by
  rw [Fintype.card_congr (grandMotzkinAtDepthEquiv n k), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun i _ ↦ card_ordinaryMotzkinPath (s.val i)

/-- Total number of Grand Motzkin paths of length `n` stratified by minimal depth `k`. -/
theorem card_grandMotzkinPath (n : ℕ) :
    Fintype.card (GrandMotzkinPath n) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ∑ s : LengthSplit (2 * k + 1) (2 * k) n,
          ∏ i : Fin (2 * k + 1), Nat.motzkin (s.val i) := by
  rw [Fintype.card_congr (grandMotzkinPartitionEquiv n), Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ card_grandMotzkinPath_minDepth n k.1

/-- Equinumerosity of length-`n` Grand Motzkin paths and super-rooted `{0,1,2}`-trees on `n + 2`
vertices. -/
theorem card_grandMotzkinPath_eq_card_superTree (n : ℕ) :
    Fintype.card (GrandMotzkinPath n) = Fintype.card (SuperRootedUnaryBinaryTree (n + 2)) :=
  Fintype.card_congr (grandMotzkinEquivSuperTree n)

/-- There are `19` Grand Motzkin paths of length `4` (`9` at depth `0`, `9` at depth `1`, `1` at
depth `2`). -/
theorem card_grandMotzkinPath_four : Fintype.card (GrandMotzkinPath 4) = 19 := by
  rw [card_grandMotzkinPath]
  have hr : Finset.range (4 / 2 + 1) = {0, 1, 2} := rfl
  rw [hr, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  have h0 : (∑ s : LengthSplit 1 0 4, ∏ i : Fin 1, Nat.motzkin (s.val i)) = 9 := by
    have hord : Fintype.card (MotzkinPathToLevel 4 0) = 9 := card_ordinaryMotzkinPath_four
    rw [card_motzkinPathToLevel 4 0] at hord
    exact hord
  have h1 : (∑ s : LengthSplit 3 2 4, ∏ i : Fin 3, Nat.motzkin (s.val i)) = 9 := by
    let bij : LengthSplit 3 2 4 ≃
        {abc : Fin 3 × Fin 3 × Fin 3 // abc.1.1 + abc.2.1.1 + abc.2.2.1 = 2} :=
      { toFun := fun s ↦
          ⟨(⟨s.val 0, by have := s.sum_add_eq; rw [Fin.sum_univ_three] at this; omega⟩,
            ⟨s.val 1, by have := s.sum_add_eq; rw [Fin.sum_univ_three] at this; omega⟩,
            ⟨s.val 2, by have := s.sum_add_eq; rw [Fin.sum_univ_three] at this; omega⟩), by
            have := s.sum_add_eq; rw [Fin.sum_univ_three] at this; simp; omega⟩
        invFun := fun abc ↦ ⟨![abc.1.1.1, abc.1.2.1.1, abc.1.2.2.1], by
            have := abc.2; rw [Fin.sum_univ_three]; dsimp; omega⟩
        left_inv := fun s ↦ by
          apply LengthSplit.ext; ext i; fin_cases i <;> rfl
        right_inv := fun abc ↦ by
          apply Subtype.ext; ext <;> rfl }
    have heq : (∑ s : LengthSplit 3 2 4, ∏ i : Fin 3, Nat.motzkin (s.val i)) =
        ∑ abc : {abc : Fin 3 × Fin 3 × Fin 3 // abc.1.1 + abc.2.1.1 + abc.2.2.1 = 2},
          Nat.motzkin abc.1.1.1 * Nat.motzkin abc.1.2.1.1 * Nat.motzkin abc.1.2.2.1 := by
      refine Fintype.sum_equiv bij _ _ fun s ↦ ?_
      rw [Fin.prod_univ_three]
      rfl
    rw [heq]
    have hmot : ∀ m : Fin 3, Nat.motzkin m.1 = [1, 1, 2][m.1]! := by
      intro m
      fin_cases m <;> simp [Nat.motzkin_zero, Nat.motzkin_one, Nat.motzkin_two]
    simp_rw [hmot]
    decide
  have h2 : (∑ s : LengthSplit 5 4 4, ∏ i : Fin 5, Nat.motzkin (s.val i)) = 1 := by
    have huniq : Unique (LengthSplit 5 4 4) :=
      ⟨⟨⟨fun _ ↦ 0, by simp⟩⟩, fun s ↦ LengthSplit.ext (funext fun i ↦ by
        have hsum := s.sum_add_eq
        have hle : s.val i ≤ ∑ j : Fin 5, s.val j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hsum0 : ∑ j : Fin 5, s.val j = 0 := by omega
        rw [hsum0] at hle
        exact Nat.eq_zero_of_le_zero hle)⟩
    have hzero : ∀ i : Fin 5, (default : LengthSplit 5 4 4).val i = 0 := by
      intro i
      have hsum := (default : LengthSplit 5 4 4).sum_add_eq
      have hle : (default : LengthSplit 5 4 4).val i ≤
          ∑ j : Fin 5, (default : LengthSplit 5 4 4).val j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hsum0 : ∑ j : Fin 5, (default : LengthSplit 5 4 4).val j = 0 := by omega
      rw [hsum0] at hle
      exact Nat.eq_zero_of_le_zero hle
    rw [Fintype.sum_unique]
    simp [hzero, Nat.motzkin_zero]
  rw [h0, h1, h2]
  norm_num

/-- There are `19` super-rooted `{0,1,2}`-trees on `6` vertices. -/
theorem card_superRootedUnaryBinaryTree_six : Fintype.card (SuperRootedUnaryBinaryTree 6) = 19 := by
  rw [← card_grandMotzkinPath_eq_card_superTree 4, card_grandMotzkinPath_four]

end Papers.arxiv_2308_07884
