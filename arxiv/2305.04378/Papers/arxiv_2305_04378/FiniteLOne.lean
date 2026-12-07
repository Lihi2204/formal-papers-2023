module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.FiniteLCore

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.ProbBounds
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Finite L-Shaped Young Diagrams: `\label{lemma-L1}` and Upper Bounds of `\label{lemma-L4}`

This module provides general finite-L horizontal-strip spanning tools, the complete proof of Lemma
`\label{lemma-L1}` (`finiteLZeroSet r 1 1`, pure critical power $r / 2$), and the upper bounds of
Lemma `\label{lemma-L4}` (`finiteLZeroSet r s 1`, pure critical power $r / 2$ when $s \le r / 2$
and upper power $s + 1 - (2 s + 1) / (r + 1)$ when $s > r / 2$), all under standard Lean axioms:

1. **General finite-L horizontal strips**: `IsFiniteLStrip`, deterministic box spanning in $3 n$
   steps (`isBoxSpannedAt_of_isFiniteLStrip`), single-strip probability lower bound
   (`isFiniteLStrip_prob_ge`), and high-probability spanning
   (`withHighProb_isBoxSpannedAt_finiteLZeroSet_of_strip`).
2. **Lemma `\label{lemma-L1}`**: `stochLe_crossOriginHitTime_finiteLZeroSet_one`,
   `stochGe_crossOriginHitTime_finiteLZeroSet_one`, and `isPureCriticalPower_finiteLZeroSet_one`
   establishing $\gamma_c = r / 2$ for $2 \le r \le \rho$.
3. **Lemma `\label{lemma-L4}` upper bounds**:
   `stochLe_crossOriginHitTime_finiteLZeroSet_left_le_half`,
   `isPureCriticalPower_finiteLZeroSet_left_le_half` for $1 \le s \le r / 2$, and
   `stochLe_crossOriginHitTime_finiteLZeroSet_left_gt_half`,
   `isUpperPower_finiteLZeroSet_left_gt_half` for $r / 2 < s < r$.

## Main declarations

- `Papers.arxiv_2305_04378.IsFiniteLStrip`,
  `Papers.arxiv_2305_04378.isBoxSpannedAt_of_isFiniteLStrip`,
  `Papers.arxiv_2305_04378.isFiniteLStrip_prob_ge`,
  `Papers.arxiv_2305_04378.withHighProb_isBoxSpannedAt_finiteLZeroSet_of_strip`.
- `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_finiteLZeroSet_one`,
  `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_finiteLZeroSet_one`,
  `Papers.arxiv_2305_04378.isPureCriticalPower_finiteLZeroSet_one`.
- `Papers.arxiv_2305_04378.isPureCriticalPower_finiteLZeroSet_left_le_half`,
  `Papers.arxiv_2305_04378.isUpperPower_finiteLZeroSet_left_gt_half`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-L-finite}`, `\label{lemma-L1}` (lines 2472–2504).
- `\label{lemma-L4}` (lines 2880–2900): upper bounds and $s \le r / 2$ pure critical power.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal Finset unitInterval

/-! ### 1. General finite-L horizontal-strip spanning -/

section FiniteLStripTools

/-- Horizontal strip of width $r$ starting at row $y_0$ in $B_n$: the first $s_2$ rows each
contain a contiguous interval of $r$ occupied sites, and the remaining $r - s_2$ rows each
contain a contiguous interval of $s_1$ occupied sites. -/
def IsFiniteLStrip (r s₁ s₂ n y₀ : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  (∀ k < s₂, HasContigIntervalIn (horizLineMap 0 (y₀ + k : ℤ)) r n ξ₀) ∧
  (∀ k, s₂ ≤ k → k < r → HasContigIntervalIn (horizLineMap 0 (y₀ + k : ℤ)) s₁ n ξ₀)

theorem isFiniteLStrip_def (r s₁ s₂ n y₀ : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    IsFiniteLStrip r s₁ s₂ n y₀ ξ₀ ↔
      (∀ k < s₂, HasContigIntervalIn (horizLineMap 0 (y₀ + k : ℤ)) r n ξ₀) ∧
      (∀ k, s₂ ≤ k → k < r → HasContigIntervalIn (horizLineMap 0 (y₀ + k : ℤ)) s₁ n ξ₀) := by
  exact Iff.rfl

theorem measurableSet_isFiniteLStrip (r s₁ s₂ n y₀ : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | IsFiniteLStrip r s₁ s₂ n y₀ ξ₀} := by
  have heq : {ξ₀ : Set (ℤ × ℤ) | IsFiniteLStrip r s₁ s₂ n y₀ ξ₀} =
      (⋂ k ∈ Finset.range s₂,
        {ξ₀ | HasContigIntervalIn (horizLineMap 0 (y₀ + k : ℤ)) r n ξ₀}) ∩
      (⋂ k ∈ Finset.Ico s₂ r,
        {ξ₀ | HasContigIntervalIn (horizLineMap 0 (y₀ + k : ℤ)) s₁ n ξ₀}) := by
    ext ξ₀; simp [isFiniteLStrip_def]
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_hasContigIntervalIn _ _ _).inter
    (Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_hasContigIntervalIn _ _ _)

private lemma horiz_block_expand_one {Z : Set (ℕ × ℕ)} {ρ n k : ℕ}
    (hZ : ∀ u v, k ≤ u → (u, v) ∉ Z) (hkρ : k ≤ ρ) {y : ℤ}
    (hy : 0 ≤ y ∧ y < (n : ℤ)) {A : Set (ℤ × ℤ)}
    {a b : ℕ} (hab : a + k ≤ b) (hbn : b ≤ n)
    (hblock : ∀ x : ℕ, a ≤ x → x < b → ((x : ℤ), y) ∈ A) :
    ∀ x : ℕ, a - 1 ≤ x → x < min n (b + 1) →
      ((x : ℤ), y) ∈ crossStep Z ρ A ∩ (latticeBox2D n : Set (ℤ × ℤ)) := by
  intro x hx1 hx2
  have hxB : ((x : ℤ), y) ∈ (latticeBox2D n : Set (ℤ × ℤ)) := by
    rw [Finset.mem_coe, mem_latticeBox2D]; omega
  refine ⟨?_, hxB⟩
  by_cases hin : a ≤ x ∧ x < b
  · exact subset_crossStep Z ρ A (hblock x hin.1 hin.2)
  · rw [mem_crossStep]; right; refine hZ _ _ ?_; rw [crossHorizCount_def]
    let start : ℕ := if x < a then a else b - k
    let F : Finset (ℤ × ℤ) := (Finset.range k).image fun j ↦ (((start + j : ℕ) : ℤ), y)
    have hFsub : (F : Set (ℤ × ℤ)) ⊆ (crossHorizNhd ρ ((x : ℤ), y) : Set (ℤ × ℤ)) ∩ A := by
      intro z hz
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine ⟨by rw [Finset.mem_coe, mem_crossHorizNhd, abs_le]; dsimp [start]; split_ifs <;> omega,
        hblock (start + j) (by dsimp [start]; split_ifs <;> omega)
          (by dsimp [start]; split_ifs <;> omega)⟩
    have hcard : #F = k := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by injection h with h1; omega),
        Finset.card_range]
    calc k = (F : Set (ℤ × ℤ)).ncard := by rw [Set.ncard_coe_finset, hcard]
      _ ≤ ((crossHorizNhd ρ ((x : ℤ), y) : Set (ℤ × ℤ)) ∩ A).ncard :=
          Set.ncard_le_ncard hFsub ((crossHorizNhd ρ _).finite_toSet.inter_of_left A)

private lemma horiz_block_fill_row {Z : Set (ℕ × ℕ)} {ρ n k : ℕ}
    (hZ : ∀ u v, k ≤ u → (u, v) ∉ Z) (hkρ : k ≤ ρ) {y : ℤ}
    (hy : 0 ≤ y ∧ y < (n : ℤ)) {ξ₀ : Set (ℤ × ℤ)} {i : ℕ} (hi : i + k ≤ n)
    (hinit : ∀ j < k, (((i + j : ℕ) : ℤ), y) ∈ ξ₀) :
    ∀ t : ℕ, ∀ x : ℕ, i - t ≤ x → x < min n (i + k + t) →
      ((x : ℤ), y) ∈ crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t := by
  intro t; induction t with
  | zero =>
    intro x hx1 hx2; rw [crossGrowthOn_zero]
    refine ⟨?_, by rw [Finset.mem_coe, mem_latticeBox2D]; omega⟩
    have := hinit (x - i) (by omega)
    have hxeq : ((i + (x - i) : ℕ) : ℤ) = (x : ℤ) := by omega
    rwa [hxeq] at this
  | succ t ih =>
    intro x hx1 hx2; rw [crossGrowthOn_succ]
    exact horiz_block_expand_one hZ hkρ hy (a := i - t) (b := min n (i + k + t))
      (by omega) (min_le_left _ _) ih x (by omega) (by omega)

private lemma horiz_row_fill_of_vert_support {r s₁ s₂ ρ n y₀ k : ℕ}
    (hs₁ρ : s₁ ≤ ρ) (hrρ : r ≤ ρ) (hy₀ : y₀ + r ≤ n) (hs₂k : s₂ ≤ k) (hkr : k < r)
    {ξ₀ : Set (ℤ × ℤ)} {t₀ : ℕ}
    (hsup : ∀ j < s₂, ∀ x : ℕ, x < n →
      ((x : ℤ), ((y₀ + j : ℕ) : ℤ)) ∈
        crossGrowthOn (finiteLZeroSet r s₁ s₂) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t₀)
    {i : ℕ} (hi : i + s₁ ≤ n)
    (hinit : ∀ j < s₁, (((i + j : ℕ) : ℤ), ((y₀ + k : ℕ) : ℤ)) ∈ ξ₀) :
    ∀ t : ℕ, ∀ x : ℕ, i - t ≤ x → x < min n (i + s₁ + t) →
      ((x : ℤ), ((y₀ + k : ℕ) : ℤ)) ∈
        crossGrowthOn (finiteLZeroSet r s₁ s₂) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (t₀ + t) := by
  intro t; induction t with
  | zero =>
    intro x hx1 hx2
    have hmem0 : ((x : ℤ), ((y₀ + k : ℕ) : ℤ)) ∈
        crossGrowthOn (finiteLZeroSet r s₁ s₂) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 0 := by
      rw [crossGrowthOn_zero]
      refine ⟨?_, by rw [Finset.mem_coe, mem_latticeBox2D]; omega⟩
      have := hinit (x - i) (by omega)
      have hxeq : ((i + (x - i) : ℕ) : ℤ) = (x : ℤ) := by omega
      rwa [hxeq] at this
    exact crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le t₀) hmem0
  | succ t ih =>
    intro x hx1 hx2; rw [Nat.add_succ, crossGrowthOn_succ]
    set A := crossGrowthOn (finiteLZeroSet r s₁ s₂) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (t₀ + t)
    refine ⟨?_, by rw [Finset.mem_coe, mem_latticeBox2D]; omega⟩
    by_cases hin : i - t ≤ x ∧ x < min n (i + s₁ + t)
    · exact subset_crossStep _ _ A (ih x hin.1 hin.2)
    · rw [mem_crossStep]; right; rw [mem_finiteLZeroSet]
      have hu : s₁ ≤ crossHorizCount ρ ((x : ℤ), ((y₀ + k : ℕ) : ℤ)) A := by
        rw [crossHorizCount_def]
        let start : ℕ := if x < i - t then i - t else min n (i + s₁ + t) - s₁
        let F : Finset (ℤ × ℤ) :=
          (Finset.range s₁).image fun j ↦ (((start + j : ℕ) : ℤ), ((y₀ + k : ℕ) : ℤ))
        have hFsub : (F : Set (ℤ × ℤ)) ⊆
            (crossHorizNhd ρ ((x : ℤ), ((y₀ + k : ℕ) : ℤ)) : Set (ℤ × ℤ)) ∩ A := by
          intro z hz
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          refine ⟨by rw [Finset.mem_coe, mem_crossHorizNhd, abs_le]; dsimp [start]
                     split_ifs <;> omega,
            ih (start + j) (by dsimp [start]; split_ifs <;> omega)
              (by dsimp [start]; split_ifs <;> omega)⟩
        have hcard : #F = s₁ := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by injection h with h1; omega),
            Finset.card_range]
        calc s₁ = (F : Set (ℤ × ℤ)).ncard := by rw [Set.ncard_coe_finset, hcard]
          _ ≤ ((crossHorizNhd ρ _ : Set (ℤ × ℤ)) ∩ A).ncard :=
              Set.ncard_le_ncard hFsub ((crossHorizNhd ρ _).finite_toSet.inter_of_left A)
      have hv : s₂ ≤ crossVertCount ρ ((x : ℤ), ((y₀ + k : ℕ) : ℤ)) A := by
        rw [crossVertCount_def]
        let F : Finset (ℤ × ℤ) :=
          (Finset.range s₂).image fun j ↦ ((x : ℤ), ((y₀ + j : ℕ) : ℤ))
        have hFsub : (F : Set (ℤ × ℤ)) ⊆
            (crossVertNhd ρ ((x : ℤ), ((y₀ + k : ℕ) : ℤ)) : Set (ℤ × ℤ)) ∩ A := by
          intro z hz
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          refine ⟨by rw [Finset.mem_coe, mem_crossVertNhd, abs_le]; dsimp; omega,
            crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right t₀ t) (hsup j hj x (by omega))⟩
        have hcard : #F = s₂ := by
          rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by injection h with _ h2; omega),
            Finset.card_range]
        calc s₂ = (F : Set (ℤ × ℤ)).ncard := by rw [Set.ncard_coe_finset, hcard]
          _ ≤ ((crossVertNhd ρ _ : Set (ℤ × ℤ)) ∩ A).ncard :=
              Set.ncard_le_ncard hFsub ((crossVertNhd ρ _).finite_toSet.inter_of_left A)
      omega

private lemma vert_strip_fill_box {Z : Set (ℕ × ℕ)} {ρ n r y₀ t₀ : ℕ}
    (hZ : ∀ u v, r ≤ v → (u, v) ∉ Z) (hrρ : r ≤ ρ) (hy₀ : y₀ + r ≤ n)
    {ξ₀ : Set (ℤ × ℤ)}
    (hstrip : ∀ x : ℕ, x < n → ∀ y : ℕ, y₀ ≤ y → y < y₀ + r →
      ((x : ℤ), (y : ℤ)) ∈ crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t₀) :
    ∀ t : ℕ, ∀ x : ℕ, x < n → ∀ y : ℕ, y₀ - t ≤ y → y < min n (y₀ + r + t) →
      ((x : ℤ), (y : ℤ)) ∈ crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (t₀ + t) := by
  intro t; induction t with
  | zero => intro x hx y hy1 hy2; exact hstrip x hx y (by omega) (by omega)
  | succ t ih =>
    intro x hx y hy1 hy2; rw [Nat.add_succ, crossGrowthOn_succ]
    set A := crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (t₀ + t)
    refine ⟨?_, by rw [Finset.mem_coe, mem_latticeBox2D]; omega⟩
    by_cases hin : y₀ - t ≤ y ∧ y < min n (y₀ + r + t)
    · exact subset_crossStep Z ρ A (ih x hx y hin.1 hin.2)
    · rw [mem_crossStep]; right; refine hZ _ _ ?_; rw [crossVertCount_def]
      let start : ℕ := if y < y₀ - t then y₀ - t else min n (y₀ + r + t) - r
      let F : Finset (ℤ × ℤ) := (Finset.range r).image fun j ↦ ((x : ℤ), ((start + j : ℕ) : ℤ))
      have hFsub : (F : Set (ℤ × ℤ)) ⊆
          (crossVertNhd ρ ((x : ℤ), (y : ℤ)) : Set (ℤ × ℤ)) ∩ A := by
        intro z hz
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        refine ⟨by rw [Finset.mem_coe, mem_crossVertNhd, abs_le]; dsimp [start]
                   split_ifs <;> omega,
          ih x hx (start + j) (by dsimp [start]; split_ifs <;> omega)
            (by dsimp [start]; split_ifs <;> omega)⟩
      have hcard : #F = r := by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by injection h with _ h2; omega),
          Finset.card_range]
      calc r = (F : Set (ℤ × ℤ)).ncard := by rw [Set.ncard_coe_finset, hcard]
        _ ≤ ((crossVertNhd ρ _ : Set (ℤ × ℤ)) ∩ A).ncard :=
            Set.ncard_le_ncard hFsub ((crossVertNhd ρ _).finite_toSet.inter_of_left A)

/-- Any horizontal finite-L strip inside $B_n$ spans $B_n$ under `finiteLZeroSet r s₁ s₂` in
$3 n$ steps whenever $s_1 \le r \le \rho$ and $s_2 \le r$. -/
theorem isBoxSpannedAt_of_isFiniteLStrip {r s₁ s₂ ρ n y₀ : ℕ}
    (hs₁r : s₁ ≤ r) (hs₂r : s₂ ≤ r) (hrρ : r ≤ ρ) (hy₀ : y₀ + r ≤ n) {ξ₀ : Set (ℤ × ℤ)}
    (hstrip : IsFiniteLStrip r s₁ s₂ n y₀ ξ₀) :
    IsBoxSpannedAt (finiteLZeroSet r s₁ s₂) ρ n (3 * n) ξ₀ := by
  rw [isBoxSpannedAt_def]
  refine Set.Subset.antisymm (crossGrowthOn_subset _ _ _ _ _) ?_
  have htop : ∀ j < s₂, ∀ x : ℕ, x < n →
      ((x : ℤ), ((y₀ + j : ℕ) : ℤ)) ∈
        crossGrowthOn (finiteLZeroSet r s₁ s₂) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ n := by
    intro j hj x hx
    obtain ⟨i, hi, hmem⟩ := (hasContigIntervalIn_def _ _ _ _).mp (hstrip.1 j hj)
    have hy : 0 ≤ ((y₀ + j : ℕ) : ℤ) ∧ ((y₀ + j : ℕ) : ℤ) < (n : ℤ) := by omega
    have hinit : ∀ l < r, (((i + l : ℕ) : ℤ), ((y₀ + j : ℕ) : ℤ)) ∈ ξ₀ := fun l hl ↦ by
      have h := hmem l hl
      rw [horizLineMap_def] at h
      convert h using 1
      ext <;> push_cast <;> ring
    exact horiz_block_fill_row (fun u v hu ↦ by simp [mem_finiteLZeroSet]; omega) hrρ hy hi hinit
      n x (by omega) (by omega)
  have hall_strip : ∀ x : ℕ, x < n → ∀ y : ℕ, y₀ ≤ y → y < y₀ + r →
      ((x : ℤ), (y : ℤ)) ∈
        crossGrowthOn (finiteLZeroSet r s₁ s₂) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (n + n) := by
    intro x hx y hy1 hy2
    let k : ℕ := y - y₀
    have hyk : (y : ℤ) = ((y₀ + k : ℕ) : ℤ) := by omega
    rw [hyk]
    by_cases hks₂ : k < s₂
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right n n) (htop k hks₂ x hx)
    · obtain ⟨i, hi, hmem⟩ :=
        (hasContigIntervalIn_def _ _ _ _).mp (hstrip.2 k (by omega) (by omega))
      have hinit : ∀ l < s₁, (((i + l : ℕ) : ℤ), ((y₀ + k : ℕ) : ℤ)) ∈ ξ₀ := fun l hl ↦ by
        have h := hmem l hl
        rw [horizLineMap_def] at h
        convert h using 1
        ext <;> push_cast <;> ring
      exact horiz_row_fill_of_vert_support (hs₁r.trans hrρ) hrρ hy₀ (by omega) (by omega)
        htop hi hinit n x (by omega) (by omega)
  intro z hz
  rw [Finset.mem_coe, mem_latticeBox2D] at hz
  have hzeq : z = ((z.1.toNat : ℤ), (z.2.toNat : ℤ)) := by
    ext <;> simp [Int.toNat_of_nonneg hz.1.1, Int.toNat_of_nonneg hz.2.1]
  rw [hzeq, show 3 * n = n + n + n by ring]
  exact vert_strip_fill_box (fun u v hv ↦ by simp [mem_finiteLZeroSet]; omega) hrρ hy₀ hall_strip
    n z.1.toNat (by omega) z.2.toNat (by omega) (by omega)

/-- Probability lower bound for a single horizontal finite-L strip of height $r$ inside $B_n$. -/
theorem isFiniteLStrip_prob_ge {r s₁ s₂ n y₀ : ℕ} (hs₁ : 1 ≤ s₁) (hs₁r : s₁ ≤ r) (hs₂r : s₂ ≤ r)
    (hrn : r ≤ n) (p : unitInterval) :
    ((min ((n : ℝ) * (p : ℝ) ^ r) 1) ^ s₂ * (min ((n : ℝ) * (p : ℝ) ^ s₁) 1) ^ (r - s₂)) /
        (4 * (r : ℝ)) ^ r ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsFiniteLStrip r s₁ s₂ n y₀ ξ₀} := by
  let rowSet : ℕ → Set (ℤ × ℤ) := fun k ↦ {z | z.2 = (y₀ + k : ℤ)}
  let E : ℕ → Set (Set (ℤ × ℤ)) := fun k ↦
    if k < s₂ then {ξ₀ | HasContigIntervalIn (horizLineMap 0 (y₀ + k : ℤ)) r n ξ₀}
    else {ξ₀ | HasContigIntervalIn (horizLineMap 0 (y₀ + k : ℤ)) s₁ n ξ₀}
  have heq : {ξ₀ : Set (ℤ × ℤ) | IsFiniteLStrip r s₁ s₂ n y₀ ξ₀} =
      ⋂ k ∈ Finset.range r, E k := by
    ext ξ₀
    simp only [Set.mem_ofPred_eq, isFiniteLStrip_def, Set.mem_iInter, Finset.mem_range, E]
    constructor
    · intro ⟨h1, h2⟩ k hk
      split_ifs with hlt
      · exact h1 k hlt
      · exact h2 k (not_lt.mp hlt) hk
    · intro h
      refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
      · simpa [hk] using h k (lt_of_lt_of_le hk hs₂r)
      · have hnot : ¬ k < s₂ := not_lt.mpr hk1
        simpa [hnot] using h k hk2
  have hdisj : (Finset.range r : Set ℕ).PairwiseDisjoint rowSet := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro z hza hzb
    dsimp only [rowSet, Set.mem_ofPred_eq] at hza hzb
    omega
  have hmE : ∀ k ∈ Finset.range r, MeasurableSet (E k) := fun k _ ↦ by
    dsimp only [E]; split_ifs <;> exact measurableSet_hasContigIntervalIn _ _ _
  have hdep : ∀ k ∈ Finset.range r, ∀ S : Set (ℤ × ℤ), S ∈ E k ↔ S ∩ rowSet k ∈ E k := by
    intro k _ S
    dsimp only [E]; split_ifs <;>
    · simp only [Set.mem_ofPred_eq, hasContigIntervalIn_def]
      refine exists_congr fun i ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
      simp [horizLineMap_def, rowSet]
  rw [heq, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p (Finset.range r)
    hdisj hmE hdep]
  have hr1 : 1 ≤ r := hs₁.trans hs₁r
  have hfac : ∀ k ∈ Finset.range r,
      (if k < s₂ then min ((n : ℝ) * (p : ℝ) ^ r) 1 else min ((n : ℝ) * (p : ℝ) ^ s₁) 1) /
          (4 * (r : ℝ)) ≤
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := by
    intro k _
    dsimp only [E]
    split_ifs
    · exact hasContigIntervalIn_prob_ge hr1 hrn
        (horizLineMap_injective 0 (y₀ + k : ℤ)).injOn p
    · have hge := hasContigIntervalIn_prob_ge hs₁ (hs₁r.trans hrn)
        (horizLineMap_injective 0 (y₀ + k : ℤ)).injOn p
      refine le_trans ?_ hge
      exact div_le_div_of_nonneg_left
        (le_min (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (unitInterval.nonneg p) s₁))
          zero_le_one)
        (by positivity) (by gcongr)
  have hprod_le : (∏ k ∈ Finset.range r,
      (if k < s₂ then min ((n : ℝ) * (p : ℝ) ^ r) 1 else min ((n : ℝ) * (p : ℝ) ^ s₁) 1) /
        (4 * (r : ℝ))) ≤
      ∏ k ∈ Finset.range r, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E k) := by
    gcongr with k hk
    · intro i _
      split_ifs <;> exact div_nonneg
        (le_min (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (unitInterval.nonneg p) _)) zero_le_one)
        (by positivity)
    · exact hfac k hk
  refine le_trans ?_ hprod_le
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    ← Finset.prod_range_mul_prod_Ico _ hs₂r]
  have h1 : (∏ k ∈ Finset.range s₂,
      if k < s₂ then min ((n : ℝ) * (p : ℝ) ^ r) 1 else min ((n : ℝ) * (p : ℝ) ^ s₁) 1) =
      (min ((n : ℝ) * (p : ℝ) ^ r) 1) ^ s₂ := by
    calc
      (∏ k ∈ Finset.range s₂,
          if k < s₂ then min ((n : ℝ) * (p : ℝ) ^ r) 1 else min ((n : ℝ) * (p : ℝ) ^ s₁) 1)
        = ∏ _k ∈ Finset.range s₂, min ((n : ℝ) * (p : ℝ) ^ r) 1 :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Finset.mem_range] at hk; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
      _ = (min ((n : ℝ) * (p : ℝ) ^ r) 1) ^ s₂ := by rw [Finset.prod_const, Finset.card_range]
  have h2 : (∏ k ∈ Finset.Ico s₂ r,
      if k < s₂ then min ((n : ℝ) * (p : ℝ) ^ r) 1 else min ((n : ℝ) * (p : ℝ) ^ s₁) 1) =
      (min ((n : ℝ) * (p : ℝ) ^ s₁) 1) ^ (r - s₂) := by
    calc
      (∏ k ∈ Finset.Ico s₂ r,
          if k < s₂ then min ((n : ℝ) * (p : ℝ) ^ r) 1 else min ((n : ℝ) * (p : ℝ) ^ s₁) 1)
        = ∏ _k ∈ Finset.Ico s₂ r, min ((n : ℝ) * (p : ℝ) ^ s₁) 1 :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk.1)
      _ = (min ((n : ℝ) * (p : ℝ) ^ s₁) 1) ^ (r - s₂) := by
          rw [Finset.prod_const, Nat.card_Ico]
  rw [h1, h2]

/-- High-probability box spanning in $3 n$ steps for `finiteLZeroSet r s₁ s₂` whenever the expected
number of horizontal strips diverges. -/
theorem withHighProb_isBoxSpannedAt_finiteLZeroSet_of_strip {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₁r : s₁ ≤ r) (hs₂r : s₂ ≤ r) (hrρ : r ≤ ρ) {n : unitInterval → ℕ}
    (hn_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ)) smallProbFilter atTop)
    (hstrip_top : Tendsto (fun p : unitInterval ↦
        (n p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ r) 1) ^ s₂ *
          (min ((n p : ℝ) * (p : ℝ) ^ s₁) 1) ^ (r - s₂))
      smallProbFilter atTop) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt (finiteLZeroSet r s₁ s₂) ρ (n p) (3 * n p) ξ₀}) := by
  have hr1 : 1 ≤ r := hs₁.trans hs₁r
  rw [withHighProb_iff_tendsto_compl_zero
    (Eventually.of_forall fun p ↦ measurableSet_isBoxSpannedAt _ _ _ _)]
  let C_den : ℝ := 2 * (r : ℝ) * (4 * (r : ℝ)) ^ r
  have hexp_zero : Tendsto (fun p : unitInterval ↦
      Real.exp (-((n p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ r) 1) ^ s₂ *
        (min ((n p : ℝ) * (p : ℝ) ^ s₁) 1) ^ (r - s₂) / C_den)))
      smallProbFilter (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hstrip_top.atTop_div_const (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn_top.eventually_ge_atTop (r : ℝ)] with p hnr_real
  have hrn : r ≤ n p := by exact_mod_cast hnr_real
  let M : ℕ := n p / r
  let slab : ℕ → Set (ℤ × ℤ) := fun a ↦
    {z | ((a * r : ℕ) : ℤ) ≤ z.2 ∧ z.2 < (((a + 1) * r : ℕ) : ℤ)}
  let F : ℕ → Set (Set (ℤ × ℤ)) := fun a ↦
    {ξ₀ | IsFiniteLStrip r s₁ s₂ (n p) (a * r) ξ₀}ᶜ
  have hsub_compl : {ξ₀ : Set (ℤ × ℤ) |
      IsBoxSpannedAt (finiteLZeroSet r s₁ s₂) ρ (n p) (3 * n p) ξ₀}ᶜ ⊆
      ⋂ a ∈ Finset.range M, F a := by
    intro ξ₀ hnot; rw [Set.mem_iInter₂]; intro a ha hst; rw [Finset.mem_range] at ha
    have har : a * r + r ≤ n p := by
      calc a * r + r = (a + 1) * r := by ring
        _ ≤ M * r := Nat.mul_le_mul_right r ha
        _ ≤ n p := Nat.div_mul_le_self (n p) r
    exact hnot (isBoxSpannedAt_of_isFiniteLStrip hs₁r hs₂r hrρ har hst)
  have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint slab := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z hza hzb
    dsimp only [slab, Set.mem_ofPred_eq] at hza hzb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (((a + 1) * r : ℕ) : ℤ) ≤ ((b * r : ℕ) : ℤ) :=
        by exact_mod_cast Nat.mul_le_mul_right r hlt
      omega
    · have hle : (((b + 1) * r : ℕ) : ℤ) ≤ ((a * r : ℕ) : ℤ) :=
        by exact_mod_cast Nat.mul_le_mul_right r hgt
      omega
  have hmF : ∀ a ∈ Finset.range M, MeasurableSet (F a) := fun a _ ↦
    (measurableSet_isFiniteLStrip r s₁ s₂ (n p) (a * r)).compl
  have hFdep : ∀ a ∈ Finset.range M, ∀ S : Set (ℤ × ℤ), S ∈ F a ↔ S ∩ slab a ∈ F a := by
    intro a _ S
    simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq, isFiniteLStrip_def,
      hasContigIntervalIn_def]
    refine not_congr (and_congr (forall₂_congr fun k hk ↦ ?_) (forall₃_congr fun k _ hk ↦ ?_))
    · refine exists_congr fun i ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
      have hlt : a * r + k < (a + 1) * r := by nlinarith
      simp only [horizLineMap_def, Set.mem_inter_iff, slab, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h, by omega, by exact_mod_cast hlt⟩, fun h ↦ h.1⟩
    · refine exists_congr fun i ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
      have hlt : a * r + k < (a + 1) * r := by nlinarith
      simp only [horizLineMap_def, Set.mem_inter_iff, slab, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h, by omega, by exact_mod_cast hlt⟩, fun h ↦ h.1⟩
  have hprod := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range M) hdisj hmF hFdep
  let q : ℝ := ((min ((n p : ℝ) * (p : ℝ) ^ r) 1) ^ s₂ *
      (min ((n p : ℝ) * (p : ℝ) ^ s₁) 1) ^ (r - s₂)) / (4 * (r : ℝ)) ^ r
  have hF_le : ∀ a ∈ Finset.range M,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F a) ≤ 1 - q := fun a _ ↦ by
    rw [show F a = {ξ₀ | IsFiniteLStrip r s₁ s₂ (n p) (a * r) ξ₀}ᶜ from rfl,
      probReal_compl_eq_one_sub (measurableSet_isFiniteLStrip r s₁ s₂ (n p) (a * r))]
    linarith [isFiniteLStrip_prob_ge (y₀ := a * r) hs₁ hs₁r hs₂r hrn p]
  have hM_ge : (n p : ℝ) / (2 * (r : ℝ)) ≤ (M : ℝ) := by
    have hM1 : 1 ≤ M := Nat.div_pos hrn hr1
    have hmod := Nat.div_add_mod (n p) r
    have hlt := Nat.mod_lt (n p) hr1
    have hr_le : r ≤ r * M := Nat.le_mul_of_pos_right r hM1
    have hnat : n p ≤ M * (2 * r) := by dsimp only [M] at hM1 hr_le ⊢; nlinarith
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have hmin1 : 0 ≤ min ((n p : ℝ) * (p : ℝ) ^ r) 1 :=
      le_min (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) r)) zero_le_one
    have hmin2 : 0 ≤ min ((n p : ℝ) * (p : ℝ) ^ s₁) 1 :=
      le_min (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) s₁)) zero_le_one
    positivity
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpannedAt (finiteLZeroSet r s₁ s₂) ρ (n p) (3 * n p) ξ₀}ᶜ
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋂ a ∈ Finset.range M, F a) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_compl)
    _ = ∏ a ∈ Finset.range M, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F a) := hprod
    _ ≤ ∏ _a ∈ Finset.range M, (1 - q) := by gcongr with a ha; exact hF_le a ha
    _ = (1 - q) ^ M := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ (Real.exp (-q)) ^ M := by
        have h0M : 0 ∈ Finset.range M := Finset.mem_range.mpr (Nat.div_pos hrn hr1)
        exact pow_le_pow_left₀ (measureReal_nonneg.trans (hF_le 0 h0M))
          (Real.one_sub_le_exp_neg q) M
    _ = Real.exp (-((M : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-((n p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ r) 1) ^ s₂ *
          (min ((n p : ℝ) * (p : ℝ) ^ s₁) 1) ^ (r - s₂) / C_den)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_right hM_ge hq_nn
        have hid : (n p : ℝ) / (2 * (r : ℝ)) * q =
            (n p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ r) 1) ^ s₂ *
              (min ((n p : ℝ) * (p : ℝ) ^ s₁) 1) ^ (r - s₂) / C_den := by
          dsimp only [q, C_den]; ring
        linarith

end FiniteLStripTools

/-! ### 2. Lemma `\label{lemma-L1}` (`finiteLZeroSet r 1 1`, $\gamma_c = r / 2$) -/

section LemmaL1

private def diagBlockFinset (r x₀ y₀ : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range r).image fun k ↦ (((x₀ + k : ℕ) : ℤ), ((y₀ + k : ℕ) : ℤ))

private lemma card_diagBlockFinset (r x₀ y₀ : ℕ) : #(diagBlockFinset r x₀ y₀) = r := by
  rw [diagBlockFinset, Finset.card_image_of_injective _ (fun a b h ↦ by injection h with h1; omega),
    Finset.card_range]

private lemma isBoxSpannedAt_finiteLZeroSet_one_of_diag {r ρ n x₀ y₀ : ℕ}
    (hrρ : r ≤ ρ) (hx₀ : x₀ + r ≤ n) (hy₀ : y₀ + r ≤ n) {ξ₀ : Set (ℤ × ℤ)}
    (hdiag : (diagBlockFinset r x₀ y₀ : Set (ℤ × ℤ)) ⊆ ξ₀) :
    IsBoxSpannedAt (finiteLZeroSet r 1 1) ρ n (3 * n) ξ₀ := by
  rw [isBoxSpannedAt_def]
  refine Set.Subset.antisymm (crossGrowthOn_subset _ _ _ _ _) ?_
  have hsq : ∀ i < r, ∀ j < r,
      (((x₀ + i : ℕ) : ℤ), ((y₀ + j : ℕ) : ℤ)) ∈
        crossGrowthOn (finiteLZeroSet r 1 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 1 := by
    intro i hi j hj
    rw [crossGrowthOn_succ, crossGrowthOn_zero]
    have hB : (((x₀ + i : ℕ) : ℤ), ((y₀ + j : ℕ) : ℤ)) ∈ (latticeBox2D n : Set (ℤ × ℤ)) := by
      rw [Finset.mem_coe, mem_latticeBox2D]; omega
    refine ⟨?_, hB⟩
    rw [mem_crossStep]; right; rw [mem_finiteLZeroSet]
    have hu : 1 ≤ crossHorizCount ρ (((x₀ + i : ℕ) : ℤ), ((y₀ + j : ℕ) : ℤ))
        (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) := by
      rw [crossHorizCount_def]
      refine Set.ncard_pos ((crossHorizNhd ρ _).finite_toSet.inter_of_left _) |>.mpr ?_
      refine ⟨(((x₀ + j : ℕ) : ℤ), ((y₀ + j : ℕ) : ℤ)), ?_, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_crossHorizNhd, abs_le]; dsimp; omega
      · exact hdiag (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
      · rw [Finset.mem_coe, mem_latticeBox2D]; omega
    have hv : 1 ≤ crossVertCount ρ (((x₀ + i : ℕ) : ℤ), ((y₀ + j : ℕ) : ℤ))
        (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) := by
      rw [crossVertCount_def]
      refine Set.ncard_pos ((crossVertNhd ρ _).finite_toSet.inter_of_left _) |>.mpr ?_
      refine ⟨(((x₀ + i : ℕ) : ℤ), ((y₀ + i : ℕ) : ℤ)), ?_, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_crossVertNhd, abs_le]; dsimp; omega
      · exact hdiag (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
      · rw [Finset.mem_coe, mem_latticeBox2D]; omega
    omega
  have hstrip : ∀ x : ℕ, x < n → ∀ y : ℕ, y₀ ≤ y → y < y₀ + r →
      ((x : ℤ), (y : ℤ)) ∈
        crossGrowthOn (finiteLZeroSet r 1 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (1 + n) := by
    intro x hx y hy1 hy2
    let j : ℕ := y - y₀
    have hyj : (y : ℤ) = ((y₀ + j : ℕ) : ℤ) := by omega
    rw [hyj, ← crossGrowthOn_add]
    have hinit : ∀ l < r, (((x₀ + l : ℕ) : ℤ), ((y₀ + j : ℕ) : ℤ)) ∈
        crossGrowthOn (finiteLZeroSet r 1 1) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 1 :=
      fun l hl ↦ hsq l hl j (by omega)
    exact horiz_block_fill_row (fun u v hu ↦ by simp [mem_finiteLZeroSet]; omega) hrρ
      (by omega) hx₀ hinit n x (by omega) (by omega)
  intro z hz
  rw [Finset.mem_coe, mem_latticeBox2D] at hz
  have hzeq : z = ((z.1.toNat : ℤ), (z.2.toNat : ℤ)) := by
    ext <;> simp [Int.toNat_of_nonneg hz.1.1, Int.toNat_of_nonneg hz.2.1]
  have hmem : z ∈ crossGrowthOn (finiteLZeroSet r 1 1) ρ
      (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (1 + n + n) := by
    rw [hzeq]
    exact vert_strip_fill_box (fun u v hv ↦ by simp [mem_finiteLZeroSet]; omega) hrρ hy₀ hstrip
      n z.1.toNat (by omega) z.2.toNat (by omega) (by omega)
  exact crossGrowthOn_mono_time _ _ _ _ (by omega : 1 + n + n ≤ 3 * n) hmem

/-- Upper bound of `\label{lemma-L1}`: for $2 \le r \le \rho$, $T \lesssim p^{-r/2}$. -/
theorem stochLe_crossOriginHitTime_finiteLZeroSet_one {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r 1 1) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) / 2))) := by
  have hγ_pos : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  refine stochLe_crossOriginHitTime_of_finiteLSpan_linear (isLowerSet_finiteLZeroSet r 1 1)
    (C := 3) (by omega) hγ_pos fun n hn ↦ ?_
  have hnp_top := tendsto_mul_rpow_atTop_of_rpow_isLittleO
    (Eventually.of_forall fun p ↦ Nat.cast_nonneg (n p)) hn
  have hn_top := tendsto_natCast_atTop_of_rpow_isLittleO hγ_pos hn
  rw [withHighProb_iff_tendsto_compl_zero
    (Eventually.of_forall fun p ↦ measurableSet_isBoxSpannedAt _ _ _ _)]
  have hsq_top : Tendsto (fun p : unitInterval ↦
      ((n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2)) ^ 2 / (4 * (r : ℝ) ^ 2))
      smallProbFilter atTop := by
    have h2 : Tendsto (fun p : unitInterval ↦ ((n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2)) ^ 2)
        smallProbFilter atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnp_top
    exact h2.atTop_div_const (by positivity)
  have hexp_zero : Tendsto (fun p : unitInterval ↦
      Real.exp (-(((n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2)) ^ 2 / (4 * (r : ℝ) ^ 2))))
      smallProbFilter (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter,
    hn_top.eventually_ge_atTop (r : ℝ)] with p hp hnr_real
  have hrn : r ≤ n p := by exact_mod_cast hnr_real
  let M : ℕ := n p / r
  let idx : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range M
  let block : ℕ × ℕ → Finset (ℤ × ℤ) := fun ab ↦ diagBlockFinset r (ab.1 * r) (ab.2 * r)
  let F : ℕ × ℕ → Set (Set (ℤ × ℤ)) := fun ab ↦ {ξ₀ | (block ab : Set (ℤ × ℤ)) ⊆ ξ₀}ᶜ
  have hsub : {ξ₀ : Set (ℤ × ℤ) |
      IsBoxSpannedAt (finiteLZeroSet r 1 1) ρ (n p) (3 * n p) ξ₀}ᶜ ⊆
      ⋂ ab ∈ idx, F ab := by
    intro ξ₀ hnot; rw [Set.mem_iInter₂]; intro ab hab hdiag
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Finset.mem_range] at ha hb
    have h1 : ab.1 * r + r ≤ n p := by
      calc ab.1 * r + r = (ab.1 + 1) * r := by ring
        _ ≤ M * r := Nat.mul_le_mul_right r ha
        _ ≤ n p := Nat.div_mul_le_self (n p) r
    have h2 : ab.2 * r + r ≤ n p := by
      calc ab.2 * r + r = (ab.2 + 1) * r := by ring
        _ ≤ M * r := Nat.mul_le_mul_right r hb
        _ ≤ n p := Nat.div_mul_le_self (n p) r
    exact hnot (isBoxSpannedAt_finiteLZeroSet_one_of_diag hρ h1 h2 hdiag)
  have hdisj : (idx : Set (ℕ × ℕ)).PairwiseDisjoint (fun ab ↦ (block ab : Set (ℤ × ℤ))) := by
    intro ab₁ _ ab₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    dsimp only [block] at hz₁ hz₂
    rw [Finset.mem_coe, diagBlockFinset, Finset.mem_image] at hz₁ hz₂
    rcases hz₁ with ⟨k₁, hk₁, rfl⟩
    rcases hz₂ with ⟨k₂, hk₂, heq⟩
    rw [Finset.mem_range] at hk₁ hk₂
    injection heq with hx hy
    have h1 : ab₁.1 * r + k₁ = ab₂.1 * r + k₂ := by omega
    have h2 : ab₁.2 * r + k₁ = ab₂.2 * r + k₂ := by omega
    have ha : ab₁.1 = ab₂.1 := by nlinarith
    have hb : ab₁.2 = ab₂.2 := by nlinarith
    exact hne (Prod.ext ha hb)
  have hmF : ∀ ab ∈ idx, MeasurableSet (F ab) := fun ab _ ↦
    (measurableSet_subset_finset (block ab)).compl
  have hdep : ∀ ab ∈ idx, ∀ S : Set (ℤ × ℤ),
      S ∈ F ab ↔ S ∩ (block ab : Set (ℤ × ℤ)) ∈ F ab := by
    intro ab _ S; simp only [F, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact not_congr ⟨fun h x hx ↦ ⟨h hx, hx⟩, fun h x hx ↦ (h hx).1⟩
  have hprod := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p idx
    hdisj hmF hdep
  have hF_eq : ∀ ab ∈ idx,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F ab) = 1 - (p : ℝ) ^ r := by
    intro ab _
    rw [show F ab = {ξ₀ | (block ab : Set (ℤ × ℤ)) ⊆ ξ₀}ᶜ from rfl,
      probReal_compl_eq_one_sub (measurableSet_subset_finset (block ab)),
      setBernoulli_real_subset_finset p (Set.subset_univ _), card_diagBlockFinset]
  have hM_ge : (n p : ℝ) / (2 * (r : ℝ)) ≤ (M : ℝ) := by
    have hr1 : 1 ≤ r := by omega
    have hM1 : 1 ≤ M := Nat.div_pos hrn hr1
    have hmod := Nat.div_add_mod (n p) r
    have hlt := Nat.mod_lt (n p) hr1
    have hr_le : r ≤ r * M := Nat.le_mul_of_pos_right r hM1
    have hnat : n p ≤ M * (2 * r) := by dsimp only [M] at hM1 hr_le ⊢; nlinarith
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
  have hpow_eq : ((p : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = (p : ℝ) ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    have : ((r : ℝ) / 2) * (2 : ℕ) = (r : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | IsBoxSpannedAt (finiteLZeroSet r 1 1) ρ (n p) (3 * n p) ξ₀}ᶜ
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋂ ab ∈ idx, F ab) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = ∏ ab ∈ idx, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (F ab) := hprod
    _ = ∏ _ab ∈ idx, (1 - (p : ℝ) ^ r) := Finset.prod_congr rfl hF_eq
    _ = (1 - (p : ℝ) ^ r) ^ (M ^ 2) := by
        rw [Finset.prod_const]
        dsimp only [idx]
        rw [Finset.card_product, Finset.card_range, sq]
    _ ≤ (Real.exp (-((p : ℝ) ^ r))) ^ (M ^ 2) :=
        pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp.le (unitInterval.le_one p)))
          (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (-((M : ℝ) ^ 2 * (p : ℝ) ^ r)) := by
        rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    _ ≤ Real.exp (-(((n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2)) ^ 2 / (4 * (r : ℝ) ^ 2))) := by
        refine Real.exp_le_exp.mpr ?_
        have hM2 : ((n p : ℝ) / (2 * (r : ℝ))) ^ 2 ≤ (M : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hM_ge 2
        have hmul := mul_le_mul_of_nonneg_right hM2 (pow_nonneg hp.le r)
        have hid : ((n p : ℝ) / (2 * (r : ℝ))) ^ 2 * (p : ℝ) ^ r =
            ((n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2)) ^ 2 / (4 * (r : ℝ) ^ 2) := by
          rw [mul_pow, hpow_eq]; ring
        linarith

private lemma exists_black_vert_near_of_no_sat {r ρ n M τ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hM : 2 * (r - 1) * ρ + 1 ≤ M) {ξ₀ : Set (ℤ × ℤ)}
    (hnosat : ∀ t < τ, ¬ HasMSatLine r n M (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ t)) :
    ∀ t ≤ τ, ∀ z ∈ crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ t,
      ∃ b ∈ ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)),
        b.1 = z.1 ∧ torusDist n b.2 z.2 ≤ (r - 1) * ρ := by
  classical
  let ξ := crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀
  have h2ρM : 2 * ρ + 1 ≤ M := by
    have : 2 * ρ ≤ 2 * (r - 1) * ρ := Nat.mul_le_mul_right ρ (by omega)
    omega
  have hstep : ∀ t ≤ τ, ∀ z ∈ ξ t, z ∉ ξ 0 →
      ∃ w ∈ ξ (t - 1), w ≠ z ∧ w.1 = z.1 ∧ torusDist n w.2 z.2 ≤ ρ := by
    intro t ht z hz hnot0
    let t₀ := Nat.find (⟨t, hz⟩ : ∃ u, z ∈ ξ u)
    have ht₀_mem : z ∈ ξ t₀ := Nat.find_spec (⟨t, hz⟩ : ∃ u, z ∈ ξ u)
    have ht₀_le : t₀ ≤ t := Nat.find_min' _ hz
    have ht₀_pos : 1 ≤ t₀ := by
      rcases Nat.eq_zero_or_pos t₀ with h0 | hp
      · rw [h0] at ht₀_mem; exact absurd ht₀_mem hnot0
      · exact hp
    have hz_not_prev : z ∉ ξ (t₀ - 1) :=
      Nat.find_min (⟨t, hz⟩ : ∃ u, z ∈ ξ u) (by omega : t₀ - 1 < t₀)
    have ht₀_eq : t₀ = (t₀ - 1) + 1 := by omega
    rw [ht₀_eq, show ξ ((t₀ - 1) + 1) = crossPeriodicStep (finiteLZeroSet r 1 1) ρ n (ξ (t₀ - 1))
      from crossGrowthPeriodic_succ _ _ _ _ _] at ht₀_mem
    rw [crossPeriodicStep_def] at ht₀_mem
    rcases ht₀_mem with ⟨hprev, _⟩ | ⟨hzB, hnotZ⟩
    · exact absurd hprev hz_not_prev
    · have hzB' : z ∈ latticeBox2D n := Finset.mem_coe.mp hzB
      have hzI := mem_latticeBox2D.mp hzB'
      have hns := hnosat (t₀ - 1) (by omega)
      have hu_lt : crossPeriodicHorizCount ρ n z (ξ (t₀ - 1)) < r := by
        by_contra hge; push Not at hge
        apply hns; rw [hasMSatLine_def]; left
        refine ⟨z.2, Finset.mem_Ico.mpr hzI.2, (isHorizMSat_def ..).mpr
          ⟨((z.1 - (ρ : ℤ)) % (n : ℤ)), ?_, ?_⟩⟩
        · rw [Finset.mem_Ico]
          have hn' : (0 : ℤ) < (n : ℤ) := by omega
          exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
        · rw [crossPeriodicHorizCount_def] at hge
          exact hge.trans (Set.ncard_le_ncard
            (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr
              (periodicHorizNhd_subset_torusInterval hn h2ρM hzB')))
            ((torusInterval n _ M ×ˢ ({z.2} : Finset ℤ)).finite_toSet.inter_of_left _))
      have hv_lt : crossPeriodicVertCount ρ n z (ξ (t₀ - 1)) < r := by
        by_contra hge; push Not at hge
        apply hns; rw [hasMSatLine_def]; right
        refine ⟨z.1, Finset.mem_Ico.mpr hzI.1, (isVertMSat_def ..).mpr
          ⟨((z.2 - (ρ : ℤ)) % (n : ℤ)), ?_, ?_⟩⟩
        · rw [Finset.mem_Ico]
          have hn' : (0 : ℤ) < (n : ℤ) := by omega
          exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
        · rw [crossPeriodicVertCount_def] at hge
          exact hge.trans (Set.ncard_le_ncard
            (Set.inter_subset_inter_left _ (Finset.coe_subset.mpr
              (periodicVertNhd_subset_torusInterval hn h2ρM hzB')))
            ((({z.1} : Finset ℤ) ×ˢ torusInterval n _ M).finite_toSet.inter_of_left _))
      rw [mem_finiteLZeroSet] at hnotZ
      have hv1 : 1 ≤ crossPeriodicVertCount ρ n z (ξ (t₀ - 1)) := by omega
      rw [crossPeriodicVertCount_def] at hv1
      have hv1_pos : 0 < ((crossPeriodicVertNhd ρ n z : Set (ℤ × ℤ)) ∩ ξ (t₀ - 1)).ncard := by
        omega
      obtain ⟨w, hwN, hwM⟩ :=
        (Set.ncard_pos ((crossPeriodicVertNhd ρ n z).finite_toSet.inter_of_left _)).mp hv1_pos
      have hwne : w ≠ z := fun h ↦ hz_not_prev (h ▸ hwM)
      rw [Finset.mem_coe, crossPeriodicVertNhd_def, Finset.mem_image] at hwN
      rcases hwN with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      have hw1 : z.1 % (n : ℤ) = z.1 := Int.emod_eq_of_lt hzI.1.1 hzI.1.2
      have hdist : torusDist n ((z.2 + j) % (n : ℤ)) z.2 ≤ ρ := by
        rw [torusDist_emod_left, torusDist_comm]
        exact (torusDist_add_le hn z.2 j).trans (by omega)
      exact ⟨(z.1 % (n : ℤ), (z.2 + j) % (n : ℤ)),
        crossGrowthPeriodic_mono_time _ _ _ _ (by omega : t₀ - 1 ≤ t - 1) hwM, hwne, hw1, hdist⟩
  have hchain : ∀ k : ℕ, ∀ t < τ, ∀ w ∈ ξ t,
      (∃ b ∈ ξ 0, b.1 = w.1 ∧ torusDist n b.2 w.2 ≤ k * ρ) ∨
      (∃ S : Finset (ℤ × ℤ), #S = k + 2 ∧ (S : Set (ℤ × ℤ)) ⊆ ξ t ∧
        ∀ u ∈ S, u.1 = w.1 ∧ torusDist n u.2 w.2 ≤ (k + 1) * ρ) := by
    intro k
    induction k with
    | zero =>
      intro t ht w hw
      by_cases h0 : w ∈ ξ 0
      · left; exact ⟨w, h0, rfl, by simp⟩
      · obtain ⟨w', hw'_prev, hne, hw'1, hw'dist⟩ := hstep t ht.le w hw h0
        right
        refine ⟨{w, w'}, by rw [Finset.card_pair hne.symm], ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu'
          · exact hw
          · rw [Finset.mem_singleton.mp hu']
            exact crossGrowthPeriodic_mono_time _ _ _ _ (Nat.sub_le t 1) hw'_prev
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ⟨rfl, by simp⟩
          · rw [Finset.mem_singleton.mp hu']
            exact ⟨hw'1, by simpa using hw'dist⟩
    | succ k ih =>
      intro t ht w hw
      by_cases h0 : w ∈ ξ 0
      · left; exact ⟨w, h0, rfl, by simp⟩
      · let t₁ := Nat.find (⟨t, hw⟩ : ∃ u, w ∈ ξ u)
        have ht₁_mem : w ∈ ξ t₁ := Nat.find_spec (⟨t, hw⟩ : ∃ u, w ∈ ξ u)
        have ht₁_le : t₁ ≤ t := Nat.find_min' _ hw
        have ht₁_pos : 1 ≤ t₁ := by
          rcases Nat.eq_zero_or_pos t₁ with h0' | hp
          · rw [h0'] at ht₁_mem; exact absurd ht₁_mem h0
          · exact hp
        have hw_not_prev : w ∉ ξ (t₁ - 1) :=
          Nat.find_min (⟨t, hw⟩ : ∃ u, w ∈ ξ u) (by omega : t₁ - 1 < t₁)
        obtain ⟨w', hw'_prev, _, hw'1, hw'dist⟩ := hstep t₁ (by omega) w ht₁_mem h0
        rcases ih (t₁ - 1) (by omega) w' hw'_prev with
            ⟨b, hb0, hb1, hbdist⟩ | ⟨S, hScard, hSsub, hSprop⟩
        · left
          refine ⟨b, hb0, hb1.trans hw'1, ?_⟩
          calc
            torusDist n b.2 w.2 ≤ torusDist n b.2 w'.2 + torusDist n w'.2 w.2 :=
              torusDist_triangle hn _ _ _
            _ ≤ k * ρ + ρ := Nat.add_le_add hbdist hw'dist
            _ = (k + 1) * ρ := by ring
        · right
          have hw_notS : w ∉ S := fun hwS ↦ hw_not_prev (hSsub (Finset.mem_coe.mpr hwS))
          refine ⟨insert w S, by rw [Finset.card_insert_of_notMem hw_notS, hScard], ?_, ?_⟩
          · intro u hu
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huS
            · exact hw
            · exact crossGrowthPeriodic_mono_time _ _ _ _ (by omega : t₁ - 1 ≤ t)
                (hSsub (Finset.mem_coe.mpr huS))
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl | huS
            · exact ⟨rfl, by simp⟩
            · obtain ⟨hu1, hudist⟩ := hSprop u huS
              refine ⟨hu1.trans hw'1, ?_⟩
              calc
                torusDist n u.2 w.2 ≤ torusDist n u.2 w'.2 + torusDist n w'.2 w.2 :=
                  torusDist_triangle hn _ _ _
                _ ≤ (k + 1) * ρ + ρ := Nat.add_le_add hudist hw'dist
                _ = (k + 1 + 1) * ρ := by ring
  intro t ht z hz
  by_cases h0 : z ∈ ξ 0
  · dsimp only [ξ] at h0; rw [crossGrowthPeriodic_zero] at h0
    exact ⟨z, h0, rfl, by simp⟩
  · let t₀ := Nat.find (⟨t, hz⟩ : ∃ u, z ∈ ξ u)
    have ht₀_mem : z ∈ ξ t₀ := Nat.find_spec (⟨t, hz⟩ : ∃ u, z ∈ ξ u)
    have ht₀_le : t₀ ≤ t := Nat.find_min' _ hz
    have ht₀_pos : 1 ≤ t₀ := by
      rcases Nat.eq_zero_or_pos t₀ with h0' | hp
      · rw [h0'] at ht₀_mem; exact absurd ht₀_mem h0
      · exact hp
    obtain ⟨w, hw_prev, _, hw1, hwdist⟩ := hstep t₀ (by omega) z ht₀_mem h0
    rcases hchain (r - 2) (t₀ - 1) (by omega) w hw_prev with
        ⟨b, hb0, hb1, hbdist⟩ | ⟨S, hScard, hSsub, hSprop⟩
    · dsimp only [ξ] at hb0; rw [crossGrowthPeriodic_zero] at hb0
      refine ⟨b, hb0, hb1.trans hw1, ?_⟩
      calc
        torusDist n b.2 z.2 ≤ torusDist n b.2 w.2 + torusDist n w.2 z.2 :=
          torusDist_triangle hn _ _ _
        _ ≤ (r - 2) * ρ + ρ := Nat.add_le_add hbdist hwdist
        _ = (r - 1) * ρ := by
          have : r - 2 + 1 = r - 1 := by omega
          calc (r - 2) * ρ + ρ = (r - 2 + 1) * ρ := by ring
            _ = (r - 1) * ρ := by rw [this]
    · exfalso
      have hwB : w ∈ latticeBox2D n :=
        Finset.mem_coe.mp (crossGrowthPeriodic_subset _ _ _ _ _ hw_prev)
      have hwI := mem_latticeBox2D.mp hwB
      apply hnosat (t₀ - 1) (by omega); rw [hasMSatLine_def]; right
      refine ⟨w.1, Finset.mem_Ico.mpr hwI.1, (isVertMSat_def ..).mpr
        ⟨((w.2 - ((r - 1) * ρ : ℕ) : ℤ) % (n : ℤ)), ?_, ?_⟩⟩
      · rw [Finset.mem_Ico]
        have hn' : (0 : ℤ) < (n : ℤ) := by omega
        exact ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
      · have hsub : (S : Set (ℤ × ℤ)) ⊆
            ((({w.1} : Finset ℤ) ×ˢ
              torusInterval n ((w.2 - ((r - 1) * ρ : ℕ) : ℤ) % (n : ℤ)) M : Finset (ℤ × ℤ)) :
              Set (ℤ × ℤ)) ∩ ξ (t₀ - 1) := by
          intro u hu
          refine ⟨?_, hSsub hu⟩
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton]
          obtain ⟨hu1, hudist⟩ := hSprop u (Finset.mem_coe.mp hu)
          refine ⟨hu1, ?_⟩
          rw [torusInterval_emod_start]
          have huB : u ∈ latticeBox2D n :=
            Finset.mem_coe.mp (crossGrowthPeriodic_subset _ _ _ _ _ (hSsub hu))
          have huI := mem_latticeBox2D.mp huB
          have hu2 : u.2 % (n : ℤ) = u.2 := Int.emod_eq_of_lt huI.2.1 huI.2.2
          rw [← hu2]
          have hd : torusDist n w.2 u.2 ≤ (r - 1) * ρ := by
            rw [torusDist_comm]
            have : (r - 2 + 1) * ρ = (r - 1) * ρ := by congr 1; omega
            omega
          exact torusInterval_mono_len n _ (by rw [← Nat.mul_assoc]; exact hM)
            (mem_torusInterval_of_torusDist_le hn hd)
        calc
          r = (r - 2) + 2 := by omega
          _ = #S := hScard.symm
          _ = (S : Set (ℤ × ℤ)).ncard := (Set.ncard_coe_finset S).symm
          _ ≤ _ := Set.ncard_le_ncard hsub
              ((({w.1} : Finset ℤ) ×ˢ torusInterval n _ M).finite_toSet.inter_of_left _)

private lemma exists_torusBox_black_of_horiz_sat {r ρ n M τ : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hM : 2 * (r - 1) * ρ + 1 ≤ M) {ξ₀ : Set (ℤ × ℤ)}
    (hnosat : ∀ t < τ, ¬ HasMSatLine r n M (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ t))
    {y : ℤ} (hsat : IsHorizMSat r n M (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ τ) y) :
    ∃ x₀ ∈ Finset.Ico (0 : ℤ) n, ∃ y₀ ∈ Finset.Ico (0 : ℤ) n,
      ∃ K : Finset (ℤ × ℤ), K ⊆ torusBox n x₀ y₀ M ∧ #K = r ∧ (K : Set (ℤ × ℤ)) ⊆ ξ₀ := by
  classical
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  obtain ⟨x₀, hx₀I, hcard⟩ := (isHorizMSat_def ..).mp hsat
  have hfin : (((torusInterval n x₀ M ×ˢ ({y} : Finset ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
      crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ τ).Finite :=
    (torusInterval n x₀ M ×ˢ ({y} : Finset ℤ)).finite_toSet.inter_of_left _
  have hcard_f : r ≤ #hfin.toFinset := by rwa [Set.ncard_eq_toFinset_card _ hfin] at hcard
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_f
  let f : ℤ × ℤ → ℤ × ℤ := fun z ↦
    if hz : z ∈ crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ τ then
      Classical.choose (exists_black_vert_near_of_no_sat hr hn hM hnosat τ le_rfl z hz)
    else z
  have hf_spec : ∀ z ∈ S, f z ∈ ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) ∧
      (f z).1 = z.1 ∧ torusDist n (f z).2 z.2 ≤ (r - 1) * ρ := fun z hz ↦ by
    have hzm := hfin.mem_toFinset.mp (hSsub hz)
    simpa [f, hzm.2] using
      Classical.choose_spec (exists_black_vert_near_of_no_sat hr hn hM hnosat τ le_rfl z hzm.2)
  let y₀ := (y - ((r - 1) * ρ : ℕ) : ℤ) % (n : ℤ)
  refine ⟨x₀, hx₀I, y₀, Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩,
    S.image f, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨z, hzS, rfl⟩
    have hzprod := Finset.mem_product.mp (Finset.mem_coe.mp (hfin.mem_toFinset.mp (hSsub hzS)).1)
    have hzy : z.2 = y := Finset.mem_singleton.mp hzprod.2
    obtain ⟨⟨_, hfB⟩, hf1, hfdist⟩ := hf_spec z hzS
    have hfI := mem_latticeBox2D.mp (Finset.mem_coe.mp hfB)
    rw [mem_torusBox]
    refine ⟨hf1.symm ▸ hzprod.1, ?_⟩
    dsimp only [y₀]
    rw [torusInterval_emod_start, ← Int.emod_eq_of_lt hfI.2.1 hfI.2.2]
    have hdist' : torusDist n y (f z).2 ≤ (r - 1) * ρ := by
      rw [torusDist_comm, ← hzy]; exact hfdist
    exact torusInterval_mono_len n _ (by rw [← Nat.mul_assoc]; exact hM)
      (mem_torusInterval_of_torusDist_le hn hdist')
  · rw [Finset.card_image_of_injOn, hScard]
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := (Finset.mem_product.mp (Finset.mem_coe.mp (hfin.mem_toFinset.mp (hSsub hz₁)).1)).2
    have h2 := (Finset.mem_product.mp (Finset.mem_coe.mp (hfin.mem_toFinset.mp (hSsub hz₂)).1)).2
    have hfst : z₁.1 = z₂.1 := by
      have := congrArg Prod.fst heq
      rwa [(hf_spec z₁ hz₁).2.1, (hf_spec z₂ hz₂).2.1] at this
    exact Prod.ext hfst ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
  · intro b hb
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨z, hzS, rfl⟩
    exact (hf_spec z hzS).1.1

private lemma exists_torusBox_black_of_hasMSatLine {r ρ n M : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hM : 2 * (r - 1) * ρ + 1 ≤ M) {ξ₀ : Set (ℤ × ℤ)}
    (hsat : ∃ t, HasMSatLine r n M (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ t)) :
    ∃ x₀ ∈ Finset.Ico (0 : ℤ) n, ∃ y₀ ∈ Finset.Ico (0 : ℤ) n,
      ∃ K : Finset (ℤ × ℤ), K ⊆ torusBox n x₀ y₀ M ∧ #K = r ∧ (K : Set (ℤ × ℤ)) ⊆ ξ₀ := by
  classical
  let τ := Nat.find hsat
  have hτ_sat : HasMSatLine r n M (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ τ) :=
    Nat.find_spec hsat
  have hnosat : ∀ t < τ,
      ¬ HasMSatLine r n M (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n ξ₀ t) :=
    fun t ht ↦ Nat.find_min hsat ht
  rw [hasMSatLine_def] at hτ_sat
  rcases hτ_sat with ⟨y, _, hySat⟩ | ⟨x, _, hxSat⟩
  · exact exists_torusBox_black_of_horiz_sat hr hn hM hnosat hySat
  · have hnosat' : ∀ t < τ, ¬ HasMSatLine r n M
        (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n (Prod.swap '' ξ₀) t) :=
      fun t ht ↦ by
        rw [crossGrowthPeriodic_swap_symm, hasMSatLine_swap_iff]; exact hnosat t ht
    have hxSat' : IsHorizMSat r n M
        (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ n (Prod.swap '' ξ₀) τ) x := by
      rw [crossGrowthPeriodic_swap_symm, isHorizMSat_swap_iff]; exact hxSat
    obtain ⟨x₀, hx₀I, y₀, hy₀I, K, hKsub, hKcard, hKξ⟩ :=
      exists_torusBox_black_of_horiz_sat hr hn hM hnosat' hxSat'
    refine ⟨y₀, hy₀I, x₀, hx₀I, K.image Prod.swap, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hwK, rfl⟩
      have hw := mem_torusBox.mp (hKsub hwK)
      rw [mem_torusBox]; exact ⟨hw.2, hw.1⟩
    · rw [Finset.card_image_of_injective _ Prod.swap_injective, hKcard]
    · intro z hz
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨w, hwK, rfl⟩
      rcases hKξ (Finset.mem_coe.mpr hwK) with ⟨u, hu, hwu⟩
      rwa [← hwu, Prod.swap_swap]

/-- Lower bound of `\label{lemma-L1}`: for $2 \le r \le \rho$, $T \gtrsim p^{-r/2}$. -/
theorem stochGe_crossOriginHitTime_finiteLZeroSet_one {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r 1 1) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) / 2))) := by
  have hγ_pos : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  refine stochGe_crossOriginHitTime_of_periodic_density_isLittleO (by omega : 1 ≤ ρ) hγ_pos ?_
  intro n hn_top hn_o ε hε
  let a : unitInterval → ℝ := fun p ↦ (n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2)
  have ha_zero : Tendsto a smallProbFilter (nhds 0) :=
    tendsto_mul_rpow_zero_of_isLittleO_rpow_neg hn_o
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < a p := by
    filter_upwards [eventually_pos_smallProbFilter,
      hn_top.eventually_ge_atTop (1 : ℝ)] with p hp hn1
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hp _)
  let M : unitInterval → ℕ := fun p ↦ ⌊(a p) ^ (-(1 / (2 * (r : ℝ))))⌋₊
  have hM_top : Tendsto (fun p : unitInterval ↦ (M p : ℝ)) smallProbFilter atTop := by
    rw [tendsto_atTop]; intro B
    have hexp_pos : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
    let δ : ℝ := (max (B + 1) 1) ^ (-(2 * (r : ℝ)))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
    filter_upwards [ha_pos, ha_zero.eventually (gt_mem_nhds hδ_pos)] with p hap haδ
    have hpow : max (B + 1) 1 ≤ (a p) ^ (-(1 / (2 * (r : ℝ)))) := by
      have h1 : (a p) ^ (-(1 / (2 * (r : ℝ)))) ≥ δ ^ (-(1 / (2 * (r : ℝ)))) := by
        rw [Real.rpow_neg hap.le, Real.rpow_neg hδ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hap _)
          (Real.rpow_le_rpow hap.le haδ.le hexp_pos.le)
      have h2 : δ ^ (-(1 / (2 * (r : ℝ)))) = max (B + 1) 1 := by
        dsimp only [δ]
        rw [← Real.rpow_mul (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le]
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        have : -(2 * (r : ℝ)) * -(1 / (2 * (r : ℝ))) = 1 := by field_simp [hr_ne]
        rw [this, Real.rpow_one]
      linarith
    have hfl : (a p) ^ (-(1 / (2 * (r : ℝ)))) < (M p : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [le_max_left (B + 1) 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, ha_pos,
    hn_top.eventually_ge_atTop (max (3 * (r : ℝ) / ε) 1),
    hM_top.eventually_ge_atTop (max (3 * (r : ℝ) / ε) ((2 * (r - 1) * ρ + 1 : ℕ) : ℝ))]
    with p hp hap hnge hMge
  have hn1 : 1 ≤ n p := by exact_mod_cast (le_max_right _ 1).trans hnge
  have hM_big : 2 * (r - 1) * ρ + 1 ≤ M p := by exact_mod_cast (le_max_right _ _).trans hMge
  have hM1 : 1 ≤ M p := by omega
  have hsub : {ξ₀ : Set (ℤ × ℤ) |
      ε * (n p : ℝ) ^ 2 ≤ ((crossGrowthPeriodicInf (finiteLZeroSet r 1 1) ρ (n p) ξ₀).ncard : ℝ)}
      ⊆ ⋃ z ∈ latticeBox2D (n p),
        {ξ₀ : Set (ℤ × ℤ) | ∃ K : Finset (ℤ × ℤ),
          K ⊆ torusBox (n p) z.1 z.2 (M p) ∧ #K = r ∧ (K : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    intro ξ₀ hdens
    by_cases hsat : ∃ t,
        HasMSatLine r (n p) (M p) (crossGrowthPeriodic (finiteLZeroSet r 1 1) ρ (n p) ξ₀ t)
    · obtain ⟨x₀, hx₀, y₀, hy₀, K, hKsub, hKcard, hKξ⟩ :=
        exists_torusBox_black_of_hasMSatLine hr hn1 hM_big hsat
      refine Set.mem_iUnion₂.mpr ⟨(x₀, y₀), ?_, K, hKsub, hKcard, hKξ⟩
      rw [mem_latticeBox2D]; exact ⟨Finset.mem_Ico.mp hx₀, Finset.mem_Ico.mp hy₀⟩
    · exfalso
      push Not at hsat
      have hcard_le : (crossGrowthPeriodicInf (finiteLZeroSet r 1 1) ρ (n p) ξ₀).ncard ≤
          n p * ((n p / M p + 1) * (r - 1)) := by
        have hle := ncard_le_of_saturated_rows (r := r) (by omega) hn1 hM1
          (crossGrowthPeriodicInf_subset _ _ _ _) (H := ∅) (Finset.empty_subset _)
          (fun y hy _ hySat ↦ by
            rw [crossGrowthPeriodicInf_eq] at hySat
            exact hsat ((n p) ^ 2) ((hasMSatLine_def ..).mpr (Or.inl ⟨y, hy, hySat⟩)))
        simpa using hle
      have hcard_real : ((crossGrowthPeriodicInf (finiteLZeroSet r 1 1) ρ (n p) ξ₀).ncard : ℝ) ≤
          (n p : ℝ) * (((n p : ℝ) / (M p : ℝ) + 1) * (r : ℝ)) := by
        have hdiv : ((n p / M p : ℕ) : ℝ) ≤ (n p : ℝ) / (M p : ℝ) := Nat.cast_div_le
        have hr_sub : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
        have hnat : ((crossGrowthPeriodicInf (finiteLZeroSet r 1 1) ρ (n p) ξ₀).ncard : ℝ) ≤
            (n p : ℝ) * (((n p / M p : ℕ) : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) := by
          have : (n p * ((n p / M p + 1) * (r - 1)) : ℕ) =
              n p * (n p / M p + 1) * (r - 1) := by ring
          rw [this] at hcard_le
          exact_mod_cast hcard_le
        have h1 : (((n p / M p : ℕ) : ℝ) + 1) * ((r - 1 : ℕ) : ℝ) ≤
            ((n p : ℝ) / (M p : ℝ) + 1) * (r : ℝ) :=
          mul_le_mul (by linarith) hr_sub (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (n p))
        linarith
      have hM_pos : (0 : ℝ) < (M p : ℝ) := Nat.cast_pos.mpr hM1
      have hn_pos : (0 : ℝ) < (n p : ℝ) := Nat.cast_pos.mpr hn1
      have hM_bound : (r : ℝ) / (M p : ℝ) ≤ ε / 3 := by
        have hle := (le_max_left _ _).trans hMge
        rw [div_le_iff₀ hM_pos]
        have := (div_le_iff₀ hε).mp hle
        linarith
      have hn_bound : (r : ℝ) / (n p : ℝ) ≤ ε / 3 := by
        have hle := (le_max_left _ _).trans hnge
        rw [div_le_iff₀ hn_pos]
        have := (div_le_iff₀ hε).mp hle
        linarith
      have hlt_eps : (n p : ℝ) * (((n p : ℝ) / (M p : ℝ) + 1) * (r : ℝ)) < ε * (n p : ℝ) ^ 2 := by
        have hsum : (r : ℝ) / (M p : ℝ) + (r : ℝ) / (n p : ℝ) < ε := by linarith
        have hexp : (n p : ℝ) * (((n p : ℝ) / (M p : ℝ) + 1) * (r : ℝ)) =
            (n p : ℝ) ^ 2 * ((r : ℝ) / (M p : ℝ) + (r : ℝ) / (n p : ℝ)) := by
          field_simp [hn_pos.ne', hM_pos.ne']
        nlinarith [sq_pos_of_pos hn_pos]
      dsimp only [Set.mem_ofPred_eq] at hdens
      linarith
  have hfin : ∑ z ∈ latticeBox2D (n p), (setBer((Set.univ : Set (ℤ × ℤ)), p))
      {ξ₀ : Set (ℤ × ℤ) | ∃ K : Finset (ℤ × ℤ),
        K ⊆ torusBox (n p) z.1 z.2 (M p) ∧ #K = r ∧ (K : Set (ℤ × ℤ)) ⊆ ξ₀} ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
  have hM_le : (M p : ℝ) ≤ (a p) ^ (-(1 / (2 * (r : ℝ)))) :=
    Nat.floor_le (Real.rpow_pos_of_pos hap _).le
  have hMr_le : (M p : ℝ) ^ (2 * r) * (n p : ℝ) ^ 2 * (p : ℝ) ^ r ≤ a p := by
    have hpowM : ((M p : ℝ) ^ (2 * r)) ≤ (a p) ^ (-1 : ℝ) := by
      have h1 : (M p : ℝ) ^ (2 * r) ≤ ((a p) ^ (-(1 / (2 * (r : ℝ))))) ^ (2 * r) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le (2 * r)
      have h2 : ((a p) ^ (-(1 / (2 * (r : ℝ))))) ^ (2 * r) = (a p) ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hap.le]
        congr 1
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hr_ne]
      linarith
    have ha_sq : (n p : ℝ) ^ 2 * (p : ℝ) ^ r = (a p) ^ 2 := by
      dsimp only [a]
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((r : ℝ) / 2)), ← Real.rpow_mul hp.le]
      have : ((r : ℝ) / 2) * (2 : ℕ) = (r : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    calc
      (M p : ℝ) ^ (2 * r) * (n p : ℝ) ^ 2 * (p : ℝ) ^ r
        = (M p : ℝ) ^ (2 * r) * ((n p : ℝ) ^ 2 * (p : ℝ) ^ r) := by ring
      _ ≤ (a p) ^ (-1 : ℝ) * (a p) ^ 2 :=
          mul_le_mul_of_nonneg_right (hpowM) (by positivity) |>.trans_eq (by rw [ha_sq])
      _ = a p := by
          rw [Real.rpow_neg_one, sq, ← mul_assoc, inv_mul_cancel₀ hap.ne', one_mul]
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (finiteLZeroSet r 1 1) ρ (n p) ξ₀).ncard : ℝ)}
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (⋃ z ∈ latticeBox2D (n p), {ξ₀ | ∃ K : Finset (ℤ × ℤ),
            K ⊆ torusBox (n p) z.1 z.2 (M p) ∧ #K = r ∧ (K : Set (ℤ × ℤ)) ⊆ ξ₀}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (∑ z ∈ latticeBox2D (n p), (setBer((Set.univ : Set (ℤ × ℤ)), p))
          {ξ₀ | ∃ K : Finset (ℤ × ℤ),
            K ⊆ torusBox (n p) z.1 z.2 (M p) ∧ #K = r ∧ (K : Set (ℤ × ℤ)) ⊆ ξ₀}).toReal :=
        ENNReal.toReal_mono hfin (measure_biUnion_finset_le _ _)
    _ = ∑ z ∈ latticeBox2D (n p), (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ∃ K : Finset (ℤ × ℤ),
            K ⊆ torusBox (n p) z.1 z.2 (M p) ∧ #K = r ∧ (K : Set (ℤ × ℤ)) ⊆ ξ₀} :=
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    _ ≤ ∑ _z ∈ latticeBox2D (n p), ((M p : ℝ) ^ (2 * r) * (p : ℝ) ^ r) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        refine (setBernoulli_real_exists_card_subset_le _ r p).trans ?_
        have hbox : (#(torusBox (n p) z.1 z.2 (M p)) : ℝ) ≤ (M p : ℝ) ^ 2 := by
          exact_mod_cast card_torusBox_le (n p) z.1 z.2 (M p)
        have hpow : (#(torusBox (n p) z.1 z.2 (M p)) : ℝ) ^ r ≤ (M p : ℝ) ^ (2 * r) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbox r
        exact mul_le_mul_of_nonneg_right hpow (pow_nonneg (unitInterval.nonneg p) r)
    _ = (M p : ℝ) ^ (2 * r) * (n p : ℝ) ^ 2 * (p : ℝ) ^ r := by
        rw [Finset.sum_const, card_latticeBox2D, nsmul_eq_mul]; push_cast; ring
    _ ≤ a p := hMr_le

/-- **Lemma `\label{lemma-L1}`**: For $2 \le r \le \rho$, `finiteLZeroSet r 1 1` (minimal counts
$(0, r)$, $(1, 1)$, $(r, 0)$) has pure critical power $\gamma_c = r / 2$. -/
theorem isPureCriticalPower_finiteLZeroSet_one {r ρ : ℕ} (hr : 2 ≤ r) (hρ : r ≤ ρ) :
    IsPureCriticalPower (finiteLZeroSet r 1 1) ρ ((r : ℝ) / 2) := by
  refine isPureCriticalPower_of_stochAsymp (by positivity) ?_
  rw [stochAsymp_def]
  exact ⟨stochLe_crossOriginHitTime_finiteLZeroSet_one hr hρ,
    stochGe_crossOriginHitTime_finiteLZeroSet_one hr hρ⟩

end LemmaL1

/-! ### 3. Upper bounds of Lemma `\label{lemma-L4}` (`finiteLZeroSet r s 1`) -/

section LemmaL4Upper

/-- Upper bound of `\label{lemma-L4}` for $1 \le s \le r / 2$: $T \lesssim p^{-r/2}$. -/
theorem stochLe_crossOriginHitTime_finiteLZeroSet_left_le_half {r s ρ : ℕ}
    (hs : 1 ≤ s) (hsr : 2 * s ≤ r) (hρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r s 1) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) / 2))) := by
  have hγ_pos : (0 : ℝ) < (r : ℝ) / 2 := by
    have : 2 ≤ r := by omega
    positivity
  refine stochLe_crossOriginHitTime_of_finiteLSpan_linear (isLowerSet_finiteLZeroSet r s 1)
    (C := 3) (by omega) hγ_pos fun n hn ↦ ?_
  have hnp_top := tendsto_mul_rpow_atTop_of_rpow_isLittleO
    (Eventually.of_forall fun p ↦ Nat.cast_nonneg (n p)) hn
  have hn_top := tendsto_natCast_atTop_of_rpow_isLittleO hγ_pos hn
  refine withHighProb_isBoxSpannedAt_finiteLZeroSet_of_strip hs (by omega) (by omega) hρ hn_top ?_
  rw [tendsto_atTop]; intro B
  filter_upwards [eventually_pos_smallProbFilter,
    hnp_top.eventually_ge_atTop (max B 1),
    hn_top.eventually_ge_atTop (max B 1)] with p hp hnpB hnB
  have hps_ge : 1 ≤ (n p : ℝ) * (p : ℝ) ^ s := by
    have hpow : (p : ℝ) ^ ((r : ℝ) / 2) ≤ (p : ℝ) ^ s := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) ?_
      have : 2 * (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
      linarith
    have h1 : 1 ≤ (n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2) := (le_max_right B 1).trans hnpB
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
  rw [min_eq_right hps_ge, one_pow, mul_one, pow_one]
  by_cases hpr : 1 ≤ (n p : ℝ) * (p : ℝ) ^ r
  · rw [min_eq_right hpr, mul_one]
    exact (le_max_left B 1).trans hnB
  · rw [min_eq_left (le_of_not_ge hpr)]
    have hsq : (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ r) =
        ((n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2)) ^ 2 := by
      have hpow_eq : ((p : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = (p : ℝ) ^ r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        have : ((r : ℝ) / 2) * (2 : ℕ) = (r : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      rw [mul_pow, hpow_eq]; ring
    rw [hsq]
    have h1 : 1 ≤ (n p : ℝ) * (p : ℝ) ^ ((r : ℝ) / 2) := (le_max_right B 1).trans hnpB
    nlinarith [le_max_left B 1]

/-- **Lemma `\label{lemma-L4}` ($s \le r / 2$)**: For $1 \le s$, $2 s \le r \le \rho$,
`finiteLZeroSet r s 1` has pure critical power $\gamma_c = r / 2$. -/
theorem isPureCriticalPower_finiteLZeroSet_left_le_half {r s ρ : ℕ}
    (hs : 1 ≤ s) (hsr : 2 * s ≤ r) (hρ : r ≤ ρ) :
    IsPureCriticalPower (finiteLZeroSet r s 1) ρ ((r : ℝ) / 2) := by
  have hr2 : 2 ≤ r := by omega
  have hsub : finiteLZeroSet r 1 1 ⊆ finiteLZeroSet r s 1 := fun p hp ↦ by
    simp only [mem_finiteLZeroSet] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.imp (fun h ↦ by omega) id⟩
  have hge : StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r s 1) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((r : ℝ) / 2))) :=
    (stochGe_crossOriginHitTime_finiteLZeroSet_one hr2 hρ).mono (Eventually.of_forall fun _ ξ₀ ↦
      ENat.toENNReal_mono (crossOriginHitTime_anti_zeroSet
        (isLowerSet_finiteLZeroSet r 1 1) hsub ρ ξ₀))
  refine isPureCriticalPower_of_stochAsymp (by positivity) ?_
  rw [stochAsymp_def]
  exact ⟨stochLe_crossOriginHitTime_finiteLZeroSet_left_le_half hs hsr hρ, hge⟩

/-- Upper bound of `\label{lemma-L4}` ($s > r / 2$) in `StochLe` form: for $1 \le s < r \le \rho$
with $r < 2 s$, $T \lesssim p^{-(s + 1 - (2 s + 1) / (r + 1))}$. -/
theorem stochLe_crossOriginHitTime_finiteLZeroSet_left_gt_half {r s ρ : ℕ}
    (hs : 1 ≤ s) (hsr : s < r) (hgt : r < 2 * s) (hρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r s 1) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-((s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1)))) := by
  set γ : ℝ := (s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1)
  have hγ_eq : γ = ((r : ℝ) + (s : ℝ) * ((r : ℝ) - 1)) / ((r : ℝ) + 1) := by
    dsimp only [γ]; field_simp; ring
  have hγ_pos : 0 < γ := by
    rw [hγ_eq]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    positivity
  refine stochLe_crossOriginHitTime_of_finiteLSpan_linear (isLowerSet_finiteLZeroSet r s 1)
    (C := 3) (by omega) hγ_pos fun n hn ↦ ?_
  have hnp_top := tendsto_mul_rpow_atTop_of_rpow_isLittleO
    (Eventually.of_forall fun p ↦ Nat.cast_nonneg (n p)) hn
  have hn_top := tendsto_natCast_atTop_of_rpow_isLittleO hγ_pos hn
  refine withHighProb_isBoxSpannedAt_finiteLZeroSet_of_strip hs (by omega) (by omega) hρ hn_top ?_
  rw [tendsto_atTop]; intro B
  filter_upwards [eventually_pos_smallProbFilter,
    hnp_top.eventually_ge_atTop (max B 1),
    hn_top.eventually_ge_atTop (max B 1)] with p hp hnpB hnB
  have h1 : 1 ≤ (n p : ℝ) * (p : ℝ) ^ γ := (le_max_right B 1).trans hnpB
  rw [pow_one]
  by_cases hpr : 1 ≤ (n p : ℝ) * (p : ℝ) ^ r
  · have hps : 1 ≤ (n p : ℝ) * (p : ℝ) ^ s := by
      have hpow : (p : ℝ) ^ r ≤ (p : ℝ) ^ s :=
        pow_le_pow_of_le_one hp.le (unitInterval.le_one p) hsr.le
      exact hpr.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
    rw [min_eq_right hpr, min_eq_right hps, one_pow, mul_one, mul_one]
    exact (le_max_left B 1).trans hnB
  · rw [min_eq_left (le_of_not_ge hpr)]
    by_cases hps : 1 ≤ (n p : ℝ) * (p : ℝ) ^ s
    · rw [min_eq_right hps, one_pow, mul_one]
      have h2γ_ge_r : (r : ℝ) ≤ 2 * γ := by
        rw [hγ_eq, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
        have h1' : (r : ℝ) < 2 * (s : ℝ) := by exact_mod_cast hgt
        have h2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
        nlinarith
      have hpow_ge : ((p : ℝ) ^ γ) ^ 2 ≤ (p : ℝ) ^ r := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ γ), ← Real.rpow_mul hp.le, ← Real.rpow_natCast (p : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by push_cast; linarith)
      have hsq_le : ((n p : ℝ) * (p : ℝ) ^ γ) ^ 2 ≤ (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ r) := by
        calc
          ((n p : ℝ) * (p : ℝ) ^ γ) ^ 2 = (n p : ℝ) ^ 2 * ((p : ℝ) ^ γ) ^ 2 := mul_pow _ _ 2
          _ ≤ (n p : ℝ) ^ 2 * (p : ℝ) ^ r := mul_le_mul_of_nonneg_left hpow_ge (sq_nonneg _)
          _ = (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ r) := by ring
      nlinarith [le_max_left B 1]
    · rw [min_eq_left (le_of_not_ge hps)]
      have hpow_id : ((n p : ℝ) * (p : ℝ) ^ γ) ^ (r + 1) =
          (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ r) * ((n p : ℝ) * (p : ℝ) ^ s) ^ (r - 1) := by
        have hpr_id : ((p : ℝ) ^ γ) ^ (r + 1) = (p : ℝ) ^ r * ((p : ℝ) ^ s) ^ (r - 1) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ γ), ← Real.rpow_mul hp.le,
            ← pow_mul, ← pow_add, ← Real.rpow_natCast (p : ℝ)]
          congr 1
          rw [hγ_eq]
          have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
          have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
          push_cast [hr_sub]
          field_simp [hr1_ne]
        have hnr_id : (n p : ℝ) ^ (r + 1) = (n p : ℝ) * (n p : ℝ) * (n p : ℝ) ^ (r - 1) := by
          have : r + 1 = 1 + 1 + (r - 1) := by omega
          conv_lhs => rw [this, pow_add, pow_add, pow_one]
        rw [mul_pow, hpr_id, hnr_id, mul_pow]; ring
      rw [← hpow_id]
      have hge1 : (n p : ℝ) * (p : ℝ) ^ γ ≤ ((n p : ℝ) * (p : ℝ) ^ γ) ^ (r + 1) :=
        le_self_pow₀ h1 (by omega)
      exact ((le_max_left B 1).trans hnpB).trans hge1

/-- **Lemma `\label{lemma-L4}` upper power ($s > r / 2$)**: For $1 \le s < r \le \rho$ with
$r < 2 s$, `finiteLZeroSet r s 1` has upper power $s + 1 - (2 s + 1) / (r + 1)$. -/
theorem isUpperPower_finiteLZeroSet_left_gt_half {r s ρ : ℕ}
    (hs : 1 ≤ s) (hsr : s < r) (hgt : r < 2 * s) (hρ : r ≤ ρ) :
    IsUpperPower (finiteLZeroSet r s 1) ρ
      ((s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1)) := by
  have hγ_pos : 0 < (s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1) := by
    have heq : (s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1) =
        ((r : ℝ) + (s : ℝ) * ((r : ℝ) - 1)) / ((r : ℝ) + 1) := by field_simp; ring
    rw [heq]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    positivity
  exact isUpperPower_of_stochLe hγ_pos
    (stochLe_crossOriginHitTime_finiteLZeroSet_left_gt_half hs hsr hgt hρ)

end LemmaL4Upper

end Papers.arxiv_2305_04378
