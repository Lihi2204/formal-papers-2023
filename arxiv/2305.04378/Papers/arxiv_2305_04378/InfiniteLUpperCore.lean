module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.ContigIntervals
public import Papers.arxiv_2305_04378.PrelimBounds

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Infinite L-Shaped Young Diagrams: Core Algebra, Deterministic Strip Propagation, and Strip Bounds

Core deterministic and combinatorial infrastructure for the infinite L-shaped zero-set
`infiniteLZeroSet r s₁ s₂` with minimal counts `(0, r)` and `(s₁, s₂)`:

1. **Critical exponent algebra**: `infiniteLGamma r s₁ s₂ = (r * s₁ + s₂) / (1 + s₁)` and
   elementary inequalities (`infiniteLGamma_pos`, `infiniteLGamma_sub_s2`,
   `infiniteLGamma_sub_s2_pos`, `infiniteLGamma_lt_r`).
2. **Deterministic cell-strip propagation**: starting from `s₁` adjacent columns each containing a
   contiguous vertical `r`-block (which fill in time `A * h`), good cells containing contiguous
   vertical `s₂`-blocks transmit occupation horizontally (for `s₁ ≤ ρ`) and vertically across the
   entire `A × (A * h)` box by time `5 * A * h`.
3. **Strip event and composition count**: measurability and complement probability bound for the
   `s₁`-column strip event `infiniteLHasStripEvent`, plus the `4 ^ A` composition bound used for
   good-cell control.

## Main declarations

- `Papers.arxiv_2305_04378.infiniteLGamma`,
  `Papers.arxiv_2305_04378.infiniteLGamma_pos`,
  `Papers.arxiv_2305_04378.infiniteLGamma_sub_s2`,
  `Papers.arxiv_2305_04378.infiniteLGamma_sub_s2_pos`,
  `Papers.arxiv_2305_04378.infiniteLGamma_lt_r`,
  `Papers.arxiv_2305_04378.mem_infiniteLZeroSet_not_iff`,
  `Papers.arxiv_2305_04378.infiniteL_box_occupied_of_strip_and_goodCells`,
  `Papers.arxiv_2305_04378.infiniteLHasStripEvent`,
  `Papers.arxiv_2305_04378.measurableSet_infiniteLHasStripEvent`,
  `Papers.arxiv_2305_04378.probReal_compl_infiniteLHasStripEvent_le`,
  `Papers.arxiv_2305_04378.card_compositions_le_four_pow`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-L-infinite}`, `\label{lemma-L-inf-ub}` (lines 2907–3012).

## Formalization Notes

See `Papers/arxiv_2305_04378/InfiniteLUpper.lean` and `README.md#formalization-notes` for the
missing `s₁ ≤ ρ` horizontal range hypothesis in `\label{lemma-L-inf-ub}` and
`\label{thm-L-infinite}`.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset unitInterval

/-! ### 1. Critical exponent algebra -/

section GammaAlgebra

/-- Critical power $\gamma = \frac{r s_1 + s_2}{1 + s_1}$ for the infinite L-shaped zero-set with
minimal counts $(0, r)$ and $(s_1, s_2)$. -/
noncomputable def infiniteLGamma (r s₁ s₂ : ℕ) : ℝ :=
  ((r * s₁ + s₂ : ℕ) : ℝ) / ((1 + s₁ : ℕ) : ℝ)

theorem infiniteLGamma_def (r s₁ s₂ : ℕ) :
    infiniteLGamma r s₁ s₂ = ((r * s₁ + s₂ : ℕ) : ℝ) / ((1 + s₁ : ℕ) : ℝ) := by rfl

theorem infiniteLGamma_pos {r s₁ s₂ : ℕ} (hs₂ : 1 ≤ s₂) : 0 < infiniteLGamma r s₁ s₂ := by
  rw [infiniteLGamma_def]
  have h1 : (0 : ℝ) < ((r * s₁ + s₂ : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < r * s₁ + s₂ by omega)
  have h2 : (0 : ℝ) < ((1 + s₁ : ℕ) : ℝ) := by exact_mod_cast (show 0 < 1 + s₁ by omega)
  exact div_pos h1 h2

theorem infiniteLGamma_sub_s2 (r s₁ s₂ : ℕ) :
    infiniteLGamma r s₁ s₂ - (s₂ : ℝ) =
      (((r : ℝ) - (s₂ : ℝ)) * (s₁ : ℝ)) / ((1 + s₁ : ℕ) : ℝ) := by
  rw [infiniteLGamma_def]
  have hden : ((1 + s₁ : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hden]; push_cast; ring

theorem infiniteLGamma_sub_s2_pos {r s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂r : s₂ < r) :
    0 < infiniteLGamma r s₁ s₂ - (s₂ : ℝ) := by
  rw [infiniteLGamma_sub_s2]
  have h1 : (0 : ℝ) < (r : ℝ) - (s₂ : ℝ) := by
    have : (s₂ : ℝ) < (r : ℝ) := by exact_mod_cast hs₂r
    linarith
  have h2 : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast hs₁
  have h3 : (0 : ℝ) < ((1 + s₁ : ℕ) : ℝ) := by positivity
  exact div_pos (mul_pos h1 h2) h3

theorem infiniteLGamma_lt_r {r s₁ s₂ : ℕ} (hs₂r : s₂ < r) :
    infiniteLGamma r s₁ s₂ < (r : ℝ) := by
  rw [infiniteLGamma_def, div_lt_iff₀ (by positivity : (0 : ℝ) < ((1 + s₁ : ℕ) : ℝ))]
  have hsr : (s₂ : ℝ) < (r : ℝ) := by exact_mod_cast hs₂r
  push_cast; nlinarith

/-- Characterization of the occupation threshold `(u, v) ∉ infiniteLZeroSet r s₁ s₂`. -/
theorem mem_infiniteLZeroSet_not_iff {r s₁ s₂ : ℕ} {u v : ℕ} :
    (u, v) ∉ infiniteLZeroSet r s₁ s₂ ↔ r ≤ v ∨ (s₁ ≤ u ∧ s₂ ≤ v) := by
  simp only [mem_infiniteLZeroSet, not_and, not_or, not_lt]
  omega

end GammaAlgebra

/-! ### 2. Deterministic column and cell-strip propagation -/

section DeterministicUpper

/-- A contiguous vertical block of `r` sites in column `x` fills the segment `[0, H - 1]`
at speed at least 1 site per step when `r ≤ ρ`. -/
private lemma vert_block_fills_segment {r s₁ s₂ ρ H : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ)
    {ξ₀ : Set (ℤ × ℤ)} {x : ℤ} {y₀ : ℕ} (hy₀ : y₀ + r ≤ H)
    (hblock : ∀ j < r, (x, ((y₀ + j : ℕ) : ℤ)) ∈ ξ₀) :
    ∀ t y : ℕ, y < H → (y₀ : ℤ) - (t : ℤ) ≤ (y : ℤ) → (y : ℤ) < (y₀ + r + t : ℤ) →
      (x, (y : ℤ)) ∈ crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t := by
  intro t
  induction t with
  | zero =>
    intro y _ hlo hhi
    have hmem := hblock (y - y₀) (by omega)
    have heq : ((y₀ + (y - y₀) : ℕ) : ℤ) = (y : ℤ) := by omega
    rw [crossGrowth_zero]; rwa [heq] at hmem
  | succ t ih =>
    intro y hyH hlo hhi
    by_cases hprev : (y₀ : ℤ) - (t : ℤ) ≤ (y : ℤ) ∧ (y : ℤ) < (y₀ + r + t : ℤ)
    · rw [crossGrowth_succ]
      exact subset_crossStep _ ρ _ (ih y hyH hprev.1 hprev.2)
    · rw [crossGrowth_succ, mem_crossStep]; refine Or.inr ?_
      rw [mem_infiniteLZeroSet_not_iff]; left
      by_cases htop : (y : ℤ) = (y₀ + r + t : ℤ)
      · let F : Finset (ℤ × ℤ) := (Finset.range r).image fun j : ℕ ↦
          (x, ((y - r + j : ℕ) : ℤ))
        have hFsub : (F : Set (ℤ × ℤ)) ⊆
            (crossVertNhd ρ (x, (y : ℤ)) : Set (ℤ × ℤ)) ∩
              crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨j, hj, rfl⟩ := hz
          rw [Finset.mem_range] at hj
          refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩),
            ih (y - r + j) (by omega) (by omega) (by omega)⟩
          rw [abs_le]; omega
        have hFcard : #F = r := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
            Finset.card_range]
        rw [crossVertCount_def]
        have hle := Set.ncard_le_ncard hFsub ((crossVertNhd ρ _).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hFcard] at hle
      · have hbot : (y : ℤ) = (y₀ : ℤ) - ((t + 1 : ℕ) : ℤ) := by omega
        let F : Finset (ℤ × ℤ) := (Finset.range r).image fun j : ℕ ↦
          (x, ((y + 1 + j : ℕ) : ℤ))
        have hFsub : (F : Set (ℤ × ℤ)) ⊆
            (crossVertNhd ρ (x, (y : ℤ)) : Set (ℤ × ℤ)) ∩
              crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨j, hj, rfl⟩ := hz
          rw [Finset.mem_range] at hj
          refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩),
            ih (y + 1 + j) (by omega) (by omega) (by omega)⟩
          rw [abs_le]; omega
        have hFcard : #F = r := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h; omega),
            Finset.card_range]
        rw [crossVertCount_def]
        have hle := Set.ncard_le_ncard hFsub ((crossVertNhd ρ _).finite_toSet.inter_of_left _)
        rwa [Set.ncard_coe_finset, hFcard] at hle

/-- If cell `(c, j)` (height `h ≥ r`) is completely occupied at time `t₀`, then every site of cell
`(c, j')` is occupied by time `t₀ + |j' - j| * h`. -/
private lemma cell_vert_spread_exact {r s₁ s₂ ρ h : ℕ} (hr : 1 ≤ r) (hρ : r ≤ ρ) (hhr : r ≤ h)
    {ξ₀ : Set (ℤ × ℤ)} {c : ℤ} {j t₀ : ℕ}
    (hcell : ∀ u < h,
      (c, ((j * h + u : ℕ) : ℤ)) ∈ crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t₀)
    (j' : ℕ) :
    ∀ u < h, (c, ((j' * h + u : ℕ) : ℤ)) ∈
      crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (t₀ + ((j' : ℤ) - (j : ℤ)).natAbs * h) := by
  intro u hu
  by_cases hj : j = j'
  · subst hj; simpa using hcell u hu
  · let d := ((j' : ℤ) - (j : ℤ)).natAbs
    let H := (max j j' + 1) * h
    rw [← crossGrowth_add]
    by_cases hle : j ≤ j'
    · have hd : d = j' - j := by dsimp only [d]; omega
      have hmax_j : j ≤ max j j' := le_max_left j j'
      have hmax_j' : j' ≤ max j j' := le_max_right j j'
      have hy₀ : (j * h + (h - r)) + r ≤ H := by
        dsimp only [H]
        have : j * h + h = (j + 1) * h := by ring
        have : (j + 1) * h ≤ (max j j' + 1) * h := Nat.mul_le_mul_right h (by omega)
        omega
      refine vert_block_fills_segment hr hρ hy₀
        (fun k hk ↦ by
          have hmem := hcell (h - r + k) (by omega)
          have heq : j * h + (h - r) + k = j * h + (h - r + k) := by omega
          rwa [heq])
        (d * h) (j' * h + u) ?_ ?_ ?_
      · dsimp only [H]
        have : (j' + 1) * h ≤ (max j j' + 1) * h := Nat.mul_le_mul_right h (by omega)
        have : j' * h + h = (j' + 1) * h := by ring
        omega
      · have hj1 : j + 1 ≤ j' := by omega
        have h1 : j * h + (h - r) ≤ j' * h + u := by
          have : (j + 1) * h ≤ j' * h := Nat.mul_le_mul_right h hj1
          have : j * h + h = (j + 1) * h := by ring
          omega
        omega
      · have h2 : (j + d) * h = j' * h := by rw [hd, Nat.add_sub_of_le hle]
        have h3 : j * h + (h - r) + r + d * h = (j + d) * h + h := by
          have : h - r + r = h := Nat.sub_add_cancel hhr
          linarith
        omega
    · have hlt : j' < j := Nat.lt_of_not_ge hle
      have hd : d = j - j' := by dsimp only [d]; omega
      have hmax_j : j ≤ max j j' := le_max_left j j'
      have hmax_j' : j' ≤ max j j' := le_max_right j j'
      have hy₀ : j * h + r ≤ H := by
        dsimp only [H]
        have : (j + 1) * h ≤ (max j j' + 1) * h := Nat.mul_le_mul_right h (by omega)
        have : j * h + h = (j + 1) * h := by ring
        omega
      refine vert_block_fills_segment hr hρ hy₀
        (fun k hk ↦ hcell k (lt_of_lt_of_le hk hhr))
        (d * h) (j' * h + u) ?_ ?_ ?_
      · dsimp only [H]
        have : (j' + 1) * h ≤ (max j j' + 1) * h := Nat.mul_le_mul_right h (by omega)
        have : j' * h + h = (j' + 1) * h := by ring
        omega
      · have h1 : j' * h + d * h = j * h := by
          rw [← Nat.add_mul, hd, Nat.add_sub_of_le hlt.le]
        omega
      · have h1 : j' * h + u < j * h := by
          have : (j' + 1) * h ≤ j * h := Nat.mul_le_mul_right h hlt
          have : j' * h + h = (j' + 1) * h := by ring
          omega
        omega

/-- If cell `(c, j)` has a contiguous vertical `s₂`-block in `ξ₀`, and at time `t₀` all `s₁`
adjacent columns `{c + dir * k : 1 ≤ k ≤ s₁}` (with `dir ∈ {1, -1}`) are occupied throughout
cell-row `j`, then cell `(c, j)` is completely occupied by time `t₀ + h`. -/
private lemma good_cell_fills_from_side {r s₁ s₂ ρ h : ℕ} (hs₂ : 1 ≤ s₂) (hs₂ρ : s₂ ≤ ρ)
    (hs₁ρ : s₁ ≤ ρ) {ξ₀ : Set (ℤ × ℤ)} {c : ℤ} {j t₀ : ℕ} {dir : ℤ} (hdir : dir = 1 ∨ dir = -1)
    (hside : ∀ k < s₁, ∀ u < h,
      (c + dir * ((k + 1 : ℕ) : ℤ), ((j * h + u : ℕ) : ℤ)) ∈
        crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t₀)
    (hgood : HasContigIntervalIn (vertLineMap c ((j * h : ℕ) : ℤ)) s₂ h ξ₀) :
    ∀ u < h, (c, ((j * h + u : ℕ) : ℤ)) ∈
      crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (t₀ + h) := by
  rw [hasContigIntervalIn_def] at hgood
  obtain ⟨u₀, hu₀, hblk⟩ := hgood
  have hmain : ∀ t u : ℕ, u < h → (u₀ : ℤ) - (t : ℤ) ≤ (u : ℤ) → (u : ℤ) < (u₀ + s₂ + t : ℤ) →
      (c, ((j * h + u : ℕ) : ℤ)) ∈ crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (t₀ + t) := by
    intro t
    induction t with
    | zero =>
      intro u _ hlo hhi
      have hmem := hblk (u - u₀) (by omega)
      rw [vertLineMap_def] at hmem
      have hmem0 : (c, ((j * h : ℕ) : ℤ) + ((u₀ + (u - u₀) : ℕ) : ℤ)) ∈
          crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ 0 := by
        rwa [crossGrowth_zero]
      have hgrow := crossGrowth_mono_time (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (Nat.zero_le t₀) hmem0
      have heq : ((j * h : ℕ) : ℤ) + ((u₀ + (u - u₀) : ℕ) : ℤ) = ((j * h + u : ℕ) : ℤ) := by
        omega
      rwa [Nat.add_zero, ← heq]
    | succ t ih =>
      intro u huh hlo hhi
      by_cases hprev : (u₀ : ℤ) - (t : ℤ) ≤ (u : ℤ) ∧ (u : ℤ) < (u₀ + s₂ + t : ℤ)
      · rw [← Nat.add_assoc, crossGrowth_succ]
        exact subset_crossStep _ ρ _ (ih u huh hprev.1 hprev.2)
      · rw [← Nat.add_assoc, crossGrowth_succ, mem_crossStep]; refine Or.inr ?_
        rw [mem_infiniteLZeroSet_not_iff]; right
        refine ⟨?_, ?_⟩
        · let Fh : Finset (ℤ × ℤ) := (Finset.range s₁).image fun k : ℕ ↦
            (c + dir * ((k + 1 : ℕ) : ℤ), ((j * h + u : ℕ) : ℤ))
          have hFh_sub : (Fh : Set (ℤ × ℤ)) ⊆
              (crossHorizNhd ρ (c, ((j * h + u : ℕ) : ℤ)) : Set (ℤ × ℤ)) ∩
                crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (t₀ + t) := by
            intro z hz
            rw [Finset.mem_coe, Finset.mem_image] at hz
            obtain ⟨k, hk, rfl⟩ := hz
            rw [Finset.mem_range] at hk
            refine ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨?_, rfl⟩),
              crossGrowth_mono_time _ ρ ξ₀ (Nat.le_add_right t₀ t) (hside k hk u huh)⟩
            rw [add_sub_cancel_left, abs_le]
            rcases hdir with rfl | rfl <;> omega
          have hFh_card : #Fh = s₁ := by
            rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
              injection hab with h1; rcases hdir with rfl | rfl <;> omega), Finset.card_range]
          rw [crossHorizCount_def]
          have hle := Set.ncard_le_ncard hFh_sub ((crossHorizNhd ρ _).finite_toSet.inter_of_left _)
          rwa [Set.ncard_coe_finset, hFh_card] at hle
        · by_cases htop : (u : ℤ) = (u₀ + s₂ + t : ℤ)
          · let Fv : Finset (ℤ × ℤ) := (Finset.range s₂).image fun k : ℕ ↦
              (c, ((j * h + (u - s₂ + k) : ℕ) : ℤ))
            have hFv_sub : (Fv : Set (ℤ × ℤ)) ⊆
                (crossVertNhd ρ (c, ((j * h + u : ℕ) : ℤ)) : Set (ℤ × ℤ)) ∩
                  crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (t₀ + t) := by
              intro z hz
              rw [Finset.mem_coe, Finset.mem_image] at hz
              obtain ⟨k, hk, rfl⟩ := hz
              rw [Finset.mem_range] at hk
              refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩),
                ih (u - s₂ + k) (by omega) (by omega) (by omega)⟩
              rw [abs_le]; omega
            have hFv_card : #Fv = s₂ := by
              rw [Finset.card_image_of_injective _ (fun a b hab ↦ by injection hab; omega),
                Finset.card_range]
            rw [crossVertCount_def]
            have hle := Set.ncard_le_ncard hFv_sub
              ((crossVertNhd ρ _).finite_toSet.inter_of_left _)
            rwa [Set.ncard_coe_finset, hFv_card] at hle
          · have hbot : (u : ℤ) = (u₀ : ℤ) - ((t + 1 : ℕ) : ℤ) := by omega
            let Fv : Finset (ℤ × ℤ) := (Finset.range s₂).image fun k : ℕ ↦
              (c, ((j * h + (u + 1 + k) : ℕ) : ℤ))
            have hFv_sub : (Fv : Set (ℤ × ℤ)) ⊆
                (crossVertNhd ρ (c, ((j * h + u : ℕ) : ℤ)) : Set (ℤ × ℤ)) ∩
                  crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (t₀ + t) := by
              intro z hz
              rw [Finset.mem_coe, Finset.mem_image] at hz
              obtain ⟨k, hk, rfl⟩ := hz
              rw [Finset.mem_range] at hk
              refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩),
                ih (u + 1 + k) (by omega) (by omega) (by omega)⟩
              rw [abs_le]; omega
            have hFv_card : #Fv = s₂ := by
              rw [Finset.card_image_of_injective _ (fun a b hab ↦ by injection hab; omega),
                Finset.card_range]
            rw [crossVertCount_def]
            have hle := Set.ncard_le_ncard hFv_sub
              ((crossVertNhd ρ _).finite_toSet.inter_of_left _)
            rwa [Set.ncard_coe_finset, hFv_card] at hle
  intro u hu
  exact hmain h u hu (by omega) (by omega)

/-- Cell-strip propagation across `m + 1` columns moving away from an initially occupied
`s₁`-column strip in direction `-dir`. -/
private lemma strip_propagates_columns {r s₁ s₂ ρ h T₁ A : ℕ} (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r)
    (hρ : r ≤ ρ) (hs₁ρ : s₁ ≤ ρ) (hhr : r ≤ h) {ξ₀ : Set (ℤ × ℤ)}
    {c₀ : ℤ} {dir : ℤ} (hdir : dir = 1 ∨ dir = -1)
    (hstrip : ∀ k < s₁, ∀ j < A, ∀ u < h,
      (c₀ + dir * ((k + 1 : ℕ) : ℤ), ((j * h + u : ℕ) : ℤ)) ∈
        crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ T₁)
    (m : ℕ) (goodRow : ℕ → ℕ) (hgr_lt : ∀ d ≤ m, goodRow d < A)
    (hgood : ∀ d ≤ m,
      HasContigIntervalIn (vertLineMap (c₀ - dir * (d : ℤ)) ((goodRow d * h : ℕ) : ℤ)) s₂ h ξ₀) :
    let stepTime : ℕ → ℕ := fun d ↦
      T₁ + ((d + 1) + ∑ i ∈ Finset.range d, ((goodRow (i + 1) : ℤ) - (goodRow i : ℤ)).natAbs) * h
    ∀ d ≤ m, ∀ u < h,
      (c₀ - dir * (d : ℤ), ((goodRow d * h + u : ℕ) : ℤ)) ∈
        crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (stepTime d) := by
  have hr : 1 ≤ r := by omega
  have hs₂ρ : s₂ ≤ ρ := by omega
  intro stepTime d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdm
    cases d with
    | zero =>
      have htime : stepTime 0 = T₁ + h := by simp [stepTime]
      rw [htime]
      have h0 := good_cell_fills_from_side hs₂ hs₂ρ hs₁ρ hdir
        (c := c₀) (j := goodRow 0) (t₀ := T₁)
        (fun k hk u hu ↦ hstrip k hk (goodRow 0) (hgr_lt 0 hdm) u hu)
        (by simpa using hgood 0 hdm)
      simpa using h0
    | succ d =>
      let tPrev := stepTime d + ((goodRow (d + 1) : ℤ) - (goodRow d : ℤ)).natAbs * h
      have htime : stepTime (d + 1) = tPrev + h := by
        dsimp only [stepTime, tPrev]
        rw [Finset.sum_range_succ]
        ring
      rw [htime]
      refine good_cell_fills_from_side hs₂ hs₂ρ hs₁ρ hdir
        (c := c₀ - dir * ((d + 1 : ℕ) : ℤ)) (j := goodRow (d + 1)) (t₀ := tPrev)
        ?_ (hgood (d + 1) hdm)
      intro k hk u hu
      by_cases hkd : k ≤ d
      · let e := d - k
        have hed : e ≤ d := Nat.sub_le d k
        have hcoord : c₀ - dir * ((d + 1 : ℕ) : ℤ) + dir * ((k + 1 : ℕ) : ℤ) =
            c₀ - dir * (e : ℤ) := by
          have he_int : ((d + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (e : ℤ) := by omega
          calc
            c₀ - dir * ((d + 1 : ℕ) : ℤ) + dir * ((k + 1 : ℕ) : ℤ)
              = c₀ - dir * (((d + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) := by ring
            _ = c₀ - dir * (e : ℤ) := by rw [he_int]
        rw [hcoord]
        have he_occ := ih e (by omega) (by omega)
        have hspread := cell_vert_spread_exact hr hρ hhr he_occ (goodRow (d + 1)) u hu
        refine crossGrowth_mono_time _ ρ ξ₀ ?_ hspread
        have htri : ∀ a b : ℕ, a ≤ b →
            ((goodRow b : ℤ) - (goodRow a : ℤ)).natAbs ≤
              ∑ i ∈ Finset.Ico a b, ((goodRow (i + 1) : ℤ) - (goodRow i : ℤ)).natAbs := by
          intro a b hab
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; simp
          | succ b ihb =>
            by_cases hab' : a ≤ b
            · rw [Finset.sum_Ico_succ_top hab']
              have hstep : ((goodRow (b + 1) : ℤ) - (goodRow a : ℤ)).natAbs ≤
                  ((goodRow b : ℤ) - (goodRow a : ℤ)).natAbs +
                    ((goodRow (b + 1) : ℤ) - (goodRow b : ℤ)).natAbs := by
                have h1 : (goodRow (b + 1) : ℤ) - (goodRow a : ℤ) =
                    ((goodRow b : ℤ) - (goodRow a : ℤ)) +
                      ((goodRow (b + 1) : ℤ) - (goodRow b : ℤ)) := by ring
                rw [h1]; exact Int.natAbs_add_le _ _
              exact hstep.trans (Nat.add_le_add_right (ihb hab') _)
            · have haeq : a = b + 1 := by omega
              subst haeq; simp
        have hsum_split :
            ∑ i ∈ Finset.range d, ((goodRow (i + 1) : ℤ) - (goodRow i : ℤ)).natAbs =
              (∑ i ∈ Finset.range e, ((goodRow (i + 1) : ℤ) - (goodRow i : ℤ)).natAbs) +
              (∑ i ∈ Finset.Ico e d, ((goodRow (i + 1) : ℤ) - (goodRow i : ℤ)).natAbs) := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            Finset.sum_Ico_consecutive _ (Nat.zero_le e) hed]
        have htri_ed := htri e (d + 1) (by omega)
        rw [Finset.sum_Ico_succ_top hed] at htri_ed
        dsimp only [tPrev, stepTime]
        rw [hsum_split]
        have hle1 : (e + 1) +
            (∑ i ∈ Finset.range e, ((goodRow (i + 1) : ℤ) - (goodRow i : ℤ)).natAbs) +
            ((goodRow (d + 1) : ℤ) - (goodRow e : ℤ)).natAbs ≤
            (d + 1) +
            ((∑ i ∈ Finset.range e, ((goodRow (i + 1) : ℤ) - (goodRow i : ℤ)).natAbs) +
             (∑ i ∈ Finset.Ico e d, ((goodRow (i + 1) : ℤ) - (goodRow i : ℤ)).natAbs)) +
            ((goodRow (d + 1) : ℤ) - (goodRow d : ℤ)).natAbs := by omega
        nlinarith
      · let k' := k - (d + 1)
        have hk' : k' < s₁ := by omega
        have hcoord : c₀ - dir * ((d + 1 : ℕ) : ℤ) + dir * ((k + 1 : ℕ) : ℤ) =
            c₀ + dir * ((k' + 1 : ℕ) : ℤ) := by
          have hk_int : ((k + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ) = ((k' + 1 : ℕ) : ℤ) := by omega
          calc
            c₀ - dir * ((d + 1 : ℕ) : ℤ) + dir * ((k + 1 : ℕ) : ℤ)
              = c₀ + dir * (((k + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ)) := by ring
            _ = c₀ + dir * ((k' + 1 : ℕ) : ℤ) := by rw [hk_int]
        rw [hcoord]
        refine crossGrowth_mono_time _ ρ ξ₀ ?_
          (hstrip k' hk' (goodRow (d + 1)) (hgr_lt (d + 1) hdm) u hu)
        dsimp only [tPrev, stepTime]; omega

/-- Master deterministic occupation theorem: if `[0, A - 1] × [0, A * h - 1]` contains `s₁`
consecutive columns each with a contiguous vertical `r`-block, and every column `c < A` contains a
good cell `goodRow c < A` with `∑ c < A, goodRow c < A`, then the entire box
`[0, A - 1] × [0, A * h - 1]` (in particular `(0, 0)`) is occupied by time `5 * A * h`. -/
theorem infiniteL_box_occupied_of_strip_and_goodCells {r s₁ s₂ ρ A h : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : r ≤ ρ) (hs₁ρ : s₁ ≤ ρ)
    (hhr : r ≤ h) {ξ₀ : Set (ℤ × ℤ)}
    (hstrip : ∃ x₀ : ℕ, x₀ + s₁ ≤ A ∧ ∀ k < s₁,
      HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) r (A * h) ξ₀)
    (hgood : ∃ goodRow : ℕ → ℕ, (∀ c < A, goodRow c < A ∧
      HasContigIntervalIn (vertLineMap (c : ℤ) ((goodRow c * h : ℕ) : ℤ)) s₂ h ξ₀) ∧
      (∑ c ∈ Finset.range A, goodRow c) < A) :
    ∀ x < A, ∀ y < A * h,
      ((x : ℤ), (y : ℤ)) ∈ crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (5 * A * h) := by
  have hr : 1 ≤ r := by omega
  obtain ⟨x₀, hx₀A, hblk⟩ := hstrip
  obtain ⟨goodRow, hgr, hsum⟩ := hgood
  have hS_occ : ∀ k < s₁, ∀ j < A, ∀ u < h,
      (((x₀ + k : ℕ) : ℤ), ((j * h + u : ℕ) : ℤ)) ∈
        crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ (A * h) := by
    intro k hk j hj u hu
    have hbk := hblk k hk
    rw [hasContigIntervalIn_def] at hbk
    obtain ⟨y₀, hy₀, hby⟩ := hbk
    have hjhu_lt : j * h + u < A * h := by
      have h1 : (j + 1) * h ≤ A * h := Nat.mul_le_mul_right h hj
      have h2 : j * h + h = (j + 1) * h := by ring
      omega
    exact vert_block_fills_segment (r := r) (s₁ := s₁) (s₂ := s₂) (ρ := ρ) (H := A * h)
      hr hρ hy₀ (fun i hi ↦ by simpa [vertLineMap_def] using hby i hi) (A * h) (j * h + u)
      hjhu_lt (by omega) (by omega)
  have hdiff_sum : ∀ (f : ℕ → ℕ) (m : ℕ),
      (∑ i ∈ Finset.range m, ((f (i + 1) : ℤ) - (f i : ℤ)).natAbs) ≤
        2 * ∑ i ∈ Finset.range (m + 1), f i := by
    intro f m
    have h1 : ∑ i ∈ Finset.range m, ((f (i + 1) : ℤ) - (f i : ℤ)).natAbs ≤
        ∑ i ∈ Finset.range m, (f (i + 1) + f i) :=
      Finset.sum_le_sum fun i _ ↦ by omega
    have h2 : ∑ i ∈ Finset.range m, f (i + 1) ≤ ∑ i ∈ Finset.range (m + 1), f i := by
      rw [Finset.sum_range_succ']; omega
    have h3 : ∑ i ∈ Finset.range m, f i ≤ ∑ i ∈ Finset.range (m + 1), f i := by
      rw [Finset.sum_range_succ]; omega
    rw [Finset.sum_add_distrib] at h1; omega
  have hdiff_lt : ∀ a b : ℕ, a < A → b < A → ((a : ℤ) - (b : ℤ)).natAbs < A := by
    intro a b ha hb; omega
  intro x hxA y hyH
  have hpos : 0 < h := by omega
  let j := y / h
  let u := y % h
  have hjA : j < A := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have huh : u < h := Nat.mod_lt y hpos
  have hy_eq : j * h + u = y := by
    dsimp only [j, u]; rw [mul_comm]; exact Nat.div_add_mod y h
  rw [← hy_eq]
  by_cases hx_in : x₀ ≤ x ∧ x < x₀ + s₁
  · have hocc := hS_occ (x - x₀) (by omega) j hjA u huh
    have hxeq : x₀ + (x - x₀) = x := by omega
    rw [hxeq] at hocc
    exact crossGrowth_mono_time _ ρ ξ₀ (by nlinarith) hocc
  · by_cases hx_left : x < x₀
    · let gL : ℕ → ℕ := fun d ↦ goodRow (x₀ - 1 - d)
      have hprop := strip_propagates_columns (r := r) (s₁ := s₁) (s₂ := s₂) (ρ := ρ) (h := h)
        (T₁ := A * h) (A := A) hs₂ hs₂r hρ hs₁ρ hhr (c₀ := ((x₀ - 1 : ℕ) : ℤ)) (dir := 1)
        (Or.inl rfl)
        (fun k hk j' hj' u' hu' ↦ by
          have hcoord : ((x₀ - 1 : ℕ) : ℤ) + 1 * ((k + 1 : ℕ) : ℤ) = ((x₀ + k : ℕ) : ℤ) := by
            omega
          rw [hcoord]; exact hS_occ k hk j' hj' u' hu')
        (x₀ - 1) gL
        (fun d hd ↦ (hgr (x₀ - 1 - d) (by omega)).1)
        (fun d hd ↦ by
          have hcoord : ((x₀ - 1 : ℕ) : ℤ) - 1 * (d : ℤ) = ((x₀ - 1 - d : ℕ) : ℤ) := by omega
          rw [hcoord]; exact (hgr (x₀ - 1 - d) (by omega)).2)
      let dx := x₀ - 1 - x
      have hdx : dx ≤ x₀ - 1 := by omega
      have hocc_cell := hprop dx hdx
      have hcoord : ((x₀ - 1 : ℕ) : ℤ) - 1 * (dx : ℤ) = (x : ℤ) := by omega
      rw [hcoord] at hocc_cell
      have hspread := cell_vert_spread_exact hr hρ hhr hocc_cell j u huh
      refine crossGrowth_mono_time _ ρ ξ₀ ?_ hspread
      have hsum_gL : ∑ i ∈ Finset.range (dx + 1), gL i ≤ ∑ c ∈ Finset.range A, goodRow c := by
        have hsub : (Finset.range (dx + 1)).image (fun i ↦ x₀ - 1 - i) ⊆ Finset.range A := by
          intro c hc
          rw [Finset.mem_image] at hc; obtain ⟨i, hi, rfl⟩ := hc
          rw [Finset.mem_range] at hi ⊢; omega
        have hinj : Set.InjOn (fun i ↦ x₀ - 1 - i) (Finset.range (dx + 1) : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          rw [Finset.mem_coe, Finset.mem_range] at ha hb; omega
        calc
          ∑ i ∈ Finset.range (dx + 1), gL i
            = ∑ c ∈ (Finset.range (dx + 1)).image (fun i ↦ x₀ - 1 - i), goodRow c := by
              rw [Finset.sum_image hinj]
          _ ≤ ∑ c ∈ Finset.range A, goodRow c := Finset.sum_le_sum_of_subset hsub
      have hds := hdiff_sum gL dx
      have hjdiff : ((j : ℤ) - (gL dx : ℤ)).natAbs < A :=
        hdiff_lt j (gL dx) hjA (hgr (x₀ - 1 - dx) (by omega)).1
      have htot : (dx + 1) +
          (∑ i ∈ Finset.range dx, ((gL (i + 1) : ℤ) - (gL i : ℤ)).natAbs) +
          ((j : ℤ) - (gL dx : ℤ)).natAbs ≤ 4 * A := by omega
      nlinarith
    · have hx_right : x₀ + s₁ ≤ x := by omega
      let gR : ℕ → ℕ := fun d ↦ goodRow (x₀ + s₁ + d)
      have hprop := strip_propagates_columns (r := r) (s₁ := s₁) (s₂ := s₂) (ρ := ρ) (h := h)
        (T₁ := A * h) (A := A) hs₂ hs₂r hρ hs₁ρ hhr (c₀ := ((x₀ + s₁ : ℕ) : ℤ)) (dir := -1)
        (Or.inr rfl)
        (fun k hk j' hj' u' hu' ↦ by
          have hcoord : ((x₀ + s₁ : ℕ) : ℤ) + (-1) * ((k + 1 : ℕ) : ℤ) =
              ((x₀ + (s₁ - 1 - k) : ℕ) : ℤ) := by omega
          rw [hcoord]; exact hS_occ (s₁ - 1 - k) (by omega) j' hj' u' hu')
        (A - 1 - (x₀ + s₁)) gR
        (fun d hd ↦ (hgr (x₀ + s₁ + d) (by omega)).1)
        (fun d hd ↦ by
          have hcoord : ((x₀ + s₁ : ℕ) : ℤ) - (-1) * (d : ℤ) = ((x₀ + s₁ + d : ℕ) : ℤ) := by
            omega
          rw [hcoord]; exact (hgr (x₀ + s₁ + d) (by omega)).2)
      let dx := x - (x₀ + s₁)
      have hdx : dx ≤ A - 1 - (x₀ + s₁) := by omega
      have hocc_cell := hprop dx hdx
      have hcoord : ((x₀ + s₁ : ℕ) : ℤ) - (-1) * (dx : ℤ) = (x : ℤ) := by omega
      rw [hcoord] at hocc_cell
      have hspread := cell_vert_spread_exact hr hρ hhr hocc_cell j u huh
      refine crossGrowth_mono_time _ ρ ξ₀ ?_ hspread
      have hsum_gR : ∑ i ∈ Finset.range (dx + 1), gR i ≤ ∑ c ∈ Finset.range A, goodRow c := by
        have hsub : (Finset.range (dx + 1)).image (fun i ↦ x₀ + s₁ + i) ⊆ Finset.range A := by
          intro c hc
          rw [Finset.mem_image] at hc; obtain ⟨i, hi, rfl⟩ := hc
          rw [Finset.mem_range] at hi ⊢; omega
        have hinj : Set.InjOn (fun i ↦ x₀ + s₁ + i) (Finset.range (dx + 1) : Set ℕ) := by
          intro a _ b _ hab; dsimp only at hab; omega
        calc
          ∑ i ∈ Finset.range (dx + 1), gR i
            = ∑ c ∈ (Finset.range (dx + 1)).image (fun i ↦ x₀ + s₁ + i), goodRow c := by
              rw [Finset.sum_image hinj]
          _ ≤ ∑ c ∈ Finset.range A, goodRow c := Finset.sum_le_sum_of_subset hsub
      have hds := hdiff_sum gR dx
      have hjdiff : ((j : ℤ) - (gR dx : ℤ)).natAbs < A :=
        hdiff_lt j (gR dx) hjA (hgr (x₀ + s₁ + dx) (by omega)).1
      have htot : (dx + 1) +
          (∑ i ∈ Finset.range dx, ((gR (i + 1) : ℤ) - (gR i : ℤ)).natAbs) +
          ((j : ℤ) - (gR dx : ℤ)).natAbs ≤ 4 * A := by omega
      nlinarith

end DeterministicUpper

/-! ### 3. Strip event probability and composition counting -/

section StripAndCompositions

/-- Event `G₁`: there exist `s₁` neighboring columns in `[0, A - 1]`, each containing a vertical
contiguous `r`-block inside `[0, H - 1]`. -/
def infiniteLHasStripEvent (r s₁ A H : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | ∃ x₀ : ℕ, x₀ + s₁ ≤ A ∧ ∀ k < s₁,
    HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) r H ξ₀}

theorem infiniteLHasStripEvent_def (r s₁ A H : ℕ) :
    infiniteLHasStripEvent r s₁ A H =
      {ξ₀ | ∃ x₀ : ℕ, x₀ + s₁ ≤ A ∧ ∀ k < s₁,
        HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) r H ξ₀} := by rfl

theorem measurableSet_infiniteLHasStripEvent (r s₁ A H : ℕ) :
    MeasurableSet (infiniteLHasStripEvent r s₁ A H) := by
  classical
  have heq : infiniteLHasStripEvent r s₁ A H =
      ⋃ x₀ ∈ (Finset.range (A + 1)).filter (fun x₀ ↦ x₀ + s₁ ≤ A),
        ⋂ k ∈ Finset.range s₁,
          {ξ₀ | HasContigIntervalIn (vertLineMap ((x₀ + k : ℕ) : ℤ) 0) r H ξ₀} := by
    ext ξ₀
    simp only [infiniteLHasStripEvent_def, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_range, Set.mem_iInter, exists_prop]
    exact ⟨fun ⟨x₀, hx, h⟩ ↦ ⟨x₀, ⟨by omega, hx⟩, h⟩, fun ⟨x₀, ⟨_, hx⟩, h⟩ ↦ ⟨x₀, hx, h⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦
    Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_hasContigIntervalIn _ _ _

/-- Complement probability bound for `infiniteLHasStripEvent`: partitioning `[0, A - 1]` into
`⌊A / s₁⌋` disjoint strips of `s₁` columns gives
`P((infiniteLHasStripEvent r s₁ A H)ᶜ) ≤ exp(-⌊A / s₁⌋ * (min(H * p^r, 1) / (4 * r))^s₁)`. -/
theorem probReal_compl_infiniteLHasStripEvent_le {r s₁ A H : ℕ} (hr : 1 ≤ r)
    (hrH : r ≤ H) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (infiniteLHasStripEvent r s₁ A H)ᶜ ≤
      Real.exp (-((A / s₁ : ℕ) : ℝ) * (min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))) ^ s₁) := by
  let m := A / s₁
  let colEv : ℤ → Set (Set (ℤ × ℤ)) := fun c ↦
    {ξ₀ | HasContigIntervalIn (vertLineMap c 0) r H ξ₀}
  let blockEv : ℕ → Set (Set (ℤ × ℤ)) := fun b ↦
    ⋂ k ∈ Finset.range s₁, colEv (((b * s₁ + k : ℕ) : ℤ))
  have hsub : (⋃ b ∈ Finset.range m, blockEv b) ⊆ infiniteLHasStripEvent r s₁ A H := by
    intro ξ₀ hξ
    rw [Set.mem_iUnion₂] at hξ
    obtain ⟨b, hb, hblk⟩ := hξ
    rw [Finset.mem_range] at hb
    rw [infiniteLHasStripEvent_def]
    refine ⟨b * s₁, ?_, fun k hk ↦ ?_⟩
    · have : (b + 1) * s₁ ≤ m * s₁ := Nat.mul_le_mul_right s₁ hb
      have : m * s₁ ≤ A := Nat.div_mul_le_self A s₁
      linarith
    · exact Set.mem_iInter₂.mp hblk k (Finset.mem_range.mpr hk)
  have hcol_prob : ∀ c : ℤ,
      min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ)) ≤
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (colEv c) := fun c ↦
    hasContigIntervalIn_prob_ge hr hrH ((vertLineMap_injective c 0).injOn) p
  have hblk_prob : ∀ b ∈ Finset.range m,
      (min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))) ^ s₁ ≤
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (blockEv b) := by
    intro b _
    have hdisj : (Finset.range s₁ : Set ℕ).PairwiseDisjoint
        (fun k ↦ ({(((b * s₁ + k : ℕ) : ℤ))} : Set ℤ) ×ˢ (Set.univ : Set ℤ)) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩
      rw [Set.mem_singleton_iff] at hx1 hx2; omega
    have hfact := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
      (Finset.range s₁) (A := fun k ↦ colEv (((b * s₁ + k : ℕ) : ℤ))) hdisj
      (fun k _ ↦ measurableSet_hasContigIntervalIn _ _ _)
      (fun k _ ξ₀ ↦ by
        simp only [colEv, Set.mem_ofPred_eq, hasContigIntervalIn_def, vertLineMap_def]
        exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ ⟨h j hj, rfl, trivial⟩⟩,
          fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun j hj ↦ (h j hj).1⟩⟩)
    rw [show blockEv b = ⋂ k ∈ Finset.range s₁, colEv (((b * s₁ + k : ℕ) : ℤ)) from rfl, hfact]
    have hnn : 0 ≤ min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ)) := by
      have : 0 ≤ min ((H : ℝ) * (p : ℝ) ^ r) 1 :=
        le_min (mul_nonneg (Nat.cast_nonneg H) (pow_nonneg (unitInterval.nonneg p) r)) zero_le_one
      positivity
    calc
      (min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))) ^ s₁
        = ∏ _k ∈ Finset.range s₁, (min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range s₁,
            (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (colEv (((b * s₁ + k : ℕ) : ℤ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hnn) (fun k _ ↦ hcol_prob _)
  have hdisj_b : (Finset.range m : Set ℕ).PairwiseDisjoint
      (fun b ↦ ({x : ℤ | ((b * s₁ : ℕ) : ℤ) ≤ x ∧ x < (((b + 1) * s₁ : ℕ) : ℤ)}) ×ˢ
        (Set.univ : Set ℤ)) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨h1a, h1b⟩, _⟩ ⟨⟨h2a, h2b⟩, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b₁ + 1) * s₁ ≤ b₂ * s₁ := Nat.mul_le_mul_right s₁ hlt
      omega
    · have : (b₂ + 1) * s₁ ≤ b₁ * s₁ := Nat.mul_le_mul_right s₁ hgt
      omega
  have hm_blk : ∀ b ∈ Finset.range m, MeasurableSet (blockEv b)ᶜ := fun b _ ↦
    (Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_hasContigIntervalIn _ _ _).compl
  have hdep_blk : ∀ b ∈ Finset.range m, ∀ ξ₀ : Set (ℤ × ℤ),
      ξ₀ ∈ (blockEv b)ᶜ ↔
        ξ₀ ∩ (({x : ℤ | ((b * s₁ : ℕ) : ℤ) ≤ x ∧ x < (((b + 1) * s₁ : ℕ) : ℤ)}) ×ˢ
          (Set.univ : Set ℤ)) ∈ (blockEv b)ᶜ := by
    intro b _ ξ₀
    refine not_congr ?_
    simp only [blockEv, colEv, Set.mem_iInter, Set.mem_ofPred_eq, hasContigIntervalIn_def,
      vertLineMap_def]
    refine forall₂_congr fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
    have hrange : ((b * s₁ : ℕ) : ℤ) ≤ ((b * s₁ + k : ℕ) : ℤ) ∧
        ((b * s₁ + k : ℕ) : ℤ) < (((b + 1) * s₁ : ℕ) : ℤ) := by
      have : (b + 1) * s₁ = b * s₁ + s₁ := by ring
      omega
    exact ⟨fun h ↦ ⟨h, hrange, trivial⟩, fun h ↦ h.1⟩
  have hcompl_eq : (⋃ b ∈ Finset.range m, blockEv b)ᶜ = ⋂ b ∈ Finset.range m, (blockEv b)ᶜ := by
    simp only [Set.compl_iUnion]
  have hprod_compl := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range m) (A := fun b ↦ (blockEv b)ᶜ) hdisj_b hm_blk hdep_blk
  let q := (min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))) ^ s₁
  have hq1 : q ≤ 1 := by
    have hle1 : min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ)) ≤ 1 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      calc
        min ((H : ℝ) * (p : ℝ) ^ r) 1 / (4 * (r : ℝ))
          ≤ 1 / (4 * (r : ℝ)) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact pow_le_one₀ (by
      have : 0 ≤ min ((H : ℝ) * (p : ℝ) ^ r) 1 :=
        le_min (mul_nonneg (Nat.cast_nonneg H) (pow_nonneg (unitInterval.nonneg p) r)) zero_le_one
      positivity) hle1
  have hle_prod :
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (infiniteLHasStripEvent r s₁ A H)ᶜ ≤
        (1 - q) ^ m := by
    calc
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (infiniteLHasStripEvent r s₁ A H)ᶜ
        ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ b ∈ Finset.range m, blockEv b)ᶜ :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.compl_subset_compl.mpr hsub))
      _ = ∏ b ∈ Finset.range m, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (blockEv b)ᶜ := by
          rw [hcompl_eq, hprod_compl]
      _ ≤ ∏ _b ∈ Finset.range m, (1 - q) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun b hb ↦ ?_
          rw [probReal_compl_eq_one_sub
            (Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_hasContigIntervalIn _ _ _)]
          linarith [hblk_prob b hb]
      _ = (1 - q) ^ m := by rw [Finset.prod_const, Finset.card_range]
  have hexp : (1 - q) ^ m ≤ Real.exp (-(m : ℝ) * q) := by
    calc
      (1 - q) ^ m ≤ (Real.exp (-q)) ^ m :=
        pow_le_pow_left₀ (sub_nonneg.mpr hq1) (Real.one_sub_le_exp_neg q) m
      _ = Real.exp ((m : ℝ) * (-q)) := (Real.exp_nat_mul (-q) m).symm
      _ = Real.exp (-(m : ℝ) * q) := by ring_nf
  exact hle_prod.trans hexp

/-- Number of compositions `k : Fin A → ℕ` with `∑ c, k c = A` is at most `4 ^ A`. -/
theorem card_compositions_le_four_pow (A : ℕ) :
    #((Fintype.piFinset fun _ : Fin A ↦ Finset.range (A + 1)).filter
      (fun k : Fin A → ℕ ↦ ∑ c : Fin A, k c = A)) ≤ 4 ^ A := by
  classical
  let S := (Fintype.piFinset fun _ : Fin A ↦ Finset.range (A + 1)).filter
    (fun k : Fin A → ℕ ↦ ∑ c : Fin A, k c = A)
  let φ : (Fin A → ℕ) → Finset (Fin (2 * A)) := fun k ↦
    Finset.univ.filter fun x : Fin (2 * A) ↦
      ∃ c : Fin A, (∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c), k i) + c.1 = x.1
  have hinj : Set.InjOn φ (S : Set (Fin A → ℕ)) := by
    intro k₁ hk₁ k₂ hk₂ hφ
    rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    have hsum1 := hk₁.2
    have hsum2 := hk₂.2
    let p : (Fin A → ℕ) → Fin A → ℕ := fun k c ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c), k i) + c.1
    have hp_lt : ∀ k ∈ S, ∀ c : Fin A, p k c < 2 * A := fun k hk c ↦ by
      rw [Finset.mem_filter] at hk
      have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c), k i ≤ ∑ i : Fin A, k i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      dsimp only [p]
      have := c.2; have := hk.2; omega
    have hp_strict : ∀ k, StrictMono (p k) := fun k a b hab ↦ by
      dsimp only [p]
      have hsub : Finset.univ.filter (fun i : Fin A ↦ i < a) ⊆
          Finset.univ.filter (fun i : Fin A ↦ i < b) :=
        fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans hab
      have hle := Finset.sum_le_sum_of_subset hsub (f := k)
      have : a.1 < b.1 := hab
      omega
    have himg : ∀ k ∈ S, (φ k).image Fin.val = Finset.univ.image (p k) := fun k hk ↦ by
      ext m
      simp only [Finset.mem_image, φ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨c, hc⟩, rfl⟩; exact ⟨c, hc⟩
      · rintro ⟨c, rfl⟩; exact ⟨⟨p k c, hp_lt k hk c⟩, ⟨c, rfl⟩, rfl⟩
    have hset_eq : Finset.univ.image (p k₁) = Finset.univ.image (p k₂) := by
      rw [← himg k₁ (Finset.mem_filter.mpr hk₁), ← himg k₂ (Finset.mem_filter.mpr hk₂), hφ]
    have hp_eq : ∀ c : Fin A, p k₁ c = p k₂ c := by
      have hstrong : ∀ n (hn : n < A), p k₁ ⟨n, hn⟩ = p k₂ ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn
          have hmem1 : p k₁ ⟨n, hn⟩ ∈ Finset.univ.image (p k₂) :=
            hset_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hmem2 : p k₂ ⟨n, hn⟩ ∈ Finset.univ.image (p k₁) :=
            hset_eq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
          obtain ⟨c₂, _, hc₂⟩ := Finset.mem_image.mp hmem1
          obtain ⟨c₁, _, hc₁⟩ := Finset.mem_image.mp hmem2
          have hle1 : n ≤ c₂.1 := by
            by_contra hlt; push Not at hlt
            have heq := ih c₂.1 hlt c₂.2
            simp only [Fin.eta] at heq
            have hst := hp_strict k₁ (show c₂ < ⟨n, hn⟩ from hlt)
            omega
          have hle2 : n ≤ c₁.1 := by
            by_contra hlt; push Not at hlt
            have heq := ih c₁.1 hlt c₁.2
            simp only [Fin.eta] at heq
            have hst := hp_strict k₂ (show c₁ < ⟨n, hn⟩ from hlt)
            omega
          have hge1 : p k₂ ⟨n, hn⟩ ≤ p k₂ c₂ := (hp_strict k₂).monotone hle1
          have hge2 : p k₁ ⟨n, hn⟩ ≤ p k₁ c₁ := (hp_strict k₁).monotone hle2
          omega
      exact fun c ↦ hstrong c.1 c.2
    have hpref : ∀ c : Fin A,
        ∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c), k₁ i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c), k₂ i := fun c ↦ by
      have := hp_eq c; dsimp only [p] at this; omega
    funext c
    by_cases hlast : c.1 + 1 < A
    · let c' : Fin A := ⟨c.1 + 1, hlast⟩
      have hsplit : ∀ k : Fin A → ℕ,
          ∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c'), k i =
            (∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c), k i) + k c := fun k ↦ by
        have hins : Finset.univ.filter (fun i : Fin A ↦ i < c') =
            insert c (Finset.univ.filter (fun i : Fin A ↦ i < c)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.ext_iff, c']; omega
        rw [hins, Finset.sum_insert (by simp), add_comm]
      have h1 := hpref c'; rw [hsplit k₁, hsplit k₂, hpref c] at h1; omega
    · have htop : Finset.univ = insert c (Finset.univ.filter (fun i : Fin A ↦ i < c)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.lt_def, Fin.ext_iff, true_iff]
        have := i.2; omega
      have h1 : ∑ i : Fin A, k₁ i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c), k₁ i) + k₁ c := by
        conv_lhs => rw [htop]
        rw [Finset.sum_insert (by simp), add_comm]
      have h2 : ∑ i : Fin A, k₂ i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin A ↦ i < c), k₂ i) + k₂ c := by
        conv_lhs => rw [htop]
        rw [Finset.sum_insert (by simp), add_comm]
      rw [h1, hpref c] at hsum1
      rw [h2] at hsum2
      omega
  calc
    #S = #(S.image φ) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ : Finset (Fin (2 * A))).powerset :=
        Finset.card_le_card fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
    _ = 2 ^ (2 * A) := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    _ = 4 ^ A := by rw [pow_mul]; norm_num

end StripAndCompositions

end Papers.arxiv_2305_04378
