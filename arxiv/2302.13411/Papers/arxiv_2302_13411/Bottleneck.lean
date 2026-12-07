module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena,
   and Kitti Varga, "Newton-type algorithms for inverse optimization I: weighted bottleneck Hamming
   distance and $\ell_\infty$-norm objectives", arXiv:2302.13411 (v2),
   https://arxiv.org/abs/2302.13411v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13411.Defs
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Bottleneck Hamming Distance Structural Theory

Formalization of Sections 2.1–2.2 of Bérczi, Mendoza-Cadena, and Varga (`arXiv:2302.13411v2`),
covering optimal special-form deviation vectors `p_{[δ|ℓ,u|w]}`, monotonicity and support of
feasible thresholds, and the feasibility characterization at `w_max` (see `BottleneckAlgo` for
Algorithm 1, Corollary 5, Section 4 integrality, and counterexamples).

## Main declarations

- `Papers.arxiv_2302_13411.bottleneckBoundM`: constant `m` bounding the finite cost gap when
  `u(s) = +∞` or `ℓ(s) = -∞`, together with the box-safe variant
  `Papers.arxiv_2302_13411.bottleneckBoundMExtended` handling coordinates with `ℓ(s) > m` when
  `u(s) = +∞` (or `u(s) < -m` when `ℓ(s) = -∞`).
- `Papers.arxiv_2302_13411.bottleneckDevOf`, `Papers.arxiv_2302_13411.bottleneckDev`:
  special-form deviation vector `p_{[δ|ℓ,u|w]}`.
- `Papers.arxiv_2302_13411.bottleneckDev_isBottleneckOptimal`: Lemma 1
  (`lem:inv_min_cost_bottleneck_delta`), with the repaired box-safe threshold
  `m' = bottleneckBoundMExtended`.
- `Papers.arxiv_2302_13411.bottleneckDev_exists_weight_or_zero` and
  `Papers.arxiv_2302_13411.bottleneckDev_feasible_of_le`: Lemma 2
  (`lem:inv_min_cost_bottleneck_observation_on_delta`), including the zero-threshold edge case
  (`δ < min_s w(s)`).
- `Papers.arxiv_2302_13411.maxWeight`, `Papers.arxiv_2302_13411.maxWeight_eq_sup'`,
  `Papers.arxiv_2302_13411.bottleneck_feasible_iff_maxWeight`: Lemma 3
  (`lem:inv_min_cost_bottleneck_n&s_cond_for_infeas`) characterizing feasibility via
  `p_{[w_max|ℓ,u|w]}`.

## Source correspondence

- `main_part_1.tex` Sections 2.1–2.2 (`\label{sec:spec_ham}`, lines 183–317).

## Formalization Notes

See `README.md#formalization-notes` (Items 1–2) and `BottleneckAlgo.lean` for the
corresponding `Fin 2` counterexamples.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2302_13411

section BottleneckBasic

variable {S : Type*}

/-- Worst-case cost gap term associated with a subset `F : Finset S` relative to `F*`:
`c(F*) - c(F) - ∑_{s ∈ F* \ F, u(s) < 0} u(s) + ∑_{s ∈ F \ F*, ℓ(s) > 0} ℓ(s)`. -/
noncomputable def bottleneckGapTerm (F_star : Finset S) (c : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (F : Finset S) : ℝ := by
  classical
  exact setCost c F_star - setCost c F
    - ∑ s ∈ (F_star \ F).filter (fun s ↦ u s < (0 : ℝ)), withTopVal (u s)
    + ∑ s ∈ (F \ F_star).filter (fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s), withBotVal (ℓ s)

/-- Definitional formula for `bottleneckGapTerm`. -/
theorem bottleneckGapTerm_def (F_star : Finset S) (c : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (F : Finset S) :
    bottleneckGapTerm F_star c ℓ u F =
      by
        classical
        exact setCost c F_star - setCost c F
          - ∑ s ∈ (F_star \ F).filter (fun s ↦ u s < (0 : ℝ)), withTopVal (u s)
          + ∑ s ∈ (F \ F_star).filter (fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s),
              withBotVal (ℓ s) := rfl

/-- Nonnegative bound `m = max ({0} ∪ {bottleneckGapTerm F_star c ℓ u F | F ∈ ℱ})` dominating the
worst-case cost gap over `ℱ`. -/
noncomputable def bottleneckBoundM (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : ℝ := by
  classical
  exact (insert (0 : ℝ) (ℱ.image (bottleneckGapTerm F_star c ℓ u))).sup'
    (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `bottleneckBoundM`. -/
theorem bottleneckBoundM_def (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    bottleneckBoundM ℱ F_star c ℓ u =
      by
        classical
        exact (insert (0 : ℝ) (ℱ.image (bottleneckGapTerm F_star c ℓ u))).sup'
          (Finset.insert_nonempty 0 _) id := rfl

/-- `bottleneckBoundM` is nonnegative. -/
theorem bottleneckBoundM_nonneg (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    0 ≤ bottleneckBoundM ℱ F_star c ℓ u := by
  classical
  rw [bottleneckBoundM_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- Every `F ∈ ℱ` satisfies `bottleneckGapTerm F_star c ℓ u F ≤ bottleneckBoundM ℱ F_star c ℓ u`. -/
theorem bottleneckGapTerm_le_bottleneckBoundM {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {F : Finset S} (hF : F ∈ ℱ) :
    bottleneckGapTerm F_star c ℓ u F ≤ bottleneckBoundM ℱ F_star c ℓ u := by
  classical
  rw [bottleneckBoundM_def]
  exact Finset.le_sup' (f := id)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (bottleneckGapTerm F_star c ℓ u) hF))

/-- Special-form deviation vector `p_{[δ|ℓ,u|w]}` for the weighted bottleneck Hamming distance
objective, parameterized by an infinite-bound replacement constant `m : ℝ`. -/
noncomputable def bottleneckDevOf (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (m δ : ℝ) : S → ℝ := fun s ↦ by
  classical
  exact if w s ≤ δ then
    if s ∈ F_star then
      match u s with
      | ⊤ => m
      | (b : ℝ) => b
    else
      match ℓ s with
      | ⊥ => -m
      | (a : ℝ) => a
  else 0

/-- Definitional formula for `bottleneckDevOf`. -/
theorem bottleneckDevOf_def (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (m δ : ℝ) (s : S) :
    bottleneckDevOf F_star w ℓ u m δ s =
      by
        classical
        exact if w s ≤ δ then
          if s ∈ F_star then
            match u s with
            | ⊤ => m
            | (b : ℝ) => b
          else
            match ℓ s with
            | ⊥ => -m
            | (a : ℝ) => a
        else 0 := rfl

/-- Special-form deviation vector `p_{[δ|ℓ,u|w]}` using the unextended bound
`m = bottleneckBoundM ℱ F_star c ℓ u`. -/
noncomputable def bottleneckDevRaw (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (δ : ℝ) : S → ℝ :=
  bottleneckDevOf F_star w ℓ u (bottleneckBoundM ℱ F_star c ℓ u) δ

/-- Definitional formula for `bottleneckDevRaw`. -/
theorem bottleneckDevRaw_def (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (δ : ℝ) :
    bottleneckDevRaw ℱ F_star c w ℓ u δ =
      bottleneckDevOf F_star w ℓ u (bottleneckBoundM ℱ F_star c ℓ u) δ := rfl

/-- Helper: `bottleneckDevOf` is box-feasible when bounds are ordered, `0` is feasible off
`{w ≤ δ}`, and `m` dominates finite opposite bounds on infinite-bound coordinates. -/
theorem bottleneckDevOf_isWithinBounds {F_star : Finset S} {w : S → ℝ} {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} {m δ : ℝ}
    (hord : BoundsOrdered ℓ u)
    (hzero : ∀ s, δ < w s → ℓ s ≤ ((0 : ℝ) : WithBot ℝ) ∧ ((0 : ℝ) : WithTop ℝ) ≤ u s)
    (hm_u : ∀ s ∈ F_star, w s ≤ δ → u s = ⊤ → ℓ s ≤ (m : WithBot ℝ))
    (hm_l : ∀ s, s ∉ F_star → w s ≤ δ → ℓ s = ⊥ → ((-m : ℝ) : WithTop ℝ) ≤ u s) :
    IsWithinBounds ℓ u (bottleneckDevOf F_star w ℓ u m δ) := by
  classical
  intro s
  rw [bottleneckDevOf_def]
  split_ifs with hw hs
  · cases hu : u s with
    | top => exact ⟨hm_u s hs hw hu, le_top⟩
    | coe b =>
      refine ⟨?_, le_rfl⟩
      cases hℓ : ℓ s with
      | bot => exact bot_le
      | coe a =>
        have hle := hord s a hℓ
        rw [hu] at hle
        exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mp hle)
  · cases hℓ : ℓ s with
    | bot => exact ⟨bot_le, hm_l s hs hw hℓ⟩
    | coe a =>
      exact ⟨le_rfl, hord s a hℓ⟩
  · push Not at hw
    exact hzero s hw

/-- Pointwise bound: for `s ∈ F*` and `w s ≤ δ` with `u s ≠ ⊤`, `p s ≤ bottleneckDevOf ... s` for
any box-feasible `p`. -/
private lemma le_bottleneckDevOf_of_mem_of_ne_top {F_star : Finset S} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {m δ : ℝ} {p : S → ℝ}
    (hp : IsWithinBounds ℓ u p) {s : S} (hs : s ∈ F_star) (hw : w s ≤ δ) (hu : u s ≠ ⊤) :
    p s ≤ bottleneckDevOf F_star w ℓ u m δ s := by
  classical
  rw [bottleneckDevOf_def]
  simp only [hw, hs, ↓reduceIte]
  cases h : u s with
  | top => exact (hu h).elim
  | coe b =>
    have := (hp s).2
    rw [h] at this
    exact WithTop.coe_le_coe.mp this

/-- Pointwise bound: for `s ∉ F*` and `w s ≤ δ` with `ℓ s ≠ ⊥`, `bottleneckDevOf ... s ≤ p s` for
any box-feasible `p`. -/
private lemma bottleneckDevOf_le_of_notMem_of_ne_bot {F_star : Finset S} {w : S → ℝ}
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {m δ : ℝ} {p : S → ℝ}
    (hp : IsWithinBounds ℓ u p) {s : S} (hs : s ∉ F_star) (hw : w s ≤ δ) (hℓ : ℓ s ≠ ⊥) :
    bottleneckDevOf F_star w ℓ u m δ s ≤ p s := by
  classical
  rw [bottleneckDevOf_def]
  simp only [hw, hs, ↓reduceIte]
  cases h : ℓ s with
  | bot => exact (hℓ h).elim
  | coe a =>
    have := (hp s).1
    rw [h] at this
    exact WithBot.coe_le_coe.mp this

/-- Monotonicity of feasibility in the threshold `δ` for `bottleneckDevOf`: if
`bottleneckDevOf F_star w ℓ u m δ` is feasible with `m ≥ 0` and `m` satisfies the box-compatibility
conditions up to `δ'`, then `bottleneckDevOf F_star w ℓ u m δ'` is also feasible for every
`δ' ≥ δ`. -/
theorem bottleneckDevOf_feasible_of_le {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {m δ δ' : ℝ}
    (hm0 : 0 ≤ m)
    (hfeas : IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDevOf F_star w ℓ u m δ))
    (hle : δ ≤ δ')
    (hm_u : ∀ s ∈ F_star, w s ≤ δ' → u s = ⊤ → ℓ s ≤ (m : WithBot ℝ))
    (hm_l : ∀ s, s ∉ F_star → w s ≤ δ' → ℓ s = ⊥ → ((-m : ℝ) : WithTop ℝ) ≤ u s) :
    IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDevOf F_star w ℓ u m δ') := by
  classical
  have hord : BoundsOrdered ℓ u :=
    boundsOrdered_iff_exists_isWithinBounds.mpr ⟨_, hfeas.2⟩
  have hzero_δ : ∀ s, δ < w s → ℓ s ≤ ((0 : ℝ) : WithBot ℝ) ∧ ((0 : ℝ) : WithTop ℝ) ≤ u s := by
    intro s hs
    have h0 : bottleneckDevOf F_star w ℓ u m δ s = 0 := by
      rw [bottleneckDevOf_def]
      simp [not_le.mpr hs]
    have ⟨hℓ, hu⟩ := hfeas.2 s
    rw [h0] at hℓ hu
    exact ⟨hℓ, hu⟩
  refine ⟨⟨hfeas.1.1, fun F hF ↦ ?_⟩, ?_⟩
  · rw [← sub_nonpos, setCost_sub_diff]
    have hge : setCost (bottleneckDevOf F_star w ℓ u m δ) (F_star \ F) ≤
        setCost (bottleneckDevOf F_star w ℓ u m δ') (F_star \ F) := by
      rw [setCost_def, setCost_def]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsF : s ∈ F_star := (Finset.mem_sdiff.mp hs).1
      rw [bottleneckDevOf_def, bottleneckDevOf_def]
      by_cases hw1 : w s ≤ δ
      · simp [hw1, hw1.trans hle]
      · simp only [hw1, ↓reduceIte]
        by_cases hw2 : w s ≤ δ'
        · simp only [hw2, hsF, ↓reduceIte]
          cases hu : u s with
          | top => exact hm0
          | coe b =>
            have h0u := (hzero_δ s (lt_of_not_ge hw1)).2
            rw [hu] at h0u
            exact WithTop.coe_le_coe.mp h0u
        · simp [hw2]
    have hle_diff : setCost (bottleneckDevOf F_star w ℓ u m δ') (F \ F_star) ≤
        setCost (bottleneckDevOf F_star w ℓ u m δ) (F \ F_star) := by
      rw [setCost_def, setCost_def]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hsF : s ∉ F_star := (Finset.mem_sdiff.mp hs).2
      rw [bottleneckDevOf_def, bottleneckDevOf_def]
      by_cases hw1 : w s ≤ δ
      · simp [hw1, hw1.trans hle]
      · simp only [hw1, ↓reduceIte]
        by_cases hw2 : w s ≤ δ'
        · simp only [hw2, hsF, ↓reduceIte]
          cases hℓ : ℓ s with
          | bot => linarith
          | coe a =>
            have hℓ0 := (hzero_δ s (lt_of_not_ge hw1)).1
            rw [hℓ] at hℓ0
            exact WithBot.coe_le_coe.mp hℓ0
        · simp [hw2]
    have hδ_le : setCost (c - bottleneckDevOf F_star w ℓ u m δ) F_star -
        setCost (c - bottleneckDevOf F_star w ℓ u m δ) F ≤ 0 :=
      sub_nonpos.mpr (hfeas.1.2 F hF)
    rw [setCost_sub_diff] at hδ_le
    linarith
  · refine bottleneckDevOf_isWithinBounds hord ?_ hm_u hm_l
    intro s hs
    exact hzero_δ s (lt_of_le_of_lt hle hs)

end BottleneckBasic

section BottleneckSetup

variable {S : Type*} [Fintype S]

/-- Box-safe extension of `bottleneckBoundM`: takes the maximum of `bottleneckBoundM` together with
all finite `ℓ(s)` (for `s ∈ F*` with `u(s) = +∞`) and `-u(s)` (for `s ∉ F*` with `ℓ(s) = -∞`),
ensuring `ℓ(s) ≤ m` on `s ∈ F*, u(s) = +∞` and `-m ≤ u(s)` on `s ∉ F*, ℓ(s) = -∞`. -/
noncomputable def bottleneckBoundMExtended (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : ℝ := by
  classical
  let s1 : Finset ℝ :=
    (F_star.filter fun s ↦ u s = ⊤).image fun s ↦ withBotVal (ℓ s)
  let s2 : Finset ℝ :=
    ((Finset.univ \ F_star).filter fun s ↦ ℓ s = ⊥).image fun s ↦ -withTopVal (u s)
  exact (insert (bottleneckBoundM ℱ F_star c ℓ u) (s1 ∪ s2)).sup'
    (Finset.insert_nonempty _ _) id

/-- Definitional formula for `bottleneckBoundMExtended`. -/
theorem bottleneckBoundMExtended_def (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    bottleneckBoundMExtended ℱ F_star c ℓ u =
      by
        classical
        let s1 : Finset ℝ :=
          (F_star.filter fun s ↦ u s = ⊤).image fun s ↦ withBotVal (ℓ s)
        let s2 : Finset ℝ :=
          ((Finset.univ \ F_star).filter fun s ↦ ℓ s = ⊥).image fun s ↦ -withTopVal (u s)
        exact (insert (bottleneckBoundM ℱ F_star c ℓ u) (s1 ∪ s2)).sup'
          (Finset.insert_nonempty _ _) id := rfl

/-- `bottleneckBoundM ≤ bottleneckBoundMExtended`. -/
theorem bottleneckBoundM_le_extended (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    bottleneckBoundM ℱ F_star c ℓ u ≤ bottleneckBoundMExtended ℱ F_star c ℓ u := by
  classical
  rw [bottleneckBoundMExtended_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self _ _)

/-- `0 ≤ bottleneckBoundMExtended`. -/
theorem bottleneckBoundMExtended_nonneg (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    0 ≤ bottleneckBoundMExtended ℱ F_star c ℓ u :=
  (bottleneckBoundM_nonneg ℱ F_star c ℓ u).trans (bottleneckBoundM_le_extended ℱ F_star c ℓ u)

/-- For `s ∈ F*` with `u s = ⊤`, `ℓ s ≤ bottleneckBoundMExtended`. -/
theorem le_bottleneckBoundMExtended_of_top (ℱ : Finset (Finset S)) (F_star : Finset S) (c : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) {s : S} (hs : s ∈ F_star) (hu : u s = ⊤) :
    ℓ s ≤ (bottleneckBoundMExtended ℱ F_star c ℓ u : WithBot ℝ) := by
  classical
  cases hℓ : ℓ s with
  | bot => exact bot_le
  | coe a =>
    rw [WithBot.coe_le_coe, bottleneckBoundMExtended_def]
    have hmem : a ∈ (F_star.filter fun s ↦ u s = ⊤).image fun s ↦ withBotVal (ℓ s) := by
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hu⟩, ?_⟩
      simp [hℓ]
    exact Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))

/-- For `s ∉ F*` with `ℓ s = ⊥`, `-bottleneckBoundMExtended ≤ u s`. -/
theorem neg_bottleneckBoundMExtended_le_of_bot (ℱ : Finset (Finset S)) (F_star : Finset S)
    (c : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) {s : S} (hs : s ∉ F_star)
    (hℓ : ℓ s = ⊥) :
    ((-bottleneckBoundMExtended ℱ F_star c ℓ u : ℝ) : WithTop ℝ) ≤ u s := by
  classical
  cases hu : u s with
  | top => exact le_top
  | coe b =>
    rw [WithTop.coe_le_coe, neg_le]
    rw [bottleneckBoundMExtended_def]
    have hmem : -b ∈ ((Finset.univ \ F_star).filter fun s ↦ ℓ s = ⊥).image
        fun s ↦ -withTopVal (u s) := by
      refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩, hℓ⟩, ?_⟩
      simp [hu]
    exact Finset.le_sup' (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))

/-- The box-safe special-form deviation vector `p_{[δ|ℓ,u|w]}` using `m = bottleneckBoundMExtended`.
Whenever `ℓ s ≤ m` on `s ∈ F*, u s = ⊤` and `-m ≤ u s` on `s ∉ F*, ℓ s = ⊥`, this coincides
pointwise with `bottleneckDevRaw`. -/
noncomputable def bottleneckDev (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (δ : ℝ) : S → ℝ :=
  bottleneckDevOf F_star w ℓ u (bottleneckBoundMExtended ℱ F_star c ℓ u) δ

/-- Definitional formula for `bottleneckDev`. -/
theorem bottleneckDev_def (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (δ : ℝ) :
    bottleneckDev ℱ F_star c w ℓ u δ =
      bottleneckDevOf F_star w ℓ u (bottleneckBoundMExtended ℱ F_star c ℓ u) δ := rfl

/-- `bottleneckHamming w (bottleneckDevOf ... m δ) ≤ δ` whenever `0 ≤ δ`. -/
theorem bottleneckHamming_bottleneckDevOf_le (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (m : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    bottleneckHamming w (bottleneckDevOf F_star w ℓ u m δ) ≤ δ := by
  rw [bottleneckHamming_le_iff]
  refine ⟨hδ, fun s hs ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hzero : bottleneckDevOf F_star w ℓ u m δ s = 0 := by
    classical
    rw [bottleneckDevOf_def]
    simp [not_le.mpr hlt]
  exact hs hzero

/-- `bottleneckHamming w (bottleneckDev ... δ) ≤ δ` for `0 ≤ δ`. -/
theorem bottleneckHamming_bottleneckDev_le (ℱ : Finset (Finset S)) (F_star : Finset S)
    (c w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    bottleneckHamming w (bottleneckDev ℱ F_star c w ℓ u δ) ≤ δ :=
  bottleneckHamming_bottleneckDevOf_le F_star w ℓ u _ hδ

/-- Core optimality inequality for `bottleneckDevOf F_star w ℓ u m δ` given any feasible deviation
`p` with `bottleneckHamming w p ≤ δ` and any `m ≥ bottleneckBoundM ℱ F_star c ℓ u`. -/
theorem bottleneckDevOf_isMinCostSolution {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {m δ : ℝ} {p : S → ℝ}
    (hp : IsFeasibleDeviation ℱ F_star c ℓ u p)
    (hδ : bottleneckHamming w p ≤ δ)
    (hm : bottleneckBoundM ℱ F_star c ℓ u ≤ m) :
    IsMinCostSolution ℱ F_star (c - bottleneckDevOf F_star w ℓ u m δ) := by
  classical
  have hm0 : 0 ≤ m := (bottleneckBoundM_nonneg ℱ F_star c ℓ u).trans hm
  refine ⟨hp.1.1, fun F hF ↦ ?_⟩
  rw [← sub_nonpos, setCost_sub_diff]
  let q := bottleneckDevOf F_star w ℓ u m δ
  have hzero : ∀ s, δ < w s → p s = 0 := fun s hs ↦
    eq_zero_of_bottleneckHamming_lt (lt_of_le_of_lt hδ hs)
  have hzero_bounds : ∀ s, δ < w s → ℓ s ≤ ((0 : ℝ) : WithBot ℝ) ∧
      ((0 : ℝ) : WithTop ℝ) ≤ u s := fun s hs ↦ by
    have h0 := hzero s hs
    have ⟨hℓ, hu⟩ := hp.2 s
    rw [h0] at hℓ hu
    exact ⟨hℓ, hu⟩
  by_cases hinf :
      (∃ s ∈ F_star \ F, w s ≤ δ ∧ u s = ⊤) ∨ (∃ s ∈ F \ F_star, w s ≤ δ ∧ ℓ s = ⊥)
  · have hterm_u : ∀ s ∈ F_star \ F,
        (if u s < (0 : ℝ) then withTopVal (u s) else 0) ≤ q s := fun s hs ↦ by
      have hsF : s ∈ F_star := (Finset.mem_sdiff.mp hs).1
      rw [show q s = bottleneckDevOf F_star w ℓ u m δ s from rfl, bottleneckDevOf_def]
      by_cases hneg : u s < (0 : ℝ)
      · simp only [hneg, ↓reduceIte]
        by_cases hw : w s ≤ δ
        · simp only [hw, hsF, ↓reduceIte]
          cases hu : u s with
          | top =>
            rw [hu] at hneg
            exact (not_lt_of_ge le_top hneg).elim
          | coe b => simp
        · push Not at hw
          exact (not_lt_of_ge (hzero_bounds s hw).2 hneg).elim
      · simp only [hneg, ↓reduceIte]
        by_cases hw : w s ≤ δ
        · simp only [hw, hsF, ↓reduceIte]
          cases hu : u s with
          | top => exact hm0
          | coe b =>
            rw [hu] at hneg
            exact not_lt.mp (by simpa using hneg)
        · simp [hw]
    have hterm_l : ∀ s ∈ F \ F_star,
        q s ≤ (if ((0 : ℝ) : WithBot ℝ) < ℓ s then withBotVal (ℓ s) else 0) := fun s hs ↦ by
      have hsF : s ∉ F_star := (Finset.mem_sdiff.mp hs).2
      rw [show q s = bottleneckDevOf F_star w ℓ u m δ s from rfl, bottleneckDevOf_def]
      by_cases hpos : ((0 : ℝ) : WithBot ℝ) < ℓ s
      · simp only [hpos, ↓reduceIte]
        by_cases hw : w s ≤ δ
        · simp only [hw, hsF, ↓reduceIte]
          cases hℓ : ℓ s with
          | bot =>
            rw [hℓ] at hpos
            exact (not_lt_of_ge bot_le hpos).elim
          | coe a => simp
        · push Not at hw
          exact (not_lt_of_ge (hzero_bounds s hw).1 hpos).elim
      · simp only [hpos, ↓reduceIte]
        by_cases hw : w s ≤ δ
        · simp only [hw, hsF, ↓reduceIte]
          cases hℓ : ℓ s with
          | bot => linarith
          | coe a =>
            rw [hℓ] at hpos
            exact not_lt.mp (by simpa using hpos)
        · simp [hw]
    have hgap : bottleneckGapTerm F_star c ℓ u F ≤ m :=
      (bottleneckGapTerm_le_bottleneckBoundM hF).trans hm
    have hsum_u_eq :
        ∑ s ∈ (F_star \ F).filter (fun s ↦ u s < (0 : ℝ)), withTopVal (u s) =
          ∑ s ∈ F_star \ F, if u s < (0 : ℝ) then withTopVal (u s) else 0 :=
      Finset.sum_filter _ _
    have hsum_l_eq :
        ∑ s ∈ (F \ F_star).filter (fun s ↦ ((0 : ℝ) : WithBot ℝ) < ℓ s), withBotVal (ℓ s) =
          ∑ s ∈ F \ F_star, if ((0 : ℝ) : WithBot ℝ) < ℓ s then withBotVal (ℓ s) else 0 :=
      Finset.sum_filter _ _
    rcases hinf with ⟨s₀, hs₀, hw₀, hu₀⟩ | ⟨s₀, hs₀, hw₀, hℓ₀⟩
    · have hs₀F : s₀ ∈ F_star := (Finset.mem_sdiff.mp hs₀).1
      have hq₀ : q s₀ = m := by
        simp [q, bottleneckDevOf_def, hw₀, hs₀F, hu₀]
      have hnotneg : ¬ (u s₀ < (0 : ℝ)) := by rw [hu₀]; exact not_lt_of_ge le_top
      have hsum_u :
          (∑ s ∈ F_star \ F, if u s < (0 : ℝ) then withTopVal (u s) else 0) + m ≤
            setCost q (F_star \ F) := by
        rw [setCost_def]
        have h1 := Finset.sum_le_sum (s := (F_star \ F).erase s₀)
          (fun s hs ↦ hterm_u s (Finset.mem_of_mem_erase hs))
        have h2 := Finset.add_sum_erase (F_star \ F)
          (fun s ↦ if u s < (0 : ℝ) then withTopVal (u s) else 0) hs₀
        have h3 := Finset.add_sum_erase (F_star \ F) q hs₀
        simp only [hnotneg, ↓reduceIte, zero_add] at h2
        rw [hq₀] at h3
        linarith
      have hsum_l :
          setCost q (F \ F_star) ≤
            ∑ s ∈ F \ F_star, if ((0 : ℝ) : WithBot ℝ) < ℓ s then withBotVal (ℓ s) else 0 := by
        rw [setCost_def]
        exact Finset.sum_le_sum fun s hs ↦ hterm_l s hs
      rw [bottleneckGapTerm_def, hsum_u_eq, hsum_l_eq] at hgap
      linarith
    · have hs₀F : s₀ ∉ F_star := (Finset.mem_sdiff.mp hs₀).2
      have hq₀ : q s₀ = -m := by
        simp [q, bottleneckDevOf_def, hw₀, hs₀F, hℓ₀]
      have hnotpos : ¬ (((0 : ℝ) : WithBot ℝ) < ℓ s₀) := by rw [hℓ₀]; exact not_lt_of_ge bot_le
      have hsum_u :
          (∑ s ∈ F_star \ F, if u s < (0 : ℝ) then withTopVal (u s) else 0) ≤
            setCost q (F_star \ F) := by
        rw [setCost_def]
        exact Finset.sum_le_sum fun s hs ↦ hterm_u s hs
      have hsum_l :
          setCost q (F \ F_star) + m ≤
            ∑ s ∈ F \ F_star, if ((0 : ℝ) : WithBot ℝ) < ℓ s then withBotVal (ℓ s) else 0 := by
        rw [setCost_def]
        have h1 := Finset.sum_le_sum (s := (F \ F_star).erase s₀)
          (fun s hs ↦ hterm_l s (Finset.mem_of_mem_erase hs))
        have h2 := Finset.add_sum_erase (F \ F_star)
          (fun s ↦ if ((0 : ℝ) : WithBot ℝ) < ℓ s then withBotVal (ℓ s) else 0) hs₀
        have h3 := Finset.add_sum_erase (F \ F_star) q hs₀
        simp only [hnotpos, ↓reduceIte, zero_add] at h2
        rw [hq₀] at h3
        linarith
      rw [bottleneckGapTerm_def, hsum_u_eq, hsum_l_eq] at hgap
      linarith
  · push Not at hinf
    rcases hinf with ⟨hinf_u, hinf_l⟩
    have hsum_u : setCost p (F_star \ F) ≤ setCost q (F_star \ F) := by
      rw [setCost_def, setCost_def]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      by_cases hw : w s ≤ δ
      · exact le_bottleneckDevOf_of_mem_of_ne_top hp.2 (Finset.mem_sdiff.mp hs).1 hw
          (hinf_u s hs hw)
      · have hlt : δ < w s := lt_of_not_ge hw
        have hq0 : q s = 0 := by simp [q, bottleneckDevOf_def, hw]
        rw [hq0, hzero s hlt]
    have hsum_l : setCost q (F \ F_star) ≤ setCost p (F \ F_star) := by
      rw [setCost_def, setCost_def]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      by_cases hw : w s ≤ δ
      · exact bottleneckDevOf_le_of_notMem_of_ne_bot hp.2 (Finset.mem_sdiff.mp hs).2 hw
          (hinf_l s hs hw)
      · have hlt : δ < w s := lt_of_not_ge hw
        have hq0 : q s = 0 := by simp [q, bottleneckDevOf_def, hw]
        rw [hq0, hzero s hlt]
    have hp_le : setCost (c - p) F_star - setCost (c - p) F ≤ 0 :=
      sub_nonpos.mpr (hp.1.2 F hF)
    rw [setCost_sub_diff] at hp_le
    linarith

/-- Box feasibility of `bottleneckDev ... δ` whenever `δ` dominates `bottleneckHamming w p` for
some box-feasible `p`. -/
theorem bottleneckDev_isWithinBounds_of_le {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {δ : ℝ} {p : S → ℝ}
    (hp : IsWithinBounds ℓ u p) (hδ : bottleneckHamming w p ≤ δ) :
    IsWithinBounds ℓ u (bottleneckDev ℱ F_star c w ℓ u δ) := by
  have hord : BoundsOrdered ℓ u := boundsOrdered_iff_exists_isWithinBounds.mpr ⟨p, hp⟩
  refine bottleneckDevOf_isWithinBounds hord ?_ ?_ ?_
  · intro s hs
    have h0 : p s = 0 := eq_zero_of_bottleneckHamming_lt (lt_of_le_of_lt hδ hs)
    have ⟨hℓ, hu⟩ := hp s
    rw [h0] at hℓ hu
    exact ⟨hℓ, hu⟩
  · intro s hs _ hu
    exact le_bottleneckBoundMExtended_of_top ℱ F_star c ℓ u hs hu
  · intro s hs _ hℓ
    exact neg_bottleneckBoundMExtended_le_of_bot ℱ F_star c ℓ u hs hℓ

/-- If `p` is an optimal deviation vector for `(ℱ, F*, c, w, ℓ, u)` under the weighted bottleneck
Hamming distance objective, then the special-form vector
`bottleneckDev ℱ F_star c w ℓ u (bottleneckHamming w p)` is also optimal. -/
theorem bottleneckDev_isBottleneckOptimal {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ}
    (hp : IsBottleneckOptimal ℱ F_star c w ℓ u p) :
    IsBottleneckOptimal ℱ F_star c w ℓ u
      (bottleneckDev ℱ F_star c w ℓ u (bottleneckHamming w p)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact bottleneckDevOf_isMinCostSolution hp.1 le_rfl (bottleneckBoundM_le_extended _ _ _ _ _)
  · exact bottleneckDev_isWithinBounds_of_le hp.1.2 le_rfl
  · intro q hq
    exact (bottleneckHamming_bottleneckDev_le ℱ F_star c w ℓ u
      (bottleneckHamming_nonneg w p)).trans (hp.2 q hq)

/-- Optimality of the unextended special-form vector `bottleneckDevRaw` when `p` is optimal and
`m = bottleneckBoundM` already dominates `ℓ(s)` on `s ∈ F*` with `u(s) = ⊤` and `-u(s)` on
`s ∉ F*` with `ℓ(s) = ⊥`. -/
theorem bottleneckDevRaw_isBottleneckOptimal {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {p : S → ℝ}
    (hp : IsBottleneckOptimal ℱ F_star c w ℓ u p)
    (hm_u : ∀ s ∈ F_star, w s ≤ bottleneckHamming w p → u s = ⊤ →
      ℓ s ≤ (bottleneckBoundM ℱ F_star c ℓ u : WithBot ℝ))
    (hm_l : ∀ s, s ∉ F_star → w s ≤ bottleneckHamming w p → ℓ s = ⊥ →
      ((-bottleneckBoundM ℱ F_star c ℓ u : ℝ) : WithTop ℝ) ≤ u s) :
    IsBottleneckOptimal ℱ F_star c w ℓ u
      (bottleneckDevRaw ℱ F_star c w ℓ u (bottleneckHamming w p)) := by
  have hord : BoundsOrdered ℓ u := boundsOrdered_iff_exists_isWithinBounds.mpr ⟨p, hp.1.2⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact bottleneckDevOf_isMinCostSolution hp.1 le_rfl le_rfl
  · refine bottleneckDevOf_isWithinBounds hord ?_ hm_u hm_l
    intro s hs
    have h0 : p s = 0 := eq_zero_of_bottleneckHamming_lt hs
    have ⟨hℓ, hu⟩ := hp.1.2 s
    rw [h0] at hℓ hu
    exact ⟨hℓ, hu⟩
  · intro q hq
    exact (bottleneckHamming_bottleneckDevOf_le F_star w ℓ u _
      (bottleneckHamming_nonneg w p)).trans (hp.2 q hq)

/-- Under positive weights `w`, if `bottleneckDev ℱ F_star c w ℓ u δ` is feasible, then either
`δ < w s` for all `s` (in which case the zero-threshold vector `bottleneckDev ℱ F_star c w ℓ u 0`
is feasible), or there exists `s` with `w s ≤ δ` such that `bottleneckDev ℱ F_star c w ℓ u (w s)`
is feasible. -/
theorem bottleneckDev_exists_weight_or_zero {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {δ : ℝ}
    (hw : ∀ s, 0 < w s)
    (hfeas : IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDev ℱ F_star c w ℓ u δ)) :
    ((∀ s, δ < w s) ∧ IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDev ℱ F_star c w ℓ u 0)) ∨
      ∃ s : S, w s ≤ δ ∧
        IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDev ℱ F_star c w ℓ u (w s)) := by
  classical
  let A : Finset S := Finset.univ.filter fun s ↦ w s ≤ δ
  by_cases hA : A.Nonempty
  · right
    obtain ⟨s₀, hs₀A, hs₀max⟩ := Finset.exists_max_image A w hA
    have hs₀_le : w s₀ ≤ δ := (Finset.mem_filter.mp hs₀A).2
    refine ⟨s₀, hs₀_le, ?_⟩
    have heq : bottleneckDev ℱ F_star c w ℓ u (w s₀) = bottleneckDev ℱ F_star c w ℓ u δ := by
      funext s
      rw [bottleneckDev_def, bottleneckDev_def, bottleneckDevOf_def, bottleneckDevOf_def]
      have hiff : w s ≤ w s₀ ↔ w s ≤ δ := by
        constructor
        · intro h; exact h.trans hs₀_le
        · intro h; exact hs₀max s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
      simp only [hiff]
    rw [heq]
    exact hfeas
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hall : ∀ s, δ < w s := fun s ↦ by
      by_contra hle
      push Not at hle
      have hmem : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hle⟩
      rw [hA] at hmem
      exact Finset.notMem_empty s hmem
    refine ⟨hall, ?_⟩
    have heq : bottleneckDev ℱ F_star c w ℓ u 0 = bottleneckDev ℱ F_star c w ℓ u δ := by
      funext s
      rw [bottleneckDev_def, bottleneckDev_def, bottleneckDevOf_def, bottleneckDevOf_def]
      simp [not_le.mpr (hw s), not_le.mpr (hall s)]
    rw [heq]
    exact hfeas

/-- Monotonicity of feasibility in the threshold `δ` for `bottleneckDev`: if
`bottleneckDev ℱ F_star c w ℓ u δ` is feasible and `δ ≤ δ'`, then
`bottleneckDev ℱ F_star c w ℓ u δ'` is also feasible. -/
theorem bottleneckDev_feasible_of_le {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {δ δ' : ℝ}
    (hfeas : IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDev ℱ F_star c w ℓ u δ))
    (hle : δ ≤ δ') :
    IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDev ℱ F_star c w ℓ u δ') :=
  bottleneckDevOf_feasible_of_le (bottleneckBoundMExtended_nonneg _ _ _ _ _) hfeas hle
    (fun _ hs _ hu ↦ le_bottleneckBoundMExtended_of_top _ _ _ _ _ hs hu)
    (fun _ hs _ hℓ ↦ neg_bottleneckBoundMExtended_le_of_bot _ _ _ _ _ hs hℓ)

/-- Maximum ground-set weight `w_max = max ({0} ∪ {w(s) | s ∈ S})`. On nonempty `S` with
nonnegative weights `w` this equals `max_{s ∈ S} w(s)`. -/
noncomputable def maxWeight (w : S → ℝ) : ℝ := by
  classical
  exact (insert (0 : ℝ) (Finset.univ.image w)).sup' (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `maxWeight`. -/
theorem maxWeight_def (w : S → ℝ) :
    maxWeight w =
      by
        classical
        exact (insert (0 : ℝ) (Finset.univ.image w)).sup' (Finset.insert_nonempty 0 _) id := rfl

/-- `0 ≤ maxWeight w`. -/
theorem maxWeight_nonneg (w : S → ℝ) : 0 ≤ maxWeight w := by
  classical
  rw [maxWeight_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- Every coordinate weight is at most `maxWeight w`. -/
theorem le_maxWeight (w : S → ℝ) (s : S) : w s ≤ maxWeight w := by
  classical
  rw [maxWeight_def]
  exact Finset.le_sup' (f := id)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w (Finset.mem_univ s)))

/-- On a nonempty finite ground set with nonnegative weights `w`, `maxWeight w` coincides with
`max_{s ∈ S} w(s)`. -/
theorem maxWeight_eq_sup' [Nonempty S] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) :
    maxWeight w =
      by
        classical
        exact (Finset.univ.image w).sup' (Finset.univ_nonempty.image w) id := by
  classical
  apply le_antisymm
  · rw [maxWeight_def, Finset.sup'_le_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, id_eq] at hx ⊢
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hmem : ∀ s : S, w s ∈ Finset.univ.image w :=
      fun s ↦ Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
    rcases hx with rfl | ⟨s, rfl⟩
    · exact (hw s₀).trans (Finset.le_sup' (f := id) (hmem s₀))
    · exact Finset.le_sup' (f := id) (hmem s)
  · rw [Finset.sup'_le_iff]
    intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    exact le_maxWeight w s

/-- `bottleneckHamming w p ≤ maxWeight w` for every deviation vector `p`. -/
theorem bottleneckHamming_le_maxWeight (w p : S → ℝ) :
    bottleneckHamming w p ≤ maxWeight w := by
  rw [bottleneckHamming_le_iff]
  exact ⟨maxWeight_nonneg w, fun s _ ↦ le_maxWeight w s⟩

/-- A constrained inverse optimization problem under the weighted bottleneck Hamming distance
objective is feasible if and only if `bottleneckDev ℱ F_star c w ℓ u (maxWeight w)` is feasible.
-/
theorem bottleneck_feasible_iff_maxWeight {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} :
    (∃ p, IsFeasibleDeviation ℱ F_star c ℓ u p) ↔
      IsFeasibleDeviation ℱ F_star c ℓ u (bottleneckDev ℱ F_star c w ℓ u (maxWeight w)) := by
  constructor
  · rintro ⟨p, hp⟩
    have hδ : bottleneckHamming w p ≤ maxWeight w := bottleneckHamming_le_maxWeight w p
    exact ⟨bottleneckDevOf_isMinCostSolution hp hδ (bottleneckBoundM_le_extended _ _ _ _ _),
      bottleneckDev_isWithinBounds_of_le hp.2 hδ⟩
  · intro h
    exact ⟨_, h⟩

end BottleneckSetup

end Papers.arxiv_2302_13411
