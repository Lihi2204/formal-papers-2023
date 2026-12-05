module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Nick Vogel, "Blind Number
   Sequencing", arXiv:2311.16084, https://arxiv.org/abs/2311.16084. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16084/README.md.
-/

public import Papers.arxiv_2311_16084.BlindGame
public import Papers.arxiv_2311_16084.RiskTolerant
public import Papers.arxiv_2311_16084.GridGame

import Mathlib.Data.Fin.VecNotation

/-!
# Blind Number Sequencing: Strict Easiness of the `2 × 2` Grid Game

Formalizes the last-turn fallback grid strategy `rowMajorFallbackGridStrategy2`, shows that it
preserves all winning `4`-element sequences
(`blindSequenceWin_four_imp_gridSequenceWin_fallback`), recovers the `4`-number optimal cutoff
structure (`optimalCutoff_eq_rtNodes_of_le_four`), and proves strict easiness of the `2 × 2`
blind grid game over the `4`-number 1D challenge (`optimalWinProb_four_lt_gridWinProb_two`) from
Section 6 of Kuklinski and Vogel, *Blind Number Sequencing* (`arXiv:2311.16084`).

## Main declarations

- `Papers.arxiv_2311_16084.rowMajorFallbackGridStrategy2`: row-major `2 × 2` strategy placing the
  final turn into the unique remaining empty cell when the first three cells are distinct.
- `Papers.arxiv_2311_16084.blindSequenceWin_four_imp_gridSequenceWin_fallback`: every winning
  `4`-element 1D sequence wins under the fallback `2 × 2` grid strategy.
- `Papers.arxiv_2311_16084.optimalWinProb_four_lt_gridWinProb_two`: `optimalWinProb 4` is
  strictly smaller than `gridWinProb 2` under `rowMajorFallbackGridStrategy2`.

## Source correspondence

- `main.tex` (Section 6, line 217).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open TauCeti.Probability (uniformMeasure uniformMeasure_apply)

namespace Papers.arxiv_2311_16084

/-! ### Strict Easiness of the `2 × 2` Grid vs `4`-Number Challenge -/

private def fallbackCell2 (c₀ c₁ c₂ : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  if c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ then
    if (0, 0) ∉ ({c₀, c₁, c₂} : Finset (Fin 2 × Fin 2)) then (0, 0)
    else if (0, 1) ∉ ({c₀, c₁, c₂} : Finset (Fin 2 × Fin 2)) then (0, 1)
    else if (1, 0) ∉ ({c₀, c₁, c₂} : Finset (Fin 2 × Fin 2)) then (1, 0)
    else (1, 1)
  else (0, 0)

private lemma fallbackCell2_unique {c₀ c₁ c₂ c₃ : Fin 2 × Fin 2}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
    fallbackCell2 c₀ c₁ c₂ = c₃ := by
  have hne : c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ := ⟨h01, h02, h12⟩
  let S : Finset (Fin 2 × Fin 2) := {c₀, c₁, c₂}
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.2 h12
    · simp [h01, h02]
  have hc3_not : c₃ ∉ S := by simp [S, h03.symm, h13.symm, h23.symm]
  have huniv : Finset.univ = insert c₃ S := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ (insert c₃ S)) ?_).symm
    rw [Finset.card_insert_of_notMem hc3_not, hS3, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hmem : ∀ x : Fin 2 × Fin 2, x ∉ S → x = c₃ := fun x hx ↦
    (Finset.mem_insert.1 (huniv ▸ Finset.mem_univ x)).resolve_right hx
  dsimp only [fallbackCell2]
  rw [ite_eq_left_iff.2 (fun h ↦ absurd hne h)]
  change (if (0, 0) ∉ S then (0, 0) else if (0, 1) ∉ S then (0, 1) else
    if (1, 0) ∉ S then (1, 0) else (1, 1)) = c₃
  by_cases h00 : (0, 0) ∈ S
  · rw [ite_eq_right (not_not.2 h00)]
    by_cases h01' : (0, 1) ∈ S
    · rw [ite_eq_right (not_not.2 h01')]
      by_cases h10 : (1, 0) ∈ S
      · rw [ite_eq_right (not_not.2 h10)]
        have h11 : (1, 1) ∉ S := by
          intro hmem11
          have hsub : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hcard := Finset.card_le_card hsub
          have h4 : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)).card = 4 := by
            decide
          omega
        exact hmem (1, 1) h11
      · rw [ite_eq_left h10]; exact hmem (1, 0) h10
    · rw [ite_eq_left h01']; exact hmem (0, 1) h01'
  · rw [ite_eq_left h00]; exact hmem (0, 0) h00

/-- Row-major `2 × 2` grid strategy with last-turn fallback: agrees with
`rowMajorGridStrategy 2 σ` for `t ≠ 3`, and at `t = 3` places into the unique empty cell
when the first three cells are distinct. -/
def rowMajorFallbackGridStrategy2 (σ : BlindStrategy) : GridStrategy 2 where
  choose t ht h y :=
    if ht3 : t = 3 then
      let γ := rowMajorGridStrategy 2 σ
      let c₀ := γ.choose 0 (by decide) (fun i ↦ h ⟨i.1, by omega⟩) (h ⟨0, by omega⟩)
      let c₁ := γ.choose 1 (by decide) (fun i ↦ h ⟨i.1, by omega⟩) (h ⟨1, by omega⟩)
      let c₂ := γ.choose 2 (by decide) (fun i ↦ h ⟨i.1, by omega⟩) (h ⟨2, by omega⟩)
      fallbackCell2 c₀ c₁ c₂
    else (rowMajorGridStrategy 2 σ).choose t ht h y
  measurable_choose t ht := by
    by_cases ht3 : t = 3
    · subst ht3
      let γ := rowMajorGridStrategy 2 σ
      have hc : ∀ k : Fin 3, Measurable fun p : (Fin 3 → ℝ) × ℝ ↦
          γ.choose k.1 (by omega) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 k) := fun k ↦
        (γ.measurable_choose k.1 (by omega)).comp
          ((measurable_pi_iff.2 fun i ↦ (measurable_pi_apply
            (⟨i.1, by omega⟩ : Fin 3)).comp measurable_fst).prodMk
            ((measurable_pi_apply k).comp measurable_fst))
      have hcomp : (fun p : (Fin 3 → ℝ) × ℝ ↦ fallbackCell2
          (γ.choose 0 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 0))
          (γ.choose 1 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 1))
          (γ.choose 2 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 2))) =
          (fun q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
            fallbackCell2 q.1 q.2.1 q.2.2) ∘ fun p ↦
            (γ.choose 0 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 0),
             (γ.choose 1 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 1),
              γ.choose 2 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 2))) := rfl
      simp only [↓reduceDIte]
      change Measurable fun p : (Fin 3 → ℝ) × ℝ ↦ fallbackCell2
        (γ.choose 0 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 0))
        (γ.choose 1 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 1))
        (γ.choose 2 (by decide) (fun i ↦ p.1 ⟨i.1, by omega⟩) (p.1 2))
      rw [hcomp]
      exact (measurable_of_countable fun q :
          (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
          fallbackCell2 q.1 q.2.1 q.2.2).comp ((hc 0).prodMk ((hc 1).prodMk (hc 2)))
    · simp only [ht3, ↓reduceDIte]; exact (rowMajorGridStrategy 2 σ).measurable_choose t ht

/-- At any turn `t ≠ 3`, `rowMajorFallbackGridStrategy2` agrees with `rowMajorGridStrategy 2`. -/
theorem rowMajorFallbackGridStrategy2_choose_of_ne (σ : BlindStrategy) {t : ℕ}
    (ht : t < 4) (ht3 : t ≠ 3) (h : Fin t → ℝ) (y : ℝ) :
    (rowMajorFallbackGridStrategy2 σ).choose t ht h y =
      (rowMajorGridStrategy 2 σ).choose t ht h y := by
  dsimp only [rowMajorFallbackGridStrategy2]; simp [ht3]

/-- At turn `t = 3`, when the first three cells are pairwise distinct,
`rowMajorFallbackGridStrategy2` selects the unique fourth cell `c₃`. -/
theorem rowMajorFallbackGridStrategy2_choose_three_of_ne (σ : BlindStrategy) (h : Fin 3 → ℝ)
    (y : ℝ) {c₀ c₁ c₂ c₃ : Fin 2 × Fin 2}
    (hc0 : (rowMajorGridStrategy 2 σ).choose 0 (by decide)
      (fun i ↦ h ⟨i.1, by omega⟩) (h 0) = c₀)
    (hc1 : (rowMajorGridStrategy 2 σ).choose 1 (by decide)
      (fun i ↦ h ⟨i.1, by omega⟩) (h 1) = c₁)
    (hc2 : (rowMajorGridStrategy 2 σ).choose 2 (by decide)
      (fun i ↦ h ⟨i.1, by omega⟩) (h 2) = c₂)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
    (rowMajorFallbackGridStrategy2 σ).choose 3 (by decide) h y = c₃ := by
  dsimp only [rowMajorFallbackGridStrategy2]; simp only [↓reduceDIte]
  change fallbackCell2
    ((rowMajorGridStrategy 2 σ).choose 0 (by decide) (fun i ↦ h ⟨i.1, by omega⟩) (h 0))
    ((rowMajorGridStrategy 2 σ).choose 1 (by decide) (fun i ↦ h ⟨i.1, by omega⟩) (h 1))
    ((rowMajorGridStrategy 2 σ).choose 2 (by decide) (fun i ↦ h ⟨i.1, by omega⟩) (h 2)) = c₃
  rw [hc0, hc1, hc2]; exact fallbackCell2_unique h01 h02 h03 h12 h13 h23

private lemma gridPlayPrefix_two_fallback_eq_prefix3 (σ : BlindStrategy) (x : Fin 4 → ℝ) :
    gridPlayPrefix 2 (rowMajorFallbackGridStrategy2 σ) x 3 =
      gridPlayPrefix 2 (rowMajorGridStrategy 2 σ) x 3 := by
  have step : ∀ {t : ℕ} (ht : t < 4) (ht3 : t ≠ 3),
      gridPlayPrefix 2 (rowMajorFallbackGridStrategy2 σ) x t =
        gridPlayPrefix 2 (rowMajorGridStrategy 2 σ) x t →
      gridPlayPrefix 2 (rowMajorFallbackGridStrategy2 σ) x (t + 1) =
        gridPlayPrefix 2 (rowMajorGridStrategy 2 σ) x (t + 1) := fun ht ht3 heq ↦ by
    rw [gridPlayPrefix_succ 2 _ x ht, gridPlayPrefix_succ 2 _ x ht, heq]
    dsimp only; rw [rowMajorFallbackGridStrategy2_choose_of_ne σ ht ht3]
  exact step (by decide) (by decide) <| step (by decide) (by decide) <|
    step (by decide) (by decide) (by rw [gridPlayPrefix_zero, gridPlayPrefix_zero])

/-- Adding the last-turn fallback on the `2 × 2` grid preserves every 1D winning sequence. -/
theorem blindSequenceWin_four_imp_gridSequenceWin_fallback (σ : BlindStrategy)
    (x : Fin 4 → ℝ) :
    blindSequenceWin 4 σ x → gridSequenceWin 2 (rowMajorFallbackGridStrategy2 σ) x := by
  intro hwin
  have hgrid := blindSequenceWin_imp_gridSequenceWin 2 σ x hwin
  let γ := rowMajorGridStrategy 2 σ
  let γ' := rowMajorFallbackGridStrategy2 σ
  rw [gridSequenceWin_def] at hgrid ⊢
  obtain ⟨g₄, hg₄⟩ := Option.isSome_iff_exists.1 hgrid
  change gridPlayPrefix 2 γ x 4 = some g₄ at hg₄
  have prev_some : ∀ {t : ℕ} (ht : t < 4) {g'},
      gridPlayPrefix 2 γ x (t + 1) = some g' → ∃ g, gridPlayPrefix 2 γ x t = some g := by
    intro t ht g' h; rw [gridPlayPrefix_succ 2 γ x ht] at h
    cases hp : gridPlayPrefix 2 γ x t with | none => simp [hp] at h | some g => exact ⟨g, rfl⟩
  obtain ⟨g₃, hg₃⟩ := prev_some (by decide : 3 < 4) hg₄
  obtain ⟨g₂, hg₂⟩ := prev_some (by decide : 2 < 4) hg₃
  obtain ⟨g₁, hg₁⟩ := prev_some (by decide : 1 < 4) hg₂
  let c₀ := γ.choose 0 (by decide) (fun i ↦ x ⟨i.1, by omega⟩) (x 0)
  let c₁ := γ.choose 1 (by decide) (fun i ↦ x ⟨i.1, by omega⟩) (x 1)
  let c₂ := γ.choose 2 (by decide) (fun i ↦ x ⟨i.1, by omega⟩) (x 2)
  let c₃ := γ.choose 3 (by decide) (fun i ↦ x ⟨i.1, by omega⟩) (x 3)
  have hs0 : gridPlayStep (emptyGridState 2) c₀ (x 0) = some g₁ := by
    have h := hg₁
    rw [gridPlayPrefix_succ 2 γ x (by decide : 0 < 4), gridPlayPrefix_zero,
      Option.bind_some] at h; exact h
  have hs1 : gridPlayStep g₁ c₁ (x 1) = some g₂ := by
    have h := hg₂; rw [gridPlayPrefix_succ 2 γ x (by decide : 1 < 4), hg₁, Option.bind_some] at h
    exact h
  have hs2 : gridPlayStep g₂ c₂ (x 2) = some g₃ := by
    have h := hg₃; rw [gridPlayPrefix_succ 2 γ x (by decide : 2 < 4), hg₂, Option.bind_some] at h
    exact h
  have hs3 : gridPlayStep g₃ c₃ (x 3) = some g₄ := by
    have h := hg₄; rw [gridPlayPrefix_succ 2 γ x (by decide : 3 < 4), hg₃, Option.bind_some] at h
    exact h
  obtain ⟨hc0, eg1⟩ := gridPlayStep_eq_some_iff.1 hs0
  obtain ⟨hc1, eg2⟩ := gridPlayStep_eq_some_iff.1 hs1
  obtain ⟨hc2, eg3⟩ := gridPlayStep_eq_some_iff.1 hs2
  obtain ⟨hc3, _⟩ := gridPlayStep_eq_some_iff.1 hs3
  have ne_of_some : ∀ {g : GridState 2} {a b : Fin 2 × Fin 2} {y z : ℝ},
      CanInsertGrid g b.1 b.2 y → g.entries a.1 a.2 = some z → a ≠ b :=
    fun {g a b y z} hb ha hab ↦ by
      subst hab; rw [((canInsertGrid_iff g a.1 a.2 y).1 hb).1] at ha; cases ha
  have hg1_0 : g₁.entries c₀.1 c₀.2 = some (x 0) := eg1 ▸ insertGrid_entries_self _ _ _ _ _
  have hg2_1 : g₂.entries c₁.1 c₁.2 = some (x 1) := eg2 ▸ insertGrid_entries_self _ _ _ _ _
  have hg3_2 : g₃.entries c₂.1 c₂.2 = some (x 2) := eg3 ▸ insertGrid_entries_self _ _ _ _ _
  have h01 : c₀ ≠ c₁ := ne_of_some hc1 hg1_0
  have h12 : c₁ ≠ c₂ := ne_of_some hc2 hg2_1
  have h23 : c₂ ≠ c₃ := ne_of_some hc3 hg3_2
  have hg2_0 : g₂.entries c₀.1 c₀.2 = some (x 0) :=
    eg2 ▸ (insertGrid_entries_of_ne _ _ _ _ _ h01).trans hg1_0
  have h02 : c₀ ≠ c₂ := ne_of_some hc2 hg2_0
  have hg3_0 : g₃.entries c₀.1 c₀.2 = some (x 0) :=
    eg3 ▸ (insertGrid_entries_of_ne _ _ _ _ _ h02).trans hg2_0
  have hg3_1 : g₃.entries c₁.1 c₁.2 = some (x 1) :=
    eg3 ▸ (insertGrid_entries_of_ne _ _ _ _ _ h12).trans hg2_1
  have h03 : c₀ ≠ c₃ := ne_of_some hc3 hg3_0
  have h13 : c₁ ≠ c₃ := ne_of_some hc3 hg3_1
  have hch3 : γ'.choose 3 (by decide) (fun i ↦ x ⟨i.1, by omega⟩) (x ⟨3, by decide⟩) = c₃ :=
    rowMajorFallbackGridStrategy2_choose_three_of_ne σ (fun i ↦ x ⟨i.1, by omega⟩) _
      rfl rfl rfl h01 h02 h03 h12 h13 h23
  have hp4 : gridPlayPrefix 2 γ' x 4 = gridPlayPrefix 2 γ x 4 := by
    rw [gridPlayPrefix_succ 2 γ' x (by decide : 3 < 4),
      gridPlayPrefix_succ 2 γ x (by decide : 3 < 4),
      gridPlayPrefix_two_fallback_eq_prefix3 σ x, hg₃, Option.bind_some, Option.bind_some]
    dsimp only; rw [hch3]; rfl
  rw [hp4, hg₄]; rfl

/-! #### Recovering Optimal Cutoffs and Proving `4`-vs-`2 × 2` Separation -/

private lemma optimalCutoffStrategy_cutoff_one :
    optimalCutoffStrategy.cutoff 1 1 = 1 / 2 := by
  have h := winProb_two_cutoff optimalCutoffStrategy
  rw [winProb_optimalCutoffStrategy 2, optimalWinProb_two] at h
  have hsq : (optimalCutoffStrategy.cutoff 1 1 - 1 / 2) ^ 2 = 0 := by linarith
  linarith [sq_eq_zero_iff.1 hsq]

private lemma uniformMeasure_real_Ioo_of_subset {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) : 0 < (uniformMeasure 0 1).real (Ioo a b) := by
  rw [measureReal_def, uniformMeasure_apply, inter_eq_left.2
    (show Ioo a b ⊆ Ioc 0 1 from fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩),
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  exact ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top

private lemma optimalCutoff_slot_three_one {x : ℝ}
    (hx : x ∈ Ioo (rtCutoff optimalWinProb 3 ⟨0, by decide⟩)
      (rtCutoff optimalWinProb 3 ⟨1, by decide⟩)) :
    optimalCutoffStrategy.toBlindStrategy.slot 3 x = 1 := by
  rw [CutoffStrategy.toBlindStrategy_slot, optimalCutoffStrategy_cutoff,
    optimalCutoff_eq_rtNodes_of_le_four (by decide)]
  refine cutoffSlot_eq_of_mem_Ioo
    (isStrictIntervalSubdivision_rtNodes (fun j _ ↦ optimalWinProb_pos j)
      strictMono_rtCutoff_optimalWinProb_three).isIntervalSubdivision.monotone ?_
  rw [show (1 : Fin 4).castSucc = (0 : Fin 3).castSucc.succ from Fin.ext rfl,
    show (1 : Fin 4).succ = (1 : Fin 3).castSucc.succ from Fin.ext rfl,
    rtNodes_castSucc_succ, rtNodes_castSucc_succ]
  exact hx

private lemma optimalCutoff_slot_one_one {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) 1) :
    optimalCutoffStrategy.toBlindStrategy.slot 1 u = 1 := by
  rw [CutoffStrategy.toBlindStrategy_slot]
  refine cutoffSlot_eq_of_mem_Ioo (optimalCutoffStrategy.isSubdivision 1).monotone ?_
  rw [show (1 : Fin 2).castSucc = 1 from Fin.ext rfl,
    show (1 : Fin 2).succ = Fin.last 2 from Fin.ext rfl,
    optimalCutoffStrategy_cutoff_one, (optimalCutoffStrategy.isSubdivision 1).apply_last]
  exact hu

private lemma placedCount_eq_card {n : ℕ} (v : PartialState n) :
    placedCount v = (placedSet v).card := by
  have him : Finset.univ.image (placedPos v) = placedSet v := Finset.coe_injective <| by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_placedPos]
  rw [← him, Finset.card_image_of_injective _ (placedPos v).injective, Finset.card_univ,
    Fintype.card_fin]

private lemma strict_easiness_box_mem_witness (x : Fin 4 → ℝ)
    (hx0 : x 0 ∈ Ioo (rtCutoff optimalWinProb 3 ⟨0, by decide⟩)
      (rtCutoff optimalWinProb 3 ⟨1, by decide⟩))
    (hx1 : x 1 ∈ Ioo (0 : ℝ) (rtCutoff optimalWinProb 3 ⟨0, by decide⟩ / 2))
    (hx2 : x 2 ∈ Ioo ((1 + rtCutoff optimalWinProb 3 ⟨1, by decide⟩) / 2) 1)
    (hx3 : x 3 ∈ Ioo (rtCutoff optimalWinProb 3 ⟨0, by decide⟩ / 2)
      (rtCutoff optimalWinProb 3 ⟨0, by decide⟩)) :
    ¬ blindSequenceWin 4 optimalCutoffStrategy.toBlindStrategy x ∧
      gridSequenceWin 2 (rowMajorFallbackGridStrategy2
        optimalCutoffStrategy.toBlindStrategy) x := by
  set α₁ := rtCutoff optimalWinProb 3 ⟨0, by decide⟩
  set α₂ := rtCutoff optimalWinProb 3 ⟨1, by decide⟩
  set σ := optimalCutoffStrategy.toBlindStrategy
  set γ := rowMajorGridStrategy 2 σ; set γ' := rowMajorFallbackGridStrategy2 σ
  have hα₁ := rtCutoff_mem_Ioo (fun j _ ↦ optimalWinProb_pos j) (⟨0, by decide⟩ : Fin 3)
  have hα₂ := rtCutoff_mem_Ioo (fun j _ ↦ optimalWinProb_pos j) (⟨1, by decide⟩ : Fin 3)
  have hx₀_oo : x 0 ∈ Ioo (0 : ℝ) 1 := ⟨hα₁.1.trans hx0.1, hx0.2.trans hα₂.2⟩
  have hx₃_oo : x 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα₁.1, hx3.1], hx3.2.trans hα₁.2⟩
  have hx10 : x 1 < x 0 := by linarith [hx1.2, hx0.1, hα₁.1]
  have hx02 : x 0 < x 2 := by linarith [hx0.2, hx2.1, hα₂.2]
  have hx13 : x 1 < x 3 := hx1.2.trans hx3.1
  have hx32 : x 3 < x 2 := (hx3.2.trans hx0.1).trans hx02
  let v₀ := emptyPartialState 4; let i0 : Fin (placedCount v₀ + 1) := 0
  have hsz0 : binSizes v₀ i0 = 4 := by
    rw [binSizes_def, binLoIdx_zero,
      show i0 = Fin.last (placedCount v₀) from Fin.ext (by simp [i0, v₀]), binHiIdx_last]
  have hbd0L : binBoundaries v₀ i0.castSucc = 0 := by
    rw [show i0.castSucc = 0 from rfl, binBoundaries_zero]
  have hbd0R : binBoundaries v₀ i0.succ = 1 := by
    rw [show i0.succ = Fin.last (placedCount v₀ + 1) from Fin.ext (by simp [i0, v₀]),
      binBoundaries_last]
  have hch0 : chooseSlot1D σ v₀ (x 0) = some 1 := by
    have h0 := chooseSlot1D_eq_some_of_mem (σ := σ) (v := v₀) (i := i0) (by omega)
      (by rw [hbd0L, hbd0R]; exact hx₀_oo)
    have hslot0 : (σ.slot (binSizes v₀ i0 - 1) ((x 0 - binBoundaries v₀ i0.castSucc) /
        (binBoundaries v₀ i0.succ - binBoundaries v₀ i0.castSucc)) : ℕ) = 1 := by
      rw [hsz0, hbd0L, hbd0R]; norm_num
      exact congrArg Fin.val (optimalCutoff_slot_three_one hx0)
    rw [h0]; congr 1; apply Fin.ext; dsimp; rw [binLoIdx_zero, hslot0]
  obtain ⟨hk0, hstep0⟩ := playStep_eq_some_iff_chooseSlot1D.1 hch0
  let v₁ := insertSlot v₀ 1 (x 0) hk0
  have hp1 : playPrefix σ x 1 = some v₁ := by
    rw [playPrefix_succ σ x (by decide : 0 < 4), playPrefix_zero, Option.bind_some]; exact hstep0
  have hv1_e : ∀ j : Fin 4, v₁.entries j = if j = 1 then some (x 0) else none := fun j ↦ by
    dsimp only [v₁, v₀]; simp
  have hset1 : placedSet v₁ = {1} := by ext j; simp [mem_placedSet_iff, hv1_e]
  have hpc1 : placedCount v₁ = 1 := by rw [placedCount_eq_card, hset1, Finset.card_singleton]
  have hpos1 : placedPos v₁ ⟨0, by omega⟩ = 1 := Finset.mem_singleton.1 (hset1 ▸ placedPos_mem v₁ _)
  have hval1 : placedVal v₁ ⟨0, by omega⟩ = x 0 := by
    have he := entries_placedPos v₁ ⟨0, by omega⟩; rw [hpos1, hv1_e] at he; simpa using he.symm
  let i1_0 : Fin (placedCount v₁ + 1) := 0
  have hhi1 : binHiIdx v₁ i1_0 = 1 := by
    rw [show i1_0 = (⟨0, by omega⟩ : Fin (placedCount v₁)).castSucc from Fin.ext rfl,
      binHiIdx_castSucc, hpos1]; rfl
  have hsz1 : binSizes v₁ i1_0 = 1 := by rw [binSizes_def, binLoIdx_zero, hhi1]
  have hbd1L : binBoundaries v₁ i1_0.castSucc = 0 := by
    rw [show i1_0.castSucc = 0 from rfl, binBoundaries_zero]
  have hbd1R : binBoundaries v₁ i1_0.succ = x 0 := by
    rw [show i1_0.succ = (⟨0, by omega⟩ : Fin (placedCount v₁)).castSucc.succ from Fin.ext rfl,
      binBoundaries_castSucc_succ, hval1]
  have hch1 : chooseSlot1D σ v₁ (x 1) = some 0 := by
    have h1 := chooseSlot1D_eq_some_of_mem (σ := σ) (v := v₁) (i := i1_0) (by omega)
      (by rw [hbd1L, hbd1R]; exact ⟨hx1.1, hx10⟩)
    have hslot1 : (σ.slot (binSizes v₁ i1_0 - 1) ((x 1 - binBoundaries v₁ i1_0.castSucc) /
        (binBoundaries v₁ i1_0.succ - binBoundaries v₁ i1_0.castSucc)) : ℕ) = 0 := by
      rw [hsz1, Nat.sub_self]; simp [Fin.eq_zero]
    rw [h1]; congr 1; apply Fin.ext; dsimp; rw [binLoIdx_zero, hslot1]
  obtain ⟨hk1, hstep1⟩ := playStep_eq_some_iff_chooseSlot1D.1 hch1
  let v₂ := insertSlot v₁ 0 (x 1) hk1
  have hp2 : playPrefix σ x 2 = some v₂ := by
    rw [playPrefix_succ σ x (by decide : 1 < 4), hp1, Option.bind_some]; exact hstep1
  have hv2_e : ∀ j : Fin 4,
      v₂.entries j = if j = 0 then some (x 1) else if j = 1 then some (x 0) else none :=
    fun j ↦ by dsimp only [v₂]; simp [hv1_e]
  have hset2 : placedSet v₂ = {0, 1} := by
    ext j; simp only [mem_placedSet_iff, hv2_e, Finset.mem_insert, Finset.mem_singleton]
    fin_cases j <;> simp
  have hpc2 : placedCount v₂ = 2 := by rw [placedCount_eq_card, hset2]; decide
  have hpos2_1 : placedPos v₂ ⟨1, by omega⟩ = 1 := by
    have h0m : placedPos v₂ ⟨0, by omega⟩ ∈ ({0, 1} : Finset (Fin 4)) :=
      hset2 ▸ placedPos_mem v₂ _
    have h1m : placedPos v₂ ⟨1, by omega⟩ ∈ ({0, 1} : Finset (Fin 4)) :=
      hset2 ▸ placedPos_mem v₂ _
    have hlt := (placedPos v₂).strictMono (Fin.lt_def.2 (by omega : (0 : ℕ) < 1) :
      (⟨0, by omega⟩ : Fin (placedCount v₂)) < ⟨1, by omega⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero,
      Fin.val_one] at h0m h1m; rw [Fin.lt_def] at hlt; exact Fin.ext (by omega)
  have hval2_1 : placedVal v₂ ⟨1, by omega⟩ = x 0 := by
    have he := entries_placedPos v₂ ⟨1, by omega⟩; rw [hpos2_1, hv2_e] at he; simpa using he.symm
  let i2_2 : Fin (placedCount v₂ + 1) := ⟨2, by omega⟩
  have hlo2 : binLoIdx v₂ i2_2 = 2 := by
    rw [show i2_2 = (⟨1, by omega⟩ : Fin (placedCount v₂)).succ from Fin.ext rfl, binLoIdx_succ,
      hpos2_1]; rfl
  have hhi2 : binHiIdx v₂ i2_2 = 4 := by
    rw [show i2_2 = Fin.last (placedCount v₂) from Fin.ext (by simp [i2_2, hpc2]), binHiIdx_last]
  have hsz2 : binSizes v₂ i2_2 = 2 := by rw [binSizes_def, hlo2, hhi2]
  have hbd2L : binBoundaries v₂ i2_2.castSucc = x 0 := by
    rw [show i2_2.castSucc = (⟨1, by omega⟩ : Fin (placedCount v₂)).castSucc.succ from Fin.ext rfl,
      binBoundaries_castSucc_succ, hval2_1]
  have hbd2R : binBoundaries v₂ i2_2.succ = 1 := by
    rw [show i2_2.succ = Fin.last (placedCount v₂ + 1) from Fin.ext (by simp [i2_2, hpc2]),
      binBoundaries_last]
  have hu2_mem : (x 2 - x 0) / (1 - x 0) ∈ Ioo (1 / 2 : ℝ) 1 := by
    have h1x : 0 < 1 - x 0 := sub_pos.mpr hx₀_oo.2
    exact ⟨(lt_div_iff₀ h1x).2 (by linarith [hx0.2, hx2.1]),
      (div_lt_one h1x).2 (sub_lt_sub_right hx2.2 (x 0))⟩
  have hch2 : chooseSlot1D σ v₂ (x 2) = some 3 := by
    have h2 := chooseSlot1D_eq_some_of_mem (σ := σ) (v := v₂) (i := i2_2) (by omega)
      (by rw [hbd2L, hbd2R]; exact ⟨hx02, hx2.2⟩)
    have hslot2 : (σ.slot (binSizes v₂ i2_2 - 1) ((x 2 - binBoundaries v₂ i2_2.castSucc) /
        (binBoundaries v₂ i2_2.succ - binBoundaries v₂ i2_2.castSucc)) : ℕ) = 1 := by
      rw [hsz2, hbd2L, hbd2R]
      exact congrArg Fin.val (optimalCutoff_slot_one_one hu2_mem)
    rw [h2]; congr 1; apply Fin.ext; dsimp; rw [hlo2, hslot2]
  obtain ⟨hk2, hstep2⟩ := playStep_eq_some_iff_chooseSlot1D.1 hch2
  let v₃ := insertSlot v₂ 3 (x 2) hk2
  have hp3 : playPrefix σ x 3 = some v₃ := by
    rw [playPrefix_succ σ x (by decide : 2 < 4), hp2, Option.bind_some]; exact hstep2
  have hv3_e : ∀ j : Fin 4, v₃.entries j = if j = 3 then some (x 2) else
      if j = 0 then some (x 1) else if j = 1 then some (x 0) else none := fun j ↦ by
    dsimp only [v₃]; simp [hv2_e]
  have hnot_win : ¬ blindSequenceWin 4 σ x := by
    intro hwin
    rw [blindSequenceWin_iff_eliminationTurn_eq_none, eliminationTurn_eq_none_iff_isSome] at hwin
    obtain ⟨v₄, hv₄⟩ := Option.isSome_iff_exists.1 hwin
    rw [playPrefix_succ σ x (by decide : 3 < 4), hp3, Option.bind_some] at hv₄
    rcases (playStep_eq_some_iff σ v₃ (x 3) v₄).1 hv₄ with ⟨i', _, _, hk3', _⟩
    rw [canInsert_iff] at hk3'
    set k₃ : Fin 4 := ⟨binLoIdx v₃ i' + (σ.slot (binSizes v₃ i' - 1)
      ((x 3 - binBoundaries v₃ i'.castSucc) /
        (binBoundaries v₃ i'.succ - binBoundaries v₃ i'.castSucc)) : ℕ), by
      have := (σ.slot (binSizes v₃ i' - 1) ((x 3 - binBoundaries v₃ i'.castSucc) /
        (binBoundaries v₃ i'.succ - binBoundaries v₃ i'.castSucc))).isLt
      have := binHiIdx_le_n v₃ i'; have := binSizes_def v₃ i'; omega⟩
    have hk_lt : (1 : Fin 4) < k₃ := by
      have h0 : (k₃ : ℕ) ≠ 0 := fun e ↦ by
        have h := hk3'.1; rw [show k₃ = 0 from Fin.ext e, hv3_e] at h; simp at h
      have h1 : (k₃ : ℕ) ≠ 1 := fun e ↦ by
        have h := hk3'.1; rw [show k₃ = 1 from Fin.ext e, hv3_e] at h; simp at h
      exact Fin.lt_def.2 (by omega)
    have hv3_1 : v₃.entries 1 = some (x 0) := by simp [hv3_e]
    have hlt := (hk3'.2.2 hv3_1).1 hk_lt
    linarith [hx3.2, hx0.1]
  obtain ⟨g₃, hg₃, hinv⟩ := gridPlayPrefix_rowMajor_invariant 2 σ x 3 (by decide) v₃ hp3
  have hc0 : γ.choose 0 (by decide) (fun j ↦ x ⟨j.1, by omega⟩) (x 0) = (0, 1) := by
    rw [rowMajorGridStrategy_choose]
    have hp0 : playPrefix1D σ 4 0 (fun j ↦ x ⟨j.1, by omega⟩) = some v₀ :=
      playPrefix1D_zero σ 4 _
    rw [hp0, Option.bind_some, hch0]
    exact Prod.ext (Fin.ext (by rw [rowMajorCell_fst_val]; decide))
      (Fin.ext (by rw [rowMajorCell_snd_val]; decide))
  have hc1 : γ.choose 1 (by decide) (fun j ↦ x ⟨j.1, by omega⟩) (x 1) = (0, 0) := by
    rw [rowMajorGridStrategy_choose, playPrefix1D_eq_playPrefix σ x (by decide : 1 ≤ 4), hp1,
      Option.bind_some, hch1]
    exact Prod.ext (Fin.ext (by rw [rowMajorCell_fst_val]; decide))
      (Fin.ext (by rw [rowMajorCell_snd_val]; decide))
  have hc2 : γ.choose 2 (by decide) (fun j ↦ x ⟨j.1, by omega⟩) (x 2) = (1, 1) := by
    rw [rowMajorGridStrategy_choose, playPrefix1D_eq_playPrefix σ x (by decide : 2 ≤ 4), hp2,
      Option.bind_some, hch2]
    exact Prod.ext (Fin.ext (by rw [rowMajorCell_fst_val]; decide))
      (Fin.ext (by rw [rowMajorCell_snd_val]; decide))
  have hc3 : γ'.choose 3 (by decide) (fun j ↦ x ⟨j.1, by omega⟩) (x ⟨3, by decide⟩) = (1, 0) :=
    rowMajorFallbackGridStrategy2_choose_three_of_ne σ _ _ hc0 hc1 hc2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h00 : g₃.entries 0 0 = some (x 1) := by
    rw [hinv (0, 0), show rowMajorIdx (0, 0) = (0 : Fin 4) from
      Fin.ext (by rw [rowMajorIdx_val]; decide)]
    simp [hv3_e]
  have h10 : g₃.entries 1 0 = none := by
    rw [hinv (1, 0), show rowMajorIdx (1, 0) = (2 : Fin 4) from
      Fin.ext (by rw [rowMajorIdx_val]; decide)]
    simp [hv3_e]
  have h11 : g₃.entries 1 1 = some (x 2) := by
    rw [hinv (1, 1), show rowMajorIdx (1, 1) = (3 : Fin 4) from
      Fin.ext (by rw [rowMajorIdx_val]; decide)]
    simp [hv3_e]
  have hcan3 : CanInsertGrid g₃ 1 0 (x 3) := by
    rw [canInsertGrid_iff]; refine ⟨h10, hx₃_oo, ?_, ?_⟩
    · intro i₁ j₁ z hi hj h; fin_cases i₁ <;> fin_cases j₁
      · exact Option.some.inj (h00.symm.trans h) ▸ hx13
      · exact absurd hj (by decide)
      · have := h10.symm.trans h; cases this
      · exact absurd hj (by decide)
    · intro i₂ j₂ z hi hj h; fin_cases i₂ <;> fin_cases j₂
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · have := h10.symm.trans h; cases this
      · exact Option.some.inj (h11.symm.trans h) ▸ hx32
  have hgp4 : gridPlayPrefix 2 γ' x 4 = some (insertGrid g₃ 1 0 (x 3) hcan3) := by
    rw [gridPlayPrefix_succ 2 γ' x (by decide : 3 < 4),
      gridPlayPrefix_two_fallback_eq_prefix3 σ x, hg₃, Option.bind_some]
    dsimp only; rw [hc3]; exact gridPlayStep_eq_some_of_canInsert hcan3
  exact ⟨hnot_win, by rw [gridSequenceWin_def, hgp4]; rfl⟩

/-- The `2 × 2` blind grid game is strictly easier than the `4`-number 1D blind sequencing game:
`optimalWinProb 4 < gridWinProb 2 (rowMajorFallbackGridStrategy2
optimalCutoffStrategy.toBlindStrategy)`. -/
theorem optimalWinProb_four_lt_gridWinProb_two :
    optimalWinProb 4 <
      gridWinProb 2 (rowMajorFallbackGridStrategy2 optimalCutoffStrategy.toBlindStrategy) := by
  let σ := optimalCutoffStrategy.toBlindStrategy
  let γ' := rowMajorFallbackGridStrategy2 σ
  let α₁ := rtCutoff optimalWinProb 3 ⟨0, by decide⟩
  let α₂ := rtCutoff optimalWinProb 3 ⟨1, by decide⟩
  have hα₁ := rtCutoff_mem_Ioo (fun j _ ↦ optimalWinProb_pos j) (⟨0, by decide⟩ : Fin 3)
  have hα₂ := rtCutoff_mem_Ioo (fun j _ ↦ optimalWinProb_pos j) (⟨1, by decide⟩ : Fin 3)
  have hα₁₂ : α₁ < α₂ := strictMono_rtCutoff_optimalWinProb_three (Fin.lt_def.2 (by decide))
  let s : Fin 4 → Set ℝ := ![Ioo α₁ α₂, Ioo 0 (α₁ / 2), Ioo ((1 + α₂) / 2) 1, Ioo (α₁ / 2) α₁]
  let B : Set (Fin 4 → ℝ) := Set.univ.pi s
  have hBm : MeasurableSet B :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo
  have hBpos : 0 < (uniformPiMeasure 4).real B := by
    rw [measureReal_def, uniformPiMeasure_pi, ENNReal.toReal_prod]
    refine Finset.prod_pos fun i _ ↦ ?_; rw [← measureReal_def]; fin_cases i
    · exact uniformMeasure_real_Ioo_of_subset hα₁.1.le hα₂.2.le hα₁₂
    · exact uniformMeasure_real_Ioo_of_subset le_rfl (by linarith [hα₁.2]) (by linarith [hα₁.1])
    · exact uniformMeasure_real_Ioo_of_subset (by linarith [hα₂.1]) le_rfl (by linarith [hα₂.2])
    · exact uniformMeasure_real_Ioo_of_subset (by linarith [hα₁.1]) hα₁.2.le (by linarith [hα₁.1])
  let W₁ : Set (Fin 4 → ℝ) := {x | blindSequenceWin 4 σ x}
  let W₂ : Set (Fin 4 → ℝ) := {x | gridSequenceWin 2 γ' x}
  have hsub : W₁ ∪ B ⊆ W₂ := by
    rintro x (hx | hx)
    · exact blindSequenceWin_four_imp_gridSequenceWin_fallback σ x hx
    · rw [Set.mem_univ_pi] at hx
      exact (strict_easiness_box_mem_witness x (hx 0) (hx 1) (hx 2) (hx 3)).2
  have hdisj : Disjoint W₁ B := Set.disjoint_left.2 fun x hx₁ hxB ↦ by
    rw [Set.mem_univ_pi] at hxB
    exact (strict_easiness_box_mem_witness x (hxB 0) (hxB 1) (hxB 2) (hxB 3)).1 hx₁
  have hle : (uniformPiMeasure 4).real (W₁ ∪ B) ≤ (uniformPiMeasure 4).real W₂ :=
    measureReal_mono hsub (measure_ne_top _ _)
  rw [measureReal_union hdisj hBm] at hle
  change (uniformPiMeasure 4).real W₁ + (uniformPiMeasure 4).real B ≤ (uniformPiMeasure 4).real W₂
    at hle
  rw [← winProb_optimalCutoffStrategy 4, winProb_def, gridWinProb_def]
  change (uniformPiMeasure 4).real W₁ < (uniformPiMeasure 4).real W₂; linarith

end Papers.arxiv_2311_16084
