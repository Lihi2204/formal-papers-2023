module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2302_13414.OptimalDeviation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Min-Max Characterization and Multiple Cost Functions (Section 4)

Unconstrained multi-cost min-max characterization of the minimum weighted span and the two-cost
counterexample from Section 4 of Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga,
*Newton-type algorithms for inverse optimization II: weighted span objective* (`arXiv:2302.13414`,
2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.omega1Set`, `Papers.arxiv_2302_13414.omega2Set`,
  `Papers.arxiv_2302_13414.omega1Bot`, `Papers.arxiv_2302_13414.omega2Bot`,
  `Papers.arxiv_2302_13414.minSpanFormula`: lower-bound sets `ω₁` and `ω₂`, their `WithBot ℝ`
  suprema, and the min-max formula `max {0, ω₁, ω₂}`.
- `Papers.arxiv_2302_13414.invWeightSum_sdiff_pos_of_eq`,
  `Papers.arxiv_2302_13414.omega2_denom_pos`: strict positivity of all denominators appearing
  in `omega1Set` and `omega2Set`.
- `Papers.arxiv_2302_13414.bddAbove_omega1Set`,
  `Papers.arxiv_2302_13414.bddAbove_omega2Set`,
  `Papers.arxiv_2302_13414.minSpanFormula_le_weightedSpan`: boundedness above and lower-bound
  validity of `minSpanFormula` for every feasible deviation vector.
- `Papers.arxiv_2302_13414.thm_inv_min_cost_span_minmax`,
  `Papers.arxiv_2302_13414.thm_inv_min_cost_span_minmax_fin`: min-max theorem for arbitrary
  and finite cost-function families in the unconstrained setting.
- `Papers.arxiv_2302_13414.fig_multiple_counterexample`: concrete two-cost counterexample on
  `Fin 6` showing that individual optimal deviation vectors need not be mutually feasible.

## Source correspondence

- `main_part_2.tex`, Section 4 (`sec:minmax`):
   (`thm_inv_min_cost_span_minmax`,
  `thm_inv_min_cost_span_minmax_fin`),  (`fig_multiple_counterexample`).

## Formalization Notes

None in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Lower-bound sets, min-max formula, and denominator positivity -/

section Definitions

variable {S J : Type*} [DecidableEq S]

/-- First lower-bound set `ω₁` in the min-max characterization: ratios
`(c^j(F*) - c^j(F'')) / (1/w)(F* \ F'')` over `j : J` and `F'' ∈ ℱ \ {F*}` with
`(1/w)(F'') = (1/w)(F*)`. -/
def omega1Set (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ)
    (w : S → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (j : J) (F'' : Finset S),
      F'' ∈ ℱ ∧ F'' ≠ FStar ∧ invWeightSum w F'' = invWeightSum w FStar ∧
        r = (setCost (c j) FStar - setCost (c j) F'') / invWeightSum w (FStar \ F'') }

/-- Second lower-bound set `ω₂` in the min-max characterization, pairing solutions
`F', F''' ∈ ℱ` with `(1/w)(F') < (1/w)(F*) < (1/w)(F''')` across indices `j₁, j₂ : J`. -/
def omega2Set (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ)
    (w : S → ℝ) : Set ℝ :=
  { r : ℝ | ∃ (j₁ j₂ : J) (F' F''' : Finset S),
      F' ∈ ℱ ∧ F''' ∈ ℱ ∧
        invWeightSum w F' < invWeightSum w FStar ∧
        invWeightSum w FStar < invWeightSum w F''' ∧
        r = ((setCost (c j₁) FStar - setCost (c j₁) F') /
              (invWeightSum w FStar - invWeightSum w F') -
             (setCost (c j₂) FStar - setCost (c j₂) F''') /
              (invWeightSum w FStar - invWeightSum w F''')) /
            (invWeightSum w (FStar \ F') / (invWeightSum w FStar - invWeightSum w F') -
             invWeightSum w (FStar \ F''') / (invWeightSum w FStar - invWeightSum w F''')) }

/-- `WithBot ℝ`-valued supremum of `omega1Set`, equal to `⊥` when `omega1Set` is empty. -/
noncomputable def omega1Bot (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ)
    (w : S → ℝ) : WithBot ℝ :=
  @ite (WithBot ℝ) (omega1Set ℱ FStar c w).Nonempty (Classical.propDecidable _)
    (sSup (omega1Set ℱ FStar c w) : ℝ) ⊥

/-- `WithBot ℝ`-valued supremum of `omega2Set`, equal to `⊥` when `omega2Set` is empty. -/
noncomputable def omega2Bot (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ)
    (w : S → ℝ) : WithBot ℝ :=
  @ite (WithBot ℝ) (omega2Set ℱ FStar c w).Nonempty (Classical.propDecidable _)
    (sSup (omega2Set ℱ FStar c w) : ℝ) ⊥

/-- The min-max formula `max {0, ω₁, ω₂}` for the unconstrained minimum weighted span. -/
noncomputable def minSpanFormula (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ)
    (w : S → ℝ) : ℝ :=
  max 0 (max (WithBot.unbotD 0 (omega1Bot ℱ FStar c w))
    (WithBot.unbotD 0 (omega2Bot ℱ FStar c w)))

lemma omega1Set_def (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ) (w : S → ℝ) :
    omega1Set ℱ FStar c w =
      { r : ℝ | ∃ (j : J) (F'' : Finset S),
          F'' ∈ ℱ ∧ F'' ≠ FStar ∧ invWeightSum w F'' = invWeightSum w FStar ∧
            r = (setCost (c j) FStar - setCost (c j) F'') / invWeightSum w (FStar \ F'') } :=
  rfl

lemma omega2Set_def (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ) (w : S → ℝ) :
    omega2Set ℱ FStar c w =
      { r : ℝ | ∃ (j₁ j₂ : J) (F' F''' : Finset S),
          F' ∈ ℱ ∧ F''' ∈ ℱ ∧
            invWeightSum w F' < invWeightSum w FStar ∧
            invWeightSum w FStar < invWeightSum w F''' ∧
            r = ((setCost (c j₁) FStar - setCost (c j₁) F') /
                  (invWeightSum w FStar - invWeightSum w F') -
                 (setCost (c j₂) FStar - setCost (c j₂) F''') /
                  (invWeightSum w FStar - invWeightSum w F''')) /
                (invWeightSum w (FStar \ F') / (invWeightSum w FStar - invWeightSum w F') -
                 invWeightSum w (FStar \ F''') / (invWeightSum w FStar - invWeightSum w F''')) } :=
  rfl

@[simp] lemma mem_omega1Set_iff {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ}
    {w : S → ℝ} {r : ℝ} :
    r ∈ omega1Set ℱ FStar c w ↔
      ∃ (j : J) (F'' : Finset S),
        F'' ∈ ℱ ∧ F'' ≠ FStar ∧ invWeightSum w F'' = invWeightSum w FStar ∧
          r = (setCost (c j) FStar - setCost (c j) F'') / invWeightSum w (FStar \ F'') :=
  Iff.rfl

@[simp] lemma mem_omega2Set_iff {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ}
    {w : S → ℝ} {r : ℝ} :
    r ∈ omega2Set ℱ FStar c w ↔
      ∃ (j₁ j₂ : J) (F' F''' : Finset S),
        F' ∈ ℱ ∧ F''' ∈ ℱ ∧
          invWeightSum w F' < invWeightSum w FStar ∧
          invWeightSum w FStar < invWeightSum w F''' ∧
          r = ((setCost (c j₁) FStar - setCost (c j₁) F') /
                (invWeightSum w FStar - invWeightSum w F') -
               (setCost (c j₂) FStar - setCost (c j₂) F''') /
                (invWeightSum w FStar - invWeightSum w F''')) /
              (invWeightSum w (FStar \ F') / (invWeightSum w FStar - invWeightSum w F') -
               invWeightSum w (FStar \ F''') / (invWeightSum w FStar - invWeightSum w F''')) :=
  Iff.rfl

@[simp] lemma omega1Bot_of_nonempty {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (h : (omega1Set ℱ FStar c w).Nonempty) :
    omega1Bot ℱ FStar c w = (sSup (omega1Set ℱ FStar c w) : ℝ) := by
  unfold omega1Bot
  split_ifs
  rfl

@[simp] lemma omega1Bot_of_not_nonempty {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (h : ¬(omega1Set ℱ FStar c w).Nonempty) :
    omega1Bot ℱ FStar c w = ⊥ := by
  unfold omega1Bot
  split_ifs
  rfl

@[simp] lemma omega2Bot_of_nonempty {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (h : (omega2Set ℱ FStar c w).Nonempty) :
    omega2Bot ℱ FStar c w = (sSup (omega2Set ℱ FStar c w) : ℝ) := by
  unfold omega2Bot
  split_ifs
  rfl

@[simp] lemma omega2Bot_of_not_nonempty {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (h : ¬(omega2Set ℱ FStar c w).Nonempty) :
    omega2Bot ℱ FStar c w = ⊥ := by
  unfold omega2Bot
  split_ifs
  rfl

lemma omega1Bot_def (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ) (w : S → ℝ)
    [Decidable (omega1Set ℱ FStar c w).Nonempty] :
    omega1Bot ℱ FStar c w =
      if (omega1Set ℱ FStar c w).Nonempty then
        ((sSup (omega1Set ℱ FStar c w) : ℝ) : WithBot ℝ)
      else ⊥ := by
  by_cases h : (omega1Set ℱ FStar c w).Nonempty
  · simp [h]
  · simp [h]

lemma omega2Bot_def (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ) (w : S → ℝ)
    [Decidable (omega2Set ℱ FStar c w).Nonempty] :
    omega2Bot ℱ FStar c w =
      if (omega2Set ℱ FStar c w).Nonempty then
        ((sSup (omega2Set ℱ FStar c w) : ℝ) : WithBot ℝ)
      else ⊥ := by
  by_cases h : (omega2Set ℱ FStar c w).Nonempty
  · simp [h]
  · simp [h]

lemma minSpanFormula_def (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ) (w : S → ℝ) :
    minSpanFormula ℱ FStar c w =
      max 0 (max (WithBot.unbotD 0 (omega1Bot ℱ FStar c w))
        (WithBot.unbotD 0 (omega2Bot ℱ FStar c w))) :=
  rfl

@[simp] lemma minSpanFormula_nonneg (ℱ : Set (Finset S)) (FStar : Finset S) (c : J → S → ℝ)
    (w : S → ℝ) : 0 ≤ minSpanFormula ℱ FStar c w :=
  le_max_left _ _

@[simp] lemma minSpanFormula_eq_zero_of_bot {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (h1 : omega1Bot ℱ FStar c w = ⊥)
    (h2 : omega2Bot ℱ FStar c w = ⊥) :
    minSpanFormula ℱ FStar c w = 0 := by
  simp [minSpanFormula_def, h1, h2]

@[simp] lemma omega1Set_of_isEmpty [IsEmpty J] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c : J → S → ℝ) (w : S → ℝ) : omega1Set ℱ FStar c w = ∅ := by
  ext r
  simp only [mem_omega1Set_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j
  exact isEmptyElim j

@[simp] lemma omega2Set_of_isEmpty [IsEmpty J] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c : J → S → ℝ) (w : S → ℝ) : omega2Set ℱ FStar c w = ∅ := by
  ext r
  simp only [mem_omega2Set_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j
  exact isEmptyElim j

lemma omega1Bot_of_isEmpty [IsEmpty J] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c : J → S → ℝ) (w : S → ℝ) : omega1Bot ℱ FStar c w = ⊥ := by
  simp [omega1Bot_of_not_nonempty]

lemma omega2Bot_of_isEmpty [IsEmpty J] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c : J → S → ℝ) (w : S → ℝ) : omega2Bot ℱ FStar c w = ⊥ := by
  simp [omega2Bot_of_not_nonempty]

lemma minSpanFormula_of_isEmpty [IsEmpty J] (ℱ : Set (Finset S)) (FStar : Finset S)
    (c : J → S → ℝ) (w : S → ℝ) : minSpanFormula ℱ FStar c w = 0 := by
  simp

/-- If `F'' ≠ F*` and `(1/w)(F'') = (1/w)(F*)`, then `(1/w)(F* \ F'') > 0`. -/
theorem invWeightSum_sdiff_pos_of_eq {FStar F'' : Finset S} {w : S → ℝ}
    (hw : ∀ s, 0 < w s) (hne : F'' ≠ FStar)
    (heq : invWeightSum w F'' = invWeightSum w FStar) :
    0 < invWeightSum w (FStar \ F'') := by
  have hdiff := invWeightSum_sub_invWeightSum w FStar F''
  have hsub : invWeightSum w (FStar \ F'') = invWeightSum w (F'' \ FStar) := by linarith
  have hne_zero : invWeightSum w (FStar \ F'') ≠ 0 := by
    intro h0
    have h0' : invWeightSum w (F'' \ FStar) = 0 := by linarith
    have hs1 : FStar \ F'' = ∅ := (invWeightSum_eq_zero_iff hw).mp h0
    have hs2 : F'' \ FStar = ∅ := (invWeightSum_eq_zero_iff hw).mp h0'
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs2)
      (Finset.sdiff_eq_empty_iff_subset.mp hs1))
  exact lt_of_le_of_ne (invWeightSum_nonneg hw (FStar \ F'')) hne_zero.symm

/-- For `(1/w)(F') < (1/w)(F*) < (1/w)(F''')`, the denominator in `omega2Set` is at least `1`,
hence strictly positive. -/
theorem omega2_denom_pos {FStar F' F''' : Finset S} {w : S → ℝ}
    (hw : ∀ s, 0 < w s) (hlt : invWeightSum w F' < invWeightSum w FStar)
    (hgt : invWeightSum w FStar < invWeightSum w F''') :
    1 ≤ invWeightSum w (FStar \ F') / (invWeightSum w FStar - invWeightSum w F') -
      invWeightSum w (FStar \ F''') / (invWeightSum w FStar - invWeightSum w F''') ∧
    0 < invWeightSum w (FStar \ F') / (invWeightSum w FStar - invWeightSum w F') -
      invWeightSum w (FStar \ F''') / (invWeightSum w FStar - invWeightSum w F''') := by
  have hpos1 : 0 < invWeightSum w FStar - invWeightSum w F' := sub_pos.mpr hlt
  have hneg2 : invWeightSum w FStar - invWeightSum w F''' < 0 := sub_neg.mpr hgt
  have hdiff1 := invWeightSum_sub_invWeightSum w FStar F'
  have hnonneg1 : 0 ≤ invWeightSum w (F' \ FStar) := invWeightSum_nonneg hw _
  have hle1 : invWeightSum w FStar - invWeightSum w F' ≤ invWeightSum w (FStar \ F') := by
    linarith
  have hterm1 : 1 ≤ invWeightSum w (FStar \ F') / (invWeightSum w FStar - invWeightSum w F') :=
    (one_le_div hpos1).mpr hle1
  have hnonneg2 : 0 ≤ invWeightSum w (FStar \ F''') := invWeightSum_nonneg hw _
  have hterm2 :
      invWeightSum w (FStar \ F''') / (invWeightSum w FStar - invWeightSum w F''') ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hnonneg2 hneg2.le
  have hge1 :
      1 ≤ invWeightSum w (FStar \ F') / (invWeightSum w FStar - invWeightSum w F') -
        invWeightSum w (FStar \ F''') / (invWeightSum w FStar - invWeightSum w F''') := by
    linarith
  exact ⟨hge1, lt_of_lt_of_le zero_lt_one hge1⟩

lemma le_minSpanFormula_of_mem_omega1Set {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (hbdd : BddAbove (omega1Set ℱ FStar c w))
    {r : ℝ} (hr : r ∈ omega1Set ℱ FStar c w) :
    r ≤ minSpanFormula ℱ FStar c w := by
  have hne : (omega1Set ℱ FStar c w).Nonempty := ⟨r, hr⟩
  have h1 : r ≤ sSup (omega1Set ℱ FStar c w) := le_csSup hbdd hr
  have h2 : sSup (omega1Set ℱ FStar c w) = WithBot.unbotD 0 (omega1Bot ℱ FStar c w) := by
    rw [omega1Bot_of_nonempty hne, WithBot.unbotD_coe]
  rw [minSpanFormula_def, ← h2]
  exact h1.trans (le_trans (le_max_left _ _) (le_max_right _ _))

lemma le_minSpanFormula_of_mem_omega2Set {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (hbdd : BddAbove (omega2Set ℱ FStar c w))
    {r : ℝ} (hr : r ∈ omega2Set ℱ FStar c w) :
    r ≤ minSpanFormula ℱ FStar c w := by
  have hne : (omega2Set ℱ FStar c w).Nonempty := ⟨r, hr⟩
  have h1 : r ≤ sSup (omega2Set ℱ FStar c w) := le_csSup hbdd hr
  have h2 : sSup (omega2Set ℱ FStar c w) = WithBot.unbotD 0 (omega2Bot ℱ FStar c w) := by
    rw [omega2Bot_of_nonempty hne, WithBot.unbotD_coe]
  rw [minSpanFormula_def, ← h2]
  exact h1.trans (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma minSpanFormula_of_empty_fstar (ℱ : Set (Finset S)) (c : J → S → ℝ) {w : S → ℝ}
    (hw : ∀ s, 0 < w s) : minSpanFormula ℱ ∅ c w = 0 := by
  have h1 : omega1Set ℱ ∅ c w = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro r ⟨j, F'', _, hne, heq, _⟩
    rw [invWeightSum_empty] at heq
    exact hne ((invWeightSum_eq_zero_iff hw).mp heq)
  have h2 : omega2Set ℱ ∅ c w = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro r ⟨j₁, j₂, F', F''', _, _, hlt, _⟩
    rw [invWeightSum_empty] at hlt
    exact absurd hlt (not_lt.mpr (invWeightSum_nonneg hw F'))
  rw [minSpanFormula_def, omega1Bot_of_not_nonempty (by simp [h1]),
    omega2Bot_of_not_nonempty (by simp [h2])]
  simp

end Definitions

/-! ### Min-max theorem for unconstrained multiple-cost inverse optimization -/

section MinMax

variable {S J : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

omit [Fintype S] [Nonempty S] in
private lemma canonDev_unconstrained_cost_le {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} {δ Δ : ℝ}
    (hcanon : IsMultiFeasibleDeviation ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤)
      (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ Δ))
    (j : J) {F : Finset S} (hF : F ∈ ℱ) :
    setCost (c j) FStar - setCost (c j) F - δ * invWeightSum w (FStar \ F) -
      Δ * (invWeightSum w FStar - invWeightSum w F) ≤ 0 := by
  have hj := (hcanon.1 j).2 F hF
  rw [← sub_nonpos, setCost_sub_canonDev_unconstrained] at hj
  exact hj

private lemma mem_omega1Set_le_of_feasible {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} {q : S → ℝ} (hw : ∀ s, 0 < w s)
    (hq : IsMultiFeasibleDeviation ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤) q)
    {r : ℝ} (hr : r ∈ omega1Set ℱ FStar c w) :
    r ≤ weightedSpan w q := by
  obtain ⟨j, F'', hF'', hne, heq, rfl⟩ := hr
  have hcanon := isMultiFeasibleDeviation_canonDev_of_feasible hw hq
  let Δ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * q s)
  let δ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * q s) - Δ
  have hj := canonDev_unconstrained_cost_le hcanon.1 j hF''
  have hdiff0 : invWeightSum w FStar - invWeightSum w F'' = 0 := sub_eq_zero.mpr heq.symm
  rw [hdiff0, mul_zero, sub_zero] at hj
  have hpos := invWeightSum_sdiff_pos_of_eq hw hne heq
  have hle : (setCost (c j) FStar - setCost (c j) F'') / invWeightSum w (FStar \ F'') ≤ δ :=
    (div_le_iff₀ hpos).mpr (by linarith)
  have hδ : δ = weightedSpan w q := by rw [weightedSpan_def]
  exact hle.trans_eq hδ

omit [Fintype S] [Nonempty S] in
private lemma sub_mul_div_eq (a b c d : ℝ) : (a - b * c) / d = a / d - b * (c / d) := by
  rw [sub_div, mul_div_assoc]

private lemma mem_omega2Set_le_of_feasible {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} {q : S → ℝ} (hw : ∀ s, 0 < w s)
    (hq : IsMultiFeasibleDeviation ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤) q)
    {r : ℝ} (hr : r ∈ omega2Set ℱ FStar c w) :
    r ≤ weightedSpan w q := by
  obtain ⟨j₁, j₂, F', F''', hF', hF''', hlt, hgt, rfl⟩ := hr
  have hcanon := isMultiFeasibleDeviation_canonDev_of_feasible hw hq
  let Δ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * q s)
  let δ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * q s) - Δ
  have hj1 := canonDev_unconstrained_cost_le hcanon.1 j₁ hF'
  have hj2 := canonDev_unconstrained_cost_le hcanon.1 j₂ hF'''
  have h1 : (setCost (c j₁) FStar - setCost (c j₁) F' - δ * invWeightSum w (FStar \ F')) /
      (invWeightSum w FStar - invWeightSum w F') ≤ Δ :=
    (div_le_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)
  have h2 : Δ ≤ (setCost (c j₂) FStar - setCost (c j₂) F''' -
      δ * invWeightSum w (FStar \ F''')) / (invWeightSum w FStar - invWeightSum w F''') :=
    (le_div_iff_of_neg (sub_neg.mpr hgt)).mpr (by linarith)
  rw [sub_mul_div_eq] at h1 h2
  have hle : ((setCost (c j₁) FStar - setCost (c j₁) F') /
        (invWeightSum w FStar - invWeightSum w F') -
       (setCost (c j₂) FStar - setCost (c j₂) F''') /
        (invWeightSum w FStar - invWeightSum w F''')) /
      (invWeightSum w (FStar \ F') / (invWeightSum w FStar - invWeightSum w F') -
       invWeightSum w (FStar \ F''') / (invWeightSum w FStar - invWeightSum w F''')) ≤ δ :=
    (div_le_iff₀ (omega2_denom_pos hw hlt hgt).2).mpr (by linarith)
  exact hle.trans_eq (by rw [weightedSpan_def])

omit [Fintype S] [Nonempty S] in
/-- Whenever an unconstrained multi-cost inverse optimization problem is feasible, `omega1Set` is
bounded above. -/
theorem bddAbove_omega1Set [Finite S] {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hfeas : IsMultiFeasibleProblem ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤)) :
    BddAbove (omega1Set ℱ FStar c w) := by
  by_cases hS : Nonempty S
  · let _ : Fintype S := Fintype.ofFinite S
    obtain ⟨q, hq⟩ := hfeas
    exact ⟨weightedSpan w q, fun _ hr ↦ mem_omega1Set_le_of_feasible hw hq hr⟩
  · rw [not_nonempty_iff] at hS
    have h1 : omega1Set ℱ FStar c w = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r ⟨_, F'', _, hne, _⟩
      exact hne (Subsingleton.elim F'' FStar)
    rw [h1]
    exact bddAbove_empty

omit [Fintype S] [Nonempty S] in
/-- Whenever an unconstrained multi-cost inverse optimization problem is feasible, `omega2Set` is
bounded above. -/
theorem bddAbove_omega2Set [Finite S] {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hfeas : IsMultiFeasibleProblem ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤)) :
    BddAbove (omega2Set ℱ FStar c w) := by
  by_cases hS : Nonempty S
  · let _ : Fintype S := Fintype.ofFinite S
    obtain ⟨q, hq⟩ := hfeas
    exact ⟨weightedSpan w q, fun _ hr ↦ mem_omega2Set_le_of_feasible hw hq hr⟩
  · rw [not_nonempty_iff] at hS
    have h2 : omega2Set ℱ FStar c w = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r ⟨_, _, F', _, _, _, hlt, _⟩
      rw [Subsingleton.elim F' FStar] at hlt
      exact lt_irrefl _ hlt
    rw [h2]
    exact bddAbove_empty

/-- Every unconstrained feasible deviation vector `q` has `weightedSpan w q ≥ minSpanFormula`. -/
theorem minSpanFormula_le_weightedSpan {ℱ : Set (Finset S)} {FStar : Finset S}
    {c : J → S → ℝ} {w : S → ℝ} {q : S → ℝ} (hw : ∀ s, 0 < w s)
    (hq : IsMultiFeasibleDeviation ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤) q) :
    minSpanFormula ℱ FStar c w ≤ weightedSpan w q := by
  rw [minSpanFormula_def]
  refine max_le (weightedSpan_nonneg w q) (max_le ?_ ?_)
  · by_cases h1 : (omega1Set ℱ FStar c w).Nonempty
    · rw [omega1Bot_of_nonempty h1, WithBot.unbotD_coe]
      exact csSup_le h1 fun _ hr ↦ mem_omega1Set_le_of_feasible hw hq hr
    · rw [omega1Bot_of_not_nonempty h1, WithBot.unbotD_bot]
      exact weightedSpan_nonneg w q
  · by_cases h2 : (omega2Set ℱ FStar c w).Nonempty
    · rw [omega2Bot_of_nonempty h2, WithBot.unbotD_coe]
      exact csSup_le h2 fun _ hr ↦ mem_omega2Set_le_of_feasible hw hq hr
    · rw [omega2Bot_of_not_nonempty h2, WithBot.unbotD_bot]
      exact weightedSpan_nonneg w q

omit [Nonempty S] in
private lemma minSpanFormula_of_univ_fstar (ℱ : Set (Finset S)) (c : J → S → ℝ) {w : S → ℝ}
    (hw : ∀ s, 0 < w s) : minSpanFormula ℱ Finset.univ c w = 0 := by
  have h1 : omega1Set ℱ Finset.univ c w = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro r ⟨j, F'', _, hne, heq, _⟩
    have hss : F'' ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
    exact absurd heq (ne_of_lt (invWeightSum_lt_of_ssubset hw hss))
  have h2 : omega2Set ℱ Finset.univ c w = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro r ⟨j₁, j₂, F', F''', _, _, _, hgt, _⟩
    have hle : invWeightSum w F''' ≤ invWeightSum w Finset.univ :=
      invWeightSum_le_of_subset hw (Finset.subset_univ F''')
    exact absurd hgt (not_lt.mpr hle)
  rw [minSpanFormula_def, omega1Bot_of_not_nonempty (by simp [h1]),
    omega2Bot_of_not_nonempty (by simp [h2])]
  simp

private lemma weightedSpan_canonDev_zero (FStar : Finset S) {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (Δ : ℝ) :
    weightedSpan w (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) 0 Δ) = 0 := by
  have hconst : ∀ s, w s * canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) 0 Δ s = Δ := by
    intro s
    rw [canonDev_unconstrained]
    split_ifs <;> simp [mul_div_cancel₀ _ (hw s).ne']
  have hub : weightedSpan w (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) 0 Δ) ≤ 0 := by
    have h := weightedSpan_le_of_bounds (fun s ↦ (hconst s).ge) (fun s ↦ (hconst s).le)
    linarith
  exact le_antisymm hub (weightedSpan_nonneg w _)

private lemma exists_canonDev_minSpanFormula
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ} {w : S → ℝ}
    (hw : ∀ s, 0 < w s)
    (hfeas : IsMultiFeasibleProblem ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤)) :
    ∃ D : ℝ,
      IsMultiFeasibleDeviation ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤)
        (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) (minSpanFormula ℱ FStar c w) D) ∧
      weightedSpan w
        (canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) (minSpanFormula ℱ FStar c w) D) =
        minSpanFormula ℱ FStar c w := by
  classical
  obtain ⟨q₀, hq₀⟩ := hfeas
  have hbdd1 : BddAbove (omega1Set ℱ FStar c w) := bddAbove_omega1Set hw ⟨q₀, hq₀⟩
  have hbdd2 : BddAbove (omega2Set ℱ FStar c w) := bddAbove_omega2Set hw ⟨q₀, hq₀⟩
  let d := minSpanFormula ℱ FStar c w
  let ratio (g : S → ℝ) (F : Finset S) : ℝ :=
    (setCost g FStar - setCost g F - d * invWeightSum w (FStar \ F)) /
      (invWeightSum w FStar - invWeightSum w F)
  let D1Set : Set ℝ :=
    { x : ℝ | ∃ (j : J) (F' : Finset S),
        F' ∈ ℱ ∧ invWeightSum w F' < invWeightSum w FStar ∧ x = ratio (c j) F' }
  let D2Set : Set ℝ :=
    { x : ℝ | ∃ (j : J) (F''' : Finset S),
        F''' ∈ ℱ ∧ invWeightSum w FStar < invWeightSum w F''' ∧ x = ratio (c j) F''' }
  have hD1_bdd : BddAbove D1Set := by
    by_cases h1 : D1Set.Nonempty
    · obtain ⟨_, _, F'₀, _, hlt₀, _⟩ := h1
      let S1 := Finset.univ.filter (fun F' : Finset S ↦ invWeightSum w F' < invWeightSum w FStar)
      have hS1 : S1.Nonempty := ⟨F'₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₀⟩⟩
      refine ⟨S1.sup' hS1 (ratio q₀), ?_⟩
      rintro x ⟨j, F', hF', hlt, rfl⟩
      have hj := (hq₀.1 j).2 F' hF'
      simp only [setCost_sub] at hj
      have hle : ratio (c j) F' ≤ ratio q₀ F' :=
        div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hlt).le
      exact hle.trans (Finset.le_sup' (ratio q₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    · rw [Set.not_nonempty_iff_eq_empty] at h1; rw [h1]; exact bddAbove_empty
  have hD2_bdd : BddBelow D2Set := by
    by_cases h2 : D2Set.Nonempty
    · obtain ⟨_, _, F'''₀, _, hgt₀, _⟩ := h2
      let S2 := Finset.univ.filter (fun F''' : Finset S ↦
        invWeightSum w FStar < invWeightSum w F''')
      have hS2 : S2.Nonempty := ⟨F'''₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt₀⟩⟩
      refine ⟨S2.inf' hS2 (ratio q₀), ?_⟩
      rintro x ⟨j, F''', hF''', hgt, rfl⟩
      have hj := (hq₀.1 j).2 F''' hF'''
      simp only [setCost_sub] at hj
      have hneg : invWeightSum w FStar - invWeightSum w F''' < 0 := sub_neg.mpr hgt
      have hle : ratio q₀ F''' ≤ ratio (c j) F''' := by
        dsimp only [ratio]; rw [le_div_iff_of_neg hneg, div_mul_cancel₀ _ hneg.ne]; linarith
      exact (Finset.inf'_le (ratio q₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)).trans hle
    · rw [Set.not_nonempty_iff_eq_empty] at h2; rw [h2]; exact bddBelow_empty
  let D : ℝ := if D1Set.Nonempty then sSup D1Set else if D2Set.Nonempty then sInf D2Set else 0
  refine ⟨D, ?_, ?_⟩
  · refine ⟨fun j ↦ ⟨(hq₀.1 j).1, fun F hF ↦ ?_⟩, fun s ↦ ⟨botLe_bot _, leTop_top _⟩⟩
    rw [← sub_nonpos, setCost_sub_canonDev_unconstrained]
    rcases lt_trichotomy (invWeightSum w F) (invWeightSum w FStar) with hlt | heq | hgt
    · have hD1 : D1Set.Nonempty := ⟨_, j, F, hF, hlt, rfl⟩
      have hD_eq : D = sSup D1Set := by dsimp [D]; split_ifs; rfl
      have hle : ratio (c j) F ≤ D := hD_eq ▸ le_csSup hD1_bdd ⟨j, F, hF, hlt, rfl⟩
      have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp hle
      linarith
    · have hdiff0 : invWeightSum w FStar - invWeightSum w F = 0 := sub_eq_zero.mpr heq.symm
      rw [hdiff0, mul_zero, sub_zero]
      by_cases hne : F = FStar
      · subst hne; simp
      · have hle := le_minSpanFormula_of_mem_omega1Set hbdd1 ⟨j, F, hF, hne, heq, rfl⟩
        have hmul := (div_le_iff₀ (invWeightSum_sdiff_pos_of_eq hw hne heq)).mp hle
        linarith
    · have hneg : invWeightSum w FStar - invWeightSum w F < 0 := sub_neg.mpr hgt
      have hle : D ≤ ratio (c j) F := by
        by_cases hD1 : D1Set.Nonempty
        · have hD_eq : D = sSup D1Set := by dsimp [D]; split_ifs; rfl
          rw [hD_eq]
          refine csSup_le hD1 ?_
          rintro _ ⟨j₁, F', hF', hlt, rfl⟩
          have hle_d : _ ≤ d :=
            le_minSpanFormula_of_mem_omega2Set hbdd2 ⟨j₁, j, F', F, hF', hF, hlt, hgt, rfl⟩
          have hmul := (div_le_iff₀ (omega2_denom_pos hw hlt hgt).2).mp hle_d
          dsimp only [ratio]; rw [sub_mul_div_eq, sub_mul_div_eq]; linarith
        · have hD_eq : D = sInf D2Set := by
            have hD2 : D2Set.Nonempty := ⟨_, j, F, hF, hgt, rfl⟩
            dsimp [D]; split_ifs; rfl
          exact hD_eq ▸ csInf_le hD2_bdd ⟨j, F, hF, hgt, rfl⟩
      have hmul := (le_div_iff_of_neg hneg).mp hle
      linarith
  · by_cases h1 : FStar.Nonempty
    · by_cases h2 : (Finset.univ \ FStar).Nonempty
      · exact weightedSpan_canonDev_unconstrained_eq h1 h2 hw (minSpanFormula_nonneg ℱ FStar c w)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
          Finset.univ_subset_iff] at h2
        subst h2; rw [minSpanFormula_of_univ_fstar ℱ c hw]
        exact weightedSpan_canonDev_zero Finset.univ hw D
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      subst h1; rw [minSpanFormula_of_empty_fstar ℱ c hw]
      exact weightedSpan_canonDev_zero ∅ hw D

/-- Min-max characterization of the minimum weighted span in the unconstrained multi-cost inverse
optimization setting: when feasible, the minimum weighted span is attained and equals
`minSpanFormula ℱ FStar c w`. -/
theorem thm_inv_min_cost_span_minmax
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : J → S → ℝ} {w : S → ℝ}
    (hw : ∀ s, 0 < w s)
    (hfeas : IsMultiFeasibleProblem ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤)) :
    (∃ p, IsMultiOptimalDeviation ℱ FStar c w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p ∧
        weightedSpan w p = minSpanFormula ℱ FStar c w) ∧
      (∀ p, IsMultiOptimalDeviation ℱ FStar c w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p →
        weightedSpan w p = minSpanFormula ℱ FStar c w) ∧
      (∀ q, IsMultiFeasibleDeviation ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤) q →
        minSpanFormula ℱ FStar c w ≤ weightedSpan w q) := by
  have hlower : ∀ q, IsMultiFeasibleDeviation ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤) q →
      minSpanFormula ℱ FStar c w ≤ weightedSpan w q :=
    fun _ hq ↦ minSpanFormula_le_weightedSpan hw hq
  have hexists : ∃ p, IsMultiOptimalDeviation ℱ FStar c w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p ∧
      weightedSpan w p = minSpanFormula ℱ FStar c w := by
    by_cases hJ : Nonempty J
    · obtain ⟨D, hfeas_D, hspan_D⟩ := exists_canonDev_minSpanFormula hw hfeas
      refine ⟨canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) (minSpanFormula ℱ FStar c w) D,
        ⟨hfeas_D, fun q hq ↦ hspan_D.le.trans (hlower q hq)⟩, hspan_D⟩
    · rw [not_nonempty_iff] at hJ
      have h0 : weightedSpan w (fun _ ↦ (0 : ℝ)) = 0 := by
        have hle := weightedSpan_le_of_bounds (w := w) (p := fun _ ↦ (0 : ℝ))
          (lo := 0) (hi := 0) (fun s ↦ by simp) (fun s ↦ by simp)
        exact le_antisymm (by linarith) (weightedSpan_nonneg w _)
      refine ⟨fun _ ↦ 0, ⟨⟨fun j ↦ isEmptyElim j, fun _ ↦ ⟨botLe_bot _, leTop_top _⟩⟩,
        fun q _ ↦ ?_⟩, ?_⟩
      · rw [h0]; exact weightedSpan_nonneg w q
      · rw [h0, minSpanFormula_of_isEmpty]
  refine ⟨hexists, fun p hp ↦ ?_, hlower⟩
  obtain ⟨p₀, hp₀, hspan₀⟩ := hexists
  exact le_antisymm ((hp.2 p₀ hp₀.1).trans_eq hspan₀) (hlower p hp.1)

/-- Specialization of `thm_inv_min_cost_span_minmax` to a finite family `{c^j}_{j ∈ Fin k}`
of `k` cost functions. -/
theorem thm_inv_min_cost_span_minmax_fin {k : ℕ}
    {ℱ : Set (Finset S)} {FStar : Finset S} {c : Fin k → S → ℝ} {w : S → ℝ}
    (hw : ∀ s, 0 < w s)
    (hfeas : IsMultiFeasibleProblem ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤)) :
    (∃ p, IsMultiOptimalDeviation ℱ FStar c w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p ∧
        weightedSpan w p = minSpanFormula ℱ FStar c w) ∧
      (∀ p, IsMultiOptimalDeviation ℱ FStar c w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p →
        weightedSpan w p = minSpanFormula ℱ FStar c w) ∧
      (∀ q, IsMultiFeasibleDeviation ℱ FStar c (fun _ ↦ ⊥) (fun _ ↦ ⊤) q →
        minSpanFormula ℱ FStar c w ≤ weightedSpan w q) :=
  thm_inv_min_cost_span_minmax hw hfeas

end MinMax

/-! ### Figure 1 counterexample (`fig:multiple`) -/

section Counterexample

private lemma fig_setCost_01 (f : Fin 6 → ℝ) :
    setCost f ({0, 1} : Finset (Fin 6)) = f 0 + f 1 := by
  rw [setCost_def, Finset.sum_pair (by decide)]

private lemma fig_setCost_2 (f : Fin 6 → ℝ) : setCost f ({2} : Finset (Fin 6)) = f 2 := by
  rw [setCost_def, Finset.sum_singleton]

private lemma fig_setCost_345 (f : Fin 6 → ℝ) :
    setCost f ({3, 4, 5} : Finset (Fin 6)) = f 3 + f 4 + f 5 := by
  rw [setCost_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring

private lemma fig_const_of_span_zero {w q : Fin 6 → ℝ} (hw : ∀ s, w s = 1)
    (h0 : weightedSpan w q ≤ 0) (s : Fin 6) : q s = q 0 := by
  have h1 := sub_le_weightedSpan w q s 0
  have h2 := sub_le_weightedSpan w q 0 s
  rw [hw s, hw 0, one_mul, one_mul] at h1 h2
  linarith

private lemma fig_feasible_c1_ineq {q : Fin 6 → ℝ}
    (hq : IsFeasibleDeviation ({{0, 1}, {2}, {3, 4, 5}} : Set (Finset (Fin 6))) {0, 1}
      (![1, 1, 0, 2, 2, 2] : Fin 6 → ℝ) (fun _ ↦ ⊥) (fun _ ↦ ⊤) q) :
    2 ≤ q 0 + q 1 - q 2 := by
  have hopt := hq.1.2 {2} (by simp)
  simp only [setCost_sub, fig_setCost_01, fig_setCost_2] at hopt
  norm_num at hopt; linarith

private lemma fig_feasible_c2_ineq {q : Fin 6 → ℝ}
    (hq : IsFeasibleDeviation ({{0, 1}, {2}, {3, 4, 5}} : Set (Finset (Fin 6))) {0, 1}
      (![1, 1, 5, 0, 0, 0] : Fin 6 → ℝ) (fun _ ↦ ⊥) (fun _ ↦ ⊤) q) :
    2 ≤ q 0 + q 1 - (q 3 + q 4 + q 5) := by
  have hopt := hq.1.2 {3, 4, 5} (by simp)
  simp only [setCost_sub, fig_setCost_01, fig_setCost_345] at hopt
  norm_num at hopt; linarith

/-- Concrete two-cost unconstrained instance on `Fin 6` showing that no optimal deviation vector for
`c₁` is feasible for `c₂` and vice versa, while `canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) 1 0` is
jointly optimal with weighted span `1 = minSpanFormula`. -/
theorem fig_multiple_counterexample :
    let FStar : Finset (Fin 6) := {0, 1}
    let ℱ : Set (Finset (Fin 6)) := {{0, 1}, {2}, {3, 4, 5}}
    let w : Fin 6 → ℝ := fun _ ↦ 1
    let c₁ : Fin 6 → ℝ := ![1, 1, 0, 2, 2, 2]
    let c₂ : Fin 6 → ℝ := ![1, 1, 5, 0, 0, 0]
    let p₁ := canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) 0 2
    let p₂ := canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) 0 (-2)
    let pJoint := canonDev FStar w (fun _ ↦ ⊥) (fun _ ↦ ⊤) 1 0
    (IsOptimalDeviation ℱ FStar c₁ w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p₁ ∧
      weightedSpan w p₁ = 0 ∧
      ∀ q, IsOptimalDeviation ℱ FStar c₁ w (fun _ ↦ ⊥) (fun _ ↦ ⊤) q →
        ¬IsFeasibleDeviation ℱ FStar c₂ (fun _ ↦ ⊥) (fun _ ↦ ⊤) q) ∧
    (IsOptimalDeviation ℱ FStar c₂ w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p₂ ∧
      weightedSpan w p₂ = 0 ∧
      ∀ q, IsOptimalDeviation ℱ FStar c₂ w (fun _ ↦ ⊥) (fun _ ↦ ⊤) q →
        ¬IsFeasibleDeviation ℱ FStar c₁ (fun _ ↦ ⊥) (fun _ ↦ ⊤) q) ∧
    (IsMultiOptimalDeviation ℱ FStar ![c₁, c₂] w (fun _ ↦ ⊥) (fun _ ↦ ⊤) pJoint ∧
      weightedSpan w pJoint = 1 ∧
      weightedSpan w pJoint = minSpanFormula ℱ FStar ![c₁, c₂] w) := by
  intro FStar ℱ w c₁ c₂ p₁ p₂ pJoint
  have hw : ∀ s, 0 < w s := fun _ ↦ one_pos
  have hp1_val : ∀ s, p₁ s = 2 := fun s ↦ by
    dsimp only [p₁]; rw [canonDev_unconstrained]; split_ifs <;> norm_num [w]
  have hp2_val : ∀ s, p₂ s = -2 := fun s ↦ by
    dsimp only [p₂]; rw [canonDev_unconstrained]; split_ifs <;> norm_num [w]
  have hpJoint_span : weightedSpan w pJoint = 1 :=
    weightedSpan_canonDev_unconstrained_eq ⟨0, by simp [FStar]⟩ ⟨2, by decide⟩ hw zero_le_one
  have hp1_span : weightedSpan w p₁ = 0 := weightedSpan_canonDev_zero FStar hw 2
  have hp2_span : weightedSpan w p₂ = 0 := weightedSpan_canonDev_zero FStar hw (-2)
  have hp1_feas : IsFeasibleDeviation ℱ FStar c₁ (fun _ ↦ ⊥) (fun _ ↦ ⊤) p₁ := by
    refine ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun _ ↦ ⟨botLe_bot _, leTop_top _⟩⟩
    dsimp only [FStar]
    rcases hF with rfl | rfl | rfl
    · exact le_rfl
    · simp only [setCost_sub, fig_setCost_01, fig_setCost_2, hp1_val, c₁]; norm_num
    · simp only [setCost_sub, fig_setCost_01, fig_setCost_345, hp1_val, c₁]; norm_num
  have hp2_feas : IsFeasibleDeviation ℱ FStar c₂ (fun _ ↦ ⊥) (fun _ ↦ ⊤) p₂ := by
    refine ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun _ ↦ ⟨botLe_bot _, leTop_top _⟩⟩
    dsimp only [FStar]
    rcases hF with rfl | rfl | rfl
    · exact le_rfl
    · simp only [setCost_sub, fig_setCost_01, fig_setCost_2, hp2_val, c₂]; norm_num
    · simp only [setCost_sub, fig_setCost_01, fig_setCost_345, hp2_val, c₂]; norm_num
  have hp1_opt : IsOptimalDeviation ℱ FStar c₁ w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p₁ :=
    ⟨hp1_feas, fun q _ ↦ hp1_span.le.trans (weightedSpan_nonneg w q)⟩
  have hp2_opt : IsOptimalDeviation ℱ FStar c₂ w (fun _ ↦ ⊥) (fun _ ↦ ⊤) p₂ :=
    ⟨hp2_feas, fun q _ ↦ hp2_span.le.trans (weightedSpan_nonneg w q)⟩
  have hpJoint_feas :
      IsMultiFeasibleDeviation ℱ FStar ![c₁, c₂] (fun _ ↦ ⊥) (fun _ ↦ ⊤) pJoint := by
    refine ⟨fun j ↦ ⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun _ ↦ ⟨botLe_bot _, leTop_top _⟩⟩
    dsimp only [FStar]
    have hpJ_mem : ∀ s ∈ ({0, 1} : Finset (Fin 6)), pJoint s = 1 := fun s hs ↦ by
      dsimp only [pJoint]; rw [canonDev_unconstrained]; simp [FStar, hs, w]
    have hpJ_not : ∀ s ∉ ({0, 1} : Finset (Fin 6)), pJoint s = 0 := fun s hs ↦ by
      dsimp only [pJoint]; rw [canonDev_unconstrained]; simp [FStar, hs, w]
    fin_cases j <;> rcases hF with rfl | rfl | rfl
    · exact le_rfl
    · simp only [setCost_sub, fig_setCost_01, fig_setCost_2,
        hpJ_mem 0 (by decide), hpJ_mem 1 (by decide), hpJ_not 2 (by decide), c₁]; norm_num
    · simp only [setCost_sub, fig_setCost_01, fig_setCost_345,
        hpJ_mem 0 (by decide), hpJ_mem 1 (by decide), hpJ_not 3 (by decide),
        hpJ_not 4 (by decide), hpJ_not 5 (by decide), c₁]; norm_num
    · exact le_rfl
    · simp only [setCost_sub, fig_setCost_01, fig_setCost_2,
        hpJ_mem 0 (by decide), hpJ_mem 1 (by decide), hpJ_not 2 (by decide), c₂]; norm_num
    · simp only [setCost_sub, fig_setCost_01, fig_setCost_345,
        hpJ_mem 0 (by decide), hpJ_mem 1 (by decide), hpJ_not 3 (by decide),
        hpJ_not 4 (by decide), hpJ_not 5 (by decide), c₂]; norm_num
  have hq_joint_lb :
      ∀ q, IsMultiFeasibleDeviation ℱ FStar ![c₁, c₂] (fun _ ↦ ⊥) (fun _ ↦ ⊤) q →
        1 ≤ weightedSpan w q := by
    intro q hq
    have hi1 := fig_feasible_c1_ineq ⟨hq.1 0, hq.2⟩
    have hi2 := fig_feasible_c2_ineq ⟨hq.1 1, hq.2⟩
    have h02 := sub_le_weightedSpan w q 0 2
    have h03 := sub_le_weightedSpan w q 0 3
    have h14 := sub_le_weightedSpan w q 1 4
    have h15 := sub_le_weightedSpan w q 1 5
    dsimp only [w] at h02 h03 h14 h15
    linarith
  have hpJoint_opt :
      IsMultiOptimalDeviation ℱ FStar ![c₁, c₂] w (fun _ ↦ ⊥) (fun _ ↦ ⊤) pJoint :=
    ⟨hpJoint_feas, fun q hq ↦ hpJoint_span.le.trans (hq_joint_lb q hq)⟩
  have hformula : minSpanFormula ℱ FStar ![c₁, c₂] w = 1 :=
    ((thm_inv_min_cost_span_minmax hw ⟨pJoint, hpJoint_feas⟩).2.1 pJoint hpJoint_opt).symm.trans
      hpJoint_span
  refine ⟨⟨hp1_opt, hp1_span, fun q hq1 hq2 ↦ ?_⟩,
    ⟨hp2_opt, hp2_span, fun q hq2 hq1 ↦ ?_⟩,
    ⟨hpJoint_opt, hpJoint_span, hpJoint_span.trans hformula.symm⟩⟩
  · have hconst := fig_const_of_span_zero (fun _ ↦ rfl) ((hq1.2 p₁ hp1_feas).trans_eq hp1_span)
    have hi1 := fig_feasible_c1_ineq hq1.1
    have hi2 := fig_feasible_c2_ineq hq2
    rw [hconst 1, hconst 2] at hi1; rw [hconst 1, hconst 3, hconst 4, hconst 5] at hi2; linarith
  · have hconst := fig_const_of_span_zero (fun _ ↦ rfl) ((hq2.2 p₂ hp2_feas).trans_eq hp2_span)
    have hi1 := fig_feasible_c1_ineq hq1
    have hi2 := fig_feasible_c2_ineq hq2.1
    rw [hconst 1, hconst 2] at hi1; rw [hconst 1, hconst 3, hconst 4, hconst 5] at hi2; linarith

end Counterexample

end Papers.arxiv_2302_13414
