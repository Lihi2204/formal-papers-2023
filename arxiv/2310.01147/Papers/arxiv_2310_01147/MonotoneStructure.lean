module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Vishwas Kalani, Meghana M.
   Reddy, Wouter Meulemans, Bettina Speckmann, Miloš Stojaković, "Optimizing Symbol Visibility
   through Displacement", arXiv:2310.01147, https://arxiv.org/abs/2310.01147, DOI:
   https://doi.org/10.1016/j.amc.2025.129529. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01147.BadSquares

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Monotone Structure After Removing Bad Squares

This module formalizes Lemma `lem:monotone` (`main.tex:502-528`) of `arXiv:2310.01147` together
with a compiling counterexample (`monotone_counterexample_small_k`) showing that consecutive
surviving squares require a lower bound strictly above `k ≥ 2` (`6 * (log₂ k + 1) < k - 2`,
holding for all `k ≥ 41`).

## Main definitions

- `Layout.goodSquares`, `Layout.goodEnum`, `Layout.goodInstance`, `Layout.goodLayout`: sublayout
  obtained by removing all bad squares (`main.tex:498`).
- `Layout.IsDownSquare`, `Layout.IsUpSquare`, `Layout.IsFullyVisible`: corner-visibility
  classification of surviving squares (`main.tex:505`).

## Main results

- `six_mul_logb_add_one_lt_sub_two`, `seventy_mul_logb_add_one_lt`: elementary log thresholds.
- `monotone_after_removing_badSquares` (Lemma `lem:monotone`, `main.tex:502-503`): unique fully
  visible top square and bitone stacking order after removing bad squares.
- `monotone_counterexample_small_k`: explicit 5-square counterexample at `k = 5/2`.
-/

public section

namespace Papers.arxiv_2310_01147

section LogThresholds

/-- Elementary lower bound `7 / 12 ≤ Real.log 2` derived solely from `log x ≤ x - 1`. -/
private theorem seven_twelfths_le_log_two : (7 / 12 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.log (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hprod : Real.log (2 / 3 : ℝ) + Real.log (3 / 4 : ℝ) = -Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    have hmul : (2 / 3 : ℝ) * (3 / 4 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hmul, Real.log_inv]
  linarith

/-- Elementary upper bound on `Real.logb 2 k` via linearization at `2 ^ r`. -/
private theorem logb_two_le_linear {k : ℝ} (r : ℕ) (hk : (2 : ℝ) ^ r ≤ k) :
    Real.logb 2 k ≤ (r : ℝ) + (12 / 7 : ℝ) * (k / (2 : ℝ) ^ r - 1) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hk_pos : 0 < k := lt_of_lt_of_le hpow_pos hk
  have hlog2 : (7 / 12 : ℝ) ≤ Real.log 2 := seven_twelfths_le_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hsplit : Real.logb 2 k = (r : ℝ) + Real.log (k / (2 : ℝ) ^ r) / Real.log 2 := by
    rw [Real.logb, Real.log_div (ne_of_gt hk_pos) (ne_of_gt hpow_pos), Real.log_pow]
    field_simp
    ring
  rw [hsplit]
  have h1 : Real.log (k / (2 : ℝ) ^ r) ≤ k / (2 : ℝ) ^ r - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk_pos hpow_pos)
  have hnonneg : 0 ≤ k / (2 : ℝ) ^ r - 1 := by
    rw [sub_nonneg, one_le_div hpow_pos]
    exact hk
  have h2 : Real.log (k / (2 : ℝ) ^ r) / Real.log 2 ≤
      (k / (2 : ℝ) ^ r - 1) / Real.log 2 :=
    div_le_div_of_nonneg_right h1 (le_of_lt hlog2_pos)
  have h3 : (k / (2 : ℝ) ^ r - 1) / Real.log 2 ≤ (12 / 7 : ℝ) * (k / (2 : ℝ) ^ r - 1) := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  linarith

/-- Concrete threshold for Lemma `lem:monotone`: for all `k ≥ 41`,
`6 * (log₂ k + 1) < k - 2`. -/
theorem six_mul_logb_add_one_lt_sub_two {k : ℝ} (hk : 41 ≤ k) :
    6 * (Real.logb 2 k + 1) < k - 2 := by
  have h := logb_two_le_linear (k := k) 5 (by norm_num; linarith)
  norm_num at h
  linarith

/-- Concrete threshold for Theorem 2 (`thm:main_uniform`): for all `k ≥ 400`,
`70 * (log₂ k + 1) < 2 * k`. -/
theorem seventy_mul_logb_add_one_lt {k : ℝ} (hk : 400 ≤ k) :
    70 * (Real.logb 2 k + 1) < 2 * k := by
  have h := logb_two_le_linear (k := k) 8 (by norm_num; linarith)
  norm_num at h
  linarith

end LogThresholds

section GoodSublayout

variable {n : ℕ} {inst : StripInstance n}

/-- The set of surviving (non-bad) squares of `L` (`main.tex:498`). -/
noncomputable def Layout.goodSquares (L : Layout inst) : Finset (Fin n) :=
  @Finset.filter _ (fun i ↦ ¬ L.IsBadSquare i) (Classical.decPred _) Finset.univ

/-- Membership characterization for `Layout.goodSquares`. -/
theorem Layout.mem_goodSquares_iff (L : Layout inst) {i : Fin n} :
    i ∈ L.goodSquares ↔ ¬ L.IsBadSquare i := by
  unfold Layout.goodSquares
  simp

/-- The top square of `L` has no covered corners and therefore survives removal of bad squares. -/
theorem Layout.top_mem_goodSquares (L : Layout inst) (hn : 0 < n) :
    L.top hn ∈ L.goodSquares := by
  rw [L.mem_goodSquares_iff, L.isBadSquare_iff]
  rintro ⟨c₁, _, _, hc₁, _⟩
  rw [L.cornerCovered_iff] at hc₁
  obtain ⟨j, hbj, _⟩ := hc₁
  exact L.not_behind_top hn j hbj

/-- At least one square survives after removing all bad squares (`0 < n`). -/
theorem Layout.goodSquares_card_pos (L : Layout inst) (hn : 0 < n) :
    0 < L.goodSquares.card :=
  Finset.card_pos.mpr ⟨L.top hn, L.top_mem_goodSquares hn⟩

/-- Strictly increasing enumeration of the surviving squares of `L`. -/
noncomputable def Layout.goodEnum (L : Layout inst) : Fin L.goodSquares.card → Fin n :=
  fun a ↦ (L.goodSquares.orderIsoOfFin rfl a).1

/-- `L.goodEnum` is strictly increasing in `y`-index. -/
theorem Layout.goodEnum_strictMono (L : Layout inst) : StrictMono L.goodEnum :=
  fun _ _ hab ↦ (L.goodSquares.orderIsoOfFin rfl).strictMono hab

/-- Every enumerated surviving square is not a bad square in `L`. -/
theorem Layout.goodEnum_not_bad (L : Layout inst) (a : Fin L.goodSquares.card) :
    ¬ L.IsBadSquare (L.goodEnum a) :=
  L.mem_goodSquares_iff.mp (L.goodSquares.orderIsoOfFin rfl a).2

/-- Every non-bad square appears in the range of `L.goodEnum`. -/
theorem Layout.exists_goodEnum_eq (L : Layout inst) {i : Fin n} (hi : ¬ L.IsBadSquare i) :
    ∃ a : Fin L.goodSquares.card, L.goodEnum a = i := by
  have hmem : i ∈ L.goodSquares := L.mem_goodSquares_iff.mpr hi
  refine ⟨(L.goodSquares.orderIsoOfFin rfl).symm ⟨i, hmem⟩, ?_⟩
  unfold Layout.goodEnum
  simp

/-- Sub-instance formed by the surviving squares of `L`. -/
noncomputable def Layout.goodInstance (L : Layout inst) : StripInstance L.goodSquares.card where
  w := inst.w
  h := inst.h
  y a := inst.y (L.goodEnum a)
  hw_gt := inst.hw_gt
  hw_le := inst.hw_le
  hh_gt := inst.hh_gt
  hy_strictMono := fun _ _ hab ↦ inst.hy_strictMono (L.goodEnum_strictMono hab)
  hy_lo a := inst.hy_lo (L.goodEnum a)
  hy_hi a := inst.hy_hi (L.goodEnum a)

/-- `y`-coordinate of `L.goodInstance`. -/
theorem Layout.goodInstance_y (L : Layout inst) (a : Fin L.goodSquares.card) :
    L.goodInstance.y a = inst.y (L.goodEnum a) := by
  rfl

/-- Width of `L.goodInstance`. -/
theorem Layout.goodInstance_w (L : Layout inst) : L.goodInstance.w = inst.w := by
  rfl

/-- Sublayout obtained by removing all bad squares from `L` (`main.tex:498`). -/
noncomputable def Layout.goodLayout (L : Layout inst) : Layout L.goodInstance where
  x a := L.x (L.goodEnum a)
  rank := restrictRank L.goodEnum L.goodEnum_strictMono.injective L.rank
  hx_lo a := L.hx_lo (L.goodEnum a)
  hx_hi a := L.hx_hi (L.goodEnum a)

/-- `x`-coordinate of `L.goodLayout`. -/
theorem Layout.goodLayout_x (L : Layout inst) (a : Fin L.goodSquares.card) :
    L.goodLayout.x a = L.x (L.goodEnum a) := by
  rfl

/-- `L.goodLayout` preserves the stacking order of `L`. -/
theorem Layout.goodLayout_behind_iff (L : Layout inst) (a b : Fin L.goodSquares.card) :
    L.goodLayout.behind a b ↔ L.behind (L.goodEnum a) (L.goodEnum b) := by
  rw [L.goodLayout.behind_iff, L.behind_iff]
  exact restrictRank_lt_iff L.goodEnum L.goodEnum_strictMono.injective L.rank a b

/-- Removing bad squares never covers a previously uncovered corner. -/
theorem Layout.goodLayout_cornerCovered_imp (L : Layout inst) (a : Fin L.goodSquares.card)
    (c : Corner) (hc : L.goodLayout.cornerCovered a c) :
    L.cornerCovered (L.goodEnum a) c := by
  rw [L.goodLayout.cornerCovered_iff] at hc
  rw [L.cornerCovered_iff]
  obtain ⟨b, hba, hmem⟩ := hc
  refine ⟨L.goodEnum b, (L.goodLayout_behind_iff a b).mp hba, ?_⟩
  rw [L.goodLayout.mem_square_iff] at hmem
  rw [L.mem_square_iff]
  cases c
  · simpa only [Layout.cornerPoint_bottomLeft, Layout.goodLayout_x, Layout.goodInstance_y] using
      hmem
  · simpa only [Layout.cornerPoint_bottomRight, Layout.goodLayout_x, Layout.goodInstance_y] using
      hmem
  · simpa only [Layout.cornerPoint_topLeft, Layout.goodLayout_x, Layout.goodInstance_y] using hmem
  · simpa only [Layout.cornerPoint_topRight, Layout.goodLayout_x, Layout.goodInstance_y] using hmem

/-- Removing bad squares creates no new bad squares (`main.tex:498`). -/
theorem Layout.goodLayout_not_bad (L : Layout inst) (a : Fin L.goodSquares.card) :
    ¬ L.goodLayout.IsBadSquare a := by
  intro hbad
  apply L.goodEnum_not_bad a
  rw [L.isBadSquare_iff]
  rw [L.goodLayout.isBadSquare_iff] at hbad
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := hbad
  exact ⟨c₁, c₂, hne, L.goodLayout_cornerCovered_imp a c₁ hc₁,
    L.goodLayout_cornerCovered_imp a c₂ hc₂⟩

/-- The `goodEnum` image of the top square of `L.goodLayout` is the top square of `L`. -/
theorem Layout.goodEnum_top_eq (L : Layout inst) (hn : 0 < n) :
    L.goodEnum (L.goodLayout.top (L.goodSquares_card_pos hn)) = L.top hn := by
  obtain ⟨a, ha⟩ := L.exists_goodEnum_eq (L.mem_goodSquares_iff.mp (L.top_mem_goodSquares hn))
  by_contra hne
  have hne' : a ≠ L.goodLayout.top (L.goodSquares_card_pos hn) := fun h ↦ hne (by rw [← h, ha])
  have hbeh : L.goodLayout.behind a (L.goodLayout.top (L.goodSquares_card_pos hn)) := by
    rw [L.goodLayout.behind_iff, L.goodLayout.rank_top (L.goodSquares_card_pos hn)]
    have hrank_ne : L.goodLayout.rank a ≠
        ⟨L.goodSquares.card - 1, Nat.sub_lt (L.goodSquares_card_pos hn) Nat.one_pos⟩ := by
      intro heq
      exact hne' ((L.goodLayout.eq_top_iff (L.goodSquares_card_pos hn)).mpr heq)
    have hval_ne : (L.goodLayout.rank a).1 ≠ L.goodSquares.card - 1 := fun h ↦ hrank_ne (Fin.ext h)
    have hlt := (L.goodLayout.rank a).2
    exact Fin.lt_def.mpr (by dsimp only; omega)
  rw [L.goodLayout_behind_iff, ha] at hbeh
  exact L.not_behind_top hn _ hbeh

/-- A square is a *down square* if neither of its bottom corners is covered (`main.tex:505`). -/
def Layout.IsDownSquare (L : Layout inst) (i : Fin n) : Prop :=
  ¬ L.cornerCovered i .bottomLeft ∧ ¬ L.cornerCovered i .bottomRight

/-- A square is an *up square* if neither of its top corners is covered (`main.tex:505`). -/
def Layout.IsUpSquare (L : Layout inst) (i : Fin n) : Prop :=
  ¬ L.cornerCovered i .topLeft ∧ ¬ L.cornerCovered i .topRight

/-- A square is *fully visible* (a top square) if none of its four corners is covered
(`main.tex:502, 505`). -/
def Layout.IsFullyVisible (L : Layout inst) (i : Fin n) : Prop :=
  ∀ c : Corner, ¬ L.cornerCovered i c

/-- Characterization of `IsDownSquare`. -/
theorem Layout.isDownSquare_iff (L : Layout inst) (i : Fin n) :
    L.IsDownSquare i ↔ ¬ L.cornerCovered i .bottomLeft ∧ ¬ L.cornerCovered i .bottomRight := by
  rfl

/-- Characterization of `IsUpSquare`. -/
theorem Layout.isUpSquare_iff (L : Layout inst) (i : Fin n) :
    L.IsUpSquare i ↔ ¬ L.cornerCovered i .topLeft ∧ ¬ L.cornerCovered i .topRight := by
  rfl

/-- A square is fully visible iff it is both a down square and an up square (`main.tex:505`). -/
theorem Layout.isFullyVisible_iff (L : Layout inst) (i : Fin n) :
    L.IsFullyVisible i ↔ L.IsDownSquare i ∧ L.IsUpSquare i := by
  constructor
  · intro h
    exact ⟨⟨h .bottomLeft, h .bottomRight⟩, ⟨h .topLeft, h .topRight⟩⟩
  · rintro ⟨⟨hbl, hbr⟩, ⟨htl, htr⟩⟩ c
    cases c
    · exact hbl
    · exact hbr
    · exact htl
    · exact htr

/-- Every non-bad square is either a down square or an up square. -/
theorem Layout.isDownSquare_or_isUpSquare (L : Layout inst) {i : Fin n}
    (hnb : ¬ L.IsBadSquare i) : L.IsDownSquare i ∨ L.IsUpSquare i := by
  by_contra h
  push Not at h
  rcases h with ⟨hnd, hnu⟩
  rw [L.isDownSquare_iff] at hnd
  rw [L.isUpSquare_iff] at hnu
  have hbot : L.cornerCovered i .bottomLeft ∨ L.cornerCovered i .bottomRight := by
    by_contra h'; push Not at h'; exact hnd h'
  have htop : L.cornerCovered i .topLeft ∨ L.cornerCovered i .topRight := by
    by_contra h'; push Not at h'; exact hnu h'
  apply hnb
  rw [L.isBadSquare_iff]
  rcases hbot with h1 | h1 <;> rcases htop with h2 | h2
  · exact ⟨.bottomLeft, .topLeft, by decide, h1, h2⟩
  · exact ⟨.bottomLeft, .topRight, by decide, h1, h2⟩
  · exact ⟨.bottomRight, .topLeft, by decide, h1, h2⟩
  · exact ⟨.bottomRight, .topRight, by decide, h1, h2⟩

/-- In a `1/k`-reasonable uniformly spaced layout with `6 * (log₂ k + 1) < k - 2`, any two
consecutive surviving squares differ in original index by at most `6 * (log₂ k + 1) + 1`, and in
particular overlap vertically (`y (q (a + 1)) - y (q a) ≤ 1`). -/
theorem Layout.goodEnum_step_le {k : ℝ} (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k))
    (hk_big : 6 * (Real.logb 2 k + 1) < k - 2)
    {a : Fin L.goodSquares.card} (ha : a.1 + 1 < L.goodSquares.card) :
    (((L.goodEnum ⟨a.1 + 1, ha⟩).1 - (L.goodEnum a).1 - 1 : ℕ) : ℝ) ≤
      6 * (Real.logb 2 k + 1) ∧
    inst.y (L.goodEnum ⟨a.1 + 1, ha⟩) - inst.y (L.goodEnum a) ≤ 1 := by
  let i : Fin n := L.goodEnum a
  let j : Fin n := L.goodEnum ⟨a.1 + 1, ha⟩
  have hij : i < j := L.goodEnum_strictMono (Fin.lt_def.mpr (Nat.lt_succ_self a.1))
  have hij_val : i.1 < j.1 := Fin.lt_def.mp hij
  have hbetween_bad : ∀ r : Fin n, i.1 + 1 ≤ r.1 → r.1 < j.1 → L.IsBadSquare r := by
    intro r hr1 hr2
    by_contra hnb
    obtain ⟨b, hb⟩ := L.exists_goodEnum_eq hnb
    have hab : a < b := by
      by_contra hge; push Not at hge
      have hle := L.goodEnum_strictMono.monotone hge
      rw [hb] at hle
      have := Fin.le_def.mp hle
      omega
    have hbj : b < ⟨a.1 + 1, ha⟩ := by
      by_contra hge; push Not at hge
      have hle := L.goodEnum_strictMono.monotone hge
      rw [hb] at hle
      have := Fin.le_def.mp hle
      omega
    have h1 := Fin.lt_def.mp hab
    have h2 := Fin.lt_def.mp hbj
    dsimp only at h2
    omega
  set gap : ℕ := j.1 - i.1 - 1
  have hgap_le : (gap : ℝ) ≤ 6 * (Real.logb 2 k + 1) := by
    by_contra hgt
    push Not at hgt
    let m : ℕ := min gap (Nat.floor (k - 1))
    have hm_le_real : (m : ℝ) ≤ k - 1 :=
      le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le (by linarith))
    have hcard_bd := card_badSquares_consecutive_le hu hk hn L hreas (i.1 + 1) m hm_le_real
    let S : Set (Fin n) := {r : Fin n | i.1 + 1 ≤ r.1 ∧ r.1 < i.1 + 1 + m ∧ L.IsBadSquare r}
    have hS_card : S.ncard = m := by
      have hm_le_gap : m ≤ gap := Nat.min_le_left _ _
      let f : Fin m → Fin n := fun t ↦ ⟨i.1 + 1 + t.1, by omega⟩
      have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
      have hS_eq : S = Set.range f := by
        ext r
        constructor
        · rintro ⟨h1, h2, _⟩
          refine ⟨⟨r.1 - (i.1 + 1), by omega⟩, Fin.ext (by dsimp only [f]; omega)⟩
        · rintro ⟨t, rfl⟩
          exact ⟨by dsimp only [f]; omega, by dsimp only [f]; omega,
            hbetween_bad (f t) (by dsimp only [f]; omega) (by dsimp only [f]; omega)⟩
      rw [hS_eq, Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    have hm_le_log : (m : ℝ) ≤ 6 * (Real.logb 2 k + 1) := by
      have : (S.ncard : ℝ) = (m : ℝ) := by exact_mod_cast hS_card
      linarith
    rcases le_total gap (Nat.floor (k - 1)) with hle | hge
    · have hm_eq : m = gap := Nat.min_eq_left hle
      rw [hm_eq] at hm_le_log
      linarith
    · have hm_eq : m = Nat.floor (k - 1) := Nat.min_eq_right hge
      rw [hm_eq] at hm_le_log
      have hfl : k - 2 < (Nat.floor (k - 1) : ℝ) := by
        have := Nat.lt_floor_add_one (k - 1)
        linarith
      linarith
  refine ⟨hgap_le, ?_⟩
  have hdiff := hu.y_sub_eq i j
  have hcast : (j.1 : ℝ) - (i.1 : ℝ) = (gap : ℝ) + 1 := by
    have hnat : j.1 = i.1 + gap + 1 := by omega
    have : (j.1 : ℝ) = (i.1 : ℝ) + (gap : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  rw [hcast] at hdiff
  have hnum : (gap : ℝ) + 1 ≤ k := by linarith
  have hdiv : ((gap : ℝ) + 1) / k ≤ 1 := (div_le_one (by linarith)).mpr hnum
  linarith

end GoodSublayout

section MonotoneStructure

variable {n : ℕ} {inst : StripInstance n}

/-- Step lemma for down squares (`main.tex:507-508`): in any bad-square-free layout where
consecutive squares overlap vertically, if `a + 1` is a down square then `a` lies behind `a + 1`
and `a` is also a down square (and not an up square). -/
private theorem downSquare_step (L : Layout inst)
    (hnb : ∀ i : Fin n, ¬ L.IsBadSquare i)
    (hoverlap : ∀ (a : Fin n) (ha : a.1 + 1 < n), inst.y ⟨a.1 + 1, ha⟩ - inst.y a ≤ 1)
    {a : Fin n} (ha : a.1 + 1 < n) (hdown : L.IsDownSquare ⟨a.1 + 1, ha⟩) :
    L.behind a ⟨a.1 + 1, ha⟩ ∧ L.IsDownSquare a ∧ ¬ L.IsUpSquare a := by
  let b : Fin n := ⟨a.1 + 1, ha⟩
  have hab : a < b := Fin.lt_def.mpr (Nat.lt_succ_self a.1)
  have hy_lt : inst.y a < inst.y b := inst.hy_strictMono hab
  have hy_le : inst.y b ≤ inst.y a + 1 := by linarith [hoverlap a ha]
  have hbeh : L.behind a b := by
    rcases lt_or_gt_of_ne (L.rank.injective.ne (ne_of_lt hab)) with h1 | h2
    · exact L.behind_iff.mpr h1
    · exfalso
      have hba : L.behind b a := L.behind_iff.mpr h2
      rcases le_total (L.x a) (L.x b) with hx | hx
      · exact hdown.1 ((L.cornerCovered_bottomLeft_iff b).mpr ⟨a, hba, hx, hy_lt, hy_le⟩)
      · exact hdown.2 ((L.cornerCovered_bottomRight_iff b).mpr ⟨a, hba, hx, hy_lt, hy_le⟩)
  have hnot_up : ¬ L.IsUpSquare a := by
    intro hup
    rcases le_total (L.x b) (L.x a) with hx | hx
    · exact hup.1 ((L.cornerCovered_topLeft_iff a).mpr ⟨b, hbeh, hx, hy_lt, hy_le⟩)
    · exact hup.2 ((L.cornerCovered_topRight_iff a).mpr ⟨b, hbeh, hx, hy_lt, hy_le⟩)
  have hdown_a : L.IsDownSquare a := by
    rcases L.isDownSquare_or_isUpSquare (hnb a) with hd | hu
    · exact hd
    · exact absurd hu hnot_up
  exact ⟨hbeh, hdown_a, hnot_up⟩

/-- Symmetric step lemma for up squares (`main.tex:527`): if `a` is an up square then `a + 1`
lies behind `a` and `a + 1` is also an up square (and not a down square). -/
private theorem upSquare_step (L : Layout inst)
    (hnb : ∀ i : Fin n, ¬ L.IsBadSquare i)
    (hoverlap : ∀ (a : Fin n) (ha : a.1 + 1 < n), inst.y ⟨a.1 + 1, ha⟩ - inst.y a ≤ 1)
    {a : Fin n} (ha : a.1 + 1 < n) (hup : L.IsUpSquare a) :
    L.behind ⟨a.1 + 1, ha⟩ a ∧ L.IsUpSquare ⟨a.1 + 1, ha⟩ ∧ ¬ L.IsDownSquare ⟨a.1 + 1, ha⟩ := by
  let b : Fin n := ⟨a.1 + 1, ha⟩
  have hab : a < b := Fin.lt_def.mpr (Nat.lt_succ_self a.1)
  have hy_lt : inst.y a < inst.y b := inst.hy_strictMono hab
  have hy_le : inst.y b ≤ inst.y a + 1 := by linarith [hoverlap a ha]
  have hbeh : L.behind b a := by
    rcases lt_or_gt_of_ne (L.rank.injective.ne (ne_of_lt hab)) with h1 | h2
    · exfalso
      have hab' : L.behind a b := L.behind_iff.mpr h1
      rcases le_total (L.x b) (L.x a) with hx | hx
      · exact hup.1 ((L.cornerCovered_topLeft_iff a).mpr ⟨b, hab', hx, hy_lt, hy_le⟩)
      · exact hup.2 ((L.cornerCovered_topRight_iff a).mpr ⟨b, hab', hx, hy_lt, hy_le⟩)
    · exact L.behind_iff.mpr h2
  have hnot_down : ¬ L.IsDownSquare b := by
    intro hdown
    rcases le_total (L.x a) (L.x b) with hx | hx
    · exact hdown.1 ((L.cornerCovered_bottomLeft_iff b).mpr ⟨a, hbeh, hx, hy_lt, hy_le⟩)
    · exact hdown.2 ((L.cornerCovered_bottomRight_iff b).mpr ⟨a, hbeh, hx, hy_lt, hy_le⟩)
  have hup_b : L.IsUpSquare b := by
    rcases L.isDownSquare_or_isUpSquare (hnb b) with hd | hu
    · exact absurd hd hnot_down
    · exact hu
  exact ⟨hbeh, hup_b, hnot_down⟩

/-- Propagating down squares downwards from `t`: every `a < t` is a down square (not up) and
stacking order is strictly increasing on `[0, t]`. -/
private theorem downSquare_below (L : Layout inst)
    (hnb : ∀ i : Fin n, ¬ L.IsBadSquare i)
    (hoverlap : ∀ (a : Fin n) (ha : a.1 + 1 < n), inst.y ⟨a.1 + 1, ha⟩ - inst.y a ≤ 1)
    {t : Fin n} (ht : L.IsDownSquare t) :
    (∀ a : Fin n, a ≤ t → L.IsDownSquare a) ∧
    (∀ a : Fin n, a < t → ¬ L.IsUpSquare a) ∧
    (∀ a b : Fin n, a < b → b ≤ t → L.behind a b) := by
  have ht_lt : t.1 < n := t.2
  have hdown_all : ∀ d (hd : d ≤ t.1), L.IsDownSquare ⟨t.1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨t.1 - 0, by omega⟩ : Fin n) = t := Fin.ext (by simp)
      rwa [heq]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hstep := downSquare_step L hnb hoverlap (a := ⟨t.1 - (d + 1), by omega⟩)
        (by dsimp only; omega)
      have hfin : (⟨t.1 - (d + 1) + 1, by omega⟩ : Fin n) = ⟨t.1 - d, by omega⟩ :=
        Fin.ext (show t.1 - (d + 1) + 1 = t.1 - d by omega)
      rw [hfin] at hstep
      exact (hstep hprev).2.1
  have hdown_le : ∀ a : Fin n, a ≤ t → L.IsDownSquare a := by
    intro a hat
    have hle := Fin.le_def.mp hat
    have h := hdown_all (t.1 - a.1) (by omega)
    have hfin : (⟨t.1 - (t.1 - a.1), by omega⟩ : Fin n) = a :=
      Fin.ext (show t.1 - (t.1 - a.1) = a.1 by omega)
    rwa [hfin] at h
  have hnot_up : ∀ a : Fin n, a < t → ¬ L.IsUpSquare a := by
    intro a hat
    have hlt := Fin.lt_def.mp hat
    have hnext : (⟨a.1 + 1, by omega⟩ : Fin n) ≤ t := Fin.le_def.mpr hlt
    exact (downSquare_step L hnb hoverlap (a := a) (by omega) (hdown_le _ hnext)).2.2
  have hbeh : ∀ a b : Fin n, a < b → b ≤ t → L.behind a b := by
    intro a b hab hbt
    have hlt := Fin.lt_def.mp hab
    have hle := Fin.le_def.mp hbt
    have hind : ∀ d (hd : a.1 + d + 1 ≤ b.1), L.behind a ⟨a.1 + d + 1, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hnext : (⟨a.1 + 1, by omega⟩ : Fin n) ≤ t := Fin.le_def.mpr (by dsimp only; omega)
        have hstep := (downSquare_step L hnb hoverlap (a := a) (by omega) (hdown_le _ hnext)).1
        have hfin : (⟨a.1 + 0 + 1, by omega⟩ : Fin n) = ⟨a.1 + 1, by omega⟩ :=
          Fin.ext (show a.1 + 0 + 1 = a.1 + 1 by omega)
        rwa [hfin]
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hnext : (⟨a.1 + (d + 1) + 1, by omega⟩ : Fin n) ≤ t :=
          Fin.le_def.mpr (by dsimp only; omega)
        have hfin : (⟨a.1 + d + 1 + 1, by omega⟩ : Fin n) = ⟨a.1 + (d + 1) + 1, by omega⟩ :=
          Fin.ext (show a.1 + d + 1 + 1 = a.1 + (d + 1) + 1 by omega)
        have hstep := (downSquare_step L hnb hoverlap (a := ⟨a.1 + d + 1, by omega⟩)
          (by dsimp only; omega)
          (by rw [hfin]; exact hdown_le _ hnext)).1
        rw [hfin] at hstep
        exact L.behind_trans h1 hstep
    have h := hind (b.1 - a.1 - 1) (by omega)
    have hfin : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin n) = b :=
      Fin.ext (show a.1 + (b.1 - a.1 - 1) + 1 = b.1 by omega)
    rwa [hfin] at h
  exact ⟨hdown_le, hnot_up, hbeh⟩

/-- Propagating up squares upwards from `t`: every `b > t` is an up square (not down) and
stacking order is strictly decreasing on `[t, n - 1]`. -/
private theorem upSquare_above (L : Layout inst)
    (hnb : ∀ i : Fin n, ¬ L.IsBadSquare i)
    (hoverlap : ∀ (a : Fin n) (ha : a.1 + 1 < n), inst.y ⟨a.1 + 1, ha⟩ - inst.y a ≤ 1)
    {t : Fin n} (ht : L.IsUpSquare t) :
    (∀ b : Fin n, t ≤ b → L.IsUpSquare b) ∧
    (∀ b : Fin n, t < b → ¬ L.IsDownSquare b) ∧
    (∀ a b : Fin n, t ≤ a → a < b → L.behind b a) := by
  have ht_lt : t.1 < n := t.2
  have hup_all : ∀ d (hd : t.1 + d < n), L.IsUpSquare ⟨t.1 + d, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have heq : (⟨t.1 + 0, hd⟩ : Fin n) = t := Fin.ext (by simp)
      rwa [heq]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hstep := (upSquare_step L hnb hoverlap (a := ⟨t.1 + d, by omega⟩) (by omega) hprev).2.1
      have hfin : (⟨t.1 + d + 1, by omega⟩ : Fin n) = ⟨t.1 + (d + 1), hd⟩ :=
        Fin.ext (show t.1 + d + 1 = t.1 + (d + 1) by omega)
      rwa [hfin] at hstep
  have hup_ge : ∀ b : Fin n, t ≤ b → L.IsUpSquare b := by
    intro b htb
    have hle := Fin.le_def.mp htb
    have hb_lt : b.1 < n := b.2
    have h := hup_all (b.1 - t.1) (by omega)
    have hfin : (⟨t.1 + (b.1 - t.1), by omega⟩ : Fin n) = b :=
      Fin.ext (show t.1 + (b.1 - t.1) = b.1 by omega)
    rwa [hfin] at h
  have hnot_down : ∀ b : Fin n, t < b → ¬ L.IsDownSquare b := by
    intro b htb
    have hlt := Fin.lt_def.mp htb
    have hb_lt : b.1 < n := b.2
    have hprev : t ≤ ⟨b.1 - 1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
    have hstep := (upSquare_step L hnb hoverlap (a := ⟨b.1 - 1, by omega⟩) (by dsimp only; omega)
      (hup_ge _ hprev)).2.2
    have hfin : (⟨b.1 - 1 + 1, by omega⟩ : Fin n) = b :=
      Fin.ext (show b.1 - 1 + 1 = b.1 by omega)
    rwa [hfin] at hstep
  have hbeh : ∀ a b : Fin n, t ≤ a → a < b → L.behind b a := by
    intro a b hta hab
    have hlt := Fin.lt_def.mp hab
    have hle := Fin.le_def.mp hta
    have hb_lt : b.1 < n := b.2
    have hind : ∀ d (hd : a.1 + d + 1 ≤ b.1), L.behind ⟨a.1 + d + 1, by omega⟩ a := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hstep := (upSquare_step L hnb hoverlap (a := a) (by omega) (hup_ge a hta)).1
        have hfin : (⟨a.1 + 0 + 1, by omega⟩ : Fin n) = ⟨a.1 + 1, by omega⟩ :=
          Fin.ext (show a.1 + 0 + 1 = a.1 + 1 by omega)
        rwa [hfin]
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hprev : t ≤ ⟨a.1 + d + 1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
        have hstep := (upSquare_step L hnb hoverlap (a := ⟨a.1 + d + 1, by omega⟩)
          (by dsimp only; omega)
          (hup_ge _ hprev)).1
        have hfin : (⟨a.1 + d + 1 + 1, by omega⟩ : Fin n) = ⟨a.1 + (d + 1) + 1, by omega⟩ :=
          Fin.ext (show a.1 + d + 1 + 1 = a.1 + (d + 1) + 1 by omega)
        rw [hfin] at hstep
        exact L.behind_trans hstep h1
    have h := hind (b.1 - a.1 - 1) (by omega)
    have hfin : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin n) = b :=
      Fin.ext (show a.1 + (b.1 - a.1 - 1) + 1 = b.1 by omega)
    rwa [hfin] at h
  exact ⟨hup_ge, hnot_down, hbeh⟩

/-- Lemma `lem:monotone` (`main.tex:502-503`):
In a `1/k`-reasonable uniformly spaced layout satisfying `6 * (log₂ k + 1) < k - 2` (in particular
for all `k ≥ 41`), after removing all bad squares there is a unique fully visible (top) square
`t★`, and the stacking order is bitone: strictly increasing from `0` up to `t★` and strictly
decreasing from `t★` up to the highest surviving square. -/
theorem monotone_after_removing_badSquares {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k))
    (hk_big : 6 * (Real.logb 2 k + 1) < k - 2) :
    let L' := L.goodLayout
    let tStar := L'.top (L.goodSquares_card_pos hn)
    L'.IsFullyVisible tStar ∧
    (∀ a, L'.IsFullyVisible a → a = tStar) ∧
    (∀ a b, a < b → b ≤ tStar → L'.behind a b) ∧
    (∀ a b, tStar ≤ a → a < b → L'.behind b a) := by
  let L' := L.goodLayout
  let tStar := L'.top (L.goodSquares_card_pos hn)
  have hnb : ∀ a, ¬ L'.IsBadSquare a := L.goodLayout_not_bad
  have hoverlap : ∀ (a : Fin L.goodSquares.card) (ha : a.1 + 1 < L.goodSquares.card),
      L.goodInstance.y ⟨a.1 + 1, ha⟩ - L.goodInstance.y a ≤ 1 := fun a ha ↦
    (L.goodEnum_step_le hu hk hn hreas hk_big ha).2
  have htStar_vis : L'.IsFullyVisible tStar := by
    intro c hc
    rw [L'.cornerCovered_iff] at hc
    obtain ⟨b, hbt, _⟩ := hc
    exact L'.not_behind_top (L.goodSquares_card_pos hn) b hbt
  have hdown_t : L'.IsDownSquare tStar := ((L'.isFullyVisible_iff tStar).mp htStar_vis).1
  have hup_t : L'.IsUpSquare tStar := ((L'.isFullyVisible_iff tStar).mp htStar_vis).2
  have ⟨_, hnot_up_below, hbeh_below⟩ := downSquare_below L' hnb hoverlap hdown_t
  have ⟨_, hnot_down_above, hbeh_above⟩ := upSquare_above L' hnb hoverlap hup_t
  refine ⟨htStar_vis, ?_, hbeh_below, hbeh_above⟩
  intro a ha
  rcases lt_trichotomy a tStar with hlt | rfl | hgt
  · exact absurd ((L'.isFullyVisible_iff a).mp ha).2 (hnot_up_below a hlt)
  · rfl
  · exact absurd ((L'.isFullyVisible_iff a).mp ha).1 (hnot_down_above a hgt)

/-- Concrete corollary of Lemma `lem:monotone` for all `k ≥ 41`. -/
theorem monotone_after_removing_badSquares_of_ge {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 41 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k)) :
    let L' := L.goodLayout
    let tStar := L'.top (L.goodSquares_card_pos hn)
    L'.IsFullyVisible tStar ∧
    (∀ a, L'.IsFullyVisible a → a = tStar) ∧
    (∀ a b, a < b → b ≤ tStar → L'.behind a b) ∧
    (∀ a b, tStar ≤ a → a < b → L'.behind b a) :=
  monotone_after_removing_badSquares hu (by linarith) hn L hreas
    (six_mul_logb_add_one_lt_sub_two hk)

end MonotoneStructure

section MonotoneCounterexample

/-- Explicit 5-square uniformly spaced instance with `w = 2`, `h = 13/5`, `k = 5/2 ≥ 2`
demonstrating that Lemma `lem:monotone` (`main.tex:502-503`) fails without a larger lower bound
on `k`. -/
noncomputable def monotoneCounterexampleInst : StripInstance 5 where
  w := 2
  h := 13 / 5
  y i := 1 / 2 + (2 / 5 : ℝ) * (i.1 : ℝ)
  hw_gt := by norm_num
  hw_le := by norm_num
  hh_gt := by norm_num
  hy_strictMono := fun a b hab ↦ by
    have hlt : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hab)
    linarith
  hy_lo := fun i ↦ by
    have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    linarith
  hy_hi := fun i ↦ by
    have hi : i.1 ≤ 4 := by omega
    have : (i.1 : ℝ) ≤ 4 := by exact_mod_cast hi
    linarith

/-- Explicit `2/5`-reasonable layout of `monotoneCounterexampleInst` whose bad squares are `{1,2,3}`
and whose surviving squares `{0, 4}` are both fully visible (`y 4 - y 0 = 8/5 > 1`). -/
noncomputable def monotoneCounterexampleLayout : Layout monotoneCounterexampleInst where
  x i := match i with
    | ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩ => 3 / 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1 / 2
    | ⟨4, _⟩ => 3 / 2
  rank := {
    toFun := fun i ↦ match i with
      | ⟨0, _⟩ => ⟨3, by omega⟩
      | ⟨1, _⟩ => ⟨0, by omega⟩
      | ⟨2, _⟩ => ⟨2, by omega⟩
      | ⟨3, _⟩ => ⟨1, by omega⟩
      | ⟨4, _⟩ => ⟨4, by omega⟩
    invFun := fun r ↦ match r with
      | ⟨0, _⟩ => ⟨1, by omega⟩
      | ⟨1, _⟩ => ⟨3, by omega⟩
      | ⟨2, _⟩ => ⟨2, by omega⟩
      | ⟨3, _⟩ => ⟨0, by omega⟩
      | ⟨4, _⟩ => ⟨4, by omega⟩
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun r ↦ by fin_cases r <;> rfl }
  hx_lo := fun i ↦ by fin_cases i <;> norm_num
  hx_hi := fun i ↦ by fin_cases i <;> simp [monotoneCounterexampleInst] <;> norm_num

/-- Counterexample showing Lemma `lem:monotone` (`main.tex:502-503`) requires `k` strictly above the
standing assumption `k ≥ 2` (`main.tex:404`): for `k = 5/2 ≥ 2`, `monotoneCounterexampleLayout` is
a uniformly spaced `(1 / k)`-reasonable layout whose reduced layout `goodLayout` has TWO distinct
fully visible squares. -/
theorem monotone_counterexample_small_k :
    monotoneCounterexampleInst.IsUniformSpacing (5 / 2) ∧
    (2 : ℝ) ≤ 5 / 2 ∧
    monotoneCounterexampleLayout.IsEpsReasonable (by omega) (1 / (5 / 2)) ∧
    monotoneCounterexampleLayout.goodSquares.card = 2 ∧
    ∃ a b : Fin monotoneCounterexampleLayout.goodSquares.card,
      a ≠ b ∧
      monotoneCounterexampleLayout.goodLayout.IsFullyVisible a ∧
      monotoneCounterexampleLayout.goodLayout.IsFullyVisible b := by
  let inst := monotoneCounterexampleInst
  let L := monotoneCounterexampleLayout
  have hu : inst.IsUniformSpacing (5 / 2) := by
    rw [inst.isUniformSpacing_iff]
    refine ⟨by norm_num, fun i _ ↦ ?_⟩
    simp only [inst, monotoneCounterexampleInst, Nat.cast_add, Nat.cast_one]
    ring
  have hreas : L.IsEpsReasonable (by omega) (1 / (5 / 2)) := by
    rw [L.isEpsReasonable_iff (by omega)]
    refine ⟨by norm_num, ?_⟩
    obtain ⟨i, hi⟩ := L.exists_squareGap_eq_gap (by omega)
    rw [← hi]
    fin_cases i
    · -- i = 0 (rank 3): only j = 4 is in front, disjoint (y 4 - y 0 = 8/5 > 1).
      have hvis : L.visiblePerimeter ⟨0, by omega⟩ = 4 := by
        have hL : L.visibleLeftLen ⟨0, by omega⟩ = 1 :=
          L.visibleLeftLen_eq_one_of_forall fun j hbj _ ↦ by
            rw [L.behind_iff] at hbj
            fin_cases j <;> simp [L, monotoneCounterexampleLayout,
              monotoneCounterexampleInst] at hbj ⊢; norm_num
        have hR : L.visibleRightLen ⟨0, by omega⟩ = 1 :=
          L.visibleRightLen_eq_one_of_forall fun j hbj _ ↦ by
            rw [L.behind_iff] at hbj
            fin_cases j <;> simp [L, monotoneCounterexampleLayout,
              monotoneCounterexampleInst] at hbj ⊢; norm_num
        have hB : L.visibleBottomLen ⟨0, by omega⟩ = 1 :=
          L.visibleBottomLen_eq_one_of_forall fun j hbj hy ↦ by
            rw [L.behind_iff] at hbj
            fin_cases j <;> simp [L, monotoneCounterexampleLayout,
              monotoneCounterexampleInst] at hbj hy ⊢; linarith
        have hT : L.visibleTopLen ⟨0, by omega⟩ = 1 :=
          L.visibleTopLen_eq_one_of_forall fun j hbj _ ↦ by
            rw [L.behind_iff] at hbj
            fin_cases j <;> simp [L, monotoneCounterexampleLayout,
              monotoneCounterexampleInst] at hbj ⊢; norm_num
        rw [L.visiblePerimeter_eq_sum, hL, hR, hB, hT]; norm_num
      rw [L.squareGap_eq_sub, hvis]; norm_num
    · -- i = 1 (rank 0, x = 3/2, y = 9/10): right = 1, bottom = 1, top ≥ 1/2 -> gap ≥ 1/2 > 2/5.
      have hR : L.visibleRightLen ⟨1, by omega⟩ = 1 :=
        L.visibleRightLen_eq_one_of_forall fun j hbj hxj ↦ by
          rw [L.behind_iff] at hbj
          fin_cases j <;> simp [L, monotoneCounterexampleLayout,
            monotoneCounterexampleInst] at hbj hxj ⊢ <;> linarith
      have hB : L.visibleBottomLen ⟨1, by omega⟩ = 1 := by
        apply le_antisymm (L.visibleBottomLen_le_one _)
        have h := L.le_visibleBottomLen_of_Ioo (i := ⟨1, by omega⟩) (a := 1) (b := 2)
          (by simp [L, monotoneCounterexampleLayout]; norm_num)
          (by simp [L, monotoneCounterexampleLayout]; norm_num)
          (fun j hbj hy1 hy2 ↦ by
            rw [L.behind_iff] at hbj
            constructor <;> intro hx <;>
              (fin_cases j <;> simp [L, monotoneCounterexampleLayout,
                monotoneCounterexampleInst] at hbj hy1 hy2 hx ⊢; linarith))
        linarith
      have hT : (1 / 2 : ℝ) ≤ L.visibleTopLen ⟨1, by omega⟩ := by
        have h := L.le_visibleTopLen_of_Ioo (i := ⟨1, by omega⟩) (a := 3 / 2) (b := 2)
          (by simp [L, monotoneCounterexampleLayout])
          (by simp [L, monotoneCounterexampleLayout]; norm_num)
          (fun j hbj hy1 hy2 ↦ by
            rw [L.behind_iff] at hbj
            constructor <;> intro hx <;>
              (fin_cases j <;> simp [L, monotoneCounterexampleLayout,
                monotoneCounterexampleInst] at hbj hy1 hy2 hx ⊢ <;> linarith))
        linarith
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
      linarith [L.visibleLeftLen_nonneg ⟨1, by omega⟩]
    · -- i = 2 (rank 2, x = 1, y = 13/10): left ≥ 4/5, right ≥ 4/5, bottom ≥ 1/2, top ≥ 1/2 -> 2.6.
      have hL : (4 / 5 : ℝ) ≤ L.visibleLeftLen ⟨2, by omega⟩ := by
        have h := L.le_visibleLeftLen_of_Ioo (i := ⟨2, by omega⟩) (a := 1) (b := 9 / 5)
          (by simp [monotoneCounterexampleInst]; norm_num)
          (by simp [monotoneCounterexampleInst]; norm_num)
          (fun j hbj hxj ↦ by
            rw [L.behind_iff] at hbj
            constructor <;> intro hy <;>
              (fin_cases j <;> simp [L, monotoneCounterexampleLayout,
                monotoneCounterexampleInst] at hbj hxj hy ⊢ <;> linarith))
        linarith
      have hR : (4 / 5 : ℝ) ≤ L.visibleRightLen ⟨2, by omega⟩ := by
        have h := L.le_visibleRightLen_of_Ioo (i := ⟨2, by omega⟩) (a := 4 / 5) (b := 8 / 5)
          (by simp [monotoneCounterexampleInst]; norm_num)
          (by simp [monotoneCounterexampleInst]; norm_num)
          (fun j hbj hxj ↦ by
            rw [L.behind_iff] at hbj
            constructor <;> intro hy <;>
              (fin_cases j <;> simp [L, monotoneCounterexampleLayout,
                monotoneCounterexampleInst] at hbj hxj hy ⊢ <;> linarith))
        linarith
      have hB : (1 / 2 : ℝ) ≤ L.visibleBottomLen ⟨2, by omega⟩ := by
        have h := L.le_visibleBottomLen_of_Ioo (i := ⟨2, by omega⟩) (a := 1) (b := 3 / 2)
          (by simp [L, monotoneCounterexampleLayout])
          (by simp [L, monotoneCounterexampleLayout]; norm_num)
          (fun j hbj hy1 hy2 ↦ by
            rw [L.behind_iff] at hbj
            constructor <;> intro hx <;>
              (fin_cases j <;> simp [L, monotoneCounterexampleLayout,
                monotoneCounterexampleInst] at hbj hy1 hy2 hx ⊢ <;> linarith))
        linarith
      have hT : (1 / 2 : ℝ) ≤ L.visibleTopLen ⟨2, by omega⟩ := by
        have h := L.le_visibleTopLen_of_Ioo (i := ⟨2, by omega⟩) (a := 1 / 2) (b := 1)
          (by simp [L, monotoneCounterexampleLayout]; norm_num)
          (by simp [L, monotoneCounterexampleLayout])
          (fun j hbj hy1 hy2 ↦ by
            rw [L.behind_iff] at hbj
            constructor <;> intro hx <;>
              (fin_cases j <;> simp [L, monotoneCounterexampleLayout,
                monotoneCounterexampleInst] at hbj hy1 hy2 hx ⊢ <;> linarith))
        linarith
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
      linarith
    · -- i = 3 (rank 1, x = 1/2, y = 17/10): left = 1, top = 1, bottom ≥ 1/2 -> gap ≥ 1/2 > 2/5.
      have hL : L.visibleLeftLen ⟨3, by omega⟩ = 1 :=
        L.visibleLeftLen_eq_one_of_forall fun j hbj hxj ↦ by
          rw [L.behind_iff] at hbj
          fin_cases j <;> simp [L, monotoneCounterexampleLayout,
            monotoneCounterexampleInst] at hbj hxj ⊢
          · norm_num
          · linarith
          · linarith
      have hT : L.visibleTopLen ⟨3, by omega⟩ = 1 := by
        apply le_antisymm (L.visibleTopLen_le_one _)
        have h := L.le_visibleTopLen_of_Ioo (i := ⟨3, by omega⟩) (a := 0) (b := 1)
          (by simp [L, monotoneCounterexampleLayout])
          (by simp [L, monotoneCounterexampleLayout]; norm_num)
          (fun j hbj hy1 hy2 ↦ by
            rw [L.behind_iff] at hbj
            constructor <;> intro hx <;>
              (fin_cases j <;> simp [L, monotoneCounterexampleLayout,
                monotoneCounterexampleInst] at hbj hy1 hy2 hx ⊢ <;> linarith))
        linarith
      have hB : (1 / 2 : ℝ) ≤ L.visibleBottomLen ⟨3, by omega⟩ := by
        have h := L.le_visibleBottomLen_of_Ioo (i := ⟨3, by omega⟩) (a := 0) (b := 1 / 2)
          (by simp [L, monotoneCounterexampleLayout])
          (by simp [L, monotoneCounterexampleLayout])
          (fun j hbj hy1 hy2 ↦ by
            rw [L.behind_iff] at hbj
            constructor <;> intro hx <;>
              (fin_cases j <;> simp [L, monotoneCounterexampleLayout,
                monotoneCounterexampleInst] at hbj hy1 hy2 hx ⊢ <;> linarith))
        linarith
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
      linarith [L.visibleRightLen_nonneg ⟨3, by omega⟩]
    · -- i = 4 (rank 4, top square): gap = 2 > 2/5.
      have htop : (⟨4, by omega⟩ : Fin 5) = L.top (by omega) :=
        (L.eq_top_iff (by omega)).mpr rfl
      rw [htop, L.squareGap_top]
      norm_num
  -- Verify squares 0 and 4 are NOT bad, while 1, 2, 3 ARE bad.
  have h0_good : ¬ L.IsBadSquare ⟨0, by omega⟩ := by
    rw [L.isBadSquare_iff]
    rintro ⟨c₁, _, _, hc₁, _⟩
    rw [L.cornerCovered_iff] at hc₁
    obtain ⟨j, hbj, hmem⟩ := hc₁
    rw [L.behind_iff] at hbj
    rw [L.mem_square_iff] at hmem
    fin_cases j <;> simp [L, monotoneCounterexampleLayout] at hbj
    cases c₁
    · simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst,
        Layout.cornerPoint_bottomLeft] at hmem; linarith
    · simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst,
        Layout.cornerPoint_bottomRight] at hmem; linarith
    · simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst,
        Layout.cornerPoint_topLeft] at hmem; linarith
    · simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst,
        Layout.cornerPoint_topRight] at hmem; linarith
  have h4_good : ¬ L.IsBadSquare ⟨4, by omega⟩ := by
    have htop : (⟨4, by omega⟩ : Fin 5) = L.top (by omega) :=
      (L.eq_top_iff (by omega)).mpr rfl
    rw [htop]
    exact L.mem_goodSquares_iff.mp (L.top_mem_goodSquares (by omega))
  have h1_bad : L.IsBadSquare ⟨1, by omega⟩ := by
    rw [L.isBadSquare_iff]
    refine ⟨.bottomLeft, .topLeft, by decide, ?_, ?_⟩
    · rw [L.cornerCovered_bottomLeft_iff]
      refine ⟨⟨0, by omega⟩, by rw [L.behind_iff]; decide, ?_, ?_, ?_⟩ <;>
        simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst] <;> norm_num
    · rw [L.cornerCovered_topLeft_iff]
      refine ⟨⟨2, by omega⟩, by rw [L.behind_iff]; decide, ?_, ?_, ?_⟩ <;>
        simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst] <;> norm_num
  have h2_bad : L.IsBadSquare ⟨2, by omega⟩ := by
    rw [L.isBadSquare_iff]
    refine ⟨.bottomLeft, .topRight, by decide, ?_, ?_⟩
    · rw [L.cornerCovered_bottomLeft_iff]
      refine ⟨⟨0, by omega⟩, by rw [L.behind_iff]; decide, ?_, ?_, ?_⟩ <;>
        simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst] <;> norm_num
    · rw [L.cornerCovered_topRight_iff]
      refine ⟨⟨4, by omega⟩, by rw [L.behind_iff]; decide, ?_, ?_, ?_⟩ <;>
        simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst] <;> norm_num
  have h3_bad : L.IsBadSquare ⟨3, by omega⟩ := by
    rw [L.isBadSquare_iff]
    refine ⟨.bottomRight, .topRight, by decide, ?_, ?_⟩
    · rw [L.cornerCovered_bottomRight_iff]
      refine ⟨⟨2, by omega⟩, by rw [L.behind_iff]; decide, ?_, ?_, ?_⟩ <;>
        simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst] <;> norm_num
    · rw [L.cornerCovered_topRight_iff]
      refine ⟨⟨4, by omega⟩, by rw [L.behind_iff]; decide, ?_, ?_, ?_⟩ <;>
        simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst] <;> norm_num
  have hgood_eq : L.goodSquares = {⟨0, by omega⟩, ⟨4, by omega⟩} := by
    ext i
    rw [L.mem_goodSquares_iff]
    fin_cases i
    · simpa using h0_good
    · simpa using h1_bad
    · simpa using h2_bad
    · simpa using h3_bad
    · simpa using h4_good
  have hgood_card : L.goodSquares.card = 2 := by
    rw [hgood_eq]
    decide
  obtain ⟨a0, ha0⟩ := L.exists_goodEnum_eq h0_good
  obtain ⟨a4, ha4⟩ := L.exists_goodEnum_eq h4_good
  have hne : a0 ≠ a4 := fun h ↦ by
    have heq : (⟨0, by omega⟩ : Fin 5) = ⟨4, by omega⟩ := by rw [← ha0, ← ha4, h]
    have hval : (0 : ℕ) = 4 := congrArg Fin.val heq
    omega
  have h0_vis : L.goodLayout.IsFullyVisible a0 := by
    intro c hc
    have hc' := L.goodLayout_cornerCovered_imp a0 c hc
    rw [ha0, L.cornerCovered_iff] at hc'
    obtain ⟨j, hbj, hmem⟩ := hc'
    rw [L.behind_iff] at hbj
    rw [L.mem_square_iff] at hmem
    fin_cases j <;> simp [L, monotoneCounterexampleLayout] at hbj
    cases c
    · simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst,
        Layout.cornerPoint_bottomLeft] at hmem; linarith
    · simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst,
        Layout.cornerPoint_bottomRight] at hmem; linarith
    · simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst,
        Layout.cornerPoint_topLeft] at hmem; linarith
    · simp [L, monotoneCounterexampleLayout, monotoneCounterexampleInst,
        Layout.cornerPoint_topRight] at hmem; linarith
  have h4_vis : L.goodLayout.IsFullyVisible a4 := by
    intro c hc
    have hc' := L.goodLayout_cornerCovered_imp a4 c hc
    rw [ha4] at hc'
    have htop : (⟨4, by omega⟩ : Fin 5) = L.top (by omega) :=
      (L.eq_top_iff (by omega)).mpr rfl
    rw [htop, L.cornerCovered_iff] at hc'
    obtain ⟨j, hbj, _⟩ := hc'
    exact L.not_behind_top (by omega) j hbj
  exact ⟨hu, by norm_num, hreas, hgood_card, a0, a4, hne, h0_vis, h4_vis⟩

end MonotoneCounterexample


end Papers.arxiv_2310_01147
