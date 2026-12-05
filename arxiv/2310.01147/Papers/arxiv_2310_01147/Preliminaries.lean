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

public import Papers.arxiv_2310_01147.Visibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 2: Preliminaries — Positive Gap Staircases and Non-Existence of Optimal Layouts

This module formalizes Section 2 (`sec:prelims`, `main.tex:158-191`) of `arXiv:2310.01147`:

## Main results

- `exists_staircase_positive_gap` (Lemma `obs:positive_gap`, `main.tex:182-184`): every instance
  admits a (proper up-right) staircase layout with strictly positive gap.
- `noOptimalInstance`, `noOptimalInstance_gap_lt`, `noOptimalInstance_exists_gap_gt`,
  `noOptimalInstance_supGap_eq`, `noOptimalInstance_no_optimal_layout` (Example,
  `main.tex:158-161`, Figure 2): a 3-square instance with `w = 1 + ε` (`0 < ε ≤ 1/5`),
  `y_2 - y_1 = 2ε`, `y_3 - y_2 = ε` whose supremum gap is `2ε` yet is attained by no layout.
-/

public section

namespace Papers.arxiv_2310_01147

section PositiveGap

/-- Explicit uniformly spaced proper up-right staircase layout for any instance. -/
noncomputable def uniformXStaircase {n : ℕ} (inst : StripInstance n) : Layout inst where
  x i := if n ≤ 1 then 1 / 2 else 1 / 2 + (inst.w - 1) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ)
  rank := Equiv.refl (Fin n)
  hx_lo i := by
    split_ifs with h
    · exact le_rfl
    · have hw : 0 < inst.w - 1 := by linarith [inst.hw_gt]
      have hden : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnum : (0 : ℝ) ≤ (inst.w - 1) * (i.1 : ℝ) :=
        mul_nonneg (le_of_lt hw) (Nat.cast_nonneg _)
      linarith [div_nonneg hnum hden]
  hx_hi i := by
    split_ifs with h
    · linarith [inst.hw_gt]
    · have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : (i.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hw : 0 < inst.w - 1 := by linarith [inst.hw_gt]
      have hfrac : (inst.w - 1) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ inst.w - 1 := by
        rw [div_le_iff₀ hden]
        nlinarith
      linarith

/-- `uniformXStaircase` is a proper up-right staircase. -/
theorem uniformXStaircase_isProperStaircaseUpRight {n : ℕ} (inst : StripInstance n) :
    (uniformXStaircase inst).IsProperStaircaseUpRight := by
  rw [(uniformXStaircase inst).isProperStaircaseUpRight_iff]
  refine ⟨fun a b hab ↦ ?_, fun _ ↦ rfl⟩
  simp only [uniformXStaircase]
  have hn : ¬ n ≤ 1 := by omega
  simp only [hn, ↓reduceIte]
  have hw : 0 < inst.w - 1 := by linarith [inst.hw_gt]
  have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
  have hmul : (inst.w - 1) * (a.1 : ℝ) < (inst.w - 1) * (b.1 : ℝ) :=
    mul_lt_mul_of_pos_left hlt hw
  linarith [div_lt_div_of_pos_right hmul hden]

/-- `uniformXStaircase` has strictly positive gap. -/
theorem uniformXStaircase_reasonable {n : ℕ} (inst : StripInstance n) (hn : 0 < n) :
    (uniformXStaircase inst).IsReasonable hn := by
  rw [(uniformXStaircase inst).isReasonable_iff]
  obtain ⟨i, hi⟩ := (uniformXStaircase inst).exists_squareGap_eq_gap hn
  rw [← hi]
  by_cases hlast : i.1 + 1 < n
  · have hprop := uniformXStaircase_isProperStaircaseUpRight inst
    have hprop' := (uniformXStaircase inst).isProperStaircaseUpRight_iff.mp hprop
    have hge := (uniformXStaircase inst).squareGap_ge_properStaircaseUpRight hprop hlast
    have hdx : 0 < (uniformXStaircase inst).x ⟨i.1 + 1, hlast⟩ - (uniformXStaircase inst).x i :=
      sub_pos.mpr (hprop'.1 (Nat.lt_succ_self i.1))
    have hdy : 0 < inst.y ⟨i.1 + 1, hlast⟩ - inst.y i :=
      sub_pos.mpr (inst.hy_strictMono (Nat.lt_succ_self i.1))
    have hmin : 0 < min (1 : ℝ) (inst.y ⟨i.1 + 1, hlast⟩ - inst.y i) :=
      lt_min zero_lt_one hdy
    linarith
  · have htop : i = (uniformXStaircase inst).top hn := by
      rw [(uniformXStaircase inst).eq_top_iff hn]
      ext
      simp only [uniformXStaircase, Equiv.refl_apply]
      omega
    rw [htop, (uniformXStaircase inst).squareGap_top hn]
    norm_num

/-- Lemma 1 (`obs:positive_gap`, `main.tex:182-184`):
For every instance with `n ≥ 1` squares, there is a staircase layout with positive gap. -/
theorem exists_staircase_positive_gap {n : ℕ} (inst : StripInstance n) (hn : 0 < n) :
    ∃ L : Layout inst, L.IsStaircase ∧ L.IsReasonable hn :=
  ⟨uniformXStaircase inst,
    (uniformXStaircase_isProperStaircaseUpRight inst).isProperStaircase.isStaircase,
    uniformXStaircase_reasonable inst hn⟩

/-- Every instance with `n ≥ 1` squares has strictly positive supremum gap. -/
theorem StripInstance.supGap_pos {n : ℕ} (inst : StripInstance n) (hn : 0 < n) :
    0 < inst.supGap hn :=
  lt_of_lt_of_le ((uniformXStaircase inst).isReasonable_iff hn |>.mp
    (uniformXStaircase_reasonable inst hn))
    ((uniformXStaircase inst).gap_le_supGap hn)

end PositiveGap

section NoOptimalExample

/-- The 3-square instance from Section 2 (`main.tex:158-160`, Figure 2):
`w = 1 + ε`, `h = 2`, `y = (1/2, 1/2 + 2ε, 1/2 + 3ε)` for `0 < ε ≤ 1/5`. -/
noncomputable def noOptimalInstance (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) : StripInstance 3 where
  w := 1 + ε
  h := 2
  y i := match i with
    | ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩ => 1 / 2 + 2 * ε
    | ⟨2, _⟩ => 1 / 2 + 3 * ε
  hw_gt := by linarith
  hw_le := by linarith
  hh_gt := by norm_num
  hy_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢
    · exact absurd hab (lt_irrefl _)
    · linarith
    · linarith
    · exfalso; exact not_lt_of_ge (by decide : (0 : Fin 3) ≤ 1) hab
    · exact absurd hab (lt_irrefl _)
    · linarith
    · exfalso; exact not_lt_of_ge (by decide : (0 : Fin 3) ≤ 2) hab
    · exfalso; exact not_lt_of_ge (by decide : (1 : Fin 3) ≤ 2) hab
    · exact absurd hab (lt_irrefl _)
  hy_lo := by
    intro i; fin_cases i <;> dsimp <;> linarith
  hy_hi := by
    intro i; fin_cases i <;> dsimp <;> linarith

/-- Every layout of `noOptimalInstance ε` has gap strictly less than `2ε`. -/
theorem noOptimalInstance_gap_lt {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5)
    (L : Layout (noOptimalInstance ε hε0 hε)) :
    L.gap (by omega) < 2 * ε := by
  let inst := noOptimalInstance ε hε0 hε
  let s0 : Fin 3 := ⟨0, by omega⟩
  let s1 : Fin 3 := ⟨1, by omega⟩
  let s2 : Fin 3 := ⟨2, by omega⟩
  have hy0 : inst.y s0 = 1 / 2 := rfl
  have hy1 : inst.y s1 = 1 / 2 + 2 * ε := rfl
  have hy2 : inst.y s2 = 1 / 2 + 3 * ε := rfl
  have hx_lo : ∀ i, 1 / 2 ≤ L.x i := L.hx_lo
  have hx_hi : ∀ i, L.x i ≤ 1 / 2 + ε := fun i ↦ by
    have := L.hx_hi i; simp [noOptimalInstance] at this; linarith
  have hbot_cases : L.bottom (by omega) = s0 ∨ L.bottom (by omega) = s1 ∨
      L.bottom (by omega) = s2 := by
    have hlt := (L.bottom (by omega)).2
    have hval : (L.bottom (by omega)).1 = 0 ∨ (L.bottom (by omega)).1 = 1 ∨
        (L.bottom (by omega)).1 = 2 := by omega
    rcases hval with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hbot_cases with hb0 | hb1 | hb2
  · -- Case 1: s0 is bottom.
    have hb01 : L.behind s0 s1 := by
      rw [← hb0]; exact L.behind_bottom_of_ne (by omega) (by rw [hb0]; decide)
    have hb02 : L.behind s0 s2 := by
      rw [← hb0]; exact L.behind_bottom_of_ne (by omega) (by rw [hb0]; decide)
    have hgap0 : L.gap (by omega) ≤ L.squareGap s0 := L.gap_le (by omega) s0
    have hB : L.visibleBottomLen s0 ≤ 1 := L.visibleBottomLen_le_one s0
    rcases le_total (L.x s1) (L.x s0) with h10 | h01
    · rcases le_total (L.x s2) (L.x s0) with h20 | h02
      · -- Both s1, s2 weakly left of s0: examine behind(s1, s2) or s0 = s1/s2
        rcases L.behind_or_behind_of_ne (show s1 ≠ s2 by decide) with h12 | h21
        · have hgap1 := L.gap_le (by omega) s1
          rcases le_total (L.x s1) (L.x s2) with h12x | h21x
          · have hL1 := L.visibleLeftLen_le_one s1
            have hB1 := L.visibleBottomLen_le_one s1
            have hR1 := L.visibleRightLen_le_sub_of_above h12 h12x (by linarith)
            have hT1 := L.visibleTopLen_le_sub_of_right h12 h12x (by linarith) (by linarith)
            by_cases heq : L.x s2 = L.x s0
            · have hT0 := L.visibleTopLen_eq_zero_of_pair hb02 hb02 (le_of_eq heq)
                (le_of_eq heq.symm) (by linarith) (by linarith) (by linarith) (by linarith)
              have hL0 := L.visibleLeftLen_le_sub_of_above hb02 (le_of_eq heq) (by linarith)
              have hR0 := L.visibleRightLen_le_sub_of_above hb02 (le_of_eq heq.symm) (by linarith)
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
              linarith
            · have hlt : L.x s2 < L.x s0 := lt_of_le_of_ne h20 heq
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap1
              linarith [hx_lo s1, hx_hi s0]
          · have hR1 := L.visibleRightLen_le_one s1
            have hB1 := L.visibleBottomLen_le_one s1
            have hL1 := L.visibleLeftLen_le_sub_of_above h12 h21x (by linarith)
            have hT1 := L.visibleTopLen_le_sub_of_left h12 h21x (by linarith) (by linarith)
            by_cases heq : L.x s1 = L.x s0
            · have hT0 := L.visibleTopLen_eq_zero_of_pair hb01 hb01 (le_of_eq heq)
                (le_of_eq heq.symm) (by linarith) (by linarith) (by linarith) (by linarith)
              have hL0 := L.visibleLeftLen_le_sub_of_above hb01 (le_of_eq heq) (by linarith)
              have hR0 := L.visibleRightLen_le_sub_of_above hb01 (le_of_eq heq.symm) (by linarith)
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
              linarith
            · have hlt : L.x s1 < L.x s0 := lt_of_le_of_ne h10 heq
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap1
              linarith [hx_lo s2, hx_hi s0]
        · have hgap2 := L.gap_le (by omega) s2
          rcases le_total (L.x s1) (L.x s2) with h12x | h21x
          · have hR2 := L.visibleRightLen_le_one s2
            have hT2 := L.visibleTopLen_le_one s2
            have hL2 := L.visibleLeftLen_le_sub_of_below h21 h12x (by linarith)
            have hB2 := L.visibleBottomLen_le_sub_of_left h21 h12x (by linarith) (by linarith)
            by_cases heq : L.x s2 = L.x s0
            · have hT0 := L.visibleTopLen_eq_zero_of_pair hb02 hb02 (le_of_eq heq)
                (le_of_eq heq.symm) (by linarith) (by linarith) (by linarith) (by linarith)
              have hL0 := L.visibleLeftLen_le_sub_of_above hb02 (le_of_eq heq) (by linarith)
              have hR0 := L.visibleRightLen_le_sub_of_above hb02 (le_of_eq heq.symm) (by linarith)
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
              linarith
            · have hlt : L.x s2 < L.x s0 := lt_of_le_of_ne h20 heq
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap2
              linarith [hx_lo s1, hx_hi s0]
          · have hL2 := L.visibleLeftLen_le_one s2
            have hT2 := L.visibleTopLen_le_one s2
            have hR2 := L.visibleRightLen_le_sub_of_below h21 h21x (by linarith)
            have hB2 := L.visibleBottomLen_le_sub_of_right h21 h21x (by linarith) (by linarith)
            by_cases heq : L.x s1 = L.x s0
            · have hT0 := L.visibleTopLen_eq_zero_of_pair hb01 hb01 (le_of_eq heq)
                (le_of_eq heq.symm) (by linarith) (by linarith) (by linarith) (by linarith)
              have hL0 := L.visibleLeftLen_le_sub_of_above hb01 (le_of_eq heq) (by linarith)
              have hR0 := L.visibleRightLen_le_sub_of_above hb01 (le_of_eq heq.symm) (by linarith)
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
              linarith
            · have hlt : L.x s1 < L.x s0 := lt_of_le_of_ne h10 heq
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap2
              linarith [hx_lo s2, hx_hi s0]
      · -- s1 left of s0, s2 right of s0 -> top side of s0 is completely covered!
        have hT := L.visibleTopLen_eq_zero_of_pair hb01 hb02 h10 h02
          (by linarith) (by linarith) (by linarith) (by linarith)
        have hL := L.visibleLeftLen_le_sub_of_above hb01 h10 (by linarith)
        have hR := L.visibleRightLen_le_sub_of_above hb02 h02 (by linarith)
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
        linarith
    · rcases le_total (L.x s2) (L.x s0) with h20 | h02
      · -- s2 left of s0, s1 right of s0 -> top side of s0 is completely covered!
        have hT := L.visibleTopLen_eq_zero_of_pair hb02 hb01 h20 h01
          (by linarith) (by linarith) (by linarith) (by linarith)
        have hL := L.visibleLeftLen_le_sub_of_above hb02 h20 (by linarith)
        have hR := L.visibleRightLen_le_sub_of_above hb01 h01 (by linarith)
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
        linarith
      · -- Both s1, s2 weakly right of s0
        rcases L.behind_or_behind_of_ne (show s1 ≠ s2 by decide) with h12 | h21
        · have hgap1 := L.gap_le (by omega) s1
          rcases le_total (L.x s1) (L.x s2) with h12x | h21x
          · have hL1 := L.visibleLeftLen_le_one s1
            have hB1 := L.visibleBottomLen_le_one s1
            have hR1 := L.visibleRightLen_le_sub_of_above h12 h12x (by linarith)
            have hT1 := L.visibleTopLen_le_sub_of_right h12 h12x (by linarith) (by linarith)
            by_cases heq : L.x s0 = L.x s1
            · have hT0 := L.visibleTopLen_eq_zero_of_pair hb01 hb01 (le_of_eq heq.symm)
                (le_of_eq heq) (by linarith) (by linarith) (by linarith) (by linarith)
              have hL0 := L.visibleLeftLen_le_sub_of_above hb01 (le_of_eq heq.symm) (by linarith)
              have hR0 := L.visibleRightLen_le_sub_of_above hb01 (le_of_eq heq) (by linarith)
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
              linarith
            · have hlt : L.x s0 < L.x s1 := lt_of_le_of_ne h01 heq
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap1
              linarith [hx_lo s0, hx_hi s2]
          · have hR1 := L.visibleRightLen_le_one s1
            have hB1 := L.visibleBottomLen_le_one s1
            have hL1 := L.visibleLeftLen_le_sub_of_above h12 h21x (by linarith)
            have hT1 := L.visibleTopLen_le_sub_of_left h12 h21x (by linarith) (by linarith)
            by_cases heq : L.x s0 = L.x s2
            · have hT0 := L.visibleTopLen_eq_zero_of_pair hb02 hb02 (le_of_eq heq.symm)
                (le_of_eq heq) (by linarith) (by linarith) (by linarith) (by linarith)
              have hL0 := L.visibleLeftLen_le_sub_of_above hb02 (le_of_eq heq.symm) (by linarith)
              have hR0 := L.visibleRightLen_le_sub_of_above hb02 (le_of_eq heq) (by linarith)
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
              linarith
            · have hlt : L.x s0 < L.x s2 := lt_of_le_of_ne h02 heq
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap1
              linarith [hx_lo s0, hx_hi s1]
        · have hgap2 := L.gap_le (by omega) s2
          rcases le_total (L.x s1) (L.x s2) with h12x | h21x
          · have hR2 := L.visibleRightLen_le_one s2
            have hT2 := L.visibleTopLen_le_one s2
            have hL2 := L.visibleLeftLen_le_sub_of_below h21 h12x (by linarith)
            have hB2 := L.visibleBottomLen_le_sub_of_left h21 h12x (by linarith) (by linarith)
            by_cases heq : L.x s0 = L.x s1
            · have hT0 := L.visibleTopLen_eq_zero_of_pair hb01 hb01 (le_of_eq heq.symm)
                (le_of_eq heq) (by linarith) (by linarith) (by linarith) (by linarith)
              have hL0 := L.visibleLeftLen_le_sub_of_above hb01 (le_of_eq heq.symm) (by linarith)
              have hR0 := L.visibleRightLen_le_sub_of_above hb01 (le_of_eq heq) (by linarith)
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
              linarith
            · have hlt : L.x s0 < L.x s1 := lt_of_le_of_ne h01 heq
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap2
              linarith [hx_lo s0, hx_hi s2]
          · have hL2 := L.visibleLeftLen_le_one s2
            have hT2 := L.visibleTopLen_le_one s2
            have hR2 := L.visibleRightLen_le_sub_of_below h21 h21x (by linarith)
            have hB2 := L.visibleBottomLen_le_sub_of_right h21 h21x (by linarith) (by linarith)
            by_cases heq : L.x s0 = L.x s2
            · have hT0 := L.visibleTopLen_eq_zero_of_pair hb02 hb02 (le_of_eq heq.symm)
                (le_of_eq heq) (by linarith) (by linarith) (by linarith) (by linarith)
              have hL0 := L.visibleLeftLen_le_sub_of_above hb02 (le_of_eq heq.symm) (by linarith)
              have hR0 := L.visibleRightLen_le_sub_of_above hb02 (le_of_eq heq) (by linarith)
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
              linarith
            · have hlt : L.x s0 < L.x s2 := lt_of_le_of_ne h02 heq
              rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap2
              linarith [hx_lo s0, hx_hi s1]
  · -- Case 2: s1 is bottom. Both s0 (below) and s2 (above) are in front of s1!
    have hb10 : L.behind s1 s0 := by
      rw [← hb1]; exact L.behind_bottom_of_ne (by omega) (by rw [hb1]; decide)
    have hb12 : L.behind s1 s2 := by
      rw [← hb1]; exact L.behind_bottom_of_ne (by omega) (by rw [hb1]; decide)
    have hgap1 : L.gap (by omega) ≤ L.squareGap s1 := L.gap_le (by omega) s1
    rcases le_total (L.x s0) (L.x s1) with h01 | h10
    · rcases le_total (L.x s2) (L.x s1) with h21 | h12
      · have hL := L.visibleLeftLen_eq_zero_of_covered (L.leftSideCovered_of_pair hb10 hb12
          h01 h21 (by linarith) (by linarith) (by linarith))
        have hR := L.visibleRightLen_le_one s1
        have hB := L.visibleBottomLen_le_sub_of_left hb10 h01 (by linarith) (by linarith)
        have hT := L.visibleTopLen_le_sub_of_left hb12 h21 (by linarith) (by linarith)
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap1
        linarith [hx_lo s0, hx_lo s2, hx_hi s1]
      · have hP := L.visPerim_le_two_of_bracketed_dl_ur hb10 hb12 h01 h12
          (by linarith) (by linarith) (by linarith)
        rw [L.squareGap_eq_sub] at hgap1
        linarith
    · rcases le_total (L.x s2) (L.x s1) with h21 | h12
      · have hP := L.visPerim_le_two_of_bracketed_ul_dr hb12 hb10 h21 h10
          (by linarith) (by linarith) (by linarith)
        rw [L.squareGap_eq_sub] at hgap1
        linarith
      · have hR := L.visibleRightLen_eq_zero_of_covered (L.rightSideCovered_of_pair hb10 hb12
          h10 h12 (by linarith) (by linarith) (by linarith))
        have hL := L.visibleLeftLen_le_one s1
        have hB := L.visibleBottomLen_le_sub_of_right hb10 h10 (by linarith) (by linarith)
        have hT := L.visibleTopLen_le_sub_of_right hb12 h12 (by linarith) (by linarith)
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap1
        linarith [hx_hi s0, hx_hi s2, hx_lo s1]
  · -- Case 3: s2 is bottom. Both s0 and s1 are in front of s2.
    have hb20 : L.behind s2 s0 := by
      rw [← hb2]; exact L.behind_bottom_of_ne (by omega) (by rw [hb2]; decide)
    have hb21 : L.behind s2 s1 := by
      rw [← hb2]; exact L.behind_bottom_of_ne (by omega) (by rw [hb2]; decide)
    have hgap2 : L.gap (by omega) ≤ L.squareGap s2 := L.gap_le (by omega) s2
    by_cases hx01 : L.x s0 = L.x s1
    · rcases L.behind_or_behind_of_ne (show s0 ≠ s1 by decide) with h01 | h10
      · have hgap0 := L.gap_le (by omega) s0
        have hT := L.visibleTopLen_eq_zero_of_pair h01 h01 (le_of_eq hx01.symm) (le_of_eq hx01)
          (by linarith) (by linarith) (by linarith) (by linarith)
        have hL := L.visibleLeftLen_le_sub_of_above h01 (le_of_eq hx01.symm) (by linarith)
        have hR := L.visibleRightLen_le_sub_of_above h01 (le_of_eq hx01) (by linarith)
        have hB := L.visibleBottomLen_le_one s0
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
        linarith
      · have hgap1 := L.gap_le (by omega) s1
        have hB := L.visibleBottomLen_eq_zero_of_pair h10 h10 (le_of_eq hx01) (le_of_eq hx01.symm)
          (by linarith) (by linarith) (by linarith) (by linarith)
        have hL := L.visibleLeftLen_le_sub_of_below h10 (le_of_eq hx01) (by linarith)
        have hR := L.visibleRightLen_le_sub_of_below h10 (le_of_eq hx01.symm) (by linarith)
        have hT := L.visibleTopLen_le_one s1
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap1
        linarith
    · have hT2 := L.visibleTopLen_le_one s2
      rcases le_total (L.x s0) (L.x s2) with h02 | h20
      · rcases le_total (L.x s1) (L.x s2) with h12 | h21
        · have hL2 := L.visibleLeftLen_le_sub_of_below hb21 h12 (by linarith)
          have hR2 := L.visibleRightLen_le_one s2
          have hB20 := L.visibleBottomLen_le_sub_of_left hb20 h02 (by linarith) (by linarith)
          have hB21 := L.visibleBottomLen_le_sub_of_left hb21 h12 (by linarith) (by linarith)
          rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap2
          rcases lt_or_gt_of_ne hx01 with hlt | hgt
          · linarith [hx_lo s0, hx_hi s2]
          · linarith [hx_lo s1, hx_hi s2]
        · have hB2 := L.visibleBottomLen_eq_zero_of_pair hb20 hb21 h02 h21
            (by linarith) (by linarith) (by linarith) (by linarith)
          have hL2 := L.visibleLeftLen_le_sub_of_below hb20 h02 (by linarith)
          have hR2 := L.visibleRightLen_le_sub_of_below hb21 h21 (by linarith)
          rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap2
          linarith
      · rcases le_total (L.x s1) (L.x s2) with h12 | h21
        · have hB2 := L.visibleBottomLen_eq_zero_of_pair hb21 hb20 h12 h20
            (by linarith) (by linarith) (by linarith) (by linarith)
          have hL2 := L.visibleLeftLen_le_sub_of_below hb21 h12 (by linarith)
          have hR2 := L.visibleRightLen_le_sub_of_below hb20 h20 (by linarith)
          rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap2
          linarith
        · have hR2 := L.visibleRightLen_le_sub_of_below hb21 h21 (by linarith)
          have hL2 := L.visibleLeftLen_le_one s2
          have hB20 := L.visibleBottomLen_le_sub_of_right hb20 h20 (by linarith) (by linarith)
          have hB21 := L.visibleBottomLen_le_sub_of_right hb21 h21 (by linarith) (by linarith)
          rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap2
          rcases lt_or_gt_of_ne hx01 with hlt | hgt
          · linarith [hx_hi s1, hx_lo s2]
          · linarith [hx_hi s0, hx_lo s2]

/-- For every `δ > 0`, `noOptimalInstance ε` admits a layout with gap strictly greater than
`2ε - δ`. -/
theorem noOptimalInstance_exists_gap_gt {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) (hδ : 0 < δ) :
    ∃ L : Layout (noOptimalInstance ε hε0 hε), 2 * ε - δ < L.gap (by omega) := by
  let η : ℝ := min (ε / 2) (δ / 2)
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηδ : η ≤ δ / 2 := min_le_right _ _
  let L : Layout (noOptimalInstance ε hε0 hε) :=
    { x := fun i ↦ match i with
        | ⟨0, _⟩ => 1 / 2 + ε
        | ⟨1, _⟩ => 1 / 2 + ε - η
        | ⟨2, _⟩ => 1 / 2
      rank := Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
      hx_lo := fun i ↦ by fin_cases i <;> simp <;> linarith
      hx_hi := fun i ↦ by fin_cases i <;> simp [noOptimalInstance] <;> linarith }
  refine ⟨L, ?_⟩
  obtain ⟨i, hi⟩ := L.exists_squareGap_eq_gap (by omega)
  rw [← hi]
  fin_cases i
  · have htop : (⟨0, by omega⟩ : Fin 3) = L.top (by omega) := by
      rw [L.eq_top_iff (by omega)]
      simp [L]
    rw [htop, L.squareGap_top (by omega)]
    linarith
  · have hL1 : L.visibleLeftLen ⟨1, by omega⟩ = 1 :=
      L.visibleLeftLen_eq_one_of_forall fun j hbj hxj ↦ by
        rw [L.behind_iff] at hbj
        fin_cases j
        · simp only [L] at hxj; linarith
        · simp [L] at hbj
        · simp [L] at hbj
    have hT1 : L.visibleTopLen ⟨1, by omega⟩ = 1 :=
      L.visibleTopLen_eq_one_of_forall fun j hbj hyj ↦ by
        rw [L.behind_iff] at hbj
        fin_cases j
        · simp only [noOptimalInstance] at hyj; linarith
        · simp [L] at hbj
        · simp [L] at hbj
    have hR1 : 2 * ε ≤ L.visibleRightLen ⟨1, by omega⟩ := by
      have h := L.le_visibleRightLen_of_Ioo (i := ⟨1, by omega⟩)
        (a := 1 / 2 + 1 / 2) (b := 1 / 2 + 2 * ε + 1 / 2)
        (by simp [noOptimalInstance]; linarith) (by simp [noOptimalInstance])
        (fun j hbj _ ↦ by
          rw [L.behind_iff] at hbj
          fin_cases j
          · constructor
            · intro h; simp only [noOptimalInstance] at h ⊢; linarith
            · intro h; simp only [noOptimalInstance] at h ⊢; linarith
          · simp [L] at hbj
          · simp [L] at hbj)
      linarith
    have hB1 : η ≤ L.visibleBottomLen ⟨1, by omega⟩ := by
      have h := L.le_visibleBottomLen_of_Ioo (i := ⟨1, by omega⟩)
        (a := (1 / 2 + ε - η) - 1 / 2) (b := (1 / 2 + ε) - 1 / 2)
        (by simp [L]) (by simp [L]; linarith)
        (fun j hbj _ _ ↦ by
          rw [L.behind_iff] at hbj
          fin_cases j
          · constructor
            · intro h; simp only [L] at h ⊢; linarith
            · intro h; simp only [L] at h ⊢; linarith
          · simp [L] at hbj
          · simp [L] at hbj)
      linarith
    rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
    linarith
  · have hL2 : L.visibleLeftLen ⟨2, by omega⟩ = 1 :=
      L.visibleLeftLen_eq_one_of_forall fun j hbj hxj ↦ by
        rw [L.behind_iff] at hbj
        fin_cases j
        · simp only [L] at hxj; linarith
        · simp only [L] at hxj; linarith
        · simp [L] at hbj
    have hT2 : L.visibleTopLen ⟨2, by omega⟩ = 1 :=
      L.visibleTopLen_eq_one_of_forall fun j hbj hyj ↦ by
        rw [L.behind_iff] at hbj
        fin_cases j
        · simp only [noOptimalInstance] at hyj; linarith
        · simp only [noOptimalInstance] at hyj; linarith
        · simp [L] at hbj
    have hR2 : ε ≤ L.visibleRightLen ⟨2, by omega⟩ := by
      have h := L.le_visibleRightLen_of_Ioo (i := ⟨2, by omega⟩)
        (a := 1 / 2 + 2 * ε + 1 / 2) (b := 1 / 2 + 3 * ε + 1 / 2)
        (by simp [noOptimalInstance]; linarith) (by simp [noOptimalInstance])
        (fun j hbj _ ↦ by
          rw [L.behind_iff] at hbj
          fin_cases j
          · constructor
            · intro h; simp only [noOptimalInstance] at h ⊢; linarith
            · intro h; simp only [noOptimalInstance] at h ⊢; linarith
          · constructor
            · intro h; simp only [noOptimalInstance] at h ⊢; linarith
            · intro h; simp only [noOptimalInstance] at h ⊢; linarith
          · simp [L] at hbj)
      linarith
    have hB2 : ε - η ≤ L.visibleBottomLen ⟨2, by omega⟩ := by
      have h := L.le_visibleBottomLen_of_Ioo (i := ⟨2, by omega⟩)
        (a := 1 / 2 - 1 / 2) (b := (1 / 2 + ε - η) - 1 / 2)
        (by simp [L]) (by simp [L]; linarith)
        (fun j hbj _ _ ↦ by
          rw [L.behind_iff] at hbj
          fin_cases j
          · constructor
            · intro h; simp only [L] at h ⊢; linarith
            · intro h; simp only [L] at h ⊢; linarith
          · constructor
            · intro h; simp only [L] at h ⊢; linarith
            · intro h; simp only [L] at h ⊢; linarith
          · simp [L] at hbj)
      linarith
    rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
    linarith

/-- The supremum gap of `noOptimalInstance ε` equals `2ε`. -/
theorem noOptimalInstance_supGap_eq {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    (noOptimalInstance ε hε0 hε).supGap (by omega) = 2 * ε := by
  apply le_antisymm
  · exact (noOptimalInstance ε hε0 hε).supGap_le (by omega) fun L ↦
      le_of_lt (noOptimalInstance_gap_lt hε0 hε L)
  · by_contra hlt
    push Not at hlt
    set δ := 2 * ε - (noOptimalInstance ε hε0 hε).supGap (by omega)
    have hδ : 0 < δ := by linarith
    obtain ⟨L, hL⟩ := noOptimalInstance_exists_gap_gt hε0 hε hδ
    have hle := L.gap_le_supGap (by omega)
    linarith

/-- Section 2 Example (`main.tex:158-160`): no layout of `noOptimalInstance ε` attains its
supremum gap `2ε`. -/
theorem noOptimalInstance_no_optimal_layout {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    ¬ ∃ L : Layout (noOptimalInstance ε hε0 hε),
      L.gap (by omega) = (noOptimalInstance ε hε0 hε).supGap (by omega) := by
  rintro ⟨L, hL⟩
  rw [noOptimalInstance_supGap_eq hε0 hε] at hL
  linarith [noOptimalInstance_gap_lt hε0 hε L]

end NoOptimalExample

end Papers.arxiv_2310_01147
