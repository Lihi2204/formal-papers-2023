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

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 4: The Zigzag Layout for Uniformly Spaced Squares

This module formalizes the zigzag layout and its exact gap lemma (`main.tex:377-394`,
Figure 6 / `fig:uniform_placing`) from Section 4 (`sec:slabcase`) of `arXiv:2310.01147`.

## Main definitions

- `zigzagSlot`: horizontal grid slot `0, ..., 2⌊k⌋ - 1` alternating up-right and up-left
  across bundles of `⌊k⌋` consecutive squares.
- `zigzagLayout`: the zigzag layout for any uniformly spaced instance with step `1 / k` (`k ≥ 1`).

## Main results

- `zigzagLayout_gap_eq`: exact gap formula
  `(zigzagLayout inst k hk).gap = 1 / k + (w - 1) / (2⌊k⌋ - 1)` for `1 < w ≤ 2`, `k ≥ 1`, `n ≥ 2`.
- `zigzagLayout_gap_ge` (Lemma, `main.tex:379-384`): when `w = 2`, the zigzag layout has gap at
  least `1 / k + 1 / (2k - 1)`.
- `zigzagLayout_gap_eq_of_nat`: when `w = 2` and `k ∈ ℕ` (`k ≥ 1`), the zigzag layout has exact
  gap `1 / k + 1 / (2k - 1)`.
-/

public section

namespace Papers.arxiv_2310_01147

/-- Grid slot index in `{0, ..., 2 * m - 1}` for square `i` in bundles of size `m`:
even bundles traverse `0, 1, ..., m - 1` (facing up-right) and odd bundles traverse
`2m - 1, 2m - 2, ..., m` (facing up-left). -/
def zigzagSlot (m i : ℕ) : ℕ :=
  if (i / m) % 2 = 0 then i % m else 2 * m - 1 - i % m

/-- `zigzagSlot m i` always lies in `{0, ..., 2m - 1}` when `1 ≤ m`. -/
theorem zigzagSlot_le (m i : ℕ) (hm : 1 ≤ m) : zigzagSlot m i ≤ 2 * m - 1 := by
  unfold zigzagSlot
  have hmod : i % m < m := Nat.mod_lt i hm
  split_ifs <;> omega

/-- The zigzag layout (`main.tex:386-393`) for a strip instance with bundle size `⌊k⌋₊`. -/
noncomputable def zigzagLayout {n : ℕ} (inst : StripInstance n) (k : ℝ) (hk : 1 ≤ k) :
    Layout inst where
  x i :=
    let m := Nat.floor k
    1 / 2 + (inst.w - 1) * (zigzagSlot m i.1 : ℝ) / ((2 * m - 1 : ℕ) : ℝ)
  rank := Equiv.refl (Fin n)
  hx_lo i := by
    have hm : 1 ≤ Nat.floor k := Nat.le_floor (by exact_mod_cast hk)
    have hnum : 0 ≤ (inst.w - 1) * (zigzagSlot (Nat.floor k) i.1 : ℝ) :=
      mul_nonneg (by linarith [inst.hw_gt]) (Nat.cast_nonneg _)
    linarith [div_nonneg hnum (Nat.cast_nonneg (2 * Nat.floor k - 1))]
  hx_hi i := by
    have hm : 1 ≤ Nat.floor k := Nat.le_floor (by exact_mod_cast hk)
    have hden : (0 : ℝ) < ((2 * Nat.floor k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (zigzagSlot (Nat.floor k) i.1 : ℝ) ≤ ((2 * Nat.floor k - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (zigzagSlot_le _ _ hm)
    have hw : 0 < inst.w - 1 := by linarith [inst.hw_gt]
    have hfrac : (inst.w - 1) * (zigzagSlot (Nat.floor k) i.1 : ℝ) /
        ((2 * Nat.floor k - 1 : ℕ) : ℝ) ≤ inst.w - 1 := by
      rw [div_le_iff₀ hden]; nlinarith
    linarith

/-- Exact gap of the zigzag layout (`main.tex:379-394`):
for any uniformly spaced instance (`y_{i+1} - y_i = 1 / k`, `k ≥ 1`, `n ≥ 2`),
`(zigzagLayout inst k hk).gap = 1 / k + (w - 1) / (2⌊k⌋ - 1)`. -/
theorem zigzagLayout_gap_eq {n : ℕ} {inst : StripInstance n} {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (zigzagLayout inst k hk).gap (by omega) =
      1 / k + (inst.w - 1) / ((2 * Nat.floor k - 1 : ℕ) : ℝ) := by
  set m := Nat.floor k
  let L := zigzagLayout inst k hk
  have hm : 1 ≤ m := Nat.le_floor (by exact_mod_cast hk)
  have hk_lt : k < (m : ℝ) + 1 := Nat.lt_floor_add_one k
  have hk_pos : 0 < k := by linarith
  have hw_pos : 0 < inst.w - 1 := by linarith [inst.hw_gt]
  have hden_pos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdx_unit_pos : 0 < (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) := div_pos hw_pos hden_pos
  have hdx_unit_le_one : (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hden_pos]
    have h1 : (1 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    linarith [inst.hw_le]
  have hdy_le_one : 1 / k ≤ 1 := by rw [div_le_one hk_pos]; exact hk
  -- Key separation: bundles at distance ≥ 2 do not overlap vertically.
  have hfar : ∀ i j : Fin n, i.1 / m + 2 ≤ j.1 / m → inst.y i + 1 < inst.y j := by
    intro i j hdiv
    have hdiff_nat : m + 1 ≤ j.1 - i.1 := by
      have hi1 : i.1 < (i.1 / m + 1) * m := by
        have := Nat.div_add_mod i.1 m
        have := Nat.mod_lt i.1 hm
        nlinarith
      have hj1 : (i.1 / m + 2) * m ≤ j.1 := by
        have := Nat.div_mul_le_self j.1 m
        nlinarith
      have hmul : (i.1 / m + 1) * m + m = (i.1 / m + 2) * m := by ring
      omega
    have hdiff_real : (m : ℝ) + 1 ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
      have : ((m + 1 : ℕ) : ℝ) ≤ ((j.1 - i.1 : ℕ) : ℝ) := Nat.cast_le.mpr hdiff_nat
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hy := hu.y_sub_eq i j
    have hgt : 1 < ((j.1 : ℝ) - (i.1 : ℝ)) / k := by
      rw [one_lt_div hk_pos]
      linarith
    linarith
  apply le_antisymm
  · -- Upper bound from square 0 and square 1.
    let s0 : Fin n := ⟨0, by omega⟩
    let s1 : Fin n := ⟨1, by omega⟩
    have hgap0 := L.gap_le (by omega) s0
    have hb01 : L.behind s0 s1 := by
      rw [L.behind_iff]; simp [L, zigzagLayout, s0, s1]
    have hslot0 : zigzagSlot m 0 = 0 := by simp [zigzagSlot]
    have hslot1 : zigzagSlot m 1 = 1 := by
      unfold zigzagSlot
      rcases eq_or_lt_of_le hm with hm1 | hm2
      · rw [← hm1]; simp
      · have hdiv : 1 / m = 0 := Nat.div_eq_of_lt hm2
        have hmod : 1 % m = 1 := Nat.mod_eq_of_lt hm2
        simp [hdiv, hmod]
    have hx0 : L.x s0 = 1 / 2 := by
      simp only [L, zigzagLayout, s0]
      change 1 / 2 + (inst.w - 1) * (zigzagSlot m 0 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) = 1 / 2
      simp [hslot0]
    have hx1 : L.x s1 = 1 / 2 + (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) := by
      simp only [L, zigzagLayout, s1]
      change 1 / 2 + (inst.w - 1) * (zigzagSlot m 1 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) = _
      simp [hslot1]
    have hy01 : inst.y s1 - inst.y s0 = 1 / k := by
      simpa [s0, s1, one_div] using hu.y_sub_eq s0 s1
    have hR := L.visibleRightLen_le_sub_of_above hb01 (by linarith)
      (by linarith [div_pos one_pos hk_pos])
    have hT := L.visibleTopLen_le_sub_of_right hb01 (by linarith)
      (by linarith [div_pos one_pos hk_pos]) (by linarith)
    rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap0
    linarith [L.visibleLeftLen_le_one s0, L.visibleBottomLen_le_one s0]
  · -- Lower bound for every square i.
    rw [L.le_gap_iff (by omega)]
    intro i
    by_cases hlast : i.1 + 1 < n
    · have hBot : L.visibleBottomLen i = 1 :=
        L.visibleBottomLen_eq_one_of_forall fun j hbj hyj ↦ by
          rw [L.behind_iff] at hbj
          have hij : i < j := by simpa [L, zigzagLayout] using hbj
          exfalso; linarith [inst.hy_strictMono hij]
      have hy_next : ∀ j : Fin n, L.behind i j → inst.y i + 1 / k ≤ inst.y j := by
        intro j hbj
        rw [L.behind_iff] at hbj
        have hij : i < j := by simpa [L, zigzagLayout] using hbj
        have h1 : (1 : ℝ) ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
          have : i.1 + 1 ≤ j.1 := hij
          have hcast : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr this
          push_cast at hcast; linarith
        have hy := hu.y_sub_eq i j
        have hdiv : 1 / k ≤ ((j.1 : ℝ) - (i.1 : ℝ)) / k :=
          div_le_div_of_nonneg_right h1 (le_of_lt hk_pos)
        linarith
      by_cases heven : (i.1 / m) % 2 = 0
      · -- Even bundle (facing up-right): every overlapping j > i has slot j ≥ slot i + 1.
        have hslot_step : ∀ j : Fin n, L.behind i j → inst.y j ≤ inst.y i + 1 →
            zigzagSlot m i.1 + 1 ≤ zigzagSlot m j.1 := by
          intro j hbj hdy
          rw [L.behind_iff] at hbj
          have hij : i < j := by simpa [L, zigzagLayout] using hbj
          have hdiv_lt : j.1 / m < i.1 / m + 2 := by
            by_contra hge
            push Not at hge
            linarith [hfar i j hge]
          have hdiv_ge : i.1 / m ≤ j.1 / m := Nat.div_le_div_right (le_of_lt hij)
          unfold zigzagSlot
          simp only [heven, ↓reduceIte]
          rcases eq_or_lt_of_le hdiv_ge with hsame | hnext
          · simp only [← hsame, heven, ↓reduceIte]
            have h1 := Nat.div_add_mod i.1 m
            have h2 := Nat.div_add_mod j.1 m
            rw [hsame] at h1
            have hlt_val : i.1 < j.1 := hij
            omega
          · have hnext_eq : j.1 / m = i.1 / m + 1 := by omega
            have hodd : (j.1 / m) % 2 ≠ 0 := by omega
            simp only [hodd, ↓reduceIte]
            have hmi : i.1 % m < m := Nat.mod_lt i.1 hm
            have hmj : j.1 % m < m := Nat.mod_lt j.1 hm
            omega
        have hx_step : ∀ j : Fin n, L.behind i j → inst.y j ≤ inst.y i + 1 →
            L.x i + (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) ≤ L.x j := by
          intro j hbj hdy
          have hs := hslot_step j hbj hdy
          have hs_real : (zigzagSlot m i.1 : ℝ) + 1 ≤ (zigzagSlot m j.1 : ℝ) := by
            exact_mod_cast hs
          simp only [L, zigzagLayout]
          have hmul : (inst.w - 1) * ((zigzagSlot m i.1 : ℝ) + 1) ≤
              (inst.w - 1) * (zigzagSlot m j.1 : ℝ) :=
            mul_le_mul_of_nonneg_left hs_real (le_of_lt hw_pos)
          have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hden_pos)
          have hring : (inst.w - 1) * ((zigzagSlot m i.1 : ℝ) + 1) / ((2 * m - 1 : ℕ) : ℝ) =
              (inst.w - 1) * (zigzagSlot m i.1 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) +
                (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) := by ring
          linarith
        have hLeft : L.visibleLeftLen i = 1 :=
          L.visibleLeftLen_eq_one_of_forall fun j hbj hxj ↦ by
            by_contra hlt
            push Not at hlt
            rw [L.behind_iff] at hbj
            have hij : i < j := by simpa [L, zigzagLayout] using hbj
            have hyj : inst.y i < inst.y j := inst.hy_strictMono hij
            rw [abs_of_pos (by linarith)] at hlt
            have hstep := hx_step j (L.behind_iff.mpr hbj) (by linarith)
            linarith
        have hRight : 1 / k ≤ L.visibleRightLen i := by
          have h := L.le_visibleRightLen_of_Ioo (i := i)
            (a := inst.y i - 1 / 2) (b := inst.y i - 1 / 2 + 1 / k)
            le_rfl (by linarith) (fun j hbj _ ↦ by
              have hyj := hy_next j hbj
              exact ⟨fun h ↦ by exfalso; linarith [div_pos one_pos hk_pos], fun _ ↦ by linarith⟩)
          linarith
        have hTop : (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) ≤ L.visibleTopLen i := by
          have h := L.le_visibleTopLen_of_Ioo (i := i)
            (a := L.x i - 1 / 2)
            (b := L.x i - 1 / 2 + (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ))
            le_rfl (by linarith) (fun j hbj _ hdy ↦ by
              have hstep := hx_step j hbj hdy
              exact ⟨fun h ↦ by exfalso; linarith, fun _ ↦ by linarith⟩)
          linarith
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
        linarith
      · -- Odd bundle (facing up-left): every overlapping j > i has slot j + 1 ≤ slot i.
        have hslot_step : ∀ j : Fin n, L.behind i j → inst.y j ≤ inst.y i + 1 →
            zigzagSlot m j.1 + 1 ≤ zigzagSlot m i.1 := by
          intro j hbj hdy
          rw [L.behind_iff] at hbj
          have hij : i < j := by simpa [L, zigzagLayout] using hbj
          have hdiv_lt : j.1 / m < i.1 / m + 2 := by
            by_contra hge
            push Not at hge
            linarith [hfar i j hge]
          have hdiv_ge : i.1 / m ≤ j.1 / m := Nat.div_le_div_right (le_of_lt hij)
          unfold zigzagSlot
          simp only [heven, ↓reduceIte]
          rcases eq_or_lt_of_le hdiv_ge with hsame | hnext
          · simp only [← hsame, heven, ↓reduceIte]
            have h1 := Nat.div_add_mod i.1 m
            have h2 := Nat.div_add_mod j.1 m
            rw [hsame] at h1
            have hmi : i.1 % m < m := Nat.mod_lt i.1 hm
            have hmj : j.1 % m < m := Nat.mod_lt j.1 hm
            have hlt_val : i.1 < j.1 := hij
            omega
          · have hnext_eq : j.1 / m = i.1 / m + 1 := by omega
            have heven_j : (j.1 / m) % 2 = 0 := by omega
            simp only [heven_j, ↓reduceIte]
            have hmi : i.1 % m < m := Nat.mod_lt i.1 hm
            have hmj : j.1 % m < m := Nat.mod_lt j.1 hm
            omega
        have hx_step : ∀ j : Fin n, L.behind i j → inst.y j ≤ inst.y i + 1 →
            L.x j + (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) ≤ L.x i := by
          intro j hbj hdy
          have hs := hslot_step j hbj hdy
          have hs_real : (zigzagSlot m j.1 : ℝ) + 1 ≤ (zigzagSlot m i.1 : ℝ) := by
            exact_mod_cast hs
          simp only [L, zigzagLayout]
          have hmul : (inst.w - 1) * ((zigzagSlot m j.1 : ℝ) + 1) ≤
              (inst.w - 1) * (zigzagSlot m i.1 : ℝ) :=
            mul_le_mul_of_nonneg_left hs_real (le_of_lt hw_pos)
          have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hden_pos)
          have hring : (inst.w - 1) * ((zigzagSlot m j.1 : ℝ) + 1) / ((2 * m - 1 : ℕ) : ℝ) =
              (inst.w - 1) * (zigzagSlot m j.1 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) +
                (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) := by ring
          linarith
        have hRight : L.visibleRightLen i = 1 :=
          L.visibleRightLen_eq_one_of_forall fun j hbj hxj ↦ by
            by_contra hlt
            push Not at hlt
            rw [L.behind_iff] at hbj
            have hij : i < j := by simpa [L, zigzagLayout] using hbj
            have hyj : inst.y i < inst.y j := inst.hy_strictMono hij
            rw [abs_of_pos (by linarith)] at hlt
            have hstep := hx_step j (L.behind_iff.mpr hbj) (by linarith)
            linarith
        have hLeft : 1 / k ≤ L.visibleLeftLen i := by
          have h := L.le_visibleLeftLen_of_Ioo (i := i)
            (a := inst.y i - 1 / 2) (b := inst.y i - 1 / 2 + 1 / k)
            le_rfl (by linarith) (fun j hbj _ ↦ by
              have hyj := hy_next j hbj
              exact ⟨fun h ↦ by exfalso; linarith [div_pos one_pos hk_pos], fun _ ↦ by linarith⟩)
          linarith
        have hTop : (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ) ≤ L.visibleTopLen i := by
          have h := L.le_visibleTopLen_of_Ioo (i := i)
            (a := L.x i + 1 / 2 - (inst.w - 1) / ((2 * m - 1 : ℕ) : ℝ))
            (b := L.x i + 1 / 2)
            (by linarith) le_rfl (fun j hbj _ hdy ↦ by
              have hstep := hx_step j hbj hdy
              exact ⟨fun _ ↦ by linarith, fun h ↦ by exfalso; linarith⟩)
          linarith
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum]
        linarith
    · -- Top square: gap = 2 ≥ 1/k + (w-1)/(2m-1).
      have htop : i = L.top (by omega) := by
        rw [L.eq_top_iff (by omega)]
        ext
        simp only [L, zigzagLayout, Equiv.refl_apply]
        omega
      rw [htop, L.squareGap_top (by omega)]
      linarith

/-- Lemma (`main.tex:379-384`): For a strip of width `w = 2` and uniform spacing `1 / k`
(`k ≥ 1`, `n ≥ 2`), the zigzag layout achieves gap at least `1 / k + 1 / (2k - 1)`. -/
theorem zigzagLayout_gap_ge {n : ℕ} {inst : StripInstance n} {k : ℝ}
    (hw : inst.w = 2) (hu : inst.IsUniformSpacing k) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    1 / k + 1 / (2 * k - 1) ≤ (zigzagLayout inst k hk).gap (by omega) := by
  rw [zigzagLayout_gap_eq hu hk hn, hw]
  have hm : 1 ≤ Nat.floor k := Nat.le_floor (by exact_mod_cast hk)
  have hfloor : (Nat.floor k : ℝ) ≤ k := Nat.floor_le (by linarith)
  have hden1 : (0 : ℝ) < ((2 * Nat.floor k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_le : ((2 * Nat.floor k - 1 : ℕ) : ℝ) ≤ 2 * k - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hinv := one_div_le_one_div_of_le hden1 hden_le
  linarith

/-- Exact equality for integer `k`: when `w = 2`, `k = (m : ℝ)` with `1 ≤ m`, and `n ≥ 2`,
the zigzag layout has gap literally equal to `1 / k + 1 / (2k - 1)`. -/
theorem zigzagLayout_gap_eq_of_nat {n m : ℕ} {inst : StripInstance n}
    (hw : inst.w = 2) (hm : 1 ≤ m) (hu : inst.IsUniformSpacing (m : ℝ)) (hn : 2 ≤ n) :
    (zigzagLayout inst (m : ℝ) (Nat.one_le_cast.mpr hm)).gap (by omega) =
      1 / (m : ℝ) + 1 / (2 * (m : ℝ) - 1) := by
  rw [zigzagLayout_gap_eq hu (Nat.one_le_cast.mpr hm) hn, hw, Nat.floor_natCast]
  rw [Nat.cast_sub (by omega)]
  push_cast
  norm_num

end Papers.arxiv_2310_01147
