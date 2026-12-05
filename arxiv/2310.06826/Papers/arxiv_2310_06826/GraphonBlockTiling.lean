module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.GraphonLimits

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2310_06826.PairColorMatching

/-!
# Symmetric Truncated Discrepancy Tiles and Block-Graphon Critical Measure

Discrepancy-tiling and measure-decomposition machinery for the finite-to-graphon direction of
`Remark 6` (`ECs_AP_cliques.tex`):

- `exists_symm_truncated_prob` and `exists_symm_truncated_tiles`: symmetric probability truncation
  shifting negligible (`< δ_trunc`) colors onto a heavy color `c₀`, and post-processed symmetric
  discrepancy tiles (`m - 1` on `badCoarse` blocks) with cut-norm discrepancy `(m + 1) ε_tile R²`.
- `blockCls`, `blockPix`, `blockTileGraphon`, `isGraphonLabeling_blockTileGraphon`: `k₁ × R`
  cell-pixel graphon construction on `unitInterval`.
- `transMeasTile`, `pixelLeMass`, and `sum_probCrit_sub_graphonCrit_le`: transition-matrix
  identities and the `bilinear_abs_sum_le_of_finset` comparison between block-transition critical
  probability and `graphonCriticalMeasure`.
-/

public section

namespace Papers.arxiv_2310_06826

open Finset MeasureTheory TauCeti TauCeti.unitInterval
open scoped unitInterval

/-! ### Truncated Probability Distributions and Symmetric Discrepancy Tiles -/

/-- Replace colors with `p_raw i j c < δ_trunc` by `0`, shifting their mass onto a color `c₀`
with `1 / m ≤ p_raw i j c₀` (requiring `δ_trunc ≤ 1 / (2 * m)`). -/
theorem exists_symm_truncated_prob {m k₁ : ℕ} (hm : 1 ≤ m)
    (p_raw : Fin k₁ → Fin k₁ → Fin m → ℝ)
    (hsymm : ∀ i j c, p_raw j i c = p_raw i j c)
    (hnn : ∀ i j c, 0 ≤ p_raw i j c)
    (hsum : ∀ i j, ∑ c : Fin m, p_raw i j c = 1)
    {δ_trunc : ℝ} (hδ0 : 0 < δ_trunc) (hδm : δ_trunc ≤ 1 / (2 * (m : ℝ))) :
    ∃ (c₀ : Fin k₁ → Fin k₁ → Fin m) (p' : Fin k₁ → Fin k₁ → Fin m → ℝ),
      (∀ i j, c₀ j i = c₀ i j) ∧
      (∀ i j c, p' j i c = p' i j c) ∧
      (∀ i j c, 0 ≤ p' i j c) ∧
      (∀ i j, ∑ c : Fin m, p' i j c = 1) ∧
      (∀ i j, δ_trunc ≤ p_raw i j (c₀ i j)) ∧
      (∀ i j c, p' i j c ≠ 0 → δ_trunc ≤ p_raw i j c) ∧
      (∀ i j, ∀ U : Finset (Fin m),
        ∑ c ∈ U, p_raw i j c ≤ ∑ c ∈ U, p' i j c + (m : ℝ) * δ_trunc) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hex_c₀ : ∀ i j, ∃ c : Fin m, 1 / (m : ℝ) ≤ p_raw i j c := fun i j ↦ by
    by_contra hnot; push Not at hnot
    have hlt : ∑ c : Fin m, p_raw i j c < ∑ _c : Fin m, (1 / (m : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ hnot c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum i j] at hlt
    have heq1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
    linarith
  choose c₀_half hc₀_half using hex_c₀
  let c₀ : Fin k₁ → Fin k₁ → Fin m := fun i j ↦ if i ≤ j then c₀_half i j else c₀_half j i
  have hc₀_symm : ∀ i j, c₀ j i = c₀ i j := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [c₀, h.le, not_le.mpr h]
    · rfl
    · simp [c₀, h.le, not_le.mpr h]
  have hc₀_ge : ∀ i j, 1 / (m : ℝ) ≤ p_raw i j (c₀ i j) := fun i j ↦ by
    dsimp only [c₀]
    split_ifs
    · exact hc₀_half i j
    · rw [hsymm j i (c₀_half j i)]
      exact hc₀_half j i
  have hδ_lt_m : δ_trunc < 1 / (m : ℝ) := by
    have : 1 / (2 * (m : ℝ)) < 1 / (m : ℝ) := by
      rw [one_div_lt_one_div (by positivity) hm_pos]; linarith
    exact hδm.trans_lt this
  have hc₀_ge_δ : ∀ i j, δ_trunc ≤ p_raw i j (c₀ i j) := fun i j ↦
    hδ_lt_m.le.trans (hc₀_ge i j)
  let p' : Fin k₁ → Fin k₁ → Fin m → ℝ := fun i j c ↦
    if c = c₀ i j then
      p_raw i j c + ∑ d ∈ Finset.univ.filter (fun d ↦ p_raw i j d < δ_trunc), p_raw i j d
    else if p_raw i j c < δ_trunc then 0 else p_raw i j c
  refine ⟨c₀, p', hc₀_symm, ?_, ?_, ?_, hc₀_ge_δ, ?_, ?_⟩
  · intro i j c; dsimp only [p']; rw [hc₀_symm i j, hsymm i j c]
    have hs : (∑ d ∈ Finset.univ.filter (fun d ↦ p_raw j i d < δ_trunc), p_raw j i d) =
        ∑ d ∈ Finset.univ.filter (fun d ↦ p_raw i j d < δ_trunc), p_raw i j d :=
      Finset.sum_congr (by ext d; simp [hsymm i j d]) fun d _ ↦ hsymm i j d
    rw [hs]
  · intro i j c; dsimp only [p']; split_ifs
    · exact add_nonneg (hnn i j c) (Finset.sum_nonneg fun _ _ ↦ hnn i j _)
    · exact le_rfl
    · exact hnn i j c
  · intro i j
    have hc₀_not_small : ¬ p_raw i j (c₀ i j) < δ_trunc := not_lt.mpr (hc₀_ge_δ i j)
    let small : Finset (Fin m) := Finset.univ.filter fun d ↦ p_raw i j d < δ_trunc
    have hterm : ∀ c : Fin m, p' i j c = p_raw i j c +
        (if c = c₀ i j then ∑ d ∈ small, p_raw i j d else 0) -
        (if p_raw i j c < δ_trunc then p_raw i j c else 0) := fun c ↦ by
      dsimp only [p']
      by_cases hc : c = c₀ i j
      · subst hc; simp [hc₀_not_small, small]
      · by_cases hs : p_raw i j c < δ_trunc <;> simp [hc, hs]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h, ← Finset.sum_filter, hsum i j]
    change 1 + ∑ d ∈ small, p_raw i j d - ∑ c ∈ small, p_raw i j c = 1; ring
  · intro i j c hne
    dsimp only [p'] at hne
    split_ifs at hne with hc hs
    · subst hc; exact hc₀_ge_δ i j
    · exact (hne rfl).elim
    · exact not_lt.mp hs
  · intro i j U
    have hsmall_sum : ∑ d ∈ Finset.univ.filter (fun d ↦ p_raw i j d < δ_trunc), p_raw i j d ≤
        (m : ℝ) * δ_trunc := by
      calc ∑ d ∈ Finset.univ.filter (fun d ↦ p_raw i j d < δ_trunc), p_raw i j d
          ≤ ∑ _d ∈ Finset.univ.filter (fun d ↦ p_raw i j d < δ_trunc), δ_trunc :=
            Finset.sum_le_sum fun d hd ↦ (Finset.mem_filter.mp hd).2.le
        _ ≤ ∑ _d : Fin m, δ_trunc :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hδ0.le
        _ = (m : ℝ) * δ_trunc := by simp [Finset.sum_const, nsmul_eq_mul]
    have hle_diff : ∑ c ∈ U, (p_raw i j c - p' i j c) ≤ (m : ℝ) * δ_trunc := by
      have hpt : ∀ c : Fin m, p_raw i j c - p' i j c ≤
          if p_raw i j c < δ_trunc then p_raw i j c else 0 := fun c ↦ by
        dsimp only [p']
        by_cases hc : c = c₀ i j
        · subst hc
          have hnn_sum : 0 ≤ ∑ d ∈ Finset.univ.filter (fun d ↦ p_raw i j d < δ_trunc),
              p_raw i j d := Finset.sum_nonneg fun _ _ ↦ hnn i j _
          have hns : ¬ p_raw i j (c₀ i j) < δ_trunc := not_lt.mpr (hc₀_ge_δ i j)
          simp only [↓reduceIte, hns]; linarith
        · by_cases hs : p_raw i j c < δ_trunc <;> simp [hc, hs]
      calc ∑ c ∈ U, (p_raw i j c - p' i j c)
          ≤ ∑ c ∈ U, (if p_raw i j c < δ_trunc then p_raw i j c else 0) :=
            Finset.sum_le_sum fun c _ ↦ hpt c
        _ ≤ ∑ c : Fin m, (if p_raw i j c < δ_trunc then p_raw i j c else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun c _ _ ↦ by
              split_ifs <;> [exact hnn i j c; exact le_rfl]
        _ = ∑ d ∈ Finset.univ.filter (fun d ↦ p_raw i j d < δ_trunc), p_raw i j d := by
            rw [Finset.sum_filter]
        _ ≤ (m : ℝ) * δ_trunc := hsmall_sum
    rw [Finset.sum_sub_distrib] at hle_diff
    linarith

/-- Symmetric family of post-processed discrepancy tiles setting `m - 1` on `badCoarse` blocks and
satisfying uniform cut-norm discrepancy `(m + 1) * ε_tile * R ^ 2` against `p'` elsewhere. -/
theorem exists_symm_truncated_tiles {m k₁ R : ℕ} (hm : 1 ≤ m) (hR1 : 1 ≤ R)
    (p' : Fin k₁ → Fin k₁ → Fin m → ℝ) (c₀ : Fin k₁ → Fin k₁ → Fin m)
    (hp'_symm : ∀ i j c, p' j i c = p' i j c)
    (hc₀_symm : ∀ i j, c₀ j i = c₀ i j)
    (hp'0 : ∀ i j c, 0 ≤ p' i j c)
    (hp'1 : ∀ i j, ∑ c : Fin m, p' i j c = 1)
    (hp'_c₀ : ∀ i j, 0 < p' i j (c₀ i j))
    (badCoarse : Fin k₁ → Fin k₁ → Prop)
    (hbad_symm : ∀ i j, badCoarse j i ↔ badCoarse i j)
    {ε_tile : ℝ} (hε : 0 < ε_tile)
    (hbound : (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε_tile ^ 2 * (R : ℝ) ^ 2 / 8) < 1) :
    ∃ tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m,
      (∀ i j a b, tile j i (b, a) = tile i j (a, b)) ∧
      (∀ i j a b, badCoarse i j → (tile i j (a, b) : ℕ) = m - 1) ∧
      (∀ i j a b, ¬ badCoarse i j → 0 < p' i j (tile i j (a, b))) ∧
      (∀ i j, ¬ badCoarse i j → ∀ (A B : Finset (Fin R)) (c : Fin m),
        |(#((A ×ˢ B).filter fun ab ↦ tile i j ab = c) : ℝ) - p' i j c * #A * #B| ≤
          ((m : ℝ) + 1) * ε_tile * (R : ℝ) ^ 2) := by
  classical
  have hbound_asym : (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε_tile ^ 2 * (R : ℝ) ^ 2 / 2) < 1 := by
    have hexp : Real.exp (-ε_tile ^ 2 * (R : ℝ) ^ 2 / 2) ≤
        Real.exp (-ε_tile ^ 2 * (R : ℝ) ^ 2 / 8) := by
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ ε_tile ^ 2 * (R : ℝ) ^ 2 := by positivity
      linarith
    have hmul : (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε_tile ^ 2 * (R : ℝ) ^ 2 / 2) ≤
        (2 : ℝ) * m * (4 : ℝ) ^ R * Real.exp (-ε_tile ^ 2 * (R : ℝ) ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    exact hmul.trans_lt hbound
  have hex_tile0 : ∀ (i j : Fin k₁), i ≤ j →
      ∃ t₀ : Fin R × Fin R → Fin m, (i = j → ∀ a b, t₀ (a, b) = t₀ (b, a)) ∧
      ∀ (A B : Finset (Fin R)) (c : Fin m),
        |(#((A ×ˢ B).filter fun ab ↦ t₀ ab = c) : ℝ) - p' i j c * #A * #B| ≤
          ε_tile * (R : ℝ) ^ 2 := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · obtain ⟨t₀, hsym, hdisc⟩ := exists_symm_rectTile_discrepancy_le hR1 (p' i i) (hp'0 i i)
        (hp'1 i i) hε hbound
      exact ⟨t₀, fun _ ↦ hsym, hdisc⟩
    · obtain ⟨t₀, hdisc⟩ := exists_rectTile_discrepancy_le hR1 (p' i j) (hp'0 i j) (hp'1 i j)
        hε hbound_asym
      exact ⟨t₀, fun h ↦ absurd h hlt.ne, hdisc⟩
  let halfTile : ∀ i j : Fin k₁, i ≤ j → Fin R × Fin R → Fin m := fun i j h ↦
    (hex_tile0 i j h).choose
  let tile0 : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m := fun i j ab ↦
    if h : i ≤ j then halfTile i j h ab else halfTile j i (le_of_not_ge h) ab.swap
  have htile0_symm : ∀ i j a b, tile0 j i (b, a) = tile0 i j (a, b) := fun i j a b ↦ by
    dsimp only [tile0]
    rcases lt_trichotomy i j with h | rfl | h
    · have h1 : i ≤ j := h.le
      have h2 : ¬ j ≤ i := not_le.mpr h
      simp [h1, h2]
    · simp only [le_refl, ↓reduceDIte]
      exact (hex_tile0 i i le_rfl).choose_spec.1 rfl b a
    · have h1 : ¬ i ≤ j := not_le.mpr h
      have h2 : j ≤ i := h.le
      simp [h1, h2]
  have htile0_disc : ∀ i j (A B : Finset (Fin R)) (c : Fin m),
      |(#((A ×ˢ B).filter fun ab ↦ tile0 i j ab = c) : ℝ) - p' i j c * #A * #B| ≤
        ε_tile * (R : ℝ) ^ 2 := fun i j A B c ↦ by
    dsimp only [tile0]
    split_ifs with hij
    · exact (hex_tile0 i j hij).choose_spec.2 A B c
    · have hswap_card : #((A ×ˢ B).filter fun ab ↦ halfTile j i (le_of_not_ge hij) ab.swap = c) =
          #((B ×ˢ A).filter fun ba ↦ halfTile j i (le_of_not_ge hij) ba = c) :=
        Finset.card_bij (fun ab _ ↦ ab.swap)
          (fun ab hab ↦ by
            obtain ⟨hab1, hab2⟩ := Finset.mem_filter.mp hab
            obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab1
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hab2⟩)
          (fun _ _ _ _ h ↦ Prod.swap_injective h)
          (fun ba hba ↦ by
            obtain ⟨hba1, hba2⟩ := Finset.mem_filter.mp hba
            obtain ⟨hb, ha⟩ := Finset.mem_product.mp hba1
            exact ⟨ba.swap, Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨ha, hb⟩, by simpa using hba2⟩, Prod.swap_swap ba⟩)
      rw [hswap_card, ← hp'_symm i j c, mul_assoc, mul_comm (#A : ℝ) (#B : ℝ), ← mul_assoc]
      exact (hex_tile0 j i (le_of_not_ge hij)).choose_spec.2 B A c
  let maxCol : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m := fun i j ab ↦
    if badCoarse i j then maxCol
    else if p' i j (tile0 i j ab) = 0 then c₀ i j else tile0 i j ab
  refine ⟨tile, ?_, ?_, ?_, ?_⟩
  · intro i j a b
    dsimp only [tile]
    simp only [hbad_symm i j, hp'_symm i j, hc₀_symm i j, htile0_symm i j a b]
  · intro i j a b hbad
    simp [tile, hbad, maxCol]
  · intro i j a b hnbad
    dsimp only [tile]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnbad]
    split_ifs with h0
    · exact hp'_c₀ i j
    · exact lt_of_le_of_ne (hp'0 i j _) (Ne.symm h0)
  · intro i j hnbad A B c
    have htile_eq : ∀ ab, tile i j ab =
        if p' i j (tile0 i j ab) = 0 then c₀ i j else tile0 i j ab := fun ab ↦ by
      dsimp only [tile]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnbad
    by_cases hp0 : p' i j c = 0
    · have hemp : ((A ×ˢ B).filter fun ab ↦ tile i j ab = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ab _ htc
        rw [htile_eq ab] at htc
        split_ifs at htc with h0
        · exact (hp'_c₀ i j).ne' (htc ▸ hp0)
        · exact h0 (htc ▸ hp0)
      rw [hemp, Finset.card_empty, Nat.cast_zero, hp0, zero_mul, zero_mul, sub_zero, abs_zero]
      positivity
    · have hc0_pos : 0 < p' i j (c₀ i j) := hp'_c₀ i j
      by_cases hcc₀ : c = c₀ i j
      · subst hcc₀
        let Z : Finset (Fin R × Fin R) := (A ×ˢ B).filter fun ab ↦ p' i j (tile0 i j ab) = 0
        have hZ_sub : Z ⊆ (Finset.univ.filter fun d : Fin m ↦ p' i j d = 0).biUnion
            fun d ↦ (A ×ˢ B).filter fun ab ↦ tile0 i j ab = d := fun ab hab ↦ by
          obtain ⟨hab1, hab2⟩ := Finset.mem_filter.mp hab
          exact Finset.mem_biUnion.mpr ⟨tile0 i j ab,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab2⟩,
            Finset.mem_filter.mpr ⟨hab1, rfl⟩⟩
        have hZ_card : (#Z : ℝ) ≤ (m : ℝ) * (ε_tile * (R : ℝ) ^ 2) := by
          have hd_le : ∀ d : Fin m, p' i j d = 0 →
              (#((A ×ˢ B).filter fun ab ↦ tile0 i j ab = d) : ℝ) ≤ ε_tile * (R : ℝ) ^ 2 :=
            fun d hd ↦ by
              have := htile0_disc i j A B d
              rw [hd, zero_mul, zero_mul, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at this
              exact this
          have h1 : (#Z : ℝ) ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin m ↦ p' i j d = 0),
              (#((A ×ˢ B).filter fun ab ↦ tile0 i j ab = d) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hZ_sub).trans Finset.card_biUnion_le
          refine h1.trans <| (Finset.sum_le_sum fun d hd ↦
            hd_le d (Finset.mem_filter.mp hd).2).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hle_m : ((Finset.univ.filter fun d : Fin m ↦ p' i j d = 0).card : ℝ) ≤ m := by
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
          exact mul_le_mul_of_nonneg_right hle_m (by positivity)
        have hfilt_eq : (A ×ˢ B).filter (fun ab ↦ tile i j ab = c₀ i j) =
            ((A ×ˢ B).filter (fun ab ↦ tile0 i j ab = c₀ i j)) ∪ Z := by
          ext ab
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          rw [htile_eq ab]
          by_cases h0 : p' i j (tile0 i j ab) = 0
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn]
            exact ⟨fun h ↦ .inr ⟨h.1, h0⟩,
              fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, rfl⟩) (fun h1 ↦ ⟨h1.1, rfl⟩)⟩
          · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h0]
            exact ⟨fun h ↦ .inl h, fun h ↦ h.elim id (fun h1 ↦ absurd h1.2 h0)⟩
        have hdisjZ : Disjoint ((A ×ˢ B).filter (fun ab ↦ tile0 i j ab = c₀ i j)) Z :=
          Finset.disjoint_left.mpr fun ab h1 h2 ↦
            hc0_pos.ne' ((Finset.mem_filter.mp h1).2 ▸ (Finset.mem_filter.mp h2).2)
        rw [hfilt_eq, Finset.card_union_of_disjoint hdisjZ, Nat.cast_add]
        have hdisc0 := htile0_disc i j A B (c₀ i j)
        rw [abs_le] at hdisc0 ⊢
        have hZ_nn : (0 : ℝ) ≤ #Z := Nat.cast_nonneg _
        constructor <;> linarith [hZ_nn, hZ_card]
      · have hfilt_eq : (A ×ˢ B).filter (fun ab ↦ tile i j ab = c) =
            (A ×ˢ B).filter (fun ab ↦ tile0 i j ab = c) := by
          ext ab
          rw [Finset.mem_filter, Finset.mem_filter, htile_eq ab]
          by_cases h0 : p' i j (tile0 i j ab) = 0
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn]
            exact ⟨fun h ↦ absurd h.2 (Ne.symm hcc₀), fun h ↦ absurd (h.2 ▸ h0) hp0⟩
          · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h0]
        rw [hfilt_eq]
        refine (htile0_disc i j A B c).trans ?_
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        nlinarith [show (0 : ℝ) ≤ ε_tile * (R : ℝ) ^ 2 by positivity]

/-! ### Block Pixel Decomposition on `I` and `graphonCriticalMeasure` Comparison -/

/-- Coarse block index `cellFin k₁ u` on `unitInterval`. -/
noncomputable def blockCls (k₁ : ℕ) [NeZero k₁] (u : I) : Fin k₁ := cellFin k₁ u

/-- Fine pixel index `(cellFin (k₁ * R) u).val % R` inside each coarse block. -/
noncomputable def blockPix (k₁ R : ℕ) [NeZero k₁] [NeZero R] (u : I) : Fin R :=
  ⟨(cellFin (k₁ * R) u).val % R, Nat.mod_lt _ (NeZero.pos R)⟩

@[fun_prop]
theorem measurable_blockCls (k₁ : ℕ) [NeZero k₁] : Measurable (blockCls k₁) :=
  measurable_cellFin

@[fun_prop]
theorem measurable_blockPix (k₁ R : ℕ) [NeZero k₁] [NeZero R] : Measurable (blockPix k₁ R) :=
  (measurable_of_countable fun r : Fin (k₁ * R) ↦
    (⟨r.val % R, Nat.mod_lt _ (NeZero.pos R)⟩ : Fin R)).comp measurable_cellFin

/-- Product-to-linear equivalence `Fin k₁ × Fin R ≃ Fin (k₁ * R)`. -/
def prodFinEquiv (k₁ R : ℕ) [NeZero R] : Fin k₁ × Fin R ≃ Fin (k₁ * R) where
  toFun ia := ⟨ia.1.val * R + ia.2.val, by
    have hi : ia.1.val + 1 ≤ k₁ := ia.1.isLt
    have ha : ia.2.val < R := ia.2.isLt
    calc ia.1.val * R + ia.2.val < ia.1.val * R + R := by omega
      _ = (ia.1.val + 1) * R := by ring
      _ ≤ k₁ * R := Nat.mul_le_mul_right R hi⟩
  invFun t := (⟨t.val / R, Nat.div_lt_of_lt_mul (by linarith [t.isLt])⟩,
    ⟨t.val % R, Nat.mod_lt _ (NeZero.pos R)⟩)
  left_inv := fun ⟨i, a⟩ ↦ by
    ext
    · dsimp only
      rw [Nat.mul_comm i.val R, Nat.mul_add_div (NeZero.pos R), Nat.div_eq_of_lt a.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_comm i.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  right_inv t := by
    ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]

theorem blockCls_and_pix_iff (k₁ R : ℕ) [NeZero k₁] [NeZero R] (u : I) (i : Fin k₁) (a : Fin R) :
    blockCls k₁ u = i ∧ blockPix k₁ R u = a ↔
      cellFin (k₁ * R) u = prodFinEquiv k₁ R (i, a) := by
  have hdiv : (cellFin (k₁ * R) u).val / R = (blockCls k₁ u).val := by
    rw [blockCls, coe_cellFin, coe_cellFin]
    exact cellIdx_mul_div (NeZero.pos R) u
  constructor
  · rintro ⟨rfl, rfl⟩
    apply Fin.ext
    change (cellFin (k₁ * R) u).val = (blockCls k₁ u).val * R + (cellFin (k₁ * R) u).val % R
    have hmul := Nat.div_add_mod (cellFin (k₁ * R) u).val R
    rw [hdiv] at hmul
    linarith
  · intro heq
    have hv := congrArg Fin.val heq
    change (cellFin (k₁ * R) u).val = i.val * R + a.val at hv
    constructor
    · apply Fin.ext
      rw [← hdiv, hv, Nat.mul_comm i.val R, Nat.mul_add_div (NeZero.pos R),
        Nat.div_eq_of_lt a.isLt, add_zero]
    · apply Fin.ext
      change (cellFin (k₁ * R) u).val % R = a.val
      rw [hv, Nat.mul_comm i.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]

theorem volume_real_blockCls_singleton (k₁ : ℕ) [NeZero k₁] (i : Fin k₁) :
    volume.real {u : I | blockCls k₁ u = i} = 1 / (k₁ : ℝ) := by
  have hpre : {u : I | blockCls k₁ u = i} =
      cellFin k₁ ⁻¹' (({i} : Finset (Fin k₁)) : Set (Fin k₁)) := by
    ext u; rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_singleton, Set.mem_ofPred_eq]; rfl
  rw [hpre, volume_real_preimage_cellFin]
  simp

theorem volume_real_blockCls_pix_singleton (k₁ R : ℕ) [NeZero k₁] [NeZero R]
    (i : Fin k₁) (a : Fin R) :
    volume.real {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = a} =
      1 / ((k₁ : ℝ) * (R : ℝ)) := by
  have hpre : {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = a} =
      cellFin (k₁ * R) ⁻¹' (({prodFinEquiv k₁ R (i, a)} : Finset (Fin (k₁ * R))) :
        Set (Fin (k₁ * R))) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_singleton,
      blockCls_and_pix_iff]
  rw [hpre, volume_real_preimage_cellFin]
  simp

/-- Symmetric block-tile graphon built from `tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m`. -/
noncomputable def blockTileGraphon (k₁ R : ℕ) [NeZero k₁] [NeZero R] {m : ℕ}
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m) (u v : I) : ℝ :=
  ((tile (blockCls k₁ u) (blockCls k₁ v) (blockPix k₁ R u, blockPix k₁ R v) : ℕ) : ℝ)

private theorem measurable_blockTileGraphon {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m) :
    Measurable (Function.uncurry (blockTileGraphon k₁ R tile)) := by
  have hpair : Measurable (fun p : I × I ↦
      ((blockCls k₁ p.1, blockCls k₁ p.2), (blockPix k₁ R p.1, blockPix k₁ R p.2))) :=
    ((measurable_blockCls k₁).comp measurable_fst |>.prodMk
      ((measurable_blockCls k₁).comp measurable_snd)).prodMk
    ((measurable_blockPix k₁ R).comp measurable_fst |>.prodMk
      ((measurable_blockPix k₁ R).comp measurable_snd))
  exact (measurable_of_countable fun x : (Fin k₁ × Fin k₁) × (Fin R × Fin R) ↦
    ((tile x.1.1 x.1.2 x.2 : ℕ) : ℝ)).comp hpair

theorem isGraphonLabeling_blockTileGraphon {m k₁ R : ℕ} [NeZero k₁] [NeZero R] (ℓ : ℕ∞)
    (hm_eq : (m : ℕ∞) = ℓ) (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m)
    (htile_symm : ∀ i j a b, tile j i (b, a) = tile i j (a, b)) :
    IsGraphonLabeling ℓ (blockTileGraphon k₁ R tile) := by
  rw [isGraphonLabeling_iff]
  refine ⟨fun u v ↦ ?_, measurable_blockTileGraphon tile, fun u v ↦ ?_⟩
  · dsimp only [blockTileGraphon]; rw [htile_symm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hm_eq ▸ h) (ENat.natCast_ne_top m)]
    refine ⟨(tile (blockCls k₁ u) (blockCls k₁ v) (blockPix k₁ R u, blockPix k₁ R v) : ℕ), ?_, rfl⟩
    rw [← hm_eq, ENat.natCast_lt_natCast]
    exact Fin.isLt _

/-- Transition mass `T i j t`: measure of `u : I` mapped from coarse block `i` into coarse block `j`
along pixel label `t`. -/
noncomputable def transMeasTile {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m) (M_inv : I → I)
    (i j : Fin k₁) (t : Fin m) : ℝ :=
  volume.real {u : I | blockCls k₁ u = i ∧ blockCls k₁ (M_inv u) = j ∧
    tile i j (blockPix k₁ R u, blockPix k₁ R (M_inv u)) = t}

theorem transMeasTile_nonneg {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m) (M_inv : I → I)
    (i j : Fin k₁) (t : Fin m) : 0 ≤ transMeasTile tile M_inv i j t := measureReal_nonneg

theorem exists_of_transMeasTile_pos {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    {tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m} {M_inv : I → I}
    {i j : Fin k₁} {t : Fin m} (h : 0 < transMeasTile tile M_inv i j t) :
    ∃ a b : Fin R, tile i j (a, b) = t := by
  by_contra hnot
  have hemp : {u : I | blockCls k₁ u = i ∧ blockCls k₁ (M_inv u) = j ∧
      tile i j (blockPix k₁ R u, blockPix k₁ R (M_inv u)) = t} = ∅ := by
    ext u; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
    rintro ⟨_, _, ht⟩; exact hnot ⟨_, _, ht⟩
  rw [transMeasTile, hemp, measureReal_empty] at h
  exact lt_irrefl 0 h

theorem transMeasTile_symm {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m)
    (htile_symm : ∀ i j a b, tile j i (b, a) = tile i j (a, b))
    {M_inv : I → I} (hM : IsMPInvolution M_inv) (i j : Fin k₁) (t : Fin m) :
    transMeasTile tile M_inv i j t = transMeasTile tile M_inv j i t := by
  have hM1 := (isMPInvolution_iff M_inv).mp hM
  have hmp : MeasurePreserving M_inv volume volume :=
    ((isMPBij_iff M_inv).mp ((isFixedFreeMPBij_iff M_inv).mp hM1.1).1).2
  have hinv : ∀ u : I, M_inv (M_inv u) = u := hM1.2
  let S : Set I := {u : I | blockCls k₁ u = j ∧ blockCls k₁ (M_inv u) = i ∧
    tile j i (blockPix k₁ R u, blockPix k₁ R (M_inv u)) = t}
  have hSmeas : MeasurableSet S := by
    let f : I → (Fin k₁ × Fin k₁) × Fin m := fun u ↦
      ((blockCls k₁ u, blockCls k₁ (M_inv u)),
        tile j i (blockPix k₁ R u, blockPix k₁ R (M_inv u)))
    have hf : Measurable f :=
      ((measurable_blockCls k₁).prodMk ((measurable_blockCls k₁).comp hmp.measurable)).prodMk
        ((measurable_of_countable (tile j i)).comp
          ((measurable_blockPix k₁ R).prodMk ((measurable_blockPix k₁ R).comp hmp.measurable)))
    rw [show S = f ⁻¹' {((j, i), t)} from by ext u; simp [S, f, Prod.ext_iff, and_assoc]]
    exact hf (measurableSet_singleton ((j, i), t))
  have hpre : M_inv ⁻¹' S = {u : I | blockCls k₁ u = i ∧ blockCls k₁ (M_inv u) = j ∧
      tile i j (blockPix k₁ R u, blockPix k₁ R (M_inv u)) = t} := by
    ext u
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hinv u, htile_symm j i]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩
  change _ = volume.real S
  rw [transMeasTile, ← hpre, hmp.measureReal_preimage hSmeas.nullMeasurableSet]

theorem sum_transMeasTile_eq {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m)
    {M_inv : I → I} (hM_meas : Measurable M_inv) (i : Fin k₁) :
    ∑ j : Fin k₁, ∑ t : Fin m, transMeasTile tile M_inv i j t = 1 / (k₁ : ℝ) := by
  let E : Fin k₁ × Fin m → Set I := fun jt ↦
    {u : I | blockCls k₁ u = i ∧ blockCls k₁ (M_inv u) = jt.1 ∧
      tile i jt.1 (blockPix k₁ R u, blockPix k₁ R (M_inv u)) = jt.2}
  have hE_meas : ∀ jt : Fin k₁ × Fin m, MeasurableSet (E jt) := fun ⟨j, t⟩ ↦ by
    let f : I → (Fin k₁ × Fin k₁) × Fin m := fun u ↦
      ((blockCls k₁ u, blockCls k₁ (M_inv u)),
        tile i j (blockPix k₁ R u, blockPix k₁ R (M_inv u)))
    have hf : Measurable f :=
      ((measurable_blockCls k₁).prodMk ((measurable_blockCls k₁).comp hM_meas)).prodMk
        ((measurable_of_countable (tile i j)).comp
          ((measurable_blockPix k₁ R).prodMk ((measurable_blockPix k₁ R).comp hM_meas)))
    rw [show E (j, t) = f ⁻¹' {((i, j), t)} from by
      ext u; simp [E, f, Prod.ext_iff, and_assoc]]
    exact hf (measurableSet_singleton ((i, j), t))
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ hne ↦
    Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      have hj : j₁ = j₂ := hu₁.2.1.symm.trans hu₂.2.1
      subst hj
      exact hne (Prod.ext rfl (hu₁.2.2.symm.trans hu₂.2.2))
  have hU : (⋃ jt : Fin k₁ × Fin m, E jt) = {u : I | blockCls k₁ u = i} := by
    ext u; simp only [Set.mem_iUnion, Prod.exists, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.1, fun h ↦ ⟨_, _, h, rfl, rfl⟩⟩
  rw [← Fintype.sum_prod_type (f := fun jt : Fin k₁ × Fin m ↦ transMeasTile tile M_inv i jt.1 jt.2)]
  change ∑ jt : Fin k₁ × Fin m, volume.real (E jt) = _
  simp_rw [measureReal_def]
  have hUmeas : volume (⋃ jt : Fin k₁ × Fin m, E jt) =
      ∑ jt : Fin k₁ × Fin m, volume (E jt) :=
    (measure_iUnion hE_disj hE_meas).trans (tsum_fintype _)
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ← hUmeas, hU, ← measureReal_def,
    volume_real_blockCls_singleton]

/-- Measure of points `u` in coarse block `i`, pixel `a` with `W u (M_inv u) ≤ c`. -/
noncomputable def pixelLeMass {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m) (M_inv : I → I)
    (i : Fin k₁) (c : Fin m) (a : Fin R) : ℝ :=
  volume.real {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = a ∧
    tile i (blockCls k₁ (M_inv u)) (a, blockPix k₁ R (M_inv u)) ≤ c}

theorem pixelLeMass_mem_Icc {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m) (M_inv : I → I)
    (i : Fin k₁) (c : Fin m) (a : Fin R) :
    ((k₁ : ℝ) * (R : ℝ)) * pixelLeMass tile M_inv i c a ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ((k₁ : ℝ) * (R : ℝ)) * pixelLeMass tile M_inv i c a :=
    mul_nonneg (by positivity) measureReal_nonneg
  have hsub : {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = a ∧
      tile i (blockCls k₁ (M_inv u)) (a, blockPix k₁ R (M_inv u)) ≤ c} ⊆
      {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = a} := fun _ h ↦ ⟨h.1, h.2.1⟩
  have hle := (measureReal_mono hsub (measure_ne_top volume _)).trans_eq
    (volume_real_blockCls_pix_singleton k₁ R i a)
  have hkpos : (0 : ℝ) < (k₁ : ℝ) * (R : ℝ) := by
    have := Nat.cast_pos (α := ℝ).mpr (NeZero.pos k₁)
    have := Nat.cast_pos (α := ℝ).mpr (NeZero.pos R)
    positivity
  have h1 : ((k₁ : ℝ) * (R : ℝ)) * pixelLeMass tile M_inv i c a ≤
      ((k₁ : ℝ) * (R : ℝ)) * (1 / ((k₁ : ℝ) * (R : ℝ))) :=
    mul_le_mul_of_nonneg_left hle hkpos.le
  rw [mul_one_div_cancel hkpos.ne'] at h1
  exact ⟨h0, h1⟩

theorem sum_pixelLeMass_eq_sum_transMeasTile {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m) {M_inv : I → I} (hM_meas : Measurable M_inv)
    (i : Fin k₁) (c : Fin m) :
    ∑ a : Fin R, pixelLeMass tile M_inv i c a =
      ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t ≤ c),
        ∑ j : Fin k₁, transMeasTile tile M_inv i j t := by
  classical
  let E : Fin R → (Fin k₁ × Fin m) → Set I := fun a jt ↦
    {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = a ∧ blockCls k₁ (M_inv u) = jt.1 ∧
      tile i jt.1 (a, blockPix k₁ R (M_inv u)) = jt.2}
  have hE_meas : ∀ a jt, MeasurableSet (E a jt) := fun a ⟨j, t⟩ ↦ by
    let f : I → (Fin k₁ × Fin R) × (Fin k₁ × Fin m) := fun u ↦
      ((blockCls k₁ u, blockPix k₁ R u),
        (blockCls k₁ (M_inv u), tile i j (a, blockPix k₁ R (M_inv u))))
    have hf : Measurable f :=
      ((measurable_blockCls k₁).prodMk (measurable_blockPix k₁ R)).prodMk
        (((measurable_blockCls k₁).comp hM_meas).prodMk
          ((measurable_of_countable fun b : Fin R ↦ tile i j (a, b)).comp
            ((measurable_blockPix k₁ R).comp hM_meas)))
    rw [show E a (j, t) = f ⁻¹' {((i, a), (j, t))} from by
      ext u; simp [E, f, Prod.ext_iff, and_assoc]]
    exact hf (measurableSet_singleton ((i, a), (j, t)))
  have hE_disj_jt : ∀ a, Pairwise (Function.onFun Disjoint (E a)) := fun a ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ hne ↦
    Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      have hj : j₁ = j₂ := hu₁.2.2.1.symm.trans hu₂.2.2.1
      subst hj; exact hne (Prod.ext rfl (hu₁.2.2.2.symm.trans hu₂.2.2.2))
  have hE_disj_a : ∀ jt, Pairwise (Function.onFun Disjoint (fun a ↦ E a jt)) := fun jt a₁ a₂ hne ↦
    Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (hu₁.2.1.symm.trans hu₂.2.1)
  have hL : ∀ a : Fin R, pixelLeMass tile M_inv i c a =
      ∑ jt ∈ Finset.univ.filter (fun jt : Fin k₁ × Fin m ↦ jt.2 ≤ c), volume.real (E a jt) :=
    fun a ↦ by
      let Sfin := Finset.univ.filter (fun jt : Fin k₁ × Fin m ↦ jt.2 ≤ c)
      have hU : (⋃ jt ∈ Sfin, E a jt) =
          {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = a ∧
            tile i (blockCls k₁ (M_inv u)) (a, blockPix k₁ R (M_inv u)) ≤ c} := by
        ext u; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          exists_prop, Prod.exists, Set.mem_ofPred_eq, E, Sfin]
        exact ⟨fun ⟨j, t, ht, hi, ha, hj, hteq⟩ ↦ ⟨hi, ha, by simpa [hj, hteq] using ht⟩,
          fun ⟨hi, ha, hle⟩ ↦ ⟨_, _, hle, hi, ha, rfl, rfl⟩⟩
      rw [pixelLeMass, ← hU, measureReal_def,
        measure_biUnion_finset (fun _ _ _ _ h ↦ hE_disj_jt a h) (fun jt _ ↦ hE_meas a jt),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      rfl
  have hR : ∀ j : Fin k₁, ∀ t : Fin m,
      transMeasTile tile M_inv i j t = ∑ a : Fin R, volume.real (E a (j, t)) := fun j t ↦ by
    have hU : (⋃ a : Fin R, E a (j, t)) =
        {u : I | blockCls k₁ u = i ∧ blockCls k₁ (M_inv u) = j ∧
          tile i j (blockPix k₁ R u, blockPix k₁ R (M_inv u)) = t} := by
      ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
      exact ⟨fun ⟨a, hi, ha, hj, hteq⟩ ↦ ⟨hi, hj, by rwa [ha]⟩,
        fun ⟨hi, hj, hteq⟩ ↦ ⟨_, hi, rfl, hj, hteq⟩⟩
    rw [transMeasTile, ← hU, measureReal_def,
      measure_iUnion (hE_disj_a (j, t)) (fun a ↦ hE_meas a _),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  rw [show Finset.univ.filter (fun jt : Fin k₁ × Fin m ↦ jt.2 ≤ c) =
      Finset.univ ×ˢ (Finset.univ.filter fun t : Fin m ↦ t ≤ c) from by
    ext ⟨j, t⟩; simp, Finset.sum_product_right]

/-- Discrepancy bound between ideal block-transition critical measure and actual `blockTileGraphon`
critical measure across all good coarse blocks `(i, j)` with `¬ badCoarse i j`. -/
theorem sum_probCrit_sub_graphonCrit_le {m k₁ R : ℕ} [NeZero k₁] [NeZero R]
    (tile : Fin k₁ → Fin k₁ → Fin R × Fin R → Fin m)
    (p' : Fin k₁ → Fin k₁ → Fin m → ℝ) (hp'1 : ∀ i j, ∑ c : Fin m, p' i j c = 1)
    (badCoarse : Fin k₁ → Fin k₁ → Prop) [DecidableRel badCoarse]
    {ε_tile' : ℝ} (hε' : 0 ≤ ε_tile')
    (htile_disc : ∀ i j, ¬ badCoarse i j → ∀ (A B : Finset (Fin R)) (c : Fin m),
      |(#((A ×ˢ B).filter fun ab ↦ tile i j ab = c) : ℝ) - p' i j c * #A * #B| ≤
        ε_tile' * (R : ℝ) ^ 2)
    {M_inv : I → I} (hM_meas : Measurable M_inv) :
    ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter (fun ij ↦ ¬ badCoarse ij.1 ij.2),
      (∑ t₁ : Fin m, ∑ t₂ : Fin m,
        (∑ j₁ : Fin k₁, transMeasTile tile M_inv ij.1 j₁ t₁) *
        (∑ j₂ : Fin k₁, transMeasTile tile M_inv ij.2 j₂ t₂) *
        ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c) ≤
      graphonCriticalMeasure (blockTileGraphon k₁ R tile) M_inv + (m : ℝ) * ε_tile' := by
  classical
  let W := blockTileGraphon k₁ R tile
  let goodCoarse := (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter (fun ij ↦ ¬ badCoarse ij.1 ij.2)
  have hblock_prob : ∀ i j : Fin k₁,
      (∑ t₁ : Fin m, ∑ t₂ : Fin m,
        (∑ j₁ : Fin k₁, transMeasTile tile M_inv i j₁ t₁) *
        (∑ j₂ : Fin k₁, transMeasTile tile M_inv j j₂ t₂) *
        ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' i j c) =
      1 / (k₁ : ℝ) ^ 2 - ∑ c : Fin m, p' i j c *
        (∑ a : Fin R, pixelLeMass tile M_inv i c a) *
        (∑ b : Fin R, pixelLeMass tile M_inv j c b) := fun i j ↦ by
    let α : Fin m → ℝ := fun t₁ ↦ ∑ j₁ : Fin k₁, transMeasTile tile M_inv i j₁ t₁
    let β : Fin m → ℝ := fun t₂ ↦ ∑ j₂ : Fin k₁, transMeasTile tile M_inv j j₂ t₂
    have hα : ∑ t₁ : Fin m, α t₁ = 1 / (k₁ : ℝ) := by
      dsimp only [α]; rw [Finset.sum_comm]; exact sum_transMeasTile_eq tile hM_meas i
    have hβ : ∑ t₂ : Fin m, β t₂ = 1 / (k₁ : ℝ) := by
      dsimp only [β]; rw [Finset.sum_comm]; exact sum_transMeasTile_eq tile hM_meas j
    have hswap_c : ∑ t₁ : Fin m, ∑ t₂ : Fin m, α t₁ * β t₂ *
        ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' i j c =
        ∑ c : Fin m, p' i j c * ∑ t₁ : Fin m, ∑ t₂ : Fin m,
          if c < max t₁ t₂ then α t₁ * β t₂ else 0 := by
      calc ∑ t₁ : Fin m, ∑ t₂ : Fin m, α t₁ * β t₂ *
            ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' i j c
          = ∑ t₁ : Fin m, ∑ t₂ : Fin m, ∑ c : Fin m,
              α t₁ * β t₂ * (if c < max t₁ t₂ then p' i j c else 0) := by
            simp_rw [Finset.sum_filter, Finset.mul_sum]
        _ = ∑ t₁ : Fin m, ∑ c : Fin m, ∑ t₂ : Fin m,
              α t₁ * β t₂ * (if c < max t₁ t₂ then p' i j c else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ c : Fin m, ∑ t₁ : Fin m, ∑ t₂ : Fin m,
              α t₁ * β t₂ * (if c < max t₁ t₂ then p' i j c else 0) := Finset.sum_comm
        _ = ∑ c : Fin m, ∑ t₁ : Fin m, ∑ t₂ : Fin m,
              p' i j c * (if c < max t₁ t₂ then α t₁ * β t₂ else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ = ∑ c : Fin m, p' i j c * ∑ t₁ : Fin m, ∑ t₂ : Fin m,
              if c < max t₁ t₂ then α t₁ * β t₂ else 0 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
            rw [Finset.mul_sum]
    have hcompl_c : ∀ c : Fin m, (∑ t₁ : Fin m, ∑ t₂ : Fin m,
        if c < max t₁ t₂ then α t₁ * β t₂ else 0) =
        1 / (k₁ : ℝ) ^ 2 - (∑ a : Fin R, pixelLeMass tile M_inv i c a) *
          (∑ b : Fin R, pixelLeMass tile M_inv j c b) := fun c ↦ by
      have htot : ∑ t₁ : Fin m, ∑ t₂ : Fin m, α t₁ * β t₂ = 1 / (k₁ : ℝ) ^ 2 := by
        simp_rw [← Finset.mul_sum, hβ, ← Finset.sum_mul, hα]; ring
      have hsub : ∑ t₁ : Fin m, ∑ t₂ : Fin m, (if ¬ c < max t₁ t₂ then α t₁ * β t₂ else 0) =
          (∑ a : Fin R, pixelLeMass tile M_inv i c a) *
            (∑ b : Fin R, pixelLeMass tile M_inv j c b) := by
        have hnot : ∀ t₁ t₂ : Fin m, (¬ c < max t₁ t₂) ↔ (t₁ ≤ c ∧ t₂ ≤ c) := fun t₁ t₂ ↦ by
          rw [not_lt, max_le_iff]
        have hpt : ∀ t₁ t₂ : Fin m, (if ¬ c < max t₁ t₂ then α t₁ * β t₂ else 0) =
            (if t₁ ≤ c then α t₁ else 0) * (if t₂ ≤ c then β t₂ else 0) := fun t₁ t₂ ↦ by
          rw [ite_congr (propext (hnot t₁ t₂)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
          by_cases h1 : t₁ ≤ c <;> by_cases h2 : t₂ ≤ c <;> simp [h1, h2]
        simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter,
          sum_pixelLeMass_eq_sum_transMeasTile tile hM_meas i c,
          sum_pixelLeMass_eq_sum_transMeasTile tile hM_meas j c]
        rfl
      have hsplit : ∑ t₁ : Fin m, ∑ t₂ : Fin m, α t₁ * β t₂ =
          (∑ t₁ : Fin m, ∑ t₂ : Fin m, if c < max t₁ t₂ then α t₁ * β t₂ else 0) +
          ∑ t₁ : Fin m, ∑ t₂ : Fin m, if ¬ c < max t₁ t₂ then α t₁ * β t₂ else 0 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
        split_ifs <;> ring
      linarith
    rw [hswap_c]
    simp_rw [hcompl_c, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp'1 i j, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hW_meas : Measurable (Function.uncurry W) := measurable_blockTileGraphon tile
  have hW_block : ∀ i j : Fin k₁,
      (volume.prod volume).real {p : I × I | blockCls k₁ p.1 = i ∧ blockCls k₁ p.2 = j ∧
        W p.1 p.2 < max (W p.1 (M_inv p.1)) (W p.2 (M_inv p.2))} =
      1 / (k₁ : ℝ) ^ 2 - ∑ c : Fin m, ∑ a : Fin R, ∑ b : Fin R,
        (if tile i j (a, b) = c then (1 : ℝ) else 0) *
          pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b := fun i j ↦ by
    let PixSet : Fin R × Fin R → Set (I × I) := fun ab ↦
      {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = ab.1} ×ˢ
      {v : I | blockCls k₁ v = j ∧ blockPix k₁ R v = ab.2}
    let CritSet := {p : I × I | blockCls k₁ p.1 = i ∧ blockCls k₁ p.2 = j ∧
      W p.1 p.2 < max (W p.1 (M_inv p.1)) (W p.2 (M_inv p.2))}
    let GoodPix : Fin R × Fin R → Set (I × I) := fun ab ↦
      {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = ab.1 ∧
        tile i (blockCls k₁ (M_inv u)) (ab.1, blockPix k₁ R (M_inv u)) ≤ tile i j ab} ×ˢ
      {v : I | blockCls k₁ v = j ∧ blockPix k₁ R v = ab.2 ∧
        tile j (blockCls k₁ (M_inv v)) (ab.2, blockPix k₁ R (M_inv v)) ≤ tile i j ab}
    have hPix_meas : ∀ ab, MeasurableSet (PixSet ab) := fun ⟨a, b⟩ ↦
      ((measurable_blockCls k₁ (measurableSet_singleton i)).inter
        (measurable_blockPix k₁ R (measurableSet_singleton a))).prod
      ((measurable_blockCls k₁ (measurableSet_singleton j)).inter
        (measurable_blockPix k₁ R (measurableSet_singleton b)))
    have hGood_meas : ∀ ab, MeasurableSet (GoodPix ab) := fun ⟨a, b⟩ ↦ by
      have hf₂ : Measurable (fun u : I ↦
          tile i (blockCls k₁ (M_inv u)) (a, blockPix k₁ R (M_inv u))) :=
        (measurable_of_countable fun p : Fin k₁ × Fin R ↦ tile i p.1 (a, p.2)).comp
          (((measurable_blockCls k₁).comp hM_meas).prodMk
            ((measurable_blockPix k₁ R).comp hM_meas))
      have hf₃ : Measurable (fun v : I ↦
          tile j (blockCls k₁ (M_inv v)) (b, blockPix k₁ R (M_inv v))) :=
        (measurable_of_countable fun p : Fin k₁ × Fin R ↦ tile j p.1 (b, p.2)).comp
          (((measurable_blockCls k₁).comp hM_meas).prodMk
            ((measurable_blockPix k₁ R).comp hM_meas))
      exact ((measurable_blockCls k₁ (measurableSet_singleton i)).inter
        ((measurable_blockPix k₁ R (measurableSet_singleton a)).inter
          (hf₂ (Set.finite_Iic (tile i j (a, b))).measurableSet))).prod
        ((measurable_blockCls k₁ (measurableSet_singleton j)).inter
          ((measurable_blockPix k₁ R (measurableSet_singleton b)).inter
            (hf₃ (Set.finite_Iic (tile i j (a, b))).measurableSet)))
    have hPix_disj : Pairwise (Function.onFun Disjoint PixSet) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne ↦
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hne (Prod.ext (hp₁.1.2.symm.trans hp₂.1.2) (hp₁.2.2.symm.trans hp₂.2.2))
    have hCrit_union : CritSet = ⋃ ab : Fin R × Fin R, (PixSet ab \ GoodPix ab) := by
      ext ⟨u, v⟩; simp only [CritSet, Set.mem_iUnion, Set.mem_sdiff, PixSet, GoodPix,
        Set.mem_prod, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hi, hj, hlt⟩
        refine ⟨(blockPix k₁ R u, blockPix k₁ R v), ⟨⟨hi, rfl⟩, ⟨hj, rfl⟩⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
        have hle1 : W u (M_inv u) ≤ W u v := by
          change ((tile (blockCls k₁ u) (blockCls k₁ (M_inv u))
            (blockPix k₁ R u, blockPix k₁ R (M_inv u)) : ℕ) : ℝ) ≤
            ((tile (blockCls k₁ u) (blockCls k₁ v) (blockPix k₁ R u, blockPix k₁ R v) : ℕ) : ℝ)
          rw [hi, hj]; exact_mod_cast hu.2.2
        have hle2 : W v (M_inv v) ≤ W u v := by
          change ((tile (blockCls k₁ v) (blockCls k₁ (M_inv v))
            (blockPix k₁ R v, blockPix k₁ R (M_inv v)) : ℕ) : ℝ) ≤
            ((tile (blockCls k₁ u) (blockCls k₁ v) (blockPix k₁ R u, blockPix k₁ R v) : ℕ) : ℝ)
          rw [hi, hj]; exact_mod_cast hv.2.2
        linarith [max_le hle1 hle2]
      · rintro ⟨⟨a, b⟩, ⟨⟨hi, ha⟩, ⟨hj, hb⟩⟩, hnot⟩
        refine ⟨hi, hj, ?_⟩
        by_contra hge; rw [not_lt, max_le_iff] at hge
        have hu1 :
            tile i (blockCls k₁ (M_inv u)) (a, blockPix k₁ R (M_inv u)) ≤ tile i j (a, b) := by
          have : ((tile i (blockCls k₁ (M_inv u)) (a, blockPix k₁ R (M_inv u)) : ℕ) : ℝ) ≤
              ((tile i j (a, b) : ℕ) : ℝ) := by
            simpa [W, blockTileGraphon, hi, hj, ha, hb] using hge.1
          exact_mod_cast this
        have hv1 :
            tile j (blockCls k₁ (M_inv v)) (b, blockPix k₁ R (M_inv v)) ≤ tile i j (a, b) := by
          have : ((tile j (blockCls k₁ (M_inv v)) (b, blockPix k₁ R (M_inv v)) : ℕ) : ℝ) ≤
              ((tile i j (a, b) : ℕ) : ℝ) := by
            simpa [W, blockTileGraphon, hi, hj, ha, hb] using hge.2
          exact_mod_cast this
        exact hnot ⟨⟨hi, ha, hu1⟩, ⟨hj, hb, hv1⟩⟩
    have hdiff_meas : ∀ ab, MeasurableSet (PixSet ab \ GoodPix ab) := fun ab ↦
      (hPix_meas ab).diff (hGood_meas ab)
    have hdiff_disj : Pairwise (Function.onFun Disjoint fun ab ↦ PixSet ab \ GoodPix ab) :=
      fun ab₁ ab₂ hne ↦ (hPix_disj hne).mono Set.sdiff_subset Set.sdiff_subset
    have hvol_diff : ∀ ab : Fin R × Fin R,
        (volume.prod volume).real (PixSet ab \ GoodPix ab) =
        1 / ((k₁ : ℝ) * (R : ℝ)) ^ 2 -
        pixelLeMass tile M_inv i (tile i j ab) ab.1 *
          pixelLeMass tile M_inv j (tile i j ab) ab.2 := fun ⟨a, b⟩ ↦ by
      have hsub : GoodPix (a, b) ⊆ PixSet (a, b) :=
        Set.prod_mono (fun _ h ↦ ⟨h.1, h.2.1⟩) (fun _ h ↦ ⟨h.1, h.2.1⟩)
      have hunion : (PixSet (a, b) \ GoodPix (a, b)) ∪ GoodPix (a, b) = PixSet (a, b) :=
        Set.sdiff_union_self.trans (Set.union_eq_left.mpr hsub)
      have hm_eq := measure_union (μ := volume.prod volume)
        (disjoint_sdiff_self_left : Disjoint (PixSet (a, b) \ GoodPix (a, b)) (GoodPix (a, b)))
        (hGood_meas (a, b))
      rw [hunion] at hm_eq
      have hreal_eq : (volume.prod volume).real (PixSet (a, b)) =
          (volume.prod volume).real (PixSet (a, b) \ GoodPix (a, b)) +
          (volume.prod volume).real (GoodPix (a, b)) := by
        simp only [measureReal_def, hm_eq]
        exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      have hP : (volume.prod volume).real (PixSet (a, b)) = 1 / ((k₁ : ℝ) * (R : ℝ)) ^ 2 := by
        dsimp only [PixSet]; rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
        change volume.real {u : I | blockCls k₁ u = i ∧ blockPix k₁ R u = a} *
          volume.real {v : I | blockCls k₁ v = j ∧ blockPix k₁ R v = b} = _
        rw [volume_real_blockCls_pix_singleton, volume_real_blockCls_pix_singleton]
        ring
      have hG : (volume.prod volume).real (GoodPix (a, b)) =
          pixelLeMass tile M_inv i (tile i j (a, b)) a *
          pixelLeMass tile M_inv j (tile i j (a, b)) b := by
        dsimp only [GoodPix]; rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
      change (volume.prod volume).real (PixSet (a, b) \ GoodPix (a, b)) =
        1 / ((k₁ : ℝ) * (R : ℝ)) ^ 2 -
        pixelLeMass tile M_inv i (tile i j (a, b)) a *
          pixelLeMass tile M_inv j (tile i j (a, b)) b
      linarith [hreal_eq, hP, hG]
    change (volume.prod volume).real CritSet = _
    rw [hCrit_union, measureReal_def, measure_iUnion hdiff_disj hdiff_meas, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    change ∑ ab : Fin R × Fin R, (volume.prod volume).real (PixSet ab \ GoodPix ab) = _
    simp_rw [hvol_diff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]
    have hRne : (R : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr (NeZero.pos R)).ne'
    have hk₁ne : (k₁ : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr (NeZero.pos k₁)).ne'
    have h1 : ((R * R : ℕ) : ℝ) * (1 / ((k₁ : ℝ) * (R : ℝ)) ^ 2) = 1 / (k₁ : ℝ) ^ 2 := by
      push_cast; field_simp
    have h2 : (∑ a : Fin R, ∑ b : Fin R, pixelLeMass tile M_inv i (tile i j (a, b)) a *
        pixelLeMass tile M_inv j (tile i j (a, b)) b) =
        ∑ c : Fin m, ∑ a : Fin R, ∑ b : Fin R,
          (if tile i j (a, b) = c then (1 : ℝ) else 0) *
            pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b := by
      have hpt : ∀ a b : Fin R, pixelLeMass tile M_inv i (tile i j (a, b)) a *
          pixelLeMass tile M_inv j (tile i j (a, b)) b =
          ∑ c : Fin m, (if tile i j (a, b) = c then (1 : ℝ) else 0) *
            pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b := fun a b ↦ by
        rw [Fintype.sum_eq_single (tile i j (a, b)) (fun c hc ↦ by simp [hc.symm])]
        simp
      calc ∑ a : Fin R, ∑ b : Fin R, pixelLeMass tile M_inv i (tile i j (a, b)) a *
            pixelLeMass tile M_inv j (tile i j (a, b)) b
          = ∑ a : Fin R, ∑ b : Fin R, ∑ c : Fin m,
              (if tile i j (a, b) = c then (1 : ℝ) else 0) *
                pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hpt a b
        _ = ∑ a : Fin R, ∑ c : Fin m, ∑ b : Fin R, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [h1, h2]
  have hdiff_ij : ∀ ij ∈ goodCoarse,
      (1 / (k₁ : ℝ) ^ 2 - ∑ c : Fin m, p' ij.1 ij.2 c *
        (∑ a : Fin R, pixelLeMass tile M_inv ij.1 c a) *
        (∑ b : Fin R, pixelLeMass tile M_inv ij.2 c b)) -
      (1 / (k₁ : ℝ) ^ 2 - ∑ c : Fin m, ∑ a : Fin R, ∑ b : Fin R,
        (if tile ij.1 ij.2 (a, b) = c then (1 : ℝ) else 0) *
          pixelLeMass tile M_inv ij.1 c a * pixelLeMass tile M_inv ij.2 c b) ≤
      (m : ℝ) * ε_tile' / (k₁ : ℝ) ^ 2 := fun ⟨i, j⟩ hij ↦ by
    have hnbad : ¬ badCoarse i j := (Finset.mem_filter.mp hij).2
    have hk_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (NeZero.pos k₁)
    have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
    have hkR_pos : (0 : ℝ) < (k₁ : ℝ) * (R : ℝ) := mul_pos hk_pos hR_pos
    have hterm_c : ∀ c : Fin m,
        |∑ a : Fin R, ∑ b : Fin R, pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b *
          ((if tile i j (a, b) = c then (1 : ℝ) else 0) - p' i j c)| ≤
        ε_tile' / (k₁ : ℝ) ^ 2 := fun c ↦ by
      let x : Fin R → ℝ := fun a ↦ ((k₁ : ℝ) * (R : ℝ)) * pixelLeMass tile M_inv i c a
      let y : Fin R → ℝ := fun b ↦ ((k₁ : ℝ) * (R : ℝ)) * pixelLeMass tile M_inv j c b
      let Mmat : Fin R → Fin R → ℝ := fun a b ↦
        (if tile i j (a, b) = c then (1 : ℝ) else 0) - p' i j c
      have hbil := bilinear_abs_sum_le_of_finset (M := Mmat) (C := ε_tile' * (R : ℝ) ^ 2)
        (fun A B ↦ by
          have hsumM : ∑ a ∈ A, ∑ b ∈ B, Mmat a b =
              (#((A ×ˢ B).filter fun ab ↦ tile i j ab = c) : ℝ) - p' i j c * #A * #B := by
            rw [← Finset.sum_product']
            simp only [Mmat, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
              Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
            ring
          rw [hsumM]; exact htile_disc i j hnbad A B c)
        (fun a ↦ pixelLeMass_mem_Icc tile M_inv i c a)
        (fun b ↦ pixelLeMass_mem_Icc tile M_inv j c b)
      have hscale : ∑ a : Fin R, ∑ b : Fin R, x a * y b * Mmat a b =
          ((k₁ : ℝ) * (R : ℝ)) ^ 2 * ∑ a : Fin R, ∑ b : Fin R,
            pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b * Mmat a b := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_; dsimp [x, y]; ring
      rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _)] at hbil
      rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]
      have h1 : (((k₁ : ℝ) * (R : ℝ)) ^ 2 *
          |∑ a : Fin R, ∑ b : Fin R, pixelLeMass tile M_inv i c a *
            pixelLeMass tile M_inv j c b * Mmat a b|) =
          ((R : ℝ) ^ 2) * (|∑ a : Fin R, ∑ b : Fin R, pixelLeMass tile M_inv i c a *
            pixelLeMass tile M_inv j c b * Mmat a b| * (k₁ : ℝ) ^ 2) := by ring
      have h2 : ε_tile' * (R : ℝ) ^ 2 = (R : ℝ) ^ 2 * ε_tile' := by ring
      rw [h1, h2] at hbil
      exact le_of_mul_le_mul_left hbil (sq_pos_of_pos hR_pos)
    have hrew :
        (1 / (k₁ : ℝ) ^ 2 - ∑ c : Fin m, p' i j c *
          (∑ a : Fin R, pixelLeMass tile M_inv i c a) *
          (∑ b : Fin R, pixelLeMass tile M_inv j c b)) -
        (1 / (k₁ : ℝ) ^ 2 - ∑ c : Fin m, ∑ a : Fin R, ∑ b : Fin R,
          (if tile i j (a, b) = c then (1 : ℝ) else 0) *
            pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b) =
        ∑ c : Fin m, ∑ a : Fin R, ∑ b : Fin R,
          pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b *
            ((if tile i j (a, b) = c then (1 : ℝ) else 0) - p' i j c) := by
      have hpt : ∀ c : Fin m,
          (∑ a : Fin R, ∑ b : Fin R, (if tile i j (a, b) = c then (1 : ℝ) else 0) *
            pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b) -
          p' i j c * (∑ a : Fin R, pixelLeMass tile M_inv i c a) *
            (∑ b : Fin R, pixelLeMass tile M_inv j c b) =
          ∑ a : Fin R, ∑ b : Fin R, pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b *
            ((if tile i j (a, b) = c then (1 : ℝ) else 0) - p' i j c) := fun c ↦ by
        have hprod : p' i j c * (∑ a : Fin R, pixelLeMass tile M_inv i c a) *
            (∑ b : Fin R, pixelLeMass tile M_inv j c b) =
            ∑ a : Fin R, ∑ b : Fin R, pixelLeMass tile M_inv i c a *
              pixelLeMass tile M_inv j c b * p' i j c := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hprod, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [show ∀ a b c : ℝ, (a - b) - (a - c) = c - b from fun _ _ _ ↦ by ring,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ hpt c
    rw [hrew]
    calc ∑ c : Fin m, ∑ a : Fin R, ∑ b : Fin R,
          pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b *
            ((if tile i j (a, b) = c then (1 : ℝ) else 0) - p' i j c)
        ≤ ∑ c : Fin m, |∑ a : Fin R, ∑ b : Fin R,
            pixelLeMass tile M_inv i c a * pixelLeMass tile M_inv j c b *
              ((if tile i j (a, b) = c then (1 : ℝ) else 0) - p' i j c)| :=
          Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ ≤ ∑ _c : Fin m, ε_tile' / (k₁ : ℝ) ^ 2 := Finset.sum_le_sum fun c _ ↦ hterm_c c
      _ = (m : ℝ) * ε_tile' / (k₁ : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  have hsum_graphon :
      ∑ ij ∈ goodCoarse, (volume.prod volume).real {p : I × I | blockCls k₁ p.1 = ij.1 ∧
        blockCls k₁ p.2 = ij.2 ∧ W p.1 p.2 < max (W p.1 (M_inv p.1)) (W p.2 (M_inv p.2))} ≤
      graphonCriticalMeasure W M_inv := by
    let Crit := {p : I × I | W p.1 p.2 < max (W p.1 (M_inv p.1)) (W p.2 (M_inv p.2))}
    let E : Fin k₁ × Fin k₁ → Set (I × I) := fun ij ↦
      {p : I × I | blockCls k₁ p.1 = ij.1 ∧ blockCls k₁ p.2 = ij.2 ∧ p ∈ Crit}
    have hE_meas : ∀ ij, MeasurableSet (E ij) := fun ij ↦
      ((measurable_blockCls k₁).comp measurable_fst (measurableSet_singleton ij.1)).inter
        (((measurable_blockCls k₁).comp measurable_snd (measurableSet_singleton ij.2)).inter
          (measurableSet_lt hW_meas ((hW_meas.comp (measurable_fst.prodMk
            (hM_meas.comp measurable_fst))).max
            (hW_meas.comp (measurable_snd.prodMk (hM_meas.comp measurable_snd))))))
    have hE_disj : Pairwise (Function.onFun Disjoint E) := fun ij₁ ij₂ hne ↦
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hne (Prod.ext (hp₁.1.symm.trans hp₂.1) (hp₁.2.1.symm.trans hp₂.2.1))
    have hU_sub : (⋃ ij ∈ goodCoarse, E ij) ⊆ Crit := by
      rintro p hp; obtain ⟨_, _, h⟩ := Set.mem_iUnion₂.mp hp; exact h.2.2
    rw [graphonCriticalMeasure_def]
    refine le_trans ?_ (measureReal_mono hU_sub (measure_ne_top _ _))
    rw [measureReal_def, measure_biUnion_finset (fun _ _ _ _ h ↦ hE_disj h) (fun ij _ ↦ hE_meas ij),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  calc ∑ ij ∈ goodCoarse, (∑ t₁ : Fin m, ∑ t₂ : Fin m,
        (∑ j₁ : Fin k₁, transMeasTile tile M_inv ij.1 j₁ t₁) *
        (∑ j₂ : Fin k₁, transMeasTile tile M_inv ij.2 j₂ t₂) *
        ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c)
      = ∑ ij ∈ goodCoarse, (1 / (k₁ : ℝ) ^ 2 - ∑ c : Fin m, p' ij.1 ij.2 c *
          (∑ a : Fin R, pixelLeMass tile M_inv ij.1 c a) *
          (∑ b : Fin R, pixelLeMass tile M_inv ij.2 c b)) :=
        Finset.sum_congr rfl fun ij _ ↦ hblock_prob ij.1 ij.2
    _ ≤ ∑ ij ∈ goodCoarse, ((volume.prod volume).real {p : I × I | blockCls k₁ p.1 = ij.1 ∧
          blockCls k₁ p.2 = ij.2 ∧ W p.1 p.2 < max (W p.1 (M_inv p.1)) (W p.2 (M_inv p.2))} +
          (m : ℝ) * ε_tile' / (k₁ : ℝ) ^ 2) :=
        Finset.sum_le_sum fun ij hij ↦ by
          have := hdiff_ij ij hij
          rw [hW_block ij.1 ij.2]
          linarith
    _ = (∑ ij ∈ goodCoarse, (volume.prod volume).real {p : I × I | blockCls k₁ p.1 = ij.1 ∧
          blockCls k₁ p.2 = ij.2 ∧ W p.1 p.2 < max (W p.1 (M_inv p.1)) (W p.2 (M_inv p.2))}) +
          (goodCoarse.card : ℝ) * ((m : ℝ) * ε_tile' / (k₁ : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ graphonCriticalMeasure W M_inv + (k₁ : ℝ) ^ 2 * ((m : ℝ) * ε_tile' / (k₁ : ℝ) ^ 2) := by
        refine add_le_add hsum_graphon (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have : goodCoarse.card ≤ k₁ * k₁ := by
          have := Finset.card_le_univ goodCoarse
          simpa [Fintype.card_prod, Fintype.card_fin] using this
        exact_mod_cast this.trans_eq (sq k₁).symm
    _ = graphonCriticalMeasure W M_inv + (m : ℝ) * ε_tile' := by
        have hk₁ne : (k₁ : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr (NeZero.pos k₁)).ne'
        field_simp

end Papers.arxiv_2310_06826
