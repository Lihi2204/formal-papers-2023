module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kean Fallon, Ethan Manhart, Joe Miller,
   Hunter Rehm, Nathan Warnberg, Laura Zinnel, "Rainbow numbers of $[m] \times [n]$ for $x_1 +
   x_2 = x_3$", arXiv:2301.10349, https://arxiv.org/abs/2301.10349. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10349.JumpBounds

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Jump Distance Upper Bounds and Small-Grid Reduction

This module formalizes the second part of the jump-elimination analysis in $[m] \times [n]$
($3 \le m \le n$):

1. **Surrounding-diagonal bound and $\mathbb{D}_\delta$-free jump elimination**
   (`prop_upperboundjumps_aux`, `not_sum_eq_seven_of_card_eq_four`): establishes the sharp
   cardinality bounds $\delta_1 + \delta_2 - 4 \le |S| \le 2(|c(D_m)| - 3) + [2a - m \in S]$
   and rules out boundary distance-$7$ jumps with $\delta_1 = 1$ or $\delta_2 = 1$ when
   $|c(D_m)| = 4$.
2. **Logarithmic jump-distance upper bound** (`prop_upperboundjumps`): deduces
   $\delta_1 + \delta_2 \le 2 \log_2(m) + 1$ for every jump between distinct non-main colors.
3. **Small-grid reduction from jumps** (`cor_m_le_10_of_jump`): combines the repaired lower bound
   (`prop_upperleftlem_of_two_mul_le`), `prop_upperboundjumps_aux`, and
   `not_sum_eq_seven_of_card_eq_four` to force $m \le 10$, $|c(D_m)| = 4$, and
   $5 \le \delta_1 + \delta_2 \le 7$ before `lem_2m_sub_t_eq_b` and `thm_nojumpsever`.

## Main declarations

- `prop_upperboundjumps_aux`, `not_sum_eq_seven_of_card_eq_four`.
- `prop_upperboundjumps`, `cor_m_le_10_of_jump`.

## Source correspondence

Corresponds to Proposition  and the $m \le 10$, $5 \le d_1 + d_2 \le 7$
reduction for Corollary  in Section  of
`FinalDraftJan2023_2.tex`.

## Formalization Notes

- In Corollary , the paper derives $m \le 10$ directly from
  Proposition ; because that bound uses $|\mathbb{D}_\delta| \ge m + n -
  2d_1 - 2d_2$ which fails when $2d_1 > m$ or $2d_2 > n$, `cor_m_le_10_of_jump` treats the
  boundary case via `not_sum_eq_seven_of_card_eq_four` and `prop_upperboundjumps_aux`.
-/

@[expose] public section

namespace Papers.arxiv_2301_10349

section JumpDistance

private theorem not_rainbow_of_free'' {m n : ℕ} {c : ℕ × ℕ → ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {x y z : ℕ × ℕ} (hx : x ∈ Finset.gridBox m n) (hy : y ∈ Finset.gridBox m n)
    (hz : z ∈ Finset.gridBox m n) (hsum : x + y = z) :
    c x = c y ∨ c x = c z ∨ c y = c z := by
  rw [Finset.isRainbowAddFree_iff] at hfree
  by_contra! hne
  exact hfree x hx y hy z hz ⟨hsum, hne.1, hne.2.1, hne.2.2⟩

/-- Auxiliary cardinality bound on `jumpS` for Proposition :
gives `δ.1 + δ.2 ≤ |S| + 4`, `|S| ≤ 2 * (|c(D_m)| - 3) + 1`, and `|S| ≤ 2 * (|c(D_m)| - 3)`
whenever `2 * a - m ∉ S`. -/
theorem prop_upperboundjumps_aux {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hδ : δ ∈ Finset.gridBox m n) (hjump : IsJump α β) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) :
    δ.1 + δ.2 ≤ (jumpS m n (m + α.2 - α.1) (m + β.2 - β.1) α β).card + 4 ∧
      (jumpS m n (m + α.2 - α.1) (m + β.2 - β.1) α β).card ≤
        2 * ((diagColorSet c m n m).card - 3) + 1 ∧
      (2 * (m + α.2 - α.1) - m ∉ jumpS m n (m + α.2 - α.1) (m + β.2 - β.1) α β →
        (jumpS m n (m + α.2 - α.1) (m + β.2 - β.1) α β).card ≤
          2 * ((diagColorSet c m n m).card - 3)) := by
  classical
  have hdiag := jump_diag_spec hmn hfree hα hβ hδ hsum hcα hcβ hne
  dsimp only at hdiag
  set a := m + α.2 - α.1
  set b := m + β.2 - β.1
  set t := m + δ.2 - δ.1
  obtain ⟨⟨ha_icc, hα_diag⟩, ⟨hb_icc, hβ_diag⟩, ⟨ht_icc, hδ_diag⟩,
    ham, hbm, hab, hcδ_or, hcδ, htm, hmt, hb_eq, htb⟩ := hdiag
  let I := (Finset.Icc 1 (m + n - 1)).erase m
  let S := jumpS m n a b α β
  have hS_sub_I : S ⊆ I := by
    intro x hx
    rw [mem_jumpS_iff] at hx
    exact Finset.mem_erase.mpr ⟨hx.2.2.2.2.2, hx.1⟩
  have hS_card : δ.1 + δ.2 ≤ S.card + 4 := by
    let J := (Finset.Icc 1 (m + n - 1)).filter fun x ↦ m + α.2 < x + β.1 ∧ x + α.1 < m + β.2
    rcases Finset.mem_gridBox_iff.mp hα with ⟨hα1, hαm, hα2, hαn⟩
    rcases Finset.mem_gridBox_iff.mp hβ with ⟨hβ1, hβm, hβ2, hβn⟩
    rw [isJump_iff] at hjump
    have hJ_eq : J = Finset.Ico (m + α.2 + 1 - β.1) (m + β.2 - α.1) := by
      ext x
      simp only [J, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hJ_card : J.card = δ.1 + δ.2 - 1 := by
      rw [hJ_eq, Nat.card_Ico]
      have hf := congrArg Prod.fst hsum
      have hs := congrArg Prod.snd hsum
      dsimp at hf hs
      omega
    have hJ_sub : J ⊆ insert a (insert b (insert m S)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_cases hxa : x = a
      · exact hxa ▸ Finset.mem_insert_self _ _
      · by_cases hxb : x = b
        · exact Finset.mem_insert_of_mem (hxb ▸ Finset.mem_insert_self _ _)
        · by_cases hxm : x = m
          · exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (hxm ▸ Finset.mem_insert_self _ _))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem
                (mem_jumpS_iff.mpr ⟨hx.1, hx.2.1, hx.2.2, hxa, hxb, hxm⟩)))
    have hcard_ins : (insert a (insert b (insert m S))).card ≤ S.card + 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_insert_le _ _))))
    have h1 := (Finset.card_le_card hJ_sub).trans hcard_ins
    omega
  let S' := S.filter fun x ↦ (diagColorSet c m n x \
    (diagColorSet c m n m ∪ diagColorSet c m n a ∪ diagColorSet c m n b)).Nonempty
  let G := diagRepresentatives c m n S'
  let T := I.filter fun x ↦ x ∉ S ∧ x ≠ a ∧ x ≠ b
  let T' := T.filter fun x ↦ ¬ (diagColorSet c m n x ⊆
    diagColorSet c m n m ∪ diagColorSet c m n a ∪ diagColorSet c m n b ∪
      S.biUnion (diagColorSet c m n))
  let U := (T \ T') ∪ (S \ G)
  have hU_sub_I : U ⊆ I :=
    Finset.union_subset ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
      ((Finset.sdiff_subset).trans hS_sub_I)
  have ha_I : a ∈ I \ U := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, fun hu ↦ ?_⟩
    rcases Finset.mem_union.mp hu with h1 | h1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.2.1 rfl
    · exact (mem_jumpS_iff.mp (Finset.mem_sdiff.mp h1).1).2.2.2.1 rfl
  have hb_I : b ∈ I \ U := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, fun hu ↦ ?_⟩
    rcases Finset.mem_union.mp hu with h1 | h1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.2.2 rfl
    · exact (mem_jumpS_iff.mp (Finset.mem_sdiff.mp h1).1).2.2.2.2.1 rfl
  have hG_I : G ⊆ I \ U := by
    intro g hg
    have hgS : g ∈ S := Finset.filter_subset _ S (Finset.filter_subset _ S' hg)
    refine Finset.mem_sdiff.mpr ⟨hS_sub_I hgS, fun hu ↦ ?_⟩
    rcases Finset.mem_union.mp hu with h1 | h1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1 hgS
    · exact (Finset.mem_sdiff.mp h1).2 hg
  have hS_cov : ∀ s ∈ S, diagColorSet c m n s \ diagColorSet c m n m ⊆
      (I \ U).biUnion fun y ↦ diagColorSet c m n y \ diagColorSet c m n m := by
    intro s hs u hu
    obtain ⟨hus, hum⟩ := Finset.mem_sdiff.mp hu
    by_cases hs' : s ∈ S'
    · obtain ⟨g, hgG, hEq⟩ := exists_mem_diagRepresentatives hs'
      have hug : u ∈ diagColorSet c m n g \ diagColorSet c m n m :=
        hEq ▸ Finset.mem_sdiff.mpr ⟨hus, hum⟩
      exact Finset.mem_biUnion.mpr ⟨g, hG_I hgG, hug⟩
    · have hu_ab : u ∈ diagColorSet c m n a ∨ u ∈ diagColorSet c m n b := by
        by_contra hnot
        push Not at hnot
        refine hs' (Finset.mem_filter.mpr ⟨hs, u, Finset.mem_sdiff.mpr ⟨hus, fun h ↦ ?_⟩⟩)
        simp only [Finset.mem_union] at h
        rcases h with (h1 | h1) | h1
        · exact hum h1
        · exact hnot.1 h1
        · exact hnot.2 h1
      rcases hu_ab with hua | hub
      · exact Finset.mem_biUnion.mpr ⟨a, ha_I, Finset.mem_sdiff.mpr ⟨hua, hum⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨b, hb_I, Finset.mem_sdiff.mpr ⟨hub, hum⟩⟩
  have hgrid_cov : gridColorSet c m n \ diagColorSet c m n m ⊆
      (I \ U).biUnion fun y ↦ diagColorSet c m n y \ diagColorSet c m n m := by
    intro u hu
    obtain ⟨hu_grid, hum⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨p, hp, rfl⟩ := mem_gridColorSet_iff.mp hu_grid
    obtain ⟨hx_icc, hp_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hp
    set x := m + p.2 - p.1
    have hxm : x ≠ m := by
      intro hxm
      exact hum (Finset.mem_image_of_mem c (hxm ▸ hp_diag))
    have hxI : x ∈ I := Finset.mem_erase.mpr ⟨hxm, hx_icc⟩
    by_cases hxU : x ∈ U
    · rcases Finset.mem_union.mp hxU with hxT | hxS
      · have hxT' := Finset.mem_sdiff.mp hxT
        have hsub_T : diagColorSet c m n x ⊆ diagColorSet c m n m ∪ diagColorSet c m n a ∪
            diagColorSet c m n b ∪ S.biUnion (diagColorSet c m n) := by
          by_contra hnot
          exact hxT'.2 (Finset.mem_filter.mpr ⟨hxT'.1, hnot⟩)
        have hmem := hsub_T (Finset.mem_image_of_mem c hp_diag)
        simp only [Finset.mem_union, Finset.mem_biUnion] at hmem
        rcases hmem with ((h1 | h1) | h1) | ⟨s, hs, h1⟩
        · exact False.elim (hum h1)
        · exact Finset.mem_biUnion.mpr ⟨a, ha_I, Finset.mem_sdiff.mpr ⟨h1, hum⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨b, hb_I, Finset.mem_sdiff.mpr ⟨h1, hum⟩⟩
        · exact hS_cov s hs (Finset.mem_sdiff.mpr ⟨h1, hum⟩)
      · exact hS_cov x (Finset.mem_sdiff.mp hxS).1
          (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hp_diag, hum⟩)
    · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxI, hxU⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hp_diag, hum⟩⟩
  have hm_mem : m ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hI_card : I.card = m + n - 2 := by
    rw [Finset.card_erase_of_mem hm_mem, Nat.card_Icc]
    omega
  have hU_le_main : U.card ≤ (diagColorSet c m n m).card - 3 := by
    have hbi : (gridColorSet c m n \ diagColorSet c m n m).card ≤ (I \ U).card := by
      calc (gridColorSet c m n \ diagColorSet c m n m).card
          ≤ ((I \ U).biUnion fun y ↦ diagColorSet c m n y \ diagColorSet c m n m).card :=
            Finset.card_le_card hgrid_cov
        _ ≤ ∑ y ∈ I \ U, (diagColorSet c m n y \ diagColorSet c m n m).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ I \ U, 1 := Finset.sum_le_sum fun _ _ ↦ lem_one_distinct_color hfree hmn
        _ = (I \ U).card := by simp
    have hgrid_card : (gridColorSet c m n).card = m + n + 1 := by
      rw [gridColorSet_def, Finset.isExactColoring_iff.mp hexact, Nat.card_Icc]
      omega
    have hmain_sub := diagColorSet_subset_gridColorSet c m n m
    have hsdiff_card : (gridColorSet c m n \ diagColorSet c m n m).card =
        m + n + 1 - (diagColorSet c m n m).card := by
      rw [Finset.card_sdiff_of_subset hmain_sub, hgrid_card]
    have hsdiff_IU := Finset.card_sdiff_add_card_eq_card hU_sub_I
    have h3 := cor_main_lt_three hm hmn hexact hfree
    omega
  have hS'_prop : ∀ x ∈ S', (diagColorSet c m n x \
      (diagColorSet c m n m ∪ diagColorSet c m n a ∪ diagColorSet c m n b)).Nonempty :=
    fun x hx ↦ (Finset.mem_filter.mp hx).2
  obtain ⟨hG1, hG2⟩ := lem_G hmn hfree hα_diag hβ_diag hcα hcβ hne hS'_prop
  have hex_jump_g : ∀ g ∈ G, ∃ γ ∈ Finset.gridDiag m n g,
      c γ ∉ diagColorSet c m n m ∧ c γ ≠ c α ∧ c γ ≠ c β ∧
      ∃ z ∈ Finset.Icc 1 (m + n - 1), ∃ ζ ∈ Finset.gridDiag m n z,
      α + ζ = γ ∨ γ + ζ = β := by
    intro g hg
    have hgS' := (Finset.mem_filter.mp hg).1
    have hgS := (Finset.mem_filter.mp hgS').1
    obtain ⟨u, hu⟩ := hS'_prop g hgS'
    simp only [Finset.mem_sdiff, Finset.mem_union] at hu
    obtain ⟨γ, hγ, rfl⟩ := mem_diagColorSet_iff.mp hu.1
    have hcγ : c γ ∉ diagColorSet c m n m := fun h ↦ hu.2 (Or.inl (Or.inl h))
    have hcγα : c γ ≠ c α := fun h ↦ hu.2 (Or.inl (Or.inr (h ▸ Finset.mem_image_of_mem c hα_diag)))
    have hcγβ : c γ ≠ c β := fun h ↦ hu.2 (Or.inr (h ▸ Finset.mem_image_of_mem c hβ_diag))
    have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ).1
    rcases isJump_of_mem_jumpS hα_diag hβ_diag hγ hjump hgS with hj1 | hj2
    · obtain ⟨ζ, hζ_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hα hγ_box).mp hj1
      obtain ⟨hz_icc, hζ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hζ_box
      exact ⟨γ, hγ, hcγ, hcγα, hcγβ, m + ζ.2 - ζ.1, hz_icc, ζ, hζ_diag, Or.inl hsum'⟩
    · obtain ⟨ζ, hζ_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hγ_box hβ).mp hj2
      obtain ⟨hz_icc, hζ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hζ_box
      exact ⟨γ, hγ, hcγ, hcγα, hcγβ, m + ζ.2 - ζ.1, hz_icc, ζ, hζ_diag, Or.inr hsum'⟩
  let γ_fn : ℕ → ℕ × ℕ := fun g ↦ if hg : g ∈ G then Classical.choose (hex_jump_g g hg) else (0, 0)
  let z_fn : ℕ → ℕ := fun g ↦
    if hg : g ∈ G then Classical.choose (Classical.choose_spec (hex_jump_g g hg)).2.2.2.2 else 0
  let ζ_fn : ℕ → ℕ × ℕ := fun g ↦
    if hg : g ∈ G then Classical.choose
      (Classical.choose_spec (Classical.choose_spec (hex_jump_g g hg)).2.2.2.2).2 else (0, 0)
  have hspec : ∀ g ∈ G, γ_fn g ∈ Finset.gridDiag m n g ∧
      c (γ_fn g) ∉ diagColorSet c m n m ∧ c (γ_fn g) ≠ c α ∧ c (γ_fn g) ≠ c β ∧
      z_fn g ∈ Finset.Icc 1 (m + n - 1) ∧ ζ_fn g ∈ Finset.gridDiag m n (z_fn g) ∧
      (α + ζ_fn g = γ_fn g ∨ γ_fn g + ζ_fn g = β) := by
    intro g hg
    simp only [γ_fn, z_fn, ζ_fn, dite_eq_left_of_eq_true (eq_true hg)]
    have h1 := Classical.choose_spec (hex_jump_g g hg)
    have h2 := Classical.choose_spec h1.2.2.2.2
    have h3 := Classical.choose_spec h2.2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h3.1, h3.2⟩
  let G_good := G.filter fun g ↦ z_fn g ∉ ({a, b, t, m, g} : Finset ℕ)
  have hZ_sub_U : G_good.image z_fn ⊆ U := by
    intro y hy
    obtain ⟨g, hg_good, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hgG, hz_not⟩ := Finset.mem_filter.mp hg_good
    obtain ⟨hγg, hcγg, hcγgα, hcγgβ, hzg_icc, hζg, hrel⟩ := hspec g hgG
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    obtain ⟨hza, hzb, hzt, hzm, hzg⟩ := hz_not
    have hz_not_G : z_fn g ∉ G := fun h ↦
      hG1 g hgG (γ_fn g) hγg hcγg hcγgα hcγgβ (z_fn g) (ζ_fn g) hζg hrel
        (Finset.mem_erase.mpr ⟨hzg, h⟩)
    by_cases hzS : z_fn g ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzS, hz_not_G⟩)
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzm, hzg_icc⟩, hzS, hza, hzb⟩, ?_⟩)
      intro hT'
      refine (Finset.mem_filter.mp hT').2 fun u hu ↦ ?_
      obtain ⟨ζ', hζ', rfl⟩ := mem_diagColorSet_iff.mp hu
      have hζg_box : ζ_fn g ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hζg).1
      have hγg_box : γ_fn g ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγg).1
      have hcζg_or : c (ζ_fn g) = c α ∨ c (ζ_fn g) = c β ∨ c (ζ_fn g) = c (γ_fn g) := by
        rcases hrel with hsum' | hsum'
        · rcases not_rainbow_of_free'' hfree hα hζg_box hγg_box hsum' with h | h | h
          · exact Or.inl h.symm
          · exact False.elim (hcγgα h.symm)
          · exact Or.inr (Or.inr h)
        · rcases not_rainbow_of_free'' hfree hγg_box hζg_box hβ hsum' with h | h | h
          · exact Or.inr (Or.inr h.symm)
          · exact False.elim (hcγgβ h)
          · exact Or.inr (Or.inl h)
      have hcζg_nm : c (ζ_fn g) ∉ diagColorSet c m n m := by
        rcases hcζg_or with h | h | h <;> rw [h] <;> assumption
      by_cases hcm : c ζ' ∈ diagColorSet c m n m
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hcm))
      · have hEq := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) (c ζ')
          (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζ', hcm⟩)
          (c (ζ_fn g)) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζg, hcζg_nm⟩)
        rw [hEq]
        rcases hcζg_or with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem c hα_diag)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (h ▸ Finset.mem_image_of_mem c hβ_diag))
        · have hgS := Finset.filter_subset _ S (Finset.filter_subset _ S' hgG)
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨g, hgS, h ▸ Finset.mem_image_of_mem c hγg⟩)
  have hZ_img_card : (G_good.image z_fn).card = G_good.card := by
    refine Finset.card_image_of_injOn fun g₁ hg₁ g₂ hg₂ hEq ↦ ?_
    by_contra hne_g
    have hg₁G := (Finset.mem_filter.mp hg₁).1
    have hg₂G := (Finset.mem_filter.mp hg₂).1
    obtain ⟨hγ₁, hcγ₁, _, _, _, hζ₁, hrel₁⟩ := hspec g₁ hg₁G
    obtain ⟨hγ₂, hcγ₂, _, _, _, hζ₂, hrel₂⟩ := hspec g₂ hg₂G
    exact hG2 g₁ hg₁G g₂ hg₂G hne_g (γ_fn g₁) hγ₁ (γ_fn g₂) hγ₂ hcγ₁ hcγ₂
      (z_fn g₁) (z_fn g₂) (ζ_fn g₁) hζ₁ (ζ_fn g₂) hζ₂ hrel₁ hrel₂ hEq
  have ht_in_U : t ≠ a → t ∈ U ∧ t ∉ G_good.image z_fn := by
    intro hta
    have ht_not_G : t ∉ G := by
      intro htG
      obtain ⟨u, hu⟩ := hS'_prop t (Finset.filter_subset _ S' htG)
      simp only [Finset.mem_sdiff, Finset.mem_union] at hu
      have hEq := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) u
        (Finset.mem_sdiff.mpr ⟨hu.1, fun h ↦ hu.2 (Or.inl (Or.inl h))⟩)
        (c δ) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hδ_diag, hcδ⟩)
      rw [hEq] at hu
      rcases hcδ_or with h | h
      · exact hu.2 (Or.inl (Or.inr (h ▸ Finset.mem_image_of_mem c hα_diag)))
      · exact hu.2 (Or.inr (h ▸ Finset.mem_image_of_mem c hβ_diag))
    have htU : t ∈ U := by
      by_cases htS : t ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨htS, ht_not_G⟩)
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htm, ht_icc⟩, htS, hta, htb⟩, ?_⟩)
        intro hT'
        refine (Finset.mem_filter.mp hT').2 fun u hu ↦ ?_
        obtain ⟨δ', hδ', rfl⟩ := mem_diagColorSet_iff.mp hu
        by_cases hcm : c δ' ∈ diagColorSet c m n m
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hcm))
        · have hEq := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) (c δ')
            (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hδ', hcm⟩)
            (c δ) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hδ_diag, hcδ⟩)
          rw [hEq]
          rcases hcδ_or with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem c hα_diag)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (h ▸ Finset.mem_image_of_mem c hβ_diag))
    refine ⟨htU, fun ht_img ↦ ?_⟩
    obtain ⟨g, hg_good, htg⟩ := Finset.mem_image.mp ht_img
    exact (Finset.mem_filter.mp hg_good).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htg ▸ Finset.mem_insert_self _ _)))
  have hbad_alpha : ∀ g₁ ∈ G \ G_good, ∀ g₂ ∈ G \ G_good,
      α + ζ_fn g₁ = γ_fn g₁ → α + ζ_fn g₂ = γ_fn g₂ → g₁ = g₂ := by
    intro g₁ hg₁ g₂ hg₂ hsum₁ hsum₂
    obtain ⟨hg₁G, hg₁_bad⟩ := Finset.mem_sdiff.mp hg₁
    obtain ⟨hg₂G, hg₂_bad⟩ := Finset.mem_sdiff.mp hg₂
    rw [Finset.mem_filter, not_and_or, not_not] at hg₁_bad hg₂_bad
    have hz₁ : z_fn g₁ ∈ ({a, b, t, m, g₁} : Finset ℕ) := hg₁_bad.resolve_left (fun h ↦ h hg₁G)
    have hz₂ : z_fn g₂ ∈ ({a, b, t, m, g₂} : Finset ℕ) := hg₂_bad.resolve_left (fun h ↦ h hg₂G)
    obtain ⟨hγ₁, hcγ₁, hcγ₁α, hcγ₁β, _, hζ₁, _⟩ := hspec g₁ hg₁G
    obtain ⟨hγ₂, hcγ₂, hcγ₂α, hcγ₂β, _, hζ₂, _⟩ := hspec g₂ hg₂G
    exact lem_jump_with_alpha hmn hfree hα_diag hβ_diag hδ_diag hsum hcα hcβ hne
      ⟨γ_fn g₁, hγ₁, hcγ₁, hcγ₁α, hcγ₁β, z_fn g₁, hz₁, ζ_fn g₁, hζ₁, hsum₁⟩
      ⟨γ_fn g₂, hγ₂, hcγ₂, hcγ₂α, hcγ₂β, z_fn g₂, hz₂, ζ_fn g₂, hζ₂, hsum₂⟩
  have hbad_beta : ∀ g₁ ∈ G \ G_good, ∀ g₂ ∈ G \ G_good,
      γ_fn g₁ + ζ_fn g₁ = β → γ_fn g₂ + ζ_fn g₂ = β → g₁ = g₂ := by
    intro g₁ hg₁ g₂ hg₂ hsum₁ hsum₂
    obtain ⟨hg₁G, hg₁_bad⟩ := Finset.mem_sdiff.mp hg₁
    obtain ⟨hg₂G, hg₂_bad⟩ := Finset.mem_sdiff.mp hg₂
    rw [Finset.mem_filter, not_and_or, not_not] at hg₁_bad hg₂_bad
    have hz₁ : z_fn g₁ ∈ ({a, b, t, m, g₁} : Finset ℕ) := hg₁_bad.resolve_left (fun h ↦ h hg₁G)
    have hz₂ : z_fn g₂ ∈ ({a, b, t, m, g₂} : Finset ℕ) := hg₂_bad.resolve_left (fun h ↦ h hg₂G)
    obtain ⟨hγ₁, hcγ₁, hcγ₁α, hcγ₁β, _, hζ₁, _⟩ := hspec g₁ hg₁G
    obtain ⟨hγ₂, hcγ₂, hcγ₂α, hcγ₂β, _, hζ₂, _⟩ := hspec g₂ hg₂G
    exact lem_jump_with_beta hmn hfree hα_diag hβ_diag hδ_diag hsum hcα hcβ hne
      ⟨γ_fn g₁, hγ₁, hcγ₁, hcγ₁α, hcγ₁β, z_fn g₁, hz₁, ζ_fn g₁, hζ₁, hsum₁⟩
      ⟨γ_fn g₂, hγ₂, hcγ₂, hcγ₂α, hcγ₂β, z_fn g₂, hz₂, ζ_fn g₂, hζ₂, hsum₂⟩
  have hbad_le_two : (G \ G_good).card ≤ 2 := by
    by_contra hgt
    have hlt : 2 < (G \ G_good).card := by omega
    obtain ⟨g₁, hg₁, g₂, hg₂, g₃, hg₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
    rcases (hspec g₁ (Finset.mem_sdiff.mp hg₁).1).2.2.2.2.2.2 with hα1 | hβ1 <;>
      rcases (hspec g₂ (Finset.mem_sdiff.mp hg₂).1).2.2.2.2.2.2 with hα2 | hβ2 <;>
      rcases (hspec g₃ (Finset.mem_sdiff.mp hg₃).1).2.2.2.2.2.2 with hα3 | hβ3
    · exact h12 (hbad_alpha g₁ hg₁ g₂ hg₂ hα1 hα2)
    · exact h12 (hbad_alpha g₁ hg₁ g₂ hg₂ hα1 hα2)
    · exact h13 (hbad_alpha g₁ hg₁ g₃ hg₃ hα1 hα3)
    · exact h23 (hbad_beta g₂ hg₂ g₃ hg₃ hβ2 hβ3)
    · exact h23 (hbad_alpha g₂ hg₂ g₃ hg₃ hα2 hα3)
    · exact h13 (hbad_beta g₁ hg₁ g₃ hg₃ hβ1 hβ3)
    · exact h12 (hbad_beta g₁ hg₁ g₂ hg₂ hβ1 hβ2)
    · exact h12 (hbad_beta g₁ hg₁ g₂ hg₂ hβ1 hβ2)
  have hno_beta : t = a → ∀ g ∈ G \ G_good, γ_fn g + ζ_fn g = β → False := by
    intro hta g hg hsum'
    obtain ⟨hgG, hg_bad⟩ := Finset.mem_sdiff.mp hg
    rw [Finset.mem_filter, not_and_or, not_not] at hg_bad
    have hz : z_fn g ∈ ({a, b, t, m, g} : Finset ℕ) := hg_bad.resolve_left (fun h ↦ h hgG)
    obtain ⟨hγg, hcγg, hcγgα, hcγgβ, _, hζg, _⟩ := hspec g hgG
    have h2g := (lem_jump_with_beta_eq hmn hfree hα_diag hβ_diag hδ_diag hsum hcα hcβ hne
      hγg hζg hsum' hcγg hcγgα hcγgβ hz).2.2
    have hga : g = a := by omega
    have hgS := Finset.filter_subset _ S (Finset.filter_subset _ S' hgG)
    exact (mem_jumpS_iff.mp (hga ▸ hgS)).2.2.2.1 rfl
  have hbad_ta : t = a → (G \ G_good).card ≤ 1 := by
    intro hta
    rw [Finset.card_le_one]
    intro g₁ hg₁ g₂ hg₂
    rcases (hspec g₁ (Finset.mem_sdiff.mp hg₁).1).2.2.2.2.2.2 with hα1 | hβ1
    · rcases (hspec g₂ (Finset.mem_sdiff.mp hg₂).1).2.2.2.2.2.2 with hα2 | hβ2
      · exact hbad_alpha g₁ hg₁ g₂ hg₂ hα1 hα2
      · exact False.elim (hno_beta hta g₂ hg₂ hβ2)
    · exact False.elim (hno_beta hta g₁ hg₁ hβ1)
  have hG_good_sub : G_good ⊆ G := Finset.filter_subset _ G
  have hsdiff_G := Finset.card_sdiff_add_card_eq_card hG_good_sub
  have hG_le_U1 : G.card ≤ U.card + 1 := by
    by_cases hta : t = a
    · have := hbad_ta hta
      have := Finset.card_le_card hZ_sub_U
      omega
    · obtain ⟨htU, ht_not⟩ := ht_in_U hta
      have hins : insert t (G_good.image z_fn) ⊆ U := Finset.insert_subset_iff.mpr ⟨htU, hZ_sub_U⟩
      have hcard_ins := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem ht_not, hZ_img_card] at hcard_ins
      omega
  have hG_sub_S : G ⊆ S := (Finset.filter_subset _ S').trans (Finset.filter_subset _ S)
  have hsdiff_SG := Finset.card_sdiff_add_card_eq_card hG_sub_S
  have hSG_le_U : (S \ G).card ≤ U.card := Finset.card_le_card Finset.subset_union_right
  have hS_ub1 : S.card ≤ 2 * ((diagColorSet c m n m).card - 3) + 1 := by omega
  refine ⟨hS_card, hS_ub1, fun h2a_not_S ↦ ?_⟩
  have hno_alpha : ∀ g ∈ G \ G_good, α + ζ_fn g = γ_fn g → False := by
    intro g hg hsum'
    obtain ⟨hgG, hg_bad⟩ := Finset.mem_sdiff.mp hg
    rw [Finset.mem_filter, not_and_or, not_not] at hg_bad
    have hz : z_fn g ∈ ({a, b, t, m, g} : Finset ℕ) := hg_bad.resolve_left (fun h ↦ h hgG)
    obtain ⟨hγg, hcγg, hcγgα, hcγgβ, _, hζg, _⟩ := hspec g hgG
    have hg_eq := (lem_jump_with_alpha_eq hmn hfree hα_diag hβ_diag hδ_diag hsum hcα hcβ hne
      hγg hζg hsum' hcγg hcγgα hcγgβ hz).2.2
    have hgS := Finset.filter_subset _ S (Finset.filter_subset _ S' hgG)
    exact h2a_not_S (hg_eq ▸ hgS)
  have hbad_le_one : (G \ G_good).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro g₁ hg₁ g₂ hg₂
    rcases (hspec g₁ (Finset.mem_sdiff.mp hg₁).1).2.2.2.2.2.2 with hα1 | hβ1
    · exact False.elim (hno_alpha g₁ hg₁ hα1)
    · rcases (hspec g₂ (Finset.mem_sdiff.mp hg₂).1).2.2.2.2.2.2 with hα2 | hβ2
      · exact False.elim (hno_alpha g₂ hg₂ hα2)
      · exact hbad_beta g₁ hg₁ g₂ hg₂ hβ1 hβ2
  have hG_le_U : G.card ≤ U.card := by
    by_cases hta : t = a
    · have hdiff_zero : (G \ G_good).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro g hg
        rcases (hspec g (Finset.mem_sdiff.mp hg).1).2.2.2.2.2.2 with hα1 | hβ1
        · exact hno_alpha g hg hα1
        · exact hno_beta hta g hg hβ1
      have := Finset.card_le_card hZ_sub_U
      omega
    · obtain ⟨htU, ht_not⟩ := ht_in_U hta
      have hins : insert t (G_good.image z_fn) ⊆ U := Finset.insert_subset_iff.mpr ⟨htU, hZ_sub_U⟩
      have hcard_ins := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem ht_not, hZ_img_card] at hcard_ins
      omega
  have hS_ub2 : S.card ≤ 2 * ((diagColorSet c m n m).card - 3) := by omega
  exact hS_ub2

/-- Eliminates boundary distance-7 jumps (`δ.1 + δ.2 = 7` with `δ.1 = 1` or `δ.2 = 1`) when
`|c(D_m)| = 4`. -/
theorem not_sum_eq_seven_of_card_eq_four {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (hcard4 : (diagColorSet c m n m).card = 4)
    {α β δ : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hδ : δ ∈ Finset.gridBox m n) (hjump : IsJump α β) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) (hsum7 : δ.1 + δ.2 = 7) (h1 : δ.1 = 1 ∨ δ.2 = 1) :
    False := by
  have haux := prop_upperboundjumps_aux hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne
  rw [hcard4] at haux
  set a := m + α.2 - α.1
  set b := m + β.2 - β.1
  have hS3 : (jumpS m n a b α β).card = 3 := by omega
  have h2a_S : 2 * a - m ∈ jumpS m n a b α β := by
    by_contra hnot
    have := haux.2.2 hnot
    omega
  rw [mem_jumpS_iff] at h2a_S
  have hdiag := jump_diag_spec hmn hfree hα hβ hδ hsum hcα hcβ hne
  dsimp only at hdiag
  obtain ⟨⟨_, hα_diag⟩, _, _, ham, _, _, _, _, _, _, _, _⟩ := hdiag
  let J := (Finset.Icc 1 (m + n - 1)).filter fun x ↦ m + α.2 < x + β.1 ∧ x + α.1 < m + β.2
  rcases Finset.mem_gridBox_iff.mp hα with ⟨hα1, hαm, hα2, hαn⟩
  rcases Finset.mem_gridBox_iff.mp hβ with ⟨hβ1, hβm, hβ2, hβn⟩
  rcases Finset.mem_gridBox_iff.mp hδ with ⟨hδ1, _, hδ2, _⟩
  have hf := congrArg Prod.fst hsum
  have hs := congrArg Prod.snd hsum
  dsimp at hf hs
  have hJ_eq : J = Finset.Ico (m + α.2 + 1 - β.1) (m + β.2 - α.1) := by
    ext x
    simp only [J, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hJ_card : J.card = 6 := by
    rw [hJ_eq, Nat.card_Ico]
    omega
  have hm_J : m ∈ J := by
    by_contra hm_not
    have hJ_sub : J ⊆ insert a (insert b (jumpS m n a b α β)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_cases hxa : x = a
      · exact hxa ▸ Finset.mem_insert_self _ _
      · by_cases hxb : x = b
        · exact Finset.mem_insert_of_mem (hxb ▸ Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (mem_jumpS_iff.mpr ⟨hx.1, hx.2.1, hx.2.2, hxa, hxb, fun hxm ↦
              hm_not (hxm ▸ Finset.mem_filter.mpr hx)⟩))
    have hcard_ins : (insert a (insert b (jumpS m n a b α β))).card ≤
        (jumpS m n a b α β).card + 2 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have hle := Finset.card_le_card hJ_sub
    omega
  rw [Finset.mem_filter] at hm_J
  have h2a_icc := Finset.mem_Icc.mp h2a_S.1
  rcases h1 with hδ1_eq | hδ2_eq <;> omega

/-- **Jump-Distance Upper Bound** (Proposition ): if `c` is an exact,
rainbow-free `(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`) and there is a jump from `α`
to `β` with `c α, c β ∉ c(D_m)` and `c α ≠ c β`, then `jumpDistance α β ≤ 2 * log₂(m) + 1`. -/
theorem prop_upperboundjumps {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hjump : IsJump α β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) :
    (jumpDistance α β : ℝ) ≤ 2 * Real.logb 2 m + 1 := by
  obtain ⟨δ, hδ, hsum⟩ := (isJump_iff_exists_add_gridBox hα hβ).mp hjump
  have haux := prop_upperboundjumps_aux hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne
  have h3 := cor_main_lt_three hm hmn hexact hfree
  have hs1 := (lem_s2 hmn hfree).1
  have hfloor : (⌊Real.logb 2 (m : ℝ) + 1⌋ : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 :=
    Int.floor_le (Real.logb 2 (m : ℝ) + 1)
  have hnat : δ.1 + δ.2 + 1 ≤ 2 * (diagColorSet c m n m).card := by omega
  have hcast : ((δ.1 + δ.2 + 1 : ℕ) : ℝ) ≤ ((2 * (diagColorSet c m n m).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [jumpDistance_eq_of_add hsum, Nat.cast_add]
  linarith

/-- Reduction of any jump `α + δ = β` between distinct non-main colors in `[m] × [n]`
(`3 ≤ m ≤ n`) to `m ≤ 10`, `|c(D_m)| = 4`, and `5 ≤ δ.1 + δ.2 ≤ 7`. -/
theorem cor_m_le_10_of_jump {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hδ : δ ∈ Finset.gridBox m n) (hjump : IsJump α β) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) :
    m ≤ 10 ∧ (diagColorSet c m n m).card = 4 ∧ 5 ≤ δ.1 + δ.2 ∧ δ.1 + δ.2 ≤ 7 := by
  have h4 : 4 ≤ (diagColorSet c m n m).card := by
    by_contra hle
    exact thm_main3colors hm hmn hexact hfree (by omega)
  have hs4_le : mainFirstIndex c m 4 ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 4) h4)).2
  have hs4_ge : 8 ≤ mainFirstIndex c m 4 := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 4) h4
    simpa using hpow
  have hm8 : 8 ≤ m := by omega
  have hdiag := jump_diag_spec hmn hfree hα hβ hδ hsum hcα hcβ hne
  dsimp only at hdiag
  obtain ⟨_, _, _, _, _, _, _, hcδ, _, _, _, _⟩ := hdiag
  have haux := prop_upperboundjumps_aux hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne
  have hδ_le_card : δ.1 + δ.2 ≤ 2 * (diagColorSet c m n m).card - 1 := by omega
  have hlog_m := (lem_s2 hmn hfree).1
  set f := ⌊Real.logb 2 (m : ℝ) + 1⌋
  have hf_ge4 : (4 : ℤ) ≤ f := by
    have h3_r : (3 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      have : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      rw [this]
      exact_mod_cast hm8
    exact Int.le_floor.mpr (by push_cast; linarith)
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, f = (k : ℤ) := ⟨f.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hk4 : 4 ≤ k := by omega
  have hcard_le_k : (diagColorSet c m n m).card ≤ k := by
    have hreal : ((diagColorSet c m n m).card : ℝ) ≤ (k : ℝ) := by
      rw [← Int.cast_natCast k, ← hk_eq]
      exact hlog_m
    exact_mod_cast hreal
  have hpow_k : 2 ^ (k - 1) ≤ m := by
    have hfl : (k : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
      rw [← Int.cast_natCast k, ← hk_eq]
      exact Int.floor_le (Real.logb 2 (m : ℝ) + 1)
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hpow_r : (2 : ℝ) ^ (k - 1) ≤ (m : ℝ) := by
      rw [← Real.rpow_natCast]
      exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp hkm1
    exact_mod_cast hpow_r
  have hpow_14 : ∀ j : ℕ, 5 ≤ j → 14 * (j + 1) < 4 * 2 ^ j + 13 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have h2j : 32 ≤ 2 ^ j := calc
        32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      rw [pow_succ']
      omega
  have hpow_4 : ∀ j : ℕ, 5 ≤ j → 4 * (j + 1) < 2 ^ j + 5 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have h2j : 32 ≤ 2 ^ j := calc
        32 = 2 ^ 5 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      rw [pow_succ']
      omega
  have hm10 : m ≤ 10 := by
    by_contra hm11
    have hm_ge11 : 11 ≤ m := by omega
    by_cases h2mn : 2 * δ.1 ≤ m ∧ 2 * δ.2 ≤ n
    · have hlow := (prop_upperleftlem_of_two_mul_le hm hmn hexact hfree hδ hcδ h2mn.1 h2mn.2).2
      have hk_real : (f : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      have hδ_real : (δ.1 : ℝ) + (δ.2 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
        have hnat : δ.1 + δ.2 + 1 ≤ 2 * k := by omega
        have hcast : ((δ.1 + δ.2 + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      have hmf : 4 * m + 13 ≤ 14 * k := by
        have hreal : 4 * (m : ℝ) + 13 ≤ 14 * (k : ℝ) := by
          rw [hk_real] at hlow
          linarith
        exact_mod_cast hreal
      rcases eq_or_lt_of_le hk4 with rfl | hk5
      · omega
      · rcases eq_or_lt_of_le (by omega : 5 ≤ k) with rfl | hk6
        · have h16 : 16 ≤ m := by simpa using hpow_k
          omega
        · have h1 := hpow_14 (k - 1) (by omega)
          have hkeq : (k - 1) + 1 = k := by omega
          rw [hkeq] at h1
          omega
    · have hδ1_ge : 1 ≤ δ.1 := (Finset.mem_gridBox_iff.mp hδ).1
      have hδ2_ge : 1 ≤ δ.2 := (Finset.mem_gridBox_iff.mp hδ).2.2.1
      have hm_le_4k : m + 5 ≤ 4 * k := by omega
      rcases eq_or_lt_of_le hk4 with rfl | hk5
      · have hm_eq11 : m = 11 := by omega
        have hcard_eq4 : (diagColorSet c m n m).card = 4 := by omega
        have hsum7 : δ.1 + δ.2 = 7 := by omega
        have h1_or : δ.1 = 1 ∨ δ.2 = 1 := by
          rcases not_and_or.mp h2mn with hlt1 | hlt2 <;> omega
        exact not_sum_eq_seven_of_card_eq_four hm hmn hexact hfree hcard_eq4
          hα hβ hδ hjump hsum hcα hcβ hne hsum7 h1_or
      · rcases eq_or_lt_of_le (by omega : 5 ≤ k) with rfl | hk6
        · have h16 : 16 ≤ m := by simpa using hpow_k
          omega
        · have h1 := hpow_4 (k - 1) (by omega)
          have hkeq : (k - 1) + 1 = k := by omega
          rw [hkeq] at h1
          omega
  have hcard_le4 : (diagColorSet c m n m).card ≤ 4 := by
    by_contra h5
    have hs5_le : mainFirstIndex c m 5 ≤ m :=
      (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 5) (by omega))).2
    have hs5_ge : 16 ≤ mainFirstIndex c m 5 := by
      have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 5) (by omega)
      simpa using hpow
    omega
  have hcard_eq4 : (diagColorSet c m n m).card = 4 := by omega
  have h7 : δ.1 + δ.2 ≤ 7 := by omega
  have h5 : 5 ≤ δ.1 + δ.2 := by
    by_cases h2mn : 2 * δ.1 ≤ m ∧ 2 * δ.2 ≤ n
    · have hlow := (prop_upperleftlem_of_two_mul_le hm hmn hexact hfree hδ hcδ h2mn.1 h2mn.2).2
      have hlog_le : (⌊Real.logb 2 (m : ℝ) + 1⌋ : ℝ) ≤ 4 := by
        have hlt_16 : Real.logb 2 (m : ℝ) < 4 := by
          have hlt16' : (m : ℝ) < 16 := by exact_mod_cast (by omega : m < 16)
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
          have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
          linarith
        have hfl : ⌊Real.logb 2 (m : ℝ) + 1⌋ ≤ (4 : ℤ) :=
          Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast; linarith))
        exact_mod_cast hfl
      have hm8_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      have h5_r' : ((4 : ℕ) : ℝ) < ((δ.1 + δ.2 : ℕ) : ℝ) := by push_cast; linarith
      have h4_lt : 4 < δ.1 + δ.2 := by exact_mod_cast h5_r'
      omega
    · have hδ1_ge : 1 ≤ δ.1 := (Finset.mem_gridBox_iff.mp hδ).1
      have hδ2_ge : 1 ≤ δ.2 := (Finset.mem_gridBox_iff.mp hδ).2.2.1
      omega
  exact ⟨hm10, hcard_eq4, h5, h7⟩

end JumpDistance

end Papers.arxiv_2301_10349

end
