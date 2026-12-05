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

public import Papers.arxiv_2301_10349.ThreeColors

import Mathlib.Tactic.Linarith

/-!
# Jump Distance Lower Bounds and Uniqueness Lemmas

This module formalizes the first part of the jump-elimination analysis in $[m] \times [n]$
($3 \le m \le n$) when $|c(D_m)| \ge 4$:

1. **Diagonal avoidance and alternating bound** (`diagAvoidsDelta`,
   `counterexample_upperleftlem_step`, `alternating_lem`, `prop_upperleftlem_of_two_mul_le`):
   bounds the non-main color excess via off-diagonals $\mathbb{D}_\delta$ closed under
   $\gamma \mapsto \gamma \pm \delta$ and proves the jump-distance lower bound when
   $2 \delta_1 \le m$ and $2 \delta_2 \le n$.
2. **Surrounding-diagonal jump uniqueness and set-$G$ injectivity** (`lem_jump_with_alpha_eq`,
   `lem_jump_with_alpha`, `lem_jump_with_beta_eq`, `lem_jump_with_beta`,
   `diagRepresentatives`, `lem_G`): restricts intermediate jumps from $\alpha$ or to $\beta$
   inside $S$ and establishes distinctness of target diagonals for least-index color
   representatives $G$.
3. **Shared jump-diagonal specification** (`exists_isContributesColor_of_notMem_main`,
   `jump_diag_spec`): extracts contributing diagonal membership and diagonal-index relations
   for downstream jump-distance and no-jumps proofs.

## Main declarations

- `exists_isContributesColor_of_notMem_main`, `jump_diag_spec`.
- `diagAvoidsDelta`, `diagAvoidsDelta_def`, `mem_diagAvoidsDelta_iff`,
  `counterexample_upperleftlem_step`, `alternating_lem`, `prop_upperleftlem_of_two_mul_le`.
- `lem_jump_with_alpha_eq`, `lem_jump_with_alpha`, `lem_jump_with_beta_eq`,
  `lem_jump_with_beta`, `diagRepresentatives`, `diagRepresentatives_def`,
  `mem_diagRepresentatives_iff`, `lem_G`.

## Source correspondence

Corresponds to the first half of Section  (Lemma ,
Proposition , and Lemmas ,
, and ) of
`FinalDraftJan2023_2.tex`.

## Formalization Notes

- In Proposition , the proof step claiming
  $|\mathbb{D}_\delta| \ge m + n - 2d_1 - 2d_2$ fails when $2d_1 > m$ or $2d_2 > n$ because the
  middle strip lies in $S_\delta$; `counterexample_upperleftlem_step` verifies
  $|\mathbb{D}_{(1,6)}| = 0 < 8$ for $m = n = 11$, while `prop_upperleftlem_of_two_mul_le`
  establishes the bound under $2d_1 \le m$ and $2d_2 \le n$.
-/

@[expose] public section

namespace Papers.arxiv_2301_10349

section JumpBounds

private theorem not_rainbow_of_free' {m n : ℕ} {c : ℕ × ℕ → ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {x y z : ℕ × ℕ} (hx : x ∈ Finset.gridBox m n) (hy : y ∈ Finset.gridBox m n)
    (hz : z ∈ Finset.gridBox m n) (hsum : x + y = z) :
    c x = c y ∨ c x = c z ∨ c y = c z := by
  rw [Finset.isRainbowAddFree_iff] at hfree
  by_contra! hne
  exact hfree x hx y hy z hz ⟨hsum, hne.1, hne.2.1, hne.2.2⟩

/-- Every point `p ∈ [m] × [n]` whose color `c p` lies outside `c(D_m)` belongs to a color class
contributed by some off-diagonal `x ∈ [1, m + n - 1] \ {m}`. -/
theorem exists_isContributesColor_of_notMem_main {c : ℕ × ℕ → ℕ} {m n : ℕ}
    {p : ℕ × ℕ} (hp : p ∈ Finset.gridBox m n) (hcp : c p ∉ diagColorSet c m n m) :
    ∃ x ∈ (Finset.Icc 1 (m + n - 1)).erase m, IsContributesColor c m n x (c p) := by
  classical
  let D := (Finset.Icc 1 (m + n - 1)).filter fun i ↦ c p ∈ diagColorSet c m n i
  obtain ⟨hk_icc, hp_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hp
  have hD_ne : D.Nonempty := ⟨m + p.2 - p.1, Finset.mem_filter.mpr
    ⟨hk_icc, Finset.mem_image_of_mem c hp_diag⟩⟩
  let x := D.min' hD_ne
  have hx_mem := Finset.mem_filter.mp (Finset.min'_mem D hD_ne)
  have hxm : x ≠ m := fun h ↦ hcp (h ▸ hx_mem.2)
  refine ⟨x, Finset.mem_erase.mpr ⟨hxm, hx_mem.1⟩, hx_mem.1, hxm,
    Finset.mem_sdiff.mpr ⟨hx_mem.2, hcp⟩, fun i hi hil ↦ ?_⟩
  intro hci
  have hiD : i ∈ D := Finset.mem_filter.mpr ⟨hi, hci⟩
  exact absurd (Finset.min'_le D i hiD) (by omega)

/-- Shared diagonal relations for a jump `α + δ = β` in `[m] × [n]` (`m ≤ n`) with
`c α, c β ∉ c(D_m)` and `c α ≠ c β`. -/
theorem jump_diag_spec {c : ℕ × ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hδ : δ ∈ Finset.gridBox m n) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) :
    let a := m + α.2 - α.1
    let b := m + β.2 - β.1
    let t := m + δ.2 - δ.1
    (a ∈ Finset.Icc 1 (m + n - 1) ∧ α ∈ Finset.gridDiag m n a) ∧
    (b ∈ Finset.Icc 1 (m + n - 1) ∧ β ∈ Finset.gridDiag m n b) ∧
    (t ∈ Finset.Icc 1 (m + n - 1) ∧ δ ∈ Finset.gridDiag m n t) ∧
    a ≠ m ∧ b ≠ m ∧ a ≠ b ∧
    (c δ = c α ∨ c δ = c β) ∧ c δ ∉ diagColorSet c m n m ∧
    t ≠ m ∧ m < a + t ∧ b = a + t - m ∧ t ≠ b := by
  obtain ⟨ha_icc, hα_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hα
  obtain ⟨hb_icc, hβ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hβ
  obtain ⟨ht_icc, hδ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ
  set a := m + α.2 - α.1
  set b := m + β.2 - β.1
  set t := m + δ.2 - δ.1
  have ham : a ≠ m := fun h ↦ hcα (Finset.mem_image_of_mem c (h ▸ hα_diag))
  have hbm : b ≠ m := fun h ↦ hcβ (Finset.mem_image_of_mem c (h ▸ hβ_diag))
  have hab : a ≠ b := by
    intro h
    have hle := lem_one_distinct_color (x := a) hfree hmn
    exact hne (Finset.card_le_one.mp hle (c α)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα_diag, hcα⟩)
      (c β) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c (h ▸ hβ_diag), hcβ⟩))
  have htri := not_rainbow_of_free' hfree hα hδ hβ hsum
  have hcδ_or : c δ = c α ∨ c δ = c β := by
    rcases htri with h | h | h
    · exact Or.inl h.symm
    · exact False.elim (hne h)
    · exact Or.inr h
  have hcδ : c δ ∉ diagColorSet c m n m := by
    rcases hcδ_or with h | h <;> rw [h] <;> assumption
  have htm : t ≠ m := fun h ↦ hcδ (Finset.mem_image_of_mem c (h ▸ hδ_diag))
  obtain ⟨hmt, hβ_mem⟩ := Finset.gridDiag_add_mem hα_diag hδ_diag (hsum ▸ hβ)
  have hb_eq : b = a + t - m := by
    have e1 := (Finset.mem_gridDiag_iff.mp hβ_diag).2
    have e2 := (Finset.mem_gridDiag_iff.mp (hsum ▸ hβ_mem)).2
    omega
  exact ⟨⟨ha_icc, hα_diag⟩, ⟨hb_icc, hβ_diag⟩, ⟨ht_icc, hδ_diag⟩,
    ham, hbm, hab, hcδ_or, hcδ, htm, hmt, hb_eq, by omega⟩

/-- The set `𝔻_δ` of off-diagonal indices `g` such that every element `γ ∈ D_g` satisfies
`γ + δ ∈ [m] × [n]` or `γ - δ ∈ [m] × [n]`. -/
def diagAvoidsDelta (m n : ℕ) (δ : ℕ × ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (m + n - 1)).erase m).filter fun g ↦
    ∀ γ ∈ Finset.gridDiag m n g, γ + δ ∈ Finset.gridBox m n ∨ γ - δ ∈ Finset.gridBox m n

/-- Definitional equality for `diagAvoidsDelta`. -/
theorem diagAvoidsDelta_def (m n : ℕ) (δ : ℕ × ℕ) :
    diagAvoidsDelta m n δ = ((Finset.Icc 1 (m + n - 1)).erase m).filter fun g ↦
      ∀ γ ∈ Finset.gridDiag m n g, γ + δ ∈ Finset.gridBox m n ∨ γ - δ ∈ Finset.gridBox m n :=
  rfl

/-- Membership characterization for `diagAvoidsDelta`. -/
@[simp, grind =]
theorem mem_diagAvoidsDelta_iff {m n g : ℕ} {δ : ℕ × ℕ} :
    g ∈ diagAvoidsDelta m n δ ↔
      g ∈ (Finset.Icc 1 (m + n - 1)).erase m ∧
        ∀ γ ∈ Finset.gridDiag m n g,
          γ + δ ∈ Finset.gridBox m n ∨ γ - δ ∈ Finset.gridBox m n :=
  Finset.mem_filter

/-- Counterexample showing that the diagonal-avoidance inequality
`|\mathbb{D}_\delta| \ge m + n - 2d_1 - 2d_2` in the proof of Proposition
can fail when `2 * d_1 > m` or `2 * d_2 > n`: for `m = 11`, `n = 11`, and `δ = (1, 6)`,
`|\mathbb{D}_\delta| = 0 < 11 + 11 - 2 * 1 - 2 * 6 = 8`. -/
theorem counterexample_upperleftlem_step :
    (diagAvoidsDelta 11 11 (1, 6)).card = 0 ∧
      (diagAvoidsDelta 11 11 (1, 6)).card < 11 + 11 - 2 * 1 - 2 * 6 := by
  decide

private theorem alternating_noncontrib_of_add {c : ℕ × ℕ → ℕ} {m n t x g : ℕ}
    {δ γ : ℕ × ℕ} (hmn : m ≤ n) (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (hδ : δ ∈ Finset.gridBox m n) (hcδ : c δ ∉ diagColorSet c m n m)
    (hδ_diag : δ ∈ Finset.gridDiag m n t)
    (hx_contrib : IsContributesColor c m n x (c δ))
    (hγ_diag : γ ∈ Finset.gridDiag m n g)
    (hy : IsContributesColor c m n g (c γ))
    (hgx : g ≠ x) (hgt_x : g + t - m ≠ x)
    (hplus : γ + δ ∈ Finset.gridBox m n) :
    g + t - m ∈ (Finset.Icc 1 (m + n - 1)).erase m ∧
      ¬ IsContributingDiag c m n (g + t - m) ∧
      m < g + t := by
  have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ_diag).1
  have hne_γδ : c γ ≠ c δ := by
    intro hEq
    have hmem_x := (Finset.mem_sdiff.mp hx_contrib.2.2.1).1
    rw [← hEq] at hmem_x
    exact hy.notMem_of_ne hfree hmn ⟨c δ, hx_contrib⟩ hgx.symm hmem_x
  obtain ⟨hgt_m, hplus_diag⟩ := Finset.gridDiag_add_mem hγ_diag hδ_diag hplus
  set h := g + t - m
  obtain ⟨hh_icc, hplus_diag'⟩ := Finset.mem_gridDiag_of_mem_gridBox hplus
  have hh_eq : h = m + (γ + δ).2 - (γ + δ).1 := by
    have e1 := (Finset.mem_gridDiag_iff.mp hplus_diag).2
    have e2 := (Finset.mem_gridDiag_iff.mp hplus_diag').2
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2 ⊢
    omega
  have hh_icc' : h ∈ Finset.Icc 1 (m + n - 1) := hh_eq ▸ hh_icc
  have hc_or : c (γ + δ) = c γ ∨ c (γ + δ) = c δ := by
    rcases not_rainbow_of_free' hfree hγ_box hδ hplus rfl with h1 | h1 | h1
    · exact False.elim (hne_γδ h1)
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  have hc_not_main : c (γ + δ) ∉ diagColorSet c m n m := by
    rcases hc_or with h1 | h1
    · rw [h1]; exact hy.notMem_main
    · rw [h1]; exact hcδ
  have hhm : h ≠ m := by
    intro hEq
    exact hc_not_main (Finset.mem_image_of_mem c (hEq ▸ hplus_diag))
  have htm : t ≠ m := fun hEq ↦ hcδ (Finset.mem_image_of_mem c (hEq ▸ hδ_diag))
  have hh_nc : ¬ IsContributingDiag c m n h := by
    rintro ⟨z, hz⟩
    have hmem_h : c (γ + δ) ∈ diagColorSet c m n h := Finset.mem_image_of_mem c hplus_diag
    rcases hc_or with h1 | h1
    · rw [h1] at hmem_h
      exact hy.notMem_of_ne hfree hmn ⟨z, hz⟩ (by omega : h ≠ g) hmem_h
    · rw [h1] at hmem_h
      exact hx_contrib.notMem_of_ne hfree hmn ⟨z, hz⟩ hgt_x hmem_h
  exact ⟨Finset.mem_erase.mpr ⟨hhm, hh_icc'⟩, hh_nc, hgt_m⟩

private theorem alternating_noncontrib_of_sub {c : ℕ × ℕ → ℕ} {m n t x g : ℕ}
    {δ γ : ℕ × ℕ} (hmn : m ≤ n) (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (hδ : δ ∈ Finset.gridBox m n) (hcδ : c δ ∉ diagColorSet c m n m)
    (hδ_diag : δ ∈ Finset.gridDiag m n t)
    (hx_contrib : IsContributesColor c m n x (c δ))
    (hγ_diag : γ ∈ Finset.gridDiag m n g)
    (hy : IsContributesColor c m n g (c γ))
    (hgx : g ≠ x) (hgm_x : g + m - t ≠ x)
    (hminus : γ - δ ∈ Finset.gridBox m n) :
    g + m - t ∈ (Finset.Icc 1 (m + n - 1)).erase m ∧
      ¬ IsContributingDiag c m n (g + m - t) ∧
      t < g + m := by
  have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ_diag).1
  have hne_γδ : c γ ≠ c δ := by
    intro hEq
    have hmem_x := (Finset.mem_sdiff.mp hx_contrib.2.2.1).1
    rw [← hEq] at hmem_x
    exact hy.notMem_of_ne hfree hmn ⟨c δ, hx_contrib⟩ hgx.symm hmem_x
  have hγ_b := Finset.mem_gridBox_iff.mp hγ_box
  have hδ_b := Finset.mem_gridBox_iff.mp hδ
  have hm_b := Finset.mem_gridBox_iff.mp hminus
  simp only [Prod.fst_sub, Prod.snd_sub] at hm_b
  have hlt1 : δ.1 < γ.1 := by omega
  have hlt2 : δ.2 < γ.2 := by omega
  have hsum_sub : (γ.1 - δ.1, γ.2 - δ.2) + δ = γ :=
    Prod.ext (by change (γ.1 - δ.1) + δ.1 = γ.1; omega)
      (by change (γ.2 - δ.2) + δ.2 = γ.2; omega)
  obtain ⟨_, hgm_t, hminus_diag⟩ := Finset.gridDiag_sub_mem hγ_diag hδ_diag hlt1 hlt2
  set h := g + m - t
  have hminus_eq : (γ.1 - δ.1, γ.2 - δ.2) = γ - δ := rfl
  rw [hminus_eq] at hminus_diag
  obtain ⟨hh_icc, hminus_diag'⟩ := Finset.mem_gridDiag_of_mem_gridBox hminus
  have hh_eq : h = m + (γ - δ).2 - (γ - δ).1 := by
    have e1 := (Finset.mem_gridDiag_iff.mp hminus_diag).2
    have e2 := (Finset.mem_gridDiag_iff.mp hminus_diag').2
    omega
  have hh_icc' : h ∈ Finset.Icc 1 (m + n - 1) := hh_eq ▸ hh_icc
  have hc_or : c (γ - δ) = c γ ∨ c (γ - δ) = c δ := by
    rcases not_rainbow_of_free' hfree hminus hδ hγ_box hsum_sub with h1 | h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
    · exact False.elim (hne_γδ h1.symm)
  have hc_not_main : c (γ - δ) ∉ diagColorSet c m n m := by
    rcases hc_or with h1 | h1
    · rw [h1]; exact hy.notMem_main
    · rw [h1]; exact hcδ
  have hhm : h ≠ m := by
    intro hEq
    exact hc_not_main (Finset.mem_image_of_mem c (hEq ▸ hminus_diag))
  have htm : t ≠ m := fun hEq ↦ hcδ (Finset.mem_image_of_mem c (hEq ▸ hδ_diag))
  have hh_nc : ¬ IsContributingDiag c m n h := by
    rintro ⟨z, hz⟩
    have hmem_h : c (γ - δ) ∈ diagColorSet c m n h := Finset.mem_image_of_mem c hminus_diag
    rcases hc_or with h1 | h1
    · rw [h1] at hmem_h
      exact hy.notMem_of_ne hfree hmn ⟨z, hz⟩ (by omega : h ≠ g) hmem_h
    · rw [h1] at hmem_h
      exact hx_contrib.notMem_of_ne hfree hmn ⟨z, hz⟩ hgm_x hmem_h
  exact ⟨Finset.mem_erase.mpr ⟨hhm, hh_icc'⟩, hh_nc, hgm_t⟩

/-- **Alternating Lemma**: if `c` is an exact, rainbow-free `(m + n + 1)`-coloring of `[m] × [n]`
(`3 ≤ m ≤ n`) and `c δ ∉ c(D_m)`, then
`|c([m] × [n]) \ c(D_m)| ≤ m + n - 1/2 - |𝔻_δ| / 3`. -/
theorem alternating_lem {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {δ : ℕ × ℕ} (hδ : δ ∈ Finset.gridBox m n) (hcδ : c δ ∉ diagColorSet c m n m) :
    ((gridColorSet c m n \ diagColorSet c m n m).card : ℝ) ≤
      (m : ℝ) + (n : ℝ) - 1 / 2 - ((diagAvoidsDelta m n δ).card : ℝ) / 3 := by
  classical
  let I := (Finset.Icc 1 (m + n - 1)).erase m
  let C := I.filter fun k ↦ IsContributingDiag c m n k
  let N := I.filter fun k ↦ ¬ IsContributingDiag c m n k
  have hm_mem : m ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hI_card : I.card = m + n - 2 := by
    rw [Finset.card_erase_of_mem hm_mem, Nat.card_Icc]
    omega
  have hCN_sum : C.card + N.card = m + n - 2 := by
    rw [← hI_card]
    exact Finset.card_filter_add_card_filter_not (fun k ↦ IsContributingDiag c m n k)
  have hS_le_C : (gridColorSet c m n \ diagColorSet c m n m).card ≤ C.card := by
    rw [gridColorSet_def, Finset.isExactColoring_iff.mp hexact]
    have hsub : Finset.Icc 1 (m + n + 1) \ diagColorSet c m n m ⊆
        C.biUnion fun j ↦ diagColorSet c m n j \ diagColorSet c m n m := by
      intro u hu
      obtain ⟨hu_icc, hu_not⟩ := Finset.mem_sdiff.mp hu
      rw [← Finset.isExactColoring_iff.mp hexact, Finset.mem_image] at hu_icc
      obtain ⟨p, hp, rfl⟩ := hu_icc
      obtain ⟨j, hj_I, hj_contrib⟩ := exists_isContributesColor_of_notMem_main hp hu_not
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_I, ⟨c p, hj_contrib⟩⟩,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj_contrib.2.2.1).1, hu_not⟩⟩
    calc (Finset.Icc 1 (m + n + 1) \ diagColorSet c m n m).card
        ≤ (C.biUnion fun j ↦ diagColorSet c m n j \ diagColorSet c m n m).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ C, (diagColorSet c m n j \ diagColorSet c m n m).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ C, 1 := Finset.sum_le_sum fun _ _ ↦ lem_one_distinct_color hfree hmn
      _ = C.card := by simp
  let D := diagAvoidsDelta m n δ
  let D_c := D.filter fun k ↦ IsContributingDiag c m n k
  let D_n := D.filter fun k ↦ ¬ IsContributingDiag c m n k
  have hD_sum : D_c.card + D_n.card = D.card :=
    Finset.card_filter_add_card_filter_not (fun k ↦ IsContributingDiag c m n k)
  have hDn_le_N : D_n.card ≤ N.card := by
    refine Finset.card_le_card fun k hk ↦ ?_
    obtain ⟨hkD, hknc⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(mem_diagAvoidsDelta_iff.mp hkD).1, hknc⟩
  have hD_bound : D.card ≤ 3 * N.card + 4 := by
    by_cases hle : D.card ≤ 3 * D_n.card
    · omega
    · obtain ⟨x, hx_I, hx_contrib⟩ := exists_isContributesColor_of_notMem_main hδ hcδ
      obtain ⟨ht_icc, hδ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ
      set t := m + δ.2 - δ.1
      have htm : t ≠ m := fun hEq ↦
        hcδ (Finset.mem_image_of_mem c (Finset.mem_gridDiag_iff.mpr ⟨hδ, by omega⟩))
      let G := D_c.filter fun g ↦ g ≠ x ∧ g + t - m ≠ x ∧ g + m - t ≠ x
      have hDc_le_G : D_c.card ≤ G.card + 3 := by
        have hsub : D_c \ G ⊆ ({x, x + m - t, x + t - m} : Finset ℕ) := by
          intro g hg
          obtain ⟨hg_Dc, hg_not⟩ := Finset.mem_sdiff.mp hg
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_erase.mp hx_I).2).1
          by_cases h1 : g = x
          · exact h1 ▸ Finset.mem_insert_self _ _
          · by_cases h2 : g + t - m = x
            · have heq : g = x + m - t := by omega
              exact Finset.mem_insert_of_mem (heq ▸ Finset.mem_insert_self _ _)
            · have h3 : g + m - t = x := by
                by_contra h3'
                exact hg_not (Finset.mem_filter.mpr ⟨hg_Dc, h1, h2, h3'⟩)
              have heq : g = x + t - m := by omega
              exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq))
        have hcard3 : ({x, x + m - t, x + t - m} : Finset ℕ).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ (Finset.card_singleton _).le)))
        have hG_sub : G ⊆ D_c := Finset.filter_subset _ D_c
        have hsdiff := Finset.card_sdiff_add_card_eq_card hG_sub
        have h1 := (Finset.card_le_card hsub).trans hcard3
        omega
      have hex_N : ∀ g ∈ G, ∃ h ∈ N, g + t = h + m ∨ g + m = h + t := by
        intro g hg
        obtain ⟨hg_Dc, hgx, hgt_x, hgm_x⟩ := Finset.mem_filter.mp hg
        obtain ⟨hg_D, y, hy⟩ := Finset.mem_filter.mp hg_Dc
        obtain ⟨_, hg_avoid⟩ := mem_diagAvoidsDelta_iff.mp hg_D
        obtain ⟨γ, hγ_diag, rfl⟩ := mem_diagColorSet_iff.mp (Finset.mem_sdiff.mp hy.2.2.1).1
        rcases hg_avoid γ hγ_diag with hplus | hminus
        · obtain ⟨hhI, hhnc, hgtm⟩ := alternating_noncontrib_of_add hmn hfree hδ hcδ hδ_diag
            hx_contrib hγ_diag hy hgx hgt_x hplus
          exact ⟨g + t - m, Finset.mem_filter.mpr ⟨hhI, hhnc⟩, Or.inl (by omega)⟩
        · obtain ⟨hhI, hhnc, hgmt⟩ := alternating_noncontrib_of_sub hmn hfree hδ hcδ hδ_diag
            hx_contrib hγ_diag hy hgx hgm_x hminus
          exact ⟨g + m - t, Finset.mem_filter.mpr ⟨hhI, hhnc⟩, Or.inr (by omega)⟩
      have hG_le_N : G.card ≤ 2 * N.card := by
        have hsub : G ⊆ N.biUnion fun h ↦ ({h + m - t, h + t - m} : Finset ℕ) := by
          intro g hg
          obtain ⟨h, hhN, hrel⟩ := hex_N g hg
          refine Finset.mem_biUnion.mpr ⟨h, hhN, ?_⟩
          rcases hrel with h1 | h1
          · exact Finset.mem_insert.mpr (Or.inl (by omega))
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega))
        calc G.card
            ≤ (N.biUnion fun h ↦ ({h + m - t, h + t - m} : Finset ℕ)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ h ∈ N, ({h + m - t, h + t - m} : Finset ℕ).card := Finset.card_biUnion_le
          _ ≤ ∑ _h ∈ N, 2 := Finset.sum_le_sum fun _ _ ↦
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)
          _ = 2 * N.card := by simp [mul_comm]
      omega
  have hC_real : ((gridColorSet c m n \ diagColorSet c m n m).card : ℝ) ≤
      (m : ℝ) + (n : ℝ) - 2 - (N.card : ℝ) := by
    have hnat : (gridColorSet c m n \ diagColorSet c m n m).card + N.card ≤ m + n - 2 := by omega
    have hle_mn : 2 ≤ m + n := by omega
    have hcast : (((gridColorSet c m n \ diagColorSet c m n m).card + N.card : ℕ) : ℝ) ≤
        ((m + n - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sub hle_mn, Nat.cast_add, Nat.cast_ofNat] at hcast
    linarith
  have hD_real : (D.card : ℝ) ≤ 3 * (N.card : ℝ) + 4 := by exact_mod_cast hD_bound
  linarith

/-- **Repaired Jump-Distance Lower Bound** (Proposition  under
`2 * δ.1 ≤ m` and `2 * δ.2 ≤ n`): in an exact, rainbow-free `(m + n + 1)`-coloring of `[m] × [n]`
(`3 ≤ m ≤ n`) with `c δ ∉ c(D_m)`, if `2 * δ.1 ≤ m` and `2 * δ.2 ≤ n`, then
`(2 * m + 2 * n + 9 - 6 * ⌊log₂ m + 1⌋) / 4 ≤ δ.1 + δ.2`, and in particular
`(4 * m + 9 - 6 * ⌊log₂ m + 1⌋) / 4 ≤ δ.1 + δ.2`. -/
theorem prop_upperleftlem_of_two_mul_le {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {δ : ℕ × ℕ} (hδ : δ ∈ Finset.gridBox m n) (hcδ : c δ ∉ diagColorSet c m n m)
    (h2m : 2 * δ.1 ≤ m) (h2n : 2 * δ.2 ≤ n) :
    (2 * (m : ℝ) + 2 * (n : ℝ) + 9 - 6 * (⌊Real.logb 2 m + 1⌋ : ℝ)) / 4 ≤
        (δ.1 : ℝ) + (δ.2 : ℝ) ∧
      (4 * (m : ℝ) + 9 - 6 * (⌊Real.logb 2 m + 1⌋ : ℝ)) / 4 ≤
        (δ.1 : ℝ) + (δ.2 : ℝ) := by
  let I := (Finset.Icc 1 (m + n - 1)).erase m
  have hm_mem : m ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hI_card : I.card = m + n - 2 := by
    rw [Finset.card_erase_of_mem hm_mem, Nat.card_Icc]
    omega
  have hsub : I \ diagAvoidsDelta m n δ ⊆
      Finset.Ico 1 (δ.1 + δ.2) ∪ Finset.Ico (m + n + 1 - (δ.1 + δ.2)) (m + n) := by
    intro g hg
    obtain ⟨hgI, hg_not⟩ := Finset.mem_sdiff.mp hg
    rw [mem_diagAvoidsDelta_iff, not_and] at hg_not
    have hg_ex := hg_not hgI
    push Not at hg_ex
    obtain ⟨γ, hγ_diag, hplus_not, hminus_not⟩ := hg_ex
    obtain ⟨hγ_box, hγ_eq⟩ := Finset.mem_gridDiag_iff.mp hγ_diag
    rcases Finset.mem_gridBox_iff.mp hγ_box with ⟨hγ1, hγm, hγ2, hγn⟩
    rcases Finset.mem_gridBox_iff.mp hδ with ⟨hδ1, hδm, hδ2, hδn⟩
    rw [Finset.mem_gridBox_iff] at hplus_not hminus_not
    change ¬ (1 ≤ γ.1 + δ.1 ∧ γ.1 + δ.1 ≤ m ∧ 1 ≤ γ.2 + δ.2 ∧ γ.2 + δ.2 ≤ n) at hplus_not
    change ¬ (1 ≤ γ.1 - δ.1 ∧ γ.1 - δ.1 ≤ m ∧ 1 ≤ γ.2 - δ.2 ∧ γ.2 - δ.2 ≤ n) at hminus_not
    have hp_or : m < γ.1 + δ.1 ∨ n < γ.2 + δ.2 := by omega
    have hm_or : γ.1 ≤ δ.1 ∨ γ.2 ≤ δ.2 := by omega
    have hg_icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hgI).2
    rcases hp_or with _ | _ <;> rcases hm_or with _ | _
    · omega
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hg_icc.1, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · omega
  have hcard_sdiff : (I \ diagAvoidsDelta m n δ).card ≤ 2 * (δ.1 + δ.2 - 1) := by
    calc (I \ diagAvoidsDelta m n δ).card
        ≤ (Finset.Ico 1 (δ.1 + δ.2) ∪
            Finset.Ico (m + n + 1 - (δ.1 + δ.2)) (m + n)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico 1 (δ.1 + δ.2)).card +
            (Finset.Ico (m + n + 1 - (δ.1 + δ.2)) (m + n)).card := Finset.card_union_le _ _
      _ = (δ.1 + δ.2 - 1) + (m + n - (m + n + 1 - (δ.1 + δ.2))) := by
          rw [Nat.card_Ico, Nat.card_Ico]
      _ = 2 * (δ.1 + δ.2 - 1) := by
          have h1 : 1 ≤ δ.1 := (Finset.mem_gridBox_iff.mp hδ).1
          omega
  have hD_sub : diagAvoidsDelta m n δ ⊆ I := Finset.filter_subset _ I
  have hsdiff_add := Finset.card_sdiff_add_card_eq_card hD_sub
  have h1_le : 1 ≤ δ.1 + δ.2 := by
    have := (Finset.mem_gridBox_iff.mp hδ).1
    omega
  have hD_real : (m : ℝ) + (n : ℝ) - 2 * (δ.1 : ℝ) - 2 * (δ.2 : ℝ) ≤
      ((diagAvoidsDelta m n δ).card : ℝ) := by
    have hnat : m + n ≤ (diagAvoidsDelta m n δ).card + 2 * (δ.1 + δ.2) := by omega
    have hcast : ((m + n : ℕ) : ℝ) ≤ (((diagAvoidsDelta m n δ).card + 2 * (δ.1 + δ.2) : ℕ) : ℝ) :=
      by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have halt := alternating_lem hm hmn hexact hfree hδ hcδ
  have hlog := (lem_s2 hmn hfree).1
  have hgrid_card : (gridColorSet c m n).card = m + n + 1 := by
    rw [gridColorSet_def, Finset.isExactColoring_iff.mp hexact, Nat.card_Icc]
    omega
  have hmain_sub : diagColorSet c m n m ⊆ gridColorSet c m n :=
    diagColorSet_subset_gridColorSet c m n m
  have hsdiff_card : (gridColorSet c m n \ diagColorSet c m n m).card =
      m + n + 1 - (diagColorSet c m n m).card := by
    rw [Finset.card_sdiff_of_subset hmain_sub, hgrid_card]
  have hmain_le : (diagColorSet c m n m).card ≤ m + n + 1 :=
    (Finset.card_le_card hmain_sub).trans_eq hgrid_card
  have hleft_real : (m : ℝ) + (n : ℝ) + 1 - (⌊Real.logb 2 m + 1⌋ : ℝ) ≤
      ((gridColorSet c m n \ diagColorSet c m n m).card : ℝ) := by
    rw [hsdiff_card]
    have hcast : ((m + n + 1 - (diagColorSet c m n m).card : ℕ) : ℝ) =
        (m : ℝ) + (n : ℝ) + 1 - ((diagColorSet c m n m).card : ℝ) := by
      rw [Nat.cast_sub hmain_le, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  exact ⟨by linarith, by linarith⟩

/-- **Jump-with-`α` Uniqueness Lemma**: if `α ∈ D_a`, `β ∈ D_b`, `δ ∈ D_t` satisfy `α + δ = β`
with `c α, c β ∉ c(D_m)` and `c α ≠ c β`, then any `γ ∈ D_g` (`c γ ∉ c(D_m) ∪ {c α, c β}`) and
`ζ ∈ D_z` (`z ∈ {a, b, t, m, g}`) with `α + ζ = γ` must satisfy `z = a`, `m < 2 * a`, and
`g = 2 * a - m`. -/
theorem lem_jump_with_alpha_eq {c : ℕ × ℕ → ℕ} {m n a b t g z : ℕ}
    (hmn : m ≤ n) (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ γ ζ : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hδ : δ ∈ Finset.gridDiag m n t) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β)
    (hγ : γ ∈ Finset.gridDiag m n g) (hζ : ζ ∈ Finset.gridDiag m n z)
    (hsum' : α + ζ = γ)
    (hcγ : c γ ∉ diagColorSet c m n m) (hcγα : c γ ≠ c α) (hcγβ : c γ ≠ c β)
    (hz : z ∈ ({a, b, t, m, g} : Finset ℕ)) :
    z = a ∧ m < 2 * a ∧ g = 2 * a - m := by
  have hα_box : α ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hα).1
  have hβ_box : β ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hβ).1
  have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ).1
  have hζ_box : ζ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hζ).1
  have ham : a ≠ m := by
    rintro rfl
    exact hcα (Finset.mem_image_of_mem c hα)
  obtain ⟨hmt, hβ_mem⟩ := Finset.gridDiag_add_mem hα hδ (hsum ▸ hβ_box)
  have hb_eq : b = a + t - m := by
    have e1 := (Finset.mem_gridDiag_iff.mp hβ).2
    have e2 := (Finset.mem_gridDiag_iff.mp (hsum ▸ hβ_mem)).2
    omega
  obtain ⟨hmz, hγ_mem⟩ := Finset.gridDiag_add_mem hα hζ (hsum' ▸ hγ_box)
  have hg_eq : g = a + z - m := by
    have e1 := (Finset.mem_gridDiag_iff.mp hγ).2
    have e2 := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hγ_mem)).2
    omega
  have hcζ_or : c ζ = c α ∨ c ζ = c γ := by
    rcases not_rainbow_of_free' hfree hα_box hζ_box hγ_box hsum' with h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact False.elim (hcγα h1.symm)
    · exact Or.inr h1
  have hcζ_not_main : c ζ ∉ diagColorSet c m n m := by
    rcases hcζ_or with h1 | h1
    · rw [h1]; exact hcα
    · rw [h1]; exact hcγ
  have hzm : z ≠ m := by
    rintro rfl
    exact hcζ_not_main (Finset.mem_image_of_mem c hζ)
  have hzg : z ≠ g := by omega
  have hzb : z ≠ b := by
    intro hEq
    have hle := lem_one_distinct_color (x := b) hfree hmn
    have h1 : c ζ ∈ diagColorSet c m n b \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c (hEq ▸ hζ), hcζ_not_main⟩
    have h2 : c β ∈ diagColorSet c m n b \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hβ, hcβ⟩
    have hEq' := Finset.card_le_one.mp hle (c ζ) h1 (c β) h2
    rcases hcζ_or with h1' | h1'
    · exact hne (h1'.symm.trans hEq')
    · exact hcγβ (h1'.symm.trans hEq')
  have hzt : z ≠ t := by
    rintro rfl
    have hgb : g = b := by omega
    have hle := lem_one_distinct_color (x := b) hfree hmn
    have h1 : c γ ∈ diagColorSet c m n b \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c (hgb ▸ hγ), hcγ⟩
    have h2 : c β ∈ diagColorSet c m n b \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hβ, hcβ⟩
    exact hcγβ (Finset.card_le_one.mp hle (c γ) h1 (c β) h2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, by omega, by omega⟩
  · exact False.elim (hzb rfl)
  · exact False.elim (hzt rfl)
  · exact False.elim (hzm rfl)
  · exact False.elim (hzg rfl)

/-- **Jump-with-`α` Uniqueness Corollary**: at most one diagonal `D_g` contains an element `γ`
with `c γ ∉ c(D_m) ∪ {c α, c β}` reachable from `α` via `ζ ∈ D_z` for `z ∈ {a, b, t, m, g}`. -/
theorem lem_jump_with_alpha {c : ℕ × ℕ → ℕ} {m n a b t : ℕ}
    (hmn : m ≤ n) (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hδ : δ ∈ Finset.gridDiag m n t) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) :
    Set.Subsingleton {g : ℕ | ∃ γ ∈ Finset.gridDiag m n g,
      c γ ∉ diagColorSet c m n m ∧ c γ ≠ c α ∧ c γ ≠ c β ∧
      ∃ z ∈ ({a, b, t, m, g} : Finset ℕ), ∃ ζ ∈ Finset.gridDiag m n z, α + ζ = γ} := by
  rintro g₁ ⟨γ₁, hγ₁, hcγ₁, hcγ₁α, hcγ₁β, z₁, hz₁, ζ₁, hζ₁, hsum₁⟩
    g₂ ⟨γ₂, hγ₂, hcγ₂, hcγ₂α, hcγ₂β, z₂, hz₂, ζ₂, hζ₂, hsum₂⟩
  have e1 := (lem_jump_with_alpha_eq hmn hfree hα hβ hδ hsum hcα hcβ hne
    hγ₁ hζ₁ hsum₁ hcγ₁ hcγ₁α hcγ₁β hz₁).2.2
  have e2 := (lem_jump_with_alpha_eq hmn hfree hα hβ hδ hsum hcα hcβ hne
    hγ₂ hζ₂ hsum₂ hcγ₂ hcγ₂α hcγ₂β hz₂).2.2
  exact e1.trans e2.symm

/-- **Jump-with-`β` Uniqueness Lemma**: if `α ∈ D_a`, `β ∈ D_b`, `δ ∈ D_t` satisfy `α + δ = β`
with `c α, c β ∉ c(D_m)` and `c α ≠ c β`, then any `γ ∈ D_g` (`c γ ∉ c(D_m) ∪ {c α, c β}`) and
`ζ ∈ D_z` (`z ∈ {a, b, t, m, g}`) with `γ + ζ = β` must satisfy `z = g`, `m < 2 * g`, and
`2 * g = b + m`. -/
theorem lem_jump_with_beta_eq {c : ℕ × ℕ → ℕ} {m n a b t g z : ℕ}
    (hmn : m ≤ n) (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ γ ζ : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hδ : δ ∈ Finset.gridDiag m n t) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β)
    (hγ : γ ∈ Finset.gridDiag m n g) (hζ : ζ ∈ Finset.gridDiag m n z)
    (hsum' : γ + ζ = β)
    (hcγ : c γ ∉ diagColorSet c m n m) (hcγα : c γ ≠ c α) (hcγβ : c γ ≠ c β)
    (hz : z ∈ ({a, b, t, m, g} : Finset ℕ)) :
    z = g ∧ m < 2 * g ∧ 2 * g = b + m := by
  have hα_box : α ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hα).1
  have hβ_box : β ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hβ).1
  have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ).1
  have hζ_box : ζ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hζ).1
  have hgm : g ≠ m := by
    rintro rfl
    exact hcγ (Finset.mem_image_of_mem c hγ)
  obtain ⟨hmt, hβ_mem⟩ := Finset.gridDiag_add_mem hα hδ (hsum ▸ hβ_box)
  have hb_eq1 : b = a + t - m := by
    have e1 := (Finset.mem_gridDiag_iff.mp hβ).2
    have e2 := (Finset.mem_gridDiag_iff.mp (hsum ▸ hβ_mem)).2
    omega
  obtain ⟨hmz, hβ_mem'⟩ := Finset.gridDiag_add_mem hγ hζ (hsum' ▸ hβ_box)
  have hb_eq2 : b = g + z - m := by
    have e1 := (Finset.mem_gridDiag_iff.mp hβ).2
    have e2 := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hβ_mem')).2
    omega
  have hcζ_or : c ζ = c γ ∨ c ζ = c β := by
    rcases not_rainbow_of_free' hfree hγ_box hζ_box hβ_box hsum' with h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact False.elim (hcγβ h1)
    · exact Or.inr h1
  have hcζ_not_main : c ζ ∉ diagColorSet c m n m := by
    rcases hcζ_or with h1 | h1
    · rw [h1]; exact hcγ
    · rw [h1]; exact hcβ
  have hzm : z ≠ m := by
    rintro rfl
    exact hcζ_not_main (Finset.mem_image_of_mem c hζ)
  have hzb : z ≠ b := by omega
  have hza : z ≠ a := by
    intro hEq
    have hle := lem_one_distinct_color (x := a) hfree hmn
    have h1 : c ζ ∈ diagColorSet c m n a \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c (hEq ▸ hζ), hcζ_not_main⟩
    have h2 : c α ∈ diagColorSet c m n a \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα, hcα⟩
    have hEq' := Finset.card_le_one.mp hle (c ζ) h1 (c α) h2
    rcases hcζ_or with h1' | h1'
    · exact hcγα (h1'.symm.trans hEq')
    · exact hne (hEq'.symm.trans h1')
  have hzt : z ≠ t := by
    rintro rfl
    have hga : g = a := by omega
    have hle := lem_one_distinct_color (x := a) hfree hmn
    have h1 : c γ ∈ diagColorSet c m n a \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c (hga ▸ hγ), hcγ⟩
    have h2 : c α ∈ diagColorSet c m n a \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα, hcα⟩
    exact hcγα (Finset.card_le_one.mp hle (c γ) h1 (c α) h2)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hza rfl)
  · exact False.elim (hzb rfl)
  · exact False.elim (hzt rfl)
  · exact False.elim (hzm rfl)
  · exact ⟨rfl, by omega, by omega⟩

/-- **Jump-with-`β` Uniqueness Corollary**: at most one diagonal `D_g` contains an element `γ`
with `c γ ∉ c(D_m) ∪ {c α, c β}` jumping to `β` via `ζ ∈ D_z` for `z ∈ {a, b, t, m, g}`. -/
theorem lem_jump_with_beta {c : ℕ × ℕ → ℕ} {m n a b t : ℕ}
    (hmn : m ≤ n) (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ : ℕ × ℕ}
    (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hδ : δ ∈ Finset.gridDiag m n t) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) :
    Set.Subsingleton {g : ℕ | ∃ γ ∈ Finset.gridDiag m n g,
      c γ ∉ diagColorSet c m n m ∧ c γ ≠ c α ∧ c γ ≠ c β ∧
      ∃ z ∈ ({a, b, t, m, g} : Finset ℕ), ∃ ζ ∈ Finset.gridDiag m n z, γ + ζ = β} := by
  rintro g₁ ⟨γ₁, hγ₁, hcγ₁, hcγ₁α, hcγ₁β, z₁, hz₁, ζ₁, hζ₁, hsum₁⟩
    g₂ ⟨γ₂, hγ₂, hcγ₂, hcγ₂α, hcγ₂β, z₂, hz₂, ζ₂, hζ₂, hsum₂⟩
  have e1 := (lem_jump_with_beta_eq hmn hfree hα hβ hδ hsum hcα hcβ hne
    hγ₁ hζ₁ hsum₁ hcγ₁ hcγ₁α hcγ₁β hz₁).2.2
  have e2 := (lem_jump_with_beta_eq hmn hfree hα hβ hδ hsum hcα hcβ hne
    hγ₂ hζ₂ hsum₂ hcγ₂ hcγ₂α hcγ₂β hz₂).2.2
  omega

/-- Least-index diagonal representatives `G` of distinct non-main color palettes in `S'`. -/
def diagRepresentatives (c : ℕ × ℕ → ℕ) (m n : ℕ) (S' : Finset ℕ) : Finset ℕ :=
  S'.filter fun x ↦ ∀ y ∈ S',
    diagColorSet c m n x \ diagColorSet c m n m =
      diagColorSet c m n y \ diagColorSet c m n m → x ≤ y

/-- Definitional equality for `diagRepresentatives`. -/
theorem diagRepresentatives_def (c : ℕ × ℕ → ℕ) (m n : ℕ) (S' : Finset ℕ) :
    diagRepresentatives c m n S' = S'.filter fun x ↦ ∀ y ∈ S',
      diagColorSet c m n x \ diagColorSet c m n m =
        diagColorSet c m n y \ diagColorSet c m n m → x ≤ y :=
  rfl

/-- Membership characterization for `diagRepresentatives`. -/
@[simp, grind =]
theorem mem_diagRepresentatives_iff {c : ℕ × ℕ → ℕ} {m n x : ℕ} {S' : Finset ℕ} :
    x ∈ diagRepresentatives c m n S' ↔ x ∈ S' ∧ ∀ y ∈ S',
      diagColorSet c m n x \ diagColorSet c m n m =
        diagColorSet c m n y \ diagColorSet c m n m → x ≤ y :=
  Finset.mem_filter

/-- Every diagonal `s ∈ S'` shares its non-main color palette with a representative in
`diagRepresentatives c m n S'`. -/
theorem exists_mem_diagRepresentatives {c : ℕ × ℕ → ℕ} {m n s : ℕ} {S' : Finset ℕ}
    (hs : s ∈ S') :
    ∃ g ∈ diagRepresentatives c m n S',
      diagColorSet c m n s \ diagColorSet c m n m =
        diagColorSet c m n g \ diagColorSet c m n m := by
  classical
  let M := S'.filter fun y ↦
    diagColorSet c m n y \ diagColorSet c m n m =
      diagColorSet c m n s \ diagColorSet c m n m
  have hM_ne : M.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
  let g := M.min' hM_ne
  have hg_mem := Finset.mem_filter.mp (Finset.min'_mem M hM_ne)
  refine ⟨g, mem_diagRepresentatives_iff.mpr ⟨hg_mem.1, fun y hy hEq ↦ ?_⟩, hg_mem.2.symm⟩
  exact Finset.min'_le M y (Finset.mem_filter.mpr ⟨hy, hEq.symm.trans hg_mem.2⟩)

/-- **Set-`G` Lemma**: for least-index color representatives `G = diagRepresentatives c m n S'`,
any jump `α + ζ_i = γ_i` or `γ_i + ζ_i = β` from/to `γ_i ∈ D_{g_i}` (`g_i ∈ G`) has
`z_i ∉ G \ {g_i}` and assigns distinct diagonal indices `z_i ≠ z_j` for distinct `g_i ≠ g_j`
in `G`. -/
theorem lem_G {c : ℕ × ℕ → ℕ} {m n a b : ℕ} (hmn : m ≤ n)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β : ℕ × ℕ} (hα : α ∈ Finset.gridDiag m n a) (hβ : β ∈ Finset.gridDiag m n b)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) {S' : Finset ℕ}
    (hS' : ∀ x ∈ S', (diagColorSet c m n x \
      (diagColorSet c m n m ∪ diagColorSet c m n a ∪ diagColorSet c m n b)).Nonempty) :
    let G := diagRepresentatives c m n S'
    (∀ g ∈ G, ∀ γ ∈ Finset.gridDiag m n g,
      c γ ∉ diagColorSet c m n m → c γ ≠ c α → c γ ≠ c β →
      ∀ z, ∀ ζ ∈ Finset.gridDiag m n z,
      (α + ζ = γ ∨ γ + ζ = β) → z ∉ G.erase g) ∧
    (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ →
      ∀ γ₁ ∈ Finset.gridDiag m n g₁, ∀ γ₂ ∈ Finset.gridDiag m n g₂,
      c γ₁ ∉ diagColorSet c m n m → c γ₂ ∉ diagColorSet c m n m →
      ∀ z₁ z₂, ∀ ζ₁ ∈ Finset.gridDiag m n z₁, ∀ ζ₂ ∈ Finset.gridDiag m n z₂,
      (α + ζ₁ = γ₁ ∨ γ₁ + ζ₁ = β) → (α + ζ₂ = γ₂ ∨ γ₂ + ζ₂ = β) → z₁ ≠ z₂) := by
  intro G
  have hα_box : α ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hα).1
  have hβ_box : β ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hβ).1
  have hG_col_ne : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ →
      ∀ γ₁ ∈ Finset.gridDiag m n g₁, ∀ γ₂ ∈ Finset.gridDiag m n g₂,
      c γ₁ ∉ diagColorSet c m n m → c γ₂ ∉ diagColorSet c m n m → c γ₁ ≠ c γ₂ := by
    intro g₁ hg₁ g₂ hg₂ hne_g γ₁ hγ₁ γ₂ hγ₂ hcγ₁ hcγ₂ hEq
    obtain ⟨hg₁S, hg₁_min⟩ := mem_diagRepresentatives_iff.mp hg₁
    obtain ⟨hg₂S, hg₂_min⟩ := mem_diagRepresentatives_iff.mp hg₂
    have hset_eq : diagColorSet c m n g₁ \ diagColorSet c m n m =
        diagColorSet c m n g₂ \ diagColorSet c m n m := by
      ext u
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hu1, hum⟩
        have h1 := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) u
          (Finset.mem_sdiff.mpr ⟨hu1, hum⟩) (c γ₁)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hγ₁, hcγ₁⟩)
        rw [h1, hEq]
        exact ⟨Finset.mem_image_of_mem c hγ₂, hcγ₂⟩
      · rintro ⟨hu2, hum⟩
        have h2 := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) u
          (Finset.mem_sdiff.mpr ⟨hu2, hum⟩) (c γ₂)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hγ₂, hcγ₂⟩)
        rw [h2, ← hEq]
        exact ⟨Finset.mem_image_of_mem c hγ₁, hcγ₁⟩
    exact hne_g (le_antisymm (hg₁_min g₂ hg₂S hset_eq) (hg₂_min g₁ hg₁S hset_eq.symm))
  have hG_not_αβ : ∀ g ∈ G, ∀ γ ∈ Finset.gridDiag m n g,
      c γ ∉ diagColorSet c m n m → c γ ≠ c α ∧ c γ ≠ c β := by
    intro g hg γ hγ hcγ
    have hgS := (mem_diagRepresentatives_iff.mp hg).1
    obtain ⟨u, hu⟩ := hS' g hgS
    simp only [Finset.mem_sdiff, Finset.mem_union] at hu
    have hu_eq : u = c γ := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) u
      (Finset.mem_sdiff.mpr ⟨hu.1, fun h ↦ hu.2 (Or.inl (Or.inl h))⟩) (c γ)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hγ, hcγ⟩)
    rw [hu_eq] at hu
    exact ⟨fun h ↦ hu.2 (Or.inl (Or.inr (h ▸ Finset.mem_image_of_mem c hα))),
      fun h ↦ hu.2 (Or.inr (h ▸ Finset.mem_image_of_mem c hβ))⟩
  refine ⟨?_, ?_⟩
  · intro g hg γ hγ hcγ hcγα hcγβ z ζ hζ hrel hz_mem
    obtain ⟨hzg, hzG⟩ := Finset.mem_erase.mp hz_mem
    have hζ_box : ζ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hζ).1
    have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ).1
    have hcζ_not_main : c ζ ∉ diagColorSet c m n m := by
      rcases hrel with hsum | hsum
      · rcases not_rainbow_of_free' hfree hα_box hζ_box hγ_box hsum with h | h | h
        · rw [← h]; exact hcα
        · exact False.elim (hcγα h.symm)
        · rw [h]; exact hcγ
      · rcases not_rainbow_of_free' hfree hγ_box hζ_box hβ_box hsum with h | h | h
        · rw [← h]; exact hcγ
        · exact False.elim (hcγβ h)
        · rw [h]; exact hcβ
    have hcol_ne := hG_col_ne z hzG g hg hzg ζ hζ γ hγ hcζ_not_main hcγ
    rcases hrel with hsum | hsum
    · rcases not_rainbow_of_free' hfree hα_box hζ_box hγ_box hsum with h | h | h
      · exact (hG_not_αβ z hzG ζ hζ hcζ_not_main).1 h.symm
      · exact hcγα h.symm
      · exact hcol_ne h
    · rcases not_rainbow_of_free' hfree hγ_box hζ_box hβ_box hsum with h | h | h
      · exact hcol_ne h.symm
      · exact hcγβ h
      · exact (hG_not_αβ z hzG ζ hζ hcζ_not_main).2 h
  · intro g₁ hg₁ g₂ hg₂ hne_g γ₁ hγ₁ γ₂ hγ₂ hcγ₁ hcγ₂ z₁ z₂ ζ₁ hζ₁ ζ₂ hζ₂ hrel₁ hrel₂ hEq
    subst hEq
    have hζ₁_box : ζ₁ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hζ₁).1
    have hζ₂_box : ζ₂ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hζ₂).1
    have hγ₁_box : γ₁ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ₁).1
    have hγ₂_box : γ₂ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ₂).1
    obtain ⟨hcγ₁α, hcγ₁β⟩ := hG_not_αβ g₁ hg₁ γ₁ hγ₁ hcγ₁
    obtain ⟨hcγ₂α, hcγ₂β⟩ := hG_not_αβ g₂ hg₂ γ₂ hγ₂ hcγ₂
    have hcol₁₂ := hG_col_ne g₁ hg₁ g₂ hg₂ hne_g γ₁ hγ₁ γ₂ hγ₂ hcγ₁ hcγ₂
    rcases hrel₁ with hsum₁ | hsum₁ <;> rcases hrel₂ with hsum₂ | hsum₂
    · obtain ⟨_, m₁⟩ := Finset.gridDiag_add_mem hα hζ₁ (hsum₁ ▸ hγ₁_box)
      obtain ⟨_, m₂⟩ := Finset.gridDiag_add_mem hα hζ₂ (hsum₂ ▸ hγ₂_box)
      have e1 := (Finset.mem_gridDiag_iff.mp hγ₁).2
      have e1' := (Finset.mem_gridDiag_iff.mp (hsum₁ ▸ m₁)).2
      have e2 := (Finset.mem_gridDiag_iff.mp hγ₂).2
      have e2' := (Finset.mem_gridDiag_iff.mp (hsum₂ ▸ m₂)).2
      exact hne_g (by omega)
    · have hcζ₁_or : c ζ₁ = c α ∨ c ζ₁ = c γ₁ := by
        rcases not_rainbow_of_free' hfree hα_box hζ₁_box hγ₁_box hsum₁ with h | h | h
        · exact Or.inl h.symm
        · exact False.elim (hcγ₁α h.symm)
        · exact Or.inr h
      have hcζ₂_or : c ζ₂ = c γ₂ ∨ c ζ₂ = c β := by
        rcases not_rainbow_of_free' hfree hγ₂_box hζ₂_box hβ_box hsum₂ with h | h | h
        · exact Or.inl h.symm
        · exact False.elim (hcγ₂β h)
        · exact Or.inr h
      have hcζ₁_nm : c ζ₁ ∉ diagColorSet c m n m := by
        rcases hcζ₁_or with h | h <;> rw [h] <;> assumption
      have hcζ₂_nm : c ζ₂ ∉ diagColorSet c m n m := by
        rcases hcζ₂_or with h | h <;> rw [h] <;> assumption
      have hEq_c : c ζ₁ = c ζ₂ := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
        (c ζ₁) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζ₁, hcζ₁_nm⟩)
        (c ζ₂) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζ₂, hcζ₂_nm⟩)
      rcases hcζ₁_or with h1 | h1 <;> rcases hcζ₂_or with h2 | h2
      · exact hcγ₂α (h2.symm.trans (hEq_c.symm.trans h1))
      · exact hne (h1.symm.trans (hEq_c.trans h2))
      · exact hcol₁₂ (h1.symm.trans (hEq_c.trans h2))
      · exact hcγ₁β (h1.symm.trans (hEq_c.trans h2))
    · have hcζ₁_or : c ζ₁ = c γ₁ ∨ c ζ₁ = c β := by
        rcases not_rainbow_of_free' hfree hγ₁_box hζ₁_box hβ_box hsum₁ with h | h | h
        · exact Or.inl h.symm
        · exact False.elim (hcγ₁β h)
        · exact Or.inr h
      have hcζ₂_or : c ζ₂ = c α ∨ c ζ₂ = c γ₂ := by
        rcases not_rainbow_of_free' hfree hα_box hζ₂_box hγ₂_box hsum₂ with h | h | h
        · exact Or.inl h.symm
        · exact False.elim (hcγ₂α h.symm)
        · exact Or.inr h
      have hcζ₁_nm : c ζ₁ ∉ diagColorSet c m n m := by
        rcases hcζ₁_or with h | h <;> rw [h] <;> assumption
      have hcζ₂_nm : c ζ₂ ∉ diagColorSet c m n m := by
        rcases hcζ₂_or with h | h <;> rw [h] <;> assumption
      have hEq_c : c ζ₁ = c ζ₂ := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
        (c ζ₁) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζ₁, hcζ₁_nm⟩)
        (c ζ₂) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζ₂, hcζ₂_nm⟩)
      rcases hcζ₁_or with h1 | h1 <;> rcases hcζ₂_or with h2 | h2
      · exact hcγ₁α (h1.symm.trans (hEq_c.trans h2))
      · exact hcol₁₂ (h1.symm.trans (hEq_c.trans h2))
      · exact hne (h2.symm.trans (hEq_c.symm.trans h1))
      · exact hcγ₂β (h2.symm.trans (hEq_c.symm.trans h1))
    · obtain ⟨_, m₁⟩ := Finset.gridDiag_add_mem hγ₁ hζ₁ (hsum₁ ▸ hβ_box)
      obtain ⟨_, m₂⟩ := Finset.gridDiag_add_mem hγ₂ hζ₂ (hsum₂ ▸ hβ_box)
      have e1 := (Finset.mem_gridDiag_iff.mp hβ).2
      have e1' := (Finset.mem_gridDiag_iff.mp (hsum₁ ▸ m₁)).2
      have e2' := (Finset.mem_gridDiag_iff.mp (hsum₂ ▸ m₂)).2
      exact hne_g (by omega)

end JumpBounds

end Papers.arxiv_2301_10349

end
