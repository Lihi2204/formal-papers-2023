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

public import Papers.arxiv_2301_10349.Preliminaries

import Mathlib.Tactic.Linarith

/-!
# Three Main-Diagonal Colors in $[m] \times [n]$

This module formalizes the analysis of exact rainbow-free $(m + n + 1)$-colorings of
$[m] \times [n]$ ($3 \le m \le n$) having $|c(D_m)| = 3$:

1. **Every off-diagonal contributes** (`isContributingDiag_of_card_main_eq_three`,
   `lem_eachdiagcontributes`): each off-diagonal $D_k$ ($k \ne m$) contributes a unique color
   appearing nowhere outside $D_k$ in $[m] \times [n]$.
2. **No jumps between distinctly colored non-main elements** (`lem_3colornojumps`): eliminates
   all jumps $\alpha \to \beta$ with $c(\alpha), c(\beta) \notin c(D_m)$ and $c(\alpha) \ne
   c(\beta)$.
3. **Sub-$(s_3, s_3)$ block and impossibility of $|c(D_m)| \le 3$** (`lem_s3block`,
   `isVertPair_or_isHorizPair_of_no_jumps`, `thm_main3colors`): proves $c(i, j) \in c(D_m)$ for
   all $i, j < s_3$ and constructs a contributing disjoint corner contradicting
   `lem_hor_vert_pairs`.

## Main declarations

- `isContributingDiag_of_card_main_eq_three`, `lem_eachdiagcontributes`.
- `lem_3colornojumps`, `lem_s3block`, `isVertPair_or_isHorizPair_of_no_jumps`, `thm_main3colors`.

## Source correspondence

Corresponds to Section  of
`FinalDraftJan2023_2.tex`.

## Formalization Notes

None in this section; `thm_main3colors` applies `lem_hor_vert_pairs` with explicit color
disjointness across distinct contributing off-diagonal intervals.
-/

@[expose] public section

namespace Papers.arxiv_2301_10349

section ThreeColorsMainDiag

private theorem not_rainbow_of_free {m n : ℕ} {c : ℕ × ℕ → ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {x y z : ℕ × ℕ} (hx : x ∈ Finset.gridBox m n) (hy : y ∈ Finset.gridBox m n)
    (hz : z ∈ Finset.gridBox m n) (hsum : x + y = z) :
    c x = c y ∨ c x = c z ∨ c y = c z := by
  rw [Finset.isRainbowAddFree_iff] at hfree
  by_contra! hne
  exact hfree x hx y hy z hz ⟨hsum, hne.1, hne.2.1, hne.2.2⟩

private theorem exists_point_of_isContributingDiag {c : ℕ × ℕ → ℕ} {m n k : ℕ}
    (h : IsContributingDiag c m n k) :
    ∃ p ∈ Finset.gridDiag m n k, c p ∉ diagColorSet c m n m := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨p, hp, rfl⟩ := mem_diagColorSet_iff.mp (Finset.mem_sdiff.mp hx.2.2.1).1
  exact ⟨p, hp, hx.notMem_main⟩

/-- When `|c(D_m)| = 3` in an exact rainbow-free `(m + n + 1)`-coloring (`3 ≤ m ≤ n`), every
off-diagonal `D_k` (`k ≠ m`) is a contributing diagonal. -/
theorem isContributingDiag_of_card_main_eq_three {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (h3 : (diagColorSet c m n m).card = 3)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (m + n - 1)) (hkm : k ≠ m) :
    IsContributingDiag c m n k := by
  by_contra hnc
  have hle := lem_ell_minus_three hm hmn hexact hfree
  rw [h3] at hle
  have hpos : 0 < ((Finset.Icc 1 (m + n - 1)).filter
      fun j ↦ j ≠ m ∧ ¬ IsContributingDiag c m n j).card :=
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hkm, hnc⟩⟩
  omega

/-- **Every Off-Diagonal Contributes Lemma**: if `c` is an exact, rainbow-free
`(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`) with `|c(D_m)| = 3`, then each off-diagonal
`D_k` contributes a unique color `x`, and `x` does not appear anywhere in `[m] × [n] \ D_k`. -/
theorem lem_eachdiagcontributes {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (h3 : (diagColorSet c m n m).card = 3)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (m + n - 1)) (hkm : k ≠ m) :
    ∃! x, IsContributesColor c m n k x ∧
      ∀ p ∈ Finset.gridBox m n \ Finset.gridDiag m n k, c p ≠ x := by
  obtain ⟨x, hx⟩ := isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3 hk hkm
  refine ⟨x, ⟨hx, fun p hp hcp ↦ ?_⟩, fun y hy ↦ hy.1.eq_of_diag hfree hmn hx⟩
  obtain ⟨hp_box, hp_not_k⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hi_icc, hp_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hp_box
  have hik : m + p.2 - p.1 ≠ k := fun h ↦ hp_not_k (h ▸ hp_diag)
  by_cases him : m + p.2 - p.1 = m
  · have hp_m : p ∈ Finset.gridDiag m n m := Finset.mem_gridDiag_iff.mpr ⟨hp_box, by omega⟩
    exact hx.notMem_main (hcp ▸ Finset.mem_image_of_mem c hp_m)
  · exact hx.notMem_of_ne hfree hmn
      (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3 hi_icc him) hik
      (hcp ▸ Finset.mem_image_of_mem c hp_diag)

private theorem c_mem_of_card_main_eq_three {c : ℕ × ℕ → ℕ} {m n k : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (h3 : (diagColorSet c m n m).card = 3)
    {p : ℕ × ℕ} (hp : p ∈ Finset.gridDiag m n k) (hcp : c p ∉ diagColorSet c m n m) :
    IsContributesColor c m n k (c p) ∧
      ∀ q ∈ Finset.gridBox m n \ Finset.gridDiag m n k, c q ≠ c p := by
  obtain ⟨hp_box, hp_eq⟩ := Finset.mem_gridDiag_iff.mp hp
  rcases Finset.mem_gridBox_iff.mp hp_box with ⟨hp1, hpm, hp2, hpn⟩
  have hk_icc : k ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hkm : k ≠ m := by
    rintro rfl
    exact hcp (Finset.mem_image_of_mem c hp)
  obtain ⟨x, ⟨hx, hx_out⟩, _⟩ := lem_eachdiagcontributes hm hmn hexact hfree h3 hk_icc hkm
  have hpx_sdiff : c p ∈ diagColorSet c m n k \ diagColorSet c m n m :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hp, hcp⟩
  have hEq : c p = x :=
    Finset.card_le_one.mp (lem_one_distinct_color hfree hmn) (c p) hpx_sdiff x hx.2.2.1
  exact hEq ▸ ⟨hx, hx_out⟩

private theorem notMem_diag_of_ne {m n a b : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ Finset.gridDiag m n a) (hab : a ≠ b) : p ∉ Finset.gridDiag m n b := by
  intro hb
  have h1 := (Finset.mem_gridDiag_iff.mp hp).2
  have h2 := (Finset.mem_gridDiag_iff.mp hb).2
  omega

private theorem c_diag_lt_s3_aux {c : ℕ × ℕ → ℕ} {m n g : ℕ}
    (hmn : m ≤ n) (h3 : (diagColorSet c m n m).card = 3)
    (hg1 : 1 ≤ g) (hgs3 : g < mainFirstIndex c m 3) :
    c (g, g) ∈ diagColorSet c m n m ∧
      c (g, g) ≠ c (mainFirstIndex c m 3, mainFirstIndex c m 3) := by
  have hs3_le : mainFirstIndex c m 3 ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 3) (by omega))).2
  have hck_mem : c (g, g) ∈ ({c (mainFirstIndex c m 1, mainFirstIndex c m 1),
      c (mainFirstIndex c m 2, mainFirstIndex c m 2)} : Finset ℕ) := by
    have hmem := c_diag_mem_of_lt_mainFirstIndex
      (Finset.mem_Icc.mpr ⟨hg1, by omega⟩) hgs3
    have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    rw [hIcc, Finset.image_insert, Finset.image_singleton] at hmem
    exact hmem
  refine ⟨Finset.mem_image_of_mem c ((Finset.mem_gridDiag_main_iff hmn).mpr
    ⟨g, Finset.mem_Icc.mpr ⟨hg1, by omega⟩, rfl⟩), ?_⟩
  rcases Finset.mem_insert.mp hck_mem with hk1 | hk2
  · rw [hk1]
    exact c_mainFirstIndex_ne c hmn (by decide : 1 ≤ 1) (by omega)
      (by decide : 1 ≤ 3) (by omega) (by decide : 1 ≠ 3)
  · rw [Finset.mem_singleton.mp hk2]
    exact c_mainFirstIndex_ne c hmn (by decide : 1 ≤ 2) (by omega)
      (by decide : 1 ≤ 3) (by omega) (by decide : 2 ≠ 3)

private theorem lem_3colornojumps_up_one_two {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (h3 : (diagColorSet c m n m).card = 3)
    {β : ℕ × ℕ} (hβ : β ∈ Finset.gridDiag m n (m + 2))
    (hjump : IsJump (1, 2) β)
    (hc12 : c (1, 2) ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m) :
    False := by
  have h12_box : (1, 2) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have h12_diag : (1, 2) ∈ Finset.gridDiag m n (m + 1) :=
    Finset.mem_gridDiag_iff.mpr ⟨h12_box, by dsimp; omega⟩
  have hβ_box : β ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hβ).1
  obtain ⟨_, hβ_eq⟩ := Finset.mem_gridDiag_iff.mp hβ
  rcases Finset.mem_gridBox_iff.mp hβ_box with ⟨hb1, hbm, hb2, hbn⟩
  rw [isJump_iff] at hjump
  have hb1_2 : 2 ≤ β.1 := hjump.1
  have hb2_4 : 4 ≤ β.2 := by dsimp at hjump; omega
  obtain ⟨_, h12_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 h12_diag hc12
  obtain ⟨_, hβ_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hβ hcβ
  set s₃ := mainFirstIndex c m 3
  have hs3_le : s₃ ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 3) (by omega))).2
  have hs3_ge : 4 ≤ s₃ := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 3) (by omega)
    simpa using hpow
  have hs3_mem : c (s₃, s₃) ∈ diagColorSet c m n m :=
    Finset.mem_image_of_mem c ((Finset.mem_gridDiag_main_iff hmn).mpr
      ⟨s₃, Finset.mem_Icc.mpr ⟨by omega, hs3_le⟩, rfl⟩)
  by_cases hm2 : m + 2 ≤ 2 * s₃
  · have hρ_box : (s₃ - 1, s₃ - 2) ∈ Finset.gridBox m n :=
      Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hρ_diag : (s₃ - 1, s₃ - 2) ∈ Finset.gridDiag m n (m - 1) :=
      Finset.mem_gridDiag_iff.mpr ⟨hρ_box, by dsimp; omega⟩
    have hs3_box : (s₃, s₃) ∈ Finset.gridBox m n :=
      Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hsum : (1, 2) + (s₃ - 1, s₃ - 2) = (s₃, s₃) :=
      Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hc12_ne_s3 : c (1, 2) ≠ c (s₃, s₃) := fun h ↦ hc12 (h ▸ hs3_mem)
    have hρ_ne_12 : c (s₃ - 1, s₃ - 2) ≠ c (1, 2) :=
      h12_out (s₃ - 1, s₃ - 2)
        (Finset.mem_sdiff.mpr ⟨hρ_box, notMem_diag_of_ne hρ_diag (by omega)⟩)
    have hcρ_eq : c (s₃ - 1, s₃ - 2) = c (s₃, s₃) := by
      rcases not_rainbow_of_free hfree h12_box hρ_box hs3_box hsum with h | h | h
      · exact False.elim (hρ_ne_12 h.symm)
      · exact False.elim (hc12_ne_s3 h)
      · exact h
    obtain ⟨ξ, hξ_diag, hcξ_not_main⟩ := exists_point_of_isContributingDiag
      (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m - 1 ≠ m))
    obtain ⟨hξ_box, hξ_eq⟩ := Finset.mem_gridDiag_iff.mp hξ_diag
    rcases Finset.mem_gridBox_iff.mp hξ_box with ⟨hξ1, hξm, hξ2, hξn⟩
    have hξ_ne : ξ.1 ≠ s₃ - 1 := by
      intro hEq
      have hξ_eq' : ξ = (s₃ - 1, s₃ - 2) := Prod.ext hEq (by omega)
      rw [hξ_eq', hcρ_eq] at hcξ_not_main
      exact hcξ_not_main hs3_mem
    rcases lt_trichotomy ξ.1 (s₃ - 1) with hlt | hEq | hgt
    · obtain ⟨hck_main, hck_ne_s3⟩ := c_diag_lt_s3_aux hmn h3 (by omega : 1 ≤ (s₃ - 1) - ξ.1)
        (by omega : (s₃ - 1) - ξ.1 < s₃)
      have hk_box : ((s₃ - 1) - ξ.1, (s₃ - 1) - ξ.1) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum' : ξ + ((s₃ - 1) - ξ.1, (s₃ - 1) - ξ.1) = (s₃ - 1, s₃ - 2) :=
        Prod.ext (by dsimp; omega) (by dsimp; omega)
      rcases not_rainbow_of_free hfree hξ_box hk_box hρ_box hsum' with h | h | h
      · exact hcξ_not_main (h ▸ hck_main)
      · exact hcξ_not_main ((h.trans hcρ_eq) ▸ hs3_mem)
      · exact hck_ne_s3 (h.trans hcρ_eq)
    · exact False.elim (hξ_ne hEq)
    · obtain ⟨hck_main, hck_ne_s3⟩ := c_diag_lt_s3_aux hmn h3 (by omega : 1 ≤ ξ.1 - (s₃ - 1))
        (by omega : ξ.1 - (s₃ - 1) < s₃)
      have hk_box : (ξ.1 - (s₃ - 1), ξ.1 - (s₃ - 1)) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum' : (s₃ - 1, s₃ - 2) + (ξ.1 - (s₃ - 1), ξ.1 - (s₃ - 1)) = ξ :=
        Prod.ext (by dsimp; omega) (by dsimp; omega)
      rcases not_rainbow_of_free hfree hρ_box hk_box hξ_box hsum' with h | h | h
      · exact hck_ne_s3 (h.symm.trans hcρ_eq)
      · exact hcξ_not_main ((h.symm.trans hcρ_eq) ▸ hs3_mem)
      · exact hcξ_not_main (h ▸ hck_main)
  · have hm7 : 7 ≤ m := by omega
    obtain ⟨χ, hχ_diag, hcχ_not_main⟩ := exists_point_of_isContributingDiag
      (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m + 3 ≠ m))
    obtain ⟨hχ_box, hχ_eq⟩ := Finset.mem_gridDiag_iff.mp hχ_diag
    rcases Finset.mem_gridBox_iff.mp hχ_box with ⟨hχ1, hχm, hχ2, hχn⟩
    have hχ_one : χ = (1, 4) := by
      by_contra hne14
      have hχ_ne : χ.1 ≠ 1 ∨ χ.2 ≠ 4 := by
        by_contra! h
        exact hne14 (Prod.ext h.1 h.2)
      have hjump1 : IsJump (1, 2) χ := isJump_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      obtain ⟨δ', hδ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox h12_box hχ_box).mp hjump1
      obtain ⟨_, hδ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ'_box
      obtain ⟨hgt', hmem'⟩ := Finset.gridDiag_add_mem h12_diag hδ'_diag (hsum' ▸ hχ_box)
      have hmem'_eq := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
      have hδ'_m2 : δ' ∈ Finset.gridDiag m n (m + 2) :=
        Finset.mem_gridDiag_iff.mpr ⟨hδ'_box, by omega⟩
      obtain ⟨_, hχ_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hχ_diag hcχ_not_main
      rcases not_rainbow_of_free hfree h12_box hδ'_box hχ_box hsum' with h | h | h
      · exact h12_out δ' (Finset.mem_sdiff.mpr
          ⟨hδ'_box, notMem_diag_of_ne hδ'_m2 (by omega)⟩) h.symm
      · exact h12_out χ (Finset.mem_sdiff.mpr
          ⟨hχ_box, notMem_diag_of_ne hχ_diag (by omega)⟩) h.symm
      · exact hχ_out δ' (Finset.mem_sdiff.mpr
          ⟨hδ'_box, notMem_diag_of_ne hδ'_m2 (by omega)⟩) h
    rw [hχ_one] at hχ_box hχ_diag hcχ_not_main
    obtain ⟨_, h14_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hχ_diag hcχ_not_main
    have hβ_eq_24 : β = (2, 4) := by
      by_contra hne24
      have hβ_ne : β.1 ≠ 2 ∨ β.2 ≠ 4 := by
        by_contra! h
        exact hne24 (Prod.ext h.1 h.2)
      have hjump2 : IsJump (1, 4) β := isJump_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      obtain ⟨δ'', hδ''_box, hsum''⟩ := (isJump_iff_exists_add_gridBox hχ_box hβ_box).mp hjump2
      obtain ⟨_, hδ''_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ''_box
      obtain ⟨hgt'', hmem''⟩ := Finset.gridDiag_add_mem hχ_diag hδ''_diag (hsum'' ▸ hβ_box)
      have hmem''_eq := (Finset.mem_gridDiag_iff.mp (hsum'' ▸ hmem'')).2
      have hδ''_mm1 : δ'' ∈ Finset.gridDiag m n (m - 1) :=
        Finset.mem_gridDiag_iff.mpr ⟨hδ''_box, by omega⟩
      rcases not_rainbow_of_free hfree hχ_box hδ''_box hβ_box hsum'' with h | h | h
      · exact h14_out δ'' (Finset.mem_sdiff.mpr
          ⟨hδ''_box, notMem_diag_of_ne hδ''_mm1 (by omega)⟩) h.symm
      · exact h14_out β (Finset.mem_sdiff.mpr
          ⟨hβ_box, notMem_diag_of_ne hβ (by omega)⟩) h.symm
      · exact hβ_out δ'' (Finset.mem_sdiff.mpr
          ⟨hδ''_box, notMem_diag_of_ne hδ''_mm1 (by omega)⟩) h
    have h36_box : (3, 6) ∈ Finset.gridBox m n :=
      Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have h36_diag : (3, 6) ∈ Finset.gridDiag m n (m + 3) :=
      Finset.mem_gridDiag_iff.mpr ⟨h36_box, by dsimp; omega⟩
    have hsum36 : (1, 2) + β = (3, 6) := by rw [hβ_eq_24]; rfl
    rcases not_rainbow_of_free hfree h12_box hβ_box h36_box hsum36 with h | h | h
    · exact h12_out β (Finset.mem_sdiff.mpr
        ⟨hβ_box, notMem_diag_of_ne hβ (by omega)⟩) h.symm
    · exact h12_out (3, 6) (Finset.mem_sdiff.mpr
        ⟨h36_box, notMem_diag_of_ne h36_diag (by omega)⟩) h.symm
    · exact hβ_out (3, 6) (Finset.mem_sdiff.mpr
        ⟨h36_box, notMem_diag_of_ne h36_diag (by omega)⟩) h.symm

private theorem lem_3colornojumps_down_one_two {c : ℕ × ℕ → ℕ} {m n : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (h3 : (diagColorSet c m n m).card = 3)
    {β : ℕ × ℕ} (hβ : β ∈ Finset.gridDiag m n (m - 2))
    (hjump : IsJump (2, 1) β)
    (hc21 : c (2, 1) ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m) :
    False := by
  have h21_box : (2, 1) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have h21_diag : (2, 1) ∈ Finset.gridDiag m n (m - 1) :=
    Finset.mem_gridDiag_iff.mpr ⟨h21_box, by dsimp; omega⟩
  have hβ_box : β ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hβ).1
  obtain ⟨_, hβ_eq⟩ := Finset.mem_gridDiag_iff.mp hβ
  rcases Finset.mem_gridBox_iff.mp hβ_box with ⟨hb1, hbm, hb2, hbn⟩
  rw [isJump_iff] at hjump
  have hb2_2 : 2 ≤ β.2 := hjump.2
  have hb1_4 : 4 ≤ β.1 := by dsimp at hjump; omega
  obtain ⟨_, h21_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 h21_diag hc21
  obtain ⟨_, hβ_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hβ hcβ
  set s₃ := mainFirstIndex c m 3
  have hs3_le : s₃ ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 3) (by omega))).2
  have hs3_ge : 4 ≤ s₃ := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 3) (by omega)
    simpa using hpow
  have hs3_mem : c (s₃, s₃) ∈ diagColorSet c m n m :=
    Finset.mem_image_of_mem c ((Finset.mem_gridDiag_main_iff hmn).mpr
      ⟨s₃, Finset.mem_Icc.mpr ⟨by omega, hs3_le⟩, rfl⟩)
  by_cases hm3 : m + 3 ≤ 2 * s₃
  · have hρ_box : (s₃ - 2, s₃ - 1) ∈ Finset.gridBox m n :=
      Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hρ_diag : (s₃ - 2, s₃ - 1) ∈ Finset.gridDiag m n (m + 1) :=
      Finset.mem_gridDiag_iff.mpr ⟨hρ_box, by dsimp; omega⟩
    have hs3_box : (s₃, s₃) ∈ Finset.gridBox m n :=
      Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hsum : (2, 1) + (s₃ - 2, s₃ - 1) = (s₃, s₃) :=
      Prod.ext (by dsimp; omega) (by dsimp; omega)
    have hc21_ne_s3 : c (2, 1) ≠ c (s₃, s₃) := fun h ↦ hc21 (h ▸ hs3_mem)
    have hρ_ne_21 : c (s₃ - 2, s₃ - 1) ≠ c (2, 1) :=
      h21_out (s₃ - 2, s₃ - 1)
        (Finset.mem_sdiff.mpr ⟨hρ_box, notMem_diag_of_ne hρ_diag (by omega)⟩)
    have hcρ_eq : c (s₃ - 2, s₃ - 1) = c (s₃, s₃) := by
      rcases not_rainbow_of_free hfree h21_box hρ_box hs3_box hsum with h | h | h
      · exact False.elim (hρ_ne_21 h.symm)
      · exact False.elim (hc21_ne_s3 h)
      · exact h
    obtain ⟨ξ, hξ_diag, hcξ_not_main⟩ := exists_point_of_isContributingDiag
      (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m + 1 ≠ m))
    obtain ⟨hξ_box, hξ_eq⟩ := Finset.mem_gridDiag_iff.mp hξ_diag
    rcases Finset.mem_gridBox_iff.mp hξ_box with ⟨hξ1, hξm, hξ2, hξn⟩
    have hξ_ne : ξ.1 ≠ s₃ - 2 := by
      intro hEq
      have hξ_eq' : ξ = (s₃ - 2, s₃ - 1) := Prod.ext hEq (by omega)
      rw [hξ_eq', hcρ_eq] at hcξ_not_main
      exact hcξ_not_main hs3_mem
    rcases lt_trichotomy ξ.1 (s₃ - 2) with hlt | hEq | hgt
    · obtain ⟨hck_main, hck_ne_s3⟩ := c_diag_lt_s3_aux hmn h3 (by omega : 1 ≤ (s₃ - 2) - ξ.1)
        (by omega : (s₃ - 2) - ξ.1 < s₃)
      have hk_box : ((s₃ - 2) - ξ.1, (s₃ - 2) - ξ.1) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum' : ξ + ((s₃ - 2) - ξ.1, (s₃ - 2) - ξ.1) = (s₃ - 2, s₃ - 1) :=
        Prod.ext (by dsimp; omega) (by dsimp; omega)
      rcases not_rainbow_of_free hfree hξ_box hk_box hρ_box hsum' with h | h | h
      · exact hcξ_not_main (h ▸ hck_main)
      · exact hcξ_not_main ((h.trans hcρ_eq) ▸ hs3_mem)
      · exact hck_ne_s3 (h.trans hcρ_eq)
    · exact False.elim (hξ_ne hEq)
    · obtain ⟨hck_main, hck_ne_s3⟩ := c_diag_lt_s3_aux hmn h3 (by omega : 1 ≤ ξ.1 - (s₃ - 2))
        (by omega : ξ.1 - (s₃ - 2) < s₃)
      have hk_box : (ξ.1 - (s₃ - 2), ξ.1 - (s₃ - 2)) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum' : (s₃ - 2, s₃ - 1) + (ξ.1 - (s₃ - 2), ξ.1 - (s₃ - 2)) = ξ :=
        Prod.ext (by dsimp; omega) (by dsimp; omega)
      rcases not_rainbow_of_free hfree hρ_box hk_box hξ_box hsum' with h | h | h
      · exact hck_ne_s3 (h.symm.trans hcρ_eq)
      · exact hcξ_not_main ((h.symm.trans hcρ_eq) ▸ hs3_mem)
      · exact hcξ_not_main (h ▸ hck_main)
  · have hm6 : 6 ≤ m := by omega
    obtain ⟨χ, hχ_diag, hcχ_not_main⟩ := exists_point_of_isContributingDiag
      (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m - 3 ≠ m))
    obtain ⟨hχ_box, hχ_eq⟩ := Finset.mem_gridDiag_iff.mp hχ_diag
    rcases Finset.mem_gridBox_iff.mp hχ_box with ⟨hχ1, hχm, hχ2, hχn⟩
    have hχ_one : χ = (4, 1) := by
      by_contra hne41
      have hχ_ne : χ.1 ≠ 4 ∨ χ.2 ≠ 1 := by
        by_contra! h
        exact hne41 (Prod.ext h.1 h.2)
      have hjump1 : IsJump (2, 1) χ := isJump_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      obtain ⟨δ', hδ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox h21_box hχ_box).mp hjump1
      obtain ⟨_, hδ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ'_box
      obtain ⟨hgt', hmem'⟩ := Finset.gridDiag_add_mem h21_diag hδ'_diag (hsum' ▸ hχ_box)
      have hmem'_eq := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
      have hδ'_mm2 : δ' ∈ Finset.gridDiag m n (m - 2) :=
        Finset.mem_gridDiag_iff.mpr ⟨hδ'_box, by omega⟩
      obtain ⟨_, hχ_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hχ_diag hcχ_not_main
      rcases not_rainbow_of_free hfree h21_box hδ'_box hχ_box hsum' with h | h | h
      · exact h21_out δ' (Finset.mem_sdiff.mpr
          ⟨hδ'_box, notMem_diag_of_ne hδ'_mm2 (by omega)⟩) h.symm
      · exact h21_out χ (Finset.mem_sdiff.mpr
          ⟨hχ_box, notMem_diag_of_ne hχ_diag (by omega)⟩) h.symm
      · exact hχ_out δ' (Finset.mem_sdiff.mpr
          ⟨hδ'_box, notMem_diag_of_ne hδ'_mm2 (by omega)⟩) h
    rw [hχ_one] at hχ_box hχ_diag hcχ_not_main
    obtain ⟨_, h41_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hχ_diag hcχ_not_main
    have hβ_eq_42 : β = (4, 2) := by
      by_contra hne42
      have hβ_ne : β.1 ≠ 4 ∨ β.2 ≠ 2 := by
        by_contra! h
        exact hne42 (Prod.ext h.1 h.2)
      have hjump2 : IsJump (4, 1) β := isJump_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      obtain ⟨δ'', hδ''_box, hsum''⟩ := (isJump_iff_exists_add_gridBox hχ_box hβ_box).mp hjump2
      obtain ⟨_, hδ''_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ''_box
      obtain ⟨hgt'', hmem''⟩ := Finset.gridDiag_add_mem hχ_diag hδ''_diag (hsum'' ▸ hβ_box)
      have hmem''_eq := (Finset.mem_gridDiag_iff.mp (hsum'' ▸ hmem'')).2
      have hδ''_m1 : δ'' ∈ Finset.gridDiag m n (m + 1) :=
        Finset.mem_gridDiag_iff.mpr ⟨hδ''_box, by omega⟩
      rcases not_rainbow_of_free hfree hχ_box hδ''_box hβ_box hsum'' with h | h | h
      · exact h41_out δ'' (Finset.mem_sdiff.mpr
          ⟨hδ''_box, notMem_diag_of_ne hδ''_m1 (by omega)⟩) h.symm
      · exact h41_out β (Finset.mem_sdiff.mpr
          ⟨hβ_box, notMem_diag_of_ne hβ (by omega)⟩) h.symm
      · exact hβ_out δ'' (Finset.mem_sdiff.mpr
          ⟨hδ''_box, notMem_diag_of_ne hδ''_m1 (by omega)⟩) h
    have h63_box : (6, 3) ∈ Finset.gridBox m n :=
      Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have h63_diag : (6, 3) ∈ Finset.gridDiag m n (m - 3) :=
      Finset.mem_gridDiag_iff.mpr ⟨h63_box, by dsimp; omega⟩
    have hsum63 : (2, 1) + β = (6, 3) := by rw [hβ_eq_42]; rfl
    rcases not_rainbow_of_free hfree h21_box hβ_box h63_box hsum63 with h | h | h
    · exact h21_out β (Finset.mem_sdiff.mpr
        ⟨hβ_box, notMem_diag_of_ne hβ (by omega)⟩) h.symm
    · exact h21_out (6, 3) (Finset.mem_sdiff.mpr
        ⟨h63_box, notMem_diag_of_ne h63_diag (by omega)⟩) h.symm
    · exact hβ_out (6, 3) (Finset.mem_sdiff.mpr
        ⟨h63_box, notMem_diag_of_ne h63_diag (by omega)⟩) h.symm

/-- **Three-Color No-Jumps Lemma**: if `c` is an exact, rainbow-free `(m + n + 1)`-coloring of
`[m] × [n]` (`3 ≤ m ≤ n`) with `|c(D_m)| = 3`, then there are no jumps from `α` to `β` with
`c α, c β ∉ c(D_m)` and `c α ≠ c β`. -/
theorem lem_3colornojumps {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (h3 : (diagColorSet c m n m).card = 3)
    {α β : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hjump : IsJump α β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) : False := by
  obtain ⟨ha_icc, hα_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hα
  obtain ⟨hb_icc, hβ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hβ
  set a := m + α.2 - α.1
  set b := m + β.2 - β.1
  have ham : a ≠ m := by
    intro hEq
    have hα_m : α ∈ Finset.gridDiag m n m := Finset.mem_gridDiag_iff.mpr ⟨hα, by omega⟩
    exact hcα (Finset.mem_image_of_mem c hα_m)
  have hab : a ≠ b := by
    intro hEq
    have hle := lem_one_distinct_color (x := a) hfree hmn
    have h1 : c α ∈ diagColorSet c m n a \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα_diag, hcα⟩
    have hβ_diag_a : β ∈ Finset.gridDiag m n a :=
      Finset.mem_gridDiag_iff.mpr ⟨hβ, by have := (Finset.mem_gridDiag_iff.mp hβ_diag).2; omega⟩
    have h2 : c β ∈ diagColorSet c m n a \ diagColorSet c m n m :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hβ_diag_a, hcβ⟩
    exact hne (Finset.card_le_one.mp hle (c α) h1 (c β) h2)
  obtain ⟨_, hα_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hα_diag hcα
  obtain ⟨_, hβ_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hβ_diag hcβ
  obtain ⟨δ, hδ_box, hsum⟩ := (isJump_iff_exists_add_gridBox hα hβ).mp hjump
  obtain ⟨ht_icc, hδ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ_box
  set t := m + δ.2 - δ.1
  have htri := not_rainbow_of_free hfree hα hδ_box hβ hsum
  have hcδ_eq : c δ = c α := by
    rcases htri with h | h | h
    · exact h.symm
    · exact False.elim (hne h)
    · exfalso
      exact hβ_out δ (Finset.mem_sdiff.mpr ⟨hδ_box, fun hδb ↦ by
        have htb : t = b := by
          have := (Finset.mem_gridDiag_iff.mp hδ_diag).2
          have := (Finset.mem_gridDiag_iff.mp hδb).2
          omega
        have hmem := Finset.gridDiag_add_mem hα_diag hδ_diag (hsum ▸ hβ)
        have hba : b = a + t - m := by
          have := (Finset.mem_gridDiag_iff.mp hβ_diag).2
          have := (Finset.mem_gridDiag_iff.mp (hsum ▸ hmem.2)).2
          omega
        omega⟩) h
  have hta : t = a := by
    by_contra hne_ta
    exact hα_out δ (Finset.mem_sdiff.mpr ⟨hδ_box, notMem_diag_of_ne hδ_diag hne_ta⟩) hcδ_eq
  have hδ_diag_a : δ ∈ Finset.gridDiag m n a :=
    Finset.mem_gridDiag_iff.mpr ⟨hδ_box, by have := (Finset.mem_gridDiag_iff.mp hδ_diag).2; omega⟩
  obtain ⟨hm_lt_2a, hb_mem⟩ := Finset.gridDiag_add_mem hα_diag hδ_diag_a (hsum ▸ hβ)
  have hb_eq : b = 2 * a - m := by
    have := (Finset.mem_gridDiag_iff.mp hβ_diag).2
    have := (Finset.mem_gridDiag_iff.mp (hsum ▸ hb_mem)).2
    omega
  have hab_step : (a = m + 1 ∧ b = m + 2) ∨ (m = a + 1 ∧ a = b + 1) := by
    by_contra hnot
    have hex_between : ∃ g ∈ Finset.Icc 1 (m + n - 1),
        g ≠ m ∧ g ≠ a ∧ g ≠ b ∧ ((a < g ∧ g < b) ∨ (b < g ∧ g < a)) := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by
          have := (Finset.mem_Icc.mp hb_icc).2; omega⟩, by omega, by omega, by omega,
          Or.inl ⟨by omega, by omega⟩⟩
      · refine ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by
          have := (Finset.mem_Icc.mp ha_icc).2; omega⟩, by omega, by omega, by omega,
          Or.inr ⟨by omega, by omega⟩⟩
    obtain ⟨g, hg_icc, hgm, hga, hgb, hbetween⟩ := hex_between
    obtain ⟨γ, hγ_diag, hcγ_not_main⟩ := exists_point_of_isContributingDiag
      (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3 hg_icc hgm)
    have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ_diag).1
    obtain ⟨_, hγ_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hγ_diag hcγ_not_main
    rcases lem_inside_S hα_diag hβ_diag hγ_diag hjump hbetween with hj1 | hj2
    · obtain ⟨δ', hδ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hα hγ_box).mp hj1
      obtain ⟨_, hδ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ'_box
      obtain ⟨hgt', hmem'⟩ := Finset.gridDiag_add_mem hα_diag hδ'_diag (hsum' ▸ hγ_box)
      have hmem'_eq := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
      have hγ_eq' := (Finset.mem_gridDiag_iff.mp hγ_diag).2
      rcases not_rainbow_of_free hfree hα hδ'_box hγ_box hsum' with h | h | h
      · exact hα_out δ' (Finset.mem_sdiff.mpr
          ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h.symm
      · exact hα_out γ (Finset.mem_sdiff.mpr
          ⟨hγ_box, notMem_diag_of_ne hγ_diag hga⟩) h.symm
      · exact hγ_out δ' (Finset.mem_sdiff.mpr
          ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h
    · obtain ⟨δ', hδ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hγ_box hβ).mp hj2
      obtain ⟨_, hδ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ'_box
      obtain ⟨hgt', hmem'⟩ := Finset.gridDiag_add_mem hγ_diag hδ'_diag (hsum' ▸ hβ)
      have hmem'_eq := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
      have hβ_eq' := (Finset.mem_gridDiag_iff.mp hβ_diag).2
      rcases not_rainbow_of_free hfree hγ_box hδ'_box hβ hsum' with h | h | h
      · exact hγ_out δ' (Finset.mem_sdiff.mpr
          ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h.symm
      · exact hγ_out β (Finset.mem_sdiff.mpr
          ⟨hβ, notMem_diag_of_ne hβ_diag hgb.symm⟩) h.symm
      · exact hβ_out δ' (Finset.mem_sdiff.mpr
          ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h
  rcases hab_step with ⟨ha_m1, hb_m2⟩ | ⟨hm_eq, ha_eq⟩
  · have hα_eq : α.2 = α.1 + 1 := by
      have := (Finset.mem_gridDiag_iff.mp hα_diag).2
      omega
    have hδ_eq : δ.2 = δ.1 + 1 := by
      have := (Finset.mem_gridDiag_iff.mp hδ_diag_a).2
      omega
    have hβ_eq : β.2 = β.1 + 2 := by
      have := (Finset.mem_gridDiag_iff.mp hβ_diag).2
      omega
    rcases Finset.mem_gridBox_iff.mp hα with ⟨ha1, ham', ha2, han⟩
    rcases Finset.mem_gridBox_iff.mp hδ_box with ⟨ht1, htm, ht2, htn⟩
    rcases Finset.mem_gridBox_iff.mp hβ with ⟨hb1, hbm', hb2, hbn⟩
    have h1_or : α.1 = 1 ∨ δ.1 = 1 := by
      by_contra h2
      have hb1_ge : 4 ≤ β.1 := by
        have := congrArg Prod.fst hsum
        dsimp at this
        omega
      obtain ⟨γ', hγ'_diag, hcγ'_not_main⟩ := exists_point_of_isContributingDiag
        (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m + 3 ≠ m))
      obtain ⟨hγ'_box, hγ'_eq⟩ := Finset.mem_gridDiag_iff.mp hγ'_diag
      obtain ⟨_, hγ'_out⟩ :=
        c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hγ'_diag hcγ'_not_main
      by_cases hag : α.1 < γ'.1
      · have hj' : IsJump α γ' := isJump_iff.mpr ⟨hag, by omega⟩
        obtain ⟨δ', hδ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hα hγ'_box).mp hj'
        obtain ⟨_, hδ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ'_box
        obtain ⟨hgt', hmem'⟩ := Finset.gridDiag_add_mem hα_diag hδ'_diag (hsum' ▸ hγ'_box)
        have hmem'_eq := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
        rcases not_rainbow_of_free hfree hα hδ'_box hγ'_box hsum' with h | h | h
        · exact hα_out δ' (Finset.mem_sdiff.mpr
            ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h.symm
        · exact hα_out γ' (Finset.mem_sdiff.mpr
            ⟨hγ'_box, notMem_diag_of_ne hγ'_diag (by omega)⟩) h.symm
        · exact hγ'_out δ' (Finset.mem_sdiff.mpr
            ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h
      · have hj' : IsJump γ' β := isJump_iff.mpr ⟨by
          have := congrArg Prod.fst hsum
          dsimp at this
          omega, by
          have := congrArg Prod.snd hsum
          dsimp at this
          omega⟩
        obtain ⟨δ', hδ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hγ'_box hβ).mp hj'
        obtain ⟨_, hδ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ'_box
        obtain ⟨hgt', hmem'⟩ := Finset.gridDiag_add_mem hγ'_diag hδ'_diag (hsum' ▸ hβ)
        have hmem'_eq := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
        rcases not_rainbow_of_free hfree hγ'_box hδ'_box hβ hsum' with h | h | h
        · exact hγ'_out δ' (Finset.mem_sdiff.mpr
            ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h.symm
        · exact hγ'_out β (Finset.mem_sdiff.mpr
            ⟨hβ, notMem_diag_of_ne hβ_diag (by omega)⟩) h.symm
        · exact hβ_out δ' (Finset.mem_sdiff.mpr
            ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h
    have hβ_m2 : β ∈ Finset.gridDiag m n (m + 2) :=
      Finset.mem_gridDiag_iff.mpr ⟨hβ, by omega⟩
    rcases h1_or with ha1_eq | ht1_eq
    · have hα_12 : α = (1, 2) := Prod.ext ha1_eq (by omega)
      have hc12 : c (1, 2) ∉ diagColorSet c m n m := hα_12 ▸ hcα
      have hjump_12 : IsJump (1, 2) β := hα_12 ▸ hjump
      exact lem_3colornojumps_up_one_two hm hmn hexact hfree h3
        hβ_m2 hjump_12 hc12 hcβ
    · have hδ_12 : δ = (1, 2) := Prod.ext ht1_eq (by omega)
      have hc12 : c (1, 2) ∉ diagColorSet c m n m := by
        rw [← hδ_12, hcδ_eq]
        exact hcα
      have hjump_δ : IsJump (1, 2) β := by
        rw [← hδ_12, isJump_iff]
        have hf := congrArg Prod.fst hsum
        have hs := congrArg Prod.snd hsum
        dsimp at hf hs
        omega
      exact lem_3colornojumps_up_one_two hm hmn hexact hfree h3
        hβ_m2 hjump_δ hc12 hcβ
  · have ha_sub : a = m - 1 := by omega
    have hb_sub : b = m - 2 := by omega
    have hα_eq : α.1 = α.2 + 1 := by
      have := (Finset.mem_gridDiag_iff.mp hα_diag).2
      omega
    have hδ_eq : δ.1 = δ.2 + 1 := by
      have := (Finset.mem_gridDiag_iff.mp hδ_diag_a).2
      omega
    have hβ_eq : β.1 = β.2 + 2 := by
      have := (Finset.mem_gridDiag_iff.mp hβ_diag).2
      omega
    rcases Finset.mem_gridBox_iff.mp hα with ⟨ha1, ham', ha2, han⟩
    rcases Finset.mem_gridBox_iff.mp hδ_box with ⟨ht1, htm, ht2, htn⟩
    rcases Finset.mem_gridBox_iff.mp hβ with ⟨hb1, hbm', hb2, hbn⟩
    have h2_or : α.2 = 1 ∨ δ.2 = 1 := by
      by_contra h2
      have hb2_ge : 4 ≤ β.2 := by
        have := congrArg Prod.snd hsum
        dsimp at this
        omega
      have hm6 : 6 ≤ m := by omega
      obtain ⟨γ', hγ'_diag, hcγ'_not_main⟩ := exists_point_of_isContributingDiag
        (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m - 3 ≠ m))
      obtain ⟨hγ'_box, hγ'_eq⟩ := Finset.mem_gridDiag_iff.mp hγ'_diag
      obtain ⟨_, hγ'_out⟩ :=
        c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hγ'_diag hcγ'_not_main
      by_cases hag : α.2 < γ'.2
      · have hj' : IsJump α γ' := isJump_iff.mpr ⟨by omega, hag⟩
        obtain ⟨δ', hδ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hα hγ'_box).mp hj'
        obtain ⟨_, hδ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ'_box
        obtain ⟨hgt', hmem'⟩ := Finset.gridDiag_add_mem hα_diag hδ'_diag (hsum' ▸ hγ'_box)
        have hmem'_eq := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
        rcases not_rainbow_of_free hfree hα hδ'_box hγ'_box hsum' with h | h | h
        · exact hα_out δ' (Finset.mem_sdiff.mpr
            ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h.symm
        · exact hα_out γ' (Finset.mem_sdiff.mpr
            ⟨hγ'_box, notMem_diag_of_ne hγ'_diag (by omega)⟩) h.symm
        · exact hγ'_out δ' (Finset.mem_sdiff.mpr
            ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h
      · have hj' : IsJump γ' β := isJump_iff.mpr ⟨by
          have := congrArg Prod.fst hsum
          dsimp at this
          omega, by
          have := congrArg Prod.snd hsum
          dsimp at this
          omega⟩
        obtain ⟨δ', hδ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hγ'_box hβ).mp hj'
        obtain ⟨_, hδ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hδ'_box
        obtain ⟨hgt', hmem'⟩ := Finset.gridDiag_add_mem hγ'_diag hδ'_diag (hsum' ▸ hβ)
        have hmem'_eq := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
        rcases not_rainbow_of_free hfree hγ'_box hδ'_box hβ hsum' with h | h | h
        · exact hγ'_out δ' (Finset.mem_sdiff.mpr
            ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h.symm
        · exact hγ'_out β (Finset.mem_sdiff.mpr
            ⟨hβ, notMem_diag_of_ne hβ_diag (by omega)⟩) h.symm
        · exact hβ_out δ' (Finset.mem_sdiff.mpr
            ⟨hδ'_box, notMem_diag_of_ne hδ'_diag (by omega)⟩) h
    have hβ_mm2 : β ∈ Finset.gridDiag m n (m - 2) :=
      Finset.mem_gridDiag_iff.mpr ⟨hβ, by omega⟩
    rcases h2_or with ha2_eq | ht2_eq
    · have hα_21 : α = (2, 1) := Prod.ext (by omega) ha2_eq
      have hc21 : c (2, 1) ∉ diagColorSet c m n m := hα_21 ▸ hcα
      have hjump_21 : IsJump (2, 1) β := hα_21 ▸ hjump
      exact lem_3colornojumps_down_one_two hm hmn hexact hfree h3
        hβ_mm2 hjump_21 hc21 hcβ
    · have hδ_21 : δ = (2, 1) := Prod.ext (by omega) ht2_eq
      have hc21 : c (2, 1) ∉ diagColorSet c m n m := by
        rw [← hδ_21, hcδ_eq]
        exact hcα
      have hjump_δ : IsJump (2, 1) β := by
        rw [← hδ_21, isJump_iff]
        have hf := congrArg Prod.fst hsum
        have hs := congrArg Prod.snd hsum
        dsimp at hf hs
        omega
      exact lem_3colornojumps_down_one_two hm hmn hexact hfree h3
        hβ_mm2 hjump_δ hc21 hcβ

/-- **Three-Color `$s_3$-Block Lemma`**: if `c` is an exact, rainbow-free `(m + n + 1)`-coloring
of `[m] × [n]` (`3 ≤ m ≤ n`) with `|c(D_m)| = 3`, then every point `(i, j) ∈ [m] × [n]` with
`i < s_3` and `j < s_3` has `c (i, j) ∈ c(D_m)`. -/
theorem lem_s3block {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (h3 : (diagColorSet c m n m).card = 3)
    {i j : ℕ} (hij : (i, j) ∈ Finset.gridBox m n)
    (hi : i < mainFirstIndex c m 3) (hj : j < mainFirstIndex c m 3) :
    c (i, j) ∈ diagColorSet c m n m := by
  by_contra hc_not
  obtain ⟨hk_icc, hij_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hij
  set k := m + j - i
  have hkm : k ≠ m := by
    intro hEq
    have hij_m : (i, j) ∈ Finset.gridDiag m n m := Finset.mem_gridDiag_iff.mpr ⟨hij, by omega⟩
    exact hc_not (Finset.mem_image_of_mem c hij_m)
  obtain ⟨_, hij_out⟩ := c_mem_of_card_main_eq_three hm hmn hexact hfree h3 hij_diag hc_not
  set s₃ := mainFirstIndex c m 3
  have hs3_le : s₃ ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 3) (by omega))).2
  rcases Finset.mem_gridBox_iff.mp hij with ⟨hi1, him, hj1, hjn⟩
  dsimp only at hi1 him hj1 hjn
  have hs3_mem : c (s₃, s₃) ∈ diagColorSet c m n m :=
    Finset.mem_image_of_mem c ((Finset.mem_gridDiag_main_iff hmn).mpr
      ⟨s₃, Finset.mem_Icc.mpr ⟨by omega, hs3_le⟩, rfl⟩)
  have hs3_box : (s₃, s₃) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, hs3_le, by omega, hs3_le.trans hmn⟩
  have hα_box : (s₃ - i, s₃ - j) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨ha_icc, hα_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hα_box
  set a := m + (s₃ - j) - (s₃ - i)
  have hsum : (i, j) + (s₃ - i, s₃ - j) = (s₃, s₃) :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hka : k + a = 2 * m := by
    have h1 := (Finset.mem_gridDiag_iff.mp hij_diag).2
    have h2 := (Finset.mem_gridDiag_iff.mp hα_diag).2
    dsimp at h1 h2
    omega
  have ham : a ≠ m := by omega
  have hak : a ≠ k := by omega
  have hcα_eq : c (s₃ - i, s₃ - j) = c (s₃, s₃) := by
    rcases not_rainbow_of_free hfree hij hα_box hs3_box hsum with h | h | h
    · exact False.elim (hij_out (s₃ - i, s₃ - j) (Finset.mem_sdiff.mpr
        ⟨hα_box, notMem_diag_of_ne hα_diag hak⟩) h.symm)
    · exact False.elim (hc_not (h ▸ hs3_mem))
    · exact h
  obtain ⟨β, hβ_diag, hcβ_not_main⟩ := exists_point_of_isContributingDiag
    (isContributingDiag_of_card_main_eq_three hm hmn hexact hfree h3 ha_icc ham)
  obtain ⟨hβ_box, hβ_eq⟩ := Finset.mem_gridDiag_iff.mp hβ_diag
  obtain ⟨_, hα_eq⟩ := Finset.mem_gridDiag_iff.mp hα_diag
  dsimp only at hα_eq
  rcases Finset.mem_gridBox_iff.mp hβ_box with ⟨hb1, hbm, hb2, hbn⟩
  rcases lt_trichotomy β.1 (s₃ - i) with hlt | hEq | hgt
  · obtain ⟨hck_main, hck_ne_s3⟩ := c_diag_lt_s3_aux hmn h3 (by omega : 1 ≤ (s₃ - i) - β.1)
      (by omega : (s₃ - i) - β.1 < s₃)
    have hg_box : ((s₃ - i) - β.1, (s₃ - i) - β.1) ∈ Finset.gridBox m n :=
      Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hsum' : β + ((s₃ - i) - β.1, (s₃ - i) - β.1) = (s₃ - i, s₃ - j) :=
      Prod.ext (by dsimp; omega) (by dsimp; omega)
    rcases not_rainbow_of_free hfree hβ_box hg_box hα_box hsum' with h | h | h
    · exact hcβ_not_main (h ▸ hck_main)
    · exact hcβ_not_main ((h.trans hcα_eq) ▸ hs3_mem)
    · exact hck_ne_s3 (h.trans hcα_eq)
  · have hβα : β = (s₃ - i, s₃ - j) := Prod.ext hEq (by omega)
    rw [hβα, hcα_eq] at hcβ_not_main
    exact hcβ_not_main hs3_mem
  · by_cases hgs3 : β.1 - (s₃ - i) < s₃
    · obtain ⟨hck_main, hck_ne_s3⟩ := c_diag_lt_s3_aux hmn h3 (by omega : 1 ≤ β.1 - (s₃ - i))
        hgs3
      have hg_box : (β.1 - (s₃ - i), β.1 - (s₃ - i)) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum' : (s₃ - i, s₃ - j) + (β.1 - (s₃ - i), β.1 - (s₃ - i)) = β :=
        Prod.ext (by dsimp; omega) (by dsimp; omega)
      rcases not_rainbow_of_free hfree hα_box hg_box hβ_box hsum' with h | h | h
      · exact hck_ne_s3 (h.symm.trans hcα_eq)
      · exact hcβ_not_main ((h.symm.trans hcα_eq) ▸ hs3_mem)
      · exact hcβ_not_main (h ▸ hck_main)
    · have hjump_ij_β : IsJump (i, j) β :=
        isJump_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      have hne_ij_β : c (i, j) ≠ c β := fun h ↦
        hij_out β (Finset.mem_sdiff.mpr ⟨hβ_box, notMem_diag_of_ne hβ_diag hak⟩) h.symm
      exact lem_3colornojumps hm hmn hexact hfree h3 hij hβ_box
        hjump_ij_β hc_not hcβ_not_main hne_ij_β

/-- If `c` is rainbow-free on `[m] × [n]` (`m ≤ n`) and admits no jumps between distinctly
colored non-main elements, then every consecutive contributing pair `(α, β)` is either vertical
or horizontal. -/
theorem isVertPair_or_isHorizPair_of_no_jumps {c : ℕ × ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (hnojump : ∀ x ∈ Finset.gridBox m n, ∀ y ∈ Finset.gridBox m n,
      IsJump x y → c x ∉ diagColorSet c m n m → c y ∉ diagColorSet c m n m → c x = c y)
    {α β : ℕ × ℕ} (hpair : IsConsecContribPair c m n α β) :
    IsVertPair c m n α β ∨ IsHorizPair c m n α β := by
  have hne := hpair.color_ne hfree hmn
  obtain ⟨a, hα, hβ, ha_c, ha1_c, hcα, hcβ⟩ := hpair
  obtain ⟨hα_box, hα_eq⟩ := Finset.mem_gridDiag_iff.mp hα
  obtain ⟨hβ_box, hβ_eq⟩ := Finset.mem_gridDiag_iff.mp hβ
  have hnj1 : ¬ IsJump α β := fun hj ↦ hne (hnojump α hα_box β hβ_box hj hcα hcβ)
  have hnj2 : ¬ IsJump β α := fun hj ↦ hne.symm (hnojump β hβ_box α hα_box hj hcβ hcα)
  rw [isJump_iff] at hnj1 hnj2
  by_cases h1 : β.1 = α.1
  · right
    refine ⟨⟨a, hα, hβ, ha_c, ha1_c, hcα, hcβ⟩, Prod.ext h1 (by omega)⟩
  · left
    refine ⟨⟨a, hα, hβ, ha_c, ha1_c, hcα, hcβ⟩, by omega, by omega⟩

/-- **Three-Color Main-Diagonal Theorem**: if `c` is an exact `(m + n + 1)`-coloring of
`[m] × [n]` (`3 ≤ m ≤ n`) with `|c(D_m)| ≤ 3`, then `[m] × [n]` contains a rainbow solution
to `x₁ + x₂ = x₃`. -/
theorem thm_main3colors {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    (h3 : (diagColorSet c m n m).card ≤ 3) :
    False := by
  have h3_ge := cor_main_lt_three hm hmn hexact hfree
  have h3_eq : (diagColorSet c m n m).card = 3 := by omega
  have hnojump : ∀ x ∈ Finset.gridBox m n, ∀ y ∈ Finset.gridBox m n,
      IsJump x y → c x ∉ diagColorSet c m n m → c y ∉ diagColorSet c m n m → c x = c y := by
    intro x hx y hy hj hcx hcy
    by_contra hne
    exact lem_3colornojumps hm hmn hexact hfree h3_eq hx hy hj hcx hcy hne
  set s₂ := mainFirstIndex c m 2
  set s₃ := mainFirstIndex c m 3
  have hs3_ge : 4 ≤ s₃ := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 3) (by omega)
    simpa using hpow
  have hdouble : 2 * s₂ ≤ s₃ :=
    two_mul_mainFirstIndex_le_succ hfree hmn (by decide : 1 ≤ 2) (by omega)
  have hs2_ge : 2 ≤ s₂ := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 2) (by omega)
    simpa using hpow
  have hm1_contrib := isContributingDiag_of_card_main_eq_three
    hm hmn hexact hfree h3_eq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m + 1 ≠ m)
  have hm2_contrib := isContributingDiag_of_card_main_eq_three
    hm hmn hexact hfree h3_eq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m + 2 ≠ m)
  obtain ⟨γ, hγ_diag, hcγ_not_main⟩ := exists_point_of_isContributingDiag hm1_contrib
  obtain ⟨γ', hγ'_diag, hcγ'_not_main⟩ := exists_point_of_isContributingDiag hm2_contrib
  have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ_diag).1
  have hγ_eq : γ.2 = γ.1 + 1 := by
    have := (Finset.mem_gridDiag_iff.mp hγ_diag).2
    omega
  have hγ_ge_s3 : s₃ ≤ γ.2 := by
    by_contra hlt
    exact hcγ_not_main (lem_s3block hm hmn hexact hfree h3_eq hγ_box (by omega) (by omega))
  have hγ_W : inBlockW c m n γ := Or.inr ⟨by omega, hγ_box, by omega, by omega⟩
  have hpair' : IsConsecContribPair c m n γ γ' :=
    ⟨m + 1, hγ_diag, hγ'_diag, hm1_contrib, hm2_contrib, hcγ_not_main, hcγ'_not_main⟩
  have hvh' := isVertPair_or_isHorizPair_of_no_jumps hmn hfree hnojump hpair'
  have hmm2_contrib := isContributingDiag_of_card_main_eq_three
    hm hmn hexact hfree h3_eq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m - 2 ≠ m)
  have hmm1_contrib := isContributingDiag_of_card_main_eq_three
    hm hmn hexact hfree h3_eq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : m - 1 ≠ m)
  obtain ⟨β, hβ_diag, hcβ_not_main⟩ := exists_point_of_isContributingDiag hmm2_contrib
  obtain ⟨α, hα_diag, hcα_not_main⟩ := exists_point_of_isContributingDiag hmm1_contrib
  have hα_box : α ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hα_diag).1
  have hα_eq : α.1 = α.2 + 1 := by
    have := (Finset.mem_gridDiag_iff.mp hα_diag).2
    omega
  have hα_ge_s3 : s₃ ≤ α.1 := by
    by_contra hlt
    exact hcα_not_main (lem_s3block hm hmn hexact hfree h3_eq hα_box (by omega) (by omega))
  have hα_W : inBlockW c m n α := Or.inr ⟨by omega, hα_box, by omega, by omega⟩
  have hpair : IsConsecContribPair c m n β α := by
    refine ⟨m - 2, hβ_diag, ?_, hmm2_contrib, ?_, hcβ_not_main, hcα_not_main⟩
    · have heq : (m - 2) + 1 = m - 1 := by omega
      rwa [heq]
    · have heq : (m - 2) + 1 = m - 1 := by omega
      rwa [heq]
  have hvh := isVertPair_or_isHorizPair_of_no_jumps hmn hfree hnojump hpair
  have hex_top_vert : ∃ p₁ p₂, IsVertPair c m n p₁ p₂ ∧
      (inBlockW c m n p₁ ∨ inBlockW c m n p₂) ∧
      ∃ L, m + 1 ≤ L ∧ p₁ ∈ Finset.gridDiag m n L ∧ p₂ ∈ Finset.gridDiag m n (L + 1) := by
    rcases hvh' with hv' | _
    · exact ⟨γ, γ', hv', Or.inl hγ_W, m + 1, le_rfl, hγ_diag, hγ'_diag⟩
    · let L_set := (Finset.Icc (m + 1) (m + n - 1)).filter
        fun ℓ ↦ (γ.1, γ.1 + ℓ - m) ∈ Finset.gridDiag m n ℓ ∧
          c (γ.1, γ.1 + ℓ - m) ∉ diagColorSet c m n m
      have hL_ne : L_set.Nonempty := by
        have heq : γ.1 + (m + 1) - m = γ.2 := by omega
        exact ⟨m + 1, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, heq ▸ hγ_diag, heq ▸ hcγ_not_main⟩⟩
      let L := L_set.max' hL_ne
      have hL_mem := Finset.mem_filter.mp (Finset.max'_mem L_set hL_ne)
      have hL_icc := Finset.mem_Icc.mp hL_mem.1
      obtain ⟨hp₁_diag, hcp₁_not_main⟩ := hL_mem.2
      set y := γ.1 + L - m
      have hp₁_box : (γ.1, y) ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hp₁_diag).1
      rcases Finset.mem_gridBox_iff.mp hp₁_box with ⟨hγ1_1, hγ1_m, hy1, hyn⟩
      have hp₁_eq : γ.1 + L = m + y := (Finset.mem_gridDiag_iff.mp hp₁_diag).2
      have hL_lt : L < m + n - 1 := by
        by_contra hge
        have hEq : L = m + n - 1 := by omega
        have hγ1_eq : γ.1 = 1 := by omega
        omega
      have hL1_icc : L + 1 ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hL1_contrib := isContributingDiag_of_card_main_eq_three
        hm hmn hexact hfree h3_eq hL1_icc (by omega : L + 1 ≠ m)
      obtain ⟨p₂, hp₂_diag, hcp₂_not_main⟩ := exists_point_of_isContributingDiag hL1_contrib
      have hL_contrib := isContributingDiag_of_card_main_eq_three
        hm hmn hexact hfree h3_eq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : L ≠ m)
      have hp_pair : IsConsecContribPair c m n (γ.1, y) p₂ :=
        ⟨L, hp₁_diag, hp₂_diag, hL_contrib, hL1_contrib, hcp₁_not_main, hcp₂_not_main⟩
      have hp_vh := isVertPair_or_isHorizPair_of_no_jumps hmn hfree hnojump hp_pair
      have hp_vert : IsVertPair c m n (γ.1, y) p₂ := by
        rcases hp_vh with hv | hh
        · exact hv
        · exfalso
          have hp₂_eq : p₂ = (γ.1, y + 1) := hh.2
          have hy1_eq : γ.1 + (L + 1) - m = y + 1 := by omega
          have hL1_mem : L + 1 ∈ L_set := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              hy1_eq.symm ▸ hp₂_eq ▸ hp₂_diag, hy1_eq.symm ▸ hp₂_eq ▸ hcp₂_not_main⟩
          exact absurd (Finset.le_max' L_set (L + 1) hL1_mem) (by omega)
      have hp₁_W : inBlockW c m n (γ.1, y) := Or.inr ⟨by omega, hp₁_box, by omega, by omega⟩
      exact ⟨(γ.1, y), p₂, hp_vert, Or.inl hp₁_W, L, hL_icc.1, hp₁_diag, hp₂_diag⟩
  obtain ⟨p₁, p₂, hp_vert, hp_W, L, hL_ge, hp₁_diag, hp₂_diag⟩ := hex_top_vert
  obtain ⟨_, _, _, _, _, hcp₁_not_main, hcp₂_not_main⟩ := hp_vert.1
  have corner_contra : ∀ {q₁ q₂ K}, K < m → IsHorizPair c m n q₁ q₂ →
      (inBlockW c m n q₁ ∨ inBlockW c m n q₂) →
      q₁ ∈ Finset.gridDiag m n (K - 1) → q₂ ∈ Finset.gridDiag m n K → False := by
    intro q₁ q₂ K hKm hq_horiz hq_W hq₁_diag hq₂_diag
    have hdisj_pts : Disjoint ({p₁, p₂} : Finset (ℕ × ℕ)) {q₁, q₂} := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hu1_d : u ∈ Finset.gridDiag m n L ∨ u ∈ Finset.gridDiag m n (L + 1) := by
        rcases Finset.mem_insert.mp hu1 with rfl | hu1'
        · exact Or.inl hp₁_diag
        · rw [Finset.mem_singleton.mp hu1']
          exact Or.inr hp₂_diag
      have hu2_d : u ∈ Finset.gridDiag m n (K - 1) ∨ u ∈ Finset.gridDiag m n K := by
        rcases Finset.mem_insert.mp hu2 with rfl | hu2'
        · exact Or.inl hq₁_diag
        · rw [Finset.mem_singleton.mp hu2']
          exact Or.inr hq₂_diag
      rcases hu1_d with h1 | h1 <;> rcases hu2_d with h2 | h2 <;>
        · have e1 := (Finset.mem_gridDiag_iff.mp h1).2
          have e2 := (Finset.mem_gridDiag_iff.mp h2).2
          omega
    have hdisj_cols : Disjoint (({p₁, p₂} : Finset (ℕ × ℕ)).image c)
        (({q₁, q₂} : Finset (ℕ × ℕ)).image c) := by
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      rw [Finset.mem_image] at hc1 hc2
      obtain ⟨u, hu1, rfl⟩ := hc1
      obtain ⟨v, hu2, huv⟩ := hc2
      have hv_box : v ∈ Finset.gridBox m n := by
        rcases Finset.mem_insert.mp hu2 with rfl | hu2'
        · exact (Finset.mem_gridDiag_iff.mp hq₁_diag).1
        · rw [Finset.mem_singleton.mp hu2']
          exact (Finset.mem_gridDiag_iff.mp hq₂_diag).1
      have hv_not_diag : ∀ D, L ≤ D → v ∉ Finset.gridDiag m n D := by
        intro D hLD hvD
        have eD := (Finset.mem_gridDiag_iff.mp hvD).2
        rcases Finset.mem_insert.mp hu2 with rfl | hu2'
        · have e1 := (Finset.mem_gridDiag_iff.mp hq₁_diag).2
          omega
        · rw [Finset.mem_singleton.mp hu2'] at eD
          have e2 := (Finset.mem_gridDiag_iff.mp hq₂_diag).2
          omega
      rcases Finset.mem_insert.mp hu1 with hu1 | hu1'
      · rw [hu1] at huv
        have hp₁_out := (c_mem_of_card_main_eq_three hm hmn hexact hfree h3_eq
          hp₁_diag hcp₁_not_main).2
        exact hp₁_out v (Finset.mem_sdiff.mpr ⟨hv_box, hv_not_diag L le_rfl⟩) huv
      · rw [Finset.mem_singleton.mp hu1'] at huv
        have hp₂_out := (c_mem_of_card_main_eq_three hm hmn hexact hfree h3_eq
          hp₂_diag hcp₂_not_main).2
        exact hp₂_out v (Finset.mem_sdiff.mpr ⟨hv_box, hv_not_diag (L + 1) (by omega)⟩) huv
    exact lem_hor_vert_pairs hmn hfree
      ⟨hp_vert, hq_horiz, hdisj_pts, hp_W, hq_W⟩ hdisj_cols
  rcases hvh with hv | hh
  · let K_set := (Finset.Icc 1 (m - 2)).filter
      fun k ↦ (m + α.2 - k, α.2) ∈ Finset.gridDiag m n k ∧
        c (m + α.2 - k, α.2) ∉ diagColorSet c m n m
    have hK_ne : K_set.Nonempty := by
      have hβ_eq := (Finset.mem_gridDiag_iff.mp hβ_diag).2
      have hba2 : α.2 = β.2 := hv.2.2
      have heq : (m + α.2 - (m - 2), α.2) = β := Prod.ext (by omega) hba2
      exact ⟨m - 2, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, heq ▸ hβ_diag, heq ▸ hcβ_not_main⟩⟩
    let K := K_set.min' hK_ne
    have hK_mem := Finset.mem_filter.mp (Finset.min'_mem K_set hK_ne)
    have hK_icc := Finset.mem_Icc.mp hK_mem.1
    obtain ⟨hq₂_diag, hcq₂_not_main⟩ := hK_mem.2
    set x := m + α.2 - K
    have hq₂_box : (x, α.2) ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hq₂_diag).1
    rcases Finset.mem_gridBox_iff.mp hq₂_box with ⟨hx1, hxm, hα2_1, hα2_n⟩
    have hq₂_eq : x + K = m + α.2 := (Finset.mem_gridDiag_iff.mp hq₂_diag).2
    have hK_gt : 1 < K := by
      by_contra hle
      have hEq : K = 1 := by omega
      have hα2_eq : α.2 = 1 := by omega
      omega
    have hKm1_icc : K - 1 ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hKm1_contrib := isContributingDiag_of_card_main_eq_three
      hm hmn hexact hfree h3_eq hKm1_icc (by omega : K - 1 ≠ m)
    obtain ⟨q₁, hq₁_diag, hcq₁_not_main⟩ := exists_point_of_isContributingDiag hKm1_contrib
    have hK_contrib := isContributingDiag_of_card_main_eq_three
      hm hmn hexact hfree h3_eq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega : K ≠ m)
    have hq_pair : IsConsecContribPair c m n q₁ (x, α.2) := by
      refine ⟨K - 1, hq₁_diag, ?_, hKm1_contrib, ?_, hcq₁_not_main, hcq₂_not_main⟩
      · have heq : (K - 1) + 1 = K := by omega
        rwa [heq]
      · have heq : (K - 1) + 1 = K := by omega
        rwa [heq]
    have hq_vh := isVertPair_or_isHorizPair_of_no_jumps hmn hfree hnojump hq_pair
    have hq_horiz : IsHorizPair c m n q₁ (x, α.2) := by
      rcases hq_vh with hv_q | hh_q
      · exfalso
        have hq₁_eq2 : α.2 = q₁.2 := hv_q.2.2
        have hq₁_diag_eq := (Finset.mem_gridDiag_iff.mp hq₁_diag).2
        have hq₁_eq : (m + α.2 - (K - 1), α.2) = q₁ := Prod.ext (by omega) hq₁_eq2
        have hKm1_mem : K - 1 ∈ K_set := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            hq₁_eq ▸ hq₁_diag, hq₁_eq ▸ hcq₁_not_main⟩
        exact absurd (Finset.min'_le K_set (K - 1) hKm1_mem) (by omega)
      · exact hh_q
    have hq₂_W : inBlockW c m n (x, α.2) := Or.inr ⟨by omega, hq₂_box, by omega, by omega⟩
    have hK_lt_m : K < m := by have := hK_icc.2; omega
    exact corner_contra hK_lt_m hq_horiz (Or.inr hq₂_W) hq₁_diag hq₂_diag
  · have hKm1_eq : (m - 1) - 1 = m - 2 := by omega
    exact corner_contra (K := m - 1) (by omega) hh (Or.inr hα_W) (hKm1_eq ▸ hβ_diag) hα_diag

end ThreeColorsMainDiag

end Papers.arxiv_2301_10349

end
