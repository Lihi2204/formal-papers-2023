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

public import Papers.arxiv_2301_10349.JumpDistance

/-!
# Elimination of Jumps for Four or More Main-Diagonal Colors

This module completes the jump-elimination analysis of Section  for exact,
rainbow-free $(m + n + 1)$-colorings of $[m] \times [n]$:

1. **Diagonal relation `2 * m - t = b`** (`lem_2m_sub_t_eq_b`): shows that any jump
   $\alpha + \delta = \beta$ ($\alpha \in D_a$, $\beta \in D_b$, $\delta \in D_t$) between
   distinct non-main colors satisfies $2m - t = b$.
2. **General No-Jumps Theorem** (`thm_nojumpsever`): proves that no jumps exist between
   elements $\alpha, \beta \in [m] \times [n]$ with $c(\alpha), c(\beta) \notin c(D_m)$ and
   $c(\alpha) \ne c(\beta)$ for $3 \le m \le n$.
3. **Small-Grid Jump Corollary** (`cor_m_lt_10`): deduces the full statement of
   Corollary  for all $m \le n$.

## Main declarations

- `lem_2m_sub_t_eq_b`, `thm_nojumpsever`, `cor_m_lt_10`.

## Source correspondence

Corresponds to Corollary , Lemma , and
Theorem  of Section  in
`FinalDraftJan2023_2.tex`.

## Formalization Notes

- Corollary  (`cor_m_lt_10`) omits $3 \le m$ in its hypothesis (`m ≤ n`); for
  $m \le 2$, `[m] × [n]` already has no jumps between distinct non-main colors in an exact
  rainbow-free `(m + n + 1)`-coloring (`gridBox 0`, row-1 constancy for `m = 1`, and
  `cor_m_eq_two` for `m = 2`), while `thm_nojumpsever` closes `3 ≤ m ≤ n` without relying on
  the unproved `n ≤ 13` bound.
-/

@[expose] public section

namespace Papers.arxiv_2301_10349

section FourOrMoreColorsNoJumps

private theorem not_rainbow_of_free_nojump {m n : ℕ} {c : ℕ × ℕ → ℕ}
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {x y z : ℕ × ℕ} (hx : x ∈ Finset.gridBox m n) (hy : y ∈ Finset.gridBox m n)
    (hz : z ∈ Finset.gridBox m n) (hsum : x + y = z) :
    c x = c y ∨ c x = c z ∨ c y = c z := by
  rw [Finset.isRainbowAddFree_iff] at hfree
  by_contra! hne
  exact hfree x hx y hy z hz ⟨hsum, hne.1, hne.2.1, hne.2.2⟩

private theorem exists_point_of_isContributingDiag_nojump {c : ℕ × ℕ → ℕ} {m n k : ℕ}
    (h : IsContributingDiag c m n k) :
    ∃ p ∈ Finset.gridDiag m n k, c p ∉ diagColorSet c m n m := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨p, hp, rfl⟩ := mem_diagColorSet_iff.mp (Finset.mem_sdiff.mp hx.2.2.1).1
  exact ⟨p, hp, hx.notMem_main⟩

private lemma jump_mirror_mem_aux {m n a b t d' α₁ α₂ β₁ β₂ : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ m + n - 1)
    (hb1 : 1 ≤ b) (hb2 : b ≤ m + n - 1)
    (ham : a ≠ m) (hbm : b ≠ m) (hd'b : d' ≠ b)
    (hta : t = a) (hb_eq : b = a + t - m) (hmt : m < a + t) (hd'_def : d' = 2 * m - t)
    (hd'1 : 1 ≤ d') (hd'l : m + α₂ < d' + β₁) (hd'u : d' + α₁ < m + β₂)
    (ea : α₁ + a = m + α₂) (eb : β₁ + b = m + β₂)
    (hα1_1 : 1 ≤ α₁) (hα2_1 : 1 ≤ α₂) (hβ1 : β₁ ≤ m) (hβ2 : β₂ ≤ n) :
    (1 ≤ a + b - d' ∧ a + b - d' ≤ m + n - 1) ∧
      m + α₂ < (a + b - d') + β₁ ∧ (a + b - d') + α₁ < m + β₂ ∧
      a + b - d' ≠ a ∧ a + b - d' ≠ b ∧ a + b - d' ≠ m ∧ a + b - d' ≠ d' := by
  omega

private lemma diag_add_d'_eq_main_aux {m a t d' g γ₁ γ₂ : ℕ}
    (hd'1 : 1 ≤ d') (hta : t = a) (hd'_def : d' = 2 * m - t) (hm_lt : m < a + d')
    (e1 : γ₁ + g = m + γ₂) (e2 : γ₁ + (a + d' - m) = m + γ₂) :
    g = m := by
  omega

private lemma lem_2m_sub_t_eq_b_elim_aux {m a b t g : ℕ}
    (hta : t = a) (hmt : m < a + t) (hb_eq : b = a + t - m) :
    (g = 2 * a - m → g = b) ∧ (2 * g = b + m → g = a) := by
  omega

private lemma jump_sum_seven_of_t_mem_aux {m a b t α₁ α₂ β₁ β₂ δ₁ δ₂ : ℕ}
    (hm : 8 ≤ m) (hm10 : m ≤ 10)
    (h5 : 5 ≤ δ₁ + δ₂) (h7 : δ₁ + δ₂ ≤ 7)
    (hf : α₁ + δ₁ = β₁) (hs : α₂ + δ₂ = β₂)
    (ea : α₁ + a = m + α₂) (eb : β₁ + b = m + β₂) (ed : δ₁ + t = m + δ₂)
    (hmt : m < a + t) (hb_eq : b = a + t - m) (hb2m : 2 * m - t = b)
    (ham : a ≠ m) (hbm : b ≠ m) (htm : t ≠ m) (hbt : b ≠ t)
    (htl : m + α₂ < t + β₁) (htu : t + α₁ < m + β₂) :
    δ₁ + δ₂ = 7 := by
  omega

private lemma nojump_case_alpha_aux {m n a b t g α₁ α₂ β₁ β₂ δ₁ δ₂ : ℕ}
    (hmn : m ≤ n) (hm : 8 ≤ m) (hδ1 : 1 ≤ δ₁) (hδ2 : 1 ≤ δ₂)
    (h5 : 5 ≤ δ₁ + δ₂) (h7 : δ₁ + δ₂ ≤ 7)
    (hf : α₁ + δ₁ = β₁) (hs : α₂ + δ₂ = β₂)
    (ea : α₁ + a = m + α₂) (eb : β₁ + b = m + β₂) (ed : δ₁ + t = m + δ₂)
    (hmt : m < a + t) (hb_eq : b = a + t - m) (hb2m : 2 * m - t = b)
    (hg1 : 1 ≤ g) (hg_alpha : g = 2 * a - m)
    (hgl : m + α₂ < g + β₁) (hgu : g + α₁ < m + β₂) (hgm : g ≠ m) :
    (a = m + 2 ∧ b = m + 1 ∧ g = m + 4 ∧ t = m - 1 ∧
      1 ≤ m + 3 ∧ m + 3 ≤ m + n - 1 ∧
      m + α₂ < (m + 3) + β₁ ∧ (m + 3) + α₁ < m + β₂ ∧
      m + 3 ≠ a ∧ m + 3 ≠ b ∧ m + 3 ≠ m ∧ m + 3 ≠ t ∧
      m + 3 ≠ 2 * a - m ∧ 2 * (m + 3) ≠ b + m) ∨
    (a = m - 2 ∧ b = m - 1 ∧ g = m - 4 ∧ t = m + 1 ∧
      1 ≤ m - 3 ∧ m - 3 ≤ m + n - 1 ∧
      m + α₂ < (m - 3) + β₁ ∧ (m - 3) + α₁ < m + β₂ ∧
      m - 3 ≠ a ∧ m - 3 ≠ b ∧ m - 3 ≠ m ∧ m - 3 ≠ t ∧
      m - 3 ≠ 2 * a - m ∧ 2 * (m - 3) ≠ b + m) := by
  rcases lt_or_gt_of_ne hgm with hlt | hgt
  · right; omega
  · left; omega

private lemma nojump_case_beta_aux {m n a b t g α₁ α₂ β₁ β₂ δ₁ δ₂ : ℕ}
    (hmn : m ≤ n) (hm : 8 ≤ m) (h7 : δ₁ + δ₂ ≤ 7)
    (hf : α₁ + δ₁ = β₁) (hs : α₂ + δ₂ = β₂)
    (ea : α₁ + a = m + α₂) (eb : β₁ + b = m + β₂) (ed : δ₁ + t = m + δ₂)
    (hmt : m < a + t) (hb_eq : b = a + t - m) (hb2m : 2 * m - t = b)
    (hg_beta : 2 * g = b + m)
    (hgl : m + α₂ < g + β₁) (hgu : g + α₁ < m + β₂) (hgm : g ≠ m) :
    (a = m + 4 ∧ b = m + 2 ∧ t = m - 2 ∧ g = m + 1 ∧
      1 ≤ m + 3 ∧ m + 3 ≤ m + n - 1 ∧
      m + α₂ < (m + 3) + β₁ ∧ (m + 3) + α₁ < m + β₂ ∧
      m + 3 ≠ a ∧ m + 3 ≠ b ∧ m + 3 ≠ m ∧ m + 3 ≠ t ∧
      m + 3 ≠ 2 * a - m ∧ 2 * (m + 3) ≠ b + m) ∨
    (a = m - 4 ∧ b = m - 2 ∧ t = m + 2 ∧ g = m - 1 ∧
      1 ≤ m - 3 ∧ m - 3 ≤ m + n - 1 ∧
      m + α₂ < (m - 3) + β₁ ∧ (m - 3) + α₁ < m + β₂ ∧
      m - 3 ≠ a ∧ m - 3 ≠ b ∧ m - 3 ≠ m ∧ m - 3 ≠ t ∧
      m - 3 ≠ 2 * a - m ∧ 2 * (m - 3) ≠ b + m) := by
  rcases lt_or_gt_of_ne hgm with hlt | hgt
  · right; omega
  · left; omega

/-- **Diagonal Relation `2 * m - t = b` Lemma** (Lemma ): if `c` is an exact,
rainbow-free `(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`) and `α ∈ D_a`, `β ∈ D_b`,
`δ ∈ D_t` form a jump `α + δ = β` with `c α, c β ∉ c(D_m)` and `c α ≠ c β`, then
`2 * m - t = b`. -/
theorem lem_2m_sub_t_eq_b {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hδ : δ ∈ Finset.gridBox m n) (hjump : IsJump α β) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) :
    2 * m - (m + δ.2 - δ.1) = m + β.2 - β.1 := by
  classical
  obtain ⟨hm10, hcard4, _, hδ7⟩ :=
    cor_m_le_10_of_jump hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne
  have hs4_le : mainFirstIndex c m 4 ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 4) (by omega))).2
  have hs4_ge : 8 ≤ mainFirstIndex c m 4 := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 4) (by omega)
    simpa using hpow
  set s₄ := mainFirstIndex c m 4
  have hdiag := jump_diag_spec hmn hfree hα hβ hδ hsum hcα hcβ hne
  dsimp only at hdiag
  set a := m + α.2 - α.1
  set b := m + β.2 - β.1
  set t := m + δ.2 - δ.1
  obtain ⟨⟨ha_icc, hα_diag⟩, ⟨hb_icc, hβ_diag⟩, ⟨ht_icc, hδ_diag⟩,
    ham, hbm, hab, hcδ_or, hcδ, htm, hmt, hb_eq, htb⟩ := hdiag
  by_contra hne_d
  set d' := 2 * m - t
  rcases Finset.mem_gridBox_iff.mp hδ with ⟨hδ1, hδm, hδ2, hδn⟩
  have hd'_icc : d' ∈ Finset.Icc 1 (m + n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hd'm : d' ≠ m := by omega
  have hd'a : d' ≠ a := by omega
  have hd'b : d' ≠ b := hne_d
  have hs4_box : (s₄, s₄) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, hs4_le, by omega, hs4_le.trans hmn⟩
  have hs4_mem : c (s₄, s₄) ∈ diagColorSet c m n m :=
    Finset.mem_image_of_mem c ((Finset.mem_gridDiag_main_iff hmn).mpr
      ⟨s₄, Finset.mem_Icc.mpr ⟨by omega, hs4_le⟩, rfl⟩)
  have hς_box : (s₄ - δ.1, s₄ - δ.2) ∈ Finset.gridBox m n :=
    Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hς_diag : (s₄ - δ.1, s₄ - δ.2) ∈ Finset.gridDiag m n d' :=
    Finset.mem_gridDiag_iff.mpr ⟨hς_box, by dsimp; omega⟩
  have hsum_ς : δ + (s₄ - δ.1, s₄ - δ.2) = (s₄, s₄) :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hcς_or : c (s₄ - δ.1, s₄ - δ.2) = c δ ∨ c (s₄ - δ.1, s₄ - δ.2) = c (s₄, s₄) := by
    rcases not_rainbow_of_free_nojump hfree hδ hς_box hs4_box hsum_ς with h | h | h
    · exact Or.inl h.symm
    · exact False.elim (hcδ (h ▸ hs4_mem))
    · exact Or.inr h
  have hd'_all_main : c (s₄ - δ.1, s₄ - δ.2) = c (s₄, s₄) →
      ∀ ρ ∈ Finset.gridDiag m n d', c ρ ∈ diagColorSet c m n m := by
    intro hcs4 ρ hρ_diag
    by_contra hρ_not_main
    obtain ⟨hρ_box, hρ_eq⟩ := Finset.mem_gridDiag_iff.mp hρ_diag
    rcases Finset.mem_gridBox_iff.mp hρ_box with ⟨hp1, hpm, hp2, hpn⟩
    have hck_aux : ∀ k, 1 ≤ k → k < s₄ →
        c (k, k) ∈ diagColorSet c m n m ∧ c (k, k) ≠ c (s₄, s₄) := by
      intro k hk1 hks4
      have hck_mem : c (k, k) ∈ ({c (mainFirstIndex c m 1, mainFirstIndex c m 1),
          c (mainFirstIndex c m 2, mainFirstIndex c m 2),
          c (mainFirstIndex c m 3, mainFirstIndex c m 3)} : Finset ℕ) := by
        have hmem := c_diag_mem_of_lt_mainFirstIndex (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) hks4
        have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
        rw [hIcc, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at hmem
        exact hmem
      refine ⟨Finset.mem_image_of_mem c ((Finset.mem_gridDiag_main_iff hmn).mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, rfl⟩), ?_⟩
      rcases Finset.mem_insert.mp hck_mem with hk' | hk'
      · rw [hk']
        exact c_mainFirstIndex_ne c hmn (by decide : 1 ≤ 1) (by omega)
          (by decide : 1 ≤ 4) (by omega) (by decide : 1 ≠ 4)
      · rcases Finset.mem_insert.mp hk' with hk' | hk'
        · rw [hk']
          exact c_mainFirstIndex_ne c hmn (by decide : 1 ≤ 2) (by omega)
            (by decide : 1 ≤ 4) (by omega) (by decide : 2 ≠ 4)
        · rw [Finset.mem_singleton.mp hk']
          exact c_mainFirstIndex_ne c hmn (by decide : 1 ≤ 3) (by omega)
            (by decide : 1 ≤ 4) (by omega) (by decide : 3 ≠ 4)
    rcases lt_trichotomy ρ.1 (s₄ - δ.1) with hlt | hEq | hgt
    · obtain ⟨hck_m, hck_ne⟩ := hck_aux ((s₄ - δ.1) - ρ.1) (by omega) (by omega)
      have hk_box : ((s₄ - δ.1) - ρ.1, (s₄ - δ.1) - ρ.1) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum' : ρ + ((s₄ - δ.1) - ρ.1, (s₄ - δ.1) - ρ.1) = (s₄ - δ.1, s₄ - δ.2) :=
        Prod.ext (by dsimp; omega) (by dsimp; omega)
      rcases not_rainbow_of_free_nojump hfree hρ_box hk_box hς_box hsum' with h | h | h
      · exact hρ_not_main (h ▸ hck_m)
      · exact hρ_not_main ((h.trans hcs4) ▸ hs4_mem)
      · exact hck_ne (h.trans hcs4)
    · have hρς : ρ = (s₄ - δ.1, s₄ - δ.2) := Prod.ext hEq (by omega)
      rw [hρς, hcs4] at hρ_not_main
      exact hρ_not_main hs4_mem
    · have hlt2 : ρ.1 - (s₄ - δ.1) < s₄ := by
        by_contra hge
        have hsum7 : δ.1 + δ.2 = 7 := by omega
        have hδ2_eq : δ.2 = 1 := by omega
        exact not_sum_eq_seven_of_card_eq_four hm hmn hexact hfree hcard4
          hα hβ hδ hjump hsum hcα hcβ hne hsum7 (Or.inr hδ2_eq)
      obtain ⟨hck_m, hck_ne⟩ := hck_aux (ρ.1 - (s₄ - δ.1)) (by omega) hlt2
      have hk_box : (ρ.1 - (s₄ - δ.1), ρ.1 - (s₄ - δ.1)) ∈ Finset.gridBox m n :=
        Finset.mem_gridBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hsum' : (s₄ - δ.1, s₄ - δ.2) + (ρ.1 - (s₄ - δ.1), ρ.1 - (s₄ - δ.1)) = ρ :=
        Prod.ext (by dsimp; omega) (by dsimp; omega)
      rcases not_rainbow_of_free_nojump hfree hς_box hk_box hρ_box hsum' with h | h | h
      · exact hck_ne (h.symm.trans hcs4)
      · exact hρ_not_main ((h.symm.trans hcs4) ▸ hs4_mem)
      · exact hρ_not_main (h ▸ hck_m)
  have hd'_nc_of_s4 : c (s₄ - δ.1, s₄ - δ.2) = c (s₄, s₄) → ¬ IsContributingDiag c m n d' := by
    intro hcs4 hd'_c
    obtain ⟨ρ, hρ_diag, hρ_not_main⟩ := exists_point_of_isContributingDiag_nojump hd'_c
    exact hρ_not_main (hd'_all_main hcs4 ρ hρ_diag)
  have hex_nc : ¬ IsContributingDiag c m n a ∨ ¬ IsContributingDiag c m n b ∨
      ¬ IsContributingDiag c m n d' := by
    rcases hcς_or with hcς_δ | hcς_s4
    · rcases hcδ_or with hcδα | hcδβ
      · by_cases ha_c : IsContributingDiag c m n a
        · obtain ⟨x, hx⟩ := ha_c
          have hx_eq : x = c α := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
            x hx.2.2.1 (c α) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα_diag, hcα⟩)
          right; right
          intro hd'_c
          exact hx.notMem_of_ne hfree hmn hd'_c hd'a
            (hx_eq ▸ hcδα ▸ hcς_δ ▸ Finset.mem_image_of_mem c hς_diag)
        · exact Or.inl ha_c
      · by_cases hb_c : IsContributingDiag c m n b
        · obtain ⟨x, hx⟩ := hb_c
          have hx_eq : x = c β := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
            x hx.2.2.1 (c β) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hβ_diag, hcβ⟩)
          right; right
          intro hd'_c
          exact hx.notMem_of_ne hfree hmn hd'_c hd'b
            (hx_eq ▸ hcδβ ▸ hcς_δ ▸ Finset.mem_image_of_mem c hς_diag)
        · exact Or.inr (Or.inl hb_c)
    · exact Or.inr (Or.inr (hd'_nc_of_s4 hcς_s4))
  let I := (Finset.Icc 1 (m + n - 1)).erase m
  let N := I.filter fun k ↦ ¬ IsContributingDiag c m n k
  have hN_le : N.card ≤ 1 := by
    have hle := lem_ell_minus_three hm hmn hexact hfree
    have hN_eq : ((Finset.Icc 1 (m + n - 1)).filter
        fun k ↦ k ≠ m ∧ ¬ IsContributingDiag c m n k) = N := by
      ext k
      simp only [N, I, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hN_eq, hcard4] at hle
    exact hle
  have hcontrib_out : ∀ k ∈ I, k ≠ a → k ≠ b → k ≠ d' → IsContributingDiag c m n k := by
    intro k hk hka hkb hkd'
    by_contra hk_nc
    have hkN : k ∈ N := Finset.mem_filter.mpr ⟨hk, hk_nc⟩
    rcases hex_nc with ha_nc | hb_nc | hd'_nc
    · exact hka (Finset.card_le_one.mp hN_le k hkN a
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, ha_nc⟩))
    · exact hkb (Finset.card_le_one.mp hN_le k hkN b
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, hb_nc⟩))
    · exact hkd' (Finset.card_le_one.mp hN_le k hkN d'
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hd'm, hd'_icc⟩, hd'_nc⟩))
  have hta : t = a := by
    by_contra hta
    have htI : t ∈ I := Finset.mem_erase.mpr ⟨htm, ht_icc⟩
    obtain ⟨z, hz⟩ := hcontrib_out t htI hta htb (by omega : t ≠ d')
    have hz_eq : z = c δ := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
      z hz.2.2.1 (c δ) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hδ_diag, hcδ⟩)
    have hab_nc : ¬ IsContributingDiag c m n a ∨ ¬ IsContributingDiag c m n b := by
      rcases hcδ_or with hcδα | hcδβ
      · left
        intro ha_c
        exact hz.notMem_of_ne hfree hmn ha_c (Ne.symm hta)
          (hz_eq ▸ hcδα ▸ Finset.mem_image_of_mem c hα_diag)
      · right
        intro hb_c
        exact hz.notMem_of_ne hfree hmn hb_c htb.symm
          (hz_eq ▸ hcδβ ▸ Finset.mem_image_of_mem c hβ_diag)
    have hd'_c : IsContributingDiag c m n d' := by
      by_contra hd'_nc
      have hd'N : d' ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hd'm, hd'_icc⟩, hd'_nc⟩
      rcases hab_nc with ha_nc | hb_nc
      · exact hd'a (Finset.card_le_one.mp hN_le d' hd'N a
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, ha_nc⟩))
      · exact hd'b (Finset.card_le_one.mp hN_le d' hd'N b
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, hb_nc⟩))
    have hcs_eq : c (s₄ - δ.1, s₄ - δ.2) = c δ :=
      hcς_or.resolve_right (fun h ↦ hd'_nc_of_s4 h hd'_c)
    exact hz.notMem_of_ne hfree hmn hd'_c (by omega : d' ≠ t)
      (hz_eq ▸ hcs_eq ▸ Finset.mem_image_of_mem c hς_diag)
  have hno_αβ_of_contrib : ∀ {k} {p : ℕ × ℕ},
      IsContributingDiag c m n k → p ∈ Finset.gridDiag m n k →
      c p ∉ diagColorSet c m n m → k ≠ d' →
      (k ≠ a → c p ≠ c α) ∧ (k ≠ b → c p ≠ c β) := by
    intro k p hkc hp_diag hcp hkd'
    obtain ⟨w, hw⟩ := hkc
    have hw_eq : w = c p := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
      w hw.2.2.1 (c p) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hp_diag, hcp⟩)
    refine ⟨fun hka hEq ↦ ?_, fun hkb hEq ↦ ?_⟩
    · by_cases ha_c : IsContributingDiag c m n a
      · exact hw.notMem_of_ne hfree hmn ha_c hka.symm
          (hw_eq ▸ hEq ▸ Finset.mem_image_of_mem c hα_diag)
      · have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, ha_c⟩
        have hb_c : IsContributingDiag c m n b := by
          by_contra hb_nc
          exact hab (Finset.card_le_one.mp hN_le a haN b
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, hb_nc⟩))
        have hd'_c : IsContributingDiag c m n d' := by
          by_contra hd'_nc
          exact hd'a.symm (Finset.card_le_one.mp hN_le a haN d'
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hd'm, hd'_icc⟩, hd'_nc⟩))
        have hcs_eq : c (s₄ - δ.1, s₄ - δ.2) = c δ :=
          hcς_or.resolve_right (fun h ↦ hd'_nc_of_s4 h hd'_c)
        rcases hcδ_or with hcδα | hcδβ
        · exact hw.notMem_of_ne hfree hmn hd'_c hkd'.symm
            (hw_eq ▸ hEq ▸ hcδα ▸ hcs_eq ▸ Finset.mem_image_of_mem c hς_diag)
        · obtain ⟨u, hu⟩ := hb_c
          have hu_eq : u = c β := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
            u hu.2.2.1 (c β) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hβ_diag, hcβ⟩)
          exact hu.notMem_of_ne hfree hmn hd'_c hd'b
            (hu_eq ▸ hcδβ ▸ hcs_eq ▸ Finset.mem_image_of_mem c hς_diag)
    · by_cases hb_c : IsContributingDiag c m n b
      · exact hw.notMem_of_ne hfree hmn hb_c hkb.symm
          (hw_eq ▸ hEq ▸ Finset.mem_image_of_mem c hβ_diag)
      · have hbN : b ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, hb_c⟩
        have ha_c : IsContributingDiag c m n a := by
          by_contra ha_nc
          exact hab.symm (Finset.card_le_one.mp hN_le b hbN a
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, ha_nc⟩))
        have hd'_c : IsContributingDiag c m n d' := by
          by_contra hd'_nc
          exact hd'b.symm (Finset.card_le_one.mp hN_le b hbN d'
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hd'm, hd'_icc⟩, hd'_nc⟩))
        have hcs_eq : c (s₄ - δ.1, s₄ - δ.2) = c δ :=
          hcς_or.resolve_right (fun h ↦ hd'_nc_of_s4 h hd'_c)
        rcases hcδ_or with hcδα | hcδβ
        · obtain ⟨u, hu⟩ := ha_c
          have hu_eq : u = c α := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
            u hu.2.2.1 (c α) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα_diag, hcα⟩)
          exact hu.notMem_of_ne hfree hmn hd'_c hd'a
            (hu_eq ▸ hcδα ▸ hcs_eq ▸ Finset.mem_image_of_mem c hς_diag)
        · exact hw.notMem_of_ne hfree hmn hd'_c hkd'.symm
            (hw_eq ▸ hEq ▸ hcδβ ▸ hcs_eq ▸ Finset.mem_image_of_mem c hς_diag)
  let S := jumpS m n a b α β
  have hS_ge1 : 1 ≤ S.card := by
    have h1 : δ.1 + δ.2 ≤ S.card + 4 :=
      (prop_upperboundjumps_aux hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne).1
    omega
  have hex_g : ∃ g ∈ S, g ≠ d' := by
    by_cases hd'S : d' ∈ S
    · have hd'S' := mem_jumpS_iff.mp hd'S
      have e_a := (Finset.mem_gridDiag_iff.mp hα_diag).2
      have e_b := (Finset.mem_gridDiag_iff.mp hβ_diag).2
      have hα_box := Finset.mem_gridBox_iff.mp hα
      have hβ_box := Finset.mem_gridBox_iff.mp hβ
      have ha_bds := Finset.mem_Icc.mp ha_icc
      have hb_bds := Finset.mem_Icc.mp hb_icc
      have hd'_bds := Finset.mem_Icc.mp hd'S'.1
      rw [isJump_iff] at hjump
      have hmir := jump_mirror_mem_aux ha_bds.1 ha_bds.2 hb_bds.1 hb_bds.2
        ham hbm hd'b hta hb_eq hmt rfl hd'_bds.1
        hd'S'.2.1 hd'S'.2.2.1 e_a e_b hα_box.1 hα_box.2.2.1 hβ_box.2.1 hβ_box.2.2.2
      exact ⟨a + b - d', mem_jumpS_iff.mpr ⟨Finset.mem_Icc.mpr hmir.1,
        hmir.2.1, hmir.2.2.1, hmir.2.2.2.1, hmir.2.2.2.2.1, hmir.2.2.2.2.2.1⟩,
        hmir.2.2.2.2.2.2⟩
    · obtain ⟨g, hgS⟩ := Finset.card_pos.mp hS_ge1
      exact ⟨g, hgS, fun h ↦ hd'S (h ▸ hgS)⟩
  obtain ⟨g, hgS, hgd'⟩ := hex_g
  have hg_mem := mem_jumpS_iff.mp hgS
  have hgI : g ∈ I := Finset.mem_erase.mpr ⟨hg_mem.2.2.2.2.2, hg_mem.1⟩
  have hg_contrib := hcontrib_out g hgI hg_mem.2.2.2.1 hg_mem.2.2.2.2.1 hgd'
  obtain ⟨γ, hγ_diag, hcγ⟩ := exists_point_of_isContributingDiag_nojump hg_contrib
  have hγ_box : γ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ_diag).1
  have hno_αβ := hno_αβ_of_contrib hg_contrib hγ_diag hcγ hgd'
  have hcγα : c γ ≠ c α := hno_αβ.1 hg_mem.2.2.2.1
  have hcγβ : c γ ≠ c β := hno_αβ.2 hg_mem.2.2.2.2.1
  have hex_z : ∃ z ∈ Finset.Icc 1 (m + n - 1), ∃ ζ ∈ Finset.gridDiag m n z,
      α + ζ = γ ∨ γ + ζ = β := by
    rcases isJump_of_mem_jumpS hα_diag hβ_diag hγ_diag hjump hgS with hj1 | hj2
    · obtain ⟨ζ, hζ_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hα hγ_box).mp hj1
      obtain ⟨hz_icc, hζ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hζ_box
      exact ⟨m + ζ.2 - ζ.1, hz_icc, ζ, hζ_diag, Or.inl hsum'⟩
    · obtain ⟨ζ, hζ_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hγ_box hβ).mp hj2
      obtain ⟨hz_icc, hζ_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hζ_box
      exact ⟨m + ζ.2 - ζ.1, hz_icc, ζ, hζ_diag, Or.inr hsum'⟩
  obtain ⟨z, hz_icc, ζ, hζ_diag, hrel⟩ := hex_z
  have hζ_box : ζ ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hζ_diag).1
  have hcζ_or : c ζ = c α ∨ c ζ = c β ∨ c ζ = c γ := by
    rcases hrel with hsum' | hsum'
    · rcases not_rainbow_of_free_nojump hfree hα hζ_box hγ_box hsum' with h | h | h
      · exact Or.inl h.symm
      · exact False.elim (hcγα h.symm)
      · exact Or.inr (Or.inr h)
    · rcases not_rainbow_of_free_nojump hfree hγ_box hζ_box hβ hsum' with h | h | h
      · exact Or.inr (Or.inr h.symm)
      · exact False.elim (hcγβ h)
      · exact Or.inr (Or.inl h)
  have hcζ : c ζ ∉ diagColorSet c m n m := by
    rcases hcζ_or with h | h | h <;> rw [h] <;> assumption
  have hzm : z ≠ m := by
    intro hzm
    exact hcζ (Finset.mem_image_of_mem c (hzm ▸ hζ_diag))
  have hz_mem : z ∈ ({a, b, t, m, g, d'} : Finset ℕ) := by
    by_contra hz_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    obtain ⟨hza, hzb, hzt, _, hzg, hzd'⟩ := hz_not
    have hz_contrib := hcontrib_out z (Finset.mem_erase.mpr ⟨hzm, hz_icc⟩) hza hzb hzd'
    obtain ⟨hno_α', hno_β'⟩ := hno_αβ_of_contrib hz_contrib hζ_diag hcζ hzd'
    rcases hcζ_or with h | h | h
    · exact hno_α' hza h
    · exact hno_β' hzb h
    · obtain ⟨w, hw⟩ := hz_contrib
      have hw_eq : w = c ζ := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
        w hw.2.2.1 (c ζ) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζ_diag, hcζ⟩)
      exact hw.notMem_of_ne hfree hmn hg_contrib (Ne.symm hzg)
        (hw_eq ▸ h ▸ Finset.mem_image_of_mem c hγ_diag)
  by_cases hzd' : z = d'
  · have hζ_d' : ζ ∈ Finset.gridDiag m n d' := hzd' ▸ hζ_diag
    rcases hrel with hsum' | hsum'
    · obtain ⟨hm_lt, hmem'⟩ := Finset.gridDiag_add_mem hα_diag hζ_d' (hsum' ▸ hγ_box)
      have e1 := (Finset.mem_gridDiag_iff.mp hγ_diag).2
      have e2 := (Finset.mem_gridDiag_iff.mp (hsum' ▸ hmem')).2
      exact hg_mem.2.2.2.2.2
        (diag_add_d'_eq_main_aux (Finset.mem_Icc.mp hd'_icc).1 hta rfl hm_lt e1 e2)
    · have hcs_eq : c (s₄ - δ.1, s₄ - δ.2) = c δ :=
        hcς_or.resolve_right (fun h ↦ hcζ (hd'_all_main h ζ hζ_d'))
      have hζ_eq : c ζ = c δ := by
        have hle := lem_one_distinct_color (x := d') hfree hmn
        have h1 : c ζ ∈ diagColorSet c m n d' \ diagColorSet c m n m :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζ_d', hcζ⟩
        have h2 : c δ ∈ diagColorSet c m n d' \ diagColorSet c m n m :=
          Finset.mem_sdiff.mpr ⟨hcs_eq ▸ Finset.mem_image_of_mem c hς_diag, hcδ⟩
        exact Finset.card_le_one.mp hle (c ζ) h1 (c δ) h2
      rcases hcδ_or with hcδα | hcδβ
      · have hζ_eq' : c ζ = c α := hζ_eq.trans hcδα
        rcases hcζ_or with h | h | h
        · exact absurd hsum' (by
            intro _
            rcases not_rainbow_of_free_nojump hfree hγ_box hζ_box hβ hsum' with h1 | h1 | h1
            · exact hcγα (h1.trans hζ_eq')
            · exact hcγβ h1
            · exact hne (hζ_eq'.symm.trans h1))
        · exact hne (hζ_eq'.symm.trans h)
        · exact hcγα (h.symm.trans hζ_eq')
      · have hle := lem_one_distinct_color (x := a) hfree hmn
        have h1 : c α ∈ diagColorSet c m n a \ diagColorSet c m n m :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα_diag, hcα⟩
        have h2 : c β ∈ diagColorSet c m n a \ diagColorSet c m n m :=
          Finset.mem_sdiff.mpr ⟨hcδβ ▸ hta ▸ Finset.mem_image_of_mem c hδ_diag, hcβ⟩
        exact hne (Finset.card_le_one.mp hle (c α) h1 (c β) h2)
  · have hz5 : z ∈ ({a, b, t, m, g} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem ⊢
      rcases hz_mem with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact False.elim (hzd' h)
    rcases hrel with hsum' | hsum'
    · have hg_eq := (lem_jump_with_alpha_eq hmn hfree hα_diag hβ_diag hδ_diag hsum hcα hcβ hne
        hγ_diag hζ_diag hsum' hcγ hcγα hcγβ hz5).2.2
      exact hg_mem.2.2.2.2.1 ((lem_2m_sub_t_eq_b_elim_aux hta hmt hb_eq).1 hg_eq)
    · have h2g := (lem_jump_with_beta_eq hmn hfree hα_diag hβ_diag hδ_diag hsum hcα hcβ hne
        hγ_diag hζ_diag hsum' hcγ hcγα hcγβ hz5).2.2
      exact hg_mem.2.2.2.1 ((lem_2m_sub_t_eq_b_elim_aux hta hmt hb_eq).2 h2g)

/-- **General No-Jumps Theorem** (Theorem ): in any exact, rainbow-free
`(m + n + 1)`-coloring of `[m] × [n]` (`3 ≤ m ≤ n`), there are no jumps between elements
`α, β ∈ [m] × [n]` with `c α, c β ∉ c(D_m)` and `c α ≠ c β`. -/
theorem thm_nojumpsever {c : ℕ × ℕ → ℕ} {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hjump : IsJump α β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) : False := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := (isJump_iff_exists_add_gridBox hα hβ).mp hjump
  obtain ⟨hm10, hcard4, hδ5, hδ7⟩ :=
    cor_m_le_10_of_jump hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne
  have hs4_le : mainFirstIndex c m 4 ≤ m :=
    (Finset.mem_Icc.mp (mainFirstIndex_mem_Icc c hmn (by decide : 1 ≤ 4) (by omega))).2
  have hs4_ge : 8 ≤ mainFirstIndex c m 4 := by
    have hpow := two_pow_sub_one_le_mainFirstIndex hfree hmn (by decide : 1 ≤ 4) (by omega)
    simpa using hpow
  have hm8 : 8 ≤ m := by omega
  have hdiag := jump_diag_spec hmn hfree hα hβ hδ hsum hcα hcβ hne
  dsimp only at hdiag
  set a := m + α.2 - α.1
  set b := m + β.2 - β.1
  set t := m + δ.2 - δ.1
  obtain ⟨⟨ha_icc, hα_diag⟩, ⟨hb_icc, hβ_diag⟩, ⟨ht_icc, hδ_diag⟩,
    ham, hbm, hab, hcδ_or, hcδ, htm, hmt, hb_eq, htb⟩ := hdiag
  have hb_2m_t : 2 * m - t = b :=
    lem_2m_sub_t_eq_b hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne
  have hbt : b ≠ t := htb.symm
  have hat : a ≠ t := by omega
  let I := (Finset.Icc 1 (m + n - 1)).erase m
  let N := I.filter fun k ↦ ¬ IsContributingDiag c m n k
  have hN_le : N.card ≤ 1 := by
    have hle := lem_ell_minus_three hm hmn hexact hfree
    have hN_eq : ((Finset.Icc 1 (m + n - 1)).filter
        fun k ↦ k ≠ m ∧ ¬ IsContributingDiag c m n k) = N := by
      ext k
      simp only [N, I, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hN_eq, hcard4] at hle
    exact hle
  have hex_abt_nc : ¬ IsContributingDiag c m n a ∨ ¬ IsContributingDiag c m n b ∨
      ¬ IsContributingDiag c m n t := by
    by_contra! hall
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hall
    have hx_eq : x = c α := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
      x hx.2.2.1 (c α) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα_diag, hcα⟩)
    have hy_eq : y = c β := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
      y hy.2.2.1 (c β) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hβ_diag, hcβ⟩)
    have hz_eq : z = c δ := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
      z hz.2.2.1 (c δ) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hδ_diag, hcδ⟩)
    rcases hcδ_or with h | h
    · exact hat (hx.diag_eq_of_color ((hz_eq.trans (h.trans hx_eq.symm)) ▸ hz))
    · exact hbt (hy.diag_eq_of_color ((hz_eq.trans (h.trans hy_eq.symm)) ▸ hz))
  have hcontrib_out : ∀ k ∈ I, k ≠ a → k ≠ b → k ≠ t → IsContributingDiag c m n k := by
    intro k hk hka hkb hkt
    by_contra hk_nc
    have hkN : k ∈ N := Finset.mem_filter.mpr ⟨hk, hk_nc⟩
    rcases hex_abt_nc with ha_nc | hb_nc | ht_nc
    · exact hka (Finset.card_le_one.mp hN_le k hkN a
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, ha_nc⟩))
    · exact hkb (Finset.card_le_one.mp hN_le k hkN b
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, hb_nc⟩))
    · exact hkt (Finset.card_le_one.mp hN_le k hkN t
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htm, ht_icc⟩, ht_nc⟩))
  have hno_αβ_out : ∀ k ∈ I, k ≠ a → k ≠ b → k ≠ t →
      c α ∉ diagColorSet c m n k ∧ c β ∉ diagColorSet c m n k := by
    intro k hk hka hkb hkt
    have hkc := hcontrib_out k hk hka hkb hkt
    refine ⟨fun hkα ↦ ?_, fun hkβ ↦ ?_⟩
    · by_cases ha_c : IsContributingDiag c m n a
      · obtain ⟨x, hx⟩ := ha_c
        have hx_eq : x = c α := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
          x hx.2.2.1 (c α) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα_diag, hcα⟩)
        exact hx.notMem_of_ne hfree hmn hkc hka (hx_eq ▸ hkα)
      · have ht_c : IsContributingDiag c m n t := by
          by_contra ht_nc
          exact hat (Finset.card_le_one.mp hN_le
            a (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, ha_c⟩)
            t (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htm, ht_icc⟩, ht_nc⟩))
        have hb_c : IsContributingDiag c m n b := by
          by_contra hb_nc
          exact hab (Finset.card_le_one.mp hN_le
            a (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, ha_c⟩)
            b (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, hb_nc⟩))
        obtain ⟨z, hz⟩ := ht_c
        obtain ⟨y, hy⟩ := hb_c
        have hz_eq : z = c δ := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
          z hz.2.2.1 (c δ) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hδ_diag, hcδ⟩)
        have hy_eq : y = c β := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
          y hy.2.2.1 (c β) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hβ_diag, hcβ⟩)
        have hcδα : c δ = c α := hcδ_or.resolve_right (fun h ↦
          hbt (hy.diag_eq_of_color ((hz_eq.trans (h.trans hy_eq.symm)) ▸ hz)))
        exact hz.notMem_of_ne hfree hmn hkc hkt (hz_eq ▸ hcδα ▸ hkα)
    · by_cases hb_c : IsContributingDiag c m n b
      · obtain ⟨y, hy⟩ := hb_c
        have hy_eq : y = c β := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
          y hy.2.2.1 (c β) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hβ_diag, hcβ⟩)
        exact hy.notMem_of_ne hfree hmn hkc hkb (hy_eq ▸ hkβ)
      · have ht_c : IsContributingDiag c m n t := by
          by_contra ht_nc
          exact hbt (Finset.card_le_one.mp hN_le
            b (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, hb_c⟩)
            t (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htm, ht_icc⟩, ht_nc⟩))
        have ha_c : IsContributingDiag c m n a := by
          by_contra ha_nc
          exact hab.symm (Finset.card_le_one.mp hN_le
            b (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbm, hb_icc⟩, hb_c⟩)
            a (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ham, ha_icc⟩, ha_nc⟩))
        obtain ⟨z, hz⟩ := ht_c
        obtain ⟨x, hx⟩ := ha_c
        have hz_eq : z = c δ := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
          z hz.2.2.1 (c δ) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hδ_diag, hcδ⟩)
        have hx_eq : x = c α := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
          x hx.2.2.1 (c α) (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hα_diag, hcα⟩)
        have hcδβ : c δ = c β := hcδ_or.resolve_left (fun h ↦
          hat (hx.diag_eq_of_color ((hz_eq.trans (h.trans hx_eq.symm)) ▸ hz)))
        exact hz.notMem_of_ne hfree hmn hkc hkt (hz_eq ▸ hcδβ ▸ hkβ)
  let S := jumpS m n a b α β
  have hS_ge1 : 1 ≤ S.card := by
    have h1 : δ.1 + δ.2 ≤ S.card + 4 :=
      (prop_upperboundjumps_aux hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne).1
    omega
  have hjump_S : ∀ g' ∈ S, g' ≠ t → g' = 2 * a - m ∨ 2 * g' = b + m := by
    intro g' hg'S hg't
    have hg'_mem := mem_jumpS_iff.mp hg'S
    have hg'I : g' ∈ I := Finset.mem_erase.mpr ⟨hg'_mem.2.2.2.2.2, hg'_mem.1⟩
    have hg'_contrib := hcontrib_out g' hg'I hg'_mem.2.2.2.1 hg'_mem.2.2.2.2.1 hg't
    obtain ⟨γ', hγ'_diag, hcγ'⟩ := exists_point_of_isContributingDiag_nojump hg'_contrib
    have hγ'_box : γ' ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hγ'_diag).1
    obtain ⟨hno_α', hno_β'⟩ := hno_αβ_out g' hg'I hg'_mem.2.2.2.1 hg'_mem.2.2.2.2.1 hg't
    have hcγ'α : c γ' ≠ c α := fun h ↦ hno_α' (h ▸ Finset.mem_image_of_mem c hγ'_diag)
    have hcγ'β : c γ' ≠ c β := fun h ↦ hno_β' (h ▸ Finset.mem_image_of_mem c hγ'_diag)
    have hex_z' : ∃ z' ∈ Finset.Icc 1 (m + n - 1), ∃ ζ' ∈ Finset.gridDiag m n z',
        α + ζ' = γ' ∨ γ' + ζ' = β := by
      rcases isJump_of_mem_jumpS hα_diag hβ_diag hγ'_diag hjump hg'S with hj1 | hj2
      · obtain ⟨ζ', hζ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hα hγ'_box).mp hj1
        obtain ⟨hz'_icc, hζ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hζ'_box
        exact ⟨m + ζ'.2 - ζ'.1, hz'_icc, ζ', hζ'_diag, Or.inl hsum'⟩
      · obtain ⟨ζ', hζ'_box, hsum'⟩ := (isJump_iff_exists_add_gridBox hγ'_box hβ).mp hj2
        obtain ⟨hz'_icc, hζ'_diag⟩ := Finset.mem_gridDiag_of_mem_gridBox hζ'_box
        exact ⟨m + ζ'.2 - ζ'.1, hz'_icc, ζ', hζ'_diag, Or.inr hsum'⟩
    obtain ⟨z', hz'_icc, ζ', hζ'_diag, hrel'⟩ := hex_z'
    have hζ'_box : ζ' ∈ Finset.gridBox m n := (Finset.mem_gridDiag_iff.mp hζ'_diag).1
    have hcζ'_or : c ζ' = c α ∨ c ζ' = c β ∨ c ζ' = c γ' := by
      rcases hrel' with hsum' | hsum'
      · rcases not_rainbow_of_free_nojump hfree hα hζ'_box hγ'_box hsum' with h | h | h
        · exact Or.inl h.symm
        · exact False.elim (hcγ'α h.symm)
        · exact Or.inr (Or.inr h)
      · rcases not_rainbow_of_free_nojump hfree hγ'_box hζ'_box hβ hsum' with h | h | h
        · exact Or.inr (Or.inr h.symm)
        · exact False.elim (hcγ'β h)
        · exact Or.inr (Or.inl h)
    have hcζ' : c ζ' ∉ diagColorSet c m n m := by
      rcases hcζ'_or with h | h | h <;> rw [h] <;> assumption
    have hz'm : z' ≠ m := by
      intro hEq
      exact hcζ' (Finset.mem_image_of_mem c (hEq ▸ hζ'_diag))
    have hz'5 : z' ∈ ({a, b, t, m, g'} : Finset ℕ) := by
      by_contra hz'_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'_not
      obtain ⟨hz'a, hz'b, hz't, _, hz'g⟩ := hz'_not
      have hz'_contrib := hcontrib_out z' (Finset.mem_erase.mpr ⟨hz'm, hz'_icc⟩) hz'a hz'b hz't
      obtain ⟨w', hw'⟩ := hz'_contrib
      have hw'_eq : w' = c ζ' := Finset.card_le_one.mp (lem_one_distinct_color hfree hmn)
        w' hw'.2.2.1 (c ζ') (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c hζ'_diag, hcζ'⟩)
      obtain ⟨hno_α'', hno_β''⟩ :=
        hno_αβ_out z' (Finset.mem_erase.mpr ⟨hz'm, hz'_icc⟩) hz'a hz'b hz't
      rcases hcζ'_or with h | h | h
      · exact hno_α'' (h ▸ Finset.mem_image_of_mem c hζ'_diag)
      · exact hno_β'' (h ▸ Finset.mem_image_of_mem c hζ'_diag)
      · exact hw'.notMem_of_ne hfree hmn hg'_contrib (Ne.symm hz'g)
          (hw'_eq ▸ h ▸ Finset.mem_image_of_mem c hγ'_diag)
    rcases hrel' with hsum' | hsum'
    · exact Or.inl (lem_jump_with_alpha_eq hmn hfree hα_diag hβ_diag hδ_diag hsum hcα hcβ hne
        hγ'_diag hζ'_diag hsum' hcγ' hcγ'α hcγ'β hz'5).2.2
    · exact Or.inr (lem_jump_with_beta_eq hmn hfree hα_diag hβ_diag hδ_diag hsum hcα hcβ hne
        hγ'_diag hζ'_diag hsum' hcγ' hcγ'α hcγ'β hz'5).2.2
  have e_a := (Finset.mem_gridDiag_iff.mp hα_diag).2
  have e_b := (Finset.mem_gridDiag_iff.mp hβ_diag).2
  have e_d := (Finset.mem_gridDiag_iff.mp hδ_diag).2
  have hα_bds := Finset.mem_gridBox_iff.mp hα
  have hβ_bds := Finset.mem_gridBox_iff.mp hβ
  have hδ_bds := Finset.mem_gridBox_iff.mp hδ
  have hf : α.1 + δ.1 = β.1 := congrArg Prod.fst hsum
  have hs : α.2 + δ.2 = β.2 := congrArg Prod.snd hsum
  have hS_erase_ne : (S.erase t).Nonempty := by
    by_cases htS : t ∈ S
    · have htS_mem := mem_jumpS_iff.mp htS
      have hδ7_eq : δ.1 + δ.2 = 7 := jump_sum_seven_of_t_mem_aux
        hm8 hm10 hδ5 hδ7 hf hs e_a e_b e_d
        hmt hb_eq hb_2m_t ham hbm htm hbt htS_mem.2.1 htS_mem.2.2.1
      have hS3 : 3 ≤ S.card := by
        have h1 : δ.1 + δ.2 ≤ S.card + 4 :=
          (prop_upperboundjumps_aux hm hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne).1
        omega
      have hcard_er := Finset.card_erase_add_one htS
      exact Finset.card_pos.mp (by omega)
    · rw [Finset.erase_eq_of_notMem htS]
      exact Finset.card_pos.mp hS_ge1
  obtain ⟨g, hg_er⟩ := hS_erase_ne
  obtain ⟨hgt, hgS⟩ := Finset.mem_erase.mp hg_er
  have hg_mem := mem_jumpS_iff.mp hgS
  rcases hjump_S g hgS hgt with h_alpha | h_beta
  · rcases nojump_case_alpha_aux hmn hm8 hδ_bds.1 hδ_bds.2.2.1 hδ5 hδ7 hf hs e_a e_b e_d hmt
        hb_eq hb_2m_t (Finset.mem_Icc.mp hg_mem.1).1
        h_alpha hg_mem.2.1 hg_mem.2.2.1 hg_mem.2.2.2.2.2 with
      ⟨_, _, _, _, h1, h2, hl, hu, hne_a, hne_b, hne_m, hne_t, hne_1, hne_2⟩ |
      ⟨_, _, _, _, h1, h2, hl, hu, hne_a, hne_b, hne_m, hne_t, hne_1, hne_2⟩
    · have hg'S : m + 3 ∈ S := mem_jumpS_iff.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hl, hu, hne_a, hne_b, hne_m⟩
      rcases hjump_S (m + 3) hg'S hne_t with hEq | hEq
      · exact hne_1 hEq
      · exact hne_2 hEq
    · have hg'S : m - 3 ∈ S := mem_jumpS_iff.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hl, hu, hne_a, hne_b, hne_m⟩
      rcases hjump_S (m - 3) hg'S hne_t with hEq | hEq
      · exact hne_1 hEq
      · exact hne_2 hEq
  · rcases nojump_case_beta_aux hmn hm8 hδ7 hf hs e_a e_b e_d hmt hb_eq hb_2m_t
        h_beta hg_mem.2.1 hg_mem.2.2.1 hg_mem.2.2.2.2.2 with
      ⟨_, _, _, _, h1, h2, hl, hu, hne_a, hne_b, hne_m, hne_t, hne_1, hne_2⟩ |
      ⟨_, _, _, _, h1, h2, hl, hu, hne_a, hne_b, hne_m, hne_t, hne_1, hne_2⟩
    · have hg'S : m + 3 ∈ S := mem_jumpS_iff.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hl, hu, hne_a, hne_b, hne_m⟩
      rcases hjump_S (m + 3) hg'S hne_t with hEq | hEq
      · exact hne_1 hEq
      · exact hne_2 hEq
    · have hg'S : m - 3 ∈ S := mem_jumpS_iff.mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hl, hu, hne_a, hne_b, hne_m⟩
      rcases hjump_S (m - 3) hg'S hne_t with hEq | hEq
      · exact hne_1 hEq
      · exact hne_2 hEq

/-- **Small-Grid Jump Corollary** (Corollary ): in any exact, rainbow-free
`(m + n + 1)`-coloring of `[m] × [n]` (`m ≤ n`), there are no jumps `α + δ = β` between
distinctly colored non-main elements when `11 ≤ m` or `14 ≤ n`, and when `8 ≤ m ≤ 10`,
`5 ≤ δ.1 + δ.2 ≤ 7`. -/
theorem cor_m_lt_10 {c : ℕ × ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (hexact : (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n + 1)) c)
    (hfree : (Finset.gridBox m n).IsRainbowAddFree c)
    {α β δ : ℕ × ℕ} (hα : α ∈ Finset.gridBox m n) (hβ : β ∈ Finset.gridBox m n)
    (hδ : δ ∈ Finset.gridBox m n) (hjump : IsJump α β) (hsum : α + δ = β)
    (hcα : c α ∉ diagColorSet c m n m) (hcβ : c β ∉ diagColorSet c m n m)
    (hne : c α ≠ c β) :
    m ≤ 10 ∧ n ≤ 13 ∧ (8 ≤ m → 5 ≤ δ.1 + δ.2 ∧ δ.1 + δ.2 ≤ 7) := by
  rcases Nat.lt_trichotomy m 2 with hm2 | rfl | hm2
  · exfalso
    have hα_b := Finset.mem_gridBox_iff.mp hα
    have hβ_b := Finset.mem_gridBox_iff.mp hβ
    rw [isJump_iff] at hjump
    omega
  · exfalso
    have hle : (Finset.gridBox 2 n).rainbowSchurNumber ≤ 2 + n + 1 := by
      rw [cor_m_eq_two rfl hmn]
    exact hfree ((Finset.rainbowSchurNumber_le_iff.mp hle).2 c hexact)
  · obtain ⟨hm10, _, h5, h7⟩ :=
      cor_m_le_10_of_jump hm2 hmn hexact hfree hα hβ hδ hjump hsum hcα hcβ hne
    refine ⟨hm10, ?_, fun _ ↦ ⟨h5, h7⟩⟩
    exfalso
    exact thm_nojumpsever hm2 hmn hexact hfree hα hβ hjump hcα hcβ hne

end FourOrMoreColorsNoJumps

end Papers.arxiv_2301_10349

end
