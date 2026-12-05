module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v1),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14682.Coloring

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Forbidden Subgraph Patterns under $\psi_\beta$

This module formalizes Proposition 3.1 (1), (2), and (4) from Section 3.2 (`prop:Key`) of Ge, Xu,
and Zhang (`arXiv:2306.14682v1`):

1. **Proposition 3.1 (4)**: absence of monochromatic odd cycles of any length $2m + 3$
   (`no_monochromatic_odd_cycle`, `no_monochromatic_triangle`, `no_monochromatic_c5`).
2. **Proposition 3.1 (1)**: forbidden two-color patterns on 4 and 5 vertices
   (`forbid_k5_pattern1`, `forbid_k5_pattern2`, `forbid_k5_pattern3`).
3. **Proposition 3.1 (2)**: absence of striped $K_4$ (`no_striped_k4`) and of $K_4$ of color
   type `(2, 2, 2)` (`no_k4_colorType_222`), together with the vertex-pullback edge labeling
   `inducedPsiLabeling`.

## Main declarations

- `Papers.«arxiv-2306.14682».no_monochromatic_odd_cycle`,
  `Papers.«arxiv-2306.14682».no_monochromatic_triangle`,
  `Papers.«arxiv-2306.14682».no_monochromatic_c5`: Proposition 3.1 (4).
- `Papers.«arxiv-2306.14682».forbid_k5_pattern1`,
  `Papers.«arxiv-2306.14682».forbid_k5_pattern2`,
  `Papers.«arxiv-2306.14682».forbid_k5_pattern3`: Proposition 3.1 (1).
- `Papers.«arxiv-2306.14682».no_striped_k4`,
  `Papers.«arxiv-2306.14682».inducedPsiLabeling`,
  `Papers.«arxiv-2306.14682».no_k4_colorType_222`: Proposition 3.1 (2).

## Source correspondence

- `main.tex` (`arXiv:2306.14682v1`, Section 3.2 `prop:Key`, items
  (1), (2), and (4)).
-/

public section

namespace Papers.arxiv_2306_14682

open Finset SimpleGraph

/-! ### Proposition 3.1 (4): no monochromatic odd cycles -/

section OddCycles

/-- **Proposition 3.1 (4)**: there is no monochromatic odd cycle of any length `2 * m + 3`
under $\psi_\beta$. -/
theorem no_monochromatic_odd_cycle (β m : ℕ) (v : Fin (2 * m + 3) → (Fin (β ^ 3) → Bool))
    (hne : ∀ r : Fin (2 * m + 3), v r ≠ v (r + 1)) :
    ¬ ∀ r : Fin (2 * m + 3), psiVal β (v r) (v (r + 1)) = psiVal β (v 0) (v 1) := by
  intro hmono
  let idx (n : ℕ) : Fin (2 * m + 3) := ⟨n % (2 * m + 3), Nat.mod_lt n (by omega)⟩
  have hidx_zero : idx 0 = 0 := by
    apply Fin.ext
    simp [idx]
  have hidx_succ : ∀ n : ℕ, idx (n + 1) = idx n + 1 := by
    intro n
    apply Fin.ext
    simp only [idx, Fin.val_add, Fin.val_one']
    have h1mod : 1 % (2 * m + 3) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [← h1mod, ← Nat.add_mod]
  have h01 : (0 : Fin (2 * m + 3)) + 1 = 1 := zero_add 1
  obtain ⟨i, x, y, he0_raw, _, hxy_ne, hpair0⟩ := exists_eta2_some (hne 0)
  rw [h01] at he0_raw hxy_ne hpair0
  let x₀ := blk2 β (v 0) i
  let y₀ := blk2 β (v 1) i
  have he0 : eta β 2 (v 0) (v 1) = some (i, s(x₀, y₀)) := hpair0 ▸ he0_raw
  have hstep : ∀ n : ℕ, blk2 β (v (idx n)) i = x₀ ↔ Even n := by
    intro n
    induction n with
    | zero =>
      rw [hidx_zero]
      simp [x₀]
    | succ n ih =>
      have her : eta β 2 (v (idx n)) (v (idx n + 1)) = some (i, s(x₀, y₀)) :=
        (psiVal_eq_eta2 (hmono (idx n))).trans he0
      have hpair := (eta2_some_unpack her).2.2
      rw [Sym2.eq_iff] at hpair
      rw [hidx_succ n, Nat.even_add_one, ← ih]
      rcases hpair with ⟨hn1, hn2⟩ | ⟨hn1, hn2⟩
      · constructor
        · intro hsucc _
          exact hxy_ne (hsucc.symm.trans hn2)
        · intro hnot
          exact absurd hn1 hnot
      · constructor
        · intro _ hcur
          exact hxy_ne (hcur.symm.trans hn1)
        · intro _
          exact hn2
  have hwrap : idx (2 * m + 3) = 0 := by
    apply Fin.ext
    simp [idx]
  have hwrap_blk : blk2 β (v (idx (2 * m + 3))) i = x₀ := by
    rw [hwrap]
  have hodd : Even (2 * m + 3) := (hstep (2 * m + 3)).mp hwrap_blk
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Special case $m = 0$ of Proposition 3.1 (4): there is no monochromatic triangle $K_3$
under $\psi_\beta$. -/
theorem no_monochromatic_triangle (β : ℕ) {a b c : Fin (β ^ 3) → Bool}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ (psiVal β a b = psiVal β b c ∧ psiVal β b c = psiVal β c a) := by
  rintro ⟨h1, h2⟩
  let v : Fin 3 → (Fin (β ^ 3) → Bool) := ![a, b, c]
  have hne : ∀ r : Fin 3, v r ≠ v (r + 1) := by
    intro r
    fin_cases r
    · exact hab
    · exact hbc
    · exact hca
  apply no_monochromatic_odd_cycle β 0 v hne
  intro r
  fin_cases r
  · rfl
  · exact h1.symm
  · exact (h1.trans h2).symm

/-- Special case $m = 1$ of Proposition 3.1 (4): there is no monochromatic 5-cycle $C_5$
under $\psi_\beta$. -/
theorem no_monochromatic_c5 (β : ℕ) (v : Fin 5 → (Fin (β ^ 3) → Bool))
    (hne : ∀ r : Fin 5, v r ≠ v (r + 1)) :
    ¬ ∀ r : Fin 5, psiVal β (v r) (v (r + 1)) = psiVal β (v 0) (v 1) :=
  no_monochromatic_odd_cycle β 1 v hne

end OddCycles

/-! ### Proposition 3.1 (1): forbidden two-color patterns -/

section TwoColorPatterns

/-- **Proposition 3.1 (1), pattern 1**: for `c ≠ d`, it is impossible that
$\psi_\beta(a, b) = \psi_\beta(c, d)$ and $\psi_\beta(a, c) = \psi_\beta(a, d)$. -/
theorem forbid_k5_pattern1 (β : ℕ) {a b c d : Fin (β ^ 3) → Bool}
    (hcd : c ≠ d) :
    ¬ (psiVal β a b = psiVal β c d ∧ psiVal β a c = psiVal β a d) := by
  rintro ⟨habcd, hacad⟩
  obtain ⟨i, x, y, hecd, _, hcdi, hpair⟩ := exists_eta2_some hcd
  have heab : eta β 2 a b = some (i, s(x, y)) := (psiVal_eq_eta2 habcd).trans hecd
  have hpab := (eta2_some_unpack heab).2.2
  have hsame_pair : s(blk2 β a i, blk2 β b i) = s(blk2 β c i, blk2 β d i) :=
    hpab.trans hpair.symm
  have hxi1 : eta β 1 (blk2 β a i) (blk2 β c i) = eta β 1 (blk2 β a i) (blk2 β d i) :=
    psiVal_eq_xi1_blk2 hacad i
  have hiff : blk2 β a i = blk2 β c i ↔ blk2 β a i = blk2 β d i := by
    rw [← eta_eq_none_iff (β := β) (d := 1), ← eta_eq_none_iff (β := β) (d := 1), hxi1]
  rw [Sym2.eq_iff] at hsame_pair
  rcases hsame_pair with ⟨hac, _⟩ | ⟨had, _⟩
  · exact hcdi (hac.symm.trans (hiff.mp hac))
  · exact hcdi ((hiff.mpr had).symm.trans had)

/-- **Proposition 3.1 (1), pattern 2**: for `a ≠ b` and `a ≠ c`, it is impossible that
$\psi_\beta(a, b) = \psi_\beta(b, c) = \psi_\beta(c, d)$ and
$\psi_\beta(a, c) = \psi_\beta(c, e) = \psi_\beta(d, e)$. -/
theorem forbid_k5_pattern2 (β : ℕ) {a b c d e : Fin (β ^ 3) → Bool}
    (hab : a ≠ b) (hac : a ≠ c) :
    ¬ (psiVal β a b = psiVal β b c ∧ psiVal β b c = psiVal β c d ∧
       psiVal β a c = psiVal β c e ∧ psiVal β c e = psiVal β d e) := by
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨i, x₁, y₁, heab, _, _, _⟩ := exists_eta2_some hab
  have hebc : eta β 2 b c = some (i, s(x₁, y₁)) := (psiVal_eq_eta2 h1).symm.trans heab
  have hecd : eta β 2 c d = some (i, s(x₁, y₁)) := (psiVal_eq_eta2 h2).symm.trans hebc
  obtain ⟨j, x₂, y₂, heac, _, hacj, _⟩ := exists_eta2_some hac
  have hece : eta β 2 c e = some (j, s(x₂, y₂)) := (psiVal_eq_eta2 h3).symm.trans heac
  have hede : eta β 2 d e = some (j, s(x₂, y₂)) := (psiVal_eq_eta2 h4).symm.trans hece
  have hpce := (eta2_some_unpack hece).2.2
  have hpde := (eta2_some_unpack hede).2.2
  have hcdi : blk2 β c i ≠ blk2 β d i := (eta2_some_unpack hecd).2.1
  have hcdj : blk2 β c j = blk2 β d j := by
    have hce_pair : s(blk2 β c j, blk2 β e j) = s(blk2 β d j, blk2 β e j) :=
      hpce.trans hpde.symm
    rw [Sym2.eq_iff] at hce_pair
    rcases hce_pair with ⟨hce1, _⟩ | ⟨hce2, hde2⟩
    · exact hce1
    · exact hce2.trans hde2
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hce_eq : blk2 β c i = blk2 β e i := (eta2_some_unpack hece).1 i hij
    have hde_eq : blk2 β d i = blk2 β e i := (eta2_some_unpack hede).1 i hij
    exact hcdi (hce_eq.trans hde_eq.symm)
  · exact hcdi hcdj
  · have hab_eq : blk2 β a j = blk2 β b j := (eta2_some_unpack heab).1 j hji
    have hbc_eq : blk2 β b j = blk2 β c j := (eta2_some_unpack hebc).1 j hji
    exact hacj (hab_eq.trans hbc_eq)

/-- **Proposition 3.1 (1), pattern 3**: for `a ≠ b` and `a ≠ d`, it is impossible that
$\psi_\beta(a, b) = \psi_\beta(a, e) = \psi_\beta(c, e)$ and
$\psi_\beta(a, d) = \psi_\beta(d, e) = \psi_\beta(b, c)$. -/
theorem forbid_k5_pattern3 (β : ℕ) {a b c d e : Fin (β ^ 3) → Bool}
    (hab : a ≠ b) (had : a ≠ d) :
    ¬ (psiVal β a b = psiVal β a e ∧ psiVal β a e = psiVal β c e ∧
       psiVal β a d = psiVal β d e ∧ psiVal β d e = psiVal β b c) := by
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨i, x₁, y₁, heab, _, habi, hpab⟩ := exists_eta2_some hab
  have heae : eta β 2 a e = some (i, s(x₁, y₁)) := (psiVal_eq_eta2 h1).symm.trans heab
  have hece : eta β 2 c e = some (i, s(x₁, y₁)) := (psiVal_eq_eta2 h2).symm.trans heae
  obtain ⟨j, x₂, y₂, head, _, _, hpad⟩ := exists_eta2_some had
  have hede : eta β 2 d e = some (j, s(x₂, y₂)) := (psiVal_eq_eta2 h3).symm.trans head
  have hebc : eta β 2 b c = some (j, s(x₂, y₂)) := (psiVal_eq_eta2 h4).symm.trans hede
  have haei : blk2 β a i ≠ blk2 β e i := (eta2_some_unpack heae).2.1
  have hbei : blk2 β b i = blk2 β e i := by
    have hp : s(blk2 β a i, blk2 β b i) = s(blk2 β a i, blk2 β e i) :=
      hpab.trans (eta2_some_unpack heae).2.2.symm
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨_, hbe⟩ | ⟨hae, _⟩
    · exact hbe
    · exact absurd hae haei
  have haci : blk2 β a i = blk2 β c i := by
    have hp : s(blk2 β a i, blk2 β e i) = s(blk2 β c i, blk2 β e i) :=
      (eta2_some_unpack heae).2.2.trans (eta2_some_unpack hece).2.2.symm
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨hac, _⟩ | ⟨hae, _⟩
    · exact hac
    · exact absurd hae haei
  have hbci_ne : blk2 β b i ≠ blk2 β c i := by
    intro hbc
    exact habi (haci.trans hbc.symm)
  have hj_le_i : j ≤ i := eta2_idx_le_of_blk2_ne hebc hbci_ne
  have haej : blk2 β a j = blk2 β e j := by
    have hp : s(blk2 β a j, blk2 β d j) = s(blk2 β d j, blk2 β e j) :=
      hpad.trans (eta2_some_unpack hede).2.2.symm
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨had_eq, _⟩ | ⟨h1', h2'⟩
    · exact absurd had_eq (eta2_some_unpack head).2.1
    · exact h1'
  have hj_lt_i : j < i := by
    refine lt_of_le_of_ne hj_le_i ?_
    rintro rfl
    exact haei haej
  have habj : blk2 β a j = blk2 β b j := (eta2_some_unpack heab).1 j hj_lt_i
  have hcej : blk2 β c j = blk2 β e j := (eta2_some_unpack hece).1 j hj_lt_i
  have hbcj_eq : blk2 β b j = blk2 β c j :=
    habj.symm.trans (haej.trans hcej.symm)
  exact (eta2_some_unpack hebc).2.1 hbcj_eq

end TwoColorPatterns

/-! ### Proposition 3.1 (2): no striped $K_4$ and no $K_4$ of color type `(2, 2, 2)` -/

section FourCliquePatterns

private lemma no_striped_k4_ordered {β : ℕ} {a b c d : Fin (β ^ 3) → Bool}
    (heq1 : psiVal β a b = psiVal β c d)
    (heq2 : psiVal β a c = psiVal β b d)
    (heq3 : psiVal β a d = psiVal β b c)
    {m i₂ i₃ : Fin β} {x₁ y₁ x₂ y₂ x₃ y₃ : Fin (β ^ 2) → Bool}
    (heab : eta β 2 a b = some (m, s(x₁, y₁)))
    (heac : eta β 2 a c = some (i₂, s(x₂, y₂)))
    (head : eta β 2 a d = some (i₃, s(x₃, y₃)))
    (hm2 : m ≤ i₂) (hm3 : m ≤ i₃)
    (hlex1 : lexLt x₁ y₁) (ha_m : blk2 β a m = x₁) (hb_m : blk2 β b m = y₁) :
    False := by
  have hecd : eta β 2 c d = some (m, s(x₁, y₁)) := (psiVal_eq_eta2 heq1).symm.trans heab
  have hebd : eta β 2 b d = some (i₂, s(x₂, y₂)) := (psiVal_eq_eta2 heq2).symm.trans heac
  have hebc : eta β 2 b c = some (i₃, s(x₃, y₃)) := (psiVal_eq_eta2 heq3).symm.trans head
  have hlex_ab : lexLt a b :=
    lexLt_of_blk2_first (eta2_some_unpack heab).1 (ha_m ▸ hb_m ▸ hlex1)
  have hpcd := (eta2_some_unpack hecd).2.2
  rw [Sym2.eq_iff] at hpcd
  rcases hpcd with ⟨hc_m, hd_m⟩ | ⟨hc_m, hd_m⟩
  · have hmi2 : m < i₂ := by
      refine lt_of_le_of_ne hm2 ?_
      rintro rfl
      exact (eta2_some_unpack heac).2.1 (hc_m ▸ ha_m)
    have hprev_ab : ∀ j < m, blk2 β a j = blk2 β b j := (eta2_some_unpack heab).1
    have hprev_cd : ∀ j < m, blk2 β c j = blk2 β d j := (eta2_some_unpack hecd).1
    have hlex_cd : lexLt c d := lexLt_of_blk2_first hprev_cd (hc_m ▸ hd_m ▸ hlex1)
    have hprev_ac : ∀ j < m, blk2 β a j = blk2 β c j :=
      fun j hj ↦ (eta2_some_unpack heac).1 j (lt_trans hj hmi2)
    have hlex_ad : lexLt a d :=
      lexLt_of_blk2_first (fun j hj ↦ (hprev_ac j hj).trans (hprev_cd j hj))
        (ha_m ▸ hd_m ▸ hlex1)
    have hlex_cb : lexLt c b :=
      lexLt_of_blk2_first (fun j hj ↦ (hprev_ac j hj).symm.trans (hprev_ab j hj))
        (hc_m ▸ hb_m ▸ hlex1)
    have hpac := (eta2_some_unpack heac).2.2
    have hpbd := (eta2_some_unpack hebd).2.2
    have haci2 : blk2 β a i₂ ≠ blk2 β c i₂ := (eta2_some_unpack heac).2.1
    have hcases_i2 : (blk2 β a i₂ = blk2 β b i₂ ∧ blk2 β c i₂ = blk2 β d i₂) ∨
        (blk2 β a i₂ = blk2 β d i₂ ∧ blk2 β c i₂ = blk2 β b i₂) := by
      have hp : s(blk2 β a i₂, blk2 β c i₂) = s(blk2 β b i₂, blk2 β d i₂) :=
        hpac.trans hpbd.symm
      rw [Sym2.eq_iff] at hp
      exact hp
    have hd_ab_cd : deltaCoord β i₂ a b = deltaCoord β i₂ c d := psiVal_eq_deltaCoord heq1 i₂
    have hd_ad_bc : deltaCoord β i₂ a d = deltaCoord β i₂ b c := psiVal_eq_deltaCoord heq3 i₂
    rcases lexLt_trichotomy (blk2 β a i₂) (blk2 β c i₂) with hlt_ac | heq_ac | hgt_ac
    · rcases hcases_i2 with ⟨hab_i2, hcd_i2⟩ | ⟨had_i2, hcb_i2⟩
      · have hdc_ad : deltaCoord β i₂ a d = .lt :=
          deltaCoord_eq_lt_of_lexLt hlex_ad (hcd_i2 ▸ hlt_ac)
        have hdc_bc : deltaCoord β i₂ b c = .gt := by
          rw [deltaCoord_symm]
          exact deltaCoord_eq_gt_of_lexLt hlex_cb (hab_i2 ▸ hlt_ac)
        rw [hdc_ad, hdc_bc] at hd_ad_bc
        cases hd_ad_bc
      · have hdc_ab : deltaCoord β i₂ a b = .lt :=
          deltaCoord_eq_lt_of_lexLt hlex_ab (hcb_i2 ▸ hlt_ac)
        have hdc_cd : deltaCoord β i₂ c d = .gt :=
          deltaCoord_eq_gt_of_lexLt hlex_cd (had_i2 ▸ hlt_ac)
        rw [hdc_ab, hdc_cd] at hd_ab_cd
        cases hd_ab_cd
    · exact haci2 heq_ac
    · rcases hcases_i2 with ⟨hab_i2, hcd_i2⟩ | ⟨had_i2, hcb_i2⟩
      · have hdc_ad : deltaCoord β i₂ a d = .gt :=
          deltaCoord_eq_gt_of_lexLt hlex_ad (hcd_i2 ▸ hgt_ac)
        have hdc_bc : deltaCoord β i₂ b c = .lt := by
          rw [deltaCoord_symm]
          exact deltaCoord_eq_lt_of_lexLt hlex_cb (hab_i2 ▸ hgt_ac)
        rw [hdc_ad, hdc_bc] at hd_ad_bc
        cases hd_ad_bc
      · have hdc_ab : deltaCoord β i₂ a b = .gt :=
          deltaCoord_eq_gt_of_lexLt hlex_ab (hcb_i2 ▸ hgt_ac)
        have hdc_cd : deltaCoord β i₂ c d = .lt :=
          deltaCoord_eq_lt_of_lexLt hlex_cd (had_i2 ▸ hgt_ac)
        rw [hdc_ab, hdc_cd] at hd_ab_cd
        cases hd_ab_cd
  · have hmi3 : m < i₃ := by
      refine lt_of_le_of_ne hm3 ?_
      rintro rfl
      exact (eta2_some_unpack head).2.1 (hd_m ▸ ha_m)
    have hprev_ab : ∀ j < m, blk2 β a j = blk2 β b j := (eta2_some_unpack heab).1
    have hprev_cd : ∀ j < m, blk2 β c j = blk2 β d j := (eta2_some_unpack hecd).1
    have hlex_dc : lexLt d c :=
      lexLt_of_blk2_first (fun j hj ↦ (hprev_cd j hj).symm) (hd_m ▸ hc_m ▸ hlex1)
    have hprev_ad : ∀ j < m, blk2 β a j = blk2 β d j :=
      fun j hj ↦ (eta2_some_unpack head).1 j (lt_trans hj hmi3)
    have hlex_ac : lexLt a c :=
      lexLt_of_blk2_first (fun j hj ↦ (hprev_ad j hj).trans (hprev_cd j hj).symm)
        (ha_m ▸ hc_m ▸ hlex1)
    have hlex_db : lexLt d b :=
      lexLt_of_blk2_first (fun j hj ↦ (hprev_ad j hj).symm.trans (hprev_ab j hj))
        (hd_m ▸ hb_m ▸ hlex1)
    have hpad := (eta2_some_unpack head).2.2
    have hpbc := (eta2_some_unpack hebc).2.2
    have hadi3 : blk2 β a i₃ ≠ blk2 β d i₃ := (eta2_some_unpack head).2.1
    have hcases_i3 : (blk2 β a i₃ = blk2 β b i₃ ∧ blk2 β d i₃ = blk2 β c i₃) ∨
        (blk2 β a i₃ = blk2 β c i₃ ∧ blk2 β d i₃ = blk2 β b i₃) := by
      have hp : s(blk2 β a i₃, blk2 β d i₃) = s(blk2 β b i₃, blk2 β c i₃) :=
        hpad.trans hpbc.symm
      rw [Sym2.eq_iff] at hp
      exact hp
    have hd_ab_cd : deltaCoord β i₃ a b = deltaCoord β i₃ c d := psiVal_eq_deltaCoord heq1 i₃
    have hd_ac_bd : deltaCoord β i₃ a c = deltaCoord β i₃ b d := psiVal_eq_deltaCoord heq2 i₃
    rcases lexLt_trichotomy (blk2 β a i₃) (blk2 β d i₃) with hlt_ad | heq_ad | hgt_ad
    · rcases hcases_i3 with ⟨hab_i3, hdc_i3⟩ | ⟨hac_i3, hdb_i3⟩
      · have hdc_ac : deltaCoord β i₃ a c = .lt :=
          deltaCoord_eq_lt_of_lexLt hlex_ac (hdc_i3 ▸ hlt_ad)
        have hdc_bd : deltaCoord β i₃ b d = .gt := by
          rw [deltaCoord_symm]
          exact deltaCoord_eq_gt_of_lexLt hlex_db (hab_i3 ▸ hlt_ad)
        rw [hdc_ac, hdc_bd] at hd_ac_bd
        cases hd_ac_bd
      · have hdc_ab : deltaCoord β i₃ a b = .lt :=
          deltaCoord_eq_lt_of_lexLt hlex_ab (hdb_i3 ▸ hlt_ad)
        have hdc_cd : deltaCoord β i₃ c d = .gt := by
          rw [deltaCoord_symm]
          exact deltaCoord_eq_gt_of_lexLt hlex_dc (hac_i3 ▸ hlt_ad)
        rw [hdc_ab, hdc_cd] at hd_ab_cd
        cases hd_ab_cd
    · exact hadi3 heq_ad
    · rcases hcases_i3 with ⟨hab_i3, hdc_i3⟩ | ⟨hac_i3, hdb_i3⟩
      · have hdc_ac : deltaCoord β i₃ a c = .gt :=
          deltaCoord_eq_gt_of_lexLt hlex_ac (hdc_i3 ▸ hgt_ad)
        have hdc_bd : deltaCoord β i₃ b d = .lt := by
          rw [deltaCoord_symm]
          exact deltaCoord_eq_lt_of_lexLt hlex_db (hab_i3 ▸ hgt_ad)
        rw [hdc_ac, hdc_bd] at hd_ac_bd
        cases hd_ac_bd
      · have hdc_ab : deltaCoord β i₃ a b = .gt :=
          deltaCoord_eq_gt_of_lexLt hlex_ab (hdb_i3 ▸ hgt_ad)
        have hdc_cd : deltaCoord β i₃ c d = .lt := by
          rw [deltaCoord_symm]
          exact deltaCoord_eq_lt_of_lexLt hlex_dc (hac_i3 ▸ hgt_ad)
        rw [hdc_ab, hdc_cd] at hd_ab_cd
        cases hd_ab_cd

private lemma no_striped_k4_min1 {β : ℕ} {a b c d : Fin (β ^ 3) → Bool}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (heq1 : psiVal β a b = psiVal β c d)
    (heq2 : psiVal β a c = psiVal β b d)
    (heq3 : psiVal β a d = psiVal β b c)
    {i₁ i₂ i₃ : Fin β} {x₁ y₁ x₂ y₂ x₃ y₃ : Fin (β ^ 2) → Bool}
    (heab : eta β 2 a b = some (i₁, s(x₁, y₁)))
    (heac : eta β 2 a c = some (i₂, s(x₂, y₂)))
    (head : eta β 2 a d = some (i₃, s(x₃, y₃)))
    (hm2 : i₁ ≤ i₂) (hm3 : i₁ ≤ i₃) : False := by
  have hpab := (eta2_some_unpack heab).2.2
  have hab_ne : blk2 β a i₁ ≠ blk2 β b i₁ := (eta2_some_unpack heab).2.1
  rcases lexLt_trichotomy (blk2 β a i₁) (blk2 β b i₁) with hlt | heq | hgt
  · exact no_striped_k4_ordered heq1 heq2 heq3 (hpab ▸ heab) heac head hm2 hm3 hlt rfl rfl
  · exact hab_ne heq
  · have hbf_ab : bitFlip a ≠ bitFlip b := bitFlip_involutive.injective.ne hab
    have hbf_ac : bitFlip a ≠ bitFlip c := bitFlip_involutive.injective.ne hac
    have hbf_ad : bitFlip a ≠ bitFlip d := bitFlip_involutive.injective.ne had
    have hbf_eq1 : psiVal β (bitFlip a) (bitFlip b) = psiVal β (bitFlip c) (bitFlip d) :=
      (psiVal_bitFlip_eq_iff a b c d).mpr heq1
    have hbf_eq2 : psiVal β (bitFlip a) (bitFlip c) = psiVal β (bitFlip b) (bitFlip d) :=
      (psiVal_bitFlip_eq_iff a c b d).mpr heq2
    have hbf_eq3 : psiVal β (bitFlip a) (bitFlip d) = psiVal β (bitFlip b) (bitFlip c) :=
      (psiVal_bitFlip_eq_iff a d b c).mpr heq3
    obtain ⟨j₁, u₁, v₁, hbf_heab, _, _, _⟩ := exists_eta2_some hbf_ab
    obtain ⟨j₂, u₂, v₂, hbf_heac, _, _, _⟩ := exists_eta2_some hbf_ac
    obtain ⟨j₃, u₃, v₃, hbf_head, _, _, _⟩ := exists_eta2_some hbf_ad
    have hj1 : j₁ = i₁ := by
      have hne1 : blk2 β (bitFlip a) i₁ ≠ blk2 β (bitFlip b) i₁ := by
        simpa [bitFlip_blk2, bitFlip_involutive.injective.eq_iff] using hab_ne
      have hle1 : j₁ ≤ i₁ := eta2_idx_le_of_blk2_ne hbf_heab hne1
      have hne2 : blk2 β a j₁ ≠ blk2 β b j₁ := by
        have h := (eta2_some_unpack hbf_heab).2.1
        simpa [bitFlip_blk2, bitFlip_involutive.injective.eq_iff] using h
      exact le_antisymm hle1 (eta2_idx_le_of_blk2_ne heab hne2)
    have hj2 : j₂ = i₂ := by
      have hne1 : blk2 β (bitFlip a) i₂ ≠ blk2 β (bitFlip c) i₂ := by
        have h := (eta2_some_unpack heac).2.1
        simpa [bitFlip_blk2, bitFlip_involutive.injective.eq_iff] using h
      have hle1 : j₂ ≤ i₂ := eta2_idx_le_of_blk2_ne hbf_heac hne1
      have hne2 : blk2 β a j₂ ≠ blk2 β c j₂ := by
        have h := (eta2_some_unpack hbf_heac).2.1
        simpa [bitFlip_blk2, bitFlip_involutive.injective.eq_iff] using h
      exact le_antisymm hle1 (eta2_idx_le_of_blk2_ne heac hne2)
    have hj3 : j₃ = i₃ := by
      have hne1 : blk2 β (bitFlip a) i₃ ≠ blk2 β (bitFlip d) i₃ := by
        have h := (eta2_some_unpack head).2.1
        simpa [bitFlip_blk2, bitFlip_involutive.injective.eq_iff] using h
      have hle1 : j₃ ≤ i₃ := eta2_idx_le_of_blk2_ne hbf_head hne1
      have hne2 : blk2 β a j₃ ≠ blk2 β d j₃ := by
        have h := (eta2_some_unpack hbf_head).2.1
        simpa [bitFlip_blk2, bitFlip_involutive.injective.eq_iff] using h
      exact le_antisymm hle1 (eta2_idx_le_of_blk2_ne head hne2)
    subst hj1 hj2 hj3
    have hbf_hlt : lexLt (blk2 β (bitFlip a) j₁) (blk2 β (bitFlip b) j₁) := by
      simpa [bitFlip_blk2, bitFlip_lexLt_iff] using hgt
    have hbf_hpab := (eta2_some_unpack hbf_heab).2.2
    exact no_striped_k4_ordered hbf_eq1 hbf_eq2 hbf_eq3
      (hbf_hpab ▸ hbf_heab) hbf_heac hbf_head hm2 hm3 hbf_hlt rfl rfl

/-- **Proposition 3.1 (2), part 1**: there is no striped $K_4$ under $\psi_\beta$. -/
theorem no_striped_k4 (β : ℕ) {a b c d : Fin (β ^ 3) → Bool}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ¬ (psiVal β a b = psiVal β c d ∧
       psiVal β a c = psiVal β b d ∧
       psiVal β a d = psiVal β b c ∧
       psiVal β a b ≠ psiVal β a c ∧
       psiVal β a b ≠ psiVal β a d ∧
       psiVal β a c ≠ psiVal β a d) := by
  rintro ⟨heq1, heq2, heq3, _, _, _⟩
  obtain ⟨i₁, x₁, y₁, heab, _, _, _⟩ := exists_eta2_some hab
  obtain ⟨i₂, x₂, y₂, heac, _, _, _⟩ := exists_eta2_some hac
  obtain ⟨i₃, x₃, y₃, head, _, _, _⟩ := exists_eta2_some had
  by_cases h1_le_2 : i₁ ≤ i₂
  · by_cases h1_le_3 : i₁ ≤ i₃
    · exact no_striped_k4_min1 hab hac had heq1 heq2 heq3 heab heac head h1_le_2 h1_le_3
    · have h3_le_1 : i₃ ≤ i₁ := le_of_not_ge h1_le_3
      have h3_le_2 : i₃ ≤ i₂ := le_trans h3_le_1 h1_le_2
      exact no_striped_k4_min1 had hac hab (heq3.trans (psiVal_symm β b c))
        (heq2.trans (psiVal_symm β b d)) (heq1.trans (psiVal_symm β c d))
        head heac heab h3_le_2 h3_le_1
  · have h2_le_1 : i₂ ≤ i₁ := le_of_not_ge h1_le_2
    by_cases h2_le_3 : i₂ ≤ i₃
    · exact no_striped_k4_min1 hac hab had heq2 heq1 (heq3.trans (psiVal_symm β b c))
        heac heab head h2_le_1 h2_le_3
    · have h3_le_2 : i₃ ≤ i₂ := le_of_not_ge h2_le_3
      have h3_le_1 : i₃ ≤ i₁ := le_trans h3_le_2 h2_le_1
      exact no_striped_k4_min1 had hac hab (heq3.trans (psiVal_symm β b c))
        (heq2.trans (psiVal_symm β b d)) (heq1.trans (psiVal_symm β c d))
        head heac heab h3_le_2 h3_le_1

private lemma forbid_k4_three_stars_min {β : ℕ} {a b c d : Fin (β ^ 3) → Bool}
    {i₁ i₂ i₃ : Fin β} {x₁ y₁ x₂ y₂ x₃ y₃ : Fin (β ^ 2) → Bool}
    (heac : eta β 2 a c = some (i₁, s(x₁, y₁)))
    (head : eta β 2 a d = some (i₁, s(x₁, y₁)))
    (hebc : eta β 2 b c = some (i₂, s(x₂, y₂)))
    (hecd : eta β 2 c d = some (i₂, s(x₂, y₂)))
    (heab : eta β 2 a b = some (i₃, s(x₃, y₃)))
    (hebd : eta β 2 b d = some (i₃, s(x₃, y₃)))
    (h12 : i₁ ≤ i₂) (h13 : i₁ ≤ i₃) : False := by
  have had_ne : blk2 β a i₁ ≠ blk2 β d i₁ := (eta2_some_unpack head).2.1
  have hcd_eq : blk2 β c i₁ = blk2 β d i₁ := by
    have hp : s(blk2 β a i₁, blk2 β c i₁) = s(blk2 β a i₁, blk2 β d i₁) :=
      (eta2_some_unpack heac).2.2.trans (eta2_some_unpack head).2.2.symm
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨_, hcd⟩ | ⟨had, _⟩
    · exact hcd
    · exact absurd had had_ne
  by_cases hbd : blk2 β b i₁ = blk2 β d i₁
  · have hab_ne : blk2 β a i₁ ≠ blk2 β b i₁ := fun hab ↦ had_ne (hab.trans hbd)
    have hi3 : i₃ = i₁ := le_antisymm (eta2_idx_le_of_blk2_ne heab hab_ne) h13
    subst hi3
    exact (eta2_some_unpack hebd).2.1 hbd
  · have hbc_ne : blk2 β b i₁ ≠ blk2 β c i₁ := fun hbc ↦ hbd (hbc.trans hcd_eq)
    have hi2 : i₂ = i₁ := le_antisymm (eta2_idx_le_of_blk2_ne hebc hbc_ne) h12
    subst hi2
    exact (eta2_some_unpack hecd).2.1 hcd_eq

private lemma forbid_k4_three_stars {β : ℕ} {a b c d : Fin (β ^ 3) → Bool}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ (psiVal β a c = psiVal β a d ∧
       psiVal β b c = psiVal β c d ∧
       psiVal β a b = psiVal β b d) := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨i₁, x₁, y₁, head_e, _, _, _⟩ := exists_eta2_some had
  have heac : eta β 2 a c = some (i₁, s(x₁, y₁)) := (psiVal_eq_eta2 h1).trans head_e
  obtain ⟨i₂, x₂, y₂, hecd_e, _, _, _⟩ := exists_eta2_some hcd
  have hebc : eta β 2 b c = some (i₂, s(x₂, y₂)) := (psiVal_eq_eta2 h2).trans hecd_e
  obtain ⟨i₃, x₃, y₃, hebd_e, _, _, _⟩ := exists_eta2_some hbd
  have heab : eta β 2 a b = some (i₃, s(x₃, y₃)) := (psiVal_eq_eta2 h3).trans hebd_e
  by_cases h12 : i₁ ≤ i₂
  · by_cases h13 : i₁ ≤ i₃
    · exact forbid_k4_three_stars_min heac head_e hebc hecd_e heab hebd_e h12 h13
    · have h31 : i₃ ≤ i₁ := le_of_not_ge h13
      have h32 : i₃ ≤ i₂ := le_trans h31 h12
      exact forbid_k4_three_stars_min ((eta_symm β 2 b a).trans heab) hebd_e
        ((eta_symm β 2 c a).trans heac) head_e hebc hecd_e h31 h32
  · have h21 : i₂ ≤ i₁ := le_of_not_ge h12
    by_cases h23 : i₂ ≤ i₃
    · exact forbid_k4_three_stars_min ((eta_symm β 2 c b).trans hebc) hecd_e
        heab hebd_e ((eta_symm β 2 c a).trans heac) head_e h23 h21
    · have h32 : i₃ ≤ i₂ := le_of_not_ge h23
      have h31 : i₃ ≤ i₁ := le_trans h32 h21
      exact forbid_k4_three_stars_min ((eta_symm β 2 b a).trans heab) hebd_e
        ((eta_symm β 2 c a).trans heac) head_e hebc hecd_e h31 h32

/-- Pullback of $\psi_\beta$ along an injective vertex map `f : Fin m → (Fin (β ^ 3) → Bool)`. -/
def inducedPsiLabeling (β : ℕ) {m : ℕ} (f : Fin m → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) : (⊤ : SimpleGraph (Fin m)).edgeSet → PsiColor β :=
  EdgeLabeling.pullback (psi β) (SimpleGraph.Embedding.completeGraph ⟨f, hf⟩).toHom

@[simp]
theorem inducedPsiLabeling_mk (β : ℕ) {m : ℕ} (f : Fin m → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) {u v : Fin m}
    (huv : s(u, v) ∈ (⊤ : SimpleGraph (Fin m)).edgeSet) :
    inducedPsiLabeling β f hf ⟨s(u, v), huv⟩ = psiVal β (f u) (f v) := by
  unfold inducedPsiLabeling
  have hne : u ≠ v := by simpa using huv
  change (psi β).get (f u) (f v) (hf.ne hne) = psiVal β (f u) (f v)
  exact psi_get β (f u) (f v) (hf.ne hne)

@[simp]
theorem inducedPsiLabeling_mk_ne (β : ℕ) {m : ℕ} (f : Fin m → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) {u v : Fin m} (huv : u ≠ v) :
    inducedPsiLabeling β f hf ⟨s(u, v), huv⟩ = psiVal β (f u) (f v) :=
  inducedPsiLabeling_mk β f hf huv

/-- **Proposition 3.1 (2), part 2**: on any four pairwise distinct vertices, the six edges of
$K_4$ cannot partition into three color classes of size `2` each (color type `(2, 2, 2)`). -/
theorem no_k4_colorType_222 (β : ℕ) (f : Fin 4 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) :
    ¬ ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet,
      (Finset.univ.filter (fun e' : (⊤ : SimpleGraph (Fin 4)).edgeSet ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2 := by
  intro h222
  let C := inducedPsiLabeling β f hf
  have huniv_card : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet).card = 6 := by
    rw [Finset.card_univ, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    decide
  have hrem2 : ∀ (e₁ e₂ e₃ e₄ e₅ e₆ : (⊤ : SimpleGraph (Fin 4)).edgeSet),
      e₁ ≠ e₂ → C e₁ = C e₂ → C e₁ ≠ C e₃ → e₃ ≠ e₄ → C e₃ = C e₄ →
      e₅ ≠ e₁ → e₅ ≠ e₂ → e₅ ≠ e₃ → e₅ ≠ e₄ →
      e₆ ≠ e₁ → e₆ ≠ e₂ → e₆ ≠ e₃ → e₆ ≠ e₄ → e₅ ≠ e₆ →
      C e₅ = C e₆ := by
    intro e₁ e₂ e₃ e₄ e₅ e₆ h12 hc12 hc13 h34 hc34 h51 h52 h53 h54 h61 h62 h63 h64 h56
    let F₁ := Finset.univ.filter (fun e' ↦ C e' = C e₁)
    let F₃ := Finset.univ.filter (fun e' ↦ C e' = C e₃)
    let F₅ := Finset.univ.filter (fun e' ↦ C e' = C e₅)
    have hF₁_eq : ({e₁, e₂} : Finset _) = F₁ :=
      Finset.eq_of_subset_of_card_le
        (by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc12.symm⟩)
        (by rw [Finset.card_pair h12, h222 e₁])
    have hF₃_eq : ({e₃, e₄} : Finset _) = F₃ :=
      Finset.eq_of_subset_of_card_le
        (by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc34.symm⟩)
        (by rw [Finset.card_pair h34, h222 e₃])
    have hc51 : C e₅ ≠ C e₁ := by
      intro h
      have hm : e₅ ∈ ({e₁, e₂} : Finset _) :=
        hF₁_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      simp [h51, h52] at hm
    have hc53 : C e₅ ≠ C e₃ := by
      intro h
      have hm : e₅ ∈ ({e₃, e₄} : Finset _) :=
        hF₃_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      simp [h53, h54] at hm
    have hdisj13 : Disjoint F₁ F₃ := Finset.disjoint_left.mpr fun x hx1 hx3 ↦
      hc13 ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx3).2)
    have hdisj15 : Disjoint F₁ F₅ := Finset.disjoint_left.mpr fun x hx1 hx5 ↦
      hc51 ((Finset.mem_filter.mp hx5).2.symm.trans (Finset.mem_filter.mp hx1).2)
    have hdisj35 : Disjoint F₃ F₅ := Finset.disjoint_left.mpr fun x hx3 hx5 ↦
      hc53 ((Finset.mem_filter.mp hx5).2.symm.trans (Finset.mem_filter.mp hx3).2)
    have hunion : F₁ ∪ F₃ ∪ F₅ = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      have hcard_u : (F₁ ∪ F₃ ∪ F₅).card = 6 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj15, hdisj35⟩),
          Finset.card_union_of_disjoint hdisj13, h222 e₁, h222 e₃, h222 e₅]
      rw [hcard_u, huniv_card]
    have he₆_mem : e₆ ∈ F₁ ∪ F₃ ∪ F₅ := hunion.symm ▸ Finset.mem_univ e₆
    rw [Finset.mem_union, Finset.mem_union, ← hF₁_eq, ← hF₃_eq] at he₆_mem
    rcases he₆_mem with (h6_in1 | h6_in3) | h6_in5
    · simp [h61, h62] at h6_in1
    · simp [h63, h64] at h6_in3
    · exact (Finset.mem_filter.mp h6_in5).2.symm
  -- General helper: if some vertex u has two incident edges {u,x}, {u,y} of equal color, refute!
  have hstar_case : ∀ (u x y z : Fin 4) (hux : u ≠ x) (huy : u ≠ y),
      u ≠ z → x ≠ y → x ≠ z → y ≠ z →
      C ⟨s(u, x), hux⟩ = C ⟨s(u, y), huy⟩ → False := by
    intro u x y z hux huy huz hxy hxz hyz hux_uy
    let eux : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(u, x), hux⟩
    let euy : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(u, y), huy⟩
    let euz : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(u, z), huz⟩
    let exy : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(x, y), hxy⟩
    let exz : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(x, z), hxz⟩
    let eyz : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(y, z), hyz⟩
    have heux_ne_euy : eux ≠ euy := by
      intro h
      have hs : (s(u, x) : Sym2 (Fin 4)) = s(u, y) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, hxy_eq⟩ | ⟨huy_eq, _⟩
      · exact hxy hxy_eq
      · exact huy huy_eq
    have heux_ne_euz : eux ≠ euz := by
      intro h
      have hs : (s(u, x) : Sym2 (Fin 4)) = s(u, z) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, hxz_eq⟩ | ⟨huz_eq, _⟩
      · exact hxz hxz_eq
      · exact huz huz_eq
    have heuy_ne_euz : euy ≠ euz := by
      intro h
      have hs : (s(u, y) : Sym2 (Fin 4)) = s(u, z) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, hyz_eq⟩ | ⟨huz_eq, _⟩
      · exact hyz hyz_eq
      · exact huz huz_eq
    have h6_exhaust : ∀ w : (⊤ : SimpleGraph (Fin 4)).edgeSet,
        w = eux ∨ w = euy ∨ w = euz ∨ w = exy ∨ w = exz ∨ w = eyz := by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | hf a b =>
        have huniv4 : ({u, x, y, z} : Finset (Fin 4)) = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          have hc4 : ({u, x, y, z} : Finset (Fin 4)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hux, huy, huz]),
              Finset.card_insert_of_notMem (by simp [hxy, hxz]),
              Finset.card_pair hyz]
          rw [hc4, Finset.card_univ, Fintype.card_fin]
        have ha : a ∈ ({u, x, y, z} : Finset (Fin 4)) := huniv4.symm ▸ Finset.mem_univ a
        have hb : b ∈ ({u, x, y, z} : Finset (Fin 4)) := huniv4.symm ▸ Finset.mem_univ b
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl
        · rcases hb with rfl | rfl | rfl | rfl
          · exact absurd rfl he
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases hb with rfl | rfl | rfl | rfl
          · exact Or.inl (Subtype.ext Sym2.eq_swap)
          · exact absurd rfl he
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases hb with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))))
          · exact absurd rfl he
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · rcases hb with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext Sym2.eq_swap)))))
          · exact absurd rfl he
    have hc_ux_ne_uz : C eux ≠ C euz := by
      intro hc
      have hsub : ({eux, euy, euz} : Finset _) ⊆ Finset.univ.filter (fun e' ↦ C e' = C eux) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux_uy.symm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩
      have hcard3 : ({eux, euy, euz} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [heux_ne_euy, heux_ne_euz]),
          Finset.card_pair heuy_ne_euz]
      have hle := Finset.card_le_card hsub
      rw [hcard3, h222 eux] at hle
      omega
    obtain ⟨w, hw_mem, hw_ne_uz⟩ := Finset.exists_mem_ne
      (by
        rw [h222 euz]
        decide) euz
    have hw_col : C w = C euz := (Finset.mem_filter.mp hw_mem).2
    have hpair_ne : ∀ (a₁ b₁ a₂ b₂ : Fin 4) (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂),
        (¬ ((a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂))) →
        (⟨s(a₁, b₁), h₁⟩ : (⊤ : SimpleGraph (Fin 4)).edgeSet) ≠ ⟨s(a₂, b₂), h₂⟩ := by
      intro a₁ b₁ a₂ b₂ _ _ hnot heq
      exact hnot (Sym2.eq_iff.mp (congrArg Subtype.val heq))
    have hC : ∀ {a b : Fin 4} (hab : a ≠ b), C ⟨s(a, b), hab⟩ = psiVal β (f a) (f b) :=
      fun hab ↦ inducedPsiLabeling_mk β f hf hab
    rcases h6_exhaust w with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hc_ux_ne_uz hw_col
    · exact hc_ux_ne_uz (hux_uy.trans hw_col)
    · exact hw_ne_uz rfl
    · exact forbid_k5_pattern1 β (hf.ne hxy)
        ⟨(hC huz).symm.trans (hw_col.symm.trans (hC hxy)),
         (hC hux).symm.trans (hux_uy.trans (hC huy))⟩
    · have hrem_eq := hrem2 eux euy euz exz exy eyz
        heux_ne_euy hux_uy hc_ux_ne_uz
        (hpair_ne u z x z huz hxz (by simp [hux, huz])) hw_col.symm
        (hpair_ne x y u x hxy hux (by simp [hux.symm, huy.symm]))
        (hpair_ne x y u y hxy huy (by simp [hux.symm, huy.symm]))
        (hpair_ne x y u z hxy huz (by simp [hux.symm, huy.symm, hxz, hyz]))
        (hpair_ne x y x z hxy hxz (by simp [hyz, hxy.symm]))
        (hpair_ne y z u x hyz hux (by simp [huy.symm, huz.symm]))
        (hpair_ne y z u y hyz huy (by simp [huy.symm, huz.symm]))
        (hpair_ne y z u z hyz huz (by simp [huy.symm, hyz]))
        (hpair_ne y z x z hyz hxz (by simp [hxy.symm, hyz]))
        (hpair_ne x y y z hxy hyz (by simp [hxz, hxy]))
      exact forbid_k4_three_stars (hf.ne hux) (hf.ne hxz.symm) (hf.ne hxy.symm)
        ⟨(hC huy).symm.trans (hux_uy.symm.trans (hC hux)),
         (psiVal_symm β (f z) (f y)).trans
           ((hC hyz).symm.trans (hrem_eq.symm.trans ((hC hxy).trans (psiVal_symm β (f x) (f y))))),
         (hC huz).symm.trans (hw_col.symm.trans ((hC hxz).trans (psiVal_symm β (f x) (f z))))⟩
    · have hrem_eq := hrem2 eux euy euz eyz exy exz
        heux_ne_euy hux_uy hc_ux_ne_uz
        (hpair_ne u z y z huz hyz (by simp [huy, huz])) hw_col.symm
        (hpair_ne x y u x hxy hux (by simp [hux.symm, huy.symm]))
        (hpair_ne x y u y hxy huy (by simp [hux.symm, huy.symm]))
        (hpair_ne x y u z hxy huz (by simp [hux.symm, huy.symm, hxz, hyz]))
        (hpair_ne x y y z hxy hyz (by simp [hxz, hxy]))
        (hpair_ne x z u x hxz hux (by simp [hux.symm, huz.symm]))
        (hpair_ne x z u y hxz huy (by simp [hux.symm, huz.symm, hxy, hyz.symm]))
        (hpair_ne x z u z hxz huz (by simp [hux.symm, hxz]))
        (hpair_ne x z y z hxz hyz (by simp [hxy, hxz]))
        (hpair_ne x y x z hxy hxz (by simp [hyz, hxy.symm]))
      exact forbid_k4_three_stars (hf.ne huy) (hf.ne hyz.symm) (hf.ne hxy)
        ⟨(hC hux).symm.trans (hux_uy.trans (hC huy)),
         (psiVal_symm β (f z) (f x)).trans ((hC hxz).symm.trans (hrem_eq.symm.trans (hC hxy))),
         (hC huz).symm.trans (hw_col.symm.trans ((hC hyz).trans (psiVal_symm β (f y) (f z))))⟩
  -- Now determine the partner of s(0, 1)
  let e01 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
  let e02 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 2), by decide⟩
  let e03 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 3), by decide⟩
  let e12 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(1, 2), by decide⟩
  let e13 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(1, 3), by decide⟩
  let e23 : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(2, 3), by decide⟩
  have hlist : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet) =
      {e01, e02, e03, e12, e13, e23} := by decide
  have hpartner : ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet,
      ∃ w : (⊤ : SimpleGraph (Fin 4)).edgeSet, w ≠ e ∧ C w = C e := by
    intro e
    obtain ⟨w, hw_mem, hw_ne⟩ := Finset.exists_mem_ne
      (by
        rw [h222 e]
        decide) e
    exact ⟨w, hw_ne, (Finset.mem_filter.mp hw_mem).2⟩
  obtain ⟨w₁, hw₁_ne, hw₁_col⟩ := hpartner e01
  have hw₁_mem : w₁ ∈ ({e01, e02, e03, e12, e13, e23} : Finset _) :=
    hlist ▸ Finset.mem_univ w₁
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_mem
  rcases hw₁_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw₁_ne rfl
  · exact hstar_case 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hw₁_col.symm
  · exact hstar_case 0 1 3 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hw₁_col.symm
  · exact hstar_case 1 0 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      ((congrArg C (Subtype.ext Sym2.eq_swap)).trans hw₁_col.symm)
  · exact hstar_case 1 0 3 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      ((congrArg C (Subtype.ext Sym2.eq_swap)).trans hw₁_col.symm)
  · -- w₁ = e23, next inspect partner w₂ of e02
    obtain ⟨w₂, hw₂_ne, hw₂_col⟩ := hpartner e02
    have hw₂_mem : w₂ ∈ ({e01, e02, e03, e12, e13, e23} : Finset _) :=
      hlist ▸ Finset.mem_univ w₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₂_mem
    rcases hw₂_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstar_case 0 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hw₂_col
    · exact hw₂_ne rfl
    · exact hstar_case 0 2 3 1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hw₂_col.symm
    · exact hstar_case 2 0 1 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        ((congrArg C (Subtype.ext Sym2.eq_swap)).trans
          (hw₂_col.symm.trans (congrArg C (Subtype.ext Sym2.eq_swap))))
    · -- w₂ = e13, so C e03 = C e12 by hrem2 -> striped K4!
      have hc01_ne_02 : C e01 ≠ C e02 := fun h ↦
        hstar_case 0 1 2 3 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      have hrem_eq := hrem2 e01 e23 e02 e13 e03 e12
        (by decide) hw₁_col.symm hc01_ne_02 (by decide) hw₂_col.symm
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hc01_ne_03 : C e01 ≠ C e03 := fun h ↦
        hstar_case 0 1 3 2 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      have hc02_ne_03 : C e02 ≠ C e03 := fun h ↦
        hstar_case 0 2 3 1 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      exact no_striped_k4 β (hf.ne (by decide : (0 : Fin 4) ≠ 1))
        (hf.ne (by decide : (0 : Fin 4) ≠ 2)) (hf.ne (by decide : (0 : Fin 4) ≠ 3))
        ⟨by simpa [C, e01, e23] using hw₁_col.symm,
         by simpa [C, e02, e13] using hw₂_col.symm,
         by simpa [C, e03, e12] using hrem_eq,
         by simpa [C, e01, e02] using hc01_ne_02,
         by simpa [C, e01, e03] using hc01_ne_03,
         by simpa [C, e02, e03] using hc02_ne_03⟩
    · exact hstar_case 0 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (hw₁_col.symm.trans hw₂_col)

end FourCliquePatterns

end Papers.arxiv_2306_14682
