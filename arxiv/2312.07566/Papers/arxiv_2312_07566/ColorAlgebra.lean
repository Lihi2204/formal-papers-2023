module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennedy E. Ehimwenma, Junfeng Wang, Ze
   Zheng, Hongyu Zhou, "A symbolic-arithmetic for teaching double-black node removal in
   red-black trees", arXiv:2312.07566, https://arxiv.org/abs/2312.07566. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07566.Defs

/-!
# Symbolic Color Arithmetic (Section 3.1, Eq. (1)–(6))

This module formalizes the six symbolic-arithmetic color equations of Section 3.1
(`paper.md:78-89`) of `arXiv:2312.07566`, proves black-weight conservation and invertibility
on the consistent fragment Eq. (1)–(4), proves weight non-conservation on Eq. (5) and Eq. (6),
and formally proves the non-transposition remark of Section 3.1 (`paper.md:89`).

## Main results

* `eq1_black_add_black` .. `eq6_red_sub_black`: exact verification of Eq. (1)–(6).
* `blackWeight_addBlack`, `blackWeight_subBlack_of_ne_red`: exact black-weight conservation on
  Eq. (1)–(4).
* `subBlack_addBlack`, `addBlack_subBlack_of_ne_red`: mutual invertibility of `+ B` and `- B`
  between `{R, B}` and `{B, DB}`.
* `eq5_not_weight_conserving`, `eq6_not_weight_conserving`: exact failure of black-weight
  conservation in Eq. (5) and Eq. (6).
* `subBlack_not_injective`, `eq6_transposition_contradiction`, `add_left_cancel_fails`: formal
  proof of the Section 3.1 non-transposition remark (`paper.md:89`).
-/

public section

namespace Papers.arxiv_2312_07566

namespace Color

/-- Section 3.1, Eq. (1) (`paper.md:80`): `black + black = double black`. -/
theorem eq1_black_add_black : Color.add .black .black = some .doubleBlack := rfl

/-- Section 3.1, Eq. (2) (`paper.md:81`): `double black - black = black`. -/
theorem eq2_db_sub_black : Color.sub .doubleBlack .black = some .black := rfl

/-- Section 3.1, Eq. (3) (`paper.md:82`): `black - black = red`. -/
theorem eq3_black_sub_black : Color.sub .black .black = some .red := rfl

/-- Section 3.1, Eq. (4) (`paper.md:83`): `red + black = black`. -/
theorem eq4_red_add_black : Color.add .red .black = some .black := rfl

/-- Section 3.1, Eq. (5) (`paper.md:84`): `red + double black = black`. -/
theorem eq5_red_add_db : Color.add .red .doubleBlack = some .black := rfl

/-- Section 3.1, Eq. (6) (`paper.md:85`): `red - black = black`. -/
theorem eq6_red_sub_black : Color.sub .red .black = some .black := rfl

/-- Section 4.1 (`paper.md:197-201`): symmetric form `black + red = black` used in internal
black node and root deletion. -/
theorem black_add_red : Color.add .black .red = some .black := rfl

/-- Table 4, Step 3 (`paper.md:227`): symmetric form `double black + red = black` citing Eq. (5). -/
theorem db_add_red : Color.add .doubleBlack .red = some .black := rfl

/-- On standard colors `{red, black}`, Eq. (1) and Eq. (4) strictly add `1` to `blackWeight`. -/
theorem blackWeight_addBlack {c c' : Color} (h : c.addBlack = some c') :
    c'.blackWeight = c.blackWeight + 1 := by
  cases c with
  | red =>
    rw [addBlack_red, Option.some.injEq] at h
    subst h; rfl
  | black =>
    rw [addBlack_black, Option.some.injEq] at h
    subst h; rfl
  | doubleBlack =>
    rw [addBlack_doubleBlack] at h
    cases h

/-- On `{black, doubleBlack}`, Eq. (2) and Eq. (3) strictly subtract `1` from `blackWeight`. -/
theorem blackWeight_subBlack_of_ne_red {c : Color} (hc : c ≠ .red) :
    (c.subBlack).blackWeight + 1 = c.blackWeight := by
  cases c with
  | red => exact (hc rfl).elim
  | black => rfl
  | doubleBlack => rfl

/-- On standard colors `{red, black}`, `addBlackOrKeep` increases `blackWeight` by `1`. -/
theorem blackWeight_addBlackOrKeep {c : Color} (hc : c.isStandard) :
    c.addBlackOrKeep.blackWeight = c.blackWeight + 1 := by
  cases c with
  | red => rfl
  | black => rfl
  | doubleBlack => exact hc.elim

/-- On standard colors `{red, black}`, `- B` is a left inverse to `+ B` (Eq. (1)–(4)). -/
theorem subBlack_addBlack {c c' : Color} (h : c.addBlack = some c') :
    c'.subBlack = c := by
  cases c with
  | red =>
    rw [addBlack_red, Option.some.injEq] at h
    subst h; rfl
  | black =>
    rw [addBlack_black, Option.some.injEq] at h
    subst h; rfl
  | doubleBlack =>
    rw [addBlack_doubleBlack] at h
    cases h

/-- On `{black, doubleBlack}`, `+ B` is a left inverse to `- B` (Eq. (1)–(4)). -/
theorem addBlack_subBlack_of_ne_red {c : Color} (hc : c ≠ .red) :
    c.subBlack.addBlack = some c := by
  cases c with
  | red => exact (hc rfl).elim
  | black => rfl
  | doubleBlack => rfl

/-- On standard colors `{red, black}`, `addBlackOrKeep` never outputs `red`. -/
theorem addBlackOrKeep_ne_red {c : Color} : c.addBlackOrKeep ≠ .red := by
  cases c <;> decide

/-- Eq. (5) (`red + double black = black`) does not conserve `blackWeight`: `0 + 2 ≠ 1`. -/
theorem eq5_not_weight_conserving :
    Color.red.blackWeight + Color.doubleBlack.blackWeight ≠ Color.black.blackWeight := by
  decide

/-- Eq. (6) (`red - black = black`) increases `blackWeight` by `+1` instead of subtracting `1`. -/
theorem eq6_not_weight_conserving :
    (Color.subBlack .red).blackWeight = Color.red.blackWeight + 1 := rfl

/-- Exact characterization of when `subBlack` decreases `blackWeight` by `1`: if and only if
the operand is not `red` (excluding Eq. (6)). -/
theorem blackWeight_subBlack_add_one_iff {c : Color} :
    (c.subBlack).blackWeight + 1 = c.blackWeight ↔ c ≠ .red := by
  cases c <;> decide

/-- Section 3.1 (`paper.md:89`): `subBlack` is not injective because both `doubleBlack - black`
(Eq. (2)) and `red - black` (Eq. (6)) evaluate to `black`. -/
theorem subBlack_not_injective :
    ¬ Function.Injective Color.subBlack := by
  intro hinj
  have h : Color.doubleBlack = Color.red := hinj rfl
  cases h

/-- Section 3.1 (`paper.md:89`): transposing `- black` across `=` in Eq. (6)
(`red - black = black`) to `red = black + black` contradicts Eq. (1)
(`black + black = double black ≠ red`). -/
theorem eq6_transposition_contradiction :
    Color.sub .red .black = some .black ∧ Color.add .black .black ≠ some .red := by
  exact ⟨rfl, by decide⟩

/-- Section 3.1 (`paper.md:89`): left cancellation fails for symbolic color addition because
`red + black = black` (Eq. (4)) and `red + double black = black` (Eq. (5)). -/
theorem add_left_cancel_fails :
    Color.add .red .black = Color.add .red .doubleBlack ∧ Color.black ≠ Color.doubleBlack := by
  exact ⟨rfl, by decide⟩

end Color

end Papers.arxiv_2312_07566
