module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.MVAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Łukasiewicz Logic with `△` and Its Paraconsistent Expansion `Ł²_△`

This module formalizes the algebraic semantics, languages, derived connectives, conflation
duality, and conservative-extension embeddings for infinite-valued Łukasiewicz logic with the Baaz
`△` operator (`Ł_△`) and its two-valuation paraconsistent expansion (`Ł²_△`) in Lean with standard
axioms.

## Main declarations

- Standard `Ł_△`-algebra operations on `ℝ` and `[0, 1]`: `lukSim`, `lukTri`, `lukInf`, `lukSup`,
  `lukImp`, `lukMul`, `lukAdd`, `lukSub`, `lukIff`, `lukDualTri`, unit-interval closure lemmas,
  bridge to `MVAlgebra` on `Set.Icc (0 : ℝ) 1` (`coe_mvNeg_eq_lukSim`, `coe_mvAdd_eq_lukAdd`,
  `coe_mvMul_eq_lukMul`, `coe_mvImp_eq_lukImp`, `coe_mvSub_eq_lukSub`, `coe_mvSup_eq_lukSup`,
  `coe_mvInf_eq_lukInf`), derived-connective identities, and exact order/non-overflow/four-way
  partition equivalences (`lukImp_eq_one_iff`, `lukIff_eq_one_iff`, `lukTri_eq_one_iff`,
  `lukImp_lukSim_eq_one_iff`, `lukSub_add_non_overflow_iff`, `lukAdd_four_partition_iff`).
- Syntax and semantics of `Ł_△` and `Ł²_△`: `LukTriFullForm`, `LukTriFullValid`, `LukTriForm`,
  `LukTriValid`, `LukTriFullForm.toSmall`, `Luk2TriForm`, `Luk2TriValid`, conflation duality
  (`Luk2TriForm.eval_conflation`, `luk2TriValid_iff_forall_eval₁_eq_one`), and faithful embeddings
  (`LukTriForm.toLuk2`, `LukTriFullForm.toLuk2`, `lukTriValid_iff_luk2TriValid`,
  `lukTriFullValid_iff_luk2TriValid`).

## Source correspondence

Formalizes `main.tex` lines 231–271:

- `\label{def:Lukalgebra}` (lines 232–241): `lukSim`, `lukTri`, `lukInf`, `lukSup`, `lukImp`,
  `lukMul`, `lukAdd`, `lukSub`, `lukIff`, `lukDualTri`, and `Set.Icc (0 : ℝ) 1` `MVAlgebra` bridge.
- `\label{def:Lukasiewicz}` (lines 242–248): `LukTriFullForm`, `LukTriFullForm.eval`,
  `LukTriFullValid`, `LukTriForm`, `LukTriForm.eval`, `LukTriValid`.
- `\label{rem:smalllanguage}` (lines 249–255): derived connectives on `LukTriForm` and
  `Luk2TriForm`, `LukTriFullForm.toSmall`, `lukTriFullValid_iff_toSmall`.
- `\label{def:Luk2triangle}` (lines 256–270): `Luk2TriForm`, `Luk2TriForm.eval₁`,
  `Luk2TriForm.eval₂`, `Luk2TriForm.eval`, `Luk2TriValid`, conflation duality, and `toLuk2`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04565

/-! ### Section 1: Standard `Ł_△`-Algebra Operations and `MVAlgebra` Bridge -/

/-- Standard Łukasiewicz involutive negation `~a := 1 - a` on `ℝ`. -/
def lukSim (a : ℝ) : ℝ := 1 - a
@[grind =] theorem lukSim_def (a : ℝ) : lukSim a = 1 - a := rfl
/-- Standard Baaz `△` operator on `ℝ`, mapping `1` to `1` and all other values to `0`. -/
noncomputable def lukTri (a : ℝ) : ℝ :=
  have := Classical.propDecidable (a = 1); if a = 1 then 1 else 0
theorem lukTri_def (a : ℝ) :
    lukTri a = (have := Classical.propDecidable (a = 1); if a = 1 then 1 else 0) := rfl
@[simp, grind =] theorem lukTri_one : lukTri 1 = 1 := by classical simp [lukTri_def]
theorem lukTri_of_ne_one {a : ℝ} (ha : a ≠ 1) : lukTri a = 0 := by classical simp [lukTri_def, ha]
/-- Standard Łukasiewicz lattice meet `a ∧ b := min a b` on `ℝ`. -/
def lukInf (a b : ℝ) : ℝ := min a b
@[grind =] theorem lukInf_def (a b : ℝ) : lukInf a b = min a b := rfl
/-- Standard Łukasiewicz lattice join `a ∨ b := max a b` on `ℝ`. -/
def lukSup (a b : ℝ) : ℝ := max a b
@[grind =] theorem lukSup_def (a b : ℝ) : lukSup a b = max a b := rfl
/-- Standard Łukasiewicz implication `a → b := min 1 (1 - a + b)` on `ℝ`. -/
def lukImp (a b : ℝ) : ℝ := min 1 (1 - a + b)
@[grind =] theorem lukImp_def (a b : ℝ) : lukImp a b = min 1 (1 - a + b) := rfl
/-- Standard Łukasiewicz strong conjunction `a ⊙ b := max 0 (a + b - 1)` on `ℝ`. -/
def lukMul (a b : ℝ) : ℝ := max 0 (a + b - 1)
@[grind =] theorem lukMul_def (a b : ℝ) : lukMul a b = max 0 (a + b - 1) := rfl
/-- Standard Łukasiewicz truncated addition `a ⊕ b := min 1 (a + b)` on `ℝ`. -/
def lukAdd (a b : ℝ) : ℝ := min 1 (a + b)
@[grind =] theorem lukAdd_def (a b : ℝ) : lukAdd a b = min 1 (a + b) := rfl
/-- Standard Łukasiewicz truncated subtraction `a ⊖ b := max 0 (a - b)` on `ℝ`. -/
def lukSub (a b : ℝ) : ℝ := max 0 (a - b)
@[grind =] theorem lukSub_def (a b : ℝ) : lukSub a b = max 0 (a - b) := rfl
/-- Standard Łukasiewicz biconditional `(a → b) ⊙ (b → a)` on `ℝ`. -/
def lukIff (a b : ℝ) : ℝ := lukMul (lukImp a b) (lukImp b a)
@[grind =] theorem lukIff_def (a b : ℝ) : lukIff a b = lukMul (lukImp a b) (lukImp b a) := rfl
/-- Falsity-support dual Baaz operator `~△~b` on `ℝ`. -/
noncomputable def lukDualTri (b : ℝ) : ℝ := lukSim (lukTri (lukSim b))
theorem lukDualTri_def (b : ℝ) : lukDualTri b = lukSim (lukTri (lukSim b)) := rfl

/-- Characterization of the dual Baaz operator `lukDualTri b` as `0` at `0` and `1` otherwise. -/
theorem lukDualTri_eq_ite (b : ℝ) :
    lukDualTri b = (have := Classical.propDecidable (b = 0); if b = 0 then 0 else 1) := by
  classical
  rw [lukDualTri_def, lukSim_def, lukTri_def, lukSim_def]
  by_cases hb : b = 0
  · subst hb; norm_num
  · have h1 : 1 - b ≠ 1 := fun h ↦ hb (by linarith)
    simp [hb, h1]

@[simp, grind =] theorem lukDualTri_zero : lukDualTri 0 = 0 := by classical simp [lukDualTri_eq_ite]
theorem lukDualTri_of_ne_zero {b : ℝ} (hb : b ≠ 0) : lukDualTri b = 1 := by
  classical simp [lukDualTri_eq_ite, hb]

theorem lukSim_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : lukSim a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [lukSim_def]; exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
theorem lukTri_mem_Icc (a : ℝ) : lukTri a ∈ Set.Icc (0 : ℝ) 1 := by
  classical rw [lukTri_def]; split_ifs <;> constructor <;> norm_num
theorem lukDualTri_mem_Icc (b : ℝ) : lukDualTri b ∈ Set.Icc (0 : ℝ) 1 :=
  lukSim_mem_Icc (lukTri_mem_Icc (lukSim b))
theorem lukInf_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    lukInf a b ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min ha.1 hb.1, (min_le_left a b).trans ha.2⟩
theorem lukSup_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    lukSup a b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.trans (le_max_left a b), max_le ha.2 hb.2⟩
theorem lukImp_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    lukImp a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (by norm_num) (by linarith [ha.2, hb.1]), min_le_left 1 _⟩
theorem lukMul_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    lukMul a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le (by norm_num) (by linarith [ha.2, hb.2])⟩
theorem lukAdd_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    lukAdd a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (by norm_num) (by linarith [ha.1, hb.1]), min_le_left 1 _⟩
theorem lukSub_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    lukSub a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le (by norm_num) (by linarith [ha.2, hb.1])⟩
theorem lukIff_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    lukIff a b ∈ Set.Icc (0 : ℝ) 1 := lukMul_mem_Icc (lukImp_mem_Icc ha hb) (lukImp_mem_Icc hb ha)

/-- Non-negativity witness `0 ≤ (1 : ℝ)` equipping `Set.Icc (0 : ℝ) 1` with `MVAlgebra`. -/
instance instFactNonnegOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨by norm_num⟩

section MVBridge
variable (x y : Set.Icc (0 : ℝ) 1)
@[grind =] theorem coe_mvNeg_eq_lukSim : ((MVAlgebra.mvNeg x : Set.Icc (0 : ℝ) 1) : ℝ) =
    lukSim x := rfl
@[grind =] theorem coe_mvAdd_eq_lukAdd : ((MVAlgebra.mvAdd x y : Set.Icc (0 : ℝ) 1) : ℝ) =
    lukAdd x y := by rw [coe_mvAdd_icc, lukAdd_def, inf_comm]
@[grind =] theorem coe_mvMul_eq_lukMul : ((MVAlgebra.mvMul x y : Set.Icc (0 : ℝ) 1) : ℝ) =
    lukMul x y := by rw [coe_mvMul_icc, lukMul_def, sup_comm]
@[simp, grind =] theorem coe_mvImp_eq_lukImp : ((MVAlgebra.mvImp x y : Set.Icc (0 : ℝ) 1) : ℝ) =
    lukImp x y := by rw [MVAlgebra.mvImp_def, coe_mvAdd_icc, coe_mvNeg_icc, lukImp_def, inf_comm]
@[simp, grind =] theorem coe_mvSub_eq_lukSub : ((MVAlgebra.mvSub x y : Set.Icc (0 : ℝ) 1) : ℝ) =
    lukSub x y := by
  rw [MVAlgebra.mvSub_def, coe_mvMul_icc, coe_mvNeg_icc, lukSub_def, sup_comm]; congr 1; ring
@[grind =] theorem coe_mvSup_eq_lukSup : ((MVAlgebra.mvSup x y : Set.Icc (0 : ℝ) 1) : ℝ) =
    lukSup x y := by rw [coe_mvSup_icc, lukSup_def]
@[grind =] theorem coe_mvInf_eq_lukInf : ((MVAlgebra.mvInf x y : Set.Icc (0 : ℝ) 1) : ℝ) =
    lukInf x y := by rw [coe_mvInf_icc, lukInf_def]
end MVBridge

/-- Derived join identity `(a → b) → b = a ∨ b` on `[0, 1]`. -/
theorem lukImp_lukImp_eq_lukSup {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : lukImp (lukImp a b) b = lukSup a b := by
  have h := coe_mvSup_eq_lukSup ⟨a, ha⟩ ⟨b, hb⟩
  rw [MVAlgebra.mvSup_def, coe_mvAdd_eq_lukAdd, coe_mvNeg_eq_lukSim, coe_mvAdd_eq_lukAdd,
    coe_mvNeg_eq_lukSim] at h
  simpa [lukAdd_def, lukSim_def, lukImp_def] using h

/-- Derived meet identity `~(~a ∨ ~b) = a ∧ b` on `ℝ`. -/
theorem lukSim_lukSup_lukSim_eq_lukInf (a b : ℝ) :
    lukSim (lukSup (lukSim a) (lukSim b)) = lukInf a b := by
  simp only [lukSim_def, lukSup_def, lukInf_def]
  rcases le_total a b with hab | hba
  · rw [max_eq_left (by linarith), min_eq_left hab]; ring
  · rw [max_eq_right (by linarith), min_eq_right hba]; ring

/-- Derived truncated addition identity `~a → b = a ⊕ b` on `ℝ`. -/
theorem lukImp_lukSim_eq_lukAdd (a b : ℝ) : lukImp (lukSim a) b = lukAdd a b := by
  simp only [lukImp_def, lukSim_def, lukAdd_def]; congr 1; ring

/-- Derived strong conjunction identity `~(a → ~b) = a ⊙ b` on `ℝ`. -/
theorem lukSim_lukImp_lukSim_eq_lukMul (a b : ℝ) :
    lukSim (lukImp a (lukSim b)) = lukMul a b := by
  simp only [lukSim_def, lukImp_def, lukMul_def]
  rcases le_total 1 (1 - a + (1 - b)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Derived truncated subtraction identity `a ⊙ ~b = a ⊖ b` on `ℝ`. -/
theorem lukMul_lukSim_eq_lukSub (a b : ℝ) : lukMul a (lukSim b) = lukSub a b := by
  simp only [lukMul_def, lukSim_def, lukSub_def]; congr 1; ring

/-- Dual derived truncated subtraction identity `~(b → a) = b ⊖ a` on `ℝ`. -/
theorem lukSim_lukImp_eq_lukSub (a b : ℝ) : lukSim (lukImp b a) = lukSub b a := by
  have h := lukSim_lukImp_lukSim_eq_lukMul b (lukSim a)
  have ha : lukSim (lukSim a) = a := by simp only [lukSim_def]; ring
  rw [ha] at h
  exact h.trans (lukMul_lukSim_eq_lukSub b a)

/-- Order characterization of Łukasiewicz implication: `a → b = 1 ↔ a ≤ b`. -/
@[simp, grind =] theorem lukImp_eq_one_iff {a b : ℝ} : lukImp a b = 1 ↔ a ≤ b := by
  rw [lukImp_def, min_eq_left_iff]; constructor <;> intro h <;> linarith

/-- Equality characterization of Łukasiewicz biconditional: `(a ↔ b) = 1 ↔ a = b`. -/
@[simp, grind =] theorem lukIff_eq_one_iff {a b : ℝ} : lukIff a b = 1 ↔ a = b := by
  simp only [lukIff_def, lukMul_def, lukImp_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have hmax : min 1 (1 - a + b) + min 1 (1 - b + a) - 1 = 1 := by
    rcases le_total 0 (min 1 (1 - a + b) + min 1 (1 - b + a) - 1) with h0 | h0
    · rwa [max_eq_right h0] at h
    · rw [max_eq_left h0] at h; norm_num at h
  have h1 : min 1 (1 - a + b) ≤ 1 := min_le_left _ _
  have h2 : min 1 (1 - b + a) ≤ 1 := min_le_left _ _
  have hab : 1 ≤ 1 - a + b := min_eq_left_iff.mp (by linarith)
  have hba : 1 ≤ 1 - b + a := min_eq_left_iff.mp (by linarith)
  linarith

/-- Characterization of `lukTri a = 1`: `△a = 1 ↔ a = 1`. -/
@[simp, grind =] theorem lukTri_eq_one_iff {a : ℝ} : lukTri a = 1 ↔ a = 1 := by
  classical rw [lukTri_def]; split_ifs with h <;> simp [h]

/-- Non-overflow characterization via implication into negation: `x → ~y = 1 ↔ x + y ≤ 1`. -/
theorem lukImp_lukSim_eq_one_iff {x y : ℝ} : lukImp x (lukSim y) = 1 ↔ x + y ≤ 1 := by
  rw [lukImp_eq_one_iff, lukSim_def]; constructor <;> intro h <;> linarith

/-- Non-overflow cancellation characterization on `[0, 1]`: `(x ⊕ y) ⊖ y = x ↔ x + y ≤ 1`. -/
theorem lukSub_add_non_overflow_iff {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : lukSub (lukAdd x y) y = x ↔ x + y ≤ 1 := by
  simp only [lukSub_def, lukAdd_def]
  refine ⟨fun h ↦ ?_, fun hle ↦ by rw [min_eq_right hle, add_sub_cancel_right, max_eq_right hx.1]⟩
  by_contra hgt; push Not at hgt
  rw [min_eq_left (by linarith), max_eq_right (by linarith [hy.2])] at h; linarith

private lemma lukAdd3_eq_one_iff {a b c : ℝ} (hc : 0 ≤ c) :
    lukAdd (lukAdd a b) c = 1 ↔ 1 ≤ a + b + c := by
  simp only [lukAdd_def, min_eq_left_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases le_total 1 (a + b) with hab | hab
  · linarith
  · rw [min_eq_right hab] at h; linarith
  · rw [min_eq_left hab]; linarith
  · rw [min_eq_right hab]; linarith

private lemma lukAdd3_of_le_one {a b c : ℝ} (hc : 0 ≤ c) (h : a + b + c ≤ 1) :
    lukAdd (lukAdd a b) c = a + b + c := by
  have hab : min 1 (a + b) = a + b := min_eq_right (by linarith)
  simp only [lukAdd_def]; rw [hab, min_eq_right h]

/-- Exact four-way partition sum characterization on `[0, 1]` encoding `part1` and `part2`. -/
theorem lukAdd_four_partition_iff {x₁ x₂ x₃ x₄ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hx₃ : x₃ ∈ Set.Icc (0 : ℝ) 1) (hx₄ : x₄ ∈ Set.Icc (0 : ℝ) 1) :
    (lukAdd (lukAdd (lukAdd x₁ x₂) x₃) x₄ = 1 ∧
      lukSub (lukAdd (lukAdd (lukAdd x₁ x₂) x₃) x₄) x₁ = lukAdd (lukAdd x₂ x₃) x₄ ∧
      lukSub (lukAdd (lukAdd (lukAdd x₁ x₂) x₃) x₄) x₂ = lukAdd (lukAdd x₁ x₃) x₄ ∧
      lukSub (lukAdd (lukAdd (lukAdd x₁ x₂) x₃) x₄) x₃ = lukAdd (lukAdd x₁ x₂) x₄ ∧
      lukSub (lukAdd (lukAdd (lukAdd x₁ x₂) x₃) x₄) x₄ = lukAdd (lukAdd x₁ x₂) x₃) ↔
      x₁ + x₂ + x₃ + x₄ = 1 := by
  have h1234_ge : lukAdd (lukAdd (lukAdd x₁ x₂) x₃) x₄ = 1 ↔ 1 ≤ x₁ + x₂ + x₃ + x₄ := by
    rw [lukAdd_def, min_eq_left_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases le_total 1 (x₁ + x₂ + x₃) with h123 | h123
    · linarith [hx₄.1]
    · rw [lukAdd3_of_le_one hx₃.1 h123] at h; linarith
    · rw [(lukAdd3_eq_one_iff hx₃.1).mpr h123]; linarith [hx₄.1]
    · rw [lukAdd3_of_le_one hx₃.1 h123]; linarith
  have hdrop {a b c d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
      (hs : lukSub 1 d = lukAdd (lukAdd a b) c) (hgt : 1 < a + b + c + d) : d = 0 := by
    have hsub : 1 - d = lukAdd (lukAdd a b) c := by
      simpa [lukSub_def, max_eq_right (sub_nonneg.mpr hd.2)] using hs
    rcases lt_or_ge (a + b + c) 1 with hlt | hge
    · have heq := lukAdd3_of_le_one hc hlt.le; linarith
    · have heq := (lukAdd3_eq_one_iff hc).mpr hge; linarith
  constructor
  · rintro ⟨htop, hs1, hs2, hs3, hs4⟩
    have hge1 : 1 ≤ x₁ + x₂ + x₃ + x₄ := h1234_ge.mp htop
    rw [htop] at hs1 hs2 hs3 hs4
    by_contra hne
    have hgt : 1 < x₁ + x₂ + x₃ + x₄ := lt_of_le_of_ne hge1 (Ne.symm hne)
    have z1 := hdrop hx₁ hx₄.1 hs1 (by linarith)
    have z2 := hdrop hx₂ hx₄.1 hs2 (by linarith)
    have z3 := hdrop hx₃ hx₄.1 hs3 (by linarith)
    have z4 := hdrop hx₄ hx₃.1 hs4 hgt
    linarith
  · intro hsum
    have htop : lukAdd (lukAdd (lukAdd x₁ x₂) x₃) x₄ = 1 := h1234_ge.mpr hsum.symm.le
    refine ⟨htop, ?_, ?_, ?_, ?_⟩ <;> rw [htop, lukSub_def]
    · rw [max_eq_right (sub_nonneg.mpr hx₁.2), lukAdd3_of_le_one hx₄.1 (by linarith [hx₁.1])]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr hx₂.2), lukAdd3_of_le_one hx₄.1 (by linarith [hx₂.1])]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr hx₃.2), lukAdd3_of_le_one hx₄.1 (by linarith [hx₃.1])]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr hx₄.2), lukAdd3_of_le_one hx₃.1 (by linarith [hx₄.1])]
      linarith

/-! ### Section 2: Languages and Semantics of `Ł_△` and `Ł²_△` -/

/-- Full formula language of `Ł_△` containing all standard connectives directly. -/
inductive LukTriFullForm (V : Type*) : Type _ where
  /-- Propositional variable `p`. -/
  | var : V → LukTriFullForm V
  /-- Involutive Łukasiewicz negation `~φ`. -/
  | sim : LukTriFullForm V → LukTriFullForm V
  /-- Baaz `△` operator `△φ`. -/
  | tri : LukTriFullForm V → LukTriFullForm V
  /-- Lattice meet `φ ∧ ψ`. -/
  | inf : LukTriFullForm V → LukTriFullForm V → LukTriFullForm V
  /-- Lattice join `φ ∨ ψ`. -/
  | sup : LukTriFullForm V → LukTriFullForm V → LukTriFullForm V
  /-- Łukasiewicz implication `φ → ψ`. -/
  | imp : LukTriFullForm V → LukTriFullForm V → LukTriFullForm V
  /-- Strong Łukasiewicz conjunction `φ ⊙ ψ`. -/
  | mul : LukTriFullForm V → LukTriFullForm V → LukTriFullForm V
  /-- Truncated Łukasiewicz disjunction `φ ⊕ ψ`. -/
  | add : LukTriFullForm V → LukTriFullForm V → LukTriFullForm V
  /-- Truncated Łukasiewicz difference `φ ⊖ ψ`. -/
  | sub : LukTriFullForm V → LukTriFullForm V → LukTriFullForm V
  deriving DecidableEq, Repr

namespace LukTriFullForm

/-- Derived biconditional `(φ → ψ) ⊙ (ψ → φ)` in the full `Ł_△` language. -/
abbrev iff {V : Type*} (φ ψ : LukTriFullForm V) : LukTriFullForm V := .mul (.imp φ ψ) (.imp ψ φ)

/-- Standard `[0, 1]`-valued evaluation of a full `Ł_△` formula under `v : V → ℝ`. -/
noncomputable def eval {V : Type*} (v : V → ℝ) : LukTriFullForm V → ℝ
  | .var p => v p
  | .sim φ => lukSim (φ.eval v)
  | .tri φ => lukTri (φ.eval v)
  | .inf φ ψ => lukInf (φ.eval v) (ψ.eval v)
  | .sup φ ψ => lukSup (φ.eval v) (ψ.eval v)
  | .imp φ ψ => lukImp (φ.eval v) (ψ.eval v)
  | .mul φ ψ => lukMul (φ.eval v) (ψ.eval v)
  | .add φ ψ => lukAdd (φ.eval v) (ψ.eval v)
  | .sub φ ψ => lukSub (φ.eval v) (ψ.eval v)

section EvalSimp
variable {V : Type*} (v : V → ℝ) (p : V) (φ ψ : LukTriFullForm V)
@[simp, grind =] theorem eval_var : (var p).eval v = v p := rfl
@[simp, grind =] theorem eval_sim : (sim φ).eval v = lukSim (φ.eval v) := rfl
@[simp, grind =] theorem eval_tri : (tri φ).eval v = lukTri (φ.eval v) := rfl
@[simp, grind =] theorem eval_inf : (inf φ ψ).eval v = lukInf (φ.eval v) (ψ.eval v) := rfl
@[simp, grind =] theorem eval_sup : (sup φ ψ).eval v = lukSup (φ.eval v) (ψ.eval v) := rfl
@[simp, grind =] theorem eval_imp : (imp φ ψ).eval v = lukImp (φ.eval v) (ψ.eval v) := rfl
@[simp, grind =] theorem eval_mul : (mul φ ψ).eval v = lukMul (φ.eval v) (ψ.eval v) := rfl
@[simp, grind =] theorem eval_add : (add φ ψ).eval v = lukAdd (φ.eval v) (ψ.eval v) := rfl
@[simp, grind =] theorem eval_sub : (sub φ ψ).eval v = lukSub (φ.eval v) (ψ.eval v) := rfl
theorem eval_iff : (iff φ ψ).eval v = lukIff (φ.eval v) (ψ.eval v) := rfl
end EvalSimp

theorem eval_mem_Icc {V : Type*} {v : V → ℝ} (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ φ : LukTriFullForm V, φ.eval v ∈ Set.Icc (0 : ℝ) 1
  | .var p => hv p
  | .sim φ => lukSim_mem_Icc (eval_mem_Icc hv φ)
  | .tri _ => lukTri_mem_Icc _
  | .inf φ ψ => lukInf_mem_Icc (eval_mem_Icc hv φ) (eval_mem_Icc hv ψ)
  | .sup φ ψ => lukSup_mem_Icc (eval_mem_Icc hv φ) (eval_mem_Icc hv ψ)
  | .imp φ ψ => lukImp_mem_Icc (eval_mem_Icc hv φ) (eval_mem_Icc hv ψ)
  | .mul φ ψ => lukMul_mem_Icc (eval_mem_Icc hv φ) (eval_mem_Icc hv ψ)
  | .add φ ψ => lukAdd_mem_Icc (eval_mem_Icc hv φ) (eval_mem_Icc hv ψ)
  | .sub φ ψ => lukSub_mem_Icc (eval_mem_Icc hv φ) (eval_mem_Icc hv ψ)

end LukTriFullForm

/-- Semantic validity of a full `Ł_△` formula across all `[0, 1]`-valued valuations. -/
def LukTriFullValid {V : Type*} (φ : LukTriFullForm V) : Prop :=
  ∀ v : V → ℝ, (∀ p, v p ∈ Set.Icc (0 : ℝ) 1) → φ.eval v = 1
theorem lukTriFullValid_def {V : Type*} (φ : LukTriFullForm V) :
    LukTriFullValid φ ↔ ∀ v : V → ℝ, (∀ p, v p ∈ Set.Icc (0 : ℝ) 1) → φ.eval v = 1 := Iff.rfl

/-- Compact formula language of `Ł_△` generated by `var`, `~`, `△`, and `→`. -/
inductive LukTriForm (V : Type*) : Type _ where
  /-- Propositional variable `p`. -/
  | var : V → LukTriForm V
  /-- Involutive Łukasiewicz negation `~φ`. -/
  | sim : LukTriForm V → LukTriForm V
  /-- Baaz `△` operator `△φ`. -/
  | tri : LukTriForm V → LukTriForm V
  /-- Łukasiewicz implication `φ → ψ`. -/
  | imp : LukTriForm V → LukTriForm V → LukTriForm V
  deriving DecidableEq, Repr

namespace LukTriForm

/-- Derived lattice join `φ ∨ ψ := (φ → ψ) → ψ` in `LukTriForm`. -/
def sup {V : Type*} (φ ψ : LukTriForm V) : LukTriForm V := .imp (.imp φ ψ) ψ
/-- Derived lattice meet `φ ∧ ψ := ~(~φ ∨ ~ψ)` in `LukTriForm`. -/
def inf {V : Type*} (φ ψ : LukTriForm V) : LukTriForm V := .sim (.sup (.sim φ) (.sim ψ))
/-- Derived truncated disjunction `φ ⊕ ψ := ~φ → ψ` in `LukTriForm`. -/
def add {V : Type*} (φ ψ : LukTriForm V) : LukTriForm V := .imp (.sim φ) ψ
/-- Derived strong conjunction `φ ⊙ ψ := ~(φ → ~ψ)` in `LukTriForm`. -/
def mul {V : Type*} (φ ψ : LukTriForm V) : LukTriForm V := .sim (.imp φ (.sim ψ))
/-- Derived truncated subtraction `φ ⊖ ψ := φ ⊙ ~ψ` in `LukTriForm`. -/
def sub {V : Type*} (φ ψ : LukTriForm V) : LukTriForm V := .mul φ (.sim ψ)
/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ⊙ (ψ → φ)` in `LukTriForm`. -/
def iff {V : Type*} (φ ψ : LukTriForm V) : LukTriForm V := .mul (.imp φ ψ) (.imp ψ φ)

/-- Syntactic AST size of a compact `Ł_△` formula. -/
def size {V : Type*} : LukTriForm V → ℕ
  | .var _ => 1
  | .sim φ | .tri φ => φ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1

@[simp, grind =] theorem size_var {V : Type*} (p : V) : (var p).size = 1 := rfl
@[simp, grind =] theorem size_sim {V : Type*} (φ : LukTriForm V) : (sim φ).size = φ.size + 1 := rfl
@[simp, grind =] theorem size_tri {V : Type*} (φ : LukTriForm V) : (tri φ).size = φ.size + 1 := rfl
@[simp, grind =] theorem size_imp {V : Type*} (φ ψ : LukTriForm V) :
    (imp φ ψ).size = φ.size + ψ.size + 1 := rfl

/-- Finite set of syntactic subformulas of a compact `Ł_△` formula. -/
def subformulas {V : Type*} [DecidableEq V] : LukTriForm V → Finset (LukTriForm V)
  | .var p => {.var p}
  | .sim φ => insert (.sim φ) φ.subformulas
  | .tri φ => insert (.tri φ) φ.subformulas
  | .imp φ ψ => insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas)

@[simp] theorem self_mem_subformulas {V : Type*} [DecidableEq V] (φ : LukTriForm V) :
    φ ∈ φ.subformulas := by cases φ <;> simp [subformulas]

/-- Standard `[0, 1]`-valued evaluation of a compact `Ł_△` formula under `v : V → ℝ`. -/
noncomputable def eval {V : Type*} (v : V → ℝ) : LukTriForm V → ℝ
  | .var p => v p
  | .sim φ => lukSim (φ.eval v)
  | .tri φ => lukTri (φ.eval v)
  | .imp φ ψ => lukImp (φ.eval v) (ψ.eval v)

section EvalSimp
variable {V : Type*} (v : V → ℝ) (p : V) (φ ψ : LukTriForm V)
@[simp, grind =] theorem eval_var : (var p).eval v = v p := rfl
@[simp, grind =] theorem eval_sim : (sim φ).eval v = lukSim (φ.eval v) := rfl
@[simp, grind =] theorem eval_tri : (tri φ).eval v = lukTri (φ.eval v) := rfl
@[simp, grind =] theorem eval_imp : (imp φ ψ).eval v = lukImp (φ.eval v) (ψ.eval v) := rfl
@[simp, grind =] theorem eval_add : (φ.add ψ).eval v = lukAdd (φ.eval v) (ψ.eval v) :=
  lukImp_lukSim_eq_lukAdd _ _
@[simp, grind =] theorem eval_mul : (φ.mul ψ).eval v = lukMul (φ.eval v) (ψ.eval v) :=
  lukSim_lukImp_lukSim_eq_lukMul _ _
@[simp, grind =] theorem eval_sub : (φ.sub ψ).eval v = lukSub (φ.eval v) (ψ.eval v) := by
  rw [sub, eval_mul, eval_sim, lukMul_lukSim_eq_lukSub]
@[simp, grind =] theorem eval_iff : (φ.iff ψ).eval v = lukIff (φ.eval v) (ψ.eval v) := by
  rw [iff, eval_mul, eval_imp, eval_imp, lukIff_def]
end EvalSimp

theorem eval_mem_Icc {V : Type*} {v : V → ℝ} (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ φ : LukTriForm V, φ.eval v ∈ Set.Icc (0 : ℝ) 1
  | .var p => hv p
  | .sim φ => lukSim_mem_Icc (eval_mem_Icc hv φ)
  | .tri _ => lukTri_mem_Icc _
  | .imp φ ψ => lukImp_mem_Icc (eval_mem_Icc hv φ) (eval_mem_Icc hv ψ)

theorem eval_sup {V : Type*} {v : V → ℝ} (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1)
    (φ ψ : LukTriForm V) : (φ.sup ψ).eval v = lukSup (φ.eval v) (ψ.eval v) :=
  lukImp_lukImp_eq_lukSup (eval_mem_Icc hv φ) (eval_mem_Icc hv ψ)
theorem eval_inf {V : Type*} {v : V → ℝ} (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1)
    (φ ψ : LukTriForm V) : (φ.inf ψ).eval v = lukInf (φ.eval v) (ψ.eval v) := by
  rw [inf, eval_sim, eval_sup hv, eval_sim, eval_sim, lukSim_lukSup_lukSim_eq_lukInf]

end LukTriForm

/-- Semantic validity of a compact `Ł_△` formula across all `[0, 1]`-valued valuations. -/
def LukTriValid {V : Type*} (φ : LukTriForm V) : Prop :=
  ∀ v : V → ℝ, (∀ p, v p ∈ Set.Icc (0 : ℝ) 1) → φ.eval v = 1
theorem lukTriValid_def {V : Type*} (φ : LukTriForm V) :
    LukTriValid φ ↔ ∀ v : V → ℝ, (∀ p, v p ∈ Set.Icc (0 : ℝ) 1) → φ.eval v = 1 := Iff.rfl

/-- Translation from the full `Ł_△` syntax into the compact `{var, ~, △, →}` language. -/
def LukTriFullForm.toSmall {V : Type*} : LukTriFullForm V → LukTriForm V
  | .var p => .var p
  | .sim φ => .sim φ.toSmall
  | .tri φ => .tri φ.toSmall
  | .inf φ ψ => φ.toSmall.inf ψ.toSmall
  | .sup φ ψ => φ.toSmall.sup ψ.toSmall
  | .imp φ ψ => .imp φ.toSmall ψ.toSmall
  | .mul φ ψ => φ.toSmall.mul ψ.toSmall
  | .add φ ψ => φ.toSmall.add ψ.toSmall
  | .sub φ ψ => φ.toSmall.sub ψ.toSmall

/-- Evaluation preservation of `LukTriFullForm.toSmall` on `[0, 1]`-valued valuations. -/
theorem LukTriFullForm.eval_toSmall {V : Type*} {v : V → ℝ}
    (hv : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ φ : LukTriFullForm V, φ.toSmall.eval v = φ.eval v
  | .var _ => rfl
  | .sim φ | .tri φ => by simp [toSmall, eval_toSmall hv φ]
  | .inf φ ψ => by rw [toSmall, LukTriForm.eval_inf hv, eval_toSmall hv φ, eval_toSmall hv ψ]; rfl
  | .sup φ ψ => by rw [toSmall, LukTriForm.eval_sup hv, eval_toSmall hv φ, eval_toSmall hv ψ]; rfl
  | .imp φ ψ | .mul φ ψ | .add φ ψ | .sub φ ψ =>
    by simp [toSmall, eval_toSmall hv φ, eval_toSmall hv ψ]

/-- Equivalence between validity in the full `Ł_△` syntax and validity of `toSmall`. -/
theorem lukTriFullValid_iff_toSmall {V : Type*} (φ : LukTriFullForm V) :
    LukTriFullValid φ ↔ LukTriValid φ.toSmall :=
  ⟨fun h v hv ↦ (LukTriFullForm.eval_toSmall hv φ).trans (h v hv),
    fun h v hv ↦ (LukTriFullForm.eval_toSmall hv φ).symm.trans (h v hv)⟩

/-- Formula language of `Ł²_△` expanding compact `Ł_△` with paraconsistent negation `¬`. -/
inductive Luk2TriForm (V : Type*) : Type _ where
  /-- Propositional variable `p`. -/
  | var : V → Luk2TriForm V
  /-- Paraconsistent Belnap–Dunn negation `¬φ` swapping truth and falsity support. -/
  | neg : Luk2TriForm V → Luk2TriForm V
  /-- Involutive Łukasiewicz negation `~φ`. -/
  | sim : Luk2TriForm V → Luk2TriForm V
  /-- Baaz `△` operator `△φ`. -/
  | tri : Luk2TriForm V → Luk2TriForm V
  /-- Łukasiewicz implication `φ → ψ`. -/
  | imp : Luk2TriForm V → Luk2TriForm V → Luk2TriForm V
  deriving DecidableEq, Repr

namespace Luk2TriForm

/-- Derived lattice join `φ ∨ ψ := (φ → ψ) → ψ` in `Luk2TriForm`. -/
def sup {V : Type*} (φ ψ : Luk2TriForm V) : Luk2TriForm V := .imp (.imp φ ψ) ψ
/-- Derived lattice meet `φ ∧ ψ := ~(~φ ∨ ~ψ)` in `Luk2TriForm`. -/
def inf {V : Type*} (φ ψ : Luk2TriForm V) : Luk2TriForm V := .sim (.sup (.sim φ) (.sim ψ))
/-- Derived truncated disjunction `φ ⊕ ψ := ~φ → ψ` in `Luk2TriForm`. -/
def add {V : Type*} (φ ψ : Luk2TriForm V) : Luk2TriForm V := .imp (.sim φ) ψ
/-- Derived strong conjunction `φ ⊙ ψ := ~(φ → ~ψ)` in `Luk2TriForm`. -/
def mul {V : Type*} (φ ψ : Luk2TriForm V) : Luk2TriForm V := .sim (.imp φ (.sim ψ))
/-- Derived truncated subtraction `φ ⊖ ψ := φ ⊙ ~ψ` in `Luk2TriForm`. -/
def sub {V : Type*} (φ ψ : Luk2TriForm V) : Luk2TriForm V := .mul φ (.sim ψ)
/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ⊙ (ψ → φ)` in `Luk2TriForm`. -/
def iff {V : Type*} (φ ψ : Luk2TriForm V) : Luk2TriForm V := .mul (.imp φ ψ) (.imp ψ φ)

/-- Syntactic AST size of an `Ł²_△` formula. -/
def size {V : Type*} : Luk2TriForm V → ℕ
  | .var _ => 1
  | .neg φ | .sim φ | .tri φ => φ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1

@[simp, grind =] theorem size_var {V : Type*} (p : V) : (var p).size = 1 := rfl
@[simp, grind =] theorem size_neg {V : Type*} (φ : Luk2TriForm V) : (neg φ).size = φ.size + 1 := rfl
@[simp, grind =] theorem size_sim {V : Type*} (φ : Luk2TriForm V) : (sim φ).size = φ.size + 1 := rfl
@[simp, grind =] theorem size_tri {V : Type*} (φ : Luk2TriForm V) : (tri φ).size = φ.size + 1 := rfl
@[simp, grind =] theorem size_imp {V : Type*} (φ ψ : Luk2TriForm V) :
    (imp φ ψ).size = φ.size + ψ.size + 1 := rfl

/-- Syntactic size of any `Ł²_△` formula is at least `1`. -/
theorem size_pos {V : Type*} : ∀ φ : Luk2TriForm V, 1 ≤ φ.size
  | .var _ => le_rfl
  | .neg _ | .sim _ | .tri _ | .imp _ _ => Nat.le_add_left 1 _

mutual
/-- Support-of-truth valuation `v₁(φ)` of an `Ł²_△` formula. -/
noncomputable def eval₁ {V : Type*} (v₁ v₂ : V → ℝ) : Luk2TriForm V → ℝ
  | .var p => v₁ p
  | .neg φ => φ.eval₂ v₁ v₂
  | .sim φ => lukSim (φ.eval₁ v₁ v₂)
  | .tri φ => lukTri (φ.eval₁ v₁ v₂)
  | .imp φ ψ => lukImp (φ.eval₁ v₁ v₂) (ψ.eval₁ v₁ v₂)

/-- Support-of-falsity valuation `v₂(φ)` of an `Ł²_△` formula. -/
noncomputable def eval₂ {V : Type*} (v₁ v₂ : V → ℝ) : Luk2TriForm V → ℝ
  | .var p => v₂ p
  | .neg φ => φ.eval₁ v₁ v₂
  | .sim φ => lukSim (φ.eval₂ v₁ v₂)
  | .tri φ => lukDualTri (φ.eval₂ v₁ v₂)
  | .imp φ ψ => lukSub (ψ.eval₂ v₁ v₂) (φ.eval₂ v₁ v₂)
end

/-- Combined pair valuation `v(φ) = (v₁(φ), v₂(φ))` of an `Ł²_△` formula. -/
noncomputable def eval {V : Type*} (v₁ v₂ : V → ℝ) (φ : Luk2TriForm V) : ℝ × ℝ :=
  (φ.eval₁ v₁ v₂, φ.eval₂ v₁ v₂)

section EvalSimp
variable {V : Type*} (v₁ v₂ : V → ℝ) (p : V) (φ ψ : Luk2TriForm V)
theorem eval_def : φ.eval v₁ v₂ = (φ.eval₁ v₁ v₂, φ.eval₂ v₁ v₂) := rfl
@[simp, grind =] theorem eval₁_var : (var p).eval₁ v₁ v₂ = v₁ p := rfl
@[simp, grind =] theorem eval₂_var : (var p).eval₂ v₁ v₂ = v₂ p := rfl
@[simp, grind =] theorem eval₁_neg : (neg φ).eval₁ v₁ v₂ = φ.eval₂ v₁ v₂ := rfl
@[simp, grind =] theorem eval₂_neg : (neg φ).eval₂ v₁ v₂ = φ.eval₁ v₁ v₂ := rfl
@[simp, grind =] theorem eval₁_sim : (sim φ).eval₁ v₁ v₂ = lukSim (φ.eval₁ v₁ v₂) := rfl
@[simp, grind =] theorem eval₂_sim : (sim φ).eval₂ v₁ v₂ = lukSim (φ.eval₂ v₁ v₂) := rfl
@[simp, grind =] theorem eval₁_tri : (tri φ).eval₁ v₁ v₂ = lukTri (φ.eval₁ v₁ v₂) := rfl
@[simp, grind =] theorem eval₂_tri : (tri φ).eval₂ v₁ v₂ = lukDualTri (φ.eval₂ v₁ v₂) := rfl
@[simp, grind =] theorem eval₁_imp :
    (imp φ ψ).eval₁ v₁ v₂ = lukImp (φ.eval₁ v₁ v₂) (ψ.eval₁ v₁ v₂) := rfl
@[simp, grind =] theorem eval₂_imp :
    (imp φ ψ).eval₂ v₁ v₂ = lukSub (ψ.eval₂ v₁ v₂) (φ.eval₂ v₁ v₂) := rfl
end EvalSimp

theorem eval_mem_Icc {V : Type*} {v₁ v₂ : V → ℝ}
    (hv₁ : ∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1) (hv₂ : ∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ φ : Luk2TriForm V, φ.eval₁ v₁ v₂ ∈ Set.Icc (0 : ℝ) 1 ∧ φ.eval₂ v₁ v₂ ∈ Set.Icc (0 : ℝ) 1
  | .var p => ⟨hv₁ p, hv₂ p⟩
  | .neg φ => (eval_mem_Icc hv₁ hv₂ φ).symm
  | .sim φ => let ⟨h1, h2⟩ := eval_mem_Icc hv₁ hv₂ φ; ⟨lukSim_mem_Icc h1, lukSim_mem_Icc h2⟩
  | .tri _ => ⟨lukTri_mem_Icc _, lukDualTri_mem_Icc _⟩
  | .imp φ ψ =>
    let ⟨hφ1, hφ2⟩ := eval_mem_Icc hv₁ hv₂ φ; let ⟨hψ1, hψ2⟩ := eval_mem_Icc hv₁ hv₂ ψ
    ⟨lukImp_mem_Icc hφ1 hψ1, lukSub_mem_Icc hψ2 hφ2⟩

private lemma eval_conflation_aux {V : Type*} (v₁ v₂ : V → ℝ) :
    ∀ φ : Luk2TriForm V,
      φ.eval₁ (fun p ↦ 1 - v₂ p) (fun p ↦ 1 - v₁ p) = 1 - φ.eval₂ v₁ v₂ ∧
        φ.eval₂ (fun p ↦ 1 - v₂ p) (fun p ↦ 1 - v₁ p) = 1 - φ.eval₁ v₁ v₂
  | .var _ => ⟨rfl, rfl⟩
  | .neg φ => (eval_conflation_aux v₁ v₂ φ).symm
  | .sim φ => by
    obtain ⟨ih1, ih2⟩ := eval_conflation_aux v₁ v₂ φ
    simp [ih1, ih2, lukSim_def]
  | .tri φ => by
    obtain ⟨ih1, ih2⟩ := eval_conflation_aux v₁ v₂ φ
    simp only [eval₁_tri, eval₂_tri, ih1, ih2, lukDualTri_def, lukSim_def]
    have hsub : 1 - (1 - φ.eval₁ v₁ v₂) = φ.eval₁ v₁ v₂ := by ring
    rw [hsub]
    exact ⟨by ring, rfl⟩
  | .imp φ ψ => by
    obtain ⟨ihφ1, ihφ2⟩ := eval_conflation_aux v₁ v₂ φ
    obtain ⟨ihψ1, ihψ2⟩ := eval_conflation_aux v₁ v₂ ψ
    simp only [eval₁_imp, eval₂_imp, ihφ1, ihφ2, ihψ1, ihψ2]
    have hshift (x y : ℝ) : lukSub (1 - x) (1 - y) = lukSub y x := by
      simp only [lukSub_def]; congr 1; ring
    have h1 := lukSim_lukImp_eq_lukSub (1 - ψ.eval₂ v₁ v₂) (1 - φ.eval₂ v₁ v₂)
    have h2 := lukSim_lukImp_eq_lukSub (ψ.eval₁ v₁ v₂) (φ.eval₁ v₁ v₂)
    rw [lukSim_def, hshift] at h1
    rw [lukSim_def] at h2
    rw [hshift]
    exact ⟨by linarith, by linarith⟩

/-- Conflation duality for `Ł²_△`: evaluating at `(1 - v₂, 1 - v₁)` yields
`(1 - v₂(φ), 1 - v₁(φ))`. -/
theorem eval_conflation {V : Type*} {v₁ v₂ : V → ℝ}
    (hv₁ : ∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1) (hv₂ : ∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1)
    (φ : Luk2TriForm V) :
    φ.eval (fun p ↦ 1 - v₂ p) (fun p ↦ 1 - v₁ p) =
      (1 - φ.eval₂ v₁ v₂, 1 - φ.eval₁ v₁ v₂) := by
  have _ := eval_mem_Icc hv₁ hv₂ φ
  obtain ⟨h1, h2⟩ := eval_conflation_aux v₁ v₂ φ; rw [eval_def, h1, h2]

end Luk2TriForm

/-- Semantic validity of an `Ł²_△` formula: `v(φ) = (1, 0)` for all `v₁, v₂ : V → [0, 1]`. -/
def Luk2TriValid {V : Type*} (φ : Luk2TriForm V) : Prop :=
  ∀ v₁ v₂ : V → ℝ, (∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1) → (∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1) →
    φ.eval v₁ v₂ = (1, 0)
theorem luk2TriValid_def {V : Type*} (φ : Luk2TriForm V) :
    Luk2TriValid φ ↔ ∀ v₁ v₂ : V → ℝ, (∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1) →
      (∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1) → φ.eval v₁ v₂ = (1, 0) := Iff.rfl

/-- By conflation duality, `Ł²_△`-validity is equivalent to `eval₁ = 1` on all `[0, 1]` pairs. -/
theorem luk2TriValid_iff_forall_eval₁_eq_one {V : Type*} (φ : Luk2TriForm V) :
    Luk2TriValid φ ↔ ∀ v₁ v₂ : V → ℝ, (∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1) →
      (∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1) → φ.eval₁ v₁ v₂ = 1 := by
  refine ⟨fun h v₁ v₂ hv₁ hv₂ ↦ congrArg Prod.fst (h v₁ v₂ hv₁ hv₂), fun h v₁ v₂ hv₁ hv₂ ↦ ?_⟩
  rw [Luk2TriForm.eval_def]; refine Prod.ext (h v₁ v₂ hv₁ hv₂) ?_
  have h1 := h (fun p ↦ 1 - v₂ p) (fun p ↦ 1 - v₁ p)
    (fun p ↦ lukSim_mem_Icc (hv₂ p)) (fun p ↦ lukSim_mem_Icc (hv₁ p))
  have hconf := (Luk2TriForm.eval_conflation_aux v₁ v₂ φ).1; linarith

/-- Inclusion of compact `Ł_△` formulas into `Ł²_△` as the `¬`-free fragment. -/
def LukTriForm.toLuk2 {V : Type*} : LukTriForm V → Luk2TriForm V
  | .var p => .var p
  | .sim φ => .sim φ.toLuk2
  | .tri φ => .tri φ.toLuk2
  | .imp φ ψ => .imp φ.toLuk2 ψ.toLuk2

@[simp, grind =] lemma LukTriForm.toLuk2_var {V : Type*} (p : V) :
    (LukTriForm.var p).toLuk2 = .var p := rfl
@[simp, grind =] lemma LukTriForm.toLuk2_sim {V : Type*} (φ : LukTriForm V) :
    φ.sim.toLuk2 = .sim φ.toLuk2 := rfl
@[simp, grind =] lemma LukTriForm.toLuk2_tri {V : Type*} (φ : LukTriForm V) :
    φ.tri.toLuk2 = .tri φ.toLuk2 := rfl
@[simp, grind =] lemma LukTriForm.toLuk2_imp {V : Type*} (φ ψ : LukTriForm V) :
    (φ.imp ψ).toLuk2 = .imp φ.toLuk2 ψ.toLuk2 := rfl

/-- Inclusion of full `Ł_△` formulas into `Ł²_△` via `toSmall`. -/
def LukTriFullForm.toLuk2 {V : Type*} (φ : LukTriFullForm V) : Luk2TriForm V := φ.toSmall.toLuk2

@[simp, grind =] theorem LukTriForm.eval₁_toLuk2 {V : Type*} (v₁ v₂ : V → ℝ) :
    ∀ φ : LukTriForm V, φ.toLuk2.eval₁ v₁ v₂ = φ.eval v₁
  | .var _ => rfl
  | .sim φ | .tri φ => by simp [toLuk2, eval₁_toLuk2 v₁ v₂ φ]
  | .imp φ ψ => by simp [toLuk2, eval₁_toLuk2 v₁ v₂ φ, eval₁_toLuk2 v₁ v₂ ψ]

/-- Conservative extension theorem: `φ` is `Ł_△`-valid iff `φ.toLuk2` is `Ł²_△`-valid. -/
theorem lukTriValid_iff_luk2TriValid {V : Type*} (φ : LukTriForm V) :
    LukTriValid φ ↔ Luk2TriValid φ.toLuk2 := by
  rw [luk2TriValid_iff_forall_eval₁_eq_one]
  exact ⟨fun h v₁ v₂ hv₁ _ ↦ (LukTriForm.eval₁_toLuk2 v₁ v₂ φ).trans (h v₁ hv₁),
    fun h v hv ↦ (LukTriForm.eval₁_toLuk2 v v φ).symm.trans (h v v hv hv)⟩

/-- Full-language conservative extension: `φ` is `Ł_△`-valid iff `φ.toLuk2` is `Ł²_△`-valid. -/
theorem lukTriFullValid_iff_luk2TriValid {V : Type*} (φ : LukTriFullForm V) :
    LukTriFullValid φ ↔ Luk2TriValid φ.toLuk2 :=
  (lukTriFullValid_iff_toSmall φ).trans (lukTriValid_iff_luk2TriValid φ.toSmall)

end Papers.arxiv_2303_04565
