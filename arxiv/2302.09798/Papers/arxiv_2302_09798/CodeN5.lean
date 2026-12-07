module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v1,
   https://arxiv.org/abs/2302.09798v1, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09798.CodeN5Parts
public import Papers.arxiv_2302_09798.TwoBalls

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Code Constructions for `N ∈ {5, 6}` and Redundancy Bounds

This module formalizes the remaining constructions and theorems of Section 5 (`\label{sec_N5}`)
of Ye, Liu, Zhang, and Ge (`arXiv:2302.09798`): the Sima–Raviv–Bruck two-deletion code bridge
`\label{lem_2deletioncode}`, the segment parity-check isolation argument, Theorem
`\label{thm_construction4}` for `N = 5`, the `N = 6` code remark (`L1050–1052`), the
non-divisible extension `\label{rmk_extension}` (`L1053–1055`), the discrepancy disproof for
`hBlockLiteral` at `L1009`/`L1013`, and concrete non-vacuity witnesses, all proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.09798».lem_2deletioncode`, `simaRavivBruckCode_redundancy`:
  Sima–Raviv–Bruck two-deletion/insertion code correctness and `7 log₂ n + O(1)` redundancy
  (`\label{lem_2deletioncode}`, `L884–889`).
* `Papers.«arxiv-2302.09798».segSubword_syndrome_eq_repaired`: exact agreement between
  `fBlock`/`hBlockRepaired` and `InformationTheory.simaF`/`simaH` (`L1013` repaired).
* `Papers.«arxiv-2302.09798».patternSixWord`, `patternSixWord_apply`,
  `patternSixWord_mem_boundedPeriodFree`: period-`6` block witness `000111... ∈ R(n, 3, 3)`.
* `Papers.arxiv_2302_09798.erratum_hBlockLiteral_ne_simaH`,
  `erratum_simaH_literal_not_deletion_code`: Discrepancy disproofs showing that the literal
  `m^{(0)}` formula in `L1009` breaks `h_k(x) = h(x[km+1 : km+2m])` (`L1013`) on a word in
  `R(44, 3, 3)` (`P = 3`, `m = 22`, `n = 44`) as well as two-deletion correctness.
* `Papers.«arxiv-2302.09798».thm_construction4_isCode`, `thm_construction4_redundancy`,
  `thm_construction4`: correctness and redundancy bound for `n5Code` at `N = 5`
  (`\label{thm_construction4}`, `L1016–1048`).
* `Papers.«arxiv-2302.09798».rmk_n6_isCode`, `rmk_n6_redundancy`: `N = 6` code construction and
  redundancy bound (`L1050–1052`).
* `Papers.«arxiv-2302.09798».rmk_extension_isCode`, `rmk_extension_redundancy`,
  `rmk_extension_n6_isCode`, `rmk_extension_n6_redundancy`: zero-padded extension `n5CodeExt` for
  `m ∤ n` and unconditional redundancy bounds for all `n ≥ 1` (`\label{rmk_extension}`).
* `Papers.«arxiv-2302.09798».n5Code_nonempty_witness`: joint non-vacuity witness in `R(n, 3, 3)`
  and `n5Code` / `n5CodeExt`.

## Source correspondence

* `RC_2insertion.tex`: L874–889 (`\label{eq:fh}`,
  `\label{lem_2deletioncode}`), L1002–1048 (`\label{thm_construction4}`), L1050–1052 (`N = 6`
  remark), L1053–1055 (`\label{rmk_extension}`).

## Formalization notes

* `RC_2insertion.tex:1009, 1013`: `h_k(x)` at `L1009` writes `m^{(0)}`
  (`TauCeti.vtSyndrome 1`) whereas `\label{eq:fh}` (`L878`) defines `h(x)` with `m^{(1)}`
  (`TauCeti.vtSyndrome 2`), falsifying `h_k(x) = h(x[km+1 : km+2m])` at `L1013` and two-deletion
  correctness; disproved in `erratum_hBlockLiteral_ne_simaH` and
  `erratum_simaH_literal_not_deletion_code`, and repaired via `hBlockRepaired` (`n5Code` and
  `n5CodeExt`).
-/

public section

namespace Papers.arxiv_2302_09798

open PaperLib

/-! ### 1. Sima–Raviv–Bruck bridge and segment syndrome identities -/

/-- Lemma `\ref{lem_2deletioncode}` (`L884–888`): for `3 ≤ n`, every Sima–Raviv–Bruck code is a
`2`-deletion code and an `(n, 1; B^{I(2)})`-insertion reconstruction code. -/
theorem lem_2deletioncode {n : ℕ} (hn : 3 ≤ n) (a₁ : ZMod (2 * n)) (a₂ : ZMod (n ^ 2))
    (a₃ : ZMod (n ^ 3)) (a₄ : ZMod 3) (a₅ : ZMod (2 * n)) :
    Set.IsDeletionCode (InformationTheory.simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅) 2 ∧
      Set.IsInsertionReconstructionCode
        (InformationTheory.simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅) 2 1 :=
  ⟨InformationTheory.isDeletionCode_simaRavivBruckCode hn a₁ a₂ a₃ a₄ a₅,
    (Set.isInsertionReconstructionCode_one_iff_isDeletionCode _ 2).mpr
      (InformationTheory.isDeletionCode_simaRavivBruckCode hn a₁ a₂ a₃ a₄ a₅)⟩

/-- Redundancy bound `7 * log₂ n + log₂ 12` (`L889`) for the Sima–Raviv–Bruck code at `n ≥ 3`. -/
theorem simaRavivBruckCode_redundancy {n : ℕ} (hn : 3 ≤ n) :
    ∃ a₁ : ZMod (2 * n), ∃ a₂ : ZMod (n ^ 2), ∃ a₃ : ZMod (n ^ 3),
      ∃ a₄ : ZMod 3, ∃ a₅ : ZMod (2 * n), ∃ C : Finset (Fin n → ZMod 2),
        (C : Set (Fin n → ZMod 2)) = InformationTheory.simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅ ∧
        Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 1 ∧
        (2 : ℝ) ^ n / (12 * (n : ℝ) ^ 7) ≤ (C.card : ℝ) ∧
        (n : ℝ) - Real.logb 2 (C.card : ℝ) ≤ 7 * Real.logb 2 (n : ℝ) + Real.logb 2 12 := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, C, hC_eq, hdel, hcard⟩ :=
    InformationTheory.exists_simaRavivBruckCode_card_ge n hn
  have hC_rec : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 1 :=
    (Set.isInsertionReconstructionCode_one_iff_isDeletionCode _ 2).mpr (hC_eq ▸ hdel)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_pos : (0 : ℝ) < (2 : ℝ) ^ n / (12 * (n : ℝ) ^ 7) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hq_pos hcard
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) (pow_ne_zero 7 hn_pos.ne'), Real.logb_pow] at hlog
  push_cast at hlog
  exact ⟨a₁, a₂, a₃, a₄, a₅, C, hC_eq, hC_rec, hcard, by linarith⟩

private lemma zmod_cast_val_eq_of_eq {M₁ M₂ : ℕ} (hM : M₁ = M₂) (a : ℕ) :
    (a : ZMod M₁).val = (a : ZMod M₂).val := by
  subst hM; rfl

private lemma zmod_cast_eq_iff_of_eq {M₁ M₂ : ℕ} (hM : M₁ = M₂) (a b : ℕ) :
    ((a : ZMod M₁) = (b : ZMod M₁)) ↔ ((a : ZMod M₂) = (b : ZMod M₂)) := by
  subst hM; rfl

/-- Exact coordinatewise agreement (`L1013`, repaired) between
`(fBlock m k x, hBlockRepaired m k x)` and
`(simaF (2 * m) (segSubword m k x), simaH (2 * m) (segSubword m k x))`. -/
theorem segSubword_syndrome_eq_repaired {n : ℕ} (m k : ℕ) (x : Fin n → ZMod 2) :
    let z := segSubword m k x
    (fBlock m k x).1.val = (InformationTheory.simaF (2 * m) z).1.val ∧
      (fBlock m k x).2.1.val = (InformationTheory.simaF (2 * m) z).2.1.val ∧
      (fBlock m k x).2.2.val = (InformationTheory.simaF (2 * m) z).2.2.val ∧
      (hBlockRepaired m k x).1 = (InformationTheory.simaH (2 * m) z).1 ∧
      (hBlockRepaired m k x).2.val = (InformationTheory.simaH (2 * m) z).2.val := by
  intro z
  rw [fBlock_def, hBlockRepaired_def, InformationTheory.simaF_def, InformationTheory.simaH_def]
  exact ⟨zmod_cast_val_eq_of_eq (by ring) _, zmod_cast_val_eq_of_eq (by ring) _,
    zmod_cast_val_eq_of_eq (by ring) _, rfl, zmod_cast_val_eq_of_eq (by ring) _⟩

private lemma fBlock_eq_iff_simaF_eq {n : ℕ} (m k : ℕ) (x y : Fin n → ZMod 2) :
    fBlock m k x = fBlock m k y ↔
      InformationTheory.simaF (2 * m) (segSubword m k x) =
        InformationTheory.simaF (2 * m) (segSubword m k y) := by
  rw [fBlock_def, fBlock_def, Prod.mk.injEq, Prod.mk.injEq, InformationTheory.simaF_eq_iff,
    zmod_cast_eq_iff_of_eq (by ring : 4 * m = 2 * (2 * m)),
    zmod_cast_eq_iff_of_eq (by ring : 4 * m ^ 2 = (2 * m) ^ 2),
    zmod_cast_eq_iff_of_eq (by ring : 8 * m ^ 3 = (2 * m) ^ 3)]

private lemma hBlockRepaired_eq_iff_simaH_eq {n : ℕ} (m k : ℕ) (x y : Fin n → ZMod 2) :
    hBlockRepaired m k x = hBlockRepaired m k y ↔
      InformationTheory.simaH (2 * m) (segSubword m k x) =
        InformationTheory.simaH (2 * m) (segSubword m k y) := by
  rw [hBlockRepaired_def, hBlockRepaired_def, Prod.mk.injEq, InformationTheory.simaH_eq_iff,
    zmod_cast_eq_iff_of_eq (by ring : 4 * m = 2 * (2 * m))]

/-! ### 2. Periodic-block pattern `000111...` and discrepancy #2 (`L1009`/`L1013`) -/

/-- Repeating `000111...` binary word of length `n`, avoiding bounded periods `≤ 3` of length
`> 3`. -/
def patternSixWord (n : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if i.val % 6 < 3 then 0 else 1

@[simp]
theorem patternSixWord_apply (n : ℕ) (i : Fin n) :
    patternSixWord n i = if i.val % 6 < 3 then 0 else 1 := by rfl

/-- For every `n`, `patternSixWord n` belongs to `R(n, 3, 3)`. -/
theorem patternSixWord_mem_boundedPeriodFree (n : ℕ) :
    patternSixWord n ∈ Set.boundedPeriodFreeSet (ZMod 2) n 3 3 := by
  rw [Set.mem_boundedPeriodFreeSet_iff, List.isBoundedPeriodFree_iff]
  intro u hu p hp1 hp3 hup
  by_contra! hgt
  rcases hu with ⟨s, t, hst⟩
  have hlen_fn : (List.ofFn (patternSixWord n)).length = n := List.length_ofFn
  have hsl : s.length + u.length ≤ n := by
    have := congrArg List.length hst
    simp only [List.length_append, hlen_fn] at this; omega
  have hget : ∀ j (hj : j < 4), u[j]'(by omega) = patternSixWord n ⟨s.length + j, by omega⟩ :=
    fun j hj ↦ by
      have hopt : some (u[j]'(by omega)) = some (patternSixWord n ⟨s.length + j, by omega⟩) :=
        calc some (u[j]'(by omega))
          _ = u[j]? := (List.getElem?_eq_getElem (by omega)).symm
          _ = (u ++ t)[j]? := (List.getElem?_append_left (by omega)).symm
          _ = ((List.ofFn (patternSixWord n)).drop s.length)[j]? := by
                rw [← hst, List.append_assoc, List.drop_left]
          _ = (List.ofFn (patternSixWord n))[s.length + j]? := by rw [List.getElem?_drop]
          _ = some (patternSixWord n ⟨s.length + j, by omega⟩) := by
                rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
      exact Option.some.inj hopt
  have hper := (List.hasBoundedPeriod_iff_getElem).mp hup
  have hmod : s.length % 6 = 0 ∨ s.length % 6 = 1 ∨ s.length % 6 = 2 ∨
      s.length % 6 = 3 ∨ s.length % 6 = 4 ∨ s.length % 6 = 5 := by omega
  rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl
  · have e0 := hper.2.2 0 (by omega)
    have e1 := hper.2.2 1 (by omega)
    have e2 := hper.2.2 2 (by omega)
    rw [hget 0 (by decide), hget 1 (by decide)] at e0
    rw [hget 1 (by decide), hget 2 (by decide)] at e1
    rw [hget 2 (by decide), hget 3 (by decide)] at e2
    simp only [patternSixWord_apply] at e0 e1 e2
    rcases hmod with hm | hm | hm | hm | hm | hm <;>
      simp [Nat.add_mod, hm, show (0 : ZMod 2) ≠ 1 by decide,
        show (1 : ZMod 2) ≠ 0 by decide] at e0 e1 e2
  · have e0 := hper.2.2 0 (by omega)
    have e1 := hper.2.2 1 (by omega)
    rw [hget 0 (by decide), hget 2 (by decide)] at e0
    rw [hget 1 (by decide), hget 3 (by decide)] at e1
    simp only [patternSixWord_apply] at e0 e1
    rcases hmod with hm | hm | hm | hm | hm | hm <;>
      simp [Nat.add_mod, hm, show (0 : ZMod 2) ≠ 1 by decide,
        show (1 : ZMod 2) ≠ 0 by decide] at e0 e1
  · have e0 := hper.2.2 0 (by omega)
    rw [hget 0 (by decide), hget 3 (by decide)] at e0
    simp only [patternSixWord_apply] at e0
    rcases hmod with hm | hm | hm | hm | hm | hm <;>
      simp [Nat.add_mod, hm, show (0 : ZMod 2) ≠ 1 by decide,
        show (1 : ZMod 2) ≠ 0 by decide] at e0

/-- Discrepancy disproof (`RC_2insertion.tex:1009, 1013`): under the parameter regime
`P = 3`, `m = 7 * P + 1 = 22`, `n = 44` (`m < n`, `m ∣ n`) and `x ∈ R(44, 3, 3)`, the literal
`m^{(0)}` formula `hBlockLiteral` at `L1009` differs from `simaH (2 * m) (segSubword m 0 x)`
(`59 ≠ 9`), falsifying `h_k(x) = h(x[km+1 : km+2m])` at `L1013`. -/
theorem erratum_hBlockLiteral_ne_simaH :
    let P := 3
    let m := 7 * P + 1
    let n := 44
    let x := patternSixWord n
    m < n ∧ m ∣ n ∧ x ∈ Set.boundedPeriodFreeSet (ZMod 2) n 3 P ∧
      (hBlockLiteral m 0 x).2.val ≠ (InformationTheory.simaH (2 * m) (segSubword m 0 x)).2.val := by
  refine ⟨by decide, by decide, patternSixWord_mem_boundedPeriodFree 44, ?_⟩
  rw [hBlockLiteral_def, InformationTheory.simaH_def]
  have hseg : segSubword 22 0 (patternSixWord 44) = patternSixWord 44 := by
    funext i
    rw [segSubword_apply (by decide : (0 + 2) * 22 ≤ 44)]
    exact congrArg (patternSixWord 44) (Fin.ext (by simp))
  rw [hseg, InformationTheory.adjTransitionInd_def,
    TauCeti.vtSyndrome_one_eq, InformationTheory.vtSyndrome_two_eq]
  have hind : ∀ i : Fin 43,
      (if patternSixWord 44 ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = 0 ∧
          patternSixWord 44 ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = 1
        then (1 : ZMod 2) else 0) =
      if i.val % 6 = 2 then 1 else 0 := by
    intro i
    simp only [patternSixWord_apply]
    have hm : i.val % 6 = 0 ∨ i.val % 6 = 1 ∨ i.val % 6 = 2 ∨
        i.val % 6 = 3 ∨ i.val % 6 = 4 ∨ i.val % 6 = 5 := by omega
    rcases hm with hm | hm | hm | hm | hm | hm <;>
      simp [Nat.add_mod, hm, show (0 : ZMod 2) ≠ 1 by decide,
        show (1 : ZMod 2) ≠ 0 by decide]
  dsimp only
  simp only [hind]
  have h1 : (((∑ i : Fin 43, (i.val + 1) *
      (if i.val % 6 = 2 then (1 : ZMod 2) else 0).val : ℕ) : ZMod (4 * 22))).val = 59 := by
    decide
  have h2 : (((∑ i : Fin 43, ((i.val + 1) * (i.val + 2) / 2) *
      (if i.val % 6 = 2 then (1 : ZMod 2) else 0).val : ℕ) : ZMod (2 * (2 * 22)))).val = 9 := by
    decide
  rw [h1, h2]
  decide

/-- Discrepancy disproof (two-deletion non-uniqueness under `m^{(0)}`): replacing `m^{(1)}`
(`TauCeti.vtSyndrome 2`) in `InformationTheory.simaH` by `m^{(0)}` (`TauCeti.vtSyndrome 1`, as
written in `L1009`) breaks two-deletion uniqueness (and produces `6` common `2`-insertions) on
distinct length-`6` words `![0, 0, 1, 0, 1, 1]` and `![0, 1, 1, 0, 0, 1]`. -/
theorem erratum_simaH_literal_not_deletion_code :
    let x : Fin 6 → ZMod 2 := ![0, 0, 1, 0, 1, 1]
    let y : Fin 6 → ZMod 2 := ![0, 1, 1, 0, 0, 1]
    x ≠ y ∧
      InformationTheory.simaF 6 x = InformationTheory.simaF 6 y ∧
      (hammingNorm (InformationTheory.adjTransitionInd 0 1 x) : ZMod 3) =
        (hammingNorm (InformationTheory.adjTransitionInd 0 1 y) : ZMod 3) ∧
      (TauCeti.vtSyndrome 1 (InformationTheory.adjTransitionInd 0 1 x) : ZMod (2 * 6)) =
        (TauCeti.vtSyndrome 1 (InformationTheory.adjTransitionInd 0 1 y) : ZMod (2 * 6)) ∧
      ([0, 0, 0, 1] : List (ZMod 2)).length = 6 - 2 ∧
      ([0, 0, 0, 1] : List (ZMod 2)).Sublist (List.ofFn x) ∧
      ([0, 0, 0, 1] : List (ZMod 2)).Sublist (List.ofFn y) ∧
      (List.insertionBall (List.ofFn x) 2 ∩ List.insertionBall (List.ofFn y) 2).card = 6 := by
  intro x y
  refine ⟨by decide, ?_, ?_, ?_, by decide, by decide, by decide, ?_⟩
  · rw [InformationTheory.simaF_def, InformationTheory.simaF_def]
    have hind : InformationTheory.adjTransitionInd 1 0 x =
        InformationTheory.adjTransitionInd 1 0 y := by
      rw [InformationTheory.adjTransitionInd_def, InformationTheory.adjTransitionInd_def]
      decide
    rw [hind]
  · rw [← hammingWeight_eq_hammingNorm, ← hammingWeight_eq_hammingNorm,
      hammingWeight_eq_count_one, hammingWeight_eq_count_one,
      InformationTheory.adjTransitionInd_def, InformationTheory.adjTransitionInd_def]
    decide
  · rw [InformationTheory.adjTransitionInd_def, InformationTheory.adjTransitionInd_def]
    decide
  · have hox : List.ofFn x = [0] ++ [0] ++ [1, 0] ++ [1] ++ [1] := by decide
    have hoy : List.ofFn y = [0] ++ [compBit 0] ++ [1, 0] ++ [compBit 1] ++ [1] := by
      simp only [compBit_zero, compBit_one]; decide
    rw [hox, hoy, card_inter_insertionBall_two_wrap_diff_ends [0] [1] rfl
      (by simp only [compBit_one]; decide)
      (by simp only [compBit_zero]; decide)]
    obtain ⟨_, hSab, hSa'b', _, _, hsum, hSab'_eq, hSa'b_eq⟩ :=
      partition_inter_two_diff_ends 0 1
        (rfl : ([1, 0] : List (ZMod 2)).length = ([1, 0] : List (ZMod 2)).length)
        (by simp only [compBit_one]; decide)
        (by simp only [compBit_zero]; decide)
    have hSab'2 : (List.insertionBall ([1, 0] ++ [1]) 1 ∩
        List.insertionBall ([compBit 0] ++ [1, 0]) 1).card = 2 := by
      have heq1 : ([1, 0] ++ [1] : List (ZMod 2)) = [1] ++ [0, 1] := by decide
      have heq2 : ([compBit 0] ++ [1, 0] : List (ZMod 2)) = [1] ++ [1, 0] := by
        simp [compBit_zero]
      rw [heq1, heq2, inter_insertionBall_one_append_left [1] (by decide) (by decide),
        Finset.card_image_of_injective _ fun _ _ h ↦ List.append_cancel_left h]
      exact (List.card_inter_insertionBall_eq_two_iff_typeAConfusable (by decide) (by decide)).mpr
        ((List.typeAConfusable_iff _ _).mpr ⟨[], [], 0, 1, 2, by decide, by decide,
          by simp [List.altWord_succ], by simp [List.altWord_succ]⟩)
    have hSa'b2 : (List.insertionBall ([0] ++ [1, 0]) 1 ∩
        List.insertionBall ([1, 0] ++ [compBit 1]) 1).card = 2 := by
      have heq1 : ([0] ++ [1, 0] : List (ZMod 2)) = [0, 1] ++ [0] := by decide
      have heq2 : ([1, 0] ++ [compBit 1] : List (ZMod 2)) = [1, 0] ++ [0] := by
        simp [compBit_one]
      rw [heq1, heq2, inter_insertionBall_one_append_right [0] (by decide) (by decide),
        Finset.card_image_of_injective _ fun _ _ h ↦ List.append_cancel_right h]
      exact (List.card_inter_insertionBall_eq_two_iff_typeAConfusable (by decide) (by decide)).mpr
        ((List.typeAConfusable_iff _ _).mpr ⟨[], [], 0, 1, 2, by decide, by decide,
          by simp [List.altWord_succ], by simp [List.altWord_succ]⟩)
    let S := List.insertionBall ([0] ++ [1, 0] ++ [1]) 2 ∩
      List.insertionBall ([compBit 0] ++ [1, 0] ++ [compBit 1]) 2
    have hw1 : ([0, 1, 1, 0, 0, 1] : List (ZMod 2)) ∈ startsEndsWithSet S 0 1 := by
      simp only [S, mem_startsEndsWithSet, Finset.mem_inter, List.mem_insertionBall_iff,
        compBit_zero, compBit_one]
      exact ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, rfl, rfl⟩
    have hw2 : ([1, 0, 1, 0, 1, 0] : List (ZMod 2)) ∈
        startsEndsWithSet S (compBit 0) (compBit 1) := by
      simp only [S, mem_startsEndsWithSet, Finset.mem_inter, List.mem_insertionBall_iff,
        compBit_zero, compBit_one]
      exact ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, rfl, rfl⟩
    have hSab1 : 1 ≤ (startsEndsWithSet S 0 1).card := Finset.card_pos.mpr ⟨_, hw1⟩
    have hSa'b'1 : 1 ≤ (startsEndsWithSet S (compBit 0) (compBit 1)).card :=
      Finset.card_pos.mpr ⟨_, hw2⟩
    dsimp only [S] at hSab1 hSa'b'1
    rw [hsum, hSab'_eq, hSa'b_eq, hSab'2, hSa'b2]
    omega

/-! ### 3. Core segment-isolation contradiction engine -/

private lemma ofFn_segSubword_eq {n m k : ℕ} (hk : (k + 2) * m ≤ n) (x : Fin n → ZMod 2) :
    List.ofFn (segSubword m k x) = ((List.ofFn x).drop (k * m)).take (2 * m) := by
  have hmul : (k + 2) * m = k * m + 2 * m := by ring
  refine List.ext_getElem ?_ fun i hi _ ↦ ?_
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
    exact segSubword_apply hk x ⟨i, by simpa using hi⟩

private lemma ofFn_segSubword_decomp {Nbar m k : ℕ} (hk : (k + 2) * m ≤ Nbar)
    {x : Fin Nbar → ZMod 2} {u mid v : List (ZMod 2)}
    (hx : List.ofFn x = u ++ mid ++ v)
    (hkm : k * m ≤ u.length) (hend : u.length + mid.length ≤ (k + 2) * m) :
    List.ofFn (segSubword m k x) =
      u.drop (k * m) ++ mid ++ v.take ((k + 2) * m - (u.length + mid.length)) := by
  have hmul : (k + 2) * m = k * m + 2 * m := by ring
  rw [ofFn_segSubword_eq hk x, hx, List.append_assoc u mid v,
    List.drop_append_of_le_length hkm, ← List.append_assoc, List.take_append]
  have hlen_left : (u.drop (k * m) ++ mid).length ≤ 2 * m := by
    simp only [List.length_append, List.length_drop]
    omega
  rw [List.take_of_length_le hlen_left]
  congr 2
  simp only [List.length_append, List.length_drop]
  omega

private lemma getElem_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h; rfl

private lemma segSubword_eq_of_disjoint_range {Nbar m k k' : ℕ}
    (hk' : (k' + 2) * m ≤ Nbar) {x y : Fin Nbar → ZMod 2} {u midx midy v : List (ZMod 2)}
    (hmid : midx.length = midy.length)
    (hx : List.ofFn x = u ++ midx ++ v) (hy : List.ofFn y = u ++ midy ++ v)
    (hkm : k * m ≤ u.length) (hend : u.length + midx.length ≤ (k + 2) * m)
    (hdisj : k' + 2 ≤ k ∨ k + 2 ≤ k') :
    segSubword m k' x = segSubword m k' y := by
  funext i
  rw [segSubword_apply hk', segSubword_apply hk']
  have hi2 : i.val < 2 * m := i.isLt
  have hidx_eq : (List.ofFn x)[k' * m + i.val]'(by simp; nlinarith) =
      (List.ofFn y)[k' * m + i.val]'(by simp; nlinarith) := by
    rcases hdisj with hle | hge
    · have hlt : k' * m + i.val < u.length := by nlinarith
      have hxf : List.ofFn x = u ++ (midx ++ v) := by rw [hx, List.append_assoc]
      have hyf : List.ofFn y = u ++ (midy ++ v) := by rw [hy, List.append_assoc]
      rw [getElem_list_eq hxf (k' * m + i.val) (by simp; nlinarith),
        List.getElem_append_left hlt,
        getElem_list_eq hyf (k' * m + i.val) (by simp; nlinarith),
        List.getElem_append_left hlt]
    · have hge_x : (u ++ midx).length ≤ k' * m + i.val := by
        simp only [List.length_append]; nlinarith
      have hge_y : (u ++ midy).length ≤ k' * m + i.val := by
        simp only [List.length_append]; nlinarith
      rw [getElem_list_eq hx (k' * m + i.val) (by simp; nlinarith),
        List.getElem_append_right hge_x,
        getElem_list_eq hy (k' * m + i.val) (by simp; nlinarith),
        List.getElem_append_right hge_y]
      congr 1
      simp only [List.length_append, hmid]
  simpa [List.getElem_ofFn] using hidx_eq

private lemma block_eq_of_sum_eq {β : Type*} [AddCommGroup β]
    {S : Finset ℕ} {g₁ g₂ : ℕ → β} {k : ℕ} (hk : k ∈ S)
    (hsum : ∑ k' ∈ S, g₁ k' = ∑ k' ∈ S, g₂ k')
    (heq : ∀ k' ∈ S, k' ≠ k → g₁ k' = g₂ k') : g₁ k = g₂ k := by
  have h1 := Finset.add_sum_erase S g₁ hk
  have h2 := Finset.add_sum_erase S g₂ hk
  have hs : ∑ k' ∈ S.erase k, g₁ k' = ∑ k' ∈ S.erase k, g₂ k' :=
    Finset.sum_congr rfl fun k' hk' ↦
      heq k' (Finset.mem_of_mem_erase hk') (Finset.ne_of_mem_erase hk')
  rw [← h1, ← h2, hs] at hsum
  exact add_right_cancel hsum

private lemma exists_covering_seg_index {Nbar m pos len : ℕ} (hm : 0 < m)
    (hm_lt : m < Nbar) (hm_dvd : m ∣ Nbar) (hlen : len ≤ m) (hpos : pos + len ≤ Nbar) :
    let k := min (pos / m) (Nbar / m - 2)
    k ∈ Finset.range (Nbar / m - 1) ∧ (k + 2) * m ≤ Nbar ∧
      k * m ≤ pos ∧ pos + len ≤ (k + 2) * m := by
  obtain ⟨q, rfl⟩ := hm_dvd
  have hq2 : 2 ≤ q := by
    by_contra! hlt
    have : m * q ≤ m := (Nat.mul_le_mul_left m (by omega : q ≤ 1)).trans (Nat.mul_one m).le
    omega
  have hdiv : m * q / m = q := Nat.mul_div_right q hm
  intro k
  have hk_def : k = min (pos / m) (q - 2) := by dsimp [k]; rw [hdiv]
  refine ⟨Finset.mem_range.mpr (by rw [hdiv]; omega), ?_, ?_, ?_⟩
  · have hk_le : k + 2 ≤ q := by omega
    calc (k + 2) * m ≤ q * m := Nat.mul_le_mul_right m hk_le
      _ = m * q := Nat.mul_comm q m
  · have hdiv_mul : (pos / m) * m ≤ pos := by
      simpa [Nat.mul_comm] using Nat.mul_div_le pos m
    have hk_le : k ≤ pos / m := min_le_left _ _
    exact (Nat.mul_le_mul_right m hk_le).trans hdiv_mul
  · by_cases hcase : pos / m ≤ q - 2
    · have hk_eq : k = pos / m := by rw [hk_def, min_eq_left hcase]
      have hlt_succ : pos < (pos / m + 1) * m := by
        simpa [Nat.mul_comm] using Nat.lt_mul_div_succ pos hm
      rw [hk_eq]
      nlinarith
    · have hk_eq : k = q - 2 := by rw [hk_def, min_eq_right (by omega)]
      rw [hk_eq, show q - 2 + 2 = q by omega, Nat.mul_comm]
      exact hpos

private lemma false_of_diff_window_and_seg_syndrome_eq {Nbar m : ℕ}
    (hm : 2 ≤ m) (hm_lt : m < Nbar) (hm_dvd : m ∣ Nbar)
    {xbar ybar : Fin Nbar → ZMod 2}
    {α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))}
    (hx_ev : (sumEvenF m xbar, sumEvenH m xbar) = α₀)
    (hy_ev : (sumEvenF m ybar, sumEvenH m ybar) = α₀)
    (hx_od : (sumOddF m xbar, sumOddH m xbar) = β₀)
    (hy_od : (sumOddF m ybar, sumOddH m ybar) = β₀)
    {u d e v : List (ZMod 2)} {a b : ZMod 2} (hde : d.length = e.length)
    (hx_eq : List.ofFn xbar = u ++ [a] ++ d ++ [b] ++ v)
    (hy_eq : List.ofFn ybar = u ++ [compBit a] ++ e ++ [compBit b] ++ v)
    (h1 : [a] ++ d ≠ e ++ [compBit b]) (h2 : d ++ [b] ≠ [compBit a] ++ e)
    (hmid_le : ([a] ++ d ++ [b]).length ≤ m)
    (h5 : 5 ≤ (List.insertionBall ([a] ++ d ++ [b]) 2 ∩
      List.insertionBall ([compBit a] ++ e ++ [compBit b]) 2).card) :
    False := by
  have hFe : sumEvenF m xbar = sumEvenF m ybar := congrArg Prod.fst (hx_ev.trans hy_ev.symm)
  have hFo : sumOddF m xbar = sumOddF m ybar := congrArg Prod.fst (hx_od.trans hy_od.symm)
  have hHe : sumEvenH m xbar = sumEvenH m ybar := congrArg Prod.snd (hx_ev.trans hy_ev.symm)
  have hHo : sumOddH m xbar = sumOddH m ybar := congrArg Prod.snd (hx_od.trans hy_od.symm)
  rw [sumEvenF_def, sumEvenF_def] at hFe
  rw [sumOddF_def, sumOddF_def] at hFo
  rw [sumEvenH_def, sumEvenH_def] at hHe
  rw [sumOddH_def, sumOddH_def] at hHo
  let midx := [a] ++ d ++ [b]
  let midy := [compBit a] ++ e ++ [compBit b]
  have hx_eq' : List.ofFn xbar = u ++ midx ++ v := by simpa [midx, List.append_assoc] using hx_eq
  have hy_eq' : List.ofFn ybar = u ++ midy ++ v := by simpa [midy, List.append_assoc] using hy_eq
  have hpos_le : u.length + midx.length ≤ Nbar := by
    have hlen := congrArg List.length hx_eq'
    simp only [List.length_ofFn, List.length_append] at hlen
    omega
  obtain ⟨hk_mem, hk_bound, hkm, hend⟩ :=
    exists_covering_seg_index (by omega) hm_lt hm_dvd hmid_le hpos_le
  set k := min (u.length / m) (Nbar / m - 2)
  have hseg_eq : ∀ k' ∈ Finset.range (Nbar / m - 1),
      (Even k' ↔ Even k) → k' ≠ k → segSubword m k' xbar = segSubword m k' ybar := by
    intro k' hk' hpar hne
    have hk'_lt : k' < Nbar / m - 1 := Finset.mem_range.mp hk'
    have hN_ge : m * (Nbar / m) = Nbar := Nat.mul_div_cancel' hm_dvd
    have hk'_bound : (k' + 2) * m ≤ Nbar := by
      have hk'_le : k' + 2 ≤ Nbar / m := by omega
      calc (k' + 2) * m ≤ (Nbar / m) * m := Nat.mul_le_mul_right m hk'_le
        _ = Nbar := by rw [Nat.mul_comm, hN_ge]
    have hdisj : k' + 2 ≤ k ∨ k + 2 ≤ k' := by
      rcases Nat.even_or_odd k with ⟨r, hk2⟩ | ⟨r, hk2⟩
      · obtain ⟨s, hk'2⟩ := hpar.mpr ⟨r, hk2⟩
        omega
      · have hodd : Odd k' := Nat.not_even_iff_odd.mp fun hev ↦ by
          obtain ⟨s, hs⟩ := hpar.mp hev
          omega
        obtain ⟨s, hk'2⟩ := hodd
        omega
    exact segSubword_eq_of_disjoint_range hk'_bound (by simp [midx, midy, hde])
      hx_eq' hy_eq' hkm hend hdisj
  have hFk : fBlock m k xbar = fBlock m k ybar := by
    by_cases hev : Even k
    · exact block_eq_of_sum_eq (Finset.mem_filter.mpr ⟨hk_mem, hev⟩) hFe fun k' hk' hne ↦ by
        rw [Finset.mem_filter] at hk'
        rw [fBlock_def, fBlock_def, hseg_eq k' hk'.1 (iff_of_true hk'.2 hev) hne]
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
      exact block_eq_of_sum_eq (Finset.mem_filter.mpr ⟨hk_mem, hodd⟩) hFo fun k' hk' hne ↦ by
        rw [Finset.mem_filter] at hk'
        have hk'_ev : ¬ Even k' := Nat.not_even_iff_odd.mpr hk'.2
        rw [fBlock_def, fBlock_def, hseg_eq k' hk'.1 (iff_of_false hk'_ev hev) hne]
  have hHk : hBlockRepaired m k xbar = hBlockRepaired m k ybar := by
    by_cases hev : Even k
    · exact block_eq_of_sum_eq (Finset.mem_filter.mpr ⟨hk_mem, hev⟩) hHe fun k' hk' hne ↦ by
        rw [Finset.mem_filter] at hk'
        rw [hBlockRepaired_def, hBlockRepaired_def, hseg_eq k' hk'.1 (iff_of_true hk'.2 hev) hne]
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
      exact block_eq_of_sum_eq (Finset.mem_filter.mpr ⟨hk_mem, hodd⟩) hHo fun k' hk' hne ↦ by
        rw [Finset.mem_filter] at hk'
        have hk'_ev : ¬ Even k' := Nat.not_even_iff_odd.mpr hk'.2
        rw [hBlockRepaired_def, hBlockRepaired_def,
          hseg_eq k' hk'.1 (iff_of_false hk'_ev hev) hne]
  rw [fBlock_eq_iff_simaF_eq] at hFk
  rw [hBlockRepaired_eq_iff_simaH_eq] at hHk
  let x' := segSubword m k xbar
  let y' := segSubword m k ybar
  let f0 := InformationTheory.simaF (2 * m) x'
  let h0 := InformationTheory.simaH (2 * m) x'
  have hx'_mem : x' ∈ InformationTheory.simaRavivBruckCode (2 * m) f0.1 f0.2.1 f0.2.2 h0.1 h0.2 :=
    (InformationTheory.mem_simaRavivBruckCode_iff _ _ _ _ _ _ x').mpr ⟨rfl, rfl⟩
  have hy'_mem : y' ∈ InformationTheory.simaRavivBruckCode (2 * m) f0.1 f0.2.1 f0.2.2 h0.1 h0.2 :=
    (InformationTheory.mem_simaRavivBruckCode_iff _ _ _ _ _ _ y').mpr ⟨hFk.symm, hHk.symm⟩
  have hx'_dec : List.ofFn x' =
      u.drop (k * m) ++ [a] ++ d ++ [b] ++ v.take ((k + 2) * m - (u.length + midx.length)) := by
    simpa [x', midx, List.append_assoc] using ofFn_segSubword_decomp hk_bound hx_eq' hkm hend
  have hy'_dec : List.ofFn y' =
      u.drop (k * m) ++ [compBit a] ++ e ++ [compBit b] ++
        v.take ((k + 2) * m - (u.length + midx.length)) := by
    have hmid_len : midx.length = midy.length := by simp [midx, midy, hde]
    have hsub := ofFn_segSubword_decomp hk_bound hy_eq' hkm (by rw [← hmid_len]; exact hend)
    dsimp only [y']
    rw [hsub, hmid_len]
    simp [midy, List.append_assoc]
  have hne_xy : x' ≠ y' := by
    intro heq
    have h1' : List.ofFn x' = List.ofFn y' := congrArg List.ofFn heq
    rw [hx'_dec, hy'_dec, List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc, List.append_assoc] at h1'
    have h1'' := List.append_cancel_left h1'
    have hhead := congrArg List.head? h1''
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
    exact absurd hhead (ne_compBit a)
  have hcode : Set.IsInsertionReconstructionCode
      (InformationTheory.simaRavivBruckCode (2 * m) f0.1 f0.2.1 f0.2.2 h0.1 h0.2) 2 1 :=
    (lem_2deletioncode (by omega : 3 ≤ 2 * m) f0.1 f0.2.1 f0.2.2 h0.1 h0.2).2
  have hlt1 :=
    (Set.isInsertionReconstructionCode_iff_forall.mp hcode).2 x' hx'_mem y' hy'_mem hne_xy
  rw [hx'_dec, hy'_dec, card_inter_insertionBall_two_wrap_diff_ends _ _ hde h1 h2] at hlt1
  omega

private lemma empty_of_boundedPeriodFree_zero {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    {x : Fin n → ZMod 2} (hx : x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l 0) : False := by
  rw [Set.mem_boundedPeriodFreeSet_iff, List.isBoundedPeriodFree_iff] at hx
  have hhead : [x ⟨0, hn⟩] <:+: List.ofFn x := by
    refine ⟨[], (List.ofFn x).tail, ?_⟩
    rcases hof : List.ofFn x with _ | ⟨c, cs⟩
    · have := congrArg List.length hof
      simp only [List.length_ofFn, List.length_nil] at this
      omega
    · have hc0 : x ⟨0, hn⟩ = c := by
        have h0 := congrArg (·[0]?) hof
        rw [List.getElem?_ofFn, List.getElem?_cons_zero] at h0
        split_ifs at h0 with h0n
        exact Option.some.inj h0
      simp [hc0]
  have hlen := hx [x ⟨0, hn⟩] hhead 1 le_rfl hl (List.hasBoundedPeriod_length (by simp))
  simp at hlen

private lemma inter_insertionBall_one_empty_of_vt {n : ℕ} {a : ZMod (n + 1)}
    {x y : Fin n → ZMod 2} (hx : (vtSum x : ZMod (n + 1)) = a)
    (hy : (vtSum y : ZMod (n + 1)) = a) (hne : x ≠ y) :
    List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1 = ∅ := by
  have hx_vt : x ∈ TauCeti.vtCode n a := by rwa [TauCeti.mem_vtCode_iff, ← vtSum_eq_vtSyndrome]
  have hy_vt : y ∈ TauCeti.vtCode n a := by rwa [TauCeti.mem_vtCode_iff, ← vtSum_eq_vtSyndrome]
  have hlt := (Set.isInsertionReconstructionCode_iff_forall.mp
    (vtCode_isInsertionReconstructionCode n a)).2 x hx_vt y hy_vt hne
  exact Finset.card_eq_zero.mp (by omega)

/-! ### 4. Section 5 code correctness (`N = 5`, `N = 6`, and `m ∤ n` extension) -/

/-- Correctness of `\mathcal{E}(n; a, \bm{a}, \bm{b})` (`\label{thm_construction4}`, `L1016–1048`):
whenever `m = 7 * P + 1 < n` and `m ∣ n`, `n5Code n 3 P m a α₀ β₀` is an
`(n, 5; B^{I(2)})`-insertion reconstruction code. -/
theorem thm_construction4_isCode {n P : ℕ} (hm_lt : 7 * P + 1 < n) (hm_dvd : 7 * P + 1 ∣ n)
    (a : ZMod (n + 1))
    (α₀ β₀ : (ZMod (4 * (7 * P + 1)) × ZMod (4 * (7 * P + 1) ^ 2) ×
        ZMod (8 * (7 * P + 1) ^ 3)) × (ZMod 3 × ZMod (4 * (7 * P + 1)))) :
    Set.IsInsertionReconstructionCode (n5Code n 3 P (7 * P + 1) a α₀ β₀) 2 5 := by
  rw [Set.isInsertionReconstructionCode_iff_forall]
  refine ⟨by decide, fun x hx y hy hne ↦ ?_⟩
  rw [mem_n5Code_iff] at hx hy
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exact absurd hx.2.2.2 (fun hb ↦ empty_of_boundedPeriodFree_zero (by omega) (by decide) hb)
  · by_contra! h5
    have h1 := inter_insertionBall_one_empty_of_vt hx.1 hy.1 hne
    obtain ⟨u, d, e, v, a', b', hde, hne1, hne2, hxeq, hyeq, _, h7p⟩ :=
      exists_diff_window_le_seven_P_add_one hx.2.2.2 hy.2.2.2 hne h1 h5
    have hS5 : 5 ≤ (List.insertionBall ([a'] ++ d ++ [b']) 2 ∩
        List.insertionBall ([compBit a'] ++ e ++ [compBit b']) 2).card := by
      rwa [hxeq, hyeq, card_inter_insertionBall_two_wrap_diff_ends u v hde hne1 hne2] at h5
    exact false_of_diff_window_and_seg_syndrome_eq (by omega) hm_lt hm_dvd
      hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 hde hxeq hyeq hne1 hne2 h7p hS5

/-- `N = 6` remark correctness (`L1050–1052`): whenever `m = 5 * P + 1 < n` and `m ∣ n`,
`n5Code n 2 P m a α₀ β₀` is an `(n, 6; B^{I(2)})`-insertion reconstruction code. -/
theorem rmk_n6_isCode {n P : ℕ} (hm_lt : 5 * P + 1 < n) (hm_dvd : 5 * P + 1 ∣ n)
    (a : ZMod (n + 1))
    (α₀ β₀ : (ZMod (4 * (5 * P + 1)) × ZMod (4 * (5 * P + 1) ^ 2) ×
        ZMod (8 * (5 * P + 1) ^ 3)) × (ZMod 3 × ZMod (4 * (5 * P + 1)))) :
    Set.IsInsertionReconstructionCode (n5Code n 2 P (5 * P + 1) a α₀ β₀) 2 6 := by
  rw [Set.isInsertionReconstructionCode_iff_forall]
  refine ⟨by decide, fun x hx y hy hne ↦ ?_⟩
  rw [mem_n5Code_iff] at hx hy
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exact absurd hx.2.2.2 (fun hb ↦ empty_of_boundedPeriodFree_zero (by omega) (by decide) hb)
  · by_contra! h6
    have h1 := inter_insertionBall_one_empty_of_vt hx.1 hy.1 hne
    obtain ⟨u, d, e, v, a', b', hde, hne1, hne2, hxeq, hyeq, _, h5p⟩ :=
      exists_diff_window_le_five_P_add_one hx.2.2.2 hy.2.2.2 hne h1 h6
    have hS6 : 6 ≤ (List.insertionBall ([a'] ++ d ++ [b']) 2 ∩
        List.insertionBall ([compBit a'] ++ e ++ [compBit b']) 2).card := by
      rwa [hxeq, hyeq, card_inter_insertionBall_two_wrap_diff_ends u v hde hne1 hne2] at h6
    exact false_of_diff_window_and_seg_syndrome_eq (by omega) hm_lt hm_dvd
      hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 hde hxeq hyeq hne1 hne2 h5p (by omega)

private lemma ofFn_padZeroVec {n nbar : ℕ} (hn : n ≤ nbar) (x : Fin n → ZMod 2) :
    List.ofFn (padZeroVec n nbar x) = List.ofFn x ++ List.replicate (nbar - n) 0 := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn]
  by_cases hlt : i < n
  · rw [padZeroVec_apply_lt x hlt, List.getElem_append_left
      (by simp only [List.length_ofFn]; exact hlt), List.getElem_ofFn]
  · rw [padZeroVec_apply_ge x (by simpa using hlt),
      List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- Remark `\ref{rmk_extension}` (`L1053–1055`, `N = 5`): zero-padding each codeword of length `n`
to `nbar > n` with `m = 7 * P + 1 < nbar` and `m ∣ nbar` yields an `(n, 5; B^{I(2)})`-code
`n5CodeExt n nbar 3 P m a α₀ β₀` without requiring `m ∣ n`. -/
theorem rmk_extension_isCode {n nbar P : ℕ} (hn_lt : n < nbar) (hm_lt : 7 * P + 1 < nbar)
    (hm_dvd : 7 * P + 1 ∣ nbar) (a : ZMod (n + 1))
    (α₀ β₀ : (ZMod (4 * (7 * P + 1)) × ZMod (4 * (7 * P + 1) ^ 2) ×
        ZMod (8 * (7 * P + 1) ^ 3)) × (ZMod 3 × ZMod (4 * (7 * P + 1)))) :
    Set.IsInsertionReconstructionCode (n5CodeExt n nbar 3 P (7 * P + 1) a α₀ β₀) 2 5 := by
  rw [Set.isInsertionReconstructionCode_iff_forall]
  refine ⟨by decide, fun x hx y hy hne ↦ ?_⟩
  rw [mem_n5CodeExt_iff] at hx hy
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have hn1 : 1 ≤ n := by
      by_contra! h0
      have h0' : n = 0 := by omega
      subst h0'
      exact hne (Subsingleton.elim x y)
    exact absurd hx.2.2.2 (fun hb ↦ empty_of_boundedPeriodFree_zero hn1 (by decide) hb)
  · by_contra! h5
    have h1 := inter_insertionBall_one_empty_of_vt hx.1 hy.1 hne
    obtain ⟨u, d, e, v, a', b', hde, hne1, hne2, hxeq, hyeq, _, h7p⟩ :=
      exists_diff_window_le_seven_P_add_one hx.2.2.2 hy.2.2.2 hne h1 h5
    have hS5 : 5 ≤ (List.insertionBall ([a'] ++ d ++ [b']) 2 ∩
        List.insertionBall ([compBit a'] ++ e ++ [compBit b']) 2).card := by
      rwa [hxeq, hyeq, card_inter_insertionBall_two_wrap_diff_ends u v hde hne1 hne2] at h5
    have hxbar : List.ofFn (padZeroVec n nbar x) =
        u ++ [a'] ++ d ++ [b'] ++ (v ++ List.replicate (nbar - n) 0) := by
      rw [ofFn_padZeroVec hn_lt.le, hxeq]
      simp [List.append_assoc]
    have hybar : List.ofFn (padZeroVec n nbar y) =
        u ++ [compBit a'] ++ e ++ [compBit b'] ++ (v ++ List.replicate (nbar - n) 0) := by
      rw [ofFn_padZeroVec hn_lt.le, hyeq]
      simp [List.append_assoc]
    exact false_of_diff_window_and_seg_syndrome_eq (by omega) hm_lt hm_dvd
      hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 hde hxbar hybar hne1 hne2 h7p hS5

/-- Remark `\ref{rmk_extension}` (`L1053–1055`, `N = 6`): zero-padding each codeword of length `n`
to `nbar > n` with `m = 5 * P + 1 < nbar` and `m ∣ nbar` yields an `(n, 6; B^{I(2)})`-code
`n5CodeExt n nbar 2 P m a α₀ β₀` without requiring `m ∣ n`. -/
theorem rmk_extension_n6_isCode {n nbar P : ℕ} (hn_lt : n < nbar) (hm_lt : 5 * P + 1 < nbar)
    (hm_dvd : 5 * P + 1 ∣ nbar) (a : ZMod (n + 1))
    (α₀ β₀ : (ZMod (4 * (5 * P + 1)) × ZMod (4 * (5 * P + 1) ^ 2) ×
        ZMod (8 * (5 * P + 1) ^ 3)) × (ZMod 3 × ZMod (4 * (5 * P + 1)))) :
    Set.IsInsertionReconstructionCode (n5CodeExt n nbar 2 P (5 * P + 1) a α₀ β₀) 2 6 := by
  rw [Set.isInsertionReconstructionCode_iff_forall]
  refine ⟨by decide, fun x hx y hy hne ↦ ?_⟩
  rw [mem_n5CodeExt_iff] at hx hy
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have hn1 : 1 ≤ n := by
      by_contra! h0
      have h0' : n = 0 := by omega
      subst h0'
      exact hne (Subsingleton.elim x y)
    exact absurd hx.2.2.2 (fun hb ↦ empty_of_boundedPeriodFree_zero hn1 (by decide) hb)
  · by_contra! h6
    have h1 := inter_insertionBall_one_empty_of_vt hx.1 hy.1 hne
    obtain ⟨u, d, e, v, a', b', hde, hne1, hne2, hxeq, hyeq, _, h5p⟩ :=
      exists_diff_window_le_five_P_add_one hx.2.2.2 hy.2.2.2 hne h1 h6
    have hS6 : 6 ≤ (List.insertionBall ([a'] ++ d ++ [b']) 2 ∩
        List.insertionBall ([compBit a'] ++ e ++ [compBit b']) 2).card := by
      rwa [hxeq, hyeq, card_inter_insertionBall_two_wrap_diff_ends u v hde hne1 hne2] at h6
    have hxbar : List.ofFn (padZeroVec n nbar x) =
        u ++ [a'] ++ d ++ [b'] ++ (v ++ List.replicate (nbar - n) 0) := by
      rw [ofFn_padZeroVec hn_lt.le, hxeq]
      simp [List.append_assoc]
    have hybar : List.ofFn (padZeroVec n nbar y) =
        u ++ [compBit a'] ++ e ++ [compBit b'] ++ (v ++ List.replicate (nbar - n) 0) := by
      rw [ofFn_padZeroVec hn_lt.le, hyeq]
      simp [List.append_assoc]
    exact false_of_diff_window_and_seg_syndrome_eq (by omega) hm_lt hm_dvd
      hx.2.1 hy.2.1 hx.2.2.1 hy.2.2.1 hde hxbar hybar hne1 hne2 h5p (by omega)

/-! ### 5. Pigeonhole redundancy bounds for `n5Code` and `n5CodeExt` -/

private lemma exists_seg_fiber_card_ge {n l P m : ℕ} (hn : 1 ≤ n) (_hl : 1 ≤ l) (hm : 1 ≤ m)
    (ht : Nat.clog 2 n + l + 1 ≤ P)
    (segF : (Fin n → ZMod 2) →
      (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m)))
    (segG : (Fin n → ZMod 2) →
      (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))) :
    ∃ (a : ZMod (n + 1))
      (α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m)))
      (C : Finset (Fin n → ZMod 2)),
      (C : Set (Fin n → ZMod 2)) =
        {x | (vtSum x : ZMod (n + 1)) = a ∧ segF x = α₀ ∧ segG x = β₀ ∧
          x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P} ∧
      (2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ 18 * 3 ^ 2 * ((n : ℝ) + 1) * (m : ℝ) ^ 14) ≤
        (C.card : ℝ) := by
  classical
  have : NeZero (n + 1) := ⟨by omega⟩
  have : NeZero (4 * m) := ⟨by omega⟩
  have : NeZero (4 * m ^ 2) := ⟨by positivity⟩
  have : NeZero (8 * m ^ 3) := ⟨by positivity⟩
  let R : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x ↦ x ∈ Set.boundedPeriodFreeSet (ZMod 2) n l P
  have hR_coe : (R : Set (Fin n → ZMod 2)) = Set.boundedPeriodFreeSet (ZMod 2) n l P := by
    ext x; simp [R]
  have hR_card : 2 ^ (n - 1) ≤ R.card := by
    rw [← Set.ncard_coe_finset, hR_coe]
    exact Set.ncard_boundedPeriodFreeSet_ge (by simp : Fintype.card (ZMod 2) = 2) ht
  let T := ZMod (n + 1) ×
    ((ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m))) ×
    ((ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m)))
  let g : (Fin n → ZMod 2) → T := fun x ↦ ((vtSum x : ZMod (n + 1)), segF x, segG x)
  let fib (p : T) : Finset (Fin n → ZMod 2) := R.filter fun x ↦ g x = p
  have hsum : (∑ p : T, (fib p).card) = R.card := by
    simpa [fib] using Finset.sum_card_fiberwise_eq_card_filter
      (s := R) (t := (Finset.univ : Finset T)) (g := g)
  let denom : ℝ := (2 : ℝ) ^ 18 * 3 ^ 2 * ((n : ℝ) + 1) * (m : ℝ) ^ 14
  have hdenom_pos : (0 : ℝ) < denom := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have hex : ∃ p : T, (2 : ℝ) ^ (n - 1) / denom ≤ ((fib p).card : ℝ) := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ hlt p
    have hsum_lhs : (∑ p : T, ((fib p).card : ℝ)) = (R.card : ℝ) := by exact_mod_cast hsum
    have hcardT : (Fintype.card T : ℝ) = denom := by
      simp only [T, Fintype.card_prod, ZMod.card, denom]
      push_cast; ring
    have hsum_rhs : (∑ _p : T, (2 : ℝ) ^ (n - 1) / denom) = (2 : ℝ) ^ (n - 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardT,
        mul_div_cancel₀ _ hdenom_pos.ne']
    rw [hsum_lhs, hsum_rhs] at hsum_lt
    have hR_real : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_card
    push_cast at hR_real
    linarith
  rcases hex with ⟨⟨a, α₀, β₀⟩, hcard⟩
  refine ⟨a, α₀, β₀, fib (a, α₀, β₀), ?_, hcard⟩
  ext x
  simp only [fib, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, R, g]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  tauto

private lemma optimalInsertionRedundancy_le_seg_bound {n N m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {C : Finset (Fin n → ZMod 2)}
    (hC : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 N)
    (hcard : (2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ 18 * 3 ^ 2 * ((n : ℝ) + 1) * (m : ℝ) ^ 14) ≤
      (C.card : ℝ)) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
      19 + 2 * Real.logb 2 3 + Real.logb 2 ((n : ℝ) + 1) + 14 * Real.logb 2 (m : ℝ) := by
  have hred := Set.optimalInsertionRedundancy_le_of_code hC
  rw [ZMod.card, Nat.cast_ofNat] at hred
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let D : ℝ := (2 : ℝ) ^ 19 * 3 ^ 2 * ((n : ℝ) + 1) * (m : ℝ) ^ 14
  have hD_pos : (0 : ℝ) < D := by positivity
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hrew : (2 : ℝ) ^ n / D =
      (2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ 18 * 3 ^ 2 * ((n : ℝ) + 1) * (m : ℝ) ^ 14) := by
    rw [h2n]; dsimp [D]; field_simp
  rw [← hrew] at hcard
  have hq_pos : (0 : ℝ) < (2 : ℝ) ^ n / D := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hq_pos hcard
  have hlogD : Real.logb 2 D =
      19 + 2 * Real.logb 2 3 + Real.logb 2 ((n : ℝ) + 1) + 14 * Real.logb 2 (m : ℝ) := by
    dsimp [D]
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  rw [Real.logb_div (by positivity) hD_pos.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, hlogD] at hlog
  linarith

/-- Pigeonhole redundancy bound (`L1024–1026`, `L1047`) for `thm_construction4`: when
`P = Nat.clog 2 n + 4`, `m = 7 * P + 1 < n`, and `m ∣ n`, there exist syndromes `(a, α₀, β₀)`
realizing `n5Code n 3 P m a α₀ β₀` as an `(n, 5; B^{I(2)})`-code with redundancy at most
`19 + 2 * log₂ 3 + log₂(n + 1) + 14 * log₂(7 * P + 1)`. -/
theorem thm_construction4_redundancy {n : ℕ} (hn : 1 ≤ n)
    (hm_lt : 7 * (Nat.clog 2 n + 4) + 1 < n) (hm_dvd : 7 * (Nat.clog 2 n + 4) + 1 ∣ n) :
    let P := Nat.clog 2 n + 4
    let m := 7 * P + 1
    ∃ (a : ZMod (n + 1))
      (α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m)))
      (C : Finset (Fin n → ZMod 2)),
      (C : Set (Fin n → ZMod 2)) = n5Code n 3 P m a α₀ β₀ ∧
      Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 5 ∧
      (2 : ℝ) ^ (n - 1) / ((2 : ℝ) ^ 18 * 3 ^ 2 * ((n : ℝ) + 1) * (m : ℝ) ^ 14) ≤
        (C.card : ℝ) ∧
      Set.optimalInsertionRedundancy (ZMod 2) n 2 5 ≤
        19 + 2 * Real.logb 2 3 + Real.logb 2 ((n : ℝ) + 1) +
          14 * Real.logb 2 (7 * (P : ℝ) + 1) := by
  intro P m
  obtain ⟨a, α₀, β₀, C, hC_set, hcard⟩ := exists_seg_fiber_card_ge hn (by decide : 1 ≤ 3)
    (by omega : 1 ≤ m) (le_rfl : Nat.clog 2 n + 3 + 1 ≤ P)
    (fun x ↦ (sumEvenF m x, sumEvenH m x)) (fun x ↦ (sumOddF m x, sumOddH m x))
  have hC_eq : (C : Set (Fin n → ZMod 2)) = n5Code n 3 P m a α₀ β₀ := by
    rw [hC_set]; ext x; rw [mem_n5Code_iff]; rfl
  have hC_code : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 5 :=
    hC_eq ▸ thm_construction4_isCode hm_lt hm_dvd a α₀ β₀
  have hred := optimalInsertionRedundancy_le_seg_bound hn (by omega : 1 ≤ m) hC_code hcard
  refine ⟨a, α₀, β₀, C, hC_eq, hC_code, hcard, ?_⟩
  simpa [m, Nat.cast_add, Nat.cast_mul] using hred

/-- Combined Theorem `\ref{thm_construction4}` (`L1016–1048`): code correctness for all `n, P` with
`7 * P + 1 < n` and `7 * P + 1 ∣ n`, together with pigeonhole existence and redundancy bound for
`P = Nat.clog 2 n + 4`. -/
theorem thm_construction4 :
    (∀ {n P : ℕ}, 7 * P + 1 < n → 7 * P + 1 ∣ n →
      ∀ (a : ZMod (n + 1))
        (α₀ β₀ : (ZMod (4 * (7 * P + 1)) × ZMod (4 * (7 * P + 1) ^ 2) ×
            ZMod (8 * (7 * P + 1) ^ 3)) × (ZMod 3 × ZMod (4 * (7 * P + 1)))),
        Set.IsInsertionReconstructionCode (n5Code n 3 P (7 * P + 1) a α₀ β₀) 2 5) ∧
    (∀ {n : ℕ}, 1 ≤ n → 7 * (Nat.clog 2 n + 4) + 1 < n → 7 * (Nat.clog 2 n + 4) + 1 ∣ n →
      let P := Nat.clog 2 n + 4
      let m := 7 * P + 1
      ∃ (a : ZMod (n + 1))
        (α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m)))
        (C : Finset (Fin n → ZMod 2)),
        (C : Set (Fin n → ZMod 2)) = n5Code n 3 P m a α₀ β₀ ∧
        Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 5 ∧
        Set.optimalInsertionRedundancy (ZMod 2) n 2 5 ≤
          19 + 2 * Real.logb 2 3 + Real.logb 2 ((n : ℝ) + 1) +
            14 * Real.logb 2 (7 * (P : ℝ) + 1)) :=
  ⟨fun hm_lt hm_dvd a α₀ β₀ ↦ thm_construction4_isCode hm_lt hm_dvd a α₀ β₀,
    fun hn hm_lt hm_dvd ↦ by
      obtain ⟨a, α₀, β₀, C, hC_eq, hC_code, _, hred⟩ :=
        thm_construction4_redundancy hn hm_lt hm_dvd
      exact ⟨a, α₀, β₀, C, hC_eq, hC_code, hred⟩⟩

/-- Pigeonhole redundancy bound (`L1050–1052`) for `N = 6`: when `P = Nat.clog 2 n + 3`,
`m = 5 * P + 1 < n`, and `m ∣ n`, there exists an `(n, 6; B^{I(2)})`-code `n5Code n 2 P m` with
redundancy at most `19 + 2 * log₂ 3 + log₂(n + 1) + 14 * log₂(5 * P + 1)`. -/
theorem rmk_n6_redundancy {n : ℕ} (hn : 1 ≤ n)
    (hm_lt : 5 * (Nat.clog 2 n + 3) + 1 < n) (hm_dvd : 5 * (Nat.clog 2 n + 3) + 1 ∣ n) :
    let P := Nat.clog 2 n + 3
    let m := 5 * P + 1
    ∃ (a : ZMod (n + 1))
      (α₀ β₀ : (ZMod (4 * m) × ZMod (4 * m ^ 2) × ZMod (8 * m ^ 3)) × (ZMod 3 × ZMod (4 * m)))
      (C : Finset (Fin n → ZMod 2)),
      (C : Set (Fin n → ZMod 2)) = n5Code n 2 P m a α₀ β₀ ∧
      Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 6 ∧
      Set.optimalInsertionRedundancy (ZMod 2) n 2 6 ≤
        19 + 2 * Real.logb 2 3 + Real.logb 2 ((n : ℝ) + 1) +
          14 * Real.logb 2 (5 * (P : ℝ) + 1) := by
  intro P m
  obtain ⟨a, α₀, β₀, C, hC_set, hcard⟩ := exists_seg_fiber_card_ge hn (by decide : 1 ≤ 2)
    (by omega : 1 ≤ m) (le_rfl : Nat.clog 2 n + 2 + 1 ≤ P)
    (fun x ↦ (sumEvenF m x, sumEvenH m x)) (fun x ↦ (sumOddF m x, sumOddH m x))
  have hC_eq : (C : Set (Fin n → ZMod 2)) = n5Code n 2 P m a α₀ β₀ := by
    rw [hC_set]; ext x; rw [mem_n5Code_iff]; rfl
  have hC_code : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 6 :=
    hC_eq ▸ rmk_n6_isCode hm_lt hm_dvd a α₀ β₀
  have hred := optimalInsertionRedundancy_le_seg_bound hn (by omega : 1 ≤ m) hC_code hcard
  refine ⟨a, α₀, β₀, C, hC_eq, hC_code, ?_⟩
  simpa [m, Nat.cast_add, Nat.cast_mul] using hred

/-- Smallest integer `nbar > n` divisible by `m > 0`, realizing `\label{rmk_extension}`
(`L1053–1055`): `nbar = (n / m + 1) * m` satisfies `n < nbar`, `m ∣ nbar`, minimality, and
`m < nbar` whenever `m ≤ n`. -/
theorem rmk_extension_smallest_nbar {n m : ℕ} (hm : 0 < m) :
    let nbar := (n / m + 1) * m
    n < nbar ∧ m ∣ nbar ∧ (∀ k : ℕ, n < k → m ∣ k → nbar ≤ k) ∧ (m ≤ n → m < nbar) := by
  intro nbar
  have hlt : n < nbar := by
    simpa [nbar, Nat.mul_comm] using Nat.lt_mul_div_succ n hm
  refine ⟨hlt, ⟨n / m + 1, by ring⟩, fun k hk ⟨q, hq⟩ ↦ ?_, fun hmn ↦ hmn.trans_lt hlt⟩
  subst hq
  have hq_gt : n / m < q := by
    by_contra! hle
    have hmq := (Nat.mul_le_mul_left m hle).trans (Nat.mul_div_le n m)
    omega
  simpa [nbar, Nat.mul_comm] using Nat.mul_le_mul_right m hq_gt

private lemma optimalInsertionRedundancy_le_nat_length (n N : ℕ) (hN : 1 ≤ N) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤ (n : ℝ) := by
  have h0 : Set.IsInsertionReconstructionCode ({fun _ : Fin n ↦ (0 : ZMod 2)} :
      Set (Fin n → ZMod 2)) 2 N := by
    rw [Set.isInsertionReconstructionCode_iff_forall]
    refine ⟨hN, fun x hx y hy hne ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hne
  let C : Finset (Fin n → ZMod 2) := {fun _ ↦ 0}
  have hC : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 N := by
    simpa [C] using h0
  have hred := Set.optimalInsertionRedundancy_le_of_code hC
  simpa [C] using hred

/-- Unconditional redundancy upper bound (`\label{rmk_extension}`, `L1053–1055`, `N = 5`) for all
`n ≥ 1`: removing the `m ∣ n` divisibility requirement via `n5CodeExt`,
`ρ(n, 5; B^{I(2)}) ≤ 19 + 2 log₂ 3 + log₂(n + 1) + 14 log₂(7 * (⌈log₂ n⌉ + 4) + 1)`. -/
theorem rmk_extension_redundancy {n : ℕ} (hn : 1 ≤ n) :
    let P := Nat.clog 2 n + 4
    Set.optimalInsertionRedundancy (ZMod 2) n 2 5 ≤
      19 + 2 * Real.logb 2 3 + Real.logb 2 ((n : ℝ) + 1) + 14 * Real.logb 2 (7 * (P : ℝ) + 1) := by
  intro P
  let m := 7 * P + 1
  by_cases hmn : m ≤ n
  · obtain ⟨hn_lt, hm_dvd, _, hm_lt⟩ := rmk_extension_smallest_nbar (n := n) (m := m) (by omega)
    let nbar := (n / m + 1) * m
    obtain ⟨a, α₀, β₀, C, hC_set, hcard⟩ := exists_seg_fiber_card_ge hn (by decide : 1 ≤ 3)
      (by omega : 1 ≤ m) (le_rfl : Nat.clog 2 n + 3 + 1 ≤ P)
      (fun x ↦ (sumEvenF m (padZeroVec n nbar x), sumEvenH m (padZeroVec n nbar x)))
      (fun x ↦ (sumOddF m (padZeroVec n nbar x), sumOddH m (padZeroVec n nbar x)))
    have hC_eq : (C : Set (Fin n → ZMod 2)) = n5CodeExt n nbar 3 P m a α₀ β₀ := by
      rw [hC_set]; ext x; rw [mem_n5CodeExt_iff]; rfl
    have hC_code : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 5 :=
      hC_eq ▸ rmk_extension_isCode hn_lt (hm_lt hmn) hm_dvd a α₀ β₀
    have hred := optimalInsertionRedundancy_le_seg_bound hn (by omega : 1 ≤ m) hC_code hcard
    simpa [m, Nat.cast_add, Nat.cast_mul] using hred
  · have hn_lt : n < 7 * P + 1 := by dsimp [m] at hmn; omega
    have hclog_le : Nat.clog 2 n ≤ 7 := by
      by_contra! h8
      have hnat : ∀ s : ℕ, 7 * ((s + 7) + 5) + 1 < 2 ^ (s + 7) := by
        intro s
        induction s with
        | zero => decide
        | succ s ih =>
          rw [show s + 1 + 7 = (s + 7) + 1 by omega, pow_succ']
          omega
      have hlin : 7 * (Nat.clog 2 n + 4) + 1 < 2 ^ (Nat.clog 2 n - 1) := by
        obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 n - 1 = t + 7 := ⟨Nat.clog 2 n - 8, by omega⟩
        rw [ht, show Nat.clog 2 n + 4 = (t + 7) + 5 by omega]
        exact hnat t
      have hn1 : 1 < n := by
        have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : 1 < Nat.clog 2 n)
        omega
      set k := 2 ^ (Nat.clog 2 n - 1)
      have h2pow : k < n :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : Nat.clog 2 n - 1 < Nat.clog 2 n)
      omega
    have hn_le_78 : n ≤ 78 := by
      have : 7 * (Nat.clog 2 n + 4) + 1 ≤ 7 * (7 + 4) + 1 := by omega
      omega
    have hlog3 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
    have hlogn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : (1 : ℕ) ≤ n + 1))
    have hred_n : Set.optimalInsertionRedundancy (ZMod 2) n 2 5 ≤ (n : ℝ) :=
      optimalInsertionRedundancy_le_nat_length n 5 (by decide)
    by_cases hn64 : n ≤ 64
    · have hm_ge16 : (16 : ℝ) ≤ 7 * (P : ℝ) + 1 := by
        have : 4 ≤ P := by omega
        exact_mod_cast (by omega : 16 ≤ 7 * P + 1)
      have hlog16 : (4 : ℝ) ≤ Real.logb 2 (7 * (P : ℝ) + 1) := by
        rw [show (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num]
        refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        linarith [show ((2 : ℝ) ^ (4 : ℕ)) = 16 by norm_num]
      have hn_real : (n : ℝ) ≤ 64 := by exact_mod_cast hn64
      linarith
    · have hclog7 : 7 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
      have hm_ge64 : (64 : ℝ) ≤ 7 * (P : ℝ) + 1 := by
        have : 11 ≤ P := by omega
        exact_mod_cast (by omega : 64 ≤ 7 * P + 1)
      have hlog64 : (6 : ℝ) ≤ Real.logb 2 (7 * (P : ℝ) + 1) := by
        rw [show (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num]
        refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        linarith [show ((2 : ℝ) ^ (6 : ℕ)) = 64 by norm_num]
      have hn_real : (n : ℝ) ≤ 78 := by exact_mod_cast hn_le_78
      linarith

/-- Unconditional redundancy upper bound (`\label{rmk_extension}`, `L1050–1055`, `N = 6`) for all
`n ≥ 1`. -/
theorem rmk_extension_n6_redundancy {n : ℕ} (hn : 1 ≤ n) :
    let P := Nat.clog 2 n + 3
    Set.optimalInsertionRedundancy (ZMod 2) n 2 6 ≤
      19 + 2 * Real.logb 2 3 + Real.logb 2 ((n : ℝ) + 1) + 14 * Real.logb 2 (5 * (P : ℝ) + 1) := by
  intro P
  let m := 5 * P + 1
  by_cases hmn : m ≤ n
  · obtain ⟨hn_lt, hm_dvd, _, hm_lt⟩ := rmk_extension_smallest_nbar (n := n) (m := m) (by omega)
    let nbar := (n / m + 1) * m
    obtain ⟨a, α₀, β₀, C, hC_set, hcard⟩ := exists_seg_fiber_card_ge hn (by decide : 1 ≤ 2)
      (by omega : 1 ≤ m) (le_rfl : Nat.clog 2 n + 2 + 1 ≤ P)
      (fun x ↦ (sumEvenF m (padZeroVec n nbar x), sumEvenH m (padZeroVec n nbar x)))
      (fun x ↦ (sumOddF m (padZeroVec n nbar x), sumOddH m (padZeroVec n nbar x)))
    have hC_eq : (C : Set (Fin n → ZMod 2)) = n5CodeExt n nbar 2 P m a α₀ β₀ := by
      rw [hC_set]; ext x; rw [mem_n5CodeExt_iff]; rfl
    have hC_code : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 6 :=
      hC_eq ▸ rmk_extension_n6_isCode hn_lt (hm_lt hmn) hm_dvd a α₀ β₀
    have hred := optimalInsertionRedundancy_le_seg_bound hn (by omega : 1 ≤ m) hC_code hcard
    simpa [m, Nat.cast_add, Nat.cast_mul] using hred
  · have hn_lt : n < 5 * P + 1 := by dsimp [m] at hmn; omega
    have hclog_le : Nat.clog 2 n ≤ 6 := by
      by_contra! h7
      have hnat : ∀ s : ℕ, 5 * ((s + 6) + 4) + 1 < 2 ^ (s + 6) := by
        intro s
        induction s with
        | zero => decide
        | succ s ih =>
          rw [show s + 1 + 6 = (s + 6) + 1 by omega, pow_succ']
          omega
      have hlin : 5 * (Nat.clog 2 n + 3) + 1 < 2 ^ (Nat.clog 2 n - 1) := by
        obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 n - 1 = t + 6 := ⟨Nat.clog 2 n - 7, by omega⟩
        rw [ht, show Nat.clog 2 n + 3 = (t + 6) + 4 by omega]
        exact hnat t
      have hn1 : 1 < n := by
        have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : 1 < Nat.clog 2 n)
        omega
      set k := 2 ^ (Nat.clog 2 n - 1)
      have h2pow : k < n :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega : Nat.clog 2 n - 1 < Nat.clog 2 n)
      omega
    have hn_le_46 : n ≤ 46 := by
      have : 5 * (Nat.clog 2 n + 3) + 1 ≤ 5 * (6 + 3) + 1 := by omega
      omega
    have hm_ge16 : (16 : ℝ) ≤ 5 * (P : ℝ) + 1 := by
      have : 3 ≤ P := by omega
      exact_mod_cast (by omega : 16 ≤ 5 * P + 1)
    have hlog16 : (4 : ℝ) ≤ Real.logb 2 (5 * (P : ℝ) + 1) := by
      rw [show (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      linarith [show ((2 : ℝ) ^ (4 : ℕ)) = 16 by norm_num]
    have hlog3 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
    have hlogn : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : (1 : ℕ) ≤ n + 1))
    have hred_n : Set.optimalInsertionRedundancy (ZMod 2) n 2 6 ≤ (n : ℝ) :=
      optimalInsertionRedundancy_le_nat_length n 6 (by decide)
    have hn_real : (n : ℝ) ≤ 46 := by exact_mod_cast hn_le_46
    linarith

/-- Joint non-vacuity witness showing `patternSixWord 44` inhabits `n5Code 44 3 3 22` (with
`7 * 3 + 1 < 44`, `7 * 3 + 1 ∣ 44`) and `patternSixWord 45` inhabits `n5CodeExt 45 66 3 3 22`
(with `45 < 66`, `22 < 66`, `22 ∣ 66`). -/
theorem n5Code_nonempty_witness :
    let x44 := patternSixWord 44
    let a44 : ZMod 45 := (vtSum x44 : ZMod 45)
    let α44 := (sumEvenF 22 x44, sumEvenH 22 x44)
    let β44 := (sumOddF 22 x44, sumOddH 22 x44)
    let x45 := patternSixWord 45
    let a45 : ZMod 46 := (vtSum x45 : ZMod 46)
    let α45 := (sumEvenF 22 (padZeroVec 45 66 x45), sumEvenH 22 (padZeroVec 45 66 x45))
    let β45 := (sumOddF 22 (padZeroVec 45 66 x45), sumOddH 22 (padZeroVec 45 66 x45))
    x44 ∈ n5Code 44 3 3 22 a44 α44 β44 ∧
      Set.IsInsertionReconstructionCode (n5Code 44 3 3 22 a44 α44 β44) 2 5 ∧
      x45 ∈ n5CodeExt 45 66 3 3 22 a45 α45 β45 ∧
      Set.IsInsertionReconstructionCode (n5CodeExt 45 66 3 3 22 a45 α45 β45) 2 5 :=
  ⟨mem_n5Code_iff.mpr ⟨rfl, rfl, rfl, patternSixWord_mem_boundedPeriodFree 44⟩,
    thm_construction4_isCode (P := 3) (by decide) (by decide) _ _ _,
    mem_n5CodeExt_iff.mpr ⟨rfl, rfl, rfl, patternSixWord_mem_boundedPeriodFree 45⟩,
    rmk_extension_isCode (P := 3) (by decide) (by decide) (by decide) _ _ _⟩

end Papers.arxiv_2302_09798
