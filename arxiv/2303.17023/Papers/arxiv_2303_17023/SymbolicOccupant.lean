module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with Standard Young Tableaux", arXiv:2303.17023,
   https://arxiv.org/abs/2303.17023v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Combinatorics.Young.SkewReflection
public import Papers.arxiv_2303_17023.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic Cell Occupancy Distributions and Gessel–Zeilberger Formulas

Formalizes the corner-subdiagram decomposition, Gessel–Zeilberger rational-function occupancy
formulas, the $(2, 2, 1)$ occupancy and minimal sorting probability examples, and the four symbolic
rational-function and probability generating function results (`OcCs` and `OcGFs1`) from
Ekhad–Zeilberger, *Experimenting with Standard Young Tableaux* (`arXiv:2303.17023v1`).

## Main declarations

* `Papers.arxiv_2303_17023.cornerSubdiagrams`,
  `Papers.arxiv_2303_17023.isCorner_iff_rowLen`,
  `Papers.arxiv_2303_17023.occupantCount_eq_sum_cornerSubdiagrams`: subdiagram corner
  decomposition $S(c, r)$ for 1-based cell occupancy counts.
* `Papers.arxiv_2303_17023.occupantCount_eq_sum_gesselZeilberger`,
  `Papers.arxiv_2303_17023.occupantProb_eq_sum_gesselZeilberger`,
  `Papers.arxiv_2303_17023.occupantProb_eq_sum_det_ratio`: Gessel–Zeilberger reflection and
  falling-factorial determinant ratio formulas for $\Pr(T_c = r)$.
* `Papers.arxiv_2303_17023.occupantProb_twoTwoOne_cell21_two`,
  `Papers.arxiv_2303_17023.occupantProb_twoTwoOne_cell21_three`,
  `Papers.arxiv_2303_17023.occupantProb_twoTwoOne_cell21_eq_zero_of_not_mem`,
  `Papers.arxiv_2303_17023.sortingLtProb_twoTwoOne_cell12_cell21`,
  `Papers.arxiv_2303_17023.sortingProb_twoTwoOne_cell12_cell21`,
  `Papers.arxiv_2303_17023.minAbsSortingProb_twoTwoOne`: preface occupancy distribution and
  minimal sorting probability $\frac{1}{5}$ on $(2, 2, 1)$.
* `Papers.arxiv_2303_17023.occupantProb_rectThree_cell13_seven`,
  `Papers.arxiv_2303_17023.occupantProb_rectThree_cell33_thirteen`,
  `Papers.arxiv_2303_17023.occupantProb_rectThree_four_cell33_thirteen`,
  `Papers.arxiv_2303_17023.occupantProb_threeRow_cell12_three`: symbolic rational-function
  occupancy probabilities `OcCs([n,n,n], 7, [1,3])`, `OcCs([n,n,n], 13, [3,3])` (with $n = 4$
  boundary witness), and `OcCs([n₁,n₂,n₃], 3, [1,2])`.
* `Papers.arxiv_2303_17023.occupantPGF`,
  `Papers.arxiv_2303_17023.occupantPGF_rectThree_cell12`: occupancy probability generating
  function and closed form `OcGFs1([n,n,n], 2, x)` at cell $[1, 2]$ on $(n, n, n)$.

## Source correspondence

* Source: `main.tex` (`arXiv:2303.17023v1`), lines 156, 188–190,
  260–356.
* Shape $(2, 2, 1)$ occupancy and minimal sorting probability: lines 156, 188–190.
* Symbolic rational-function occupancy examples `OcCs` and `OcGFs1`: lines 260–307.
* Subdiagram corner decomposition $S([i, j], r)$ and Gessel–Zeilberger reflection: lines 314–356.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17023

open scoped BigOperators Nat
open TauCeti

/-! ### 1. Corner Decomposition and Gessel–Zeilberger Formulas for Cell Occupancy -/

/-- Row-length characterization of corners: `(i, j)` is a corner of `ν` iff `ν.rowLen i = j + 1`
and `ν.rowLen (i + 1) ≤ j`. -/
theorem isCorner_iff_rowLen (ν : YoungDiagram) (i j : ℕ) :
    ν.IsCorner (i, j) ↔ ν.rowLen i = j + 1 ∧ ν.rowLen (i + 1) ≤ j := by
  rw [YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  dsimp only; omega

/-- The finite set $S(c, r)$ of subdiagrams $\nu \le \mu$ of size $r$ containing $c$ as a
corner (`main.tex` line 319). -/
noncomputable def cornerSubdiagrams (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) :
    Finset YoungDiagram :=
  μ.subdiagrams.filter fun ν ↦ ν.card = r ∧ ν.IsCorner c

/-- Definitional equation for `cornerSubdiagrams`. -/
theorem cornerSubdiagrams_def (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) :
    cornerSubdiagrams μ c r = μ.subdiagrams.filter fun ν ↦ ν.card = r ∧ ν.IsCorner c := (rfl)

/-- Membership in `cornerSubdiagrams`. -/
@[simp, grind =]
theorem mem_cornerSubdiagrams {μ ν : YoungDiagram} {c : ℕ × ℕ} {r : ℕ} :
    ν ∈ cornerSubdiagrams μ c r ↔ ν ≤ μ ∧ ν.card = r ∧ ν.IsCorner c := by
  rw [cornerSubdiagrams_def, Finset.mem_filter, YoungDiagram.mem_subdiagrams]

/-- 1-based `occupantCount` vanishes at `r = 0`. -/
@[simp]
theorem occupantCount_zero (μ : YoungDiagram) (c : ℕ × ℕ) : occupantCount μ c 0 = 0 := by
  by_cases hc : c ∈ μ
  · rw [occupantCount_of_mem hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _; rw [occupant_def]; omega
  · exact occupantCount_of_notMem hc 0

/-- Bridges 1-based `occupantCount μ c (m + 1)` to 0-based `YoungDiagram.occupantCount μ c m`. -/
theorem occupantCount_succ (μ : YoungDiagram) (c : ℕ × ℕ) (m : ℕ) :
    occupantCount μ c (m + 1) = μ.occupantCount c m := by
  classical
  by_cases hc : c ∈ μ
  · rw [occupantCount_of_mem hc, YoungDiagram.occupantCount_of_mem hc, Fintype.card_subtype]
    congr 1
  · rw [occupantCount_of_notMem hc, YoungDiagram.occupantCount_of_notMem hc]

/-- **Corner-subdiagram decomposition for 1-based cell occupancy** (`main.tex` lines 316–326):
`occupantCount μ c r = ∑_{ν ∈ S(c, r)} f^{ν \setminus \{c\}} f^{μ / ν}`. -/
theorem occupantCount_eq_sum_cornerSubdiagrams (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) :
    occupantCount μ c r =
      ∑ ν ∈ cornerSubdiagrams μ c r, standardCount (ν.erase c) * ν.skewStandardCount μ := by
  cases r with
  | zero =>
    rw [occupantCount_zero]
    refine (Finset.sum_eq_zero fun ν hν ↦ ?_).symm
    obtain ⟨-, hcard, hcorn⟩ := mem_cornerSubdiagrams.mp hν
    exact absurd hcard hcorn.card_pos.ne'
  | succ m =>
    rw [occupantCount_succ, YoungDiagram.occupantCount_eq_sum, cornerSubdiagrams_def]

/-- `occupantCount μ c r` vanishes whenever `μ.card < r`. -/
theorem occupantCount_eq_zero_of_card_lt {μ : YoungDiagram} (c : ℕ × ℕ) {r : ℕ}
    (hr : μ.card < r) : occupantCount μ c r = 0 := by
  rw [occupantCount_eq_sum_cornerSubdiagrams]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  obtain ⟨hle, hcard, -⟩ := mem_cornerSubdiagrams.mp hν
  have hle_card : ν.card ≤ μ.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle)
  omega

/-- **Gessel–Zeilberger reflection sum formula for `occupantCount`** (`main.tex` lines 346–353). -/
theorem occupantCount_eq_sum_gesselZeilberger {μ : YoungDiagram} {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (c : ℕ × ℕ) (r : ℕ) :
    (occupantCount μ c r : ℤ) =
      ∑ ν ∈ cornerSubdiagrams μ c r,
        (standardCount (ν.erase c) : ℤ) * YoungDiagram.gesselZeilbergerSum k ν μ := by
  rw [occupantCount_eq_sum_cornerSubdiagrams, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [Nat.cast_mul,
    YoungDiagram.skewStandardCount_eq_gesselZeilbergerSum (mem_cornerSubdiagrams.mp hν).1 hk]

/-- **Gessel–Zeilberger reflection formula for `occupantProb`** (`main.tex` lines 346–355). -/
theorem occupantProb_eq_sum_gesselZeilberger {μ : YoungDiagram} {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (c : ℕ × ℕ) (r : ℕ) :
    occupantProb μ c r =
      (∑ ν ∈ cornerSubdiagrams μ c r,
        (standardCount (ν.erase c) : ℚ) * (YoungDiagram.gesselZeilbergerSum k ν μ : ℚ)) /
        (standardCount μ : ℚ) := by
  rw [occupantProb_def]; congr 1
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using
    congrArg (Int.cast : ℤ → ℚ) (occupantCount_eq_sum_gesselZeilberger hk c r)

/-- **Rational falling-factorial determinant formula for `occupantProb`** (`main.tex`
lines 324–355): expresses $\Pr(T_c = r)$ as a sum over $\nu \in S(c, r)$ of rational functions in
the $\beta$-numbers of $\mu$. -/
theorem occupantProb_eq_sum_det_ratio {μ : YoungDiagram} {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (c : ℕ × ℕ) (r : ℕ) :
    occupantProb μ c r =
      ∑ ν ∈ cornerSubdiagrams μ c r,
        (standardCount (ν.erase c) : ℚ) *
          ((((μ.card - ν.card)! : ℚ) / (μ.card ! : ℚ)) *
            ((((Matrix.of fun i j : Fin k ↦
              ((μ.betaNumber k i).descFactorial (ν.betaNumber k j) : ℤ)).det : ℤ) : ℚ) /
            ∏ i ∈ Finset.range k, ∏ j ∈ Finset.Ico (i + 1) k,
              ((μ.betaNumber k i : ℚ) - (μ.betaNumber k j : ℚ)))) := by
  rw [occupantProb_def, occupantCount_eq_sum_cornerSubdiagrams, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hνk := (YoungDiagram.colLen_le_of_le (mem_cornerSubdiagrams.mp hν).1 0).trans hk
  rw [Nat.cast_mul, mul_div_assoc, YoungDiagram.skewStandardCount_div_standardCount_eq hνk hk]

/-! ### Three-Row Diagram and Determinant Evaluation Helpers -/

private theorem yd3_anti {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) : Antitone ![a, b, c] :=
  Fin.antitone_iff_succ_le.mpr fun i ↦ by fin_cases i <;> simp [h1, h2]

private def yd3 (a b c : ℕ) (h1 : b ≤ a) (h2 : c ≤ b) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![a, b, c] (yd3_anti h1 h2)

private theorem yd3_rowLen_zero {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).rowLen 0 = a :=
  YoungDiagram.rowLen_ofRowLensFin (![a, b, c]) (yd3_anti h1 h2) 0

private theorem yd3_rowLen_one {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).rowLen 1 = b :=
  YoungDiagram.rowLen_ofRowLensFin (![a, b, c]) (yd3_anti h1 h2) 1

private theorem yd3_rowLen_two {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).rowLen 2 = c :=
  YoungDiagram.rowLen_ofRowLensFin (![a, b, c]) (yd3_anti h1 h2) 2

private theorem yd3_rowLen_of_three_le {a b c i : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) (hi : 3 ≤ i) :
    (yd3 a b c h1 h2).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

private theorem yd3_colLen_le {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).colLen 0 ≤ 3 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private theorem yd3_card {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).card = a + b + c := by
  rw [yd3, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_three]; rfl

private theorem yd3_betaNumber {a b c : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).betaNumber 3 0 = a + 2 ∧
    (yd3 a b c h1 h2).betaNumber 3 1 = b + 1 ∧
    (yd3 a b c h1 h2).betaNumber 3 2 = c := by
  simp [YoungDiagram.betaNumber_def, yd3_rowLen_zero, yd3_rowLen_one, yd3_rowLen_two]

private theorem eq_yd3_of_colLen_le {ν : YoungDiagram} (hν : ν.colLen 0 ≤ 3) :
    ν = yd3 (ν.rowLen 0) (ν.rowLen 1) (ν.rowLen 2)
      (ν.rowLen_anti 0 1 (by decide)) (ν.rowLen_anti 1 2 (by decide)) := by
  have hfn : (fun i : Fin 3 ↦ ν.rowLen i) = ![ν.rowLen 0, ν.rowLen 1, ν.rowLen 2] := by
    funext i; fin_cases i <;> rfl
  exact (YoungDiagram.ofRowLensFin_rowLen ν hν).symm.trans (by simp only [yd3, hfn])

private theorem yd3_ext_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h1 : b₁ ≤ a₁) (h2 : c₁ ≤ b₁) (g1 : b₂ ≤ a₂) (g2 : c₂ ≤ b₂) :
    yd3 a₁ b₁ c₁ h1 h2 = yd3 a₂ b₂ c₂ g1 g2 ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨by simpa [yd3_rowLen_zero] using congrArg (fun D ↦ D.rowLen 0) h,
    by simpa [yd3_rowLen_one] using congrArg (fun D ↦ D.rowLen 1) h,
    by simpa [yd3_rowLen_two] using congrArg (fun D ↦ D.rowLen 2) h⟩, ?_⟩
  rintro ⟨ha, hb, hc⟩; subst ha hb hc; rfl

private theorem yd3_isCorner_zero {a b c j : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).IsCorner (0, j) ↔ a = j + 1 ∧ b ≤ j := by
  rw [isCorner_iff_rowLen, yd3_rowLen_zero, yd3_rowLen_one]

private theorem yd3_isCorner_one {a b c j : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).IsCorner (1, j) ↔ b = j + 1 ∧ c ≤ j := by
  rw [isCorner_iff_rowLen, yd3_rowLen_one, yd3_rowLen_two]

private theorem yd3_isCorner_two {a b c j : ℕ} (h1 : b ≤ a) (h2 : c ≤ b) :
    (yd3 a b c h1 h2).IsCorner (2, j) ↔ c = j + 1 := by
  rw [isCorner_iff_rowLen, yd3_rowLen_two, yd3_rowLen_of_three_le h1 h2 (le_refl 3)]; omega

private theorem yd3_erase_zero {b c j : ℕ} (hb : b ≤ j) (hc : c ≤ b) :
    (yd3 (j + 1) b c (hb.trans (Nat.le_succ j)) hc).erase (0, j) = yd3 j b c hb hc := by
  have hcorn := (yd3_isCorner_zero (hb.trans (Nat.le_succ j)) hc).mpr ⟨rfl, hb⟩
  have hcol : ((yd3 (j + 1) b c (hb.trans (Nat.le_succ j)) hc).erase (0, j)).colLen 0 ≤ 3 :=
    (YoungDiagram.colLen_le_of_le (YoungDiagram.erase_le _ _) 0).trans (yd3_colLen_le _ _)
  rw [eq_yd3_of_colLen_le hcol, yd3_ext_iff]
  simp [hcorn.rowLen_erase, yd3_rowLen_zero, yd3_rowLen_one, yd3_rowLen_two]

private theorem yd3_erase_one {a c j : ℕ} (ha : j + 1 ≤ a) (hc : c ≤ j) :
    (yd3 a (j + 1) c ha (hc.trans (Nat.le_succ j))).erase (1, j) =
      yd3 a j c (Nat.le_of_succ_le ha) hc := by
  have hcorn := (yd3_isCorner_one ha (hc.trans (Nat.le_succ j))).mpr ⟨rfl, hc⟩
  have hcol : ((yd3 a (j + 1) c ha (hc.trans (Nat.le_succ j))).erase (1, j)).colLen 0 ≤ 3 :=
    (YoungDiagram.colLen_le_of_le (YoungDiagram.erase_le _ _) 0).trans (yd3_colLen_le _ _)
  rw [eq_yd3_of_colLen_le hcol, yd3_ext_iff]
  simp [hcorn.rowLen_erase, yd3_rowLen_zero, yd3_rowLen_one, yd3_rowLen_two]

private theorem yd3_erase_two {a b j : ℕ} (h1 : b ≤ a) (h2 : j + 1 ≤ b) :
    (yd3 a b (j + 1) h1 h2).erase (2, j) = yd3 a b j h1 (Nat.le_of_succ_le h2) := by
  have hcorn := (yd3_isCorner_two h1 h2).mpr rfl
  have hcol : ((yd3 a b (j + 1) h1 h2).erase (2, j)).colLen 0 ≤ 3 :=
    (YoungDiagram.colLen_le_of_le (YoungDiagram.erase_le _ _) 0).trans (yd3_colLen_le _ _)
  rw [eq_yd3_of_colLen_le hcol, yd3_ext_iff]
  simp [hcorn.rowLen_erase, yd3_rowLen_zero, yd3_rowLen_one, yd3_rowLen_two]

private theorem standardCount_yd3 (a b c : ℕ) (h1 : b ≤ a) (h2 : c ≤ b) :
    standardCount (yd3 a b c h1 h2) =
      ((a + b + c)! * ((a + 2 - (b + 1)) * (a + 2 - c) * (b + 1 - c))) /
        ((a + 2)! * (b + 1)! * c !) := by
  have hf := TauCeti.standardCount_mul_prod_factorial_betaNumber (yd3 a b c h1 h2)
    (yd3_colLen_le h1 h2)
  obtain ⟨hb0, hb1, hb2⟩ := yd3_betaNumber h1 h2
  rw [yd3_card] at hf
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Finset.Ico_self,
    show Finset.Ico (0 + 1) 3 = {1, 2} by decide, show Finset.Ico (1 + 1) 3 = {2} by decide,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton,
    hb0, hb1, hb2] at hf
  have hmul : standardCount (yd3 a b c h1 h2) * ((a + 2)! * (b + 1)! * c !) =
      (a + b + c)! * ((a + 2 - (b + 1)) * (a + 2 - c) * (b + 1 - c)) := by linarith
  have hpos : 0 < (a + 2)! * (b + 1)! * c ! := by positivity
  exact Nat.eq_of_mul_eq_mul_right hpos
    (hmul.trans (Nat.div_mul_cancel (Dvd.intro_left _ hmul)).symm)

private theorem occupantProb_eq_sum_superset {μ : YoungDiagram} {c : ℕ × ℕ} {r : ℕ}
    {S : Finset YoungDiagram} (hsub : cornerSubdiagrams μ c r ⊆ S)
    (hS : ∀ ν ∈ S, ν.card = r ∧ ν.IsCorner c) :
    occupantProb μ c r =
      ∑ ν ∈ S, (standardCount (ν.erase c) : ℚ) *
        ((ν.skewStandardCount μ : ℚ) / (standardCount μ : ℚ)) := by
  have hcnt : occupantCount μ c r =
      ∑ ν ∈ S, standardCount (ν.erase c) * ν.skewStandardCount μ := by
    rw [occupantCount_eq_sum_cornerSubdiagrams]
    refine Finset.sum_subset hsub fun ν hνS hνnot ↦ ?_
    have hnot_le : ¬ ν ≤ μ := fun hle ↦
      hνnot (mem_cornerSubdiagrams.mpr ⟨hle, (hS ν hνS).1, (hS ν hνS).2⟩)
    rw [YoungDiagram.skewStandardCount_of_not_le hnot_le, mul_zero]
  rw [occupantProb_def, hcnt, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_mul, mul_div_assoc]

private theorem occupantProb_firstRow_unique_yd3 {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 3)
    {j b d r : ℕ} (hb : b ≤ j) (hd : d ≤ b) (hr : (j + 1) + b + d = r)
    (huniq : ∀ r₁ r₂ : ℕ, r₂ ≤ r₁ → r₁ ≤ j → (j + 1) + r₁ + r₂ = r → r₁ = b ∧ r₂ = d) :
    occupantProb μ (0, j) r =
      (standardCount (yd3 j b d hb hd) : ℚ) *
        (((yd3 (j + 1) b d (hb.trans (Nat.le_succ j)) hd).skewStandardCount μ : ℚ) /
          (standardCount μ : ℚ)) := by
  let ν₀ := yd3 (j + 1) b d (hb.trans (Nat.le_succ j)) hd
  have hsub : cornerSubdiagrams μ (0, j) r ⊆ {ν₀} := by
    intro ν hν
    obtain ⟨hle, hcard, hcorn⟩ := mem_cornerSubdiagrams.mp hν
    have hν_eq := eq_yd3_of_colLen_le ((YoungDiagram.colLen_le_of_le hle 0).trans hμ)
    have hc_eq := yd3_card (ν.rowLen_anti 0 1 (by decide)) (ν.rowLen_anti 1 2 (by decide))
    rw [← hν_eq, hcard] at hc_eq
    obtain ⟨hr0, hr1⟩ := (isCorner_iff_rowLen ν 0 j).mp hcorn
    change ν.rowLen 1 ≤ j at hr1
    obtain ⟨hb_eq, hd_eq⟩ := huniq _ _ (ν.rowLen_anti 1 2 (by decide)) hr1 (by omega)
    rw [Finset.mem_singleton, hν_eq, yd3_ext_iff]; exact ⟨hr0, hb_eq, hd_eq⟩
  have hS : ∀ ν ∈ ({ν₀} : Finset YoungDiagram), ν.card = r ∧ ν.IsCorner (0, j) := by
    intro ν hν; rw [Finset.mem_singleton] at hν; subst hν
    exact ⟨(yd3_card _ _).trans hr, (yd3_isCorner_zero _ _).mpr ⟨rfl, hb⟩⟩
  rw [occupantProb_eq_sum_superset hsub hS, Finset.sum_singleton, yd3_erase_zero hb hd]

private theorem cast_descFactorial_eq_prod (m d : ℕ) :
    ((m.descFactorial d : ℕ) : ℤ) = ∏ t ∈ Finset.range d, ((m : ℤ) - (t : ℤ)) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    by_cases hk : k ≤ m
    · rw [Int.ofNat_sub hk, mul_comm]
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hk)) (sub_self _)]
      simp

private theorem factorial_sub_div_factorial_eq {N r : ℕ} (hr : r ≤ N) :
    (((N - r)! : ℚ) / (N ! : ℚ)) = 1 / ∏ t ∈ Finset.range r, ((N : ℚ) - (t : ℚ)) := by
  have hmul : (((N - r)! : ℚ) * ((N.descFactorial r : ℕ) : ℚ)) = (N ! : ℚ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hr
  have hprod : ((N.descFactorial r : ℕ) : ℚ) = ∏ t ∈ Finset.range r, ((N : ℚ) - (t : ℚ)) := by
    simpa only [Int.cast_natCast, Int.cast_prod, Int.cast_sub] using
      congrArg (Int.cast : ℤ → ℚ) (cast_descFactorial_eq_prod N r)
  have hN_ne : (N ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hdesc_ne : ∏ t ∈ Finset.range r, ((N : ℚ) - (t : ℚ)) ≠ 0 := by
    rw [← hprod]; exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hr).ne'
  rw [div_eq_div_iff hN_ne hdesc_ne, one_mul, ← hmul, hprod]

private def polyDesc (x : ℚ) (m : ℕ) : ℚ :=
  ∏ t ∈ Finset.range m, (x - (t : ℚ))

private def gzDet3 (β₀ β₁ β₂ : ℚ) (m₀ m₁ m₂ : ℕ) : ℚ :=
  polyDesc β₀ m₀ * (polyDesc β₁ m₁ * polyDesc β₂ m₂ - polyDesc β₁ m₂ * polyDesc β₂ m₁) -
  polyDesc β₀ m₁ * (polyDesc β₁ m₀ * polyDesc β₂ m₂ - polyDesc β₁ m₂ * polyDesc β₂ m₀) +
  polyDesc β₀ m₂ * (polyDesc β₁ m₀ * polyDesc β₂ m₁ - polyDesc β₁ m₁ * polyDesc β₂ m₀)

private theorem yd3_skew_div_standardCount {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 3)
    {a b d : ℕ} (h1 : b ≤ a) (h2 : d ≤ b) (hcard : a + b + d ≤ μ.card) :
    ((yd3 a b d h1 h2).skewStandardCount μ : ℚ) / (standardCount μ : ℚ) =
      gzDet3 (μ.betaNumber 3 0 : ℚ) (μ.betaNumber 3 1 : ℚ) (μ.betaNumber 3 2 : ℚ)
        (a + 2) (b + 1) d /
      ((∏ t ∈ Finset.range (a + b + d), ((μ.card : ℚ) - (t : ℚ))) *
        (((μ.betaNumber 3 0 : ℚ) - (μ.betaNumber 3 1 : ℚ)) *
          ((μ.betaNumber 3 0 : ℚ) - (μ.betaNumber 3 2 : ℚ)) *
          ((μ.betaNumber 3 1 : ℚ) - (μ.betaNumber 3 2 : ℚ)))) := by
  let ν := yd3 a b d h1 h2
  have hratio := YoungDiagram.skewStandardCount_div_standardCount_eq (K := ℚ)
    (yd3_colLen_le h1 h2) hμ
  obtain ⟨hν0, hν1, hν2⟩ := yd3_betaNumber h1 h2
  have hentry (m r : ℕ) : (((m.descFactorial r : ℕ) : ℤ) : ℚ) = polyDesc (m : ℚ) r := by
    simpa only [polyDesc, Int.cast_prod, Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℚ) (cast_descFactorial_eq_prod m r)
  have hdet : (((Matrix.of fun i j : Fin 3 ↦
      ((μ.betaNumber 3 i).descFactorial (ν.betaNumber 3 j) : ℤ)).det : ℤ) : ℚ) =
      gzDet3 (μ.betaNumber 3 0 : ℚ) (μ.betaNumber 3 1 : ℚ) (μ.betaNumber 3 2 : ℚ)
        (a + 2) (b + 1) d := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Int.cast_sub, Int.cast_add, Int.cast_mul, hentry,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [show ν.betaNumber 3 0 = a + 2 from hν0, show ν.betaNumber 3 1 = b + 1 from hν1,
      show ν.betaNumber 3 2 = d from hν2]
    dsimp only [gzDet3]; ring
  have hvand : (∏ i ∈ Finset.range 3, ∏ j ∈ Finset.Ico (i + 1) 3,
      ((μ.betaNumber 3 i : ℚ) - (μ.betaNumber 3 j : ℚ))) =
      ((μ.betaNumber 3 0 : ℚ) - (μ.betaNumber 3 1 : ℚ)) *
        ((μ.betaNumber 3 0 : ℚ) - (μ.betaNumber 3 2 : ℚ)) *
        ((μ.betaNumber 3 1 : ℚ) - (μ.betaNumber 3 2 : ℚ)) := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Finset.Ico_self, show Finset.Ico (0 + 1) 3 = {1, 2} by decide,
      show Finset.Ico (1 + 1) 3 = {2} by decide,
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton]
    ring
  rw [hratio, yd3_card h1 h2, factorial_sub_div_factorial_eq hcard, hdet, hvand,
    div_mul_div_comm, one_mul]

private theorem colLen_rectThree_le (n : ℕ) : (YoungDiagram.rectangle 3 n).colLen 0 ≤ 3 := by
  rw [YoungDiagram.colLen_rectangle_eq_ite]; split_ifs <;> omega

private theorem yd3_skew_div_rectThree {n a b d : ℕ} (h1 : b ≤ a) (h2 : d ≤ b)
    (hcard : a + b + d ≤ 3 * n) :
    ((yd3 a b d h1 h2).skewStandardCount (YoungDiagram.rectangle 3 n) : ℚ) /
        (standardCount (YoungDiagram.rectangle 3 n) : ℚ) =
      gzDet3 ((n : ℚ) + 2) ((n : ℚ) + 1) (n : ℚ) (a + 2) (b + 1) d /
        (2 * ∏ t ∈ Finset.range (a + b + d), (3 * (n : ℚ) - (t : ℚ))) := by
  let μ := YoungDiagram.rectangle 3 n
  have hμc : μ.card = 3 * n := YoungDiagram.card_rectangle 3 n
  have hb0 : (μ.betaNumber 3 0 : ℚ) = (n : ℚ) + 2 := by
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rectangle, ite_eq_left (by decide)]
    push_cast; ring
  have hb1 : (μ.betaNumber 3 1 : ℚ) = (n : ℚ) + 1 := by
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rectangle, ite_eq_left (by decide)]
    push_cast; ring
  have hb2 : (μ.betaNumber 3 2 : ℚ) = (n : ℚ) := by
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rectangle, ite_eq_left (by decide)]; simp
  rw [yd3_skew_div_standardCount (colLen_rectThree_le n) h1 h2 (hcard.trans_eq hμc.symm),
    hμc, hb0, hb1, hb2]
  push_cast; congr 1; ring

private theorem prod_range_three_mul_ne_zero {n r : ℕ} (hr : r ≤ 3 * n) :
    (2 * ∏ t ∈ Finset.range r, (3 * (n : ℚ) - (t : ℚ))) ≠ 0 := by
  refine mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.mpr fun t ht ↦ ?_)
  have ht' : (t : ℚ) < 3 * (n : ℚ) := by exact_mod_cast (Finset.mem_range.mp ht).trans_le hr
  linarith

private theorem occupantProb_rectThree_firstRow_eq {n j b d r : ℕ}
    (hb : b ≤ j) (hd : d ≤ b) (hr : (j + 1) + b + d = r) (hrn : r ≤ 3 * n)
    (huniq : ∀ r₁ r₂ : ℕ, r₂ ≤ r₁ → r₁ ≤ j → (j + 1) + r₁ + r₂ = r → r₁ = b ∧ r₂ = d)
    {num den : ℚ} (hden : den ≠ 0)
    (hpoly : (standardCount (yd3 j b d hb hd) : ℚ) *
        gzDet3 ((n : ℚ) + 2) ((n : ℚ) + 1) (n : ℚ) (j + 3) (b + 1) d * den =
      num * (2 * ∏ t ∈ Finset.range r, (3 * (n : ℚ) - (t : ℚ)))) :
    occupantProb (YoungDiagram.rectangle 3 n) (0, j) r = num / den := by
  rw [occupantProb_firstRow_unique_yd3 (colLen_rectThree_le n) hb hd hr huniq,
    yd3_skew_div_rectThree (hb.trans (Nat.le_succ j)) hd (hr.symm ▸ hrn), ← mul_div_assoc]
  have hden1 : (2 * ∏ t ∈ Finset.range ((j + 1) + b + d), (3 * (n : ℚ) - (t : ℚ))) ≠ 0 :=
    hr ▸ prod_range_three_mul_ne_zero hrn
  rw [div_eq_div_iff hden1 hden, hr]; exact hpoly

/-! ### 2. Preface Shape `(2, 2, 1)`: Cell Occupancy and Minimal Sorting Probability -/

private theorem shapeTwoTwoOne_eq_yd3 : shapeTwoTwoOne = yd3 2 2 1 (by decide) (by decide) := rfl

private theorem mem_shapeTwoTwoOne_iff {i j : ℕ} :
    (i, j) ∈ shapeTwoTwoOne ↔ (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j < 2) ∨ (i = 2 ∧ j = 0) := by
  rw [YoungDiagram.mem_iff_lt_rowLen, shapeTwoTwoOne_eq_yd3]
  rcases i with _ | _ | _ | i
  · simp [yd3_rowLen_zero]
  · simp [yd3_rowLen_one]
  · simp [yd3_rowLen_two]
  · simp [yd3_rowLen_of_three_le (a := 2) (b := 2) (c := 1)
      (by decide) (by decide) (by omega : 3 ≤ i + 3)]

private theorem shapeTwoTwoOne_cells :
    shapeTwoTwoOne.cells = {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_shapeTwoTwoOne_iff, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]; omega

/-- On `shapeTwoTwoOne` `(2, 2, 1)`, cell `[2, 1]` (`(1, 0)`) has exact occupant support `{2, 3}`
(`main.tex` line 156). -/
theorem occupantProb_twoTwoOne_cell21_eq_zero_of_not_mem {r : ℕ}
    (hr : r ∉ ({2, 3} : Finset ℕ)) :
    occupantProb shapeTwoTwoOne (1, 0) r = 0 := by
  have h10 : (1, 0) ∈ shapeTwoTwoOne :=
    mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  have hcnt : occupantCount shapeTwoTwoOne (1, 0) r = 0 := by
    rw [occupantCount_of_mem h10, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ heq
    have hlow := occupant_lower_bound T h10
    have hupp := occupant_upper_bound T h10
    have hr0 : shapeTwoTwoOne.rowLen 0 = 2 := by rw [shapeTwoTwoOne_eq_yd3, yd3_rowLen_zero]
    simp only [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
      mul_zero, Nat.sub_zero, add_zero, hr0] at hlow hupp
    apply hr; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [occupantProb_def, hcnt]; simp

/-- On `shapeTwoTwoOne` `(2, 2, 1)`, $\Pr(T_{2,1} = 2) = \frac{3}{5}$ (`main.tex` line 156). -/
theorem occupantProb_twoTwoOne_cell21_two :
    occupantProb shapeTwoTwoOne (1, 0) 2 = 3 / 5 := by
  let ν₀ := yd3 1 1 0 (by decide) (by decide)
  have hsub : cornerSubdiagrams shapeTwoTwoOne (1, 0) 2 ⊆ {ν₀} := by
    intro ν hν
    obtain ⟨hle, hcard, hcorn⟩ := mem_cornerSubdiagrams.mp hν
    have hν_eq := eq_yd3_of_colLen_le ((YoungDiagram.colLen_le_of_le hle 0).trans
      (by rw [shapeTwoTwoOne_eq_yd3]; exact yd3_colLen_le _ _))
    have hc_eq := yd3_card (ν.rowLen_anti 0 1 (by decide)) (ν.rowLen_anti 1 2 (by decide))
    rw [← hν_eq, hcard] at hc_eq
    obtain ⟨hr1, hr2⟩ := (isCorner_iff_rowLen ν 1 0).mp hcorn
    change ν.rowLen 2 ≤ 0 at hr2
    have hanti01 := ν.rowLen_anti 0 1 (by decide)
    rw [Finset.mem_singleton, hν_eq, yd3_ext_iff]; omega
  have hS : ∀ ν ∈ ({ν₀} : Finset YoungDiagram), ν.card = 2 ∧ ν.IsCorner (1, 0) := by
    intro ν hν; rw [Finset.mem_singleton] at hν; subst hν
    exact ⟨yd3_card _ _, (yd3_isCorner_one _ _).mpr ⟨rfl, le_rfl⟩⟩
  have hstd1 : standardCount (yd3 1 0 0 (by decide) (by decide)) = 1 := by
    rw [standardCount_yd3]; decide
  have hcol_sh : shapeTwoTwoOne.colLen 0 ≤ 3 := by
    rw [shapeTwoTwoOne_eq_yd3]; exact yd3_colLen_le _ _
  obtain ⟨hb0, hb1, hb2⟩ : shapeTwoTwoOne.betaNumber 3 0 = 4 ∧
      shapeTwoTwoOne.betaNumber 3 1 = 3 ∧ shapeTwoTwoOne.betaNumber 3 2 = 1 := by
    rw [shapeTwoTwoOne_eq_yd3]
    exact yd3_betaNumber (a := 2) (b := 2) (c := 1) (by decide) (by decide)
  rw [occupantProb_eq_sum_superset hsub hS, Finset.sum_singleton,
    yd3_erase_one (a := 1) (c := 0) (j := 0) (by decide) (by decide), hstd1,
    yd3_skew_div_standardCount hcol_sh (by decide) (by decide)
      (by rw [standardCount_twoTwoOne.1]; decide), standardCount_twoTwoOne.1, hb0, hb1, hb2]
  norm_num [gzDet3, polyDesc, Finset.prod_range_succ]

/-- On `shapeTwoTwoOne` `(2, 2, 1)`, $\Pr(T_{2,1} = 3) = \frac{2}{5}$ (`main.tex` line 156). -/
theorem occupantProb_twoTwoOne_cell21_three :
    occupantProb shapeTwoTwoOne (1, 0) 3 = 2 / 5 := by
  have hsum := sum_occupantProb (μ := shapeTwoTwoOne) (c := (1, 0))
    (mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
  rw [standardCount_twoTwoOne.1, show (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} by decide]
    at hsum
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton,
    occupantProb_twoTwoOne_cell21_eq_zero_of_not_mem (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
    occupantProb_twoTwoOne_cell21_eq_zero_of_not_mem (by decide : 4 ∉ ({2, 3} : Finset ℕ)),
    occupantProb_twoTwoOne_cell21_eq_zero_of_not_mem (by decide : 5 ∉ ({2, 3} : Finset ℕ)),
    occupantProb_twoTwoOne_cell21_two] at hsum
  linarith

/-- On `shapeTwoTwoOne` `(2, 2, 1)`, $\Pr(T_{1,2} < T_{2,1}) = \frac{2}{5}$ (`main.tex`
lines 188–190). -/
theorem sortingLtProb_twoTwoOne_cell12_cell21 :
    (sortingGtCount shapeTwoTwoOne (1, 0) (0, 1) : ℚ) /
      (standardCount shapeTwoTwoOne : ℚ) = 2 / 5 := by
  have h00 : (0, 0) ∈ shapeTwoTwoOne := mem_shapeTwoTwoOne_iff.mpr (Or.inl ⟨rfl, by decide⟩)
  have h01 : (0, 1) ∈ shapeTwoTwoOne := mem_shapeTwoTwoOne_iff.mpr (Or.inl ⟨rfl, by decide⟩)
  have h10 : (1, 0) ∈ shapeTwoTwoOne :=
    mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  have h11 : (1, 1) ∈ shapeTwoTwoOne :=
    mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  have h20 : (2, 0) ∈ shapeTwoTwoOne := mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hcnt : sortingGtCount shapeTwoTwoOne (1, 0) (0, 1) =
      occupantCount shapeTwoTwoOne (1, 0) 3 := by
    rw [sortingGtCount_of_mem h10 h01, occupantCount_of_mem h10]
    congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hlt ↦ ?_, fun h3 ↦ ?_⟩
    · have hlow01 := occupant_lower_bound T h01
      have hupp10 := occupant_upper_bound T h10
      have hr0 : shapeTwoTwoOne.rowLen 0 = 2 := by rw [shapeTwoTwoOne_eq_yd3, yd3_rowLen_zero]
      simp only [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
        mul_zero, Nat.sub_zero, add_zero, hr0] at hlow01 hupp10; omega
    · have hcard := standardCount_twoTwoOne.1
      rcases hd_sym : T.toTableau.symm ⟨1, by omega⟩ with ⟨c, hc⟩
      have hc_val : (T ⟨c, hc⟩).val = 1 := by
        rw [← hd_sym]; exact congrArg Fin.val (T.toTableau.apply_symm_apply _)
      have hc_cases : c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) ∨ c = (1, 1) ∨ c = (2, 0) := by
        simpa only [shapeTwoTwoOne_cells, Finset.mem_insert, Finset.mem_singleton] using hc
      rcases hc_cases with rfl | rfl | rfl | rfl | rfl
      · have hupp00 := occupant_upper_bound T h00
        simp only [occupant_def, hc_val, Finset.range_zero, Finset.sum_empty] at hupp00; omega
      · rw [occupant_def, hc_val, h3]; decide
      · rw [occupant_def, hc_val] at h3; omega
      · have hlow11 := occupant_lower_bound T h11; rw [occupant_def, hc_val] at hlow11; omega
      · have hlow20 := occupant_lower_bound T h20; rw [occupant_def, hc_val] at hlow20; omega
  rw [hcnt, ← occupantProb_def, occupantProb_twoTwoOne_cell21_three]

/-- On `shapeTwoTwoOne` `(2, 2, 1)`, $\mathrm{SP}((2,2,1), [1,2], [2,1]) = \frac{1}{5}$ (`main.tex`
line 190). -/
theorem sortingProb_twoTwoOne_cell12_cell21 :
    sortingProb shapeTwoTwoOne (0, 1) (1, 0) = 1 / 5 := by
  have h01 : (0, 1) ∈ shapeTwoTwoOne := mem_shapeTwoTwoOne_iff.mpr (Or.inl ⟨rfl, by decide⟩)
  have h10 : (1, 0) ∈ shapeTwoTwoOne :=
    mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  rw [sortingProb_swap shapeTwoTwoOne (1, 0) (0, 1),
    sortingProb_eq_two_mul_sub_one h10 h01 (by decide), sortingLtProb_twoTwoOne_cell12_cell21]
  norm_num

/-- **Minimal sorting probability of `(2, 2, 1)`** (`main.tex` line 190):
$\min_{c_1 \ne c_2} |\mathrm{SP}((2,2,1), c_1, c_2)| = \frac{1}{5}$. -/
theorem minAbsSortingProb_twoTwoOne :
    minAbsSortingProb shapeTwoTwoOne = 1 / 5 := by
  have h00 : (0, 0) ∈ shapeTwoTwoOne := mem_shapeTwoTwoOne_iff.mpr (Or.inl ⟨rfl, by decide⟩)
  have h01 : (0, 1) ∈ shapeTwoTwoOne := mem_shapeTwoTwoOne_iff.mpr (Or.inl ⟨rfl, by decide⟩)
  have h10 : (1, 0) ∈ shapeTwoTwoOne :=
    mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  have h11 : (1, 1) ∈ shapeTwoTwoOne :=
    mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  have h20 : (2, 0) ∈ shapeTwoTwoOne := mem_shapeTwoTwoOne_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  apply le_antisymm
  · have hle := minAbsSortingProb_le h01 h10 (by decide)
    rw [sortingProb_twoTwoOne_cell12_cell21] at hle; norm_num at hle; exact hle
  · obtain ⟨c₁, hc₁, c₂, hc₂, hne, hmin⟩ :=
      exists_eq_minAbsSortingProb (μ := shapeTwoTwoOne) (by rw [standardCount_twoTwoOne.1]; decide)
    rw [← hmin]
    have h01_20 : (1 : ℚ) / 5 ≤ |sortingProb shapeTwoTwoOne (0, 1) (2, 0)| := by
      have hle1 : sortingGtCount shapeTwoTwoOne (0, 1) (2, 0) ≤ 1 := by
        rw [sortingGtCount_of_mem h01 h20]
        refine Finset.card_le_one.mpr fun T₁ hT₁ T₂ hT₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
        have hchain (T : StandardYoungTableau shapeTwoTwoOne)
            (hlt : occupant T (2, 0) h20 < occupant T (0, 1) h01) :
            (T ⟨(0, 0), h00⟩).val = 0 ∧ (T ⟨(1, 0), h10⟩).val = 1 ∧
              (T ⟨(2, 0), h20⟩).val = 2 ∧ (T ⟨(0, 1), h01⟩).val = 3 ∧
              (T ⟨(1, 1), h11⟩).val = 4 := by
          have h1 := (one_le_occupant_and_le_card T h00).1
          have h2 := occupant_lt_of_lt T h00 h10 (Prod.lt_iff.mpr (Or.inl ⟨by decide, le_rfl⟩))
          have h3 := occupant_lt_of_lt T h10 h20 (Prod.lt_iff.mpr (Or.inl ⟨by decide, le_rfl⟩))
          have h4 := occupant_lt_of_lt T h01 h11 (Prod.lt_iff.mpr (Or.inl ⟨by decide, le_rfl⟩))
          have h5 := (one_le_occupant_and_le_card T h11).2
          rw [standardCount_twoTwoOne.1] at h5
          simp only [occupant_def] at hlt h1 h2 h3 h4 h5; omega
        have hc1 := hchain T₁ hT₁; have hc2 := hchain T₂ hT₂
        refine StandardYoungTableau.ext fun ⟨c, hc⟩ ↦ Fin.ext ?_
        have hcc : c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) ∨ c = (1, 1) ∨ c = (2, 0) := by
          simpa only [shapeTwoTwoOne_cells, Finset.mem_insert, Finset.mem_singleton] using hc
        rcases hcc with rfl | rfl | rfl | rfl | rfl
        · exact hc1.1.trans hc2.1.symm
        · exact hc1.2.2.2.1.trans hc2.2.2.2.1.symm
        · exact hc1.2.1.trans hc2.2.1.symm
        · exact hc1.2.2.2.2.trans hc2.2.2.2.2.symm
        · exact hc1.2.2.1.trans hc2.2.2.1.symm
      have hle_q : (sortingGtCount shapeTwoTwoOne (0, 1) (2, 0) : ℚ) ≤ 1 := by exact_mod_cast hle1
      rw [sortingProb_eq_two_mul_sub_one h01 h20 (by decide), standardCount_twoTwoOne.2]
      have hneg : 2 * ((sortingGtCount shapeTwoTwoOne (0, 1) (2, 0) : ℚ) / (5 : ℕ)) - 1 ≤
          -3 / 5 := by push_cast; linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    have h11_20 : (1 : ℚ) / 5 ≤ |sortingProb shapeTwoTwoOne (1, 1) (2, 0)| := by
      have hcnt : sortingGtCount shapeTwoTwoOne (2, 0) (1, 1) = 2 := by
        have heq_occ : sortingGtCount shapeTwoTwoOne (2, 0) (1, 1) =
            occupantCount shapeTwoTwoOne (2, 0) 5 := by
          rw [sortingGtCount_of_mem h20 h11, occupantCount_of_mem h20]
          congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hlt ↦ ?_, fun h5 ↦ ?_⟩
          · have hlow := occupant_lower_bound T h11
            have hupp := (one_le_occupant_and_le_card T h20).2
            rw [standardCount_twoTwoOne.1] at hupp; omega
          · have hne5 := occupant_ne_of_ne T h11 h20 (by decide)
            have hupp := (one_le_occupant_and_le_card T h11).2
            rw [standardCount_twoTwoOne.1] at hupp; omega
        have hcs : cornerSubdiagrams shapeTwoTwoOne (2, 0) 5 = {shapeTwoTwoOne} := by
          ext ν; rw [mem_cornerSubdiagrams, Finset.mem_singleton]
          refine ⟨fun ⟨hle, hcard, _⟩ ↦ YoungDiagram.ext
            (Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr hle) ?_), fun h ↦ ?_⟩
          · change shapeTwoTwoOne.card ≤ ν.card; rw [hcard, standardCount_twoTwoOne.1]
          · subst h; exact ⟨le_rfl, standardCount_twoTwoOne.1,
              by rw [shapeTwoTwoOne_eq_yd3]; exact (yd3_isCorner_two _ _).mpr rfl⟩
        have herase : shapeTwoTwoOne.erase (2, 0) = yd3 2 2 0 (by decide) (by decide) := by
          rw [shapeTwoTwoOne_eq_yd3]; exact yd3_erase_two (by decide) (by decide)
        have hstd2 : standardCount (yd3 2 2 0 (by decide) (by decide)) = 2 := by
          rw [standardCount_yd3]; decide
        rw [heq_occ, occupantCount_eq_sum_cornerSubdiagrams, hcs, Finset.sum_singleton,
          herase, hstd2, YoungDiagram.skewStandardCount_self]
      rw [sortingProb_swap shapeTwoTwoOne (2, 0) (1, 1),
        sortingProb_eq_two_mul_sub_one h20 h11 (by decide), hcnt, standardCount_twoTwoOne.2]
      norm_num
    by_cases hlt12 : c₁ < c₂
    · rw [sortingProb_of_lt hc₁ hc₂ hlt12]; norm_num
    · by_cases hlt21 : c₂ < c₁
      · rw [sortingProb_swap, sortingProb_of_lt hc₂ hc₁ hlt21]; norm_num
      · have hm1 : c₁ = (0, 0) ∨ c₁ = (0, 1) ∨ c₁ = (1, 0) ∨ c₁ = (1, 1) ∨ c₁ = (2, 0) := by
          simpa only [← YoungDiagram.mem_cells, shapeTwoTwoOne_cells, Finset.mem_insert,
            Finset.mem_singleton] using hc₁
        have hm2 : c₂ = (0, 0) ∨ c₂ = (0, 1) ∨ c₂ = (1, 0) ∨ c₂ = (1, 1) ∨ c₂ = (2, 0) := by
          simpa only [← YoungDiagram.mem_cells, shapeTwoTwoOne_cells, Finset.mem_insert,
            Finset.mem_singleton] using hc₂
        rcases hm1 with rfl | rfl | rfl | rfl | rfl <;>
          rcases hm2 with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hne
          | exact absurd (Prod.lt_iff.mpr (by decide)) hlt12
          | exact absurd (Prod.lt_iff.mpr (by decide)) hlt21
          | (rw [sortingProb_twoTwoOne_cell12_cell21]; norm_num)
          | (rw [sortingProb_swap, abs_neg, sortingProb_twoTwoOne_cell12_cell21]; norm_num)
          | exact h01_20
          | (rw [sortingProb_swap, abs_neg]; exact h01_20)
          | exact h11_20
          | (rw [sortingProb_swap, abs_neg]; exact h11_20)

/-! ### 3. Symbolic Rational-Function Cell Occupancy (`OcCs`) -/

/-- **`OcCs([n,n,n], 7, [1,3])`** (`main.tex` lines 260–269): for `3 ≤ n`, the probability that
cell `[1, 3]` (`(0, 2)`) has occupant `7` in a uniformly random standard Young tableau of shape
`(n, n, n)` is $\frac{5 n (n + 1)^2 (n + 2)}{9 (3n - 1)(3n - 2)(3n - 4)(3n - 5)}$. -/
theorem occupantProb_rectThree_cell13_seven {n : ℕ} (hn : 3 ≤ n) :
    occupantProb (YoungDiagram.rectangle 3 n) (0, 2) 7 =
      (5 * (n : ℚ) * ((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 2)) /
        (9 * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * (3 * (n : ℚ) - 4) * (3 * (n : ℚ) - 5)) := by
  have hn_q : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hstd : standardCount (yd3 2 2 2 (by decide) (by decide)) = 5 := by
    rw [standardCount_yd3]; decide
  refine occupantProb_rectThree_firstRow_eq (b := 2) (d := 2) (by decide) (by decide) rfl
    (by omega) (fun _ _ _ _ _ ↦ by omega) ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_) ?_ <;>
      linarith
  · rw [hstd]; dsimp only [gzDet3, polyDesc]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
      Nat.cast_one]
    ring

/-- **`OcCs([n,n,n], 13, [3,3])`** (`main.tex` lines 272–279): for `5 ≤ n`, the probability that
cell `[3, 3]` (`(2, 2)`) has occupant `13` in a uniformly random standard Young tableau of shape
`(n, n, n)` is given by the explicit rational function of `n`. -/
theorem occupantProb_rectThree_cell33_thirteen {n : ℕ} (hn : 5 ≤ n) :
    occupantProb (YoungDiagram.rectangle 3 n) (2, 2) 13 =
      (110 * (n : ℚ) ^ 2 * ((n : ℚ) - 1) * ((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 2) *
          (233 * (n : ℚ) ^ 2 - 1933 * (n : ℚ) + 3984)) /
        (81 * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * (3 * (n : ℚ) - 4) *
          (3 * (n : ℚ) - 5) * (3 * (n : ℚ) - 7) * (3 * (n : ℚ) - 8) *
          (3 * (n : ℚ) - 10) * (3 * (n : ℚ) - 11)) := by
  classical
  let ν₁ := yd3 7 3 3 (by decide) (by decide)
  let ν₂ := yd3 6 4 3 (by decide) (by decide)
  let ν₃ := yd3 5 5 3 (by decide) (by decide)
  have hsub : cornerSubdiagrams (YoungDiagram.rectangle 3 n) (2, 2) 13 ⊆ {ν₁, ν₂, ν₃} := by
    intro ν hν
    obtain ⟨hle, hcard, hcorn⟩ := mem_cornerSubdiagrams.mp hν
    have hν_eq := eq_yd3_of_colLen_le
      ((YoungDiagram.colLen_le_of_le hle 0).trans (colLen_rectThree_le n))
    have hc_eq := yd3_card (ν.rowLen_anti 0 1 (by decide)) (ν.rowLen_anti 1 2 (by decide))
    rw [← hν_eq, hcard] at hc_eq
    have hr2 : ν.rowLen 2 = 3 := ((isCorner_iff_rowLen ν 2 2).mp hcorn).1
    have hanti01 := ν.rowLen_anti 0 1 (by decide)
    have hanti12 := ν.rowLen_anti 1 2 (by decide)
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, hν_eq]
    simp only [ν₁, ν₂, ν₃, yd3_ext_iff]; omega
  have hS : ∀ ν ∈ ({ν₁, ν₂, ν₃} : Finset YoungDiagram), ν.card = 13 ∧ ν.IsCorner (2, 2) := by
    intro ν hν; simp only [Finset.mem_insert, Finset.mem_singleton] at hν
    rcases hν with rfl | rfl | rfl <;> exact ⟨yd3_card _ _, (yd3_isCorner_two _ _).mpr rfl⟩
  have hne12 : ν₁ ≠ ν₂ := by simp [ν₁, ν₂, yd3_ext_iff]
  have hne13 : ν₁ ≠ ν₃ := by simp [ν₁, ν₃, yd3_ext_iff]
  have hne23 : ν₂ ≠ ν₃ := by simp [ν₂, ν₃, yd3_ext_iff]
  rw [occupantProb_eq_sum_superset hsub hS, Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
  have hs1 : standardCount (yd3 7 3 2 (by decide) (by decide)) = 1925 := by
    rw [standardCount_yd3]; decide
  have hs2 : standardCount (yd3 6 4 2 (by decide) (by decide)) = 2673 := by
    rw [standardCount_yd3]; decide
  have hs3 : standardCount (yd3 5 5 2 (by decide) (by decide)) = 1320 := by
    rw [standardCount_yd3]; decide
  rw [yd3_erase_two (a := 7) (b := 3) (j := 2) (by decide) (by decide),
    yd3_erase_two (a := 6) (b := 4) (j := 2) (by decide) (by decide),
    yd3_erase_two (a := 5) (b := 5) (j := 2) (by decide) (by decide), hs1, hs2, hs3,
    yd3_skew_div_rectThree (a := 7) (b := 3) (d := 3) (by decide) (by decide) (by omega),
    yd3_skew_div_rectThree (a := 6) (b := 4) (d := 3) (by decide) (by decide) (by omega),
    yd3_skew_div_rectThree (a := 5) (b := 5) (d := 3) (by decide) (by decide) (by omega)]
  change ((1925 : ℕ) : ℚ) * (gzDet3 ((n : ℚ) + 2) ((n : ℚ) + 1) (n : ℚ) 9 4 3 /
      (2 * ∏ t ∈ Finset.range 13, (3 * (n : ℚ) - (t : ℚ)))) +
    (((2673 : ℕ) : ℚ) * (gzDet3 ((n : ℚ) + 2) ((n : ℚ) + 1) (n : ℚ) 8 5 3 /
      (2 * ∏ t ∈ Finset.range 13, (3 * (n : ℚ) - (t : ℚ)))) +
    ((1320 : ℕ) : ℚ) * (gzDet3 ((n : ℚ) + 2) ((n : ℚ) + 1) (n : ℚ) 7 6 3 /
      (2 * ∏ t ∈ Finset.range 13, (3 * (n : ℚ) - (t : ℚ))))) = _
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  have hn_q : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hden2 : (81 * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * (3 * (n : ℚ) - 4) *
      (3 * (n : ℚ) - 5) * (3 * (n : ℚ) - 7) * (3 * (n : ℚ) - 8) *
      (3 * (n : ℚ) - 10) * (3 * (n : ℚ) - 11)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> linarith
  rw [div_eq_div_iff (prod_range_three_mul_ne_zero (by omega)) hden2]
  dsimp only [gzDet3, polyDesc]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
    Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Sharpness boundary at `n = 4` for `occupantProb_rectThree_cell33_thirteen`: cell `(2, 2)` lies
in `rectangle 3 4` (`card = 12 < 13`), so `occupantProb (rectangle 3 4) (2, 2) 13 = 0`, whereas
evaluating the `n ≥ 5` rational expression at `n = 4` gives `-50 / 63`. -/
theorem occupantProb_rectThree_four_cell33_thirteen :
    (2, 2) ∈ YoungDiagram.rectangle 3 4 ∧
    occupantProb (YoungDiagram.rectangle 3 4) (2, 2) 13 = 0 ∧
    ((110 * (4 : ℚ) ^ 2 * ((4 : ℚ) - 1) * ((4 : ℚ) + 1) ^ 2 * ((4 : ℚ) + 2) *
        (233 * (4 : ℚ) ^ 2 - 1933 * (4 : ℚ) + 3984)) /
      (81 * (3 * (4 : ℚ) - 1) * (3 * (4 : ℚ) - 2) * (3 * (4 : ℚ) - 4) *
        (3 * (4 : ℚ) - 5) * (3 * (4 : ℚ) - 7) * (3 * (4 : ℚ) - 8) *
        (3 * (4 : ℚ) - 10) * (3 * (4 : ℚ) - 11))) = -50 / 63 := by
  refine ⟨YoungDiagram.mem_rectangle_iff.mpr ⟨by decide, by decide⟩, ?_, by norm_num⟩
  rw [occupantProb_def, occupantCount_eq_zero_of_card_lt (2, 2)
    (by rw [YoungDiagram.card_rectangle]; decide)]; simp

/-- **`OcCs([n₁,n₂,n₃], 3, [1,2])`** (`main.tex` lines 281–289): for a three-row shape
`(n₁, n₂, n₃)` with `n₃ ≤ n₂ ≤ n₁` and `3 ≤ n₁ + n₂ + n₃`, the probability that cell `[1, 2]`
(`(0, 1)`) has occupant `3` is given by the explicit three-variable rational function (holding
also at `(1, 1, 1)` where `(0, 1)` lies outside the diagram and both sides vanish). -/
theorem occupantProb_threeRow_cell12_three {n₁ n₂ n₃ : ℕ}
    (h12 : n₂ ≤ n₁) (h23 : n₃ ≤ n₂) (hsum : 3 ≤ n₁ + n₂ + n₃) :
    occupantProb (YoungDiagram.ofRowLensFin ![n₁, n₂, n₃]
      (Fin.antitone_iff_succ_le.mpr (by intro i; fin_cases i <;> simp [h12, h23]))) (0, 1) 3 =
      ((n₁ : ℚ) ^ 2 * n₂ + (n₁ : ℚ) ^ 2 * n₃ + n₁ * (n₂ : ℚ) ^ 2 + 2 * n₁ * n₂ * n₃ +
        n₁ * (n₃ : ℚ) ^ 2 + (n₂ : ℚ) ^ 2 * n₃ + n₂ * (n₃ : ℚ) ^ 2 - n₁ * n₂ - n₁ * n₃ +
        (n₂ : ℚ) ^ 2 - n₃ * n₂ + 2 * (n₃ : ℚ) ^ 2 - 2 * n₂ - 6 * n₃) /
      (((n₁ : ℚ) - 2 + n₂ + n₃) * ((n₁ : ℚ) - 1 + n₂ + n₃) * ((n₁ : ℚ) + n₂ + n₃)) := by
  let μ : YoungDiagram := yd3 n₁ n₂ n₃ h12 h23
  change occupantProb μ (0, 1) 3 = _
  have hstd : standardCount (yd3 1 1 0 (by decide) (by decide)) = 1 := by
    rw [standardCount_yd3]; decide
  obtain ⟨hb0, hb1, hb2⟩ := yd3_betaNumber h12 h23
  have hμc : μ.card = n₁ + n₂ + n₃ := yd3_card h12 h23
  rw [occupantProb_firstRow_unique_yd3 (yd3_colLen_le h12 h23) (b := 1) (d := 0)
      (by decide) (by decide) rfl (fun _ _ _ _ _ ↦ by omega),
    hstd, yd3_skew_div_standardCount (yd3_colLen_le h12 h23) (by decide) (by decide)
      (hsum.trans_eq hμc.symm), hμc, hb0, hb1, hb2, Nat.cast_one, one_mul]
  have h12_q : (n₂ : ℚ) ≤ (n₁ : ℚ) := by exact_mod_cast h12
  have h23_q : (n₃ : ℚ) ≤ (n₂ : ℚ) := by exact_mod_cast h23
  have hsum_q : (3 : ℚ) ≤ (n₁ : ℚ) + (n₂ : ℚ) + (n₃ : ℚ) := by
    have : (3 : ℚ) ≤ ((n₁ + n₂ + n₃ : ℕ) : ℚ) := by exact_mod_cast hsum
    push_cast at this; exact this
  have hden1 : (∏ t ∈ Finset.range (2 + 1 + 0), (((n₁ + n₂ + n₃ : ℕ) : ℚ) - (t : ℚ))) *
      ((((n₁ + 2 : ℕ) : ℚ) - ((n₂ + 1 : ℕ) : ℚ)) *
        (((n₁ + 2 : ℕ) : ℚ) - (n₃ : ℚ)) * (((n₂ + 1 : ℕ) : ℚ) - (n₃ : ℚ))) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t ht ↦ ?_)
      (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · have ht' : (t : ℚ) < 3 := by exact_mod_cast Finset.mem_range.mp ht
      push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
  have hden2 : (((n₁ : ℚ) - 2 + (n₂ : ℚ) + (n₃ : ℚ)) *
      ((n₁ : ℚ) - 1 + (n₂ : ℚ) + (n₃ : ℚ)) *
      ((n₁ : ℚ) + (n₂ : ℚ) + (n₃ : ℚ))) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> linarith
  rw [div_eq_div_iff hden1 hden2]
  dsimp only [gzDet3, polyDesc]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
    Nat.cast_one]
  push_cast
  ring

/-! ### 4. Occupancy Probability Generating Functions on the First Row (`OcGFs1`) -/

/-- The **occupancy probability generating function** $\sum_{r=1}^{|\mu|} \Pr(T_c = r) x^r$ of
cell `c` in shape `μ` (`main.tex` lines 291–304). -/
noncomputable def occupantPGF (μ : YoungDiagram) (c : ℕ × ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Icc 1 μ.card, Polynomial.C (occupantProb μ c r) * Polynomial.X ^ r

/-- Definitional equation for `occupantPGF`. -/
theorem occupantPGF_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    occupantPGF μ c =
      ∑ r ∈ Finset.Icc 1 μ.card, Polynomial.C (occupantProb μ c r) * Polynomial.X ^ r := (rfl)

/-- The `r`-th coefficient of `occupantPGF μ c` equals `occupantProb μ c r` for every `r : ℕ`. -/
@[simp]
theorem coeff_occupantPGF (μ : YoungDiagram) (c : ℕ × ℕ) (r : ℕ) :
    (occupantPGF μ c).coeff r = occupantProb μ c r := by
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, Polynomial.C (occupantProb μ c k) * Polynomial.X ^ k).coeff r =
        ∑ k ∈ s, (Polynomial.C (occupantProb μ c k) * Polynomial.X ^ k).coeff r := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
  rw [occupantPGF_def, hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hite : (∑ k ∈ Finset.Icc 1 μ.card, if r = k then occupantProb μ c k else 0) =
      if r ∈ Finset.Icc 1 μ.card then occupantProb μ c r else 0 := by simp
  rw [hite]; split_ifs with h
  · rfl
  · rw [Finset.mem_Icc] at h; symm; rw [occupantProb_def]
    rcases Nat.eq_zero_or_pos r with rfl | _
    · simp
    · rw [occupantCount_eq_zero_of_card_lt c (by omega)]; simp

/-- Evaluating `occupantPGF μ c` at `x = 1` gives `1` whenever `c ∈ μ`. -/
theorem eval_one_occupantPGF {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    (occupantPGF μ c).eval 1 = 1 := by
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, Polynomial.C (occupantProb μ c k) * Polynomial.X ^ k).eval 1 =
        ∑ k ∈ s, occupantProb μ c k := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.eval_add, ih]; simp
  rw [occupantPGF_def, hsum, sum_occupantProb hc]

/-- On `rectangle 3 n` (`2 ≤ n`), $\Pr(T_{1,2} = 2) = \frac{2(n - 1)}{3n - 1}$ (`main.tex`
lines 302–306). -/
theorem occupantProb_rectThree_cell12_two {n : ℕ} (hn : 2 ≤ n) :
    occupantProb (YoungDiagram.rectangle 3 n) (0, 1) 2 =
      2 * ((n : ℚ) - 1) / (3 * (n : ℚ) - 1) := by
  have hn_q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hstd : standardCount (yd3 1 0 0 (by decide) (by decide)) = 1 := by
    rw [standardCount_yd3]; decide
  refine occupantProb_rectThree_firstRow_eq (b := 0) (d := 0) (by decide) (by decide) rfl
    (by omega) (fun _ _ _ _ _ ↦ by omega) (by linarith) ?_
  rw [hstd]; dsimp only [gzDet3, polyDesc]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
    Nat.cast_one]
  ring

/-- On `rectangle 3 n` (`2 ≤ n`), $\Pr(T_{1,2} = 3) = \frac{8(n - 1)(n + 1)}{3(3n - 1)(3n - 2)}$
(`main.tex` lines 302–306). -/
theorem occupantProb_rectThree_cell12_three {n : ℕ} (hn : 2 ≤ n) :
    occupantProb (YoungDiagram.rectangle 3 n) (0, 1) 3 =
      8 * ((n : ℚ) - 1) * ((n : ℚ) + 1) / (3 * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2)) := by
  have hn_q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hstd : standardCount (yd3 1 1 0 (by decide) (by decide)) = 1 := by
    rw [standardCount_yd3]; decide
  refine occupantProb_rectThree_firstRow_eq (b := 1) (d := 0) (by decide) (by decide) rfl
    (by omega) (fun _ _ _ _ _ ↦ by omega) ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_ <;> linarith
  · rw [hstd]; dsimp only [gzDet3, polyDesc]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
      Nat.cast_one]
    ring

/-- On `rectangle 3 n` (`2 ≤ n`), $\Pr(T_{1,2} = 4) = \frac{(n + 1)(n + 2)}{3(3n - 1)(3n - 2)}$
(`main.tex` lines 302–306). -/
theorem occupantProb_rectThree_cell12_four {n : ℕ} (hn : 2 ≤ n) :
    occupantProb (YoungDiagram.rectangle 3 n) (0, 1) 4 =
      ((n : ℚ) + 1) * ((n : ℚ) + 2) / (3 * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2)) := by
  have hn_q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hstd : standardCount (yd3 1 1 1 (by decide) (by decide)) = 1 := by
    rw [standardCount_yd3]; decide
  refine occupantProb_rectThree_firstRow_eq (b := 1) (d := 1) (by decide) (by decide) rfl
    (by omega) (fun _ _ _ _ _ ↦ by omega) ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_ <;> linarith
  · rw [hstd]; dsimp only [gzDet3, polyDesc]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
      Nat.cast_one]
    ring

/-- On `rectangle 3 n` (`2 ≤ n`), cell `[1, 2]` (`(0, 1)`) has exact occupant support `{2, 3, 4}`
(`main.tex` lines 292, 305). -/
theorem occupantProb_rectThree_cell12_eq_zero_of_not_mem {n r : ℕ} (hn : 2 ≤ n)
    (hr : r ∉ ({2, 3, 4} : Finset ℕ)) :
    occupantProb (YoungDiagram.rectangle 3 n) (0, 1) r = 0 := by
  have h01 : (0, 1) ∈ YoungDiagram.rectangle 3 n :=
    YoungDiagram.mem_rectangle_iff.mpr ⟨by decide, by omega⟩
  have hcnt : occupantCount (YoungDiagram.rectangle 3 n) (0, 1) r = 0 := by
    rw [occupantCount_of_mem h01, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ heq
    have hmem := Finset.mem_Icc.mp
      (occupant_mem_Icc_firstRow_rectangle (k := 3) (n := n) (j := 1) (by decide) (by omega) T)
    apply hr; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [occupantProb_def, hcnt]; simp

/-- **`OcGFs1([n,n,n], 2, x)`** (`main.tex` lines 298–307): explicit probability generating
function of the occupant of cell `[1, 2]` (`(0, 1)`) in a uniformly random standard Young tableau
of shape `(n, n, n)` (`2 ≤ n`). -/
theorem occupantPGF_rectThree_cell12 {n : ℕ} (hn : 2 ≤ n) :
    occupantPGF (YoungDiagram.rectangle 3 n) (0, 1) =
      Polynomial.C (2 * ((n : ℚ) - 1) / (3 * (n : ℚ) - 1)) * Polynomial.X ^ 2 +
      Polynomial.C (8 * ((n : ℚ) - 1) * ((n : ℚ) + 1) /
        (3 * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2))) * Polynomial.X ^ 3 +
      Polynomial.C (((n : ℚ) + 1) * ((n : ℚ) + 2) /
        (3 * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2))) * Polynomial.X ^ 4 := by
  ext r; rw [coeff_occupantPGF]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hr2 : r = 2
  · subst hr2; simp [occupantProb_rectThree_cell12_two hn]
  · by_cases hr3 : r = 3
    · subst hr3; simp [occupantProb_rectThree_cell12_three hn]
    · by_cases hr4 : r = 4
      · subst hr4; simp [occupantProb_rectThree_cell12_four hn]
      · have hnot : r ∉ ({2, 3, 4} : Finset ℕ) := by simp [hr2, hr3, hr4]
        simp [occupantProb_rectThree_cell12_eq_zero_of_not_mem hn hnot, hr2, hr3, hr4]

end Papers.arxiv_2303_17023
