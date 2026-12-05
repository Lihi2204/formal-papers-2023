module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Jiang, "The doubly asymmetric simple
   exclusion process, the colored Boolean process, and the restricted random growth model",
   arXiv:2312.09427 (arXiv:2312.09427v1), https://arxiv.org/abs/2312.09427v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2312_09427.TwoParticle

/-!
# Concrete Tables, Linear Relations, and State Diagrams for DASEP, CBP, and RRG

This module formalizes Table 1, Example 1.6, Figure 1 right ($\mathrm{DASEP}(3, 2, 2)$),
Figure 2 ($\mathrm{CBP}(3, 2, 2)$), and Figure 3 ($\mathrm{RRG}(n, 2, 2)$) from
`dasep.tex` (`arXiv:2312.09427v1`), proved under standard Lean
axioms.

## Main declarations (in `Papers.arxiv_2312_09427`)

* Concrete states: `s3_011`, `s3_012`, `s3_021`, `s3_022`, `s4_0011`, `s4_0101`, `s4_0022`,
  `s4_0202`, `s4_0012`, `s4_0102`, `s4_0021`, `s4_0201`, `w3_110`, `w3_101`, `w3_011`.
* Table 1 & Example 1.6: `table1_dasep322`, `table1_dasep422`, `example_1_6_dasep322`,
  `example_1_6_dasep422`.
* Figure 1 right (`DASEP(3, 2, 2)`): `figure_1_right_dasep322`.
* Figure 2 (`CBP(3, 2, 2)`): `figure_2_cbp322`.
* Figure 3 (`RRG(n, 2, 2)`): `figure_3_rrg22`.

## Source correspondence

`dasep.tex` (`arXiv:2312.09427v1`):
* Section 1, Figure 1 right (, `dasep.tex:164–221`):
  `figure_1_right_dasep322`.
* Section 1, Table 1 (, `dasep.tex:253–281`) & Example 1.6 (`dasep.tex:283–290`):
  `table1_dasep322`, `table1_dasep422`, `example_1_6_dasep322`, `example_1_6_dasep422`.
* Section 2, Figure 2 (, `cBp322.pdf`, `dasep.tex:338–343`):
  `figure_2_cbp322`.
* Section 3, Figure 3 (, `dasep.tex:445–490`):
  `figure_3_rrg22`.

## Formalization notes

None.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2312_09427

section ConcreteVerifications

private lemma dasepOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ)
    (μ ν : DASEPState n p q) :
    dasepOffDiag R u t n p q μ ν = stepScale R n *
      ((∑ r : Fin n, if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
          if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) +
        (∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
            ν = upgradeSiteDASEP r μ hpos hle then u else 0) +
        (∑ r : Fin n,
          if ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then 1 else 0)) := rfl

private lemma cbpOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ)
    (x y : CBPState n p q) :
    cbpOffDiag R u t n p q x y =
      if x.1 = y.1 then rrgOffDiag R u n p q x.2 y.2
      else if x.2 = y.2 then
        stepScale R n *
          ∑ r : Fin n,
            if y.1 = swapBondWord r x.1 ∧ x.1.1 r ≠ x.1.1 (cycNext r) then
              if x.1.1 (cycNext r) < x.1.1 r then t else 1
            else 0
      else 0 := rfl

/-- State `011` in `DASEPState 3 2 2`. -/
def s3_011 : DASEPState 3 2 2 := ⟨![0, 1, 1], by decide⟩
/-- State `012` in `DASEPState 3 2 2`. -/
def s3_012 : DASEPState 3 2 2 := ⟨![0, 1, 2], by decide⟩
/-- State `021` in `DASEPState 3 2 2`. -/
def s3_021 : DASEPState 3 2 2 := ⟨![0, 2, 1], by decide⟩
/-- State `022` in `DASEPState 3 2 2`. -/
def s3_022 : DASEPState 3 2 2 := ⟨![0, 2, 2], by decide⟩

/-- State `0011` in `DASEPState 4 2 2`. -/
def s4_0011 : DASEPState 4 2 2 := ⟨![0, 0, 1, 1], by decide⟩
/-- State `0101` in `DASEPState 4 2 2`. -/
def s4_0101 : DASEPState 4 2 2 := ⟨![0, 1, 0, 1], by decide⟩
/-- State `0022` in `DASEPState 4 2 2`. -/
def s4_0022 : DASEPState 4 2 2 := ⟨![0, 0, 2, 2], by decide⟩
/-- State `0202` in `DASEPState 4 2 2`. -/
def s4_0202 : DASEPState 4 2 2 := ⟨![0, 2, 0, 2], by decide⟩
/-- State `0012` in `DASEPState 4 2 2`. -/
def s4_0012 : DASEPState 4 2 2 := ⟨![0, 0, 1, 2], by decide⟩
/-- State `0102` in `DASEPState 4 2 2`. -/
def s4_0102 : DASEPState 4 2 2 := ⟨![0, 1, 0, 2], by decide⟩
/-- State `0021` in `DASEPState 4 2 2`. -/
def s4_0021 : DASEPState 4 2 2 := ⟨![0, 0, 2, 1], by decide⟩
/-- State `0201` in `DASEPState 4 2 2`. -/
def s4_0201 : DASEPState 4 2 2 := ⟨![0, 2, 0, 1], by decide⟩

lemma s3_011_def : s3_011.1 = ![0, 1, 1] := by rw [s3_011]
lemma s3_012_def : s3_012.1 = ![0, 1, 2] := by rw [s3_012]
lemma s3_021_def : s3_021.1 = ![0, 2, 1] := by rw [s3_021]
lemma s3_022_def : s3_022.1 = ![0, 2, 2] := by rw [s3_022]
lemma s4_0011_def : s4_0011.1 = ![0, 0, 1, 1] := by rw [s4_0011]
lemma s4_0101_def : s4_0101.1 = ![0, 1, 0, 1] := by rw [s4_0101]
lemma s4_0022_def : s4_0022.1 = ![0, 0, 2, 2] := by rw [s4_0022]
lemma s4_0202_def : s4_0202.1 = ![0, 2, 0, 2] := by rw [s4_0202]
lemma s4_0012_def : s4_0012.1 = ![0, 0, 1, 2] := by rw [s4_0012]
lemma s4_0102_def : s4_0102.1 = ![0, 1, 0, 2] := by rw [s4_0102]
lemma s4_0021_def : s4_0021.1 = ![0, 0, 2, 1] := by rw [s4_0021]
lemma s4_0201_def : s4_0201.1 = ![0, 2, 0, 1] := by rw [s4_0201]

/-- Exact unnormalized stationary polynomials for $\mathrm{DASEP}(3, 2, 2)$. -/
theorem table1_dasep322 (hp : 1 ≤ 2) (hqn : 2 < 3) :
    dasepStationaryPoly hp hqn s3_011 = dasepUℤ + 3 * dasepTℤ + 4 ∧
      dasepStationaryPoly hp hqn s3_012 = dasepUℤ * (dasepUℤ + 4 * dasepTℤ + 3) ∧
      dasepStationaryPoly hp hqn s3_021 = dasepUℤ * (dasepUℤ + 2 * dasepTℤ + 5) ∧
      dasepStationaryPoly hp hqn s3_022 = dasepUℤ ^ 2 * (dasepUℤ + 3 * dasepTℤ + 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dasepStationaryPoly_odd_one_one (k := 1) le_rfl hp hqn
      (mem_partPermSet_11_iff.mpr (by decide)), dasepSeqA_one]
  · rw [show s3_012 = patternOneZeroTwo 3 1 0 (by decide) from by
        ext i; rw [s3_012_def, patternOneZeroTwo_val]; fin_cases i <;> decide,
      dasepStationaryPoly_odd_patternOneZeroTwo (k := 1) le_rfl (by decide) (by decide) hp hqn,
      dasepSeqA_one, dasepSeqA_zero]; ring
  · rw [show s3_021 = patternTwoZeroOne 3 1 0 (by decide) from by
        ext i; rw [s3_021_def, patternTwoZeroOne_val]; fin_cases i <;> decide,
      dasepStationaryPoly_odd_patternTwoZeroOne (k := 1) le_rfl (by decide) (by decide) hp hqn,
      dasepSeqA_one, dasepSeqA_zero]; ring
  · rw [dasepStationaryPoly_odd_two_two (k := 1) le_rfl hp hqn
      (mem_partPermSet_22_iff.mpr (by decide)), dasepSeqA_one]

/-- Exact unnormalized stationary polynomials for $\mathrm{DASEP}(4, 2, 2)$. -/
theorem table1_dasep422 (hp : 1 ≤ 2) (hqn : 2 < 4) :
    dasepStationaryPoly hp hqn s4_0011 = dasepUℤ + 2 * dasepTℤ + 3 ∧
      dasepStationaryPoly hp hqn s4_0101 = dasepUℤ + 2 * dasepTℤ + 3 ∧
      dasepStationaryPoly hp hqn s4_0022 = dasepUℤ ^ 2 * (dasepUℤ + 2 * dasepTℤ + 3) ∧
      dasepStationaryPoly hp hqn s4_0202 = dasepUℤ ^ 2 * (dasepUℤ + 2 * dasepTℤ + 3) ∧
      dasepStationaryPoly hp hqn s4_0012 = dasepUℤ * (dasepUℤ + 3 * dasepTℤ + 2) ∧
      dasepStationaryPoly hp hqn s4_0102 = dasepUℤ * (dasepUℤ + 2 * dasepTℤ + 3) ∧
      dasepStationaryPoly hp hqn s4_0021 = dasepUℤ * (dasepUℤ + dasepTℤ + 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 2 rw [dasepStationaryPoly_even_one_one (k := 1) le_rfl hp hqn
    (mem_partPermSet_11_iff.mpr (by decide)), dasepSeqB_one]
  iterate 2 rw [dasepStationaryPoly_even_two_two (k := 1) le_rfl hp hqn
    (mem_partPermSet_22_iff.mpr (by decide)), dasepSeqB_one]
  · rw [show s4_0012 = patternOneZeroTwo 4 2 0 (by decide) from by
        ext i; rw [s4_0012_def, patternOneZeroTwo_val]; fin_cases i <;> decide,
      dasepStationaryPoly_even_patternOneZeroTwo (k := 1) le_rfl (by decide) (by decide) hp hqn,
      dasepSeqB_one]; simp; ring
  · rw [show s4_0102 = patternOneZeroTwo 4 1 1 (by decide) from by
        ext i; rw [s4_0102_def, patternOneZeroTwo_val]; fin_cases i <;> decide,
      dasepStationaryPoly_even_patternOneZeroTwo (k := 1) le_rfl (by decide) (by decide) hp hqn,
      dasepSeqB_one]; simp
  · rw [show s4_0021 = patternTwoZeroOne 4 2 0 (by decide) from by
        ext i; rw [s4_0021_def, patternTwoZeroOne_val]; fin_cases i <;> decide,
      dasepStationaryPoly_even_patternTwoZeroOne (k := 1) le_rfl (by decide) (by decide) hp hqn,
      dasepSeqB_one]; simp; ring

/-- Linear stationary polynomial relations on $\mathrm{DASEP}(3, 2, 2)$. -/
theorem example_1_6_dasep322 (hp : 1 ≤ 2) (hqn : 2 < 3) :
    dasepStationaryPoly hp hqn s3_012 + dasepStationaryPoly hp hqn s3_021 =
        2 * dasepUℤ * dasepStationaryPoly hp hqn s3_011 ∧
      dasepStationaryPoly hp hqn s3_022 = dasepUℤ ^ 2 * dasepStationaryPoly hp hqn s3_011 := by
  obtain ⟨h1, h2, h3, h4⟩ := table1_dasep322 hp hqn; rw [h1, h2, h3, h4]; constructor <;> ring

/-- Linear stationary polynomial relations and cyclic symmetry on $\mathrm{DASEP}(4, 2, 2)$. -/
theorem example_1_6_dasep422 (hp : 1 ≤ 2) (hqn : 2 < 4) :
    dasepStationaryPoly hp hqn s4_0011 = dasepStationaryPoly hp hqn s4_0101 ∧
      dasepStationaryPoly hp hqn s4_0012 + dasepStationaryPoly hp hqn s4_0021 =
        2 * dasepUℤ * dasepStationaryPoly hp hqn s4_0011 ∧
      cycShift (cycShift s4_0102) = s4_0201 ∧
      dasepStationaryPoly hp hqn s4_0201 = dasepStationaryPoly hp hqn s4_0102 ∧
      dasepStationaryPoly hp hqn s4_0102 + dasepStationaryPoly hp hqn s4_0201 =
        2 * dasepUℤ * dasepStationaryPoly hp hqn s4_0101 := by
  obtain ⟨h1, h2, _, _, h5, h6, h7⟩ := table1_dasep422 hp hqn
  have hcyc : cycShift (cycShift s4_0102) = s4_0201 := by ext i; fin_cases i <;> decide
  have h201 : dasepStationaryPoly hp hqn s4_0201 = dasepStationaryPoly hp hqn s4_0102 := by
    rw [← hcyc, dasepStationaryPoly_cycShift, dasepStationaryPoly_cycShift]
  refine ⟨by rw [h1, h2], by rw [h5, h7, h1]; ring, hcyc, h201, by rw [h201, h6, h2]; ring⟩

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hl ↦ absurd hl h

/-- State count $|\Gamma_3^{2, 2}| = 12$ and representative particle/hole swaps, species-change
edges, wrap-around edges, and zero non-edges for $\mathrm{DASEP}(3, 2, 2)$. -/
theorem figure_1_right_dasep322 (u t : ℝ) :
    let s3_101 : DASEPState 3 2 2 := ⟨![1, 0, 1], by decide⟩
    let s3_120 : DASEPState 3 2 2 := ⟨![1, 2, 0], by decide⟩
    Fintype.card (DASEPState 3 2 2) = 12 ∧
      (dasepMatrix ℝ u t 3 2 2 s3_011 s3_101 = 1 / 9 ∧
        dasepMatrix ℝ u t 3 2 2 s3_101 s3_011 = t / 9) ∧
      (dasepMatrix ℝ u t 3 2 2 s3_012 s3_021 = 1 / 9 ∧
        dasepMatrix ℝ u t 3 2 2 s3_021 s3_012 = t / 9) ∧
      (dasepMatrix ℝ u t 3 2 2 s3_120 s3_021 = 1 / 9 ∧
        dasepMatrix ℝ u t 3 2 2 s3_021 s3_120 = t / 9) ∧
      (dasepMatrix ℝ u t 3 2 2 s3_011 s3_012 = u / 9 ∧
        dasepMatrix ℝ u t 3 2 2 s3_012 s3_011 = 1 / 9 ∧
        dasepMatrix ℝ u t 3 2 2 s3_012 s3_022 = u / 9 ∧
        dasepMatrix ℝ u t 3 2 2 s3_022 s3_012 = 1 / 9) ∧
      dasepMatrix ℝ u t 3 2 2 s3_011 s3_022 = 0 := by
  intro s3_101 s3_120
  have hsc : stepScale ℝ 3 = 1 / 9 := by rw [stepScale_def]; norm_num
  refine ⟨by decide, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    (rw [dasepMatrix_apply_ne ℝ (by decide), dasepOffDiag_eq, hsc, Fin.sum_univ_three,
        Fin.sum_univ_three, Fin.sum_univ_three];
      (repeat first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)]); ring)

/-- Binary word `110` in `BinaryWord 3 2`. -/
def w3_110 : BinaryWord 3 2 := ⟨![1, 1, 0], by decide⟩
/-- Binary word `101` in `BinaryWord 3 2`. -/
def w3_101 : BinaryWord 3 2 := ⟨![1, 0, 1], by decide⟩
/-- Binary word `011` in `BinaryWord 3 2`. -/
def w3_011 : BinaryWord 3 2 := binaryWord011

private lemma rectDiagram21_def' :
    rectDiagram21 = (RectDiagram.equivAntitoneTuple 2 2).symm
      ⟨![2, 1], Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩ := rfl

private lemma rowLen_11 (r : Fin 2) : rectDiagram11.1.rowLen r = 1 := by
  rw [rectDiagram11_def, rowLen_trivialRectDiagram]

private lemma rowLen_21 (r : Fin 2) : rectDiagram21.1.rowLen r = (![2, 1] : Fin 2 → ℕ) r := by
  rw [← RectDiagram.equivAntitoneTuple_apply 2 2, rectDiagram21_def', Equiv.apply_symm_apply]

private lemma rowLen_22 (r : Fin 2) : rectDiagram22.1.rowLen r = 2 := by
  rw [rectDiagram22_def, ← RectDiagram.equivAntitoneTuple_apply 2 2]
  simp only [Equiv.apply_symm_apply]; fin_cases r <;> rfl

private lemma ne_rectDiagram11_21 : rectDiagram11 ≠ rectDiagram21 := by
  intro h; have := congrArg (fun d : RectDiagram 2 2 ↦ d.1.rowLen (0 : Fin 2)) h
  rw [rowLen_11 0, rowLen_21 0] at this; norm_num at this

private lemma ne_rectDiagram21_22 : rectDiagram21 ≠ rectDiagram22 := by
  intro h; have := congrArg (fun d : RectDiagram 2 2 ↦ d.1.rowLen (1 : Fin 2)) h
  rw [rowLen_21 1, rowLen_22 1] at this; norm_num at this

private lemma ne_rectDiagram11_22 : rectDiagram11 ≠ rectDiagram22 := by
  intro h; have := congrArg (fun d : RectDiagram 2 2 ↦ d.1.rowLen (0 : Fin 2)) h
  rw [rowLen_11 0, rowLen_22 0] at this; norm_num at this

private lemma partCoverUp_11_21 : partCoverUp rectDiagram11 rectDiagram21 1 := by
  rw [partCoverUp_iff]
  refine ⟨0, ⟨rowLen_11 0, rowLen_21 0, fun k hk ↦ ?_⟩, fun y ⟨hy1, hy2, _⟩ ↦ ?_⟩
  · fin_cases k; exacts [absurd rfl hk, (rowLen_21 1).trans (rowLen_11 1).symm]
  · fin_cases y
    · rfl
    · have h2 := rowLen_21 1; dsimp at hy2 h2; omega

private lemma partCoverUp_21_22 : partCoverUp rectDiagram21 rectDiagram22 1 := by
  rw [partCoverUp_iff]
  refine ⟨1, ⟨rowLen_21 1, rowLen_22 1, fun k hk ↦ ?_⟩, fun y ⟨hy1, hy2, _⟩ ↦ ?_⟩
  · fin_cases k; exacts [(rowLen_22 0).trans (rowLen_21 0).symm, absurd rfl hk]
  · fin_cases y
    · have h1 := rowLen_21 0; dsimp at hy1 h1; omega
    · rfl

private lemma partMult_11_one : partMult rectDiagram11.1 1 = 2 := by
  rw [rectDiagram11_def, partMult_trivialRectDiagram]; rfl

private lemma partMult_21_one : partMult rectDiagram21.1 1 = 1 := by
  rw [partMult_eq_card_filter]
  have hflt : (univ.filter fun r : Fin 2 ↦ rectDiagram21.1.rowLen r = 1) = {1} := by
    ext r; fin_cases r <;> simp [rowLen_21]
  rw [hflt, card_singleton]

private lemma partMult_21_two : partMult rectDiagram21.1 2 = 1 := by
  rw [partMult_eq_card_filter]
  have hflt : (univ.filter fun r : Fin 2 ↦ rectDiagram21.1.rowLen r = 2) = {0} := by
    ext r; fin_cases r <;> simp [rowLen_21]
  rw [hflt, card_singleton]

private lemma partMult_22_two : partMult rectDiagram22.1 2 = 2 := by
  rw [partMult_eq_card_filter]
  have hflt : (univ.filter fun r : Fin 2 ↦ rectDiagram22.1.rowLen r = 2) = univ := by
    ext r; fin_cases r <;> simp [rowLen_22]
  rw [hflt, card_univ, Fintype.card_fin]

/-- State count $|\Omega_3^{2, 2}| = 9$ and transition edges of the colored Boolean process
$\Omega_3^{2, 2}$ (`cBp322.pdf`, Figure 2): horizontal $3$-cycles of swap edges for each diagram
$(1, 1), (2, 1), (2, 2)$, vertical species-change chains for each occupancy word, and zero
non-adjacent transitions. -/
theorem figure_2_cbp322 (u t : ℝ) :
    Fintype.card (CBPState 3 2 2) = 9 ∧
      (cbpMatrix ℝ u t 3 2 2 (w3_110, rectDiagram11) (w3_101, rectDiagram11) = t / 9 ∧
        cbpMatrix ℝ u t 3 2 2 (w3_101, rectDiagram11) (w3_110, rectDiagram11) = 1 / 9 ∧
        cbpMatrix ℝ u t 3 2 2 (w3_101, rectDiagram11) (w3_011, rectDiagram11) = t / 9 ∧
        cbpMatrix ℝ u t 3 2 2 (w3_011, rectDiagram11) (w3_101, rectDiagram11) = 1 / 9 ∧
        cbpMatrix ℝ u t 3 2 2 (w3_110, rectDiagram11) (w3_011, rectDiagram11) = 1 / 9 ∧
        cbpMatrix ℝ u t 3 2 2 (w3_011, rectDiagram11) (w3_110, rectDiagram11) = t / 9) ∧
      (cbpMatrix ℝ u t 3 2 2 (w3_110, rectDiagram11) (w3_110, rectDiagram21) = 2 * u / 9 ∧
        cbpMatrix ℝ u t 3 2 2 (w3_110, rectDiagram21) (w3_110, rectDiagram11) = 1 / 9 ∧
        cbpMatrix ℝ u t 3 2 2 (w3_110, rectDiagram21) (w3_110, rectDiagram22) = u / 9 ∧
        cbpMatrix ℝ u t 3 2 2 (w3_110, rectDiagram22) (w3_110, rectDiagram21) = 2 / 9) ∧
      cbpMatrix ℝ u t 3 2 2 (w3_110, rectDiagram11) (w3_011, rectDiagram22) = 0 := by
  have hsc : stepScale ℝ 3 = 1 / 9 := by rw [stepScale_def]; norm_num
  have hdn_21_11 : partCoverDown rectDiagram21 rectDiagram11 2 :=
    (partCoverDown_iff_partCoverUp _ _ 2).mpr ⟨by decide, partCoverUp_11_21⟩
  have hdn_22_21 : partCoverDown rectDiagram22 rectDiagram21 2 :=
    (partCoverDown_iff_partCoverUp _ _ 2).mpr ⟨by decide, partCoverUp_21_22⟩
  refine ⟨by decide, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ absurd (congrArg Prod.fst h) (by decide)),
      cbpOffDiag_eq, ite_eq_right (by decide), ite_eq_left rfl, hsc, Fin.sum_univ_three]
    (repeat first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)]); ring
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ absurd (congrArg Prod.fst h) (by decide)),
      cbpOffDiag_eq, ite_eq_right (by decide), ite_eq_left rfl, hsc, Fin.sum_univ_three]
    (repeat first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)]); ring
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ absurd (congrArg Prod.fst h) (by decide)),
      cbpOffDiag_eq, ite_eq_right (by decide), ite_eq_left rfl, hsc, Fin.sum_univ_three]
    (repeat first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)]); ring
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ absurd (congrArg Prod.fst h) (by decide)),
      cbpOffDiag_eq, ite_eq_right (by decide), ite_eq_left rfl, hsc, Fin.sum_univ_three]
    (repeat first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)]); ring
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ absurd (congrArg Prod.fst h) (by decide)),
      cbpOffDiag_eq, ite_eq_right (by decide), ite_eq_left rfl, hsc, Fin.sum_univ_three]
    (repeat first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)]); ring
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ absurd (congrArg Prod.fst h) (by decide)),
      cbpOffDiag_eq, ite_eq_right (by decide), ite_eq_left rfl, hsc, Fin.sum_univ_three]
    (repeat first | rw [ite_true_eq (by decide)] | rw [ite_false_eq (by decide)]); ring
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ ne_rectDiagram11_21 (congrArg Prod.snd h)),
      cbpOffDiag_eq, ite_eq_left rfl, ← rrgMatrix_apply_ne ℝ ne_rectDiagram11_21,
      rrgMatrix_apply_of_partCoverUp ℝ partCoverUp_11_21, hsc, partMult_11_one]
    norm_num; ring
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ ne_rectDiagram11_21 (congrArg Prod.snd h).symm),
      cbpOffDiag_eq, ite_eq_left rfl, ← rrgMatrix_apply_ne ℝ ne_rectDiagram11_21.symm,
      rrgMatrix_apply_of_partCoverDown ℝ hdn_21_11, hsc, partMult_21_two]
    norm_num
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ ne_rectDiagram21_22 (congrArg Prod.snd h)),
      cbpOffDiag_eq, ite_eq_left rfl, ← rrgMatrix_apply_ne ℝ ne_rectDiagram21_22,
      rrgMatrix_apply_of_partCoverUp ℝ partCoverUp_21_22, hsc, partMult_21_one]
    norm_num; ring
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ ne_rectDiagram21_22 (congrArg Prod.snd h).symm),
      cbpOffDiag_eq, ite_eq_left rfl, ← rrgMatrix_apply_ne ℝ ne_rectDiagram21_22.symm,
      rrgMatrix_apply_of_partCoverDown ℝ hdn_22_21, hsc, partMult_22_two]
    norm_num
  · rw [cbpMatrix_apply_ne ℝ (fun h ↦ ne_rectDiagram11_22 (congrArg Prod.snd h)),
      cbpOffDiag_eq, ite_eq_right (by decide), ite_eq_right ne_rectDiagram11_22]

/-- State counts $|\chi^{2,2}| = 3$, $|[1, 2]^2| = 4$, and all off-diagonal transition weights of
the restricted random growth model on $\chi^{2,2}$ (`dasep.tex:445–490`, Figure 3 left). -/
theorem figure_3_rrg22 (u : ℝ) (n : ℕ) :
    Fintype.card (RectDiagram 2 2) = 3 ∧
      Fintype.card (UnorderedBoxTuple 2 2) = 4 ∧
      (rrgMatrix ℝ u n 2 2 rectDiagram11 rectDiagram21 = stepScale ℝ n * (2 * u) ∧
        rrgMatrix ℝ u n 2 2 rectDiagram21 rectDiagram11 = stepScale ℝ n ∧
        rrgMatrix ℝ u n 2 2 rectDiagram21 rectDiagram22 = stepScale ℝ n * u ∧
        rrgMatrix ℝ u n 2 2 rectDiagram22 rectDiagram21 = stepScale ℝ n * 2 ∧
        rrgMatrix ℝ u n 2 2 rectDiagram11 rectDiagram22 = 0 ∧
        rrgMatrix ℝ u n 2 2 rectDiagram22 rectDiagram11 = 0) := by
  have hdn_21_11 : partCoverDown rectDiagram21 rectDiagram11 2 :=
    (partCoverDown_iff_partCoverUp _ _ 2).mpr ⟨by decide, partCoverUp_11_21⟩
  have hdn_22_21 : partCoverDown rectDiagram22 rectDiagram21 2 :=
    (partCoverDown_iff_partCoverUp _ _ 2).mpr ⟨by decide, partCoverUp_21_22⟩
  have hno_11_22_up : ∀ i, ¬ partCoverUp rectDiagram11 rectDiagram22 i := fun i h ↦ by
    have := (partMult_of_partCoverUp h).2.2.1
    have hc11 : rectDiagram11.1.card = 2 := by rw [rectDiagram11_def, card_trivialRectDiagram]
    have hc22 : rectDiagram22.1.card = 4 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen rectDiagram22.1 rectDiagram22.2.1.le,
        ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ rectDiagram22.1.rowLen r) 2,
        Fin.sum_univ_two, rowLen_22 0, rowLen_22 1]
    omega
  have hno_11_22_dn : ∀ i, ¬ partCoverDown rectDiagram11 rectDiagram22 i := fun i h ↦ by
    have := (partMult_of_partCoverDown h).2.2.1
    have hc11 : rectDiagram11.1.card = 2 := by rw [rectDiagram11_def, card_trivialRectDiagram]
    have hc22 : rectDiagram22.1.card = 4 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen rectDiagram22.1 rectDiagram22.2.1.le,
        ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ rectDiagram22.1.rowLen r) 2,
        Fin.sum_univ_two, rowLen_22 0, rowLen_22 1]
    omega
  have hno_22_11_up : ∀ i, ¬ partCoverUp rectDiagram22 rectDiagram11 i := fun i h ↦ by
    have := (partMult_of_partCoverUp h).2.2.1
    have hc11 : rectDiagram11.1.card = 2 := by rw [rectDiagram11_def, card_trivialRectDiagram]
    have hc22 : rectDiagram22.1.card = 4 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen rectDiagram22.1 rectDiagram22.2.1.le,
        ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ rectDiagram22.1.rowLen r) 2,
        Fin.sum_univ_two, rowLen_22 0, rowLen_22 1]
    omega
  have hno_22_11_dn : ∀ i, ¬ partCoverDown rectDiagram22 rectDiagram11 i := fun i h ↦ by
    have := (partMult_of_partCoverDown h).2.2.1
    have hc11 : rectDiagram11.1.card = 2 := by rw [rectDiagram11_def, card_trivialRectDiagram]
    have hc22 : rectDiagram22.1.card = 4 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen rectDiagram22.1 rectDiagram22.2.1.le,
        ← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ rectDiagram22.1.rowLen r) 2,
        Fin.sum_univ_two, rowLen_22 0, rowLen_22 1]
    omega
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rrgMatrix_apply_of_partCoverUp ℝ partCoverUp_11_21, partMult_11_one]; norm_num
  · rw [rrgMatrix_apply_of_partCoverDown ℝ hdn_21_11, partMult_21_two]; norm_num
  · rw [rrgMatrix_apply_of_partCoverUp ℝ partCoverUp_21_22, partMult_21_one]; norm_num
  · rw [rrgMatrix_apply_of_partCoverDown ℝ hdn_22_21, partMult_22_two]; norm_num
  · exact rrgMatrix_apply_of_not_cover ℝ ne_rectDiagram11_22 hno_11_22_up hno_11_22_dn
  · exact rrgMatrix_apply_of_not_cover ℝ ne_rectDiagram11_22.symm hno_22_11_up hno_22_11_dn

end ConcreteVerifications

end Papers.arxiv_2312_09427
