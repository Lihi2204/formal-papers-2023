module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingtian Liu, Élie Awwad, Yves Jaouën,
   "Multi-dimensional Energy Limitation in Sphere Shaping for Nonlinear Interference Noise
   Mitigation", arXiv:2311.17726 (v1), https://arxiv.org/abs/2311.17726v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SphereShaping.Basic
public import PaperLib.InformationTheory.Coding.SphereShaping.Dispersion
public import Papers.arxiv_2311_17726.Constellation
public import Papers.arxiv_2311_17726.FourDimESS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section II Toy Example, Full Figure 1 Trellis, and Boundary Erratum

Formalizes the concrete $N = 8$, $64$-QAM (`E_{\mathrm{max}} = 48`) running example, complete
$4\mathrm{D}$-band-limited trellis path counts, $7$-bit dyadic encoder, and Section II boundary
discrepancy from Jingtian Liu, Élie Awwad, and Yves Jaouën, *Multi-dimensional Energy Limitation
in Sphere Shaping for Nonlinear Interference Noise Mitigation* (`arXiv:2311.17726v1`, Section II
and Figure 1), proved under standard Lean axioms:

1. **Block-length $N = 8$ toy sequences (`toySeqYellow` vs. `toySeqGreen`)**:
   * Both `toySeqYellow = (3, 3, 3, 3, 1, 1, 1, 1)` and `toySeqGreen = (1, 3, 1, 3, 1, 3, 1, 3)`
     take values in `qam64Alphabet = {1, 3, 5, 7}` and are related by coordinate permutation
     `toySeqWitnessPerm` (`toySeqYellow_comp_perm_eq_toySeqGreen`), so they share identical
     $1\mathrm{D}$ average energy (`5`), mean amplitude (`2`), $2$nd and $4$th central amplitude
     moments (`1` and `1`), and $1\mathrm{D}$ energy variance (`16`)
     (`toySeq_same_1D_statistics`).
   * Across all sign assignments $\sigma : \mathrm{Fin}\; 8 \to \mathrm{Bool}$, `toySeqYellow` has
     $4\mathrm{D}$ slot energies `36` and `4` (accumulated energies `36, 40`, temporal jump `32`,
     $2$-slot empirical variance `256`, and EDI `64 / 5`, `toySeqYellow_4D_energies`), whereas
     `toySeqGreen` has constant $4\mathrm{D}$ slot energy `20` (accumulated energies `20, 40`,
     temporal jump `0`, variance `0`, and EDI `0`, `toySeqGreen_4D_energies`).
2. **Full Figure 1 (`4D-BL-ESS.pdf`) trellis (`fig1Codebook`, `fig1Trellis`)**:
   * Exact verification of all $45$ displayed trellis nodes `T_n^e / e` (`e = n + 8L`) across
     columns `n ∈ {0, ..., 8}` and rows `L ∈ {0, ..., 5}` (`fig1_trellis_col0_to_col4`,
     `fig1_trellis_col5_to_col8`, `fig1_trellis_all_nodes`, `fig1_trellis_root_card`),
     codebook separation (`toySeqGreen_mem_fig1Codebook`, `toySeqYellow_not_mem_fig1Codebook`),
     and $7$-bit dyadic distribution matching `fig1DyadicEncoder : Fin 128 ↪ fig1Codebook`
     (`2 ^ 7 ≤ 249`).
3. **Section II (line 90) vs. Figure 1 boundary discrepancy and sharp repair**:
   * `erratumCounterexampleSeq = (5, 1, 1, 1, 1, 1, 1, 3)` satisfies the literal prose bound
     `4 + 28(i - 1) ≤ E_{4D,i} ≤ 28 + 28(i - 1)` (`literalTextCodebook`, cardinality `337`),
     yet violates Figure 1's upper bound `20 + 28(i - 1)` (`fig1Codebook`, cardinality `249`)
     at `i = 1` where `E_{4D,1} = 28 > 20` (`erratumCounterexampleSeq_mem_literalTextCodebook`,
     `erratumCounterexampleSeq_not_mem_fig1Codebook`, `literalTextCodebook_card_ne_fig1Codebook`).
   * Replacing `≤ 28 + 28(i - 1)` by strict `< 28 + 28(i - 1)` alongside `E_{\mathrm{max}} = 48`
     (`strictUpperTextCodebook`) recovers `fig1Codebook` identically with cardinality `249`
     (`strictUpperTextCodebook_eq_fig1Codebook`).

## Main declarations

* `Papers.arxiv_2311_17726.toySeqYellow`, `Papers.arxiv_2311_17726.toySeqGreen`,
  `Papers.arxiv_2311_17726.toySeqYellow_mem_qam64Alphabet`,
  `Papers.arxiv_2311_17726.toySeqGreen_mem_qam64Alphabet`,
  `Papers.arxiv_2311_17726.toySeqWitnessPerm`,
  `Papers.arxiv_2311_17726.toySeqYellow_comp_perm_eq_toySeqGreen`,
  `Papers.arxiv_2311_17726.toySeq_same_1D_statistics`,
  `Papers.arxiv_2311_17726.toySeqYellow_4D_energies`,
  `Papers.arxiv_2311_17726.toySeqGreen_4D_energies`.
* `Papers.arxiv_2311_17726.fig1Codebook`, `Papers.arxiv_2311_17726.fig1Trellis`,
  `Papers.arxiv_2311_17726.fig1_trellis_root_card`,
  `Papers.arxiv_2311_17726.fig1_trellis_col0_to_col4`,
  `Papers.arxiv_2311_17726.fig1_trellis_col5_to_col8`,
  `Papers.arxiv_2311_17726.fig1_trellis_all_nodes`,
  `Papers.arxiv_2311_17726.toySeqGreen_mem_fig1Codebook`,
  `Papers.arxiv_2311_17726.toySeqYellow_not_mem_fig1Codebook`,
  `Papers.arxiv_2311_17726.fig1DyadicEncoder`.
* `Papers.arxiv_2311_17726.literalTextCodebook`,
  `Papers.arxiv_2311_17726.erratumCounterexampleSeq`,
  `Papers.arxiv_2311_17726.erratumCounterexampleSeq_mem_literalTextCodebook`,
  `Papers.arxiv_2311_17726.erratumCounterexampleSeq_not_mem_fig1Codebook`,
  `Papers.arxiv_2311_17726.literalTextCodebook_card_ne_fig1Codebook`,
  `Papers.arxiv_2311_17726.strictUpperTextCodebook`,
  `Papers.arxiv_2311_17726.strictUpperTextCodebook_eq_fig1Codebook`.

## Source correspondence

* `ACP23.tex`, Section II (`\section{Principle}`):
  * Block-length $N = 8$ toy example comparing `(3, 3, 3, 3, 1, 1, 1, 1)` (yellow) and
    `(1, 3, 1, 3, 1, 3, 1, 3)` (green): `toySeqYellow`, `toySeqGreen`, `toySeqWitnessPerm`,
    `toySeq_same_1D_statistics`, `toySeqYellow_4D_energies`, `toySeqGreen_4D_energies`.
  * Figure 1 (`4D-BL-ESS.pdf`, `64`-QAM, `N = 8`, `E_{\mathrm{max}} = 48`) trellis diagram and
    path counts `T_n^e / e` (`e = n + 8L`): `fig1Codebook`, `fig1Trellis`,
    `fig1_trellis_root_card`, `fig1_trellis_col0_to_col4`, `fig1_trellis_col5_to_col8`,
    `fig1_trellis_all_nodes`, `toySeqGreen_mem_fig1Codebook`,
    `toySeqYellow_not_mem_fig1Codebook`, `fig1DyadicEncoder`.
  * Section II (line 90) upper-bound discrepancy (`28 + 28(i - 1)` in prose vs. `20 + 28(i - 1)`
    in Figure 1) and strict-inequality repair: `literalTextCodebook`,
    `erratumCounterexampleSeq`, `erratumCounterexampleSeq_mem_literalTextCodebook`,
    `erratumCounterexampleSeq_not_mem_fig1Codebook`, `literalTextCodebook_card_ne_fig1Codebook`,
    `strictUpperTextCodebook`, `strictUpperTextCodebook_eq_fig1Codebook`.

## Formalization Notes

* In `arXiv:2311.17726v1` (`ACP23.tex`, Section II, line 90), the
  running `64`-QAM trellis example (`N = 8`, `E_{\mathrm{max}} = 48`) states the 4D accumulated
  energy constraint as `4 + 28(i - 1) ≤ E_{4D,i} ≤ 28 + 28(i - 1)` (`literalTextCodebook`,
  cardinality `337`), which admits `erratumCounterexampleSeq = (5, 1, 1, 1, 1, 1, 1, 3)`
  (`E_{4D,1} = 28`, `E_{4D,2} = 40`). By contrast, Figure 1 (`4D-BL-ESS.pdf`) prunes state
  `(n = 4, e = 28)` (`0/28`) and yields `T_0^0 = 249` (`fig1Codebook`), corresponding to
  `4 + 28(i - 1) ≤ E_{4D,i} ≤ 20 + 28(i - 1)`, or equivalently replacing the upper bound with
  the strict inequality `E_{4D,i} < 28 + 28(i - 1)` alongside `E_{\mathrm{max}} = 48`
  (`strictUpperTextCodebook_eq_fig1Codebook`).
-/

@[expose] public section

namespace Papers.arxiv_2311_17726

open PaperLib.InformationTheory

/-! ### 1. Section II Block-Length `N = 8` Toy Example (`toySeqYellow` vs. `toySeqGreen`) -/

section ToyExample

/-- Clustered block-length `8` amplitude sequence `(3, 3, 3, 3, 1, 1, 1, 1)` highlighted in
yellow in the trellis diagram. -/
def toySeqYellow : Fin 8 → ℕ :=
  ![3, 3, 3, 3, 1, 1, 1, 1]

/-- Definitional unfolding of `toySeqYellow`. -/
theorem toySeqYellow_def : toySeqYellow = ![3, 3, 3, 3, 1, 1, 1, 1] :=
  rfl

/-- Alternating block-length `8` amplitude sequence `(1, 3, 1, 3, 1, 3, 1, 3)` highlighted in
green in the trellis diagram. -/
def toySeqGreen : Fin 8 → ℕ :=
  ![1, 3, 1, 3, 1, 3, 1, 3]

/-- Definitional unfolding of `toySeqGreen`. -/
theorem toySeqGreen_def : toySeqGreen = ![1, 3, 1, 3, 1, 3, 1, 3] :=
  rfl

/-- Every coordinate of `toySeqYellow` lies in the unipolar $64$-QAM amplitude alphabet
`qam64Alphabet = {1, 3, 5, 7}`. -/
theorem toySeqYellow_mem_qam64Alphabet : ∀ k : Fin 8, toySeqYellow k ∈ qam64Alphabet := by
  intro k
  rw [mem_qam64Alphabet_iff]
  fin_cases k <;> decide

/-- Every coordinate of `toySeqGreen` lies in the unipolar $64$-QAM amplitude alphabet
`qam64Alphabet = {1, 3, 5, 7}`. -/
theorem toySeqGreen_mem_qam64Alphabet : ∀ k : Fin 8, toySeqGreen k ∈ qam64Alphabet := by
  intro k
  rw [mem_qam64Alphabet_iff]
  fin_cases k <;> decide

/-- Explicit coordinate permutation on `Fin 8` mapping `toySeqYellow` to `toySeqGreen`. -/
def toySeqWitnessPerm : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 5 * Equiv.swap 2 7

/-- Definitional unfolding of `toySeqWitnessPerm`. -/
theorem toySeqWitnessPerm_def :
    toySeqWitnessPerm = Equiv.swap 0 5 * Equiv.swap 2 7 :=
  rfl

/-- Permuting `toySeqYellow` by `toySeqWitnessPerm` produces `toySeqGreen`. -/
theorem toySeqYellow_comp_perm_eq_toySeqGreen :
    toySeqYellow ∘ toySeqWitnessPerm = toySeqGreen := by
  ext i
  fin_cases i <;> decide

/-- **Identical $1\mathrm{D}$ empirical statistics of `toySeqYellow` and `toySeqGreen`**:
both sequences have identical $1\mathrm{D}$ average symbol energy (`5`), $1\mathrm{D}$ mean
amplitude (`2`), $2$nd central amplitude moment (`1`), $4$th central amplitude moment (`1`), and
$1\mathrm{D}$ symbol-energy variance (`16`). -/
theorem toySeq_same_1D_statistics :
    (SphereShaping.seqAvgEnergy toySeqYellow =
        SphereShaping.seqAvgEnergy toySeqGreen ∧
      SphereShaping.seqAvgEnergy toySeqYellow = 5) ∧
    (SphereShaping.seqMeanAmplitude toySeqYellow =
        SphereShaping.seqMeanAmplitude toySeqGreen ∧
      SphereShaping.seqMeanAmplitude toySeqYellow = 2) ∧
    (SphereShaping.seqAmplitudeCentralMoment toySeqYellow 2 =
        SphereShaping.seqAmplitudeCentralMoment toySeqGreen 2 ∧
      SphereShaping.seqAmplitudeCentralMoment toySeqYellow 2 = 1) ∧
    (SphereShaping.seqAmplitudeCentralMoment toySeqYellow 4 =
        SphereShaping.seqAmplitudeCentralMoment toySeqGreen 4 ∧
      SphereShaping.seqAmplitudeCentralMoment toySeqYellow 4 = 1) ∧
    (SphereShaping.seqEnergyVariance toySeqYellow =
        SphereShaping.seqEnergyVariance toySeqGreen ∧
      SphereShaping.seqEnergyVariance toySeqYellow = 16) := by
  have hAvgEq :
      SphereShaping.seqAvgEnergy toySeqYellow =
        SphereShaping.seqAvgEnergy toySeqGreen := by
    rw [← toySeqYellow_comp_perm_eq_toySeqGreen, SphereShaping.seqAvgEnergy_comp_perm]
  have hMeanEq :
      SphereShaping.seqMeanAmplitude toySeqYellow =
        SphereShaping.seqMeanAmplitude toySeqGreen := by
    rw [← toySeqYellow_comp_perm_eq_toySeqGreen, SphereShaping.seqMeanAmplitude_comp_perm]
  have hMom2Eq :
      SphereShaping.seqAmplitudeCentralMoment toySeqYellow 2 =
        SphereShaping.seqAmplitudeCentralMoment toySeqGreen 2 := by
    rw [← toySeqYellow_comp_perm_eq_toySeqGreen,
      SphereShaping.seqAmplitudeCentralMoment_comp_perm]
  have hMom4Eq :
      SphereShaping.seqAmplitudeCentralMoment toySeqYellow 4 =
        SphereShaping.seqAmplitudeCentralMoment toySeqGreen 4 := by
    rw [← toySeqYellow_comp_perm_eq_toySeqGreen,
      SphereShaping.seqAmplitudeCentralMoment_comp_perm]
  have hVarEq :
      SphereShaping.seqEnergyVariance toySeqYellow =
        SphereShaping.seqEnergyVariance toySeqGreen := by
    rw [← toySeqYellow_comp_perm_eq_toySeqGreen, SphereShaping.seqEnergyVariance_comp_perm]
  have hAvgVal : SphereShaping.seqAvgEnergy toySeqYellow = 5 := by
    rw [SphereShaping.seqAvgEnergy_def, Fin.sum_univ_eight]
    norm_num [toySeqYellow_def]
  have hMeanVal : SphereShaping.seqMeanAmplitude toySeqYellow = 2 := by
    rw [SphereShaping.seqMeanAmplitude_def, Fin.sum_univ_eight]
    norm_num [toySeqYellow_def]
  have hMom2Val : SphereShaping.seqAmplitudeCentralMoment toySeqYellow 2 = 1 := by
    rw [SphereShaping.seqAmplitudeCentralMoment_def, hMeanVal, Fin.sum_univ_eight]
    norm_num [toySeqYellow_def]
  have hMom4Val : SphereShaping.seqAmplitudeCentralMoment toySeqYellow 4 = 1 := by
    rw [SphereShaping.seqAmplitudeCentralMoment_def, hMeanVal, Fin.sum_univ_eight]
    norm_num [toySeqYellow_def]
  have hVarVal : SphereShaping.seqEnergyVariance toySeqYellow = 16 := by
    rw [SphereShaping.seqEnergyVariance_def, hAvgVal, Fin.sum_univ_eight]
    norm_num [toySeqYellow_def]
  exact ⟨⟨hAvgEq, hAvgVal⟩, ⟨hMeanEq, hMeanVal⟩, ⟨hMom2Eq, hMom2Val⟩,
    ⟨hMom4Eq, hMom4Val⟩, ⟨hVarEq, hVarVal⟩⟩

/-- Exact $4\mathrm{D}$ slot energies (`36` and `4`) of `toySeqYellow`. -/
@[simp]
theorem slot4DEnergy_toySeqYellow :
    slot4DEnergy (m := 2) toySeqYellow 0 = 36 ∧
    slot4DEnergy (m := 2) toySeqYellow 1 = 4 := by
  rw [slot4DEnergy_def, slot4DEnergy_def, SphereShaping.finSlotEnergy_def,
    SphereShaping.finSlotEnergy_def]
  decide

/-- Exact $4\mathrm{D}$ slot energies (`20` and `20`) of `toySeqGreen`. -/
@[simp]
theorem slot4DEnergy_toySeqGreen :
    slot4DEnergy (m := 2) toySeqGreen 0 = 20 ∧
    slot4DEnergy (m := 2) toySeqGreen 1 = 20 := by
  rw [slot4DEnergy_def, slot4DEnergy_def, SphereShaping.finSlotEnergy_def,
    SphereShaping.finSlotEnergy_def]
  decide

/-- **$4\mathrm{D}$ symbol energies, temporal jump, variance, and EDI of `toySeqYellow`**:
for any sign sequence `σ : Fin 8 → Bool`, `toySeqYellow` produces $4\mathrm{D}$ PDM symbol
energies `36` and `4`, accumulated $4\mathrm{D}$ energies `36` and `40`, temporal energy jump
`36 - 4 = 32`, $2$-slot empirical variance `256`, and Energy Dispersion Index `64 / 5`. -/
theorem toySeqYellow_4D_energies :
    (∀ σ : Fin 8 → Bool,
      ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 0‖ ^ 2 = 36 ∧
      ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 1‖ ^ 2 = 4 ∧
      ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 0‖ ^ 2 -
        ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 1‖ ^ 2 = 32) ∧
    accum4DEnergy (m := 2) toySeqYellow 1 = 36 ∧
    accum4DEnergy (m := 2) toySeqYellow 2 = 40 ∧
    slot4DEnergy (m := 2) toySeqYellow 0 - slot4DEnergy (m := 2) toySeqYellow 1 = 32 ∧
    SphereShaping.finsetVariance (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
      (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqYellow j : ℝ)) = 256 ∧
    SphereShaping.finsetDispersionIndex (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
      (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqYellow j : ℝ)) = 64 / 5 := by
  obtain ⟨hs0, hs1⟩ := slot4DEnergy_toySeqYellow
  have hslot_real0 : (slot4DEnergy (m := 2) toySeqYellow 0 : ℝ) = 36 := by exact_mod_cast hs0
  have hslot_real1 : (slot4DEnergy (m := 2) toySeqYellow 1 : ℝ) = 4 := by exact_mod_cast hs1
  have hpdms : ∀ σ : Fin 8 → Bool,
      ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 0‖ ^ 2 = 36 ∧
      ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 1‖ ^ 2 = 4 ∧
      ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 0‖ ^ 2 -
        ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 1‖ ^ 2 = 32 := by
    intro σ
    have h0 : ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 0‖ ^ 2 = 36 := by
      rw [normSq_pdm4DSymbolBlock_eq_finSlotEnergy, ← slot4DEnergy_def, hslot_real0]
    have h1 : ‖pdm4DSymbolBlock (m := 2) σ toySeqYellow 1‖ ^ 2 = 4 := by
      rw [normSq_pdm4DSymbolBlock_eq_finSlotEnergy, ← slot4DEnergy_def, hslot_real1]
    exact ⟨h0, h1, by linarith⟩
  have ha1 : accum4DEnergy (m := 2) toySeqYellow 1 = 36 := by
    rw [accum4DEnergy_def]
    decide
  have ha2 : accum4DEnergy (m := 2) toySeqYellow 2 = 40 := by
    rw [accum4DEnergy_def]
    decide
  have hjmp : slot4DEnergy (m := 2) toySeqYellow 0 - slot4DEnergy (m := 2) toySeqYellow 1 = 32 := by
    omega
  have hExp :
      SphereShaping.finsetExpectation (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
        (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqYellow j : ℝ)) = 20 := by
    rw [SphereShaping.finsetExpectation_def, Fin.sum_univ_two, hslot_real0, hslot_real1]
    norm_num
  have hVar :
      SphereShaping.finsetVariance (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
        (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqYellow j : ℝ)) = 256 := by
    rw [SphereShaping.finsetVariance_def, hExp, Fin.sum_univ_two, hslot_real0, hslot_real1]
    norm_num
  have hEdi :
      SphereShaping.finsetDispersionIndex (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
        (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqYellow j : ℝ)) = 64 / 5 := by
    rw [SphereShaping.finsetDispersionIndex_def, hVar, hExp]
    norm_num
  exact ⟨hpdms, ha1, ha2, hjmp, hVar, hEdi⟩

/-- **$4\mathrm{D}$ symbol energies, temporal jump, variance, and EDI of `toySeqGreen`**:
for any sign sequence `σ : Fin 8 → Bool`, `toySeqGreen` produces constant $4\mathrm{D}$ PDM symbol
energy `20` across both slots, accumulated $4\mathrm{D}$ energies `20` and `40`, zero temporal
jump (`0`), zero $2$-slot empirical variance (`0`), and zero Energy Dispersion Index (`0`). -/
theorem toySeqGreen_4D_energies :
    (∀ σ : Fin 8 → Bool,
      ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 0‖ ^ 2 = 20 ∧
      ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 1‖ ^ 2 = 20 ∧
      ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 0‖ ^ 2 -
        ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 1‖ ^ 2 = 0) ∧
    accum4DEnergy (m := 2) toySeqGreen 1 = 20 ∧
    accum4DEnergy (m := 2) toySeqGreen 2 = 40 ∧
    slot4DEnergy (m := 2) toySeqGreen 0 - slot4DEnergy (m := 2) toySeqGreen 1 = 0 ∧
    SphereShaping.finsetVariance (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
      (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqGreen j : ℝ)) = 0 ∧
    SphereShaping.finsetDispersionIndex (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
      (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqGreen j : ℝ)) = 0 := by
  obtain ⟨hs0, hs1⟩ := slot4DEnergy_toySeqGreen
  have hslot_real0 : (slot4DEnergy (m := 2) toySeqGreen 0 : ℝ) = 20 := by exact_mod_cast hs0
  have hslot_real1 : (slot4DEnergy (m := 2) toySeqGreen 1 : ℝ) = 20 := by exact_mod_cast hs1
  have hpdms : ∀ σ : Fin 8 → Bool,
      ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 0‖ ^ 2 = 20 ∧
      ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 1‖ ^ 2 = 20 ∧
      ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 0‖ ^ 2 -
        ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 1‖ ^ 2 = 0 := by
    intro σ
    have h0 : ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 0‖ ^ 2 = 20 := by
      rw [normSq_pdm4DSymbolBlock_eq_finSlotEnergy, ← slot4DEnergy_def, hslot_real0]
    have h1 : ‖pdm4DSymbolBlock (m := 2) σ toySeqGreen 1‖ ^ 2 = 20 := by
      rw [normSq_pdm4DSymbolBlock_eq_finSlotEnergy, ← slot4DEnergy_def, hslot_real1]
    exact ⟨h0, h1, by linarith⟩
  have ha1 : accum4DEnergy (m := 2) toySeqGreen 1 = 20 := by
    rw [accum4DEnergy_def]
    decide
  have ha2 : accum4DEnergy (m := 2) toySeqGreen 2 = 40 := by
    rw [accum4DEnergy_def]
    decide
  have hjmp : slot4DEnergy (m := 2) toySeqGreen 0 - slot4DEnergy (m := 2) toySeqGreen 1 = 0 := by
    omega
  have hExp :
      SphereShaping.finsetExpectation (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
        (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqGreen j : ℝ)) = 20 := by
    rw [SphereShaping.finsetExpectation_def, Fin.sum_univ_two, hslot_real0, hslot_real1]
    norm_num
  have hVar :
      SphereShaping.finsetVariance (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
        (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqGreen j : ℝ)) = 0 := by
    rw [SphereShaping.finsetVariance_def, hExp, Fin.sum_univ_two, hslot_real0, hslot_real1]
    norm_num
  have hEdi :
      SphereShaping.finsetDispersionIndex (Finset.univ : Finset (Fin 2)) (fun _ ↦ 1 / 2)
        (fun j : Fin 2 ↦ (slot4DEnergy (m := 2) toySeqGreen j : ℝ)) = 0 := by
    rw [SphereShaping.finsetDispersionIndex_def, hVar, zero_div]
  exact ⟨hpdms, ha1, ha2, hjmp, hVar, hEdi⟩

end ToyExample

/-! ### 2. Full $64$-QAM $4\mathrm{D}$-Band-Limited Trellis (`N = 8`, `Emax = 48`) -/

section FigureOneTrellis

/-- The $64$-QAM (`K = 4`), block-length `8` (`m = 2`), `Emax = 48` $4\mathrm{D}$-band-limited
sphere shaping codebook `fourDimBLCodebook 4 2 48 (-24) (-8) 28 28` corresponding to the
$1$-based slot-boundary energy band `4 + 28(i - 1) ≤ E_{4D,i} ≤ 20 + 28(i - 1)`. -/
def fig1Codebook : Finset (Fin 8 → ℕ) :=
  fourDimBLCodebook 4 2 48 (-24) (-8) 28 28

/-- Definitional unfolding of `fig1Codebook`. -/
theorem fig1Codebook_def :
    fig1Codebook = fourDimBLCodebook 4 2 48 (-24) (-8) 28 28 :=
  rfl

/-- Exact membership characterization of `fig1Codebook` in $1$-based slot-boundary form. -/
@[simp, grind =]
theorem mem_fig1Codebook_iff (w : Fin 8 → ℕ) :
    w ∈ fig1Codebook ↔
      (∀ r : Fin 8, w r ∈ qam64Alphabet) ∧
        accum4DEnergy (m := 2) w 2 ≤ 48 ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
          (4 : ℤ) + ((i - 1 : ℕ) : ℤ) * 28 ≤ (accum4DEnergy (m := 2) w i : ℤ) ∧
            (accum4DEnergy (m := 2) w i : ℤ) ≤
              min ((20 : ℤ) + ((i - 1 : ℕ) : ℤ) * 28) 48 := by
  rw [fig1Codebook_def, mem_fourDimBLCodebook_iff, qam64Alphabet_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₃_congr fun i hi1 _ ↦ ?_
  have hi_cast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  rw [hi_cast]
  omega

/-- Backward dynamic-programming trellis path count `T_n^e` at trellis column `n` and energy row
`L` (`e = n + 8 * L`) for `fig1Codebook`. -/
def fig1Trellis (n L : ℕ) : ℕ :=
  fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 n (n + 8 * L)

/-- Definitional unfolding of `fig1Trellis`. -/
theorem fig1Trellis_def (n L : ℕ) :
    fig1Trellis n L =
      fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 n (n + 8 * L) :=
  rfl

private def toyTrellisCountEval (A : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (N : ℕ) :
    ℕ → ℕ → ℕ
  | 0, e => if P N e then 1 else 0
  | rem + 1, e =>
    if P (N - (rem + 1)) e then ∑ a ∈ A, toyTrellisCountEval A P N rem (e + a ^ 2) else 0

private lemma toyTrellisCountAux_eq_eval (A : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (N : ℕ) : ∀ rem e, SphereShaping.trellisCountAux A P N rem e = toyTrellisCountEval A P N rem e
  | 0, e => by rw [SphereShaping.trellisCountAux_zero]; rfl
  | rem + 1, e => by
    rw [SphereShaping.trellisCountAux_succ]
    simp only [toyTrellisCountEval, toyTrellisCountAux_eq_eval A P N rem]

private lemma fig1Trellis_eq_eval (n L : ℕ) :
    fig1Trellis n L =
      if n ≤ 8 then
        toyTrellisCountEval {1, 3, 5, 7} (fourDimBLPredicate 2 48 (-24) (-8) 28 28) 8
          (8 - n) (n + 8 * L)
      else 0 := by
  rw [fig1Trellis_def, fourDimBLTrellisCount_def, SphereShaping.trellisCount_def,
    SphereShaping.oddAmplitudeAlphabet_four]
  simp only [show 4 * 2 = 8 from rfl, toyTrellisCountAux_eq_eval]

/-- Verification of every trellis state count `T_n^e` (`e = n + 8 * L`) across columns
`n ∈ {0, 1, 2, 3, 4}` of the $64$-QAM (`N = 8`, `Emax = 48`) $4\mathrm{D}$-band-limited trellis. -/
theorem fig1_trellis_col0_to_col4 :
    fig1Trellis 0 0 = 249 ∧
    (fig1Trellis 1 0 = 168 ∧ fig1Trellis 1 1 = 81 ∧ fig1Trellis 1 3 = 0) ∧
    (fig1Trellis 2 0 = 105 ∧ fig1Trellis 2 1 = 63 ∧ fig1Trellis 2 2 = 18 ∧
      fig1Trellis 2 3 = 0 ∧ fig1Trellis 2 4 = 0) ∧
    (fig1Trellis 3 0 = 60 ∧ fig1Trellis 3 1 = 45 ∧ fig1Trellis 3 2 = 18 ∧
      fig1Trellis 3 3 = 0 ∧ fig1Trellis 3 4 = 0 ∧ fig1Trellis 3 5 = 0) ∧
    (fig1Trellis 4 0 = 33 ∧ fig1Trellis 4 1 = 27 ∧ fig1Trellis 4 2 = 18 ∧
      fig1Trellis 4 3 = 0 ∧ fig1Trellis 4 4 = 0 ∧ fig1Trellis 4 5 = 0) := by
  simp only [fig1Trellis_eq_eval]
  decide

/-- Verification of every trellis state count `T_n^e` (`e = n + 8 * L`) across columns
`n ∈ {5, 6, 7, 8}` of the $64$-QAM (`N = 8`, `Emax = 48`) $4\mathrm{D}$-band-limited trellis. -/
theorem fig1_trellis_col5_to_col8 :
    (fig1Trellis 5 0 = 13 ∧ fig1Trellis 5 1 = 13 ∧ fig1Trellis 5 2 = 10 ∧
      fig1Trellis 5 3 = 7 ∧ fig1Trellis 5 4 = 4 ∧ fig1Trellis 5 5 = 1) ∧
    (fig1Trellis 6 0 = 4 ∧ fig1Trellis 6 1 = 5 ∧ fig1Trellis 6 2 = 5 ∧
      fig1Trellis 6 3 = 4 ∧ fig1Trellis 6 4 = 3 ∧ fig1Trellis 6 5 = 1) ∧
    (fig1Trellis 7 0 = 1 ∧ fig1Trellis 7 1 = 1 ∧ fig1Trellis 7 2 = 2 ∧
      fig1Trellis 7 3 = 2 ∧ fig1Trellis 7 4 = 2 ∧ fig1Trellis 7 5 = 1) ∧
    (fig1Trellis 8 0 = 0 ∧ fig1Trellis 8 1 = 0 ∧ fig1Trellis 8 2 = 0 ∧
      fig1Trellis 8 3 = 1 ∧ fig1Trellis 8 4 = 1 ∧ fig1Trellis 8 5 = 1) := by
  simp only [fig1Trellis_eq_eval]
  decide

/-- Combined verification of all $45$ displayed trellis nodes across columns `n ∈ {0, ..., 8}`
and rows `L ∈ {0, ..., 5}` of the $64$-QAM (`N = 8`, `Emax = 48`) $4\mathrm{D}$-band-limited
trellis. -/
theorem fig1_trellis_all_nodes :
    (fig1Trellis 0 0 = 249 ∧
      (fig1Trellis 1 0 = 168 ∧ fig1Trellis 1 1 = 81 ∧ fig1Trellis 1 3 = 0) ∧
      (fig1Trellis 2 0 = 105 ∧ fig1Trellis 2 1 = 63 ∧ fig1Trellis 2 2 = 18 ∧
        fig1Trellis 2 3 = 0 ∧ fig1Trellis 2 4 = 0) ∧
      (fig1Trellis 3 0 = 60 ∧ fig1Trellis 3 1 = 45 ∧ fig1Trellis 3 2 = 18 ∧
        fig1Trellis 3 3 = 0 ∧ fig1Trellis 3 4 = 0 ∧ fig1Trellis 3 5 = 0) ∧
      (fig1Trellis 4 0 = 33 ∧ fig1Trellis 4 1 = 27 ∧ fig1Trellis 4 2 = 18 ∧
        fig1Trellis 4 3 = 0 ∧ fig1Trellis 4 4 = 0 ∧ fig1Trellis 4 5 = 0)) ∧
    ((fig1Trellis 5 0 = 13 ∧ fig1Trellis 5 1 = 13 ∧ fig1Trellis 5 2 = 10 ∧
        fig1Trellis 5 3 = 7 ∧ fig1Trellis 5 4 = 4 ∧ fig1Trellis 5 5 = 1) ∧
      (fig1Trellis 6 0 = 4 ∧ fig1Trellis 6 1 = 5 ∧ fig1Trellis 6 2 = 5 ∧
        fig1Trellis 6 3 = 4 ∧ fig1Trellis 6 4 = 3 ∧ fig1Trellis 6 5 = 1) ∧
      (fig1Trellis 7 0 = 1 ∧ fig1Trellis 7 1 = 1 ∧ fig1Trellis 7 2 = 2 ∧
        fig1Trellis 7 3 = 2 ∧ fig1Trellis 7 4 = 2 ∧ fig1Trellis 7 5 = 1) ∧
      (fig1Trellis 8 0 = 0 ∧ fig1Trellis 8 1 = 0 ∧ fig1Trellis 8 2 = 0 ∧
        fig1Trellis 8 3 = 1 ∧ fig1Trellis 8 4 = 1 ∧ fig1Trellis 8 5 = 1)) :=
  ⟨fig1_trellis_col0_to_col4, fig1_trellis_col5_to_col8⟩

/-- Root trellis count `T_0^0 = 249` equals the cardinality of `fig1Codebook`. -/
theorem fig1_trellis_root_card :
    fig1Trellis 0 0 = 249 ∧ fig1Codebook.card = 249 := by
  have hroot : fig1Trellis 0 0 = 249 := fig1_trellis_col0_to_col4.1
  have hcard : fig1Codebook.card = 249 := by
    rw [fig1Codebook_def, ← fourDimBLTrellisCount_zero_zero_eq_card]
    simpa [fig1Trellis_def] using hroot
  exact ⟨hroot, hcard⟩

/-- The alternating sequence `toySeqGreen = (1, 3, 1, 3, 1, 3, 1, 3)` belongs to `fig1Codebook`. -/
theorem toySeqGreen_mem_fig1Codebook : toySeqGreen ∈ fig1Codebook := by
  rw [mem_fig1Codebook_iff]
  refine ⟨toySeqGreen_mem_qam64Alphabet, ?_, fun i hi1 him ↦ ?_⟩
  · rw [accum4DEnergy_def]
    decide
  · interval_cases i
    · rw [accum4DEnergy_def]
      decide
    · rw [accum4DEnergy_def]
      decide

/-- The clustered sequence `toySeqYellow = (3, 3, 3, 3, 1, 1, 1, 1)` is excluded from
`fig1Codebook` because its first $4\mathrm{D}$ slot energy is `36 > 20`. -/
theorem toySeqYellow_not_mem_fig1Codebook : toySeqYellow ∉ fig1Codebook := by
  intro hmem
  have h1 := ((mem_fig1Codebook_iff toySeqYellow).mp hmem).2.2 1 (by decide) (by decide)
  have hval : accum4DEnergy (m := 2) toySeqYellow 1 = 36 := by
    rw [accum4DEnergy_def]
    decide
  omega

/-- Dyadic rate bound `2 ^ 7 ≤ T_0^0 = 249` for the $64$-QAM (`N = 8`, `Emax = 48`) trellis. -/
theorem fig1_dyadic_bound :
    2 ^ 7 ≤ fourDimBLTrellisCount 4 2 48 (-24) (-8) 28 28 0 0 := by
  rw [← fig1Trellis_def 0 0, fig1_trellis_root_card.1]
  decide

/-- Fixed-rate $7$-bit dyadic distribution matcher `Fin 128 ↪ fig1Codebook` (`2 ^ 7 ≤ 249`). -/
def fig1DyadicEncoder : Fin 128 ↪ fig1Codebook :=
  fourDimBLDyadicEncoder 4 2 48 (-24) (-8) 28 28 fig1_dyadic_bound

/-- Definitional unfolding of `fig1DyadicEncoder`. -/
theorem fig1DyadicEncoder_def (r : Fin 128) :
    fig1DyadicEncoder r =
      (fourDimBLRankEquiv 4 2 48 (-24) (-8) 28 28).symm
        (Fin.castLE fig1_dyadic_bound r) :=
  fourDimBLDyadicEncoder_def 4 2 48 (-24) (-8) 28 28 fig1_dyadic_bound r

/-- `fig1DyadicEncoder` strictly preserves lexicographic order on `List.ofFn`. -/
theorem fig1DyadicEncoder_lt_iff (r₁ r₂ : Fin 128) :
    List.ofFn (fig1DyadicEncoder r₁).1 <
      List.ofFn (fig1DyadicEncoder r₂).1 ↔ r₁ < r₂ :=
  fourDimBLDyadicEncoder_lt_iff 4 2 48 (-24) (-8) 28 28 fig1_dyadic_bound r₁ r₂

end FigureOneTrellis

/-! ### 3. Section II Boundary Discrepancy and Strict-Inequality Repair -/

section BoundaryErratum

/-- Codebook defined by the literal non-strict upper bound
`4 + 28(i - 1) ≤ E_{4D,i} ≤ 28 + 28(i - 1)` with `Emax = 48` (`A = -24, B = 0, K₁ = K₂ = 28`). -/
def literalTextCodebook : Finset (Fin 8 → ℕ) :=
  fourDimBLCodebook 4 2 48 (-24) 0 28 28

/-- Definitional unfolding of `literalTextCodebook`. -/
theorem literalTextCodebook_def :
    literalTextCodebook = fourDimBLCodebook 4 2 48 (-24) 0 28 28 :=
  rfl

/-- Exact membership characterization of `literalTextCodebook` in $1$-based slot-boundary form. -/
@[simp, grind =]
theorem mem_literalTextCodebook_iff (w : Fin 8 → ℕ) :
    w ∈ literalTextCodebook ↔
      (∀ r : Fin 8, w r ∈ qam64Alphabet) ∧
        accum4DEnergy (m := 2) w 2 ≤ 48 ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
          (4 : ℤ) + ((i - 1 : ℕ) : ℤ) * 28 ≤ (accum4DEnergy (m := 2) w i : ℤ) ∧
            (accum4DEnergy (m := 2) w i : ℤ) ≤
              min ((28 : ℤ) + ((i - 1 : ℕ) : ℤ) * 28) 48 := by
  rw [literalTextCodebook_def, mem_fourDimBLCodebook_iff, qam64Alphabet_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₃_congr fun i hi1 _ ↦ ?_
  have hi_cast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  rw [hi_cast]
  omega

/-- Concrete separating sequence `(5, 1, 1, 1, 1, 1, 1, 3)` with first-slot $4\mathrm{D}$ energy
`28` and total $4\mathrm{D}$ energy `40`. -/
def erratumCounterexampleSeq : Fin 8 → ℕ :=
  ![5, 1, 1, 1, 1, 1, 1, 3]

/-- Definitional unfolding of `erratumCounterexampleSeq`. -/
theorem erratumCounterexampleSeq_def :
    erratumCounterexampleSeq = ![5, 1, 1, 1, 1, 1, 1, 3] :=
  rfl

/-- Accumulated $4\mathrm{D}$ energies (`28` at slot `1` and `40` at slot `2`) of
`erratumCounterexampleSeq`. -/
theorem erratumCounterexampleSeq_accum4DEnergy :
    accum4DEnergy (m := 2) erratumCounterexampleSeq 1 = 28 ∧
    accum4DEnergy (m := 2) erratumCounterexampleSeq 2 = 40 := by
  rw [accum4DEnergy_def, accum4DEnergy_def]
  decide

/-- `erratumCounterexampleSeq` takes all coordinates in `qam64Alphabet` and satisfies
`4 + 28 * (i - 1) ≤ accum4DEnergy erratumCounterexampleSeq i ≤ min (28 + 28 * (i - 1)) 48`
for all `i ∈ {1, 2}`. -/
theorem erratumCounterexampleSeq_satisfies_literalText_bounds :
    (∀ k : Fin 8, erratumCounterexampleSeq k ∈ qam64Alphabet) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
        4 + 28 * (i - 1) ≤ accum4DEnergy (m := 2) erratumCounterexampleSeq i ∧
          accum4DEnergy (m := 2) erratumCounterexampleSeq i ≤
            min (28 + 28 * (i - 1)) 48 := by
  refine ⟨fun k ↦ ?_, fun i hi1 him ↦ ?_⟩
  · rw [mem_qam64Alphabet_iff]
    fin_cases k <;> decide
  · obtain ⟨h1, h2⟩ := erratumCounterexampleSeq_accum4DEnergy
    interval_cases i
    · rw [h1]; decide
    · rw [h2]; decide

/-- `erratumCounterexampleSeq` belongs to `literalTextCodebook`. -/
theorem erratumCounterexampleSeq_mem_literalTextCodebook :
    erratumCounterexampleSeq ∈ literalTextCodebook := by
  obtain ⟨hwA, hband⟩ := erratumCounterexampleSeq_satisfies_literalText_bounds
  obtain ⟨_, h2⟩ := erratumCounterexampleSeq_accum4DEnergy
  rw [mem_literalTextCodebook_iff]
  refine ⟨hwA, by omega, fun i hi1 him ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hband i hi1 him
  rw [Nat.mul_comm 28 (i - 1)] at hlo hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- `erratumCounterexampleSeq` does not belong to `fig1Codebook`, since its first-slot
accumulated $4\mathrm{D}$ energy `28` exceeds the trellis upper bound `20`. -/
theorem erratumCounterexampleSeq_not_mem_fig1Codebook :
    erratumCounterexampleSeq ∉ fig1Codebook := by
  intro hmem
  have h1 := ((mem_fig1Codebook_iff erratumCounterexampleSeq).mp hmem).2.2 1 (by decide) (by decide)
  have hval : accum4DEnergy (m := 2) erratumCounterexampleSeq 1 = 28 :=
    erratumCounterexampleSeq_accum4DEnergy.1
  omega

/-- Cardinality discrepancy between `literalTextCodebook` (`337`) and `fig1Codebook` (`249`). -/
theorem literalTextCodebook_card_ne_fig1Codebook :
    literalTextCodebook.card = 337 ∧
    fig1Codebook.card = 249 ∧
    literalTextCodebook.card ≠ fig1Codebook.card := by
  have hlit : literalTextCodebook.card = 337 := by
    rw [literalTextCodebook_def, ← fourDimBLTrellisCount_zero_zero_eq_card,
      fourDimBLTrellisCount_def, SphereShaping.trellisCount_def,
      SphereShaping.oddAmplitudeAlphabet_four, ite_eq_left (Nat.zero_le _),
      toyTrellisCountAux_eq_eval]
    decide
  have hfig : fig1Codebook.card = 249 := fig1_trellis_root_card.2
  exact ⟨hlit, hfig, by omega⟩

/-- Trellis state predicate with non-strict lower band `a₀ + (i - 1) * K₁ ≤ e` and strict upper
band `e < b₀ + (i - 1) * K₂` at every $4\mathrm{D}$ slot boundary `n = 4 * i` (`1 ≤ i ≤ m`),
alongside global ceiling `e ≤ Emax`. -/
def strictUpperTextPredicate (m Emax : ℕ) (a₀ b₀ K₁ K₂ : ℤ) (n e : ℕ) : Prop :=
  e ≤ Emax ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → n = 4 * i →
    a₀ + ((i - 1 : ℕ) : ℤ) * K₁ ≤ (e : ℤ) ∧
      (e : ℤ) < b₀ + ((i - 1 : ℕ) : ℤ) * K₂

/-- Definitional unfolding of `strictUpperTextPredicate`. -/
theorem strictUpperTextPredicate_def (m Emax : ℕ) (a₀ b₀ K₁ K₂ : ℤ) (n e : ℕ) :
    strictUpperTextPredicate m Emax a₀ b₀ K₁ K₂ n e =
      (e ≤ Emax ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → n = 4 * i →
        a₀ + ((i - 1 : ℕ) : ℤ) * K₁ ≤ (e : ℤ) ∧
          (e : ℤ) < b₀ + ((i - 1 : ℕ) : ℤ) * K₂) :=
  rfl

/-- Logical characterization of `strictUpperTextPredicate`. -/
@[simp, grind =]
theorem strictUpperTextPredicate_iff (m Emax : ℕ) (a₀ b₀ K₁ K₂ : ℤ) (n e : ℕ) :
    strictUpperTextPredicate m Emax a₀ b₀ K₁ K₂ n e ↔
      e ≤ Emax ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → n = 4 * i →
        a₀ + ((i - 1 : ℕ) : ℤ) * K₁ ≤ (e : ℤ) ∧
          (e : ℤ) < b₀ + ((i - 1 : ℕ) : ℤ) * K₂ :=
  Iff.rfl

/-- Computable decidability of `strictUpperTextPredicate m Emax a₀ b₀ K₁ K₂`. -/
instance instDecidableRelStrictUpperTextPredicate (m Emax : ℕ) (a₀ b₀ K₁ K₂ : ℤ) :
    DecidableRel (strictUpperTextPredicate m Emax a₀ b₀ K₁ K₂) := fun n e ↦
  decidable_of_iff
    (e ≤ Emax ∧ ∀ i : Fin (m + 1), 1 ≤ (i : ℕ) → n = 4 * (i : ℕ) →
      a₀ + (((i : ℕ) - 1 : ℕ) : ℤ) * K₁ ≤ (e : ℤ) ∧
        (e : ℤ) < b₀ + (((i : ℕ) - 1 : ℕ) : ℤ) * K₂)
    ⟨fun ⟨he, hi⟩ ↦ ⟨he, fun i hi1 him hn ↦ hi ⟨i, Nat.lt_succ_of_le him⟩ hi1 hn⟩,
     fun ⟨he, hi⟩ ↦ ⟨he, fun i hi1 hn ↦ hi i hi1 (Nat.le_of_lt_succ i.isLt) hn⟩⟩

/-- Codebook obtained by replacing `≤ 28 + 28(i - 1)` with the strict upper inequality
`< 28 + 28(i - 1)` alongside global ceiling `Emax = 48`. -/
def strictUpperTextCodebook : Finset (Fin 8 → ℕ) :=
  SphereShaping.energyShapedCodebook qam64Alphabet 8
    (strictUpperTextPredicate 2 48 4 28 28 28)

/-- Definitional unfolding of `strictUpperTextCodebook`. -/
theorem strictUpperTextCodebook_def :
    strictUpperTextCodebook =
      SphereShaping.energyShapedCodebook qam64Alphabet 8
        (strictUpperTextPredicate 2 48 4 28 28 28) :=
  rfl

/-- Membership characterization of `strictUpperTextCodebook`. -/
@[simp, grind =]
theorem mem_strictUpperTextCodebook_iff (w : Fin 8 → ℕ) :
    w ∈ strictUpperTextCodebook ↔
      (∀ r : Fin 8, w r ∈ qam64Alphabet) ∧
        accum4DEnergy (m := 2) w 2 ≤ 48 ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
          (4 : ℤ) + ((i - 1 : ℕ) : ℤ) * 28 ≤ (accum4DEnergy (m := 2) w i : ℤ) ∧
            (accum4DEnergy (m := 2) w i : ℤ) <
              (28 : ℤ) + ((i - 1 : ℕ) : ℤ) * 28 := by
  rw [strictUpperTextCodebook_def, SphereShaping.mem_energyShapedCodebook_iff]
  simp only [strictUpperTextPredicate_iff]
  constructor
  · rintro ⟨hwA, hP⟩
    refine ⟨hwA, ?_, fun i hi1 him ↦ ?_⟩
    · rw [accum4DEnergy_def]
      exact (hP (Fin.last 8)).1
    · rw [accum4DEnergy_def]
      exact (hP ⟨4 * i, by omega⟩).2 i hi1 him rfl
  · rintro ⟨hwA, hEmax, hband⟩
    refine ⟨hwA, fun n ↦ ⟨?_, fun i hi1 him hn ↦ ?_⟩⟩
    · rw [accum4DEnergy_def] at hEmax
      exact (SphereShaping.finPartialEnergy_mono (Nat.le_of_lt_succ n.isLt)).trans hEmax
    · rw [hn, ← accum4DEnergy_def (m := 2) w i]
      exact hband i hi1 him

/-- **Sharp boundary repair**: because every odd amplitude square is congruent to `1` modulo `8`,
any sequence in `qam64Alphabet` satisfies `accum4DEnergy w 1 ≡ 4 [MOD 8]`, so replacing
`≤ 28 + 28(i - 1)` by strict `< 28 + 28(i - 1)` alongside `Emax = 48` yields the exact same
codebook as `fig1Codebook` (`≤ 20 + 28(i - 1)`), with cardinality `249`. -/
theorem strictUpperTextCodebook_eq_fig1Codebook :
    strictUpperTextCodebook = fig1Codebook ∧ strictUpperTextCodebook.card = 249 := by
  have heq : strictUpperTextCodebook = fig1Codebook := by
    ext w
    rw [mem_strictUpperTextCodebook_iff, mem_fig1Codebook_iff]
    constructor
    · rintro ⟨hwA, hEmax, hband⟩
      refine ⟨hwA, hEmax, fun i hi1 him ↦ ?_⟩
      have hwOdd : ∀ r : Fin 8, Odd (w r) := fun r ↦
        SphereShaping.odd_of_mem_oddAmplitudeAlphabet (qam64Alphabet_def ▸ hwA r)
      have hmod1 : accum4DEnergy (m := 2) w 1 % 8 = 4 := by
        rw [accum4DEnergy_def]
        exact SphereShaping.finPartialEnergy_mod_eight_of_odd hwOdd (by decide : 4 ≤ 8)
      obtain ⟨hlo, hhi⟩ := hband i hi1 him
      interval_cases i
      · exact ⟨hlo, by omega⟩
      · exact ⟨hlo, by omega⟩
    · rintro ⟨hwA, hEmax, hband⟩
      refine ⟨hwA, hEmax, fun i hi1 him ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := hband i hi1 him
      interval_cases i
      · exact ⟨hlo, by omega⟩
      · exact ⟨hlo, by omega⟩
  exact ⟨heq, by rw [heq, fig1_trellis_root_card.2]⟩

end BoundaryErratum

end Papers.arxiv_2311_17726
