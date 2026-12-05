/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Lorenzo Morini, "Super band
   gaps and periodic approximants of generalised Fibonacci tilings", arXiv:2302.10063 (v1),
   https://arxiv.org/abs/2302.10063. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10063.GrowthConditions
public import Papers.arxiv_2302_10063.MassSpring
public import Papers.arxiv_2302_10063.StructuredRod

import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Periodic Approximants and Finite Quasicrystal Transmission

Formalization of Section 5 (`\label{sec:periodic}`, `L882–915`) and joint intended-domain
witnesses across Sections 3–5 of Bryn Davies and Lorenzo Morini, *Super band gaps and periodic
approximants of generalised Fibonacci tilings* (`arXiv:2302.10063v1`,
`main.tex`), under standard Lean axioms:

1. **Global quasicrystal transfer matrix and transmission coefficient (`L893–897`)**: defines
   `globalSampleWords`, `rodGlobalWord6`, `globalTransferMatrix`, `rodGlobalTransfer6`, and
   `transmissionCoeff`; proves the 32-phase count `length_rodGlobalWord6` (and the 33-phase
   `\mathcal{F}_0 \dots \mathcal{F}_6` count `sum_range_zero_to_six_genFib` matching
   `finitediagrams.pdf`), contravariant cell product expansion `globalTransferMatrix_six_eq`, and
   `transmissionCoeff_eq_ratio_of_mulVec`.
2. **Periodic approximants and super band gap persistence (`L908–915`, `L83`)**: defines
   `periodicApproximantTransfer`, proves `periodicApproximant_phaseCount` and
   `periodicApproximant_superBandGap_persistence` (`2 < |\mathrm{tr}(T_n(\omega)^{N_rep})|` and
   no real Floquet–Bloch modes for `n ≥ N`, `N_rep ≥ 1`), and combines Section 3–4.1 criteria
   with Section 5 persistence in `golden_periodicApproximant_gap`,
   `silver_periodicApproximant_gap`, `precious_periodicApproximant_gap`,
   `metal_periodicApproximant_gap`, and `massSpring_highFreq_periodicApproximant_gap`.
3. **Commensurate rod periodicity and benchmark witnesses (`L899–914`)**: proves
   `rodTraceSeq_commensurate_periodic`, the Section 5 / Figures 7–8 witness
   `rod_section5_canonical_witness` (verifying `\mathcal{S}_3`–`\mathcal{S}_5`, `T_n^7` and
   `T_n^{N_rep}` gaps, `transmissionCoeff < 10^{-5}`, and periodicity/symmetry),
   `massSpring_fig3_periodicApproximant_witness`, and `sl2_periodicApproximant_joint_witness`.

## Main declarations

* `Papers.arxiv_2302_10063.PeriodicApproximants.globalSampleWords`, `globalSampleWords_def`,
  `rodGlobalWord6`, `rodGlobalWord6_def`, `sum_range_one_to_six_genFib`,
  `sum_range_zero_to_six_genFib`, `length_rodGlobalWord6`, `globalTransferMatrix`,
  `globalTransferMatrix_def`, `globalTransferMatrix_zero`, `globalTransferMatrix_eq_prod`,
  `globalTransferMatrix_six_eq`, `rodGlobalTransfer6`, `rodGlobalTransfer6_def`,
  `rodGlobalTransfer6_eq_evalTransferWord`, `rodGlobalTransfer6_eq_prod`,
  `rod_propagateWord_globalWord6`, `transmissionCoeff`, `transmissionCoeff_def`,
  `transmissionCoeff_eq_ratio_of_mulVec`.
* `Papers.arxiv_2302_10063.PeriodicApproximants.periodicApproximantTransfer`,
  `periodicApproximantTransfer_def`, `periodicApproximantTransfer_zero`,
  `periodicApproximantTransfer_one`, `periodicApproximantTransfer_transferCell_eq`,
  `periodicApproximant_phaseCount`, `periodicApproximant_phaseCount_seven_two`,
  `periodicApproximant_phaseCount_seven_three`, `periodicApproximant_superBandGap_persistence`,
  `golden_periodicApproximant_gap`, `silver_periodicApproximant_gap`,
  `precious_periodicApproximant_gap`, `metal_periodicApproximant_gap`,
  `massSpring_highFreq_periodicApproximant_gap`.
* `Papers.arxiv_2302_10063.PeriodicApproximants.rodTraceSeq_commensurate_periodic`,
  `rod_section5_canonical_witness`, `massSpring_fig3_periodicApproximant_witness`,
  `sl2_periodicApproximant_joint_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10063v1`), Section
`\label{sec:periodic}` (`L882–915`) and Section 1 (`L83`):
* `L893–897` (`T_G = \prod_{n=1}^6 T_n`, `T_c = u_l / u_r = 1 / T_{G22}`): `globalSampleWords`,
  `rodGlobalWord6`, `length_rodGlobalWord6`, `sum_range_one_to_six_genFib`,
  `sum_range_zero_to_six_genFib`, `globalTransferMatrix`, `globalTransferMatrix_eq_prod`,
  `globalTransferMatrix_six_eq`, `rodGlobalTransfer6`, `transmissionCoeff`,
  `transmissionCoeff_eq_ratio_of_mulVec`. (`L893` prose and `\label{fig:finitesystems}` depict
  joining `\mathcal{F}_0` up to `\mathcal{F}_6`, which sums to `33` phases, whereas the stated
  product `\prod_{n=1}^6 T_n` sums `F_1 + \dots + F_6 = 32` phases, matching the stated count
  `32`.)
* `L899–915`, `L83` (`T_n^{\mathcal{N}}`, `\tilde{F}_n = 7 F_n`, `\mathcal{S}_N` persistence,
  Figures 7–8 rod): `periodicApproximantTransfer`, `periodicApproximant_phaseCount`,
  `periodicApproximant_superBandGap_persistence`, `golden_periodicApproximant_gap`,
  `silver_periodicApproximant_gap`, `precious_periodicApproximant_gap`,
  `metal_periodicApproximant_gap`, `massSpring_highFreq_periodicApproximant_gap`,
  `rodTraceSeq_commensurate_periodic`, `rod_section5_canonical_witness`,
  `massSpring_fig3_periodicApproximant_witness`, `sl2_periodicApproximant_joint_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10063.PeriodicApproximants

open PaperLib
open scoped Matrix MatrixGroups

/-! ### 1. Global Quasicrystal Transfer Matrix and Finite Transmission Coefficient -/

section GlobalSampleAndTransmission

/-- List of golden-mean Fibonacci unit-cell words `[\mathcal{F}_1, \dots, \mathcal{F}_{N_{\max}}]`
forming the finite quasicrystal sample. -/
def globalSampleWords (N_max : ℕ) : List (List Bool) :=
  (List.range' 1 N_max).map (List.genFibWord 1 1)

/-- Definitional expansion of `globalSampleWords`. -/
theorem globalSampleWords_def (N_max : ℕ) :
    globalSampleWords N_max = (List.range' 1 N_max).map (List.genFibWord 1 1) := rfl

/-- Concatenated 6-cell golden-mean quasicrystal sample word
`\mathcal{F}_1 \mathcal{F}_2 \dots \mathcal{F}_6` of total length `32`. -/
def rodGlobalWord6 : List Bool :=
  (globalSampleWords 6).flatten

/-- Definitional expansion of `rodGlobalWord6`. -/
theorem rodGlobalWord6_def : rodGlobalWord6 = (globalSampleWords 6).flatten := rfl

private theorem genFib_one_one_val :
    Nat.genFib 1 1 0 = 1 ∧ Nat.genFib 1 1 1 = 1 ∧ Nat.genFib 1 1 2 = 2 ∧
      Nat.genFib 1 1 3 = 3 ∧ Nat.genFib 1 1 4 = 5 ∧ Nat.genFib 1 1 5 = 8 ∧
      Nat.genFib 1 1 6 = 13 := by
  have h0 := Nat.genFib_zero 1 1
  have h1 := Nat.genFib_one 1 1
  have h2 : Nat.genFib 1 1 2 = 2 := by rw [Nat.genFib_add_two, h1, h0]
  have h3 : Nat.genFib 1 1 3 = 3 := by rw [Nat.genFib_add_two, h2, h1]
  have h4 : Nat.genFib 1 1 4 = 5 := by rw [Nat.genFib_add_two, h3, h2]
  have h5 : Nat.genFib 1 1 5 = 8 := by rw [Nat.genFib_add_two, h4, h3]
  exact ⟨h0, h1, h2, h3, h4, h5, by rw [Nat.genFib_add_two, h5, h4]⟩

/-- Phase count sum `F_1 + \dots + F_6 = 32` for the golden-mean Fibonacci numbers. -/
theorem sum_range_one_to_six_genFib :
    ∑ n ∈ Finset.Icc 1 6, Nat.genFib 1 1 n = 32 := by
  have hvals := genFib_one_one_val
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  omega

/-- Phase count sum `F_0 + F_1 + \dots + F_6 = 33` (including `\mathcal{F}_0`). -/
theorem sum_range_zero_to_six_genFib :
    ∑ n ∈ Finset.Icc 0 6, Nat.genFib 1 1 n = 33 := by
  have hIcc : Finset.Icc 0 6 = insert 0 (Finset.Icc 1 6) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Nat.genFib_zero, sum_range_one_to_six_genFib]

/-- The concatenated 6-cell golden-mean sample word `rodGlobalWord6` has length `32`. -/
theorem length_rodGlobalWord6 : rodGlobalWord6.length = 32 := by
  have hvals := genFib_one_one_val
  rw [rodGlobalWord6_def, globalSampleWords_def, List.length_flatten, List.map_map]
  have hr : List.range' 1 6 = [1, 2, 3, 4, 5, 6] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, Function.comp_def, List.length_genFibWord,
    List.sum_cons, List.sum_nil]
  omega

private theorem evalTransferWord_flatten (T_A T_B : SL(2, ℝ)) (ws : List (List Bool)) :
    Matrix.SpecialLinearGroup.evalTransferWord T_A T_B ws.flatten =
      (ws.reverse.map (Matrix.SpecialLinearGroup.evalTransferWord T_A T_B)).prod := by
  induction ws with
  | nil => simp [Matrix.SpecialLinearGroup.evalTransferWord_nil]
  | cons w ws ih =>
    rw [List.flatten_cons, Matrix.SpecialLinearGroup.evalTransferWord_append, ih,
      List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]

/-- Global `SL(2, ℝ)` transfer matrix of the finite golden-mean sample concatenating
`\mathcal{F}_1, \dots, \mathcal{F}_{N_{\max}}`. -/
def globalTransferMatrix (T_A T_B : ℝ → SL(2, ℝ)) (N_max : ℕ) (ω : ℝ) : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.evalTransferWord (T_A ω) (T_B ω)
    ((List.range' 1 N_max).map (List.genFibWord 1 1)).flatten

/-- Definitional expansion of `globalTransferMatrix`. -/
theorem globalTransferMatrix_def (T_A T_B : ℝ → SL(2, ℝ)) (N_max : ℕ) (ω : ℝ) :
    globalTransferMatrix T_A T_B N_max ω =
      Matrix.SpecialLinearGroup.evalTransferWord (T_A ω) (T_B ω)
        ((List.range' 1 N_max).map (List.genFibWord 1 1)).flatten := rfl

/-- At `N_max = 0`, `globalTransferMatrix` evaluates to the identity matrix `1`. -/
@[simp, grind =]
theorem globalTransferMatrix_zero (T_A T_B : ℝ → SL(2, ℝ)) (ω : ℝ) :
    globalTransferMatrix T_A T_B 0 ω = 1 := by
  simp [globalTransferMatrix_def]

/-- Characterization of `globalTransferMatrix` as the contravariant cell product
`T_{N_{\max}}(\omega) \cdots T_1(\omega)`. -/
theorem globalTransferMatrix_eq_prod (T_A T_B : ℝ → SL(2, ℝ)) (N_max : ℕ) (ω : ℝ) :
    globalTransferMatrix T_A T_B N_max ω =
      ((List.range' 1 N_max).reverse.map fun n ↦ transferCell 1 1 T_A T_B n ω).prod := by
  rw [globalTransferMatrix_def, evalTransferWord_flatten, List.map_reverse, List.map_map,
    ← List.map_reverse]
  refine congrArg List.prod (List.map_congr_left fun n _ ↦ ?_)
  rw [Function.comp_apply, transferCell_def, Matrix.SpecialLinearGroup.genFibTransfer_def]

/-- Explicit 6-cell global transfer matrix product `T_6 T_5 T_4 T_3 T_2 T_1`. -/
theorem globalTransferMatrix_six_eq (T_A T_B : ℝ → SL(2, ℝ)) (ω : ℝ) :
    globalTransferMatrix T_A T_B 6 ω =
      transferCell 1 1 T_A T_B 6 ω * transferCell 1 1 T_A T_B 5 ω *
        transferCell 1 1 T_A T_B 4 ω * transferCell 1 1 T_A T_B 3 ω *
        transferCell 1 1 T_A T_B 2 ω * transferCell 1 1 T_A T_B 1 ω := by
  rw [globalTransferMatrix_eq_prod]
  have hr : (List.range' 1 6).reverse = [6, 5, 4, 3, 2, 1] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- Global `SL(2, ℝ)` transfer matrix of the 6-cell (32-phase) golden-mean structured rod. -/
noncomputable def rodGlobalTransfer6 (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A) (hA_A : 0 < A_A)
    (hρ_A : 0 < ρ_A) (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)
    (ω : ℝ) : SL(2, ℝ) :=
  globalTransferMatrix (StructuredRod.rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A)
    (StructuredRod.rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B) 6 ω

/-- Definitional expansion of `rodGlobalTransfer6`. -/
theorem rodGlobalTransfer6_def (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A) (hA_A : 0 < A_A)
    (hρ_A : 0 < ρ_A) (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)
    (ω : ℝ) :
    rodGlobalTransfer6 E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B ω =
      globalTransferMatrix (StructuredRod.rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A)
        (StructuredRod.rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B) 6 ω := rfl

/-- Evaluation of `rodGlobalTransfer6` as `evalTransferWord` on `rodGlobalWord6`. -/
theorem rodGlobalTransfer6_eq_evalTransferWord (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A)
    (hA_A : 0 < A_A) (hρ_A : 0 < ρ_A) (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B)
    (hρ_B : 0 < ρ_B) (ω : ℝ) :
    rodGlobalTransfer6 E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B ω =
      Matrix.SpecialLinearGroup.evalTransferWord
        (StructuredRod.rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A ω)
        (StructuredRod.rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B ω) rodGlobalWord6 := by
  rw [rodGlobalTransfer6_def, globalTransferMatrix_def, rodGlobalWord6_def, globalSampleWords_def]

/-- Factorization of `rodGlobalTransfer6` into the six cell transfer matrices `T_6 \cdots T_1`. -/
theorem rodGlobalTransfer6_eq_prod (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A) (hA_A : 0 < A_A)
    (hρ_A : 0 < ρ_A) (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)
    (ω : ℝ) :
    rodGlobalTransfer6 E_A A_A ρ_A l_A hE_A hA_A hρ_A E_B A_B ρ_B l_B hE_B hA_B hρ_B ω =
      let T := StructuredRod.rodTransfer 1 1 E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B
      T 6 ω * T 5 ω * T 4 ω * T 3 ω * T 2 ω * T 1 ω := by
  rw [rodGlobalTransfer6_def, globalTransferMatrix_six_eq]
  simp only [StructuredRod.rodTransfer_def]

/-- State propagation across `rodGlobalWord6` equals left multiplication by `rodGlobalTransfer6`. -/
theorem rod_propagateWord_globalWord6 (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A) (hA_A : 0 < A_A)
    (hρ_A : 0 < ρ_A) (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B)
    (ω : ℝ) (u₀ : Fin 2 → ℝ) :
    propagateWord
        (StructuredRod.rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A ω : Matrix (Fin 2) (Fin 2) ℝ)
        (StructuredRod.rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B ω : Matrix (Fin 2) (Fin 2) ℝ)
        rodGlobalWord6 u₀ =
      (rodGlobalTransfer6 E_A A_A ρ_A l_A hE_A hA_A hρ_A
        E_B A_B ρ_B l_B hE_B hA_B hρ_B ω : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u₀ := by
  rw [rodGlobalTransfer6_eq_evalTransferWord]; exact propagateWord_eq_evalTransferWord _ _ _ _

/-- Finite-sample transmission coefficient `T_c = 1 / T_{22}` of a transfer matrix
`T ∈ SL(2, ℝ)`, intended where `T_{22} ≠ 0` (see `transmissionCoeff_eq_ratio_of_mulVec`). -/
noncomputable def transmissionCoeff (T : SL(2, ℝ)) : ℝ :=
  1 / ((T : Matrix (Fin 2) (Fin 2) ℝ) 1 1)

/-- Definitional expansion of `transmissionCoeff`. -/
theorem transmissionCoeff_def (T : SL(2, ℝ)) :
    transmissionCoeff T = 1 / ((T : Matrix (Fin 2) (Fin 2) ℝ) 1 1) := rfl

/-- Boundary-value derivation of the transmission coefficient: if
`![u_l, N_l] = T *ᵥ ![u_r, N_r]` for `T ∈ SL(2, ℝ)` with `N_l = 0`, `u_r ≠ 0`, and
`T_{22} ≠ 0`, then `u_l / u_r = transmissionCoeff T`. -/
theorem transmissionCoeff_eq_ratio_of_mulVec {T : SL(2, ℝ)} {u_l N_l u_r N_r : ℝ}
    (hvec : ![u_l, N_l] = (T : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![u_r, N_r])
    (hNl : N_l = 0) (hu_r : u_r ≠ 0)
    (hT11 : (T : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0) :
    u_l / u_r = transmissionCoeff T := by
  have h0 := congr_fun hvec 0
  have h1 := congr_fun hvec 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hdet := T.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hprod : (T : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * u_l = u_r := by
    rw [hNl] at h1
    linear_combination (T : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * h0 -
      (T : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * h1 + u_r * hdet
  rw [transmissionCoeff_def, div_eq_div_iff hu_r hT11, one_mul, mul_comm]
  exact hprod

end GlobalSampleAndTransmission

/-! ### 2. Periodic Approximants and Super Band Gap Persistence -/

section PeriodicApproximantsPersistence

/-- Global transfer matrix `T_n(\omega)^{\mathcal{N}}` of a finite periodic approximant composed
of `N_rep` repetitions of unit cell `T_n`. -/
def periodicApproximantTransfer (T_n : ℝ → SL(2, ℝ)) (N_rep : ℕ) (ω : ℝ) : SL(2, ℝ) :=
  T_n ω ^ N_rep

/-- Definitional expansion of `periodicApproximantTransfer`. -/
theorem periodicApproximantTransfer_def (T_n : ℝ → SL(2, ℝ)) (N_rep : ℕ) (ω : ℝ) :
    periodicApproximantTransfer T_n N_rep ω = T_n ω ^ N_rep := rfl

/-- Zero repetitions yield the identity transfer matrix `1`. -/
@[simp, grind =]
theorem periodicApproximantTransfer_zero (T_n : ℝ → SL(2, ℝ)) (ω : ℝ) :
    periodicApproximantTransfer T_n 0 ω = 1 := by
  rw [periodicApproximantTransfer_def, pow_zero]

/-- A single repetition yields the unit-cell transfer matrix `T_n ω`. -/
@[simp, grind =]
theorem periodicApproximantTransfer_one (T_n : ℝ → SL(2, ℝ)) (ω : ℝ) :
    periodicApproximantTransfer T_n 1 ω = T_n ω := by
  rw [periodicApproximantTransfer_def, pow_one]

/-- Realization of a periodic approximant built from `N_rep` copies of `\mathcal{F}_n` via
`evalTransferWord`. -/
theorem periodicApproximantTransfer_transferCell_eq (m l n N_rep : ℕ)
    (T_A T_B : ℝ → SL(2, ℝ)) (ω : ℝ) :
    periodicApproximantTransfer (transferCell m l T_A T_B n) N_rep ω =
      Matrix.SpecialLinearGroup.evalTransferWord (T_A ω) (T_B ω)
        (List.replicate N_rep (List.genFibWord m l n)).flatten := by
  rw [periodicApproximantTransfer_def, transferCell_def,
    Matrix.SpecialLinearGroup.genFibTransfer_def,
    Matrix.SpecialLinearGroup.evalTransferWord_replicate]

/-- Total phase count `\tilde{F}_n = \mathcal{N} F_n` in a periodic approximant composed of
`N_rep` copies of `\mathcal{F}_n`. -/
theorem periodicApproximant_phaseCount (m l n N_rep : ℕ) :
    (List.replicate N_rep (List.genFibWord m l n)).flatten.length =
      N_rep * Nat.genFib m l n := by
  rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
    List.length_genFibWord]

/-- Concrete phase count `7 * F_2 = 14` for seven repetitions of `\mathcal{F}_2`. -/
theorem periodicApproximant_phaseCount_seven_two :
    (List.replicate 7 (List.genFibWord 1 1 2)).flatten.length = 14 ∧
      7 * Nat.genFib 1 1 2 = 14 := by
  have hvals := genFib_one_one_val; rw [periodicApproximant_phaseCount]; omega

/-- Concrete phase count `7 * F_3 = 21` for seven repetitions of `\mathcal{F}_3`. -/
theorem periodicApproximant_phaseCount_seven_three :
    (List.replicate 7 (List.genFibWord 1 1 3)).flatten.length = 21 ∧
      7 * Nat.genFib 1 1 3 = 21 := by
  have hvals := genFib_one_one_val; rw [periodicApproximant_phaseCount]; omega

private lemma periodicApproximant_gap_of_two_lt_abs_trace (T_n : ℝ → SL(2, ℝ))
    {N_rep : ℕ} (hN : 1 ≤ N_rep) {ω : ℝ}
    (htr : 2 < |((T_n ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    2 < |((periodicApproximantTransfer T_n N_rep ω : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ∀ {L : ℝ}, L ≠ 0 →
        ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
          complexTransfer (periodicApproximantTransfer T_n N_rep ω) *ᵥ u =
            Complex.exp (Complex.I * K * L) • u := by
  have hcoe :
      ((periodicApproximantTransfer T_n N_rep ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        ((T_n ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ^ N_rep := by
    rw [periodicApproximantTransfer_def, Matrix.SpecialLinearGroup.coe_pow]
  have hgap :
      2 < |((periodicApproximantTransfer T_n N_rep ω : SL(2, ℝ)) :
            Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [hcoe]
    exact Matrix.two_lt_abs_trace_pow (T_n ω).det_coe htr (by omega)
  exact ⟨hgap, fun hL ↦ (bandGap_iff_no_real_blochMode hL).mp hgap⟩

/-- **Super band gap persistence for periodic approximants**: any frequency `ω`
in `superBandGap (traceSeq m_fib l_fib T_A T_B) N_order` satisfies
`2 < |\mathrm{tr}(T_n(\omega)^{N_rep})|` and admits no real Floquet–Bloch mode for every cell
order `n ≥ N_order` and repetition count `N_rep ≥ 1`. -/
theorem periodicApproximant_superBandGap_persistence
    (m_fib l_fib N_order : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) {ω : ℝ}
    (hω : ω ∈ superBandGap (traceSeq m_fib l_fib T_A T_B) N_order)
    {n N_rep : ℕ} (hn : N_order ≤ n) (hN : 1 ≤ N_rep) :
    2 < |((periodicApproximantTransfer (transferCell m_fib l_fib T_A T_B n) N_rep ω :
          SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ∀ {L : ℝ}, L ≠ 0 →
        ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
          complexTransfer
              (periodicApproximantTransfer (transferCell m_fib l_fib T_A T_B n) N_rep ω) *ᵥ u =
            Complex.exp (Complex.I * K * L) • u := by
  have htr : 2 < |((transferCell m_fib l_fib T_A T_B n ω : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [← traceSeq_eq_trace_transferCell]
    exact (mem_superBandGap_iff _ _ _).mp hω n hn
  exact periodicApproximant_gap_of_two_lt_abs_trace _ hN htr

/-- **Golden-mean periodic-approximant gap theorem**: golden-mean trace growth at order `N`
implies spectral gaps for all periodic approximants `T_n(\omega)^{N_rep}` (`n ≥ N, N_rep ≥ 1`). -/
theorem golden_periodicApproximant_gap
    (T_A T_B : ℝ → SL(2, ℝ)) (N : ℕ) {ω : ℝ}
    (h0 : 2 < |traceSeq 1 1 T_A T_B N ω|)
    (h1 : |traceSeq 1 1 T_A T_B N ω| ≤ |traceSeq 1 1 T_A T_B (N + 1) ω|)
    (h2 : |traceSeq 1 1 T_A T_B (N + 1) ω| ≤ |traceSeq 1 1 T_A T_B (N + 2) ω|)
    {n N_rep : ℕ} (hn : N ≤ n) (hN : 1 ≤ N_rep) :
    2 < |((periodicApproximantTransfer (transferCell 1 1 T_A T_B n) N_rep ω : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ∀ {L : ℝ}, L ≠ 0 →
        ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
          complexTransfer
              (periodicApproximantTransfer (transferCell 1 1 T_A T_B n) N_rep ω) *ᵥ u =
            Complex.exp (Complex.I * K * L) • u :=
  periodicApproximant_superBandGap_persistence 1 1 N T_A T_B
    (golden_superBandGap_of_transfer T_A T_B N h0 h1 h2).2 hn hN

/-- **Silver-mean periodic-approximant gap theorem**: silver-mean trace growth at order `N`
implies spectral gaps for all periodic approximants `T_n(\omega)^{N_rep}` (`n ≥ N, N_rep ≥ 1`). -/
theorem silver_periodicApproximant_gap
    (T_A T_B : ℝ → SL(2, ℝ)) (N : ℕ) {ω : ℝ}
    (h0 : 2 < |traceSeq 2 1 T_A T_B N ω|)
    (h1 : |traceSeq 2 1 T_A T_B N ω| ≤ |traceSeq 2 1 T_A T_B (N + 1) ω|)
    (h2 : |traceSeq 2 1 T_A T_B (N + 1) ω| ≤ |traceSeq 2 1 T_A T_B (N + 2) ω|)
    {n N_rep : ℕ} (hn : N ≤ n) (hN : 1 ≤ N_rep) :
    2 < |((periodicApproximantTransfer (transferCell 2 1 T_A T_B n) N_rep ω : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ∀ {L : ℝ}, L ≠ 0 →
        ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
          complexTransfer
              (periodicApproximantTransfer (transferCell 2 1 T_A T_B n) N_rep ω) *ᵥ u =
            Complex.exp (Complex.I * K * L) • u :=
  periodicApproximant_superBandGap_persistence 2 1 N T_A T_B
    (silver_superBandGap_of_transfer T_A T_B N h0 h1 h2).2 hn hN

/-- **Precious-mean periodic-approximant gap theorem (`2 ≤ m`)**: precious-mean trace growth
at order `N` implies spectral gaps for all periodic approximants `T_n(\omega)^{N_rep}`
(`n ≥ N, N_rep ≥ 1`). -/
theorem precious_periodicApproximant_gap {m : ℕ} (hm : 2 ≤ m)
    (T_A T_B : ℝ → SL(2, ℝ)) (N : ℕ) {ω : ℝ}
    (h0 : 2 < |traceSeq m 1 T_A T_B N ω|)
    (h1 : |(chebD ℝ (m - 1)).eval (traceSeq m 1 T_A T_B N ω) *
        traceSeq m 1 T_A T_B N ω| ≤ |traceSeq m 1 T_A T_B (N + 1) ω|)
    (h2 : |(chebD ℝ (m - 1)).eval (traceSeq m 1 T_A T_B (N + 1) ω) *
        traceSeq m 1 T_A T_B (N + 1) ω| ≤ |traceSeq m 1 T_A T_B (N + 2) ω|)
    {n N_rep : ℕ} (hn : N ≤ n) (hN : 1 ≤ N_rep) :
    2 < |((periodicApproximantTransfer (transferCell m 1 T_A T_B n) N_rep ω : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ∀ {L : ℝ}, L ≠ 0 →
        ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
          complexTransfer
              (periodicApproximantTransfer (transferCell m 1 T_A T_B n) N_rep ω) *ᵥ u =
            Complex.exp (Complex.I * K * L) • u :=
  periodicApproximant_superBandGap_persistence m 1 N T_A T_B
    (precious_superBandGap_of_transfer hm T_A T_B N h0 h1 h2).2 hn hN

/-- **Metal-mean periodic-approximant gap theorem (`1 ≤ l`)**: metal-mean trace growth at
order `N` implies spectral gaps for all periodic approximants `T_n(\omega)^{N_rep}`
(`n ≥ N, N_rep ≥ 1`). -/
theorem metal_periodicApproximant_gap {l : ℕ} (hl : 1 ≤ l)
    (T_A T_B : ℝ → SL(2, ℝ)) (N : ℕ) {ω : ℝ}
    (h0 : 2 < |traceSeq 1 l T_A T_B N ω|)
    (h1 : 5 / 2 ≤ |traceSeq 1 l T_A T_B (N + 1) ω|)
    (h2 : max |traceSeq 1 l T_A T_B (N + 1) ω|
        |(chebD ℝ (l + 1)).eval (traceSeq 1 l T_A T_B N ω)| ≤
      |traceSeq 1 l T_A T_B (N + 2) ω|)
    {n N_rep : ℕ} (hn : N ≤ n) (hN : 1 ≤ N_rep) :
    2 < |((periodicApproximantTransfer (transferCell 1 l T_A T_B n) N_rep ω : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ∀ {L : ℝ}, L ≠ 0 →
        ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
          complexTransfer
              (periodicApproximantTransfer (transferCell 1 l T_A T_B n) N_rep ω) *ᵥ u =
            Complex.exp (Complex.I * K * L) • u :=
  periodicApproximant_superBandGap_persistence 1 l N T_A T_B
    (metal_superBandGap_of_transfer hl T_A T_B N h0 h1 h2).2 hn hN

/-- **Mass-spring high-frequency periodic-approximant gap theorem**: above the high-frequency
threshold `\omega^* > 0`, every periodic approximant `T_n(\omega)^{N_rep}` (`n : ℕ, N_rep ≥ 1`)
of a generalised Fibonacci mass-spring chain lies in a spectral gap. -/
theorem massSpring_highFreq_periodicApproximant_gap {m_fib l_fib : ℕ}
    (hm : 1 ≤ m_fib) (hl : 1 ≤ l_fib) {mA mB kA kB : ℝ}
    (hmA : 0 < mA) (hmB : 0 < mB) (hkA : 0 < kA) (hkB : 0 < kB) :
    ∃ ω_star : ℝ, 0 < ω_star ∧ ∀ ω : ℝ, ω_star < ω →
      ∀ n N_rep : ℕ, 1 ≤ N_rep →
        2 < |((periodicApproximantTransfer
              (MassSpring.massSpringTransfer m_fib l_fib mA mB kA kB hkA.ne' hkB.ne' n)
              N_rep ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
          ∀ {L : ℝ}, L ≠ 0 →
            ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
              complexTransfer
                  (periodicApproximantTransfer
                    (MassSpring.massSpringTransfer m_fib l_fib mA mB kA kB hkA.ne' hkB.ne' n)
                    N_rep ω) *ᵥ u =
                Complex.exp (Complex.I * K * L) • u := by
  obtain ⟨ω_star, hpos, hgap⟩ :=
    MassSpring.massSpring_highFreq_superBandGap (m_fib := m_fib) (l_fib := l_fib)
      hm hl hmA hmB hkA hkB
  refine ⟨ω_star, hpos, fun ω hω n N_rep hN ↦ ?_⟩
  have htr : 2 < |((MassSpring.massSpringTransfer m_fib l_fib mA mB kA kB
      hkA.ne' hkB.ne' n ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [← MassSpring.massSpringTraceSeq_eq_trace_massSpringTransfer]
    exact (mem_superBandGap_iff _ _ _).mp (hgap ω hω) n (Nat.zero_le n)
  exact periodicApproximant_gap_of_two_lt_abs_trace _ hN htr

end PeriodicApproximantsPersistence

/-! ### 3. Commensurate Rod Periodicity and Section 5 Intended-Domain Witnesses -/

section CommensurateAndWitnesses

private noncomputable def diagScaleMat (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, ω]]

private lemma diagScaleMat_inv_mul_self {ω : ℝ} (hω : ω ≠ 0) :
    diagScaleMat ω⁻¹ * diagScaleMat ω = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagScaleMat, Matrix.mul_apply, Fin.sum_univ_two, hω]

private lemma diagScaleMat_mul_inv_self {ω : ℝ} (hω : ω ≠ 0) :
    diagScaleMat ω * diagScaleMat ω⁻¹ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagScaleMat, Matrix.mul_apply, Fin.sum_univ_two, hω]

private lemma conj_rodElement_eq_canonical (E A ρ l : ℝ)
    (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ) {ω : ℝ} (hω : ω ≠ 0) :
    diagScaleMat ω⁻¹ *
        (StructuredRod.rodElement E A ρ l hE hA hρ ω : Matrix (Fin 2) (Fin 2) ℝ) *
        diagScaleMat ω =
      StructuredRod.canonicalConjugatedRod E A ρ
        (Real.sqrt (StructuredRod.rodWaveCoeff E ρ) * ω * l) := by
  rw [StructuredRod.rodElement_apply_ne_zero E A ρ l hE hA hρ hω,
    StructuredRod.canonicalConjugatedRod_def]
  ext i j; fin_cases i <;> fin_cases j
  · simp [diagScaleMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      diagScaleMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_mul, zero_add]
    field_simp [hω]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      diagScaleMat, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, zero_mul, zero_add, mul_one, mul_zero, add_zero]
    field_simp [hω]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, diagScaleMat,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      zero_mul, zero_add, mul_zero]
    rw [mul_right_comm, inv_mul_cancel₀ hω, one_mul]

private lemma coe_list_prod_sl2 (L : List SL(2, ℝ)) :
    ((L.prod : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (L.map fun g : SL(2, ℝ) ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)).prod := by
  induction L with
  | nil => simp
  | cons g gs ih => simp [Matrix.SpecialLinearGroup.coe_mul, ih]

private lemma list_prod_conj_diagScaleMat {ω : ℝ} (hω : ω ≠ 0)
    (L : List (Matrix (Fin 2) (Fin 2) ℝ)) :
    diagScaleMat ω⁻¹ * L.prod * diagScaleMat ω =
      (L.map fun M ↦ diagScaleMat ω⁻¹ * M * diagScaleMat ω).prod := by
  induction L with
  | nil => simp [diagScaleMat_inv_mul_self hω]
  | cons M Ms ih =>
    simp only [List.prod_cons, List.map_cons]
    calc diagScaleMat ω⁻¹ * (M * Ms.prod) * diagScaleMat ω
        = (diagScaleMat ω⁻¹ * M * diagScaleMat ω) *
            (diagScaleMat ω⁻¹ * Ms.prod * diagScaleMat ω) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (diagScaleMat ω) (diagScaleMat ω⁻¹),
            diagScaleMat_mul_inv_self hω, Matrix.one_mul]
      _ = (diagScaleMat ω⁻¹ * M * diagScaleMat ω) *
            (Ms.map fun N ↦ diagScaleMat ω⁻¹ * N * diagScaleMat ω).prod := by rw [ih]

private lemma trace_rodTransfer_zero_freq (m_fib l_fib n : ℕ)
    (E_A A_A ρ_A l_A : ℝ) (hE_A : 0 < E_A) (hA_A : 0 < A_A) (hρ_A : 0 < ρ_A)
    (E_B A_B ρ_B l_B : ℝ) (hE_B : 0 < E_B) (hA_B : 0 < A_B) (hρ_B : 0 < ρ_B) :
    ((StructuredRod.rodTransfer m_fib l_fib E_A A_A ρ_A l_A hE_A hA_A hρ_A
      E_B A_B ρ_B l_B hE_B hA_B hρ_B n 0 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
  have hstep : ∀ x c : ℝ, Matrix.of ![![1, x], ![0, 1]] * Matrix.of ![![1, c], ![0, 1]] =
      Matrix.of ![![1, x + c], ![0, 1]] := fun x c ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hprod : ∀ (L : List Bool), ∃ c : ℝ,
      ((L.map fun b ↦
        if b then (StructuredRod.rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A 0 :
          Matrix (Fin 2) (Fin 2) ℝ)
        else (StructuredRod.rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B 0 :
          Matrix (Fin 2) (Fin 2) ℝ)).prod) = Matrix.of ![![1, c], ![0, 1]] := by
    intro L; induction L with
    | nil => exact ⟨0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    | cons b bs ih =>
      obtain ⟨c, hc⟩ := ih
      cases b
      · exact ⟨l_B / (E_B * A_B) + c, by
          simp only [List.map_cons, List.prod_cons, Bool.false_eq_true, ↓reduceIte]
          rw [hc, StructuredRod.rodElement_zero, hstep]⟩
      · exact ⟨l_A / (E_A * A_A) + c, by
          simp only [List.map_cons, List.prod_cons, ↓reduceIte]
          rw [hc, StructuredRod.rodElement_zero, hstep]⟩
  obtain ⟨c, hc⟩ := hprod (List.genFibWord m_fib l_fib n).reverse
  rw [StructuredRod.rodTransfer_def, transferCell_def,
    Matrix.SpecialLinearGroup.genFibTransfer_def,
    Matrix.SpecialLinearGroup.evalTransferWord_def, coe_list_prod_sl2, List.map_map]
  have heq :
      ((List.genFibWord m_fib l_fib n).reverse.map
        ((fun g : SL(2, ℝ) ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) ∘ fun b ↦
          if b then StructuredRod.rodElement E_A A_A ρ_A l_A hE_A hA_A hρ_A 0
          else StructuredRod.rodElement E_B A_B ρ_B l_B hE_B hA_B hρ_B 0)).prod =
        Matrix.of ![![1, c], ![0, 1]] := by
    rw [← hc]; exact congrArg List.prod (List.map_congr_left fun b _ ↦ by cases b <;> rfl)
  rw [heq, Matrix.trace_fin_two]; norm_num

private lemma rodElement_two_pi_mul (E A ρ l : ℝ) (k : ℕ)
    (hE : 0 < E) (hA : 0 < A) (hρ : 0 < ρ) (hl : 0 < l)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    StructuredRod.rodElement E A ρ ((k : ℝ) * l) hE hA hρ
        (sgn * (2 * Real.pi) / (Real.sqrt (StructuredRod.rodWaveCoeff E ρ) * l)) = 1 := by
  have hq : 0 < Real.sqrt (StructuredRod.rodWaveCoeff E ρ) := by
    rw [StructuredRod.rodWaveCoeff_def]; exact Real.sqrt_pos.mpr (div_pos hρ hE)
  have hω : sgn * (2 * Real.pi) / (Real.sqrt (StructuredRod.rodWaveCoeff E ρ) * l) ≠ 0 := by
    rcases hsgn with rfl | rfl <;>
      exact div_ne_zero (by simp [Real.pi_ne_zero]) (mul_ne_zero hq.ne' hl.ne')
  ext i j
  rw [StructuredRod.rodElement_apply_ne_zero E A ρ ((k : ℝ) * l) hE hA hρ hω]
  have harg : Real.sqrt (StructuredRod.rodWaveCoeff E ρ) *
      (sgn * (2 * Real.pi) / (Real.sqrt (StructuredRod.rodWaveCoeff E ρ) * l)) *
        ((k : ℝ) * l) = sgn * ((k : ℝ) * (2 * Real.pi)) := by
    field_simp [hq.ne', hl.ne']
  rw [harg]
  have hcos : Real.cos (sgn * ((k : ℝ) * (2 * Real.pi))) = 1 := by
    rcases hsgn with rfl | rfl
    · rw [one_mul, ← zero_add ((k : ℝ) * (2 * Real.pi)), Real.cos_add_nat_mul_two_pi]; simp
    · rw [neg_one_mul, ← zero_sub ((k : ℝ) * (2 * Real.pi)), Real.cos_sub_nat_mul_two_pi]; simp
  have hsin : Real.sin (sgn * ((k : ℝ) * (2 * Real.pi))) = 0 := by
    rcases hsgn with rfl | rfl
    · rw [one_mul, ← zero_add ((k : ℝ) * (2 * Real.pi)), Real.sin_add_nat_mul_two_pi]; simp
    · rw [neg_one_mul, ← zero_sub ((k : ℝ) * (2 * Real.pi)), Real.sin_sub_nat_mul_two_pi]; simp
  fin_cases i <;> fin_cases j <;> simp [hcos, hsin]

private lemma trace_rodTransfer_two_pi_div (m_fib l_fib k_A k_B n : ℕ)
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (hl : 0 < l) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ((StructuredRod.rodTransfer m_fib l_fib E A_A ρ ((k_A : ℝ) * l) hE hA_A hρ
        E A_B ρ ((k_B : ℝ) * l) hE hA_B hρ n
        (sgn * (2 * Real.pi) / (Real.sqrt (ρ / E) * l)) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
  have hA := rodElement_two_pi_mul E A_A ρ l k_A hE hA_A hρ hl sgn hsgn
  have hB := rodElement_two_pi_mul E A_B ρ l k_B hE hA_B hρ hl sgn hsgn
  rw [StructuredRod.rodWaveCoeff_def] at hA hB
  rw [StructuredRod.rodTransfer_def, transferCell_def,
    Matrix.SpecialLinearGroup.genFibTransfer_def,
    Matrix.SpecialLinearGroup.evalTransferWord_def]
  have hlist :
      ((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
        if b then StructuredRod.rodElement E A_A ρ ((k_A : ℝ) * l) hE hA_A hρ
          (sgn * (2 * Real.pi) / (Real.sqrt (ρ / E) * l))
        else StructuredRod.rodElement E A_B ρ ((k_B : ℝ) * l) hE hA_B hρ
          (sgn * (2 * Real.pi) / (Real.sqrt (ρ / E) * l))) =
        List.replicate (List.genFibWord m_fib l_fib n).length (1 : SL(2, ℝ)) := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    have hi : i < (List.genFibWord m_fib l_fib n).reverse.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_replicate]
    cases (List.genFibWord m_fib l_fib n).reverse[i]
    · exact hB
    · exact hA
  rw [hlist, List.prod_replicate, one_pow, Matrix.SpecialLinearGroup.coe_one,
    Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- **Spectral periodicity for commensurate structured rods**: when `E_A = E_B = E`,
`ρ_A = ρ_B = ρ`, and `l_A = k_A * l`, `l_B = k_B * l` (`k_A, k_B : ℕ`), shifting `ω` by
`2 π / (√(ρ / E) * l)` preserves `rodTraceSeq ... n ω` for all `m_fib, l_fib, n : ℕ` and
`ω : ℝ`. -/
theorem rodTraceSeq_commensurate_periodic (m_fib l_fib k_A k_B n : ℕ)
    {E A_A A_B ρ l : ℝ} (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ)
    (hl : 0 < l) (ω : ℝ) :
    StructuredRod.rodTraceSeq m_fib l_fib E A_A ρ ((k_A : ℝ) * l) hE hA_A hρ
        E A_B ρ ((k_B : ℝ) * l) hE hA_B hρ n (ω + 2 * Real.pi / (Real.sqrt (ρ / E) * l)) =
      StructuredRod.rodTraceSeq m_fib l_fib E A_A ρ ((k_A : ℝ) * l) hE hA_A hρ
        E A_B ρ ((k_B : ℝ) * l) hE hA_B hρ n ω := by
  rw [StructuredRod.rodTraceSeq_eq_trace_rodTransfer,
    StructuredRod.rodTraceSeq_eq_trace_rodTransfer]
  set q : ℝ := Real.sqrt (ρ / E)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hρ hE)
  set ω' : ℝ := ω + 2 * Real.pi / (q * l)
  let T := StructuredRod.rodTransfer m_fib l_fib E A_A ρ ((k_A : ℝ) * l) hE hA_A hρ
    E A_B ρ ((k_B : ℝ) * l) hE hA_B hρ n
  change ((T ω' : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
    ((T ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace
  by_cases hω : ω = 0
  · subst hω
    have hω' : ω' = 1 * (2 * Real.pi) / (q * l) := by simp [ω']
    dsimp only [T]; rw [hω', trace_rodTransfer_two_pi_div m_fib l_fib k_A k_B n hE hA_A hA_B hρ hl 1
        (Or.inl rfl), trace_rodTransfer_zero_freq]
  · by_cases hω' : ω' = 0
    · have hω_neg : ω = (-1) * (2 * Real.pi) / (q * l) := by
        dsimp [ω'] at hω'
        linarith [show (-1 : ℝ) * (2 * Real.pi) / (q * l) = -(2 * Real.pi / (q * l)) by ring]
      dsimp only [T]; rw [hω', trace_rodTransfer_zero_freq, hω_neg,
        trace_rodTransfer_two_pi_div m_fib l_fib k_A k_B n hE hA_A hA_B hρ hl (-1) (Or.inr rfl)]
    · have hconj : ∀ {u : ℝ}, u ≠ 0 → ((T u : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
          (((List.genFibWord m_fib l_fib n).reverse.map fun b ↦
            StructuredRod.canonicalConjugatedRod E (if b then A_A else A_B) ρ
              (q * u * ((if b then (k_A : ℝ) else (k_B : ℝ)) * l))).prod).trace := by
        intro u hu
        have htr : ((T u : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
            (diagScaleMat u⁻¹ * (T u : Matrix (Fin 2) (Fin 2) ℝ) * diagScaleMat u).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, diagScaleMat_mul_inv_self hu,
            Matrix.one_mul]
        dsimp only [T] at htr ⊢
        rw [htr, StructuredRod.rodTransfer_def, transferCell_def,
          Matrix.SpecialLinearGroup.genFibTransfer_def,
          Matrix.SpecialLinearGroup.evalTransferWord_def, coe_list_prod_sl2, List.map_map,
          list_prod_conj_diagScaleMat hu, List.map_map]
        congr 2; refine List.map_congr_left fun b _ ↦ ?_
        cases b <;>
          simp [conj_rodElement_eq_canonical E _ ρ _ hE _ hρ hu, StructuredRod.rodWaveCoeff_def, q]
      rw [hconj hω', hconj hω]
      congr 2; refine List.map_congr_left fun b _ ↦ ?_
      have harg : ∀ k : ℕ, q * ω' * ((k : ℝ) * l) =
          q * ω * ((k : ℝ) * l) + (k : ℝ) * (2 * Real.pi) := fun k ↦ by
        dsimp [ω']; field_simp [hq.ne', hl.ne']
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true,
        StructuredRod.canonicalConjugatedRod_def, harg, Real.cos_add_nat_mul_two_pi,
        Real.sin_add_nat_mul_two_pi]

private noncomputable def rodScaledMat (α s a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, b * s / α], ![c * α * s, d]]

private lemma rodScaledMat_mul {α s : ℝ} (hα : α ≠ 0) (hs : s ^ 2 = 3 / 4)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    rodScaledMat α s a₁ b₁ c₁ d₁ * rodScaledMat α s a₂ b₂ c₂ d₂ =
      rodScaledMat α s (a₁ * a₂ + b₁ * c₂ * (3 / 4)) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ * (3 / 4) + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, rodScaledMat, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · have hmul : (b₁ * s / α) * (c₂ * α * s) = b₁ * c₂ * s ^ 2 := by field_simp [hα]
    rw [hmul, hs]
  · field_simp [hα]
  · ring
  · have hmul : (c₁ * α * s) * (b₂ * s / α) = c₁ * b₂ * s ^ 2 := by field_simp [hα]
    rw [hmul, hs]

private lemma rodScaledMat_trace (α s a b c d : ℝ) :
    (rodScaledMat α s a b c d).trace = a + d := by
  rw [Matrix.trace_fin_two]
  rfl

private lemma rodScaledMat_one_one (α s a b c d : ℝ) :
    rodScaledMat α s a b c d 1 1 = d := rfl

/-- **Structured-rod quasicrystal and periodic-approximant benchmark witness**:
at `E = 3.3e9`, `ρ = 1140`, `4 A_A = A_B` with `A_B = 1.963e-3`, `l_A = 2 l_B = 0.07`, and
frequency `ω = π / (3 √(ρ / E) l_B)`:
1. The golden-mean traces satisfy `x_0 = 1`, `x_1 = -1`, `x_2 = -59 / 16`, `x_3 = 43 / 16`,
   `x_4 = -2281 / 256`, `x_5 = -82979 / 4096`.
2. Golden-mean trace growth holds from `N = 3`, placing `ω` in `\mathcal{S}_3`, `\mathcal{S}_4`,
   and `\mathcal{S}_5`, and yielding spectral gaps for all periodic approximants `T_n(\omega)^7`
   (`N_rep = 7`) and `T_n(\omega)^{N_rep}` (`n ≥ 3, N_rep ≥ 1`).
3. The 32-phase global quasicrystal transfer matrix `rodGlobalTransfer6` achieves strong
   attenuation `0 < transmissionCoeff < 10^{-5}`.
4. Symmetry `rodTraceSeq(-ω') = rodTraceSeq(ω')` and periodicity
   `rodTraceSeq(ω' + 2π / (√(ρ / E) l_B)) = rodTraceSeq(ω')` hold globally, alongside full
   canonical-configuration antiperiodicity at `l_A = l_B = 0.07`. -/
theorem rod_section5_canonical_witness :
    ∃ (E A_A A_B ρ l_A l_B : ℝ)
      (hE : 0 < E) (hA_A : 0 < A_A) (hA_B : 0 < A_B) (hρ : 0 < ρ),
      E = 3.3e9 ∧ ρ = 1140 ∧ A_B = 1.963e-3 ∧ 4 * A_A = A_B ∧
      l_A = 0.07 ∧ l_B = 0.035 ∧ l_A = 2 * l_B ∧ 0 < l_A ∧ 0 < l_B ∧
      let ω : ℝ := Real.pi / (3 * Real.sqrt (ρ / E) * l_B)
      let x := StructuredRod.rodTraceSeq 1 1 E A_A ρ l_A hE hA_A hρ
        E A_B ρ l_B hE hA_B hρ
      let T := StructuredRod.rodTransfer 1 1 E A_A ρ l_A hE hA_A hρ
        E A_B ρ l_B hE hA_B hρ
      let TG := rodGlobalTransfer6 E A_A ρ l_A hE hA_A hρ
        E A_B ρ l_B hE hA_B hρ ω
      x 0 ω = 1 ∧ x 1 ω = -1 ∧ x 2 ω = -(59 / 16 : ℝ) ∧
      x 3 ω = (43 / 16 : ℝ) ∧ x 4 ω = -(2281 / 256 : ℝ) ∧ x 5 ω = -(82979 / 4096 : ℝ) ∧
      (∀ n, 3 ≤ n → |x n ω| ≤ |x (n + 1) ω|) ∧
      ω ∈ superBandGap x 3 ∧ ω ∈ superBandGap x 4 ∧ ω ∈ superBandGap x 5 ∧
      (∀ n N_rep, 3 ≤ n → 1 ≤ N_rep →
        2 < |((periodicApproximantTransfer (T n) N_rep ω : SL(2, ℝ)) :
              Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
        ∀ {L : ℝ}, L ≠ 0 →
          ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
            complexTransfer (periodicApproximantTransfer (T n) N_rep ω) *ᵥ u =
              Complex.exp (Complex.I * K * L) • u) ∧
      (∀ n, 3 ≤ n →
        2 < |((periodicApproximantTransfer (T n) 7 ω : SL(2, ℝ)) :
              Matrix (Fin 2) (Fin 2) ℝ).trace|) ∧
      ((TG : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 ∧
        0 < transmissionCoeff TG ∧
        transmissionCoeff TG < (1 / 100000 : ℝ)) ∧
      (∀ m_fib l_fib n ω',
        StructuredRod.rodTraceSeq m_fib l_fib E A_A ρ l_A hE hA_A hρ
          E A_B ρ l_B hE hA_B hρ n (-ω') =
        StructuredRod.rodTraceSeq m_fib l_fib E A_A ρ l_A hE hA_A hρ
          E A_B ρ l_B hE hA_B hρ n ω') ∧
      (∀ m_fib l_fib n ω',
        StructuredRod.rodTraceSeq m_fib l_fib E A_A ρ l_A hE hA_A hρ
          E A_B ρ l_B hE hA_B hρ n (ω' + 2 * Real.pi / (Real.sqrt (ρ / E) * l_B)) =
        StructuredRod.rodTraceSeq m_fib l_fib E A_A ρ l_A hE hA_A hρ
          E A_B ρ l_B hE hA_B hρ n ω') ∧
      (∀ m_fib l_fib n ω',
        StructuredRod.rodTraceSeq m_fib l_fib E A_A ρ l_A hE hA_A hρ
          E A_B ρ l_A hE hA_B hρ n (ω' + Real.pi / (Real.sqrt (ρ / E) * l_A)) =
        (-1 : ℝ) ^ Nat.genFib m_fib l_fib n *
          StructuredRod.rodTraceSeq m_fib l_fib E A_A ρ l_A hE hA_A hρ
            E A_B ρ l_A hE hA_B hρ n ω') := by
  let E : ℝ := 3.3e9
  let ρ : ℝ := 1140
  let A_B : ℝ := 1.963e-3
  let A_A : ℝ := A_B / 4
  let l_A : ℝ := 0.07
  let l_B : ℝ := 0.035
  have hE : 0 < E := by norm_num [E]
  have hA_A : 0 < A_A := by norm_num [A_A, A_B]
  have hA_B : 0 < A_B := by norm_num [A_B]
  have hρ : 0 < ρ := by norm_num [ρ]
  have hl_A : 0 < l_A := by norm_num [l_A]
  have hl_B : 0 < l_B := by norm_num [l_B]
  refine ⟨E, A_A, A_B, ρ, l_A, l_B, hE, hA_A, hA_B, hρ, rfl, rfl, rfl, by norm_num [A_A, A_B],
    rfl, rfl, by norm_num [l_A, l_B], hl_A, hl_B, ?_⟩
  set ω : ℝ := Real.pi / (3 * Real.sqrt (ρ / E) * l_B)
  set q : ℝ := Real.sqrt (StructuredRod.rodWaveCoeff E ρ)
  have hq_eq : Real.sqrt (ρ / E) = q := by dsimp only [q]; rw [StructuredRod.rodWaveCoeff_def]
  have hq : 0 < q := by rw [← hq_eq]; exact Real.sqrt_pos.mpr (div_pos hρ hE)
  have hω_pos : 0 < ω := by dsimp only [ω]; rw [hq_eq]; positivity
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  set α : ℝ := E * A_A * q * ω
  have hα : α ≠ 0 := by positivity
  set s : ℝ := Real.sin (Real.pi / 3)
  have hs_sq : s ^ 2 = 3 / 4 := by
    dsimp only [s]; rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hargB : q * ω * l_B = Real.pi / 3 := by
    dsimp only [ω]; rw [hq_eq]; field_simp [hq.ne', hl_B.ne']
  have hargA : q * ω * l_A = Real.pi - Real.pi / 3 := by
    rw [show l_A = 2 * l_B by norm_num [l_A, l_B],
      show q * ω * (2 * l_B) = 2 * (q * ω * l_B) by ring, hargB]; ring
  let T := StructuredRod.rodTransfer 1 1 E A_A ρ l_A hE hA_A hρ E A_B ρ l_B hE hA_B hρ
  let x := StructuredRod.rodTraceSeq 1 1 E A_A ρ l_A hE hA_A hρ E A_B ρ l_B hE hA_B hρ
  have hT0 : (T 0 ω : Matrix (Fin 2) (Fin 2) ℝ) =
      rodScaledMat α s (1 / 2) (1 / 4) (-4) (1 / 2) := by
    dsimp only [T]
    rw [StructuredRod.rodTransfer_zero,
      StructuredRod.rodElement_apply_ne_zero _ _ _ _ hE hA_B hρ hω_ne]
    change Matrix.of _ = rodScaledMat α s (1 / 2) (1 / 4) (-4) (1 / 2)
    rw [hargB, Real.cos_pi_div_three]
    have hAB : E * A_B * Real.sqrt (StructuredRod.rodWaveCoeff E ρ) * ω = 4 * α := by
      change E * A_B * q * ω = 4 * α; dsimp only [α]
      rw [show A_B = 4 * A_A by norm_num [A_A, A_B]]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, rodScaledMat]
    · change s / (E * A_B * Real.sqrt (StructuredRod.rodWaveCoeff E ρ) * ω) = 1 / 4 * s / α
      rw [hAB]; ring
    · change -(E * A_B * ω * Real.sqrt (StructuredRod.rodWaveCoeff E ρ) * s) = -4 * α * s
      rw [show E * A_B * ω * Real.sqrt (StructuredRod.rodWaveCoeff E ρ) =
        E * A_B * Real.sqrt (StructuredRod.rodWaveCoeff E ρ) * ω by ring, hAB]; ring
  have hT1 : (T 1 ω : Matrix (Fin 2) (Fin 2) ℝ) =
      rodScaledMat α s (-1 / 2) 1 (-1) (-1 / 2) := by
    dsimp only [T]
    rw [StructuredRod.rodTransfer_one,
      StructuredRod.rodElement_apply_ne_zero _ _ _ _ hE hA_A hρ hω_ne]
    change Matrix.of _ = rodScaledMat α s (-1 / 2) 1 (-1) (-1 / 2)
    rw [hargA, Real.cos_pi_sub, Real.cos_pi_div_three, Real.sin_pi_sub]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, rodScaledMat]
    · norm_num
    · change s / (E * A_A * q * ω) = 1 * s / α; dsimp only [α]; ring
    · change -(E * A_A * ω * q * s) = -1 * α * s; dsimp only [α]; ring
    · norm_num
  have hT2 : (T 2 ω : Matrix (Fin 2) (Fin 2) ℝ) =
      rodScaledMat α s (-7 / 16) (3 / 8) (3 / 2) (-13 / 4) := by
    dsimp only [T]; rw [StructuredRod.rodTransfer_add_two, pow_one, pow_one,
      Matrix.SpecialLinearGroup.coe_mul, hT0, hT1, rodScaledMat_mul hα hs_sq]; norm_num
  have hT3 : (T 3 ω : Matrix (Fin 2) (Fin 2) ℝ) =
      rodScaledMat α s (43 / 32) (-55 / 16) (-5 / 16) (43 / 32) := by
    dsimp only [T]; rw [StructuredRod.rodTransfer_add_two, pow_one, pow_one,
      Matrix.SpecialLinearGroup.coe_mul, hT1, hT2, rodScaledMat_mul hα hs_sq]; norm_num
  have hT4 : (T 4 ω : Matrix (Fin 2) (Fin 2) ℝ) =
      rodScaledMat α s (-173 / 256) (257 / 128) (97 / 32) (-527 / 64) := by
    dsimp only [T]; rw [StructuredRod.rodTransfer_add_two, pow_one, pow_one,
      Matrix.SpecialLinearGroup.coe_mul, hT2, hT3, rodScaledMat_mul hα hs_sq]; norm_num
  have hT5 : (T 5 ω : Matrix (Fin 2) (Fin 2) ℝ) =
      rodScaledMat α s (-71459 / 8192) (126991 / 4096) (17549 / 4096) (-94499 / 8192) := by
    dsimp only [T]; rw [StructuredRod.rodTransfer_add_two, pow_one, pow_one,
      Matrix.SpecialLinearGroup.coe_mul, hT3, hT4, rodScaledMat_mul hα hs_sq]; norm_num
  have hT6 : (T 6 ω : Matrix (Fin 2) (Fin 2) ℝ) =
      rodScaledMat α s (12946343 / 1048576) (-23127843 / 524288)
        (-8089923 / 131072) (43377677 / 262144) := by
    dsimp only [T]; rw [StructuredRod.rodTransfer_add_two, pow_one, pow_one,
      Matrix.SpecialLinearGroup.coe_mul, hT4, hT5, rodScaledMat_mul hα hs_sq]; norm_num
  have hTG :
      (rodGlobalTransfer6 E A_A ρ l_A hE hA_A hρ E A_B ρ l_B hE hA_B hρ ω :
          Matrix (Fin 2) (Fin 2) ℝ) =
        rodScaledMat α s
          (-9629840185040883443 / 281474976710656) (-7421321156158394303 / 140737488355328)
          (6019184848762588607 / 35184372088832) (13916213456087963953 / 70368744177664) := by
    rw [rodGlobalTransfer6_eq_prod]; simp only [Matrix.SpecialLinearGroup.coe_mul]
    change (T 6 ω : Matrix (Fin 2) (Fin 2) ℝ) * (T 5 ω : Matrix (Fin 2) (Fin 2) ℝ) *
        (T 4 ω : Matrix (Fin 2) (Fin 2) ℝ) * (T 3 ω : Matrix (Fin 2) (Fin 2) ℝ) *
        (T 2 ω : Matrix (Fin 2) (Fin 2) ℝ) * (T 1 ω : Matrix (Fin 2) (Fin 2) ℝ) = _
    simp only [hT6, hT5, hT4, hT3, hT2, hT1, rodScaledMat_mul hα hs_sq]; norm_num
  have hx_tr : ∀ n, x n ω = ((T n ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := fun n ↦
    StructuredRod.rodTraceSeq_eq_trace_rodTransfer 1 1 E A_A ρ l_A hE hA_A hρ
      E A_B ρ l_B hE hA_B hρ n ω
  have hx0 : x 0 ω = 1 := by rw [hx_tr, hT0, rodScaledMat_trace]; norm_num
  have hx1 : x 1 ω = -1 := by rw [hx_tr, hT1, rodScaledMat_trace]; norm_num
  have hx2 : x 2 ω = -(59 / 16 : ℝ) := by rw [hx_tr, hT2, rodScaledMat_trace]; norm_num
  have hx3 : x 3 ω = (43 / 16 : ℝ) := by rw [hx_tr, hT3, rodScaledMat_trace]; norm_num
  have hx4 : x 4 ω = -(2281 / 256 : ℝ) := by rw [hx_tr, hT4, rodScaledMat_trace]; norm_num
  have hx5 : x 5 ω = -(82979 / 4096 : ℝ) := by rw [hx_tr, hT5, rodScaledMat_trace]; norm_num
  let trSeq := traceSeq 1 1 (StructuredRod.rodElement E A_A ρ l_A hE hA_A hρ)
    (StructuredRod.rodElement E A_B ρ l_B hE hA_B hρ)
  have hx_eq : ∀ n, trSeq n ω = x n ω := fun _ ↦ rfl
  have h0' : 2 < |trSeq 3 ω| := by rw [hx_eq, hx3]; norm_num
  have h1' : |trSeq 3 ω| ≤ |trSeq 4 ω| := by rw [hx_eq, hx_eq, hx3, hx4]; norm_num
  have h2' : |trSeq 4 ω| ≤ |trSeq 5 ω| := by rw [hx_eq, hx_eq, hx4, hx5]; norm_num
  obtain ⟨hmono_gt, hsbg3⟩ := golden_superBandGap_of_transfer _ _ 3 h0' h1' h2'
  have hsbg3' : ω ∈ superBandGap x 3 := fun n hn ↦ by
    dsimp only [x]; rw [StructuredRod.rodTraceSeq_def]
    exact (mem_superBandGap_iff _ _ _).mp hsbg3 n hn
  have hmono : ∀ n, 3 ≤ n → |x n ω| ≤ |x (n + 1) ω| := fun n hn ↦ by
    dsimp only [x]; rw [StructuredRod.rodTraceSeq_def, StructuredRod.rodTraceSeq_def]
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact h1'
    · exact hmono_gt n hlt
  have hper : ∀ n N_rep, 3 ≤ n → 1 ≤ N_rep →
      2 < |((periodicApproximantTransfer (T n) N_rep ω : SL(2, ℝ)) :
            Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
        ∀ {L : ℝ}, L ≠ 0 →
          ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
            complexTransfer (periodicApproximantTransfer (T n) N_rep ω) *ᵥ u =
              Complex.exp (Complex.I * K * L) • u := fun n N_rep hn hN ↦
    periodicApproximant_gap_of_two_lt_abs_trace _ hN
      (by rw [← hx_tr]; exact (mem_superBandGap_iff _ _ _).mp hsbg3' n hn)
  have hTG11 : (rodGlobalTransfer6 E A_A ρ l_A hE hA_A hρ E A_B ρ l_B hE hA_B hρ ω :
      Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 13916213456087963953 / 70368744177664 := by
    rw [hTG, rodScaledMat_one_one]
  have hTc : transmissionCoeff
      (rodGlobalTransfer6 E A_A ρ l_A hE hA_A hρ E A_B ρ l_B hE hA_B hρ ω) =
      70368744177664 / 13916213456087963953 := by
    rw [transmissionCoeff_def, hTG11]; norm_num
  refine ⟨hx0, hx1, hx2, hx3, hx4, hx5, hmono, hsbg3',
    superBandGap_mono (by omega) hsbg3', superBandGap_mono (by omega) hsbg3',
    hper, fun n hn ↦ (hper n 7 hn (by omega)).1,
    ⟨by rw [hTG11]; norm_num, by rw [hTc]; norm_num, by rw [hTc]; norm_num⟩,
    fun m_fib l_fib n ω' ↦ StructuredRod.rodTraceSeq_neg m_fib l_fib E A_A ρ l_A hE hA_A hρ
      E A_B ρ l_B hE hA_B hρ n ω',
    fun m_fib l_fib n ω' ↦ by
      have hcomm := rodTraceSeq_commensurate_periodic m_fib l_fib 2 1 n hE hA_A hA_B hρ hl_B ω'
      simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul,
        show (2 : ℝ) * l_B = l_A by norm_num [l_A, l_B]] using hcomm,
    fun m_fib l_fib n ω' ↦ StructuredRod.rodTraceSeq_canonical_antiperiodic m_fib l_fib n
      hE hA_A hA_B hρ hl_A ω'⟩

/-- **Mass-spring periodic-approximant benchmark witness**: for `k_A = 200`, `k_B = 100`,
`m_A = m_B = 1` at `ω = 50`, every periodic approximant `T_n(50)^{N_rep}` (`n ≥ 0, N_rep ≥ 1`)
for every `(m_fib, l_fib)` with `1 ≤ m_fib, 1 ≤ l_fib` lies in a spectral gap. -/
theorem massSpring_fig3_periodicApproximant_witness {m_fib l_fib : ℕ}
    (hm : 1 ≤ m_fib) (hl : 1 ≤ l_fib) (n N_rep : ℕ) (hN : 1 ≤ N_rep) :
    2 < |((periodicApproximantTransfer
          (MassSpring.massSpringTransfer m_fib l_fib 1 1 200 100
            (by norm_num) (by norm_num) n) N_rep 50 : SL(2, ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ∀ {L : ℝ}, L ≠ 0 →
        ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
          complexTransfer (periodicApproximantTransfer
            (MassSpring.massSpringTransfer m_fib l_fib 1 1 200 100
              (by norm_num) (by norm_num) n) N_rep 50) *ᵥ u =
            Complex.exp (Complex.I * K * L) • u := by
  have h50 := (MassSpring.massSpring_fig3_witness hm hl).2
  have htr : 2 < |((MassSpring.massSpringTransfer m_fib l_fib 1 1 200 100
      (by norm_num) (by norm_num) n 50 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [← MassSpring.massSpringTraceSeq_eq_trace_massSpringTransfer]
    exact (mem_superBandGap_iff _ _ _).mp h50 n (Nat.zero_le n)
  exact periodicApproximant_gap_of_two_lt_abs_trace _ hN htr

/-- **Joint non-commuting `SL(2, ℝ)` periodic-approximant witness**: lifts the non-commuting
`SL(2, ℝ)` witness `sl2_growth_conditions_witness` across all four tiling families (golden `N = 0`,
silver `N = 0`, precious `m = 3, N = 1`, and metal `l = 2, N = 0`) to spectral gaps for all
periodic approximants `T_n(1)^{N_rep}` (`N_rep ≥ 1`) via
`periodicApproximant_superBandGap_persistence`. -/
theorem sl2_periodicApproximant_joint_witness :
    ∃ T_A T_B : ℝ → SL(2, ℝ),
      T_A 1 * T_B 1 ≠ T_B 1 * T_A 1 ∧
      (∀ n N_rep, 0 ≤ n → 1 ≤ N_rep →
        2 < |((periodicApproximantTransfer (transferCell 1 1 T_A T_B n) N_rep 1 : SL(2, ℝ)) :
              Matrix (Fin 2) (Fin 2) ℝ).trace|) ∧
      (∀ n N_rep, 0 ≤ n → 1 ≤ N_rep →
        2 < |((periodicApproximantTransfer (transferCell 2 1 T_A T_B n) N_rep 1 : SL(2, ℝ)) :
              Matrix (Fin 2) (Fin 2) ℝ).trace|) ∧
      (∀ n N_rep, 1 ≤ n → 1 ≤ N_rep →
        2 < |((periodicApproximantTransfer (transferCell 3 1 T_A T_B n) N_rep 1 : SL(2, ℝ)) :
              Matrix (Fin 2) (Fin 2) ℝ).trace|) ∧
      (∀ n N_rep, 0 ≤ n → 1 ≤ N_rep →
        2 < |((periodicApproximantTransfer (transferCell 1 2 T_A T_B n) N_rep 1 : SL(2, ℝ)) :
              Matrix (Fin 2) (Fin 2) ℝ).trace|) := by
  obtain ⟨T_A, T_B, hnc, hgold, hsilv, hprec, hmet⟩ := sl2_growth_conditions_witness
  exact ⟨T_A, T_B, hnc,
    fun _ _ hn hN ↦ (periodicApproximant_superBandGap_persistence 1 1 0 T_A T_B hgold.2 hn hN).1,
    fun _ _ hn hN ↦ (periodicApproximant_superBandGap_persistence 2 1 0 T_A T_B hsilv.2 hn hN).1,
    fun _ _ hn hN ↦ (periodicApproximant_superBandGap_persistence 3 1 1 T_A T_B hprec.2 hn hN).1,
    fun _ _ hn hN ↦ (periodicApproximant_superBandGap_persistence 1 2 0 T_A T_B hmet.2 hn hN).1⟩

end CommensurateAndWitnesses

end Papers.arxiv_2302_10063.PeriodicApproximants
