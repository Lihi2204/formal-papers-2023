module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark E. AlSukaiti, Nafaa Chbili, "Alexander
   and Jones Polynomials of weaving 3-braid links and Whitney rank polynomials of Lucas
   lattice", arXiv:2303.11398, https://arxiv.org/abs/2303.11398v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11398.AlexanderTrapezoidal
public import PaperLib.KnotTheory.Braid.ThreeStrandJones
public import PaperLib.KnotTheory.PDCode.Benchmarks

import PaperLib.KnotTheory.RandomDiagram.AlexanderDeterminant
import Mathlib.Tactic.NormNum

/-!
# Figure 1 Table Verification and Fox's Trapezoidal Conjecture (Conjecture 1.1)

This module formalizes Figure 1 and the specialization of Conjecture 1.1
(`\label{conj}`, `KnotTheory.FoxTrapezoidalConjecture`) in AlSukaiti–Chbili (`arXiv:2303.11398`):

- `weavingAlexanderCoeff_table_n1_to_n10`: exact verification of all nine rows ($n = 1, \dots, 9$)
  displayed in Figure 1 together with the $n = 10$ row referenced in its
  caption.
- `normalizedBurauAlexander_weavingLink_T1_eq_sum`,
  `normalizedBurauAlexander_weavingLink_eq_sum_ring`, and
  `shift_mul_normalizedBurauAlexander_weavingLink_eq_sum_ring`: integral Laurent-polynomial and
  commutative-ring identities expressing $\Delta^{\mathrm{Bur}}(W(3,n), u)$ and
  $(-u^2)^{n-1} \Delta^{\mathrm{Bur}}(W(3,n), u)$ in the alternating-sign convention of
  Conjecture 1.1.
- `foxTrapezoidalConjecture_implies_weavingAlexander_trapezoidal`,
  `foxTrapezoidalConjecture_implies_weavingAlexander_unimodal`,
  `isTrapezoidalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture`, and
  `isUnimodalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture`: conditional specializations of
  `KnotTheory.FoxTrapezoidalConjecture` to planar alternating knot diagrams representing $W(3,n)$
  (both existentially and directly for `weavingAlexanderCoeff n`; when $3 \nmid n$, e.g., $W(3,2)$
  is the figure-eight knot $4_1$).
- `normalizedAlexanderPoly_figureEightPDCode_eq_weaving` and
  `foxTrapezoidalConjecture_weaving_nonvacuous`: explicit verification for the figure-eight knot
  diagram `TauCeti.OrientedPDCode.figureEightPDCode` ($m = 4, n = 2$) showing that the hypotheses
  of the Conjecture 1.1 specialization are non-vacuously satisfied.
-/

@[expose] public section

namespace Papers.arxiv_2303_11398

open Polynomial LaurentPolynomial PaperLib.KnotTheory PaperLib.LaurentPolynomial

/-- **Figure 1 verification**: explicit table of the Alexander polynomial
coefficients $(\alpha_{n,0}, \dots, \alpha_{n,2n-2})$ for $n = 1, \dots, 10$. -/
theorem weavingAlexanderCoeff_table_n1_to_n10 :
    (List.ofFn fun k : Fin 1 ↦ weavingAlexanderCoeff 1 k) = [1] ∧
    (List.ofFn fun k : Fin 3 ↦ weavingAlexanderCoeff 2 k) = [1, 3, 1] ∧
    (List.ofFn fun k : Fin 5 ↦ weavingAlexanderCoeff 3 k) = [1, 4, 6, 4, 1] ∧
    (List.ofFn fun k : Fin 7 ↦ weavingAlexanderCoeff 4 k) = [1, 5, 10, 13, 10, 5, 1] ∧
    (List.ofFn fun k : Fin 9 ↦ weavingAlexanderCoeff 5 k) = [1, 6, 15, 24, 29, 24, 15, 6, 1] ∧
    (List.ofFn fun k : Fin 11 ↦ weavingAlexanderCoeff 6 k) =
      [1, 7, 21, 40, 58, 66, 58, 40, 21, 7, 1] ∧
    (List.ofFn fun k : Fin 13 ↦ weavingAlexanderCoeff 7 k) =
      [1, 8, 28, 62, 104, 140, 155, 140, 104, 62, 28, 8, 1] ∧
    (List.ofFn fun k : Fin 15 ↦ weavingAlexanderCoeff 8 k) =
      [1, 9, 36, 91, 173, 266, 341, 371, 341, 266, 173, 91, 36, 9, 1] ∧
    (List.ofFn fun k : Fin 17 ↦ weavingAlexanderCoeff 9 k) =
      [1, 10, 45, 128, 272, 468, 676, 838, 900, 838, 676, 468, 272, 128, 45, 10, 1] ∧
    (List.ofFn fun k : Fin 19 ↦ weavingAlexanderCoeff 10 k) =
      [1, 11, 55, 174, 409, 777, 1243, 1716, 2073, 2207,
       2073, 1716, 1243, 777, 409, 174, 55, 11, 1] := by
  have ha0 (n : ℕ) (hn : 1 ≤ n) : weavingAlexanderCoeff n 0 = 1 := by
    have h := weavingAlexanderCoeff_add_prev_three hn 0
    simpa [foldedLucasWhitneyCoeff_zero_right hn] using h
  have ha1_0 := ha0 1 (by omega)
  have ha2_0 := ha0 2 (by omega)
  have ha3_0 := ha0 3 (by omega)
  have ha4_0 := ha0 4 (by omega)
  have ha5_0 := ha0 5 (by omega)
  have ha6_0 := ha0 6 (by omega)
  have ha7_0 := ha0 7 (by omega)
  have ha8_0 := ha0 8 (by omega)
  have ha9_0 := ha0 9 (by omega)
  have ha10_0 := ha0 10 (by omega)
  have hf21 : foldedLucasWhitneyCoeff 2 1 = 3 := by
    rw [foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : 1 < 2),
      lucasWhitneyNumber_one_right 1, lucasWhitneyNumber_zero_right 1]
    norm_num
  have ha21 : weavingAlexanderCoeff 2 1 = 3 := by
    have h := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ 2) 1
    simpa [hf21] using h
  have ha22 : weavingAlexanderCoeff 2 2 = 1 := by
    simpa [ha2_0] using weavingAlexanderCoeff_symm (by omega : 1 ≤ 2) (k := 0) (by omega)
  have hrec (n k : ℕ) (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) :
      weavingAlexanderCoeff n k =
        weavingAlexanderCoeff (n - 1) k + weavingAlexanderCoeff (n - 1) (k - 1) +
          weavingAlexanderCoeff (n - 1) (k - 2) - weavingAlexanderCoeff (n - 2) (k - 2) +
          (if k = n - 1 then 2 else 0) := by
    have h := weavingAlexanderCoeff_recurrence hn hkn
    rw [ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 1)] at h
    exact h
  have hrec1 (n : ℕ) (hn : 3 ≤ n) :
      weavingAlexanderCoeff n 1 =
        weavingAlexanderCoeff (n - 1) 1 + weavingAlexanderCoeff (n - 1) 0 := by
    have h := weavingAlexanderCoeff_recurrence hn (by omega : 1 ≤ n - 1)
    simpa using h
  have hsym (n k m : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n - 2) (hm : 2 * n - 2 - k = m) :
      weavingAlexanderCoeff n m = weavingAlexanderCoeff n k :=
    hm ▸ weavingAlexanderCoeff_symm hn hk
  have r1 : (List.ofFn fun k : Fin 1 ↦ weavingAlexanderCoeff 1 k) = [1] := by
    simp [List.ofFn_succ, ha1_0]
  have r2 : (List.ofFn fun k : Fin 3 ↦ weavingAlexanderCoeff 2 k) = [1, 3, 1] := by
    simp [List.ofFn_succ, ha2_0, ha21, ha22]
  have ha31 : weavingAlexanderCoeff 3 1 = 4 := by
    rw [hrec1 3 (by omega)]; norm_num [ha21, ha2_0]
  have ha32 : weavingAlexanderCoeff 3 2 = 6 := by
    rw [hrec 3 2 (by omega) (by omega) (by omega)]; norm_num [ha22, ha21, ha2_0, ha1_0]
  have ha33 : weavingAlexanderCoeff 3 3 = 4 := (hsym 3 1 3 (by omega) (by omega) rfl).trans ha31
  have ha34 : weavingAlexanderCoeff 3 4 = 1 := (hsym 3 0 4 (by omega) (by omega) rfl).trans ha3_0
  have r3 : (List.ofFn fun k : Fin 5 ↦ weavingAlexanderCoeff 3 k) = [1, 4, 6, 4, 1] := by
    simp [List.ofFn_succ, ha3_0, ha31, ha32, ha33, ha34]
  have ha41 : weavingAlexanderCoeff 4 1 = 5 := by
    rw [hrec1 4 (by omega)]; norm_num [ha31, ha3_0]
  have ha42 : weavingAlexanderCoeff 4 2 = 10 := by
    rw [hrec 4 2 (by omega) (by omega) (by omega)]; norm_num [ha32, ha31, ha3_0, ha2_0]
  have ha43 : weavingAlexanderCoeff 4 3 = 13 := by
    rw [hrec 4 3 (by omega) (by omega) (by omega)]; norm_num [ha33, ha32, ha31, ha21]
  have ha44 : weavingAlexanderCoeff 4 4 = 10 := (hsym 4 2 4 (by omega) (by omega) rfl).trans ha42
  have ha45 : weavingAlexanderCoeff 4 5 = 5 := (hsym 4 1 5 (by omega) (by omega) rfl).trans ha41
  have ha46 : weavingAlexanderCoeff 4 6 = 1 := (hsym 4 0 6 (by omega) (by omega) rfl).trans ha4_0
  have r4 : (List.ofFn fun k : Fin 7 ↦ weavingAlexanderCoeff 4 k) = [1, 5, 10, 13, 10, 5, 1] := by
    simp [List.ofFn_succ, ha4_0, ha41, ha42, ha43, ha44, ha45, ha46]
  have ha51 : weavingAlexanderCoeff 5 1 = 6 := by
    rw [hrec1 5 (by omega)]; norm_num [ha41, ha4_0]
  have ha52 : weavingAlexanderCoeff 5 2 = 15 := by
    rw [hrec 5 2 (by omega) (by omega) (by omega)]; norm_num [ha42, ha41, ha4_0, ha3_0]
  have ha53 : weavingAlexanderCoeff 5 3 = 24 := by
    rw [hrec 5 3 (by omega) (by omega) (by omega)]; norm_num [ha43, ha42, ha41, ha31]
  have ha54 : weavingAlexanderCoeff 5 4 = 29 := by
    rw [hrec 5 4 (by omega) (by omega) (by omega)]; norm_num [ha44, ha43, ha42, ha32]
  have ha55 : weavingAlexanderCoeff 5 5 = 24 := (hsym 5 3 5 (by omega) (by omega) rfl).trans ha53
  have ha56 : weavingAlexanderCoeff 5 6 = 15 := (hsym 5 2 6 (by omega) (by omega) rfl).trans ha52
  have ha57 : weavingAlexanderCoeff 5 7 = 6 := (hsym 5 1 7 (by omega) (by omega) rfl).trans ha51
  have ha58 : weavingAlexanderCoeff 5 8 = 1 := (hsym 5 0 8 (by omega) (by omega) rfl).trans ha5_0
  have r5 : (List.ofFn fun k : Fin 9 ↦ weavingAlexanderCoeff 5 k) =
      [1, 6, 15, 24, 29, 24, 15, 6, 1] := by
    simp [List.ofFn_succ, ha5_0, ha51, ha52, ha53, ha54, ha55, ha56, ha57, ha58]
  have ha61 : weavingAlexanderCoeff 6 1 = 7 := by
    rw [hrec1 6 (by omega)]; norm_num [ha51, ha5_0]
  have ha62 : weavingAlexanderCoeff 6 2 = 21 := by
    rw [hrec 6 2 (by omega) (by omega) (by omega)]; norm_num [ha52, ha51, ha5_0, ha4_0]
  have ha63 : weavingAlexanderCoeff 6 3 = 40 := by
    rw [hrec 6 3 (by omega) (by omega) (by omega)]; norm_num [ha53, ha52, ha51, ha41]
  have ha64 : weavingAlexanderCoeff 6 4 = 58 := by
    rw [hrec 6 4 (by omega) (by omega) (by omega)]; norm_num [ha54, ha53, ha52, ha42]
  have ha65 : weavingAlexanderCoeff 6 5 = 66 := by
    rw [hrec 6 5 (by omega) (by omega) (by omega)]; norm_num [ha55, ha54, ha53, ha43]
  have ha66 : weavingAlexanderCoeff 6 6 = 58 := (hsym 6 4 6 (by omega) (by omega) rfl).trans ha64
  have ha67 : weavingAlexanderCoeff 6 7 = 40 := (hsym 6 3 7 (by omega) (by omega) rfl).trans ha63
  have ha68 : weavingAlexanderCoeff 6 8 = 21 := (hsym 6 2 8 (by omega) (by omega) rfl).trans ha62
  have ha69 : weavingAlexanderCoeff 6 9 = 7 := (hsym 6 1 9 (by omega) (by omega) rfl).trans ha61
  have ha6_10 : weavingAlexanderCoeff 6 10 = 1 :=
    (hsym 6 0 10 (by omega) (by omega) rfl).trans ha6_0
  have r6 : (List.ofFn fun k : Fin 11 ↦ weavingAlexanderCoeff 6 k) =
      [1, 7, 21, 40, 58, 66, 58, 40, 21, 7, 1] := by
    simp [List.ofFn_succ, ha6_0, ha61, ha62, ha63, ha64, ha65, ha66, ha67, ha68, ha69, ha6_10]
  have ha71 : weavingAlexanderCoeff 7 1 = 8 := by
    rw [hrec1 7 (by omega)]; norm_num [ha61, ha6_0]
  have ha72 : weavingAlexanderCoeff 7 2 = 28 := by
    rw [hrec 7 2 (by omega) (by omega) (by omega)]; norm_num [ha62, ha61, ha6_0, ha5_0]
  have ha73 : weavingAlexanderCoeff 7 3 = 62 := by
    rw [hrec 7 3 (by omega) (by omega) (by omega)]; norm_num [ha63, ha62, ha61, ha51]
  have ha74 : weavingAlexanderCoeff 7 4 = 104 := by
    rw [hrec 7 4 (by omega) (by omega) (by omega)]; norm_num [ha64, ha63, ha62, ha52]
  have ha75 : weavingAlexanderCoeff 7 5 = 140 := by
    rw [hrec 7 5 (by omega) (by omega) (by omega)]; norm_num [ha65, ha64, ha63, ha53]
  have ha76 : weavingAlexanderCoeff 7 6 = 155 := by
    rw [hrec 7 6 (by omega) (by omega) (by omega)]; norm_num [ha66, ha65, ha64, ha54]
  have ha77 : weavingAlexanderCoeff 7 7 = 140 := (hsym 7 5 7 (by omega) (by omega) rfl).trans ha75
  have ha78 : weavingAlexanderCoeff 7 8 = 104 := (hsym 7 4 8 (by omega) (by omega) rfl).trans ha74
  have ha79 : weavingAlexanderCoeff 7 9 = 62 := (hsym 7 3 9 (by omega) (by omega) rfl).trans ha73
  have ha7_10 : weavingAlexanderCoeff 7 10 = 28 :=
    (hsym 7 2 10 (by omega) (by omega) rfl).trans ha72
  have ha7_11 : weavingAlexanderCoeff 7 11 = 8 :=
    (hsym 7 1 11 (by omega) (by omega) rfl).trans ha71
  have ha7_12 : weavingAlexanderCoeff 7 12 = 1 :=
    (hsym 7 0 12 (by omega) (by omega) rfl).trans ha7_0
  have r7 : (List.ofFn fun k : Fin 13 ↦ weavingAlexanderCoeff 7 k) =
      [1, 8, 28, 62, 104, 140, 155, 140, 104, 62, 28, 8, 1] := by
    simp [List.ofFn_succ, ha7_0, ha71, ha72, ha73, ha74, ha75, ha76,
      ha77, ha78, ha79, ha7_10, ha7_11, ha7_12]
  have ha81 : weavingAlexanderCoeff 8 1 = 9 := by
    rw [hrec1 8 (by omega)]; norm_num [ha71, ha7_0]
  have ha82 : weavingAlexanderCoeff 8 2 = 36 := by
    rw [hrec 8 2 (by omega) (by omega) (by omega)]; norm_num [ha72, ha71, ha7_0, ha6_0]
  have ha83 : weavingAlexanderCoeff 8 3 = 91 := by
    rw [hrec 8 3 (by omega) (by omega) (by omega)]; norm_num [ha73, ha72, ha71, ha61]
  have ha84 : weavingAlexanderCoeff 8 4 = 173 := by
    rw [hrec 8 4 (by omega) (by omega) (by omega)]; norm_num [ha74, ha73, ha72, ha62]
  have ha85 : weavingAlexanderCoeff 8 5 = 266 := by
    rw [hrec 8 5 (by omega) (by omega) (by omega)]; norm_num [ha75, ha74, ha73, ha63]
  have ha86 : weavingAlexanderCoeff 8 6 = 341 := by
    rw [hrec 8 6 (by omega) (by omega) (by omega)]; norm_num [ha76, ha75, ha74, ha64]
  have ha87 : weavingAlexanderCoeff 8 7 = 371 := by
    rw [hrec 8 7 (by omega) (by omega) (by omega)]; norm_num [ha77, ha76, ha75, ha65]
  have ha88 : weavingAlexanderCoeff 8 8 = 341 := (hsym 8 6 8 (by omega) (by omega) rfl).trans ha86
  have ha89 : weavingAlexanderCoeff 8 9 = 266 := (hsym 8 5 9 (by omega) (by omega) rfl).trans ha85
  have ha8_10 : weavingAlexanderCoeff 8 10 = 173 :=
    (hsym 8 4 10 (by omega) (by omega) rfl).trans ha84
  have ha8_11 : weavingAlexanderCoeff 8 11 = 91 :=
    (hsym 8 3 11 (by omega) (by omega) rfl).trans ha83
  have ha8_12 : weavingAlexanderCoeff 8 12 = 36 :=
    (hsym 8 2 12 (by omega) (by omega) rfl).trans ha82
  have ha8_13 : weavingAlexanderCoeff 8 13 = 9 :=
    (hsym 8 1 13 (by omega) (by omega) rfl).trans ha81
  have ha8_14 : weavingAlexanderCoeff 8 14 = 1 :=
    (hsym 8 0 14 (by omega) (by omega) rfl).trans ha8_0
  have r8 : (List.ofFn fun k : Fin 15 ↦ weavingAlexanderCoeff 8 k) =
      [1, 9, 36, 91, 173, 266, 341, 371, 341, 266, 173, 91, 36, 9, 1] := by
    simp [List.ofFn_succ, ha8_0, ha81, ha82, ha83, ha84, ha85, ha86, ha87,
      ha88, ha89, ha8_10, ha8_11, ha8_12, ha8_13, ha8_14]
  have ha91 : weavingAlexanderCoeff 9 1 = 10 := by
    rw [hrec1 9 (by omega)]; norm_num [ha81, ha8_0]
  have ha92 : weavingAlexanderCoeff 9 2 = 45 := by
    rw [hrec 9 2 (by omega) (by omega) (by omega)]; norm_num [ha82, ha81, ha8_0, ha7_0]
  have ha93 : weavingAlexanderCoeff 9 3 = 128 := by
    rw [hrec 9 3 (by omega) (by omega) (by omega)]; norm_num [ha83, ha82, ha81, ha71]
  have ha94 : weavingAlexanderCoeff 9 4 = 272 := by
    rw [hrec 9 4 (by omega) (by omega) (by omega)]; norm_num [ha84, ha83, ha82, ha72]
  have ha95 : weavingAlexanderCoeff 9 5 = 468 := by
    rw [hrec 9 5 (by omega) (by omega) (by omega)]; norm_num [ha85, ha84, ha83, ha73]
  have ha96 : weavingAlexanderCoeff 9 6 = 676 := by
    rw [hrec 9 6 (by omega) (by omega) (by omega)]; norm_num [ha86, ha85, ha84, ha74]
  have ha97 : weavingAlexanderCoeff 9 7 = 838 := by
    rw [hrec 9 7 (by omega) (by omega) (by omega)]; norm_num [ha87, ha86, ha85, ha75]
  have ha98 : weavingAlexanderCoeff 9 8 = 900 := by
    rw [hrec 9 8 (by omega) (by omega) (by omega)]; norm_num [ha88, ha87, ha86, ha76]
  have ha99 : weavingAlexanderCoeff 9 9 = 838 := (hsym 9 7 9 (by omega) (by omega) rfl).trans ha97
  have ha9_10 : weavingAlexanderCoeff 9 10 = 676 :=
    (hsym 9 6 10 (by omega) (by omega) rfl).trans ha96
  have ha9_11 : weavingAlexanderCoeff 9 11 = 468 :=
    (hsym 9 5 11 (by omega) (by omega) rfl).trans ha95
  have ha9_12 : weavingAlexanderCoeff 9 12 = 272 :=
    (hsym 9 4 12 (by omega) (by omega) rfl).trans ha94
  have ha9_13 : weavingAlexanderCoeff 9 13 = 128 :=
    (hsym 9 3 13 (by omega) (by omega) rfl).trans ha93
  have ha9_14 : weavingAlexanderCoeff 9 14 = 45 :=
    (hsym 9 2 14 (by omega) (by omega) rfl).trans ha92
  have ha9_15 : weavingAlexanderCoeff 9 15 = 10 :=
    (hsym 9 1 15 (by omega) (by omega) rfl).trans ha91
  have ha9_16 : weavingAlexanderCoeff 9 16 = 1 :=
    (hsym 9 0 16 (by omega) (by omega) rfl).trans ha9_0
  have r9 : (List.ofFn fun k : Fin 17 ↦ weavingAlexanderCoeff 9 k) =
      [1, 10, 45, 128, 272, 468, 676, 838, 900, 838, 676, 468, 272, 128, 45, 10, 1] := by
    simp [List.ofFn_succ, ha9_0, ha91, ha92, ha93, ha94, ha95, ha96, ha97, ha98,
      ha99, ha9_10, ha9_11, ha9_12, ha9_13, ha9_14, ha9_15, ha9_16]
  have ha10_1 : weavingAlexanderCoeff 10 1 = 11 := by
    rw [hrec1 10 (by omega)]; norm_num [ha91, ha9_0]
  have ha10_2 : weavingAlexanderCoeff 10 2 = 55 := by
    rw [hrec 10 2 (by omega) (by omega) (by omega)]; norm_num [ha92, ha91, ha9_0, ha8_0]
  have ha10_3 : weavingAlexanderCoeff 10 3 = 174 := by
    rw [hrec 10 3 (by omega) (by omega) (by omega)]; norm_num [ha93, ha92, ha91, ha81]
  have ha10_4 : weavingAlexanderCoeff 10 4 = 409 := by
    rw [hrec 10 4 (by omega) (by omega) (by omega)]; norm_num [ha94, ha93, ha92, ha82]
  have ha10_5 : weavingAlexanderCoeff 10 5 = 777 := by
    rw [hrec 10 5 (by omega) (by omega) (by omega)]; norm_num [ha95, ha94, ha93, ha83]
  have ha10_6 : weavingAlexanderCoeff 10 6 = 1243 := by
    rw [hrec 10 6 (by omega) (by omega) (by omega)]; norm_num [ha96, ha95, ha94, ha84]
  have ha10_7 : weavingAlexanderCoeff 10 7 = 1716 := by
    rw [hrec 10 7 (by omega) (by omega) (by omega)]; norm_num [ha97, ha96, ha95, ha85]
  have ha10_8 : weavingAlexanderCoeff 10 8 = 2073 := by
    rw [hrec 10 8 (by omega) (by omega) (by omega)]; norm_num [ha98, ha97, ha96, ha86]
  have ha10_9 : weavingAlexanderCoeff 10 9 = 2207 := by
    rw [hrec 10 9 (by omega) (by omega) (by omega)]; norm_num [ha99, ha98, ha97, ha87]
  have ha10_10 : weavingAlexanderCoeff 10 10 = 2073 :=
    (hsym 10 8 10 (by omega) (by omega) rfl).trans ha10_8
  have ha10_11 : weavingAlexanderCoeff 10 11 = 1716 :=
    (hsym 10 7 11 (by omega) (by omega) rfl).trans ha10_7
  have ha10_12 : weavingAlexanderCoeff 10 12 = 1243 :=
    (hsym 10 6 12 (by omega) (by omega) rfl).trans ha10_6
  have ha10_13 : weavingAlexanderCoeff 10 13 = 777 :=
    (hsym 10 5 13 (by omega) (by omega) rfl).trans ha10_5
  have ha10_14 : weavingAlexanderCoeff 10 14 = 409 :=
    (hsym 10 4 14 (by omega) (by omega) rfl).trans ha10_4
  have ha10_15 : weavingAlexanderCoeff 10 15 = 174 :=
    (hsym 10 3 15 (by omega) (by omega) rfl).trans ha10_3
  have ha10_16 : weavingAlexanderCoeff 10 16 = 55 :=
    (hsym 10 2 16 (by omega) (by omega) rfl).trans ha10_2
  have ha10_17 : weavingAlexanderCoeff 10 17 = 11 :=
    (hsym 10 1 17 (by omega) (by omega) rfl).trans ha10_1
  have ha10_18 : weavingAlexanderCoeff 10 18 = 1 :=
    (hsym 10 0 18 (by omega) (by omega) rfl).trans ha10_0
  have r10 : (List.ofFn fun k : Fin 19 ↦ weavingAlexanderCoeff 10 k) =
      [1, 11, 55, 174, 409, 777, 1243, 1716, 2073, 2207,
       2073, 1716, 1243, 777, 409, 174, 55, 11, 1] := by
    simp [List.ofFn_succ, ha10_0, ha10_1, ha10_2, ha10_3, ha10_4, ha10_5, ha10_6,
      ha10_7, ha10_8, ha10_9, ha10_10, ha10_11, ha10_12, ha10_13, ha10_14, ha10_15, ha10_16,
      ha10_17, ha10_18]
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩

/-- Integral Laurent-polynomial identity expressing $\Delta^{\mathrm{Bur}}(W(3,n), T)$ in the
alternating-sign convention of Conjecture 1.1 (`KnotTheory.FoxTrapezoidalConjecture`), with
$t = T^2$ relating the Burau variable $T$ to the Alexander variable $t$. -/
theorem normalizedBurauAlexander_weavingLink_T1_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    (weavingLink n).normalizedBurauAlexander (LaurentPolynomial.genericUnit ℤ) =
      ((-1 : ℤ) ^ (n - 1)) •
        ∑ k : Fin (2 * (n - 1) + 1),
          LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
            LaurentPolynomial.T (2 * ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) := by
  let T1 : (LaurentPolynomial ℤ)ˣ := LaurentPolynomial.genericUnit ℤ
  let lhs : LaurentPolynomial ℤ := (weavingLink n).normalizedBurauAlexander T1
  let rhs : LaurentPolynomial ℤ :=
    ((-1 : ℤ) ^ (n - 1)) •
      ∑ k : Fin (2 * (n - 1) + 1),
        LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
          LaurentPolynomial.T (2 * ((k : ℤ) - ((n - 1 : ℕ) : ℤ)))
  have heval_eq (q : ℚˣ) :
      LaurentPolynomial.eval₂ (Int.castRingHom ℚ) q lhs =
        LaurentPolynomial.eval₂ (Int.castRingHom ℚ) q rhs := by
    let ψ : LaurentPolynomial ℤ →+* ℚ := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) q
    have hψ_T1 : Units.map ψ.toMonoidHom T1 = q := by
      ext
      simp [ψ, T1, LaurentPolynomial.genericUnit_val]
    have h1 : ψ lhs = (weavingLink n).normalizedBurauAlexander q := by
      dsimp only [lhs]
      rw [TauCeti.MarkovBraid.map_normalizedBurauAlexander ψ, hψ_T1]
    have hlen : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    rw [show LaurentPolynomial.eval₂ (Int.castRingHom ℚ) q lhs = ψ lhs from rfl, h1,
      normalizedBurauAlexander_weavingLink_eq_sum (F := ℚ) hn q, hlen, ← Fin.sum_univ_eq_sum_range]
    change _ = ψ rhs
    dsimp only [rhs]
    rw [zsmul_eq_mul, map_mul, map_intCast, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ψ, map_mul, eq_intCast, map_pow, map_neg, map_one,
      LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
    have hT1_val : (((q ^ 2 : ℚˣ) : ℚ)) = (q : ℚ) ^ 2 := Units.val_pow_eq_pow_val q 2
    rw [hT1_val]
    set z : ℤ := (k : ℤ) - ((n - 1 : ℕ) : ℤ)
    have hq2z : (-((q : ℚ) ^ 2)) ^ z =
        (-1 : ℚ) ^ (n - 1) * ((-1 : ℚ) ^ (k : ℕ) * (q : ℚ) ^ (2 * z)) := by
      have hneg_mul : -((q : ℚ) ^ 2) = (-1 : ℚ) * (q : ℚ) ^ 2 := by ring
      rw [hneg_mul, mul_zpow, ← zpow_natCast (q : ℚ) 2, ← zpow_mul]
      have hsign : (-1 : ℚ) ^ z = (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (k : ℕ) := by
        have hz_eq : z + ((n - 1 : ℕ) : ℤ) = (k : ℤ) := by dsimp only [z]; ring
        have h1 : (-1 : ℚ) ^ (z + ((n - 1 : ℕ) : ℤ)) = (-1 : ℚ) ^ (k : ℤ) :=
          congrArg (fun e : ℤ ↦ (-1 : ℚ) ^ e) hz_eq
        rw [zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_natCast, zpow_natCast] at h1
        have hsq : (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (n - 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc (-1 : ℚ) ^ z
            = (-1 : ℚ) ^ z * ((-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (n - 1)) := by rw [hsq, mul_one]
          _ = (-1 : ℚ) ^ (n - 1) * ((-1 : ℚ) ^ z * (-1 : ℚ) ^ (n - 1)) := by ring
          _ = (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (k : ℕ) := by rw [h1]
      rw [hsign]
      ring_nf
    have hC_eval' (r : ℤ) :
        LaurentPolynomial.eval₂ (Int.castRingHom ℚ) q (r : LaurentPolynomial ℤ) = (r : ℚ) := by
      simp
    rw [hq2z]
    simp only [hC_eval', Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring
  have hcoeff_mul_T (f : LaurentPolynomial ℤ) (m d : ℤ) :
      (f * LaurentPolynomial.T m).coeff d = f.coeff (d - m) := by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [add_mul, hp, hq]
    | C_mul_T r a =>
      rw [mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T,
        ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
  have hexists_bounds (f : LaurentPolynomial ℤ) :
      ∃ N M : ℕ, ∀ d : ℤ, (d < -(N : ℤ) ∨ (M : ℤ) < d) → f.coeff d = 0 := by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨Np, Mp, hNp⟩ := hp
      obtain ⟨Nq, Mq, hNq⟩ := hq
      refine ⟨max Np Nq, max Mp Mq, fun d hd ↦ ?_⟩
      have h1 : d < -(Np : ℤ) ∨ (Mp : ℤ) < d := by omega
      have h2 : d < -(Nq : ℤ) ∨ (Mq : ℤ) < d := by omega
      simp [hNp d h1, hNq d h2]
    | C_mul_T m a =>
      refine ⟨m.natAbs, m.natAbs, fun d hd ↦ ?_⟩
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs with h
      · omega
      · rfl
  obtain ⟨N, M, hNM⟩ := hexists_bounds (lhs - rhs)
  let g : LaurentPolynomial ℤ := (lhs - rhs) * LaurentPolynomial.T (N : ℤ)
  have hg_neg : ∀ d : ℤ, d < 0 → g.coeff d = 0 := by
    intro d hd
    dsimp only [g]
    rw [hcoeff_mul_T]
    exact hNM (d - N) (Or.inl (by omega))
  have hg_hi : ∀ i : ℕ, N + M + 1 ≤ i → g.coeff i = 0 := by
    intro i hi
    dsimp only [g]
    rw [hcoeff_mul_T]
    exact hNM ((i : ℤ) - (N : ℤ)) (Or.inr (by omega))
  have heval_poly_sum (x : ℚ) (S : Finset ℕ) (f : ℕ → ℚ[X]) :
      (∑ k ∈ S, f k).eval x = ∑ k ∈ S, (f k).eval x := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [Finset.sum_insert ha, ih]
  have hcoeff_poly_sum (i : ℕ) (S : Finset ℕ) (f : ℕ → ℚ[X]) :
      (∑ k ∈ S, f k).coeff i = ∑ k ∈ S, (f k).coeff i := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha _ => simp [Finset.sum_insert ha]
  have hcoeff_laurent_sum (S : Finset ℕ) (f : ℕ → LaurentPolynomial ℤ) (d : ℤ) :
      (∑ k ∈ S, f k).coeff d = ∑ k ∈ S, (f k).coeff d := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha _ => simp [Finset.sum_insert ha]
  have hg_eval_eq (q : ℚˣ) :
      LaurentPolynomial.eval₂ (Int.castRingHom ℚ) q g =
        (∑ i ∈ Finset.range (N + M + 1),
          Polynomial.C ((g.coeff i : ℤ) : ℚ) * Polynomial.X ^ i).eval (q : ℚ) := by
    have hdecomp :
        g = ∑ i ∈ Finset.range (N + M + 1),
          LaurentPolynomial.C (g.coeff i) * LaurentPolynomial.T (i : ℤ) := by
      ext d
      rw [hcoeff_laurent_sum]
      simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases hd0 : d < 0
      · rw [hg_neg d hd0]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with h
        · omega
        · rfl
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hd0)
        by_cases hi : i < N + M + 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            split_ifs with h
            · exact absurd (Nat.cast_injective h) hji
            · rfl
          · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
        · rw [hg_hi i (not_lt.mp hi)]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_lt : j < N + M + 1 := Finset.mem_range.mp hj
          split_ifs with h
          · exact absurd (Nat.cast_injective h) (by omega)
          · rfl
    conv_lhs => rw [hdecomp]
    rw [heval_poly_sum]
    have hC_eval (r : ℤ) :
        LaurentPolynomial.eval₂ (Int.castRingHom ℚ) q (LaurentPolynomial.C r) = (r : ℚ) := by
      simp
    simp only [map_sum, map_mul, hC_eval, LaurentPolynomial.eval₂_T,
      zpow_natCast, Units.val_pow_eq_pow_val,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  let P : ℚ[X] :=
    ∑ i ∈ Finset.range (N + M + 1), Polynomial.C ((g.coeff i : ℤ) : ℚ) * Polynomial.X ^ i
  have hP0 : P = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq P 0 ?_
    have hinf : Set.Infinite (Set.range fun m : ℕ ↦ ((m + 1 : ℕ) : ℚ)) := by
      refine Set.infinite_range_of_injective fun a b hab ↦ ?_
      have hab' : (a : ℚ) + 1 = (b : ℚ) + 1 := by exact_mod_cast hab
      exact Nat.cast_injective (add_right_cancel hab')
    refine hinf.mono fun x hx ↦ ?_
    obtain ⟨m, rfl⟩ := hx
    have hx_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let q : ℚˣ := Units.mk0 _ hx_ne
    have hq_val : ((m + 1 : ℕ) : ℚ) = (q : ℚ) := rfl
    simp only [Set.mem_ofPred_eq, Polynomial.eval_zero]
    rw [hq_val]
    dsimp only [P]
    rw [← hg_eval_eq q]
    simp only [g, map_mul, map_sub, heval_eq q, sub_self, zero_mul]
  have hg_zero : g = 0 := by
    ext d
    simp only [AddMonoidAlgebra.coeff_zero]
    by_cases hd0 : d < 0
    · exact hg_neg d hd0
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hd0)
      by_cases hi : i < N + M + 1
      · have hc := congrArg (fun p : ℚ[X] ↦ p.coeff i) hP0
        dsimp only [P] at hc
        rw [hcoeff_poly_sum, Polynomial.coeff_zero] at hc
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range, hi, ↓reduceIte, Int.cast_eq_zero] at hc
        exact hc
      · exact hg_hi i (not_lt.mp hi)
  have hdiff0 : lhs - rhs = 0 := by
    have h := congrArg (fun p : LaurentPolynomial ℤ ↦ p * LaurentPolynomial.T (-(N : ℤ))) hg_zero
    dsimp only [g] at h
    rw [mul_assoc, ← LaurentPolynomial.T_add] at h
    simpa using h
  exact sub_eq_zero.mp hdiff0

/-- **Conjecture 1.1 (`\label{conj}`, `KnotTheory.FoxTrapezoidalConjecture`) specialization
(trapezoidal form)**: for any planar alternating knot diagram $D$ whose normalized Alexander
polynomial equals the weaving Alexander polynomial $\Delta_{W(3,n)}(t)$, assuming
`KnotTheory.FoxTrapezoidalConjecture` yields that the alternating-sign coefficients of
$\Delta_{W(3,n)}(t)$ form a trapezoidal sequence (`IsTrapezoidalFin`). -/
theorem foxTrapezoidalConjecture_implies_weavingAlexander_trapezoidal
    (hfox : FoxTrapezoidalConjecture) {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hpl : D.toPDCode.IsPlanar) (halt : D.toPDCode.IsAlternating) (hknot : D.componentCount = 1)
    {n : ℕ} (hD : D.normalizedAlexanderPoly =
      ((-1 : ℤ) ^ (n - 1)) •
        ∑ k : Fin (2 * (n - 1) + 1),
          LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
            LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) :
    ∃ (deg : ℕ) (ε : ℤˣ) (α : Fin (2 * deg + 1) → ℤ),
      ((-1 : ℤ) ^ (n - 1)) •
          ∑ k : Fin (2 * (n - 1) + 1),
            LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
              LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) =
        (ε : ℤ) • ∑ i : Fin (2 * deg + 1),
          LaurentPolynomial.C (α i * (-1 : ℤ) ^ (i : ℕ)) *
            LaurentPolynomial.T ((i : ℤ) - (deg : ℤ)) ∧
      IsTrapezoidalFin α := by
  simpa only [hD] using (foxTrapezoidalConjecture_iff.mp hfox) D hpl halt hknot

/-- **Conjecture 1.1 (`\label{conj}`, `KnotTheory.FoxTrapezoidalConjecture`) specialization**:
for any planar alternating knot diagram $D$ whose normalized Alexander polynomial equals the
weaving Alexander polynomial $\Delta_{W(3,n)}(t)$, assuming `KnotTheory.FoxTrapezoidalConjecture`
yields that the alternating-sign coefficients of $\Delta_{W(3,n)}(t)$ are unimodal
(`IsUnimodalFin`). (Theorem 1.2(2), `isTrapezoidalFin_weavingAlexanderCoeff`, proves
unconditionally that the weaving coefficients $\alpha_{n,k}$ themselves are trapezoidal with
plateau half-width $r = 0$.) -/
theorem foxTrapezoidalConjecture_implies_weavingAlexander_unimodal
    (hfox : FoxTrapezoidalConjecture) {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hpl : D.toPDCode.IsPlanar) (halt : D.toPDCode.IsAlternating) (hknot : D.componentCount = 1)
    {n : ℕ} (hD : D.normalizedAlexanderPoly =
      ((-1 : ℤ) ^ (n - 1)) •
        ∑ k : Fin (2 * (n - 1) + 1),
          LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
            LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) :
    ∃ (deg : ℕ) (ε : ℤˣ) (α : Fin (2 * deg + 1) → ℤ),
      ((-1 : ℤ) ^ (n - 1)) •
          ∑ k : Fin (2 * (n - 1) + 1),
            LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
              LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) =
        (ε : ℤ) • ∑ i : Fin (2 * deg + 1),
          LaurentPolynomial.C (α i * (-1 : ℤ) ^ (i : ℕ)) *
            LaurentPolynomial.T ((i : ℤ) - (deg : ℤ)) ∧
      IsUnimodalFin α := by
  simpa only [hD] using hfox.isUnimodalFin D hpl halt hknot

/-- The Conway-normalized Alexander polynomial of the figure-eight knot diagram
`TauCeti.OrientedPDCode.figureEightPDCode` equals the $n = 2$ weaving Alexander polynomial
$\Delta_{W(3,2)}(t) = -t + 3 - t^{-1}$. -/
theorem normalizedAlexanderPoly_figureEightPDCode_eq_weaving :
    TauCeti.OrientedPDCode.figureEightPDCode.normalizedAlexanderPoly =
      ((-1 : ℤ) ^ (2 - 1)) •
        ∑ k : Fin (2 * (2 - 1) + 1),
          LaurentPolynomial.C (weavingAlexanderCoeff 2 k * (-1 : ℤ) ^ (k : ℕ)) *
            LaurentPolynomial.T ((k : ℤ) - ((2 - 1 : ℕ) : ℤ)) := by
  let D := TauCeti.OrientedPDCode.figureEightPDCode
  let P : ℤ[T;T⁻¹] := -T 1 + 3 - T (-1)
  have hp : D.toPDCode.IsPlanar := TauCeti.OrientedPDCode.isPlanar_figureEightPDCode
  have hc : D.componentCount = 1 := TauCeti.OrientedPDCode.componentCount_figureEightPDCode
  have hspan : Ideal.span {D.normalizedAlexanderPoly} = Ideal.span {P} := by
    rw [D.span_singleton_normalizedAlexanderPoly hp hc,
      TauCeti.OrientedPDCode.elementaryIdeal_figureEightPDCode_one]
  have hP_evalOne : P.evalOne = 1 := by
    dsimp only [P]
    rw [map_sub, map_add, map_neg, LaurentPolynomial.evalOne_T, LaurentPolynomial.evalOne_T,
      show (3 : ℤ[T;T⁻¹]) = LaurentPolynomial.C 3 from rfl, LaurentPolynomial.evalOne_C]
    norm_num
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hP_evalOne
    exact one_ne_zero hP_evalOne.symm
  have hT_coeff (a d : ℤ) :
      (LaurentPolynomial.T a : ℤ[T;T⁻¹]).coeff d = if a = d then 1 else 0 := by
    rw [← one_mul (LaurentPolynomial.T a), ← map_one LaurentPolynomial.C,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hC_coeff (r d : ℤ) :
      (LaurentPolynomial.C r : ℤ[T;T⁻¹]).coeff d = if (0 : ℤ) = d then r else 0 := by
    rw [← mul_one (LaurentPolynomial.C r), ← LaurentPolynomial.T_zero,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hP_coeff (d : ℤ) :
      P.coeff d = (if (1 : ℤ) = d then -1 else 0) + (if (0 : ℤ) = d then 3 else 0) -
        (if (-1 : ℤ) = d then 1 else 0) := by
    have hsplit : P.coeff d = -(LaurentPolynomial.T 1 : ℤ[T;T⁻¹]).coeff d +
        (LaurentPolynomial.C 3 : ℤ[T;T⁻¹]).coeff d -
        (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]).coeff d := rfl
    rw [hsplit, hT_coeff, hC_coeff, hT_coeff]
    split_ifs <;> omega
  have hmin : minExp P = -1 := by
    refine (PaperLib.LaurentPolynomial.minExp_eq_iff hP0 (-1)).mpr ⟨?_, fun m hm ↦ ?_⟩
    · simp [hP_coeff]
    · simp [hP_coeff, show (1 : ℤ) ≠ m by omega, show (0 : ℤ) ≠ m by omega,
        show (-1 : ℤ) ≠ m by omega]
  have hmax : maxExp P = 1 := by
    refine (PaperLib.LaurentPolynomial.maxExp_eq_iff hP0 1).mpr ⟨?_, fun m hm ↦ ?_⟩
    · simp [hP_coeff]
    · simp [hP_coeff, show (1 : ℤ) ≠ m by omega, show (0 : ℤ) ≠ m by omega,
        show (-1 : ℤ) ≠ m by omega]
  have hnormP : TauCeti.normalizeAlexanderLaurent P = P := by
    rw [TauCeti.normalizeAlexanderLaurent_def, hP_evalOne, hmin, hmax]
    simp
  have hD_eq : D.normalizedAlexanderPoly = P := by
    have heq := TauCeti.normalizeAlexanderLaurent_eq_of_span_singleton_eq hspan
      (.inl (D.evalOne_normalizedAlexanderPoly hp hc))
    rwa [D.normalizeAlexanderLaurent_normalizedAlexanderPoly hp hc, hnormP] at heq
  have hrow2 := weavingAlexanderCoeff_table_n1_to_n10.2.1
  simp only [List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, List.ofFn_zero, List.cons.injEq, and_true] at hrow2
  obtain ⟨ha0, ha1, ha2⟩ := hrow2
  rw [hD_eq]
  change P = ((-1 : ℤ) ^ 1) • ∑ k : Fin 3,
    LaurentPolynomial.C (weavingAlexanderCoeff 2 k * (-1 : ℤ) ^ (k : ℕ)) *
      LaurentPolynomial.T ((k : ℤ) - 1)
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [ha0, ha1, ha2]
  dsimp only [P]
  norm_num
  ring

/-- Non-vacuity witness for `foxTrapezoidalConjecture_implies_weavingAlexander_trapezoidal` and
`foxTrapezoidalConjecture_implies_weavingAlexander_unimodal`: the $4$-crossing figure-eight knot
diagram `TauCeti.OrientedPDCode.figureEightPDCode` is planar, alternating, $1$-component, and
realizes the $n = 2$ weaving Alexander polynomial ($W(3,2) = 4_1$). -/
theorem foxTrapezoidalConjecture_weaving_nonvacuous :
    ∃ (m n : ℕ) (D : TauCeti.OrientedPDCode m),
      D.toPDCode.IsPlanar ∧ D.toPDCode.IsAlternating ∧ D.componentCount = 1 ∧
        D.normalizedAlexanderPoly =
          ((-1 : ℤ) ^ (n - 1)) •
            ∑ k : Fin (2 * (n - 1) + 1),
              LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
                LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) :=
  ⟨4, 2, TauCeti.OrientedPDCode.figureEightPDCode,
    TauCeti.OrientedPDCode.isPlanar_figureEightPDCode,
    TauCeti.OrientedPDCode.isAlternating_figureEightPDCode,
    TauCeti.OrientedPDCode.componentCount_figureEightPDCode,
    normalizedAlexanderPoly_figureEightPDCode_eq_weaving⟩

/-- **Theorem 1.2(1) (`\label{main}`, commutative-ring Laurent-polynomial form)**: for every
$n \ge 1$, every commutative ring $R$, and every unit $u \in R^\times$, setting $s = -u^2 \in
R^\times$,
the normalized Burau–Alexander invariant of $W(3,n)$ over $R$ satisfies
$$\Delta^{\mathrm{Bur}}(W(3,n), u) = \sum_{k=0}^{2n-2} \alpha_{n,k} (-u^2)^{k - (n - 1)}.$$ -/
theorem normalizedBurauAlexander_weavingLink_eq_sum_ring
    {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (u : Rˣ) :
    (weavingLink n).normalizedBurauAlexander u =
      ∑ k ∈ Finset.range (2 * n - 1),
        (weavingAlexanderCoeff n k : R) *
          (((-u ^ 2 : Rˣ) ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) : Rˣ) : R) := by
  let T1 : (LaurentPolynomial ℤ)ˣ := LaurentPolynomial.genericUnit ℤ
  let ψ : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) u
  have hψ_T1 : Units.map ψ.toMonoidHom T1 = u := by
    ext
    simp [ψ, T1, LaurentPolynomial.genericUnit_val]
  have hmap := congrArg ψ (normalizedBurauAlexander_weavingLink_T1_eq_sum hn)
  rw [TauCeti.MarkovBraid.map_normalizedBurauAlexander ψ, hψ_T1] at hmap
  have hlen : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  rw [hmap, hlen, ← Fin.sum_univ_eq_sum_range, zsmul_eq_mul, map_mul, map_intCast, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [ψ, map_mul, map_intCast, eq_intCast, map_pow, map_neg, map_one,
    LaurentPolynomial.eval₂_T]
  set z : ℤ := (k : ℤ) - ((n - 1 : ℕ) : ℤ)
  have hu2_unit : (-u ^ 2 : Rˣ) ^ z = (-1 : Rˣ) ^ z * (u ^ 2 : Rˣ) ^ z := by
    have hmul : (-u ^ 2 : Rˣ) = (-1 : Rˣ) * u ^ 2 := by
      ext
      simp
    rw [hmul, mul_zpow]
  have hsign_unit : (-1 : Rˣ) ^ z = (-1 : Rˣ) ^ (n - 1) * (-1 : Rˣ) ^ (k : ℕ) := by
    have hz_eq : z + ((n - 1 : ℕ) : ℤ) = (k : ℤ) := by
      dsimp only [z]
      ring
    have h1 : (-1 : Rˣ) ^ (z + ((n - 1 : ℕ) : ℤ)) = (-1 : Rˣ) ^ (k : ℤ) :=
      congrArg (fun e : ℤ ↦ (-1 : Rˣ) ^ e) hz_eq
    rw [zpow_add, zpow_natCast, zpow_natCast] at h1
    have hsq : (-1 : Rˣ) ^ (n - 1) * (-1 : Rˣ) ^ (n - 1) = 1 := by
      ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc (-1 : Rˣ) ^ z
        = (-1 : Rˣ) ^ z * ((-1 : Rˣ) ^ (n - 1) * (-1 : Rˣ) ^ (n - 1)) := by
          rw [hsq, mul_one]
      _ = (-1 : Rˣ) ^ (n - 1) * ((-1 : Rˣ) ^ z * (-1 : Rˣ) ^ (n - 1)) := by
          rw [mul_left_comm]
      _ = (-1 : Rˣ) ^ (n - 1) * (-1 : Rˣ) ^ (k : ℕ) := by
          rw [h1]
  have hu2_pow : (u ^ 2 : Rˣ) ^ z = u ^ (2 * z) := by
    rw [← zpow_natCast u 2, ← zpow_mul]
    norm_num
  have hunit_eq : (-u ^ 2 : Rˣ) ^ z =
      (-1 : Rˣ) ^ (n - 1) * (-1 : Rˣ) ^ (k : ℕ) * u ^ (2 * z) := by
    rw [hu2_unit, hsign_unit, hu2_pow]
  have hval := congrArg Units.val hunit_eq
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hval
  rw [hval]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-- **Theorem 1.2(1) (`\label{main}`, commutative-ring shifted polynomial form)**: for every
$n \ge 1$, every commutative ring $R$, and every unit $u \in R^\times$,
$$(-u^2)^{n-1} \Delta^{\mathrm{Bur}}(W(3,n), u) = \sum_{k=0}^{2n-2} \alpha_{n,k} (-u^2)^k.$$ -/
theorem shift_mul_normalizedBurauAlexander_weavingLink_eq_sum_ring
    {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (u : Rˣ) :
    (-((u ^ 2 : Rˣ) : R)) ^ (n - 1) * (weavingLink n).normalizedBurauAlexander u =
      ∑ k ∈ Finset.range (2 * n - 1),
        (weavingAlexanderCoeff n k : R) * (-((u ^ 2 : Rˣ) : R)) ^ k := by
  rw [normalizedBurauAlexander_weavingLink_eq_sum_ring hn u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbase : (-((u ^ 2 : Rˣ) : R)) = (((-u ^ 2 : Rˣ) : R)) := by
    simp [Units.val_neg]
  have hpow_n : (-((u ^ 2 : Rˣ) : R)) ^ (n - 1) =
      ((((-u ^ 2 : Rˣ) ^ ((n - 1 : ℕ) : ℤ) : Rˣ)) : R) := by
    rw [hbase, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  have hpow_k : (-((u ^ 2 : Rˣ) : R)) ^ k =
      ((((-u ^ 2 : Rˣ) ^ (k : ℤ) : Rˣ)) : R) := by
    rw [hbase, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  have hunit :
      (-u ^ 2 : Rˣ) ^ ((n - 1 : ℕ) : ℤ) * (-u ^ 2 : Rˣ) ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) =
        (-u ^ 2 : Rˣ) ^ (k : ℤ) := by
    rw [← zpow_add]
    congr 1
    ring
  have hval := congrArg Units.val hunit
  rw [Units.val_mul] at hval
  rw [hpow_n, hpow_k]
  calc ((((-u ^ 2 : Rˣ) ^ ((n - 1 : ℕ) : ℤ) : Rˣ)) : R) *
        ((weavingAlexanderCoeff n k : R) *
          ((((-u ^ 2 : Rˣ) ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) : Rˣ)) : R))
      = (weavingAlexanderCoeff n k : R) *
          (((((-u ^ 2 : Rˣ) ^ ((n - 1 : ℕ) : ℤ) : Rˣ)) : R) *
            ((((-u ^ 2 : Rˣ) ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) : Rˣ)) : R)) := by ring
    _ = (weavingAlexanderCoeff n k : R) * ((((-u ^ 2 : Rˣ) ^ (k : ℤ) : Rˣ)) : R) := by
          rw [hval]

private lemma coeff_laurentSymmetricSum (d : ℕ) (β : Fin (2 * d + 1) → ℤ) (z : ℤ) :
    (∑ k : Fin (2 * d + 1),
      LaurentPolynomial.C (β k * (-1 : ℤ) ^ (k : ℕ)) *
        LaurentPolynomial.T ((k : ℤ) - (d : ℤ))).coeff z =
      if h : -(d : ℤ) ≤ z ∧ z ≤ (d : ℤ) then
        β ⟨(z + d).toNat, by omega⟩ * (-1 : ℤ) ^ (z + d).toNat
      else 0 := by
  have hsum :
      (∑ k : Fin (2 * d + 1),
        LaurentPolynomial.C (β k * (-1 : ℤ) ^ (k : ℕ)) *
          LaurentPolynomial.T ((k : ℤ) - (d : ℤ))).coeff z =
      ∑ k : Fin (2 * d + 1),
        (LaurentPolynomial.C (β k * (-1 : ℤ) ^ (k : ℕ)) *
          LaurentPolynomial.T ((k : ℤ) - (d : ℤ))).coeff z := by
    rw [AddMonoidAlgebra.coeff_sum]
    induction (Finset.univ : Finset (Fin (2 * d + 1))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
  rw [hsum]
  simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs with h
  · let k₀ : Fin (2 * d + 1) := ⟨(z + d).toNat, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
      omega
    · intro k _ hk_ne
      split_ifs with hk_eq
      · have hk_val : (k : ℕ) = (k₀ : ℕ) := by
          dsimp only [k₀]
          omega
        exact absurd (Fin.ext hk_val) hk_ne
      · rfl
    · intro hk_not
      exact absurd (Finset.mem_univ k₀) hk_not
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk_eq
    · omega
    · rfl

/-- **Conjecture 1.1 (`\label{conj}`, `KnotTheory.FoxTrapezoidalConjecture`) direct specialization
(trapezoidal form)**: if a planar alternating knot diagram $D$ has normalized Alexander polynomial
equal to the $n$-th weaving Alexander polynomial ($n \ge 1$), then assuming
`KnotTheory.FoxTrapezoidalConjecture`, the weaving coefficient sequence
$k \mapsto \alpha_{n,k}$ ($0 \le k \le 2n - 2$) itself satisfies `IsTrapezoidalFin`. -/
theorem isTrapezoidalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture
    (hfox : FoxTrapezoidalConjecture) {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hpl : D.toPDCode.IsPlanar) (halt : D.toPDCode.IsAlternating)
    (hknot : D.componentCount = 1) {n : ℕ} (hn : 1 ≤ n)
    (hD : D.normalizedAlexanderPoly =
      ((-1 : ℤ) ^ (n - 1)) •
        ∑ k : Fin (2 * (n - 1) + 1),
          LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
            LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) :
    IsTrapezoidalFin (fun k : Fin (2 * (n - 1) + 1) ↦ weavingAlexanderCoeff n k) := by
  obtain ⟨deg, ε, α, heq, htrap⟩ :=
    foxTrapezoidalConjecture_implies_weavingAlexander_trapezoidal hfox D hpl halt hknot hD
  have hsmul_coeff (c : ℤ) (p : LaurentPolynomial ℤ) (z : ℤ) :
      (c • p).coeff z = c * p.coeff z := by
    rw [Algebra.smul_def]
    exact LaurentPolynomial.coeff_C_mul c p z
  have ha0 : weavingAlexanderCoeff n 0 = 1 := by
    have h := weavingAlexanderCoeff_add_prev_three hn 0
    simpa [foldedLucasWhitneyCoeff_zero_right hn] using h
  have ha_end : weavingAlexanderCoeff n (2 * (n - 1)) = 1 := by
    have hsym := weavingAlexanderCoeff_symm hn (k := 0) (by omega)
    have hsub : 2 * n - 2 - 0 = 2 * (n - 1) := by omega
    rw [hsub, ha0] at hsym
    exact hsym
  have hdeg_le : deg ≤ n - 1 := by
    have hcoeff := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff (deg : ℤ)) heq
    rw [hsmul_coeff, hsmul_coeff, coeff_laurentSymmetricSum, coeff_laurentSymmetricSum] at hcoeff
    have hrhs_cond : -(deg : ℤ) ≤ (deg : ℤ) ∧ (deg : ℤ) ≤ (deg : ℤ) := by omega
    rw [dite_eq_left hrhs_cond] at hcoeff
    have hpos_top : 0 < α ⟨((deg : ℤ) + (deg : ℤ)).toNat, by omega⟩ := htrap.pos _
    have hε_ne : (ε : ℤ) ≠ 0 := Units.ne_zero ε
    have hpow_ne : ((-1 : ℤ) ^ ((deg : ℤ) + (deg : ℤ)).toNat) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    have hrhs_ne :
        (ε : ℤ) * (α ⟨((deg : ℤ) + (deg : ℤ)).toNat, by omega⟩ *
          (-1 : ℤ) ^ ((deg : ℤ) + (deg : ℤ)).toNat) ≠ 0 :=
      mul_ne_zero hε_ne (mul_ne_zero (ne_of_gt hpos_top) hpow_ne)
    by_contra hnot
    have hlhs_cond :
        ¬ (-((n - 1 : ℕ) : ℤ) ≤ (deg : ℤ) ∧ (deg : ℤ) ≤ ((n - 1 : ℕ) : ℤ)) := by omega
    rw [dite_eq_right hlhs_cond, mul_zero] at hcoeff
    exact hrhs_ne hcoeff.symm
  have hn_le : n - 1 ≤ deg := by
    have hcoeff := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff ((n - 1 : ℕ) : ℤ)) heq
    rw [hsmul_coeff, hsmul_coeff, coeff_laurentSymmetricSum, coeff_laurentSymmetricSum] at hcoeff
    have hlhs_cond :
        -((n - 1 : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) ∧
          ((n - 1 : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
    rw [dite_eq_left hlhs_cond] at hcoeff
    have hidx : (((n - 1 : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ)).toNat = 2 * (n - 1) := by omega
    simp only [hidx] at hcoeff
    rw [ha_end, one_mul] at hcoeff
    have hlhs_ne :
        (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (2 * (n - 1)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    by_contra hnot
    have hrhs_cond :
        ¬ (-(deg : ℤ) ≤ ((n - 1 : ℕ) : ℤ) ∧ ((n - 1 : ℕ) : ℤ) ≤ (deg : ℤ)) := by omega
    rw [dite_eq_right hrhs_cond, mul_zero] at hcoeff
    exact hlhs_ne hcoeff
  have hdeg : deg = n - 1 := by omega
  subst hdeg
  have hmul_eq : ∀ k : Fin (2 * (n - 1) + 1),
      (-1 : ℤ) ^ (n - 1) * weavingAlexanderCoeff n k = (ε : ℤ) * α k := by
    intro k
    have hcoeff := congrArg
      (fun p : LaurentPolynomial ℤ ↦ p.coeff ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) heq
    rw [hsmul_coeff, hsmul_coeff, coeff_laurentSymmetricSum, coeff_laurentSymmetricSum] at hcoeff
    have hcond :
        -((n - 1 : ℕ) : ℤ) ≤ (k : ℤ) - ((n - 1 : ℕ) : ℤ) ∧
          (k : ℤ) - ((n - 1 : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
    rw [dite_eq_left hcond, dite_eq_left hcond] at hcoeff
    have hidx_nat : ((k : ℤ) - ((n - 1 : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ)).toNat = (k : ℕ) := by
      omega
    simp only [hidx_nat] at hcoeff
    have hpow_ne : (-1 : ℤ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h1 : ((-1 : ℤ) ^ (n - 1) * weavingAlexanderCoeff n k) * (-1 : ℤ) ^ (k : ℕ) =
        ((ε : ℤ) * α k) * (-1 : ℤ) ^ (k : ℕ) := by
      calc ((-1 : ℤ) ^ (n - 1) * weavingAlexanderCoeff n k) * (-1 : ℤ) ^ (k : ℕ)
          = (-1 : ℤ) ^ (n - 1) * (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) := by ring
        _ = (ε : ℤ) * (α k * (-1 : ℤ) ^ (k : ℕ)) := hcoeff
        _ = ((ε : ℤ) * α k) * (-1 : ℤ) ^ (k : ℕ) := by ring
    exact mul_right_cancel₀ hpow_ne h1
  have hε_eq : (ε : ℤ) = (-1 : ℤ) ^ (n - 1) := by
    let k₀ : Fin (2 * (n - 1) + 1) := ⟨0, by omega⟩
    have hk₀ := hmul_eq k₀
    have hk₀_val : weavingAlexanderCoeff n (k₀ : ℕ) = 1 := ha0
    rw [hk₀_val, mul_one] at hk₀
    have hpos0 : 0 < α k₀ := htrap.pos k₀
    have hε_sq : (ε : ℤ) * (ε : ℤ) = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    have hsign_sq : (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hprod_pos : 0 < (ε : ℤ) * (-1 : ℤ) ^ (n - 1) := by
      calc (ε : ℤ) * (-1 : ℤ) ^ (n - 1)
          = (ε : ℤ) * ((ε : ℤ) * α k₀) := by rw [hk₀]
        _ = ((ε : ℤ) * (ε : ℤ)) * α k₀ := by ring
        _ = α k₀ := by rw [hε_sq, one_mul]
        _ > 0 := hpos0
    have hprod_sq :
        ((ε : ℤ) * (-1 : ℤ) ^ (n - 1)) * ((ε : ℤ) * (-1 : ℤ) ^ (n - 1)) = 1 := by
      calc ((ε : ℤ) * (-1 : ℤ) ^ (n - 1)) * ((ε : ℤ) * (-1 : ℤ) ^ (n - 1))
          = ((ε : ℤ) * (ε : ℤ)) * ((-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - 1)) := by ring
        _ = 1 := by rw [hε_sq, hsign_sq, mul_one]
    have hprod_eq_one : (ε : ℤ) * (-1 : ℤ) ^ (n - 1) = 1 := by nlinarith
    calc (ε : ℤ)
        = (ε : ℤ) * ((-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - 1)) := by rw [hsign_sq, mul_one]
      _ = ((ε : ℤ) * (-1 : ℤ) ^ (n - 1)) * (-1 : ℤ) ^ (n - 1) := by ring
      _ = (-1 : ℤ) ^ (n - 1) := by rw [hprod_eq_one, one_mul]
  have hfun_eq : (fun k : Fin (2 * (n - 1) + 1) ↦ weavingAlexanderCoeff n k) = α := by
    funext k
    have hk := hmul_eq k
    rw [hε_eq] at hk
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hk
  rw [hfun_eq]
  exact htrap

/-- **Conjecture 1.1 (`\label{conj}`, `KnotTheory.FoxTrapezoidalConjecture`) direct
specialization**: if a planar alternating knot diagram $D$ has normalized Alexander polynomial
equal to the $n$-th weaving Alexander polynomial ($n \ge 1$), then assuming
`KnotTheory.FoxTrapezoidalConjecture`, the weaving coefficient sequence
$k \mapsto \alpha_{n,k}$ ($0 \le k \le 2n - 2$) itself satisfies `IsUnimodalFin`. -/
theorem isUnimodalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture
    (hfox : FoxTrapezoidalConjecture) {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hpl : D.toPDCode.IsPlanar) (halt : D.toPDCode.IsAlternating)
    (hknot : D.componentCount = 1) {n : ℕ} (hn : 1 ≤ n)
    (hD : D.normalizedAlexanderPoly =
      ((-1 : ℤ) ^ (n - 1)) •
        ∑ k : Fin (2 * (n - 1) + 1),
          LaurentPolynomial.C (weavingAlexanderCoeff n k * (-1 : ℤ) ^ (k : ℕ)) *
            LaurentPolynomial.T ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) :
    IsUnimodalFin (fun k : Fin (2 * (n - 1) + 1) ↦ weavingAlexanderCoeff n k) :=
  (isTrapezoidalFin_weavingAlexanderCoeff_of_foxTrapezoidalConjecture
    hfox D hpl halt hknot hn hD).isUnimodalFin

end Papers.arxiv_2303_11398
