module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.BinaryPolyCert
public import Papers.arxiv_2301_00753.CanonicalDecomposition
public import Papers.arxiv_2301_00753.NearlySelfOrthogonalParameter
public import Papers.arxiv_2301_00753.QuantumStabilizer

import Papers.arxiv_2301_00753.BinaryExample53Cert
import Papers.arxiv_2301_00753.BinaryMinDistCert
import Papers.arxiv_2301_00753.BinaryTableCert
import Papers.arxiv_2301_00753.LowDefectClassification
import Papers.arxiv_2301_00753.QuantumConstruction

/-!
# New Binary Quantum Codes (`𝔽_4`), Tables 1–2, Secondary Codes, and Source Discrepancy
# Witnesses

Formalization of Section 5 (`AdditiveCyclicCodes_Dastbasteh-Shivji.tex`, lines 667–843) of
Dastbasteh and Shivji (`arXiv:2301.00753v1`) and compiling counterexamples on genuine carriers for
the three source discrepancies documented in `README.md#formalization-notes`:

1. **Concrete quaternary field `F4 := GaloisField 2 2` and quadratic basis `{1, omegaF4}`** with
   `omegaF4 ^ 2 = omegaF4 + 1` (`omegaF4_sq`).
2. **Generator triples from Table 2, verified dimensions/parameters, and Table 1 codes**:
   - `table2GenTriple : Fin 10 → ComponentGenTriple 2` and
     `table1AdditiveCode : Fin 10 → Submodule (ZMod 2) (Fin (table1Length i) → F4)`,
   - machine-checked `table1AdditiveCode_finrank` (`dim_{𝔽_2}(C)`) and
     `table1AdditiveCode_nearlySelfOrthogonalParam` (`e(C)`) for all 10 Table 1–2 codes,
   - `example5_2_quantumCode` (`[[22, 2, d]]_2` with machine-checked `7 ≤ d`, Example 5.2),
   - `example5_3_quantumCode` (`[[37, 17, d]]_2` with machine-checked `6 ≤ d`, Example 5.3),
   - `table1_quantumCode` and `secondaryCodesFromTable1Row6`
     (unconditional Theorem 5.1 and Theorem 2.2 quantum stabilizer codes with verified
     `(n_Q, k_Q)` and exact Theorem 5.1 distance lower bound),
   - `secondaryCodesFrom52_24`: all 7 secondary quantum codes `[[52, 23, d]]_2`,
     `[[52, 22, d]]_2`, `[[52, 21, d]]_2`, `[[53, 24, d]]_2`, `[[53, 23, d]]_2`,
     `[[53, 22, d]]_2`, `[[53, 21, d]]_2` obtained from `[[52, 24, d]]_2` via Theorem 2.2.
3. **Compiling counterexamples on genuine carriers and non-vacuity witness**:
   - `erratum_lemma3_4_counterexample`: `p = 3, n = 2, f = X - 1` has `4 ≠ 3` subcodes in `N_f`;
   - `erratum_linearityRemark_counterexample`: `p = 2, n = 3`, `C = ⟨(X + ω)(X - 1)⟩` over
     `𝔽_4` is `𝔽_4`-linear yet has
     `canonicalGenTriple C = { g := X(X - 1), k := X - 1, h := 0 }`;
   - `erratum_thm4_10_counterexample`: `p = 5, n = 4`, `f₁ = X - 2`, `f₂ = X - 3`
     (`f₁* = f₂ ≠ f₁`) gives `e(C) = 2` via `B₃` despite neither (1) nor (2) of
     Theorem 4.10;
   - `selfDual_pure_quantumCode_witness`: unconditional `[[2, 0, 2]]_2` self-dual pure code.
-/

public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

local instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Concrete Quaternary Field `F4 := GaloisField 2 2` (`ω^2 = ω + 1`) -/

section QuaternaryField

/-- The finite field `𝔽_4 = GaloisField 2 2`. -/
abbrev F4 : Type := GaloisField 2 2

/-- Chosen quadratic basis element `ω ∈ 𝔽_4 \ 𝔽_2`. -/
noncomputable def omegaF4 : F4 :=
  Classical.choose (exists_quadraticBasis_galoisField 2)

/-- `{1, omegaF4}` is a `ZMod 2`-quadratic basis of `F4`. -/
noncomputable instance instQuadraticBasisF4 : QuadraticBasis 2 F4 omegaF4 :=
  Classical.choose_spec (exists_quadraticBasis_galoisField 2)

/-- Defining relation `ω^2 = ω + 1` in `𝔽_4 = {0, 1, ω, ω + 1}` (Section 5, line 670). -/
theorem omegaF4_sq : omegaF4 ^ 2 = omegaF4 + 1 := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  let c₀ : ZMod 2 := coordZero 2 F4 omegaF4 (omegaF4 ^ 2)
  let c₁ : ZMod 2 := coordOne 2 F4 omegaF4 (omegaF4 ^ 2)
  have hrel : omegaF4 ^ 2 = algebraMap (ZMod 2) F4 c₀ + algebraMap (ZMod 2) F4 c₁ * omegaF4 :=
    eq_coordZero_add_coordOne_mul (p := 2) (F := F4) (ω := omegaF4) (omegaF4 ^ 2)
  have hc₀ : c₀ = 1 := by
    rcases hz2 c₀ with hc₀0 | hc₀1
    · exfalso
      rw [hc₀0, map_zero, zero_add] at hrel
      have hfac : (omegaF4 - algebraMap (ZMod 2) F4 c₁) * omegaF4 = 0 := by
        rw [sub_mul, ← sq, hrel, sub_self]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have hω_in : omegaF4 = algebraMap (ZMod 2) F4 c₁ := sub_eq_zero.mp h1
        have h01 := Fintype.linearIndependent_iff.mp
          (QuadraticBasis.linearIndependent_one_ω (p := 2) (F := F4) (ω := omegaF4))
          ![-c₁, 1] (by
            rw [Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
              map_neg, map_one, hω_in]
            ring) 1
        exact one_ne_zero h01
      · have h01 := Fintype.linearIndependent_iff.mp
          (QuadraticBasis.linearIndependent_one_ω (p := 2) (F := F4) (ω := omegaF4))
          ![0, 1] (by
            rw [Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, map_zero, h2]
            ring) 1
        exact one_ne_zero h01
    · exact hc₀1
  have hc₁ : c₁ = 1 := by
    rcases hz2 c₁ with hc₁0 | hc₁1
    · exfalso
      rw [hc₀, hc₁0, map_one, map_zero, zero_mul, add_zero] at hrel
      have h2 : (2 : F4) = 0 := by
        rw [← map_ofNat (algebraMap (ZMod 2) F4) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
      have hfac : (omegaF4 + 1) ^ 2 = 0 := by
        calc
          (omegaF4 + 1) ^ 2 = omegaF4 ^ 2 + (2 : F4) * omegaF4 + 1 := by ring
          _ = 1 + 0 * omegaF4 + 1 := by rw [hrel, h2]
          _ = (2 : F4) := by ring
          _ = 0 := h2
      have hω1 : omegaF4 = 1 := by
        have h0 : omegaF4 + 1 = 0 := by
          rw [sq] at hfac
          exact mul_self_eq_zero.mp hfac
        have h11 : (1 + 1 : F4) = 0 := by
          rw [one_add_one_eq_two]
          exact h2
        calc
          omegaF4 = omegaF4 + (1 + 1) := by rw [h11, add_zero]
          _ = (omegaF4 + 1) + 1 := by ring
          _ = 1 := by rw [h0, zero_add]
      have h01 := Fintype.linearIndependent_iff.mp
        (QuadraticBasis.linearIndependent_one_ω (p := 2) (F := F4) (ω := omegaF4))
        ![-1, 1] (by
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
            map_neg, map_one, hω1]
          ring) 1
      exact one_ne_zero h01
    · exact hc₁1
  rw [hc₀, hc₁, map_one, one_mul, add_comm] at hrel
  exact hrel

end QuaternaryField

/-! ### Examples 5.2 & 5.3, Tables 1 & 2, and Secondary Quantum Codes -/

section BinaryQuantumTables

/-- Code lengths `n` of the 10 additive cyclic codes in Table 1. -/
@[expose] def table1Length : Fin 10 → ℕ :=
  ![21, 35, 45, 45, 51, 51, 51, 63, 63, 63]

/-- Nearly self-orthogonality parameters `e` reported in Table 1. -/
@[expose] def table1EValue : Fin 10 → ℕ :=
  ![2, 4, 0, 0, 0, 2, 2, 2, 2, 2]

/-- Binary quantum code parameters `(n_Q, k_Q, d_Q)` reported in Table 1. -/
@[expose] def table1QuantumParams : Fin 10 → ℕ × ℕ × ℕ :=
  ![(22, 2, 7), (37, 17, 6), (45, 6, 10), (45, 10, 9), (51, 8, 11),
    (52, 16, 10), (52, 24, 8), (64, 33, 8), (64, 34, 8), (64, 35, 8)]

/-- Previous best-known minimum distances from Grassl's table reported in Table 1. -/
@[expose] def table1PrevDist : Fin 10 → ℕ :=
  ![6, 5, 9, 8, 10, 9, 7, 7, 7, 7]

/-- Every row `i : Fin 10` of Table 1 strictly improves the previous best-known minimum distance
recorded in Grassl's table (`(table1QuantumParams i).2.2 > table1PrevDist i`). -/
theorem table1_improves_previous_distance (i : Fin 10) :
    (table1QuantumParams i).2.2 > table1PrevDist i := by
  fin_cases i <;> decide

/-- Support exponent triples `(gExps, kExps, hExps)` from Table 2 (lines 743–837). -/
@[expose] def table2GenExps : Fin 10 → List ℕ × List ℕ × List ℕ
  | ⟨0, _⟩ =>
    ([20, 17, 15, 13, 11, 8, 7, 6, 5, 4, 3, 0],
     [19, 18, 17, 16, 14, 10, 5, 4, 3, 2, 1, 0],
     [])
  | ⟨1, _⟩ =>
    ([33, 29, 28, 24, 19, 18, 15, 13, 12, 11, 6, 4, 1, 0],
     [34, 33, 31, 30, 29, 27, 25, 23, 22, 20, 19, 18, 15, 12, 8, 3, 1],
     [])
  | ⟨2, _⟩ =>
    ([44, 43, 41, 40, 39, 38, 34, 33, 30, 26, 24, 20, 19, 18, 17, 16, 15, 14, 11, 9, 5, 3, 0],
     [43, 42, 41, 40, 36, 33, 32, 31, 30, 28, 26, 25, 17, 16, 15, 13, 11, 10, 2, 1],
     [])
  | ⟨3, _⟩ =>
    ([44, 43, 40, 38, 37, 34, 31, 27, 22, 21, 20, 19, 18, 17, 14, 12, 7, 6, 5, 3, 1, 0],
     [44, 41, 40, 37, 36, 35, 33, 30, 29, 27, 26, 25, 22, 20, 15, 14, 12, 11, 10, 7, 5],
     [])
  | ⟨4, _⟩ =>
    ([50, 49, 48, 46, 45, 43, 42, 41, 40, 37, 36, 35, 30, 29, 28, 26, 23, 19, 18, 17, 16, 15,
        14, 13, 9, 7, 6, 1],
     [50, 47, 44, 43, 42, 41, 40, 38, 36, 35, 33, 32, 28, 26, 24, 21, 20, 16, 14, 12, 9, 8, 7,
        1, 0],
     [])
  | ⟨5, _⟩ =>
    ([48, 40, 37, 36, 33, 31, 30, 24, 23, 21, 19, 15, 11, 10, 9, 8, 7, 4, 3, 1, 0],
     [41, 40, 36, 35, 34, 33, 30, 29, 27, 23, 22, 21, 19, 18, 16, 13, 12, 10, 9, 8, 7, 6, 5, 4,
        3, 1],
     [50, 49, 48, 47, 46, 45, 44, 41, 40, 39, 33, 31, 30, 28, 25, 22, 20, 19, 18, 17, 16, 14,
        13, 11, 9, 5, 4])
  | ⟨6, _⟩ =>
    ([49, 48, 46, 44, 43, 41, 38, 37, 36, 33, 32, 31, 30, 29, 27, 25, 21, 20, 18, 17, 15, 11, 10,
        7, 2],
     [43, 42, 41, 40, 38, 37, 33, 32, 30, 26, 24, 22, 19, 18, 16, 15, 13, 9, 5, 4, 2, 0],
     [50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29,
        28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6,
        5, 4, 3, 2, 1, 0])
  | ⟨7, _⟩ =>
    ([61, 60, 59, 57, 56, 53, 52, 51, 42, 41, 38, 36, 34, 32, 31, 28, 27, 26, 24, 20, 19, 16, 14,
        13, 12, 11, 9, 8, 7, 6, 5, 4, 3, 2, 1],
     [61, 59, 57, 56, 55, 54, 52, 51, 50, 49, 47, 44, 37, 36, 35, 33, 32, 31, 29, 28, 27, 26,
        24, 22, 21, 16, 8, 5, 3, 2],
     [62, 61, 60, 59, 58, 51, 49, 47, 44, 43, 40, 36, 33, 31, 30, 28, 27, 23, 22, 21, 19, 14,
        13, 11, 9, 8, 7, 4, 3, 2, 1])
  | ⟨8, _⟩ =>
    ([60, 59, 58, 55, 54, 53, 52, 51, 48, 47, 45, 44, 40, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29,
        28, 27, 24, 23, 22, 21, 15, 13, 10, 9, 7, 6, 3, 1, 0],
     [62, 59, 56, 55, 54, 53, 49, 47, 46, 42, 41, 40, 37, 35, 33, 31, 29, 28, 27, 24, 20, 19,
        16, 15, 14, 7, 4, 2, 1],
     [])
  | ⟨9, _⟩ =>
    ([61, 60, 59, 58, 57, 53, 52, 49, 44, 41, 38, 37, 36, 35, 34, 32, 31, 30, 27, 26, 24, 23, 21,
        20, 19, 13, 12, 11, 8, 6, 5, 4, 3, 1, 0],
     [60, 58, 57, 56, 52, 48, 47, 46, 44, 42, 40, 39, 38, 36, 35, 34, 32, 31, 30, 26, 25, 24,
        22, 19, 18, 17, 13, 12, 9, 7, 6, 5, 4, 3, 2, 0],
     [62, 61, 60, 59, 58, 51, 49, 47, 44, 43, 40, 36, 33, 31, 30, 28, 27, 23, 22, 21, 19, 14,
        13, 11, 9, 8, 7, 4, 3, 2, 1])

/-- Generator polynomial triples `(g, k, h)` from Table 2 (lines 743–837). -/
noncomputable def table2GenTriple (i : Fin 10) : ComponentGenTriple 2 :=
  { g := polyOfExponents (table2GenExps i).1
    k := polyOfExponents (table2GenExps i).2.1
    h := polyOfExponents (table2GenExps i).2.2 }

theorem table2GenTriple_def (i : Fin 10) :
    table2GenTriple i =
      { g := polyOfExponents (table2GenExps i).1
        k := polyOfExponents (table2GenExps i).2.1
        h := polyOfExponents (table2GenExps i).2.2 } := by rfl

/-- The `i`-th additive cyclic code over `F4` (`i : Fin 10`) from Tables 1 and 2, viewed as a
`ZMod 2`-subspace of `Fin (table1Length i) → F4`. -/
noncomputable def table1AdditiveCode (i : Fin 10) :
    Submodule (ZMod 2) (Fin (table1Length i) → F4) :=
  let _ : NeZero (table1Length i) := ⟨by fin_cases i <;> decide⟩
  (submoduleToZModSubmodule
    (polyTripleCode F4 omegaF4 (table1Length i) (table2GenTriple i))).map
      ((TauCeti.cyclicQuotLinearEquiv F4 (table1Length i)).symm.restrictScalars
        (ZMod 2)).toLinearMap

theorem table1AdditiveCode_def (i : Fin 10) :
    let _ : NeZero (table1Length i) := ⟨by fin_cases i <;> decide⟩
    table1AdditiveCode i =
      (submoduleToZModSubmodule
        (polyTripleCode F4 omegaF4 (table1Length i) (table2GenTriple i))).map
          ((TauCeti.cyclicQuotLinearEquiv F4 (table1Length i)).symm.restrictScalars
            (ZMod 2)).toLinearMap := by rfl

/-- `𝔽_2`-dimensions `dim_{𝔽_2}(C)` of the 10 additive cyclic codes in Tables 1–2. -/
@[expose] def table1AdditiveDim : Fin 10 → ℕ :=
  ![20, 20, 39, 35, 43, 36, 28, 31, 30, 29]

private def table1SubcodeWitness :
    Fin 10 → List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
  | ⟨0, _⟩ =>
    ([0, 3], [1, 2, 6, 9, 10, 14, 15, 18], [],
     [1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15], [], [], [])
  | ⟨1, _⟩ =>
    ([0, 1, 2, 3, 6, 8, 9, 11, 12, 16, 19, 20],
     [0, 3, 4, 5, 6, 9, 11, 12, 15, 18, 19, 20, 21, 23, 24, 25, 27, 30, 31, 33],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
        25, 26, 27, 28, 29, 30, 31, 32, 33, 34],
     [0, 2, 4, 5, 13, 17, 18, 19], [],
     [0, 4, 5, 6, 7, 9, 10, 12, 13, 17, 19], [])
  | ⟨5, _⟩ =>
    ([0, 1, 4, 5, 6, 7, 8, 10, 11, 16, 18, 20, 21, 22, 23, 25],
     [2, 3, 4, 6, 7, 8, 9, 10, 15, 19, 20, 21, 23, 24, 30, 31, 32, 34, 35, 36],
     [0, 1, 2, 3, 6, 7, 8, 10, 12, 15, 21, 23, 24, 26, 27, 29, 32, 34, 35, 36, 37, 38, 42, 43],
     [1, 2, 3, 6, 11, 14, 16, 17, 18, 20, 22, 25],
     [1, 2, 3, 10, 12, 13], [], [1, 4, 5, 6, 7, 8])
  | ⟨6, _⟩ =>
    ([0, 1, 4, 5, 6, 7, 8, 10, 11, 16, 18, 20, 21, 22, 23, 25],
     [1, 3, 4, 11, 14, 15, 17, 19, 22, 23, 24, 25, 27, 29, 37, 38, 39, 40, 41, 43, 45, 46, 47,
        49],
     [], [2, 3, 9, 13, 15, 17, 18, 20, 21, 22, 23, 26], [], [], [])
  | ⟨7, _⟩ =>
    ([0, 1, 2, 4, 6, 7, 10, 12, 13, 15, 16, 17, 18, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34,
        36, 37, 39, 42],
     [1, 2, 4, 5, 13, 14, 16, 19, 21, 23, 25, 29, 30, 31, 33, 35, 38, 39, 40, 41, 42, 44, 47,
        48],
     [0, 1, 3, 4, 5, 6, 8, 9, 10, 15, 18, 19, 20, 22, 23, 24, 25, 26, 28, 30, 31, 32, 35, 36,
        37, 38, 39, 42, 43, 46, 47, 48, 52, 55],
     [0, 1, 10, 11, 12, 15, 21, 25, 26, 28],
     [4, 5, 6, 8, 9, 10],
     [1, 3, 4, 5, 7, 8, 10, 11, 14, 15, 17, 18, 19, 20, 22, 23],
     [0, 2, 3, 5])
  | ⟨8, _⟩ =>
    ([0, 2, 4, 5, 6, 7, 11, 13, 16, 19, 20, 22, 23, 24, 25, 28, 29, 31, 34, 36],
     [2, 4, 5, 10, 11, 13, 14, 16, 19, 20, 24, 25, 26, 28, 29, 30, 31, 35, 36, 37, 38, 43, 51,
        53, 55, 59, 60],
     [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
        25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
        47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62],
     [2, 3, 6, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 29], [],
     [0, 1, 3, 4, 5, 6, 9, 11, 12, 15, 18, 19, 22, 23, 26, 28, 29], [])
  | ⟨9, _⟩ =>
    ([0, 3, 5, 14, 17, 20, 22, 23, 26, 27, 30, 33, 38, 40, 41, 42],
     [1, 2, 5, 7, 10, 11, 14, 16, 20, 21, 22, 25, 26, 27, 31, 32, 34, 37, 38, 39, 40, 45, 47,
        49, 50, 53, 55, 56],
     [0, 5, 6, 10, 12, 15, 16, 17, 18, 20, 24, 25, 26, 29, 32, 34, 35, 37, 38, 39, 41, 42, 45,
        46, 48, 50, 52, 53, 54, 55, 56, 57],
     [2, 4, 6, 7, 12, 13, 17, 18], [5, 7, 9, 10], [], [5, 6])
  | _ => ([], [], [], [], [], [], [])

private def table1HyperbolicPairs : Fin 10 → List (List ℕ × List ℕ)
  | ⟨0, _⟩ => [([0], []), ([1], [])]
  | ⟨1, _⟩ => [([0], []), ([2], []), ([1], []), ([2, 3], [])]
  | ⟨5, _⟩ => [([0], []), ([], [0])]
  | ⟨6, _⟩ => [([0], []), ([], [0])]
  | ⟨7, _⟩ => [([0], []), ([], [0])]
  | ⟨8, _⟩ => [([0], []), ([1], [])]
  | ⟨9, _⟩ => [([0], []), ([], [0])]
  | _ => []

private theorem table1_dim_cert_0 :
    checkDimCert (table1Length 0) (table2GenExps 0).1 (table2GenExps 0).2.1
      (table2GenExps 0).2.2 (table1AdditiveDim 0) = true := by decide
private theorem table1_dim_cert_1 :
    checkDimCert (table1Length 1) (table2GenExps 1).1 (table2GenExps 1).2.1
      (table2GenExps 1).2.2 (table1AdditiveDim 1) = true := by decide
private theorem table1_dim_cert_2 :
    checkDimCert (table1Length 2) (table2GenExps 2).1 (table2GenExps 2).2.1
      (table2GenExps 2).2.2 (table1AdditiveDim 2) = true := by decide
private theorem table1_dim_cert_3 :
    checkDimCert (table1Length 3) (table2GenExps 3).1 (table2GenExps 3).2.1
      (table2GenExps 3).2.2 (table1AdditiveDim 3) = true := by decide
private theorem table1_dim_cert_4 :
    checkDimCert (table1Length 4) (table2GenExps 4).1 (table2GenExps 4).2.1
      (table2GenExps 4).2.2 (table1AdditiveDim 4) = true := by decide
private theorem table1_dim_cert_5 :
    checkDimCert (table1Length 5) (table2GenExps 5).1 (table2GenExps 5).2.1
      (table2GenExps 5).2.2 (table1AdditiveDim 5) = true := by decide
private theorem table1_dim_cert_6 :
    checkDimCert (table1Length 6) (table2GenExps 6).1 (table2GenExps 6).2.1
      (table2GenExps 6).2.2 (table1AdditiveDim 6) = true := by decide
private theorem table1_dim_cert_7 :
    checkDimCert (table1Length 7) (table2GenExps 7).1 (table2GenExps 7).2.1
      (table2GenExps 7).2.2 (table1AdditiveDim 7) = true := by decide
private theorem table1_dim_cert_8 :
    checkDimCert (table1Length 8) (table2GenExps 8).1 (table2GenExps 8).2.1
      (table2GenExps 8).2.2 (table1AdditiveDim 8) = true := by decide
private theorem table1_dim_cert_9 :
    checkDimCert (table1Length 9) (table2GenExps 9).1 (table2GenExps 9).2.1
      (table2GenExps 9).2.2 (table1AdditiveDim 9) = true := by decide

private theorem table1_so_cert_2 :
    checkSelfOrthogonalCert (table1Length 2) (table2GenExps 2).1 (table2GenExps 2).2.1
      (table2GenExps 2).2.2 = true := by decide
private theorem table1_so_cert_3 :
    checkSelfOrthogonalCert (table1Length 3) (table2GenExps 3).1 (table2GenExps 3).2.1
      (table2GenExps 3).2.2 = true := by decide
private theorem table1_so_cert_4 :
    checkSelfOrthogonalCert (table1Length 4) (table2GenExps 4).1 (table2GenExps 4).2.1
      (table2GenExps 4).2.2 = true := by decide

private theorem table1_sub_cert (i : Fin 10)
    (hi : i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) :
    let w := table1SubcodeWitness i
    checkSubcodeDualCert (table1Length i) (table2GenExps i).1 (table2GenExps i).2.1
      (table2GenExps i).2.2 w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1
      w.2.2.2.2.2.1 w.2.2.2.2.2.2 (table1AdditiveDim i - table1EValue i) = true := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem table1_hyp_cert (i : Fin 10)
    (hi : i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) :
    checkHyperbolicPairs (table1Length i) (table2GenExps i).1 (table2GenExps i).2.1
      (table2GenExps i).2.2 (table1HyperbolicPairs i) = true := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Verified `𝔽_2`-dimension `dim_{𝔽_2}(table1AdditiveCode i) = table1AdditiveDim i` for all
10 Table 1–2 additive cyclic codes over `𝔽_4`. -/
theorem table1AdditiveCode_finrank (i : Fin 10) :
    Module.finrank (ZMod 2) (table1AdditiveCode i) = table1AdditiveDim i := by
  let _ : NeZero (table1Length i) := ⟨by fin_cases i <;> decide⟩
  rw [table1AdditiveCode, finrank_map_cyclicQuotSymm]
  have hcert : checkDimCert (table1Length i) (table2GenExps i).1 (table2GenExps i).2.1
      (table2GenExps i).2.2 (table1AdditiveDim i) = true := by
    fin_cases i
    · exact table1_dim_cert_0
    · exact table1_dim_cert_1
    · exact table1_dim_cert_2
    · exact table1_dim_cert_3
    · exact table1_dim_cert_4
    · exact table1_dim_cert_5
    · exact table1_dim_cert_6
    · exact table1_dim_cert_7
    · exact table1_dim_cert_8
    · exact table1_dim_cert_9
  exact finrank_polyTripleCode_of_bool_cert hcert

/-- Verified nearly self-orthogonality parameter
`nearlySelfOrthogonalParam 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i) = table1EValue i`
for all 10 Table 1–2 additive cyclic codes over `𝔽_4`. -/
theorem table1AdditiveCode_nearlySelfOrthogonalParam (i : Fin 10) :
    nearlySelfOrthogonalParam 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i) =
      table1EValue i := by
  let _ : NeZero (table1Length i) := ⟨by fin_cases i <;> decide⟩
  have hdim := table1AdditiveCode_finrank i
  rw [table1AdditiveCode, finrank_map_cyclicQuotSymm] at hdim
  rw [table1AdditiveCode, nearlySelfOrthogonalParam_map_cyclicQuotSymm]
  have he_bounds : ∀ (hi : i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9),
      (table1HyperbolicPairs i).length = table1EValue i →
      polyNearlySelfOrthogonalParam (ω := omegaF4)
        (polyTripleCode F4 omegaF4 (table1Length i) (table2GenTriple i)) = table1EValue i := by
    intro hi hlen
    have hup : table1AdditiveDim i - table1EValue i ≤
        Module.finrank (ZMod 2) (submoduleToZModSubmodule
          (polyTripleCode F4 omegaF4 (table1Length i) (table2GenTriple i) ⊓
            polySympDual (ω := omegaF4)
              (polyTripleCode F4 omegaF4 (table1Length i) (table2GenTriple i)))) := by
      rw [table2GenTriple]
      exact finrank_inf_dual_ge_of_bool_cert (F := F4) (ω := omegaF4) (table1_sub_cert i hi)
    have hlo : table1EValue i ≤
        polyNearlySelfOrthogonalParam (ω := omegaF4)
          (polyTripleCode F4 omegaF4 (table1Length i) (table2GenTriple i)) := by
      rw [table2GenTriple, ← hlen]
      exact polyNearlySelfOrthogonalParam_ge_of_bool_cert (F := F4) (ω := omegaF4)
        (table1_hyp_cert i hi)
    rw [polyNearlySelfOrthogonalParam_def, hdim] at hlo ⊢
    have hle : table1EValue i ≤ table1AdditiveDim i := by
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    omega
  fin_cases i
  · exact he_bounds (Or.inl rfl) rfl
  · exact he_bounds (Or.inr (Or.inl rfl)) rfl
  · exact polyNearlySelfOrthogonalParam_eq_zero_of_bool_cert table1_so_cert_2
  · exact polyNearlySelfOrthogonalParam_eq_zero_of_bool_cert table1_so_cert_3
  · exact polyNearlySelfOrthogonalParam_eq_zero_of_bool_cert table1_so_cert_4
  · exact he_bounds (Or.inr (Or.inr (Or.inl rfl))) rfl
  · exact he_bounds (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl
  · exact he_bounds (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl
  · exact he_bounds (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) rfl
  · exact he_bounds (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) rfl

private def row0DualPivs : List (ℕ × ℕ × ℕ) :=
  [(0, 1007617, 919552), (1, 2015234, 1839104), (2, 1894404, 154624), (3, 65544, 898048),
   (4, 131088, 1796096), (5, 657440, 173056), (6, 237632, 150528), (7, 475264, 301056),
   (8, 950528, 602112), (9, 1901056, 1204224), (21, 919552, 1340417), (22, 370688, 1808386),
   (23, 1239040, 278532), (24, 1900544, 101384), (25, 1400832, 856080), (26, 368640, 1320992),
   (27, 346112, 1844288), (28, 1255424, 735360), (29, 1998848, 2063616), (30, 1861632, 296448),
   (10, 1797120, 2014208), (12, 1552384, 459776)]

private def row0SumCert : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1007617, 919552, 611090), (1, 2015234, 1839104, 874971), (2, 1384452, 2031616, 98036),
   (3, 188424, 1646592, 446293), (4, 131088, 1796096, 275563), (5, 245792, 2095104, 115223),
   (6, 16448, 1497088, 976257), (7, 475264, 301056, 1004882), (8, 950528, 602112, 368181),
   (9, 1901056, 1204224, 736362), (10, 1221632, 253952, 898454), (11, 665600, 641024, 593071),
   (21, 507904, 600065, 633537), (22, 1015808, 1200130, 830077), (23, 1622016, 886788, 772778),
   (24, 2023424, 1382408, 80313), (25, 1400832, 856080, 410063), (26, 368640, 1320992, 381068),
   (27, 819200, 96320, 442551), (28, 1638400, 192640, 608768), (29, 1925120, 780544, 276717),
   (30, 1417216, 1694208, 387494), (31, 253952, 1348608, 731807), (12, 1331200, 1282048, 911009)]

private theorem row0_dual_mem_cert :
    checkDualBasisMem 21 (table2GenExps 0).1 (table2GenExps 0).2.1 (table2GenExps 0).2.2
      row0DualPivs = true := by decide

private theorem row0_dual_wt_cert :
    checkWeight2Bound 21 22 7 10 row0DualPivs = true := by decide

private theorem row0_sum_mem_cert :
    checkSumBasisMem 21 (table2GenExps 0).1 (table2GenExps 0).2.1 (table2GenExps 0).2.2
      row0SumCert = true := by decide

private theorem row0_sum_wt_cert :
    checkWeight2Bound 21 24 6 12 (row0SumCert.map fun t ↦ (t.1, t.2.1, t.2.2.1)) = true := by
  decide

private theorem table1_0_dual_dist_ge_7 :
    (7 : WithTop ℕ) ≤
      extendedMinDist
        (symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) : Set (Fin 21 → F4)) := by
  have hdimC0 : Module.finrank (ZMod 2) (table1AdditiveCode 0) = 20 :=
    table1AdditiveCode_finrank 0
  have hdim_dual0 : Module.finrank (ZMod 2)
      ↥(symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0)) = 22 := by
    have hsum := finrank_add_finrank_symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0)
    change Module.finrank (ZMod 2) (table1AdditiveCode 0) +
      Module.finrank (ZMod 2) ↥(symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0)) =
      2 * 21 at hsum
    rw [hdimC0] at hsum
    omega
  rw [table1AdditiveCode_def 0, table2GenTriple_def 0] at hdim_dual0 ⊢
  exact extendedMinDist_dual_ge_of_bool_cert (F := F4) (ω := omegaF4) (n := 21) (dimV := 22)
    (D := 7) (m := 10) hdim_dual0 row0_dual_mem_cert row0_dual_wt_cert

private theorem table1_0_sum_dist_ge_6 :
    (6 : WithTop ℕ) ≤
      extendedMinDist
        (((symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) ⊔ table1AdditiveCode 0 :
          Submodule (ZMod 2) (Fin 21 → F4)) : Set (Fin 21 → F4))) := by
  have hdimC0 : Module.finrank (ZMod 2) (table1AdditiveCode 0) = 20 :=
    table1AdditiveCode_finrank 0
  have heC0 : nearlySelfOrthogonalParam 2 F4 omegaF4 21 (table1AdditiveCode 0) = 2 :=
    table1AdditiveCode_nearlySelfOrthogonalParam 0
  have hdim_dual0 : Module.finrank (ZMod 2)
      ↥(symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0)) = 22 := by
    have hsum := finrank_add_finrank_symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0)
    change Module.finrank (ZMod 2) (table1AdditiveCode 0) +
      Module.finrank (ZMod 2) ↥(symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0)) =
      2 * 21 at hsum
    rw [hdimC0] at hsum
    omega
  have hdim_sum0 : Module.finrank (ZMod 2)
      ↥(symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) ⊔ table1AdditiveCode 0) = 24 := by
    let C0 : Submodule (ZMod 2) (Fin 21 → F4) := table1AdditiveCode 0
    have hinf_sup := Submodule.finrank_sup_add_finrank_inf_eq
      (symplecticDual 2 F4 omegaF4 21 C0) C0
    have he_def : nearlySelfOrthogonalParam 2 F4 omegaF4 21 C0 =
        Module.finrank (ZMod 2) C0 -
          Module.finrank (ZMod 2) ↥(C0 ⊓ symplecticDual 2 F4 omegaF4 21 C0) := rfl
    have hdimC0' : Module.finrank (ZMod 2) C0 = 20 := hdimC0
    have heC0' : nearlySelfOrthogonalParam 2 F4 omegaF4 21 C0 = 2 := heC0
    rw [heC0', hdimC0'] at he_def
    have hle_inf : Module.finrank (ZMod 2)
        ↥(C0 ⊓ symplecticDual 2 F4 omegaF4 21 C0) ≤ 20 :=
      hdimC0' ▸ Submodule.finrank_mono inf_le_left
    have hinf_eq : Module.finrank (ZMod 2)
        ↥(symplecticDual 2 F4 omegaF4 21 C0 ⊓ C0) = 18 := by
      rw [inf_comm]
      omega
    rw [hinf_eq, hdim_dual0, hdimC0'] at hinf_sup
    have h24 : Module.finrank (ZMod 2)
        ↥(symplecticDual 2 F4 omegaF4 21 C0 ⊔ C0) = 24 := by omega
    exact h24
  rw [table1AdditiveCode_def 0, table2GenTriple_def 0] at hdim_sum0 ⊢
  exact extendedMinDist_sum_ge_of_bool_cert (F := F4) (ω := omegaF4) (n := 21) (dimV := 24)
    (D := 6) (m := 12) hdim_sum0 row0_sum_mem_cert row0_sum_wt_cert

private theorem table1_1_eq :
    table1AdditiveCode 1 =
      (submoduleToZModSubmodule
        (polyTripleCode F4 omegaF4 35
          { g := polyOfExponents row1GExps, k := polyOfExponents row1KExps,
            h := polyOfExponents [] })).map
          ((TauCeti.cyclicQuotLinearEquiv F4 35).symm.restrictScalars (ZMod 2)).toLinearMap := by
  rw [table1AdditiveCode_def 1, table2GenTriple_def 1]
  have h1 : (table2GenExps 1).1 = row1GExps := rfl
  have h2 : (table2GenExps 1).2.1 = row1KExps := rfl
  have h3 : (table2GenExps 1).2.2 = [] := rfl
  rw [h1, h2, h3]
  rfl

private theorem table1_1_dual_dist_ge_6 :
    (6 : WithTop ℕ) ≤
      extendedMinDist
        (symplecticDual 2 F4 omegaF4 35 (table1AdditiveCode 1) : Set (Fin 35 → F4)) := by
  rw [table1_1_eq]
  exact extendedMinDist_row1_dual_ge_6 (F := F4) (ω := omegaF4)

private theorem table1_1_sum_dist_ge_5 :
    (5 : WithTop ℕ) ≤
      extendedMinDist
        (((symplecticDual 2 F4 omegaF4 35 (table1AdditiveCode 1) ⊔ table1AdditiveCode 1 :
          Submodule (ZMod 2) (Fin 35 → F4)) : Set (Fin 35 → F4))) := by
  rw [table1_1_eq]
  exact extendedMinDist_row1_sum_ge_5 (F := F4) (ω := omegaF4)

/-- **Table 1 & Table 2 (lines 697–726, 736–842)**:
For every row `i : Fin 10`, applying Theorem 5.1 (`quantumStabilizerCodeOfNearlySelfOrthogonal`)
unconditionally to `C^{⊥_s}` where `C = table1AdditiveCode i` over `𝔽_4` (with machine-verified
`dim_{𝔽_2}(C)` and `e(C)`) yields a binary quantum stabilizer code `[[n_Q, k_Q, d]]_2` with
exact `(n_Q, k_Q) = ((table1QuantumParams i).1, (table1QuantumParams i).2.1)` and Theorem 5.1
distance lower bound `min {d(C^{⊥_s}), d(C^{⊥_s} + C) + 1} ≤ d`. -/
theorem table1_quantumCode (i : Fin 10) :
    have : NeZero (table1QuantumParams i).1 := ⟨by fin_cases i <;> decide⟩
    ∃ (d : ℕ),
      extendedMinDist
          (symplecticDual 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i) :
            Set (Fin (table1Length i) → F4)) ⊓
        (extendedMinDist
          (((symplecticDual 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i) ⊔
              table1AdditiveCode i :
            Submodule (ZMod 2) (Fin (table1Length i) → F4)) :
            Set (Fin (table1Length i) → F4))) + 1) ≤ (d : WithTop ℕ) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4
        (table1QuantumParams i).1 (table1QuantumParams i).2.1 d) := by
  have : NeZero (table1Length i) := ⟨by fin_cases i <;> decide⟩
  have : NeZero (table1QuantumParams i).1 := ⟨by fin_cases i <;> decide⟩
  have hdimC := table1AdditiveCode_finrank i
  have heC := table1AdditiveCode_nearlySelfOrthogonalParam i
  let Cdual : Submodule (ZMod 2) (Fin (table1Length i) → F4) :=
    symplecticDual 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i)
  have hdim_dual : Module.finrank (ZMod 2) Cdual =
      2 * table1Length i - table1AdditiveDim i := by
    have hsum := finrank_add_finrank_symplecticDual 2 F4 omegaF4 (table1Length i)
      (table1AdditiveCode i)
    change Module.finrank (ZMod 2) (table1AdditiveCode i) +
      Module.finrank (ZMod 2) Cdual = 2 * table1Length i at hsum
    rw [hdimC] at hsum
    omega
  have he_dual : nearlySelfOrthogonalParam 2 F4 omegaF4 (table1Length i) Cdual =
      2 * (table1Length i - table1AdditiveDim i) + table1EValue i := by
    have hsym := nearlySelfOrthogonalParam_symplecticDual (p := 2) (F := F4) (ω := omegaF4)
      (n := table1Length i) (table1AdditiveCode i)
    change nearlySelfOrthogonalParam 2 F4 omegaF4 (table1Length i) Cdual +
      2 * Module.finrank (ZMod 2) (table1AdditiveCode i) =
      2 * table1Length i +
        nearlySelfOrthogonalParam 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i) at hsym
    rw [hdimC, heC] at hsym
    have hle_dim : table1AdditiveDim i ≤ table1Length i := by
      fin_cases i <;> decide
    omega
  obtain ⟨r, d, Q, h2r, hbound⟩ :=
    quantumStabilizerCodeOfNearlySelfOrthogonal (ω := omegaF4) Cdual hdim_dual
  have hr_eq : r = table1EValue i / 2 := by
    have he_def : nearlySelfOrthogonalParam 2 F4 omegaF4 (table1Length i) Cdual =
        Module.finrank (ZMod 2) Cdual -
          Module.finrank (ZMod 2)
            ↥(Cdual ⊓ symplecticDual 2 F4 omegaF4 (table1Length i) Cdual) := by rfl
    rw [he_dual, hdim_dual] at he_def
    have hle_inf : Module.finrank (ZMod 2)
        ↥(Cdual ⊓ symplecticDual 2 F4 omegaF4 (table1Length i) Cdual) ≤
        2 * table1Length i - table1AdditiveDim i :=
      hdim_dual ▸ Submodule.finrank_mono inf_le_left
    have heven : 2 ∣ table1EValue i := by
      fin_cases i <;> decide
    have hle_dim : table1AdditiveDim i ≤ table1Length i := by
      fin_cases i <;> decide
    omega
  have hnq : table1Length i + r = (table1QuantumParams i).1 := by
    rw [hr_eq]
    fin_cases i <;> decide
  have hkq : (2 * table1Length i - table1AdditiveDim i) + r - table1Length i =
      (table1QuantumParams i).2.1 := by
    rw [hr_eq]
    fin_cases i <;> decide
  have hdd : symplecticDual 2 F4 omegaF4 (table1Length i) Cdual = table1AdditiveCode i :=
    symplecticDual_symplecticDual 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i)
  rw [hdd] at hbound
  refine ⟨d, hbound, ⟨?_⟩⟩
  simpa only [hnq, hkq] using Q

/-- **Example 5.2 (lines 680–686)**: Applying Theorem 5.1 unconditionally to `C^{⊥_s}` where
`C = table1AdditiveCode 0` (`n = 21`, machine-verified `dim_{𝔽_2}(C) = 20`, `e(C) = 2`,
`d(C^{⊥_s}) ≥ 7`, and `d(C^{⊥_s} + C) ≥ 6`) yields a binary quantum stabilizer code
`[[22, 2, d]]_2` with `d ≥ 7`. -/
theorem example5_2_quantumCode :
    ∃ (d : ℕ), 7 ≤ d ∧ Nonempty (QuantumStabilizerCode 2 F4 omegaF4 22 2 d) := by
  obtain ⟨d, hbound, hQ⟩ := table1_quantumCode 0
  have hdual7 : (7 : WithTop ℕ) ≤
      extendedMinDist
        (symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) : Set (Fin 21 → F4)) :=
    table1_0_dual_dist_ge_7
  have hsum6 : (6 : WithTop ℕ) ≤
      extendedMinDist
        (((symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) ⊔ table1AdditiveCode 0 :
          Submodule (ZMod 2) (Fin 21 → F4)) : Set (Fin 21 → F4))) :=
    table1_0_sum_dist_ge_6
  have h7_inf : (7 : WithTop ℕ) ≤
      extendedMinDist
          (symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) : Set (Fin 21 → F4)) ⊓
        (extendedMinDist
          (((symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) ⊔ table1AdditiveCode 0 :
            Submodule (ZMod 2) (Fin 21 → F4)) : Set (Fin 21 → F4))) + 1) := by
    refine le_inf hdual7 ?_
    have hadd := add_le_add hsum6 (le_refl (1 : WithTop ℕ))
    exact le_trans (by decide : (7 : WithTop ℕ) ≤ (6 : WithTop ℕ) + 1) hadd
  exact ⟨d, WithTop.coe_le_coe.mp (le_trans h7_inf hbound), hQ⟩

/-- **Example 5.3 (lines 688–694)**: Applying Theorem 5.1 unconditionally to `C^{⊥_s}` where
`C = table1AdditiveCode 1` has `n = 35`, machine-verified `dim_{𝔽_2}(C) = 20`, `e(C) = 4`
(so `dim C^{⊥_s} = 50`, `e(C^{⊥_s}) = 34`), `d(C^{⊥_s}) ≥ 6`, and `d(C^{⊥_s} + C) ≥ 5` yields
a binary quantum stabilizer code `[[37, 17, d]]_2` with `d ≥ 6`. -/
theorem example5_3_quantumCode :
    ∃ (d : ℕ), 6 ≤ d ∧ Nonempty (QuantumStabilizerCode 2 F4 omegaF4 37 17 d) := by
  obtain ⟨d, hbound, hQ⟩ := table1_quantumCode 1
  have hdual6 : (6 : WithTop ℕ) ≤
      extendedMinDist
        (symplecticDual 2 F4 omegaF4 35 (table1AdditiveCode 1) : Set (Fin 35 → F4)) :=
    table1_1_dual_dist_ge_6
  have hsum5 : (5 : WithTop ℕ) ≤
      extendedMinDist
        (((symplecticDual 2 F4 omegaF4 35 (table1AdditiveCode 1) ⊔ table1AdditiveCode 1 :
          Submodule (ZMod 2) (Fin 35 → F4)) : Set (Fin 35 → F4))) :=
    table1_1_sum_dist_ge_5
  have h6_inf : (6 : WithTop ℕ) ≤
      extendedMinDist
          (symplecticDual 2 F4 omegaF4 35 (table1AdditiveCode 1) : Set (Fin 35 → F4)) ⊓
        (extendedMinDist
          (((symplecticDual 2 F4 omegaF4 35 (table1AdditiveCode 1) ⊔ table1AdditiveCode 1 :
            Submodule (ZMod 2) (Fin 35 → F4)) : Set (Fin 35 → F4))) + 1) := by
    refine le_inf hdual6 ?_
    have hadd := add_le_add hsum5 (le_refl (1 : WithTop ℕ))
    exact le_trans (by decide : (6 : WithTop ℕ) ≤ (5 : WithTop ℕ) + 1) hadd
  exact ⟨d, WithTop.coe_le_coe.mp (le_trans h6_inf hbound), hQ⟩

/-- Certified distance improvement for **Example 5.2** (lines 685–686): the unconditional
`[[22, 2, d]]_2` quantum stabilizer code strictly beats Grassl's previous best-known minimum
distance `table1PrevDist 0 = 6`. -/
theorem example5_2_improves_previous_distance :
    ∃ (d : ℕ), table1PrevDist 0 < d ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 22 2 d) := by
  obtain ⟨d, hd, hQ⟩ := example5_2_quantumCode
  exact ⟨d, lt_of_lt_of_le (by decide : table1PrevDist 0 < 7) hd, hQ⟩

/-- Certified distance improvement for **Example 5.3** (lines 693–694): the unconditional
`[[37, 17, d]]_2` quantum stabilizer code strictly beats Grassl's previous best-known minimum
distance `table1PrevDist 1 = 5`. -/
theorem example5_3_improves_previous_distance :
    ∃ (d : ℕ), table1PrevDist 1 < d ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 37 17 d) := by
  obtain ⟨d, hd, hQ⟩ := example5_3_quantumCode
  exact ⟨d, lt_of_lt_of_le (by decide : table1PrevDist 1 < 6) hd, hQ⟩

/-- **Secondary quantum codes derived from `[[52, 24, d]]_2` (line 729)**:
Applying Theorem 2.2(3) (`QuantumStabilizerCode.subcode`, up to 3 times) and Theorem 2.2(1)
(`QuantumStabilizerCode.lengthen`) to a `[[52, 24, d]]_2` binary quantum stabilizer code yields all
7 secondary quantum codes `[[52, 23, d]]_2`, `[[52, 22, d]]_2`, `[[52, 21, d]]_2`,
`[[53, 24, d]]_2`, `[[53, 23, d]]_2`, `[[53, 22, d]]_2`, and `[[53, 21, d]]_2`. -/
theorem secondaryCodesFrom52_24 {d : ℕ} (Q : QuantumStabilizerCode 2 F4 omegaF4 52 24 d) :
    Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 23 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 22 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 21 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 24 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 23 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 22 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 21 d) := by
  obtain ⟨Q52_23⟩ := Q.subcode (by decide)
  obtain ⟨Q52_22⟩ := Q52_23.subcode (by decide)
  obtain ⟨Q52_21⟩ := Q52_22.subcode (by decide)
  obtain ⟨Q53_24⟩ := Q.lengthen (by decide)
  obtain ⟨Q53_23⟩ := Q53_24.subcode (by decide)
  obtain ⟨Q53_22⟩ := Q53_23.subcode (by decide)
  obtain ⟨Q53_21⟩ := Q53_22.subcode (by decide)
  exact ⟨⟨Q52_23⟩, ⟨Q52_22⟩, ⟨Q52_21⟩,
    ⟨Q53_24⟩, ⟨Q53_23⟩, ⟨Q53_22⟩, ⟨Q53_21⟩⟩

/-- **Secondary quantum codes derived from Row 7 (`i = 6`) of Tables 1–2 (lines 713, 728–729)**:
Constructing `[[52, 24, d]]_2` unconditionally from `C = table1AdditiveCode 6` via Theorem 5.1
and applying Theorem 2.2(1),(3) produces all 7 secondary quantum codes with Theorem 5.1 distance
lower bound `min {d(C^{⊥_s}), d(C^{⊥_s} + C) + 1} ≤ d`. -/
theorem secondaryCodesFromTable1Row6 :
    ∃ (d : ℕ),
      extendedMinDist
          (symplecticDual 2 F4 omegaF4 51 (table1AdditiveCode 6) : Set (Fin 51 → F4)) ⊓
        (extendedMinDist
          (((symplecticDual 2 F4 omegaF4 51 (table1AdditiveCode 6) ⊔
              table1AdditiveCode 6 : Submodule (ZMod 2) (Fin 51 → F4)) :
            Set (Fin 51 → F4))) + 1) ≤ (d : WithTop ℕ) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 24 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 23 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 22 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 21 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 24 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 23 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 22 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 21 d) := by
  obtain ⟨d, hbound, ⟨Q⟩⟩ := table1_quantumCode 6
  exact ⟨d, hbound, ⟨Q⟩, secondaryCodesFrom52_24 Q⟩

end BinaryQuantumTables

/-! ### Compiling Counterexamples on Genuine Carriers for `README.md#formalization-notes` -/

section SourceErrataCounterexamples

private theorem mem_irredFactors_of_monic_irred_dvd {p n : ℕ} [Fact p.Prime] (hn0 : n ≠ 0)
    {f : (ZMod p)[X]} (hmon : f.Monic) (hirr : Irreducible f) (hdvd : f ∣ X ^ n - 1) :
    f ∈ irredFactors p n := by
  have hxn_ne : (X ^ n - 1 : (ZMod p)[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero
  obtain ⟨q, hq_mem, hq_assoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hxn_ne hirr hdvd
  have hq_monic : q.Monic := by
    have hnorm : normalize q = q := UniqueFactorizationMonoid.normalize_normalized_factor q hq_mem
    rw [← hnorm]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem).ne_zero
  have hq_eq : q = f := Polynomial.eq_of_monic_of_associated hq_monic hmon hq_assoc.symm
  rw [irredFactors_def, Multiset.mem_toFinset]
  exact hq_eq ▸ hq_mem

/-- **Counterexample 1 (`README.md#formalization-notes` Item 1 — Lemma 3.4(4) &
Proposition 3.7)**:
For `p = 3`, `n = 2`, and `f = X - 1 ∈ irredFactors 3 2` (`f.natDegree = 1`), the exact count
of proper nonzero additive cyclic subcodes of `N_f` over `𝔽_9` satisfies
`Fintype.card (IrredSubcodeIndex 3 f) = 4`, disproving the paper's `p = 2` formula
`2 ^ deg f + 1 = 3`. -/
theorem erratum_lemma3_4_counterexample :
    ∃ (f : (ZMod 3)[X]), f ∈ irredFactors 3 2 ∧ f.natDegree = 1 ∧
      Fintype.card (IrredSubcodeIndex 3 f) = 4 ∧
      Fintype.card (IrredSubcodeIndex 3 f) ≠ 2 ^ f.natDegree + 1 := by
  let f : (ZMod 3)[X] := X - 1
  have hmon : f.Monic := Polynomial.monic_X_sub_C (1 : ZMod 3)
  have hirr : Irreducible f := Polynomial.irreducible_X_sub_C (1 : ZMod 3)
  have hdvd : f ∣ X ^ 2 - 1 := by
    refine ⟨X + 1, ?_⟩
    dsimp only [f]
    ring
  have hf_mem : f ∈ irredFactors 3 2 :=
    mem_irredFactors_of_monic_irred_dvd (by decide) hmon hirr hdvd
  have hdeg : f.natDegree = 1 := Polynomial.natDegree_X_sub_C (1 : ZMod 3)
  have hcard : Fintype.card (IrredSubcodeIndex 3 f) = 4 := by
    rw [card_irredSubcodeIndex, hdeg]
    · decide
    · omega
  refine ⟨f, hf_mem, hdeg, hcard, ?_⟩
  rw [hcard, hdeg]
  decide

/-- **Counterexample 2 (`README.md#formalization-notes` Item 2 — Section 3 Linearity Remark, line
344)**:
Over `𝔽_4` (`p = 2, n = 3`), the single-generator additive cyclic code
`C = ⟨(X + ω)(X - 1)⟩_{(ZMod 2)[X]} = ⟨X(X - 1) + ω(X - 1)⟩` is `𝔽_4`-linear
(`IsLinearCyclicCode C`), yet its canonical generator triple
`canonicalGenTriple hcop C = { g := X(X - 1), k := X - 1, h := 0 }` satisfies `t.g ≠ t.h` and
`t.k ≠ 0` (disproving the claim that every `𝔽_{p^2}`-linear cyclic code has canonical triple with
`g = h` and `k = 0`). -/
theorem erratum_linearityRemark_counterexample :
    let t : ComponentGenTriple 2 := { g := X * (X - 1), k := X - 1, h := 0 }
    IsLinearCyclicCode (polyTripleCode F4 omegaF4 3 t) ∧
      canonicalGenTriple (ω := omegaF4) (by decide : Nat.Coprime 3 2)
        (polyTripleCode F4 omegaF4 3 t) = t ∧
      t.g ≠ t.h ∧ t.k ≠ 0 := by
  intro t
  let gen : PolyQuot F4 3 := mkPolyQuot 3 ((X + Polynomial.C omegaF4) * (X - 1))
  have hcode_eq : polyTripleCode F4 omegaF4 3 t = fpSpan (p := 2) gen := by
    have hh0 : fpSpan (p := 2)
        (mkPolyQuot 3 (Polynomial.C omegaF4 * t.h.map (algebraMap (ZMod 2) F4))) = ⊥ := by
      ext z; simp [fpSpan_def, t]
    have hgen_eq : mkPolyQuot 3 (t.g.map (algebraMap (ZMod 2) F4) +
        Polynomial.C omegaF4 * t.k.map (algebraMap (ZMod 2) F4)) = gen := by
      dsimp only [t, gen]
      simp only [mkPolyQuot_apply, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one]
      congr 1
      ring
    rw [polyTripleCode_def, hh0, sup_bot_eq, hgen_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcode_eq, isLinearCyclicCode_iff_mul_omega (ω := omegaF4)]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨Q, rfl⟩
    have hcomm : mkPolyQuot 3 (Polynomial.C omegaF4) * (Q • gen) =
        Q • (mkPolyQuot 3 (Polynomial.C omegaF4) * gen) := by
      simp only [zmodPoly_smul_def, mkPolyQuot_apply]; ring
    rw [hcomm]
    refine Submodule.smul_mem _ Q (Submodule.mem_span_singleton.mpr ⟨X + 1, ?_⟩)
    have hmul_id : mkPolyQuot 3 (Polynomial.C omegaF4) * gen = (X + 1 : (ZMod 2)[X]) • gen := by
      simp only [gen, zmodPoly_smul_def, mkPolyQuot_apply, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, ← map_mul]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-1, ?_⟩
      have h2 : (2 : F4) = 0 := by
        rw [← map_ofNat (algebraMap (ZMod 2) F4) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
      have hsq : Polynomial.C (omegaF4 ^ 2) = Polynomial.C omegaF4 + 1 := by
        rw [omegaF4_sq, map_add, map_one]
      have hid : Polynomial.C omegaF4 * ((X + Polynomial.C omegaF4) * (X - 1)) -
          (X + 1) * ((X + Polynomial.C omegaF4) * (X - 1)) =
          (X ^ 3 - 1) * (-1) +
            (Polynomial.C (omegaF4 ^ 2) - Polynomial.C omegaF4 - 1) * (X - 1) +
            Polynomial.C (2 : F4) * (X - 1) := by
        simp only [map_ofNat, map_pow]
        ring
      rw [hid, hsq, h2, map_zero]
      simp
    rw [hmul_id]
  · have hcop : Nat.Coprime 3 2 := by decide
    let f₂ : (ZMod 2)[X] := X ^ 2 + X + 1
    have hx1_deg : (X + 1 : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (Polynomial.degree_X_le.trans_lt (by decide))
          (Polynomial.degree_one_le.trans_lt (by decide)))
    have hf₂_eq : f₂ = X ^ 2 + (X + 1) := by dsimp only [f₂]; ring
    have hf₂_monic : f₂.Monic := hf₂_eq ▸ (Polynomial.monic_X_pow 2).add_of_left hx1_deg
    have hdeg₂ : f₂.natDegree = 2 := by
      rw [hf₂_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hx1_deg, Polynomial.natDegree_X_pow]
    have hirr₂ : Irreducible f₂ := by
      rw [irreducible_iff]
      refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
      intro a b hab
      have hz2_one : ∀ u : ZMod 2, u ≠ 0 → u = 1 := fun u hu ↦ by
        fin_cases u
        · exact absurd rfl hu
        · rfl
      have hev1 : ∀ x : ZMod 2, f₂.eval x = 1 := fun x ↦ by
        dsimp only [f₂]
        rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        fin_cases x <;> rfl
      have hf₂_ne : f₂ ≠ 0 := hf₂_monic.ne_zero
      have ha0 : a ≠ 0 := fun h ↦ hf₂_ne (hab.trans (by rw [h, zero_mul]))
      have hb0 : b ≠ 0 := fun h ↦ hf₂_ne (hab.trans (by rw [h, mul_zero]))
      have hmul_deg := Polynomial.natDegree_mul ha0 hb0
      rw [← hab, hdeg₂] at hmul_deg
      by_cases ha_deg : a.natDegree = 0
      · left
        have ha_eq : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
        have hc0 : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by rw [ha_eq, h, map_zero])
        rw [ha_eq, hz2_one (a.coeff 0) hc0, map_one]
        exact isUnit_one
      · by_cases hb_deg : b.natDegree = 0
        · right
          have hb_eq : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb_deg
          have hc0 : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by rw [hb_eq, h, map_zero])
          rw [hb_eq, hz2_one (b.coeff 0) hc0, map_one]
          exact isUnit_one
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          have hlc_ne : a.coeff 1 ≠ 0 := by
            rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
          have ha_ev : a.eval (a.coeff 0) = 0 := by
            rw [Polynomial.eval_eq_sum_range, ha1, Finset.sum_range_succ, Finset.sum_range_one,
              pow_zero, mul_one, pow_one, hz2_one (a.coeff 1) hlc_ne, one_mul]
            have hadd2 : ∀ u : ZMod 2, u + u = 0 := fun u ↦ by fin_cases u <;> rfl
            exact hadd2 (a.coeff 0)
          have hf_ev : f₂.eval (a.coeff 0) = 0 := by
            rw [hab, Polynomial.eval_mul, ha_ev, zero_mul]
          have h1 := hev1 (a.coeff 0)
          rw [hf_ev] at h1
          exact zero_ne_one h1
    have hf₂_mem : f₂ ∈ irredFactors 2 3 :=
      mem_irredFactors_of_monic_irred_dvd (by decide) hf₂_monic hirr₂
        ⟨X - 1, by dsimp only [f₂]; ring⟩
    have hcof : cofactor 3 f₂ = X - 1 := by
      have hm := mul_cofactor_eq (p := 2) (n := 3) hcop hf₂_mem
      have hm' : f₂ * cofactor 3 f₂ = f₂ * (X - 1) := by rw [hm]; dsimp only [f₂]; ring
      exact mul_left_cancel₀ hf₂_monic.ne_zero hm'
    let idx : {A : (ZMod 2)[X] // A.natDegree < f₂.natDegree} :=
      ⟨X, by rw [hdeg₂, Polynomial.natDegree_X]; decide⟩
    have hC_sub : polyTripleCode F4 omegaF4 3 t =
        canonicalIrredSubcode 2 F4 omegaF4 3 f₂ (some idx) := by
      rw [hcode_eq, canonicalIrredSubcode_def, canonicalIrredGenElem_def]
      congr 1
      dsimp only [idx]
      rw [componentGen_def, hcof, zmodPoly_smul_def]
      simp only [gen, mkPolyQuot_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
        ← map_mul, ← map_add]
      congr 1
      ring
    have hle_Nf₂ : polyTripleCode F4 omegaF4 3 t ≤ componentSubmodule 2 F4 3 f₂ := by
      rw [hC_sub, canonicalIrredSubcode_def, fpSpan_def, Submodule.span_singleton_le_iff_mem]
      exact canonicalIrredGenElem_mem F4 omegaF4 f₂ (some idx)
    have hcomp_other : ∀ f ∈ (irredFactors 2 3).attach, f ≠ ⟨f₂, hf₂_mem⟩ →
        componentGenTriple (ω := omegaF4) hcop f.2
          (polyTripleCode F4 omegaF4 3 t ⊓ componentSubmodule 2 F4 3 f.1) = ⟨0, 0, 0⟩ := by
      intro f _ hfne
      have hindep := (iSupIndep_component_inf hcop F4 ⊤).1
      have hdisj := hindep.pairwiseDisjoint (i := ⟨f₂, hf₂_mem⟩) (j := f) (fun h ↦ hfne h.symm)
      change Disjoint (⊤ ⊓ componentSubmodule 2 F4 3 f₂)
        (⊤ ⊓ componentSubmodule 2 F4 3 f.1) at hdisj
      rw [top_inf_eq, top_inf_eq, Submodule.disjoint_def] at hdisj
      have hbot : polyTripleCode F4 omegaF4 3 t ⊓ componentSubmodule 2 F4 3 f.1 = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxC, hxf⟩
        exact hdisj x (hle_Nf₂ hxC) hxf
      rw [componentGenTriple_def, hbot]
      exact dite_eq_left rfl
    have hcomp_f₂ : componentGenTriple (ω := omegaF4) hcop hf₂_mem
        (polyTripleCode F4 omegaF4 3 t ⊓ componentSubmodule 2 F4 3 f₂) = t := by
      rw [inf_eq_left.mpr hle_Nf₂]
      have hlt_ne := canonicalIrredSubcode_lt_and_ne_bot (ω := omegaF4) hcop hf₂_mem (some idx)
      rw [← hC_sub] at hlt_ne
      rw [componentGenTriple_def, dite_eq_right hlt_ne.2, dite_eq_left hlt_ne.1]
      have hspec := Classical.choose_spec
        (exists_canonicalIrredSubcode_eq (ω := omegaF4) hcop hf₂_mem hlt_ne.1 hlt_ne.2)
      have hidx_eq :
          Classical.choose
              (exists_canonicalIrredSubcode_eq (ω := omegaF4) hcop hf₂_mem hlt_ne.1 hlt_ne.2) =
            some idx := by
        apply canonicalIrredSubcode_injective (ω := omegaF4) hcop hf₂_mem
        rw [← hspec, hC_sub]
      rw [hidx_eq]
      dsimp only [idx, t]
      rw [hcof]
    rw [canonicalGenTriple_def]
    congr 1
    · rw [Finset.sum_eq_single ⟨f₂, hf₂_mem⟩]
      · exact congrArg ComponentGenTriple.g hcomp_f₂
      · intro f hf hfne; exact congrArg ComponentGenTriple.g (hcomp_other f hf hfne)
      · intro h; exact absurd (Finset.mem_attach _ ⟨f₂, hf₂_mem⟩) h
    · rw [Finset.sum_eq_single ⟨f₂, hf₂_mem⟩]
      · exact congrArg ComponentGenTriple.k hcomp_f₂
      · intro f hf hfne; exact congrArg ComponentGenTriple.k (hcomp_other f hf hfne)
      · intro h; exact absurd (Finset.mem_attach _ ⟨f₂, hf₂_mem⟩) h
    · rw [Finset.sum_eq_single ⟨f₂, hf₂_mem⟩]
      · exact congrArg ComponentGenTriple.h hcomp_f₂
      · intro f hf hfne; exact congrArg ComponentGenTriple.h (hcomp_other f hf hfne)
      · intro h; exact absurd (Finset.mem_attach _ ⟨f₂, hf₂_mem⟩) h
  · intro hgh
    have hcoeff : (X * (X - 1) : (ZMod 2)[X]).coeff 2 = (0 : (ZMod 2)[X]).coeff 2 :=
      congrArg (fun P : (ZMod 2)[X] ↦ P.coeff 2) hgh
    rw [Polynomial.coeff_zero, mul_sub, mul_one, Polynomial.coeff_sub, ← sq,
      Polynomial.coeff_X_pow_self, Polynomial.coeff_X] at hcoeff
    exact one_ne_zero hcoeff
  · intro hk0
    have hcoeff : (X - 1 : (ZMod 2)[X]).coeff 1 = (0 : (ZMod 2)[X]).coeff 1 :=
      congrArg (fun P : (ZMod 2)[X] ↦ P.coeff 1) hk0
    rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X, ite_eq_left rfl,
      Polynomial.coeff_one, ite_eq_right (by decide)] at hcoeff
    exact one_ne_zero hcoeff

/-- **Counterexample 3 (`README.md#formalization-notes` Item 3 — Theorem 4.10 when
`gcd(n, p - 1) > 2`)**:
For `p = 5` and `n = 4` (`Nat.Coprime 4 5`), the polynomials `f₁ = X - 2` and `f₂ = X - 3` are
distinct monic irreducible factors of `X^4 - 1` over `ZMod 5` with
`recipIrredFactor f₁ = f₂ ≠ f₁` and `f₁.natDegree = 1`. Setting
`C = N_{f₁} ⊔ canonicalIrredSubcode f₂ none` (with all other components `⊥`) yields
`polyNearlySelfOrthogonalParam (ω := ω) C = 2`, disproving the paper's two-case classification
when `gcd(n, p - 1) = 4 > 2`. -/
theorem erratum_thm4_10_counterexample {F : Type*} [Field F] [Algebra (ZMod 5) F]
    {ω : F} [QuadraticBasis 5 F ω] :
    ∃ (C : Submodule (ZMod 5)[X] (PolyQuot F 4)),
      polyNearlySelfOrthogonalParam (ω := ω) C = 2 ∧
      ¬ (∃ f : irredFactors 5 4, recipIrredFactor f.1 = f.1 ∧ f.1.natDegree = 1 ∧
          C ⊓ componentSubmodule 5 F 4 f.1 = componentSubmodule 5 F 4 f.1) ∧
      ¬ (∃ f : irredFactors 5 4, recipIrredFactor f.1 = f.1 ∧ f.1.natDegree = 2 ∧
          ∃ s : {A : (ZMod 5)[X] // A.natDegree < f.1.natDegree},
            C ⊓ componentSubmodule 5 F 4 f.1 = canonicalIrredSubcode 5 F ω 4 f.1 (some s)) := by
  have hcop : Nat.Coprime 4 5 := by decide
  let f₁ : (ZMod 5)[X] := X - 2
  let f₂ : (ZMod 5)[X] := X - 3
  have h5_poly : (5 : (ZMod 5)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (5 : ZMod 5) = 0 from rfl, map_zero]
  have h6_poly : (6 : (ZMod 5)[X]) = 1 := by
    rw [← Polynomial.C_ofNat, show (6 : ZMod 5) = 1 from rfl, map_one]
  have h10_poly : (10 : (ZMod 5)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (10 : ZMod 5) = 0 from rfl, map_zero]
  have hf₁_mem : f₁ ∈ irredFactors 5 4 := by
    refine mem_irredFactors_of_monic_irred_dvd (by decide)
      (Polynomial.monic_X_sub_C 2) (Polynomial.irreducible_X_sub_C 2)
      ⟨X ^ 3 + 2 * X ^ 2 + 4 * X + 3, ?_⟩
    dsimp only [f₁]
    calc
      (X ^ 4 - 1 : (ZMod 5)[X]) = -(6 : (ZMod 5)[X]) - X * 5 + X ^ 4 := by
        rw [h6_poly, h5_poly]; ring
      _ = (X - 2) * (X ^ 3 + 2 * X ^ 2 + 4 * X + 3) := by ring
  have hf₂_mem : f₂ ∈ irredFactors 5 4 := by
    refine mem_irredFactors_of_monic_irred_dvd (by decide)
      (Polynomial.monic_X_sub_C 3) (Polynomial.irreducible_X_sub_C 3)
      ⟨X ^ 3 + 3 * X ^ 2 + 4 * X + 2, ?_⟩
    dsimp only [f₂]
    calc
      (X ^ 4 - 1 : (ZMod 5)[X]) = -(6 : (ZMod 5)[X]) - X * 10 - X ^ 2 * 5 + X ^ 4 := by
        rw [h6_poly, h10_poly, h5_poly]; ring
      _ = (X - 3) * (X ^ 3 + 3 * X ^ 2 + 4 * X + 2) := by ring
  have hrecip : recipIrredFactor f₁ = f₂ := by
    ext i
    rw [recipIrredFactor_def]
    have hdeg1 : f₁.natDegree = 1 := Polynomial.natDegree_X_sub_C 2
    have hc0 : (f₁.coeff 0)⁻¹ = 2 := by
      have : f₁.coeff 0 = 3 := by simp [f₁]; rfl
      rw [this]
      exact inv_eq_of_mul_eq_one_right rfl
    rw [hc0, Polynomial.coeff_C_mul, Polynomial.coeff_reverse, hdeg1]
    cases i with
    | zero => simp [f₁, f₂]; rfl
    | succ i =>
      cases i with
      | zero => simp [f₁, f₂]; rfl
      | succ i =>
        change 2 * f₁.coeff (if i + 1 + 1 ≤ 1 then 1 - (i + 1 + 1) else i + 1 + 1) =
          f₂.coeff (i + 1 + 1)
        split_ifs
        · omega
        · simp [f₁, f₂, Polynomial.coeff_X]
  have hf₁_ne_f₂ : f₁ ≠ f₂ := by
    intro h
    have hc : (2 : ZMod 5) = 3 := by
      simpa [f₁, f₂] using congrArg (fun P : (ZMod 5)[X] ↦ P.coeff 0) h
    exact absurd hc (by decide)
  let C : Submodule (ZMod 5)[X] (PolyQuot F 4) :=
    componentSubmodule 5 F 4 f₁ ⊔ canonicalIrredSubcode 5 F ω 4 f₂ none
  have hcomp_f₁ : C ⊓ componentSubmodule 5 F 4 f₁ = componentSubmodule 5 F 4 f₁ := by
    apply le_antisymm inf_le_right
    exact le_inf le_sup_left le_rfl
  have hcomp_f₂ :
      C ⊓ componentSubmodule 5 F 4 f₂ = canonicalIrredSubcode 5 F ω 4 f₂ none := by
    have hsub_le := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).1.le
    apply le_antisymm
    · rintro x ⟨hxC, hxf₂⟩
      rcases Submodule.mem_sup.mp hxC with ⟨a, haf₁, b, hbf₂, rfl⟩
      have ha_f₂ : a ∈ componentSubmodule 5 F 4 f₂ := by
        have hab : a = (a + b) - b := (add_sub_cancel_right a b).symm
        rw [hab]
        exact (componentSubmodule 5 F 4 f₂).sub_mem hxf₂ (hsub_le hbf₂)
      have hindep := (iSupIndep_component_inf hcop F ⊤).1
      have hdisj :=
        hindep.pairwiseDisjoint (i := ⟨f₁, hf₁_mem⟩) (j := ⟨f₂, hf₂_mem⟩)
          (fun h ↦ hf₁_ne_f₂ (congrArg Subtype.val h))
      change Disjoint _ _ at hdisj
      rw [Submodule.disjoint_def] at hdisj
      have ha0 : a = 0 := hdisj a (by simpa using haf₁) (by simpa using ha_f₂)
      rw [ha0, zero_add]
      exact hbf₂
    · exact le_inf le_sup_right hsub_le
  have hcomp_other : ∀ g : irredFactors 5 4, g.1 ≠ f₁ → g.1 ≠ f₂ →
      C ⊓ componentSubmodule 5 F 4 g.1 = ⊥ := by
    intro g hg1 hg2
    rw [eq_bot_iff]
    rintro x ⟨hxC, hxg⟩
    rcases Submodule.mem_sup.mp hxC with ⟨a, haf₁, b, hbf₂, rfl⟩
    have hindep := (iSupIndep_component_inf hcop F ⊤).1
    have hsub_le := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).1.le
    have hmem_g1 : a + b ∈ componentSubmodule 5 F 4 f₁ ⊔ componentSubmodule 5 F 4 f₂ :=
      Submodule.add_mem_sup haf₁ (hsub_le hbf₂)
    have hdisj_bi : Disjoint
        ((⊤ : Submodule (ZMod 5)[X] (PolyQuot F 4)) ⊓ componentSubmodule 5 F 4 g.1)
        (⨆ h ∈ ({⟨f₁, hf₁_mem⟩, ⟨f₂, hf₂_mem⟩} : Set (irredFactors 5 4)),
          (⊤ : Submodule (ZMod 5)[X] (PolyQuot F 4)) ⊓ componentSubmodule 5 F 4 h.1) := by
      refine hindep.disjoint_biSup ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hg1 rfl
      · exact hg2 rfl
    have hmem_bi :
        a + b ∈ ⨆ h ∈ ({⟨f₁, hf₁_mem⟩, ⟨f₂, hf₂_mem⟩} :
            Set (irredFactors 5 4)),
          (⊤ : Submodule (ZMod 5)[X] (PolyQuot F 4)) ⊓
            componentSubmodule 5 F 4 h.1 := by
      rcases Submodule.mem_sup.mp hmem_g1 with ⟨u, hu, v, hv, huv⟩
      rw [← huv]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_iSup_of_mem ⟨f₁, hf₁_mem⟩
          (Submodule.mem_iSup_of_mem (by simp) (by simpa [top_inf_eq] using hu))
      · exact Submodule.mem_iSup_of_mem ⟨f₂, hf₂_mem⟩
          (Submodule.mem_iSup_of_mem (by simp) (by simpa [top_inf_eq] using hv))
    rw [Submodule.disjoint_def] at hdisj_bi
    exact hdisj_bi (a + b) ⟨trivial, hxg⟩ hmem_bi
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [polyNearlySelfOrthogonalParam_eq_two_iff (ω := ω) hcop C]
    right; right
    refine ⟨⟨f₁, hf₁_mem⟩, by rw [hrecip]; exact hf₁_ne_f₂.symm,
      Polynomial.natDegree_X_sub_C 2, ?_, ?_, ?_⟩
    · rw [componentDefect_def]; dsimp only
      have hne1 : recipIrredFactor f₁ ≠ f₁ := by rw [hrecip]; exact hf₁_ne_f₂.symm
      have h1 : (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor f₁) =
          componentSubmodule 5 F 4 (recipIrredFactor f₁)) ↔ False := by
        rw [hrecip, hcomp_f₂]
        exact iff_false_intro
          (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).1.ne
      have h2 : (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor f₁) = ⊥) ↔ False := by
        rw [hrecip, hcomp_f₂]
        exact iff_false_intro (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).2
      simp only [hne1, ↓reduceIte, hcomp_f₁, h1, h2]
      exact Polynomial.natDegree_X_sub_C 2
    · rw [componentDefect_def]; dsimp only
      have hrecip2 : recipIrredFactor (recipIrredFactor f₁) = f₁ :=
        recipIrredFactor_involutive_of_mem hcop hf₁_mem
      have hne2 : recipIrredFactor (recipIrredFactor f₁) ≠ recipIrredFactor f₁ := by
        rw [hrecip2, hrecip]; exact hf₁_ne_f₂
      have h1 : (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor f₁) =
          componentSubmodule 5 F 4 (recipIrredFactor f₁)) ↔ False := by
        rw [hrecip, hcomp_f₂]
        exact iff_false_intro
          (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).1.ne
      have h2 : (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor f₁) = ⊥) ↔ False := by
        rw [hrecip, hcomp_f₂]
        exact iff_false_intro (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).2
      have h2b :
          (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor (recipIrredFactor f₁)) = ⊥) ↔
            False := by
        rw [hrecip2, hcomp_f₁]
        exact iff_false_intro (componentSubmodule_ne_bot_of_mem (ω := ω) hcop hf₁_mem)
      have h3 : (∀ s, ¬ (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor f₁) =
            canonicalIrredSubcode 5 F ω 4 (recipIrredFactor f₁) (some s) ∧
          C ⊓ componentSubmodule 5 F 4 (recipIrredFactor (recipIrredFactor f₁)) =
            canonicalIrredSubcode 5 F ω 4 (recipIrredFactor (recipIrredFactor f₁))
              (dualIrredSubcodeIndex hcop
                (recipIrredFactor_mem_irredFactors hcop hf₁_mem) (some s)))) := by
        rintro s ⟨_, h2'⟩
        have hne_top := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop
          (recipIrredFactor_mem_irredFactors hcop
            (recipIrredFactor_mem_irredFactors hcop hf₁_mem))
          (dualIrredSubcodeIndex hcop
            (recipIrredFactor_mem_irredFactors hcop hf₁_mem) (some s))).1.ne
        rw [← h2', hrecip2, hcomp_f₁] at hne_top
        exact hne_top rfl
      have h4 :
          (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor (recipIrredFactor f₁)) =
            canonicalIrredSubcode 5 F ω 4 (recipIrredFactor (recipIrredFactor f₁)) none) ↔
              False := by
        rw [hrecip2, hcomp_f₁]
        exact iff_false_intro
          (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₁_mem none).1.ne.symm
      simp only [hne2, ↓reduceIte, h1, h2, h2b, or_self, h3, exists_false, h4, and_false]
      rw [hrecip]
      exact Polynomial.natDegree_X_sub_C 3
    · intro g hgf1 hgf2
      have hg1 : g.1 ≠ f₁ := fun h ↦ hgf1 (Subtype.ext h)
      have hg2 : g.1 ≠ f₂ := fun h ↦ hgf2 (Subtype.ext (by dsimp only; rw [hrecip]; exact h))
      rw [componentDefect_def]; dsimp only
      by_cases hgeq : recipIrredFactor g.1 = g.1
      · rw [ite_eq_left hgeq,
          ite_eq_right (by
            rw [hcomp_other g hg1 hg2]
            exact (componentSubmodule_ne_bot_of_mem (ω := ω) hcop g.2).symm),
          ite_eq_left (Or.inl (hcomp_other g hg1 hg2))]
      · rw [ite_eq_right hgeq,
          ite_eq_right (by
            rw [hcomp_other g hg1 hg2]
            exact (componentSubmodule_ne_bot_of_mem (ω := ω) hcop g.2).symm),
          ite_eq_left (Or.inl (hcomp_other g hg1 hg2))]
  · rintro ⟨f, hf_eq, _, htop⟩
    by_cases hgf1 : f.1 = f₁
    · rw [hgf1, hrecip] at hf_eq
      exact hf₁_ne_f₂ hf_eq.symm
    · by_cases hgf2 : f.1 = f₂
      · rw [hgf2, hcomp_f₂] at htop
        exact (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).1.ne htop
      · rw [hcomp_other f hgf1 hgf2] at htop
        exact componentSubmodule_ne_bot_of_mem (ω := ω) hcop f.2 htop.symm
  · rintro ⟨f, _, hdeg2, _⟩
    have hdeg1 : f.1.natDegree = 1 := by
      have hdvd := dvd_X_pow_sub_one_of_mem_irredFactors hcop f.2
      have hirr := irreducible_of_mem_irredFactors f.2
      have hsplit : (X ^ 4 - 1 : (ZMod 5)[X]) = (X - 1) * (X - 2) * (X - 3) * (X - 4) := by
        have h24 : (Polynomial.C (24 : ZMod 5) : (ZMod 5)[X]) = -1 := by
          have : (24 : ZMod 5) = -1 := rfl
          rw [this, map_neg, map_one]
        have h50 : (Polynomial.C (50 : ZMod 5) : (ZMod 5)[X]) = 0 := by
          have : (50 : ZMod 5) = 0 := rfl
          rw [this, map_zero]
        have h35 : (Polynomial.C (35 : ZMod 5) : (ZMod 5)[X]) = 0 := by
          have : (35 : ZMod 5) = 0 := rfl
          rw [this, map_zero]
        have h10 : (Polynomial.C (10 : ZMod 5) : (ZMod 5)[X]) = 0 := by
          have : (10 : ZMod 5) = 0 := rfl
          rw [this, map_zero]
        calc
          (X ^ 4 - 1 : (ZMod 5)[X]) =
              Polynomial.C (24 : ZMod 5) - X * Polynomial.C (50 : ZMod 5) +
                X ^ 2 * Polynomial.C (35 : ZMod 5) -
                X ^ 3 * Polynomial.C (10 : ZMod 5) + X ^ 4 := by
            rw [h24, h50, h35, h10]; ring
          _ = (X - 1) * (X - 2) * (X - 3) * (X - 4) := by
            simp only [map_ofNat]
            ring
      have hdvd_prod : f.1 ∣ (X - 1) * (X - 2) * (X - 3) * (X - 4) := by
        rw [← hsplit]; exact hdvd
      rcases hirr.prime.dvd_or_dvd hdvd_prod with h123 | h4
      · rcases hirr.prime.dvd_or_dvd h123 with h12 | h3
        · rcases hirr.prime.dvd_or_dvd h12 with h1 | h2
          · have hle := Polynomial.natDegree_le_of_dvd h1 (Polynomial.X_sub_C_ne_zero 1)
            rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C] at hle
            have hpos := natDegree_pos_of_mem_irredFactors f.2
            omega
          · have hle := Polynomial.natDegree_le_of_dvd h2 (Polynomial.X_sub_C_ne_zero 2)
            rw [← Polynomial.C_ofNat, Polynomial.natDegree_X_sub_C] at hle
            have hpos := natDegree_pos_of_mem_irredFactors f.2
            omega
        · have hle := Polynomial.natDegree_le_of_dvd h3 (Polynomial.X_sub_C_ne_zero 3)
          rw [← Polynomial.C_ofNat, Polynomial.natDegree_X_sub_C] at hle
          have hpos := natDegree_pos_of_mem_irredFactors f.2
          omega
      · have hle := Polynomial.natDegree_le_of_dvd h4 (Polynomial.X_sub_C_ne_zero 4)
        rw [← Polynomial.C_ofNat, Polynomial.natDegree_X_sub_C] at hle
        have hpos := natDegree_pos_of_mem_irredFactors f.2
        omega
    omega

end SourceErrataCounterexamples

section NonVacuityWitnesses

/-- Unconditional non-vacuity witness on genuine carriers: the length-`2` constant repetition
code `{fun _ : Fin 2 ↦ a | a : F4} ≤ (Fin 2 → F4)` is symplectic self-dual
(`IsSymplecticSelfDual 2 F4 omegaF4 2 Q.stabilizer`) and defines an explicit pure `[[2, 0, 2]]_2`
binary quantum stabilizer code (`Q.IsPure`, discharging `QuantumInformation.IsQuantumCodeQary`). -/
theorem selfDual_pure_quantumCode_witness :
    ∃ (Q : QuantumStabilizerCode 2 F4 omegaF4 2 0 2),
      IsSymplecticSelfDual 2 F4 omegaF4 2 Q.stabilizer ∧ Q.IsPure := by
  classical
  let C : Submodule (ZMod 2) (Fin 2 → F4) :=
    { carrier := {x : Fin 2 → F4 | x 0 = x 1}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a 0 + b 0 = a 1 + b 1
        rw [ha, hb]
      smul_mem' := fun c {a} ha ↦ by
        change c • a 0 = c • a 1
        rw [ha] }
  have hequiv : ↥C ≃ₗ[ZMod 2] F4 :=
    { toFun := fun x ↦ x.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun a ↦ ⟨fun _ ↦ a, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i
        · rfl
        · exact hx)
      right_inv := fun _ ↦ rfl }
  have hdim2 : Module.finrank (ZMod 2) C = 2 := by
    rw [hequiv.finrank_eq, QuadraticBasis.finrank_eq_two (p := 2) (F := F4) (ω := omegaF4)]
  have hso : IsSymplecticSelfOrthogonal 2 F4 omegaF4 2 C := by
    intro x hx y hy
    rw [symplecticForm_apply, Fin.sum_univ_two]
    have hx' : x 1 = x 0 := hx.symm
    have hy' : y 1 = y 0 := hy.symm
    rw [hx', hy', ← two_mul]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  have hsd : IsSymplecticSelfDual 2 F4 omegaF4 2 C := by
    have hsum := finrank_add_finrank_symplecticDual 2 F4 omegaF4 2 C
    have hfin_eq : Module.finrank (ZMod 2) C =
        Module.finrank (ZMod 2) ↥(symplecticDual 2 F4 omegaF4 2 C) := by
      omega
    exact Submodule.eq_of_le_of_finrank_eq hso hfin_eq
  have hwt : ∀ x ∈ C, x ≠ 0 → hammingNorm x = 2 := by
    intro x hx hx0
    have hx00 : x 0 ≠ 0 := by
      intro h0
      apply hx0
      ext i
      fin_cases i
      · exact h0
      · exact hx.symm.trans h0
    have hx_ne : ∀ i : Fin 2, x i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact hx00
      · exact hx.symm ▸ hx00
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0) = Finset.univ := by
      ext i; simp [hx_ne i]
    have hcard : hammingNorm x = (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0).card := rfl
    rw [hcard, hfilt, Finset.card_univ, Fintype.card_fin]
  have hmin : (2 : WithTop ℕ) = extendedMinDist (C : Set (Fin 2 → F4)) := by
    apply le_antisymm
    · rw [le_extendedMinDist_iff]
      intro x hx hx0
      rw [hwt x hx hx0]
      exact le_rfl
    · let v₁ : Fin 2 → F4 := fun _ ↦ 1
      have hv₁_mem : v₁ ∈ C := rfl
      have hv₁_ne : v₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
      calc
        extendedMinDist (C : Set (Fin 2 → F4)) ≤ (hammingNorm v₁ : WithTop ℕ) := by
          rw [extendedMinDist_def]
          exact iInf₂_le_of_le v₁ hv₁_mem (iInf_le_of_le hv₁_ne le_rfl)
        _ = (2 : WithTop ℕ) := by rw [hwt v₁ hv₁_mem hv₁_ne]; rfl
  let Q : QuantumStabilizerCode 2 F4 omegaF4 2 0 2 :=
    QuantumStabilizerCode.ofClassical C hso hdim2 (Nat.zero_le 2) (by simpa using hmin)
  refine ⟨Q, ?_, ?_⟩
  · rw [QuantumStabilizerCode.ofClassical_stabilizer]
    exact hsd
  · rw [QuantumStabilizerCode.IsPure_def, QuantumStabilizerCode.ofClassical_stabilizer, ← hsd]
    exact hmin

end NonVacuityWitnesses

end Papers.arxiv_2301_00753
