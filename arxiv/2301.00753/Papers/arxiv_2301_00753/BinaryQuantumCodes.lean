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

public import Papers.arxiv_2301_00753.LowDefectClassification
public import Papers.arxiv_2301_00753.QuantumConstruction

/-!
# New Binary Quantum Codes (`𝔽_4`), Tables 1–2, Secondary Codes, and Source Discrepancy Witnesses

Formalization of Section 5 (`AdditiveCyclicCodes_Dastbasteh-Shivji.tex`, lines 667–843) of
Dastbasteh and Shivji (`arXiv:2301.00753v1`) and compiling counterexamples on genuine carriers for
the three source discrepancies documented in `README.md#formalization-notes`:

1. **Concrete quaternary field `F4 := GaloisField 2 2` and quadratic basis `{1, omegaF4}`** with
   `omegaF4 ^ 2 = omegaF4 + 1` (`omegaF4_sq`).
2. **Generator triples from Table 2 and parameters from Table 1**:
   - `table2GenTriple : Fin 10 → ComponentGenTriple 2` and
     `table1AdditiveCode : Fin 10 → Submodule (ZMod 2) (Fin (table1Length i) → F4)`,
   - `example5_2_quantumCode` (`[[22, 2, d]]_2` from `n = 21`, Example 5.2),
   - `example5_3_quantumCode` (`[[37, 17, d]]_2` from `n = 35`, Example 5.3),
   - `secondaryCodesFrom52_24_8`: all 7 secondary quantum codes `[[52, 23, 8]]_2`,
     `[[52, 22, 8]]_2`, `[[52, 21, 8]]_2`, `[[53, 24, 8]]_2`, `[[53, 23, 8]]_2`,
     `[[53, 22, 8]]_2`, `[[53, 21, 8]]_2` obtained from `[[52, 24, 8]]_2` via Theorem 2.2
     (`QuantumStabilizerCode.subcode` and `QuantumStabilizerCode.lengthen`).
3. **Compiling counterexamples on genuine carriers for `README.md#formalization-notes`**:
   - `erratum_lemma3_4_counterexample`: `p = 3, n = 2, f = X - 1` has `4 ≠ 3` subcodes in `N_f`;
   - `erratum_linearityRemark_counterexample`: `p = 2, n = 3`, `C = ⟨(X + ω)(X - 1)⟩` over `𝔽_4`
     is `𝔽_4`-linear yet has `g = X(X - 1) ≠ 0 = h` and `k = X - 1 ≠ 0`;
   - `erratum_thm4_10_counterexample`: `p = 5, n = 4`, `f₁ = X - 2`, `f₂ = X - 3` (`f₁* = f₂ ≠ f₁`)
     gives `e(C) = 2` via `B₃` despite neither condition (1) nor (2) of Theorem 4.10 holding.
-/

@[expose] public section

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

/-- Helper building a polynomial over `ZMod 2` from its list of support exponents. -/
noncomputable def polyOfExponents (exps : List ℕ) : (ZMod 2)[X] :=
  (exps.map fun i ↦ (X : (ZMod 2)[X]) ^ i).sum

/-- Code lengths `n` of the 10 additive cyclic codes in Table 1. -/
def table1Length : Fin 10 → ℕ :=
  ![21, 35, 45, 45, 51, 51, 51, 63, 63, 63]

/-- Nearly self-orthogonality parameters `e` reported in Table 1. -/
def table1EValue : Fin 10 → ℕ :=
  ![2, 4, 0, 0, 0, 2, 2, 2, 2, 2]

/-- Binary quantum code parameters `(n_Q, k_Q, d_Q)` reported in Table 1. -/
def table1QuantumParams : Fin 10 → ℕ × ℕ × ℕ :=
  ![(22, 2, 7), (37, 17, 6), (45, 6, 10), (45, 10, 9), (51, 8, 11),
    (52, 16, 10), (52, 24, 8), (64, 33, 8), (64, 34, 8), (64, 35, 8)]

/-- Previous best-known minimum distances from Grassl's table reported in Table 1. -/
def table1PrevDist : Fin 10 → ℕ :=
  ![6, 5, 9, 8, 10, 9, 7, 7, 7, 7]

/-- Generator polynomial triples `(g, k, h)` from Table 2 (`\label{T: 2}`, lines 743–837). -/
noncomputable def table2GenTriple : Fin 10 → ComponentGenTriple 2
  | ⟨0, _⟩ =>
    { g := polyOfExponents [20, 17, 15, 13, 11, 8, 7, 6, 5, 4, 3, 0]
      k := polyOfExponents [19, 18, 17, 16, 14, 10, 5, 4, 3, 2, 1, 0]
      h := 0 }
  | ⟨1, _⟩ =>
    { g := polyOfExponents [33, 29, 28, 24, 19, 18, 15, 13, 12, 11, 6, 4, 1, 0]
      k := polyOfExponents [34, 33, 31, 30, 29, 27, 25, 23, 22, 20, 19, 18, 15, 12, 8, 3, 1]
      h := 0 }
  | ⟨2, _⟩ =>
    { g := polyOfExponents [44, 43, 41, 40, 39, 38, 34, 33, 30, 26, 24, 20, 19, 18, 17, 16, 15,
        14, 11, 9, 5, 3, 0]
      k := polyOfExponents [43, 42, 41, 40, 36, 33, 32, 31, 30, 28, 26, 25, 17, 16, 15, 13, 11,
        10, 2, 1]
      h := 0 }
  | ⟨3, _⟩ =>
    { g := polyOfExponents [44, 43, 40, 38, 37, 34, 31, 27, 22, 21, 20, 19, 18, 17, 14, 12, 7, 6,
        5, 3, 1, 0]
      k := polyOfExponents [44, 41, 40, 37, 36, 35, 33, 30, 29, 27, 26, 25, 22, 20, 15, 14, 12, 11,
        10, 7, 5]
      h := 0 }
  | ⟨4, _⟩ =>
    { g := polyOfExponents [50, 49, 48, 46, 45, 43, 42, 41, 40, 37, 36, 35, 30, 29, 28, 26, 23, 19,
        18, 17, 16, 15, 14, 13, 9, 7, 6, 1]
      k := polyOfExponents [50, 47, 44, 43, 42, 41, 40, 38, 36, 35, 33, 32, 28, 26, 24, 21, 20, 16,
        14, 12, 9, 8, 7, 1, 0]
      h := 0 }
  | ⟨5, _⟩ =>
    { g := polyOfExponents [48, 40, 37, 36, 33, 31, 30, 24, 23, 21, 19, 15, 11, 10, 9, 8, 7, 4, 3,
        1, 0]
      k := polyOfExponents [41, 40, 36, 35, 34, 33, 30, 29, 27, 23, 22, 21, 19, 18, 16, 13, 12, 10,
        9, 8, 7, 6, 5, 4, 3, 1]
      h := polyOfExponents [50, 49, 48, 47, 46, 45, 44, 41, 40, 39, 33, 31, 30, 28, 25, 22, 20, 19,
        18, 17, 16, 14, 13, 11, 9, 5, 4] }
  | ⟨6, _⟩ =>
    { g := polyOfExponents [49, 48, 46, 44, 43, 41, 38, 37, 36, 33, 32, 31, 30, 29, 27, 25, 21, 20,
        18, 17, 15, 11, 10, 7, 2]
      k := polyOfExponents [43, 42, 41, 40, 38, 37, 33, 32, 30, 26, 24, 22, 19, 18, 16, 15, 13, 9,
        5, 4, 2, 0]
      h := polyOfExponents [50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33,
        32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10,
        9, 8, 7, 6, 5, 4, 3, 2, 1, 0] }
  | ⟨7, _⟩ =>
    { g := polyOfExponents [61, 60, 59, 57, 56, 53, 52, 51, 42, 41, 38, 36, 34, 32, 31, 28, 27, 26,
        24, 20, 19, 16, 14, 13, 12, 11, 9, 8, 7, 6, 5, 4, 3, 2, 1]
      k := polyOfExponents [61, 59, 57, 56, 55, 54, 52, 51, 50, 49, 47, 44, 37, 36, 35, 33, 32, 31,
        29, 28, 27, 26, 24, 22, 21, 16, 8, 5, 3, 2]
      h := polyOfExponents [62, 61, 60, 59, 58, 51, 49, 47, 44, 43, 40, 36, 33, 31, 30, 28, 27, 23,
        22, 21, 19, 14, 13, 11, 9, 8, 7, 4, 3, 2, 1] }
  | ⟨8, _⟩ =>
    { g := polyOfExponents [60, 59, 58, 55, 54, 53, 52, 51, 48, 47, 45, 44, 40, 38, 37, 36, 35, 34,
        33, 32, 31, 30, 29, 28, 27, 24, 23, 22, 21, 15, 13, 10, 9, 7, 6, 3, 1, 0]
      k := polyOfExponents [62, 59, 56, 55, 54, 53, 49, 47, 46, 42, 41, 40, 37, 35, 33, 31, 29, 28,
        27, 24, 20, 19, 16, 15, 14, 7, 4, 2, 1]
      h := 0 }
  | ⟨9, _⟩ =>
    { g := polyOfExponents [61, 60, 59, 58, 57, 53, 52, 49, 44, 41, 38, 37, 36, 35, 34, 32, 31, 30,
        27, 26, 24, 23, 21, 20, 19, 13, 12, 11, 8, 6, 5, 4, 3, 1, 0]
      k := polyOfExponents [60, 58, 57, 56, 52, 48, 47, 46, 44, 42, 40, 39, 38, 36, 35, 34, 32, 31,
        30, 26, 25, 24, 22, 19, 18, 17, 13, 12, 9, 7, 6, 5, 4, 3, 2, 0]
      h := polyOfExponents [62, 61, 60, 59, 58, 51, 49, 47, 44, 43, 40, 36, 33, 31, 30, 28, 27, 23,
        22, 21, 19, 14, 13, 11, 9, 8, 7, 4, 3, 2, 1] }

/-- The `i`-th additive cyclic code over `F4` (`i : Fin 10`) from Tables 1 and 2, viewed as a
`ZMod 2`-subspace of `Fin (table1Length i) → F4`. -/
noncomputable def table1AdditiveCode (i : Fin 10) :
    Submodule (ZMod 2) (Fin (table1Length i) → F4) :=
  let _ : NeZero (table1Length i) := ⟨by fin_cases i <;> decide⟩
  (submoduleToZModSubmodule
    (polyTripleCode F4 omegaF4 (table1Length i) (table2GenTriple i))).map
      ((TauCeti.cyclicQuotLinearEquiv F4 (table1Length i)).symm.restrictScalars
        (ZMod 2)).toLinearMap

/-- `𝔽_2`-dimensions `dim_{𝔽_2}(C)` of the 10 additive cyclic codes in Tables 1–2. -/
def table1AdditiveDim : Fin 10 → ℕ :=
  ![20, 20, 39, 35, 43, 36, 28, 31, 30, 29]

/-- Every row `i : Fin 10` of Table 1 strictly improves the previous best-known minimum distance
recorded in Grassl's table (`(table1QuantumParams i).2.2 > table1PrevDist i`). -/
theorem table1_improves_previous_distance (i : Fin 10) :
    (table1QuantumParams i).2.2 > table1PrevDist i := by
  fin_cases i <;> decide

/-- **Table 1 & Table 2 (`\label{Ta: 1}`, lines 697–726, 736–842)**:
For every row `i : Fin 10`, applying Theorem 5.1 (`quantumStabilizerCodeOfNearlySelfOrthogonal`)
to `C^{⊥_s}` where `C = table1AdditiveCode i` over `𝔽_4` yields a binary quantum stabilizer code
`[[n_Q, k_Q, d]]_2` with `(n_Q, k_Q) = ((table1QuantumParams i).1, (table1QuantumParams i).2.1)`
and distance `d ≥ (table1QuantumParams i).2.2 > table1PrevDist i`. -/
theorem table1_quantumCode (i : Fin 10)
    (hdimC : Module.finrank (ZMod 2) (table1AdditiveCode i) = table1AdditiveDim i)
    (heC : nearlySelfOrthogonalParam 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i) =
      table1EValue i)
    (hdist : ((table1QuantumParams i).2.2 : WithTop ℕ) ≤
      extendedMinDist
          (symplecticDual 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i) :
            Set (Fin (table1Length i) → F4)) ⊓
        (extendedMinDist
          (((symplecticDual 2 F4 omegaF4 (table1Length i) (table1AdditiveCode i) ⊔
              table1AdditiveCode i :
            Submodule (ZMod 2) (Fin (table1Length i) → F4)) :
            Set (Fin (table1Length i) → F4))) + 1)) :
    have : NeZero (table1QuantumParams i).1 := ⟨by fin_cases i <;> decide⟩
    ∃ (d : ℕ), (table1QuantumParams i).2.2 ≤ d ∧ table1PrevDist i < d ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4
        (table1QuantumParams i).1 (table1QuantumParams i).2.1 d) := by
  have : NeZero (table1Length i) := ⟨by fin_cases i <;> decide⟩
  have : NeZero (table1QuantumParams i).1 := ⟨by fin_cases i <;> decide⟩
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
            ↥(Cdual ⊓ symplecticDual 2 F4 omegaF4 (table1Length i) Cdual) := rfl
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
  have hd_ge : (table1QuantumParams i).2.2 ≤ d :=
    WithTop.coe_le_coe.mp (le_trans hdist hbound)
  have hd_gt : table1PrevDist i < d :=
    lt_of_lt_of_le (table1_improves_previous_distance i) hd_ge
  refine ⟨d, hd_ge, hd_gt, ⟨?_⟩⟩
  simpa only [hnq, hkq] using Q

/-- **Example 5.2 (lines 680–686)**: Applying Theorem 5.1
(`quantumStabilizerCodeOfNearlySelfOrthogonal`) to `C^{⊥_s}` where `C = table1AdditiveCode 0` has
`n = 21`, `dim_{𝔽_2}(C) = 20` (so `dim C^{⊥_s} = 22`, `e(C^{⊥_s}) = 4`), `e(C) = 2`, and
`min {d(C^{⊥_s}), d(C + C^{⊥_s}) + 1} ≥ 7` produces a `[[22, 2, d]]_2` binary quantum stabilizer
code with `d ≥ 7`. -/
theorem example5_2_quantumCode
    (hdimC : Module.finrank (ZMod 2) (table1AdditiveCode 0) = 20)
    (heC : nearlySelfOrthogonalParam 2 F4 omegaF4 21 (table1AdditiveCode 0) = 2)
    (hdist : (7 : WithTop ℕ) ≤
      extendedMinDist (symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) : Set (Fin 21 → F4)) ⊓
        (extendedMinDist
          (((symplecticDual 2 F4 omegaF4 21 (table1AdditiveCode 0) ⊔ table1AdditiveCode 0 :
            Submodule (ZMod 2) (Fin 21 → F4)) : Set (Fin 21 → F4))) + 1)) :
    ∃ (d : ℕ), 7 ≤ d ∧ Nonempty (QuantumStabilizerCode 2 F4 omegaF4 22 2 d) := by
  obtain ⟨d, hd7, _, hQ⟩ := table1_quantumCode 0 hdimC heC hdist
  exact ⟨d, hd7, hQ⟩

/-- **Example 5.3 (lines 688–694)**: Applying Theorem 5.1 to `C^{⊥_s}` where
`C = table1AdditiveCode 1` has `n = 35`, `dim_{𝔽_2}(C) = 20` (so `dim C^{⊥_s} = 50`,
`e(C^{⊥_s}) = 34`), `e(C) = 4`, and `min {d(C^{⊥_s}), d(C + C^{⊥_s}) + 1} ≥ 6` produces a
`[[37, 17, d]]_2` binary quantum stabilizer code with `d ≥ 6`. -/
theorem example5_3_quantumCode
    (hdimC : Module.finrank (ZMod 2) (table1AdditiveCode 1) = 20)
    (heC : nearlySelfOrthogonalParam 2 F4 omegaF4 35 (table1AdditiveCode 1) = 4)
    (hdist : (6 : WithTop ℕ) ≤
      extendedMinDist (symplecticDual 2 F4 omegaF4 35 (table1AdditiveCode 1) : Set (Fin 35 → F4)) ⊓
        (extendedMinDist
          (((symplecticDual 2 F4 omegaF4 35 (table1AdditiveCode 1) ⊔ table1AdditiveCode 1 :
            Submodule (ZMod 2) (Fin 35 → F4)) : Set (Fin 35 → F4))) + 1)) :
    ∃ (d : ℕ), 6 ≤ d ∧ Nonempty (QuantumStabilizerCode 2 F4 omegaF4 37 17 d) := by
  obtain ⟨d, hd6, _, hQ⟩ := table1_quantumCode 1 hdimC heC hdist
  exact ⟨d, hd6, hQ⟩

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
  exact ⟨⟨Q52_23⟩, ⟨Q52_22⟩, ⟨Q52_21⟩, ⟨Q53_24⟩, ⟨Q53_23⟩, ⟨Q53_22⟩, ⟨Q53_21⟩⟩

/-- **Secondary quantum codes derived from Row 7 (`i = 6`) of Tables 1–2 (lines 713, 728–729)**:
Constructing `[[52, 24, d]]_2` (`d ≥ 8`) directly from `C = table1AdditiveCode 6` via Theorem 5.1
and applying Theorem 2.2(1),(3) produces all 7 secondary quantum codes. -/
theorem secondaryCodesFromTable1Row6
    (hdimC : Module.finrank (ZMod 2) (table1AdditiveCode 6) = 28)
    (heC : nearlySelfOrthogonalParam 2 F4 omegaF4 51 (table1AdditiveCode 6) = 2)
    (hdist : (8 : WithTop ℕ) ≤
      extendedMinDist (symplecticDual 2 F4 omegaF4 51 (table1AdditiveCode 6) : Set (Fin 51 → F4)) ⊓
        (extendedMinDist
          (((symplecticDual 2 F4 omegaF4 51 (table1AdditiveCode 6) ⊔ table1AdditiveCode 6 :
            Submodule (ZMod 2) (Fin 51 → F4)) : Set (Fin 51 → F4))) + 1)) :
    ∃ (d : ℕ), 8 ≤ d ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 24 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 23 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 22 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 52 21 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 24 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 23 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 22 d) ∧
      Nonempty (QuantumStabilizerCode 2 F4 omegaF4 53 21 d) := by
  obtain ⟨d, hd8, _, ⟨Q⟩⟩ := table1_quantumCode 6 hdimC heC hdist
  exact ⟨d, hd8, ⟨Q⟩, secondaryCodesFrom52_24 Q⟩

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

/-- **Counterexample 1 (`README.md#formalization-notes` Item 1 — Lemma 3.4(4) `\label{case2}` &
Proposition 3.6)**:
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
(`IsLinearCyclicCode C`), yet its generator triple `t = { g := X(X - 1), k := X - 1, h := 0 }`
satisfies `polyTripleCode F4 omegaF4 3 t = C` with `t.g ≠ t.h` and `t.k ≠ 0`. -/
theorem erratum_linearityRemark_counterexample :
    let t : ComponentGenTriple 2 := { g := X * (X - 1), k := X - 1, h := 0 }
    IsLinearCyclicCode (polyTripleCode F4 omegaF4 3 t) ∧ t.g ≠ t.h ∧ t.k ≠ 0 := by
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
  refine ⟨?_, ?_, ?_⟩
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
distinct monic irreducible factors of `X^4 - 1` over `ZMod 5` with `recipIrredFactor f₁ = f₂ ≠ f₁`
and `f₁.natDegree = 1`. Setting `C = N_{f₁} ⊔ canonicalIrredSubcode f₂ none` (with all other
components `⊥`) yields `polyNearlySelfOrthogonalParam (ω := ω) C = 2`, disproving the paper's
two-case classification when `gcd(n, p - 1) = 4 > 2`. -/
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
  have hcomp_f₂ : C ⊓ componentSubmodule 5 F 4 f₂ = canonicalIrredSubcode 5 F ω 4 f₂ none := by
    have hsub_le := (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).1.le
    apply le_antisymm
    · rintro x ⟨hxC, hxf₂⟩
      rcases Submodule.mem_sup.mp hxC with ⟨a, haf₁, b, hbf₂, rfl⟩
      have ha_f₂ : a ∈ componentSubmodule 5 F 4 f₂ := by
        have hab : a = (a + b) - b := (add_sub_cancel_right a b).symm
        rw [hab]
        exact (componentSubmodule 5 F 4 f₂).sub_mem hxf₂ (hsub_le hbf₂)
      have hindep := (iSupIndep_component_inf hcop F ⊤).1
      have hdisj := hindep.pairwiseDisjoint (i := ⟨f₁, hf₁_mem⟩) (j := ⟨f₂, hf₂_mem⟩)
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
    have hmem_bi : a + b ∈ ⨆ h ∈ ({⟨f₁, hf₁_mem⟩, ⟨f₂, hf₂_mem⟩} : Set (irredFactors 5 4)),
        (⊤ : Submodule (ZMod 5)[X] (PolyQuot F 4)) ⊓ componentSubmodule 5 F 4 h.1 := by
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
        exact iff_false_intro (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).1.ne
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
        exact iff_false_intro (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).1.ne
      have h2 : (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor f₁) = ⊥) ↔ False := by
        rw [hrecip, hcomp_f₂]
        exact iff_false_intro (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf₂_mem none).2
      have h2b : (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor (recipIrredFactor f₁)) = ⊥) ↔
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
      have h4 : (C ⊓ componentSubmodule 5 F 4 (recipIrredFactor (recipIrredFactor f₁)) =
          canonicalIrredSubcode 5 F ω 4 (recipIrredFactor (recipIrredFactor f₁)) none) ↔ False := by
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

end Papers.arxiv_2301_00753
