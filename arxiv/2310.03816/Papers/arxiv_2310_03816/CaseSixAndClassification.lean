module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarmo Hietarinta, Paul Martin, Eric C.
   Rowell, "Solutions to the constant Yang-Baxter equation: additive charge conservation in
   three dimensions", arXiv:2310.03816, https://arxiv.org/abs/2310.03816, DOI:
   https://doi.org/10.1098/rspa.2023.0810. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03816.Basic
public import Papers.arxiv_2310_03816.Equations
public import Papers.arxiv_2310_03816.CasesOneTwoThreeFour
public import Papers.arxiv_2310_03816.CaseFive
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case 6 Classification (`§3.6`), Table 1, and Main Classification Theorem (`th:YB-ACC`)

Complete formalization of Section 3.6 (`maincleanYB3.tex`, lines 1352–1419), Table 1 (lines
1447–1483), and Theorem `th:YB-ACC` (lines 1496–1505) of Hietarinta–Martin–Rowell (*Solutions to
the constant Yang-Baxter equation: additive charge conservation in three dimensions*,
`arXiv:2310.03816`):

1. **Support Case 6 (`§3.6`, `x₁ = x₂ = x₃ = 0`, `x₄ ≠ 0`)**:
   - Subcase 6.1 (`b₁₂ = 0`): nonexistence of invertible ACC Yang–Baxter solutions
     (`no_sol_case61`, `no_sol_case61_matrix`).
   - Subcase 6.2.1a (`case621aParams` / `case621aMatrix`, `eq:VI.2.1a`), Subcase 6.2.1b
     (`case621bParams` / `case621bMatrix`, `eq:VI.2.1`), and Subcase 6.2.2
     (`case622Params` / `case622Matrix`, `sol:case14`): YBE soundness, determinants,
     invertibility, characteristic polynomials, and full completeness
     (`case6_complete_normalized`, `case6_complete`) over an arbitrary field `K`.
2. **Table 1 & Full Classification (`th:YB-ACC`)**:
   - Disjunction `InTable1Families` of all 13 non-redundant invertible non-SCC solution families,
     with full soundness (`inTable1Families_sound`) and arbitrary-field classification
     biconditionals in braid form (`classification_acc_braid`) and standard R-matrix YBE form
     (`classification_acc_ybe`).
3. **Complex Specialization & Intended-Domain Non-Vacuity**:
   - Specialization `classification_acc_braid_complex` and `classification_acc_ybe_complex` over
     `ℂ` (using primitive 3rd roots of unity `ω^3 = 1 ∧ ω ≠ 1`, `ς = ±Complex.I`, `ε = ±1`, and
     quadratic solvability `case1Poly_complex_exists_sol` of `eq:boxx`), together with explicit
     `ℂ`-matrix witnesses inhabiting all 13 Table 1 branches
     (`exists_complex_witness_all_13_families`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_03816

open Polynomial

section Case6Preliminaries
variable {K : Type*}

private lemma det_block13_of_x1_x2_x3_zero [CommRing K] {p : AccParams K}
    (hx1 : p.x1 = 0) (hx2 : p.x2 = 0) (hx3 : p.x3 = 0) :
    (block13 p).det = p.a2 * (p.a13 * p.d13 - p.b13 * p.c13) := by
  rw [block13_def, hx1, hx2, hx3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma charpoly_block13_of_x1_x2_x3_zero [CommRing K] {p : AccParams K}
    (hx1 : p.x1 = 0) (hx2 : p.x2 = 0) (hx3 : p.x3 = 0) :
    (block13 p).charpoly =
      (X - C p.a2) * ((X - C p.a13) * (X - C p.d13) - C (p.b13 * p.c13)) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply, block13_def, hx1, hx2, hx3,
    Matrix.det_fin_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [Matrix.diagonal, h01, h02, h10, h12, h20, h21]; ring

private lemma eqs109_of_case6_shape [CommRing K] {p : AccParams K}
    (ha1 : p.a1 = 1) (ha12 : p.a12 = 0) (ha13 : p.a13 = 0)
    (hx1 : p.x1 = 0) (hx2 : p.x2 = 0) (hx3 : p.x3 = 0) (hd13 : p.d13 = 0) (ha23 : p.a23 = 0)
    (e31 : p.d12 * (1 - p.d12 - p.c12 * p.b12) = 0)
    (e32 : p.d23 * (p.c23 * p.b23 - p.a3 ^ 2 + p.a3 * p.d23) = 0)
    (e45 : p.x4 * (p.c12 - p.c12 * p.d12 - p.c13 * p.b12) = 0)
    (e46 : p.x4 * (p.c13 - p.c12 ^ 2) = 0)
    (e47 : p.x4 * (p.c13 * p.a3 - p.c23 ^ 2) = 0)
    (e48 : p.x4 * (p.c13 * p.b23 - p.c23 * p.a3 + p.c23 * p.d23) = 0)
    (e62 : p.b23 * (-p.d12 * p.d23) = 0)
    (e63 : p.b12 * (-p.d12 * p.d23) = 0)
    (e64 : p.c23 * (-p.d12 * p.d23) = 0)
    (e65 : p.c12 * (-p.d12 * p.d23) = 0)
    (e68 : p.x4 * (p.d12 - p.a2 * p.d12) = 0)
    (e69 : p.x4 * (p.a2 * p.d23 - p.a3 * p.d23) = 0)
    (e83 : p.x4 * (p.c12 * p.a2 - p.c12 * p.d23 - p.a2 * p.c23 + p.c23 * p.d12) = 0)
    (e84 : p.d12 ^ 2 * p.d23 - p.d12 * p.d23 ^ 2 = 0)
    (e88 : p.d23 * (-p.b23 * p.c23 + p.a2 ^ 2 - p.a2 * p.d23) = 0)
    (e89 : p.d12 * (-p.b12 * p.c12 + p.a2 ^ 2 - p.a2 * p.d12) = 0)
    (e92 : -p.c12 * p.d23 * p.b12 + p.c13 * p.d23 * p.b13 = 0)
    (e93 : p.c13 * p.d12 * p.b13 - p.c23 * p.d12 * p.b23 = 0)
    (e94 : p.x4 * (-p.b12 ^ 2 + p.b13) = 0)
    (e95 : p.x4 * (p.b13 * p.a3 - p.b23 ^ 2) = 0)
    (e100 : p.x4 * (-p.b23 * p.c12 + p.a2 ^ 2) = 0)
    (e101 : p.x4 * (-p.b12 * p.c23 + p.a2 ^ 2) = 0) :
    Eqs109 p := by
  rw [eqs109_iff, eqsOneTerm_iff, eqsTwoTerm_iff, eqsThreeTerm_iff, eqsFourTerm_iff,
    eqsFiveTerm_iff]
  simp only [ha1, ha12, ha13, hx1, hx2, hx3, hd13, ha23]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · (repeat' apply And.intro) <;> ring
  · (repeat' apply And.intro) <;> ring
  · refine ⟨by ring, by ring, by linear_combination e31, by linear_combination e32,
      by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring,
      by linear_combination e45, by linear_combination e46,
      by linear_combination e47, by linear_combination e48⟩
  · refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring,
      by linear_combination e62, by linear_combination e63,
      by linear_combination e64, by linear_combination e65,
      by ring, by ring, by linear_combination e68, by linear_combination e69,
      by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring,
      by linear_combination e83, by linear_combination e84, by ring⟩
  · refine ⟨by ring, by ring, by linear_combination e88, by linear_combination e89,
      by ring, by ring, by linear_combination e92, by linear_combination e93,
      by linear_combination e94, by linear_combination e95,
      by ring, by ring, by ring, by ring,
      by linear_combination e100, by linear_combination e101,
      by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma eq_of_mul_sub_zero {a x y : K} [Field K] (ha : a ≠ 0) (h : a * (x - y) = 0) :
    x = y :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)

private lemma zero_of_mul_zero {a x : K} [Field K] (ha : a ≠ 0) (h : a * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

end Case6Preliminaries

/-! ### Section 3.6: Support Case 6 Families (`x₁ = x₂ = x₃ = 0`, `x₄ ≠ 0`) -/

section Case6Families
variable {K : Type*}

/-- Subcase 6.2.1a (`eq:VI.2.1a`) parameters with `ε ^ 2 = 1`. -/
def case621aParams [Field K] (ε c x₄ : K) : AccParams K :=
  ⟨1, 0, 1 / c, c, 0, 0, 0, 1 / c ^ 2, 0, ε, 0, c ^ 2, x₄, 0, 0, 1 / c, c, 0, 1⟩

/-- Definitional expansion of `case621aParams`. -/
theorem case621aParams_def [Field K] (ε c x₄ : K) :
    case621aParams ε c x₄ =
      ⟨1, 0, 1 / c, c, 0, 0, 0, 1 / c ^ 2, 0, ε, 0, c ^ 2, x₄, 0, 0, 1 / c, c, 0, 1⟩ := by rfl

/-- `9 × 9` matrix associated to `case621aParams` (`eq:VI.2.1a`). -/
def case621aMatrix [Field K] (ε c x₄ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case621aParams ε c x₄).toMatrix

/-- Definitional expansion of `case621aMatrix`. -/
theorem case621aMatrix_def [Field K] (ε c x₄ : K) :
    case621aMatrix ε c x₄ = (case621aParams ε c x₄).toMatrix := by rfl

/-- `case621aMatrix` satisfies additive charge conservation. -/
theorem isACC_case621aMatrix [Field K] (ε c x₄ : K) : IsACC (case621aMatrix ε c x₄) :=
  isACC_toMatrix _

/-- `case621aParams` belongs to `IsCase6` whenever `x₄ ≠ 0`. -/
theorem isCase6_case621aParams [Field K] (ε c : K) {x₄ : K} (hx₄ : x₄ ≠ 0) :
    IsCase6 (case621aParams ε c x₄) := by
  rw [isCase6_iff]; exact ⟨rfl, rfl, rfl, hx₄⟩

/-- Braid Yang–Baxter soundness of `case621aMatrix` when `ε ^ 2 = 1` and `c ≠ 0`. -/
theorem braidAnomaly_case621aMatrix [Field K] {ε c : K} (hε : ε ^ 2 = 1) (hc : c ≠ 0) (x₄ : K) :
    braidAnomaly (case621aMatrix ε c x₄) = 0 := by
  rw [case621aMatrix_def, braidAnomaly_eq_zero_iff_eqs109]
  refine eqs109_of_case6_shape rfl rfl rfl rfl rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [case621aParams]
  all_goals
    first
    | ring1
    | (field_simp [hc]; first | ring1 | (linear_combination x₄ * c ^ 2 * hε) |
        (linear_combination x₄ * hε))

/-- Exact determinant `-ε` of `case621aMatrix` when `c ≠ 0`. -/
theorem det_case621aMatrix [Field K] (ε : K) {c : K} (hc : c ≠ 0) (x₄ : K) :
    (case621aMatrix ε c x₄).det = -ε := by
  rw [case621aMatrix_def, det_accMatrix, det_block12, det_block13_of_x1_x2_x3_zero rfl rfl rfl,
    det_block23]
  dsimp only [case621aParams]; field_simp [hc]; ring

/-- Invertibility of `case621aMatrix` when `ε ^ 2 = 1` and `c ≠ 0`. -/
theorem isUnit_case621aMatrix [Field K] {ε c : K} (hε : ε ^ 2 = 1) (hc : c ≠ 0) (x₄ : K) :
    IsUnit (case621aMatrix ε c x₄) := by
  have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hε; norm_num at hε
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_case621aMatrix ε hc x₄]
  exact neg_ne_zero.mpr hε0

/-- General characteristic polynomial of `case621aMatrix`: `(X - 1)^5 * (X + 1)^3 * (X - C ε)`. -/
theorem charpoly_case621aMatrix [Field K] (ε : K) {c : K} (hc : c ≠ 0) (x₄ : K) :
    (case621aMatrix ε c x₄).charpoly = (X - 1) ^ 5 * (X + 1) ^ 3 * (X - C ε) := by
  rw [case621aMatrix_def, charpoly_accMatrix, charpoly_block12,
    charpoly_block13_of_x1_x2_x3_zero rfl rfl rfl, charpoly_block23]
  dsimp only [case621aParams]
  have hc1 : 1 / c * c = 1 := by field_simp [hc]
  have hc2 : 1 / c ^ 2 * c ^ 2 = 1 := by field_simp [hc]
  rw [hc1, hc2]; simp only [map_one, map_zero, sub_zero]; ring1

/-- Characteristic polynomial of `case621aMatrix` at `ε = 1`: `(X - 1)^6 * (X + 1)^3`. -/
theorem charpoly_case621aMatrix_one [Field K] {c : K} (hc : c ≠ 0) (x₄ : K) :
    (case621aMatrix 1 c x₄).charpoly = (X - 1) ^ 6 * (X + 1) ^ 3 := by
  rw [charpoly_case621aMatrix 1 hc x₄, map_one]; ring1

/-- Characteristic polynomial of `case621aMatrix` at `ε = -1`: `(X - 1)^5 * (X + 1)^4`. -/
theorem charpoly_case621aMatrix_neg_one [Field K] {c : K} (hc : c ≠ 0) (x₄ : K) :
    (case621aMatrix (-1) c x₄).charpoly = (X - 1) ^ 5 * (X + 1) ^ 4 := by
  rw [charpoly_case621aMatrix (-1) hc x₄, map_neg, map_one]; ring1

/-- Subcase 6.2.1b (`eq:VI.2.1`) parameters with `ω ^ 2 + ω + 1 = 0`. -/
def case621bParams [Field K] (ω c x₄ : K) : AccParams K :=
  ⟨1, 0, 1 / c, c, 0, 0, 0, 1 / c ^ 2, 0, ω, 0, c ^ 2, x₄, 0,
   0, ω ^ 2 / c, ω ^ 2 * c, ω - 1, ω⟩

/-- Definitional expansion of `case621bParams`. -/
theorem case621bParams_def [Field K] (ω c x₄ : K) :
    case621bParams ω c x₄ =
      ⟨1, 0, 1 / c, c, 0, 0, 0, 1 / c ^ 2, 0, ω, 0, c ^ 2, x₄, 0,
       0, ω ^ 2 / c, ω ^ 2 * c, ω - 1, ω⟩ := by rfl

/-- `9 × 9` matrix associated to `case621bParams` (`eq:VI.2.1`). -/
def case621bMatrix [Field K] (ω c x₄ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case621bParams ω c x₄).toMatrix

/-- Definitional expansion of `case621bMatrix`. -/
theorem case621bMatrix_def [Field K] (ω c x₄ : K) :
    case621bMatrix ω c x₄ = (case621bParams ω c x₄).toMatrix := by rfl

/-- `case621bMatrix` satisfies additive charge conservation. -/
theorem isACC_case621bMatrix [Field K] (ω c x₄ : K) : IsACC (case621bMatrix ω c x₄) :=
  isACC_toMatrix _

/-- `case621bParams` belongs to `IsCase6` whenever `x₄ ≠ 0`. -/
theorem isCase6_case621bParams [Field K] (ω c : K) {x₄ : K} (hx₄ : x₄ ≠ 0) :
    IsCase6 (case621bParams ω c x₄) := by
  rw [isCase6_iff]; exact ⟨rfl, rfl, rfl, hx₄⟩

/-- Braid Yang–Baxter soundness of `case621bMatrix` when `ω ^ 2 + ω + 1 = 0` and `c ≠ 0`. -/
theorem braidAnomaly_case621bMatrix [Field K] {ω c : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (x₄ : K) :
    braidAnomaly (case621bMatrix ω c x₄) = 0 := by
  have hω2 : ω ^ 2 = -ω - 1 := by linear_combination hω
  have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one hω
  have hω4 : ω ^ 4 = ω := by linear_combination (ω ^ 2 - ω) * hω
  have hω5 : ω ^ 5 = -ω - 1 := by linear_combination (ω ^ 3 - ω ^ 2 + 1) * hω
  rw [case621bMatrix_def, braidAnomaly_eq_zero_iff_eqs109]
  refine eqs109_of_case6_shape rfl rfl rfl rfl rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [case621bParams]
  all_goals field_simp [hc]
  all_goals
    first
    | ring1
    | (ring_nf; (repeat (first | rw [hω5] | rw [hω4] | rw [hω3] | rw [hω2])); ring1)

/-- Exact determinant `-1` of `case621bMatrix` when `ω ^ 2 + ω + 1 = 0` and `c ≠ 0`. -/
theorem det_case621bMatrix [Field K] {ω c : K} (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (x₄ : K) :
    (case621bMatrix ω c x₄).det = -1 := by
  have hω6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * (ω - 1) * hω
  rw [case621bMatrix_def, det_accMatrix, det_block12, det_block13_of_x1_x2_x3_zero rfl rfl rfl,
    det_block23]
  dsimp only [case621bParams]; field_simp [hc]; linear_combination -hω6

/-- Invertibility of `case621bMatrix` when `ω ^ 2 + ω + 1 = 0` and `c ≠ 0`. -/
theorem isUnit_case621bMatrix [Field K] {ω c : K} (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0)
    (x₄ : K) : IsUnit (case621bMatrix ω c x₄) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_case621bMatrix hω hc x₄]
  exact neg_ne_zero.mpr one_ne_zero

/-- Characteristic polynomial of `case621bMatrix`: `(X - 1)^3 * (X - C ω)^3 * (X + 1)^3`. -/
theorem charpoly_case621bMatrix [Field K] {ω c : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (x₄ : K) :
    (case621bMatrix ω c x₄).charpoly = (X - 1) ^ 3 * (X - C ω) ^ 3 * (X + 1) ^ 3 := by
  have hω4 : ω ^ 4 = ω := by linear_combination (ω ^ 2 - ω) * hω
  rw [case621bMatrix_def, charpoly_accMatrix, charpoly_block12,
    charpoly_block13_of_x1_x2_x3_zero rfl rfl rfl, charpoly_block23]
  dsimp only [case621bParams]
  have hc1 : 1 / c * c = 1 := by field_simp [hc]
  have hc2 : 1 / c ^ 2 * c ^ 2 = 1 := by field_simp [hc]
  have hc23 : ω ^ 2 / c * (ω ^ 2 * c) = ω := by
    field_simp [hc]; exact hω4
  rw [hc1, hc2, hc23]; simp only [map_one, map_zero, map_sub, sub_zero]; ring1

/-- Subcase 6.2.2 (`sol:case14`) parameters with `ω ^ 2 + ω + 1 = 0`. -/
def case622Params [Field K] (ω c x₄ : K) : AccParams K :=
  ⟨1, 0, 1 / (c * ω), c, ω + 2, 0, 0, 1 / (c ^ 2 * ω ^ 2), 0, 1, 0, c ^ 2, x₄, 0,
   0, 1 / c, ω * c, 0, ω ^ 2⟩

/-- Definitional expansion of `case622Params`. -/
theorem case622Params_def [Field K] (ω c x₄ : K) :
    case622Params ω c x₄ =
      ⟨1, 0, 1 / (c * ω), c, ω + 2, 0, 0, 1 / (c ^ 2 * ω ^ 2), 0, 1, 0, c ^ 2, x₄, 0,
       0, 1 / c, ω * c, 0, ω ^ 2⟩ := by rfl

/-- `9 × 9` matrix associated to `case622Params` (`sol:case14`). -/
def case622Matrix [Field K] (ω c x₄ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (case622Params ω c x₄).toMatrix

/-- Definitional expansion of `case622Matrix`. -/
theorem case622Matrix_def [Field K] (ω c x₄ : K) :
    case622Matrix ω c x₄ = (case622Params ω c x₄).toMatrix := by rfl

/-- `case622Matrix` satisfies additive charge conservation. -/
theorem isACC_case622Matrix [Field K] (ω c x₄ : K) : IsACC (case622Matrix ω c x₄) :=
  isACC_toMatrix _

/-- `case622Params` belongs to `IsCase6` whenever `x₄ ≠ 0`. -/
theorem isCase6_case622Params [Field K] (ω c : K) {x₄ : K} (hx₄ : x₄ ≠ 0) :
    IsCase6 (case622Params ω c x₄) := by
  rw [isCase6_iff]; exact ⟨rfl, rfl, rfl, hx₄⟩

/-- Braid Yang–Baxter soundness of `case622Matrix` when `ω ^ 2 + ω + 1 = 0` and `c ≠ 0`. -/
theorem braidAnomaly_case622Matrix [Field K] {ω c : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (x₄ : K) :
    braidAnomaly (case622Matrix ω c x₄) = 0 := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω; norm_num at hω
  have hω2 : ω ^ 2 = -ω - 1 := by linear_combination hω
  have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one hω
  have hω4 : ω ^ 4 = ω := by linear_combination (ω ^ 2 - ω) * hω
  rw [case622Matrix_def, braidAnomaly_eq_zero_iff_eqs109]
  refine eqs109_of_case6_shape rfl rfl rfl rfl rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [case622Params]
  all_goals field_simp [hc, hω0]
  all_goals
    first
    | ring1
    | (ring_nf; (repeat (first | rw [hω4] | rw [hω3] | rw [hω2])); ring1)

/-- Exact determinant `-1` of `case622Matrix` when `ω ≠ 0` and `c ≠ 0`. -/
theorem det_case622Matrix [Field K] {ω c : K} (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (x₄ : K) :
    (case622Matrix ω c x₄).det = -1 := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω; norm_num at hω
  rw [case622Matrix_def, det_accMatrix, det_block12, det_block13_of_x1_x2_x3_zero rfl rfl rfl,
    det_block23]
  dsimp only [case622Params]; field_simp [hc, hω0]; ring

/-- Invertibility of `case622Matrix` when `ω ^ 2 + ω + 1 = 0` and `c ≠ 0`. -/
theorem isUnit_case622Matrix [Field K] {ω c : K} (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0)
    (x₄ : K) : IsUnit (case622Matrix ω c x₄) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_case622Matrix hω hc x₄]
  exact neg_ne_zero.mpr one_ne_zero

/-- Characteristic polynomial of `case622Matrix`:
`(X - 1)^3 * (X - C (ω ^ 2))^3 * (X + C (ω ^ 2))^3`. -/
theorem charpoly_case622Matrix [Field K] {ω c : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hc : c ≠ 0) (x₄ : K) :
    (case622Matrix ω c x₄).charpoly =
      (X - 1) ^ 3 * (X - C (ω ^ 2)) ^ 3 * (X + C (ω ^ 2)) ^ 3 := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω; norm_num at hω
  have hω3 : ω ^ 3 = 1 := omega_cubed_eq_one hω
  have hω4 : ω = (ω ^ 2) ^ 2 := by linear_combination (ω - ω ^ 2) * hω
  have hc12 : 1 / (c * ω) * c = ω ^ 2 := by
    field_simp [hc, hω0]; exact hω3.symm
  have hc13 : 1 / (c ^ 2 * ω ^ 2) * c ^ 2 = (ω ^ 2) ^ 2 := by
    rw [← hω4]; field_simp [hc, hω0]; exact hω3.symm
  have hc23 : 1 / c * (ω * c) = (ω ^ 2) ^ 2 := by rw [← hω4]; field_simp [hc]
  have hd12 : ω + 2 = 1 - ω ^ 2 := by linear_combination hω
  rw [case622Matrix_def, charpoly_accMatrix, charpoly_block12,
    charpoly_block13_of_x1_x2_x3_zero rfl rfl rfl, charpoly_block23]
  dsimp only [case622Params]
  rw [hc12, hc13, hc23, hd12]
  generalize ω ^ 2 = u
  simp only [map_one, map_zero, map_sub, map_pow, sub_zero]; ring1

end Case6Families

section Case6Completeness
variable {K : Type*} [Field K]

/-- Subcase 6.1 (`b₁₂ = 0`): no invertible ACC Yang–Baxter solution exists in `IsCase6`. -/
theorem no_sol_case61 {p : AccParams K} (heq : Eqs109 p) (hu : IsUnit p.toMatrix)
    (hc6 : IsCase6 p) (hb12 : p.b12 = 0) : False := by
  obtain ⟨ha1, hdet12, hdet13, _, _⟩ := (isUnit_accMatrix_iff p).mp hu
  obtain ⟨hx1, hx2, hx3, hx4⟩ := (isCase6_iff p).mp hc6
  rw [det_block12, hb12, zero_mul, sub_zero] at hdet12
  have ha12_ne : p.a12 ≠ 0 := left_ne_zero_of_mul hdet12
  have hd12_ne : p.d12 ≠ 0 := right_ne_zero_of_mul hdet12
  have hc12 : p.c12 = 0 :=
    zero_of_mul_zero ha12_ne (zero_of_mul_zero hd12_ne (by linear_combination heq.a1))
  have ha12 : p.a12 = p.a1 := by
    have h29 := zero_of_mul_zero ha12_ne heq.a29
    rw [hc12, hb12, mul_zero, sub_zero] at h29
    exact (eq_of_mul_sub_zero ha1 (by linear_combination h29)).symm
  have hd12 : p.d12 = p.a1 := by
    have h31 := zero_of_mul_zero hd12_ne heq.a31
    rw [hc12, hb12, mul_zero, sub_zero] at h31
    exact (eq_of_mul_sub_zero ha1 (by linear_combination h31)).symm
  have hb13 : p.b13 = 0 := by
    have h94 := heq.a94; rw [hx1, hb12] at h94
    exact zero_of_mul_zero (mul_ne_zero hx4 ha1) (by linear_combination h94)
  rw [det_block13_of_x1_x2_x3_zero hx1 hx2 hx3, hb13, zero_mul, sub_zero] at hdet13
  have ha2_ne : p.a2 ≠ 0 := left_ne_zero_of_mul hdet13
  have ha13_ne : p.a13 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hdet13)
  have hd13_ne : p.d13 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hdet13)
  have ha13 : p.a13 = p.d12 := by
    have h90 := heq.a90; rw [hx1, hc12, hb13] at h90
    exact eq_of_mul_sub_zero (mul_ne_zero hd12_ne ha13_ne) (by linear_combination h90)
  have ha2 : p.a2 = p.a12 := by
    have h86 := heq.a86; rw [hx1, hx3, hb12] at h86
    exact eq_of_mul_sub_zero (mul_ne_zero ha12_ne ha2_ne) (by linear_combination h86)
  have hd13 : p.d13 = p.a1 := by
    have h66 := heq.a66; rw [hx3, hb13] at h66
    exact eq_of_mul_sub_zero (mul_ne_zero hd13_ne ha1) (by linear_combination h66)
  have h68 := heq.a68; rw [hx1, hd12, hd13, ha2, ha12] at h68
  exact mul_ne_zero hx4 (mul_ne_zero ha1 ha1) (by linear_combination -h68)

/-- Matrix form of Subcase 6.1: no invertible ACC matrix with `IsCase6` and `b₁₂ = 0` solves the
braid Yang–Baxter equation. -/
theorem no_sol_case61_matrix {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hc6 : IsCase6 (AccParams.ofMatrix M))
    (hb12 : (AccParams.ofMatrix M).b12 = 0) : braidAnomaly M ≠ 0 := by
  intro hYB
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  exact no_sol_case61 ((braidAnomaly_eq_zero_iff_eqs109 p).mp (by rwa [hpM]))
    (by rwa [hpM]) hc6 hb12

private lemma case6_params_classification {p : AccParams K}
    (heq : Eqs109 p) (hu : IsUnit p.toMatrix) (hc6 : IsCase6 p) (ha1 : p.a1 = 1) :
    (∃ ε c x₄ : K, ε ^ 2 = 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ p = case621aParams ε c x₄) ∨
      (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        p = case621bParams ω c x₄) ∨
      (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        p = case622Params ω c x₄) := by
  by_cases hb12_zero : p.b12 = 0
  · exact (no_sol_case61 heq hu hc6 hb12_zero).elim
  obtain ⟨_, hdet12, hdet13, hdet23, _⟩ := (isUnit_accMatrix_iff p).mp hu
  obtain ⟨hx1, hx2, hx3, hx4⟩ := (isCase6_iff p).mp hc6
  have hb13 : p.b13 = p.b12 ^ 2 := by
    have h94 := heq.a94; rw [hx1, ha1] at h94
    exact eq_of_mul_sub_zero hx4 (by linear_combination h94)
  have hb13_ne : p.b13 ≠ 0 := by rw [hb13]; exact pow_ne_zero 2 hb12_zero
  have ha23 : p.a23 = 0 := by
    have h98 := heq.a98; rw [hx1] at h98
    exact zero_of_mul_zero (mul_ne_zero hx4 hb13_ne) (by linear_combination h98)
  have ha12 : p.a12 = 0 := by
    have h99 := heq.a99; rw [hx1] at h99
    exact zero_of_mul_zero (mul_ne_zero hx4 hb13_ne) (by linear_combination h99)
  have ha13 : p.a13 = 0 := by
    have h72 := heq.a72; rw [hx1, ha12] at h72
    exact (zero_of_mul_zero (mul_ne_zero hx4 hb12_zero) (by linear_combination -h72))
  rw [det_block12, ha12, zero_mul, zero_sub, neg_ne_zero] at hdet12
  have hc12_ne : p.c12 ≠ 0 := right_ne_zero_of_mul hdet12
  rw [det_block23, ha23, zero_mul, zero_sub, neg_ne_zero] at hdet23
  have hc23_ne : p.c23 ≠ 0 := right_ne_zero_of_mul hdet23
  rw [det_block13_of_x1_x2_x3_zero hx1 hx2 hx3, ha13, zero_mul, zero_sub] at hdet13
  have ha2_ne : p.a2 ≠ 0 := left_ne_zero_of_mul hdet13
  have hc13 : p.c13 = p.c12 ^ 2 := by
    have h46 := heq.a46; rw [ha1, ha12] at h46
    exact eq_of_mul_sub_zero hx4 (by linear_combination h46)
  have hb23_c12 : p.b23 * p.c12 = p.a2 ^ 2 := by
    have h100 := heq.a100; rw [hx1, ha23] at h100
    exact eq_of_mul_sub_zero hx4 (by linear_combination -h100)
  have hb12_c23 : p.b12 * p.c23 = p.a2 ^ 2 := by
    have h101 := heq.a101; rw [hx1, ha12] at h101
    exact eq_of_mul_sub_zero hx4 (by linear_combination -h101)
  have ha3_rel : p.a3 * p.c12 ^ 2 = p.c23 ^ 2 := by
    have h95 := heq.a95; rw [hx1, hb13, zero_mul, zero_add] at h95
    have h95' := zero_of_mul_zero hx4 h95
    have hcomb : p.a2 ^ 4 * (p.a3 * p.c12 ^ 2 - p.c23 ^ 2) = 0 := by
      linear_combination p.c12 ^ 2 * p.c23 ^ 2 * h95' +
        (p.b23 * p.c12 + p.a2 ^ 2) * p.c23 ^ 2 * hb23_c12 -
        (p.b12 * p.c23 + p.a2 ^ 2) * p.a3 * p.c12 ^ 2 * hb12_c23
    exact eq_of_mul_sub_zero (pow_ne_zero 4 ha2_ne) hcomb
  have hd13_rel : p.d13 = p.d12 * (1 - p.a2) := by
    have h68 := heq.a68; rw [hx1, ha1] at h68
    exact eq_of_mul_sub_zero hx4 (by linear_combination -h68)
  by_cases hd12 : p.d12 = 0
  · have hd13 : p.d13 = 0 := by rw [hd13_rel, hd12, zero_mul]
    have hbc12 : p.b12 * p.c12 = 1 := by
      have h45 := heq.a45; rw [ha1, hd12, hc13] at h45
      exact eq_of_mul_sub_zero (mul_ne_zero hx4 hc12_ne) (by linear_combination -h45)
    have hb12 : p.b12 = 1 / p.c12 := by field_simp [hc12_ne]; linear_combination hbc12
    have hb13' : p.b13 = 1 / p.c12 ^ 2 := by rw [hb13, hb12]; ring
    have hc23 : p.c23 = p.a2 ^ 2 * p.c12 := by
      apply mul_left_cancel₀ hb12_zero
      linear_combination hb12_c23 - p.a2 ^ 2 * hbc12
    have hb23 : p.b23 = p.a2 ^ 2 / p.c12 := by field_simp [hc12_ne]; exact hb23_c12
    have ha3 : p.a3 = p.a2 ^ 4 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hc12_ne)
      rw [ha3_rel, hc23]; ring
    have hd23 : p.d23 = p.a2 * (1 - p.a2 ^ 2) := by
      have h83 := heq.a83; rw [hd12, hc23] at h83
      exact eq_of_mul_sub_zero (mul_ne_zero hx4 hc12_ne) (by linear_combination -h83)
    have ha2_fac : (1 + p.a2) * (1 - p.a2) * (p.a2 ^ 2 + p.a2 + 1) = 0 := by
      have h48 := heq.a48; rw [hc13, hb23, hc23, ha3, hd23] at h48
      have h48' : p.x4 * p.c12 * p.a2 ^ 2 * ((1 + p.a2) * (1 - p.a2) * (p.a2 ^ 2 + p.a2 + 1)) =
          0 := by
        field_simp [hc12_ne] at h48 ⊢; linear_combination h48
      exact zero_of_mul_zero (mul_ne_zero (mul_ne_zero hx4 hc12_ne) (pow_ne_zero 2 ha2_ne)) h48'
    rcases mul_eq_zero.mp ha2_fac with h12 | hquad
    · rcases mul_eq_zero.mp h12 with hp1 | hm1
      · left
        have ha2_eq : p.a2 = -1 := eq_neg_of_add_eq_zero_left (by linear_combination hp1)
        have hsq : p.a2 ^ 2 = 1 := by rw [ha2_eq]; ring
        rw [hsq, one_mul] at hc23; rw [hsq] at hb23; rw [hsq] at hd23; rw [ha2_eq] at ha3
        have ha3_1 : p.a3 = 1 := by rw [ha3]; ring
        have hd23_0 : p.d23 = 0 := by linear_combination hd23
        refine ⟨p.a2, p.c12, p.x4, hsq, hc12_ne, hx4, ?_⟩
        rw [case621aParams_def]
        ext <;> simp [ha1, ha12, hb12, hd12, ha13, hx1, hb13', hx2, hx3, hc13,
          hd13, ha23, hb23, hc23, hd23_0, ha3_1]
      · left
        have ha2_eq : p.a2 = 1 := (sub_eq_zero.mp hm1).symm
        have hsq : p.a2 ^ 2 = 1 := by rw [ha2_eq]; ring
        rw [hsq, one_mul] at hc23; rw [hsq] at hb23; rw [hsq] at hd23
        have ha3_1 : p.a3 = 1 := by rw [ha3, ha2_eq]; ring
        have hd23_0 : p.d23 = 0 := by linear_combination hd23
        refine ⟨p.a2, p.c12, p.x4, hsq, hc12_ne, hx4, ?_⟩
        rw [case621aParams_def]
        ext <;> simp [ha1, ha12, hb12, hd12, ha13, hx1, hb13', hx2, hx3, hc13,
          hd13, ha23, hb23, hc23, hd23_0, ha3_1]
    · by_cases ha2_1 : p.a2 = 1
      · left
        have hsq : p.a2 ^ 2 = 1 := by rw [ha2_1]; ring
        rw [hsq, one_mul] at hc23; rw [hsq] at hb23; rw [hsq] at hd23
        have ha3_1 : p.a3 = 1 := by rw [ha3, ha2_1]; ring
        have hd23_0 : p.d23 = 0 := by linear_combination hd23
        refine ⟨p.a2, p.c12, p.x4, hsq, hc12_ne, hx4, ?_⟩
        rw [case621aParams_def]
        ext <;> simp [ha1, ha12, hb12, hd12, ha13, hx1, hb13', hx2, hx3, hc13,
          hd13, ha23, hb23, hc23, hd23_0, ha3_1]
      · right; left
        have ha2_3 : p.a2 ^ 3 = 1 := omega_cubed_eq_one hquad
        have ha3_eq : p.a3 = p.a2 := by rw [ha3]; linear_combination p.a2 * ha2_3
        have hd23_eq : p.d23 = p.a2 - 1 := by rw [hd23]; linear_combination -ha2_3
        refine ⟨p.a2, p.c12, p.x4, hquad, ha2_1, hc12_ne, hx4, ?_⟩
        rw [case621bParams_def]
        ext <;> simp [ha1, ha12, hb12, hd12, ha13, hx1, hb13', hx2, hx3, hc13,
          hd13, ha23, hb23, hc23, hd23_eq, ha3_eq]
  · have hd23 : p.d23 = 0 := by
      have h63 := heq.a63; rw [hx3, ha12, hd13_rel] at h63
      have hne : -p.b12 * p.a2 * p.d12 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb12_zero) ha2_ne) hd12
      exact zero_of_mul_zero hne (by linear_combination h63)
    have hd13 : p.d13 = 0 := by
      have h64 := heq.a64; rw [hx3, ha23, hd23] at h64
      exact zero_of_mul_zero (mul_ne_zero hc23_ne hd12) (by linear_combination h64)
    have ha2 : p.a2 = 1 := by
      rw [hd13] at hd13_rel
      exact (sub_eq_zero.mp (zero_of_mul_zero hd12 hd13_rel.symm)).symm
    rw [ha2, one_pow] at hb23_c12 hb12_c23
    set ω := p.c23 / p.c12
    have hω_mul : p.c23 = ω * p.c12 := (div_mul_cancel₀ p.c23 hc12_ne).symm
    have hω0 : ω ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hω_mul; exact hc23_ne hω_mul
    have hω3 : ω ^ 3 = 1 := by
      have h48 := heq.a48; rw [hc13, hd23] at h48
      have hb23' : p.b23 = 1 / p.c12 := by field_simp [hc12_ne]; exact hb23_c12
      have ha3' : p.a3 = ω ^ 2 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hc12_ne)
        rw [ha3_rel, hω_mul]; ring
      rw [hb23', ha3', hω_mul] at h48
      have h48' : p.x4 * p.c12 * (1 - ω ^ 3) = 0 := by
        field_simp [hc12_ne] at h48 ⊢; linear_combination h48
      exact (sub_eq_zero.mp (zero_of_mul_zero (mul_ne_zero hx4 hc12_ne) h48')).symm
    have hd12_rel : p.c23 * p.d12 = p.c23 - p.c12 := by
      have h83 := heq.a83; rw [ha2, hd23] at h83
      exact eq_of_mul_sub_zero hx4 (by linear_combination h83)
    have hω1 : ω ≠ 1 := by
      intro h1; rw [h1, one_mul] at hω_mul
      rw [hω_mul, sub_self] at hd12_rel
      exact mul_ne_zero hc12_ne hd12 hd12_rel
    have hω : ω ^ 2 + ω + 1 = 0 := by
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
      exact zero_of_mul_zero (sub_ne_zero.mpr hω1) hfac
    have hd12_eq : p.d12 = ω + 2 := by
      rw [hω_mul] at hd12_rel
      have hcomb : p.c12 * ω * (p.d12 - (ω + 2)) = 0 := by
        linear_combination hd12_rel - p.c12 * hω
      exact eq_of_mul_sub_zero (mul_ne_zero hc12_ne hω0) hcomb
    have hb12_eq : p.b12 = 1 / (p.c12 * ω) := by
      field_simp [hc12_ne, hω0]
      linear_combination hb12_c23 - p.b12 * hω_mul
    have hb13_eq : p.b13 = 1 / (p.c12 ^ 2 * ω ^ 2) := by rw [hb13, hb12_eq]; ring
    have hb23_eq : p.b23 = 1 / p.c12 := by field_simp [hc12_ne]; exact hb23_c12
    have ha3_eq : p.a3 = ω ^ 2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hc12_ne)
      rw [ha3_rel, hω_mul]; ring
    right; right
    refine ⟨ω, p.c12, p.x4, hω, hω1, hc12_ne, hx4, ?_⟩
    rw [case622Params_def]
    ext <;> simp [ha1, ha12, hb12_eq, hd12_eq, ha13, hx1, hb13_eq, hx2, ha2,
      hx3, hc13, hd13, ha23, hb23_eq, hω_mul, hd23, ha3_eq]

/-- Normalized Case 6 classification (`a₁ = 1`): every invertible ACC braid solution in `IsCase6`
with `(AccParams.ofMatrix M).a1 = 1` equals `case621aMatrix`, `case621bMatrix`, or
`case622Matrix`. -/
theorem case6_complete_normalized {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hYB : braidAnomaly M = 0)
    (hc6 : IsCase6 (AccParams.ofMatrix M)) (ha1 : (AccParams.ofMatrix M).a1 = 1) :
    (∃ ε c x₄ : K, ε ^ 2 = 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case621aMatrix ε c x₄) ∨
      (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case621bMatrix ω c x₄) ∨
      (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case622Matrix ω c x₄) := by
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  rw [← hpM] at hU hYB
  have heq : Eqs109 p := (braidAnomaly_eq_zero_iff_eqs109 p).mp hYB
  rcases case6_params_classification heq hU hc6 ha1 with
    ⟨ε, c, x₄, hε, hc, hx4, hp_eq⟩ |
    ⟨ω, c, x₄, hω, hω1, hc, hx4, hp_eq⟩ |
    ⟨ω, c, x₄, hω, hω1, hc, hx4, hp_eq⟩
  · left
    exact ⟨ε, c, x₄, hε, hc, hx4, by rw [← hpM, hp_eq, ← case621aMatrix_def]⟩
  · right; left
    exact ⟨ω, c, x₄, hω, hω1, hc, hx4, by rw [← hpM, hp_eq, ← case621bMatrix_def]⟩
  · right; right
    exact ⟨ω, c, x₄, hω, hω1, hc, hx4, by rw [← hpM, hp_eq, ← case622Matrix_def]⟩

/-- Complete classification of Support Case 6 (`x₁ = x₂ = x₃ = 0`, `x₄ ≠ 0`) up to nonzero scaling
over an arbitrary field `K`. -/
theorem case6_complete {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hU : IsUnit M) (hYB : braidAnomaly M = 0)
    (hc6 : IsCase6 (AccParams.ofMatrix M)) :
    ∃ c₀ : Kˣ,
      (∃ ε c x₄ : K, ε ^ 2 = 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        scaleMatrix (c₀ : K) M = case621aMatrix ε c x₄) ∨
      (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        scaleMatrix (c₀ : K) M = case621bMatrix ω c x₄) ∨
      (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        scaleMatrix (c₀ : K) M = case622Matrix ω c x₄) := by
  set p := AccParams.ofMatrix M
  have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
  have ha1_ne : p.a1 ≠ 0 := ((isUnit_accMatrix_iff p).mp (hpM.symm ▸ hU)).1
  let c₀ : Kˣ := Units.mk0 p.a1⁻¹ (inv_ne_zero ha1_ne)
  set M' := scaleMatrix (c₀ : K) M
  have hACC' : IsACC M' := isACC_scaleMatrix (c₀ : K) hACC
  have hU' : IsUnit M' := (isUnit_scaleMatrix c₀).mpr hU
  have hYB' : braidAnomaly M' = 0 := by rw [braidAnomaly_scaleMatrix, hYB, smul_zero]
  have hp' : AccParams.ofMatrix M' = scaleParams (c₀ : K) p := by
    rw [scaleParams_def]; ext <;> simp [M', p]
  have hc6' : IsCase6 (AccParams.ofMatrix M') := by
    rw [hp', isCase6_iff]; simp only [scaleParams_x1, scaleParams_x2, scaleParams_x3,
      scaleParams_x4]
    obtain ⟨hx1, hx2, hx3, hx4⟩ := (isCase6_iff p).mp hc6
    exact ⟨by simp [hx1], by simp [hx2], by simp [hx3], mul_ne_zero c₀.ne_zero hx4⟩
  have ha1' : (AccParams.ofMatrix M').a1 = 1 := by
    rw [hp', scaleParams_def]; exact inv_mul_cancel₀ ha1_ne
  exact ⟨c₀, case6_complete_normalized hACC' hU' hYB' hc6' ha1'⟩

end Case6Completeness

section Table1AndClassification
variable {K : Type*}

/-- The explicit 13-branch disjunction of all non-redundant invertible non-SCC ACC Yang–Baxter
solution families listed in Table 1 (`maincleanYB3.tex`, lines 1447–1483). -/
def InTable1Families [Field K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) : Prop :=
  (∃ a b x₁ x₃ : K, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ x₁ ≠ 0 ∧ x₃ ≠ 0 ∧
    case1Poly a b x₁ x₃ = 0 ∧ M = case1Matrix a b x₁ x₃) ∨
  (∃ a c x₄ : K, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case311Matrix a c x₄) ∨
  (∃ ω a c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ ω ^ 2 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
    M = case312Matrix ω a c x₄) ∨
  (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case521Matrix b c x₃) ∨
  (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case522Matrix b c x₃) ∨
  (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54aMatrix b c x₃) ∨
  (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54bMatrix b c x₃) ∨
  (∃ ω c x₂ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
    M = case5511Matrix ω c x₂) ∨
  (∃ ς c x₂ : K, ς ^ 2 = -1 ∧ ς + 1 ≠ 0 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧ M = case5512Matrix ς c x₂) ∨
  (∃ ε b x₂ x₃ : K, ε ^ 2 = 1 ∧ b ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ M = case57Matrix ε b x₂ x₃) ∨
  (∃ ε c x₄ : K, ε ^ 2 = 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case621aMatrix ε c x₄) ∨
  (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
    M = case621bMatrix ω c x₄) ∨
  (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case622Matrix ω c x₄)

/-- Definitional characterization of `InTable1Families`. -/
theorem inTable1Families_iff [Field K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    InTable1Families M ↔
      (∃ a b x₁ x₃ : K, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ x₁ ≠ 0 ∧ x₃ ≠ 0 ∧
        case1Poly a b x₁ x₃ = 0 ∧ M = case1Matrix a b x₁ x₃) ∨
      (∃ a c x₄ : K, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case311Matrix a c x₄) ∨
      (∃ ω a c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ ω ^ 2 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case312Matrix ω a c x₄) ∨
      (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case521Matrix b c x₃) ∨
      (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case522Matrix b c x₃) ∨
      (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54aMatrix b c x₃) ∨
      (∃ b c x₃ : K, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54bMatrix b c x₃) ∨
      (∃ ω c x₂ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
        M = case5511Matrix ω c x₂) ∨
      (∃ ς c x₂ : K, ς ^ 2 = -1 ∧ ς + 1 ≠ 0 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
        M = case5512Matrix ς c x₂) ∨
      (∃ ε b x₂ x₃ : K, ε ^ 2 = 1 ∧ b ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
        M = case57Matrix ε b x₂ x₃) ∨
      (∃ ε c x₄ : K, ε ^ 2 = 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case621aMatrix ε c x₄) ∨
      (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case621bMatrix ω c x₄) ∨
      (∃ ω c x₄ : K, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case622Matrix ω c x₄) := Iff.rfl

private lemma not_isStrictCC_of_toMatrix_x1 [Zero K] {p : AccParams K} (h : p.x1 ≠ 0) :
    ¬ IsStrictCC p.toMatrix :=
  (not_isStrictCC_iff_of_isACC p).mpr (Or.inl h)

private lemma not_isStrictCC_of_toMatrix_x2 [Zero K] {p : AccParams K} (h : p.x2 ≠ 0) :
    ¬ IsStrictCC p.toMatrix :=
  (not_isStrictCC_iff_of_isACC p).mpr (Or.inr (Or.inl h))

private lemma not_isStrictCC_of_toMatrix_x3 [Zero K] {p : AccParams K} (h : p.x3 ≠ 0) :
    ¬ IsStrictCC p.toMatrix :=
  (not_isStrictCC_iff_of_isACC p).mpr (Or.inr (Or.inr (Or.inl h)))

private lemma not_isStrictCC_of_toMatrix_x4 [Zero K] {p : AccParams K} (h : p.x4 ≠ 0) :
    ¬ IsStrictCC p.toMatrix :=
  (not_isStrictCC_iff_of_isACC p).mpr (Or.inr (Or.inr (Or.inr h)))

/-- Every matrix belonging to any of the 13 Table 1 families is an invertible non-SCC ACC braid
Yang–Baxter solution. -/
theorem inTable1Families_sound [Field K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (h : InTable1Families M) :
    IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0 := by
  rw [inTable1Families_iff] at h
  rcases h with
    ⟨a, b, x₁, x₃, ha, _, hb, hx1, hx3, hpoly, rfl⟩ |
    ⟨a, c, x₄, ha, _, _, hc, hx4, rfl⟩ |
    ⟨ω, a, c, x₄, hω, ha, _, _, hc, hx4, rfl⟩ |
    ⟨b, c, x₃, hb, hc, hx3, rfl⟩ |
    ⟨b, c, x₃, hb, hc, hx3, rfl⟩ |
    ⟨b, c, x₃, hb, hc, _, hx3, rfl⟩ |
    ⟨b, c, x₃, hb, hc, _, hx3, rfl⟩ |
    ⟨ω, c, x₂, hω, _, hc, hx2, rfl⟩ |
    ⟨ς, c, x₂, hς, _, hc, hx2, rfl⟩ |
    ⟨ε, b, x₂, x₃, hε, hb, hx2, hx3, rfl⟩ |
    ⟨ε, c, x₄, hε, hc, hx4, rfl⟩ |
    ⟨ω, c, x₄, hω, _, hc, hx4, rfl⟩ |
    ⟨ω, c, x₄, hω, _, hc, hx4, rfl⟩
  · refine ⟨isACC_case1Matrix _ _ _ _, ?_, isUnit_case1Matrix ha hb hx1 hx3,
      (braidAnomaly_case1Matrix_eq_zero_iff ha hb).mpr hpoly⟩
    rw [case1Matrix_def]; exact not_isStrictCC_of_toMatrix_x1 (by simp [hx1])
  · refine ⟨isACC_case311Matrix _ _ _, ?_, isUnit_case311Matrix ha hc,
      braidAnomaly_case311Matrix_eq_zero hc hx4⟩
    rw [case311Matrix_def]; exact not_isStrictCC_of_toMatrix_x4 (by simp [hx4])
  · refine ⟨isACC_case312Matrix _ _ _ _, ?_, isUnit_case312Matrix hω ha hc,
      braidAnomaly_case312Matrix_eq_zero hω hc hx4⟩
    rw [case312Matrix_def]; exact not_isStrictCC_of_toMatrix_x4 (by simp [hx4])
  · refine ⟨isACC_case521Matrix _ _ _, ?_, isUnit_case521Matrix hb hc x₃,
      braidAnomaly_case521Matrix b hc x₃⟩
    rw [case521Matrix_def]; exact not_isStrictCC_of_toMatrix_x3 (by simp [case521Params_def, hx3])
  · refine ⟨isACC_case522Matrix _ _ _, ?_, isUnit_case522Matrix hb hc x₃,
      braidAnomaly_case522Matrix hb c x₃⟩
    rw [case522Matrix_def]; exact not_isStrictCC_of_toMatrix_x3 (by simp [case522Params_def, hx3])
  · refine ⟨isACC_case54aMatrix _ _ _, ?_, isUnit_case54aMatrix hb hc x₃,
      braidAnomaly_case54aMatrix b hc x₃⟩
    rw [case54aMatrix_def]; exact not_isStrictCC_of_toMatrix_x3 (by simp [case54aParams_def, hx3])
  · refine ⟨isACC_case54bMatrix _ _ _, ?_, isUnit_case54bMatrix hb hc x₃,
      braidAnomaly_case54bMatrix hb hc x₃⟩
    rw [case54bMatrix_def]; exact not_isStrictCC_of_toMatrix_x3 (by simp [case54bParams_def, hx3])
  · refine ⟨isACC_case5511Matrix _ _ _, ?_, isUnit_case5511Matrix hω hc x₂,
      braidAnomaly_case5511Matrix hω hc x₂⟩
    rw [case5511Matrix_def]
    exact not_isStrictCC_of_toMatrix_x2 (by simp [case5511Params_def, hx2])
  · refine ⟨isACC_case5512Matrix _ _ _, ?_, isUnit_case5512Matrix hς hc x₂,
      braidAnomaly_case5512Matrix hς hc x₂⟩
    rw [case5512Matrix_def]
    exact not_isStrictCC_of_toMatrix_x2 (by simp [case5512Params_def, hx2])
  · refine ⟨isACC_case57Matrix _ _ _ _, ?_, isUnit_case57Matrix hε hb x₂ x₃,
      braidAnomaly_case57Matrix hε hb x₂ x₃⟩
    rw [case57Matrix_def]; exact not_isStrictCC_of_toMatrix_x2 (by simp [case57Params_def, hx2])
  · refine ⟨isACC_case621aMatrix _ _ _, ?_, isUnit_case621aMatrix hε hc x₄,
      braidAnomaly_case621aMatrix hε hc x₄⟩
    rw [case621aMatrix_def]
    exact not_isStrictCC_of_toMatrix_x4 (by simp [case621aParams_def, hx4])
  · refine ⟨isACC_case621bMatrix _ _ _, ?_, isUnit_case621bMatrix hω hc x₄,
      braidAnomaly_case621bMatrix hω hc x₄⟩
    rw [case621bMatrix_def]
    exact not_isStrictCC_of_toMatrix_x4 (by simp [case621bParams_def, hx4])
  · refine ⟨isACC_case622Matrix _ _ _, ?_, isUnit_case622Matrix hω hc x₄,
      braidAnomaly_case622Matrix hω hc x₄⟩
    rw [case622Matrix_def]; exact not_isStrictCC_of_toMatrix_x4 (by simp [case622Params_def, hx4])

private lemma scaleMatrix_scaleMatrix [Semigroup K] (c₁ c₂ : K)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    scaleMatrix c₁ (scaleMatrix c₂ M) = scaleMatrix (c₁ * c₂) M := by
  ext a b; simp [mul_assoc]

private lemma scaleMatrix_one [Monoid K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    scaleMatrix (1 : K) M = M := by
  ext a b; simp

/-- Main Classification Theorem (`th:YB-ACC`, braid form) over an arbitrary field `K`:
`M` is an invertible non-SCC ACC solution to `R₁ R₂ R₁ = R₂ R₁ R₂` if and only if, up to
nonzero scaling and the 8-element symmetry group `accSymGroup`, `M` lies in one of the 13
families of Table 1. -/
theorem classification_acc_braid [Field K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    (IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ↔
      ∃ (s : Kˣ) (g : accSymGroup),
        InTable1Families (scaleMatrix (s : K) (applyEntryPerm g.1 M)) := by
  constructor
  · rintro ⟨hACC, hNSCC, hU, hYB⟩
    set p := AccParams.ofMatrix M
    have hpM : p.toMatrix = M := AccParams.toMatrix_ofMatrix hACC
    have hneq : p.x1 ≠ 0 ∨ p.x2 ≠ 0 ∨ p.x3 ≠ 0 ∨ p.x4 ≠ 0 := by
      rw [← not_isStrictCC_iff_of_isACC p, hpM]; exact hNSCC
    obtain ⟨g, _, hSix⟩ := exists_sym_inSixCases p hneq
    set M₀ := applyEntryPerm g.1 M
    have hACC₀ : IsACC M₀ := (isACC_applyEntryPerm_iff g M).mpr hACC
    have hU₀ : IsUnit M₀ := (isUnit_applyEntryPerm_iff g M).mpr hU
    have hYB₀ : braidAnomaly M₀ = 0 := (braidAnomaly_applyEntryPerm_eq_zero_iff g M).mpr hYB
    have hp₀ : AccParams.ofMatrix M₀ = symParams g p := by
      dsimp only [M₀]; rw [← hpM, ← toMatrix_symParams, AccParams.ofMatrix_toMatrix]
    rw [← hp₀, inSixCases_iff] at hSix
    rcases hSix with hc1 | hc2 | hc3 | hc4 | hc5 | hc6
    · obtain ⟨s, a, b, x₁, x₃, ha, ha1, hb, hx1, hx3, hpoly, hM⟩ :=
        case1_complete hACC₀ hU₀ hYB₀ hc1
      refine ⟨s, g, ?_⟩
      rw [inTable1Families_iff]
      exact Or.inl ⟨a, b, x₁, x₃, ha, ha1, hb, hx1, hx3, hpoly, hM⟩
    · exact absurd hYB₀ (no_sol_case2 hACC₀ hU₀ hc2)
    · obtain ⟨s, ⟨a, c, x₄, ha, ha1, ha_neg1, hc, hx4, hM⟩ |
        ⟨ω, a, c, x₄, hω, ha, ha1, haω, hc, hx4, hM⟩⟩ := case3_complete hACC₀ hU₀ hYB₀ hc3
      · refine ⟨s, g, ?_⟩; rw [inTable1Families_iff]
        exact Or.inr (Or.inl ⟨a, c, x₄, ha, ha1, ha_neg1, hc, hx4, hM⟩)
      · refine ⟨s, g, ?_⟩; rw [inTable1Families_iff]
        exact Or.inr (Or.inr (Or.inl ⟨ω, a, c, x₄, hω, ha, ha1, haω, hc, hx4, hM⟩))
    · exact absurd hYB₀ (no_sol_case4 hACC₀ hU₀ hc4)
    · obtain ⟨s, g₁, _, h5⟩ := case5_complete hACC₀ hU₀ hYB₀ hc5
      refine ⟨s, g₁ * g, ?_⟩
      have hM : scaleMatrix (s : K) (applyEntryPerm (g₁ * g).1 M) =
          scaleMatrix (s : K) (applyEntryPerm g₁.1 M₀) := by
        rw [Subgroup.coe_mul, applyEntryPerm_mul]
      rw [hM, inTable1Families_iff]
      rcases h5 with ⟨b, c, x₃, hb, hc, hx3, h5eq⟩ | ⟨b, c, x₃, hb, hc, hx3, h5eq⟩ |
        ⟨b, c, x₃, hb, hc, hbc, hx3, h5eq⟩ | ⟨b, c, x₃, hb, hc, hbc, hx3, h5eq⟩ |
        ⟨ω, c, x₂, hω, hω1, hc, hx2, h5eq⟩ | ⟨ς, c, x₂, hς, hς1, hc, hx2, h5eq⟩ |
        ⟨ε, b, x₂, x₃, hε, hb, hx2, hx3, h5eq⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, c, x₃, hb, hc, hx3, h5eq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, c, x₃, hb, hc, hx3, h5eq⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨b, c, x₃, hb, hc, hbc, hx3, h5eq⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨b, c, x₃, hb, hc, hbc, hx3, h5eq⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ω, c, x₂, hω, hω1, hc, hx2, h5eq⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ς, c, x₂, hς, hς1, hc, hx2, h5eq⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ε, b, x₂, x₃, hε, hb, hx2, hx3, h5eq⟩)))))))))
    · obtain ⟨s, ⟨ε, c, x₄, hε, hc, hx4, hM⟩ | ⟨ω, c, x₄, hω, hω1, hc, hx4, hM⟩ |
        ⟨ω, c, x₄, hω, hω1, hc, hx4, hM⟩⟩ := case6_complete hACC₀ hU₀ hYB₀ hc6
      · refine ⟨s, g, ?_⟩; rw [inTable1Families_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨ε, c, x₄, hε, hc, hx4, hM⟩))))))))))
      · refine ⟨s, g, ?_⟩; rw [inTable1Families_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨ω, c, x₄, hω, hω1, hc, hx4, hM⟩)))))))))))
      · refine ⟨s, g, ?_⟩; rw [inTable1Families_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ⟨ω, c, x₄, hω, hω1, hc, hx4, hM⟩)))))))))))
  · rintro ⟨s, g, hT⟩
    obtain ⟨hACC', hNSCC', hU', hYB'⟩ := inTable1Families_sound hT
    have hperm : applyEntryPerm g.1 M =
        scaleMatrix (↑s⁻¹ : K) (scaleMatrix (s : K) (applyEntryPerm g.1 M)) := by
      rw [scaleMatrix_scaleMatrix, Units.val_inv_eq_inv_val, inv_mul_cancel₀ s.ne_zero,
        scaleMatrix_one]
    have hACC : IsACC M := by
      rw [← isACC_applyEntryPerm_iff g M, hperm]; exact isACC_scaleMatrix _ hACC'
    have hNSCC : ¬ IsStrictCC M := by
      intro hSCC
      apply hNSCC'
      exact isStrictCC_scaleMatrix (s : K) ((isStrictCC_applyEntryPerm_iff g M).mpr hSCC)
    have hU : IsUnit M :=
      (isUnit_applyEntryPerm_iff g M).mp ((isUnit_scaleMatrix s).mp hU')
    have hYB : braidAnomaly M = 0 := by
      rw [braidAnomaly_scaleMatrix, smul_eq_zero] at hYB'
      have hYB₀ := hYB'.resolve_left (pow_ne_zero 3 s.ne_zero)
      exact (braidAnomaly_applyEntryPerm_eq_zero_iff g M).mp hYB₀
    exact ⟨hACC, hNSCC, hU, hYB⟩

/-- Conditional form of `classification_acc_braid`: assuming `IsACC M`, `¬ IsStrictCC M`, and
`IsUnit M`, `braidAnomaly M = 0` holds iff `M` is equivalent under `Kˣ × accSymGroup` to a
Table 1 matrix. -/
theorem braidAnomaly_eq_zero_iff_inTable1Families [Field K]
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC M) (hNSCC : ¬ IsStrictCC M) (hU : IsUnit M) :
    braidAnomaly M = 0 ↔
      ∃ (s : Kˣ) (g : accSymGroup),
        InTable1Families (scaleMatrix (s : K) (applyEntryPerm g.1 M)) :=
  ⟨fun hYB ↦ (classification_acc_braid M).mp ⟨hACC, hNSCC, hU, hYB⟩,
   fun h ↦ ((classification_acc_braid M).mpr h).2.2.2⟩

private lemma flipMatrix_mul_isACC_iff [Semiring K]
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsACC (flipMatrix K * R) ↔ IsACC R := by
  simp only [isACC_iff, flipMatrix_mul_apply]
  exact ⟨fun h i j k l hne ↦ h j i k l (by omega), fun h i j k l hne ↦ h j i k l (by omega)⟩

private lemma flipMatrix_mul_isStrictCC_iff [Semiring K]
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsStrictCC (flipMatrix K * R) ↔ IsStrictCC R := by
  simp only [isStrictCC_iff, flipMatrix_mul_apply]
  constructor
  · intro h i j k l hne; exact h j i k l (by simpa [Finset.pair_comm] using hne)
  · intro h i j k l hne; exact h j i k l (by simpa [Finset.pair_comm] using hne)

private lemma flipMatrix_mul_isUnit_iff [CommRing K]
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    IsUnit (flipMatrix K * R) ↔ IsUnit R := by
  have hu : IsUnit (flipMatrix K) :=
    ⟨⟨flipMatrix K, flipMatrix K, flipMatrix_mul_self K, flipMatrix_mul_self K⟩, rfl⟩
  simp only [IsUnit.mul_iff, hu, true_and]

/-- Main Classification Theorem (`th:YB-ACC`, standard YBE `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` form)
over an arbitrary field `K` via `\check{R} = flipMatrix K * R`. -/
theorem classification_acc_ybe [Field K]
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    (IsACC R ∧ ¬ IsStrictCC R ∧ IsUnit R ∧
        R12 R * R13 R * R23 R = R23 R * R13 R * R12 R) ↔
      ∃ (s : Kˣ) (g : accSymGroup),
        InTable1Families (scaleMatrix (s : K) (applyEntryPerm g.1 (flipMatrix K * R))) := by
  rw [← flipMatrix_mul_isACC_iff, ← flipMatrix_mul_isStrictCC_iff,
    ← flipMatrix_mul_isUnit_iff, ybe_iff_braidAnomaly]
  exact classification_acc_braid (flipMatrix K * R)

/-- Conditional R-matrix form of `classification_acc_ybe`. -/
theorem ybe_iff_inTable1Families [Field K]
    {R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hACC : IsACC R) (hNSCC : ¬ IsStrictCC R) (hU : IsUnit R) :
    R12 R * R13 R * R23 R = R23 R * R13 R * R12 R ↔
      ∃ (s : Kˣ) (g : accSymGroup),
        InTable1Families (scaleMatrix (s : K) (applyEntryPerm g.1 (flipMatrix K * R))) :=
  ⟨fun hYBE ↦ (classification_acc_ybe R).mp ⟨hACC, hNSCC, hU, hYBE⟩,
   fun h ↦ ((classification_acc_ybe R).mpr h).2.2.2⟩

end Table1AndClassification

section ComplexSpecializationAndWitnesses

/-- Primitive third root of unity `ω₀ = -1/2 + (√3 / 2) i` in `ℂ`. -/
noncomputable def omegaComplex : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- Real part of `omegaComplex` is `-1 / 2`. -/
@[simp] theorem omegaComplex_re : omegaComplex.re = -1 / 2 := by rfl

/-- `omegaComplex` satisfies `ω₀ ^ 2 + ω₀ + 1 = 0`. -/
theorem omegaComplex_sq_add_add_one : omegaComplex ^ 2 + omegaComplex + 1 = 0 := by
  apply Complex.ext
  · simp only [omegaComplex, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re,
      Complex.zero_re]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination -hsq / 4
  · simp only [omegaComplex, pow_two, Complex.add_im, Complex.mul_im, Complex.one_im,
      Complex.zero_im]
    ring

/-- `omegaComplex ≠ 1`. -/
theorem omegaComplex_ne_one : omegaComplex ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [omegaComplex_re, Complex.one_re] at hre
  norm_num at hre

/-- `omegaComplex ≠ 0`. -/
theorem omegaComplex_ne_zero : omegaComplex ≠ 0 := by
  intro h
  have h0 := omegaComplex_sq_add_add_one
  rw [h] at h0
  norm_num at h0

private lemma complex_exists_sq (z : ℂ) : ∃ r : ℂ, r ^ 2 = z := by
  set m : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hm_sq : m ^ 2 = z.re ^ 2 + z.im ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))
  have hm_nonneg : 0 ≤ m := Real.sqrt_nonneg _
  have hm_abs : z.re ^ 2 ≤ m ^ 2 := by rw [hm_sq]; linarith [sq_nonneg z.im]
  have hzle : -m ≤ z.re ∧ z.re ≤ m := abs_le_of_sq_le_sq' hm_abs hm_nonneg
  have h1 : 0 ≤ (m + z.re) / 2 := by linarith [hzle.1]
  have h2 : 0 ≤ (m - z.re) / 2 := by linarith [hzle.2]
  set u : ℝ := Real.sqrt ((m + z.re) / 2)
  set v : ℝ := Real.sqrt ((m - z.re) / 2)
  have hu2 : u ^ 2 = (m + z.re) / 2 := Real.sq_sqrt h1
  have hv2 : v ^ 2 = (m - z.re) / 2 := Real.sq_sqrt h2
  have huv2 : (2 * u * v) ^ 2 = z.im ^ 2 := by
    calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
      _ = m ^ 2 - z.re ^ 2 := by linear_combination 4 * v ^ 2 * hu2 + 2 * (m + z.re) * hv2
      _ = z.im ^ 2 := by rw [hm_sq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv2 with him | him
  · refine ⟨⟨u, v⟩, Complex.ext ?_ ?_⟩
    · simp only [pow_two, Complex.mul_re]; linarith [hu2, hv2]
    · simp only [pow_two, Complex.mul_im]; linarith
  · refine ⟨⟨u, -v⟩, Complex.ext ?_ ?_⟩
    · simp only [pow_two, Complex.mul_re]; linarith [hu2, hv2]
    · simp only [pow_two, Complex.mul_im]; linarith

/-- Explicit quadratic solvability of `eq:boxx` over `ℂ`: for any `a ≠ 0, 1` and `x₁, x₃ ≠ 0`,
there exists `b ≠ 0` satisfying `case1Poly a b x₁ x₃ = 0`. -/
theorem case1Poly_complex_exists_sol {a x₁ x₃ : ℂ}
    (ha : a ≠ 0) (ha1 : a ≠ 1) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧ case1Poly a b x₁ x₃ = 0 := by
  obtain ⟨s, hs⟩ := complex_exists_sq (1 / a ^ 2 - 4 / (a - 1))
  have hnum_ne : (-1 / a + s) / 2 ≠ 0 ∨ (-1 / a - s) / 2 ≠ 0 := by
    by_contra h
    push Not at h
    have hsum : (-1 / a + s) / 2 + (-1 / a - s) / 2 = 0 := by rw [h.1, h.2, add_zero]
    have ha' : (-1 : ℂ) / a = 0 := by linear_combination hsum
    exact ha (by rw [div_eq_zero_iff] at ha'; exact ha'.resolve_left (by norm_num))
  rcases hnum_ne with hβ | hβ
  · refine ⟨x₁ * x₃ * ((-1 / a + s) / 2), mul_ne_zero (mul_ne_zero hx₁ hx₃) hβ, ?_⟩
    rw [case1Poly_eq_zero_iff_inv_quadratic (by norm_num) ha ha1 hx₁ hx₃ hs]
    left; field_simp [hx₁, hx₃]
  · refine ⟨x₁ * x₃ * ((-1 / a - s) / 2), mul_ne_zero (mul_ne_zero hx₁ hx₃) hβ, ?_⟩
    rw [case1Poly_eq_zero_iff_inv_quadratic (by norm_num) ha ha1 hx₁ hx₃ hs]
    right; field_simp [hx₁, hx₃]

/-- Complex version of the Table 1 solution disjunction (`th:YB-ACC`), with `ω^3 = 1 ∧ ω ≠ 1`
for primitive 3rd roots of unity, `ς = ±Complex.I`, and `ε = ±1`. -/
def InTable1FamiliesComplex (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  (∃ a b x₁ x₃ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ x₁ ≠ 0 ∧ x₃ ≠ 0 ∧
    case1Poly a b x₁ x₃ = 0 ∧ M = case1Matrix a b x₁ x₃) ∨
  (∃ a c x₄ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case311Matrix a c x₄) ∨
  (∃ ω a c x₄ : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ ω ^ 2 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
    M = case312Matrix ω a c x₄) ∨
  (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case521Matrix b c x₃) ∨
  (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case522Matrix b c x₃) ∨
  (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54aMatrix b c x₃) ∨
  (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54bMatrix b c x₃) ∨
  (∃ ω c x₂ : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧ M = case5511Matrix ω c x₂) ∨
  (∃ ς c x₂ : ℂ, (ς = Complex.I ∨ ς = -Complex.I) ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
    M = case5512Matrix ς c x₂) ∨
  (∃ ε b x₂ x₃ : ℂ, (ε = 1 ∨ ε = -1) ∧ b ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
    M = case57Matrix ε b x₂ x₃) ∨
  (∃ ε c x₄ : ℂ, (ε = 1 ∨ ε = -1) ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case621aMatrix ε c x₄) ∨
  (∃ ω c x₄ : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case621bMatrix ω c x₄) ∨
  (∃ ω c x₄ : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case622Matrix ω c x₄)

/-- Definitional characterization of `InTable1FamiliesComplex`. -/
theorem inTable1FamiliesComplex_iff (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    InTable1FamiliesComplex M ↔
      (∃ a b x₁ x₃ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ x₁ ≠ 0 ∧ x₃ ≠ 0 ∧
        case1Poly a b x₁ x₃ = 0 ∧ M = case1Matrix a b x₁ x₃) ∨
      (∃ a c x₄ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case311Matrix a c x₄) ∨
      (∃ ω a c x₄ : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ ω ^ 2 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case312Matrix ω a c x₄) ∨
      (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case521Matrix b c x₃) ∨
      (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case522Matrix b c x₃) ∨
      (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54aMatrix b c x₃) ∨
      (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54bMatrix b c x₃) ∨
      (∃ ω c x₂ : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧ M = case5511Matrix ω c x₂) ∨
      (∃ ς c x₂ : ℂ, (ς = Complex.I ∨ ς = -Complex.I) ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
        M = case5512Matrix ς c x₂) ∨
      (∃ ε b x₂ x₃ : ℂ, (ε = 1 ∨ ε = -1) ∧ b ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
        M = case57Matrix ε b x₂ x₃) ∨
      (∃ ε c x₄ : ℂ, (ε = 1 ∨ ε = -1) ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case621aMatrix ε c x₄) ∨
      (∃ ω c x₄ : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case621bMatrix ω c x₄) ∨
      (∃ ω c x₄ : ℂ, ω ^ 3 = 1 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case622Matrix ω c x₄) := Iff.rfl

private lemma sq_eq_neg_one_iff_complex (ς : ℂ) (P : Prop) :
    (ς ^ 2 = -1 ∧ (ς + 1 ≠ 0 ∧ P)) ↔ ((ς = Complex.I ∨ ς = -Complex.I) ∧ P) := by
  constructor
  · rintro ⟨hς, _, hP⟩
    have hfac : (ς - Complex.I) * (ς + Complex.I) = 0 := by
      calc (ς - Complex.I) * (ς + Complex.I) = ς ^ 2 - Complex.I ^ 2 := by ring
        _ = (-1) - (-1) := by rw [hς, Complex.I_sq]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hfac with hL | hR
    · exact ⟨Or.inl (sub_eq_zero.mp hL), hP⟩
    · exact ⟨Or.inr (eq_neg_of_add_eq_zero_left hR), hP⟩
  · rintro ⟨rfl | rfl, hP⟩
    · refine ⟨Complex.I_sq, ?_, hP⟩
      intro h; have him := congrArg Complex.im h; simp at him
    · refine ⟨by rw [neg_sq, Complex.I_sq], ?_, hP⟩
      intro h; have him := congrArg Complex.im h; simp at him

/-- Over `ℂ`, `InTable1Families` is equivalent to `InTable1FamiliesComplex`. -/
theorem inTable1Families_complex_iff (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    InTable1Families M ↔ InTable1FamiliesComplex M := by
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  simp only [inTable1Families_iff, inTable1FamiliesComplex_iff,
    omega_sq_add_omega_add_one_eq_zero_iff h3, sq_eq_one_iff, sq_eq_neg_one_iff_complex,
    and_assoc, and_self_left]

/-- Complex specialization of Theorem `th:YB-ACC` in braid form over `ℂ³`. -/
theorem classification_acc_braid_complex
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    (IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ↔
      ∃ (s : ℂˣ) (g : accSymGroup),
        InTable1FamiliesComplex (scaleMatrix (s : ℂ) (applyEntryPerm g.1 M)) := by
  simpa only [inTable1Families_complex_iff] using classification_acc_braid M

/-- Complex specialization of Theorem `th:YB-ACC` in R-matrix YBE form over `ℂ³`. -/
theorem classification_acc_ybe_complex
    (R : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    (IsACC R ∧ ¬ IsStrictCC R ∧ IsUnit R ∧
        R12 R * R13 R * R23 R = R23 R * R13 R * R12 R) ↔
      ∃ (s : ℂˣ) (g : accSymGroup),
        InTable1FamiliesComplex
          (scaleMatrix (s : ℂ) (applyEntryPerm g.1 (flipMatrix ℂ * R))) := by
  simpa only [inTable1Families_complex_iff] using classification_acc_ybe R

/-- Intended-domain non-vacuity over `ℂ`: every one of the 13 Table 1 families is inhabited by
an explicit invertible non-SCC ACC solution to `R₁ R₂ R₁ = R₂ R₁ R₂` over `ℂ`. -/
theorem exists_complex_witness_all_13_families :
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ a b x₁ x₃ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ x₁ ≠ 0 ∧ x₃ ≠ 0 ∧
        case1Poly a b x₁ x₃ = 0 ∧ M = case1Matrix a b x₁ x₃) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ a c x₄ : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case311Matrix a c x₄) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ ω a c x₄ : ℂ, ω ^ 2 + ω + 1 = 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ ω ^ 2 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case312Matrix ω a c x₄) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case521Matrix b c x₃) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ x₃ ≠ 0 ∧ M = case522Matrix b c x₃) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54aMatrix b c x₃) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ b c x₃ : ℂ, b ≠ 0 ∧ c ≠ 0 ∧ b * c ≠ 1 ∧ x₃ ≠ 0 ∧ M = case54bMatrix b c x₃) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ ω c x₂ : ℂ, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
        M = case5511Matrix ω c x₂) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ ς c x₂ : ℂ, ς ^ 2 = -1 ∧ ς + 1 ≠ 0 ∧ c ≠ 0 ∧ x₂ ≠ 0 ∧
        M = case5512Matrix ς c x₂) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ ε b x₂ x₃ : ℂ, ε ^ 2 = 1 ∧ b ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
        M = case57Matrix ε b x₂ x₃) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ ε c x₄ : ℂ, ε ^ 2 = 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧ M = case621aMatrix ε c x₄) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ ω c x₄ : ℂ, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case621bMatrix ω c x₄) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) ∧
    (∃ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      (∃ ω c x₄ : ℂ, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ c ≠ 0 ∧ x₄ ≠ 0 ∧
        M = case622Matrix ω c x₄) ∧
      IsACC M ∧ ¬ IsStrictCC M ∧ IsUnit M ∧ braidAnomaly M = 0) := by
  have hω := omegaComplex_sq_add_add_one
  have hω1 := omegaComplex_ne_one
  have hω0 := omegaComplex_ne_zero
  have ha1_neg : -omegaComplex ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    norm_num at hre
  have hpoly1 : case1Poly (-omegaComplex) (-1) 1 1 = 0 := by
    rw [case1Poly_def]; linear_combination hω
  have h2_ne_sq : (2 : ℂ) ≠ omegaComplex ^ 2 := by
    intro h
    have hre := congrArg Complex.re h
    have hsq : omegaComplex ^ 2 = -omegaComplex - 1 := by linear_combination hω
    rw [hsq] at hre
    simp at hre
    norm_num at hre
  have hI1 : Complex.I + 1 ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp at him
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨_, ⟨-omegaComplex, -1, 1, 1, neg_ne_zero.mpr hω0, ha1_neg, by norm_num, one_ne_zero,
      one_ne_zero, hpoly1, rfl⟩, inTable1Families_sound ?_⟩
    exact Or.inl ⟨-omegaComplex, -1, 1, 1, neg_ne_zero.mpr hω0, ha1_neg, by norm_num, one_ne_zero,
      one_ne_zero, hpoly1, rfl⟩
  · refine ⟨_, ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, one_ne_zero, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inl
      ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, one_ne_zero, one_ne_zero, rfl⟩)
  · refine ⟨_, ⟨omegaComplex, 2, 1, 1, hω, by norm_num, by norm_num, h2_ne_sq, one_ne_zero,
      one_ne_zero, rfl⟩, inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inl ⟨omegaComplex, 2, 1, 1, hω, by norm_num, by norm_num, h2_ne_sq,
      one_ne_zero, one_ne_zero, rfl⟩))
  · refine ⟨_, ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, rfl⟩)))
  · refine ⟨_, ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, rfl⟩))))
  · refine ⟨_, ⟨2, 1, 1, by norm_num, one_ne_zero, by norm_num, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨2, 1, 1, by norm_num, one_ne_zero, by norm_num, one_ne_zero, rfl⟩)))))
  · refine ⟨_, ⟨2, 1, 1, by norm_num, one_ne_zero, by norm_num, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨2, 1, 1, by norm_num, one_ne_zero, by norm_num, one_ne_zero, rfl⟩))))))
  · refine ⟨_, ⟨omegaComplex, 1, 1, hω, hω1, one_ne_zero, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨omegaComplex, 1, 1, hω, hω1, one_ne_zero, one_ne_zero, rfl⟩)))))))
  · refine ⟨_, ⟨Complex.I, 1, 1, Complex.I_sq, hI1, one_ne_zero, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨Complex.I, 1, 1, Complex.I_sq, hI1, one_ne_zero, one_ne_zero, rfl⟩))))))))
  · refine ⟨_, ⟨1, 1, 1, 1, one_pow 2, one_ne_zero, one_ne_zero, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨1, 1, 1, 1, one_pow 2, one_ne_zero, one_ne_zero, one_ne_zero, rfl⟩)))))))))
  · refine ⟨_, ⟨1, 1, 1, one_pow 2, one_ne_zero, one_ne_zero, rfl⟩, inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨1, 1, 1, one_pow 2, one_ne_zero, one_ne_zero, rfl⟩))))))))))
  · refine ⟨_, ⟨omegaComplex, 1, 1, hω, hω1, one_ne_zero, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨omegaComplex, 1, 1, hω, hω1, one_ne_zero, one_ne_zero, rfl⟩)))))))))))
  · refine ⟨_, ⟨omegaComplex, 1, 1, hω, hω1, one_ne_zero, one_ne_zero, rfl⟩,
      inTable1Families_sound ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨omegaComplex, 1, 1, hω, hω1, one_ne_zero, one_ne_zero, rfl⟩)))))))))))

end ComplexSpecializationAndWitnesses

end Papers.arxiv_2310_03816
