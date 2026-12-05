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
public import Papers.arxiv_2310_03816.CasesOneTwoThreeFour
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.Algebra.TypeAHeckeAlgebra.TemperleyLieb
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Generic Solution Spectrum, Temperley–Lieb Factorization, and Classical Flip Comparison

Formalization of Section 4.1 (`ss:analys`, lines 1549–1670), the braid, Iwahori–Hecke, and
Temperley–Lieb representation factorization of Section 4.2 (`lines 1673–1827`), and Appendix B
(`ss:repthy1`, lines 2201–2273) of Hietarinta–Martin–Rowell (*Solutions to the constant
Yang-Baxter equation: additive charge conservation in three dimensions*, `arXiv:2310.03816`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_03816

open Polynomial
open scoped Matrix

/-! ### Section 4.1: Spectrum and Rank-1 Factorization of the Generic Case 1 Solution -/

section GenericSpectrum
variable {K : Type*}

/-- Rescaling parameter `s = x₁ x₃ / b` of the generic Case 1 solution family. -/
def sParam [Field K] (b x₁ x₃ : K) : K := x₁ * x₃ / b
/-- Definitional formula for `sParam`. -/
theorem sParam_def [Field K] (b x₁ x₃ : K) : sParam b x₁ x₃ = x₁ * x₃ / b := by rfl
/-- `sParam b x₁ x₃` is nonzero whenever `b`, `x₁`, and `x₃` are nonzero. -/
theorem sParam_ne_zero [Field K] {b x₁ x₃ : K} (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    sParam b x₁ x₃ ≠ 0 := div_ne_zero (mul_ne_zero hx₁ hx₃) hb
/-- Lusztig Hecke parameter `q = (x₁ x₃ / b)² = -λ₂` of the generic Case 1 solution family. -/
def qParam [Field K] (b x₁ x₃ : K) : K := sParam b x₁ x₃ ^ 2
/-- Definitional formula for `qParam` in terms of `sParam`. -/
theorem qParam_def [Field K] (b x₁ x₃ : K) : qParam b x₁ x₃ = sParam b x₁ x₃ ^ 2 := by rfl
/-- Explicit rational expression `(x₁ x₃ / b)²` for `qParam`. -/
theorem qParam_eq_div_sq [Field K] (b x₁ x₃ : K) : qParam b x₁ x₃ = (x₁ * x₃ / b) ^ 2 := by rfl
/-- `qParam b x₁ x₃` is nonzero whenever `b`, `x₁`, and `x₃` are nonzero. -/
theorem qParam_ne_zero [Field K] {b x₁ x₃ : K} (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    qParam b x₁ x₃ ≠ 0 := pow_ne_zero 2 (sParam_ne_zero hb hx₁ hx₃)
/-- Non-unit eigenvalue `λ₂ = -qParam b x₁ x₃` expressed via the biquadratic relation. -/
theorem neg_qParam_eq [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    -qParam b x₁ x₃ = (a * (a - 1) * b ^ 2 + (a - 1) * b * x₁ * x₃) / (a * b ^ 2) := by
  rw [qParam_eq_div_sq, case1Poly_def] at *; apply eq_of_sub_eq_zero; field_simp [ha, hb]
  linear_combination -hpoly
/-- Characteristic polynomial of `case1Matrix a b x₁ x₃` written in terms of `qParam`. -/
theorem charpoly_case1Matrix_qParam [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    (case1Matrix a b x₁ x₃).charpoly = (X - 1) ^ 8 * (X + C (qParam b x₁ x₃)) := by
  rw [qParam_eq_div_sq]; exact charpoly_case1Matrix ha hb hpoly
/-- Temperley–Lieb loop parameter `δ = -(s + s⁻¹)` associated to the generic Case 1 solution. -/
def deltaParam [Field K] (b x₁ x₃ : K) : K := -(sParam b x₁ x₃ + (sParam b x₁ x₃)⁻¹)
/-- Definitional formula for `deltaParam`. -/
theorem deltaParam_def [Field K] (b x₁ x₃ : K) :
    deltaParam b x₁ x₃ = -(sParam b x₁ x₃ + (sParam b x₁ x₃)⁻¹) := by rfl
/-- Product identity `sParam * deltaParam = -(qParam + 1)` when `b, x₁, x₃ ≠ 0`. -/
theorem sParam_mul_deltaParam [Field K] {b x₁ x₃ : K}
    (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    sParam b x₁ x₃ * deltaParam b x₁ x₃ = -(qParam b x₁ x₃ + 1) := by
  have hs := sParam_ne_zero hb hx₁ hx₃; rw [deltaParam_def, qParam_def]; field_simp [hs]
/-- Second Chebyshev quantum integer `qInt K δ 2 = -(1 + qParam) / sParam`. -/
theorem qInt_two_deltaParam [Field K] {b x₁ x₃ : K}
    (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    TauCeti.qInt K (deltaParam b x₁ x₃) 2 = -(1 + qParam b x₁ x₃) / sParam b x₁ x₃ := by
  have hs := sParam_ne_zero hb hx₁ hx₃
  rw [TauCeti.qInt_two, deltaParam_def, qParam_def]; field_simp [hs]; ring
/-- Third Chebyshev quantum integer `qInt K δ 3 = (1 + qParam + qParam²) / qParam`. -/
theorem qInt_three_deltaParam [Field K] {b x₁ x₃ : K}
    (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    TauCeti.qInt K (deltaParam b x₁ x₃) 3 =
      (1 + qParam b x₁ x₃ + qParam b x₁ x₃ ^ 2) / qParam b x₁ x₃ := by
  have hs := sParam_ne_zero hb hx₁ hx₃
  rw [show (3 : ℕ) = 1 + 2 from rfl, TauCeti.qInt_add_two, TauCeti.qInt_two, TauCeti.qInt_one,
    deltaParam_def, qParam_def]
  field_simp [hs]; ring
/-- Column vector `u` on `Fin 3 × Fin 3` supported on the charge-2 sector `i + j = 2`. -/
def case1U [Field K] (a b x₁ x₃ : K) : Fin 3 × Fin 3 → K :=
  fun p ↦ match p.1, p.2 with
    | 0, 2 => 1 | 1, 1 => x₃ / b | 2, 0 => -(a * b + x₁ * x₃) / (a * b ^ 2) | _, _ => 0
/-- Definitional expansion of `case1U`. -/
theorem case1U_def [Field K] (a b x₁ x₃ : K) :
    case1U a b x₁ x₃ = fun p ↦ match p.1, p.2 with
      | 0, 2 => 1 | 1, 1 => x₃ / b | 2, 0 => -(a * b + x₁ * x₃) / (a * b ^ 2) | _, _ => 0 := by
  rfl
/-- Evaluation of `case1U` on a pair `(i, j)`. -/
@[simp] theorem case1U_apply [Field K] (a b x₁ x₃ : K) (i j : Fin 3) :
    case1U a b x₁ x₃ (i, j) = match i, j with
      | 0, 2 => 1 | 1, 1 => x₃ / b | 2, 0 => -(a * b + x₁ * x₃) / (a * b ^ 2) | _, _ => 0 := by
  rfl
/-- `case1U` vanishes outside total charge `2`. -/
theorem case1U_charge_ne_two [Field K] (a b x₁ x₃ : K) {i j : Fin 3} (h : (i : ℕ) + j ≠ 2) :
    case1U a b x₁ x₃ (i, j) = 0 := by fin_cases i <;> fin_cases j <;> simp_all
/-- Row vector `v` on `Fin 3 × Fin 3` supported on the charge-2 sector `i + j = 2`. -/
def case1V [Ring K] (a b x₁ : K) : Fin 3 × Fin 3 → K :=
  fun p ↦ match p.1, p.2 with | 0, 2 => a - 1 | 1, 1 => x₁ | 2, 0 => b | _, _ => 0
/-- Definitional expansion of `case1V`. -/
theorem case1V_def [Ring K] (a b x₁ : K) :
    case1V a b x₁ = fun p ↦
      match p.1, p.2 with | 0, 2 => a - 1 | 1, 1 => x₁ | 2, 0 => b | _, _ => 0 := by rfl
/-- Evaluation of `case1V` on a pair `(i, j)`. -/
@[simp] theorem case1V_apply [Ring K] (a b x₁ : K) (i j : Fin 3) :
    case1V a b x₁ (i, j) =
      match i, j with | 0, 2 => a - 1 | 1, 1 => x₁ | 2, 0 => b | _, _ => 0 := by rfl
/-- `case1V` vanishes outside total charge `2`. -/
theorem case1V_charge_ne_two [Ring K] (a b x₁ : K) {i j : Fin 3} (h : (i : ℕ) + j ≠ 2) :
    case1V a b x₁ (i, j) = 0 := by fin_cases i <;> fin_cases j <;> simp_all
/-- Trace of the `3 × 3` charge-2 block of `case1Params a b x₁ x₃`. -/
theorem trace_block13_case1 [Field K] (a b x₁ x₃ : K) :
    (block13 (case1Params a b x₁ x₃)).trace = a + (x₁ * x₃ + b) / b - x₁ * x₃ / (a * b) := by
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, block13_00, block13_11,
    block13_22, case1Params_a13, case1Params_a2, case1Params_d13]; ring
/-- Rank-1 factorization of `block13 (case1Params a b x₁ x₃) - 1` on the Yang–Baxter locus. -/
theorem block13_case1_sub_one_eq_vecMulVec [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    block13 (case1Params a b x₁ x₃) - 1 =
      Matrix.vecMulVec ![1, x₃ / b, -(a * b + x₁ * x₃) / (a * b ^ 2)] ![a - 1, x₁, b] := by
  rw [case1Poly_def] at hpoly; ext i j
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Fin.reduceEq, ite_true,
      ite_false, block13_00, block13_01, block13_02, block13_10, block13_11, block13_12,
      block13_20, block13_21, block13_22, case1Params_a13, case1Params_x1, case1Params_b13,
      case1Params_x2, case1Params_a2, case1Params_x3, case1Params_c13, case1Params_x4,
      case1Params_d13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    (apply eq_of_sub_eq_zero; field_simp [ha, hb]
     first | ring1 | (linear_combination (norm := skip) hpoly; ring1))
/-- Rank-1 factorization `case1Matrix a b x₁ x₃ - 1 = vecMulVec case1U case1V` on the
Yang–Baxter locus. -/
theorem case1Matrix_sub_one_eq_vecMulVec [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    case1Matrix a b x₁ x₃ - 1 = Matrix.vecMulVec (case1U a b x₁ x₃) (case1V a b x₁) := by
  have h13e (r c : Fin 3) : (block13 (case1Params a b x₁ x₃) - 1) r c =
      ![1, x₃ / b, -(a * b + x₁ * x₃) / (a * b ^ 2)] r * ![a - 1, x₁, b] c := by
    rw [block13_case1_sub_one_eq_vecMulVec ha hb hpoly, Matrix.vecMulVec_apply]
  have h00 := h13e 0 0; have h01 := h13e 0 1; have h02 := h13e 0 2
  have h10 := h13e 1 0; have h11 := h13e 1 1; have h12 := h13e 1 2
  have h20 := h13e 2 0; have h21 := h13e 2 1; have h22 := h13e 2 2
  simp only [Matrix.sub_apply, Matrix.one_apply, block13_00, block13_01, block13_02, block13_10,
    block13_11, block13_12, block13_20, block13_21, block13_22, Fin.reduceEq, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h00 h01 h02 h10 h11 h12 h20 h21 h22
  rw [case1Matrix_def]; ext ⟨i, j⟩ ⟨k, l⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
    simp only [Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, Matrix.vecMulVec_apply,
      AccParams.toMatrix_apply, case1U_apply, case1V_apply, Fin.reduceEq, and_self, and_false,
      false_and, ite_true, ite_false, case1Params_a1, case1Params_a12, case1Params_b12,
      case1Params_c12, case1Params_d12, case1Params_a23, case1Params_b23, case1Params_c23,
      case1Params_d23, case1Params_a3] <;>
    first
      | exact h00 | exact h01 | exact h02 | exact h10 | exact h11
      | exact h12 | exact h20 | exact h21 | exact h22 | ring
/-- Inner product `dotProduct (case1V a b x₁) (case1U a b x₁ x₃) = -(qParam b x₁ x₃ + 1)` on the
Yang–Baxter locus. -/
theorem dotProduct_case1V_case1U [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    dotProduct (case1V a b x₁) (case1U a b x₁ x₃) = -(qParam b x₁ x₃ + 1) := by
  rw [dotProduct, Fintype.sum_prod_type, qParam_eq_div_sq]
  simp only [Fin.sum_univ_three, case1V_apply, case1U_apply, mul_zero, add_zero, zero_add, mul_one]
  rw [case1Poly_def] at hpoly; apply eq_of_sub_eq_zero; field_simp [ha, hb]
  linear_combination hpoly
/-- Inner product `dotProduct case1V case1U = sParam * deltaParam` when `a, b, x₁, x₃ ≠ 0`. -/
theorem dotProduct_case1V_case1U_eq_mul_deltaParam [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    dotProduct (case1V a b x₁) (case1U a b x₁ x₃) = sParam b x₁ x₃ * deltaParam b x₁ x₃ := by
  rw [dotProduct_case1V_case1U ha hb hpoly, sParam_mul_deltaParam hb hx₁ hx₃]
private lemma vecMulVec_mul_vecMulVec {ι R : Type*} [Fintype ι] [CommSemiring R] (u v : ι → R) :
    Matrix.vecMulVec u v * Matrix.vecMulVec u v = (dotProduct v u) • Matrix.vecMulVec u v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma trace_vecMulVec {ι R : Type*} [Fintype ι] [CommSemiring R] (u v : ι → R) :
    (Matrix.vecMulVec u v).trace = dotProduct v u := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm]
/-- Trace of `case1Matrix a b x₁ x₃ - 1` on the Yang–Baxter locus. -/
theorem trace_case1Matrix_sub_one [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    (case1Matrix a b x₁ x₃ - 1).trace = -(qParam b x₁ x₃ + 1) := by
  rw [case1Matrix_sub_one_eq_vecMulVec ha hb hpoly, trace_vecMulVec,
    dotProduct_case1V_case1U ha hb hpoly]
/-- Trace `8 - qParam b x₁ x₃` of `case1Matrix a b x₁ x₃` on the Yang–Baxter locus. -/
theorem trace_case1Matrix [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    (case1Matrix a b x₁ x₃).trace = 8 - qParam b x₁ x₃ := by
  have h := trace_case1Matrix_sub_one ha hb hpoly
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin] at h
  norm_num at h; linear_combination h
/-- Quasi-idempotent square relation `(M - 1)² = -(qParam + 1) • (M - 1)` for `case1Matrix`. -/
theorem case1Matrix_sub_one_mul_self [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    (case1Matrix a b x₁ x₃ - 1) * (case1Matrix a b x₁ x₃ - 1) =
      (-(qParam b x₁ x₃ + 1)) • (case1Matrix a b x₁ x₃ - 1) := by
  rw [case1Matrix_sub_one_eq_vecMulVec ha hb hpoly, vecMulVec_mul_vecMulVec,
    dotProduct_case1V_case1U ha hb hpoly]
/-- Lusztig Hecke quadratic relation `(M - 1) * (M + qParam • 1) = 0` for `case1Matrix`. -/
theorem hecke_quadratic_case1 [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    (case1Matrix a b x₁ x₃ - 1) * (case1Matrix a b x₁ x₃ + qParam b x₁ x₃ • 1) = 0 := by
  have hsq := case1Matrix_sub_one_mul_self ha hb hpoly
  have hsplit : case1Matrix a b x₁ x₃ + qParam b x₁ x₃ • 1 =
      (case1Matrix a b x₁ x₃ - 1) + (qParam b x₁ x₃ + 1) • (1 : Matrix _ _ K) := by
    ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsplit, mul_add, mul_smul_comm, mul_one, hsq, neg_smul, neg_add_cancel]
/-- Rescaled Temperley–Lieb generator `E = sParam⁻¹ • (case1Matrix - 1)` on `Fin 3 × Fin 3`. -/
def case1EGen [Field K] (a b x₁ x₃ : K) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K :=
  (sParam b x₁ x₃)⁻¹ • (case1Matrix a b x₁ x₃ - 1)
/-- Definitional expansion of `case1EGen`. -/
theorem case1EGen_def [Field K] (a b x₁ x₃ : K) :
    case1EGen a b x₁ x₃ = (sParam b x₁ x₃)⁻¹ • (case1Matrix a b x₁ x₃ - 1) := by rfl
/-- Entrywise evaluation of `case1EGen`. -/
@[simp] theorem case1EGen_apply [Field K] (a b x₁ x₃ : K) (p q : Fin 3 × Fin 3) :
    case1EGen a b x₁ x₃ p q =
      (sParam b x₁ x₃)⁻¹ * (case1Matrix a b x₁ x₃ p q - (1 : Matrix _ _ K) p q) := by rfl
/-- Rank-1 factorization `case1EGen = sParam⁻¹ • vecMulVec case1U case1V` on the Yang–Baxter
locus. -/
theorem case1EGen_eq_smul_vecMulVec [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    case1EGen a b x₁ x₃ =
      (sParam b x₁ x₃)⁻¹ • Matrix.vecMulVec (case1U a b x₁ x₃) (case1V a b x₁) := by
  rw [case1EGen_def, case1Matrix_sub_one_eq_vecMulVec ha hb hpoly]
/-- Entrywise rank-1 product formula for `case1EGen` on the Yang–Baxter locus. -/
theorem case1EGen_apply_eq_mul [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) (p q : Fin 3 × Fin 3) :
    case1EGen a b x₁ x₃ p q =
      (sParam b x₁ x₃)⁻¹ * (case1U a b x₁ x₃ p * case1V a b x₁ q) := by
  rw [case1EGen_eq_smul_vecMulVec ha hb hpoly, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
/-- Temperley–Lieb loop relation `E * E = deltaParam • E` for `case1EGen`. -/
theorem case1EGen_mul_self [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    case1EGen a b x₁ x₃ * case1EGen a b x₁ x₃ = deltaParam b x₁ x₃ • case1EGen a b x₁ x₃ := by
  have hs := sParam_ne_zero hb hx₁ hx₃
  rw [case1EGen_def, smul_mul_smul_comm, case1Matrix_sub_one_mul_self ha hb hpoly,
    ← sParam_mul_deltaParam hb hx₁ hx₃, smul_smul, smul_smul]
  congr 1; field_simp [hs]
/-- Trace of `case1EGen` equals `deltaParam b x₁ x₃`. -/
theorem trace_case1EGen [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    (case1EGen a b x₁ x₃).trace = deltaParam b x₁ x₃ := by
  have hs := sParam_ne_zero hb hx₁ hx₃
  rw [case1EGen_def, Matrix.trace_smul, trace_case1Matrix_sub_one ha hb hpoly,
    ← sParam_mul_deltaParam hb hx₁ hx₃, smul_eq_mul, inv_mul_cancel_left₀ hs]
/-- `case1EGen` preserves additive charge. -/
theorem isACC_case1EGen [Field K] (a b x₁ x₃ : K) : IsACC (case1EGen a b x₁ x₃) := by
  rw [isACC_iff]; intro i j k l hne
  have hM := (isACC_iff _).mp (isACC_case1Matrix a b x₁ x₃) i j k l hne
  have h1 : (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (i, j) (k, l) = 0 := by
    rw [Matrix.one_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hne rfl).elim
  rw [case1EGen_apply, hM, h1, sub_zero, mul_zero]
end GenericSpectrum

/-! ### Section 4.2a: Nearest-Neighbor Tensor Action `tensorAct` and Strand-Tower Laws -/

section TensorAct
variable {K : Type*}

/-- Nearest-neighbor operator on `(Fin n → Fin 3)` applying `M` to coordinates `i` and `i + 1`
and the identity on all remaining tensor factors. -/
def tensorAct [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (n : ℕ) (i : Fin (n - 1)) : Matrix (Fin n → Fin 3) (Fin n → Fin 3) K :=
  Matrix.of fun f g ↦
    if ∀ k : Fin n, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → f k = g k then
      M (f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩) (g ⟨i.1, by omega⟩, g ⟨i.1 + 1, by omega⟩)
    else 0
/-- Definitional expansion of `tensorAct`. -/
theorem tensorAct_def [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (n : ℕ) (i : Fin (n - 1)) :
    tensorAct M n i = Matrix.of fun f g ↦
      if ∀ k : Fin n, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → f k = g k then
        M (f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩) (g ⟨i.1, by omega⟩, g ⟨i.1 + 1, by omega⟩)
      else 0 := by rfl
/-- Entrywise evaluation of `tensorAct`. -/
@[simp] theorem tensorAct_apply [Zero K] (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K)
    (n : ℕ) (i : Fin (n - 1)) (f g : Fin n → Fin 3) :
    tensorAct M n i f g =
      if ∀ k : Fin n, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → f k = g k then
        M (f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩) (g ⟨i.1, by omega⟩, g ⟨i.1 + 1, by omega⟩)
      else 0 := by rfl
/-- `tensorAct` maps the zero matrix to `0`. -/
@[simp] theorem tensorAct_zero [Zero K] (n : ℕ) (i : Fin (n - 1)) :
    tensorAct (0 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) n i = 0 := by ext f g; simp
/-- `tensorAct` maps the identity matrix to `1`. -/
@[simp] theorem tensorAct_one [Zero K] [One K] (n : ℕ) (i : Fin (n - 1)) :
    tensorAct (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) n i = 1 := by
  ext f g; simp only [tensorAct_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hfg : f = g
  · subst hfg; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hfg h).elim]; split_ifs with hrest hpair
    · exfalso; apply hfg; funext k
      by_cases hk0 : k.1 = i.1
      · exact (congrArg f (Fin.ext hk0)).trans (hpair.1.trans (congrArg g (Fin.ext hk0.symm)))
      · by_cases hk1 : k.1 = i.1 + 1
        · exact (congrArg f (Fin.ext hk1)).trans (hpair.2.trans (congrArg g (Fin.ext hk1.symm)))
        · exact hrest k hk0 hk1
    all_goals rfl
/-- `tensorAct` preserves matrix addition. -/
@[simp] theorem tensorAct_add [AddZeroClass K]
    (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ) (i : Fin (n - 1)) :
    tensorAct (A + B) n i = tensorAct A n i + tensorAct B n i := by
  ext f g; simp only [tensorAct_apply, Matrix.add_apply]; split_ifs <;> simp
/-- `tensorAct` preserves matrix negation. -/
@[simp] theorem tensorAct_neg [SubtractionMonoid K]
    (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ) (i : Fin (n - 1)) :
    tensorAct (-A) n i = -tensorAct A n i := by
  ext f g; simp only [tensorAct_apply, Matrix.neg_apply]; split_ifs <;> simp
/-- `tensorAct` preserves matrix subtraction. -/
@[simp] theorem tensorAct_sub [SubtractionMonoid K]
    (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ) (i : Fin (n - 1)) :
    tensorAct (A - B) n i = tensorAct A n i - tensorAct B n i := by
  ext f g; simp only [tensorAct_apply, Matrix.sub_apply]; split_ifs <;> simp
/-- `tensorAct` commutes with scalar multiplication. -/
@[simp] theorem tensorAct_smul [Semiring K] (c : K)
    (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ) (i : Fin (n - 1)) :
    tensorAct (c • A) n i = c • tensorAct A n i := by
  ext f g; simp only [tensorAct_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
/-- `tensorAct` commutes with matrix transposition. -/
@[simp] theorem tensorAct_transpose [Zero K]
    (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ) (i : Fin (n - 1)) :
    tensorAct Aᵀ n i = (tensorAct A n i)ᵀ := by
  ext f g; simp only [tensorAct_apply, Matrix.transpose_apply]
  have hiff : (∀ k : Fin n, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → f k = g k) ↔
      (∀ k : Fin n, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → g k = f k) :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ eq_comm
  split_ifs <;> tauto
private def pairSplitEquiv {n : ℕ} (i : Fin (n - 1)) :
    (Fin n → Fin 3) ≃ (Fin 3 × Fin 3) × ({k : Fin n // k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1} → Fin 3) where
  toFun f := ((f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩), fun k ↦ f k.1)
  invFun p k := if hk0 : k.1 = i.1 then p.1.1
    else if hk1 : k.1 = i.1 + 1 then p.1.2 else p.2 ⟨k, hk0, hk1⟩
  left_inv f := funext fun k ↦ by
    dsimp; split_ifs with hk0 hk1
    · exact congrArg f (Fin.ext hk0.symm)
    · exact congrArg f (Fin.ext hk1.symm)
    · rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Prod.ext (by simp) (by simp))
    (funext fun x ↦ by dsimp; rw [dite_eq_right x.2.1, dite_eq_right x.2.2])
private lemma tensorAct_pairSplit_symm [Zero K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ) (i : Fin (n - 1))
    (p q : (Fin 3 × Fin 3) × ({k : Fin n // k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1} → Fin 3)) :
    tensorAct M n i ((pairSplitEquiv i).symm p) ((pairSplitEquiv i).symm q) =
      if p.2 = q.2 then M p.1 q.1 else 0 := by
  have h1 := (pairSplitEquiv i).apply_symm_apply p
  have h2 := (pairSplitEquiv i).apply_symm_apply q
  have h1a : (pairSplitEquiv i).symm p ⟨i.1, by omega⟩ = p.1.1 := congrArg (·.1.1) h1
  have h1b : (pairSplitEquiv i).symm p ⟨i.1 + 1, by omega⟩ = p.1.2 := congrArg (·.1.2) h1
  have h2a : (pairSplitEquiv i).symm q ⟨i.1, by omega⟩ = q.1.1 := congrArg (·.1.1) h2
  have h2b : (pairSplitEquiv i).symm q ⟨i.1 + 1, by omega⟩ = q.1.2 := congrArg (·.1.2) h2
  rw [tensorAct_apply, h1a, h1b, h2a, h2b]
  have hiff : (∀ k : Fin n, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 →
      (pairSplitEquiv i).symm p k = (pairSplitEquiv i).symm q k) ↔ p.2 = q.2 :=
    ⟨fun h ↦ funext fun ⟨k, hk0, hk1⟩ ↦ (congrFun (congrArg Prod.snd h1) ⟨k, hk0, hk1⟩).symm.trans
      ((h k hk0 hk1).trans (congrFun (congrArg Prod.snd h2) ⟨k, hk0, hk1⟩)),
     fun h k hk0 hk1 ↦ (congrFun (congrArg Prod.snd h1) ⟨k, hk0, hk1⟩).trans
      ((congrFun h ⟨k, hk0, hk1⟩).trans (congrFun (congrArg Prod.snd h2) ⟨k, hk0, hk1⟩).symm)⟩
  by_cases hpq : p.2 = q.2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hpq)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hpq).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hpq (hiff.mp h)).elim,
      ite_eq_right_iff.mpr fun h ↦ (hpq h).elim]
private lemma blockLift_mul {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Semiring R] (A B : Matrix α α R) :
    (Matrix.of fun (p q : α × β) ↦ if p.2 = q.2 then (A * B) p.1 q.1 else 0) =
      (Matrix.of fun (p q : α × β) ↦ if p.2 = q.2 then A p.1 q.1 else 0) *
        (Matrix.of fun (p q : α × β) ↦ if p.2 = q.2 then B p.1 q.1 else 0) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hb : b₁ = b₂
  · subst hb; simp only [ite_true, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_eq_single b₁
      (fun _ _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  · simp only [hb, ite_false]; symm
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : b₁ = y <;> simp_all
private lemma reindex_mul_ {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Semiring R]
    (e : ι₁ ≃ ι₂) (A B : Matrix ι₁ ι₁ R) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp (fun k ↦ A (e.symm i) k * B k (e.symm j))).symm
/-- `tensorAct` is multiplicative: `tensorAct (A * B) n i = tensorAct A n i * tensorAct B n i`. -/
@[simp] theorem tensorAct_mul [Semiring K]
    (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ) (i : Fin (n - 1)) :
    tensorAct (A * B) n i = tensorAct A n i * tensorAct B n i := by
  have heq (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
      tensorAct M n i =
        (Matrix.of fun p q ↦ if p.2 = q.2 then M p.1 q.1 else 0).reindex
          (pairSplitEquiv i).symm (pairSplitEquiv i).symm := by
    ext f g; rw [← (pairSplitEquiv i).symm_apply_apply f, ← (pairSplitEquiv i).symm_apply_apply g,
      tensorAct_pairSplit_symm]
    simp
  rw [heq (A * B), heq A, heq B, blockLift_mul, reindex_mul_]
/-- Trace formula `(tensorAct M n i).trace = 3 ^ (n - 2) * M.trace`. -/
theorem trace_tensorAct [Semiring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ) (i : Fin (n - 1)) :
    (tensorAct M n i).trace = 3 ^ (n - 2) * M.trace := by
  change (∑ f : Fin n → Fin 3, tensorAct M n i f f) = 3 ^ (n - 2) * (∑ p : Fin 3 × Fin 3, M p p)
  rw [← (pairSplitEquiv i).symm.sum_comp]
  simp only [tensorAct_pairSplit_symm, ite_true, Fintype.sum_prod_type_right, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; congr 1
  have hfilt : Fintype.card {k : Fin n // k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1} =
      ((Finset.univ.erase (⟨i.1 + 1, by omega⟩ : Fin n)).erase ⟨i.1, by omega⟩).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, by simp [Fin.ext_iff, x.2.1, x.2.2]⟩,
      fun x ↦ ⟨x.1, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hx := x.2; simp only [Finset.mem_erase, Finset.mem_univ, and_true,
      ne_eq, Fin.ext_iff] at hx; exact hx
  have hcard : Fintype.card {k : Fin n // k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1} = n - 2 := by
    rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]; omega
  rw [Fintype.card_fun, Fintype.card_fin, hcard, Nat.cast_pow, Nat.cast_ofNat]
/-- Unit in `Matrix (Fin n → Fin 3) (Fin n → Fin 3) K` lifted from an invertible `M`. -/
noncomputable def tensorActUnit [Semiring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (hU : IsUnit M)
    (n : ℕ) (i : Fin (n - 1)) : (Matrix (Fin n → Fin 3) (Fin n → Fin 3) K)ˣ where
  val := tensorAct M n i; inv := tensorAct (↑hU.unit⁻¹) n i
  val_inv := by rw [← tensorAct_mul, hU.mul_val_inv, tensorAct_one]
  inv_val := by rw [← tensorAct_mul, hU.val_inv_mul, tensorAct_one]
/-- Underlying matrix of `tensorActUnit`. -/
@[simp] theorem val_tensorActUnit [Semiring K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (hU : IsUnit M)
    (n : ℕ) (i : Fin (n - 1)) :
    ((tensorActUnit M hU n i : (Matrix _ _ K)ˣ) : Matrix _ _ K) = tensorAct M n i := by rfl
/-- `tensorAct M n i` is invertible whenever `M` is invertible. -/
theorem isUnit_tensorAct [Semiring K] {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hU : IsUnit M) (n : ℕ) (i : Fin (n - 1)) : IsUnit (tensorAct M n i) :=
  (tensorActUnit M hU n i).isUnit
private lemma tensorAct_mul_distant [CommSemiring K]
    (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ)
    {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j) :
    tensorAct A n i * tensorAct B n j = tensorAct B n j * tensorAct A n i := by
  ext f g; rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hfg : ∀ k : Fin n,
      k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → k.1 ≠ j.1 → k.1 ≠ j.1 + 1 → f k = g k
  · let h₁ : Fin n → Fin 3 := fun k ↦ if k.1 = i.1 ∨ k.1 = i.1 + 1 then g k else f k
    let h₂ : Fin n → Fin 3 := fun k ↦ if k.1 = j.1 ∨ k.1 = j.1 + 1 then g k else f k
    rw [Finset.sum_eq_single h₁, Finset.sum_eq_single h₂]
    · have h1i : ∀ k : Fin n, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → f k = h₁ k :=
        fun k hk0 hk1 ↦ by simp [h₁, hk0, hk1]
      have h1j : ∀ k : Fin n, k.1 ≠ j.1 → k.1 ≠ j.1 + 1 → h₁ k = g k := fun k hk0 hk1 ↦ by
        by_cases hi : k.1 = i.1 ∨ k.1 = i.1 + 1
        · simp [h₁, hi]
        · push Not at hi; simp [h₁, hi.1, hi.2, hfg k hi.1 hi.2 hk0 hk1]
      have h2j : ∀ k : Fin n, k.1 ≠ j.1 → k.1 ≠ j.1 + 1 → f k = h₂ k :=
        fun k hk0 hk1 ↦ by simp [h₂, hk0, hk1]
      have h2i : ∀ k : Fin n, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → h₂ k = g k := fun k hk0 hk1 ↦ by
        by_cases hj : k.1 = j.1 ∨ k.1 = j.1 + 1
        · simp [h₂, hj]
        · push Not at hj; simp [h₂, hj.1, hj.2, hfg k hk0 hk1 hj.1 hj.2]
      simp only [tensorAct_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1i).elim, ite_eq_left_iff.mpr fun h ↦ (h h1j).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h2j).elim, ite_eq_left_iff.mpr fun h ↦ (h h2i).elim]
      simp [h₁, h₂, show i.1 ≠ j.1 by omega, show i.1 ≠ j.1 + 1 by omega,
        show i.1 + 1 ≠ j.1 by omega, show j.1 ≠ i.1 by omega, show j.1 + 1 ≠ i.1 by omega,
        show j.1 ≠ i.1 + 1 by omega, mul_comm]
    · intro h _ hne; simp only [tensorAct_apply]; split_ifs with hL hR
      · exfalso; apply hne; funext k
        by_cases hk : k.1 = j.1 ∨ k.1 = j.1 + 1
        · rcases hk with hk | hk <;> simp [h₂, hk, ← hR k (by omega) (by omega)]
        · push Not at hk; simp [h₂, hk.1, hk.2, hL k hk.1 hk.2]
      all_goals simp
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro h _ hne; simp only [tensorAct_apply]; split_ifs with hL hR
      · exfalso; apply hne; funext k
        by_cases hk : k.1 = i.1 ∨ k.1 = i.1 + 1
        · rcases hk with hk | hk <;> simp [h₁, hk, ← hR k (by omega) (by omega)]
        · push Not at hk; simp [h₁, hk.1, hk.2, hL k hk.1 hk.2]
      all_goals simp
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · push Not at hfg; rcases hfg with ⟨k, hk1, hk2, hk3, hk4, hne⟩
    have hL0 : ∑ x : Fin n → Fin 3, tensorAct A n i f x * tensorAct B n j x g = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        simp only [tensorAct_apply]; split_ifs with hA hB
        · exact (hne ((hA k hk1 hk2).trans (hB k hk3 hk4))).elim
        all_goals simp
    have hR0 : ∑ x : Fin n → Fin 3, tensorAct B n j f x * tensorAct A n i x g = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        simp only [tensorAct_apply]; split_ifs with hB hA
        · exact (hne ((hB k hk3 hk4).trans (hA k hk1 hk2))).elim
        all_goals simp
    rw [hL0, hR0]
/-- Distant nearest-neighbor operators `tensorAct A n i` and `tensorAct B n j` commute whenever
`|i - j| ≥ 2`. -/
theorem commute_tensorAct [CommSemiring K]
    (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (n : ℕ)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (tensorAct A n i) (tensorAct B n j) := by
  rw [commute_iff_eq]
  exact h.elim (tensorAct_mul_distant A B n) fun hji ↦ (tensorAct_mul_distant B A n hji).symm
private def tripleSplitEquiv {n m : ℕ} (hm : m + 2 < n) :
    (Fin n → Fin 3) ≃
      (Fin 3 × Fin 3 × Fin 3) ×
        ({k : Fin n // k.1 ≠ m ∧ k.1 ≠ m + 1 ∧ k.1 ≠ m + 2} → Fin 3) where
  toFun f := ((f ⟨m, by omega⟩, f ⟨m + 1, by omega⟩, f ⟨m + 2, by omega⟩), fun k ↦ f k.1)
  invFun p k := if h0 : k.1 = m then p.1.1 else if h1 : k.1 = m + 1 then p.1.2.1
    else if h2 : k.1 = m + 2 then p.1.2.2 else p.2 ⟨k, h0, h1, h2⟩
  left_inv f := funext fun k ↦ by
    dsimp; split_ifs with h0 h1 h2
    · exact congrArg f (Fin.ext h0.symm)
    · exact congrArg f (Fin.ext h1.symm)
    · exact congrArg f (Fin.ext h2.symm)
    · rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦
    Prod.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
      (funext fun x ↦ by dsimp; rw [dite_eq_right x.2.1, dite_eq_right x.2.2.1,
        dite_eq_right x.2.2.2])
private def liftTriple [Zero K] {n m : ℕ} (hm : m + 2 < n)
    (X : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K) :
    Matrix (Fin n → Fin 3) (Fin n → Fin 3) K :=
  (Matrix.of fun p q ↦ if p.2 = q.2 then X p.1 q.1 else 0).reindex
    (tripleSplitEquiv hm).symm (tripleSplitEquiv hm).symm
private lemma liftTriple_zero [Zero K] {n m : ℕ} (hm : m + 2 < n) :
    liftTriple hm (0 : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K) = 0 := by
  ext f g; simp [liftTriple]
private lemma liftTriple_one [Zero K] [One K] {n m : ℕ} (hm : m + 2 < n) :
    liftTriple hm (1 : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K) = 1 := by
  ext f g; simp only [liftTriple, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hfg : f = g
  · subst hfg; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hfg h).elim]; split_ifs with hr h1
    · exact (hfg ((tripleSplitEquiv hm).injective (Prod.ext h1 hr))).elim
    all_goals rfl
private lemma liftTriple_add [AddZeroClass K] {n m : ℕ} (hm : m + 2 < n)
    (X Y : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K) :
    liftTriple hm (X + Y) = liftTriple hm X + liftTriple hm Y := by
  ext f g; simp only [liftTriple, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
private lemma liftTriple_sub [SubtractionMonoid K] {n m : ℕ} (hm : m + 2 < n)
    (X Y : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K) :
    liftTriple hm (X - Y) = liftTriple hm X - liftTriple hm Y := by
  ext f g; simp only [liftTriple, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp
private lemma liftTriple_mul [Semiring K] {n m : ℕ} (hm : m + 2 < n)
    (X Y : Matrix (Fin 3 × Fin 3 × Fin 3) (Fin 3 × Fin 3 × Fin 3) K) :
    liftTriple hm (X * Y) = liftTriple hm X * liftTriple hm Y := by
  simp only [liftTriple, blockLift_mul X Y, reindex_mul_]
private lemma liftTriple_R1 [Zero K] {n m : ℕ} (hm : m + 2 < n)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    liftTriple hm (R1 M) = tensorAct M n ⟨m, by omega⟩ := by
  ext f g; simp only [liftTriple, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.of_apply, tripleSplitEquiv, Equiv.coe_fn_mk, R1_apply, tensorAct_apply]
  have hiff : ((fun k : {k : Fin n // k.1 ≠ m ∧ k.1 ≠ m + 1 ∧ k.1 ≠ m + 2} ↦ f k.1) =
        (fun k ↦ g k.1) ∧ f ⟨m + 2, by omega⟩ = g ⟨m + 2, by omega⟩) ↔
      (∀ k : Fin n, k.1 ≠ m → k.1 ≠ m + 1 → f k = g k) := by
    refine ⟨fun ⟨hr, hm2⟩ k hk0 hk1 ↦ ?_, fun h ↦
      ⟨funext fun k ↦ h k.1 k.2.1 k.2.2.1,
        h ⟨m + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩⟩
    by_cases hk2 : k.1 = m + 2
    · exact (congrArg f (Fin.ext hk2)).trans (hm2.trans (congrArg g (Fin.ext hk2.symm)))
    · exact congrFun hr ⟨k, hk0, hk1, hk2⟩
  by_cases hfg : ∀ k : Fin n, k.1 ≠ m → k.1 ≠ m + 1 → f k = g k
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hfg).elim]; rcases hiff.mpr hfg with ⟨h1, h2⟩; simp [h1, h2]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hfg h).elim]; split_ifs with h1 h2
    · exact (hfg (hiff.mp ⟨h1, h2⟩)).elim
    all_goals rfl
private lemma liftTriple_R2 [Zero K] {n m : ℕ} (hm : m + 2 < n)
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) :
    liftTriple hm (R2 M) = tensorAct M n ⟨m + 1, by omega⟩ := by
  ext f g; simp only [liftTriple, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.of_apply, tripleSplitEquiv, Equiv.coe_fn_mk, R2_apply, tensorAct_apply]
  have hiff : ((fun k : {k : Fin n // k.1 ≠ m ∧ k.1 ≠ m + 1 ∧ k.1 ≠ m + 2} ↦ f k.1) =
        (fun k ↦ g k.1) ∧ f ⟨m, by omega⟩ = g ⟨m, by omega⟩) ↔
      (∀ k : Fin n, k.1 ≠ m + 1 → k.1 ≠ m + 1 + 1 → f k = g k) := by
    refine ⟨fun ⟨hr, hm0⟩ k hk1 hk2 ↦ ?_, fun h ↦
      ⟨funext fun k ↦ h k.1 k.2.2.1 k.2.2.2,
        h ⟨m, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩⟩
    by_cases hk0 : k.1 = m
    · exact (congrArg f (Fin.ext hk0)).trans (hm0.trans (congrArg g (Fin.ext hk0.symm)))
    · exact congrFun hr ⟨k, hk0, hk1, hk2⟩
  by_cases hfg : ∀ k : Fin n, k.1 ≠ m + 1 → k.1 ≠ m + 1 + 1 → f k = g k
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hfg).elim]; rcases hiff.mpr hfg with ⟨h1, h2⟩; simp [h1, h2]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hfg h).elim]; split_ifs with h1 h2
    · exact (hfg (hiff.mp ⟨h1, h2⟩)).elim
    all_goals rfl
/-- Adjacent nearest-neighbor operators satisfy the braid relation whenever `braidAnomaly M = 0`. -/
theorem tensorAct_braid [Ring K]
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K} (hYB : braidAnomaly M = 0)
    (n : ℕ) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    tensorAct M n i * tensorAct M n j * tensorAct M n i =
      tensorAct M n j * tensorAct M n i * tensorAct M n j := by
  have h3 := (braidAnomaly_eq_zero_iff M).mp hYB
  rcases h with hij | hji
  · have hm : i.1 + 2 < n := by omega
    rw [← liftTriple_R1 hm M, show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hij.symm,
      ← liftTriple_R2 hm M, ← liftTriple_mul, ← liftTriple_mul, h3, liftTriple_mul, liftTriple_mul]
  · have hm : j.1 + 2 < n := by omega
    rw [← liftTriple_R1 hm M, show i = ⟨j.1 + 1, by omega⟩ from Fin.ext hji.symm,
      ← liftTriple_R2 hm M, ← liftTriple_mul, ← liftTriple_mul, ← h3, liftTriple_mul,
      liftTriple_mul]
/-- Canonical braid group representation associated to any invertible Yang–Baxter matrix `M`. -/
noncomputable def tensorBraidRep [CommRing K]
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hU : IsUnit M) (hYB : braidAnomaly M = 0) (n : ℕ) :
    TauCeti.BraidGroup n →* (Matrix (Fin n → Fin 3) (Fin n → Fin 3) K)ˣ :=
  TauCeti.BraidGroup.lift (fun i ↦ tensorActUnit M hU n i)
    (fun {i j} h ↦ Units.ext (by
      simpa [Units.val_mul, val_tensorActUnit] using (commute_tensorAct M M n h).eq))
    (fun {i j} h ↦ Units.ext (by
      simpa [Units.val_mul, val_tensorActUnit] using tensorAct_braid hYB n h))
/-- Definitional expansion of `tensorBraidRep`. -/
theorem tensorBraidRep_def [CommRing K]
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hU : IsUnit M) (hYB : braidAnomaly M = 0) (n : ℕ) :
    tensorBraidRep hU hYB n =
      TauCeti.BraidGroup.lift (fun i ↦ tensorActUnit M hU n i)
        (fun {i j} h ↦ Units.ext (by
          simpa [Units.val_mul, val_tensorActUnit] using (commute_tensorAct M M n h).eq))
        (fun {i j} h ↦ Units.ext (by
          simpa [Units.val_mul, val_tensorActUnit] using tensorAct_braid hYB n h)) := by rfl
/-- Evaluation of `tensorBraidRep` on an Artin generator `BraidGroup.sigma i`. -/
@[simp] theorem val_tensorBraidRep_sigma [CommRing K]
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K}
    (hU : IsUnit M) (hYB : braidAnomaly M = 0) (n : ℕ) (i : Fin (n - 1)) :
    ((tensorBraidRep hU hYB n (TauCeti.BraidGroup.sigma i) : (Matrix _ _ K)ˣ) : Matrix _ _ K) =
      tensorAct M n i := by simp [tensorBraidRep]
/-- Equivalence splitting `Fin (m + 2) → Fin 3` into its prefix `Fin m → Fin 3` and final pair
`Fin 3 × Fin 3` via iterated `Fin.snoc`. -/
def snocSnocEquiv (m : ℕ) :
    ((Fin m → Fin 3) × (Fin 3 × Fin 3)) ≃ (Fin (m + 2) → Fin 3) where
  toFun p := Fin.snoc (Fin.snoc p.1 p.2.1) p.2.2
  invFun f := (fun k ↦ f k.castSucc.castSucc, (f (Fin.last m).castSucc, f (Fin.last (m + 1))))
  left_inv := by rintro ⟨f, a, b⟩; refine Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ ?_) <;> simp
  right_inv f := by
    funext k; refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k <;> simp
/-- Forward evaluation of `snocSnocEquiv`. -/
@[simp] theorem snocSnocEquiv_apply (m : ℕ) (f : Fin m → Fin 3) (a b : Fin 3) :
    snocSnocEquiv m (f, (a, b)) = Fin.snoc (Fin.snoc f a) b := by rfl
/-- Inverse evaluation of `snocSnocEquiv`. -/
@[simp] theorem snocSnocEquiv_symm_apply (m : ℕ) (f : Fin (m + 2) → Fin 3) :
    (snocSnocEquiv m).symm f =
      (fun k ↦ f k.castSucc.castSucc, (f (Fin.last m).castSucc, f (Fin.last (m + 1)))) := by rfl
/-- Strand-inclusion compatibility of `tensorAct` on `Fin.snoc`: an earlier generator
`i.castSucc` acts on the prefix `Fin (m + 1) → Fin 3` and fixes the last coordinate. -/
theorem tensorAct_castSucc_snoc [Zero K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (m : ℕ) (i : Fin m)
    (f₁ f₂ : Fin (m + 1) → Fin 3) (c₁ c₂ : Fin 3) :
    tensorAct M (m + 2) i.castSucc (Fin.snoc f₁ c₁) (Fin.snoc f₂ c₂) =
      if c₁ = c₂ then tensorAct M (m + 1) ⟨i.1, by omega⟩ f₁ f₂ else 0 := by
  simp only [tensorAct_apply, Fin.val_castSucc]
  have hi0 : (⟨i.1, by omega⟩ : Fin (m + 2)) = (⟨i.1, by omega⟩ : Fin (m + 1)).castSucc := rfl
  have hi1 : (⟨i.1 + 1, by omega⟩ : Fin (m + 2)) =
      (⟨i.1 + 1, by omega⟩ : Fin (m + 1)).castSucc := rfl
  rw [hi0, hi1, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [ite_true]
    have hiff : (∀ k : Fin (m + 2), k.1 ≠ i.1 → k.1 ≠ i.1 + 1 →
          Fin.snoc (α := fun _ ↦ Fin 3) f₁ c₁ k =
            Fin.snoc (α := fun _ ↦ Fin 3) f₂ c₁ k) ↔
        (∀ k : Fin (m + 1), k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → f₁ k = f₂ k) := by
      constructor
      · intro h k hk0 hk1; simpa using h k.castSucc hk0 hk1
      · intro h k hk0 hk1; by_cases hlast : k = Fin.last (m + 1)
        · subst hlast; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast; simpa using h j hk0 hk1
    by_cases hL : ∀ k : Fin (m + 2), k.1 ≠ i.1 → k.1 ≠ i.1 + 1 →
        Fin.snoc (α := fun _ ↦ Fin 3) f₁ c₁ k = Fin.snoc (α := fun _ ↦ Fin 3) f₂ c₁ k
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hL).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp hL)).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hL h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hL (hiff.mpr h)).elim]
  · simp only [hc, ite_false, ite_eq_right_iff]
    intro h; have hlast := h (Fin.last (m + 1)) (by simp; omega) (by simp; omega)
    simp only [Fin.snoc_last] at hlast; exact (hc hlast).elim
/-- Action of the final generator `Fin.last m` on `Fin.snoc (Fin.snoc f a) b`: it acts as `M` on
the last two tensor factors `(a, b)` and as the identity on the prefix `f : Fin m → Fin 3`. -/
theorem tensorAct_last_snoc_snoc [Zero K]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) (m : ℕ)
    (f₁ f₂ : Fin m → Fin 3) (a₁ b₁ a₂ b₂ : Fin 3) :
    tensorAct M (m + 2) (Fin.last m)
        (Fin.snoc (Fin.snoc f₁ a₁) b₁) (Fin.snoc (Fin.snoc f₂ a₂) b₂) =
      if f₁ = f₂ then M (a₁, b₁) (a₂, b₂) else 0 := by
  simp only [tensorAct_apply, Fin.val_last]
  have hm0 : (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := rfl
  have hm1 : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
  rw [hm0, hm1, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.snoc_last]
  have hiff : (∀ k : Fin (m + 2), k.1 ≠ m → k.1 ≠ m + 1 →
        Fin.snoc (α := fun _ ↦ Fin 3) (Fin.snoc (α := fun _ ↦ Fin 3) f₁ a₁) b₁ k =
          Fin.snoc (α := fun _ ↦ Fin 3) (Fin.snoc (α := fun _ ↦ Fin 3) f₂ a₂) b₂ k) ↔
      f₁ = f₂ := by
    refine ⟨fun h ↦ funext fun k ↦ ?_, ?_⟩
    · simpa using h k.castSucc.castSucc (by simp; omega) (by simp; omega)
    · rintro rfl k hk0 hk1; have hlt : k.1 < m := by omega
      have hk : k = (⟨k.1, hlt⟩ : Fin m).castSucc.castSucc := Fin.ext rfl
      rw [hk, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  by_cases hL : ∀ k : Fin (m + 2), k.1 ≠ m → k.1 ≠ m + 1 →
      Fin.snoc (α := fun _ ↦ Fin 3) (Fin.snoc (α := fun _ ↦ Fin 3) f₁ a₁) b₁ k =
        Fin.snoc (α := fun _ ↦ Fin 3) (Fin.snoc (α := fun _ ↦ Fin 3) f₂ a₂) b₂ k
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hL).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp hL)).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hL h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hL (hiff.mpr h)).elim]
end TensorAct

/-! ### Section 4.2b: Rank-1 Collapse, Jones Relator Vanishing, and Hecke / TL Representations -/

section GenericHeckeAndTL
variable {K : Type*}

private lemma sum_if_const_ {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : Prop) [Decidable p] (f : α → M) :
    (∑ x : α, if p then f x else 0) = if p then ∑ x : α, f x else 0 := by split_ifs <;> simp
private lemma R1_vecMulVec_triple {R : Type*} [CommRing R] (u v : Fin 3 × Fin 3 → R) :
    R1 (Matrix.vecMulVec u v) * R2 (Matrix.vecMulVec u v) * R1 (Matrix.vecMulVec u v) =
      Matrix.of fun p q ↦ u (p.1, p.2.1) * v (q.1, q.2.1) *
        (∑ b₁ : Fin 3, ∑ b₂ : Fin 3, ∑ a₂ : Fin 3,
          v (b₁, a₂) * u (a₂, p.2.2) * v (b₂, q.2.2) * u (b₁, b₂)) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Fintype.sum_prod_type, R1_apply, R2_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_if_const_, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma R2_vecMulVec_triple {R : Type*} [CommRing R] (u v : Fin 3 × Fin 3 → R) :
    R2 (Matrix.vecMulVec u v) * R1 (Matrix.vecMulVec u v) * R2 (Matrix.vecMulVec u v) =
      Matrix.of fun p q ↦ u (p.2.1, p.2.2) * v (q.2.1, q.2.2) *
        (∑ b₂ : Fin 3, ∑ b₃ : Fin 3, ∑ a₂ : Fin 3,
          v (a₂, b₃) * u (p.1, a₂) * v (q.1, b₂) * u (b₂, b₃)) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Fintype.sum_prod_type, R1_apply, R2_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_if_const_, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma case1_quad_collapse [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) (i₃ j₃ : Fin 3) :
    (∑ b₁ : Fin 3, ∑ b₂ : Fin 3, ∑ a₂ : Fin 3,
        case1V a b x₁ (b₁, a₂) * case1U a b x₁ x₃ (a₂, i₃) *
          case1V a b x₁ (b₂, j₃) * case1U a b x₁ x₃ (b₁, b₂)) =
      if i₃ = j₃ then (x₁ * x₃ / b) ^ 2 else 0 := by
  rw [case1Poly_def] at hpoly
  rcases (by fin_cases i₃ <;> simp : i₃ = 0 ∨ i₃ = 1 ∨ i₃ = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j₃ <;> simp : j₃ = 0 ∨ j₃ = 1 ∨ j₃ = 2) with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, case1U_apply, case1V_apply, Fin.reduceEq,
      ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
    (apply eq_of_sub_eq_zero; field_simp [ha, hb]
     first | ring1 | (linear_combination (norm := skip) (-hpoly); ring1))
private lemma case1_quad_collapse_R2 [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) (i₁ j₁ : Fin 3) :
    (∑ b₂ : Fin 3, ∑ b₃ : Fin 3, ∑ a₂ : Fin 3,
        case1V a b x₁ (a₂, b₃) * case1U a b x₁ x₃ (i₁, a₂) *
          case1V a b x₁ (j₁, b₂) * case1U a b x₁ x₃ (b₂, b₃)) =
      if i₁ = j₁ then (x₁ * x₃ / b) ^ 2 else 0 := by
  rw [case1Poly_def] at hpoly
  rcases (by fin_cases i₁ <;> simp : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j₁ <;> simp : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2) with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, case1U_apply, case1V_apply, Fin.reduceEq,
      ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
    (apply eq_of_sub_eq_zero; field_simp [ha, hb]
     first | ring1 | (linear_combination (norm := skip) (-hpoly); ring1))
/-- Rank-1 triple contraction `(R₁ - 1)(R₂ - 1)(R₁ - 1) = qParam • (R₁ - 1)` on `V ⊗ V ⊗ V`. -/
theorem R1_case1Matrix_sub_one_triple [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    R1 (case1Matrix a b x₁ x₃ - 1) * R2 (case1Matrix a b x₁ x₃ - 1) *
        R1 (case1Matrix a b x₁ x₃ - 1) =
      qParam b x₁ x₃ • R1 (case1Matrix a b x₁ x₃ - 1) := by
  rw [case1Matrix_sub_one_eq_vecMulVec ha hb hpoly, qParam_eq_div_sq, R1_vecMulVec_triple]
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, R1_apply, Matrix.vecMulVec_apply,
    case1_quad_collapse ha hb hpoly i₃ j₃]
  split_ifs <;> ring
/-- Symmetric rank-1 triple contraction `(R₂ - 1)(R₁ - 1)(R₂ - 1) = qParam • (R₂ - 1)`. -/
theorem R2_case1Matrix_sub_one_triple [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    R2 (case1Matrix a b x₁ x₃ - 1) * R1 (case1Matrix a b x₁ x₃ - 1) *
        R2 (case1Matrix a b x₁ x₃ - 1) =
      qParam b x₁ x₃ • R2 (case1Matrix a b x₁ x₃ - 1) := by
  rw [case1Matrix_sub_one_eq_vecMulVec ha hb hpoly, qParam_eq_div_sq, R2_vecMulVec_triple]
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, R2_apply, Matrix.vecMulVec_apply,
    case1_quad_collapse_R2 ha hb hpoly i₁ j₁]
  split_ifs <;> ring
private lemma R1_sub_ {R : Type*} [Ring R] (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R) :
    R1 (A - B) = R1 A - R1 B := by ext ⟨_, _, i₃⟩ ⟨_, _, j₃⟩; by_cases h : i₃ = j₃ <;> simp [h]
private lemma R2_sub_ {R : Type*} [Ring R] (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R) :
    R2 (A - B) = R2 A - R2 B := by ext ⟨i₁, _, _⟩ ⟨j₁, _, _⟩; by_cases h : i₁ = j₁ <;> simp [h]
private lemma R1_add_ {R : Type*} [Semiring R] (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R) :
    R1 (A + B) = R1 A + R1 B := by ext ⟨_, _, i₃⟩ ⟨_, _, j₃⟩; by_cases h : i₃ = j₃ <;> simp [h]
private lemma R2_add_ {R : Type*} [Semiring R] (A B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R) :
    R2 (A + B) = R2 A + R2 B := by ext ⟨i₁, _, _⟩ ⟨j₁, _, _⟩; by_cases h : i₁ = j₁ <;> simp [h]
private lemma jones_eq_zero_of_sub_one_triple {A K : Type*} [CommRing K] [Ring A] [Algebra K A]
    {r₁ r₂ : A} {q : K} (hq : (r₁ - 1) * (r₁ + q • 1) = 0)
    (htri : (r₁ - 1) * (r₂ - 1) * (r₁ - 1) = q • (r₁ - 1)) :
    1 - r₁ - r₂ + r₁ * r₂ + r₂ * r₁ - r₁ * r₂ * r₁ = 0 := by
  have h1 : (r₁ - 1) * (r₁ + q • (1 : A)) = (r₁ * r₁ - r₁) + q • (r₁ - 1) := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Algebra.mul_smul_comm]
  have h2 : (r₁ - 1) * (r₂ - 1) * (r₁ - 1) =
      (r₁ * r₂ * r₁ - r₁ * r₂ - r₂ * r₁ + r₁ + r₂ - 1) - (r₁ * r₁ - r₁) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
  have hrr : r₁ * r₁ - r₁ = -(q • (r₁ - 1)) := eq_neg_of_add_eq_zero_left (h1 ▸ hq)
  rw [h2, hrr, sub_neg_eq_add] at htri
  have hzero : r₁ * r₂ * r₁ - r₁ * r₂ - r₂ * r₁ + r₁ + r₂ - 1 = 0 :=
    add_right_cancel (htri.trans (zero_add _).symm)
  calc 1 - r₁ - r₂ + r₁ * r₂ + r₂ * r₁ - r₁ * r₂ * r₁ =
        -(r₁ * r₂ * r₁ - r₁ * r₂ - r₂ * r₁ + r₁ + r₂ - 1) := by abel
    _ = 0 := by rw [hzero, neg_zero]
/-- Vanishing of the rank-3 antisymmetrizer / Jones relator on `V ⊗ V ⊗ V` for `case1Matrix`. -/
theorem case1_jonesRelator_R1_R2 [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    1 - R1 (case1Matrix a b x₁ x₃) - R2 (case1Matrix a b x₁ x₃) +
      R1 (case1Matrix a b x₁ x₃) * R2 (case1Matrix a b x₁ x₃) +
      R2 (case1Matrix a b x₁ x₃) * R1 (case1Matrix a b x₁ x₃) -
      R1 (case1Matrix a b x₁ x₃) * R2 (case1Matrix a b x₁ x₃) *
        R1 (case1Matrix a b x₁ x₃) = 0 := by
  have h1 : R1 (case1Matrix a b x₁ x₃ - 1) = R1 (case1Matrix a b x₁ x₃) - 1 := by
    rw [R1_sub_, R1_one]
  have h2 : R2 (case1Matrix a b x₁ x₃ - 1) = R2 (case1Matrix a b x₁ x₃) - 1 := by
    rw [R2_sub_, R2_one]
  have hq : (R1 (case1Matrix a b x₁ x₃) - 1) *
      (R1 (case1Matrix a b x₁ x₃) + qParam b x₁ x₃ • 1) = 0 := by
    rw [← h1, ← R1_one K, ← R1_smul, ← R1_add_, ← R1_mul, hecke_quadratic_case1 ha hb hpoly]
    ext ⟨_, _, _⟩ ⟨_, _, _⟩; simp
  exact jones_eq_zero_of_sub_one_triple hq
    (by simpa only [h1, h2] using R1_case1Matrix_sub_one_triple ha hb hpoly)
/-- Symmetric rank-3 Jones relator vanishing with `R2` and `R1` swapped. -/
theorem case1_jonesRelator_R2_R1 [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    1 - R2 (case1Matrix a b x₁ x₃) - R1 (case1Matrix a b x₁ x₃) +
      R2 (case1Matrix a b x₁ x₃) * R1 (case1Matrix a b x₁ x₃) +
      R1 (case1Matrix a b x₁ x₃) * R2 (case1Matrix a b x₁ x₃) -
      R2 (case1Matrix a b x₁ x₃) * R1 (case1Matrix a b x₁ x₃) *
        R2 (case1Matrix a b x₁ x₃) = 0 := by
  have h1 : R1 (case1Matrix a b x₁ x₃ - 1) = R1 (case1Matrix a b x₁ x₃) - 1 := by
    rw [R1_sub_, R1_one]
  have h2 : R2 (case1Matrix a b x₁ x₃ - 1) = R2 (case1Matrix a b x₁ x₃) - 1 := by
    rw [R2_sub_, R2_one]
  have hq : (R2 (case1Matrix a b x₁ x₃) - 1) *
      (R2 (case1Matrix a b x₁ x₃) + qParam b x₁ x₃ • 1) = 0 := by
    rw [← h2, ← R2_one K, ← R2_smul, ← R2_add_, ← R2_mul, hecke_quadratic_case1 ha hb hpoly]
    ext ⟨_, _, _⟩ ⟨_, _, _⟩; simp
  exact jones_eq_zero_of_sub_one_triple hq
    (by simpa only [h1, h2] using R2_case1Matrix_sub_one_triple ha hb hpoly)
/-- Vanishing of the Jones relator `1 - Rᵢ - Rⱼ + Rᵢ Rⱼ + Rⱼ Rᵢ - Rᵢ Rⱼ Rᵢ = 0` for all `n` and
all adjacent strand indices `i, j`. -/
theorem case1_jonesRelator_tensorAct [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0)
    (n : ℕ) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    1 - tensorAct (case1Matrix a b x₁ x₃) n i - tensorAct (case1Matrix a b x₁ x₃) n j +
      tensorAct (case1Matrix a b x₁ x₃) n i * tensorAct (case1Matrix a b x₁ x₃) n j +
      tensorAct (case1Matrix a b x₁ x₃) n j * tensorAct (case1Matrix a b x₁ x₃) n i -
      tensorAct (case1Matrix a b x₁ x₃) n i * tensorAct (case1Matrix a b x₁ x₃) n j *
        tensorAct (case1Matrix a b x₁ x₃) n i = 0 := by
  let M := case1Matrix a b x₁ x₃
  rcases h with hij | hji
  · have hm : i.1 + 2 < n := by omega
    rw [← liftTriple_R1 hm M, show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hij.symm,
      ← liftTriple_R2 hm M, ← liftTriple_one hm, ← liftTriple_mul, ← liftTriple_mul,
      ← liftTriple_mul, ← liftTriple_sub, ← liftTriple_sub, ← liftTriple_add, ← liftTriple_add,
      ← liftTriple_sub, case1_jonesRelator_R1_R2 ha hb hpoly, liftTriple_zero]
  · have hm : j.1 + 2 < n := by omega
    rw [← liftTriple_R1 hm M, show i = ⟨j.1 + 1, by omega⟩ from Fin.ext hji.symm,
      ← liftTriple_R2 hm M, ← liftTriple_one hm, ← liftTriple_mul, ← liftTriple_mul,
      ← liftTriple_mul, ← liftTriple_sub, ← liftTriple_sub, ← liftTriple_add, ← liftTriple_add,
      ← liftTriple_sub, case1_jonesRelator_R2_R1 ha hb hpoly, liftTriple_zero]
/-- Temperley–Lieb zig-zag relation `R1 E * R2 E * R1 E = R1 E` on `V ⊗ V ⊗ V`. -/
theorem R1_case1EGen_triple [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    R1 (case1EGen a b x₁ x₃) * R2 (case1EGen a b x₁ x₃) * R1 (case1EGen a b x₁ x₃) =
      R1 (case1EGen a b x₁ x₃) := by
  rw [case1EGen_def, R1_smul, R2_smul, smul_mul_smul_comm, smul_mul_smul_comm,
    R1_case1Matrix_sub_one_triple ha hb hpoly, smul_smul, qParam_def]
  congr 1; have hs := sParam_ne_zero hb hx₁ hx₃; field_simp [hs]
/-- Symmetric Temperley–Lieb zig-zag relation `R2 E * R1 E * R2 E = R2 E` on `V ⊗ V ⊗ V`. -/
theorem R2_case1EGen_triple [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) :
    R2 (case1EGen a b x₁ x₃) * R1 (case1EGen a b x₁ x₃) * R2 (case1EGen a b x₁ x₃) =
      R2 (case1EGen a b x₁ x₃) := by
  rw [case1EGen_def, R1_smul, R2_smul, smul_mul_smul_comm, smul_mul_smul_comm,
    R2_case1Matrix_sub_one_triple ha hb hpoly, smul_smul, qParam_def]
  congr 1; have hs := sParam_ne_zero hb hx₁ hx₃; field_simp [hs]
/-- Loop relation `Eᵢ * Eᵢ = deltaParam • Eᵢ` for `tensorAct (case1EGen a b x₁ x₃) n i`. -/
theorem tensorAct_case1EGen_mul_self [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) (i : Fin (n - 1)) :
    tensorAct (case1EGen a b x₁ x₃) n i * tensorAct (case1EGen a b x₁ x₃) n i =
      deltaParam b x₁ x₃ • tensorAct (case1EGen a b x₁ x₃) n i := by
  rw [← tensorAct_mul, case1EGen_mul_self ha hb hx₁ hx₃ hpoly, tensorAct_smul]
/-- Adjacent Temperley–Lieb relation `Eᵢ * Eⱼ * Eᵢ = Eᵢ` for `tensorAct (case1EGen ...)`. -/
theorem tensorAct_case1EGen_adj [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0)
    (n : ℕ) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    tensorAct (case1EGen a b x₁ x₃) n i * tensorAct (case1EGen a b x₁ x₃) n j *
        tensorAct (case1EGen a b x₁ x₃) n i =
      tensorAct (case1EGen a b x₁ x₃) n i := by
  let E := case1EGen a b x₁ x₃
  rcases h with hij | hji
  · have hm : i.1 + 2 < n := by omega
    rw [← liftTriple_R1 hm E, show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hij.symm,
      ← liftTriple_R2 hm E, ← liftTriple_mul, ← liftTriple_mul,
      R1_case1EGen_triple ha hb hx₁ hx₃ hpoly]
  · have hm : j.1 + 2 < n := by omega
    rw [← liftTriple_R1 hm E, show i = ⟨j.1 + 1, by omega⟩ from Fin.ext hji.symm,
      ← liftTriple_R2 hm E, ← liftTriple_mul, ← liftTriple_mul,
      R2_case1EGen_triple ha hb hx₁ hx₃ hpoly]
/-- Canonical Temperley–Lieb algebra representation `ρ_n` of the generic Case 1 solution on
`n`-fold tensor space `(Fin n → Fin 3) → K`. -/
noncomputable def case1TLRep [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) n →ₐ[K]
      Matrix (Fin n → Fin 3) (Fin n → Fin 3) K :=
  TauCeti.TemperleyLieb.lift (fun i ↦ tensorAct (case1EGen a b x₁ x₃) n i)
    (tensorAct_case1EGen_mul_self ha hb hx₁ hx₃ hpoly n)
    (fun h ↦ tensorAct_case1EGen_adj ha hb hx₁ hx₃ hpoly n h)
    (fun h ↦ (commute_tensorAct _ _ n h).eq)
/-- Definitional expansion of `case1TLRep`. -/
theorem case1TLRep_def [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    case1TLRep ha hb hx₁ hx₃ hpoly n =
      TauCeti.TemperleyLieb.lift (fun i ↦ tensorAct (case1EGen a b x₁ x₃) n i)
        (tensorAct_case1EGen_mul_self ha hb hx₁ hx₃ hpoly n)
        (fun h ↦ tensorAct_case1EGen_adj ha hb hx₁ hx₃ hpoly n h)
        (fun h ↦ (commute_tensorAct _ _ n h).eq) := by rfl
/-- Evaluation of `case1TLRep` on a Temperley–Lieb generator `e δ i`. -/
@[simp] theorem case1TLRep_e [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) (i : Fin (n - 1)) :
    case1TLRep ha hb hx₁ hx₃ hpoly n (TauCeti.TemperleyLieb.e (deltaParam b x₁ x₃) i) =
      tensorAct (case1EGen a b x₁ x₃) n i := TauCeti.TemperleyLieb.lift_e _ _ _ _ i
/-- Trace of `case1TLRep` on a Temperley–Lieb generator `e δ i`. -/
theorem trace_case1TLRep_e [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) (i : Fin (n - 1)) :
    (case1TLRep ha hb hx₁ hx₃ hpoly n (TauCeti.TemperleyLieb.e (deltaParam b x₁ x₃) i)).trace =
      3 ^ (n - 2) * deltaParam b x₁ x₃ := by
  rw [case1TLRep_e, trace_tensorAct, trace_case1EGen ha hb hx₁ hx₃ hpoly]
/-- Strand-tower compatibility of `case1TLRep` under `TemperleyLieb.strandIncl` and `Fin.snoc`. -/
@[simp] theorem case1TLRep_strandIncl_snoc [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (m : ℕ)
    (x : TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) (m + 1))
    (f₁ f₂ : Fin (m + 1) → Fin 3) (c₁ c₂ : Fin 3) :
    case1TLRep ha hb hx₁ hx₃ hpoly (m + 2) (TauCeti.TemperleyLieb.strandIncl x)
        (Fin.snoc f₁ c₁) (Fin.snoc f₂ c₂) =
      if c₁ = c₂ then case1TLRep ha hb hx₁ hx₃ hpoly (m + 1) x f₁ f₂ else 0 := by
  revert f₁ f₂ c₁ c₂; induction x using TauCeti.TemperleyLieb.induction with
  | e i =>
      intro f₁ f₂ c₁ c₂
      rw [TauCeti.TemperleyLieb.strandIncl_e, case1TLRep_e, case1TLRep_e, tensorAct_castSucc_snoc]
  | algebraMap r =>
      intro f₁ f₂ c₁ c₂; rw [AlgHom.commutes, AlgHom.commutes]
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.snoc_inj]
      by_cases hc : c₁ = c₂ <;> by_cases hf : f₁ = f₂ <;> simp [hc, hf]
  | add x y ihx ihy =>
      intro f₁ f₂ c₁ c₂; simp only [map_add, Matrix.add_apply, ihx, ihy]
      by_cases hc : c₁ = c₂ <;> simp [hc]
  | mul x y ihx ihy =>
      intro f₁ f₂ c₁ c₂; simp only [map_mul, Matrix.mul_apply]
      rw [← ((Fin.snocEquiv (fun _ : Fin (m + 2) ↦ Fin 3)).sum_comp)]
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
      simp_rw [show ∀ c : Fin 3, ∀ g : Fin (m + 1) → Fin 3,
          case1TLRep ha hb hx₁ hx₃ hpoly (m + 2) (TauCeti.TemperleyLieb.strandIncl x)
              (Fin.snoc f₁ c₁) (Fin.snoc g c) *
            case1TLRep ha hb hx₁ hx₃ hpoly (m + 2) (TauCeti.TemperleyLieb.strandIncl y)
              (Fin.snoc g c) (Fin.snoc f₂ c₂) =
          (if c₁ = c then case1TLRep ha hb hx₁ hx₃ hpoly (m + 1) x f₁ g else 0) *
            (if c = c₂ then case1TLRep ha hb hx₁ hx₃ hpoly (m + 1) y g f₂ else 0)
        from fun c g ↦ by rw [ihx f₁ g c₁ c, ihy g f₂ c c₂]]
      by_cases hc : c₁ = c₂
      · subst hc; simp only [ite_true]
        rw [Finset.sum_eq_single c₁ (fun _ _ hne ↦ by simp [Ne.symm hne])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
      · simp only [hc, ite_false]
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun g _ ↦ ?_
        by_cases h1 : c₁ = c <;> simp_all
/-- Two-step strand-tower compatibility of `case1TLRep` on `Fin.snoc (Fin.snoc f a) b` when
`1 ≤ m` (`m = d + 1`). -/
theorem case1TLRep_strandIncl_strandIncl_snoc_snoc [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (d : ℕ)
    (x : TauCeti.TemperleyLieb K (deltaParam b x₁ x₃) (d + 1))
    (f₁ f₂ : Fin (d + 1) → Fin 3) (a₁ b₁ a₂ b₂ : Fin 3) :
    case1TLRep ha hb hx₁ hx₃ hpoly (d + 3)
        (TauCeti.TemperleyLieb.strandIncl (TauCeti.TemperleyLieb.strandIncl x))
        (Fin.snoc (Fin.snoc f₁ a₁) b₁) (Fin.snoc (Fin.snoc f₂ a₂) b₂) =
      if a₁ = a₂ ∧ b₁ = b₂ then case1TLRep ha hb hx₁ hx₃ hpoly (d + 1) x f₁ f₂ else 0 := by
  rw [case1TLRep_strandIncl_snoc, case1TLRep_strandIncl_snoc]
  by_cases hb' : b₁ = b₂ <;> by_cases ha' : a₁ = a₂ <;> simp [ha', hb']
/-- Invertible scalar `-sParam b x₁ x₃` parameterizing `TauCeti.TypeAHeckeAlgebra`. -/
noncomputable def case1HeckeUnit [Field K] {b x₁ x₃ : K}
    (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) : Kˣ :=
  Units.mk0 (-sParam b x₁ x₃) (neg_ne_zero.mpr (sParam_ne_zero hb hx₁ hx₃))
/-- Definitional expansion of `case1HeckeUnit`. -/
theorem case1HeckeUnit_def [Field K] {b x₁ x₃ : K}
    (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    case1HeckeUnit hb hx₁ hx₃ =
      Units.mk0 (-sParam b x₁ x₃) (neg_ne_zero.mpr (sParam_ne_zero hb hx₁ hx₃)) := by rfl
/-- Underlying field element of `case1HeckeUnit`. -/
@[simp] theorem val_case1HeckeUnit [Field K] {b x₁ x₃ : K}
    (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    ((case1HeckeUnit hb hx₁ hx₃ : Kˣ) : K) = -sParam b x₁ x₃ := by rfl
/-- Underlying field element of `(case1HeckeUnit hb hx₁ hx₃)⁻¹`. -/
theorem val_inv_case1HeckeUnit [Field K] {b x₁ x₃ : K}
    (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    (↑(case1HeckeUnit hb hx₁ hx₃)⁻¹ : K) = -(sParam b x₁ x₃)⁻¹ := by simp [case1HeckeUnit]
/-- Loop parameter identity `deltaParam = qH + qH⁻¹` for `qH = case1HeckeUnit`. -/
theorem deltaParam_eq_case1HeckeUnit_add_inv [Field K] {b x₁ x₃ : K}
    (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) :
    deltaParam b x₁ x₃ =
      (case1HeckeUnit hb hx₁ hx₃ : K) + (↑(case1HeckeUnit hb hx₁ hx₃)⁻¹ : K) := by
  rw [deltaParam_def, val_case1HeckeUnit, val_inv_case1HeckeUnit, neg_add]
/-- Quadratic relation `(s⁻¹ • Rᵢ)² = (qH - qH⁻¹) • (s⁻¹ • Rᵢ) + 1` in the `TauCeti` Hecke
normalization `qH = -sParam`. -/
theorem case1_heckeGen_mul_self [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) (i : Fin (n - 1)) :
    ((sParam b x₁ x₃)⁻¹ • tensorAct (case1Matrix a b x₁ x₃) n i) *
        ((sParam b x₁ x₃)⁻¹ • tensorAct (case1Matrix a b x₁ x₃) n i) =
      ((case1HeckeUnit hb hx₁ hx₃ : K) - (↑(case1HeckeUnit hb hx₁ hx₃)⁻¹ : K)) •
        ((sParam b x₁ x₃)⁻¹ • tensorAct (case1Matrix a b x₁ x₃) n i) + 1 := by
  have hs := sParam_ne_zero hb hx₁ hx₃; have hq := hecke_quadratic_case1 ha hb hpoly
  have hM2 : case1Matrix a b x₁ x₃ * case1Matrix a b x₁ x₃ =
      (1 - qParam b x₁ x₃) • case1Matrix a b x₁ x₃ + qParam b x₁ x₃ • 1 := by
    have hexp : (case1Matrix a b x₁ x₃ - 1) * (case1Matrix a b x₁ x₃ + qParam b x₁ x₃ • 1) =
        case1Matrix a b x₁ x₃ * case1Matrix a b x₁ x₃ -
          ((1 - qParam b x₁ x₃) • case1Matrix a b x₁ x₃ + qParam b x₁ x₃ • 1) := by
      ext p q; simp only [sub_mul, mul_add, one_mul, mul_smul_comm, mul_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    exact sub_eq_zero.mp (hexp ▸ hq)
  rw [smul_mul_smul_comm, ← tensorAct_mul, hM2, tensorAct_add, tensorAct_smul, tensorAct_smul,
    tensorAct_one, smul_add, smul_smul, smul_smul, val_case1HeckeUnit, val_inv_case1HeckeUnit,
    smul_smul, qParam_def]
  have hc1 : (sParam b x₁ x₃)⁻¹ * (sParam b x₁ x₃)⁻¹ * (1 - sParam b x₁ x₃ ^ 2) =
      (-sParam b x₁ x₃ - -(sParam b x₁ x₃)⁻¹) * (sParam b x₁ x₃)⁻¹ := by field_simp [hs]; ring
  have hc2 : (sParam b x₁ x₃)⁻¹ * (sParam b x₁ x₃)⁻¹ * sParam b x₁ x₃ ^ 2 = 1 := by
    field_simp [hs]
  rw [hc1, hc2, one_smul]
/-- Canonical Iwahori–Hecke algebra representation `H_n(q) → End(V^{⊗ n})` induced by
`case1Matrix`, mapping `T_i` to `sParam⁻¹ • R_i` (so `sParam • T_i ↦ R_i`). -/
noncomputable def case1HeckeRep [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    TauCeti.TypeAHeckeAlgebra K (case1HeckeUnit hb hx₁ hx₃) n →ₐ[K]
      Matrix (Fin n → Fin 3) (Fin n → Fin 3) K :=
  TauCeti.TypeAHeckeAlgebra.lift
    (fun i ↦ (sParam b x₁ x₃)⁻¹ • tensorAct (case1Matrix a b x₁ x₃) n i)
    (case1_heckeGen_mul_self ha hb hx₁ hx₃ hpoly n)
    (fun {i j} hij ↦ by
      have hYB := (braidAnomaly_case1Matrix_eq_zero_iff ha hb).mpr hpoly
      simp only [smul_mul_smul_comm, tensorAct_braid hYB n (Or.inl hij)])
    (fun {i j} hij ↦ by simp only [smul_mul_smul_comm, (commute_tensorAct _ _ n (Or.inl hij)).eq])
/-- Definitional expansion of `case1HeckeRep`. -/
theorem case1HeckeRep_def [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    case1HeckeRep ha hb hx₁ hx₃ hpoly n =
      TauCeti.TypeAHeckeAlgebra.lift
        (fun i ↦ (sParam b x₁ x₃)⁻¹ • tensorAct (case1Matrix a b x₁ x₃) n i)
        (case1_heckeGen_mul_self ha hb hx₁ hx₃ hpoly n)
        (fun {i j} hij ↦ by
          have hYB := (braidAnomaly_case1Matrix_eq_zero_iff ha hb).mpr hpoly
          simp only [smul_mul_smul_comm, tensorAct_braid hYB n (Or.inl hij)])
        (fun {i j} hij ↦ by
          simp only [smul_mul_smul_comm, (commute_tensorAct _ _ n (Or.inl hij)).eq]) := by rfl
/-- Evaluation of `case1HeckeRep` on a Hecke generator `T qH i`. -/
@[simp] theorem case1HeckeRep_T [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) (i : Fin (n - 1)) :
    case1HeckeRep ha hb hx₁ hx₃ hpoly n
        (TauCeti.TypeAHeckeAlgebra.T (case1HeckeUnit hb hx₁ hx₃) i) =
      (sParam b x₁ x₃)⁻¹ • tensorAct (case1Matrix a b x₁ x₃) n i :=
  TauCeti.TypeAHeckeAlgebra.lift_T _ _ _ _ i
/-- Lusztig generator recovery: `sParam • T qH i` maps under `case1HeckeRep` to `R_i`. -/
theorem case1HeckeRep_sParam_smul_T [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) (i : Fin (n - 1)) :
    case1HeckeRep ha hb hx₁ hx₃ hpoly n
        (sParam b x₁ x₃ • TauCeti.TypeAHeckeAlgebra.T (case1HeckeUnit hb hx₁ hx₃) i) =
      tensorAct (case1Matrix a b x₁ x₃) n i := by
  rw [map_smul, case1HeckeRep_T, smul_smul, mul_inv_cancel₀ (sParam_ne_zero hb hx₁ hx₃), one_smul]
/-- The Hecke representation `case1HeckeRep` factors through the Temperley–Lieb quotient map
`TauCeti.TypeAHeckeAlgebra.toTemperleyLieb`. -/
theorem case1TLRep_comp_toTemperleyLieb [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    (case1TLRep ha hb hx₁ hx₃ hpoly n).comp
        (TauCeti.TypeAHeckeAlgebra.toTemperleyLieb n
          (deltaParam_eq_case1HeckeUnit_add_inv hb hx₁ hx₃)) =
      case1HeckeRep ha hb hx₁ hx₃ hpoly n := by
  refine TauCeti.TypeAHeckeAlgebra.hom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, TauCeti.TypeAHeckeAlgebra.toTemperleyLieb_T, map_sub, case1TLRep_e,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one, val_inv_case1HeckeUnit, case1HeckeRep_T,
    case1EGen_def, tensorAct_smul, tensorAct_sub, tensorAct_one, smul_sub, neg_smul,
    sub_neg_eq_add, sub_add_cancel]
/-- Every adjacent Hecke Jones relator vanishes in `case1HeckeRep`. -/
theorem case1HeckeRep_jonesRelator_eq_zero [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0)
    (n : ℕ) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    case1HeckeRep ha hb hx₁ hx₃ hpoly n
        (TauCeti.TypeAHeckeAlgebra.jonesRelator (case1HeckeUnit hb hx₁ hx₃) i j) = 0 := by
  rw [← case1TLRep_comp_toTemperleyLieb ha hb hx₁ hx₃ hpoly n, AlgHom.comp_apply,
    TauCeti.TypeAHeckeAlgebra.toTemperleyLieb_jonesRelator
      (hδ := deltaParam_eq_case1HeckeUnit_add_inv hb hx₁ hx₃) h, map_zero]
/-- Canonical braid group representation `B_n → GL(V^{⊗ n})` induced by `case1Matrix`. -/
noncomputable def case1BraidRep [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    TauCeti.BraidGroup n →* (Matrix (Fin n → Fin 3) (Fin n → Fin 3) K)ˣ :=
  tensorBraidRep (isUnit_case1Matrix ha hb hx₁ hx₃)
    ((braidAnomaly_case1Matrix_eq_zero_iff ha hb).mpr hpoly) n
/-- Definitional expansion of `case1BraidRep`. -/
theorem case1BraidRep_def [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) :
    case1BraidRep ha hb hx₁ hx₃ hpoly n =
      tensorBraidRep (isUnit_case1Matrix ha hb hx₁ hx₃)
        ((braidAnomaly_case1Matrix_eq_zero_iff ha hb).mpr hpoly) n := by rfl
/-- Evaluation of `case1BraidRep` on an Artin generator `BraidGroup.sigma i`. -/
@[simp] theorem val_case1BraidRep_sigma [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0) (n : ℕ) (i : Fin (n - 1)) :
    ((case1BraidRep ha hb hx₁ hx₃ hpoly n (TauCeti.BraidGroup.sigma i) : (Matrix _ _ K)ˣ) :
        Matrix _ _ K) = tensorAct (case1Matrix a b x₁ x₃) n i := by simp [case1BraidRep]
/-- Trace `24 - 3 * qParam` of each generator `R_i` on `3`-strand tensor space `V^{⊗ 3}`. -/
theorem trace_tensorAct_case1Matrix_three [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpoly : case1Poly a b x₁ x₃ = 0) (i : Fin 2) :
    (tensorAct (case1Matrix a b x₁ x₃) 3 i).trace = 24 - 3 * qParam b x₁ x₃ := by
  rw [trace_tensorAct, trace_case1Matrix ha hb hpoly]; norm_num; ring
/-- Unnormalized rank-3 Hecke symmetrizer
`1 + q⁻¹ • (R₁ + R₂) + q⁻² • (R₁ R₂ + R₂ R₁) + q⁻³ • (R₁ R₂ R₁)`. -/
def case1UnnormSym3 [Field K] (a b x₁ x₃ : K) : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) K :=
  let q := qParam b x₁ x₃; let r₁ := tensorAct (case1Matrix a b x₁ x₃) 3 0
  let r₂ := tensorAct (case1Matrix a b x₁ x₃) 3 1
  1 + q⁻¹ • (r₁ + r₂) + (q ^ 2)⁻¹ • (r₁ * r₂ + r₂ * r₁) + (q ^ 3)⁻¹ • (r₁ * r₂ * r₁)
/-- Definitional expansion of `case1UnnormSym3`. -/
theorem case1UnnormSym3_def [Field K] (a b x₁ x₃ : K) :
    case1UnnormSym3 a b x₁ x₃ =
      1 + (qParam b x₁ x₃)⁻¹ •
          (tensorAct (case1Matrix a b x₁ x₃) 3 0 + tensorAct (case1Matrix a b x₁ x₃) 3 1) +
        (qParam b x₁ x₃ ^ 2)⁻¹ •
          (tensorAct (case1Matrix a b x₁ x₃) 3 0 * tensorAct (case1Matrix a b x₁ x₃) 3 1 +
            tensorAct (case1Matrix a b x₁ x₃) 3 1 * tensorAct (case1Matrix a b x₁ x₃) 3 0) +
        (qParam b x₁ x₃ ^ 3)⁻¹ •
          (tensorAct (case1Matrix a b x₁ x₃) 3 0 * tensorAct (case1Matrix a b x₁ x₃) 3 1 *
            tensorAct (case1Matrix a b x₁ x₃) 3 0) := by rfl
/-- Normalized rank-3 Hecke symmetrizer `(q³ / ((1 + q)(1 + q + q²))) • e'₃` coincides with the
image of the rank-3 Jones–Wenzl idempotent `jonesWenzl δ 3` under `case1TLRep`. -/
theorem case1Sym3_eq_case1TLRep_jonesWenzl [Field K] {a b x₁ x₃ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hpoly : case1Poly a b x₁ x₃ = 0)
    (hq2 : TauCeti.qInt K (deltaParam b x₁ x₃) 2 ≠ 0)
    (hq3 : TauCeti.qInt K (deltaParam b x₁ x₃) 3 ≠ 0) :
    (qParam b x₁ x₃ ^ 3 /
        ((1 + qParam b x₁ x₃) * (1 + qParam b x₁ x₃ + qParam b x₁ x₃ ^ 2))) •
      case1UnnormSym3 a b x₁ x₃ =
    case1TLRep ha hb hx₁ hx₃ hpoly 3
      (TauCeti.TemperleyLieb.jonesWenzl (deltaParam b x₁ x₃) 3) := by
  have hs := sParam_ne_zero hb hx₁ hx₃; have hq := qParam_ne_zero hb hx₁ hx₃
  have h1q : 1 + qParam b x₁ x₃ ≠ 0 := fun h0 ↦
    hq2 (by rw [qInt_two_deltaParam hb hx₁ hx₃, h0, neg_zero, zero_div])
  have h1qq : 1 + qParam b x₁ x₃ + qParam b x₁ x₃ ^ 2 ≠ 0 := fun h0 ↦
    hq3 (by rw [qInt_three_deltaParam hb hx₁ hx₃, h0, zero_div])
  have hδ0 : deltaParam b x₁ x₃ ≠ 0 := by simpa [TauCeti.qInt_two] using hq2
  let δ := deltaParam b x₁ x₃
  let e₀ := TauCeti.TemperleyLieb.e (n := 3) δ 0
  let e₁ := TauCeti.TemperleyLieb.e (n := 3) δ 1
  have hjw3 : TauCeti.TemperleyLieb.jonesWenzl δ 3 =
      1 - (δ * (TauCeti.qInt K δ 3)⁻¹) • (e₀ + e₁) +
        (TauCeti.qInt K δ 3)⁻¹ • (e₀ * e₁ + e₁ * e₀) := by
    rw [TauCeti.TemperleyLieb.jonesWenzl_add_two 1, TauCeti.TemperleyLieb.jonesWenzl_two,
      map_sub, map_one, map_smul, TauCeti.TemperleyLieb.strandIncl_e, Fin.castSucc_zero,
      Ring.inverse_eq_inv', TauCeti.qInt_two]
    change 1 - δ⁻¹ • e₀ - (δ * (TauCeti.qInt K δ 3)⁻¹) • ((1 - δ⁻¹ • e₀) * e₁ * (1 - δ⁻¹ • e₀)) =
      1 - (δ * (TauCeti.qInt K δ 3)⁻¹) • (e₀ + e₁) + (TauCeti.qInt K δ 3)⁻¹ • (e₀ * e₁ + e₁ * e₀)
    have he010 : e₀ * e₁ * e₀ = e₀ := TauCeti.TemperleyLieb.e_mul_e_mul_e (Or.inl rfl)
    have hexp : (1 - δ⁻¹ • e₀) * e₁ * (1 - δ⁻¹ • e₀) =
        e₁ - δ⁻¹ • (e₀ * e₁ + e₁ * e₀) + (δ⁻¹ * δ⁻¹) • e₀ := by
      rw [sub_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, mul_smul_comm, sub_mul,
        smul_mul_assoc, he010, smul_sub, smul_smul, smul_add]; abel
    have hq3_eq : TauCeti.qInt K δ 3 = δ ^ 2 - 1 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, TauCeti.qInt_add_two, TauCeti.qInt_two,
        TauCeti.qInt_one]; ring
    have hδ21 : δ ^ 2 - 1 ≠ 0 := hq3_eq ▸ hq3
    rw [hexp, smul_add, smul_sub, smul_smul, smul_smul, hq3_eq]
    have hc_e0 : δ⁻¹ + δ * (δ ^ 2 - 1)⁻¹ * (δ⁻¹ * δ⁻¹) = δ * (δ ^ 2 - 1)⁻¹ := by
      apply eq_of_sub_eq_zero; field_simp [hδ0, hδ21]; ring
    have hc_01 : δ * (δ ^ 2 - 1)⁻¹ * δ⁻¹ = (δ ^ 2 - 1)⁻¹ := by
      rw [mul_right_comm, mul_inv_cancel₀ hδ0, one_mul]
    rw [hc_01, smul_add (δ * (δ ^ 2 - 1)⁻¹) e₀ e₁]
    set a₁ := δ⁻¹ • e₀; set a₄ := (δ * (δ ^ 2 - 1)⁻¹ * (δ⁻¹ * δ⁻¹)) • e₀
    have ha14 : (δ * (δ ^ 2 - 1)⁻¹) • e₀ = a₁ + a₄ := by rw [← add_smul, hc_e0]
    rw [ha14]; abel
  let r₁ := tensorAct (case1Matrix a b x₁ x₃) 3 0
  let r₂ := tensorAct (case1Matrix a b x₁ x₃) 3 1
  have hr121 : r₁ * r₂ * r₁ = 1 - r₁ - r₂ + r₁ * r₂ + r₂ * r₁ := (sub_eq_zero.mp
    (case1_jonesRelator_tensorAct ha hb hpoly 3 (i := 0) (j := 1) (Or.inl rfl))).symm
  rw [hjw3, map_add, map_sub, map_one, map_smul, map_smul, map_add, map_add, map_mul, map_mul,
    case1TLRep_e, case1TLRep_e, case1EGen_def, tensorAct_smul, tensorAct_smul,
    tensorAct_sub, tensorAct_sub, tensorAct_one, tensorAct_one, case1UnnormSym3_def]
  change (qParam b x₁ x₃ ^ 3 /
      ((1 + qParam b x₁ x₃) * (1 + qParam b x₁ x₃ + qParam b x₁ x₃ ^ 2))) •
      (1 + (qParam b x₁ x₃)⁻¹ • (r₁ + r₂) + (qParam b x₁ x₃ ^ 2)⁻¹ • (r₁ * r₂ + r₂ * r₁) +
        (qParam b x₁ x₃ ^ 3)⁻¹ • (r₁ * r₂ * r₁)) =
    1 - (δ * (TauCeti.qInt K δ 3)⁻¹) • ((sParam b x₁ x₃)⁻¹ • (r₁ - 1) +
        (sParam b x₁ x₃)⁻¹ • (r₂ - 1)) +
      (TauCeti.qInt K δ 3)⁻¹ • (((sParam b x₁ x₃)⁻¹ • (r₁ - 1)) *
        ((sParam b x₁ x₃)⁻¹ • (r₂ - 1)) +
        ((sParam b x₁ x₃)⁻¹ • (r₂ - 1)) * ((sParam b x₁ x₃)⁻¹ • (r₁ - 1)))
  rw [hr121, show δ = deltaParam b x₁ x₃ from rfl, qInt_three_deltaParam hb hx₁ hx₃, deltaParam_def]
  have h1qq' : 1 + sParam b x₁ x₃ ^ 2 + sParam b x₁ x₃ ^ 4 ≠ 0 := by
    simpa [qParam_def, ← pow_mul] using h1qq
  rw [qParam_def] at hq h1q ⊢; ext f g
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_mul_smul_comm,
    sub_mul, mul_sub, one_mul, mul_one, smul_eq_mul, ← pow_mul]
  apply eq_of_sub_eq_zero; field_simp [hs, hq, h1q, h1qq']; ring
end GenericHeckeAndTL

/-! ### Appendix B: Classical Flip Solution `flipMatrix` and `S₃` Tensor-Cube Decomposition -/

section ClassicalFlipAppendixB

/-- `flipMatrix K` satisfies strict charge conservation. -/
theorem isStrictCC_flipMatrix (K : Type*) [Zero K] [One K] : IsStrictCC (flipMatrix K) := by
  rw [isStrictCC_iff]; intro i j k l hne
  rw [flipMatrix_apply, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩; exact (hne (Finset.pair_comm i j)).elim
/-- `flipMatrix K` satisfies additive charge conservation. -/
theorem isACC_flipMatrix (K : Type*) [Zero K] [One K] : IsACC (flipMatrix K) :=
  (isStrictCC_flipMatrix K).isACC
/-- `flipMatrix K` is invertible (`P * P = 1`). -/
theorem isUnit_flipMatrix (K : Type*) [Semiring K] : IsUnit (flipMatrix K) :=
  ⟨⟨flipMatrix K, flipMatrix K, flipMatrix_mul_self K, flipMatrix_mul_self K⟩, rfl⟩
/-- `flipMatrix K` satisfies the constant braid Yang–Baxter equation. -/
theorem braidAnomaly_flipMatrix_eq_zero (K : Type*) [Ring K] :
    braidAnomaly (flipMatrix K) = 0 := by
  have h1 : flipMatrix K * (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) = flipMatrix K :=
    mul_one _
  rw [← h1, ← ybe_iff_braidAnomaly]
  have h13 : R13 (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) K) = 1 := by
    ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
    simp only [R13_apply, Matrix.one_apply, Prod.mk.injEq]; split_ifs <;> simp_all
  rw [R12_eq_R1, R23_eq_R2, R1_one, R2_one, h13]
private lemma charpoly_fin2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]; have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h01.symm]
  simp only [map_add, map_sub, map_mul]; ring
private lemma charpoly_fin3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly = X ^ 3 - C (M 0 0 + M 1 1 + M 2 2) * X ^ 2 +
      C ((M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * X - C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h01.symm,
    Matrix.charmatrix_apply_ne _ _ _ h02, Matrix.charmatrix_apply_ne _ _ _ h02.symm,
    Matrix.charmatrix_apply_ne _ _ _ h12, Matrix.charmatrix_apply_ne _ _ _ h12.symm]
  simp only [map_add, map_sub, map_mul]; ring
/-- Characteristic polynomial `(X - 1)^6 * (X + 1)^3` of `flipMatrix K`. -/
theorem charpoly_flipMatrix (K : Type*) [CommRing K] :
    (flipMatrix K).charpoly = (X - 1) ^ 6 * (X + 1) ^ 3 := by
  rw [← AccParams.toMatrix_ofMatrix (isACC_flipMatrix K), charpoly_accMatrix,
    charpoly_fin2, charpoly_fin2, charpoly_fin3,
    show (block13 (AccParams.ofMatrix (flipMatrix K))).det = -1 by
      rw [Matrix.det_fin_three]; simp [flipMatrix_apply]]
  simp only [block12_00, block12_01, block12_10, block12_11, block23_00, block23_01,
    block23_10, block23_11, block13_00, block13_01, block13_02, block13_10, block13_11,
    block13_12, block13_20, block13_21, block13_22, AccParams.ofMatrix_a1,
    AccParams.ofMatrix_a12, AccParams.ofMatrix_b12, AccParams.ofMatrix_c12,
    AccParams.ofMatrix_d12, AccParams.ofMatrix_a13, AccParams.ofMatrix_x1,
    AccParams.ofMatrix_b13, AccParams.ofMatrix_x2, AccParams.ofMatrix_a2,
    AccParams.ofMatrix_x3, AccParams.ofMatrix_c13, AccParams.ofMatrix_x4,
    AccParams.ofMatrix_d13, AccParams.ofMatrix_a23, AccParams.ofMatrix_b23,
    AccParams.ofMatrix_c23, AccParams.ofMatrix_d23, AccParams.ofMatrix_a3, flipMatrix_apply,
    Fin.isValue, Fin.reduceEq, and_self, ite_true, ite_false, map_one, map_zero, map_neg,
    add_zero, zero_add, mul_zero, mul_one, sub_zero, zero_sub]; ring
/-- Evaluation of the rank-3 antisymmetrizer / Jones relator for `flipMatrix K` at `(0, 1, 2)`. -/
theorem flipMatrix_jonesRelator3_apply_012 (K : Type*) [Ring K] :
    (1 - R1 (flipMatrix K) - R2 (flipMatrix K) +
      R1 (flipMatrix K) * R2 (flipMatrix K) + R2 (flipMatrix K) * R1 (flipMatrix K) -
      R1 (flipMatrix K) * R2 (flipMatrix K) * R1 (flipMatrix K)) (0, 1, 2) (0, 1, 2) = 1 := by
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, R1_apply, R2_apply, flipMatrix_apply,
    Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
/-- For `N = 3`, the rank-3 antisymmetrizer / Jones relator of `flipMatrix K` does not vanish
over any nontrivial ring `K`. -/
theorem flipMatrix_jonesRelator3_ne_zero (K : Type*) [Ring K] [Nontrivial K] :
    1 - R1 (flipMatrix K) - R2 (flipMatrix K) +
      R1 (flipMatrix K) * R2 (flipMatrix K) + R2 (flipMatrix K) * R1 (flipMatrix K) -
      R1 (flipMatrix K) * R2 (flipMatrix K) * R1 (flipMatrix K) ≠ 0 := fun h0 ↦ by
  have h1 := flipMatrix_jonesRelator3_apply_012 K
  rw [h0, Matrix.zero_apply] at h1; exact one_ne_zero h1.symm
/-- Symmetric group representation of `Equiv.Perm (Fin 3)` on the tensor cube
`(Fin 3 → Fin 3) → K` by place permutation `(σ • f) v = f (v ∘ σ)`. -/
def permTensor3Rep (K : Type*) [CommRing K] :
    Representation K (Equiv.Perm (Fin 3)) ((Fin 3 → Fin 3) → K) where
  toFun σ := LinearMap.mk (AddHom.mk (fun f v ↦ f (v ∘ σ)) (fun _ _ ↦ rfl)) (fun _ _ ↦ rfl)
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
/-- Definitional evaluation of `permTensor3Rep`. -/
@[simp] theorem permTensor3Rep_apply (K : Type*) [CommRing K]
    (σ : Equiv.Perm (Fin 3)) (f : (Fin 3 → Fin 3) → K) (v : Fin 3 → Fin 3) :
    permTensor3Rep K σ f v = f (v ∘ σ) := by rfl
private lemma permTensor3Rep_eq_toLin' (K : Type*) [CommRing K] (σ : Equiv.Perm (Fin 3)) :
    permTensor3Rep K σ =
      Matrix.toLin' (Matrix.of fun (v w : Fin 3 → Fin 3) ↦ if w = v ∘ σ then (1 : K) else 0) := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  rw [permTensor3Rep_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  simp [Finset.sum_ite_eq']
private lemma tensorAct_flipMatrix_three_eq (K : Type*) [CommRing K] (i : Fin 2) :
    Matrix.of (fun (v w : Fin 3 → Fin 3) ↦
        if w = v ∘ Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ then (1 : K) else 0) =
      tensorAct (flipMatrix K) 3 i := by
  ext v w; simp only [Matrix.of_apply, tensorAct_apply, flipMatrix_apply]
  have hiff : w = v ∘ Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ↔
      (∀ k : Fin 3, k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → v k = w k) ∧
        (v ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ ∧
          v ⟨i.1 + 1, by omega⟩ = w ⟨i.1, by omega⟩) := by
    fin_cases i <;>
      refine ⟨fun h ↦ ⟨fun k hk0 hk1 ↦ ?_, by rw [h]; simp⟩,
        fun ⟨hrest, h0, h1⟩ ↦ funext fun k ↦ ?_⟩
    · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact absurd rfl hk0
      · exact absurd rfl hk1
      · rw [h]; exact congrArg v (by decide)
    · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simpa using h1.symm
      · simpa using h0.symm
      · exact (hrest 2 (by decide) (by decide)).symm.trans (congrArg v (by decide))
    · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [h]; exact congrArg v (by decide)
      · exact absurd rfl hk0
      · exact absurd rfl hk1
    · rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact (hrest 0 (by decide) (by decide)).symm.trans (congrArg v (by decide))
      · simpa using h1.symm
      · simpa using h0.symm
  by_cases hw : w = v ∘ Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
  · rcases hiff.mp hw with ⟨h1, h2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hw).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
      ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hw h).elim]; split_ifs with h1 h2
    · exact (hw (hiff.mpr ⟨h1, h2⟩)).elim
    all_goals rfl
/-- `permTensor3Rep` on `Equiv.swap 0 1` agrees with
`Matrix.toLin' (tensorAct (flipMatrix K) 3 0)`. -/
theorem permTensor3Rep_swap_zero_one (K : Type*) [CommRing K] :
    permTensor3Rep K (Equiv.swap 0 1) = Matrix.toLin' (tensorAct (flipMatrix K) 3 0) := by
  rw [permTensor3Rep_eq_toLin', ← tensorAct_flipMatrix_three_eq K 0]; rfl
/-- `permTensor3Rep` on `Equiv.swap 1 2` agrees with
`Matrix.toLin' (tensorAct (flipMatrix K) 3 1)`. -/
theorem permTensor3Rep_swap_one_two (K : Type*) [CommRing K] :
    permTensor3Rep K (Equiv.swap 1 2) = Matrix.toLin' (tensorAct (flipMatrix K) 3 1) := by
  rw [permTensor3Rep_eq_toLin', ← tensorAct_flipMatrix_three_eq K 1]; rfl
private lemma card_fixed_permTensor3 : ∀ σ : Equiv.Perm (Fin 3),
    (Finset.univ.filter fun v : Fin 3 → Fin 3 ↦ v = v ∘ σ).card =
      if σ = 1 then 27 else if Equiv.Perm.sign σ = -1 then 9 else 3 := by decide
/-- Character of `permTensor3Rep`: `27` on the identity, `9` on each of the three transpositions,
and `3` on each of the two `3`-cycles. -/
theorem character_permTensor3Rep (K : Type*) [Field K] (σ : Equiv.Perm (Fin 3)) :
    (permTensor3Rep K).character σ =
      if σ = 1 then 27 else if Equiv.Perm.sign σ = -1 then 9 else 3 := by
  change LinearMap.trace K _ (permTensor3Rep K σ) = _
  rw [permTensor3Rep_eq_toLin', Matrix.trace_toLin'_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Finset.sum_boole]
  rw [show ((Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ x = x ∘ σ).card : K) =
      if σ = 1 then 27 else if Equiv.Perm.sign σ = -1 then 9 else 3 by
    rw [card_fixed_permTensor3 σ]; split_ifs <;> norm_num]
private lemma sort_parts_three (μ : Nat.Partition 3) :
    μ.parts.sort (· ≥ ·) = [3] ∨ μ.parts.sort (· ≥ ·) = [2, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 3 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega
/-- Exhaustive classification of the three integer partitions of `3`: `[3]`, `[2, 1]`, and
`[1, 1, 1]`. -/
theorem partition_three_cases (μ : Nat.Partition 3) :
    μ = Nat.Partition.indiscrete 3 ∨ μ = TauCeti.Nat.Partition.singletonSecondRow 1 ∨
      μ = TauCeti.Nat.Partition.ones 3 := by
  have hparts : (↑(μ.parts.sort (· ≥ ·)) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  rcases sort_parts_three μ with h | h | h
  · left; apply Nat.Partition.ext; rw [← hparts, h]; rfl
  · right; left; apply Nat.Partition.ext
    rw [← hparts, h, TauCeti.Nat.Partition.singletonSecondRow_parts]; rfl
  · right; right; apply Nat.Partition.ext; rw [← hparts, h, TauCeti.Nat.Partition.ones_parts]; rfl
private lemma sum_char_indiscrete_int : (∑ σ : Equiv.Perm (Fin 3),
    (if σ = 1 then (27 : ℤ) else if Equiv.Perm.sign σ = -1 then 9 else 3)) = 60 := by decide
private lemma sum_char_ones_int : (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) *
    (if σ = 1 then (27 : ℤ) else if Equiv.Perm.sign σ = -1 then 9 else 3)) = 6 := by decide
/-- Young-symmetrizer multiplicity of the trivial partition `[3]` (`L_3`) in `permTensor3Rep` is
`10`. -/
theorem mult_permTensor3Rep_indiscrete (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LinearMap.range ((permTensor3Rep K).asAlgebraHom
      ((Nat.Partition.indiscrete 3).youngSymmetrizer K))) = 10 := by
  have h := Representation.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer
    (permTensor3Rep K) (Nat.Partition.indiscrete 3)
  simp only [Nat.factorial, character_permTensor3Rep, TauCeti.spechtChar_indiscrete,
    Int.cast_one, one_mul] at h
  have hsum : (∑ σ : Equiv.Perm (Fin 3),
      (if σ = 1 then (27 : K) else if Equiv.Perm.sign σ = -1 then 9 else 3)) = 60 := by
    have hz := congrArg (Int.cast (R := K)) sum_char_indiscrete_int; push_cast at hz
    refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hz; split_ifs <;> norm_num
  rw [hsum] at h
  have hnat : 6 * Module.finrank K (LinearMap.range ((permTensor3Rep K).asAlgebraHom
      ((Nat.Partition.indiscrete 3).youngSymmetrizer K))) = 60 := by exact_mod_cast h
  omega
/-- Young-symmetrizer multiplicity of the sign partition `[1, 1, 1]` (`L_{1^3}`) in
`permTensor3Rep` is `1`. -/
theorem mult_permTensor3Rep_ones (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LinearMap.range ((permTensor3Rep K).asAlgebraHom
      ((TauCeti.Nat.Partition.ones 3).youngSymmetrizer K))) = 1 := by
  have h := Representation.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer
    (permTensor3Rep K) (TauCeti.Nat.Partition.ones 3)
  simp only [Nat.factorial, character_permTensor3Rep, TauCeti.spechtChar_ones] at h
  have hsum : (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : K) *
      (if σ = 1 then (27 : K) else if Equiv.Perm.sign σ = -1 then 9 else 3)) = 6 := by
    have hz := congrArg (Int.cast (R := K)) sum_char_ones_int; push_cast at hz
    refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hz; split_ifs <;> norm_num
  rw [hsum] at h
  have hnat : 6 * Module.finrank K (LinearMap.range ((permTensor3Rep K).asAlgebraHom
      ((TauCeti.Nat.Partition.ones 3).youngSymmetrizer K))) = 6 := by exact_mod_cast h
  omega
/-- Young-symmetrizer multiplicity of the standard partition `[2, 1]` (`L_{2,1}`) in
`permTensor3Rep` is `8`. -/
theorem mult_permTensor3Rep_singletonSecondRow (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LinearMap.range ((permTensor3Rep K).asAlgebraHom
      ((TauCeti.Nat.Partition.singletonSecondRow 1).youngSymmetrizer K))) = 8 := by
  have hdim := Representation.finrank_eq_sum_finrank_spechtModule_mul_finrank_range
    (permTensor3Rep K)
  have htot : Module.finrank K ((Fin 3 → Fin 3) → K) = 27 := by
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin]; norm_num
  have hc3 : (Nat.Partition.indiscrete 3).parts.card = 1 := rfl
  have hc21 : (TauCeti.Nat.Partition.singletonSecondRow 1).parts.card = 2 := by
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts]; rfl
  have hc111 : (TauCeti.Nat.Partition.ones 3).parts.card = 3 := by
    rw [TauCeti.Nat.Partition.ones_parts]; simp
  have hp_ne12 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.singletonSecondRow 1 :=
    fun h ↦ by have := congrArg (·.parts.card) h; omega
  have hp_ne13 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 :=
    fun h ↦ by have := congrArg (·.parts.card) h; omega
  have hp_ne23 : TauCeti.Nat.Partition.singletonSecondRow 1 ≠ TauCeti.Nat.Partition.ones 3 :=
    fun h ↦ by have := congrArg (·.parts.card) h; omega
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) =
      {Nat.Partition.indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
        TauCeti.Nat.Partition.ones 3} := by ext μ; simp [partition_three_cases μ]
  rw [htot, huniv, Finset.sum_insert (by simp [hp_ne12, hp_ne13]),
    Finset.sum_insert (by simp [hp_ne23]), Finset.sum_singleton,
    TauCeti.finrank_spechtModule_indiscrete 3, TauCeti.finrank_spechtModule_singletonSecondRow 1,
    TauCeti.finrank_spechtModule_ones 3, mult_permTensor3Rep_indiscrete K,
    mult_permTensor3Rep_ones K] at hdim
  omega
end ClassicalFlipAppendixB
end Papers.arxiv_2310_03816
