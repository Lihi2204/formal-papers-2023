module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasha Almughrabi, "Bergman Kernels of Two
   Dimensional Monomial Polyhedra", arXiv:2303.14268, https://arxiv.org/abs/2303.14268. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14268.MonomialPolyhedron

import PaperLib.Analysis.SeveralComplexVariables.PuncturedPolydiscKernel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Explicit Examples and Discrepancy Counterexamples for Two-Dimensional Monomial Polyhedra

This module formalizes Section 1.1 Examples 1 and 2 from
Rasha Almughrabi, *Bergman Kernels of Two Dimensional Monomial Polyhedra* (`arXiv:2303.14268v1`),
together with three explicit counterexamples documenting source discrepancies, all proved under
standard Lean axioms.

## Main declarations

* Example 1 (`\label{example8}`, `paperv3.tex:120-146`): `example1B`, `example1Domain`,
  `example1Domain_eq_rpow`, `example1Domain_eq_monomialPolyhedron`, `example1Domain_witness`,
  `isOpen_example1Domain`, `isBounded_example1Domain`, `example1B_det`, `reducedMatrix_example1B`,
  `example1Poly`, `monomialPolyNumerator_example1`, `example1_bergmanKernel`,
  `example1_bergmanKernel_diag_pos`.
* Example 2 (`\label{example9}`, `paperv3.tex:148-169`): `example2B`, `example2Domain`,
  `example2Domain_eq_rpow`, `example2Domain_eq_monomialPolyhedron`, `example2Domain_witness`,
  `isOpen_example2Domain`, `isBounded_example2Domain`, `example2B_det`, `reducedMatrix_example2B`,
  `example2Poly`, `monomialPolyNumerator_example2`, `example2_bergmanKernel`,
  `example2_bergmanKernel_diag_pos`.
* Source discrepancy counterexamples (`paperv3.tex`):
  `counterexample_nat_positive_bidisc` (lines 234, 248, 254),
  `counterexample_hartogsTriangle_one_zero` (lines 463, 747), and
  `counterexample_phiC_not_into_example1` (lines 735-745).
-/

public section

namespace Papers.arxiv_2303_14268

open Complex MeasureTheory Metric Matrix Set
open MvPolynomial (X)

/-! ### Private Helpers for Power Bounds and Tent-Coefficient Lookup -/

private lemma norm_pow_lt_iff_lt_rpow_inv {n : ℕ} (hn : n ≠ 0) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : a ^ n < b ↔ a < b ^ (1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  constructor
  · intro h
    have hpow : (a ^ n) ^ (1 / (n : ℝ)) < b ^ (1 / (n : ℝ)) :=
      Real.rpow_lt_rpow (pow_nonneg ha n) h (one_div_pos.mpr hnR)
    rwa [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_one_div_cancel hnR.ne',
      Real.rpow_one] at hpow
  · intro h
    have hpow : a ^ n < (b ^ (1 / (n : ℝ))) ^ n := pow_lt_pow_left₀ h ha hn
    rwa [← Real.rpow_natCast (b ^ (1 / (n : ℝ))) n, ← Real.rpow_mul hb,
      one_div_mul_cancel hnR.ne', Real.rpow_one] at hpow

private def tentCoeff (k r : ℤ) : ℤ :=
  if 0 ≤ r ∧ r ≤ k - 1 then 1 + r
  else if k ≤ r ∧ r ≤ 2 * k - 2 then 2 * k - (1 + r)
  else 0

private lemma polyDegCoeff_eq_tentCoeff (k r : ℤ) : polyDegCoeff k r = tentCoeff k r := by
  rw [polyDegCoeff_def]; rfl

private lemma coeff_nsmul_X_pow_mul (c a b : ℕ) (m : Fin 2 →₀ ℕ) :
    (c • (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℤ)).coeff m =
      if m 0 = a ∧ m 1 = b then (c : ℤ) else 0 := by
  rw [← natCast_zsmul, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]
  have hsingle : (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = m) ↔ m 0 = a ∧ m 1 = b := by
    refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue] at h0 h1
    exact ⟨by simpa using h0.symm, by simpa using h1.symm⟩
  simp only [hsingle, mul_ite, mul_one, mul_zero]

private lemma coeff_term_list_sum (l : List (ℕ × ℕ × ℕ)) (m : Fin 2 →₀ ℕ) :
    (l.map fun t ↦ t.2.2 • (X 0 ^ t.1 * X 1 ^ t.2.1 : MvPolynomial (Fin 2) ℤ)).sum.coeff m =
      (l.map fun t ↦ if m 0 = t.1 ∧ m 1 = t.2.1 then (t.2.2 : ℤ) else 0).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
      MvPolynomial.lcoeff_apply, coeff_nsmul_X_pow_mul, ih]

private lemma sum_ite_eq_zero_of_all {l : List (ℕ × ℕ × ℕ)} {m : Fin 2 →₀ ℕ} {B₀ B₁ : ℕ}
    (hB : l.all fun t ↦ decide (t.1 < B₀ ∧ t.2.1 < B₁)) (hm : ¬ (m 0 < B₀ ∧ m 1 < B₁)) :
    (l.map fun t ↦ if m 0 = t.1 ∧ m 1 = t.2.1 then (t.2.2 : ℤ) else 0).sum = 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hB
    have hhd : ¬ (m 0 = hd.1 ∧ m 1 = hd.2.1) := fun ⟨h0, h1⟩ ↦
      hm ⟨h0 ▸ hB.1.1, h1 ▸ hB.1.2⟩
    simp only [List.map_cons, List.sum_cons, ite_eq_right_iff.mpr (fun h ↦ False.elim (hhd h)),
      zero_add]
    exact ih hB.2

private lemma lt_pow_iff_rpow_inv_lt {n : ℕ} (hn : n ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a < b ^ n ↔ a ^ (1 / (n : ℝ)) < b := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  constructor
  · intro h
    have hpow : a ^ (1 / (n : ℝ)) < (b ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_lt_rpow ha h (one_div_pos.mpr hnR)
    rwa [← Real.rpow_natCast b n, ← Real.rpow_mul hb, mul_one_div_cancel hnR.ne',
      Real.rpow_one] at hpow
  · intro h
    have hpow : (a ^ (1 / (n : ℝ))) ^ n < b ^ n :=
      pow_lt_pow_left₀ h (Real.rpow_nonneg ha _) hn
    rwa [← Real.rpow_natCast (a ^ (1 / (n : ℝ))) n, ← Real.rpow_mul ha,
      one_div_mul_cancel hnR.ne', Real.rpow_one] at hpow

/-! ### Example 1 (`\label{example8}`, `paperv3.tex:120-146`) -/

/-- Exponent matrix `B = !![4, -1; -1, 3]` for Example 1. -/
def example1B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![4, -1], ![-1, 3]]

theorem example1B_def : example1B = Matrix.of ![![4, -1], ![-1, 3]] := by rw [example1B]

/-- The Example 1 monomial polyhedron `{z ∈ ℂ² | ‖z 0‖ ^ 4 < ‖z 1‖ ∧ ‖z 1‖ ^ 3 < ‖z 0‖}`. -/
noncomputable def example1Domain : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | ‖z 0‖ ^ 4 < ‖z 1‖ ∧ ‖z 1‖ ^ 3 < ‖z 0‖}

theorem example1Domain_def :
    example1Domain = {z : EuclideanSpace ℂ (Fin 2) | ‖z 0‖ ^ 4 < ‖z 1‖ ∧ ‖z 1‖ ^ 3 < ‖z 0‖} := by
  rw [example1Domain]

@[simp] theorem mem_example1Domain_iff (z : EuclideanSpace ℂ (Fin 2)) :
    z ∈ example1Domain ↔ ‖z 0‖ ^ 4 < ‖z 1‖ ∧ ‖z 1‖ ^ 3 < ‖z 0‖ := by
  rw [example1Domain_def]; rfl

/-- Real-power presentation `{z ∈ ℂ² | ‖z 0‖ ^ (4 : ℝ) < ‖z 1‖ < ‖z 0‖ ^ (1 / 3 : ℝ)}` of
`example1Domain`. -/
theorem example1Domain_eq_rpow :
    example1Domain =
      {z : EuclideanSpace ℂ (Fin 2) | ‖z 0‖ ^ (4 : ℝ) < ‖z 1‖ ∧ ‖z 1‖ < ‖z 0‖ ^ (1 / 3 : ℝ)} := by
  ext z
  rw [mem_example1Domain_iff, Set.mem_ofPred_eq, ← Real.rpow_natCast ‖z 0‖ 4,
    norm_pow_lt_iff_lt_rpow_inv (n := 3) (by decide) (norm_nonneg _) (norm_nonneg _)]
  norm_num

/-- Identification of `example1Domain` with `monomialPolyhedron example1B`. -/
theorem example1Domain_eq_monomialPolyhedron :
    example1Domain = monomialPolyhedron example1B := by
  ext z
  rw [mem_example1Domain_iff, mem_monomialPolyhedron_iff, Fin.forall_fin_two]
  rw [show Finset.univ.filter (fun k : Fin 2 ↦ 0 < example1B 0 k) = {0} from by
      ext k; fin_cases k <;> simp [example1B_def],
    show Finset.univ.filter (fun k : Fin 2 ↦ example1B 0 k < 0) = {1} from by
      ext k; fin_cases k <;> simp [example1B_def],
    show Finset.univ.filter (fun k : Fin 2 ↦ 0 < example1B 1 k) = {1} from by
      ext k; fin_cases k <;> simp [example1B_def],
    show Finset.univ.filter (fun k : Fin 2 ↦ example1B 1 k < 0) = {0} from by
      ext k; fin_cases k <;> simp [example1B_def]]
  simp [example1B_def]

/-- Non-vacuity witness `(1 / 2, 1 / 4) ∈ example1Domain`. -/
theorem example1Domain_witness :
    WithLp.toLp 2 ![(1 / 2 : ℂ), (1 / 4 : ℂ)] ∈ example1Domain := by
  rw [mem_example1Domain_iff]; norm_num

/-- `example1Domain` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_example1Domain : IsOpen example1Domain := by
  rw [example1Domain_eq_monomialPolyhedron]; exact isOpen_monomialPolyhedron example1B

/-- `example1Domain` is bounded in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isBounded_example1Domain : Bornology.IsBounded example1Domain := by
  refine (Complex.isBounded_piLpUnitPolydisc 2).subset fun z hz ↦ ?_
  rw [mem_example1Domain_iff] at hz
  rw [Complex.mem_piLpUnitPolydisc_iff]
  have hz0 : ‖z 0‖ < 1 := by
    by_contra hle; push Not at hle
    have hpow : ‖z 0‖ ^ 12 < ‖z 0‖ := by
      calc ‖z 0‖ ^ 12 = (‖z 0‖ ^ 4) ^ 3 := by ring
        _ < ‖z 1‖ ^ 3 := pow_lt_pow_left₀ hz.1 (pow_nonneg (norm_nonneg _) 4) (by decide)
        _ < ‖z 0‖ := hz.2
    have hge : ‖z 0‖ ≤ ‖z 0‖ ^ 12 := by simpa using pow_le_pow_right₀ hle (show 1 ≤ 12 by decide)
    linarith
  have hz1 : ‖z 1‖ < 1 := by
    by_contra hle; push Not at hle
    have hge : 1 ≤ ‖z 1‖ ^ 3 := one_le_pow₀ hle
    linarith [hz.2]
  intro i; fin_cases i <;> assumption

/-- Determinant `example1B.det = 11`. -/
theorem example1B_det : example1B.det = 11 := by
  rw [example1B_def, Matrix.det_fin_two]; norm_num

/-- Reduced matrix `reducedMatrix example1B = !![3, 1; 1, 4]`. -/
theorem reducedMatrix_example1B :
    reducedMatrix example1B = Matrix.of ![![3, 1], ![1, 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reducedMatrix_00, reducedMatrix_01, reducedMatrix_10, reducedMatrix_11, example1B_def]

/-- Explicit 41-term numerator polynomial `g(t₁, t₂) ∈ ℤ[t₁, t₂]` for Example 1. -/
noncomputable def example1Poly : MvPolynomial (Fin 2) ℤ :=
  let x₀ : MvPolynomial (Fin 2) ℤ := X 0
  let x₁ : MvPolynomial (Fin 2) ℤ := X 1
  ((7 : ℕ) • x₁ ^ 5 + (6 : ℕ) • x₁ ^ 6) +
  ((4 : ℕ) • (x₀ * x₁ ^ 2) + (16 : ℕ) • (x₀ * x₁ ^ 3) + (30 : ℕ) • (x₀ * x₁ ^ 4) +
    (24 : ℕ) • (x₀ * x₁ ^ 5) + (10 : ℕ) • (x₀ * x₁ ^ 6)) +
  ((3 : ℕ) • (x₀ ^ 2 * x₁) + (20 : ℕ) • (x₀ ^ 2 * x₁ ^ 2) + (45 : ℕ) • (x₀ ^ 2 * x₁ ^ 3) +
    (54 : ℕ) • (x₀ ^ 2 * x₁ ^ 4) + (35 : ℕ) • (x₀ ^ 2 * x₁ ^ 5) + (8 : ℕ) • (x₀ ^ 2 * x₁ ^ 6)) +
  ((12 : ℕ) • (x₀ ^ 3 * x₁) + (42 : ℕ) • (x₀ ^ 3 * x₁ ^ 2) + (80 : ℕ) • (x₀ ^ 3 * x₁ ^ 3) +
    (72 : ℕ) • (x₀ ^ 3 * x₁ ^ 4) + (40 : ℕ) • (x₀ ^ 3 * x₁ ^ 5)) +
  ((27 : ℕ) • (x₀ ^ 4 * x₁) + (70 : ℕ) • (x₀ ^ 4 * x₁ ^ 2) + (121 : ℕ) • (x₀ ^ 4 * x₁ ^ 3) +
    (70 : ℕ) • (x₀ ^ 4 * x₁ ^ 4) + (27 : ℕ) • (x₀ ^ 4 * x₁ ^ 5)) +
  ((40 : ℕ) • (x₀ ^ 5 * x₁) + (72 : ℕ) • (x₀ ^ 5 * x₁ ^ 2) + (80 : ℕ) • (x₀ ^ 5 * x₁ ^ 3) +
    (42 : ℕ) • (x₀ ^ 5 * x₁ ^ 4) + (12 : ℕ) • (x₀ ^ 5 * x₁ ^ 5)) +
  ((8 : ℕ) • x₀ ^ 6 + (35 : ℕ) • (x₀ ^ 6 * x₁) + (54 : ℕ) • (x₀ ^ 6 * x₁ ^ 2) +
    (45 : ℕ) • (x₀ ^ 6 * x₁ ^ 3) + (20 : ℕ) • (x₀ ^ 6 * x₁ ^ 4) + (3 : ℕ) • (x₀ ^ 6 * x₁ ^ 5)) +
  ((10 : ℕ) • x₀ ^ 7 + (24 : ℕ) • (x₀ ^ 7 * x₁) + (30 : ℕ) • (x₀ ^ 7 * x₁ ^ 2) +
    (16 : ℕ) • (x₀ ^ 7 * x₁ ^ 3) + (4 : ℕ) • (x₀ ^ 7 * x₁ ^ 4)) +
  ((6 : ℕ) • x₀ ^ 8 + (7 : ℕ) • (x₀ ^ 8 * x₁))

theorem example1Poly_def :
    example1Poly =
      let x₀ : MvPolynomial (Fin 2) ℤ := X 0
      let x₁ : MvPolynomial (Fin 2) ℤ := X 1
      ((7 : ℕ) • x₁ ^ 5 + (6 : ℕ) • x₁ ^ 6) +
      ((4 : ℕ) • (x₀ * x₁ ^ 2) + (16 : ℕ) • (x₀ * x₁ ^ 3) + (30 : ℕ) • (x₀ * x₁ ^ 4) +
        (24 : ℕ) • (x₀ * x₁ ^ 5) + (10 : ℕ) • (x₀ * x₁ ^ 6)) +
      ((3 : ℕ) • (x₀ ^ 2 * x₁) + (20 : ℕ) • (x₀ ^ 2 * x₁ ^ 2) + (45 : ℕ) • (x₀ ^ 2 * x₁ ^ 3) +
        (54 : ℕ) • (x₀ ^ 2 * x₁ ^ 4) + (35 : ℕ) • (x₀ ^ 2 * x₁ ^ 5) +
        (8 : ℕ) • (x₀ ^ 2 * x₁ ^ 6)) +
      ((12 : ℕ) • (x₀ ^ 3 * x₁) + (42 : ℕ) • (x₀ ^ 3 * x₁ ^ 2) + (80 : ℕ) • (x₀ ^ 3 * x₁ ^ 3) +
        (72 : ℕ) • (x₀ ^ 3 * x₁ ^ 4) + (40 : ℕ) • (x₀ ^ 3 * x₁ ^ 5)) +
      ((27 : ℕ) • (x₀ ^ 4 * x₁) + (70 : ℕ) • (x₀ ^ 4 * x₁ ^ 2) + (121 : ℕ) • (x₀ ^ 4 * x₁ ^ 3) +
        (70 : ℕ) • (x₀ ^ 4 * x₁ ^ 4) + (27 : ℕ) • (x₀ ^ 4 * x₁ ^ 5)) +
      ((40 : ℕ) • (x₀ ^ 5 * x₁) + (72 : ℕ) • (x₀ ^ 5 * x₁ ^ 2) + (80 : ℕ) • (x₀ ^ 5 * x₁ ^ 3) +
        (42 : ℕ) • (x₀ ^ 5 * x₁ ^ 4) + (12 : ℕ) • (x₀ ^ 5 * x₁ ^ 5)) +
      ((8 : ℕ) • x₀ ^ 6 + (35 : ℕ) • (x₀ ^ 6 * x₁) + (54 : ℕ) • (x₀ ^ 6 * x₁ ^ 2) +
        (45 : ℕ) • (x₀ ^ 6 * x₁ ^ 3) + (20 : ℕ) • (x₀ ^ 6 * x₁ ^ 4) +
        (3 : ℕ) • (x₀ ^ 6 * x₁ ^ 5)) +
      ((10 : ℕ) • x₀ ^ 7 + (24 : ℕ) • (x₀ ^ 7 * x₁) + (30 : ℕ) • (x₀ ^ 7 * x₁ ^ 2) +
        (16 : ℕ) • (x₀ ^ 7 * x₁ ^ 3) + (4 : ℕ) • (x₀ ^ 7 * x₁ ^ 4)) +
      ((6 : ℕ) • x₀ ^ 8 + (7 : ℕ) • (x₀ ^ 8 * x₁)) := by
  rw [example1Poly]

private def ex1Terms : List (ℕ × ℕ × ℕ) :=
  [(0, 5, 7), (0, 6, 6), (1, 2, 4), (1, 3, 16), (1, 4, 30), (1, 5, 24), (1, 6, 10),
   (2, 1, 3), (2, 2, 20), (2, 3, 45), (2, 4, 54), (2, 5, 35), (2, 6, 8), (3, 1, 12),
   (3, 2, 42), (3, 3, 80), (3, 4, 72), (3, 5, 40), (4, 1, 27), (4, 2, 70), (4, 3, 121),
   (4, 4, 70), (4, 5, 27), (5, 1, 40), (5, 2, 72), (5, 3, 80), (5, 4, 42), (5, 5, 12),
   (6, 0, 8), (6, 1, 35), (6, 2, 54), (6, 3, 45), (6, 4, 20), (6, 5, 3), (7, 0, 10),
   (7, 1, 24), (7, 2, 30), (7, 3, 16), (7, 4, 4), (8, 0, 6), (8, 1, 7)]

private lemma example1Poly_eq_list_sum :
    example1Poly =
      (ex1Terms.map fun t ↦ t.2.2 • (X 0 ^ t.1 * X 1 ^ t.2.1 : MvPolynomial (Fin 2) ℤ)).sum := by
  rw [example1Poly_def]
  simp only [ex1Terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    pow_zero, pow_one, one_mul, mul_one, add_assoc]

private lemma ex1Terms_bounds : ex1Terms.all fun t ↦ decide (t.1 < 9 ∧ t.2.1 < 7) := by decide

private lemma ex1_coeff_table :
    ∀ (a : Fin 9) (b : Fin 7),
      tentCoeff 11 (3 * (a : ℤ) + (b : ℤ) - 5) *
          tentCoeff 11 ((a : ℤ) + 4 * (b : ℤ) - 6) =
        (ex1Terms.map fun t ↦
          if (a : ℕ) = t.1 ∧ (b : ℕ) = t.2.1 then (t.2.2 : ℤ) else 0).sum := by
  decide

/-- Exact match between `monomialPolyNumerator (reducedMatrix example1B)` and `example1Poly`. -/
theorem monomialPolyNumerator_example1 :
    monomialPolyNumerator (reducedMatrix example1B) = example1Poly := by
  set A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![3, 1], ![1, 4]]
  have hAdet : A.det = 11 := by simp [A, Matrix.det_fin_two]
  have hAdet_pos : 0 < A.det := by omega
  have hB0 : (2 * A 1 0 + 2 * A 1 1 - 1).toNat = 9 := by simp [A]
  have hB1 : (2 * A 0 0 + 2 * A 0 1 - 1).toNat = 7 := by simp [A]
  rw [reducedMatrix_example1B]
  ext m
  change (monomialPolyNumerator A).coeff m = example1Poly.coeff m
  rw [monomialPolyNumerator_coeff, example1Poly_eq_list_sum, coeff_term_list_sum, hB0, hB1]
  by_cases hm : m 0 < 9 ∧ m 1 < 7
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm)),
      exponentShift_of_det_pos hAdet_pos, exponentShift_mul_swapMatR_of_det_pos hAdet_pos,
      hAdet, polyDegCoeff_eq_tentCoeff, polyDegCoeff_eq_tentCoeff]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (3 : ℤ) * (m 0 : ℤ) + 1 * (m 1 : ℤ) - 2 * 3 * 1 + 3 + 1 - 2 * 1 * 1 - 1 =
        3 * (m 0 : ℤ) + (m 1 : ℤ) - 5 := by ring
    have h2 : (1 : ℤ) * (m 0 : ℤ) + 4 * (m 1 : ℤ) - 2 * 1 * 1 + 1 + 4 - 2 * 1 * 4 - 1 =
        (m 0 : ℤ) + 4 * (m 1 : ℤ) - 6 := by ring
    rw [h1, h2]
    exact ex1_coeff_table ⟨m 0, hm.1⟩ ⟨m 1, hm.2⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)),
      sum_ite_eq_zero_of_all ex1Terms_bounds hm]

/-- Explicit closed-form Bergman kernel on `example1Domain`. -/
theorem example1_bergmanKernel {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ example1Domain) (hw : w ∈ example1Domain) :
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    Complex.bergmanKernel piLpMeasure2 example1Domain z w =
      (1 / (11 * (Real.pi : ℂ) ^ 2)) *
        (MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℂ) example1Poly) /
          ((t 1 - t 0 ^ 4) ^ 2 * (t 0 - t 1 ^ 3) ^ 2)) := by
  have hbdd : Bornology.IsBounded (monomialPolyhedron example1B) :=
    example1Domain_eq_monomialPolyhedron ▸ isBounded_example1Domain
  have hdet : 0 < example1B.det := by rw [example1B_det]; norm_num
  have hz' : z ∈ monomialPolyhedron example1B := example1Domain_eq_monomialPolyhedron ▸ hz
  have hw' : w ∈ monomialPolyhedron example1B := example1Domain_eq_monomialPolyhedron ▸ hw
  rw [example1Domain_eq_monomialPolyhedron, bergmanKernel_monomialPolyhedron_eq hbdd hdet hz' hw',
    monomialPolyNumerator_example1, reducedMatrix_example1B]
  have hAdet : (Matrix.of ![![(3 : ℤ), 1], ![1, 4]]).det = 11 := by simp [Matrix.det_fin_two]
  rw [hAdet]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat,
    div_eq_mul_inv, mul_inv]
  ring

/-- Non-vacuity check: the diagonal Bergman kernel of `example1Domain` is strictly positive at
`(1 / 2, 1 / 4)`. -/
theorem example1_bergmanKernel_diag_pos :
    let w₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℂ), (1 / 4 : ℂ)]
    0 < (Complex.bergmanKernel piLpMeasure2 example1Domain w₀ w₀).re := by
  have : piLpMeasure2.IsAddHaarMeasure := by rw [piLpMeasure2_def]; infer_instance
  exact Complex.re_bergmanKernel_self_pos isOpen_example1Domain isBounded_example1Domain
    example1Domain_witness

/-! ### Example 2 (`\label{example9}`, `paperv3.tex:148-169`) -/

/-- Exponent matrix `B = !![1, -2; -1, 4]` for Example 2. -/
def example2B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -2], ![-1, 4]]

theorem example2B_def : example2B = Matrix.of ![![1, -2], ![-1, 4]] := by rw [example2B]

/-- The Example 2 monomial polyhedron `{z ∈ ℂ² | ‖z 0‖ < ‖z 1‖ ^ 2 ∧ ‖z 1‖ ^ 4 < ‖z 0‖}`. -/
noncomputable def example2Domain : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | ‖z 0‖ < ‖z 1‖ ^ 2 ∧ ‖z 1‖ ^ 4 < ‖z 0‖}

theorem example2Domain_def :
    example2Domain = {z : EuclideanSpace ℂ (Fin 2) | ‖z 0‖ < ‖z 1‖ ^ 2 ∧ ‖z 1‖ ^ 4 < ‖z 0‖} := by
  rw [example2Domain]

@[simp] theorem mem_example2Domain_iff (z : EuclideanSpace ℂ (Fin 2)) :
    z ∈ example2Domain ↔ ‖z 0‖ < ‖z 1‖ ^ 2 ∧ ‖z 1‖ ^ 4 < ‖z 0‖ := by
  rw [example2Domain_def]; rfl

/-- Real-power presentation `{z ∈ ℂ² | ‖z 0‖ ^ (1 / 2 : ℝ) < ‖z 1‖ < ‖z 0‖ ^ (1 / 4 : ℝ)}` of
`example2Domain`. -/
theorem example2Domain_eq_rpow :
    example2Domain =
      {z : EuclideanSpace ℂ (Fin 2) |
        ‖z 0‖ ^ (1 / 2 : ℝ) < ‖z 1‖ ∧ ‖z 1‖ < ‖z 0‖ ^ (1 / 4 : ℝ)} := by
  ext z
  rw [mem_example2Domain_iff, Set.mem_ofPred_eq,
    lt_pow_iff_rpow_inv_lt (n := 2) (by decide) (norm_nonneg _) (norm_nonneg _),
    norm_pow_lt_iff_lt_rpow_inv (n := 4) (by decide) (norm_nonneg _) (norm_nonneg _)]
  norm_num

/-- Identification of `example2Domain` with `monomialPolyhedron example2B`. -/
theorem example2Domain_eq_monomialPolyhedron :
    example2Domain = monomialPolyhedron example2B := by
  ext z
  rw [mem_example2Domain_iff, mem_monomialPolyhedron_iff, Fin.forall_fin_two]
  rw [show Finset.univ.filter (fun k : Fin 2 ↦ 0 < example2B 0 k) = {0} from by
      ext k; fin_cases k <;> simp [example2B_def],
    show Finset.univ.filter (fun k : Fin 2 ↦ example2B 0 k < 0) = {1} from by
      ext k; fin_cases k <;> simp [example2B_def],
    show Finset.univ.filter (fun k : Fin 2 ↦ 0 < example2B 1 k) = {1} from by
      ext k; fin_cases k <;> simp [example2B_def],
    show Finset.univ.filter (fun k : Fin 2 ↦ example2B 1 k < 0) = {0} from by
      ext k; fin_cases k <;> simp [example2B_def]]
  simp [example2B_def]

/-- Non-vacuity witness `(1 / 4, 2 / 3) ∈ example2Domain`. -/
theorem example2Domain_witness :
    WithLp.toLp 2 ![(1 / 4 : ℂ), (2 / 3 : ℂ)] ∈ example2Domain := by
  rw [mem_example2Domain_iff]
  norm_num

/-- `example2Domain` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_example2Domain : IsOpen example2Domain := by
  rw [example2Domain_eq_monomialPolyhedron]
  exact isOpen_monomialPolyhedron example2B

/-- `example2Domain` is bounded in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isBounded_example2Domain : Bornology.IsBounded example2Domain := by
  refine (Complex.isBounded_piLpUnitPolydisc 2).subset fun z hz ↦ ?_
  rw [mem_example2Domain_iff] at hz
  rw [Complex.mem_piLpUnitPolydisc_iff]
  have hz1 : ‖z 1‖ < 1 := by
    by_contra hle
    push Not at hle
    have hpow : ‖z 1‖ ^ 4 < ‖z 1‖ ^ 2 := hz.2.trans hz.1
    have hge : ‖z 1‖ ^ 2 ≤ ‖z 1‖ ^ 4 := by
      simpa using pow_le_pow_right₀ hle (show 2 ≤ 4 by decide)
    linarith
  have hz0 : ‖z 0‖ < 1 := by
    have hsq : ‖z 1‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz1 (by decide)
    exact hz.1.trans hsq
  intro i
  fin_cases i <;> assumption

/-- Determinant `example2B.det = 2`. -/
theorem example2B_det : example2B.det = 2 := by
  rw [example2B_def, Matrix.det_fin_two]
  norm_num

/-- Reduced matrix `reducedMatrix example2B = !![4, 2; 1, 1]`. -/
theorem reducedMatrix_example2B :
    reducedMatrix example2B = Matrix.of ![![4, 2], ![1, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reducedMatrix_00, reducedMatrix_01, reducedMatrix_10, reducedMatrix_11, example2B_def]

/-- Explicit 5-term numerator polynomial `g(t₁, t₂) ∈ ℤ[t₁, t₂]` for Example 2. -/
noncomputable def example2Poly : MvPolynomial (Fin 2) ℤ :=
  X 1 ^ 8 + X 0 * X 1 ^ 4 + 4 • (X 0 * X 1 ^ 5) + X 0 * X 1 ^ 6 + X 0 ^ 2 * X 1 ^ 2

theorem example2Poly_def :
    example2Poly =
      X 1 ^ 8 + X 0 * X 1 ^ 4 + 4 • (X 0 * X 1 ^ 5) + X 0 * X 1 ^ 6 + X 0 ^ 2 * X 1 ^ 2 := by
  rw [example2Poly]

private def ex2Terms : List (ℕ × ℕ × ℕ) :=
  [(0, 8, 1), (1, 4, 1), (1, 5, 4), (1, 6, 1), (2, 2, 1)]

private lemma example2Poly_eq_list_sum :
    example2Poly =
      (ex2Terms.map fun t ↦ t.2.2 • (X 0 ^ t.1 * X 1 ^ t.2.1 : MvPolynomial (Fin 2) ℤ)).sum := by
  rw [example2Poly_def]
  simp only [ex2Terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, pow_zero, pow_one, one_mul, add_assoc]

private lemma ex2Terms_bounds : ex2Terms.all fun t ↦ decide (t.1 < 3 ∧ t.2.1 < 11) := by decide

private lemma ex2_coeff_table :
    ∀ (a : Fin 3) (b : Fin 11),
      tentCoeff 2 (4 * (a : ℤ) + (b : ℤ) - 8) *
          tentCoeff 2 (2 * (a : ℤ) + (b : ℤ) - 6) =
        (ex2Terms.map fun t ↦
          if (a : ℕ) = t.1 ∧ (b : ℕ) = t.2.1 then (t.2.2 : ℤ) else 0).sum := by
  decide

/-- Exact match between `monomialPolyNumerator (reducedMatrix example2B)` and `example2Poly`. -/
theorem monomialPolyNumerator_example2 :
    monomialPolyNumerator (reducedMatrix example2B) = example2Poly := by
  set A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![4, 2], ![1, 1]]
  have hAdet : A.det = 2 := by simp [A, Matrix.det_fin_two]
  have hAdet_pos : 0 < A.det := by omega
  have hB0 : (2 * A 1 0 + 2 * A 1 1 - 1).toNat = 3 := by simp [A]
  have hB1 : (2 * A 0 0 + 2 * A 0 1 - 1).toNat = 11 := by simp [A]
  rw [reducedMatrix_example2B]
  ext m
  change (monomialPolyNumerator A).coeff m = example2Poly.coeff m
  rw [monomialPolyNumerator_coeff, example2Poly_eq_list_sum, coeff_term_list_sum, hB0, hB1]
  by_cases hm : m 0 < 3 ∧ m 1 < 11
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm)),
      exponentShift_of_det_pos hAdet_pos, exponentShift_mul_swapMatR_of_det_pos hAdet_pos,
      hAdet, polyDegCoeff_eq_tentCoeff, polyDegCoeff_eq_tentCoeff]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (4 : ℤ) * (m 0 : ℤ) + 1 * (m 1 : ℤ) - 2 * 4 * 1 + 4 + 1 - 2 * 1 * 2 - 1 =
        4 * (m 0 : ℤ) + (m 1 : ℤ) - 8 := by ring
    have h2 : (2 : ℤ) * (m 0 : ℤ) + 1 * (m 1 : ℤ) - 2 * 1 * 2 + 2 + 1 - 2 * 2 * 1 - 1 =
        2 * (m 0 : ℤ) + (m 1 : ℤ) - 6 := by ring
    rw [h1, h2]
    exact ex2_coeff_table ⟨m 0, hm.1⟩ ⟨m 1, hm.2⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)),
      sum_ite_eq_zero_of_all ex2Terms_bounds hm]

/-- Explicit closed-form Bergman kernel on `example2Domain`. -/
theorem example2_bergmanKernel {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ example2Domain) (hw : w ∈ example2Domain) :
    let t : Fin 2 → ℂ := fun j ↦ z j * starRingEnd ℂ (w j)
    Complex.bergmanKernel piLpMeasure2 example2Domain z w =
      (t 1 ^ 8 + t 0 * t 1 ^ 4 + 4 * t 0 * t 1 ^ 5 + t 0 * t 1 ^ 6 + t 0 ^ 2 * t 1 ^ 2) /
        (2 * (Real.pi : ℂ) ^ 2 * (t 1 ^ 2 - t 0) ^ 2 * (t 0 - t 1 ^ 4) ^ 2) := by
  have hbdd : Bornology.IsBounded (monomialPolyhedron example2B) :=
    example2Domain_eq_monomialPolyhedron ▸ isBounded_example2Domain
  have hdet : 0 < example2B.det := by rw [example2B_det]; norm_num
  have hz' : z ∈ monomialPolyhedron example2B := example2Domain_eq_monomialPolyhedron ▸ hz
  have hw' : w ∈ monomialPolyhedron example2B := example2Domain_eq_monomialPolyhedron ▸ hw
  rw [example2Domain_eq_monomialPolyhedron, bergmanKernel_monomialPolyhedron_eq hbdd hdet hz' hw',
    monomialPolyNumerator_example2, reducedMatrix_example2B]
  have hAdet : (Matrix.of ![![(4 : ℤ), 2], ![1, 1]]).det = 2 := by simp [Matrix.det_fin_two]
  rw [hAdet]
  simp only [example2Poly_def, map_add, map_mul, map_pow, map_nsmul, MvPolynomial.map_X,
    MvPolynomial.eval_X, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_ofNat, div_eq_mul_inv, mul_inv]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Non-vacuity check: the diagonal Bergman kernel of `example2Domain` is strictly positive at
`(1 / 4, 2 / 3)`. -/
theorem example2_bergmanKernel_diag_pos :
    let w₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℂ), (2 / 3 : ℂ)]
    0 < (Complex.bergmanKernel piLpMeasure2 example2Domain w₀ w₀).re := by
  have : piLpMeasure2.IsAddHaarMeasure := by rw [piLpMeasure2_def]; infer_instance
  exact Complex.re_bergmanKernel_self_pos isOpen_example2Domain isBounded_example2Domain
    example2Domain_witness

/-! ### Source Discrepancy Counterexamples -/

/-- The monomial polyhedron associated with the `2 × 2` identity matrix equals the open unit
bidisc `Complex.piLpUnitPolydisc 2`. -/
theorem monomialPolyhedron_one_eq_piLpUnitPolydisc :
    monomialPolyhedron (1 : Matrix (Fin 2) (Fin 2) ℤ) = Complex.piLpUnitPolydisc 2 := by
  ext z
  rw [mem_monomialPolyhedron_iff, Complex.mem_piLpUnitPolydisc_iff]
  refine forall_congr' fun i ↦ ?_
  rw [show Finset.univ.filter (fun k : Fin 2 ↦
        0 < (1 : Matrix (Fin 2) (Fin 2) ℤ) i k) = {i} from by fin_cases i <;> decide,
    show Finset.univ.filter (fun k : Fin 2 ↦
        (1 : Matrix (Fin 2) (Fin 2) ℤ) i k < 0) = ∅ from by fin_cases i <;> decide]
  simp

/-- Counterexample to restricting the Theorem 2 index set `ℕ²` to positive integers `1 ≤ γ₀` and
`1 ≤ γ₁`: on the bidisc `monomialPolyhedron 1`, the Bergman kernel at `(0, 0)` is
`(Real.pi ^ 2)⁻¹ ≠ 0`, whereas the positive-integer-indexed sum evaluates to `0` at `(0, 0)`. -/
theorem counterexample_nat_positive_bidisc :
    let B : Matrix (Fin 2) (Fin 2) ℤ := 1
    let A := reducedMatrix B
    let z₀ : EuclideanSpace ℂ (Fin 2) := 0
    let t : Fin 2 → ℂ := fun j ↦ z₀ j * starRingEnd ℂ (z₀ j)
    let gPos : ℂ := ∑' γ : {γ : ℕ × ℕ // 1 ≤ γ.1 ∧ 1 ≤ γ.2},
      ((polyDegCoeff A.det (exponentShift A ![(γ.1.1 : ℤ), (γ.1.2 : ℤ)]) *
        polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ.1.1 : ℤ), (γ.1.2 : ℤ)]) :
          ℤ) : ℂ) * (t 0 ^ γ.1.1 * t 1 ^ γ.1.2)
    z₀ ∈ monomialPolyhedron B ∧
      monomialPolyhedron B = Complex.piLpUnitPolydisc 2 ∧
      Complex.bergmanKernel piLpMeasure2 (monomialPolyhedron B) z₀ z₀ =
        ((Real.pi : ℂ) ^ 2)⁻¹ ∧
      gPos / ((Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
        (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
        (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2) = 0 ∧
      Complex.bergmanKernel piLpMeasure2 (monomialPolyhedron B) z₀ z₀ ≠
        gPos / ((Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
          (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
          (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2) := by
  intro B A z₀ t gPos
  have hmem : z₀ ∈ monomialPolyhedron B := by
    rw [monomialPolyhedron_one_eq_piLpUnitPolydisc, Complex.mem_piLpUnitPolydisc_iff]; simp [z₀]
  have hker : Complex.bergmanKernel piLpMeasure2 (monomialPolyhedron B) z₀ z₀ =
      ((Real.pi : ℂ) ^ 2)⁻¹ := by
    rw [monomialPolyhedron_one_eq_piLpUnitPolydisc, piLpMeasure2_def]
    exact Complex.bergmanKernel_piLpUnitPolydisc_zero 2
  have hgPos : gPos = 0 := by
    have hzero : ∀ γ : {γ : ℕ × ℕ // 1 ≤ γ.1 ∧ 1 ≤ γ.2},
        ((polyDegCoeff A.det (exponentShift A ![(γ.1.1 : ℤ), (γ.1.2 : ℤ)]) *
          polyDegCoeff A.det (exponentShift (A * swapMatR) ![(γ.1.1 : ℤ), (γ.1.2 : ℤ)]) :
            ℤ) : ℂ) * (t 0 ^ γ.1.1 * t 1 ^ γ.1.2) = 0 := fun γ ↦ by
      have ht0 : t 0 = 0 := by simp [t, z₀]
      have hg0 : γ.1.1 ≠ 0 := by omega
      simp [ht0, zero_pow hg0]
    simp only [gPos, hzero, tsum_zero]
  have hrat : gPos / ((Real.pi : ℂ) ^ 2 * (A.det : ℂ) *
      (t 1 ^ (A 0 1).natAbs - t 0 ^ (A 1 1).natAbs) ^ 2 *
      (t 0 ^ (A 1 0).natAbs - t 1 ^ (A 0 0).natAbs) ^ 2) = 0 := by rw [hgPos, zero_div]
  have hne_zero : ((Real.pi : ℂ) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  refine ⟨hmem, monomialPolyhedron_one_eq_piLpUnitPolydisc, hker, hrat, ?_⟩
  rw [hker, hrat]; exact hne_zero

/-- Counterexample for `k₁ = 1, k₂ = 0`: `generalizedHartogsTriangle 1 0` is empty (with
identically vanishing Bergman kernel), whereas the unified quotient model
`quotientModelDomain 1 0 = Complex.piLpPuncturedPolydisc {1}` is nonempty at `p₀ = (0, 1 / 2)`
with nonzero Bergman kernel `16 / (9 * π²)` matching `bergmanKernel_quotientModelDomain`. -/
theorem counterexample_hartogsTriangle_one_zero :
    let p₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (1 / 2 : ℂ)]
    let t : Fin 2 → ℂ := fun j ↦ p₀ j * starRingEnd ℂ (p₀ j)
    generalizedHartogsTriangle 1 0 = ∅ ∧
      (∀ z w : EuclideanSpace ℂ (Fin 2),
        Complex.bergmanKernel piLpMeasure2 (generalizedHartogsTriangle 1 0) z w = 0) ∧
      quotientModelDomain 1 0 = Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) ∧
      p₀ ∈ quotientModelDomain 1 0 ∧
      Complex.bergmanKernel piLpMeasure2 (quotientModelDomain 1 0) p₀ p₀ =
        (16 : ℂ) / (9 * (Real.pi : ℂ) ^ 2) ∧
      Complex.bergmanKernel piLpMeasure2 (quotientModelDomain 1 0) p₀ p₀ ≠ 0 ∧
      (∑ β₀ ∈ Finset.range (2 * 1 - 1), ∑ β₁ ∈ Finset.range (2 * 0 + 1),
        ((polyDegCoeff 1 β₀ *
          polyDegCoeff 1 ((1 : ℤ) * β₁ + β₀ * 0 + 1 + 0 - 1 - 2 * 1 * 0) : ℤ) : ℂ) *
          (t 0 ^ β₀ * t 1 ^ β₁)) /
        ((Real.pi : ℂ) ^ 2 * (1 : ℂ) * (t 1 ^ 0 - t 0 ^ 1) ^ 2 * (1 - t 1) ^ 2) =
        (16 : ℂ) / (9 * (Real.pi : ℂ) ^ 2) := by
  intro p₀ t
  have hp₀_mem : p₀ ∈ Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) := by
    rw [Complex.mem_piLpPuncturedPolydisc_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p₀], fun i hi ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hi]
    norm_num [p₀]
  have hdom : quotientModelDomain 1 0 = Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) :=
    quotientModelDomain_zero_eq_puncturedPolydisc one_pos
  have hp₀ : p₀ ∈ quotientModelDomain 1 0 := hdom ▸ hp₀_mem
  have hker : Complex.bergmanKernel piLpMeasure2 (quotientModelDomain 1 0) p₀ p₀ =
      (16 : ℂ) / (9 * (Real.pi : ℂ) ^ 2) := by
    rw [hdom, piLpMeasure2_def,
      Complex.bergmanKernel_piLpPuncturedPolydisc ({1} : Set (Fin 2)) hp₀_mem hp₀_mem,
      Fin.prod_univ_two]
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, sub_zero,
      one_pow, mul_one, map_div₀, map_one, map_ofNat]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hne : (16 : ℂ) / (9 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hformula := bergmanKernel_quotientModelDomain (k₁ := 1) (k₂ := 0) one_pos
    (by decide) hp₀ hp₀
  refine ⟨generalizedHartogsTriangle_zero_eq_empty 1, fun z w ↦ ?_, hdom, hp₀, hker, ?_, ?_⟩
  · rw [generalizedHartogsTriangle_zero_eq_empty 1]
    exact Complex.bergmanKernel_of_notMem_right _ z (Set.notMem_empty w)
  · rwa [hker]
  · simpa [t] using hformula.symm.trans hker

/-- Counterexample showing `monomialMap example1B.adjugate` does not map `𝔻 × 𝔻*` into
`example1Domain`: at `p = (0, 1 / 2) ∈ Complex.piLpPuncturedPolydisc {1}`,
`monomialMap example1B.adjugate p = 0 ∉ example1Domain`. -/
theorem counterexample_phiC_not_into_example1 :
    let C : Matrix (Fin 2) (Fin 2) ℤ := example1B.adjugate
    let p : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (1 / 2 : ℂ)]
    p ∈ Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) ∧
      monomialMap C p = 0 ∧
      monomialMap C p ∉ example1Domain := by
  intro C p
  have hp_mem : p ∈ Complex.piLpPuncturedPolydisc ({1} : Set (Fin 2)) := by
    rw [Complex.mem_piLpPuncturedPolydisc_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], fun i hi ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hi]
    norm_num [p]
  have hmap : monomialMap C p = 0 := by
    ext i
    fin_cases i <;>
      simp [monomialMap_apply, C, p, example1B_def, Matrix.adjugate_fin_two]
  have hnot : monomialMap C p ∉ example1Domain := by
    intro hmem
    rw [hmap, mem_example1Domain_iff] at hmem
    norm_num at hmem
  exact ⟨hp_mem, hmap, hnot⟩

end Papers.arxiv_2303_14268
