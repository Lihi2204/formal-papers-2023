module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Akshar S. Nair, Gregory
   K. Sankaran, Ali K. Uncu, "Lazard-style CAD and Equational Constraints", arXiv:2302.05813,
   https://arxiv.org/abs/2302.05813, DOI: https://doi.org/10.1145/3597066.3597090. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05813.SingleEC
public import Papers.arxiv_2302_05813.MultipleEC
public import Papers.arxiv_2302_05813.Complexity

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.RingTheory.MvPolynomial.Lazard.Evaluation
import TauCeti.RingTheory.MvPolynomial.Lazard.Valuation
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Worked Examples and Unconditional Non-Vacuity Witnesses

This module formalizes all worked examples from Davenport–Nair–Sankaran–Uncu (`arXiv:2302.05813`,
Examples 1–7 and Section 6) and proves unconditional non-degenerate joint-hypothesis non-vacuity
witnesses directly invoking Theorems 1–8, Proposition 2, and all 9 entries of Table 1 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `example1_explicitCurtain`, `example1_implicitCurtain`: Example 1 (`eg:EC_IMC`, `main.tex:270`).
* `example2_univariate`, `example2_bivariate`: Example 2 (`main.tex:361`).
* `example3_variableOrder`: Example 3 (`main.tex:371`).
* `example4_lazardResidue`: Example 4 (`main.tex:449`).
* `example5_pointCurtains`, `example5_nonPointCurtain`: Example 5 (`eg:Point_nonpoint`,
  `main.tex:681`).
* `example6_nonpoint_resultants`: Example 6 (`ex:nonpointcurtain`, `main.tex:694`).
* `example7_point_resultants`: Example 7 (`ex:pointcurtain`, `main.tex:704`).
* `example_sec6_dolzmann`: Section 6 worked example (`sec:Examples`, `main.tex:892-929`).
* `nonvacuity_theorems_1_2_3_4_6_7_8`: joint non-degenerate witness on `y² - (x² + 1)` and `y`
  over `ℝ` instantiating Theorems 1, 2, 3, 4, 6, 7, and 8 (including genuine `TauCeti.IsCAD 2 𝓒`).
* `nonvacuity_prop2_and_thm5`: joint non-degenerate witness on `x - yz` and `z - x` instantiating
  Proposition 2 and Theorem 5.
* `nonvacuity_table1_complexity`: joint non-degenerate witness instantiating all 9 Table 1
  complexity bounds on a concrete `(2, 2)` polynomial set.
-/

public section

open Polynomial Set TauCeti

namespace Papers.arxiv_2302_05813

/-! ### Helper Lemmas for Concrete Computations -/

private theorem resultant_linear_linear {R : Type*} [CommRing R] (a b c d : R) :
    (C a * X + C b).resultant (C c * X + C d) 1 1 = a * d - b * c := by
  rw [Polynomial.resultant, Matrix.det_fin_two]
  simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases]
  norm_num [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  ring

private theorem toPolyLast_X_last {R : Type*} [CommRing R] {n : ℕ} :
    toPolyLast (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) = X := by
  rw [toPolyLast_eq, MvPolynomial.rename_X, finSuccEquivLast_last,
    MvPolynomial.optionEquivLeft_X_none]

private theorem toPolyLast_X_castSucc {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    toPolyLast (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) R) =
      C (MvPolynomial.X i) := by
  rw [toPolyLast_eq, MvPolynomial.rename_X, finSuccEquivLast_castSucc,
    MvPolynomial.optionEquivLeft_X_some]

private theorem toPolyLast_fin3_X :
    toPolyLast (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) = C (MvPolynomial.X 0) ∧
    toPolyLast (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) = C (MvPolynomial.X 1) ∧
    toPolyLast (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) = X :=
  ⟨toPolyLast_X_castSucc 0, toPolyLast_X_castSucc 1, toPolyLast_X_last⟩

private theorem nsmul_coe_toLex_single {n : ℕ} (k : ℕ) (i : Fin n) :
    k • ((toLex (Finsupp.single i 1) : Lex (Fin n →₀ ℕ)) : WithTop (Lex (Fin n →₀ ℕ))) =
      (toLex (Finsupp.single i k) : Lex (Fin n →₀ ℕ)) := by
  rw [← WithTop.coe_nsmul]
  congr 1
  apply ofLex.injective
  change k • Finsupp.single i 1 = Finsupp.single i k
  ext j
  simp [Finsupp.single_apply]

private theorem natDegree_C_mul_X_add_C {R : Type*} [CommRing R] [NoZeroDivisors R]
    {a : R} (ha : a ≠ 0) (b : R) :
    (C a * X + C b).natDegree = 1 := by
  have : Nontrivial R := ⟨⟨a, 0, ha⟩⟩
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  · rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X, Polynomial.natDegree_C]
    exact zero_lt_one

private theorem eval_snoc_X_last {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R) (y : R) :
    MvPolynomial.eval (Fin.snoc α y) (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) =
      y := by
  rw [MvPolynomial.eval_X]
  exact Fin.snoc_last (α := fun _ ↦ R) y α

private theorem eval_snoc_X_castSucc {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R) (y : R)
    (i : Fin n) :
    MvPolynomial.eval (Fin.snoc α y) (MvPolynomial.X i.castSucc : MvPolynomial (Fin (n + 1)) R) =
      α i := by
  rw [MvPolynomial.eval_X]
  exact Fin.snoc_castSucc (α := fun _ ↦ R) y α i

/-! ### Worked Examples 1–7 and Section 6 Example -/

/-- **Example 1 (Explicit Curtain)** (`eg:EC_IMC`, `main.tex:273`):
`f(x, y, z) = x y² - y² - x z + z = (x - 1)(y² - z)` has an explicit curtain over `{x = 1}`,
in particular at `(1, 0)`, and this curtain is not a point curtain. -/
theorem example1_explicitCurtain :
    let f : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 ^ 2 -
        MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 2
    f = (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2) ∧
    HasCurtainAt f {α : Fin 2 → ℝ | α 0 = 1} ∧
    HasCurtainAt f {![1, 0]} ∧
    ¬ HasPointCurtainAt f ![1, 0] := by
  let f : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 ^ 2 -
      MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 2
  have hfac : f = (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2) := by
    dsimp only [f]; ring
  have hcurt : HasCurtainAt f {α : Fin 2 → ℝ | α 0 = 1} := by
    rw [hasCurtainAt_iff]
    intro α hα y
    rw [hfac, map_mul, map_sub, map_one]
    have h0 : MvPolynomial.eval (Fin.snoc α y) (MvPolynomial.X (0 : Fin 3)) = α 0 :=
      eval_snoc_X_castSucc α y 0
    rw [h0, hα, sub_self, zero_mul]
  refine ⟨hfac, hcurt, hcurt.mono fun α hα ↦ by simpa [mem_singleton_iff] using congrFun hα 0, ?_⟩
  rw [hasPointCurtainAt_iff]
  rintro ⟨-, U, hU, hmem, huniq⟩
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU ![1, 0] hmem
  let β : Fin 2 → ℝ := ![1, ε / 2]
  have hβU : β ∈ U := hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · simp [β, hε]
    · simp only [β, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        dist_zero_right, Real.norm_eq_abs]
      rw [abs_of_pos (half_pos hε)]
      linarith)
  have hβne : β ≠ ![1, 0] := by
    intro h
    have := congrFun h 1
    simp only [β, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  exact huniq β hβU hβne
    (hasCurtainAt_iff.mpr fun γ hγ y ↦
      hasCurtainAt_iff.mp hcurt γ (by rw [mem_singleton_iff.mp hγ]; rfl) y)

/-- **Example 1 (Implicit Point Curtain)** (`eg:EC_IMC`, `main.tex:275, 687`):
`f(x, y, z) = x² + y z` has a point curtain at `(0, 0)`, and this curtain is implicit: no nonzero
polynomial `g ∈ ℝ[x, y]` vanishing at `(0, 0)` divides `f` in `ℝ[x, y][z]`. -/
theorem example1_implicitCurtain :
    let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2
    HasPointCurtainAt f 0 ∧
    ∀ g : MvPolynomial (Fin 2) ℝ, g ≠ 0 → MvPolynomial.eval 0 g = 0 →
      ¬ (C g ∣ toPolyLast f) := by
  let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2
  have hf_poly : toPolyLast f = C (MvPolynomial.X 1) * X + C (MvPolynomial.X 0 ^ 2) := by
    obtain ⟨h0, h1, h2⟩ := toPolyLast_fin3_X
    simp only [f, map_add, map_pow, map_mul, h0, h1, h2]
    rw [← map_pow]
    ring
  refine ⟨hasPointCurtainAt_iff.mpr ⟨?_, Set.univ, isOpen_univ, trivial, ?_⟩, ?_⟩
  · rw [hasCurtainAt_iff]
    intro α hα y
    rw [mem_singleton_iff.mp hα, map_add, map_pow, map_mul]
    change
      MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) y) (MvPolynomial.X (0 : Fin 2).castSucc) ^ 2 +
      MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) y) (MvPolynomial.X (1 : Fin 2).castSucc) *
        MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) y) (MvPolynomial.X (Fin.last 2)) = 0
    rw [eval_snoc_X_castSucc, eval_snoc_X_castSucc, eval_snoc_X_last]
    simp
  · intro β _ hβne hβcurt
    have h0 := hasCurtainAt_iff.mp hβcurt β rfl 0
    have h1 := hasCurtainAt_iff.mp hβcurt β rfl 1
    have hev (y : ℝ) : MvPolynomial.eval (Fin.snoc β y) f = β 0 ^ 2 + β 1 * y := by
      simp only [f, map_add, map_pow, map_mul]
      change MvPolynomial.eval (Fin.snoc β y) (MvPolynomial.X (0 : Fin 2).castSucc) ^ 2 +
        MvPolynomial.eval (Fin.snoc β y) (MvPolynomial.X (1 : Fin 2).castSucc) *
          MvPolynomial.eval (Fin.snoc β y) (MvPolynomial.X (Fin.last 2)) = _
      rw [eval_snoc_X_castSucc, eval_snoc_X_castSucc, eval_snoc_X_last]
    rw [hev 0] at h0; rw [hev 1] at h1
    have hβ0 : β 0 = 0 := by nlinarith
    have hβ1 : β 1 = 0 := by nlinarith
    apply hβne
    ext i
    fin_cases i
    · exact hβ0
    · exact hβ1
  · intro g hg_ne hg0 ⟨q, hq⟩
    have hq1 : (toPolyLast f).coeff 1 = g * q.coeff 1 := by
      rw [hq, Polynomial.coeff_C_mul]
    have hq0 : (toPolyLast f).coeff 0 = g * q.coeff 0 := by
      rw [hq, Polynomial.coeff_C_mul]
    rw [hf_poly] at hq1 hq0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C] at hq1 hq0
    norm_num at hq1 hq0
    have hq1_ne : q.coeff 1 ≠ 0 := by
      intro h; rw [h, mul_zero] at hq1
      exact MvPolynomial.X_ne_zero (1 : Fin 2) hq1
    have hq0_ne : q.coeff 0 ≠ 0 := by
      intro h; rw [h, mul_zero] at hq0
      exact pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 2)) hq0
    have hd0 : g.degreeOf 0 = 0 := by
      have h := congrArg (MvPolynomial.degreeOf (0 : Fin 2)) hq1
      rw [degreeOf_mul_eq hg_ne hq1_ne 0, MvPolynomial.degreeOf_X] at h
      simp at h
      omega
    have hd1 : g.degreeOf 1 = 0 := by
      have h := congrArg (MvPolynomial.degreeOf (1 : Fin 2)) hq0
      rw [degreeOf_mul_eq hg_ne hq0_ne 1, pow_two,
        degreeOf_mul_eq (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 0) 1,
        MvPolynomial.degreeOf_X] at h
      simp at h
      omega
    have hg_const : g = MvPolynomial.C (MvPolynomial.eval 0 g) := by
      ext m
      by_cases hm : m = 0
      · subst hm
        simp only [MvPolynomial.coeff_C, ↓reduceIte, MvPolynomial.eval_zero]
        rfl
      · simp only [MvPolynomial.coeff_C, Ne.symm hm, ↓reduceIte]
        by_contra hcoeff
        have hmem : m ∈ g.support := MvPolynomial.mem_support_iff.mpr hcoeff
        have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero
          (hd0 ▸ MvPolynomial.le_degreeOf_of_mem_support 0 hmem)
        have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero
          (hd1 ▸ MvPolynomial.le_degreeOf_of_mem_support 1 hmem)
        apply hm
        ext i; fin_cases i <;> assumption
    rw [hg0, map_zero] at hg_const
    exact hg_ne hg_const

/-- **Example 2 (Univariate)** (`main.tex:361-363`):
for `f(x₁) = x₁³ - 2 x₁² + x₁ = x₁ (x₁ - 1)²`, `ν₀(f) = 1`, `ν₁(f) = 2`, and `ν_x(f) = 0` for
all `x ≠ 0, 1`. -/
theorem example2_univariate :
    let f : MvPolynomial (Fin 1) ℝ :=
      MvPolynomial.X 0 ^ 3 - 2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0
    lexLeastVal f ![0] = (toLex (Finsupp.single (0 : Fin 1) 1) : Lex (Fin 1 →₀ ℕ)) ∧
    lexLeastVal f ![1] = (toLex (Finsupp.single (0 : Fin 1) 2) : Lex (Fin 1 →₀ ℕ)) ∧
    ∀ x : ℝ, x ≠ 0 → x ≠ 1 → lexLeastVal f ![x] = 0 := by
  let f : MvPolynomial (Fin 1) ℝ :=
    MvPolynomial.X 0 ^ 3 - 2 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0
  have hfac : f = MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) ^ 2 := by dsimp only [f]; ring
  refine ⟨?_, ?_, ?_⟩
  · change f.lazardValuation ![0] = _
    rw [hfac, MvPolynomial.lazardValuation_mul, MvPolynomial.lazardValuation_pow]
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ).lazardValuation ![0] =
        toLex (Finsupp.single (0 : Fin 1) 1) := by
      simpa using MvPolynomial.lazardValuation_X_sub_C (R := ℝ) ![0] (0 : Fin 1)
    have h2 : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) ℝ).lazardValuation ![0] = 0 := by
      rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp
    rw [h1, h2]
    simp
  · change f.lazardValuation ![1] = _
    rw [hfac, MvPolynomial.lazardValuation_mul, MvPolynomial.lazardValuation_pow]
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ).lazardValuation ![1] = 0 := by
      rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp
    have h2 : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) ℝ).lazardValuation ![1] =
        toLex (Finsupp.single (0 : Fin 1) 1) := by
      simpa using MvPolynomial.lazardValuation_X_sub_C (R := ℝ) ![1] (0 : Fin 1)
    rw [h1, h2, zero_add]
    exact nsmul_coe_toLex_single 2 (0 : Fin 1)
  · intro x hx0 hx1
    change f.lazardValuation ![x] = 0
    rw [MvPolynomial.lazardValuation_eq_zero_iff, hfac]
    simp [sub_eq_zero, hx0, hx1]

/-- **Example 2 (Bivariate)** (`main.tex:364-366`):
for `f(x₁, x₂) = x₁ (x₂ - 1)²`, `ν_{(0, 0)}(f) = (1, 0)`, `ν_{(2, 1)}(f) = (0, 2)`,
`ν_{(0, 1)}(f) = (1, 2)`, and `ν_{(x₁, x₂)}(f) = (0, 0)` whenever `x₁ ≠ 0` and `x₂ ≠ 1`. -/
theorem example2_bivariate :
    let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * (MvPolynomial.X 1 - 1) ^ 2
    lexLeastVal f ![0, 0] = (toLex (Finsupp.single (0 : Fin 2) 1) : Lex (Fin 2 →₀ ℕ)) ∧
    lexLeastVal f ![2, 1] = (toLex (Finsupp.single (1 : Fin 2) 2) : Lex (Fin 2 →₀ ℕ)) ∧
    lexLeastVal f ![0, 1] =
      (toLex (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2) : Lex (Fin 2 →₀ ℕ)) ∧
    ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 1 → lexLeastVal f ![x₁, x₂] = 0 := by
  let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * (MvPolynomial.X 1 - 1) ^ 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change f.lazardValuation ![0, 0] = _
    rw [MvPolynomial.lazardValuation_mul, MvPolynomial.lazardValuation_pow]
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).lazardValuation ![0, 0] =
        toLex (Finsupp.single (0 : Fin 2) 1) := by
      simpa using MvPolynomial.lazardValuation_X_sub_C (R := ℝ) ![0, 0] (0 : Fin 2)
    have h2 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℝ).lazardValuation ![0, 0] = 0 := by
      rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp
    rw [h1, h2]; simp
  · change f.lazardValuation ![2, 1] = _
    rw [MvPolynomial.lazardValuation_mul, MvPolynomial.lazardValuation_pow]
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).lazardValuation ![2, 1] = 0 := by
      rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp
    have h2 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℝ).lazardValuation ![2, 1] =
        toLex (Finsupp.single (1 : Fin 2) 1) := by
      simpa using MvPolynomial.lazardValuation_X_sub_C (R := ℝ) ![2, 1] (1 : Fin 2)
    rw [h1, h2, zero_add]
    exact nsmul_coe_toLex_single 2 (1 : Fin 2)
  · change f.lazardValuation ![0, 1] = _
    rw [MvPolynomial.lazardValuation_mul, MvPolynomial.lazardValuation_pow]
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).lazardValuation ![0, 1] =
        toLex (Finsupp.single (0 : Fin 2) 1) := by
      simpa using MvPolynomial.lazardValuation_X_sub_C (R := ℝ) ![0, 1] (0 : Fin 2)
    have h2 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℝ).lazardValuation ![0, 1] =
        toLex (Finsupp.single (1 : Fin 2) 1) := by
      simpa using MvPolynomial.lazardValuation_X_sub_C (R := ℝ) ![0, 1] (1 : Fin 2)
    rw [h1, h2, nsmul_coe_toLex_single 2 (1 : Fin 2), ← WithTop.coe_add]
    congr 1
  · intro x₁ x₂ hx₁ hx₂
    change f.lazardValuation ![x₁, x₂] = 0
    rw [MvPolynomial.lazardValuation_eq_zero_iff]
    simp [f, sub_eq_zero, hx₁, hx₂]

/-- **Example 3 (Variable-Order Dependence of Lex-Least Valuation)** (`main.tex:371-373`):
for `f(x, y, z, w) = x² + y² z - 2 y z² + z w`, `α₁ = (0, 1, 0, 1)` and `α₂ = (0, 0, 1, 0)`:
- under `x ≺ y ≺ z ≺ w`: `ν_{α₁}(f) = (0, 0, 1, 0)` and `ν_{α₂}(f) = (0, 0, 0, 1)`;
- under `x ≺ z ≺ y ≺ w` (swapping variables `1` and `2`): `ν_{α₁'}(f') = (0, 1, 0, 0)` and
  `ν_{α₂'}(f') = (0, 0, 0, 1)`. -/
theorem example3_variableOrder :
    let f : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
        2 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3
    let f' : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1 -
        2 * MvPolynomial.X 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 3
    lexLeastVal f ![0, 1, 0, 1] = (toLex (Finsupp.single (2 : Fin 4) 1) : Lex (Fin 4 →₀ ℕ)) ∧
    lexLeastVal f ![0, 0, 1, 0] = (toLex (Finsupp.single (3 : Fin 4) 1) : Lex (Fin 4 →₀ ℕ)) ∧
    lexLeastVal f' ![0, 0, 1, 1] = (toLex (Finsupp.single (1 : Fin 4) 1) : Lex (Fin 4 →₀ ℕ)) ∧
    lexLeastVal f' ![0, 1, 0, 0] = (toLex (Finsupp.single (3 : Fin 4) 1) : Lex (Fin 4 →₀ ℕ)) := by
  let f : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
      2 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3
  let f' : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1 -
      2 * MvPolynomial.X 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 3
  have hlex_lt {i j : Fin 4} {k l : ℕ} (hij : j < i) (hl : 0 < l) :
      ((toLex (Finsupp.single i k) : Lex (Fin 4 →₀ ℕ)) : WithTop (Lex (Fin 4 →₀ ℕ))) <
        (toLex (Finsupp.single j l) : Lex (Fin 4 →₀ ℕ)) := by
    rw [WithTop.coe_lt_coe]
    refine ⟨j, fun m hm ↦ ?_, ?_⟩
    · simp [ne_of_lt (lt_trans hm hij), ne_of_lt hm]
    · simp [ne_of_lt hij, hl]
  have hval_X {α : Fin 4 → ℝ} {i : Fin 4} (hα : α i = 0) :
      (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single i 1) := by
    simpa [hα] using MvPolynomial.lazardValuation_X_sub_C (R := ℝ) α i
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `f` at `(0, 1, 0, 1)`: write `f = (y² - 2yz + w) * z + x²`.
    let α : Fin 4 → ℝ := ![0, 1, 0, 1]
    have hsplit : f = (MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 3) * MvPolynomial.X 2 + MvPolynomial.X 0 ^ 2 := by
      dsimp only [f]; ring
    change f.lazardValuation α = _
    rw [hsplit]
    have h1 : ((MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 3) * MvPolynomial.X 2 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (2 : Fin 4) 1) := by
      rw [MvPolynomial.lazardValuation_mul, hval_X (i := 2) rfl]
      have hnz : (MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ).lazardValuation α = 0 := by
        rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp [α]
      rw [hnz, zero_add]
    have h2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (0 : Fin 4) 2) := by
      rw [MvPolynomial.lazardValuation_pow, hval_X (i := 0) rfl]
      exact nsmul_coe_toLex_single 2 (0 : Fin 4)
    rw [MvPolynomial.lazardValuation_add_of_lt
      (by rw [h1, h2]; exact hlex_lt (by decide) (by norm_num)), h1]
  · -- `f` at `(0, 0, 1, 0)`: `f = z * w + (x² + y * (y * z - 2 * z²))`.
    let α : Fin 4 → ℝ := ![0, 0, 1, 0]
    have hsplit : f = MvPolynomial.X 2 * MvPolynomial.X 3 +
        (MvPolynomial.X 1 * (MvPolynomial.X 1 * MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2) +
          MvPolynomial.X 0 ^ 2) := by
      dsimp only [f]; ring
    change f.lazardValuation α = _
    rw [hsplit]
    have h1 : (MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (3 : Fin 4) 1) := by
      rw [MvPolynomial.lazardValuation_mul, hval_X (i := 3) rfl]
      have hnz : (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℝ).lazardValuation α = 0 := by
        rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp [α]
      rw [hnz, zero_add]
    have hy : (MvPolynomial.X 1 * (MvPolynomial.X 1 * MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2) :
        MvPolynomial (Fin 4) ℝ).lazardValuation α = toLex (Finsupp.single (1 : Fin 4) 1) := by
      rw [MvPolynomial.lazardValuation_mul, hval_X (i := 1) rfl]
      have hnz : (MvPolynomial.X 1 * MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 :
          MvPolynomial (Fin 4) ℝ).lazardValuation α = 0 := by
        rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp [α]
      rw [hnz, add_zero]
    have hx : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (0 : Fin 4) 2) := by
      rw [MvPolynomial.lazardValuation_pow, hval_X (i := 0) rfl]
      exact nsmul_coe_toLex_single 2 (0 : Fin 4)
    have h2 : (MvPolynomial.X 1 * (MvPolynomial.X 1 * MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2) +
        MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (1 : Fin 4) 1) :=
      (MvPolynomial.lazardValuation_add_of_lt
        (by rw [hy, hx]; exact hlex_lt (by decide) (by norm_num))).trans hy
    rw [MvPolynomial.lazardValuation_add_of_lt
      (by rw [h1, h2]; exact hlex_lt (by decide) (by norm_num)), h1]
  · -- `f'` at `(0, 0, 1, 1)`: `f' = (y² - 2yz + w) * z + x²` where `z = X 1`, `y = X 2`.
    let α : Fin 4 → ℝ := ![0, 0, 1, 1]
    have hsplit : f' = (MvPolynomial.X 2 ^ 2 - 2 * MvPolynomial.X 2 * MvPolynomial.X 1 +
        MvPolynomial.X 3) * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 := by
      dsimp only [f']; ring
    change f'.lazardValuation α = _
    rw [hsplit]
    have h1 : ((MvPolynomial.X 2 ^ 2 - 2 * MvPolynomial.X 2 * MvPolynomial.X 1 +
        MvPolynomial.X 3) * MvPolynomial.X 1 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (1 : Fin 4) 1) := by
      rw [MvPolynomial.lazardValuation_mul, hval_X (i := 1) rfl]
      have hnz : (MvPolynomial.X 2 ^ 2 - 2 * MvPolynomial.X 2 * MvPolynomial.X 1 +
          MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ).lazardValuation α = 0 := by
        rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp [α]
      rw [hnz, zero_add]
    have h2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (0 : Fin 4) 2) := by
      rw [MvPolynomial.lazardValuation_pow, hval_X (i := 0) rfl]
      exact nsmul_coe_toLex_single 2 (0 : Fin 4)
    rw [MvPolynomial.lazardValuation_add_of_lt
      (by rw [h1, h2]; exact hlex_lt (by decide) (by norm_num)), h1]
  · -- `f'` at `(0, 1, 0, 0)`: `f' = z * w + (y * (y * z - 2 * z²) + x²)` (`z = X 1`, `y = X 2`).
    let α : Fin 4 → ℝ := ![0, 1, 0, 0]
    have hsplit : f' = MvPolynomial.X 1 * MvPolynomial.X 3 +
        (MvPolynomial.X 2 * (MvPolynomial.X 2 * MvPolynomial.X 1 - 2 * MvPolynomial.X 1 ^ 2) +
          MvPolynomial.X 0 ^ 2) := by
      dsimp only [f']; ring
    change f'.lazardValuation α = _
    rw [hsplit]
    have h1 : (MvPolynomial.X 1 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (3 : Fin 4) 1) := by
      rw [MvPolynomial.lazardValuation_mul, hval_X (i := 3) rfl]
      have hnz : (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℝ).lazardValuation α = 0 := by
        rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp [α]
      rw [hnz, zero_add]
    have hy : (MvPolynomial.X 2 * (MvPolynomial.X 2 * MvPolynomial.X 1 - 2 * MvPolynomial.X 1 ^ 2) :
        MvPolynomial (Fin 4) ℝ).lazardValuation α = toLex (Finsupp.single (2 : Fin 4) 1) := by
      rw [MvPolynomial.lazardValuation_mul, hval_X (i := 2) rfl]
      have hnz : (MvPolynomial.X 2 * MvPolynomial.X 1 - 2 * MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 4) ℝ).lazardValuation α = 0 := by
        rw [MvPolynomial.lazardValuation_eq_zero_iff]; simp [α]
      rw [hnz, add_zero]
    have hx : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (0 : Fin 4) 2) := by
      rw [MvPolynomial.lazardValuation_pow, hval_X (i := 0) rfl]
      exact nsmul_coe_toLex_single 2 (0 : Fin 4)
    have h2 : (MvPolynomial.X 2 * (MvPolynomial.X 2 * MvPolynomial.X 1 - 2 * MvPolynomial.X 1 ^ 2) +
        MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) ℝ).lazardValuation α =
        toLex (Finsupp.single (2 : Fin 4) 1) :=
      (MvPolynomial.lazardValuation_add_of_lt
        (by rw [hy, hx]; exact hlex_lt (by decide) (by norm_num))).trans hy
    rw [MvPolynomial.lazardValuation_add_of_lt
      (by rw [h1, h2]; exact hlex_lt (by decide) (by norm_num)), h1]

/-- **Example 4 (Variable-Order Dependence of Semi-Valuation & Lazard Residue)**
(`main.tex:449-451`): for `f(x, y, z, w) = x² + y² z - 2 y z² + z w` and `β = (0, 1, 0)`:
- under `x ≺ y ≺ z ≺ w`: `ν'_β(f) = (0, 0, 1)` and `f_β(w) = w + 1`;
- under `x ≺ y ≺ w ≺ z` (swapping `z` and `w`): `ν'_β(f') = (0, 0, 0)` and `f'_β(z) = z - 2 z²`. -/
theorem example4_lazardResidue :
    let f : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
        2 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3
    let f' : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 -
        2 * MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 + MvPolynomial.X 3 * MvPolynomial.X 2
    let β : Fin 3 → ℝ := ![0, 1, 0]
    lexLeastSemiVal f β = Finsupp.single (2 : Fin 3) 1 ∧
    lazardResidue f β = X + 1 ∧
    lexLeastSemiVal f' β = 0 ∧
    lazardResidue f' β = X - 2 * X ^ 2 := by
  let f : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
      2 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3
  let f' : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 -
      2 * MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 + MvPolynomial.X 3 * MvPolynomial.X 2
  let β : Fin 3 → ℝ := ![0, 1, 0]
  have hmv_X_cast (i : Fin 3) :
      toMvPolyPoly (MvPolynomial.X i.castSucc : MvPolynomial (Fin 4) ℝ) = MvPolynomial.X i := by
    rw [toMvPolyPoly_eq, MvPolynomial.rename_X, finSuccEquivLast_castSucc,
      MvPolynomial.optionEquivRight_X_some]
  have hmv_X_last :
      toMvPolyPoly (MvPolynomial.X (Fin.last 3) : MvPolynomial (Fin 4) ℝ) = MvPolynomial.C X := by
    rw [toMvPolyPoly_eq, MvPolynomial.rename_X, finSuccEquivLast_last,
      MvPolynomial.optionEquivRight_X_none]
  have hf_mv : toMvPolyPoly f =
      (MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C X) *
        MvPolynomial.X 2 + MvPolynomial.X 0 ^ 2 := by
    have hsplit : f = (MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 3) * MvPolynomial.X 2 + MvPolynomial.X 0 ^ 2 := by
      dsimp only [f]; ring
    rw [hsplit]
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
    change (toMvPolyPoly (MvPolynomial.X (1 : Fin 3).castSucc) ^ 2 -
      2 * toMvPolyPoly (MvPolynomial.X (1 : Fin 3).castSucc) *
        toMvPolyPoly (MvPolynomial.X (2 : Fin 3).castSucc) +
      toMvPolyPoly (MvPolynomial.X (Fin.last 3))) *
      toMvPolyPoly (MvPolynomial.X (2 : Fin 3).castSucc) +
      toMvPolyPoly (MvPolynomial.X (0 : Fin 3).castSucc) ^ 2 = _
    rw [hmv_X_cast 0, hmv_X_cast 1, hmv_X_cast 2, hmv_X_last]
  have hterm1_eval : MvPolynomial.eval (C ∘ β)
      (MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C X :
        MvPolynomial (Fin 3) ℝ[X]) = X + 1 := by
    simp [β]; ring
  have hterm1_ne : (X + 1 : ℝ[X]) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hval1 :
      ((MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C X) *
      MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ[X]).lazardValuation (C ∘ β) =
      toLex (Finsupp.single (2 : Fin 3) 1) := by
    rw [MvPolynomial.lazardValuation_mul]
    have ha : (MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C X :
        MvPolynomial (Fin 3) ℝ[X]).lazardValuation (C ∘ β) = 0 := by
      rw [MvPolynomial.lazardValuation_eq_zero_iff, hterm1_eval]; exact hterm1_ne
    have hb : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ[X]).lazardValuation (C ∘ β) =
        toLex (Finsupp.single (2 : Fin 3) 1) := by
      simpa [β] using MvPolynomial.lazardValuation_X_sub_C (R := ℝ[X]) (C ∘ β) (2 : Fin 3)
    rw [ha, hb, zero_add]
  have hval2 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) ℝ[X]).lazardValuation (C ∘ β) =
      toLex (Finsupp.single (0 : Fin 3) 2) := by
    rw [MvPolynomial.lazardValuation_pow]
    have hb : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ[X]).lazardValuation (C ∘ β) =
        toLex (Finsupp.single (0 : Fin 3) 1) := by
      simpa [β] using MvPolynomial.lazardValuation_X_sub_C (R := ℝ[X]) (C ∘ β) (0 : Fin 3)
    rw [hb]
    exact nsmul_coe_toLex_single 2 (0 : Fin 3)
  have hlt12 :
      ((MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C X) *
      MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ[X]).lazardValuation (C ∘ β) <
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) ℝ[X]).lazardValuation (C ∘ β) := by
    rw [hval1, hval2, WithTop.coe_lt_coe]
    refine ⟨0, fun m hm ↦ absurd hm (by simp), by simp⟩
  have hf'_poly : toPolyLast f' = C (MvPolynomial.X 0) ^ 2 + C (MvPolynomial.X 1) ^ 2 * X -
      2 * C (MvPolynomial.X 1) * X ^ 2 + X * C (MvPolynomial.X 2) := by
    have h0 : toPolyLast (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) =
        C (MvPolynomial.X 0) := toPolyLast_X_castSucc 0
    have h1 : toPolyLast (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) =
        C (MvPolynomial.X 1) := toPolyLast_X_castSucc 1
    have h2 : toPolyLast (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) =
        C (MvPolynomial.X 2) := toPolyLast_X_castSucc 2
    have h3 : toPolyLast (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) = X :=
      toPolyLast_X_last
    simp only [f', map_add, map_sub, map_mul, map_pow, map_ofNat, h0, h1, h2, h3]
  have hf'_eval : (toPolyLast f').map (MvPolynomial.eval β) = X - 2 * X ^ 2 := by
    rw [hf'_poly]
    simp [β]
  have hf'_ne : (X - 2 * X ^ 2 : ℝ[X]) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 1) h; norm_num at this
  have hno_curt_f' : ¬ HasCurtainAt f' {β} := by
    rw [hasCurtainAt_iff_map_eval_eq_zero]
    push Not
    exact ⟨β, mem_singleton β, hf'_eval ▸ hf'_ne⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lexLeastSemiVal_eq, hf_mv, MvPolynomial.lazardExponent_add_of_lazardValuation_lt hlt12]
    have hne1 :
        ((MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C X) :
        MvPolynomial (Fin 3) ℝ[X]) ≠ 0 := by
      intro h; rw [h, map_zero] at hterm1_eval; exact hterm1_ne hterm1_eval.symm
    rw [MvPolynomial.lazardExponent_mul hne1 (MvPolynomial.X_ne_zero 2)]
    rw [MvPolynomial.lazardExponent_eq_zero_of_eval_ne_zero (hterm1_eval ▸ hterm1_ne), zero_add]
    simpa [β] using MvPolynomial.lazardExponent_X_sub_C (S := ℝ[X]) (C ∘ β) (2 : Fin 3)
  · rw [lazardResidue_eq, hf_mv, MvPolynomial.lazardEval_add_of_lazardValuation_lt hlt12,
      MvPolynomial.lazardEval_mul,
      MvPolynomial.lazardEval_eq_eval (hterm1_eval ▸ hterm1_ne), hterm1_eval]
    have hX2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ[X]).lazardEval (C ∘ β) = 1 := by
      simpa [β] using MvPolynomial.lazardEval_X_sub_C (S := ℝ[X]) (C ∘ β) (2 : Fin 3)
    rw [hX2, mul_one]
  · rw [lexLeastSemiVal_eq]
    refine MvPolynomial.lazardExponent_eq_zero_of_eval_ne_zero ?_
    rw [toMvPolyPoly_eq, MvPolynomial.eval_optionEquivRight, ← toPolyLast_eq, hf'_eval]
    exact hf'_ne
  · rw [lazardResidue_eq_map_of_not_curtain hno_curt_f', hf'_eval]

/-- **Example 5 (Point Curtains)** (`eg:Point_nonpoint`, `main.tex:683`):
`f(x, y, z) = x² + z y² - z` has point curtains at `(0, 1)` and `(0, -1)`. -/
theorem example5_pointCurtains :
    let f : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2
    HasPointCurtainAt f ![0, 1] ∧ HasPointCurtainAt f ![0, -1] := by
  let f : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2
  have heval (α : Fin 2 → ℝ) (z : ℝ) :
      MvPolynomial.eval (Fin.snoc α z) f = α 0 ^ 2 + z * (α 1 ^ 2 - 1) := by
    simp only [f, map_sub, map_add, map_mul, map_pow]
    have h0 := eval_snoc_X_castSucc α z 0
    have h1 := eval_snoc_X_castSucc α z 1
    have h2 := eval_snoc_X_last α z
    change MvPolynomial.eval (Fin.snoc α z) (MvPolynomial.X (0 : Fin 2).castSucc) ^ 2 +
      MvPolynomial.eval (Fin.snoc α z) (MvPolynomial.X (Fin.last 2)) *
        MvPolynomial.eval (Fin.snoc α z) (MvPolynomial.X (1 : Fin 2).castSucc) ^ 2 -
      MvPolynomial.eval (Fin.snoc α z) (MvPolynomial.X (Fin.last 2)) = _
    rw [h0, h1, h2]; ring
  constructor
  · rw [hasPointCurtainAt_iff]
    refine ⟨?_, {α : Fin 2 → ℝ | 0 < α 1}, isOpen_lt continuous_const (continuous_apply 1),
      by norm_num, ?_⟩
    · rw [hasCurtainAt_iff]; intro α hα z; rw [mem_singleton_iff.mp hα, heval]; norm_num
    · intro β hβpos hβne hβcurt
      have hβ1_pos : 0 < β 1 := hβpos
      have h0 := hasCurtainAt_iff.mp hβcurt β rfl 0
      have h1 := hasCurtainAt_iff.mp hβcurt β rfl 1
      rw [heval] at h0 h1
      have hβ0 : β 0 = 0 := by nlinarith
      have hβ1_sq : β 1 ^ 2 = 1 := by nlinarith
      have hβ1 : β 1 = 1 := by nlinarith
      apply hβne; ext i; fin_cases i <;> assumption
  · rw [hasPointCurtainAt_iff]
    refine ⟨?_, {α : Fin 2 → ℝ | α 1 < 0}, isOpen_lt (continuous_apply 1) continuous_const,
      by norm_num, ?_⟩
    · rw [hasCurtainAt_iff]; intro α hα z; rw [mem_singleton_iff.mp hα, heval]; norm_num
    · intro β hβneg hβne hβcurt
      have hβ1_neg : β 1 < 0 := hβneg
      have h0 := hasCurtainAt_iff.mp hβcurt β rfl 0
      have h1 := hasCurtainAt_iff.mp hβcurt β rfl 1
      rw [heval] at h0 h1
      have hβ0 : β 0 = 0 := by nlinarith
      have hβ1_sq : β 1 ^ 2 = 1 := by nlinarith
      have hβ1 : β 1 = -1 := by nlinarith
      apply hβne; ext i; fin_cases i <;> assumption

/-- **Example 5 (Non-Point Curtain)** (`eg:Point_nonpoint`, `main.tex:684`):
the degree-7 polynomial `-x³y³z - xy⁴z + xy³z² + x⁴ + 2x³z + x²y - x²z + 2xyz - 2xz²` factors
through `x`, has a curtain on the entire line `{(0, y) | y ∈ ℝ}`, and has no point curtain at
any `(0, y)`. -/
theorem example5_nonPointCurtain :
    let x : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
    let f : MvPolynomial (Fin 3) ℝ :=
      -x ^ 3 * y ^ 3 * z - x * y ^ 4 * z + x * y ^ 3 * z ^ 2 + x ^ 4 + 2 * x ^ 3 * z +
        x ^ 2 * y - x ^ 2 * z + 2 * x * y * z - 2 * x * z ^ 2
    HasCurtainAt f {α : Fin 2 → ℝ | α 0 = 0} ∧
    ∀ t : ℝ, ¬ HasPointCurtainAt f ![0, t] := by
  let x : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let f : MvPolynomial (Fin 3) ℝ :=
    -x ^ 3 * y ^ 3 * z - x * y ^ 4 * z + x * y ^ 3 * z ^ 2 + x ^ 4 + 2 * x ^ 3 * z +
      x ^ 2 * y - x ^ 2 * z + 2 * x * y * z - 2 * x * z ^ 2
  have hfac : f = x * (-x ^ 2 * y ^ 3 * z - y ^ 4 * z + y ^ 3 * z ^ 2 + x ^ 3 + 2 * x ^ 2 * z +
      x * y - x * z + 2 * y * z - 2 * z ^ 2) := by
    dsimp only [f]; ring
  have hcurt : HasCurtainAt f {α : Fin 2 → ℝ | α 0 = 0} := by
    rw [hasCurtainAt_iff]
    intro α hα r
    rw [hfac, map_mul]
    have hx0 : MvPolynomial.eval (Fin.snoc α r) x = α 0 := eval_snoc_X_castSucc α r 0
    rw [hx0, hα, zero_mul]
  refine ⟨hcurt, fun t hpc ↦ ?_⟩
  obtain ⟨-, U, hU, hmem, huniq⟩ := hasPointCurtainAt_iff.mp hpc
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU ![0, t] hmem
  let β : Fin 2 → ℝ := ![0, t + ε / 2]
  have hβU : β ∈ U := hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i; fin_cases i
    · simp [β, hε]
    · simp only [dist_eq_norm, Real.norm_eq_abs]
      have hdiff : β ⟨1, by omega⟩ - ![0, t] ⟨1, by omega⟩ = ε / 2 := by simp [β]
      rw [hdiff, abs_of_pos (half_pos hε)]; linarith)
  have hβne : β ≠ ![0, t] := by
    intro h; have := congrFun h 1
    simp only [β, Matrix.cons_val_one, Matrix.cons_val_zero] at this; linarith
  exact huniq β hβU hβne
    (hasCurtainAt_iff.mpr fun γ hγ r ↦
      hasCurtainAt_iff.mp hcurt γ (by rw [mem_singleton_iff.mp hγ]; rfl) r)

/-- **Example 6 (Non-Point Curtain Resultants)** (`ex:nonpointcurtain`, `main.tex:694-701`):
for `f = x² + y² - 1`, `g₁ = z - x - 1`, and `g₂ = z - y - 1`, `f` has a curtain on the unit
circle `{x² + y² = 1}` and `res_z(f, g₁) = x² + y² - 1 = res_z(f, g₂)`. -/
theorem example6_nonpoint_resultants :
    let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    let g₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0 - 1
    let g₂ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 1 - 1
    HasCurtainAt f {α : Fin 2 → ℝ | α 0 ^ 2 + α 1 ^ 2 = 1} ∧
    (toPolyLast f).resultant (toPolyLast g₁) = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 ∧
    (toPolyLast f).resultant (toPolyLast g₂) = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 := by
  let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  let g₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0 - 1
  let g₂ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 1 - 1
  obtain ⟨h0, h1, h2⟩ := toPolyLast_fin3_X
  have hf_poly : toPolyLast f = C (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) := by
    simp only [f, map_sub, map_add, map_pow, map_one, h0, h1]
  have hg1_poly : toPolyLast g₁ = X - C (MvPolynomial.X 0 + 1) := by
    simp only [g₁, map_sub, map_add, map_one, h0, h2]; ring
  have hg2_poly : toPolyLast g₂ = X - C (MvPolynomial.X 1 + 1) := by
    simp only [g₂, map_sub, map_add, map_one, h1, h2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hasCurtainAt_iff]
    intro α hα z
    simp only [map_sub, map_add, map_pow, map_one]
    change MvPolynomial.eval (Fin.snoc α z) (MvPolynomial.X (0 : Fin 2).castSucc) ^ 2 +
      MvPolynomial.eval (Fin.snoc α z) (MvPolynomial.X (1 : Fin 2).castSucc) ^ 2 - 1 = 0
    rw [eval_snoc_X_castSucc, eval_snoc_X_castSucc, hα, sub_self]
  · rw [hf_poly, hg1_poly]
    have hd1 : (C (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :
        MvPolynomial (Fin 2) ℝ)).natDegree = 0 := Polynomial.natDegree_C _
    have hd2 : (X - C (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℝ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    change Polynomial.resultant _ _ _ _ = _
    rw [hd1, hd2, Polynomial.resultant_C_left]; simp
  · rw [hf_poly, hg2_poly]
    have hd1 : (C (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 :
        MvPolynomial (Fin 2) ℝ)).natDegree = 0 := Polynomial.natDegree_C _
    have hd2 : (X - C (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℝ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C _
    change Polynomial.resultant _ _ _ _ = _
    rw [hd1, hd2, Polynomial.resultant_C_left]; simp

/-- **Example 7 (Point Curtain Resultant Propagation)** (`ex:pointcurtain`, `main.tex:704-711`):
for `f = x - y z`, `g₁ = z - x`, and `g₂ = z - y`:
- `f` has a point curtain at `(0, 0)`;
- `res_z(f, g₁) = y x - x` and `res_z(f, g₂) = y² - x`;
- `res_y(res_z(f, g₁), res_z(f, g₂)) = x² (1 - x)`. -/
theorem example7_point_resultants :
    let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2
    let g₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0
    let g₂ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 1
    let r₁ : MvPolynomial (Fin 2) ℝ := (toPolyLast f).resultant (toPolyLast g₁)
    let r₂ : MvPolynomial (Fin 2) ℝ := (toPolyLast f).resultant (toPolyLast g₂)
    HasPointCurtainAt f 0 ∧
    r₁ = MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 0 ∧
    r₂ = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ∧
    (toPolyLast r₁).resultant (toPolyLast r₂) = MvPolynomial.X 0 ^ 2 * (1 - MvPolynomial.X 0) := by
  let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2
  let g₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0
  let g₂ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 1
  obtain ⟨h0, h1, h2⟩ := toPolyLast_fin3_X
  have hf_poly : toPolyLast f = C (-MvPolynomial.X 1) * X + C (MvPolynomial.X 0) := by
    simp only [f, map_sub, map_mul, map_neg, h0, h1, h2]; ring
  have hg1_poly : toPolyLast g₁ = C 1 * X + C (-MvPolynomial.X 0) := by
    simp only [g₁, map_sub, map_neg, map_one, h0, h2]; ring
  have hg2_poly : toPolyLast g₂ = C 1 * X + C (-MvPolynomial.X 1) := by
    simp only [g₂, map_sub, map_neg, map_one, h1, h2]; ring
  have hdf : (toPolyLast f).natDegree = 1 := by
    rw [hf_poly]
    exact natDegree_C_mul_X_add_C (neg_ne_zero.mpr (MvPolynomial.X_ne_zero 1)) _
  have hdg1 : (toPolyLast g₁).natDegree = 1 := by
    rw [hg1_poly]
    exact natDegree_C_mul_X_add_C one_ne_zero _
  have hdg2 : (toPolyLast g₂).natDegree = 1 := by
    rw [hg2_poly]
    exact natDegree_C_mul_X_add_C one_ne_zero _
  have hr1 : (toPolyLast f).resultant (toPolyLast g₁) =
      MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 0 := by
    change Polynomial.resultant (toPolyLast f) (toPolyLast g₁)
      (toPolyLast f).natDegree (toPolyLast g₁).natDegree = _
    rw [hdf, hdg1, hf_poly, hg1_poly, resultant_linear_linear]
    ring
  have hr2 : (toPolyLast f).resultant (toPolyLast g₂) =
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 := by
    change Polynomial.resultant (toPolyLast f) (toPolyLast g₂)
      (toPolyLast f).natDegree (toPolyLast g₂).natDegree = _
    rw [hdf, hdg2, hf_poly, hg2_poly, resultant_linear_linear]
    ring
  refine ⟨hasPointCurtainAt_iff.mpr ⟨?_, Set.univ, isOpen_univ, trivial, ?_⟩, hr1, hr2, ?_⟩
  · rw [hasCurtainAt_iff]
    intro α hα z
    rw [mem_singleton_iff.mp hα, map_sub, map_mul]
    change MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) z) (MvPolynomial.X (0 : Fin 2).castSucc) -
      MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) z) (MvPolynomial.X (1 : Fin 2).castSucc) *
        MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) z) (MvPolynomial.X (Fin.last 2)) = 0
    rw [eval_snoc_X_castSucc, eval_snoc_X_castSucc, eval_snoc_X_last]; simp
  · intro β _ hβne hβcurt
    have h0' := hasCurtainAt_iff.mp hβcurt β rfl 0
    have h1' := hasCurtainAt_iff.mp hβcurt β rfl 1
    simp only [map_sub, map_mul] at h0' h1'
    have ev (z : ℝ) : MvPolynomial.eval (Fin.snoc β z) (MvPolynomial.X (0 : Fin 3)) -
        MvPolynomial.eval (Fin.snoc β z) (MvPolynomial.X (1 : Fin 3)) *
          MvPolynomial.eval (Fin.snoc β z) (MvPolynomial.X (2 : Fin 3)) = β 0 - β 1 * z := by
      change MvPolynomial.eval (Fin.snoc β z) (MvPolynomial.X (0 : Fin 2).castSucc) -
        MvPolynomial.eval (Fin.snoc β z) (MvPolynomial.X (1 : Fin 2).castSucc) *
          MvPolynomial.eval (Fin.snoc β z) (MvPolynomial.X (Fin.last 2)) = _
      rw [eval_snoc_X_castSucc, eval_snoc_X_castSucc, eval_snoc_X_last]
    rw [ev 0] at h0'; rw [ev 1] at h1'
    have hβ0 : β 0 = 0 := by linarith
    have hβ1 : β 1 = 0 := by linarith
    apply hβne; ext i; fin_cases i <;> assumption
  · rw [hr1, hr2]
    have hx0 : toPolyLast (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
        C (MvPolynomial.X 0) := toPolyLast_X_castSucc 0
    have hx1 : toPolyLast (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = X :=
      toPolyLast_X_last
    have htr1 : toPolyLast (MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 0 :
        MvPolynomial (Fin 2) ℝ) = C (MvPolynomial.X 0) * (X - C 1) := by
      simp only [map_sub, map_mul, map_one, hx0, hx1]; ring
    have htr2 : toPolyLast (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 :
        MvPolynomial (Fin 2) ℝ) = X ^ 2 - C (MvPolynomial.X 0) := by
      simp only [map_sub, map_pow, hx0, hx1]
    have hd1 : (toPolyLast (MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 0 :
        MvPolynomial (Fin 2) ℝ)).natDegree = 1 := by
      rw [htr1, Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero 0),
        Polynomial.natDegree_X_sub_C]
    have hd2 : (toPolyLast (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 :
        MvPolynomial (Fin 2) ℝ)).natDegree = 2 := by
      rw [htr2]; compute_degree!
    change Polynomial.resultant _ _ _ _ = _
    rw [hd1, hd2, htr1, htr2, Polynomial.resultant, Matrix.det_fin_three]
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases]
    norm_num [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_one]
    ring

/-- **Section 6 Worked Example** (`sec:Examples`, `main.tex:892-929`, Dolzmann–Seidl–Sturm / Tonks):
with variable ordering `u ≺ v ≺ y ≺ z ≺ x` (`0, 1, 2, 3, 4`) and Gröbner basis system
`{v x - y, u v - x, u x - v z}` with equational constraint `f = u x - v z` (noting the typo
`uz - vz` at `main.tex:910`):
- the curtains of `u x - v z` are precisely `{u = 0 ∧ v = 0}` and `{u = 0 ∧ z = 0}`;
- the first-level resultants are `res_x(u x - v z, v x - y) = v² z - u y` and
  `res_x(u x - v z, u v - x) = v (u² - z)`. -/
theorem example_sec6_dolzmann :
    let u : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 0
    let v : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 1
    let y : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 2
    let z : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 3
    let x : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 4
    let f : MvPolynomial (Fin 5) ℝ := u * x - v * z
    let g₁ : MvPolynomial (Fin 5) ℝ := v * x - y
    let g₂ : MvPolynomial (Fin 5) ℝ := u * v - x
    (∀ α : Fin 4 → ℝ, HasCurtainAt f {α} ↔ α 0 = 0 ∧ (α 1 = 0 ∨ α 3 = 0)) ∧
    (toPolyLast f).resultant (toPolyLast g₁) =
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 2 ∧
    (toPolyLast f).resultant (toPolyLast g₂) =
      MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 3) := by
  let u : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 0
  let v : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 1
  let y : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 2
  let z : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 3
  let x : MvPolynomial (Fin 5) ℝ := MvPolynomial.X 4
  let f : MvPolynomial (Fin 5) ℝ := u * x - v * z
  let g₁ : MvPolynomial (Fin 5) ℝ := v * x - y
  let g₂ : MvPolynomial (Fin 5) ℝ := u * v - x
  have h0 : toPolyLast u = C (MvPolynomial.X 0) := toPolyLast_X_castSucc 0
  have h1 : toPolyLast v = C (MvPolynomial.X 1) := toPolyLast_X_castSucc 1
  have h2 : toPolyLast y = C (MvPolynomial.X 2) := toPolyLast_X_castSucc 2
  have h3 : toPolyLast z = C (MvPolynomial.X 3) := toPolyLast_X_castSucc 3
  have h4 : toPolyLast x = X := toPolyLast_X_last
  have hf_poly : toPolyLast f =
      C (MvPolynomial.X 0) * X + C (-(MvPolynomial.X 1 * MvPolynomial.X 3)) := by
    simp only [f, map_sub, map_mul, map_neg, h0, h1, h3, h4]; ring
  have hg1_poly : toPolyLast g₁ = C (MvPolynomial.X 1) * X + C (-MvPolynomial.X 2) := by
    simp only [g₁, map_sub, map_mul, map_neg, h1, h2, h4]; ring
  have hg2_poly : toPolyLast g₂ = C (-1) * X + C (MvPolynomial.X 0 * MvPolynomial.X 1) := by
    simp only [g₂, map_sub, map_mul, map_neg, map_one, h0, h1, h4]; ring
  have hdf : (toPolyLast f).natDegree = 1 := by
    rw [hf_poly]; exact natDegree_C_mul_X_add_C (MvPolynomial.X_ne_zero 0) _
  have hdg1 : (toPolyLast g₁).natDegree = 1 := by
    rw [hg1_poly]; exact natDegree_C_mul_X_add_C (MvPolynomial.X_ne_zero 1) _
  have hdg2 : (toPolyLast g₂).natDegree = 1 := by
    rw [hg2_poly]; exact natDegree_C_mul_X_add_C (by simp) _
  refine ⟨fun α ↦ ?_, ?_, ?_⟩
  · rw [hasCurtainAt_iff]
    constructor
    · intro h
      have h0' := h α rfl 0; have h1' := h α rfl 1
      have hev (r : ℝ) : MvPolynomial.eval (Fin.snoc α r) f = α 0 * r - α 1 * α 3 := by
        simp only [f, map_sub, map_mul]
        change MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (0 : Fin 4).castSucc) *
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (Fin.last 4)) -
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (1 : Fin 4).castSucc) *
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (3 : Fin 4).castSucc) = _
        rw [eval_snoc_X_castSucc, eval_snoc_X_last, eval_snoc_X_castSucc, eval_snoc_X_castSucc]
      rw [hev 0] at h0'; rw [hev 1] at h1'
      have hprod : α 1 * α 3 = 0 := by linarith
      exact ⟨by linarith, mul_eq_zero.mp hprod⟩
    · rintro ⟨hu0, hv0 | hz0⟩ β hβ r
      · rw [mem_singleton_iff.mp hβ]
        simp only [map_sub, map_mul]
        change MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (0 : Fin 4).castSucc) *
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (Fin.last 4)) -
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (1 : Fin 4).castSucc) *
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (3 : Fin 4).castSucc) = 0
        rw [eval_snoc_X_castSucc, eval_snoc_X_last, eval_snoc_X_castSucc, eval_snoc_X_castSucc,
          hu0, hv0]; ring
      · rw [mem_singleton_iff.mp hβ]
        simp only [map_sub, map_mul]
        change MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (0 : Fin 4).castSucc) *
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (Fin.last 4)) -
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (1 : Fin 4).castSucc) *
          MvPolynomial.eval (Fin.snoc α r) (MvPolynomial.X (3 : Fin 4).castSucc) = 0
        rw [eval_snoc_X_castSucc, eval_snoc_X_last, eval_snoc_X_castSucc, eval_snoc_X_castSucc,
          hu0, hz0]; ring
  · change Polynomial.resultant (toPolyLast f) (toPolyLast g₁)
      (toPolyLast f).natDegree (toPolyLast g₁).natDegree = _
    rw [hdf, hdg1, hf_poly, hg1_poly, resultant_linear_linear]; ring
  · change Polynomial.resultant (toPolyLast f) (toPolyLast g₂)
      (toPolyLast f).natDegree (toPolyLast g₂).natDegree = _
    rw [hdf, hdg2, hf_poly, hg2_poly, resultant_linear_linear]; ring

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Helper: `X² - C (X₀² + 1)` is irreducible in `(ℝ[x₀])[y]`. -/
private theorem irreducible_hyperbola :
    Irreducible (X ^ 2 - C (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℝ)) := by
  set p : Polynomial (MvPolynomial (Fin 1) ℝ) := X ^ 2 - C (MvPolynomial.X 0 ^ 2 + 1)
  have hmon : p.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hd : p.natDegree = 2 := by dsimp only [p]; compute_degree!
  have hnu : ¬ IsUnit p := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hmon.ne_zero (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hmon.ne_zero (by rw [hab, h, mul_zero])
  have hdeg_sum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
  have hlc_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
  have hlc_a : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc_mul⟩
  have hlc_b : IsUnit b.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨_, mul_comm a.leadingCoeff b.leadingCoeff ▸ hlc_mul⟩
  by_cases ha_deg : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg,
      show a.coeff 0 = a.leadingCoeff by rw [Polynomial.leadingCoeff, ha_deg]]
    exact hlc_a.map Polynomial.C
  · by_cases hb_deg : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg,
        show b.coeff 0 = b.leadingCoeff by rw [Polynomial.leadingCoeff, hb_deg]]
      exact hlc_b.map Polynomial.C
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hb1 : b.natDegree = 1 := by omega
      have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp [Polynomial.leadingCoeff, ha1]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show a.natDegree < k + 2 by omega)]
      have hb_eq : b = C b.leadingCoeff * X + C (b.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp [Polynomial.leadingCoeff, hb1]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show b.natDegree < k + 2 by omega)]
      have hprod : a * b = C (a.leadingCoeff * b.leadingCoeff) * X ^ 2 +
          C (a.leadingCoeff * b.coeff 0 + a.coeff 0 * b.leadingCoeff) * X +
          C (a.coeff 0 * b.coeff 0) := by
        conv_lhs => rw [ha_eq, hb_eq]
        simp only [map_add, map_mul]
        ring
      have hpeq : X ^ 2 - C (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℝ) =
          C (a.leadingCoeff * b.leadingCoeff) * X ^ 2 +
          C (a.leadingCoeff * b.coeff 0 + a.coeff 0 * b.leadingCoeff) * X +
          C (a.coeff 0 * b.coeff 0) := hab.trans hprod
      have hc1 : (0 : MvPolynomial (Fin 1) ℝ) =
          a.leadingCoeff * b.coeff 0 + a.coeff 0 * b.leadingCoeff := by
        have h := congrArg (fun q : Polynomial (MvPolynomial (Fin 1) ℝ) ↦ q.coeff 1) hpeq
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X] at h
        simpa using h
      have hc0 : -(MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℝ) = a.coeff 0 * b.coeff 0 := by
        have h := congrArg (fun q : Polynomial (MvPolynomial (Fin 1) ℝ) ↦ q.coeff 0) hpeq
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X] at h
        simpa using h
      set r : MvPolynomial (Fin 1) ℝ := b.leadingCoeff * a.coeff 0
      have hr_sq : r ^ 2 = MvPolynomial.X 0 ^ 2 + 1 := by
        have h1 : b.leadingCoeff * a.coeff 0 = -(a.leadingCoeff * b.coeff 0) := by
          apply eq_neg_of_add_eq_zero_left
          calc b.leadingCoeff * a.coeff 0 + a.leadingCoeff * b.coeff 0
              = a.leadingCoeff * b.coeff 0 + a.coeff 0 * b.leadingCoeff := by ring
            _ = 0 := hc1.symm
        calc r ^ 2 = (b.leadingCoeff * a.coeff 0) * (-(a.leadingCoeff * b.coeff 0)) := by
              rw [sq, ← h1]
          _ = -(a.leadingCoeff * b.leadingCoeff) * (a.coeff 0 * b.coeff 0) := by ring
          _ = MvPolynomial.X 0 ^ 2 + 1 := by rw [hlc_mul, ← hc0]; ring
      have hdeg_r : r.degreeOf 0 = 1 := by
        have hr_ne : r ≠ 0 := by
          intro h; rw [h, zero_pow two_ne_zero] at hr_sq
          have := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) hr_sq
          norm_num at this
        have h := congrArg (MvPolynomial.degreeOf (0 : Fin 1)) hr_sq
        rw [sq, degreeOf_mul_eq hr_ne hr_ne 0] at h
        have hrhs : (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℝ).degreeOf 0 = 2 := by
          have hle : (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℝ).degreeOf 0 ≤ 2 := by
            refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ (by simp))
            rw [sq]
            exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans (by simp)
          have hge : 2 ≤ (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℝ).degreeOf 0 := by
            have hmem : Finsupp.single (0 : Fin 1) 2 ∈
                (MvPolynomial.X 0 ^ 2 + 1 : MvPolynomial (Fin 1) ℝ).support := by
              rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial]
              simp [MvPolynomial.coeff_monomial, MvPolynomial.coeff_one,
                Ne.symm (Finsupp.single_ne_zero.mpr two_ne_zero)]
            simpa using MvPolynomial.le_degreeOf_of_mem_support 0 hmem
          omega
        omega
      let c₀ : ℝ := r.coeff 0
      let c₁ : ℝ := r.coeff (Finsupp.single 0 1)
      have hr_eval (t : ℝ) : MvPolynomial.eval ![t] r = c₁ * t + c₀ := by
        rw [MvPolynomial.eval_eq']
        have hsub : r.support ⊆ {0, Finsupp.single 0 1} := by
          intro m hm
          have hle : m 0 ≤ 1 :=
            Nat.le_trans (MvPolynomial.le_degreeOf_of_mem_support 0 hm) (le_of_eq hdeg_r)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
          · left; exact Finsupp.ext fun i ↦ by fin_cases i; exact h0
          · right; exact Finsupp.ext fun i ↦ by fin_cases i; simp [h1]
        rw [Finset.sum_subset hsub (fun m _ hm ↦ by
          rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])]
        rw [Finset.sum_pair (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
        simp only [c₀, c₁, Fin.prod_univ_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one,
          Finsupp.single_eq_same, pow_one, Matrix.cons_val_zero]
        ring
      have h0 := congrArg (MvPolynomial.eval ![0]) hr_sq
      have h1 := congrArg (MvPolynomial.eval ![1]) hr_sq
      have hm1 := congrArg (MvPolynomial.eval ![-1]) hr_sq
      simp only [map_pow, map_add, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
        hr_eval] at h0 h1 hm1
      nlinarith

/-- **Unconditional Joint Non-Vacuity Witness for Theorems 1, 2, 3, 4, 6, 7, and 8**:
over the 1-dimensional connected analytic submanifold `S = ℝ` (`Set.univ : Set (Fin 1 → ℝ)`,
non-singleton, `n = 1`), the irreducible pair `f(x, y) = y² - (x² + 1)` (degree 2) and
`g(x, y) = y` (degree 1) jointly satisfies EVERY hypothesis of Theorems 1, 2, 3, 4, 6 (both
cell-wise and global `TauCeti.IsCAD 2`), 7, and 8 (both cell-wise and global `TauCeti.IsCAD 2`),
yielding non-empty Lazard delineations and genuine sign- and lex-least-invariant 2D CADs. -/
theorem nonvacuity_theorems_1_2_3_4_6_7_8 :
    let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 2 + 1)
    let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let S : Set (Fin 1 → ℝ) := Set.univ
    IsLazardDelineable f S ∧
    (∃ (Df : LazardDelineation (fun _ : Unit ↦ f) S),
      ∀ i : Fin Df.count,
        SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) g)
          (sectionSet Df.root i)) ∧
    (∃ 𝓒 : Set (Set (Fin 2 → ℝ)), IsCAD 2 𝓒 ∧ image Fin.tail '' 𝓒 = {S} ∧
      (∀ E' ∈ 𝓒,
        SignInvariant (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename (finRotate 2) f)) E') ∧
      (∀ E' ∈ 𝓒,
        (∃ x ∈ E', MvPolynomial.eval x (MvPolynomial.rename (finRotate 2) f) = 0) →
        SignInvariant (fun x ↦ MvPolynomial.eval x (MvPolynomial.rename (finRotate 2) g)) E')) ∧
    (∃ 𝓒' : Set (Set (Fin 2 → ℝ)), IsCAD 2 𝓒' ∧ image Fin.tail '' 𝓒' = {S} ∧
      ∀ E' ∈ 𝓒',
        (∃ x ∈ E', MvPolynomial.eval x (MvPolynomial.rename (finRotate 2) f) = 0) →
        ∀ x ∈ E', ∀ y ∈ E',
          lexLeastVal g (Fin.snoc (Fin.tail x) (x 0)) =
            lexLeastVal g (Fin.snoc (Fin.tail y) (y 0))) := by
  classical
  let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 2 + 1)
  let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let pf : Polynomial (MvPolynomial (Fin 1) ℝ) := toPolyLast f
  let pg : Polynomial (MvPolynomial (Fin 1) ℝ) := toPolyLast g
  let S : Set (Fin 1 → ℝ) := Set.univ
  have hx0 : toPolyLast (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
      C (MvPolynomial.X 0) := toPolyLast_X_castSucc 0
  have hx1 : toPolyLast (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = X :=
    toPolyLast_X_last
  have hpf : pf = X ^ 2 - C (MvPolynomial.X 0 ^ 2 + 1) := by
    simp only [pf, f, map_sub, map_add, map_pow, map_one, hx0, hx1]
  have hpg : pg = X := by simp only [pg, g, hx1]
  have hpf_irr : Irreducible pf := hpf ▸ irreducible_hyperbola
  have hpg_irr : Irreducible pg := hpg ▸ Polynomial.prime_X.irreducible
  have hpf_deg : pf.natDegree = 2 := by rw [hpf]; compute_degree!
  have hpg_deg : pg.natDegree = 1 := by rw [hpg, Polynomial.natDegree_X]
  have hpf_lc : pf.leadingCoeff = 1 := by
    rw [hpf]; exact (Polynomial.monic_X_pow_sub_C _ two_ne_zero).leadingCoeff
  have hpg_lc : pg.leadingCoeff = 1 := by rw [hpg, Polynomial.leadingCoeff_X]
  have hpf_disc : pf.discr = 4 * (MvPolynomial.X 0 ^ 2 + 1) := by
    have hd2 : pf.degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hpf_irr.ne_zero, hpf_deg]; rfl
    rw [Polynomial.discr_of_degree_eq_two hd2, hpf]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num; ring
  have hpg_disc : pg.discr = 1 := by
    rw [Polynomial.discr_of_degree_eq_one (by rw [hpg, Polynomial.degree_X])]
  have hres_fg : pf.resultant pg = -(MvPolynomial.X 0 ^ 2 + 1) := by
    change Polynomial.resultant pf pg pf.natDegree pg.natDegree = _
    rw [hpf_deg, hpg_deg, Polynomial.resultant_comm, hpf, hpg]
    have h := Polynomial.resultant_X_pow_left
      (g := (X ^ 2 - C (MvPolynomial.X 0 ^ 2 + 1) : Polynomial (MvPolynomial (Fin 1) ℝ)))
      (m := 1) (n := 2) (by compute_degree!)
    rw [pow_one] at h
    rw [h]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    norm_num
  have hres_gf : pg.resultant pf = -(MvPolynomial.X 0 ^ 2 + 1) := by
    change Polynomial.resultant pg pf pg.natDegree pf.natDegree = _
    rw [Polynomial.resultant_comm, hpf_deg, hpg_deg]
    simpa [hpf_deg, hpg_deg] using hres_fg
  have hinv_of_nz (q : MvPolynomial (Fin 1) ℝ) (hq : ∀ α : Fin 1 → ℝ, MvPolynomial.eval α q ≠ 0) :
      IsLexLeastInvariant q S := by
    rw [isLexLeastInvariant_iff]
    intro x _ y _
    change q.lazardValuation x = q.lazardValuation y
    rw [(MvPolynomial.lazardValuation_eq_zero_iff).mpr (hq x),
      (MvPolynomial.lazardValuation_eq_zero_iff).mpr (hq y)]
  have hinv_one : IsLexLeastInvariant (1 : MvPolynomial (Fin 1) ℝ) S :=
    hinv_of_nz 1 fun _ ↦ by simp
  have hinv_disc_f : IsLexLeastInvariant pf.discr S :=
    hpf_disc ▸ hinv_of_nz _ fun α ↦ by simp; nlinarith
  have hinv_res_fg : IsLexLeastInvariant (pf.resultant pg) S :=
    hres_fg ▸ hinv_of_nz _ fun α ↦ by simp; nlinarith
  have hinv_res_gf : IsLexLeastInvariant (pg.resultant pf) S :=
    hres_gf ▸ hinv_of_nz _ fun α ↦ by simp; nlinarith
  have hinv_cont (p : Polynomial (MvPolynomial (Fin 1) ℝ)) (hp : p.leadingCoeff = 1) :
      IsLexLeastInvariant (mvContent p) S := by
    have hu : IsUnit (mvContent p) := by
      have hdvd : mvContent p ∣ p.leadingCoeff := mvContent_dvd_coeff p p.natDegree
      rw [hp] at hdvd
      exact isUnit_of_dvd_one hdvd
    refine hinv_of_nz (mvContent p) fun α h0 ↦ ?_
    obtain ⟨u, hu_eq⟩ := hu
    have h1 := congrArg (MvPolynomial.eval α) u.mul_inv
    rw [map_mul, map_one, hu_eq, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hS_mfld : IsAnalyticSubmanifold 1 S := isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  have hS_conn : IsPreconnected S := isPreconnected_univ
  have hnonassoc_fg : ¬ Associated pf pg := fun h ↦ by
    have := Polynomial.natDegree_le_of_dvd h.dvd hpg_irr.ne_zero
    omega
  -- Nontrivial nullification test detecting `pf` and `pg` have empty nullification sets.
  let T : NullificationTest 1 :=
    { evalTest := fun p ↦ if p = pf ∨ p = pg then some ∅ else none
      mem_of_map_eq_zero := fun p N hT α h0 ↦ by
        split_ifs at hT with hp
        rcases hp with rfl | rfl
        · have := congrArg (fun q : ℝ[X] ↦ q.coeff 2) h0
          rw [hpf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_C] at this
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
            Polynomial.coeff_zero] at this
          norm_num at this
        · have := congrArg (fun q : ℝ[X] ↦ q.coeff 1) h0
          rw [hpg] at this; simp at this }
  let A : Finset (Polynomial (MvPolynomial (Fin 1) ℝ)) := {pf, pg}
  let E : Finset (Polynomial (MvPolynomial (Fin 1) ℝ)) := {pf}
  have hirr_A : ∀ b ∈ A, Irreducible b := fun b hb ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hpf_irr
    · rw [Finset.mem_singleton.mp hb']; exact hpg_irr
  have hdeg_A : ∀ b ∈ A, 0 < b.natDegree := fun b hb ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · omega
    · rw [Finset.mem_singleton.mp hb']; omega
  have hna_A : ∀ b ∈ A, ∀ b' ∈ A, Associated b b' → b = b' := fun b hb b' hb' hass ↦ by
    rcases Finset.mem_insert.mp hb with rfl | hb1 <;>
      rcases Finset.mem_insert.mp hb' with rfl | hb2
    · rfl
    · rw [Finset.mem_singleton.mp hb2] at hass; exact absurd hass hnonassoc_fg
    · rw [Finset.mem_singleton.mp hb1] at hass; exact absurd hass.symm hnonassoc_fg
    · rw [Finset.mem_singleton.mp hb1, Finset.mem_singleton.mp hb2]
  have hEA : E ⊆ A := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hsep_A : IsSeparatedFromPoints S (brownMcCallumProjPoints T A ∅) := by
    refine isSeparatedFromPoints_iff.mpr (Or.inr fun α _ hmem ↦ ?_)
    rcases mem_brownMcCallumProjPoints.mp hmem with ⟨γ, hγ, -⟩ | ⟨b, hb, N, hT, hαN⟩
    · exact Finset.notMem_empty γ hγ
    · dsimp only [T] at hT
      have hbp : b = pf ∨ b = pg := by
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_singleton.mp hb')
      simp only [hbp, ↓reduceIte, Option.some.injEq] at hT
      subst hT; exact Finset.notMem_empty _ hαN
  have hsep_E : IsSeparatedFromPoints S (modifiedBMProjPoints T E ∅) := by
    rw [modifiedBMProjPoints_eq]
    refine isSeparatedFromPoints_iff.mpr (Or.inr fun α _ hmem ↦ ?_)
    rcases mem_brownMcCallumProjPoints.mp hmem with ⟨γ, hγ, -⟩ | ⟨b, hb, N, hT, hαN⟩
    · exact Finset.notMem_empty γ hγ
    · rw [Finset.mem_singleton.mp hb] at hT
      simp only [T, true_or, ↓reduceIte, Option.some.injEq] at hT
      subst hT; exact Finset.notMem_empty _ hαN
  have hproj_A : ∀ q ∈ brownMcCallumProjPoly T A A, IsLexLeastInvariant q S := by
    intro q hq
    rcases mem_brownMcCallumProjPoly.mp hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ |
      ⟨b, hb, hT, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, b', hb', hne, rfl⟩
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hinv_cont pf hpf_lc
      · rw [Finset.mem_singleton.mp hb']; exact hinv_cont pg hpg_lc
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hpf_lc ▸ hinv_one
      · rw [Finset.mem_singleton.mp hb']; exact hpg_lc ▸ hinv_one
    · exfalso
      have hbp : b = pf ∨ b = pg := by
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_singleton.mp hb')
      simp [T, hbp] at hT
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hinv_disc_f
      · rw [Finset.mem_singleton.mp hb']; exact hpg_disc ▸ hinv_one
    · rcases Finset.mem_insert.mp hb with rfl | hb1 <;>
        rcases Finset.mem_insert.mp hb' with rfl | hb2
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hb2]; exact hinv_res_fg
      · rw [Finset.mem_singleton.mp hb1]; exact hinv_res_gf
      · rw [Finset.mem_singleton.mp hb1, Finset.mem_singleton.mp hb2] at hne; exact absurd rfl hne
  have hproj_multi : ∀ q ∈ multiECBMProjPoly T E E A, IsLexLeastInvariant q S := fun q hq ↦
    hproj_A q (multiECBMProjPoly_subset_brownMcCallumProjPoly T hEA
      (by
        rcases mem_multiECBMProjPoly.mp hq with ⟨b, hb, rfl⟩ | h2 | h3 | h4 | h5
        · exact mem_multiECBMProjPoly.mpr (Or.inl ⟨b, hEA hb, rfl⟩)
        · exact mem_multiECBMProjPoly.mpr (Or.inr (Or.inl h2))
        · exact mem_multiECBMProjPoly.mpr (Or.inr (Or.inr (Or.inl h3)))
        · exact mem_multiECBMProjPoly.mpr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        · exact mem_multiECBMProjPoly.mpr (Or.inr (Or.inr (Or.inr (Or.inr h5))))))
  have hproj_mod : ∀ q ∈ modifiedBMProjPoly T ({pf} ∪ E) E A, IsLexLeastInvariant q S := by
    intro q hq
    have hE_eq : ({pf} : Finset _) ∪ E = E := Finset.union_idempotent E
    rw [hE_eq] at hq
    exact hproj_multi q
      (modifiedBMProjPoly_subset_multiECBMProjPoly T (Finset.Subset.refl E) hEA hq)
  have hno_curt_f : ¬ HasCurtainAt f S := by
    intro hc
    have h0 := hasCurtainAt_iff.mp hc 0 trivial 0
    simp only [f, map_sub, map_add, map_pow, map_one] at h0
    have h1 := eval_snoc_X_castSucc (0 : Fin 1 → ℝ) 0 0
    have h2 := eval_snoc_X_last (0 : Fin 1 → ℝ) 0
    change MvPolynomial.eval (Fin.snoc (0 : Fin 1 → ℝ) 0) (MvPolynomial.X (Fin.last 1)) ^ 2 -
      (MvPolynomial.eval (Fin.snoc (0 : Fin 1 → ℝ) 0) (MvPolynomial.X (0 : Fin 1).castSucc) ^ 2 +
        1) = 0 at h0
    rw [h1, h2] at h0; norm_num at h0
  -- Invoke Theorem 1 (`brownMcCallum_analytic_delineable`).
  have hthm1 : IsLazardDelineable f S := by
    obtain ⟨D, -, -, -⟩ := brownMcCallum_analytic_delineable (by omega : 0 < pf.natDegree)
      (by
        rw [hpf_disc]
        intro h
        have := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) h
        rw [map_mul, map_add, map_pow, map_one, map_ofNat, MvPolynomial.eval_X, map_zero] at this
        norm_num at this)
      hS_mfld hS_conn hinv_disc_f (hpf_lc ▸ hinv_one)
      (fun α _ hc ↦ by
        have h0 := hasCurtainAt_iff.mp hc α rfl 0
        have h1 := eval_snoc_X_castSucc α 0 0
        have h2 := eval_snoc_X_last α 0
        simp only [f, map_sub, map_add, map_pow, map_one] at h0
        change MvPolynomial.eval (Fin.snoc α 0) (MvPolynomial.X (Fin.last 1)) ^ 2 -
          (MvPolynomial.eval (Fin.snoc α 0) (MvPolynomial.X (0 : Fin 1).castSucc) ^ 2 + 1) = 0
            at h0
        rw [h1, h2] at h0; nlinarith)
    exact isLazardDelineable_iff.mpr ⟨D⟩
  -- Invoke Theorem 2 (`signInvariant_on_lazardSections_of_resultant`) & Theorem 3 & Theorem 4.
  obtain ⟨Df⟩ := isLazardDelineable_iff.mp hthm1
  have hthm2 : ∀ i : Fin Df.count,
      SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) g)
        (sectionSet Df.root i) :=
    signInvariant_on_lazardSections_of_resultant hS_conn Df hno_curt_f
      (by
        rw [hres_fg]
        intro h; have := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) h; norm_num at this)
      hinv_res_fg
  have _hthm3 := brownMcCallum_main_lifting hirr_A hdeg_A hna_A hS_mfld hS_conn hsep_A hproj_A
  have _hthm4 := firstEC_brownMcCallum hirr_A hdeg_A hna_A hEA hS_mfld hS_conn hsep_E
    (fun q hq ↦ by
      have hE_eq : ({pf} : Finset _) ∪ E = E := Finset.union_idempotent E
      exact hproj_mod q (hE_eq.symm ▸ hq))
  -- Invoke Theorem 6 (`nonPointCurtain_cad_correctness`) on base CAD `{Set.univ}` of `ℝ¹`.
  let G_arr : Fin 1 → MvPolynomial (Fin 2) ℝ := ![g]
  have hA_basis :
      ({toPolyLast f} ∪ Finset.univ.image fun j : Fin 1 ↦ toPolyLast (G_arr j)).IsIrreducibleBasis
        A := by
    have heq : ({toPolyLast f} ∪ Finset.univ.image fun j : Fin 1 ↦ toPolyLast (G_arr j)) = A := by
      ext p; simp [A, pf, pg, G_arr]
    rw [heq]
    exact isIrreducibleBasis_self hirr_A hdeg_A hna_A
  have hE_basis : ({toPolyLast f} : Finset _).IsIrreducibleBasis E :=
    isIrreducibleBasis_self (fun b hb ↦ hirr_A b (hEA hb)) (fun b hb ↦ hdeg_A b (hEA hb))
      (fun b hb b' hb' ↦ hna_A b (hEA hb) b' (hEA hb'))
  have hBG_basis :
      (Finset.univ.image fun j : Fin 1 ↦ toPolyLast (G_arr j)).IsIrreducibleBasis {pg} := by
    have heq : (Finset.univ.image fun j : Fin 1 ↦ toPolyLast (G_arr j)) = {pg} := by
      ext p; simp [pg, G_arr]
    rw [heq]
    exact isIrreducibleBasis_self
      (fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact hpg_irr)
      (fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; omega)
      (fun b hb b' hb' _ ↦ by rw [Finset.mem_singleton.mp hb, Finset.mem_singleton.mp hb'])
  obtain ⟨𝓒, h𝓒, htail6, -, hsign_f6, hsign_g6⟩ := nonPointCurtain_cad_correctness
    hA_basis hE_basis hEA hBG_basis (TauCeti.isCAD_singleton_univ 1)
    (fun C hC ↦ ⟨1, by rw [mem_singleton_iff.mp hC]; exact hS_mfld⟩)
    (fun C hC ↦ by rw [mem_singleton_iff.mp hC]; exact hsep_E)
    (fun C hC ↦ by rw [mem_singleton_iff.mp hC]; exact hproj_mod)
    (fun C hC j ↦ by
      rw [mem_singleton_iff.mp hC]; fin_cases j; exact hinv_cont pg hpg_lc)
    (fun C hC hc _ ↦ by rw [mem_singleton_iff.mp hC] at hc; exact absurd hc hno_curt_f)
  -- Invoke Theorem 7 (`orderToLexLeast_on_sections`) & Theorem 8 (`manyEC_cad_lifting_step`).
  have _hthm7 := orderToLexLeast_on_sections (by omega : 0 < pg.natDegree)
    (by rw [hpg_disc]; exact one_ne_zero)
    (by
      rw [hres_fg]
      intro h; have := congrArg (MvPolynomial.eval (0 : Fin 1 → ℝ)) h; norm_num at this)
    hS_mfld hS_conn Df hno_curt_f (hpg_disc ▸ hinv_one) (hpg_lc ▸ hinv_one) hinv_res_fg
    (Or.inl fun α _ hc ↦ by
      have h0 := hasCurtainAt_iff.mp hc α rfl 1
      have h2 := eval_snoc_X_last α 1
      change MvPolynomial.eval (Fin.snoc α 1) (MvPolynomial.X (Fin.last 1)) = 0 at h0
      rw [h2] at h0; norm_num at h0)
  obtain ⟨𝓒', h𝓒', htail8, -, hlex8⟩ := manyEC_cad_lifting_step hirr_A hdeg_A hna_A hEA
    (TauCeti.isCAD_singleton_univ 1)
    (fun C hC ↦ ⟨1, by rw [mem_singleton_iff.mp hC]; exact hS_mfld⟩)
    (fun C hC ↦ by
      rw [mem_singleton_iff.mp hC, multiECBMProjPoints_eq]; exact hsep_A)
    (fun C hC ↦ by rw [mem_singleton_iff.mp hC]; exact hproj_multi)
    (fun C hC ↦ by
      rw [mem_singleton_iff.mp hC, Finset.prod_singleton, ofPolyLast_toPolyLast]; exact hno_curt_f)
  refine ⟨hthm1, ⟨Df, hthm2⟩, ⟨𝓒, h𝓒, htail6, hsign_f6, fun E' hE' hex ↦ hsign_g6 E' hE' hex 0⟩,
    ⟨𝓒', h𝓒', htail8, fun E' hE' hex x hx y hy ↦ ?_⟩⟩
  have hprod_eq : (∏ e ∈ E, ofPolyLast e) = f := by
    rw [Finset.prod_singleton]; exact ofPolyLast_toPolyLast f
  have hex' : ∃ x ∈ E', MvPolynomial.eval x
      (MvPolynomial.rename (finRotate 2) (∏ e ∈ E, ofPolyLast e)) = 0 := by
    rwa [hprod_eq]
  have h := hlex8 E' hE' hex' pg (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) x hx y hy
  rwa [ofPolyLast_toPolyLast] at h

/-- **Unconditional Joint Non-Vacuity Witness for Proposition 2 and Theorem 5**:
on `f(x, y, z) = x - y z` (point curtain at `0 ∈ ℝ²`) and `g(x, y, z) = z - x`, directly invokes
`resultant_eval_eq_zero_of_hasCurtainAt`, `pointCurtain_interaction` (Proposition 2), and
`pointCurtain_exempt` (Theorem 5). -/
theorem nonvacuity_prop2_and_thm5 :
    let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2
    let g : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0
    MvPolynomial.eval (0 : Fin 2 → ℝ) ((toPolyLast f).resultant (toPolyLast g)) = 0 ∧
    (HasCurtainAt g {0} ∨
      {y : ℝ | MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) y) f = 0 ∧
        MvPolynomial.eval (Fin.snoc (0 : Fin 2 → ℝ) y) g = 0}.Finite) ∧
    ∃ D : LazardDelineation (fun _ : Unit ↦ f * g) {(0 : Fin 2 → ℝ)},
      (∀ i : Fin D.count,
        SignInvariant (fun z : ({(0 : Fin 2 → ℝ)} : Set _) × ℝ ↦
            MvPolynomial.eval (Fin.snoc z.1.1 z.2) g) (sectionSet D.root i)) ∧
      (∀ j : Fin (D.count + 1),
        SignInvariant (fun z : ({(0 : Fin 2 → ℝ)} : Set _) × ℝ ↦
            MvPolynomial.eval (Fin.snoc z.1.1 z.2) g) (sectorSet D.root j)) := by
  let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2
  let g : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 - MvPolynomial.X 0
  have hf_curt : HasCurtainAt f {0} := (hasPointCurtainAt_iff.mp example7_point_resultants.1).1
  have hf_ne : f ≠ 0 := by
    intro h; have := congrArg (MvPolynomial.eval ![1, 0, 0]) h; simp [f] at this
  have hdg : 0 < (toPolyLast g).natDegree := by
    have hg : toPolyLast g = X - C (MvPolynomial.X 0) := by
      rw [show g = MvPolynomial.X (Fin.last 2) - MvPolynomial.X (0 : Fin 2).castSucc from rfl,
        map_sub, toPolyLast_X_last, toPolyLast_X_castSucc]
    rw [hg, Polynomial.natDegree_X_sub_C]; norm_num
  have hres0 : MvPolynomial.eval (0 : Fin 2 → ℝ) ((toPolyLast f).resultant (toPolyLast g)) = 0 :=
    resultant_eval_eq_zero_of_hasCurtainAt hdg hf_curt
  have hprop2 := (pointCurtain_interaction (g := g) hf_curt).1
  obtain ⟨D, hsec, hsect⟩ := pointCurtain_exempt hf_ne (g := g) (α := 0)
  exact ⟨hres0, hprop2, D, hsec, hsect⟩

/-- **Unconditional Joint Non-Vacuity Witness for Table 1 Complexity Bounds**:
instantiates all 9 Table 1 theorems (`complexity_orig_*`, `complexity_singleEC_*`,
`complexity_multiEC_*`) on the concrete `(2, 2)` family `A = {y² - (x² + 1), y}` with equational
constraint `E = {y² - (x² + 1)}` (`m = 2, d = 2`). -/
theorem nonvacuity_table1_complexity :
    let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 2 + 1)
    let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
    let A : Finset (MvPolynomial (Fin 2) ℝ) := {f, g}
    let E : Finset (MvPolynomial (Fin 2) ℝ) := {f}
    HasMDProperty (origLazardSet A) 3 8 ∧
    HasMDProperty (origLazardSet A) 4 8 ∧
    HasMDProperty (origMcCallumSet A) 4 8 ∧
    HasMDProperty (singleECLazardSet A E) 3 8 ∧
    HasMDProperty (singleECLazardSet A E) 3 8 ∧
    HasMDProperty (singleECMcCallumSet A E) 3 8 ∧
    HasMDProperty (multiECLazardSet A E) 4 8 ∧
    HasMDProperty (multiECLazardSet A E) 4 8 ∧
    HasMDProperty (multiECMcCallumSet A E) 5 8 := by
  classical
  let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 2 + 1)
  let g : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let A : Finset (MvPolynomial (Fin 2) ℝ) := {f, g}
  let E : Finset (MvPolynomial (Fin 2) ℝ) := {f}
  have hf_ne : f ≠ 0 := by
    intro h; have := congrArg (MvPolynomial.eval ![0, 0]) h; simp [f] at this
  have hg_ne : g ≠ 0 := MvPolynomial.X_ne_zero 1
  have hne : ∀ p ∈ A, p ≠ 0 := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hf_ne
    · rw [Finset.mem_singleton.mp hp']; exact hg_ne
  have hpf : toPolyLast f = X ^ 2 - C (MvPolynomial.X 0 ^ 2 + 1) := by
    simp only [f, map_sub, map_add, map_pow, map_one,
      show toPolyLast (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
        C (MvPolynomial.X 0) from toPolyLast_X_castSucc 0,
      show toPolyLast (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = X from
        toPolyLast_X_last]
  have hpg : toPolyLast g = X := toPolyLast_X_last
  have hdeg : ∀ p ∈ A, 0 < (toPolyLast p).natDegree := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rw [hpf]; have : (X ^ 2 - C (MvPolynomial.X 0 ^ 2 + 1 :
        MvPolynomial (Fin 1) ℝ)).natDegree = 2 := by compute_degree!
      omega
    · rw [Finset.mem_singleton.mp hp', hpg, Polynomial.natDegree_X]; norm_num
  let P : Fin 2 → Finset (MvPolynomial (Fin 2) ℝ) := fun r ↦ if r = 0 then {f} else {g}
  have hdisj : ∀ i j : Fin 2, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    have hfg : f ≠ g := by
      intro h; have := congrArg (MvPolynomial.eval ![0, 0]) h; simp [f, g] at this
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [P] using hfg
    · simpa [P] using hfg.symm
    · exact absurd rfl hij
  have hmem : ∀ p, p ∈ A ↔ ∃ r : Fin 2, p ∈ P r := fun p ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton, P]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rintro ⟨r, hr⟩
      fin_cases r
      · left; simpa using hr
      · right; simpa using hr
  have hcmd : ∀ r : Fin 2, combinedMaxDegree (P r) ≤ 2 := fun r ↦ by
    rw [combinedMaxDegree_le_iff]
    intro j
    fin_cases r
    · have hP0 : P ⟨0, by omega⟩ = {f} := rfl
      rw [hP0, Finset.prod_singleton]
      fin_cases j
      · refine (MvPolynomial.degreeOf_sub_le 0 _ _).trans (max_le ?_ ?_)
        · rw [sq]
          exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans (by simp [MvPolynomial.degreeOf_X])
        · refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ (by simp))
          rw [sq]
          exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans (by simp)
      · refine (MvPolynomial.degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)
        · rw [sq]
          exact (MvPolynomial.degreeOf_mul_le 1 _ _).trans (by simp)
        · refine (MvPolynomial.degreeOf_add_le 1 _ _).trans (max_le ?_ (by simp))
          rw [sq]
          exact (MvPolynomial.degreeOf_mul_le 1 _ _).trans (by simp [MvPolynomial.degreeOf_X])
    · have hP1 : P ⟨1, by omega⟩ = {g} := rfl
      rw [hP1, Finset.prod_singleton]
      fin_cases j
      · simp [g, MvPolynomial.degreeOf_X]
      · simp [g]
  have hmd : HasMDProperty A 2 2 := hasMDProperty_iff.mpr ⟨P, hdisj, hmem, hcmd⟩
  have hE : E ⊆ P ⟨0, by norm_num⟩ := by simp [E, P]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact complexity_orig_brownMcCallum hne hdeg hmd
  · exact complexity_orig_lazard hne hdeg hmd
  · exact complexity_orig_mcCallum hne hdeg hmd
  · exact complexity_singleEC_brownMcCallum (by norm_num) hne hdeg P hmem hcmd hE
  · exact complexity_singleEC_lazard (by norm_num) hne hdeg P hmem hcmd hE
  · exact complexity_singleEC_mcCallum (by norm_num) hne hdeg P hmem hcmd hE
  · exact complexity_multiEC_brownMcCallum (by norm_num) hne hdeg P hmem hcmd hE
  · exact complexity_multiEC_lazard (by norm_num) hne hdeg P hmem hcmd hE
  · exact complexity_multiEC_mcCallum (by norm_num) hne hdeg P hmem hcmd hE

end Papers.arxiv_2302_05813
