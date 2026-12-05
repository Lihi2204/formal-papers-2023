module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Systems of
   Equations in Elamite Mathematics", arXiv:2310.06994 (v1), https://arxiv.org/abs/2310.06994.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_06994.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Systems of Equations and Solution Methods

Formalization of Sections 2, 3, and 4 of Nasser Heydari and Kazuo Muroi, *Systems of Equations
in Elamite Mathematics* (`arXiv:2310.06994v1`), covering simultaneous polynomial systems and
zero sets, the Conchoid of de Sluze, Gaussian elimination and elementary row operations for
linear systems, variable elimination, and symmetric change of variables.

## Main declarations

- `systemSolutionSet_poly_eq_iInter`: Characterization of the solution set of a polynomial system
  as the intersection of the zero sets of its defining polynomials (`§2`).
- `origin_mem_conchoidDeSluze`, `neg_three_zero_mem_conchoidDeSluze`, `conchoidDeSluze_x_bounds`,
  `conchoidDeSluze_y_sq`: Real-analytic properties of the Conchoid of de Sluze (`§3`, `Figure1`).
- `linearSystemSet_eq_mulVec`, `linearSystemSet_scaleRow`, `linearSystemSet_swapRows`,
  `linearSystemSet_addRow`: Matrix equation characterization and elementary row-operation
  invariance of linear solution sets (`§4.1`, `eq-bb`).
- `linearPlanePred_iff_line`: Parametric line solution `{(1, t, t) | t ∈ ℝ}` for the two-plane
  intersection system (`§4.1`, `eq-ba`, `Figure2`).
- `linearThreeVarPred_iff_reduced`, `linearReducedPred_iff_sol`, `linearThreeVarPred_iff_sol`:
  Row reduction and unique solution `(1/6, -1/6, 1/2)` of the three-variable linear system
  (`§4.1`, `eq-b`, `eq-c`).
- `threeVarElimPred_z_sq`, `threeVarElimPred_iff_sol`: Variable elimination and complete real
  solution set `{(1, 1, 1), (-9^(1/3), -3^(1/3), -1)}` (`§4.2`, `eq-d`).
- `symmetricChange_identities`, `vieta_quadratic_iff`, `symmetricChangePred_iff_reduced`,
  `symmetricReducedPred_cubic`, `symmetricReduced_cubic_factor`,
  `symmetricReducedPred_iff_sol`, `symmetricChangePred_iff_sol`: Symmetric polynomial
  identities, cubic reduction, and unique solution `(2, 2)` (`§4.3`, `eq-e`).

## Source correspondence

- `SystemsofEquations.tex:218-237`: `systemSolutionSet_poly_eq_iInter`.
- `SystemsofEquations.tex:243-256`: `origin_mem_conchoidDeSluze`,
  `neg_three_zero_mem_conchoidDeSluze`, `conchoidDeSluze_x_bounds`, `conchoidDeSluze_y_sq`.
- `SystemsofEquations.tex:267-336`: `linearSystemSet_eq_mulVec`, `linearSystemSet_scaleRow`,
  `linearSystemSet_swapRows`, `linearSystemSet_addRow`, `linearPlanePred_iff_line`,
  `linearThreeVarPred_iff_reduced`, `linearReducedPred_iff_sol`, `linearThreeVarPred_iff_sol`.
- `SystemsofEquations.tex:339-347`: `threeVarElimPred_z_sq`,
  `threeVarElimPred_iff_sol`.
- `SystemsofEquations.tex:353-368`: `symmetricChange_identities`,
  `vieta_quadratic_iff`, `symmetricChangePred_iff_reduced`, `symmetricReducedPred_cubic`,
  `symmetricReduced_cubic_factor`, `symmetricReducedPred_iff_sol`,
  `symmetricChangePred_iff_sol`.
-/

public section

namespace Papers.arxiv_2310_06994

/-! ### Section 2: Systems of Polynomial Equations and Zero Sets -/

/-- The solution set of a simultaneous system of `m` polynomial equations in `n` real unknowns
equals the intersection of the real zero sets of the individual polynomials (`§2`, `eq-aa`). -/
theorem systemSolutionSet_poly_eq_iInter {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ) :
    SystemSolutionSet (fun i x ↦ MvPolynomial.eval x (P i)) = ⋂ i, polyZeroSet (P i) := by
  ext x
  simp

/-! ### Section 3: The Conchoid of de Sluze -/

/-- The origin `(0, 0)` lies on the Conchoid of de Sluze (`§3`, `Figure1`). -/
theorem origin_mem_conchoidDeSluze :
    (![0, 0] : Fin 2 → ℝ) ∈ polyZeroSet conchoidDeSluzePoly := by
  simp

/-- The point `(-3, 0)` lies on the Conchoid of de Sluze (`§3`, `Figure1`). -/
theorem neg_three_zero_mem_conchoidDeSluze :
    (![-3, 0] : Fin 2 → ℝ) ∈ polyZeroSet conchoidDeSluzePoly := by
  simp
  norm_num

/-- Every point `(x, y)` on the Conchoid of de Sluze satisfies `-3 ≤ x` and `x < 1`
(`§3`, `Figure1`). -/
theorem conchoidDeSluze_x_bounds {x y : ℝ}
    (h : (![x, y] : Fin 2 → ℝ) ∈ polyZeroSet conchoidDeSluzePoly) :
    -3 ≤ x ∧ x < 1 := by
  simp only [mem_polyZeroSet_iff, eval_conchoidDeSluzePoly, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have hrel : (x - 1) * y ^ 2 = -x ^ 2 * (x + 3) := by linear_combination h
  have hx_ne_one : x ≠ 1 := by
    intro hx1
    subst hx1
    norm_num at h
  have hx_lt_one : x < 1 := by
    by_contra! hle
    have hgt : 1 < x := lt_of_le_of_ne hle hx_ne_one.symm
    have hpos1 : 0 ≤ (x - 1) * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg y)
    have hpos2 : 0 < x ^ 2 * (x + 3) := by positivity
    linarith
  refine ⟨?_, hx_lt_one⟩
  have hnonpos : (x - 1) * y ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg y)
  have hprod_nonneg : 0 ≤ x ^ 2 * (x + 3) := by linarith
  by_cases hx0 : x = 0
  · linarith
  · have hxsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hx3 : 0 ≤ x + 3 := nonneg_of_mul_nonneg_right hprod_nonneg hxsq
    linarith

/-- Away from the vertical asymptote `x = 1`, a point `(x, y)` lies on the Conchoid of de Sluze
if and only if `y^2 = x^2 (x + 3) / (1 - x)` (`§3`, `Figure1`). -/
theorem conchoidDeSluze_y_sq {x y : ℝ} (hx : x ≠ 1) :
    (![x, y] : Fin 2 → ℝ) ∈ polyZeroSet conchoidDeSluzePoly ↔
      y ^ 2 = x ^ 2 * (x + 3) / (1 - x) := by
  simp only [mem_polyZeroSet_iff, eval_conchoidDeSluzePoly, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  constructor
  · intro h
    rw [eq_div_iff h1x]
    linear_combination -h
  · intro h
    rw [eq_div_iff h1x] at h
    linear_combination -h

/-! ### Section 4.1: Gaussian Elimination and Linear Equations -/

/-- A vector `x` belongs to `LinearSystemSet A b` if and only if `A.mulVec x = b`
(`§4.1`, `eq-bb`). -/
theorem linearSystemSet_eq_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    LinearSystemSet A b = {x | A.mulVec x = b} := by
  ext x
  simp [funext_iff, Matrix.mulVec, dotProduct]

/-- Scaling row `i₀` of `(A, b)` by a nonzero scalar `c` preserves the linear solution set
(`§4.1`). -/
theorem linearSystemSet_scaleRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i₀ : Fin m) {c : ℝ} (hc : c ≠ 0) :
    LinearSystemSet (Matrix.of fun i j ↦ if i = i₀ then c * A i j else A i j)
      (fun i ↦ if i = i₀ then c * b i else b i) = LinearSystemSet A b := by
  ext x
  simp only [mem_linearSystemSet_iff, Matrix.of_apply]
  constructor
  · intro h i
    have hi := h i
    by_cases h_eq : i = i₀
    · subst h_eq
      simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum] at hi
      exact mul_left_cancel₀ hc hi
    · simpa [h_eq] using hi
  · intro h i
    by_cases h_eq : i = i₀
    · subst h_eq
      simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum, h i]
    · simp [h_eq, h i]

/-- Swapping rows `i₀` and `j₀` of `(A, b)` preserves the linear solution set (`§4.1`). -/
theorem linearSystemSet_swapRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i₀ j₀ : Fin m) :
    LinearSystemSet (Matrix.of fun i j ↦ A (Equiv.swap i₀ j₀ i) j)
      (fun i ↦ b (Equiv.swap i₀ j₀ i)) = LinearSystemSet A b := by
  ext x
  simp only [mem_linearSystemSet_iff, Matrix.of_apply]
  constructor
  · intro h i
    simpa using h (Equiv.swap i₀ j₀ i)
  · intro h i
    exact h (Equiv.swap i₀ j₀ i)

/-- Adding `c` times row `i₀` to a distinct row `j₀` of `(A, b)` preserves the linear solution
set (`§4.1`). -/
theorem linearSystemSet_addRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {i₀ j₀ : Fin m} (hij : i₀ ≠ j₀) (c : ℝ) :
    LinearSystemSet (Matrix.of fun i j ↦ if i = j₀ then A j₀ j + c * A i₀ j else A i j)
      (fun i ↦ if i = j₀ then b j₀ + c * b i₀ else b i) = LinearSystemSet A b := by
  ext x
  simp only [mem_linearSystemSet_iff, Matrix.of_apply]
  constructor
  · intro h i
    have hi₀ : ∑ j, A i₀ j * x j = b i₀ := by simpa [hij] using h i₀
    by_cases h_eq : i = j₀
    · subst h_eq
      have hi := h i
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        hi₀] at hi
      linarith
    · simpa [h_eq] using h i
  · intro h i
    by_cases h_eq : i = j₀
    · subst h_eq
      simp only [↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h i,
        h i₀]
    · simp [h_eq, h i]

/-- The solution set of `x + y - z = 1`, `x - y + z = 1` is the line `{(1, t, t) | t ∈ ℝ}`
(`§4.1`, `eq-ba`, `Figure2`). -/
theorem linearPlanePred_iff_line (x y z : ℝ) :
    LinearPlanePred x y z ↔ ∃ t : ℝ, x = 1 ∧ y = t ∧ z = t := by
  simp only [linearPlanePred_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨y, ?_, rfl, ?_⟩ <;> linarith
  · rintro ⟨t, rfl, rfl, rfl⟩
    constructor <;> ring

/-- Row reduction transforms the three-variable linear system (`eq-b`) into the equivalent
upper-triangular system (`eq-c`) (`§4.1`). -/
theorem linearThreeVarPred_iff_reduced (x y z : ℝ) :
    LinearThreeVarPred x y z ↔ LinearReducedPred x y z := by
  simp only [linearThreeVarPred_iff, linearReducedPred_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Back-substitution solves the upper-triangular system (`eq-c`) uniquely as
`x = 1/6`, `y = -1/6`, `z = 1/2` (`§4.1`). -/
theorem linearReducedPred_iff_sol (x y z : ℝ) :
    LinearReducedPred x y z ↔ x = 1 / 6 ∧ y = -1 / 6 ∧ z = 1 / 2 := by
  simp only [linearReducedPred_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- The three-variable linear system (`eq-b`) has the unique solution
`x = 1/6`, `y = -1/6`, `z = 1/2` (`§4.1`). -/
theorem linearThreeVarPred_iff_sol (x y z : ℝ) :
    LinearThreeVarPred x y z ↔ x = 1 / 6 ∧ y = -1 / 6 ∧ z = 1 / 2 :=
  (linearThreeVarPred_iff_reduced x y z).trans (linearReducedPred_iff_sol x y z)

/-! ### Section 4.2: Elimination of Variables -/

private lemma eq_of_pow_three_eq {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b := by
  have hdiff : (a - b) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hdiff with hab | hquad
  · exact sub_eq_zero.mp hab
  · have h1 : 0 ≤ (a + b / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 3 / 4 * b ^ 2 := by positivity
    have hb0 : b = 0 := by nlinarith
    have ha0 : a = 0 := by nlinarith
    rw [ha0, hb0]

private lemma rpow_one_third_pow_three {c : ℝ} (hc : 0 ≤ c) :
    (c ^ ((1 : ℝ) / 3)) ^ 3 = c := by
  rw [← Real.rpow_natCast (c ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hc]
  norm_num

/-- Eliminating `xy = 2 - z` from the first equation of `ThreeVarElimPred` yields `z^2 = 1`
(`§4.2`, `eq-d`). -/
theorem threeVarElimPred_z_sq {x y z : ℝ} (h : ThreeVarElimPred x y z) : z ^ 2 = 1 := by
  simp only [threeVarElimPred_iff] at h
  rcases h with ⟨h1, _, h3⟩
  linarith

/-- Complete real solution set of the three-variable elimination system (`§4.2`, `eq-d`):
`(1, 1, 1)` and `(-9^(1/3), -3^(1/3), -1)`. -/
theorem threeVarElimPred_iff_sol (x y z : ℝ) :
    ThreeVarElimPred x y z ↔
      (x = 1 ∧ y = 1 ∧ z = 1) ∨
        (x = -(9 : ℝ) ^ ((1 : ℝ) / 3) ∧ y = -(3 : ℝ) ^ ((1 : ℝ) / 3) ∧ z = -1) := by
  have hr3 : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 3 := rpow_one_third_pow_three (by norm_num)
  have hr9 : ((9 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 9 := rpow_one_third_pow_three (by norm_num)
  constructor
  · intro h
    have hzsq : z ^ 2 = 1 := threeVarElimPred_z_sq h
    simp only [threeVarElimPred_iff] at h
    rcases h with ⟨_, h2, h3⟩
    have hz_cases : (z - 1) * (z + 1) = 0 := by linear_combination hzsq
    rcases mul_eq_zero.mp hz_cases with hz1 | hzm1
    · have hz : z = 1 := sub_eq_zero.mp hz1
      have hxy : x * y = 1 := by linarith
      have hx_eq : x = y ^ 2 := by
        rw [hz] at h2
        linarith
      have hy3 : y ^ 3 = 1 ^ 3 := by
        calc
          y ^ 3 = y ^ 2 * y := by ring
          _ = x * y := by rw [hx_eq]
          _ = 1 ^ 3 := by linarith
      have hy : y = 1 := eq_of_pow_three_eq hy3
      have hx : x = 1 := by rw [hx_eq, hy]; norm_num
      exact Or.inl ⟨hx, hy, hz⟩
    · have hz : z = -1 := eq_neg_of_add_eq_zero_left hzm1
      have hxy : x * y = 3 := by linarith
      have hx_eq : x = -y ^ 2 := by
        rw [hz] at h2
        linarith
      have hy3 : y ^ 3 = (-(3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
        have hy3' : y ^ 3 = -3 := by
          calc
            y ^ 3 = -(-y ^ 2 * y) := by ring
            _ = -(x * y) := by rw [hx_eq]
            _ = -3 := by linarith
        linarith [show (-(3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = -3 by linear_combination -hr3]
      have hy : y = -(3 : ℝ) ^ ((1 : ℝ) / 3) := eq_of_pow_three_eq hy3
      have hx3 : x ^ 3 = (-(9 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
        have hx3' : x ^ 3 = -9 := by
          calc
            x ^ 3 = (-y ^ 2) ^ 3 := by rw [hx_eq]
            _ = -(y ^ 3) ^ 2 := by ring
            _ = -(-3) ^ 2 := by
              have : y ^ 3 = -3 := by
                calc
                  y ^ 3 = (-(3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by rw [hy]
                  _ = -3 := by linear_combination -hr3
              rw [this]
            _ = -9 := by norm_num
        linarith [show (-(9 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = -9 by linear_combination -hr9]
      have hx : x = -(9 : ℝ) ^ ((1 : ℝ) / 3) := eq_of_pow_three_eq hx3
      exact Or.inr ⟨hx, hy, hz⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · simp only [threeVarElimPred_iff]
      norm_num
    · simp only [threeVarElimPred_iff]
      have hprod_pos : (9 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
        apply eq_of_pow_three_eq
        calc
          ((9 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 =
              ((9 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 * ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
          _ = 9 * 3 := by rw [hr9, hr3]
          _ = 3 ^ 3 := by norm_num
      have hsq_pos : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (9 : ℝ) ^ ((1 : ℝ) / 3) := by
        apply eq_of_pow_three_eq
        calc
          (((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = (((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 := by ring
          _ = 3 ^ 2 := by rw [hr3]
          _ = 9 := by norm_num
          _ = ((9 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := hr9.symm
      have hxy : -(9 : ℝ) ^ ((1 : ℝ) / 3) * -(3 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
        linear_combination hprod_pos
      have hyx : (-(3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 - (9 : ℝ) ^ ((1 : ℝ) / 3) = 0 := by
        linear_combination hsq_pos
      refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Section 4.3: Change of Variables -/

/-- Symmetric polynomial identities expressing `x^2 - x y + y^2` and `x^2 y + x y^2` in terms
of `u = x + y` and `v = x y` (`§4.3`, `eq-e`). -/
theorem symmetricChange_identities (x y : ℝ) :
    x ^ 2 - x * y + y ^ 2 = (x + y) ^ 2 - 3 * (x * y) ∧
      x ^ 2 * y + x * y ^ 2 = (x * y) * (x + y) :=
  ⟨by ring, by ring⟩

/-- Vieta's quadratic characterization: `t` equals `x` or `y` if and only if
`t^2 - (x + y) t + x y = 0` (`§4.3`). -/
theorem vieta_quadratic_iff (x y t : ℝ) :
    t = x ∨ t = y ↔ t ^ 2 - (x + y) * t + x * y = 0 := by
  have hfac : t ^ 2 - (x + y) * t + x * y = (t - x) * (t - y) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- A pair `(x, y)` satisfies `SymmetricChangePred` if and only if `(x + y, x * y)` satisfies
`SymmetricReducedPred` (`§4.3`, `eq-e`). -/
theorem symmetricChangePred_iff_reduced (x y : ℝ) :
    SymmetricChangePred x y ↔ SymmetricReducedPred (x + y) (x * y) := by
  simp only [symmetricChangePred_iff, symmetricReducedPred_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Substituting `v = 16 / u` into `u^2 - 3v = 4` yields the cubic equation `u^3 - 4u - 48 = 0`
(`§4.3`, `eq-e`). -/
theorem symmetricReducedPred_cubic {u v : ℝ} (h : SymmetricReducedPred u v) :
    u ^ 3 - 4 * u - 48 = 0 := by
  simp only [symmetricReducedPred_iff] at h
  rcases h with ⟨h1, h2⟩
  linear_combination u * h1 + 3 * h2

/-- Corrected cubic factorization `(u - 4)(u^2 + 4u + 12) = u^3 - 4u - 48` (`§4.3`, line 367). -/
theorem symmetricReduced_cubic_factor (u : ℝ) :
    (u - 4) * (u ^ 2 + 4 * u + 12) = u ^ 3 - 4 * u - 48 := by
  ring

/-- The reduced system `u^2 - 3v = 4`, `u v = 16` has the unique real solution `u = 4`, `v = 4`
(`§4.3`). -/
theorem symmetricReducedPred_iff_sol (u v : ℝ) :
    SymmetricReducedPred u v ↔ u = 4 ∧ v = 4 := by
  constructor
  · intro h
    have hcub : u ^ 3 - 4 * u - 48 = 0 := symmetricReducedPred_cubic h
    have hfac : (u - 4) * (u ^ 2 + 4 * u + 12) = 0 := by
      rw [symmetricReduced_cubic_factor, hcub]
    have hquad_pos : 0 < u ^ 2 + 4 * u + 12 := by
      nlinarith [sq_nonneg (u + 2)]
    have hu : u = 4 := by
      rcases mul_eq_zero.mp hfac with hu4 | hq
      · exact sub_eq_zero.mp hu4
      · linarith
    simp only [symmetricReducedPred_iff] at h
    have hv : v = 4 := by
      rw [hu] at h
      linarith
    exact ⟨hu, hv⟩
  · rintro ⟨rfl, rfl⟩
    simp only [symmetricReducedPred_iff]
    norm_num

/-- The symmetric two-variable system `x^2 - x y + y^2 = 4`, `x^2 y + x y^2 = 16` has the
unique real solution `x = 2`, `y = 2` (`§4.3`, `eq-e`). -/
theorem symmetricChangePred_iff_sol (x y : ℝ) :
    SymmetricChangePred x y ↔ x = 2 ∧ y = 2 := by
  constructor
  · intro h
    obtain ⟨hsum, hprod⟩ :=
      (symmetricReducedPred_iff_sol (x + y) (x * y)).mp
        ((symmetricChangePred_iff_reduced x y).mp h)
    have hsq : (x - y) ^ 2 = 0 := by
      linear_combination (x + y + 4) * hsum - 4 * hprod
    have hxy : x = y := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    simp only [symmetricChangePred_iff]
    norm_num

end Papers.arxiv_2310_06994
